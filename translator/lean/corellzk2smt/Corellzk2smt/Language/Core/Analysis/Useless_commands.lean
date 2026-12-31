import Corellzk2smt.Basic
import Corellzk2smt.Language.Core.Syntax.AST
import Corellzk2smt.Language.Core.Analysis.Liveness
import Std.Data.TreeSet.Basic

/- This module implements dead-code elimination for the core language, driven by liveness
   analysis. Liveness information is (re)computed and stored in the metadata of each command
   and function as a side effect, but commands whose result is never live are discarded.

   The main function is `removeUselessProg` which takes a program and returns a new program
   with useless commands removed from every function and liveness information added to what
   remains. Liveness (and hence usefulness) of each function's commands is computed by
   traversing them in reverse order and keeping track of the live variables at each point.

   Traversing in reverse order is done for now with recursion, we should consider
   reversing the list and use tail-recursion.
-/

namespace Corellzk2smt.Language.Core.Analysis.Useless_commands

open Corellzk2smt.Language.Core.Syntax.AST


def addUsedVarsSimpleExpr {c : ZKConfig} (vars : VarIDSet) (s : SimpleExpr c) : VarIDSet :=
    match s with
    | SimpleExpr.var id => vars.insert id
    | _ => vars

def addUsedVarsSimpleExprs {c : ZKConfig} (vars : VarIDSet) (ss : List (SimpleExpr c)) : VarIDSet :=
    match ss with
    | [] => vars
    | s :: rest => addUsedVarsSimpleExprs (addUsedVarsSimpleExpr vars s) rest

def addUsedVarsExpr {c : ZKConfig} (vars : VarIDSet) (e : Expr c) : VarIDSet :=
    match e with
    | .bop _ s1 s2 =>
        addUsedVarsSimpleExpr (addUsedVarsSimpleExpr vars s1) s2
    | .uop _ s =>
        addUsedVarsSimpleExpr vars s
    | .id s => addUsedVarsSimpleExpr vars s

def addUsedVarsCond {c : ZKConfig} (vars : VarIDSet) (cond : Cond c) : VarIDSet :=
    match cond with
    | .eq s1 s2 => addUsedVarsSimpleExpr (addUsedVarsSimpleExpr vars s1) s2

def getCmdsLiveIn {c : ZKConfig}
    (cmds : List (ComWithMD c)) (default : VarIDSet := emptyVarIDSet) : VarIDSet :=
    match cmds with
    | [] => default
    | i :: _ =>
        match i with
        | .mk md _ => md.liveness.live_in

def eraseVars (vars : VarIDSet) (varsToErase : List VarID) : VarIDSet :=
    match varsToErase with
    | [] => vars
    | v :: rest => eraseVars (vars.erase v) rest

def addParams (vars : VarIDSet) (params : List Param) : VarIDSet :=
    match params with
    | [] => vars
    | p :: rest => addParams (vars.insert p.name) rest

def eraseParams (vars : VarIDSet) (params : List Param) : VarIDSet :=
    match params with
    | [] => vars
    | p :: rest => eraseParams (vars.erase p.name) rest

/- Computing which commands are useless inside a loop body is a backward
   dataflow problem with a back-edge (the body's own live_in feeds back into
   its live_out, since the loop may execute the body again). A single pass
   (as used for straight-line code and if-statements, which have no back-edge)
   is not enough: it can under-estimate liveness and cause `removeUselessCmd`
   to delete commands that are in fact needed by a later iteration of the
   loop. `loopFixedPointOut` iterates the (deletion-free) liveness
   computation from `Liveness.addLivenessCmds` until the live-out set of the
   loop stops growing, so that the final call to `removeUselessCmds` below
   uses a sound approximation of liveness.

   Why this cannot just reuse the hard-coded "2 iterations" that
   `Liveness.addLivenessCmd`'s own `.loop_exp`/`.loop` cases use (see the
   comment there): that round count is only ever used to *annotate* commands
   with liveness info for display. If it happens to be wrong for some
   program, the worst outcome is an inaccurate `-sl` report. Here, the very
   same kind of live-out set is used to *decide what to physically delete*
   from the program (`out.contains id` in `removeUselessCmd`'s `.assign`
   case below, and analogously for arrays/loops/calls). Feeding an
   under-approximated live-out set into that decision does not just look
   wrong on screen -- it deletes an assignment the program still needs,
   producing a different, *incorrect* program. That asymmetry is why this
   fork needs a live-out set that is provably the true fixed point (checked
   via the size comparison below, with `fuel` only bounding how
   long the search may run), rather than a fixed constant justified by an
   informal argument for why that constant happens to be enough for every
   program this AST can currently express -- a claim that is not (and,
   given this project's long-term formal-verification goal, ultimately
   should be) machine-checked, and that a future extension to the AST
   (e.g. more precise per-element array liveness, or a new command shape)
   could quietly invalidate. A hard-coded round count is never told that it
   stopped too early; `loopFixedPointOut` instead panics rather than
   silently return a possibly-unsound result if even its own much more
   generous fuel bound turns out not to be enough. -/

/-- The live-in set of `body` when its live-out set is `out`, without deleting
    any commands (pure liveness propagation, reusable across fixed-point
    iterations). -/
def liveInOfBody {c : ZKConfig} (body : List (ComWithMD c)) (out : VarIDSet) : VarIDSet :=
    getCmdsLiveIn (Corellzk2smt.Language.Core.Analysis.Liveness.addLivenessCmds body out) out

/-- Iterates `liveInOfBody` starting from `out`, growing the live-out set on
    each round, until it stabilizes (it panics if `fuel` runs out). The live-out set is
    monotonically non-decreasing and bounded by the (finite) set of variables
    mentioned in `body`:
    the caller should pick `fuel` at least as large as the number of commands
    in `body`, since each additional round of propagation can extend the
    liveness chain through at most one more command. -/
def loopFixedPointOut {c : ZKConfig}
    (fuel : Nat) (body : List (ComWithMD c)) (out : VarIDSet) : VarIDSet :=
    match fuel with
    | 0 => panic "loopFixedPointOut (within remove useless commands): ran out of fuel"
    | fuel + 1 =>
        let out' := (liveInOfBody body out).union out
        -- `out'` contains `out`, so they are equal iff they have the same size
        if out'.size == out.size then
          out
        else
          loopFixedPointOut fuel body out'

mutual

/- Computes the liveness information for a single command and adds it to the meta data,
   or returns `none` if the command is useless, i.e. if none of the values it produces
   (the variable it assigns/writes) are in the `out` live-out set. Function calls are never
   useless. -/
def removeUselessCmd {c : ZKConfig} (i : ComWithMD c) (out : VarIDSet)
  : Option (ComWithMD c) :=
    match i with
    | .mk md cmd =>
        match cmd with
        | .assert e =>
          -- live_in = live_out ∪ usedVars(e)
          let liveIn := addUsedVarsSimpleExpr out e
          some (ComWithMD.mk { md with liveness := { live_in := liveIn, live_out := out } } cmd)
        | .assign id e =>
          -- live_in = live_out \ {id} ∪ usedVars(e)
          let out' := out.erase id
          let liveIn := addUsedVarsExpr out' e
          match out.contains id with
          | true =>
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn, live_out := out } } cmd)
          | false => none
        | .if_stmt cond tb eb =>
          -- live_in = (live_in_then ∪ live_in_else) ∪ usedVars(cond)
          -- the if-the-else is useless if both branches are useless
          match removeUselessCmds tb out, removeUselessCmds eb out with
          | [], [] => none
          -- `out` must be passed explicitly as the default here: removing
          -- useless commands can reduce a branch to an empty list (e.g. `eb`
          -- was only a dead assignment), and an empty branch's live-in must
          -- equal `out` (it passes every live-out variable straight through
          -- unchanged), not `getCmdsLiveIn`'s own default of `emptyVarIDSet`.
          -- Using the wrong default here would make the if-statement forget
          -- that some variables need to survive the now-empty branch,
          -- letting whatever produces them upstream be wrongly deleted too.
          | tb', eb' => let liveInThen := getCmdsLiveIn tb' out
                        let liveInElse := getCmdsLiveIn eb' out
                        let liveIn := addUsedVarsCond (liveInThen.union liveInElse) cond
                        let cmd' := Com.if_stmt cond tb' eb'
                        some (ComWithMD.mk
                          { md with liveness := { live_in := liveIn, live_out := out } } cmd')
        | .loop_exp  rep body =>
          -- live_in = live_in of (body;body), computed at a genuine fixed
          -- point since a loop may re-execute its body arbitrarily many
          -- times (see `loopFixedPointOut`). None of the expressions are
          -- considered since they are supposed to be constant expressions.
          let fuel := sizeOfComs body + 1
          let outFix := loopFixedPointOut fuel body out
          let body' := removeUselessCmds body outFix
          -- the loop is useless if the body is empty after removing
          -- useless commands, or if it executes 0 times
          let zeroIter := match rep with
            | .val x _ => x == 0
            | _ => false
          match body', zeroIter with
          | [], _ | _, true => none
          | _, false =>
              -- if `rep` is a variable it may be 0, and then every variable
              -- in `out` flows through the loop unchanged
              let liveInBody := getCmdsLiveIn body' outFix
              let liveInBody := match rep with
                | .val _ _ => liveInBody
                | .var _ => liveInBody.union out
              let liveIn := addUsedVarsSimpleExpr liveInBody rep
              let cmd' := Com.loop_exp rep body'
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn, live_out := out } } cmd')
        | .loop rep body =>
          -- live_in = live_in of (body;body), computed at a genuine fixed
          -- point (see `loopFixedPointOut`).
          let fuel := sizeOfComs body + 1
          let outFix := loopFixedPointOut fuel body out
          let body' := removeUselessCmds body outFix
          -- the loop is useless if the body is empty after removing
          -- useless commands, or if it executes 0 times
          match body', rep == 0 with
          | [], _ | _, true => none
          | _, false =>
              let liveIn := getCmdsLiveIn body' outFix
              let cmd' := Com.loop rep body'
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn, live_out := out } } cmd')
        | .new_array id size =>
          -- live_in = (live_out \ {id}) ∪ usedVars(size)
          -- the new_array is useless if the array is not used later
          let liveIn := addUsedVarsSimpleExpr (out.erase id) size
          match out.contains id with
          | true =>
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn, live_out := out } } cmd)
          | false => none
        | .read_array id arr idx => -- id := arr[idx]
          -- live_in = (live_out \ {id}) ∪ {arr} ∪ usedVars(idx)
          -- the read_array is useless if that value is not used later
          let out' := out.erase id
          let liveIn := out'.insert arr
          let liveIn' := addUsedVarsSimpleExpr liveIn idx
          match out.contains id with
          | true =>
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn', live_out := out } } cmd)
          | false => none
        | .write_array arr idx val => -- arr[idx] := val
            -- live_in = live_out ∪ {arr} ∪ usedVars(idx) ∪ usedVars(val)
            -- Note that 'arr' is considered live-in since it is an array access
            -- the write_array is useless if the array is not used later
            let liveIn := out.insert arr
            let liveIn' := addUsedVarsSimpleExpr liveIn idx
            let liveIn'' := addUsedVarsSimpleExpr liveIn' val
            match out.contains arr with
            | true  =>
                some (ComWithMD.mk
                  { md with liveness := { live_in := liveIn'', live_out := out } } cmd)
            | false => none
        | .copy_array dst src =>
          -- live_in = (live_out \ {dst}) ∪ {src}
          -- the copy_array is useless if the destination array is not used later
          let liveIn := out.erase dst
          let liveIn' := liveIn.insert src
          match out.contains dst with
          | true =>
              some (ComWithMD.mk
                { md with liveness := { live_in := liveIn', live_out := out } } cmd)
          | false => none
        | .func_call rets _ args =>
          -- live_in = (live_out \ rets) ∪ usedVars(args)
          -- Function calls are always kept, even if none of the return values
          -- are used later: the callee may fail (assert, out-of-bounds array
          -- access, division by zero...) and removing the call would turn a
          -- failing program into a succeeding one (dropping constraints in
          -- the SMT encoding).
          let out' := eraseVars out rets
          let liveIn := addUsedVarsSimpleExprs out' args
          some (ComWithMD.mk
            { md with liveness := { live_in := liveIn, live_out := out } } cmd)

/-- Computes the liveness information for a list of commands and
    removes useless commands -/
def removeUselessCmds {c : ZKConfig} (cmds : List (ComWithMD c)) (out : VarIDSet)
  : List (ComWithMD c) :=
    match cmds with
    | [] => []
    | i :: rest =>
        let rest' := removeUselessCmds rest out
        let out' := getCmdsLiveIn rest' out -- for empty list we get 'out' as default
        match removeUselessCmd i out' with
        | none => rest'
        | some i' => i' :: rest'

end

/-- Computes the liveness information for a function, adds it to the
    meta data, and removes useless commands -/
def removeUselessFunc {c : ZKConfig} (f : FuncWithMD c) : FuncWithMD c :=
    match f with
    | .mk md func =>
    match func with
     | Func.mk name params rets body =>
     let out := addParams emptyVarIDSet rets
     let body' := removeUselessCmds body out
     let liveIn := getCmdsLiveIn body' out
     let func' := Func.mk name params rets body'
     FuncWithMD.mk { md with liveness := { live_in := liveIn, live_out := out } } func'

/-- Computes the liveness information for a list of functions and
    removes useless commands -/
def removeUselessFuncs {c : ZKConfig} (funcs : List (FuncWithMD c)) : List (FuncWithMD c) :=
    match funcs with
    | [] => []
    | f :: rest => removeUselessFunc f :: removeUselessFuncs rest

/-- Computes the liveness information for a program and removes useless
    commands -/
def removeUselessProg {c : ZKConfig} (p : ProgWithMD c) : ProgWithMD c :=
    match p with
    | .mk md globals funcs =>
        let funcs' := removeUselessFuncs funcs
        ProgWithMD.mk md globals funcs'

end Corellzk2smt.Language.Core.Analysis.Useless_commands
