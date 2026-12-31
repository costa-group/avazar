import Corellzk2smt.Basic
import Corellzk2smt.Language.Core.Syntax.AST

/- Collects every variable name that is ever an assignment target within a function's body.

   This is used to build a fully-defined initial environment for a function call: every
   variable is defaulted to 0 before execution starts, so a variable assigned along one branch
   of a conditional but not the other is still always defined afterwards (rather than being
   "maybe defined", which would force environments to have different domains along different
   branches of the same function). See `evalFunCall` in `Semantics/BigStep.lean`.

   The language isn't strongly typed, so no attempt is made here to track whether a variable
   is eventually used as an array or a finite-field value -- everything defaults to a scalar
   0, and `new_array`/`copy_array` overwrite that default the first time the variable is
   actually used as an array.

   `usedVariablesOfFunc` (below) is the set actually used to build that initial
   environment, both in the concrete semantics (`initEnv` in `Semantics/BigStep.lean`) and
   in symbolic execution (`initSymEnv` in `SymExec/BigStep.lean`).
   `definedVarsOfFunc` is only used in the correctness proofs.
-/

namespace Corellzk2smt.Language.Core.Analysis.DefinedVars

open Corellzk2smt.Language.Core.Syntax.AST

mutual

def definedVarsCom {c : ZKConfig} (vars : VarIDSet) (cmd : Com c) : VarIDSet :=
  match cmd with
  | .assert _            => vars
  | .assign id _         => vars.insert id
  | .if_stmt _ tb eb     => definedVarsCmds (definedVarsCmds vars tb) eb
  | .loop_exp _ body     => definedVarsCmds vars body
  | .loop _ body         => definedVarsCmds vars body
  | .new_array id _      => vars.insert id
  | .read_array id _ _   => vars.insert id
  | .write_array _ _ _   => vars -- mutates an existing array, doesn't define a new variable
  | .copy_array dst _    => vars.insert dst
  | .func_call outs _ _  => outs.foldl (fun acc id => acc.insert id) vars

def definedVarsCmds {c : ZKConfig} (vars : VarIDSet) (cmds : List (ComWithMD c)) : VarIDSet :=
  match cmds with
  | [] => vars
  | i :: rest =>
    match i with
    | .mk _ cmd => definedVarsCmds (definedVarsCom vars cmd) rest

end

/-- Every variable a function ever assigns, including its parameters. -/
def definedVarsOfFunc {c : ZKConfig} (f : Func c) : VarIDSet :=
  match f with
  | .mk _name params rets body =>
    let retvars := rets.foldl (fun acc p => acc.insert p.name) emptyVarIDSet
    let initVars := params.foldl (fun acc p => acc.insert p.name) retvars
    definedVarsCmds initVars body

/- Variables *used* in a function: every variable that appears anywhere in the body
   (written, read through a simple expression, or used as an array), except the
   names of global arrays.

   Unlike `definedVarsOfFunc`, a variable that is only read (never assigned) is included.
   This makes the initial environment of a function independent of which assignments the
   body contains: removing a dead assignment (see `Useless_commands.lean`) cannot make a
   variable that is still read become undefined. For example, in
   `%y = %x; %x = 1` the variable `%x` must be zero-initialised both before and after
   removing the dead `%x = 1`.

   Names of global arrays (`isGlobal`) are never included, since they are not local
   variables: those that appear in the body (`namesInBodyOfFunc`) are added to the initial
   environment with their values (`addGlobals` in `Semantics/BigStep.lean`), not with 0.
   Functions that assign to them are rejected (`isMalformedFunc`).

   Parameters and return variables are always included (parameters are then
   overwritten with the arguments).

   The size of `new_array` is included, because it can be a variable. -/

/-- Adds the variable of a simple expression, if any. -/
def usedVarsSimpleExpr {c : ZKConfig} (vars : VarIDSet) (s : SimpleExpr c) : VarIDSet :=
  match s with
  | .var id => vars.insert id
  | .val _ _ => vars

/-- Adds the variables of a list of simple expressions. -/
def usedVarsSimpleExprs {c : ZKConfig} (vars : VarIDSet) (ss : List (SimpleExpr c)) : VarIDSet :=
  ss.foldl usedVarsSimpleExpr vars

/-- Adds the variables of an expression. -/
def usedVarsExpr {c : ZKConfig} (vars : VarIDSet) (e : Expr c) : VarIDSet :=
  match e with
  | .bop _ s1 s2 => usedVarsSimpleExpr (usedVarsSimpleExpr vars s1) s2
  | .uop _ s => usedVarsSimpleExpr vars s
  | .id s => usedVarsSimpleExpr vars s

/-- Adds the variables of a condition. -/
def usedVarsCond {c : ZKConfig} (vars : VarIDSet) (cond : Cond c) : VarIDSet :=
  match cond with
  | .eq s1 s2 => usedVarsSimpleExpr (usedVarsSimpleExpr vars s1) s2

mutual

def usedVarsCom {c : ZKConfig} (vars : VarIDSet) (cmd : Com c) : VarIDSet :=
  match cmd with
  | .assert e                => usedVarsSimpleExpr vars e
  | .assign id e             => usedVarsExpr (vars.insert id) e
  | .if_stmt cond tb eb      => usedVarsCmds (usedVarsCmds (usedVarsCond vars cond) tb) eb
  | .loop_exp rep body       => usedVarsCmds (usedVarsSimpleExpr vars rep) body
  | .loop _ body             => usedVarsCmds vars body
  | .new_array id size       => usedVarsSimpleExpr (vars.insert id) size
  | .read_array id arr idx   => usedVarsSimpleExpr ((vars.insert id).insert arr) idx
  | .write_array arr idx value =>
      usedVarsSimpleExpr (usedVarsSimpleExpr (vars.insert arr) idx) value
  | .copy_array dst src      => (vars.insert dst).insert src
  | .func_call outs _ args   => usedVarsSimpleExprs (outs.foldl (fun acc id => acc.insert id) vars) args

def usedVarsCmds {c : ZKConfig} (vars : VarIDSet) (cmds : List (ComWithMD c)) : VarIDSet :=
  match cmds with
  | [] => vars
  | i :: rest =>
    match i with
    | .mk _ cmd => usedVarsCmds (usedVarsCom vars cmd) rest

end

/-- Every variable appearing in a function's body except global names, plus its
    parameters and return variables. See above. -/
def usedVariablesOfFunc {c : ZKConfig} (isGlobal : VarID → Bool) (f : Func c) : VarIDSet :=
  match f with
  | .mk _name params rets body =>
    let bodyVars := (usedVarsCmds emptyVarIDSet body).filter (fun v => !isGlobal v)
    let retvars := rets.foldl (fun acc p => acc.insert p.name) bodyVars
    params.foldl (fun acc p => acc.insert p.name) retvars

/-- Every name appearing in a function's body, including those of global arrays. It is used to
    know which global arrays the function needs. -/
def namesInBodyOfFunc {c : ZKConfig} (f : Func c) : VarIDSet :=
  match f with
  | .mk _name _params _rets body => usedVarsCmds emptyVarIDSet body

/- Global arrays are constant, and no local variable can have the name of a global array. This
   is checked on the whole function (`modifiesGlobals`), whether or not the offending command is
   ever executed. -/

mutual

/-- Whether a command defines, or writes to, a variable that satisfies `isGlob`. -/
def modifiesGlobalsCom {c : ZKConfig} (isGlob : VarID → Bool) (cmd : Com c) : Bool :=
  match cmd with
  | .assert _            => false
  | .assign id _         => isGlob id
  | .if_stmt _ tb eb     => modifiesGlobalsCmds isGlob tb || modifiesGlobalsCmds isGlob eb
  | .loop_exp _ body     => modifiesGlobalsCmds isGlob body
  | .loop _ body         => modifiesGlobalsCmds isGlob body
  | .new_array id _      => isGlob id
  | .read_array id _ _   => isGlob id
  | .write_array arr _ _ => isGlob arr
  | .copy_array dst _    => isGlob dst
  | .func_call outs _ _  => outs.any isGlob

def modifiesGlobalsCmds {c : ZKConfig} (isGlob : VarID → Bool) (cmds : List (ComWithMD c))
  : Bool :=
  match cmds with
  | [] => false
  | i :: rest =>
    match i with
    | .mk _ cmd => modifiesGlobalsCom isGlob cmd || modifiesGlobalsCmds isGlob rest

end

/-- Whether a function modifies a global array, or uses its name for a local variable, a
    parameter, or a return variable. -/
def modifiesGlobals {c : ZKConfig} (globals : Globals c) (f : Func c) : Bool :=
  match f with
  | .mk _name params rets body =>
    params.any (fun p => isGlobal globals p.name) || rets.any (fun p => isGlobal globals p.name) ||
      modifiesGlobalsCmds (isGlobal globals) body

/-- Functions that are rejected, both by the concrete semantics (`evalFunCall`) and by symbolic
    execution (`seFunc`): duplicate parameter names, duplicate return names (see `hasDupNames`),
    or modifying a global array. -/
def isMalformedFunc {c : ZKConfig} (globals : Globals c) (f : Func c) : Bool :=
  match f with
  | .mk _name params rets _body =>
    hasDupNames (params.map (·.name)) || hasDupNames (rets.map (·.name)) ||
      modifiesGlobals globals f

/-- The error message for a function that satisfies `isMalformedFunc`. -/
def malformedFuncMsg {c : ZKConfig} (globals : Globals c) (f : Func c) : String :=
  match f with
  | .mk name _params _rets _body =>
    if modifiesGlobals globals f then
      s!"Function '{name}' modifies a global array, or defines a variable with the same name"
    else
      s!"Function '{name}' has a duplicate parameter name or a duplicate return name"

end Corellzk2smt.Language.Core.Analysis.DefinedVars
