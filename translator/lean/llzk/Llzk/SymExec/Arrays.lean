import Llzk.Language.Core.Syntax.AST
import Llzk.Language.Core.Syntax.Printer
import Llzk.FFConstraints.Basic
import Llzk.SymExec.Basic
import Llzk.SymExec.Common

namespace Llzk.SymExec.SymInstr

open Llzk.Language.Core.Syntax.AST
open Llzk.FFConstraints.Basic
open Llzk.Language.Core.Semantics.Basic
open Llzk.SymExec.Basic

/- Symbolic execution of array creation -/
def seNewArray {c : ZKConfig}
  (_cfg : SymExecConfig c) (_md : CmdMD) (symEnv : SymEnv c) (id : VarID) (size : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  match simpleExprToFF symEnv size with
  | Except.error err => Except.error ("seNewArray: failed to evaluate size expression: " ++ err)
  | Except.ok sz =>
    let arr : SymFFArray c := (List.replicate sz.val (.const 0)).toArray
    let newSymEnv := setVar symEnv id (SymValue.ffArray arr)
    return { inSymEnv := symEnv,
             outSymEnv := newSymEnv,
             f := FFFormula.true,
             nextId := _cfg.nextId,
             newFFVars := emptyFFVarSet,
             newBoolVars := emptyBoolVarSet
    }


def seArrayReadLocalConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  let idxVal ← simpleExprToFF symEnv idx
  match getVar symEnv a with
  | Except.error err => Except.error ("seArrayReadConstIdx: failed to get array variable: " ++ err)
  | Except.ok (SymValue.ffArray arr) =>
    if h : idxVal.val < arr.size then
      let elem := arr[idxVal.val]'h
      match elem with
      | SymFFVar.const v =>
        let newSymEnv := setVar symEnv out (SymValue.ffVar (SymFFVar.const v))
        return { inSymEnv := symEnv,
                 outSymEnv := newSymEnv,
                 f := FFFormula.true,
                 nextId := cfg.nextId,
                 newFFVars := emptyFFVarSet,
                 newBoolVars := emptyBoolVarSet
        }
      | SymFFVar.var v =>
        let newSymEnv := setVar symEnv out (SymValue.ffVar (SymFFVar.var v))
        return { inSymEnv := symEnv,
                 outSymEnv := newSymEnv,
                 f := FFFormula.true,
                 nextId := cfg.nextId,
                 newFFVars := emptyFFVarSet,
                 newBoolVars := emptyBoolVarSet
        }
    else
      Except.error
         s!"seArrayReadConstIdx (row {md.src_info.row}): index {idxVal.val} out of bounds for array of size {arr.size}"
  | Except.ok _ => Except.error s!"seArrayReadConstIdx: variable '{a}' is not an array"


def seArrayReadLocalNonConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  match getVar symEnv a with
  | Except.error err =>
    Except.error ("seArrayReadNonConstIdx: failed to get array variable: " ++ err)
  | Except.ok (SymValue.ffArray arr) =>
    let arrayElements := arr.toList
    let idxTerm ← simpleExprToTerm symEnv idx -- it is not a value
    let outFFVar := FFVar.mk (cfg.nextId) { src_info := md.src_info, orig_name := "a_nc_access" }
    let rec loop (l : List (SymFFVar c)) (i : Nat) : FFFormula c :=
      match l with
      | [] => FFFormula.false
      | elem :: rest =>
        let elemTerm := symVarToTerm elem
        let idxEq := FFFormula.eq idxTerm (.val i)
        let caseFormula := (FFFormula.eq (FFTerm.var outFFVar) elemTerm)
        let restFormula := loop rest (i + 1)
        .ite idxEq caseFormula restFormula
    let f := loop arrayElements 0
    let newSymEnv := setVar symEnv out (SymValue.ffVar (SymFFVar.var ⟨outFFVar, none⟩))
    return { inSymEnv := symEnv,
             outSymEnv := newSymEnv,
             f := f,
             nextId := cfg.nextId + 1,
             newFFVars := { outFFVar },
             newBoolVars := emptyBoolVarSet
    }
  | Except.ok _ => Except.error s!"seArrayReadConstIdx: variable '{a}' is not an array"



/- Symbolic execution of array read -/
def seArrayReadLocal {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  -- Only fall back to the symbolic-index path when `idx` does not resolve to
  -- a compile-time constant. A genuine error from the constant path (e.g. a
  -- constant index that is out of bounds) must propagate as-is instead of
  -- being silently retried, since retrying can succeed for the wrong reason
  -- (the symbolic encoding doesn't hard-fail on an out-of-range index).
  match simpleExprToFF symEnv idx with
  | Except.error _ => seArrayReadLocalNonConstIdx cfg md symEnv out a idx
  | Except.ok _ => seArrayReadLocalConstIdx cfg md symEnv out a idx


def seArrayReadGlobalConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  let idxVal ← simpleExprToFF symEnv idx
  match getGlobalVar globals a with
  | Except.error err => Except.error ("seArrayReadGlobalConstIdx: failed to get array variable: " ++ err)
  | Except.ok arr =>
    if h : idxVal.val < arr.size then
      let v := arr[idxVal.val]'h
      let newSymEnv := setVar symEnv out (SymValue.ffVar (SymFFVar.const v))
      return { inSymEnv := symEnv,
                 outSymEnv := newSymEnv,
                 f := FFFormula.true,
                 nextId := cfg.nextId,
                 newFFVars := emptyFFVarSet,
                 newBoolVars := emptyBoolVarSet
      }
    else
      Except.error
         s!"seArrayReadConstIdx (row {md.src_info.row}): index {idxVal.val} out of bounds for array of size {arr.size}"

def seArrayReadGlobalNonConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  match getGlobalVar globals a with
  | Except.error err =>
    Except.error ("seArrayReadGlobalNonConstIdx: failed to get array variable: " ++ err)
  | Except.ok arr =>
    let arrayElements := arr.toList
    let idxTerm ← simpleExprToTerm symEnv idx -- it is not a value
    let outFFVar := FFVar.mk (cfg.nextId) { src_info := md.src_info, orig_name := "a_nc_access" }
    let rec loop (l : List (FF c)) (i : Nat) : FFFormula c :=
      match l with
      | [] => FFFormula.false
      | elem :: rest =>
        let elemTerm := FFTerm.val elem
        let idxEq := FFFormula.eq idxTerm (.val i)
        let caseFormula := (FFFormula.eq (FFTerm.var outFFVar) elemTerm)
        let restFormula := loop rest (i + 1)
        .ite idxEq caseFormula restFormula
    let f := loop arrayElements 0
    let newSymEnv := setVar symEnv out (SymValue.ffVar (SymFFVar.var ⟨outFFVar, none⟩))
    return { inSymEnv := symEnv,
             outSymEnv := newSymEnv,
             f := f,
             nextId := cfg.nextId + 1,
             newFFVars := { outFFVar },
             newBoolVars := emptyBoolVarSet
    }


def seArrayReadGlobal {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  -- Only fall back to the symbolic-index path when `idx` does not resolve to
  -- a compile-time constant. A genuine error from the constant path (e.g. a
  -- constant index that is out of bounds) must propagate as-is instead of
  -- being silently retried, since retrying can succeed for the wrong reason
  -- (the symbolic encoding doesn't hard-fail on an out-of-range index).
  match simpleExprToFF symEnv idx with
  | Except.error _ => seArrayReadGlobalNonConstIdx cfg globals md symEnv out a idx
  | Except.ok _ => seArrayReadGlobalConstIdx cfg globals md symEnv out a idx

def seArrayRead {c : ZKConfig}
  (cfg : SymExecConfig c) (globals : GlobalEnv c)
  (md : CmdMD) (symEnv : SymEnv c)
  (out : VarID) (a : VarID) (idx : SimpleExpr c) :=
  -- The global array is used only when `a` is not a local variable. Any other error of the
  -- local read (not an array, index out of bounds) must not fall back to the global one.
  match getVar symEnv a with
  | Except.ok _ => seArrayReadLocal cfg globals md symEnv out a idx
  | Except.error _ => seArrayReadGlobal cfg globals md symEnv out a idx



def seArrayWriteConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
  (a : VarID) (idx : SimpleExpr c) (value : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  let idxVal ← simpleExprToFF symEnv idx
  let valueVal ← simpleExprToSymFFVar symEnv value
  match getVar symEnv a with
  | Except.error err => Except.error ("seArrayWriteConstIdx: failed to get array variable: " ++ err)
  | Except.ok (SymValue.ffArray arr) =>
    if h : idxVal.val < arr.size then
      let newArr := arr.set idxVal.val valueVal
      let newSymEnv := setVar symEnv a (SymValue.ffArray newArr)
      return { inSymEnv := symEnv,
               outSymEnv := newSymEnv,
               f := FFFormula.true,
               nextId := cfg.nextId,
               newFFVars := emptyFFVarSet,
               newBoolVars := emptyBoolVarSet
      }
    else
      Except.error
         s!"seArrayWriteConstIdx (row {md.src_info.row}): index {idxVal.val} out of bounds for array of size {arr.size}"
  | Except.ok _ => Except.error s!"seArrayWriteConstIdx: variable '{a}' is not an array"

/- Whether two symbolic values are the same: same constant, or the same variable. The bits stored
   with the variable are not compared, since they do not change its value. -/
def symFFVarAgree {c : ZKConfig} (v1 v2 : SymFFVar c) : Bool :=
  match v1, v2 with
  | .const c1, .const c2 => c1 == c2
  | .var x1, .var x2 => x1.var.id == x2.var.id
  | _, _ => false

/- The value to use when it is either `v1` or `v2` and they agree (`symFFVarAgree`): the bits are
   kept only if they are the same in both. -/
def mergeAgreeingVars {c : ZKConfig} (v1 v2 : SymFFVar c) : SymFFVar c :=
  match v1, v2 with
  | .var x1, .var x2 => if x1.bits == x2.bits then v1 else .var { x1 with bits := none }
  | _, _ => v1

/- The formula stating that `idx` is a position of an array of size `n`:

      ((false or idx = 0) or idx = 1) ... or idx = n-1
-/
def indexInBounds {c : ZKConfig} (idx : FFTerm c) (n : Nat) : FFFormula c :=
  match n with
  | 0 => .false
  | i + 1 => .or (indexInBounds idx i) (.eq idx (.val i))

/- The elements of an array after writing `value` at position `idx`, where the first element of
   `elems` is at position `i`, together with the new variables, the next variable, and the
   corresponding formula. Each element gets a new variable `x`, with the formula

      ite (idx = i) (x = value) (x = elem)

   except when `value` and `elem` are the same, since then the element does not change. The size
   of the formula is linear in the size of the array. It does not state that `idx` is within the
   bounds of the array, see `indexInBounds`.
-/
def writeArrayElems {c : ZKConfig} (md : CmdMD) (a : VarID) (idx : FFTerm c) (value : SymFFVar c)
  (elems : List (SymFFVar c)) (i nextId : Nat)
  : List (SymFFVar c) × List FFVar × Nat × FFFormula c :=
  match elems with
  | [] => ([], [], nextId, .true)
  | elem :: rest =>
    if symFFVarAgree value elem then
      let (rest', newVars, nextId', f) := writeArrayElems md a idx value rest (i + 1) nextId
      (mergeAgreeingVars value elem :: rest', newVars, nextId', f)
    else
      let (rest', newVars, nextId', f) := writeArrayElems md a idx value rest (i + 1) (nextId + 1)
      let x := FFVar.mk nextId { src_info := md.src_info, orig_name := s!"{a}_nc_write_{i}" }
      let elemF := .ite (.eq idx (.val i))
                        (.eq (.var x) (symVarToTerm value))
                        (.eq (.var x) (symVarToTerm elem))
      (.var ⟨x, none⟩ :: rest', x :: newVars, nextId', .and elemF f)

def seArrayWriteNonConstIdx {c : ZKConfig}
  (cfg : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
  (a : VarID) (idx : SimpleExpr c) (value : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  match getVar symEnv a with
  | Except.error err =>
    Except.error ("seArrayWriteNonConstIdx: failed to get array variable: " ++ err)
  | Except.ok (SymValue.ffArray arr) =>
    -- otherwise different positions are the same field element (only in very small fields)
    if arr.size > c.p then
      Except.error
        s!"seArrayWriteNonConstIdx: array '{a}' of size {arr.size} is too large for a field of size {c.p}"
    let idxTerm ← simpleExprToTerm symEnv idx -- it is not a value
    let valueVar ← simpleExprToSymFFVar symEnv value -- the value to store
    let (elems, newVars, nextId, f) :=
      writeArrayElems md a idxTerm valueVar arr.toList 0 cfg.nextId
    return {
              inSymEnv := symEnv,
              outSymEnv := setVar symEnv a (SymValue.ffArray elems.toArray),
              f := .and (indexInBounds idxTerm arr.size) f,
              nextId := nextId,
              newFFVars := newVars.foldl (fun acc v => acc.insert v) emptyFFVarSet
              newBoolVars := emptyBoolVarSet
          }
  | Except.ok _ => Except.error s!"seArrayWriteNonConstIdx: variable '{a}' is not an array"



def seArrayWrite {c : ZKConfig}
  (cfg : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
  (a : VarID) (idx : SimpleExpr c) (value : SimpleExpr c)
  : Except String (CmdsSpec c) := do
  -- Only fall back to the symbolic-index path when `idx` does not resolve to
  -- a compile-time constant. A genuine error from the constant path (e.g. a
  -- constant index that is out of bounds) must propagate as-is instead of
  -- being silently retried, since retrying can succeed for the wrong reason
  -- (the symbolic encoding doesn't hard-fail on an out-of-range index).
  match simpleExprToFF symEnv idx with
  | Except.error _ => seArrayWriteNonConstIdx cfg md symEnv a idx value
  | Except.ok _ => seArrayWriteConstIdx cfg md symEnv a idx value

/- Symbolic execution of array copy -/
def seArrayCopyLocal {c : ZKConfig}
  (cfg : SymExecConfig c)
  (globals : GlobalEnv c)
  (_md : CmdMD) (symEnv : SymEnv c) (out : VarID) (a : VarID)
  : Except String (CmdsSpec c) := do
  match getVar symEnv a with
  | Except.error err => Except.error ("seArrayCopy: failed to get array variable: " ++ err)
  | Except.ok (SymValue.ffArray arr) =>
    let newSymEnv := setVar symEnv out (SymValue.ffArray arr)
    return { inSymEnv := symEnv,
             outSymEnv := newSymEnv,
             f := FFFormula.true,
             nextId := cfg.nextId,
             newFFVars := emptyFFVarSet,
             newBoolVars := emptyBoolVarSet
    }
  | Except.ok _ => Except.error s!"seArrayCopy: variable '{a}' is not an array"

/- Symbolic execution of array copy -/
def seArrayCopyGlobal {c : ZKConfig}
  (cfg : SymExecConfig c)
  (globals : GlobalEnv c)
  (_md : CmdMD) (symEnv : SymEnv c) (out : VarID) (a : VarID)
  : Except String (CmdsSpec c) := do
  match getGlobalVar globals a with
  | Except.error err => Except.error ("seArrayCopyGlobal: failed to get array variable: " ++ err)
  | Except.ok arr =>
    let symValues := arr.toList.map (fun v => (SymFFVar.const v))
    let symArr := symValues.toArray
    let newSymEnv := setVar symEnv out (SymValue.ffArray symArr)
    return { inSymEnv := symEnv,
             outSymEnv := newSymEnv,
             f := FFFormula.true,
             nextId := cfg.nextId,
             newFFVars := emptyFFVarSet,
             newBoolVars := emptyBoolVarSet
    }

def seArrayCopy {c : ZKConfig}
  (cfg : SymExecConfig c)
  (globals : GlobalEnv c)
  (_md : CmdMD) (symEnv : SymEnv c) (out : VarID) (a : VarID)
  : Except String (CmdsSpec c) := do
  -- As in `seArrayRead`: the global array is used only when `a` is not a local variable
  match getVar symEnv a with
  | Except.ok _ => seArrayCopyLocal cfg globals _md symEnv out a
  | Except.error _ => seArrayCopyGlobal cfg globals _md symEnv out a

end Llzk.SymExec.SymInstr
