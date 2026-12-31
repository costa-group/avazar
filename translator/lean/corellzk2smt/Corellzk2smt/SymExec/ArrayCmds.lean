import Corellzk2smt.Basic
import Corellzk2smt.Config
import Corellzk2smt.SymExec.Basic
import Corellzk2smt.SymExec.Common
import Corellzk2smt.FFConstraints.Basic
import Corellzk2smt.Language.Core.Syntax.AST


namespace Corellzk2smt.SymExec.BigStep


open Corellzk2smt.Config (GlobalConfig)
open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.FFConstraints.Basic


def seNewArray {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (id : VarID)
    (size : SimpleExpr c)
    : Except String (CmdsSpec c) :=
    match tryEvalSimpleExprToFFValue symEnv size with
    | Except.error msg => Except.error msg
    | Except.ok sizeValue =>
      if gconf.sym_exec.new_var_array_new then
        let elems : List (SimpleSymVal c) :=
          List.replicate sizeValue.val (SimpleSymVal.const (0 : FF c))
        let ids := (List.range sizeValue.val).map (fun i => sconf.nextVarId + i)
        let arr : SymArray c := (ids.map (fun v => SimpleSymVal.ffvar ⟨v, none⟩)).toArray
        let eqf := ((elems.zip ids).map
            (fun p => FFFormula.eq (FFTerm.var p.2) (simpleSymValToTerm p.1))).foldr
          FFFormula.and FFFormula.true
        let newSymEnv := setVar symEnv id (SymValue.array arr)
        Except.ok {
          inSymEnv := symEnv,
          outSymEnv := newSymEnv,
          f := eqf,
          nextVarId := sconf.nextVarId + sizeValue.val
        }
      else
        let arr : SymArray c := (List.replicate sizeValue.val (.const 0)).toArray
        let newSymEnv := setVar symEnv id (SymValue.array arr)
        Except.ok {
          inSymEnv := symEnv,
          outSymEnv := newSymEnv,
          f := .true,
          nextVarId := sconf.nextVarId
        }


def seReadArrayConstantIdx {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (out : VarID)
    (a : VarID)
    (index : SimpleExpr c)
    : Except String (CmdsSpec c) :=
    match tryEvalSimpleExprToFFValue symEnv index with
    | Except.error msg => Except.error msg
    | Except.ok indexValue =>
      match getVar symEnv a with
      | Except.error msg => Except.error msg
      | Except.ok (SymValue.array arr) =>
        if h: indexValue.val < arr.size then
          let value := arr[indexValue.val]'h
          if gconf.sym_exec.new_var_array_read then
            let outFFVar : FFVar := sconf.nextVarId
            let valueTerm := simpleSymValToTerm value
            let f := FFFormula.eq (FFTerm.var outFFVar) valueTerm
            let newSymEnv := setVar symEnv out (.simple (.ffvar ⟨outFFVar, none⟩))
            Except.ok {
              inSymEnv := symEnv,
              outSymEnv := newSymEnv,
              f := f,
              nextVarId := sconf.nextVarId+1
            }
          else
            let newSymEnv := setVar symEnv out (.simple value)
            Except.ok {
              inSymEnv := symEnv,
              outSymEnv := newSymEnv,
              f := .true,
              nextVarId := sconf.nextVarId
            }
        else
          Except.error s!"Index {indexValue.val} is out of bounds for array {a} of size {arr.size}"
      | Except.ok _ => Except.error s!"Variable {a} is not an array"

/-- The formula stating that `out` is the element of `elems` at position `idx`, where the first
    element of `elems` is at position `i`:

      ite (idx = i) (out = elems[0]) (ite (idx = i+1) (out = elems[1]) (... false))

    It ends with `false`, i.e., it is unsatisfiable when the index is out of bounds. -/
def readArrayChain {c : ZKConfig} (idx : SimpleSymVal c) (out : FFVar)
    (elems : List (SimpleSymVal c)) (i : Nat) : FFFormula c :=
  match elems with
  | [] => FFFormula.false
  | elem :: rest =>
    FFFormula.ite
      (FFFormula.eq (simpleSymValToTerm idx) (FFTerm.val (i : FF c)))
      (FFFormula.eq (FFTerm.var out) (simpleSymValToTerm elem))
      (readArrayChain idx out rest (i + 1))

/-- Read an array (local or global) at an index that is not known: the result is always a new
    variable, see `readArrayChain`. -/
def seReadArrayNonConstantIdx {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (out : VarID)
    (a : VarID)
    (index : SimpleExpr c)
    : Except String (CmdsSpec c) :=
  match resolveSimpleExpr symEnv index with
  | Except.error msg => Except.error msg
  | Except.ok idx =>
    match getVar symEnv a with
    | Except.error msg => Except.error msg
    | Except.ok (SymValue.array arr) =>
      let outFFVar : FFVar := sconf.nextVarId
      Except.ok {
        inSymEnv := symEnv,
        outSymEnv := setVar symEnv out (.simple (.ffvar ⟨outFFVar, none⟩)),
        f := readArrayChain idx outFFVar arr.toList 0,
        nextVarId := sconf.nextVarId + 1
      }
    | Except.ok _ => Except.error s!"Variable {a} is not an array"


def seReadArray {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (out : VarID)
    (a : VarID)
    (index : SimpleExpr c)
    : Except String (CmdsSpec c) :=
  match seReadArrayConstantIdx md gconf sconf symEnv specs out a index with
  | Except.ok spec => Except.ok spec
  | Except.error msg =>
    match tryEvalSimpleExprToFFValue symEnv index with
    | Except.ok _ => Except.error msg -- the index is constant, so this is a real error
    | Except.error _ => seReadArrayNonConstantIdx md gconf sconf symEnv specs out a index



def seWriteArrayConstantIdx {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (a : VarID)
    (index : SimpleExpr c)
    (value : SimpleExpr c)
    : Except String (CmdsSpec c) :=
    match tryEvalSimpleExprToFFValue symEnv index with
    | Except.error msg => Except.error msg
    | Except.ok indexValue =>
      match getVar symEnv a with
      | Except.error msg => Except.error msg
      | Except.ok (SymValue.array arr) =>
        if h: indexValue.val < arr.size then
          match resolveSimpleExpr symEnv value with
          | Except.error msg => Except.error msg
          | Except.ok v =>
            if gconf.sym_exec.new_var_array_write then
              let outFFVar : FFVar := sconf.nextVarId
              let newArr := arr.set indexValue.val (.ffvar ⟨outFFVar, none⟩)
              let newSymEnv := setVar symEnv a (SymValue.array newArr)
              let vTerm := simpleSymValToTerm v
              let f := FFFormula.eq (FFTerm.var outFFVar) vTerm
              Except.ok {
                inSymEnv := symEnv,
                outSymEnv := newSymEnv,
                f := f,
                nextVarId := sconf.nextVarId+1
              }
            else
              let newArr := arr.set indexValue.val v
              let newSymEnv := setVar symEnv a (SymValue.array newArr)
              Except.ok {
                inSymEnv := symEnv,
                outSymEnv := newSymEnv,
                f := .true,
                nextVarId := sconf.nextVarId
              }
        else
          Except.error s!"Index {indexValue.val} is out of bounds for array {a} of size {arr.size}"
      | Except.ok _ => Except.error s!"Variable {a} is not an array"

/-- The formula stating that `idx` is a position of an array of size `n`:

      ((false or idx = 0) or idx = 1) ... or idx = n-1 -/
def indexInBounds {c : ZKConfig} (idx : SimpleSymVal c) (n : Nat) : FFFormula c :=
  match n with
  | 0 => FFFormula.false
  | i + 1 =>
    FFFormula.or (indexInBounds idx i)
      (FFFormula.eq (simpleSymValToTerm idx) (FFTerm.val (i : FF c)))

/-- The elements of an array after writing `value` at position `idx`, where the first element of
    `elems` is at position `i`, together with the next variable and the corresponding formula.
    Each element gets a new variable `x`, with the formula

      ite (idx = i) (x = value) (x = elem)

    except when `value` and `elem` are the same, since then the element does not change. The size
    of the formula is linear in the size of the array. It does not state that `idx` is within the
    bounds of the array, see `indexInBounds`. -/
def writeArrayElems {c : ZKConfig} (idx value : SimpleSymVal c)
    (elems : List (SimpleSymVal c)) (i nextVarId : Nat)
    : List (SimpleSymVal c) × Nat × FFFormula c :=
  match elems with
  | [] => ([], nextVarId, FFFormula.true)
  | elem :: rest =>
    if simpleSymValAgree value elem then
      let (rest', nextVarId', f) := writeArrayElems idx value rest (i + 1) nextVarId
      (mergeAgreeingVals value elem :: rest', nextVarId', f)
    else
      let (rest', nextVarId', f) := writeArrayElems idx value rest (i + 1) (nextVarId + 1)
      let x := FFTerm.var nextVarId
      let elemF := FFFormula.ite
        (FFFormula.eq (simpleSymValToTerm idx) (FFTerm.val (i : FF c)))
        (FFFormula.eq x (simpleSymValToTerm value))
        (FFFormula.eq x (simpleSymValToTerm elem))
      (.ffvar ⟨nextVarId, none⟩ :: rest', nextVarId', FFFormula.and elemF f)

/-- Write to an array at an index that is not known: any element might change, see
    `writeArrayElems`. -/
def seWriteArrayNonConstantIdx {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (a : VarID)
    (index : SimpleExpr c)
    (value : SimpleExpr c)
    : Except String (CmdsSpec c) :=
  match resolveSimpleExpr symEnv index with
  | Except.error msg => Except.error msg
  | Except.ok idx =>
    match resolveSimpleExpr symEnv value with
    | Except.error msg => Except.error msg
    | Except.ok v =>
      match getVar symEnv a with
      | Except.error msg => Except.error msg
      | Except.ok (SymValue.array arr) =>
        -- otherwise different positions are the same field element (only in very small fields)
        if arr.size ≤ c.p then
          let (elems, nextVarId, f) := writeArrayElems idx v arr.toList 0 sconf.nextVarId
          Except.ok {
            inSymEnv := symEnv,
            outSymEnv := setVar symEnv a (SymValue.array elems.toArray),
            f := FFFormula.and (indexInBounds idx arr.size) f,
            nextVarId := nextVarId
          }
        else
          Except.error s!"Array {a} of size {arr.size} is too large for a field of size {c.p}"
      | Except.ok _ => Except.error s!"Variable {a} is not an array"

def seWriteArray {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (a : VarID)
    (index : SimpleExpr c)
    (value : SimpleExpr c)
    : Except String (CmdsSpec c) :=
  match seWriteArrayConstantIdx md gconf sconf symEnv specs a index value with
  | Except.ok spec => Except.ok spec
  | Except.error msg =>
    match tryEvalSimpleExprToFFValue symEnv index with
    | Except.ok _ => Except.error msg -- the index is constant, so this is a real error
    | Except.error _ => seWriteArrayNonConstantIdx md gconf sconf symEnv specs a index value

def seCopyArray {c : ZKConfig}
    (md : CmdMD)
    (gconf : GlobalConfig c)
    (sconf : SymExecConfig c)
    (symEnv : SymEnv c)
    (specs : List (FuncSpec c))
    (out : VarID)
    (a : VarID)
    : Except String (CmdsSpec c) :=
    match getVar symEnv a with
    | Except.error msg => Except.error msg
    | Except.ok arr =>
      let newSymEnv := setVar symEnv out arr
      Except.ok {
        inSymEnv := symEnv,
        outSymEnv := newSymEnv,
        f := .true,
        nextVarId := sconf.nextVarId
      }

end Corellzk2smt.SymExec.BigStep
