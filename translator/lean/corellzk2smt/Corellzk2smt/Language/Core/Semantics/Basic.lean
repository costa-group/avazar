import Corellzk2smt.Basic
import Corellzk2smt.Config
import Corellzk2smt.Language.Core.Syntax.AST
import Corellzk2smt.Language.Core.Syntax.Printer
import Std.Data.TreeMap.Basic

import Mathlib.Tactic.NormNum.LegendreSymbol -- needed for div in FF to compile

namespace Corellzk2smt.Language.Core.Semantics.Basic

open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Config

/- A type for arrays -/

abbrev FFArray (c : ZKConfig) := Array (FF c)

inductive Value (c : ZKConfig) where
  | scalar (v : FF c)
  | array (arr : FFArray c)
  deriving Repr, Inhabited

/-- Whether two concrete values have the same "shape" for merging purposes: both scalars, or
    both arrays of the same length. Mirrors `SymExec.Lemmas.sameShape`, the symbolic-level
    analog `mergeSymValue` requires as a well-formedness precondition. -/
def sameShapeValue {c : ZKConfig} (v1 v2 : Value c) : Prop :=
  match v1, v2 with
  | .scalar _, .scalar _ => True
  | .array a1, .array a2 => a1.size = a2.size
  | _, _ => False

/- Environment: A mapping from program variables to Value -/
abbrev Env (c : ZKConfig) := Std.TreeMap VarID (Value c)

/- Empty environment -/
def emptyEnv (c : ZKConfig) : Env c := Std.TreeMap.empty

/- The next few functions provide an abstraction of the different operations
   of an environment, so we can change the implementation later if needed
-/

/- Retrieve a value from an environment. It fails if the variable
   is not in the environment -/
def getVar {c : ZKConfig}
  (env : Env c)
  (id : VarID)
    : Except String (Value c) :=
  match env.get? id with
  | some v => Except.ok v
  | none   => Except.error s!"Variable '{id}' not found"

/- Set the value of a variable in an environment. It updates
   the value if it exists already. It never fails -/
def setVar {c : ZKConfig} (env : Env c) (id : VarID) (v : Value c) : Env c :=
  env.insert id v

/- Build an environment where every variable in `vars` is defined, defaulted to the scalar
   value 0. Used to give a function call a fully-defined starting environment (see
   `evalFunCall`), so that a variable assigned along one branch of a conditional but not the
   other is still always defined afterwards. -/
def zeroInitEnv {c : ZKConfig} (vars : VarIDSet) : Env c :=
  vars.foldl (fun env id => setVar env id (Value.scalar 0)) (emptyEnv c)

/- Set the values of multiple variables in an environment.
-/
def setVars {c : ZKConfig}
  (env : Env c)
  (ids : List VarID)
  (vs : List (Value c))
  : Except String (Env c) :=
  match ids, vs with
  | [], [] => Except.ok env
  | id :: ids, v :: vs =>
      match setVars (setVar env id v) ids vs with
      | Except.ok env' => Except.ok env'
      | Except.error err => Except.error err
  | _, _ => Except.error "Mismatched lengths of ids and values"


/- Evaluate a simple expressions (a variable or a field value) to a field value,
   by looking it up in the environment. It fails if the variable is not found or if
   the variable is an array.
-/
def evalSimpleExprToFFValue {c : ZKConfig}
  (env : Env c)
  (s : SimpleExpr c)
  : Except String (FF c) :=
  match s with
  | .var id => match getVar env id with
    | Except.ok (Value.scalar v) => Except.ok v
    | Except.ok (Value.array _) => Except.error s!"Variable '{id}' is an array, expected scalar"
    | Except.error err => Except.error err
  | .val v _ => Except.ok v

/- The integer denoted by a simple expression `s` whose field value is `v`: for a literal it is
   the original integer (which might be negative, or larger than the prime), and for a variable
   it is the canonical representative of `v` in `[0,p-1]`.
-/
def simpleExprToInt {c : ZKConfig} (s : SimpleExpr c) (v : FF c) : Int :=
  match s with
  | .var _ => v.val
  | .val _ orig_val => orig_val

/- A function for evaluating constant simple expressions -/
def evalConstSimpleExpr {c : ZKConfig}
  (_env : Env c)
  (s : SimpleExpr c)
  : Except String (FF c) :=
  -- Clear variable environment to ensure constancy
  let env' := emptyEnv c
  evalSimpleExprToFFValue env' s

/- -/
def evalSimpleExprToValue {c : ZKConfig}
  (env : Env c)
  (s : SimpleExpr c)
  : Except String (Value c) :=
  match s with
  | .var id => getVar env id
  | .val v _ => Except.ok (Value.scalar v)

def evalSimpleExprsToValue {c : ZKConfig}
  (env : Env c)
  (l : List (SimpleExpr c))
  : Except String (List (Value c)) :=
  l.mapM (evalSimpleExprToValue env)


def ensureCorrectType {c : ZKConfig}
  (v : Value c)
  (type : VarType)
  : Except String Unit :=
  match type, v with
  | .ff, Value.scalar _ => Except.ok ()
  | .array n, Value.array a =>
    if a.size = n then
      Except.ok ()
    else
      Except.error s!"Array size mismatch: expected {n}, got {a.size}"
  | _, _ => Except.error "Type mismatch"

/-- `vs`'s shapes match `params`'s declared types, pointwise (via `ensureCorrectType`) -- the
    "well-typed argument/return list" condition shared between call-site well-formedness
    (`WellShapedCom`'s `.func_call` case) and the symbolic-execution correctness layer
    (`SymExec/FuncCallCorrectness.lean`'s `seFuncCall_correct`), hence living here rather than in
    either one specifically. -/
def ValuesMatchParams {c : ZKConfig} (vs : List (Value c)) (params : List Param) : Prop :=
  List.Forall₂ (fun v (p : Param) => ensureCorrectType v p.type = Except.ok ()) vs params

def bindInParams {c : ZKConfig}
    (env : Env c)
    (params : List Param)
    (args : List (Value c))
    : Except String (Env c) :=
  match params, args with
  | [], [] => Except.ok env
  | p :: ps, v :: vs =>
    match ensureCorrectType v p.type with
    | Except.ok _ => bindInParams (setVar env p.name v) ps vs
    | Except.error err => Except.error err
  | _, _ => Except.error "Mismatched lengths of parameters and arguments"

def getOutParamsValues {c : ZKConfig}
    (env : Env c)
    (rets : List Param)
    : Except String (List (Value c)) :=
  match rets with
  | [] => Except.ok []
  | p :: rets' =>
      match getVar env p.name with
      | Except.ok v =>
        match ensureCorrectType v p.type with
        | Except.ok _ =>
          match getOutParamsValues env rets' with
          | Except.error err => Except.error err
          | Except.ok vs => Except.ok (v :: vs)
        | Except.error err => Except.error err
      | Except.error err => Except.error err


/- Functions for evaluating each expression in the language
   on concrete values
-/


/- Arithmetic -/
def evalId {c : ZKConfig} (v : FF c) : FF c :=
  v

def evalNeg {c : ZKConfig} (v : FF c) : FF c :=
  -v

def evalAdd {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  v1 + v2

def evalSub {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  v1 - v2

def evalMul {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  v1 * v2

def evalDiv {c : ZKConfig} (v1 v2 : FF c) : Except String (FF c) :=
  if v2 = 0 then Except.error "Division by zero" else Except.ok (v1 / v2)

def evalPow {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  v1 ^ v2.val

/- `uidiv`/`uimod` are integer operations: they take the operands as integers (see
   `simpleExprToInt`) and only convert the result to a field value -/
def evalUidiv {c : ZKConfig} (v1 v2 : Int) : Except String (FF c) :=
  if v2 = 0 then Except.error "Division by zero"
  else Except.ok ((v1 / v2 : Int) : FF c)

def evalUimod {c : ZKConfig} (v1 v2 : Int) : Except String (FF c) :=
  if v2 = 0 then Except.error "Division by zero"
  else Except.ok ((v1 % v2 : Int) : FF c)

/- Bitwise -/
/- When the shift amount is at least c.k the result is always 0. We check it first because <<<
   computes v1*2^v2 before taking the c.k least significant bits, and v2 can be very large. -/
def evalShl {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if v2.val >= c.k then 0
  else
    let w : BitVec c.k := BitVec.ofNat c.k v1.val
    let shiftedW := w <<< v2.val
    let finalVal := (shiftedW.toNat : FF c)
    finalVal

def evalShr {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  let w : BitVec c.k := BitVec.ofNat c.k v1.val
  let shiftedW := w >>> v2.val
  let finalVal := (shiftedW.toNat : FF c)
  finalVal

def evalAnd {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  let w1 : BitVec c.k := BitVec.ofNat c.k v1.val
  let w2 : BitVec c.k := BitVec.ofNat c.k v2.val
  let andW := w1 &&& w2
  let finalVal := (andW.toNat : FF c)
  finalVal

def evalOr {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  let w1 : BitVec c.k := BitVec.ofNat c.k v1.val
  let w2 : BitVec c.k := BitVec.ofNat c.k v2.val
  let orW := w1 ||| w2
  let finalVal := (orW.toNat : FF c)
  finalVal

def evalXor {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  let w1 : BitVec c.k := BitVec.ofNat c.k v1.val
  let w2 : BitVec c.k := BitVec.ofNat c.k v2.val
  let xorW := w1 ^^^ w2
  let finalVal := (xorW.toNat : FF c)
  finalVal

def evalNot {c : ZKConfig} (v : FF c) : FF c :=
  let w : BitVec c.k := BitVec.ofNat c.k v.val
  let notW := BitVec.not w
  let finalVal := (notW.toNat : FF c)
  finalVal

/- Boolean -/

def evalEq {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if v1 = v2 then 1 else 0

def evalNeq {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if v1 ≠ v2 then 1 else 0

/-
https://project-llzk.github.io/llzk-lib/main/dialects.html

signed_int(f) = f    if 0 <= f < p/2 + 1
    "p/2" here is unsigned integer division rounding towards 0
signed_int(f) = f-p  if p/2 + 1 <= f < p
-/
def toSigned {c : ZKConfig} (x : FF c) : Int :=
  if x.val < c.midpoint then
    (x.val : Int)        -- 0, 1, ... midpoint-1
  else
    (x.val : Int) - c.p  -- -1 (p-1), -2 (p-2), ... -midpoint (p-midpoint)

def evalLt {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if toSigned v1 < toSigned v2 then 1 else 0

def evalGt {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if toSigned v1 > toSigned v2 then 1 else 0

def evalLe {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if toSigned v1 ≤ toSigned v2 then 1 else 0

def evalGe {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if toSigned v1 ≥ toSigned v2 then 1 else 0

def evalBor {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if v1 = 0 && v2 = 0 then 0 else 1

def evalBand {c : ZKConfig} (v1 v2 : FF c) : FF c :=
  if v1 = 0 || v2 = 0 then 0 else 1

def evalBneg {c : ZKConfig} (v : FF c) : FF c :=
  if v = 0 then 1 else 0



/- Functions for evaluating expressions -/
def evalExpr {c : ZKConfig}
  (env : Env c)
  (e : Expr c)
  : Except String (FF c) :=
  match e with
  | .bop op s1 s2 =>
      match evalSimpleExprToFFValue env s1 with
      | Except.error err => Except.error err
      | Except.ok val1 =>
        match evalSimpleExprToFFValue env s2 with
        | Except.error err => Except.error err
        | Except.ok val2 =>
          match op with
          | .add => Except.ok (evalAdd val1 val2)
          | .sub => Except.ok (evalSub val1 val2)
          | .mul => Except.ok (evalMul val1 val2)
          | .div => evalDiv val1 val2
          | .pow => Except.ok (evalPow val1 val2)
          | .uimod => evalUimod (simpleExprToInt s1 val1) (simpleExprToInt s2 val2)
          | .uidiv => evalUidiv (simpleExprToInt s1 val1) (simpleExprToInt s2 val2)
          | .shl => Except.ok (evalShl val1 val2)
          | .shr => Except.ok (evalShr val1 val2)
          | .and => Except.ok (evalAnd val1 val2)
          | .or  => Except.ok (evalOr val1 val2)
          | .xor => Except.ok (evalXor val1 val2)
          | .bor => Except.ok (evalBor val1 val2)
          | .band => Except.ok (evalBand val1 val2)
          | .eq  => Except.ok (evalEq val1 val2)
          | .neq => Except.ok (evalNeq val1 val2)
          | .lt  => Except.ok (evalLt val1 val2)
          | .gt  => Except.ok (evalGt val1 val2)
          | .le  => Except.ok (evalLe val1 val2)
          | .ge  => Except.ok (evalGe val1 val2)
  | .uop op s =>
      match evalSimpleExprToFFValue env s with
      | Except.error err => Except.error err
      | Except.ok val =>
        match op with
        | .neg => Except.ok (evalNeg val)
        | .not => Except.ok (evalNot val)
        | .bneg => Except.ok (evalBneg val)
  | .id s =>
      match evalSimpleExprToFFValue env s with
      | Except.error err => Except.error err
      | Except.ok val => Except.ok (evalId val)

/- A function for evaluating constant expressions -/
def evalConstExpr {c : ZKConfig}
  (_env : Env c)
  (e : Expr c)
  : Except String (FF c) :=
   -- Clear variable environment to ensure constancy
  let env' := emptyEnv c
  evalExpr env' e

/- A function for evaluating conditions -/
def evalCond {c : ZKConfig}
  (env : Env c)
  (cond : Cond c)
  : Except String Bool :=
  match cond with
  | .eq s1 s2 =>
    match evalSimpleExprToFFValue env s1 with
    | Except.error err => Except.error err
    | Except.ok val1 =>
      match evalSimpleExprToFFValue env s2 with
      | Except.error err => Except.error err
      | Except.ok val2 =>
        if val1 = val2 then
          Except.ok true
        else
          Except.ok false

/- Functions for executing simple commands, like assignment, array operations, etc.
   These functions take an environment and a command, and return the new environment
   after executing the command. They can fail if there are errors, like variable not
   found, index out of bounds, etc.
-/

/- assert e: succeeds if e is 1, without changing the environment, and fails otherwise -/
def evalAssert {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (e : SimpleExpr c) : Except String (Env c) :=
  match evalSimpleExprToFFValue env e with
  | Except.error err => Except.error err
  | Except.ok val =>
    if val = 1 then
      Except.ok env
    else
      Except.error s!"Assertion failed: {e} != 1"

/- id := e -/
def evalAssign {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (id : VarID)
  (e : Expr c) : Except String (Env c) :=
  match evalExpr env e with
  | Except.error err => Except.error err
  | Except.ok val =>
    let newEnv := setVar env id (Value.scalar val)
    Except.ok newEnv

/- id := new Array(size) -/
def evalNewArray {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (id : VarID)
  (size : SimpleExpr c)
  : Except String (Env c) :=
  match evalSimpleExprToFFValue env size with
  | Except.error err => Except.error err
  | Except.ok sizeVal =>
    let arr := (List.replicate sizeVal.val (0 : FF c)).toArray -- initialize with zeros
    let newAEnv := setVar env id (Value.array arr)
    Except.ok newAEnv

def evalReadArray {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (out a : VarID)
  (index : SimpleExpr c)
  : Except String (Env c) :=
  match evalSimpleExprToFFValue env index with
  | Except.error err => Except.error err
  | Except.ok indexVal =>
    match getVar env a with
    | Except.ok (Value.array arr) =>
      if h : indexVal.val < arr.size then
        let val := arr[indexVal.val]'h
        let newEnv := setVar env out (Value.scalar val)
        Except.ok newEnv
      else
        Except.error s!"Index out of bounds: {indexVal.val} >= {arr.size}"
    | _ => Except.error s!"Variable '{a}' is not an array"

def evalWriteArray {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (a : VarID)
  (index value : SimpleExpr c)
  : Except String (Env c) :=
  match evalSimpleExprToFFValue env index with
  | Except.error err => Except.error err
  | Except.ok indexVal =>
    match evalSimpleExprToFFValue env value with
    | Except.error err => Except.error err
    | Except.ok valueVal =>
      match getVar env a with
      | Except.ok (Value.array arr) =>
        if h : indexVal.val < arr.size then
          let newArr := Array.set arr indexVal.val valueVal h
          let newAEnv := setVar env a (Value.array newArr)
          Except.ok newAEnv
        else
          Except.error s!"Index out of bounds: {indexVal.val} >= {arr.size}"
      | _ => Except.error s!"Variable '{a}' is not an array"

def evalCopyArray {c : ZKConfig}
  (_md : CmdMD)
  (_gconf : GlobalConfig c)
  (env : Env c)
  (out a : VarID)
  : Except String (Env c) :=
  match getVar env a with
  | Except.ok arr =>
      let newAEnv := setVar env out arr
      Except.ok newAEnv
  | _ => Except.error s!"Variable '{a}' is not an array"


end Corellzk2smt.Language.Core.Semantics.Basic
