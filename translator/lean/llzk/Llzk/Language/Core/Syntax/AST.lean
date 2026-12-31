import Llzk.Basic
import Std.Data.TreeSet.Basic

/- This is a namespace for the core language -/

/- This is the reference to LLZK dialects, where the different
   operations are defined

 https://project-llzk.github.io/llzk-lib/main/dialects.html#felt-dialect

-/
namespace Llzk.Language.Core.Syntax.AST


abbrev VarID := String -- Program variable identifier
abbrev FName := String -- Function name


abbrev VarIDSet := Std.TreeSet VarID
abbrev emptyVarIDSet : VarIDSet := Std.TreeSet.empty

/- toString instance for VarIDSet -/
def VarIDSetToString (s : VarIDSet) : String :=
  let vars := s.toList
  String.intercalate ", " vars

instance : ToString VarIDSet where
  toString s := "{" ++ VarIDSetToString s ++ "}"


/- A structure for command information. It will be mainly used to related
   instructions to the source code, like line numbers, etc. More fields
   can be added later.
-/
structure SrcInfo where
  row : ℕ
  col : ℕ
  deriving Repr, BEq, Inhabited, Ord

structure LivenessInfo where
  live_in : VarIDSet := emptyVarIDSet
  live_out : VarIDSet := emptyVarIDSet
  deriving Repr, BEq, Inhabited

structure CmdMD where
  src_info : SrcInfo
  liveness : LivenessInfo := default
  deriving Repr, BEq, Inhabited

structure FuncMD where
  src_info : SrcInfo
  -- used for functions that we do not want to symbolically execute, if they
  -- are called during symbolic execution we use the concrete execution instead,
  -- thus, they have to have concrete arguments
  no_sym_exec : Bool := false
  liveness : LivenessInfo := default
  deriving Repr, BEq, Inhabited

structure ProgMD where
  deriving Repr, BEq, Inhabited


/- A simple expression is either a variable or a finite field value -/
inductive SimpleExpr (c : ZKConfig) where
  | var (name : VarID) : SimpleExpr c   -- variable
  | val (val : FF c) (orig_val: Int): SimpleExpr c     -- original integer value before conversion to FF
  deriving Repr, BEq, Inhabited


inductive BinOp where
  | add -- addition (arithmetic)
  | sub -- subtraction (arithmetic)
  | mul -- multiplication (arithmetic)
  | div -- division (arithmetic)
  | pow -- exponentiation (arithmetic)
  | uidiv -- unsigned integer division (arithmetic)
  | uimod -- unsigned integer modulo (arithmetic)
  | shl -- shift left (bitwise)
  | shr -- shift right (bitwise)
  | and -- bitwise and (bitwise)
  | or  -- bitwise or (bitwise)
  | xor -- bitwise xor (bitwise)
  | eq  -- equality (boolean)
  | neq -- inequality (boolean)
  | lt  -- less than (boolean)
  | gt  -- greater than (boolean)
  | le  -- less than or equal to (boolean)
  | ge  -- greater than or equal to (boolean)
  | bor -- boolean or (boolean)
  | band -- boolean and (boolean)
  deriving Repr, BEq, Inhabited

inductive UnOp where
  | neg   -- arithmetic negation (arithmetic)
  | not   -- bitwise negation (bitwise)
  | bneg  -- boolean negation (boolean)
  deriving Repr, BEq, Inhabited

/- Expression can be binary or unary operations, where operands are simple expressions -/
inductive Expr (c : ZKConfig) where
  -- arithmetic
  | bop (op : BinOp) (s1 s2 : SimpleExpr c) : Expr c
  | uop (op : UnOp) (s : SimpleExpr c) : Expr c
  | id (s : SimpleExpr c) : Expr c
   deriving Repr, BEq, Inhabited

inductive Cond (c : ZKConfig) where
  | eq (s1 s2 : SimpleExpr c) : Cond c
  deriving Repr, BEq, Inhabited

mutual

/- A data type for command -/
inductive Com (c : ZKConfig) where
  -- in principle `skip` is not needed, we keep so we can augment it with
  -- debugging information if needed in the future, like a list of variables
  -- to print, etc.
  | skip
  -- assert statement, succeeds if e=1, otherwise fails
  | assert (e: SimpleExpr c)
  -- x := e
  | assign (out: VarID) (e : Expr c)
  -- if (cond) {tb} else {eb}
  | if_stmt (cond: Cond c) (tb eb :  List (ComWithMD c))
  -- with (out := e) { body }
  -- e is supposed to be a constant expression, runtime error should be thrown
  -- if it is not. We keep it as Expr for simplicity.
  | loop_exp (rep: SimpleExpr c) (body: List (ComWithMD c))
  -- repeat N { body }
  -- N is supposed to be a natural number
  | loop (rep : ℕ) (body: List (ComWithMD c))
  -- size is supposed to be a constant expression, runtime error should be thrown if it is not.
  | new_array (out: VarID) (size: SimpleExpr c)
  -- out := arr[idx]
  | read_array (out: VarID) (arr: VarID) (idx: SimpleExpr c)
  -- out[idx] := value
  | write_array (arr: VarID) (idx: SimpleExpr c) (value: SimpleExpr c)
  -- out := copy_array arr
  | copy_array (out: VarID) (arr: VarID)
  -- out1, out2, ... := func(args)
  | func_call (outs: List VarID) (fname: FName) (args: List (SimpleExpr c))
   deriving Repr, BEq, Inhabited

/- Adding metadata to commands -/
inductive ComWithMD (c : ZKConfig) : Type
  | mk (md : CmdMD) (cmd : Com c) : ComWithMD c
  deriving Repr, BEq, Inhabited

end

/- A command with metadata -/
--abbrev ComWithMD (c : ZKConfig) := ProgElem (Com c)

/- We have two types: finite field and array -/
inductive VarType where
  | ff
  | array (size : ℕ)
  deriving Repr, BEq, Inhabited

/- A parameter is a pair of variable identifier and its type -/
structure Param where
  name : VarID
  type : VarType
  deriving Repr, BEq, Inhabited

/- A function receives input parameters `params`, executes the whole `body`,
   and returns the variables in `rets`.
-/
inductive Func (c : ZKConfig) where
  | mk (name : FName) (params : List Param)
       (rets : List Param) (body : List (ComWithMD c)) : Func c
  deriving Repr, BEq, Inhabited

/- A function with metadata -/
inductive FuncWithMD (c : ZKConfig) where
  | mk (md : FuncMD) (func : Func c) : FuncWithMD c
  deriving Repr, BEq, Inhabited


abbrev Globals (c : ZKConfig) := List (VarID × List (FF c))

/- A program is a list of functions. Since we forbid recursion, a function can only call
those that precede it in the list (this should be forced in the semantics)
 -/
structure Prog (c : ZKConfig) where
  functions :   List (FuncWithMD c)
  globals : Globals c
  deriving Repr, BEq, Inhabited

/- A program with metadata. It is the top-level element of a program, which includes
   the whole program and the metadata for it. -/
inductive ProgWithMD (c : ZKConfig) where
  | mk (md : ProgMD) (prog : Prog c) : ProgWithMD c
  deriving Repr, BEq, Inhabited

/- Search a function by name. It returns the function and the remaining program,
   which includes the functions that can be called by it. -/
def fetchFunc {c : ZKConfig}
  (p : List (FuncWithMD c)) (fname : FName) : Except String (FuncWithMD c × List (FuncWithMD c)) :=
  match p with
  | [] => Except.error s!"Function {fname} not found in the program"
  | funcWMD :: fs =>
    match funcWMD with
    | .mk _ f =>
    match f with
     | .mk name _ _ _ =>
       if name == fname then
         Except.ok (funcWMD, fs)
       else
         fetchFunc fs fname

/- fetchFunc returns a smaller program -/
theorem fetchLT {c : ZKConfig}
  (p : List (FuncWithMD c)) (fname : FName) (f : FuncWithMD c) (p' : List (FuncWithMD c)) :
  fetchFunc p fname = Except.ok (f, p') → p'.length < p.length := by
  cases p with
  | nil => simp [fetchFunc]
  | cons func fs =>
    match func with
    | .mk _ f' =>
      match f' with
      | .mk name params rets body =>
        simp only [fetchFunc]
        by_cases hname : name = fname
        · simp only [hname]
          simp only [BEq.rfl, List.length_cons]
          simp only [if_true]
          intro h_eq
          injection h_eq with h_inner
          injection h_inner with h_func h_prog
          rw [h_prog]
          apply Nat.le_refl
        · simp only [beq_iff_eq, hname, List.length_cons]
          simp only [if_false]
          intro h1
          have h2 := fetchLT fs fname f p' h1
          apply Nat.lt_of_lt_of_le h2
          apply Nat.le_succ

/- Size of a command and list of commands. They are used to prove termination of
   functions that manipulate programs -/

mutual

def sizeOfCom {c : ZKConfig} (i : ComWithMD c) : Nat :=
  match i with
  | .mk _ info =>
    match info with
    | .skip => 1
    | .if_stmt _ tb eb =>
        1 + sizeOfComs tb + sizeOfComs eb
    | .loop_exp _ body =>
      1 + sizeOfComs body
    | .loop rep body =>
      1 + rep*(1+sizeOfComs body)
    | _ => 1

def sizeOfComs {c : ZKConfig} (cmds : List (ComWithMD c)) : Nat :=
match cmds with
| [] => 0
| cmd::rest => 1 + sizeOfCom cmd + sizeOfComs rest

end -- mutual

/- Number of loop_exp in a command and list of commands. They are used to prove termination of
   functions that manipulate programs -/

mutual

def numOfLoopExpCom {c : ZKConfig} (cmd : ComWithMD c) : Nat :=
  match cmd with
  | .mk _ info =>
    match info with
    | .if_stmt _ tb eb =>
        numOfLoopExpComs tb + numOfLoopExpComs eb
    | .loop_exp _ body =>
      1 + numOfLoopExpComs body
    | .loop _ body =>
      numOfLoopExpComs body
    | _ => 0

def numOfLoopExpComs {c : ZKConfig} (cmds : List (ComWithMD c)) : Nat :=
  match cmds with
  | [] => 0
  | cmd::rest => numOfLoopExpCom cmd + numOfLoopExpComs rest

end -- mutual





end Llzk.Language.Core.Syntax.AST
