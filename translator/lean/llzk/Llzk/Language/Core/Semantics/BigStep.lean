import Llzk.Basic
import Llzk.Language.Core.Syntax.AST
import Llzk.Language.Core.Semantics.Basic
import Llzk.Language.Core.Analysis.DefinedVars
namespace Llzk.Language.Core.Semantics.BigStep

open Llzk.Language.Core.Syntax.AST
open Llzk.Language.Core.Semantics.Basic
open Llzk.Language.Core.Analysis.DefinedVars

mutual

def evalCmd {c : ZKConfig} (cfg : SemConfig c)
    (globals : GlobalEnv c)
    (p : List (FuncWithMD c)) (st : State c) (i : ComWithMD c) : Except String (State c) := do
  match i with
   | .mk md cmd =>
      match cmd with
      | Com.skip => evalSkip st
      | Com.assert e => evalAssert st e
      | Com.assign id e => evalAssign st id e
      | Com.new_array id size => evalNewArray st id size
      | Com.read_array out a index => evalReadArray globals st out a index
      | Com.write_array a index value => evalWriteArray st a index value
      | Com.copy_array out a => evalCopyArray globals st out a
      | Com.if_stmt cond tb eb =>
          let condVal ← evalCond st cond
          if condVal then evalCmds cfg globals p st tb else evalCmds cfg globals p st eb
      | Com.loop_exp rep body =>
          let repVal ← evalSimpleExprToFF st rep
          let loop := (ComWithMD.mk md (Com.loop repVal.val body))
          evalCmd cfg globals p st loop
      | Com.loop (rep+1) body =>
          let st' ← evalCmds cfg globals p st body -- evaluate loop body (1 iteration)
          -- evaluate the rest iterations of loop
          evalCmd cfg globals p st' (ComWithMD.mk md (Com.loop rep body))
      | Com.loop 0 _body =>
          return st
      | Com.func_call outs fname args =>
        let argVals ← evalSimpleExprsToValue st args
        let outVals ← evalFun cfg globals p fname argVals
        let vars_env ← setVars st.vars outs outVals
        let st' := { st with vars := vars_env }
        return st'
termination_by (p.length, numOfLoopExpCom i, sizeOfCom i)
decreasing_by
    all_goals -- in all recursive calls the program remain the same
      apply Prod.Lex.right
    -- recursive call with then-branch
    · have h1 : numOfLoopExpComs tb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- recursive call with else-branch
    · have h1 : numOfLoopExpComs eb ≤ numOfLoopExpComs tb + numOfLoopExpComs eb := by grind
      rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
      · apply Prod.Lex.left
        simp only [numOfLoopExpCom]
        exact h_less
      · simp only [numOfLoopExpCom]
        rw [← h_equal]
        apply Prod.Lex.right
        simp only [sizeOfCom]
        grind
    -- the case of loop_exp
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.left
      grind
    -- the 1st iteration of loop
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.right
      simp only [sizeOfCom]
      grind
    -- the rest of iterations of loop
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.right
      simp only [sizeOfCom]
      grind
    -- function call
    · simp only [numOfLoopExpCom]
      apply Prod.Lex.right
      simp only [sizeOfCom]
      grind


def evalCmds {c : ZKConfig} (cfg : SemConfig c)
    (globals : GlobalEnv c)
    (p : List (FuncWithMD c)) (st : State c) (cmds : List (ComWithMD c)) : Except String (State c) := do
  match cmds with
  | [] => Except.ok st
  | cmd :: rest => do
    let st' ← evalCmd cfg globals p st cmd
    evalCmds cfg globals p st' rest
termination_by (p.length, numOfLoopExpComs cmds, sizeOfComs cmds)
decreasing_by
  -- recursive call on cmd
  · apply Prod.Lex.right
    have h1 : numOfLoopExpCom cmd ≤ numOfLoopExpCom cmd + numOfLoopExpComs rest := by
      grind
    rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
    · apply Prod.Lex.left
      simp only [numOfLoopExpComs]
      exact h_less
    · simp only [numOfLoopExpComs]
      rw [← h_equal]
      apply Prod.Lex.right
      simp only [sizeOfComs]
      grind
  -- recursive call on rest
  · apply Prod.Lex.right
    have h1 : numOfLoopExpComs rest ≤ numOfLoopExpCom cmd + numOfLoopExpComs rest := by
      grind
    rcases Nat.lt_or_eq_of_le h1 with h_less | h_equal
    · apply Prod.Lex.left
      simp only [numOfLoopExpComs]
      exact h_less
    · simp only [numOfLoopExpComs]
      rw [← h_equal]
      apply Prod.Lex.right
      simp only [sizeOfComs]
      grind

def evalFun {c : ZKConfig} (cfg : SemConfig c)
    (globals : GlobalEnv c)
    (p : List (FuncWithMD c)) (fname : FName) (args : List (Value c))
    : Except String (List (Value c)) := do
    match _h_fetch: fetchFunc p fname with
    | Except.error e => Except.error e
    | Except.ok (f, funcs') =>
      match f with
      | .mk _ func =>
      match func with
       | Func.mk _ params rets body =>
        --   let vars_env ← bindInParams (emptyEnv c) params args
           let vars_env ← bindInParams
             (zeroInitEnv (usedVariablesOfFunc globals.contains func)) params args
           let st := ⟨vars_env⟩
           let st' ← evalCmds cfg globals funcs' st body
           let rets ← bindOutParams st'.vars rets
           Except.ok rets
termination_by (p.length, 0 ,0)
decreasing_by
    apply Prod.Lex.left
    apply fetchLT p fname f funcs'
    assumption

end -- mutual

end Llzk.Language.Core.Semantics.BigStep
