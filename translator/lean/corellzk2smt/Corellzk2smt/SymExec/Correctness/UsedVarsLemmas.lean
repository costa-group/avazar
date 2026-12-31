import Corellzk2smt.Language.Core.Analysis.DefinedVars

/-!
`definedVarsOfFunc f ⊆ usedVariablesOfFunc f`: the initial environment of a function is built from
the variables it uses, and the proofs need it to contain the variables it defines.
-/

namespace Corellzk2smt.SymExec.Correctness.UsedVarsLemmas

open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Analysis.DefinedVars

theorem usedVarsSimpleExpr_mono {c : ZKConfig} (s : SimpleExpr c) (vars : VarIDSet) (id : VarID)
    (hid : id ∈ vars) : id ∈ usedVarsSimpleExpr vars s := by
  cases s with
  | var _ => exact Std.TreeSet.mem_insert.mpr (Or.inr hid)
  | val _ _ => exact hid

theorem usedVarsSimpleExprs_mono {c : ZKConfig} (ss : List (SimpleExpr c)) (vars : VarIDSet)
    (id : VarID) (hid : id ∈ vars) : id ∈ usedVarsSimpleExprs vars ss := by
  unfold usedVarsSimpleExprs
  induction ss generalizing vars with
  | nil => exact hid
  | cons s rest ih => exact ih _ (usedVarsSimpleExpr_mono s vars id hid)

theorem usedVarsExpr_mono {c : ZKConfig} (e : Expr c) (vars : VarIDSet) (id : VarID)
    (hid : id ∈ vars) : id ∈ usedVarsExpr vars e := by
  cases e with
  | bop _ s1 s2 =>
      exact usedVarsSimpleExpr_mono s2 _ id (usedVarsSimpleExpr_mono s1 vars id hid)
  | uop _ s => exact usedVarsSimpleExpr_mono s vars id hid
  | id s => exact usedVarsSimpleExpr_mono s vars id hid

theorem usedVarsCond_mono {c : ZKConfig} (cond : Cond c) (vars : VarIDSet) (id : VarID)
    (hid : id ∈ vars) : id ∈ usedVarsCond vars cond := by
  cases cond with
  | eq s1 s2 => exact usedVarsSimpleExpr_mono s2 _ id (usedVarsSimpleExpr_mono s1 vars id hid)

/-- `x ∈ s.insert y` whenever `x ∈ s'.insert y` and `s' ⊆ s`. -/
theorem mem_insert_of_subset (vars1 vars2 : VarIDSet) (y id : VarID)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) (h : id ∈ vars1.insert y) : id ∈ vars2.insert y :=
  Std.TreeSet.mem_insert.mpr ((Std.TreeSet.mem_insert.mp h).imp (fun h => h) (hsub id))

mutual

/-- A command uses all the variables it defines (relative to any starting sets). -/
theorem definedVarsCom_subset_used {c : ZKConfig} (cmd : Com c) (vars1 vars2 : VarIDSet)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) :
    ∀ id, id ∈ definedVarsCom vars1 cmd → id ∈ usedVarsCom vars2 cmd := by
  intro id hid
  cases cmd with
  | assign x e =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact usedVarsExpr_mono e _ id (mem_insert_of_subset _ _ x id hsub hid)
  | if_stmt cond tb eb =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used eb _ _ (definedVarsCmds_subset_used tb _ _
        (fun id' h => usedVarsCond_mono cond vars2 id' (hsub id' h))) id hid
  | loop_exp rep body =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used body _ _
        (fun id' h => usedVarsSimpleExpr_mono rep vars2 id' (hsub id' h)) id hid
  | loop _ body =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used body _ _ hsub id hid
  | new_array x size =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact usedVarsSimpleExpr_mono size _ id (mem_insert_of_subset _ _ x id hsub hid)
  | read_array x arr idx =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact usedVarsSimpleExpr_mono idx _ id
        (Std.TreeSet.mem_insert.mpr (Or.inr (mem_insert_of_subset _ _ x id hsub hid)))
  | write_array arr idx value =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact usedVarsSimpleExpr_mono value _ id (usedVarsSimpleExpr_mono idx _ id
        (Std.TreeSet.mem_insert.mpr (Or.inr (hsub id hid))))
  | copy_array dst src =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact Std.TreeSet.mem_insert.mpr (Or.inr (mem_insert_of_subset _ _ dst id hsub hid))
  | func_call outs _ args =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact usedVarsSimpleExprs_mono args _ id
        (foldl_insert_var_subset_mono outs vars1 vars2 hsub id hid)

theorem definedVarsCmds_subset_used {c : ZKConfig} (cmds : List (ComWithMD c))
    (vars1 vars2 : VarIDSet) (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) :
    ∀ id, id ∈ definedVarsCmds vars1 cmds → id ∈ usedVarsCmds vars2 cmds := by
  intro id hid
  cases cmds with
  | nil =>
      simp only [definedVarsCmds, usedVarsCmds] at hid ⊢
      exact hsub id hid
  | cons i rest =>
      cases i with
      | mk _ cmd =>
          simp only [definedVarsCmds, usedVarsCmds] at hid ⊢
          exact definedVarsCmds_subset_used rest _ _
            (definedVarsCom_subset_used cmd vars1 vars2 hsub) id hid

end

theorem definedVarsOfFunc_subset_used {c : ZKConfig} (f : Func c) (id : VarID)
    (hid : id ∈ definedVarsOfFunc f) : id ∈ usedVariablesOfFunc f := by
  cases f with
  | mk name params rets body =>
      simp only [definedVarsOfFunc, usedVariablesOfFunc] at hid ⊢
      have h := definedVarsCmds_subset_used body _ _ (fun _ h => h) id hid
      rw [← List.foldl_map (f := fun (p : Param) => p.name)
        (g := fun (acc : VarIDSet) id => acc.insert id)]
      exact foldl_insert_var_mono _ _ id h

end Corellzk2smt.SymExec.Correctness.UsedVarsLemmas
