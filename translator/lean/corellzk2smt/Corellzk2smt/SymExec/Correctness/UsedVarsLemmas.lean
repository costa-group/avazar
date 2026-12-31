import Corellzk2smt.Language.Core.Analysis.DefinedVars

/-!
Lemmas about the sets of variables of `Analysis/DefinedVars.lean`: `definedVarsCom`/
`definedVarsCmds` are monotone, and the variables that a function defines are among those from
which its initial environment is built, i.e., the variables it uses and the global arrays that
appear in its body (`definedVarsOfFunc_subset_used`).
-/

namespace Corellzk2smt.SymExec.Correctness.UsedVarsLemmas

open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Analysis.DefinedVars

/-- `List.foldl (fun acc id => acc.insert id) vars outs` only ever adds to `vars` -- never drops
    a member. Generic helper for `definedVarsCom`'s `.func_call` case. -/
theorem foldl_insert_var_mono (outs : List VarID) (vars : VarIDSet) (id : VarID)
    (hid : id ∈ vars) : id ∈ outs.foldl (fun acc id' => acc.insert id') vars := by
  induction outs generalizing vars with
  | nil => simpa using hid
  | cons id0 rest ih =>
      simp only [List.foldl_cons]
      exact ih (vars.insert id0) (Std.TreeSet.mem_insert.mpr (Or.inr hid))

/-- `List.foldl (fun acc id => acc.insert id) vars outs` is monotone in its initial set: growing
    `vars1` to `vars2` grows the result the same way. Generic helper for `definedVarsCom`'s
    `.func_call` case. -/
theorem foldl_insert_var_subset_mono (outs : List VarID) (vars1 vars2 : VarIDSet)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) :
    ∀ id, id ∈ outs.foldl (fun acc id' => acc.insert id') vars1 →
      id ∈ outs.foldl (fun acc id' => acc.insert id') vars2 := by
  induction outs generalizing vars1 vars2 with
  | nil => simpa using hsub
  | cons id0 rest ih =>
      simp only [List.foldl_cons]
      exact ih (vars1.insert id0) (vars2.insert id0)
        (fun id hid => Std.TreeSet.mem_insert.mpr
          ((Std.TreeSet.mem_insert.mp hid).imp (fun h => h) (fun h => hsub id h)))

/-- Every element of `outs` itself ends up in `List.foldl (fun acc id => acc.insert id) vars
    outs`, regardless of the starting `vars` -- the dual of `foldl_insert_var_mono` (which shows
    pre-existing members survive). Generic helper for `definedVarsCom`'s `.func_call` case. -/
theorem mem_foldl_insert_var (outs : List VarID) (vars : VarIDSet) (id : VarID)
    (hmem : id ∈ outs) : id ∈ outs.foldl (fun acc id' => acc.insert id') vars := by
  induction outs generalizing vars with
  | nil => exact absurd hmem List.not_mem_nil
  | cons id0 rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with heq | hmem'
      · rw [heq]
        exact foldl_insert_var_mono rest (vars.insert id0) id0 Std.TreeSet.mem_insert_self
      · exact ih (vars.insert id0) hmem'

mutual

/-- `definedVarsCom`/`definedVarsCmds` only ever add to their accumulator, never drop a member --
    needed so that, at each recursive step of a `seCmds_domain_of_defined`-style induction, the
    *sub*-command's own defined-vars precondition (built from a *bigger* accumulator, e.g.
    `definedVarsCmds vars tb` when processing `eb`) can be related back to the *original*
    accumulator (`vars`) it was built from. -/
theorem definedVarsCom_mono {c : ZKConfig} (cmd : Com c) (vars : VarIDSet) (id : VarID)
    (hid : id ∈ vars) : id ∈ definedVarsCom vars cmd := by
  cases cmd with
  | assert _ => simp only [definedVarsCom]; exact hid
  | assign id' _ => simp only [definedVarsCom]; exact Std.TreeSet.mem_insert.mpr (Or.inr hid)
  | if_stmt _ tb eb =>
      simp only [definedVarsCom]
      exact definedVarsCmds_mono eb (definedVarsCmds vars tb) id
        (definedVarsCmds_mono tb vars id hid)
  | loop_exp _ body => simp only [definedVarsCom]; exact definedVarsCmds_mono body vars id hid
  | loop _ body => simp only [definedVarsCom]; exact definedVarsCmds_mono body vars id hid
  | new_array id' _ => simp only [definedVarsCom]; exact Std.TreeSet.mem_insert.mpr (Or.inr hid)
  | read_array id' _ _ => simp only [definedVarsCom]; exact Std.TreeSet.mem_insert.mpr (Or.inr hid)
  | write_array _ _ _ => simp only [definedVarsCom]; exact hid
  | copy_array dst _ => simp only [definedVarsCom]; exact Std.TreeSet.mem_insert.mpr (Or.inr hid)
  | func_call outs _ _ =>
      simp only [definedVarsCom]
      exact foldl_insert_var_mono outs vars id hid

theorem definedVarsCmds_mono {c : ZKConfig} (cmds : List (ComWithMD c)) (vars : VarIDSet)
    (id : VarID) (hid : id ∈ vars) : id ∈ definedVarsCmds vars cmds := by
  cases cmds with
  | nil => simpa only [definedVarsCmds] using hid
  | cons i rest =>
      cases i with
      | mk _ cmd =>
          simp only [definedVarsCmds]
          exact definedVarsCmds_mono rest (definedVarsCom vars cmd) id
            (definedVarsCom_mono cmd vars id hid)

end

mutual

/-- `definedVarsCom`/`definedVarsCmds` are monotone in their initial accumulator: growing `vars1`
    to `vars2` (as sets) grows the result the same way. Lets a `seCmds_domain_of_defined`-style
    induction lift a defined-vars precondition proved against a smaller accumulator up to a
    bigger one it's actually needed against (e.g. `definedVarsCmds vars tb`'s membership, via
    `definedVarsCom_mono`, into `eb`'s own precondition over `definedVarsCmds (definedVarsCmds
    vars tb) eb`). -/
theorem definedVarsCom_subset_mono {c : ZKConfig} (cmd : Com c) (vars1 vars2 : VarIDSet)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) :
    ∀ id, id ∈ definedVarsCom vars1 cmd → id ∈ definedVarsCom vars2 cmd := by
  cases cmd with
  | assert _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact hsub id hid
  | assign id' _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact Std.TreeSet.mem_insert.mpr
        ((Std.TreeSet.mem_insert.mp hid).imp (fun h => h) (fun h => hsub id h))
  | if_stmt _ tb eb =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_mono eb (definedVarsCmds vars1 tb) (definedVarsCmds vars2 tb)
        (definedVarsCmds_subset_mono tb vars1 vars2 hsub) id hid
  | loop_exp _ body =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_mono body vars1 vars2 hsub id hid
  | loop _ body =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_mono body vars1 vars2 hsub id hid
  | new_array id' _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact Std.TreeSet.mem_insert.mpr
        ((Std.TreeSet.mem_insert.mp hid).imp (fun h => h) (fun h => hsub id h))
  | read_array id' _ _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact Std.TreeSet.mem_insert.mpr
        ((Std.TreeSet.mem_insert.mp hid).imp (fun h => h) (fun h => hsub id h))
  | write_array _ _ _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact hsub id hid
  | copy_array dst _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact Std.TreeSet.mem_insert.mpr
        ((Std.TreeSet.mem_insert.mp hid).imp (fun h => h) (fun h => hsub id h))
  | func_call outs _ _ =>
      intro id hid
      simp only [definedVarsCom] at hid ⊢
      exact foldl_insert_var_subset_mono outs vars1 vars2 hsub id hid

theorem definedVarsCmds_subset_mono {c : ZKConfig} (cmds : List (ComWithMD c))
    (vars1 vars2 : VarIDSet) (hsub : ∀ id, id ∈ vars1 → id ∈ vars2) :
    ∀ id, id ∈ definedVarsCmds vars1 cmds → id ∈ definedVarsCmds vars2 cmds := by
  cases cmds with
  | nil =>
      intro id hid
      simpa only [definedVarsCmds] using hsub id hid
  | cons i rest =>
      cases i with
      | mk _ cmd =>
          intro id hid
          simp only [definedVarsCmds] at hid ⊢
          exact definedVarsCmds_subset_mono rest (definedVarsCom vars1 cmd)
            (definedVarsCom vars2 cmd) (definedVarsCom_subset_mono cmd vars1 vars2 hsub) id hid

end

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

/-- Every member of `List.foldl (fun acc id => acc.insert id) vars outs` comes from `outs` or
    from `vars`. -/
theorem mem_of_mem_foldl_insert_var (outs : List VarID) (vars : VarIDSet) (id : VarID)
    (h : id ∈ outs.foldl (fun acc id' => acc.insert id') vars) : id ∈ outs ∨ id ∈ vars := by
  induction outs generalizing vars with
  | nil => exact Or.inr h
  | cons id0 rest ih =>
      rcases ih (vars.insert id0) h with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · rcases Std.TreeSet.mem_insert.mp h1 with h2 | h2
        · exact Or.inl (Std.compare_eq_iff_eq.mp h2 ▸ List.mem_cons_self)
        · exact Or.inr h2

theorem mem_insert_or {P : VarID → Prop} (vars1 vars2 : VarIDSet) (y id : VarID)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2 ∨ P id) (h : id ∈ vars1.insert y) :
    id ∈ vars2.insert y ∨ P id := by
  rcases Std.TreeSet.mem_insert.mp h with h1 | h1
  · exact Or.inl (Std.TreeSet.mem_insert.mpr (Or.inl h1))
  · exact (hsub id h1).imp_left (fun h2 => Std.TreeSet.mem_insert.mpr (Or.inr h2))

mutual

/-- A command uses all the variables it defines. The starting sets may differ in variables that
    satisfy `P` (below: the parameters and the return variables). -/
theorem definedVarsCom_subset_used {c : ZKConfig} {P : VarID → Prop} (cmd : Com c)
    (vars1 vars2 : VarIDSet) (hsub : ∀ id, id ∈ vars1 → id ∈ vars2 ∨ P id) :
    ∀ id, id ∈ definedVarsCom vars1 cmd → id ∈ usedVarsCom vars2 cmd ∨ P id := by
  intro id hid
  cases cmd with
  | assert e =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (hsub id hid).imp_left (usedVarsSimpleExpr_mono e _ id)
  | assign x e =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (mem_insert_or _ _ x id hsub hid).imp_left (usedVarsExpr_mono e _ id)
  | if_stmt cond tb eb =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used eb _ _ (definedVarsCmds_subset_used tb _ _
        (fun id' h => (hsub id' h).imp_left (usedVarsCond_mono cond vars2 id'))) id hid
  | loop_exp rep body =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used body _ _
        (fun id' h => (hsub id' h).imp_left (usedVarsSimpleExpr_mono rep vars2 id')) id hid
  | loop _ body =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact definedVarsCmds_subset_used body _ _ hsub id hid
  | new_array x size =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (mem_insert_or _ _ x id hsub hid).imp_left (usedVarsSimpleExpr_mono size _ id)
  | read_array x arr idx =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (mem_insert_or _ _ x id hsub hid).imp_left (fun h =>
        usedVarsSimpleExpr_mono idx _ id (Std.TreeSet.mem_insert.mpr (Or.inr h)))
  | write_array arr idx value =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (hsub id hid).imp_left (fun h => usedVarsSimpleExpr_mono value _ id
        (usedVarsSimpleExpr_mono idx _ id (Std.TreeSet.mem_insert.mpr (Or.inr h))))
  | copy_array dst src =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      exact (mem_insert_or _ _ dst id hsub hid).imp_left (fun h =>
        Std.TreeSet.mem_insert.mpr (Or.inr h))
  | func_call outs _ args =>
      simp only [definedVarsCom, usedVarsCom] at hid ⊢
      rcases mem_of_mem_foldl_insert_var outs vars1 id hid with h | h
      · exact Or.inl (usedVarsSimpleExprs_mono args _ id (mem_foldl_insert_var outs vars2 id h))
      · exact (hsub id h).imp_left (fun h' =>
          usedVarsSimpleExprs_mono args _ id (foldl_insert_var_mono outs vars2 id h'))

theorem definedVarsCmds_subset_used {c : ZKConfig} {P : VarID → Prop}
    (cmds : List (ComWithMD c)) (vars1 vars2 : VarIDSet)
    (hsub : ∀ id, id ∈ vars1 → id ∈ vars2 ∨ P id) :
    ∀ id, id ∈ definedVarsCmds vars1 cmds → id ∈ usedVarsCmds vars2 cmds ∨ P id := by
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

/-- `foldl_insert_var_mono`, `mem_foldl_insert_var` and `mem_of_mem_foldl_insert_var` for the
    names of a list of parameters. -/
theorem mem_foldl_insert_param (ps : List Param) (vars : VarIDSet) (id : VarID) :
    id ∈ ps.foldl (fun acc p => acc.insert p.name) vars ↔ id ∈ ps.map (·.name) ∨ id ∈ vars := by
  rw [← List.foldl_map (f := fun (p : Param) => p.name)
    (g := fun (acc : VarIDSet) id => acc.insert id)]
  exact ⟨mem_of_mem_foldl_insert_var _ vars id, fun h => h.elim
    (mem_foldl_insert_var _ vars id) (foldl_insert_var_mono _ vars id)⟩

/-- A variable that a function defines is either one of the variables it uses, or the name of a
    global array that appears in its body. -/
theorem definedVarsOfFunc_subset_used {c : ZKConfig} (isGlob : VarID → Bool) (f : Func c)
    (id : VarID) (hid : id ∈ definedVarsOfFunc f) :
    id ∈ usedVariablesOfFunc isGlob f ∨ (isGlob id = true ∧ id ∈ namesInBodyOfFunc f) := by
  cases f with
  | mk name params rets body =>
      simp only [definedVarsOfFunc, usedVariablesOfFunc, namesInBodyOfFunc] at hid ⊢
      have h := definedVarsCmds_subset_used (vars2 := emptyVarIDSet)
        (P := fun id => id ∈ params.map (·.name) ∨ id ∈ rets.map (·.name)) body _
        (fun id' h' => by
          rcases (mem_foldl_insert_param params _ id').mp h' with h1 | h1
          · exact Or.inr (Or.inl h1)
          · rcases (mem_foldl_insert_param rets _ id').mp h1 with h2 | h2
            · exact Or.inr (Or.inr h2)
            · exact Or.inl h2) id hid
      rw [mem_foldl_insert_param, mem_foldl_insert_param]
      rcases h with h | h | h
      · cases hg : isGlob id with
        | true => exact Or.inr ⟨rfl, h⟩
        | false =>
            refine Or.inl (Or.inr (Or.inr ?_))
            simpa [Std.TreeSet.mem_filter, hg] using h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))

/-- The variables defined by the body of a function are among those defined by the function. -/
theorem definedVarsCmds_subset_definedVarsOfFunc {c : ZKConfig} (name : FName)
    (params rets : List Param) (body : List (ComWithMD c)) (id : VarID)
    (hid : id ∈ definedVarsCmds (params.foldl (fun acc p => acc.insert p.name) emptyVarIDSet)
      body) : id ∈ definedVarsOfFunc (Func.mk name params rets body) := by
  simp only [definedVarsOfFunc]
  refine definedVarsCmds_subset_mono body _ _ (fun id' h => ?_) id hid
  exact (mem_foldl_insert_param params _ id').mpr
    (((mem_foldl_insert_param params _ id').mp h).imp_right
      (fun h' => absurd h' Std.TreeSet.not_mem_emptyc))

end Corellzk2smt.SymExec.Correctness.UsedVarsLemmas
