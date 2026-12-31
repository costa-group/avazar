import Corellzk2smt.SymExec.Correctness.Lemmas
import Corellzk2smt.SymExec.Correctness.FuncCallCorrectness
import Corellzk2smt.SymExec.Correctness.FuncCorrectness
import Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness

/-!
Correctness statements for the four array operations in `SymExec/ArrayCmds.lean`
(`seNewArray`/`seReadArray`/`seWriteArray`/`seCopyArray`) against their concrete counterparts in
`Language/Core/Semantics/Basic.lean`. See `SimpleCmdCorrectness.lean`, which composes these together with `AssignmentCorrectness.lean`'s
theorem into `H_simple_holds`.
-/

namespace Corellzk2smt.SymExec.Correctness.ArrayCmdsCorrectness

open Corellzk2smt.Config
open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Semantics.Basic
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.SymExec.BigStep
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.FFConstraints.Satisfiability
open Corellzk2smt.FFConstraints.Lemmas
open Corellzk2smt.SymExec.Correctness.Lemmas
open Corellzk2smt.SymExec.Correctness.FuncCallCorrectness
open Corellzk2smt.SymExec.Correctness.FuncCorrectness
open Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness

/-- Every element of `List.replicate n a` is (definitionally) `a`. -/
private theorem eq_of_mem_replicate {α : Type} (n : Nat) (a x : α)
    (hx : x ∈ List.replicate n a) : x = a := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
      rw [List.replicate_succ, List.mem_cons] at hx
      rcases hx with h | h
      · exact h
      · exact ih h

/-- A brand new all-zero-constant array (as built by both `seNewArray`/`evalNewArray`) never
    contributes any constraint variable -- every element is `.const 0`, and `simpleValVars` of a
    constant is empty. -/
private theorem symValVars_replicate_const_array {c : ZKConfig} (n : Nat) (v' : FF c) (var : Var)
    (hv : var ∈ symValVars (SymValue.array (List.replicate n (SimpleSymVal.const v')).toArray)) :
    False := by
  simp only [symValVars] at hv
  rw [← Array.foldl_toList, List.toList_toArray] at hv
  rcases foldl_union_mem_elim simpleValVars (List.replicate n (SimpleSymVal.const v'))
      emptyVarSet var hv with h | h
  · exact absurd h Std.TreeSet.not_mem_emptyc
  · obtain ⟨x, hx, hvx⟩ := h
    rw [eq_of_mem_replicate n (SimpleSymVal.const v') x hx] at hvx
    simp only [simpleValVars] at hvx
    exact absurd hvx Std.TreeSet.not_mem_emptyc

/-- The symbolic all-zero-constant array matches the concrete all-zero array, for any
    assignment: pointwise, every `.const 0` matches `(0 : FF c)` regardless of the assignment. -/
private theorem symValMatches_replicate_const_array {c : ZKConfig} (assignment : Assignment c)
    (n : Nat) (v : FF c) :
    symValMatches assignment
      (SymValue.array (List.replicate n (SimpleSymVal.const v)).toArray)
      (Value.array (List.replicate n v).toArray) := by
  simp only [symValMatches, List.toList_toArray]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      exact List.Forall₂.cons (by simp [simpleValMatches]) ih

-- ---------------------------------------------------------------------------
-- Helpers for `seNewArray`'s `new_var_array_new` branch: `size` fresh vars, each tied to `0` via
-- its own equation, conjoined. All of these are stated over a plain `List.range size`-indexed
-- formula (`newArrayEqf`), then bridged back to `seNewArray`'s own "`elems.zip ids`" construction
-- (mirroring `mintFreshRetWithEq`'s array-branch shape) via `seNewArray_eqf_eq` -- the bridge is
-- needed since `elems` is always the same constant `SimpleSymVal.const 0` here, collapsing the
-- zip against a `List.range`-indexed list down to a single map.
-- ---------------------------------------------------------------------------

/-- The conjunction of `size` equations `var (nv+i) = 0`, `i < size`. -/
def newArrayEqf {c : ZKConfig} (nv size : Nat) : FFFormula c :=
  ((List.range size).map (fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c)))).foldr
    FFFormula.and FFFormula.true

/-- Zipping a constant-valued list against a `List.range`-indexed one collapses to a single map --
    lets `seNewArray`'s own `elems.zip ids` construction (`elems` always `SimpleSymVal.const 0`
    here) be rewritten down to `newArrayEqf`'s simpler shape. -/
private theorem zip_range_replicate_const {c : ZKConfig} (v : FF c) :
    ∀ (size nv : Nat),
      ((List.replicate size (SimpleSymVal.const v)).zip
          ((List.range size).map (fun i => nv + i))) =
        (List.range size).map (fun i => (SimpleSymVal.const v, nv + i)) := by
  intro size
  induction size with
  | zero => intro nv; simp
  | succ size ih =>
      intro nv
      have hcongr1 : (List.range size).map ((fun i => nv + i) ∘ Nat.succ) =
          (List.range size).map (fun i => nv + 1 + i) := by
        apply List.map_congr_left; intro i _; show nv + (i + 1) = nv + 1 + i; omega
      have hcongr2 : (List.range size).map
          ((fun i => (SimpleSymVal.const v, nv + i)) ∘ Nat.succ) =
          (List.range size).map (fun i => (SimpleSymVal.const v, nv + 1 + i)) := by
        apply List.map_congr_left; intro i _
        show (SimpleSymVal.const v, nv + (i + 1)) = (SimpleSymVal.const v, nv + 1 + i)
        congr 1; omega
      rw [List.replicate_succ, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, hcongr1, hcongr2]
      rw [List.zip_cons_cons, ih (nv + 1)]

/-- `seNewArray`'s `eqf` (the `new_var_array_new` branch's own construction) is `newArrayEqf`. -/
theorem seNewArray_eqf_eq {c : ZKConfig} (nv size : Nat) :
    (((List.replicate size (SimpleSymVal.const (0 : FF c))).zip
        ((List.range size).map (fun i => nv + i))).map
      (fun p => FFFormula.eq (FFTerm.var p.2) (simpleSymValToTerm p.1))).foldr
      FFFormula.and FFFormula.true = newArrayEqf nv size := by
  rw [zip_range_replicate_const 0 size nv]
  simp only [List.map_map, newArrayEqf]
  congr 1

/-- Soundness of `newArrayEqf`: if the assignment already reads back `0` on the whole block, the
    conjunction evaluates to `true`. -/
private theorem newArrayEqf_sound {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c))
    (assign : Assignment c) :
    ∀ (nv size : Nat), (∀ i, i < size → assign.ff (nv + i) = 0) →
      evalFormula gconf assign (newArrayEqf (c := c) nv size) ms = Except.ok true := by
  intro nv size
  induction size generalizing nv with
  | zero => intro _; simp [newArrayEqf, evalFormula]
  | succ size ih =>
      intro hrange
      have h0 := hrange 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrange' : ∀ i, i < size → assign.ff (nv + 1 + i) = 0 := by
        intro i hi
        have h1 := hrange (i + 1) (by omega)
        have hnat : nv + (i + 1) = nv + 1 + i := by omega
        rwa [hnat] at h1
      have hih := ih (nv + 1) hrange'
      have hcongr : (List.range size).map
          ((fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c))) ∘ Nat.succ) =
          (List.range size).map (fun i =>
            FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))) := by
        apply List.map_congr_left; intro i _
        show FFFormula.eq (FFTerm.var (nv + (i + 1))) (FFTerm.val (0 : FF c)) =
          FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))
        have hi_eq : nv + (i + 1) = nv + 1 + i := by omega
        rw [hi_eq]
      simp only [newArrayEqf, List.range_succ_eq_map, List.map_cons, List.map_map, hcongr,
        List.foldr_cons]
      simp only [newArrayEqf] at hih
      simp [evalFormula, evalTerm, Nat.add_zero, h0, hih]

/-- Converse of `newArrayEqf_sound`. -/
private theorem newArrayEqf_complete {c : ZKConfig} (gconf : GlobalConfig c)
    (ms : List (FFMacro c)) (assign : Assignment c) :
    ∀ (nv size : Nat),
      evalFormula gconf assign (newArrayEqf (c := c) nv size) ms = Except.ok true →
      ∀ i, i < size → assign.ff (nv + i) = 0 := by
  intro nv size
  induction size generalizing nv with
  | zero => intro _ i hi; omega
  | succ size ih =>
      intro heval i hi
      have hcongr : (List.range size).map
          ((fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c))) ∘ Nat.succ) =
          (List.range size).map (fun i =>
            FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))) := by
        apply List.map_congr_left; intro i _
        show FFFormula.eq (FFTerm.var (nv + (i + 1))) (FFTerm.val (0 : FF c)) =
          FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))
        have hi_eq : nv + (i + 1) = nv + 1 + i := by omega
        rw [hi_eq]
      simp only [newArrayEqf, List.range_succ_eq_map, List.map_cons, List.map_map, hcongr,
        List.foldr_cons, Nat.add_zero] at heval
      set eqf : FFFormula c := FFFormula.eq (FFTerm.var nv) (FFTerm.val (0 : FF c))
        with heqf_def
      set restf : FFFormula c :=
        List.foldr FFFormula.and FFFormula.true
          (List.map (fun i => FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c)))
            (List.range size))
        with hrestf_def
      clear_value eqf restf
      simp only [evalFormula] at heval
      cases heq1 : evalFormula gconf assign eqf ms with
      | error e' => rw [heq1] at heval; simp at heval
      | ok b1 =>
        rw [heq1] at heval
        cases heq2 : evalFormula gconf assign restf ms with
        | error e'' => rw [heq2] at heval; simp at heval
        | ok b2 =>
          rw [heq2] at heval
          simp only [Except.ok.injEq] at heval
          have hb1 : b1 = true := by by_contra hcon; simp [hcon] at heval
          have hb2 : b2 = true := by by_contra hcon; simp [hcon] at heval
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              rw [heqf_def] at heq1
              simp only [evalFormula] at heq1
              cases ht1 : evalTerm gconf assign (FFTerm.var nv) ms with
              | error e3 => rw [ht1] at heq1; simp at heq1
              | ok ta =>
                rw [ht1] at heq1
                cases ht2 : evalTerm gconf assign (FFTerm.val (0 : FF c)) ms with
                | error e4 => rw [ht2] at heq1; simp at heq1
                | ok tb =>
                  rw [ht2] at heq1
                  simp only [Except.ok.injEq] at heq1
                  rw [hb1] at heq1
                  have htab' : ta = tb := by
                    have hsymm := heq1.symm
                    simpa using hsymm
                  have hta : assign.ff nv = ta := by
                    simp only [evalTerm] at ht1; injection ht1
                  have htb : (0 : FF c) = tb := by simp only [evalTerm] at ht2; injection ht2
                  rw [hta, htab', ← htb]
          | succ i =>
              have heval2 : evalFormula gconf assign restf ms = Except.ok true :=
                heq2.trans (congrArg Except.ok hb2)
              rw [hrestf_def] at heval2
              have hind := ih (nv + 1) heval2 i (by omega)
              have hnat : nv + 1 + i = nv + (i + 1) := by omega
              rwa [hnat] at hind

/-- Every var mentioned by `newArrayEqf nv size` is one of the `size` fresh tie-back vars
    themselves -- the constant `0` on the other side of each equation contributes no vars. -/
private theorem newArrayEqf_vars_range {c : ZKConfig} :
    ∀ (nv size : Nat) (v' : Var),
      v' ∈ (ffVarsOfFormula (newArrayEqf (c := c) nv size) ∪
            bVarsOfFormula (newArrayEqf (c := c) nv size)) →
      ∃ i, i < size ∧ v' = Var.ffv (nv + i) := by
  intro nv size
  induction size generalizing nv with
  | zero => intro v' hv'; simp [newArrayEqf, ffVarsOfFormula, bVarsOfFormula] at hv'
  | succ size ih =>
      intro v' hv'
      have hcongr : (List.range size).map
          ((fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c))) ∘ Nat.succ) =
          (List.range size).map (fun i =>
            FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))) := by
        apply List.map_congr_left; intro i _
        show FFFormula.eq (FFTerm.var (nv + (i + 1))) (FFTerm.val (0 : FF c)) =
          FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))
        have hi_eq : nv + (i + 1) = nv + 1 + i := by omega
        rw [hi_eq]
      simp only [newArrayEqf, List.range_succ_eq_map, List.map_cons, List.map_map, hcongr,
        List.foldr_cons, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
        Nat.add_zero] at hv'
      rcases hv' with (h1 | h1) | (h1 | h1)
      · simp only [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff] at h1
        rcases h1 with h1 | h1
        · rcases Std.TreeSet.mem_insert.mp h1 with heq | hmem
          · exact ⟨0, by omega, by rw [← Var_compare_eq_iff_eq.mp heq, Nat.add_zero]⟩
          · exact absurd hmem Std.TreeSet.not_mem_emptyc
        · exact absurd h1 Std.TreeSet.not_mem_emptyc
      · have hih := ih (nv + 1) v'
        simp only [newArrayEqf] at hih
        obtain ⟨i, hi, hveq⟩ := hih (Std.TreeSet.mem_union_iff.mpr (Or.inl h1))
        refine ⟨i + 1, by omega, ?_⟩
        rw [hveq]
        have hnat : nv + 1 + i = nv + (i + 1) := by omega
        rw [hnat]
      · simp only [bVarsOfFormula, bVarsOfTerm, Std.TreeSet.mem_union_iff] at h1
        rcases h1 with h1 | h1 <;> exact absurd h1 Std.TreeSet.not_mem_emptyc
      · have hih := ih (nv + 1) v'
        simp only [newArrayEqf] at hih
        obtain ⟨i, hi, hveq⟩ := hih (Std.TreeSet.mem_union_iff.mpr (Or.inr h1))
        refine ⟨i + 1, by omega, ?_⟩
        rw [hveq]
        have hnat : nv + 1 + i = nv + (i + 1) := by omega
        rw [hnat]

/-- Forward direction / converse of `newArrayEqf_vars_range`: every one of the `size` fresh
    tie-back vars is actually mentioned by `newArrayEqf nv size`. -/
private theorem newArrayEqf_vars_mem {c : ZKConfig} :
    ∀ (nv size i : Nat), i < size →
      Var.ffv (nv + i) ∈ ffVarsOfFormula (newArrayEqf (c := c) nv size) := by
  intro nv size
  induction size generalizing nv with
  | zero => intro i hi; omega
  | succ size ih =>
      intro i hi
      have hcongr : (List.range size).map
          ((fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c))) ∘ Nat.succ) =
          (List.range size).map (fun i =>
            FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))) := by
        apply List.map_congr_left; intro i _
        show FFFormula.eq (FFTerm.var (nv + (i + 1))) (FFTerm.val (0 : FF c)) =
          FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))
        have hi_eq : nv + (i + 1) = nv + 1 + i := by omega
        rw [hi_eq]
      simp only [newArrayEqf, List.range_succ_eq_map, List.map_cons, List.map_map, hcongr,
        List.foldr_cons, ffVarsOfFormula]
      cases i with
      | zero =>
          apply Std.TreeSet.mem_union_of_left
          simp only [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff]
          exact Or.inl (Std.TreeSet.mem_insert_self ..)
      | succ i =>
          apply Std.TreeSet.mem_union_of_right
          have hind := ih (nv + 1) i (by omega)
          simp only [newArrayEqf] at hind
          have hnat : nv + (i + 1) = nv + 1 + i := by omega
          rw [hnat]
          exact hind

/-- `newArrayEqf` never mentions a macro call -- built purely from `.eq`/`.and`/`.true`. -/
theorem newArrayEqf_names_below {c : ZKConfig} (nv size : Nat) (badName : String) :
    FormulaNamesBelow (newArrayEqf (c := c) nv size) badName := by
  induction size generalizing nv with
  | zero => simp only [newArrayEqf, List.range_zero, List.map_nil, List.foldr_nil]; trivial
  | succ size ih =>
      have hcongr : (List.range size).map
          ((fun i => FFFormula.eq (FFTerm.var (nv + i)) (FFTerm.val (0 : FF c))) ∘ Nat.succ) =
          (List.range size).map (fun i =>
            FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))) := by
        apply List.map_congr_left; intro i _
        show FFFormula.eq (FFTerm.var (nv + (i + 1))) (FFTerm.val (0 : FF c)) =
          FFFormula.eq (FFTerm.var (nv + 1 + i)) (FFTerm.val (0 : FF c))
        have hi_eq : nv + (i + 1) = nv + 1 + i := by omega
        rw [hi_eq]
      simp only [newArrayEqf, List.range_succ_eq_map, List.map_cons, List.map_map, hcongr,
        List.foldr_cons, FormulaNamesBelow]
      have hih := ih (nv + 1)
      simp only [newArrayEqf] at hih
      exact ⟨⟨trivial, trivial⟩, hih⟩

/-- `seNewArray` correctly translates `evalNewArray`. When `new_var_array_new` is off, both mint
    no fresh constraint variable and no formula content (`f := .true`): the only thing that happens
    is inserting a matching brand-new all-zero array (symbolic `.const 0`s, concrete `(0 : FF c)`s,
    same length). When it's on, `size` fresh constraint variables are minted instead, each tied to
    `0` via its own equation (`newArrayEqf`) -- the symbolic array is exactly `freshRetSymValue
    sconf.nextVarId (.array size)`, letting the fresh-block reasoning already established for
    `mintFreshRetWithEq`'s array branch (`FuncCorrectness.lean`/`FuncCallCorrectness.lean`) carry
    over directly. -/
theorem seNewArray_correct {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (md : CmdMD) (id : VarID) (size : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalNewArray md gconf env id size)
      (fun symEnv => seNewArray md gconf sconf symEnv specs id size) := by
  intro symEnv hbelow spec hspec_eq
  cases hsize : tryEvalSimpleExprToFFValue symEnv size with
  | error msg => simp [seNewArray, hsize] at hspec_eq
  | ok sizeValue =>
      cases hnew : gconf.sym_exec.new_var_array_new with
      | true =>
          simp only [seNewArray, hsize, hnew] at hspec_eq
          injection hspec_eq with hspec_eq
          subst hspec_eq
          set nv := sconf.nextVarId with hnv_def
          set n := sizeValue.val with hn_def
          have heqf_eq : (((List.replicate n (SimpleSymVal.const (0 : FF c))).zip
                ((List.range n).map (fun i => nv + i))).map
              (fun p => FFFormula.eq (FFTerm.var p.2) (simpleSymValToTerm p.1))).foldr
              FFFormula.and FFFormula.true = newArrayEqf nv n := seNewArray_eqf_eq nv n
          have harr_eq : SymValue.array
              (((List.range n).map (fun i => nv + i)).map
                (fun v => SimpleSymVal.ffvar (⟨v, none⟩ : FFVarWithBinRep))).toArray =
              freshRetSymValue (c := c) nv (VarType.array n) := by
            simp only [freshRetSymValue, List.map_map]
            rfl
          clear_value nv n
          refine ⟨rfl, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v' hv'
            rw [heqf_eq] at hv'
            obtain ⟨i, hi, hveq⟩ := newArrayEqf_vars_range nv n v' hv'
            exact Or.inr (by rw [hveq]; simp only [varIndex]; omega)
          · intro v' hv'
            show varIndex v' < nv + n
            rw [heqf_eq] at hv'
            obtain ⟨i, hi, hveq⟩ := newArrayEqf_vars_range nv n v' hv'
            rw [hveq]; simp only [varIndex]; omega
          · intro v' hv'
            show varIndex v' < nv + n
            rw [harr_eq] at hv'
            rcases symEnvVars_setVar_subset symEnv id
                (freshRetSymValue (c := c) nv (VarType.array n)) v' hv' with h | h
            · have := hbelow v' h; omega
            · obtain ⟨m, hveq, hle, hlt⟩ := symValVars_freshRetSymValue_below nv (VarType.array n)
                v' h
              simp only [typeSize] at hlt
              rw [hveq]; simp only [varIndex]; omega
          · intro v' hv'
            rw [harr_eq] at hv'
            rcases symEnvVars_setVar_subset symEnv id
                (freshRetSymValue (c := c) nv (VarType.array n)) v' hv' with h | h
            · exact Or.inl h
            · obtain ⟨m, hveq, hle, _hlt⟩ := symValVars_freshRetSymValue_below nv
                (VarType.array n) v' h
              rw [hveq]; exact Or.inr hle
          · intro env assignment hmatch env' hc
            have hceval := tryEvalSimpleExprToFFValue_correct symEnv size env assignment
              sizeValue hmatch hsize
            simp only [evalNewArray, hceval] at hc
            injection hc with hc
            rw [← hn_def] at hc
            set assignment' : Assignment c :=
              { assignment with
                ff := fun m => if nv ≤ m ∧ m < nv + n then 0 else assignment.ff m }
              with hassignment'_def
            have hagreeff : agreesOnFF (symEnvVars symEnv) assignment assignment' := by
              intro m hm
              have hlt : m < nv := hbelow (Var.ffv m) hm
              -- `m : FFVar` (an abbrev for `Nat`) confuses `omega`'s atom detection when mixed
              -- directly with plain `Nat` terms -- bridge through a genuinely `Nat`-typed copy.
              let m2 : Nat := m
              have hlt2 : m2 < nv := hlt
              have hgoal : m2 = m := rfl
              clear_value m2
              have hcond : ¬(nv ≤ m ∧ m < nv + n) := by rw [← hgoal]; omega
              simp only [hassignment'_def, if_neg hcond]
            have hagreebool : agreesOnBool (symEnvVars symEnv) assignment assignment' :=
              fun _ _ => rfl
            have hrangeff : ∀ i, i < n → assignment'.ff (nv + i) = 0 := by
              intro i hi
              have hcond : nv ≤ nv + i ∧ nv + i < nv + n := by omega
              simp only [hassignment'_def, if_pos hcond]
            have hframeff : ∀ m, Var.ffv m ∉
                (ffVarsOfFormula (newArrayEqf (c := c) nv n) ∪
                  bVarsOfFormula (newArrayEqf (c := c) nv n)) →
                assignment'.ff m = assignment.ff m := by
              intro m hm
              have hcond : ¬(nv ≤ m ∧ m < nv + n) := by
                rintro ⟨hle, hlt⟩
                apply hm
                -- same `FFVar`/`omega` bridging as `hagreeff` above.
                let m2 : Nat := m
                have hle2 : nv ≤ m2 := hle
                have hlt2 : m2 < nv + n := hlt
                have hgoal : m2 = m := rfl
                clear_value m2
                have hi : m2 - nv < n := by omega
                have hnat : nv + (m2 - nv) = m2 := by omega
                have hmem := newArrayEqf_vars_mem (c := c) nv n (m2 - nv) hi
                rw [hnat, hgoal] at hmem
                exact Std.TreeSet.mem_union_of_left hmem
              simp only [hassignment'_def, if_neg hcond]
            have hframebool : ∀ m, Var.boolv m ∉
                (ffVarsOfFormula (newArrayEqf (c := c) nv n) ∪
                  bVarsOfFormula (newArrayEqf (c := c) nv n)) →
                assignment'.bool m = assignment.bool m := fun _ _ => rfl
            refine ⟨assignment', hagreeff, hagreebool, ?_, ?_, ?_, ?_⟩
            · rw [heqf_eq]; exact hframeff
            · rw [heqf_eq]; exact hframebool
            · rw [heqf_eq]; exact newArrayEqf_sound gconf (macrosOf specs) assignment' nv n
                hrangeff
            · rw [← hc]
              have hvalmatch : symValMatches assignment' (freshRetSymValue (c := c) nv
                  (VarType.array n)) (Value.array (List.replicate n (0 : FF c)).toArray) := by
                apply freshRetSymValue_symValMatches
                · simp only [ensureCorrectType]
                  simp
                · intro i hi
                  simp only [typeSize] at hi
                  simp only [flattenValueToFF, List.toList_toArray]
                  rw [hrangeff i hi]
                  simp [hi]
              rw [← harr_eq] at hvalmatch
              exact EnvMatches_setVar assignment' symEnv env id _ _
                (EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagreeff hmatch)
                hvalmatch
          · intro env assignment hmatch assignment' hagree heval_f
            rw [heqf_eq] at heval_f
            have hmatch' := EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env
              hagree hmatch
            have hceval := tryEvalSimpleExprToFFValue_correct symEnv size env assignment'
              sizeValue hmatch' hsize
            have hrangeff := newArrayEqf_complete gconf (macrosOf specs) assignment' nv n heval_f
            have hvalmatch : symValMatches assignment' (freshRetSymValue (c := c) nv
                (VarType.array n)) (Value.array (List.replicate n (0 : FF c)).toArray) := by
              apply freshRetSymValue_symValMatches
              · simp only [ensureCorrectType]
                simp
              · intro i hi
                simp only [typeSize] at hi
                simp only [flattenValueToFF, List.toList_toArray]
                rw [hrangeff i hi]
                simp [hi]
            rw [← harr_eq] at hvalmatch
            refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env id
              (Value.array (List.replicate n (0 : FF c)).toArray), ?_, ?_⟩
            · simp only [evalNewArray, hceval, hn_def]
            · exact EnvMatches_setVar assignment' symEnv env id _ _ hmatch' hvalmatch
      | false =>
          simp only [seNewArray, hsize, hnew] at hspec_eq
          injection hspec_eq with hspec_eq
          subst hspec_eq
          refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v' hv'
            rcases Std.TreeSet.mem_union_iff.mp hv' with h | h <;>
              simp only [ffVarsOfFormula, bVarsOfFormula] at h <;>
              exact absurd h Std.TreeSet.not_mem_emptyc
          · intro v' hv'
            rcases Std.TreeSet.mem_union_iff.mp hv' with h | h <;>
              simp only [ffVarsOfFormula, bVarsOfFormula] at h <;>
              exact absurd h Std.TreeSet.not_mem_emptyc
          · intro v' hv'
            rcases symEnvVars_setVar_subset symEnv id
                (SymValue.array
                  (List.replicate sizeValue.val (SimpleSymVal.const (0 : FF c))).toArray)
                v' hv' with h | h
            · exact hbelow v' h
            · exact (symValVars_replicate_const_array sizeValue.val (0 : FF c) v' h).elim
          · intro v' hv'
            rcases symEnvVars_setVar_subset symEnv id
                (SymValue.array
                  (List.replicate sizeValue.val (SimpleSymVal.const (0 : FF c))).toArray)
                v' hv' with h | h
            · exact Or.inl h
            · exact (symValVars_replicate_const_array sizeValue.val (0 : FF c) v' h).elim
          · intro env assignment hmatch env' hc
            have hceval := tryEvalSimpleExprToFFValue_correct symEnv size env assignment sizeValue
              hmatch hsize
            simp only [evalNewArray, hceval] at hc
            injection hc with hc
            refine ⟨assignment, (fun n _ => rfl), (fun n _ => rfl), (fun n _ => rfl),
              (fun n _ => rfl), ?_, ?_⟩
            · simp only [evalFormula]
            · rw [← hc]
              exact EnvMatches_setVar assignment symEnv env id
                (SymValue.array
                  (List.replicate sizeValue.val (SimpleSymVal.const (0 : FF c))).toArray)
                (Value.array (List.replicate sizeValue.val (0 : FF c)).toArray) hmatch
                (symValMatches_replicate_const_array assignment sizeValue.val 0)
          · intro env assignment hmatch assignment' hagree _heval_f
            have hmatch' := EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env
              hagree hmatch
            have hceval := tryEvalSimpleExprToFFValue_correct symEnv size env assignment'
              sizeValue hmatch' hsize
            refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env id
              (Value.array (List.replicate sizeValue.val (0 : FF c)).toArray), ?_, ?_⟩
            · simp only [evalNewArray, hceval]
            · exact EnvMatches_setVar assignment' symEnv env id
                (SymValue.array
                  (List.replicate sizeValue.val (SimpleSymVal.const (0 : FF c))).toArray)
                (Value.array (List.replicate sizeValue.val (0 : FF c)).toArray) hmatch'
                (symValMatches_replicate_const_array assignment' sizeValue.val 0)

/-- Pointwise access into `List.Forall₂`: if the relation holds between two lists, it holds
    between their elements at any shared valid index. -/
private theorem list_forall2_get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R (l1[i]'h1) (l2[i]'h2) := by
  intro l1 l2 h
  induction h with
  | nil => intro i h1 _; simp at h1
  | cons hd _tl ih =>
      intro i h1 h2
      cases i with
      | zero => exact hd
      | succ i => exact ih i (by simpa using h1) (by simpa using h2)

/-- `seReadArrayConstantIdx` correctly translates `evalReadArray`, when it succeeds -- it only
    ever succeeds when the index resolves to a constant and `a` is bound to an array with that
    index in bounds. The fresh binding at `out` copies whatever value is already stored at
    `a[indexValue.val]`, so `EnvMatches` for the new `outSymEnv` reduces to the pointwise match
    `EnvMatches` already gives for that array element (via `List.Forall₂`), not anything new. -/
theorem seReadArrayConstantIdx_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (out a : VarID) (index : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalReadArray md gconf env out a index)
      (fun symEnv => seReadArrayConstantIdx md gconf sconf symEnv specs out a index) := by
  intro symEnv hbelow spec hspec_eq
  cases hidx : tryEvalSimpleExprToFFValue symEnv index with
  | error msg => simp [seReadArrayConstantIdx, hidx] at hspec_eq
  | ok indexValue =>
      cases hg : symEnv.get? a with
      | none =>
          simp [seReadArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
            ← Std.TreeMap.get?_eq_getElem?, hg] at hspec_eq
      | some symVal =>
          cases symVal with
          | simple sv =>
              simp [seReadArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                ← Std.TreeMap.get?_eq_getElem?, hg] at hspec_eq
          | array arr =>
              by_cases h : indexValue.val < arr.size
              · simp only [seReadArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                  ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h] at hspec_eq
                have hsub_arr : symValVars (SymValue.array arr) ⊆ symEnvVars symEnv :=
                  symValVars_subset_symEnvVars symEnv a (SymValue.array arr) hg
                have hmemArr : arr[indexValue.val]'h ∈ arr.toList :=
                  Array.getElem_mem_toList h
                have hsub_val : simpleValVars (arr[indexValue.val]'h) ⊆ symEnvVars symEnv :=
                  symValVars_array_mem_below_subset arr (arr[indexValue.val]'h) hmemArr
                    (symEnvVars symEnv) hsub_arr
                cases hnew : gconf.sym_exec.new_var_array_read with
                | true =>
                    simp only [hnew] at hspec_eq
                    injection hspec_eq with hspec_eq
                    subst hspec_eq
                    have hmemF : Var.ffv sconf.nextVarId ∈
                        ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                          (simpleSymValToTerm (arr[indexValue.val]'h))) := by
                      simp only [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff]
                      exact Or.inl (Std.TreeSet.mem_insert_self ..)
                    refine ⟨rfl, Nat.le_succ _, ?_, ?_, ?_, ?_,
                      ?_, ?_⟩
                    · intro v' hv'
                      rcases Std.TreeSet.mem_union_iff.mp hv' with hff | hb
                      · simp only [ffVarsOfFormula, ffVarsOfTerm, ffVarsOfTerm_simpleSymValToTerm,
                          Std.TreeSet.mem_union_iff] at hff
                        rcases hff with h1 | h2
                        · rcases Std.TreeSet.mem_insert.mp h1 with heq | hmem
                          · rw [← Var_compare_eq_iff_eq.mp heq]
                            exact Or.inr (le_refl _)
                          · exact absurd hmem Std.TreeSet.not_mem_emptyc
                        · exact Or.inl (hsub_val v'
                            (simpleValOwnVars_subset_simpleValVars (arr[indexValue.val]'h) v' h2))
                      · simp only [bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
                          Std.TreeSet.mem_union_iff] at hb
                        rcases hb with h' | h' <;> exact absurd h' Std.TreeSet.not_mem_emptyc
                    · intro v' hv'
                      show varIndex v' < sconf.nextVarId + 1
                      rcases Std.TreeSet.mem_union_iff.mp hv' with hff | hb
                      · simp only [ffVarsOfFormula, ffVarsOfTerm, ffVarsOfTerm_simpleSymValToTerm,
                          Std.TreeSet.mem_union_iff] at hff
                        rcases hff with h1 | h2
                        · rcases Std.TreeSet.mem_insert.mp h1 with heq | hmem
                          · rw [← Var_compare_eq_iff_eq.mp heq]
                            simp only [varIndex]
                            omega
                          · exact absurd hmem Std.TreeSet.not_mem_emptyc
                        · have := hbelow v' (hsub_val v'
                            (simpleValOwnVars_subset_simpleValVars (arr[indexValue.val]'h) v' h2))
                          omega
                      · simp only [bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
                          Std.TreeSet.mem_union_iff] at hb
                        rcases hb with h' | h' <;> exact absurd h' Std.TreeSet.not_mem_emptyc
                    · intro v' hv'
                      show varIndex v' < sconf.nextVarId + 1
                      rcases symEnvVars_setVar_subset symEnv out
                          (SymValue.simple (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)) v' hv'
                        with h' | h'
                      · have := hbelow v' h'; omega
                      · simp only [symValVars, simpleValVars, simpleValOwnVars, Option.map_none,
                          Option.getD_none, Std.TreeSet.mem_union_iff] at h'
                        rcases h' with h'' | h''
                        · rcases Std.TreeSet.mem_insert.mp h'' with heq | hmem
                          · rw [← Var_compare_eq_iff_eq.mp heq]; simp only [varIndex]; omega
                          · exact absurd hmem Std.TreeSet.not_mem_emptyc
                        · exact absurd h'' Std.TreeSet.not_mem_emptyc
                    · intro v' hv'
                      rcases symEnvVars_setVar_subset symEnv out
                          (SymValue.simple (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)) v' hv'
                        with h' | h'
                      · exact Or.inl h'
                      · simp only [symValVars, simpleValVars, simpleValOwnVars, Option.map_none,
                          Option.getD_none, Std.TreeSet.mem_union_iff] at h'
                        rcases h' with h'' | h''
                        · rcases Std.TreeSet.mem_insert.mp h'' with heq | hmem
                          · rw [← Var_compare_eq_iff_eq.mp heq]; exact Or.inr (le_refl _)
                          · exact absurd hmem Std.TreeSet.not_mem_emptyc
                        · exact absurd h'' Std.TreeSet.not_mem_emptyc
                    · intro env assignment hmatch env' hc
                      have hpoint := hmatch.2
                      obtain ⟨v, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                      cases v with
                      | scalar _ => simp only [symValMatches] at hvv
                      | array varr =>
                          simp only [symValMatches] at hvv
                          have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                          simp only [Array.length_toList] at hlen
                          have h' : indexValue.val < varr.size := by omega
                          have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                            assignment indexValue hmatch hidx
                          simp only [evalReadArray,
                            Corellzk2smt.Language.Core.Semantics.Basic.getVar, hceval, henv,
                            ← Std.TreeMap.get?_eq_getElem?, dif_pos h'] at hc
                          injection hc with hc
                          have hmatchElem : simpleValMatches assignment (arr[indexValue.val]'h)
                              (varr[indexValue.val]'h') :=
                            list_forall2_get hvv indexValue.val
                              (by simp only [Array.length_toList]; exact h)
                              (by simp only [Array.length_toList]; exact h')
                          set assignment' : Assignment c :=
                            { assignment with
                              ff := fun n => if n = sconf.nextVarId then varr[indexValue.val]'h'
                                else assignment.ff n }
                            with hassignment'_def
                          have hagreeff : agreesOnFF (symEnvVars symEnv) assignment assignment' :=
                            by
                              intro n hn
                              have hne : n ≠ sconf.nextVarId :=
                                Nat.ne_of_lt (hbelow (Var.ffv n) hn)
                              simp only [hassignment'_def, if_neg hne]
                          have hagreebool :
                              agreesOnBool (symEnvVars symEnv) assignment assignment' :=
                            fun n _ => rfl
                          have hframeff : ∀ n, Var.ffv n ∉
                              (ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                (simpleSymValToTerm (arr[indexValue.val]'h))) ∪
                               bVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                (simpleSymValToTerm (arr[indexValue.val]'h)))) →
                              assignment'.ff n = assignment.ff n := by
                            intro n hn
                            have hne : n ≠ sconf.nextVarId := by
                              intro heqn
                              apply hn
                              rw [heqn]
                              exact Std.TreeSet.mem_union_of_left hmemF
                            simp only [hassignment'_def, if_neg hne]
                          have hframebool : ∀ n, Var.boolv n ∉
                              (ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                (simpleSymValToTerm (arr[indexValue.val]'h))) ∪
                               bVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                (simpleSymValToTerm (arr[indexValue.val]'h)))) →
                              assignment'.bool n = assignment.bool n := fun n _ => rfl
                          have hmatchElem' : simpleValMatches assignment'
                              (arr[indexValue.val]'h) (varr[indexValue.val]'h') :=
                            simpleValMatches_agreesOnFF_preserves assignment assignment'
                              (arr[indexValue.val]'h) (varr[indexValue.val]'h')
                              (symEnvVars symEnv) hsub_val hagreeff hmatchElem
                          have hevalTerm' := evalTerm_simpleSymValToTerm gconf assignment'
                            (arr[indexValue.val]'h) (varr[indexValue.val]'h') (macrosOf specs)
                            hmatchElem'
                          have hffeval : assignment'.ff sconf.nextVarId
                              = varr[indexValue.val]'h' := by simp [hassignment'_def]
                          refine ⟨assignment', hagreeff, hagreebool, hframeff, hframebool, ?_, ?_⟩
                          · simp [evalFormula, evalTerm, hevalTerm', hffeval]
                          · rw [← hc]
                            exact EnvMatches_setVar assignment' symEnv env out
                              (SymValue.simple (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))
                              (Value.scalar (varr[indexValue.val]'h'))
                              (EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env
                                hagreeff hmatch)
                              (by simp only [symValMatches, simpleValMatches_noBits, hffeval])
                    · intro env assignment hmatch assignment' hagree heval_f
                      have hmatch' : EnvMatches assignment' symEnv env :=
                        EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree
                          hmatch
                      have hpoint := hmatch'.2
                      obtain ⟨v, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                      cases v with
                      | scalar _ => simp only [symValMatches] at hvv
                      | array varr =>
                          simp only [symValMatches] at hvv
                          have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                          simp only [Array.length_toList] at hlen
                          have h' : indexValue.val < varr.size := by omega
                          have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                            assignment' indexValue hmatch' hidx
                          have hmatchElem : simpleValMatches assignment' (arr[indexValue.val]'h)
                              (varr[indexValue.val]'h') :=
                            list_forall2_get hvv indexValue.val
                              (by simp only [Array.length_toList]; exact h)
                              (by simp only [Array.length_toList]; exact h')
                          have hevalTerm' := evalTerm_simpleSymValToTerm gconf assignment'
                            (arr[indexValue.val]'h) (varr[indexValue.val]'h') (macrosOf specs)
                            hmatchElem
                          simp only [evalFormula, evalTerm, hevalTerm', Except.ok.injEq]
                            at heval_f
                          have hffeq : assignment'.ff sconf.nextVarId = varr[indexValue.val]'h' :=
                            (beq_iff_eq ..).mp heval_f
                          refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env out
                            (Value.scalar (varr[indexValue.val]'h')), ?_, ?_⟩
                          · simp only [evalReadArray,
                              Corellzk2smt.Language.Core.Semantics.Basic.getVar, hceval, henv,
                              ← Std.TreeMap.get?_eq_getElem?, dif_pos h']
                          · exact EnvMatches_setVar assignment' symEnv env out
                              (SymValue.simple (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))
                              (Value.scalar (varr[indexValue.val]'h')) hmatch'
                              (by simp only [symValMatches, simpleValMatches_noBits, hffeq])
                | false =>
                    simp only [hnew] at hspec_eq
                    injection hspec_eq with hspec_eq
                    subst hspec_eq
                    refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro v' hv'
                      rcases Std.TreeSet.mem_union_iff.mp hv' with h' | h' <;>
                        simp only [ffVarsOfFormula, bVarsOfFormula] at h' <;>
                        exact absurd h' Std.TreeSet.not_mem_emptyc
                    · intro v' hv'
                      rcases Std.TreeSet.mem_union_iff.mp hv' with h' | h' <;>
                        simp only [ffVarsOfFormula, bVarsOfFormula] at h' <;>
                        exact absurd h' Std.TreeSet.not_mem_emptyc
                    · intro v' hv'
                      rcases symEnvVars_setVar_subset symEnv out
                          (SymValue.simple (arr[indexValue.val]'h)) v' hv' with h' | h'
                      · exact hbelow v' h'
                      · exact hbelow v' (hsub_val v' h')
                    · intro v' hv'
                      rcases symEnvVars_setVar_subset symEnv out
                          (SymValue.simple (arr[indexValue.val]'h)) v' hv' with h' | h'
                      · exact Or.inl h'
                      · exact Or.inl (hsub_val v' h')
                    · intro env assignment hmatch env' hc
                      have hpoint := hmatch.2
                      obtain ⟨v, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                      cases v with
                      | scalar _ => simp only [symValMatches] at hvv
                      | array varr =>
                          simp only [symValMatches] at hvv
                          have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                          simp only [Array.length_toList] at hlen
                          have h' : indexValue.val < varr.size := by omega
                          have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                            assignment indexValue hmatch hidx
                          simp only [evalReadArray,
                            Corellzk2smt.Language.Core.Semantics.Basic.getVar, hceval, henv,
                            ← Std.TreeMap.get?_eq_getElem?, dif_pos h'] at hc
                          injection hc with hc
                          have hmatchElem : simpleValMatches assignment (arr[indexValue.val]'h)
                              (varr[indexValue.val]'h') :=
                            list_forall2_get hvv indexValue.val
                              (by simp only [Array.length_toList]; exact h)
                              (by simp only [Array.length_toList]; exact h')
                          refine ⟨assignment, (fun n _ => rfl), (fun n _ => rfl), (fun n _ => rfl),
                            (fun n _ => rfl), ?_, ?_⟩
                          · simp only [evalFormula]
                          · rw [← hc]
                            exact EnvMatches_setVar assignment symEnv env out
                              (SymValue.simple (arr[indexValue.val]'h))
                              (Value.scalar (varr[indexValue.val]'h')) hmatch hmatchElem
                    · intro env assignment hmatch assignment' hagree _heval_f
                      have hmatch' := EnvMatches_agreesOnFF_preserves assignment assignment'
                        symEnv env hagree hmatch
                      have hpoint := hmatch'.2
                      obtain ⟨v, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                      cases v with
                      | scalar _ => simp only [symValMatches] at hvv
                      | array varr =>
                          simp only [symValMatches] at hvv
                          have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                          simp only [Array.length_toList] at hlen
                          have h' : indexValue.val < varr.size := by omega
                          have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                            assignment' indexValue hmatch' hidx
                          have hmatchElem : simpleValMatches assignment' (arr[indexValue.val]'h)
                              (varr[indexValue.val]'h') :=
                            list_forall2_get hvv indexValue.val
                              (by simp only [Array.length_toList]; exact h)
                              (by simp only [Array.length_toList]; exact h')
                          refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env out
                            (Value.scalar (varr[indexValue.val]'h')), ?_, ?_⟩
                          · simp only [evalReadArray,
                              Corellzk2smt.Language.Core.Semantics.Basic.getVar, hceval, henv,
                              ← Std.TreeMap.get?_eq_getElem?, dif_pos h']
                          · exact EnvMatches_setVar assignment' symEnv env out
                              (SymValue.simple (arr[indexValue.val]'h))
                              (Value.scalar (varr[indexValue.val]'h')) hmatch' hmatchElem
              · simp [seReadArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                  ← Std.TreeMap.get?_eq_getElem?, hg, dif_neg h] at hspec_eq

-- ---------------------------------------------------------------------------
-- `seReadArrayNonConstantIdx`
-- ---------------------------------------------------------------------------

/-- The value of `readArrayChain`: whether `out` is the element at position `iv` (the value of the
    index), if any. `vals` are the values of `elems`, starting at position `i`. -/
theorem readArrayChain_eval {c : ZKConfig} (gconf : GlobalConfig c) (assignment : Assignment c)
    (ms : List (FFMacro c)) (idx : SimpleSymVal c) (iv : FF c) (out : FFVar)
    (hidx : simpleValMatches assignment idx iv) :
    ∀ (elems : List (SimpleSymVal c)) (vals : List (FF c)) (i : Nat),
      List.Forall₂ (simpleValMatches assignment) elems vals → i ≤ iv.val →
      evalFormula gconf assignment (readArrayChain idx out elems i) ms =
        Except.ok (decide (vals[iv.val - i]? = some (assignment.ff out))) := by
  intro elems vals i hmatch
  induction hmatch generalizing i with
  | nil => intro _; simp [readArrayChain, evalFormula]
  | @cons elem val rest vals' helem _ ih =>
      intro hi
      have h1 := evalTerm_simpleSymValToTerm gconf assignment idx iv ms hidx
      have h2 := evalTerm_simpleSymValToTerm gconf assignment elem val ms helem
      simp only [readArrayChain, evalFormula, evalTerm, h1, h2]
      by_cases heq : iv = (i : FF c)
      · have hval : iv.val = i := by
          have hle : iv.val ≤ i := by rw [heq, ZMod.val_natCast]; exact Nat.mod_le _ _
          exact Nat.le_antisymm hle hi
        have hzero : iv.val - i = 0 := by rw [hval, Nat.sub_self]
        have hb : (iv == (i : FF c)) = true := beq_iff_eq.mpr heq
        rw [hzero]
        simp only [hb, if_true, List.getElem?_cons_zero, Option.some.injEq]
        congr 1
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
        exact eq_comm
      · have hne : i ≠ iv.val := fun h => heq (by rw [h, ZMod.natCast_zmod_val])
        have hlt : i + 1 ≤ iv.val := Nat.lt_of_le_of_ne hi hne
        have hb : (iv == (i : FF c)) = false := beq_eq_false_iff_ne.mpr heq
        have hsucc : iv.val - i = (iv.val - (i + 1)) + 1 := by omega
        rw [hsucc]
        simp only [hb, Bool.false_eq_true, if_false, List.getElem?_cons_succ]
        exact ih (i + 1) hlt

/-- The variables of `readArrayChain`: `out`, and those of the index and of the elements. -/
theorem readArrayChain_vars {c : ZKConfig} (idx : SimpleSymVal c) (out : FFVar) (v : Var) :
    ∀ (elems : List (SimpleSymVal c)) (i : Nat),
      v ∈ ffVarsOfFormula (readArrayChain idx out elems i) ∪
        bVarsOfFormula (readArrayChain idx out elems i) →
      v = Var.ffv out ∨ v ∈ simpleValVars idx ∨ ∃ elem ∈ elems, v ∈ simpleValVars elem := by
  intro elems
  induction elems with
  | nil =>
      intro i hv
      simp only [readArrayChain, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
        or_self] at hv
      exact absurd hv Std.TreeSet.not_mem_emptyc
  | cons elem rest ih =>
      intro i hv
      have hrec : v ∈ ffVarsOfFormula (readArrayChain idx out rest (i + 1)) ∪
          bVarsOfFormula (readArrayChain idx out rest (i + 1)) →
          v = Var.ffv out ∨ v ∈ simpleValVars idx ∨ ∃ e ∈ elem :: rest, v ∈ simpleValVars e := by
        intro h
        rcases ih (i + 1) h with h | h | ⟨e, he, hve⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ he, hve⟩)
      rcases Std.TreeSet.mem_union_iff.mp hv with hff | hb
      · simp only [readArrayChain, ffVarsOfFormula, ffVarsOfTerm, ffVarsOfTerm_simpleSymValToTerm,
          Std.TreeSet.mem_union_iff] at hff
        rcases hff with ((h | h) | (h | h)) | h
        · exact Or.inr (Or.inl (simpleValOwnVars_subset_simpleValVars idx v h))
        · exact absurd h Std.TreeSet.not_mem_emptyc
        · rcases Std.TreeSet.mem_insert.mp h with heq | hmem
          · exact Or.inl (Var_compare_eq_iff_eq.mp heq).symm
          · exact absurd hmem Std.TreeSet.not_mem_emptyc
        · exact Or.inr (Or.inr ⟨elem, List.mem_cons_self,
            simpleValOwnVars_subset_simpleValVars elem v h⟩)
        · exact hrec (Std.TreeSet.mem_union_of_left h)
      · simp only [readArrayChain, bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
          Std.TreeSet.mem_union_iff] at hb
        rcases hb with ((h | h) | (h | h)) | h
        any_goals exact absurd h Std.TreeSet.not_mem_emptyc
        exact hrec (Std.TreeSet.mem_union_of_right h)

theorem readArrayChain_out_mem {c : ZKConfig} (idx : SimpleSymVal c) (out : FFVar)
    (elems : List (SimpleSymVal c)) (i : Nat) (hne : elems ≠ []) :
    Var.ffv out ∈ ffVarsOfFormula (readArrayChain idx out elems i) := by
  cases elems with
  | nil => exact absurd rfl hne
  | cons elem rest =>
      simp only [readArrayChain, ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff]
      exact Or.inl (Or.inr (Or.inl (Std.TreeSet.mem_insert_self ..)))

theorem readArrayChain_names_below {c : ZKConfig} (idx : SimpleSymVal c) (out : FFVar)
    (badName : String) :
    ∀ (elems : List (SimpleSymVal c)) (i : Nat),
      FormulaNamesBelow (readArrayChain idx out elems i) badName := by
  intro elems
  induction elems with
  | nil => intro i; trivial
  | cons elem rest ih =>
      intro i
      simp [readArrayChain, FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm_names_below,
        ih (i + 1)]

/-- What `seReadArrayNonConstantIdx` returns when it succeeds. -/
theorem seReadArrayNonConstantIdx_ok {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (specs : List (FuncSpec c)) (out a : VarID)
    (index : SimpleExpr c) (spec : CmdsSpec c)
    (h : seReadArrayNonConstantIdx md gconf sconf symEnv specs out a index = Except.ok spec) :
    ∃ idx arr, resolveSimpleExpr symEnv index = Except.ok idx ∧
      symEnv.get? a = some (SymValue.array arr) ∧
      spec = {
        inSymEnv := symEnv,
        outSymEnv := Corellzk2smt.SymExec.Basic.setVar symEnv out
          (.simple (.ffvar ⟨sconf.nextVarId, none⟩)),
        f := readArrayChain idx sconf.nextVarId arr.toList 0,
        nextVarId := sconf.nextVarId + 1 } := by
  simp only [seReadArrayNonConstantIdx, Corellzk2smt.SymExec.Basic.getVar] at h
  cases hidx : resolveSimpleExpr symEnv index with
  | error msg => simp [hidx] at h
  | ok idx =>
      cases hg : symEnv.get? a with
      | none => simp [hidx, ← Std.TreeMap.get?_eq_getElem?, hg] at h
      | some symVal =>
          cases symVal with
          | simple sv => simp [hidx, ← Std.TreeMap.get?_eq_getElem?, hg] at h
          | array arr =>
              simp only [hidx, hg] at h
              injection h with h
              exact ⟨idx, arr, rfl, rfl, h.symm⟩

/-- `seReadArray` succeeds only via one of its two cases. -/
theorem seReadArray_ok {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (specs : List (FuncSpec c)) (out a : VarID)
    (index : SimpleExpr c) (spec : CmdsSpec c)
    (h : seReadArray md gconf sconf symEnv specs out a index = Except.ok spec) :
    seReadArrayConstantIdx md gconf sconf symEnv specs out a index = Except.ok spec ∨
      seReadArrayNonConstantIdx md gconf sconf symEnv specs out a index = Except.ok spec := by
  simp only [seReadArray] at h
  cases hconst : seReadArrayConstantIdx md gconf sconf symEnv specs out a index with
  | ok spec' => rw [hconst] at h; exact Or.inl h
  | error msg =>
      rw [hconst] at h
      cases hidx : tryEvalSimpleExprToFFValue symEnv index with
      | ok _ => simp [hidx] at h
      | error _ => simp only [hidx] at h; exact Or.inr h

/-- `evalReadArray` in terms of `getElem?`, for an array and an index that are known. -/
theorem evalReadArray_eq {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c) (env : Env c)
    (out a : VarID) (index : SimpleExpr c) (iv : FF c) (varr : FFArray c)
    (hidx : evalSimpleExprToFFValue env index = Except.ok iv)
    (henv : env.get? a = some (Value.array varr)) (env' : Env c) :
    evalReadArray md gconf env out a index = Except.ok env' ↔
      ∃ v, varr.toList[iv.val]? = some v ∧
        env' = Corellzk2smt.Language.Core.Semantics.Basic.setVar env out (Value.scalar v) := by
  simp only [evalReadArray, hidx, Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv]
  by_cases h : iv.val < varr.size
  · have hget : varr.toList[iv.val]? = some (varr[iv.val]'h) := by simp [h]
    simp only [dif_pos h, hget, Except.ok.injEq, Option.some.injEq]
    constructor
    · intro he; exact ⟨_, rfl, he.symm⟩
    · rintro ⟨v, rfl, he⟩; exact he.symm
  · have hget : varr.toList[iv.val]? = none := by simp; omega
    simp [dif_neg h, hget]

/-- `seReadArrayNonConstantIdx` correctly translates `evalReadArray`. -/
theorem seReadArrayNonConstantIdx_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (out a : VarID) (index : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalReadArray md gconf env out a index)
      (fun symEnv => seReadArrayNonConstantIdx md gconf sconf symEnv specs out a index) := by
  intro symEnv hbelow spec hspec_eq
  obtain ⟨idx, arr, hidx, hg, rfl⟩ :=
    seReadArrayNonConstantIdx_ok md gconf sconf symEnv specs out a index spec hspec_eq
  have hsub_arr : symValVars (SymValue.array arr) ⊆ symEnvVars symEnv :=
    symValVars_subset_symEnvVars symEnv a (SymValue.array arr) hg
  have hsub_idx : simpleValVars idx ⊆ symEnvVars symEnv :=
    Corellzk2smt.SymExec.Correctness.Lemmas.resolveSimpleExpr_vars_subset symEnv index idx hidx
  -- the variables of the formula, and of the resulting environment
  have hvars_f : ∀ v, v ∈ ffVarsOfFormula (readArrayChain idx sconf.nextVarId arr.toList 0) ∪
      bVarsOfFormula (readArrayChain idx sconf.nextVarId arr.toList 0) →
      v = Var.ffv sconf.nextVarId ∨ v ∈ symEnvVars symEnv := by
    intro v hv
    rcases readArrayChain_vars idx sconf.nextVarId v arr.toList 0 hv with h | h | ⟨e, he, hve⟩
    · exact Or.inl h
    · exact Or.inr (hsub_idx v h)
    · exact Or.inr (symValVars_array_mem_below_subset arr e he (symEnvVars symEnv) hsub_arr v hve)
  have hvars_env : ∀ v, v ∈ symEnvVars (Corellzk2smt.SymExec.Basic.setVar symEnv out
      (SymValue.simple (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))) →
      v = Var.ffv sconf.nextVarId ∨ v ∈ symEnvVars symEnv := by
    intro v hv
    rcases symEnvVars_setVar_subset symEnv out _ v hv with h | h
    · exact Or.inr h
    · simp only [symValVars, simpleValVars, simpleValOwnVars, Option.map_none,
        Option.getD_none, Std.TreeSet.mem_union_iff] at h
      rcases h with h | h
      · rcases Std.TreeSet.mem_insert.mp h with heq | hmem
        · exact Or.inl (Var_compare_eq_iff_eq.mp heq).symm
        · exact absurd hmem Std.TreeSet.not_mem_emptyc
      · exact absurd h Std.TreeSet.not_mem_emptyc
  have hfresh : ∀ v, v = Var.ffv sconf.nextVarId ∨ v ∈ symEnvVars symEnv →
      v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v := by
    rintro v (rfl | h)
    · exact Or.inr (le_refl _)
    · exact Or.inl h
  have hlt : ∀ v, v = Var.ffv sconf.nextVarId ∨ v ∈ symEnvVars symEnv →
      varIndex v < sconf.nextVarId + 1 := by
    rintro v (rfl | h)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hbelow v h)
  -- the formula and the concrete execution, for any assignment that matches the environment
  have hmain : ∀ (env : Env c) (assignment : Assignment c), EnvMatches assignment symEnv env →
      ∃ (iv : FF c) (varr : FFArray c),
        evalSimpleExprToFFValue env index = Except.ok iv ∧
        env.get? a = some (Value.array varr) ∧ arr.toList.length = varr.toList.length ∧
        evalFormula gconf assignment (readArrayChain idx sconf.nextVarId arr.toList 0)
          (macrosOf specs) =
          Except.ok (decide (varr.toList[iv.val]? = some (assignment.ff sconf.nextVarId))) := by
    intro env assignment hmatch
    obtain ⟨iv, hiv, hivm⟩ := resolveSimpleExpr_correct symEnv index env assignment idx hmatch hidx
    obtain ⟨v, henv, hvv⟩ := hmatch.2 a (SymValue.array arr) hg
    cases v with
    | scalar _ => simp only [symValMatches] at hvv
    | array varr =>
        simp only [symValMatches] at hvv
        exact ⟨iv, varr, hiv, henv, hvv.length_eq,
          readArrayChain_eval gconf assignment _ idx iv sconf.nextVarId hivm arr.toList
            varr.toList 0 hvv (Nat.zero_le _)⟩
  refine ⟨rfl, Nat.le_succ _, fun v hv => hfresh v (hvars_f v hv),
    fun v hv => hlt v (hvars_f v hv), fun v hv => hlt v (hvars_env v hv),
    fun v hv => hfresh v (hvars_env v hv), ?_, ?_⟩
  · intro env assignment hmatch env' hc
    obtain ⟨iv, varr, hiv, henv, hlen, _⟩ := hmain env assignment hmatch
    obtain ⟨v, hget, rfl⟩ := (evalReadArray_eq md gconf env out a index iv varr hiv henv env').mp hc
    let assignment' : Assignment c :=
      { assignment with ff := fun n => if n = sconf.nextVarId then v else assignment.ff n }
    have hout : assignment'.ff sconf.nextVarId = v := if_pos rfl
    have hagree : agreesOnFF (symEnvVars symEnv) assignment assignment' := by
      intro n hn
      exact (if_neg (Nat.ne_of_lt (hbelow (Var.ffv n) hn))).symm
    have hmatch' : EnvMatches assignment' symEnv env :=
      EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree hmatch
    obtain ⟨iv', varr', hiv', henv', _, heval⟩ := hmain env assignment' hmatch'
    have hivEq : iv' = iv := by rw [hiv] at hiv'; injection hiv' with h; exact h.symm
    have hvarrEq : varr' = varr := by
      rw [henv] at henv'; injection henv' with h; injection h with h; exact h.symm
    subst hivEq hvarrEq
    have hne : arr.toList ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      have : varr'.toList = [] := List.eq_nil_of_length_eq_zero hlen.symm
      rw [this] at hget
      simp at hget
    refine ⟨assignment', hagree, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro n hn
      refine if_neg (fun heq => hn ?_)
      rw [heq]
      exact Std.TreeSet.mem_union_of_left
        (readArrayChain_out_mem idx sconf.nextVarId arr.toList 0 hne)
    · rw [heval, hget, hout]; simp
    · exact EnvMatches_setVar assignment' symEnv env out _ _ hmatch'
        (by simp only [symValMatches, simpleValMatches_noBits, hout])
  · intro env assignment hmatch assignment' hagree heval_f
    have hmatch' : EnvMatches assignment' symEnv env :=
      EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree hmatch
    obtain ⟨iv, varr, hiv, henv, _, heval⟩ := hmain env assignment' hmatch'
    have hget : varr.toList[iv.val]? = some (assignment'.ff sconf.nextVarId) := by
      rw [heval] at heval_f
      injection heval_f with h
      exact of_decide_eq_true h
    refine ⟨_, (evalReadArray_eq md gconf env out a index iv varr hiv henv _).mpr
      ⟨_, hget, rfl⟩, ?_⟩
    exact EnvMatches_setVar assignment' symEnv env out _ _ hmatch'
      (by simp only [symValMatches, simpleValMatches_noBits])

/-- `seReadArray` correctly translates `evalReadArray` -- pure dispatch on whether the index is
    constant. -/
theorem seReadArray_correct {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (md : CmdMD) (out a : VarID)
    (index : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalReadArray md gconf env out a index)
      (fun symEnv => seReadArray md gconf sconf symEnv specs out a index) := by
  intro symEnv hbelow spec hspec_eq
  rcases seReadArray_ok md gconf sconf symEnv specs out a index spec hspec_eq with h | h
  · exact seReadArrayConstantIdx_correct gconf specs sconf md out a index symEnv hbelow
      spec h
  · exact seReadArrayNonConstantIdx_correct gconf specs sconf md out a index symEnv hbelow
      spec h

/-- `List.Forall₂` is preserved under simultaneously setting the same index on both lists, when
    the new elements are also `R`-related -- lets a symbolic array write's updated array stay
    matched with the concrete array's updated version. -/
private theorem list_forall2_set {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ (i : Nat) (x : α) (y : β), R x y → List.Forall₂ R (l1.set i x) (l2.set i y) := by
  intro l1 l2 h
  induction h with
  | nil => intro i x y _hxy; simp
  | cons hd tl ih =>
      intro i x y hxy
      cases i with
      | zero => exact List.Forall₂.cons hxy tl
      | succ i => exact List.Forall₂.cons hd (ih i x y hxy)

/-- `seWriteArrayConstantIdx` correctly translates `evalWriteArray`, when it succeeds -- it only
    ever succeeds when the index resolves to a constant, `a` is bound to an array with that index
    in bounds, and `value` resolves. The updated array (`arr.set indexValue.val v`) stays matched
    with the concrete updated array, since every untouched position keeps the match `EnvMatches`
    already gives (via `List.Forall₂`/`list_forall2_set`), and the touched position matches by
    `resolveSimpleExpr_correct`. -/
theorem seWriteArrayConstantIdx_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (a : VarID) (index value : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalWriteArray md gconf env a index value)
      (fun symEnv => seWriteArrayConstantIdx md gconf sconf symEnv specs a index value) := by
  intro symEnv hbelow spec hspec_eq
  cases hidx : tryEvalSimpleExprToFFValue symEnv index with
  | error msg => simp [seWriteArrayConstantIdx, hidx] at hspec_eq
  | ok indexValue =>
      cases hg : symEnv.get? a with
      | none =>
          simp [seWriteArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
            ← Std.TreeMap.get?_eq_getElem?, hg] at hspec_eq
      | some symVal =>
          cases symVal with
          | simple sv =>
              simp [seWriteArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                ← Std.TreeMap.get?_eq_getElem?, hg] at hspec_eq
          | array arr =>
              by_cases h : indexValue.val < arr.size
              · cases hval : resolveSimpleExpr symEnv value with
                | error msg =>
                    simp [seWriteArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                      ← Std.TreeMap.get?_eq_getElem?, hg, dif_pos h, hval] at hspec_eq
                | ok v =>
                    have hsub_arr : symValVars (SymValue.array arr) ⊆ symEnvVars symEnv :=
                      symValVars_subset_symEnvVars symEnv a (SymValue.array arr) hg
                    have hsub_v : simpleValVars v ⊆ symEnvVars symEnv :=
                      Corellzk2smt.SymExec.Correctness.Lemmas.resolveSimpleExpr_vars_subset symEnv
                        value v hval
                    cases hnew : gconf.sym_exec.new_var_array_write with
                    | true =>
                        simp only [seWriteArrayConstantIdx, hidx,
                          Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg,
                          dif_pos h, hval, hnew] at hspec_eq
                        injection hspec_eq with hspec_eq
                        subst hspec_eq
                        have hmemF : Var.ffv sconf.nextVarId ∈
                            ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                              (simpleSymValToTerm v)) := by
                          simp only [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff]
                          exact Or.inl (Std.TreeSet.mem_insert_self ..)
                        have hsub_newArr : ∀ v', v' ∈ symValVars (SymValue.array
                              (arr.set indexValue.val
                                (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))) →
                            v' ∈ symEnvVars symEnv ∨ v' = Var.ffv sconf.nextVarId := by
                          intro v' hv'
                          simp only [symValVars] at hv'
                          rw [← Array.foldl_toList] at hv'
                          rcases foldl_union_mem_elim simpleValVars
                              (arr.set indexValue.val
                                (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)).toList emptyVarSet
                              v' hv' with hh | hh
                          · exact absurd hh Std.TreeSet.not_mem_emptyc
                          · obtain ⟨x, hx, hvx⟩ := hh
                            rw [Array.toList_set] at hx
                            rcases List.mem_or_eq_of_mem_set hx with hx' | hx'
                            · exact Or.inl (symValVars_array_mem_below_subset arr x hx'
                                (symEnvVars symEnv) hsub_arr v' hvx)
                            · rw [hx'] at hvx
                              simp only [simpleValVars, simpleValOwnVars, Option.map_none,
                                Option.getD_none, Std.TreeSet.mem_union_iff] at hvx
                              rcases hvx with hh' | hh'
                              · rcases Std.TreeSet.mem_insert.mp hh' with heq | hmem
                                · exact Or.inr (Var_compare_eq_iff_eq.mp heq).symm
                                · exact absurd hmem Std.TreeSet.not_mem_emptyc
                              · exact absurd hh' Std.TreeSet.not_mem_emptyc
                        refine ⟨rfl, Nat.le_succ _, ?_, ?_, ?_, ?_,
                          ?_, ?_⟩
                        · intro v' hv'
                          rcases Std.TreeSet.mem_union_iff.mp hv' with hff | hb
                          · simp only [ffVarsOfFormula, ffVarsOfTerm,
                              ffVarsOfTerm_simpleSymValToTerm, Std.TreeSet.mem_union_iff] at hff
                            rcases hff with h1 | h2
                            · rcases Std.TreeSet.mem_insert.mp h1 with heq | hmem
                              · rw [← Var_compare_eq_iff_eq.mp heq]
                                exact Or.inr (le_refl _)
                              · exact absurd hmem Std.TreeSet.not_mem_emptyc
                            · exact Or.inl (hsub_v v'
                                (simpleValOwnVars_subset_simpleValVars v v' h2))
                          · simp only [bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
                              Std.TreeSet.mem_union_iff] at hb
                            rcases hb with h' | h' <;> exact absurd h' Std.TreeSet.not_mem_emptyc
                        · intro v' hv'
                          show varIndex v' < sconf.nextVarId + 1
                          rcases Std.TreeSet.mem_union_iff.mp hv' with hff | hb
                          · simp only [ffVarsOfFormula, ffVarsOfTerm,
                              ffVarsOfTerm_simpleSymValToTerm, Std.TreeSet.mem_union_iff] at hff
                            rcases hff with h1 | h2
                            · rcases Std.TreeSet.mem_insert.mp h1 with heq | hmem
                              · rw [← Var_compare_eq_iff_eq.mp heq]
                                simp only [varIndex]
                                omega
                              · exact absurd hmem Std.TreeSet.not_mem_emptyc
                            · have := hbelow v'
                                (hsub_v v' (simpleValOwnVars_subset_simpleValVars v v' h2))
                              omega
                          · simp only [bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
                              Std.TreeSet.mem_union_iff] at hb
                            rcases hb with h' | h' <;> exact absurd h' Std.TreeSet.not_mem_emptyc
                        · intro v' hv'
                          show varIndex v' < sconf.nextVarId + 1
                          rcases symEnvVars_setVar_subset symEnv a (SymValue.array
                              (arr.set indexValue.val
                                (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))) v' hv'
                            with hh | hh
                          · have := hbelow v' hh; omega
                          · rcases hsub_newArr v' hh with hh' | hh'
                            · have := hbelow v' hh'; omega
                            · rw [hh']; simp only [varIndex]; omega
                        · intro v' hv'
                          rcases symEnvVars_setVar_subset symEnv a (SymValue.array
                              (arr.set indexValue.val
                                (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩))) v' hv'
                            with hh | hh
                          · exact Or.inl hh
                          · rcases hsub_newArr v' hh with hh' | hh'
                            · exact Or.inl hh'
                            · rw [hh']; exact Or.inr (le_refl _)
                        · intro env assignment hmatch env' hc
                          have hpoint := hmatch.2
                          obtain ⟨vv, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                          cases vv with
                          | scalar _ => simp only [symValMatches] at hvv
                          | array varr =>
                              simp only [symValMatches] at hvv
                              have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                              simp only [Array.length_toList] at hlen
                              have h' : indexValue.val < varr.size := by omega
                              have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                                assignment indexValue hmatch hidx
                              obtain ⟨valueVal, hvalceval, hvmatch⟩ :=
                                resolveSimpleExpr_correct symEnv value env assignment v hmatch
                                  hval
                              simp only [evalWriteArray, hceval, hvalceval,
                                Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
                                ← Std.TreeMap.get?_eq_getElem?, dif_pos h'] at hc
                              injection hc with hc
                              set assignment' : Assignment c :=
                                { assignment with
                                  ff := fun n => if n = sconf.nextVarId then valueVal
                                    else assignment.ff n }
                                with hassignment'_def
                              have hagreeff : agreesOnFF (symEnvVars symEnv) assignment
                                  assignment' := by
                                intro n hn
                                have hne : n ≠ sconf.nextVarId :=
                                  Nat.ne_of_lt (hbelow (Var.ffv n) hn)
                                simp only [hassignment'_def, if_neg hne]
                              have hagreebool :
                                  agreesOnBool (symEnvVars symEnv) assignment assignment' :=
                                fun n _ => rfl
                              have hframeff : ∀ n, Var.ffv n ∉
                                  (ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                    (simpleSymValToTerm v)) ∪
                                   bVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                    (simpleSymValToTerm v))) →
                                  assignment'.ff n = assignment.ff n := by
                                intro n hn
                                have hne : n ≠ sconf.nextVarId := by
                                  intro heqn
                                  apply hn
                                  rw [heqn]
                                  exact Std.TreeSet.mem_union_of_left hmemF
                                simp only [hassignment'_def, if_neg hne]
                              have hframebool : ∀ n, Var.boolv n ∉
                                  (ffVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                    (simpleSymValToTerm v)) ∪
                                   bVarsOfFormula (FFFormula.eq (FFTerm.var sconf.nextVarId)
                                    (simpleSymValToTerm v))) →
                                  assignment'.bool n = assignment.bool n := fun n _ => rfl
                              have hsimpleMatchV' : simpleValMatches assignment' v valueVal :=
                                simpleValMatches_agreesOnFF_preserves assignment assignment' v
                                  valueVal (symEnvVars symEnv) hsub_v hagreeff hvmatch
                              have hevalTermV' : evalTerm gconf assignment'
                                  (simpleSymValToTerm v) (macrosOf specs) = Except.ok valueVal :=
                                evalTerm_simpleSymValToTerm gconf assignment' v valueVal
                                  (macrosOf specs) hsimpleMatchV'
                              have hffeval : assignment'.ff sconf.nextVarId = valueVal := by
                                simp [hassignment'_def]
                              have hsub_arr_elems : ∀ sv ∈ arr.toList,
                                  simpleValVars sv ⊆ symEnvVars symEnv :=
                                fun sv hsv => symValVars_array_mem_below_subset arr sv hsv
                                  (symEnvVars symEnv) hsub_arr
                              have hvv' : List.Forall₂ (simpleValMatches assignment') arr.toList
                                  varr.toList :=
                                forall2_simpleValMatches_agreesOnFF_preserves assignment
                                  assignment' arr.toList varr.toList (symEnvVars symEnv)
                                  hsub_arr_elems hagreeff hvv
                              have hnewElemMatch : simpleValMatches assignment'
                                  (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩) valueVal := by
                                simp only [simpleValMatches_noBits, hffeval]
                              have hmatchArr : List.Forall₂ (simpleValMatches assignment')
                                  (arr.set indexValue.val
                                    (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)).toList
                                  (varr.set indexValue.val valueVal).toList := by
                                rw [Array.toList_set, Array.toList_set]
                                exact list_forall2_set hvv' indexValue.val
                                  (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩) valueVal
                                  hnewElemMatch
                              refine ⟨assignment', hagreeff, hagreebool, hframeff, hframebool, ?_,
                                ?_⟩
                              · simp [evalFormula, evalTerm, hevalTermV', hffeval]
                              · rw [← hc]
                                exact EnvMatches_setVar assignment' symEnv env a
                                  (SymValue.array (arr.set indexValue.val
                                    (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)))
                                  (Value.array (varr.set indexValue.val valueVal))
                                  (EnvMatches_agreesOnFF_preserves assignment assignment' symEnv
                                    env hagreeff hmatch)
                                  (by simp only [symValMatches]; exact hmatchArr)
                        · intro env assignment hmatch assignment' hagree heval_f
                          have hmatch' : EnvMatches assignment' symEnv env :=
                            EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env
                              hagree hmatch
                          have hpoint := hmatch'.2
                          obtain ⟨vv, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                          cases vv with
                          | scalar _ => simp only [symValMatches] at hvv
                          | array varr =>
                              simp only [symValMatches] at hvv
                              have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                              simp only [Array.length_toList] at hlen
                              have h' : indexValue.val < varr.size := by omega
                              have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                                assignment' indexValue hmatch' hidx
                              obtain ⟨valueVal, hvalceval, hvmatch⟩ :=
                                resolveSimpleExpr_correct symEnv value env assignment' v hmatch'
                                  hval
                              have hevalTermV' : evalTerm gconf assignment'
                                  (simpleSymValToTerm v) (macrosOf specs) = Except.ok valueVal :=
                                evalTerm_simpleSymValToTerm gconf assignment' v valueVal
                                  (macrosOf specs) hvmatch
                              simp only [evalFormula, evalTerm, hevalTermV', Except.ok.injEq]
                                at heval_f
                              have hffeq : assignment'.ff sconf.nextVarId = valueVal :=
                                (beq_iff_eq ..).mp heval_f
                              have hnewElemMatch : simpleValMatches assignment'
                                  (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩) valueVal := by
                                simp only [simpleValMatches_noBits, hffeq]
                              have hmatchArr : List.Forall₂ (simpleValMatches assignment')
                                  (arr.set indexValue.val
                                    (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)).toList
                                  (varr.set indexValue.val valueVal).toList := by
                                rw [Array.toList_set, Array.toList_set]
                                exact list_forall2_set hvv indexValue.val
                                  (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩) valueVal
                                  hnewElemMatch
                              refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env a
                                (Value.array (varr.set indexValue.val valueVal)), ?_, ?_⟩
                              · simp only [evalWriteArray, hceval, hvalceval,
                                  Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
                                  ← Std.TreeMap.get?_eq_getElem?, dif_pos h']
                              · exact EnvMatches_setVar assignment' symEnv env a
                                  (SymValue.array (arr.set indexValue.val
                                    (SimpleSymVal.ffvar ⟨sconf.nextVarId, none⟩)))
                                  (Value.array (varr.set indexValue.val valueVal)) hmatch'
                                  (by simp only [symValMatches]; exact hmatchArr)
                    | false =>
                        simp only [seWriteArrayConstantIdx, hidx,
                          Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?, hg,
                          dif_pos h, hval, hnew] at hspec_eq
                        injection hspec_eq with hspec_eq
                        subst hspec_eq
                        have hsub_newArr : symValVars
                            (SymValue.array (arr.set indexValue.val v)) ⊆ symEnvVars symEnv := by
                          intro v' hv'
                          simp only [symValVars] at hv'
                          rw [← Array.foldl_toList] at hv'
                          rcases foldl_union_mem_elim simpleValVars
                              (arr.set indexValue.val v).toList emptyVarSet v' hv' with hh | hh
                          · exact absurd hh Std.TreeSet.not_mem_emptyc
                          · obtain ⟨x, hx, hvx⟩ := hh
                            rw [Array.toList_set] at hx
                            rcases List.mem_or_eq_of_mem_set hx with hx' | hx'
                            · exact symValVars_array_mem_below_subset arr x hx' (symEnvVars symEnv)
                                hsub_arr v' hvx
                            · rw [hx'] at hvx
                              exact hsub_v v' hvx
                        refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_, ?_,
                          ?_⟩
                        · intro v' hv'
                          rcases Std.TreeSet.mem_union_iff.mp hv' with hh | hh <;>
                            simp only [ffVarsOfFormula, bVarsOfFormula] at hh <;>
                            exact absurd hh Std.TreeSet.not_mem_emptyc
                        · intro v' hv'
                          rcases Std.TreeSet.mem_union_iff.mp hv' with hh | hh <;>
                            simp only [ffVarsOfFormula, bVarsOfFormula] at hh <;>
                            exact absurd hh Std.TreeSet.not_mem_emptyc
                        · intro v' hv'
                          rcases symEnvVars_setVar_subset symEnv a
                              (SymValue.array (arr.set indexValue.val v)) v' hv' with hh | hh
                          · exact hbelow v' hh
                          · exact hbelow v' (hsub_newArr v' hh)
                        · intro v' hv'
                          rcases symEnvVars_setVar_subset symEnv a
                              (SymValue.array (arr.set indexValue.val v)) v' hv' with hh | hh
                          · exact Or.inl hh
                          · exact Or.inl (hsub_newArr v' hh)
                        · intro env assignment hmatch env' hc
                          have hpoint := hmatch.2
                          obtain ⟨vv, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                          cases vv with
                          | scalar _ => simp only [symValMatches] at hvv
                          | array varr =>
                              simp only [symValMatches] at hvv
                              have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                              simp only [Array.length_toList] at hlen
                              have h' : indexValue.val < varr.size := by omega
                              have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                                assignment indexValue hmatch hidx
                              obtain ⟨valueVal, hvalceval, hvmatch⟩ :=
                                resolveSimpleExpr_correct symEnv value env assignment v hmatch
                                  hval
                              simp only [evalWriteArray, hceval, hvalceval,
                                Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
                                ← Std.TreeMap.get?_eq_getElem?, dif_pos h'] at hc
                              injection hc with hc
                              have hmatchArr : List.Forall₂ (simpleValMatches assignment)
                                  (arr.set indexValue.val v).toList
                                  (varr.set indexValue.val valueVal).toList := by
                                rw [Array.toList_set, Array.toList_set]
                                exact list_forall2_set hvv indexValue.val v valueVal hvmatch
                              refine ⟨assignment, (fun n _ => rfl), (fun n _ => rfl),
                                (fun n _ => rfl), (fun n _ => rfl), ?_, ?_⟩
                              · simp only [evalFormula]
                              · rw [← hc]
                                exact EnvMatches_setVar assignment symEnv env a
                                  (SymValue.array (arr.set indexValue.val v))
                                  (Value.array (varr.set indexValue.val valueVal)) hmatch
                                  (by simp only [symValMatches]; exact hmatchArr)
                        · intro env assignment hmatch assignment' hagree _heval_f
                          have hmatch' := EnvMatches_agreesOnFF_preserves assignment assignment'
                            symEnv env hagree hmatch
                          have hpoint := hmatch'.2
                          obtain ⟨vv, henv, hvv⟩ := hpoint a (SymValue.array arr) hg
                          cases vv with
                          | scalar _ => simp only [symValMatches] at hvv
                          | array varr =>
                              simp only [symValMatches] at hvv
                              have hlen : arr.toList.length = varr.toList.length := hvv.length_eq
                              simp only [Array.length_toList] at hlen
                              have h' : indexValue.val < varr.size := by omega
                              have hceval := tryEvalSimpleExprToFFValue_correct symEnv index env
                                assignment' indexValue hmatch' hidx
                              obtain ⟨valueVal, hvalceval, hvmatch⟩ :=
                                resolveSimpleExpr_correct symEnv value env assignment' v hmatch'
                                  hval
                              have hmatchArr : List.Forall₂ (simpleValMatches assignment')
                                  (arr.set indexValue.val v).toList
                                  (varr.set indexValue.val valueVal).toList := by
                                rw [Array.toList_set, Array.toList_set]
                                exact list_forall2_set hvv indexValue.val v valueVal hvmatch
                              refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env a
                                (Value.array (varr.set indexValue.val valueVal)), ?_, ?_⟩
                              · simp only [evalWriteArray, hceval, hvalceval,
                                  Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
                                  ← Std.TreeMap.get?_eq_getElem?, dif_pos h']
                              · exact EnvMatches_setVar assignment' symEnv env a
                                  (SymValue.array (arr.set indexValue.val v))
                                  (Value.array (varr.set indexValue.val valueVal)) hmatch'
                                  (by simp only [symValMatches]; exact hmatchArr)
              · simp [seWriteArrayConstantIdx, hidx, Corellzk2smt.SymExec.Basic.getVar,
                  ← Std.TreeMap.get?_eq_getElem?, hg, dif_neg h] at hspec_eq

-- ---------------------------------------------------------------------------
-- `seWriteArrayNonConstantIdx`
-- ---------------------------------------------------------------------------

/-- A position smaller than the prime is the index iff it is the value of the index. -/
theorem natCast_eq_iff_val {c : ZKConfig} (iv : FF c) (i : Nat) (hi : i < c.p) :
    iv = (i : FF c) ↔ iv.val = i := by
  constructor
  · intro h; rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · intro h; rw [← h, ZMod.natCast_zmod_val]

/-- The value of `indexInBounds`: whether the value of the index is smaller than `n`. -/
theorem indexInBounds_eval {c : ZKConfig} (gconf : GlobalConfig c) (assignment : Assignment c)
    (ms : List (FFMacro c)) (idx : SimpleSymVal c) (iv : FF c)
    (hidx : simpleValMatches assignment idx iv) :
    ∀ (n : Nat), n ≤ c.p →
      evalFormula gconf assignment (indexInBounds idx n) ms = Except.ok (decide (iv.val < n)) := by
  intro n
  induction n with
  | zero => intro _; simp [indexInBounds, evalFormula]
  | succ i ih =>
      intro hn
      have h1 := evalTerm_simpleSymValToTerm gconf assignment idx iv ms hidx
      have h2 : (iv == (i : FF c)) = decide (iv.val = i) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
        exact natCast_eq_iff_val iv i hn
      simp only [indexInBounds, evalFormula, evalTerm, h1, ih (Nat.le_of_succ_le hn), h2]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_iff]
      omega

/-- The variables of `indexInBounds` are those of the index. -/
theorem indexInBounds_vars {c : ZKConfig} (idx : SimpleSymVal c) (v : Var) :
    ∀ (n : Nat), v ∈ ffVarsOfFormula (indexInBounds idx n) ∪ bVarsOfFormula (indexInBounds idx n) →
      v ∈ simpleValVars idx := by
  intro n
  induction n with
  | zero =>
      intro hv
      simp only [indexInBounds, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
        or_self] at hv
      exact absurd hv Std.TreeSet.not_mem_emptyc
  | succ i ih =>
      intro hv
      rcases Std.TreeSet.mem_union_iff.mp hv with h | h
      · simp only [indexInBounds, ffVarsOfFormula, ffVarsOfTerm, ffVarsOfTerm_simpleSymValToTerm,
          Std.TreeSet.mem_union_iff] at h
        rcases h with h | h | h
        · exact ih (Std.TreeSet.mem_union_of_left h)
        · exact simpleValOwnVars_subset_simpleValVars idx v h
        · exact absurd h Std.TreeSet.not_mem_emptyc
      · simp only [indexInBounds, bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
          Std.TreeSet.mem_union_iff] at h
        rcases h with h | h | h
        · exact ih (Std.TreeSet.mem_union_of_right h)
        · exact absurd h Std.TreeSet.not_mem_emptyc
        · exact absurd h Std.TreeSet.not_mem_emptyc

theorem indexInBounds_names_below {c : ZKConfig} (idx : SimpleSymVal c) (badName : String) :
    ∀ (n : Nat), FormulaNamesBelow (indexInBounds idx n) badName := by
  intro n
  induction n with
  | zero => trivial
  | succ i ih =>
      exact ⟨ih, simpleSymValToTerm_names_below idx badName, trivial⟩

/-- The formula that `writeArrayElems` generates for the element at position `i`. -/
def writeArrayElemF {c : ZKConfig} (idx value elem : SimpleSymVal c) (i x : Nat) : FFFormula c :=
  FFFormula.ite
    (FFFormula.eq (simpleSymValToTerm idx) (FFTerm.val (i : FF c)))
    (FFFormula.eq (FFTerm.var x) (simpleSymValToTerm value))
    (FFFormula.eq (FFTerm.var x) (simpleSymValToTerm elem))

theorem writeArrayElems_cons_agree {c : ZKConfig} (idx value elem : SimpleSymVal c)
    (rest : List (SimpleSymVal c)) (i nv : Nat) (h : simpleSymValAgree value elem = true) :
    writeArrayElems idx value (elem :: rest) i nv =
      (mergeAgreeingVals value elem :: (writeArrayElems idx value rest (i + 1) nv).1,
        (writeArrayElems idx value rest (i + 1) nv).2.1,
        (writeArrayElems idx value rest (i + 1) nv).2.2) := by
  simp only [writeArrayElems, h, if_true]

theorem writeArrayElems_cons_differ {c : ZKConfig} (idx value elem : SimpleSymVal c)
    (rest : List (SimpleSymVal c)) (i nv : Nat) (h : simpleSymValAgree value elem = false) :
    writeArrayElems idx value (elem :: rest) i nv =
      (.ffvar ⟨nv, none⟩ :: (writeArrayElems idx value rest (i + 1) (nv + 1)).1,
        (writeArrayElems idx value rest (i + 1) (nv + 1)).2.1,
        .and (writeArrayElemF idx value elem i nv)
          (writeArrayElems idx value rest (i + 1) (nv + 1)).2.2) := by
  simp only [writeArrayElems, h, Bool.false_eq_true, if_false, writeArrayElemF]

/-- The value of `writeArrayElemF`: whether the new variable is the written value or the original
    element, depending on whether `i` is the position to be written. -/
theorem writeArrayElemF_eval {c : ZKConfig} (gconf : GlobalConfig c) (assignment : Assignment c)
    (ms : List (FFMacro c)) (idx value elem : SimpleSymVal c) (iv vv ev : FF c) (i x : Nat)
    (hi : i < c.p) (hidx : simpleValMatches assignment idx iv)
    (hvalue : simpleValMatches assignment value vv) (helem : simpleValMatches assignment elem ev) :
    evalFormula gconf assignment (writeArrayElemF idx value elem i x) ms =
      Except.ok (decide (assignment.ff x = if i = iv.val then vv else ev)) := by
  have h1 := evalTerm_simpleSymValToTerm gconf assignment idx iv ms hidx
  have h2 := evalTerm_simpleSymValToTerm gconf assignment value vv ms hvalue
  have h3 := evalTerm_simpleSymValToTerm gconf assignment elem ev ms helem
  simp only [writeArrayElemF, evalFormula, evalTerm, h1, h2, h3]
  by_cases heq : i = iv.val
  · have hb : (iv == (i : FF c)) = true :=
      beq_iff_eq.mpr ((natCast_eq_iff_val iv i hi).mpr heq.symm)
    simp only [hb, if_true, if_pos heq]
    rfl
  · have hb : (iv == (i : FF c)) = false :=
      beq_eq_false_iff_ne.mpr (fun h => heq ((natCast_eq_iff_val iv i hi).mp h).symm)
    simp only [hb, Bool.false_eq_true, if_false, if_neg heq]
    rfl

/-- The variables of `writeArrayElemF`: the new one, and those of the index, value and element. -/
theorem writeArrayElemF_vars {c : ZKConfig} (idx value elem : SimpleSymVal c) (i x : Nat)
    (v : Var) (hv : v ∈ ffVarsOfFormula (writeArrayElemF idx value elem i x) ∪
      bVarsOfFormula (writeArrayElemF idx value elem i x)) :
    v = Var.ffv x ∨ v ∈ simpleValVars idx ∨ v ∈ simpleValVars value ∨ v ∈ simpleValVars elem := by
  have hx : v ∈ emptyVarSet.insert (Var.ffv x) → v = Var.ffv x := by
    intro h
    rcases Std.TreeSet.mem_insert.mp h with heq | hmem
    · exact (Var_compare_eq_iff_eq.mp heq).symm
    · exact absurd hmem Std.TreeSet.not_mem_emptyc
  rcases Std.TreeSet.mem_union_iff.mp hv with h | h
  · simp only [writeArrayElemF, ffVarsOfFormula, ffVarsOfTerm, ffVarsOfTerm_simpleSymValToTerm,
      Std.TreeSet.mem_union_iff] at h
    rcases h with ((h | h) | (h | h)) | (h | h)
    · exact Or.inr (Or.inl (simpleValOwnVars_subset_simpleValVars idx v h))
    · exact absurd h Std.TreeSet.not_mem_emptyc
    · exact Or.inl (hx h)
    · exact Or.inr (Or.inr (Or.inl (simpleValOwnVars_subset_simpleValVars value v h)))
    · exact Or.inl (hx h)
    · exact Or.inr (Or.inr (Or.inr (simpleValOwnVars_subset_simpleValVars elem v h)))
  · simp only [writeArrayElemF, bVarsOfFormula, bVarsOfTerm, bVarsOfTerm_simpleSymValToTerm,
      Std.TreeSet.mem_union_iff] at h
    rcases h with ((h | h) | (h | h)) | (h | h) <;> exact absurd h Std.TreeSet.not_mem_emptyc

theorem writeArrayElemF_new_mem {c : ZKConfig} (idx value elem : SimpleSymVal c) (i x : Nat) :
    Var.ffv x ∈ ffVarsOfFormula (writeArrayElemF idx value elem i x) := by
  simp only [writeArrayElemF, ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_union_iff]
  exact Or.inl (Or.inr (Or.inl (Std.TreeSet.mem_insert_self ..)))

/-- `writeArrayElems` never lowers the variable counter. -/
theorem writeArrayElems_mono {c : ZKConfig} (idx value : SimpleSymVal c) :
    ∀ (elems : List (SimpleSymVal c)) (i nv : Nat),
      nv ≤ (writeArrayElems idx value elems i nv).2.1 := by
  intro elems
  induction elems with
  | nil => intro i nv; exact le_refl _
  | cons elem rest ih =>
      intro i nv
      cases hag : simpleSymValAgree value elem with
      | true => rw [writeArrayElems_cons_agree idx value elem rest i nv hag]; exact ih (i + 1) nv
      | false =>
          rw [writeArrayElems_cons_differ idx value elem rest i nv hag]
          exact Nat.le_of_succ_le (ih (i + 1) (nv + 1))

/-- The variables of what `writeArrayElems` returns, in the formula or in the new elements: those
    of the index, value and elements (all in `vs`), and the new ones. -/
theorem writeArrayElems_vars {c : ZKConfig} (idx value : SimpleSymVal c) (vs : VarSet)
    (hidx : simpleValVars idx ⊆ vs) (hvalue : simpleValVars value ⊆ vs) (v : Var) :
    ∀ (elems : List (SimpleSymVal c)) (i nv : Nat), (∀ e ∈ elems, simpleValVars e ⊆ vs) →
      (v ∈ ffVarsOfFormula (writeArrayElems idx value elems i nv).2.2 ∪
          bVarsOfFormula (writeArrayElems idx value elems i nv).2.2 ∨
        ∃ e ∈ (writeArrayElems idx value elems i nv).1, v ∈ simpleValVars e) →
      v ∈ vs ∨ (nv ≤ varIndex v ∧ varIndex v < (writeArrayElems idx value elems i nv).2.1) := by
  intro elems
  induction elems with
  | nil =>
      intro i nv _ hv
      simp only [writeArrayElems, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
        or_self, List.not_mem_nil, false_and, exists_false, or_false] at hv
      exact absurd hv Std.TreeSet.not_mem_emptyc
  | cons elem rest ih =>
      intro i nv helems hv
      have helem := helems elem List.mem_cons_self
      have hrest : ∀ e ∈ rest, simpleValVars e ⊆ vs :=
        fun e he => helems e (List.mem_cons_of_mem _ he)
      cases hag : simpleSymValAgree value elem with
      | true =>
          rw [writeArrayElems_cons_agree idx value elem rest i nv hag] at hv ⊢
          rcases hv with hv | ⟨e, he, hve⟩
          · exact ih (i + 1) nv hrest (Or.inl hv)
          · rcases List.mem_cons.mp he with rfl | he
            · exact Or.inl (hvalue v (mergeAgreeingVals_vars_subset value elem v hve))
            · exact ih (i + 1) nv hrest (Or.inr ⟨e, he, hve⟩)
      | false =>
          rw [writeArrayElems_cons_differ idx value elem rest i nv hag] at hv ⊢
          have hmono := writeArrayElems_mono idx value rest (i + 1) (nv + 1)
          have hnew : v = Var.ffv nv → v ∈ vs ∨ (nv ≤ varIndex v ∧
              varIndex v < (writeArrayElems idx value rest (i + 1) (nv + 1)).2.1) := by
            intro h; rw [h]; exact Or.inr ⟨le_refl _, hmono⟩
          have hrec : (v ∈ ffVarsOfFormula (writeArrayElems idx value rest (i + 1) (nv + 1)).2.2 ∪
                bVarsOfFormula (writeArrayElems idx value rest (i + 1) (nv + 1)).2.2 ∨
              ∃ e ∈ (writeArrayElems idx value rest (i + 1) (nv + 1)).1, v ∈ simpleValVars e) →
              v ∈ vs ∨ (nv ≤ varIndex v ∧
                varIndex v < (writeArrayElems idx value rest (i + 1) (nv + 1)).2.1) := by
            intro h
            rcases ih (i + 1) (nv + 1) hrest h with h | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr ⟨Nat.le_of_succ_le h1, h2⟩
          rcases hv with hv | ⟨e, he, hve⟩
          · have hsplit : v ∈ ffVarsOfFormula (writeArrayElemF idx value elem i nv) ∪
                  bVarsOfFormula (writeArrayElemF idx value elem i nv) ∨
                v ∈ ffVarsOfFormula (writeArrayElems idx value rest (i + 1) (nv + 1)).2.2 ∪
                  bVarsOfFormula (writeArrayElems idx value rest (i + 1) (nv + 1)).2.2 := by
              simp only [ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff] at hv ⊢
              rcases hv with (h | h) | (h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
            rcases hsplit with h | h
            · rcases writeArrayElemF_vars idx value elem i nv v h with h | h | h | h
              · exact hnew h
              · exact Or.inl (hidx v h)
              · exact Or.inl (hvalue v h)
              · exact Or.inl (helem v h)
            · exact hrec (Or.inl h)
          · rcases List.mem_cons.mp he with rfl | he
            · simp only [simpleValVars, simpleValOwnVars, Option.map_none, Option.getD_none,
                Std.TreeSet.mem_union_iff] at hve
              rcases hve with h | h
              · rcases Std.TreeSet.mem_insert.mp h with heq | hmem
                · exact hnew (Var_compare_eq_iff_eq.mp heq).symm
                · exact absurd hmem Std.TreeSet.not_mem_emptyc
              · exact absurd h Std.TreeSet.not_mem_emptyc
            · exact hrec (Or.inr ⟨e, he, hve⟩)

theorem writeArrayElems_names_below {c : ZKConfig} (idx value : SimpleSymVal c)
    (badName : String) :
    ∀ (elems : List (SimpleSymVal c)) (i nv : Nat),
      FormulaNamesBelow (writeArrayElems idx value elems i nv).2.2 badName := by
  intro elems
  induction elems with
  | nil => intro i nv; trivial
  | cons elem rest ih =>
      intro i nv
      cases hag : simpleSymValAgree value elem with
      | true => rw [writeArrayElems_cons_agree idx value elem rest i nv hag]; exact ih (i + 1) nv
      | false =>
          rw [writeArrayElems_cons_differ idx value elem rest i nv hag]
          refine ⟨?_, ih (i + 1) (nv + 1)⟩
          simp [writeArrayElemF, FormulaNamesBelow, TermNamesBelow, simpleSymValToTerm_names_below]

/-- The values of the elements after writing `vv` at position `k`, where the first element of
    `vals` is at position `i`. -/
def writeVals {c : ZKConfig} (vv : FF c) (k : Nat) (vals : List (FF c)) (i : Nat) : List (FF c) :=
  match vals with
  | [] => []
  | v :: rest => (if i = k then vv else v) :: writeVals vv k rest (i + 1)

theorem writeVals_eq_set {c : ZKConfig} (vv : FF c) :
    ∀ (vals : List (FF c)) (i d : Nat), writeVals vv (i + d) vals i = vals.set d vv := by
  have hpast : ∀ (vals : List (FF c)) (i k : Nat), k < i → writeVals vv k vals i = vals := by
    intro vals
    induction vals with
    | nil => intro i k _; rfl
    | cons v rest ih =>
        intro i k h
        simp only [writeVals, if_neg (Nat.ne_of_gt h), ih (i + 1) k (Nat.lt_succ_of_lt h)]
  intro vals
  induction vals with
  | nil => intro i d; rfl
  | cons v rest ih =>
      intro i d
      cases d with
      | zero =>
          simp only [writeVals, Nat.add_zero, if_true, List.set_cons_zero,
            hpast rest (i + 1) i (Nat.lt_succ_self i)]
      | succ d =>
          have hne : i ≠ i + (d + 1) := by omega
          have harg : i + (d + 1) = (i + 1) + d := by omega
          simp only [writeVals, if_neg hne, List.set_cons_succ]
          rw [harg, ih (i + 1) d]

/-- The case of an element that is the same as the written value: it matches both. -/
theorem mergeAgreeingVals_match_ite {c : ZKConfig} (assignment : Assignment c)
    (value elem : SimpleSymVal c) (vv ev : FF c) (p : Prop) [Decidable p]
    (hag : simpleSymValAgree value elem = true) (hvalue : simpleValMatches assignment value vv)
    (helem : simpleValMatches assignment elem ev) :
    simpleValMatches assignment (mergeAgreeingVals value elem) (if p then vv else ev) := by
  split
  · exact mergeAgreeingVals_match_left assignment value elem vv hvalue
  · exact mergeAgreeingVals_match_right assignment value elem hag ev helem

/-- If the formula of `writeArrayElems` is satisfied, then the new elements have the values that
    result from writing the value. -/
theorem writeArrayElems_match {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c))
    (assignment : Assignment c) (idx value : SimpleSymVal c) (iv vv : FF c)
    (hidx : simpleValMatches assignment idx iv) (hvalue : simpleValMatches assignment value vv) :
    ∀ (elems : List (SimpleSymVal c)) (vals : List (FF c)) (i nv : Nat),
      List.Forall₂ (simpleValMatches assignment) elems vals → i + elems.length ≤ c.p →
      evalFormula gconf assignment (writeArrayElems idx value elems i nv).2.2 ms
        = Except.ok true →
      List.Forall₂ (simpleValMatches assignment) (writeArrayElems idx value elems i nv).1
        (writeVals vv iv.val vals i) := by
  intro elems vals i nv hmatch
  induction hmatch generalizing i nv with
  | nil => intro _ _; exact List.Forall₂.nil
  | @cons elem ev rest vals' helem _ ih =>
      intro hlen hf
      simp only [List.length_cons] at hlen
      cases hag : simpleSymValAgree value elem with
      | true =>
          rw [writeArrayElems_cons_agree idx value elem rest i nv hag] at hf ⊢
          exact List.Forall₂.cons
            (mergeAgreeingVals_match_ite assignment value elem vv ev _ hag hvalue helem)
            (ih (i + 1) nv (by omega) hf)
      | false =>
          rw [writeArrayElems_cons_differ idx value elem rest i nv hag] at hf ⊢
          obtain ⟨h1, h2⟩ := Corellzk2smt.SymExec.Correctness.Lemmas.evalFormula_and_elim gconf
            assignment _ _ ms hf
          rw [writeArrayElemF_eval gconf assignment ms idx value elem iv vv ev i nv (by omega)
            hidx hvalue helem] at h1
          injection h1 with h1
          exact List.Forall₂.cons
            ((simpleValMatches_noBits assignment nv _).mpr (of_decide_eq_true h1))
            (ih (i + 1) (nv + 1) (by omega) h2)

/-- The formula of `writeArrayElems` can always be satisfied, by changing only the new
    variables. -/
theorem writeArrayElems_extend {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c))
    (idx value : SimpleSymVal c) (iv vv : FF c) (vs : VarSet)
    (hidxs : simpleValVars idx ⊆ vs) (hvalues : simpleValVars value ⊆ vs) :
    ∀ (elems : List (SimpleSymVal c)) (vals : List (FF c)) (i nv : Nat) (a : Assignment c),
      varSetBelow vs nv → (∀ e ∈ elems, simpleValVars e ⊆ vs) → i + elems.length ≤ c.p →
      simpleValMatches a idx iv → simpleValMatches a value vv →
      List.Forall₂ (simpleValMatches a) elems vals →
      ∃ a' : Assignment c, (∀ n, n < nv → a'.ff n = a.ff n) ∧ (∀ n, a'.bool n = a.bool n) ∧
        (∀ n, Var.ffv n ∉ ffVarsOfFormula (writeArrayElems idx value elems i nv).2.2 →
          a'.ff n = a.ff n) ∧
        evalFormula gconf a' (writeArrayElems idx value elems i nv).2.2 ms = Except.ok true := by
  intro elems
  induction elems with
  | nil =>
      intro vals i nv a _ _ _ _ _ _
      exact ⟨a, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, by simp only [writeArrayElems,
        evalFormula]⟩
  | cons elem rest ih =>
      intro vals i nv a hbelow helems hlen hidx hvalue hmatch
      cases hmatch with
      | @cons _ ev _ vals' helem hrest =>
      simp only [List.length_cons] at hlen
      have hrests : ∀ e ∈ rest, simpleValVars e ⊆ vs :=
        fun e he => helems e (List.mem_cons_of_mem _ he)
      cases hag : simpleSymValAgree value elem with
      | true =>
          rw [writeArrayElems_cons_agree idx value elem rest i nv hag]
          exact ih vals' (i + 1) nv a hbelow hrests (by omega) hidx hvalue hrest
      | false =>
          rw [writeArrayElems_cons_differ idx value elem rest i nv hag]
          let a1 : Assignment c :=
            { a with ff := fun n => if n = nv then (if i = iv.val then vv else ev) else a.ff n }
          have hnew : a1.ff nv = if i = iv.val then vv else ev := if_pos rfl
          have hold : ∀ n, n ≠ nv → a1.ff n = a.ff n := fun n hn => if_neg hn
          have hagree1 : agreesOnFF vs a a1 :=
            fun n hn => (hold n (Nat.ne_of_lt (hbelow (Var.ffv n) hn))).symm
          have hbelow1 : varSetBelow vs (nv + 1) := varSetBelow_mono (Nat.le_succ _) hbelow
          obtain ⟨a', hlow, hbool, hframe, heval⟩ := ih vals' (i + 1) (nv + 1) a1 hbelow1 hrests
            (by omega)
            (simpleValMatches_agreesOnFF_preserves a a1 idx iv vs hidxs hagree1 hidx)
            (simpleValMatches_agreesOnFF_preserves a a1 value vv vs hvalues hagree1 hvalue)
            (forall2_simpleValMatches_agreesOnFF_preserves a a1 rest vals' vs hrests hagree1 hrest)
          have hagree : agreesOnFF vs a a' := by
            intro n hn
            rw [hlow n (hbelow1 (Var.ffv n) hn)]
            exact hagree1 n hn
          refine ⟨a', ?_, hbool, ?_, ?_⟩
          · intro n hn
            rw [hlow n (Nat.lt_succ_of_lt hn), hold n (Nat.ne_of_lt hn)]
          · intro n hn
            simp only [ffVarsOfFormula, Std.TreeSet.mem_union_iff, not_or] at hn
            rw [hframe n hn.2]
            refine hold n (fun heq => hn.1 ?_)
            rw [heq]
            exact writeArrayElemF_new_mem idx value elem i nv
          · refine Corellzk2smt.SymExec.Correctness.Lemmas.evalFormula_and_intro gconf a' _ _ ms
              ?_ heval
            rw [writeArrayElemF_eval gconf a' ms idx value elem iv vv ev i nv (by omega)
              (simpleValMatches_agreesOnFF_preserves a a' idx iv vs hidxs hagree hidx)
              (simpleValMatches_agreesOnFF_preserves a a' value vv vs hvalues hagree hvalue)
              (simpleValMatches_agreesOnFF_preserves a a' elem ev vs
                (helems elem List.mem_cons_self) hagree helem),
              hlow nv (Nat.lt_succ_self _), hnew]
            simp

/-- What `seWriteArrayNonConstantIdx` returns when it succeeds. -/
theorem seWriteArrayNonConstantIdx_ok {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (specs : List (FuncSpec c)) (a : VarID)
    (index value : SimpleExpr c) (spec : CmdsSpec c)
    (h : seWriteArrayNonConstantIdx md gconf sconf symEnv specs a index value = Except.ok spec) :
    ∃ idx v arr, resolveSimpleExpr symEnv index = Except.ok idx ∧
      resolveSimpleExpr symEnv value = Except.ok v ∧
      symEnv.get? a = some (SymValue.array arr) ∧ arr.size ≤ c.p ∧
      spec = {
        inSymEnv := symEnv,
        outSymEnv := Corellzk2smt.SymExec.Basic.setVar symEnv a
          (SymValue.array (writeArrayElems idx v arr.toList 0 sconf.nextVarId).1.toArray),
        f := FFFormula.and (indexInBounds idx arr.size)
          (writeArrayElems idx v arr.toList 0 sconf.nextVarId).2.2,
        nextVarId := (writeArrayElems idx v arr.toList 0 sconf.nextVarId).2.1 } := by
  simp only [seWriteArrayNonConstantIdx, Corellzk2smt.SymExec.Basic.getVar] at h
  cases hidx : resolveSimpleExpr symEnv index with
  | error msg => simp [hidx] at h
  | ok idx =>
      cases hval : resolveSimpleExpr symEnv value with
      | error msg => simp [hidx, hval] at h
      | ok v =>
          cases hg : symEnv.get? a with
          | none => simp [hidx, hval, ← Std.TreeMap.get?_eq_getElem?, hg] at h
          | some symVal =>
              cases symVal with
              | simple sv => simp [hidx, hval, ← Std.TreeMap.get?_eq_getElem?, hg] at h
              | array arr =>
                  by_cases hsize : arr.size ≤ c.p
                  · simp only [hidx, hval, hg, if_pos hsize] at h
                    injection h with h
                    exact ⟨idx, v, arr, rfl, rfl, rfl, hsize, h.symm⟩
                  · simp only [hidx, hval, hg, if_neg hsize] at h
                    cases h

/-- `seWriteArray` succeeds only via one of its two cases. -/
theorem seWriteArray_ok {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (specs : List (FuncSpec c)) (a : VarID)
    (index value : SimpleExpr c) (spec : CmdsSpec c)
    (h : seWriteArray md gconf sconf symEnv specs a index value = Except.ok spec) :
    seWriteArrayConstantIdx md gconf sconf symEnv specs a index value = Except.ok spec ∨
      seWriteArrayNonConstantIdx md gconf sconf symEnv specs a index value = Except.ok spec := by
  simp only [seWriteArray] at h
  cases hconst : seWriteArrayConstantIdx md gconf sconf symEnv specs a index value with
  | ok spec' => rw [hconst] at h; exact Or.inl h
  | error msg =>
      rw [hconst] at h
      cases hidx : tryEvalSimpleExprToFFValue symEnv index with
      | ok _ => simp [hidx] at h
      | error _ => simp only [hidx] at h; exact Or.inr h

/-- `evalWriteArray` in terms of `writeVals`, for an array, an index and a value that are known. -/
theorem evalWriteArray_eq {c : ZKConfig} (md : CmdMD) (gconf : GlobalConfig c) (env : Env c)
    (a : VarID) (index value : SimpleExpr c) (iv vv : FF c) (varr : FFArray c)
    (hidx : evalSimpleExprToFFValue env index = Except.ok iv)
    (hval : evalSimpleExprToFFValue env value = Except.ok vv)
    (henv : env.get? a = some (Value.array varr)) (env' : Env c) :
    evalWriteArray md gconf env a index value = Except.ok env' ↔
      iv.val < varr.size ∧
        env' = Corellzk2smt.Language.Core.Semantics.Basic.setVar env a
          (Value.array (writeVals vv iv.val varr.toList 0).toArray) := by
  have hset : writeVals vv iv.val varr.toList 0 = varr.toList.set iv.val vv := by
    have h := writeVals_eq_set vv varr.toList 0 iv.val
    rwa [Nat.zero_add] at h
  simp only [evalWriteArray, hidx, hval, Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv]
  by_cases h : iv.val < varr.size
  · have harr : varr.set iv.val vv h = (writeVals vv iv.val varr.toList 0).toArray := by
      rw [hset, ← Array.toList_set]
    rw [dif_pos h, harr]
    constructor
    · intro he; injection he with he; exact ⟨h, he.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  · simp [dif_neg h, h]

/-- `seWriteArrayNonConstantIdx` correctly translates `evalWriteArray`. -/
theorem seWriteArrayNonConstantIdx_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (a : VarID) (index value : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalWriteArray md gconf env a index value)
      (fun symEnv => seWriteArrayNonConstantIdx md gconf sconf symEnv specs a index value) := by
  intro symEnv hbelow spec hspec_eq
  obtain ⟨idx, v, arr, hidx, hval, hg, hsize, rfl⟩ :=
    seWriteArrayNonConstantIdx_ok md gconf sconf symEnv specs a index value spec hspec_eq
  have hsub_arr : ∀ e ∈ arr.toList, simpleValVars e ⊆ symEnvVars symEnv :=
    fun e he => symValVars_array_mem_below_subset arr e he (symEnvVars symEnv)
      (symValVars_subset_symEnvVars symEnv a (SymValue.array arr) hg)
  have hsub_idx : simpleValVars idx ⊆ symEnvVars symEnv :=
    Corellzk2smt.SymExec.Correctness.Lemmas.resolveSimpleExpr_vars_subset symEnv index idx hidx
  have hsub_v : simpleValVars v ⊆ symEnvVars symEnv :=
    Corellzk2smt.SymExec.Correctness.Lemmas.resolveSimpleExpr_vars_subset symEnv value v hval
  have hlen : 0 + arr.toList.length ≤ c.p := by simpa using hsize
  have hmono := writeArrayElems_mono idx v arr.toList 0 sconf.nextVarId
  have hvars := fun w => writeArrayElems_vars idx v (symEnvVars symEnv) hsub_idx hsub_v w
    arr.toList 0 sconf.nextVarId hsub_arr
  have hmatches := fun (assignment : Assignment c) (iv vv : FF c) (vals : List (FF c)) hi hv hm =>
    writeArrayElems_match gconf (macrosOf specs) assignment idx v iv vv hi hv arr.toList vals 0
      sconf.nextVarId hm hlen
  have hextend := fun (assignment : Assignment c) (iv vv : FF c) (vals : List (FF c)) =>
    writeArrayElems_extend gconf (macrosOf specs) idx v iv vv (symEnvVars symEnv) hsub_idx hsub_v
      arr.toList vals 0 sconf.nextVarId assignment hbelow hsub_arr hlen
  generalize writeArrayElems idx v arr.toList 0 sconf.nextVarId = r at *
  obtain ⟨elems, nextVarId, f⟩ := r
  simp only at hmono hvars hmatches hextend
  -- the variables of the formula, and of the resulting environment
  have hvars_f : ∀ w, w ∈ ffVarsOfFormula (.and (indexInBounds idx arr.size) f) ∪
      bVarsOfFormula (.and (indexInBounds idx arr.size) f) →
      w ∈ symEnvVars symEnv ∨ (sconf.nextVarId ≤ varIndex w ∧ varIndex w < nextVarId) := by
    intro w hw
    simp only [ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff] at hw
    rcases hw with (h | h) | (h | h)
    · exact Or.inl (hsub_idx w (indexInBounds_vars idx w arr.size (Std.TreeSet.mem_union_of_left h)))
    · exact hvars w (Or.inl (Std.TreeSet.mem_union_of_left h))
    · exact Or.inl (hsub_idx w
        (indexInBounds_vars idx w arr.size (Std.TreeSet.mem_union_of_right h)))
    · exact hvars w (Or.inl (Std.TreeSet.mem_union_of_right h))
  have hvars_env : ∀ w, w ∈ symEnvVars (Corellzk2smt.SymExec.Basic.setVar symEnv a
      (SymValue.array elems.toArray)) →
      w ∈ symEnvVars symEnv ∨ (sconf.nextVarId ≤ varIndex w ∧ varIndex w < nextVarId) := by
    intro w hw
    rcases symEnvVars_setVar_subset symEnv a _ w hw with h | h
    · exact Or.inl h
    · simp only [symValVars] at h
      rw [← Array.foldl_toList] at h
      rcases foldl_union_mem_elim simpleValVars _ emptyVarSet w h with h | h
      · exact absurd h Std.TreeSet.not_mem_emptyc
      · exact hvars w (Or.inr h)
  have hfresh : ∀ w, w ∈ symEnvVars symEnv ∨
      (sconf.nextVarId ≤ varIndex w ∧ varIndex w < nextVarId) →
      w ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex w :=
    fun w h => h.imp id And.left
  have hlt : ∀ w, w ∈ symEnvVars symEnv ∨
      (sconf.nextVarId ≤ varIndex w ∧ varIndex w < nextVarId) → varIndex w < nextVarId := by
    rintro w (h | h)
    · exact Nat.lt_of_lt_of_le (hbelow w h) hmono
    · exact h.2
  -- the concrete index, value and array, for any assignment that matches the environment
  have hmain : ∀ (env : Env c) (assignment : Assignment c), EnvMatches assignment symEnv env →
      ∃ (iv vv : FF c) (varr : FFArray c),
        evalSimpleExprToFFValue env index = Except.ok iv ∧ simpleValMatches assignment idx iv ∧
        evalSimpleExprToFFValue env value = Except.ok vv ∧ simpleValMatches assignment v vv ∧
        env.get? a = some (Value.array varr) ∧ arr.size = varr.size ∧
        List.Forall₂ (simpleValMatches assignment) arr.toList varr.toList := by
    intro env assignment hmatch
    obtain ⟨iv, hiv, hivm⟩ := resolveSimpleExpr_correct symEnv index env assignment idx hmatch hidx
    obtain ⟨vv, hvv, hvvm⟩ := resolveSimpleExpr_correct symEnv value env assignment v hmatch hval
    obtain ⟨val, henv, hm⟩ := hmatch.2 a (SymValue.array arr) hg
    cases val with
    | scalar _ => simp only [symValMatches] at hm
    | array varr =>
        simp only [symValMatches] at hm
        exact ⟨iv, vv, varr, hiv, hivm, hvv, hvvm, henv, by simpa using hm.length_eq, hm⟩
  refine ⟨rfl, hmono, fun w hw => hfresh w (hvars_f w hw), fun w hw => hlt w (hvars_f w hw),
    fun w hw => hlt w (hvars_env w hw), fun w hw => hfresh w (hvars_env w hw), ?_, ?_⟩
  · intro env assignment hmatch env' hc
    obtain ⟨iv, vv, varr, hiv, hivm, hvv, hvvm, henv, hsizes, hm⟩ := hmain env assignment hmatch
    obtain ⟨hbound, rfl⟩ :=
      (evalWriteArray_eq md gconf env a index value iv vv varr hiv hvv henv env').mp hc
    obtain ⟨assignment', hlow, hbool, hframe, heval⟩ :=
      hextend assignment iv vv varr.toList hivm hvvm hm
    have hagree : agreesOnFF (symEnvVars symEnv) assignment assignment' :=
      fun n hn => (hlow n (hbelow (Var.ffv n) hn)).symm
    have hivm' := simpleValMatches_agreesOnFF_preserves assignment assignment' idx iv _ hsub_idx
      hagree hivm
    have hvvm' := simpleValMatches_agreesOnFF_preserves assignment assignment' v vv _ hsub_v
      hagree hvvm
    have hm' := forall2_simpleValMatches_agreesOnFF_preserves assignment assignment' arr.toList
      varr.toList _ hsub_arr hagree hm
    refine ⟨assignment', hagree, fun n _ => (hbool n).symm, ?_, fun n _ => hbool n, ?_, ?_⟩
    · intro n hn
      refine hframe n (fun h => hn (Std.TreeSet.mem_union_of_left ?_))
      simp only [ffVarsOfFormula]
      exact Std.TreeSet.mem_union_of_right h
    · refine Corellzk2smt.SymExec.Correctness.Lemmas.evalFormula_and_intro gconf assignment' _ _ _
        ?_ heval
      rw [indexInBounds_eval gconf assignment' _ idx iv hivm' arr.size hsize]
      simp [hsizes, hbound]
    · exact EnvMatches_setVar assignment' symEnv env a _ _
        (EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree hmatch)
        (by simp only [symValMatches]
            exact hmatches assignment' iv vv varr.toList hivm' hvvm' hm' heval)
  · intro env assignment hmatch assignment' hagree heval_f
    have hmatch' : EnvMatches assignment' symEnv env :=
      EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree hmatch
    obtain ⟨iv, vv, varr, hiv, hivm, hvv, hvvm, henv, hsizes, hm⟩ := hmain env assignment' hmatch'
    obtain ⟨h1, h2⟩ := Corellzk2smt.SymExec.Correctness.Lemmas.evalFormula_and_elim gconf
      assignment' _ _ _ heval_f
    rw [indexInBounds_eval gconf assignment' _ idx iv hivm arr.size hsize] at h1
    injection h1 with h1
    have hbound : iv.val < varr.size := hsizes ▸ of_decide_eq_true h1
    refine ⟨_, (evalWriteArray_eq md gconf env a index value iv vv varr hiv hvv henv _).mpr
      ⟨hbound, rfl⟩, ?_⟩
    exact EnvMatches_setVar assignment' symEnv env a _ _ hmatch'
      (by simp only [symValMatches]
          exact hmatches assignment' iv vv varr.toList hivm hvvm hm h2)

/-- `seWriteArray` correctly translates `evalWriteArray` -- pure dispatch on whether the index is
    constant. -/
theorem seWriteArray_correct {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (md : CmdMD) (a : VarID)
    (index value : SimpleExpr c) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalWriteArray md gconf env a index value)
      (fun symEnv => seWriteArray md gconf sconf symEnv specs a index value) := by
  intro symEnv hbelow spec hspec_eq
  rcases seWriteArray_ok md gconf sconf symEnv specs a index value spec hspec_eq with h | h
  · exact seWriteArrayConstantIdx_correct gconf specs sconf md a index value symEnv hbelow
      spec h
  · exact seWriteArrayNonConstantIdx_correct gconf specs sconf md a index value symEnv hbelow
      spec h

/-- `seCopyArray` correctly translates `evalCopyArray`. Genuinely open, same reason as
    `seEvalAssignment_correct`. -/
theorem seCopyArray_correct {c : ZKConfig} (gconf : GlobalConfig c) (specs : List (FuncSpec c))
    (sconf : SymExecConfig c) (md : CmdMD) (out a : VarID) :
    TranslatesCorrectly gconf sconf specs
      (fun env => evalCopyArray md gconf env out a)
      (fun symEnv => seCopyArray md gconf sconf symEnv specs out a) := by
  intro symEnv hbelow spec hspec_eq
  cases hg : symEnv.get? a with
  | none =>
      simp [seCopyArray, Corellzk2smt.SymExec.Basic.getVar, ← Std.TreeMap.get?_eq_getElem?,
        hg] at hspec_eq
  | some v =>
      simp only [seCopyArray, Corellzk2smt.SymExec.Basic.getVar,
        ← Std.TreeMap.get?_eq_getElem?, hg] at hspec_eq
      injection hspec_eq with hspec_eq
      subst hspec_eq
      have hsub : symValVars v ⊆ symEnvVars symEnv := symValVars_subset_symEnvVars symEnv a v hg
      refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v' hv'
        rcases Std.TreeSet.mem_union_iff.mp hv' with hh | hh <;>
          simp only [ffVarsOfFormula, bVarsOfFormula] at hh <;>
          exact absurd hh Std.TreeSet.not_mem_emptyc
      · intro v' hv'
        rcases Std.TreeSet.mem_union_iff.mp hv' with hh | hh <;>
          simp only [ffVarsOfFormula, bVarsOfFormula] at hh <;>
          exact absurd hh Std.TreeSet.not_mem_emptyc
      · intro v' hv'
        rcases symEnvVars_setVar_subset symEnv out v v' hv' with hh | hh
        · exact hbelow v' hh
        · exact hbelow v' (hsub v' hh)
      · intro v' hv'
        rcases symEnvVars_setVar_subset symEnv out v v' hv' with hh | hh
        · exact Or.inl hh
        · exact Or.inl (hsub v' hh)
      · intro env assignment hmatch env' hc
        have hpoint := hmatch.2
        obtain ⟨vv, henv, hvv⟩ := hpoint a v hg
        simp only [evalCopyArray, Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
          ← Std.TreeMap.get?_eq_getElem?] at hc
        injection hc with hc
        refine ⟨assignment, (fun n _ => rfl), (fun n _ => rfl), (fun n _ => rfl),
          (fun n _ => rfl), ?_, ?_⟩
        · simp only [evalFormula]
        · rw [← hc]
          exact EnvMatches_setVar assignment symEnv env out v vv hmatch hvv
      · intro env assignment hmatch assignment' hagree _heval_f
        have hmatch' := EnvMatches_agreesOnFF_preserves assignment assignment' symEnv env hagree
          hmatch
        have hpoint := hmatch'.2
        obtain ⟨vv, henv, hvv⟩ := hpoint a v hg
        refine ⟨Corellzk2smt.Language.Core.Semantics.Basic.setVar env out vv, ?_, ?_⟩
        · simp only [evalCopyArray, Corellzk2smt.Language.Core.Semantics.Basic.getVar, henv,
            ← Std.TreeMap.get?_eq_getElem?]
        · exact EnvMatches_setVar assignment' symEnv env out v vv hmatch' hvv

end Corellzk2smt.SymExec.Correctness.ArrayCmdsCorrectness
