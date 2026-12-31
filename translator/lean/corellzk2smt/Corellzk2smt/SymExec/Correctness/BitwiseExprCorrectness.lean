import Corellzk2smt.SymExec.Correctness.Lemmas
import Corellzk2smt.SymExec.Correctness.FuncCallCorrectness
import Corellzk2smt.SymExec.BitwiseExpr

/-!
Correctness of the bitwise `seExprXXX` operations (`SymExec/BitwiseExpr.lean`) against their
concrete `Expr`-level counterparts. The parts of the proof are:

- `StepOk`/`StepVars` -- correctness of a formula that introduces new variables, and which variables
  it can use. Both can be composed, so each part of the formula is proved separately.
- `binexpn_ok` -- the bits of an operand are the bits of its value.
- `CalcOk` -- one bit of the result, and `seExprBinBitwise_aux_step` for all of them.
- `bitwiseResult_correct` -- the last step, for any operation whose bits are computed correctly.
- `seExprBinBitwise_correct`/`seExprMonoBitwise_correct` -- any operation that works bit by bit,
  they are used for `and`, `or`, `xor` and `not`.
- `seExprBitwiseConstShift_correct` -- shifts by a constant, where the bits only change position.

The shifts by an amount that is not a constant are not implemented yet, and the corresponding
theorems are left as `sorry`: they always fail, so the statements hold trivially, but proving them
in this way would hide what is missing.
-/

namespace Corellzk2smt.SymExec.Correctness.BitwiseExprCorrectness

open Corellzk2smt.Config
open Corellzk2smt.Language.Core.Syntax.AST
open Corellzk2smt.Language.Core.Semantics.Basic
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.SymExec.BigStep
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.FFConstraints.Lemmas
open Corellzk2smt.FFConstraints.Satisfiability
open Corellzk2smt.SymExec.BinaryExpansion
open Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness
open Corellzk2smt.SymExec.Correctness.FuncCallCorrectness
open Corellzk2smt.SymExec.Correctness.Lemmas

-- ---------------------------------------------------------------------------
-- The formulas of the bitwise operations are built in steps (the bits of the first operand, those
-- of the second one, those of the result, and the value of the result). Each step introduces new
-- variables starting from some index `n0`. `StepOk` is the correctness of a step, and it can be
-- composed, so each step is proved separately.
-- ---------------------------------------------------------------------------

/-- `R` does not depend on the variables from `n` on. -/
def StableBelow {c : ZKConfig} (n : Nat) (R : Assignment c → Prop) : Prop :=
  ∀ a a' : Assignment c, (∀ m, m < n → a'.ff m = a.ff m) → a'.bool = a.bool → R a → R a'

/-- A formula `f` whose new variables start from `n0`: any assignment that satisfies `Pre` can be
    changed, only from `n0` on, to satisfy `f` and `Post`; and `f` guarantees `Post`. -/
structure StepOk {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c)) (n0 : Nat)
    (f : FFFormula c) (Pre Post : Assignment c → Prop) : Prop where
  sound : ∀ a, Pre a → ∃ a' : Assignment c, (∀ m, m < n0 → a'.ff m = a.ff m) ∧ a'.bool = a.bool ∧
    evalFormula gconf a' f ms = Except.ok true ∧ Post a'
  complete : ∀ a, Pre a → evalFormula gconf a f ms = Except.ok true → Post a

theorem StepOk.refl {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c)) (n0 : Nat)
    (Pre Post : Assignment c → Prop) (h : ∀ a, Pre a → Post a) :
    StepOk gconf ms n0 FFFormula.true Pre Post where
  sound a hp := ⟨a, fun _ _ => rfl, rfl, by simp only [evalFormula], h a hp⟩
  complete a hp _ := h a hp

theorem StepOk.imp {c : ZKConfig} {gconf : GlobalConfig c} {ms : List (FFMacro c)} {n0 : Nat}
    {f : FFFormula c} {Pre Post Pre' Post' : Assignment c → Prop}
    (h : StepOk gconf ms n0 f Pre Post) (h1 : ∀ a, Pre' a → Pre a) (h2 : ∀ a, Post a → Post' a) :
    StepOk gconf ms n0 f Pre' Post' where
  sound a hp := by
    obtain ⟨a', h3, h4, h5, h6⟩ := h.sound a (h1 a hp)
    exact ⟨a', h3, h4, h5, h2 a' h6⟩
  complete a hp he := h2 a (h.complete a (h1 a hp) he)

/-- What does not depend on the new variables is preserved. -/
theorem StepOk.frame {c : ZKConfig} {gconf : GlobalConfig c} {ms : List (FFMacro c)} {n0 : Nat}
    {f : FFFormula c} {Pre Post : Assignment c → Prop} (R : Assignment c → Prop)
    (h : StepOk gconf ms n0 f Pre Post) (hR : StableBelow n0 R) :
    StepOk gconf ms n0 f (fun a => Pre a ∧ R a) (fun a => Post a ∧ R a) where
  sound a hp := by
    obtain ⟨a', h3, h4, h5, h6⟩ := h.sound a hp.1
    exact ⟨a', h3, h4, h5, h6, hR a a' h3 h4 hp.2⟩
  complete a hp he := ⟨h.complete a hp.1 he, hp.2⟩

theorem StepOk.trans {c : ZKConfig} {gconf : GlobalConfig c} {ms : List (FFMacro c)}
    {n0 n1 : Nat} {f g : FFFormula c} {Pre Mid Post : Assignment c → Prop}
    (h1 : StepOk gconf ms n0 f Pre Mid) (h2 : StepOk gconf ms n1 g Mid Post) (hle : n0 ≤ n1)
    (hf : varSetBelow (formulaVars f) n1) : StepOk gconf ms n0 (mkAnd f g) Pre Post where
  sound a hp := by
    obtain ⟨a1, h3, h4, h5, h6⟩ := h1.sound a hp
    obtain ⟨a2, h7, h8, h9, h10⟩ := h2.sound a1 h6
    refine ⟨a2, fun m hm => by rw [h7 m (by omega), h3 m hm], h8.trans h4, ?_, h10⟩
    rw [evalFormula_mkAnd]
    refine ⟨?_, h9⟩
    rw [← h5]
    symm
    apply evalFormula_congr
    · intro m hm
      exact (h7 m (hf (Var.ffv m) (Std.TreeSet.mem_union_of_left hm))).symm
    · intro m _; rw [h8]
  complete a hp he := by
    rw [evalFormula_mkAnd] at he
    exact h2.complete a (h1.complete a hp he.1) he.2

/-- The variables of a step: those of the formula are variables that existed before (`I`) or new
    ones, between `n0` and `n1`, and those of the bits it returns existed before or are in the
    formula. The formula does not call any macro. -/
structure StepVars {c : ZKConfig} (I : Var → Prop) (n0 n1 : Nat) (f : FFFormula c) (bits : Bits) :
    Prop where
  mono : n0 ≤ n1
  fresh : ∀ v ∈ formulaVars f, I v ∨ n0 ≤ varIndex v
  below : (∀ v, I v → varIndex v < n0) → varSetBelow (formulaVars f) n1
  bits : ∀ m, Bit.var m ∈ bits → I (Var.ffv m) ∨ Var.ffv m ∈ formulaVars f
  names : ∀ badName, FormulaNamesBelow f badName

theorem not_mem_formulaVars_true {c : ZKConfig} (v : Var) :
    v ∉ formulaVars (FFFormula.true : FFFormula c) := by
  simp only [formulaVars, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
    not_mem_emptyVarSet, or_self, not_false_eq_true]

theorem StepVars.refl {c : ZKConfig} (I : Var → Prop) (n0 : Nat) (bits : Bits)
    (h : ∀ m, Bit.var m ∈ bits → I (Var.ffv m)) :
    StepVars I n0 n0 (FFFormula.true : FFFormula c) bits where
  mono := le_refl _
  fresh v hv := absurd hv (not_mem_formulaVars_true v)
  below _ v hv := absurd hv (not_mem_formulaVars_true v)
  bits m hm := Or.inl (h m hm)
  names _ := trivial

theorem StepVars.imp {c : ZKConfig} {I J : Var → Prop} {n0 n1 : Nat} {f : FFFormula c}
    {bits : Bits} (h : StepVars I n0 n1 f bits) (hIJ : ∀ v, I v → J v) :
    StepVars J n0 n1 f bits where
  mono := h.mono
  fresh v hv := (h.fresh v hv).imp_left (hIJ v)
  below hJ := h.below (fun v hv => hJ v (hIJ v hv))
  bits m hm := (h.bits m hm).imp_left (hIJ _)
  names := h.names

/-- The second step can use the variables of the first one (`J`). The composition returns bits of
    any of them. -/
theorem StepVars.trans {c : ZKConfig} {I J : Var → Prop} {n0 n1 n2 : Nat} {f g : FFFormula c}
    {bits1 bits2 bits : Bits} (h1 : StepVars I n0 n1 f bits1) (h2 : StepVars J n1 n2 g bits2)
    (hJ : ∀ v, J v → I v ∨ v ∈ formulaVars f)
    (hbits : ∀ m, Bit.var m ∈ bits → Bit.var m ∈ bits1 ∨ Bit.var m ∈ bits2) :
    StepVars I n0 n2 (mkAnd f g) bits where
  mono := le_trans h1.mono h2.mono
  fresh v hv := by
    rcases (mem_formulaVars_mkAnd f g v).mp hv with h | h
    · exact h1.fresh v h
    · rcases h2.fresh v h with h | h
      · rcases hJ v h with h | h
        · exact Or.inl h
        · exact h1.fresh v h
      · exact Or.inr (le_trans h1.mono h)
  below hI v hv := by
    have hJ' : ∀ v, J v → varIndex v < n1 := by
      intro v hv
      rcases hJ v hv with h | h
      · exact lt_of_lt_of_le (hI v h) h1.mono
      · exact h1.below hI v h
    rcases (mem_formulaVars_mkAnd f g v).mp hv with h | h
    · exact lt_of_lt_of_le (h1.below hI v h) h2.mono
    · exact h2.below hJ' v h
  bits m hm := by
    simp only [mem_formulaVars_mkAnd]
    rcases hbits m hm with h | h
    · rcases h1.bits m h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h2.bits m h with h | h
      · rcases hJ _ h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  names badName := FormulaNamesBelow_mkAnd _ _ _ (h1.names badName) (h2.names badName)

theorem stableBelow_bitMatches {c : ZKConfig} (n : Nat) (bit : Bit) (b : Bool)
    (h : ∀ m, bit = Bit.var m → m < n) :
    StableBelow n (fun a : Assignment c => bitMatches a bit b) := by
  intro a a' hagree _ hm
  cases bit with
  | const _ => exact hm
  | var m => simp only [bitMatches] at hm ⊢; rw [hagree m (h m rfl), hm]

theorem stableBelow_forall₂_bitMatches {c : ZKConfig} (n : Nat) (bits : Bits) (bs : List Bool)
    (h : ∀ m, Bit.var m ∈ bits → m < n) :
    StableBelow n (fun a : Assignment c => List.Forall₂ (bitMatches a) bits bs) := by
  intro a a' hagree hbool hm
  induction hm with
  | nil => exact List.Forall₂.nil
  | @cons bit b bits bs hd _tl ih =>
      exact List.Forall₂.cons
        (stableBelow_bitMatches n bit b (fun m hm => h m (hm ▸ List.mem_cons_self ..)) a a' hagree
          hbool hd)
        (ih (fun m hm => h m (List.mem_cons_of_mem _ hm)))

theorem StableBelow.and {c : ZKConfig} {n : Nat} {R1 R2 : Assignment c → Prop}
    (h1 : StableBelow n R1) (h2 : StableBelow n R2) : StableBelow n (fun a => R1 a ∧ R2 a) :=
  fun a a' ha hb h => ⟨h1 a a' ha hb h.1, h2 a a' ha hb h.2⟩

-- ---------------------------------------------------------------------------
-- Binary expansion
-- ---------------------------------------------------------------------------

/-- Changing the symbolic value of a variable to another one that matches the same value. -/
theorem EnvMatches_updateVar {c : ZKConfig} (a : Assignment c) (symEnv : SymEnv c) (env : Env c)
    (id : VarID) (sv : SymValue c) (v : Value c) (h : EnvMatches a symEnv env)
    (hget : env.get? id = some v) (hm : symValMatches a sv v) :
    EnvMatches a (Corellzk2smt.SymExec.Basic.setVar symEnv id sv) env := by
  constructor
  · intro id'
    rw [Corellzk2smt.SymExec.Basic.setVar, contains_insert_iff]
    constructor
    · rintro (h1 | h1)
      · rw [h1]; exact (contains_iff_get?_isSome env id).mpr ⟨v, hget⟩
      · exact (h.1 id').mp h1
    · intro h1; exact Or.inr ((h.1 id').mpr h1)
  · intro id' sv' hsv'
    simp only [Corellzk2smt.SymExec.Basic.setVar, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hsv'
    split at hsv'
    · rename_i heq
      injection hsv' with hsv'
      rw [← heq, ← hsv']; exact ⟨v, hget, hm⟩
    · rw [← Std.TreeMap.get?_eq_getElem?] at hsv'
      exact h.2 id' sv' hsv'

theorem EnvMatches_stableBelow {c : ZKConfig} (n : Nat) (symEnv : SymEnv c) (env : Env c)
    (h : varSetBelow (symEnvVars symEnv) n) :
    StableBelow n (fun a : Assignment c => EnvMatches a symEnv env) :=
  fun a a' hagree _ hm =>
    EnvMatches_agreesOnFF_preserves a a' symEnv env (fun m hm => (hagree m (h _ hm)).symm) hm

theorem evalFormula_deterministic_constraints {c : ZKConfig} (gconf : GlobalConfig c)
    (a : Assignment c) (ms : List (FFMacro c)) (x msb : FFVar) :
    evalFormula gconf a (deterministic_constraints x msb) ms = Except.ok true ↔
      (a.ff msb = 1 → 2 ^ (c.k - 1) ≤ (a.ff x).val) := by
  rw [← evalFormula_msb_range gconf a ms x]
  simp only [deterministic_constraints, evalFormula, evalTerm]
  by_cases h : a.ff msb = 1 <;> simp [h]

/-- The expansion of a constant. -/
theorem bitsMatch_const {c : ZKConfig} (a : Assignment c) (v : FF c) :
    bitsMatch a ((List.range (v.val.log2 + 1)).map (fun i => Bit.const (v.val.testBit i))) v := by
  refine ⟨?_, (List.range (v.val.log2 + 1)).map v.val.testBit, ?_, ?_⟩
  · simp only [List.length_map, List.length_range]
    by_cases h0 : v.val = 0
    · rw [h0]; have : c.k ≠ 0 := NeZero.ne c.k; simp; omega
    · exact (Nat.log2_lt h0).mpr (val_lt_two_pow v)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _; rfl
  · exact bitsToNat_testBits _ _ Nat.lt_log2_self

/-- The new bits of `binexpn_var` -/
abbrev newBits (n0 k : Nat) : Bits := (List.range k).map (fun i => Bit.var (n0 + i))

theorem mem_newBits (n0 k m : Nat) : Bit.var m ∈ newBits n0 k ↔ n0 ≤ m ∧ m < n0 + k := by
  simp only [newBits, List.mem_map, List.mem_range, Bit.var.injEq]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [← h2]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h1 _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨m - n0, nat_sub_lt_of_range h1 h2, Nat.add_sub_cancel' h1⟩

theorem newBits_step {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c)) (n0 : Nat)
    (x : FFVar) (v : FF c) (hx : x < n0) :
    StepOk gconf ms n0
      (mkAnd (to_sum (newBits n0 c.k) (FFTerm.var x))
        (mkAnd (bit_constraints gconf (newBits n0 c.k))
          (deterministic_constraints x (n0 + (c.k - 1)))))
      (fun a => a.ff x = v) (fun a => bitsMatch a (newBits n0 c.k) v) where
  sound a hp := by
    have hk : 0 < c.k := Nat.pos_of_ne_zero (NeZero.ne c.k)
    let a' : Assignment c := { a with
      ff := fun n => if n < n0 then a.ff n else if v.val.testBit (n - n0) then 1 else 0 }
    have hold : ∀ m, m < n0 → a'.ff m = a.ff m := fun m hm => by simp only [a', if_pos hm]
    have hnew : ∀ i, a'.ff (n0 + i) = if v.val.testBit i then 1 else 0 := fun i => by
      simp [a']
    have hbits : List.Forall₂ (bitMatches a') (newBits n0 c.k)
        ((List.range c.k).map v.val.testBit) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro i _; exact hnew i
    have hval := bitsToNat_testBits v.val c.k (val_lt_two_pow v)
    refine ⟨a', hold, rfl, ?_, by simp [newBits], _, hbits, hval⟩
    rw [evalFormula_mkAnd, evalFormula_mkAnd, evalFormula_to_sum gconf a' ms _ _ x hbits,
      evalFormula_bit_constraints, evalFormula_deterministic_constraints, hold x hx, hp, hval]
    refine ⟨(ZMod.natCast_zmod_val v).symm, ⟨_, hbits⟩, fun h1 => ?_⟩
    rw [hnew] at h1
    apply Nat.ge_two_pow_of_testBit
    by_contra hcon
    rw [if_neg hcon] at h1
    exact zero_ne_one h1
  complete a hp he := by
    rw [evalFormula_mkAnd, evalFormula_mkAnd, evalFormula_bit_constraints,
      evalFormula_deterministic_constraints, hp] at he
    obtain ⟨hsum, ⟨bs, hbits⟩, hdet⟩ := he
    rw [evalFormula_to_sum gconf a ms _ bs x hbits, hp] at hsum
    have hlen : bs.length = c.k := by rw [← hbits.length_eq]; simp [newBits]
    refine ⟨by simp [newBits], bs, hbits, bitsToNat_eq_val bs v hlen hsum (fun hmsb => hdet ?_)⟩
    have hk : 0 < c.k := Nat.pos_of_ne_zero (NeZero.ne c.k)
    have h1 := hbits.get (i := c.k - 1) (by simp [newBits]; omega) (by omega)
    have h2 : bs[c.k - 1]'(by omega) = true := by
      have hlt : c.k - 1 < bs.length := by omega
      simpa [List.getD_eq_getElem?_getD, hlt] using hmsb
    simpa [newBits, bitMatches, h2] using h1

/-- Everything about the binary expansion of an operand. -/
structure BinexpnOk {c : ZKConfig} (gconf : GlobalConfig c) (n0 : Nat) (symEnv : SymEnv c)
    (s : SimpleExpr c) (spec : BinExpanSpec c) : Prop where
  vars : StepVars (· ∈ symEnvVars symEnv) n0 spec.nextVarId spec.f spec.bits
  envVars : ∀ v ∈ symEnvVars spec.outSymEnv, v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec.f
  domain : ∀ id, spec.outSymEnv.contains id = symEnv.contains id
  step : ∀ (ms : List (FFMacro c)) (env : Env c) (v : FF c),
    varSetBelow (symEnvVars symEnv) n0 → evalSimpleExprToFFValue env s = Except.ok v →
    StepOk gconf ms n0 spec.f (fun a => EnvMatches a symEnv env)
      (fun a => EnvMatches a spec.outSymEnv env ∧ bitsMatch a spec.bits v)
  defined : ∀ (env : Env c) (a : Assignment c), EnvMatches a symEnv env →
    ∃ v, evalSimpleExprToFFValue env s = Except.ok v

theorem binexpn_const_ok {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (symEnv : SymEnv c) (s : SimpleExpr c) (v : FF c)
    (h : ∀ (env : Env c) (a : Assignment c), EnvMatches a symEnv env →
      evalSimpleExprToFFValue env s = Except.ok v) :
    BinexpnOk gconf sconf.nextVarId symEnv s (binexpn_const sconf symEnv v) where
  vars := StepVars.refl _ _ _ (by
    intro m hm
    simp only [binexpn_const, List.mem_map, reduceCtorEq, and_false, exists_false] at hm)
  envVars v hv := Or.inl hv
  domain _ := rfl
  step ms env v' _ hv' := StepOk.refl _ _ _ _ _ (fun a ha => by
    have := h env a ha
    rw [hv'] at this
    injection this with this
    subst this
    exact ⟨ha, bitsMatch_const a v'⟩)
  defined env a ha := ⟨v, h env a ha⟩

theorem binexpn_ok {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (symEnv : SymEnv c) (s : SimpleExpr c) (spec : BinExpanSpec c)
    (heq : binexpn gconf sconf symEnv s = Except.ok spec) :
    BinexpnOk gconf sconf.nextVarId symEnv s spec := by
  cases s with
  | val v i =>
      simp only [binexpn, Except.ok.injEq] at heq
      subst heq
      exact binexpn_const_ok gconf sconf symEnv _ v (fun env a _ => rfl)
  | var id =>
      simp only [binexpn] at heq
      cases hget : Corellzk2smt.SymExec.Basic.getVar symEnv id with
      | error e => rw [hget] at heq; simp at heq
      | ok sv =>
      have hget' := (getVar_eq_ok_iff symEnv id sv).mp hget
      rw [hget] at heq
      cases sv with
      | array _ => simp at heq
      | simple sv =>
      -- the value of the variable in a matching environment
      have hval : ∀ (env : Env c) (a : Assignment c), EnvMatches a symEnv env →
          ∃ v, env.get? id = some (Value.scalar v) ∧ simpleValMatches a sv v ∧
            evalSimpleExprToFFValue env (SimpleExpr.var id) = Except.ok v := by
        intro env a ha
        obtain ⟨v, hv, hm⟩ := ha.2 id _ hget'
        cases v with
        | array _ => simp only [symValMatches] at hm
        | scalar v =>
            exact ⟨v, hv, hm, by
              simp only [evalSimpleExprToFFValue, (getVarEnv_eq_ok_iff env id _).mpr hv]⟩
      cases sv with
      | const v =>
          simp only [Except.ok.injEq] at heq
          subst heq
          apply binexpn_const_ok
          intro env a ha
          obtain ⟨v', _, hm, he⟩ := hval env a ha
          simp only [simpleValMatches] at hm
          rw [he, hm]
      | ffvar vbr =>
          simp only [Except.ok.injEq] at heq
          have hsub := symValVars_subset_symEnvVars symEnv id _ hget'
          simp only [symValVars] at hsub
          have hdef : ∀ (env : Env c) (a : Assignment c), EnvMatches a symEnv env →
              ∃ v, evalSimpleExprToFFValue env (SimpleExpr.var id) = Except.ok v :=
            fun env a ha => by obtain ⟨v, _, _, he⟩ := hval env a ha; exact ⟨v, he⟩
          obtain ⟨x, bits⟩ := vbr
          have hx : Var.ffv x ∈ symEnvVars symEnv :=
            hsub _ (by simp [simpleValVars, simpleValOwnVars])
          cases bits with
          | some bits =>
              simp only [binexpn_var] at heq
              subst heq
              refine ⟨StepVars.refl _ _ _ ?_, fun v hv => Or.inl hv, fun _ => rfl, ?_, hdef⟩
              · intro m hm
                apply hsub
                simp only [simpleValVars, Option.map_some, Option.getD_some]
                apply Std.TreeSet.mem_union_of_right
                exact foldl_union_mem_subset ffVarsOfBit bits (Bit.var m) hm emptyVarSet (Var.ffv m)
                  (by simp [ffVarsOfBit])
              · intro ms env v _ hv
                apply StepOk.refl
                intro a ha
                obtain ⟨v', _, hm, he⟩ := hval env a ha
                rw [hv] at he
                injection he with he
                subst he
                simp only [simpleValMatches, optBitsMatch] at hm
                exact ⟨ha, hm.2⟩
          | none =>
              simp only [binexpn_var] at heq
              subst heq
              have hk : 0 < c.k := Nat.pos_of_ne_zero (NeZero.ne c.k)
              -- the variables of the formula are `x` and the new bits
              have hfv : ∀ v, v ∈ formulaVars (mkAnd
                  (to_sum (newBits sconf.nextVarId c.k) (FFTerm.var x))
                  (mkAnd (bit_constraints gconf (newBits sconf.nextVarId c.k))
                    (deterministic_constraints x (sconf.nextVarId + (c.k - 1))))) ↔
                  v = Var.ffv x ∨ ∃ m, v = Var.ffv m ∧ sconf.nextVarId ≤ m ∧
                    m < sconf.nextVarId + c.k := by
                intro v
                have hdet : v ∈ formulaVars (deterministic_constraints (c := c) x
                    (sconf.nextVarId + (c.k - 1))) ↔
                    v = Var.ffv (sconf.nextVarId + (c.k - 1)) ∨ v = Var.ffv x := by
                  simp only [formulaVars, deterministic_constraints, ffVarsOfFormula,
                    bVarsOfFormula, ffVarsOfTerm, bVarsOfTerm, Std.TreeSet.mem_union_iff,
                    mem_singletonVarSet, not_mem_emptyVarSet, or_false]
                simp only [mem_formulaVars_mkAnd, mem_formulaVars_to_sum,
                  mem_formulaVars_bit_constraints, hdet, mem_newBits]
                constructor
                · rintro ((h | h) | h | h | h)
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact Or.inr h
                  · exact Or.inr ⟨_, h, Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
                  · exact Or.inl h
                · rintro (h | h)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr h)
              refine ⟨⟨Nat.le_add_right _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hdef⟩
              · intro v hv
                rcases (hfv v).mp hv with h | ⟨m, h, h1, _⟩
                · exact Or.inl (h ▸ hx)
                · exact Or.inr (by rw [h]; exact h1)
              · intro hI v hv
                rcases (hfv v).mp hv with h | ⟨m, h, _, h2⟩
                · rw [h]; exact Nat.lt_add_right _ (hI _ hx)
                · rw [h]; exact h2
              · intro m hm
                exact Or.inr ((hfv _).mpr (Or.inr ⟨m, rfl, (mem_newBits _ _ _).mp hm⟩))
              · intro badName
                exact FormulaNamesBelow_mkAnd _ _ _ (FormulaNamesBelow_to_sum _ _ _)
                  (FormulaNamesBelow_mkAnd _ _ _ (FormulaNamesBelow_bit_constraints _ _ _)
                    (by simp [deterministic_constraints, FormulaNamesBelow, TermNamesBelow]))
              · intro v hv
                rcases symEnvVars_setVar_subset symEnv id _ v hv with h | h
                · exact Or.inl h
                · simp only [symValVars, simpleValVars, Option.map_some, Option.getD_some,
                    simpleValOwnVars, Std.TreeSet.mem_union_iff, mem_singletonVarSet] at h
                  rcases h with h | h
                  · exact Or.inl (h ▸ hx)
                  · rcases foldl_union_mem_elim ffVarsOfBit _ emptyVarSet v h with h | ⟨b, hb, hvb⟩
                    · exact absurd h (not_mem_emptyVarSet v)
                    · cases b with
                      | const _ => exact absurd hvb (not_mem_emptyVarSet v)
                      | var m =>
                          simp only [ffVarsOfBit, mem_singletonVarSet] at hvb
                          exact Or.inr ((hfv v).mpr (Or.inr ⟨m, hvb, (mem_newBits _ _ _).mp hb⟩))
              · intro id'
                have h := contains_insert_iff symEnv id id' (SymValue.simple (SimpleSymVal.ffvar
                  { var := x, bits := some (newBits sconf.nextVarId c.k) }))
                have h0 : symEnv.contains id = true :=
                  (contains_iff_get?_isSome symEnv id).mpr ⟨_, hget'⟩
                rw [Bool.eq_iff_iff]
                simp only [Corellzk2smt.SymExec.Basic.setVar]
                rw [h]
                constructor
                · rintro (h | h)
                  · exact h ▸ h0
                  · exact h
                · exact Or.inr
              · intro ms env v hbelow hv
                have hxlt : x < sconf.nextVarId := hbelow _ hx
                have hvget : ∀ a : Assignment c, EnvMatches a symEnv env →
                    env.get? id = some (Value.scalar v) ∧ a.ff x = v := by
                  intro a ha
                  obtain ⟨v', hg, hm, he⟩ := hval env a ha
                  rw [hv] at he
                  injection he with he
                  subst he
                  exact ⟨hg, (simpleValMatches_noBits a x v).mp hm⟩
                have hstep := (newBits_step gconf ms sconf.nextVarId x v hxlt).frame
                  (fun a => EnvMatches a symEnv env ∧ a.ff x = v)
                  ((EnvMatches_stableBelow _ symEnv env hbelow).and
                    (fun a a' hagree _ h => by rw [hagree x hxlt, h]))
                refine hstep.imp (fun a ha => ⟨(hvget a ha).2, ha, (hvget a ha).2⟩) ?_
                rintro a ⟨hbits, ha, hax⟩
                exact ⟨EnvMatches_updateVar a symEnv env id _ (Value.scalar v) ha (hvget a ha).1
                  (by simp only [symValMatches, simpleValMatches, optBitsMatch]
                      exact ⟨hax, hbits⟩), hbits⟩

-- ---------------------------------------------------------------------------
-- The bits of the result
-- ---------------------------------------------------------------------------

/-- The variables of a list of bits -/
def isVarOf (bits : Bits) (v : Var) : Prop := ∃ m, v = Var.ffv m ∧ Bit.var m ∈ bits

theorem new_bit_vars {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (I : Var → Prop) (t : FFTerm c) (hff : ∀ v ∈ ffVarsOfTerm t, I v)
    (hb : ∀ v, v ∉ bVarsOfTerm t) (hnames : ∀ badName, TermNamesBelow t badName) :
    StepVars I sconf.nextVarId (sconf.nextVarId + 1) (new_bit gconf sconf t).2.2
      [Bit.var sconf.nextVarId] := by
  have hfv : ∀ v ∈ formulaVars (new_bit gconf sconf t).2.2, v = Var.ffv sconf.nextVarId ∨ I v := by
    intro v hv
    have hbv := mem_formulaVars_bool_ffvar gconf sconf.nextVarId v
    simp only [formulaVars, Std.TreeSet.mem_union_iff] at hbv
    simp only [new_bit, formulaVars, ffVarsOfFormula, bVarsOfFormula, ffVarsOfTerm, bVarsOfTerm,
      Std.TreeSet.mem_union_iff, mem_singletonVarSet, not_mem_emptyVarSet, false_or] at hv
    rcases hv with ((h | h) | h) | h | h
    · exact Or.inl h
    · exact Or.inr (hff v h)
    · exact Or.inl (hbv.mp (Or.inl h))
    · exact absurd h (hb v)
    · exact Or.inl (hbv.mp (Or.inr h))
  refine ⟨Nat.le_succ _, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hfv v hv with h | h
    · exact Or.inr (by rw [h]; exact le_refl _)
    · exact Or.inl h
  · intro hI v hv
    rcases hfv v hv with h | h
    · rw [h]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hI v h)
  · intro m hm
    simp only [List.mem_singleton, Bit.var.injEq] at hm
    subst hm
    right
    have := (mem_formulaVars_bool_ffvar gconf sconf.nextVarId (Var.ffv sconf.nextVarId)).mpr rfl
    simp only [formulaVars, Std.TreeSet.mem_union_iff] at this
    simp only [new_bit, formulaVars, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff]
    tauto
  · intro badName
    exact ⟨⟨trivial, hnames badName⟩, FormulaNamesBelow_bool_ffvar _ _ _⟩

theorem new_bit_step {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (ms : List (FFMacro c)) (t : FFTerm c) (b : Bool) (Pre : Assignment c → Prop)
    (hstable : StableBelow sconf.nextVarId Pre)
    (ht : ∀ a, Pre a → evalTerm gconf a t ms = Except.ok (if b then 1 else 0)) :
    StepOk gconf ms sconf.nextVarId (new_bit gconf sconf t).2.2 Pre
      (fun a => bitMatches a (Bit.var sconf.nextVarId) b) := by
  have hev : ∀ a, Pre a → (evalFormula gconf a (new_bit gconf sconf t).2.2 ms = Except.ok true ↔
      a.ff sconf.nextVarId = if b then 1 else 0) := by
    intro a ha
    have h1 := evalFormula_bool_ffvar gconf a ms sconf.nextVarId
    have h2 := ht a ha
    constructor
    · intro h
      obtain ⟨h3, _⟩ := evalFormula_and_elim _ _ _ _ _ h
      simpa [evalFormula, evalTerm, h2] using h3
    · intro h
      apply evalFormula_and_intro
      · simp [evalFormula, evalTerm, h2, h]
      · rw [h1, h]; cases b <;> simp
  refine ⟨fun a ha => ?_, fun a ha he => (hev a ha).mp he⟩
  let a' : Assignment c := { a with
    ff := fun n => if n = sconf.nextVarId then (if b then 1 else 0) else a.ff n }
  have hold : ∀ m, m < sconf.nextVarId → a'.ff m = a.ff m :=
    fun m hm => by simp only [a', if_neg (Nat.ne_of_lt hm)]
  have hnew : a'.ff sconf.nextVarId = if b then 1 else 0 := by simp only [a', if_true]
  exact ⟨a', hold, rfl, (hev a' (hstable a a' hold rfl ha)).mpr hnew, hnew⟩

/-- `f_calc` computes `op` on bits. -/
structure CalcOk {c : ZKConfig} (gconf : GlobalConfig c) (f_calc : f_bin_calc_t c)
    (op : Bool → Bool → Bool) : Prop where
  vars : ∀ (sconf : SymExecConfig c) (b1 b2 : Bit),
    StepVars (isVarOf [b1, b2]) sconf.nextVarId (f_calc gconf sconf b1 b2).2.1
      (f_calc gconf sconf b1 b2).2.2 [(f_calc gconf sconf b1 b2).1]
  step : ∀ (ms : List (FFMacro c)) (sconf : SymExecConfig c) (b1 b2 : Bit) (x y : Bool),
    (∀ m, Bit.var m ∈ [b1, b2] → m < sconf.nextVarId) →
    StepOk gconf ms sconf.nextVarId (f_calc gconf sconf b1 b2).2.2
      (fun a => bitMatches a b1 x ∧ bitMatches a b2 y)
      (fun a => bitMatches a (f_calc gconf sconf b1 b2).1 (op x y))

theorem stable_two_bits {c : ZKConfig} (n : Nat) (b1 b2 : Bit) (x y : Bool)
    (h : ∀ m, Bit.var m ∈ [b1, b2] → m < n) :
    StableBelow n (fun a : Assignment c => bitMatches a b1 x ∧ bitMatches a b2 y) :=
  (stableBelow_bitMatches n b1 x (fun m hm => h m (by simp [hm]))).and
    (stableBelow_bitMatches n b2 y (fun m hm => h m (by simp [hm])))

theorem calc_and_ok {c : ZKConfig} (gconf : GlobalConfig c) :
    CalcOk gconf calc_and (fun x y => x && y) where
  vars sconf b1 b2 := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_and]
    all_goals first
      | exact StepVars.refl _ _ _ (by intro m hm; exact ⟨m, rfl, by simpa using hm⟩)
      | (apply new_bit_vars
         · intro v hv
           simp only [Bit.toTerm, ffVarsOfTerm, Std.TreeSet.mem_union_iff,
             mem_singletonVarSet] at hv
           rcases hv with h | h <;> exact ⟨_, h, by simp⟩
         · intro v
           simp [Bit.toTerm, bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet]
         · intro badName; simp [Bit.toTerm, TermNamesBelow])
  step ms sconf b1 b2 x y hlt := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_and]
    all_goals first
      | (apply StepOk.refl
         rintro a ⟨h1, h2⟩
         cases x <;> cases y <;> simp_all [bitMatches])
      | (apply new_bit_step _ _ _ _ _ _ (stable_two_bits _ _ _ _ _ hlt)
         rintro a ⟨h1, h2⟩
         simp only [evalTerm, evalTerm_bitToTerm gconf a ms _ _ h1,
           evalTerm_bitToTerm gconf a ms _ _ h2]
         cases x <;> cases y <;> simp)

theorem calc_or_ok {c : ZKConfig} (gconf : GlobalConfig c) :
    CalcOk gconf calc_or (fun x y => x || y) where
  vars sconf b1 b2 := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_or]
    all_goals first
      | exact StepVars.refl _ _ _ (by intro m hm; exact ⟨m, rfl, by simpa using hm⟩)
      | (apply new_bit_vars
         · intro v hv
           simp only [Bit.toTerm, ffVarsOfTerm, Std.TreeSet.mem_union_iff,
             mem_singletonVarSet] at hv
           rcases hv with (h | h) | h | h <;> exact ⟨_, h, by simp⟩
         · intro v
           simp [Bit.toTerm, bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet]
         · intro badName; simp [Bit.toTerm, TermNamesBelow])
  step ms sconf b1 b2 x y hlt := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_or]
    all_goals first
      | (apply StepOk.refl
         rintro a ⟨h1, h2⟩
         cases x <;> cases y <;> simp_all [bitMatches])
      | (apply new_bit_step _ _ _ _ _ _ (stable_two_bits _ _ _ _ _ hlt)
         rintro a ⟨h1, h2⟩
         simp only [evalTerm, evalTerm_bitToTerm gconf a ms _ _ h1,
           evalTerm_bitToTerm gconf a ms _ _ h2]
         cases x <;> cases y <;> simp)

theorem calc_not_vars {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c) (b : Bit) :
    StepVars (isVarOf [b]) sconf.nextVarId (calc_not gconf sconf b).2.1
      (calc_not gconf sconf b).2.2 [(calc_not gconf sconf b).1] := by
  cases b with
  | const n => exact StepVars.refl _ _ _ (by intro m hm; simp [calc_not] at hm)
  | var m1 =>
      apply new_bit_vars
      · intro v hv
        simp only [Bit.toTerm, ffVarsOfTerm, Std.TreeSet.mem_union_iff, mem_singletonVarSet,
          not_mem_emptyVarSet, false_or] at hv
        exact ⟨_, hv, by simp⟩
      · intro v
        simp [Bit.toTerm, bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet]
      · intro badName; simp [Bit.toTerm, TermNamesBelow]

theorem calc_not_step {c : ZKConfig} (gconf : GlobalConfig c) (ms : List (FFMacro c))
    (sconf : SymExecConfig c) (b : Bit) (x : Bool)
    (hlt : ∀ m, b = Bit.var m → m < sconf.nextVarId) :
    StepOk gconf ms sconf.nextVarId (calc_not gconf sconf b).2.2 (fun a => bitMatches a b x)
      (fun a => bitMatches a (calc_not gconf sconf b).1 (!x)) := by
  cases b with
  | const n =>
      apply StepOk.refl
      intro a h
      simp only [bitMatches, calc_not] at h ⊢
      rw [h]
  | var m1 =>
      apply new_bit_step _ _ _ _ _ _ (stableBelow_bitMatches _ _ _ hlt)
      intro a h
      simp only [evalTerm, evalTerm_bitToTerm gconf a ms _ _ h]
      cases x <;> simp

theorem calc_xor_ok {c : ZKConfig} (gconf : GlobalConfig c) :
    CalcOk gconf calc_xor (fun x y => xor x y) where
  vars sconf b1 b2 := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_xor]
    all_goals first
      | exact StepVars.refl _ _ _ (by intro m hm; exact ⟨m, rfl, by simpa using hm⟩)
      | exact (calc_not_vars gconf sconf _).imp
          (by rintro v ⟨m, h1, h2⟩; exact ⟨m, h1, by simpa using h2⟩)
      | (apply new_bit_vars
         · intro v hv
           simp only [Bit.toTerm, ffVarsOfTerm, Std.TreeSet.mem_union_iff,
             mem_singletonVarSet, not_mem_emptyVarSet, false_or] at hv
           rcases hv with (h | h) | h | h <;> exact ⟨_, h, by simp⟩
         · intro v
           simp [Bit.toTerm, bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet]
         · intro badName; simp [Bit.toTerm, TermNamesBelow])
  step ms sconf b1 b2 x y hlt := by
    rcases b1 with (_ | _) | m1 <;> rcases b2 with (_ | _) | m2 <;> simp only [calc_xor]
    all_goals first
      | (apply StepOk.refl
         rintro a ⟨h1, h2⟩
         cases x <;> cases y <;> simp_all [bitMatches]
         done)
      | (cases x
         · exact ⟨fun a h => absurd h.1 (by simp [bitMatches]),
             fun a h => absurd h.1 (by simp [bitMatches])⟩
         · exact (calc_not_step gconf ms sconf _ y (fun m hm => hlt m (by simp [hm]))).imp
             (fun a h => h.2) (fun a h => by simpa using h))
      | (cases y
         · exact ⟨fun a h => absurd h.2 (by simp [bitMatches]),
             fun a h => absurd h.2 (by simp [bitMatches])⟩
         · exact (calc_not_step gconf ms sconf _ x (fun m hm => hlt m (by simp [hm]))).imp
             (fun a h => h.1) (fun a h => by simpa using h))
      | (apply new_bit_step _ _ _ _ _ _ (stable_two_bits _ _ _ _ _ hlt)
         rintro a ⟨h1, h2⟩
         simp only [evalTerm, evalTerm_bitToTerm gconf a ms _ _ h1,
           evalTerm_bitToTerm gconf a ms _ _ h2]
         cases x <;> cases y <;> simp [one_add_one_eq_two])

theorem seExprBinBitwise_aux_vars {c : ZKConfig} (gconf : GlobalConfig c)
    (f_calc : f_bin_calc_t c) (op : Bool → Bool → Bool) (hcalc : CalcOk gconf f_calc op) :
    ∀ (bits1 bits2 : Bits) (sconf : SymExecConfig c),
      StepVars (fun v => isVarOf bits1 v ∨ isVarOf bits2 v) sconf.nextVarId
        (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).2.1
        (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).2.2
        (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).1 := by
  intro bits1
  induction bits1 with
  | nil => intro bits2 sconf; exact StepVars.refl _ _ _ (by simp [seExprBinBitwise_aux])
  | cons b1 rest1 ih =>
      intro bits2 sconf
      cases bits2 with
      | nil => exact StepVars.refl _ _ _ (by simp [seExprBinBitwise_aux])
      | cons b2 rest2 =>
          simp only [seExprBinBitwise_aux]
          refine StepVars.trans
            ((hcalc.vars sconf b1 b2).imp
              (J := fun v => isVarOf (b1 :: rest1) v ∨ isVarOf (b2 :: rest2) v) ?_)
            (ih rest2 { sconf with nextVarId := (f_calc gconf sconf b1 b2).2.1 }) ?_ ?_
          · rintro v ⟨m, h1, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h2 | h2
            · exact Or.inl ⟨m, h1, by simp [h2]⟩
            · exact Or.inr ⟨m, h1, by simp [h2]⟩
          · rintro v (⟨m, h1, h2⟩ | ⟨m, h1, h2⟩)
            · exact Or.inl (Or.inl ⟨m, h1, List.mem_cons_of_mem _ h2⟩)
            · exact Or.inl (Or.inr ⟨m, h1, List.mem_cons_of_mem _ h2⟩)
          · intro m hm
            rcases List.mem_cons.mp hm with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr h

theorem seExprBinBitwise_aux_step {c : ZKConfig} (gconf : GlobalConfig c)
    (ms : List (FFMacro c)) (f_calc : f_bin_calc_t c) (op : Bool → Bool → Bool)
    (hcalc : CalcOk gconf f_calc op) :
    ∀ (bits1 bits2 : Bits) (bs1 bs2 : List Bool) (sconf : SymExecConfig c),
      (∀ m, Bit.var m ∈ bits1 → m < sconf.nextVarId) →
      (∀ m, Bit.var m ∈ bits2 → m < sconf.nextVarId) →
      StepOk gconf ms sconf.nextVarId
        (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).2.2
        (fun a => List.Forall₂ (bitMatches a) bits1 bs1 ∧ List.Forall₂ (bitMatches a) bits2 bs2)
        (fun a => List.Forall₂ (bitMatches a)
          (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).1 (List.zipWith op bs1 bs2)) := by
  intro bits1
  induction bits1 with
  | nil =>
      intro bits2 bs1 bs2 sconf _ _
      apply StepOk.refl
      rintro a ⟨h1, _⟩
      cases h1
      simp [seExprBinBitwise_aux]
  | cons b1 rest1 ih =>
      intro bits2 bs1 bs2 sconf hlt1 hlt2
      cases bits2 with
      | nil =>
          apply StepOk.refl
          rintro a ⟨_, h2⟩
          cases h2
          simp [seExprBinBitwise_aux]
      | cons b2 rest2 =>
          cases bs1 with
          | nil => exact ⟨fun a h => absurd h.1 (by simp), fun a h => absurd h.1 (by simp)⟩
          | cons x xs =>
          cases bs2 with
          | nil => exact ⟨fun a h => absurd h.2 (by simp), fun a h => absurd h.2 (by simp)⟩
          | cons y ys =>
          have hv := hcalc.vars sconf b1 b2
          have hlt : ∀ m, Bit.var m ∈ [b1, b2] → m < sconf.nextVarId := by
            intro m hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h
            · exact hlt1 m (by simp [h])
            · exact hlt2 m (by simp [h])
          have hI : ∀ v, isVarOf [b1, b2] v → varIndex v < sconf.nextVarId := by
            rintro v ⟨m, h1, h2⟩; rw [h1]; exact hlt m h2
          have hbelow := hv.below hI
          have hr1 : ∀ m, Bit.var m ∈ rest1 → m < sconf.nextVarId :=
            fun m hm => hlt1 m (List.mem_cons_of_mem _ hm)
          have hr2 : ∀ m, Bit.var m ∈ rest2 → m < sconf.nextVarId :=
            fun m hm => hlt2 m (List.mem_cons_of_mem _ hm)
          have hs1 := (hcalc.step ms sconf b1 b2 x y hlt).frame
            (fun a => List.Forall₂ (bitMatches a) rest1 xs ∧ List.Forall₂ (bitMatches a) rest2 ys)
            ((stableBelow_forall₂_bitMatches _ _ _ hr1).and
              (stableBelow_forall₂_bitMatches _ _ _ hr2))
          have hs2 := (ih rest2 xs ys { sconf with nextVarId := (f_calc gconf sconf b1 b2).2.1 }
              (fun m hm => lt_of_lt_of_le (hr1 m hm) hv.mono)
              (fun m hm => lt_of_lt_of_le (hr2 m hm) hv.mono)).frame
            (fun a => bitMatches a (f_calc gconf sconf b1 b2).1 (op x y))
            (stableBelow_bitMatches _ _ _ (by
              intro m hm
              rcases hv.bits m (by simp [hm]) with h | h
              · exact lt_of_lt_of_le (hI _ h) hv.mono
              · exact hbelow _ h))
          have hs := (hs1.imp (Post' := fun a =>
              (List.Forall₂ (bitMatches a) rest1 xs ∧ List.Forall₂ (bitMatches a) rest2 ys) ∧
              bitMatches a (f_calc gconf sconf b1 b2).1 (op x y))
              (fun a h => h) (fun a h => ⟨h.2, h.1⟩)).trans hs2 hv.mono hbelow
          simp only [seExprBinBitwise_aux, List.zipWith_cons_cons]
          refine hs.imp ?_ (fun a h => List.Forall₂.cons h.2 h.1)
          rintro a ⟨h1, h2⟩
          rw [List.forall₂_cons] at h1 h2
          exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

/-- An operation on one operand is a special case of an operation on two operands. -/
theorem seExprMonoBitwise_aux_eq {c : ZKConfig} (gconf : GlobalConfig c)
    (f_calc : f_mono_calc_t c) :
    ∀ (bits : Bits) (sconf : SymExecConfig c),
      seExprMonoBitwise_aux gconf sconf bits f_calc =
        seExprBinBitwise_aux gconf sconf bits bits (fun g s b _ => f_calc g s b) := by
  intro bits
  induction bits with
  | nil => intro sconf; rfl
  | cons b rest ih => intro sconf; simp only [seExprMonoBitwise_aux, seExprBinBitwise_aux, ih]

theorem calc_not_ok {c : ZKConfig} (gconf : GlobalConfig c) :
    CalcOk gconf (fun g s b _ => calc_not g s b) (fun x _ => !x) where
  vars sconf b1 b2 := (calc_not_vars gconf sconf b1).imp
    (by rintro v ⟨m, h1, h2⟩; exact ⟨m, h1, by simp at h2; simp [h2]⟩)
  step ms sconf b1 b2 x y hlt :=
    (calc_not_step gconf ms sconf b1 x (fun m hm => hlt m (by simp [hm]))).imp
      (fun _ h => h.1) (fun _ h => h)

-- ---------------------------------------------------------------------------
-- Padding, and the number that the bits of the result represent
-- ---------------------------------------------------------------------------

theorem mem_pad_bits (n : Nat) (bits : Bits) (m : FFVar) :
    Bit.var m ∈ pad_bits n bits ↔ Bit.var m ∈ bits := by
  simp [pad_bits, List.mem_replicate]

theorem length_pad_bits (n : Nat) (bits : Bits) (h : bits.length ≤ n) :
    (pad_bits n bits).length = n := by
  simp [pad_bits]; omega

theorem pad_bits_matches {c : ZKConfig} (a : Assignment c) (n : Nat) (bits : Bits)
    (bs : List Bool) (h : List.Forall₂ (bitMatches a) bits bs) :
    List.Forall₂ (bitMatches a) (pad_bits n bits)
      (bs ++ List.replicate (n - bits.length) false) := by
  apply List.rel_append h
  generalize n - bits.length = m
  induction m with
  | zero => exact List.Forall₂.nil
  | succ m ih => exact List.Forall₂.cons rfl ih

theorem length_seExprBinBitwise_aux {c : ZKConfig} (gconf : GlobalConfig c)
    (f_calc : f_bin_calc_t c) :
    ∀ (bits1 bits2 : Bits) (sconf : SymExecConfig c), bits1.length = bits2.length →
      (seExprBinBitwise_aux gconf sconf bits1 bits2 f_calc).1.length = bits1.length := by
  intro bits1
  induction bits1 with
  | nil => intro bits2 sconf _; rfl
  | cons b1 rest1 ih =>
      intro bits2 sconf h
      cases bits2 with
      | nil => simp at h
      | cons b2 rest2 =>
          simp only [seExprBinBitwise_aux, List.length_cons]
          rw [ih _ _ (by simpa using h)]

theorem testBit_zipWith (op : Bool → Bool → Bool) (bs1 bs2 : List Bool)
    (hlen : bs1.length = bs2.length) (i : Nat) :
    (bitsToNat (List.zipWith op bs1 bs2)).testBit i =
      if i < bs1.length then op ((bitsToNat bs1).testBit i) ((bitsToNat bs2).testBit i)
      else false := by
  simp only [bitsToNat_testBit, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases h : i < bs1.length
  · have h2 : i < bs2.length := hlen ▸ h
    simp [h, h2]
  · simp [h]

theorem constBits?_eq {c : ZKConfig} (a : Assignment c) :
    ∀ (bits : Bits) (bs : List Bool) (n : Nat), constBits? bits = some n →
      List.Forall₂ (bitMatches a) bits bs → bitsToNat bs = n := by
  intro bits
  induction bits with
  | nil => intro bs n h h2; cases h2; simpa [constBits?, bitsToNat] using h
  | cons b rest ih =>
      intro bs n h h2
      cases h2 with
      | cons hd tl =>
      cases b with
      | var _ => simp [constBits?] at h
      | const b' =>
          simp only [constBits?] at h
          cases hr : constBits? rest with
          | none => rw [hr] at h; simp at h
          | some m =>
              rw [hr] at h
              simp only [Option.some.injEq] at h
              simp only [bitMatches] at hd
              rw [bitsToNat, ih _ _ hr tl, ← hd, h]

theorem reusableBits_some {c : ZKConfig} (bits bits' : Bits)
    (h : reusableBits c bits = some bits') :
    bits' = bits ∧ ∀ (_ : bits.length ≤ c.k) (a : Assignment c) (bs : List Bool),
      List.Forall₂ (bitMatches a) bits bs →
      bitsToNat bs < c.p := by
  have hkey : ∀ (_ : bits.length ≤ c.k), (∀ (a : Assignment c) (bs : List Bool),
      List.Forall₂ (bitMatches a) bits bs →
      bs.getD (c.k - 1) false = false) → ∀ (a : Assignment c) (bs : List Bool),
        List.Forall₂ (bitMatches a) bits bs → bitsToNat bs < c.p := by
    intro hlen h0 a bs hbs
    refine lt_trans (Nat.lt_pow_two_of_testBit _ (fun i hi => ?_)) (two_pow_pred_lt_p c)
    rw [bitsToNat_testBit]
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · rw [← heq]; exact h0 a bs hbs
    · have : bs.length ≤ i := by have := hbs.length_eq; omega
      simp [List.getD_eq_getElem?_getD, this]
  unfold reusableBits at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq] at h
    refine ⟨h.symm, fun hlen => hkey hlen (fun a bs hbs => ?_)⟩
    have h1 := List.getElem?_eq_none_iff.mp hn
    have : bs.length ≤ c.k - 1 := by have := hbs.length_eq; omega
    simp [List.getD_eq_getElem?_getD, this]
  · rename_i hn
    simp only [Option.some.injEq] at h
    refine ⟨h.symm, fun hlen => hkey hlen (fun a bs hbs => ?_)⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hn
    have h3 : c.k - 1 < bs.length := by have := hbs.length_eq; omega
    have h4 := hbs.get h1 h3
    simp only [List.get_eq_getElem, h2, bitMatches] at h4
    simp [List.getD_eq_getElem?_getD, h3, ← h4]
  · simp at h

-- ---------------------------------------------------------------------------
-- The last step of all bitwise operations
-- ---------------------------------------------------------------------------

/-- What the bits of the result must satisfy: they represent a number that is equal, modulo the
    prime, to the value of the expression. -/
def resultBits {c : ZKConfig} (ltP : Bool) (bits : Bits) (val : FF c) (a : Assignment c) : Prop :=
  bits.length ≤ c.k ∧
  ∃ rs : List Bool, List.Forall₂ (bitMatches a) bits rs ∧ (bitsToNat rs : FF c) = val ∧
    (ltP = true → bitsToNat rs < c.p)

theorem mem_bitsVars (bits : Bits) (v : Var) (hv : v ∈ bitsVars bits) :
    ∃ m, v = Var.ffv m ∧ Bit.var m ∈ bits := by
  rcases foldl_union_mem_elim ffVarsOfBit bits emptyVarSet v hv with h | ⟨b, hb, hvb⟩
  · exact absurd h (not_mem_emptyVarSet v)
  · cases b with
    | const _ => exact absurd hvb (not_mem_emptyVarSet v)
    | var m => exact ⟨m, by simpa only [ffVarsOfBit, mem_singletonVarSet] using hvb, hb⟩

/-- `bitwiseResult` is correct for any operation whose bits are computed correctly. -/
theorem bitwiseResult_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (symEnv : SymEnv c)
    (spec : BinExpanSpec c) (ltP : Bool) (concrete : Env c → Except String (FF c))
    (hbelow : varSetBelow (symEnvVars symEnv) sconf.nextVarId)
    (hvars : StepVars (· ∈ symEnvVars symEnv) (sconf.nextVarId + 1) spec.nextVarId spec.f spec.bits)
    (henv : ∀ v ∈ symEnvVars spec.outSymEnv, v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec.f)
    (hstep : ∀ env val, concrete env = Except.ok val →
      StepOk gconf (macrosOf specs) (sconf.nextVarId + 1) spec.f
        (fun a => EnvMatches a symEnv env)
        (fun a => EnvMatches a spec.outSymEnv env ∧ resultBits ltP spec.bits val a))
    (hdef : ∀ env (a : Assignment c), EnvMatches a symEnv env → ∃ val, concrete env = Except.ok val)
    (espec : ExprSpec c)
    (heq : bitwiseResult sconf symEnv sconf.nextVarId spec ltP = espec) :
    sconf.nextVarId ≤ espec.nextVarId ∧
      (∀ v ∈ simpleValVars espec.result, v ∈ symEnvVars symEnv ∨ v ∈ exprSpecVars espec) ∧
      (∀ v ∈ exprSpecVars espec, v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v) ∧
      varSetBelow (exprSpecVars espec) espec.nextVarId ∧
      varSetBelow (symEnvVars espec.outSymEnv) espec.nextVarId ∧
      (∀ v ∈ symEnvVars espec.outSymEnv, v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v) ∧
      TranslatesExprCorrectly_soundness gconf specs symEnv espec concrete ∧
      TranslatesExprCorrectly_completeness gconf specs symEnv espec concrete := by
  have hmono : sconf.nextVarId < spec.nextVarId := hvars.mono
  have hbelow1 : varSetBelow (symEnvVars symEnv) (sconf.nextVarId + 1) :=
    fun v hv => Nat.lt_succ_of_lt (hbelow v hv)
  have hfbelow := hvars.below hbelow1
  unfold bitwiseResult at heq
  cases hconst : constBits? spec.bits with
  | some n =>
      -- all bits are constants, so the result is a constant
      simp only [hconst] at heq
      subst heq
      have hval : ∀ env (a : Assignment c), EnvMatches a symEnv env → ∀ val,
          concrete env = Except.ok val → (n : FF c) = val := by
        intro env a ha val hv
        obtain ⟨a', _, _, _, _, _, rs, hrs, hrv, _⟩ := (hstep env val hv).sound a ha
        rw [constBits?_eq a' _ _ _ hconst hrs] at hrv
        exact hrv
      refine ⟨le_refl _, fun v hv => absurd hv (not_mem_emptyVarSet v),
        fun v hv => absurd hv (not_mem_formulaVars_true (c := c) v),
        fun v hv => absurd hv (not_mem_formulaVars_true (c := c) v), hbelow,
        fun v hv => Or.inl hv, ?_, ?_⟩
      · intro env a ha val hv
        exact ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          by simp only [evalFormula], ha, hval env a ha val hv⟩
      · intro env a ha a' hagree _
        have ha' := EnvMatches_agreesOnFF_preserves a a' symEnv env hagree ha
        obtain ⟨val, hv⟩ := hdef env a' ha'
        exact ⟨val, hv, ha', hval env a' ha' val hv⟩
  | none =>
      simp only [hconst] at heq
      -- the variables of the formula
      have hfv : ∀ v, v ∈ exprSpecVars espec ↔ v ∈ formulaVars spec.f ∨
          v = Var.ffv sconf.nextVarId ∨ ∃ m, v = Var.ffv m ∧ Bit.var m ∈ spec.bits := by
        intro v
        subst heq
        have h := mem_formulaVars_mkAnd spec.f
          (to_sum (c := c) spec.bits (FFTerm.var sconf.nextVarId)) v
        rw [mem_formulaVars_to_sum] at h
        exact h
      have hout : espec.outSymEnv = spec.outSymEnv := by subst heq; rfl
      have hnext : espec.nextVarId = spec.nextVarId := by subst heq; rfl
      have hform : ∀ (a : Assignment c) (rs : List Bool),
          List.Forall₂ (bitMatches a) spec.bits rs →
          (evalFormula gconf a espec.f (macrosOf specs) = Except.ok true ↔
            evalFormula gconf a spec.f (macrosOf specs) = Except.ok true ∧
              a.ff sconf.nextVarId = (bitsToNat rs : FF c)) := by
        intro a rs hrs
        subst heq
        rw [evalFormula_mkAnd, evalFormula_to_sum gconf a (macrosOf specs) _ rs _ hrs]
      have hform1 : ∀ (a : Assignment c),
          evalFormula gconf a espec.f (macrosOf specs) = Except.ok true →
            evalFormula gconf a spec.f (macrosOf specs) = Except.ok true := by
        intro a h
        subst heq
        exact ((evalFormula_mkAnd _ _ _ _ _).mp h).1
      -- the bits that are stored with the result
      obtain ⟨bits', hres, hbits'⟩ : ∃ bits' : Option Bits,
          espec.result = SimpleSymVal.ffvar ⟨sconf.nextVarId, bits'⟩ ∧
          (bits' = none ∨ (bits' = some spec.bits ∧
            ∀ (_ : spec.bits.length ≤ c.k) (a : Assignment c) (rs : List Bool),
            List.Forall₂ (bitMatches a) spec.bits rs → (ltP = true → bitsToNat rs < c.p) →
              bitsToNat rs < c.p)) := by
        subst heq
        refine ⟨_, rfl, ?_⟩
        cases ltP with
        | true => exact Or.inr ⟨rfl, fun _ a rs _ h => h rfl⟩
        | false =>
            cases hr : reusableBits c spec.bits with
            | none => exact Or.inl (by simp)
            | some bits' =>
                obtain ⟨h1, h2⟩ := reusableBits_some spec.bits bits' hr
                exact Or.inr ⟨by simp [h1], fun hlen a rs hrs _ => h2 hlen a rs hrs⟩
      have hresult : ∀ (a : Assignment c) (rs : List Bool) (val : FF c),
          spec.bits.length ≤ c.k →
          List.Forall₂ (bitMatches a) spec.bits rs → (bitsToNat rs : FF c) = val →
          (ltP = true → bitsToNat rs < c.p) → a.ff sconf.nextVarId = val →
          simpleValMatches a espec.result val := by
        intro a rs val hlen hrs hrv hlt hv
        rw [hres]
        refine ⟨hv, ?_⟩
        rcases hbits' with h | ⟨h, h2⟩
        · rw [h]; trivial
        · rw [h]
          refine ⟨hlen, rs, hrs, ?_⟩
          rw [← hrv, ZMod.val_natCast_of_lt (h2 hlen a rs hrs hlt)]
      have hresVars : ∀ v ∈ simpleValVars espec.result,
          v ∈ symEnvVars symEnv ∨ v ∈ exprSpecVars espec := by
        intro v hv
        rw [hres] at hv
        simp only [simpleValVars, simpleValOwnVars, Std.TreeSet.mem_union_iff,
          mem_singletonVarSet] at hv
        rcases hv with h | h
        · exact Or.inr ((hfv v).mpr (Or.inr (Or.inl h)))
        · rcases hbits' with h1 | ⟨h1, _⟩
          · rw [h1] at h; exact absurd h (not_mem_emptyVarSet v)
          · rw [h1] at h
            exact Or.inr ((hfv v).mpr (Or.inr (Or.inr (mem_bitsVars _ v h))))
      have hbitsVars : ∀ m, Bit.var m ∈ spec.bits →
          Var.ffv m ∈ symEnvVars symEnv ∨ Var.ffv m ∈ formulaVars spec.f := hvars.bits
      have hfresh : ∀ v ∈ exprSpecVars espec,
          v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v := by
        intro v hv
        have hf : ∀ v ∈ formulaVars spec.f,
            v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v :=
          fun v hv => (hvars.fresh v hv).imp_right (fun h => le_trans (Nat.le_succ _) h)
        rcases (hfv v).mp hv with h | h | ⟨m, h, h1⟩
        · exact hf v h
        · exact Or.inr (by rw [h]; exact le_refl _)
        · rcases hbitsVars m h1 with h2 | h2
          · exact Or.inl (h ▸ h2)
          · exact hf v (h ▸ h2)
      refine ⟨by rw [hnext]; exact le_of_lt hmono, hresVars, hfresh, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [hnext]
        rcases (hfv v).mp hv with h | h | ⟨m, h, h1⟩
        · exact hfbelow v h
        · rw [h]; exact hmono
        · rcases hbitsVars m h1 with h2 | h2
          · rw [h]; exact lt_trans (hbelow _ h2) hmono
          · rw [h]; exact hfbelow _ h2
      · intro v hv
        rw [hout] at hv
        rw [hnext]
        rcases henv v hv with h | h
        · exact lt_trans (hbelow v h) hmono
        · exact hfbelow v h
      · intro v hv
        rw [hout] at hv
        rcases henv v hv with h | h
        · exact Or.inl h
        · exact hfresh v ((hfv v).mpr (Or.inl h))
      · -- soundness: first the value of the result, and then the variables of `spec.f`
        intro env a ha val hv
        let a1 : Assignment c := { a with
          ff := fun n => if n = sconf.nextVarId then val else a.ff n }
        have h1old : ∀ m, m < sconf.nextVarId → a1.ff m = a.ff m :=
          fun m hm => by simp only [a1, if_neg (Nat.ne_of_lt hm)]
        have h1new : a1.ff sconf.nextVarId = val := by simp only [a1, if_true]
        have ha1 : EnvMatches a1 symEnv env :=
          EnvMatches_stableBelow _ symEnv env hbelow a a1 h1old rfl ha
        obtain ⟨a2, h2old, h2bool, h2f, h2env, hlen, rs, hrs, hrv, hrlt⟩ :=
          (hstep env val hv).sound a1 ha1
        have h2new : a2.ff sconf.nextVarId = val := by
          rw [h2old _ (Nat.lt_succ_self _), h1new]
        -- only the variables of the formula need to change
        classical
        let a3 : Assignment c := { a with
          ff := fun n => if Var.ffv n ∈ exprSpecVars espec then a2.ff n else a.ff n }
        have h3 : ∀ m, Var.ffv m ∈ symEnvVars symEnv ∨ Var.ffv m ∈ exprSpecVars espec →
            a3.ff m = a2.ff m := by
          intro m hm
          by_cases hin : Var.ffv m ∈ exprSpecVars espec
          · simp only [a3, if_pos hin]
          · have hlt : m < sconf.nextVarId := hbelow _ (hm.resolve_right hin)
            simp only [a3, if_neg hin]
            rw [h2old m (Nat.lt_succ_of_lt hlt), h1old m hlt]
        have hrs3 : List.Forall₂ (bitMatches a3) spec.bits rs := by
          have hgen : ∀ (bits : Bits) (rs : List Bool), (∀ m, Bit.var m ∈ bits →
              a3.ff m = a2.ff m) → List.Forall₂ (bitMatches a2) bits rs →
              List.Forall₂ (bitMatches a3) bits rs := by
            intro bits rs hag h
            induction h with
            | nil => exact List.Forall₂.nil
            | @cons bit b bits bs hd _ ih =>
                refine List.Forall₂.cons ?_ (ih (fun m hm => hag m (List.mem_cons_of_mem _ hm)))
                cases bit with
                | const _ => exact hd
                | var m => simp only [bitMatches] at hd ⊢; rw [hag m (List.mem_cons_self ..), hd]
          exact hgen _ _
            (fun m hm => h3 m (Or.inr ((hfv _).mpr (Or.inr (Or.inr ⟨m, rfl, hm⟩))))) hrs
        have h3new : a3.ff sconf.nextVarId = val := by
          rw [h3 _ (Or.inr ((hfv _).mpr (Or.inr (Or.inl rfl)))), h2new]
        have h3f : evalFormula gconf a3 spec.f (macrosOf specs) = Except.ok true := by
          rw [← h2f]
          apply evalFormula_congr
          · intro m hm
            exact h3 m (Or.inr ((hfv _).mpr (Or.inl (Std.TreeSet.mem_union_of_left hm))))
          · intro m _
            have : a2.bool = a.bool := h2bool
            rw [this]
        refine ⟨a3, ?_, fun _ _ => rfl, fun n hn => by simp only [a3, if_neg hn], fun _ _ => rfl,
          (hform a3 rs hrs3).mpr ⟨h3f, by rw [h3new, hrv]⟩, ?_,
          hresult a3 rs val hlen hrs3 hrv hrlt h3new⟩
        · intro m hm
          have hlt : m < sconf.nextVarId := hbelow _ hm
          rw [h3 m (Or.inl hm), h2old m (Nat.lt_succ_of_lt hlt), h1old m hlt]
        · rw [hout]
          refine EnvMatches_agreesOnFF_preserves a2 a3 _ env (fun m hm => (h3 m ?_).symm) h2env
          exact (henv _ hm).imp_right (fun h => (hfv _).mpr (Or.inl h))
      · -- completeness
        intro env a ha a' hagree hf
        have ha' := EnvMatches_agreesOnFF_preserves a a' symEnv env hagree ha
        obtain ⟨val, hv⟩ := hdef env a' ha'
        obtain ⟨h2env, hlen, rs, hrs, hrv, hrlt⟩ :=
          (hstep env val hv).complete a' ha' (hform1 a' hf)
        refine ⟨val, hv, by rw [hout]; exact h2env, hresult a' rs val hlen hrs hrv hrlt ?_⟩
        rw [((hform a' rs hrs).mp hf).2, hrv]

/-- The names and the domain, for `bitwiseResult`. -/
theorem bitwiseResult_facts {c : ZKConfig} (sconf : SymExecConfig c) (symEnv : SymEnv c)
    (n0 : FFVar) (spec : BinExpanSpec c) (ltP : Bool)
    (hdom : ∀ id, spec.outSymEnv.contains id = symEnv.contains id)
    (hnames : ∀ badName, FormulaNamesBelow spec.f badName) :
    (∀ id, (bitwiseResult sconf symEnv n0 spec ltP).outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow (bitwiseResult sconf symEnv n0 spec ltP).f badName := by
  unfold bitwiseResult
  split
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨hdom, fun badName =>
      FormulaNamesBelow_mkAnd _ _ _ (hnames badName) (FormulaNamesBelow_to_sum _ _ _)⟩

-- ---------------------------------------------------------------------------
-- Operations on two operands
-- ---------------------------------------------------------------------------

theorem StepOk.exists {c : ZKConfig} {ι : Type} {gconf : GlobalConfig c} {ms : List (FFMacro c)}
    {n0 : Nat} {f : FFFormula c} {P : ι → Prop} {Pre Post : ι → Assignment c → Prop}
    (h : ∀ i, P i → StepOk gconf ms n0 f (Pre i) (Post i)) :
    StepOk gconf ms n0 f (fun a => ∃ i, P i ∧ Pre i a) (fun a => ∃ i, P i ∧ Post i a) where
  sound a hp := by
    obtain ⟨i, h1, h2⟩ := hp
    obtain ⟨a', h3, h4, h5, h6⟩ := (h i h1).sound a h2
    exact ⟨a', h3, h4, h5, i, h1, h6⟩
  complete a hp he := by
    obtain ⟨i, h1, h2⟩ := hp
    exact ⟨i, h1, (h i h1).complete a h2 he⟩

theorem stableBelow_bitsMatch {c : ZKConfig} (n : Nat) (bits : Bits) (v : FF c)
    (h : ∀ m, Bit.var m ∈ bits → m < n) :
    StableBelow n (fun a : Assignment c => bitsMatch a bits v) :=
  fun a a' hagree _ hm => bitsMatch_congr a a' bits v (fun m hm => hagree m (h m hm)) hm

/-- The part of `seExprBinBitwise` before `bitwiseResult` -/
theorem seExprBinBitwise_ok {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (symEnv : SymEnv c) (e1 e2 : SimpleExpr c) (f_calc : f_bin_calc_t c) (ltP : Bool)
    (op : Bool → Bool → Bool) (hcalc : CalcOk gconf f_calc op) (hop : op false false = false)
    (evalOp : FF c → FF c → FF c)
    (hval : ∀ (v1 v2 : FF c) (n : Nat),
      (∀ i, n.testBit i = op (v1.val.testBit i) (v2.val.testBit i)) →
      (n : FF c) = evalOp v1 v2 ∧ (ltP = true → n < c.p))
    (espec : ExprSpec c)
    (heq : seExprBinBitwise gconf sconf symEnv e1 e2 f_calc ltP = Except.ok espec) :
    ∃ spec : BinExpanSpec c, bitwiseResult sconf symEnv sconf.nextVarId spec ltP = espec ∧
      StepVars (· ∈ symEnvVars symEnv) (sconf.nextVarId + 1) spec.nextVarId spec.f spec.bits ∧
      (∀ v ∈ symEnvVars spec.outSymEnv, v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec.f) ∧
      (∀ id, spec.outSymEnv.contains id = symEnv.contains id) ∧
      (varSetBelow (symEnvVars symEnv) sconf.nextVarId →
        ∀ env (a : Assignment c), EnvMatches a symEnv env → ∃ v1 v2,
        evalSimpleExprToFFValue env e1 = Except.ok v1 ∧
        evalSimpleExprToFFValue env e2 = Except.ok v2) ∧
      ∀ (ms : List (FFMacro c)) env v1 v2, varSetBelow (symEnvVars symEnv) sconf.nextVarId →
        evalSimpleExprToFFValue env e1 = Except.ok v1 →
        evalSimpleExprToFFValue env e2 = Except.ok v2 →
        StepOk gconf ms (sconf.nextVarId + 1) spec.f (fun a => EnvMatches a symEnv env)
          (fun a => EnvMatches a spec.outSymEnv env ∧
            resultBits ltP spec.bits (evalOp v1 v2) a) := by
  simp only [seExprBinBitwise] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec1 =>
  rw [h1] at heq
  simp only at heq
  cases h2 : binexpn gconf { sconf with nextVarId := spec1.nextVarId } spec1.outSymEnv e2 with
  | error msg => rw [h2] at heq; simp at heq
  | ok spec2 =>
  rw [h2] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e1 spec1 h1
  have ok2 := binexpn_ok gconf _ spec1.outSymEnv e2 spec2 h2
  simp only at ok1 ok2
  generalize hn : max spec1.bits.length spec2.bits.length = n at heq
  have hn1 : spec1.bits.length ≤ n := hn ▸ le_max_left _ _
  have hn2 : spec2.bits.length ≤ n := hn ▸ le_max_right _ _
  have hauxV := seExprBinBitwise_aux_vars gconf f_calc op hcalc (pad_bits n spec1.bits)
    (pad_bits n spec2.bits) { sconf with nextVarId := spec2.nextVarId }
  have hauxS := fun ms => seExprBinBitwise_aux_step gconf ms f_calc op hcalc
    (pad_bits n spec1.bits) (pad_bits n spec2.bits)
  have hauxL := length_seExprBinBitwise_aux gconf f_calc (pad_bits n spec1.bits)
    (pad_bits n spec2.bits) { sconf with nextVarId := spec2.nextVarId }
    (by rw [length_pad_bits _ _ hn1, length_pad_bits _ _ hn2])
  rw [length_pad_bits _ _ hn1] at hauxL
  have hauxS' := fun ms bs1 bs2 => hauxS ms bs1 bs2 { sconf with nextVarId := spec2.nextVarId }
  generalize seExprBinBitwise_aux gconf { sconf with nextVarId := spec2.nextVarId }
    (pad_bits n spec1.bits) (pad_bits n spec2.bits) f_calc = r at heq hauxV hauxL hauxS'
  obtain ⟨outBits, nextVarId, f⟩ := r
  simp only at heq hauxV hauxL hauxS'
  refine ⟨_, heq, ?_, ?_, ?_, ?_, ?_⟩
  · -- variables
    refine StepVars.trans (J := fun v => v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec1.f)
      (bits2 := outBits) ok1.vars ?_ (fun v h => h) (fun m hm => Or.inr hm)
    refine StepVars.trans
      (J := fun v => (v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec1.f) ∨ v ∈ formulaVars spec2.f)
      (bits2 := outBits) (ok2.vars.imp ok1.envVars) (hauxV.imp ?_) (fun v h => h)
      (fun m hm => Or.inr hm)
    rintro v (⟨m, h3, h4⟩ | ⟨m, h3, h4⟩)
    · exact Or.inl (h3 ▸ ok1.vars.bits m ((mem_pad_bits _ _ _).mp h4))
    · rcases ok2.vars.bits m ((mem_pad_bits _ _ _).mp h4) with h | h
      · exact Or.inl (h3 ▸ ok1.envVars _ h)
      · exact Or.inr (h3 ▸ h)
  · intro v hv
    simp only [mem_formulaVars_mkAnd]
    rcases ok2.envVars v hv with h | h
    · exact (ok1.envVars v h).imp_right Or.inl
    · exact Or.inr (Or.inr (Or.inl h))
  · intro id; rw [ok2.domain, ok1.domain]
  · intro hbelow env a ha
    obtain ⟨v1, hv1⟩ := ok1.defined env a ha
    obtain ⟨a1, _, _, _, ha1, _⟩ :=
      (ok1.step [] env v1 (fun v hv => Nat.lt_succ_of_lt (hbelow v hv)) hv1).sound a ha
    obtain ⟨v2, hv2⟩ := ok2.defined env a1 ha1
    exact ⟨v1, v2, hv1, hv2⟩
  · intro ms env v1 v2 hbelow hv1 hv2
    have hbelow1 : varSetBelow (symEnvVars symEnv) (sconf.nextVarId + 1) :=
      fun v hv => Nat.lt_succ_of_lt (hbelow v hv)
    have hf1 := ok1.vars.below hbelow1
    have henv1 : varSetBelow (symEnvVars spec1.outSymEnv) spec1.nextVarId := by
      intro v hv
      rcases ok1.envVars v hv with h | h
      · exact lt_of_lt_of_le (hbelow1 v h) ok1.vars.mono
      · exact hf1 v h
    have hf2 := ok2.vars.below henv1
    have henv2 : varSetBelow (symEnvVars spec2.outSymEnv) spec2.nextVarId := by
      intro v hv
      rcases ok2.envVars v hv with h | h
      · exact lt_of_lt_of_le (henv1 v h) ok2.vars.mono
      · exact hf2 v h
    have hb1 : ∀ m, Bit.var m ∈ spec1.bits → m < spec1.nextVarId := by
      intro m hm
      rcases ok1.vars.bits m hm with h | h
      · exact lt_of_lt_of_le (hbelow1 _ h) ok1.vars.mono
      · exact hf1 _ h
    have hb2 : ∀ m, Bit.var m ∈ spec2.bits → m < spec2.nextVarId := by
      intro m hm
      rcases ok2.vars.bits m hm with h | h
      · exact lt_of_lt_of_le (henv1 _ h) ok2.vars.mono
      · exact hf2 _ h
    have s1 := ok1.step ms env v1 hbelow1 hv1
    have s2 := (ok2.step ms env v2 henv1 hv2).frame (fun a => bitsMatch a spec1.bits v1)
      (stableBelow_bitsMatch _ _ _ hb1)
    -- the bits of the result, for given bits of the operands
    have s3 := StepOk.exists (ι := List Bool × List Bool)
      (P := fun bs => bitsToNat bs.1 = v1.val ∧ bitsToNat bs.2 = v2.val ∧
        bs.1.length = n ∧ bs.2.length = n)
      (fun bs _ => (hauxS' ms bs.1 bs.2
        (fun m hm => lt_of_lt_of_le (hb1 m ((mem_pad_bits _ _ _).mp hm)) ok2.vars.mono)
        (fun m hm => hb2 m ((mem_pad_bits _ _ _).mp hm))).frame
        (fun a => EnvMatches a spec2.outSymEnv env ∧ n ≤ c.k)
        ((EnvMatches_stableBelow _ _ env henv2).and (fun _ _ _ _ h => h)))
    have s3' : StepOk gconf ms spec2.nextVarId f
        (fun a => (EnvMatches a spec2.outSymEnv env ∧ bitsMatch a spec2.bits v2) ∧
          bitsMatch a spec1.bits v1)
        (fun a => EnvMatches a spec2.outSymEnv env ∧
          resultBits ltP outBits (evalOp v1 v2) a) := by
      refine s3.imp ?_ ?_
      · rintro a ⟨⟨ha, hk2, bs2, h5, h6⟩, hk1, bs1, h3, h4⟩
        have hl1 := h3.length_eq
        have hl2 := h5.length_eq
        refine ⟨(bs1 ++ List.replicate (n - spec1.bits.length) false,
          bs2 ++ List.replicate (n - spec2.bits.length) false), ⟨?_, ?_, ?_, ?_⟩,
          ⟨pad_bits_matches a n _ _ h3, pad_bits_matches a n _ _ h5⟩, ha, hn ▸ max_le hk1 hk2⟩
        · rw [bitsToNat_append_replicate, h4]
        · rw [bitsToNat_append_replicate, h6]
        · simp only [List.length_append, List.length_replicate]; omega
        · simp only [List.length_append, List.length_replicate]; omega
      · rintro a ⟨⟨bs1, bs2⟩, ⟨h3, h4, h5, h6⟩, h7, ha, hk⟩
        simp only at h3 h4 h5 h6 h7
        refine ⟨ha, by rw [hauxL]; exact hk, _, h7, hval v1 v2 _ (fun i => ?_)⟩
        rw [testBit_zipWith op bs1 bs2 (by rw [h5, h6]), h3, h4]
        split
        · rfl
        · rename_i hi
          have h8 : v1.val.testBit i = false := by
            rw [← h3, bitsToNat_testBit, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega)]; rfl
          have h9 : v2.val.testBit i = false := by
            rw [← h4, bitsToNat_testBit, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega)]; rfl
          rw [h8, h9, hop]
    exact s1.trans (s2.trans s3' ok2.vars.mono hf2) ok1.vars.mono hf1

/-- The facts that are needed for the assignment command, without any assumption. -/
theorem seExprBinBitwise_facts {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (symEnv : SymEnv c) (e1 e2 : SimpleExpr c) (f_calc : f_bin_calc_t c) (ltP : Bool)
    (op : Bool → Bool → Bool) (hcalc : CalcOk gconf f_calc op) (espec : ExprSpec c)
    (heq : seExprBinBitwise gconf sconf symEnv e1 e2 f_calc ltP = Except.ok espec) :
    (∀ id, espec.outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow espec.f badName := by
  simp only [seExprBinBitwise] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec1 =>
  rw [h1] at heq
  simp only at heq
  cases h2 : binexpn gconf { sconf with nextVarId := spec1.nextVarId } spec1.outSymEnv e2 with
  | error msg => rw [h2] at heq; simp at heq
  | ok spec2 =>
  rw [h2] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e1 spec1 h1
  have ok2 := binexpn_ok gconf _ spec1.outSymEnv e2 spec2 h2
  subst heq
  apply bitwiseResult_facts
  · intro id
    simp only [ok2.domain, ok1.domain]
  · intro badName
    exact FormulaNamesBelow_mkAnd _ _ _ (ok1.vars.names badName) (FormulaNamesBelow_mkAnd _ _ _
      (ok2.vars.names badName)
      ((seExprBinBitwise_aux_vars gconf f_calc op hcalc _ _ _).names badName))

/-- Correctness of any operation that is computed bit by bit. -/
theorem seExprBinBitwise_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (e1 e2 : SimpleExpr c)
    (f_calc : f_bin_calc_t c) (ltP : Bool)
    (op : Bool → Bool → Bool) (hcalc : CalcOk gconf f_calc op) (hop : op false false = false)
    (evalOp : FF c → FF c → FF c)
    (hval : ∀ (v1 v2 : FF c) (n : Nat),
      (∀ i, n.testBit i = op (v1.val.testBit i) (v2.val.testBit i)) →
      (n : FF c) = evalOp v1 v2 ∧ (ltP = true → n < c.p))
    (concrete : Env c → Except String (FF c))
    (hconcrete : ∀ env val, concrete env = Except.ok val ↔ ∃ v1 v2,
      evalSimpleExprToFFValue env e1 = Except.ok v1 ∧
      evalSimpleExprToFFValue env e2 = Except.ok v2 ∧ evalOp v1 v2 = val) :
    TranslatesExprCorrectly gconf sconf specs concrete
      (fun symEnv => seExprBinBitwise gconf sconf symEnv e1 e2 f_calc ltP) := by
  intro symEnv hbelow espec heq
  obtain ⟨spec, h1, h2, h3, _, h4, h5⟩ := seExprBinBitwise_ok gconf sconf symEnv e1 e2 f_calc ltP op
    hcalc hop evalOp hval espec heq
  refine bitwiseResult_correct gconf specs sconf symEnv spec ltP concrete hbelow h2 h3 ?_ ?_
    espec h1
  · intro env val hv
    obtain ⟨v1, v2, hv1, hv2, hv3⟩ := (hconcrete env val).mp hv
    rw [← hv3]
    exact h5 _ env v1 v2 hbelow hv1 hv2
  · intro env a ha
    obtain ⟨v1, v2, hv1, hv2⟩ := h4 hbelow env a ha
    exact ⟨_, (hconcrete env _).mpr ⟨v1, v2, hv1, hv2, rfl⟩⟩

-- ---------------------------------------------------------------------------
-- Operations on one operand
-- ---------------------------------------------------------------------------

theorem seExprMonoBitwise_facts {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (symEnv : SymEnv c) (e : SimpleExpr c) (f_calc : f_mono_calc_t c) (op : Bool → Bool → Bool)
    (hcalc : CalcOk gconf (fun g s b _ => f_calc g s b) op) (espec : ExprSpec c)
    (heq : seExprMonoBitwise gconf sconf symEnv e f_calc = Except.ok espec) :
    (∀ id, espec.outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow espec.f badName := by
  simp only [seExprMonoBitwise, seExprMonoBitwise_aux_eq] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec1 =>
  rw [h1] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e spec1 h1
  subst heq
  apply bitwiseResult_facts
  · intro id
    simp only [ok1.domain]
  · intro badName
    exact FormulaNamesBelow_mkAnd _ _ _ (ok1.vars.names badName)
      ((seExprBinBitwise_aux_vars gconf _ op hcalc _ _ _).names badName)

/-- Correctness of any operation on one operand that is computed bit by bit, on all `c.k` bits. -/
theorem seExprMonoBitwise_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (e : SimpleExpr c)
    (f_calc : f_mono_calc_t c) (op : Bool → Bool)
    (hcalc : CalcOk gconf (fun g s b _ => f_calc g s b) (fun x _ => op x))
    (evalOp : FF c → FF c)
    (hval : ∀ (v : FF c) (n : Nat),
      (∀ i, n.testBit i = if i < c.k then op (v.val.testBit i) else false) →
      (n : FF c) = evalOp v)
    (concrete : Env c → Except String (FF c))
    (hconcrete : ∀ env val, concrete env = Except.ok val ↔ ∃ v,
      evalSimpleExprToFFValue env e = Except.ok v ∧ evalOp v = val) :
    TranslatesExprCorrectly gconf sconf specs concrete
      (fun symEnv => seExprMonoBitwise gconf sconf symEnv e f_calc) := by
  intro symEnv hbelow espec heq
  simp only [seExprMonoBitwise, seExprMonoBitwise_aux_eq] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec1 =>
  rw [h1] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e spec1 h1
  simp only at ok1
  have hauxV := seExprBinBitwise_aux_vars gconf _ _ hcalc (pad_bits c.k spec1.bits)
    (pad_bits c.k spec1.bits) { sconf with nextVarId := spec1.nextVarId }
  have hauxS := fun ms bs1 bs2 => seExprBinBitwise_aux_step gconf ms _ _ hcalc
    (pad_bits c.k spec1.bits) (pad_bits c.k spec1.bits) bs1 bs2
    { sconf with nextVarId := spec1.nextVarId }
  have hauxL := length_seExprBinBitwise_aux gconf (fun g s b _ => f_calc g s b)
    (pad_bits c.k spec1.bits) (pad_bits c.k spec1.bits)
    { sconf with nextVarId := spec1.nextVarId } rfl
  generalize seExprBinBitwise_aux gconf { sconf with nextVarId := spec1.nextVarId }
    (pad_bits c.k spec1.bits) (pad_bits c.k spec1.bits) (fun g s b _ => f_calc g s b) = r
    at heq hauxV hauxL hauxS
  obtain ⟨outBits, nextVarId, f⟩ := r
  simp only at heq hauxV hauxL hauxS
  have hbelow1 : varSetBelow (symEnvVars symEnv) (sconf.nextVarId + 1) :=
    fun v hv => Nat.lt_succ_of_lt (hbelow v hv)
  have hf1 := ok1.vars.below hbelow1
  have henv1 : varSetBelow (symEnvVars spec1.outSymEnv) spec1.nextVarId := by
    intro v hv
    rcases ok1.envVars v hv with h | h
    · exact lt_of_lt_of_le (hbelow1 v h) ok1.vars.mono
    · exact hf1 v h
  have hb1 : ∀ m, Bit.var m ∈ spec1.bits → m < spec1.nextVarId := by
    intro m hm
    rcases ok1.vars.bits m hm with h | h
    · exact lt_of_lt_of_le (hbelow1 _ h) ok1.vars.mono
    · exact hf1 _ h
  refine bitwiseResult_correct gconf specs sconf symEnv _ false concrete hbelow ?_ ?_ ?_ ?_
    espec heq
  · refine StepVars.trans (J := fun v => v ∈ symEnvVars symEnv ∨ v ∈ formulaVars spec1.f)
      (bits2 := outBits) ok1.vars (hauxV.imp ?_) (fun v h => h) (fun m hm => Or.inr hm)
    rintro v (⟨m, h3, h4⟩ | ⟨m, h3, h4⟩) <;>
      exact h3 ▸ ok1.vars.bits m ((mem_pad_bits _ _ _).mp h4)
  · intro v hv
    simp only [mem_formulaVars_mkAnd]
    exact (ok1.envVars v hv).imp_right Or.inl
  · intro env val hv
    obtain ⟨v, hv1, hv2⟩ := (hconcrete env val).mp hv
    have s1 := ok1.step (macrosOf specs) env v hbelow1 hv1
    have s2 := StepOk.exists (ι := List Bool)
      (P := fun bs => bitsToNat bs = v.val ∧ bs.length = c.k)
      (fun bs _ => (hauxS (macrosOf specs) bs bs
        (fun m hm => hb1 m ((mem_pad_bits _ _ _).mp hm))
        (fun m hm => hb1 m ((mem_pad_bits _ _ _).mp hm))).frame
        (fun a => EnvMatches a spec1.outSymEnv env ∧ spec1.bits.length ≤ c.k)
        ((EnvMatches_stableBelow _ _ env henv1).and (fun _ _ _ _ h => h)))
    refine s1.trans (s2.imp ?_ ?_) ok1.vars.mono hf1
    · rintro a ⟨ha, hk, bs, h3, h4⟩
      have hl := h3.length_eq
      refine ⟨bs ++ List.replicate (c.k - spec1.bits.length) false, ⟨?_, ?_⟩,
        ⟨pad_bits_matches a _ _ _ h3, pad_bits_matches a _ _ _ h3⟩, ha, hk⟩
      · rw [bitsToNat_append_replicate, h4]
      · simp only [List.length_append, List.length_replicate]; omega
    · rintro a ⟨bs, ⟨h3, h4⟩, h5, ha, hk⟩
      refine ⟨ha, by rw [hauxL, length_pad_bits _ _ hk], _, h5, ?_, fun h => absurd h (by simp)⟩
      rw [← hv2]
      apply hval
      intro i
      rw [testBit_zipWith _ bs bs rfl, h3, h4]
  · intro env a ha
    obtain ⟨v, hv⟩ := ok1.defined env a ha
    exact ⟨_, (hconcrete env _).mpr ⟨v, hv, rfl⟩⟩

-- ---------------------------------------------------------------------------
-- The values of the operations
-- ---------------------------------------------------------------------------

theorem toNat_ofNat_val {c : ZKConfig} (v : FF c) : (BitVec.ofNat c.k v.val).toNat = v.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (val_lt_two_pow v)]

theorem evalAnd_testBit {c : ZKConfig} (v1 v2 : FF c) (n : Nat)
    (h : ∀ i, n.testBit i = (v1.val.testBit i && v2.val.testBit i)) :
    (n : FF c) = evalAnd v1 v2 ∧ (true = true → n < c.p) := by
  have hn : n = v1.val &&& v2.val :=
    Nat.eq_of_testBit_eq (fun i => by rw [h, Nat.testBit_and])
  constructor
  · simp only [evalAnd, BitVec.toNat_and, toNat_ofNat_val, hn]
  · intro _
    rw [hn]
    exact lt_of_le_of_lt Nat.and_le_left (ZMod.val_lt v1)

theorem evalOr_testBit {c : ZKConfig} (v1 v2 : FF c) (n : Nat)
    (h : ∀ i, n.testBit i = (v1.val.testBit i || v2.val.testBit i)) :
    (n : FF c) = evalOr v1 v2 ∧ (false = true → n < c.p) := by
  have hn : n = v1.val ||| v2.val :=
    Nat.eq_of_testBit_eq (fun i => by rw [h, Nat.testBit_or])
  exact ⟨by simp only [evalOr, BitVec.toNat_or, toNat_ofNat_val, hn], fun h => absurd h (by simp)⟩

theorem evalXor_testBit {c : ZKConfig} (v1 v2 : FF c) (n : Nat)
    (h : ∀ i, n.testBit i = xor (v1.val.testBit i) (v2.val.testBit i)) :
    (n : FF c) = evalXor v1 v2 ∧ (false = true → n < c.p) := by
  have hn : n = v1.val ^^^ v2.val :=
    Nat.eq_of_testBit_eq (fun i => by rw [h, Nat.testBit_xor])
  exact ⟨by simp only [evalXor, BitVec.toNat_xor, toNat_ofNat_val, hn], fun h => absurd h (by simp)⟩

theorem evalNot_testBit {c : ZKConfig} (v : FF c) (n : Nat)
    (h : ∀ i, n.testBit i = if i < c.k then !(v.val.testBit i) else false) :
    (n : FF c) = evalNot v := by
  have hn : n = 2 ^ c.k - (v.val + 1) :=
    Nat.eq_of_testBit_eq (fun i => by
      rw [h, Nat.testBit_two_pow_sub_succ (val_lt_two_pow v)]
      by_cases hi : i < c.k <;> simp [hi])
  have h1 : BitVec.not (BitVec.ofNat c.k v.val) = ~~~(BitVec.ofNat c.k v.val) := rfl
  simp only [evalNot, h1, BitVec.toNat_not, toNat_ofNat_val, hn]
  congr 1
  omega

/-- When the evaluation of an operator on two operands succeeds, for those that never fail. -/
theorem evalExpr_bop_ok_iff {c : ZKConfig} (op : BinOp) (evalOp : FF c → FF c → FF c)
    (e1 e2 : SimpleExpr c)
    (h : ∀ env v1 v2, evalSimpleExprToFFValue env e1 = Except.ok v1 →
      evalSimpleExprToFFValue env e2 = Except.ok v2 →
      Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env (Expr.bop op e1 e2) =
        Except.ok (evalOp v1 v2)) (env : Env c) (val : FF c) :
    Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env (Expr.bop op e1 e2) = Except.ok val ↔
      ∃ v1 v2, evalSimpleExprToFFValue env e1 = Except.ok v1 ∧
        evalSimpleExprToFFValue env e2 = Except.ok v2 ∧ evalOp v1 v2 = val := by
  constructor
  · intro hv
    cases h1 : evalSimpleExprToFFValue env e1 with
    | error msg => simp [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1] at hv
    | ok v1 =>
        cases h2 : evalSimpleExprToFFValue env e2 with
        | error msg => simp [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2] at hv
        | ok v2 =>
            rw [h env v1 v2 h1 h2] at hv
            injection hv with hv
            exact ⟨v1, v2, rfl, rfl, hv⟩
  · rintro ⟨v1, v2, h1, h2, h3⟩
    rw [h env v1 v2 h1 h2, h3]

theorem seExprBitwiseAND_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.and e1 e2))
      (fun symEnv => seExprBitwiseAND md gconf sconf symEnv specs e1 e2) := by
  simp only [seExprBitwiseAND]
  exact seExprBinBitwise_correct gconf specs sconf e1 e2 calc_and true _ (calc_and_ok gconf) rfl
    evalAnd evalAnd_testBit _
    (evalExpr_bop_ok_iff BinOp.and evalAnd e1 e2 (fun env v1 v2 h1 h2 => by
      simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2]))

theorem seExprBitwiseOR_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.or e1 e2))
      (fun symEnv => seExprBitwiseOR md gconf sconf symEnv specs e1 e2) := by
  simp only [seExprBitwiseOR]
  exact seExprBinBitwise_correct gconf specs sconf e1 e2 calc_or false _ (calc_or_ok gconf) rfl
    evalOr evalOr_testBit _
    (evalExpr_bop_ok_iff BinOp.or evalOr e1 e2 (fun env v1 v2 h1 h2 => by
      simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2]))

theorem seExprBitwiseXOR_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.xor e1 e2))
      (fun symEnv => seExprBitwiseXOR md gconf sconf symEnv specs e1 e2) := by
  simp only [seExprBitwiseXOR]
  exact seExprBinBitwise_correct gconf specs sconf e1 e2 calc_xor false _ (calc_xor_ok gconf) rfl
    evalXor evalXor_testBit _
    (evalExpr_bop_ok_iff BinOp.xor evalXor e1 e2 (fun env v1 v2 h1 h2 => by
      simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2]))

theorem seExprBitwiseNOT_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env (Expr.uop UnOp.not e1))
      (fun symEnv => seExprBitwiseNOT md gconf sconf symEnv specs e1) := by
  simp only [seExprBitwiseNOT]
  refine seExprMonoBitwise_correct gconf specs sconf e1 calc_not (fun x => !x) (calc_not_ok gconf)
    evalNot evalNot_testBit _ ?_
  intro env val
  simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr]
  cases h1 : evalSimpleExprToFFValue env e1 <;> simp

-- ---------------------------------------------------------------------------
-- Shifts by a constant
-- ---------------------------------------------------------------------------

/-- `f_shift` moves the bits as `shiftB` does, for any type of bits. -/
structure ShiftOk (c : ZKConfig) (f_shift : Bits → Bits) (shiftB : List Bool → List Bool) :
    Prop where
  length : ∀ bits, bits.length ≤ c.k → (f_shift bits).length ≤ c.k
  vars : ∀ bits m, Bit.var m ∈ f_shift bits → Bit.var m ∈ bits
  matches_ : ∀ (a : Assignment c) bits bs, List.Forall₂ (bitMatches a) bits bs →
    List.Forall₂ (bitMatches a) (f_shift bits) (shiftB bs)

theorem forall₂_replicate_false {c : ZKConfig} (a : Assignment c) (n : Nat) :
    List.Forall₂ (bitMatches a) (List.replicate n (Bit.const false))
      (List.replicate n false) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons rfl ih

theorem shl_bits_ok (c : ZKConfig) (n : Nat) :
    ShiftOk c (shl_bits c n)
      (fun bs => List.replicate (min n c.k) false ++ bs.take (c.k - n)) where
  length bits _ := by
    simp only [shl_bits, List.length_append, List.length_replicate, List.length_take]; omega
  vars bits m hm := by
    simp only [shl_bits, List.mem_append, List.mem_replicate, reduceCtorEq, and_false,
      false_or] at hm
    exact List.mem_of_mem_take hm
  matches_ a bits bs h := List.rel_append (forall₂_replicate_false a _) (List.forall₂_take _ h)

theorem shr_bits_ok {c : ZKConfig} (n : Nat) :
    ShiftOk c (shr_bits n) (fun bs => bs.drop n) where
  length bits h := by simp only [shr_bits, List.length_drop]; omega
  vars bits m hm := List.mem_of_mem_drop hm
  matches_ a bits bs h := List.forall₂_drop _ h

/-- The test in `evalShl` for large shift amounts does not change its value. -/
theorem evalShl_eq {c : ZKConfig} (v v2 : FF c) :
    evalShl v v2 = (((BitVec.ofNat c.k v.val) <<< v2.val).toNat : FF c) := by
  unfold evalShl
  split
  · rename_i h
    rw [BitVec.shiftLeft_eq_zero h]
    simp
  · rfl

theorem evalShl_bits {c : ZKConfig} (v v2 : FF c) (bs : List Bool) (h : bitsToNat bs = v.val) :
    (bitsToNat (List.replicate (min v2.val c.k) false ++ bs.take (c.k - v2.val)) : FF c) =
      evalShl v v2 ∧ (false = true →
      bitsToNat (List.replicate (min v2.val c.k) false ++ bs.take (c.k - v2.val)) < c.p) := by
  refine ⟨?_, fun h => absurd h (by simp)⟩
  simp only [evalShl_eq, BitVec.toNat_shiftLeft, toNat_ofNat_val]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, ← h, bitsToNat_testBit, bitsToNat_testBit]
  simp only [List.getD_eq_getElem?_getD]
  generalize v2.val = n
  by_cases h1 : i < c.k
  · by_cases h2 : i < n
    · have h3 : ¬ n ≤ i := by omega
      rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
      simp [List.getElem?_replicate, h1, h2, h3]
    · have h3 : min n c.k = n := by omega
      rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega),
        List.getElem?_take_of_lt (by simp only [List.length_replicate]; omega)]
      have h4 : n ≤ i := by omega
      simp [h1, h3, h4]
  · rw [List.getElem?_eq_none]
    · simp [h1]
    · simp only [List.length_append, List.length_replicate, List.length_take]; omega

theorem evalShr_bits {c : ZKConfig} (v v2 : FF c) (bs : List Bool) (h : bitsToNat bs = v.val) :
    (bitsToNat (bs.drop v2.val) : FF c) = evalShr v v2 ∧
      (true = true → bitsToNat (bs.drop v2.val) < c.p) := by
  have hn : bitsToNat (bs.drop v2.val) = v.val >>> v2.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, ← h, bitsToNat_testBit, bitsToNat_testBit]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  constructor
  · simp only [evalShr, BitVec.toNat_ushiftRight, toNat_ofNat_val, hn]
  · intro _
    rw [hn]
    exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (ZMod.val_lt v)

theorem seExprBitwiseConstShift_facts {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (symEnv : SymEnv c) (e1 : SimpleExpr c) (f_shift : Bits → Bits)
    (ltP : Bool) (espec : ExprSpec c)
    (heq : seExprBitwiseConstShift gconf sconf symEnv e1 f_shift ltP = Except.ok espec) :
    (∀ id, espec.outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow espec.f badName := by
  simp only [seExprBitwiseConstShift] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec =>
  rw [h1] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e1 spec h1
  subst heq
  exact bitwiseResult_facts _ _ _ _ _ ok1.domain ok1.vars.names

/-- Correctness of the shifts by a constant `v2`, which is the value of `e2`. The conclusion is that
    of `TranslatesExprCorrectly`, for a symbolic environment in which `e2` is a constant. -/
theorem seExprBitwiseConstShift_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (symEnv : SymEnv c)
    (e1 e2 : SimpleExpr c) (v2 : FF c)
    (h2 : tryEvalSimpleExprToFFValue symEnv e2 = Except.ok v2)
    (f_shift : Bits → Bits) (ltP : Bool) (shiftB : List Bool → List Bool)
    (hshift : ShiftOk c f_shift shiftB) (evalOp : FF c → FF c → FF c)
    (hval : ∀ (v : FF c) (bs : List Bool), bitsToNat bs = v.val →
      (bitsToNat (shiftB bs) : FF c) = evalOp v v2 ∧ (ltP = true → bitsToNat (shiftB bs) < c.p))
    (concrete : Env c → Except String (FF c))
    (hconcrete : ∀ env val, concrete env = Except.ok val ↔ ∃ v1 v2,
      evalSimpleExprToFFValue env e1 = Except.ok v1 ∧
      evalSimpleExprToFFValue env e2 = Except.ok v2 ∧ evalOp v1 v2 = val)
    (hbelow : varSetBelow (symEnvVars symEnv) sconf.nextVarId) (espec : ExprSpec c)
    (heq : seExprBitwiseConstShift gconf sconf symEnv e1 f_shift ltP = Except.ok espec) :
    sconf.nextVarId ≤ espec.nextVarId ∧
      (∀ v ∈ simpleValVars espec.result, v ∈ symEnvVars symEnv ∨ v ∈ exprSpecVars espec) ∧
      (∀ v ∈ exprSpecVars espec, v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v) ∧
      varSetBelow (exprSpecVars espec) espec.nextVarId ∧
      varSetBelow (symEnvVars espec.outSymEnv) espec.nextVarId ∧
      (∀ v ∈ symEnvVars espec.outSymEnv, v ∈ symEnvVars symEnv ∨ sconf.nextVarId ≤ varIndex v) ∧
      TranslatesExprCorrectly_soundness gconf specs symEnv espec concrete ∧
      TranslatesExprCorrectly_completeness gconf specs symEnv espec concrete := by
  simp only [seExprBitwiseConstShift] at heq
  cases h1 : binexpn gconf { sconf with nextVarId := sconf.nextVarId + 1 } symEnv e1 with
  | error msg => rw [h1] at heq; simp at heq
  | ok spec =>
  rw [h1] at heq
  simp only [Except.ok.injEq] at heq
  have ok1 := binexpn_ok gconf _ symEnv e1 spec h1
  simp only at ok1
  have hbelow1 : varSetBelow (symEnvVars symEnv) (sconf.nextVarId + 1) :=
    fun v hv => Nat.lt_succ_of_lt (hbelow v hv)
  refine bitwiseResult_correct gconf specs sconf symEnv { spec with bits := f_shift spec.bits } ltP
    concrete hbelow ?_ ok1.envVars ?_ ?_ espec heq
  · exact { ok1.vars with bits := fun m hm => ok1.vars.bits m (hshift.vars _ m hm) }
  · intro env val hv
    obtain ⟨v1, v2', hv1, hv2, hv3⟩ := (hconcrete env val).mp hv
    have hstep : ∀ a : Assignment c, EnvMatches a symEnv env →
        StepOk gconf (macrosOf specs) (sconf.nextVarId + 1) spec.f
          (fun a => EnvMatches a symEnv env)
          (fun a => EnvMatches a spec.outSymEnv env ∧
            resultBits ltP (f_shift spec.bits) val a) := by
      intro a ha
      have h3 := tryEvalSimpleExprToFFValue_correct symEnv e2 env a v2 ha h2
      rw [hv2] at h3
      injection h3 with h3
      subst h3
      refine (ok1.step (macrosOf specs) env v1 hbelow1 hv1).imp (fun _ h => h) ?_
      rintro a ⟨ha, hk, bs, h4, h5⟩
      obtain ⟨h6, h7⟩ := hval v1 bs h5
      exact ⟨ha, hshift.length _ hk, _, hshift.matches_ a _ _ h4, h6.trans hv3, h7⟩
    exact ⟨fun a ha => (hstep a ha).sound a ha, fun a ha => (hstep a ha).complete a ha⟩
  · intro env a ha
    obtain ⟨v1, hv1⟩ := ok1.defined env a ha
    exact ⟨_, (hconcrete env _).mpr
      ⟨v1, v2, hv1, tryEvalSimpleExprToFFValue_correct symEnv e2 env a v2 ha h2, rfl⟩⟩

theorem seExprBitwiseSHLNonConstShift_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.shl e1 e2))
      (fun symEnv => seExprBitwiseSHLNonConstShift gconf sconf symEnv e1 e2) := by
  sorry

theorem seExprBitwiseSHL_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.shl e1 e2))
      (fun symEnv => seExprBitwiseSHL md gconf sconf symEnv specs e1 e2) := by
  intro symEnv hbelow espec heq
  simp only [seExprBitwiseSHL] at heq
  cases h2 : tryEvalSimpleExprToFFValue symEnv e2 with
  | error msg =>
      rw [h2] at heq
      exact seExprBitwiseSHLNonConstShift_correct gconf specs sconf e1 e2 symEnv hbelow espec heq
  | ok v2 =>
      rw [h2] at heq
      exact seExprBitwiseConstShift_correct gconf specs sconf symEnv e1 e2 v2 h2 _ false _
        (shl_bits_ok c v2.val) evalShl (fun v bs => evalShl_bits v v2 bs) _
        (evalExpr_bop_ok_iff BinOp.shl evalShl e1 e2 (fun env v1 v2 h1 h2 => by
          simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2]))
        hbelow espec heq

/-- Mirror of `seExprBinBitwise_facts` -/
theorem seExprBitwiseSHL_facts {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
    (e1 e2 : SimpleExpr c) (espec : ExprSpec c)
    (heq : seExprBitwiseSHL md gconf sconf symEnv specs e1 e2 = Except.ok espec) :
    (∀ id, espec.outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow espec.f badName := by
  simp only [seExprBitwiseSHL] at heq
  split at heq
  · simp [seExprBitwiseSHLNonConstShift] at heq
  · exact seExprBitwiseConstShift_facts gconf sconf symEnv e1 _ _ espec heq

theorem seExprBitwiseSHRNonConstShift_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.shr e1 e2))
      (fun symEnv => seExprBitwiseSHRNonConstShift gconf sconf symEnv e1 e2) := by
  sorry

theorem seExprBitwiseSHR_correct {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD)
    (e1 e2 : SimpleExpr c) :
    TranslatesExprCorrectly gconf sconf specs
      (fun env => Corellzk2smt.Language.Core.Semantics.Basic.evalExpr env
        (Expr.bop BinOp.shr e1 e2))
      (fun symEnv => seExprBitwiseSHR md gconf sconf symEnv specs e1 e2) := by
  intro symEnv hbelow espec heq
  simp only [seExprBitwiseSHR] at heq
  cases h2 : tryEvalSimpleExprToFFValue symEnv e2 with
  | error msg =>
      rw [h2] at heq
      exact seExprBitwiseSHRNonConstShift_correct gconf specs sconf e1 e2 symEnv hbelow espec heq
  | ok v2 =>
      rw [h2] at heq
      exact seExprBitwiseConstShift_correct gconf specs sconf symEnv e1 e2 v2 h2 _ true _
        (shr_bits_ok v2.val) evalShr (fun v bs => evalShr_bits v v2 bs) _
        (evalExpr_bop_ok_iff BinOp.shr evalShr e1 e2 (fun env v1 v2 h1 h2 => by
          simp only [Corellzk2smt.Language.Core.Semantics.Basic.evalExpr, h1, h2]))
        hbelow espec heq

/-- Mirror of `seExprBinBitwise_facts` -/
theorem seExprBitwiseSHR_facts {c : ZKConfig} (gconf : GlobalConfig c)
    (specs : List (FuncSpec c)) (sconf : SymExecConfig c) (md : CmdMD) (symEnv : SymEnv c)
    (e1 e2 : SimpleExpr c) (espec : ExprSpec c)
    (heq : seExprBitwiseSHR md gconf sconf symEnv specs e1 e2 = Except.ok espec) :
    (∀ id, espec.outSymEnv.contains id = symEnv.contains id) ∧
      ∀ badName, FormulaNamesBelow espec.f badName := by
  simp only [seExprBitwiseSHR] at heq
  split at heq
  · simp [seExprBitwiseSHRNonConstShift] at heq
  · exact seExprBitwiseConstShift_facts gconf sconf symEnv e1 _ _ espec heq

end Corellzk2smt.SymExec.Correctness.BitwiseExprCorrectness
