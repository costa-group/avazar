import Corellzk2smt.Config
import Corellzk2smt.FFConstraints.Basic
import Corellzk2smt.FFConstraints.Satisfiability
import Corellzk2smt.SymExec.Basic
import Corellzk2smt.SymExec.BinaryExpansion
import Corellzk2smt.Language.Core.Semantics.Basic
import Corellzk2smt.FFConstraints.Lemmas

/-!
What it means for the binary representation stored with a variable (`FFVarWithBinRep.bits`,
`SymExec/Basic.lean`) to be correct: under the assignment, the stored bits are the bits of the
value of the variable. This is part of `simpleValMatches` (`Lemmas.lean`), so every step of the
symbolic execution can assume it for the bits it finds in the symbolic environment, and has to
prove it for the bits it stores there. The second part of the file is about `bool_ffterm`.
-/

namespace Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness

open Corellzk2smt.Config
open Corellzk2smt.FFConstraints.Basic
open Corellzk2smt.FFConstraints.Satisfiability
open Corellzk2smt.SymExec.Basic
open Corellzk2smt.SymExec.BinaryExpansion
open Corellzk2smt.Language.Core.Semantics.Basic
open Corellzk2smt.FFConstraints.Lemmas

/-- The number represented by a list of bits, the least significant bit is the first one. -/
def bitsToNat (bs : List Bool) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => b.toNat + 2 * bitsToNat rest

/-- A stored bit has the value `b` under an assignment. In particular, the value of a variable
    has to be 0 or 1. -/
def bitMatches {c : ZKConfig} (assignment : Assignment c) (bit : Bit) (b : Bool) : Prop :=
  match bit with
  | .const b' => b' = b
  | .var v    => assignment.ff v = if b then 1 else 0

/-- The stored bits are the bits of `v` under an assignment. The number they represent is `v`
    itself, not only equal to `v` modulo the prime, so there is only one possible value for each
    bit. The missing bits, up to `c.k`, are 0. -/
def bitsMatch {c : ZKConfig} (assignment : Assignment c) (bits : Bits) (v : FF c) : Prop :=
  bits.length ≤ c.k ∧
  ∃ bs : List Bool, List.Forall₂ (bitMatches assignment) bits bs ∧ bitsToNat bs = v.val

/-- `bitsMatch` for an optional binary representation, there is nothing to check if the bits have
    not been computed yet. -/
def optBitsMatch {c : ZKConfig} (assignment : Assignment c) (bits : Option Bits) (v : FF c) :
    Prop :=
  match bits with
  | none      => True
  | some bits => bitsMatch assignment bits v

/-- The term of a stored bit evaluates to the value of the bit. -/
theorem evalTerm_bitToTerm {c : ZKConfig} (gconf : GlobalConfig c) (assignment : Assignment c)
    (ms : List (FFMacro c)) (bit : Bit) (b : Bool) (h : bitMatches assignment bit b) :
    evalTerm gconf assignment bit.toTerm ms = Except.ok (if b then 1 else 0) := by
  cases bit with
  | const b' =>
      simp only [bitMatches] at h
      subst h
      cases b' <;> simp [Bit.toTerm, evalTerm]
  | var v =>
      simp only [bitMatches] at h
      simp only [Bit.toTerm, evalTerm, h]

/-- `bitsMatch` only depends on the values of the variables that appear in the bits. -/
theorem bitsMatch_congr {c : ZKConfig} (a a' : Assignment c) (bits : Bits) (v : FF c)
    (hagree : ∀ n, Bit.var n ∈ bits → a'.ff n = a.ff n)
    (h : bitsMatch a bits v) : bitsMatch a' bits v := by
  obtain ⟨hlen, bs, hbs, hval⟩ := h
  refine ⟨hlen, bs, ?_, hval⟩
  clear hlen hval
  induction hbs with
  | nil => exact List.Forall₂.nil
  | @cons bit b bits bs hd _tl ih =>
      refine List.Forall₂.cons ?_ (ih (fun n hn => hagree n (List.mem_cons_of_mem _ hn)))
      cases bit with
      | const b' => exact hd
      | var n =>
          simp only [bitMatches] at hd ⊢
          rw [hagree n (List.mem_cons_self ..), hd]

-- ---------------------------------------------------------------------------
-- `bool_ffterm` (`SymExec/BinaryExpansion.lean`) -- "this term's value is 0 or 1," under whichever
-- of the two encoding schemes (`.range`/`.mul`) `gconf.sym_exec.boolFFVarScm` selects. Proven once
-- here, generally, so every `seExprXXX_correct` that mints a fresh boolean-tagged var (starting
-- with `seExprEq`, and eventually every other `BoolExpr`/`BitwiseExpr` operator) can cite it
-- instead of re-deriving it per operator/per scheme.
-- ---------------------------------------------------------------------------

/-- Pure field-arithmetic core of the `.range` scheme: `0 ≤ toSigned x ≤ 1` holds exactly for the
    two field elements `0`/`1` themselves -- `x` in the "positive half" (`x.val < midpoint`) forces
    `x.val ≤ 1` (hence `x = 0` or `x = 1` by `.val` injectivity), while `x` in the "negative half"
    makes `toSigned x` itself negative, contradicting `0 ≤ toSigned x`. -/
theorem bool_ffterm_range_iff {c : ZKConfig} (x : FF c) :
    (toSigned (0 : FF c) ≤ toSigned x ∧ toSigned x ≤ toSigned (1 : FF c)) ↔ (x = 0 ∨ x = 1) := by
  have hmid2 : 2 ≤ c.midpoint := by
    have := c.midpoint_ok; have := c.p_prime.two_le; omega
  have h0val : (0 : FF c).val = 0 := ZMod.val_zero
  haveI : Fact (1 < c.p) := ⟨c.p_prime.one_lt⟩
  have h1val : (1 : FF c).val = 1 := ZMod.val_one c.p
  have h0signed : toSigned (0 : FF c) = 0 := by
    have hh : (0 : FF c).val < c.midpoint := by rw [h0val]; omega
    simp only [toSigned, hh, if_true]
    simp [h0val]
  have h1signed : toSigned (1 : FF c) = 1 := by
    have hh : (1 : FF c).val < c.midpoint := by rw [h1val]; omega
    simp only [toSigned, hh, if_true]
    simp [h1val]
  rw [h0signed, h1signed]
  by_cases hlt : x.val < c.midpoint
  · have hxsigned : toSigned x = (x.val : Int) := by
      simp only [toSigned, hlt, if_true]
    rw [hxsigned]
    constructor
    · rintro ⟨_, h1⟩
      have hxval1 : x.val ≤ 1 := by exact_mod_cast h1
      interval_cases hv : x.val
      · exact Or.inl ((ZMod.val_eq_zero x).mp hv)
      · exact Or.inr (ZMod.val_injective c.p (by rw [hv, h1val]))
    · rintro (rfl | rfl) <;> simp [h0val, h1val]
  · have hxsigned : toSigned x = (x.val : Int) - c.p := by
      simp only [toSigned, if_neg hlt]
    have hxlt : x.val < c.p := ZMod.val_lt x
    have hxge : c.midpoint ≤ x.val := by omega
    apply iff_of_false
    · rintro ⟨h0, _⟩
      rw [hxsigned] at h0
      have : (x.val : Int) < c.p := by exact_mod_cast hxlt
      omega
    · rintro (rfl | rfl)
      · rw [h0val] at hxge; omega
      · rw [h1val] at hxge; omega

/-- Pure field-arithmetic core of the `.mul` scheme: the classic boolean gadget `x*(1-x) = 0` holds
    exactly for `x = 0`/`x = 1` -- a field has no zero divisors, so the product vanishes only when
    one of its two factors does. -/
theorem bool_ffterm_mul_iff {c : ZKConfig} (x : FF c) :
    x * (1 - x) = 0 ↔ (x = 0 ∨ x = 1) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  · rintro (rfl | rfl) <;> ring

/-- `bool_ffterm gconf sconf (FFTerm.var n)` never rejects a variable -- the `.val`-only failure
    case (`SymExec/BinaryExpansion.lean`) can't trigger since `FFTerm.var n` never matches `.val`,
    so the wildcard branch always fires and always returns `Except.ok`. Every call site that mints
    a fresh var (as every `seExprXXX` does) can use this to discharge `bool_ffterm`'s error branch
    without inspecting the scheme itself. -/
theorem bool_ffterm_var_isOk {c : ZKConfig} (gconf : GlobalConfig c) (sconf : SymExecConfig c)
    (n : FFVar) : ∃ f, bool_ffterm gconf sconf (FFTerm.var n) = Except.ok f := by
  simp only [bool_ffterm]
  cases gconf.sym_exec.boolFFVarScm <;> exact ⟨_, rfl⟩

/-- `bool_ffterm gconf sconf (FFTerm.var n)`, whenever it succeeds with some `f`, is satisfied by
    `assignment` iff `n`'s value under `assignment` really is `0` or `1` -- regardless of which of
    the two encoding schemes `gconf` picks. This is the one fact every call site needs: it lets a
    proof construct/consume the boolean-tag conjunct purely in terms of the variable's value,
    without ever case-splitting on `gconf.sym_exec.boolFFVarScm` itself. -/
theorem evalFormula_bool_ffterm_var_iff {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (assignment : Assignment c) (ms : List (FFMacro c)) (n : FFVar)
    (f : FFFormula c) (hf : bool_ffterm gconf sconf (FFTerm.var n) = Except.ok f) :
    evalFormula gconf assignment f ms = Except.ok true ↔
      (assignment.ff n = 0 ∨ assignment.ff n = 1) := by
  cases hscm : gconf.sym_exec.boolFFVarScm with
  | range =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      have hrange : evalFormula gconf assignment (FFFormula.range (FFTerm.var n) 0 1) ms
            = Except.ok true ↔
          toSigned (0 : FF c) ≤ toSigned (assignment.ff n) ∧
            toSigned (assignment.ff n) ≤ toSigned (1 : FF c) := by
        simp only [evalFormula, evalTerm]
        by_cases h1 : toSigned (0 : FF c) ≤ toSigned (assignment.ff n) <;>
          by_cases h2 : toSigned (assignment.ff n) ≤ toSigned (1 : FF c) <;>
          simp [evalLe, h1, h2]
      rw [hrange]
      exact bool_ffterm_range_iff (assignment.ff n)
  | mul =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp only [evalFormula, evalTerm, Except.ok.injEq, beq_iff_eq]
      exact bool_ffterm_mul_iff (assignment.ff n)

/-- `bool_ffterm gconf sconf (FFTerm.var n)`, whenever it succeeds with some `f`, has `n` as its
    only FF-variable -- true under either scheme (`.range` mentions only the term it's given;
    `.mul`'s `x*(1-x)=0` mentions `x` twice but introduces nothing new). -/
theorem mem_ffVarsOfFormula_bool_ffterm_var {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (n : FFVar) (f : FFFormula c)
    (hf : bool_ffterm gconf sconf (FFTerm.var n) = Except.ok f) (v' : Var) :
    v' ∈ ffVarsOfFormula f ↔ Var.ffv n = v' := by
  cases hscm : gconf.sym_exec.boolFFVarScm with
  | range =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_insert, Std.TreeSet.mem_union_iff,
        Std.TreeSet.not_mem_emptyc, or_self]
  | mul =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [ffVarsOfFormula, ffVarsOfTerm, Std.TreeSet.mem_insert, Std.TreeSet.mem_union_iff,
        Std.TreeSet.not_mem_emptyc, or_self]

/-- `bool_ffterm gconf sconf (FFTerm.var n)`, whenever it succeeds with some `f`, never mentions a
    bool-typed variable -- it's built entirely out of FF-level arithmetic/comparison, under either
    scheme. -/
theorem not_mem_bVarsOfFormula_bool_ffterm_var {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (n : FFVar) (f : FFFormula c)
    (hf : bool_ffterm gconf sconf (FFTerm.var n) = Except.ok f) (v' : Var) :
    v' ∉ bVarsOfFormula f := by
  cases hscm : gconf.sym_exec.boolFFVarScm with
  | range =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [bVarsOfFormula, bVarsOfTerm, Std.TreeSet.mem_union_iff, Std.TreeSet.not_mem_emptyc]
  | mul =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [bVarsOfFormula, bVarsOfTerm, Std.TreeSet.mem_union_iff, Std.TreeSet.not_mem_emptyc]

/-- `bool_ffterm gconf sconf (FFTerm.var n)`, whenever it succeeds with some `f`, never calls any
    macro (under either scheme, it's built entirely out of local FF arithmetic/comparison) -- so
    it can never mention `badName`, whatever `badName` is. -/
theorem FormulaNamesBelow_bool_ffterm_var {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (n : FFVar) (f : FFFormula c)
    (hf : bool_ffterm gconf sconf (FFTerm.var n) = Except.ok f) (badName : String) :
    FormulaNamesBelow f badName := by
  cases hscm : gconf.sym_exec.boolFFVarScm with
  | range =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [FormulaNamesBelow, TermNamesBelow]
  | mul =>
      simp only [bool_ffterm, hscm] at hf
      injection hf with hf
      subst hf
      simp [FormulaNamesBelow, TermNamesBelow]

end Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness
