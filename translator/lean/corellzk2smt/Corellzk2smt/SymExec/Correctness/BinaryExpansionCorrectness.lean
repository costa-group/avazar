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

-- ---------------------------------------------------------------------------
-- Lists of bits and the numbers they represent
-- ---------------------------------------------------------------------------

theorem bitsToNat_testBit (bs : List Bool) (i : Nat) :
    (bitsToNat bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
      cases i with
      | zero => cases b <;> simp [bitsToNat, Nat.testBit_zero, Nat.add_mod]
      | succ i =>
          have hdiv : (b.toNat + 2 * bitsToNat rest) / 2 = bitsToNat rest := by
            cases b <;> simp <;> omega
          rw [bitsToNat, Nat.testBit_succ, hdiv, ih]
          simp

theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- The first `n` bits of `v` represent `v`, if it fits in `n` bits. -/
theorem bitsToNat_testBits (v n : Nat) (h : v < 2 ^ n) :
    bitsToNat ((List.range n).map v.testBit) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitsToNat_testBit]
  by_cases hi : i < n
  · simp [List.getD_eq_getElem?_getD, hi]
  · have : v < 2 ^ i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
    simp [List.getD_eq_getElem?_getD, hi, Nat.testBit_lt_two_pow this]

theorem bitsToNat_append_replicate (bs : List Bool) (n : Nat) :
    bitsToNat (bs ++ List.replicate n false) = bitsToNat bs := by
  induction bs with
  | nil =>
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [List.nil_append, bitsToNat] at ih
          simp [List.replicate_succ, bitsToNat, ih]
  | cons b rest ih => simp [bitsToNat, ih]

-- facts about the number of bits of the prime
theorem two_pow_pred_lt_p (c : ZKConfig) : 2 ^ (c.k - 1) < c.p := by
  have h := c.p_fits
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hgt := c.p_gt_two
  refine lt_of_le_of_ne h.1 (fun heq => ?_)
  rcases Nat.eq_zero_or_pos (c.k - 1) with h0 | h0
  · rw [h0] at heq; omega
  · have hdvd : 2 ∣ c.p := heq ▸ dvd_pow_self 2 (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two c.p_prime).mp hdvd
    omega

theorem p_lt_two_pow (c : ZKConfig) : c.p < 2 ^ c.k := by
  have h := c.p_fits
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem two_pow_k (c : ZKConfig) : 2 ^ c.k = 2 * 2 ^ (c.k - 1) := by
  have hk : c.k ≠ 0 := NeZero.ne c.k
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hn, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.pow_succ]; ring

theorem val_lt_two_pow {c : ZKConfig} (v : FF c) : v.val < 2 ^ c.k :=
  lt_trans (ZMod.val_lt v) (p_lt_two_pow c)

/-- The range `2^(k-1)..-1` contains exactly the values that need `k` bits. -/
theorem evalFormula_msb_range {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (x : FFVar) :
    evalFormula gconf a (FFFormula.range (FFTerm.var x) (2 ^ (c.k - 1)) (-1)) ms = Except.ok true ↔
      2 ^ (c.k - 1) ≤ (a.ff x).val := by
  have hp1 := two_pow_pred_lt_p c
  have hp2 := p_lt_two_pow c
  rw [two_pow_k] at hp2
  have hmid := c.midpoint_ok
  have hgt := c.p_gt_two
  have hlow : (2 ^ (c.k - 1) : FF c).val = 2 ^ (c.k - 1) := by
    have : ((2 ^ (c.k - 1) : ℕ) : FF c).val = 2 ^ (c.k - 1) := ZMod.val_cast_of_lt hp1
    simpa using this
  have hneg : (-1 : FF c).val = c.p - 1 := by
    haveI : Fact (1 < c.p) := ⟨c.p_prime.one_lt⟩
    rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one]
  have hx := ZMod.val_lt (a.ff x)
  have hlowS : toSigned (2 ^ (c.k - 1) : FF c) = ((2 ^ (c.k - 1) : ℕ) : Int) - c.p := by
    rw [toSigned, hlow, if_neg (by omega)]
  have hnegS : toSigned (-1 : FF c) = -1 := by
    rw [toSigned, hneg, if_neg (by omega)]; omega
  have hiff : evalFormula gconf a (FFFormula.range (FFTerm.var x) (2 ^ (c.k - 1)) (-1)) ms
      = Except.ok true ↔ toSigned (2 ^ (c.k - 1) : FF c) ≤ toSigned (a.ff x) ∧
        toSigned (a.ff x) ≤ toSigned (-1 : FF c) := by
    simp only [evalFormula, evalTerm]
    by_cases h1 : toSigned (2 ^ (c.k - 1) : FF c) ≤ toSigned (a.ff x) <;>
      by_cases h2 : toSigned (a.ff x) ≤ toSigned (-1 : FF c) <;>
      simp [evalLe, h1, h2]
  rw [hiff, hlowS, hnegS, toSigned]
  generalize 2 ^ (c.k - 1) = m at *
  split <;> omega

/-- If `x` is the sum of `k` bits modulo `p`, and `x` is at least `2^(k-1)` when the most
    significant bit is 1, then the bits are those of `x`. -/
theorem bitsToNat_eq_val {c : ZKConfig} (bs : List Bool) (x : FF c) (hlen : bs.length = c.k)
    (hsum : x = (bitsToNat bs : FF c))
    (hmsb : bs.getD (c.k - 1) false = true → 2 ^ (c.k - 1) ≤ x.val) : bitsToNat bs = x.val := by
  have hlt := bitsToNat_lt bs
  rw [hlen, two_pow_k] at hlt
  have hp1 := two_pow_pred_lt_p c
  have hval : x.val = bitsToNat bs % c.p := by rw [hsum, ZMod.val_natCast]
  by_cases hp : bitsToNat bs < c.p
  · rw [hval, Nat.mod_eq_of_lt hp]
  · exfalso
    have hbit : bs.getD (c.k - 1) false = true := by
      rw [← bitsToNat_testBit]
      by_contra hcon
      have h0 : (bitsToNat bs).testBit (c.k - 1) = false := by simpa using hcon
      have : bitsToNat bs < 2 ^ (c.k - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with heq | hlt2
        · rw [← heq]; exact h0
        · rw [bitsToNat_testBit]
          have : bs.length ≤ i := by omega
          simp [List.getD_eq_getElem?_getD, this]
      omega
    have h1 := hmsb hbit
    have h2 : bitsToNat bs % c.p = bitsToNat bs - c.p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

-- ---------------------------------------------------------------------------
-- `to_sum`: the term is the number represented by the bits
-- ---------------------------------------------------------------------------

theorem evalTerm_mkAdd {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (t1 t2 : FFTerm c) (x1 x2 : FF c)
    (h1 : evalTerm gconf a t1 ms = Except.ok x1) (h2 : evalTerm gconf a t2 ms = Except.ok x2) :
    evalTerm gconf a (mkAdd t1 t2) ms = Except.ok (x1 + x2) := by
  unfold mkAdd
  split
  · split
    · rename_i h0
      simp only [evalTerm, Except.ok.injEq] at h1
      rw [h2, ← h1, h0, zero_add]
    · simp only [evalTerm] at h1 ⊢
      simp only [h2, Except.ok.injEq] at h1 ⊢
      rw [h1]
  · simp only [evalTerm, h1, h2]

theorem evalTerm_add_var_bits {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (bits : Bits) (bs : List Bool)
    (h : List.Forall₂ (bitMatches a) bits bs) :
    ∀ (acc : FFTerm c) (pow : Nat) (x : FF c), evalTerm gconf a acc ms = Except.ok x →
      ∃ r, evalTerm gconf a (add_var_bits acc pow bits) ms = Except.ok r ∧
        r + (const_bits_sum pow bits : FF c) = x + ((2 ^ pow * bitsToNat bs : ℕ) : FF c) := by
  induction h with
  | nil => intro acc pow x hx; exact ⟨x, hx, by simp [const_bits_sum, bitsToNat]⟩
  | @cons bit b bits bs hd _tl ih =>
      intro acc pow x hx
      cases bit with
      | const b' =>
          simp only [bitMatches] at hd
          subst hd
          obtain ⟨r, hr, heq⟩ := ih acc (pow + 1) x hx
          refine ⟨r, hr, ?_⟩
          cases b' <;>
            simp only [const_bits_sum, bitsToNat, Bool.toNat_true, Bool.toNat_false] <;>
            push_cast at heq ⊢ <;> linear_combination heq
      | var v =>
          simp only [bitMatches] at hd
          simp only [add_var_bits]
          have hbit : evalTerm gconf a (if pow = 0 then FFTerm.var v
              else FFTerm.mul (FFTerm.var v) (FFTerm.val (2 ^ pow))) ms
              = Except.ok ((b.toNat : FF c) * 2 ^ pow) := by
            split
            · rename_i h0; cases b <;> simp [evalTerm, hd, h0]
            · cases b <;> simp [evalTerm, hd]
          generalize (if pow = 0 then FFTerm.var v
              else FFTerm.mul (FFTerm.var v) (FFTerm.val ((2 : FF c) ^ pow))) = bitTerm at hbit ⊢
          have hacc := evalTerm_mkAdd gconf a ms acc bitTerm _ _ hx hbit
          obtain ⟨r, hr, heq⟩ := ih _ (pow + 1) _ hacc
          refine ⟨r, hr, ?_⟩
          simp only [const_bits_sum, bitsToNat]
          push_cast at heq ⊢
          linear_combination heq

theorem evalFormula_to_sum {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (bits : Bits) (bs : List Bool) (x : FFVar)
    (h : List.Forall₂ (bitMatches a) bits bs) :
    evalFormula gconf a (to_sum bits (FFTerm.var x)) ms = Except.ok true ↔
      a.ff x = (bitsToNat bs : FF c) := by
  obtain ⟨r, hr, heq⟩ := evalTerm_add_var_bits gconf a ms bits bs h
    (FFTerm.val (const_bits_sum 0 bits)) 0 (const_bits_sum 0 bits) (by simp only [evalTerm])
  have hr' : r = (bitsToNat bs : FF c) := by
    push_cast at heq; linear_combination heq
  simp [to_sum, evalFormula, evalTerm, hr, hr']

-- ---------------------------------------------------------------------------
-- The variables of a formula, and the macros that it calls
-- ---------------------------------------------------------------------------

theorem not_mem_emptyVarSet (v : Var) : v ∉ emptyVarSet := Std.TreeSet.not_mem_emptyc

theorem mem_singletonVarSet (v w : Var) : v ∈ emptyVarSet.insert w ↔ v = w := by
  rw [Std.TreeSet.mem_insert]
  constructor
  · rintro (h | h)
    · exact (Std.LawfulEqCmp.eq_of_compare h).symm
    · exact absurd h (not_mem_emptyVarSet v)
  · rintro rfl; exact Or.inl Std.ReflCmp.compare_self

/-- All the variables of a formula. -/
def formulaVars {c : ZKConfig} (f : FFFormula c) : VarSet := ffVarsOfFormula f ∪ bVarsOfFormula f

theorem mem_formulaVars_mkAnd {c : ZKConfig} (f g : FFFormula c) (v : Var) :
    v ∈ formulaVars (mkAnd f g) ↔ v ∈ formulaVars f ∨ v ∈ formulaVars g := by
  unfold mkAnd
  split <;> simp only [formulaVars, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
    not_mem_emptyVarSet] <;> tauto

theorem evalFormula_mkAnd {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (f g : FFFormula c) :
    evalFormula gconf a (mkAnd f g) ms = Except.ok true ↔
      evalFormula gconf a f ms = Except.ok true ∧ evalFormula gconf a g ms = Except.ok true := by
  unfold mkAnd
  split
  · simp [evalFormula]
  · simp [evalFormula]
  · simp only [evalFormula]
    cases evalFormula gconf a f ms <;> cases evalFormula gconf a g ms <;> simp

theorem FormulaNamesBelow_mkAnd {c : ZKConfig} (f g : FFFormula c) (badName : String)
    (hf : FormulaNamesBelow f badName) (hg : FormulaNamesBelow g badName) :
    FormulaNamesBelow (mkAnd f g) badName := by
  unfold mkAnd
  split <;> first | exact hg | exact hf | exact ⟨hf, hg⟩

theorem bool_ffterm_eq_bool_ffvar {c : ZKConfig} (gconf : GlobalConfig c)
    (sconf : SymExecConfig c) (n : FFVar) :
    bool_ffterm gconf sconf (FFTerm.var n) = Except.ok (bool_ffvar gconf n) := by
  simp only [bool_ffterm, bool_ffvar]
  cases gconf.sym_exec.boolFFVarScm <;> rfl

theorem evalFormula_bool_ffvar {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (n : FFVar) :
    evalFormula gconf a (bool_ffvar gconf n) ms = Except.ok true ↔ (a.ff n = 0 ∨ a.ff n = 1) :=
  evalFormula_bool_ffterm_var_iff gconf default a ms n _ (bool_ffterm_eq_bool_ffvar gconf default n)

theorem mem_formulaVars_bool_ffvar {c : ZKConfig} (gconf : GlobalConfig c) (n : FFVar) (v : Var) :
    v ∈ formulaVars (bool_ffvar gconf n) ↔ v = Var.ffv n := by
  have h := bool_ffterm_eq_bool_ffvar gconf default n
  have h1 := mem_ffVarsOfFormula_bool_ffterm_var gconf default n _ h v
  have h2 := not_mem_bVarsOfFormula_bool_ffterm_var gconf default n _ h v
  simp only [formulaVars, Std.TreeSet.mem_union_iff, h1, h2, or_false, eq_comm]

theorem mem_ffVarsOfTerm_mkAdd {c : ZKConfig} (t1 t2 : FFTerm c) (v : Var) :
    v ∈ ffVarsOfTerm (mkAdd t1 t2) ↔ v ∈ ffVarsOfTerm t1 ∨ v ∈ ffVarsOfTerm t2 := by
  unfold mkAdd
  split
  · split <;> simp only [ffVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet, false_or]
  · simp only [ffVarsOfTerm, Std.TreeSet.mem_union_iff]

theorem mem_ffVarsOfTerm_add_var_bits {c : ZKConfig} (bits : Bits) (v : Var) :
    ∀ (acc : FFTerm c) (pow : Nat), v ∈ ffVarsOfTerm (add_var_bits acc pow bits) ↔
      v ∈ ffVarsOfTerm acc ∨ ∃ n, v = Var.ffv n ∧ Bit.var n ∈ bits := by
  induction bits with
  | nil => intro acc pow; simp [add_var_bits]
  | cons bit rest ih =>
      intro acc pow
      cases bit with
      | const b => simp [add_var_bits, ih]
      | var m =>
          simp only [add_var_bits, ih, List.mem_cons, Bit.var.injEq]
          have hbit : v ∈ ffVarsOfTerm (c := c) (if pow = 0 then FFTerm.var m
              else FFTerm.mul (FFTerm.var m) (FFTerm.val (2 ^ pow))) ↔ v = Var.ffv m := by
            split <;> simp only [ffVarsOfTerm, Std.TreeSet.mem_union_iff, mem_singletonVarSet,
              not_mem_emptyVarSet, or_false]
          rw [mem_ffVarsOfTerm_mkAdd, hbit]
          constructor
          · rintro ((h | h) | ⟨n, h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨m, h, Or.inl rfl⟩
            · exact Or.inr ⟨n, h1, Or.inr h2⟩
          · rintro (h | ⟨n, h1, h2 | h2⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (h2 ▸ h1))
            · exact Or.inr ⟨n, h1, h2⟩

theorem not_mem_bVarsOfTerm_add_var_bits {c : ZKConfig} (bits : Bits) (v : Var) :
    ∀ (acc : FFTerm c) (pow : Nat), v ∉ bVarsOfTerm acc →
      v ∉ bVarsOfTerm (add_var_bits acc pow bits) := by
  induction bits with
  | nil => intro acc pow h; exact h
  | cons bit rest ih =>
      intro acc pow h
      cases bit with
      | const b => exact ih _ _ h
      | var m =>
          simp only [add_var_bits]
          apply ih
          unfold mkAdd
          split
          · split <;> split <;>
              simp only [bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet, or_self,
                not_false_eq_true]
          · split <;>
              simp only [bVarsOfTerm, Std.TreeSet.mem_union_iff, not_mem_emptyVarSet, or_self,
                not_false_eq_true, h]

theorem mem_formulaVars_to_sum {c : ZKConfig} (bits : Bits) (x : FFVar) (v : Var) :
    v ∈ formulaVars (to_sum (c := c) bits (FFTerm.var x)) ↔
      v = Var.ffv x ∨ ∃ n, v = Var.ffv n ∧ Bit.var n ∈ bits := by
  have h := not_mem_bVarsOfTerm_add_var_bits (c := c) bits v
    (FFTerm.val (const_bits_sum 0 bits)) 0 (not_mem_emptyVarSet v)
  simp only [formulaVars, to_sum, ffVarsOfFormula, bVarsOfFormula, Std.TreeSet.mem_union_iff,
    mem_ffVarsOfTerm_add_var_bits, ffVarsOfTerm, bVarsOfTerm, h, mem_singletonVarSet,
    not_mem_emptyVarSet, false_or, or_false]

theorem TermNamesBelow_add_var_bits {c : ZKConfig} (badName : String) (bits : Bits) :
    ∀ (acc : FFTerm c) (pow : Nat), TermNamesBelow acc badName →
      TermNamesBelow (add_var_bits acc pow bits) badName := by
  induction bits with
  | nil => intro acc pow h; exact h
  | cons bit rest ih =>
      intro acc pow h
      cases bit with
      | const b => exact ih _ _ h
      | var m =>
          simp only [add_var_bits]
          apply ih
          unfold mkAdd
          split
          · split <;> split <;> simp [TermNamesBelow]
          · split <;> simp [TermNamesBelow, h]

theorem FormulaNamesBelow_to_sum {c : ZKConfig} (bits : Bits) (x : FFVar) (badName : String) :
    FormulaNamesBelow (to_sum (c := c) bits (FFTerm.var x)) badName := by
  simp only [to_sum, FormulaNamesBelow]
  exact ⟨by simp [TermNamesBelow],
    TermNamesBelow_add_var_bits badName bits _ _ (by simp [TermNamesBelow])⟩

theorem evalFormula_bit_constraints {c : ZKConfig} (gconf : GlobalConfig c) (a : Assignment c)
    (ms : List (FFMacro c)) (bits : Bits) :
    evalFormula gconf a (bit_constraints gconf bits) ms = Except.ok true ↔
      ∃ bs, List.Forall₂ (bitMatches a) bits bs := by
  induction bits with
  | nil => simp [bit_constraints, evalFormula]
  | cons bit rest ih =>
      cases bit with
      | const b =>
          simp only [bit_constraints, ih]
          constructor
          · rintro ⟨bs, h⟩; exact ⟨b :: bs, List.Forall₂.cons rfl h⟩
          · rintro ⟨bs, h⟩; cases h with | cons _ tl => exact ⟨_, tl⟩
      | var n =>
          simp only [bit_constraints, evalFormula_mkAnd, evalFormula_bool_ffvar, ih]
          constructor
          · rintro ⟨h0 | h1, bs, h⟩
            · exact ⟨false :: bs, List.Forall₂.cons (by simp [bitMatches, h0]) h⟩
            · exact ⟨true :: bs, List.Forall₂.cons (by simp [bitMatches, h1]) h⟩
          · rintro ⟨bs, h⟩
            cases h with
            | @cons _ b _ _ hd tl =>
                refine ⟨?_, _, tl⟩
                simp only [bitMatches] at hd
                cases b <;> simp [hd]

theorem mem_formulaVars_bit_constraints {c : ZKConfig} (gconf : GlobalConfig c) (bits : Bits)
    (v : Var) : v ∈ formulaVars (bit_constraints gconf bits) ↔
      ∃ n, v = Var.ffv n ∧ Bit.var n ∈ bits := by
  induction bits with
  | nil => simp [bit_constraints, formulaVars, ffVarsOfFormula, bVarsOfFormula,
      Std.TreeSet.mem_union_iff]
  | cons bit rest ih =>
      cases bit with
      | const b => simp [bit_constraints, ih]
      | var m =>
          simp only [bit_constraints, mem_formulaVars_mkAnd, mem_formulaVars_bool_ffvar, ih,
            List.mem_cons, Bit.var.injEq]
          constructor
          · rintro (h | ⟨n, h1, h2⟩)
            · exact ⟨m, h, Or.inl rfl⟩
            · exact ⟨n, h1, Or.inr h2⟩
          · rintro ⟨n, h1, h2 | h2⟩
            · exact Or.inl (h2 ▸ h1)
            · exact Or.inr ⟨n, h1, h2⟩

theorem FormulaNamesBelow_bool_ffvar {c : ZKConfig} (gconf : GlobalConfig c) (n : FFVar)
    (badName : String) : FormulaNamesBelow (bool_ffvar gconf n) badName :=
  FormulaNamesBelow_bool_ffterm_var gconf default n _
    (bool_ffterm_eq_bool_ffvar gconf default n) badName

theorem FormulaNamesBelow_bit_constraints {c : ZKConfig} (gconf : GlobalConfig c) (bits : Bits)
    (badName : String) : FormulaNamesBelow (bit_constraints gconf bits) badName := by
  induction bits with
  | nil => simp [bit_constraints, FormulaNamesBelow]
  | cons bit rest ih =>
      cases bit with
      | const b => exact ih
      | var m =>
          exact FormulaNamesBelow_mkAnd _ _ _
            (FormulaNamesBelow_bool_ffvar gconf m badName) ih

end Corellzk2smt.SymExec.Correctness.BinaryExpansionCorrectness
