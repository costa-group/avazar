import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/--
Configuration for ZK environment: the prime, number of bits, and
some corresponding requirements

Numbers are supposed to be signed, with the following ordering:

   Negative         Positive
---------------- ------------------
midpoint,...,p-1,0,1,...,midpoint-1
-/
structure ZKConfig where
  k : ℕ  -- bit-width of p
  p : ℕ  -- the prime number
  midpoint : ℕ := p / 2 + 1 -- the midpoint of the field, used for signed representation
  p_prime : p.Prime -- stating that p is a prime.
  p_gt_two : 2 < p -- excludes the degenerate p=2 field, where midpoint collapses to 0 and the
                    -- signed "negative half" becomes empty/indistinguishable from the positive one
  p_fits : p ≥ 2^(k-1) && p < 2^k -- k is indeed the bit-width of p
  midpoint_ok : midpoint = p / 2 + 1 := by rfl -- ensure midpoint is correctly defined

/- Register that c.p is a prime number -/
instance (c : ZKConfig) : Fact c.p.Prime := ⟨c.p_prime⟩

/- Register that c.p is not zero, it is useful for some proofs  -/
instance (c : ZKConfig) : NeZero c.p := ⟨c.p_prime.ne_zero⟩

/- Register that c.k is not zero, it is useful for some proofs  -/
instance (c : ZKConfig) : NeZero c.k := ⟨by
  intro h_zero
  have h_fits := c.p_fits
  rw [h_zero, Nat.pow_zero] at h_fits
  have h_ge_2 := c.p_prime.two_le
  grind
⟩

/- The finite field F_p induced by the configuration -/
abbrev FF (c : ZKConfig) := ZMod c.p

/- toString of FF values -/
instance {c : ZKConfig} : ToString (FF c) where
  toString x := s!"{x.val}"

/- This function should be used to generate an instance of ZKConfig
   at runtime, in case we want to provide external c.p and c.k.

   Warning: it might be slow at runtime.
-/
def mkZKConfig (k_input : Nat) (p_input : Nat) : Except String ZKConfig :=
  if h_prime : Nat.Prime p_input then -- Check if p is Prime
    if h_gt_two : 2 < p_input then -- Check if p excludes the degenerate p=2 field
      if h_fits : p_input ≥ 2^(k_input-1) && p_input < 2^k_input then -- Check if p fits in k bits
        return {
          k := k_input
          p := p_input
          p_prime := h_prime
          p_gt_two := h_gt_two
          p_fits  := h_fits
        }
      else
        throw s!"Error: {p_input} is too large for {k_input} bits."
    else
      throw s!"Error: {p_input} must be greater than 2."
  else
    throw s!"Error: {p_input} is not a prime number."


/- A prime number used in the Goldilocks field -/
def goldilocks_p : ℕ := 18446744069414584321 -- 2^64 - 2^32 + 1

/- goldilocks_p is a prime, proved with the Lucas test: 7^(p-1) = 1 modulo p, and 7^((p-1)/q) is
   not 1 for any prime factor q of p-1 = 2^32 * 3 * 5 * 17 * 257 * 65537. The powers are computed
   by repeated squaring (reduce_mod_char), so this is fast to check.
-/
theorem goldilocks_is_prime : Nat.Prime goldilocks_p := by
  unfold goldilocks_p
  apply lucas_primality 18446744069414584321 7
  · norm_num only
    reduce_mod_char
  · intro q hq hdvd
    have hfac : 18446744069414584321 - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by
      norm_num
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
      rw [hfac] at hdvd
      simp only [hq.dvd_mul] at hdvd
      rcases hdvd with h | h | h | h | h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      all_goals
        have h' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
        simp [h']
    rcases hcases with h | h | h | h | h | h <;> subst h <;> norm_num only <;> reduce_mod_char <;>
      decide

/- The Goldilocks field configuration -/
def goldilocks64 : ZKConfig := {
  k := 64
  p := goldilocks_p
  p_prime := goldilocks_is_prime
  p_gt_two := by decide
  p_fits := by rfl
}

/- We need to add a fact that myConfig.p is a prime so Lean can
   find it automatically.
-/
instance : Fact goldilocks64.p.Prime := ⟨goldilocks64.p_prime⟩


def F11 : ZKConfig := {
  k := 4
  p := 11
  p_prime := by decide
  p_gt_two := by decide
  p_fits := by rfl
}

/- We need to add a fact that myConfig.p is a prime so Lean can
   find it automatically.
-/
instance : Fact F11.p.Prime := ⟨F11.p_prime⟩



def F5 : ZKConfig := {
  k := 3
  p := 5
  p_prime := by decide
  p_gt_two := by decide
  p_fits := by rfl
}


/- We need to add a fact that myConfig.p is a prime so Lean can
   find it automatically.
-/
instance : Fact F5.p.Prime := ⟨F5.p_prime⟩
