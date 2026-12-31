import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar


/-
PRIMES = {
    "goldilocks": 18446744069414584321,
    "secq256r1": 115792089210356248762697446949407573530086143415290314195533631308867097853951,
    "pallas": 28948022309329048855892746252171976963363056481941647379679742748393362948097,
    "vesta": 28948022309329048855892746252171976963363056481941560715954676764349967630337,
    "bn128": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    "grumpkin": 21888242871839275222246405745257275088696311157297823662689037894645226208583,
    "bls12377": 8444461749428370424248824938781546531375899335154063827935233455917409239041,
    "bls12381": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}


goldilocks, secq256r1, pallas, vesta, bn128, grumpkin, bls12377, bls12381
-/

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

/- The primes below are stated as axioms, i.e., we do not prove that they are primes. The axioms are
   used only to build the corresponding ZKConfig, the correctness proofs are for any ZKConfig and do
   not depend on them.
-/

/- A prime number used in the Secp256r1 field -/
def secp256r1_p : ℕ := 115792089210356248762697446949407573530086143415290314195533631308867097853951
axiom secp256r1_is_prime : Nat.Prime secp256r1_p

/- A prime number used in the Pallas field -/
def pallas_p : ℕ := 28948022309329048855892746252171976963363056481941647379679742748393362948097
axiom pallas_is_prime : Nat.Prime pallas_p

/- A prime number used in the Vesta field -/
def vesta_p : ℕ := 28948022309329048855892746252171976963363056481941560715954676764349967630337
axiom vesta_is_prime : Nat.Prime vesta_p

/- A prime number used in the BN128 field -/
def bn128_p : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
axiom bn128_is_prime : Nat.Prime bn128_p

/- A prime number used in the Grumpkin field -/
def grumpkin_p : ℕ := 21888242871839275222246405745257275088696311157297823662689037894645226208583
axiom grumpkin_is_prime : Nat.Prime grumpkin_p

/- A prime number used in the BLS12377 field -/
def bls12377_p : ℕ := 8444461749428370424248824938781546531375899335154063827935233455917409239041
axiom bls12377_is_prime : Nat.Prime bls12377_p

/- A prime number used in the BLS12381 field -/
def bls12381_p : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
axiom bls12381_is_prime : Nat.Prime bls12381_p
