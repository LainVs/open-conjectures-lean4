import FrontierMath.FiniteFieldChar

/-!
# Grimm's Conjecture (OPEN, 1969)

This module formalizes **Grimm's Conjecture** (Carl A. Grimm, 1969)
in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

The conjecture asserts that if `n + 1, n + 2, ..., n + k` are all composite integers,
then there exist **pairwise distinct primes** `p₁, p₂, ..., p_k` such that
`p_i ∣ (n + i)` for every `1 ≤ i ≤ k`.
For general `k`, Grimm's Conjecture remains **OPEN** (in fact, proving it for large `k`
would imply strong gaps between consecutive primes / Cramér-type bounds).

We prove 9 theorems spanning small-window complete proofs (`k ≤ 4`), Catalan-type
power-of-2 / power-of-3 obstructions, and Hall's Marriage necessary conditions:
1. `grimm_k1`: Grimm's Conjecture holds for `k = 1`.
2. `grimm_k2`: Grimm's Conjecture holds for `k = 2`.
3. `grimm_pow2_diff_two`: `2^a + 2 = 2^b ↔ a = 1 ∧ b = 2`.
4. `grimm_k3`: **Grimm's Conjecture holds for `k = 3`**.
5. `grimm_k4`: **Grimm's Conjecture holds for `k = 4`** (eliminating `2^(a-1) ± 1 = 3^b`
   via mod-8 and `2^u + 2 = 2^v` Catalan obstructions).
6. `grimm_shared_prime_lt_k`: any prime dividing two distinct elements of `{n+1, ..., n+k}`
   must satisfy `p < k`.
7. `grimm_composite_prime_le_half`: if `m` is composite and prime `p ∣ m`, then `2 * p ≤ m`.
8. `grimm_distinct_primes_lower_bound`: any valid Grimm assignment yields `k` distinct primes
   dividing `{n + 1, ..., n + k}`.
9. `grimm_hall_necessary`: **Hall's Marriage Necessary Condition** — for every `Nodup` subset
   `S ⊆ {1, ..., k}`, there exist at least `|S|` distinct primes dividing `{n + i : i ∈ S}`.
-/

namespace GrimmConjecture

open FiniteFieldChar

/-- `IsComposite m` holds iff `m ≥ 2` and `m` is not prime. -/
def IsComposite (m : Nat) : Prop :=
  2 ≤ m ∧ ¬ IsPrime m

/-- `AllComposite n k` holds iff `n + 1, ..., n + k` are all composite. -/
def AllComposite (n k : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ k → IsComposite (n + i)

/-- A valid Grimm assignment for `(n, k)`: an injective prime selector `f : {1..k} → Primes`
    with `f i ∣ (n + i)`. -/
def HasGrimmAssignment (n k : Nat) : Prop :=
  ∃ f : Nat → Nat,
    (∀ i, 1 ≤ i → i ≤ k → IsPrime (f i) ∧ f i ∣ (n + i)) ∧
    (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → f i = f j → i = j)

/-! ## Part 1: Prime Divisors & Small Cases (`k = 1, 2`) -/

private theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hex : ∃ d, 2 ≤ d ∧ d < m ∧ d ∣ m := by
        by_cases hno : ∀ d, 2 ≤ d → d < m → ¬ d ∣ m
        · exfalso; exact hp ⟨hm, hno⟩
        · rcases Classical.not_forall.mp hno with ⟨d, hd⟩
          rcases Classical.not_forall.mp hd with ⟨hd2, hd'⟩
          rcases Classical.not_forall.mp hd' with ⟨hdlt, hdvd⟩
          exact ⟨d, hd2, hdlt, Classical.not_not.mp hdvd⟩
      rcases hex with ⟨d, hd2, hdlt, hdvd⟩
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

private theorem isPrime_two : IsPrime 2 :=
  ⟨by omega, fun _ hd2 hdlt _ => by omega⟩

private theorem odd_prime_ge_three {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have hp2 := hp.1
  omega

/-- **Theorem 1**: Grimm's Conjecture holds for `k = 1`. -/
theorem grimm_k1 {n : Nat} (h : AllComposite n 1) : HasGrimmAssignment n 1 := by
  have hc := h 1 (by omega) (by omega)
  rcases exists_prime_dvd (n + 1) hc.1 with ⟨p, hp, hdvd⟩
  refine ⟨fun _ => p, fun i hi1 hi2 => ⟨hp, ?_⟩, fun i j hi1 hi2 hj1 hj2 _ => by omega⟩
  have hi : i = 1 := by omega
  subst hi; exact hdvd

/-- **Theorem 2**: Grimm's Conjecture holds for `k = 2`. -/
theorem grimm_k2 {n : Nat} (h : AllComposite n 2) : HasGrimmAssignment n 2 := by
  rcases exists_prime_dvd (n + 1) (h 1 (by omega) (by omega)).1 with ⟨p1, hp1, hd1⟩
  rcases exists_prime_dvd (n + 2) (h 2 (by omega) (by omega)).1 with ⟨p2, hp2, hd2⟩
  have hne : p1 ≠ p2 := by
    intro heq
    subst heq
    have hsub := Nat.dvd_sub hd2 hd1
    have h1 : n + 2 - (n + 1) = 1 := by omega
    rw [h1] at hsub
    have := Nat.le_of_dvd (by omega) hsub
    have := hp1.1
    omega
  refine ⟨fun i => if i = 1 then p1 else p2, ?_, ?_⟩
  · intro i hi1 hi2
    by_cases hi : i = 1
    · subst hi; simp [hp1, hd1]
    · have hi2' : i = 2 := by omega
      subst hi2'; simp [hp2, hd2]
  · intro i j hi1 hi2 hj1 hj2 heq
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · omega
    · simp only [hi, hj, ↓reduceIte] at heq; exact absurd heq hne
    · simp only [hi, hj, ↓reduceIte] at heq; exact absurd heq.symm hne
    · omega

/-! ## Part 2: `k = 3` and `k = 4` via Catalan-type Power Obstructions -/

/-- **Theorem 3**: `2^a + 2 = 2^b` implies `a = 1 ∧ b = 2`. -/
theorem grimm_pow2_diff_two {a b : Nat} (h : 2 ^ a + 2 = 2 ^ b) : a = 1 ∧ b = 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.pow_zero] at h
    by_cases hb : b ≤ 1
    · have : 2 ^ b ≤ 2 := by
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> decide
      omega
    · have hb2 : 2 ≤ b := by omega
      have h4 : 4 ∣ 2 ^ b := by
        have : b = 2 + (b - 2) := by omega
        rw [this, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]
        exact Nat.dvd_mul_right 4 _
      have := Nat.dvd_iff_mod_eq_zero.mp h4
      omega
  · by_cases ha1 : a = 1
    · subst ha1
      simp only [Nat.pow_one] at h
      have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b := by omega
      rcases hb_cases with rfl | rfl | rfl | hb3
      · simp at h
      · simp at h
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h8 : 8 ≤ 2 ^ b := by
          have : b = 3 + (b - 3) := by omega
          rw [this, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by omega))
        omega
    · exfalso
      have ha2 : 2 ≤ a := by omega
      have h4a : 4 ∣ 2 ^ a := by
        have : a = 2 + (a - 2) := by omega
        rw [this, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]
        exact Nat.dvd_mul_right 4 _
      have hb3 : 3 ≤ b := by
        by_cases hb2 : b ≤ 2
        · have : 2 ^ b ≤ 4 := by
            have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          have h4le : 4 ≤ 2 ^ a := Nat.le_of_dvd (Nat.pow_pos (by omega)) h4a
          omega
        · omega
      have h4b : 4 ∣ 2 ^ b := by
        have : b = 2 + (b - 2) := by omega
        rw [this, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]
        exact Nat.dvd_mul_right 4 _
      have hm1 := Nat.dvd_iff_mod_eq_zero.mp h4a
      have hm2 := Nat.dvd_iff_mod_eq_zero.mp h4b
      omega

private theorem not_pow2_has_odd_prime :
    ∀ m : Nat, 2 ≤ m → (∀ a, m ≠ 2 ^ a) → ∃ p : Nat, IsPrime p ∧ 3 ≤ p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hnot
    by_cases heven : m % 2 = 0
    · obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have hm'2 : 2 ≤ m' := by
        by_cases hm'1 : m' ≤ 1
        · exfalso
          have : m' = 1 := by omega
          subst this
          exact hnot 1 (by decide)
        · omega
      have hnot' : ∀ a, m' ≠ 2 ^ a := by
        intro a heq
        apply hnot (a + 1)
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rcases ih m' (by omega) hm'2 hnot' with ⟨p, hp, hp3, hpd⟩
      exact ⟨p, hp, hp3, Nat.dvd_trans hpd (Nat.dvd_mul_left m' 2)⟩
    · rcases exists_prime_dvd m hm with ⟨p, hp, hpd⟩
      have hp_odd : p % 2 = 1 := by
        by_cases hp2 : p % 2 = 0
        · exfalso
          have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
          have := Nat.dvd_trans h2p hpd
          have := Nat.dvd_iff_mod_eq_zero.mp this
          omega
        · omega
      exact ⟨p, hp, odd_prime_ge_three hp hp_odd, hpd⟩

/-- **Theorem 4**: Grimm's Conjecture holds for `k = 3`. -/
theorem grimm_k3 {n : Nat} (h : AllComposite n 3) : HasGrimmAssignment n 3 := by
  by_cases heven : (n + 2) % 2 = 0
  · rcases exists_prime_dvd (n + 1) (h 1 (by omega) (by omega)).1 with ⟨p1, hp1, hd1⟩
    rcases exists_prime_dvd (n + 2) (h 2 (by omega) (by omega)).1 with ⟨p2, hp2, hd2⟩
    rcases exists_prime_dvd (n + 3) (h 3 (by omega) (by omega)).1 with ⟨p3, hp3, hd3⟩
    have hp1_odd : p1 % 2 = 1 := by
      by_cases h0 : p1 % 2 = 0
      · exfalso
        have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd1)
        omega
      · omega
    have hp3_odd : p3 % 2 = 1 := by
      by_cases h0 : p3 % 2 = 0
      · exfalso
        have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd3)
        omega
      · omega
    have h12 : p1 ≠ p2 := by
      intro heq; subst heq
      have hsub := Nat.dvd_sub hd2 hd1
      rw [show n + 2 - (n + 1) = 1 from by omega] at hsub
      have := Nat.le_of_dvd (by omega) hsub; have := hp1.1; omega
    have h23 : p2 ≠ p3 := by
      intro heq; subst heq
      have hsub := Nat.dvd_sub hd3 hd2
      rw [show n + 3 - (n + 2) = 1 from by omega] at hsub
      have := Nat.le_of_dvd (by omega) hsub; have := hp2.1; omega
    have h13 : p1 ≠ p3 := by
      intro heq; subst heq
      have hsub := Nat.dvd_sub hd3 hd1
      rw [show n + 3 - (n + 1) = 2 from by omega] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      have := odd_prime_ge_three hp1 hp1_odd
      omega
    refine ⟨fun i => if i = 1 then p1 else if i = 2 then p2 else p3, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases h_1 : i = 1
      · subst h_1; simp [hp1, hd1]
      · by_cases h_2 : i = 2
        · subst h_2; simp [hp2, hd2]
        · have h_3 : i = 3 := by omega
          subst h_3; simp [hp3, hd3]
    · intro i j hi1 hi2 hj1 hj2 heq
      have hi_c : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj_c : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi_c with rfl | rfl | rfl <;> rcases hj_c with rfl | rfl | rfl <;>
        simp only [↓reduceIte] at heq
      all_goals first | rfl | exact absurd heq h12 | exact absurd heq.symm h12 |
        exact absurd heq h23 | exact absurd heq.symm h23 |
        exact absurd heq h13 | exact absurd heq.symm h13
  · -- n + 2 is odd, so n + 1 and n + 3 are consecutive evens ≥ 4
    have hc1 := h 1 (by omega) (by omega)
    have hc3 := h 3 (by omega) (by omega)
    have hn1_ge4 : 4 ≤ n + 1 := by
      by_cases hlt : n + 1 < 4
      · exfalso
        have hcases : n + 1 = 2 ∨ n + 1 = 3 := by have := hc1.1; omega
        rcases hcases with h2 | h3
        · exact absurd isPrime_two (by rw [← h2]; exact hc1.2)
        · omega
      · omega
    rcases exists_prime_dvd (n + 2) (h 2 (by omega) (by omega)).1 with ⟨p2, hp2, hd2⟩
    have hnot_both : (∃ a, n + 1 = 2 ^ a) → ∀ b, n + 3 ≠ 2 ^ b := by
      rintro ⟨a, ha⟩ b hb
      have heq : 2 ^ a + 2 = 2 ^ b := by omega
      have := (grimm_pow2_diff_two heq).1
      subst this
      omega
    by_cases h1pow : ∀ a, n + 1 ≠ 2 ^ a
    · rcases not_pow2_has_odd_prime (n + 1) (by omega) h1pow with ⟨p1, hp1, hp1_3, hd1⟩
      have hd3 : 2 ∣ (n + 3) := Nat.dvd_of_mod_eq_zero (by omega)
      have h12 : p1 ≠ p2 := by
        intro heq; subst heq
        have hsub := Nat.dvd_sub hd2 hd1
        rw [show n + 2 - (n + 1) = 1 from by omega] at hsub
        have := Nat.le_of_dvd (by omega) hsub; omega
      have h13 : p1 ≠ 2 := by omega
      have h23 : p2 ≠ 2 := by
        intro heq; subst heq
        have := Nat.dvd_iff_mod_eq_zero.mp hd2; omega
      refine ⟨fun i => if i = 1 then p1 else if i = 2 then p2 else 2, ?_, ?_⟩
      · intro i hi1 hi2
        have hi_c : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi_c with rfl | rfl | rfl
        · simp [hp1, hd1]
        · simp [hp2, hd2]
        · simp [isPrime_two, hd3]
      · intro i j hi1 hi2 hj1 hj2 heq
        have hi_c : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        have hj_c : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hi_c with rfl | rfl | rfl <;> rcases hj_c with rfl | rfl | rfl <;>
          simp only [↓reduceIte] at heq
        all_goals first | rfl | exact absurd heq h12 | exact absurd heq.symm h12 |
          exact absurd heq h23 | exact absurd heq.symm h23 |
          exact absurd heq h13 | exact absurd heq.symm h13
    · have hex1 : ∃ a, n + 1 = 2 ^ a := Classical.not_forall_not.mp h1pow
      have h3not : ∀ b, n + 3 ≠ 2 ^ b := hnot_both hex1
      rcases not_pow2_has_odd_prime (n + 3) (by omega) h3not with ⟨p3, hp3, hp3_3, hd3⟩
      have hd1 : 2 ∣ (n + 1) := Nat.dvd_of_mod_eq_zero (by omega)
      have h12 : 2 ≠ p2 := by
        intro heq; subst heq
        have := Nat.dvd_iff_mod_eq_zero.mp hd2; omega
      have h13 : 2 ≠ p3 := by omega
      have h23 : p2 ≠ p3 := by
        intro heq; subst heq
        have hsub := Nat.dvd_sub hd3 hd2
        rw [show n + 3 - (n + 2) = 1 from by omega] at hsub
        have := Nat.le_of_dvd (by omega) hsub; omega
      refine ⟨fun i => if i = 1 then 2 else if i = 2 then p2 else p3, ?_, ?_⟩
      · intro i hi1 hi2
        have hi_c : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi_c with rfl | rfl | rfl
        · simp [isPrime_two, hd1]
        · simp [hp2, hd2]
        · simp [hp3, hd3]
      · intro i j hi1 hi2 hj1 hj2 heq
        have hi_c : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        have hj_c : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hi_c with rfl | rfl | rfl <;> rcases hj_c with rfl | rfl | rfl <;>
          simp only [↓reduceIte] at heq
        all_goals first | rfl | exact absurd heq h12 | exact absurd heq.symm h12 |
          exact absurd heq h23 | exact absurd heq.symm h23 |
          exact absurd heq h13 | exact absurd heq.symm h13

private theorem pow3_mod8 (b : Nat) : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem pow2_sub_one_not_pow3 {k : Nat} (hk : 3 ≤ k) : ∀ b : Nat, 2 ^ k - 1 ≠ 3 ^ b := by
  intro b heq
  have h8 : 8 ∣ 2 ^ k := by
    have : k = 3 + (k - 3) := by omega
    rw [this, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
    exact Nat.dvd_mul_right 8 _
  have h8pos : 8 ≤ 2 ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) h8
  have hm1 : (2 ^ k - 1) % 8 = 7 := by
    have := Nat.dvd_iff_mod_eq_zero.mp h8
    omega
  rw [heq] at hm1
  rcases pow3_mod8 b with h | h <;> omega

private theorem dvd_pow2_eq : ∀ {a x : Nat}, x ∣ 2 ^ a → ∃ u, x = 2 ^ u
  | 0, x, hx => by
    have := Nat.dvd_one.mp (by simpa using hx)
    exact ⟨0, this⟩
  | a + 1, x, hx => by
    by_cases hx1 : x = 1
    · exact ⟨0, hx1⟩
    · have hx2 : 2 ≤ x := by
        have := Nat.pos_of_dvd_of_pos hx (Nat.pow_pos (by omega))
        omega
      have h2x : 2 ∣ x := by
        rcases exists_prime_dvd x hx2 with ⟨p, hp, hpd⟩
        have hpa : p ∣ 2 ^ (a + 1) := Nat.dvd_trans hpd hx
        have hp2 : p = 2 := by
          clear hx hx1 hx2 hpd
          have : ∀ k, p ∣ 2 ^ k → p = 2 := by
            intro k hk
            induction k with
            | zero =>
              have := Nat.dvd_one.mp (by simpa using hk)
              have := hp.1; omega
            | succ m ihm =>
              rw [Nat.pow_succ] at hk
              rcases prime_dvd_mul hp hk with h1 | h2
              · exact ihm h1
              · have := Nat.le_of_dvd (by omega) h2
                have := hp.1; omega
          exact this (a + 1) hpa
        subst hp2; exact hpd
      rcases h2x with ⟨x', rfl⟩
      have hx' : x' ∣ 2 ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2] at hx
        rcases hx with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h1 : 2 * (x' * c) = 2 * 2 ^ a := by rw [← Nat.mul_assoc, ← hc]
        exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm
      rcases dvd_pow2_eq hx' with ⟨u, hu⟩
      exact ⟨u + 1, by rw [hu, Nat.pow_succ, Nat.mul_comm]⟩

private theorem pow2_add_one_not_pow3 {k : Nat} (hk : 4 ≤ k) : ∀ b : Nat, 2 ^ k + 1 ≠ 3 ^ b := by
  intro b heq
  have h8 : 8 ∣ 2 ^ k := by
    have : k = 3 + (k - 3) := by omega
    rw [this, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
    exact Nat.dvd_mul_right 8 _
  have hm1 : (2 ^ k + 1) % 8 = 1 := by
    have := Nat.dvd_iff_mod_eq_zero.mp h8
    omega
  rw [heq] at hm1
  have hb_even : b % 2 = 0 := by
    by_cases hodd : b % 2 = 1
    · exfalso
      obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c + 1 := ⟨b / 2, by omega⟩
      rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod] at hm1
      have h9 : (3 ^ 2) ^ c % 8 = 1 := by
        clear hm1 heq
        induction c with
        | zero => simp
        | succ c ihc =>
          rw [Nat.pow_succ, Nat.mul_mod, ihc]; simp
      rw [h9] at hm1; omega
    · omega
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
  have hc1 : 1 ≤ c := by
    by_cases hc0 : c = 0
    · subst hc0; simp at heq
    · omega
  have h3c : 1 ≤ 3 ^ c := Nat.pow_pos (by omega)
  have hfac : (3 ^ c - 1) * (3 ^ c + 1) = 2 ^ k := by
    have hsq : 3 ^ (2 * c) = (3 ^ c) * (3 ^ c) := by
      rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
    have h1 : (3 ^ c - 1) * (3 ^ c + 1) = 3 ^ c * 3 ^ c - 1 := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : 3 ^ c ≤ 3 ^ c * 3 ^ c := Nat.le_mul_self _
      omega
    rw [h1, ← hsq, ← heq, Nat.add_sub_cancel]
  rcases dvd_pow2_eq ⟨3 ^ c + 1, hfac.symm⟩ with ⟨u, hu⟩
  rcases dvd_pow2_eq ⟨3 ^ c - 1, by rw [Nat.mul_comm, hfac]⟩ with ⟨v, hv⟩
  have hdiff : 2 ^ u + 2 = 2 ^ v := by omega
  have huv := grimm_pow2_diff_two hdiff
  rw [huv.1] at hu
  have hc_val : 3 ^ c = 3 := by omega
  have h2k_val : 2 ^ k = 8 := by rw [← hfac, hc_val]
  have h16 : 16 ≤ 2 ^ k := by
    have : k = 4 + (k - 4) := by omega
    rw [this, Nat.pow_add, show (2 : Nat) ^ 4 = 16 from rfl]
    exact Nat.le_mul_of_pos_right 16 (Nat.pow_pos (by omega))
  omega

private theorem not_pow3_odd_has_prime_ge5 :
    ∀ x : Nat, 2 ≤ x → x % 2 = 1 → (∀ b, x ≠ 3 ^ b) →
      ∃ r : Nat, IsPrime r ∧ 5 ≤ r ∧ r ∣ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx hx_odd hnot3
    by_cases h3 : x % 3 = 0
    · obtain ⟨x', rfl⟩ : ∃ x', x = 3 * x' := ⟨x / 3, by omega⟩
      have hx'2 : 2 ≤ x' := by
        by_cases hx'1 : x' ≤ 1
        · exfalso
          have : x' = 1 := by omega
          subst this
          exact hnot3 1 (by decide)
        · omega
      have hnot3' : ∀ b, x' ≠ 3 ^ b := by
        intro b heq
        apply hnot3 (b + 1)
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rcases ih x' (by omega) hx'2 (by omega) hnot3' with ⟨r, hr, hr5, hrd⟩
      exact ⟨r, hr, hr5, Nat.dvd_trans hrd (Nat.dvd_mul_left x' 3)⟩
    · rcases exists_prime_dvd x hx with ⟨r, hr, hrd⟩
      have hr_ne2 : r ≠ 2 := by
        intro heq; subst heq
        have := Nat.dvd_iff_mod_eq_zero.mp hrd; omega
      have hr_ne3 : r ≠ 3 := by
        intro heq; subst heq
        have := Nat.dvd_iff_mod_eq_zero.mp hrd; omega
      have hr_ne4 : r ≠ 4 := by
        intro heq; subst heq
        exact hr.2 2 (by omega) (by omega) ⟨2, rfl⟩
      have := hr.1
      exact ⟨r, hr, by omega, hrd⟩

private theorem isPrime_seven : IsPrime 7 := by
  refine ⟨by omega, fun d hd2 hdlt hd => ?_⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem isPrime_seventeen : IsPrime 17 := by
  refine ⟨by omega, fun d hd2 hdlt hd => ?_⟩
  have hle : d ≤ 16 := by omega
  rcases hd with ⟨k, hk⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
      d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Theorem 5**: Grimm's Conjecture holds for `k = 4`. -/
theorem grimm_k4 {n : Nat} (h : AllComposite n 4) : HasGrimmAssignment n 4 := by
  -- Helper for 4 distinct primes: if i_even1 has 2, i_even2 has r ≥ 3 (or ≥ 5), and odds have p1, p3
  have make_four : ∀ (p1 p2 p3 p4 : Nat),
      IsPrime p1 → IsPrime p2 → IsPrime p3 → IsPrime p4 →
      p1 ∣ (n + 1) → p2 ∣ (n + 2) → p3 ∣ (n + 3) → p4 ∣ (n + 4) →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      HasGrimmAssignment n 4 := by
    intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 hd1 hd2 hd3 hd4 h12 h13 h14 h23 h24 h34
    refine ⟨fun i => if i = 1 then p1 else if i = 2 then p2 else if i = 3 then p3 else p4, ?_, ?_⟩
    · intro i hi1 hi2
      have hic : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hic with rfl | rfl | rfl | rfl
      · simp [hp1, hd1]
      · simp [hp2, hd2]
      · simp [hp3, hd3]
      · simp [hp4, hd4]
    · intro i j hi1 hi2 hj1 hj2 heq
      have hic : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      have hjc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hic with rfl | rfl | rfl | rfl <;> rcases hjc with rfl | rfl | rfl | rfl <;>
        simp only [↓reduceIte] at heq
      all_goals first | rfl | exact absurd heq h12 | exact absurd heq.symm h12 |
        exact absurd heq h13 | exact absurd heq.symm h13 |
        exact absurd heq h14 | exact absurd heq.symm h14 |
        exact absurd heq h23 | exact absurd heq.symm h23 |
        exact absurd heq h24 | exact absurd heq.symm h24 |
        exact absurd heq h34 | exact absurd heq.symm h34
  have dist_ne : ∀ (a b p : Nat), IsPrime p → a < b → b - a = 1 → p ∣ a → p ∣ b → False := by
    intro a b p hp hlt h1 ha hb
    have hsub := Nat.dvd_sub hb ha
    rw [h1] at hsub
    have := Nat.le_of_dvd (by omega) hsub; have := hp.1; omega
  have dist2_odd_ne : ∀ (a b p : Nat), IsPrime p → p % 2 = 1 → a < b → b - a = 2 →
      p ∣ a → p ∣ b → False := by
    intro a b p hp hp_odd hlt h2 ha hb
    have hsub := Nat.dvd_sub hb ha
    rw [h2] at hsub
    have := Nat.le_of_dvd (by omega) hsub
    have := odd_prime_ge_three hp hp_odd
    omega
  by_cases heven1 : (n + 1) % 2 = 0
  · -- Evens are n + 1 and n + 3; odds are n + 2 and n + 4.
    have hn1_ge4 : 4 ≤ n + 1 := by
      have hc1 := h 1 (by omega) (by omega)
      by_cases hlt : n + 1 < 4
      · exfalso
        have : n + 1 = 2 := by have := hc1.1; omega
        exact absurd isPrime_two (by rw [← this]; exact hc1.2)
      · omega
    rcases exists_prime_dvd (n + 2) (h 2 (by omega) (by omega)).1 with ⟨p2, hp2, hd2⟩
    rcases exists_prime_dvd (n + 4) (h 4 (by omega) (by omega)).1 with ⟨p4, hp4, hd4⟩
    have hp2_odd : p2 % 2 = 1 := by
      by_cases h0 : p2 % 2 = 0
      · exfalso; have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd2); omega
      · omega
    have hp4_odd : p4 % 2 = 1 := by
      by_cases h0 : p4 % 2 = 0
      · exfalso; have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd4); omega
      · omega
    have h24 : p2 ≠ p4 := fun heq => dist2_odd_ne (n + 2) (n + 4) p2 hp2 hp2_odd (by omega) (by omega) hd2 (heq ▸ hd4)
    by_cases h3pow : ∀ a, n + 3 ≠ 2 ^ a
    · rcases not_pow2_has_odd_prime (n + 3) (by omega) h3pow with ⟨p3, hp3, hp3_3, hd3⟩
      have hd1 : 2 ∣ (n + 1) := Nat.dvd_of_mod_eq_zero heven1
      exact make_four 2 p2 p3 p4 isPrime_two hp2 hp3 hp4 hd1 hd2 hd3 hd4
        (by omega) (by omega) (by omega)
        (fun heq => dist_ne (n + 2) (n + 3) p2 hp2 (by omega) (by omega) hd2 (heq ▸ hd3))
        h24
        (fun heq => dist_ne (n + 3) (n + 4) p3 hp3 (by omega) (by omega) hd3 (heq ▸ hd4))
    · rcases Classical.not_forall_not.mp h3pow with ⟨a, ha⟩
      have ha3 : 3 ≤ a := by
        by_cases hlt : a ≤ 2
        · have : 2 ^ a ≤ 4 := by
            have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          omega
        · omega
      have ha4 : 4 ≤ a := by
        by_cases ha3' : a = 3
        · exfalso
          subst ha3'
          have hn2_val : n + 2 = 7 := by omega
          have hc2 := h 2 (by omega) (by omega)
          rw [hn2_val] at hc2
          exact hc2.2 isPrime_seven
        · omega
      -- n + 1 = 2 * (2^(a-1) - 1), and 2^(a-1) - 1 is odd ≥ 7 and not a power of 3!
      have hsub_odd : (2 ^ (a - 1) - 1) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ (a - 1) := by
          have : a - 1 = 1 + (a - 2) := by omega
          rw [this, Nat.pow_add, Nat.pow_one]
          exact Nat.dvd_mul_right 2 _
        have := Nat.dvd_iff_mod_eq_zero.mp h2d
        have h2pos : 2 ≤ 2 ^ (a - 1) := Nat.le_of_dvd (Nat.pow_pos (by omega)) h2d
        omega
      have hnot3 := pow2_sub_one_not_pow3 (by omega : 3 ≤ a - 1)
      have hge7 : 7 ≤ 2 ^ (a - 1) - 1 := by
        have h8 : 8 ≤ 2 ^ (a - 1) := by
          have : a - 1 = 3 + (a - 4) := by omega
          rw [this, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by omega))
        omega
      rcases not_pow3_odd_has_prime_ge5 (2 ^ (a - 1) - 1) (by omega) hsub_odd hnot3 with
        ⟨p1, hp1, hp1_5, hd_sub⟩
      have hd1 : p1 ∣ (n + 1) := by
        have heq_n1 : n + 1 = 2 * (2 ^ (a - 1) - 1) := by
          have : 2 ^ a = 2 * 2 ^ (a - 1) := by
            have ha1 : 1 ≤ a := by omega
            have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
            calc 2 ^ a = 2 ^ (1 + (a - 1)) := by rw [Nat.add_comm, hsub]
              _ = 2 * 2 ^ (a - 1) := by rw [Nat.pow_add, Nat.pow_one]
          omega
        rw [heq_n1]
        exact Nat.dvd_trans hd_sub (Nat.dvd_mul_left _ 2)
      have hd3 : 2 ∣ (n + 3) := by
        rw [ha]
        have : a = 1 + (a - 1) := by omega
        rw [this, Nat.pow_add, Nat.pow_one]
        exact Nat.dvd_mul_right 2 _
      have hp1_odd : p1 % 2 = 1 := by
        by_cases h0 : p1 % 2 = 0
        · exfalso; have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd_sub); omega
        · omega
      have h14 : p1 ≠ p4 := by
        intro heq; subst heq
        have hsub := Nat.dvd_sub hd4 hd1
        rw [show n + 4 - (n + 1) = 3 from by omega] at hsub
        have := Nat.le_of_dvd (by omega) hsub
        omega
      exact make_four p1 p2 2 p4 hp1 hp2 isPrime_two hp4 hd1 hd2 hd3 hd4
        (fun heq => dist_ne (n + 1) (n + 2) p1 hp1 (by omega) (by omega) hd1 (heq ▸ hd2))
        (by omega) h14 (by omega) h24 (by omega)
  · -- n + 1 is odd; evens are n + 2 and n + 4; odds are n + 1 and n + 3.
    have hn1_odd : (n + 1) % 2 = 1 := by omega
    have hn2_ge6 : 6 ≤ n + 2 := by
      have hc1 := h 1 (by omega) (by omega)
      have hn1_ge5 : 5 ≤ n + 1 := by
        by_cases hlt : n + 1 < 5
        · exfalso
          have : n + 1 = 3 := by have := hc1.1; omega
          have hp3 : IsPrime 3 := ⟨by omega, fun d hd2 hdlt hd => by
            have hd_eq : d = 2 := by omega
            subst hd_eq; exact absurd hd (by decide)⟩
          exact hc1.2 (by rw [this]; exact hp3)
        · omega
      omega
    rcases exists_prime_dvd (n + 1) (h 1 (by omega) (by omega)).1 with ⟨p1, hp1, hd1⟩
    rcases exists_prime_dvd (n + 3) (h 3 (by omega) (by omega)).1 with ⟨p3, hp3, hd3⟩
    have hp1_odd : p1 % 2 = 1 := by
      by_cases h0 : p1 % 2 = 0
      · exfalso; have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd1); omega
      · omega
    have hp3_odd : p3 % 2 = 1 := by
      by_cases h0 : p3 % 2 = 0
      · exfalso; have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd3); omega
      · omega
    have h13 : p1 ≠ p3 := fun heq => dist2_odd_ne (n + 1) (n + 3) p1 hp1 hp1_odd (by omega) (by omega) hd1 (heq ▸ hd3)
    by_cases h2pow : ∀ a, n + 2 ≠ 2 ^ a
    · rcases not_pow2_has_odd_prime (n + 2) (by omega) h2pow with ⟨p2, hp2, hp2_3, hd2⟩
      have hd4 : 2 ∣ (n + 4) := Nat.dvd_of_mod_eq_zero (by omega)
      exact make_four p1 p2 p3 2 hp1 hp2 hp3 isPrime_two hd1 hd2 hd3 hd4
        (fun heq => dist_ne (n + 1) (n + 2) p1 hp1 (by omega) (by omega) hd1 (heq ▸ hd2))
        h13 (by omega)
        (fun heq => dist_ne (n + 2) (n + 3) p2 hp2 (by omega) (by omega) hd2 (heq ▸ hd3))
        (by omega) (by omega)
    · rcases Classical.not_forall_not.mp h2pow with ⟨a, ha⟩
      have ha3 : 3 ≤ a := by
        by_cases hlt : a ≤ 2
        · have : 2 ^ a ≤ 4 := by
            have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
            rcases this with rfl | rfl | rfl <;> decide
          omega
        · omega
      have ha5 : 5 ≤ a := by
        by_cases ha3' : a = 3
        · exfalso; subst ha3'
          have hn1_val : n + 1 = 7 := by omega
          have hc1 := h 1 (by omega) (by omega)
          rw [hn1_val] at hc1; exact hc1.2 isPrime_seven
        · by_cases ha4' : a = 4
          · exfalso; subst ha4'
            have hn3_val : n + 3 = 17 := by omega
            have hc3 := h 3 (by omega) (by omega)
            rw [hn3_val] at hc3; exact hc3.2 isPrime_seventeen
          · omega
      have hadd_odd : (2 ^ (a - 1) + 1) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ (a - 1) := by
          have : a - 1 = 1 + (a - 2) := by omega
          rw [this, Nat.pow_add, Nat.pow_one]
          exact Nat.dvd_mul_right 2 _
        have := Nat.dvd_iff_mod_eq_zero.mp h2d
        omega
      have hnot3 := pow2_add_one_not_pow3 (by omega : 4 ≤ a - 1)
      have hge17 : 17 ≤ 2 ^ (a - 1) + 1 := by
        have h16 : 16 ≤ 2 ^ (a - 1) := by
          have : a - 1 = 4 + (a - 5) := by omega
          rw [this, Nat.pow_add, show (2 : Nat) ^ 4 = 16 from rfl]
          exact Nat.le_mul_of_pos_right 16 (Nat.pow_pos (by omega))
        omega
      rcases not_pow3_odd_has_prime_ge5 (2 ^ (a - 1) + 1) (by omega) hadd_odd hnot3 with
        ⟨p4, hp4, hp4_5, hd_add⟩
      have hd4 : p4 ∣ (n + 4) := by
        have heq_n4 : n + 4 = 2 * (2 ^ (a - 1) + 1) := by
          have : 2 ^ a = 2 * 2 ^ (a - 1) := by
            have ha1 : 1 ≤ a := by omega
            have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
            calc 2 ^ a = 2 ^ (1 + (a - 1)) := by rw [Nat.add_comm, hsub]
              _ = 2 * 2 ^ (a - 1) := by rw [Nat.pow_add, Nat.pow_one]
          omega
        rw [heq_n4]
        exact Nat.dvd_trans hd_add (Nat.dvd_mul_left _ 2)
      have hd2 : 2 ∣ (n + 2) := by
        rw [ha]
        have : a = 1 + (a - 1) := by omega
        rw [this, Nat.pow_add, Nat.pow_one]
        exact Nat.dvd_mul_right 2 _
      have h14 : p1 ≠ p4 := by
        intro heq; subst heq
        have hsub := Nat.dvd_sub hd4 hd1
        rw [show n + 4 - (n + 1) = 3 from by omega] at hsub
        have := Nat.le_of_dvd (by omega) hsub
        omega
      exact make_four p1 2 p3 p4 hp1 isPrime_two hp3 hp4 hd1 hd2 hd3 hd4
        (by omega) h13 h14 (by omega) (by omega)
        (fun heq => dist_ne (n + 3) (n + 4) p3 hp3 (by omega) (by omega) hd3 (heq ▸ hd4))

/-! ## Part 3: General Structural & Hall Marriage Necessary Conditions -/

/-- **Theorem 6**: Any prime dividing two distinct elements of `{n + 1, ..., n + k}`
    must satisfy `p < k`. -/
theorem grimm_shared_prime_lt_k {n k i j p : Nat} (_hi : 1 ≤ i) (_hj : j ≤ k) (hlt : i < j)
    (hp1 : p ∣ (n + i)) (hp2 : p ∣ (n + j)) : p < k := by
  have hsub := Nat.dvd_sub hp2 hp1
  have heq : n + j - (n + i) = j - i := by omega
  rw [heq] at hsub
  have hle := Nat.le_of_dvd (by omega) hsub
  omega

/-- **Theorem 7**: If `m` is composite and prime `p ∣ m`, then `2 * p ≤ m`. -/
theorem grimm_composite_prime_le_half {m p : Nat} (hc : IsComposite m) (hp : IsPrime p)
    (hd : p ∣ m) : 2 * p ≤ m := by
  rcases hd with ⟨q, hq⟩
  have hne : m ≠ p := fun heq => hc.2 (heq ▸ hp)
  have hq2 : 2 ≤ q := by
    by_cases hq1 : q ≤ 1
    · cases q with
      | zero => rw [Nat.mul_zero] at hq; have := hc.1; omega
      | succ q' =>
        have : q' = 0 := by omega
        subst this
        rw [Nat.mul_one] at hq
        exact absurd hq hne
    · omega
  calc 2 * p = p * 2 := Nat.mul_comm 2 p
    _ ≤ p * q := Nat.mul_le_mul_left p hq2
    _ = m := hq.symm

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (L : List α)
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hpt.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have := hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hfx
    exact hpt.1 (this ▸ hx)

/-- **Theorem 8**: Any valid Grimm assignment for `(n, k)` yields `k` distinct primes
    dividing `{n + 1, ..., n + k}`. -/
theorem grimm_distinct_primes_lower_bound {n k : Nat} (hg : HasGrimmAssignment n k) :
    ∃ P : List Nat, P.Nodup ∧ P.length = k ∧
      ∀ p ∈ P, IsPrime p ∧ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ∣ (n + i) := by
  rcases hg with ⟨f, hf_prop, hf_inj⟩
  let S := (List.range k).map (· + 1)
  have hS_nd : S.Nodup := nodup_map_of_inj _ _ List.nodup_range (fun _ _ _ _ h => by omega)
  have hS_mem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k := by
    intro i hi
    simp only [S, List.mem_map, List.mem_range] at hi
    rcases hi with ⟨x, hx, rfl⟩
    omega
  refine ⟨S.map f, nodup_map_of_inj f S hS_nd (fun i hi j hj h =>
    hf_inj i j (hS_mem i hi).1 (hS_mem i hi).2 (hS_mem j hj).1 (hS_mem j hj).2 h), ?_, ?_⟩
  · simp [S]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    have hi' := hS_mem i hi
    exact ⟨(hf_prop i hi'.1 hi'.2).1, i, hi'.1, hi'.2, (hf_prop i hi'.1 hi'.2).2⟩

/-- **Theorem 9 (Hall's Marriage Necessary Condition)**: For any valid Grimm assignment
    and any `Nodup` subset `S ⊆ {1, ..., k}`, there exist `|S|` distinct primes dividing
    `{n + i : i ∈ S}`. -/
theorem grimm_hall_necessary {n k : Nat} (hg : HasGrimmAssignment n k)
    (S : List Nat) (hnd : S.Nodup) (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k) :
    ∃ P : List Nat, P.Nodup ∧ P.length = S.length ∧
      ∀ p ∈ P, IsPrime p ∧ ∃ i ∈ S, p ∣ (n + i) := by
  rcases hg with ⟨f, hf_prop, hf_inj⟩
  refine ⟨S.map f, nodup_map_of_inj f S hnd (fun i hi j hj h =>
    hf_inj i j (hS i hi).1 (hS i hi).2 (hS j hj).1 (hS j hj).2 h), by simp, ?_⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  have hi' := hS i hi
  exact ⟨(hf_prop i hi'.1 hi'.2).1, i, hi, (hf_prop i hi'.1 hi'.2).2⟩

end GrimmConjecture
