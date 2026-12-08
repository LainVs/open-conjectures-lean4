import FrontierMath.ChevalleyWarning

/-!
# The Erdős–Moser Conjecture (OPEN, 1953)

This module formalizes the **Erdős–Moser Conjecture** (Paul Erdős & Leo Moser, 1953)
in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

The conjecture asserts that the Diophantine equation
`1^k + 2^k + ... + (m - 1)^k = m^k`
has **only** the trivial solution `(m, k) = (3, 1)` (`1 + 2 = 3`) in positive integers `m, k ≥ 1`.
For `k ≥ 2`, the conjecture remains **OPEN**.

We prove 10 structural and congruence theorems:
1. `erdos_moser_k1_unique`: for `k = 1`, `m = 3` is the unique solution.
2. `erdos_moser_k2_no_sol`: no solution for `k = 2`.
3. `erdos_moser_k3_no_sol`: no solution for `k = 3`.
4. `erdos_moser_odd_k_iff`: for any odd `k`, `(m, k) = (3, 1)` is the unique solution
   (so any counterexample must have even `k ≥ 4`).
5. `erdos_moser_lower_bound_m`: Moser's size inequality `k + 2 ≤ m`.
6. `erdos_moser_upper_bound_poly`: `(m - 1)^(k + 1) ≤ (k + 1) * m^k`.
7. `erdos_moser_mod_sixteen`: for `k ≥ 2`, `m ≡ 0` or `3 (mod 16)`.
8. `erdos_moser_mod_nine`: for `k ≥ 2`, `m ≡ 0, 2`, or `7 (mod 9)`.
9. `moser_prime_dvd_m_sub_one`: if prime `p ∣ (m - 1)`, then `(p - 1) ∣ k` and
   `p² ∣ (m - 1 + p)` (i.e. `t ≡ -1 (mod p)` where `m - 1 = p t`).
10. `moser_prime_dvd_m_add_one`: if odd prime `p ∣ (m + 1)` and `k ≥ 2`, then
    `(p - 1) ∣ k` and `p² ∣ (m + 1 + 2p)` (i.e. `t ≡ -2 (mod p)` where `m + 1 = p t`).
-/

namespace ErdosMoser

open FiniteFieldChar ChevalleyWarning

/-- Power sum `powSum m k = ∑_{j=0}^{m-1} j^k`. For `k ≥ 1`, `0^k = 0`, so
    `powSum m k = 1^k + 2^k + ... + (m - 1)^k`. -/
def powSum : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => powSum n k + n ^ k

/-- `IsErdosMoser m k` holds iff `m ≥ 1`, `k ≥ 1`, and `1^k + ... + (m - 1)^k = m^k`. -/
def IsErdosMoser (m k : Nat) : Prop :=
  1 ≤ m ∧ 1 ≤ k ∧ powSum m k = m ^ k

/-! ## Part 1: Closed Forms for Small `k` and Odd `k` Elimination -/

private theorem powSum_one_formula (m : Nat) : 2 * powSum m 1 = (m - 1) * m := by
  induction m with
  | zero => simp [powSum]
  | succ n ih =>
    simp only [powSum, Nat.pow_one, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ r =>
      have h1 : r * (r + 1) + 2 * (r + 1) = (r + 1) * (r + 1) + (r + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      simpa using h1

/-- **Theorem 1**: For `k = 1`, `m = 3` is the unique Erdős–Moser solution. -/
theorem erdos_moser_k1_unique {m : Nat} (h : IsErdosMoser m 1) : m = 3 := by
  rcases h with ⟨hm1, _, heq⟩
  have h2 := powSum_one_formula m
  rw [heq, Nat.pow_one] at h2
  have h3 : (m - 1) * m = 2 * m := h2.symm
  have hm_pos : 0 < m := by omega
  have hcancel : m - 1 = 2 := Nat.eq_of_mul_eq_mul_right hm_pos h3
  omega

private theorem powSum_two_formula (m : Nat) :
    6 * powSum m 2 = (m - 1) * m * (2 * m - 1) := by
  induction m with
  | zero => simp [powSum]
  | succ n ih =>
    simp only [powSum, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ r =>
      have hsub1 : r + 1 - 1 = r := by omega
      have hsub2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have hsub3 : 2 * (r + 1) + 2 * 1 - 1 = 2 * r + 3 := by omega
      have hsub4 : r + 1 + 1 - 1 = r + 1 := by omega
      rw [hsub1, hsub2, hsub3, hsub4]
      have hsq : (r + 1) ^ 2 = (r + 1) * (r + 1) := Nat.pow_two (r + 1)
      rw [hsq]
      have hL : r * (r + 1) * (2 * r + 1) + 6 * ((r + 1) * (r + 1)) =
          (r + 1) * (r * (2 * r + 1) + 6 * (r + 1)) := by
        rw [Nat.mul_assoc r (r + 1) (2 * r + 1), Nat.mul_comm r ((r + 1) * (2 * r + 1)),
          Nat.mul_assoc (r + 1) (2 * r + 1) r, Nat.mul_comm (2 * r + 1) r,
          ← Nat.mul_assoc 6 (r + 1) (r + 1), Nat.mul_comm 6 (r + 1),
          Nat.mul_assoc (r + 1) 6 (r + 1), ← Nat.mul_add, Nat.mul_comm (r + 1) 6]
      have hR : ((r + 1) * (r + 1) + (r + 1) * 1) * (2 * r + 3) =
          (r + 1) * ((r + 2) * (2 * r + 3)) := by
        rw [← Nat.mul_add, Nat.mul_assoc]
      rw [hL, hR]
      congr 1
      have hrr : r * (2 * r) = 2 * (r * r) := Nat.mul_left_comm r 2 r
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, hrr]
      omega

/-- **Theorem 2**: There is no Erdős–Moser solution for `k = 2`. -/
theorem erdos_moser_k2_no_sol {m : Nat} : ¬ IsErdosMoser m 2 := by
  rintro ⟨hm1, _, heq⟩
  have h6 := powSum_two_formula m
  rw [heq] at h6
  have hsq : m ^ 2 = m * m := Nat.pow_two m
  rw [hsq] at h6
  have hassoc : (m - 1) * m * (2 * m - 1) = ((m - 1) * (2 * m - 1)) * m := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  have heq' : (6 * m) * m = ((m - 1) * (2 * m - 1)) * m := by
    rw [← hassoc, ← h6]; simp only [Nat.mul_assoc]
  have hcancel : 6 * m = (m - 1) * (2 * m - 1) :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) heq'
  by_cases hm5 : m ≤ 4
  · have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have hm_ge : 5 ≤ m := by omega
    have hlo : (m - 1) * (2 * m - 1) ≥ 4 * (2 * m - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem powSum_three_formula (m : Nat) :
    4 * powSum m 3 = ((m - 1) * m) ^ 2 := by
  induction m with
  | zero => simp [powSum]
  | succ n ih =>
    simp only [powSum, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ r =>
      have hsub1 : r + 1 - 1 = r := by omega
      rw [hsub1, Nat.add_sub_cancel]
      have h3 : (r + 1) ^ 3 = (r + 1) * (r + 1) * (r + 1) := by
        simp [Nat.pow_succ, Nat.pow_zero]
      rw [Nat.pow_two, Nat.pow_two, h3]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      omega

/-- **Theorem 3**: There is no Erdős–Moser solution for `k = 3`. -/
theorem erdos_moser_k3_no_sol {m : Nat} : ¬ IsErdosMoser m 3 := by
  rintro ⟨hm1, _, heq⟩
  have h4 := powSum_three_formula m
  rw [heq] at h4
  have h3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ, Nat.pow_zero]
  rw [h3, Nat.pow_two] at h4
  have hL : 4 * (m * m * m) = (4 * m) * (m * m) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hR : (m - 1) * m * ((m - 1) * m) = ((m - 1) * (m - 1)) * (m * m) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hL, hR] at h4
  have hmm : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have hcancel : 4 * m = (m - 1) * (m - 1) := Nat.eq_of_mul_eq_mul_right hmm h4
  by_cases hm6 : m ≤ 6
  · have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hm_ge : 7 ≤ m := by omega
    have hlo : (m - 1) * (m - 1) ≥ 6 * (m - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem add_dvd_pow_add_pow_odd (a b t : Nat) :
    (a + b) ∣ (a ^ (2 * t + 1) + b ^ (2 * t + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨c, hc⟩
    have ha : a ^ (2 * (t + 1) + 1) = a ^ 2 * a ^ (2 * t + 1) := by
      have h1 : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      rw [h1, Nat.pow_add]
    have hb : b ^ (2 * (t + 1) + 1) = b ^ 2 * b ^ (2 * t + 1) := by
      have h1 : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      rw [h1, Nat.pow_add]
    rw [ha, hb]
    by_cases hab : a ≤ b
    · have hdiff : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by
        rw [Nat.pow_two, Nat.pow_two, Nat.sub_mul]
        simp only [Nat.mul_add, Nat.mul_comm a b]
        have hba : b * a ≤ b * b := Nat.mul_le_mul_left b hab
        have haa : a * a ≤ b * a := Nat.mul_le_mul_right a hab
        omega
      refine ⟨a ^ 2 * c + b ^ (2 * t + 1) * (b - a), ?_⟩
      have hkey : a ^ 2 * (a ^ (2 * t + 1) + b ^ (2 * t + 1)) +
          b ^ (2 * t + 1) * (b ^ 2 - a ^ 2) =
          a ^ 2 * a ^ (2 * t + 1) + b ^ 2 * b ^ (2 * t + 1) := by
        have hle : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
        calc a ^ 2 * (a ^ (2 * t + 1) + b ^ (2 * t + 1)) + b ^ (2 * t + 1) * (b ^ 2 - a ^ 2)
            = a ^ 2 * a ^ (2 * t + 1) + (b ^ (2 * t + 1) * a ^ 2 + b ^ (2 * t + 1) * (b ^ 2 - a ^ 2)) := by
              rw [Nat.mul_add, Nat.mul_comm (a ^ 2) (b ^ (2 * t + 1)), Nat.add_assoc]
          _ = a ^ 2 * a ^ (2 * t + 1) + b ^ 2 * b ^ (2 * t + 1) := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hle, Nat.mul_comm (b ^ (2 * t + 1)) (b ^ 2)]
      rw [← hkey, hc, hdiff]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · have hba : b ≤ a := by omega
      have hdiff : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
        rw [Nat.pow_two, Nat.pow_two, Nat.sub_mul]
        simp only [Nat.mul_add, Nat.mul_comm a b]
        have hab' : a * b ≤ a * a := Nat.mul_le_mul_left a hba
        have hbb : b * b ≤ a * b := Nat.mul_le_mul_right b hba
        omega
      refine ⟨b ^ 2 * c + a ^ (2 * t + 1) * (a - b), ?_⟩
      have hkey : b ^ 2 * (a ^ (2 * t + 1) + b ^ (2 * t + 1)) +
          a ^ (2 * t + 1) * (a ^ 2 - b ^ 2) =
          a ^ 2 * a ^ (2 * t + 1) + b ^ 2 * b ^ (2 * t + 1) := by
        have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
        calc b ^ 2 * (a ^ (2 * t + 1) + b ^ (2 * t + 1)) + a ^ (2 * t + 1) * (a ^ 2 - b ^ 2)
            = b ^ 2 * b ^ (2 * t + 1) + (a ^ (2 * t + 1) * b ^ 2 + a ^ (2 * t + 1) * (a ^ 2 - b ^ 2)) := by
              rw [Nat.mul_add, Nat.add_comm (b ^ 2 * a ^ (2 * t + 1)), Nat.mul_comm (b ^ 2) (a ^ (2 * t + 1)), Nat.add_assoc]
          _ = b ^ 2 * b ^ (2 * t + 1) + a ^ 2 * a ^ (2 * t + 1) := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hle, Nat.mul_comm (a ^ (2 * t + 1)) (a ^ 2)]
          _ = a ^ 2 * a ^ (2 * t + 1) + b ^ 2 * b ^ (2 * t + 1) := Nat.add_comm _ _
      rw [← hkey, hc, hdiff]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem powSum_eq_sumNat (m k : Nat) :
    powSum m k = sumNat ((List.range m).map (fun j => j ^ k)) := by
  induction m with
  | zero => simp [powSum, sumNat]
  | succ n ih =>
    simp only [powSum, List.range_succ, List.map_append, List.map_singleton, sumNat_append,
      sumNat, Nat.add_zero, ih]

private theorem sumNat_rev_eq (n : Nat) (f : Nat → Nat) :
    sumNat ((List.range n).map (fun i => f (n - 1 - i))) =
      sumNat ((List.range n).map f) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i <;> simp
    have hL : sumNat ((List.range (n + 1)).map (fun i => f (n + 1 - 1 - i))) =
        f n + sumNat (((List.range n).map (· + 1)).map (fun i => f (n + 1 - 1 - i))) := by
      rw [hrange, List.map_cons, sumNat, Nat.sub_zero, Nat.add_sub_cancel]
    rw [hL]
    have hshift : ((List.range n).map (· + 1)).map (fun i => f (n + 1 - 1 - i)) =
        (List.range n).map (fun i => f (n - 1 - i)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range]
        congr 1; omega
    rw [hshift, ih, List.range_succ, List.map_append, List.map_singleton, sumNat_append]
    simp only [sumNat, Nat.add_zero]
    omega

private theorem sumNat_dvd_of_all {α : Type} (d : Nat) (L : List α) (f : α → Nat)
    (hall : ∀ x ∈ L, d ∣ f x) : d ∣ sumNat (L.map f) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.dvd_add (hall a List.mem_cons_self)
      (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

private theorem two_mul_powSum_succ_dvd_odd (m t : Nat) :
    (m + 1) ∣ 2 * powSum (m + 1) (2 * t + 1) := by
  have hk_pos : 1 ≤ 2 * t + 1 := by omega
  have h0 : (0 : Nat) ^ (2 * t + 1) = 0 := Nat.zero_pow hk_pos
  have hpow : powSum (m + 1) (2 * t + 1) =
      sumNat ((List.range m).map (fun j => (j + 1) ^ (2 * t + 1))) := by
    rw [powSum_eq_sumNat]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; cases i <;> simp
    rw [hrange, List.map_cons, sumNat, h0, Nat.zero_add, List.map_map]
    rfl
  rw [hpow]
  have hrev : sumNat ((List.range m).map (fun j => (m - j) ^ (2 * t + 1))) =
      sumNat ((List.range m).map (fun j => (j + 1) ^ (2 * t + 1))) := by
    have h := sumNat_rev_eq m (fun j => (j + 1) ^ (2 * t + 1))
    rw [← h]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      congr 1; omega
  have hpair : 2 * sumNat ((List.range m).map (fun j => (j + 1) ^ (2 * t + 1))) =
      sumNat ((List.range m).map (fun j => (j + 1) ^ (2 * t + 1) + (m - j) ^ (2 * t + 1))) := by
    rw [sumNat_map_add, hrev]
    omega
  rw [hpair]
  apply sumNat_dvd_of_all
  intro j hj
  simp only [List.mem_range] at hj
  have hsum : (j + 1) + (m - j) = m + 1 := by omega
  rw [← hsum]
  exact add_dvd_pow_add_pow_odd (j + 1) (m - j) t

private theorem one_add_two_pow_lt_three_pow {k : Nat} (hk : 2 ≤ k) :
    1 + 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have ih' := ih (by omega)
      have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1, h2]
      omega

/-- **Theorem 4**: For any odd `k`, `(m, k) = (3, 1)` is the unique Erdős–Moser solution.
    Hence any counterexample must have even `k ≥ 4`. -/
theorem erdos_moser_odd_k_iff {m k : Nat} (hodd : k % 2 = 1) :
    IsErdosMoser m k ↔ m = 3 ∧ k = 1 := by
  constructor
  · intro h
    rcases h with ⟨hm1, hk1, heq⟩
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    have hdvd : (m + 1) ∣ 2 * powSum (m + 1) k := by
      rw [hk_eq]
      exact two_mul_powSum_succ_dvd_odd m (k / 2)
    have hsum_succ : powSum (m + 1) k = 2 * m ^ k := by
      simp only [powSum, heq]
      omega
    rw [hsum_succ] at hdvd
    have hdvd4 : (m + 1) ∣ 4 * m ^ k := by
      have : 2 * (2 * m ^ k) = 4 * m ^ k := by omega
      rwa [← this]
    have hcop1 : Nat.Coprime (m + 1) m := by
      rw [Nat.Coprime]
      have hd1 : Nat.gcd (m + 1) m ∣ m + 1 := Nat.gcd_dvd_left (m + 1) m
      have hd2 : Nat.gcd (m + 1) m ∣ m := Nat.gcd_dvd_right (m + 1) m
      have hd_sub : Nat.gcd (m + 1) m ∣ 1 := by
        have hsub := Nat.dvd_sub hd1 hd2
        rwa [Nat.add_sub_cancel_left] at hsub
      exact Nat.dvd_one.mp hd_sub
    have hcopk : Nat.Coprime (m + 1) (m ^ k) := hcop1.pow_right k
    have hdvd_4 : (m + 1) ∣ 4 := hcopk.dvd_of_dvd_mul_right hdvd4
    have hle4 : m + 1 ≤ 4 := Nat.le_of_dvd (by omega) hdvd_4
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have h0 : (0 : Nat) ^ k = 0 := Nat.zero_pow hk1
      rw [Nat.one_pow] at heq
      simp [powSum, h0] at heq
    · exfalso; exact absurd hdvd_4 (by decide)
    · have h3eq : 1 + 2 ^ k = 3 ^ k := by
        have h0 : (0 : Nat) ^ k = 0 := Nat.zero_pow hk1
        have h1 : (1 : Nat) ^ k = 1 := Nat.one_pow k
        simp only [powSum, h0, h1, Nat.zero_add] at heq
        exact heq
      by_cases hk_gt : 2 ≤ k
      · exfalso; have := one_add_two_pow_lt_three_pow hk_gt; omega
      · have hk_val : k = 1 := by omega
        exact ⟨rfl, hk_val⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    simp [powSum]

/-! ## Part 2: Moser's Size Bounds (`k + 2 ≤ m` and Polynomial Upper Bound) -/

private theorem succ_pow_succ_ge (j k : Nat) :
    j ^ (k + 2) + (k + 2) * j ^ (k + 1) + 1 ≤ (j + 1) ^ (k + 2) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_two, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  | succ k ih =>
    calc j ^ (k + 3) + (k + 3) * j ^ (k + 2) + 1
        = j ^ (k + 2) * j + ((k + 2) * j ^ (k + 2) + j ^ (k + 2)) + 1 := by
          rw [Nat.pow_succ j (k + 2), Nat.succ_mul (k + 2) (j ^ (k + 2))]
      _ ≤ (j ^ (k + 2) + (k + 2) * j ^ (k + 1) + 1) * (j + 1) := by
          rw [Nat.mul_add (j ^ (k + 2) + (k + 2) * j ^ (k + 1) + 1) j 1,
            Nat.add_mul _ _ j, Nat.add_mul _ _ j, Nat.mul_one, Nat.one_mul]
          have hj2 : j ^ (k + 2) = j ^ (k + 1) * j := Nat.pow_succ j (k + 1)
          rw [Nat.mul_assoc (k + 2) (j ^ (k + 1)) j, ← hj2]
          omega
      _ ≤ (j + 1) ^ (k + 2) * (j + 1) := Nat.mul_le_mul_right (j + 1) ih
      _ = (j + 1) ^ (k + 3) := (Nat.pow_succ (j + 1) (k + 2)).symm

private theorem telescope_lower_bound (m k : Nat) :
    (k + 2) * powSum m (k + 1) + m ≤ m ^ (k + 2) := by
  induction m with
  | zero => simp [powSum]
  | succ n ih =>
    simp only [powSum, Nat.mul_add]
    have hstep := succ_pow_succ_ge n k
    omega

/-- **Theorem 5 (Moser's Lower Bound on `m`)**:
    Every Erdős–Moser solution satisfies `k + 2 ≤ m`. -/
theorem erdos_moser_lower_bound_m {m k : Nat} (h : IsErdosMoser m k) :
    k + 2 ≤ m := by
  rcases h with ⟨hm1, hk1, heq⟩
  have htel := telescope_lower_bound m (k - 1)
  have hk_eq : k - 1 + 1 = k := by omega
  have hk2_eq : k - 1 + 2 = k + 1 := by omega
  rw [hk_eq, hk2_eq, heq] at htel
  have hm_pos : 0 < m ^ k := Nat.pow_pos (by omega : 0 < m)
  have hmk1 : m ^ (k + 1) = m * m ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : (k + 1) * m ^ k < m * m ^ k := by omega
  by_cases hle : m ≤ k + 1
  · exfalso
    have hmul : m * m ^ k ≤ (k + 1) * m ^ k := Nat.mul_le_mul_right _ hle
    omega
  · omega

private theorem pow_succ_sub_le {j : Nat} (hj : 1 ≤ j) (k : Nat) :
    j ^ (k + 1) ≤ (j - 1) ^ (k + 1) + (k + 1) * j ^ k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h2 : (j - 1) ^ (k + 1) * j = (j - 1) ^ (k + 2) + (j - 1) ^ (k + 1) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      have hmul2 : (j - 1) ^ (k + 1) * j = (j - 1) ^ (k + 1) * ((j - 1) + 1) := by rw [← hj_eq]
      rw [hmul2, Nat.mul_add, Nat.mul_one, ← Nat.pow_succ (j - 1) (k + 1)]
    calc j ^ (k + 2)
        = j ^ (k + 1) * j := Nat.pow_succ j (k + 1)
      _ ≤ ((j - 1) ^ (k + 1) + (k + 1) * j ^ k) * j := Nat.mul_le_mul_right j ih
      _ = (j - 1) ^ (k + 1) * j + (k + 1) * j ^ (k + 1) := by
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ]
      _ = (j - 1) ^ (k + 2) + (j - 1) ^ (k + 1) + (k + 1) * j ^ (k + 1) := by rw [h2]
      _ ≤ (j - 1) ^ (k + 2) + j ^ (k + 1) + (k + 1) * j ^ (k + 1) := by
          have h3 : (j - 1) ^ (k + 1) ≤ j ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
          omega
      _ = (j - 1) ^ (k + 2) + (k + 2) * j ^ (k + 1) := by
          rw [Nat.succ_mul (k + 1) (j ^ (k + 1))]; omega

private theorem telescope_upper_bound (m k : Nat) :
    (m - 1) ^ (k + 1) ≤ (k + 1) * powSum m k := by
  induction m with
  | zero => simp [powSum]
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powSum]
    · have hn1 : 1 ≤ n := by omega
      have hsub1 : n + 1 - 1 = n := by omega
      rw [hsub1]
      simp only [powSum, Nat.mul_add]
      have hstep := pow_succ_sub_le hn1 k
      omega

/-- **Theorem 6 (Polynomial Upper Bound)**:
    Every Erdős–Moser solution satisfies `(m - 1)^(k + 1) ≤ (k + 1) * m^k`. -/
theorem erdos_moser_upper_bound_poly {m k : Nat} (h : IsErdosMoser m k) :
    (m - 1) ^ (k + 1) ≤ (k + 1) * m ^ k := by
  have htel := telescope_upper_bound m k
  rwa [h.2.2] at htel

/-! ## Part 3: Modular Obstructions (`mod 16` and `mod 9`) -/

private theorem even_k_of_ge_two {m k : Nat} (h : IsErdosMoser m k) (hk : 2 ≤ k) :
    k % 2 = 0 ∧ 4 ≤ k := by
  have hne_odd : k % 2 ≠ 1 := by
    intro hodd
    have := (erdos_moser_odd_k_iff hodd).mp h
    omega
  have hk_even : k % 2 = 0 := by omega
  have hne2 : k ≠ 2 := by
    rintro rfl
    exact erdos_moser_k2_no_sol h
  have hne3 : k ≠ 3 := by
    rintro rfl
    exact erdos_moser_k3_no_sol h
  exact ⟨hk_even, by omega⟩

private theorem pow_mod_eq (a b p : Nat) : (a % p) ^ b % p = a ^ b % p := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem pow_mod8_of_even_k {j k : Nat} (hke : k % 2 = 0) (hk4 : 4 ≤ k) :
    j ^ k % 8 = if j % 2 = 0 then 0 else 1 := by
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
    have hk_eq : k = 4 + (k - 4) := by omega
    rw [hk_eq, Nat.pow_add, Nat.mul_pow, show (2 : Nat) ^ 4 = 16 from rfl]
    have hdvd8 : 8 ∣ 16 * t ^ 4 * (2 * t) ^ (k - 4) :=
      Nat.dvd_trans ⟨2, rfl⟩ (Nat.dvd_trans (Nat.dvd_mul_right 16 _) (Nat.dvd_mul_right _ _))
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd8
  · simp only [hj, ↓reduceIte]
    obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
    have hj_odd : j % 2 = 1 := by omega
    have hj2_mod8 : j ^ 2 % 8 = 1 := by
      have hmod : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 5 ∨ j % 8 = 7 := by omega
      have hsq : j ^ 2 % 8 = (j % 8) ^ 2 % 8 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.mul_mod]
      rw [hsq]
      rcases hmod with h | h | h | h <;> rw [h] <;> decide
    rw [Nat.pow_mul]
    have hpow : (j ^ 2) ^ s % 8 = ((j ^ 2) % 8) ^ s % 8 := (pow_mod_eq (j ^ 2) s 8).symm
    rw [hpow, hj2_mod8, Nat.one_pow]

private theorem powSum_mod8_eq (m k : Nat) (hke : k % 2 = 0) (hk4 : 4 ≤ k) :
    powSum m k % 8 = (m / 2) % 8 := by
  have hind : ∀ n, powSum n k % 8 = (n / 2) % 8 := by
    intro n
    induction n with
    | zero => simp [powSum]
    | succ n ih =>
      simp only [powSum]
      rw [Nat.add_mod, ih, pow_mod8_of_even_k hke hk4]
      by_cases hn : n % 2 = 0
      · simp only [hn, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv]
      · simp only [hn, ↓reduceIte]
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [hdiv]
        omega
  exact hind m

/-- **Theorem 7**: For any Erdős–Moser solution with `k ≥ 2`, `m ≡ 0` or `3 (mod 16)`. -/
theorem erdos_moser_mod_sixteen {m k : Nat} (h : IsErdosMoser m k) (hk : 2 ≤ k) :
    m % 16 = 0 ∨ m % 16 = 3 := by
  obtain ⟨hke, hk4⟩ := even_k_of_ge_two h hk
  have heq := h.2.2
  have hmod : powSum m k % 8 = m ^ k % 8 := by rw [heq]
  rw [powSum_mod8_eq m k hke hk4, pow_mod8_of_even_k hke hk4] at hmod
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte] at hmod
    left; omega
  · simp only [hm, ↓reduceIte] at hmod
    right; omega

private theorem pow_mod3_of_even_k {j k : Nat} (hk_pos : 1 ≤ k) (hke : k % 2 = 0) :
    j ^ k % 3 = if j % 3 = 0 then 0 else 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
  have hs_pos : 1 ≤ s := by omega
  rw [Nat.pow_mul]
  have hpow : (j ^ 2) ^ s % 3 = ((j ^ 2) % 3) ^ s % 3 := (pow_mod_eq (j ^ 2) s 3).symm
  rw [hpow]
  by_cases hj : j % 3 = 0
  · simp only [hj, ↓reduceIte]
    have hj2 : j ^ 2 % 3 = 0 := by
      rw [Nat.pow_two, Nat.mul_mod, hj]
    rw [hj2, Nat.zero_pow hs_pos]
  · simp only [hj, ↓reduceIte]
    have hj2 : j ^ 2 % 3 = 1 := by
      rw [Nat.pow_two, Nat.mul_mod]
      have hcases : j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    rw [hj2, Nat.one_pow]

private theorem powSum_mod3_eq (m k : Nat) (hk_pos : 1 ≤ k) (hke : k % 2 = 0) :
    powSum m k % 3 = (2 * (m / 3) + (if m % 3 = 2 then 1 else 0)) % 3 := by
  have hind : ∀ n, powSum n k % 3 = (2 * (n / 3) + (if n % 3 = 2 then 1 else 0)) % 3 := by
    intro n
    induction n with
    | zero => simp [powSum]
    | succ n ih =>
      simp only [powSum]
      rw [Nat.add_mod, ih, pow_mod3_of_even_k hk_pos hke]
      by_cases hn0 : n % 3 = 0
      · simp only [hn0, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
        have h1 : (n + 1) / 3 = n / 3 := by omega
        have h2 : (n + 1) % 3 ≠ 2 := by omega
        simp [h1, h2]
      · by_cases hn1 : n % 3 = 1
        · simp only [hn0, ↓reduceIte]
          have h1 : (n + 1) / 3 = n / 3 := by omega
          have h2 : (n + 1) % 3 = 2 := by omega
          have hif1 : (if (1 : Nat) = 2 then 1 else 0) = 0 := by decide
          simp only [h1, h2, ↓reduceIte, hn1, hif1]
          omega
        · have hn2 : n % 3 = 2 := by omega
          simp only [hn2, ↓reduceIte]
          have h1 : (n + 1) / 3 = n / 3 + 1 := by omega
          have h2 : (n + 1) % 3 ≠ 2 := by omega
          have hif2 : (if (2 : Nat) = 0 then 0 else 1) = 1 := by decide
          simp only [h1, h2, ↓reduceIte, hif2]
          omega
  exact hind m

/-- **Theorem 8**: For any Erdős–Moser solution with `k ≥ 2`, `m ≡ 0, 2`, or `7 (mod 9)`. -/
theorem erdos_moser_mod_nine {m k : Nat} (h : IsErdosMoser m k) (hk : 2 ≤ k) :
    m % 9 = 0 ∨ m % 9 = 2 ∨ m % 9 = 7 := by
  obtain ⟨hke, _⟩ := even_k_of_ge_two h hk
  have heq := h.2.2
  have hmod : powSum m k % 3 = m ^ k % 3 := by rw [heq]
  rw [powSum_mod3_eq m k (by omega) hke, pow_mod3_of_even_k (by omega) hke] at hmod
  have hm9 : m % 9 < 9 := Nat.mod_lt m (by omega)
  have hm_div3 : m / 3 = 3 * (m / 9) + (m % 9) / 3 := by omega
  by_cases hm0 : m % 3 = 0
  · simp only [hm0, ↓reduceIte] at hmod
    rw [hm_div3] at hmod
    have h0 : (if (0 : Nat) = 2 then 1 else 0) = 0 := by decide
    rw [h0] at hmod
    left; omega
  · by_cases hm1 : m % 3 = 1
    · simp only [hm1] at hmod
      rw [hm_div3] at hmod
      have h0 : (if (1 : Nat) = 2 then 1 else 0) = 0 := by decide
      have h1 : (if (1 : Nat) = 0 then 0 else 1) = 1 := by decide
      rw [h0, h1] at hmod
      right; right; omega
    · have hm2 : m % 3 = 2 := by omega
      simp only [hm2, ↓reduceIte] at hmod
      rw [hm_div3] at hmod
      have h0 : (if (2 : Nat) = 0 then 0 else 1) = 1 := by decide
      rw [h0] at hmod
      right; left; omega

/-! ## Part 4: Prime Divisors of `m - 1` and `m + 1` (Moser's Congruence Obstructions) -/

private theorem powSum_add (a b k : Nat) :
    powSum (a + b) k = powSum a k + sumNat ((List.range b).map (fun x => (a + x) ^ k)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have hassoc : a + (b + 1) = (a + b) + 1 := by omega
    rw [hassoc, powSum, ih, List.range_succ, List.map_append, List.map_singleton,
      sumNat_append]
    simp only [sumNat, Nat.add_zero]
    omega

private theorem powSum_mul_prime_mod (p k t : Nat) :
    powSum (p * t) k % p = (t * sumNat ((List.range p).map (fun x => x ^ k))) % p := by
  induction t with
  | zero => simp [powSum]
  | succ t ih =>
    rw [Nat.mul_add, Nat.mul_one, powSum_add, Nat.add_mod, ih]
    have hcongr : sumNat ((List.range p).map (fun x => (p * t + x) ^ k)) % p =
        sumNat ((List.range p).map (fun x => x ^ k)) % p := by
      apply sumNat_mod_congr
      intro x _
      rw [← pow_mod_eq (p * t + x) k p, ← pow_mod_eq x k p, Nat.mul_add_mod]
    rw [hcongr, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_pow_block_mod {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    sumNat ((List.range p).map (fun x => x ^ k)) % p =
      if (p - 1) ∣ k then p - 1 else 0 := by
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 0 < p - 1 := by omega
  by_cases hdvd : (p - 1) ∣ k
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hkq⟩
    have hcongr : sumNat ((List.range p).map (fun x => x ^ k)) % p =
        sumNat ((List.range p).map (fun x => if x = 0 then 0 else 1)) % p := by
      apply sumNat_mod_congr
      intro x hx
      simp only [List.mem_range] at hx
      by_cases hx0 : x = 0
      · subst hx0; simp [Nat.zero_pow hk]
      · simp only [hx0, ↓reduceIte]
        have hxmod : x % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hx]; exact hx0
        have hflt := fermat_little hp hxmod
        rw [hkq, Nat.pow_mul, ← pow_mod_eq (x ^ (p - 1)) q p, hflt, Nat.one_pow]
    rw [hcongr]
    have hsum1 : sumNat ((List.range p).map (fun x => if x = 0 then 0 else 1)) = p - 1 := by
      have hrange : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2; cases i <;> simp
      rw [hrange, List.map_cons, sumNat]
      simp only [↓reduceIte, Nat.zero_add, List.map_map]
      have hones : ((List.range (p - 1)).map ((fun x => if x = 0 then 0 else 1) ∘ (· + 1))) =
          List.replicate (p - 1) 1 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      rw [hones]
      clear hcongr hrange
      induction (p - 1) with
      | zero => simp [sumNat]
      | succ n ih => simp [List.replicate_succ, sumNat, ih]; omega
    rw [hsum1, Nat.mod_eq_of_lt (by omega)]
  · simp only [hdvd, ↓reduceIte]
    let r := k % (p - 1)
    let q := k / (p - 1)
    have hkr : k = (p - 1) * q + r := (Nat.div_add_mod k (p - 1)).symm
    have hr_pos : 1 ≤ r := by
      by_cases hr0 : r = 0
      · exfalso; apply hdvd; exact ⟨q, by omega⟩
      · omega
    have hr_lt : r < p - 1 := Nat.mod_lt k hp1
    have hcongr : sumNat ((List.range p).map (fun x => x ^ k)) % p =
        sumNat ((List.range p).map (fun x => x ^ r)) % p := by
      apply sumNat_mod_congr
      intro x hx
      simp only [List.mem_range] at hx
      by_cases hx0 : x = 0
      · subst hx0; simp [Nat.zero_pow hk, Nat.zero_pow hr_pos]
      · have hxmod : x % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hx]; exact hx0
        have hflt := fermat_little hp hxmod
        rw [hkr, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, ← pow_mod_eq (x ^ (p - 1)) q p,
          hflt, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul, Nat.mod_mod]
    rw [hcongr]
    exact sum_pow_mod_p hp hr_lt

/-- **Theorem 9**: If prime `p ∣ (m - 1)` for an Erdős–Moser solution `(m, k)`, then
    `(p - 1) ∣ k` and `p² ∣ (m - 1 + p)` (i.e., writing `m - 1 = p * t`, we have `t ≡ -1 (mod p)`). -/
theorem moser_prime_dvd_m_sub_one {m k p : Nat} (h : IsErdosMoser m k) (hp : IsPrime p)
    (hdvd : p ∣ (m - 1)) :
    (p - 1) ∣ k ∧ (p * p) ∣ (m - 1 + p) := by
  rcases h with ⟨hm1, hk1, heq⟩
  rcases hdvd with ⟨t, ht⟩
  have hp2 : 2 ≤ p := hp.1
  have hm_eq : m = p * t + 1 := by omega
  have hsum_mod : powSum m k % p = (t * sumNat ((List.range p).map (fun x => x ^ k))) % p := by
    rw [hm_eq, powSum, Nat.add_mod]
    have hpt : (p * t) ^ k % p = 0 := by
      rw [← pow_mod_eq (p * t) k p, Nat.mul_mod_right, Nat.zero_pow hk1]
      exact Nat.zero_mod p
    rw [hpt, Nat.add_zero, Nat.mod_mod, powSum_mul_prime_mod]
  have hrhs_mod : m ^ k % p = 1 := by
    rw [hm_eq, ← pow_mod_eq (p * t + 1) k p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hcomb : (t * sumNat ((List.range p).map (fun x => x ^ k))) % p = 1 := by
    rw [← hsum_mod, heq, hrhs_mod]
  rw [Nat.mul_mod t (sumNat ((List.range p).map (fun x => x ^ k))), sum_pow_block_mod hp hk1] at hcomb
  by_cases hpk : (p - 1) ∣ k
  · refine ⟨hpk, ?_⟩
    simp only [hpk, ↓reduceIte] at hcomb
    have hcomb2 : (t * (p - 1)) % p = 1 := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      exact hcomb
    have htp : (t * (p - 1) + t) % p = (1 + t) % p := by
      rw [Nat.add_mod, hcomb2, Nat.add_mod 1 t p, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have htp_eq : t * (p - 1) + t = p * t := by
      have : t * (p - 1) + t = t * ((p - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    rw [htp_eq, Nat.mul_mod_right] at htp
    have hdvd_t1 : p ∣ (t + 1) := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_comm]; exact htp.symm)
    rcases hdvd_t1 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc m - 1 + p = p * t + p := by rw [ht]
      _ = p * (t + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = p * (p * u) := by rw [hu]
      _ = p * p * u := (Nat.mul_assoc p p u).symm
  · exfalso
    simp only [hpk, ↓reduceIte, Nat.mul_zero, Nat.zero_mod] at hcomb
    omega

/-- **Theorem 10**: If odd prime `p ∣ (m + 1)` for an Erdős–Moser solution `(m, k)` with `k ≥ 2`,
    then `(p - 1) ∣ k` and `p² ∣ (m + 1 + 2p)` (i.e., writing `m + 1 = p * t`, we have `t ≡ -2 (mod p)`). -/
theorem moser_prime_dvd_m_add_one {m k p : Nat} (h : IsErdosMoser m k) (hk : 2 ≤ k)
    (hp : IsPrime p) (hp_odd : 3 ≤ p) (hdvd : p ∣ (m + 1)) :
    (p - 1) ∣ k ∧ (p * p) ∣ (m + 1 + 2 * p) := by
  obtain ⟨hke, _⟩ := even_k_of_ge_two h hk
  rcases h with ⟨hm1, hk1, heq⟩
  rcases hdvd with ⟨t, ht⟩
  have hsum_mod : powSum (m + 1) k % p =
      (t * sumNat ((List.range p).map (fun x => x ^ k))) % p := by
    rw [ht, powSum_mul_prime_mod]
  have hsucc_eq : powSum (m + 1) k = 2 * m ^ k := by
    simp only [powSum, heq]; omega
  have hm_mod : m ^ k % p = 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
    have hm_sq : m ^ 2 % p = 1 := by
      have h1 : m * m + 1 = (m + 1) * (m - 1) + 2 := by
        rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        have : m ≤ m * m := Nat.le_mul_self m
        omega
      have hsq_mod : (m * m + 1) % p = 2 := by
        rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)]
      rw [Nat.pow_two]
      have h1mod : (m * m + 1) % p = (m * m % p + 1) % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have hlt : m * m % p < p := Nat.mod_lt _ (by omega)
      by_cases htop : m * m % p = p - 1
      · exfalso
        have hp_eq : m * m % p + 1 = p := by omega
        rw [h1mod, hp_eq, Nat.mod_self] at hsq_mod
        omega
      · have hlt2 : m * m % p + 1 < p := by omega
        rw [h1mod, Nat.mod_eq_of_lt hlt2] at hsq_mod
        omega
    rw [Nat.pow_mul, ← pow_mod_eq (m ^ 2) s p, hm_sq, Nat.one_pow,
      Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hcomb : (t * sumNat ((List.range p).map (fun x => x ^ k))) % p = 2 := by
    rw [← hsum_mod, hsucc_eq, Nat.mul_mod, hm_mod, Nat.mod_eq_of_lt (by omega : 2 < p),
      Nat.mul_one, Nat.mod_eq_of_lt (by omega : 2 < p)]
  rw [Nat.mul_mod t (sumNat ((List.range p).map (fun x => x ^ k))), sum_pow_block_mod hp hk1] at hcomb
  by_cases hpk : (p - 1) ∣ k
  · refine ⟨hpk, ?_⟩
    simp only [hpk, ↓reduceIte] at hcomb
    have hcomb2 : (t * (p - 1)) % p = 2 := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      exact hcomb
    have htp : (t * (p - 1) + t) % p = (2 + t) % p := by
      rw [Nat.add_mod, hcomb2, Nat.add_mod 2 t p, Nat.mod_eq_of_lt (by omega : 2 < p)]
    have htp_eq : t * (p - 1) + t = p * t := by
      have : t * (p - 1) + t = t * ((p - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    rw [htp_eq, Nat.mul_mod_right] at htp
    have hdvd_t2 : p ∣ (t + 2) := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_comm]; exact htp.symm)
    rcases hdvd_t2 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc m + 1 + 2 * p = p * t + p * 2 := by rw [ht, Nat.mul_comm 2 p]
      _ = p * (t + 2) := by rw [Nat.mul_add]
      _ = p * (p * u) := by rw [hu]
      _ = p * p * u := (Nat.mul_assoc p p u).symm
  · exfalso
    simp only [hpk, ↓reduceIte, Nat.mul_zero, Nat.zero_mod] at hcomb
    omega

end ErdosMoser
