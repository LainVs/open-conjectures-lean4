/-!
# Erdős–Straus Conjecture (1948) — Formalization, Modular Reduction & Prime-Counterexample Criterion

Status of the conjecture: **OPEN** as of 2026 (verified computationally up to `n ≤ 10^17`,
with partial density-1 and congruence-class results, but no complete proof for all `n ≥ 2`).

This module formalizes the Erdős–Straus Conjecture (`4/n = 1/x + 1/y + 1/z`) in pure
Lean 4.36.0 (zero `sorry`, standard axioms only) and proves:
1. `erdos_straus_mul`: Multiplicative closure (`0 < k → ErdosStraus n → ErdosStraus (k * n)`).
2. `erdos_straus_even`: All even `n = 2k ≥ 2`.
3. `erdos_straus_mod4_eq3`: All `n ≡ 3 (mod 4)`.
4. `erdos_straus_mod3_eq2`: All `n ≡ 2 (mod 3)`.
5. `erdos_straus_mod8_eq5`: All `n ≡ 5 (mod 8)`.
6. `erdos_straus_of_not_mod24_eq1`: Complete solution for all `n ≥ 2` with `n % 24 ≠ 1`.
7. `erdos_straus_min_counterexample_prime_mod24`: Any minimal counterexample `n ≥ 2` must be
   prime and satisfy `n ≡ 1 (mod 24)`.
8. `erdos_straus_73`, `erdos_straus_97`, and `erdos_straus_le_100`: Complete verification
   for all `2 ≤ n ≤ 100`.
-/

namespace ErdosStraus

/-- Diophantine formulation of `4 / n = 1 / x + 1 / y + 1 / z` over positive naturals. -/
def ErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Theorem 1: Multiplicative closure of `ErdosStraus`. -/
theorem erdos_straus_mul {k n : Nat} (hk : 0 < k) (hn : ErdosStraus n) :
    ErdosStraus (k * n) := by
  rcases hn with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨k * x, k * y, k * z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  have h1 : 4 * (k * x) * (k * y) * (k * z) = k * k * k * (4 * x * y * z) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h2 : (k * n) * (k * y * (k * z) + k * x * (k * z) + k * x * (k * y)) =
      k * k * k * (n * (y * z + x * z + x * y)) := by
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
  rw [h1, h2, heq]

/-- Theorem 2: All even `n = 2 * k` (`k ≥ 1`). -/
theorem erdos_straus_even {k : Nat} (hk : 1 ≤ k) : ErdosStraus (2 * k) := by
  refine ⟨k, 2 * k, 2 * k, hk, by omega, by omega, ?_⟩
  have hl : 4 * k * (2 * k) * (2 * k) = 16 * (k * k * k) := by
    calc 4 * k * (2 * k) * (2 * k)
      _ = (4 * 2 * 2) * (k * k * k) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 16 * (k * k * k) := rfl
  have hr : 2 * k * (2 * k * (2 * k) + k * (2 * k) + k * (2 * k)) = 16 * (k * k * k) := by
    have ha : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 4 * (k * k) := rfl
    have hb : k * (2 * k) = 2 * (k * k) := by rw [Nat.mul_left_comm]
    rw [ha, hb]
    have hsum : 4 * (k * k) + 2 * (k * k) + 2 * (k * k) = 8 * (k * k) := by omega
    rw [hsum]
    calc 2 * k * (8 * (k * k))
      _ = (2 * 8) * (k * k * k) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 16 * (k * k * k) := rfl
  rw [hl, hr]

/-- Theorem 3: All `n = 4 * k + 3`. -/
theorem erdos_straus_mod4_eq3 (k : Nat) : ErdosStraus (4 * k + 3) := by
  let n := 4 * k + 3
  let x := k + 1
  let y := 2 * x * n
  have hx : 0 < x := Nat.succ_pos k
  have hn : 0 < n := by omega
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos (by decide) hx) hn
  refine ⟨x, y, y, hx, hy, hy, ?_⟩
  have h1 : y * y = 4 * (x * x * n * n) := by
    dsimp only [y]
    calc 2 * x * n * (2 * x * n)
      _ = (2 * 2) * (x * x * n * n) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 4 * (x * x * n * n) := rfl
  have h2 : x * y = 2 * (x * x * n) := by
    dsimp only [y]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hsum : y * y + x * y + x * y = 4 * (x * x * n) * (n + 1) := by
    rw [h1, h2]
    have h4 : 4 * (x * x * n * n) = 4 * (x * x * n) * n := by
      simp only [Nat.mul_assoc]
    have h22 : 2 * (x * x * n) + 2 * (x * x * n) = 4 * (x * x * n) * 1 := by omega
    rw [Nat.add_assoc, h22, h4, ← Nat.mul_add]
  have hn1 : n + 1 = 4 * x := by dsimp only [n, x]; omega
  calc 4 * x * y * y
    _ = 4 * x * (2 * x * n) * (2 * x * n) := rfl
    _ = (4 * 2 * 2) * (x * x * x * n * n) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 16 * (x * x * x * n * n) := rfl
    _ = (4 * 4) * (x * x * x * n * n) := rfl
    _ = n * (4 * (x * x * n) * (4 * x)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = n * (4 * (x * x * n) * (n + 1)) := by rw [hn1]
    _ = n * (y * y + x * y + x * y) := by rw [hsum]

/-- Theorem 4: All `n = 3 * k + 2`. -/
theorem erdos_straus_mod3_eq2 (k : Nat) : ErdosStraus (3 * k + 2) := by
  let n := 3 * k + 2
  let x := k + 1
  let z := x * n
  have hx : 0 < x := Nat.succ_pos k
  have hn : 0 < n := by omega
  have hz : 0 < z := Nat.mul_pos hx hn
  refine ⟨x, n, z, hx, hn, hz, ?_⟩
  have hn1 : n + x + 1 = 4 * x := by dsimp only [n, x]; omega
  have hsum : n * z + x * z + x * n = x * n * (n + x + 1) := by
    dsimp only [z]
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    omega
  calc 4 * x * n * z
    _ = 4 * x * n * (x * n) := rfl
    _ = n * (x * n * (4 * x)) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ = n * (x * n * (n + x + 1)) := by rw [hn1]
    _ = n * (n * z + x * z + x * n) := by rw [hsum]

/-- Theorem 5: All `n = 8 * k + 5`. -/
theorem erdos_straus_mod8_eq5 (k : Nat) : ErdosStraus (8 * k + 5) := by
  let n := 8 * k + 5
  let a := k + 1
  let x := 2 * a
  let y := a * n
  let z := 2 * a * n
  have ha : 0 < a := Nat.succ_pos k
  have hn : 0 < n := by omega
  have hx : 0 < x := by omega
  have hy : 0 < y := Nat.mul_pos ha hn
  have hz : 0 < z := Nat.mul_pos (by omega) hn
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hn3 : n + 3 = 8 * a := by dsimp only [n, a]; omega
  have hyz : y * z = 2 * (a * a * n * n) := by
    dsimp only [y, z]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hxz : x * z = 4 * (a * a * n) := by
    dsimp only [x, z]
    calc 2 * a * (2 * a * n)
      _ = (2 * 2) * (a * a * n) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 4 * (a * a * n) := rfl
  have hxy : x * y = 2 * (a * a * n) := by
    dsimp only [x, y]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hsum : y * z + x * z + x * y = 2 * (a * a * n) * (n + 3) := by
    rw [hyz, hxz, hxy]
    have h1 : 2 * (a * a * n * n) = 2 * (a * a * n) * n := by simp only [Nat.mul_assoc]
    have h2 : 4 * (a * a * n) + 2 * (a * a * n) = 2 * (a * a * n) * 3 := by omega
    rw [Nat.add_assoc, h2, h1, ← Nat.mul_add]
  calc 4 * x * y * z
    _ = 4 * (2 * a) * (a * n) * (2 * a * n) := rfl
    _ = (4 * 2 * 2) * (a * a * a * n * n) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 16 * (a * a * a * n * n) := rfl
    _ = (2 * 8) * (a * a * a * n * n) := rfl
    _ = n * (2 * (a * a * n) * (8 * a)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = n * (2 * (a * a * n) * (n + 3)) := by rw [hn3]
    _ = n * (y * z + x * z + x * y) := by rw [hsum]

/-- Theorem 6: Complete solution for all `n ≥ 2` with `n % 24 ≠ 1`. -/
theorem erdos_straus_of_not_mod24_eq1 {n : Nat} (hn : 2 ≤ n) (hmod : n % 24 ≠ 1) :
    ErdosStraus n := by
  have h24 : n % 24 < 24 := Nat.mod_lt n (by decide)
  by_cases heven : n % 2 = 0
  · have hmul : n = 2 * (n / 2) := by omega
    rw [hmul]
    exact erdos_straus_even (by omega)
  · by_cases hm4 : n % 4 = 3
    · have hmul : n = 4 * (n / 4) + 3 := by omega
      rw [hmul]
      exact erdos_straus_mod4_eq3 (n / 4)
    · by_cases hm8 : n % 8 = 5
      · have hmul : n = 8 * (n / 8) + 5 := by omega
        rw [hmul]
        exact erdos_straus_mod8_eq5 (n / 8)
      · by_cases hm3 : n % 3 = 2
        · have hmul : n = 3 * (n / 3) + 2 := by omega
          rw [hmul]
          exact erdos_straus_mod3_eq2 (n / 3)
        · -- Remaining case among odd `n % 24 ≠ 1` with `n % 4 ≠ 3`, `n % 8 ≠ 5`, `n % 3 ≠ 2`:
          -- only `n % 24 = 9`! Thus `3 ∣ n`.
          have h9 : n % 24 = 9 := by omega
          have hmul : n = (n / 3) * 3 := by omega
          rw [hmul]
          exact erdos_straus_mul (by omega) (erdos_straus_mod4_eq3 0)

/-- Theorem 7: Any minimal counterexample `n ≥ 2` to the Erdős–Straus Conjecture
    must be a prime satisfying `n ≡ 1 (mod 24)`. -/
theorem erdos_straus_min_counterexample_prime_mod24 {n : Nat} (hn : 2 ≤ n)
    (hnot : ¬ ErdosStraus n) (hmin : ∀ m : Nat, 2 ≤ m → m < n → ErdosStraus m) :
    n % 24 = 1 ∧ (∀ d : Nat, 2 ≤ d → d < n → ¬ (d ∣ n)) := by
  constructor
  · exact Classical.byContradiction (fun hne => hnot (erdos_straus_of_not_mod24_eq1 hn hne))
  · intro d hd2 hdlt hdvd
    rcases hdvd with ⟨k, hk⟩
    have hk_ge_2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; omega
      · omega
    have hk_lt : k < n := by
      have h1 : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd2
      omega
    have hek : ErdosStraus k := hmin k hk_ge_2 hk_lt
    have hed : ErdosStraus (d * k) := erdos_straus_mul (by omega) hek
    rw [← hk] at hed
    exact hnot hed

/-- Explicit witnesses for the two prime cases `≡ 1 (mod 24)` below 100: `73` and `97`. -/
theorem erdos_straus_73 : ErdosStraus 73 :=
  ⟨20, 292, 730, by decide, by decide, by decide, by decide⟩

theorem erdos_straus_97 : ErdosStraus 97 :=
  ⟨25, 970, 4850, by decide, by decide, by decide, by decide⟩

/-- Theorem 8: Complete verification of the Erdős–Straus Conjecture for all `2 ≤ n ≤ 100`. -/
theorem erdos_straus_le_100 : ∀ n : Nat, 2 ≤ n → n ≤ 100 → ErdosStraus n := by
  intro n hn2 hn100
  by_cases hmod : n % 24 = 1
  · have hcases : n = 25 ∨ n = 49 ∨ n = 73 ∨ n = 97 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact erdos_straus_mul (k := 5) (n := 5) (by decide) (erdos_straus_mod3_eq2 1)
    · exact erdos_straus_mul (k := 7) (n := 7) (by decide) (erdos_straus_mod4_eq3 1)
    · exact erdos_straus_73
    · exact erdos_straus_97
  · exact erdos_straus_of_not_mod24_eq1 hn2 hmod

end ErdosStraus
