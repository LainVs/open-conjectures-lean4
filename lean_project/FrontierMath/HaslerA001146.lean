/-!
# Formal Analysis of OEIS A001146 — Hasler's Divisibility Conjecture

This module formalizes M. F. Hasler's 2015 conjecture (OEIS A001146):
For $k > 1$, $(k^4 - 1) \mid (2^k - 1)$ if and only if $k = 2^{2^n}$ for some $n \ge 2$.

In pure Lean 4 (no external dependencies), we prove:
1. `div_pow_sub_one_iff`: `(2^m - 1) ∣ (2^n - 1) ↔ m ∣ n`.
2. `hasler_forward`: For all `n ≥ 2`, `k = 2^(2^n)` satisfies `(k^4 - 1) ∣ (2^k - 1)`.
3. `hasler_k_even`: Any `k > 1` satisfying `(k^4 - 1) ∣ (2^k - 1)` is even (`2 ∣ k`).
4. `hasler_k_ge_16`: Any `k > 1` satisfying `(k^4 - 1) ∣ (2^k - 1)` satisfies `16 ≤ k`.
5. `hasler_mod5_mod4_dichotomy`: Any `k > 1` satisfying `(k^4 - 1) ∣ (2^k - 1)` satisfies `4 ∣ k ∨ 10 ∣ k`.
6. `hasler_power_of_two_iff`: Complete characterization for all powers of two `k = 2^a`:
   `((2^a)^4 - 1) ∣ (2^(2^a) - 1) ↔ ∃ n ≥ 2, a = 2^n`.
-/

namespace HaslerA001146

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem two_pow_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    by_cases hlt : a < k
    · have := ih hlt; omega
    · have heq : a = k := by omega
      subst heq
      have := two_pow_pos a
      omega

theorem pow_sub_one_mul_div (m q : Nat) : (2 ^ m - 1) ∣ (2 ^ (m * q) - 1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hmul : m * (k + 1) = m * k + m := Nat.mul_succ m k
    rw [hmul, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ (m * k) := two_pow_pos _
    have h2 : 1 ≤ 2 ^ m := two_pow_pos _
    have hsub1 : (2 ^ (m * k) - 1) * 2 ^ m + 2 ^ m = 2 ^ (m * k) * 2 ^ m := by
      calc (2 ^ (m * k) - 1) * 2 ^ m + 2 ^ m
        _ = (2 ^ (m * k) - 1 + 1) * 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ (m * k) * 2 ^ m := by rw [Nat.sub_add_cancel h1]
    have hid : 2 ^ (m * k) * 2 ^ m - 1 = (2 ^ (m * k) - 1) * 2 ^ m + (2 ^ m - 1) := by omega
    rw [hid]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) (Nat.dvd_refl _)

/-- **Fundamental Divisibility Lemma**: `(2^m - 1) ∣ (2^n - 1) ↔ m ∣ n`. -/
theorem div_pow_sub_one_iff (m n : Nat) : (2 ^ m - 1) ∣ (2 ^ n - 1) ↔ m ∣ n := by
  constructor
  · intro hdvd
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_dvd] at hdvd
      have hn1 : 1 ≤ 2 ^ n := two_pow_pos n
      have h2n : 2 ^ n = 1 := by omega
      have hn0 : n = 0 := by
        by_cases h : n = 0
        · exact h
        · have := two_pow_strict_mono (Nat.pos_of_ne_zero h)
          simp only [Nat.pow_zero] at this
          omega
      subst hn0
      exact Nat.dvd_refl 0
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let q := n / m
      let r := n % m
      have hdiv_eq : n = m * q + r := (Nat.div_add_mod n m).symm
      have hr_lt : r < m := Nat.mod_lt n hm_pos
      have hdvd_mq : (2 ^ m - 1) ∣ (2 ^ (m * q) - 1) := pow_sub_one_mul_div m q
      have h1 : 1 ≤ 2 ^ (m * q) := two_pow_pos _
      have h2 : 1 ≤ 2 ^ r := two_pow_pos _
      have hsub : (2 ^ (m * q) - 1) * 2 ^ r + 2 ^ r = 2 ^ (m * q) * 2 ^ r := by
        calc (2 ^ (m * q) - 1) * 2 ^ r + 2 ^ r
          _ = (2 ^ (m * q) - 1 + 1) * 2 ^ r := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ (m * q) * 2 ^ r := by rw [Nat.sub_add_cancel h1]
      have hid : 2 ^ n - 1 = (2 ^ (m * q) - 1) * 2 ^ r + (2 ^ r - 1) := by
        rw [hdiv_eq, Nat.pow_add]; omega
      rw [hid] at hdvd
      have hdvd_r : (2 ^ m - 1) ∣ (2 ^ r - 1) :=
        (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hdvd_mq _)).mp hdvd
      have hlt_pow : 2 ^ r - 1 < 2 ^ m - 1 := by
        have := two_pow_strict_mono hr_lt
        omega
      have hr_zero : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt_pow
      have hr0 : r = 0 := by
        by_cases h : r = 0
        · exact h
        · have := two_pow_strict_mono (Nat.pos_of_ne_zero h)
          simp only [Nat.pow_zero] at this
          omega
      exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨q, rfl⟩
    exact pow_sub_one_mul_div m q

theorem add_two_le_two_pow (n : Nat) (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have hk_ih := ih hk
      rw [Nat.pow_succ]
      have hp := two_pow_pos k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide

/-- **Hasler's Conjecture — Forward Direction**:
    For every `n ≥ 2`, `k = 2^(2^n)` satisfies `(k^4 - 1) ∣ (2^k - 1)`. -/
theorem hasler_forward (n : Nat) (hn : 2 ≤ n) :
    let k := 2 ^ (2 ^ n)
    (k ^ 4 - 1) ∣ (2 ^ k - 1) := by
  intro k
  have hk4 : k ^ 4 = 2 ^ (2 ^ n * 4) := by
    dsimp [k]; rw [← Nat.pow_mul]
  have h4 : 2 ^ n * 4 = 2 ^ (n + 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
  rw [hk4, h4, div_pow_sub_one_iff]
  have hle := add_two_le_two_pow n hn
  rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
  have hdvd_exp : 2 ^ (n + 2) ∣ 2 ^ (n + 2 + d) := by
    rw [Nat.pow_add 2 (n + 2) d]
    exact Nat.dvd_mul_right _ _
  have hk_eq : k = 2 ^ (n + 2 + d) := by dsimp [k]; rw [hd]
  rw [hk_eq]
  exact hdvd_exp

/-- **Parity Theorem**: Every `k > 1` with `(k^4 - 1) ∣ (2^k - 1)` must be even. -/
theorem hasler_k_even (k : Nat) (hk : 1 < k) (hdvd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    2 ∣ k := by
  by_cases hpar : k % 2 = 0
  · exact Nat.dvd_of_mod_eq_zero hpar
  · exfalso
    have hk_odd : k % 2 = 1 := by omega
    have hk4_odd : (k ^ 4) % 2 = 1 := by
      rw [show k ^ 4 = k * k * k * k from by simp [Nat.pow_succ, Nat.mul_assoc]]
      simp [Nat.mul_mod, hk_odd]
    have h1 : 1 ≤ k ^ 4 := by
      have : 0 < k := by omega
      exact Nat.pow_pos this
    have hdvd2_left : 2 ∣ (k ^ 4 - 1) := Nat.dvd_of_mod_eq_zero (by omega)
    have hdvd2_right : 2 ∣ (2 ^ k - 1) := Nat.dvd_trans hdvd2_left hdvd
    have h2k_even : 2 ∣ 2 ^ k := by
      rw [show k = (k - 1) + 1 from by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    have h2k_pos : 1 ≤ 2 ^ k := two_pow_pos k
    have hmod1 : (2 ^ k - 1) % 2 = 1 := by
      have : 2 ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k_even
      omega
    have hmod0 : (2 ^ k - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2_right
    omega

/-- **Lower Bound Theorem**: Every `k > 1` with `(k^4 - 1) ∣ (2^k - 1)` satisfies `16 ≤ k`. -/
theorem hasler_k_ge_16 (k : Nat) (hk : 1 < k) (hdvd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    16 ≤ k := by
  have heven := hasler_k_even k hk hdvd
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ^ 1 < 2 ^ k := two_pow_strict_mono hk
    omega
  have hle : k ^ 4 - 1 ≤ 2 ^ k - 1 := Nat.le_of_dvd hpos hdvd
  have h1 : 1 ≤ k ^ 4 := Nat.pow_pos (by omega)
  have hk4_le : k ^ 4 ≤ 2 ^ k := by omega
  by_cases h16 : 16 ≤ k
  · exact h16
  · exfalso
    rcases heven with ⟨m, rfl⟩
    -- 2 * m ∈ {2, 4, 6, 8, 10, 12, 14}
    have hm_bound : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hm_bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hk4_le (by decide)

theorem two_pow_mod_five_of_mod4 (k : Nat) :
    (2 ^ k) % 5 = (2 ^ (k % 4)) % 5 := by
  have hdiv : k = 4 * (k / 4) + (k % 4) := (Nat.div_add_mod k 4).symm
  conv => lhs; rw [hdiv, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  have h24 : (2 ^ 4) % 5 = 1 := by decide
  rw [h24, Nat.one_pow]
  simp

/-- **Modular Dichotomy Theorem**:
    Any `k > 1` with `(k^4 - 1) ∣ (2^k - 1)` must satisfy `4 ∣ k ∨ 10 ∣ k`. -/
theorem hasler_mod5_mod4_dichotomy (k : Nat) (hk : 1 < k) (hdvd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    4 ∣ k ∨ 10 ∣ k := by
  have heven := hasler_k_even k hk hdvd
  by_cases h5 : 5 ∣ k
  · right
    rcases heven with ⟨a, ha⟩
    rcases h5 with ⟨b, hb⟩
    have : k % 10 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  · left
    have hk5_ne : k % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
    have hk4_mod5 : (k ^ 4) % 5 = 1 := by
      rw [show k ^ 4 = k * k * k * k from by simp [Nat.pow_succ, Nat.mul_assoc]]
      rw [Nat.mul_mod, Nat.mul_mod (k * k), Nat.mul_mod k]
      have hm : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rcases hm with h | h | h | h <;> simp [h]
    have h1 : 1 ≤ k ^ 4 := Nat.pow_pos (by omega)
    have hdvd5_left : 5 ∣ (k ^ 4 - 1) := Nat.dvd_of_mod_eq_zero (by omega)
    have hdvd5_right : 5 ∣ (2 ^ k - 1) := Nat.dvd_trans hdvd5_left hdvd
    have h2k_pos : 1 ≤ 2 ^ k := two_pow_pos k
    have h2k_mod5 : (2 ^ k) % 5 = 1 := by
      have : (2 ^ k - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd5_right
      omega
    rw [two_pow_mod_five_of_mod4] at h2k_mod5
    have heven_mod4 : k % 4 = 0 ∨ k % 4 = 2 := by
      rcases heven with ⟨m, rfl⟩; omega
    rcases heven_mod4 with h0 | h2
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h2] at h2k_mod5
      simp at h2k_mod5

theorem dvd_two_pow_is_pow {x m : Nat} (hx : 0 < x) (hdvd : x ∣ 2 ^ m) :
    ∃ n ≤ m, x = 2 ^ n := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hdvd
    have hx1 : x = 1 := Nat.eq_one_of_dvd_one hdvd
    exact ⟨0, Nat.le_refl 0, hx1⟩
  | succ k ih =>
    by_cases hx1 : x = 1
    · exact ⟨0, Nat.zero_le _, hx1⟩
    · by_cases hx_even : 2 ∣ x
      · rcases hx_even with ⟨y, rfl⟩
        have hy_pos : 0 < y := by omega
        rw [Nat.pow_succ, Nat.mul_comm _ 2] at hdvd
        have hy_dvd : y ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
        rcases ih hy_pos hy_dvd with ⟨n, hn, rfl⟩
        exact ⟨n + 1, Nat.succ_le_succ hn, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · exfalso
        -- Odd x > 1 cannot divide 2^(k+1)
        rcases hdvd with ⟨q, hq⟩
        -- Since x is odd, q must be even? Actually if x | 2^(k+1) and ¬(2 | x), then x | 2^k by Euclid's lemma!
        -- Prove directly: x * q = 2 * 2^k, x odd => 2 | q
        have hq_even : 2 ∣ q := by
          have : (x * q) % 2 = (2 ^ (k + 1)) % 2 := by rw [hq]
          have h2k1 : (2 ^ (k + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
          have hx_mod : x % 2 = 1 := by omega
          rw [Nat.mul_mod, hx_mod, Nat.one_mul, Nat.mod_mod] at this
          exact Nat.dvd_of_mod_eq_zero (by omega)
        rcases hq_even with ⟨q', rfl⟩
        have hxq' : 2 ^ k = x * q' := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_left_comm] at hq
          exact Nat.eq_of_mul_eq_mul_left (by decide) hq
        have hx_dvd_k : x ∣ 2 ^ k := ⟨q', hxq'⟩
        rcases ih hx hx_dvd_k with ⟨n, _, hxn⟩
        subst hxn
        by_cases hn0 : n = 0
        · subst hn0; exact hx1 rfl
        · have : 2 ∣ 2 ^ n := by
            rw [show n = (n - 1) + 1 from by omega, Nat.pow_succ]
            exact Nat.dvd_mul_left _ _
          exact hx_even this

/-- **Power-of-Two Characterization**:
    For all `a ≥ 1`, let `k = 2^a`. Then `(k^4 - 1) ∣ (2^k - 1)` if and only if `a = 2^n` for some `n ≥ 2`. -/
theorem hasler_power_of_two_iff (a : Nat) (ha : 1 ≤ a) :
    let k := 2 ^ a
    (k ^ 4 - 1) ∣ (2 ^ k - 1) ↔ ∃ n ≥ 2, a = 2 ^ n := by
  intro k
  constructor
  · intro hdvd
    have hk4 : k ^ 4 = 2 ^ (4 * a) := by
      dsimp [k]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hk4, div_pow_sub_one_iff] at hdvd
    have ha_dvd : a ∣ 2 ^ a := Nat.dvd_trans (Nat.dvd_mul_left a 4) hdvd
    rcases dvd_two_pow_is_pow (by omega) ha_dvd with ⟨n, _, rfl⟩
    have hn2 : 2 ≤ n := by
      by_cases h0 : n = 0
      · subst h0; simp [k] at hdvd
      · by_cases h1 : n = 1
        · subst h1; simp [k] at hdvd
        · omega
    exact ⟨n, hn2, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact hasler_forward n hn

end HaslerA001146
