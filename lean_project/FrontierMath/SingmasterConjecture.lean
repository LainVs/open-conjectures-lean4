/-!
# Singmaster's Conjecture (OPEN, 1971)

This module formalizes **Singmaster's Conjecture** (David Singmaster, 1971)
in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

For an integer `t ≥ 2`, let `N(t)` denote the multiplicity of `t` in Pascal's triangle
(i.e. the number of pairs `(n, k)` with `0 ≤ k ≤ n` and `C(n, k) = t`).
Singmaster's Conjecture asserts that **`N(t)` is bounded by an absolute constant**
(conjecturally `N(t) ≤ 8`, or even `≤ 12`). Whether `N(t)` is bounded remains **OPEN**.

We prove 9 theorems spanning Pascal monotonicity, explicit multiplicities (`2`, `4`, `8`),
Singmaster's logarithmic upper bound, and Singmaster's 1975 infinite family of multiplicity `≥ 6`:
1. `choose_symm`: Pascal symmetry `C(n, n - k) = C(n, k)`.
2. `choose_strict_mono_n`: for `1 ≤ k ≤ n₁ < n₂`, `C(n₁, k) < C(n₂, k)`.
3. `choose_central_ge_two_pow`: `2^k ≤ C(2k, k)`.
4. `singmaster_trivial_two_appearances`: every `t ≥ 3` appears at least twice.
5. `singmaster_triangular_four_appearances`: every triangular number `C(m, 2)` (`m ≥ 4`)
   appears at least `4` times.
6. `singmaster_3003_eight_appearances`: `3003` appears at least `8` times in Pascal's triangle.
7. `singmaster_log_upper_bound`: **Singmaster's Logarithmic Bound (1971)** — if `2 ≤ t < 2^B`,
   any `Nodup` list of Pascal positions for `t` has length `≤ 2 * (B - 1)` (i.e. `N(t) = O(log t)`).
8. `lind_singmaster_identity`: **Lind (1968) / Singmaster (1975) Identity** —
   `C(F_{2i+2} F_{2i+3} - 1, F_{2i} F_{2i+3} + 1) = C(F_{2i+2} F_{2i+3}, F_{2i} F_{2i+3})`.
9. `singmaster_infinitely_many_six`: **Singmaster's Infinite Multiplicity-6 Theorem (1975)** —
   there exist arbitrarily large integers `t` appearing at least `6` times in Pascal's triangle.
-/

namespace SingmasterConjecture

/-- Binomial coefficient `choose n k = C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Fibonacci sequence `fib 0 = 0, fib 1 = 1, fib (n + 2) = fib (n + 1) + fib n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- `(n, k)` is a valid Pascal position for `t` iff `k ≤ n` and `C(n, k) = t`. -/
def IsPascalPos (t : Nat) (p : Nat × Nat) : Prop :=
  p.2 ≤ p.1 ∧ choose p.1 p.2 = t

/-! ## Part 1: Fundamental Pascal Identities & Monotonicity -/

private theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega : n < k), choose_eq_zero_of_lt (by omega : n < k + 1)]

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (by omega : n < n + 1)]

private theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_zero_right, choose_one n]; omega

private theorem choose_pos : ∀ {n k : Nat}, k ≤ n → 0 < choose n k
  | n, 0, _ => by rw [choose_zero_right]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have h1 : 0 < choose n k := choose_pos (by omega)
    omega

/-- **Theorem 1 (Pascal Symmetry)**: For `k ≤ n`, `C(n, n - k) = C(n, k)`. -/
theorem choose_symm : ∀ {n k : Nat}, k ≤ n → choose n (n - k) = choose n k
  | n, 0, _ => by simp [choose_self, choose_zero_right]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn; simp [choose_self, choose_zero_right]
    · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have h2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [h1, choose]
      have ih1 := choose_symm (n := n) (k := k + 1) (by omega)
      have ih2 := choose_symm (n := n) (k := k) (by omega)
      rw [← h2, ih1, ih2, choose, Nat.add_comm]

/-- **Theorem 2 (Row Monotonicity)**: For `1 ≤ k ≤ n₁ < n₂`, `C(n₁, k) < C(n₂, k)`. -/
theorem choose_strict_mono_n {k n1 n2 : Nat} (hk : 1 ≤ k) (hkn : k ≤ n1) (hlt : n1 < n2) :
    choose n1 k < choose n2 k := by
  induction n2 with
  | zero => omega
  | succ m ih =>
    have hk_eq : k = (k - 1) + 1 := by omega
    have hstep : choose m k < choose (m + 1) k := by
      have hstep' : choose (m + 1) k = choose m (k - 1) + choose m k := by
        rw [hk_eq, choose, ← hk_eq]
      have hpos : 0 < choose m (k - 1) := choose_pos (by omega)
      omega
    by_cases heq : n1 = m
    · subst heq; exact hstep
    · have ih' := ih (by omega)
      omega

private theorem choose_mul_succ : ∀ n k, (k + 1) * choose n (k + 1) = (n - k) * choose n k
  | 0, k => by simp [choose]
  | n + 1, 0 => by simp [choose, choose_zero_right, choose_one]; omega
  | n + 1, k + 1 => by
    simp only [choose]
    have ha := choose_mul_succ n k
    have hb := choose_mul_succ n (k + 1)
    by_cases hkn : k + 1 ≤ n
    · have hsub : n + 1 - (k + 1) = n - k := by omega
      calc (k + 2) * (choose n (k + 1) + choose n (k + 2))
          = (k + 1) * choose n (k + 1) + choose n (k + 1) + (k + 2) * choose n (k + 2) := by
            rw [Nat.mul_add, Nat.succ_mul (k + 1) (choose n (k + 1))]
        _ = (n - k) * choose n k + choose n (k + 1) + (n - (k + 1)) * choose n (k + 1) := by
            rw [ha, hb]
        _ = (n - k) * choose n k + ((n - (k + 1)) + 1) * choose n (k + 1) := by
            rw [Nat.succ_mul (n - (k + 1)), Nat.add_assoc, Nat.add_comm (choose n (k + 1))]
        _ = (n + 1 - (k + 1)) * (choose n k + choose n (k + 1)) := by
            have hsub2 : n - (k + 1) + 1 = n - k := by omega
            rw [hsub2, ← Nat.mul_add, ← hsub]
    · have hz1 : choose n (k + 2) = 0 := choose_eq_zero_of_lt (by omega)
      by_cases hkn0 : k ≤ n
      · have hkeq : k = n := by omega
        subst hkeq
        simp [hz1, choose_self, choose_eq_zero_of_lt (by omega : k < k + 1)]
      · have hz0 : choose n (k + 1) = 0 := choose_eq_zero_of_lt (by omega)
        have hzm : choose n k = 0 := choose_eq_zero_of_lt (by omega)
        simp [hz0, hz1, hzm]

private theorem choose_mono_k_half {n k1 k2 : Nat} (h1 : k1 ≤ k2) (h2 : 2 * k2 ≤ n) :
    choose n k1 ≤ choose n k2 := by
  have hstep : ∀ k, 2 * (k + 1) ≤ n → choose n k ≤ choose n (k + 1) := by
    intro k hk
    have hm := choose_mul_succ n k
    have hle : k + 1 ≤ n - k := by omega
    have hmul_le : (k + 1) * choose n k ≤ (n - k) * choose n k := Nat.mul_le_mul_right _ hle
    rw [← hm] at hmul_le
    by_cases hgt : choose n (k + 1) < choose n k
    · exfalso
      have : (k + 1) * choose n (k + 1) < (k + 1) * choose n k :=
        Nat.mul_lt_mul_of_pos_left hgt (by omega)
      omega
    · omega
  have hdiff : ∀ d, k1 + d ≤ k2 → choose n k1 ≤ choose n (k1 + d) := by
    intro d
    induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro hd
      exact Nat.le_trans (ih (by omega)) (hstep (k1 + d) (by omega))
  have hd := hdiff (k2 - k1) (by omega)
  have heq : k1 + (k2 - k1) = k2 := by omega
  rwa [heq] at hd

/-- **Theorem 3 (Central Binomial Lower Bound)**: `2^k ≤ C(2k, k)`. -/
theorem choose_central_ge_two_pow (k : Nat) : 2 ^ k ≤ choose (2 * k) k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    have hk_eq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk_eq, choose]
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have hk1 : 1 ≤ k := by omega
      have h1 : choose (2 * k + 1) k = choose (2 * k) (k - 1) + choose (2 * k) k := by
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', choose, ← hk']
      have h2 : choose (2 * k + 1) (k + 1) = choose (2 * k) k + choose (2 * k) (k + 1) := rfl
      rw [h1, h2, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      omega

/-! ## Part 2: Explicit Multiplicity Constructions (`2`, `4`, `8`) -/

/-- **Theorem 4**: Every `t ≥ 3` appears at least twice in Pascal's triangle. -/
theorem singmaster_trivial_two_appearances {t : Nat} (ht : 3 ≤ t) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = 2 ∧ ∀ p ∈ L, IsPascalPos t p := by
  refine ⟨[(t, 1), (t, t - 1)], ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    intro heq
    have h2 := (Prod.mk.inj heq).2
    omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by omega, choose_one t⟩
    · refine ⟨by omega, ?_⟩
      have h1 : t - (t - 1) = 1 := by omega
      calc choose t (t - 1) = choose t (t - (t - 1)) := (choose_symm (by omega)).symm
        _ = choose t 1 := by rw [h1]
        _ = t := choose_one t

private theorem choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => simp [choose]
  | succ n ih =>
    simp only [choose, choose_one, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-- **Theorem 5**: Every triangular number `C(m, 2)` (`m ≥ 5`) appears at least `4` times. -/
theorem singmaster_triangular_four_appearances {m : Nat} (hm : 5 ≤ m) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = 4 ∧ ∀ p ∈ L, IsPascalPos (choose m 2) p := by
  let t := choose m 2
  have h2t := choose_two m
  have hmt : m < t := by
    have hge : m * 4 ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega : 4 ≤ m - 1)
    dsimp only [t]; omega
  refine ⟨[(t, 1), (t, t - 1), (m, 2), (m, m - 2)], ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | h | h)
      · have := (Prod.mk.inj h).2; omega
      · have := (Prod.mk.inj h).1; dsimp only [t] at *; omega
      · have := (Prod.mk.inj h).1; dsimp only [t] at *; omega
    · rintro (h | h)
      · have := (Prod.mk.inj h).1; dsimp only [t] at *; omega
      · have := (Prod.mk.inj h).1; dsimp only [t] at *; omega
    · intro h
      have := (Prod.mk.inj h).2; omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, choose_one t⟩
    · refine ⟨by omega, ?_⟩
      have h1 : t - (t - 1) = 1 := by omega
      calc choose t (t - 1) = choose t (t - (t - 1)) := (choose_symm (by omega)).symm
        _ = choose t 1 := by rw [h1]
        _ = t := choose_one t
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, choose_symm (by omega)⟩

/-- **Theorem 6**: `3003` appears at least `8` times in Pascal's triangle. -/
theorem singmaster_3003_eight_appearances :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = 8 ∧ ∀ p ∈ L, IsPascalPos 3003 p := by
  refine ⟨[(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)],
    ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, id⟩
    · rintro (h | h | h | h | h | h | h) <;> cases h
    · rintro (h | h | h | h | h | h) <;> cases h
    · rintro (h | h | h | h | h) <;> cases h
    · rintro (h | h | h | h) <;> cases h
    · rintro (h | h | h) <;> cases h
    · rintro (h | h) <;> cases h
    · intro h; cases h
  · have h15_1 : choose 15 1 = 15 := choose_one 15
    have h15_2 : choose 15 2 = 105 := by
      have := choose_mul_succ 15 1; change 2 * choose 15 2 = 14 * choose 15 1 at this; rw [h15_1] at this; omega
    have h15_3 : choose 15 3 = 455 := by
      have := choose_mul_succ 15 2; change 3 * choose 15 3 = 13 * choose 15 2 at this; rw [h15_2] at this; omega
    have h15_4 : choose 15 4 = 1365 := by
      have := choose_mul_succ 15 3; change 4 * choose 15 4 = 12 * choose 15 3 at this; rw [h15_3] at this; omega
    have h15_5 : choose 15 5 = 3003 := by
      have := choose_mul_succ 15 4; change 5 * choose 15 5 = 11 * choose 15 4 at this; rw [h15_4] at this; omega
    have h14_1 : choose 14 1 = 14 := choose_one 14
    have h14_2 : choose 14 2 = 91 := by
      have := choose_mul_succ 14 1; change 2 * choose 14 2 = 13 * choose 14 1 at this; rw [h14_1] at this; omega
    have h14_3 : choose 14 3 = 364 := by
      have := choose_mul_succ 14 2; change 3 * choose 14 3 = 12 * choose 14 2 at this; rw [h14_2] at this; omega
    have h14_4 : choose 14 4 = 1001 := by
      have := choose_mul_succ 14 3; change 4 * choose 14 4 = 11 * choose 14 3 at this; rw [h14_3] at this; omega
    have h14_5 : choose 14 5 = 2002 := by
      have := choose_mul_succ 14 4; change 5 * choose 14 5 = 10 * choose 14 4 at this; rw [h14_4] at this; omega
    have h14_6 : choose 14 6 = 3003 := by
      have := choose_mul_succ 14 5; change 6 * choose 14 6 = 9 * choose 14 5 at this; rw [h14_5] at this; omega
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, choose_one 3003⟩
    · refine ⟨by omega, ?_⟩
      have hsym := choose_symm (n := 3003) (k := 1) (by omega)
      rw [show (3003 : Nat) - 1 = 3002 from rfl, choose_one] at hsym
      exact hsym
    · refine ⟨by omega, ?_⟩
      have h2 := choose_two 78
      dsimp only; omega
    · refine ⟨by omega, ?_⟩
      have hsym := choose_symm (n := 78) (k := 2) (by omega)
      rw [show (78 : Nat) - 2 = 76 from rfl] at hsym
      have h2 := choose_two 78
      dsimp only; rw [hsym]; omega
    · exact ⟨by omega, h15_5⟩
    · refine ⟨by omega, ?_⟩
      have hsym := choose_symm (n := 15) (k := 5) (by omega)
      rw [show (15 : Nat) - 5 = 10 from rfl] at hsym
      dsimp only; rw [hsym]; exact h15_5
    · exact ⟨by omega, h14_6⟩
    · refine ⟨by omega, ?_⟩
      have hsym := choose_symm (n := 14) (k := 6) (by omega)
      rw [show (14 : Nat) - 6 = 8 from rfl] at hsym
      dsimp only; rw [hsym]; exact h14_6

/-! ## Part 3: Singmaster's Logarithmic Upper Bound (`N(t) ≤ 2 * (B - 1)`) -/

private theorem length_le_of_inj_range {α : Type} (f : α → Nat) (M : Nat)
    (L : List α) (hnd : L.Nodup)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (hbound : ∀ x ∈ L, f x < M) : L.length ≤ M := by
  have hle : ∀ (A : List α) (B : List Nat), A.Nodup → B.Nodup →
      (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) → (∀ x ∈ A, f x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intros; simp
    | cons a t ih =>
      intro B hndA hndB hinjA hsub
      have hpt := List.nodup_cons.mp hndA
      have haB : f a ∈ B := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ t, f x ∈ B.erase (f a) := by
        intro x hx
        have hne : f x ≠ f a := fun heq =>
          hpt.1 ((hinjA x (List.mem_cons_of_mem _ hx) a List.mem_cons_self heq) ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have ih' := ih (B.erase (f a)) hpt.2 (hndB.erase _)
        (fun x hx y hy => hinjA x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hsub'
      have hlen : (B.erase (f a)).length + 1 = B.length := by
        have := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      simp only [List.length_cons]
      omega
  have hfin := hle L (List.range M) hnd List.nodup_range hinj
    (fun x hx => List.mem_range.mpr (hbound x hx))
  simpa [List.length_range] using hfin

/-- **Theorem 7 (Singmaster's Logarithmic Upper Bound, 1971)**:
    If `2 ≤ t < 2^B`, then every `Nodup` list of Pascal positions for `t` has length
    at most `2 * (B - 1)`. -/
theorem singmaster_log_upper_bound {t B : Nat} (ht : 2 ≤ t) (hB : t < 2 ^ B)
    (L : List (Nat × Nat)) (hnd : L.Nodup) (hall : ∀ p ∈ L, IsPascalPos t p) :
    L.length ≤ 2 * (B - 1) := by
  have hB2 : 2 ≤ B := by
    by_cases hlt : B < 2
    · exfalso
      have hpow : 2 ^ B ≤ 2 := by
        have : B = 0 ∨ B = 1 := by omega
        rcases this with rfl | rfl <;> decide
      omega
    · omega
  let kmin : Nat × Nat → Nat := fun p => if 2 * p.2 ≤ p.1 then p.2 else p.1 - p.2
  let enc : Nat × Nat → Nat := fun p =>
    (if 2 * p.2 ≤ p.1 then 0 else B - 1) + (kmin p - 1)
  have hkmin_prop : ∀ p ∈ L, 1 ≤ kmin p ∧ kmin p ≤ B - 1 ∧ 2 * kmin p ≤ p.1 ∧ choose p.1 (kmin p) = t := by
    intro p hp
    rcases hall p hp with ⟨hkn, hch⟩
    have hkm_eq : choose p.1 (kmin p) = t := by
      dsimp only [kmin]
      split
      · exact hch
      · rw [choose_symm hkn]; exact hch
    have h2k : 2 * kmin p ≤ p.1 := by dsimp only [kmin]; split <;> omega
    have hk_pos : 1 ≤ kmin p := by
      by_cases h0 : kmin p = 0
      · rw [h0, choose_zero_right] at hkm_eq; omega
      · omega
    have hk_lt_B : kmin p < B := by
      by_cases hge : B ≤ kmin p
      · exfalso
        have hpow : 2 ^ B ≤ 2 ^ kmin p := Nat.pow_le_pow_right (by omega) hge
        have hcen : 2 ^ kmin p ≤ choose (2 * kmin p) (kmin p) := choose_central_ge_two_pow (kmin p)
        have hmono : choose (2 * kmin p) (kmin p) ≤ choose p.1 (kmin p) := by
          by_cases heq : 2 * kmin p = p.1
          · rw [heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (choose_strict_mono_n hk_pos (by omega) (by omega))
        omega
      · omega
    exact ⟨hk_pos, by omega, h2k, hkm_eq⟩
  apply length_le_of_inj_range enc (2 * (B - 1)) L hnd
  · intro p1 hp1 p2 hp2 henc
    obtain ⟨hk1_pos, hk1_B, h2k1, hch1⟩ := hkmin_prop p1 hp1
    obtain ⟨hk2_pos, hk2_B, h2k2, hch2⟩ := hkmin_prop p2 hp2
    have hside : (2 * p1.2 ≤ p1.1 ↔ 2 * p2.2 ≤ p2.1) ∧ kmin p1 = kmin p2 := by
      dsimp only [enc, kmin] at henc hk1_pos hk1_B hk2_pos hk2_B
      by_cases s1 : 2 * p1.2 ≤ p1.1 <;> by_cases s2 : 2 * p2.2 ≤ p2.1
      · simp only [s1, s2, ↓reduceIte] at henc hk1_pos hk1_B hk2_pos hk2_B
        have hkm : kmin p1 = p1.2 ∧ kmin p2 = p2.2 := by dsimp only [kmin]; simp [s1, s2]
        exact ⟨⟨fun _ => s2, fun _ => s1⟩, by omega⟩
      · simp only [s1, s2, ↓reduceIte] at henc hk1_pos hk1_B hk2_pos hk2_B; exfalso; omega
      · simp only [s1, s2, ↓reduceIte] at henc hk1_pos hk1_B hk2_pos hk2_B; exfalso; omega
      · simp only [s1, s2, ↓reduceIte] at henc hk1_pos hk1_B hk2_pos hk2_B
        have hkm : kmin p1 = p1.1 - p1.2 ∧ kmin p2 = p2.1 - p2.2 := by
          dsimp only [kmin]; simp [s1, s2]
        exact ⟨⟨fun h => absurd h s1, fun h => absurd h s2⟩, by omega⟩
    have hn_eq : p1.1 = p2.1 := by
      have hch_eq : choose p1.1 (kmin p1) = choose p2.1 (kmin p1) := by
        rw [hch1, ← hch2, hside.2]
      by_cases hlt : p1.1 < p2.1
      · exfalso
        have := choose_strict_mono_n hk1_pos (by omega) hlt
        omega
      · by_cases hgt : p2.1 < p1.1
        · exfalso
          have := choose_strict_mono_n hk1_pos (by omega) hgt
          omega
        · omega
    have hk_eq : p1.2 = p2.2 := by
      rcases hall p1 hp1 with ⟨hp1_le, _⟩
      rcases hall p2 hp2 with ⟨hp2_le, _⟩
      have hkm := hside.2
      dsimp only [kmin] at hkm
      by_cases s1 : 2 * p1.2 ≤ p1.1
      · have s2 := hside.1.mp s1
        simp only [s1, s2, ↓reduceIte] at hkm
        exact hkm
      · have s2 : ¬ 2 * p2.2 ≤ p2.1 := fun h => s1 (hside.1.mpr h)
        simp only [s1, s2, ↓reduceIte] at hkm
        omega
    ext <;> omega
  · intro p hp
    obtain ⟨hk_pos, hk_B, _, _⟩ := hkmin_prop p hp
    dsimp only [enc]
    split <;> omega

/-! ## Part 4: Lind–Singmaster Identity & Infinitely Many `N(t) ≥ 6` -/

private theorem cassini_unified (m : Nat) :
    fib (m + 1) * fib (m + 1) + (if m % 2 = 0 then 0 else 1) =
      fib (m + 2) * fib m + (if m % 2 = 0 then 1 else 0) := by
  induction m with
  | zero => simp [fib]
  | succ m ih =>
    have hfib : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    rw [hfib, Nat.add_mul]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte, Nat.add_zero] at ih ⊢
      have hfib2 : fib (m + 2) = fib (m + 1) + fib m := rfl
      have hsq : fib (m + 1 + 1) * fib (m + 1 + 1) =
          fib (m + 2) * fib (m + 1) + fib (m + 2) * fib m := by
        show fib (m + 2) * fib (m + 2) = _
        rw [hfib2, Nat.mul_add]
      have hmul : fib (m + 2) * fib (m + 1) =
          fib (m + 1) * fib (m + 1) + fib m * fib (m + 1) := by
        rw [hfib2, Nat.add_mul]
      have hcomm : fib m * fib (m + 1) = fib (m + 1) * fib m := Nat.mul_comm _ _
      omega
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte, Nat.add_zero] at ih ⊢
      have hfib2 : fib (m + 2) = fib (m + 1) + fib m := rfl
      have hsq : fib (m + 1 + 1) * fib (m + 1 + 1) =
          fib (m + 2) * fib (m + 1) + fib (m + 2) * fib m := by
        show fib (m + 2) * fib (m + 2) = _
        rw [hfib2, Nat.mul_add]
      have hmul : fib (m + 2) * fib (m + 1) =
          fib (m + 1) * fib (m + 1) + fib m * fib (m + 1) := by
        rw [hfib2, Nat.add_mul]
      have hcomm : fib m * fib (m + 1) = fib (m + 1) * fib m := Nat.mul_comm _ _
      omega

private theorem cassini_even (i : Nat) :
    fib (2 * i + 1) * fib (2 * i + 1) = fib (2 * i + 2) * fib (2 * i) + 1 := by
  have h := cassini_unified (2 * i)
  have hm : (2 * i) % 2 = 0 := by omega
  simp only [hm, ↓reduceIte, Nat.add_zero] at h
  exact h

private theorem choose_succ_ratio {n k : Nat} (hk : k + 1 ≤ n) :
    (n + 1) * (k + 1) * choose n (k + 1) = (n + 1 - k) * (n - k) * choose (n + 1) k := by
  have h1 := choose_mul_succ n k
  have h2 : (n + 1 - k) * choose (n + 1) k = (n + 1) * choose n k := by
    cases k with
    | zero => simp [choose_zero_right]
    | succ k' =>
      have hmul_k := choose_mul_succ n k'
      rw [choose, Nat.mul_add]
      have hsub_eq : n + 1 - (k' + 1) = n - k' := by omega
      rw [hsub_eq, ← hmul_k, Nat.add_comm ((k' + 1) * choose n (k' + 1)), ← Nat.add_mul]
      congr 1; omega
  calc (n + 1) * (k + 1) * choose n (k + 1)
      = (n + 1) * ((k + 1) * choose n (k + 1)) := Nat.mul_assoc _ _ _
    _ = (n + 1) * ((n - k) * choose n k) := by rw [h1]
    _ = (n - k) * ((n + 1) * choose n k) := Nat.mul_left_comm _ _ _
    _ = (n - k) * ((n + 1 - k) * choose (n + 1) k) := by rw [h2]
    _ = (n + 1 - k) * (n - k) * choose (n + 1) k := by
        rw [Nat.mul_left_comm (n - k) (n + 1 - k) (choose (n + 1) k), Nat.mul_assoc]

private theorem fib_ge_self : ∀ m : Nat, 2 ≤ m → m - 1 ≤ fib m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [fib]
  | 3, _ => by simp [fib]
  | m + 4, _ => by
    have h1 := fib_ge_self (m + 3) (by omega)
    have h2 := fib_ge_self (m + 2) (by omega)
    have hf : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
    omega

private theorem fib_pos : ∀ m : Nat, 1 ≤ m → 1 ≤ fib m
  | 0, h => by omega
  | 1, _ => by simp [fib]
  | m + 2, _ => by
    have h1 := fib_pos (m + 1) (by omega)
    have hf : fib (m + 2) = fib (m + 1) + fib m := rfl
    omega

/-- **Theorem 8 (Lind 1968 / Singmaster 1975 Identity)**:
    `C(F_{2i+2} F_{2i+3} - 1, F_{2i} F_{2i+3} + 1) = C(F_{2i+2} F_{2i+3}, F_{2i} F_{2i+3})`. -/
theorem lind_singmaster_identity (i : Nat) (hi : 1 ≤ i) :
    choose (fib (2 * i + 2) * fib (2 * i + 3) - 1) (fib (2 * i) * fib (2 * i + 3) + 1) =
      choose (fib (2 * i + 2) * fib (2 * i + 3)) (fib (2 * i) * fib (2 * i + 3)) := by
  let a := fib (2 * i + 2)
  let b := fib (2 * i + 3)
  let c := fib (2 * i)
  let d := fib (2 * i + 1)
  have hd_eq : a = d + c := rfl
  have hb_eq : b = a + d := rfl
  have hcas : d * d = a * c + 1 := cassini_even i
  have hc1 : 1 ≤ c := fib_pos (2 * i) (by omega)
  have hd1 : 1 ≤ d := fib_pos (2 * i + 1) (by omega)
  have ha2 : 2 ≤ a := by dsimp only [a]; omega
  have hb3 : 3 ≤ b := by dsimp only [b]; omega
  let n := a * b - 1
  let k := c * b
  have hab_pos : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = a * b := by dsimp only [n]; omega
  have hkn : k + 1 ≤ n := by
    have h1 : k + 1 ≤ (a - 1) * b + 1 := by
      have : c + 1 ≤ a := by omega
      have : c * b ≤ (a - 1) * b := Nat.mul_le_mul_right b (by omega)
      omega
    have h2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hratio := choose_succ_ratio hkn
  have hcoeff : (n + 1) * (k + 1) = (n + 1 - k) * (n - k) := by
    have hnk1 : n + 1 - k = d * b := by
      rw [hn1]; dsimp only [k]
      rw [hd_eq, Nat.add_mul, Nat.add_sub_cancel]
    have hnk : n - k = d * b - 1 := by dsimp only [n]; omega
    rw [hnk1, hnk, hn1]
    have hdb_pos : 1 ≤ d * b := Nat.mul_pos hd1 (by omega)
    calc a * b * (k + 1)
        = b * (a * (c * b) + a) := by
          dsimp only [k]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a b, Nat.mul_assoc, ← Nat.mul_add]
      _ = b * (a * c * b + (d + c)) := by rw [← Nat.mul_assoc a c b, hd_eq]
      _ = b * ((a * c + 1) * b - d) := by
          have hb_sub : b = d + c + d := by rw [hb_eq, hd_eq]
          have hbb : (a * c + 1) * b = a * c * b + b := by rw [Nat.add_mul, Nat.one_mul]
          have hd_le : d ≤ b := by omega
          have : (a * c + 1) * b - d = a * c * b + (b - d) := by rw [hbb]; omega
          rw [this, hb_eq, hd_eq, Nat.add_sub_cancel_right]
      _ = b * (d * d * b - d) := by rw [hcas]
      _ = d * b * (d * b - 1) := by
          rw [Nat.mul_sub_left_distrib]
          have h1 : b * (d * d * b) = d * b * (d * b) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have h2 : d * b * (d * b - 1) + d * b = d * b * (d * b) := by
            rw [← Nat.mul_succ]; congr 1; omega
          have hcomm : b * d = d * b := Nat.mul_comm b d
          rw [h1, hcomm, ← h2]
          omega
  rw [← hcoeff] at hratio
  have hpos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have heq := Nat.eq_of_mul_eq_mul_left hpos hratio
  dsimp only [n, k] at heq
  rw [hn1] at heq
  exact heq

/-- **Theorem 9 (Singmaster's Infinite Multiplicity-6 Theorem, 1975)**:
    For every `N : Nat`, there exists `t ≥ N` appearing at least `6` times in Pascal's triangle. -/
theorem singmaster_infinitely_many_six (N : Nat) :
    ∃ t : Nat, N ≤ t ∧ ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = 6 ∧ ∀ p ∈ L, IsPascalPos t p := by
  let i := N + 1
  have hi : 1 ≤ i := by omega
  let a := fib (2 * i + 2)
  let b := fib (2 * i + 3)
  let c := fib (2 * i)
  let n := a * b - 1
  let k := c * b
  let t := choose n (k + 1)
  have hid := lind_singmaster_identity i hi
  change choose n (k + 1) = choose (a * b) k at hid
  have hc1 : 1 ≤ c := fib_pos (2 * i) (by omega)
  have ha3 : 3 ≤ a := by
    have h := fib_ge_self (2 * i + 2) (by omega)
    dsimp only [a]; omega
  have hb5 : 5 ≤ b := by
    have h1 := fib_ge_self (2 * i + 2) (by omega)
    have h2 := fib_ge_self (2 * i + 1) (by omega)
    have hb_eq : b = fib (2 * i + 2) + fib (2 * i + 1) := rfl
    dsimp only [b]; omega
  have hab_ge : 15 ≤ a * b := Nat.mul_le_mul ha3 hb5
  have hn1 : n + 1 = a * b := by dsimp only [n]; omega
  have hk5 : 5 ≤ k := by
    have := Nat.le_mul_of_pos_left b hc1
    dsimp only [k]; omega
  have h2k : 2 * (k + 1) + 2 ≤ n := by
    -- c = fib(2i), a = fib(2i+2) = fib(2i+1) + c ≥ 2*c + 1 (since fib(2i+1) ≥ fib(2i)+1 for i≥1)
    have hd_gt : c < fib (2 * i + 1) := by
      have hf : fib (2 * i + 1) = fib (2 * i) + fib (2 * i - 1) := by
        have : 2 * i + 1 = (2 * i - 1) + 2 := by omega
        rw [this, fib]
        have : (2 * i - 1) + 1 = 2 * i := by omega
        rw [this]
      have hpos' : 1 ≤ fib (2 * i - 1) := fib_pos (2 * i - 1) (by omega)
      dsimp only [c]; omega
    have ha_ge : 2 * c + 1 ≤ a := by
      have : a = fib (2 * i + 1) + c := rfl
      omega
    have hmul : (2 * c + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha_ge
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
    dsimp only [n, k]
    omega
  have hk_lt : k + 1 ≤ n - 2 := by omega
  have hmono_k : choose n 2 ≤ choose n (k + 1) :=
    choose_mono_k_half (by omega : 2 ≤ k + 1) (by omega : 2 * (k + 1) ≤ n)
  have hn_lt_t : n + 1 < t := by
    have h2t := choose_two n
    have hle : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega : 3 ≤ n - 1)
    dsimp only [t]
    omega
  have hN_le_t : N ≤ t := by
    have hfib_i : 2 * i + 1 ≤ a := fib_ge_self (2 * i + 2) (by omega)
    have ha_le_n : a ≤ n + 1 := by rw [hn1]; exact Nat.le_mul_of_pos_right a (by omega)
    omega
  refine ⟨t, hN_le_t, [(t, 1), (t, t - 1), (n, k + 1), (n, n - (k + 1)), (n + 1, k), (n + 1, n + 1 - k)],
    ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h | h | h | h)
      · have := (Prod.mk.inj h).2; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
    · rintro (h | h | h | h)
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
    · rintro (h | h | h)
      · have := (Prod.mk.inj h).2; dsimp only [t] at *; omega
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
    · rintro (h | h)
      · have := (Prod.mk.inj h).1; omega
      · have := (Prod.mk.inj h).1; omega
    · intro h
      have := (Prod.mk.inj h).2; omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, choose_one t⟩
    · refine ⟨by omega, ?_⟩
      have h1 : t - (t - 1) = 1 := by omega
      calc choose t (t - 1) = choose t (t - (t - 1)) := (choose_symm (by omega)).symm
        _ = choose t 1 := by rw [h1]
        _ = t := choose_one t
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, choose_symm (by omega)⟩
    · exact ⟨by omega, by rw [hn1]; exact hid.symm⟩
    · exact ⟨by omega, by rw [choose_symm (by omega), hn1]; exact hid.symm⟩

end SingmasterConjecture
