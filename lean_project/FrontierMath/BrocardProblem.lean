import FrontierMath.ChevalleyWarning

/-!
# Brocard's Problem (OPEN, 1876 / Ramanujan, 1913)

This module formalizes **Brocard's Problem** (Henri Brocard 1876 / Srinivasa Ramanujan 1913)
in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

The problem asks for all integer pairs `(n, m)` satisfying
`n! + 1 = m²`.
Only three pairs — the **Brown numbers** `(4, 5)`, `(5, 11)`, and `(7, 71)` — are known,
and whether any fourth solution exists remains **OPEN**.

We prove 9 theorems spanning small-case classification, `p`-adic splitting, Wilson's
theorem bridges, and a self-contained proof of the **Second Supplement to Quadratic Reciprocity**
yielding infinite families of prime-neighborhood obstructions:
1. `brocard_brown_numbers`: `(4, 5)`, `(5, 11)`, and `(7, 71)` are solutions.
2. `brocard_ge_four_and_odd`: every solution has `4 ≤ n`, `5 ≤ m`, and `m` odd.
3. `brocard_small_classification`: for `n ≤ 11`, the Brown numbers are the *only* solutions.
4. `brocard_odd_prime_pow_split`: for any odd prime `p`, `p^e ∣ n!` forces `p^e ∣ (m - 1)`
   or `p^e ∣ (m + 1)`.
5. `brocard_two_adic_split`: for `e ≥ 2`, `2^e ∣ n!` forces `2^(e - 1) ∣ (m - 1)` or
   `2^(e - 1) ∣ (m + 1)`.
6. `brocard_wilson_prime_bridge`: if `n + 1` is prime, then `(n + 1)² ∣ (n! + 1)`.
7. `second_supplement_qr_two`: **Second Supplement to Quadratic Reciprocity** via Gauss's Lemma —
   for odd prime `p`, `2^((p - 1)/2) ≡ 1 (mod p)` if `p ≡ ±1 (mod 8)`, else `p - 1`.
8. `brocard_no_sol_prime_sub_two`: if `p = n + 2` is prime and `p ≡ 3` or `5 (mod 8)`,
   then `n! + 1 = m²` has no solution.
9. `brocard_no_sol_prime_sub_three`: if `p = n + 3` is prime and `p ≡ 3` or `5 (mod 8)`,
   then `n! + 1 = m²` has no solution.
-/

namespace BrocardProblem

open FiniteFieldChar ChevalleyWarning

/-- Factorial `fact n = n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `IsBrocard n m` holds iff `n! + 1 = m²`. -/
def IsBrocard (n m : Nat) : Prop :=
  fact n + 1 = m * m

/-! ## Part 1: Brown Numbers & Small-Case Classification (`n ≤ 11`) -/

/-- **Theorem 1 (Brown Numbers)**: `(4, 5)`, `(5, 11)`, and `(7, 71)` satisfy `n! + 1 = m²`. -/
theorem brocard_brown_numbers :
    IsBrocard 4 5 ∧ IsBrocard 5 11 ∧ IsBrocard 7 71 := by
  refine ⟨rfl, rfl, rfl⟩

private theorem not_sq_of_between {x a : Nat} (h1 : a * a < x) (h2 : x < (a + 1) * (a + 1)) :
    ∀ m : Nat, x ≠ m * m := by
  intro m hm
  by_cases hle : m ≤ a
  · have : m * m ≤ a * a := Nat.mul_le_mul hle hle
    omega
  · have hge : a + 1 ≤ m := by omega
    have : (a + 1) * (a + 1) ≤ m * m := Nat.mul_le_mul hge hge
    omega

private theorem dvd_fact_24 {n : Nat} (hn : 4 ≤ n) : 24 ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn4 : n = 3
    · subst hn4; exact ⟨1, by decide⟩
    · have ih' := ih (by omega)
      exact Nat.dvd_trans ih' ⟨n + 1, Nat.mul_comm _ _⟩

private theorem fact_ge_24 {n : Nat} (hn : 4 ≤ n) : 24 ≤ fact n := by
  have hdvd := dvd_fact_24 hn
  have hpos : 0 < fact n := by
    clear hn hdvd
    induction n with
    | zero => decide
    | succ n ih => exact Nat.mul_pos (by omega) ih
  exact Nat.le_of_dvd hpos hdvd

/-- **Theorem 2**: Every Brocard solution satisfies `4 ≤ n`, `5 ≤ m`, and `m` odd. -/
theorem brocard_ge_four_and_odd {n m : Nat} (h : IsBrocard n m) :
    4 ≤ n ∧ 5 ≤ m ∧ m % 2 = 1 := by
  have hn4 : 4 ≤ n := by
    by_cases hlt : n < 4
    · exfalso
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact not_sq_of_between (a := 1) (by decide) (by decide) m h
      · exact not_sq_of_between (a := 1) (by decide) (by decide) m h
      · exact not_sq_of_between (a := 1) (by decide) (by decide) m h
      · exact not_sq_of_between (a := 2) (by decide) (by decide) m h
    · omega
  have h24 := dvd_fact_24 hn4
  have h2 : 2 ∣ fact n := Nat.dvd_trans ⟨12, rfl⟩ h24
  have hmod : (m * m) % 2 = 1 := by
    rw [← h, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h2]
  have hm_odd : m % 2 = 1 := by
    by_cases he : m % 2 = 0
    · exfalso
      have : (m * m) % 2 = 0 := by rw [Nat.mul_mod, he]
      omega
    · omega
  have hge24 := fact_ge_24 hn4
  have hm5 : 5 ≤ m := by
    by_cases hm4 : m ≤ 4
    · have : m * m ≤ 16 := Nat.mul_le_mul hm4 hm4
      have : fact n + 1 = m * m := h
      omega
    · omega
  exact ⟨hn4, hm5, hm_odd⟩

private theorem unique_sq_eq {x a : Nat} (hx : x = a * a) : ∀ m : Nat, x = m * m → m = a := by
  intro m hm
  rw [hx] at hm
  by_cases hlt : m < a
  · have : m * m < a * a :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.le_of_lt hlt))
        (Nat.mul_lt_mul_of_pos_left hlt (by omega))
    omega
  · by_cases hgt : a < m
    · have : a * a < m * m :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hgt))
          (Nat.mul_lt_mul_of_pos_left hgt (by omega))
      omega
    · omega

/-- **Theorem 3 (Small-Case Classification)**: For `n ≤ 11`, `(4, 5)`, `(5, 11)`, and `(7, 71)`
    are the unique solutions to `n! + 1 = m²`. -/
theorem brocard_small_classification {n m : Nat} (hn : n ≤ 11) :
    IsBrocard n m ↔ (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  constructor
  · intro h
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (not_sq_of_between (a := 1) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 1) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 1) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 2) (by decide) (by decide) m)
    · left; exact ⟨rfl, unique_sq_eq (by decide : fact 4 + 1 = 5 * 5) m h⟩
    · right; left; exact ⟨rfl, unique_sq_eq (by decide : fact 5 + 1 = 11 * 11) m h⟩
    · exact absurd h (not_sq_of_between (a := 26) (by decide) (by decide) m)
    · right; right; exact ⟨rfl, unique_sq_eq (by decide : fact 7 + 1 = 71 * 71) m h⟩
    · exact absurd h (not_sq_of_between (a := 200) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 602) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 1904) (by decide) (by decide) m)
    · exact absurd h (not_sq_of_between (a := 6317) (by decide) (by decide) m)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact brocard_brown_numbers.1
    · exact brocard_brown_numbers.2.1
    · exact brocard_brown_numbers.2.2

/-! ## Part 2: `p`-adic and `2`-adic Splitting & Wilson's Theorem Bridge -/

private theorem fact_eq_m_sub_mul_add {n m : Nat} (h : IsBrocard n m) :
    fact n = (m - 1) * (m + 1) := by
  have hm5 := (brocard_ge_four_and_odd h).2.1
  have h1 : (m - 1) * (m + 1) = m * m - 1 := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hm_le : m ≤ m * m := Nat.le_mul_self m
    omega
  rw [h1, ← h]
  omega

private theorem prime_pow_dvd_mul_of_coprime {p e a b : Nat} (hp : IsPrime p)
    (hpa : ¬ p ∣ a) (hd : p ^ e ∣ a * b) : p ^ e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    have hp_pos : 0 < p := by have := hp.1; omega
    have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
    have hpe_dvd : p ^ (e + 1) = p ^ e * p := Nat.pow_succ p e
    rw [hpe_dvd] at hd
    have hp_dvd : p ∣ a * b := Nat.dvd_trans (Nat.dvd_mul_left p (p ^ e)) hd
    rcases prime_dvd_mul hp hp_dvd with ha | hb
    · exact absurd ha hpa
    · rcases hb with ⟨b', rfl⟩
      have hmul : p ^ e * p ∣ (a * b') * p := by
        have : a * (p * b') = (a * b') * p := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        rwa [← this]
      rcases hmul with ⟨k, hk⟩
      have hcancel : a * b' = p ^ e * k := by
        have h1 : (a * b') * p = (p ^ e * k) * p := by
          rw [hk, Nat.mul_assoc, Nat.mul_comm p k, ← Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_right hp_pos h1
      have hpe_b' : p ^ e ∣ b' := ih ⟨k, hcancel⟩
      rcases hpe_b' with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hc, Nat.pow_succ]
      simp only [Nat.mul_left_comm, Nat.mul_comm]

/-- **Theorem 4 (Odd Prime Power Splitting)**: If `p` is an odd prime and `p^e ∣ n!`, then
    `p^e` must divide either `m - 1` or `m + 1` entirely. -/
theorem brocard_odd_prime_pow_split {n m p e : Nat} (h : IsBrocard n m)
    (hp : IsPrime p) (hp_odd : 3 ≤ p) (hdvd : p ^ e ∣ fact n) :
    p ^ e ∣ (m - 1) ∨ p ^ e ∣ (m + 1) := by
  have hm5 := (brocard_ge_four_and_odd h).2.1
  rw [fact_eq_m_sub_mul_add h] at hdvd
  by_cases h1 : p ∣ (m - 1)
  · have hnot2 : ¬ p ∣ (m + 1) := by
      intro h2
      have hsub := Nat.dvd_sub h2 h1
      have heq2 : m + 1 - (m - 1) = 2 := by omega
      rw [heq2] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega
    left
    rw [Nat.mul_comm] at hdvd
    exact prime_pow_dvd_mul_of_coprime hp hnot2 hdvd
  · right
    exact prime_pow_dvd_mul_of_coprime hp h1 hdvd

private theorem isPrime_two : IsPrime 2 :=
  ⟨by omega, fun _ hd2 hdlt _ => by omega⟩

/-- **Theorem 5 (`2`-adic Splitting)**: If `e ≥ 2` and `2^e ∣ n!`, then
    `2^(e - 1)` divides either `m - 1` or `m + 1`. -/
theorem brocard_two_adic_split {n m e : Nat} (h : IsBrocard n m) (he : 2 ≤ e)
    (hdvd : 2 ^ e ∣ fact n) :
    2 ^ (e - 1) ∣ (m - 1) ∨ 2 ^ (e - 1) ∣ (m + 1) := by
  have ⟨_, hm5, hm_odd⟩ := brocard_ge_four_and_odd h
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hm1 : m - 1 = 2 * t := by omega
  have hm2 : m + 1 = 2 * (t + 1) := by omega
  have hfact : fact n = 4 * (t * (t + 1)) := by
    rw [fact_eq_m_sub_mul_add h, hm1, hm2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hfact] at hdvd
  have he_eq : e = 2 + (e - 2) := by omega
  rw [he_eq, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hcancel : t * (t + 1) = 2 ^ (e - 2) * k := by
    have h1 : 4 * (t * (t + 1)) = 4 * (2 ^ (e - 2) * k) := by
      rw [hk, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) h1
  have hdvd_sub : 2 ^ (e - 2) ∣ t * (t + 1) := ⟨k, hcancel⟩
  have hpow_eq : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    have : e - 1 = 1 + (e - 2) := by omega
    rw [this, Nat.pow_add, Nat.pow_one]
  by_cases ht_even : t % 2 = 0
  · have hnot : ¬ 2 ∣ (t + 1) := by
      intro hd
      have := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    rw [Nat.mul_comm] at hdvd_sub
    have hd_t : 2 ^ (e - 2) ∣ t := prime_pow_dvd_mul_of_coprime isPrime_two hnot hdvd_sub
    rcases hd_t with ⟨c, hc⟩
    left; refine ⟨c, ?_⟩
    rw [hm1, hc, hpow_eq, Nat.mul_assoc]
  · have hnot : ¬ 2 ∣ t := by
      intro hd
      have := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have hd_t1 : 2 ^ (e - 2) ∣ (t + 1) := prime_pow_dvd_mul_of_coprime isPrime_two hnot hdvd_sub
    rcases hd_t1 with ⟨c, hc⟩
    right; refine ⟨c, ?_⟩
    rw [hm2, hc, hpow_eq, Nat.mul_assoc]

private theorem prodList_append (L1 L2 : List Nat) :
    prodList (L1 ++ L2) = prodList L1 * prodList L2 := by
  induction L1 with
  | nil => simp [prodList]
  | cons a t ih => simp only [List.cons_append, prodList, ih, Nat.mul_assoc]

private theorem nzList_eq_map (n : Nat) :
    nzList (n + 1) = (List.range n).map (· + 1) := by
  have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; cases i <;> simp
  simp only [nzList, hrange, List.erase_cons_head]

private theorem prodList_nzList_eq_fact (n : Nat) :
    prodList (nzList (n + 1)) = fact n := by
  induction n with
  | zero => simp [nzList, fact]
  | succ n ih =>
    have hnz : nzList (n + 2) = nzList (n + 1) ++ [n + 1] := by
      rw [nzList_eq_map (n + 1), nzList_eq_map n, List.range_succ, List.map_append,
        List.map_singleton]
    rw [hnz, prodList_append, ih, prodList, prodList, Nat.mul_one, fact, Nat.mul_comm]

/-- **Theorem 6 (Wilson Prime Bridge)**: If `n + 1` is prime and `n! + 1 = m²`,
    then `(n + 1)² ∣ (n! + 1)`. -/
theorem brocard_wilson_prime_bridge {n m : Nat} (h : IsBrocard n m) (hp : IsPrime (n + 1)) :
    (n + 1) * (n + 1) ∣ (fact n + 1) := by
  have hwil := wilson_theorem hp
  rw [prodList_nzList_eq_fact n] at hwil
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub] at hwil
  have hp2 : 2 ≤ n + 1 := hp.1
  have hdvd_sum : (n + 1) ∣ (fact n + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hwil, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
    exact Nat.mod_self (n + 1)
  rw [h] at hdvd_sum
  rcases prime_dvd_mul hp hdvd_sum with hm | hm <;>
    exact h ▸ Nat.mul_dvd_mul hm hm

/-! ## Part 3: Second Supplement to Quadratic Reciprocity & Infinite Obstruction Families -/

private theorem prodList_erase {x : Nat} : ∀ (L : List Nat), x ∈ L →
    prodList L = x * prodList (L.erase x)
  | [], h => by simp at h
  | a :: t, h => by
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, prodList]
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp h with heq | ht
        · exact absurd heq hxa
        · exact ht
      have ih := prodList_erase t hxt
      have hne : a ≠ x := fun h => hxa h.symm
      have her : (a :: t).erase x = a :: t.erase x := by
        simp [hne]
      rw [her, prodList, prodList, ih, Nat.mul_left_comm]

private theorem prodList_eq_of_nodup_equiv :
    ∀ (L1 L2 : List Nat), L1.Nodup → L2.Nodup →
      L1.length = L2.length → (∀ x ∈ L1, x ∈ L2) →
      prodList L1 = prodList L2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: t, L2, hnd1, hnd2, hlen, hsub => by
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := hsub a List.mem_cons_self
    have her := prodList_erase L2 ha2
    have hlen' : t.length = (L2.erase a).length := by
      have := List.length_erase_of_mem ha2
      simp only [List.length_cons] at hlen
      omega
    have hnd2' : (L2.erase a).Nodup := hnd2.erase a
    have hsub' : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hpt.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := prodList_eq_of_nodup_equiv t (L2.erase a) hpt.2 hnd2' hlen' hsub'
    rw [prodList, ih, ← her]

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

private theorem prodList_map_mul_const (c : Nat) (L : List Nat) :
    prodList (L.map (fun x => c * x)) = c ^ L.length * prodList L := by
  induction L with
  | nil => simp [prodList]
  | cons a t ih =>
    simp only [List.map_cons, List.length_cons, prodList, ih, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem sub_one_pow_mod {p e : Nat} (hp : 2 ≤ p) :
    (p - 1) ^ e % p = if e % 2 = 0 then 1 else p - 1 := by
  induction e with
  | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases he : e % 2 = 0
    · simp only [he, ↓reduceIte]
      have hne : (e + 1) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [he, ↓reduceIte]
      have he1 : (e + 1) % 2 = 0 := by omega
      simp only [he1, ↓reduceIte]
      have hsq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
        have hp2 : p ≤ p * p := Nat.le_mul_self p
        have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
        have h1 : p * (p - 2) + 2 * p = p * p := by
          rw [Nat.mul_comm 2 p, ← Nat.mul_add]
          congr 1; omega
        have h2 : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
          rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.one_mul, Nat.mul_one]
          omega
        omega
      rw [Nat.mod_eq_of_lt (by omega : p - 1 < p), hsq, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : 1 < p)]

private theorem fact_lt_not_dvd {p h : Nat} (hp : IsPrime p) (hh : h < p) :
    fact h % p ≠ 0 := by
  induction h with
  | zero =>
    simp only [fact]
    have := hp.1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | succ h ih =>
    intro hd0
    have hdvd : p ∣ (h + 1) * fact h := Nat.dvd_of_mod_eq_zero hd0
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) (Nat.mod_eq_zero_of_dvd h2)

/-- **Theorem 7 (Second Supplement to Quadratic Reciprocity)**:
    For any odd prime `p`, `2^((p - 1)/2) ≡ 1 (mod p)` if `p ≡ 1` or `7 (mod 8)`,
    and `≡ p - 1 (mod p)` if `p ≡ 3` or `5 (mod 8)`. -/
theorem second_supplement_qr_two {p : Nat} (hp : IsPrime p) (hp_odd : 3 ≤ p) :
    2 ^ ((p - 1) / 2) % p = if (p % 8 = 1 ∨ p % 8 = 7) then 1 else p - 1 := by
  have hp_mod2 : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · exfalso
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      exact hp.2 2 (by omega) (by omega) hd
    · omega
  let h := (p - 1) / 2
  let q := p / 4
  have hp_eq : p = 2 * h + 1 := by dsimp only [h]; omega
  have hq_le : q ≤ h := by dsimp only [h, q]; omega
  let L := (List.range h).map (· + 1)
  let f : Nat → Nat := fun j => if 2 * j ≤ h then 2 * j else p - 2 * j
  have hL_nd : L.Nodup := by
    apply nodup_map_of_inj _ _ List.nodup_range
    intro x _ y _ hxy; omega
  have hf_inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro x hx y hy hxy
    simp only [L, List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    dsimp only [f] at hxy
    by_cases hx2 : 2 * (x' + 1) ≤ h <;> by_cases hy2 : 2 * (y' + 1) ≤ h
    · simp only [hx2, hy2, ↓reduceIte] at hxy; omega
    · simp only [hx2, hy2, ↓reduceIte] at hxy; omega
    · simp only [hx2, hy2, ↓reduceIte] at hxy; omega
    · simp only [hx2, hy2, ↓reduceIte] at hxy; omega
  have hf_sub : ∀ x ∈ L, f x ∈ L := by
    intro x hx
    simp only [L, List.mem_map, List.mem_range] at hx ⊢
    rcases hx with ⟨x', hx', rfl⟩
    dsimp only [f]
    by_cases h2x : 2 * (x' + 1) ≤ h
    · simp only [h2x, ↓reduceIte]
      exact ⟨2 * (x' + 1) - 1, by omega, by omega⟩
    · simp only [h2x, ↓reduceIte]
      exact ⟨p - 2 * (x' + 1) - 1, by omega, by omega⟩
  have hprod_eq : prodList (L.map f) = prodList L :=
    prodList_eq_of_nodup_equiv (L.map f) L (nodup_map_of_inj f L hL_nd hf_inj)
      hL_nd (by simp) (fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hf_sub x hx)
  -- Compare prodList (L.map (2 * ·)) % p and (p - 1)^(h - q) * prodList (L.map f) % p
  have hmod_prod : ∀ M : List Nat, (∀ x ∈ M, 1 ≤ x ∧ x ≤ h) →
      prodList (M.map (fun j => 2 * j)) % p =
        ((p - 1) ^ ((M.filter (fun j => decide (¬ 2 * j ≤ h))).length) *
          prodList (M.map f)) % p := by
    intro M hM
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a List.mem_cons_self
      have ih' := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.filter_cons, prodList]
      by_cases h2a : 2 * a ≤ h
      · have hd : decide (¬ 2 * a ≤ h) = false := by simp [h2a]
        have hfa : f a = 2 * a := by dsimp only [f]; simp [h2a]
        rw [hd, hfa]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_mod (2 * a), ih', ← Nat.mul_mod, Nat.mul_left_comm]
      · have hd : decide (¬ 2 * a ≤ h) = true := by simp [h2a]
        have hfa : f a = p - 2 * a := by dsimp only [f]; simp [h2a]
        rw [hd, hfa]
        simp only [↓reduceIte, List.length_cons, Nat.pow_succ]
        have hneg : ((p - 1) * (p - 2 * a)) % p = (2 * a) % p := by
          have h1 : (p - 1) * (p - 2 * a) = p * (p - 2 * a - 1) + 2 * a := by
            have hp_le : p * (p - 2 * a - 1) + p = p * (p - 2 * a) := by
              rw [← Nat.mul_succ]; congr 1; omega
            have hle2 : p - 2 * a ≤ p * (p - 2 * a) :=
              Nat.le_mul_of_pos_left (p - 2 * a) (by omega)
            rw [Nat.sub_mul, Nat.one_mul]
            omega
          rw [h1, Nat.mul_add_mod]
        calc ((2 * a) * prodList (t.map (fun j => 2 * j))) % p
            = (((2 * a) % p) * (prodList (t.map (fun j => 2 * j)) % p)) % p := Nat.mul_mod _ _ _
          _ = ((((p - 1) * (p - 2 * a)) % p) *
                (((p - 1) ^ (t.filter (fun j => decide (¬ 2 * j ≤ h))).length * prodList (t.map f)) % p)) % p := by
              rw [hneg, ih']
          _ = (((p - 1) * (p - 2 * a)) *
                ((p - 1) ^ (t.filter (fun j => decide (¬ 2 * j ≤ h))).length * prodList (t.map f))) % p :=
              (Nat.mul_mod _ _ _).symm
          _ = ((p - 1) ^ (t.filter (fun j => decide (¬ 2 * j ≤ h))).length * (p - 1) *
                ((p - 2 * a) * prodList (t.map f))) % p := by
              congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hM_all : ∀ x ∈ L, 1 ≤ x ∧ x ≤ h := by
    intro x hx
    simp only [L, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨x', hx', rfl⟩
    omega
  have hspec := hmod_prod L hM_all
  rw [prodList_map_mul_const 2 L, hprod_eq] at hspec
  have hlen_L : L.length = h := by simp [L]
  rw [hlen_L] at hspec
  -- Count filter length = h - q
  have hfilt_len : (L.filter (fun j => decide (¬ 2 * j ≤ h))).length = h - q := by
    have hfilt_eq : L.filter (fun j => decide (¬ 2 * j ≤ h)) =
        (List.range (h - q)).map (fun i => q + 1 + i) := by
      have hL_split : L = (List.range q).map (· + 1) ++ (List.range (h - q)).map (fun i => q + 1 + i) := by
        apply List.ext_getElem
        · simp; dsimp only [h, q]; omega
        · intro i hi1 hi2
          simp only [L, List.length_map, List.length_range] at hi1
          simp only [L, List.getElem_append, List.getElem_map, List.getElem_range,
            List.length_map, List.length_range]
          split <;> omega
      rw [hL_split, List.filter_append]
      have hf1 : ((List.range q).map (· + 1)).filter (fun j => decide (¬ 2 * j ≤ h)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        simp only [List.mem_map, List.mem_range] at hj
        rcases hj with ⟨j', hj', rfl⟩
        simp only [decide_eq_true_eq]
        intro hgt
        dsimp only [h, q] at *; omega
      have hf2 : ((List.range (h - q)).map (fun i => q + 1 + i)).filter (fun j => decide (¬ 2 * j ≤ h)) =
          (List.range (h - q)).map (fun i => q + 1 + i) := by
        rw [List.filter_eq_self]
        intro j hj
        simp only [List.mem_map, List.mem_range] at hj
        rcases hj with ⟨j', hj', rfl⟩
        simp only [decide_eq_true_eq]
        dsimp only [h, q] at *; omega
      rw [hf1, hf2, List.nil_append]
    rw [hfilt_eq, List.length_map, List.length_range]
  rw [hfilt_len] at hspec
  have hprod_L_fact : prodList L = fact h := by
    have hL_eq : L = nzList (h + 1) := (nzList_eq_map h).symm
    rw [hL_eq, prodList_nzList_eq_fact h]
  rw [hprod_L_fact] at hspec
  have hfact_nz : fact h % p ≠ 0 := fact_lt_not_dvd hp (by omega)
  have hinv := mul_invMod_eq_one hp hfact_nz
  have hcancel : 2 ^ h % p = (p - 1) ^ (h - q) % p := by
    calc 2 ^ h % p
        = ((2 ^ h % p) * 1) % p := by rw [Nat.mul_one, Nat.mod_mod]
      _ = ((2 ^ h % p) * ((fact h * invMod p (fact h)) % p)) % p := by rw [hinv]
      _ = ((2 ^ h * fact h) * invMod p (fact h)) % p := by
          rw [← Nat.mul_mod, Nat.mul_assoc]
      _ = (((2 ^ h * fact h) % p) * (invMod p (fact h) % p)) % p := Nat.mul_mod _ _ _
      _ = ((((p - 1) ^ (h - q) * fact h) % p) * (invMod p (fact h) % p)) % p := by rw [hspec]
      _ = ((p - 1) ^ (h - q) * (fact h * invMod p (fact h))) % p := by
          rw [← Nat.mul_mod, Nat.mul_assoc]
      _ = (((p - 1) ^ (h - q) % p) * ((fact h * invMod p (fact h)) % p)) % p := Nat.mul_mod _ _ _
      _ = (p - 1) ^ (h - q) % p := by rw [hinv, Nat.mul_one, Nat.mod_mod]
  rw [hcancel, sub_one_pow_mod hp.1]
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h8 | h8 | h8 | h8
  · have heven : (h - q) % 2 = 0 := by dsimp only [h, q]; omega
    simp [h8, heven]
  · have hodd : (h - q) % 2 ≠ 0 := by dsimp only [h, q]; omega
    simp [h8, hodd]
  · have hodd : (h - q) % 2 ≠ 0 := by dsimp only [h, q]; omega
    simp [h8, hodd]
  · have heven : (h - q) % 2 = 0 := by dsimp only [h, q]; omega
    simp [h8, heven]

private theorem pow_mod_eq (a b p : Nat) : (a % p) ^ b % p = a ^ b % p := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

/-- **Theorem 8**: If `p = n + 2` is prime and `p ≡ 3` or `5 (mod 8)`, then
    `n! + 1 = m²` has no solution. -/
theorem brocard_no_sol_prime_sub_two {n : Nat} (hp : IsPrime (n + 2))
    (hmod : (n + 2) % 8 = 3 ∨ (n + 2) % 8 = 5) :
    ∀ m : Nat, ¬ IsBrocard n m := by
  intro m hm
  let p := n + 2
  have hp_odd : 3 ≤ p := by dsimp only [p]; omega
  have hwil := wilson_theorem hp
  rw [prodList_nzList_eq_fact (n + 1)] at hwil
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, fact] at hwil
  -- (n + 1) * fact n % p = p - 1, and n + 1 = p - 1
  have hn1 : n + 1 = p - 1 := by dsimp only [p]; omega
  rw [hn1] at hwil
  -- Cancel (p - 1) using (p - 1)^2 ≡ 1 (mod p): fact n % p = 1
  have hsq1 : (p - 1) * (p - 1) % p = 1 := by
    have := sub_one_pow_mod (p := p) (e := 2) hp.1
    rw [Nat.pow_two] at this
    simpa using this
  have hfact_mod : fact n % p = 1 := by
    calc fact n % p
        = (1 * (fact n % p)) % p := by rw [Nat.one_mul, Nat.mod_mod]
      _ = (((p - 1) * (p - 1) % p) * (fact n % p)) % p := by rw [hsq1]
      _ = ((p - 1) * ((p - 1) * fact n)) % p := by rw [← Nat.mul_mod, Nat.mul_assoc]
      _ = (((p - 1) % p) * (((p - 1) * fact n) % p)) % p := Nat.mul_mod _ _ _
      _ = ((p - 1) * (p - 1)) % p := by
          rw [hwil, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      _ = 1 := hsq1
  have hm_sq : (m * m) % p = 2 := by
    rw [← hm, Nat.add_mod, hfact_mod, Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.mod_eq_of_lt (by omega : 2 < p)]
  have hm_nz : m % p ≠ 0 := by
    intro h0
    have : (m * m) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hflt := fermat_little hp hm_nz
  have hp_eq : p - 1 = 2 * ((p - 1) / 2) := by dsimp only [p]; omega
  have htwo_pow : 2 ^ ((p - 1) / 2) % p = 1 := by
    have h2 : (m * m) ^ ((p - 1) / 2) % p = 2 ^ ((p - 1) / 2) % p := by
      rw [← pow_mod_eq (m * m) _ p, hm_sq]
    rw [← h2, ← Nat.pow_two, ← Nat.pow_mul, ← hp_eq]
    exact hflt
  have hsupp := second_supplement_qr_two hp hp_odd
  have hneg : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by dsimp only [p] at hmod ⊢; omega
  have hsupp' : 2 ^ ((p - 1) / 2) % p = p - 1 := by
    rw [hsupp]; exact ite_eq_right_iff.mpr (fun hc => absurd hc hneg)
  dsimp only [p] at htwo_pow hsupp'
  omega

/-- **Theorem 9**: If `p = n + 3` is prime and `p ≡ 3` or `5 (mod 8)`, then
    `n! + 1 = m²` has no solution. -/
theorem brocard_no_sol_prime_sub_three {n : Nat} (hp : IsPrime (n + 3))
    (hmod : (n + 3) % 8 = 3 ∨ (n + 3) % 8 = 5) :
    ∀ m : Nat, ¬ IsBrocard n m := by
  intro m hm
  have hn4 := (brocard_ge_four_and_odd hm).1
  let p := n + 3
  have hp_ge5 : 5 ≤ p := by dsimp only [p]; omega
  have hwil := wilson_theorem hp
  rw [prodList_nzList_eq_fact (n + 2)] at hwil
  have hsub : n + 3 - 1 = n + 2 := by omega
  rw [hsub, fact, fact] at hwil
  -- (n + 2) * ((n + 1) * fact n) % p = p - 1
  have hn2 : n + 2 = p - 1 := by dsimp only [p]; omega
  have hn1 : n + 1 = p - 2 := by dsimp only [p]; omega
  rw [hn2, hn1] at hwil
  -- Multiply by (p - 1): (p - 2) * fact n % p = 1
  have hsq1 : (p - 1) * (p - 1) % p = 1 := by
    have := sub_one_pow_mod (p := p) (e := 2) hp.1
    rw [Nat.pow_two] at this
    simpa using this
  have h2fact : (2 * fact n) % p = p - 1 := by
    -- First show (p - 2) * fact n % p = 1
    have hpm2 : ((p - 2) * fact n) % p = 1 := by
      calc ((p - 2) * fact n) % p
          = (1 * (((p - 2) * fact n) % p)) % p := by rw [Nat.one_mul, Nat.mod_mod]
        _ = (((p - 1) * (p - 1) % p) * (((p - 2) * fact n) % p)) % p := by rw [hsq1]
        _ = ((p - 1) * ((p - 1) * ((p - 2) * fact n))) % p := by rw [← Nat.mul_mod, Nat.mul_assoc]
        _ = (((p - 1) % p) * (((p - 1) * ((p - 2) * fact n)) % p)) % p := Nat.mul_mod _ _ _
        _ = ((p - 1) * (p - 1)) % p := by
            rw [hwil, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
        _ = 1 := hsq1
    -- Since (p - 2) + 2 = p, 2 * fact n + (p - 2) * fact n = p * fact n
    have hsum : 2 * fact n + (p - 2) * fact n = p * fact n := by
      rw [← Nat.add_mul]
      have : 2 + (p - 2) = p := by omega
      rw [this]
    have hmod_sum : (2 * fact n % p + 1) % p = 0 := by
      have : (2 * fact n + (p - 2) * fact n) % p = 0 := by rw [hsum, Nat.mul_mod_right]
      rwa [Nat.add_mod, hpm2] at this
    have hlt : 2 * fact n % p < p := Nat.mod_lt _ (by omega)
    by_cases htop : 2 * fact n % p = p - 1
    · exact htop
    · exfalso
      have hlt2 : 2 * fact n % p + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hmod_sum
      omega
  -- Now 2 * (fact n + 1) ≡ 1 (mod p), so (2 * m)^2 = 4 * m^2 = 2 * (2 * (fact n + 1)) ≡ 2 (mod p)
  have h2m_sq : ((2 * m) * (2 * m)) % p = 2 := by
    have h1 : (2 * m) * (2 * m) = 2 * (2 * fact n + 2) := by
      calc (2 * m) * (2 * m) = 4 * (m * m) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 4 * (fact n + 1) := by rw [← hm]
        _ = 2 * (2 * fact n + 2) := by omega
    have h2 : (2 * fact n + 2) % p = 1 := by
      rw [Nat.add_mod, h2fact, Nat.mod_eq_of_lt (by omega : 2 < p)]
      have : p - 1 + 2 = p + 1 := by omega
      rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mul_mod, h2, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mul_one,
      Nat.mod_eq_of_lt (by omega : 2 < p)]
  have h2m_nz : (2 * m) % p ≠ 0 := by
    intro h0
    have : ((2 * m) * (2 * m)) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hflt := fermat_little hp h2m_nz
  have hp_eq : p - 1 = 2 * ((p - 1) / 2) := by dsimp only [p]; omega
  have htwo_pow : 2 ^ ((p - 1) / 2) % p = 1 := by
    have h2 : ((2 * m) * (2 * m)) ^ ((p - 1) / 2) % p = 2 ^ ((p - 1) / 2) % p := by
      rw [← pow_mod_eq ((2 * m) * (2 * m)) _ p, h2m_sq]
    rw [← h2, ← Nat.pow_two, ← Nat.pow_mul, ← hp_eq]
    exact hflt
  have hsupp := second_supplement_qr_two hp (by omega)
  have hneg : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by dsimp only [p] at hmod ⊢; omega
  have hsupp' : 2 ^ ((p - 1) / 2) % p = p - 1 := by
    rw [hsupp]; exact ite_eq_right_iff.mpr (fun hc => absurd hc hneg)
  dsimp only [p] at htwo_pow hsupp'
  omega

end BrocardProblem
