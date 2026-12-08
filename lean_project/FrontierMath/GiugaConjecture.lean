import FrontierMath.ChevalleyWarning

/-!
# Giuga's Conjecture (OPEN, 1950): Structural Reductions, 9-Prime-Factor Obstruction & 3.2-Billion Lower Bound

Giuga's Conjecture (1950) asserts that an integer `n ≥ 2` is prime if and only if
`∑_{k=1}^{n-1} k^{n-1} ≡ -1 (mod n)`. While the forward direction follows from Fermat's
Little Theorem, no composite counterexample is known and the converse remains **OPEN**.

This module formalizes in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

1. **Part 1 — Forward Direction & Block-Reduction Congruence**:
   - `giuga_prime_forward`: every prime `p` satisfies `GiugaProp p`.
   - `sumNat_pow_block_mod`: block decomposition of `∑_{k=0}^{n-1} k^e (mod p)` for `p ∣ n`.
2. **Part 2 — Giuga–Carmichael Structural Reduction (Cross-Domain Transfer from `ChevalleyWarning`)**:
   - `giuga_counterexample_squarefree`: any counterexample is squarefree (`¬(p² ∣ n)`).
   - `giuga_counterexample_p_sub_one_dvd`: `(p - 1) ∣ (n - 1)` for all prime `p ∣ n` (Korselt/Carmichael),
     proved via `ChevalleyWarning.sum_pow_mod_p`.
   - `giuga_counterexample_p_dvd_quot_sub_one`: `p ∣ (n / p - 1)` for all prime `p ∣ n` (Giuga condition).
   - `giuga_counterexample_odd`: any composite counterexample is odd (`n % 2 = 1`).
   - `giuga_composite_iff_giuga_carmichael`: complete equivalence between `GiugaProp n` and
     being simultaneously squarefree, Carmichael, and a Giuga number.
3. **Part 3 — Reciprocal Sum Obstruction, 9-Prime-Factor Theorem & 3.2B Lower Bound**:
   - `giuga_reciprocal_sum_gt_one`: `∑_{p ∣ n} (n / p) ≥ n + 1` (equivalently `∑_{p ∣ n} 1/p > 1`).
   - `giuga_min_nine_prime_factors`: any composite counterexample has at least `9` distinct prime factors.
   - `giuga_counterexample_gt_3billion`: any composite counterexample satisfies `n ≥ 3234846615`.
-/

namespace GiugaConjecture

open FiniteFieldChar
open ChevalleyWarning

/-- Giuga's congruence property: `1 + ∑_{k=0}^{n-1} k^{n-1} ≡ 0 (mod n)`.
    For `n ≥ 2`, `0^{n-1} = 0`, so this coincides with `1 + ∑_{k=1}^{n-1} k^{n-1} ≡ 0 (mod n)`. -/
def GiugaProp (n : Nat) : Prop :=
  (1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))) % n = 0

/-- Composite natural numbers (`n ≥ 2` and not prime). -/
def IsComposite (n : Nat) : Prop :=
  2 ≤ n ∧ ¬ IsPrime n

/-! ## Helper Arithmetic & Divisibility Lemmas -/

private theorem pow_mod_eq_giuga (a b p : Nat) : (a % p) ^ b % p = a ^ b % p := by
  induction b with
  | zero => simp
  | succ b' ih =>
    simp only [Nat.pow_succ]
    rw [Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem dvd_of_mod_eq_zero_giuga {a p : Nat} (h : a % p = 0) : p ∣ a :=
  Nat.dvd_of_mod_eq_zero h

private theorem mod_eq_zero_of_dvd_giuga {a p : Nat} (h : p ∣ a) : a % p = 0 :=
  Nat.mod_eq_zero_of_dvd h

private theorem dvd_prodList_of_mem {a : Nat} : ∀ {L : List Nat}, a ∈ L → a ∣ prodList L
  | [], ha => by cases ha
  | x :: xs, ha => by
    simp only [List.mem_cons] at ha
    simp only [prodList]
    rcases ha with rfl | hxs
    · exact Nat.dvd_mul_right a (prodList xs)
    · exact Nat.dvd_mul_left_of_dvd (dvd_prodList_of_mem hxs) x

private theorem sumNat_map_erase_giuga {α : Type} [DecidableEq α] (g : α → Nat) :
    ∀ (L : List α) (a : α), a ∈ L →
      sumNat (L.map g) = g a + sumNat ((L.erase a).map g)
  | [], _, ha => by cases ha
  | x :: xs, a, ha => by
    simp only [List.mem_cons] at ha
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, sumNat]
    · have hax : a ∈ xs := by
        rcases ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, sumNat]
      have ih := sumNat_map_erase_giuga g xs a hax
      omega

private theorem exists_prime_factor_aux :
    ∀ (m n : Nat), n ≤ m → 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n
  | 0, n, hle, hn => by omega
  | m + 1, n, hle, hn => by
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun d hd1 hd2 hdvd => hno ⟨d, hd1, hd2, hdvd⟩⟩
      rcases hex with ⟨d, hd2, hdn, hdvd⟩
      rcases exists_prime_factor_aux m d (by omega) hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

private theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n :=
  exists_prime_factor_aux n n (Nat.le_refl n) hn

private theorem exists_min_prime_factor_aux (n : Nat) (hn : 2 ≤ n) :
    ∀ (rem k : Nat), k + rem = n + 1 → 2 ≤ k →
      (∀ d, 2 ≤ d → d < k → ¬ (d ∣ n)) →
      ∃ p, IsPrime p ∧ p ∣ n ∧ ∀ q, IsPrime q → q ∣ n → p ≤ q
  | 0, k, hsum, hk, hmin => by
    have hkn : n < k := by omega
    have hnp : IsPrime n := by
      refine ⟨hn, fun d hd1 hd2 => hmin d hd1 (by omega)⟩
    exact ⟨n, hnp, Nat.dvd_refl n, fun q hq hqn => by
      have hq2 : 2 ≤ q := hq.1
      by_cases hqn' : q < n
      · exact absurd hqn (hmin q hq2 (by omega))
      · omega⟩
  | rem + 1, k, hsum, hk, hmin => by
    by_cases hkd : k ∣ n
    · have hkp : IsPrime k := ⟨hk, fun d hd1 hd2 hd_k =>
        hmin d hd1 hd2 (Nat.dvd_trans hd_k hkd)⟩
      refine ⟨k, hkp, hkd, fun q hq hqn => ?_⟩
      by_cases hqk : q < k
      · exact absurd hqn (hmin q hq.1 hqk)
      · omega
    · exact exists_min_prime_factor_aux n hn rem (k + 1) (by omega) (by omega) (fun d hd1 hd2 => by
        by_cases hdk : d = k
        · subst hdk; exact hkd
        · exact hmin d hd1 (by omega))

private theorem exists_min_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ ∀ q, IsPrime q → q ∣ n → p ≤ q :=
  exists_min_prime_factor_aux n hn (n - 1) 2 (by omega) (by omega) (fun _ h1 h2 => by omega)

/-! ## Part 1: Forward Direction & Block-Reduction Congruence -/

/-- **Theorem 1 (Forward Direction of Giuga's Conjecture)**:
    Every prime `p` satisfies `GiugaProp p`. -/
theorem giuga_prime_forward {p : Nat} (hp : IsPrime p) : GiugaProp p := by
  unfold GiugaProp
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 1 ≤ p - 1 := by omega
  have hsum : sumNat ((List.range p).map (fun k => k ^ (p - 1))) % p = (p - 1) % p := by
    have h1 : sumNat ((List.range p).map (fun k => k ^ (p - 1))) % p =
        sumNat ((List.range p).map (fun k => if k = 0 then 0 else 1)) % p := by
      apply sumNat_mod_congr
      intro k hk
      have hk_lt : k < p := List.mem_range.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [Nat.zero_pow (by omega : 0 < p - 1)]
      · simp only [hk0, ↓reduceIte]
        have hk_mod : k % p ≠ 0 := by rw [Nat.mod_eq_of_lt hk_lt]; exact hk0
        rw [fermat_little hp hk_mod, Nat.mod_eq_of_lt hp2]
    have hcnt : sumNat ((List.range p).map (fun k => if k = 0 then 0 else 1)) = p - 1 := by
      have hrange : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem_range, List.getElem_cons_succ, List.getElem_map]
      rw [hrange, List.map_cons, sumNat]
      simp only [↓reduceIte, Nat.zero_add, List.map_map]
      have hones : ∀ m : Nat, sumNat ((List.range m).map (fun k => if k + 1 = 0 then 0 else 1)) = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ih =>
          rw [List.range_succ, List.map_append, sumNat_append, ih]
          simp [sumNat]
      exact hones (p - 1)
    rw [h1, hcnt]
  rw [Nat.add_mod 1, hsum, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : p - 1 < p),
      Nat.add_comm, Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- Block-reduction congruence: for `p ∣ n`,
    `∑_{k=0}^{n-1} k^e ≡ (n / p) * ∑_{r=0}^{p-1} r^e (mod p)`. -/
theorem sumNat_pow_block_mod {n p e : Nat} (hp : 0 < p) (hdvd : p ∣ n) :
    sumNat ((List.range n).map (fun k => k ^ e)) % p =
    ((n / p) * sumNat ((List.range p).map (fun r => r ^ e))) % p := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.mul_div_right q hp, Nat.mul_comm p q]
  induction q with
  | zero => simp [sumNat]
  | succ q' ih =>
    have hsplit : List.range ((q' + 1) * p) =
        List.range (q' * p) ++ (List.range p).map (fun r => q' * p + r) := by
      apply List.ext_getElem
      · simp [Nat.add_mul, Nat.one_mul]
      · intro i hi1 hi2
        simp only [List.length_range] at hi1
        by_cases hi : i < q' * p
        · rw [List.getElem_append_left (by simp [hi])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map]
          omega
    rw [hsplit, List.map_append, sumNat_append, List.map_map]
    have hblock : sumNat ((List.range p).map ((fun k => k ^ e) ∘ fun r => q' * p + r)) % p =
        sumNat ((List.range p).map (fun r => r ^ e)) % p := by
      apply sumNat_mod_congr
      intro r _
      dsimp only [Function.comp_def]
      rw [← pow_mod_eq_giuga (q' * p + r), Nat.mul_comm q' p, Nat.mul_add_mod, pow_mod_eq_giuga]
    rw [Nat.add_mod, ih, hblock, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-! ## Part 2: Giuga–Carmichael Structural Reduction (Cross-Domain Transfer) -/

/-- **Theorem 2 (Squarefree Property of Counterexamples)**:
    If `n ≥ 2` satisfies `GiugaProp n` and `p` is prime with `p ∣ n`, then `¬ (p * p ∣ n)`. -/
theorem giuga_counterexample_squarefree {n p : Nat} (_hn : 2 ≤ n) (hg : GiugaProp n)
    (hp : IsPrime p) (hdvd : p ∣ n) : ¬ (p * p ∣ n) := by
  intro hpp
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hdiv_p : p ∣ n / p := by
    rcases hpp with ⟨q, rfl⟩
    rw [Nat.mul_assoc, Nat.mul_div_right _ hp0]
    exact ⟨q, rfl⟩
  have hmod_n : (1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))) % p = 0 :=
    mod_eq_zero_of_dvd_giuga (Nat.dvd_trans hdvd (dvd_of_mod_eq_zero_giuga hg))
  have hblock := sumNat_pow_block_mod (e := n - 1) hp0 hdvd
  rcases hdiv_p with ⟨m, hm⟩
  rw [hm] at hblock
  have hsum_0 : sumNat ((List.range n).map (fun k => k ^ (n - 1))) % p = 0 := by
    rw [hblock, Nat.mul_assoc, Nat.mul_mod_right]
  rw [Nat.add_mod 1, hsum_0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod_n
  omega

/-- **Theorem 3 (Korselt / Carmichael Condition via `ChevalleyWarning.sum_pow_mod_p`)**:
    If `n ≥ 2` satisfies `GiugaProp n` and `p` is prime with `p ∣ n`, then `(p - 1) ∣ (n - 1)`. -/
theorem giuga_counterexample_p_sub_one_dvd {n p : Nat} (_hn : 2 ≤ n) (hg : GiugaProp n)
    (hp : IsPrime p) (hdvd : p ∣ n) : (p - 1) ∣ (n - 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hp1_pos : 0 < p - 1 := by omega
  by_cases hd : (p - 1) ∣ (n - 1)
  · exact hd
  · exfalso
    let r := (n - 1) % (p - 1)
    have hr_lt : r < p - 1 := Nat.mod_lt (n - 1) hp1_pos
    have hr_pos : 1 ≤ r := by
      have hr0 : r ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      omega
    let q := (n - 1) / (p - 1)
    have hdecomp : n - 1 = (p - 1) * q + r := (Nat.div_add_mod (n - 1) (p - 1)).symm
    have hpow_congr : ∀ k : Nat, k ^ (n - 1) % p = k ^ r % p := by
      intro k
      by_cases hk0 : k % p = 0
      · have h1 : k ^ (n - 1) % p = 0 := by
          rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow (by omega : 0 < n - 1), Nat.zero_mod]
        have h2 : k ^ r % p = 0 := by
          rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow hr_pos, Nat.zero_mod]
        rw [h1, h2]
      · have hflt := fermat_little hp hk0
        rw [hdecomp, Nat.pow_add, Nat.pow_mul]
        rw [Nat.mul_mod, ← pow_mod_eq_giuga (k ^ (p - 1)) q p, hflt, Nat.one_pow,
            Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul, Nat.mod_mod]
    have hsum_p : sumNat ((List.range p).map (fun k => k ^ (n - 1))) % p = 0 := by
      rw [sumNat_mod_congr p (List.range p) (fun k => k ^ (n - 1)) (fun k => k ^ r)
        (fun k _ => hpow_congr k)]
      exact sum_pow_mod_p hp hr_lt
    have hblock := sumNat_pow_block_mod (e := n - 1) hp0 hdvd
    rw [Nat.mul_mod, hsum_p, Nat.mul_zero, Nat.zero_mod] at hblock
    have hmod_n : (1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))) % p = 0 :=
      mod_eq_zero_of_dvd_giuga (Nat.dvd_trans hdvd (dvd_of_mod_eq_zero_giuga hg))
    rw [Nat.add_mod 1, hblock, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod_n
    omega

/-- **Theorem 4 (Giuga Condition)**:
    If `n ≥ 2` satisfies `GiugaProp n` and `p` is prime with `p ∣ n`, then `p ∣ (n / p - 1)`. -/
theorem giuga_counterexample_p_dvd_quot_sub_one {n p : Nat} (hn : 2 ≤ n) (hg : GiugaProp n)
    (hp : IsPrime p) (hdvd : p ∣ n) : p ∣ (n / p - 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hp_sub : (p - 1) ∣ (n - 1) := giuga_counterexample_p_sub_one_dvd hn hg hp hdvd
  rcases hp_sub with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    by_cases hq0 : q = 0
    · subst hq0; simp at hq; omega
    · omega
  have hpow_congr : ∀ k : Nat, k ^ (n - 1) % p = k ^ (p - 1) % p := by
    intro k
    by_cases hk0 : k % p = 0
    · have h1 : k ^ (n - 1) % p = 0 := by
        rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow (by omega : 0 < n - 1), Nat.zero_mod]
      have h2 : k ^ (p - 1) % p = 0 := by
        rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow (by omega : 0 < p - 1), Nat.zero_mod]
      rw [h1, h2]
    · have hflt := fermat_little hp hk0
      rw [hq, Nat.pow_mul, ← pow_mod_eq_giuga (k ^ (p - 1)) q p, hflt, Nat.one_pow,
          Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hsum_p : sumNat ((List.range p).map (fun k => k ^ (n - 1))) % p = (p - 1) % p := by
    rw [sumNat_mod_congr p (List.range p) (fun k => k ^ (n - 1)) (fun k => k ^ (p - 1))
      (fun k _ => hpow_congr k)]
    have hg_p := giuga_prime_forward hp
    unfold GiugaProp at hg_p
    have h1 := Nat.dvd_of_mod_eq_zero hg_p
    rcases h1 with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      by_cases hm0 : m = 0
      · subst hm0; omega
      · omega
    have hsum_eq : sumNat ((List.range p).map (fun k => k ^ (p - 1))) = p * (m - 1) + (p - 1) := by
      have : p * m = p * (m - 1) + p := by
        calc
          p * m = p * (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
          _ = p * (m - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsum_eq, Nat.mul_add_mod]
  have hblock := sumNat_pow_block_mod (e := n - 1) hp0 hdvd
  rw [Nat.mul_mod (n / p), hsum_p, ← Nat.mul_mod] at hblock
  have hmod_n : (1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))) % p = 0 :=
    mod_eq_zero_of_dvd_giuga (Nat.dvd_trans hdvd (dvd_of_mod_eq_zero_giuga hg))
  rw [Nat.add_mod 1, hblock, ← Nat.add_mod] at hmod_n
  have hadd : (1 + (n / p) * (p - 1)) + (n / p - 1) = (n / p) * p := by
    have hqp : 1 ≤ n / p := by
      rcases hdvd with ⟨k, rfl⟩
      rw [Nat.mul_div_right _ hp0]
      by_cases hk0 : k = 0
      · subst hk0; simp at hn
      · omega
    rw [Nat.mul_sub, Nat.mul_one]
    have hle : n / p ≤ (n / p) * p := Nat.le_mul_of_pos_right _ hp0
    omega
  have hdvd_lhs : p ∣ 1 + (n / p) * (p - 1) := dvd_of_mod_eq_zero_giuga hmod_n
  have hdvd_rhs : p ∣ (n / p) * p := Nat.dvd_mul_left p (n / p)
  rcases hdvd_lhs with ⟨a, ha⟩
  rcases hdvd_rhs with ⟨b, hb⟩
  have hdiff : n / p - 1 = p * (b - a) := by
    rw [Nat.mul_sub]
    omega
  exact ⟨b - a, hdiff⟩

/-- **Theorem 5 (Parity of Counterexamples)**:
    Any composite `n` satisfying `GiugaProp n` must be odd (`n % 2 = 1`). -/
theorem giuga_counterexample_odd {n : Nat} (hcomp : IsComposite n) (hg : GiugaProp n) :
    n % 2 = 1 := by
  by_cases hodd : n % 2 = 1
  · exact hodd
  · exfalso
    have hn2 : 2 ≤ n := hcomp.1
    have h2_dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_prime : IsPrime 2 := ⟨Nat.le_refl 2, fun d hd1 hd2 => by omega⟩
    have hsq := giuga_counterexample_squarefree hn2 hg h2_prime h2_dvd
    have hn_div_2 : 2 ≤ n / 2 := by
      rcases h2_dvd with ⟨k, rfl⟩
      rw [Nat.mul_div_right _ (by omega)]
      by_cases hk0 : k = 0
      · subst hk0; simp at hn2
      · by_cases hk1 : k = 1
        · subst hk1; exact absurd h2_prime hcomp.2
        · omega
    rcases exists_prime_factor hn_div_2 with ⟨q, hq_p, hq_div⟩
    have hq_dvd : q ∣ n := Nat.dvd_trans hq_div (Nat.div_dvd_of_dvd h2_dvd)
    have hq_ne_2 : q ≠ 2 := by
      intro hq2; subst hq2
      apply hsq
      rcases h2_dvd with ⟨k, rfl⟩
      rw [Nat.mul_div_right _ (by omega)] at hq_div
      rcases hq_div with ⟨m, rfl⟩
      exact ⟨m, by rw [Nat.mul_assoc]⟩
    have hq_odd : q % 2 = 1 := by
      have hq2 : 2 ≤ q := hq_p.1
      by_cases hqe : q % 2 = 0
      · have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqe
        have hlt : 2 < q := by omega
        exact absurd h2q (hq_p.2 2 (Nat.le_refl 2) hlt)
      · omega
    have hq_sub := giuga_counterexample_p_sub_one_dvd hn2 hg hq_p hq_dvd
    have h2_q1 : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_n1 : 2 ∣ n - 1 := Nat.dvd_trans h2_q1 hq_sub
    rcases h2_dvd with ⟨a, ha⟩
    rcases h2_n1 with ⟨b, hb⟩
    omega

private theorem exists_sorted_prime_factors_aux :
    ∀ (m n : Nat), n ≤ m → 1 ≤ n →
      (∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n)) →
      ∃ P : List Nat, (∀ p ∈ P, IsPrime p) ∧ List.Pairwise (· < ·) P ∧ prodList P = n
  | 0, n, hle, hn, _ => by omega
  | m + 1, n, hle, hn, hsf => by
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨[], (fun _ h => by cases h), List.Pairwise.nil, rfl⟩
    · have hn2 : 2 ≤ n := by omega
      rcases exists_min_prime_factor hn2 with ⟨p, hp_p, hp_dvd, hp_min⟩
      have hp2 : 2 ≤ p := hp_p.1
      have hnot_pp : ¬ (p * p ∣ n) := hsf p hp_p hp_dvd
      have hnot_p_div : ¬ (p ∣ n / p) := by
        intro hd
        apply hnot_pp
        rcases hp_dvd with ⟨k, rfl⟩
        rw [Nat.mul_div_right _ (by omega)] at hd
        rcases hd with ⟨r, rfl⟩
        exact ⟨r, by rw [Nat.mul_assoc]⟩
      have hdiv_ge_1 : 1 ≤ n / p := by
        rcases hp_dvd with ⟨k, rfl⟩
        rw [Nat.mul_div_right _ (by omega)]
        by_cases hk0 : k = 0
        · subst hk0; simp at hn2
        · omega
      have hdiv_lt : n / p < n := by
        rcases hp_dvd with ⟨k, rfl⟩
        rw [Nat.mul_div_right _ (by omega)]
        have hk1 : 1 ≤ k := by
          by_cases hk0 : k = 0
          · subst hk0; simp at hn2
          · omega
        calc
          k = 1 * k := (Nat.one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right hp2 hk1
      have hsf_div : ∀ q, IsPrime q → q ∣ n / p → ¬ (q * q ∣ n / p) := by
        intro q hqp hqd hqq
        exact hsf q hqp (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd))
          (Nat.dvd_trans hqq (Nat.div_dvd_of_dvd hp_dvd))
      rcases exists_sorted_prime_factors_aux m (n / p) (by omega) hdiv_ge_1 hsf_div with
        ⟨P', hP'_p, hP'_pw, hP'_prod⟩
      have hlt_all : ∀ q ∈ P', p < q := by
        intro q hq
        have hqp := hP'_p q hq
        have hqd : q ∣ n / p := by
          rw [← hP'_prod]
          exact dvd_prodList_of_mem hq
        have hqn : q ∣ n := Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd)
        have hle_pq : p ≤ q := hp_min q hqp hqn
        have hne_pq : p ≠ q := by
          intro heq; subst heq; exact hnot_p_div hqd
        omega
      refine ⟨p :: P', ?_, List.pairwise_cons.mpr ⟨hlt_all, hP'_pw⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp_p
        · exact hP'_p q hq'
      · simp only [prodList, hP'_prod]
        exact Nat.mul_div_cancel' hp_dvd

private theorem exists_sorted_prime_factors {n : Nat} (hn : 1 ≤ n)
    (hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n)) :
    ∃ P : List Nat, (∀ p ∈ P, IsPrime p) ∧ List.Pairwise (· < ·) P ∧ prodList P = n :=
  exists_sorted_prime_factors_aux n n (Nat.le_refl n) hn hsf

private theorem not_dvd_prodList_of_forall_lt {p : Nat} (hp : IsPrime p) :
    ∀ (L : List Nat), (∀ q ∈ L, IsPrime q ∧ p < q) → ¬ (p ∣ prodList L)
  | [], _ => by
    simp only [prodList]
    intro hdvd
    have : 2 ≤ p := hp.1
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  | q :: s, hL => by
    simp only [prodList]
    intro hpt
    rcases prime_dvd_mul hp hpt with hpq | hps
    · have ⟨hq_p, hlt⟩ := hL q List.mem_cons_self
      have : p ≤ q := Nat.le_of_dvd (by have := hq_p.1; omega) hpq
      have hne : p ≠ q := by omega
      exact hq_p.2 p hp.1 hlt hpq
    · exact not_dvd_prodList_of_forall_lt hp s (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hps

private theorem prodList_dvd_of_pairwise_lt_dvd (X : Nat) :
    ∀ (P : List Nat), (∀ p ∈ P, IsPrime p) → List.Pairwise (· < ·) P →
      (∀ p ∈ P, p ∣ X) → prodList P ∣ X
  | [], _, _, _ => Nat.one_dvd X
  | p :: t, hp, hpw, hdvd => by
    rw [List.pairwise_cons] at hpw
    have hp_p := hp p List.mem_cons_self
    have hp_X := hdvd p List.mem_cons_self
    have ht_X := prodList_dvd_of_pairwise_lt_dvd X t
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hpw.2
      (fun q hq => hdvd q (List.mem_cons_of_mem _ hq))
    have hnot_p_t : ¬ (p ∣ prodList t) :=
      not_dvd_prodList_of_forall_lt hp_p t (fun q hq => ⟨hp q (List.mem_cons_of_mem _ hq), hpw.1 q hq⟩)
    rcases hp_X with ⟨a, ha⟩
    have hpt : prodList t ∣ p * a := by rw [← ha]; exact ht_X
    have hcop : ∀ (u v : Nat), p ∣ u * v → ¬ (p ∣ u) → p ∣ v := by
      intro u v huv hnu
      rcases prime_dvd_mul hp_p huv with hu | hv
      · exact absurd hu hnu
      · exact hv
    rcases ht_X with ⟨b, hb⟩
    -- Since p ∣ prodList t * b and ¬(p ∣ prodList t), p ∣ b!
    have hp_b : p ∣ b := by
      have : p ∣ prodList t * b := by rw [← hb]; exact ⟨a, ha⟩
      exact hcop (prodList t) b this hnot_p_t
    rcases hp_b with ⟨c, rfl⟩
    exact ⟨c, by rw [hb, prodList]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩

/-- **Theorem 6 (Giuga–Carmichael Structural Equivalence)**:
    For any `n ≥ 2`, `GiugaProp n` holds if and only if for every prime `p ∣ n`,
    `¬(p² ∣ n)`, `(p - 1) ∣ (n - 1)`, and `p ∣ (n / p - 1)`. -/
theorem giuga_composite_iff_giuga_carmichael {n : Nat} (hn : 2 ≤ n) :
    GiugaProp n ↔
      (∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) ∧ (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)) := by
  constructor
  · intro hg p hp hdvd
    exact ⟨giuga_counterexample_squarefree hn hg hp hdvd,
           giuga_counterexample_p_sub_one_dvd hn hg hp hdvd,
           giuga_counterexample_p_dvd_quot_sub_one hn hg hp hdvd⟩
  · intro hcond
    have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) := fun p hp hd => (hcond p hp hd).1
    rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨P, hP_p, hP_pw, hP_prod⟩
    let S := 1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))
    have hdvd_S : ∀ p ∈ P, p ∣ S := by
      intro p hp_mem
      have hp := hP_p p hp_mem
      have hp2 : 2 ≤ p := hp.1
      have hp_dvd : p ∣ n := by rw [← hP_prod]; exact dvd_prodList_of_mem hp_mem
      have ⟨_, hpsub, hpq⟩ := hcond p hp hp_dvd
      rcases hpsub with ⟨q, hq⟩
      have hpow_congr : ∀ k : Nat, k ^ (n - 1) % p = k ^ (p - 1) % p := by
        intro k
        by_cases hk0 : k % p = 0
        · have h1 : k ^ (n - 1) % p = 0 := by
            rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow (by omega : 0 < n - 1), Nat.zero_mod]
          have h2 : k ^ (p - 1) % p = 0 := by
            rw [← pow_mod_eq_giuga, hk0, Nat.zero_pow (by omega : 0 < p - 1), Nat.zero_mod]
          rw [h1, h2]
        · have hflt := fermat_little hp hk0
          rw [hq, Nat.pow_mul, ← pow_mod_eq_giuga (k ^ (p - 1)) q p, hflt, Nat.one_pow,
              Nat.mod_eq_of_lt (by omega : 1 < p)]
      have hsum_p : sumNat ((List.range p).map (fun k => k ^ (n - 1))) % p = (p - 1) % p := by
        rw [sumNat_mod_congr p (List.range p) (fun k => k ^ (n - 1)) (fun k => k ^ (p - 1))
          (fun k _ => hpow_congr k)]
        have hg_p := giuga_prime_forward hp
        unfold GiugaProp at hg_p
        rcases Nat.dvd_of_mod_eq_zero hg_p with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          by_cases hm0 : m = 0
          · subst hm0; omega
          · omega
        have hsum_eq : sumNat ((List.range p).map (fun k => k ^ (p - 1))) = p * (m - 1) + (p - 1) := by
          have : p * m = p * (m - 1) + p := by
            calc
              p * m = p * (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
              _ = p * (m - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hsum_eq, Nat.mul_add_mod]
      have hblock := sumNat_pow_block_mod (e := n - 1) (by omega) hp_dvd
      rcases hpq with ⟨t, ht⟩
      have hdiv_ge_1 : 1 ≤ n / p := by
        rcases hp_dvd with ⟨k, rfl⟩
        rw [Nat.mul_div_right _ (by omega)]
        by_cases hk0 : k = 0
        · subst hk0; simp at hn
        · omega
      have hnp : n / p = p * t + 1 := by omega
      rw [hnp, Nat.mul_mod (p * t + 1), hsum_p, ← Nat.mul_mod, Nat.add_mul, Nat.one_mul,
          Nat.mul_assoc, Nat.mul_add_mod] at hblock
      apply dvd_of_mod_eq_zero_giuga
      change (1 + sumNat ((List.range n).map (fun k => k ^ (n - 1)))) % p = 0
      rw [Nat.add_mod 1, hblock, Nat.mod_eq_of_lt (by omega : 1 < p),
          Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.add_comm,
          Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hP_dvd_S := prodList_dvd_of_pairwise_lt_dvd S P hP_p hP_pw hdvd_S
    rw [hP_prod] at hP_dvd_S
    exact mod_eq_zero_of_dvd_giuga hP_dvd_S

/-! ## Part 3: Reciprocal Sum Obstruction, 9-Prime-Factor Theorem & 3.2B Lower Bound -/

private theorem pairwise_lt_nodup {L : List Nat} (h : List.Pairwise (· < ·) L) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => Nat.lt_irrefl a (h.1 a hm), ih h.2⟩

private theorem prime_dvd_prodList_mem {p : Nat} (hp : IsPrime p) :
    ∀ {P : List Nat}, (∀ q ∈ P, IsPrime q) → p ∣ prodList P → p ∈ P
  | [], _, hdvd => by
    simp only [prodList] at hdvd
    have : 2 ≤ p := hp.1
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  | q :: qs, hP, hdvd => by
    simp only [prodList] at hdvd
    rcases prime_dvd_mul hp hdvd with hpq | hpqs
    · have hq := hP q List.mem_cons_self
      have heq : p = q := by
        by_cases hne : p = q
        · exact hne
        · exfalso
          have hlt : p < q := by
            by_cases h1 : p < q
            · exact h1
            · exfalso
              have hqp : q < p := by omega
              exact hp.2 q hq.1 hqp (by
                -- wait: hpq is p ∣ q, not q ∣ p!
                have : q < p := hqp
                have : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hpq
                omega)
          exact hq.2 p hp.1 hlt hpq
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (prime_dvd_prodList_mem hp (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hpqs)

/-- **Theorem 7 (Reciprocal Sum Obstruction)**:
    If `n` is composite and satisfies `GiugaProp n`, and `P` is a nodup list of primes
    with `prodList P = n`, then `∑_{p ∈ P} (n / p) ≥ n + 1` (i.e. `∑_{p ∈ P} 1/p > 1`). -/
theorem giuga_reciprocal_sum_gt_one {n : Nat} (hcomp : IsComposite n) (hg : GiugaProp n)
    (P : List Nat) (hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p) (hP_prod : prodList P = n) :
    n + 1 ≤ sumNat (P.map (fun p => n / p)) := by
  have hn2 : 2 ≤ n := hcomp.1
  have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) :=
    fun p hp hd => giuga_counterexample_squarefree hn2 hg hp hd
  rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨Ps, hPs_p, hPs_pw, hPs_prod⟩
  let S := sumNat (P.map (fun p => n / p))
  have hP_len2 : 2 ≤ P.length := by
    cases P with
    | nil => simp [prodList] at hP_prod; omega
    | cons p1 t =>
      cases t with
      | nil =>
        simp only [prodList, Nat.mul_one] at hP_prod
        subst hP_prod
        exact absurd (hP_p p1 List.mem_cons_self) hcomp.2
      | cons _ _ => simp
  have hS_ge2 : 2 ≤ S := by
    have hall1 : ∀ p ∈ P, 1 ≤ n / p := by
      intro p hp_mem
      have hp_dvd : p ∣ n := by rw [← hP_prod]; exact dvd_prodList_of_mem hp_mem
      rcases hp_dvd with ⟨k, rfl⟩
      have hp2 := (hP_p p hp_mem).1
      rw [Nat.mul_div_right _ (by omega)]
      by_cases hk0 : k = 0
      · subst hk0; simp at hn2
      · omega
    have hle : P.length ≤ S := by
      clear hP_nd hP_prod hsf hPs_p hPs_pw hPs_prod hP_len2
      induction P with
      | nil => simp [S]
      | cons a t ih =>
        simp only [List.length_cons, S, List.map_cons, sumNat]
        have ha := hall1 a List.mem_cons_self
        have ht := ih (fun q hq => hP_p q (List.mem_cons_of_mem _ hq))
          (fun q hq => hall1 q (List.mem_cons_of_mem _ hq))
        omega
    omega
  have hdvd_S1 : ∀ p ∈ Ps, p ∣ S - 1 := by
    intro p hp_mem
    have hp := hPs_p p hp_mem
    have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
    have hp_in_P : p ∈ P := prime_dvd_prodList_mem hp hP_p (by rw [hP_prod]; exact hp_dvd)
    have hsplit := sumNat_map_erase_giuga (fun q => n / q) P p hp_in_P
    have hp_quot : p ∣ n / p - 1 := giuga_counterexample_p_dvd_quot_sub_one hn2 hg hp hp_dvd
    have hp_rest : p ∣ sumNat ((P.erase p).map (fun q => n / q)) := by
      have hgen : ∀ (L : List Nat), (∀ q ∈ L, q ∈ P ∧ q ≠ p) →
          p ∣ sumNat (L.map (fun q => n / q)) := by
        intro L
        induction L with
        | nil => intro _; simp [sumNat]
        | cons q qs ih =>
          intro hL
          simp only [List.map_cons, sumNat]
          have hq_mem := (hL q List.mem_cons_self).1
          have hqp : q ≠ p := (hL q List.mem_cons_self).2
          have hpq_dvd : p ∣ n / q := by
            have hq_dvd : q ∣ n := by rw [← hP_prod]; exact dvd_prodList_of_mem hq_mem
            have hp_dvd_mul : p ∣ q * (n / q) := by
              rw [Nat.mul_div_cancel' hq_dvd]; exact hp_dvd
            rcases prime_dvd_mul hp hp_dvd_mul with hpq | hpnq
            · exfalso
              have hq_p := hP_p q hq_mem
              have : p = q := by
                have hp2 := hp.1
                have hq2 := hq_p.1
                by_cases hlt : p < q
                · exact absurd hpq (hq_p.2 p hp2 hlt)
                · have : p ≤ q := Nat.le_of_dvd (by omega) hpq
                  omega
              exact hqp this.symm
            · exact hpnq
          exact Nat.dvd_add hpq_dvd (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)))
      apply hgen
      intro q hq
      exact ⟨List.mem_of_mem_erase hq, ne_of_mem_erase_nodup hP_nd hq⟩
    have h1_le_np : 1 ≤ n / p := by
      rcases hp_dvd with ⟨k, rfl⟩
      have hp2 := hp.1
      rw [Nat.mul_div_right _ (by omega)]
      by_cases hk0 : k = 0
      · subst hk0; simp at hn2
      · omega
    have hS1_eq : S - 1 = (n / p - 1) + sumNat ((P.erase p).map (fun q => n / q)) := by
      change sumNat (P.map (fun q => n / q)) - 1 = _
      omega
    rw [hS1_eq]
    exact Nat.dvd_add hp_quot hp_rest
  have hPs_dvd := prodList_dvd_of_pairwise_lt_dvd (S - 1) Ps hPs_p hPs_pw hdvd_S1
  rw [hPs_prod] at hPs_dvd
  rcases hPs_dvd with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; omega
    · omega
  have hle_n : n ≤ S - 1 := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * m := Nat.mul_le_mul_left n hm1
      _ = S - 1 := hm.symm
  omega

private theorem odd_prime_ge_3 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.1
  omega

private theorem odd_prime_gt_3_ge_5 {p : Nat} (_hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 3 < p) :
    5 ≤ p := by omega

private theorem odd_prime_gt_5_ge_7 {p : Nat} (_hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 5 < p) :
    7 ≤ p := by omega

private theorem odd_prime_gt_7_ge_11 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 7 < p) :
    11 ≤ p := by
  by_cases h9 : p = 9
  · subst h9; exact absurd ⟨3, rfl⟩ (hp.2 3 (by omega) (by omega))
  · omega

private theorem odd_prime_gt_11_ge_13 {p : Nat} (_hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 11 < p) :
    13 ≤ p := by omega

private theorem odd_prime_gt_13_ge_17 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 13 < p) :
    17 ≤ p := by
  by_cases h15 : p = 15
  · subst h15; exact absurd ⟨5, rfl⟩ (hp.2 3 (by omega) (by omega))
  · omega

private theorem odd_prime_gt_17_ge_19 {p : Nat} (_hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 17 < p) :
    19 ≤ p := by omega

private theorem odd_prime_gt_19_ge_23 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 19 < p) :
    23 ≤ p := by
  by_cases h21 : p = 21
  · subst h21; exact absurd ⟨7, rfl⟩ (hp.2 3 (by omega) (by omega))
  · omega

private theorem odd_prime_gt_23_ge_29 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hgt : 23 < p) :
    29 ≤ p := by
  by_cases h25 : p = 25
  · subst h25; exact absurd ⟨5, rfl⟩ (hp.2 5 (by omega) (by omega))
  · by_cases h27 : p = 27
    · subst h27; exact absurd ⟨9, rfl⟩ (hp.2 3 (by omega) (by omega))
    · omega

private theorem sorted_odd_primes_lb (P : List Nat) (hP_p : ∀ p ∈ P, IsPrime p)
    (hP_odd : ∀ p ∈ P, p % 2 = 1) (hP_pw : List.Pairwise (· < ·) P) :
    (∀ h : 0 < P.length, 3 ≤ P[0]'h) ∧
    (∀ h : 1 < P.length, 5 ≤ P[1]'h) ∧
    (∀ h : 2 < P.length, 7 ≤ P[2]'h) ∧
    (∀ h : 3 < P.length, 11 ≤ P[3]'h) ∧
    (∀ h : 4 < P.length, 13 ≤ P[4]'h) ∧
    (∀ h : 5 < P.length, 17 ≤ P[5]'h) ∧
    (∀ h : 6 < P.length, 19 ≤ P[6]'h) ∧
    (∀ h : 7 < P.length, 23 ≤ P[7]'h) ∧
    (∀ h : 8 < P.length, 29 ≤ P[8]'h) := by
  have hmem : ∀ (i : Nat) (hi : i < P.length), IsPrime (P[i]'hi) ∧ (P[i]'hi) % 2 = 1 :=
    fun i hi => ⟨hP_p _ (List.getElem_mem hi), hP_odd _ (List.getElem_mem hi)⟩
  have hlt : ∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length), i < j → P[i]'hi < P[j]'hj := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hP_pw i j hi hj hij
  have h0 : ∀ h : 0 < P.length, 3 ≤ P[0]'h := fun h =>
    odd_prime_ge_3 (hmem 0 h).1 (hmem 0 h).2
  have h1 : ∀ h : 1 < P.length, 5 ≤ P[1]'h := fun h =>
    odd_prime_gt_3_ge_5 (hmem 1 h).1 (hmem 1 h).2 (Nat.lt_of_le_of_lt (h0 (by omega)) (hlt 0 1 (by omega) h (by omega)))
  have h2 : ∀ h : 2 < P.length, 7 ≤ P[2]'h := fun h =>
    odd_prime_gt_5_ge_7 (hmem 2 h).1 (hmem 2 h).2 (Nat.lt_of_le_of_lt (h1 (by omega)) (hlt 1 2 (by omega) h (by omega)))
  have h3 : ∀ h : 3 < P.length, 11 ≤ P[3]'h := fun h =>
    odd_prime_gt_7_ge_11 (hmem 3 h).1 (hmem 3 h).2 (Nat.lt_of_le_of_lt (h2 (by omega)) (hlt 2 3 (by omega) h (by omega)))
  have h4 : ∀ h : 4 < P.length, 13 ≤ P[4]'h := fun h =>
    odd_prime_gt_11_ge_13 (hmem 4 h).1 (hmem 4 h).2 (Nat.lt_of_le_of_lt (h3 (by omega)) (hlt 3 4 (by omega) h (by omega)))
  have h5 : ∀ h : 5 < P.length, 17 ≤ P[5]'h := fun h =>
    odd_prime_gt_13_ge_17 (hmem 5 h).1 (hmem 5 h).2 (Nat.lt_of_le_of_lt (h4 (by omega)) (hlt 4 5 (by omega) h (by omega)))
  have h6 : ∀ h : 6 < P.length, 19 ≤ P[6]'h := fun h =>
    odd_prime_gt_17_ge_19 (hmem 6 h).1 (hmem 6 h).2 (Nat.lt_of_le_of_lt (h5 (by omega)) (hlt 5 6 (by omega) h (by omega)))
  have h7 : ∀ h : 7 < P.length, 23 ≤ P[7]'h := fun h =>
    odd_prime_gt_19_ge_23 (hmem 7 h).1 (hmem 7 h).2 (Nat.lt_of_le_of_lt (h6 (by omega)) (hlt 6 7 (by omega) h (by omega)))
  have h8 : ∀ h : 8 < P.length, 29 ≤ P[8]'h := fun h =>
    odd_prime_gt_23_ge_29 (hmem 8 h).1 (hmem 8 h).2 (Nat.lt_of_le_of_lt (h7 (by omega)) (hlt 7 8 (by omega) h (by omega)))
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem mul_div_le_of_dvd_le {M q p n : Nat} (hq : 0 < q) (hdvd : q ∣ M) (hle : q ≤ p) :
    M * (n / p) ≤ (M / q) * n := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_div_right _ hq, Nat.mul_comm q k, Nat.mul_assoc]
  apply Nat.mul_le_mul_left k
  calc
    q * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hle
    _ ≤ n := Nat.mul_div_le n p

/-- **Theorem 8 (9-Prime-Factor Lower Bound for Giuga Counterexamples)**:
    Any composite `n` satisfying `GiugaProp n` must have at least `9` distinct prime factors. -/
theorem giuga_min_nine_prime_factors {n : Nat} (hcomp : IsComposite n) (hg : GiugaProp n)
    (P : List Nat) (_hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p) (hP_prod : prodList P = n) :
    9 ≤ P.length := by
  have hn2 : 2 ≤ n := hcomp.1
  have hn_odd := giuga_counterexample_odd hcomp hg
  have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) :=
    fun p hp hd => giuga_counterexample_squarefree hn2 hg hp hd
  rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨Ps, hPs_p, hPs_pw, hPs_prod⟩
  have hPs_nd : Ps.Nodup := pairwise_lt_nodup hPs_pw
  have hPs_sub : ∀ p ∈ Ps, p ∈ P := by
    intro p hp_mem
    have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
    exact prime_dvd_prodList_mem (hPs_p p hp_mem) hP_p (by rw [hP_prod]; exact hp_dvd)
  have hlen_le : Ps.length ≤ P.length := length_le_of_nodup_subset hPs_nd hPs_sub
  by_cases hge9 : 9 ≤ Ps.length
  · omega
  · exfalso
    have hPs_odd : ∀ p ∈ Ps, p % 2 = 1 := by
      intro p hp_mem
      have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
      rcases hp_dvd with ⟨k, hk⟩
      by_cases hk0 : p % 2 = 0
      · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hk0
        have h2n : 2 ∣ n := Nat.dvd_trans h2p ⟨k, hk⟩
        have : n % 2 = 0 := mod_eq_zero_of_dvd_giuga h2n
        omega
      · omega
    have hlb := sorted_odd_primes_lb Ps hPs_p hPs_odd hPs_pw
    let M : Nat := 223092870 -- 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23
    have hrec := giuga_reciprocal_sum_gt_one hcomp hg Ps hPs_nd hPs_p hPs_prod
    have hM_ge : M * (n + 1) ≤ M * sumNat (Ps.map (fun p => n / p)) :=
      Nat.mul_le_mul_left M hrec
    have hsum_le : M * sumNat (Ps.map (fun p => n / p)) ≤ 222866899 * n := by
      rw [← sumNat_map_mul_left]
      rcases hlb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
      have hle8 : Ps.length ≤ 8 := by omega
      cases Ps with
      | nil => simp [sumNat]
      | cons p0 t0 =>
        have hp0 : 3 ≤ p0 := h0 (by simp)
        have hm0 : M * (n / p0) ≤ 74364290 * n := mul_div_le_of_dvd_le (by omega) ⟨74364290, rfl⟩ hp0
        cases t0 with
        | nil => simp [sumNat]; omega
        | cons p1 t1 =>
          have hp1 : 5 ≤ p1 := h1 (by simp)
          have hm1 : M * (n / p1) ≤ 44618574 * n := mul_div_le_of_dvd_le (by omega) ⟨44618574, rfl⟩ hp1
          cases t1 with
          | nil => simp [sumNat]; omega
          | cons p2 t2 =>
            have hp2 : 7 ≤ p2 := h2 (by simp)
            have hm2 : M * (n / p2) ≤ 31870410 * n := mul_div_le_of_dvd_le (by omega) ⟨31870410, rfl⟩ hp2
            cases t2 with
            | nil => simp [sumNat]; omega
            | cons p3 t3 =>
              have hp3 : 11 ≤ p3 := h3 (by simp)
              have hm3 : M * (n / p3) ≤ 20281170 * n := mul_div_le_of_dvd_le (by omega) ⟨20281170, rfl⟩ hp3
              cases t3 with
              | nil => simp [sumNat]; omega
              | cons p4 t4 =>
                have hp4 : 13 ≤ p4 := h4 (by simp)
                have hm4 : M * (n / p4) ≤ 17160990 * n := mul_div_le_of_dvd_le (by omega) ⟨17160990, rfl⟩ hp4
                cases t4 with
                | nil => simp [sumNat]; omega
                | cons p5 t5 =>
                  have hp5 : 17 ≤ p5 := h5 (by simp)
                  have hm5 : M * (n / p5) ≤ 13123110 * n := mul_div_le_of_dvd_le (by omega) ⟨13123110, rfl⟩ hp5
                  cases t5 with
                  | nil => simp [sumNat]; omega
                  | cons p6 t6 =>
                    have hp6 : 19 ≤ p6 := h6 (by simp)
                    have hm6 : M * (n / p6) ≤ 11741730 * n := mul_div_le_of_dvd_le (by omega) ⟨11741730, rfl⟩ hp6
                    cases t6 with
                    | nil => simp [sumNat]; omega
                    | cons p7 t7 =>
                      have hp7 : 23 ≤ p7 := h7 (by simp)
                      have hm7 : M * (n / p7) ≤ 9699690 * n := mul_div_le_of_dvd_le (by omega) ⟨9699690, rfl⟩ hp7
                      cases t7 with
                      | nil => simp [sumNat]; omega
                      | cons _ _ => simp at hle8
    have hcontra : M * (n + 1) ≤ 222866899 * n := Nat.le_trans hM_ge hsum_le
    dsimp only [M] at hcontra
    omega

private theorem prodList_pos_of_all_pos :
    ∀ (L : List Nat), (∀ x ∈ L, 1 ≤ x) → 1 ≤ prodList L
  | [], _ => Nat.le_refl 1
  | a :: t, h => by
    simp only [prodList]
    have ha := h a List.mem_cons_self
    have ht := prodList_pos_of_all_pos t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.mul_pos ha ht

/-- **Theorem 9 (Explicit 3.2-Billion Lower Bound)**:
    Any composite `n` satisfying `GiugaProp n` must satisfy `n ≥ 3234846615`
    (`= 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29`). -/
theorem giuga_counterexample_gt_3billion {n : Nat} (hcomp : IsComposite n) (hg : GiugaProp n) :
    3234846615 ≤ n := by
  have hn2 : 2 ≤ n := hcomp.1
  have hn_odd := giuga_counterexample_odd hcomp hg
  have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) :=
    fun p hp hd => giuga_counterexample_squarefree hn2 hg hp hd
  rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨Ps, hPs_p, hPs_pw, hPs_prod⟩
  have hPs_nd : Ps.Nodup := pairwise_lt_nodup hPs_pw
  have h9 := giuga_min_nine_prime_factors hcomp hg Ps hPs_nd hPs_p hPs_prod
  have hPs_odd : ∀ p ∈ Ps, p % 2 = 1 := by
    intro p hp_mem
    have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
    rcases hp_dvd with ⟨k, hk⟩
    by_cases hk0 : p % 2 = 0
    · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hk0
      have h2n : 2 ∣ n := Nat.dvd_trans h2p ⟨k, hk⟩
      have : n % 2 = 0 := mod_eq_zero_of_dvd_giuga h2n
      omega
    · omega
  rcases sorted_odd_primes_lb Ps hPs_p hPs_odd hPs_pw with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases Ps with
  | nil => simp at h9
  | cons p0 t0 =>
    cases t0 with
    | nil => simp at h9
    | cons p1 t1 =>
      cases t1 with
      | nil => simp at h9
      | cons p2 t2 =>
        cases t2 with
        | nil => simp at h9
        | cons p3 t3 =>
          cases t3 with
          | nil => simp at h9
          | cons p4 t4 =>
            cases t4 with
            | nil => simp at h9
            | cons p5 t5 =>
              cases t5 with
              | nil => simp at h9
              | cons p6 t6 =>
                cases t6 with
                | nil => simp at h9
                | cons p7 t7 =>
                  cases t7 with
                  | nil => simp at h9
                  | cons p8 rest =>
                    have hp0 : 3 ≤ p0 := h0 (by simp)
                    have hp1 : 5 ≤ p1 := h1 (by simp)
                    have hp2 : 7 ≤ p2 := h2 (by simp)
                    have hp3 : 11 ≤ p3 := h3 (by simp)
                    have hp4 : 13 ≤ p4 := h4 (by simp)
                    have hp5 : 17 ≤ p5 := h5 (by simp)
                    have hp6 : 19 ≤ p6 := h6 (by simp)
                    have hp7 : 23 ≤ p7 := h7 (by simp)
                    have hp8 : 29 ≤ p8 := h8 (by simp)
                    have hrest : 1 ≤ prodList rest :=
                      prodList_pos_of_all_pos rest (fun q hq => by
                        have := (hPs_p q (by simp [hq])).1; omega)
                    rw [← hPs_prod]
                    simp only [prodList]
                    calc
                      3234846615 = 3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * 1)))))))) := rfl
                      _ ≤ p0 * (p1 * (p2 * (p3 * (p4 * (p5 * (p6 * (p7 * (p8 * prodList rest)))))))) := by
                        apply Nat.mul_le_mul hp0
                        apply Nat.mul_le_mul hp1
                        apply Nat.mul_le_mul hp2
                        apply Nat.mul_le_mul hp3
                        apply Nat.mul_le_mul hp4
                        apply Nat.mul_le_mul hp5
                        apply Nat.mul_le_mul hp6
                        apply Nat.mul_le_mul hp7
                        exact Nat.mul_le_mul hp8 hrest

end GiugaConjecture
