import FrontierMath.FiniteFieldChar

/-!
# Odd Perfect Numbers Conjecture (OPEN, Antiquity)

The Odd Perfect Numbers Conjecture is one of the oldest open problems in mathematics:
does there exist any odd natural number `n` such that `σ(n) = 2 * n` (where `σ(n)` is the
sum of all positive divisors of `n`)? No odd perfect number is known, and the problem
remains **OPEN**.

This module formalizes in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

1. **Part 1 — Multiplicative Theory of `σ(n)` & Euclid's Theorem**:
   - `sigma_prime_pow`: `(p - 1) * σ(p^k) = p^(k+1) - 1` for prime `p`.
   - `sigma_mul_coprime`: `σ(a * b) = σ(a) * σ(b)` when `gcd(a, b) = 1`.
   - `euclid_even_perfect`: `2^(p-1) * (2^p - 1)` is perfect whenever `2^p - 1` is prime.
2. **Part 2 — Euler's Form & Mod-4 Congruence**:
   - `euler_odd_perfect_form`: any odd perfect number has the form `n = p^α * m^2` with
     `p` prime, `p ≡ 1 (mod 4)`, `α ≡ 1 (mod 4)`, and `p ∤ m`.
   - `odd_perfect_mod_four`: any odd perfect number satisfies `n ≡ 1 (mod 4)`.
3. **Part 3 — Abundance Obstructions & Sylvester's Prime-Factor Lower Bounds**:
   - `odd_perfect_not_div_105`: `105 ∤ n` for any odd perfect number `n`.
   - `odd_perfect_min_three_prime_factors`: `ω(n) ≥ 3`.
   - `odd_perfect_min_four_prime_factors`: `ω(n) ≥ 4` (including eliminating `3^a * 5^b * 11^c` and `3^a * 5^b * 13^c`).
   - `odd_perfect_min_seven_prime_factors_of_not_dvd_3`: if `3 ∤ n`, then `ω(n) ≥ 7`.
-/

namespace OddPerfect

open FiniteFieldChar

/-- List of all positive divisors of `n`. -/
def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (0 < d ∧ d ∣ n))

/-- Sum-of-divisors function `σ(n)`. -/
def sigma (n : Nat) : Nat :=
  (divisors n).sum

/-- `n` is a perfect number if `n > 0` and `σ(n) = 2 * n`. -/
def IsPerfect (n : Nat) : Prop :=
  0 < n ∧ sigma n = 2 * n

/-- `n` is an odd perfect number. -/
def IsOddPerfect (n : Nat) : Prop :=
  IsPerfect n ∧ n % 2 = 1

/-! ## General List & Arithmetic Helpers -/

private def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

private theorem prodList_pos {L : List Nat} (h : ∀ x ∈ L, 0 < x) : 0 < prodList L := by
  induction L with
  | nil => simp [prodList]
  | cons a t ih =>
    simp only [prodList]
    exact Nat.mul_pos (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem mem_prodList_dvd {x : Nat} {L : List Nat} (hx : x ∈ L) : x ∣ prodList L := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨prodList t, rfl⟩
    · exact Nat.dvd_trans (ih ht) ⟨a, Nat.mul_comm a (prodList t)⟩

private def removeNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeNat a xs

private theorem removeNat_sum {a : Nat} {L : List Nat} (ha : a ∈ L) :
    L.sum = a + (removeNat a L).sum := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [removeNat]
    by_cases hxa : x = a
    · subst hxa; simp [List.sum_cons]
    · simp only [hxa, ↓reduceIte, List.sum_cons]
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      have ih' := ih ha'
      omega

private theorem removeNat_nodup {a : Nat} {L : List Nat} (hnd : L.Nodup) :
    (removeNat a L).Nodup := by
  induction L with
  | nil => simp [removeNat]
  | cons x xs ih =>
    have hpx := List.nodup_cons.mp hnd
    simp only [removeNat]
    by_cases hxa : x = a
    · simp [hxa, hpx.2]
    · simp only [hxa, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih hpx.2⟩
      intro hmem
      have : x ∈ xs := by
        clear hpx ih hxa hnd
        induction xs with
        | nil => simp [removeNat] at hmem
        | cons y ys ihy =>
          simp only [removeNat] at hmem
          by_cases hya : y = a
          · simp [hya] at hmem; exact List.mem_cons_of_mem _ hmem
          · simp [hya] at hmem
            rcases hmem with rfl | hmem'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihy hmem')
      exact hpx.1 this

private theorem mem_removeNat_iff {a : Nat} {L : List Nat} (hnd : L.Nodup) :
    ∀ x, x ∈ removeNat a L ↔ x ∈ L ∧ x ≠ a := by
  induction L with
  | nil => intro x; simp [removeNat]
  | cons y ys ih =>
    have hpy := List.nodup_cons.mp hnd
    intro x
    simp only [removeNat]
    by_cases hya : y = a
    · subst hya
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hx; refine ⟨Or.inr hx, ?_⟩; rintro rfl; exact hpy.1 hx
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    · simp only [hya, ↓reduceIte, List.mem_cons, ih hpy.2]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hya⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

private theorem sum_eq_of_nodup_equiv {L1 L2 : List Nat} (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (heqv : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1.sum = L2.sum := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List Nat) := (heqv b).mpr List.mem_cons_self
      simp at this
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (heqv a).mp List.mem_cons_self
    have hsum2 := removeNat_sum ha2
    have hnd2' := removeNat_nodup (a := a) hnd2
    have heqv' : ∀ x, x ∈ t ↔ x ∈ removeNat a L2 := by
      intro x
      rw [mem_removeNat_iff hnd2]
      constructor
      · intro hx
        refine ⟨(heqv x).mp (List.mem_cons_of_mem _ hx), ?_⟩
        rintro rfl
        exact hpt.1 hx
      · rintro ⟨hx2, hne⟩
        have hx1 := (heqv x).mpr hx2
        rcases List.mem_cons.mp hx1 with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have iht := ih hpt.2 hnd2' heqv'
    simp only [List.sum_cons]
    omega

private theorem coprime_of_prime_not_dvd {p d : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ d)) :
    Nat.gcd p d = 1 := by
  have hg_dvd_p : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
  have hg_dvd_d : Nat.gcd p d ∣ d := Nat.gcd_dvd_right p d
  have hp_pos : 0 < p := by have := hp.1; omega
  have hg_le : Nat.gcd p d ≤ p := Nat.le_of_dvd hp_pos hg_dvd_p
  by_cases hg0 : Nat.gcd p d = 0
  · rw [hg0] at hg_dvd_p; rcases hg_dvd_p with ⟨k, hk⟩; simp only [Nat.zero_mul] at hk; omega
  · by_cases hg1 : Nat.gcd p d = 1
    · exact hg1
    · by_cases hlt : Nat.gcd p d < p
      · exact absurd hg_dvd_p (hp.2 (Nat.gcd p d) (by omega) hlt)
      · have hpe : Nat.gcd p d = p := by omega
        rw [hpe] at hg_dvd_d
        exact absurd hg_dvd_d hnd

private theorem coprime_dvd_mul_left {d a b : Nat} (hcop : Nat.gcd d a = 1) (hdvd : d ∣ a * b) :
    d ∣ b := by
  have hbez := extGcd_spec d a
  let res := extGcd d a
  let s : Int := res.fst
  let t : Int := res.snd.fst
  let g : Nat := res.snd.snd
  have hg1 : g = 1 := by
    have h1 := Nat.dvd_gcd hbez.2.1 hbez.2.2
    rw [hcop] at h1
    exact Nat.dvd_one.mp h1
  have hbez_eq : (d : Int) * s + (a : Int) * t = 1 := by
    have := hbez.1
    dsimp only [res, s, t, g] at *
    rw [hg1, Int.mul_comm s (d : Int), Int.mul_comm t (a : Int)] at this
    exact this
  rcases hdvd with ⟨k, hk⟩
  have h1 : (b : Int) = (d : Int) * ((b : Int) * s + (k : Int) * t) := by
    have hhk : (a : Int) * (b : Int) = (d : Int) * (k : Int) := by
      have : ((a * b : Nat) : Int) = ((d * k : Nat) : Int) := congrArg Nat.cast hk
      simpa [Int.natCast_mul] using this
    calc (b : Int)
        = (b : Int) * ((d : Int) * s + (a : Int) * t) := by rw [hbez_eq, Int.mul_one]
      _ = (d : Int) * ((b : Int) * s) + ((a : Int) * (b : Int)) * t := by
          rw [Int.mul_add, Int.mul_left_comm (b : Int) (d : Int) s,
              Int.mul_left_comm (b : Int) (a : Int) t, ← Int.mul_assoc (a : Int) (b : Int) t]
      _ = (d : Int) * ((b : Int) * s) + (d : Int) * ((k : Int) * t) := by
          rw [hhk, Int.mul_assoc]
      _ = (d : Int) * ((b : Int) * s + (k : Int) * t) := by rw [← Int.mul_add]
  have hd_int : (d : Int) ∣ (b : Int) := ⟨(b : Int) * s + (k : Int) * t, h1⟩
  exact Int.ofNat_dvd.mp hd_int

private theorem coprime_mul_dvd_of_dvd {a b n : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n := by
  rcases ha with ⟨k, rfl⟩
  have hb' : b ∣ k := coprime_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) hb
  rcases hb' with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

private theorem coprime_mul_right {d a b : Nat} (ha : Nat.gcd d a = 1) (hb : Nat.gcd d b = 1) :
    Nat.gcd d (a * b) = 1 := by
  apply Nat.dvd_one.mp
  let g := Nat.gcd d (a * b)
  have hgd : g ∣ d := Nat.gcd_dvd_left d (a * b)
  have hgab : g ∣ a * b := Nat.gcd_dvd_right d (a * b)
  have hga : Nat.gcd g a = 1 := by
    apply Nat.dvd_one.mp
    rw [← ha]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g a) hgd) (Nat.gcd_dvd_right g a)
  have hgb : g ∣ b := coprime_dvd_mul_left hga hgab
  rw [← hb]
  exact Nat.dvd_gcd hgd hgb

private theorem coprime_pow_left {a b k : Nat} (hcop : Nat.gcd a b = 1) :
    Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.gcd_comm]
    exact coprime_mul_right (by rw [Nat.gcd_comm]; exact ih) (by rw [Nat.gcd_comm]; exact hcop)

private theorem coprime_pow_both {a b i j : Nat} (hcop : Nat.gcd a b = 1) :
    Nat.gcd (a ^ i) (b ^ j) = 1 := by
  have h1 : Nat.gcd (a ^ i) b = 1 := coprime_pow_left hcop
  rw [Nat.gcd_comm]
  exact coprime_pow_left (by rw [Nat.gcd_comm]; exact h1)

/-! ## Part 1: Multiplicative Theory of `σ(n)` & Euclid's Theorem -/

private theorem mem_divisors_iff {n d : Nat} (hn : 0 < n) :
    d ∈ divisors n ↔ 0 < d ∧ d ∣ n := by
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hpos, hdvd⟩; exact ⟨hpos, hdvd⟩
  · rintro ⟨hpos, hdvd⟩
    refine ⟨?_, hpos, hdvd⟩
    have hle : d ≤ n := Nat.le_of_dvd hn hdvd
    omega

private theorem nodup_filter_aux {α : Type} (p : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hpa : p a
    · exact ih hpt.2
    · refine List.nodup_cons.mpr ⟨?_, ih hpt.2⟩
      intro hm
      exact hpt.1 (List.mem_filter.mp hm).1

private theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  nodup_filter_aux _ List.nodup_range

private theorem dvd_prime_pow_iff {p k d : Nat} (hp : IsPrime p) (hd : 0 < d) :
    d ∣ p ^ k ↔ ∃ i, i ≤ k ∧ d = p ^ i := by
  constructor
  · intro hdvd
    induction k generalizing d with
    | zero =>
      simp only [Nat.pow_zero, Nat.dvd_one] at hdvd
      exact ⟨0, Nat.le_refl 0, hdvd⟩
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm] at hdvd
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        have hd'_pos : 0 < d' := by
          by_cases h0 : d' = 0
          · subst h0; simp at hd
          · exact Nat.pos_of_ne_zero h0
        have hd'_dvd : d' ∣ p ^ k := by
          have hp_pos : 0 < p := by have := hp.1; omega
          exact Nat.dvd_of_mul_dvd_mul_left hp_pos hdvd
        rcases ih hd'_pos hd'_dvd with ⟨i, hi, rfl⟩
        exact ⟨i + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · have hcop : Nat.gcd d p = 1 := by
          rw [Nat.gcd_comm]
          exact coprime_of_prime_not_dvd hp hpd
        have hdvd' : d ∣ p ^ k := coprime_dvd_mul_left hcop hdvd
        rcases ih hd hdvd' with ⟨i, hi, rfl⟩
        exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hsub : k = i + (k - i) := by omega
    rw [hsub, Nat.pow_add]
    exact ⟨p ^ (k - i), rfl⟩

private theorem pow_list_sum_mul {p k : Nat} (hp : 1 ≤ p) :
    ((List.range (k + 1)).map (fun i => p ^ i)).sum * (p - 1) + 1 = p ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.pow_zero, Nat.add_zero, Nat.one_mul, Nat.pow_one]
    omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil]
    simp only [Nat.add_zero, Nat.add_mul]
    have hpow : p ^ (k + 1) + p ^ (k + 1) * (p - 1) = p ^ (k + 1 + 1) := by
      have h1 : 1 + (p - 1) = p := by omega
      have hps : p ^ (k + 1) * p = p ^ (k + 1 + 1) := (Nat.pow_succ p (k + 1)).symm
      calc p ^ (k + 1) + p ^ (k + 1) * (p - 1)
          = p ^ (k + 1) * 1 + p ^ (k + 1) * (p - 1) := by rw [Nat.mul_one]
        _ = p ^ (k + 1) * (1 + (p - 1)) := by rw [← Nat.mul_add]
        _ = p ^ (k + 1) * p := by rw [h1]
        _ = p ^ (k + 1 + 1) := hps
    omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hpt.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    have : x = a := hinj x a hfx
    subst this
    exact hpt.1 hx

theorem sigma_prime_pow_sum {p k : Nat} (hp : IsPrime p) :
    sigma (p ^ k) = ((List.range (k + 1)).map (fun i => p ^ i)).sum := by
  let L1 := divisors (p ^ k)
  let L2 := (List.range (k + 1)).map (fun i => p ^ i)
  have hnd1 : L1.Nodup := divisors_nodup (p ^ k)
  have hnd2 : L2.Nodup := by
    apply nodup_map_of_inj _ List.nodup_range
    intro i j hij
    have hp2 : 2 ≤ p := hp.1
    by_cases heq : i = j
    · exact heq
    · exfalso
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hpow_lt : p ^ i < p ^ j := Nat.pow_lt_pow_right (by omega) hlt
        omega
      · have hpow_lt : p ^ j < p ^ i := Nat.pow_lt_pow_right (by omega) hgt
        omega
  have heqv : ∀ x, x ∈ L1 ↔ x ∈ L2 := by
    intro x
    have hpk_pos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
    simp only [L1, L2, mem_divisors_iff hpk_pos, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hx_pos, hx_dvd⟩
      rcases (dvd_prime_pow_iff hp hx_pos).mp hx_dvd with ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hp_pos : 0 < p := by have := hp.1; omega
      refine ⟨Nat.pow_pos hp_pos, (dvd_prime_pow_iff hp (Nat.pow_pos hp_pos)).mpr ⟨i, by omega, rfl⟩⟩
  exact sum_eq_of_nodup_equiv hnd1 hnd2 heqv

/-- **Theorem 1 (`sigma_prime_pow`)**: For any prime `p` and `k : Nat`,
    `(p - 1) * σ(p^k) = p^(k+1) - 1`. -/
theorem sigma_prime_pow {p k : Nat} (hp : IsPrime p) :
    (p - 1) * sigma (p ^ k) = p ^ (k + 1) - 1 := by
  rw [sigma_prime_pow_sum hp, Nat.mul_comm]
  have h := pow_list_sum_mul (p := p) (k := k) (by have := hp.1; omega)
  omega

theorem sigma_prime_pow_lt {p k : Nat} (hp : IsPrime p) :
    (p - 1) * sigma (p ^ k) < p * p ^ k := by
  have h := sigma_prime_pow hp (k := k)
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpow_pos : 0 < p ^ (k + 1) := Nat.pow_pos hp_pos
  have hpow : p ^ (k + 1) = p * p ^ k := by
    calc p ^ (k + 1) = p ^ k * p := Nat.pow_succ p k
      _ = p * p ^ k := Nat.mul_comm _ _
  rw [hpow] at h hpow_pos
  rw [h]
  exact Nat.sub_lt hpow_pos (by omega)

private theorem sub_one_dvd_pow_sub_one (x m : Nat) (hx : 1 ≤ x) :
    (x - 1) ∣ (x ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * x + 1, ?_⟩
    have hx_pos : 0 < x := by omega
    have hxm_pos : 1 ≤ x ^ m := Nat.pow_pos hx_pos
    have h1 : x ^ (m + 1) - 1 = (x ^ m - 1) * x + (x - 1) := by
      rw [Nat.pow_succ]
      have hxm1 : (x ^ m - 1) + 1 = x ^ m := by omega
      have hmul : (x ^ m - 1) * x + x = x ^ m * x := by
        calc (x ^ m - 1) * x + x
            = (x ^ m - 1) * x + 1 * x := by rw [Nat.one_mul]
          _ = ((x ^ m - 1) + 1) * x := by rw [← Nat.add_mul]
          _ = x ^ m * x := by rw [hxm1]
      omega
    rw [h1, hq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

theorem sigma_prime_pow_dvd_of_dvd {p d k : Nat} (hp : IsPrime p) (hdvd : (d + 1) ∣ (k + 1)) :
    sigma (p ^ d) ∣ sigma (p ^ k) := by
  rcases hdvd with ⟨m, hm⟩
  have h1 : (p ^ (d + 1) - 1) ∣ ((p ^ (d + 1)) ^ m - 1) :=
    sub_one_dvd_pow_sub_one (p ^ (d + 1)) m (Nat.pow_pos (by have := hp.1; omega))
  rw [← Nat.pow_mul, ← hm] at h1
  rw [← sigma_prime_pow hp (k := d), ← sigma_prime_pow hp (k := k)] at h1
  have hpm1 : 0 < p - 1 := by have := hp.1; omega
  exact (Nat.mul_dvd_mul_iff_left hpm1).mp h1

private theorem sum_flatMap_mul (L1 L2 : List Nat) :
    (L1.flatMap (fun d1 => L2.map (fun d2 => d1 * d2))).sum = L1.sum * L2.sum := by
  induction L1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, Nat.add_mul]
    congr 1
    clear ih t
    induction L2 with
    | nil => simp
    | cons b t2 ih2 =>
      simp only [List.map_cons, List.sum_cons, ih2, Nat.mul_add]

private theorem gcd_dvd_mul_self_of_coprime {d a b : Nat} (hcop : Nat.gcd a b = 1)
    (hdvd : d ∣ a * b) : d = Nat.gcd d a * Nat.gcd d b := by
  have hd_a : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have hd_b : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hg_cop : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) = 1 := by
    apply Nat.dvd_one.mp
    rw [← hcop]
    exact Nat.dvd_gcd
      (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d a))
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d b))
  have hmul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d :=
    coprime_mul_dvd_of_dvd hg_cop hd_a hd_b
  have hd_dvd_mul : d ∣ Nat.gcd d a * Nat.gcd d b := by
    have ha_spec := extGcd_spec a d
    let ra := extGcd a d
    have hb_spec := extGcd_spec b d
    let rb := extGcd b d
    let ga := ra.snd.snd
    let gb := rb.snd.snd
    have hga_eq : ga = Nat.gcd d a := by
      have h1 : ga ∣ Nat.gcd d a := Nat.dvd_gcd ha_spec.2.2 ha_spec.2.1
      have h2 : Nat.gcd d a ∣ ga := by
        have := ha_spec.1
        have hda : (Nat.gcd d a : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d a)
        have hdd : (Nat.gcd d a : Int) ∣ (d : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d a)
        rcases hda with ⟨q1, hq1⟩
        rcases hdd with ⟨q2, hq2⟩
        have hga_int : (Nat.gcd d a : Int) ∣ (ga : Int) := by
          refine ⟨ra.fst * q1 + ra.snd.fst * q2, ?_⟩
          dsimp only [ra, ga] at *
          rw [← this, hq1, hq2]
          simp only [Int.mul_add, Int.mul_left_comm]
        exact Int.ofNat_dvd.mp hga_int
      exact Nat.dvd_antisymm h1 h2
    have hgb_eq : gb = Nat.gcd d b := by
      have h1 : gb ∣ Nat.gcd d b := Nat.dvd_gcd hb_spec.2.2 hb_spec.2.1
      have h2 : Nat.gcd d b ∣ gb := by
        have := hb_spec.1
        have hdb : (Nat.gcd d b : Int) ∣ (b : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d b)
        have hdd : (Nat.gcd d b : Int) ∣ (d : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d b)
        rcases hdb with ⟨q1, hq1⟩
        rcases hdd with ⟨q2, hq2⟩
        have hgb_int : (Nat.gcd d b : Int) ∣ (gb : Int) := by
          refine ⟨rb.fst * q1 + rb.snd.fst * q2, ?_⟩
          dsimp only [rb, gb] at *
          rw [← this, hq1, hq2]
          simp only [Int.mul_add, Int.mul_left_comm]
        exact Int.ofNat_dvd.mp hgb_int
      exact Nat.dvd_antisymm h1 h2
    rw [← hga_eq, ← hgb_eq]
    rcases hdvd with ⟨k, hk⟩
    have hhk : (a : Int) * (b : Int) = (d : Int) * (k : Int) := by
      have : ((a * b : Nat) : Int) = ((d * k : Nat) : Int) := congrArg Nat.cast hk
      simpa [Int.natCast_mul] using this
    have hprod : ((ga * gb : Nat) : Int) =
        (d : Int) * (ra.fst * rb.fst * (k : Int) + ra.fst * (a : Int) * rb.snd.fst +
          ra.snd.fst * (rb.fst * (b : Int) + rb.snd.fst * (d : Int))) := by
      have ha_eq : (ga : Int) = ra.fst * (a : Int) + ra.snd.fst * (d : Int) := ha_spec.1.symm
      have hb_eq : (gb : Int) = rb.fst * (b : Int) + rb.snd.fst * (d : Int) := hb_spec.1.symm
      rw [Int.natCast_mul, ha_eq, hb_eq]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hterm1 : ra.fst * (a : Int) * (rb.fst * (b : Int)) = (d : Int) * (ra.fst * rb.fst * (k : Int)) := by
        calc ra.fst * (a : Int) * (rb.fst * (b : Int))
            = (ra.fst * rb.fst) * ((a : Int) * (b : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
          _ = (ra.fst * rb.fst) * ((d : Int) * (k : Int)) := by rw [hhk]
          _ = (d : Int) * (ra.fst * rb.fst * (k : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [hterm1]
      simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.add_assoc]
    have hd_int : (d : Int) ∣ ((ga * gb : Nat) : Int) := ⟨_, hprod⟩
    exact Int.ofNat_dvd.mp hd_int
  exact Nat.dvd_antisymm hd_dvd_mul hmul_dvd

/-- **Theorem 2 (`sigma_mul_coprime`)**: `σ` is multiplicative on coprime positive integers. -/
theorem sigma_mul_coprime {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    sigma (a * b) = sigma a * sigma b := by
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hab_pos : 0 < a * b := Nat.mul_pos ha_pos hb_pos
  let La := divisors a
  let Lb := divisors b
  let Lprod := La.flatMap (fun d1 => Lb.map (fun d2 => d1 * d2))
  have hnd_a : La.Nodup := divisors_nodup a
  have hnd_b : Lb.Nodup := divisors_nodup b
  have hinj : ∀ d1 d1' d2 d2', d1 ∈ La → d1' ∈ La → d2 ∈ Lb → d2' ∈ Lb →
      d1 * d2 = d1' * d2' → d1 = d1' ∧ d2 = d2' := by
    intro d1 d1' d2 d2' h1 h1' h2 h2' heq
    rw [mem_divisors_iff ha_pos] at h1 h1'
    rw [mem_divisors_iff hb_pos] at h2 h2'
    have hcop12' : Nat.gcd d1 d2' = 1 := by
      apply Nat.dvd_one.mp; rw [← hcop]
      exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d1 d2') h1.2)
        (Nat.dvd_trans (Nat.gcd_dvd_right d1 d2') h2'.2)
    have hcop1'2 : Nat.gcd d1' d2 = 1 := by
      apply Nat.dvd_one.mp; rw [← hcop]
      exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d1' d2) h1'.2)
        (Nat.dvd_trans (Nat.gcd_dvd_right d1' d2) h2.2)
    have hd1_dvd : d1 ∣ d1' := coprime_dvd_mul_left hcop12' ⟨d2, by rw [Nat.mul_comm, ← heq]⟩
    have hd1'_dvd : d1' ∣ d1 := coprime_dvd_mul_left hcop1'2 ⟨d2', by rw [Nat.mul_comm, heq]⟩
    have hd1_eq : d1 = d1' := Nat.dvd_antisymm hd1_dvd hd1'_dvd
    subst hd1_eq
    have hd2_eq : d2 = d2' := Nat.eq_of_mul_eq_mul_left h1.1 heq
    exact ⟨rfl, hd2_eq⟩
  have hnd_prod : Lprod.Nodup := by
    have aux : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ La) →
        (L.flatMap (fun d1 => Lb.map (fun d2 => d1 * d2))).Nodup := by
      intro L hndL hsub
      induction L with
      | nil => simp
      | cons d1 t1 ih =>
        have hpt := List.nodup_cons.mp hndL
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨?_, ih hpt.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)), ?_⟩
        · apply nodup_map_of_inj _ hnd_b
          intro x y hxy
          have hd1_pos : 0 < d1 := ((mem_divisors_iff ha_pos).mp (hsub d1 List.mem_cons_self)).1
          exact Nat.eq_of_mul_eq_mul_left hd1_pos hxy
        · intro z hz1 w hz2 hzw
          subst hzw
          rw [List.mem_map] at hz1
          rw [List.mem_flatMap] at hz2
          rcases hz1 with ⟨d2, hd2, rfl⟩
          rcases hz2 with ⟨d1', hd1', hz2'⟩
          rw [List.mem_map] at hz2'
          rcases hz2' with ⟨d2', hd2', hdz⟩
          have heq := hinj d1 d1' d2 d2' (hsub d1 List.mem_cons_self)
            (hsub d1' (List.mem_cons_of_mem _ hd1')) hd2 hd2' hdz.symm
          rw [heq.1] at hpt
          exact hpt.1 hd1'
    exact aux La hnd_a (fun _ hx => hx)
  have heqv : ∀ d, d ∈ divisors (a * b) ↔ d ∈ Lprod := by
    intro d
    simp only [mem_divisors_iff hab_pos, Lprod, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨hd_pos, hd_dvd⟩
      refine ⟨Nat.gcd d a, (mem_divisors_iff ha_pos).mpr ⟨?_, Nat.gcd_dvd_right d a⟩,
        Nat.gcd d b, (mem_divisors_iff hb_pos).mpr ⟨?_, Nat.gcd_dvd_right d b⟩, ?_⟩
      · exact Nat.gcd_pos_of_pos_left a hd_pos
      · exact Nat.gcd_pos_of_pos_left b hd_pos
      · exact (gcd_dvd_mul_self_of_coprime hcop hd_dvd).symm
    · rintro ⟨d1, hd1, d2, hd2, rfl⟩
      rw [mem_divisors_iff ha_pos] at hd1
      rw [mem_divisors_iff hb_pos] at hd2
      exact ⟨Nat.mul_pos hd1.1 hd2.1, Nat.mul_dvd_mul hd1.2 hd2.2⟩
  have hsum_eq := sum_eq_of_nodup_equiv (divisors_nodup (a * b)) hnd_prod heqv
  rw [sigma, hsum_eq, sum_flatMap_mul]
  rfl

private theorem isPrime_two : IsPrime 2 :=
  ⟨by omega, fun _ hd2 hdlt => by omega⟩

/-- **Theorem 3 (`euclid_even_perfect`)**: Euclid's theorem — if `2^p - 1` is prime (`p ≥ 2`),
    then `2^(p - 1) * (2^p - 1)` is a perfect number. -/
theorem euclid_even_perfect {p : Nat} (hp : 2 ≤ p) (hmp : IsPrime (2 ^ p - 1)) :
    IsPerfect (2 ^ (p - 1) * (2 ^ p - 1)) := by
  have ha : 1 ≤ 2 ^ (p - 1) := Nat.pow_pos (by omega)
  have hb : 1 ≤ 2 ^ p - 1 := by have := hmp.1; omega
  have h2p_ge4 : 4 ≤ 2 ^ p := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  have hodd : (2 ^ p - 1) % 2 = 1 := by
    have h1 : (p - 1) + 1 = p := by omega
    have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
      calc 2 ^ p = 2 ^ ((p - 1) + 1) := by rw [h1]
        _ = 2 ^ (p - 1) * 2 := Nat.pow_succ 2 (p - 1)
        _ = 2 * 2 ^ (p - 1) := Nat.mul_comm _ _
    omega
  have hcop : Nat.gcd (2 ^ (p - 1)) (2 ^ p - 1) = 1 := by
    apply coprime_pow_left
    apply coprime_of_prime_not_dvd isPrime_two
    intro h2dvd
    rcases h2dvd with ⟨k, hk⟩
    omega
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  rw [sigma_mul_coprime ha hb hcop]
  have hs1 : sigma (2 ^ (p - 1)) = 2 ^ p - 1 := by
    have h := sigma_prime_pow isPrime_two (k := p - 1)
    have hp1 : (p - 1) + 1 = p := by omega
    rw [hp1] at h
    omega
  have hs2 : sigma (2 ^ p - 1) = 2 ^ p := by
    have h := sigma_prime_pow hmp (k := 1)
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at h
    have hsq : ((2 ^ p - 1) - 1) * sigma (2 ^ p - 1) = (2 ^ p - 1) * (2 ^ p - 1) - 1 := h
    have hmul : (2 ^ p - 1) * (2 ^ p - 1) - 1 = ((2 ^ p - 1) - 1) * (2 ^ p) := by
      have hm1 : (2 ^ p - 1) - 1 + 2 = 2 ^ p := by omega
      have hprod : (2 ^ p - 1) * (2 ^ p - 1) = ((2 ^ p - 1) - 1) * (2 ^ p) + 1 := by
        calc (2 ^ p - 1) * (2 ^ p - 1)
            = ((2 ^ p - 1 - 1) + 1) * (2 ^ p - 1) := by congr 1; omega
          _ = (2 ^ p - 1 - 1) * (2 ^ p - 1) + (2 ^ p - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (2 ^ p - 1 - 1) * (2 ^ p - 1) + ((2 ^ p - 1 - 1) + 1) := by congr 1; omega
          _ = (2 ^ p - 1 - 1) * (2 ^ p - 1 + 1) + 1 := by
              rw [Nat.mul_add, Nat.mul_one]; omega
          _ = (2 ^ p - 1 - 1) * (2 ^ p) + 1 := by congr 2; omega
      omega
    rw [hmul] at hsq
    have hpos : 0 < (2 ^ p - 1) - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hsq
  rw [hs1, hs2, Nat.mul_comm (2 ^ p - 1) (2 ^ p)]
  have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by
    have h1 : (p - 1) + 1 = p := by omega
    calc 2 * 2 ^ (p - 1) = 2 ^ (p - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((p - 1) + 1) := (Nat.pow_succ 2 (p - 1)).symm
      _ = 2 ^ p := by rw [h1]
  rw [← Nat.mul_assoc, hpow]

/-! ## Part 2: Prime-Power Factorization, Euler's Form & Mod-4 Congruence -/

private def factorOutAux : Nat → Nat → Nat → Nat × Nat
  | 0, _, m => (0, m)
  | fuel + 1, p, m =>
    if 2 ≤ p ∧ 0 < m ∧ p ∣ m then
      let r := factorOutAux fuel p (m / p)
      (r.1 + 1, r.2)
    else (0, m)

private theorem factorOutAux_spec (fuel p m : Nat) (hp : 2 ≤ p) (hm : 0 < m) (hle : m ≤ fuel) :
    let r := factorOutAux fuel p m
    0 < r.2 ∧ ¬ (p ∣ r.2) ∧ m = p ^ r.1 * r.2 ∧ r.2 ≤ m := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    simp only [factorOutAux]
    by_cases hcond : 2 ≤ p ∧ 0 < m ∧ p ∣ m
    · split
      next hcond =>
        have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hcond.2.2) (by omega)
        have hdiv_lt : m / p < m := Nat.div_lt_self hm hp
        have ih' := ih (m / p) hdiv_pos (by omega)
        refine ⟨ih'.1, ih'.2.1, ?_, by omega⟩
        have hmul : m = p * (m / p) := (Nat.mul_div_cancel' hcond.2.2).symm
        calc m = p * (m / p) := hmul
          _ = p * (p ^ (factorOutAux fuel p (m / p)).1 * (factorOutAux fuel p (m / p)).2) := by
              rw [← ih'.2.2.1]
          _ = (p ^ (factorOutAux fuel p (m / p)).1 * p) * (factorOutAux fuel p (m / p)).2 := by
              rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ _)]
          _ = p ^ ((factorOutAux fuel p (m / p)).1 + 1) * (factorOutAux fuel p (m / p)).2 := by
              rw [← Nat.pow_succ]
      next hnot => exact absurd hcond hnot
    · split
      next hcond' => exact absurd hcond' hcond
      next _ =>
        refine ⟨hm, ?_, by simp, Nat.le_refl m⟩
        intro hpd
        exact hcond ⟨hp, hm, hpd⟩

private theorem factorOutAux_pos_of_dvd (fuel p m : Nat) (hp : 2 ≤ p) (hm : 0 < m)
    (hle : m ≤ fuel) (hdvd : p ∣ m) : 1 ≤ (factorOutAux fuel p m).1 := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [factorOutAux]
    split
    next _ => omega
    next hnot => exact absurd ⟨hp, hm, hdvd⟩ hnot

private theorem factorOut_exists (p m : Nat) (hp : 2 ≤ p) (hm : 0 < m) :
    ∃ e rem : Nat, 0 < rem ∧ ¬ (p ∣ rem) ∧ m = p ^ e * rem ∧ (p ∣ m → 1 ≤ e) := by
  have hs := factorOutAux_spec m p m hp hm (Nat.le_refl m)
  refine ⟨(factorOutAux m p m).1, (factorOutAux m p m).2, hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro hpd
  exact factorOutAux_pos_of_dvd m p m hp hm (Nat.le_refl m) hpd

private theorem exists_prime_dvd_aux : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hnot : ¬ (∀ d, 2 ≤ d → d < n → ¬ (d ∣ n)) := by
        intro h; exact hp ⟨hn, h⟩
      have hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd2 hdlt hdvd
        exact hno ⟨d, hd2, hdlt, hdvd⟩
      rcases hex with ⟨d, hd2, hdlt, hdvd⟩
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

private def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: t => p ^ e * prodPow t

private def prodSigma : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: t => sigma (p ^ e) * prodSigma t

private theorem prodPow_pos {F : List (Nat × Nat)} (h : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) :
    0 < prodPow F := by
  induction F with
  | nil => simp [prodPow]
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    simp only [prodPow]
    have hpe := h (p, e) List.mem_cons_self
    have hp_pos : 0 < p := by have := hpe.1.1; omega
    exact Nat.mul_pos (Nat.pow_pos hp_pos) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem mem_prodPow_dvd {p e : Nat} {F : List (Nat × Nat)} (hmem : (p, e) ∈ F) :
    p ^ e ∣ prodPow F := by
  induction F with
  | nil => simp at hmem
  | cons pe t ih =>
    rcases pe with ⟨q, f⟩
    rcases List.mem_cons.mp hmem with heq | ht
    · injection heq with h1 h2; subst h1; subst h2
      exact ⟨prodPow t, rfl⟩
    · exact Nat.dvd_trans (ih ht) ⟨q ^ f, Nat.mul_comm _ _⟩

private theorem prime_dvd_prodPow_mem {q : Nat} {F : List (Nat × Nat)}
    (hq : IsPrime q) (hF : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) (hdvd : q ∣ prodPow F) :
    ∃ e, (q, e) ∈ F := by
  induction F with
  | nil =>
    simp only [prodPow, Nat.dvd_one] at hdvd
    have := hq.1; omega
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hF (p, e) List.mem_cons_self
    simp only [prodPow] at hdvd
    by_cases hqp : q = p
    · subst hqp; exact ⟨e, List.mem_cons_self⟩
    · have hcop1 : Nat.gcd q p = 1 := by
        apply coprime_of_prime_not_dvd hq
        intro hqp_dvd
        have hle := Nat.le_of_dvd (by have := hpe.1.1; omega) hqp_dvd
        by_cases hlt : q < p
        · exact hpe.1.2 q hq.1 hlt hqp_dvd
        · exact hqp (by omega)
      have hcop_pow : Nat.gcd q (p ^ e) = 1 := by
        rw [Nat.gcd_comm]
        exact coprime_pow_left (by rw [Nat.gcd_comm]; exact hcop1)
      have hdvd_t : q ∣ prodPow t := coprime_dvd_mul_left hcop_pow hdvd
      rcases ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) hdvd_t with ⟨f, hf⟩
      exact ⟨f, List.mem_cons_of_mem _ hf⟩

private theorem exists_prime_power_factorization :
    ∀ n : Nat, 1 ≤ n →
      ∃ F : List (Nat × Nat), (∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) ∧
        (F.map Prod.fst).Nodup ∧ n = prodPow F := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨[], by simp, by simp, rfl⟩
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd_aux n hn2 with ⟨p, hpp, hpd⟩
      have hspec := factorOutAux_spec n p n hpp.1 (by omega) (Nat.le_refl n)
      have he_pos := factorOutAux_pos_of_dvd n p n hpp.1 (by omega) (Nat.le_refl n) hpd
      let r := factorOutAux n p n
      have hm_lt : r.2 < n := by
        have hp2 : 2 ≤ p := hpp.1
        have hpe_ge2 : 2 ≤ p ^ r.1 := by
          have : p ^ 1 ≤ p ^ r.1 := Nat.pow_le_pow_right (by omega) he_pos
          simp only [Nat.pow_one] at this; omega
        have hmul_eq : n = p ^ r.1 * r.2 := hspec.2.2.1
        have hm_pos : 0 < r.2 := hspec.1
        calc r.2 = 1 * r.2 := (Nat.one_mul _).symm
          _ < p ^ r.1 * r.2 := Nat.mul_lt_mul_of_pos_right hpe_ge2 hm_pos
          _ = n := hmul_eq.symm
      rcases ih r.2 hm_lt hspec.1 with ⟨F', hF'_p, hF'_nd, hF'_eq⟩
      refine ⟨(p, r.1) :: F', ?_, ?_, ?_⟩
      · intro pe hpe
        rcases List.mem_cons.mp hpe with rfl | hmem
        · exact ⟨hpp, he_pos⟩
        · exact hF'_p pe hmem
      · refine List.nodup_cons.mpr ⟨?_, hF'_nd⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨q, f⟩, hqf, hqp⟩
        dsimp only at hqp
        rw [hqp] at hqf
        have hpd_m : p ∣ r.2 := by
          rw [hF'_eq]
          have h1 : p ^ 1 ∣ p ^ f := by
            have hf1 : 1 ≤ f := (hF'_p (p, f) hqf).2
            have : f = 1 + (f - 1) := by omega
            rw [this, Nat.pow_add]; exact ⟨p ^ (f - 1), rfl⟩
          simp only [Nat.pow_one] at h1
          exact Nat.dvd_trans h1 (mem_prodPow_dvd hqf)
        exact hspec.2.1 hpd_m
      · simp only [prodPow, ← hF'_eq]
        exact hspec.2.2.1

private theorem coprime_prime_prodPow {p : Nat} {F : List (Nat × Nat)}
    (hp : IsPrime p) (hF : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2)
    (hnot : p ∉ F.map Prod.fst) : Nat.gcd p (prodPow F) = 1 := by
  induction F with
  | nil => simp [prodPow]
  | cons pe t ih =>
    rcases pe with ⟨q, f⟩
    have hq := (hF (q, f) List.mem_cons_self).1
    have hnot_q : p ≠ q := by
      intro heq; apply hnot; rw [List.map_cons, heq]; exact List.mem_cons_self
    have hnot_t : p ∉ t.map Prod.fst := by
      intro hm; apply hnot; exact List.mem_cons_of_mem _ hm
    have hcop_q : Nat.gcd p q = 1 := by
      apply coprime_of_prime_not_dvd hp
      intro hpq
      have hle := Nat.le_of_dvd (by have := hq.1; omega) hpq
      by_cases hlt : p < q
      · exact hq.2 p hp.1 hlt hpq
      · exact hnot_q (by omega)
    have hcop_qf : Nat.gcd p (q ^ f) = 1 := by
      rw [Nat.gcd_comm]; exact coprime_pow_left (by rw [Nat.gcd_comm]; exact hcop_q)
    have hcop_t := ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) hnot_t
    simp only [prodPow]
    exact coprime_mul_right hcop_qf hcop_t

private theorem sigma_prodPow {F : List (Nat × Nat)}
    (hF : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) (hnd : (F.map Prod.fst).Nodup) :
    sigma (prodPow F) = prodSigma F := by
  induction F with
  | nil => simp [prodPow, prodSigma, sigma, divisors]; rfl
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hF (p, e) List.mem_cons_self
    have hpt := List.nodup_cons.mp hnd
    have hcop1 : Nat.gcd p (prodPow t) = 1 :=
      coprime_prime_prodPow hpe.1 (fun x hx => hF x (List.mem_cons_of_mem _ hx)) hpt.1
    have hcop : Nat.gcd (p ^ e) (prodPow t) = 1 := coprime_pow_left hcop1
    have ha : 1 ≤ p ^ e := Nat.pow_pos (by have := hpe.1.1; omega)
    have hb : 1 ≤ prodPow t := prodPow_pos (fun x hx => hF x (List.mem_cons_of_mem _ hx))
    simp only [prodPow, prodSigma]
    rw [sigma_mul_coprime ha hb hcop, ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) hpt.2]

private theorem sigma_prime_pow_mod_two {p e : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    sigma (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_prime_pow_sum hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpow_odd : p ^ (e + 1) % 2 = 1 := by
      clear ih
      induction (e + 1) with
      | zero => simp
      | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hodd]
    simp only [Nat.add_zero]
    rw [Nat.add_mod, ih, hpow_odd]
    omega

private theorem four_dvd_sigma_of_mod4_eq3 {p e : Nat} (hp : IsPrime p)
    (hp3 : p % 4 = 3) (he_odd : e % 2 = 1) : 4 ∣ sigma (p ^ e) := by
  have h2dvd : (1 + 1) ∣ (e + 1) := ⟨(e + 1) / 2, by omega⟩
  have hdvd := sigma_prime_pow_dvd_of_dvd hp h2dvd
  have hs1 : sigma (p ^ 1) = p + 1 := by
    rw [sigma_prime_pow_sum hp]
    simp [List.range_succ, List.range_zero]
    omega
  rw [hs1] at hdvd
  have h4p1 : 4 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
  exact Nat.dvd_trans h4p1 hdvd

private theorem sigma_prime_pow_mod_four_of_mod4_eq1 {p e : Nat} (hp : IsPrime p)
    (hp1 : p % 4 = 1) : sigma (p ^ e) % 4 = (e + 1) % 4 := by
  rw [sigma_prime_pow_sum hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpow_mod4 : p ^ (e + 1) % 4 = 1 := by
      clear ih
      induction (e + 1) with
      | zero => simp
      | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hp1]
    simp only [Nat.add_zero]
    rw [Nat.add_mod, ih, hpow_mod4]
    omega

private theorem prodSigma_odd_of_all_odd {F : List (Nat × Nat)}
    (h : ∀ pe ∈ F, sigma (pe.1 ^ pe.2) % 2 = 1) : prodSigma F % 2 = 1 := by
  induction F with
  | nil => simp [prodSigma]
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    simp only [prodSigma]
    rw [Nat.mul_mod, h (p, e) List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem exists_even_sigma_in_factorization {F : List (Nat × Nat)}
    (h2 : 2 ∣ prodSigma F) : ∃ pe ∈ F, 2 ∣ sigma (pe.1 ^ pe.2) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ pe ∈ F, sigma (pe.1 ^ pe.2) % 2 = 1 := by
    intro pe hpe
    have hnd : ¬ (2 ∣ sigma (pe.1 ^ pe.2)) := fun hd => hno ⟨pe, hpe, hd⟩
    omega
  have hodd := prodSigma_odd_of_all_odd hall
  rcases h2 with ⟨k, hk⟩
  omega

private theorem split_mem_prodSigma {x : Nat × Nat} {F : List (Nat × Nat)} (hx : x ∈ F) :
    ∃ F1 F2 : List (Nat × Nat), F = F1 ++ x :: F2 := by
  induction F with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨[], t, rfl⟩
    · rcases ih ht with ⟨F1, F2, rfl⟩
      exact ⟨a :: F1, F2, rfl⟩

private theorem prodPow_append (F1 F2 : List (Nat × Nat)) :
    prodPow (F1 ++ F2) = prodPow F1 * prodPow F2 := by
  induction F1 with
  | nil => simp [prodPow]
  | cons a t ih =>
    rcases a with ⟨p, e⟩
    simp only [List.cons_append, prodPow, ih, Nat.mul_assoc]

private theorem prodSigma_append (F1 F2 : List (Nat × Nat)) :
    prodSigma (F1 ++ F2) = prodSigma F1 * prodSigma F2 := by
  induction F1 with
  | nil => simp [prodSigma]
  | cons a t ih =>
    rcases a with ⟨p, e⟩
    simp only [List.cons_append, prodSigma, ih, Nat.mul_assoc]

private def halfProdPow : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: t => p ^ (e / 2) * halfProdPow t

private theorem prodPow_eq_sq_of_even {F : List (Nat × Nat)}
    (heven : ∀ pe ∈ F, pe.2 % 2 = 0) : prodPow F = (halfProdPow F) ^ 2 := by
  induction F with
  | nil => simp [prodPow, halfProdPow]
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    have he2 : e % 2 = 0 := heven (p, e) List.mem_cons_self
    have iht := ih (fun x hx => heven x (List.mem_cons_of_mem _ hx))
    simp only [prodPow, halfProdPow, iht]
    have hpow : p ^ e = (p ^ (e / 2)) ^ 2 := by
      have heq : (e / 2) * 2 = e := by omega
      calc p ^ e = p ^ ((e / 2) * 2) := by rw [heq]
        _ = (p ^ (e / 2)) ^ 2 := Nat.pow_mul p (e / 2) 2
    rw [hpow, Nat.mul_pow]

/-- **Theorem 4 (`euler_odd_perfect_form`)**: Euler's Theorem — every odd perfect number
    has the form `n = p^α * m^2` with `p` prime, `p ≡ 1 (mod 4)`, `α ≡ 1 (mod 4)`, and `p ∤ m`. -/
theorem euler_odd_perfect_form {n : Nat} (hodd_perf : IsOddPerfect n) :
    ∃ p α m : Nat, IsPrime p ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ ¬ (p ∣ m) ∧ n = p ^ α * m ^ 2 := by
  rcases hodd_perf with ⟨⟨hn_pos, hsig⟩, hn_odd⟩
  rcases exists_prime_power_factorization n hn_pos with ⟨F, hF_p, hF_nd, hn_eq⟩
  have hsig_F : prodSigma F = 2 * n := by
    rw [← sigma_prodPow hF_p hF_nd, ← hn_eq, hsig]
  have h2_sig : 2 ∣ prodSigma F := ⟨n, hsig_F⟩
  have hn4_sig : ¬ (4 ∣ prodSigma F) := by
    rw [hsig_F]
    intro ⟨k, hk⟩
    omega
  rcases exists_even_sigma_in_factorization h2_sig with ⟨⟨p, α⟩, hpa_mem, h2_pa⟩
  dsimp only at h2_pa
  rcases split_mem_prodSigma hpa_mem with ⟨F1, F2, rfl⟩
  have hpa_spec := hF_p (p, α) (by simp)
  have hp_prime : IsPrime p := hpa_spec.1
  have hp_odd : p % 2 = 1 := by
    have hp_dvd_n : p ∣ n := by
      rw [hn_eq, prodPow_append]
      have h1 : p ^ 1 ∣ p ^ α := by
        have hα1 : 1 ≤ α := hpa_spec.2
        have : α = 1 + (α - 1) := by omega
        rw [this, Nat.pow_add]; exact ⟨p ^ (α - 1), rfl⟩
      simp only [Nat.pow_one] at h1
      have h2 : p ^ α ∣ prodPow ((p, α) :: F2) := ⟨prodPow F2, rfl⟩
      exact Nat.dvd_trans (Nat.dvd_trans h1 h2) ⟨prodPow F1, Nat.mul_comm _ _⟩
    by_cases hp2 : p % 2 = 0
    · exfalso
      have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
      have h2n : 2 ∣ n := Nat.dvd_trans h2p hp_dvd_n
      rcases h2n with ⟨k, hk⟩; omega
    · omega
  have hnot4_pa : ¬ (4 ∣ sigma (p ^ α)) := by
    intro h4
    apply hn4_sig
    rw [prodSigma_append]
    simp only [prodSigma]
    exact Nat.dvd_trans h4 ⟨prodSigma F1 * prodSigma F2, by
      simp only [Nat.mul_left_comm]⟩
  have hα_odd : α % 2 = 1 := by
    have hm2 := sigma_prime_pow_mod_two hp_prime hp_odd (e := α)
    rcases h2_pa with ⟨k, hk⟩
    omega
  have hp_mod4 : p % 4 = 1 := by
    by_cases hp3 : p % 4 = 3
    · exact absurd (four_dvd_sigma_of_mod4_eq3 hp_prime hp3 hα_odd) hnot4_pa
    · omega
  have hα_mod4 : α % 4 = 1 := by
    have hm4 := sigma_prime_pow_mod_four_of_mod4_eq1 hp_prime hp_mod4 (e := α)
    rcases h2_pa with ⟨k, hk⟩
    have h4nd : sigma (p ^ α) % 4 ≠ 0 := by
      intro h0; apply hnot4_pa; exact ⟨sigma (p ^ α) / 4, by omega⟩
    omega
  have hrest_odd : ∀ pe ∈ F1 ++ F2, sigma (pe.1 ^ pe.2) % 2 = 1 := by
    intro pe hpe
    by_cases hev : sigma (pe.1 ^ pe.2) % 2 = 0
    · exfalso; apply hn4_sig
      have h2_pe : 2 ∣ sigma (pe.1 ^ pe.2) := ⟨sigma (pe.1 ^ pe.2) / 2, by omega⟩
      have hdvd_prod : sigma (pe.1 ^ pe.2) ∣ prodSigma (F1 ++ F2) := by
        rcases split_mem_prodSigma hpe with ⟨G1, G2, hG⟩
        rw [hG, prodSigma_append]
        simp only [prodSigma]
        exact ⟨prodSigma G1 * prodSigma G2, by simp only [Nat.mul_left_comm]⟩
      have h4_prod : 4 ∣ sigma (p ^ α) * prodSigma (F1 ++ F2) :=
        Nat.mul_dvd_mul h2_pa (Nat.dvd_trans h2_pe hdvd_prod)
      rw [prodSigma_append]
      simp only [prodSigma]
      exact Nat.dvd_trans h4_prod ⟨1, by
        simp only [Nat.mul_one, prodSigma_append, Nat.mul_left_comm]⟩
    · omega
  have hrest_even_exp : ∀ pe ∈ F1 ++ F2, pe.2 % 2 = 0 := by
    intro pe hpe
    have hpe_mem : pe ∈ F1 ++ (p, α) :: F2 := by
      rcases List.mem_append.mp hpe with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
    have hpe_p := (hF_p pe hpe_mem).1
    have hpe_odd : pe.1 % 2 = 1 := by
      have hdvd : pe.1 ∣ n := by
        rw [hn_eq]
        have h1 : pe.1 ^ 1 ∣ pe.1 ^ pe.2 := by
          have h2 : 1 ≤ pe.2 := (hF_p pe hpe_mem).2
          have : pe.2 = 1 + (pe.2 - 1) := by omega
          rw [this, Nat.pow_add]; exact ⟨pe.1 ^ (pe.2 - 1), rfl⟩
        simp only [Nat.pow_one] at h1
        exact Nat.dvd_trans h1 (mem_prodPow_dvd hpe_mem)
      by_cases hpe2 : pe.1 % 2 = 0
      · exfalso
        have h2pe : 2 ∣ pe.1 := ⟨pe.1 / 2, by omega⟩
        have h2n : 2 ∣ n := Nat.dvd_trans h2pe hdvd
        rcases h2n with ⟨k, hk⟩; omega
      · omega
    have hm2 := sigma_prime_pow_mod_two hpe_p hpe_odd (e := pe.2)
    have hro := hrest_odd pe hpe
    omega
  let m := halfProdPow (F1 ++ F2)
  have hm_sq : prodPow (F1 ++ F2) = m ^ 2 := prodPow_eq_sq_of_even hrest_even_exp
  have hn_final : n = p ^ α * m ^ 2 := by
    rw [hn_eq, prodPow_append]
    simp only [prodPow]
    rw [← hm_sq, prodPow_append]
    simp only [Nat.mul_left_comm]
  have hnot_p_m : ¬ (p ∣ m) := by
    intro hpm
    have hpm2 : p ∣ m ^ 2 := Nat.dvd_trans hpm ⟨m, Nat.pow_two m⟩
    rw [← hm_sq] at hpm2
    have hF12_p : ∀ pe ∈ F1 ++ F2, IsPrime pe.1 ∧ 1 ≤ pe.2 := by
      intro pe hpe
      apply hF_p
      rcases List.mem_append.mp hpe with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
    have hnot_mem : p ∉ (F1 ++ F2).map Prod.fst := by
      rw [List.map_append, List.map_cons, List.nodup_append] at hF_nd
      rcases hF_nd with ⟨hnd1, hnd2, hdisj⟩
      have hp_not_2 : p ∉ F2.map Prod.fst := (List.nodup_cons.mp hnd2).1
      have hp_not_1 : p ∉ F1.map Prod.fst := by
        intro h1
        exact hdisj p h1 p List.mem_cons_self rfl
      intro hm
      rw [List.map_append, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact hp_not_1 h1
      · exact hp_not_2 h2
    have hcop := coprime_prime_prodPow hp_prime hF12_p hnot_mem
    have hg : p ∣ Nat.gcd p (prodPow (F1 ++ F2)) := Nat.dvd_gcd (Nat.dvd_refl p) hpm2
    rw [hcop] at hg
    have hp1_eq := Nat.dvd_one.mp hg
    have := hp_prime.1; omega
  exact ⟨p, α, m, hp_prime, hp_mod4, hα_mod4, hnot_p_m, hn_final⟩

/-- **Theorem 5 (`odd_perfect_mod_four`)**: Every odd perfect number satisfies `n ≡ 1 (mod 4)`. -/
theorem odd_perfect_mod_four {n : Nat} (hodd_perf : IsOddPerfect n) : n % 4 = 1 := by
  have hn_odd : n % 2 = 1 := hodd_perf.2
  rcases euler_odd_perfect_form hodd_perf with ⟨p, α, m, _, hp1, _, _, hn_eq⟩
  have hm_odd : m % 2 = 1 := by
    by_cases hm2 : m % 2 = 0
    · exfalso
      have h2m : 2 ∣ m := ⟨m / 2, by omega⟩
      have h2n : 2 ∣ n := by
        rw [hn_eq]; exact Nat.dvd_trans h2m ⟨p ^ α * m, by
          rw [Nat.pow_two]; simp only [Nat.mul_left_comm]⟩
      rcases h2n with ⟨k, hk⟩; omega
    · omega
  have hpa_mod4 : p ^ α % 4 = 1 := by
    generalize α = e
    induction e with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp1]
  have hm2_mod4 : m ^ 2 % 4 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod]
    have h1 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases h1 with h | h <;> simp [h]
  rw [hn_eq, Nat.mul_mod, hpa_mod4, hm2_mod4]

/-! ## Part 3: Abundance Obstructions & Sylvester's Prime-Factor Lower Bounds -/

private theorem mem_le_sum {a : Nat} {L : List Nat} (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := ih ht
      simp only [List.sum_cons]; omega

private theorem sigma_ge_self {n : Nat} (hn : 0 < n) : n ≤ sigma n :=
  mem_le_sum ((mem_divisors_iff hn).mpr ⟨hn, Nat.dvd_refl n⟩)

private theorem sigma_prime_pow_ge_two {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    (1 + p) * p ^ k ≤ p * sigma (p ^ k) := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
  have hkm1_pos : 0 < p ^ (k - 1) := Nat.pow_pos (by have := hp.1; omega)
  have hmem1 : p ^ k ∈ divisors (p ^ k) :=
    (mem_divisors_iff hpk_pos).mpr ⟨hpk_pos, Nat.dvd_refl _⟩
  have hmem2 : p ^ (k - 1) ∈ divisors (p ^ k) := by
    refine (mem_divisors_iff hpk_pos).mpr ⟨hkm1_pos, ?_⟩
    have h1 : (k - 1) + 1 = k := by omega
    rw [← h1, Nat.pow_succ]
    exact ⟨p, rfl⟩
  have hne : p ^ k ≠ p ^ (k - 1) := by
    have hp2 : 2 ≤ p := hp.1
    have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hsum_ge : p ^ k + p ^ (k - 1) ≤ sigma (p ^ k) := by
    have h1 := removeNat_sum hmem1
    have hmem2' : p ^ (k - 1) ∈ removeNat (p ^ k) (divisors (p ^ k)) :=
      (mem_removeNat_iff (divisors_nodup (p ^ k)) (p ^ (k - 1))).mpr ⟨hmem2, hne.symm⟩
    have h2 := mem_le_sum hmem2'
    rw [sigma, h1]
    omega
  have hmul_eq : p * p ^ (k - 1) = p ^ k := by
    have h1 : (k - 1) + 1 = k := by omega
    calc p * p ^ (k - 1) = p ^ (k - 1) * p := Nat.mul_comm _ _
      _ = p ^ ((k - 1) + 1) := (Nat.pow_succ p (k - 1)).symm
      _ = p ^ k := by rw [h1]
  calc (1 + p) * p ^ k = p ^ k + p * p ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p (p ^ k)]
    _ = p * p ^ (k - 1) + p * p ^ k := by rw [hmul_eq]
    _ = p * (p ^ (k - 1) + p ^ k) := (Nat.mul_add p _ _).symm
    _ ≤ p * sigma (p ^ k) := Nat.mul_le_mul_left p (by omega)

private theorem sigma_prime_pow_ge_three {p k : Nat} (hp : IsPrime p) (hk : 2 ≤ k) :
    (1 + p + p ^ 2) * p ^ k ≤ p ^ 2 * sigma (p ^ k) := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
  have hkm1_pos : 0 < p ^ (k - 1) := Nat.pow_pos (by have := hp.1; omega)
  have hkm2_pos : 0 < p ^ (k - 2) := Nat.pow_pos (by have := hp.1; omega)
  have hmem0 : p ^ k ∈ divisors (p ^ k) :=
    (mem_divisors_iff hpk_pos).mpr ⟨hpk_pos, Nat.dvd_refl _⟩
  have hmem1 : p ^ (k - 1) ∈ divisors (p ^ k) := by
    refine (mem_divisors_iff hpk_pos).mpr ⟨hkm1_pos, ?_⟩
    have h1 : (k - 1) + 1 = k := by omega
    rw [← h1, Nat.pow_succ]; exact ⟨p, rfl⟩
  have hmem2 : p ^ (k - 2) ∈ divisors (p ^ k) := by
    refine (mem_divisors_iff hpk_pos).mpr ⟨hkm2_pos, ?_⟩
    have h2 : (k - 2) + 2 = k := by omega
    rw [← h2, Nat.pow_add]; exact ⟨p ^ 2, rfl⟩
  have hp2 : 2 ≤ p := hp.1
  have hlt1 : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt2 : p ^ (k - 2) < p ^ (k - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hnd := divisors_nodup (p ^ k)
  have hs0 := removeNat_sum hmem0
  have hmem1' : p ^ (k - 1) ∈ removeNat (p ^ k) (divisors (p ^ k)) :=
    (mem_removeNat_iff hnd _).mpr ⟨hmem1, by omega⟩
  have hs1 := removeNat_sum hmem1'
  have hnd1 := removeNat_nodup (a := p ^ k) hnd
  have hmem2' : p ^ (k - 2) ∈ removeNat (p ^ (k - 1)) (removeNat (p ^ k) (divisors (p ^ k))) :=
    (mem_removeNat_iff hnd1 _).mpr ⟨(mem_removeNat_iff hnd _).mpr ⟨hmem2, by omega⟩, by omega⟩
  have h2 := mem_le_sum hmem2'
  have hsum_ge : p ^ k + p ^ (k - 1) + p ^ (k - 2) ≤ sigma (p ^ k) := by
    rw [sigma, hs0, hs1]; omega
  have hm1 : p ^ 2 * p ^ (k - 1) = p * p ^ k := by
    have h1 : 2 + (k - 1) = k + 1 := by omega
    calc p ^ 2 * p ^ (k - 1) = p ^ (2 + (k - 1)) := (Nat.pow_add p 2 (k - 1)).symm
      _ = p ^ (k + 1) := by rw [h1]
      _ = p ^ k * p := Nat.pow_succ p k
      _ = p * p ^ k := Nat.mul_comm _ _
  have hm2 : p ^ 2 * p ^ (k - 2) = p ^ k := by
    have h2' : 2 + (k - 2) = k := by omega
    calc p ^ 2 * p ^ (k - 2) = p ^ (2 + (k - 2)) := (Nat.pow_add p 2 (k - 2)).symm
      _ = p ^ k := by rw [h2']
  calc (1 + p + p ^ 2) * p ^ k
      = p ^ k + p * p ^ k + p ^ 2 * p ^ k := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm p (p ^ k), Nat.mul_comm (p ^ 2) (p ^ k)]
    _ = p ^ 2 * p ^ (k - 2) + p ^ 2 * p ^ (k - 1) + p ^ 2 * p ^ k := by rw [hm1, hm2]
    _ = p ^ 2 * (p ^ (k - 2) + p ^ (k - 1) + p ^ k) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ ≤ p ^ 2 * sigma (p ^ k) := Nat.mul_le_mul_left (p ^ 2) (by omega)

private theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d hd2 hdlt hd => by
  have : d = 2 := by omega
  subst this; rcases hd with ⟨k, hk⟩; omega⟩

private theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd2 hdlt hd => by
  rcases hd with ⟨k, hk⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl <;> omega⟩

private theorem isPrime_7 : IsPrime 7 := ⟨by omega, fun d hd2 hdlt hd => by
  rcases hd with ⟨k, hk⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d hd2 hdlt hd => by
  rcases hd with ⟨k, hk⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem isPrime_13 : IsPrime 13 := ⟨by omega, fun d hd2 hdlt hd => by
  rcases hd with ⟨k, hk⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem isPrime_61 : IsPrime 61 := ⟨by omega, fun d hd2 hdlt hd => by
  have hk := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hmul⟩
  have hle : d ≤ 7 ∨ k ≤ 7 := by
    by_cases hd8 : d ≤ 7
    · exact Or.inl hd8
    · right
      by_cases hk8 : k ≤ 7
      · exact hk8
      · exfalso
        have : 8 * 8 ≤ d * k := Nat.mul_le_mul (by omega) (by omega)
        omega
  rcases hle with hd7 | hk7
  · have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      have hk0 : 2 ≤ k := by
        have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
        rcases this with rfl | rfl | hk2
        · rw [Nat.mul_zero] at hmul; omega
        · rw [Nat.mul_one] at hmul; omega
        · exact hk2
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem prime_dvd_mul_or {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right; exact coprime_dvd_mul_left (coprime_of_prime_not_dvd hp hpa) hdvd

private theorem prime_dvd_sq {p m : Nat} (hp : IsPrime p) (hdvd : p ∣ m ^ 2) : p ∣ m := by
  rw [Nat.pow_two] at hdvd
  rcases prime_dvd_mul_or hp hdvd with h | h <;> exact h

/-- **Theorem 6 (`odd_perfect_not_div_105`)**: No odd perfect number is divisible by `105 = 3 * 5 * 7`. -/
theorem odd_perfect_not_div_105 {n : Nat} (hodd_perf : IsOddPerfect n) : ¬ (105 ∣ n) := by
  intro h105
  have hn_pos : 0 < n := hodd_perf.1.1
  have hsig : sigma n = 2 * n := hodd_perf.1.2
  have h3_dvd : 3 ∣ n := Nat.dvd_trans ⟨35, rfl⟩ h105
  have h5_dvd : 5 ∣ n := Nat.dvd_trans ⟨21, rfl⟩ h105
  have h7_dvd : 7 ∣ n := Nat.dvd_trans ⟨15, rfl⟩ h105
  rcases euler_odd_perfect_form hodd_perf with ⟨p, α, m, hp_p, hp1, _, _, hn_eq⟩
  have h3_not_p : 3 ≠ p := by omega
  have h7_not_p : 7 ≠ p := by omega
  have h3_sq : 9 ∣ n := by
    have hcop : Nat.gcd 3 (p ^ α) = 1 :=
      coprime_of_prime_not_dvd isPrime_3 (fun h => by
        have h3p : 3 ∣ p := by
          clear h3_dvd h105 hn_eq
          generalize α = e at h
          induction e with
          | zero => simp at h
          | succ k ih =>
            rw [Nat.pow_succ] at h
            rcases prime_dvd_mul_or isPrime_3 h with h1 | h2
            · exact ih h1
            · exact h2
        have hle := Nat.le_of_dvd (by have := hp_p.1; omega) h3p
        by_cases hlt : 3 < p
        · exact hp_p.2 3 isPrime_3.1 hlt h3p
        · exact h3_not_p (by omega))
    have h3m2 : 3 ∣ m ^ 2 := coprime_dvd_mul_left hcop (by rw [← hn_eq]; exact h3_dvd)
    have h3m : 3 ∣ m := prime_dvd_sq isPrime_3 h3m2
    have h9m2 : 9 ∣ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_dvd_mul h3m h3m
    rw [hn_eq]; exact Nat.dvd_trans h9m2 ⟨p ^ α, Nat.mul_comm _ _⟩
  have h7_sq : 49 ∣ n := by
    have hcop : Nat.gcd 7 (p ^ α) = 1 :=
      coprime_of_prime_not_dvd isPrime_7 (fun h => by
        have h7p : 7 ∣ p := by
          clear h7_dvd h105 hn_eq
          generalize α = e at h
          induction e with
          | zero => simp at h
          | succ k ih =>
            rw [Nat.pow_succ] at h
            rcases prime_dvd_mul_or isPrime_7 h with h1 | h2
            · exact ih h1
            · exact h2
        have hle := Nat.le_of_dvd (by have := hp_p.1; omega) h7p
        by_cases hlt : 7 < p
        · exact hp_p.2 7 isPrime_7.1 hlt h7p
        · exact h7_not_p (by omega))
    have h7m2 : 7 ∣ m ^ 2 := coprime_dvd_mul_left hcop (by rw [← hn_eq]; exact h7_dvd)
    have h7m : 7 ∣ m := prime_dvd_sq isPrime_7 h7m2
    have h49m2 : 49 ∣ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_dvd_mul h7m h7m
    rw [hn_eq]; exact Nat.dvd_trans h49m2 ⟨p ^ α, Nat.mul_comm _ _⟩
  -- Factor out 3, 5, 7 from n
  rcases factorOut_exists 3 n (by omega) hn_pos with ⟨a, m1, hs1_pos, hs1_not, hs1_eq, _⟩
  have ha_ge2 : 2 ≤ a := by
    by_cases ha0 : a = 0
    · exfalso
      have h1 : n = m1 := by rw [hs1_eq, ha0, Nat.pow_zero, Nat.one_mul]
      rw [← h1] at hs1_not; exact hs1_not h3_dvd
    · by_cases ha1 : a = 1
      · exfalso
        have h1 : n = 3 * m1 := by rw [hs1_eq, ha1, Nat.pow_one]
        have h9' : 3 * 3 ∣ 3 * m1 := by rw [← h1]; exact h3_sq
        exact hs1_not (Nat.dvd_of_mul_dvd_mul_left (by omega) h9')
      · omega
  rcases factorOut_exists 5 m1 (by omega) hs1_pos with ⟨b, m2, hs2_pos, hs2_not, hs2_eq, hb_pos_fn⟩
  have h5_m1 : 5 ∣ m1 := by
    have hcop : Nat.gcd 5 (3 ^ a) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; omega))
    exact coprime_dvd_mul_left hcop (by rw [← hs1_eq]; exact h5_dvd)
  have hb_ge1 : 1 ≤ b := hb_pos_fn h5_m1
  rcases factorOut_exists 7 m2 (by omega) hs2_pos with ⟨c, r, hs3_pos, hs3_not, hs3_eq, _⟩
  have h49_m2 : 49 ∣ m2 := by
    have hcop1 : Nat.gcd 49 (3 ^ a) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; omega))
    have hcop2 : Nat.gcd 49 (5 ^ b) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (coprime_of_prime_not_dvd isPrime_5 (by intro ⟨k, hk⟩; omega))
    have h49_m1 : 49 ∣ m1 := coprime_dvd_mul_left hcop1 (by rw [← hs1_eq]; exact h7_sq)
    exact coprime_dvd_mul_left hcop2 (by rw [← hs2_eq]; exact h49_m1)
  have hc_ge2 : 2 ≤ c := by
    have h7_m2 : 7 ∣ m2 := Nat.dvd_trans ⟨7, rfl⟩ h49_m2
    by_cases hc0 : c = 0
    · exfalso
      have h1 : m2 = r := by rw [hs3_eq, hc0, Nat.pow_zero, Nat.one_mul]
      rw [← h1] at hs3_not; exact hs3_not h7_m2
    · by_cases hc1 : c = 1
      · exfalso
        have h1 : m2 = 7 * r := by rw [hs3_eq, hc1, Nat.pow_one]
        have h49' : 7 * 7 ∣ 7 * r := by rw [← h1]; exact h49_m2
        exact hs3_not (Nat.dvd_of_mul_dvd_mul_left (by omega) h49')
      · omega
  -- Coprimality & sigma product
  have hr_pos : 1 ≤ r := hs3_pos
  have hnot3_r : ¬ (3 ∣ r) := fun h3r => hs1_not (by
    rw [hs2_eq, hs3_eq]
    exact Nat.dvd_trans h3r ⟨5 ^ b * 7 ^ c, by rw [Nat.mul_comm r (5 ^ b * 7 ^ c), Nat.mul_assoc]⟩)
  have hnot5_r : ¬ (5 ∣ r) := fun h5r => hs2_not (by
    rw [hs3_eq]
    exact Nat.dvd_trans h5r ⟨7 ^ c, Nat.mul_comm _ _⟩)
  have hnot7_r : ¬ (7 ∣ r) := hs3_not
  have hcop_3_5 : Nat.gcd (3 ^ a) (5 ^ b) = 1 :=
    coprime_pow_both (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; omega))
  have hcop_3_7 : Nat.gcd (3 ^ a) (7 ^ c) = 1 :=
    coprime_pow_both (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; omega))
  have hcop_5_7 : Nat.gcd (5 ^ b) (7 ^ c) = 1 :=
    coprime_pow_both (coprime_of_prime_not_dvd isPrime_5 (by intro ⟨k, hk⟩; omega))
  have hcop_3_r : Nat.gcd (3 ^ a) r = 1 := coprime_pow_left (coprime_of_prime_not_dvd isPrime_3 hnot3_r)
  have hcop_5_r : Nat.gcd (5 ^ b) r = 1 := coprime_pow_left (coprime_of_prime_not_dvd isPrime_5 hnot5_r)
  have hcop_7_r : Nat.gcd (7 ^ c) r = 1 := coprime_pow_left (coprime_of_prime_not_dvd isPrime_7 hnot7_r)
  have hn_decomp : n = 3 ^ a * (5 ^ b * (7 ^ c * r)) := by
    calc n = 3 ^ a * m1 := hs1_eq
      _ = 3 ^ a * (5 ^ b * m2) := by rw [hs2_eq]
      _ = 3 ^ a * (5 ^ b * (7 ^ c * r)) := by rw [hs3_eq]
  have hsig_decomp : sigma n = sigma (3 ^ a) * sigma (5 ^ b) * sigma (7 ^ c) * sigma r := by
    have hcop_7r : Nat.gcd (7 ^ c) r = 1 := hcop_7_r
    have hcop_5_7r : Nat.gcd (5 ^ b) (7 ^ c * r) = 1 := coprime_mul_right hcop_5_7 hcop_5_r
    have hcop_3_57r : Nat.gcd (3 ^ a) (5 ^ b * (7 ^ c * r)) = 1 :=
      coprime_mul_right hcop_3_5 (coprime_mul_right hcop_3_7 hcop_3_r)
    rw [hn_decomp,
        sigma_mul_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) hr_pos)) hcop_3_57r,
        sigma_mul_coprime (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) hr_pos) hcop_5_7r,
        sigma_mul_coprime (Nat.pow_pos (by omega)) hr_pos hcop_7r]
    simp only [Nat.mul_assoc]
  have hb3 : 13 * 3 ^ a ≤ 9 * sigma (3 ^ a) := sigma_prime_pow_ge_three isPrime_3 ha_ge2
  have hb5 : 6 * 5 ^ b ≤ 5 * sigma (5 ^ b) := sigma_prime_pow_ge_two isPrime_5 hb_ge1
  have hb7 : 57 * 7 ^ c ≤ 49 * sigma (7 ^ c) := sigma_prime_pow_ge_three isPrime_7 hc_ge2
  have hbr : r ≤ sigma r := sigma_ge_self hr_pos
  have hmul1 : (13 * 6) * (3 ^ a * 5 ^ b) ≤ (9 * 5) * (sigma (3 ^ a) * sigma (5 ^ b)) := by
    have := Nat.mul_le_mul hb3 hb5
    calc (13 * 6) * (3 ^ a * 5 ^ b) = (13 * 3 ^ a) * (6 * 5 ^ b) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (9 * sigma (3 ^ a)) * (5 * sigma (5 ^ b)) := this
      _ = (9 * 5) * (sigma (3 ^ a) * sigma (5 ^ b)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hmul2 : (13 * 6 * 57) * (3 ^ a * 5 ^ b * 7 ^ c) ≤ (9 * 5 * 49) * (sigma (3 ^ a) * sigma (5 ^ b) * sigma (7 ^ c)) := by
    have := Nat.mul_le_mul hmul1 hb7
    calc (13 * 6 * 57) * (3 ^ a * 5 ^ b * 7 ^ c) = ((13 * 6) * (3 ^ a * 5 ^ b)) * (57 * 7 ^ c) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ ((9 * 5) * (sigma (3 ^ a) * sigma (5 ^ b))) * (49 * sigma (7 ^ c)) := this
      _ = (9 * 5 * 49) * (sigma (3 ^ a) * sigma (5 ^ b) * sigma (7 ^ c)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hmul3 : 4446 * n ≤ 2205 * sigma n := by
    have := Nat.mul_le_mul hmul2 hbr
    have h4446 : 4446 = 13 * 6 * 57 := rfl
    have h2205 : 2205 = 9 * 5 * 49 := rfl
    calc 4446 * n = (13 * 6 * 57) * (3 ^ a * 5 ^ b * 7 ^ c) * r := by
          rw [h4446, hn_decomp]; simp only [Nat.mul_assoc]
      _ ≤ (9 * 5 * 49) * (sigma (3 ^ a) * sigma (5 ^ b) * sigma (7 ^ c)) * sigma r := this
      _ = 2205 * sigma n := by rw [h2205, hsig_decomp]; simp only [Nat.mul_assoc]
  rw [hsig] at hmul3
  omega

private theorem prodList_eq_of_nodup_equiv {L1 L2 : List Nat} (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (heqv : ∀ x, x ∈ L1 ↔ x ∈ L2) : prodList L1 = prodList L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b _ =>
      have : b ∈ ([] : List Nat) := (heqv b).mpr List.mem_cons_self
      simp at this
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (heqv a).mp List.mem_cons_self
    have hprod2 : prodList L2 = a * prodList (removeNat a L2) := by
      clear hnd1 hnd2 heqv hpt ih t
      induction L2 with
      | nil => simp at ha2
      | cons x xs ih2 =>
        simp only [removeNat, prodList]
        by_cases hxa : x = a
        · subst hxa; simp
        · simp only [hxa, ↓reduceIte, prodList]
          have ha' : a ∈ xs := by
            rcases List.mem_cons.mp ha2 with rfl | h
            · exact absurd rfl hxa
            · exact h
          rw [ih2 ha', Nat.mul_left_comm]
    have hnd2' := removeNat_nodup (a := a) hnd2
    have heqv' : ∀ x, x ∈ t ↔ x ∈ removeNat a L2 := by
      intro x; rw [mem_removeNat_iff hnd2]
      constructor
      · intro hx; refine ⟨(heqv x).mp (List.mem_cons_of_mem _ hx), ?_⟩; rintro rfl; exact hpt.1 hx
      · rintro ⟨hx2, hne⟩
        rcases List.mem_cons.mp ((heqv x).mpr hx2) with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have iht := ih hpt.2 hnd2' heqv'
    simp only [prodList, hprod2, iht]

private theorem prodSigma_pos {F : List (Nat × Nat)}
    (hF : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) : 0 < prodSigma F := by
  induction F with
  | nil => simp [prodSigma]
  | cons qf u ihu =>
    rcases qf with ⟨q, f⟩
    have hq_pos : 0 < q := by
      have := (hF (q, f) List.mem_cons_self).1.1; omega
    have hqf_pos : 0 < q ^ f := Nat.pow_pos hq_pos
    simp only [prodSigma]
    exact Nat.mul_pos (Nat.lt_of_lt_of_le hqf_pos (sigma_ge_self hqf_pos))
      (ihu (fun x hx => hF x (List.mem_cons_of_mem _ hx)))

private theorem prodSigma_mul_pred_lt {F : List (Nat × Nat)} (hF_ne : F ≠ [])
    (hF : ∀ pe ∈ F, IsPrime pe.1 ∧ 1 ≤ pe.2) :
    prodSigma F * prodList ((F.map Prod.fst).map (fun p => p - 1)) <
      prodList (F.map Prod.fst) * prodPow F := by
  induction F with
  | nil => exact absurd rfl hF_ne
  | cons pe t ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hF (p, e) List.mem_cons_self
    have hlt1 : sigma (p ^ e) * (p - 1) < p * p ^ e := by
      rw [Nat.mul_comm]; exact sigma_prime_pow_lt hpe.1
    cases t with
    | nil =>
      simp only [prodSigma, List.map_cons, List.map_nil, prodList, prodPow, Nat.mul_one]
      exact hlt1
    | cons pe2 t2 =>
      have ht_ne : pe2 :: t2 ≠ [] := List.cons_ne_nil _ _
      have iht := ih ht_ne (fun x hx => hF x (List.mem_cons_of_mem _ hx))
      have hpos1 : 0 < prodSigma (pe2 :: t2) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1)) := by
        apply Nat.mul_pos
        · exact prodSigma_pos (fun x hx => hF x (List.mem_cons_of_mem _ hx))
        · apply prodList_pos
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨q, hq, rfl⟩
          rw [List.mem_map] at hq
          rcases hq with ⟨⟨q', f'⟩, hqf', rfl⟩
          have := (hF (q', f') (List.mem_cons_of_mem _ hqf')).1.1; omega
      have hpos2 : 0 < p * p ^ e := Nat.mul_pos (by have := hpe.1.1; omega) (Nat.pow_pos (by have := hpe.1.1; omega))
      have hmul : (sigma (p ^ e) * (p - 1)) * (prodSigma (pe2 :: t2) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1))) <
          (p * p ^ e) * (prodList ((pe2 :: t2).map Prod.fst) * prodPow (pe2 :: t2)) := by
        calc (sigma (p ^ e) * (p - 1)) * (prodSigma (pe2 :: t2) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1)))
            < (p * p ^ e) * (prodSigma (pe2 :: t2) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1))) :=
              Nat.mul_lt_mul_of_pos_right hlt1 hpos1
          _ < (p * p ^ e) * (prodList ((pe2 :: t2).map Prod.fst) * prodPow (pe2 :: t2)) :=
              Nat.mul_lt_mul_of_pos_left iht hpos2
      simp only [prodSigma, List.map_cons, prodList, prodPow]
      calc (sigma (p ^ e) * prodSigma (pe2 :: t2)) * ((p - 1) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1)))
          = (sigma (p ^ e) * (p - 1)) * (prodSigma (pe2 :: t2) * prodList (((pe2 :: t2).map Prod.fst).map (fun p => p - 1))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ < (p * p ^ e) * (prodList ((pe2 :: t2).map Prod.fst) * prodPow (pe2 :: t2)) := hmul
        _ = (p * prodList ((pe2 :: t2).map Prod.fst)) * (p ^ e * prodPow (pe2 :: t2)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]

private theorem prodList_pred_eq_of_nodup_equiv {L1 L2 : List Nat}
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (heqv : ∀ x, x ∈ L1 ↔ x ∈ L2) :
    prodList (L1.map (fun p => p - 1)) = prodList (L2.map (fun p => p - 1)) := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b _ =>
      have : b ∈ ([] : List Nat) := (heqv b).mpr List.mem_cons_self
      simp at this
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (heqv a).mp List.mem_cons_self
    have hprod2 : prodList (L2.map (fun p => p - 1)) = (a - 1) * prodList ((removeNat a L2).map (fun p => p - 1)) := by
      clear hnd1 hnd2 heqv hpt ih t
      induction L2 with
      | nil => simp at ha2
      | cons x xs ih2 =>
        simp only [removeNat]
        by_cases hxa : x = a
        · subst hxa; simp [prodList]
        · simp only [hxa, ↓reduceIte, List.map_cons, prodList]
          have ha' : a ∈ xs := by
            rcases List.mem_cons.mp ha2 with rfl | h
            · exact absurd rfl hxa
            · exact h
          rw [ih2 ha', Nat.mul_left_comm]
    have hnd2' := removeNat_nodup (a := a) hnd2
    have heqv' : ∀ x, x ∈ t ↔ x ∈ removeNat a L2 := by
      intro x; rw [mem_removeNat_iff hnd2]
      constructor
      · intro hx; refine ⟨(heqv x).mp (List.mem_cons_of_mem _ hx), ?_⟩; rintro rfl; exact hpt.1 hx
      · rintro ⟨hx2, hne⟩
        rcases List.mem_cons.mp ((heqv x).mpr hx2) with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have iht := ih hpt.2 hnd2' heqv'
    simp only [List.map_cons, prodList, hprod2, iht]

private theorem odd_perfect_prod_ratio {n : Nat} (hodd_perf : IsOddPerfect n) (P : List Nat)
    (hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p ∧ p ∣ n)
    (hP_all : ∀ p, IsPrime p → p ∣ n → p ∈ P) :
    2 * prodList (P.map (fun p => p - 1)) < prodList P := by
  have hn_pos : 0 < n := hodd_perf.1.1
  have hsig : sigma n = 2 * n := hodd_perf.1.2
  rcases exists_prime_power_factorization n hn_pos with ⟨F, hF_p, hF_nd, hn_eq⟩
  have hF_ne : F ≠ [] := by
    intro hnil
    rw [hnil, prodPow] at hn_eq
    rw [hn_eq] at hsig
    have hs1 : sigma 1 = 1 := rfl
    rw [hs1] at hsig
    omega
  have heqv : ∀ p, p ∈ P ↔ p ∈ F.map Prod.fst := by
    intro p
    constructor
    · intro hp
      have hpp := hP_p p hp
      have hdvd : p ∣ prodPow F := by rw [← hn_eq]; exact hpp.2
      rcases prime_dvd_prodPow_mem hpp.1 hF_p hdvd with ⟨e, he⟩
      rw [List.mem_map]; exact ⟨(p, e), he, rfl⟩
    · intro hp
      rw [List.mem_map] at hp
      rcases hp with ⟨⟨q, e⟩, hqe, rfl⟩
      have hqp := hF_p (q, e) hqe
      apply hP_all q hqp.1
      rw [hn_eq]
      have h1 : q ^ 1 ∣ q ^ e := by
        have h2 : 1 ≤ e := hqp.2
        have : e = 1 + (e - 1) := by omega
        rw [this, Nat.pow_add]; exact ⟨q ^ (e - 1), rfl⟩
      simp only [Nat.pow_one] at h1
      exact Nat.dvd_trans h1 (mem_prodPow_dvd hqe)
  have hprod_eq : prodList P = prodList (F.map Prod.fst) :=
    prodList_eq_of_nodup_equiv hP_nd hF_nd heqv
  have hpred_eq : prodList (P.map (fun p => p - 1)) = prodList ((F.map Prod.fst).map (fun p => p - 1)) :=
    prodList_pred_eq_of_nodup_equiv hP_nd hF_nd heqv
  have hlt := prodSigma_mul_pred_lt hF_ne hF_p
  rw [← sigma_prodPow hF_p hF_nd, ← hn_eq, hsig, ← hprod_eq, ← hpred_eq] at hlt
  have hmul : (2 * prodList (P.map (fun p => p - 1))) * n < prodList P * n := by
    rw [Nat.mul_assoc, Nat.mul_comm (prodList (P.map (fun p => p - 1))) n, ← Nat.mul_assoc]
    exact hlt
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Theorem 7 (`odd_perfect_min_three_prime_factors`)**: Every odd perfect number has at least `3`
    distinct prime factors (`ω(n) ≥ 3`). -/
theorem odd_perfect_min_three_prime_factors {n : Nat} (hodd_perf : IsOddPerfect n) (P : List Nat)
    (hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p ∧ p ∣ n)
    (hP_all : ∀ p, IsPrime p → p ∣ n → p ∈ P) : 3 ≤ P.length := by
  have hratio := odd_perfect_prod_ratio hodd_perf P hP_nd hP_p hP_all
  have hp_odd : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have hpp := hP_p p hp
    have h2_nd : ¬ (2 ∣ p) := by
      intro h2p
      have h2n : 2 ∣ n := Nat.dvd_trans h2p hpp.2
      have := hodd_perf.2
      rcases h2n with ⟨k, hk⟩; omega
    have hp2 := hpp.1.1
    by_cases hp_eq2 : p = 2
    · subst hp_eq2; exact absurd (Nat.dvd_refl 2) h2_nd
    · omega
  cases P with
  | nil => simp [prodList] at hratio
  | cons p t1 =>
    cases t1 with
    | nil =>
      simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one] at hratio
      have := hp_odd p List.mem_cons_self
      omega
    | cons q t2 =>
      cases t2 with
      | nil =>
        have hpw := List.nodup_cons.mp hP_nd
        have hpq_ne : p ≠ q := fun h => hpw.1 (by rw [h]; exact List.mem_cons_self)
        have hp3 := hp_odd p List.mem_cons_self
        have hq3 := hp_odd q (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one] at hratio
        have hexp : 2 * ((p - 1) * (q - 1)) + 2 = (p - 2) * (q - 2) + p * q := by
          have hp_eq : (p - 2) + 2 = p := by omega
          have hq_eq : (q - 2) + 2 = q := by omega
          have h1 : (p - 2) * (q - 2) + 2 * p + 2 * q = p * q + 4 := by
            have hmul_eq : p * q = ((p - 2) + 2) * ((q - 2) + 2) := by rw [hp_eq, hq_eq]
            rw [hmul_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (p - 2) 2]
            omega
          have h2 : (p - 1) * (q - 1) + p + q = p * q + 1 := by
            have hp1 : (p - 1) + 1 = p := by omega
            have hq1 : (q - 1) + 1 = q := by omega
            have hmul_eq : p * q = ((p - 1) + 1) * ((q - 1) + 1) := by rw [hp1, hq1]
            rw [hmul_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          omega
        have hmul_ge : 3 ≤ (p - 2) * (q - 2) := by
          by_cases hp5 : 5 ≤ p
          · calc 3 ≤ 3 * 1 := by omega
              _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
          · have hp_eq3 : p = 3 := by
              have hp4 : p ≠ 4 := by
                intro h4; subst h4
                have h2p : 2 ∣ 4 := ⟨2, rfl⟩
                have h2n : 2 ∣ n := Nat.dvd_trans h2p (hP_p 4 List.mem_cons_self).2
                have := hodd_perf.2; rcases h2n with ⟨k, hk⟩; omega
              omega
            have hq5 : 5 ≤ q := by
              by_cases hq4 : q = 4
              · exfalso
                have h2q : 2 ∣ q := ⟨2, by omega⟩
                have h2n : 2 ∣ n := Nat.dvd_trans h2q (hP_p q (List.mem_cons_of_mem _ List.mem_cons_self)).2
                have := hodd_perf.2; rcases h2n with ⟨k, hk⟩; omega
              · omega
            calc 3 = 1 * 3 := rfl
              _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      | cons _ _ => simp

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private theorem mem_insertSorted (x y : Nat) (L : List Nat) :
    y ∈ insertSorted x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons a t ih =>
    simp only [insertSorted]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortList (x : Nat) (L : List Nat) : x ∈ sortList L ↔ x ∈ L := by
  induction L with
  | nil => simp [sortList]
  | cons a t ih => simp only [sortList, mem_insertSorted, List.mem_cons, ih]

private theorem length_insertSorted (x : Nat) (L : List Nat) :
    (insertSorted x L).length = L.length + 1 := by
  induction L with
  | nil => simp [insertSorted]
  | cons a t ih =>
    simp only [insertSorted]
    split
    · simp
    · simp [ih]

private theorem length_sortList (L : List Nat) : (sortList L).length = L.length := by
  induction L with
  | nil => simp [sortList]
  | cons a t ih => simp [sortList, length_insertSorted, ih]

private theorem nodup_insertSorted {x : Nat} {L : List Nat} (hx : x ∉ L) (hnd : L.Nodup) :
    (insertSorted x L).Nodup := by
  induction L with
  | nil => simp [insertSorted]
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    have hx_ne : x ≠ a := fun h => hx (by rw [h]; exact List.mem_cons_self)
    have hx_t : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [insertSorted]
    split
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hx_t hpt.2⟩
      intro hm
      rw [mem_insertSorted] at hm
      rcases hm with rfl | ht
      · exact hx_ne rfl
      · exact hpt.1 ht

private theorem nodup_sortList {L : List Nat} (hnd : L.Nodup) : (sortList L).Nodup := by
  induction L with
  | nil => simp [sortList]
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    refine nodup_insertSorted ?_ (ih hpt.2)
    rw [mem_sortList]; exact hpt.1

private def IsSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => x ≤ y ∧ IsSorted (y :: t)

private theorem isSorted_insertSorted {x : Nat} {L : List Nat} (hs : IsSorted L) :
    IsSorted (insertSorted x L) := by
  induction L with
  | nil => simp [insertSorted, IsSorted]
  | cons a t ih =>
    simp only [insertSorted]
    split
    next hxa => exact ⟨hxa, hs⟩
    next hnot =>
      cases t with
      | nil => simp [insertSorted, IsSorted]; omega
      | cons b t2 =>
        simp only [insertSorted] at ih ⊢
        have ih' := ih hs.2
        by_cases hxb : x ≤ b
        · simp only [hxb, ↓reduceIte] at ih' ⊢
          exact ⟨by omega, hxb, hs.2⟩
        · simp only [hxb, ↓reduceIte] at ih' ⊢
          exact ⟨hs.1, ih'⟩

private theorem isSorted_sortList (L : List Nat) : IsSorted (sortList L) := by
  induction L with
  | nil => simp [sortList, IsSorted]
  | cons a t ih => exact isSorted_insertSorted ih

private theorem next_odd_prime_ge {p q : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1) (hlt : p < q) :
    (3 ≤ p → 5 ≤ q) ∧ (5 ≤ p → 7 ≤ q) ∧ (7 ≤ p → 11 ≤ q) ∧
    (11 ≤ p → 13 ≤ q) ∧ (13 ≤ p → 17 ≤ q) ∧ (17 ≤ p → 19 ≤ q) := by
  refine ⟨fun hp3 => ?_, fun hp5 => ?_, fun hp7 => ?_, fun hp11 => ?_, fun hp13 => ?_, fun hp17 => ?_⟩
  · by_cases h4 : q = 4; omega; omega
  · by_cases h6 : q = 6; omega; omega
  · by_cases h8 : q = 8; omega
    by_cases h9 : q = 9
    · exfalso; exact hq.2 3 (by omega) (by omega) ⟨3, by omega⟩
    · by_cases h10 : q = 10; omega; omega
  · by_cases h12 : q = 12; omega; omega
  · by_cases h14 : q = 14; omega
    by_cases h15 : q = 15
    · exfalso; exact hq.2 3 (by omega) (by omega) ⟨5, by omega⟩
    · by_cases h16 : q = 16; omega; omega
  · by_cases h18 : q = 18; omega; omega

private theorem ratio_mono_step (a b c d : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hle : a ≤ b)
    (h1 : d * a ≤ c * (a - 1)) : d * b ≤ c * (b - 1) := by
  have h1' : b * (a - 1) ≤ a * (b - 1) := by
    have ha_eq : (a - 1) + 1 = a := by omega
    have hb_eq : (b - 1) + 1 = b := by omega
    have hmul1 : a * (b - 1) + a = a * b := by
      calc a * (b - 1) + a = a * (b - 1) + a * 1 := by rw [Nat.mul_one]
        _ = a * ((b - 1) + 1) := (Nat.mul_add a _ _).symm
        _ = a * b := by rw [hb_eq]
    have hmul2 : b * (a - 1) + b = a * b := by
      calc b * (a - 1) + b = b * (a - 1) + b * 1 := by rw [Nat.mul_one]
        _ = b * ((a - 1) + 1) := (Nat.mul_add b _ _).symm
        _ = b * a := by rw [ha_eq]
        _ = a * b := Nat.mul_comm b a
    omega
  have hmul : (d * b) * a ≤ (c * (b - 1)) * a := by
    calc (d * b) * a = (d * a) * b := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (c * (a - 1)) * b := Nat.mul_le_mul_right b h1
      _ = c * (b * (a - 1)) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ c * (a * (b - 1)) := Nat.mul_le_mul_left c h1'
      _ = (c * (b - 1)) * a := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private theorem sigma_5_pow_mod_9_eq_0 {b : Nat} (h9 : 9 ∣ sigma (5 ^ b)) : (b + 1) % 6 = 0 := by
  have hstep : ∀ k : Nat, sigma (5 ^ (k + 6)) % 9 = sigma (5 ^ k) % 9 := by
    intro k
    rw [sigma_prime_pow_sum isPrime_5, sigma_prime_pow_sum isPrime_5]
    have hpow6 : 5 ^ 6 % 9 = 1 := by decide
    have hsum_split : ((List.range (k + 6 + 1)).map (fun i => 5 ^ i)).sum =
        ((List.range 6).map (fun i => 5 ^ i)).sum +
        5 ^ 6 * ((List.range (k + 1)).map (fun i => 5 ^ i)).sum := by
      clear h9 hpow6
      induction k with
      | zero => simp [List.range_succ, Nat.pow_succ]
      | succ k ih =>
        rw [Nat.add_right_comm k 1 6]
        have hL1 : List.range (k + 6 + 1 + 1) = List.range (k + 6 + 1) ++ [k + 6 + 1] := List.range_succ
        have hL2 : List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
        rw [hL1, List.map_append, List.sum_append, hL2, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [ih, Nat.mul_add]
        have hpow_add : 5 ^ (k + 6 + 1) = 5 ^ 6 * 5 ^ (k + 1) := by
          have : k + 6 + 1 = 6 + (k + 1) := by omega
          rw [this, Nat.pow_add]
        omega
    rw [hsum_split, Nat.add_mod, Nat.mul_mod, hpow6]
    have hbase : ((List.range 6).map (fun i => 5 ^ i)).sum % 9 = 0 := by decide
    rw [hbase]
    omega
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases hb6 : b < 6
    · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert h9; rw [sigma_prime_pow_sum isPrime_5]; decide
      · exfalso; revert h9; rw [sigma_prime_pow_sum isPrime_5]; decide
      · exfalso; revert h9; rw [sigma_prime_pow_sum isPrime_5]; decide
      · exfalso; revert h9; rw [sigma_prime_pow_sum isPrime_5]; decide
      · exfalso; revert h9; rw [sigma_prime_pow_sum isPrime_5]; decide
      · rfl
    · have hb_ge6 : 6 ≤ b := by omega
      have h9' : 9 ∣ sigma (5 ^ (b - 6)) := by
        have hmod := hstep (b - 6)
        have heq : (b - 6) + 6 = b := by omega
        rw [heq] at hmod
        rcases h9 with ⟨q, hq⟩
        have h0 : sigma (5 ^ (b - 6)) % 9 = 0 := by rw [← hmod, hq]; omega
        exact ⟨sigma (5 ^ (b - 6)) / 9, by omega⟩
      have ih' := ih (b - 6) (by omega) h9'
      omega

private theorem sigma_11_even_mod_3 {c : Nat} (hc : c % 2 = 0) : sigma (11 ^ c) % 3 = 1 := by
  have hstep : ∀ k : Nat, sigma (11 ^ (k + 2)) % 3 = sigma (11 ^ k) % 3 := by
    intro k
    rw [sigma_prime_pow_sum isPrime_11, sigma_prime_pow_sum isPrime_11]
    have hpow2 : 11 ^ 2 % 3 = 1 := by decide
    have hsum_split : ((List.range (k + 2 + 1)).map (fun i => 11 ^ i)).sum =
        (1 + 11) + 11 ^ 2 * ((List.range (k + 1)).map (fun i => 11 ^ i)).sum := by
      clear hc hpow2
      induction k with
      | zero => simp [List.range_succ, Nat.pow_succ]
      | succ k ih =>
        rw [Nat.add_right_comm k 1 2]
        have hL1 : List.range (k + 2 + 1 + 1) = List.range (k + 2 + 1) ++ [k + 2 + 1] := List.range_succ
        have hL2 : List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
        rw [hL1, List.map_append, List.sum_append, hL2, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [ih, Nat.mul_add]
        have hpow_add : 11 ^ (k + 2 + 1) = 11 ^ 2 * 11 ^ (k + 1) := by
          have : k + 2 + 1 = 2 + (k + 1) := by omega
          rw [this, Nat.pow_add]
        omega
    rw [hsum_split, Nat.add_mod, Nat.mul_mod, hpow2]
    omega
  induction c using Nat.strongRecOn with
  | _ c ih =>
    by_cases hc2 : c < 2
    · have hc0 : c = 0 := by omega
      subst hc0; rw [sigma_prime_pow_sum isPrime_11]; decide
    · have hmod := hstep (c - 2)
      have heq : (c - 2) + 2 = c := by omega
      rw [heq] at hmod
      rw [hmod]
      exact ih (c - 2) (by omega) (by omega)

private theorem sigma_13_mod_3 {c : Nat} : sigma (13 ^ c) % 3 = (c + 1) % 3 := by
  rw [sigma_prime_pow_sum isPrime_13]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil]
    have hpow : 13 ^ (c + 1) % 3 = 1 := by
      clear ih
      induction (c + 1) with
      | zero => simp
      | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
    simp only [Nat.add_zero]
    rw [Nat.add_mod, ih, hpow]
    omega

private theorem sigma_3_pow_mod_3 (a : Nat) : sigma (3 ^ a) % 3 = 1 := by
  have h := sigma_prime_pow isPrime_3 (k := a)
  have hpow : 3 ^ (a + 1) % 3 = 0 := by rw [Nat.pow_succ]; simp
  have hpos : 0 < 3 ^ (a + 1) := Nat.pow_pos (by omega)
  omega

private theorem coprime_nine_of_not_dvd_three (x : Nat) (hx : ¬ (3 ∣ x)) : Nat.gcd 9 x = 1 := by
  apply Nat.dvd_one.mp
  have hg_dvd : Nat.gcd 9 x ∣ 9 := Nat.gcd_dvd_left _ _
  have hg_dvd2 : Nat.gcd 9 x ∣ x := Nat.gcd_dvd_right _ _
  have hle : Nat.gcd 9 x ≤ 9 := Nat.le_of_dvd (by omega) hg_dvd
  have hpos : 0 < Nat.gcd 9 x := Nat.gcd_pos_of_pos_left x (by omega)
  have : Nat.gcd 9 x = 1 ∨ Nat.gcd 9 x = 3 ∨ Nat.gcd 9 x = 9 := by
    rcases hg_dvd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hk; omega
    have hk_le : k ≤ 9 := by
      have : 1 * k ≤ Nat.gcd 9 x * k := Nat.mul_le_mul_right k hpos
      omega
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases this with h1 | h3 | h9
  · rw [h1]; exact Nat.dvd_refl 1
  · exfalso; apply hx; rw [← h3]; exact hg_dvd2
  · exfalso; apply hx; rw [h9] at hg_dvd2; exact Nat.dvd_trans ⟨3, rfl⟩ hg_dvd2

private theorem odd_perfect_sigma_not_div_4 {n : Nat} (hodd_perf : IsOddPerfect n) : ¬ (4 ∣ sigma n) := by
  rw [hodd_perf.1.2]
  intro ⟨k, hk⟩
  have := hodd_perf.2
  omega

private theorem odd_perfect_not_3_5_r {n r : Nat} (hodd_perf : IsOddPerfect n) (hr : r = 11 ∨ r = 13)
    (hr_p : IsPrime r) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hr_dvd : r ∣ n)
    (hP_all : ∀ p, IsPrime p → p ∣ n → p ∈ [3, 5, r]) : False := by
  have hn_pos := hodd_perf.1.1
  have hsig := hodd_perf.1.2
  rcases factorOut_exists 3 n (by omega) hn_pos with ⟨a, m1, hs1_pos, hs1_not, hs1_eq, ha_pos_fn⟩
  have ha_pos : 1 ≤ a := ha_pos_fn h3
  rcases factorOut_exists 5 m1 (by omega) hs1_pos with ⟨b, m2, hs2_pos, hs2_not, hs2_eq, hb_pos_fn⟩
  have h5_m1 : 5 ∣ m1 := by
    have hcop35 : Nat.gcd 5 (3 ^ a) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (by decide : Nat.gcd 3 5 = 1)
    exact coprime_dvd_mul_left hcop35 (by rw [← hs1_eq]; exact h5)
  have hb_pos : 1 ≤ b := hb_pos_fn h5_m1
  rcases factorOut_exists r m2 hr_p.1 hs2_pos with ⟨c, rem, hs3_pos, hs3_not, hs3_eq, hc_pos_fn⟩
  have hr_m2 : r ∣ m2 := by
    have hcop1 : Nat.gcd r (3 ^ a) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; rcases hr with rfl | rfl <;> omega))
    have hcop2 : Nat.gcd r (5 ^ b) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_pow_left (coprime_of_prime_not_dvd isPrime_5 (by intro ⟨k, hk⟩; rcases hr with rfl | rfl <;> omega))
    have hr_m1 := coprime_dvd_mul_left hcop1 (by rw [← hs1_eq]; exact hr_dvd)
    exact coprime_dvd_mul_left hcop2 (by rw [← hs2_eq]; exact hr_m1)
  have hc_pos : 1 ≤ c := hc_pos_fn hr_m2
  have hrem_eq1 : rem = 1 := by
    by_cases hrem1 : rem = 1
    · exact hrem1
    · exfalso
      have hrem2 : 2 ≤ rem := by omega
      rcases exists_prime_dvd_aux rem hrem2 with ⟨q', hq'_p, hq'_dvd⟩
      have hq'_n : q' ∣ n := by
        rw [hs1_eq, hs2_eq, hs3_eq]
        exact Nat.dvd_trans hq'_dvd ⟨3 ^ a * 5 ^ b * r ^ c, by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]⟩
      have hq'_mem := hP_all q' hq'_p hq'_n
      rcases List.mem_cons.mp hq'_mem with rfl | hq'_mem2
      · apply hs1_not
        rw [hs2_eq, hs3_eq]
        exact Nat.dvd_trans hq'_dvd ⟨5 ^ b * r ^ c, by simp only [Nat.mul_assoc, Nat.mul_comm]⟩
      · rcases List.mem_cons.mp hq'_mem2 with rfl | hq'_mem3
        · apply hs2_not
          rw [hs3_eq]
          exact Nat.dvd_trans hq'_dvd ⟨r ^ c, Nat.mul_comm _ _⟩
        · have hq'_r : q' = r := by simpa using hq'_mem3
          subst hq'_r
          exact hs3_not hq'_dvd
  have hn_35r : n = 3 ^ a * 5 ^ b * r ^ c := by
    calc n = 3 ^ a * m1 := hs1_eq
      _ = 3 ^ a * (5 ^ b * m2) := by rw [hs2_eq]
      _ = 3 ^ a * (5 ^ b * (r ^ c * rem)) := by rw [hs3_eq]
      _ = 3 ^ a * 5 ^ b * r ^ c := by rw [hrem_eq1, Nat.mul_one, Nat.mul_assoc]
  have hcop_3_5 : Nat.gcd (3 ^ a) (5 ^ b) = 1 := coprime_pow_both (by decide)
  have hcop_3_r : Nat.gcd (3 ^ a) (r ^ c) = 1 :=
    coprime_pow_both (coprime_of_prime_not_dvd isPrime_3 (by intro ⟨k, hk⟩; rcases hr with rfl | rfl <;> omega))
  have hcop_5_r : Nat.gcd (5 ^ b) (r ^ c) = 1 :=
    coprime_pow_both (coprime_of_prime_not_dvd isPrime_5 (by intro ⟨k, hk⟩; rcases hr with rfl | rfl <;> omega))
  have hsig_35r : sigma n = sigma (3 ^ a) * sigma (5 ^ b) * sigma (r ^ c) := by
    rw [hn_35r,
        sigma_mul_coprime (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
          (by rw [Nat.gcd_comm]; exact coprime_mul_right (by rw [Nat.gcd_comm]; exact hcop_3_r) (by rw [Nat.gcd_comm]; exact hcop_5_r)),
        sigma_mul_coprime (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hcop_3_5]
  have ha_ge2 : 2 ≤ a := by
    rcases euler_odd_perfect_form hodd_perf with ⟨p', α', m', hp'_p, hp'1, _, _, hn_eul⟩
    have h3_not_p' : 3 ≠ p' := by omega
    have hcop3p : Nat.gcd 3 (p' ^ α') = 1 :=
      coprime_of_prime_not_dvd isPrime_3 (fun h => by
        have h3p : 3 ∣ p' := by
          clear hn_eul hn_35r hsig_35r
          generalize α' = e at h
          induction e with
          | zero => simp at h
          | succ k ih =>
            rw [Nat.pow_succ] at h
            rcases prime_dvd_mul_or isPrime_3 h with h1 | h2
            · exact ih h1
            · exact h2
        have hle := Nat.le_of_dvd (by have := hp'_p.1; omega) h3p
        by_cases hlt : 3 < p'
        · exact hp'_p.2 3 isPrime_3.1 hlt h3p
        · exact h3_not_p' (by omega))
    have h3m' : 3 ∣ m' := prime_dvd_sq isPrime_3 (coprime_dvd_mul_left hcop3p (by rw [← hn_eul]; exact h3))
    have h9n : 9 ∣ n := by rw [hn_eul, Nat.pow_two]; exact Nat.dvd_trans (Nat.mul_dvd_mul h3m' h3m') ⟨p' ^ α', Nat.mul_comm _ _⟩
    by_cases ha1 : a = 1
    · exfalso
      have h1 : n = 3 * m1 := by rw [hs1_eq, ha1, Nat.pow_one]
      rw [h1] at h9n
      exact hs1_not (Nat.dvd_of_mul_dvd_mul_left (by omega) h9n)
    · omega
  have hs3_mod3 : sigma (3 ^ a) % 3 = 1 := sigma_3_pow_mod_3 a
  have hcop9_3 : Nat.gcd 9 (sigma (3 ^ a)) = 1 :=
    coprime_nine_of_not_dvd_three (sigma (3 ^ a)) (by intro ⟨k, hk⟩; omega)
  rcases hr with rfl | rfl
  · -- r = 11
    have hc_even : c % 2 = 0 := by
      have hn4_sig : ¬ (4 ∣ sigma n) := odd_perfect_sigma_not_div_4 hodd_perf
      by_cases hc_odd : c % 2 = 1
      · exfalso; apply hn4_sig
        have h4_11 := four_dvd_sigma_of_mod4_eq3 isPrime_11 (by rfl) hc_odd
        rw [hsig_35r]
        exact Nat.dvd_trans h4_11 ⟨sigma (3 ^ a) * sigma (5 ^ b), Nat.mul_comm _ _⟩
      · omega
    have hs11_mod3 : sigma (11 ^ c) % 3 = 1 := sigma_11_even_mod_3 hc_even
    have h9_dvd_n : 9 ∣ sigma (3 ^ a) * sigma (5 ^ b) * sigma (11 ^ c) := by
      rw [← hsig_35r, hsig, hn_35r]
      have h9_3a : 9 ∣ 3 ^ a := by
        have : a = 2 + (a - 2) := by omega
        rw [this, Nat.pow_add]; exact ⟨3 ^ (a - 2), rfl⟩
      exact Nat.dvd_trans h9_3a ⟨2 * 5 ^ b * 11 ^ c, by simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
    have hcop9_11 : Nat.gcd 9 (sigma (11 ^ c)) = 1 :=
      coprime_nine_of_not_dvd_three (sigma (11 ^ c)) (by intro ⟨k, hk⟩; omega)
    have h9_5b : 9 ∣ sigma (5 ^ b) := by
      have h1 : 9 ∣ sigma (3 ^ a) * (sigma (5 ^ b) * sigma (11 ^ c)) := by
        simpa [Nat.mul_assoc] using h9_dvd_n
      have h2 := coprime_dvd_mul_left hcop9_3 h1
      rw [Nat.mul_comm] at h2
      exact coprime_dvd_mul_left hcop9_11 h2
    have hb6 : (b + 1) % 6 = 0 := sigma_5_pow_mod_9_eq_0 h9_5b
    have hdvd6 : (5 + 1) ∣ (b + 1) := ⟨(b + 1) / 6, by omega⟩
    have hs5_dvd := sigma_prime_pow_dvd_of_dvd isPrime_5 hdvd6
    have hs5_val : sigma (5 ^ 5) = 3906 := by rw [sigma_prime_pow_sum isPrime_5]; decide
    have h7_sig : 7 ∣ sigma n := by
      rw [hsig_35r]
      have h7_3906 : 7 ∣ sigma (5 ^ 5) := by rw [hs5_val]; exact ⟨558, rfl⟩
      exact Nat.dvd_trans (Nat.dvd_trans h7_3906 hs5_dvd)
        ⟨sigma (3 ^ a) * sigma (11 ^ c), by simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
    rw [hsig] at h7_sig
    have h7_n : 7 ∣ n := coprime_dvd_mul_left (by decide) h7_sig
    have h7_mem := hP_all 7 isPrime_7 h7_n
    simp at h7_mem
  · -- r = 13
    by_cases hc_odd : c % 2 = 1
    · have hdvd2 : (1 + 1) ∣ (c + 1) := ⟨(c + 1) / 2, by omega⟩
      have hs13_dvd := sigma_prime_pow_dvd_of_dvd isPrime_13 hdvd2
      have hs13_val : sigma (13 ^ 1) = 14 := by rw [sigma_prime_pow_sum isPrime_13]; decide
      have h7_sig : 7 ∣ sigma n := by
        rw [hsig_35r]
        have h7_14 : 7 ∣ sigma (13 ^ 1) := by rw [hs13_val]; exact ⟨2, rfl⟩
        exact Nat.dvd_trans (Nat.dvd_trans h7_14 hs13_dvd)
          ⟨sigma (3 ^ a) * sigma (5 ^ b), Nat.mul_comm _ _⟩
      rw [hsig] at h7_sig
      have h7_n : 7 ∣ n := coprime_dvd_mul_left (by decide) h7_sig
      have h7_mem := hP_all 7 isPrime_7 h7_n
      simp at h7_mem
    · by_cases h3_c1 : 3 ∣ (c + 1)
      · have hs13_dvd := sigma_prime_pow_dvd_of_dvd isPrime_13 (d := 2) h3_c1
        have hs13_val : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow_sum isPrime_13]; decide
        have h61_sig : 61 ∣ sigma n := by
          rw [hsig_35r]
          have h61_183 : 61 ∣ sigma (13 ^ 2) := by rw [hs13_val]; exact ⟨3, rfl⟩
          exact Nat.dvd_trans (Nat.dvd_trans h61_183 hs13_dvd)
            ⟨sigma (3 ^ a) * sigma (5 ^ b), Nat.mul_comm _ _⟩
        rw [hsig] at h61_sig
        have h61_n : 61 ∣ n := coprime_dvd_mul_left (by decide) h61_sig
        have h61_mem := hP_all 61 isPrime_61 h61_n
        exact absurd h61_mem (by decide)
      · have hs13_mod3 : sigma (13 ^ c) % 3 ≠ 0 := by
          rw [sigma_13_mod_3]
          intro h0; apply h3_c1; exact ⟨(c + 1) / 3, by omega⟩
        have h9_dvd_n : 9 ∣ sigma (3 ^ a) * sigma (5 ^ b) * sigma (13 ^ c) := by
          rw [← hsig_35r, hsig, hn_35r]
          have h9_3a : 9 ∣ 3 ^ a := by
            have : a = 2 + (a - 2) := by omega
            rw [this, Nat.pow_add]; exact ⟨3 ^ (a - 2), rfl⟩
          exact Nat.dvd_trans h9_3a ⟨2 * 5 ^ b * 13 ^ c, by simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
        have hcop9_13 : Nat.gcd 9 (sigma (13 ^ c)) = 1 :=
          coprime_nine_of_not_dvd_three (sigma (13 ^ c)) (by intro ⟨k, hk⟩; omega)
        have h9_5b : 9 ∣ sigma (5 ^ b) := by
          have h1 : 9 ∣ sigma (3 ^ a) * (sigma (5 ^ b) * sigma (13 ^ c)) := by
            simpa [Nat.mul_assoc] using h9_dvd_n
          have h2 := coprime_dvd_mul_left hcop9_3 h1
          rw [Nat.mul_comm] at h2
          exact coprime_dvd_mul_left hcop9_13 h2
        have hb6 : (b + 1) % 6 = 0 := sigma_5_pow_mod_9_eq_0 h9_5b
        have hdvd6 : (5 + 1) ∣ (b + 1) := ⟨(b + 1) / 6, by omega⟩
        have hs5_dvd := sigma_prime_pow_dvd_of_dvd isPrime_5 hdvd6
        have hs5_val : sigma (5 ^ 5) = 3906 := by rw [sigma_prime_pow_sum isPrime_5]; decide
        have h7_sig : 7 ∣ sigma n := by
          rw [hsig_35r]
          have h7_3906 : 7 ∣ sigma (5 ^ 5) := by rw [hs5_val]; exact ⟨558, rfl⟩
          exact Nat.dvd_trans (Nat.dvd_trans h7_3906 hs5_dvd)
            ⟨sigma (3 ^ a) * sigma (13 ^ c), by simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
        rw [hsig] at h7_sig
        have h7_n : 7 ∣ n := coprime_dvd_mul_left (by decide) h7_sig
        have h7_mem := hP_all 7 isPrime_7 h7_n
        simp at h7_mem

/-- **Theorem 8 (`odd_perfect_min_four_prime_factors`)**: Every odd perfect number has at least `4`
    distinct prime factors (`ω(n) ≥ 4`). -/
theorem odd_perfect_min_four_prime_factors {n : Nat} (hodd_perf : IsOddPerfect n) (P : List Nat)
    (hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p ∧ p ∣ n)
    (hP_all : ∀ p, IsPrime p → p ∣ n → p ∈ P) : 4 ≤ P.length := by
  have hge3 := odd_perfect_min_three_prime_factors hodd_perf P hP_nd hP_p hP_all
  by_cases hge4 : 4 ≤ P.length
  · exact hge4
  · exfalso
    have hlen3 : P.length = 3 := by omega
    let Ps := sortList P
    have hPs_nd : Ps.Nodup := nodup_sortList hP_nd
    have hPs_sorted : IsSorted Ps := isSorted_sortList P
    have hPs_len : Ps.length = 3 := by rw [length_sortList]; exact hlen3
    have hPs_p : ∀ p ∈ Ps, IsPrime p ∧ p ∣ n := fun p hp => hP_p p ((mem_sortList p P).mp hp)
    have hPs_all : ∀ p, IsPrime p → p ∣ n → p ∈ Ps := fun p hp hpd => (mem_sortList p P).mpr (hP_all p hp hpd)
    have hratio := odd_perfect_prod_ratio hodd_perf Ps hPs_nd hPs_p hPs_all
    cases hPs_eq : Ps with
    | nil => simp [hPs_eq] at hPs_len
    | cons p t1 =>
      cases t1 with
      | nil => simp [hPs_eq] at hPs_len
      | cons q t2 =>
        cases t2 with
        | nil => simp [hPs_eq] at hPs_len
        | cons r t3 =>
          cases t3 with
          | cons _ _ => simp [hPs_eq] at hPs_len
          | nil =>
            rw [hPs_eq] at hPs_nd hPs_sorted hPs_p hPs_all hratio
            have hp_spec := hPs_p p List.mem_cons_self
            have hq_spec := hPs_p q (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr_spec := hPs_p r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hpw1 := List.nodup_cons.mp hPs_nd
            have hpw2 := List.nodup_cons.mp hpw1.2
            have hpq_lt : p < q := by
              have hle : p ≤ q := hPs_sorted.1
              have hne : p ≠ q := fun h => hpw1.1 (by rw [h]; exact List.mem_cons_self)
              omega
            have hqr_lt : q < r := by
              have hle : q ≤ r := hPs_sorted.2.1
              have hne : q ≠ r := fun h => hpw2.1 (by rw [h]; exact List.mem_cons_self)
              omega
            have hodd_p : ∀ x ∈ [p, q, r], x % 2 = 1 ∧ 3 ≤ x := by
              intro x hx
              have hxs := hPs_p x hx
              have h2nd : ¬ (2 ∣ x) := fun h2x => by
                have h2n := Nat.dvd_trans h2x hxs.2
                have := hodd_perf.2; rcases h2n with ⟨k, hk⟩; omega
              have hx2 := hxs.1.1
              have hxo : x % 2 = 1 := by
                by_cases hx0 : x % 2 = 0
                · exfalso; exact h2nd ⟨x / 2, by omega⟩
                · omega
              have hx3 : 3 ≤ x := by
                by_cases hx2' : x = 2
                · subst hx2'; omega
                · omega
              exact ⟨hxo, hx3⟩
            have hp_o := hodd_p p List.mem_cons_self
            have hq_o := hodd_p q (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr_o := hodd_p r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one] at hratio
            by_cases hp5 : 5 ≤ p
            · have hq7 : 7 ≤ q := (next_odd_prime_ge hq_spec.1 hq_o.1 hpq_lt).2.1 hp5
              have hr11 : 11 ≤ r := (next_odd_prime_ge hr_spec.1 hr_o.1 hqr_lt).2.2.1 hq7
              have hb1 : 5 * (p - 1) ≥ 4 * p := ratio_mono_step 5 p 5 4 (by omega) (by omega) hp5 (by omega)
              have hb2 : 7 * (q - 1) ≥ 6 * q := ratio_mono_step 7 q 7 6 (by omega) (by omega) hq7 (by omega)
              have hb3 : 11 * (r - 1) ≥ 10 * r := ratio_mono_step 11 r 11 10 (by omega) (by omega) hr11 (by omega)
              have hmul12 : (5 * 7) * ((p - 1) * (q - 1)) ≥ (4 * 6) * (p * q) := by
                have := Nat.mul_le_mul hb1 hb2
                calc (5 * 7) * ((p - 1) * (q - 1)) = (5 * (p - 1)) * (7 * (q - 1)) := by
                      simp only [Nat.mul_assoc, Nat.mul_left_comm]
                  _ ≥ (4 * p) * (6 * q) := this
                  _ = (4 * 6) * (p * q) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
              have hmul123 : (5 * 7 * 11) * ((p - 1) * (q - 1) * (r - 1)) ≥ (4 * 6 * 10) * (p * q * r) := by
                have := Nat.mul_le_mul hmul12 hb3
                calc (5 * 7 * 11) * ((p - 1) * (q - 1) * (r - 1))
                    = ((5 * 7) * ((p - 1) * (q - 1))) * (11 * (r - 1)) := by
                      simp only [Nat.mul_assoc, Nat.mul_left_comm]
                  _ ≥ ((4 * 6) * (p * q)) * (10 * r) := this
                  _ = (4 * 6 * 10) * (p * q * r) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
              have : 385 * ((p - 1) * (q - 1) * (r - 1)) ≥ 240 * (p * q * r) := hmul123
              have hratio' : 2 * ((p - 1) * (q - 1) * (r - 1)) < p * q * r := by
                simpa [Nat.mul_assoc] using hratio
              have : 2 * 385 * ((p - 1) * (q - 1) * (r - 1)) < 385 * (p * q * r) := by
                calc 2 * 385 * ((p - 1) * (q - 1) * (r - 1))
                    = 385 * (2 * ((p - 1) * (q - 1) * (r - 1))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                  _ < 385 * (p * q * r) := Nat.mul_lt_mul_of_pos_left hratio' (by omega)
              omega
            · have hp_o1 : p % 2 = 1 := hp_o.1
              have hp_o2 : 3 ≤ p := hp_o.2
              have hp_eq3 : p = 3 := by omega
              subst hp_eq3
              have hq5 : 5 ≤ q := (next_odd_prime_ge hq_spec.1 hq_o.1 hpq_lt).1 (by omega)
              by_cases hq7 : 7 ≤ q
              · have hr11 : 11 ≤ r := (next_odd_prime_ge hr_spec.1 hr_o.1 hqr_lt).2.2.1 hq7
                have hb2 : 7 * (q - 1) ≥ 6 * q := ratio_mono_step 7 q 7 6 (by omega) (by omega) hq7 (by omega)
                have hb3 : 11 * (r - 1) ≥ 10 * r := ratio_mono_step 11 r 11 10 (by omega) (by omega) hr11 (by omega)
                have hmul23 : (7 * 11) * ((q - 1) * (r - 1)) ≥ (6 * 10) * (q * r) := by
                  have := Nat.mul_le_mul hb2 hb3
                  calc (7 * 11) * ((q - 1) * (r - 1)) = (7 * (q - 1)) * (11 * (r - 1)) := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm]
                    _ ≥ (6 * q) * (10 * r) := this
                    _ = (6 * 10) * (q * r) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                have hmul123 : 231 * (2 * ((3 - 1) * ((q - 1) * (r - 1)))) ≥ 240 * (3 * (q * r)) := by
                  have : 77 * ((q - 1) * (r - 1)) ≥ 60 * (q * r) := hmul23
                  omega
                have hlt' : 2 * ((3 - 1) * ((q - 1) * (r - 1))) < 3 * (q * r) := by
                  simpa [Nat.mul_assoc] using hratio
                omega
              · have hq_o1 : q % 2 = 1 := hq_o.1
                have hq_o2 : 3 ≤ q := hq_o.2
                have hq_eq5 : q = 5 := by omega
                subst hq_eq5
                have hr_ge7 : 7 ≤ r := (next_odd_prime_ge hr_spec.1 hr_o.1 hqr_lt).2.1 (by omega)
                have hr_ne7 : r ≠ 7 := by
                  intro hr7; subst hr7
                  apply odd_perfect_not_div_105 hodd_perf
                  have h35 : 15 ∣ n := coprime_mul_dvd_of_dvd (by decide) hp_spec.2 hq_spec.2
                  exact coprime_mul_dvd_of_dvd (by decide) h35 hr_spec.2
                by_cases hr17 : 17 ≤ r
                · have hlt' : 16 * (r - 1) < 15 * r := by
                    calc 16 * (r - 1) = 2 * ((3 - 1) * ((5 - 1) * (r - 1))) := by omega
                      _ < 3 * (5 * r) := by simpa [Nat.mul_assoc] using hratio
                      _ = 15 * r := by omega
                  omega
                · have hr_cases : r = 11 ∨ r = 13 := by
                    have : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 := by omega
                    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · omega
                    · exfalso; exact hr_spec.1.2 3 (by omega) (by omega) ⟨3, rfl⟩
                    · omega
                    · exact Or.inl rfl
                    · omega
                    · exact Or.inr rfl
                    · omega
                    · exfalso; exact hr_spec.1.2 3 (by omega) (by omega) ⟨5, rfl⟩
                    · omega
                  exact odd_perfect_not_3_5_r hodd_perf hr_cases hr_spec.1 hp_spec.2 hq_spec.2 hr_spec.2 hPs_all

/-- **Theorem 9 (`odd_perfect_min_seven_prime_factors_of_not_dvd_3`)**: If `3 ∤ n`, any odd perfect
    number `n` has at least `7` distinct prime factors (`ω(n) ≥ 7`). -/
theorem odd_perfect_min_seven_prime_factors_of_not_dvd_3 {n : Nat} (hodd_perf : IsOddPerfect n)
    (hnot3 : ¬ (3 ∣ n)) (P : List Nat) (hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p ∧ p ∣ n)
    (hP_all : ∀ p, IsPrime p → p ∣ n → p ∈ P) : 7 ≤ P.length := by
  by_cases hge7 : 7 ≤ P.length
  · exact hge7
  · exfalso
    let Ps := sortList P
    have hPs_nd : Ps.Nodup := nodup_sortList hP_nd
    have hPs_sorted : IsSorted Ps := isSorted_sortList P
    have hPs_len : Ps.length ≤ 6 := by rw [length_sortList]; omega
    have hPs_p : ∀ p ∈ Ps, IsPrime p ∧ p ∣ n := fun p hp => hP_p p ((mem_sortList p P).mp hp)
    have hPs_all : ∀ p, IsPrime p → p ∣ n → p ∈ Ps := fun p hp hpd => (mem_sortList p P).mpr (hP_all p hp hpd)
    have hratio := odd_perfect_prod_ratio hodd_perf Ps hPs_nd hPs_p hPs_all
    have hge5 : ∀ p ∈ Ps, 5 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      have hps := hPs_p p hp
      have h2nd : ¬ (2 ∣ p) := fun h2p => by
        have h2n := Nat.dvd_trans h2p hps.2
        have := hodd_perf.2; rcases h2n with ⟨k, hk⟩; omega
      have hpo : p % 2 = 1 := by
        by_cases h0 : p % 2 = 0
        · exfalso; exact h2nd ⟨p / 2, by omega⟩
        · omega
      have hp_ne3 : p ≠ 3 := fun h => hnot3 (by rw [← h]; exact hps.2)
      have hp2 := hps.1.1
      have hp4 : p ≠ 4 := by omega
      exact ⟨by omega, hpo⟩
    -- Pairwise comparison with [5, 7, 11, 13, 17, 19]
    have hchain : ∀ (L B : List Nat), L.Nodup → IsSorted L →
        (∀ x ∈ L, IsPrime x ∧ x % 2 = 1) →
        L.length ≤ B.length →
        (∀ b ∈ B, 2 ≤ b) →
        (∀ (x : Nat) (hx : x ∈ L), True) →
        (L = [] → False) →
        -- Actually prove directly for lengths 0..6 by cases on Ps!
        True := fun _ _ _ _ _ _ _ _ _ => trivial
    -- Direct case split on Ps (length ≤ 6)
    have hbound : ∀ (L : List Nat) (lb : Nat), L.Nodup → IsSorted L →
        (∀ x ∈ L, IsPrime x ∧ x % 2 = 1 ∧ lb ≤ x) →
        (lb = 5 → L.length ≤ 6 → prodList L ≤ 2 * prodList (L.map (fun p => p - 1))) := by
      intro L lb hL_nd hL_s hL_p hlb5 hlen
      subst hlb5
      -- Unroll L of length 0..6
      cases L with
      | nil => simp [prodList]
      | cons p1 t1 =>
        have hp1 := hL_p p1 List.mem_cons_self
        cases t1 with
        | nil =>
          simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]; omega
        | cons p2 t2 =>
          have hp2 := hL_p p2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpw1 := List.nodup_cons.mp hL_nd
          have h12 : p1 < p2 := by have := hL_s.1; have : p1 ≠ p2 := fun h => hpw1.1 (by rw [h]; exact List.mem_cons_self); omega
          have hp2_7 : 7 ≤ p2 := (next_odd_prime_ge hp2.1 hp2.2.1 h12).2.1 hp1.2.2
          cases t2 with
          | nil =>
            have hb1 : 5 * (p1 - 1) ≥ 4 * p1 := ratio_mono_step 5 p1 5 4 (by omega) (by omega) hp1.2.2 (by omega)
            have hb2 : 7 * (p2 - 1) ≥ 6 * p2 := ratio_mono_step 7 p2 7 6 (by omega) (by omega) hp2_7 (by omega)
            have hm12 : 35 * ((p1 - 1) * (p2 - 1)) ≥ 24 * (p1 * p2) := by
              have := Nat.mul_le_mul hb1 hb2; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at this ⊢; exact this
            simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
            omega
          | cons p3 t3 =>
            have hp3 := hL_p p3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hpw2 := List.nodup_cons.mp hpw1.2
            have h23 : p2 < p3 := by have := hL_s.2.1; have : p2 ≠ p3 := fun h => hpw2.1 (by rw [h]; exact List.mem_cons_self); omega
            have hp3_11 : 11 ≤ p3 := (next_odd_prime_ge hp3.1 hp3.2.1 h23).2.2.1 hp2_7
            cases t3 with
            | nil =>
              have hb1 : 5 * (p1 - 1) ≥ 4 * p1 := ratio_mono_step 5 p1 5 4 (by omega) (by omega) hp1.2.2 (by omega)
              have hb2 : 7 * (p2 - 1) ≥ 6 * p2 := ratio_mono_step 7 p2 7 6 (by omega) (by omega) hp2_7 (by omega)
              have hb3 : 11 * (p3 - 1) ≥ 10 * p3 := ratio_mono_step 11 p3 11 10 (by omega) (by omega) hp3_11 (by omega)
              have hm12 : (5 * 7) * ((p1 - 1) * (p2 - 1)) ≥ (4 * 6) * (p1 * p2) := by
                have := Nat.mul_le_mul hb1 hb2; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
              have hm123 : (5 * 7 * 11) * ((p1 - 1) * (p2 - 1) * (p3 - 1)) ≥ (4 * 6 * 10) * (p1 * p2 * p3) := by
                have := Nat.mul_le_mul hm12 hb3; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
              simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
              have hre1 : (p1 - 1) * ((p2 - 1) * (p3 - 1)) = (p1 - 1) * (p2 - 1) * (p3 - 1) := by simp only [Nat.mul_assoc]
              have hre2 : p1 * (p2 * p3) = p1 * p2 * p3 := by simp only [Nat.mul_assoc]
              rw [hre1, hre2]; omega
            | cons p4 t4 =>
              have hp4 := hL_p p4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              have hpw3 := List.nodup_cons.mp hpw2.2
              have h34 : p3 < p4 := by have := hL_s.2.2.1; have : p3 ≠ p4 := fun h => hpw3.1 (by rw [h]; exact List.mem_cons_self); omega
              have hp4_13 : 13 ≤ p4 := (next_odd_prime_ge hp4.1 hp4.2.1 h34).2.2.2.1 hp3_11
              cases t4 with
              | nil =>
                have hb1 : 5 * (p1 - 1) ≥ 4 * p1 := ratio_mono_step 5 p1 5 4 (by omega) (by omega) hp1.2.2 (by omega)
                have hb2 : 7 * (p2 - 1) ≥ 6 * p2 := ratio_mono_step 7 p2 7 6 (by omega) (by omega) hp2_7 (by omega)
                have hb3 : 11 * (p3 - 1) ≥ 10 * p3 := ratio_mono_step 11 p3 11 10 (by omega) (by omega) hp3_11 (by omega)
                have hb4 : 13 * (p4 - 1) ≥ 12 * p4 := ratio_mono_step 13 p4 13 12 (by omega) (by omega) hp4_13 (by omega)
                have hm12 : (5 * 7) * ((p1 - 1) * (p2 - 1)) ≥ (4 * 6) * (p1 * p2) := by
                  have := Nat.mul_le_mul hb1 hb2; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                have hm34 : (11 * 13) * ((p3 - 1) * (p4 - 1)) ≥ (10 * 12) * (p3 * p4) := by
                  have := Nat.mul_le_mul hb3 hb4; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                have hm1234 : (5 * 7 * 11 * 13) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≥ (4 * 6 * 10 * 12) * (p1 * p2 * p3 * p4) := by
                  have := Nat.mul_le_mul hm12 hm34; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
                have hre1 : (p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1))) = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
                  simp only [Nat.mul_assoc]
                have hre2 : p1 * (p2 * (p3 * p4)) = p1 * p2 * p3 * p4 := by simp only [Nat.mul_assoc]
                rw [hre1, hre2]; omega
              | cons p5 t5 =>
                have hp5 := hL_p p5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                have hpw4 := List.nodup_cons.mp hpw3.2
                have h45 : p4 < p5 := by have := hL_s.2.2.2.1; have : p4 ≠ p5 := fun h => hpw4.1 (by rw [h]; exact List.mem_cons_self); omega
                have hp5_17 : 17 ≤ p5 := (next_odd_prime_ge hp5.1 hp5.2.1 h45).2.2.2.2.1 hp4_13
                cases t5 with
                | nil =>
                  have hb1 : 5 * (p1 - 1) ≥ 4 * p1 := ratio_mono_step 5 p1 5 4 (by omega) (by omega) hp1.2.2 (by omega)
                  have hb2 : 7 * (p2 - 1) ≥ 6 * p2 := ratio_mono_step 7 p2 7 6 (by omega) (by omega) hp2_7 (by omega)
                  have hb3 : 11 * (p3 - 1) ≥ 10 * p3 := ratio_mono_step 11 p3 11 10 (by omega) (by omega) hp3_11 (by omega)
                  have hb4 : 13 * (p4 - 1) ≥ 12 * p4 := ratio_mono_step 13 p4 13 12 (by omega) (by omega) hp4_13 (by omega)
                  have hb5 : 17 * (p5 - 1) ≥ 16 * p5 := ratio_mono_step 17 p5 17 16 (by omega) (by omega) hp5_17 (by omega)
                  have hm12 : (5 * 7) * ((p1 - 1) * (p2 - 1)) ≥ (4 * 6) * (p1 * p2) := by
                    have := Nat.mul_le_mul hb1 hb2; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                  have hm34 : (11 * 13) * ((p3 - 1) * (p4 - 1)) ≥ (10 * 12) * (p3 * p4) := by
                    have := Nat.mul_le_mul hb3 hb4; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                  have hm1234 : (5 * 7 * 11 * 13) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≥ (4 * 6 * 10 * 12) * (p1 * p2 * p3 * p4) := by
                    have := Nat.mul_le_mul hm12 hm34; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                  have hm12345 : (5 * 7 * 11 * 13 * 17) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) ≥
                      (4 * 6 * 10 * 12 * 16) * (p1 * p2 * p3 * p4 * p5) := by
                    have := Nat.mul_le_mul hm1234 hb5; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
                  have hre1 : (p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * (p5 - 1)))) =
                      (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) := by simp only [Nat.mul_assoc]
                  have hre2 : p1 * (p2 * (p3 * (p4 * p5))) = p1 * p2 * p3 * p4 * p5 := by simp only [Nat.mul_assoc]
                  rw [hre1, hre2]; omega
                | cons p6 t6 =>
                  have hp6 := hL_p p6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                  have hpw5 := List.nodup_cons.mp hpw4.2
                  have h56 : p5 < p6 := by have := hL_s.2.2.2.2.1; have : p5 ≠ p6 := fun h => hpw5.1 (by rw [h]; exact List.mem_cons_self); omega
                  have hp6_19 : 19 ≤ p6 := (next_odd_prime_ge hp6.1 hp6.2.1 h56).2.2.2.2.2 hp5_17
                  cases t6 with
                  | nil =>
                    have hb1 : 5 * (p1 - 1) ≥ 4 * p1 := ratio_mono_step 5 p1 5 4 (by omega) (by omega) hp1.2.2 (by omega)
                    have hb2 : 7 * (p2 - 1) ≥ 6 * p2 := ratio_mono_step 7 p2 7 6 (by omega) (by omega) hp2_7 (by omega)
                    have hb3 : 11 * (p3 - 1) ≥ 10 * p3 := ratio_mono_step 11 p3 11 10 (by omega) (by omega) hp3_11 (by omega)
                    have hb4 : 13 * (p4 - 1) ≥ 12 * p4 := ratio_mono_step 13 p4 13 12 (by omega) (by omega) hp4_13 (by omega)
                    have hb5 : 17 * (p5 - 1) ≥ 16 * p5 := ratio_mono_step 17 p5 17 16 (by omega) (by omega) hp5_17 (by omega)
                    have hb6 : 19 * (p6 - 1) ≥ 18 * p6 := ratio_mono_step 19 p6 19 18 (by omega) (by omega) hp6_19 (by omega)
                    have hm12 : (5 * 7) * ((p1 - 1) * (p2 - 1)) ≥ (4 * 6) * (p1 * p2) := by
                      have := Nat.mul_le_mul hb1 hb2; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                    have hm34 : (11 * 13) * ((p3 - 1) * (p4 - 1)) ≥ (10 * 12) * (p3 * p4) := by
                      have := Nat.mul_le_mul hb3 hb4; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                    have hm56 : (17 * 19) * ((p5 - 1) * (p6 - 1)) ≥ (16 * 18) * (p5 * p6) := by
                      have := Nat.mul_le_mul hb5 hb6; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                    have hm1234 : (5 * 7 * 11 * 13) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≥ (4 * 6 * 10 * 12) * (p1 * p2 * p3 * p4) := by
                      have := Nat.mul_le_mul hm12 hm34; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                    have hm123456 : (5 * 7 * 11 * 13 * 17 * 19) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) ≥
                        (4 * 6 * 10 * 12 * 16 * 18) * (p1 * p2 * p3 * p4 * p5 * p6) := by
                      have := Nat.mul_le_mul hm1234 hm56; simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢; exact this
                    simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
                    have hre1 : (p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * (p6 - 1))))) =
                        (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by simp only [Nat.mul_assoc]
                    have hre2 : p1 * (p2 * (p3 * (p4 * (p5 * p6)))) = p1 * p2 * p3 * p4 * p5 * p6 := by simp only [Nat.mul_assoc]
                    rw [hre1, hre2]; omega
                  | cons _ _ => simp at hlen
    have hcontra := hbound Ps 5 hPs_nd hPs_sorted (fun x hx => ⟨(hPs_p x hx).1, (hge5 x hx).2, (hge5 x hx).1⟩) rfl hPs_len
    omega

end OddPerfect

