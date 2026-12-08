import FrontierMath.FiniteFieldChar

/-!
# Lehmer's Totient Problem (OPEN, 1932)

Lehmer's Totient Problem (1932) asks whether there exists any composite natural number `n`
such that Euler's totient function `φ(n)` divides `n - 1`. While `φ(p) = p - 1` trivially
divides `p - 1` for every prime `p`, no composite solution is known and the problem remains **OPEN**.

This module formalizes in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

1. **Part 1 — Euler's Totient Function & CRT Multiplicativity from Scratch**:
   - `totient_prime`: `φ(p) = p - 1` for prime `p`.
   - `totient_prime_pow`: `φ(p^k) = p^(k-1) * (p - 1)` for prime `p` and `k ≥ 1`.
   - `totient_mul_coprime`: `φ(a * b) = φ(a) * φ(b)` when `gcd(a, b) = 1`, proved via CRT
     and `FiniteFieldChar.extGcd_spec`.
2. **Part 2 — Structural Counterexample Reductions**:
   - `lehmer_counterexample_squarefree`: any counterexample is squarefree (`¬(p² ∣ n)`).
   - `lehmer_counterexample_odd`: any composite counterexample is odd (`n % 2 = 1`).
   - `lehmer_counterexample_carmichael`: `(p - 1) ∣ (n - 1)` for all prime `p ∣ n`.
   - `lehmer_no_congruent_one_mod_p` (Lehmer, 1932): `¬(p ∣ (q - 1))` for all primes `p, q ∣ n`.
3. **Part 3 — Prime-Factor Obstructions (`ω(n) ≥ 4` and `ω(n) ≥ 7` when `3 ∤ n`)**:
   - `lehmer_min_four_prime_factors`: no composite counterexample has `≤ 3` prime factors (`ω(n) ≥ 4`).
   - `lehmer_min_seven_prime_factors_of_not_dvd_3`: if `3 ∤ n`, any composite counterexample
     has at least `7` distinct prime factors (`ω(n) ≥ 7`).
-/

namespace LehmerTotient

open FiniteFieldChar

/-- Euler's totient function `φ(n)` defined directly as the number of `k < n` coprime to `n`. -/
def totient (n : Nat) : Nat :=
  ((List.range n).filter (fun k => decide (Nat.gcd k n = 1))).length

/-- Lehmer's totient property: `φ(n) ∣ (n - 1)`. -/
def LehmerProp (n : Nat) : Prop :=
  totient n ∣ n - 1

/-- Composite natural numbers (`n ≥ 2` and not prime). -/
def IsComposite (n : Nat) : Prop :=
  2 ≤ n ∧ ¬ IsPrime n

/-! ## Helper Divisibility, GCD & Prime Factor Lemmas -/

private theorem nodup_filter_lehmer {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases ha : p a
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_lehmer p h.2⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter_lehmer p h.2

private theorem filter_length_add_not_lehmer {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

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

private theorem prime_dvd_pow {p a : Nat} (hp : IsPrime p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0, hdvd => by
    simp only [Nat.pow_zero] at hdvd
    have : 2 ≤ p := hp.1
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  | k + 1, hdvd => by
    rw [Nat.pow_succ] at hdvd
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · exact prime_dvd_pow hp k h1
    · exact h2

private theorem gcd_mod_eq (x a : Nat) : Nat.gcd (x % a) a = Nat.gcd x a := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 := Nat.div_add_mod x a
    have hda : Nat.gcd (x % a) a ∣ a := Nat.gcd_dvd_right _ _
    have hdm : Nat.gcd (x % a) a ∣ x % a := Nat.gcd_dvd_left _ _
    conv => rhs; rw [← h1]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hda _) hdm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 := Nat.div_add_mod x a
    have hda : Nat.gcd x a ∣ a := Nat.gcd_dvd_right _ _
    have hdx : Nat.gcd x a ∣ x := Nat.gcd_dvd_left _ _
    rcases hdx with ⟨q1, hq1⟩
    rcases hda with ⟨q2, hq2⟩
    have hsub : x % a = Nat.gcd x a * (q1 - q2 * (x / a)) := by
      rw [Nat.mul_sub]
      have : Nat.gcd x a * (q2 * (x / a)) = a * (x / a) := by rw [← Nat.mul_assoc, ← hq2]
      omega
    exact ⟨q1 - q2 * (x / a), hsub⟩

private theorem coprime_mul_iff (x a b : Nat) :
    Nat.gcd x (a * b) = 1 ↔ Nat.gcd x a = 1 ∧ Nat.gcd x b = 1 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_one_of_dvd_one
      rw [← h]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) b)
    · apply Nat.eq_one_of_dvd_one
      rw [← h]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) a)
  · rintro ⟨ha, hb⟩
    by_cases h1 : Nat.gcd x (a * b) = 1
    · exact h1
    · exfalso
      have hpos : 0 < Nat.gcd x (a * b) := by
        by_cases hz : Nat.gcd x (a * b) = 0
        · rw [Nat.gcd_eq_zero_iff] at hz
          rcases hz with ⟨hx0, hab0⟩
          rw [hx0] at ha hb
          rcases Nat.mul_eq_zero.mp hab0 with rfl | rfl <;> simp at ha hb
        · omega
      have hge2 : 2 ≤ Nat.gcd x (a * b) := by omega
      rcases exists_prime_factor hge2 with ⟨q, hqp, hqd⟩
      have hqx : q ∣ x := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hqab : q ∣ a * b := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
      rcases prime_dvd_mul hqp hqab with hqa | hqb
      · have : q ∣ 1 := ha ▸ Nat.dvd_gcd hqx hqa
        have : q ≤ 1 := Nat.le_of_dvd (by omega) this
        have := hqp.1; omega
      · have : q ∣ 1 := hb ▸ Nat.dvd_gcd hqx hqb
        have : q ≤ 1 := Nat.le_of_dvd (by omega) this
        have := hqp.1; omega

/-! ## Part 1: Euler's Totient Function & CRT Multiplicativity -/

/-- **Theorem 1 (Totient of a Prime)**: `φ(p) = p - 1` for every prime `p`. -/
theorem totient_prime {p : Nat} (hp : IsPrime p) : totient p = p - 1 := by
  unfold totient
  have hp2 : 2 ≤ p := hp.1
  have hfilter : (List.range p).filter (fun k => decide (Nat.gcd k p = 1)) =
      (List.range (p - 1)).map (· + 1) := by
    have hrange : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro i _ _
        cases i with
        | zero => simp
        | succ i' => simp [List.getElem_range]
    rw [hrange, List.filter_cons]
    have h0 : decide (Nat.gcd 0 p = 1) = false := by
      simp [Nat.gcd_zero_left]
      omega
    rw [h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.filter_eq_self.mpr
    intro k hk
    rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
    have hi_lt : i < p - 1 := List.mem_range.mp hi
    apply decide_eq_true
    by_cases hg : Nat.gcd (i + 1) p = 1
    · exact hg
    · exfalso
      have hpos : 0 < Nat.gcd (i + 1) p := Nat.gcd_pos_of_pos_left p (by omega)
      have hge2 : 2 ≤ Nat.gcd (i + 1) p := by omega
      have hd_p : Nat.gcd (i + 1) p ∣ p := Nat.gcd_dvd_right _ _
      have hd_i : Nat.gcd (i + 1) p ∣ i + 1 := Nat.gcd_dvd_left _ _
      have hd_le : Nat.gcd (i + 1) p ≤ i + 1 := Nat.le_of_dvd (by omega) hd_i
      exact hp.2 (Nat.gcd (i + 1) p) hge2 (by omega) hd_p
  rw [hfilter, List.length_map, List.length_range]

/-- **Theorem 2 (Totient of a Prime Power)**: `φ(p^k) = p^(k-1) * (p - 1)` for prime `p` and `k ≥ 1`. -/
theorem totient_prime_pow {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by
    calc p ^ k = p ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = p ^ (k - 1) * p := Nat.pow_succ p (k - 1)
  have hiff : ∀ x : Nat, Nat.gcd x (p ^ k) = 1 ↔ ¬ (p ∣ x) := by
    intro x
    constructor
    · intro hg hpx
      have hppk : p ∣ p ^ k := ⟨p ^ (k - 1), by rw [hpk_eq, Nat.mul_comm]⟩
      have : p ∣ 1 := hg ▸ Nat.dvd_gcd hpx hppk
      have : p ≤ 1 := Nat.le_of_dvd (by omega) this
      omega
    · intro hnpx
      by_cases hg1 : Nat.gcd x (p ^ k) = 1
      · exact hg1
      · exfalso
        have hpos : 0 < Nat.gcd x (p ^ k) :=
          Nat.gcd_pos_of_pos_right x (Nat.pow_pos (by omega : 0 < p))
        have hge2 : 2 ≤ Nat.gcd x (p ^ k) := by omega
        rcases exists_prime_factor hge2 with ⟨q, hqp, hqd⟩
        have hqx : q ∣ x := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hqpk : q ∣ p ^ k := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
        have hqp_dvd : q ∣ p := prime_dvd_pow hqp k hqpk
        have hq_eq : q = p := by
          by_cases hne : q = p
          · exact hne
          · exfalso
            have hq_le : q ≤ p := Nat.le_of_dvd (by omega) hqp_dvd
            have hq2 := hqp.1
            exact hp.2 q hq2 (by omega) hqp_dvd
        subst hq_eq
        exact hnpx hqx
  have hsplit := filter_length_add_not_lehmer (fun x => decide (Nat.gcd x (p ^ k) = 1)) (List.range (p ^ k))
  rw [List.length_range] at hsplit
  let M := (List.range (p ^ (k - 1))).map (fun j => p * j)
  have hM_nd : M.Nodup := by
    apply nodup_map_inj _ List.nodup_range
    intro j1 _ j2 _ heq
    have : p * j1 = p * j2 := heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) this
  let Fnot := (List.range (p ^ k)).filter (fun x => !decide (Nat.gcd x (p ^ k) = 1))
  have hF_nd : Fnot.Nodup := nodup_filter_lehmer _ List.nodup_range
  have heqv : ∀ x, x ∈ M ↔ x ∈ Fnot := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hj_lt : j < p ^ (k - 1) := List.mem_range.mp hj
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, ?_⟩
      · calc
          p * j < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hj_lt (by omega)
          _ = p ^ k := by rw [Nat.mul_comm, ← hpk_eq]
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hg
        exact (hiff (p * j)).mp hg ⟨j, rfl⟩
    · intro hx
      have hxf := List.mem_filter.mp hx
      have hx_lt : x < p ^ k := List.mem_range.mp hxf.1
      have hnot : ¬ (Nat.gcd x (p ^ k) = 1) := by
        have := hxf.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this
      have hpx : p ∣ x := by
        apply Classical.byContradiction
        intro hnpx
        exact hnot ((hiff x).mpr hnpx)
      rcases hpx with ⟨j, rfl⟩
      apply List.mem_map.mpr
      refine ⟨j, List.mem_range.mpr ?_, rfl⟩
      rw [hpk_eq, Nat.mul_comm (p ^ (k - 1)) p] at hx_lt
      exact Nat.lt_of_mul_lt_mul_left hx_lt
  have hlen_eq : M.length = Fnot.length := by
    have h1 := length_le_of_nodup_subset hM_nd (fun x hx => (heqv x).mp hx)
    have h2 := length_le_of_nodup_subset hF_nd (fun x hx => (heqv x).mpr hx)
    omega
  have hF_len : Fnot.length = p ^ (k - 1) := by
    rw [← hlen_eq]
    simp [M]
  change totient (p ^ k) + Fnot.length = p ^ k at hsplit
  rw [hF_len] at hsplit
  rw [hpk_eq, Nat.mul_sub, Nat.mul_one]
  rw [hpk_eq] at hsplit
  omega

private theorem nodup_flatMap_disjoint_lehmer {α β : Type} (L : List α) (f : α → List β)
    (hL : L.Nodup) (hf : ∀ x ∈ L, (f x).Nodup)
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hL.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy), ?_⟩
    intro z1 hz1 z2 hz2 heq_z
    subst heq_z
    rcases List.mem_flatMap.mp hz2 with ⟨y, hy, hzy⟩
    have hay : a ≠ y := fun h => hL.1 (h ▸ hy)
    exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem _ hy) hay z1 hz1 hzy

private theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ L, (f x).length = k) :
    (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a List.mem_cons_self, ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **Theorem 3 (CRT Multiplicativity of Euler's Totient)**:
    If `gcd(a, b) = 1` with `1 ≤ a` and `1 ≤ b`, then `φ(a * b) = φ(a) * φ(b)`. -/
theorem totient_mul_coprime {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    totient (a * b) = totient a * totient b := by
  have hbez := extGcd_spec a b
  let res := extGcd a b
  let s := res.1
  let t := res.2.1
  let g := res.2.2
  have hspec : s * (a : Int) + t * (b : Int) = (g : Int) ∧ g ∣ a ∧ g ∣ b := hbez
  have hg1 : g = 1 := by
    have hd : g ∣ Nat.gcd a b := Nat.dvd_gcd hspec.2.1 hspec.2.2
    rw [hcop] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hbez_eq : (a : Int) * s + (b : Int) * t = 1 := by
    rw [Int.mul_comm (a : Int) s, Int.mul_comm (b : Int) t, hspec.1, hg1]; rfl
  let L1 := (List.range (a * b)).filter (fun x => decide (Nat.gcd x (a * b) = 1))
  let La := (List.range a).filter (fun u => decide (Nat.gcd u a = 1))
  let Lb := (List.range b).filter (fun v => decide (Nat.gcd v b = 1))
  let L2 := La.flatMap (fun u => Lb.map (fun v => (u, v)))
  let f : Nat → Nat × Nat := fun x => (x % a, x % b)
  have hL1_nd : L1.Nodup := nodup_filter_lehmer _ List.nodup_range
  have hL1_inj : ∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y := by
    intro x hx y hy heq
    have hx_lt : x < a * b := List.mem_range.mp (List.mem_filter.mp hx).1
    have hy_lt : y < a * b := List.mem_range.mp (List.mem_filter.mp hy).1
    have hxa : x % a = y % a := congrArg Prod.fst heq
    have hxb : x % b = y % b := congrArg Prod.snd heq
    have hab_dvd_int : ((a * b : Nat) : Int) ∣ (x : Int) - (y : Int) := by
      have ha_dvd : (a : Int) ∣ (x : Int) - (y : Int) := by
        have hx_da : (a : Int) * ((x / a : Nat) : Int) + ((x % a : Nat) : Int) = (x : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
        have hy_da : (a : Int) * ((y / a : Nat) : Int) + ((y % a : Nat) : Int) = (y : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
        refine ⟨((x / a : Nat) : Int) - ((y / a : Nat) : Int), ?_⟩
        rw [Int.mul_sub]
        omega
      have hb_dvd : (b : Int) ∣ (x : Int) - (y : Int) := by
        have hx_db : (b : Int) * ((x / b : Nat) : Int) + ((x % b : Nat) : Int) = (x : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
        have hy_db : (b : Int) * ((y / b : Nat) : Int) + ((y % b : Nat) : Int) = (y : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
        refine ⟨((x / b : Nat) : Int) - ((y / b : Nat) : Int), ?_⟩
        rw [Int.mul_sub]
        omega
      rcases ha_dvd with ⟨qa, hqa⟩
      rcases hb_dvd with ⟨qb, hqb⟩
      refine ⟨qb * s + qa * t, ?_⟩
      calc
        (x : Int) - (y : Int) = ((x : Int) - (y : Int)) * 1 := (Int.mul_one _).symm
        _ = ((x : Int) - (y : Int)) * ((a : Int) * s + (b : Int) * t) := by rw [hbez_eq]
        _ = ((x : Int) - (y : Int)) * (a : Int) * s + ((x : Int) - (y : Int)) * (b : Int) * t := by
          rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
        _ = ((b : Int) * qb) * (a : Int) * s + ((a : Int) * qa) * (b : Int) * t := by
          rw [← hqb, ← hqa]
        _ = ((a * b : Nat) : Int) * (qb * s + qa * t) := by
          rw [Int.natCast_mul, Int.mul_add]
          simp only [Int.mul_assoc, Int.mul_left_comm]
    have hdiff_lt : ((x : Int) - (y : Int)).natAbs < a * b := by omega
    have hdiff_dvd : a * b ∣ ((x : Int) - (y : Int)).natAbs :=
      Int.ofNat_dvd_left.mp hab_dvd_int
    have hdiff_0 : ((x : Int) - (y : Int)).natAbs = 0 := by
      by_cases hz : ((x : Int) - (y : Int)).natAbs = 0
      · exact hz
      · exfalso
        have hle := Nat.le_of_dvd (by omega) hdiff_dvd
        omega
    omega
  have hmap_nd : (L1.map f).Nodup := nodup_map_inj f hL1_nd hL1_inj
  have hL2_nd : L2.Nodup := by
    apply nodup_flatMap_disjoint_lehmer La (fun u => Lb.map (fun v => (u, v)))
      (nodup_filter_lehmer _ List.nodup_range)
    · intro u _
      apply nodup_map_inj _ (nodup_filter_lehmer _ List.nodup_range)
      intro v1 _ v2 _ heq
      exact congrArg Prod.snd heq
    · intro u1 _ u2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨v1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨v2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  have heqv : ∀ p, p ∈ L1.map f ↔ p ∈ L2 := by
    intro ⟨u, v⟩
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨x, hx, hfx⟩
      have hx_f := List.mem_filter.mp hx
      have hg_ab : Nat.gcd x (a * b) = 1 := of_decide_eq_true hx_f.2
      have hgs := (coprime_mul_iff x a b).mp hg_ab
      have hu_eq : x % a = u := congrArg Prod.fst hfx
      have hv_eq : x % b = v := congrArg Prod.snd hfx
      subst hu_eq; subst hv_eq
      apply List.mem_flatMap.mpr
      refine ⟨x % a, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ ha), decide_eq_true ?_⟩, ?_⟩
      · rw [gcd_mod_eq]; exact hgs.1
      · apply List.mem_map.mpr
        refine ⟨x % b, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hb), decide_eq_true ?_⟩, rfl⟩
        rw [gcd_mod_eq]; exact hgs.2
    · intro hp
      rcases List.mem_flatMap.mp hp with ⟨u', hu', hp2⟩
      rcases List.mem_map.mp hp2 with ⟨v', hv', heq_uv⟩
      have hu_eq : u' = u := congrArg Prod.fst heq_uv
      have hv_eq : v' = v := congrArg Prod.snd heq_uv
      rw [hu_eq] at hu'
      rw [hv_eq] at hv'
      have hu_f := List.mem_filter.mp hu'
      have hv_f := List.mem_filter.mp hv'
      have hu_lt : u < a := List.mem_range.mp hu_f.1
      have hv_lt : v < b := List.mem_range.mp hv_f.1
      have hgu : Nat.gcd u a = 1 := of_decide_eq_true hu_f.2
      have hgv : Nat.gcd v b = 1 := of_decide_eq_true hv_f.2
      let m_int : Int := ((a * b : Nat) : Int)
      have hm_pos : 0 < m_int := by
        dsimp only [m_int]
        have : 0 < a * b := Nat.mul_pos ha hb
        omega
      let expr_int : Int := (u : Int) * (b : Int) * t + (v : Int) * (a : Int) * s
      let z_int : Int := expr_int % m_int
      have hz_nn : 0 ≤ z_int := Int.emod_nonneg _ (by omega)
      have hz_lt_int : z_int < m_int := Int.emod_lt_of_pos _ hm_pos
      let x := z_int.toNat
      have hx_lt : x < a * b := by
        dsimp only [x, m_int] at hz_nn hz_lt_int ⊢
        omega
      have hx_int : (x : Int) = z_int := Int.toNat_of_nonneg hz_nn
      have hxa : x % a = u := by
        have hdvd_a : (a : Int) ∣ (x : Int) - (u : Int) := by
          have hd1 : (a : Int) ∣ expr_int - z_int := by
            have hq : m_int * (expr_int / m_int) + expr_int % m_int = expr_int := Int.mul_ediv_add_emod expr_int m_int
            have hq' : ((a : Int) * (b : Int)) * (expr_int / m_int) + z_int = expr_int := by
              simpa [m_int, z_int, Int.natCast_mul] using hq
            refine ⟨(b : Int) * (expr_int / m_int), ?_⟩
            have hdiff : expr_int - z_int = ((a : Int) * (b : Int)) * (expr_int / m_int) := by omega
            rw [hdiff, Int.mul_assoc]
          have hd2 : (a : Int) ∣ expr_int - (u : Int) := by
            have hbt : (b : Int) * t = 1 - (a : Int) * s := by omega
            have heq : expr_int - (u : Int) =
                (a : Int) * ((v : Int) * s - (u : Int) * s) := by
              dsimp only [expr_int]
              rw [Int.mul_assoc (u : Int) (b : Int) t, hbt, Int.mul_sub, Int.mul_one, Int.mul_sub]
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              omega
            rw [heq]
            exact ⟨(v : Int) * s - (u : Int) * s, rfl⟩
          rw [hx_int]
          rcases hd1 with ⟨q1, hq1⟩
          rcases hd2 with ⟨q2, hq2⟩
          refine ⟨q2 - q1, ?_⟩
          rw [Int.mul_sub]
          omega
        rcases hdvd_a with ⟨k, hk⟩
        have hx_eq_int : (x : Int) = (a : Int) * k + (u : Int) := by omega
        have hk_nn : 0 ≤ k := by
          by_cases hk0 : k < 0
          · exfalso
            have : (a : Int) * k + (a : Int) = (a : Int) * (k + 1) := by rw [Int.mul_add, Int.mul_one]
            have hle0 : (a : Int) * (k + 1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
          · omega
        have hx_nat : x = a * k.toNat + u := by
          have : (a : Int) * ((k.toNat : Nat) : Int) = (a : Int) * k := by
            congr 1; exact Int.toNat_of_nonneg hk_nn
          omega
        rw [hx_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
      have hxb : x % b = v := by
        have hdvd_b : (b : Int) ∣ (x : Int) - (v : Int) := by
          have hd1 : (b : Int) ∣ expr_int - z_int := by
            have hq : m_int * (expr_int / m_int) + expr_int % m_int = expr_int := Int.mul_ediv_add_emod expr_int m_int
            have hq' : ((a : Int) * (b : Int)) * (expr_int / m_int) + z_int = expr_int := by
              simpa [m_int, z_int, Int.natCast_mul] using hq
            refine ⟨(a : Int) * (expr_int / m_int), ?_⟩
            have hdiff : expr_int - z_int = ((a : Int) * (b : Int)) * (expr_int / m_int) := by omega
            rw [hdiff, Int.mul_assoc, Int.mul_left_comm (a : Int) (b : Int) (expr_int / m_int)]
          have hd2 : (b : Int) ∣ expr_int - (v : Int) := by
            have has : (a : Int) * s = 1 - (b : Int) * t := by omega
            have heq : expr_int - (v : Int) =
                (b : Int) * ((u : Int) * t - (v : Int) * t) := by
              dsimp only [expr_int]
              rw [Int.mul_assoc (v : Int) (a : Int) s, has, Int.mul_sub, Int.mul_one, Int.mul_sub]
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              omega
            rw [heq]
            exact ⟨(u : Int) * t - (v : Int) * t, rfl⟩
          rw [hx_int]
          rcases hd1 with ⟨q1, hq1⟩
          rcases hd2 with ⟨q2, hq2⟩
          refine ⟨q2 - q1, ?_⟩
          rw [Int.mul_sub]
          omega
        rcases hdvd_b with ⟨k, hk⟩
        have hx_eq_int : (x : Int) = (b : Int) * k + (v : Int) := by omega
        have hk_nn : 0 ≤ k := by
          by_cases hk0 : k < 0
          · exfalso
            have hle0 : (b : Int) * (k + 1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            have : (b : Int) * k + (b : Int) = (b : Int) * (k + 1) := by rw [Int.mul_add, Int.mul_one]
            omega
          · omega
        have hx_nat : x = b * k.toNat + v := by
          have : (b : Int) * ((k.toNat : Nat) : Int) = (b : Int) * k := by
            congr 1; exact Int.toNat_of_nonneg hk_nn
          omega
        rw [hx_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
      have hgcd_x : Nat.gcd x (a * b) = 1 := by
        apply (coprime_mul_iff x a b).mpr
        refine ⟨?_, ?_⟩
        · rw [← gcd_mod_eq x a, hxa]; exact hgu
        · rw [← gcd_mod_eq x b, hxb]; exact hgv
      apply List.mem_map.mpr
      refine ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, decide_eq_true hgcd_x⟩, ?_⟩
      simp only [f, hxa, hxb]
  have h1 := length_le_of_nodup_subset hmap_nd (fun p hp => (heqv p).mp hp)
  have h2 := length_le_of_nodup_subset hL2_nd (fun p hp => (heqv p).mpr hp)
  have hlen : (L1.map f).length = L2.length := by omega
  rw [List.length_map] at hlen
  have hL2_len : L2.length = La.length * Lb.length :=
    length_flatMap_const La _ Lb.length (fun _ _ => List.length_map _)
  change totient (a * b) = totient a * totient b
  exact hlen.trans hL2_len

/-! ## Part 2: Structural Counterexample Reductions -/

private theorem split_prime_power_aux {p : Nat} (hp : IsPrime p) :
    ∀ (b n : Nat), n ≤ b → 1 ≤ n → ∃ k m : Nat, n = p ^ k * m ∧ ¬ (p ∣ m)
  | 0, n, hle, hn => by omega
  | b + 1, n, hle, hn => by
    have hp2 : 2 ≤ p := hp.1
    by_cases hpd : p ∣ n
    · rcases hpd with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by
        by_cases hq0 : q = 0
        · subst hq0; simp at hn
        · omega
      have hq_lt : q < p * q := by
        calc
          q = 1 * q := (Nat.one_mul q).symm
          _ < p * q := Nat.mul_lt_mul_of_pos_right hp2 hq1
      rcases split_prime_power_aux hp b q (by omega) hq1 with ⟨k, m, hqm, hnpm⟩
      refine ⟨k + 1, m, ?_, hnpm⟩
      rw [hqm, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · exact ⟨0, n, by simp, hpd⟩

private theorem split_prime_power {n p : Nat} (hn : 1 ≤ n) (hp : IsPrime p) :
    ∃ k m : Nat, n = p ^ k * m ∧ ¬ (p ∣ m) :=
  split_prime_power_aux hp n n (Nat.le_refl n) hn

private theorem coprime_pow_of_not_dvd {p m : Nat} (hp : IsPrime p) (hnpm : ¬ (p ∣ m)) :
    ∀ k : Nat, Nat.gcd (p ^ k) m = 1 := by
  intro k
  by_cases hg1 : Nat.gcd (p ^ k) m = 1
  · exact hg1
  · exfalso
    have hpos : 0 < Nat.gcd (p ^ k) m :=
      Nat.gcd_pos_of_pos_left m (Nat.pow_pos (by have := hp.1; omega : 0 < p))
    have hge2 : 2 ≤ Nat.gcd (p ^ k) m := by omega
    rcases exists_prime_factor hge2 with ⟨q, hqp, hqd⟩
    have hqpk : q ∣ p ^ k := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqm : q ∣ m := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqp_dvd : q ∣ p := prime_dvd_pow hqp k hqpk
    have hq_eq : q = p := by
      by_cases hne : q = p
      · exact hne
      · exfalso
        have hp2 := hp.1
        have hq2 := hqp.1
        have hle := Nat.le_of_dvd (by omega) hqp_dvd
        exact hp.2 q hq2 (by omega) hqp_dvd
    subst hq_eq
    exact hnpm hqm

private theorem totient_dvd_of_prime_dvd {n p : Nat} (hn : 1 ≤ n) (hp : IsPrime p) (hdvd : p ∣ n) :
    (p - 1) ∣ totient n := by
  rcases split_prime_power hn hp with ⟨k, m, hnm, hnpm⟩
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hnm; rw [hnm] at hdvd; exact absurd hdvd hnpm
    · omega
  have hm1 : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp at hnm; omega
    · omega
  have hcop := coprime_pow_of_not_dvd hp hnpm k
  have hmul := totient_mul_coprime (Nat.pow_pos (by have := hp.1; omega)) hm1 hcop
  rw [← hnm, totient_prime_pow hp hk1] at hmul
  rw [hmul]
  exact ⟨p ^ (k - 1) * totient m, by simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩

/-- **Theorem 4 (Squarefree Property)**:
    If `n ≥ 2` satisfies `LehmerProp n` and `p` is prime with `p ∣ n`, then `¬ (p * p ∣ n)`. -/
theorem lehmer_counterexample_squarefree {n p : Nat} (hn : 2 ≤ n) (hl : LehmerProp n)
    (hp : IsPrime p) (hdvd : p ∣ n) : ¬ (p * p ∣ n) := by
  intro hpp
  have hp2 : 2 ≤ p := hp.1
  rcases split_prime_power (by omega : 1 ≤ n) hp with ⟨k, m, hnm, hnpm⟩
  have hk2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hnm
      exact absurd (Nat.dvd_trans ⟨p, rfl⟩ (hnm ▸ hpp)) hnpm
    · by_cases hk1 : k = 1
      · subst hk1; simp only [Nat.pow_one] at hnm
        rcases hpp with ⟨t, ht⟩
        rw [hnm, Nat.mul_assoc] at ht
        have : p * t = m := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) ht.symm
        exact absurd ⟨t, this.symm⟩ hnpm
      · omega
  have hm1 : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp at hnm; omega
    · omega
  have hcop := coprime_pow_of_not_dvd hp hnpm k
  have hmul := totient_mul_coprime (Nat.pow_pos (by omega)) hm1 hcop
  rw [← hnm, totient_prime_pow hp (by omega : 1 ≤ k)] at hmul
  have hp_dvd_pk : p ∣ p ^ (k - 1) := by
    have : p ^ (k - 1) = p ^ (k - 2) * p := by
      rw [← Nat.pow_succ]; congr 1; omega
    exact ⟨p ^ (k - 2), by rw [this, Nat.mul_comm]⟩
  have hp_dvd_tot : p ∣ totient n := by
    rw [hmul]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hp_dvd_pk _) _
  have hp_dvd_n1 : p ∣ n - 1 := Nat.dvd_trans hp_dvd_tot hl
  rcases hdvd with ⟨a, ha⟩
  rcases hp_dvd_n1 with ⟨b, hb⟩
  have hdiff : 1 = p * (a - b) := by
    rw [Nat.mul_sub, ← ha, ← hb]
    omega
  have : p ≤ 1 := Nat.le_of_dvd (by omega) ⟨a - b, hdiff⟩
  omega

/-- **Theorem 5 (Parity of Counterexamples)**:
    Any composite `n` satisfying `LehmerProp n` must be odd (`n % 2 = 1`). -/
theorem lehmer_counterexample_odd {n : Nat} (hcomp : IsComposite n) (hl : LehmerProp n) :
    n % 2 = 1 := by
  by_cases hodd : n % 2 = 1
  · exact hodd
  · exfalso
    have hn2 : 2 ≤ n := hcomp.1
    have h2_dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_prime : IsPrime 2 := ⟨Nat.le_refl 2, fun d _ _ => by omega⟩
    have hsq := lehmer_counterexample_squarefree hn2 hl h2_prime h2_dvd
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
      have hq2 := hq_p.1
      by_cases hqe : q % 2 = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero hqe) (hq_p.2 2 (Nat.le_refl 2) (by omega))
      · omega
    have h2_q1 : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hq1_tot := totient_dvd_of_prime_dvd (by omega) hq_p hq_dvd
    have h2_n1 : 2 ∣ n - 1 := Nat.dvd_trans h2_q1 (Nat.dvd_trans hq1_tot hl)
    rcases h2_dvd with ⟨a, ha⟩
    rcases h2_n1 with ⟨b, hb⟩
    omega

/-- **Theorem 6 (Carmichael / Korselt Condition)**:
    If `n ≥ 2` satisfies `LehmerProp n` and `p` is prime with `p ∣ n`, then `(p - 1) ∣ (n - 1)`. -/
theorem lehmer_counterexample_carmichael {n p : Nat} (hn : 2 ≤ n) (hl : LehmerProp n)
    (hp : IsPrime p) (hdvd : p ∣ n) : (p - 1) ∣ (n - 1) :=
  Nat.dvd_trans (totient_dvd_of_prime_dvd (by omega) hp hdvd) hl

/-- **Theorem 7 (Lehmer's 1932 Criterion)**:
    If `n ≥ 2` satisfies `LehmerProp n` and `p, q` are primes dividing `n`, then `¬ (p ∣ (q - 1))`. -/
theorem lehmer_no_congruent_one_mod_p {n p q : Nat} (hn : 2 ≤ n) (hl : LehmerProp n)
    (hp : IsPrime p) (hq : IsPrime q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ (p ∣ (q - 1)) := by
  intro hpq
  have hp_tot : p ∣ totient n := Nat.dvd_trans hpq (totient_dvd_of_prime_dvd (by omega) hq hqn)
  have hp_n1 : p ∣ n - 1 := Nat.dvd_trans hp_tot hl
  rcases hpn with ⟨a, ha⟩
  rcases hp_n1 with ⟨b, hb⟩
  have hdiff : 1 = p * (a - b) := by
    rw [Nat.mul_sub, ← ha, ← hb]
    omega
  have : p ≤ 1 := Nat.le_of_dvd (by omega) ⟨a - b, hdiff⟩
  have := hp.1
  omega

/-! ## Part 3: Prime-Factor Obstructions (`ω(n) ≥ 4` and `ω(n) ≥ 7` when `3 ∤ n`) -/

private theorem exists_min_prime_factor_aux (n : Nat) (hn : 2 ≤ n) :
    ∀ (rem k : Nat), k + rem = n + 1 → 2 ≤ k →
      (∀ d, 2 ≤ d → d < k → ¬ (d ∣ n)) →
      ∃ p, IsPrime p ∧ p ∣ n ∧ ∀ q, IsPrime q → q ∣ n → p ≤ q
  | 0, k, hsum, hk, hmin => by
    have hnp : IsPrime n := ⟨hn, fun d hd1 hd2 => hmin d hd1 (by omega)⟩
    exact ⟨n, hnp, Nat.dvd_refl n, fun q hq hqn => by
      by_cases hqn' : q < n
      · exact absurd hqn (hmin q hq.1 (by omega))
      · omega⟩
  | rem + 1, k, hsum, hk, hmin => by
    by_cases hkd : k ∣ n
    · have hkp : IsPrime k := ⟨hk, fun d hd1 hd2 hd_k => hmin d hd1 hd2 (Nat.dvd_trans hd_k hkd)⟩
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

private theorem dvd_prodList_of_mem {a : Nat} : ∀ {L : List Nat}, a ∈ L → a ∣ prodList L
  | [], ha => by cases ha
  | x :: xs, ha => by
    simp only [List.mem_cons] at ha
    simp only [prodList]
    rcases ha with rfl | hxs
    · exact Nat.dvd_mul_right a (prodList xs)
    · exact Nat.dvd_mul_left_of_dvd (dvd_prodList_of_mem hxs) x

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
      have hp2 := hp_p.1
      have hnot_pp : ¬ (p * p ∣ n) := hsf p hp_p hp_dvd
      have hnot_p_div : ¬ (p ∣ n / p) := by
        intro hd; apply hnot_pp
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
        calc k = 1 * k := (Nat.one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right hp2 hk1
      have hsf_div : ∀ q, IsPrime q → q ∣ n / p → ¬ (q * q ∣ n / p) := by
        intro q hqp hqd hqq
        exact hsf q hqp (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd))
          (Nat.dvd_trans hqq (Nat.div_dvd_of_dvd hp_dvd))
      rcases exists_sorted_prime_factors_aux m (n / p) (by omega) hdiv_ge_1 hsf_div with
        ⟨P', hP'_p, hP'_pw, hP'_prod⟩
      have hlt_all : ∀ q ∈ P', p < q := by
        intro q hq
        have hqd : q ∣ n / p := by rw [← hP'_prod]; exact dvd_prodList_of_mem hq
        have hle_pq : p ≤ q := hp_min q (hP'_p q hq) (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd hp_dvd))
        have hne_pq : p ≠ q := fun heq => hnot_p_div (heq ▸ hqd)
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
          have : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hpq
          exact hq.2 p hp.1 (by omega) hpq
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (prime_dvd_prodList_mem hp (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hpqs)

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
      exact hq_p.2 p hp.1 hlt hpq
    · exact not_dvd_prodList_of_forall_lt hp s (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hps

private theorem coprime_of_forall_lt {p : Nat} (hp : IsPrime p) (L : List Nat)
    (hL : ∀ q ∈ L, IsPrime q ∧ p < q) : Nat.gcd p (prodList L) = 1 := by
  by_cases hg1 : Nat.gcd p (prodList L) = 1
  · exact hg1
  · exfalso
    have hpos : 0 < Nat.gcd p (prodList L) := Nat.gcd_pos_of_pos_left _ (by have := hp.1; omega)
    have hge2 : 2 ≤ Nat.gcd p (prodList L) := by omega
    rcases exists_prime_factor hge2 with ⟨r, hrp, hrd⟩
    have hr_p : r ∣ p := Nat.dvd_trans hrd (Nat.gcd_dvd_left _ _)
    have hr_L : r ∣ prodList L := Nat.dvd_trans hrd (Nat.gcd_dvd_right _ _)
    have hr_eq : r = p := by
      by_cases hne : r = p
      · exact hne
      · exfalso
        have hp2 := hp.1
        have hle := Nat.le_of_dvd (by omega) hr_p
        exact hp.2 r hrp.1 (by omega) hr_p
    subst hr_eq
    exact not_dvd_prodList_of_forall_lt hp L hL hr_L

private theorem prodList_pos_of_ge2 : ∀ (L : List Nat), (∀ x ∈ L, 2 ≤ x) → 1 ≤ prodList L
  | [], _ => Nat.le_refl 1
  | a :: t, h => by
    simp only [prodList]
    have ha := h a List.mem_cons_self
    have ht := prodList_pos_of_ge2 t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.mul_pos (by omega) ht

private theorem totient_prodList_distinct_primes :
    ∀ (P : List Nat), (∀ p ∈ P, IsPrime p) → List.Pairwise (· < ·) P →
      totient (prodList P) = prodList (P.map (· - 1))
  | [], _, _ => by simp [totient, prodList]
  | p :: t, hP, hpw => by
    rw [List.pairwise_cons] at hpw
    have hp := hP p List.mem_cons_self
    have ht_p : ∀ q ∈ t, IsPrime q := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have hcop := coprime_of_forall_lt hp t (fun q hq => ⟨ht_p q hq, hpw.1 q hq⟩)
    have ht_pos : 1 ≤ prodList t := prodList_pos_of_ge2 t (fun q hq => (ht_p q hq).1)
    simp only [prodList, List.map_cons]
    rw [totient_mul_coprime (by have := hp.1; omega) ht_pos hcop,
        totient_prime hp, totient_prodList_distinct_primes t ht_p hpw.2]

private theorem two_mul_totient_le_sub_one {n : Nat} (hcomp : IsComposite n) (hl : LehmerProp n) :
    2 * totient n ≤ n - 1 := by
  have hn2 : 2 ≤ n := hcomp.1
  rcases hl with ⟨k, hk⟩
  have hk_ge_2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; omega
    · by_cases hk1 : k = 1
      · subst hk1; simp only [Nat.mul_one] at hk
        -- totient n = n - 1 implies n is prime!
        exfalso
        apply hcomp.2
        refine ⟨hn2, fun d hd1 hd2 hdn => ?_⟩
        have htot_lt : totient n < n - 1 := by
          have h1 : (List.range n).filter (fun x => decide (Nat.gcd x n = 1)) ≠
              (List.range (n - 1)).map (· + 1) := by
            intro heq
            have hd_in : d ∈ (List.range (n - 1)).map (· + 1) := by
              apply List.mem_map.mpr
              refine ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
            rw [← heq] at hd_in
            have hgd : Nat.gcd d n = 1 := of_decide_eq_true (List.mem_filter.mp hd_in).2
            have : d ∣ 1 := hgd ▸ Nat.dvd_gcd (Nat.dvd_refl d) hdn
            have : d ≤ 1 := Nat.le_of_dvd (by omega) this
            omega
          have hsub : ∀ x ∈ (List.range n).filter (fun x => decide (Nat.gcd x n = 1)),
              x ∈ (List.range (n - 1)).map (· + 1) := by
            intro x hx
            have hxf := List.mem_filter.mp hx
            have hx_lt := List.mem_range.mp hxf.1
            have hgx : Nat.gcd x n = 1 := of_decide_eq_true hxf.2
            have hx0 : x ≠ 0 := by
              intro h0; subst h0; simp [Nat.gcd_zero_left] at hgx; omega
            apply List.mem_map.mpr
            exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
          have hnd_f : ((List.range n).filter (fun x => decide (Nat.gcd x n = 1))).Nodup :=
            nodup_filter_lehmer (fun x => decide (Nat.gcd x n = 1)) List.nodup_range
          have hnd_m : ((List.range (n - 1)).map (· + 1)).Nodup := by
            apply nodup_map_inj _ List.nodup_range
            intro a _ b _ h; omega
          have hle := length_le_of_nodup_subset hnd_f hsub
          simp only [List.length_map, List.length_range] at hle
          have hne_len : ((List.range n).filter (fun x => decide (Nat.gcd x n = 1))).length ≠ n - 1 := by
            intro hlen_eq
            have heqv := nodup_subset_iff_equiv_of_length_eq hnd_f hnd_m (by simp [hlen_eq]) hsub
            have hd_in : d ∈ (List.range (n - 1)).map (· + 1) := by
              apply List.mem_map.mpr
              exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
            have hd_f := (heqv d).mpr hd_in
            have hgd : Nat.gcd d n = 1 := of_decide_eq_true (List.mem_filter.mp hd_f).2
            have : d ∣ 1 := hgd ▸ Nat.dvd_gcd (Nat.dvd_refl d) hdn
            have : d ≤ 1 := Nat.le_of_dvd (by omega) this
            omega
          change totient n ≤ n - 1 at hle
          change totient n ≠ n - 1 at hne_len
          omega
        omega
      · omega
  calc
    2 * totient n ≤ k * totient n := Nat.mul_le_mul_right _ hk_ge_2
    _ = totient n * k := Nat.mul_comm _ _
    _ = n - 1 := hk.symm

private theorem prod_totient_mono {p q : Nat} (_hp : 2 ≤ p) (hq : p ≤ q) :
    q * (p - 1) ≤ p * (q - 1) := by
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm q p]
  omega

private theorem prodList_totient_mono :
    ∀ (Ps Qs : List Nat), Ps.length = Qs.length →
      (∀ q ∈ Qs, 2 ≤ q) →
      (∀ (i : Nat) (hp : i < Ps.length) (hq : i < Qs.length), Qs[i]'hq ≤ Ps[i]'hp) →
      prodList Ps * prodList (Qs.map (· - 1)) ≤ prodList Qs * prodList (Ps.map (· - 1))
  | [], [], _, _, _ => Nat.le_refl 1
  | p :: ps, q :: qs, hlen, hq2, hle => by
    simp only [List.length_cons] at hlen
    have hq_2 := hq2 q List.mem_cons_self
    have hqp := hle 0 (by simp) (by simp)
    have h1 : p * (q - 1) ≤ q * (p - 1) := prod_totient_mono hq_2 hqp
    have ih := prodList_totient_mono ps qs (by omega)
      (fun x hx => hq2 x (List.mem_cons_of_mem _ hx))
      (fun i hp hq => hle (i + 1) (by simp; omega) (by simp; omega))
    simp only [prodList, List.map_cons]
    calc
      (p * prodList ps) * ((q - 1) * prodList (qs.map (· - 1)))
          = (p * (q - 1)) * (prodList ps * prodList (qs.map (· - 1))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (q * (p - 1)) * (prodList qs * prodList (ps.map (· - 1))) :=
        Nat.mul_le_mul h1 ih
      _ = (q * prodList qs) * ((p - 1) * prodList (ps.map (· - 1))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem odd_prime_ge_3 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.1; omega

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

/-- **Theorem 8 (No Counterexample with ≤ 3 Prime Factors, `ω(n) ≥ 4`)**:
    Any composite `n` satisfying `LehmerProp n` has at least `4` distinct prime factors. -/
theorem lehmer_min_four_prime_factors {n : Nat} (hcomp : IsComposite n) (hl : LehmerProp n)
    (P : List Nat) (_hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p) (hP_prod : prodList P = n) :
    4 ≤ P.length := by
  have hn2 : 2 ≤ n := hcomp.1
  have hn_odd := lehmer_counterexample_odd hcomp hl
  have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) :=
    fun p hp hd => lehmer_counterexample_squarefree hn2 hl hp hd
  rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨Ps, hPs_p, hPs_pw, hPs_prod⟩
  have hPs_nd : Ps.Nodup := pairwise_lt_nodup hPs_pw
  have hPs_sub : ∀ p ∈ Ps, p ∈ P := fun p hp_mem =>
    prime_dvd_prodList_mem (hPs_p p hp_mem) hP_p (by rw [hP_prod, ← hPs_prod]; exact dvd_prodList_of_mem hp_mem)
  have hlen_le : Ps.length ≤ P.length := length_le_of_nodup_subset hPs_nd hPs_sub
  by_cases hge4 : 4 ≤ Ps.length
  · omega
  · exfalso
    have hPs_odd : ∀ p ∈ Ps, p % 2 = 1 := by
      intro p hp_mem
      have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
      rcases hp_dvd with ⟨k, hk⟩
      by_cases hpe : p % 2 = 0
      · have : n % 2 = 0 := by
          rcases Nat.dvd_of_mod_eq_zero hpe with ⟨t, ht⟩
          rw [hk, ht, Nat.mul_assoc, Nat.mul_mod_right]
        omega
      · omega
    have htot_eq : totient n = prodList (Ps.map (· - 1)) := by
      rw [← hPs_prod]; exact totient_prodList_distinct_primes Ps hPs_p hPs_pw
    have h2tot := two_mul_totient_le_sub_one hcomp hl
    rw [htot_eq, ← hPs_prod] at h2tot
    cases Ps with
    | nil => simp [prodList] at hPs_prod; omega
    | cons p t =>
      cases t with
      | nil =>
        simp only [prodList, Nat.mul_one] at hPs_prod
        subst hPs_prod
        exact absurd (hPs_p p List.mem_cons_self) hcomp.2
      | cons q t2 =>
        cases t2 with
        | nil =>
          -- Ps = [p, q]
          rw [List.pairwise_cons] at hPs_pw
          have hp3 : 3 ≤ p := odd_prime_ge_3 (hPs_p p List.mem_cons_self) (hPs_odd p List.mem_cons_self)
          have hpq : p < q := hPs_pw.1 q List.mem_cons_self
          simp only [prodList, List.map_cons, List.map_nil, Nat.mul_one] at h2tot
          have hbound : p * q ≤ 2 * ((p - 1) * (q - 1)) := by
            have hp2 : 1 ≤ p - 2 := by omega
            have hq2 : 2 ≤ q - 2 := by omega
            have hmul : 2 ≤ (p - 2) * (q - 2) := by
              calc 2 = 1 * 2 := rfl
                _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul hp2 hq2
            have hexp : 2 * ((p - 1) * (q - 1)) + 2 = (p - 2) * (q - 2) + p * q := by
              have h1 : (p - 2) * (q - 2) + 2 * p + 2 * q = p * q + 4 := by
                have hp_eq : (p - 2) + 2 = p := by omega
                have hq_eq : (q - 2) + 2 = q := by omega
                have hmul_eq : p * q = ((p - 2) + 2) * ((q - 2) + 2) := by rw [hp_eq, hq_eq]
                rw [hmul_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (p - 2) 2]
                omega
              have h2 : (p - 1) * (q - 1) + p + q = p * q + 1 := by
                rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
                have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
                have : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
                omega
              omega
            have hpq9 : 9 ≤ p * q := by
              calc 9 = 3 * 3 := rfl
                _ ≤ p * q := Nat.mul_le_mul hp3 (by omega)
            omega
          have hpq9 : 9 ≤ p * q := by
            calc 9 = 3 * 3 := rfl
              _ ≤ p * q := Nat.mul_le_mul hp3 (by omega)
          omega
        | cons r t3 =>
          cases t3 with
          | nil =>
            -- Ps = [p, q, r]
            have hpw1 := List.pairwise_cons.mp hPs_pw
            have hpw2 := List.pairwise_cons.mp hpw1.2
            have hp_p := hPs_p p List.mem_cons_self
            have hq_p := hPs_p q (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr_p := hPs_p r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hp_o := hPs_odd p List.mem_cons_self
            have hq_o := hPs_odd q (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr_o := hPs_odd r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hpq : p < q := hpw1.1 q List.mem_cons_self
            have hqr : q < r := hpw2.1 r List.mem_cons_self
            have hp3 : 3 ≤ p := odd_prime_ge_3 hp_p hp_o
            by_cases hp5 : 5 ≤ p
            · have hq7 : 7 ≤ q := odd_prime_gt_5_ge_7 hq_p hq_o (by omega)
              have hr11 : 11 ≤ r := odd_prime_gt_7_ge_11 hr_p hr_o (by omega)
              have hmono := prodList_totient_mono [p, q, r] [5, 7, 11] rfl
                (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                (fun i hi1 hi2 => by
                  match i with
                  | 0 => exact hp5
                  | 1 => exact hq7
                  | 2 => exact hr11)
              have hle_n : 2 * prodList ([p, q, r].map (· - 1)) ≤ prodList [p, q, r] := by omega
              have hcontra : prodList [p, q, r] * (2 * prodList ([5, 7, 11].map (· - 1))) ≤
                  prodList [p, q, r] * prodList [5, 7, 11] := by
                calc prodList [p, q, r] * (2 * prodList ([5, 7, 11].map (· - 1)))
                    = 2 * (prodList [p, q, r] * prodList ([5, 7, 11].map (· - 1))) := by simp only [Nat.mul_left_comm]
                  _ ≤ 2 * (prodList [5, 7, 11] * prodList ([p, q, r].map (· - 1))) := Nat.mul_le_mul_left 2 hmono
                  _ = prodList [5, 7, 11] * (2 * prodList ([p, q, r].map (· - 1))) := by simp only [Nat.mul_left_comm]
                  _ ≤ prodList [5, 7, 11] * prodList [p, q, r] := Nat.mul_le_mul_left _ hle_n
                  _ = prodList [p, q, r] * prodList [5, 7, 11] := Nat.mul_comm _ _
              have hpos : 0 < prodList [p, q, r] := prodList_pos_of_ge2 _ (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
              have hnum := Nat.le_of_mul_le_mul_left hcontra hpos
              simp [prodList] at hnum
            · have hp_eq3 : p = 3 := by omega
              subst hp_eq3
              have hpn : 3 ∣ n := by rw [← hPs_prod]; simp [prodList]; exact ⟨q * r, rfl⟩
              have hqn : q ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem (by simp)
              have hrn : r ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem (by simp)
              have hnq3 := lehmer_no_congruent_one_mod_p hn2 hl hp_p hq_p hpn hqn
              have hnr3 := lehmer_no_congruent_one_mod_p hn2 hl hp_p hr_p hpn hrn
              have hq_mod3 : q % 3 = 2 := by
                by_cases h0 : q % 3 = 0
                · have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
                  exact absurd h3q (hq_p.2 3 (by omega) (by omega))
                · by_cases h1 : q % 3 = 1
                  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (q - 1) % 3 = 0)) hnq3
                  · omega
              have hr_mod3 : r % 3 = 2 := by
                by_cases h0 : r % 3 = 0
                · have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
                  exact absurd h3r (hr_p.2 3 (by omega) (by omega))
                · by_cases h1 : r % 3 = 1
                  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega : (r - 1) % 3 = 0)) hnr3
                  · omega
              have hq5 : 5 ≤ q := by omega
              by_cases hq11 : 11 ≤ q
              · have hr17 : 17 ≤ r := by
                  have := odd_prime_gt_11_ge_13 hr_p hr_o (by omega)
                  omega
                have hmono := prodList_totient_mono [3, q, r] [3, 11, 17] rfl
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                  (fun i hi1 hi2 => by
                    match i with
                    | 0 => exact Nat.le_refl 3
                    | 1 => exact hq11
                    | 2 => exact hr17)
                have hle_n : 2 * prodList ([3, q, r].map (· - 1)) ≤ prodList [3, q, r] := by omega
                have hcontra : prodList [3, q, r] * (2 * prodList ([3, 11, 17].map (· - 1))) ≤
                    prodList [3, q, r] * prodList [3, 11, 17] := by
                  calc prodList [3, q, r] * (2 * prodList ([3, 11, 17].map (· - 1)))
                      = 2 * (prodList [3, q, r] * prodList ([3, 11, 17].map (· - 1))) := by simp only [Nat.mul_left_comm]
                    _ ≤ 2 * (prodList [3, 11, 17] * prodList ([3, q, r].map (· - 1))) := Nat.mul_le_mul_left 2 hmono
                    _ = prodList [3, 11, 17] * (2 * prodList ([3, q, r].map (· - 1))) := by simp only [Nat.mul_left_comm]
                    _ ≤ prodList [3, 11, 17] * prodList [3, q, r] := Nat.mul_le_mul_left _ hle_n
                    _ = prodList [3, q, r] * prodList [3, 11, 17] := Nat.mul_comm _ _
                have hpos : 0 < prodList [3, q, r] := prodList_pos_of_ge2 _ (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                have hnum := Nat.le_of_mul_le_mul_left hcontra hpos
                simp [prodList] at hnum
              · have hq_eq5 : q = 5 := by omega
                subst hq_eq5
                by_cases hr17 : 17 ≤ r
                · have hmono := prodList_totient_mono [3, 5, r] [3, 5, 17] rfl
                    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                    (fun i hi1 hi2 => by
                      match i with
                      | 0 => exact Nat.le_refl 3
                      | 1 => exact Nat.le_refl 5
                      | 2 => exact hr17)
                  have hle_n : 2 * prodList ([3, 5, r].map (· - 1)) ≤ prodList [3, 5, r] := by omega
                  have hcontra : prodList [3, 5, r] * (2 * prodList ([3, 5, 17].map (· - 1))) ≤
                      prodList [3, 5, r] * prodList [3, 5, 17] := by
                    calc prodList [3, 5, r] * (2 * prodList ([3, 5, 17].map (· - 1)))
                        = 2 * (prodList [3, 5, r] * prodList ([3, 5, 17].map (· - 1))) := by simp only [Nat.mul_left_comm]
                      _ ≤ 2 * (prodList [3, 5, 17] * prodList ([3, 5, r].map (· - 1))) := Nat.mul_le_mul_left 2 hmono
                      _ = prodList [3, 5, 17] * (2 * prodList ([3, 5, r].map (· - 1))) := by simp only [Nat.mul_left_comm]
                      _ ≤ prodList [3, 5, 17] * prodList [3, 5, r] := Nat.mul_le_mul_left _ hle_n
                      _ = prodList [3, 5, r] * prodList [3, 5, 17] := Nat.mul_comm _ _
                  have hpos : 0 < prodList [3, 5, r] := prodList_pos_of_ge2 _ (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                  have hnum := Nat.le_of_mul_le_mul_left hcontra hpos
                  simp [prodList] at hnum
                · have hr_eq11 : r = 11 := by omega
                  subst hr_eq11
                  have hn165 : n = 165 := by rw [← hPs_prod]; simp [prodList]
                  have htot80 : totient n = 80 := by rw [htot_eq]; simp [prodList]
                  rcases hl with ⟨k, hk⟩
                  rw [htot80, hn165] at hk
                  omega
          | cons _ _ => simp at hge4

/-- **Theorem 9 (7-Prime-Factor Lower Bound When `3 ∤ n`)**:
    If `n` is composite, satisfies `LehmerProp n`, and `¬ (3 ∣ n)`, then `n` has at least `7`
    distinct prime factors (`ω(n) ≥ 7`). -/
theorem lehmer_min_seven_prime_factors_of_not_dvd_3 {n : Nat} (hcomp : IsComposite n) (hl : LehmerProp n)
    (hnot3 : ¬ (3 ∣ n)) (P : List Nat) (_hP_nd : P.Nodup) (hP_p : ∀ p ∈ P, IsPrime p)
    (hP_prod : prodList P = n) :
    7 ≤ P.length := by
  have hn2 : 2 ≤ n := hcomp.1
  have hn_odd := lehmer_counterexample_odd hcomp hl
  have hsf : ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n) :=
    fun p hp hd => lehmer_counterexample_squarefree hn2 hl hp hd
  rcases exists_sorted_prime_factors (by omega : 1 ≤ n) hsf with ⟨Ps, hPs_p, hPs_pw, hPs_prod⟩
  have hPs_nd : Ps.Nodup := pairwise_lt_nodup hPs_pw
  have hPs_sub : ∀ p ∈ Ps, p ∈ P := fun p hp_mem =>
    prime_dvd_prodList_mem (hPs_p p hp_mem) hP_p (by rw [hP_prod, ← hPs_prod]; exact dvd_prodList_of_mem hp_mem)
  have hlen_le : Ps.length ≤ P.length := length_le_of_nodup_subset hPs_nd hPs_sub
  by_cases hge7 : 7 ≤ Ps.length
  · omega
  · exfalso
    have hPs_odd : ∀ p ∈ Ps, p % 2 = 1 := by
      intro p hp_mem
      have hp_dvd : p ∣ n := by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem
      rcases hp_dvd with ⟨k, hk⟩
      by_cases hpe : p % 2 = 0
      · have : n % 2 = 0 := by
          rcases Nat.dvd_of_mod_eq_zero hpe with ⟨t, ht⟩
          rw [hk, ht, Nat.mul_assoc, Nat.mul_mod_right]
        omega
      · omega
    have hPs_ge5 : ∀ p ∈ Ps, 5 ≤ p := by
      intro p hp_mem
      have hp_o := hPs_odd p hp_mem
      have hp3 := odd_prime_ge_3 (hPs_p p hp_mem) hp_o
      by_cases hp3_eq : p = 3
      · subst hp3_eq
        exact absurd (by rw [← hPs_prod]; exact dvd_prodList_of_mem hp_mem) hnot3
      · omega
    have htot_eq : totient n = prodList (Ps.map (· - 1)) := by
      rw [← hPs_prod]; exact totient_prodList_distinct_primes Ps hPs_p hPs_pw
    have h2tot := two_mul_totient_le_sub_one hcomp hl
    rw [htot_eq, ← hPs_prod] at h2tot
    have hle_n : 2 * prodList (Ps.map (· - 1)) ≤ prodList Ps := by omega
    have hPs_pos : 0 < prodList Ps := prodList_pos_of_ge2 Ps (fun q hq => (hPs_p q hq).1)
    have hcheck : ∀ (Qs : List Nat), Ps.length = Qs.length → (∀ q ∈ Qs, 2 ≤ q) →
        (∀ (i : Nat) (hp : i < Ps.length) (hq : i < Qs.length), Qs[i]'hq ≤ Ps[i]'hp) →
        prodList Qs < 2 * prodList (Qs.map (· - 1)) → False := by
      intro Qs hlen hq2 hle hlt_num
      have hmono := prodList_totient_mono Ps Qs hlen hq2 hle
      have hcontra : prodList Ps * (2 * prodList (Qs.map (· - 1))) ≤ prodList Ps * prodList Qs := by
        calc prodList Ps * (2 * prodList (Qs.map (· - 1)))
            = 2 * (prodList Ps * prodList (Qs.map (· - 1))) := by simp only [Nat.mul_left_comm]
          _ ≤ 2 * (prodList Qs * prodList (Ps.map (· - 1))) := Nat.mul_le_mul_left 2 hmono
          _ = prodList Qs * (2 * prodList (Ps.map (· - 1))) := by simp only [Nat.mul_left_comm]
          _ ≤ prodList Qs * prodList Ps := Nat.mul_le_mul_left _ hle_n
          _ = prodList Ps * prodList Qs := Nat.mul_comm _ _
      have hnum := Nat.le_of_mul_le_mul_left hcontra hPs_pos
      omega
    have hlt_all : ∀ (i j : Nat) (hi : i < Ps.length) (hj : j < Ps.length), i < j → Ps[i]'hi < Ps[j]'hj :=
      fun i j hi hj hij => List.pairwise_iff_getElem.mp hPs_pw i j hi hj hij
    have hm : ∀ (i : Nat) (hi : i < Ps.length), IsPrime (Ps[i]'hi) ∧ (Ps[i]'hi) % 2 = 1 :=
      fun i hi => ⟨hPs_p _ (List.getElem_mem hi), hPs_odd _ (List.getElem_mem hi)⟩
    have h0 : ∀ h : 0 < Ps.length, 5 ≤ Ps[0]'h := fun h => hPs_ge5 _ (List.getElem_mem h)
    have h1 : ∀ h : 1 < Ps.length, 7 ≤ Ps[1]'h := fun h =>
      odd_prime_gt_5_ge_7 (hm 1 h).1 (hm 1 h).2 (Nat.lt_of_le_of_lt (h0 (by omega)) (hlt_all 0 1 (by omega) h (by omega)))
    have h2 : ∀ h : 2 < Ps.length, 11 ≤ Ps[2]'h := fun h =>
      odd_prime_gt_7_ge_11 (hm 2 h).1 (hm 2 h).2 (Nat.lt_of_le_of_lt (h1 (by omega)) (hlt_all 1 2 (by omega) h (by omega)))
    have h3 : ∀ h : 3 < Ps.length, 13 ≤ Ps[3]'h := fun h =>
      odd_prime_gt_11_ge_13 (hm 3 h).1 (hm 3 h).2 (Nat.lt_of_le_of_lt (h2 (by omega)) (hlt_all 2 3 (by omega) h (by omega)))
    have h4 : ∀ h : 4 < Ps.length, 17 ≤ Ps[4]'h := fun h =>
      odd_prime_gt_13_ge_17 (hm 4 h).1 (hm 4 h).2 (Nat.lt_of_le_of_lt (h3 (by omega)) (hlt_all 3 4 (by omega) h (by omega)))
    have h5 : ∀ h : 5 < Ps.length, 19 ≤ Ps[5]'h := fun h =>
      odd_prime_gt_17_ge_19 (hm 5 h).1 (hm 5 h).2 (Nat.lt_of_le_of_lt (h4 (by omega)) (hlt_all 4 5 (by omega) h (by omega)))
    cases hlen : Ps.length with
    | zero =>
      have : Ps = [] := List.eq_nil_of_length_eq_zero hlen
      rw [this] at hPs_prod; simp [prodList] at hPs_prod; omega
    | succ len1 =>
      cases len1 with
      | zero =>
        rcases List.length_eq_one_iff.mp hlen with ⟨p, rfl⟩
        simp [prodList] at hPs_prod; subst hPs_prod
        exact absurd (hPs_p p List.mem_cons_self) hcomp.2
      | succ len2 =>
        cases len2 with
        | zero =>
          exact hcheck [5, 7] hlen (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
            (fun i hi1 hi2 => match i with | 0 => h0 hi1 | 1 => h1 hi1) (by simp [prodList])
        | succ len3 =>
          cases len3 with
          | zero =>
            exact hcheck [5, 7, 11] hlen (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
              (fun i hi1 hi2 => match i with | 0 => h0 hi1 | 1 => h1 hi1 | 2 => h2 hi1) (by simp [prodList])
          | succ len4 =>
            cases len4 with
            | zero =>
              exact hcheck [5, 7, 11, 13] hlen (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
                (fun i hi1 hi2 => match i with | 0 => h0 hi1 | 1 => h1 hi1 | 2 => h2 hi1 | 3 => h3 hi1) (by simp [prodList])
            | succ len5 =>
              cases len5 with
              | zero =>
                exact hcheck [5, 7, 11, 13, 17] hlen
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
                  (fun i hi1 hi2 => match i with | 0 => h0 hi1 | 1 => h1 hi1 | 2 => h2 hi1 | 3 => h3 hi1 | 4 => h4 hi1)
                  (by simp [prodList])
              | succ len6 =>
                cases len6 with
                | zero =>
                  exact hcheck [5, 7, 11, 13, 17, 19] hlen
                    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                    (fun i hi1 hi2 => match i with | 0 => h0 hi1 | 1 => h1 hi1 | 2 => h2 hi1 | 3 => h3 hi1 | 4 => h4 hi1 | 5 => h5 hi1)
                    (by simp [prodList])
                | succ _ => omega

end LehmerTotient
