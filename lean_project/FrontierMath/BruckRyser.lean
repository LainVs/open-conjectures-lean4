/-!
# Prime Power Conjecture for Finite Projective Planes (OPEN) & Bruck–Ryser Theorem (1949)

This module formalizes the **Bruck–Ryser Non-Existence Theorem (1949)** for finite
projective planes — the strongest known general obstruction toward the **Prime Power
Conjecture (OPEN)** — in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only).

We prove from scratch:
1. **Theorem 1 (`lagrange_four_squares`)**: Every natural number is a sum of four squares.
2. **Theorem 2 (`rat_sum_two_sq_implies_int`)**: Aubry–Davenport–Cassels descent: if
   `n * d² = u² + v²` in `ℤ` with `d ≥ 1`, then `n = a² + b²` in `ℕ`.
3. **Theorem 3 (`not_sum_two_sq_of_prime_mod4_sqfree`)**: If a prime `p ≡ 3 (mod 4)`
   divides `n` to an odd (squarefree) power (`p ∣ n` and `¬ p² ∣ n`), then `n ≠ a² + b²`.
4. **Theorem 4 (`pp_incidence_quadratic`)**: Quadratic form identity for a projective plane
   of order `n`: `∑_i (L_i(x))² = n * ∑_j x_j² + (∑_j x_j)²`.
5. **Theorem 5 (`bruck_ryser_theorem`)**: If a projective plane of order `n ≥ 1` with
   `n ≡ 1` or `2 (mod 4)` exists, then `n = a² + b²` for some `a, b : ℕ`.
6. **Theorem 6 (`no_projective_plane_of_prime_mod4_sqfree`)**: Infinite excluded family.
7. **Theorem 7 (`no_projective_plane_order_6_14_21_22`)**: Explicit non-existence at
   orders `6, 14, 21, 22`.
8. **Theorem 8 (`fano_plane_exists`)**: Explicit `ProjectivePlane 2` (Fano plane).
9. **Theorem 9 (`pg2_order3_exists`)**: Explicit `ProjectivePlane 3` (`PG(2, 3)`).
-/

namespace BruckRyser

/-! ## Part 1: Primality, Modular Arithmetic & Lagrange's Four-Square Theorem -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n => rw [Int.negSucc_eq, Int.neg_mul_neg]; exact Int.natCast_nonneg _

private theorem int_natAbs_sq (z : Int) :
    ((z.natAbs : Nat) : Int) * ((z.natAbs : Nat) : Int) = z * z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    change ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = (-(n + 1 : Int)) * (-(n + 1 : Int))
    rw [Int.neg_mul_neg]; simp only [Int.natCast_add, Int.natCast_one]

private theorem int_div_mod_rep (a : Int) (m : Nat) (hm : 1 ≤ m) :
    ∃ q r : Int, a = r + q * (m : Int) ∧ 0 ≤ r ∧ r < (m : Int) := by
  cases a with
  | ofNat k =>
    refine ⟨(k / m : Nat), (k % m : Nat), ?_, Int.natCast_nonneg _, ?_⟩
    · have hdm := Nat.div_add_mod k m
      have hdm_int := congrArg Int.ofNat hdm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hdm_int
      rw [Int.mul_comm (m : Int) ((k / m : Nat) : Int)] at hdm_int
      rw [Int.ofNat_eq_natCast]; omega
    · have := Nat.mod_lt k (by omega : 0 < m)
      omega
  | negSucc k =>
    let qn := (k + 1) / m
    let rn := (k + 1) % m
    have hdm : m * qn + rn = k + 1 := Nat.div_add_mod (k + 1) m
    have hrn : rn < m := Nat.mod_lt (k + 1) (by omega)
    by_cases hr0 : rn = 0
    · refine ⟨-(qn : Int), 0, ?_, by omega, by omega⟩
      rw [Int.zero_add, Int.neg_mul]
      have hdm_int := congrArg Int.ofNat hdm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, hr0, Int.natCast_zero, Int.add_zero] at hdm_int
      rw [Int.negSucc_eq, Int.mul_comm (qn : Int) (m : Int)]
      omega
    · refine ⟨-((qn : Int) + 1), (m : Int) - (rn : Int), ?_, by omega, by omega⟩
      rw [Int.neg_mul, Int.add_mul, Int.one_mul]
      have hdm_int := congrArg Int.ofNat hdm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hdm_int
      rw [Int.negSucc_eq, Int.mul_comm (qn : Int) (m : Int)]
      omega

private theorem list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact hnd.1 (hab ▸ hb)

private theorem dvd_of_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
      rcases hd with h1 | h2
      · exact h1
      · exfalso; exact ha (h2 ▸ Nat.gcd_dvd_right p a)
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

private theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : ∀ d : Nat, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m, ⟨hn, hp⟩, Nat.dvd_refl m⟩
    · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
      rcases hex with ⟨d, hdm, hd1, hdne⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < m := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdm⟩

/-- Euler's four-square identity over `ℤ`. -/
theorem euler_four_square_identity (a1 b1 c1 d1 a2 b2 c2 d2 : Int) :
    (a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1) * (a2 * a2 + b2 * b2 + c2 * c2 + d2 * d2) =
    (a1 * a2 + b1 * b2 + c1 * c2 + d1 * d2) * (a1 * a2 + b1 * b2 + c1 * c2 + d1 * d2) +
    (a1 * b2 - b1 * a2 + c1 * d2 - d1 * c2) * (a1 * b2 - b1 * a2 + c1 * d2 - d1 * c2) +
    (a1 * c2 - b1 * d2 - c1 * a2 + d1 * b2) * (a1 * c2 - b1 * d2 - c1 * a2 + d1 * b2) +
    (a1 * d2 + b1 * c2 - c1 * b2 - d1 * a2) * (a1 * d2 + b1 * c2 - c1 * b2 - d1 * a2) := by
  have h1 : ∀ x y z w : Int,
      (x + y + z + w) * (x + y + z + w) =
      x * x + y * y + z * z + w * w +
      2 * (x * y + x * z + x * w + y * z + y * w + z * w) := by
    intro x y z w
    simp only [Int.add_mul, Int.mul_add]
    have hx : x * y = y * x := Int.mul_comm x y
    have hy : x * z = z * x := Int.mul_comm x z
    have hz : x * w = w * x := Int.mul_comm x w
    have hu : y * z = z * y := Int.mul_comm y z
    have hv : y * w = w * y := Int.mul_comm y w
    have hw : z * w = w * z := Int.mul_comm z w
    omega
  -- Verify using explicit expansion with `Int.sub_eq_add_neg`
  have hsq : ∀ x y z w : Int,
      (x + y + z + w) * (x + y + z + w) =
      x * x + y * y + z * z + w * w +
      2 * (x * y) + 2 * (x * z) + 2 * (x * w) + 2 * (y * z) + 2 * (y * w) + 2 * (z * w) := by
    intro x y z w
    rw [h1 x y z w]; omega
  -- Rewrite all four RHS squares as `(x + y + z + w)^2`
  have r1 := hsq (a1 * a2) (b1 * b2) (c1 * c2) (d1 * d2)
  have r2 := hsq (a1 * b2) (-(b1 * a2)) (c1 * d2) (-(d1 * c2))
  have r3 := hsq (a1 * c2) (-(b1 * d2)) (-(c1 * a2)) (d1 * b2)
  have r4 := hsq (a1 * d2) (b1 * c2) (-(c1 * b2)) (-(d1 * a2))
  simp only [Int.sub_eq_add_neg]
  rw [r1, r2, r3, r4]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  -- Cancel all pairwise cross terms:
  have c_ab : (a1 * a2) * (b1 * b2) = (a1 * b2) * (b1 * a2) := by ac_rfl
  have c_ac : (a1 * a2) * (c1 * c2) = (a1 * c2) * (c1 * a2) := by ac_rfl
  have c_ad : (a1 * a2) * (d1 * d2) = (a1 * d2) * (d1 * a2) := by ac_rfl
  have c_bc : (b1 * b2) * (c1 * c2) = (b1 * c2) * (c1 * b2) := by ac_rfl
  have c_bd : (b1 * b2) * (d1 * d2) = (b1 * d2) * (d1 * b2) := by ac_rfl
  have c_cd : (c1 * c2) * (d1 * d2) = (c1 * d2) * (d1 * c2) := by ac_rfl
  have c_ab2 : (a1 * b2) * (c1 * d2) = (a1 * d2) * (c1 * b2) := by ac_rfl
  have c_ab3 : (a1 * b2) * (d1 * c2) = (a1 * c2) * (d1 * b2) := by ac_rfl
  have c_ac2 : (b1 * a2) * (c1 * d2) = (b1 * d2) * (c1 * a2) := by ac_rfl
  have c_ac3 : (b1 * a2) * (d1 * c2) = (b1 * c2) * (d1 * a2) := by ac_rfl
  have c_ad2 : (a1 * c2) * (b1 * d2) = (a1 * d2) * (b1 * c2) := by ac_rfl
  have c_ad3 : (c1 * a2) * (d1 * b2) = (c1 * b2) * (d1 * a2) := by ac_rfl
  -- Expand LHS:
  have hlhs :
      (a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1) * (a2 * a2 + b2 * b2 + c2 * c2 + d2 * d2) =
      (a1 * a2) * (a1 * a2) + (a1 * b2) * (a1 * b2) + (a1 * c2) * (a1 * c2) + (a1 * d2) * (a1 * d2) +
      (b1 * a2) * (b1 * a2) + (b1 * b2) * (b1 * b2) + (b1 * c2) * (b1 * c2) + (b1 * d2) * (b1 * d2) +
      (c1 * a2) * (c1 * a2) + (c1 * b2) * (c1 * b2) + (c1 * c2) * (c1 * c2) + (c1 * d2) * (c1 * d2) +
      (d1 * a2) * (d1 * a2) + (d1 * b2) * (d1 * b2) + (d1 * c2) * (d1 * c2) + (d1 * d2) * (d1 * d2) := by
    simp only [Int.add_mul, Int.mul_add]
    have s : ∀ x y : Int, (x * x) * (y * y) = (x * y) * (x * y) := by intro x y; ac_rfl
    rw [s a1 a2, s a1 b2, s a1 c2, s a1 d2, s b1 a2, s b1 b2, s b1 c2, s b1 d2,
        s c1 a2, s c1 b2, s c1 c2, s c1 d2, s d1 a2, s d1 b2, s d1 c2, s d1 d2]
    omega
  rw [hlhs, c_ab, c_ac, c_ad, c_bc, c_bd, c_cd, c_ab2, c_ab3, c_ac2, c_ac3, c_ad2, c_ad3]
  omega

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have ht : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) hnd.2 ht
    rw [List.length_erase_of_mem ha] at hle
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem list_pigeonhole_intersect {n : Nat} (l1 l2 : List Nat)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hb1 : ∀ x ∈ l1, x < n) (hb2 : ∀ x ∈ l2, x < n)
    (hsum : n < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  apply Classical.byContradiction
  intro hno
  have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => hno ⟨x, hx1, hx2⟩
  have hnd : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨h1, h2, fun x hx1 y hx2 heq => hdisj x hx1 (heq ▸ hx2)⟩
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ List.range n := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact List.mem_range.mpr (hb1 x hx1)
    · exact List.mem_range.mpr (hb2 x hx2)
  have hle := nodup_subset_length_le (l1 ++ l2) (List.range n) hnd hsub
  rw [List.length_append, List.length_range] at hle
  omega

private theorem nat_diff_mul_add {a b : Nat} (hab : b ≤ a) :
    (a - b) * (a + b) = a * a - b * b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : (b + k - b) = k := by omega
  rw [h1]
  simp only [Nat.add_mul, Nat.mul_add]
  have hc : b * k = k * b := Nat.mul_comm b k
  omega

private theorem exists_sq_add_sq_add_one_dvd_prime {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ m x y : Nat, 1 ≤ m ∧ m < p ∧ x * x + y * y + 1 = m * p := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let h := (p - 1) / 2
  have hh : 2 * h + 1 = p := by omega
  let l1 := (List.range (h + 1)).map (fun x => (x * x) % p)
  let l2 := (List.range (h + 1)).map (fun y => (p - 1 - (y * y) % p) % p)
  have hsq_inj_le : ∀ x1 x2 : Nat, x1 ≤ x2 → x2 ≤ h → (x1 * x1) % p = (x2 * x2) % p → x1 = x2 := by
    intro x1 x2 hle hx2 heq
    by_cases hlt : x1 = x2
    · exact hlt
    · exfalso
      have hdiff_pos : 0 < x2 - x1 := by omega
      have hdiff_lt : x2 - x1 < p := by omega
      have hsum_pos : 0 < x2 + x1 := by omega
      have hsum_lt : x2 + x1 < p := by omega
      have h1 : x1 * x1 ≤ x2 * x2 := Nat.mul_le_mul hle hle
      have hmod : (x2 * x2 - x1 * x1) % p = 0 := by
        have hq : x2 * x2 = (x2 * x2 - x1 * x1) + x1 * x1 := by omega
        have heq2 : ((x2 * x2 - x1 * x1) + x1 * x1) % p = (x1 * x1) % p := hq ▸ heq.symm
        rw [Nat.add_mod] at heq2
        have hlt2 : (x1 * x1) % p < p := Nat.mod_lt _ (by omega)
        have hdp : (x2 * x2 - x1 * x1) % p < p := Nat.mod_lt _ (by omega)
        by_cases hsum : (x2 * x2 - x1 * x1) % p + (x1 * x1) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at heq2; omega
        · have hsub : (x2 * x2 - x1 * x1) % p + (x1 * x1) % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at heq2; omega
      have hdvd : p ∣ (x2 - x1) * (x2 + x1) := by
        rw [nat_diff_mul_add hle]
        exact Nat.dvd_of_mod_eq_zero hmod
      rcases dvd_of_prime_dvd_mul hp hdvd with hda | hdb
      · have := Nat.le_of_dvd hdiff_pos hda; omega
      · have := Nat.le_of_dvd hsum_pos hdb; omega
  have hsq_inj : ∀ x1 x2 : Nat, x1 ≤ h → x2 ≤ h → (x1 * x1) % p = (x2 * x2) % p → x1 = x2 := by
    intro x1 x2 hx1 hx2 heq
    by_cases hle : x1 ≤ x2
    · exact hsq_inj_le x1 x2 hle hx2 heq
    · exact (hsq_inj_le x2 x1 (Nat.le_of_not_le hle) hx1 heq.symm).symm
  have hnd1 : l1.Nodup := by
    apply list_nodup_map_on
    · intro x1 hx1 x2 hx2 heq
      rw [List.mem_range] at hx1 hx2
      exact hsq_inj x1 x2 (by omega) (by omega) heq
    · exact List.nodup_range
  have hnd2 : l2.Nodup := by
    apply list_nodup_map_on
    · intro y1 hy1 y2 hy2 heq
      rw [List.mem_range] at hy1 hy2
      have ha : (y1 * y1) % p < p := Nat.mod_lt _ (by omega)
      have hb : (y2 * y2) % p < p := Nat.mod_lt _ (by omega)
      have h1 : (p - 1 - (y1 * y1) % p) < p := by omega
      have h2 : (p - 1 - (y2 * y2) % p) < p := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
      exact hsq_inj y1 y2 (by omega) (by omega) (by omega)
    · exact List.nodup_range
  have hb1 : ∀ z ∈ l1, z < p := by
    intro z hz; rcases List.mem_map.mp hz with ⟨x, _, rfl⟩; exact Nat.mod_lt _ (by omega)
  have hb2 : ∀ z ∈ l2, z < p := by
    intro z hz; rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; exact Nat.mod_lt _ (by omega)
  have hlen : p < l1.length + l2.length := by
    dsimp [l1, l2]; rw [List.length_map, List.length_map, List.length_range]; omega
  rcases list_pigeonhole_intersect l1 l2 hnd1 hnd2 hb1 hb2 hlen with ⟨z, hz1, hz2⟩
  rcases List.mem_map.mp hz1 with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hz2 with ⟨y, hy, heq⟩
  rw [List.mem_range] at hx hy
  have hy_lt : (y * y) % p < p := Nat.mod_lt _ (by omega)
  have hsub_lt : p - 1 - (y * y) % p < p := by omega
  rw [Nat.mod_eq_of_lt hsub_lt] at heq
  have hdvd_sum : p ∣ x * x + y * y + 1 := by
    refine ⟨x * x / p + y * y / p + 1, ?_⟩
    have hx_div := Nat.div_add_mod (x * x) p
    have hy_div := Nat.div_add_mod (y * y) p
    have heq' : (x * x) % p + (y * y) % p + 1 = p := by omega
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rcases hdvd_sum with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp at hm
    · omega
  have hx2 : x * x ≤ h * h := Nat.mul_le_mul (by omega) (by omega)
  have hy2 : y * y ≤ h * h := Nat.mul_le_mul (by omega) (by omega)
  have hmul_lt : x * x + y * y + 1 < p * p := by
    have h4 : 4 * (h * h) = (2 * h) * (2 * h) := by ac_rfl
    have hpp : (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [← hh, hpp]
    omega
  have hm_lt : m < p := by
    by_cases hmp : p ≤ m
    · have : p * p ≤ m * p := Nat.mul_le_mul_right p hmp
      rw [Nat.mul_comm m p] at this
      omega
    · omega
  refine ⟨m, x, y, hm_pos, hm_lt, ?_⟩
  rw [hm, Nat.mul_comm]

private theorem int_centered_mod (a : Int) (m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    ∃ x q : Int, a = x + q * (m : Int) ∧ Int.natAbs x < m / 2 + 1 ∧ 2 * Int.natAbs x < m := by
  rcases int_div_mod_rep a m hm with ⟨q, r, hdiv, hr0, hrm⟩
  by_cases hr_half : 2 * r < (m : Int)
  · refine ⟨r, q, hdiv, ?_, ?_⟩ <;> omega
  · refine ⟨r - (m : Int), q + 1, ?_, ?_, ?_⟩
    · rw [Int.add_mul, Int.one_mul]; omega
    · omega
    · omega

private theorem prime_four_squares {p : Nat} (hp : IsPrime p) :
    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = p := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨1, 1, 0, 0, rfl⟩
  · have hodd : p % 2 = 1 := by
      by_cases hev : p % 2 = 0
      · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hev
        rcases hp.2 2 h2p with h1 | h2
        · omega
        · exact absurd h2.symm hp2
      · omega
    rcases exists_sq_add_sq_add_one_dvd_prime hp hodd with ⟨m0, x0, y0, hm0_pos, hm0_lt, h0⟩
    have hdescent : ∀ m : Nat, 1 ≤ m → m < p →
        (∃ a b c d : Int, a * a + b * b + c * c + d * d = (m : Int) * (p : Int)) →
        ∃ a b c d : Nat, a * a + b * b + c * c + d * d = p := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm_pos hm_lt ⟨a, b, c, d, habcd⟩
        by_cases hm1 : m = 1
        · subst hm1
          refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_⟩
          apply Int.ofNat.inj
          simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
          rw [int_natAbs_sq a, int_natAbs_sq b, int_natAbs_sq c, int_natAbs_sq d, habcd,
            Int.natCast_one, Int.one_mul]
        · by_cases hm_even : m % 2 = 0
          · let k := m / 2
            have hk_pos : 1 ≤ k := by omega
            have hk_lt : k < m := by omega
            have hm_eq : m = 2 * k := by omega
            have hsum_even : (a * a + b * b + c * c + d * d) % 2 = 0 := by
              rw [habcd, hm_eq, Int.natCast_mul, Int.mul_assoc]; omega
            -- Helper: given a1, a2, a3, a4 with a1 ≡ a2 (mod 2) and a3 ≡ a4 (mod 2),
            -- their pairwise sums/diffs are even and sum of squares halves!
            have hpair_step : ∀ u1 u2 u3 u4 : Int,
                u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 = (m : Int) * (p : Int) →
                (u1 - u2) % 2 = 0 → (u3 - u4) % 2 = 0 →
                ∃ a' b' c' d' : Int, a' * a' + b' * b' + c' * c' + d' * d' = (k : Int) * (p : Int) := by
              intro u1 u2 u3 u4 hu h12 h34
              have hp1 : (u1 + u2) % 2 = 0 := by omega
              have hp2 : (u3 + u4) % 2 = 0 := by omega
              refine ⟨(u1 + u2) / 2, (u1 - u2) / 2, (u3 + u4) / 2, (u3 - u4) / 2, ?_⟩
              have e1 : 2 * ((u1 + u2) / 2) = u1 + u2 := by omega
              have e2 : 2 * ((u1 - u2) / 2) = u1 - u2 := by omega
              have e3 : 2 * ((u3 + u4) / 2) = u3 + u4 := by omega
              have e4 : 2 * ((u3 - u4) / 2) = u3 - u4 := by omega
              have hsq2 : ∀ x y s t : Int, 2 * s = x + y → 2 * t = x - y →
                  2 * (s * s + t * t) = x * x + y * y := by
                intro x y s t hs ht
                have h4s : (2 * s) * (2 * s) = 4 * (s * s) := by ac_rfl
                have h4t : (2 * t) * (2 * t) = 4 * (t * t) := by ac_rfl
                have hxy : (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
                  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
                  have : x * y = y * x := Int.mul_comm x y
                  omega
                have h4s' : 4 * (s * s) = (x + y) * (x + y) := by rw [← hs, h4s]
                have h4t' : 4 * (t * t) = (x - y) * (x - y) := by rw [← ht, h4t]
                omega
              have ha := hsq2 u1 u2 ((u1 + u2) / 2) ((u1 - u2) / 2) e1 e2
              have hb := hsq2 u3 u4 ((u3 + u4) / 2) ((u3 - u4) / 2) e3 e4
              have hmk : (m : Int) = 2 * (k : Int) := by omega
              rw [hmk, Int.mul_assoc 2 (k : Int) (p : Int)] at hu
              omega
            have hmod2 : ∀ z : Int, (z * z) % 2 = z % 2 := by
              intro z
              rcases int_div_mod_rep z 2 (by omega) with ⟨q, r, hdiv, hr0, hr2⟩
              have h2 : ((2 : Nat) : Int) = 2 := rfl
              rw [h2] at hdiv
              have hr01 : r = 0 ∨ r = 1 := by omega
              rcases hr01 with rfl | rfl
              · rw [hdiv, Int.zero_add]; have hq2 : (q * 2) * (q * 2) = 2 * (2 * q * q) := by ac_rfl
                rw [hq2]; omega
              · rw [hdiv]
                have hq2 : (1 + q * 2) * (1 + q * 2) = 2 * (2 * q * q + 2 * q) + 1 := by
                  simp only [Int.add_mul, Int.mul_add]
                  have hqq : (q * 2) * (q * 2) = 2 * (2 * q * q) := by ac_rfl
                  rw [hqq]; omega
                rw [hq2]; omega
            have ha2 := hmod2 a; have hb2 := hmod2 b; have hc2 := hmod2 c; have hd2 := hmod2 d
            have hpar : (a % 2 + b % 2 + c % 2 + d % 2) % 2 = 0 := by omega
            have hstep : ∃ a' b' c' d' : Int, a' * a' + b' * b' + c' * c' + d' * d' = (k : Int) * (p : Int) := by
              by_cases hab : a % 2 = b % 2
              · exact hpair_step a b c d habcd (by omega) (by omega)
              · by_cases hac : a % 2 = c % 2
                · exact hpair_step a c b d (by omega) (by omega) (by omega)
                · exact hpair_step a d b c (by omega) (by omega) (by omega)
            exact ih k hk_lt hk_pos (by omega) hstep
          · -- Odd m ≥ 3
            have hm3 : 3 ≤ m := by omega
            have hm_odd : m % 2 = 1 := by omega
            rcases int_centered_mod a m hm_pos hm_odd with ⟨x1, q1, ha_eq, _, hx1_lt⟩
            rcases int_centered_mod b m hm_pos hm_odd with ⟨x2, q2, hb_eq, _, hx2_lt⟩
            rcases int_centered_mod c m hm_pos hm_odd with ⟨x3, q3, hc_eq, _, hx3_lt⟩
            rcases int_centered_mod d m hm_pos hm_odd with ⟨x4, q4, hd_eq, _, hx4_lt⟩
            have hsq_mod : ∀ z x q : Int, z = x + q * (m : Int) →
                z * z - x * x = (m : Int) * (2 * x * q + q * q * (m : Int)) := by
              intro z x q hz
              rw [hz]; simp only [Int.add_mul, Int.mul_add]
              have c1 : x * (q * (m : Int)) = (m : Int) * (x * q) := by ac_rfl
              have c2 : (q * (m : Int)) * x = (m : Int) * (x * q) := by ac_rfl
              have c3 : (q * (m : Int)) * (q * (m : Int)) = (m : Int) * (q * q * (m : Int)) := by ac_rfl
              have h2x : (m : Int) * (x * q) + (m : Int) * (x * q) = (m : Int) * (2 * x * q) := by
                rw [← Int.mul_add, ← Int.two_mul]; ac_rfl
              rw [c1, c2, c3, ← Int.add_assoc (x * x + (m : Int) * (x * q)),
                Int.add_assoc (x * x) ((m : Int) * (x * q)), h2x]; omega
            have hs1 := hsq_mod a x1 q1 ha_eq
            have hs2 := hsq_mod b x2 q2 hb_eq
            have hs3 := hsq_mod c x3 q3 hc_eq
            have hs4 := hsq_mod d x4 q4 hd_eq
            have hs1' : a * a - x1 * x1 = 2 * x1 * q1 * (m : Int) + q1 * q1 * (m : Int) * (m : Int) := by
              rw [hs1, Int.mul_add, Int.mul_comm (m : Int) (2 * x1 * q1),
                Int.mul_comm (m : Int) (q1 * q1 * (m : Int)), Int.mul_assoc]
            have hs2' : b * b - x2 * x2 = 2 * x2 * q2 * (m : Int) + q2 * q2 * (m : Int) * (m : Int) := by
              rw [hs2, Int.mul_add, Int.mul_comm (m : Int) (2 * x2 * q2),
                Int.mul_comm (m : Int) (q2 * q2 * (m : Int)), Int.mul_assoc]
            have hs3' : c * c - x3 * x3 = 2 * x3 * q3 * (m : Int) + q3 * q3 * (m : Int) * (m : Int) := by
              rw [hs3, Int.mul_add, Int.mul_comm (m : Int) (2 * x3 * q3),
                Int.mul_comm (m : Int) (q3 * q3 * (m : Int)), Int.mul_assoc]
            have hs4' : d * d - x4 * x4 = 2 * x4 * q4 * (m : Int) + q4 * q4 * (m : Int) * (m : Int) := by
              rw [hs4, Int.mul_add, Int.mul_comm (m : Int) (2 * x4 * q4),
                Int.mul_comm (m : Int) (q4 * q4 * (m : Int)), Int.mul_assoc]
            have hsum_x : ∃ r : Int, x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = r * (m : Int) := by
              refine ⟨(p : Int) - (2 * x1 * q1 + q1 * q1 * (m : Int) + (2 * x2 * q2 + q2 * q2 * (m : Int)) +
                (2 * x3 * q3 + q3 * q3 * (m : Int)) + (2 * x4 * q4 + q4 * q4 * (m : Int))), ?_⟩
              rw [Int.sub_mul, Int.mul_comm (p : Int) (m : Int), ← habcd]
              simp only [Int.add_mul]
              rw [← hs1', ← hs2', ← hs3', ← hs4']; omega
            rcases hsum_x with ⟨r, hr⟩
            have hsq_nn : ∀ z : Int, 0 ≤ z * z := int_mul_self_nonneg
            have hx_nn : 0 ≤ x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 := by
              have := hsq_nn x1; have := hsq_nn x2; have := hsq_nn x3; have := hsq_nn x4; omega
            have hr_nn : 0 ≤ r := by
              by_cases hneg : r < 0
              · have : r * (m : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg (by omega)
                omega
              · omega
            have hr_ne0 : r ≠ 0 := by
              intro hr0; subst hr0; simp at hr
              have : x1 * x1 = 0 ∧ x2 * x2 = 0 ∧ x3 * x3 = 0 ∧ x4 * x4 = 0 := by
                have := hsq_nn x1; have := hsq_nn x2; have := hsq_nn x3; have := hsq_nn x4; omega
              have hz : ∀ z : Int, z * z = 0 → z = 0 := fun z hz => by
                rcases Int.mul_eq_zero.mp hz with h | h <;> exact h
              have hx1_0 := hz x1 this.1; have hx2_0 := hz x2 this.2.1
              have hx3_0 := hz x3 this.2.2.1; have hx4_0 := hz x4 this.2.2.2
              rw [hx1_0, Int.zero_add] at ha_eq
              rw [hx2_0, Int.zero_add] at hb_eq
              rw [hx3_0, Int.zero_add] at hc_eq
              rw [hx4_0, Int.zero_add] at hd_eq
              have hdvd_p : (m : Int) ∣ (p : Int) := by
                refine ⟨q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4, ?_⟩
                have hleft : (m : Int) * (p : Int) = (m : Int) * ((m : Int) * (q1 * q1 + q2 * q2 + q3 * q3 + q4 * q4)) := by
                  rw [← habcd, ha_eq, hb_eq, hc_eq, hd_eq]
                  have s : ∀ q : Int, (q * (m : Int)) * (q * (m : Int)) = (m : Int) * ((m : Int) * (q * q)) := by
                    intro q; ac_rfl
                  simp only [s, Int.mul_add]
                exact Int.eq_of_mul_eq_mul_left (by omega) hleft
              have hm_dvd_p : m ∣ p := Int.ofNat_dvd.mp hdvd_p
              rcases hp.2 m hm_dvd_p with h1 | h2
              · omega
              · omega
            have hr_lt : r.natAbs < m := by
              have hbnd : ∀ z : Int, 2 * z.natAbs < m → 4 * (z * z) < (m : Int) * (m : Int) := by
                intro z hz
                have h2z : (2 * (z.natAbs : Int)) * (2 * (z.natAbs : Int)) = 4 * (z * z) := by
                  rw [← int_natAbs_sq z]; ac_rfl
                have hlt1 : 2 * (z.natAbs : Int) < (m : Int) := by omega
                have hnn : 0 ≤ 2 * (z.natAbs : Int) := by omega
                have hmul1 : (2 * (z.natAbs : Int)) * (2 * (z.natAbs : Int)) ≤ (m : Int) * (2 * (z.natAbs : Int)) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) hnn
                have hmul2 : (m : Int) * (2 * (z.natAbs : Int)) < (m : Int) * (m : Int) :=
                  Int.mul_lt_mul_of_pos_left hlt1 (by omega)
                omega
              have hb1 := hbnd x1 hx1_lt; have hb2 := hbnd x2 hx2_lt
              have hb3 := hbnd x3 hx3_lt; have hb4 := hbnd x4 hx4_lt
              have h4rm : 4 * (r * (m : Int)) < 4 * ((m : Int) * (m : Int)) := by omega
              have hrm_lt : r * (m : Int) < (m : Int) * (m : Int) := by omega
              have hr_lt_int : r < (m : Int) := by
                by_cases hge : (m : Int) ≤ r
                · have : (m : Int) * (m : Int) ≤ r * (m : Int) := Int.mul_le_mul_of_nonneg_right hge (by omega)
                  omega
                · omega
              omega
            -- Apply Euler four-square identity and divide each component by `m`
            let y1 := a * x1 + b * x2 + c * x3 + d * x4
            let y2 := a * x2 - b * x1 + c * x4 - d * x3
            let y3 := a * x3 - b * x4 - c * x1 + d * x2
            let y4 := a * x4 + b * x3 - c * x2 - d * x1
            have heuler := euler_four_square_identity a b c d x1 x2 x3 x4
            rw [habcd, hr] at heuler
            have hy1_dvd : (m : Int) ∣ y1 := by
              refine ⟨r + q1 * x1 + q2 * x2 + q3 * x3 + q4 * x4, ?_⟩
              dsimp [y1]; rw [ha_eq, hb_eq, hc_eq, hd_eq]
              simp only [Int.add_mul]
              have s : ∀ q x : Int, (q * (m : Int)) * x = (m : Int) * (q * x) := by intro q x; ac_rfl
              rw [s q1 x1, s q2 x2, s q3 x3, s q4 x4]
              have hsum4 : x1 * x1 + (m : Int) * (q1 * x1) + (x2 * x2 + (m : Int) * (q2 * x2)) +
                  (x3 * x3 + (m : Int) * (q3 * x3)) + (x4 * x4 + (m : Int) * (q4 * x4)) =
                  (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) +
                  ((m : Int) * (q1 * x1) + (m : Int) * (q2 * x2) + (m : Int) * (q3 * x3) + (m : Int) * (q4 * x4)) := by omega
              rw [hsum4, hr, Int.mul_comm r (m : Int)]
              simp only [Int.mul_add]; omega
            have hy2_dvd : (m : Int) ∣ y2 := by
              refine ⟨q1 * x2 - q2 * x1 + q3 * x4 - q4 * x3, ?_⟩
              dsimp [y2]; rw [ha_eq, hb_eq, hc_eq, hd_eq]
              simp only [Int.add_mul]
              have s : ∀ q x : Int, (q * (m : Int)) * x = (m : Int) * (q * x) := by intro q x; ac_rfl
              have cx : x1 * x2 = x2 * x1 := Int.mul_comm x1 x2
              have cy : x3 * x4 = x4 * x3 := Int.mul_comm x3 x4
              rw [s q1 x2, s q2 x1, s q3 x4, s q4 x3, cx, cy]
              simp only [Int.mul_add, Int.mul_sub]; omega
            have hy3_dvd : (m : Int) ∣ y3 := by
              refine ⟨q1 * x3 - q2 * x4 - q3 * x1 + q4 * x2, ?_⟩
              dsimp [y3]; rw [ha_eq, hb_eq, hc_eq, hd_eq]
              simp only [Int.add_mul]
              have s : ∀ q x : Int, (q * (m : Int)) * x = (m : Int) * (q * x) := by intro q x; ac_rfl
              have cx : x1 * x3 = x3 * x1 := Int.mul_comm x1 x3
              have cy : x2 * x4 = x4 * x2 := Int.mul_comm x2 x4
              rw [s q1 x3, s q2 x4, s q3 x1, s q4 x2, cx, cy]
              simp only [Int.mul_add, Int.mul_sub]; omega
            have hy4_dvd : (m : Int) ∣ y4 := by
              refine ⟨q1 * x4 + q2 * x3 - q3 * x2 - q4 * x1, ?_⟩
              dsimp [y4]; rw [ha_eq, hb_eq, hc_eq, hd_eq]
              simp only [Int.add_mul]
              have s : ∀ q x : Int, (q * (m : Int)) * x = (m : Int) * (q * x) := by intro q x; ac_rfl
              have cx : x1 * x4 = x4 * x1 := Int.mul_comm x1 x4
              have cy : x2 * x3 = x3 * x2 := Int.mul_comm x2 x3
              rw [s q1 x4, s q2 x3, s q3 x2, s q4 x1, cx, cy]
              simp only [Int.mul_add, Int.mul_sub]; omega
            rcases hy1_dvd with ⟨z1, hz1⟩; rcases hy2_dvd with ⟨z2, hz2⟩
            rcases hy3_dvd with ⟨z3, hz3⟩; rcases hy4_dvd with ⟨z4, hz4⟩
            have hmul_eq : ((m : Int) * (m : Int)) * ((r.natAbs : Int) * (p : Int)) =
                ((m : Int) * (m : Int)) * (z1 * z1 + z2 * z2 + z3 * z3 + z4 * z4) := by
              have hr_eq : (r.natAbs : Int) = r := by omega
              rw [hr_eq]
              have hl : ((m : Int) * (m : Int)) * (r * (p : Int)) = ((m : Int) * (p : Int)) * (r * (m : Int)) := by ac_rfl
              have hsq : ∀ z : Int, ((m : Int) * z) * ((m : Int) * z) = ((m : Int) * (m : Int)) * (z * z) := by
                intro z; ac_rfl
              rw [hl, heuler, show (a * x1 + b * x2 + c * x3 + d * x4) * (a * x1 + b * x2 + c * x3 + d * x4) +
                  (a * x2 - b * x1 + c * x4 - d * x3) * (a * x2 - b * x1 + c * x4 - d * x3) +
                  (a * x3 - b * x4 - c * x1 + d * x2) * (a * x3 - b * x4 - c * x1 + d * x2) +
                  (a * x4 + b * x3 - c * x2 - d * x1) * (a * x4 + b * x3 - c * x2 - d * x1) =
                  y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 from rfl]
              rw [hz1, hz2, hz3, hz4, hsq z1, hsq z2, hsq z3, hsq z4]
              simp only [Int.mul_add]
            have hcancel := Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega) (by omega)) hmul_eq
            exact ih r.natAbs hr_lt (by omega) (by omega) ⟨z1, z2, z3, z4, hcancel.symm⟩
    exact hdescent m0 hm0_pos hm0_lt ⟨(x0 : Int), (y0 : Int), 1, 0, by
      have h0' : ((x0 * x0 + y0 * y0 + 1 : Nat) : Int) = ((m0 * p : Nat) : Int) := congrArg Int.ofNat h0
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at h0'
      omega⟩

/-- **Theorem 1 (Lagrange's Four-Square Theorem)**:
    Every natural number is a sum of four squares. -/
theorem lagrange_four_squares (n : Nat) :
    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, 0, 0, 0, rfl⟩
    · by_cases hm1 : m = 1
      · subst hm1; exact ⟨1, 0, 0, 0, rfl⟩
      · rcases exists_prime_factor (by omega : 2 ≤ m) with ⟨p, hpp, hpm⟩
        rcases prime_four_squares hpp with ⟨a1, b1, c1, d1, hp_eq⟩
        rcases hpm with ⟨q, hq⟩
        have hp_ge2 : 2 ≤ p := hpp.1
        have hq_pos : 1 ≤ q := by
          by_cases hq0 : q = 0
          · subst hq0; simp at hq; omega
          · omega
        have hq_lt : q < m := by
          have : q * 2 ≤ q * p := Nat.mul_le_mul_left q hp_ge2
          rw [Nat.mul_comm q p] at this
          omega
        rcases ih q hq_lt with ⟨a2, b2, c2, d2, hq_eq⟩
        have heuler := euler_four_square_identity (a1 : Int) (b1 : Int) (c1 : Int) (d1 : Int)
          (a2 : Int) (b2 : Int) (c2 : Int) (d2 : Int)
        let y1 := (a1 : Int) * a2 + b1 * b2 + c1 * c2 + d1 * d2
        let y2 := (a1 : Int) * b2 - b1 * a2 + c1 * d2 - d1 * c2
        let y3 := (a1 : Int) * c2 - b1 * d2 - c1 * a2 + d1 * b2
        let y4 := (a1 : Int) * d2 + b1 * c2 - c1 * b2 - d1 * a2
        refine ⟨y1.natAbs, y2.natAbs, y3.natAbs, y4.natAbs, ?_⟩
        apply Int.ofNat.inj
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
        rw [int_natAbs_sq y1, int_natAbs_sq y2, int_natAbs_sq y3, int_natAbs_sq y4, ← heuler]
        have hp_int : ((a1 : Int) * a1 + b1 * b1 + c1 * c1 + d1 * d1) = (p : Int) := by
          have := congrArg Int.ofNat hp_eq
          simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using this
        have hq_int : ((a2 : Int) * a2 + b2 * b2 + c2 * c2 + d2 * d2) = (q : Int) := by
          have := congrArg Int.ofNat hq_eq
          simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using this
        have hm_int : (p : Int) * (q : Int) = (m : Int) := by
          have := congrArg Int.ofNat hq.symm
          simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using this
        rw [hp_int, hq_int, hm_int]

/-! ## Part 2: Aubry–Davenport–Cassels Descent & Mod-4 Sum-of-Two-Squares Obstruction -/

/-- **Theorem 2 (Aubry–Davenport–Cassels Descent)**:
    If `n * d² = u² + v²` in `ℤ` with `d ≥ 1`, then `n = a² + b²` in `ℕ`. -/
theorem rat_sum_two_sq_implies_int (n d : Nat) (hd : 0 < d) (u v : Int)
    (h : (n : Int) * (d : Int) * (d : Int) = u * u + v * v) :
    ∃ a b : Nat, a * a + b * b = n := by
  induction d using Nat.strongRecOn generalizing u v with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨u.natAbs, v.natAbs, ?_⟩
      have hn : ((u.natAbs * u.natAbs + v.natAbs * v.natAbs : Nat) : Int) = (n : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, int_natAbs_sq u, int_natAbs_sq v, ← h,
          Int.natCast_one, Int.mul_one]
      exact Int.ofNat.inj hn
    · have hd2 : 2 ≤ d := by omega
      have hround : ∀ z : Int, ∃ q r : Int, z = q * (d : Int) + r ∧ 2 * Int.natAbs r ≤ d := by
        intro z
        rcases int_div_mod_rep z d (by omega) with ⟨q, rem, hdiv, hrem0, hremd⟩
        by_cases h2 : 2 * rem ≤ (d : Int)
        · exact ⟨q, rem, by omega, by omega⟩
        · refine ⟨q + 1, rem - (d : Int), ?_, ?_⟩
          · rw [Int.add_mul, Int.one_mul]; omega
          · omega
      rcases hround u with ⟨q1, r1, hu_eq, hr1_le⟩
      rcases hround v with ⟨q2, r2, hv_eq, hr2_le⟩
      by_cases hr_zero : r1 = 0 ∧ r2 = 0
      · rcases hr_zero with ⟨hr10, hr20⟩
        rw [hr10, Int.add_zero] at hu_eq
        rw [hr20, Int.add_zero] at hv_eq
        refine ⟨q1.natAbs, q2.natAbs, ?_⟩
        apply Int.ofNat.inj
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
        rw [int_natAbs_sq q1, int_natAbs_sq q2]
        have hmul : ((d : Int) * (d : Int)) * (q1 * q1 + q2 * q2) = ((d : Int) * (d : Int)) * (n : Int) := by
          have s : ∀ q : Int, (q * (d : Int)) * (q * (d : Int)) = ((d : Int) * (d : Int)) * (q * q) := by
            intro q; ac_rfl
          rw [Int.mul_add, ← s q1, ← s q2, ← hu_eq, ← hv_eq, ← h]
          ac_rfl
        exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega) (by omega)) hmul
      · -- `0 < r1^2 + r2^2 = m * d` with `0 < m < d`
        let k : Int := q1 * q1 + q2 * q2 - (n : Int)
        let m_int : Int := -(k * (d : Int) + 2 * (q1 * r1 + q2 * r2))
        have hu2 : u * u = (q1 * q1) * ((d : Int) * (d : Int)) + 2 * (q1 * r1) * (d : Int) + r1 * r1 := by
          rw [hu_eq]; simp only [Int.add_mul, Int.mul_add]
          have c1 : (q1 * (d : Int)) * (q1 * (d : Int)) = (q1 * q1) * ((d : Int) * (d : Int)) := by ac_rfl
          have c2 : (q1 * (d : Int)) * r1 = (q1 * r1) * (d : Int) := by ac_rfl
          have c3 : r1 * (q1 * (d : Int)) = (q1 * r1) * (d : Int) := by ac_rfl
          have c4 : (q1 * r1) * (d : Int) + (q1 * r1) * (d : Int) = 2 * (q1 * r1) * (d : Int) := by
            rw [← Int.two_mul]; ac_rfl
          rw [c1, c2, c3, Int.add_assoc, ← Int.add_assoc ((q1 * r1) * (d : Int)), c4]; omega
        have hv2 : v * v = (q2 * q2) * ((d : Int) * (d : Int)) + 2 * (q2 * r2) * (d : Int) + r2 * r2 := by
          rw [hv_eq]; simp only [Int.add_mul, Int.mul_add]
          have c1 : (q2 * (d : Int)) * (q2 * (d : Int)) = (q2 * q2) * ((d : Int) * (d : Int)) := by ac_rfl
          have c2 : (q2 * (d : Int)) * r2 = (q2 * r2) * (d : Int) := by ac_rfl
          have c3 : r2 * (q2 * (d : Int)) = (q2 * r2) * (d : Int) := by ac_rfl
          have c4 : (q2 * r2) * (d : Int) + (q2 * r2) * (d : Int) = 2 * (q2 * r2) * (d : Int) := by
            rw [← Int.two_mul]; ac_rfl
          rw [c1, c2, c3, Int.add_assoc, ← Int.add_assoc ((q2 * r2) * (d : Int)), c4]; omega
        have hsum_r_eq : r1 * r1 + r2 * r2 = m_int * (d : Int) := by
          have hkdd : k * ((d : Int) * (d : Int)) = (q1 * q1 + q2 * q2) * ((d : Int) * (d : Int)) -
              (n : Int) * ((d : Int) * (d : Int)) := by
            dsimp [k]; rw [Int.sub_mul]
          have hndd : (n : Int) * (d : Int) * (d : Int) = (n : Int) * ((d : Int) * (d : Int)) := by ac_rfl
          have h1 : (n : Int) * ((d : Int) * (d : Int)) =
              (q1 * q1 + q2 * q2) * ((d : Int) * (d : Int)) + 2 * (q1 * r1 + q2 * r2) * (d : Int) +
                (r1 * r1 + r2 * r2) := by
            rw [← hndd, h, hu2, hv2, Int.add_mul]
            have c1 : 2 * (q1 * r1) * (d : Int) + 2 * (q2 * r2) * (d : Int) =
                2 * (q1 * r1 + q2 * r2) * (d : Int) := by
              rw [Int.mul_add, Int.add_mul]
            omega
          dsimp [m_int]
          rw [Int.neg_mul, Int.add_mul, Int.mul_assoc k (d : Int) (d : Int), hkdd]
          omega
        have hr_pos : 0 < r1 * r1 + r2 * r2 := by
          have h1 : 0 ≤ r1 * r1 := int_mul_self_nonneg r1
          have h2 : 0 ≤ r2 * r2 := int_mul_self_nonneg r2
          by_cases h0 : r1 * r1 + r2 * r2 = 0
          · exfalso
            have hz1 : r1 * r1 = 0 := by omega
            have hz2 : r2 * r2 = 0 := by omega
            have hr10 : r1 = 0 := by rcases Int.mul_eq_zero.mp hz1 with a | a <;> exact a
            have hr20 : r2 = 0 := by rcases Int.mul_eq_zero.mp hz2 with a | a <;> exact a
            exact hr_zero ⟨hr10, hr20⟩
          · omega
        have hm_pos : 0 < m_int := by
          by_cases hle : m_int ≤ 0
          · have : m_int * (d : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
            omega
          · omega
        have hm_lt : m_int.natAbs < d := by
          have hsq_bnd : ∀ z : Int, 2 * z.natAbs ≤ d → 4 * (z * z) ≤ (d : Int) * (d : Int) := by
            intro z hz
            have h4 : 4 * (z * z) = (2 * (z.natAbs : Int)) * (2 * (z.natAbs : Int)) := by
              rw [← int_natAbs_sq z]; ac_rfl
            have hle : (2 * (z.natAbs : Int)) * (2 * (z.natAbs : Int)) ≤ (d : Int) * (d : Int) := by
              have h1 : (2 * (z.natAbs : Int)) * (2 * (z.natAbs : Int)) ≤ (d : Int) * (2 * (z.natAbs : Int)) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              have h2 : (d : Int) * (2 * (z.natAbs : Int)) ≤ (d : Int) * (d : Int) :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              omega
            omega
          have hb1 := hsq_bnd r1 hr1_le
          have hb2 := hsq_bnd r2 hr2_le
          have h4md : 4 * (m_int * (d : Int)) ≤ 2 * ((d : Int) * (d : Int)) := by omega
          have hmd_lt : m_int * (d : Int) < (d : Int) * (d : Int) := by
            have hdd : 0 < (d : Int) * (d : Int) := Int.mul_pos (by omega) (by omega)
            omega
          have hm_lt_int : m_int < (d : Int) := by
            by_cases hge : (d : Int) ≤ m_int
            · have : (d : Int) * (d : Int) ≤ m_int * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right hge (by omega)
              omega
            · omega
          omega
        -- Secant transformation: `u' = m_int * q1 + k * r1`, `v' = m_int * q2 + k * r2`
        let u' : Int := m_int * q1 + k * r1
        let v' : Int := m_int * q2 + k * r2
        have hsecant : (n : Int) * (m_int.natAbs : Int) * (m_int.natAbs : Int) = u' * u' + v' * v' := by
          have hm_abs : (m_int.natAbs : Int) = m_int := by omega
          rw [hm_abs]
          have hq_sq : q1 * q1 + q2 * q2 = (n : Int) + k := by dsimp [k]; omega
          have hdot : 2 * (q1 * r1 + q2 * r2) = -m_int - k * (d : Int) := by
            dsimp [m_int]; omega
          have he1 : u' * u' + v' * v' =
              m_int * m_int * (q1 * q1 + q2 * q2) + 2 * m_int * k * (q1 * r1 + q2 * r2) +
                k * k * (r1 * r1 + r2 * r2) := by
            dsimp [u', v']
            simp only [Int.add_mul, Int.mul_add]
            have s1 : (m_int * q1) * (m_int * q1) + (m_int * q2) * (m_int * q2) =
                m_int * m_int * (q1 * q1 + q2 * q2) := by
              rw [Int.mul_add]; congr 1 <;> ac_rfl
            have s2 : (k * r1) * (k * r1) + (k * r2) * (k * r2) =
                k * k * (r1 * r1 + r2 * r2) := by
              rw [Int.mul_add]; congr 1 <;> ac_rfl
            have s3 : (m_int * q1) * (k * r1) = m_int * k * (q1 * r1) := by ac_rfl
            have s4 : (k * r1) * (m_int * q1) = m_int * k * (q1 * r1) := by ac_rfl
            have s5 : (m_int * q2) * (k * r2) = m_int * k * (q2 * r2) := by ac_rfl
            have s6 : (k * r2) * (m_int * q2) = m_int * k * (q2 * r2) := by ac_rfl
            rw [s3, s4, s5, s6]
            have s7 : m_int * k * (q1 * r1) + m_int * k * (q1 * r1) +
                (m_int * k * (q2 * r2) + m_int * k * (q2 * r2)) =
                2 * m_int * k * (q1 * r1 + q2 * r2) := by
              rw [← Int.two_mul (m_int * k * (q1 * r1)), ← Int.two_mul (m_int * k * (q2 * r2))]
              have h1 : 2 * (m_int * k * (q1 * r1)) + 2 * (m_int * k * (q2 * r2)) =
                  (2 * m_int * k) * (q1 * r1) + (2 * m_int * k) * (q2 * r2) := by
                have a1 : 2 * (m_int * k * (q1 * r1)) = (2 * m_int * k) * (q1 * r1) := by ac_rfl
                have a2 : 2 * (m_int * k * (q2 * r2)) = (2 * m_int * k) * (q2 * r2) := by ac_rfl
                rw [a1, a2]
              rw [h1, ← Int.mul_add]
            have hu_sum : (m_int * q1) * (m_int * q1) + (m_int * k) * (q1 * r1) +
                ((m_int * k) * (q1 * r1) + (k * r1) * (k * r1)) +
                ((m_int * q2) * (m_int * q2) + (m_int * k) * (q2 * r2) +
                ((m_int * k) * (q2 * r2) + (k * r2) * (k * r2))) =
                ((m_int * q1) * (m_int * q1) + (m_int * q2) * (m_int * q2)) +
                (m_int * k * (q1 * r1) + m_int * k * (q1 * r1) +
                  (m_int * k * (q2 * r2) + m_int * k * (q2 * r2))) +
                ((k * r1) * (k * r1) + (k * r2) * (k * r2)) := by omega
            rw [hu_sum, s1, s2, s7, Int.mul_add (m_int * m_int), Int.mul_add (2 * m_int * k), Int.mul_add (k * k)]
          rw [he1, hq_sq, hsum_r_eq]
          have hmid : 2 * m_int * k * (q1 * r1 + q2 * r2) = (m_int * k) * (2 * (q1 * r1 + q2 * r2)) := by ac_rfl
          rw [hmid, hdot]
          have h1 : m_int * m_int * ((n : Int) + k) = m_int * m_int * (n : Int) + m_int * m_int * k := by
            rw [Int.mul_add]
          have h2 : (m_int * k) * (-m_int - k * (d : Int)) = -(m_int * m_int * k) - k * k * (m_int * (d : Int)) := by
            have c1 : (m_int * k) * m_int = m_int * m_int * k := by ac_rfl
            have c2 : (m_int * k) * (k * (d : Int)) = k * k * (m_int * (d : Int)) := by ac_rfl
            have nm1 : (m_int * k) * (-m_int) = -((m_int * k) * m_int) := Int.mul_neg _ _
            have nm2 : (m_int * k) * (-(k * (d : Int))) = -((m_int * k) * (k * (d : Int))) := Int.mul_neg _ _
            rw [Int.sub_eq_add_neg, Int.mul_add, nm1, nm2, c1, c2, Int.sub_eq_add_neg]
          rw [h1, h2]
          have c3 : (n : Int) * m_int * m_int = m_int * m_int * (n : Int) := by ac_rfl
          rw [c3]; omega
        exact ih m_int.natAbs hm_lt (by omega) u' v' hsecant

private def modPow (a e p : Nat) : Nat :=
  match e with
  | 0 => 1 % p
  | e' + 1 => (a * modPow a e' p) % p

private theorem modPow_mod_self (a e p : Nat) : modPow a e p % p = modPow a e p := by
  cases e with
  | zero => exact Nat.mod_mod _ _
  | succ _ => exact Nat.mod_mod _ _

private theorem modPow_mul (a e1 e2 p : Nat) :
    modPow a (e1 + e2) p = (modPow a e1 p * modPow a e2 p) % p := by
  induction e1 with
  | zero =>
    simp only [Nat.zero_add, modPow]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, modPow_mod_self]
  | succ k ih =>
    simp only [Nat.succ_add, modPow]
    rw [ih, Nat.mul_mod a ((modPow a k p * modPow a e2 p) % p), Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_assoc, Nat.mul_mod (a * modPow a k p) (modPow a e2 p), modPow_mod_self]

private theorem modPow_mul_base (a b e p : Nat) :
    modPow (a * b) e p = (modPow a e p * modPow b e p) % p := by
  induction e with
  | zero =>
    simp only [modPow]
    rw [← Nat.mul_mod 1 1 p, Nat.one_mul]
  | succ k ih =>
    simp only [modPow]
    rw [ih, Nat.mul_mod (a * b), Nat.mod_mod, ← Nat.mul_mod]
    have hcomm : a * b * (modPow a k p * modPow b k p) = (a * modPow a k p) * (b * modPow b k p) := by ac_rfl
    rw [hcomm, Nat.mul_mod (a * modPow a k p) (b * modPow b k p)]

private theorem modPow_pow (a e1 e2 p : Nat) :
    modPow (modPow a e1 p) e2 p = modPow a (e1 * e2) p := by
  induction e2 with
  | zero => simp [modPow]
  | succ k ih =>
    simp only [modPow, Nat.mul_succ]
    rw [ih, ← modPow_mul, Nat.add_comm (e1 * k) e1]

private theorem modPow_mod (a e p : Nat) : modPow (a % p) e p = modPow a e p := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [modPow]; rw [ih, Nat.mul_mod (a % p), Nat.mod_mod, ← Nat.mul_mod]

private theorem perm_foldl_mul {α : Type} (l1 l2 : List α) (f : α → Nat)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (hdec : DecidableEq α) :
    (l1.map f).foldl (· * ·) 1 = (l2.map f).foldl (· * ·) 1 := by
  have hcomm_acc : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· * ·) acc = acc * xs.foldl (· * ·) 1 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons u xs' ih =>
      intro acc; simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (acc * u), ih u, Nat.mul_assoc]
  have herase_prod : ∀ (xs : List α) (a : α), a ∈ xs → xs.Nodup →
      (xs.map f).foldl (· * ·) 1 = f a * ((xs.erase a).map f).foldl (· * ·) 1 := by
    intro xs a ha hnd
    induction xs with
    | nil => cases ha
    | cons x xs' ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at ha
      by_cases hax : x = a
      · subst hax
        simp only [List.erase_cons_head, List.map_cons, List.foldl_cons, Nat.one_mul]
        exact hcomm_acc (xs'.map f) (f x)
      · have hax' : a ≠ x := fun h => hax h.symm
        have ha' : a ∈ xs' := by rcases ha with h | h; exact absurd h.symm hax; exact h
        simp only [List.erase_cons_tail (fun h => hax (beq_iff_eq.mp h)), List.map_cons,
          List.foldl_cons, Nat.one_mul]
        rw [hcomm_acc (xs'.map f) (f x), hcomm_acc ((xs'.erase a).map f) (f x), ih ha' hnd.2]
        ac_rfl
  induction l1 generalizing l2 with
  | nil =>
    have : l2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => (heq x).mpr hx |> List.not_mem_nil)
    subst this; rfl
  | cons a t1 ih =>
    simp only [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp List.mem_cons_self
    have hprod2 := herase_prod l2 a ha2 h2
    have hnd2' : (l2.erase a).Nodup := h2.erase a
    have heq' : ∀ x, x ∈ t1 ↔ x ∈ l2.erase a := by
      intro x; constructor
      · intro hx
        have hne : x ≠ a := fun h => h1.1 (h ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr ((heq x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hx2 := (heq x).mpr (List.mem_of_mem_erase hx)
        rcases List.mem_cons.mp hx2 with rfl | hx1
        · exact absurd hx (List.Nodup.not_mem_erase h2)
        · exact hx1
    have ih_res := ih (l2.erase a) h1.2 hnd2' heq'
    simp only [List.map_cons, List.foldl_cons, Nat.one_mul]
    rw [hcomm_acc (t1.map f) (f a), ih_res, ← hprod2]

private theorem fermat_little_mod {a p : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) :
    modPow a (p - 1) p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  let nz := (List.range (p - 1)).map (· + 1)
  have hnz_mem : ∀ x, x ∈ nz ↔ (1 ≤ x ∧ x < p) := by
    intro x; dsimp [nz]; rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [List.mem_range] at hk; omega
    · intro ⟨h1, h2⟩; refine ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hnz_nd : nz.Nodup := by
    apply list_nodup_map_on
    · intro x _ y _ h; omega
    · exact List.nodup_range
  let f : Nat → Nat := fun x => (a * x) % p
  have hf_mem : ∀ x ∈ nz, f x ∈ nz := by
    intro x hx
    rw [hnz_mem] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_cases h0 : (a * x) % p = 0
    · exfalso
      have hdvd : p ∣ a * x := Nat.dvd_of_mod_eq_zero h0
      rcases dvd_of_prime_dvd_mul hp hdvd with hda | hdx
      · exact ha hda
      · have := Nat.le_of_dvd (by omega) hdx; omega
    · exact Nat.pos_of_ne_zero h0
  have hf_inj : ∀ x1 ∈ nz, ∀ x2 ∈ nz, f x1 = f x2 → x1 = x2 := by
    intro x1 hx1 x2 hx2 heq
    rw [hnz_mem] at hx1 hx2
    by_cases hle : x1 ≤ x2
    · by_cases hlt : x1 = x2
      · exact hlt
      · exfalso
        have hdvd : p ∣ a * (x2 - x1) := by
          apply Nat.dvd_of_mod_eq_zero
          have hsub : a * x2 - a * x1 = a * (x2 - x1) := (Nat.mul_sub_left_distrib a x2 x1).symm
          have hle2 : a * x1 ≤ a * x2 := Nat.mul_le_mul_left a hle
          rw [← hsub]
          have hq : a * x2 = (a * x2 - a * x1) + a * x1 := by omega
          have heq2 : ((a * x2 - a * x1) + a * x1) % p = (a * x1) % p := hq ▸ heq.symm
          rw [Nat.add_mod] at heq2
          have h1 : (a * x1) % p < p := Nat.mod_lt _ (by omega)
          have h2 : (a * x2 - a * x1) % p < p := Nat.mod_lt _ (by omega)
          by_cases hsum : (a * x2 - a * x1) % p + (a * x1) % p < p
          · rw [Nat.mod_eq_of_lt hsum] at heq2; omega
          · have hsub2 : (a * x2 - a * x1) % p + (a * x1) % p - p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2] at heq2; omega
        rcases dvd_of_prime_dvd_mul hp hdvd with hda | hdx
        · exact ha hda
        · have := Nat.le_of_dvd (by omega) hdx; omega
    · exfalso
      have hle2 : x2 ≤ x1 := by omega
      have hdvd : p ∣ a * (x1 - x2) := by
        apply Nat.dvd_of_mod_eq_zero
        have hsub : a * x1 - a * x2 = a * (x1 - x2) := (Nat.mul_sub_left_distrib a x1 x2).symm
        have hle3 : a * x2 ≤ a * x1 := Nat.mul_le_mul_left a hle2
        rw [← hsub]
        have hq : a * x1 = (a * x1 - a * x2) + a * x2 := by omega
        have heq2 : ((a * x1 - a * x2) + a * x2) % p = (a * x2) % p := hq ▸ heq
        rw [Nat.add_mod] at heq2
        have h1 : (a * x2) % p < p := Nat.mod_lt _ (by omega)
        have h2 : (a * x1 - a * x2) % p < p := Nat.mod_lt _ (by omega)
        by_cases hsum : (a * x1 - a * x2) % p + (a * x2) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at heq2; omega
        · have hsub2 : (a * x1 - a * x2) % p + (a * x2) % p - p < p := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2] at heq2; omega
      rcases dvd_of_prime_dvd_mul hp hdvd with hda | hdx
      · exact ha hda
      · have := Nat.le_of_dvd (by omega) hdx; omega
  have hmap_nd : (nz.map f).Nodup := list_nodup_map_on hf_inj hnz_nd
  have hmap_iff : ∀ y, y ∈ nz.map f ↔ y ∈ nz := by
    intro y; constructor
    · intro hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf_mem x hx
    · intro hy
      -- `nz.map f` is a Nodup subset of `nz` of equal length, so every element of `nz` is in `nz.map f`!
      apply Classical.byContradiction
      intro hnot
      have hsub : ∀ z ∈ nz.map f, z ∈ nz.erase y := by
        intro z hz
        have hzn := (List.mem_map.mp hz)
        rcases hzn with ⟨x, hx, rfl⟩
        have hne : f x ≠ y := fun heq => hnot (heq ▸ hz)
        exact List.mem_erase_of_ne hne |>.mpr (hf_mem x hx)
      have hle := nodup_subset_length_le (nz.map f) (nz.erase y) hmap_nd hsub
      rw [List.length_map, List.length_erase_of_mem hy] at hle
      have hpos : 0 < nz.length := List.length_pos_of_mem hy
      omega
  have hperm := perm_foldl_mul (nz.map f) nz id hmap_nd hnz_nd hmap_iff inferInstance
  simp only [List.map_id] at hperm
  have hprod_map : ∀ (l : List Nat),
      ((l.map f).foldl (· * ·) 1) % p = (modPow a l.length p * (l.foldl (· * ·) 1)) % p := by
    intro l
    have hcomm_acc : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· * ·) acc = acc * xs.foldl (· * ·) 1 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons u xs' ih =>
        intro acc; simp only [List.foldl_cons, Nat.one_mul]
        rw [ih (acc * u), ih u, Nat.mul_assoc]
    induction l with
    | nil => simp [modPow]
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, List.length_cons, Nat.one_mul, modPow]
      rw [hcomm_acc (xs.map f) (f x), hcomm_acc xs x, Nat.mul_mod (f x), ih]
      dsimp [f]
      rw [Nat.mod_mod, ← Nat.mul_mod]
      have h1 : (a * x) * (modPow a xs.length p * xs.foldl (· * ·) 1) =
          (a * modPow a xs.length p) * (x * xs.foldl (· * ·) 1) := by ac_rfl
      have h2 : ((a * modPow a xs.length p) * (x * xs.foldl (· * ·) 1)) % p =
          (((a * modPow a xs.length p) % p) * (x * xs.foldl (· * ·) 1)) % p := by
        rw [Nat.mul_mod ((a * modPow a xs.length p) % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, h2]
  have hfact_eq := congrArg (· % p) hperm
  rw [hprod_map nz] at hfact_eq
  have hnz_len : nz.length = p - 1 := by dsimp [nz]; rw [List.length_map, List.length_range]
  rw [hnz_len] at hfact_eq
  have hfact_ndvd : ¬ p ∣ nz.foldl (· * ·) 1 := by
    have hgen : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x ∧ x < p) → ¬ p ∣ l.foldl (· * ·) 1 := by
      intro l
      induction l with
      | nil => intro _; intro hd; simp only [List.foldl_nil] at hd; have := Nat.le_of_dvd (by omega) hd; omega
      | cons x xs ih =>
        intro hl hd
        have hcomm_acc : ∀ (ys : List Nat) (acc : Nat), ys.foldl (· * ·) acc = acc * ys.foldl (· * ·) 1 := by
          intro ys
          induction ys with
          | nil => intro acc; simp
          | cons u ys' ihy =>
            intro acc; simp only [List.foldl_cons, Nat.one_mul]
            rw [ihy (acc * u), ihy u, Nat.mul_assoc]
        simp only [List.foldl_cons, Nat.one_mul] at hd
        rw [hcomm_acc xs x] at hd
        have hx := hl x List.mem_cons_self
        rcases dvd_of_prime_dvd_mul hp hd with hdx | hdxs
        · have := Nat.le_of_dvd hx.1 hdx; omega
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hdxs
    exact hgen nz (fun x hx => (hnz_mem x).mp hx)
  have hcop : Nat.Coprime p (nz.foldl (· * ·) 1) := by
    rcases hp.2 (Nat.gcd p (nz.foldl (· * ·) 1)) (Nat.gcd_dvd_left _ _) with h1 | h2
    · exact h1
    · exfalso; exact hfact_ndvd (h2 ▸ Nat.gcd_dvd_right _ _)
  -- `p ∣ (modPow a (p - 1) p - 1) * F` or `F * (modPow a (p - 1) p - 1)`
  have hmp_lt : modPow a (p - 1) p < p := by
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1, modPow]; exact Nat.mod_lt _ (by omega)
  have hdvd_diff : p ∣ (modPow a (p - 1) p * nz.foldl (· * ·) 1) - 1 * nz.foldl (· * ·) 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hm_pos : 1 ≤ modPow a (p - 1) p := by
      by_cases hm0 : modPow a (p - 1) p = 0
      · exfalso
        rw [hm0, Nat.zero_mul, Nat.zero_mod] at hfact_eq
        exact hfact_ndvd (Nat.dvd_of_mod_eq_zero hfact_eq.symm)
      · omega
    have hle : nz.foldl (· * ·) 1 ≤ modPow a (p - 1) p * nz.foldl (· * ·) 1 :=
      Nat.le_mul_of_pos_left _ hm_pos
    rw [Nat.one_mul]
    have hq : modPow a (p - 1) p * nz.foldl (· * ·) 1 =
        (modPow a (p - 1) p * nz.foldl (· * ·) 1 - nz.foldl (· * ·) 1) + nz.foldl (· * ·) 1 := by omega
    have heq2 := hfact_eq
    rw [hq, Nat.add_mod] at heq2
    have ha : (nz.foldl (· * ·) 1) % p < p := Nat.mod_lt _ (by omega)
    have hb : (modPow a (p - 1) p * nz.foldl (· * ·) 1 - nz.foldl (· * ·) 1) % p < p := Nat.mod_lt _ (by omega)
    by_cases hsum : (modPow a (p - 1) p * nz.foldl (· * ·) 1 - nz.foldl (· * ·) 1) % p + (nz.foldl (· * ·) 1) % p < p
    · rw [Nat.mod_eq_of_lt hsum] at heq2; omega
    · have hsub2 : (modPow a (p - 1) p * nz.foldl (· * ·) 1 - nz.foldl (· * ·) 1) % p + (nz.foldl (· * ·) 1) % p - p < p := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2] at heq2; omega
  rw [← Nat.mul_sub_right_distrib] at hdvd_diff
  have hdvd_sub : p ∣ modPow a (p - 1) p - 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd_diff
  have hm_pos : 1 ≤ modPow a (p - 1) p := by
    by_cases hm0 : modPow a (p - 1) p = 0
    · exfalso; rw [hm0, Nat.zero_mul, Nat.zero_mod] at hfact_eq
      exact hfact_ndvd (Nat.dvd_of_mod_eq_zero hfact_eq.symm)
    · omega
  by_cases hm1 : modPow a (p - 1) p = 1
  · exact hm1
  · exfalso; have := Nat.le_of_dvd (by omega) hdvd_sub; omega

/-- **Theorem 3 (Mod-4 Obstruction for Sums of Two Squares)**:
    If a prime `p ≡ 3 (mod 4)` divides `n` with `¬ (p² ∣ n)`, then `n` cannot be a sum
    of two squares. -/
theorem not_sum_two_sq_of_prime_mod4_sqfree (n p : Nat) (hp : IsPrime p)
    (hp4 : p % 4 = 3) (hd : p ∣ n) (hsq : ¬ (p * p ∣ n)) :
    ¬ ∃ a b : Nat, a * a + b * b = n := by
  rintro ⟨a, b, hab⟩
  by_cases ha : p ∣ a
  · have ha2 : p * p ∣ a * a := Nat.mul_dvd_mul ha ha
    have hpd_b2 : p ∣ b * b := by
      have hpa2 : p ∣ a * a := Nat.dvd_trans (Nat.dvd_mul_right p p) ha2
      have hpn : p ∣ a * a + b * b := hab ▸ hd
      exact (Nat.dvd_add_right hpa2).mp hpn
    have hb : p ∣ b := by
      rcases dvd_of_prime_dvd_mul hp hpd_b2 with h | h <;> exact h
    have hb2 : p * p ∣ b * b := Nat.mul_dvd_mul hb hb
    exact hsq (hab ▸ Nat.dvd_add ha2 hb2)
  · have hb : ¬ p ∣ b := by
      intro hb
      have hpb2 : p ∣ b * b := Nat.dvd_trans hb (Nat.dvd_mul_left b b)
      have hpa2 : p ∣ a * a := (Nat.dvd_add_left hpb2).mp (hab ▸ hd)
      rcases dvd_of_prime_dvd_mul hp hpa2 with h | h <;> exact ha h
    have hfa := fermat_little_mod hp ha
    have hfb := fermat_little_mod hp hb
    -- `a^2 ≡ -b^2 (mod p)`, so `(a^2)^((p-1)/2) ≡ (-b^2)^((p-1)/2) (mod p)`.
    -- Wait: `(a^2)^k = a^(2k) = a^(p-1) ≡ 1`, while `(-b^2)^k` mod `p` can be computed via `(p - 1) * b^2`!
    let k := (p - 1) / 2
    have hk_odd : k % 2 = 1 := by omega
    have h2k : 2 * k = p - 1 := by omega
    have ha_mod : (a * a) % p = ((p - 1) * (b * b)) % p := by
      have hp_pos : 0 < p := by omega
      have hdvd_sum : p ∣ a * a + b * b := hab ▸ hd
      have hmod0 : (a * a + b * b) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_sum
      -- `(p - 1) * (b * b) + b * b = p * (b * b)`
      have hpb : (p - 1) * (b * b) + b * b = p * (b * b) := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ p)
        calc (p - 1) * (b * b) + b * b = (p - 1) * (b * b) + 1 * (b * b) := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * (b * b) := (Nat.add_mul (p - 1) 1 (b * b)).symm
          _ = p * (b * b) := by rw [this]
      have h1 : (a * a + b * b) % p = ((p - 1) * (b * b) + b * b) % p := by
        rw [hmod0, hpb, Nat.mul_mod_right]
      have ha_lt : (a * a) % p < p := Nat.mod_lt _ hp_pos
      have hc_lt : ((p - 1) * (b * b)) % p < p := Nat.mod_lt _ hp_pos
      have hb_lt : (b * b) % p < p := Nat.mod_lt _ hp_pos
      rw [Nat.add_mod, Nat.add_mod ((p - 1) * (b * b))] at h1
      by_cases hs1 : (a * a) % p + (b * b) % p < p <;> by_cases hs2 : ((p - 1) * (b * b)) % p + (b * b) % p < p
      · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h1; omega
      · have hle2 : p ≤ ((p - 1) * (b * b)) % p + (b * b) % p := by omega
        have hsub2 : ((p - 1) * (b * b)) % p + (b * b) % p - p < p := by omega
        rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod hle2, Nat.mod_eq_of_lt hsub2] at h1; omega
      · have hle1 : p ≤ (a * a) % p + (b * b) % p := by omega
        have hsub1 : (a * a) % p + (b * b) % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod hle1, Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hs2] at h1; omega
      · have hle1 : p ≤ (a * a) % p + (b * b) % p := by omega
        have hle2 : p ≤ ((p - 1) * (b * b)) % p + (b * b) % p := by omega
        have hsub1 : (a * a) % p + (b * b) % p - p < p := by omega
        have hsub2 : ((p - 1) * (b * b)) % p + (b * b) % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod hle1, Nat.mod_eq_of_lt hsub1, Nat.mod_eq_sub_mod hle2, Nat.mod_eq_of_lt hsub2] at h1; omega
    have hsq_mp : ∀ x, modPow x 2 p = (x * x) % p := by
      intro x
      change (x * ((x * (1 % p)) % p)) % p = (x * x) % p
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hpow := congrArg (fun x => modPow x k p) ha_mod
    rw [← hsq_mp a, modPow_pow, h2k, hfa, modPow_mod, modPow_mul_base,
      ← modPow_mod (b * b) k p, ← hsq_mp b, modPow_pow, h2k, hfb, Nat.mul_one, modPow_mod_self] at hpow
    -- Now `1 = modPow (p - 1) k p % p`. Since `k` is odd, `modPow (p - 1) k p = p - 1`.
    have hneg1 : modPow (p - 1) k p = p - 1 := by
      have hsq1 : ((p - 1) * (p - 1)) % p = 1 := by
        have hid : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
          have hp2 : 2 ≤ p := hp.1
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp2
          have h1 : 2 + t - 1 = t + 1 := by omega
          have h2 : 2 + t - 2 = t := by omega
          rw [h1, h2]
          simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [hid, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hgen : ∀ m : Nat, m % 2 = 1 → modPow (p - 1) m p = p - 1 := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro hm
          by_cases hm1 : m = 1
          · subst hm1; simp [modPow, Nat.mul_one, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
          · have hm3 : 3 ≤ m := by omega
            have hstep : modPow (p - 1) m p =
                ((p - 1) * (((p - 1) * modPow (p - 1) (m - 2) p) % p)) % p := by
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
              rfl
            rw [hstep, ihm (m - 2) (by omega) (by omega), hsq1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
      exact hgen k hk_odd
    rw [hneg1] at hpow
    have hp3 : 3 ≤ p := by omega
    omega



/-! ## Part 3: Lightweight Rational Field `BRRat` & Linear-Form Elimination Engine -/

structure BRRatRep where
  num : Int
  den : Int
  hden : 0 < den

private def brEquiv (a b : BRRatRep) : Prop :=
  a.num * b.den = b.num * a.den

private theorem brEquiv_refl (a : BRRatRep) : brEquiv a a := rfl

private theorem brEquiv_symm {a b : BRRatRep} (h : brEquiv a b) : brEquiv b a := h.symm

private theorem brEquiv_trans {a b c : BRRatRep} (hab : brEquiv a b) (hbc : brEquiv b c) :
    brEquiv a c := by
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (by have := b.hden; omega) h1

private def brSetoid : Setoid BRRatRep where
  r := brEquiv
  iseqv := ⟨brEquiv_refl, brEquiv_symm, brEquiv_trans⟩

abbrev BRRat := Quotient brSetoid

namespace BRRat

def mk (num den : Int) (hden : 0 < den) : BRRat :=
  Quotient.mk brSetoid ⟨num, den, hden⟩

def ofInt (z : Int) : BRRat := mk z 1 (by omega)
def ofNat (n : Nat) : BRRat := ofInt (n : Int)

def add : BRRat → BRRat → BRRat :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_pos a.hden b.hden))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (by
      change brEquiv ⟨a₁.num * b₁.den + b₁.num * a₁.den, a₁.den * b₁.den, _⟩
                     ⟨a₂.num * b₂.den + b₂.num * a₂.den, a₂.den * b₂.den, _⟩
      dsimp [brEquiv]
      have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
      have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
      simp only [Int.add_mul]
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den) + (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [ha', hb']
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) + (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl))

def neg : BRRat → BRRat :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.hden)
    (fun a b h => Quotient.sound (by
      change brEquiv ⟨-a.num, a.den, _⟩ ⟨-b.num, b.den, _⟩
      dsimp [brEquiv]
      have h' : a.num * b.den = b.num * a.den := h
      rw [Int.neg_mul, Int.neg_mul, h']))

def sub (a b : BRRat) : BRRat := add a (neg b)

def mul : BRRat → BRRat → BRRat :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Int.mul_pos a.hden b.hden))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (by
      change brEquiv ⟨a₁.num * b₁.num, a₁.den * b₁.den, _⟩ ⟨a₂.num * b₂.num, a₂.den * b₂.den, _⟩
      dsimp [brEquiv]
      have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
      have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
      calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha', hb']
        _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl))

def inv : BRRat → BRRat :=
  Quotient.lift
    (fun a =>
      if h : a.num = 0 then ofInt 0
      else if hpos : 0 < a.num then mk a.den a.num hpos
      else mk (-a.den) (-a.num) (by omega))
    (fun a b hab => by
      have hab' : a.num * b.den = b.num * a.den := hab
      by_cases ha0 : a.num = 0
      · have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hab'
          rcases Int.mul_eq_zero.mp hab'.symm with h | h
          · exact h
          · exfalso; have := a.hden; omega
        simp only [ha0, hb0, ↓reduceDIte]
      · have hb0 : b.num ≠ 0 := by
          intro hb0; rw [hb0, Int.zero_mul] at hab'
          rcases Int.mul_eq_zero.mp hab' with h | h
          · exact ha0 h
          · have := b.hden; omega
        simp only [ha0, hb0, ↓reduceDIte]
        by_cases hap : 0 < a.num
        · have hbp : 0 < b.num := by
            have hmul : 0 < a.num * b.den := Int.mul_pos hap b.hden
            rw [hab'] at hmul
            by_cases hle : b.num ≤ 0
            · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt a.hden)
              omega
            · omega
          simp only [hap, hbp, ↓reduceDIte]
          apply Quotient.sound
          show a.den * b.num = b.den * a.num
          rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab']
        · have hbp : ¬ 0 < b.num := by
            intro hbp
            have hmul : 0 < b.num * a.den := Int.mul_pos hbp a.hden
            rw [← hab'] at hmul
            have ha_pos := a.hden
            have hb_pos := b.hden
            have hle_neg : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
          simp only [hap, hbp, ↓reduceDIte]
          apply Quotient.sound
          show (-a.den) * (-b.num) = (-b.den) * (-a.num)
          rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab'])

instance : Zero BRRat := ⟨ofInt 0⟩
instance : One BRRat := ⟨ofInt 1⟩
instance : Add BRRat := ⟨add⟩
instance : Neg BRRat := ⟨neg⟩
instance : Sub BRRat := ⟨sub⟩
instance : Mul BRRat := ⟨mul⟩

theorem add_comm (a b : BRRat) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i a b
  apply Quotient.sound; change brEquiv _ _; dsimp [brEquiv]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem add_assoc (a b c : BRRat) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound
  rename_i a b c
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
       (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
  have hd : (a.den * (b.den * c.den)) = ((a.den * b.den) * c.den) := by ac_rfl
  rw [← hd]; congr 1
  simp only [Int.add_mul]
  have c1 : a.num * b.den * c.den = a.num * (b.den * c.den) := by ac_rfl
  have c2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have c3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
  rw [c1, c2, c3]; omega

theorem zero_add (a : BRRat) : 0 + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound
  rename_i a
  change brEquiv ⟨0 * a.den + a.num * 1, 1 * a.den, _⟩ a
  dsimp [brEquiv]
  rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem add_zero (a : BRRat) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_left_neg (a : BRRat) : -a + a = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound
  rename_i a
  show ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  simp [Int.neg_mul, Int.zero_mul]; omega

theorem mul_comm (a b : BRRat) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i a b
  apply Quotient.sound; change brEquiv _ _; dsimp [brEquiv]
  ac_rfl

theorem mul_assoc (a b c : BRRat) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound
  rename_i a b c
  show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
       (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  ac_rfl

theorem one_mul (a : BRRat) : 1 * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound
  rename_i a
  show (1 * a.num) * a.den = a.num * (1 * a.den)
  simp [Int.one_mul]

theorem mul_one (a : BRRat) : a * 1 = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : BRRat) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound
  rename_i a b c
  show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
       ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  simp only [Int.mul_add, Int.add_mul]
  have c1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have c2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  rw [c1, c2]

theorem right_distrib (a b c : BRRat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : BRRat) : a - b = a + -b := rfl

theorem neg_neg (a : BRRat) : - -a = a := by
  induction a using Quotient.ind
  apply Quotient.sound
  rename_i a
  show (- -a.num) * a.den = a.num * a.den
  rw [Int.neg_neg]

theorem neg_add (a b : BRRat) : -(a + b) = -a + -b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound
  rename_i a b
  show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
       ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  congr 1; simp only [Int.neg_mul]; omega

theorem mul_neg (a b : BRRat) : a * (-b) = -(a * b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound
  rename_i a b
  show (a.num * (-b.num)) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [Int.mul_neg]

theorem neg_mul (a b : BRRat) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem zero_mul (a : BRRat) : 0 * a = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound
  rename_i a
  show (0 * a.num) * 1 = 0 * (1 * a.den)
  simp [Int.zero_mul]

theorem mul_zero (a : BRRat) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_inv_cancel {a : BRRat} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind
  rename_i a
  have ha0 : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound
    show a.num * 1 = 0 * a.den; rw [h0, Int.zero_mul, Int.zero_mul]
  change Quotient.mk brSetoid a * (if h : a.num = 0 then ofInt 0
    else if hpos : 0 < a.num then mk a.den a.num hpos else mk (-a.den) (-a.num) _) = 1
  simp only [ha0, ↓reduceDIte]
  by_cases hap : 0 < a.num
  · simp only [hap, ↓reduceDIte]
    apply Quotient.sound
    show (a.num * a.den) * 1 = 1 * (a.den * a.num)
    ac_rfl
  · simp only [hap, ↓reduceDIte]
    apply Quotient.sound
    show (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num))
    simp only [Int.mul_neg, Int.mul_one, Int.one_mul]
    rw [Int.mul_comm]

theorem inv_mul_cancel {a : BRRat} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show ((m + n : Nat) : Int) * (1 * 1) = ((m : Int) * 1 + (n : Int) * 1) * 1
  simp only [Int.natCast_add, Int.mul_one]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  show ((m * n : Nat) : Int) * (1 * 1) = ((m : Int) * (n : Int)) * 1
  simp only [Int.natCast_mul, Int.mul_one]

def nonneg (a : BRRat) : Prop :=
  Quotient.liftOn a (fun r => 0 ≤ r.num) (fun r₁ r₂ h => propext (by
    have h' : r₁.num * r₂.den = r₂.num * r₁.den := h
    constructor
    · intro h1
      have hm : 0 ≤ r₁.num * r₂.den := Int.mul_nonneg h1 (by have := r₂.hden; omega)
      rw [h'] at hm
      by_cases hneg : r₂.num < 0
      · have : r₂.num * r₁.den < 0 := Int.mul_neg_of_neg_of_pos hneg r₁.hden
        omega
      · omega
    · intro h2
      have hm : 0 ≤ r₂.num * r₁.den := Int.mul_nonneg h2 (by have := r₁.hden; omega)
      rw [← h'] at hm
      by_cases hneg : r₁.num < 0
      · have : r₁.num * r₂.den < 0 := Int.mul_neg_of_neg_of_pos hneg r₂.hden
        omega
      · omega))

theorem sq_nonneg (a : BRRat) : nonneg (a * a) := by
  induction a using Quotient.ind
  rename_i r
  change 0 ≤ r.num * r.num
  exact int_mul_self_nonneg r.num

theorem nonneg_add {a b : BRRat} (ha : nonneg a) (hb : nonneg b) : nonneg (a + b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  rename_i r₁ r₂
  change 0 ≤ r₁.num at ha; change 0 ≤ r₂.num at hb
  change 0 ≤ r₁.num * r₂.den + r₂.num * r₁.den
  have h1 : 0 ≤ r₁.num * r₂.den := Int.mul_nonneg ha (by have := r₂.hden; omega)
  have h2 : 0 ≤ r₂.num * r₁.den := Int.mul_nonneg hb (by have := r₁.hden; omega)
  omega

theorem one_add_sq_ne_zero (a : BRRat) : 1 + a * a ≠ 0 := by
  induction a using Quotient.ind
  rename_i r
  intro h0
  have heq := Quotient.exact h0
  change (1 * (r.den * r.den) + (r.num * r.num) * 1) * 1 = 0 * ((1 * (r.den * r.den))) at heq
  have hsq : 0 ≤ r.num * r.num := int_mul_self_nonneg r.num
  have hd : 0 < r.den * r.den := Int.mul_pos r.hden r.hden
  omega

theorem mul_eq_zero {a b : BRRat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem clear_denom_pair (n : Nat) (q₁ q₂ : BRRat) (hq : ofNat n * (q₁ * q₁) = 1 + q₂ * q₂) :
    ∃ d : Nat, 0 < d ∧ ∃ u v : Int, (n : Int) * (d : Int) * (d : Int) = u * u + v * v := by
  induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
  rename_i r₁ r₂
  have heq := Quotient.exact hq
  change ((n : Int) * (r₁.num * r₁.num)) * (1 * (r₂.den * r₂.den)) =
         (1 * (r₂.den * r₂.den) + (r₂.num * r₂.num) * 1) * (1 * (r₁.den * r₁.den)) at heq
  have hr1_ne0 : r₁.num ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul, Int.mul_zero, Int.zero_mul] at heq
    have h1 : 0 < r₂.den * r₂.den := Int.mul_pos r₂.hden r₂.hden
    have h2 : 0 ≤ r₂.num * r₂.num := int_mul_self_nonneg r₂.num
    have h3 : 0 < r₁.den * r₁.den := Int.mul_pos r₁.hden r₁.hden
    have h4 : 0 < (1 * (r₂.den * r₂.den) + r₂.num * r₂.num * 1) * (1 * (r₁.den * r₁.den)) := by
      apply Int.mul_pos <;> omega
    omega
  let d : Nat := (r₁.num * r₂.den).natAbs
  have hd_pos : 0 < d := by
    dsimp [d]
    have : r₁.num * r₂.den ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h | h
      · exact hr1_ne0 h
      · have := r₂.hden; omega
    omega
  refine ⟨d, hd_pos, r₂.den * r₁.den, r₂.num * r₁.den, ?_⟩
  have hd_sq : (d : Int) * (d : Int) = (r₁.num * r₂.den) * (r₁.num * r₂.den) :=
    int_natAbs_sq (r₁.num * r₂.den)
  rw [Int.mul_assoc (n : Int) (d : Int) (d : Int), hd_sq]
  calc (n : Int) * ((r₁.num * r₂.den) * (r₁.num * r₂.den))
      = ((n : Int) * (r₁.num * r₁.num)) * (1 * (r₂.den * r₂.den)) := by ac_rfl
    _ = (1 * (r₂.den * r₂.den) + (r₂.num * r₂.num) * 1) * (1 * (r₁.den * r₁.den)) := heq
    _ = (r₂.den * r₁.den) * (r₂.den * r₁.den) + (r₂.num * r₁.den) * (r₂.num * r₁.den) := by
        rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.add_mul]; ac_rfl

end BRRat

def finSum {n : Nat} (f : Fin n → BRRat) : BRRat :=
  match n with
  | 0 => 0
  | _ + 1 => finSum (fun i => f i.succ) + f 0

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : BRRat)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, BRRat.zero_add]

private theorem finSum_congr {n : Nat} {f g : Fin n → BRRat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  congr 1; funext i; exact h i

private theorem finSum_add {n : Nat} (f g : Fin n → BRRat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, BRRat.zero_add]
  | succ k ih =>
    simp only [finSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [BRRat.add_assoc, BRRat.add_assoc]
    congr 1
    rw [← BRRat.add_assoc (finSum (fun i => g i.succ)), BRRat.add_comm (finSum (fun i => g i.succ)) (f 0),
      BRRat.add_assoc]

private theorem finSum_smul {n : Nat} (c : BRRat) (f : Fin n → BRRat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, BRRat.mul_zero]
  | succ k ih =>
    simp only [finSum, ih (fun i => f i.succ), BRRat.left_distrib]

private theorem finSum_smul_right {n : Nat} (f : Fin n → BRRat) (c : BRRat) :
    finSum (fun i => f i * c) = finSum f * c := by
  rw [finSum_congr (fun i => BRRat.mul_comm (f i) c), finSum_smul, BRRat.mul_comm]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → BRRat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum, ih (fun i j => f i.succ j), finSum_add]

private theorem finSum_bool_filter {n : Nat} (p : Fin n → Bool) :
    finSum (fun i => if p i then (1 : BRRat) else 0) =
    BRRat.ofNat (((List.finRange n).filter p).length) := by
  have hgen : ∀ (m : Nat) (q : Fin m → Bool),
      finSum (fun i => if q i then (1 : BRRat) else 0) =
      BRRat.ofNat (((List.finRange m).filter q).length) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      simp only [finSum, List.finRange_succ, List.filter_cons]
      have hmap : ((List.finRange k).map Fin.succ).filter q =
          ((List.finRange k).filter (fun i => q i.succ)).map Fin.succ := by
        induction (List.finRange k) with
        | nil => rfl
        | cons a t iht =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : q a.succ <;> simp [h, iht]
      by_cases h0 : q 0 = true
      · simp only [h0, ↓reduceIte, List.length_cons, hmap, List.length_map]
        rw [ih (fun i => q i.succ), BRRat.ofNat_add, BRRat.ofNat_one]
      · have h0f : q 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, hmap, Bool.false_eq_true, ↓reduceIte, List.length_map, BRRat.add_zero]
        exact ih (fun i => q i.succ)
  exact hgen n p

private theorem finSum_fin4_blocks (m : Nat) (f : Fin (4 * m) → BRRat) :
    finSum f = finSum (fun q : Fin m =>
      f ⟨4 * q.1, by omega⟩ + f ⟨4 * q.1 + 1, by omega⟩ +
      f ⟨4 * q.1 + 2, by omega⟩ + f ⟨4 * q.1 + 3, by omega⟩) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    -- Split `Fin (4 * (k + 1))` by shifting `q : Fin (k + 1)`: `q = 0` vs `q = q'.succ`!
    -- Wait: `finSum` on `Fin (n + 1)` peels off `0` at the right, so `finSum` on `4*k + 4` peels off `0, 1, 2, 3`!
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    have hshift : ∀ (n : Nat) (g : Fin (n + 4) → BRRat),
        finSum g = finSum (fun i : Fin n => g i.succ.succ.succ.succ) +
          (g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩) := by
      intro n g
      simp only [finSum]
      have h0 : (0 : Fin (n + 4)) = ⟨0, by omega⟩ := rfl
      have h1 : (0 : Fin (n + 3)).succ = ⟨1, by omega⟩ := rfl
      have h2 : (0 : Fin (n + 2)).succ.succ = ⟨2, by omega⟩ := rfl
      have h3 : (0 : Fin (n + 1)).succ.succ.succ = ⟨3, by omega⟩ := rfl
      rw [h0, h1, h2, h3]
      repeat rw [BRRat.add_assoc]
      -- Compare `S + g3 + (g2 + (g1 + g0))` vs `S + (g0 + g1 + g2 + g3)`
      congr 1
      rw [BRRat.add_comm (g ⟨3, by omega⟩), BRRat.add_comm (g ⟨2, by omega⟩), BRRat.add_comm (g ⟨1, by omega⟩)]
      repeat rw [BRRat.add_assoc]
    have ihk := ih (fun i => f ⟨i.1 + 4, by omega⟩)
    rw [show finSum f = finSum (fun i : Fin (4 * k + 4) => f ⟨i.1, by omega⟩) from by rfl]
    rw [hshift (4 * k) (fun i => f ⟨i.1, by omega⟩)]
    have hrec : finSum (fun i : Fin (4 * k) => f ⟨i.succ.succ.succ.succ.1, by omega⟩) =
        finSum (fun i : Fin (4 * k) => f ⟨i.1 + 4, by omega⟩) := by
      apply finSum_congr; intro i; rfl
    rw [hrec, ihk]
    simp only [finSum]
    have hq0 : (⟨4 * (0 : Fin (k + 1)).1, by omega⟩ : Fin (4 * (k + 1))) = ⟨0, by omega⟩ := rfl
    have hq1 : (⟨4 * (0 : Fin (k + 1)).1 + 1, by omega⟩ : Fin (4 * (k + 1))) = ⟨1, by omega⟩ := rfl
    have hq2 : (⟨4 * (0 : Fin (k + 1)).1 + 2, by omega⟩ : Fin (4 * (k + 1))) = ⟨2, by omega⟩ := rfl
    have hq3 : (⟨4 * (0 : Fin (k + 1)).1 + 3, by omega⟩ : Fin (4 * (k + 1))) = ⟨3, by omega⟩ := rfl
    rw [hq0, hq1, hq2, hq3]
    congr 1

abbrev LinForm (m : Nat) := Fin m → BRRat

def evalLF {m : Nat} (c : LinForm m) (z : Fin m → BRRat) : BRRat :=
  finSum (fun j => c j * z j)

private def subst0 {t : Nat} (c : LinForm (t + 1)) (β : Fin t → BRRat) : LinForm t :=
  fun j => c 0 * β j + c j.succ

private theorem evalLF_subst0 {t : Nat} (c : LinForm (t + 1)) (β : Fin t → BRRat)
    (z' : Fin t → BRRat) :
    let z : Fin (t + 1) → BRRat := Fin.cases (finSum (fun j => β j * z' j)) z'
    evalLF c z = evalLF (subst0 c β) z' := by
  intro z
  dsimp [evalLF, subst0]
  simp only [finSum]
  have hz0 : z 0 = finSum (fun j => β j * z' j) := rfl
  have hzs : ∀ j : Fin t, c j.succ * z j.succ = c j.succ * z' j := fun j => rfl
  rw [finSum_congr hzs, hz0, ← finSum_smul]
  rw [BRRat.add_comm, ← finSum_add]
  apply finSum_congr; intro j
  rw [BRRat.right_distrib, BRRat.mul_assoc]

private theorem elim_step {n r t : Nat}
    (L₀ : LinForm (t + 1)) (L : Fin r → LinForm (t + 1)) (X W : LinForm (t + 1))
    (hid : ∀ z : Fin (t + 1) → BRRat,
      evalLF L₀ z * evalLF L₀ z + finSum (fun i => evalLF (L i) z * evalLF (L i) z) +
        BRRat.ofNat n * (evalLF X z * evalLF X z) =
      z 0 * z 0 + finSum (fun j : Fin t => z j.succ * z j.succ) + evalLF W z * evalLF W z) :
    ∃ (L' : Fin r → LinForm t) (X' W' : LinForm t),
      ∀ z' : Fin t → BRRat,
        finSum (fun i => evalLF (L' i) z' * evalLF (L' i) z') +
          BRRat.ofNat n * (evalLF X' z' * evalLF X' z') =
        finSum (fun j : Fin t => z' j * z' j) + evalLF W' z' * evalLF W' z' := by
  classical
  let α : BRRat := if L₀ 0 = 1 then -BRRat.inv (BRRat.ofNat 2) else BRRat.inv (1 - L₀ 0)
  let β : Fin t → BRRat := fun j => α * L₀ j.succ
  refine ⟨fun i => subst0 (L i) β, subst0 X β, subst0 W β, ?_⟩
  intro z'
  let z : Fin (t + 1) → BRRat := Fin.cases (finSum (fun j => β j * z' j)) z'
  have hz := hid z
  have hL : ∀ i, evalLF (L i) z = evalLF (subst0 (L i) β) z' := fun i => evalLF_subst0 (L i) β z'
  have hX : evalLF X z = evalLF (subst0 X β) z' := evalLF_subst0 X β z'
  have hW : evalLF W z = evalLF (subst0 W β) z' := evalLF_subst0 W β z'
  have hL0_sq : evalLF L₀ z * evalLF L₀ z = z 0 * z 0 := by
    have hz0 : z 0 = α * finSum (fun j => L₀ j.succ * z' j) := by
      dsimp [z, β]; rw [← finSum_smul]
      apply finSum_congr; intro j; rw [BRRat.mul_assoc]
    have hL0 : evalLF L₀ z = L₀ 0 * z 0 + finSum (fun j => L₀ j.succ * z' j) := by
      dsimp [evalLF]; simp only [finSum]
      rw [BRRat.add_comm]; rfl
    let S := finSum (fun j => L₀ j.succ * z' j)
    by_cases h1 : L₀ 0 = 1
    · have hα : α = -BRRat.inv (BRRat.ofNat 2) := by dsimp [α]; simp only [h1, ↓reduceIte]
      have h2_ne : BRRat.ofNat 2 ≠ 0 := by
        intro h20
        have heq := Quotient.exact h20
        change (2 : Int) * 1 = 0 * 1 at heq; omega
      have h2_eq : BRRat.ofNat 2 = (1 : BRRat) + 1 := by
        rw [← BRRat.ofNat_one, ← BRRat.ofNat_add]
      have hα_sum : α + 1 = -α := by
        rw [hα]
        have hinv : BRRat.inv (BRRat.ofNat 2) + BRRat.inv (BRRat.ofNat 2) = 1 := by
          calc BRRat.inv (BRRat.ofNat 2) + BRRat.inv (BRRat.ofNat 2)
              = 1 * BRRat.inv (BRRat.ofNat 2) + 1 * BRRat.inv (BRRat.ofNat 2) := by rw [BRRat.one_mul]
            _ = (1 + 1) * BRRat.inv (BRRat.ofNat 2) := (BRRat.right_distrib 1 1 _).symm
            _ = BRRat.ofNat 2 * BRRat.inv (BRRat.ofNat 2) := by rw [← h2_eq]
            _ = 1 := BRRat.mul_inv_cancel h2_ne
        calc -BRRat.inv (BRRat.ofNat 2) + 1
            = -BRRat.inv (BRRat.ofNat 2) + (BRRat.inv (BRRat.ofNat 2) + BRRat.inv (BRRat.ofNat 2)) := by rw [hinv]
          _ = (-BRRat.inv (BRRat.ofNat 2) + BRRat.inv (BRRat.ofNat 2)) + BRRat.inv (BRRat.ofNat 2) := (BRRat.add_assoc _ _ _).symm
          _ = BRRat.inv (BRRat.ofNat 2) := by rw [BRRat.add_left_neg, BRRat.zero_add]
          _ = -(-BRRat.inv (BRRat.ofNat 2)) := (BRRat.neg_neg _).symm
      have hL0_neg : evalLF L₀ z = -z 0 := by
        calc evalLF L₀ z = L₀ 0 * z 0 + S := hL0
          _ = 1 * (α * S) + S := by rw [h1, hz0]
          _ = (α + 1) * S := by
              rw [BRRat.one_mul, BRRat.right_distrib, BRRat.one_mul]
          _ = (-α) * S := by rw [hα_sum]
          _ = -(α * S) := BRRat.neg_mul α S
          _ = -z 0 := by rw [← hz0]
      rw [hL0_neg, BRRat.neg_mul, BRRat.mul_neg, BRRat.neg_neg]
    · have hα : α = BRRat.inv (1 - L₀ 0) := by dsimp [α]; simp only [h1, ↓reduceIte]
      have hne : 1 - L₀ 0 ≠ 0 := by
        intro h0
        have heq := congrArg (· + L₀ 0) h0
        rw [BRRat.sub_eq_add_neg, BRRat.add_assoc, BRRat.add_left_neg, BRRat.add_zero, BRRat.zero_add] at heq
        exact h1 heq.symm
      have hα_id : L₀ 0 * α + 1 = α := by
        have hmul : (1 - L₀ 0) * α = 1 := by rw [hα]; exact BRRat.mul_inv_cancel hne
        calc L₀ 0 * α + 1 = L₀ 0 * α + (1 - L₀ 0) * α := by rw [hmul]
          _ = (L₀ 0 + (1 - L₀ 0)) * α := (BRRat.right_distrib _ _ _).symm
          _ = (L₀ 0 + (-L₀ 0 + 1)) * α := by rw [BRRat.sub_eq_add_neg, BRRat.add_comm 1 (-L₀ 0)]
          _ = ((L₀ 0 + -L₀ 0) + 1) * α := by rw [BRRat.add_assoc]
          _ = (0 + 1) * α := by rw [BRRat.add_comm (L₀ 0) (-L₀ 0), BRRat.add_left_neg]
          _ = α := by rw [BRRat.zero_add, BRRat.one_mul]
      have hL0_pos : evalLF L₀ z = z 0 := by
        calc evalLF L₀ z = L₀ 0 * (α * S) + S := by rw [hL0, hz0]
          _ = (L₀ 0 * α) * S + 1 * S := by rw [← BRRat.mul_assoc, BRRat.one_mul]
          _ = (L₀ 0 * α + 1) * S := (BRRat.right_distrib _ _ _).symm
          _ = α * S := by rw [hα_id]
          _ = z 0 := hz0.symm
      rw [hL0_pos]
  rw [hL0_sq, finSum_congr (fun i => by rw [hL i]), hX, hW] at hz
  have hz' : finSum (fun j : Fin t => z j.succ * z j.succ) = finSum (fun j : Fin t => z' j * z' j) :=
    finSum_congr (fun j => rfl)
  rw [hz'] at hz
  -- Cancel `z 0 * z 0` from both sides of `hz`!
  have hcancel : ∀ a b c : BRRat, a + b = a + c → b = c := by
    intro a b c h
    have h1 := congrArg (-a + ·) h
    rw [← BRRat.add_assoc, ← BRRat.add_assoc, BRRat.add_left_neg, BRRat.zero_add, BRRat.zero_add] at h1
    exact h1
  have hz' : z 0 * z 0 + (finSum (fun i => evalLF (subst0 (L i) β) z' * evalLF (subst0 (L i) β) z') +
      BRRat.ofNat n * (evalLF (subst0 X β) z' * evalLF (subst0 X β) z')) =
      z 0 * z 0 + (finSum (fun j : Fin t => z' j * z' j) + evalLF (subst0 W β) z' * evalLF (subst0 W β) z') := by
    rw [← BRRat.add_assoc, ← BRRat.add_assoc, hz]
  exact hcancel _ _ _ hz'

private theorem elim_all {n : Nat} :
    ∀ (r : Nat) (L : Fin r → LinForm (r + 1)) (X W : LinForm (r + 1)),
      (∀ z : Fin (r + 1) → BRRat,
        finSum (fun i => evalLF (L i) z * evalLF (L i) z) +
          BRRat.ofNat n * (evalLF X z * evalLF X z) =
        finSum (fun j : Fin (r + 1) => z j * z j) + evalLF W z * evalLF W z) →
      ∃ q₁ q₂ : BRRat, BRRat.ofNat n * (q₁ * q₁) = 1 + q₂ * q₂ := by
  intro r
  induction r with
  | zero =>
    intro L X W hid
    have h0 := hid (fun _ => 1)
    have hsum0 : finSum (fun i : Fin 0 => evalLF (L i) (fun _ => 1) * evalLF (L i) (fun _ => 1)) = 0 := rfl
    have hsum1 : finSum (fun j : Fin 1 => ((1 : BRRat) * 1)) = 1 := by
      simp [finSum, BRRat.zero_add, BRRat.one_mul]
    rw [hsum0, BRRat.zero_add, hsum1] at h0
    exact ⟨evalLF X (fun _ => 1), evalLF W (fun _ => 1), h0⟩
  | succ r' ih =>
    intro L X W hid
    have hid' : ∀ z : Fin (r' + 2) → BRRat,
        evalLF (L 0) z * evalLF (L 0) z +
          finSum (fun i : Fin r' => evalLF (L i.succ) z * evalLF (L i.succ) z) +
          BRRat.ofNat n * (evalLF X z * evalLF X z) =
        z 0 * z 0 + finSum (fun j : Fin (r' + 1) => z j.succ * z j.succ) + evalLF W z * evalLF W z := by
      intro z
      have h1 := hid z
      have hL : finSum (fun i : Fin (r' + 1) => evalLF (L i) z * evalLF (L i) z) =
          evalLF (L 0) z * evalLF (L 0) z +
            finSum (fun i : Fin r' => evalLF (L i.succ) z * evalLF (L i.succ) z) := by
        simp only [finSum]; rw [BRRat.add_comm]
      have hz : finSum (fun j : Fin (r' + 2) => z j * z j) =
          z 0 * z 0 + finSum (fun j : Fin (r' + 1) => z j.succ * z j.succ) := by
        simp only [finSum]; rw [BRRat.add_comm]
      rw [hL, hz] at h1
      exact h1
    rcases elim_step (L 0) (fun i => L i.succ) X W hid' with ⟨L', X', W', hid''⟩
    exact ih L' X' W' hid''

/-! ## Part 4: Finite Projective Planes & Bruck–Ryser Theorem (1949) -/

structure ProjectivePlane (n : Nat) where
  inc : Fin (n * n + n + 1) → Fin (n * n + n + 1) → Bool
  line_size : ∀ l : Fin (n * n + n + 1),
    ((List.finRange (n * n + n + 1)).filter (fun p => inc p l)).length = n + 1
  point_deg : ∀ p : Fin (n * n + n + 1),
    ((List.finRange (n * n + n + 1)).filter (fun l => inc p l)).length = n + 1
  two_points_unique_line : ∀ p₁ p₂ : Fin (n * n + n + 1), p₁ ≠ p₂ →
    ((List.finRange (n * n + n + 1)).filter (fun l => inc p₁ l && inc p₂ l)).length = 1
  two_lines_unique_point : ∀ l₁ l₂ : Fin (n * n + n + 1), l₁ ≠ l₂ →
    ((List.finRange (n * n + n + 1)).filter (fun p => inc p l₁ && inc p l₂)).length = 1

def lineForm {n : Nat} (P : ProjectivePlane n) (i : Fin (n * n + n + 1)) :
    LinForm (n * n + n + 1) :=
  fun j => if P.inc j i then 1 else 0

/-- **Theorem 4 (Projective Plane Incidence Quadratic Form Identity)**:
    For any projective plane `P` of order `n` and any vector `x` over `ℚ`:
    `∑_i (L_i(x))² = n · ∑_j x_j² + (∑_j x_j)²`. -/
theorem pp_incidence_quadratic {n : Nat} (P : ProjectivePlane n)
    (x : Fin (n * n + n + 1) → BRRat) :
    finSum (fun i => evalLF (lineForm P i) x * evalLF (lineForm P i) x) =
    BRRat.ofNat n * finSum (fun j => x j * x j) + finSum x * finSum x := by
  let v := n * n + n + 1
  have hsq : ∀ i : Fin v, evalLF (lineForm P i) x * evalLF (lineForm P i) x =
      finSum (fun j₁ => finSum (fun j₂ => lineForm P i j₁ * lineForm P i j₂ * (x j₁ * x j₂))) := by
    intro i
    dsimp [evalLF]
    have hsm := finSum_smul_right (fun j₁ => lineForm P i j₁ * x j₁) (finSum (fun j₂ => lineForm P i j₂ * x j₂))
    rw [← hsm]
    apply finSum_congr; intro j₁
    rw [← finSum_smul]
    apply finSum_congr; intro j₂
    rw [BRRat.mul_assoc, ← BRRat.mul_assoc (x j₁), BRRat.mul_comm (x j₁), BRRat.mul_assoc, ← BRRat.mul_assoc]
  rw [finSum_congr hsq, finSum_comm]
  have hswap1 : finSum (fun j₁ => finSum (fun i => finSum (fun j₂ => lineForm P i j₁ * lineForm P i j₂ * (x j₁ * x j₂)))) =
      finSum (fun j₁ => finSum (fun j₂ => finSum (fun i => lineForm P i j₁ * lineForm P i j₂ * (x j₁ * x j₂)))) := by
    apply finSum_congr; intro j₁; exact finSum_comm _
  rw [hswap1]
  have hinner : ∀ j₁ j₂ : Fin v,
      finSum (fun i => lineForm P i j₁ * lineForm P i j₂ * (x j₁ * x j₂)) =
      (if j₁ = j₂ then BRRat.ofNat n + 1 else 1) * (x j₁ * x j₂) := by
    intro j₁ j₂
    have hsm := finSum_smul_right (fun i => lineForm P i j₁ * lineForm P i j₂) (x j₁ * x j₂)
    rw [hsm]
    congr 1
    have hprod : ∀ i : Fin v, lineForm P i j₁ * lineForm P i j₂ =
        if (P.inc j₁ i && P.inc j₂ i) then (1 : BRRat) else 0 := by
      intro i; dsimp [lineForm]
      by_cases h1 : P.inc j₁ i = true <;> by_cases h2 : P.inc j₂ i = true <;>
        simp [h1, h2, BRRat.one_mul, BRRat.mul_zero, BRRat.zero_mul]
    rw [finSum_congr hprod, finSum_bool_filter]
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte, Bool.and_self]
      have hd := P.point_deg j₁
      have hcon : (List.finRange v).filter (fun i => P.inc j₁ i) =
          (List.finRange v).filter (fun i => P.inc j₁ i) := rfl
      rw [hd, BRRat.ofNat_add, BRRat.ofNat_one]
    · simp only [heq, ↓reduceIte]
      rw [P.two_points_unique_line j₁ j₂ heq, BRRat.ofNat_one]
  rw [finSum_congr (fun j₁ => finSum_congr (fun j₂ => hinner j₁ j₂))]
  have hsplit : ∀ j₁ j₂ : Fin v,
      (if j₁ = j₂ then BRRat.ofNat n + 1 else 1) * (x j₁ * x j₂) =
      (if j₁ = j₂ then BRRat.ofNat n * (x j₁ * x j₂) else 0) + (x j₁ * x j₂) := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · simp only [h, ↓reduceIte, BRRat.right_distrib, BRRat.one_mul]
    · simp only [h, ↓reduceIte, BRRat.one_mul, BRRat.zero_add]
  rw [finSum_congr (fun j₁ => finSum_congr (fun j₂ => hsplit j₁ j₂)),
      finSum_congr (fun j₁ => finSum_add _ _), finSum_add]
  congr 1
  · rw [← finSum_smul]
    apply finSum_congr; intro j₁
    have hdiag : ∀ j₂ : Fin v,
        (if j₁ = j₂ then BRRat.ofNat n * (x j₁ * x j₂) else 0) =
        if j₂ = j₁ then BRRat.ofNat n * (x j₁ * x j₁) else 0 := by
      intro j₂
      by_cases h : j₁ = j₂
      · subst h; simp
      · have h' : j₂ ≠ j₁ := fun h2 => h h2.symm
        simp [h, h']
    rw [finSum_congr hdiag]
    have hkron : ∀ (k : Nat) (a : Fin k) (c : BRRat),
        finSum (fun j : Fin k => if j = a then c else 0) = c := by
      intro k
      induction k with
      | zero => intro a; exact Fin.elim0 a
      | succ k' ih =>
        intro a c
        simp only [finSum]
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a₀, rfl⟩
        · have h0 : finSum (fun i : Fin k' => if i.succ = (0 : Fin (k' + 1)) then c else 0) = 0 := by
            refine Eq.trans (finSum_congr (fun i => ?_)) (finSum_zero k')
            have hne : i.succ ≠ (0 : Fin (k' + 1)) := Fin.succ_ne_zero i
            simp only [hne, ↓reduceIte]
          rw [h0, BRRat.zero_add]; simp
        · have h0 : (if (0 : Fin (k' + 1)) = a₀.succ then c else 0) = 0 := by
            have hne : (0 : Fin (k' + 1)) ≠ a₀.succ := fun h => Fin.succ_ne_zero a₀ h.symm
            simp only [hne, ↓reduceIte]
          have hs : finSum (fun i : Fin k' => if i.succ = a₀.succ then c else 0) =
              finSum (fun i : Fin k' => if i = a₀ then c else 0) := by
            apply finSum_congr; intro i
            by_cases h : i = a₀
            · subst h; simp
            · have h' : i.succ ≠ a₀.succ := fun h2 => h (Fin.ext (Nat.succ.inj (congrArg Fin.val h2)))
              simp only [h, h', ↓reduceIte]
          rw [h0, BRRat.add_zero, hs, ih a₀ c]
    exact hkron v j₁ _
  · rw [← finSum_smul_right]
    apply finSum_congr; intro j₁
    rw [← finSum_smul]

private theorem quaternion_block_transform (n a b c d : Nat) (hn : 1 ≤ n)
    (hsum : a * a + b * b + c * c + d * d = n) (m : Nat) :
    ∃ T : Fin (4 * m) → LinForm (4 * m),
      ∀ y : Fin (4 * m) → BRRat,
        BRRat.ofNat n * finSum (fun j => evalLF (T j) y * evalLF (T j) y) =
        finSum (fun j => y j * y j) := by
  let invN := BRRat.inv (BRRat.ofNat n)
  let A : BRRat := BRRat.ofNat a
  let B : BRRat := BRRat.ofNat b
  let C : BRRat := BRRat.ofNat c
  let D : BRRat := BRRat.ofNat d
  have hn_ne : BRRat.ofNat n ≠ 0 := by
    intro h0
    have heq := Quotient.exact h0
    change (n : Int) * 1 = 0 * 1 at heq; omega
  have hABCD : A * A + B * B + C * C + D * D = BRRat.ofNat n := by
    dsimp [A, B, C, D]
    rw [← BRRat.ofNat_mul, ← BRRat.ofNat_mul, ← BRRat.ofNat_mul, ← BRRat.ofNat_mul,
      ← BRRat.ofNat_add, ← BRRat.ofNat_add, ← BRRat.ofNat_add, hsum]
  -- Define 4x4 quaternion-orthogonal block on indices `4q, 4q+1, 4q+2, 4q+3`
  let rowCoeff : Nat → Nat → BRRat := fun r s =>
    match r, s with
    | 0, 0 => A | 0, 1 => -B | 0, 2 => -C | 0, 3 => -D
    | 1, 0 => B | 1, 1 => A  | 1, 2 => -D | 1, 3 => C
    | 2, 0 => C | 2, 1 => D  | 2, 2 => A  | 2, 3 => -B
    | 3, 0 => D | 3, 1 => -C | 3, 2 => B  | 3, 3 => A
    | _, _ => 0
  let T : Fin (4 * m) → LinForm (4 * m) := fun j k =>
    if j.1 / 4 = k.1 / 4 then invN * rowCoeff (j.1 % 4) (k.1 % 4) else 0
  refine ⟨T, ?_⟩
  intro y
  rw [finSum_fin4_blocks m (fun j => evalLF (T j) y * evalLF (T j) y),
      finSum_fin4_blocks m (fun j => y j * y j), ← finSum_smul]
  apply finSum_congr; intro q
  -- Evaluate `evalLF (T (4q + r)) y` for `r = 0,1,2,3`
  have heval_block : ∀ (r : Nat) (hr : r < 4),
      evalLF (T ⟨4 * q.1 + r, by have := q.2; omega⟩) y =
      invN * (rowCoeff r 0 * y ⟨4 * q.1, by have := q.2; omega⟩ +
              rowCoeff r 1 * y ⟨4 * q.1 + 1, by have := q.2; omega⟩ +
              rowCoeff r 2 * y ⟨4 * q.1 + 2, by have := q.2; omega⟩ +
              rowCoeff r 3 * y ⟨4 * q.1 + 3, by have := q.2; omega⟩) := by
    intro r hr
    dsimp [evalLF]
    have hmask : ∀ k : Fin (4 * m),
        T ⟨4 * q.1 + r, by omega⟩ k * y k =
        if k.1 / 4 = q.1 then (invN * rowCoeff r (k.1 % 4)) * y k else 0 := by
      intro k
      dsimp [T]
      have hdiv : (4 * q.1 + r) / 4 = q.1 := by omega
      have hmod : (4 * q.1 + r) % 4 = r := by omega
      rw [hdiv, hmod]
      by_cases hkq : q.1 = k.1 / 4
      · have hkq' : k.1 / 4 = q.1 := hkq.symm
        simp only [hkq', ↓reduceIte]
      · have hkq' : k.1 / 4 ≠ q.1 := fun h => hkq h.symm
        simp only [hkq, hkq', ↓reduceIte, BRRat.zero_mul]
    rw [finSum_congr hmask, finSum_fin4_blocks m _]
    have hq_only : ∀ q' : Fin m,
        (if (4 * q'.1) / 4 = q.1 then (invN * rowCoeff r ((4 * q'.1) % 4)) * y ⟨4 * q'.1, by omega⟩ else 0) +
        (if (4 * q'.1 + 1) / 4 = q.1 then (invN * rowCoeff r ((4 * q'.1 + 1) % 4)) * y ⟨4 * q'.1 + 1, by omega⟩ else 0) +
        (if (4 * q'.1 + 2) / 4 = q.1 then (invN * rowCoeff r ((4 * q'.1 + 2) % 4)) * y ⟨4 * q'.1 + 2, by omega⟩ else 0) +
        (if (4 * q'.1 + 3) / 4 = q.1 then (invN * rowCoeff r ((4 * q'.1 + 3) % 4)) * y ⟨4 * q'.1 + 3, by omega⟩ else 0) =
        if q' = q then invN * (rowCoeff r 0 * y ⟨4 * q.1, by omega⟩ +
          rowCoeff r 1 * y ⟨4 * q.1 + 1, by omega⟩ +
          rowCoeff r 2 * y ⟨4 * q.1 + 2, by omega⟩ +
          rowCoeff r 3 * y ⟨4 * q.1 + 3, by omega⟩) else 0 := by
      intro q'
      have d0 : (4 * q'.1) / 4 = q'.1 := by omega
      have d1 : (4 * q'.1 + 1) / 4 = q'.1 := by omega
      have d2 : (4 * q'.1 + 2) / 4 = q'.1 := by omega
      have d3 : (4 * q'.1 + 3) / 4 = q'.1 := by omega
      have m0 : (4 * q'.1) % 4 = 0 := by omega
      have m1 : (4 * q'.1 + 1) % 4 = 1 := by omega
      have m2 : (4 * q'.1 + 2) % 4 = 2 := by omega
      have m3 : (4 * q'.1 + 3) % 4 = 3 := by omega
      rw [d0, d1, d2, d3, m0, m1, m2, m3]
      by_cases hqq : q' = q
      · subst hqq; simp only [↓reduceIte, BRRat.mul_assoc, BRRat.left_distrib]
      · have hne : q'.1 ≠ q.1 := fun h => hqq (Fin.ext h)
        simp only [hne, hqq, ↓reduceIte]
        rw [BRRat.add_zero, BRRat.add_zero, BRRat.add_zero]
    rw [finSum_congr hq_only]
    -- Kronecker delta on `Fin m`
    have hkron : ∀ (k : Nat) (a : Fin k) (c : BRRat),
        finSum (fun j : Fin k => if j = a then c else 0) = c := by
      intro k
      induction k with
      | zero => intro a; exact Fin.elim0 a
      | succ k' ih =>
        intro a c; simp only [finSum]
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a₀, rfl⟩
        · have h0 : finSum (fun i : Fin k' => if i.succ = (0 : Fin (k' + 1)) then c else 0) = 0 := by
            refine Eq.trans (finSum_congr (fun i => ?_)) (finSum_zero k')
            have hne : i.succ ≠ (0 : Fin (k' + 1)) := Fin.succ_ne_zero i
            simp only [hne, ↓reduceIte]
          rw [h0, BRRat.zero_add]; simp
        · have h0 : (if (0 : Fin (k' + 1)) = a₀.succ then c else 0) = 0 := by
            have hne : (0 : Fin (k' + 1)) ≠ a₀.succ := fun h => Fin.succ_ne_zero a₀ h.symm
            simp only [hne, ↓reduceIte]
          have hs : finSum (fun i : Fin k' => if i.succ = a₀.succ then c else 0) =
              finSum (fun i : Fin k' => if i = a₀ then c else 0) := by
            apply finSum_congr; intro i
            by_cases h : i = a₀
            · subst h; simp
            · have h' : i.succ ≠ a₀.succ := fun h2 => h (Fin.ext (Nat.succ.inj (congrArg Fin.val h2)))
              simp only [h, h', ↓reduceIte]
          rw [h0, BRRat.add_zero, hs, ih a₀ c]
    exact hkron m q _
  rw [show (⟨4 * q.1, by have := q.2; omega⟩ : Fin (4 * m)) = ⟨4 * q.1 + 0, by have := q.2; omega⟩ from rfl,
      heval_block 0 (by omega), heval_block 1 (by omega), heval_block 2 (by omega), heval_block 3 (by omega)]
  let y0 := y ⟨4 * q.1, by omega⟩
  let y1 := y ⟨4 * q.1 + 1, by omega⟩
  let y2 := y ⟨4 * q.1 + 2, by omega⟩
  let y3 := y ⟨4 * q.1 + 3, by omega⟩
  have hnorm :
      (A * y0 + (-B) * y1 + (-C) * y2 + (-D) * y3) * (A * y0 + (-B) * y1 + (-C) * y2 + (-D) * y3) +
      (B * y0 + A * y1 + (-D) * y2 + C * y3) * (B * y0 + A * y1 + (-D) * y2 + C * y3) +
      (C * y0 + D * y1 + A * y2 + (-B) * y3) * (C * y0 + D * y1 + A * y2 + (-B) * y3) +
      (D * y0 + (-C) * y1 + B * y2 + A * y3) * (D * y0 + (-C) * y1 + B * y2 + A * y3) =
      (A * A + B * B + C * C + D * D) * (y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3) := by
    -- Lift to `Int`? Wait: this is an identity in `BRRat` (any commutative ring)!
    -- Actually, we can prove it directly via `BRRat` induction (`Quotient.ind`) or `calc`!
    -- Even better: `BRRat.ofNat n` is just `A^2 + B^2 + C^2 + D^2`! Let's prove the general `BRRat` 4-square identity!
    have h4sq : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : BRRat,
        (u0 * v0 + (-u1) * v1 + (-u2) * v2 + (-u3) * v3) * (u0 * v0 + (-u1) * v1 + (-u2) * v2 + (-u3) * v3) +
        (u1 * v0 + u0 * v1 + (-u3) * v2 + u2 * v3) * (u1 * v0 + u0 * v1 + (-u3) * v2 + u2 * v3) +
        (u2 * v0 + u3 * v1 + u0 * v2 + (-u1) * v3) * (u2 * v0 + u3 * v1 + u0 * v2 + (-u1) * v3) +
        (u3 * v0 + (-u2) * v1 + u1 * v2 + u0 * v3) * (u3 * v0 + (-u2) * v1 + u1 * v2 + u0 * v3) =
        (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) := by
      intro u0 u1 u2 u3 v0 v1 v2 v3
      -- Prove via clearing the 8 denominators to `Int` and calling `euler_four_square_identity`!
      induction u0 using Quotient.ind; induction u1 using Quotient.ind
      induction u2 using Quotient.ind; induction u3 using Quotient.ind
      induction v0 using Quotient.ind; induction v1 using Quotient.ind
      induction v2 using Quotient.ind; induction v3 using Quotient.ind
      rename_i a0 a1 a2 a3 b0 b1 b2 b3
      let D₁ := a0.den * a1.den * a2.den * a3.den
      let D₂ := b0.den * b1.den * b2.den * b3.den
      have hD1 : 0 < D₁ := Int.mul_pos (Int.mul_pos (Int.mul_pos a0.hden a1.hden) a2.hden) a3.hden
      have hD2 : 0 < D₂ := Int.mul_pos (Int.mul_pos (Int.mul_pos b0.hden b1.hden) b2.hden) b3.hden
      let A0 := a0.num * (a1.den * a2.den * a3.den)
      let A1 := a1.num * (a0.den * a2.den * a3.den)
      let A2 := a2.num * (a0.den * a1.den * a3.den)
      let A3 := a3.num * (a0.den * a1.den * a2.den)
      let B0 := b0.num * (b1.den * b2.den * b3.den)
      let B1 := b1.num * (b0.den * b2.den * b3.den)
      let B2 := b2.num * (b0.den * b1.den * b3.den)
      let B3 := b3.num * (b0.den * b1.den * b2.den)
      have ha0 : Quotient.mk brSetoid a0 = BRRat.mk A0 D₁ hD1 := Quotient.sound (by show a0.num * D₁ = A0 * a0.den; dsimp [D₁, A0]; ac_rfl)
      have ha1 : Quotient.mk brSetoid a1 = BRRat.mk A1 D₁ hD1 := Quotient.sound (by show a1.num * D₁ = A1 * a1.den; dsimp [D₁, A1]; ac_rfl)
      have ha2 : Quotient.mk brSetoid a2 = BRRat.mk A2 D₁ hD1 := Quotient.sound (by show a2.num * D₁ = A2 * a2.den; dsimp [D₁, A2]; ac_rfl)
      have ha3 : Quotient.mk brSetoid a3 = BRRat.mk A3 D₁ hD1 := Quotient.sound (by show a3.num * D₁ = A3 * a3.den; dsimp [D₁, A3]; ac_rfl)
      have hb0 : Quotient.mk brSetoid b0 = BRRat.mk B0 D₂ hD2 := Quotient.sound (by show b0.num * D₂ = B0 * b0.den; dsimp [D₂, B0]; ac_rfl)
      have hb1 : Quotient.mk brSetoid b1 = BRRat.mk B1 D₂ hD2 := Quotient.sound (by show b1.num * D₂ = B1 * b1.den; dsimp [D₂, B1]; ac_rfl)
      have hb2 : Quotient.mk brSetoid b2 = BRRat.mk B2 D₂ hD2 := Quotient.sound (by show b2.num * D₂ = B2 * b2.den; dsimp [D₂, B2]; ac_rfl)
      have hb3 : Quotient.mk brSetoid b3 = BRRat.mk B3 D₂ hD2 := Quotient.sound (by show b3.num * D₂ = B3 * b3.den; dsimp [D₂, B3]; ac_rfl)
      rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      -- Now all 4 `u` share `D₁` and all 4 `v` share `D₂`!
      have hcomm_mk : ∀ (x y : Int) (d : Int) (hd : 0 < d),
          BRRat.mk x d hd + BRRat.mk y d hd = BRRat.mk (x + y) d hd := fun x y d hd =>
        Quotient.sound (by show (x * d + y * d) * d = (x + y) * (d * d); simp only [Int.add_mul]; ac_rfl)
      have hneg_mk : ∀ (x d : Int) (hd : 0 < d),
          -(BRRat.mk x d hd) = BRRat.mk (-x) d hd := fun _ _ _ => rfl
      have hmul_mk : ∀ (x y d₁ d₂ : Int) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂),
          BRRat.mk x d₁ hd₁ * BRRat.mk y d₂ hd₂ = BRRat.mk (x * y) (d₁ * d₂) (Int.mul_pos hd₁ hd₂) :=
        fun _ _ _ _ _ _ => rfl
      have hD12 : 0 < D₁ * D₂ := Int.mul_pos hD1 hD2
      have hD11 : 0 < D₁ * D₁ := Int.mul_pos hD1 hD1
      have hD22 : 0 < D₂ * D₂ := Int.mul_pos hD2 hD2
      have hD12_sq : 0 < (D₁ * D₂) * (D₁ * D₂) := Int.mul_pos hD12 hD12
      simp only [hneg_mk, hmul_mk, hcomm_mk]
      have heul := euler_four_square_identity A0 (-A1) (-A2) (-A3) B0 B1 B2 B3
      -- Wait: LHS has signs `(+A0 B0 - A1 B1 - A2 B2 - A3 B3)` etc., which matches `euler_four_square_identity A0 A1 A2 A3 B0 (-B1) (-B2) (-B3)`?
      -- Let's check `euler_four_square_identity A0 A1 A2 A3 B0 (-B1) (-B2) (-B3)`:
      -- x1 = A0*B0 - A1*B1 - A2*B2 - A3*B3
      -- x2 = -A0*B1 - A1*B0 - A2*B3 + A3*B2 = -(A1*B0 + A0*B1 - A3*B2 + A2*B3)
      -- x3 = -A0*B2 + A1*B3 - A2*B0 - A3*B1 = -(A2*B0 + A3*B1 + A0*B2 - A1*B3)
      -- x4 = -A0*B3 - A1*B2 + A2*B1 - A3*B0 = -(A3*B0 - A2*B1 + A1*B2 + A0*B3)!
      -- Exact match up to overall `-1` inside squares!
      have heul' := euler_four_square_identity A0 A1 A2 A3 B0 (-B1) (-B2) (-B3)
      have hsq_neg : ∀ z : Int, (-z) * (-z) = z * z := fun z => Int.neg_mul_neg z z
      rw [hsq_neg B1, hsq_neg B2, hsq_neg B3] at heul'
      apply Quotient.sound
      show _ * ((D₁ * D₁) * (D₂ * D₂)) = _ * ((D₁ * D₂) * (D₁ * D₂))
      have hd_eq : (D₁ * D₁) * (D₂ * D₂) = (D₁ * D₂) * (D₁ * D₂) := by ac_rfl
      congr 1
      · -- Compare the numerator of LHS with `heul'` RHS:
        have e1 : A0 * B0 + -A1 * B1 + -A2 * B2 + -A3 * B3 = A0 * B0 + A1 * -B1 + A2 * -B2 + A3 * -B3 := by
          simp only [Int.neg_mul, Int.mul_neg]
        have e2 : (A1 * B0 + A0 * B1 + -A3 * B2 + A2 * B3) = -(A0 * -B1 - A1 * B0 + A2 * -B3 - A3 * -B2) := by
          simp only [Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg]; omega
        have e3 : (A2 * B0 + A3 * B1 + A0 * B2 + -A1 * B3) = -(A0 * -B2 - A1 * -B3 - A2 * B0 + A3 * -B1) := by
          simp only [Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg]; omega
        have e4 : (A3 * B0 + -A2 * B1 + A1 * B2 + A0 * B3) = -(A0 * -B3 + A1 * -B2 - A2 * -B1 - A3 * B0) := by
          simp only [Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg]; omega
        rw [e1, e2, e3, e4, hsq_neg, hsq_neg, hsq_neg]
        exact heul'.symm
    exact h4sq A B C D y0 y1 y2 y3
  have hinv_sq : ∀ t0 t1 t2 t3 : BRRat,
      BRRat.ofNat n * ((invN * t0) * (invN * t0) + (invN * t1) * (invN * t1) +
        (invN * t2) * (invN * t2) + (invN * t3) * (invN * t3)) =
      invN * (t0 * t0 + t1 * t1 + t2 * t2 + t3 * t3) := by
    intro t0 t1 t2 t3
    have s : ∀ t : BRRat, (invN * t) * (invN * t) = (invN * invN) * (t * t) := fun t => by
      calc (invN * t) * (invN * t) = invN * (t * (invN * t)) := BRRat.mul_assoc _ _ _
        _ = invN * (invN * (t * t)) := by rw [← BRRat.mul_assoc t invN t, BRRat.mul_comm t invN, BRRat.mul_assoc]
        _ = (invN * invN) * (t * t) := (BRRat.mul_assoc _ _ _).symm
    rw [s t0, s t1, s t2, s t3, ← BRRat.left_distrib, ← BRRat.left_distrib, ← BRRat.left_distrib]
    rw [← BRRat.mul_assoc, ← BRRat.mul_assoc (BRRat.ofNat n) invN invN, BRRat.mul_inv_cancel hn_ne, BRRat.one_mul]
  rw [hinv_sq]
  change invN * ((A * y0 + -B * y1 + -C * y2 + -D * y3) * (A * y0 + -B * y1 + -C * y2 + -D * y3) +
      (B * y0 + A * y1 + -D * y2 + C * y3) * (B * y0 + A * y1 + -D * y2 + C * y3) +
      (C * y0 + D * y1 + A * y2 + -B * y3) * (C * y0 + D * y1 + A * y2 + -B * y3) +
      (D * y0 + -C * y1 + B * y2 + A * y3) * (D * y0 + -C * y1 + B * y2 + A * y3)) = _
  rw [hnorm, hABCD, ← BRRat.mul_assoc, BRRat.inv_mul_cancel hn_ne, BRRat.one_mul]
  simp only [Nat.add_zero, y0, y1, y2, y3]

private theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin b → BRRat) :
    finSum (fun i : Fin a => f (Fin.cast h i)) = finSum f := by
  subst h; rfl

/-- **Theorem 5 (Bruck–Ryser Non-Existence Theorem, 1949)**:
    If a finite projective plane of order `n ≥ 1` with `n ≡ 1` or `2 (mod 4)` exists,
    then `n` is a sum of two integer squares: `n = a² + b²`. -/
theorem bruck_ryser_theorem (n : Nat) (hn : 1 ≤ n) (hmod : n % 4 = 1 ∨ n % 4 = 2)
    (P : ProjectivePlane n) :
    ∃ a b : Nat, a * a + b * b = n := by
  let v := n * n + n + 1
  have hv_mod : (v + 1) % 4 = 0 := by
    dsimp [v]
    rcases hmod with h1 | h2
    · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
      rw [hq]; simp only [Nat.add_mul, Nat.mul_add]
      have h16 : (4 * q) * (4 * q) = 4 * (4 * q * q) := by ac_rfl
      rw [h16]; omega
    · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
      rw [hq]; simp only [Nat.add_mul, Nat.mul_add]
      have h16 : (4 * q) * (4 * q) = 4 * (4 * q * q) := by ac_rfl
      rw [h16]; omega
  let m := (v + 1) / 4
  have hm_eq : v + 1 = 4 * m := by omega
  rcases lagrange_four_squares n with ⟨a, b, c, d, h4⟩
  rcases quaternion_block_transform n a b c d hn h4 m with ⟨T0, hT0⟩
  let T : Fin (v + 1) → LinForm (v + 1) := fun j k => T0 (Fin.cast hm_eq j) (Fin.cast hm_eq k)
  have hT : ∀ y : Fin (v + 1) → BRRat,
      BRRat.ofNat n * finSum (fun j => evalLF (T j) y * evalLF (T j) y) =
      finSum (fun j => y j * y j) := by
    intro y
    let y0 : Fin (4 * m) → BRRat := fun k => y (Fin.cast hm_eq.symm k)
    have hy0 : ∀ j : Fin (v + 1), evalLF (T j) y = evalLF (T0 (Fin.cast hm_eq j)) y0 := by
      intro j; dsimp [evalLF, T, y0]
      rw [← finSum_cast hm_eq (fun k => T0 (Fin.cast hm_eq j) k * y0 k)]
      apply finSum_congr; intro k; rfl
    rw [finSum_congr (fun j => by rw [hy0 j])]
    rw [finSum_cast hm_eq (fun k => evalLF (T0 k) y0 * evalLF (T0 k) y0)]
    rw [hT0 y0, ← finSum_cast hm_eq (fun k => y0 k * y0 k)]
    apply finSum_congr; intro j; rfl
  let L : Fin v → LinForm (v + 1) := fun i k =>
    finSum (fun j : Fin v => lineForm P i j * T ⟨j.1, by omega⟩ k)
  let X : LinForm (v + 1) := T ⟨v, by omega⟩
  let W : LinForm (v + 1) := fun k =>
    finSum (fun j : Fin v => T ⟨j.1, by omega⟩ k)
  have hL_eval : ∀ (i : Fin v) (y : Fin (v + 1) → BRRat),
      evalLF (L i) y = evalLF (lineForm P i) (fun j : Fin v => evalLF (T ⟨j.1, by omega⟩) y) := by
    intro i y
    dsimp [evalLF, L]
    rw [finSum_congr (fun k => (finSum_smul_right _ (y k)).symm), finSum_comm]
    apply finSum_congr; intro j
    rw [← finSum_smul]
    apply finSum_congr; intro k
    exact BRRat.mul_assoc _ _ _
  have hW_eval : ∀ y : Fin (v + 1) → BRRat,
      evalLF W y = finSum (fun j : Fin v => evalLF (T ⟨j.1, by omega⟩) y) := by
    intro y
    dsimp [evalLF, W]
    rw [finSum_congr (fun k => (finSum_smul_right _ (y k)).symm), finSum_comm]
  have hid : ∀ z : Fin (v + 1) → BRRat,
      finSum (fun i : Fin v => evalLF (L i) z * evalLF (L i) z) +
        BRRat.ofNat n * (evalLF X z * evalLF X z) =
      finSum (fun j : Fin (v + 1) => z j * z j) + evalLF W z * evalLF W z := by
    intro z
    let x : Fin v → BRRat := fun j => evalLF (T ⟨j.1, by omega⟩) z
    rw [finSum_congr (fun i => by rw [hL_eval i z]), hW_eval z]
    rw [pp_incidence_quadratic P x]
    rw [BRRat.add_assoc, BRRat.add_comm (finSum x * finSum x), ← BRRat.add_assoc, ← BRRat.left_distrib]
    have hsplit : ∀ (r : Nat) (f : Fin (r + 1) → BRRat),
        finSum f = finSum (fun i : Fin r => f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ := by
      intro r
      induction r with
      | zero => intro f; simp [finSum]
      | succ r' ihr =>
        intro f
        change (finSum (fun i : Fin (r' + 1) => f i.succ) + f 0) =
          (finSum (fun i : Fin r' => f ⟨i.1 + 1, by omega⟩) + f 0) + f ⟨r' + 1, by omega⟩
        rw [ihr (fun i : Fin (r' + 1) => f i.succ), BRRat.add_assoc]
        have hc : f (⟨r', by omega⟩ : Fin (r' + 1)).succ + f 0 = f 0 + f ⟨r' + 1, by omega⟩ := BRRat.add_comm _ _
        rw [hc, ← BRRat.add_assoc]
        rfl
    have hf := hsplit v (fun j : Fin (v + 1) => evalLF (T j) z * evalLF (T j) z)
    change BRRat.ofNat n * (finSum (fun j : Fin v => evalLF (T ⟨j.1, by omega⟩) z * evalLF (T ⟨j.1, by omega⟩) z) +
        evalLF (T ⟨v, by omega⟩) z * evalLF (T ⟨v, by omega⟩) z) + finSum x * finSum x = _
    rw [← hf, hT z]
  rcases elim_all v L X W hid with ⟨q₁, q₂, hq⟩
  rcases BRRat.clear_denom_pair n q₁ q₂ hq with ⟨d, hd_pos, u, w, hduw⟩
  exact rat_sum_two_sq_implies_int n d hd_pos u w hduw

/-! ## Part 5: Infinite Excluded Family & Explicit Projective Planes (`PG(2,2)`, `PG(2,3)`) -/

/-- **Theorem 6 (Infinite Excluded Family)**:
    If `n ≥ 1`, `n ≡ 1` or `2 (mod 4)`, and some prime `p ≡ 3 (mod 4)` divides `n` to an odd
    power (`p ∣ n` and `¬ p² ∣ n`), then NO projective plane of order `n` exists. -/
theorem no_projective_plane_of_prime_mod4_sqfree (n p : Nat) (hn : 1 ≤ n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) (hp : IsPrime p) (hp4 : p % 4 = 3)
    (hd : p ∣ n) (hsq : ¬ (p * p ∣ n)) (P : ProjectivePlane n) : False :=
  not_sum_two_sq_of_prime_mod4_sqfree n p hp hp4 hd hsq (bruck_ryser_theorem n hn hmod P)

private theorem isPrime_of_decide {p : Nat} (h1 : 2 ≤ p)
    (h2 : (List.range (p + 1)).all (fun d => !decide (d ∣ p) || decide (d = 1 ∨ d = p)) = true) :
    IsPrime p := by
  refine ⟨h1, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hmem : d ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h2 d hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hall
  rcases hall with hnd | heq
  · exact absurd hd hnd
  · exact heq

/-- **Theorem 7 (Explicit Non-Existence at Orders 6, 14, 21, 22)**: -/
theorem no_projective_plane_order_6_14_21_22 :
    (ProjectivePlane 6 → False) ∧
    (ProjectivePlane 14 → False) ∧
    (ProjectivePlane 21 → False) ∧
    (ProjectivePlane 22 → False) := by
  have hp3 : IsPrime 3 := isPrime_of_decide (by omega) (by decide)
  have hp7 : IsPrime 7 := isPrime_of_decide (by omega) (by decide)
  have hp11 : IsPrime 11 := isPrime_of_decide (by omega) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_projective_plane_of_prime_mod4_sqfree 6 3 (by omega) (Or.inr rfl) hp3 rfl ⟨2, rfl⟩ (by decide)
  · exact no_projective_plane_of_prime_mod4_sqfree 14 7 (by omega) (Or.inr rfl) hp7 rfl ⟨2, rfl⟩ (by decide)
  · exact no_projective_plane_of_prime_mod4_sqfree 21 3 (by omega) (Or.inl rfl) hp3 rfl ⟨7, rfl⟩ (by decide)
  · exact no_projective_plane_of_prime_mod4_sqfree 22 11 (by omega) (Or.inr rfl) hp11 rfl ⟨2, rfl⟩ (by decide)

/-- **Theorem 8 (Fano Plane `PG(2, 2)` Exists)**:
    Explicit construction via Singer difference set `{0, 1, 3} mod 7`. -/
theorem fano_plane_exists : Nonempty (ProjectivePlane 2) := by
  refine ⟨⟨fun p l => decide ((l.1 + 7 - p.1) % 7 ∈ [0, 1, 3]), ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · decide

/-- **Theorem 9 (`PG(2, 3)` Exists)**:
    Explicit construction via Singer difference set `{0, 1, 3, 9} mod 13`. -/
theorem pg2_order3_exists : Nonempty (ProjectivePlane 3) := by
  refine ⟨⟨fun p l => decide ((l.1 + 13 - p.1) % 13 ∈ [0, 1, 3, 9]), ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · decide

end BruckRyser
