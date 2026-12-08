import FrontierMath.FiniteFieldChar

/-!
# Polynomial Method over Finite Fields: Chevalley–Warning, Ternary Quadratic Forms & Olson's Theorem

This module formalizes the Polynomial Method over `𝔽_p` in pure Lean 4.36.0
(zero Mathlib, zero `sorry`, standard axioms only):

1. **Part 1 — Fermat's Little Theorem & Univariate Root Bound**:
   - `fermat_little`: `a ^ (p - 1) % p = 1` for `a % p ≠ 0`.
   - `poly_roots_le_deg`: a nonzero univariate polynomial of degree `d` over `𝔽_p`
     has at most `d` roots in `𝔽_p`.
   - `sum_pow_mod_p`: `∑_{x ∈ 𝔽_p} x^k ≡ 0 (mod p)` whenever `k < p - 1`.
2. **Part 2 — Chevalley–Warning Theorem**:
   - `sum_monomial_mod_p`: `∑_{x ∈ 𝔽_p^m} x^e ≡ 0 (mod p)` whenever `deg(e) < m * (p - 1)`.
   - `chevalley_warning_system`: the number of common zeros in `𝔽_p^m` of polynomials
     `F₁, ..., F_r` with `∑ deg(F_j) < m` is divisible by `p`.
   - `chevalley_nontrivial_zero`: if `0` is a common zero and `∑ deg(F_j) < m`,
     then a nonzero common zero exists in `𝔽_p^m`.
3. **Part 3 — Cross-Domain Applications & Exact Sharpness**:
   - `quadratic_form_three_vars`: every ternary quadratic form `a x² + b y² + c z² ≡ 0 (mod p)`
     has a nontrivial solution in `𝔽_p³`.
   - `chevalley_warning_sharp`: for every odd prime `p`, there exists a 2-variable quadratic form
     `x² - r y²` with only the trivial zero (`∑ deg = 2 = m`).
   - `olson_zero_sum`: **Olson's Theorem (1969)** — any `d * (p - 1) + 1` vectors in `𝔽_p^d`
     contain a nonempty subset summing to `0 (mod p)`.
   - `olson_sharp`: explicit sharpness construction of `d * (p - 1)` vectors with no
     nonempty zero-sum subset.
-/

namespace ChevalleyWarning

open FiniteFieldChar

/-! ## Helper Summation & List Lemmas -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (L1 L2 : List Nat) :
    sumNat (L1 ++ L2) = sumNat L1 + sumNat L2 := by
  induction L1 with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map_add {α : Type} (L : List α) (f g : α → Nat) :
    sumNat (L.map (fun x => f x + g x)) = sumNat (L.map f) + sumNat (L.map g) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat, ih]
    omega

theorem sumNat_map_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumNat (L.map (fun x => c * f x)) = c * sumNat (L.map f) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat, ih, Nat.mul_add]

theorem sumNat_map_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    sumNat (L.map (fun x => f x * c)) = sumNat (L.map f) * c := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat, ih, Nat.add_mul]

theorem sumNat_mod_congr {α : Type} (p : Nat) (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x % p = g x % p) :
    sumNat (L.map f) % p = sumNat (L.map g) % p := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.add_mod, ha, ht, ← Nat.add_mod]

private theorem sumNat_map_erase {α : Type} [DecidableEq α] (g : α → Nat) :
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
      have ih := sumNat_map_erase g xs a hax
      omega

theorem sumNat_eq_of_nodup_equiv {α : Type} [DecidableEq α] (g : α → Nat) :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup →
      (∀ x, x ∈ L1 ↔ x ∈ L2) →
      sumNat (L1.map g) = sumNat (L2.map g)
  | [], L2, _, _, heq => by
    cases L2 with
    | nil => rfl
    | cons b _ => exact absurd ((heq b).mpr List.mem_cons_self) (by simp)
  | a :: t, L2, hnd1, hnd2, heq => by
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ L2 := (heq a).mp List.mem_cons_self
    have hsplit := sumNat_map_erase g L2 a ha2
    have hnd_er : (L2.erase a).Nodup := hnd2.erase a
    have heq' : ∀ x, x ∈ t ↔ x ∈ L2.erase a := by
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := fun h => hnd1.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr ((heq x).mp (List.mem_cons_of_mem _ hx))
      · intro hx
        have hxa : x ≠ a := ne_of_mem_erase_nodup hnd2 hx
        have hx2 : x ∈ L2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | ht
        · exact absurd rfl hxa
        · exact ht
    have ih := sumNat_eq_of_nodup_equiv g t (L2.erase a) hnd1.2 hnd_er heq'
    simp only [List.map_cons, sumNat]
    omega

private theorem pow_mod_eq (a b p : Nat) : (a % p) ^ b % p = a ^ b % p := by
  induction b with
  | zero => simp
  | succ b' ih =>
    simp only [Nat.pow_succ]
    rw [Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases ha : p a
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p h.2⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p h.2

private theorem sub_mod_eq_zero_of_mod_eq {a b p : Nat} (hle : b ≤ a) (h : a % p = b % p) :
    (a - b) % p = 0 := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  have hsub : a - b = p * (a / p - b / p) := by
    rw [Nat.mul_sub]
    omega
  rw [hsub, Nat.mul_mod_right]

private theorem mod_eq_of_sub_mod_zero {a b p : Nat} (hle : b ≤ a) (h : (a - b) % p = 0) :
    a % p = b % p := by
  rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
  have ha : a = p * q + b := by omega
  rw [ha, Nat.mul_add_mod]

private theorem mul_inv_cancel_mod {p a x : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) (hx : x < p) :
    (invMod p a * ((a * x) % p)) % p = x := by
  have hinv := mul_invMod_eq_one hp ha
  rw [Nat.mul_mod (invMod p a), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_comm (invMod p a) a, Nat.mul_mod (a * invMod p a), hinv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hx]

/-! ## Part 1: Fermat's Little Theorem & Univariate Root Bound over `𝔽_p` -/

private theorem prodList_not_dvd_of_all {p : Nat} (hp : IsPrime p) :
    ∀ (L : List Nat), (∀ x ∈ L, 1 ≤ x ∧ x < p) → ¬ (p ∣ prodList L)
  | [], _ => by
    simp only [prodList]
    intro hdvd
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have : 2 ≤ p := hp.1
    omega
  | x :: xs, hx => by
    simp only [prodList]
    intro hdvd
    rcases prime_dvd_mul hp hdvd with hx_dvd | hxs_dvd
    · have ⟨hx1, hxp⟩ := hx x List.mem_cons_self
      have : p ≤ x := Nat.le_of_dvd hx1 hx_dvd
      omega
    · exact prodList_not_dvd_of_all hp xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hxs_dvd

private theorem prodList_map_mul_mod (p a : Nat) (L : List Nat) :
    prodList (L.map (fun x => (a * x) % p)) % p = (a ^ L.length * prodList L) % p := by
  induction L with
  | nil => simp [prodList]
  | cons x xs ih =>
    simp only [List.map_cons, prodList, List.length_cons]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
    have hpow : a ^ (xs.length + 1) * (x * prodList xs) =
        (a * x) * (a ^ xs.length * prodList xs) := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hpow, Nat.mul_mod (a * x)]

/-- **Fermat's Little Theorem**: for any prime `p` and `a % p ≠ 0`, `a ^ (p - 1) % p = 1`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  let L1 := nzList p
  let L2 := L1.map (fun x => (a * x) % p)
  have hL1_nd : L1.Nodup := nzList_nodup p
  have hL2_nd : L2.Nodup := by
    apply nodup_map_inj _ hL1_nd
    intro x hx y hy heq
    have hx_mem := (mem_nzList_iff hp0).mp hx
    have hy_mem := (mem_nzList_iff hp0).mp hy
    have hcong : (invMod p a * ((a * x) % p)) % p = (invMod p a * ((a * y) % p)) % p := by
      rw [heq]
    rw [mul_inv_cancel_mod hp ha hx_mem.2, mul_inv_cancel_mod hp ha hy_mem.2] at hcong
    exact hcong
  have hsub : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx_mem := (mem_nzList_iff hp0).mp hx
    apply (mem_nzList_iff hp0).mpr
    refine ⟨?_, Nat.mod_lt _ hp0⟩
    have hnz : (a * x) % p ≠ 0 := by
      intro hd
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2
      · exact ha (Nat.mod_eq_zero_of_dvd h1)
      · have : p ≤ x := Nat.le_of_dvd hx_mem.1 h2
        omega
    omega
  have hlen : L2.length = L1.length := by simp [L2]
  have heqv : ∀ z, z ∈ L2 ↔ z ∈ L1 :=
    nodup_subset_iff_equiv_of_length_eq hL2_nd hL1_nd hlen hsub
  have hprod : prodList L2 % p = prodList L1 % p :=
    prodList_mod_eq_of_nodup_equiv p hL2_nd hL1_nd heqv
  rw [prodList_map_mul_mod, nzList_length (by omega)] at hprod
  have ha_pos : 0 < a := by
    by_cases h0 : a = 0
    · subst h0; simp at ha
    · omega
  have hpow_pos : 1 ≤ a ^ (p - 1) := pow_pos_of_pos ha_pos (p - 1)
  have hdiff_mod : ((a ^ (p - 1) - 1) * prodList L1) % p = 0 := by
    have hsplit : a ^ (p - 1) * prodList L1 - prodList L1 = (a ^ (p - 1) - 1) * prodList L1 := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [← hsplit]
    exact sub_mod_eq_zero_of_mod_eq (Nat.le_mul_of_pos_left _ hpow_pos) hprod
  have hdvd : p ∣ (a ^ (p - 1) - 1) * prodList L1 := Nat.dvd_of_mod_eq_zero hdiff_mod
  have hnot_prod : ¬ (p ∣ prodList L1) :=
    prodList_not_dvd_of_all hp L1 (fun x hx => (mem_nzList_iff hp0).mp hx)
  rcases prime_dvd_mul hp hdvd with hd1 | hd2
  · have hmod0 : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd1
    have h1 := mod_eq_of_sub_mod_zero hpow_pos hmod0
    rw [h1, Nat.mod_eq_of_lt hp2]
  · exact absurd hd2 hnot_prod

/-- Univariate polynomial evaluation (ascending coefficients `c₀ + c₁ x + ...`). -/
def evalPoly : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def evalPolyInt : List Nat → Int → Int
  | [], _ => 0
  | c :: cs, x => (c : Int) + x * evalPolyInt cs x

/-- Horner quotient polynomial for dividing `P` by `(x - r)`. -/
def quoPoly : List Nat → Nat → List Nat
  | [], _ => []
  | [_], _ => []
  | _ :: c2 :: cs, r => evalPoly (c2 :: cs) r :: quoPoly (c2 :: cs) r

theorem evalPolyInt_eq (P : List Nat) (x : Nat) :
    evalPolyInt P (x : Int) = (evalPoly P x : Int) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalPolyInt, evalPoly, ih]
    omega

theorem quoPoly_length : ∀ (P : List Nat) (r : Nat),
    P ≠ [] → (quoPoly P r).length = P.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | _ :: c2 :: cs, r, _ => by
    have ih := quoPoly_length (c2 :: cs) r (by simp)
    simp only [quoPoly, List.length_cons] at ih ⊢
    omega

theorem quoPoly_getLast : ∀ (P : List Nat) (r : Nat) (h2 : 2 ≤ P.length),
    (quoPoly P r).getLast (by
      have hlen := quoPoly_length P r (by intro h; subst h; simp at h2)
      intro hq; rw [hq] at hlen; simp at hlen; omega) =
    P.getLast (by intro h; subst h; simp at h2)
  | [], _, h2 => by simp at h2
  | [_], _, h2 => by simp at h2
  | _ :: [c2], _, _ => rfl
  | _ :: c2 :: c3 :: cs, r, _ => by
    cases cs with
    | nil => rfl
    | cons c4 cs' =>
      have ih := quoPoly_getLast (c2 :: c3 :: c4 :: cs') r (by simp)
      simpa [quoPoly] using ih

theorem evalPolyInt_sub_eq : ∀ (P : List Nat) (x : Int) (r : Nat),
    evalPolyInt P x - (evalPoly P r : Int) = (x - (r : Int)) * evalPolyInt (quoPoly P r) x
  | [], _, _ => by simp [evalPolyInt, evalPoly, quoPoly]
  | [c], x, r => by simp [evalPolyInt, evalPoly, quoPoly]
  | c1 :: c2 :: cs, x, r => by
    have ih := evalPolyInt_sub_eq (c2 :: cs) x r
    simp only [evalPolyInt, evalPoly, quoPoly]
    have hdiff : ((c1 : Int) + x * ((c2 : Int) + x * evalPolyInt cs x)) -
        ((c1 + r * (c2 + r * evalPoly cs r) : Nat) : Int) =
        (x - (r : Int)) * ((c2 + r * evalPoly cs r : Nat) : Int) +
        x * (evalPolyInt (c2 :: cs) x - (evalPoly (c2 :: cs) r : Int)) := by
      simp only [evalPolyInt, evalPoly, Int.natCast_add, Int.natCast_mul]
      rw [Int.sub_mul, Int.mul_sub]
      omega
    rw [hdiff, ih, Int.mul_add, Int.mul_left_comm x (x - (r : Int))]

/-- **Theorem 1 (Univariate Root Bound over `𝔽_p`)**:
    A polynomial `P` of degree `d = P.length - 1` whose leading coefficient is nonzero mod `p`
    has at most `d` roots in `List.range p`. -/
theorem poly_roots_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (k : Nat) (P : List Nat) (hne : P ≠ []), P.length = k + 1 →
      P.getLast hne % p ≠ 0 →
      ((List.range p).filter (fun x => decide (evalPoly P x % p = 0))).length ≤ k
  | 0, P, hne, hlen, hlead => by
    cases P with
    | nil => exact absurd rfl hne
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [List.getLast_singleton] at hlead
        have hempty : (List.range p).filter (fun x => decide (evalPoly [c] x % p = 0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x _
          simp [evalPoly, hlead]
        rw [hempty]
        simp
      | cons _ _ => simp at hlen
  | k' + 1, P, hne, hlen, hlead => by
    have hp2 : 2 ≤ p := hp.1
    have hP2 : 2 ≤ P.length := by omega
    let R := (List.range p).filter (fun x => decide (evalPoly P x % p = 0))
    cases hR : R with
    | nil => change R.length ≤ k' + 1; rw [hR]; simp
    | cons r rs =>
      have hr_mem_R : r ∈ R := by rw [hR]; exact List.mem_cons_self
      have hr_lt : r < p := List.mem_range.mp (List.mem_filter.mp hr_mem_R).1
      have hr_root : evalPoly P r % p = 0 := of_decide_eq_true (List.mem_filter.mp hr_mem_R).2
      let Q := quoPoly P r
      have hQ_len : Q.length = k' + 1 := by
        rw [quoPoly_length P r hne]
        omega
      have hQ_ne : Q ≠ [] := by intro h; rw [h] at hQ_len; simp at hQ_len
      have hQ_lead : Q.getLast hQ_ne % p ≠ 0 := by
        have hg := quoPoly_getLast P r hP2
        simpa [Q, hg] using hlead
      have ih := poly_roots_le_deg hp k' Q hQ_ne hQ_len hQ_lead
      let RQ := (List.range p).filter (fun x => decide (evalPoly Q x % p = 0))
      have hsub_rs : ∀ x ∈ rs, x ∈ RQ := by
        intro x hx
        have hx_mem_R : x ∈ R := by rw [hR]; exact List.mem_cons_of_mem _ hx
        have hx_lt : x < p := List.mem_range.mp (List.mem_filter.mp hx_mem_R).1
        have hx_root : evalPoly P x % p = 0 := of_decide_eq_true (List.mem_filter.mp hx_mem_R).2
        have hR_nd : R.Nodup := nodup_filter _ List.nodup_range
        rw [hR, List.nodup_cons] at hR_nd
        have hxr : x ≠ r := fun heq => hR_nd.1 (heq ▸ hx)
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr hx_lt, decide_eq_true ?_⟩
        have hid := evalPolyInt_sub_eq P (x : Int) r
        rw [evalPolyInt_eq] at hid
        have hp_dvd_lhs : (p : Int) ∣ (evalPoly P x : Int) - (evalPoly P r : Int) := by
          have hx_d : (p : Int) ∣ (evalPoly P x : Int) :=
            Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hx_root)
          have hr_d : (p : Int) ∣ (evalPoly P r : Int) :=
            Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hr_root)
          exact Int.dvd_sub hx_d hr_d
        rw [hid, evalPolyInt_eq] at hp_dvd_lhs
        have hdvd_nat : p ∣ ((x : Int) - (r : Int)).natAbs * evalPoly Q x := by
          have h1 := Int.ofNat_dvd_left.mp hp_dvd_lhs
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
          exact h1
        rcases prime_dvd_mul hp hdvd_nat with hxr_dvd | hq_dvd
        · exfalso
          have hpos : 0 < ((x : Int) - (r : Int)).natAbs := by omega
          have hlt_p : ((x : Int) - (r : Int)).natAbs < p := by omega
          have hle_p : p ≤ ((x : Int) - (r : Int)).natAbs := Nat.le_of_dvd hpos hxr_dvd
          omega
        · exact Nat.mod_eq_zero_of_dvd hq_dvd
      have hR_nd : R.Nodup := nodup_filter _ List.nodup_range
      rw [hR, List.nodup_cons] at hR_nd
      have hrs_le : rs.length ≤ RQ.length :=
        length_le_of_nodup_subset hR_nd.2 hsub_rs
      have hlen_R : R.length = rs.length + 1 := by simp [hR]
      have hR_eq : R.length = ((List.range p).filter (fun x => decide (evalPoly P x % p = 0))).length := rfl
      have hRQ_eq : RQ.length ≤ k' := ih
      omega

private theorem evalPoly_replicate_zero_append_one (m : Nat) (x : Nat) :
    evalPoly (List.replicate m 0 ++ [1]) x = x ^ m := by
  induction m with
  | zero => simp [evalPoly]
  | succ m' ih =>
    simp only [List.replicate_succ, List.cons_append, evalPoly, ih, Nat.zero_add, Nat.pow_succ,
      Nat.mul_comm]

private theorem list_replicate_append_getLast (c : Nat) (m : Nat) :
    (c :: List.replicate m 0 ++ [1]).getLast (by simp) = 1 := by
  have hgen : ∀ (a : Nat) (L : List Nat), (a :: L ++ [1]).getLast (by simp) = 1 := by
    intro a L
    induction L generalizing a with
    | nil => rfl
    | cons b t ih => exact ih b
  exact hgen c (List.replicate m 0)

/-- **Theorem 2 (Sum of Powers over `𝔽_p`)**:
    For any prime `p` and `k < p - 1`, `∑_{x=0}^{p-1} x^k ≡ 0 (mod p)`. -/
theorem sum_pow_mod_p {p k : Nat} (hp : IsPrime p) (hk : k < p - 1) :
    sumNat ((List.range p).map (fun x => x ^ k)) % p = 0 := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  by_cases hk0 : k = 0
  · subst hk0
    have hconst : (List.range p).map (fun x => x ^ 0) = List.replicate p 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp [List.getElem_map, List.getElem_replicate]
    rw [hconst]
    have hrep : ∀ m, sumNat (List.replicate m 1) = m := by
      intro m; induction m with | zero => rfl | succ m' ih => simp [List.replicate_succ, sumNat, ih]; omega
    rw [hrep p, Nat.mod_self]
  · have hk1 : 1 ≤ k := by omega
    let P : List Nat := (p - 1) :: List.replicate (k - 1) 0 ++ [1]
    have hP_len : P.length = k + 1 := by
      simp [P]
      omega
    have hP_eval : ∀ x, evalPoly P x = (p - 1) + x ^ k := by
      intro x
      change evalPoly ((p - 1) :: (List.replicate (k - 1) 0 ++ [1])) x = (p - 1) + x ^ k
      rw [evalPoly, evalPoly_replicate_zero_append_one]
      have hpow : x * x ^ (k - 1) = x ^ k := by
        have hk_eq : (k - 1).succ = k := Nat.sub_add_cancel hk1
        rw [Nat.mul_comm x _, ← Nat.pow_succ, hk_eq]
      rw [hpow]
    have hP_lead : P.getLast (by simp [P]) % p ≠ 0 := by
      rw [list_replicate_append_getLast]
      simp [Nat.mod_eq_of_lt hp2]
    have hroots := poly_roots_le_deg hp k P (by simp [P]) hP_len hP_lead
    let R := (List.range p).filter (fun x => decide (evalPoly P x % p = 0))
    have hex_a : ∃ a ∈ nzList p, evalPoly P a % p ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hsub : ∀ a ∈ nzList p, a ∈ R := by
        intro a ha
        have ha_mem := (mem_nzList_iff hp0).mp ha
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr ha_mem.2, decide_eq_true ?_⟩
        apply Classical.byContradiction
        intro hne
        exact hno ⟨a, ha, hne⟩
      have hle := length_le_of_nodup_subset (nzList_nodup p) hsub
      have hle' : (nzList p).length ≤ R.length := hle
      have hroots' : R.length ≤ k := hroots
      rw [nzList_length (by omega)] at hle'
      omega
    rcases hex_a with ⟨a, ha_nz, ha_nroot⟩
    have ha_mem := (mem_nzList_iff hp0).mp ha_nz
    have ha_mod : a % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt ha_mem.2]; omega
    have ha_pow_ne : a ^ k % p ≠ 1 := by
      intro heq
      apply ha_nroot
      rw [hP_eval, Nat.add_mod (p - 1) (a ^ k) p, heq, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      have : p - 1 + 1 = p := by omega
      rw [this, Nat.mod_self]
    let S := sumNat ((List.range p).map (fun x => x ^ k))
    let f : Nat → Nat := fun x => (a * x) % p
    have hmap_nd : ((List.range p).map f).Nodup := by
      apply nodup_map_inj _ List.nodup_range
      intro x hx y hy heq
      have hx_lt : x < p := List.mem_range.mp hx
      have hy_lt : y < p := List.mem_range.mp hy
      have hcong : (invMod p a * ((a * x) % p)) % p = (invMod p a * ((a * y) % p)) % p := by
        dsimp only [f] at heq
        rw [heq]
      rw [mul_inv_cancel_mod hp ha_mod hx_lt, mul_inv_cancel_mod hp ha_mod hy_lt] at hcong
      exact hcong
    have hmap_sub : ∀ z ∈ (List.range p).map f, z ∈ List.range p := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact List.mem_range.mpr (Nat.mod_lt _ hp0)
    have hmap_eqv : ∀ z, z ∈ (List.range p).map f ↔ z ∈ List.range p :=
      nodup_subset_iff_equiv_of_length_eq hmap_nd List.nodup_range (by simp) hmap_sub
    have hsum_eq : sumNat (((List.range p).map f).map (fun z => z ^ k)) = S :=
      sumNat_eq_of_nodup_equiv (fun z => z ^ k) ((List.range p).map f) (List.range p)
        hmap_nd List.nodup_range hmap_eqv
    have hsum_mod : (a ^ k * S) % p = S % p := by
      have h1 : sumNat (((List.range p).map f).map (fun z => z ^ k)) % p =
          sumNat ((List.range p).map (fun x => a ^ k * x ^ k)) % p := by
        rw [List.map_map]
        apply sumNat_mod_congr
        intro x _
        dsimp only [Function.comp_def, f]
        rw [pow_mod_eq, Nat.mul_pow]
      rw [hsum_eq, sumNat_map_mul_left] at h1
      exact h1.symm
    have hpow_pos : 1 ≤ a ^ k := pow_pos_of_pos ha_mem.1 k
    have hdiff_mod : ((a ^ k - 1) * S) % p = 0 := by
      have hsplit : a ^ k * S - S = (a ^ k - 1) * S := by rw [Nat.sub_mul, Nat.one_mul]
      rw [← hsplit]
      exact sub_mod_eq_zero_of_mod_eq (Nat.le_mul_of_pos_left _ hpow_pos) hsum_mod
    have hdvd : p ∣ (a ^ k - 1) * S := Nat.dvd_of_mod_eq_zero hdiff_mod
    have hnot_ak : ¬ (p ∣ a ^ k - 1) := by
      intro hd
      have hm0 : (a ^ k - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1 := mod_eq_of_sub_mod_zero hpow_pos hm0
      apply ha_pow_ne
      rw [h1, Nat.mod_eq_of_lt hp2]
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · exact absurd h1 hnot_ak
    · exact Nat.mod_eq_zero_of_dvd h2

/-! ## Part 2: Multivariate Polynomials & Chevalley–Warning System Theorem -/

/-- All tuples `Fin m → Nat` with coordinates in `{0, ..., p - 1}`. -/
def allTuples : (m p : Nat) → List (Fin m → Nat)
  | 0, _ => [fun i => Fin.elim0 i]
  | m + 1, p =>
    (allTuples m p).flatMap fun t =>
      (List.range p).map fun a =>
        fun i : Fin (m + 1) => if h : i.val < m then t ⟨i.val, h⟩ else a

private theorem funext_fin_succ {m : Nat} {f g : Fin (m + 1) → Nat}
    (h1 : ∀ i : Fin m, f i.castSucc = g i.castSucc) (h2 : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨m, Nat.lt_succ_self m⟩) :
    f = g := by
  funext i
  by_cases hi : i.val < m
  · have : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
    rw [this]; exact h1 ⟨i.val, hi⟩
  · have : i = ⟨m, Nat.lt_succ_self m⟩ := by
      apply Fin.ext
      change i.val = m
      have := i.isLt
      omega
    rw [this]; exact h2

private theorem nodup_flatMap_disjoint {α β : Type} (L : List α) (f : α → List β)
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

theorem allTuples_nodup : ∀ (m p : Nat), (allTuples m p).Nodup
  | 0, _ => by simp [allTuples]
  | m + 1, p => by
    simp only [allTuples]
    apply nodup_flatMap_disjoint _ _ (allTuples_nodup m p)
    · intro t _
      apply nodup_map_inj _ List.nodup_range
      intro a _ b _ heq
      have hlast := congrFun heq ⟨m, Nat.lt_succ_self m⟩
      simpa using hlast
    · intro t1 _ t2 _ hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨a1, _, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨a2, _, heq⟩
      apply hne
      funext i
      have hci := congrFun heq i.castSucc
      simpa [i.isLt] using hci.symm

theorem mem_allTuples_iff : ∀ (m p : Nat) (x : Fin m → Nat),
    x ∈ allTuples m p ↔ ∀ i : Fin m, x i < p
  | 0, _, x => by
    simp only [allTuples, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | m + 1, p, x => by
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, a, ha, rfl⟩ i
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        exact (mem_allTuples_iff m p t).mp ht ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact ha
    · intro hx
      let t : Fin m → Nat := fun i => x i.castSucc
      have ht : t ∈ allTuples m p := (mem_allTuples_iff m p t).mpr (fun i => hx i.castSucc)
      refine ⟨t, ht, x ⟨m, Nat.lt_succ_self m⟩, hx ⟨m, Nat.lt_succ_self m⟩, ?_⟩
      apply funext_fin_succ
      · intro i; simp [t, i.isLt]
      · simp

/-- Multivariate polynomial over `m` variables as a list of `(coeff, exponent_tuple)` terms. -/
abbrev MVPoly (m : Nat) := List (Nat × (Fin m → Nat))

def monomEval {m : Nat} (e : Fin m → Nat) (x : Fin m → Nat) : Nat :=
  (List.finRange m).foldl (fun acc i => acc * x i ^ e i) 1

def evalMV {m : Nat} (P : MVPoly m) (x : Fin m → Nat) : Nat :=
  sumNat (P.map (fun t => t.1 * monomEval t.2 x))

def degMonom {m : Nat} (e : Fin m → Nat) : Nat :=
  sumNat ((List.finRange m).map e)

def DegBound {m : Nat} (D : Nat) (P : MVPoly m) : Prop :=
  ∀ t ∈ P, degMonom t.2 ≤ D

def addMonom {m : Nat} (e1 e2 : Fin m → Nat) : Fin m → Nat :=
  fun i => e1 i + e2 i

def mulMV {m : Nat} (P Q : MVPoly m) : MVPoly m :=
  P.flatMap (fun t1 => Q.map (fun t2 => (t1.1 * t2.1, addMonom t1.2 t2.2)))

def powMV {m : Nat} (P : MVPoly m) : Nat → MVPoly m
  | 0 => [(1, fun _ => 0)]
  | k + 1 => mulMV P (powMV P k)

def oneSubPowMV {m : Nat} (p : Nat) (P : MVPoly m) : MVPoly m :=
  (1, fun _ => 0) :: (powMV P (p - 1)).map (fun t => ((p - 1) * t.1, t.2))

def prodMV {m : Nat} : List (MVPoly m) → MVPoly m
  | [] => [(1, fun _ => 0)]
  | P :: Ps => mulMV P (prodMV Ps)

private theorem foldl_mul_init {α : Type} (L : List α) (f : α → Nat) (init : Nat) :
    L.foldl (fun acc i => acc * f i) init = init * L.foldl (fun acc i => acc * f i) 1 := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (init * f a), ih (f a), Nat.mul_assoc]

private theorem monomEval_zero {m : Nat} (x : Fin m → Nat) :
    monomEval (fun _ => 0) x = 1 := by
  unfold monomEval
  have h : ∀ (L : List (Fin m)), L.foldl (fun acc i => acc * x i ^ 0) 1 = 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldl_cons, Nat.pow_zero, Nat.mul_one, ih]
  exact h (List.finRange m)

private theorem monomEval_add {m : Nat} (e1 e2 x : Fin m → Nat) :
    monomEval (addMonom e1 e2) x = monomEval e1 x * monomEval e2 x := by
  unfold monomEval addMonom
  have h : ∀ (L : List (Fin m)),
      L.foldl (fun acc i => acc * x i ^ (e1 i + e2 i)) 1 =
      L.foldl (fun acc i => acc * x i ^ e1 i) 1 * L.foldl (fun acc i => acc * x i ^ e2 i) 1 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.one_mul]
      have hl := foldl_mul_init t (fun i => x i ^ (e1 i + e2 i)) (x a ^ (e1 a + e2 a))
      have hr1 := foldl_mul_init t (fun i => x i ^ e1 i) (x a ^ e1 a)
      have hr2 := foldl_mul_init t (fun i => x i ^ e2 i) (x a ^ e2 a)
      rw [hl, hr1, hr2, ih, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact h (List.finRange m)

private theorem monomEval_succ {m : Nat} (e : Fin (m + 1) → Nat) (t : Fin m → Nat) (a : Nat) :
    monomEval e (fun i : Fin (m + 1) => if h : i.val < m then t ⟨i.val, h⟩ else a) =
    monomEval (fun i : Fin m => e i.castSucc) t * a ^ e ⟨m, Nat.lt_succ_self m⟩ := by
  unfold monomEval
  have hfin : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hk2
      by_cases hk : k < m
      · rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
        simp
      · have hkm : k = m := by omega
        subst hkm
        rw [List.getElem_append_right (by simp)]
        simp
  rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hnot : ¬ (m < m) := Nat.lt_irrefl m
  simp only [hnot, ↓reduceDIte]
  congr 1
  have hfold : ∀ (L : List (Fin m)),
      (L.map Fin.castSucc).foldl (fun acc i =>
        acc * (if h : i.val < m then t ⟨i.val, h⟩ else a) ^ e i) 1 =
      L.foldl (fun acc i => acc * t i ^ e i.castSucc) 1 := by
    intro L
    have hgen : ∀ (init : Nat),
        (L.map Fin.castSucc).foldl (fun acc i =>
          acc * (if h : i.val < m then t ⟨i.val, h⟩ else a) ^ e i) init =
        L.foldl (fun acc i => acc * t i ^ e i.castSucc) init := by
      induction L with
      | nil => intro init; rfl
      | cons j js ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        exact ih _
    exact hgen 1
  exact hfold (List.finRange m)

private theorem sumNat_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Nat) :
    sumNat ((L.flatMap f).map g) = sumNat (L.map (fun x => sumNat ((f x).map g))) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat, ih]

private theorem sumNat_monomEval_factor :
    ∀ (m p : Nat) (e : Fin m → Nat),
      sumNat ((allTuples m p).map (monomEval e)) =
      (List.finRange m).foldl (fun acc i => acc * sumNat ((List.range p).map (fun a => a ^ e i))) 1
  | 0, _, _ => by
    simp [allTuples, monomEval, sumNat]
  | m + 1, p, e => by
    simp only [allTuples]
    rw [sumNat_flatMap]
    have hinner : ∀ t : Fin m → Nat,
        sumNat (((List.range p).map (fun a =>
          fun i : Fin (m + 1) => if h : i.val < m then t ⟨i.val, h⟩ else a)).map (monomEval e)) =
        monomEval (fun i : Fin m => e i.castSucc) t *
          sumNat ((List.range p).map (fun a => a ^ e ⟨m, Nat.lt_succ_self m⟩)) := by
      intro t
      rw [List.map_map]
      have hcongr : (List.range p).map (monomEval e ∘ fun a i => if h : i.val < m then t ⟨i.val, h⟩ else a) =
          (List.range p).map (fun a => monomEval (fun i : Fin m => e i.castSucc) t * a ^ e ⟨m, Nat.lt_succ_self m⟩) := by
        apply List.map_congr_left
        intro a _
        exact monomEval_succ e t a
      rw [hcongr, sumNat_map_mul_left]
    have houter : (allTuples m p).map (fun t => sumNat (((List.range p).map (fun a =>
          fun i : Fin (m + 1) => if h : i.val < m then t ⟨i.val, h⟩ else a)).map (monomEval e))) =
        (allTuples m p).map (fun t => monomEval (fun i : Fin m => e i.castSucc) t *
          sumNat ((List.range p).map (fun a => a ^ e ⟨m, Nat.lt_succ_self m⟩))) := by
      apply List.map_congr_left
      intro t _
      exact hinner t
    rw [houter, sumNat_map_mul_right, sumNat_monomEval_factor m p (fun i => e i.castSucc)]
    have hfin : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] := by
      apply List.ext_getElem
      · simp
      · intro k _ hk2
        simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hk2
        by_cases hk : k < m
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_map]; simp
        · have hkm : k = m := by omega
          subst hkm; rw [List.getElem_append_right (by simp)]; simp
    rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    have hfold : ∀ (L : List (Fin m)) (init : Nat),
        (L.map Fin.castSucc).foldl (fun acc i => acc * sumNat ((List.range p).map (fun a => a ^ e i))) init =
        L.foldl (fun acc i => acc * sumNat ((List.range p).map (fun a => a ^ e i.castSucc))) init := by
      intro L
      induction L with
      | nil => intro init; rfl
      | cons j js ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
    exact (hfold (List.finRange m) 1).symm

private theorem exists_lt_of_deg_lt : ∀ (m : Nat) (k : Nat) (e : Fin m → Nat),
    degMonom e < m * k → ∃ i : Fin m, e i < k
  | 0, _, _, h => by simp at h
  | m + 1, k, e, h => by
    unfold degMonom at h
    rw [List.finRange_succ, List.map_cons, sumNat] at h
    by_cases h0 : e 0 < k
    · exact ⟨0, h0⟩
    · have hsum_tail : sumNat ((List.finRange m).map (fun i => e i.succ)) < m * k := by
        have hmul : (m + 1) * k = k + m * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [List.map_map] at h
        change e 0 + sumNat ((List.finRange m).map (fun i => e i.succ)) < (m + 1) * k at h
        omega
      have hex := exists_lt_of_deg_lt m k (fun i => e i.succ) hsum_tail
      rcases hex with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩

private theorem dvd_foldl_mul_of_mem {α : Type} (p : Nat) (f : α → Nat) :
    ∀ (L : List α) (init : Nat), (∃ a ∈ L, p ∣ f a) →
      p ∣ L.foldl (fun acc i => acc * f i) init
  | [], _, ⟨_, h, _⟩ => by cases h
  | x :: xs, init, ⟨a, ha, hfa⟩ => by
    simp only [List.foldl_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | hxs
    · rw [foldl_mul_init xs f (init * f a)]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hfa init) _
    · exact dvd_foldl_mul_of_mem p f xs (init * f x) ⟨a, hxs, hfa⟩

/-- **Theorem 3 (Multivariate Monomial Sum Vanishing)**:
    If `deg(e) < m * (p - 1)`, then `∑_{x ∈ 𝔽_p^m} x^e ≡ 0 (mod p)`. -/
theorem sum_monomial_mod_p {m p : Nat} (hp : IsPrime p) (e : Fin m → Nat)
    (hdeg : degMonom e < m * (p - 1)) :
    sumNat ((allTuples m p).map (monomEval e)) % p = 0 := by
  rw [sumNat_monomEval_factor]
  rcases exists_lt_of_deg_lt m (p - 1) e hdeg with ⟨i, hi⟩
  have hdvd_i : p ∣ sumNat ((List.range p).map (fun a => a ^ e i)) :=
    Nat.dvd_of_mod_eq_zero (sum_pow_mod_p hp hi)
  exact Nat.mod_eq_zero_of_dvd
    (dvd_foldl_mul_of_mem p _ (List.finRange m) 1 ⟨i, List.mem_finRange i, hdvd_i⟩)

private theorem evalMV_append {m : Nat} (P Q : MVPoly m) (x : Fin m → Nat) :
    evalMV (P ++ Q) x = evalMV P x + evalMV Q x := by
  simp only [evalMV, List.map_append, sumNat_append]

private theorem evalMV_map_mul {m : Nat} (t1 : Nat × (Fin m → Nat)) (Q : MVPoly m) (x : Fin m → Nat) :
    evalMV (Q.map (fun t2 => (t1.1 * t2.1, addMonom t1.2 t2.2))) x =
      (t1.1 * monomEval t1.2 x) * evalMV Q x := by
  induction Q with
  | nil => simp [evalMV, sumNat]
  | cons t2 qs ihq =>
    simp only [List.map_cons, evalMV, sumNat] at ihq ⊢
    rw [ihq, monomEval_add, Nat.mul_add]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

private theorem evalMV_mulMV {m : Nat} (P Q : MVPoly m) (x : Fin m → Nat) :
    evalMV (mulMV P Q) x = evalMV P x * evalMV Q x := by
  induction P with
  | nil => simp [mulMV, evalMV, sumNat]
  | cons t1 ts ih =>
    simp only [mulMV, List.flatMap_cons]
    rw [evalMV_append]
    change evalMV (Q.map (fun t2 => (t1.1 * t2.1, addMonom t1.2 t2.2))) x +
        evalMV (mulMV ts Q) x = (t1.1 * monomEval t1.2 x + evalMV ts x) * evalMV Q x
    rw [ih, evalMV_map_mul, Nat.add_mul]

private theorem evalMV_powMV {m : Nat} (P : MVPoly m) (k : Nat) (x : Fin m → Nat) :
    evalMV (powMV P k) x = (evalMV P x) ^ k := by
  induction k with
  | zero =>
    simp [powMV, evalMV, sumNat, monomEval_zero]
  | succ k' ih =>
    simp only [powMV, evalMV_mulMV, ih, Nat.pow_succ, Nat.mul_comm]

private theorem evalMV_oneSubPowMV_mod {m p : Nat} (hp : IsPrime p) (P : MVPoly m) (x : Fin m → Nat) :
    evalMV (oneSubPowMV p P) x % p = if evalMV P x % p = 0 then 1 else 0 := by
  have hp2 : 2 ≤ p := hp.1
  dsimp only [oneSubPowMV]
  rw [evalMV]
  simp only [List.map_cons, sumNat, monomEval_zero, Nat.mul_one]
  have hmap_mul : sumNat (((powMV P (p - 1)).map (fun t => ((p - 1) * t.1, t.2))).map
      (fun t => t.1 * monomEval t.2 x)) =
      (p - 1) * evalMV (powMV P (p - 1)) x := by
    rw [List.map_map]
    have hcongr : (powMV P (p - 1)).map ((fun t : Nat × (Fin m → Nat) => t.1 * monomEval t.2 x) ∘
        fun t => ((p - 1) * t.1, t.2)) =
        (powMV P (p - 1)).map (fun t => (p - 1) * (t.1 * monomEval t.2 x)) := by
      apply List.map_congr_left
      intro t _
      simp [Nat.mul_assoc]
    rw [hcongr, sumNat_map_mul_left]
    rfl
  rw [hmap_mul, evalMV_powMV]
  by_cases hz : evalMV P x % p = 0
  · simp only [hz, ↓reduceIte]
    have hpow0 : (evalMV P x) ^ (p - 1) % p = 0 := by
      rw [← pow_mod_eq, hz, Nat.zero_pow (by omega), Nat.zero_mod]
    rw [Nat.add_mod 1, Nat.mul_mod (p - 1), hpow0, Nat.mul_zero, Nat.zero_mod,
        Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp2]
  · simp only [hz, ↓reduceIte]
    have hflt := fermat_little hp hz
    rw [Nat.add_mod 1, Nat.mul_mod (p - 1), hflt, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p),
        Nat.add_comm, Nat.sub_add_cancel (by omega), Nat.mod_self]

private theorem degMonom_zero {m : Nat} : degMonom (fun _ : Fin m => 0) = 0 := by
  unfold degMonom
  have h : ∀ (L : List (Fin m)), sumNat (L.map (fun _ => 0)) = 0 := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumNat, ih]
  exact h (List.finRange m)

private theorem degMonom_add {m : Nat} (e1 e2 : Fin m → Nat) :
    degMonom (addMonom e1 e2) = degMonom e1 + degMonom e2 := by
  unfold degMonom addMonom
  exact sumNat_map_add (List.finRange m) e1 e2

private theorem degBound_mulMV {m D1 D2 : Nat} {P Q : MVPoly m}
    (hP : DegBound D1 P) (hQ : DegBound D2 Q) :
    DegBound (D1 + D2) (mulMV P Q) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨t1, ht1, ht2'⟩
  rcases List.mem_map.mp ht2' with ⟨t2, ht2, rfl⟩
  rw [degMonom_add]
  have := hP t1 ht1
  have := hQ t2 ht2
  omega

private theorem degBound_powMV {m D : Nat} {P : MVPoly m} (hP : DegBound D P) :
    ∀ k : Nat, DegBound (k * D) (powMV P k)
  | 0 => by
    intro t ht
    simp only [powMV, List.mem_singleton] at ht
    subst ht
    simp [degMonom_zero]
  | k + 1 => by
    have ih := degBound_powMV hP k
    have hmul := degBound_mulMV hP ih
    have heq : D + k * D = (k + 1) * D := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [heq] at hmul
    exact hmul

private theorem degBound_oneSubPowMV {m p D : Nat} {P : MVPoly m} (hP : DegBound D P) :
    DegBound ((p - 1) * D) (oneSubPowMV p P) := by
  intro t ht
  simp only [oneSubPowMV, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨t', ht', rfl⟩
  · simp [degMonom_zero]
  · exact degBound_powMV hP (p - 1) t' ht'

private theorem evalMV_prodMV {m : Nat} (Ps : List (MVPoly m)) (x : Fin m → Nat) :
    evalMV (prodMV Ps) x = prodList (Ps.map (fun P => evalMV P x)) := by
  induction Ps with
  | nil => simp [prodMV, evalMV, sumNat, monomEval_zero]
  | cons P Ps' ih => simp [prodMV, evalMV_mulMV, ih]

private theorem degBound_prodMV {m : Nat} :
    ∀ (Ps : List (MVPoly m)) (Ds : List Nat),
      Ps.length = Ds.length →
      (∀ (j : Nat) (hp : j < Ps.length) (hd : j < Ds.length), DegBound (Ds[j]'hd) (Ps[j]'hp)) →
      DegBound (sumNat Ds) (prodMV Ps)
  | [], [], _, _ => by
    intro t ht
    simp only [prodMV, List.mem_singleton] at ht
    subst ht
    simp [degMonom_zero]
  | P :: Ps', D :: Ds', hlen, hdeg => by
    simp only [List.length_cons] at hlen
    have hP : DegBound D P := hdeg 0 (by simp) (by simp)
    have hPs' : DegBound (sumNat Ds') (prodMV Ps') :=
      degBound_prodMV Ps' Ds' (by omega) (fun j hp hd => hdeg (j + 1) (by simp; omega) (by simp; omega))
    simp only [prodMV, sumNat]
    exact degBound_mulMV hP hPs'
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private theorem sumNat_evalMV_eq_swap {m : Nat} (G : MVPoly m) (X : List (Fin m → Nat)) :
    sumNat (X.map (evalMV G)) = sumNat (G.map (fun t => t.1 * sumNat (X.map (monomEval t.2)))) := by
  induction G with
  | nil =>
    simp only [List.map_nil, sumNat]
    induction X with
    | nil => rfl
    | cons _ _ ih => simp [evalMV, sumNat, ih]
  | cons t ts ih =>
    have hexp : X.map (evalMV (t :: ts)) = X.map (fun x => t.1 * monomEval t.2 x + evalMV ts x) := by
      apply List.map_congr_left
      intro x _
      simp [evalMV, sumNat]
    rw [hexp, sumNat_map_add, sumNat_map_mul_left, ih]
    simp [sumNat]

private theorem prodList_ite_one_zero {α : Type} (L : List α) (f : α → Nat) (p : Nat) :
    prodList (L.map (fun a => if f a % p = 0 then 1 else 0)) =
    if L.all (fun a => decide (f a % p = 0)) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, prodList, List.all_cons, ih]
    by_cases ha : f a % p = 0
    · simp only [ha, ↓reduceIte, Nat.one_mul]
      simp
    · simp [ha]

private theorem prodList_mod_congr {α : Type} (p : Nat) (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x % p = g x % p) :
    prodList (L.map f) % p = prodList (L.map g) % p := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, prodList]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.mul_mod, ha, ht, ← Nat.mul_mod]

/-- **Theorem 4 (Chevalley–Warning Theorem, System Form)**:
    Let `p` be prime and `Fs` be a system of `m`-variable polynomials over `𝔽_p`
    with degree bounds `Ds` such that `∑ Ds < m`.
    Then the number of common zeros of `Fs` in `𝔽_p^m` is divisible by `p`. -/
theorem chevalley_warning_system {m p : Nat} (hp : IsPrime p)
    (Fs : List (MVPoly m)) (Ds : List Nat)
    (hlen : Fs.length = Ds.length)
    (hdeg : ∀ (j : Nat) (hf : j < Fs.length) (hd : j < Ds.length), DegBound (Ds[j]'hd) (Fs[j]'hf))
    (hsum_deg : sumNat Ds < m) :
    ((allTuples m p).filter (fun x => Fs.all (fun F => decide (evalMV F x % p = 0)))).length % p = 0 := by
  have hp2 : 2 ≤ p := hp.1
  let Gs := Fs.map (oneSubPowMV p)
  let G := prodMV Gs
  let Ds' := Ds.map ((p - 1) * ·)
  have hG_deg : DegBound (sumNat Ds') G := by
    apply degBound_prodMV Gs Ds' (by simp [Gs, Ds', hlen])
    intro j hgs hds
    simp only [Gs, Ds', List.getElem_map]
    exact degBound_oneSubPowMV (hdeg j (by simp [Gs] at hgs; exact hgs) (by simp [Ds'] at hds; exact hds))
  have hsum_Ds' : sumNat Ds' = (p - 1) * sumNat Ds := by
    have h := sumNat_map_mul_left Ds (p - 1) (fun x => x)
    simpa [Ds'] using h
  have hG_bound : DegBound ((p - 1) * sumNat Ds) G := hsum_Ds' ▸ hG_deg
  have hlt_m : (p - 1) * sumNat Ds < m * (p - 1) := by
    rw [Nat.mul_comm (p - 1) (sumNat Ds)]
    exact Nat.mul_lt_mul_of_pos_right hsum_deg (by omega)
  have hsum_G : sumNat ((allTuples m p).map (evalMV G)) % p = 0 := by
    rw [sumNat_evalMV_eq_swap]
    apply Nat.mod_eq_zero_of_dvd
    have hzero_terms : ∀ t ∈ G, (t.1 * sumNat ((allTuples m p).map (monomEval t.2))) % p = 0 := by
      intro t ht
      have hdeg_t : degMonom t.2 < m * (p - 1) := Nat.lt_of_le_of_lt (hG_bound t ht) hlt_m
      have hm0 := sum_monomial_mod_p hp t.2 hdeg_t
      rw [Nat.mul_mod, hm0, Nat.mul_zero, Nat.zero_mod]
    have hmod_G : sumNat (G.map (fun t => t.1 * sumNat ((allTuples m p).map (monomEval t.2)))) % p =
        sumNat (G.map (fun _ => 0)) % p :=
      sumNat_mod_congr p G _ (fun _ => 0) (fun t ht => by simpa using hzero_terms t ht)
    have hzero_list : ∀ (K : List (Nat × (Fin m → Nat))), sumNat (K.map (fun _ => 0)) = 0 := by
      intro K; induction K with | nil => rfl | cons _ _ ih => simp [sumNat, ih]
    rw [hzero_list G, Nat.zero_mod] at hmod_G
    exact Nat.dvd_of_mod_eq_zero hmod_G
  have hsum_count : sumNat ((allTuples m p).map (evalMV G)) % p =
      ((allTuples m p).filter (fun x => Fs.all (fun F => decide (evalMV F x % p = 0)))).length % p := by
    apply Eq.trans (sumNat_mod_congr p (allTuples m p) (evalMV G)
      (fun x => if Fs.all (fun F => decide (evalMV F x % p = 0)) then 1 else 0) _)
    · have hcnt : ∀ (X : List (Fin m → Nat)) (P : (Fin m → Nat) → Bool),
          sumNat (X.map (fun x => if P x then 1 else 0)) = (X.filter P).length := by
        intro X P
        induction X with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.filter_cons, sumNat]
          cases P x <;> simp [ih] <;> omega
      rw [hcnt]
    · intro x _
      simp only [G, Gs, evalMV_prodMV, List.map_map]
      rw [prodList_mod_congr p Fs _ (fun F => if evalMV F x % p = 0 then 1 else 0)
        (fun F _ => by
          dsimp only [Function.comp_def]
          rw [evalMV_oneSubPowMV_mod hp F x]
          split <;> simp [Nat.mod_eq_of_lt hp2])]
      rw [prodList_ite_one_zero]
  rw [← hsum_count, hsum_G]

/-- **Theorem 5 (Chevalley–Warning Nontrivial Zero Existence)**:
    If `0` is a common zero of `Fs` and `∑ deg(F_j) < m`, then `Fs` has a nonzero
    common zero `x ∈ [0, p)^m`. -/
theorem chevalley_nontrivial_zero {m p : Nat} (hp : IsPrime p)
    (Fs : List (MVPoly m)) (Ds : List Nat)
    (hlen : Fs.length = Ds.length)
    (hdeg : ∀ (j : Nat) (hf : j < Fs.length) (hd : j < Ds.length), DegBound (Ds[j]'hd) (Fs[j]'hf))
    (hsum_deg : sumNat Ds < m)
    (hzero : ∀ F ∈ Fs, evalMV F (fun _ => 0) % p = 0) :
    ∃ x : Fin m → Nat, (∀ i : Fin m, x i < p) ∧ (∃ i : Fin m, x i ≠ 0) ∧
      (∀ F ∈ Fs, evalMV F x % p = 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  let Z := (allTuples m p).filter (fun x => Fs.all (fun F => decide (evalMV F x % p = 0)))
  have hZ_mod := chevalley_warning_system hp Fs Ds hlen hdeg hsum_deg
  have h0_mem : (fun _ : Fin m => 0) ∈ Z := by
    apply List.mem_filter.mpr
    refine ⟨(mem_allTuples_iff m p _).mpr (fun _ => hp0), ?_⟩
    apply List.all_eq_true.mpr
    intro F hF
    exact decide_eq_true (hzero F hF)
  have hZ_pos : 1 ≤ Z.length := by
    cases hZ : Z with
    | nil => rw [hZ] at h0_mem; cases h0_mem
    | cons _ _ => simp
  have hZ_ge_p : p ≤ Z.length := by
    have hdvd : p ∣ Z.length := Nat.dvd_of_mod_eq_zero hZ_mod
    exact Nat.le_of_dvd hZ_pos hdvd
  have hZ_ge_2 : 2 ≤ Z.length := by omega
  have hex_ne : ∃ x ∈ Z, x ≠ (fun _ : Fin m => 0) := by
    cases hZ : Z with
    | nil => rw [hZ] at hZ_ge_2; simp at hZ_ge_2
    | cons x1 rest =>
      cases rest with
      | nil => rw [hZ] at hZ_ge_2; simp at hZ_ge_2
      | cons x2 _ =>
        have hnd : Z.Nodup := nodup_filter _ (allTuples_nodup m p)
        rw [hZ, List.nodup_cons] at hnd
        by_cases hx1 : x1 = (fun _ : Fin m => 0)
        · refine ⟨x2, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          intro hx2
          apply hnd.1
          rw [hx1, ← hx2]
          exact List.mem_cons_self
        · exact ⟨x1, List.mem_cons_self, hx1⟩
  rcases hex_ne with ⟨x, hxZ, hxne⟩
  have hxf := List.mem_filter.mp hxZ
  have hx_lt : ∀ i : Fin m, x i < p := (mem_allTuples_iff m p x).mp hxf.1
  have hx_nz : ∃ i : Fin m, x i ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hxne
    funext i
    apply Classical.byContradiction
    intro hi
    exact hno ⟨i, hi⟩
  have hx_root : ∀ F ∈ Fs, evalMV F x % p = 0 := by
    intro F hF
    exact of_decide_eq_true ((List.all_eq_true.mp hxf.2) F hF)
  exact ⟨x, hx_lt, hx_nz, hx_root⟩

/-! ## Part 3: Cross-Domain Applications & Exact Sharpness -/

private def deg2At (m : Nat) (k : Fin m) : Fin m → Nat :=
  fun i => if i = k then 2 else 0

private theorem monomEval_deg2At {m : Nat} (k : Fin m) (x : Fin m → Nat) :
    monomEval (deg2At m k) x = x k * x k := by
  unfold monomEval deg2At
  have hgen : ∀ (L : List (Fin m)), L.Nodup → k ∈ L →
      L.foldl (fun acc i => acc * x i ^ (if i = k then 2 else 0)) 1 = x k * x k := by
    intro L hnd hk
    induction L with
    | nil => cases hk
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons] at hk ⊢
      rcases hk with hka | ht
      · subst hka
        have h0 : ∀ (K : List (Fin m)) (init : Nat), k ∉ K →
            K.foldl (fun acc i => acc * x i ^ (if i = k then 2 else 0)) init = init := by
          intro K
          induction K with
          | nil => intro init _; rfl
          | cons b s ih_k =>
            intro init hb
            have hne : b ≠ k := fun h => hb (h ▸ List.mem_cons_self)
            simp only [List.foldl_cons, hne, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
            exact ih_k init (fun h => hb (List.mem_cons_of_mem _ h))
        simp only [↓reduceIte, Nat.one_mul, h0 t _ hnd.1, Nat.pow_two]
      · have hne : a ≠ k := fun h => hnd.1 (h ▸ ht)
        simp only [hne, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
        exact ih hnd.2 ht
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange k)

private theorem degMonom_deg2At {m : Nat} (k : Fin m) :
    degMonom (deg2At m k) = 2 := by
  unfold degMonom deg2At
  have hgen : ∀ (L : List (Fin m)), L.Nodup → k ∈ L →
      sumNat (L.map (fun i => if i = k then 2 else 0)) = 2 := by
    intro L hnd hk
    induction L with
    | nil => cases hk
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, sumNat, List.mem_cons] at hk ⊢
      rcases hk with hka | ht
      · subst hka
        have h0 : ∀ (K : List (Fin m)), k ∉ K →
            sumNat (K.map (fun i => if i = k then 2 else 0)) = 0 := by
          intro K
          induction K with
          | nil => intro _; rfl
          | cons b s ih_k =>
            intro hb
            have hne : b ≠ k := fun h => hb (h ▸ List.mem_cons_self)
            simp only [List.map_cons, sumNat, hne, ↓reduceIte, Nat.zero_add]
            exact ih_k (fun h => hb (List.mem_cons_of_mem _ h))
        simp [h0 t hnd.1]
      · have hne : a ≠ k := fun h => hnd.1 (h ▸ ht)
        simp only [hne, ↓reduceIte, Nat.zero_add]
        exact ih hnd.2 ht
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange k)

/-- **Theorem 6 (Ternary Quadratic Forms over `𝔽_p`)**:
    For any prime `p` and coefficients `a, b, c`, there exists a nontrivial solution
    `(x, y, z) ∈ [0, p)^3` to `a x² + b y² + c z² ≡ 0 (mod p)`. -/
theorem quadratic_form_three_vars {p : Nat} (hp : IsPrime p) (a b c : Nat) :
    ∃ x y z : Nat, x < p ∧ y < p ∧ z < p ∧ ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (a * (x * x) + b * (y * y) + c * (z * z)) % p = 0 := by
  let F : MVPoly 3 := [(a, deg2At 3 0), (b, deg2At 3 1), (c, deg2At 3 2)]
  have hdeg : ∀ (j : Nat) (hf : j < [F].length) (hd : j < [2].length),
      DegBound ([2][j]'hd) ([F][j]'hf) := by
    intro j hf hd
    have hj : j = 0 := by simp at hf; omega
    subst hj
    intro t ht
    simp only [List.getElem_cons_zero, F, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht_nil
    · simp [degMonom_deg2At]
    · simp [degMonom_deg2At]
    · simp [degMonom_deg2At]
    · cases ht_nil
  have hzero : ∀ P ∈ [F], evalMV P (fun _ => 0) % p = 0 := by
    intro P hP
    simp only [List.mem_singleton] at hP
    subst hP
    simp [F, evalMV, sumNat, monomEval_deg2At]
  rcases chevalley_nontrivial_zero hp [F] [2] rfl hdeg (by simp [sumNat]) hzero with
    ⟨v, hv_lt, hv_nz, hv_root⟩
  refine ⟨v 0, v 1, v 2, hv_lt 0, hv_lt 1, hv_lt 2, ?_, ?_⟩
  · intro ⟨h0, h1, h2⟩
    rcases hv_nz with ⟨i, hi⟩
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact hi h0
    | 1 => exact hi h1
    | 2 => exact hi h2
  · have hF0 := hv_root F List.mem_cons_self
    simpa [F, evalMV, sumNat, monomEval_deg2At, Nat.add_assoc] using hF0

/-- **Theorem 7 (Sharpness of Chevalley–Warning for Degree 2 in 2 Variables)**:
    For every odd prime `p`, there exists `r < p` such that `x² + (p - r) y² ≡ 0 (mod p)`
    has only the trivial solution `(0, 0)` in `[0, p)²`. -/
theorem chevalley_warning_sharp {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ r : Nat, 1 ≤ r ∧ r < p ∧
      ∀ x y : Nat, x < p → y < p → (x * x + (p - r) * (y * y)) % p = 0 → x = 0 ∧ y = 0 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hqnr := card_qnr_eq hp hodd
  have hlen : 1 ≤ (qnrList p).length := by rw [hqnr]; omega
  cases hq : qnrList p with
  | nil => rw [hq] at hlen; simp at hlen
  | cons r _ =>
    have hr_mem : r ∈ qnrList p := by rw [hq]; exact List.mem_cons_self
    have hr_f := List.mem_filter.mp hr_mem
    have hr_nz := (mem_nzList_iff (by omega)).mp hr_f.1
    have hr_not_qr : isQuadRes p r = false := by
      have := hr_f.2
      simp only [Bool.not_eq_true'] at this
      exact this
    refine ⟨r, hr_nz.1, hr_nz.2, fun x y hx hy heq => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      simp only [Nat.mul_zero, Nat.add_zero] at heq
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero heq) with hx_d | hx_d
      · have : x % p = 0 := Nat.mod_eq_zero_of_dvd hx_d
        rw [Nat.mod_eq_of_lt hx] at this
        exact ⟨this, rfl⟩
      · have : x % p = 0 := Nat.mod_eq_zero_of_dvd hx_d
        rw [Nat.mod_eq_of_lt hx] at this
        exact ⟨this, rfl⟩
    · exfalso
      have hy_mod : y % p ≠ 0 := by rw [Nat.mod_eq_of_lt hy]; exact hy0
      have hinv := mul_invMod_eq_one hp hy_mod
      let z := (x * invMod p y) % p
      have hz_lt : z < p := Nat.mod_lt _ (by omega)
      have hz_sq : (z * z) % p = r % p := by
        have hx2 : (x * x) % p = (r * (y * y)) % p := by
          have hadd : (x * x + (p - r) * (y * y)) % p =
              (x * x + p * (y * y) - r * (y * y)) % p := by
            have : x * x + (p - r) * (y * y) = x * x + p * (y * y) - r * (y * y) := by
              rw [Nat.sub_mul]
              have hle : r * (y * y) ≤ p * (y * y) := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [this]
          have hzero_p : (x * x + p * (y * y)) % p = (x * x) % p := by
            rw [Nat.add_comm, Nat.mul_add_mod]
          have hsub_0 : ((x * x + p * (y * y)) - r * (y * y)) % p = 0 := by
            rw [← hadd]; exact heq
          have hle2 : r * (y * y) ≤ x * x + p * (y * y) := by
            have : r * (y * y) ≤ p * (y * y) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hcong := mod_eq_of_sub_mod_zero hle2 hsub_0
          rw [hzero_p] at hcong
          exact hcong
        calc
          (z * z) % p = ((x * invMod p y) * (x * invMod p y)) % p := by
            dsimp only [z]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((x * x) * (invMod p y * invMod p y)) % p := by
            congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = ((r * (y * y)) * (invMod p y * invMod p y)) % p := by
            rw [Nat.mul_mod (x * x), hx2, ← Nat.mul_mod]
          _ = (r * ((y * invMod p y) * (y * invMod p y))) % p := by
            congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = r % p := by
            rw [Nat.mul_mod r, Nat.mul_mod (y * invMod p y), hinv, Nat.one_mul,
                Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one, Nat.mod_mod]
      have hr_qr : isQuadRes p r = true := (isQuadRes_iff).mpr ⟨z, hz_lt, hz_sq⟩
      rw [hr_not_qr] at hr_qr
      cases hr_qr

private def powBasisAt {m : Nat} (k : Fin m) (exp : Nat) : Fin m → Nat :=
  fun i => if i = k then exp else 0

private theorem monomEval_powBasisAt {m : Nat} (k : Fin m) (exp : Nat) (x : Fin m → Nat) :
    monomEval (powBasisAt k exp) x = x k ^ exp := by
  unfold monomEval powBasisAt
  have hgen : ∀ (L : List (Fin m)), L.Nodup → k ∈ L →
      L.foldl (fun acc i => acc * x i ^ (if i = k then exp else 0)) 1 = x k ^ exp := by
    intro L hnd hk
    induction L with
    | nil => cases hk
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons] at hk ⊢
      rcases hk with hka | ht
      · subst hka
        have h0 : ∀ (K : List (Fin m)) (init : Nat), k ∉ K →
            K.foldl (fun acc i => acc * x i ^ (if i = k then exp else 0)) init = init := by
          intro K
          induction K with
          | nil => intro init _; rfl
          | cons b s ih_k =>
            intro init hb
            have hne : b ≠ k := fun h => hb (h ▸ List.mem_cons_self)
            simp only [List.foldl_cons, hne, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
            exact ih_k init (fun h => hb (List.mem_cons_of_mem _ h))
        simp only [↓reduceIte, Nat.one_mul, h0 t _ hnd.1]
      · have hne : a ≠ k := fun h => hnd.1 (h ▸ ht)
        simp only [hne, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
        exact ih hnd.2 ht
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange k)

private theorem degMonom_powBasisAt {m : Nat} (k : Fin m) (exp : Nat) :
    degMonom (powBasisAt k exp) = exp := by
  unfold degMonom powBasisAt
  have hgen : ∀ (L : List (Fin m)), L.Nodup → k ∈ L →
      sumNat (L.map (fun i => if i = k then exp else 0)) = exp := by
    intro L hnd hk
    induction L with
    | nil => cases hk
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, sumNat, List.mem_cons] at hk ⊢
      rcases hk with hka | ht
      · subst hka
        have h0 : ∀ (K : List (Fin m)), k ∉ K →
            sumNat (K.map (fun i => if i = k then exp else 0)) = 0 := by
          intro K
          induction K with
          | nil => intro _; rfl
          | cons b s ih_k =>
            intro hb
            have hne : b ≠ k := fun h => hb (h ▸ List.mem_cons_self)
            simp only [List.map_cons, sumNat, hne, ↓reduceIte, Nat.zero_add]
            exact ih_k (fun h => hb (List.mem_cons_of_mem _ h))
        simp [h0 t hnd.1]
      · have hne : a ≠ k := fun h => hnd.1 (h ▸ ht)
        simp only [hne, ↓reduceIte, Nat.zero_add]
        exact ih hnd.2 ht
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange k)

/-- **Theorem 8 (Olson's Zero-Sum Theorem in `𝔽_p^d`, 1969)**:
    For any prime `p`, dimension `d ≥ 1`, and `d * (p - 1) + 1` vectors in `ℕ^d`,
    there exists a nonempty subset of distinct indices whose vector sum is `≡ 0 (mod p)`
    in every coordinate. -/
theorem olson_zero_sum {p d : Nat} (hp : IsPrime p) (_hd : 1 ≤ d)
    (V : Fin (d * (p - 1) + 1) → Fin d → Nat) :
    ∃ S : List (Fin (d * (p - 1) + 1)), S.Nodup ∧ S ≠ [] ∧
      ∀ i : Fin d, sumNat (S.map (fun j => V j i)) % p = 0 := by
  have hp2 : 2 ≤ p := hp.1
  let m := d * (p - 1) + 1
  let makeF : Fin d → MVPoly m := fun i =>
    (List.finRange m).map (fun j => (V j i, powBasisAt j (p - 1)))
  let Fs : List (MVPoly m) := (List.finRange d).map makeF
  let Ds : List Nat := List.replicate d (p - 1)
  have hlen : Fs.length = Ds.length := by simp [Fs, Ds]
  have hdeg : ∀ (r : Nat) (hf : r < Fs.length) (hdr : r < Ds.length),
      DegBound (Ds[r]'hdr) (Fs[r]'hf) := by
    intro r hf hdr t ht
    simp only [Fs, List.getElem_map] at ht
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    simp only [Ds, List.getElem_replicate]
    rw [degMonom_powBasisAt]
    exact Nat.le_refl _
  have hsum_Ds : sumNat Ds = d * (p - 1) := by
    have hrep : ∀ k c, sumNat (List.replicate k c) = k * c := by
      intro k c; induction k with
      | zero => simp [sumNat]
      | succ k' ih => simp only [List.replicate_succ, sumNat, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hrep d (p - 1)
  have hsum_lt : sumNat Ds < m := by rw [hsum_Ds]; omega
  have hzero : ∀ F ∈ Fs, evalMV F (fun _ => 0) % p = 0 := by
    intro F hF
    rcases List.mem_map.mp hF with ⟨i, _, rfl⟩
    have h0 : sumNat (((List.finRange m).map (fun j => (V j i, powBasisAt j (p - 1)))).map
        (fun t => t.1 * monomEval t.2 (fun _ => 0))) = 0 := by
      rw [List.map_map]
      have hcongr : (List.finRange m).map ((fun t : Nat × (Fin m → Nat) =>
            t.1 * monomEval t.2 (fun _ => 0)) ∘ fun j => (V j i, powBasisAt j (p - 1))) =
          (List.finRange m).map (fun _ => 0) := by
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_def]
        rw [monomEval_powBasisAt, Nat.zero_pow (by omega), Nat.mul_zero]
      rw [hcongr]
      have hzl : ∀ (K : List (Fin m)), sumNat (K.map (fun _ => 0)) = 0 := by
        intro K; induction K with | nil => rfl | cons _ _ ih => simp [sumNat, ih]
      exact hzl (List.finRange m)
    change sumNat (((List.finRange m).map (fun j => (V j i, powBasisAt j (p - 1)))).map
        (fun t => t.1 * monomEval t.2 (fun _ => 0))) % p = 0
    rw [h0, Nat.zero_mod]
  rcases chevalley_nontrivial_zero hp Fs Ds hlen hdeg hsum_lt hzero with
    ⟨x, hx_lt, hx_nz, hx_root⟩
  let S := (List.finRange m).filter (fun j => decide (x j ≠ 0))
  refine ⟨S, nodup_filter _ (List.nodup_finRange m), ?_, ?_⟩
  · rcases hx_nz with ⟨j, hj⟩
    have hj_mem : j ∈ S := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
    intro hS; rw [hS] at hj_mem; cases hj_mem
  · intro i
    have hi_root := hx_root (makeF i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hsplit : evalMV (makeF i) x % p = sumNat (S.map (fun j => V j i)) % p := by
      have h1 : evalMV (makeF i) x = sumNat ((List.finRange m).map (fun j => V j i * x j ^ (p - 1))) := by
        simp only [evalMV, makeF, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_def]
        rw [monomEval_powBasisAt]
      have h2 : sumNat ((List.finRange m).map (fun j => V j i * x j ^ (p - 1))) % p =
          sumNat ((List.finRange m).map (fun j => if x j ≠ 0 then V j i else 0)) % p := by
        apply sumNat_mod_congr
        intro j _
        by_cases hj0 : x j = 0
        · simp [hj0, Nat.zero_pow (by omega : 0 < p - 1)]
        · simp only [hj0, ne_eq, not_false_eq_true, ↓reduceIte]
          have hj_mod : x j % p ≠ 0 := by rw [Nat.mod_eq_of_lt (hx_lt j)]; exact hj0
          rw [Nat.mul_mod, fermat_little hp hj_mod, Nat.mul_one, Nat.mod_mod]
      have h3 : ∀ (L : List (Fin m)),
          sumNat (L.map (fun j => if x j ≠ 0 then V j i else 0)) =
          sumNat ((L.filter (fun j => decide (x j ≠ 0))).map (fun j => V j i)) := by
        intro L
        induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, List.filter_cons, sumNat]
          by_cases ha : x a ≠ 0
          · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
            exact congrArg (V a i + ·) ih
          · simp only [ha, ↓reduceIte, Nat.zero_add]
            exact ih
      rw [h1, h2, h3]
    rw [← hsplit]
    exact hi_root

/-- **Theorem 9 (Exact Sharpness of Olson's Theorem)**:
    For any `p ≥ 2` and `d ≥ 1`, there exist `d * (p - 1)` vectors in `ℕ^d` such that
    no nonempty subset sums to `0 (mod p)` in all coordinates. -/
theorem olson_sharp {p d : Nat} (hp : 2 ≤ p) (_hd : 1 ≤ d) :
    ∃ V : Fin (d * (p - 1)) → Fin d → Nat,
      ∀ S : List (Fin (d * (p - 1))), S.Nodup → S ≠ [] →
        ∃ i : Fin d, sumNat (S.map (fun j => V j i)) % p ≠ 0 := by
  let V : Fin (d * (p - 1)) → Fin d → Nat := fun j i =>
    if j.val / (p - 1) = i.val then 1 else 0
  refine ⟨V, fun S hS_nd hS_ne => ?_⟩
  cases hS : S with
  | nil => exact absurd hS hS_ne
  | cons j0 rest =>
    have hj0_lt : j0.val / (p - 1) < d :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j0.isLt (Nat.mul_comm d (p - 1)))
    let i0 : Fin d := ⟨j0.val / (p - 1), hj0_lt⟩
    refine ⟨i0, ?_⟩
    let F := S.filter (fun j => decide (j.val / (p - 1) = i0.val))
    have hsum_F : sumNat (S.map (fun j => V j i0)) = F.length := by
      have hgen : ∀ (L : List (Fin (d * (p - 1)))),
          sumNat (L.map (fun j => if j.val / (p - 1) = i0.val then 1 else 0)) =
          (L.filter (fun j => decide (j.val / (p - 1) = i0.val))).length := by
        intro L
        induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, List.filter_cons, sumNat]
          by_cases ha : a.val / (p - 1) = i0.val
          · simp [ha, ih]; omega
          · simp [ha, ih]
      exact hgen S
    have hj0_mem : j0 ∈ F := by
      apply List.mem_filter.mpr
      refine ⟨by rw [hS]; exact List.mem_cons_self, decide_eq_true rfl⟩
    have hF_ge_1 : 1 ≤ F.length := by
      cases hF : F with
      | nil => rw [hF] at hj0_mem; cases hj0_mem
      | cons _ _ => simp
    have hF_le_p1 : F.length ≤ p - 1 := by
      let block := (List.range (p - 1)).pmap
        (fun r hr => (⟨i0.val * (p - 1) + r, by
          have h1 : i0.val * (p - 1) + r < (i0.val + 1) * (p - 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (i0.val + 1) * (p - 1) ≤ d * (p - 1) :=
            Nat.mul_le_mul_right _ hj0_lt
          omega⟩ : Fin (d * (p - 1))))
        (fun _ hr => List.mem_range.mp hr)
      have hF_sub : ∀ j ∈ F, j ∈ block := by
        intro j hj
        have hjf := List.mem_filter.mp hj
        have hdiv : j.val / (p - 1) = i0.val := of_decide_eq_true hjf.2
        have hmod : j.val % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
        apply List.mem_pmap.mpr
        refine ⟨j.val % (p - 1), List.mem_range.mpr hmod, ?_⟩
        apply Fin.ext
        have hdm := Nat.div_add_mod j.val (p - 1)
        rw [hdiv, Nat.mul_comm (p - 1) i0.val] at hdm
        exact hdm
      have hF_nd : F.Nodup := nodup_filter _ hS_nd
      have hle := length_le_of_nodup_subset hF_nd hF_sub
      have hblock_len : block.length = p - 1 := by simp [block]
      omega
    rw [← hS, hsum_F, Nat.mod_eq_of_lt (by omega)]
    omega

end ChevalleyWarning
