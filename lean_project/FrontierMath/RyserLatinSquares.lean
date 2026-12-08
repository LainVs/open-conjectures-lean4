import FrontierMath.FiniteFieldChar

/-!
# Ryser's Conjecture on Latin Squares (OPEN, 1967)

Ryser's Conjecture (1967) asserts that every Latin square of odd order `n` has a
transversal (a selection of `n` cells with distinct rows, distinct columns, and distinct
symbols). The related Brualdi–Stein Conjecture asserts that every Latin square of order `n`
has a partial transversal of size at least `n - 1`. Both remain **OPEN** in general.

This module formalizes in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

1. **Part 1 — Cyclic Latin Squares, Euler Parity Obstruction & Brualdi–Stein `(n-1)`-Transversal**:
   - `cyclic_latin_odd_transversal`: every cyclic Latin square of odd order `n` has a transversal.
   - `cyclic_latin_even_no_transversal`: no cyclic Latin square of even order `n ≥ 2` has a transversal
     (Euler's parity obstruction).
   - `cyclic_latin_even_partial_transversal`: every cyclic Latin square of even order `2m ≥ 2`
     has an explicit partial transversal of size `2m - 1`.
2. **Part 2 — Isotopy Invariance, Direct Product Closure & Small-Order Ryser**:
   - `latin_isotopy_invariance`: Latin property and transversal existence are invariant under isotopy.
   - `latin_product_transversal`: direct/Kronecker product of Latin squares with transversals
     is a Latin square with a transversal.
   - `ryser_order_1` and `ryser_order_3`: **every** Latin square of order `1` or `3` has a transversal.
3. **Part 3 — Cross-Domain Transfer (Hall–Paige Odd Abelian Groups) & Universal Greedy Bound**:
   - `abelian_group_odd_transversal`: the Cayley table of **any** finite Abelian group of odd order
     has a transversal, proved via `FiniteFieldChar.even_length_of_involution`.
   - `latin_greedy_partial_transversal`: **every** Latin square of order `n ≥ 1` has a partial
     transversal of size at least `(n + 1) / 2`.
-/

namespace RyserLatinSquares

open FiniteFieldChar

/-- A function `f : Fin n → Fin n` is a bijection (injective, hence bijective on `Fin n`). -/
def IsBijection {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, f i = f j → i = j

/-- A Latin square of order `n`: every row and every column is a bijection on `Fin n`. -/
def IsLatinSquare (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r : Fin n, IsBijection (fun c => L r c)) ∧
  (∀ c : Fin n, IsBijection (fun r => L r c))

/-- A transversal of `L` is a column-selection bijection `σ` such that `r ↦ L r (σ r)` is also a bijection. -/
def IsTransversal (n : Nat) (L : Fin n → Fin n → Fin n) (σ : Fin n → Fin n) : Prop :=
  IsBijection σ ∧ IsBijection (fun r => L r (σ r))

def HasTransversal (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Fin n → Fin n, IsTransversal n L σ

/-- A partial transversal of `L`: a list of cells with distinct rows, columns, and symbols. -/
def IsPartialTransversal (n : Nat) (L : Fin n → Fin n → Fin n) (T : List (Fin n × Fin n)) : Prop :=
  (T.map Prod.fst).Nodup ∧ (T.map Prod.snd).Nodup ∧ (T.map (fun p => L p.1 p.2)).Nodup

/-- The cyclic Latin square of order `n`: `L(r, c) = (r + c) mod n`. -/
def cyclicLatin (n : Nat) (r c : Fin n) : Fin n :=
  ⟨(r.val + c.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt)⟩

/-! ## Helper Summation, Fin Bijection & List Lemmas -/

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private theorem sumNat_append (L1 L2 : List Nat) :
    sumNat (L1 ++ L2) = sumNat L1 + sumNat L2 := by
  induction L1 with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih, Nat.add_assoc]

private theorem sumNat_map_add {α : Type} (L : List α) (f g : α → Nat) :
    sumNat (L.map (fun x => f x + g x)) = sumNat (L.map f) + sumNat (L.map g) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.map_cons, sumNat, ih]; omega

private theorem sumNat_mod_congr {α : Type} (p : Nat) (L : List α) (f g : α → Nat)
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

private theorem sumNat_eq_of_nodup_equiv {α : Type} [DecidableEq α] (g : α → Nat) :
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

private theorem nodup_filter_ryser {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases ha : p a
    · simp only [ha, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_ryser p h.2⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter_ryser p h.2

private theorem surj_of_inj_fin {n : Nat} {f : Fin n → Fin n} (hf : IsBijection f) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  have hnd : ((List.finRange n).map f).Nodup :=
    nodup_map_inj f (List.nodup_finRange n) (fun x _ y _ h => hf x y h)
  have heqv : ∀ z, z ∈ (List.finRange n).map f ↔ z ∈ List.finRange n :=
    nodup_subset_iff_equiv_of_length_eq hnd (List.nodup_finRange n) (by simp)
      (fun z _ => List.mem_finRange z)
  intro y
  rcases List.mem_map.mp ((heqv y).mpr (List.mem_finRange y)) with ⟨x, _, hfx⟩
  exact ⟨x, hfx⟩

private noncomputable def invFin {n : Nat} (f : Fin n → Fin n) (hf : IsBijection f) : Fin n → Fin n :=
  fun y => Classical.choose (surj_of_inj_fin hf y)

private theorem invFin_right {n : Nat} {f : Fin n → Fin n} (hf : IsBijection f) (y : Fin n) :
    f (invFin f hf y) = y :=
  Classical.choose_spec (surj_of_inj_fin hf y)

private theorem invFin_left {n : Nat} {f : Fin n → Fin n} (hf : IsBijection f) (x : Fin n) :
    invFin f hf (f x) = x :=
  hf _ _ (invFin_right hf (f x))

private theorem invFin_bijection {n : Nat} {f : Fin n → Fin n} (hf : IsBijection f) :
    IsBijection (invFin f hf) := by
  intro y1 y2 heq
  have h := congrArg f heq
  rw [invFin_right hf, invFin_right hf] at h
  exact h

private theorem comp_bijection {n : Nat} {f g : Fin n → Fin n}
    (hf : IsBijection f) (hg : IsBijection g) : IsBijection (fun x => f (g x)) :=
  fun _ _ h => hg _ _ (hf _ _ h)

/-! ## Part 1: Cyclic Latin Squares, Euler Parity Obstruction & Brualdi–Stein `(n-1)`-Transversal -/

private theorem cyclicLatin_isLatin (n : Nat) : IsLatinSquare n (cyclicLatin n) := by
  constructor
  · intro r c1 c2 heq
    have hv : (r.val + c1.val) % n = (r.val + c2.val) % n := congrArg Fin.val heq
    apply Fin.ext
    have h1 : r.val < n := r.isLt
    have hc1 : c1.val < n := c1.isLt
    have hc2 : c2.val < n := c2.isLt
    by_cases hs1 : r.val + c1.val < n <;> by_cases hs2 : r.val + c2.val < n
    · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hv; omega
    · have hge2 : n ≤ r.val + c2.val := by omega
      have hlt2 : r.val + c2.val - n < n := by omega
      rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
      omega
    · have hge1 : n ≤ r.val + c1.val := by omega
      have hlt1 : r.val + c1.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hs2] at hv
      omega
    · have hge1 : n ≤ r.val + c1.val := by omega
      have hge2 : n ≤ r.val + c2.val := by omega
      have hlt1 : r.val + c1.val - n < n := by omega
      have hlt2 : r.val + c2.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
      omega
  · intro c r1 r2 heq
    have hv : (r1.val + c.val) % n = (r2.val + c.val) % n := congrArg Fin.val heq
    apply Fin.ext
    have h1 : c.val < n := c.isLt
    have hr1 : r1.val < n := r1.isLt
    have hr2 : r2.val < n := r2.isLt
    by_cases hs1 : r1.val + c.val < n <;> by_cases hs2 : r2.val + c.val < n
    · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hv; omega
    · have hge2 : n ≤ r2.val + c.val := by omega
      have hlt2 : r2.val + c.val - n < n := by omega
      rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
      omega
    · have hge1 : n ≤ r1.val + c.val := by omega
      have hlt1 : r1.val + c.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hs2] at hv
      omega
    · have hge1 : n ≤ r1.val + c.val := by omega
      have hge2 : n ≤ r2.val + c.val := by omega
      have hlt1 : r1.val + c.val - n < n := by omega
      have hlt2 : r2.val + c.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
      omega

/-- **Theorem 1 (Cyclic Latin Squares of Odd Order Have a Transversal)**:
    For every odd `n ≥ 1`, `cyclicLatin n` is a Latin square and admits the main-diagonal transversal. -/
theorem cyclic_latin_odd_transversal {n : Nat} (_hn : 1 ≤ n) (hodd : n % 2 = 1) :
    IsLatinSquare n (cyclicLatin n) ∧ HasTransversal n (cyclicLatin n) := by
  refine ⟨cyclicLatin_isLatin n, ⟨fun r => r, fun _ _ h => h, ?_⟩⟩
  intro r1 r2 heq
  have hv : (r1.val + r1.val) % n = (r2.val + r2.val) % n := congrArg Fin.val heq
  apply Fin.ext
  have hr1 : r1.val < n := r1.isLt
  have hr2 : r2.val < n := r2.isLt
  by_cases hs1 : r1.val + r1.val < n <;> by_cases hs2 : r2.val + r2.val < n
  · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hv; omega
  · have hge2 : n ≤ r2.val + r2.val := by omega
    have hlt2 : r2.val + r2.val - n < n := by omega
    rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
    omega
  · have hge1 : n ≤ r1.val + r1.val := by omega
    have hlt1 : r1.val + r1.val - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hs2] at hv
    omega
  · have hge1 : n ≤ r1.val + r1.val := by omega
    have hge2 : n ≤ r2.val + r2.val := by omega
    have hlt1 : r1.val + r1.val - n < n := by omega
    have hlt2 : r2.val + r2.val - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
    omega

private theorem two_mul_sumNat_range (n : Nat) :
    2 * sumNat (List.range n) = n * (n - 1) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, sumNat_append, Nat.mul_add, ih]
    cases k with
    | zero => simp [sumNat]
    | succ k' =>
      simp only [sumNat, Nat.add_zero]
      have h1 : (k' + 1) * k' + 2 * (k' + 1) = (k' + 1 + 1) * (k' + 1) := by
        rw [Nat.add_mul (k' + 1) 1 (k' + 1), Nat.one_mul, Nat.mul_add (k' + 1) k' 1, Nat.mul_one]
        omega
      simpa using h1

private theorem sumNat_finRange_val (n : Nat) :
    sumNat ((List.finRange n).map Fin.val) = sumNat (List.range n) := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

/-- **Theorem 2 (Euler's Parity Obstruction)**:
    For every even `n ≥ 2`, `cyclicLatin n` has NO transversal. -/
theorem cyclic_latin_even_no_transversal {n : Nat} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ¬ HasTransversal n (cyclicLatin n) := by
  rintro ⟨σ, hσ, hsym⟩
  have hsum_mod : sumNat ((List.finRange n).map (fun r => r.val + (σ r).val)) % n =
      sumNat ((List.finRange n).map (fun r => (cyclicLatin n r (σ r)).val)) % n := by
    apply sumNat_mod_congr
    intro r _
    simp [cyclicLatin]
  have hσ_sum : sumNat ((List.finRange n).map (fun r => (σ r).val)) = sumNat (List.range n) := by
    have hnd : ((List.finRange n).map σ).Nodup :=
      nodup_map_inj σ (List.nodup_finRange n) (fun x _ y _ h => hσ x y h)
    have heqv : ∀ z, z ∈ (List.finRange n).map σ ↔ z ∈ List.finRange n :=
      nodup_subset_iff_equiv_of_length_eq hnd (List.nodup_finRange n) (by simp)
        (fun z _ => List.mem_finRange z)
    have h1 := sumNat_eq_of_nodup_equiv Fin.val ((List.finRange n).map σ) (List.finRange n)
      hnd (List.nodup_finRange n) heqv
    rw [List.map_map] at h1
    rw [← sumNat_finRange_val n]
    exact h1
  have hsym_sum : sumNat ((List.finRange n).map (fun r => (cyclicLatin n r (σ r)).val)) =
      sumNat (List.range n) := by
    let g : Fin n → Fin n := fun r => cyclicLatin n r (σ r)
    have hnd : ((List.finRange n).map g).Nodup :=
      nodup_map_inj g (List.nodup_finRange n) (fun x _ y _ h => hsym x y h)
    have heqv : ∀ z, z ∈ (List.finRange n).map g ↔ z ∈ List.finRange n :=
      nodup_subset_iff_equiv_of_length_eq hnd (List.nodup_finRange n) (by simp)
        (fun z _ => List.mem_finRange z)
    have h1 := sumNat_eq_of_nodup_equiv Fin.val ((List.finRange n).map g) (List.finRange n)
      hnd (List.nodup_finRange n) heqv
    rw [List.map_map] at h1
    rw [← sumNat_finRange_val n]
    exact h1
  rw [sumNat_map_add, sumNat_finRange_val, hσ_sum, hsym_sum] at hsum_mod
  have h2sum : sumNat (List.range n) + sumNat (List.range n) = n * (n - 1) := by
    have := two_mul_sumNat_range n
    omega
  rw [h2sum, Nat.mul_mod_right] at hsum_mod
  rcases Nat.dvd_of_mod_eq_zero heven with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmul : 2 * sumNat (List.range (2 * m)) = (2 * m) * (2 * m - 1) :=
    two_mul_sumNat_range (2 * m)
  have hmul2 : 2 * sumNat (List.range (2 * m)) = 2 * (m * (2 * m - 1)) := by
    rw [hmul, Nat.mul_assoc]
  have hsum_val : sumNat (List.range (2 * m)) = m * (2 * m - 1) := by omega
  have hm_eq : m * (2 * m - 1) = (2 * m) * (m - 1) + m := by
    have h2m1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [h2m1, Nat.mul_add, Nat.mul_one]
    have : m * (2 * (m - 1)) = 2 * m * (m - 1) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    omega
  rw [hsum_val, hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m < 2 * m)] at hsum_mod
  omega

/-- **Theorem 3 (Brualdi–Stein `(n-1)`-Transversal for Even Cyclic Latin Squares)**:
    For every `m ≥ 1`, `cyclicLatin (2 * m)` admits an explicit partial transversal of size `2 * m - 1`. -/
theorem cyclic_latin_even_partial_transversal {m : Nat} (hm : 1 ≤ m) :
    ∃ T : List (Fin (2 * m) × Fin (2 * m)),
      IsPartialTransversal (2 * m) (cyclicLatin (2 * m)) T ∧ T.length = 2 * m - 1 := by
  let T1 : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange m).map (fun i => (⟨i.val, by omega⟩, ⟨i.val, by omega⟩))
  let T2 : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (m - 1)).map (fun i => (⟨m + i.val, by omega⟩, ⟨m + i.val + 1, by omega⟩))
  refine ⟨T1 ++ T2, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- rows nodup
    have h1 : (T1.map Prod.fst).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange m)
      intro a _ b _ heq
      dsimp only [Function.comp_def] at heq
      have hv : a.val = b.val := congrArg (Fin.val : Fin (2 * m) → Nat) heq
      exact Fin.ext hv
    have h2 : (T2.map Prod.fst).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange (m - 1))
      intro a _ b _ heq
      have hv := congrArg Fin.val heq
      dsimp only [Function.comp_def] at hv
      exact Fin.ext (by omega)
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, h2, fun r1 hr1 r2 hr2 heq => ?_⟩
    subst heq
    rw [List.map_map] at hr1 hr2
    rcases List.mem_map.mp hr1 with ⟨a, _, ha⟩
    rcases List.mem_map.mp hr2 with ⟨b, _, hb⟩
    have hv := congrArg Fin.val (ha.trans hb.symm)
    dsimp only [Function.comp_def] at hv
    omega
  · -- cols nodup
    have h1 : (T1.map Prod.snd).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange m)
      intro a _ b _ heq
      dsimp only [Function.comp_def] at heq
      have hv : a.val = b.val := congrArg (Fin.val : Fin (2 * m) → Nat) heq
      exact Fin.ext hv
    have h2 : (T2.map Prod.snd).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange (m - 1))
      intro a _ b _ heq
      have hv := congrArg Fin.val heq
      dsimp only [Function.comp_def] at hv
      exact Fin.ext (by omega)
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, h2, fun c1 hc1 c2 hc2 heq => ?_⟩
    subst heq
    rw [List.map_map] at hc1 hc2
    rcases List.mem_map.mp hc1 with ⟨a, _, ha⟩
    rcases List.mem_map.mp hc2 with ⟨b, _, hb⟩
    have hv := congrArg Fin.val (ha.trans hb.symm)
    dsimp only [Function.comp_def] at hv
    omega
  · -- symbols nodup (evens in T1, odds in T2)
    have h1 : (T1.map (fun p => cyclicLatin (2 * m) p.1 p.2)).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange m)
      intro a _ b _ heq
      have hv := congrArg Fin.val heq
      dsimp only [Function.comp_def, cyclicLatin] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
    have h2 : (T2.map (fun p => cyclicLatin (2 * m) p.1 p.2)).Nodup := by
      rw [List.map_map]
      apply nodup_map_inj _ (List.nodup_finRange (m - 1))
      intro a _ b _ heq
      have hv := congrArg Fin.val heq
      dsimp only [Function.comp_def, cyclicLatin] at hv
      have ha1 : (m + a.val + (m + a.val + 1)) % (2 * m) = 2 * a.val + 1 := by
        have hsum : m + a.val + (m + a.val + 1) = 2 * m + (2 * a.val + 1) := by omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
      have hb1 : (m + b.val + (m + b.val + 1)) % (2 * m) = 2 * b.val + 1 := by
        have hsum : m + b.val + (m + b.val + 1) = 2 * m + (2 * b.val + 1) := by omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
      rw [ha1, hb1] at hv
      exact Fin.ext (by omega)
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, h2, fun s1 hs1 s2 hs2 heq => ?_⟩
    subst heq
    rw [List.map_map] at hs1 hs2
    rcases List.mem_map.mp hs1 with ⟨a, _, ha⟩
    rcases List.mem_map.mp hs2 with ⟨b, _, hb⟩
    have hv := congrArg Fin.val (ha.trans hb.symm)
    dsimp only [Function.comp_def, cyclicLatin] at hv
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have ha1 : (a.val + a.val) % (2 * m) = 2 * a.val := by
      rw [Nat.mod_eq_of_lt (by omega : a.val + a.val < 2 * m)]; omega
    have hb1 : (m + b.val + (m + b.val + 1)) % (2 * m) = 2 * b.val + 1 := by
      have hsum : m + b.val + (m + b.val + 1) = 2 * m + (2 * b.val + 1) := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
    rw [ha1, hb1] at hv
    omega
  · simp [T1, T2]
    omega

/-! ## Part 2: Isotopy Invariance, Direct Product Closure & Small-Order Ryser -/

/-- **Theorem 4 (Isotopy Invariance)**:
    Latin property and transversal existence are invariant under row/column/symbol bijections. -/
theorem latin_isotopy_invariance {n : Nat} (L : Fin n → Fin n → Fin n)
    (α β γ : Fin n → Fin n) (hα : IsBijection α) (hβ : IsBijection β) (hγ : IsBijection γ) :
    let L' := fun r c => γ (L (α r) (β c))
    (IsLatinSquare n L → IsLatinSquare n L') ∧ (HasTransversal n L ↔ HasTransversal n L') := by
  intro L'
  refine ⟨?_, ?_⟩
  · intro ⟨hrow, hcol⟩
    constructor
    · intro r c1 c2 heq
      exact hβ _ _ (hrow (α r) _ _ (hγ _ _ heq))
    · intro c r1 r2 heq
      exact hα _ _ (hcol (β c) _ _ (hγ _ _ heq))
  · constructor
    · rintro ⟨σ, hσ, hsym⟩
      let σ' : Fin n → Fin n := fun r => invFin β hβ (σ (α r))
      refine ⟨σ', ?_, ?_⟩
      · exact comp_bijection (invFin_bijection hβ) (comp_bijection hσ hα)
      · intro r1 r2 heq
        have h1 : L (α r1) (σ (α r1)) = L (α r2) (σ (α r2)) := by
          have := hγ _ _ heq
          dsimp only [L', σ'] at this
          rwa [invFin_right hβ, invFin_right hβ] at this
        exact hα _ _ (hsym _ _ h1)
    · rintro ⟨σ', hσ', hsym'⟩
      let σ : Fin n → Fin n := fun r => β (σ' (invFin α hα r))
      refine ⟨σ, ?_, ?_⟩
      · exact comp_bijection hβ (comp_bijection hσ' (invFin_bijection hα))
      · intro r1 r2 heq
        have h1 : L' (invFin α hα r1) (σ' (invFin α hα r1)) =
            L' (invFin α hα r2) (σ' (invFin α hα r2)) := by
          dsimp only [L', σ] at heq ⊢
          rw [invFin_right hα, invFin_right hα, heq]
        have h2 := hsym' _ _ h1
        exact (invFin_bijection hα) _ _ h2

/-- Direct/Kronecker product of two Latin squares `L₁` (order `n₁`) and `L₂` (order `n₂`). -/
def prodLatin {n₁ n₂ : Nat} (hn₂ : 1 ≤ n₂)
    (L₁ : Fin n₁ → Fin n₁ → Fin n₁) (L₂ : Fin n₂ → Fin n₂ → Fin n₂)
    (r c : Fin (n₁ * n₂)) : Fin (n₁ * n₂) :=
  let r₁ : Fin n₁ := ⟨r.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r.isLt (Nat.mul_comm n₁ n₂))⟩
  let r₂ : Fin n₂ := ⟨r.val % n₂, Nat.mod_lt _ hn₂⟩
  let c₁ : Fin n₁ := ⟨c.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq c.isLt (Nat.mul_comm n₁ n₂))⟩
  let c₂ : Fin n₂ := ⟨c.val % n₂, Nat.mod_lt _ hn₂⟩
  let s₁ := L₁ r₁ c₁
  let s₂ := L₂ r₂ c₂
  ⟨s₁.val * n₂ + s₂.val, by
    have h1 : s₁.val * n₂ + s₂.val < (s₁.val + 1) * n₂ := by
      rw [Nat.add_mul, Nat.one_mul]; have := s₂.isLt; omega
    have h2 : (s₁.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ s₁.isLt
    omega⟩

private theorem encode_inj {n₁ n₂ : Nat} (a₁ b₁ : Fin n₁) (a₂ b₂ : Fin n₂)
    (h : a₁.val * n₂ + a₂.val = b₁.val * n₂ + b₂.val) : a₁ = b₁ ∧ a₂ = b₂ := by
  have ha₂ : a₂.val < n₂ := a₂.isLt
  have hb₂ : b₂.val < n₂ := b₂.isLt
  have hq : a₁.val = b₁.val := by
    have h1 := congrArg (· / n₂) h
    rw [Nat.mul_comm a₁.val n₂, Nat.mul_comm b₁.val n₂,
        Nat.mul_add_div (by omega : 0 < n₂), Nat.mul_add_div (by omega : 0 < n₂),
        Nat.div_eq_of_lt ha₂, Nat.div_eq_of_lt hb₂] at h1
    omega
  have hr : a₂.val = b₂.val := by rw [hq] at h; omega
  exact ⟨Fin.ext hq, Fin.ext hr⟩

/-- **Theorem 5 (Direct Product Closure)**:
    The direct product of two Latin squares with transversals is a Latin square with a transversal. -/
theorem latin_product_transversal {n₁ n₂ : Nat} (_hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (L₁ : Fin n₁ → Fin n₁ → Fin n₁) (L₂ : Fin n₂ → Fin n₂ → Fin n₂)
    (hL₁ : IsLatinSquare n₁ L₁) (hL₂ : IsLatinSquare n₂ L₂)
    (hT₁ : HasTransversal n₁ L₁) (hT₂ : HasTransversal n₂ L₂) :
    IsLatinSquare (n₁ * n₂) (prodLatin hn₂ L₁ L₂) ∧ HasTransversal (n₁ * n₂) (prodLatin hn₂ L₁ L₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r c1 c2 heq
    have hv := encode_inj _ _ _ _ (congrArg Fin.val heq)
    have hc₁ := hL₁.1 _ _ _ hv.1
    have hc₂ := hL₂.1 _ _ _ hv.2
    apply Fin.ext
    have hd1 := congrArg Fin.val hc₁
    have hd2 := congrArg Fin.val hc₂
    dsimp only at hd1 hd2
    have hm1 := Nat.div_add_mod c1.val n₂
    have hm2 := Nat.div_add_mod c2.val n₂
    rw [← hm1, ← hm2, hd1, hd2]
  · intro c r1 r2 heq
    have hv := encode_inj _ _ _ _ (congrArg Fin.val heq)
    have hr₁ := hL₁.2 _ _ _ hv.1
    have hr₂ := hL₂.2 _ _ _ hv.2
    apply Fin.ext
    have hd1 := congrArg Fin.val hr₁
    have hd2 := congrArg Fin.val hr₂
    dsimp only at hd1 hd2
    have hm1 := Nat.div_add_mod r1.val n₂
    have hm2 := Nat.div_add_mod r2.val n₂
    rw [← hm1, ← hm2, hd1, hd2]
  · rcases hT₁ with ⟨σ₁, hσ₁, hsym₁⟩
    rcases hT₂ with ⟨σ₂, hσ₂, hsym₂⟩
    let σ : Fin (n₁ * n₂) → Fin (n₁ * n₂) := fun r =>
      let r₁ : Fin n₁ := ⟨r.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r.isLt (Nat.mul_comm n₁ n₂))⟩
      let r₂ : Fin n₂ := ⟨r.val % n₂, Nat.mod_lt _ hn₂⟩
      let c₁ := σ₁ r₁
      let c₂ := σ₂ r₂
      ⟨c₁.val * n₂ + c₂.val, by
        have h1 : c₁.val * n₂ + c₂.val < (c₁.val + 1) * n₂ := by
          rw [Nat.add_mul, Nat.one_mul]; have := c₂.isLt; omega
        have h2 : (c₁.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ c₁.isLt
        omega⟩
    refine ⟨σ, ?_, ?_⟩
    · intro r1 r2 heq
      have hv := encode_inj _ _ _ _ (congrArg Fin.val heq)
      have hr₁ := hσ₁ _ _ hv.1
      have hr₂ := hσ₂ _ _ hv.2
      apply Fin.ext
      have hd1 := congrArg Fin.val hr₁
      have hd2 := congrArg Fin.val hr₂
      dsimp only at hd1 hd2
      have hm1 := Nat.div_add_mod r1.val n₂
      have hm2 := Nat.div_add_mod r2.val n₂
      rw [← hm1, ← hm2, hd1, hd2]
    · intro r1 r2 heq
      have hdiv_s : ∀ r : Fin (n₁ * n₂),
          (σ r).val / n₂ = (σ₁ ⟨r.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r.isLt (Nat.mul_comm n₁ n₂))⟩).val ∧
          (σ r).val % n₂ = (σ₂ ⟨r.val % n₂, Nat.mod_lt _ hn₂⟩).val := by
        intro r
        dsimp only [σ]
        constructor
        · rw [Nat.mul_comm _ n₂, Nat.mul_add_div (by omega : 0 < n₂),
              Nat.div_eq_of_lt (σ₂ ⟨r.val % n₂, Nat.mod_lt _ hn₂⟩).isLt, Nat.add_zero]
        · rw [Nat.mul_comm _ n₂, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (σ₂ ⟨r.val % n₂, Nat.mod_lt _ hn₂⟩).isLt]
      have h1 : (prodLatin hn₂ L₁ L₂ r1 (σ r1)).val = (prodLatin hn₂ L₁ L₂ r2 (σ r2)).val :=
        congrArg Fin.val heq
      dsimp only [prodLatin] at h1
      have hd1 := hdiv_s r1
      have hd2 := hdiv_s r2
      have hv := encode_inj _ _ _ _ h1
      have hq₁ : (⟨(σ r1).val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (σ r1).isLt (Nat.mul_comm n₁ n₂))⟩ : Fin n₁) =
          σ₁ ⟨r1.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r1.isLt (Nat.mul_comm n₁ n₂))⟩ := Fin.ext hd1.1
      have hq₂ : (⟨(σ r2).val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (σ r2).isLt (Nat.mul_comm n₁ n₂))⟩ : Fin n₁) =
          σ₁ ⟨r2.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r2.isLt (Nat.mul_comm n₁ n₂))⟩ := Fin.ext hd2.1
      have hr₁' : (⟨(σ r1).val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) =
          σ₂ ⟨r1.val % n₂, Nat.mod_lt _ hn₂⟩ := Fin.ext hd1.2
      have hr₂' : (⟨(σ r2).val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) =
          σ₂ ⟨r2.val % n₂, Nat.mod_lt _ hn₂⟩ := Fin.ext hd2.2
      rw [hq₁, hq₂] at hv
      have hv1 := hsym₁ _ _ hv.1
      rw [hr₁', hr₂'] at hv
      have hv2 := hsym₂ _ _ hv.2
      apply Fin.ext
      have hd1' := congrArg Fin.val hv1
      have hd2' := congrArg Fin.val hv2
      dsimp only at hd1' hd2'
      have hm1 := Nat.div_add_mod r1.val n₂
      have hm2 := Nat.div_add_mod r2.val n₂
      rw [← hm1, ← hm2, hd1', hd2']

/-- **Theorem 6 (Ryser's Conjecture for Order 1)**:
    Every Latin square of order `1` has a transversal. -/
theorem ryser_order_1 (L : Fin 1 → Fin 1 → Fin 1) (_hL : IsLatinSquare 1 L) :
    HasTransversal 1 L :=
  ⟨fun r => r, fun i j h => h, fun i j _ => by omega⟩

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

/-- **Theorem 7 (Ryser's Conjecture for Order 3)**:
    **Every** Latin square of order `3` has a transversal. -/
theorem ryser_order_3 (L : Fin 3 → Fin 3 → Fin 3) (hL : IsLatinSquare 3 L) :
    HasTransversal 3 L := by
  let γ : Fin 3 → Fin 3 := invFin (L 0) (hL.1 0)
  have hγ : IsBijection γ := invFin_bijection (hL.1 0)
  let L₁ : Fin 3 → Fin 3 → Fin 3 := fun r c => γ (L r c)
  have hL₁ : IsLatinSquare 3 L₁ :=
    (latin_isotopy_invariance L (fun x => x) (fun x => x) γ
      (fun _ _ h => h) (fun _ _ h => h) hγ).1 hL
  suffices hT : HasTransversal 3 L₁ by
    exact (latin_isotopy_invariance L (fun x => x) (fun x => x) γ
      (fun _ _ h => h) (fun _ _ h => h) hγ).2.mpr hT
  have hrow0 : ∀ c : Fin 3, L₁ 0 c = c := fun c => invFin_left (hL.1 0) c
  have h10_ne0 : L₁ 1 0 ≠ 0 := by
    intro h
    have := hL₁.2 0 1 0 (h.trans (hrow0 0).symm)
    cases this
  have h20_ne0 : L₁ 2 0 ≠ 0 := by
    intro h
    have := hL₁.2 0 2 0 (h.trans (hrow0 0).symm)
    cases this
  have h10_20_ne : L₁ 1 0 ≠ L₁ 2 0 := fun h => by
    have := hL₁.2 0 1 2 h
    cases this
  rcases fin3_cases (L₁ 1 0) with h10 | h10 | h10
  · exact absurd h10 h10_ne0
  · -- Case 1: L₁ 1 0 = 1, so L₁ 2 0 = 2, forcing diagonal id to be a transversal!
    have h20 : L₁ 2 0 = 2 := by
      rcases fin3_cases (L₁ 2 0) with h | h | h
      · exact absurd h h20_ne0
      · exact absurd (h10.trans h.symm) h10_20_ne
      · exact h
    have h12_0 : L₁ 1 2 = 0 := by
      rcases fin3_cases (L₁ 1 2) with h | h | h
      · exact h
      · have := hL₁.1 1 2 0 (h.trans h10.symm); cases this
      · have := hL₁.2 2 1 0 (h.trans (hrow0 2).symm); cases this
    have h11_2 : L₁ 1 1 = 2 := by
      rcases fin3_cases (L₁ 1 1) with h | h | h
      · have := hL₁.1 1 1 2 (h.trans h12_0.symm); cases this
      · have := hL₁.1 1 1 0 (h.trans h10.symm); cases this
      · exact h
    have h21_0 : L₁ 2 1 = 0 := by
      rcases fin3_cases (L₁ 2 1) with h | h | h
      · exact h
      · have := hL₁.2 1 2 0 (h.trans (hrow0 1).symm); cases this
      · have := hL₁.1 2 1 0 (h.trans h20.symm); cases this
    have h22_1 : L₁ 2 2 = 1 := by
      rcases fin3_cases (L₁ 2 2) with h | h | h
      · have := hL₁.1 2 2 1 (h.trans h21_0.symm); cases this
      · exact h
      · have := hL₁.1 2 2 0 (h.trans h20.symm); cases this
    refine ⟨fun r => r, fun _ _ h => h, fun r1 r2 heq => ?_⟩
    rcases fin3_cases r1 with rfl | rfl | rfl <;> rcases fin3_cases r2 with rfl | rfl | rfl
    all_goals try rfl
    all_goals simp [hrow0 0, h11_2, h22_1] at heq
  · -- Case 2: L₁ 1 0 = 2, so L₁ 2 0 = 1, forcing anti-diagonal (2, 1, 0) to be a transversal!
    have h20 : L₁ 2 0 = 1 := by
      rcases fin3_cases (L₁ 2 0) with h | h | h
      · exact absurd h h20_ne0
      · exact h
      · exact absurd (h10.trans h.symm) h10_20_ne
    have h11_0 : L₁ 1 1 = 0 := by
      rcases fin3_cases (L₁ 1 1) with h | h | h
      · exact h
      · have := hL₁.2 1 1 0 (h.trans (hrow0 1).symm); cases this
      · have := hL₁.1 1 1 0 (h.trans h10.symm); cases this
    let σ : Fin 3 → Fin 3 := fun r => match r with | 0 => 2 | 1 => 1 | 2 => 0
    refine ⟨σ, ?_, ?_⟩
    · intro r1 r2 heq
      rcases fin3_cases r1 with rfl | rfl | rfl <;> rcases fin3_cases r2 with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp [σ] at heq
    · intro r1 r2 heq
      rcases fin3_cases r1 with rfl | rfl | rfl <;> rcases fin3_cases r2 with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp [σ, hrow0 2, h11_0, h20] at heq

/-! ## Part 3: Cross-Domain Transfer (Hall–Paige Odd Abelian Groups) & Universal Greedy Bound -/

/-- A finite Abelian group on `Fin n`. -/
structure FiniteAbelianGroup (n : Nat) where
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_self : ∀ a, add a (neg a) = zero

/-- **Theorem 8 (Hall–Paige 1955 for All Odd Finite Abelian Groups)**:
    The Cayley table of any finite Abelian group of odd order `n` is a Latin square
    and admits the main-diagonal transversal `σ(x) = x`, proved via
    `FiniteFieldChar.even_length_of_involution`. -/
theorem abelian_group_odd_transversal {n : Nat} (G : FiniteAbelianGroup n) (hodd : n % 2 = 1) :
    IsLatinSquare n G.add ∧ HasTransversal n G.add := by
  have hcancel_left : ∀ a x y : Fin n, G.add a x = G.add a y → x = y := by
    intro a x y h
    have h1 := congrArg (G.add (G.neg a)) h
    rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg_self,
        G.zero_add, G.zero_add] at h1
    exact h1
  have hcancel_right : ∀ x y a : Fin n, G.add x a = G.add y a → x = y := by
    intro x y a h
    rw [G.add_comm x a, G.add_comm y a] at h
    exact hcancel_left a x y h
  refine ⟨⟨fun r => hcancel_left r, fun c x y h => hcancel_right x y c h⟩,
          ⟨fun x => x, fun _ _ h => h, ?_⟩⟩
  intro x y heq
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    let z := G.add x (G.neg y)
    have hz0 : z ≠ G.zero := by
      intro hz
      apply hxy
      have h1 := congrArg (fun t => G.add t y) hz
      dsimp only [z] at h1
      rw [G.add_assoc, G.add_comm (G.neg y) y, G.add_neg_self,
          G.add_comm x G.zero, G.zero_add, G.zero_add] at h1
      exact h1
    have hz2 : G.add z z = G.zero := by
      change G.add x x = G.add y y at heq
      calc
        G.add z z = G.add (G.add x (G.neg y)) (G.add x (G.neg y)) := rfl
        _ = G.add (G.add x x) (G.add (G.neg y) (G.neg y)) := by
          rw [G.add_assoc, ← G.add_assoc (G.neg y) x (G.neg y), G.add_comm (G.neg y) x,
              G.add_assoc x (G.neg y) (G.neg y), ← G.add_assoc]
        _ = G.add (G.add y y) (G.add (G.neg y) (G.neg y)) := by rw [heq]
        _ = G.add y (G.add (G.add y (G.neg y)) (G.neg y)) := by
          rw [G.add_assoc, ← G.add_assoc y (G.neg y) (G.neg y)]
        _ = G.add y (G.neg y) := by conv => lhs; rw [G.add_neg_self y, G.zero_add]
        _ = G.zero := G.add_neg_self y
    have heven := even_length_of_involution (fun a => G.add a z) n (List.finRange n)
      (by simp) (List.nodup_finRange n)
      (fun a _ => ⟨List.mem_finRange _,
        (fun hfix => by
          have h1 : G.add a z = G.add a G.zero := by
            rw [G.add_comm a G.zero, G.zero_add]; exact hfix
          exact hz0 (hcancel_left a z G.zero h1)),
        (by rw [G.add_assoc, hz2, G.add_comm a G.zero, G.zero_add])⟩)
    rw [List.length_finRange] at heven
    rcases heven with ⟨k, hk⟩
    omega

private theorem filter_length_add_not_ryser {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

/-- **Theorem 9 (Universal Greedy Partial Transversal Bound)**:
    Every Latin square `L` of order `n ≥ 1` has a partial transversal of size at least `(n + 1) / 2`. -/
theorem latin_greedy_partial_transversal {n : Nat} (hn : 1 ≤ n) (L : Fin n → Fin n → Fin n)
    (hL : IsLatinSquare n L) :
    ∃ T : List (Fin n × Fin n), IsPartialTransversal n L T ∧ (n + 1) / 2 ≤ T.length := by
  have hstep : ∀ (k : Nat), ∀ (T : List (Fin n × Fin n)),
      IsPartialTransversal n L T →
      (n + 1) / 2 - T.length ≤ k →
      ∃ T' : List (Fin n × Fin n), IsPartialTransversal n L T' ∧ (n + 1) / 2 ≤ T'.length := by
    intro k
    induction k with
    | zero =>
      intro T hT hlen
      exact ⟨T, hT, by omega⟩
    | succ k' ih =>
      intro T hT hlen
      by_cases hdone : (n + 1) / 2 ≤ T.length
      · exact ⟨T, hT, hdone⟩
      · have h2T : 2 * T.length < n := by omega
        have hT_lt : T.length < n := by omega
        -- Find unused row r
        have hrow_ex : ∃ r : Fin n, r ∉ T.map Prod.fst := by
          apply Classical.byContradiction
          intro hno
          have hsub : ∀ r ∈ List.finRange n, r ∈ T.map Prod.fst := by
            intro r _
            apply Classical.byContradiction
            intro hr
            exact hno ⟨r, hr⟩
          have hle := length_le_of_nodup_subset (List.nodup_finRange n) hsub
          simp only [List.length_finRange, List.length_map] at hle
          omega
        rcases hrow_ex with ⟨r, hr_unused⟩
        let badCol : Fin n → Bool := fun c => decide (c ∈ T.map Prod.snd)
        let badSym : Fin n → Bool := fun c => decide (L r c ∈ T.map (fun p => L p.1 p.2))
        let good : Fin n → Bool := fun c => !(badCol c || badSym c)
        have hbadCol_le : ((List.finRange n).filter badCol).length ≤ T.length := by
          have hsub : ∀ c ∈ (List.finRange n).filter badCol, c ∈ T.map Prod.snd := by
            intro c hc
            exact of_decide_eq_true (List.mem_filter.mp hc).2
          have hnd := nodup_filter_ryser badCol (List.nodup_finRange n)
          have hle := length_le_of_nodup_subset hnd hsub
          simp only [List.length_map] at hle
          exact hle
        have hbadSym_le : ((List.finRange n).filter badSym).length ≤ T.length := by
          let mapped := ((List.finRange n).filter badSym).map (fun c => L r c)
          have hnd_f := nodup_filter_ryser badSym (List.nodup_finRange n)
          have hnd_m : mapped.Nodup := nodup_map_inj (fun c => L r c) hnd_f
            (fun c1 _ c2 _ h => hL.1 r c1 c2 h)
          have hsub : ∀ s ∈ mapped, s ∈ T.map (fun p => L p.1 p.2) := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp hc).2
          have hle := length_le_of_nodup_subset hnd_m hsub
          simp only [mapped, List.length_map] at hle
          exact hle
        have hbad_union : ((List.finRange n).filter (fun c => badCol c || badSym c)).length ≤
            ((List.finRange n).filter badCol).length + ((List.finRange n).filter badSym).length := by
          clear hT hlen hdone h2T hT_lt hr_unused hbadCol_le hbadSym_le
          induction (List.finRange n) with
          | nil => simp
          | cons c cs ih_c =>
            simp only [List.filter_cons]
            cases badCol c <;> cases badSym c <;> simp <;> omega
        have hsplit := filter_length_add_not_ryser (fun c => badCol c || badSym c) (List.finRange n)
        simp only [List.length_finRange] at hsplit
        have hgood_pos : 1 ≤ ((List.finRange n).filter good).length := by
          change 1 ≤ ((List.finRange n).filter (fun c => !(badCol c || badSym c))).length
          omega
        cases hgf : (List.finRange n).filter good with
        | nil => rw [hgf] at hgood_pos; simp at hgood_pos
        | cons c _ =>
          have hc_mem : c ∈ (List.finRange n).filter good := by rw [hgf]; exact List.mem_cons_self
          have hc_good := (List.mem_filter.mp hc_mem).2
          simp only [good, Bool.not_eq_true', Bool.or_eq_false_iff] at hc_good
          have hc_unused : c ∉ T.map Prod.snd := by
            intro hm
            have : badCol c = true := decide_eq_true hm
            rw [this] at hc_good
            cases hc_good.1
          have hsym_unused : L r c ∉ T.map (fun p => L p.1 p.2) := by
            intro hm
            have : badSym c = true := decide_eq_true hm
            rw [this] at hc_good
            cases hc_good.2
          have hT' : IsPartialTransversal n L ((r, c) :: T) := by
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, List.nodup_cons]; exact ⟨hr_unused, hT.1⟩
            · simp only [List.map_cons, List.nodup_cons]; exact ⟨hc_unused, hT.2.1⟩
            · simp only [List.map_cons, List.nodup_cons]; exact ⟨hsym_unused, hT.2.2⟩
          exact ih ((r, c) :: T) hT' (by simp; omega)
  exact hstep ((n + 1) / 2) [] ⟨by simp, by simp, by simp⟩ (by omega)

end RyserLatinSquares
