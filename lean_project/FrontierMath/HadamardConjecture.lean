import FrontierMath.FiniteFieldChar

/-!
# Hadamard Matrix Conjecture (1893) — Necessity, Kronecker Closure & Paley Type I Construction

Status of the conjecture: **OPEN** in general as of 2026 (order 668 was resolved in August 2026,
leaving no counterexample below 2000, while the general conjecture that a Hadamard matrix exists
for every `n = 4k` remains open).

This module formalizes Hadamard matrices in pure Lean 4.36.0 (zero Mathlib, zero `sorry`,
standard axioms only) and proves:
1. `hadamard_order_nec` (Sylvester–Paley Necessity): Any `n`-order Hadamard matrix satisfies
   `n = 1 ∨ n = 2 ∨ 4 ∣ n`.
2. `hadamard_kronecker`, `hadamard_mul`, & `hadamard_pow_two`: Sylvester's Kronecker product
   closure and existence for all `n = 2^k`.
3. `hadamard_paley_type1` (Paley's Construction I): For **every** prime `p ≡ 3 (mod 4)`,
   `paleyMat p` is an exact Hadamard matrix of order `p + 1` (proved via `sum_chi_zero`,
   `chi_neg_one_of_mod4_eq3`, and `jacobsthal_sum`).
4. `hadamard_order_12`, `hadamard_order_20`, `hadamard_order_24`: Explicit non-power-of-two
   Hadamard matrices of orders 12, 20, and 24.
-/

namespace HadamardConjecture

open FiniteFieldChar

/-- `n × n` integer matrix. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

/-- Inner product of rows `i` and `j` of `H`. -/
def rowDot {n : Nat} (H : IntMat n) (i j : Fin n) : Int :=
  sumList ((List.finRange n).map (fun k => H i k * H j k))

/-- `H` is an `n × n` Hadamard matrix iff entries are `±1` and rows are pairwise orthogonal. -/
def IsHadamard (n : Nat) (H : IntMat n) : Prop :=
  (∀ i j : Fin n, H i j = 1 ∨ H i j = -1) ∧
  (∀ i : Fin n, rowDot H i i = (n : Int)) ∧
  (∀ i j : Fin n, i ≠ j → rowDot H i j = 0)

def HadamardExists (n : Nat) : Prop :=
  ∃ H : IntMat n, IsHadamard n H

/-! ## Part 1: Sylvester–Paley Necessity (`n = 1 ∨ n = 2 ∨ 4 ∣ n`) -/

private theorem sumList_finRange_eq_counts {n : Nat} (r1 r2 : Fin n → Int)
    (hr1 : ∀ j, r1 j = 1 ∨ r1 j = -1) (hr2 : ∀ j, r2 j = 1 ∨ r2 j = -1) :
    ∀ L : List (Fin n),
      let c11 := (L.filter (fun j => r1 j == 1 && r2 j == 1)).length
      let c1m := (L.filter (fun j => r1 j == 1 && r2 j == -1)).length
      let cm1 := (L.filter (fun j => r1 j == -1 && r2 j == 1)).length
      let cmm := (L.filter (fun j => r1 j == -1 && r2 j == -1)).length
      (c11 : Int) + c1m + cm1 + cmm = L.length ∧
      sumList (L.map r1) = (c11 : Int) + c1m - cm1 - cmm ∧
      sumList (L.map r2) = (c11 : Int) + cm1 - c1m - cmm ∧
      sumList (L.map (fun j => r1 j * r2 j)) = (c11 : Int) + cmm - c1m - cm1
  | [] => by simp
  | x :: t => by
    have ih := sumList_finRange_eq_counts r1 r2 hr1 hr2 t
    dsimp only at ih ⊢
    rcases hr1 x with hx1 | hx1 <;> rcases hr2 x with hx2 | hx2 <;>
      simp [hx1, hx2, List.length_cons, sumList_cons] at ih ⊢ <;> omega

/-- Theorem 1 (Sylvester–Paley Necessity): Any Hadamard matrix of order `n` satisfies
    `n = 1 ∨ n = 2 ∨ 4 ∣ n`. -/
theorem hadamard_order_nec {n : Nat} (hn : 1 ≤ n) (H : IntMat n) (hH : IsHadamard n H) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  · by_cases hn2 : n = 2
    · exact Or.inr (Or.inl hn2)
    · right; right
      have hn3 : 3 ≤ n := by omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      let H' : IntMat n := fun i j => H i0 j * H i j
      have hH'_pm : ∀ i j : Fin n, H' i j = 1 ∨ H' i j = -1 := by
        intro i j
        dsimp only [H']
        rcases hH.1 i0 j with h1 | h1 <;> rcases hH.1 i j with h2 | h2 <;>
          simp [h1, h2]
      have hH'_0 : ∀ j : Fin n, H' i0 j = 1 := by
        intro j
        dsimp only [H']
        rcases hH.1 i0 j with h1 | h1 <;> simp [h1]
      have hdot_eq : ∀ i j : Fin n, rowDot H' i j = rowDot H i j := by
        intro i j
        unfold rowDot
        have hcongr : (List.finRange n).map (fun k => H' i k * H' j k) =
            (List.finRange n).map (fun k => H i k * H j k) := by
          apply List.map_congr_left
          intro k _
          dsimp only [H']
          rcases hH.1 i0 k with h0 | h0 <;> simp [h0, Int.neg_mul, Int.mul_neg]
        rw [hcongr]
      have h01 : rowDot H' i0 i1 = 0 := by
        rw [hdot_eq]; exact hH.2.2 i0 i1 (by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega)
      have h02 : rowDot H' i0 i2 = 0 := by
        rw [hdot_eq]; exact hH.2.2 i0 i2 (by intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega)
      have h12 : rowDot H' i1 i2 = 0 := by
        rw [hdot_eq]; exact hH.2.2 i1 i2 (by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega)
      have hr1 : sumList ((List.finRange n).map (H' i1)) = 0 := by
        have hcongr : (List.finRange n).map (H' i1) =
            (List.finRange n).map (fun k => H' i0 k * H' i1 k) := by
          apply List.map_congr_left; intro k _; simp [hH'_0 k]
        rw [hcongr]; exact h01
      have hr2 : sumList ((List.finRange n).map (H' i2)) = 0 := by
        have hcongr : (List.finRange n).map (H' i2) =
            (List.finRange n).map (fun k => H' i0 k * H' i2 k) := by
          apply List.map_congr_left; intro k _; simp [hH'_0 k]
        rw [hcongr]; exact h02
      have hcnt := sumList_finRange_eq_counts (H' i1) (H' i2) (hH'_pm i1) (hH'_pm i2) (List.finRange n)
      dsimp only at hcnt
      rw [List.length_finRange, hr1, hr2] at hcnt
      have h12' : sumList ((List.finRange n).map (fun j => H' i1 j * H' i2 j)) = 0 := h12
      rw [h12'] at hcnt
      rcases hcnt with ⟨htot, ha1, ha2, ha3⟩
      let c11 := ((List.finRange n).filter (fun j => H' i1 j == 1 && H' i2 j == 1)).length
      have hn4 : (n : Int) = 4 * (c11 : Int) := by omega
      exact ⟨c11, by omega⟩

/-! ## Part 2: Kronecker Product & Powers of Two -/

/-- Structural finite sum over `Fin n` for Kronecker inner product. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinInt_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumFinInt (a + b) f =
      sumFinInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumFinInt b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero => simp [sumFinInt]
  | succ b ih =>
    change sumFinInt ((a + b) + 1) f = _
    rw [sumFinInt]
    have hsplit := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [sumFinInt]
    rw [hsplit, Int.add_assoc]

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => simp only [sumFinInt, ih, Int.mul_add]

theorem sumFinInt_zero {m : Nat} (h : m = 0) (f : Fin m → Int) : sumFinInt m f = 0 := by
  subst h; rfl

theorem sumFinInt_cast {m1 m2 : Nat} (h : m1 = m2) (f : Fin m1 → Int) :
    sumFinInt m1 f = sumFinInt m2 (fun i => f ⟨i.val, h.symm ▸ i.isLt⟩) := by
  subst h; rfl

theorem finRange_succ_eq_append (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp only [List.length_finRange, List.length_append, List.length_map, List.length_singleton]
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hin : i < n
    · have hlt : i < ((List.finRange n).map Fin.castSucc).length := by simp [hin]
      rw [List.getElem_append_left hlt]
      simp
    · have hieq : i = n := by simp at h1; omega
      subst hieq
      have hge : ((List.finRange i).map Fin.castSucc).length ≤ i := by simp
      rw [List.getElem_append_right hge]
      simp

theorem sumList_finRange_eq_sumFinInt :
    ∀ (n : Nat) (f : Fin n → Int), sumList ((List.finRange n).map f) = sumFinInt n f
  | 0, _ => rfl
  | n + 1, f => by
    have ih := sumList_finRange_eq_sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [finRange_succ_eq_append, List.map_append, sumList_append]
    have hmap : ((List.finRange n).map Fin.castSucc).map f =
        (List.finRange n).map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      rw [List.map_map]; rfl
    rw [hmap, ih]
    simp [sumFinInt]

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

/-- Kronecker product `A ⊗ B` of two integer matrices. -/
def kronecker {m n : Nat} (hn : 0 < n) (A : IntMat m) (B : IntMat n) : IntMat (m * n) :=
  fun i j =>
    A ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
      ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)⟩ *
    B ⟨i.val % n, Nat.mod_lt i.val hn⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩

theorem rowDot_kronecker {m n : Nat} (hn : 0 < n) (A : IntMat m) (B : IntMat n)
    (i j : Fin (m * n)) :
    rowDot (kronecker hn A B) i j =
      rowDot A ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
               ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)⟩ *
      rowDot B ⟨i.val % n, Nat.mod_lt i.val hn⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩ := by
  unfold rowDot
  rw [sumList_finRange_eq_sumFinInt, sumList_finRange_eq_sumFinInt, sumList_finRange_eq_sumFinInt]
  let i1 : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
  let j1 : Fin m := ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)⟩
  let i2 : Fin n := ⟨i.val % n, Nat.mod_lt i.val hn⟩
  let j2 : Fin n := ⟨j.val % n, Nat.mod_lt j.val hn⟩
  have hgen : ∀ (m' : Nat) (a1 b1 : Fin m' → Int) (a2 b2 : Fin n → Int),
      sumFinInt (m' * n) (fun k =>
        (a1 ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m' n ▸ k.isLt)⟩ *
         a2 ⟨k.val % n, Nat.mod_lt k.val hn⟩) *
        (b1 ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m' n ▸ k.isLt)⟩ *
         b2 ⟨k.val % n, Nat.mod_lt k.val hn⟩)) =
      sumFinInt m' (fun k => a1 k * b1 k) * sumFinInt n (fun k => a2 k * b2 k) := by
    intro m' a1 b1 a2 b2
    induction m' with
    | zero =>
      rw [sumFinInt_zero (Nat.zero_mul n)]
      simp [sumFinInt]
    | succ r ih =>
      have hmul : (r + 1) * n = r * n + n := Nat.succ_mul r n
      rw [sumFinInt_cast hmul, sumFinInt_add_split (r * n) n]
      have hfirst := ih (fun k => a1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
                        (fun k => b1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      have hsecond : sumFinInt n (fun t =>
          (a1 ⟨(r * n + t.val) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) n ▸ (hmul.symm ▸ Nat.add_lt_add_left t.isLt (r * n)))⟩ *
           a2 ⟨(r * n + t.val) % n, Nat.mod_lt (r * n + t.val) hn⟩) *
          (b1 ⟨(r * n + t.val) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) n ▸ (hmul.symm ▸ Nat.add_lt_add_left t.isLt (r * n)))⟩ *
           b2 ⟨(r * n + t.val) % n, Nat.mod_lt (r * n + t.val) hn⟩)) =
        (a1 ⟨r, Nat.lt_succ_self r⟩ * b1 ⟨r, Nat.lt_succ_self r⟩) *
          sumFinInt n (fun t => a2 t * b2 t) := by
        have hcongr : (fun t : Fin n =>
            (a1 ⟨(r * n + t.val) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) n ▸ (hmul.symm ▸ Nat.add_lt_add_left t.isLt (r * n)))⟩ *
             a2 ⟨(r * n + t.val) % n, Nat.mod_lt (r * n + t.val) hn⟩) *
            (b1 ⟨(r * n + t.val) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) n ▸ (hmul.symm ▸ Nat.add_lt_add_left t.isLt (r * n)))⟩ *
             b2 ⟨(r * n + t.val) % n, Nat.mod_lt (r * n + t.val) hn⟩)) =
          (fun t : Fin n => (a1 ⟨r, Nat.lt_succ_self r⟩ * b1 ⟨r, Nat.lt_succ_self r⟩) * (a2 t * b2 t)) := by
          funext t
          have hdiv : (r * n + t.val) / n = r := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
          have hmod : (r * n + t.val) % n = t.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          simp only [hdiv, hmod]
          exact int_mul4_swap _ _ _ _
        rw [hcongr, sumFinInt_mul_left]
      change _ + _ = _
      rw [hfirst, hsecond, sumFinInt, Int.add_mul]
  exact hgen m (A i1) (A j1) (B i2) (B j2)

/-- Theorem 2 (Sylvester Kronecker Product): If `A` and `B` are Hadamard matrices of orders
    `m` and `n` (`n > 0`), then `A ⊗ B` is a Hadamard matrix of order `m * n`. -/
theorem hadamard_kronecker {m n : Nat} (hn : 0 < n) (A : IntMat m) (B : IntMat n)
    (hA : IsHadamard m A) (hB : IsHadamard n B) :
    IsHadamard (m * n) (kronecker hn A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp only [kronecker]
    rcases hA.1 _ _ with ha | ha <;> rcases hB.1 _ _ with hb | hb <;> rw [ha, hb] <;> decide
  · intro i
    rw [rowDot_kronecker, hA.2.1 _, hB.2.1 _, Int.natCast_mul]
  · intro i j hij
    rw [rowDot_kronecker]
    by_cases hdiv : i.val / n = j.val / n
    · have hmod_ne : i.val % n ≠ j.val % n := by
        intro hmod
        apply hij
        apply Fin.ext
        have hi := Nat.div_add_mod i.val n
        have hj := Nat.div_add_mod j.val n
        rw [hdiv] at hi
        omega
      have hne : (⟨i.val % n, Nat.mod_lt i.val hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt j.val hn⟩ :=
        fun h => hmod_ne (congrArg Fin.val h)
      rw [hB.2.2 _ _ hne, Int.mul_zero]
    · have hne : (⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩ : Fin m) ≠
                 ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)⟩ :=
        fun h => hdiv (congrArg Fin.val h)
      rw [hA.2.2 _ _ hne, Int.zero_mul]

theorem hadamard_mul {m n : Nat} (hn : 0 < n) (hm : HadamardExists m) (hnn : HadamardExists n) :
    HadamardExists (m * n) := by
  rcases hm with ⟨A, hA⟩
  rcases hnn with ⟨B, hB⟩
  exact ⟨kronecker hn A B, hadamard_kronecker hn A B hA hB⟩

def hadamard1 : IntMat 1 := fun _ _ => 1

def hadamard2 : IntMat 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1

theorem hadamard1_valid : IsHadamard 1 hadamard1 := by
  refine ⟨fun i j => Or.inl rfl, fun i => by decide +revert, fun i j hij => by decide +revert⟩

theorem hadamard2_valid : IsHadamard 2 hadamard2 := by
  refine ⟨fun i j => by decide +revert, fun i => by decide +revert, fun i j hij => by decide +revert⟩

/-- Theorem 3: Hadamard matrices exist for all powers of two `2^k`. -/
theorem hadamard_pow_two : ∀ k : Nat, HadamardExists (2 ^ k)
  | 0 => ⟨hadamard1, hadamard1_valid⟩
  | k + 1 => by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow]
    exact hadamard_mul (by decide) (hadamard_pow_two k) ⟨hadamard2, hadamard2_valid⟩

/-! ## Part 3: Paley's Construction I (All Primes `p ≡ 3 (mod 4)`) -/

/-- Paley Type I matrix of order `p + 1` for prime `p ≡ 3 (mod 4)`. -/
def paleyMat (p : Nat) : IntMat (p + 1)
  | ⟨0, _⟩, _ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => -1
  | ⟨i + 1, _⟩, ⟨j + 1, _⟩ =>
    if i == j then 1 else chi p ((j + p - i) % p)

private theorem mod_diff_ne_zero {p a b : Nat} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a + p - b) % p ≠ 0 := by
  intro hz
  rcases Nat.dvd_of_mod_eq_zero hz with ⟨q, hq⟩
  rcases q with _ | _ | q
  · omega
  · omega
  · have : p * (q + 1 + 1) ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
    omega

private theorem sumList_ite_eq_single (p idx : Nat) (hidx : idx < p) (val : Int) :
    sumList ((List.range p).map (fun k => if k == idx then val else 0)) = val := by
  have himem : idx ∈ List.range p := List.mem_range.mpr hidx
  have her := sumList_map_erase (fun k => if k == idx then val else 0) himem
  have hhead : (if idx == idx then val else 0) = val := by simp
  have h0s : ((List.range p).erase idx).map (fun k => if k == idx then val else 0) =
      ((List.range p).erase idx).map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro k hk
    simp [beq_false_of_ne (ne_of_mem_erase_nodup List.nodup_range hk)]
  rw [hhead, h0s, sumList_map_const, Int.mul_zero, Int.add_zero] at her
  exact her.symm

private theorem sumList_finRange_eq_range (n : Nat) (g : Nat → Int) :
    sumList ((List.finRange n).map (fun k => g k.val)) = sumList ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finRange_succ_eq_append, List.range_succ, List.map_append, List.map_append,
        sumList_append, sumList_append]
    have hmap : ((List.finRange n).map Fin.castSucc).map (fun k : Fin (n + 1) => g k.val) =
        (List.finRange n).map (fun k : Fin n => g k.val) := by
      rw [List.map_map]; rfl
    rw [hmap, ih]
    simp

private theorem sumList_finRange_succ_head (p : Nat) (f : Fin (p + 1) → Int) :
    sumList ((List.finRange (p + 1)).map f) =
      f ⟨0, Nat.succ_pos p⟩ + sumList ((List.range p).map (fun k =>
        if hk : k < p then f ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) := by
  rw [List.finRange_succ, List.map_cons, sumList_cons]
  congr 1
  have h1 : ((List.finRange p).map Fin.succ).map f =
      (List.finRange p).map (fun k =>
        (fun idx => if hk : idx < p then f ⟨idx + 1, Nat.succ_lt_succ hk⟩ else 0) k.val) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨k, hk⟩ _
    simp [hk]
  rw [h1]
  exact sumList_finRange_eq_range p (fun idx => if hk : idx < p then f ⟨idx + 1, Nat.succ_lt_succ hk⟩ else 0)

private theorem shift_bij_range (p shift : Nat) (hshift : shift < p) :
    ∀ x ∈ List.range p, ∀ y ∈ List.range p,
      (x + p - shift) % p = (y + p - shift) % p → x = y := by
  intro x hx y hy hfeq
  have hxlt := List.mem_range.mp hx
  have hylt := List.mem_range.mp hy
  by_cases hxp : x + p - shift < p <;> by_cases hyp : y + p - shift < p
  · rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hfeq; omega
  · have h1 : y + p - shift = p + (y - shift) := by omega
    rw [Nat.mod_eq_of_lt hxp, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hfeq; omega
  · have h1 : x + p - shift = p + (x - shift) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyp] at hfeq; omega
  · have h1 : x + p - shift = p + (x - shift) := by omega
    have h2 : y + p - shift = p + (y - shift) := by omega
    rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hfeq
    omega

/-- Theorem 4 (Paley's Construction I): For **every** prime `p ≡ 3 (mod 4)`,
    `paleyMat p` is an exact Hadamard matrix of order `p + 1`. -/
theorem hadamard_paley_type1 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) :
    IsHadamard (p + 1) (paleyMat p) := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  have hneg1 : chi p (p - 1) = -1 := chi_neg_one_of_mod4_eq3 hp hp4
  refine ⟨?_, ?_, ?_⟩
  · -- Part A: every entry is `1` or `-1`
    intro ⟨i, hi⟩ ⟨j, hj⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ i' =>
      cases j with
      | zero => exact Or.inr rfl
      | succ j' =>
        dsimp only [paleyMat]
        by_cases hij : i' = j'
        · simp [hij]
        · have hbe : (i' == j') = false := beq_false_of_ne hij
          simp only [hbe]
          have hne0 := mod_diff_ne_zero (by omega : j' < p) (by omega : i' < p) (Ne.symm hij)
          cases hqr : isQuadRes p ((j' + p - i') % p) <;> simp [chi, hne0, hqr]
  · -- Part B: diagonal `rowDot H i i = p + 1`
    intro ⟨i, hi⟩
    unfold rowDot
    have hones : (List.finRange (p + 1)).map (fun k => paleyMat p ⟨i, hi⟩ k * paleyMat p ⟨i, hi⟩ k) =
        (List.finRange (p + 1)).map (fun _ => (1 : Int)) := by
      apply List.map_congr_left
      intro ⟨k, hk⟩ _
      cases i with
      | zero => simp [paleyMat]
      | succ i' =>
        cases k with
        | zero => simp [paleyMat]
        | succ k' =>
          dsimp only [paleyMat]
          by_cases hik : i' = k'
          · simp [hik]
          · have hbe : (i' == k') = false := beq_false_of_ne hik
            simp only [hbe]
            have hne0 := mod_diff_ne_zero (by omega : k' < p) (by omega : i' < p) (Ne.symm hik)
            cases hqr : isQuadRes p ((k' + p - i') % p) <;> simp [chi, hne0, hqr]
    rw [hones, sumList_map_const, List.length_finRange, Int.mul_one]
  · -- Part C: off-diagonal `rowDot H i j = 0` (`i ≠ j`)
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij_nat : i ≠ j := fun h => hij (Fin.ext h)
    unfold rowDot
    rw [sumList_finRange_succ_head]
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij_nat
      | succ j' =>
        have hhead : paleyMat p ⟨0, hi⟩ ⟨0, Nat.succ_pos p⟩ * paleyMat p ⟨j' + 1, hj⟩ ⟨0, Nat.succ_pos p⟩ = -1 := by
          simp [paleyMat]
        rw [hhead]
        have hbody : sumList ((List.range p).map (fun k =>
            if hk : k < p then paleyMat p ⟨0, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
              paleyMat p ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          1 + sumList ((List.range p).map (fun k => chi p ((k + p - j') % p))) := by
          have h1 : (List.range p).map (fun k =>
              if hk : k < p then paleyMat p ⟨0, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
                paleyMat p ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0) =
            (List.range p).map (fun k =>
              (if k == j' then (1 : Int) else 0) + chi p ((k + p - j') % p)) := by
            apply List.map_congr_left
            intro k hk
            have hkp : k < p := List.mem_range.mp hk
            simp only [hkp, ↓reduceDIte, paleyMat, Int.one_mul]
            by_cases hkj : k = j'
            · subst hkj
              have hsub : (k + p - k) % p = 0 := by
                have : k + p - k = p := by omega
                rw [this, Nat.mod_self]
              simp [chi]
            · simp [beq_false_of_ne (Ne.symm hkj), beq_false_of_ne hkj]
          rw [h1, sumList_map_add, sumList_ite_eq_single p j' (by omega) 1]
        rw [hbody]
        let f : Nat → Nat := fun k => (k + p - j') % p
        have hbij := sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl f
          (fun k _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          (shift_bij_range p j' (by omega))
        dsimp only [f] at hbij
        rw [hbij, sum_chi_zero hp hodd]
        omega
    | succ i' =>
      cases j with
      | zero =>
        have hhead : paleyMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ * paleyMat p ⟨0, hj⟩ ⟨0, Nat.succ_pos p⟩ = -1 := by
          simp [paleyMat]
        rw [hhead]
        have hbody : sumList ((List.range p).map (fun k =>
            if hk : k < p then paleyMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
              paleyMat p ⟨0, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          1 + sumList ((List.range p).map (fun k => chi p ((k + p - i') % p))) := by
          have h1 : (List.range p).map (fun k =>
              if hk : k < p then paleyMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
                paleyMat p ⟨0, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0) =
            (List.range p).map (fun k =>
              (if k == i' then (1 : Int) else 0) + chi p ((k + p - i') % p)) := by
            apply List.map_congr_left
            intro k hk
            have hkp : k < p := List.mem_range.mp hk
            simp only [hkp, ↓reduceDIte, paleyMat, Int.mul_one]
            by_cases hki : k = i'
            · subst hki
              have hsub : (k + p - k) % p = 0 := by
                have : k + p - k = p := by omega
                rw [this, Nat.mod_self]
              simp [chi]
            · simp [beq_false_of_ne (Ne.symm hki), beq_false_of_ne hki]
          rw [h1, sumList_map_add, sumList_ite_eq_single p i' (by omega) 1]
        rw [hbody]
        let f : Nat → Nat := fun k => (k + p - i') % p
        have hbij := sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl f
          (fun k _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          (shift_bij_range p i' (by omega))
        dsimp only [f] at hbij
        rw [hbij, sum_chi_zero hp hodd]
        omega
      | succ j' =>
        have hij' : i' ≠ j' := by omega
        have hhead : paleyMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ *
            paleyMat p ⟨j' + 1, hj⟩ ⟨0, Nat.succ_pos p⟩ = 1 := by
          simp [paleyMat]
        rw [hhead]
        have hanti : chi p ((i' + p - j') % p) + chi p ((j' + p - i') % p) = 0 := by
          have hsum_2p : (i' + p - j') + (j' + p - i') = 2 * p := by omega
          have hmul_neg : ((p - 1) * (j' + p - i')) % p = (i' + p - j') % p := by
            have h1 : (p - 1) * (j' + p - i') + (j' + p - i') = p * (j' + p - i') := by
              simp only [Nat.sub_mul, Nat.one_mul]
              have : j' + p - i' ≤ p * (j' + p - i') := Nat.le_mul_of_pos_left _ (by omega)
              omega
            have h2 : ((p - 1) * (j' + p - i') + (j' + p - i')) % p = 0 := by
              rw [h1, Nat.mul_mod_right]
            have h3 : ((i' + p - j') + (j' + p - i')) % p = 0 := by
              rw [hsum_2p, Nat.mul_mod_left]
            rw [Nat.add_mod ((p - 1) * (j' + p - i'))] at h2
            rw [Nat.add_mod (i' + p - j')] at h3
            let a := ((p - 1) * (j' + p - i')) % p
            let b := (i' + p - j') % p
            let d := (j' + p - i') % p
            have ha : a < p := Nat.mod_lt _ (by omega)
            have hb : b < p := Nat.mod_lt _ (by omega)
            have hd : d < p := Nat.mod_lt _ (by omega)
            change (a + d) % p = 0 at h2
            change (b + d) % p = 0 at h3
            by_cases hd0 : d = 0
            · rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h2
              rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt hb] at h3
              exact h2.trans h3.symm
            · have hge1 : p ≤ a + d := by
                by_cases hlt : a + d < p
                · rw [Nat.mod_eq_of_lt hlt] at h2; omega
                · omega
              have hge2 : p ≤ b + d := by
                by_cases hlt : b + d < p
                · rw [Nat.mod_eq_of_lt hlt] at h3; omega
                · omega
              have h1' : a + d = p + (a + d - p) := by omega
              have h2' : b + d = p + (b + d - p) := by omega
              rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
              rw [h2', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3
              omega
          rw [← hmul_neg, chi_mod, chi_mul hp hodd, hneg1, chi_mod]
          omega
        have hbody : sumList ((List.range p).map (fun k =>
            if hk : k < p then paleyMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
              paleyMat p ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map (fun k =>
            (if k == i' then chi p ((i' + p - j') % p) else 0) +
            (if k == j' then chi p ((j' + p - i') % p) else 0) +
            chi p ((k + p - i') % p) * chi p ((k + p - j') % p))) := by
          congr 1
          apply List.map_congr_left
          intro k hk
          have hkp : k < p := List.mem_range.mp hk
          simp only [hkp, ↓reduceDIte, paleyMat]
          by_cases hki : k = i'
          · subst hki
            have hsub : (k + p - k) % p = 0 := by
              have : k + p - k = p := by omega
              rw [this, Nat.mod_self]
            simp [beq_false_of_ne (Ne.symm hij'), beq_false_of_ne hij', chi]
          · by_cases hkj : k = j'
            · subst hkj
              have hsub : (k + p - k) % p = 0 := by
                have : k + p - k = p := by omega
                rw [this, Nat.mod_self]
              simp [beq_false_of_ne (Ne.symm hki), beq_false_of_ne hki, chi]
            · simp [beq_false_of_ne hki, beq_false_of_ne hkj,
                    beq_false_of_ne (Ne.symm hki), beq_false_of_ne (Ne.symm hkj)]
        rw [hbody, sumList_map_add, sumList_map_add,
            sumList_ite_eq_single p i' (by omega), sumList_ite_eq_single p j' (by omega)]
        let c := (i' + p - j') % p
        have hc : c % p ≠ 0 := by
          dsimp only [c]; rw [Nat.mod_mod]
          exact mod_diff_ne_zero (by omega) (by omega) hij'
        let f : Nat → Nat := fun k => (k + p - i') % p
        have hcongr_chi : (List.range p).map (fun k => chi p ((k + p - i') % p) * chi p ((k + p - j') % p)) =
            (List.range p).map (fun k => chi p (f k) * chi p (f k + c)) := by
          apply List.map_congr_left
          intro k hk
          have hkp : k < p := List.mem_range.mp hk
          dsimp only [f, c]
          rw [chi_mod p (k + p - i')]
          have hmod_eq : ((k + p - i') % p + (i' + p - j') % p) % p = (k + p - j') % p := by
            rw [← Nat.add_mod]
            have hsum : (k + p - i') + (i' + p - j') = p + (k + p - j') := by omega
            rw [hsum, Nat.add_mod_left]
          rw [← chi_mod p ((k + p - i') % p + (i' + p - j') % p), hmod_eq, chi_mod]
        rw [hcongr_chi]
        have hbij := sumList_map_bij (fun x => chi p x * chi p (x + c))
          List.nodup_range List.nodup_range rfl f
          (fun k _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          (shift_bij_range p i' (by omega))
        rw [hbij, jacobsthal_sum hp hodd hc]
        omega

/-! ## Part 4: Explicit Non-Power-of-Two Orders (`12, 20, 24`) -/

private def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || (p % d != 0))

private theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro d hd2 hdp hdvd
  have hmem := h.2 d (List.mem_range.mpr hdp)
  rw [Bool.or_eq_true] at hmem
  rcases hmem with hlt | hmod
  · have : d < 2 := of_decide_eq_true hlt
    omega
  · have h0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [h0] at hmod

theorem isPrime_11 : IsPrime 11 := isPrime_of_bool (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_of_bool (by decide)
theorem isPrime_17 : IsPrime 17 := isPrime_of_bool (by decide)
theorem isPrime_19 : IsPrime 19 := isPrime_of_bool (by decide)

/-- Theorem 5: Explicit Hadamard matrices of non-power-of-two orders `12`, `20`, and `24`. -/
theorem hadamard_order_12 : HadamardExists 12 :=
  ⟨paleyMat 11, hadamard_paley_type1 isPrime_11 (by decide)⟩

theorem hadamard_order_20 : HadamardExists 20 :=
  ⟨paleyMat 19, hadamard_paley_type1 isPrime_19 (by decide)⟩

theorem hadamard_order_24 : HadamardExists 24 :=
  hadamard_mul (by decide : 0 < 12) ⟨hadamard2, hadamard2_valid⟩ hadamard_order_12

/-! ## Part 5: Paley Construction II (`p ≡ 1 (mod 4)`, Order `2(p + 1)`) -/

/-- Symmetric conference matrix `C` of order `p + 1` for `p ≡ 1 (mod 4)`.
    - `C_{0,0} = 0`, `C_{0,j+1} = 1`, `C_{i+1,0} = 1`
    - `C_{i+1,j+1} = χ(p, (i - j) mod p)` -/
def confMat (p : Nat) : IntMat (p + 1)
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => 1
  | ⟨i + 1, _⟩, ⟨j + 1, _⟩ => chi p ((i + p - j) % p)

theorem confMat_diag {p : Nat} (i : Fin (p + 1)) : confMat p i i = 0 := by
  rcases i with ⟨_ | i', hi⟩
  · rfl
  · simp only [confMat]
    have hsub : (i' + p - i') % p = 0 := by
      have : i' + p - i' = p := by omega
      rw [this, Nat.mod_self]
    rw [hsub]
    rfl

theorem confMat_symm {p : Nat} (hp : IsPrime p) (hmod4 : p % 4 = 1)
    (i j : Fin (p + 1)) : confMat p i j = confMat p j i := by
  have hodd : p % 2 = 1 := by omega
  have hpos1 : chi p (p - 1) = 1 := chi_neg_one_of_mod4_eq1 hp hmod4
  rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
  · rfl
  · rfl
  · rfl
  · simp only [confMat]
    have hmul_neg : ((p - 1) * (j' + p - i')) % p = (i' + p - j') % p := by
      have h1 : (p - 1) * (j' + p - i') + (j' + p - i') = p * (j' + p - i') := by
        simp only [Nat.sub_mul, Nat.one_mul]
        have : j' + p - i' ≤ p * (j' + p - i') := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h2 : ((p - 1) * (j' + p - i') + (j' + p - i')) % p = 0 := by
        rw [h1, Nat.mul_mod_right]
      have h3 : ((i' + p - j') + (j' + p - i')) % p = 0 := by
        have hsum : (i' + p - j') + (j' + p - i') = 2 * p := by omega
        rw [hsum, Nat.mul_mod_left]
      rw [Nat.add_mod ((p - 1) * (j' + p - i'))] at h2
      rw [Nat.add_mod (i' + p - j')] at h3
      let a := ((p - 1) * (j' + p - i')) % p
      let b := (i' + p - j') % p
      let d := (j' + p - i') % p
      have ha : a < p := Nat.mod_lt _ (by omega)
      have hb : b < p := Nat.mod_lt _ (by omega)
      have hd : d < p := Nat.mod_lt _ (by omega)
      change (a + d) % p = 0 at h2
      change (b + d) % p = 0 at h3
      by_cases hd0 : d = 0
      · rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h2
        rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt hb] at h3
        exact h2.trans h3.symm
      · have hge1 : p ≤ a + d := by
          by_cases hlt : a + d < p
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · omega
        have hge2 : p ≤ b + d := by
          by_cases hlt : b + d < p
          · rw [Nat.mod_eq_of_lt hlt] at h3; omega
          · omega
        have h1' : a + d = p + (a + d - p) := by omega
        have h2' : b + d = p + (b + d - p) := by omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
        rw [h2', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3
        omega
    rw [← hmul_neg, chi_mod, chi_mul hp hodd, hpos1, chi_mod]
    omega

theorem confMat_off_diag_pm_one {p : Nat} (i j : Fin (p + 1)) (hij : i ≠ j) :
    confMat p i j = 1 ∨ confMat p i j = -1 := by
  rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
  · exact absurd rfl hij
  · left; rfl
  · left; rfl
  · have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg Nat.succ h))
    have hi'p : i' < p := by omega
    have hj'p : j' < p := by omega
    have hp_pos : 0 < p := by omega
    have hnz : (i' + p - j') % p ≠ 0 := mod_diff_ne_zero hi'p hj'p hij'
    have hlt : (i' + p - j') % p < p := Nat.mod_lt _ hp_pos
    simp only [confMat, chi, Nat.mod_eq_of_lt hlt]
    have hbeq : (((i' + p - j') % p == 0) = false) := beq_false_of_ne hnz
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem confMat_ortho {p : Nat} (hp : IsPrime p) (hmod4 : p % 4 = 1)
    (i j : Fin (p + 1)) :
    rowDot (confMat p) i j = if i = j then (p : Int) else 0 := by
  have hodd : p % 2 = 1 := by omega
  have hp_pos : 0 < p := by have := hp.1; omega
  unfold rowDot
  rw [sumList_finRange_succ_head]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases i with ⟨_ | i', hi⟩
    · have hhead : confMat p ⟨0, hi⟩ ⟨0, Nat.succ_pos p⟩ *
          confMat p ⟨0, hi⟩ ⟨0, Nat.succ_pos p⟩ = 0 := by simp [confMat]
      have hbody : sumList ((List.range p).map (fun k =>
          if hk : k < p then confMat p ⟨0, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
            confMat p ⟨0, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map (fun _ => (1 : Int))) := by
        congr 1
        apply List.map_congr_left
        intro k hk
        have hkp : k < p := List.mem_range.mp hk
        simp [hkp, confMat]
      rw [hhead, hbody, sumList_map_const, List.length_range]
      omega
    · have hhead : confMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ *
          confMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ = 1 := by simp [confMat]
      have hbody : sumList ((List.range p).map (fun k =>
          if hk : k < p then confMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
            confMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map (fun k => (1 : Int) + (if k == i' then (-1 : Int) else 0))) := by
        congr 1
        apply List.map_congr_left
        intro k hk
        have hkp : k < p := List.mem_range.mp hk
        simp only [hkp, ↓reduceDIte, confMat]
        by_cases hki : k = i'
        · subst hki
          have hsub : (k + p - k) % p = 0 := by
            have : k + p - k = p := by omega
            rw [this, Nat.mod_self]
          simp [chi]
        · have hne : (i' + p - k) % p ≠ 0 := mod_diff_ne_zero (by omega) (by omega) (Ne.symm hki)
          have hsq : chi p ((i' + p - k) % p) * chi p ((i' + p - k) % p) = 1 := by
            simp only [chi, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos), beq_false_of_ne hne,
                       Bool.false_eq_true, ↓reduceIte]
            split <;> decide
          simp [beq_false_of_ne hki, hsq]
      rw [hhead, hbody, sumList_map_add, sumList_map_const, List.length_range,
          sumList_ite_eq_single p i' (by omega)]
      omega
  · simp only [hij, ↓reduceIte]
    rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
    · exact absurd rfl hij
    · have hhead : confMat p ⟨0, hi⟩ ⟨0, Nat.succ_pos p⟩ *
          confMat p ⟨j' + 1, hj⟩ ⟨0, Nat.succ_pos p⟩ = 0 := by simp [confMat]
      rw [hhead]
      let f : Nat → Int := fun k => chi p ((k + p - j') % p)
      have hbody : sumList ((List.range p).map (fun k =>
          if hk : k < p then confMat p ⟨0, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
            confMat p ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map f) := by
        congr 1
        apply List.map_congr_left
        intro k hk
        have hkp : k < p := List.mem_range.mp hk
        have hsym := confMat_symm hp hmod4 ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hkp⟩
        simp only [hkp, ↓reduceDIte, confMat, Int.one_mul, f] at hsym ⊢
        exact hsym
      rw [hbody]
      have hbij := sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl
        (fun k => (k + p - j') % p)
        (fun k _ => List.mem_range.mpr (Nat.mod_lt _ hp_pos))
        (shift_bij_range p j' (by omega))
      change 0 + sumList ((List.range p).map (fun k => chi p ((k + p - j') % p))) = 0
      rw [hbij, sum_chi_zero hp hodd]
      omega
    · have hhead : confMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ *
          confMat p ⟨0, hj⟩ ⟨0, Nat.succ_pos p⟩ = 0 := by simp [confMat]
      rw [hhead]
      let f : Nat → Int := fun k => chi p ((k + p - i') % p)
      have hbody : sumList ((List.range p).map (fun k =>
          if hk : k < p then confMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
            confMat p ⟨0, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map f) := by
        congr 1
        apply List.map_congr_left
        intro k hk
        have hkp : k < p := List.mem_range.mp hk
        have hsym := confMat_symm hp hmod4 ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hkp⟩
        simp only [hkp, ↓reduceDIte, confMat, Int.mul_one, f] at hsym ⊢
        exact hsym
      rw [hbody]
      have hbij := sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl
        (fun k => (k + p - i') % p)
        (fun k _ => List.mem_range.mpr (Nat.mod_lt _ hp_pos))
        (shift_bij_range p i' (by omega))
      change 0 + sumList ((List.range p).map (fun k => chi p ((k + p - i') % p))) = 0
      rw [hbij, sum_chi_zero hp hodd]
      omega
    · have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg Nat.succ h))
      have hhead : confMat p ⟨i' + 1, hi⟩ ⟨0, Nat.succ_pos p⟩ *
          confMat p ⟨j' + 1, hj⟩ ⟨0, Nat.succ_pos p⟩ = 1 := by simp [confMat]
      rw [hhead]
      let c := (i' + p - j') % p
      have hc : c % p ≠ 0 := by
        dsimp only [c]; rw [Nat.mod_mod]
        exact mod_diff_ne_zero (by omega) (by omega) hij'
      let f : Nat → Nat := fun k => (k + p - i') % p
      have hbody : sumList ((List.range p).map (fun k =>
          if hk : k < p then confMat p ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ *
            confMat p ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0)) =
          sumList ((List.range p).map (fun k => chi p (f k) * chi p (f k + c))) := by
        congr 1
        apply List.map_congr_left
        intro k hk
        have hkp : k < p := List.mem_range.mp hk
        simp only [hkp, ↓reduceDIte, confMat]
        have hsym1 : chi p ((i' + p - k) % p) = chi p ((k + p - i') % p) := by
          have := confMat_symm hp hmod4 ⟨i' + 1, hi⟩ ⟨k + 1, Nat.succ_lt_succ hkp⟩
          simpa [confMat] using this
        have hsym2 : chi p ((j' + p - k) % p) = chi p ((k + p - j') % p) := by
          have := confMat_symm hp hmod4 ⟨j' + 1, hj⟩ ⟨k + 1, Nat.succ_lt_succ hkp⟩
          simpa [confMat] using this
        rw [hsym1, hsym2]
        dsimp only [f, c]
        rw [chi_mod p (k + p - i')]
        have hmod_eq : ((k + p - i') % p + (i' + p - j') % p) % p = (k + p - j') % p := by
          rw [← Nat.add_mod]
          have hsum : (k + p - i') + (i' + p - j') = p + (k + p - j') := by omega
          rw [hsum, Nat.add_mod_left]
        rw [← chi_mod p ((k + p - i') % p + (i' + p - j') % p), hmod_eq, chi_mod]
      rw [hbody]
      have hbij := sumList_map_bij (fun x => chi p x * chi p (x + c))
        List.nodup_range List.nodup_range rfl f
        (fun k _ => List.mem_range.mpr (Nat.mod_lt _ hp_pos))
        (shift_bij_range p i' (by omega))
      rw [hbij, jacobsthal_sum hp hodd hc]
      omega

private def paleyD (a b : Nat) : Int := if a == 0 && b == 0 then 1 else -1
private def paleyB (a b : Nat) : Int := if a == 1 && b == 1 then -1 else 1

/-- Paley Construction II matrix of order `2(p + 1)` for `p ≡ 1 (mod 4)`.
    Replaces `0` with `[[1, -1], [-1, -1]]` and `±1` with `±[[1, 1], [1, -1]]`. -/
def paleyMat2 (p : Nat) : IntMat ((p + 1) * 2) :=
  fun i j =>
    let u : Fin (p + 1) := ⟨i.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ i.isLt)⟩
    let v : Fin (p + 1) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ j.isLt)⟩
    if u == v then paleyD (i.val % 2) (j.val % 2)
    else confMat p u v * paleyB (i.val % 2) (j.val % 2)

private theorem sumFinInt_mul_two :
    ∀ (m : Nat) (f : Fin (m * 2) → Int),
      sumFinInt (m * 2) f =
        sumFinInt m (fun w =>
          f ⟨w.val * 2, by omega⟩ + f ⟨w.val * 2 + 1, by omega⟩)
  | 0, _ => by simp [sumFinInt]
  | r + 1, f => by
    have hmul : (r + 1) * 2 = r * 2 + 2 := Nat.succ_mul r 2
    rw [sumFinInt_cast hmul, sumFinInt_add_split (r * 2) 2]
    have ih := sumFinInt_mul_two r (fun k => f ⟨k.val, by omega⟩)
    have hfirst : sumFinInt (r * 2) (fun i => f ⟨i.val, hmul.symm ▸ Nat.lt_add_right 2 i.isLt⟩) =
        sumFinInt r (fun w =>
          f ⟨w.val * 2, by omega⟩ + f ⟨w.val * 2 + 1, by omega⟩) := ih
    have hsecond : sumFinInt 2 (fun t => f ⟨r * 2 + t.val, hmul.symm ▸ Nat.add_lt_add_left t.isLt (r * 2)⟩) =
        f ⟨r * 2, by omega⟩ + f ⟨r * 2 + 1, by omega⟩ := by
      simp [sumFinInt, Int.zero_add]
    change _ + _ = _
    rw [hfirst, hsecond]
    rfl

private theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

private theorem sumFinInt_add_const_at {n : Nat} (u : Fin n) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun w => if w = u then f w + c else f w) = sumFinInt n f + c := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ k ih =>
    simp only [sumFinInt]
    by_cases hu : u.val = k
    · have hueq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = u := Fin.ext hu.symm
      have hne : ∀ w : Fin k, (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) ≠ u := by
        intro w hw
        have : w.val = u.val := congrArg Fin.val hw
        omega
      have hcongr0 : (fun w : Fin k => if (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) = u
          then f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ + c
          else f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩) =
          (fun w : Fin k => f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩) := by
        funext w; simp [hne w]
      have h1 : (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = u
          then f ⟨k, Nat.lt_succ_self k⟩ + c
          else f ⟨k, Nat.lt_succ_self k⟩) = f ⟨k, Nat.lt_succ_self k⟩ + c := by simp [hueq]
      rw [hcongr0, h1]
      omega
    · have hlt : u.val < k := by omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ u := by
        intro hw
        have : k = u.val := congrArg Fin.val hw
        omega
      have ih' := ih ⟨u.val, hlt⟩ (fun w => f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩)
      have hcongr : (fun w : Fin k => if (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) = u
          then f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ + c
          else f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩) =
          (fun w : Fin k => if w = ⟨u.val, hlt⟩
          then f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ + c
          else f ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩) := by
        funext w
        by_cases hw : w = ⟨u.val, hlt⟩
        · have h1 : (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) = u := by
            have : w.val = u.val := congrArg Fin.val hw
            exact Fin.ext this
          simp [hw]
        · have h1 : (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) ≠ u := by
            intro heq
            have : w.val = u.val := congrArg Fin.val heq
            exact hw (Fin.ext this)
          by_cases h : (⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ : Fin (k + 1)) = u
          · exact absurd h h1
          · simp [h, hw]
      have h2 : (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = u
          then f ⟨k, Nat.lt_succ_self k⟩ + c
          else f ⟨k, Nat.lt_succ_self k⟩) = f ⟨k, Nat.lt_succ_self k⟩ := by simp [hne]
      rw [hcongr, ih', h2]
      omega

private theorem paleyD_ortho (a b : Fin 2) :
    paleyD a.val 0 * paleyD b.val 0 + paleyD a.val 1 * paleyD b.val 1 =
      if a.val = b.val then 2 else 0 := by
  revert a b; decide

private theorem paleyB_ortho (a b : Fin 2) :
    paleyB a.val 0 * paleyB b.val 0 + paleyB a.val 1 * paleyB b.val 1 =
      if a.val = b.val then 2 else 0 := by
  revert a b; decide

private theorem paleyDB_anti (a b : Fin 2) :
    (paleyD a.val 0 * paleyB b.val 0 + paleyD a.val 1 * paleyB b.val 1) +
      (paleyB a.val 0 * paleyD b.val 0 + paleyB a.val 1 * paleyD b.val 1) = 0 := by
  revert a b; decide

/-- Theorem 6 (Paley Construction II, 1933): For every prime `p ≡ 1 (mod 4)`,
    `paleyMat2 p` is a Hadamard matrix of order `2(p + 1)`. -/
theorem hadamard_paley_type2 {p : Nat} (hp : IsPrime p) (hmod4 : p % 4 = 1) :
    IsHadamard ((p + 1) * 2) (paleyMat2 p) := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [paleyMat2]
    split
    · simp only [paleyD]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rename_i huv
      have hne : (⟨i.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ i.isLt)⟩ : Fin (p + 1)) ≠
          ⟨j.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ j.isLt)⟩ := by
        intro h
        exact huv (beq_iff_eq.mpr h)
      rcases confMat_off_diag_pm_one _ _ hne with h1 | h1
      · rw [h1]; simp only [paleyB]; split; exact Or.inr rfl; exact Or.inl rfl
      · rw [h1]; simp only [paleyB]; split; exact Or.inl rfl; exact Or.inr rfl
  · have hdot : ∀ i j : Fin ((p + 1) * 2),
        rowDot (paleyMat2 p) i j = if i = j then ((p + 1) * 2 : Int) else 0 := by
      intro i j
      unfold rowDot
      rw [sumList_finRange_eq_sumFinInt, sumFinInt_mul_two]
      let u : Fin (p + 1) := ⟨i.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ i.isLt)⟩
      let v : Fin (p + 1) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm (p + 1) 2 ▸ j.isLt)⟩
      let a := i.val % 2
      let b := j.val % 2
      have ha : a < 2 := Nat.mod_lt _ (by decide)
      have hb : b < 2 := Nat.mod_lt _ (by decide)
      have hdiv0 : ∀ w : Fin (p + 1), (w.val * 2) / 2 = w.val := fun w => by omega
      have hdiv1 : ∀ w : Fin (p + 1), (w.val * 2 + 1) / 2 = w.val := fun w => by omega
      have hmod0 : ∀ w : Fin (p + 1), (w.val * 2) % 2 = 0 := fun w => by omega
      have hmod1 : ∀ w : Fin (p + 1), (w.val * 2 + 1) % 2 = 1 := fun w => by omega
      have horthoC := confMat_ortho hp hmod4 u v
      unfold rowDot at horthoC
      rw [sumList_finRange_eq_sumFinInt] at horthoC
      by_cases huv : u = v
      · have hterm : ∀ w : Fin (p + 1),
            paleyMat2 p i ⟨w.val * 2, by omega⟩ * paleyMat2 p j ⟨w.val * 2, by omega⟩ +
            paleyMat2 p i ⟨w.val * 2 + 1, by omega⟩ * paleyMat2 p j ⟨w.val * 2 + 1, by omega⟩ =
            if w = u then (if a = b then 2 else 0)
            else (confMat p u w * confMat p u w) * (if a = b then 2 else 0) := by
          intro w
          simp only [paleyMat2, hdiv0 w, hdiv1 w, hmod0 w, hmod1 w]
          change (if u == w then paleyD a 0 else confMat p u w * paleyB a 0) *
                 (if v == w then paleyD b 0 else confMat p v w * paleyB b 0) +
                 (if u == w then paleyD a 1 else confMat p u w * paleyB a 1) *
                 (if v == w then paleyD b 1 else confMat p v w * paleyB b 1) = _
          rw [← huv]
          by_cases hwu : w = u
          · subst hwu
            have huu : (u == u) = true := beq_iff_eq.mpr rfl
            simp only [huu, ↓reduceIte]
            exact paleyD_ortho ⟨a, ha⟩ ⟨b, hb⟩
          · have huw : (u == w) = false := beq_false_of_ne (Ne.symm hwu)
            simp only [hwu, huw, Bool.false_eq_true, ↓reduceIte]
            have hfact : (confMat p u w * paleyB a 0) * (confMat p u w * paleyB b 0) +
                (confMat p u w * paleyB a 1) * (confMat p u w * paleyB b 1) =
                (confMat p u w * confMat p u w) * (paleyB a 0 * paleyB b 0 + paleyB a 1 * paleyB b 1) := by
              rw [int_mul4_swap (confMat p u w), int_mul4_swap (confMat p u w) (paleyB a 1), ← Int.mul_add]
            rw [hfact]
            exact congrArg ((confMat p u w * confMat p u w) * ·) (paleyB_ortho ⟨a, ha⟩ ⟨b, hb⟩)
        rw [sumFinInt_congr hterm]
        by_cases hab : a = b
        · have hij : i = j := by
            apply Fin.ext
            have hi_eq : i.val = 2 * u.val + a := (Nat.div_add_mod i.val 2).symm
            have hj_eq : j.val = 2 * v.val + b := (Nat.div_add_mod j.val 2).symm
            have huv_val : u.val = v.val := congrArg Fin.val huv
            omega
          simp only [hij, hab, ↓reduceIte]
          have hdiag0 : confMat p u u * confMat p u u = 0 := by rw [confMat_diag]; rfl
          have hsplit : (fun w : Fin (p + 1) =>
              if w = u then (2 : Int) else (confMat p u w * confMat p u w) * 2) =
              (fun w : Fin (p + 1) =>
                if w = u then (confMat p u w * confMat p u w) * 2 + 2
                else (confMat p u w * confMat p u w) * 2) := by
            funext w
            by_cases hwu : w = u
            · subst hwu; simp [hdiag0]
            · simp [hwu]
          rw [hsplit, sumFinInt_add_const_at u 2]
          have hmul2 : sumFinInt (p + 1) (fun w => (confMat p u w * confMat p u w) * 2) =
              sumFinInt (p + 1) (fun w => confMat p u w * confMat p u w) * 2 := by
            rw [sumFinInt_congr (fun w => Int.mul_comm _ 2), sumFinInt_mul_left, Int.mul_comm]
          rw [hmul2]
          rw [← huv] at horthoC
          rw [horthoC]
          simp only [↓reduceIte]
          omega
        · have hij : i ≠ j := fun h => hab (by simp [a, b, h])
          simp only [hij, hab, ↓reduceIte]
          have h0 : (fun w : Fin (p + 1) =>
              if w = u then (0 : Int) else (confMat p u w * confMat p u w) * 0) =
              (fun _ => (0 : Int)) := by
            funext w; split <;> simp
          rw [h0]
          induction (p + 1) with
          | zero => rfl
          | succ k ih => simp [sumFinInt, ih]
      · have hij : i ≠ j := fun h => huv (by simp [u, v, h])
        simp only [hij, ↓reduceIte]
        have hterm : ∀ w : Fin (p + 1),
            paleyMat2 p i ⟨w.val * 2, by omega⟩ * paleyMat2 p j ⟨w.val * 2, by omega⟩ +
            paleyMat2 p i ⟨w.val * 2 + 1, by omega⟩ * paleyMat2 p j ⟨w.val * 2 + 1, by omega⟩ =
            if w = u then confMat p u v * (paleyD a 0 * paleyB b 0 + paleyD a 1 * paleyB b 1)
            else if w = v then confMat p u v * (paleyB a 0 * paleyD b 0 + paleyB a 1 * paleyD b 1)
            else (confMat p u w * confMat p v w) * (if a = b then 2 else 0) := by
          intro w
          simp only [paleyMat2, hdiv0 w, hdiv1 w, hmod0 w, hmod1 w]
          change (if u == w then paleyD a 0 else confMat p u w * paleyB a 0) *
                 (if v == w then paleyD b 0 else confMat p v w * paleyB b 0) +
                 (if u == w then paleyD a 1 else confMat p u w * paleyB a 1) *
                 (if v == w then paleyD b 1 else confMat p v w * paleyB b 1) = _
          by_cases hwu : w = u
          · subst hwu
            have huu : (u == u) = true := beq_iff_eq.mpr rfl
            have hvu : (v == u) = false := beq_false_of_ne (Ne.symm huv)
            simp only [huu, hvu, ↓reduceIte, Bool.false_eq_true]
            rw [confMat_symm hp hmod4 v u]
            rw [← Int.mul_assoc (paleyD a 0), Int.mul_comm (paleyD a 0) (confMat p u v), Int.mul_assoc]
            rw [← Int.mul_assoc (paleyD a 1), Int.mul_comm (paleyD a 1) (confMat p u v), Int.mul_assoc]
            rw [← Int.mul_add]
          · by_cases hwv : w = v
            · subst hwv
              have huv' : (u == v) = false := beq_false_of_ne huv
              have hvv : (v == v) = true := beq_iff_eq.mpr rfl
              simp only [hwu, huv', hvv, Bool.false_eq_true, ↓reduceIte]
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
            · have huw : (u == w) = false := beq_false_of_ne (Ne.symm hwu)
              have hvw : (v == w) = false := beq_false_of_ne (Ne.symm hwv)
              simp only [hwu, hwv, huw, hvw, Bool.false_eq_true, ↓reduceIte]
              have hfact : (confMat p u w * paleyB a 0) * (confMat p v w * paleyB b 0) +
                  (confMat p u w * paleyB a 1) * (confMat p v w * paleyB b 1) =
                  (confMat p u w * confMat p v w) * (paleyB a 0 * paleyB b 0 + paleyB a 1 * paleyB b 1) := by
                rw [int_mul4_swap (confMat p u w), int_mul4_swap (confMat p u w) (paleyB a 1), ← Int.mul_add]
              rw [hfact]
              exact congrArg ((confMat p u w * confMat p v w) * ·) (paleyB_ortho ⟨a, ha⟩ ⟨b, hb⟩)
        rw [sumFinInt_congr hterm]
        let g : Fin (p + 1) → Int := fun w => (confMat p u w * confMat p v w) * (if a = b then 2 else 0)
        have hdiag_u : g u = 0 := by simp [g, confMat_diag]
        have hdiag_v : g v = 0 := by simp [g, confMat_diag]
        let c1 := confMat p u v * (paleyD a 0 * paleyB b 0 + paleyD a 1 * paleyB b 1)
        let c2 := confMat p u v * (paleyB a 0 * paleyD b 0 + paleyB a 1 * paleyD b 1)
        have hanti := paleyDB_anti ⟨a, ha⟩ ⟨b, hb⟩
        have hc_sum : c1 + c2 = 0 := by
          dsimp only [c1, c2]
          rw [← Int.mul_add]
          change confMat p u v * ((paleyD a 0 * paleyB b 0 + paleyD a 1 * paleyB b 1) +
            (paleyB a 0 * paleyD b 0 + paleyB a 1 * paleyD b 1)) = 0
          rw [hanti, Int.mul_zero]
        have hrewrite : (fun w : Fin (p + 1) =>
            if w = u then c1 else if w = v then c2 else g w) =
            (fun w : Fin (p + 1) =>
              if w = u then (if w = v then g w + c2 else g w) + c1
              else (if w = v then g w + c2 else g w)) := by
          funext w
          by_cases hwu : w = u
          · subst hwu
            simp [huv, hdiag_u]
          · by_cases hwv : w = v
            · subst hwv
              simp [Ne.symm huv, hdiag_v]
            · simp [hwu, hwv]
        rw [hrewrite, sumFinInt_add_const_at u c1, sumFinInt_add_const_at v c2]
        have hsum_g : sumFinInt (p + 1) g = 0 := by
          dsimp only [g]
          rw [sumFinInt_congr (fun w => Int.mul_comm _ (if a = b then (2 : Int) else 0)),
              sumFinInt_mul_left, horthoC]
          simp [huv]
        rw [hsum_g]
        omega
    exact ⟨fun i => by simpa using hdot i i, fun i j hij => by simpa [hij] using hdot i j⟩

/-- Explicit Hadamard matrices of orders `28` (`p = 13`) and `36` (`p = 17`) via Paley II. -/
theorem hadamard_order_28 : HadamardExists 28 :=
  ⟨paleyMat2 13, hadamard_paley_type2 isPrime_13 (by decide)⟩

theorem hadamard_order_36 : HadamardExists 36 :=
  ⟨paleyMat2 17, hadamard_paley_type2 isPrime_17 (by decide)⟩

/-- Theorem 7 (Complete Paley 1933 Odd-Prime Theorem): For every odd prime `p`,
    a Hadamard matrix of order `2(p + 1)` exists (`p ≡ 3 mod 4` gives `p + 1` via Paley I
    and `2(p + 1)` via Sylvester Kronecker; `p ≡ 1 mod 4` gives `2(p + 1)` via Paley II). -/
theorem hadamard_paley_all_odd_primes {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    HadamardExists ((p + 1) * 2) := by
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact ⟨paleyMat2 p, hadamard_paley_type2 hp h1⟩
  · have hP1 : HadamardExists (p + 1) := ⟨paleyMat p, hadamard_paley_type1 hp h3⟩
    exact hadamard_mul (by decide : 0 < 2) hP1 ⟨hadamard2, hadamard2_valid⟩

end HadamardConjecture
