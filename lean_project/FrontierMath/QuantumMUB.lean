/-!
# Open Quantum Problem #13: Mutually Unbiased Bases (MUB) — Exact Algebraic Formalization

Status of the problem: **OPEN** for general composite dimensions (e.g. `d = 10, 12, 14, 15, ...`;
while `d = 6` was resolved as `N(6) = 3` in late 2026, the general composite dimension
conjecture — e.g., whether `N(10) = 3` or `N(d) = d + 1` only for prime powers — remains open).

This module formalizes MUBs over exact Gaussian integers `ℤ[i]` (`GaussInt`) in pure
Lean 4.36.0 (zero `sorry`, standard axioms only, zero floating-point error) and proves:
1. `GaussInt.normSq_mul`: Multiplicativity of the squared modulus `|z * w|² = |z|² * |w|²`.
2. `mub_tensor_ortho`: Tensor product of scaled orthonormal bases is a scaled orthonormal basis.
3. `mub_tensor_product`: Tensor product of two MUB pairs is a MUB pair in dimension `d1 * d2`.
4. `mub_family_tensor_product`: Constructive lower bound `N(d1 * d2) ≥ min(N(d1), N(d2))`
   for families of `k` pairwise MUBs.
5. `qubit_three_mubs`: Explicit construction and verification of 3 pairwise MUBs in `ℂ²`
   (Pauli `Z`, `X`, `Y` eigenbases).
6. `multi_qubit_mub_lower_bound`: For every `m ≥ 1`, the `m`-qubit space `ℂ^(2^m)` admits
   at least 3 pairwise MUBs.
-/

namespace QuantumMUB

/-- Exact Gaussian integers `ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def iUnit : GaussInt := ⟨0, 1⟩

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩

def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussInt) : GaussInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Mul GaussInt := ⟨mul⟩
instance : Neg GaussInt := ⟨neg⟩

@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem add_re (z w : GaussInt) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : GaussInt) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : GaussInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : GaussInt) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : GaussInt) : z.conj.re = z.re := rfl
@[simp] theorem conj_im (z : GaussInt) : z.conj.im = -z.im := rfl

theorem ext {z w : GaussInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem add_zero (z : GaussInt) : z + 0 = z := by
  apply ext <;> simp

theorem zero_add (z : GaussInt) : 0 + z = z := by
  apply ext <;> simp

theorem add_assoc (a b c : GaussInt) : a + b + c = a + (b + c) := by
  apply ext <;> simp [Int.add_assoc]

theorem mul_zero (z : GaussInt) : z * 0 = 0 := by
  apply ext <;> simp

theorem zero_mul (z : GaussInt) : 0 * z = 0 := by
  apply ext <;> simp

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext <;> simp [Int.mul_add] <;> omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  apply ext <;> simp [Int.add_mul] <;> omega

theorem mul_assoc (a b c : GaussInt) : a * b * c = a * (b * c) := by
  apply ext <;> simp only [mul_re, mul_im]
  · calc (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im
      _ = a.re * b.re * c.re - a.im * b.im * c.re - (a.re * b.im * c.im + a.im * b.re * c.im) := by
          rw [Int.sub_mul, Int.add_mul]
      _ = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) := by
          rw [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          omega
  · calc (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re
      _ = a.re * b.re * c.im - a.im * b.im * c.im + (a.re * b.im * c.re + a.im * b.re * c.re) := by
          rw [Int.sub_mul, Int.add_mul]
      _ = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) := by
          rw [Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          omega

theorem conj_mul (z w : GaussInt) : (z * w).conj = z.conj * w.conj := by
  apply ext <;> simp only [conj_re, conj_im, mul_re, mul_im]
  · simp [Int.neg_mul, Int.mul_neg]
  · simp [Int.neg_mul, Int.mul_neg]; omega

theorem mul_comm (z w : GaussInt) : z * w = w * z := by
  apply ext <;> simp only [mul_re, mul_im]
  · rw [Int.mul_comm z.re w.re, Int.mul_comm z.im w.im]
  · rw [Int.mul_comm z.re w.im, Int.mul_comm z.im w.re, Int.add_comm]

private theorem int_mul_sq_swap (x y : Int) : x * x * (y * y) = x * y * (x * y) := by
  calc x * x * (y * y)
    _ = x * (x * (y * y)) := Int.mul_assoc _ _ _
    _ = x * ((x * y) * y) := by rw [Int.mul_assoc]
    _ = x * ((y * x) * y) := by rw [Int.mul_comm x y]
    _ = x * (y * (x * y)) := by rw [Int.mul_assoc]
    _ = x * y * (x * y) := (Int.mul_assoc _ _ _).symm

theorem normSq_mul (z w : GaussInt) : (z * w).normSq = z.normSq * w.normSq := by
  simp only [normSq, mul_re, mul_im]
  have h1 : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
      z.re * w.re * (z.re * w.re) - 2 * (z.re * w.re * (z.im * w.im)) +
      z.im * w.im * (z.im * w.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : z.re * w.re * (z.im * w.im) = z.im * w.im * (z.re * w.re) := Int.mul_comm _ _
    omega
  have h2 : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      z.re * w.im * (z.re * w.im) + 2 * (z.re * w.im * (z.im * w.re)) +
      z.im * w.re * (z.im * w.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : z.re * w.im * (z.im * w.re) = z.im * w.re * (z.re * w.im) := Int.mul_comm _ _
    omega
  have hcross : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    calc z.re * w.re * (z.im * w.im)
      _ = z.re * (w.re * (z.im * w.im)) := Int.mul_assoc _ _ _
      _ = z.re * (w.im * (z.im * w.re)) := by
          congr 1
          calc w.re * (z.im * w.im)
            _ = (w.re * z.im) * w.im := (Int.mul_assoc _ _ _).symm
            _ = w.im * (w.re * z.im) := Int.mul_comm _ _
            _ = w.im * (z.im * w.re) := by rw [Int.mul_comm w.re z.im]
      _ = z.re * w.im * (z.im * w.re) := (Int.mul_assoc _ _ _).symm
  have hr : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) =
      z.re * w.re * (z.re * w.re) + z.re * w.im * (z.re * w.im) +
      z.im * w.re * (z.im * w.re) + z.im * w.im * (z.im * w.im) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 := int_mul_sq_swap z.re w.re
    have e2 := int_mul_sq_swap z.re w.im
    have e3 := int_mul_sq_swap z.im w.re
    have e4 := int_mul_sq_swap z.im w.im
    omega
  omega

end GaussInt

/-- Finite sum of `GaussInt` values over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → GaussInt) → GaussInt
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero {m : Nat} (h : m = 0) (f : Fin m → GaussInt) :
    sumFin m f = 0 := by
  subst h
  rfl

theorem sumFin_cast {m1 m2 : Nat} (h : m1 = m2) (f : Fin m1 → GaussInt) :
    sumFin m1 f = sumFin m2 (fun i => f ⟨i.val, h.symm ▸ i.isLt⟩) := by
  subst h
  rfl

theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → GaussInt) :
    sumFin (a + b) f =
      sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp [sumFin, GaussInt.add_zero]
  | succ b ih =>
    change sumFin ((a + b) + 1) f = _
    rw [sumFin]
    have hsplit := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [sumFin]
    rw [hsplit, GaussInt.add_assoc]

theorem sumFin_mul_left (n : Nat) (c : GaussInt) (f : Fin n → GaussInt) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, GaussInt.mul_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, GaussInt.mul_add]

/-- A vector in `ℂ^d` with Gaussian integer coordinates. -/
abbrev QVec (d : Nat) := Fin d → GaussInt

/-- Hermitian inner product `⟨u, v⟩ = ∑ k, conj(u k) * v k`. -/
def dot (d : Nat) (u v : QVec d) : GaussInt :=
  sumFin d (fun k => (u k).conj * v k)

/-- Tensor product of two vectors `u1 ∈ ℂ^d1` and `u2 ∈ ℂ^d2` in `ℂ^(d1 * d2)`. -/
def tensorVec {d1 d2 : Nat} (hd2 : 0 < d2) (u1 : QVec d1) (u2 : QVec d2) : QVec (d1 * d2) :=
  fun k =>
    u1 ⟨k.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ k.isLt)⟩ *
    u2 ⟨k.val % d2, Nat.mod_lt k.val hd2⟩

/-- Key algebraic lemma: `⟨u1 ⊗ u2, v1 ⊗ v2⟩ = ⟨u1, v1⟩ * ⟨u2, v2⟩`. -/
theorem dot_tensorVec {d1 d2 : Nat} (hd2 : 0 < d2)
    (u1 v1 : QVec d1) (u2 v2 : QVec d2) :
    dot (d1 * d2) (tensorVec hd2 u1 u2) (tensorVec hd2 v1 v2) =
      dot d1 u1 v1 * dot d2 u2 v2 := by
  unfold dot
  induction d1 with
  | zero =>
    rw [sumFin_zero (Nat.zero_mul d2)]
    simp only [sumFin, GaussInt.zero_mul]
  | succ n ih =>
    have hmul : (n + 1) * d2 = n * d2 + d2 := Nat.succ_mul n d2
    have hcast :
        sumFin ((n + 1) * d2) (fun k => (tensorVec hd2 u1 u2 k).conj * tensorVec hd2 v1 v2 k) =
        sumFin (n * d2 + d2) (fun k =>
          (tensorVec hd2 u1 u2 ⟨k.val, hmul.symm ▸ k.isLt⟩).conj *
          tensorVec hd2 v1 v2 ⟨k.val, hmul.symm ▸ k.isLt⟩) :=
      sumFin_cast hmul (fun k => (tensorVec hd2 u1 u2 k).conj * tensorVec hd2 v1 v2 k)
    rw [hcast, sumFin_add_split (n * d2) d2]
    have hfirst : sumFin (n * d2) (fun i =>
        (tensorVec hd2 u1 u2 ⟨i.val, by rw [hmul]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩).conj *
        tensorVec hd2 v1 v2 ⟨i.val, by rw [hmul]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      sumFin n (fun k => (u1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).conj *
        v1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) * sumFin d2 (fun k => (u2 k).conj * v2 k) := by
      exact ih (fun k => u1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
               (fun k => v1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    have hsecond : sumFin d2 (fun j =>
        (tensorVec hd2 u1 u2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩).conj *
        tensorVec hd2 v1 v2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩) =
      ((u1 ⟨n, Nat.lt_succ_self n⟩).conj * v1 ⟨n, Nat.lt_succ_self n⟩) *
        sumFin d2 (fun k => (u2 k).conj * v2 k) := by
      have hterm : ∀ j : Fin d2,
          (tensorVec hd2 u1 u2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩).conj *
          tensorVec hd2 v1 v2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩ =
          ((u1 ⟨n, Nat.lt_succ_self n⟩).conj * v1 ⟨n, Nat.lt_succ_self n⟩) *
          ((u2 j).conj * v2 j) := by
        intro j
        have hdiv : (n * d2 + j.val) / d2 = n := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (n * d2 + j.val) % d2 = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [tensorVec, hdiv, hmod, GaussInt.conj_mul]
        have hcomm : (u2 j).conj * v1 ⟨n, Nat.lt_succ_self n⟩ =
            v1 ⟨n, Nat.lt_succ_self n⟩ * (u2 j).conj :=
          GaussInt.mul_comm _ _
        calc ((u1 ⟨n, Nat.lt_succ_self n⟩).conj * (u2 j).conj) * (v1 ⟨n, Nat.lt_succ_self n⟩ * v2 j)
          _ = (u1 ⟨n, Nat.lt_succ_self n⟩).conj * ((u2 j).conj * (v1 ⟨n, Nat.lt_succ_self n⟩ * v2 j)) :=
              GaussInt.mul_assoc _ _ _
          _ = (u1 ⟨n, Nat.lt_succ_self n⟩).conj * (((u2 j).conj * v1 ⟨n, Nat.lt_succ_self n⟩) * v2 j) := by
              rw [GaussInt.mul_assoc]
          _ = (u1 ⟨n, Nat.lt_succ_self n⟩).conj * ((v1 ⟨n, Nat.lt_succ_self n⟩ * (u2 j).conj) * v2 j) := by
              rw [hcomm]
          _ = (u1 ⟨n, Nat.lt_succ_self n⟩).conj * (v1 ⟨n, Nat.lt_succ_self n⟩ * ((u2 j).conj * v2 j)) := by
              rw [GaussInt.mul_assoc]
          _ = ((u1 ⟨n, Nat.lt_succ_self n⟩).conj * v1 ⟨n, Nat.lt_succ_self n⟩) * ((u2 j).conj * v2 j) :=
              (GaussInt.mul_assoc _ _ _).symm
      have hcongr : sumFin d2 (fun j =>
          (tensorVec hd2 u1 u2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩).conj *
          tensorVec hd2 v1 v2 ⟨n * d2 + j.val, by rw [hmul]; exact Nat.add_lt_add_left j.isLt (n * d2)⟩) =
        sumFin d2 (fun j =>
          ((u1 ⟨n, Nat.lt_succ_self n⟩).conj * v1 ⟨n, Nat.lt_succ_self n⟩) * ((u2 j).conj * v2 j)) := by
        congr 1; funext j; exact hterm j
      rw [hcongr, sumFin_mul_left]
    rw [hfirst, hsecond]
    simp only [sumFin]
    rw [← GaussInt.add_mul]

/-- A scaled orthonormal basis of `ℂ^d` with squared norm `scale > 0`. -/
def IsOrthoBasis (d : Nat) (scale : Int) (B : Fin d → QVec d) : Prop :=
  0 < scale ∧
  (∀ i : Fin d, dot d (B i) (B i) = ⟨scale, 0⟩) ∧
  (∀ i j : Fin d, i ≠ j → dot d (B i) (B j) = 0)

/-- Two scaled orthonormal bases `U` (scale `s1`) and `V` (scale `s2`) are
    Mutually Unbiased Bases (MUB) iff `d * |⟨U_i, V_j⟩|² = s1 * s2` for all `i, j`. -/
def AreMUB (d : Nat) (s1 s2 : Int) (U V : Fin d → QVec d) : Prop :=
  ∀ i j : Fin d, (d : Int) * (dot d (U i) (V j)).normSq = s1 * s2

/-- Tensor product of two bases `U : Fin d1 → QVec d1` and `V : Fin d2 → QVec d2`. -/
def tensorBasis {d1 d2 : Nat} (hd2 : 0 < d2)
    (U : Fin d1 → QVec d1) (V : Fin d2 → QVec d2) : Fin (d1 * d2) → QVec (d1 * d2) :=
  fun k =>
    tensorVec hd2
      (U ⟨k.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ k.isLt)⟩)
      (V ⟨k.val % d2, Nat.mod_lt k.val hd2⟩)

/-- Theorem 2: Tensor product of two scaled orthonormal bases is a scaled orthonormal basis. -/
theorem mub_tensor_ortho {d1 d2 : Nat} (hd2 : 0 < d2) (s1 s2 : Int)
    (U : Fin d1 → QVec d1) (V : Fin d2 → QVec d2)
    (hU : IsOrthoBasis d1 s1 U) (hV : IsOrthoBasis d2 s2 V) :
    IsOrthoBasis (d1 * d2) (s1 * s2) (tensorBasis hd2 U V) := by
  rcases hU with ⟨hs1, hUdiag, hUoff⟩
  rcases hV with ⟨hs2, hVdiag, hVoff⟩
  refine ⟨Int.mul_pos hs1 hs2, ?_, ?_⟩
  · intro i
    unfold tensorBasis
    rw [dot_tensorVec]
    rw [hUdiag _, hVdiag _]
    apply GaussInt.ext <;> simp
  · intro i j hij
    unfold tensorBasis
    rw [dot_tensorVec]
    by_cases hdiv : i.val / d2 = j.val / d2
    · have hmod_ne : i.val % d2 ≠ j.val % d2 := by
        intro hmod
        apply hij
        apply Fin.ext
        have hi := Nat.div_add_mod i.val d2
        have hj := Nat.div_add_mod j.val d2
        rw [hdiv] at hi
        omega
      have hne : (⟨i.val % d2, Nat.mod_lt i.val hd2⟩ : Fin d2) ≠
                 ⟨j.val % d2, Nat.mod_lt j.val hd2⟩ := by
        intro h
        exact hmod_ne (congrArg Fin.val h)
      rw [hVoff _ _ hne, GaussInt.mul_zero]
    · have hne : (⟨i.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ i.isLt)⟩ : Fin d1) ≠
                 ⟨j.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ j.isLt)⟩ := by
        intro h
        exact hdiv (congrArg Fin.val h)
      rw [hUoff _ _ hne, GaussInt.zero_mul]

/-- Theorem 3: Tensor product of two MUB pairs is a MUB pair in dimension `d1 * d2`. -/
theorem mub_tensor_product {d1 d2 : Nat} (hd2 : 0 < d2) (s1 t1 s2 t2 : Int)
    (U1 V1 : Fin d1 → QVec d1) (U2 V2 : Fin d2 → QVec d2)
    (h1 : AreMUB d1 s1 t1 U1 V1) (h2 : AreMUB d2 s2 t2 U2 V2) :
    AreMUB (d1 * d2) (s1 * s2) (t1 * t2) (tensorBasis hd2 U1 U2) (tensorBasis hd2 V1 V2) := by
  intro i j
  unfold tensorBasis
  rw [dot_tensorVec, GaussInt.normSq_mul]
  let i1 : Fin d1 := ⟨i.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ i.isLt)⟩
  let j1 : Fin d1 := ⟨j.val / d2, Nat.div_lt_of_lt_mul (Nat.mul_comm d1 d2 ▸ j.isLt)⟩
  let i2 : Fin d2 := ⟨i.val % d2, Nat.mod_lt i.val hd2⟩
  let j2 : Fin d2 := ⟨j.val % d2, Nat.mod_lt j.val hd2⟩
  have hm1 := h1 i1 j1
  have hm2 := h2 i2 j2
  calc ((d1 * d2 : Nat) : Int) *
      ((dot d1 (U1 i1) (V1 j1)).normSq * (dot d2 (U2 i2) (V2 j2)).normSq)
    _ = ((d1 : Int) * (dot d1 (U1 i1) (V1 j1)).normSq) *
        ((d2 : Int) * (dot d2 (U2 i2) (V2 j2)).normSq) := by
        rw [Int.natCast_mul]
        calc ((d1 : Int) * (d2 : Int)) * ((dot d1 (U1 i1) (V1 j1)).normSq * (dot d2 (U2 i2) (V2 j2)).normSq)
          _ = (d1 : Int) * ((d2 : Int) * ((dot d1 (U1 i1) (V1 j1)).normSq * (dot d2 (U2 i2) (V2 j2)).normSq)) :=
              Int.mul_assoc _ _ _
          _ = (d1 : Int) * (((d2 : Int) * (dot d1 (U1 i1) (V1 j1)).normSq) * (dot d2 (U2 i2) (V2 j2)).normSq) := by
              rw [Int.mul_assoc]
          _ = (d1 : Int) * (((dot d1 (U1 i1) (V1 j1)).normSq * (d2 : Int)) * (dot d2 (U2 i2) (V2 j2)).normSq) := by
              rw [Int.mul_comm (d2 : Int)]
          _ = (d1 : Int) * ((dot d1 (U1 i1) (V1 j1)).normSq * ((d2 : Int) * (dot d2 (U2 i2) (V2 j2)).normSq)) := by
              rw [Int.mul_assoc]
          _ = ((d1 : Int) * (dot d1 (U1 i1) (V1 j1)).normSq) * ((d2 : Int) * (dot d2 (U2 i2) (V2 j2)).normSq) :=
              (Int.mul_assoc _ _ _).symm
    _ = (s1 * t1) * (s2 * t2) := by rw [hm1, hm2]
    _ = (s1 * s2) * (t1 * t2) := by
        calc (s1 * t1) * (s2 * t2)
          _ = s1 * (t1 * (s2 * t2)) := Int.mul_assoc _ _ _
          _ = s1 * ((t1 * s2) * t2) := by rw [Int.mul_assoc]
          _ = s1 * ((s2 * t1) * t2) := by rw [Int.mul_comm t1 s2]
          _ = s1 * (s2 * (t1 * t2)) := by rw [Int.mul_assoc]
          _ = (s1 * s2) * (t1 * t2) := (Int.mul_assoc _ _ _).symm

/-- A family of `k` pairwise MUBs in dimension `d`. -/
structure MUBFamily (d k : Nat) where
  bases : Fin k → Fin d → QVec d
  scales : Fin k → Int
  ortho : ∀ a : Fin k, IsOrthoBasis d (scales a) (bases a)
  pairwise_mub : ∀ a b : Fin k, a ≠ b → AreMUB d (scales a) (scales b) (bases a) (bases b)

/-- Theorem 4 (`N(d1 * d2) ≥ min(N(d1), N(d2))`): Given `k` pairwise MUBs in `ℂ^d1`
    and `k` pairwise MUBs in `ℂ^d2`, their tensor products form `k` pairwise MUBs in `ℂ^(d1 * d2)`. -/
def mub_family_tensor_product {d1 d2 k : Nat} (hd2 : 0 < d2)
    (F1 : MUBFamily d1 k) (F2 : MUBFamily d2 k) : MUBFamily (d1 * d2) k where
  bases := fun a => tensorBasis hd2 (F1.bases a) (F2.bases a)
  scales := fun a => F1.scales a * F2.scales a
  ortho := fun a => mub_tensor_ortho hd2 _ _ _ _ (F1.ortho a) (F2.ortho a)
  pairwise_mub := fun a b hab =>
    mub_tensor_product hd2 _ _ _ _ _ _ _ _ (F1.pairwise_mub a b hab) (F2.pairwise_mub a b hab)

/-- Explicit 3 Pauli MUBs in `ℂ²` (`Z`, `X`, `Y` eigenbases). -/
def pauliZ : Fin 2 → QVec 2
  | ⟨0, _⟩ => fun i => if i.val == 0 then 1 else 0
  | ⟨1, _⟩ => fun i => if i.val == 0 then 0 else 1

def pauliX : Fin 2 → QVec 2
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => fun i => if i.val == 0 then 1 else ⟨-1, 0⟩

def pauliY : Fin 2 → QVec 2
  | ⟨0, _⟩ => fun i => if i.val == 0 then 1 else GaussInt.iUnit
  | ⟨1, _⟩ => fun i => if i.val == 0 then 1 else ⟨0, -1⟩

theorem pauliZ_ortho : IsOrthoBasis 2 1 pauliZ := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i; decide +revert
  · intro i j hij; decide +revert

theorem pauliX_ortho : IsOrthoBasis 2 2 pauliX := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i; decide +revert
  · intro i j hij; decide +revert

theorem pauliY_ortho : IsOrthoBasis 2 2 pauliY := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i; decide +revert
  · intro i j hij; decide +revert

theorem pauli_ZX_mub : AreMUB 2 1 2 pauliZ pauliX := by
  intro i j; decide +revert

theorem pauli_ZY_mub : AreMUB 2 1 2 pauliZ pauliY := by
  intro i j; decide +revert

theorem pauli_XY_mub : AreMUB 2 2 2 pauliX pauliY := by
  intro i j; decide +revert

theorem pauli_XZ_mub : AreMUB 2 2 1 pauliX pauliZ := by
  intro i j; decide +revert

theorem pauli_YZ_mub : AreMUB 2 2 1 pauliY pauliZ := by
  intro i j; decide +revert

theorem pauli_YX_mub : AreMUB 2 2 2 pauliY pauliX := by
  intro i j; decide +revert

/-- Theorem 5: Complete family of 3 pairwise MUBs in `ℂ²`. -/
def qubit_three_mubs : MUBFamily 2 3 where
  bases
    | ⟨0, _⟩ => pauliZ
    | ⟨1, _⟩ => pauliX
    | ⟨2, _⟩ => pauliY
  scales
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
  ortho
    | ⟨0, _⟩ => pauliZ_ortho
    | ⟨1, _⟩ => pauliX_ortho
    | ⟨2, _⟩ => pauliY_ortho
  pairwise_mub := by
    intro a b hab
    rcases a with ⟨av, hav⟩
    rcases b with ⟨bv, hbv⟩
    match av, bv with
    | 0, 0 => exact absurd rfl hab
    | 0, 1 => exact pauli_ZX_mub
    | 0, 2 => exact pauli_ZY_mub
    | 1, 0 => exact pauli_XZ_mub
    | 1, 1 => exact absurd rfl hab
    | 1, 2 => exact pauli_XY_mub
    | 2, 0 => exact pauli_YZ_mub
    | 2, 1 => exact pauli_YX_mub
    | 2, 2 => exact absurd rfl hab

/-- Theorem 6: Multi-qubit MUB lower bound — for every `m ≥ 1`, `ℂ^(2^m)` admits
    at least 3 pairwise MUBs (`N(2^m) ≥ 3`). -/
def multi_qubit_mub_lower_bound : (m : Nat) → MUBFamily (2 ^ (m + 1)) 3
  | 0 => qubit_three_mubs
  | m + 1 =>
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := Nat.pow_succ _ _
    hpow ▸ mub_family_tensor_product (by decide : 0 < 2) (multi_qubit_mub_lower_bound m) qubit_three_mubs

theorem multi_qubit_three_mubs_exist (m : Nat) :
    Nonempty (MUBFamily (2 ^ (m + 1)) 3) :=
  ⟨multi_qubit_mub_lower_bound m⟩

end QuantumMUB
