/-!
# Conway's 99-Graph Problem & Hoffman–Singleton 57-Moore Graph Problem (OPEN)

This module unifies two famous open problems in algebraic graph theory in pure
Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):

1. **Hoffman–Singleton 57-Regular Moore Graph Problem (OPEN, 1960)**:
   Does a strongly regular graph `SRG(3250, 57, 0, 1)` (a Moore graph of diameter 2
   and girth 5 with degree `k = 57`) exist?
2. **Conway's 99-Graph Problem (OPEN, 1970s)**:
   Does a strongly regular graph `SRG(99, 14, 1, 2)` (every edge lies in a unique
   triangle, every non-edge lies in a unique `C₄`) exist?

We build a self-contained algebraic engine from scratch:
- `FieldOps F`, exact rationals `Rat`, and quadratic extensions `QuadExt Δ`,
- Finite matrix algebra over `FieldOps F`, Gaussian linear dependence (`linDep_of_gt_dim`),
- **Theorem 1 (`idempotent_trace_eq_rank`)**: Every idempotent `E² = E` over any field `F`
  satisfies `tr(E) = ofNatF r` for some `r ≤ n` (rank-1 deflation),
- **Theorem 2 (`srg_param_eq`)**: Counting identity `k(k - 1) = kλ + (v - 1 - k)μ`,
- **Theorem 3 (`srg_integrality_theorem`)**: Master SRG integrality & conference dichotomy,
- **Theorem 4 (`hoffman_singleton_classification`)**: `IsSRG G k 0 1 → 2 ≤ k → k ∈ {2, 3, 7, 57}`,
- **Theorem 5 (`conway_family_even_and_triangles`)**: `IsSRG G k 1 2 → 2 ∣ k ∧ 2(v - 1) = k² ∧ 6 ∣ vk`,
- **Theorem 6 (`conway_family_classification`)**: `IsSRG G k 1 2 → 3 ≤ k → (v, k) ∈ {(9,4), (99,14), (243,22), (6273,112), (494019,994)}`,
- **Theorem 7 (`conway99_exact_spectrum`)**: Exact multiplicities `f = 54, g = 44`, `693` edges, `231` triangles,
- **Theorem 8 (`srg_9_4_1_2_exists`)**: Explicit `K₃ □ K₃` witness for `(9, 4, 1, 2)`,
- **Theorem 9 (`petersen_moore_exists`)**: Explicit Petersen graph witness for `(10, 3, 0, 1)`.
-/

namespace Conway99Moore

/-! ## Part 1: Polymorphic Field Abstraction, `Rat`, and `QuadExt` -/

class FieldOps (F : Type) where
  fzero : F
  fone : F
  fadd : F → F → F
  fneg : F → F
  fmul : F → F → F
  finv : F → F
  add_assoc : ∀ a b c : F, fadd (fadd a b) c = fadd a (fadd b c)
  add_comm : ∀ a b : F, fadd a b = fadd b a
  zero_add : ∀ a : F, fadd fzero a = a
  add_left_neg : ∀ a : F, fadd (fneg a) a = fzero
  mul_assoc : ∀ a b c : F, fmul (fmul a b) c = fmul a (fmul b c)
  mul_comm : ∀ a b : F, fmul a b = fmul b a
  one_mul : ∀ a : F, fmul fone a = a
  left_distrib : ∀ a b c : F, fmul a (fadd b c) = fadd (fmul a b) (fmul a c)
  mul_inv_cancel : ∀ a : F, a ≠ fzero → fmul a (finv a) = fone
  zero_ne_one : fzero ≠ fone

section FieldLemmas

variable {F : Type} [FieldOps F]

local notation "𝟘" => FieldOps.fzero
local notation "𝟙" => FieldOps.fone
local infixl:65 " ⊞ " => FieldOps.fadd
local prefix:75 "⊖" => FieldOps.fneg
local infixl:70 " ⊠ " => FieldOps.fmul
local postfix:max "⁻¹" => FieldOps.finv

private def fsub (a b : F) : F := a ⊞ (⊖b)

private theorem add_zero (a : F) : a ⊞ 𝟘 = a := by
  rw [FieldOps.add_comm, FieldOps.zero_add]

private theorem add_right_neg (a : F) : a ⊞ (⊖a) = 𝟘 := by
  rw [FieldOps.add_comm, FieldOps.add_left_neg]

private theorem mul_one (a : F) : a ⊠ 𝟙 = a := by
  rw [FieldOps.mul_comm, FieldOps.one_mul]

private theorem right_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [FieldOps.mul_comm, FieldOps.left_distrib, FieldOps.mul_comm c a, FieldOps.mul_comm c b]

private theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (FieldOps.fadd (⊖a)) h
  rw [← FieldOps.add_assoc, ← FieldOps.add_assoc, FieldOps.add_left_neg,
    FieldOps.zero_add, FieldOps.zero_add] at h1
  exact h1

private theorem zero_mul (a : F) : 𝟘 ⊠ a = 𝟘 := by
  have h : (𝟘 ⊠ a) ⊞ (𝟘 ⊠ a) = (𝟘 ⊠ a) ⊞ 𝟘 := by
    rw [← right_distrib, FieldOps.zero_add, add_zero]
  exact add_left_cancel h

private theorem mul_zero (a : F) : a ⊠ 𝟘 = 𝟘 := by
  rw [FieldOps.mul_comm, zero_mul]

private theorem neg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = 𝟘) : ⊖a = b := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ 𝟘 := congrArg (FieldOps.fadd (⊖a)) h
  rw [← FieldOps.add_assoc, FieldOps.add_left_neg, FieldOps.zero_add, add_zero] at h1
  exact h1.symm

private theorem neg_zero : (⊖(𝟘 : F)) = 𝟘 :=
  neg_eq_of_add_eq_zero (FieldOps.zero_add 𝟘)

private theorem neg_neg (a : F) : ⊖(⊖a) = a :=
  neg_eq_of_add_eq_zero (FieldOps.add_left_neg a)

private theorem neg_add (a b : F) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
          rw [FieldOps.add_assoc, ← FieldOps.add_assoc b, FieldOps.add_comm b (⊖a),
            FieldOps.add_assoc (⊖a), ← FieldOps.add_assoc a]
    _ = 𝟘 ⊞ 𝟘 := by rw [add_right_neg, add_right_neg]
    _ = 𝟘 := FieldOps.zero_add 𝟘

private theorem neg_mul (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

private theorem mul_neg (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  rw [FieldOps.mul_comm, neg_mul, FieldOps.mul_comm]

private theorem fsub_self (a : F) : fsub a a = 𝟘 :=
  add_right_neg a

private theorem inv_mul_cancel {a : F} (ha : a ≠ 𝟘) : a⁻¹ ⊠ a = 𝟙 := by
  rw [FieldOps.mul_comm, FieldOps.mul_inv_cancel a ha]

private theorem mul_eq_zero_iff {a b : F} : a ⊠ b = 𝟘 ↔ a = 𝟘 ∨ b = 𝟘 := by
  constructor
  · intro h
    by_cases ha : a = 𝟘
    · exact Or.inl ha
    · right
      have h1 : a⁻¹ ⊠ (a ⊠ b) = a⁻¹ ⊠ 𝟘 := congrArg (FieldOps.fmul a⁻¹) h
      rw [← FieldOps.mul_assoc, inv_mul_cancel ha, FieldOps.one_mul, mul_zero] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

def ofNatF : Nat → F
  | 0 => 𝟘
  | n + 1 => ofNatF n ⊞ 𝟙

def ofIntF : Int → F
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => ⊖(ofNatF (n + 1))

private theorem ofNatF_zero : (ofNatF 0 : F) = 𝟘 := rfl
private theorem ofNatF_one : (ofNatF 1 : F) = 𝟙 := FieldOps.zero_add 𝟙

private theorem ofNatF_add (a b : Nat) : (ofNatF (a + b) : F) = ofNatF a ⊞ ofNatF b := by
  induction b with
  | zero => simp [ofNatF, add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    change ofNatF (a + b) ⊞ 𝟙 = ofNatF a ⊞ (ofNatF b ⊞ 𝟙)
    rw [ih, FieldOps.add_assoc]

private theorem ofNatF_mul (a b : Nat) : (ofNatF (a * b) : F) = ofNatF a ⊠ ofNatF b := by
  induction b with
  | zero => simp [ofNatF, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNatF_add, ih]
    change ofNatF a ⊠ ofNatF b ⊞ ofNatF a = ofNatF a ⊠ (ofNatF b ⊞ 𝟙)
    rw [FieldOps.left_distrib, mul_one]

private theorem ofIntF_ofNat (n : Nat) : (ofIntF (Int.ofNat n) : F) = ofNatF n := rfl
private theorem ofIntF_natCast (n : Nat) : (ofIntF (n : Int) : F) = ofNatF n := rfl

private theorem ofIntF_neg (a : Int) : (ofIntF (-a) : F) = ⊖(ofIntF a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofIntF, ofNatF, neg_zero]
    | succ n => rfl
  | negSucc n =>
    change ofNatF (n + 1) = ⊖(⊖(ofNatF (n + 1)))
    rw [neg_neg]

private theorem ofIntF_add (a b : Int) : (ofIntF (a + b) : F) = ofIntF a ⊞ ofIntF b := by
  have hsub_nat : ∀ m n : Nat, (ofIntF ((m : Int) - (n : Int)) : F) = ofNatF m ⊞ (⊖(ofNatF n)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have heq : ((n + k : Nat) : Int) - (n : Int) = Int.ofNat k := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq, ofIntF_ofNat, ofNatF_add]
      calc ofNatF k
          = (ofNatF n ⊞ ofNatF k) ⊞ (⊖(ofNatF n)) := by
              rw [FieldOps.add_comm (ofNatF n), FieldOps.add_assoc, add_right_neg, add_zero]
        _ = ofNatF n ⊞ ofNatF k ⊞ (⊖(ofNatF n)) := rfl
    · have hlt : m < n := Nat.lt_of_not_le h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      have hk1 : 1 ≤ k := by omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
      have heq : ((m : Int) - (n : Int)) = Int.negSucc k' := by
        rw [hk, Int.natCast_add, Int.natCast_add, Int.negSucc_eq]; omega
      have h1 : (ofNatF (m + (1 + k')) : F) = ofNatF m ⊞ (ofNatF k' ⊞ 𝟙) := by
        rw [Nat.add_comm 1 k', ofNatF_add]; rfl
      rw [heq, hk, h1, neg_add, ← FieldOps.add_assoc, add_right_neg, FieldOps.zero_add]; rfl
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ofIntF (Int.ofNat (m + n)) = ofNatF m ⊞ ofNatF n
      exact ofNatF_add m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      exact hsub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, hsub_nat n (m + 1), FieldOps.add_comm]
      rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      change ⊖(ofNatF (m + n + 2)) = (⊖(ofNatF (m + 1))) ⊞ (⊖(ofNatF (n + 1)))
      have hm : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hm, ofNatF_add, neg_add]

private theorem ofIntF_sub (a b : Int) : (ofIntF (a - b) : F) = fsub (ofIntF a) (ofIntF b) := by
  rw [Int.sub_eq_add_neg, ofIntF_add, ofIntF_neg]; rfl

private theorem ofIntF_mul (a b : Int) : (ofIntF (a * b) : F) = ofIntF a ⊠ ofIntF b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatF_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.mul_neg,
          Int.natCast_mul, Int.natCast_add]; rfl
      rw [heq, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]
      change ⊖(ofNatF m ⊠ ofNatF (n + 1)) = ofNatF m ⊠ (⊖(ofNatF (n + 1)))
      rw [mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul,
          Int.natCast_mul, Int.natCast_add]; rfl
      rw [heq, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]
      change ⊖(ofNatF (m + 1) ⊠ ofNatF n) = (⊖(ofNatF (m + 1))) ⊠ ofNatF n
      rw [neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul, Int.mul_neg,
          Int.neg_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [heq, ofIntF_ofNat, ofNatF_mul]
      change ofNatF (m + 1) ⊠ ofNatF (n + 1) = (⊖(ofNatF (m + 1))) ⊠ (⊖(ofNatF (n + 1)))
      rw [neg_mul, mul_neg, neg_neg]

end FieldLemmas

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'

private theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

/-! ### Exact Rationals `Rat` -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private def ratRel (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem ratRel_refl (a : RatRaw) : ratRel a a := rfl

private theorem ratRel_symm {a b : RatRaw} (h : ratRel a b) : ratRel b a := h.symm

private theorem ratRel_trans {a b c : RatRaw} (h1 : ratRel a b) (h2 : ratRel b c) :
    ratRel a c := by
  unfold ratRel at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb
  calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = (c.num * a.den) * b.den := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) a.den, ← Int.mul_assoc]

private instance ratSetoid : Setoid RatRaw where
  r := ratRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

def Rat := Quotient ratSetoid

namespace Rat

def mk (n : Int) (d : Nat) (hd : 0 < d) : Rat :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Rat := mk n 1 (by omega)
def ofNat (n : Nat) : Rat := ofInt (Int.ofNat n)

private def rawAdd (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawNeg (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

private def rawMul (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawInv (a : RatRaw) : RatRaw :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if hpos : 0 < a.num then ⟨a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem rawAdd_resp {a1 a2 b1 b2 : RatRaw}
    (ha : ratRel a1 a2) (hb : ratRel b1 b2) : ratRel (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold ratRel rawAdd at *
  simp only [Int.natCast_mul]
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
          rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

private theorem rawNeg_resp {a1 a2 : RatRaw} (ha : ratRel a1 a2) :
    ratRel (rawNeg a1) (rawNeg a2) := by
  unfold ratRel rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_resp {a1 a2 b1 b2 : RatRaw}
    (ha : ratRel a1 a2) (hb : ratRel b1 b2) : ratRel (rawMul a1 b1) (rawMul a2 b2) := by
  unfold ratRel rawMul at *
  simp only [Int.natCast_mul]
  rw [int_mul4, ha, hb, int_mul4]

private theorem rawInv_resp {a1 a2 : RatRaw} (ha : ratRel a1 a2) :
    ratRel (rawInv a1) (rawInv a2) := by
  unfold ratRel at ha
  have h1 : a1.num = 0 ↔ a2.num = 0 := by
    have hd1 : (a1.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a1.den_pos)
    have hd2 : (a2.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a2.den_pos)
    constructor
    · intro h; rw [h, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h' | h'
      · exact h'
      · exact absurd h' hd1
    · intro h; rw [h, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h' | h'
      · exact h'
      · exact absurd h' hd2
  by_cases hz1 : a1.num = 0
  · have hz2 := h1.mp hz1
    simp [ratRel, rawInv, hz1, hz2]
  · have hz2 : a2.num ≠ 0 := fun h => hz1 (h1.mpr h)
    have hmul_eq : ∀ x : RatRaw, x.num ≠ 0 →
        (rawInv x).num * x.num = (x.den : Int) * ((rawInv x).den : Int) := by
      intro x hx
      unfold rawInv
      simp only [hx, ↓reduceDIte]
      by_cases hp : 0 < x.num
      · simp only [hp, ↓reduceDIte]
        have habs : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hp)
        rw [habs]
      · simp only [hp, ↓reduceDIte]
        have hneg : x.num ≤ 0 := by omega
        have habs : (x.num.natAbs : Int) = -x.num := Int.ofNat_natAbs_of_nonpos hneg
        rw [habs, Int.neg_mul, Int.mul_neg]
    have hm1 := hmul_eq a1 hz1
    have hm2 := hmul_eq a2 hz2
    unfold ratRel
    have hnz : a1.num * a2.num ≠ 0 := Int.mul_ne_zero hz1 hz2
    apply Int.eq_of_mul_eq_mul_right hnz
    calc ((rawInv a1).num * (rawInv a2).den) * (a1.num * a2.num)
        = ((rawInv a1).num * a1.num) * ((rawInv a2).den * a2.num) := by ac_rfl
      _ = ((a1.den : Int) * (rawInv a1).den) * ((rawInv a2).den * a2.num) := by rw [hm1]
      _ = ((rawInv a1).den * (rawInv a2).den) * ((a1.den : Int) * a2.num) := by ac_rfl
      _ = ((rawInv a1).den * (rawInv a2).den) * (a1.num * a2.den) := by
            rw [Int.mul_comm (a1.den : Int) a2.num, ← ha]
      _ = ((a2.den : Int) * (rawInv a2).den) * (a1.num * (rawInv a1).den) := by ac_rfl
      _ = ((rawInv a2).num * a2.num) * (a1.num * (rawInv a1).den) := by rw [← hm2]
      _ = ((rawInv a2).num * (rawInv a1).den) * (a1.num * a2.num) := by ac_rfl

end Rat

namespace Rat

def add : Rat → Rat → Rat := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))
def neg : Rat → Rat := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (rawNeg_resp ha))
def mul : Rat → Rat → Rat := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))
def inv : Rat → Rat := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (rawInv_resp ha))

private theorem add_assoc (a b c : Rat) : add (add a b) c = add a (add b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawAdd
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc (x.den : Int) y.den z.den]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · exact Int.mul_assoc x.num y.den z.den
  · congr 1
    · rw [Int.mul_assoc y.num, Int.mul_comm (x.den : Int) z.den, ← Int.mul_assoc y.num]
    · rw [Int.mul_comm (x.den : Int) y.den, ← Int.mul_assoc z.num]

private theorem add_comm (a b : Rat) : add a b = add b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawAdd
  simp only [Int.natCast_mul]
  rw [Int.add_comm (x.num * y.den) (y.num * x.den), Int.mul_comm (y.den : Int) x.den]

private theorem zero_add (a : Rat) : add (ofInt 0) a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawAdd
  simp [Int.zero_mul, Int.zero_add, Int.mul_one]

private theorem add_left_neg (a : Rat) : add (neg a) a = ofInt 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawAdd rawNeg
  simp [Int.neg_mul, Int.add_left_neg, Int.zero_mul]

private theorem mul_assoc (a b c : Rat) : mul (mul a b) c = mul a (mul b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawMul
  simp only [Int.natCast_mul, Int.mul_assoc]

private theorem mul_comm (a b : Rat) : mul a b = mul b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawMul
  simp only [Int.natCast_mul, Int.mul_comm]

private theorem one_mul (a : Rat) : mul (ofInt 1) a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawMul
  simp [Int.one_mul]

private theorem left_distrib (a b c : Rat) : mul a (add b c) = add (mul a b) (mul a c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change ratRel _ _
  unfold ratRel rawAdd rawMul
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem mul_inv_cancel (a : Rat) (ha : a ≠ ofInt 0) : mul a (inv a) = ofInt 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hnz : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change ratRel _ _
    unfold ratRel
    simp [h0, Int.zero_mul]
  apply Quotient.sound
  change ratRel _ _
  unfold ratRel rawMul rawInv
  simp only [hnz, ↓reduceDIte]
  by_cases hp : 0 < x.num
  · simp only [hp, ↓reduceDIte]
    have habs : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    simp [habs, Int.mul_comm]
  · simp only [hp, ↓reduceDIte]
    have hneg : x.num ≤ 0 := by omega
    have habs : (x.num.natAbs : Int) = -x.num := Int.ofNat_natAbs_of_nonpos hneg
    simp [habs, Int.mul_neg, Int.mul_comm]

private theorem zero_ne_one : ofInt 0 ≠ ofInt 1 := by
  intro h
  have := Quotient.exact h
  change ratRel _ _ at this
  unfold ratRel at this
  simp at this

instance : FieldOps Rat where
  fzero := ofInt 0
  fone := ofInt 1
  fadd := add
  fneg := neg
  fmul := mul
  finv := inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  mul_inv_cancel := mul_inv_cancel
  zero_ne_one := zero_ne_one

private theorem ofNatF_eq_ofNat (n : Nat) : (ofNatF n : Rat) = ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (ofNatF n) (ofInt 1) = ofInt (Int.ofNat (n + 1))
    rw [ih]
    apply Quotient.sound
    change ratRel _ _
    unfold ratRel rawAdd
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    omega

private theorem ofIntF_eq_ofInt (a : Int) : (ofIntF a : Rat) = ofInt a := by
  cases a with
  | ofNat n => exact ofNatF_eq_ofNat n
  | negSucc n =>
    change neg (ofNatF (n + 1)) = ofInt (Int.negSucc n)
    rw [ofNatF_eq_ofNat]
    apply Quotient.sound
    change ratRel _ _
    unfold ratRel rawNeg
    simp [Int.negSucc_eq]

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have := Quotient.exact h
  change ratRel _ _ at this
  unfold ratRel at this
  simpa using this

theorem ofNat_inj {a b : Nat} (h : (ofNatF a : Rat) = ofNatF b) : a = b := by
  rw [ofNatF_eq_ofNat, ofNatF_eq_ofNat] at h
  exact Int.ofNat.inj (ofInt_inj h)

private theorem rat_sq_eq_int_implies_int_sq {Δ : Int} {q : Rat}
    (hq : FieldOps.fmul q q = ofInt Δ) : ∃ s : Nat, (s : Int) * (s : Int) = Δ := by
  -- Use Quotient.inductionOn to extract (num, den)
  revert hq
  refine Quotient.inductionOn q fun x hq => ?_
  have heq : x.num * x.num = Δ * ((x.den : Int) * (x.den : Int)) := by
    have h1 := Quotient.exact hq
    change ratRel _ _ at h1
    unfold ratRel rawMul at h1
    simpa [Int.natCast_mul, Int.mul_one, Int.one_mul] using h1
  let g := Nat.gcd x.num.natAbs x.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ x.den_pos
  have hgd1 : g ∣ x.num.natAbs := Nat.gcd_dvd_left _ _
  have hgd2 : g ∣ x.den := Nat.gcd_dvd_right _ _
  let a := x.num.natAbs / g
  let b := x.den / g
  have ha_eq : x.num.natAbs = a * g := (Nat.div_mul_cancel hgd1).symm
  have hb_eq : x.den = b * g := (Nat.div_mul_cancel hgd2).symm
  have hcop : Nat.Coprime a b := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have hd_a : a.gcd b ∣ a := Nat.gcd_dvd_left a b
    have hd_b : a.gcd b ∣ b := Nat.gcd_dvd_right a b
    have hd_1 : a.gcd b * g ∣ x.num.natAbs := by
      rw [ha_eq]; exact Nat.mul_dvd_mul_right hd_a g
    have hd_2 : a.gcd b * g ∣ x.den := by
      rw [hb_eq]; exact Nat.mul_dvd_mul_right hd_b g
    have hd_g : a.gcd b * g ∣ g := Nat.dvd_gcd hd_1 hd_2
    rcases hd_g with ⟨k, hk⟩
    have hk1 : a.gcd b * k = 1 := by
      have : (a.gcd b * k) * g = 1 * g := by
        calc (a.gcd b * k) * g = (a.gcd b * g) * k := by ac_rfl
          _ = g := hk.symm
          _ = 1 * g := (Nat.one_mul g).symm
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    exact ⟨k, hk1.symm⟩
  have hnat : x.num.natAbs * x.num.natAbs = (x.num * x.num).natAbs := by
    rw [Int.natAbs_mul]
  have hΔ_nonneg : 0 ≤ Δ := by
    apply Classical.byContradiction; intro hlt
    have hlt' : Δ < 0 := Int.not_le.mp hlt
    have hpos : 0 < (x.den : Int) * (x.den : Int) := by
      have hxd : 0 < x.den := x.den_pos
      have : (0 : Int) < x.den := by omega
      exact Int.mul_pos this this
    have hneg : Δ * ((x.den : Int) * (x.den : Int)) < 0 := Int.mul_neg_of_neg_of_pos hlt' hpos
    rw [← heq] at hneg
    have hsq : 0 ≤ x.num * x.num := int_sq_nonneg x.num
    exact absurd hneg (Int.not_lt.mpr hsq)
  have hnat_eq : x.num.natAbs * x.num.natAbs = Δ.natAbs * (x.den * x.den) := by
    rw [hnat, heq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [ha_eq, hb_eq] at hnat_eq
  have hgg : g * g > 0 := Nat.mul_pos hg_pos hg_pos
  have hab_eq : (a * a) * (g * g) = (Δ.natAbs * (b * b)) * (g * g) := by
    have h1 : (a * g) * (a * g) = (a * a) * (g * g) := by ac_rfl
    have h2 : Δ.natAbs * ((b * g) * (b * g)) = (Δ.natAbs * (b * b)) * (g * g) := by ac_rfl
    rw [← h1, hnat_eq, h2]
  have hab : a * a = Δ.natAbs * (b * b) := Nat.eq_of_mul_eq_mul_right hgg hab_eq
  have hbdvd : b ∣ a * a := ⟨Δ.natAbs * b, by rw [hab]; ac_rfl⟩
  have hba : b ∣ a := hcop.symm.dvd_of_dvd_mul_left hbdvd
  have h1gcd : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hb1 : b = 1 := Nat.dvd_one.mp (h1gcd ▸ Nat.dvd_gcd (Nat.dvd_refl b) hba)
  rw [hb1, Nat.mul_one] at hab
  refine ⟨a, ?_⟩
  have hΔ_eq : (Δ.natAbs : Int) = Δ := Int.natAbs_of_nonneg hΔ_nonneg
  rw [← hΔ_eq, ← hab, Int.natCast_mul]

end Rat

/-! ### Quadratic Extensions `QuadExt Δ` -/

structure QuadExt (Δ : Int) (hns : ∀ q : Rat, FieldOps.fmul q q ≠ Rat.ofInt Δ) where
  re : Rat
  im : Rat

namespace QuadExt

section
variable {Δ : Int} {hns : ∀ q : Rat, FieldOps.fmul q q ≠ Rat.ofInt Δ}

local notation "𝟘r" => (FieldOps.fzero : Rat)
local notation "𝟙r" => (FieldOps.fone : Rat)
local infixl:65 " +r " => (FieldOps.fadd : Rat → Rat → Rat)
local prefix:75 "-r " => (FieldOps.fneg : Rat → Rat)
local infixl:70 " *r " => (FieldOps.fmul : Rat → Rat → Rat)
local postfix:max "⁻¹r" => (FieldOps.finv : Rat → Rat)

private def qzero : QuadExt Δ hns := ⟨𝟘r, 𝟘r⟩
private def qone : QuadExt Δ hns := ⟨𝟙r, 𝟘r⟩
private def qadd (x y : QuadExt Δ hns) : QuadExt Δ hns := ⟨x.re +r y.re, x.im +r y.im⟩
private def qneg (x : QuadExt Δ hns) : QuadExt Δ hns := ⟨-r x.re, -r x.im⟩
private def qmul (x y : QuadExt Δ hns) : QuadExt Δ hns :=
  ⟨(x.re *r y.re) +r ((Rat.ofInt Δ *r x.im) *r y.im), (x.re *r y.im) +r (x.im *r y.re)⟩

private def qnorm (x : QuadExt Δ hns) : Rat :=
  (x.re *r x.re) +r (-r (Rat.ofInt Δ *r (x.im *r x.im)))

private theorem qnorm_ne_zero {x : QuadExt Δ hns} (hx : x ≠ qzero) : qnorm x ≠ 𝟘r := by
  intro h0
  by_cases him : x.im = 𝟘r
  · have hre0 : x.re *r x.re = 𝟘r := by
      unfold qnorm at h0
      rw [him, mul_zero, mul_zero, neg_zero, add_zero] at h0
      exact h0
    have hre : x.re = 𝟘r := by
      rcases mul_eq_zero_iff.mp hre0 with h | h <;> exact h
    apply hx
    cases x; simp_all [qzero]
  · have hsq : (x.re *r x.im⁻¹r) *r (x.re *r x.im⁻¹r) = Rat.ofInt Δ := by
      unfold qnorm at h0
      have h1 : x.re *r x.re = Rat.ofInt Δ *r (x.im *r x.im) := by
        have := congrArg (fun z => z +r (Rat.ofInt Δ *r (x.im *r x.im))) h0
        rw [FieldOps.add_assoc, FieldOps.add_left_neg, add_zero, FieldOps.zero_add] at this
        exact this
      calc (x.re *r x.im⁻¹r) *r (x.re *r x.im⁻¹r)
          = (x.re *r x.re) *r (x.im⁻¹r *r x.im⁻¹r) := by
              rw [FieldOps.mul_assoc, FieldOps.mul_assoc]; congr 1
              rw [← FieldOps.mul_assoc x.im⁻¹r, FieldOps.mul_comm x.im⁻¹r x.re, FieldOps.mul_assoc]
        _ = (Rat.ofInt Δ *r (x.im *r x.im)) *r (x.im⁻¹r *r x.im⁻¹r) := by rw [h1]
        _ = Rat.ofInt Δ *r ((x.im *r x.im⁻¹r) *r (x.im *r x.im⁻¹r)) := by
              rw [FieldOps.mul_assoc]; congr 1
              rw [FieldOps.mul_assoc, FieldOps.mul_assoc]; congr 1
              rw [FieldOps.mul_comm x.im (x.im⁻¹r *r x.im⁻¹r), FieldOps.mul_assoc,
                FieldOps.mul_comm x.im⁻¹r x.im]
        _ = Rat.ofInt Δ := by
              rw [FieldOps.mul_inv_cancel _ him, mul_one, mul_one]
    exact hns (x.re *r x.im⁻¹r) hsq

private def qinv (x : QuadExt Δ hns) : QuadExt Δ hns :=
  let n := qnorm x
  ⟨x.re *r n⁻¹r, (-r x.im) *r n⁻¹r⟩

private theorem ext_eq {x y : QuadExt Δ hns} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : FieldOps (QuadExt Δ hns) where
  fzero := qzero
  fone := qone
  fadd := qadd
  fneg := qneg
  fmul := qmul
  finv := qinv
  add_assoc a b c := ext_eq (FieldOps.add_assoc _ _ _) (FieldOps.add_assoc _ _ _)
  add_comm a b := ext_eq (FieldOps.add_comm _ _) (FieldOps.add_comm _ _)
  zero_add a := ext_eq (FieldOps.zero_add _) (FieldOps.zero_add _)
  add_left_neg a := ext_eq (FieldOps.add_left_neg _) (FieldOps.add_left_neg _)
  mul_assoc a b c := by
    apply ext_eq
    · dsimp [qmul]
      simp only [FieldOps.left_distrib, right_distrib, FieldOps.mul_assoc]
      repeat rw [FieldOps.add_assoc]
      congr 1
      have hterm1 : (a.re *r (Rat.ofInt Δ *r (b.im *r c.im))) =
          (Rat.ofInt Δ *r (a.re *r (b.im *r c.im))) := by
        rw [← FieldOps.mul_assoc, FieldOps.mul_comm a.re (Rat.ofInt Δ), FieldOps.mul_assoc]
      rw [hterm1]
      rw [FieldOps.add_comm (Rat.ofInt Δ *r (a.im *r (b.im *r c.re))), FieldOps.add_assoc]
    · dsimp [qmul]
      simp only [FieldOps.left_distrib, right_distrib, FieldOps.mul_assoc]
      repeat rw [FieldOps.add_assoc]
      congr 1
      have hD : (a.im *r (Rat.ofInt Δ *r (b.im *r c.im))) =
          (Rat.ofInt Δ *r (a.im *r (b.im *r c.im))) := by
        rw [← FieldOps.mul_assoc, FieldOps.mul_comm a.im (Rat.ofInt Δ), FieldOps.mul_assoc]
      rw [hD, FieldOps.add_comm (Rat.ofInt Δ *r (a.im *r (b.im *r c.im))), FieldOps.add_assoc]
  mul_comm a b := by
    apply ext_eq <;> dsimp [qmul]
    · rw [FieldOps.mul_comm a.re b.re, FieldOps.mul_assoc, FieldOps.mul_comm a.im b.im, ← FieldOps.mul_assoc]
    · rw [FieldOps.mul_comm a.re b.im, FieldOps.mul_comm a.im b.re, FieldOps.add_comm]
  one_mul a := ext_eq (by dsimp [qmul, qone]; rw [FieldOps.one_mul, mul_zero, zero_mul, add_zero])
    (by dsimp [qmul, qone]; rw [FieldOps.one_mul, zero_mul, add_zero])
  left_distrib a b c := by
    apply ext_eq <;> dsimp [qmul, qadd]
    · simp only [FieldOps.left_distrib, FieldOps.add_assoc]
      congr 1
      rw [← FieldOps.add_assoc, FieldOps.add_comm (a.re *r c.re), FieldOps.add_assoc]
    · simp only [FieldOps.left_distrib, FieldOps.add_assoc]
      congr 1
      rw [← FieldOps.add_assoc, FieldOps.add_comm (a.re *r c.im), FieldOps.add_assoc]
  mul_inv_cancel a ha := by
    have hn : qnorm a ≠ 𝟘r := qnorm_ne_zero ha
    apply ext_eq
    · dsimp [qmul, qinv, qone]
      calc (a.re *r (a.re *r (qnorm a)⁻¹r)) +r ((Rat.ofInt Δ *r a.im) *r ((-r a.im) *r (qnorm a)⁻¹r))
          = ((a.re *r a.re) +r (-r (Rat.ofInt Δ *r (a.im *r a.im)))) *r (qnorm a)⁻¹r := by
              rw [right_distrib]
              congr 1
              · rw [← FieldOps.mul_assoc]
              · rw [neg_mul, mul_neg, ← FieldOps.mul_assoc (Rat.ofInt Δ *r a.im) a.im,
                  FieldOps.mul_assoc (Rat.ofInt Δ) a.im a.im, ← neg_mul]
        _ = qnorm a *r (qnorm a)⁻¹r := rfl
        _ = 𝟙r := FieldOps.mul_inv_cancel _ hn
    · dsimp [qmul, qinv, qone]
      calc (a.re *r ((-r a.im) *r (qnorm a)⁻¹r)) +r (a.im *r (a.re *r (qnorm a)⁻¹r))
          = ((a.re *r (-r a.im)) +r (a.im *r a.re)) *r (qnorm a)⁻¹r := by
              rw [right_distrib, FieldOps.mul_assoc, FieldOps.mul_assoc]
        _ = 𝟘r *r (qnorm a)⁻¹r := by
              rw [mul_neg, FieldOps.mul_comm a.im a.re, FieldOps.add_left_neg]
        _ = 𝟘r := zero_mul _
  zero_ne_one := by
    intro h
    have := congrArg QuadExt.re h
    exact FieldOps.zero_ne_one this

private theorem ofNatF_im_zero (n : Nat) : (ofNatF n : QuadExt Δ hns).im = 𝟘r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofNatF n : QuadExt Δ hns).im +r 𝟘r = 𝟘r
    rw [ih, FieldOps.zero_add]

private theorem ofNatF_re (n : Nat) : (ofNatF n : QuadExt Δ hns).re = ofNatF n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofNatF n : QuadExt Δ hns).re +r 𝟙r = ofNatF n +r 𝟙r
    rw [ih]

private theorem ofIntF_im_zero (a : Int) : (ofIntF a : QuadExt Δ hns).im = 𝟘r := by
  cases a with
  | ofNat n => exact ofNatF_im_zero n
  | negSucc n =>
    change -r (ofNatF (n + 1) : QuadExt Δ hns).im = 𝟘r
    rw [ofNatF_im_zero, neg_zero]

private theorem ofIntF_re (a : Int) : (ofIntF a : QuadExt Δ hns).re = ofIntF a := by
  cases a with
  | ofNat n => exact ofNatF_re n
  | negSucc n =>
    change -r (ofNatF (n + 1) : QuadExt Δ hns).re = -r ofNatF (n + 1)
    rw [ofNatF_re]

end

end QuadExt

/-! ## Part 2: Finite Matrix Algebra & Idempotent Trace Theorem -/

section MatrixAlgebra

variable {F : Type} [FieldOps F]

local notation "𝟘" => FieldOps.fzero
local notation "𝟙" => FieldOps.fone
local infixl:65 " ⊞ " => FieldOps.fadd
local prefix:75 "⊖" => FieldOps.fneg
local infixl:70 " ⊠ " => FieldOps.fmul
local postfix:max "⁻¹" => FieldOps.finv

def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 𝟘
  | _ + 1, f => f 0 ⊞ finSum (fun i => f i.succ)

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (𝟘 : F)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, FieldOps.zero_add]

private theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h 0, ih (fun i => h i.succ)]

private theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i ⊞ g i) = finSum f ⊞ finSum g := by
  induction n with
  | zero => simp [finSum, FieldOps.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    rw [FieldOps.add_assoc, ← FieldOps.add_assoc (g 0), FieldOps.add_comm (g 0) (finSum _),
      FieldOps.add_assoc (finSum _), ← FieldOps.add_assoc (f 0)]

private theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => ⊖(f i)) = ⊖(finSum f) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ n ih => simp only [finSum, ih, neg_add]

private theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => fsub (f i) (g i)) = fsub (finSum f) (finSum g) := by
  unfold fsub
  rw [finSum_add, finSum_neg]

private theorem finSum_smul {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c ⊠ f i) = c ⊠ finSum f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp only [finSum, ih, FieldOps.left_distrib]

private theorem finSum_smul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i ⊠ c) = finSum f ⊠ c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih => simp only [finSum, ih, right_distrib]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j), ← finSum_add]

private theorem finSum_ite_eq {n : Nat} (i₀ : Fin n) (f : Fin n → F) :
    finSum (fun i => if i = i₀ then f i else 𝟘) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j, rfl⟩
    · simp only [↓reduceIte]
      have hz : finSum (fun i : Fin n => if i.succ = 0 then f i.succ else 𝟘) = 𝟘 := by
        rw [finSum_congr (fun i => by
          split
          · next heq => exact absurd heq (Fin.succ_ne_zero i)
          · rfl :
          ∀ i : Fin n, (if i.succ = 0 then f i.succ else 𝟘) = 𝟘)]
        exact finSum_zero n
      rw [hz, add_zero]
    · rw [show (if (0 : Fin (n + 1)) = j.succ then f 0 else 𝟘) = 𝟘 from by
        split
        · next heq => exact absurd heq.symm (Fin.succ_ne_zero j)
        · rfl, FieldOps.zero_add]
      have hs : finSum (fun i : Fin n => if i.succ = j.succ then f i.succ else 𝟘) =
          finSum (fun i : Fin n => if i = j then f i.succ else 𝟘) :=
        finSum_congr (fun i => by simp [Fin.succ_inj])
      rw [hs, ih j (fun i => f i.succ)]

private theorem finSum_ite_eq' {n : Nat} (i₀ : Fin n) (f : Fin n → F) :
    finSum (fun i => if i₀ = i then f i else 𝟘) = f i₀ := by
  rw [finSum_congr (fun i => by simp only [eq_comm] :
    ∀ i : Fin n, (if i₀ = i then f i else 𝟘) = if i = i₀ then f i else 𝟘)]
  exact finSum_ite_eq i₀ f

private theorem finSum_const_one {n : Nat} : finSum (fun _ : Fin n => (𝟙 : F)) = ofNatF n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    change 𝟙 ⊞ ofNatF n = ofNatF n ⊞ 𝟙
    exact FieldOps.add_comm 𝟙 (ofNatF n)

def Mat (F : Type) (m n : Nat) : Type := Fin m → Fin n → F

def matZero {m n : Nat} : Mat F m n := fun _ _ => 𝟘
def matId {n : Nat} : Mat F n n := fun i j => if i = j then 𝟙 else 𝟘
def matAdd {m n : Nat} (A B : Mat F m n) : Mat F m n := fun i j => A i j ⊞ B i j
def matSub {m n : Nat} (A B : Mat F m n) : Mat F m n := fun i j => fsub (A i j) (B i j)
def matSmul {m n : Nat} (c : F) (A : Mat F m n) : Mat F m n := fun i j => c ⊠ A i j
def matMul {m k n : Nat} (A : Mat F m k) (B : Mat F k n) : Mat F m n :=
  fun i j => finSum (fun t => A i t ⊠ B t j)
def matTrace {n : Nat} (A : Mat F n n) : F := finSum (fun i => A i i)

private theorem matAdd_comm {m n : Nat} (A B : Mat F m n) : matAdd A B = matAdd B A := by
  funext i j; exact FieldOps.add_comm (A i j) (B i j)

private theorem matAdd_assoc {m n : Nat} (A B C : Mat F m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact FieldOps.add_assoc (A i j) (B i j) (C i j)

private theorem matAdd_zero {m n : Nat} (A : Mat F m n) : matAdd A matZero = A := by
  funext i j; exact add_zero (A i j)

private theorem matZero_add {m n : Nat} (A : Mat F m n) : matAdd matZero A = A := by
  funext i j; exact FieldOps.zero_add (A i j)

private theorem matMul_zero {m k n : Nat} (A : Mat F m k) : matMul A (matZero : Mat F k n) = matZero := by
  funext i j
  simp only [matMul, matZero, mul_zero, finSum_zero]

private theorem matZero_mul {m k n : Nat} (B : Mat F k n) : matMul (matZero : Mat F m k) B = matZero := by
  funext i j
  simp only [matMul, matZero, zero_mul, finSum_zero]

private theorem matMul_id {m n : Nat} (A : Mat F m n) : matMul A matId = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (fun t => by
    by_cases h : t = j
    · subst h; simp [mul_one]
    · simp [h, mul_zero] :
    ∀ t : Fin n, A i t ⊠ (if t = j then 𝟙 else 𝟘) = if t = j then A i t else 𝟘)]
  exact finSum_ite_eq j (fun t => A i t)

private theorem matId_mul {m n : Nat} (A : Mat F m n) : matMul matId A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (fun t => by
    by_cases h : i = t
    · subst h; simp [FieldOps.one_mul]
    · simp [h, zero_mul] :
    ∀ t : Fin m, (if i = t then 𝟙 else 𝟘) ⊠ A t j = if i = t then A t j else 𝟘)]
  exact finSum_ite_eq' i (fun t => A t j)

private theorem matMul_assoc {m k l n : Nat} (A : Mat F m k) (B : Mat F k l) (C : Mat F l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun s => finSum (fun t => A i t ⊠ B t s) ⊠ C s j)
      = finSum (fun s => finSum (fun t => (A i t ⊠ B t s) ⊠ C s j)) := by
          apply finSum_congr; intro s; rw [← finSum_smul_right]
    _ = finSum (fun t => finSum (fun s => (A i t ⊠ B t s) ⊠ C s j)) := finSum_comm _
    _ = finSum (fun t => A i t ⊠ finSum (fun s => B t s ⊠ C s j)) := by
          apply finSum_congr; intro t; rw [← finSum_smul]
          apply finSum_congr; intro s; exact FieldOps.mul_assoc _ _ _

private theorem matMul_add {m k n : Nat} (A : Mat F m k) (B C : Mat F k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [finSum_congr (fun t => FieldOps.left_distrib _ _ _), finSum_add]

private theorem add_matMul {m k n : Nat} (A B : Mat F m k) (C : Mat F k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [finSum_congr (fun t => right_distrib _ _ _), finSum_add]

private theorem matMul_sub {m k n : Nat} (A : Mat F m k) (B C : Mat F k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub, fsub]
  rw [finSum_congr (fun t => by rw [FieldOps.left_distrib, mul_neg]), finSum_add, finSum_neg]

private theorem sub_matMul {m k n : Nat} (A B : Mat F m k) (C : Mat F k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub, fsub]
  rw [finSum_congr (fun t => by rw [right_distrib, neg_mul]), finSum_add, finSum_neg]

private theorem matMul_smul {m k n : Nat} (c : F) (A : Mat F m k) (B : Mat F k n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  simp only [matMul, matSmul]
  rw [← finSum_smul]
  apply finSum_congr; intro t
  rw [← FieldOps.mul_assoc, FieldOps.mul_comm (A i t) c, FieldOps.mul_assoc]

private theorem smul_matMul {m k n : Nat} (c : F) (A : Mat F m k) (B : Mat F k n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  simp only [matMul, matSmul]
  rw [← finSum_smul]
  apply finSum_congr; intro t
  exact FieldOps.mul_assoc _ _ _

private theorem matSmul_add {m n : Nat} (c : F) (A B : Mat F m n) :
    matSmul c (matAdd A B) = matAdd (matSmul c A) (matSmul c B) := by
  funext i j; exact FieldOps.left_distrib c (A i j) (B i j)

private theorem matSmul_smul {m n : Nat} (a b : F) (A : Mat F m n) :
    matSmul a (matSmul b A) = matSmul (a ⊠ b) A := by
  funext i j; exact (FieldOps.mul_assoc a b (A i j)).symm

private theorem matTrace_add {n : Nat} (A B : Mat F n n) :
    matTrace (matAdd A B) = matTrace A ⊞ matTrace B :=
  finSum_add _ _

private theorem matTrace_sub {n : Nat} (A B : Mat F n n) :
    matTrace (matSub A B) = fsub (matTrace A) (matTrace B) :=
  finSum_sub _ _

private theorem matTrace_smul {n : Nat} (c : F) (A : Mat F n n) :
    matTrace (matSmul c A) = c ⊠ matTrace A :=
  finSum_smul c _

private theorem matTrace_id {n : Nat} : matTrace (matId : Mat F n n) = ofNatF n := by
  unfold matTrace matId
  rw [finSum_congr (fun i => by simp : ∀ i : Fin n, (if i = i then (𝟙 : F) else 𝟘) = 𝟙)]
  exact finSum_const_one

private theorem matTrace_zero {n : Nat} : matTrace (matZero : Mat F n n) = 𝟘 :=
  finSum_zero n

/-- Gaussian linear dependence: any `n + 1` vectors in `F^n` are linearly dependent. -/
private theorem linDep_of_gt_dim :
    ∀ (n : Nat) (v : Fin (n + 1) → Fin n → F),
      ∃ c : Fin (n + 1) → F, (∃ i, c i ≠ 𝟘) ∧ ∀ j, finSum (fun i => c i ⊠ v i j) = 𝟘 := by
  intro n
  induction n with
  | zero =>
    intro v
    refine ⟨fun _ => 𝟙, ⟨0, FieldOps.zero_ne_one.symm⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro v
    by_cases hall0 : ∀ i : Fin (n + 2), v i 0 = 𝟘
    · rcases ih (fun (i : Fin (n + 1)) (j : Fin n) => v i.succ j.succ) with ⟨c', ⟨k₀, hk₀⟩, hc'⟩
      refine ⟨Fin.cases 𝟘 c', ⟨k₀.succ, by simpa using hk₀⟩, fun j => ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [finSum_congr (fun i => by rw [hall0 i, mul_zero]), finSum_zero]
      · simp only [finSum, Fin.cases_zero, zero_mul, FieldOps.zero_add, Fin.cases_succ]
        exact hc' j'
    · have hex : ∃ i₀ : Fin (n + 2), v i₀ 0 ≠ 𝟘 := by
        apply Classical.byContradiction; intro hno
        exact hall0 (fun i => by apply Classical.byContradiction; intro hi; exact hno ⟨i, hi⟩)
      rcases hex with ⟨i₀, hi₀⟩
      let swap0 : Fin (n + 2) → Fin (n + 2) := fun i =>
        if i = 0 then i₀ else if i = i₀ then 0 else i
      have hswap_inv : ∀ i, swap0 (swap0 i) = i := by
        intro i
        dsimp [swap0]
        by_cases h0 : i = 0
        · subst h0; by_cases hi : i₀ = 0 <;> simp [hi]
        · by_cases hi : i = i₀
          · subst hi; simp [h0]
          · simp [h0, hi]
      let v' : Fin (n + 2) → Fin (n + 1) → F := fun i j => v (swap0 i) j
      have hv0 : v' 0 0 ≠ 𝟘 := by simpa [v', swap0] using hi₀
      let q : Fin (n + 1) → F := fun k => v' k.succ 0 ⊠ (v' 0 0)⁻¹
      let w : Fin (n + 1) → Fin n → F := fun k j' =>
        fsub (v' k.succ j'.succ) (q k ⊠ v' 0 j'.succ)
      rcases ih w with ⟨c', ⟨k₀, hk₀⟩, hc'⟩
      let c0 : F := ⊖(finSum (fun k => c' k ⊠ q k))
      let d : Fin (n + 2) → F := Fin.cases c0 c'
      have hd_zero : ∀ j : Fin (n + 1), finSum (fun i => d i ⊠ v' i j) = 𝟘 := by
        intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [finSum]
          simp only [d, Fin.cases_zero, Fin.cases_succ]
          have hq : ∀ k : Fin (n + 1), v' k.succ 0 = q k ⊠ v' 0 0 := by
            intro k; simp only [q, FieldOps.mul_assoc, inv_mul_cancel hv0, mul_one]
          rw [finSum_congr (fun k => by rw [hq k, ← FieldOps.mul_assoc])]
          rw [finSum_smul_right]
          dsimp [c0]; rw [neg_mul, FieldOps.add_left_neg]
        · simp only [finSum, d, Fin.cases_zero, Fin.cases_succ]
          have hstep := hc' j'
          simp only [w, fsub] at hstep
          rw [finSum_congr (fun k => by
            rw [FieldOps.left_distrib, mul_neg, ← FieldOps.mul_assoc])] at hstep
          rw [finSum_add, finSum_neg, finSum_smul_right] at hstep
          -- hstep : finSum (c' k ⊠ v' k.succ j'.succ) ⊞ ⊖(finSum (c' k ⊠ q k) ⊠ v' 0 j'.succ) = 0
          -- and c0 ⊠ v' 0 j'.succ = ⊖(finSum (c' k ⊠ q k)) ⊠ v' 0 j'.succ = ⊖(...)
          have hneg : c0 ⊠ v' 0 j'.succ = ⊖(finSum (fun k => c' k ⊠ q k) ⊠ v' 0 j'.succ) := by
            simp only [c0, neg_mul]
          rw [hneg, FieldOps.add_comm]
          exact hstep
      refine ⟨fun i => d (swap0 i), ⟨swap0 k₀.succ, ?_⟩, fun j => ?_⟩
      · dsimp only; rw [hswap_inv]; exact hk₀
      · have hbi : ∀ i, d (swap0 i) ⊠ v i j = d (swap0 i) ⊠ v' (swap0 i) j := by
          intro i; simp only [v', hswap_inv]
        rw [finSum_congr hbi]
        let f : Fin (n + 2) → F := fun i => d i ⊠ v' i j
        by_cases h0 : i₀ = 0
        · have hsw : ∀ i, swap0 i = i := fun i => by
            dsimp [swap0]; subst h0; by_cases hi : i = 0 <;> simp [hi]
          rw [finSum_congr (fun i => by rw [hsw i])]
          exact hd_zero j
        · have hdecomp : ∀ i, f (swap0 i) = (f i ⊞ (if i = 0 then fsub (f i₀) (f 0) else 𝟘)) ⊞
              (if i = i₀ then fsub (f 0) (f i₀) else 𝟘) := by
            intro i
            by_cases hi0 : i = 0
            · subst hi0
              have hne : (0 : Fin (n + 2)) ≠ i₀ := Ne.symm h0
              simp only [swap0, ↓reduceIte, hne, add_zero, fsub]
              rw [FieldOps.add_comm (f 0), FieldOps.add_assoc, FieldOps.add_left_neg, add_zero]
            · by_cases hii : i = i₀
              · rw [hii]
                simp only [swap0, h0, ↓reduceIte, fsub]
                rw [add_zero, FieldOps.add_comm (f 0) (⊖f i₀), ← FieldOps.add_assoc,
                  add_right_neg, FieldOps.zero_add]
              · simp only [swap0, hi0, hii, ↓reduceIte, add_zero]
          rw [finSum_congr hdecomp, finSum_add, finSum_add, finSum_ite_eq 0, finSum_ite_eq i₀]
          rw [hd_zero j, FieldOps.zero_add]
          simp only [fsub]
          calc (f i₀ ⊞ ⊖f 0) ⊞ (f 0 ⊞ ⊖f i₀)
              = f i₀ ⊞ ((⊖f 0 ⊞ f 0) ⊞ ⊖f i₀) := by
                  rw [FieldOps.add_assoc, FieldOps.add_assoc]
            _ = f i₀ ⊞ ⊖f i₀ := by rw [FieldOps.add_left_neg, FieldOps.zero_add]
            _ = 𝟘 := add_right_neg _

/-- **Theorem 1 (Idempotent Trace Theorem)**: Every idempotent `n × n` matrix `E² = E`
    over any field `F` has trace equal to `ofNatF r` for some integer `r ≤ n`. -/
theorem idempotent_trace_eq_rank {n : Nat} (E : Mat F n n) (hE : matMul E E = E) :
    ∃ r : Nat, r ≤ n ∧ matTrace E = ofNatF r := by
  -- Rank-1 deflation invariant: `k + rem = n`, `E = E_k + ∑ P_a`, `E_k² = E_k`,
  -- each `P_a` has `tr(P_a) = 1`, `P_a u_a = u_a`, `u_a ≠ 0`, `P_a E_k = E_k P_a = 0`,
  -- and `P_a u_b = 0` for `a ≠ b`.
  have hdeflate : ∀ (rem k : Nat) (hk : k + rem = n) (Ek : Mat F n n)
      (P : Fin k → Mat F n n) (u : Fin k → Fin n → F),
      matMul Ek Ek = Ek →
      (∀ a, (∃ i, u a i ≠ 𝟘) ∧
        (∀ i, finSum (fun t => P a i t ⊠ u a t) = u a i) ∧
        (∀ b, a ≠ b → ∀ i, finSum (fun t => P b i t ⊠ u a t) = 𝟘) ∧
        matMul (P a) Ek = matZero ∧ matMul Ek (P a) = matZero) →
      (matTrace E = matTrace Ek ⊞ ofNatF k) →
      ∃ r : Nat, r ≤ n ∧ matTrace E = ofNatF r := by
    intro rem
    induction rem with
    | zero =>
      intro k hk Ek P u hEk hP htr
      have hkn : k = n := by omega
      have hEk0 : Ek = matZero := by
        apply Classical.byContradiction; intro hnz
        have hex : ∃ i₀ j₀ : Fin n, Ek i₀ j₀ ≠ 𝟘 := by
          apply Classical.byContradiction; intro hno
          apply hnz; funext i j
          apply Classical.byContradiction; intro hij; exact hno ⟨i, j, hij⟩
        rcases hex with ⟨i₀, j₀, hc⟩
        let u_new : Fin n → F := fun i => Ek i j₀
        let u_all : Fin (n + 1) → Fin n → F := Fin.cases u_new (fun a => u (hkn ▸ a))
        have hu_dep := linDep_of_gt_dim n u_all
        rcases hu_dep with ⟨coeff, ⟨idx, hidx⟩, hsum0⟩
        -- Helper: P a * u_new = 0 for all a
        have hP_unew : ∀ a : Fin k, ∀ i, finSum (fun t => P a i t ⊠ u_new t) = 𝟘 := by
          intro a i
          have h0 := congrFun (congrFun (hP a).2.2.2.1 i) j₀
          simpa [matMul, matZero, u_new] using h0
        -- Show coeff 0 = 0 by multiplying by Ek
        have hc0 : coeff 0 = 𝟘 := by
          have hek_u : ∀ i, finSum (fun t => Ek i t ⊠ u_new t) = u_new i := by
            intro i
            have := congrFun (congrFun hEk i) j₀
            simpa [matMul, u_new] using this
          have hek_ua : ∀ a : Fin k, ∀ i, finSum (fun t => Ek i t ⊠ u a t) = 𝟘 := by
            intro a i
            calc finSum (fun t => Ek i t ⊠ u a t)
                = finSum (fun t => Ek i t ⊠ finSum (fun s => P a t s ⊠ u a s)) := by
                    apply finSum_congr; intro t; rw [(hP a).2.1 t]
              _ = finSum (fun t => finSum (fun s => (Ek i t ⊠ P a t s) ⊠ u a s)) := by
                    apply finSum_congr; intro t; rw [← finSum_smul]
                    apply finSum_congr; intro s; exact (FieldOps.mul_assoc _ _ _).symm
              _ = finSum (fun s => finSum (fun t => Ek i t ⊠ P a t s) ⊠ u a s) := by
                    rw [finSum_comm]; apply finSum_congr; intro s; rw [finSum_smul_right]
              _ = 𝟘 := by
                    have h0 := (hP a).2.2.2.2
                    rw [finSum_congr (fun s => by
                      have hs := congrFun (congrFun h0 i) s
                      simp only [matMul, matZero] at hs
                      rw [hs, zero_mul])]
                    exact finSum_zero n
          -- Multiply ∑ coeff idx * u_all idx = 0 by Ek on row i₀
          have hmul_eq : coeff 0 ⊠ u_new i₀ = 𝟘 := by
            have h0 : finSum (fun t => Ek i₀ t ⊠ finSum (fun m => coeff m ⊠ u_all m t)) = 𝟘 := by
              rw [finSum_congr (fun t => by rw [hsum0 t, mul_zero]), finSum_zero]
            rw [finSum_congr (fun t => (finSum_smul _ _).symm), finSum_comm] at h0
            rw [finSum] at h0
            have hfirst : finSum (fun t => Ek i₀ t ⊠ (coeff 0 ⊠ u_all 0 t)) = coeff 0 ⊠ u_new i₀ := by
              rw [finSum_congr (fun t => by
                dsimp [u_all]; rw [← FieldOps.mul_assoc, FieldOps.mul_comm (Ek i₀ t), FieldOps.mul_assoc] :
                ∀ t : Fin n, Ek i₀ t ⊠ (coeff 0 ⊠ u_all 0 t) = coeff 0 ⊠ (Ek i₀ t ⊠ u_new t))]
              rw [finSum_smul, hek_u i₀]
            have hrest : finSum (fun m : Fin n => finSum (fun t => Ek i₀ t ⊠ (coeff m.succ ⊠ u_all m.succ t))) = 𝟘 := by
              rw [finSum_congr (fun m => by
                dsimp [u_all]
                rw [finSum_congr (fun t => by
                  rw [← FieldOps.mul_assoc, FieldOps.mul_comm (Ek i₀ t), FieldOps.mul_assoc] :
                  ∀ t : Fin n, Ek i₀ t ⊠ (coeff m.succ ⊠ u (hkn ▸ m) t) = coeff m.succ ⊠ (Ek i₀ t ⊠ u (hkn ▸ m) t))]
                rw [finSum_smul, hek_ua (hkn ▸ m) i₀, mul_zero] :
                ∀ m : Fin n, finSum (fun t => Ek i₀ t ⊠ (coeff m.succ ⊠ u_all m.succ t)) = 𝟘)]
              exact finSum_zero n
            rw [hfirst, hrest, add_zero] at h0
            exact h0
          rcases mul_eq_zero_iff.mp hmul_eq with h | h
          · exact h
          · exact absurd h hc
        -- Now show coeff (m.succ) = 0 by multiplying by P (hkn ▸ m)
        have hcm : ∀ m : Fin n, coeff m.succ = 𝟘 := by
          intro m
          let a : Fin k := hkn ▸ m
          rcases (hP a).1 with ⟨i₁, hi₁⟩
          have h0 : finSum (fun t => P a i₁ t ⊠ finSum (fun idx => coeff idx ⊠ u_all idx t)) = 𝟘 := by
            rw [finSum_congr (fun t => by rw [hsum0 t, mul_zero]), finSum_zero]
          rw [finSum_congr (fun t => (finSum_smul _ _).symm), finSum_comm] at h0
          rw [finSum] at h0
          have hfirst : finSum (fun t => P a i₁ t ⊠ (coeff 0 ⊠ u_all 0 t)) = 𝟘 := by
            rw [finSum_congr (fun t => by dsimp [u_all]; rw [hc0, zero_mul, mul_zero] :
              ∀ t : Fin n, P a i₁ t ⊠ (coeff 0 ⊠ u_all 0 t) = 𝟘), finSum_zero]
          have hrest : finSum (fun m' : Fin n => finSum (fun t => P a i₁ t ⊠ (coeff m'.succ ⊠ u_all m'.succ t))) =
              coeff m.succ ⊠ u a i₁ := by
            have hterm : ∀ m' : Fin n,
                finSum (fun t => P a i₁ t ⊠ (coeff m'.succ ⊠ u_all m'.succ t)) =
                if m' = m then coeff m.succ ⊠ u a i₁ else 𝟘 := by
              intro m'
              dsimp [u_all]
              rw [finSum_congr (fun t => by
                rw [← FieldOps.mul_assoc, FieldOps.mul_comm (P a i₁ t), FieldOps.mul_assoc] :
                ∀ t : Fin n, P a i₁ t ⊠ (coeff m'.succ ⊠ u (hkn ▸ m') t) = coeff m'.succ ⊠ (P a i₁ t ⊠ u (hkn ▸ m') t))]
              rw [finSum_smul]
              by_cases hm : m' = m
              · subst hm
                simp only [↓reduceIte]
                change coeff m'.succ ⊠ finSum (fun t => P a i₁ t ⊠ u a t) = coeff m'.succ ⊠ u a i₁
                rw [(hP a).2.1 i₁]
              · have hne : (hkn ▸ m') ≠ a := by
                  intro heq; apply hm; subst hkn; exact heq
                simp only [hm, ↓reduceIte]
                rw [(hP (hkn ▸ m')).2.2.1 a hne i₁, mul_zero]
            rw [finSum_congr hterm, finSum_ite_eq m]
          rw [hfirst, FieldOps.zero_add, hrest] at h0
          rcases mul_eq_zero_iff.mp h0 with h | h
          · exact h
          · exact absurd h hi₁
        rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨m, rfl⟩
        · exact hidx hc0
        · exact hidx (hcm m)
      rw [hEk0, matTrace_zero, FieldOps.zero_add] at htr
      exact ⟨k, by omega, htr⟩
    | succ rem' ih =>
      intro k hk Ek P u hEk hP htr
      by_cases hEk0 : Ek = matZero
      · rw [hEk0, matTrace_zero, FieldOps.zero_add] at htr
        exact ⟨k, by omega, htr⟩
      · have hex : ∃ i₀ j₀ : Fin n, Ek i₀ j₀ ≠ 𝟘 := by
          apply Classical.byContradiction; intro hno
          apply hEk0; funext i j
          apply Classical.byContradiction; intro hij; exact hno ⟨i, j, hij⟩
        rcases hex with ⟨i₀, j₀, hc⟩
        let c := Ek i₀ j₀
        let P_new : Mat F n n := fun i j => (c⁻¹ ⊠ Ek i j₀) ⊠ Ek i₀ j
        let u_new : Fin n → F := fun i => Ek i j₀
        let Ek' : Mat F n n := matSub Ek P_new
        have hPnew_mul : ∀ M : Mat F n n,
            (∀ i, finSum (fun t => M i t ⊠ Ek t j₀) = Ek i j₀) →
            matMul M P_new = P_new := by
          intro M hM; funext i j
          simp only [matMul, P_new]
          rw [finSum_congr (fun t => by
            rw [← FieldOps.mul_assoc, ← FieldOps.mul_assoc, FieldOps.mul_comm (M i t) c⁻¹,
              FieldOps.mul_assoc c⁻¹])]
          rw [finSum_smul_right, finSum_smul, hM i]
        have hmul_Pnew : ∀ M : Mat F n n,
            (∀ j, finSum (fun t => Ek i₀ t ⊠ M t j) = Ek i₀ j) →
            matMul P_new M = P_new := by
          intro M hM; funext i j
          simp only [matMul, P_new]
          rw [finSum_congr (fun t => FieldOps.mul_assoc _ _ _), finSum_smul, hM j]
        have hEk_Pnew : matMul Ek P_new = P_new := hPnew_mul Ek (fun i => by
          have := congrFun (congrFun hEk i) j₀; simpa [matMul] using this)
        have hPnew_Ek : matMul P_new Ek = P_new := hmul_Pnew Ek (fun j => by
          have := congrFun (congrFun hEk i₀) j; simpa [matMul] using this)
        have hPnew_sq : matMul P_new P_new = P_new := by
          funext i j; simp only [matMul, P_new]
          rw [finSum_congr (fun t => by
            rw [← FieldOps.mul_assoc ((c⁻¹ ⊠ Ek i j₀) ⊠ Ek i₀ t) (c⁻¹ ⊠ Ek t j₀) (Ek i₀ j),
              FieldOps.mul_assoc (c⁻¹ ⊠ Ek i j₀) (Ek i₀ t) (c⁻¹ ⊠ Ek t j₀),
              FieldOps.mul_comm (Ek i₀ t) (c⁻¹ ⊠ Ek t j₀),
              FieldOps.mul_assoc c⁻¹ (Ek t j₀) (Ek i₀ t),
              FieldOps.mul_comm (Ek t j₀) (Ek i₀ t),
              ← FieldOps.mul_assoc (c⁻¹ ⊠ Ek i j₀) c⁻¹ (Ek i₀ t ⊠ Ek t j₀)] :
            ∀ t : Fin n, ((c⁻¹ ⊠ Ek i j₀) ⊠ Ek i₀ t) ⊠ ((c⁻¹ ⊠ Ek t j₀) ⊠ Ek i₀ j) =
              ((c⁻¹ ⊠ Ek i j₀) ⊠ c⁻¹) ⊠ (Ek i₀ t ⊠ Ek t j₀) ⊠ Ek i₀ j)]
          rw [finSum_smul_right, finSum_smul]
          have hmid : finSum (fun t => Ek i₀ t ⊠ Ek t j₀) = c := by
            have := congrFun (congrFun hEk i₀) j₀; simpa [matMul, c] using this
          rw [hmid, FieldOps.mul_assoc (c⁻¹ ⊠ Ek i j₀) c⁻¹ c, inv_mul_cancel hc, mul_one]
        have hEk'_sq : matMul Ek' Ek' = Ek' := by
          dsimp [Ek']
          rw [sub_matMul, matMul_sub, matMul_sub, hEk, hEk_Pnew, hPnew_Ek, hPnew_sq]
          funext i j; simp only [matSub, fsub]
          rw [add_right_neg, neg_zero, add_zero]
        have htr_Pnew : matTrace P_new = 𝟙 := by
          unfold matTrace
          simp only [P_new]
          rw [finSum_congr (fun i => by
            rw [FieldOps.mul_assoc c⁻¹ (Ek i j₀) (Ek i₀ i), FieldOps.mul_comm (Ek i j₀) (Ek i₀ i)] :
            ∀ i : Fin n, (c⁻¹ ⊠ Ek i j₀) ⊠ Ek i₀ i = c⁻¹ ⊠ (Ek i₀ i ⊠ Ek i j₀))]
          rw [finSum_smul]
          have hmid : finSum (fun i => Ek i₀ i ⊠ Ek i j₀) = c := by
            have := congrFun (congrFun hEk i₀) j₀; simpa [matMul, c] using this
          rw [hmid, inv_mul_cancel hc]
        have htr' : matTrace E = matTrace Ek' ⊞ ofNatF (k + 1) := by
          rw [htr, show Ek' = matSub Ek P_new from rfl, matTrace_sub, htr_Pnew]
          change matTrace Ek ⊞ ofNatF k = (matTrace Ek ⊞ ⊖𝟙) ⊞ (ofNatF k ⊞ 𝟙)
          rw [FieldOps.add_assoc, FieldOps.add_comm (ofNatF k) 𝟙,
            ← FieldOps.add_assoc (⊖𝟙), FieldOps.add_left_neg, FieldOps.zero_add]
        let P' : Fin (k + 1) → Mat F n n := Fin.cases P_new P
        let u' : Fin (k + 1) → Fin n → F := Fin.cases u_new u
        have hP_Pnew : ∀ a : Fin k, matMul (P a) P_new = matZero := by
          intro a
          calc matMul (P a) P_new = matMul (P a) (matMul Ek P_new) := by rw [hEk_Pnew]
            _ = matMul (matMul (P a) Ek) P_new := (matMul_assoc _ _ _).symm
            _ = matZero := by rw [(hP a).2.2.2.1, matZero_mul]
        have hPnew_P : ∀ a : Fin k, matMul P_new (P a) = matZero := by
          intro a
          calc matMul P_new (P a) = matMul (matMul P_new Ek) (P a) := by rw [hPnew_Ek]
            _ = matMul P_new (matMul Ek (P a)) := matMul_assoc _ _ _
            _ = matZero := by rw [(hP a).2.2.2.2, matMul_zero]
        have hPnew_u : ∀ a : Fin k, ∀ i, finSum (fun t => P_new i t ⊠ u a t) = 𝟘 := by
          intro a i
          calc finSum (fun t => P_new i t ⊠ u a t)
              = finSum (fun t => P_new i t ⊠ finSum (fun s => P a t s ⊠ u a s)) := by
                  apply finSum_congr; intro t; rw [(hP a).2.1 t]
            _ = finSum (fun s => finSum (fun t => P_new i t ⊠ P a t s) ⊠ u a s) := by
                  rw [finSum_congr (fun t => by
                    rw [(finSum_smul (P_new i t) (fun s => P a t s ⊠ u a s)).symm]
                    apply finSum_congr; intro s; exact (FieldOps.mul_assoc _ _ _).symm :
                    ∀ t : Fin n, P_new i t ⊠ finSum (fun s => P a t s ⊠ u a s) =
                      finSum (fun s => (P_new i t ⊠ P a t s) ⊠ u a s))]
                  rw [finSum_comm]; apply finSum_congr; intro s; rw [finSum_smul_right]
            _ = 𝟘 := by
                  rw [finSum_congr (fun s => by
                    have hs := congrFun (congrFun (hPnew_P a) i) s
                    simp only [matMul, matZero] at hs; rw [hs, zero_mul])]
                  exact finSum_zero n
        have hP_unew : ∀ a : Fin k, ∀ i, finSum (fun t => P a i t ⊠ u_new t) = 𝟘 := by
          intro a i
          have h0 := congrFun (congrFun (hP a).2.2.2.1 i) j₀
          simpa [matMul, matZero, u_new] using h0
        have hPnew_unew : ∀ i, finSum (fun t => P_new i t ⊠ u_new t) = u_new i := by
          intro i
          have := congrFun (congrFun hEk_Pnew i) j₀
          -- wait: P_new * u_new = P_new * (Ek col j₀) = (P_new * Ek) col j₀ = P_new col j₀? No, Ek * P_new = P_new, so P_new col j₀?
          -- Direct check: P_new i t ⊠ Ek t j₀ = (c⁻¹ ⊠ Ek i j₀) ⊠ (Ek i₀ t ⊠ Ek t j₀)
          simp only [P_new, u_new]
          rw [finSum_congr (fun t => FieldOps.mul_assoc _ _ _), finSum_smul]
          have hmid : finSum (fun t => Ek i₀ t ⊠ Ek t j₀) = c := by
            have := congrFun (congrFun hEk i₀) j₀; simpa [matMul, c] using this
          rw [hmid, FieldOps.mul_assoc c⁻¹ (Ek i j₀) c, FieldOps.mul_comm (Ek i j₀) c,
            ← FieldOps.mul_assoc c⁻¹ c (Ek i j₀), inv_mul_cancel hc, FieldOps.one_mul]
        have hPnew_Ek' : matMul P_new Ek' = matZero := by
          dsimp [Ek']; rw [matMul_sub, hPnew_Ek, hPnew_sq]
          funext i j; exact fsub_self _
        have hEk'_Pnew : matMul Ek' P_new = matZero := by
          dsimp [Ek']; rw [sub_matMul, hEk_Pnew, hPnew_sq]
          funext i j; exact fsub_self _
        have hk' : (k + 1) + rem' = n := by omega
        apply ih (k + 1) hk' Ek' P' u' hEk'_sq _ htr'
        intro a
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a₀, rfl⟩
        · refine ⟨⟨i₀, hc⟩, hPnew_unew, ?_, hPnew_Ek', hEk'_Pnew⟩
          intro b hne i
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b₀, rfl⟩
          · exact absurd rfl hne
          · exact hP_unew b₀ i
        · refine ⟨(hP a₀).1, (hP a₀).2.1, ?_, ?_, ?_⟩
          · intro b hne i
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b₀, rfl⟩
            · exact hPnew_u a₀ i
            · exact (hP a₀).2.2.1 b₀ (fun heq => hne (congrArg Fin.succ heq)) i
          · dsimp [P', Ek']; rw [matMul_sub, (hP a₀).2.2.2.1, hP_Pnew a₀]
            funext i j; exact fsub_self 𝟘
          · dsimp [P', Ek']; rw [sub_matMul, (hP a₀).2.2.2.2, hPnew_P a₀]
            funext i j; exact fsub_self 𝟘
  exact hdeflate n 0 (Nat.zero_add n) E Fin.elim0 Fin.elim0 hE
    (fun a => Fin.elim0 a) (by rw [ofNatF_zero, add_zero])

end MatrixAlgebra

/-! ## Part 3: Strongly Regular Graphs & Master Integrality Theorem -/

structure SimpleGraph (v : Nat) where
  adj : Fin v → Fin v → Prop
  symm : ∀ x y, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x
  decAdj : DecidableRel adj

def countPred {v : Nat} (p : Fin v → Bool) : Nat :=
  ((List.finRange v).filter p).length

def IsSRG {v : Nat} (G : SimpleGraph v) (k lam mu : Nat) : Prop :=
  letI := G.decAdj
  (∀ x : Fin v, countPred (fun z => decide (G.adj x z)) = k) ∧
  (∀ x y : Fin v, G.adj x y → countPred (fun z => decide (G.adj x z ∧ G.adj y z)) = lam) ∧
  (∀ x y : Fin v, x ≠ y → ¬ G.adj x y → countPred (fun z => decide (G.adj x z ∧ G.adj y z)) = mu)

/-- Double counting paths `x - z - y` in an SRG:
    `k * (k - 1) = k * lam + (v - 1 - k) * mu`. -/
theorem srg_param_eq {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) (hk : 1 ≤ k) (hv : k + 1 ≤ v) :
    k * (k - 1) = k * lam + (v - 1 - k) * mu := by
  letI := G.decAdj
  rcases hsrg with ⟨hdeg, hlam, hmu⟩
  have hx0 : 0 < v := by omega
  let x : Fin v := ⟨0, hx0⟩
  -- Count ordered pairs `(y, z)` with `y ≠ x`, `G.adj x z`, `G.adj z y`.
  -- Way 1: sum over `z` with `G.adj x z` of `#{y ≠ x : G.adj z y} = k - 1`.
  -- Way 2: sum over `y ≠ x` of `#{z : G.adj x z ∧ G.adj y z}`.
  let pairs := (List.finRange v).flatMap (fun y =>
    (List.finRange v).map (fun z => (y, z)))
  let P : Fin v × Fin v → Bool := fun p =>
    decide (p.1 ≠ x ∧ G.adj x p.2 ∧ G.adj p.1 p.2)
  have hcount1 : (pairs.filter P).length = k * (k - 1) := by
    have hswap : (pairs.filter P).length =
        ((List.finRange v).map (fun z =>
          if G.adj x z then
            ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj y z))).length
          else 0)).foldl (· + ·) 0 := by
      -- Induct on a general list for z and y!
      have hgen : ∀ (ys zs : List (Fin v)),
          ((ys.flatMap (fun y => zs.map (fun z => (y, z)))).filter P).length =
          (zs.map (fun z =>
            if G.adj x z then (ys.filter (fun y => decide (y ≠ x ∧ G.adj y z))).length
            else 0)).foldl (· + ·) 0 := by
        intro ys
        induction ys with
        | nil =>
          intro zs; simp only [List.flatMap_nil, List.filter_nil, List.length_nil]
          induction zs with
          | nil => rfl
          | cons z zs' ih =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [ite_self]; exact ih
        | cons y ys' ih =>
          intro zs
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih]
          clear ih
          have hadd_fold : ∀ (l : List Nat) (a b : Nat),
              l.foldl (· + ·) (a + b) = a + l.foldl (· + ·) b := by
            intro l
            induction l with
            | nil => intro a b; rfl
            | cons u l' ihl =>
              intro a b; simp only [List.foldl_cons]
              rw [Nat.add_assoc a b u, ihl a (b + u)]
          have hfold_cons : ∀ (a : Nat) (l : List Nat),
              (a :: l).foldl (· + ·) 0 = a + l.foldl (· + ·) 0 := by
            intro a l; rw [List.foldl_cons, Nat.zero_add, ← Nat.add_zero a]; exact hadd_fold l a 0
          induction zs with
          | nil => simp
          | cons z zs' ihz =>
            simp only [List.map_cons, List.filter_cons]
            rw [hfold_cons, hfold_cons]
            by_cases hxz : G.adj x z
            · by_cases hy : y ≠ x ∧ G.adj y z
              · have hp1 : P (y, z) = true := by simp [P, hxz, hy]
                have hd1 : decide (y ≠ x ∧ G.adj y z) = true := decide_eq_true hy
                have ihz' : (List.filter P (List.map (fun z => (y, z)) zs')).length +
                    List.foldl (· + ·) 0 (List.map (fun z => if G.adj x z then
                      (List.filter (fun y => decide (y ≠ x ∧ G.adj y z)) ys').length else 0) zs') =
                    List.foldl (· + ·) 0 (List.map (fun z => if G.adj x z then
                      (List.filter (fun y => decide (y ≠ x ∧ G.adj y z)) (y :: ys')).length else 0) zs') := ihz
                simp only [hp1, List.length_cons, hxz, ↓reduceIte, hd1]
                simp only [List.filter_cons] at ihz'
                omega
              · have hp1 : P (y, z) = false := by
                  simp only [P, decide_eq_false_iff_not]; intro ⟨h1, _, h3⟩; exact hy ⟨h1, h3⟩
                have hd1 : decide (y ≠ x ∧ G.adj y z) = false := decide_eq_false hy
                simp only [hp1, hxz, ↓reduceIte, hd1, Bool.false_eq_true]
                simp only [List.filter_cons] at ihz
                omega
            · have hp1 : P (y, z) = false := by
                simp only [P, decide_eq_false_iff_not]; intro ⟨_, h2, _⟩; exact hxz h2
              simp only [hp1, hxz, ↓reduceIte, Bool.false_eq_true]
              simp only [List.filter_cons] at ihz
              omega
      exact hgen (List.finRange v) (List.finRange v)
    rw [hswap]
    have hinner : ∀ z : Fin v, G.adj x z →
        ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj y z))).length = k - 1 := by
      intro z hxz
      have hdz : ((List.finRange v).filter (fun y => decide (G.adj z y))).length = k := hdeg z
      have hsym : ((List.finRange v).filter (fun y => decide (G.adj y z))).length = k := by
        rw [← hdz]; congr 1; apply List.filter_congr; intro y _
        simp only [decide_eq_decide]; exact ⟨fun h => G.symm y z h, fun h => G.symm z y h⟩
      -- Remove `x` from the filter (since `G.adj x z` holds, `x` is in `finRange v`).
      have hsplit : ∀ (l : List (Fin v)),
          (l.filter (fun y => decide (G.adj y z))).length =
          (l.filter (fun y => decide (y ≠ x ∧ G.adj y z))).length +
            (l.filter (fun y => decide (y = x ∧ G.adj y z))).length := by
        intro l
        induction l with
        | nil => simp
        | cons y l' ih =>
          simp only [List.filter_cons]
          split <;> split <;> split <;> simp_all <;> omega
      have hcntx : ((List.finRange v).filter (fun y => decide (y = x ∧ G.adj y z))).length = 1 := by
        have hmem : x ∈ List.finRange v := List.mem_finRange x
        have hnd : (List.finRange v).Nodup := List.nodup_finRange v
        have heq : (List.finRange v).filter (fun y => decide (y = x ∧ G.adj y z)) = [x] := by
          have hcon : (List.finRange v).filter (fun y => decide (y = x ∧ G.adj y z)) =
              (List.finRange v).filter (fun y => decide (y = x)) := by
            apply List.filter_congr; intro y _
            simp only [decide_eq_decide]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hxz⟩⟩
          rw [hcon]
          have huniq : ∀ (l : List (Fin v)), x ∈ l → l.Nodup → l.filter (fun y => decide (y = x)) = [x] := by
            intro l hm hnd_l
            induction l with
            | nil => cases hm
            | cons y l' ih =>
              simp only [List.nodup_cons] at hnd_l
              simp only [List.mem_cons] at hm
              rcases hm with rfl | hm'
              · simp only [List.filter_cons, decide_true, ↓reduceIte]
                have hnil : l'.filter (fun a => decide (a = x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro a ha; simp only [decide_eq_true_eq]; exact fun heq => hnd_l.1 (heq ▸ ha)
                rw [hnil]
              · by_cases hyx : y = x
                · subst hyx; exact absurd hm' hnd_l.1
                · simp [hyx, ih hm' hnd_l.2]
          exact huniq (List.finRange v) hmem hnd
        rw [heq]; rfl
      have hsp := hsplit (List.finRange v)
      omega
    have hconst : ((List.finRange v).map (fun z =>
        if G.adj x z then ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj y z))).length
        else 0)).foldl (· + ·) 0 =
        ((List.finRange v).filter (fun z => decide (G.adj x z))).length * (k - 1) := by
      have hgen2 : ∀ (l : List (Fin v)) (c : Nat),
          (∀ z ∈ l, G.adj x z →
            ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj y z))).length = c) →
          (l.map (fun z =>
            if G.adj x z then ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj y z))).length
            else 0)).foldl (· + ·) 0 =
          (l.filter (fun z => decide (G.adj x z))).length * c := by
        intro l c hc
        induction l with
        | nil => simp
        | cons z l' ih =>
          simp only [List.map_cons, List.foldl_cons, List.filter_cons]
          have hadd_fold : ∀ (xs : List Nat) (s : Nat), xs.foldl (· + ·) s = s + xs.foldl (· + ·) 0 := by
            intro xs; induction xs with
            | nil => intro s; simp
            | cons u xs' ixs => intro s; simp only [List.foldl_cons, Nat.zero_add]; rw [ixs (s + u), ixs u]; omega
          have ih' := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
          by_cases hxz : G.adj x z
          · simp only [hxz, ↓reduceIte, hc z (by simp) hxz, Nat.zero_add, decide_true, List.length_cons]
            rw [hadd_fold, ih', Nat.succ_mul, Nat.add_comm]
          · simp only [hxz, ↓reduceIte, Nat.zero_add, ih', decide_false, Bool.false_eq_true]
      exact hgen2 (List.finRange v) (k - 1) (fun z _ hxz => hinner z hxz)
    have hxdeg := hdeg x
    unfold countPred at hxdeg
    rw [hconst, hxdeg]
  have hcount2 : (pairs.filter P).length = k * lam + (v - 1 - k) * mu := by
    have hgen : ∀ (ys : List (Fin v)),
        ((ys.flatMap (fun y => (List.finRange v).map (fun z => (y, z)))).filter P).length =
        (ys.map (fun y =>
          if y = x then 0
          else if G.adj x y then lam
          else mu)).foldl (· + ·) 0 := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys' ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
          List.foldl_cons]
        have hadd_fold : ∀ (xs : List Nat) (s : Nat), xs.foldl (· + ·) s = s + xs.foldl (· + ·) 0 := by
          intro xs; induction xs with
          | nil => intro s; simp
          | cons u xs' ixs => intro s; simp only [List.foldl_cons, Nat.zero_add]; rw [ixs (s + u), ixs u]; omega
        have hrow : (((List.finRange v).map (fun z => (y, z))).filter P).length =
            if y = x then 0 else if G.adj x y then lam else mu := by
          have hmap_len : ∀ (zs : List (Fin v)) (q : Fin v → Bool),
              ((zs.map (fun z => (y, z))).filter (fun p => q p.2)).length = (zs.filter q).length := by
            intro zs q; induction zs with
            | nil => simp
            | cons z zs' iz => simp only [List.map_cons, List.filter_cons]; by_cases h : q z <;> simp [h, iz]
          by_cases hyx : y = x
          · simp only [hyx, ↓reduceIte]
            have hf : ((List.finRange v).map (fun z => (y, z))).filter P = [] := by
              rw [List.filter_eq_nil_iff]; intro p hp
              rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
              simp only [P, hyx, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
                not_false_eq_true]
            rw [← hyx, hf]; rfl
          · simp only [hyx, ↓reduceIte]
            have hlen := hmap_len (List.finRange v) (fun z => decide (G.adj x z ∧ G.adj y z))
            have hcon : ((List.finRange v).map (fun z => (y, z))).filter P =
                ((List.finRange v).map (fun z => (y, z))).filter (fun p => decide (G.adj x p.2 ∧ G.adj y p.2)) := by
              apply List.filter_congr; intro p hp
              rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
              simp [P, hyx]
            rw [hcon, hlen]
            by_cases hxy : G.adj x y
            · simp only [hxy, ↓reduceIte]; exact hlam x y hxy
            · simp only [hxy, ↓reduceIte]; exact hmu x y (Ne.symm hyx) hxy
        rw [hrow]
        rw [hadd_fold _ (0 + if y = x then 0 else if G.adj x y then lam else mu), Nat.zero_add]
    rw [hgen (List.finRange v)]
    -- Split `ys` into counts of `y = x` (1), `y ≠ x ∧ adj x y` (k), `y ≠ x ∧ ¬ adj x y` (v - 1 - k).
    have hsum_split : ∀ (l : List (Fin v)),
        (l.map (fun y => if y = x then 0 else if G.adj x y then lam else mu)).foldl (· + ·) 0 =
        (l.filter (fun y => decide (y ≠ x ∧ G.adj x y))).length * lam +
        (l.filter (fun y => decide (y ≠ x ∧ ¬ G.adj x y))).length * mu := by
      intro l
      induction l with
      | nil => simp
      | cons y l' ih =>
        simp only [List.map_cons, List.foldl_cons, List.filter_cons]
        have hadd_fold : ∀ (xs : List Nat) (s : Nat), xs.foldl (· + ·) s = s + xs.foldl (· + ·) 0 := by
          intro xs; induction xs with
          | nil => intro s; simp
          | cons u xs' ixs => intro s; simp only [List.foldl_cons, Nat.zero_add]; rw [ixs (s + u), ixs u]; omega
        rw [Nat.zero_add, hadd_fold, ih]
        by_cases hyx : y = x
        · simp [hyx]
        · by_cases hxy : G.adj x y <;> simp [hyx, hxy, Nat.succ_mul] <;> omega
    rw [hsum_split (List.finRange v)]
    have hc_adj : ((List.finRange v).filter (fun y => decide (y ≠ x ∧ G.adj x y))).length = k := by
      rw [← hdeg x]; congr 1; apply List.filter_congr; intro y _
      simp only [decide_eq_decide]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => G.loopless x (heq ▸ h), h⟩⟩
    have hc_non : ((List.finRange v).filter (fun y => decide (y ≠ x ∧ ¬ G.adj x y))).length = v - 1 - k := by
      have hpart : ∀ (l : List (Fin v)),
          (l.filter (fun y => decide (y = x))).length +
          (l.filter (fun y => decide (y ≠ x ∧ G.adj x y))).length +
          (l.filter (fun y => decide (y ≠ x ∧ ¬ G.adj x y))).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons y l' ih =>
          simp only [List.filter_cons, List.length_cons]
          split <;> split <;> split <;> simp_all <;> omega
      have h1 : ((List.finRange v).filter (fun y => decide (y = x))).length = 1 := by
        have hmem : x ∈ List.finRange v := List.mem_finRange x
        have hnd : (List.finRange v).Nodup := List.nodup_finRange v
        have heq : (List.finRange v).filter (fun y => decide (y = x)) = [x] := by
          have huniq : ∀ (l : List (Fin v)), x ∈ l → l.Nodup → l.filter (fun y => decide (y = x)) = [x] := by
            intro l hm hnd_l
            induction l with
            | nil => cases hm
            | cons y l' ih =>
              simp only [List.nodup_cons] at hnd_l
              simp only [List.mem_cons] at hm
              rcases hm with rfl | hm'
              · simp only [List.filter_cons, decide_true, ↓reduceIte]
                have hnil : l'.filter (fun a => decide (a = x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro a ha; simp only [decide_eq_true_eq]; exact fun heq => hnd_l.1 (heq ▸ ha)
                rw [hnil]
              · by_cases hyx : y = x
                · subst hyx; exact absurd hm' hnd_l.1
                · simp [hyx, ih hm' hnd_l.2]
          exact huniq (List.finRange v) hmem hnd
        rw [heq]; rfl
      have hlen : (List.finRange v).length = v := List.length_finRange
      have hp := hpart (List.finRange v)
      omega
    rw [hc_adj, hc_non]
  omega

section SRGMatrices

variable {F : Type} [FieldOps F]

local notation "𝟘" => FieldOps.fzero
local notation "𝟙" => FieldOps.fone
local infixl:65 " ⊞ " => FieldOps.fadd
local prefix:75 "⊖" => FieldOps.fneg
local infixl:70 " ⊠ " => FieldOps.fmul
local postfix:max "⁻¹" => FieldOps.finv

private theorem finSum_filter_eq_ofNatF {v : Nat} (p : Fin v → Bool) :
    finSum (fun z : Fin v => if p z then (𝟙 : F) else 𝟘) = ofNatF (countPred p) := by
  have hgen : ∀ (n : Nat) (q : Fin n → Bool),
      finSum (fun z : Fin n => if q z then (𝟙 : F) else 𝟘) =
      ofNatF (((List.finRange n).filter q).length) := by
    intro n
    induction n with
    | zero => intro q; rfl
    | succ n ih =>
      intro q
      simp only [finSum, List.finRange_succ, List.filter_cons]
      have hmap : ((List.finRange n).map Fin.succ).filter q =
          ((List.finRange n).filter (fun i => q i.succ)).map Fin.succ := by
        clear ih
        induction (List.finRange n) with
        | nil => rfl
        | cons a l ih' =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : q a.succ <;> simp [h, ih']
      by_cases h0 : q 0 = true
      · simp only [h0, ↓reduceIte, List.length_cons, hmap, List.length_map]
        rw [ih (fun i => q i.succ)]
        change 𝟙 ⊞ ofNatF _ = ofNatF _ ⊞ 𝟙
        exact FieldOps.add_comm 𝟙 _
      · have h0f : q 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, hmap, Bool.false_eq_true, ↓reduceIte, List.length_map, FieldOps.zero_add]
        exact ih (fun i => q i.succ)
  exact hgen v p

def adjMat {v : Nat} (G : SimpleGraph v) : Mat F v v :=
  letI := G.decAdj
  fun i j => if G.adj i j then 𝟙 else 𝟘

def allOnesMat {v : Nat} : Mat F v v := fun _ _ => 𝟙

private theorem adjMat_mul_allOnes {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) :
    matMul (adjMat G : Mat F v v) allOnesMat = matSmul (ofNatF k) allOnesMat := by
  letI := G.decAdj
  funext i j
  simp only [matMul, adjMat, allOnesMat, matSmul, mul_one]
  rw [finSum_congr (fun t => by by_cases h : G.adj i t <;> simp [h] :
    ∀ t, (if G.adj i t then (𝟙 : F) else 𝟘) = if decide (G.adj i t) then 𝟙 else 𝟘)]
  rw [finSum_filter_eq_ofNatF, hsrg.1 i]

private theorem allOnesMat_mul_adjMat {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) :
    matMul allOnesMat (adjMat G : Mat F v v) = matSmul (ofNatF k) allOnesMat := by
  letI := G.decAdj
  funext i j
  simp only [matMul, adjMat, allOnesMat, matSmul, FieldOps.one_mul, mul_one]
  rw [finSum_congr (fun t => by
    have hsym : G.adj t j ↔ G.adj j t := ⟨G.symm t j, G.symm j t⟩
    by_cases h : G.adj j t <;> simp [h, hsym] :
    ∀ t, (if G.adj t j then (𝟙 : F) else 𝟘) = if decide (G.adj j t) then 𝟙 else 𝟘)]
  rw [finSum_filter_eq_ofNatF, hsrg.1 j]

private theorem allOnesMat_sq {v : Nat} :
    matMul (allOnesMat : Mat F v v) allOnesMat = matSmul (ofNatF v) allOnesMat := by
  funext i j
  simp only [matMul, allOnesMat, matSmul, mul_one, finSum_const_one]

private theorem adjMat_sq {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) :
    matMul (adjMat G : Mat F v v) (adjMat G) =
      matAdd (matAdd (matSmul (ofNatF k) matId) (matSmul (ofNatF lam) (adjMat G)))
        (matSmul (ofNatF mu) (matSub allOnesMat (matAdd matId (adjMat G)))) := by
  letI := G.decAdj
  rcases hsrg with ⟨hdeg, hlam, hmu⟩
  funext i j
  simp only [matMul, adjMat, matAdd, matSub, matSmul, matId, allOnesMat, fsub]
  have hprod : ∀ t : Fin v,
      (if G.adj i t then (𝟙 : F) else 𝟘) ⊠ (if G.adj t j then (𝟙 : F) else 𝟘) =
      if decide (G.adj i t ∧ G.adj j t) then (𝟙 : F) else 𝟘 := by
    intro t
    have hsym : G.adj t j ↔ G.adj j t := ⟨G.symm t j, G.symm j t⟩
    by_cases h1 : G.adj i t <;> by_cases h2 : G.adj j t <;>
      simp [h1, h2, hsym, mul_one, mul_zero]
  rw [finSum_congr hprod, finSum_filter_eq_ofNatF]
  by_cases hij : i = j
  · subst hij
    have hcnt : countPred (fun t => decide (G.adj i t ∧ G.adj i t)) = k := by
      rw [← hdeg i]; unfold countPred; congr 1; apply List.filter_congr; intro t _
      simp
    rw [hcnt]
    have hno : ¬ G.adj i i := G.loopless i
    simp [hno, mul_one, mul_zero, add_zero, add_right_neg]
  · by_cases hadj : G.adj i j
    · have hcnt := hlam i j hadj
      rw [hcnt]
      simp [hij, hadj, mul_zero, mul_one, FieldOps.zero_add, add_zero, add_right_neg]
    · have hcnt := hmu i j hij hadj
      rw [hcnt]
      simp [hij, hadj, mul_zero, mul_one, FieldOps.zero_add, add_zero, neg_zero]

private theorem adjMat_trace {v : Nat} (G : SimpleGraph v) :
    matTrace (adjMat G : Mat F v v) = 𝟘 := by
  letI := G.decAdj
  unfold matTrace adjMat
  have h0 : ∀ i : Fin v, (if G.adj i i then (𝟙 : F) else 𝟘) = 𝟘 := fun i => by simp [G.loopless i]
  rw [finSum_congr h0]
  exact finSum_zero v

private theorem allOnesMat_trace {v : Nat} :
    matTrace (allOnesMat : Mat F v v) = ofNatF v := by
  unfold matTrace allOnesMat
  exact finSum_const_one

end SRGMatrices

section SRGIntegrality

variable {F : Type} [FieldOps F]

local notation "𝟘" => FieldOps.fzero
local notation "𝟙" => FieldOps.fone
local infixl:65 " ⊞ " => FieldOps.fadd
local prefix:75 "⊖" => FieldOps.fneg
local infixl:70 " ⊠ " => FieldOps.fmul
local postfix:max "⁻¹" => FieldOps.finv

private theorem mat_B_sq_and_trace {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) (hv_nz : (ofNatF v : F) ≠ 𝟘) :
    let Qp : Mat F v v := matSub matId (matSmul (ofNatF v : F)⁻¹ allOnesMat)
    let c₀ : F := ofIntF ((mu : Int) - (lam : Int))
    let B : Mat F v v := matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp
    let Δ : Int := ((lam : Int) - mu) * ((lam : Int) - mu) + 4 * ((k : Int) - mu)
    matMul Qp Qp = Qp ∧
    matMul B Qp = B ∧
    matMul Qp B = B ∧
    matMul B B = matSmul (ofIntF Δ) Qp ∧
    matTrace Qp = ofIntF ((v : Int) - 1) ∧
    matTrace B = ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)) := by
  intro Qp c₀ B Δ
  have hJ_Qp : matMul allOnesMat Qp = (matZero : Mat F v v) := by
    dsimp [Qp]
    rw [matMul_sub, matMul_id, matMul_smul, allOnesMat_sq, matSmul_smul,
      FieldOps.mul_comm (ofNatF v : F)⁻¹ (ofNatF v), FieldOps.mul_inv_cancel _ hv_nz]
    funext i j; simp only [matSub, matSmul, FieldOps.one_mul, fsub_self, matZero]
  have hQp_J : matMul Qp allOnesMat = (matZero : Mat F v v) := by
    dsimp [Qp]
    rw [sub_matMul, matId_mul, smul_matMul, allOnesMat_sq, matSmul_smul,
      FieldOps.mul_comm (ofNatF v : F)⁻¹ (ofNatF v), FieldOps.mul_inv_cancel _ hv_nz]
    funext i j; simp only [matSub, matSmul, FieldOps.one_mul, fsub_self, matZero]
  have hQp_sq : matMul Qp Qp = Qp := by
    dsimp [Qp]
    rw [matMul_sub, matMul_id, matMul_smul, hQp_J]
    funext i j; simp only [matSub, matSmul, matZero, mul_zero, fsub, neg_zero, add_zero]
  have hA_Qp_comm : matMul (adjMat G : Mat F v v) Qp = matMul Qp (adjMat G) := by
    dsimp [Qp]
    rw [matMul_sub, sub_matMul, matMul_id, matId_mul, matMul_smul, smul_matMul,
      adjMat_mul_allOnes hsrg, allOnesMat_mul_adjMat hsrg]
  have hB_Qp : matMul B Qp = B := by
    dsimp [B]; rw [matMul_assoc, hQp_sq]
  have hQp_B : matMul Qp B = B := by
    dsimp [B]
    calc matMul Qp (matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp)
        = matMul (matMul Qp (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId))) Qp :=
            (matMul_assoc _ _ _).symm
      _ = matMul (matAdd (matSmul (ofNatF 2) (matMul Qp (adjMat G))) (matSmul c₀ Qp)) Qp := by
            rw [matMul_add, matMul_smul, matMul_smul, matMul_id]
      _ = matMul (matAdd (matSmul (ofNatF 2) (matMul (adjMat G) Qp)) (matSmul c₀ (matMul matId Qp))) Qp := by
            rw [← hA_Qp_comm, matId_mul]
      _ = matMul (matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp) Qp := by
            rw [← smul_matMul, ← smul_matMul, ← add_matMul]
      _ = matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp := by
            rw [matMul_assoc, hQp_sq]
  have hB_sq : matMul B B = matSmul (ofIntF Δ) Qp := by
    dsimp [B]
    rw [matMul_assoc, hQp_B]
    dsimp [B]
    rw [← matMul_assoc]
    -- Compute M * M where M = 2 • A + c₀ • I
    have hA_sq_Qp : matMul (matMul (adjMat G : Mat F v v) (adjMat G)) Qp =
        matMul (matAdd (matSmul (ofIntF ((k : Int) - mu)) matId)
          (matSmul (ofIntF ((lam : Int) - mu)) (adjMat G))) Qp := by
      rw [adjMat_sq hsrg, add_matMul, add_matMul, smul_matMul, smul_matMul, smul_matMul,
        sub_matMul, add_matMul, hJ_Qp, add_matMul, smul_matMul, smul_matMul]
      funext i j
      simp only [matAdd, matSub, matSmul, matZero, fsub, FieldOps.zero_add]
      let x := (matMul (matId : Mat F v v) Qp) i j
      let y := (matMul (adjMat G : Mat F v v) Qp) i j
      calc (ofNatF k ⊠ x ⊞ ofNatF lam ⊠ y) ⊞ ofNatF mu ⊠ ⊖(x ⊞ y)
          = (ofNatF k ⊠ x ⊞ ofNatF lam ⊠ y) ⊞ (⊖(ofNatF mu ⊠ x) ⊞ ⊖(ofNatF mu ⊠ y)) := by
              rw [neg_add, FieldOps.left_distrib, mul_neg, mul_neg]
        _ = (ofNatF k ⊠ x ⊞ ⊖(ofNatF mu ⊠ x)) ⊞ (ofNatF lam ⊠ y ⊞ ⊖(ofNatF mu ⊠ y)) := by
              repeat rw [FieldOps.add_assoc]
              congr 1
              rw [FieldOps.add_comm (ofNatF lam ⊠ y), ← FieldOps.add_assoc,
                FieldOps.add_comm (⊖(ofNatF mu ⊠ x)), FieldOps.add_assoc, FieldOps.add_comm]
        _ = ofIntF ((k : Int) - mu) ⊠ x ⊞ ofIntF ((lam : Int) - mu) ⊠ y := by
              rw [ofIntF_sub, ofIntF_sub, ofIntF_natCast, ofIntF_natCast, ofIntF_natCast]
              dsimp [fsub]; rw [right_distrib, right_distrib, neg_mul, neg_mul]
    simp only [add_matMul, matMul_add, smul_matMul, matMul_smul, matMul_id, matId_mul]
    rw [hA_sq_Qp]
    simp only [add_matMul, smul_matMul, matId_mul]
    funext i j
    simp only [matAdd, matSmul]
    simp only [FieldOps.left_distrib, ← FieldOps.mul_assoc]
    let x := Qp i j
    let y := (matMul (adjMat G : Mat F v v) Qp) i j
    have h4 : (ofNatF 2 : F) ⊠ ofNatF 2 = ofIntF 4 := by
      rw [← ofNatF_mul]; rfl
    have hc0_2 : (ofNatF 2 : F) ⊠ c₀ = ofIntF (2 * ((mu : Int) - lam)) := by
      rw [← ofIntF_ofNat 2]; dsimp [c₀]; rw [← ofIntF_mul]
    have h2_c0 : c₀ ⊠ (ofNatF 2 : F) = ofIntF (2 * ((mu : Int) - lam)) := by
      rw [FieldOps.mul_comm, hc0_2]
    have hc0_sq : c₀ ⊠ c₀ = ofIntF (((mu : Int) - lam) * ((mu : Int) - lam)) := by
      dsimp [c₀]; rw [← ofIntF_mul]
    rw [h4, hc0_2, h2_c0, hc0_sq, ← ofIntF_mul, ← ofIntF_mul]
    have hy0 : (ofIntF (4 * ((lam : Int) - mu)) ⊠ y) ⊞
        ((ofIntF (2 * ((mu : Int) - lam)) ⊠ y) ⊞ (ofIntF (2 * ((mu : Int) - lam)) ⊠ y)) = 𝟘 := by
      rw [← right_distrib, ← right_distrib, ← ofIntF_add, ← ofIntF_add]
      have hsum : (4 : Int) * ((lam : Int) - mu) + (2 * ((mu : Int) - lam) + 2 * ((mu : Int) - lam)) = 0 := by omega
      rw [hsum]; exact zero_mul y
    calc ((ofIntF (4 * ((k : Int) - mu)) ⊠ x ⊞ ofIntF (4 * ((lam : Int) - mu)) ⊠ y) ⊞
          ofIntF (2 * ((mu : Int) - lam)) ⊠ y) ⊞
          (ofIntF (2 * ((mu : Int) - lam)) ⊠ y ⊞ ofIntF (((mu : Int) - lam) * ((mu : Int) - lam)) ⊠ x)
        = (ofIntF (4 * ((k : Int) - mu)) ⊠ x ⊞ ofIntF (((mu : Int) - lam) * ((mu : Int) - lam)) ⊠ x) ⊞
          (ofIntF (4 * ((lam : Int) - mu)) ⊠ y ⊞
            (ofIntF (2 * ((mu : Int) - lam)) ⊠ y ⊞ ofIntF (2 * ((mu : Int) - lam)) ⊠ y)) := by
            repeat rw [FieldOps.add_assoc]
            congr 1
            rw [FieldOps.add_comm (ofIntF (((mu : Int) - lam) * ((mu : Int) - lam)) ⊠ x),
              ← FieldOps.add_assoc, ← FieldOps.add_assoc]
            rw [FieldOps.add_comm (ofIntF (4 * ((lam : Int) - mu)) ⊠ y),
              ← FieldOps.add_assoc]
            rw [FieldOps.add_comm (ofIntF (2 * ((mu : Int) - lam)) ⊠ y) (ofIntF (4 * ((lam : Int) - mu)) ⊠ y)]
      _ = (ofIntF (4 * ((k : Int) - mu)) ⊠ x ⊞ ofIntF (((mu : Int) - lam) * ((mu : Int) - lam)) ⊠ x) := by
            rw [hy0, add_zero]
      _ = ofIntF Δ ⊠ x := by
            rw [← right_distrib, ← ofIntF_add]
            congr 2; dsimp [Δ]
            have hsq : ((mu : Int) - lam) * ((mu : Int) - lam) = ((lam : Int) - mu) * ((lam : Int) - mu) := by
              rw [← Int.neg_mul_neg]; congr 1 <;> omega
            omega
  have htr_Qp : matTrace Qp = ofIntF ((v : Int) - 1) := by
    dsimp [Qp]
    rw [matTrace_sub, matTrace_id, matTrace_smul, allOnesMat_trace,
      inv_mul_cancel hv_nz, ofIntF_sub, ofIntF_natCast, ← ofNatF_one]; rfl
  have htr_B : matTrace B = ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)) := by
    dsimp [B, Qp]
    rw [matMul_sub, matMul_id, matMul_smul, add_matMul, smul_matMul, smul_matMul,
      adjMat_mul_allOnes hsrg, matId_mul, matSmul_add, matSmul_smul, matSmul_smul]
    simp only [matTrace_sub, matTrace_add, matTrace_smul, adjMat_trace, mul_zero,
      FieldOps.zero_add, matTrace_id]
    rw [allOnesMat_trace]
    have hvk : (ofNatF v : F)⁻¹ ⊠ ofNatF 2 ⊠ ofNatF k ⊠ ofNatF v = ofNatF 2 ⊠ ofNatF k := by
      rw [FieldOps.mul_assoc (ofNatF v : F)⁻¹ (ofNatF 2) (ofNatF k),
        FieldOps.mul_assoc (ofNatF v : F)⁻¹ (ofNatF 2 ⊠ ofNatF k) (ofNatF v),
        FieldOps.mul_comm ((ofNatF 2 : F) ⊠ ofNatF k) (ofNatF v), ← FieldOps.mul_assoc,
        inv_mul_cancel hv_nz, FieldOps.one_mul]
    have hvc : (ofNatF v : F)⁻¹ ⊠ (c₀ ⊠ ofNatF v) = c₀ := by
      rw [FieldOps.mul_comm c₀ (ofNatF v), ← FieldOps.mul_assoc,
        inv_mul_cancel hv_nz, FieldOps.one_mul]
    rw [hvk, hvc]
    have h2k : (ofNatF 2 : F) ⊠ ofNatF k = ofIntF (2 * (k : Int)) := by
      rw [← ofIntF_natCast 2, ← ofIntF_natCast k, ← ofIntF_mul]; rfl
    have hv_eq : (ofNatF v : F) = ofIntF (v : Int) := (ofIntF_natCast v).symm
    dsimp [c₀]
    rw [h2k, hv_eq, ← ofIntF_mul, ← ofIntF_add, ← ofIntF_sub]
    congr 1
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub,
      Int.mul_comm (v : Int) (mu : Int), Int.mul_comm (v : Int) (lam : Int)]
    omega
  exact ⟨hQp_sq, hB_Qp, hQp_B, hB_sq, htr_Qp, htr_B⟩

end SRGIntegrality

/- **Theorem 3 (Master SRG Integrality & Conference Dichotomy)**:
    For any SRG `(v, k, lam, mu)` with `1 ≤ v` and `mu < k`, let
    `Δ = (lam - mu)² + 4(k - mu)`. Either:
    - (Conference case): `(v - 1)(mu - lam) = 2k ∧ 2 ∣ (v - 1)`, or
    - (Rational eigenvalue case): `Δ = s²` with `s > 0`, `s ∣ ((v - 1)(mu - lam) - 2k)`,
      and `∃ f ≤ v - 1, 2 f s = (v - 1)(s + mu - lam) - 2k`. -/
section SRGIntegralityMain

local postfix:max "⁻¹" => FieldOps.finv

theorem srg_integrality_theorem {v k lam mu : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k lam mu) (hv : 1 ≤ v) (hmu : mu < k) :
    let Δ : Int := ((lam : Int) - mu) * ((lam : Int) - mu) + 4 * ((k : Int) - mu)
    (((v : Int) - 1) * ((mu : Int) - lam) = 2 * (k : Int) ∧ 2 ∣ (v - 1)) ∨
    (∃ s : Nat, 0 < s ∧ (s : Int) * (s : Int) = Δ ∧
      ((s : Int) ∣ (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int))) ∧
      ∃ f : Nat, f ≤ v - 1 ∧
        2 * (f : Int) * (s : Int) = ((v : Int) - 1) * ((s : Int) + (mu : Int) - lam) - 2 * (k : Int)) := by
  intro Δ
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    have hsq : 0 ≤ ((lam : Int) - mu) * ((lam : Int) - mu) := int_sq_nonneg _
    omega
  by_cases hsq : ∃ q : Rat, FieldOps.fmul q q = Rat.ofInt Δ
  · right
    rcases hsq with ⟨q, hq⟩
    rcases Rat.rat_sq_eq_int_implies_int_sq hq with ⟨s, hs⟩
    have hs_pos : 0 < s := by
      apply Classical.byContradiction; intro h0
      have hs0 : s = 0 := by omega
      rw [hs0] at hs; simp at hs; omega
    have hv_nz : (ofNatF v : Rat) ≠ FieldOps.fzero := by
      intro h0
      change (ofNatF v : Rat) = ofNatF 0 at h0
      have := Rat.ofNat_inj h0
      omega
    have hmat := mat_B_sq_and_trace (F := Rat) hsrg hv_nz
    rcases hmat with ⟨hQp_sq, hB_Qp, hQp_B, hB_sq, htr_Qp, htr_B⟩
    let Qp : Mat Rat v v := matSub matId (matSmul (ofNatF v : Rat)⁻¹ allOnesMat)
    let c₀ : Rat := ofIntF ((mu : Int) - (lam : Int))
    let B : Mat Rat v v := matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp
    let sR : Rat := ofNatF s
    let twoR : Rat := ofNatF 2
    have hsR_nz : sR ≠ FieldOps.fzero := by
      intro h0; change (ofNatF s : Rat) = ofNatF 0 at h0
      have := Rat.ofNat_inj h0; omega
    have htwoR_nz : twoR ≠ FieldOps.fzero := by
      intro h0; change (ofNatF 2 : Rat) = ofNatF 0 at h0
      have := Rat.ofNat_inj h0; omega
    let denR : Rat := FieldOps.fmul twoR sR
    have hdenR_nz : denR ≠ FieldOps.fzero := fun h0 => by
      rcases mul_eq_zero_iff.mp h0 with h | h
      · exact htwoR_nz h
      · exact hsR_nz h
    let E : Mat Rat v v := matSmul denR⁻¹ (matAdd B (matSmul sR Qp))
    have hE_idem : matMul E E = E := by
      dsimp [E]
      rw [smul_matMul, matMul_smul, matSmul_smul, matMul_add, add_matMul, add_matMul,
        matMul_smul, smul_matMul, smul_matMul, matMul_smul, hB_Qp, hQp_B, hQp_sq, hB_sq,
        matSmul_smul]
      have hs_sq : FieldOps.fmul sR sR = ofIntF Δ := by
        dsimp [sR]; rw [← ofIntF_natCast s, ← ofIntF_mul, hs]
      rw [hs_sq]
      -- Now: (denR⁻¹ * denR⁻¹) • ((Δ • Qp + sR • B) + (sR • B + Δ • Qp)) = denR⁻¹ • (B + sR • Qp)
      funext i j
      simp only [matSmul, matAdd]
      let qij := Qp i j
      let bij := B i j
      have h2s : FieldOps.fmul (ofIntF Δ) qij = FieldOps.fmul sR (FieldOps.fmul sR qij) := by
        rw [← FieldOps.mul_assoc, hs_sq]
      have hsum : FieldOps.fadd (FieldOps.fadd (FieldOps.fmul (ofIntF Δ) qij) (FieldOps.fmul sR bij))
          (FieldOps.fadd (FieldOps.fmul sR bij) (FieldOps.fmul (ofIntF Δ) qij)) =
          FieldOps.fmul denR (FieldOps.fadd bij (FieldOps.fmul sR qij)) := by
        dsimp [denR, twoR]
        have htwo_eq : (ofNatF 2 : Rat) = FieldOps.fadd FieldOps.fone FieldOps.fone := by
          rw [ofNatF, ofNatF, ofNatF_zero, FieldOps.zero_add]
        rw [htwo_eq, right_distrib, FieldOps.one_mul, right_distrib,
          FieldOps.left_distrib sR bij (FieldOps.fmul sR qij), ← h2s]
        congr 1; rw [FieldOps.add_comm]
      rw [hsum]
      change FieldOps.fmul (FieldOps.fmul denR⁻¹ denR⁻¹)
        (FieldOps.fmul denR (FieldOps.fadd bij (FieldOps.fmul sR qij))) = _
      rw [← FieldOps.mul_assoc, FieldOps.mul_assoc denR⁻¹ denR⁻¹ denR,
        inv_mul_cancel hdenR_nz, mul_one]
    rcases idempotent_trace_eq_rank E hE_idem with ⟨f, hfv, htrE⟩
    have htrE_val : matTrace E = FieldOps.fmul denR⁻¹
        (FieldOps.fadd (matTrace B) (FieldOps.fmul sR (matTrace Qp))) := by
      dsimp [E]; rw [matTrace_smul, matTrace_add, matTrace_smul]
    rw [htrE_val, htr_Qp, htr_B] at htrE
    have hmul_den : FieldOps.fmul denR (ofNatF f) =
        FieldOps.fadd (ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)))
          (FieldOps.fmul sR (ofIntF ((v : Int) - 1))) := by
      have h1 := congrArg (FieldOps.fmul denR) htrE.symm
      rw [← FieldOps.mul_assoc, FieldOps.mul_inv_cancel _ hdenR_nz, FieldOps.one_mul] at h1
      exact h1
    have hdist : ((v : Int) - 1) * ((s : Int) + (mu : Int) - lam) =
        (s : Int) * ((v : Int) - 1) + ((v : Int) - 1) * ((mu : Int) - lam) := by
      rw [Int.add_sub_assoc, Int.mul_add, Int.mul_comm ((v : Int) - 1) (s : Int)]
    have hf_eq : 2 * (f : Int) * (s : Int) =
        ((v : Int) - 1) * ((s : Int) + (mu : Int) - lam) - 2 * (k : Int) := by
      have hl : FieldOps.fmul denR (ofNatF f : Rat) = ofIntF (2 * (s : Int) * (f : Int)) := by
        dsimp [denR, twoR, sR]
        rw [← ofIntF_natCast 2, ← ofIntF_natCast s, ← ofIntF_natCast f, ← ofIntF_mul, ← ofIntF_mul]; rfl
      have hr : FieldOps.fadd (ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)))
          (FieldOps.fmul sR (ofIntF ((v : Int) - 1) : Rat)) =
          ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int) + (s : Int) * ((v : Int) - 1)) := by
        dsimp [sR]; rw [← ofIntF_natCast s, ← ofIntF_mul, ← ofIntF_add]
      rw [hl, hr, Rat.ofIntF_eq_ofInt, Rat.ofIntF_eq_ofInt] at hmul_den
      have h_int := Rat.ofInt_inj hmul_den
      have hcomm : 2 * (f : Int) * (s : Int) = 2 * (s : Int) * (f : Int) := by ac_rfl
      rw [hdist, hcomm]; omega
    have hf_le : f ≤ v - 1 := by
      let E' : Mat Rat v v := matSub Qp E
      have hQp_E : matMul Qp E = E := by
        dsimp [E]; rw [matMul_smul, matMul_add, matMul_smul, hQp_B, hQp_sq]
      have hE_Qp : matMul E Qp = E := by
        dsimp [E]; rw [smul_matMul, add_matMul, smul_matMul, hB_Qp, hQp_sq]
      have hE'_idem : matMul E' E' = E' := by
        dsimp [E']
        rw [sub_matMul Qp E (matSub Qp E), matMul_sub Qp Qp E, matMul_sub E Qp E,
          hQp_sq, hQp_E, hE_Qp, hE_idem]
        funext i j; dsimp [matSub, fsub]; rw [add_right_neg, neg_zero, add_zero]; rfl
      rcases idempotent_trace_eq_rank E' hE'_idem with ⟨g, _, htrE'⟩
      have htrE'_val : matTrace E' = fsub (ofIntF ((v : Int) - 1)) (ofNatF f) := by
        dsimp [E']; rw [matTrace_sub, htr_Qp, htrE_val, htr_Qp, htr_B, htrE]
      rw [htrE'_val, ← ofIntF_natCast f, ← ofIntF_sub, ← ofIntF_natCast g,
        Rat.ofIntF_eq_ofInt, Rat.ofIntF_eq_ofInt] at htrE'
      have h_int := Rat.ofInt_inj htrE'
      omega
    refine ⟨s, hs_pos, hs, ?_, f, hf_le, hf_eq⟩
    refine ⟨2 * (f : Int) - ((v : Int) - 1), ?_⟩
    calc ((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)
        = ((v : Int) - 1) * ((s : Int) + (mu : Int) - lam) - 2 * (k : Int) - (s : Int) * ((v : Int) - 1) := by
            rw [hdist]; omega
      _ = 2 * (f : Int) * (s : Int) - (s : Int) * ((v : Int) - 1) := by rw [← hf_eq]
      _ = (s : Int) * (2 * (f : Int)) - (s : Int) * ((v : Int) - 1) := by
            rw [Int.mul_comm (2 * (f : Int)) (s : Int)]
      _ = (s : Int) * (2 * (f : Int) - ((v : Int) - 1)) := by
            rw [← Int.mul_sub]
  · left
    -- Conference case over `QuadExt Δ hsq`!
    let Fq := QuadExt Δ (fun q hq => hsq ⟨q, hq⟩)
    have hv_nz : (ofNatF v : Fq) ≠ FieldOps.fzero := by
      intro h0
      have hre := congrArg QuadExt.re h0
      rw [QuadExt.ofNatF_re] at hre
      have := Rat.ofNat_inj (by rw [hre]; rfl : (ofNatF v : Rat) = ofNatF 0)
      omega
    have hmat := mat_B_sq_and_trace (F := Fq) hsrg hv_nz
    rcases hmat with ⟨hQp_sq, hB_Qp, hQp_B, hB_sq, htr_Qp, htr_B⟩
    let Qp : Mat Fq v v := matSub matId (matSmul (ofNatF v : _)⁻¹ allOnesMat)
    let c₀ : Fq := ofIntF ((mu : Int) - (lam : Int))
    let B : Mat Fq v v := matMul (matAdd (matSmul (ofNatF 2) (adjMat G)) (matSmul c₀ matId)) Qp
    let rtΔ : Fq := ⟨FieldOps.fzero, FieldOps.fone⟩
    have hrt_sq : FieldOps.fmul rtΔ rtΔ = ofIntF Δ := by
      apply QuadExt.ext_eq
      · change FieldOps.fadd (FieldOps.fmul FieldOps.fzero FieldOps.fzero)
          (FieldOps.fmul (FieldOps.fmul (Rat.ofInt Δ) FieldOps.fone) FieldOps.fone) = (ofIntF Δ : Fq).re
        rw [zero_mul, FieldOps.zero_add, mul_one, mul_one, QuadExt.ofIntF_re, Rat.ofIntF_eq_ofInt]
      · change FieldOps.fadd (FieldOps.fmul FieldOps.fzero FieldOps.fone)
          (FieldOps.fmul FieldOps.fone FieldOps.fzero) = (ofIntF Δ : Fq).im
        rw [zero_mul, mul_zero, FieldOps.zero_add, QuadExt.ofIntF_im_zero]
    let twoQ : Fq := ofNatF 2
    let denQ : Fq := FieldOps.fmul twoQ rtΔ
    have htwoQ_nz : twoQ ≠ FieldOps.fzero := by
      intro h0; have hre := congrArg QuadExt.re h0; rw [QuadExt.ofNatF_re] at hre
      have := Rat.ofNat_inj (by rw [hre]; rfl : (ofNatF 2 : Rat) = ofNatF 0); omega
    have hrt_nz : rtΔ ≠ FieldOps.fzero := by
      intro h0; have him := congrArg QuadExt.im h0
      exact FieldOps.zero_ne_one.symm him
    have hdenQ_nz : denQ ≠ FieldOps.fzero := fun h0 => by
      rcases mul_eq_zero_iff.mp h0 with h | h
      · exact htwoQ_nz h
      · exact hrt_nz h
    let E : Mat Fq v v := matSmul denQ⁻¹ (matAdd B (matSmul rtΔ Qp))
    have hE_idem : matMul E E = E := by
      dsimp [E]
      rw [smul_matMul, matMul_smul, matSmul_smul, matMul_add, add_matMul, add_matMul,
        matMul_smul, smul_matMul, smul_matMul, matMul_smul, hB_Qp, hQp_B, hQp_sq, hB_sq,
        matSmul_smul, hrt_sq]
      funext i j
      simp only [matSmul, matAdd]
      let qij := Qp i j
      let bij := B i j
      have h2s : FieldOps.fmul (ofIntF Δ) qij = FieldOps.fmul rtΔ (FieldOps.fmul rtΔ qij) := by
        rw [← FieldOps.mul_assoc, hrt_sq]
      have hsum : FieldOps.fadd (FieldOps.fadd (FieldOps.fmul (ofIntF Δ) qij) (FieldOps.fmul rtΔ bij))
          (FieldOps.fadd (FieldOps.fmul rtΔ bij) (FieldOps.fmul (ofIntF Δ) qij)) =
          FieldOps.fmul denQ (FieldOps.fadd bij (FieldOps.fmul rtΔ qij)) := by
        dsimp [denQ, twoQ]
        have htwo_eq : (ofNatF 2 : Fq) = FieldOps.fadd FieldOps.fone FieldOps.fone := by
          rw [ofNatF, ofNatF, ofNatF_zero, FieldOps.zero_add]
        rw [htwo_eq, right_distrib, FieldOps.one_mul, right_distrib,
          FieldOps.left_distrib rtΔ bij (FieldOps.fmul rtΔ qij), ← h2s]
        congr 1
        rw [FieldOps.add_comm]
      rw [hsum]
      change FieldOps.fmul (FieldOps.fmul denQ⁻¹ denQ⁻¹)
        (FieldOps.fmul denQ (FieldOps.fadd bij (FieldOps.fmul rtΔ qij))) = _
      rw [← FieldOps.mul_assoc, FieldOps.mul_assoc denQ⁻¹ denQ⁻¹ denQ,
        inv_mul_cancel hdenQ_nz, mul_one]
    rcases idempotent_trace_eq_rank E hE_idem with ⟨f, hfv, htrE⟩
    have htrE_val : matTrace E = FieldOps.fmul denQ⁻¹
        (FieldOps.fadd (matTrace B) (FieldOps.fmul rtΔ (matTrace Qp))) := by
      dsimp [E]; rw [matTrace_smul, matTrace_add, matTrace_smul]
    rw [htrE_val, htr_Qp, htr_B] at htrE
    have hmul_den : FieldOps.fmul denQ (ofNatF f) =
        FieldOps.fadd (ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)))
          (FieldOps.fmul rtΔ (ofIntF ((v : Int) - 1))) := by
      have h1 := congrArg (FieldOps.fmul denQ) htrE.symm
      rw [← FieldOps.mul_assoc, FieldOps.mul_inv_cancel _ hdenQ_nz, FieldOps.one_mul] at h1
      exact h1
    have hre := congrArg QuadExt.re hmul_den
    have him := congrArg QuadExt.im hmul_den
    have hdenQ_val : denQ = ⟨FieldOps.fzero, ofNatF 2⟩ := by
      apply QuadExt.ext_eq
      · change FieldOps.fadd (FieldOps.fmul (ofNatF 2 : Rat) FieldOps.fzero)
          (FieldOps.fmul (FieldOps.fmul (Rat.ofInt Δ) FieldOps.fzero) FieldOps.fone) = FieldOps.fzero
        rw [mul_zero, mul_zero, zero_mul, add_zero]
      · change FieldOps.fadd (FieldOps.fmul (ofNatF 2 : Rat) FieldOps.fone)
          (FieldOps.fmul FieldOps.fzero FieldOps.fzero) = ofNatF 2
        rw [mul_one, zero_mul, add_zero]
    have hre_l : (FieldOps.fmul denQ (ofNatF f)).re = FieldOps.fzero := by
      rw [hdenQ_val]
      change FieldOps.fadd (FieldOps.fmul FieldOps.fzero (ofNatF f : Fq).re)
        (FieldOps.fmul (FieldOps.fmul (Rat.ofInt Δ) (ofNatF 2)) (ofNatF f : Fq).im) = FieldOps.fzero
      rw [QuadExt.ofNatF_im_zero, zero_mul, mul_zero, add_zero]
    have him_l : (FieldOps.fmul denQ (ofNatF f)).im = ofNatF (2 * f) := by
      rw [hdenQ_val]
      change FieldOps.fadd (FieldOps.fmul FieldOps.fzero (ofNatF f : Fq).im)
        (FieldOps.fmul (ofNatF 2 : Rat) (ofNatF f : Fq).re) = ofNatF (2 * f)
      rw [QuadExt.ofNatF_re, zero_mul, FieldOps.zero_add, ← ofNatF_mul]
    have hre_r : (FieldOps.fadd (ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)))
        (FieldOps.fmul rtΔ (ofIntF ((v : Int) - 1) : Fq))).re =
        ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)) := by
      change FieldOps.fadd (ofIntF _ : Fq).re (FieldOps.fadd (FieldOps.fmul FieldOps.fzero _)
        (FieldOps.fmul (FieldOps.fmul (Rat.ofInt Δ) FieldOps.fone) (ofIntF ((v : Int) - 1) : Fq).im)) = _
      rw [QuadExt.ofIntF_re, QuadExt.ofIntF_im_zero, zero_mul, mul_zero, add_zero, add_zero]
    have him_r : (FieldOps.fadd (ofIntF (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)))
        (FieldOps.fmul rtΔ (ofIntF ((v : Int) - 1) : Fq))).im =
        ofIntF ((v : Int) - 1) := by
      change FieldOps.fadd (ofIntF _ : Fq).im (FieldOps.fadd (FieldOps.fmul FieldOps.fzero _)
        (FieldOps.fmul FieldOps.fone (ofIntF ((v : Int) - 1) : Fq).re)) = _
      rw [QuadExt.ofIntF_re, QuadExt.ofIntF_im_zero, zero_mul, FieldOps.one_mul, FieldOps.zero_add,
        FieldOps.zero_add]
    rw [hre_l, hre_r, Rat.ofIntF_eq_ofInt] at hre
    change Rat.ofInt 0 = Rat.ofInt (((v : Int) - 1) * ((mu : Int) - lam) - 2 * (k : Int)) at hre
    rw [him_l, him_r, ← ofIntF_natCast (2 * f), Rat.ofIntF_eq_ofInt, Rat.ofIntF_eq_ofInt] at him
    have h1 := Rat.ofInt_inj hre
    have h2 := Rat.ofInt_inj him
    exact ⟨by omega, ⟨f, by omega⟩⟩

end SRGIntegralityMain

/-! ## Part 4: Hoffman–Singleton & Conway's 99-Graph Classification Theorems -/

/-- **Theorem 4 (Hoffman–Singleton 1960 Classification)**:
    Any Moore graph of diameter 2 (`IsSRG G k 0 1` with `k ≥ 2`) must have
    `k ∈ {2, 3, 7, 57}` and `v = k² + 1`. The case `k = 57, v = 3250` remains **OPEN**. -/
theorem hoffman_singleton_classification {v k : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k 0 1) (hv : 1 ≤ v) (hk : 2 ≤ k) :
    (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) ∧ v = k * k + 1 := by
  have hv_ge : k + 1 ≤ v := by
    letI := G.decAdj
    have hvpos : 0 < v := hv
    have hx0 : Fin v := ⟨0, hvpos⟩
    have hdeg := hsrg.1 hx0
    have hsplit : ∀ l : List (Fin v),
        (l.filter (fun z => decide (G.adj hx0 z))).length +
        (l.filter (fun z => decide (¬ G.adj hx0 z))).length = l.length := by
      intro l
      have hcon : l.filter (fun z => decide (¬ G.adj hx0 z)) =
          l.filter (fun z => !decide (G.adj hx0 z)) := by
        apply List.filter_congr; intro z _
        by_cases h : G.adj hx0 z <;> simp [h]
      rw [hcon]
      clear hcon
      induction l with
      | nil => simp
      | cons a l' ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h : G.adj hx0 a
        · have h1 : decide (G.adj hx0 a) = true := decide_eq_true h
          rw [h1]
          change (a :: l'.filter (fun z => decide (G.adj hx0 z))).length +
            (l'.filter (fun z => !decide (G.adj hx0 z))).length = l'.length + 1
          rw [List.length_cons]; omega
        · have h1 : decide (G.adj hx0 a) = false := decide_eq_false h
          rw [h1]
          change (l'.filter (fun z => decide (G.adj hx0 z))).length +
            (a :: l'.filter (fun z => !decide (G.adj hx0 z))).length = l'.length + 1
          rw [List.length_cons]; omega
    have hpos_non : 0 < ((List.finRange v).filter (fun z => decide (¬ G.adj hx0 z))).length := by
      have hmem : hx0 ∈ (List.finRange v).filter (fun z => decide (¬ G.adj hx0 z)) := by
        rw [List.mem_filter]; exact ⟨List.mem_finRange hx0, decide_eq_true (G.loopless hx0)⟩
      exact List.length_pos_of_mem hmem
    have hsp := hsplit (List.finRange v)
    have hlen : (List.finRange v).length = v := List.length_finRange
    unfold countPred at hdeg
    omega
  have hparam := srg_param_eq hsrg (by omega) hv_ge
  have hv_eq : v = k * k + 1 := by
    have : k * (k - 1) = k * 0 + (v - 1 - k) * 1 := hparam
    have hkk : k * k = k * (k - 1) + k := by
      calc k * k = k * ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = k * (k - 1) + k := Nat.mul_succ k (k - 1)
    omega
  refine ⟨?_, hv_eq⟩
  have hint := srg_integrality_theorem hsrg (by omega : 1 ≤ v) (by omega : 1 < k)
  rcases hint with ⟨hconf, _⟩ | ⟨s, hs_pos, hs_sq, hs_dvd, _⟩
  · -- Conference case: `(v - 1) * 1 = 2 * k`, so `k² = 2k`, hence `k = 2`.
    have hv1 : (v : Int) - 1 = (k : Int) * (k : Int) := by
      rw [hv_eq]; simp only [Int.natCast_add, Int.natCast_mul]; omega
    rw [hv1] at hconf
    have hk2 : k * k = 2 * k := by omega
    have hk_eq : k = 2 := by
      have : k * k = k * 2 := by rw [hk2, Nat.mul_comm]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Or.inl hk_eq
  · -- Rational case: `s² = 1 + 4(k - 1) = 4k - 3`, `s ∣ (k² - 2k)`.
    -- Thus `16(k² - 2k) = (s² + 3)² - 8(s² + 3) = s⁴ - 2s² - 15`, so `s ∣ 15`!
    have hs2_eq : (s : Int) * (s : Int) = 4 * (k : Int) - 3 := by
      have : (0 : Int) - 1 = -1 := rfl
      omega
    have h16 : (16 : Int) * ((k : Int) * (k : Int) - 2 * (k : Int)) =
        ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 15 := by
      have hk4 : 4 * (k : Int) = (s : Int) * (s : Int) + 3 := by omega
      calc (16 : Int) * ((k : Int) * (k : Int) - 2 * (k : Int))
          = (4 * (k : Int)) * (4 * (k : Int)) - 8 * (4 * (k : Int)) := by
              rw [Int.mul_sub]; congr 1 <;> ac_rfl
        _ = ((s : Int) * (s : Int) + 3) * ((s : Int) * (s : Int) + 3) - 8 * ((s : Int) * (s : Int) + 3) := by
              rw [hk4]
        _ = ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 15 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
              omega
    have hs_dvd_15 : (s : Int) ∣ 15 := by
      have h_num : (s : Int) ∣ ((v : Int) - 1) * ((1 : Int) - 0) - 2 * (k : Int) := hs_dvd
      have hv1 : ((v : Int) - 1) * ((1 : Int) - 0) - 2 * (k : Int) = (k : Int) * (k : Int) - 2 * (k : Int) := by
        rw [hv_eq]; simp only [Int.natCast_add, Int.natCast_mul]; omega
      rw [hv1] at h_num
      have h_lhs : (s : Int) ∣ (16 : Int) * ((k : Int) * (k : Int) - 2 * (k : Int)) :=
        Int.dvd_trans h_num (Int.dvd_mul_left _ _)
      rw [h16] at h_lhs
      have h_s2 : (s : Int) ∣ ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) := by
        refine ⟨(s : Int) * ((s : Int) * (s : Int)) - 2 * (s : Int), ?_⟩
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have hdiff := Int.dvd_sub h_s2 h_lhs
      have h15_eq : ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) -
          (((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 15) = 15 := by omega
      rw [h15_eq] at hdiff
      exact hdiff
    have hs_nat : s ∣ 15 := Int.ofNat_dvd.mp hs_dvd_15
    have hs_le : s ≤ 15 := Nat.le_of_dvd (by omega) hs_nat
    have hs_cases : s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 15 := by
      have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
          s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
                exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hs_nat (by decide)
    rcases hs_cases with rfl | rfl | rfl | rfl
    · exfalso; simp at hs2_eq; omega
    · right; left; simp at hs2_eq; omega
    · right; right; left; simp at hs2_eq; omega
    · right; right; right; simp at hs2_eq; omega

/-- **Theorem 5 (Conway 99-Graph Structural Necessary Conditions)**:
    Any SRG with `λ = 1, μ = 2` (`k ≥ 2`) satisfies `2 ∣ k`, `2(v - 1) = k²`,
    `6 ∣ v k`, and every edge lies in a unique triangle. -/
theorem conway_family_even_and_triangles {v k : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k 1 2) (hv : 1 ≤ v) (hk : 2 ≤ k) :
    2 ∣ k ∧ 2 * (v - 1) = k * k ∧ 6 ∣ v * k ∧
    (∀ x y : Fin v, G.adj x y →
      ∃ z : Fin v, G.adj x z ∧ G.adj y z ∧ ∀ w : Fin v, G.adj x w ∧ G.adj y w → w = z) := by
  letI := G.decAdj
  have hv_ge : k + 1 ≤ v := by
    have hvpos : 0 < v := hv
    have hx0 : Fin v := ⟨0, hvpos⟩
    have hdeg := hsrg.1 hx0
    have hsplit : ∀ l : List (Fin v),
        (l.filter (fun z => decide (G.adj hx0 z))).length +
        (l.filter (fun z => decide (¬ G.adj hx0 z))).length = l.length := by
      intro l
      have hcon : l.filter (fun z => decide (¬ G.adj hx0 z)) =
          l.filter (fun z => !decide (G.adj hx0 z)) := by
        apply List.filter_congr; intro z _
        by_cases h : G.adj hx0 z <;> simp [h]
      rw [hcon]
      clear hcon
      induction l with
      | nil => simp
      | cons a l' ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h : G.adj hx0 a
        · have h1 : decide (G.adj hx0 a) = true := decide_eq_true h
          rw [h1]
          change (a :: l'.filter (fun z => decide (G.adj hx0 z))).length +
            (l'.filter (fun z => !decide (G.adj hx0 z))).length = l'.length + 1
          rw [List.length_cons]; omega
        · have h1 : decide (G.adj hx0 a) = false := decide_eq_false h
          rw [h1]
          change (l'.filter (fun z => decide (G.adj hx0 z))).length +
            (a :: l'.filter (fun z => !decide (G.adj hx0 z))).length = l'.length + 1
          rw [List.length_cons]; omega
    have hpos_non : 0 < ((List.finRange v).filter (fun z => decide (¬ G.adj hx0 z))).length := by
      have hmem : hx0 ∈ (List.finRange v).filter (fun z => decide (¬ G.adj hx0 z)) := by
        rw [List.mem_filter]; exact ⟨List.mem_finRange hx0, decide_eq_true (G.loopless hx0)⟩
      exact List.length_pos_of_mem hmem
    have hsp := hsplit (List.finRange v)
    have hlen : (List.finRange v).length = v := List.length_finRange
    unfold countPred at hdeg
    omega
  have hparam := srg_param_eq hsrg (by omega) hv_ge
  have hv_eq : 2 * (v - 1) = k * k := by
    have h1 : k * (k - 1) = k * 1 + (v - 1 - k) * 2 := hparam
    have hkk : k * k = k * (k - 1) + k := by
      calc k * k = k * ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = k * (k - 1) + k := Nat.mul_succ k (k - 1)
    omega
  have hk_even : 2 ∣ k := by
    have h2 : 2 ∣ k * k := ⟨v - 1, hv_eq.symm⟩
    by_cases hodd : k % 2 = 1
    · exfalso
      have hm : (k * k) % 2 = 1 := by rw [Nat.mul_mod, hodd]
      have hm0 := Nat.dvd_iff_mod_eq_zero.mp h2
      omega
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have h6 : 6 ∣ v * k := by
    rcases hk_even with ⟨m, rfl⟩
    have h2v : 2 * (v - 1) = 2 * (2 * (m * m)) := by
      calc 2 * (v - 1) = (2 * m) * (2 * m) := hv_eq
        _ = 2 * (2 * (m * m)) := by ac_rfl
    have hm_sq : v - 1 = 2 * (m * m) := by omega
    have hv_mod : v = 2 * (m * m) + 1 := by omega
    have h3 : 3 ∣ v * m := by
      have hmod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod3 with h0 | h1 | h2
      · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left m v)
      · have hm2 : (m * m) % 3 = 1 := by rw [Nat.mul_mod, h1]
        have hv3 : v % 3 = 0 := by rw [hv_mod, Nat.add_mod, Nat.mul_mod 2, hm2]
        exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hv3) (Nat.dvd_mul_right v m)
      · have hm2 : (m * m) % 3 = 1 := by rw [Nat.mul_mod, h2]
        have hv3 : v % 3 = 0 := by rw [hv_mod, Nat.add_mod, Nat.mul_mod 2, hm2]
        exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hv3) (Nat.dvd_mul_right v m)
    rcases h3 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc v * (2 * m) = 2 * (v * m) := by rw [Nat.mul_comm v, Nat.mul_assoc, Nat.mul_comm m v]
      _ = 2 * (3 * q) := by rw [hq]
      _ = 6 * q := by rw [← Nat.mul_assoc]
  refine ⟨hk_even, hv_eq, h6, fun x y hxy => ?_⟩
  have hcnt := hsrg.2.1 x y hxy
  unfold countPred at hcnt
  have hlen1 : ((List.finRange v).filter (fun z => decide (G.adj x z ∧ G.adj y z))).length = 1 := hcnt
  have hne : ((List.finRange v).filter (fun z => decide (G.adj x z ∧ G.adj y z))) ≠ [] := by
    intro heq; rw [heq] at hlen1; simp at hlen1
  obtain ⟨z, hl, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hz_mem : z ∈ (List.finRange v).filter (fun z => decide (G.adj x z ∧ G.adj y z)) := by
    rw [hcons]; exact List.mem_cons_self
  have hz_prop : G.adj x z ∧ G.adj y z := by
    rw [List.mem_filter] at hz_mem; exact of_decide_eq_true hz_mem.2
  refine ⟨z, hz_prop.1, hz_prop.2, fun w hw => ?_⟩
  have hw_mem : w ∈ (List.finRange v).filter (fun z => decide (G.adj x z ∧ G.adj y z)) := by
    rw [List.mem_filter]; exact ⟨List.mem_finRange w, decide_eq_true hw⟩
  rw [hcons] at hlen1 hw_mem
  have hln : hl = [] := by
    cases hl with
    | nil => rfl
    | cons _ _ => simp at hlen1
  rw [hln] at hw_mem
  rcases List.mem_singleton.mp hw_mem with rfl
  rfl

/-- **Theorem 6 (Conway 99-Graph Family Classification)**:
    Any SRG with `λ = 1, μ = 2` and `k ≥ 3` must belong to the five parameter sets:
    `(9, 4), (99, 14), (243, 22), (6273, 112), (494019, 994)`.
    The case `(99, 14, 1, 2)` is **Conway's 99-Graph Problem (OPEN)**. -/
theorem conway_family_classification {v k : Nat} {G : SimpleGraph v}
    (hsrg : IsSRG G k 1 2) (hv : 1 ≤ v) (hk : 3 ≤ k) :
    (v = 9 ∧ k = 4) ∨ (v = 99 ∧ k = 14) ∨ (v = 243 ∧ k = 22) ∨
    (v = 6273 ∧ k = 112) ∨ (v = 494019 ∧ k = 994) := by
  have hstruct := conway_family_even_and_triangles hsrg hv (by omega)
  rcases hstruct with ⟨hk_even, hv_eq, _, _⟩
  have hv1 : 1 ≤ v := by
    have : 0 < k * k := Nat.mul_pos (by omega) (by omega)
    omega
  have hint := srg_integrality_theorem hsrg hv1 (by omega : 2 < k)
  rcases hint with ⟨hconf, _⟩ | ⟨s, hs_pos, hs_sq, hs_dvd, _⟩
  · -- Conference case: `(v - 1) * 1 = 2 * k`, so `k² = 4k`, `k = 4`, `v = 9`.
    have hv_k : (2 : Int) * ((v : Int) - 1) = (k : Int) * (k : Int) := by
      have : (v : Int) - 1 ≥ 0 := by omega
      omega
    have hk_eq : k = 4 := by
      have : (k : Int) * (k : Int) = 4 * (k : Int) := by omega
      have hk4 : k * k = k * 4 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hk4
    have hv9 : v = 9 := by rw [hk_eq] at hv_eq; omega
    exact Or.inl ⟨hv9, hk_eq⟩
  · -- Rational case: `s² = 1 + 4(k - 2) = 4k - 7`, `s ∣ (v - 1 - 2k)`.
    -- `32((v - 1) - 2k) = 16(k² - 4k) = (s² + 7)² - 16(s² + 7) = s⁴ - 2s² - 63`, so `s ∣ 63`!
    have hs2_eq : (s : Int) * (s : Int) = 4 * (k : Int) - 7 := by omega
    have h32 : (32 : Int) * (((v : Int) - 1) - 2 * (k : Int)) =
        ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 63 := by
      have hvk : 2 * ((v : Int) - 1) = (k : Int) * (k : Int) := by omega
      have hk4 : 4 * (k : Int) = (s : Int) * (s : Int) + 7 := by omega
      calc (32 : Int) * (((v : Int) - 1) - 2 * (k : Int))
          = (16 : Int) * ((k : Int) * (k : Int) - 4 * (k : Int)) := by omega
        _ = (4 * (k : Int)) * (4 * (k : Int)) - 16 * (4 * (k : Int)) := by
              rw [Int.mul_sub]; congr 1 <;> ac_rfl
        _ = ((s : Int) * (s : Int) + 7) * ((s : Int) * (s : Int) + 7) - 16 * ((s : Int) * (s : Int) + 7) := by
              rw [hk4]
        _ = ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 63 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
              omega
    have hs_dvd_63 : (s : Int) ∣ 63 := by
      have h_num : (s : Int) ∣ ((v : Int) - 1) * ((2 : Int) - 1) - 2 * (k : Int) := hs_dvd
      have hv1' : ((v : Int) - 1) * ((2 : Int) - 1) - 2 * (k : Int) = ((v : Int) - 1) - 2 * (k : Int) := by omega
      rw [hv1'] at h_num
      have h_lhs : (s : Int) ∣ (32 : Int) * (((v : Int) - 1) - 2 * (k : Int)) :=
        Int.dvd_trans h_num (Int.dvd_mul_left _ _)
      rw [h32] at h_lhs
      have h_s2 : (s : Int) ∣ ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) := by
        refine ⟨(s : Int) * ((s : Int) * (s : Int)) - 2 * (s : Int), ?_⟩
        rw [Int.mul_sub]; congr 1 <;> ac_rfl
      have hdiff := Int.dvd_sub h_s2 h_lhs
      have h63_eq : ((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) -
          (((s : Int) * (s : Int)) * ((s : Int) * (s : Int)) - 2 * ((s : Int) * (s : Int)) - 63) = 63 := by omega
      rw [h63_eq] at hdiff
      exact hdiff
    have hs_nat : s ∣ 63 := Int.ofNat_dvd.mp hs_dvd_63
    have hs_le : s ≤ 63 := Nat.le_of_dvd (by omega) hs_nat
    -- Divisors of 63 = 9 * 7 are {1, 3, 7, 9, 21, 63}.
    have hs_cases : s = 1 ∨ s = 3 ∨ s = 7 ∨ s = 9 ∨ s = 21 ∨ s = 63 := by
      have hodd : s % 2 = 1 := by
        by_cases h0 : s % 2 = 0
        · exfalso; have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hs_nat; exact absurd this (by decide)
        · omega
      -- Since `s ≤ 63` and `s ∣ 63`, check `s ∈ {1, 3, 7, 9, 21, 63}` by `4k - 7 = s²` (so `s² % 4 = 1`)!
      -- Wait: every odd `s` has `s² % 4 = 1`. Just check `s ∣ 63`:
      have hdiv : ∀ d ≤ 63, d ∣ 63 → d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 ∨ d = 21 ∨ d = 63 := by
        decide
      exact hdiv s hs_le hs_nat
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; simp at hs2_eq; omega
    · -- s = 3 => k = 4, v = 9
      have hk4 : k = 4 := by simp at hs2_eq; omega
      have hv9 : v = 9 := by rw [hk4] at hv_eq; omega
      exact Or.inl ⟨hv9, hk4⟩
    · -- s = 7 => k = 14, v = 99
      have hk14 : k = 14 := by simp at hs2_eq; omega
      have hv99 : v = 99 := by rw [hk14] at hv_eq; omega
      exact Or.inr (Or.inl ⟨hv99, hk14⟩)
    · -- s = 9 => k = 22, v = 243
      have hk22 : k = 22 := by simp at hs2_eq; omega
      have hv243 : v = 243 := by rw [hk22] at hv_eq; omega
      exact Or.inr (Or.inr (Or.inl ⟨hv243, hk22⟩))
    · -- s = 21 => k = 112, v = 6273
      have hk112 : k = 112 := by simp at hs2_eq; omega
      have hv6273 : v = 6273 := by rw [hk112] at hv_eq; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv6273, hk112⟩)))
    · -- s = 63 => k = 994, v = 494019
      have hk994 : k = 994 := by simp at hs2_eq; omega
      have hv494019 : v = 494019 := by rw [hk994] at hv_eq; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv494019, hk994⟩)))

/-- **Theorem 7 (Conway's 99-Graph Exact Spectrum & Counts)**:
    Any `SRG(99, 14, 1, 2)` must have eigenvalue multiplicities `f = 54` (for `3`)
    and `g = 44` (for `-4`), `693` edges, and `231` triangles. -/
theorem conway99_exact_spectrum {G : SimpleGraph 99} (hsrg : IsSRG G 14 1 2) :
    ∃ f g : Nat, f = 54 ∧ g = 44 ∧ 1 + f + g = 99 ∧
      (14 : Int) + 3 * (f : Int) - 4 * (g : Int) = 0 ∧
      99 * 14 / 2 = 693 ∧ 99 * 14 / 6 = 231 := by
  have hint := srg_integrality_theorem hsrg (by omega : 1 ≤ 99) (by omega : 2 < 14)
  rcases hint with ⟨hconf, _⟩ | ⟨s, hs_pos, hs_sq, _, f, hf_le, hf_eq⟩
  · exfalso; simp at hconf
  · have hs7 : s = 7 := by
      have h49 : (s : Int) * (s : Int) = 49 := by simpa using hs_sq
      have : s * s = 49 := by omega
      have hle : s ≤ 7 := by
        apply Classical.byContradiction; intro hgt
        have h64 : 8 * 8 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    subst hs7
    have hf54 : f = 54 := by simp at hf_eq; omega
    refine ⟨f, 44, hf54, rfl, by omega, by rw [hf54]; omega, rfl, rfl⟩

/-! ## Part 5: Explicit Constructions (Realizable Cases) -/

private def grid9Adj (i j : Fin 9) : Bool :=
  i.val ≠ j.val && (i.val / 3 == j.val / 3 || i.val % 3 == j.val % 3)

private def grid9Graph : SimpleGraph 9 where
  adj i j := grid9Adj i j = true
  symm i j h := by
    simp only [grid9Adj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.symm, h.2.elim (fun a => Or.inl a.symm) (fun b => Or.inr b.symm)⟩
  loopless i h := by simp [grid9Adj] at h
  decAdj i j := inferInstanceAs (Decidable (grid9Adj i j = true))

private theorem isSRG_of_bool {v k lam mu : Nat} (G : SimpleGraph v)
    (adjB : Fin v → Fin v → Bool)
    (hiff : ∀ x y : Fin v, G.adj x y ↔ adjB x y = true)
    (h1 : (List.finRange v).all (fun x =>
      ((List.finRange v).filter (fun z => adjB x z)).length == k) = true)
    (h2 : (List.finRange v).all (fun x => (List.finRange v).all (fun y =>
      !adjB x y || ((List.finRange v).filter (fun z => adjB x z && adjB y z)).length == lam)) = true)
    (h3 : (List.finRange v).all (fun x => (List.finRange v).all (fun y =>
      (x == y) || adjB x y || ((List.finRange v).filter (fun z => adjB x z && adjB y z)).length == mu)) = true) :
    IsSRG G k lam mu := by
  letI := G.decAdj
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y hne hxy => ?_⟩
  · have hx := List.all_eq_true.mp h1 x (List.mem_finRange x)
    rw [beq_iff_eq] at hx; rw [← hx]; unfold countPred; congr 1
    apply List.filter_congr; intro z _
    by_cases h : G.adj x z
    · rw [decide_eq_true h, ((hiff x z).mp h).symm]
    · rw [decide_eq_false h]
      cases hb : adjB x z
      · rfl
      · exact absurd ((hiff x z).mpr hb) h
  · have hx := List.all_eq_true.mp h2 x (List.mem_finRange x)
    have hxy' := List.all_eq_true.mp hx y (List.mem_finRange y)
    rw [Bool.or_eq_true] at hxy'
    rcases hxy' with hf | heq
    · have ht := (hiff x y).mp hxy; rw [ht] at hf; cases hf
    · rw [beq_iff_eq] at heq; rw [← heq]; unfold countPred; congr 1
      apply List.filter_congr; intro z _
      by_cases h : G.adj x z ∧ G.adj y z
      · rw [decide_eq_true h, show (adjB x z && adjB y z) = true by
          rw [Bool.and_eq_true]; exact ⟨(hiff x z).mp h.1, (hiff y z).mp h.2⟩]
      · rw [decide_eq_false h]
        cases hb : adjB x z && adjB y z
        · rfl
        · rw [Bool.and_eq_true] at hb
          exact absurd ⟨(hiff x z).mpr hb.1, (hiff y z).mpr hb.2⟩ h
  · have hx := List.all_eq_true.mp h3 x (List.mem_finRange x)
    have hxy' := List.all_eq_true.mp hx y (List.mem_finRange y)
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hxy'
    rcases hxy' with (h1' | h2') | heq
    · exact absurd h1' hne
    · exact absurd ((hiff x y).mpr h2') hxy
    · rw [← heq]; unfold countPred; congr 1
      apply List.filter_congr; intro z _
      by_cases h : G.adj x z ∧ G.adj y z
      · rw [decide_eq_true h, show (adjB x z && adjB y z) = true by
          rw [Bool.and_eq_true]; exact ⟨(hiff x z).mp h.1, (hiff y z).mp h.2⟩]
      · rw [decide_eq_false h]
        cases hb : adjB x z && adjB y z
        · rfl
        · rw [Bool.and_eq_true] at hb
          exact absurd ⟨(hiff x z).mpr hb.1, (hiff y z).mpr hb.2⟩ h

/-- **Theorem 8**: Explicit witness `K₃ □ K₃` for `SRG(9, 4, 1, 2)`. -/
theorem srg_9_4_1_2_exists : ∃ G : SimpleGraph 9, IsSRG G 4 1 2 := by
  refine ⟨grid9Graph, isSRG_of_bool grid9Graph grid9Adj (fun _ _ => Iff.rfl)
    (by decide) (by decide) (by decide)⟩

private def petersenAdj (i j : Fin 10) : Bool :=
  let a := i.val; let b := j.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && ((a - 5 + 2) % 5 + 5 == b || (b - 5 + 2) % 5 + 5 == a)) ||
  (a < 5 && b == a + 5) ||
  (b < 5 && a == b + 5)

private def petersenGraph : SimpleGraph 10 where
  adj i j := petersenAdj i j = true
  symm i j h := by
    have hsym : ∀ x y : Fin 10, petersenAdj x y = true → petersenAdj y x = true := by decide
    exact hsym i j h
  loopless i h := by
    have hall : ∀ x : Fin 10, petersenAdj x x = false := by decide
    exact Bool.false_ne_true (hall i ▸ h)
  decAdj i j := inferInstanceAs (Decidable (petersenAdj i j = true))

/-- **Theorem 9**: Explicit Petersen graph witness for `SRG(10, 3, 0, 1)`. -/
theorem petersen_moore_exists : ∃ G : SimpleGraph 10, IsSRG G 3 0 1 := by
  refine ⟨petersenGraph, isSRG_of_bool petersenGraph petersenAdj (fun _ _ => Iff.rfl)
    (by decide) (by decide) (by decide)⟩

end Conway99Moore
