/-!
# Finite Field `𝔽_p` Quadratic Character Theory & Jacobsthal Sums

This module builds finite-field `𝔽_p` arithmetic, modular inverses (via a self-contained
extended Euclidean algorithm), Legendre quadratic characters `chi p`, and Jacobsthal
character sums from scratch in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only):
1. `extGcd_spec`, `mul_invMod_eq_one` & `prime_dvd_mul`: Modular inverse and Euclid's lemma.
2. `sumList_eq_of_nodup_equiv` & `sumList_map_bij`: Bijection invariance for finite integer sums.
3. `card_quadRes_eq` & `sum_chi_zero`: Exact count `(p - 1) / 2` of quadratic residues and
   `∑_{x ∈ 𝔽_p} χ(x) = 0` for odd primes `p`.
4. `chi_mul`: Multiplicativity `χ(ab) = χ(a)χ(b)` for all odd primes `p`.
5. `chi_neg_one_of_mod4_eq3`: `χ(-1) = -1` for primes `p ≡ 3 (mod 4)` (via fixed-point-free
   involution `x ↦ -x` on quadratic residues).
6. `jacobsthal_sum`: `∑_{x ∈ 𝔽_p} χ(x)χ(x + c) = -1` for all `c ≢ 0 (mod p)`.
-/

namespace FiniteFieldChar

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ (d ∣ p)

/-- Self-contained extended Euclidean algorithm returning `(x, y, g)` with
    `x * a + y * b = g` and `g ∣ a ∧ g ∣ b`. -/
def extGcd : Nat → Nat → Int × Int × Nat
  | 0, b => (0, 1, b)
  | a + 1, b =>
    let res := extGcd (b % (a + 1)) (a + 1)
    (res.2.1 - ((b / (a + 1) : Nat) : Int) * res.1, res.1, res.2.2)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_spec : ∀ a b : Nat,
    let res := extGcd a b
    res.1 * (a : Int) + res.2.1 * (b : Int) = (res.2.2 : Int) ∧
      res.2.2 ∣ a ∧ res.2.2 ∣ b
  | 0, b => by
    simp [extGcd]
  | a + 1, b => by
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    dsimp only at ih ⊢
    rcases ih with ⟨hbez, hd_rem, hd_a1⟩
    unfold extGcd
    dsimp only
    refine ⟨?_, hd_a1, ?_⟩
    · have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) +
          ((b % (a + 1) : Nat) : Int) := by
        have hnat : (b / (a + 1)) * (a + 1) + (b % (a + 1)) = b := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod b (a + 1)
        omega
      calc ((extGcd (b % (a + 1)) (a + 1)).2.1 -
              ((b / (a + 1) : Nat) : Int) * (extGcd (b % (a + 1)) (a + 1)).1) * ((a + 1 : Nat) : Int) +
            (extGcd (b % (a + 1)) (a + 1)).1 * (b : Int)
        _ = (extGcd (b % (a + 1)) (a + 1)).2.1 * ((a + 1 : Nat) : Int) -
            ((b / (a + 1) : Nat) : Int) * (extGcd (b % (a + 1)) (a + 1)).1 * ((a + 1 : Nat) : Int) +
            (extGcd (b % (a + 1)) (a + 1)).1 * (b : Int) := by
            rw [Int.sub_mul]
        _ = (extGcd (b % (a + 1)) (a + 1)).2.1 * ((a + 1 : Nat) : Int) +
            (extGcd (b % (a + 1)) (a + 1)).1 *
              ((b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) := by
            rw [Int.mul_sub, Int.mul_assoc]
            have hcomm : (extGcd (b % (a + 1)) (a + 1)).1 * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) =
                ((b / (a + 1) : Nat) : Int) * (extGcd (b % (a + 1)) (a + 1)).1 * ((a + 1 : Nat) : Int) := by
              rw [← Int.mul_assoc, Int.mul_comm (extGcd (b % (a + 1)) (a + 1)).1]
            rw [hcomm, Int.mul_assoc]; omega
        _ = (extGcd (b % (a + 1)) (a + 1)).1 * ((b % (a + 1) : Nat) : Int) +
            (extGcd (b % (a + 1)) (a + 1)).2.1 * ((a + 1 : Nat) : Int) := by
            have hdiff : (b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) =
                ((b % (a + 1) : Nat) : Int) := by omega
            rw [hdiff]; omega
        _ = ((extGcd (b % (a + 1)) (a + 1)).2.2 : Int) := hbez
    · have hnat : (b / (a + 1)) * (a + 1) + (b % (a + 1)) = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (a + 1)
      have hdvd_sum : (extGcd (b % (a + 1)) (a + 1)).2.2 ∣
          (b / (a + 1)) * (a + 1) + (b % (a + 1)) :=
        Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd_a1 _) hd_rem
      rwa [hnat] at hdvd_sum
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- Modular inverse of `a` modulo `p`. -/
def invMod (p a : Nat) : Nat :=
  ((extGcd a p).1 % (p : Int)).toNat

theorem invMod_lt {p a : Nat} (hp : 0 < p) : invMod p a < p := by
  unfold invMod
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hnonneg : 0 ≤ (extGcd a p).1 % (p : Int) :=
    Int.emod_nonneg _ (by omega)
  have hlt : (extGcd a p).1 % (p : Int) < (p : Int) :=
    Int.emod_lt_of_pos _ hp_pos
  omega

theorem mul_invMod_eq_one {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    (a * invMod p a) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hspec := extGcd_spec a p
  dsimp only at hspec
  rcases hspec with ⟨hbez, hga, hgp⟩
  have hg_pos : 0 < (extGcd a p).2.2 := Nat.pos_of_dvd_of_pos hgp (by omega)
  have hg_le : (extGcd a p).2.2 ≤ p := Nat.le_of_dvd (by omega) hgp
  have hg_ne_p : (extGcd a p).2.2 ≠ p := by
    intro heq
    rw [heq] at hga
    exact ha (Nat.mod_eq_zero_of_dvd hga)
  have hg_one : (extGcd a p).2.2 = 1 := by
    by_cases h1 : (extGcd a p).2.2 = 1
    · exact h1
    · exact absurd hgp (hp.2 _ (by omega) (by omega))
  rw [hg_one] at hbez
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hnonneg : 0 ≤ (extGcd a p).1 % (p : Int) := Int.emod_nonneg _ (by omega)
  have hcast : ((invMod p a : Nat) : Int) = (extGcd a p).1 % (p : Int) := by
    unfold invMod; omega
  have hmod : (((a : Int) * ((invMod p a : Nat) : Int)) % (p : Int)) = 1 := by
    rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : Int) * (extGcd a p).1 = 1 - (p : Int) * (extGcd a p).2.1 := by
      rw [Int.mul_comm (a : Int), Int.mul_comm (p : Int)]; omega
    rw [h1]
    have hmod_sub : (1 - (p : Int) * (extGcd a p).2.1) % (p : Int) = 1 % (p : Int) := by
      have : 1 - (p : Int) * (extGcd a p).2.1 = 1 + (p : Int) * (-(extGcd a p).2.1) := by
        simp [Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left]
    rw [hmod_sub]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  have hnat : (((a * invMod p a) % p : Nat) : Int) =
      (((a : Int) * ((invMod p a : Nat) : Int)) % (p : Int)) := by
    simp [Int.natCast_emod, Int.natCast_mul]
  rw [hmod] at hnat
  omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : a % p = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  · right
    have hinv := mul_invMod_eq_one hp ha
    have h1 : (invMod p a * (a * b)) % p = b % p := by
      calc (invMod p a * (a * b)) % p
        _ = ((a * invMod p a) * b) % p := by
            rw [← Nat.mul_assoc, Nat.mul_comm (invMod p a) a]
        _ = (((a * invMod p a) % p) * (b % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * (b % p)) % p := by rw [hinv]
        _ = b % p := by rw [Nat.one_mul, Nat.mod_mod]
    have h0 : (invMod p a * (a * b)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_left (a * b) (invMod p a)))
    exact Nat.dvd_of_mod_eq_zero (h1.symm.trans h0)

/-- Sum of a list of integers. -/
def sumList : List Int → Int
  | [] => 0
  | a :: t => a + sumList t

@[simp] theorem sumList_nil : sumList [] = 0 := rfl
@[simp] theorem sumList_cons (a : Int) (t : List Int) : sumList (a :: t) = a + sumList t := rfl

theorem sumList_append (L1 L2 : List Int) :
    sumList (L1 ++ L2) = sumList L1 + sumList L2 := by
  induction L1 with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumList_map_add {α : Type} (L : List α) (f g : α → Int) :
    sumList (L.map (fun x => f x + g x)) = sumList (L.map f) + sumList (L.map g) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumList_map_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumList (L.map (fun x => c * f x)) = c * sumList (L.map f) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_add]

theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {L : List α} {a x : α}, L.Nodup → x ∈ L.erase a → x ≠ a
  | [], _, _, _, h => by simp at h
  | y :: t, a, x, hn, hx => by
    have hy_not : y ∉ t := (List.nodup_cons.mp hn).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hn).2
    by_cases hya : y = a
    · subst hya
      rw [List.erase_cons_head] at hx
      exact fun h => hy_not (h ▸ hx)
    · have hne : (y == a) = false := beq_false_of_ne hya
      rw [List.erase_cons] at hx
      simp only [hne] at hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hya
      · exact ne_of_mem_erase_nodup ht_nodup ht

theorem sumList_map_erase {α : Type} [DecidableEq α] (g : α → Int) :
    ∀ {L : List α} {a : α}, a ∈ L → g a + sumList ((L.erase a).map g) = sumList (L.map g)
  | [], _, h => absurd h (by simp)
  | x :: t, a, h => by
    by_cases hax : x = a
    · subst hax
      simp [List.erase_cons_head]
    · have hmem : a ∈ t := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hax
        · exact ht
      have hne : (x == a) = false := beq_false_of_ne hax
      rw [List.erase_cons]
      simp [hne]
      have ih := sumList_map_erase g hmem
      omega

theorem sumList_eq_of_nodup_equiv {α : Type} [DecidableEq α] (g : α → Int) :
    ∀ {L1 L2 : List α}, L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      sumList (L1.map g) = sumList (L2.map g)
  | [], L2, _, _, heq => by
    cases L2 with
    | nil => rfl
    | cons b t =>
      have hb : b ∈ ([] : List α) := (heq b).mpr (by simp)
      simp at hb
  | a :: t, L2, hn1, hn2, heq => by
    have ha2 : a ∈ L2 := (heq a).mp (by simp)
    have hnot : a ∉ t := (List.nodup_cons.mp hn1).1
    have hnt : t.Nodup := (List.nodup_cons.mp hn1).2
    have hne2 : (L2.erase a).Nodup := hn2.erase a
    have heq' : ∀ x, x ∈ t ↔ x ∈ L2.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hnot (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (by simp [hx]))
      · intro hx
        have hne : x ≠ a := ne_of_mem_erase_nodup hn2 hx
        have hx2 : x ∈ L2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have ih := sumList_eq_of_nodup_equiv g hnt hne2 heq'
    have her := sumList_map_erase g ha2
    simp only [List.map_cons, sumList_cons]
    omega

theorem nodup_subset_iff_equiv_of_length_eq {α : Type} [DecidableEq α] :
    ∀ {L1 L2 : List α}, L1.Nodup → L2.Nodup → L1.length = L2.length →
      (∀ x ∈ L1, x ∈ L2) → (∀ x, x ∈ L1 ↔ x ∈ L2)
  | [], L2, _, _, hlen, _ => by
    intro x
    have hnil : L2 = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    simp
  | a :: t, L2, hn1, hn2, hlen, hsub => by
    have ha2 : a ∈ L2 := hsub a (by simp)
    have hnot : a ∉ t := (List.nodup_cons.mp hn1).1
    have hnt : t.Nodup := (List.nodup_cons.mp hn1).2
    have hne2 : (L2.erase a).Nodup := hn2.erase a
    have hlen_er : t.length = (L2.erase a).length := by
      have h1 := List.length_erase_of_mem ha2
      have h2 : 0 < L2.length := List.length_pos_of_mem ha2
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have ih := nodup_subset_iff_equiv_of_length_eq hnt hne2 hlen_er hsub'
    intro x
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ha2
      · exact List.mem_of_mem_erase ((ih x).mp ht)
    · intro hx
      by_cases hxa : x = a
      · subst hxa; simp
      · have hx_er : x ∈ L2.erase a := (List.mem_erase_of_ne hxa).mpr hx
        exact List.mem_cons_of_mem a ((ih x).mpr hx_er)

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hn, hinj => by
    have hnot : a ∉ t := (List.nodup_cons.mp hn).1
    have hnt : t.Nodup := (List.nodup_cons.mp hn).2
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      exact hnot ((hinj y (by simp [hy]) a (by simp) hfy) ▸ hy)
    · exact nodup_map_inj f hnt (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)

theorem sumList_map_bij (g : Nat → Int) {L1 L2 : List Nat}
    (hn1 : L1.Nodup) (hn2 : L2.Nodup) (hlen : L1.length = L2.length)
    (f : Nat → Nat) (hmem : ∀ x ∈ L1, f x ∈ L2)
    (hinj : ∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y) :
    sumList (L1.map (fun x => g (f x))) = sumList (L2.map g) := by
  have hmap_nodup : (L1.map f).Nodup := nodup_map_inj f hn1 hinj
  have hmap_len : (L1.map f).length = L2.length := by simpa [List.length_map] using hlen
  have hsub : ∀ y ∈ L1.map f, y ∈ L2 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmem x hx
  have hequiv := nodup_subset_iff_equiv_of_length_eq hmap_nodup hn2 hmap_len hsub
  have heq := sumList_eq_of_nodup_equiv g hmap_nodup hn2 hequiv
  rw [List.map_map] at heq
  exact heq

/-- Decidable quadratic residue test modulo `p`. -/
def isQuadRes (p a : Nat) : Bool :=
  (List.range p).any (fun x => (x * x) % p == a % p)

/-- Legendre quadratic character `χ(a) ∈ {0, 1, -1}` modulo `p`. -/
def chi (p a : Nat) : Int :=
  if a % p == 0 then 0
  else if isQuadRes p a then 1
  else -1

theorem chi_mod (p a : Nat) : chi p (a % p) = chi p a := by
  simp [chi, isQuadRes]

theorem isQuadRes_mod (p a : Nat) : isQuadRes p (a % p) = isQuadRes p a := by
  simp [isQuadRes]

theorem isQuadRes_iff {p a : Nat} :
    isQuadRes p a = true ↔ ∃ x : Nat, x < p ∧ (x * x) % p = a % p := by
  unfold isQuadRes
  rw [List.any_eq_true]
  constructor
  · intro ⟨x, hx, h⟩
    exact ⟨x, List.mem_range.mp hx, beq_iff_eq.mp h⟩
  · intro ⟨x, hx, h⟩
    exact ⟨x, List.mem_range.mpr hx, beq_iff_eq.mpr h⟩

/-- Nonzero elements of `𝔽_p`: `[1, 2, ..., p - 1]`. -/
def nzList (p : Nat) : List Nat :=
  (List.range p).erase 0

theorem nzList_nodup (p : Nat) : (nzList p).Nodup :=
  List.nodup_range.erase 0

theorem mem_nzList_iff {p x : Nat} (_hp : 0 < p) :
    x ∈ nzList p ↔ 0 < x ∧ x < p := by
  unfold nzList
  constructor
  · intro hx
    have hne : x ≠ 0 := ne_of_mem_erase_nodup List.nodup_range hx
    have hlt : x < p := List.mem_range.mp (List.mem_of_mem_erase hx)
    omega
  · intro ⟨h0, hlt⟩
    exact (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr hlt)

theorem nzList_length {p : Nat} (hp : 1 ≤ p) : (nzList p).length = p - 1 := by
  unfold nzList
  have h0 : 0 ∈ List.range p := List.mem_range.mpr hp
  have h1 := List.length_erase_of_mem h0
  rw [List.length_range] at h1
  exact h1

/-- Half-range `[1, ..., (p - 1) / 2]`. -/
def halfList (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (fun i => i + 1)

theorem mem_halfList_iff {p x : Nat} :
    x ∈ halfList p ↔ 1 ≤ x ∧ x ≤ (p - 1) / 2 := by
  unfold halfList
  rw [List.mem_map]
  constructor
  · intro ⟨i, hi, hix⟩
    have := List.mem_range.mp hi
    omega
  · intro ⟨h1, h2⟩
    refine ⟨x - 1, List.mem_range.mpr (by omega), ?_⟩
    omega

theorem halfList_nodup (p : Nat) : (halfList p).Nodup :=
  nodup_map_inj (fun i => i + 1) List.nodup_range (fun _ _ _ _ h => by omega)

theorem halfList_length (p : Nat) : (halfList p).length = (p - 1) / 2 := by
  simp [halfList]

/-- Quadratic residues and non-residues in `𝔽_p^*`. -/
def qrList (p : Nat) : List Nat :=
  (nzList p).filter (isQuadRes p)

def qnrList (p : Nat) : List Nat :=
  (nzList p).filter (fun a => !isQuadRes p a)

theorem filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | a :: t => by
    have ih := filter_length_add_not p t
    cases h : p a <;> simp [h] <;> omega

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {L1 L2 : List α}, L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, L2, hnodup, hsub => by
    have ha_in : a ∈ L2 := hsub a (by simp)
    have hnot_mem : a ∉ t := (List.nodup_cons.mp hnodup).1
    have hnodup_t : t.Nodup := (List.nodup_cons.mp hnodup).2
    have hsub_erase : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hx2 : x ∈ L2 := hsub x (by simp [hx])
      have hne : x ≠ a := fun h => hnot_mem (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hle : t.length ≤ (L2.erase a).length :=
      length_le_of_nodup_subset hnodup_t hsub_erase
    have herase_len : (L2.erase a).length + 1 = L2.length := by
      have h1 := List.length_erase_of_mem ha_in
      have h2 : 0 < L2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

theorem card_quadRes_eq {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (qrList p).length = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.1
  let f : Nat → Nat := fun x => (x * x) % p
  have hmem : ∀ x ∈ halfList p, f x ∈ qrList p := by
    intro x hx
    rw [mem_halfList_iff] at hx
    unfold qrList
    rw [List.mem_filter, mem_nzList_iff (by omega)]
    have hndvd : ¬ p ∣ x * x := by
      intro hdvd
      rcases prime_dvd_mul hp hdvd with h | h <;>
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hpos : 0 < (x * x) % p := by
      have := Nat.mod_lt (x * x) (by omega : 0 < p)
      by_cases hz : (x * x) % p = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero hz) hndvd
      · omega
    refine ⟨⟨hpos, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [isQuadRes_iff]
    exact ⟨x, by omega, by simp [f]⟩
  have hinj : ∀ x ∈ halfList p, ∀ y ∈ halfList p, f x = f y → x = y := by
    intro x hx y hy hfeq
    rw [mem_halfList_iff] at hx hy
    have hdvd_diff : ∀ a b : Nat, 1 ≤ a → a ≤ (p - 1) / 2 → 1 ≤ b → b ≤ (p - 1) / 2 →
        a ≤ b → (a * a) % p = (b * b) % p → a = b := by
      intro a b ha1 ha2 hb1 hb2 hle heq
      have hprod : (b - a) * (b + a) + a * a = b * b := by
        simp only [Nat.mul_add, Nat.sub_mul]
        have hba : a * b ≤ b * b := Nat.mul_le_mul_right b hle
        have haa : a * a ≤ b * a := Nat.mul_le_mul_right a hle
        rw [Nat.mul_comm b a] at *
        omega
      have hdvd : p ∣ (b - a) * (b + a) := by
        apply Nat.dvd_of_mod_eq_zero
        have h1 : ((b - a) * (b + a) + a * a) % p = (b * b) % p := by rw [hprod]
        rw [← heq, Nat.add_mod ((b - a) * (b + a)) (a * a)] at h1
        let r1 := ((b - a) * (b + a)) % p
        let r2 := (a * a) % p
        have hr1 : r1 < p := Nat.mod_lt _ (by omega)
        have hr2 : r2 < p := Nat.mod_lt _ (by omega)
        change (r1 + r2) % p = r2 at h1
        by_cases hsum : r1 + r2 < p
        · rw [Nat.mod_eq_of_lt hsum] at h1
          have hr10 : r1 = 0 := by omega
          exact hr10
        · have hde : r1 + r2 = p + (r1 + r2 - p) := by omega
          rw [hde, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          omega
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · have hlt : b - a < p := by omega
        have h0 : b - a = 0 := by
          by_cases hz : b - a = 0
          · exact hz
          · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
        omega
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    by_cases hxy : x ≤ y
    · exact hdvd_diff x y hx.1 hx.2 hy.1 hy.2 hxy hfeq
    · exact (hdvd_diff y x hy.1 hy.2 hx.1 hx.2 (by omega) hfeq.symm).symm
  have hsurj : ∀ a ∈ qrList p, a ∈ (halfList p).map f := by
    intro a ha
    unfold qrList at ha
    rw [List.mem_filter, mem_nzList_iff (by omega)] at ha
    rcases ha with ⟨⟨ha0, hal⟩, hqr⟩
    rw [isQuadRes_iff] at hqr
    rcases hqr with ⟨z, hzp, hzsq⟩
    have hz0 : z ≠ 0 := by
      intro h
      subst h
      simp at hzsq
      rw [Nat.mod_eq_of_lt hal] at hzsq
      omega
    rw [List.mem_map]
    by_cases hhalf : z ≤ (p - 1) / 2
    · refine ⟨z, mem_halfList_iff.mpr ⟨by omega, hhalf⟩, ?_⟩
      dsimp only [f]
      rw [hzsq, Nat.mod_eq_of_lt hal]
    · refine ⟨p - z, mem_halfList_iff.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [f]
      have hsq : (p - z) * (p - z) + 2 * p * z = p * p + z * z := by
        have hint : (((p - z) * (p - z) + 2 * p * z : Nat) : Int) = ((p * p + z * z : Nat) : Int) := by
          have hz_le : (z : Int) ≤ (p : Int) := by omega
          have hsub : ((p - z : Nat) : Int) = (p : Int) - (z : Int) := by omega
          simp only [Int.natCast_add, Int.natCast_mul, hsub]
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc]
          have hcomm : (z : Int) * (p : Int) = (p : Int) * (z : Int) := Int.mul_comm _ _
          omega
        exact Int.ofNat.inj hint
      have hmod : ((p - z) * (p - z)) % p = (z * z) % p := by
        have h1 : ((p - z) * (p - z) + p * (2 * z)) % p = (p * p + z * z) % p := by
          have : 2 * p * z = p * (2 * z) := by simp only [Nat.mul_assoc, Nat.mul_comm 2 p]
          rw [← this, hsq]
        rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod] at h1
        exact h1
      rw [hmod, hzsq, Nat.mod_eq_of_lt hal]
  have hmap_nodup : ((halfList p).map f).Nodup := nodup_map_inj f (halfList_nodup p) hinj
  have hqr_nodup : (qrList p).Nodup := (nzList_nodup p).filter _
  have h1 : ((halfList p).map f).length ≤ (qrList p).length := by
    apply length_le_of_nodup_subset hmap_nodup
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmem x hx
  have h2 : (qrList p).length ≤ ((halfList p).map f).length :=
    length_le_of_nodup_subset hqr_nodup hsurj
  rw [List.length_map, halfList_length] at h1 h2
  omega

theorem card_qnr_eq {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (qnrList p).length = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.1
  have hpart := filter_length_add_not (isQuadRes p) (nzList p)
  change (qrList p).length + (qnrList p).length = (nzList p).length at hpart
  rw [card_quadRes_eq hp hodd, nzList_length (by omega)] at hpart
  omega

theorem sumList_map_filter_add_not {α : Type} (p : α → Bool) (g : α → Int) :
    ∀ L : List α, sumList ((L.filter p).map g) + sumList ((L.filter (fun x => !p x)).map g) = sumList (L.map g)
  | [] => rfl
  | a :: t => by
    have ih := sumList_map_filter_add_not p g t
    cases h : p a <;> simp [h] <;> omega

theorem sumList_map_const {α : Type} (c : Int) :
    ∀ L : List α, sumList (L.map (fun _ => c)) = (L.length : Int) * c
  | [] => by simp
  | _ :: t => by
    have ih := sumList_map_const c t
    simp only [List.map_cons, sumList_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul]
    simp; omega

theorem sum_chi_zero {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    sumList ((List.range p).map (chi p)) = 0 := by
  have hp2 : 2 ≤ p := hp.1
  have h0 : 0 ∈ List.range p := List.mem_range.mpr (by omega)
  have her := sumList_map_erase (chi p) h0
  have hchi0 : chi p 0 = 0 := by simp [chi]
  change chi p 0 + sumList ((nzList p).map (chi p)) = sumList ((List.range p).map (chi p)) at her
  rw [hchi0, Int.zero_add] at her
  rw [← her]
  have hpart := sumList_map_filter_add_not (isQuadRes p) (chi p) (nzList p)
  have hqr_val : sumList ((qrList p).map (chi p)) = ((qrList p).length : Int) := by
    have hcongr : (qrList p).map (chi p) = (qrList p).map (fun _ => (1 : Int)) := by
      apply List.map_congr_left
      intro x hx
      unfold qrList at hx
      rw [List.mem_filter, mem_nzList_iff (by omega)] at hx
      have hmod : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.1.2]; omega
      simp [chi, hmod, hx.2]
    rw [hcongr, sumList_map_const, Int.mul_one]
  have hqnr_val : sumList ((qnrList p).map (chi p)) = -((qnrList p).length : Int) := by
    have hcongr : (qnrList p).map (chi p) = (qnrList p).map (fun _ => (-1 : Int)) := by
      apply List.map_congr_left
      intro x hx
      unfold qnrList at hx
      rw [List.mem_filter, mem_nzList_iff (by omega)] at hx
      have hmod : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.1.2]; omega
      have hfalse : isQuadRes p x = false := by
        cases h : isQuadRes p x <;> simp_all
      simp [chi, hmod, hfalse]
    rw [hcongr, sumList_map_const]
    omega
  change sumList ((qrList p).map (chi p)) + sumList ((qnrList p).map (chi p)) =
      sumList ((nzList p).map (chi p)) at hpart
  rw [← hpart, hqr_val, hqnr_val, card_quadRes_eq hp hodd, card_qnr_eq hp hodd]
  omega

/-- Theorem 4: Multiplicativity of Legendre character `chi p (a * b) = chi p a * chi p b`. -/
theorem chi_mul {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a b : Nat) :
    chi p (a * b) = chi p a * chi p b := by
  have hp2 : 2 ≤ p := hp.1
  by_cases ha : a % p = 0
  · have hab : (a * b) % p = 0 := by rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    simp [chi, ha, hab]
  · by_cases hb : b % p = 0
    · have hab : (a * b) % p = 0 := by rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]
      simp [chi, hb, hab]
    · have hab : (a * b) % p ≠ 0 := by
        intro h0
        rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with h | h
        · exact ha (Nat.mod_eq_zero_of_dvd h)
        · exact hb (Nat.mod_eq_zero_of_dvd h)
      have hmul_qr_qr : ∀ u v : Nat, isQuadRes p u = true → isQuadRes p v = true →
          isQuadRes p (u * v) = true := by
        intro u v hu hv
        rw [isQuadRes_iff] at hu hv ⊢
        rcases hu with ⟨x, _, hx⟩
        rcases hv with ⟨y, _, hy⟩
        refine ⟨(x * y) % p, Nat.mod_lt _ (by omega), ?_⟩
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : (x * y * (x * y)) % p = ((x * x) * (y * y)) % p := by
          have : x * y * (x * y) = (x * x) * (y * y) := by
            simp only [Nat.mul_left_comm, Nat.mul_comm]
          rw [this]
        rw [h1, Nat.mul_mod, hx, hy, ← Nat.mul_mod]
      have hmul_qr_qnr : ∀ u v : Nat, u % p ≠ 0 → isQuadRes p u = true →
          isQuadRes p v = false → isQuadRes p (u * v) = false := by
        intro u v hu0 hu hv
        cases huv : isQuadRes p (u * v)
        · rfl
        · exfalso
          rw [isQuadRes_iff] at hu huv
          rcases hu with ⟨x, _, hx⟩
          rcases huv with ⟨w, _, hw⟩
          have hx0 : x % p ≠ 0 := by
            intro hx0
            have h1 : (x * x) % p = 0 := by rw [Nat.mul_mod, hx0, Nat.zero_mul, Nat.zero_mod]
            rw [h1] at hx
            exact hu0 hx.symm
          have hinv := mul_invMod_eq_one hp hx0
          have hv_qr : isQuadRes p v = true := by
            rw [isQuadRes_iff]
            refine ⟨(invMod p x * w) % p, Nat.mod_lt _ (by omega), ?_⟩
            have h2 : (((invMod p x * w) % p) * ((invMod p x * w) % p)) % p =
                ((invMod p x * invMod p x) * (w * w)) % p := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              have : (invMod p x * w) * (invMod p x * w) = (invMod p x * invMod p x) * (w * w) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
              rw [this]
            rw [h2, Nat.mul_mod, hw, ← Nat.mul_mod]
            have h4 : ((invMod p x * invMod p x) * (x * x)) % p = 1 := by
              have : (invMod p x * invMod p x) * (x * x) = (x * invMod p x) * (x * invMod p x) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
              rw [this, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
            have h1 : (invMod p x * invMod p x * u) % p = 1 := by
              rw [Nat.mul_mod _ u, ← hx, ← Nat.mul_mod, h4]
            rw [← Nat.mul_assoc, Nat.mul_mod _ v, h1, Nat.one_mul, Nat.mod_mod]
          rw [hv] at hv_qr
          contradiction
      cases hqa : isQuadRes p a <;> cases hqb : isQuadRes p b
      · let f : Nat → Nat := fun x => (a * x) % p
        have hqr_to_qnr : ∀ x ∈ qrList p, f x ∈ qnrList p := by
          intro x hx
          unfold qrList at hx
          rw [List.mem_filter, mem_nzList_iff (by omega)] at hx
          have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.1.2]; omega
          have hax0 : 0 < f x ∧ f x < p := by
            refine ⟨?_, Nat.mod_lt _ (by omega)⟩
            by_cases hz : f x = 0
            · exfalso
              rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hz) with h | h
              · exact ha (Nat.mod_eq_zero_of_dvd h)
              · exact hx0 (Nat.mod_eq_zero_of_dvd h)
            · omega
          unfold qnrList
          rw [List.mem_filter, mem_nzList_iff (by omega)]
          refine ⟨hax0, ?_⟩
          have hfalse : isQuadRes p (a * x) = false := by
            have hswap := hmul_qr_qnr x a hx0 hx.2 hqa
            rwa [Nat.mul_comm] at hswap
          dsimp only [f]
          rw [isQuadRes_mod, hfalse]
          rfl
        have hinj : ∀ x ∈ nzList p, ∀ y ∈ nzList p, f x = f y → x = y := by
          intro x hx y hy hfeq
          rw [mem_nzList_iff (by omega)] at hx hy
          have hinv := mul_invMod_eq_one hp ha
          have h1 : (invMod p a * f x) % p = x := by
            dsimp only [f]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_comm (invMod p a) a, Nat.mul_mod, hinv, Nat.one_mul,
                Nat.mod_mod, Nat.mod_eq_of_lt hx.2]
          have h2 : (invMod p a * f y) % p = y := by
            dsimp only [f]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_comm (invMod p a) a, Nat.mul_mod, hinv, Nat.one_mul,
                Nat.mod_mod, Nat.mod_eq_of_lt hy.2]
          rw [hfeq] at h1
          exact h1.symm.trans h2
        have hqr_inj : ∀ x ∈ qrList p, ∀ y ∈ qrList p, f x = f y → x = y :=
          fun x hx y hy => hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
        have hmap_nodup : ((qrList p).map f).Nodup :=
          nodup_map_inj f ((nzList_nodup p).filter _) hqr_inj
        have hqnr_nodup : (qnrList p).Nodup := (nzList_nodup p).filter _
        have hlen_eq : ((qrList p).map f).length = (qnrList p).length := by
          rw [List.length_map, card_quadRes_eq hp hodd, card_qnr_eq hp hodd]
        have hsub : ∀ y ∈ (qrList p).map f, y ∈ qnrList p := by
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact hqr_to_qnr x hx
        have hequiv := nodup_subset_iff_equiv_of_length_eq hmap_nodup hqnr_nodup hlen_eq hsub
        have hqr_ab : isQuadRes p (a * b) = true := by
          cases hqab : isQuadRes p (a * b)
          · exfalso
            have hfab : f (b % p) ∈ qnrList p := by
              unfold qnrList
              rw [List.mem_filter, mem_nzList_iff (by omega)]
              have hfx : f (b % p) = (a * b) % p := by
                dsimp only [f]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              rw [hfx]
              refine ⟨⟨by omega, Nat.mod_lt _ (by omega)⟩, ?_⟩
              rw [isQuadRes_mod, hqab]
              rfl
            have hmem_map := (hequiv (f (b % p))).mpr hfab
            rw [List.mem_map] at hmem_map
            rcases hmem_map with ⟨x, hx_qr, hfx_eq⟩
            have hbm : b % p ∈ nzList p := (mem_nzList_iff (by omega)).mpr ⟨by omega, Nat.mod_lt _ (by omega)⟩
            have hxm : x ∈ nzList p := (List.mem_filter.mp hx_qr).1
            have hbeq : x = b % p := hinj x hxm (b % p) hbm hfx_eq
            subst hbeq
            unfold qrList at hx_qr
            have htrue := (List.mem_filter.mp hx_qr).2
            rw [isQuadRes_mod, hqb] at htrue
            contradiction
          · rfl
        simp [chi, ha, hb, hab, hqa, hqb, hqr_ab]
      · have hqab := hmul_qr_qnr b a hb hqb hqa
        rw [Nat.mul_comm] at hqab
        simp [chi, ha, hb, hab, hqa, hqb, hqab]
      · have hqab := hmul_qr_qnr a b ha hqa hqb
        simp [chi, ha, hb, hab, hqa, hqb, hqab]
      · have hqab := hmul_qr_qr a b hqa hqb
        simp [chi, ha, hb, hab, hqa, hqb, hqab]

/-- Helper: Any `Nodup` list with a fixed-point-free involution has even length. -/
theorem even_length_of_involution {α : Type} [DecidableEq α] (f : α → α) :
    ∀ n : Nat, ∀ L : List α, L.length ≤ n → L.Nodup →
      (∀ x ∈ L, f x ∈ L ∧ f x ≠ x ∧ f (f x) = x) → 2 ∣ L.length
  | _, [], _, _, _ => by simp
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, a :: t, hlen, hnodup, hinv => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hnodup).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have hfa := hinv a (by simp)
    have hfa_in_t : f a ∈ t := by
      rcases List.mem_cons.mp hfa.1 with h | ht
      · exact absurd h hfa.2.1
      · exact ht
    let L' := t.erase (f a)
    have hL'_nodup : L'.Nodup := ht_nodup.erase (f a)
    have hL'_len : L'.length + 2 = (a :: t).length := by
      dsimp only [L']
      have h1 := List.length_erase_of_mem hfa_in_t
      have h2 : 0 < t.length := List.length_pos_of_mem hfa_in_t
      simp only [List.length_cons]
      omega
    have hL'_le : L'.length ≤ n := by
      have := hlen
      omega
    have hL'_inv : ∀ x ∈ L', f x ∈ L' ∧ f x ≠ x ∧ f (f x) = x := by
      intro x hx
      have hx_t : x ∈ t := List.mem_of_mem_erase hx
      have hx_ne_fa : x ≠ f a := ne_of_mem_erase_nodup ht_nodup hx
      have hx_ne_a : x ≠ a := fun h => ha_not (h ▸ hx_t)
      have hfx := hinv x (List.mem_cons_of_mem a hx_t)
      have hfx_ne_a : f x ≠ a := by
        intro h
        have : f (f x) = f a := congrArg f h
        rw [hfx.2.2] at this
        exact hx_ne_fa this
      have hfx_ne_fa : f x ≠ f a := by
        intro h
        have : f (f x) = f (f a) := congrArg f h
        rw [hfx.2.2, hfa.2.2] at this
        exact hx_ne_a this
      have hfx_t : f x ∈ t := by
        rcases List.mem_cons.mp hfx.1 with h | ht
        · exact absurd h hfx_ne_a
        · exact ht
      exact ⟨(List.mem_erase_of_ne hfx_ne_fa).mpr hfx_t, hfx.2⟩
    have ih := even_length_of_involution f n L' hL'_le hL'_nodup hL'_inv
    rcases ih with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩

/-- Theorem 5: For primes `p ≡ 3 (mod 4)`, `χ(-1) = -1` (i.e. `chi p (p - 1) = -1`). -/
theorem chi_neg_one_of_mod4_eq3 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) :
    chi p (p - 1) = -1 := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  have hne0 : (p - 1) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hne0' : p - 1 ≠ 0 := by omega
  cases hqr : isQuadRes p (p - 1)
  · simp [chi, Nat.mod_eq_of_lt (by omega : p - 1 < p), hne0', hqr]
  · exfalso
    have hchi_neg1 : chi p (p - 1) = 1 := by
      simp [chi, Nat.mod_eq_of_lt (by omega : p - 1 < p), hne0', hqr]
    let f : Nat → Nat := fun x => p - x
    have hinv : ∀ x ∈ qrList p, f x ∈ qrList p ∧ f x ≠ x ∧ f (f x) = x := by
      intro x hx
      have hx_nz : x ∈ nzList p := (List.mem_filter.mp hx).1
      rw [mem_nzList_iff (by omega)] at hx_nz
      have hfx_nz : 0 < f x ∧ f x < p := by dsimp only [f]; omega
      have hfx_ne : f x ≠ x := by dsimp only [f]; omega
      have hfx_inv : f (f x) = x := by dsimp only [f]; omega
      have hmul_eq : ((p - 1) * x) % p = f x := by
        have h1 : (p - 1) * x + x = p * x := by
          simp only [Nat.sub_mul, Nat.one_mul]
          have : x ≤ p * x := Nat.le_mul_of_pos_left x (by omega)
          omega
        have h2 : ((p - 1) * x + x) % p = 0 := by
          rw [h1, Nat.mul_mod_right]
        have hl : ((p - 1) * x) % p < p := Nat.mod_lt _ (by omega)
        have hmod2 : (((p - 1) * x) % p + x) % p = 0 := by
          rw [Nat.add_mod ((p - 1) * x) x] at h2
          rw [Nat.mod_eq_of_lt hx_nz.2] at h2
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hx_nz.2]
          exact h2
        by_cases hge : p ≤ ((p - 1) * x) % p + x
        · have hde : ((p - 1) * x) % p + x = p + (((p - 1) * x) % p + x - p) := by omega
          rw [hde, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod2
          dsimp only [f]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod2
          dsimp only [f]; omega
      have hchi_x : chi p x = 1 := by
        unfold qrList at hx
        have hq := (List.mem_filter.mp hx).2
        have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx_nz.2]; omega
        simp [chi, hx0, hq]
      have hchi_fx : chi p (f x) = 1 := by
        rw [← hmul_eq, chi_mod, chi_mul hp hodd, hchi_neg1, hchi_x]
        decide
      have hfx_qr : isQuadRes p (f x) = true := by
        have hfx0 : f x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hfx_nz.2]; omega
        cases h : isQuadRes p (f x)
        · simp [chi, hfx0, h] at hchi_fx
        · rfl
      refine ⟨List.mem_filter.mpr ⟨(mem_nzList_iff (by omega)).mpr hfx_nz, hfx_qr⟩, hfx_ne, hfx_inv⟩
    have heven := even_length_of_involution f (qrList p).length (qrList p) (Nat.le_refl _)
      ((nzList_nodup p).filter _) hinv
    rw [card_quadRes_eq hp hodd] at heven
    omega

private theorem add_mod_right (a b p : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_mod a (b % p), Nat.mod_mod, ← Nat.add_mod]

/-- Theorem 6 (Jacobsthal Sum): For odd prime `p` and `c % p ≠ 0`,
    `∑_{x ∈ 𝔽_p} χ(x) * χ(x + c) = -1`. -/
theorem jacobsthal_sum {p c : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hc : c % p ≠ 0) :
    sumList ((List.range p).map (fun x => chi p x * chi p (x + c))) = -1 := by
  have hp2 : 2 ≤ p := hp.1
  have h0 : 0 ∈ List.range p := List.mem_range.mpr (by omega)
  have her0 := sumList_map_erase (fun x => chi p x * chi p (x + c)) h0
  have hzero_term : chi p 0 * chi p (0 + c) = 0 := by simp [chi]
  change chi p 0 * chi p (0 + c) +
      sumList ((nzList p).map (fun x => chi p x * chi p (x + c))) =
      sumList ((List.range p).map (fun x => chi p x * chi p (x + c))) at her0
  rw [hzero_term, Int.zero_add] at her0
  rw [← her0]
  have hcongr : (nzList p).map (fun x => chi p x * chi p (x + c)) =
      (nzList p).map (fun x => chi p ((1 + c * invMod p x) % p)) := by
    apply List.map_congr_left
    intro x hx
    rw [mem_nzList_iff (by omega)] at hx
    have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.2]; omega
    have hinv := mul_invMod_eq_one hp hx0
    have hchi_inv : chi p (invMod p x) = chi p x := by
      have h1 : chi p x * chi p (invMod p x) = 1 := by
        rw [← chi_mul hp hodd, ← chi_mod p (x * invMod p x), hinv]
        have h10 : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h1qr : isQuadRes p 1 = true := by
          rw [isQuadRes_iff]
          exact ⟨1, by omega, by simp⟩
        simp [chi, h10, h1qr]
      have hpm : chi p x = 1 ∨ chi p x = -1 := by
        cases isQuadRes p x <;> simp [chi, hx0]
      rcases hpm with h | h <;> rw [h] at h1 ⊢ <;> omega
    rw [← hchi_inv, ← chi_mul hp hodd]
    have hprod : (invMod p x * (x + c)) % p = (1 + c * invMod p x) % p := by
      rw [Nat.mul_add, Nat.mul_comm (invMod p x) x, Nat.mul_comm (invMod p x) c]
      rw [Nat.add_mod (x * invMod p x), hinv, Nat.add_mod 1 (c * invMod p x),
          Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [← chi_mod p (invMod p x * (x + c)), hprod, chi_mod]
  rw [hcongr]
  let f : Nat → Nat := fun x => (1 + c * invMod p x) % p
  have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by omega)
  have hmem : ∀ x ∈ nzList p, f x ∈ (List.range p).erase 1 := by
    intro x hx
    rw [mem_nzList_iff (by omega)] at hx
    have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.2]; omega
    have hinv := mul_invMod_eq_one hp hx0
    have hinv0 : invMod p x % p ≠ 0 := by
      intro hz
      have h1 : (x * invMod p x) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    have hne1 : f x ≠ 1 := by
      intro heq1
      dsimp only [f] at heq1
      let r := (c * invMod p x) % p
      have hr : r < p := Nat.mod_lt _ (by omega)
      have h1 : (1 + r) % p = 1 := by
        dsimp only [r]; rw [add_mod_right]; exact heq1
      have hmod1 : r = 0 := by
        by_cases hz : r = 0
        · exact hz
        · by_cases hsum : 1 + r = p
          · rw [hsum, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hmod1) with h | h
      · exact hc (Nat.mod_eq_zero_of_dvd h)
      · exact hinv0 (Nat.mod_eq_zero_of_dvd h)
    exact (List.mem_erase_of_ne hne1).mpr (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hinj : ∀ x ∈ nzList p, ∀ y ∈ nzList p, f x = f y → x = y := by
    intro x hx y hy hfeq
    rw [mem_nzList_iff (by omega)] at hx hy
    have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx.2]; omega
    have hy0 : y % p ≠ 0 := by rw [Nat.mod_eq_of_lt hy.2]; omega
    have hinv_x := mul_invMod_eq_one hp hx0
    have hinv_y := mul_invMod_eq_one hp hy0
    have hinv_c := mul_invMod_eq_one hp hc
    have hceq : (c * invMod p x) % p = (c * invMod p y) % p := by
      dsimp only [f] at hfeq
      let rx := (c * invMod p x) % p
      let ry := (c * invMod p y) % p
      have hrx : rx < p := Nat.mod_lt _ (by omega)
      have hry : ry < p := Nat.mod_lt _ (by omega)
      have h1 : (1 + rx) % p = (1 + ry) % p := by
        dsimp only [rx, ry]; rw [add_mod_right, add_mod_right]; exact hfeq
      by_cases hpx : 1 + rx = p <;> by_cases hpy : 1 + ry = p
      · omega
      · rw [hpx, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hpy, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hinveq : invMod p x = invMod p y := by
      have h1 : (invMod p c * (c * invMod p x)) % p = invMod p x := by
        rw [← Nat.mul_assoc, Nat.mul_comm (invMod p c) c, Nat.mul_mod, hinv_c,
            Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (invMod_lt (by omega))]
      have h2 : (invMod p c * (c * invMod p y)) % p = invMod p y := by
        rw [← Nat.mul_assoc, Nat.mul_comm (invMod p c) c, Nat.mul_mod, hinv_c,
            Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (invMod_lt (by omega))]
      have h3 : (invMod p c * (c * invMod p x)) % p = (invMod p c * (c * invMod p y)) % p := by
        rw [Nat.mul_mod, hceq, ← Nat.mul_mod]
      exact h1.symm.trans (h3.trans h2)
    have hx_eq : (y * (x * invMod p x)) % p = y := by
      rw [Nat.mul_mod, hinv_x, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hy.2]
    have hy_eq : (x * (y * invMod p y)) % p = x := by
      rw [Nat.mul_mod, hinv_y, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx.2]
    have hswap : y * (x * invMod p x) = x * (y * invMod p y) := by
      rw [← hinveq]
      simp only [Nat.mul_left_comm]
    rw [hswap] at hx_eq
    exact hy_eq.symm.trans hx_eq
  have hlen_eq : (nzList p).length = ((List.range p).erase 1).length := by
    rw [nzList_length (by omega), List.length_erase_of_mem h1mem, List.length_range]
  have hbij := sumList_map_bij (chi p) (nzList_nodup p) (List.nodup_range.erase 1) hlen_eq f hmem hinj
  dsimp only [f] at hbij
  rw [hbij]
  have her1 := sumList_map_erase (chi p) h1mem
  rw [sum_chi_zero hp hodd] at her1
  have hchi1 : chi p 1 = 1 := by
    have h10 : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h1qr : isQuadRes p 1 = true := by
      rw [isQuadRes_iff]
      exact ⟨1, by omega, by simp⟩
    simp [chi, h10, h1qr]
  rw [hchi1] at her1
  omega

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | a :: t => a * prodList t

@[simp] theorem prodList_nil : prodList [] = 1 := rfl
@[simp] theorem prodList_cons (a : Nat) (t : List Nat) : prodList (a :: t) = a * prodList t := rfl

theorem prodList_append (L1 L2 : List Nat) :
    prodList (L1 ++ L2) = prodList L1 * prodList L2 := by
  induction L1 with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_assoc]

theorem prodList_mod_erase (p : Nat) :
    ∀ {L : List Nat} {a : Nat}, a ∈ L → (a * prodList (L.erase a)) % p = (prodList L) % p
  | [], _, h => absurd h (by simp)
  | x :: t, a, h => by
    by_cases hax : x = a
    · subst hax
      simp [List.erase_cons_head]
    · have hmem : a ∈ t := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hax
        · exact ht
      have hne : (x == a) = false := beq_false_of_ne hax
      rw [List.erase_cons]
      simp [hne]
      have ih := prodList_mod_erase p hmem
      rw [← Nat.mul_assoc, Nat.mul_comm a x, Nat.mul_assoc, Nat.mul_mod x, ih, ← Nat.mul_mod]

theorem prodList_mod_eq_of_nodup_equiv (p : Nat) :
    ∀ {L1 L2 : List Nat}, L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      prodList L1 % p = prodList L2 % p
  | [], L2, _, _, heq => by
    cases L2 with
    | nil => rfl
    | cons b _ =>
      have hb : b ∈ ([] : List Nat) := (heq b).mpr (by simp)
      simp at hb
  | a :: t, L2, hn1, hn2, heq => by
    have ha2 : a ∈ L2 := (heq a).mp (by simp)
    have hnot : a ∉ t := (List.nodup_cons.mp hn1).1
    have hnt : t.Nodup := (List.nodup_cons.mp hn1).2
    have hne2 : (L2.erase a).Nodup := hn2.erase a
    have heq' : ∀ x, x ∈ t ↔ x ∈ L2.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hnot (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (by simp [hx]))
      · intro hx
        have hne : x ≠ a := ne_of_mem_erase_nodup hn2 hx
        have hx2 : x ∈ L2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have ih := prodList_mod_eq_of_nodup_equiv p hnt hne2 heq'
    have her := prodList_mod_erase p ha2
    simp only [prodList_cons]
    rw [Nat.mul_mod a (prodList t), ih, ← Nat.mul_mod, her]

theorem prodList_mod_involution_one (p : Nat) (f : Nat → Nat) :
    ∀ n : Nat, ∀ L : List Nat, L.length ≤ n → L.Nodup →
      (∀ x ∈ L, f x ∈ L ∧ f x ≠ x ∧ f (f x) = x ∧ (x * f x) % p = 1 % p) →
      prodList L % p = 1 % p
  | _, [], _, _, _ => rfl
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, a :: t, hlen, hnodup, hinv => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hnodup).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    have hfa := hinv a (by simp)
    have hfa_in_t : f a ∈ t := by
      rcases List.mem_cons.mp hfa.1 with h | ht
      · exact absurd h hfa.2.1
      · exact ht
    let L' := t.erase (f a)
    have hL'_nodup : L'.Nodup := ht_nodup.erase (f a)
    have hL'_len : L'.length + 2 = (a :: t).length := by
      dsimp only [L']
      have h1 := List.length_erase_of_mem hfa_in_t
      have h2 : 0 < t.length := List.length_pos_of_mem hfa_in_t
      simp only [List.length_cons]
      omega
    have hL'_le : L'.length ≤ n := by have := hlen; omega
    have hL'_inv : ∀ x ∈ L', f x ∈ L' ∧ f x ≠ x ∧ f (f x) = x ∧ (x * f x) % p = 1 % p := by
      intro x hx
      have hx_t : x ∈ t := List.mem_of_mem_erase hx
      have hx_ne_fa : x ≠ f a := ne_of_mem_erase_nodup ht_nodup hx
      have hx_ne_a : x ≠ a := fun h => ha_not (h ▸ hx_t)
      have hfx := hinv x (List.mem_cons_of_mem a hx_t)
      have hfx_ne_a : f x ≠ a := by
        intro h
        have : f (f x) = f a := congrArg f h
        rw [hfx.2.2.1] at this
        exact hx_ne_fa this
      have hfx_ne_fa : f x ≠ f a := by
        intro h
        have : f (f x) = f (f a) := congrArg f h
        rw [hfx.2.2.1, hfa.2.2.1] at this
        exact hx_ne_a this
      have hfx_t : f x ∈ t := by
        rcases List.mem_cons.mp hfx.1 with h | ht
        · exact absurd h hfx_ne_a
        · exact ht
      exact ⟨(List.mem_erase_of_ne hfx_ne_fa).mpr hfx_t, hfx.2⟩
    have ih := prodList_mod_involution_one p f n L' hL'_le hL'_nodup hL'_inv
    have her := prodList_mod_erase p hfa_in_t
    dsimp only [L'] at ih
    have ht_mod : prodList t % p = f a % p := by
      rw [← her, Nat.mul_mod (f a), ih, ← Nat.mul_mod, Nat.mul_one]
    rw [prodList_cons, Nat.mul_mod a (prodList t), ht_mod, ← Nat.mul_mod, hfa.2.2.2]

/-- Theorem 7 (Wilson's Theorem): For any prime `p`, `(p - 1)! ≡ p - 1 (mod p)`. -/
theorem wilson_theorem {p : Nat} (hp : IsPrime p) :
    prodList (nzList p) % p = p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  by_cases hp_eq2 : p = 2
  · subst hp_eq2; decide
  · have hp3 : 3 ≤ p := by omega
    have h1_mem : 1 ∈ nzList p := (mem_nzList_iff (by omega)).mpr ⟨by omega, by omega⟩
    let L1 := (nzList p).erase 1
    have hpm1_mem : p - 1 ∈ L1 := (List.mem_erase_of_ne (by omega)).mpr
      ((mem_nzList_iff (by omega)).mpr ⟨by omega, by omega⟩)
    let L := L1.erase (p - 1)
    have hL_nodup : L.Nodup := ((nzList_nodup p).erase 1).erase (p - 1)
    have hL_mem : ∀ x, x ∈ L ↔ (2 ≤ x ∧ x ≤ p - 2) := by
      intro x
      dsimp only [L, L1]
      constructor
      · intro hx
        have hne_pm1 := ne_of_mem_erase_nodup ((nzList_nodup p).erase 1) hx
        have hx1 := List.mem_of_mem_erase hx
        have hne_1 := ne_of_mem_erase_nodup (nzList_nodup p) hx1
        have hx0 := (mem_nzList_iff (by omega)).mp (List.mem_of_mem_erase hx1)
        omega
      · intro ⟨hx2, hxpm2⟩
        exact (List.mem_erase_of_ne (by omega)).mpr
          ((List.mem_erase_of_ne (by omega)).mpr ((mem_nzList_iff (by omega)).mpr ⟨by omega, by omega⟩))
    have hinv_spec : ∀ x ∈ L, invMod p x ∈ L ∧ invMod p x ≠ x ∧ invMod p (invMod p x) = x ∧
        (x * invMod p x) % p = 1 % p := by
      intro x hx
      have hxb := (hL_mem x).mp hx
      have hx0 : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hmul1 := mul_invMod_eq_one hp hx0
      have hinv_lt := invMod_lt (a := x) (by omega : 0 < p)
      have hinv_ne0 : invMod p x ≠ 0 := by
        intro hz; rw [hz, Nat.mul_zero, Nat.zero_mod] at hmul1; omega
      have hinv_ne1 : invMod p x ≠ 1 := by
        intro h1; rw [h1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hmul1; omega
      have hinv_ne_pm1 : invMod p x ≠ p - 1 := by
        intro hpm1
        have hmul2 : (x * (p - 1) + x) % p = 0 := by
          have : x * (p - 1) + x = x * p := by
            simp only [Nat.mul_sub, Nat.mul_one]
            have : x ≤ x * p := Nat.le_mul_of_pos_right x (by omega)
            omega
          rw [this, Nat.mul_mod_left]
        rw [hpm1] at hmul1
        rw [Nat.add_mod (x * (p - 1)), hmul1, Nat.mod_eq_of_lt (by omega : x < p)] at hmul2
        rw [Nat.mod_eq_of_lt (by omega : 1 + x < p)] at hmul2
        omega
      have hinv_mem : invMod p x ∈ L := (hL_mem _).mpr ⟨by omega, by omega⟩
      have hne_self : invMod p x ≠ x := by
        intro heq
        rw [heq] at hmul1
        have hdvd : p ∣ (x - 1) * (x + 1) := by
          have hsq : (x - 1) * (x + 1) + 1 = x * x := by
            simp only [Nat.sub_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            have : x ≤ x * x := Nat.le_mul_of_pos_right x (by omega)
            omega
          apply Nat.dvd_of_mod_eq_zero
          have h1 : ((x - 1) * (x + 1) + 1) % p = 1 := by rw [hsq, hmul1]
          rw [Nat.add_mod ((x - 1) * (x + 1)) 1, Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
          let r := ((x - 1) * (x + 1)) % p
          have hr : r < p := Nat.mod_lt _ (by omega)
          change (r + 1) % p = 1 at h1
          by_cases hsum : r + 1 < p
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have : r + 1 = p := by omega
            rw [this, Nat.mod_self] at h1; omega
        rcases prime_dvd_mul hp hdvd with h1 | h2
        · have : x - 1 = 0 := by
            by_cases hz : x - 1 = 0
            · exact hz
            · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
          omega
        · have : x + 1 = p := by
            have := Nat.le_of_dvd (by omega) h2
            omega
          omega
      have hinv_inv : invMod p (invMod p x) = x := by
        have hinv0 : invMod p x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hinv_lt]; omega
        have hmul2 := mul_invMod_eq_one hp hinv0
        have hinv2_lt := invMod_lt (a := invMod p x) (by omega : 0 < p)
        have h1 : (x * (invMod p x * invMod p (invMod p x))) % p = x := by
          rw [Nat.mul_mod x, hmul2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : (invMod p (invMod p x) * (x * invMod p x)) % p = invMod p (invMod p x) := by
          rw [Nat.mul_mod (invMod p (invMod p x)), hmul1, Nat.mul_one, Nat.mod_mod,
              Nat.mod_eq_of_lt hinv2_lt]
        have hswap : x * (invMod p x * invMod p (invMod p x)) =
            invMod p (invMod p x) * (x * invMod p x) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        rw [hswap] at h1
        exact h2.symm.trans h1
      refine ⟨hinv_mem, hne_self, hinv_inv, ?_⟩
      rw [hmul1, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hL_prod := prodList_mod_involution_one p (invMod p) L.length L (Nat.le_refl _) hL_nodup hinv_spec
    have her1 := prodList_mod_erase p h1_mem
    have her2 := prodList_mod_erase p hpm1_mem
    change (1 * prodList L1) % p = prodList (nzList p) % p at her1
    change ((p - 1) * prodList L) % p = prodList L1 % p at her2
    rw [Nat.one_mul] at her1
    rw [← her1, ← her2, Nat.mul_mod (p - 1) (prodList L), hL_prod,
        Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : p - 1 < p)]

/-- Theorem 8 (First Supplement to Quadratic Reciprocity):
    For any prime `p ≡ 1 (mod 4)`, `χ(-1) = 1` (i.e. `chi p (p - 1) = 1`). -/
theorem chi_neg_one_of_mod4_eq1 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1) :
    chi p (p - 1) = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have h5 : 5 ≤ p := by omega
  have hdisj : ∀ L : List Nat, (∀ x ∈ L, x < p) →
      prodList (L.map (fun x => p - x)) % p = (prodList L * (p - 1) ^ L.length) % p := by
    intro L hlt
    induction L with
    | nil => simp
    | cons x t ih =>
      have hx : x < p := hlt x (by simp)
      have iht := ih (fun y hy => hlt y (by simp [hy]))
      simp only [List.map_cons, prodList_cons, List.length_cons]
      have hneg : ((p - 1) * x) % p = (p - x) % p := by
        have h1 : (p - 1) * x + x = p * x := by
          simp only [Nat.sub_mul, Nat.one_mul]
          have : x ≤ p * x := Nat.le_mul_of_pos_left x (by omega)
          omega
        have h2 : ((p - 1) * x + x) % p = 0 := by rw [h1, Nat.mul_mod_right]
        rw [Nat.add_mod ((p - 1) * x) x, Nat.mod_eq_of_lt hx] at h2
        let r := ((p - 1) * x) % p
        have hr : r < p := Nat.mod_lt _ (by omega)
        change (r + x) % p = 0 at h2
        by_cases hx0 : x = 0
        · subst hx0; simp
        · by_cases hsum : r + x < p
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hde : r + x = p + (r + x - p) := by omega
            rw [hde, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
            rw [Nat.mod_eq_of_lt (by omega : p - x < p)]
            omega
      rw [Nat.mul_mod (p - x), ← hneg, iht, ← Nat.mul_mod]
      have hpow : (p - 1) ^ (t.length + 1) = (p - 1) * (p - 1) ^ t.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hreassoc : ((p - 1) * x) * (prodList t * (p - 1) ^ t.length) =
          (x * prodList t) * ((p - 1) * (p - 1) ^ t.length) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hreassoc]
  -- Pair `nzList p` with `halfList p ++ (halfList p).map (fun x => p - x)`.
  let R := halfList p ++ (halfList p).map (fun x => p - x)
  have hR_nodup : R.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨halfList_nodup p, ?_, ?_⟩
    · apply nodup_map_inj (fun x => p - x) (halfList_nodup p)
      intro x hx y hy hfeq
      rw [mem_halfList_iff] at hx hy
      omega
    · intro x hx y hy hxy
      rw [List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [mem_halfList_iff] at hx hz
      omega
  have hR_equiv : ∀ x, x ∈ nzList p ↔ x ∈ R := by
    intro x
    rw [mem_nzList_iff (by omega), List.mem_append, List.mem_map, mem_halfList_iff]
    constructor
    · intro ⟨h0, hlt⟩
      by_cases hle : x ≤ (p - 1) / 2
      · exact Or.inl ⟨by omega, hle⟩
      · right
        refine ⟨p - x, mem_halfList_iff.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨z, hz, rfl⟩
      · omega
      · rw [mem_halfList_iff] at hz; omega
  have hprod_eq := prodList_mod_eq_of_nodup_equiv p (nzList_nodup p) hR_nodup hR_equiv
  dsimp only [R] at hprod_eq
  rw [prodList_append, Nat.mul_mod (prodList (halfList p))] at hprod_eq
  have hhalf_lt : ∀ x ∈ halfList p, x < p := by
    intro x hx; rw [mem_halfList_iff] at hx; omega
  rw [hdisj (halfList p) hhalf_lt, ← Nat.mul_mod] at hprod_eq
  have heven_pow : ((p - 1) ^ (halfList p).length) % p = 1 := by
    rw [halfList_length]
    let m := (p - 1) / 4
    have hdiv2 : (p - 1) / 2 = 2 * m := by omega
    rw [hdiv2, Nat.pow_mul]
    have hsq : ((p - 1) ^ 2) % p = 1 := by
      have h1 : (p - 1) ^ 2 + 2 * p = p * p + 1 := by
        have hint : (((p - 1) ^ 2 + 2 * p : Nat) : Int) = ((p * p + 1 : Nat) : Int) := by
          have hsub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
          rw [Nat.pow_two]
          simp only [Int.natCast_add, Int.natCast_mul, hsub]
          rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
          omega
        exact Int.ofNat.inj hint
      have h2 : ((p - 1) ^ 2 + p * 2) % p = (p * p + 1) % p := by
        rw [Nat.mul_comm p 2, h1]
      rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
      exact h2
    have hpow_mod : ∀ k a : Nat, a % p = 1 → (a ^ k) % p = 1 := by
      intro k a ha
      induction k with
      | zero => simp; exact Nat.mod_eq_of_lt (by omega)
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih, ha, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by omega)
    exact hpow_mod m ((p - 1) ^ 2) hsq
  have hreassoc : prodList (halfList p) * (prodList (halfList p) * (p - 1) ^ (halfList p).length) =
      (prodList (halfList p) * prodList (halfList p)) * (p - 1) ^ (halfList p).length := by
    rw [Nat.mul_assoc]
  rw [hreassoc, Nat.mul_mod (prodList (halfList p) * prodList (halfList p)), heven_pow,
      Nat.mul_one, Nat.mod_mod, wilson_theorem hp] at hprod_eq
  let u := prodList (halfList p) % p
  have hu_lt : u < p := Nat.mod_lt _ (by omega)
  have husq : (u * u) % p = p - 1 := by
    dsimp only [u]
    rw [← Nat.mul_mod, ← hprod_eq]
  have hqr : isQuadRes p (p - 1) = true := by
    rw [isQuadRes_iff]
    exact ⟨u, hu_lt, by rw [husq, Nat.mod_eq_of_lt (by omega)]⟩
  have hne0' : p - 1 ≠ 0 := by omega
  simp [chi, Nat.mod_eq_of_lt (by omega : p - 1 < p), hne0', hqr]

end FiniteFieldChar
