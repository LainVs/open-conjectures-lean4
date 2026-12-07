/-!
# Frankl's Union-Closed Sets Conjecture (1979) — Formalization & Structural Theorems

Status of the conjecture: **OPEN** (best known general lower bound ~0.38234 by Gilmer 2022,
Alweiss-Huang-Sellke 2022, Chase-Lovett 2022, Cambie 2022; the 1/2 bound remains unproved).

This module formalizes Frankl's Union-Closed Sets Conjecture in pure Lean 4.36.0
(zero `sorry`, standard axioms only) and proves three foundational structural theorems:
1. `frankl_of_singleton`: If a union-closed family contains a singleton `{a}`, then
   `a` belongs to at least half of the sets in the family (`2 * freq F a ≥ F.length`).
2. `frankl_of_pair`: If a union-closed family contains a 2-element set `{a, b}`, then
   either `a` or `b` belongs to at least half of the sets in the family (proved via the
   classic 4-way partition `F00, F10, F01, F11` and injection `S ↦ S ∪ {a, b}`).
3. `frankl_counterexample_min_size_three`: Any non-empty set in a hypothetical
   counterexample to Frankl's conjecture must have cardinality at least 3.
4. `frankl_powerset_two_sharp`: The equality `2 * freq F x = F.length` is sharp,
   achieved by the full powerset on `Fin 2`.
-/

namespace FranklUnionClosed

/-- A subset of `Fin n` represented as its indicator function. -/
abbrev FinSet (n : Nat) := Fin n → Bool

/-- Decidable equality on `FinSet n` via checking all indices in `Fin n`. -/
def finSetEq {n : Nat} (A B : FinSet n) : Bool :=
  (List.finRange n).all (fun i => A i == B i)

theorem finSetEq_iff {n : Nat} (A B : FinSet n) :
    finSetEq A B = true ↔ A = B := by
  unfold finSetEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact beq_iff_eq.mp (h i hi)
  · intro h i _
    subst h
    exact beq_self_eq_true (A i)

instance {n : Nat} : DecidableEq (FinSet n) := fun A B =>
  if h : finSetEq A B = true then
    isTrue ((finSetEq_iff A B).mp h)
  else
    isFalse (fun heq => h ((finSetEq_iff A B).mpr heq))

/-- Union of two subsets of `Fin n`. -/
def union {n : Nat} (A B : FinSet n) : FinSet n :=
  fun i => A i || B i

/-- Cardinality of a subset of `Fin n`. -/
def setCard {n : Nat} (S : FinSet n) : Nat :=
  ((List.finRange n).filter (fun i => S i)).length

/-- A family `F` of subsets of `Fin n` is union-closed if `A ∪ B ∈ F` for all `A, B ∈ F`. -/
def IsUnionClosed {n : Nat} (F : List (FinSet n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, union A B ∈ F

/-- Number of sets in `F` containing element `x`. -/
def freq {n : Nat} (F : List (FinSet n)) (x : Fin n) : Nat :=
  (F.filter (fun S => S x)).length

/-- Frankl's Union-Closed Sets Conjecture for a specific family `F`. -/
def FranklStatement {n : Nat} (F : List (FinSet n)) : Prop :=
  F.Nodup → F ≠ [] → (∃ S ∈ F, ∃ x : Fin n, S x = true) → IsUnionClosed F →
    ∃ x : Fin n, 2 * freq F x ≥ F.length

/-- General list helper: if every element of `L1` is in `L2` and `L1.Nodup`, then `L1.length ≤ L2.length`. -/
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

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnodup, hinj => by
    have hnot : a ∉ t := (List.nodup_cons.mp hnodup).1
    have hnt : t.Nodup := (List.nodup_cons.mp hnodup).2
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have heq : y = a := hinj y (by simp [hy]) a (by simp) hfy
      exact hnot (heq ▸ hy)
    · exact nodup_map_inj f hnt (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)

/-- Filter partition identity: `(L.filter p).length + (L.filter (fun x => !p x)).length = L.length`. -/
theorem filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | a :: t => by
    have ih := filter_length_add_not p t
    cases h : p a <;> simp [h] <;> omega

/-- Theorem 1 (Singleton Case): If a union-closed family `F` contains a singleton `{a}`,
    then `2 * freq F a ≥ F.length`. -/
theorem frankl_of_singleton {n : Nat} (F : List (FinSet n)) (hnodup : F.Nodup)
    (huc : IsUnionClosed F) (P : FinSet n) (hP : P ∈ F)
    (a : Fin n) (hPa : P a = true) (hPonly : ∀ y : Fin n, P y = true → y = a) :
    2 * freq F a ≥ F.length := by
  let F0 := F.filter (fun S => !S a)
  let F1 := F.filter (fun S => S a)
  have hF0_nodup : F0.Nodup := hnodup.filter _
  have hinj : ∀ S1 ∈ F0, ∀ S2 ∈ F0, union S1 P = union S2 P → S1 = S2 := by
    intro S1 h1 S2 h2 heq
    have h1a : S1 a = false := by
      have := (List.mem_filter.mp h1).2
      simpa using this
    have h2a : S2 a = false := by
      have := (List.mem_filter.mp h2).2
      simpa using this
    funext y
    by_cases hy : y = a
    · subst hy
      rw [h1a, h2a]
    · have hPy : P y = false := by
        cases hpy : P y
        · rfl
        · exact absurd (hPonly y hpy) hy
      have hval := congrArg (fun f => f y) heq
      simp only [union, hPy, Bool.or_false] at hval
      exact hval
  have hmap_nodup : (F0.map (fun S => union S P)).Nodup :=
    nodup_map_inj (fun S => union S P) hF0_nodup hinj
  have hsub : ∀ T ∈ F0.map (fun S => union S P), T ∈ F1 := by
    intro T hT
    rw [List.mem_map] at hT
    rcases hT with ⟨S, hS, rfl⟩
    have hSF : S ∈ F := (List.mem_filter.mp hS).1
    apply List.mem_filter.mpr
    constructor
    · exact huc S hSF P hP
    · simp [union, hPa]
  have hle : F0.length ≤ F1.length := by
    have hlen := length_le_of_nodup_subset hmap_nodup hsub
    simpa [List.length_map] using hlen
  have hpart : F1.length + F0.length = F.length :=
    filter_length_add_not (fun S => S a) F
  unfold freq
  change 2 * F1.length ≥ F.length
  omega

/-- Theorem 2 (Pair Case): If a union-closed family `F` contains a 2-element set `{a, b}`,
    then either `2 * freq F a ≥ F.length` or `2 * freq F b ≥ F.length`. -/
theorem frankl_of_pair {n : Nat} (F : List (FinSet n)) (hnodup : F.Nodup)
    (huc : IsUnionClosed F) (P : FinSet n) (hP : P ∈ F)
    (a b : Fin n) (hab : a ≠ b) (hPa : P a = true) (hPb : P b = true)
    (hPonly : ∀ y : Fin n, P y = true → y = a ∨ y = b) :
    2 * freq F a ≥ F.length ∨ 2 * freq F b ≥ F.length := by
  let F00 := F.filter (fun S => !S a && !S b)
  let F10 := F.filter (fun S => S a && !S b)
  let F01 := F.filter (fun S => !S a && S b)
  let F11 := F.filter (fun S => S a && S b)
  have hF00_nodup : F00.Nodup := hnodup.filter _
  -- Injection S ↦ S ∪ P from F00 into F11
  have hinj : ∀ S1 ∈ F00, ∀ S2 ∈ F00, union S1 P = union S2 P → S1 = S2 := by
    intro S1 h1 S2 h2 heq
    have h1ab : S1 a = false ∧ S1 b = false := by
      have := (List.mem_filter.mp h1).2
      simpa using this
    have h2ab : S2 a = false ∧ S2 b = false := by
      have := (List.mem_filter.mp h2).2
      simpa using this
    have h1a : S1 a = false := h1ab.1
    have h1b : S1 b = false := h1ab.2
    have h2a : S2 a = false := h2ab.1
    have h2b : S2 b = false := h2ab.2
    funext y
    by_cases hya : y = a
    · subst hya; rw [h1a, h2a]
    · by_cases hyb : y = b
      · subst hyb; rw [h1b, h2b]
      · have hPy : P y = false := by
          cases hpy : P y
          · rfl
          · rcases hPonly y hpy with rfl | rfl
            · exact absurd rfl hya
            · exact absurd rfl hyb
        have hval := congrArg (fun f => f y) heq
        simp only [union, hPy, Bool.or_false] at hval
        exact hval
  have hmap_nodup : (F00.map (fun S => union S P)).Nodup :=
    nodup_map_inj (fun S => union S P) hF00_nodup hinj
  have hsub : ∀ T ∈ F00.map (fun S => union S P), T ∈ F11 := by
    intro T hT
    rw [List.mem_map] at hT
    rcases hT with ⟨S, hS, rfl⟩
    have hSF : S ∈ F := (List.mem_filter.mp hS).1
    apply List.mem_filter.mpr
    constructor
    · exact huc S hSF P hP
    · simp [union, hPa, hPb]
  have h00_le_11 : F00.length ≤ F11.length := by
    have hlen := length_le_of_nodup_subset hmap_nodup hsub
    simpa [List.length_map] using hlen
  -- Partition length identities
  have h_all : ∀ L : List (FinSet n),
      (L.filter (fun S => !S a && !S b)).length +
      (L.filter (fun S => S a && !S b)).length +
      (L.filter (fun S => !S a && S b)).length +
      (L.filter (fun S => S a && S b)).length = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons S t ih =>
      cases ha : S a <;> cases hb : S b <;> simp [ha, hb] <;> omega
  have h_fa : ∀ L : List (FinSet n),
      (L.filter (fun S => S a && !S b)).length +
      (L.filter (fun S => S a && S b)).length = (L.filter (fun S => S a)).length := by
    intro L
    induction L with
    | nil => rfl
    | cons S t ih =>
      cases ha : S a <;> cases hb : S b <;> simp [ha, hb] <;> omega
  have h_fb : ∀ L : List (FinSet n),
      (L.filter (fun S => !S a && S b)).length +
      (L.filter (fun S => S a && S b)).length = (L.filter (fun S => S b)).length := by
    intro L
    induction L with
    | nil => rfl
    | cons S t ih =>
      cases ha : S a <;> cases hb : S b <;> simp [ha, hb] <;> omega
  have hlen := h_all F
  have hfa := h_fa F
  have hfb := h_fb F
  dsimp only [F00, F11] at h00_le_11
  unfold freq
  change 2 * (F.filter (fun S => S a)).length ≥ F.length ∨
         2 * (F.filter (fun S => S b)).length ≥ F.length
  omega

/-- Helper: if `setCard P = 1`, then `P` is a singleton `{a}`. -/
theorem exists_singleton_of_card_eq_one {n : Nat} (P : FinSet n) (h : setCard P = 1) :
    ∃ a : Fin n, P a = true ∧ ∀ y : Fin n, P y = true → y = a := by
  unfold setCard at h
  have hlen : ((List.finRange n).filter (fun i => P i)).length = 1 := h
  cases hfilt : (List.finRange n).filter (fun i => P i) with
  | nil => simp [hfilt] at hlen
  | cons a rest =>
    have hrest : rest = [] := by
      simp [hfilt] at hlen
      exact hlen
    subst hrest
    have ha_mem : a ∈ (List.finRange n).filter (fun i => P i) := by simp [hfilt]
    have hPa : P a = true := (List.mem_filter.mp ha_mem).2
    refine ⟨a, hPa, ?_⟩
    intro y hPy
    have hy_mem : y ∈ (List.finRange n).filter (fun i => P i) :=
      List.mem_filter.mpr ⟨List.mem_finRange y, hPy⟩
    rw [hfilt] at hy_mem
    simpa using hy_mem

/-- Helper: if `setCard P = 2`, then `P` is a pair `{a, b}` with `a ≠ b`. -/
theorem exists_pair_of_card_eq_two {n : Nat} (P : FinSet n) (h : setCard P = 2) :
    ∃ a b : Fin n, a ≠ b ∧ P a = true ∧ P b = true ∧
      ∀ y : Fin n, P y = true → y = a ∨ y = b := by
  unfold setCard at h
  have hnodup : ((List.finRange n).filter (fun i => P i)).Nodup :=
    (List.nodup_finRange n).filter _
  cases hfilt : (List.finRange n).filter (fun i => P i) with
  | nil => simp [hfilt] at h
  | cons a rest =>
    cases rest with
    | nil => simp [hfilt] at h
    | cons b rest2 =>
      have hrest2 : rest2 = [] := by
        simp [hfilt] at h
        exact h
      subst hrest2
      rw [hfilt] at hnodup
      have hab : a ≠ b := by
        intro heq
        subst heq
        simp at hnodup
      have ha_mem : a ∈ (List.finRange n).filter (fun i => P i) := by simp [hfilt]
      have hb_mem : b ∈ (List.finRange n).filter (fun i => P i) := by simp [hfilt]
      have hPa : P a = true := (List.mem_filter.mp ha_mem).2
      have hPb : P b = true := (List.mem_filter.mp hb_mem).2
      refine ⟨a, b, hab, hPa, hPb, ?_⟩
      intro y hPy
      have hy_mem : y ∈ (List.finRange n).filter (fun i => P i) :=
        List.mem_filter.mpr ⟨List.mem_finRange y, hPy⟩
      rw [hfilt] at hy_mem
      simpa using hy_mem

/-- Theorem 3 (Minimal Counterexample Bound):
    If a union-closed family `F` violates Frankl's conjecture, then every non-empty set
    `P ∈ F` must have cardinality at least 3 (`setCard P ≥ 3`). -/
theorem frankl_counterexample_min_size_three {n : Nat} (F : List (FinSet n))
    (hnodup : F.Nodup) (huc : IsUnionClosed F)
    (hcounter : ∀ x : Fin n, 2 * freq F x < F.length) :
    ∀ P ∈ F, (∃ y : Fin n, P y = true) → setCard P ≥ 3 := by
  intro P hP ⟨y0, hy0⟩
  have hpos : setCard P ≥ 1 := by
    unfold setCard
    have hy_mem : y0 ∈ (List.finRange n).filter (fun i => P i) :=
      List.mem_filter.mpr ⟨List.mem_finRange y0, hy0⟩
    exact List.length_pos_of_mem hy_mem
  have hne1 : setCard P ≠ 1 := by
    intro h1
    rcases exists_singleton_of_card_eq_one P h1 with ⟨a, hPa, hPonly⟩
    have hge := frankl_of_singleton F hnodup huc P hP a hPa hPonly
    have hlt := hcounter a
    omega
  have hne2 : setCard P ≠ 2 := by
    intro h2
    rcases exists_pair_of_card_eq_two P h2 with ⟨a, b, hab, hPa, hPb, hPonly⟩
    rcases frankl_of_pair F hnodup huc P hP a b hab hPa hPb hPonly with hge | hge
    · have := hcounter a; omega
    · have := hcounter b; omega
  omega

/-- Theorem 4 (Sharpness): On `Fin 2`, the full powerset `P(Fin 2)` is union-closed,
    has 4 sets, and every element has frequency exactly 2 (`2 * freq F x = F.length`). -/
def powersetTwo : List (FinSet 2) :=
  [ fun _ => false,
    fun i => i == 0,
    fun i => i == 1,
    fun _ => true ]

theorem powersetTwo_nodup : powersetTwo.Nodup := by
  decide

theorem powersetTwo_union_closed : IsUnionClosed powersetTwo := by
  intro A hA B hB
  simp only [powersetTwo, List.mem_cons, List.not_mem_nil, or_false] at hA hB
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
  all_goals decide

theorem frankl_powerset_two_sharp (x : Fin 2) :
    2 * freq powersetTwo x = powersetTwo.length := by
  decide +revert

end FranklUnionClosed
