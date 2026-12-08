/-
  FrontierMath/ZeroSumEGZ.lean
  ============================
  Additive Combinatorics & Zero-Sum Theory in pure Lean 4 (zero Mathlib, zero `sorry`):
    1. Cauchy–Davenport Theorem (`cauchy_davenport`):
       For any prime `p` and nonempty `A, B ⊆ 𝔽_p`, `min p (|A| + |B| - 1) ≤ |A +_p B|`.
       Proved via Dyson's e-transform + cyclic walk exit lemma.
    2. Prime Erdős–Ginzburg–Ziv Theorem (`egz_prime`):
       Every sequence of `2p - 1` integers contains `p` elements whose sum is divisible by `p`.
    3. Multiplicative EGZ Reduction (`egz_mul`):
       If EGZ holds for `m` and `n`, then EGZ holds for `m * n`.
    4. Full Erdős–Ginzburg–Ziv Theorem (1961) (`erdos_ginzburg_ziv`):
       For every `n ≥ 1`, any sequence of `2n - 1` integers contains `n` elements summing to `0 (mod n)`.
    5. Exact Sharpness (`egz_sharp`):
       For every `n ≥ 1`, there exists a sequence of length `2n - 2` with no `n`-element zero-sum mod `n`.
-/

import FrontierMath.FiniteFieldChar

namespace ZeroSumEGZ

open FiniteFieldChar

/-! ## Part 1: Modular Sumsets & Dyson's e-Transform Helpers -/

/-- Deduplicated list preserving membership. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup_iff (x : Nat) (l : List Nat) :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup t
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hx; right; exact ih.mp hx
      · rintro (rfl | hx)
        · exact h
        · exact ih.mpr hx
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [dedup]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

theorem dedup_eq_self {l : List Nat} (hl : l.Nodup) : dedup l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hnot : a ∉ dedup t := fun h => hl.1 ((mem_dedup_iff a t).mp h)
    simp only [dedup, hnot, ↓reduceIte]
    rw [ih hl.2]

/-- Deduplicated sumset `(A + B) mod p`. -/
def sumsetMod (p : Nat) (A B : List Nat) : List Nat :=
  dedup (A.flatMap (fun a => B.map (fun b => (a + b) % p)))

/-- Sublist of elements of `A` also in `B` (preserving `Nodup`). -/
def interList (A B : List Nat) : List Nat :=
  A.filter (fun x => B.elem x)

/-- Deduplicated union `A ∪ B`. -/
def unionList (A B : List Nat) : List Nat :=
  dedup (A ++ B)

theorem mem_sumsetMod_iff (p : Nat) (A B : List Nat) (x : Nat) :
    x ∈ sumsetMod p A B ↔ ∃ a ∈ A, ∃ b ∈ B, (a + b) % p = x := by
  unfold sumsetMod
  rw [mem_dedup_iff]
  simp only [List.mem_flatMap, List.mem_map]

theorem nodup_sumsetMod (p : Nat) (A B : List Nat) : (sumsetMod p A B).Nodup :=
  nodup_dedup _

theorem nodup_interList {A : List Nat} (hA : A.Nodup) (B : List Nat) :
    (interList A B).Nodup :=
  hA.filter _

theorem mem_interList_iff (x : Nat) (A B : List Nat) :
    x ∈ interList A B ↔ x ∈ A ∧ x ∈ B := by
  simp [interList, List.mem_filter]

theorem nodup_unionList (A B : List Nat) : (unionList A B).Nodup :=
  nodup_dedup _

theorem mem_unionList_iff (x : Nat) (A B : List Nat) :
    x ∈ unionList A B ↔ x ∈ A ∨ x ∈ B := by
  unfold unionList
  rw [mem_dedup_iff, List.mem_append]

theorem length_union_add_inter (A B : List Nat) (hA : A.Nodup) (hB : B.Nodup) :
    (unionList A B).length + (interList A B).length = A.length + B.length := by
  induction A generalizing B with
  | nil =>
    simp only [unionList, interList, List.nil_append, List.filter_nil, List.length_nil,
               Nat.zero_add, Nat.add_zero]
    rw [dedup_eq_self hB]
  | cons a t ih =>
    have ht : t.Nodup := (List.nodup_cons.mp hA).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hA).1
    have ih_len := ih B ht hB
    by_cases haB : a ∈ B
    · have hinter : (interList (a :: t) B).length = (interList t B).length + 1 := by
        simp [interList, haB]
      have hunion : (unionList (a :: t) B).length = (unionList t B).length := by
        have hsub1 : ∀ x, x ∈ dedup ((a :: t) ++ B) ↔ x ∈ dedup (t ++ B) := by
          intro x
          rw [mem_dedup_iff, mem_dedup_iff, List.mem_append, List.mem_append, List.mem_cons]
          constructor
          · rintro (⟨rfl | hxt⟩ | hxB)
            · right; exact haB
            · left; exact hxt
            · right; exact hxB
          · rintro (hxt | hxB)
            · left; right; exact hxt
            · right; exact hxB
        have hle1 := length_le_of_nodup_subset (nodup_dedup ((a :: t) ++ B)) (fun x hx => (hsub1 x).mp hx)
        have hle2 := length_le_of_nodup_subset (nodup_dedup (t ++ B)) (fun x hx => (hsub1 x).mpr hx)
        unfold unionList
        omega
      rw [hunion, hinter]
      simp only [List.length_cons]
      omega
    · have hinter : (interList (a :: t) B).length = (interList t B).length := by
        simp [interList, haB]
      have ha_not_tb : a ∉ t ++ B := by
        rw [List.mem_append]; exact fun h => h.elim ha_not_t haB
      have hunion : (unionList (a :: t) B).length = (unionList t B).length + 1 := by
        unfold unionList
        simp only [List.cons_append]
        have hnot_dedup : a ∉ dedup (t ++ B) := fun h => ha_not_tb ((mem_dedup_iff a _).mp h)
        simp only [dedup, hnot_dedup, ↓reduceIte, List.length_cons]
      rw [hunion, hinter]
      simp only [List.length_cons]
      omega

theorem sumsetMod_lt (p : Nat) (hp : 0 < p) (A B : List Nat) :
    ∀ x ∈ sumsetMod p A B, x < p := by
  intro x hx
  rcases (mem_sumsetMod_iff p A B x).mp hx with ⟨a, _, b, _, rfl⟩
  exact Nat.mod_lt _ hp

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | a :: t, hl, 0, 0, _, _, _ => rfl
  | a :: t, hl, 0, j' + 1, _, hj, h => by
    rw [List.nodup_cons] at hl
    exfalso
    apply hl.1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    rw [h]
    exact List.getElem_mem _
  | a :: t, hl, i' + 1, 0, hi, _, h => by
    rw [List.nodup_cons] at hl
    exfalso
    apply hl.1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    rw [← h]
    exact List.getElem_mem _
  | a :: t, hl, i' + 1, j' + 1, hi, hj, h => by
    rw [List.nodup_cons] at hl
    have hij := nodup_getElem_inj hl.2 (by simp at hi; omega) (by simp at hj; omega) h
    omega

private theorem strong_nat_ind (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have hle : ∀ n m, m ≤ n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact h m (fun k hk => by omega)
    | succ k ih => intro m hm; exact h m (fun r hr => ih r (by omega))
  intro n
  exact hle n n (Nat.le_refl n)

theorem translate_mod_inj (p s : Nat) :
    ∀ x y, x < p → y < p → (x + s) % p = (y + s) % p → x = y := by
  intro x y hx hy h
  by_cases hp : p = 0
  · omega
  · have h1 : ((x + s) % p + (p - s % p)) % p = ((y + s) % p + (p - s % p)) % p := by
      rw [h]
    have hs : s % p < p := Nat.mod_lt s (by omega)
    have hdiv := Nat.div_add_mod s p
    have hx' : ((x + s) % p + (p - s % p)) % p = x := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : x + s + (p - s % p) = x + (s / p + 1) * p := by
        have h1' : (s / p + 1) * p = p * (s / p) + p := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hy' : ((y + s) % p + (p - s % p)) % p = y := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : y + s + (p - s % p) = y + (s / p + 1) * p := by
        have h1' : (s / p + 1) * p = p * (s / p) + p := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    omega

theorem nodup_translate_mod (p s : Nat) (L : List Nat) (hL : L.Nodup) (hlt : ∀ x ∈ L, x < p) :
    (L.map (fun x => (x + s) % p)).Nodup := by
  apply nodup_map_inj (fun x => (x + s) % p) hL
  intro x hx y hy hxy
  exact translate_mod_inj p s x y (hlt x hx) (hlt y hy) hxy

theorem length_sumsetMod_translate (p s : Nat) (A B : List Nat) :
    (sumsetMod p A (B.map (fun b => (b + s) % p))).length = (sumsetMod p A B).length := by
  let B' := B.map (fun b => (b + s) % p)
  have hfwd : ∀ x ∈ sumsetMod p A B, (x + s) % p ∈ sumsetMod p A B' := by
    intro x hx
    rcases (mem_sumsetMod_iff p A B x).mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [mem_sumsetMod_iff]
    refine ⟨a, ha, (b + s) % p, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [Nat.add_mod a ((b + s) % p), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    rw [Nat.add_mod ((a + b) % p) s, Nat.mod_mod, ← Nat.add_mod]
  have hbwd : ∀ y ∈ sumsetMod p A B', ∃ x ∈ sumsetMod p A B, (x + s) % p = y := by
    intro y hy
    rcases (mem_sumsetMod_iff p A B' y).mp hy with ⟨a, ha, b', hb', rfl⟩
    rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
    refine ⟨(a + b) % p, (mem_sumsetMod_iff p A B _).mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [Nat.add_mod ((a + b) % p) s, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [Nat.add_mod a ((b + s) % p), Nat.mod_mod, ← Nat.add_mod]
  by_cases hp : p = 0
  · subst hp
    have hmap : ∀ (L : List Nat), (dedup (L.map (fun x => x + s))).length = (dedup L).length := by
      intro L
      have h1' : ((dedup L).map (fun x => x + s)).Nodup :=
        nodup_map_inj (fun x => x + s) (nodup_dedup L) (fun x _ y _ h => by omega)
      have hsub1 : ∀ y, y ∈ dedup (L.map (fun x => x + s)) ↔ y ∈ (dedup L).map (fun x => x + s) := by
        intro y
        rw [mem_dedup_iff, List.mem_map, List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_dedup_iff x L).mpr hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_dedup_iff x L).mp hx, rfl⟩
      have hle1 := length_le_of_nodup_subset (nodup_dedup _) (fun y hy => (hsub1 y).mp hy)
      have hle2 := length_le_of_nodup_subset h1' (fun y hy => (hsub1 y).mpr hy)
      rw [List.length_map] at hle1 hle2
      omega
    clear hfwd hbwd
    have hmap2 : (A.flatMap (fun a => (B.map (fun b => (b + s) % 0)).map (fun b => (a + b) % 0))) =
        (A.flatMap (fun a => B.map (fun b => (a + b) % 0))).map (fun x => x + s) := by
      induction A with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, List.map_append]
        rw [ih]
        congr 1
        simp only [List.map_map]
        congr 1
        funext b
        simp [Nat.add_assoc]
    unfold sumsetMod
    rw [hmap2, hmap]
  · have hp_pos : 0 < p := by omega
    have hnodup_map : ((sumsetMod p A B).map (fun x => (x + s) % p)).Nodup :=
      nodup_translate_mod p s (sumsetMod p A B) (nodup_sumsetMod p A B) (sumsetMod_lt p hp_pos A B)
    have hle1 : ((sumsetMod p A B).map (fun x => (x + s) % p)).length ≤ (sumsetMod p A B').length :=
      length_le_of_nodup_subset hnodup_map (fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hfwd x hx)
    rw [List.length_map] at hle1
    have hle2 : (sumsetMod p A B').length ≤ ((sumsetMod p A B).map (fun x => (x + s) % p)).length :=
      length_le_of_nodup_subset (nodup_sumsetMod p A B') (fun y hy => by
        rcases hbwd y hy with ⟨x, hx, rfl⟩
        exact List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [List.length_map] at hle2
    change (sumsetMod p A B').length = (sumsetMod p A B).length
    omega

/-- Cyclic walk exit lemma: for a prime `p`, nonempty `A ⊂ [0, p)` with `|A| < p`,
    and nonzero step `0 < d < p`, there exists `a ∈ A` such that `(a + d) % p ∉ A`. -/
private theorem cyclic_walk_exit {p : Nat} (hp : IsPrime p) (A : List Nat)
    (_hA_nodup : A.Nodup) (hA_lt : ∀ x ∈ A, x < p) (hA_ne : A ≠ []) (hA_card : A.length < p)
    (d : Nat) (hd0 : 0 < d) (hdp : d < p) :
    ∃ a ∈ A, (a + d) % p ∉ A := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hmiss : ∃ u, u < p ∧ u ∉ A := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ u ∈ List.range p, u ∈ A := by
      intro u hu
      have hup : u < p := List.mem_range.mp hu
      apply Classical.byContradiction
      intro hnotin
      exact hno ⟨u, hup, hnotin⟩
    have hle := length_le_of_nodup_subset List.nodup_range hall
    rw [List.length_range] at hle
    omega
  rcases hmiss with ⟨u, hu_lt, hu_notin⟩
  rcases List.exists_cons_of_ne_nil hA_ne with ⟨a0, _, ha0_eq⟩
  have ha0 : a0 ∈ A := by rw [ha0_eq]; simp
  have ha0_lt : a0 < p := hA_lt a0 ha0
  let diff := (u + p - a0) % p
  let k := (diff * invMod p d) % p
  have hinv_spec := mul_invMod_eq_one hp (by rw [Nat.mod_eq_of_lt hdp]; omega : d % p ≠ 0)
  have hwalk_u : (a0 + k * d) % p = u := by
    have hk_mod : (k * d) % p = diff := by
      dsimp only [k]
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (invMod p d) d, Nat.mul_mod diff,
          hinv_spec, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)
    rw [Nat.add_mod a0 (k * d), hk_mod]
    dsimp only [diff]
    rw [← Nat.add_mod]
    have hsum : a0 + (u + p - a0) = p + u := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
  -- Now we have k with (a0 + k * d) % p ∉ A. Take minimal such k by strong induction.
  have hmin : ∀ m : Nat, (a0 + m * d) % p ∉ A → ∃ a ∈ A, (a + d) % p ∉ A := by
    intro m
    induction m using strong_nat_ind with
    | h m ih =>
      intro hm_notin
      cases m with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt ha0_lt] at hm_notin
        exact absurd ha0 hm_notin
      | succ m' =>
        by_cases hm'_in : (a0 + m' * d) % p ∈ A
        · refine ⟨(a0 + m' * d) % p, hm'_in, ?_⟩
          rw [Nat.add_mod ((a0 + m' * d) % p) d, Nat.mod_mod, ← Nat.add_mod]
          have hsum : a0 + m' * d + d = a0 + (m' + 1) * d := by
            rw [Nat.succ_mul]; omega
          rw [hsum]
          exact hm_notin
        · exact ih m' (Nat.lt_succ_self m') hm'_in
  exact hmin k (hwalk_u.symm ▸ hu_notin)

/-! ## Part 2: Cauchy–Davenport Theorem -/

/-- **Theorem 1 (Cauchy–Davenport Theorem)**:
    For any prime `p` and nonempty `A, B ⊆ 𝔽_p`,
    `min p (|A| + |B| - 1) ≤ |A +_p B|`. -/
theorem cauchy_davenport {p : Nat} (hp : IsPrime p) :
    ∀ (n : Nat) (A B : List Nat),
      B.length = n →
      A.Nodup → (∀ x ∈ A, x < p) → A ≠ [] →
      B.Nodup → (∀ y ∈ B, y < p) → B ≠ [] →
      min p (A.length + B.length - 1) ≤ (sumsetMod p A B).length := by
  intro n
  induction n using strong_nat_ind with
  | h n ih =>
    intro A B hBn hA_nodup hA_lt hA_ne hB_nodup hB_lt hB_ne
    have hp_pos : 0 < p := by have := hp.1; omega
    by_cases hAp : p ≤ A.length
    · -- Case 1: |A| = p (so A covers all of 𝔽_p)
      rcases List.exists_cons_of_ne_nil hB_ne with ⟨b0, _, hb0_eq⟩
      have hb0 : b0 ∈ B := by rw [hb0_eq]; simp
      have hmap_nodup : (A.map (fun a => (a + b0) % p)).Nodup :=
        nodup_translate_mod p b0 A hA_nodup hA_lt
      have hle := length_le_of_nodup_subset hmap_nodup (fun y hy => by
        rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
        exact (mem_sumsetMod_iff p A B _).mpr ⟨a, ha, b0, hb0, rfl⟩)
      rw [List.length_map] at hle
      omega
    · have hA_card : A.length < p := by omega
      rcases List.exists_cons_of_ne_nil hB_ne with ⟨b0, t, hb0_eq⟩
      have hb0 : b0 ∈ B := by rw [hb0_eq]; simp
      have hb0_lt : b0 < p := hB_lt b0 hb0
      cases t with
      | nil =>
        -- Case 2: |B| = 1
        have hBlen : B.length = 1 := by rw [hb0_eq]; rfl
        have hmap_nodup : (A.map (fun a => (a + b0) % p)).Nodup :=
          nodup_translate_mod p b0 A hA_nodup hA_lt
        have hle := length_le_of_nodup_subset hmap_nodup (fun y hy => by
          rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
          exact (mem_sumsetMod_iff p A B _).mpr ⟨a, ha, b0, hb0, rfl⟩)
        rw [List.length_map] at hle
        omega
      | cons b1 t' =>
        -- Case 3: |B| ≥ 2; apply Dyson's e-transform
        have hb1 : b1 ∈ B := by rw [hb0_eq]; simp
        have hb1_lt : b1 < p := hB_lt b1 hb1
        have hb0_ne_b1 : b0 ≠ b1 := by
          have hn1 := hB_nodup
          rw [hb0_eq, List.nodup_cons] at hn1
          intro heq; subst heq; exact hn1.1 (by simp)
        let d := (b1 + p - b0) % p
        have hd0 : 0 < d := by
          have hnz : d ≠ 0 := by
            intro hz
            have h1 : (b1 + p - b0) % p = 0 := hz
            by_cases hge : b0 ≤ b1
            · have : b1 + p - b0 = p + (b1 - b0) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
              omega
            · have : b1 + p - b0 < p := by omega
              rw [Nat.mod_eq_of_lt this] at h1
              omega
          omega
        have hdp : d < p := Nat.mod_lt _ hp_pos
        rcases cyclic_walk_exit hp A hA_nodup hA_lt hA_ne hA_card d hd0 hdp with
          ⟨a, ha_in, had_notin⟩
        have ha_lt : a < p := hA_lt a ha_in
        let s := (a + p - b0) % p
        let B' := B.map (fun b => (b + s) % p)
        have hB'_len : B'.length = B.length := List.length_map _
        have hB'_nodup : B'.Nodup := nodup_translate_mod p s B hB_nodup hB_lt
        have hB'_lt : ∀ y ∈ B', y < p := by
          intro y hy; rcases List.mem_map.mp hy with ⟨b, _, rfl⟩; exact Nat.mod_lt _ hp_pos
        have ha_in_B' : a ∈ B' := by
          refine List.mem_map.mpr ⟨b0, hb0, ?_⟩
          dsimp only [s]
          rw [Nat.add_mod b0 ((a + p - b0) % p), Nat.mod_mod, ← Nat.add_mod]
          have hsum : b0 + (a + p - b0) = p + a := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ha_lt]
        have had_in_B' : (a + d) % p ∈ B' := by
          refine List.mem_map.mpr ⟨b1, hb1, ?_⟩
          dsimp only [s, d]
          rw [Nat.add_mod b1 ((a + p - b0) % p), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod a ((b1 + p - b0) % p), Nat.mod_mod, ← Nat.add_mod]
          have hsum1 : b1 + (a + p - b0) = a + (b1 + p - b0) := by omega
          rw [hsum1]
        let A1 := unionList A B'
        let B1 := interList A B'
        have hA1_nodup : A1.Nodup := nodup_unionList A B'
        have hB1_nodup : B1.Nodup := nodup_interList hA_nodup B'
        have hA1_lt : ∀ x ∈ A1, x < p := by
          intro x hx
          rcases (mem_unionList_iff x A B').mp hx with hxA | hxB'
          · exact hA_lt x hxA
          · exact hB'_lt x hxB'
        have hB1_lt : ∀ x ∈ B1, x < p := by
          intro x hx; exact hA_lt x ((mem_interList_iff x A B').mp hx).1
        have ha_in_B1 : a ∈ B1 := (mem_interList_iff a A B').mpr ⟨ha_in, ha_in_B'⟩
        have ha_in_A1 : a ∈ A1 := (mem_unionList_iff a A B').mpr (Or.inl ha_in)
        have hA1_ne : A1 ≠ [] := fun h => by rw [h] at ha_in_A1; cases ha_in_A1
        have hB1_ne : B1 ≠ [] := fun h => by rw [h] at ha_in_B1; cases ha_in_B1
        have hB1_lt_B' : B1.length < B'.length := by
          have hsub : ∀ x ∈ B1, x ∈ B' := fun x hx => ((mem_interList_iff x A B').mp hx).2
          have hle := length_le_of_nodup_subset hB1_nodup hsub
          have hne : B1.length ≠ B'.length := by
            intro heq
            have hmem := (nodup_subset_iff_equiv_of_length_eq hB1_nodup hB'_nodup heq hsub _).mpr had_in_B'
            exact had_notin ((mem_interList_iff _ A B').mp hmem).1
          omega
        have hB1_lt_n : B1.length < n := by omega
        have hsum_len : A1.length + B1.length = A.length + B'.length :=
          length_union_add_inter A B' hA_nodup hB'_nodup
        have hih := ih B1.length hB1_lt_n A1 B1 rfl hA1_nodup hA1_lt hA1_ne hB1_nodup hB1_lt hB1_ne
        have hsub_sum : ∀ z ∈ sumsetMod p A1 B1, z ∈ sumsetMod p A B' := by
          intro z hz
          rcases (mem_sumsetMod_iff p A1 B1 z).mp hz with ⟨x, hxA1, y, hyB1, rfl⟩
          have hyA : y ∈ A := ((mem_interList_iff y A B').mp hyB1).1
          have hyB' : y ∈ B' := ((mem_interList_iff y A B').mp hyB1).2
          rcases (mem_unionList_iff x A B').mp hxA1 with hxA | hxB'
          · exact (mem_sumsetMod_iff p A B' _).mpr ⟨x, hxA, y, hyB', rfl⟩
          · rw [Nat.add_comm x y]
            exact (mem_sumsetMod_iff p A B' _).mpr ⟨y, hyA, x, hxB', rfl⟩
        have hle_sum : (sumsetMod p A1 B1).length ≤ (sumsetMod p A B').length :=
          length_le_of_nodup_subset (nodup_sumsetMod p A1 B1) hsub_sum
        rw [length_sumsetMod_translate p s A B] at hle_sum
        omega

/-! ## Part 3: Prime Erdős–Ginzburg–Ziv Theorem (`n = p` prime) -/

/-- Index-based sublist specification: `idx` selects `k` distinct positions of `xs`. -/
def ValidIdx {α : Type} (xs : List α) (idx : List Nat) : Prop :=
  idx.Nodup ∧ ∀ i ∈ idx, i < xs.length

def sumByIdx (xs : List Int) (idx : List Nat) : Int :=
  sumList (idx.map (fun i => xs.getD i 0))

/-- Insertion sort on `(value_mod_p, original_index)` pairs. -/
private def insertPair (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertPair x ys

private def sortPairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertPair x (sortPairs xs)

private theorem insertPair_length (x : Nat × Nat) (l : List (Nat × Nat)) :
    (insertPair x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertPair]
    split <;> simp [ih]

private theorem sortPairs_length (l : List (Nat × Nat)) :
    (sortPairs l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortPairs, insertPair_length, ih]

private theorem mem_insertPair_iff (z x : Nat × Nat) (l : List (Nat × Nat)) :
    z ∈ insertPair x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertPair]
  | cons y ys ih =>
    simp only [insertPair]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · right; left; rfl
        · left; rfl
        · right; right; exact h
      · rintro (rfl | rfl | h)
        · right; left; rfl
        · left; rfl
        · right; right; exact h

private theorem mem_sortPairs_iff (z : Nat × Nat) (l : List (Nat × Nat)) :
    z ∈ sortPairs l ↔ z ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortPairs, mem_insertPair_iff, List.mem_cons, ih]

private theorem nodup_insertPair_snd {x : Nat × Nat} {l : List (Nat × Nat)}
    (hl : (l.map Prod.snd).Nodup) (hx : x.2 ∉ l.map Prod.snd) :
    ((insertPair x l).map Prod.snd).Nodup := by
  induction l with
  | nil => simp [insertPair]
  | cons y ys ih =>
    simp only [insertPair]
    split
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨hx, hl⟩
    · simp only [List.map_cons, List.nodup_cons] at hl ⊢
      have hx_ys : x.2 ∉ ys.map Prod.snd := fun h => hx (by simp [h])
      have hy_ne : y.2 ≠ x.2 := fun h => hx (by simp [h])
      refine ⟨?_, ih hl.2 hx_ys⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨z, hz, hzy⟩
      rcases (mem_insertPair_iff z x ys).mp hz with rfl | hzys
      · exact hy_ne hzy.symm
      · exact hl.1 (List.mem_map.mpr ⟨z, hzys, hzy⟩)

private theorem nodup_sortPairs_snd {l : List (Nat × Nat)} (hl : (l.map Prod.snd).Nodup) :
    ((sortPairs l).map Prod.snd).Nodup := by
  induction l with
  | nil => simp [sortPairs]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    apply nodup_insertPair_snd (ih hl.2)
    intro hmem
    rcases List.mem_map.mp hmem with ⟨z, hz, hzx⟩
    have hz' := (mem_sortPairs_iff z xs).mp hz
    exact hl.1 (List.mem_map.mpr ⟨z, hz', hzx⟩)

private def IsSortedFst : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.1 ≤ b.1 ∧ IsSortedFst (b :: t)

private theorem isSortedFst_insertPair (x : Nat × Nat) (l : List (Nat × Nat))
    (hl : IsSortedFst l) : IsSortedFst (insertPair x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertPair]
    split
    · next hxy => exact ⟨hxy, hl⟩
    · next hxy =>
      cases ys with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs =>
        have hyz : y.1 ≤ z.1 := hl.1
        have ih' := ih hl.2
        simp only [insertPair] at ih' ⊢
        by_cases hxz : x.1 ≤ z.1
        · simp only [hxz, ↓reduceIte] at ih' ⊢
          exact ⟨by omega, ih'⟩
        · simp only [hxz, ↓reduceIte] at ih' ⊢
          exact ⟨hyz, ih'⟩

private theorem isSortedFst_sortPairs (l : List (Nat × Nat)) : IsSortedFst (sortPairs l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact isSortedFst_insertPair x (sortPairs xs) ih

private theorem isSortedFst_getElem_mono {l : List (Nat × Nat)} (hs : IsSortedFst l) :
    ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i].1 ≤ l[j].1 := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a t ih =>
    cases t with
    | nil =>
      intro i j hi hj _
      simp at hi hj
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; exact Nat.le_refl _
    | cons b t' =>
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j' =>
          have h1 : a.1 ≤ b.1 := hs.1
          have h2 := ih hs.2 0 j' (by simp) (by simp at hj; omega) (Nat.zero_le j')
          exact Nat.le_trans h1 h2
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hs.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem isSortedFst_eq_run {l : List (Nat × Nat)} (hs : IsSortedFst l)
    (i k : Nat) (hk : i + k < l.length) (heq : (l[i]'(by omega)).1 = l[i + k].1) :
    ∀ t (ht : t ≤ k), (l[i + t]'(by omega)).1 = (l[i]'(by omega)).1 := by
  intro t ht
  have h1 := isSortedFst_getElem_mono hs i (i + t) (by omega) (by omega) (by omega)
  have h2 := isSortedFst_getElem_mono hs (i + t) (i + k) (by omega) hk (by omega)
  omega

/-- Clean inductive step for EGZ on prime `p`: builds the reachable sumset with index witnesses. -/
private theorem egz_prime_sumset {p : Nat} (hp : IsPrime p) (xs : List Int)
    (pairs : List ((Nat × Nat) × (Nat × Nat)))
    (hpairs_diff : ∀ ab ∈ pairs, ab.1.1 < p ∧ ab.2.1 < p ∧ ab.1.1 ≠ ab.2.1)
    (hpairs_disj : ((pairs.flatMap (fun ab => [ab.1.2, ab.2.2]))).Nodup)
    (hpairs_src : ∀ ab ∈ pairs,
      ab.1.2 < xs.length ∧ (xs.getD ab.1.2 0) % (p : Int) = (ab.1.1 : Int) ∧
      ab.2.2 < xs.length ∧ (xs.getD ab.2.2 0) % (p : Int) = (ab.2.1 : Int))
    (initVal initIdx : Nat)
    (hinit_lt : initVal < p)
    (hinit_src : initIdx < xs.length ∧ (xs.getD initIdx 0) % (p : Int) = (initVal : Int))
    (hinit_disj : initIdx ∉ pairs.flatMap (fun ab => [ab.1.2, ab.2.2])) :
    ∃ (S : List Nat), S.Nodup ∧ (∀ r ∈ S, r < p) ∧
      min p (1 + pairs.length) ≤ S.length ∧
      (∀ r ∈ S, ∃ idxs : List Nat, idxs.Nodup ∧ idxs.length = 1 + pairs.length ∧
        (∀ idx ∈ idxs, idx = initIdx ∨ idx ∈ pairs.flatMap (fun ab => [ab.1.2, ab.2.2])) ∧
        (sumByIdx xs idxs) % (p : Int) = (r : Int)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  induction pairs with
  | nil =>
    refine ⟨[initVal], (by simp : [initVal].Nodup), fun r hr => by simp at hr; subst hr; exact hinit_lt,
      by simp; omega, ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    refine ⟨[initIdx], (by simp : [initIdx].Nodup), rfl, fun idx h => by simp at h; left; exact h, ?_⟩
    unfold sumByIdx
    simp only [List.map_cons, List.map_nil, sumList, Int.add_zero]
    exact hinit_src.2
  | cons ab rest ih =>
    have hdisj_cons : (ab.1.2 :: ab.2.2 :: rest.flatMap (fun ab => [ab.1.2, ab.2.2])).Nodup := by
      simpa [List.flatMap_cons] using hpairs_disj
    have hab_ne : ab.1.2 ≠ ab.2.2 := by
      rw [List.nodup_cons] at hdisj_cons
      intro h; exact hdisj_cons.1 (by simp [h])
    have hdisj_rest : (rest.flatMap (fun ab => [ab.1.2, ab.2.2])).Nodup := by
      rw [List.nodup_cons, List.nodup_cons] at hdisj_cons
      exact hdisj_cons.2.2
    have hinit_rest : initIdx ∉ rest.flatMap (fun ab => [ab.1.2, ab.2.2]) := by
      intro h; apply hinit_disj; simp [List.flatMap_cons, h]
    have hinit_ne1 : initIdx ≠ ab.1.2 := by
      intro h; apply hinit_disj; simp [List.flatMap_cons, h]
    have hinit_ne2 : initIdx ≠ ab.2.2 := by
      intro h; apply hinit_disj; simp [List.flatMap_cons, h]
    have h1_not_rest : ab.1.2 ∉ rest.flatMap (fun ab => [ab.1.2, ab.2.2]) := by
      rw [List.nodup_cons] at hdisj_cons
      intro h; exact hdisj_cons.1 (by simp [h])
    have h2_not_rest : ab.2.2 ∉ rest.flatMap (fun ab => [ab.1.2, ab.2.2]) := by
      rw [List.nodup_cons, List.nodup_cons] at hdisj_cons
      exact hdisj_cons.2.1
    rcases ih
      (fun xy hxy => hpairs_diff xy (List.mem_cons_of_mem _ hxy))
      hdisj_rest
      (fun xy hxy => hpairs_src xy (List.mem_cons_of_mem _ hxy))
      hinit_rest with
      ⟨S, hS_nodup, hS_lt, hS_len, hS_wit⟩
    have hS_ne : S ≠ [] := by
      intro h; rw [h] at hS_len; simp at hS_len; omega
    have hab_diff := hpairs_diff ab List.mem_cons_self
    have hab_src := hpairs_src ab List.mem_cons_self
    let B := [ab.1.1, ab.2.1]
    have hB_nodup : B.Nodup := by simp [B, hab_diff.2.2]
    have hB_lt : ∀ y ∈ B, y < p := by
      intro y hy; simp only [B, List.mem_cons] at hy
      rcases hy with rfl | rfl | h_nil
      · exact hab_diff.1
      · exact hab_diff.2.1
      · cases h_nil
    have hCD := cauchy_davenport hp B.length S B rfl hS_nodup hS_lt hS_ne hB_nodup hB_lt (by simp [B])
    refine ⟨sumsetMod p S B, nodup_sumsetMod p S B, sumsetMod_lt p hp_pos S B, ?_, ?_⟩
    · simp only [B, List.length_cons, List.length_nil] at hCD ⊢
      omega
    · intro r hr
      rcases (mem_sumsetMod_iff p S B r).mp hr with ⟨s, hs, b, hb, rfl⟩
      rcases hS_wit s hs with ⟨idxs, hidxs_nodup, hidxs_len, hidxs_sub, hidxs_sum⟩
      simp only [B, List.mem_cons] at hb
      rcases hb with rfl | rfl | h_nil
      · have hnot : ab.1.2 ∉ idxs := by
          intro hmem
          rcases hidxs_sub ab.1.2 hmem with heq | hrest
          · exact hinit_ne1 heq.symm
          · exact h1_not_rest hrest
        refine ⟨ab.1.2 :: idxs, List.nodup_cons.mpr ⟨hnot, hidxs_nodup⟩, by simp [hidxs_len]; omega, ?_, ?_⟩
        · intro idx hidx
          simp only [List.mem_cons] at hidx
          rcases hidx with rfl | hidx'
          · right; simp [List.flatMap_cons]
          · rcases hidxs_sub idx hidx' with rfl | hrest
            · left; rfl
            · right; simp [List.flatMap_cons, hrest]
        · unfold sumByIdx at hidxs_sum ⊢
          simp only [List.map_cons, sumList]
          have hmod : (xs.getD ab.1.2 0 + sumList (idxs.map (fun i => xs.getD i 0))) % (p : Int) =
              ((ab.1.1 : Int) + (s : Int)) % (p : Int) := by
            rw [Int.add_emod, hab_src.2.1, hidxs_sum]
          rw [hmod]
          rw [← Int.natCast_add, ← Int.natCast_emod, Nat.add_comm]
      · have hnot : ab.2.2 ∉ idxs := by
          intro hmem
          rcases hidxs_sub ab.2.2 hmem with heq | hrest
          · exact hinit_ne2 heq.symm
          · exact h2_not_rest hrest
        refine ⟨ab.2.2 :: idxs, List.nodup_cons.mpr ⟨hnot, hidxs_nodup⟩, by simp [hidxs_len]; omega, ?_, ?_⟩
        · intro idx hidx
          simp only [List.mem_cons] at hidx
          rcases hidx with rfl | hidx'
          · right; simp [List.flatMap_cons]
          · rcases hidxs_sub idx hidx' with rfl | hrest
            · left; rfl
            · right; simp [List.flatMap_cons, hrest]
        · unfold sumByIdx at hidxs_sum ⊢
          simp only [List.map_cons, sumList]
          have hmod : (xs.getD ab.2.2 0 + sumList (idxs.map (fun i => xs.getD i 0))) % (p : Int) =
              ((ab.2.1 : Int) + (s : Int)) % (p : Int) := by
            rw [Int.add_emod, hab_src.2.2.2, hidxs_sum]
          rw [hmod]
          rw [← Int.natCast_add, ← Int.natCast_emod, Nat.add_comm]
      · cases h_nil

/-- **Theorem 2 (Prime Erdős–Ginzburg–Ziv Theorem)**:
    For any prime `p` and any sequence `xs` of `2p - 1` integers, there exists a `p`-element
    index subset `idx` whose sum is divisible by `p`. -/
theorem egz_prime {p : Nat} (hp : IsPrime p) (xs : List Int) (hlen : xs.length = 2 * p - 1) :
    ∃ idx : List Nat, ValidIdx xs idx ∧ idx.length = p ∧ (p : Int) ∣ sumByIdx xs idx := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  let raw := (List.range xs.length).map (fun i => ((xs.getD i 0 % (p : Int)).toNat, i))
  let L := sortPairs raw
  have hraw_len : raw.length = 2 * p - 1 := by simp [raw, hlen]
  have hL_len : L.length = 2 * p - 1 := by rw [sortPairs_length, hraw_len]
  have hraw_snd : (raw.map Prod.snd).Nodup := by
    have hmap : raw.map Prod.snd = List.range xs.length := by
      dsimp only [raw]; rw [List.map_map]
      have hfn : (Prod.snd ∘ fun i => ((xs.getD i 0 % (p : Int)).toNat, i)) = id := rfl
      rw [hfn, List.map_id]
    rw [hmap]
    exact List.nodup_range
  have hL_snd : (L.map Prod.snd).Nodup := nodup_sortPairs_snd hraw_snd
  have hL_sorted : IsSortedFst L := isSortedFst_sortPairs raw
  have hL_prop : ∀ z ∈ L, z.1 < p ∧ z.2 < xs.length ∧ (xs.getD z.2 0) % (p : Int) = (z.1 : Int) := by
    intro z hz
    have hz' := (mem_sortPairs_iff z raw).mp hz
    rcases List.mem_map.mp hz' with ⟨i, hi, rfl⟩
    have hi_lt : i < xs.length := List.mem_range.mp hi
    have hmod_nonneg : 0 ≤ xs.getD i 0 % (p : Int) := Int.emod_nonneg _ (by omega)
    have hmod_lt : xs.getD i 0 % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
    refine ⟨by omega, hi_lt, ?_⟩
    dsimp only
    rw [Int.ofNat_toNat, Int.max_eq_left hmod_nonneg]
  have hL_getD : ∀ k (hk : k < L.length), L.getD k (0, 0) = L[k]'hk := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, L.getElem?_eq_getElem hk]
  by_cases hrun : ∃ i, i < p ∧ (L.getD i (0, 0)).1 = (L.getD (i + (p - 1)) (0, 0)).1
  · rcases hrun with ⟨i, hip, heq⟩
    rw [hL_getD i (by omega), hL_getD (i + (p - 1)) (by omega)] at heq
    have hrun_eq := isSortedFst_eq_run hL_sorted i (p - 1) (by omega) heq
    let slice := (List.range p).map (fun t => L.getD (i + t) (0, 0))
    let idx := slice.map Prod.snd
    refine ⟨idx, ⟨?_, ?_⟩, ?_, ?_⟩
    · have hmap_idx : idx = (List.range p).map (fun t => (L.getD (i + t) (0, 0)).2) := by
        simp [idx, slice, List.map_map]
      rw [hmap_idx]
      apply nodup_map_inj _ List.nodup_range
      intro a ha b hb hab
      have ha_lt : a < p := List.mem_range.mp ha
      have hb_lt : b < p := List.mem_range.mp hb
      rw [hL_getD (i + a) (by omega), hL_getD (i + b) (by omega)] at hab
      have hget : (L.map Prod.snd)[i + a]'(by simp; omega) = (L.map Prod.snd)[i + b]'(by simp; omega) := by
        simpa using hab
      have hinj := nodup_getElem_inj hL_snd (by simp; omega) (by simp; omega) hget
      omega
    · intro j hj
      rcases List.mem_map.mp hj with ⟨z, hz, rfl⟩
      rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
      have ht_lt : t < p := List.mem_range.mp ht
      rw [hL_getD (i + t) (by omega)]
      exact (hL_prop _ (List.getElem_mem _)).2.1
    · simp [idx, slice]
    · unfold sumByIdx
      have hmod_each : ∀ j ∈ idx, (xs.getD j 0) % (p : Int) = ((L[i]'(by omega)).1 : Int) := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨z, hz, rfl⟩
        rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
        have ht_lt : t < p := List.mem_range.mp ht
        have ht_le : t ≤ p - 1 := by omega
        rw [hL_getD (i + t) (by omega)]
        have hprop := (hL_prop (L[i + t]'(by omega)) (List.getElem_mem (by omega))).2.2
        rw [hprop, hrun_eq t ht_le]
      have hsum_mod_gen : ∀ (l : List Nat),
          (∀ j ∈ l, (xs.getD j 0) % (p : Int) = ((L[i]'(by omega)).1 : Int)) →
          (sumList (l.map (fun j => xs.getD j 0))) % (p : Int) =
          (sumList (l.map (fun _ => ((L[i]'(by omega)).1 : Int)))) % (p : Int) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a t ih_l =>
          intro hme
          simp only [List.map_cons, sumList]
          have ha_mod := hme a (by simp)
          have ht_mod := ih_l (fun j hj => hme j (List.mem_cons_of_mem _ hj))
          rw [Int.add_emod, ha_mod, ht_mod]
          have hlt_piv : ((L[i]'(by omega)).1 : Int) % (p : Int) = ((L[i]'(by omega)).1 : Int) := by
            have h1 := (hL_prop (L[i]'(by omega)) (List.getElem_mem (by omega))).1
            exact Int.emod_eq_of_lt (by omega) (by omega)
          conv => rhs; rw [Int.add_emod, hlt_piv]
      have hsum_mod := hsum_mod_gen idx hmod_each
      rw [Int.dvd_iff_emod_eq_zero, hsum_mod, sumList_map_const]
      have hlen_idx : idx.length = p := by simp [idx, slice]
      rw [hlen_idx]
      have : ((p : Int) * ((L[i]'(by omega)).1 : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
      exact this
  · have hpairs_ne : ∀ i (hi : i < p - 1),
        (L.getD i (0, 0)).1 ≠ (L.getD (i + p) (0, 0)).1 := by
      intro i hi heq_ip
      rw [hL_getD i (by omega), hL_getD (i + p) (by omega)] at heq_ip
      have h1 := isSortedFst_getElem_mono hL_sorted i (i + (p - 1)) (by omega) (by omega) (by omega)
      have h2 := isSortedFst_getElem_mono hL_sorted (i + (p - 1)) (i + p) (by omega) (by omega) (by omega)
      apply hrun
      refine ⟨i, by omega, ?_⟩
      rw [hL_getD i (by omega), hL_getD (i + (p - 1)) (by omega)]
      omega
    let pairs := (List.range (p - 1)).map (fun i =>
      (L.getD i (0, 0), L.getD (i + p) (0, 0)))
    let pivot := L.getD (p - 1) (0, 0)
    have hpairs_len : pairs.length = p - 1 := by simp [pairs]
    have hpairs_diff : ∀ ab ∈ pairs, ab.1.1 < p ∧ ab.2.1 < p ∧ ab.1.1 ≠ ab.2.1 := by
      intro ab hab
      rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
      have hi_lt : i < p - 1 := List.mem_range.mp hi
      have hp1 : L.getD i (0, 0) ∈ L := by rw [hL_getD i (by omega)]; exact List.getElem_mem _
      have hp2' : L.getD (i + p) (0, 0) ∈ L := by rw [hL_getD (i + p) (by omega)]; exact List.getElem_mem _
      exact ⟨(hL_prop _ hp1).1, (hL_prop _ hp2').1, hpairs_ne i hi_lt⟩
    have hpairs_src : ∀ ab ∈ pairs,
        ab.1.2 < xs.length ∧ (xs.getD ab.1.2 0) % (p : Int) = (ab.1.1 : Int) ∧
        ab.2.2 < xs.length ∧ (xs.getD ab.2.2 0) % (p : Int) = (ab.2.1 : Int) := by
      intro ab hab
      rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
      have hi_lt : i < p - 1 := List.mem_range.mp hi
      have hm1 : L.getD i (0, 0) ∈ L := by rw [hL_getD i (by omega)]; exact List.getElem_mem _
      have hm2 : L.getD (i + p) (0, 0) ∈ L := by rw [hL_getD (i + p) (by omega)]; exact List.getElem_mem _
      have p1 := hL_prop _ hm1
      have p2 := hL_prop _ hm2
      exact ⟨p1.2.1, p1.2.2, p2.2.1, p2.2.2⟩
    let posList := (p - 1) :: (List.range (p - 1)).flatMap (fun i => [i, i + p])
    have hpos_nodup : posList.Nodup := by
      have hflat_nodup : ((List.range (p - 1)).flatMap (fun i => [i, i + p])).Nodup := by
        have hsub : ∀ k, (List.range k).Nodup → k ≤ p - 1 →
            ((List.range k).flatMap (fun i => [i, i + p])).Nodup ∧
            ∀ x ∈ (List.range k).flatMap (fun i => [i, i + p]), x < k ∨ (p ≤ x ∧ x < k + p) := by
          intro k
          induction k with
          | zero => simp
          | succ k' ih =>
            intro _ hk'
            rcases ih List.nodup_range (by omega) with ⟨ih_nd, ih_bd⟩
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            refine ⟨List.nodup_append.mpr ⟨ih_nd, by simp; omega, ?_⟩, ?_⟩
            · intro x hx y hy heq
              subst heq
              rcases ih_bd x hx with hx1 | hx2
              · simp only [List.mem_cons] at hy
                rcases hy with rfl | rfl | h_nil
                · omega
                · omega
                · cases h_nil
              · simp only [List.mem_cons] at hy
                rcases hy with rfl | rfl | h_nil
                · omega
                · omega
                · cases h_nil
            · intro x hx
              rcases List.mem_append.mp hx with hx1 | hx2
              · rcases ih_bd x hx1 with h1 | h2
                · left; omega
                · right; omega
              · simp only [List.mem_cons] at hx2
                rcases hx2 with rfl | rfl | h_nil
                · left; omega
                · right; omega
                · cases h_nil
        exact (hsub (p - 1) List.nodup_range (Nat.le_refl _)).1
      refine List.nodup_cons.mpr ⟨?_, hflat_nodup⟩
      intro hmem
      rcases List.mem_flatMap.mp hmem with ⟨i, hi, hmem_i⟩
      have hi_lt : i < p - 1 := List.mem_range.mp hi
      simp only [List.mem_cons] at hmem_i
      rcases hmem_i with h1 | h2 | h_nil
      · omega
      · omega
      · cases h_nil
    have hpos_lt : ∀ pos ∈ posList, pos < L.length := by
      intro pos hpos
      simp only [posList, List.mem_cons, List.mem_flatMap, List.mem_range] at hpos
      rcases hpos with rfl | ⟨i, hi, h_or⟩
      · omega
      · rcases h_or with rfl | rfl | h_nil
        · omega
        · omega
        · cases h_nil
    have hflat_eq : pivot.2 :: pairs.flatMap (fun ab => [ab.1.2, ab.2.2]) =
        posList.map (fun pos => (L.getD pos (0, 0)).2) := by
      dsimp only [posList, pairs, pivot]
      congr 1
      induction (p - 1) with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, List.flatMap_append,
            List.map_append, ih]
        rfl
    have hall_idx_nodup : (pivot.2 :: pairs.flatMap (fun ab => [ab.1.2, ab.2.2])).Nodup := by
      rw [hflat_eq]
      apply nodup_map_inj _ hpos_nodup
      intro a ha b hb hab
      have ha_lt := hpos_lt a ha
      have hb_lt := hpos_lt b hb
      have hga : (L.getD a (0, 0)).2 = (L.map Prod.snd)[a]'(by simp; omega) := by
        simp [List.getD_eq_getElem?_getD, L.getElem?_eq_getElem ha_lt]
      have hgb : (L.getD b (0, 0)).2 = (L.map Prod.snd)[b]'(by simp; omega) := by
        simp [List.getD_eq_getElem?_getD, L.getElem?_eq_getElem hb_lt]
      rw [hga, hgb] at hab
      exact nodup_getElem_inj hL_snd (by simp; omega) (by simp; omega) hab
    have hdisj_pairs := (List.nodup_cons.mp hall_idx_nodup).2
    have hinit_disj := (List.nodup_cons.mp hall_idx_nodup).1
    have hpiv_mem : pivot ∈ L := by
      dsimp only [pivot]; rw [hL_getD (p - 1) (by omega)]; exact List.getElem_mem _
    have hpiv_prop := hL_prop pivot hpiv_mem
    rcases egz_prime_sumset hp xs pairs hpairs_diff hdisj_pairs hpairs_src
      pivot.1 pivot.2 hpiv_prop.1 ⟨hpiv_prop.2.1, hpiv_prop.2.2⟩ hinit_disj with
      ⟨S, hS_nodup, hS_lt, hS_len, hS_wit⟩
    have hS_len_p : p ≤ S.length := by
      rw [hpairs_len] at hS_len
      omega
    have h0_in_S : 0 ∈ S := by
      have hsub_range : ∀ r ∈ S, r ∈ List.range p := fun r hr => List.mem_range.mpr (hS_lt r hr)
      have hle_p := length_le_of_nodup_subset hS_nodup hsub_range
      rw [List.length_range] at hle_p
      have heq_p : S.length = (List.range p).length := by rw [List.length_range]; omega
      exact (nodup_subset_iff_equiv_of_length_eq hS_nodup List.nodup_range heq_p hsub_range 0).mpr
        (List.mem_range.mpr hp_pos)
    rcases hS_wit 0 h0_in_S with ⟨idx, hidx_nodup, hidx_len, hidx_sub, hidx_sum⟩
    refine ⟨idx, ⟨hidx_nodup, ?_⟩, ?_, ?_⟩
    · intro j hj
      rcases hidx_sub j hj with rfl | hrest
      · exact hpiv_prop.2.1
      · rcases List.mem_flatMap.mp hrest with ⟨ab, hab, hj_ab⟩
        have hsrc := hpairs_src ab hab
        simp only [List.mem_cons] at hj_ab
        rcases hj_ab with rfl | rfl | h_nil
        · exact hsrc.1
        · exact hsrc.2.2.1
        · cases h_nil
    · rw [hpairs_len] at hidx_len; omega
    · rw [Int.dvd_iff_emod_eq_zero, hidx_sum]; rfl

/-! ## Part 4: Multiplicative EGZ Reduction & Full Theorem -/

/-- EGZ property for a given modulus `n ≥ 1`. -/
def EGZProp (n : Nat) : Prop :=
  ∀ (xs : List Int), xs.length = 2 * n - 1 →
    ∃ idx : List Nat, ValidIdx xs idx ∧ idx.length = n ∧ (n : Int) ∣ sumByIdx xs idx

/-- Lifting an index subset from a filtered sublist `avail : List Nat` back to `xs`. -/
private theorem egz_extract_block {n : Nat} (_hn : 0 < n) (hEGZ : EGZProp n)
    (xs : List Int) (avail : List Nat) (havail_nd : avail.Nodup)
    (_havail_lt : ∀ i ∈ avail, i < xs.length) (havail_len : 2 * n - 1 ≤ avail.length) :
    ∃ (block : List Nat), block.Nodup ∧ block.length = n ∧
      (∀ i ∈ block, i ∈ avail) ∧ (n : Int) ∣ sumByIdx xs block := by
  let subIdx := avail.take (2 * n - 1)
  have hsub_len : subIdx.length = 2 * n - 1 := by
    simp [subIdx, List.length_take]; omega
  let subXs := subIdx.map (fun i => xs.getD i 0)
  have hsubXs_len : subXs.length = 2 * n - 1 := by simp [subXs, hsub_len]
  rcases hEGZ subXs hsubXs_len with ⟨jdx, ⟨hj_nd, hj_lt⟩, hj_len, hj_dvd⟩
  let block := jdx.map (fun j => subIdx.getD j 0)
  refine ⟨block, ?_, ?_, ?_, ?_⟩
  · apply nodup_map_inj _ hj_nd
    intro a ha b hb hab
    have ha_lt : a < subIdx.length := by rw [hsub_len, ← hsubXs_len]; exact hj_lt a ha
    have hb_lt : b < subIdx.length := by rw [hsub_len, ← hsubXs_len]; exact hj_lt b hb
    have hsub_nd : subIdx.Nodup := List.Nodup.sublist (List.take_sublist _ _) havail_nd
    have hga : subIdx.getD a 0 = subIdx[a]'ha_lt := by
      simp [List.getD_eq_getElem?_getD, subIdx.getElem?_eq_getElem ha_lt]
    have hgb : subIdx.getD b 0 = subIdx[b]'hb_lt := by
      simp [List.getD_eq_getElem?_getD, subIdx.getElem?_eq_getElem hb_lt]
    rw [hga, hgb] at hab
    exact nodup_getElem_inj hsub_nd ha_lt hb_lt hab
  · simp [block, hj_len]
  · intro i hi
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have hj_lt' : j < subIdx.length := by rw [hsub_len, ← hsubXs_len]; exact hj_lt j hj
    have hga : subIdx.getD j 0 = subIdx[j]'hj_lt' := by
      simp [List.getD_eq_getElem?_getD, subIdx.getElem?_eq_getElem hj_lt']
    rw [hga]
    exact List.mem_of_mem_take (List.getElem_mem _)
  · have hsum_eq : sumByIdx xs block = sumByIdx subXs jdx := by
      unfold sumByIdx
      congr 1
      dsimp only [block]
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      have hj_lt' : j < subIdx.length := by rw [hsub_len, ← hsubXs_len]; exact hj_lt j hj
      have hga : subIdx.getD j 0 = subIdx[j]'hj_lt' := by
        simp [List.getD_eq_getElem?_getD, subIdx.getElem?_eq_getElem hj_lt']
      have hgb : subXs.getD j 0 = xs.getD (subIdx[j]'hj_lt') 0 := by
        dsimp only [subXs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj_lt')]
        simp
      dsimp only [Function.comp_def]
      rw [hga, hgb]
    rw [hsum_eq]
    exact hj_dvd

private theorem filter_split_length (p : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Extract `k` pairwise-disjoint `n`-element blocks from `avail` whenever `avail.length ≥ k * n + n - 1`. -/
private theorem egz_extract_blocks {n : Nat} (hn : 0 < n) (hEGZ : EGZProp n) (xs : List Int) :
    ∀ (k : Nat) (avail : List Nat), avail.Nodup → (∀ i ∈ avail, i < xs.length) →
      k * n + (n - 1) ≤ avail.length →
      ∃ blocks : List (List Nat), blocks.length = k ∧
        (∀ b ∈ blocks, b.Nodup ∧ b.length = n ∧ (∀ i ∈ b, i ∈ avail) ∧ (n : Int) ∣ sumByIdx xs b) ∧
        (blocks.flatMap id).Nodup := by
  intro k
  induction k with
  | zero =>
    intro avail _ _ _
    exact ⟨[], rfl, (fun _ h => by cases h), List.nodup_nil⟩
  | succ k' ih =>
    intro avail havail_nd havail_lt havail_len
    have hk1 : (k' + 1) * n = k' * n + n := Nat.succ_mul k' n
    have h2n1 : 2 * n - 1 ≤ avail.length := by
      have : n ≤ k' * n + n := Nat.le_add_left _ _
      omega
    rcases egz_extract_block hn hEGZ xs avail havail_nd havail_lt h2n1 with
      ⟨b, hb_nd, hb_len, hb_sub, hb_dvd⟩
    let avail' := avail.filter (fun i => !b.elem i)
    have havail'_nd : avail'.Nodup := havail_nd.filter _
    have havail'_lt : ∀ i ∈ avail', i < xs.length := fun i hi =>
      havail_lt i (List.mem_filter.mp hi).1
    have havail'_len : k' * n + (n - 1) ≤ avail'.length := by
      have hpart : (avail.filter (fun i => b.elem i)).length + avail'.length = avail.length :=
        filter_split_length (fun i => b.elem i) avail
      have hle_b : (avail.filter (fun i => b.elem i)).length ≤ b.length := by
        apply length_le_of_nodup_subset (havail_nd.filter _)
        intro i hi
        exact by simpa using (List.mem_filter.mp hi).2
      omega
    rcases ih avail' havail'_nd havail'_lt havail'_len with
      ⟨rest, hrest_len, hrest_prop, hrest_flat_nd⟩
    refine ⟨b :: rest, by simp [hrest_len], ?_, ?_⟩
    · intro b' hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'_rest
      · exact ⟨hb_nd, hb_len, hb_sub, hb_dvd⟩
      · rcases hrest_prop b' hb'_rest with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, fun i hi => (List.mem_filter.mp (h3 i hi)).1, h4⟩
    · rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hb_nd, hrest_flat_nd, ?_⟩
      intro x hx y hy heq
      subst heq
      rcases List.mem_flatMap.mp hy with ⟨b', hb'_rest, hx_b'⟩
      have hx_avail' := (hrest_prop b' hb'_rest).2.2.1 x hx_b'
      have hnot : ¬ x ∈ b := by simpa using (List.mem_filter.mp hx_avail').2
      exact hnot hx

private theorem sumList_flatMap_eq {α : Type} (l : List α) (f : α → List Int) :
    sumList (l.flatMap f) = sumList (l.map (fun a => sumList (f a))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, sumList_append, sumList, ih]

/-- **Theorem 3 (Multiplicative EGZ Reduction)**:
    If EGZ holds for `m ≥ 1` and `n ≥ 1`, then EGZ holds for `m * n`. -/
theorem egz_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hEGZm : EGZProp m) (hEGZn : EGZProp n) : EGZProp (m * n) := by
  intro xs hxs_len
  have hlen_bound : (2 * m - 1) * n + (n - 1) ≤ (List.range xs.length).length := by
    rw [List.length_range, hxs_len]
    have h1 : 2 * m - 1 + 1 = 2 * m := by omega
    have : (2 * m - 1) * n + n = 2 * (m * n) := by
      calc (2 * m - 1) * n + n = (2 * m - 1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * m) * n := by rw [h1]
        _ = 2 * (m * n) := Nat.mul_assoc 2 m n
    omega
  rcases egz_extract_blocks hn hEGZn xs (2 * m - 1) (List.range xs.length)
    List.nodup_range (fun i hi => List.mem_range.mp hi) hlen_bound with
    ⟨blocks, hblocks_len, hblocks_prop, hblocks_nd⟩
  let qList : List Int := blocks.map (fun b => sumByIdx xs b / (n : Int))
  have hq_len : qList.length = 2 * m - 1 := by simp [qList, hblocks_len]
  rcases hEGZm qList hq_len with ⟨jdx, ⟨hj_nd, hj_lt⟩, hj_len, hj_dvd⟩
  let chosenBlocks := jdx.map (fun j => blocks.getD j [])
  let idx := chosenBlocks.flatMap id
  refine ⟨idx, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- idx.Nodup
    have hsub_nd : ∀ j ∈ jdx, j < blocks.length := fun j hj => by
      have := hj_lt j hj; simp [qList] at this; exact this
    -- Since jdx.Nodup and blocks.flatMap id is Nodup, chosenBlocks.flatMap id is Nodup
    have hblocks_inj : ∀ j1 ∈ jdx, ∀ j2 ∈ jdx, j1 ≠ j2 →
        ∀ x ∈ blocks.getD j1 [], x ∉ blocks.getD j2 [] := by
      intro j1 hj1 j2 hj2 hne x hx1 hx2
      have hj1_lt := hsub_nd j1 hj1
      have hj2_lt := hsub_nd j2 hj2
      -- Find x twice in blocks.flatMap id at different block positions -> contradicts hblocks_nd
      clear hq_len hj_len hj_dvd hlen_bound
      exfalso
      have h1 : blocks.getD j1 [] = blocks[j1]'hj1_lt := by
        simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hj1_lt]
      have h2 : blocks.getD j2 [] = blocks[j2]'hj2_lt := by
        simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hj2_lt]
      rw [h1] at hx1; rw [h2] at hx2
      -- Prove general lemma: if (l.flatMap id).Nodup and j1 < j2 < l.length, then l[j1] and l[j2] are disjoint
      have hdisj_gen : ∀ (l : List (List Nat)), (l.flatMap id).Nodup →
          ∀ a b (ha : a < l.length) (hb : b < l.length), a < b →
          ∀ y ∈ l[a], y ∉ l[b] := by
        intro l
        induction l with
        | nil => intro _ a _ ha; simp at ha
        | cons hd tl ih_l =>
          intro hnd a b ha hb hab y hya hyb
          rw [List.flatMap_cons] at hnd
          have hpair := List.nodup_append.mp hnd
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              have hb' : b' < tl.length := by simp at hb; exact hb
              have hy_tl : y ∈ tl.flatMap id :=
                List.mem_flatMap.mpr ⟨tl[b']'hb', List.getElem_mem _, hyb⟩
              exact hpair.2.2 y hya y hy_tl rfl
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              exact ih_l hpair.2.1 a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega) y hya hyb
      by_cases h12 : j1 < j2
      · exact hdisj_gen blocks hblocks_nd j1 j2 hj1_lt hj2_lt h12 x hx1 hx2
      · have h21 : j2 < j1 := by omega
        exact hdisj_gen blocks hblocks_nd j2 j1 hj2_lt hj1_lt h21 x hx2 hx1
    clear hq_len hj_len hj_dvd hlen_bound
    have hflat_nd : ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, k < blocks.length) →
        (∀ k ∈ ks, (blocks.getD k []).Nodup) →
        (∀ k1 ∈ ks, ∀ k2 ∈ ks, k1 ≠ k2 → ∀ x ∈ blocks.getD k1 [], x ∉ blocks.getD k2 []) →
        ((ks.map (fun j => blocks.getD j [])).flatMap id).Nodup := by
      intro ks
      induction ks with
      | nil => simp
      | cons k t ih_ks =>
        intro hk_nd hk_lt hk_each_nd hk_disj
        rw [List.nodup_cons] at hk_nd
        simp only [List.map_cons, List.flatMap_cons]
        apply List.nodup_append.mpr
        refine ⟨hk_each_nd k (by simp), ih_ks hk_nd.2 (fun j hj => hk_lt j (by simp [hj]))
          (fun j hj => hk_each_nd j (by simp [hj]))
          (fun k1 hk1 k2 hk2 hne => hk_disj k1 (by simp [hk1]) k2 (by simp [hk2]) hne), ?_⟩
        intro x hx y hy heq
        subst heq
        rcases List.mem_flatMap.mp hy with ⟨b', hb', hx_b'⟩
        rcases List.mem_map.mp hb' with ⟨k2, hk2, rfl⟩
        have hne : k ≠ k2 := fun h => hk_nd.1 (h ▸ hk2)
        exact hk_disj k (by simp) k2 (by simp [hk2]) hne x hx hx_b'
    exact hflat_nd jdx hj_nd hsub_nd (fun k hk => by
      have hk_lt := hsub_nd k hk
      have heq : blocks.getD k [] = blocks[k]'hk_lt := by
        simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hk_lt]
      rw [heq]
      exact (hblocks_prop _ (List.getElem_mem _)).1) hblocks_inj
  · intro i hi
    rcases List.mem_flatMap.mp hi with ⟨b, hb, hib⟩
    rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
    have hj_lt' : j < blocks.length := by have := hj_lt j hj; simp [qList] at this; exact this
    have heq : blocks.getD j [] = blocks[j]'hj_lt' := by
      simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hj_lt']
    rw [heq] at hib
    exact List.mem_range.mp ((hblocks_prop _ (List.getElem_mem _)).2.2.1 i hib)
  · -- idx.length = m * n
    have hlen_each : ∀ b ∈ chosenBlocks, b.length = n := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      have hj_lt' : j < blocks.length := by have := hj_lt j hj; simp [qList] at this; exact this
      have heq : blocks.getD j [] = blocks[j]'hj_lt' := by
        simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hj_lt']
      rw [heq]
      exact (hblocks_prop _ (List.getElem_mem _)).2.1
    have hsum_len : ∀ (bs : List (List Nat)), (∀ b ∈ bs, b.length = n) →
        (bs.flatMap id).length = bs.length * n := by
      intro bs
      induction bs with
      | nil => simp
      | cons b t ih_bs =>
        intro hb_len
        simp only [List.flatMap_cons, List.length_append, List.length_cons, id]
        rw [hb_len b (by simp), ih_bs (fun x hx => hb_len x (by simp [hx])), Nat.succ_mul, Nat.add_comm]
    rw [hsum_len chosenBlocks hlen_each]
    have hcb_len : chosenBlocks.length = m := by simp [chosenBlocks, hj_len]
    rw [hcb_len]
  · -- (m * n : Int) ∣ sumByIdx xs idx
    have hsum_eq : sumByIdx xs idx = (n : Int) * sumByIdx qList jdx := by
      unfold sumByIdx
      dsimp only [idx, chosenBlocks]
      have hmap_flat : ((jdx.map (fun j => blocks.getD j [])).flatMap id).map (fun i => xs.getD i 0) =
          (jdx.map (fun j => (blocks.getD j []).map (fun i => xs.getD i 0))).flatMap id := by
        clear hq_len hj_len hj_dvd hlen_bound hj_nd hj_lt
        induction jdx with
        | nil => rfl
        | cons j t ih_j =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]
          rw [ih_j]
          rfl
      rw [hmap_flat, sumList_flatMap_eq, List.map_map]
      have hcongr : jdx.map ((fun a => sumList (id a)) ∘ fun j => (blocks.getD j []).map (fun i => xs.getD i 0)) =
          (jdx.map (fun j => qList.getD j 0)).map (fun q => (n : Int) * q) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        have hj_lt' : j < blocks.length := by have := hj_lt j hj; simp [qList] at this; exact this
        have hblk : blocks.getD j [] = blocks[j]'hj_lt' := by
          simp [List.getD_eq_getElem?_getD, blocks.getElem?_eq_getElem hj_lt']
        have hq_elem : qList.getD j 0 = (sumByIdx xs (blocks[j]'hj_lt')) / (n : Int) := by
          dsimp only [qList]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj_lt')]
          simp
        have hdvd := (hblocks_prop (blocks[j]'hj_lt') (List.getElem_mem hj_lt')).2.2.2
        dsimp only [Function.comp_def, id]
        rw [hblk, hq_elem]
        change sumByIdx xs (blocks[j]'hj_lt') = (n : Int) * (sumByIdx xs (blocks[j]'hj_lt') / (n : Int))
        exact (Int.mul_ediv_cancel' hdvd).symm
      rw [hcongr, sumList_map_mul_left]
      have hq_id : List.map (fun q : Int => q) (List.map (fun j => qList.getD j 0) jdx) =
          List.map (fun j => qList.getD j 0) jdx := by simp
      rw [hq_id]
    rw [hsum_eq]
    rcases hj_dvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    exact (Int.mul_assoc (n : Int) (m : Int) k).symm.trans (by rw [Int.mul_comm (n : Int) (m : Int)])

/-- Helper: smallest prime factor of `n ≥ 2`. -/
private def minFacAux (n d : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else minFacAux n (d + 1) fuel'

private theorem minFacAux_spec (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hdiv : ∀ k, 2 ≤ k → k < d → n % k ≠ 0) (hfuel : n ≤ d + fuel) :
    IsPrime (minFacAux n d fuel) ∧ minFacAux n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero =>
    have hd_ge : n ≤ d := hfuel
    have hprime : IsPrime n := by
      refine ⟨hn, ?_⟩
      intro k hk1 hk2 hdvd
      exact hdiv k hk1 (by omega) (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    exact ⟨hprime, Nat.dvd_refl n⟩
  | succ fuel' ih =>
    simp only [minFacAux]
    split
    · next hsq =>
      have hprime : IsPrime n := by
        refine ⟨hn, ?_⟩
        intro k hk1 hk2
        by_cases hkd : k < d
        · intro hdvd; exact hdiv k hk1 hkd (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · intro hdvd
          rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_cases hq0 : q = 0
            · rw [hq0, Nat.mul_zero] at hq; omega
            · by_cases hq1 : q = 1
              · rw [hq1, Nat.mul_one] at hq; omega
              · omega
          have hq_lt : q < d := by
            have : d * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
            have : n < k * d := Nat.lt_of_lt_of_le hsq this
            rw [hq] at this
            exact Nat.lt_of_mul_lt_mul_left this
          have hq_dvd : n % q = 0 := by rw [hq, Nat.mul_mod_left]
          exact hdiv q hq2 hq_lt hq_dvd
      exact ⟨hprime, Nat.dvd_refl n⟩
    · split
      · next hmod0 =>
        have hprime : IsPrime d := by
          refine ⟨hd, ?_⟩
          intro k hk1 hk2 hdvd
          have hk_dvd_n : n % k = 0 := by
            rcases hdvd with ⟨a, ha⟩
            have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod0
            rcases hd_dvd with ⟨b, hb⟩
            rw [hb, ha, Nat.mul_assoc, Nat.mul_mod_right]
          exact hdiv k hk1 (by omega) hk_dvd_n
        exact ⟨hprime, Nat.dvd_of_mod_eq_zero hmod0⟩
      · next hmod_ne =>
        apply ih (d + 1) (by omega)
        · intro k hk1 hk2
          by_cases hkd : k = d
          · subst hkd; exact hmod_ne
          · exact hdiv k hk1 (by omega)
        · omega

/-- **Theorem 4 (Full Erdős–Ginzburg–Ziv Theorem, 1961)**:
    For every `n ≥ 1` and every sequence `xs` of `2n - 1` integers, there exists an `n`-element
    index subset `idx` whose sum is divisible by `n`. -/
theorem erdos_ginzburg_ziv : ∀ (n : Nat), 0 < n → EGZProp n := by
  intro n
  induction n using strong_nat_ind with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      intro xs hxs
      refine ⟨[0], ⟨(by simp : [0].Nodup), fun i hi => by simp at hi; subst hi; omega⟩, rfl, ?_⟩
      simp [sumByIdx, sumList]
    · have hn2 : 2 ≤ n := by omega
      have hfac := minFacAux_spec n 2 n hn2 (by omega) (fun k hk1 hk2 => by omega) (by omega)
      let p := minFacAux n 2 n
      have hp : IsPrime p := hfac.1
      rcases hfac.2 with ⟨m, hm⟩
      have hp2 : 2 ≤ p := hp.1
      have hp_pos : 0 < p := by omega
      have hm_pos : 0 < m := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.mul_zero] at hm; omega
        · omega
      have hm_lt : m < n := by
        have h1 : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
        rw [Nat.one_mul, ← hm] at h1
        exact h1
      rw [hm]
      exact egz_mul hp_pos hm_pos (egz_prime hp) (ih m hm_lt hm_pos)

/-! ## Part 5: Exact Sharpness (`2n - 2` Lower Bound) -/

/-- **Theorem 5 (Exact Sharpness of EGZ)**:
    For every `n ≥ 1`, the sequence `0^(n-1) ++ 1^(n-1)` of length `2n - 2` has NO `n`-element
    index subset whose sum is divisible by `n`. -/
theorem egz_sharp (n : Nat) (hn : 0 < n) :
    ∃ xs : List Int, xs.length = 2 * n - 2 ∧
      ∀ idx : List Nat, ValidIdx xs idx → idx.length = n → ¬ ((n : Int) ∣ sumByIdx xs idx) := by
  let xs : List Int := List.replicate (n - 1) 0 ++ List.replicate (n - 1) 1
  refine ⟨xs, ?_, ?_⟩
  · simp [xs]; omega
  · intro idx ⟨hidx_nd, hidx_lt⟩ hidx_len hdvd
    let ones := idx.filter (fun i => decide (n - 1 ≤ i))
    have hones_pos : 1 ≤ ones.length := by
      by_cases h0 : ones.length = 0
      · have hzero : ∀ i ∈ idx, i < n - 1 := by
          intro i hi
          by_cases hge : n - 1 ≤ i
          · have hmem : i ∈ ones := List.mem_filter.mpr ⟨hi, decide_eq_true hge⟩
            have hpos : 0 < ones.length := by
              cases hones : ones with
              | nil => rw [hones] at hmem; cases hmem
              | cons _ _ => simp
            omega
          · omega
        have hle := length_le_of_nodup_subset hidx_nd (fun i hi => List.mem_range.mpr (hzero i hi))
        rw [List.length_range] at hle
        omega
      · omega
    have hones_le : ones.length ≤ n - 1 := by
      have hsub : ∀ i ∈ ones, i ∈ (List.range (n - 1)).map (fun t => t + (n - 1)) := by
        intro i hi
        have hi_idx := (List.mem_filter.mp hi).1
        have hi_ge : n - 1 ≤ i := of_decide_eq_true (List.mem_filter.mp hi).2
        have hi_lt := hidx_lt i hi_idx
        have hxs_len : xs.length = 2 * n - 2 := by simp [xs]; omega
        refine List.mem_map.mpr ⟨i - (n - 1), List.mem_range.mpr (by omega), by omega⟩
      have hle := length_le_of_nodup_subset (hidx_nd.filter _) hsub
      simp only [List.length_map, List.length_range] at hle
      exact hle
    have hsum_eq : sumByIdx xs idx = (ones.length : Int) := by
      unfold sumByIdx
      clear hidx_nd hidx_len hones_pos hones_le hdvd
      induction idx with
      | nil => simp [ones]
      | cons i t ih =>
        have hi_lt : i < xs.length := hidx_lt i (by simp)
        have ih' := ih (fun j hj => hidx_lt j (List.mem_cons_of_mem _ hj))
        simp only [List.map_cons, sumList]
        dsimp only [ones] at ih' ⊢
        simp only [List.filter_cons]
        by_cases hge : n - 1 ≤ i
        · have h1 : xs.getD i 0 = 1 := by
            dsimp only [xs]
            rw [List.getD_eq_getElem?_getD, xs.getElem?_eq_getElem hi_lt]
            simp only [Option.getD_some]
            have hlen_rep : (List.replicate (n - 1) (0 : Int)).length ≤ i := by simp; omega
            rw [List.getElem_append_right hlen_rep]
            simp
          have hdec : decide (n - 1 ≤ i) = true := decide_eq_true hge
          simp only [hdec, ↓reduceIte, List.length_cons, h1, ih']
          omega
        · have h0 : xs.getD i 0 = 0 := by
            dsimp only [xs]
            rw [List.getD_eq_getElem?_getD, xs.getElem?_eq_getElem hi_lt]
            simp only [Option.getD_some]
            have hlen_rep : i < (List.replicate (n - 1) (0 : Int)).length := by simp; omega
            rw [List.getElem_append_left hlen_rep]
            simp
          have hdec : decide (n - 1 ≤ i) = false := decide_eq_false hge
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, h0, ih', Int.zero_add]
    rw [hsum_eq] at hdvd
    rcases hdvd with ⟨k, hk⟩
    by_cases hk0 : k ≤ 0
    · have : (n : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
      omega
    · have hk1 : 1 ≤ k := by omega
      have : (n : Int) * 1 ≤ (n : Int) * k := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega

end ZeroSumEGZ
