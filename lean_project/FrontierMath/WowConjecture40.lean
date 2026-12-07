import FrontierMath.WowConjecture84Proofs

/-!
# Formal Analysis of Written on the Wall II — Conjecture 40

This module formalizes WOWII Conjecture 40 in pure Lean 4:
For any nontrivial connected finite simple graph `G` (`2 ≤ n`),
`2 * f(G) ≥ p(G) + b(G) + 1`,
where:
- `f(G)` (`maxInducedForest`) is the maximum order of an induced forest,
- `b(G)` (`maxInducedBipartite`) is the maximum order of an induced bipartite subgraph,
- `p(G)` (`pathCoverNumber`) is the minimum number of vertex-disjoint paths covering `V(G)`.

We prove:
1. `forest_add_one_of_independent`: adding any single vertex to an independent set yields an induced forest.
2. `two_mul_forest_ge_bipartite_add_two`: `b(G) + 2 ≤ 2 * f(G)` for every nontrivial connected graph.
3. `two_mul_forest_ge_bipartite_add_three_of_odd`: `b(G) + 3 ≤ 2 * f(G)` when `b(G)` is odd.
4. Complete resolution of Conjecture 40 for all traceable graphs (`p(G) = 1`) and all
   graphs with `p(G) = 2` and odd `b(G)`.
5. `conjecture40_counterexample_necessary_conditions`: any counterexample must satisfy
   `2 ≤ p(G)` and `(p(G) = 2 → b(G) % 2 = 0)`.
6. `conjecture40_sharp_C4`: sharpness on `C4` (`p = 1, b = 4, f = 3`).
-/

namespace WowConjecture40

open Classical
open WowConjecture84

section Definitions

variable {n : Nat} (G : FinGraph n)

/-- A vertex subset `S : Fin n → Bool` induces a forest if it contains no simple cycle of length ≥ 3. -/
def IsInducedForest (S : Fin n → Bool) : Prop :=
  ¬ HasSimpleCycleIn G S

/-- An independent set in `G`. -/
def IsIndependent (X : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, X u = true → X v = true → G.adj u v = false

/-- A vertex subset `S` induces a bipartite subgraph if it admits a proper 2-coloring. -/
def IsInducedBipartite (S : Fin n → Bool) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v : Fin n,
    S u = true → S v = true → G.adj u v = true → col u ≠ col v

/-- Maximum order of an induced forest in `G`. -/
theorem maxInducedForest_exists :
    ∃ k, (∃ S : Fin n → Bool, IsInducedForest G S ∧ subsetCard S = k) ∧
      ∀ m, (∃ S : Fin n → Bool, IsInducedForest G S ∧ subsetCard S = m) → m ≤ k :=
  exists_greatest_le
    (fun k => ∃ S : Fin n → Bool, IsInducedForest G S ∧ subsetCard S = k)
    n
    (by
      left
      let S0 : Fin n → Bool := fun _ => false
      refine ⟨S0, ?_, ?_⟩
      · rintro ⟨c, hlen, _, hcS, _, _⟩
        have h0 : 0 < c.length := by omega
        have := hcS (c[0]'h0) (List.getElem_mem h0)
        simp [S0] at this
      · unfold subsetCard
        induction (List.finRange n) with
        | nil => simp
        | cons a t ih => simp [S0, ih])
    (fun k ⟨S, _, hcard⟩ => hcard ▸ subsetCard_le S)

noncomputable def maxInducedForest : Nat :=
  Classical.choose (maxInducedForest_exists G)

theorem le_maxInducedForest (S : Fin n → Bool) (hS : IsInducedForest G S) :
    subsetCard S ≤ maxInducedForest G :=
  (Classical.choose_spec (maxInducedForest_exists G)).2 (subsetCard S) ⟨S, hS, rfl⟩

/-- Maximum order of an induced bipartite subgraph in `G`. -/
theorem maxInducedBipartite_exists :
    ∃ k, (∃ S : Fin n → Bool, IsInducedBipartite G S ∧ subsetCard S = k) ∧
      ∀ m, (∃ S : Fin n → Bool, IsInducedBipartite G S ∧ subsetCard S = m) → m ≤ k :=
  exists_greatest_le
    (fun k => ∃ S : Fin n → Bool, IsInducedBipartite G S ∧ subsetCard S = k)
    n
    (by
      left
      let S0 : Fin n → Bool := fun _ => false
      refine ⟨S0, ⟨fun _ => false, fun u v hu => by simp [S0] at hu⟩, ?_⟩
      unfold subsetCard
      induction (List.finRange n) with
      | nil => simp
      | cons a t ih => simp [S0, ih])
    (fun k ⟨S, _, hcard⟩ => hcard ▸ subsetCard_le S)

noncomputable def maxInducedBipartite : Nat :=
  Classical.choose (maxInducedBipartite_exists G)

theorem le_maxInducedBipartite (S : Fin n → Bool) (hS : IsInducedBipartite G S) :
    subsetCard S ≤ maxInducedBipartite G :=
  (Classical.choose_spec (maxInducedBipartite_exists G)).2 (subsetCard S) ⟨S, hS, rfl⟩

/-- A path cover of `G` is a list of vertex-disjoint simple paths covering every vertex in `Fin n`. -/
def IsPathCover (P : List (List (Fin n))) : Prop :=
  (∀ p ∈ P, IsWalkList G p ∧ p.Nodup) ∧
  P.flatten.Nodup ∧
  (∀ v : Fin n, v ∈ P.flatten)

theorem pathCover_exists :
    ∃ k, ∃ P : List (List (Fin n)), IsPathCover G P ∧ P.length = k := by
  let P0 : List (List (Fin n)) := (List.finRange n).map (fun v => [v])
  refine ⟨P0.length, P0, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
    exact ⟨trivial, by simp⟩
  · have hflat : P0.flatten = List.finRange n := by
      dsimp [P0]
      clear P0
      induction (List.finRange n) with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hflat]
    exact List.nodup_finRange n
  · intro v
    have hflat : P0.flatten = List.finRange n := by
      dsimp [P0]
      clear P0
      induction (List.finRange n) with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hflat]
    exact List.mem_finRange v

/-- Minimum number of vertex-disjoint paths covering `V(G)`. -/
noncomputable def pathCoverNumber : Nat :=
  Classical.choose (exists_least _ (pathCover_exists G))

theorem pathCoverNumber_spec :
    ∃ P : List (List (Fin n)), IsPathCover G P ∧ P.length = pathCoverNumber G :=
  (Classical.choose_spec (exists_least _ (pathCover_exists G))).1

theorem pathCoverNumber_le (P : List (List (Fin n))) (hP : IsPathCover G P) :
    pathCoverNumber G ≤ P.length :=
  Classical.byContradiction fun hlt => by
    have hmin := (Classical.choose_spec (exists_least _ (pathCover_exists G))).2
    exact hmin P.length (Nat.lt_of_not_le hlt) ⟨P, hP, rfl⟩

theorem pathCoverNumber_pos (hn : 0 < n) : 1 ≤ pathCoverNumber G := by
  rcases pathCoverNumber_spec G with ⟨P, hP, hlen⟩
  have hv : (⟨0, hn⟩ : Fin n) ∈ P.flatten := hP.2.2 ⟨0, hn⟩
  cases hP_nil : P with
  | nil =>
    rw [hP_nil] at hv
    simp at hv
  | cons p ps =>
    rw [hP_nil] at hlen
    simp at hlen
    omega

end Definitions

section StructuralTheorems

variable {n : Nat} (G : FinGraph n)

/-- Helper: in any cycle `c` of length ≥ 3 with `c.Nodup` inside `X ∪ {y}`,
    there are two adjacent vertices in `c` both distinct from `y`. -/
theorem cycle_has_adj_pair_ne {c : List (Fin n)} (hlen : 3 ≤ c.length) (hnodup : c.Nodup)
    (hcwalk : IsWalkList G c)
    (hclast : ∀ u v, c.head? = some u → c.getLast? = some v → G.adj v u = true)
    (y : Fin n) :
    ∃ u v : Fin n, u ∈ c ∧ v ∈ c ∧ u ≠ y ∧ v ≠ y ∧ G.adj u v = true := by
  have hcw := (isWalkList_iff_getElem G c).mp hcwalk
  have hc_adj_step : ∀ a b (ha : a < c.length) (hb : b < c.length),
      b = (a + 1) % c.length → G.adj c[a] c[b] = true := by
    intro a b ha hb hab
    by_cases hlast : a + 1 < c.length
    · have : b = a + 1 := by rw [hab, Nat.mod_eq_of_lt hlast]
      subst this; exact hcw.2 a hlast
    · have ha_eq : a = c.length - 1 := by omega
      have hb_eq : b = 0 := by
        rw [hab, ha_eq, show c.length - 1 + 1 = c.length from by omega, Nat.mod_self]
      subst ha_eq; subst hb_eq
      have hhead : c.head? = some c[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have hgl : c.getLast? = some c[c.length - 1] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact hclast c[0] c[c.length - 1] hhead hgl
  by_cases h0 : c[0]'(by omega) = y
  · -- c[1] and c[2] cannot equal y by Nodup
    have h1 : c[1]'(by omega) ≠ y := fun h => by
      have heq : c[0]'(by omega) = c[1]'(by omega) := by rw [h0, h]
      have := nodup_getElem_inj hnodup (by omega) (by omega) heq
      omega
    have h2 : c[2]'(by omega) ≠ y := fun h => by
      have heq : c[0]'(by omega) = c[2]'(by omega) := by rw [h0, h]
      have := nodup_getElem_inj hnodup (by omega) (by omega) heq
      omega
    exact ⟨c[1], c[2], List.getElem_mem _, List.getElem_mem _, h1, h2, hcw.2 1 (by omega)⟩
  · by_cases h1 : c[1]'(by omega) = y
    · -- c[2] ≠ y and c[(2+1) % c.length] ≠ y
      have h2 : c[2]'(by omega) ≠ y := fun h => by
        have heq : c[1]'(by omega) = c[2]'(by omega) := by rw [h1, h]
        have := nodup_getElem_inj hnodup (by omega) (by omega) heq
        omega
      let k3 := 3 % c.length
      have hk3_lt : k3 < c.length := Nat.mod_lt _ (by omega)
      have hk3_ne1 : k3 ≠ 1 := by
        dsimp [k3]
        by_cases hc3 : c.length = 3
        · rw [hc3, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : c[k3]'hk3_lt ≠ y := fun h => by
        have heq : c[1]'(by omega) = c[k3]'hk3_lt := by rw [h1, h]
        exact hk3_ne1 (nodup_getElem_inj hnodup (by omega) hk3_lt heq).symm
      exact ⟨c[2], c[k3], List.getElem_mem _, List.getElem_mem _, h2, h3,
        hc_adj_step 2 k3 (by omega) hk3_lt rfl⟩
    · exact ⟨c[0], c[1], List.getElem_mem _, List.getElem_mem _, h0, h1, hcw.2 0 (by omega)⟩

/-- Adding a new element `y` (`X y = false`) increases `subsetCard` by 1. -/
theorem subsetCard_insert (X : Fin n → Bool) (y : Fin n) (hy : X y = false) :
    subsetCard (fun x => X x || (x == y)) = subsetCard X + 1 := by
  let S : Fin n → Bool := fun x => X x || (x == y)
  unfold subsetCard
  have hcount_split : ∀ (l : List (Fin n)), l.Nodup → y ∈ l →
      l.countP S = l.countP X + 1 := by
    intro l hnd hmem
    induction l with
    | nil => contradiction
    | cons a t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hmem
      simp only [List.countP_cons]
      rcases hmem with heq_ay | ht
      · have hay : a = y := heq_ay.symm
        subst hay
        have hS_a : S a = true := by simp [S]
        have hX_a : X a = false := hy
        have ha_not : a ∉ t := hnd.1
        have hrest : t.countP S = t.countP X := by
          clear ih hS_a hX_a hnd
          induction t with
          | nil => simp
          | cons b r ihr =>
            simp only [List.mem_cons] at ha_not
            have hba : b ≠ a := fun h => ha_not (Or.inl h.symm)
            have hnr : a ∉ r := fun h => ha_not (Or.inr h)
            simp only [List.countP_cons, ihr hnr]
            have hSb : S b = X b := by simp [S, beq_false_of_ne hba]
            rw [hSb]
        rw [hS_a, hX_a, hrest]
        simp
      · have hay : a ≠ y := fun h => hnd.1 (h ▸ ht)
        have hSa : S a = X a := by simp [S, beq_false_of_ne hay]
        rw [hSa, ih hnd.2 ht]
        cases X a <;> simp <;> omega
  exact hcount_split (List.finRange n) (List.nodup_finRange n) (List.mem_finRange y)

/-- **Core Lemma 1**: Adding any single vertex `y ∉ X` to an independent set `X`
    produces an induced forest of order `|X| + 1`. -/
theorem forest_add_one_of_independent (X : Fin n → Bool) (hX : IsIndependent G X)
    (y : Fin n) (hy : X y = false) :
    let S := fun x => X x || (x == y)
    IsInducedForest G S ∧ subsetCard S = subsetCard X + 1 := by
  intro S
  refine ⟨?_, subsetCard_insert X y hy⟩
  rintro ⟨c, hlen, hnodup, hcS, hcwalk, hclast⟩
  rcases cycle_has_adj_pair_ne G hlen hnodup hcwalk hclast y with
    ⟨u, v, hu_mem, hv_mem, hu_ne, hv_ne, hadj⟩
  have hu_X : X u = true := by
    have h := hcS u hu_mem
    dsimp [S] at h
    have hby : (u == y) = false := beq_false_of_ne hu_ne
    simpa [hby] using h
  have hv_X : X v = true := by
    have h := hcS v hv_mem
    dsimp [S] at h
    have hby : (v == y) = false := beq_false_of_ne hv_ne
    simpa [hby] using h
  have hf := hX u v hu_X hv_X
  rw [hadj] at hf
  contradiction

theorem subsetCard_partition (B col : Fin n → Bool) :
    subsetCard B = subsetCard (fun x => B x && col x) + subsetCard (fun x => B x && !col x) := by
  unfold subsetCard
  induction (List.finRange n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases B a <;> cases col a <;> simp <;> omega

theorem not_independent_univ (hn : 2 ≤ n) (hconn : Connected G) :
    ¬ IsIndependent G (fun _ => true) := by
  intro hind
  let u0 : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  rcases hconn u0 u1 with ⟨p, hp⟩
  have hne : u0 ≠ u1 := by
    intro h
    have : (0 : Nat) = 1 := congrArg Fin.val h
    omega
  have hw := (isWalkList_iff_getElem G p).mp hp.1
  have hp_pos : 0 < p.length := by
    cases p with | nil => exact absurd rfl hw.1 | cons _ _ => simp
  have hp_ge2 : 2 ≤ p.length :=
    Classical.byContradiction fun hlt => by
      have hp1 : p.length = 1 := by omega
      have hu : p[0]'(by omega) = u0 := isWalk_head_getElem G hp hp_pos
      have hv : p[p.length - 1]'(by omega) = u1 := isWalk_last_getElem G hp hp_pos
      have h0 : p.length - 1 = 0 := by omega
      simp only [h0, hu] at hv
      exact hne hv
  have hadj := hw.2 0 (by omega)
  have hf := hind (p[0]'(by omega)) (p[1]'(by omega)) rfl rfl
  rw [hadj] at hf
  contradiction

/-- **Core Lemma 2**: For every nontrivial connected graph (`2 ≤ n`),
    `maxInducedBipartite G + 2 ≤ 2 * maxInducedForest G`. -/
theorem two_mul_forest_ge_bipartite_add_two (hn : 2 ≤ n) (hconn : Connected G) :
    maxInducedBipartite G + 2 ≤ 2 * maxInducedForest G := by
  have hspec := (Classical.choose_spec (maxInducedBipartite_exists G)).1
  rcases hspec with ⟨B, ⟨col, hcol⟩, hb_card⟩
  have hb_eq : maxInducedBipartite G = subsetCard B := hb_card.symm
  let X : Fin n → Bool := fun x => B x && col x
  let Y : Fin n → Bool := fun x => B x && !col x
  have hpart : subsetCard B = subsetCard X + subsetCard Y := subsetCard_partition B col
  have hX_ind : IsIndependent G X := fun u v hu hv => by
    have hBu : B u = true := by simpa [X] using (Bool.and_eq_true _ _ ▸ hu).1
    have hBv : B v = true := by simpa [X] using (Bool.and_eq_true _ _ ▸ hv).1
    have hcu : col u = true := by simp [X] at hu; exact hu.2
    have hcv : col v = true := by simp [X] at hv; exact hv.2
    cases hadj : G.adj u v
    · rfl
    · exact absurd (hcv ▸ hcu) (hcol u v hBu hBv hadj)
  have hY_ind : IsIndependent G Y := fun u v hu hv => by
    have hBu : B u = true := by simp [Y] at hu; exact hu.1
    have hBv : B v = true := by simp [Y] at hv; exact hv.1
    have hcu : col u = false := by simp [Y] at hu; exact hu.2
    have hcv : col v = false := by simp [Y] at hv; exact hv.2
    cases hadj : G.adj u v
    · rfl
    · exact absurd (hcv ▸ hcu) (hcol u v hBu hBv hadj)
  -- Helper: if one side X is at least the other Y, and there exists y with X y = false and B y = true (so Y y = true), we win!
  have win_of_witness : ∀ (A C : Fin n → Bool), IsIndependent G A →
      subsetCard B = subsetCard A + subsetCard C →
      subsetCard C ≤ subsetCard A →
      (∃ y, C y = true ∧ A y = false) →
      maxInducedBipartite G + 2 ≤ 2 * maxInducedForest G := by
    intro A C hA hsum hle ⟨y, _, hyA⟩
    have hfor := forest_add_one_of_independent G A hA y hyA
    have hfm := le_maxInducedForest G _ hfor.1
    rw [hfor.2] at hfm
    omega
  have no_empty_side : ∀ (A C : Fin n → Bool), IsIndependent G A →
      (∀ x, B x = true → A x = true ∨ C x = true) →
      (∀ y, C y = false) → False := by
    intro A C hA hcover hC_false
    have hB_ind : IsIndependent G B := fun u v hu hv => by
      have hAu : A u = true := by rcases hcover u hu with h | h; exact h; rw [hC_false u] at h; contradiction
      have hAv : A v = true := by rcases hcover v hv with h | h; exact h; rw [hC_false v] at h; contradiction
      exact hA u v hAu hAv
    have hex_out : ∃ z : Fin n, B z = false :=
      Classical.byContradiction fun hno => by
        have hall : ∀ z : Fin n, B z = true := fun z =>
          Classical.byContradiction fun h => hno ⟨z, Bool.eq_false_iff.mpr h⟩
        exact not_independent_univ G hn hconn (fun u v _ _ => hB_ind u v (hall u) (hall v))
    rcases hex_out with ⟨z, hz⟩
    let B' : Fin n → Bool := fun x => B x || (x == z)
    have hB'_bip : IsInducedBipartite G B' := by
      refine ⟨fun x => B x, fun u v hu hv hadj => ?_⟩
      dsimp [B'] at hu hv
      by_cases huz : u = z
      · subst huz
        have hvz : v ≠ u := fun h => by subst h; rw [G.loopless] at hadj; contradiction
        have hBv : B v = true := by simpa [beq_false_of_ne hvz] using hv
        simp [hz, hBv]
      · have hBu : B u = true := by simpa [beq_false_of_ne huz] using hu
        by_cases hvz : v = z
        · subst hvz; simp [hBu, hz]
        · have hBv : B v = true := by simpa [beq_false_of_ne hvz] using hv
          have := hB_ind u v hBu hBv
          rw [hadj] at this; contradiction
    have hcard_B' : subsetCard B' = subsetCard B + 1 := subsetCard_insert B z hz
    have hle_B := le_maxInducedBipartite G B' hB'_bip
    omega
  by_cases hxy : subsetCard Y ≤ subsetCard X
  · have hexY : ∃ y, Y y = true :=
      Classical.byContradiction fun hno =>
        no_empty_side X Y hX_ind
          (fun x hx => by
            cases hcx : col x
            · exact Or.inr (by simp [Y, hx, hcx])
            · exact Or.inl (by simp [X, hx, hcx]))
          (fun y => Bool.eq_false_iff.mpr fun h => hno ⟨y, h⟩)
    rcases hexY with ⟨y, hy⟩
    have hyX : X y = false := by simp [Y] at hy; simp [X, hy.2]
    exact win_of_witness X Y hX_ind hpart hxy ⟨y, hy, hyX⟩
  · have hyx : subsetCard X ≤ subsetCard Y := by omega
    have hpart' : subsetCard B = subsetCard Y + subsetCard X := by omega
    have hexX : ∃ x, X x = true :=
      Classical.byContradiction fun hno =>
        no_empty_side Y X hY_ind
          (fun x hx => by
            cases hcx : col x
            · exact Or.inl (by simp [Y, hx, hcx])
            · exact Or.inr (by simp [X, hx, hcx]))
          (fun x => Bool.eq_false_iff.mpr fun h => hno ⟨x, h⟩)
    rcases hexX with ⟨x, hx⟩
    have hxY : Y x = false := by simp [X] at hx; simp [Y, hx.2]
    exact win_of_witness Y X hY_ind hpart' hyx ⟨x, hx, hxY⟩

/-- **Core Lemma 3**: When `maxInducedBipartite G` is odd, `maxInducedBipartite G + 3 ≤ 2 * maxInducedForest G`. -/
theorem two_mul_forest_ge_bipartite_add_three_of_odd (hn : 2 ≤ n) (hconn : Connected G)
    (hodd : maxInducedBipartite G % 2 = 1) :
    maxInducedBipartite G + 3 ≤ 2 * maxInducedForest G := by
  have h2 := two_mul_forest_ge_bipartite_add_two G hn hconn
  omega

/-- **WOWII Conjecture 40 — Traceable Graphs (`p(G) = 1`)**:
    Every nontrivial connected graph with a Hamiltonian path satisfies Conjecture 40. -/
theorem conjecture40_of_pathCover_eq_one (hn : 2 ≤ n) (hconn : Connected G)
    (hp1 : pathCoverNumber G = 1) :
    pathCoverNumber G + maxInducedBipartite G + 1 ≤ 2 * maxInducedForest G := by
  have h2 := two_mul_forest_ge_bipartite_add_two G hn hconn
  omega

/-- **WOWII Conjecture 40 — Case `p(G) = 2` with Odd Bipartite Number**:
    Every nontrivial connected graph with `p(G) = 2` and odd `b(G)` satisfies Conjecture 40. -/
theorem conjecture40_of_pathCover_two_odd_bipartite (hn : 2 ≤ n) (hconn : Connected G)
    (hp2 : pathCoverNumber G = 2) (hodd : maxInducedBipartite G % 2 = 1) :
    pathCoverNumber G + maxInducedBipartite G + 1 ≤ 2 * maxInducedForest G := by
  have h3 := two_mul_forest_ge_bipartite_add_three_of_odd G hn hconn hodd
  omega

/-- **Reduction Theorem for WOWII Conjecture 40**:
    Any nontrivial connected graph violating Conjecture 40 must satisfy
    `2 ≤ pathCoverNumber G`, and if `pathCoverNumber G = 2` then `maxInducedBipartite G` is even. -/
theorem conjecture40_counterexample_necessary_conditions (hn : 2 ≤ n) (hconn : Connected G)
    (hviol : 2 * maxInducedForest G < pathCoverNumber G + maxInducedBipartite G + 1) :
    2 ≤ pathCoverNumber G ∧ (pathCoverNumber G = 2 → maxInducedBipartite G % 2 = 0) := by
  have hp_pos : 1 ≤ pathCoverNumber G := pathCoverNumber_pos G (by omega)
  have hp2 : 2 ≤ pathCoverNumber G :=
    Classical.byContradiction fun hlt => by
      have hp1 : pathCoverNumber G = 1 := by omega
      have hok := conjecture40_of_pathCover_eq_one G hn hconn hp1
      omega
  have heven : pathCoverNumber G = 2 → maxInducedBipartite G % 2 = 0 := by
    intro hpeq2
    exact Classical.byContradiction fun hne0 => by
      have hodd : maxInducedBipartite G % 2 = 1 := by omega
      have hok := conjecture40_of_pathCover_two_odd_bipartite G hn hconn hpeq2 hodd
      omega
  exact ⟨hp2, heven⟩

end StructuralTheorems

section SharpnessC4

/-- The 4-cycle graph `C4` (`0-1-2-3-0`). -/
def c4Adj (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 0 | 0, 3 => true
  | _, _ => false

def C4 : FinGraph 4 where
  adj := c4Adj
  symm := by decide
  loopless := by decide

theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl

theorem c4_pathCover : pathCoverNumber C4 = 1 := by
  apply Nat.le_antisymm
  · have hcov : IsPathCover C4 [[0, 1, 2, 3]] := by
      refine ⟨?_, by decide, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨by simp [IsWalkList]; decide, by decide⟩
      · intro v
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;> decide
    have hle := pathCoverNumber_le C4 [[0, 1, 2, 3]] hcov
    simpa using hle
  · exact pathCoverNumber_pos C4 (by omega)

theorem c4_bipartite : maxInducedBipartite C4 = 4 := by
  apply Nat.le_antisymm
  · have hspec := (Classical.choose_spec (maxInducedBipartite_exists C4)).1
    rcases hspec with ⟨S, _, hcard⟩
    unfold maxInducedBipartite
    rw [← hcard]
    exact subsetCard_le S
  · let S : Fin 4 → Bool := fun _ => true
    have hcard : subsetCard S = 4 := by decide
    have hbip : IsInducedBipartite C4 S := by
      refine ⟨fun x => x.val % 2 == 0, fun u v _ _ hadj => ?_⟩
      revert hadj
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      decide
    have hle := le_maxInducedBipartite C4 S hbip
    rw [hcard] at hle
    exact hle

theorem c4_forest : maxInducedForest C4 = 3 := by
  apply Nat.le_antisymm
  · have hbound : ∀ S : Fin 4 → Bool, IsInducedForest C4 S → subsetCard S ≤ 3 := by
      intro S hS
      exact Classical.byContradiction fun hgt => by
        have hge4 : 4 ≤ subsetCard S := Nat.lt_of_not_le hgt
        have hall : ∀ x : Fin 4, S x = true := by
          intro x
          exact Classical.byContradiction fun hfalse => by
            have hxf : S x = false := Bool.eq_false_iff.mpr hfalse
            have hsub : ∀ y ∈ (List.finRange 4).filter S, y ∈ (List.finRange 4).erase x := by
              intro y hy
              rw [List.mem_filter] at hy
              have hne : y ≠ x := fun h => by rw [h, hxf] at hy; simp at hy
              exact (List.mem_erase_of_ne hne).mpr hy.1
            have hnd : ((List.finRange 4).filter S).Nodup := nodup_filter_self S (List.nodup_finRange 4)
            have hsub_len : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
                l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
              intro α _ l1 l2 hl1 hsub1
              induction l1 generalizing l2 with
              | nil => simp
              | cons a t ih =>
                simp only [List.nodup_cons] at hl1
                have ha : a ∈ l2 := hsub1 a (by simp)
                have hle := ih (l2.erase a) hl1.2 (fun z hz =>
                  (List.mem_erase_of_ne (fun hza => hl1.1 (by subst hza; exact hz))).mpr
                    (hsub1 z (List.mem_cons_of_mem a hz)))
                have hl2_len : (l2.erase a).length + 1 = l2.length := by
                  rw [List.length_erase_of_mem ha]
                  have : 0 < l2.length := by cases l2 with | nil => contradiction | cons _ _ => simp
                  omega
                simp only [List.length_cons]; omega
            have hlen := hsub_len _ _ hnd hsub
            have herase : ((List.finRange 4).erase x).length = 3 := by
              rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange]
            rw [← List.countP_eq_length_filter] at hlen
            unfold subsetCard at hge4
            omega
        apply hS
        refine ⟨[0, 1, 2, 3], by decide, by decide, fun x _ => hall x, ?_, ?_⟩
        · simp [IsWalkList]; decide
        · intro u v hu hv
          simp [List.head?] at hu; simp [List.getLast?] at hv
          subst hu; subst hv; decide
    have hspec := (Classical.choose_spec (maxInducedForest_exists C4)).1
    rcases hspec with ⟨S, hS, hcard⟩
    unfold maxInducedForest
    rw [← hcard]
    exact hbound S hS
  · -- {0, 1, 2} is an induced forest (no cycle since size ≤ 3 and 0-2 not adjacent)
    let S : Fin 4 → Bool := fun x => x != 3
    have hcard : subsetCard S = 3 := by decide
    have hfor : IsInducedForest C4 S := by
      rintro ⟨c, hlen, hcnodup, hcS, hcwalk, hclast⟩
      -- c has length ≥ 3 and Nodup and c ⊆ {0, 1, 2}, so c has length = 3 and 1 ∈ c, and 0, 2 ∈ c
      -- Specifically, 0 and 2 are not adjacent, and both only have 1 as neighbor in {0, 1, 2}!
      have hcw := (isWalkList_iff_getElem C4 c).mp hcwalk
      have hex_ne1 : ∃ k, ∃ hk : k < c.length, c[k] ≠ 1 :=
        Classical.byContradiction fun hno => by
          have hc1 : ∀ k (hk : k < c.length), c[k] = 1 := fun k hk =>
            Classical.byContradiction fun hne => hno ⟨k, hk, hne⟩
          have heq01 : c[0]'(by omega) = c[1]'(by omega) := by rw [hc1 0 (by omega), hc1 1 (by omega)]
          have := nodup_getElem_inj hcnodup (by omega) (by omega) heq01
          omega
      rcases hex_ne1 with ⟨k0, hk0, hck0_ne1⟩
      let k_prev := (k0 + c.length - 1) % c.length
      let k_next := (k0 + 1) % c.length
      have hkp_lt : k_prev < c.length := Nat.mod_lt _ (by omega)
      have hkn_lt : k_next < c.length := Nat.mod_lt _ (by omega)
      have hkp_ne_kn : k_prev ≠ k_next := by
        dsimp [k_prev, k_next]
        by_cases hk0z : k0 = 0
        · subst hk0z
          rw [show (0 + c.length - 1) % c.length = c.length - 1 from by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
          rw [show (0 + 1) % c.length = 1 from Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [show (k0 + c.length - 1) % c.length = k0 - 1 from by
            have : k0 + c.length - 1 = (k0 - 1) + c.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          by_cases hk0l : k0 + 1 = c.length
          · rw [hk0l, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hk0_eq_next_prev : k0 = (k_prev + 1) % c.length := by
        dsimp [k_prev]
        by_cases hk0z : k0 = 0
        · subst hk0z
          rw [show (0 + c.length - 1) % c.length = c.length - 1 from by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
          rw [show c.length - 1 + 1 = c.length from by omega, Nat.mod_self]
        · rw [show (k0 + c.length - 1) % c.length = k0 - 1 from by
            have : k0 + c.length - 1 = (k0 - 1) + c.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          rw [show k0 - 1 + 1 = k0 from by omega, Nat.mod_eq_of_lt hk0]
      have hc_adj_step : ∀ a b (ha : a < c.length) (hb : b < c.length),
          b = (a + 1) % c.length → C4.adj c[a] c[b] = true := by
        intro a b ha hb hab
        by_cases hlast : a + 1 < c.length
        · have : b = a + 1 := by rw [hab, Nat.mod_eq_of_lt hlast]
          subst this; exact hcw.2 a hlast
        · have ha_eq : a = c.length - 1 := by omega
          have hb_eq : b = 0 := by
            rw [hab, ha_eq, show c.length - 1 + 1 = c.length from by omega, Nat.mod_self]
          subst ha_eq; subst hb_eq
          have hhead : c.head? = some c[0] := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          have hgl : c.getLast? = some c[c.length - 1] := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          exact hclast c[0] c[c.length - 1] hhead hgl
      have hadj_prev : C4.adj c[k0] c[k_prev] = true := by
        rw [C4.symm]; exact hc_adj_step k_prev k0 hkp_lt hk0 hk0_eq_next_prev
      have hadj_next : C4.adj c[k0] c[k_next] = true :=
        hc_adj_step k0 k_next hk0 hkn_lt rfl
      have only_one_nbr : ∀ x y : Fin 4, S x = true → S y = true → x ≠ 1 →
          C4.adj x y = true → y = 1 := by
        intro x y hx hy hx1 hadj
        revert hx hy hx1 hadj
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
        decide
      have hck0_S : S c[k0] = true := hcS c[k0] (List.getElem_mem hk0)
      have hkp_S : S c[k_prev] = true := hcS c[k_prev] (List.getElem_mem hkp_lt)
      have hkn_S : S c[k_next] = true := hcS c[k_next] (List.getElem_mem hkn_lt)
      have hp1 : c[k_prev] = 1 := only_one_nbr c[k0] c[k_prev] hck0_S hkp_S hck0_ne1 hadj_prev
      have hn1 : c[k_next] = 1 := only_one_nbr c[k0] c[k_next] hck0_S hkn_S hck0_ne1 hadj_next
      have hc_eq : c[k_prev] = c[k_next] := by rw [hp1, hn1]
      exact hkp_ne_kn (nodup_getElem_inj hcnodup hkp_lt hkn_lt hc_eq)
    have hle := le_maxInducedForest C4 S hfor
    rw [hcard] at hle
    exact hle

/-- **Sharpness Theorem for WOWII Conjecture 40**:
    On `C4`, `pathCoverNumber C4 + maxInducedBipartite C4 + 1 = 2 * maxInducedForest C4`. -/
theorem conjecture40_sharp_C4 :
    pathCoverNumber C4 + maxInducedBipartite C4 + 1 = 2 * maxInducedForest C4 := by
  rw [c4_pathCover, c4_bipartite, c4_forest]

end SharpnessC4

end WowConjecture40
