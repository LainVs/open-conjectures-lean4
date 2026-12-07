import Std

/-!
# Formal Analysis of Written on the Wall II — Conjecture 84

This module provides a self-contained Lean 4 formalization of finite simple graphs,
shortest-path distance, radius, diameter, minimum degree, and maximum induced subtree order.
-/

namespace WowConjecture84

open Classical

/-- Well-ordering principle on `Nat`: every nonempty predicate has a least element. -/
theorem exists_least (P : Nat → Prop) (h : ∃ d, P d) : ∃ d, P d ∧ ∀ m < d, ¬ P m := by
  have go : ∀ k, ∀ d ≤ k, P d → ∃ m, P m ∧ ∀ j < m, ¬ P j := by
    intro k
    induction k with
    | zero =>
      intro d hd hpd
      have hz : d = 0 := Nat.le_zero.mp hd
      subst hz
      exact ⟨0, hpd, fun j hj => by omega⟩
    | succ k ih =>
      intro d hd hpd
      exact Classical.byCases
        (fun hex : ∃ m ≤ k, P m => let ⟨m, hm, hpm⟩ := hex; ih m hm hpm)
        (fun hno : ¬ ∃ m ≤ k, P m =>
          have hdk : d = k + 1 := by
            have : ¬ d ≤ k := fun h => hno ⟨d, h, hpd⟩
            omega
          ⟨d, hpd, fun j hj => fun hpj => hno ⟨j, by omega, hpj⟩⟩)
  rcases h with ⟨k, hk⟩
  exact go k k (Nat.le_refl k) hk

/-- Bounded greatest element on `Nat`. -/
theorem exists_greatest_le (P : Nat → Prop) (bound : Nat) (h0 : P 0 ∨ ∃ k ≤ bound, P k)
    (hbound : ∀ k, P k → k ≤ bound) : ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
  have h1 : ∃ d, (d ≤ bound ∧ P (bound - d)) := by
    rcases h0 with h | ⟨k, hk, hpk⟩
    · exact ⟨bound, Nat.le_refl _, by simpa using h⟩
    · exact ⟨bound - k, Nat.sub_le _ _, by
        have : bound - (bound - k) = k := Nat.sub_sub_self hk
        simpa [this] using hpk⟩
  rcases exists_least (fun d => d ≤ bound ∧ P (bound - d)) h1 with ⟨d, ⟨hd_le, hpd⟩, hd_min⟩
  refine ⟨bound - d, hpd, fun m hm => ?_⟩
  have hm_le : m ≤ bound := hbound m hm
  exact Classical.byContradiction fun hlt => by
    have hgt : bound - d < m := Nat.lt_of_not_le hlt
    have hdm : bound - m < d := by omega
    have hbm_le : bound - m ≤ bound := Nat.sub_le _ _
    have hpbm : P (bound - (bound - m)) := by
      rw [Nat.sub_sub_self hm_le]
      exact hm
    exact hd_min (bound - m) hdm ⟨hbm_le, hpbm⟩

/-- A finite simple graph on `n` vertices `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

section GraphDefinitions

variable {n : Nat} (G : FinGraph n)

/-- Degree of vertex `u`. -/
def degree (u : Fin n) : Nat :=
  (List.finRange n).countP (fun v => G.adj u v)

/-- Minimum of a nonempty list of `Nat`s. -/
def listMin (a : Nat) : List Nat → Nat
  | [] => a
  | x :: xs => listMin (Nat.min a x) xs

theorem listMin_le_init (a : Nat) (l : List Nat) : listMin a l ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (ih (Nat.min a x)) (Nat.min_le_left a x)

theorem listMin_le_mem (a : Nat) (l : List Nat) {y : Nat} (hy : y ∈ l) : listMin a l ≤ y := by
  induction l generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hxs
    · exact Nat.le_trans (listMin_le_init (Nat.min a y) xs) (Nat.min_le_right a y)
    · exact ih (Nat.min a x) hxs

/-- Maximum of a list of `Nat`s. -/
def listMax (a : Nat) : List Nat → Nat
  | [] => a
  | x :: xs => listMax (Nat.max a x) xs

theorem le_listMax_init (a : Nat) (l : List Nat) : a ≤ listMax a l := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left a x) (ih (Nat.max a x))

theorem mem_le_listMax (a : Nat) (l : List Nat) {y : Nat} (hy : y ∈ l) : y ≤ listMax a l := by
  induction l generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hxs
    · exact Nat.le_trans (Nat.le_max_right a y) (le_listMax_init (Nat.max a y) xs)
    · exact ih (Nat.max a x) hxs

theorem listMax_mem_or_init (a : Nat) (l : List Nat) :
    listMax a l = a ∨ listMax a l ∈ l := by
  induction l generalizing a with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [listMax]
    rcases ih (Nat.max a x) with h | h
    · rw [h]
      exact Classical.byCases
        (fun hax : a ≤ x => Or.inr (by simp [Nat.max_eq_right hax]))
        (fun hax : ¬ a ≤ x => Or.inl (by simp [Nat.max_eq_left (Nat.le_of_not_le hax)]))
    · exact Or.inr (List.mem_cons_of_mem x h)

/-- Minimum degree of `G` (for `n > 0`). -/
def minDeg (hn : 0 < n) : Nat :=
  listMin (degree G ⟨0, hn⟩) ((List.finRange n).map (degree G))

theorem minDeg_le (hn : 0 < n) (u : Fin n) : minDeg G hn ≤ degree G u := by
  apply listMin_le_mem
  exact List.mem_map_of_mem (List.mem_finRange u)

/-- A walk list `p` is a non-empty list of vertices where consecutive vertices are adjacent. -/
def IsWalkList : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsWalkList (v :: rest)

/-- `IsWalk G u v p` means `p` is a walk starting at `u` and ending at `v`. -/
def IsWalk (u v : Fin n) (p : List (Fin n)) : Prop :=
  IsWalkList G p ∧ p.head? = some u ∧ p.getLast? = some v

/-- `G` is connected if every pair of vertices is joined by a walk. -/
def Connected : Prop :=
  ∀ u v : Fin n, ∃ p : List (Fin n), IsWalk G u v p

theorem walk_exists_len (hconn : Connected G) (u v : Fin n) :
    ∃ d, ∃ p : List (Fin n), IsWalk G u v p ∧ p.length = d + 1 := by
  rcases hconn u v with ⟨p, hp⟩
  cases p with
  | nil => exact absurd hp.1 id
  | cons x xs => exact ⟨xs.length, x :: xs, hp, rfl⟩

/-- Shortest-path distance (number of edges) between `u` and `v`. -/
noncomputable def dist (hconn : Connected G) (u v : Fin n) : Nat :=
  Classical.choose (exists_least _ (walk_exists_len G hconn u v))

theorem dist_spec (hconn : Connected G) (u v : Fin n) :
    ∃ p : List (Fin n), IsWalk G u v p ∧ p.length = dist G hconn u v + 1 :=
  (Classical.choose_spec (exists_least _ (walk_exists_len G hconn u v))).1

theorem dist_min (hconn : Connected G) (u v : Fin n) (p : List (Fin n))
    (hp : IsWalk G u v p) : dist G hconn u v + 1 ≤ p.length :=
  Classical.byContradiction fun hlt => by
    have hlt' : p.length < dist G hconn u v + 1 := Nat.lt_of_not_le hlt
    cases p with
    | nil => exact hp.1
    | cons x xs =>
      have hxs : xs.length < dist G hconn u v := by simpa using hlt'
      have hmin := (Classical.choose_spec (exists_least _ (walk_exists_len G hconn u v))).2
      exact hmin xs.length hxs ⟨x :: xs, hp, rfl⟩

/-- Eccentricity of vertex `u`. -/
noncomputable def ecc (hconn : Connected G) (u : Fin n) : Nat :=
  listMax 0 ((List.finRange n).map (dist G hconn u))

theorem dist_le_ecc (hconn : Connected G) (u v : Fin n) :
    dist G hconn u v ≤ ecc G hconn u := by
  apply mem_le_listMax
  exact List.mem_map_of_mem (List.mem_finRange v)

theorem ecc_attained (hconn : Connected G) (u : Fin n) :
    ∃ v : Fin n, dist G hconn u v = ecc G hconn u := by
  unfold ecc
  rcases listMax_mem_or_init 0 ((List.finRange n).map (dist G hconn u)) with h0 | hmem
  · refine ⟨u, ?_⟩
    rw [h0]
    have hwalk : IsWalk G u u [u] := ⟨trivial, rfl, rfl⟩
    have hle := dist_min G hconn u u [u] hwalk
    simp only [List.length_cons, List.length_nil] at hle
    omega
  · rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv⟩

/-- Radius of a connected graph on `n > 0` vertices. -/
noncomputable def rad (hn : 0 < n) (hconn : Connected G) : Nat :=
  listMin (ecc G hconn ⟨0, hn⟩) ((List.finRange n).map (ecc G hconn))

theorem rad_le_ecc (hn : 0 < n) (hconn : Connected G) (u : Fin n) :
    rad G hn hconn ≤ ecc G hconn u := by
  apply listMin_le_mem
  exact List.mem_map_of_mem (List.mem_finRange u)

/-- Diameter of a connected graph. -/
noncomputable def diam (hconn : Connected G) : Nat :=
  listMax 0 ((List.finRange n).map (ecc G hconn))

theorem ecc_le_diam (hconn : Connected G) (u : Fin n) :
    ecc G hconn u ≤ diam G hconn := by
  apply mem_le_listMax
  exact List.mem_map_of_mem (List.mem_finRange u)

theorem rad_le_diam (hn : 0 < n) (hconn : Connected G) :
    rad G hn hconn ≤ diam G hconn :=
  Nat.le_trans (rad_le_ecc G hn hconn ⟨0, hn⟩) (ecc_le_diam G hconn ⟨0, hn⟩)

theorem diam_attained (hn : 0 < n) (hconn : Connected G) :
    ∃ u v : Fin n, dist G hconn u v = diam G hconn := by
  unfold diam
  rcases listMax_mem_or_init 0 ((List.finRange n).map (ecc G hconn)) with h0 | hmem
  · refine ⟨⟨0, hn⟩, ⟨0, hn⟩, ?_⟩
    rw [h0]
    have hwalk : IsWalk G ⟨0, hn⟩ ⟨0, hn⟩ [⟨0, hn⟩] := ⟨trivial, rfl, rfl⟩
    have hle := dist_min G hconn ⟨0, hn⟩ ⟨0, hn⟩ [⟨0, hn⟩] hwalk
    simp only [List.length_cons, List.length_nil] at hle
    omega
  · rcases List.mem_map.mp hmem with ⟨u, _, hu⟩
    rcases ecc_attained G hconn u with ⟨v, hv⟩
    exact ⟨u, v, by rw [hv, hu]⟩

/-- A simple cycle of length ≥ 3 inside a vertex subset `S : Fin n → Bool`. -/
def HasSimpleCycleIn (S : Fin n → Bool) : Prop :=
  ∃ c : List (Fin n),
    3 ≤ c.length ∧
    c.Nodup ∧
    (∀ x ∈ c, S x = true) ∧
    IsWalkList G c ∧
    (∀ u v, c.head? = some u → c.getLast? = some v → G.adj v u = true)

/-- `IsInducedTree G S` holds when `S` is nonempty, induces a connected subgraph,
    and contains no simple cycle of length ≥ 3. -/
def IsInducedTree (S : Fin n → Bool) : Prop :=
  (∃ u, S u = true) ∧
  (∀ u v, S u = true → S v = true →
    ∃ p : List (Fin n), IsWalk G u v p ∧ (∀ x ∈ p, S x = true)) ∧
  ¬ HasSimpleCycleIn G S

/-- Cardinality of a vertex subset `S : Fin n → Bool`. -/
def subsetCard (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

theorem subsetCard_le (S : Fin n → Bool) : subsetCard S ≤ n := by
  unfold subsetCard
  have h1 : (List.finRange n).countP S ≤ (List.finRange n).length := List.countP_le_length
  simpa [List.length_finRange] using h1

theorem maxInducedTree_exists (hn : 0 < n) :
    ∃ k, (∃ S : Fin n → Bool, IsInducedTree G S ∧ subsetCard S = k) ∧
      ∀ m, (∃ S : Fin n → Bool, IsInducedTree G S ∧ subsetCard S = m) → m ≤ k :=
  exists_greatest_le
    (fun k => ∃ S : Fin n → Bool, IsInducedTree G S ∧ subsetCard S = k)
    n
    (by
      right
      let u0 : Fin n := ⟨0, hn⟩
      let S : Fin n → Bool := fun x => x == u0
      refine ⟨subsetCard S, subsetCard_le S, S, ?_, rfl⟩
      refine ⟨⟨u0, by simp [S]⟩, ?_, ?_⟩
      · intro u v hu hv
        have hu' : u = u0 := by simpa [S] using hu
        have hv' : v = u0 := by simpa [S] using hv
        subst hu'; subst hv'
        exact ⟨[u0], ⟨trivial, rfl, rfl⟩, fun x hx => by simp at hx; subst hx; simp [S]⟩
      · rintro ⟨c, hlen, hnodup, hS, _, _⟩
        have hc_sub : ∀ x ∈ c, x = u0 := fun x hx => by simpa [S] using hS x hx
        cases c with
        | nil => simp at hlen
        | cons a l =>
          cases l with
          | nil => simp at hlen
          | cons b l2 =>
            have ha : a = u0 := hc_sub a (by simp)
            have hb : b = u0 := hc_sub b (by simp)
            subst ha; subst hb
            simp [List.nodup_cons] at hnodup)
    (fun k ⟨S, _, hcard⟩ => hcard ▸ subsetCard_le S)

/-- Maximum order of an induced subtree of `G` (for `n > 0`). -/
noncomputable def maxInducedTree (hn : 0 < n) : Nat :=
  Classical.choose (maxInducedTree_exists G hn)

theorem le_maxInducedTree (hn : 0 < n) (S : Fin n → Bool) (hS : IsInducedTree G S) :
    subsetCard S ≤ maxInducedTree G hn :=
  (Classical.choose_spec (maxInducedTree_exists G hn)).2 (subsetCard S) ⟨S, hS, rfl⟩

end GraphDefinitions

end WowConjecture84
