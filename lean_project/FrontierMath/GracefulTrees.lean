/-!
# The Graceful Tree Conjecture (OPEN, Ringel–Kotzig 1964 / Rosa 1967)

This module formalizes the **Graceful Tree Conjecture** (also known as the
Ringel–Kotzig Conjecture, introduced by Alexander Rosa in 1967 and named by
Solomon W. Golomb in 1972) in pure Lean 4.36.0 (zero Mathlib, zero `sorry`,
standard axioms only):

The conjecture asserts that **every finite tree admits a graceful labeling**
(a vertex injection `f : V → {0, ..., |E|}` such that the induced edge differences
`|f(u) - f(v)|` are bijective with `{1, ..., |E|}`). The general conjecture for
all trees remains **OPEN**.

We prove 9 foundational, structural, constructive, and obstruction theorems:
1. `graceful_complement_symmetry`: `f` is graceful iff `|E| - f` is graceful.
2. `rosa_eulerian_parity_obstruction`: **Rosa's Parity Condition (1967)** — every
   graceful Eulerian graph satisfies `|E| ≡ 0` or `3 (mod 4)`.
3. `cycle_not_graceful_mod4`: `C_n` is not graceful when `n ≡ 1` or `2 (mod 4)`.
4. `path_graceful`: every path `P_n` (`n ≥ 1`) is graceful (zigzag construction).
5. `star_graceful`: every star `K_{1,k}` is graceful.
6. `caterpillar_graceful`: **Rosa's Caterpillar Theorem (1967)** — every caterpillar
   tree is graceful (interval-flipping inductive construction).
7. `complete_graph_graceful_le_4`: `K_n` is graceful for `1 ≤ n ≤ 4`.
8. `complete_graph_not_graceful_ge_5`: **Golomb's Theorem (1972)** — `K_n` is not
   graceful for any `n ≥ 5`.
9. `complete_graph_graceful_iff`: `K_n` (`n ≥ 1`) is graceful iff `n ≤ 4`.
-/

namespace GracefulTrees

/-- Absolute difference `|a - b|` on `Nat`. -/
def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- A simple undirected edge list on `{0, ..., n - 1}`: `Nodup` pairs `(u, v)` with `u < v < n`. -/
def IsSimpleEdgeList (n : Nat) (E : List (Nat × Nat)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n

/-- A labeling `f : Nat → Nat` is graceful for `(n, E)` iff it injects `{0, ..., n-1}` into
    `{0, ..., |E|}` and its edge differences cover `{1, ..., |E|}`. -/
def IsGracefulLabeling (n : Nat) (E : List (Nat × Nat)) (f : Nat → Nat) : Prop :=
  (∀ v, v < n → f v ≤ E.length) ∧
  (∀ u v, u < n → v < n → f u = f v → u = v) ∧
  (∀ k, 1 ≤ k → k ≤ E.length → ∃ e ∈ E, absDiff (f e.1) (f e.2) = k)

/-- A graph `(n, E)` is graceful if it admits a graceful labeling. -/
def IsGraceful (n : Nat) (E : List (Nat × Nat)) : Prop :=
  ∃ f, IsGracefulLabeling n E f

/-! ## Part 1: Complement Symmetry & Edge-Label Injectivity -/

private theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp only [absDiff]
  split <;> split <;> omega

private theorem absDiff_sub_eq {m a b : Nat} (ha : a ≤ m) (hb : b ≤ m) :
    absDiff (m - a) (m - b) = absDiff a b := by
  dsimp only [absDiff]
  split <;> split <;> omega

/-- **Theorem 1 (Complement Symmetry)**: For any simple graph `(n, E)`, if `f` is a
    graceful labeling, then `v ↦ |E| - f v` is also a graceful labeling. -/
theorem graceful_complement_symmetry {n : Nat} {E : List (Nat × Nat)} {f : Nat → Nat}
    (hsim : IsSimpleEdgeList n E) (hf : IsGracefulLabeling n E f) :
    IsGracefulLabeling n E (fun v => E.length - f v) := by
  rcases hf with ⟨hbound, hinj, hsurj⟩
  refine ⟨fun v hv => by dsimp only; have := hbound v hv; omega,
    fun u v hu hv heq => by dsimp only at heq; have hu' := hbound u hu; have hv' := hbound v hv; exact hinj u v hu hv (by omega),
    fun k hk1 hk2 => ?_⟩
  · rcases hsurj k hk1 hk2 with ⟨e, heE, hdiff⟩
    have he_lt := hsim.2 e heE
    refine ⟨e, heE, ?_⟩
    rw [absDiff_sub_eq (hbound e.1 (by omega)) (hbound e.2 he_lt.2)]
    exact hdiff

private theorem len_le_of_surj {α β : Type} [DecidableEq α] (g : α → β) :
    ∀ (B : List β) (A : List α), B.Nodup → (∀ b ∈ B, ∃ a ∈ A, g a = b) → B.length ≤ A.length
  | [], _, _, _ => Nat.zero_le _
  | b :: bs, A, hnd, hsurj => by
    have hpt := List.nodup_cons.mp hnd
    rcases hsurj b List.mem_cons_self with ⟨a, haA, hga⟩
    have hsurj' : ∀ b' ∈ bs, ∃ a' ∈ A.erase a, g a' = b' := by
      intro b' hb'
      rcases hsurj b' (List.mem_cons_of_mem _ hb') with ⟨a', ha'A, hga'⟩
      have hne : a' ≠ a := by
        intro heq
        rw [heq, hga] at hga'
        exact hpt.1 (hga'.symm ▸ hb')
      exact ⟨a', (List.mem_erase_of_ne hne).mpr ha'A, hga'⟩
    have ih := len_le_of_surj g bs (A.erase a) hpt.2 hsurj'
    have hlen : (A.erase a).length + 1 = A.length := by
      have := List.length_erase_of_mem haA
      have hpos : 0 < A.length := List.length_pos_of_mem haA
      omega
    simp only [List.length_cons]
    omega

private theorem inj_of_surj_same_len {α β : Type} [DecidableEq α] (g : α → β)
    (A : List α) (B : List β) (hndB : B.Nodup) (hlen : A.length = B.length)
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, g a = b) :
    ∀ a1 ∈ A, ∀ a2 ∈ A, g a1 = g a2 → a1 = a2 := by
  intro a1 ha1 a2 ha2 hga
  by_cases hne : a1 = a2
  · exact hne
  · exfalso
    have hsurj' : ∀ b ∈ B, ∃ a ∈ A.erase a2, g a = b := by
      intro b hb
      rcases hsurj b hb with ⟨a, haA, hgab⟩
      by_cases ha_eq : a = a2
      · subst ha_eq
        exact ⟨a1, (List.mem_erase_of_ne hne).mpr ha1, hga.trans hgab⟩
      · exact ⟨a, (List.mem_erase_of_ne ha_eq).mpr haA, hgab⟩
    have hle := len_le_of_surj g B (A.erase a2) hndB hsurj'
    have hlen2 : (A.erase a2).length + 1 = A.length := by
      have := List.length_erase_of_mem ha2
      have hpos : 0 < A.length := List.length_pos_of_mem ha2
      omega
    omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (L : List α)
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hpt.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have := hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hfx
    exact hpt.1 (this ▸ hx)

private theorem graceful_edge_labels_inj {n : Nat} {E : List (Nat × Nat)} {f : Nat → Nat}
    (_hnd : E.Nodup) (hf : IsGracefulLabeling n E f) :
    ∀ e1 ∈ E, ∀ e2 ∈ E, absDiff (f e1.1) (f e1.2) = absDiff (f e2.1) (f e2.2) → e1 = e2 := by
  let B := (List.range E.length).map (· + 1)
  have hndB : B.Nodup := by
    apply nodup_map_of_inj _ _ List.nodup_range
    intro x _ y _ hxy; omega
  have hlen : E.length = B.length := by simp [B]
  have hsurj : ∀ b ∈ B, ∃ e ∈ E, absDiff (f e.1) (f e.2) = b := by
    intro b hb
    simp only [B, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨k, hk, rfl⟩
    exact hf.2.2 (k + 1) (by omega) hk
  exact inj_of_surj_same_len (fun e => absDiff (f e.1) (f e.2)) E B hndB hlen hsurj

/-! ## Part 2: Rosa's Eulerian Parity Obstruction & Cycle Non-Gracefulness -/

private theorem sumNat_append (L1 L2 : List Nat) :
    sumNat (L1 ++ L2) = sumNat L1 + sumNat L2 := by
  induction L1 with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.cons_append, sumNat, ih, Nat.add_assoc]

private theorem sumNat_erase {x : Nat} : ∀ (L : List Nat), x ∈ L →
    sumNat L = x + sumNat (L.erase x)
  | [], h => by simp at h
  | a :: t, h => by
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, sumNat]
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp h with heq | ht
        · exact absurd heq hxa
        · exact ht
      have ih := sumNat_erase t hxt
      have hne : a ≠ x := fun heq => hxa heq.symm
      have her : (a :: t).erase x = a :: t.erase x := by simp [hne]
      rw [her, sumNat, sumNat, ih]
      omega

private theorem sumNat_eq_of_nodup_equiv :
    ∀ (L1 L2 : List Nat), L1.Nodup → L2.Nodup →
      L1.length = L2.length → (∀ x ∈ L1, x ∈ L2) →
      sumNat L1 = sumNat L2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | a :: t, L2, hnd1, hnd2, hlen, hsub => by
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := hsub a List.mem_cons_self
    have her := sumNat_erase L2 ha2
    have hlen' : t.length = (L2.erase a).length := by
      have := List.length_erase_of_mem ha2
      simp only [List.length_cons] at hlen
      omega
    have hnd2' : (L2.erase a).Nodup := hnd2.erase a
    have hsub' : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hpt.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := sumNat_eq_of_nodup_equiv t (L2.erase a) hpt.2 hnd2' hlen' hsub'
    rw [sumNat, ih, ← her]

private theorem two_mul_sumNat_range_succ (m : Nat) :
    2 * sumNat ((List.range m).map (· + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat, sumNat,
      Nat.add_zero, Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

private theorem sumNat_map_add {α : Type} (L : List α) (f g : α → Nat) :
    sumNat (L.map (fun x => f x + g x)) = sumNat (L.map f) + sumNat (L.map g) := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.map_cons, sumNat, ih]; omega

private theorem sumNat_mod2_congr {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x % 2 = g x % 2) :
    sumNat (L.map f) % 2 = sumNat (L.map g) % 2 := by
  induction L with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sumNat_deg_mul_eq_edge_sum (n : Nat) (f : Nat → Nat) :
    ∀ (E : List (Nat × Nat)), (∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) →
      sumNat ((List.range n).map (fun v =>
        (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length * f v)) =
      sumNat (E.map (fun e => f e.1 + f e.2))
  | [], _ => by
    have h0 : (List.range n).map (fun v => 0 * f v) = List.replicate n 0 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    simp only [List.filter_nil, List.length_nil, h0, List.map_nil, sumNat]
    clear h0
    induction n with
    | zero => simp [sumNat]
    | succ n ih => simp [List.replicate_succ, sumNat, ih]
  | e :: rest, hE => by
    have he := hE e List.mem_cons_self
    have ih := sumNat_deg_mul_eq_edge_sum n f rest (fun x hx => hE x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, sumNat, ← ih]
    have hsplit : sumNat ((List.range n).map (fun v =>
        ((e :: rest).filter (fun e' => decide (e'.1 = v ∨ e'.2 = v))).length * f v)) =
        sumNat ((List.range n).map (fun v =>
          (rest.filter (fun e' => decide (e'.1 = v ∨ e'.2 = v))).length * f v +
          ((if e.1 = v then f e.1 else 0) + (if e.2 = v then f e.2 else 0)))) := by
      congr 1
      apply List.ext_getElem
      · simp
      · intro v hv1 hv2
        simp only [List.length_map, List.length_range] at hv1
        simp only [List.getElem_map, List.getElem_range, List.filter_cons]
        by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
        · exfalso; omega
        · have hd : decide (e.1 = v ∨ e.2 = v) = true := by simp [h1]
          rw [hd]; simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, h1, h2]
          omega
        · have hd : decide (e.1 = v ∨ e.2 = v) = true := by simp [h2]
          rw [hd]; simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, h1, h2]
          omega
        · have hd : decide (e.1 = v ∨ e.2 = v) = false := by simp [h1, h2]
          rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]
          omega
    rw [hsplit, sumNat_map_add, sumNat_map_add]
    have hsum_single : ∀ u, u < n →
        sumNat ((List.range n).map (fun v => if u = v then f u else 0)) = f u := by
      intro u hu
      clear hsplit ih he hE rest e
      induction n with
      | zero => omega
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat, sumNat,
          Nat.add_zero]
        by_cases hun : u = n
        · subst hun
          have h0 : (List.range u).map (fun v => if u = v then f u else 0) = List.replicate u 0 := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_map, List.length_range] at hi1
              simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
              have hne_uv : ¬ (u = i) := by omega
              simp only [hne_uv, ↓reduceIte]
          rw [h0]; simp only [↓reduceIte]
          have hrep0 : ∀ m, sumNat (List.replicate m 0) = 0 := by
            intro m; induction m with
            | zero => simp [sumNat]
            | succ m ihm => simp [List.replicate_succ, sumNat, ihm]
          simp [hrep0]
        · have hu' : u < n := by omega
          simp only [hun, ↓reduceIte, Nat.add_zero, ihn hu']
    rw [hsum_single e.1 (by omega), hsum_single e.2 he.2]
    omega

/-- **Theorem 2 (Rosa's Eulerian Parity Obstruction, 1967)**:
    If an Eulerian simple graph `(n, E)` is graceful, then `|E| ≡ 0` or `3 (mod 4)`. -/
theorem rosa_eulerian_parity_obstruction {n : Nat} {E : List (Nat × Nat)}
    (hsim : IsSimpleEdgeList n E)
    (heuler : ∀ v, v < n → (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length % 2 = 0)
    (hg : IsGraceful n E) :
    E.length % 4 = 0 ∨ E.length % 4 = 3 := by
  rcases hg with ⟨f, hf⟩
  have hinj_e := graceful_edge_labels_inj hsim.1 hf
  let B := (List.range E.length).map (· + 1)
  have hndB : B.Nodup := by
    apply nodup_map_of_inj _ _ List.nodup_range
    intro x _ y _ hxy; omega
  have hndM : (E.map (fun e => absDiff (f e.1) (f e.2))).Nodup :=
    nodup_map_of_inj _ E hsim.1 hinj_e
  have hsub_M : ∀ x ∈ B, x ∈ E.map (fun e => absDiff (f e.1) (f e.2)) := by
    intro x hx
    simp only [B, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rcases hf.2.2 (k + 1) (by omega) hk with ⟨e, heE, hdiff⟩
    exact List.mem_map.mpr ⟨e, heE, hdiff⟩
  have hsum_eq : sumNat B = sumNat (E.map (fun e => absDiff (f e.1) (f e.2))) :=
    sumNat_eq_of_nodup_equiv B (E.map (fun e => absDiff (f e.1) (f e.2))) hndB hndM
      (by simp [B]) hsub_M
  have hmod_abs : sumNat (E.map (fun e => absDiff (f e.1) (f e.2))) % 2 =
      sumNat (E.map (fun e => f e.1 + f e.2)) % 2 := by
    apply sumNat_mod2_congr
    intro e _
    dsimp only [absDiff]
    split <;> omega
  have hdeg_sum := sumNat_deg_mul_eq_edge_sum n f E hsim.2
  have hdeg_even : sumNat ((List.range n).map (fun v =>
      (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length * f v)) % 2 = 0 := by
    have h0 : sumNat ((List.range n).map (fun v =>
        (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length * f v)) % 2 =
        sumNat ((List.range n).map (fun _ => 0)) % 2 := by
      apply sumNat_mod2_congr
      intro v hv
      simp only [List.mem_range] at hv
      rw [Nat.mul_mod, heuler v hv, Nat.zero_mul]
    rw [h0]
    clear h0 hdeg_sum hmod_abs hsum_eq hsub_M hndM hndB B hinj_e hf heuler hsim
    induction n with
    | zero => simp [sumNat]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat, sumNat]
      omega
  have hB_even : sumNat B % 2 = 0 := by rw [hsum_eq, hmod_abs, ← hdeg_sum, hdeg_even]
  have h2B := two_mul_sumNat_range_succ E.length
  dsimp only [B] at hB_even
  have hdiv4 : (E.length * (E.length + 1)) % 4 = 0 := by omega
  have hm4 : E.length % 4 = 0 ∨ E.length % 4 = 1 ∨ E.length % 4 = 2 ∨ E.length % 4 = 3 := by omega
  rcases hm4 with h | h | h | h
  · left; exact h
  · exfalso
    have hmul : (E.length * (E.length + 1)) % 4 = ((E.length % 4) * ((E.length + 1) % 4)) % 4 :=
      Nat.mul_mod _ _ _
    have h1 : (E.length + 1) % 4 = 2 := by omega
    rw [h, h1] at hmul; omega
  · exfalso
    have hmul : (E.length * (E.length + 1)) % 4 = ((E.length % 4) * ((E.length + 1) % 4)) % 4 :=
      Nat.mul_mod _ _ _
    have h1 : (E.length + 1) % 4 = 3 := by omega
    rw [h, h1] at hmul; omega
  · right; exact h

/-- Cycle graph `C_n` edge list on `{0, ..., n - 1}` (for `n ≥ 3`). -/
def cycleEdges (n : Nat) : List (Nat × Nat) :=
  if n < 3 then [] else (List.range (n - 1)).map (fun i => (i, i + 1)) ++ [(0, n - 1)]

private theorem pathEdges_nodup (m : Nat) :
    ((List.range m).map (fun i => (i, i + 1))).Nodup := by
  apply nodup_map_of_inj _ _ List.nodup_range
  intro x _ y _ hxy
  exact (Prod.mk.inj hxy).1

private theorem cycleEdges_simple {n : Nat} (hn : 3 ≤ n) :
    IsSimpleEdgeList n (cycleEdges n) := by
  have hnot : ¬ n < 3 := by omega
  simp only [cycleEdges, hnot, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨pathEdges_nodup (n - 1), by simp, ?_⟩
    intro e1 he1 e2 he2
    simp only [List.mem_map, List.mem_range] at he1
    simp only [List.mem_singleton] at he2
    rcases he1 with ⟨i, hi, rfl⟩
    subst he2
    intro heq
    have h2 : i + 1 = n - 1 := (Prod.mk.inj heq).2
    have h1 : i = 0 := (Prod.mk.inj heq).1
    omega
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
    rcases he with ⟨i, hi, rfl⟩ | rfl <;> omega

private theorem filter_path_deg_sum (m v : Nat) :
    (((List.range m).map (fun i => (i, i + 1))).filter (fun e => decide (e.1 = v ∨ e.2 = v))).length =
      (if v < m then 1 else 0) + (if 1 ≤ v ∧ v ≤ m then 1 else 0) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
      List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hvm : v = m
    · subst hvm
      have hd : decide (v = v ∨ v + 1 = v) = true := by simp
      rw [hd]; simp only [↓reduceIte, List.length_singleton]
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have h1 : v < v + 1 := by omega
        have h2 : ¬ v < v := by omega
        have h3 : 1 ≤ v ∧ v ≤ v := by omega
        have h4 : 1 ≤ v ∧ v ≤ v + 1 := by omega
        simp [h1, h2, h4]
    · by_cases hvm1 : v = m + 1
      · subst hvm1
        have hd : decide (m = m + 1 ∨ m + 1 = m + 1) = true := by simp
        rw [hd]; simp only [↓reduceIte, List.length_singleton]
        have h1 : ¬ m + 1 < m := by omega
        have h2 : ¬ m + 1 < m + 1 := by omega
        have h3 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
        have h4 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
        simp [h1, h2, h4]
      · have hd : decide (m = v ∨ m + 1 = v) = false := by simp; omega
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        by_cases hlt : v < m
        · have hlt2 : v < m + 1 := by omega
          by_cases hv0 : v = 0
          · subst hv0; simp; omega
          · have h1 : 1 ≤ v ∧ v ≤ m := by omega
            have h2 : 1 ≤ v ∧ v ≤ m + 1 := by omega
            simp [hlt, hlt2, h1, h2]
        · have hgt : m + 1 < v := by omega
          have h1 : ¬ v < m + 1 := by omega
          have h2 : ¬ (1 ≤ v ∧ v ≤ m) := by omega
          have h3 : ¬ (1 ≤ v ∧ v ≤ m + 1) := by omega
          simp [hlt, h1, h2, h3]

/-- **Theorem 3**: The cycle `C_n` (`n ≥ 3`) is not graceful when `n ≡ 1` or `2 (mod 4)`. -/
theorem cycle_not_graceful_mod4 {n : Nat} (hn : 3 ≤ n) (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ¬ IsGraceful n (cycleEdges n) := by
  intro hg
  have hnot : ¬ n < 3 := by omega
  have hlen : (cycleEdges n).length = n := by
    simp only [cycleEdges, hnot, ↓reduceIte, List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    omega
  have heuler : ∀ v, v < n →
      ((cycleEdges n).filter (fun e => decide (e.1 = v ∨ e.2 = v))).length % 2 = 0 := by
    intro v hv
    simp only [cycleEdges, hnot, ↓reduceIte, List.filter_append, List.length_append,
      filter_path_deg_sum]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hv0 : v = 0
    · subst hv0
      have hd : decide (0 = 0 ∨ n - 1 = 0) = true := by simp
      rw [hd]; simp only [↓reduceIte, List.length_singleton]
      have h1 : 0 < n - 1 := by omega
      simp [h1]
    · by_cases hvn : v = n - 1
      · subst hvn
        have hd : decide (0 = n - 1 ∨ n - 1 = n - 1) = true := by simp
        rw [hd]; simp only [↓reduceIte, List.length_singleton]
        have h1 : ¬ n - 1 < n - 1 := by omega
        have h2 : 1 ≤ n - 1 ∧ n - 1 ≤ n - 1 := by omega
        simp [h1, h2]
      · have hd : decide (0 = v ∨ n - 1 = v) = false := by simp; omega
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        have h1 : v < n - 1 := by omega
        have h2 : 1 ≤ v ∧ v ≤ n - 1 := by omega
        simp [h1, h2]
  have hobs := rosa_eulerian_parity_obstruction (cycleEdges_simple hn) heuler hg
  rw [hlen] at hobs
  omega

/-! ## Part 3: Paths, Stars & Rosa's Caterpillar Theorem -/

/-- Path graph `P_n` edge list on `{0, ..., n - 1}`. -/
def pathEdges (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 1)).map (fun i => (i, i + 1))

/-- **Theorem 4**: Every path `P_n` (`n ≥ 1`) is graceful (via zigzag labeling). -/
theorem path_graceful {n : Nat} (hn : 1 ≤ n) : IsGraceful n (pathEdges n) := by
  let f : Nat → Nat := fun i => if i % 2 = 0 then i / 2 else n - 1 - i / 2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v hv
    simp only [pathEdges, List.length_map, List.length_range]
    dsimp only [f]
    split <;> omega
  · intro u v hu hv heq
    dsimp only [f] at heq
    by_cases hu2 : u % 2 = 0 <;> by_cases hv2 : v % 2 = 0
    · simp only [hu2, hv2, ↓reduceIte] at heq; omega
    · simp only [hu2, hv2, ↓reduceIte] at heq; omega
    · simp only [hu2, hv2, ↓reduceIte] at heq; omega
    · simp only [hu2, hv2, ↓reduceIte] at heq; omega
  · intro k hk1 hk2
    simp only [pathEdges, List.length_map, List.length_range] at hk2
    let i := n - 1 - k
    have hi : i < n - 1 := by dsimp only [i]; omega
    refine ⟨(i, i + 1), List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
    dsimp only [f, absDiff]
    by_cases hi2 : i % 2 = 0
    · have hi12 : (i + 1) % 2 ≠ 0 := by omega
      simp only [hi2, hi12, ↓reduceIte]
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      have hle : i / 2 ≤ n - 1 - i / 2 := by omega
      simp only [hdiv, hle, ↓reduceIte]
      dsimp only [i]; omega
    · have hi12 : (i + 1) % 2 = 0 := by omega
      simp only [hi2, hi12, ↓reduceIte]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      have hnot : ¬ n - 1 - i / 2 ≤ i / 2 + 1 := by omega
      simp only [hdiv, hnot, ↓reduceIte]
      dsimp only [i]; omega

/-- Star graph `K_{1,k}` edge list on `{0, ..., k}` with center `0`. -/
def starEdges (k : Nat) : List (Nat × Nat) :=
  (List.range k).map (fun i => (0, i + 1))

/-- **Theorem 5**: Every star `K_{1,k}` is graceful. -/
theorem star_graceful (k : Nat) : IsGraceful (k + 1) (starEdges k) := by
  refine ⟨id, ?_, ?_, ?_⟩
  · intro v hv
    simp only [starEdges, List.length_map, List.length_range, id]
    omega
  · intro u v _ _ heq; exact heq
  · intro m hm1 hm2
    simp only [starEdges, List.length_map, List.length_range] at hm2
    refine ⟨(0, m), List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by ext <;> omega⟩, ?_⟩
    simp [absDiff, id]

/-- Sum of list of `Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Number of vertices of a caterpillar specified by spine leaf-counts `ds`. -/
def caterpillarVerts (ds : List Nat) : Nat :=
  ds.length + listSum ds

/-- Edge list of a caterpillar starting at vertex `base`. -/
def caterpillarEdgesAux (base : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | [d] => (List.range d).map (fun j => (base, base + 1 + j))
  | d :: d2 :: rest =>
    ((List.range d).map (fun j => (base, base + 1 + j))) ++
    ((base, base + 1 + d) :: caterpillarEdgesAux (base + 1 + d) (d2 :: rest))

/-- Edge list of a caterpillar on `{0, ..., caterpillarVerts ds - 1}`. -/
def caterpillarEdges (ds : List Nat) : List (Nat × Nat) :=
  caterpillarEdgesAux 0 ds

private theorem caterpillarEdgesAux_length (base : Nat) :
    ∀ (ds : List Nat), ds ≠ [] →
      (caterpillarEdgesAux base ds).length = ds.length + listSum ds - 1
  | [], h => absurd rfl h
  | [d], _ => by simp [caterpillarEdgesAux, listSum]
  | d :: d2 :: rest, _ => by
    have ih := caterpillarEdgesAux_length (base + 1 + d) (d2 :: rest) (by simp)
    simp only [caterpillarEdgesAux, List.length_append, List.length_map, List.length_range,
      List.length_cons, ih, listSum]
    have hlen : 1 ≤ (d2 :: rest).length := by simp
    omega

private def catLabelAux (flip : Bool) (lo hi base : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | [_d], v =>
    if v = base then (if flip then hi else lo)
    else if flip then lo + (v - (base + 1)) else hi - (v - (base + 1))
  | d :: d2 :: rest, v =>
    if v = base then (if flip then hi else lo)
    else if v < base + 1 + d then
      if flip then lo + (v - (base + 1)) else hi - (v - (base + 1))
    else
      if flip then catLabelAux false (lo + d) (hi - 1) (base + 1 + d) (d2 :: rest) v
      else catLabelAux true (lo + 1) (hi - d) (base + 1 + d) (d2 :: rest) v

private theorem caterpillarEdgesAux_bounds (base : Nat) :
    ∀ (ds : List Nat), ∀ e ∈ caterpillarEdgesAux base ds,
      base ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < base + (ds.length + listSum ds)
  | [], _, h => by simp [caterpillarEdgesAux] at h
  | [_d], e, h => by
    simp only [caterpillarEdgesAux, List.mem_map, List.mem_range] at h
    rcases h with ⟨j, hj, rfl⟩
    simp only [List.length_singleton, listSum]
    omega
  | d :: d2 :: rest, e, h => by
    simp only [caterpillarEdgesAux, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons] at h
    have hlen : 1 ≤ (d2 :: rest).length := by simp
    simp only [List.length_cons, listSum]
    rcases h with ⟨j, hj, rfl⟩ | rfl | he
    · omega
    · omega
    · have ih := caterpillarEdgesAux_bounds (base + 1 + d) (d2 :: rest) e he
      simp only [List.length_cons, listSum] at ih
      omega

private theorem catLabelAux_spec :
    ∀ (ds : List Nat) (_hne : ds ≠ []) (flip : Bool) (lo hi base : Nat),
      lo + (ds.length + listSum ds) = hi + 1 →
      (∀ v, base ≤ v → v < base + (ds.length + listSum ds) →
        lo ≤ catLabelAux flip lo hi base ds v ∧ catLabelAux flip lo hi base ds v ≤ hi) ∧
      (∀ u v, base ≤ u → u < base + (ds.length + listSum ds) →
        base ≤ v → v < base + (ds.length + listSum ds) →
        catLabelAux flip lo hi base ds u = catLabelAux flip lo hi base ds v → u = v) ∧
      (∀ k, 1 ≤ k → k ≤ hi - lo →
        ∃ e ∈ caterpillarEdgesAux base ds,
          absDiff (catLabelAux flip lo hi base ds e.1) (catLabelAux flip lo hi base ds e.2) = k)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [d], _, flip, lo, hi, base, hspan => by
    simp only [List.length_singleton, listSum] at hspan ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro v hv1 hv2
      dsimp only [catLabelAux]
      by_cases hvb : v = base
      · subst hvb; simp only [↓reduceIte]; split <;> omega
      · simp only [hvb, ↓reduceIte]; split <;> omega
    · intro u v hu1 hu2 hv1 hv2 heq
      dsimp only [catLabelAux] at heq
      by_cases hub : u = base <;> by_cases hvb : v = base
      · omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        cases flip <;> simp at heq <;> omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        cases flip <;> simp at heq <;> omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        cases flip <;> simp at heq <;> omega
    · intro k hk1 hk2
      simp only [caterpillarEdgesAux]
      let j := hi - lo - k
      have hj : j < d := by dsimp only [j]; omega
      refine ⟨(base, base + 1 + j), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      dsimp only [catLabelAux]
      have hne : base + 1 + j ≠ base := by omega
      simp only [↓reduceIte, hne]
      cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, absDiff, Nat.add_sub_cancel_left]
      · have hval : hi - j = lo + k := by dsimp only [j]; omega
        rw [hval]; split <;> omega
      · have hval : lo + j = hi - k := by dsimp only [j]; omega
        rw [hval]; split <;> omega
  | d :: d2 :: rest, _, flip, lo, hi, base, hspan => by
    let sz := (d2 :: rest).length + listSum (d2 :: rest)
    have hsz : 1 ≤ sz := by dsimp only [sz]; simp; omega
    have hspan_all : lo + (1 + d + sz) = hi + 1 := by
      dsimp only [sz] at hspan ⊢
      simp only [List.length_cons, listSum] at hspan ⊢
      omega
    have ihF := catLabelAux_spec (d2 :: rest) (by simp) true (lo + 1) (hi - d) (base + 1 + d)
      (by dsimp only [sz] at hspan_all ⊢; omega)
    have ihT := catLabelAux_spec (d2 :: rest) (by simp) false (lo + d) (hi - 1) (base + 1 + d)
      (by dsimp only [sz] at hspan_all ⊢; omega)
    have hsz_eq : (d :: d2 :: rest).length + listSum (d :: d2 :: rest) = 1 + d + sz := by
      dsimp only [sz]; simp only [List.length_cons, listSum]; omega
    rw [hsz_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro v hv1 hv2
      dsimp only [catLabelAux]
      by_cases hvb : v = base
      · subst hvb; simp only [↓reduceIte]; cases flip <;> simp <;> omega
      · simp only [hvb, ↓reduceIte]
        by_cases hv_leaf : v < base + 1 + d
        · simp only [hv_leaf, ↓reduceIte]; cases flip <;> simp <;> omega
        · simp only [hv_leaf, ↓reduceIte]
          cases flip
          · have hb := ihF.1 v (by omega) (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢; omega
          · have hb := ihT.1 v (by omega) (by omega)
            simp only [↓reduceIte] at hb ⊢; omega
    · intro u v hu1 hu2 hv1 hv2 heq
      dsimp only [catLabelAux] at heq
      by_cases hub : u = base <;> by_cases hvb : v = base
      · omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        by_cases hv_leaf : v < base + 1 + d
        · simp only [hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq <;> omega
        · simp only [hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq
          · have hb := ihF.1 v (by omega) (by omega)
            omega
          · have hb := ihT.1 v (by omega) (by omega)
            omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        by_cases hu_leaf : u < base + 1 + d
        · simp only [hu_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq <;> omega
        · simp only [hu_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq
          · have hb := ihF.1 u (by omega) (by omega)
            omega
          · have hb := ihT.1 u (by omega) (by omega)
            omega
      · simp only [hub, hvb, ↓reduceIte] at heq
        by_cases hu_leaf : u < base + 1 + d <;> by_cases hv_leaf : v < base + 1 + d
        · simp only [hu_leaf, hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq <;> omega
        · simp only [hu_leaf, hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq
          · have hb := ihF.1 v (by omega) (by omega)
            omega
          · have hb := ihT.1 v (by omega) (by omega)
            omega
        · simp only [hu_leaf, hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp at heq
          · have hb := ihF.1 u (by omega) (by omega)
            omega
          · have hb := ihT.1 u (by omega) (by omega)
            omega
        · simp only [hu_leaf, hv_leaf, ↓reduceIte] at heq
          cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
          · exact ihF.2.1 u v (by omega) (by omega) (by omega) (by omega) heq
          · exact ihT.2.1 u v (by omega) (by omega) (by omega) (by omega) heq
    · intro k hk1 hk2
      simp only [caterpillarEdgesAux]
      by_cases hk_rec : k ≤ hi - lo - d - 1
      · cases flip
        · rcases ihF.2.2 k hk1 (by omega) with ⟨e, heE, hdiff⟩
          have heb := caterpillarEdgesAux_bounds (base + 1 + d) (d2 :: rest) e heE
          refine ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ heE), ?_⟩
          have h1 : catLabelAux false lo hi base (d :: d2 :: rest) e.1 =
              catLabelAux true (lo + 1) (hi - d) (base + 1 + d) (d2 :: rest) e.1 := by
            dsimp only [catLabelAux]
            have hne1 : ¬ (e.1 = base) := by omega
            have hlt1 : ¬ (e.1 < base + 1 + d) := by omega
            simp only [hne1, hlt1, ↓reduceIte, Bool.false_eq_true]
          have h2 : catLabelAux false lo hi base (d :: d2 :: rest) e.2 =
              catLabelAux true (lo + 1) (hi - d) (base + 1 + d) (d2 :: rest) e.2 := by
            dsimp only [catLabelAux]
            have hne1 : ¬ (e.2 = base) := by omega
            have hlt1 : ¬ (e.2 < base + 1 + d) := by omega
            simp only [hne1, hlt1, ↓reduceIte, Bool.false_eq_true]
          rw [h1, h2]; exact hdiff
        · rcases ihT.2.2 k hk1 (by omega) with ⟨e, heE, hdiff⟩
          have heb := caterpillarEdgesAux_bounds (base + 1 + d) (d2 :: rest) e heE
          refine ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ heE), ?_⟩
          have h1 : catLabelAux true lo hi base (d :: d2 :: rest) e.1 =
              catLabelAux false (lo + d) (hi - 1) (base + 1 + d) (d2 :: rest) e.1 := by
            dsimp only [catLabelAux]
            have hne1 : ¬ (e.1 = base) := by omega
            have hlt1 : ¬ (e.1 < base + 1 + d) := by omega
            simp only [hne1, hlt1, ↓reduceIte]
          have h2 : catLabelAux true lo hi base (d :: d2 :: rest) e.2 =
              catLabelAux false (lo + d) (hi - 1) (base + 1 + d) (d2 :: rest) e.2 := by
            dsimp only [catLabelAux]
            have hne1 : ¬ (e.2 = base) := by omega
            have hlt1 : ¬ (e.2 < base + 1 + d) := by omega
            simp only [hne1, hlt1, ↓reduceIte]
          rw [h1, h2]; exact hdiff
      · by_cases hk_sp : k = hi - lo - d
        · refine ⟨(base, base + 1 + d), List.mem_append_right _ List.mem_cons_self, ?_⟩
          have hspine_val : ∀ (fl : Bool) (l' h' b' : Nat),
              catLabelAux fl l' h' b' (d2 :: rest) b' = if fl then h' else l' := by
            intro fl l' h' b'
            cases rest <;> simp [catLabelAux]
          dsimp only [catLabelAux]
          have hne1 : base + 1 + d ≠ base := by omega
          have hnot : ¬ (base + 1 + d < base + 1 + d) := by omega
          simp only [↓reduceIte, hne1, hnot]
          cases flip
          · simp only [Bool.false_eq_true, ↓reduceIte, hspine_val, absDiff]
            split <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte, hspine_val, absDiff]
            split <;> omega
        · let j := hi - lo - k
          have hj : j < d := by dsimp only [j]; omega
          refine ⟨(base, base + 1 + j),
            List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
          dsimp only [catLabelAux]
          have hne1 : base + 1 + j ≠ base := by omega
          have hlt1 : base + 1 + j < base + 1 + d := by omega
          simp only [↓reduceIte, hne1, hlt1]
          cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, absDiff, Nat.add_sub_cancel_left]
          · have hval : hi - j = lo + k := by dsimp only [j]; omega
            rw [hval]; split <;> omega
          · have hval : lo + j = hi - k := by dsimp only [j]; omega
            rw [hval]; split <;> omega

/-- **Theorem 6 (Rosa's Caterpillar Theorem, 1967)**:
    Every caterpillar tree (`ds ≠ []`) is graceful. -/
theorem caterpillar_graceful (ds : List Nat) (hne : ds ≠ []) :
    IsGraceful (caterpillarVerts ds) (caterpillarEdges ds) := by
  have hlen_pos : 1 ≤ ds.length := by cases ds with | nil => exact absurd rfl hne | cons _ _ => simp
  have hspec := catLabelAux_spec ds hne false 0 (caterpillarVerts ds - 1) 0 (by
    dsimp only [caterpillarVerts]; omega)
  refine ⟨catLabelAux false 0 (caterpillarVerts ds - 1) 0 ds, ?_, ?_, ?_⟩
  · intro v hv
    rw [caterpillarEdges, caterpillarEdgesAux_length 0 ds hne]
    exact (hspec.1 v (Nat.zero_le v) (by simpa [caterpillarVerts] using hv)).2
  · intro u v hu hv heq
    exact hspec.2.1 u v (Nat.zero_le u) (by simpa [caterpillarVerts] using hu)
      (Nat.zero_le v) (by simpa [caterpillarVerts] using hv) heq
  · intro k hk1 hk2
    rw [caterpillarEdges, caterpillarEdgesAux_length 0 ds hne] at hk2
    exact hspec.2.2 k hk1 (by dsimp only [caterpillarVerts] at hk2 ⊢; omega)

/-! ## Part 4: Complete Graphs & Golomb's Theorem (`K_n` graceful iff `1 ≤ n ≤ 4`) -/

/-- Complete graph `K_n` edge list on `{0, ..., n - 1}`: all pairs `(u, v)` with `u < v < n`. -/
def completeEdges : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => completeEdges n ++ (List.range n).map (fun u => (u, n))

private theorem completeEdges_simple (n : Nat) : IsSimpleEdgeList n (completeEdges n) := by
  induction n with
  | zero => exact ⟨List.nodup_nil, fun _ h => by simp [completeEdges] at h⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [completeEdges, List.nodup_append]
      refine ⟨ih.1, ?_, ?_⟩
      · apply nodup_map_of_inj _ _ List.nodup_range
        intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
      · intro e1 he1 e2 he2
        simp only [List.mem_map, List.mem_range] at he2
        rcases he2 with ⟨u, _, rfl⟩
        have hlt := ih.2 e1 he1
        intro heq
        have : e1.2 = n := (Prod.mk.inj heq).2
        omega
    · intro e he
      simp only [completeEdges, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with he1 | ⟨u, hu, rfl⟩
      · have := ih.2 e he1; omega
      · omega

private theorem mem_completeEdges_iff (n u v : Nat) :
    (u, v) ∈ completeEdges n ↔ u < v ∧ v < n := by
  induction n with
  | zero => simp [completeEdges]
  | succ n ih =>
    simp only [completeEdges, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨w, hw, heq⟩)
      · exact ⟨h1, by omega⟩
      · cases heq; exact ⟨hw, by omega⟩
    · rintro ⟨huv, hvn⟩
      by_cases hvn' : v < n
      · left; exact ⟨huv, hvn'⟩
      · right; refine ⟨u, by omega, ?_⟩
        ext <;> omega

private theorem completeEdges_length (n : Nat) :
    2 * (completeEdges n).length = n * (n - 1) := by
  induction n with
  | zero => simp [completeEdges]
  | succ n ih =>
    simp only [completeEdges, List.length_append, List.length_map, List.length_range,
      Nat.mul_add, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

private theorem completeEdges_length_ge10 {n : Nat} (hn : 5 ≤ n) :
    10 ≤ (completeEdges n).length := by
  have h2 := completeEdges_length n
  have hge : 5 * 4 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  omega

private theorem completeEdges_length_ge15 {n : Nat} (hn : 6 ≤ n) :
    15 ≤ (completeEdges n).length := by
  have h2 := completeEdges_length n
  have hge : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  omega

/-- **Theorem 7**: `K_n` is graceful for `1 ≤ n ≤ 4`. -/
theorem complete_graph_graceful_le_4 {n : Nat} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    IsGraceful n (completeEdges n) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨fun _ => 0, fun _ _ => by simp [completeEdges], fun u v hu hv _ => by omega, fun k hk1 hk2 => by simp [completeEdges] at hk2; omega⟩
  · refine ⟨fun v => v, fun v hv => by simp [completeEdges]; omega, fun _ _ _ _ h => h, fun k hk1 hk2 => ?_⟩
    simp [completeEdges] at hk2
    have hk_eq : k = 1 := by omega
    subst hk_eq
    refine ⟨(0, 1), by decide, by decide⟩
  · refine ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 3, ?_, ?_, ?_⟩
    · intro v hv; simp [completeEdges]; split <;> (try split) <;> omega
    · intro u v hu hv heq
      have h1 : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      have h2 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp at heq ⊢ <;> omega
    · intro k hk1 hk2
      simp [completeEdges] at hk2
      have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk with rfl | rfl | rfl
      · exact ⟨(0, 1), by decide, by decide⟩
      · exact ⟨(1, 2), by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide⟩
  · refine ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 4 else 6, ?_, ?_, ?_⟩
    · intro v hv; simp [completeEdges]; split <;> (try split) <;> (try split) <;> omega
    · intro u v hu hv heq
      have h1 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      have h2 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> simp at heq ⊢ <;> omega
    · intro k hk1 hk2
      simp [completeEdges] at hk2
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 1), by decide, by decide⟩
      · exact ⟨(2, 3), by decide, by decide⟩
      · exact ⟨(1, 2), by decide, by decide⟩
      · exact ⟨(0, 2), by decide, by decide⟩
      · exact ⟨(1, 3), by decide, by decide⟩
      · exact ⟨(0, 3), by decide, by decide⟩

private theorem absDiff_eq_m_iff {m a b : Nat} (_ha : a ≤ m) (_hb : b ≤ m)
    (hdiff : absDiff a b = m) :
    (a = 0 ∧ b = m) ∨ (a = m ∧ b = 0) := by
  dsimp only [absDiff] at hdiff
  split at hdiff <;> omega

private theorem absDiff_eq_m_sub_1_iff {m a b : Nat} (_hm : 2 ≤ m) (_ha : a ≤ m) (_hb : b ≤ m)
    (hdiff : absDiff a b = m - 1) :
    (a = 0 ∧ b = m - 1) ∨ (a = m - 1 ∧ b = 0) ∨ (a = 1 ∧ b = m) ∨ (a = m ∧ b = 1) := by
  dsimp only [absDiff] at hdiff
  split at hdiff <;> omega

private theorem absDiff_eq_m_sub_k_iff {m k a b : Nat} (_hk : k ≤ m) (_ha : a ≤ m) (_hb : b ≤ m)
    (hdiff : absDiff a b = m - k) :
    a + (m - k) = b ∨ b + (m - k) = a := by
  dsimp only [absDiff] at hdiff
  split at hdiff <;> omega

/-- **Theorem 8 (Golomb's Theorem, 1972)**: `K_n` is not graceful for any `n ≥ 5`. -/
theorem complete_graph_not_graceful_ge_5 {n : Nat} (hn : 5 ≤ n) :
    ¬ IsGraceful n (completeEdges n) := by
  rintro ⟨f, hf⟩
  let m := (completeEdges n).length
  have hm10 : 10 ≤ m := completeEdges_length_ge10 hn
  have hsim := completeEdges_simple n
  have h0m : (∃ v0, v0 < n ∧ f v0 = 0) ∧ (∃ vm, vm < n ∧ f vm = m) := by
    rcases hf.2.2 m (by omega) (Nat.le_refl m) with ⟨e, heE, hdiff⟩
    have he := hsim.2 e heE
    rcases absDiff_eq_m_iff (hf.1 e.1 (by omega)) (hf.1 e.2 he.2) hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨e.1, by omega, h1⟩, ⟨e.2, he.2, h2⟩⟩
    · exact ⟨⟨e.2, he.2, h2⟩, ⟨e.1, by omega, h1⟩⟩
  have hcontra : ∀ (g : Nat → Nat), IsGracefulLabeling n (completeEdges n) g →
      (∃ v0, v0 < n ∧ g v0 = 0) →
      (∃ vm, vm < n ∧ g vm = m) →
      (∃ v1, v1 < n ∧ g v1 = 1) → False := by
    intro g hg ⟨v0, hv0, hg0⟩ ⟨vm, hvm, hgm⟩ ⟨v1, hv1, hg1⟩
    have hinj_e := graceful_edge_labels_inj hsim.1 hg
    have hno_dup_edge : ∀ u1 u2 w1 w2, u1 < u2 → u2 < n → w1 < w2 → w2 < n →
        absDiff (g u1) (g u2) = absDiff (g w1) (g w2) → u1 = w1 ∧ u2 = w2 := by
      intro u1 u2 w1 w2 hu12 hu2 hw12 hw2 heq
      have he1 : (u1, u2) ∈ completeEdges n := (mem_completeEdges_iff n u1 u2).mpr ⟨hu12, hu2⟩
      have he2 : (w1, w2) ∈ completeEdges n := (mem_completeEdges_iff n w1 w2).mpr ⟨hw12, hw2⟩
      have := hinj_e (u1, u2) he1 (w1, w2) he2 heq
      exact Prod.mk.inj this
    have hno_same_diff : ∀ a1 a2 b1 b2, a1 < n → a2 < n → a1 ≠ a2 →
        b1 < n → b2 < n → b1 ≠ b2 →
        absDiff (g a1) (g a2) = absDiff (g b1) (g b2) →
        (a1 = b1 ∧ a2 = b2) ∨ (a1 = b2 ∧ a2 = b1) := by
      intro a1 a2 b1 b2 ha1 ha2 ha12 hb1 hb2 hb12 heq
      rcases Nat.lt_or_gt_of_ne ha12 with ha_lt | ha_gt <;>
        rcases Nat.lt_or_gt_of_ne hb12 with hb_lt | hb_gt
      · left; exact hno_dup_edge a1 a2 b1 b2 ha_lt ha2 hb_lt hb2 heq
      · rw [absDiff_comm (g b1) (g b2)] at heq
        right; have := hno_dup_edge a1 a2 b2 b1 ha_lt ha2 hb_gt hb1 heq
        exact ⟨this.1, this.2⟩
      · rw [absDiff_comm (g a1) (g a2)] at heq
        right; have := hno_dup_edge a2 a1 b1 b2 ha_gt ha1 hb_lt hb2 heq
        exact ⟨this.2, this.1⟩
      · rw [absDiff_comm (g a1) (g a2), absDiff_comm (g b1) (g b2)] at heq
        left; have := hno_dup_edge a2 a1 b2 b1 ha_gt ha1 hb_gt hb1 heq
        exact ⟨this.2, this.1⟩
    have hv01 : v0 ≠ v1 := fun h => by rw [h] at hg0; omega
    have hvm1 : vm ≠ v1 := fun h => by rw [h] at hgm; omega
    have hdiff1 : absDiff (g v0) (g v1) = 1 := by rw [hg0, hg1]; decide
    have hno_m1 : ∀ x, x < n → g x ≠ m - 1 := by
      intro x hx hgx
      have hxm : x ≠ vm := fun h => by rw [h] at hgx; omega
      have hd : absDiff (g x) (g vm) = 1 := by rw [hgx, hgm]; dsimp only [absDiff]; split <;> omega
      rcases hno_same_diff x vm v0 v1 hx hvm hxm hv0 hv1 hv01 (hd.trans hdiff1.symm) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hgx; omega
      · rw [h2] at hgm; omega
    have hno_2 : ∀ x, x < n → g x ≠ 2 := by
      intro x hx hgx
      have hx1 : x ≠ v1 := fun h => by rw [h] at hgx; omega
      have hd : absDiff (g x) (g v1) = 1 := by rw [hgx, hg1]; decide
      rcases hno_same_diff x v1 v0 v1 hx hv1 hx1 hv0 hv1 hv01 (hd.trans hdiff1.symm) with
        ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [h1] at hgx; omega
      · rw [h2] at hg1; omega
    have hm2_ex : ∃ vm2, vm2 < n ∧ g vm2 = m - 2 := by
      rcases hg.2.2 (m - 2) (by omega) (by omega) with ⟨e, heE, hdiff⟩
      have he := hsim.2 e heE
      have hb1 := hg.1 e.1 (by omega)
      have hb2 := hg.1 e.2 he.2
      rcases absDiff_eq_m_sub_k_iff (by omega : 2 ≤ m) hb1 hb2 hdiff with hs | hs
      · have hcases : g e.1 = 0 ∨ g e.1 = 1 ∨ g e.1 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact ⟨e.2, he.2, by omega⟩
        · exfalso; exact hno_m1 e.2 he.2 (by omega)
        · exfalso; exact hno_2 e.1 (by omega) h2
      · have hcases : g e.2 = 0 ∨ g e.2 = 1 ∨ g e.2 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact ⟨e.1, by omega, by omega⟩
        · exfalso; exact hno_m1 e.1 (by omega) (by omega)
        · exfalso; exact hno_2 e.2 he.2 h2
    rcases hm2_ex with ⟨vm2, hvm2, hgm2⟩
    have hvmm2 : vm ≠ vm2 := fun h => by rw [h] at hgm; omega
    have hdiff2 : absDiff (g vm2) (g vm) = 2 := by
      rw [hgm2, hgm]; dsimp only [absDiff]; split <;> omega
    have hno_3 : ∀ x, x < n → g x ≠ 3 := by
      intro x hx hgx
      have hx1 : x ≠ v1 := fun h => by rw [h] at hgx; omega
      have hd : absDiff (g x) (g v1) = 2 := by rw [hgx, hg1]; decide
      rcases hno_same_diff x v1 vm2 vm hx hv1 hx1 hvm2 hvm hvmm2.symm (hd.trans hdiff2.symm) with
        ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2] at hg1; omega
      · rw [h1] at hgx; omega
    have hno_m3 : ∀ x, x < n → g x ≠ m - 3 := by
      intro x hx hgx
      have hxm2 : x ≠ vm2 := fun h => by rw [h] at hgx; omega
      have hd : absDiff (g x) (g vm2) = 1 := by rw [hgx, hgm2]; dsimp only [absDiff]; split <;> omega
      rcases hno_same_diff x vm2 v0 v1 hx hvm2 hxm2 hv0 hv1 hv01 (hd.trans hdiff1.symm) with
        ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [h1] at hgx; omega
      · rw [h2] at hgm2; omega
    have hno_m4 : ∀ x, x < n → g x ≠ m - 4 := by
      intro x hx hgx
      have hxm2 : x ≠ vm2 := fun h => by rw [h] at hgx; omega
      have hd : absDiff (g x) (g vm2) = 2 := by rw [hgx, hgm2]; dsimp only [absDiff]; split <;> omega
      rcases hno_same_diff x vm2 vm2 vm hx hvm2 hxm2 hvm2 hvm hvmm2.symm (hd.trans hdiff2.symm) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hgm2; omega
      · rw [h1] at hgx; omega
    have h4_ex : ∃ v4, v4 < n ∧ g v4 = 4 := by
      rcases hg.2.2 (m - 4) (by omega) (by omega) with ⟨e, heE, hdiff⟩
      have he := hsim.2 e heE
      have hb1 := hg.1 e.1 (by omega)
      have hb2 := hg.1 e.2 he.2
      rcases absDiff_eq_m_sub_k_iff (by omega : 4 ≤ m) hb1 hb2 hdiff with hs | hs
      · have hcases : g e.1 = 0 ∨ g e.1 = 1 ∨ g e.1 = 2 ∨ g e.1 = 3 ∨ g e.1 = 4 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · exfalso; exact hno_m4 e.2 he.2 (by omega)
        · exfalso; exact hno_m3 e.2 he.2 (by omega)
        · exfalso; exact hno_2 e.1 (by omega) h2
        · exfalso; exact hno_3 e.1 (by omega) h3
        · exact ⟨e.1, by omega, h4⟩
      · have hcases : g e.2 = 0 ∨ g e.2 = 1 ∨ g e.2 = 2 ∨ g e.2 = 3 ∨ g e.2 = 4 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · exfalso; exact hno_m4 e.1 (by omega) (by omega)
        · exfalso; exact hno_m3 e.1 (by omega) (by omega)
        · exfalso; exact hno_2 e.2 he.2 h2
        · exfalso; exact hno_3 e.2 he.2 h3
        · exact ⟨e.2, he.2, h4⟩
    rcases h4_ex with ⟨v4, hv4, hg4⟩
    have hv04 : v0 ≠ v4 := fun h => by rw [h] at hg0; omega
    have hv4m2 : v4 ≠ vm2 := fun h => by rw [h] at hg4; omega
    by_cases hn5 : n = 5
    · subst hn5
      have hm_val : m = 10 := by dsimp only [m]; decide
      have hd1 : absDiff (g v0) (g v4) = 4 := by rw [hg0, hg4]; decide
      have hd2 : absDiff (g v4) (g vm2) = 4 := by
        rw [hg4, hgm2, hm_val]; decide
      rcases hno_same_diff v0 v4 v4 vm2 hv0 hv4 hv04 hv4 hvm2 hv4m2 (hd1.trans hd2.symm) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hg0; omega
      · rw [h1] at hg0; omega
    · have hn6 : 6 ≤ n := by omega
      have hm15 : 15 ≤ m := completeEdges_length_ge15 hn6
      have hv14 : v1 ≠ v4 := fun h => by rw [h] at hg1; omega
      have hdiff3 : absDiff (g v1) (g v4) = 3 := by rw [hg1, hg4]; decide
      have hno_m5 : ∀ x, x < n → g x ≠ m - 5 := by
        intro x hx hgx
        have hxm2 : x ≠ vm2 := fun h => by rw [h] at hgx; omega
        have hd : absDiff (g x) (g vm2) = 3 := by
          rw [hgx, hgm2]; dsimp only [absDiff]; split <;> omega
        rcases hno_same_diff x vm2 v1 v4 hx hvm2 hxm2 hv1 hv4 hv14 (hd.trans hdiff3.symm) with
          ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [h1] at hgx; omega
        · rw [h2] at hgm2; omega
      have hno_5 : ∀ x, x < n → g x ≠ 5 := by
        intro x hx hgx
        have hx4 : x ≠ v4 := fun h => by rw [h] at hgx; omega
        have hd : absDiff (g x) (g v4) = 1 := by rw [hgx, hg4]; decide
        rcases hno_same_diff x v4 v0 v1 hx hv4 hx4 hv0 hv1 hv01 (hd.trans hdiff1.symm) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hgx; omega
        · rw [h2] at hg4; omega
      rcases hg.2.2 (m - 5) (by omega) (by omega) with ⟨e, heE, hdiff⟩
      have he := hsim.2 e heE
      have hb1 := hg.1 e.1 (by omega)
      have hb2 := hg.1 e.2 he.2
      rcases absDiff_eq_m_sub_k_iff (by omega : 5 ≤ m) hb1 hb2 hdiff with hs | hs
      · have hcases : g e.1 = 0 ∨ g e.1 = 1 ∨ g e.1 = 2 ∨ g e.1 = 3 ∨ g e.1 = 4 ∨ g e.1 = 5 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
        · exact hno_m5 e.2 he.2 (by omega)
        · exact hno_m4 e.2 he.2 (by omega)
        · exact hno_2 e.1 (by omega) h2
        · exact hno_3 e.1 (by omega) h3
        · exact hno_m1 e.2 he.2 (by omega)
        · exact hno_5 e.1 (by omega) h5
      · have hcases : g e.2 = 0 ∨ g e.2 = 1 ∨ g e.2 = 2 ∨ g e.2 = 3 ∨ g e.2 = 4 ∨ g e.2 = 5 := by omega
        rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
        · exact hno_m5 e.1 (by omega) (by omega)
        · exact hno_m4 e.1 (by omega) (by omega)
        · exact hno_2 e.2 he.2 h2
        · exact hno_3 e.2 he.2 h3
        · exact hno_m1 e.1 (by omega) (by omega)
        · exact hno_5 e.2 he.2 h5
  rcases hf.2.2 (m - 1) (by omega) (by omega) with ⟨e, heE, hdiff⟩
  have he := hsim.2 e heE
  rcases absDiff_eq_m_sub_1_iff (by omega : 2 ≤ m) (hf.1 e.1 (by omega)) (hf.1 e.2 he.2) hdiff with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hf' := graceful_complement_symmetry hsim hf
    exact hcontra (fun v => m - f v) hf'
      ⟨h0m.2.choose, h0m.2.choose_spec.1, by rw [h0m.2.choose_spec.2, Nat.sub_self]⟩
      ⟨h0m.1.choose, h0m.1.choose_spec.1, by rw [h0m.1.choose_spec.2, Nat.sub_zero]⟩
      ⟨e.2, he.2, by rw [h2]; omega⟩
  · have hf' := graceful_complement_symmetry hsim hf
    exact hcontra (fun v => m - f v) hf'
      ⟨h0m.2.choose, h0m.2.choose_spec.1, by rw [h0m.2.choose_spec.2, Nat.sub_self]⟩
      ⟨h0m.1.choose, h0m.1.choose_spec.1, by rw [h0m.1.choose_spec.2, Nat.sub_zero]⟩
      ⟨e.1, by omega, by rw [h1]; omega⟩
  · exact hcontra f hf h0m.1 h0m.2 ⟨e.1, by omega, h1⟩
  · exact hcontra f hf h0m.1 h0m.2 ⟨e.2, he.2, h2⟩

/-- **Theorem 9**: For `n ≥ 1`, `K_n` is graceful if and only if `n ≤ 4`. -/
theorem complete_graph_graceful_iff {n : Nat} (hn : 1 ≤ n) :
    IsGraceful n (completeEdges n) ↔ n ≤ 4 := by
  constructor
  · intro hg
    by_cases hle : n ≤ 4
    · exact hle
    · exfalso; exact complete_graph_not_graceful_ge_5 (by omega) hg
  · intro hle
    exact complete_graph_graceful_le_4 hn hle

end GracefulTrees

