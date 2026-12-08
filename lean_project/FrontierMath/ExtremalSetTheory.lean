/-
  FrontierMath/ExtremalSetTheory.lean
  ===================================
  Linear Algebra Method in Extremal Set Theory in pure Lean 4.36.0 (zero Mathlib, zero `sorry`):
    1. `F_2` Linear Algebra & Gaussian Elimination (`linIndepF2_card_le`, `self_ortho_f2_card_le`):
       Any `F_2`-linearly independent list in `F_2^n` has length `≤ n`;
       Any self-orthogonal family in `F_2^n` has cardinality `≤ 2 ^ (n / 2)`.
    2. Berlekamp's Oddtown & Eventown Theorems (1969):
       - `oddtown_bound`: Odd-sized sets with even pairwise intersections have size `≤ n`.
       - `oddtown_sharp`: Explicit singleton family achieves `n`.
       - `eventown_bound`: Even-sized sets with even pairwise intersections have size `≤ 2 ^ (n / 2)`.
       - `eventown_sharp`: Explicit paired-block family achieves `2 ^ (n / 2)`.
    3. Non-Uniform Fisher's Inequality (Majumdar 1953 / Babai–Frankl):
       - `linIndepInt_card_le`: Fraction-free integer Gaussian elimination (`m > n → ∃ nontrivial c, ∑ c_i v_i = 0`).
       - `nonuniform_fisher_inequality`: For `λ ≥ 1`, any family of `m` subsets of `[n]` with `|A_i| > λ`
         and `|A_i ∩ A_j| = λ` (`i ≠ j`) satisfies `m ≤ n`.
-/

import FrontierMath.FiniteFieldChar

namespace ExtremalSetTheory

open FiniteFieldChar

/-! ## Part 1: `F_2` Vector Space, Dot Product, and Gaussian Elimination -/

def zeroVec (n : Nat) : Fin n → Bool := fun _ => false

def xorVec {n : Nat} (u v : Fin n → Bool) : Fin n → Bool := fun i => xor (u i) (v i)

def xorSum {n : Nat} (L : List (Fin n → Bool)) : Fin n → Bool :=
  L.foldl xorVec (zeroVec n)

def dotF2 {n : Nat} (u v : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (u i && v i)) false

def hammingWeight {n : Nat} (u : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun i => u i)).length

def interWeight {n : Nat} (u v : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun i => u i && v i)).length

theorem xorVec_comm {n : Nat} (u v : Fin n → Bool) : xorVec u v = xorVec v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

theorem xorVec_assoc {n : Nat} (u v w : Fin n → Bool) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem xorVec_zero_left {n : Nat} (u : Fin n → Bool) : xorVec (zeroVec n) u = u := by
  funext i; exact Bool.false_xor (u i)

theorem xorVec_zero_right {n : Nat} (u : Fin n → Bool) : xorVec u (zeroVec n) = u := by
  funext i; exact Bool.xor_false (u i)

theorem xorVec_self {n : Nat} (u : Fin n → Bool) : xorVec u u = zeroVec n := by
  funext i; exact Bool.xor_self (u i)

private theorem foldl_xorVec_init {n : Nat} (init : Fin n → Bool) (L : List (Fin n → Bool)) :
    L.foldl xorVec init = xorVec init (L.foldl xorVec (zeroVec n)) := by
  induction L generalizing init with
  | nil => exact (xorVec_zero_right init).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xorVec init a), ih (xorVec (zeroVec n) a), xorVec_zero_left, xorVec_assoc]

theorem xorSum_cons {n : Nat} (a : Fin n → Bool) (t : List (Fin n → Bool)) :
    xorSum (a :: t) = xorVec a (xorSum t) := by
  unfold xorSum
  simp only [List.foldl_cons, xorVec_zero_left]
  exact foldl_xorVec_init a t

theorem xorSum_append {n : Nat} (L1 L2 : List (Fin n → Bool)) :
    xorSum (L1 ++ L2) = xorVec (xorSum L1) (xorSum L2) := by
  induction L1 with
  | nil => simp [xorSum, xorVec_zero_left]
  | cons a t ih =>
    simp only [List.cons_append, xorSum_cons, ih, xorVec_assoc]

private theorem foldl_xor_bool_init (init : Bool) (L : List (Fin n)) (f : Fin n → Bool) :
    L.foldl (fun acc i => xor acc (f i)) init =
      xor init (L.foldl (fun acc i => xor acc (f i)) false) := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init (f a)), ih (xor false (f a)), Bool.false_xor, Bool.xor_assoc]

theorem dotF2_xor_left {n : Nat} (u1 u2 v : Fin n → Bool) :
    dotF2 (xorVec u1 u2) v = xor (dotF2 u1 v) (dotF2 u2 v) := by
  unfold dotF2 xorVec
  have hgen : ∀ (L : List (Fin n)),
      L.foldl (fun acc i => xor acc (xor (u1 i) (u2 i) && v i)) false =
        xor (L.foldl (fun acc i => xor acc (u1 i && v i)) false)
            (L.foldl (fun acc i => xor acc (u2 i && v i)) false) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [foldl_xor_bool_init, foldl_xor_bool_init (xor false (u1 a && v a)),
          foldl_xor_bool_init (xor false (u2 a && v a)), ih]
      simp only [Bool.false_xor]
      cases u1 a <;> cases u2 a <;> cases v a <;>
        cases t.foldl (fun acc i => xor acc (u1 i && v i)) false <;>
        cases t.foldl (fun acc i => xor acc (u2 i && v i)) false <;> rfl
  exact hgen (List.finRange n)

theorem dotF2_xorSum_left {n : Nat} (L : List (Fin n → Bool)) (v : Fin n → Bool) :
    dotF2 (xorSum L) v = L.foldl (fun acc u => xor acc (dotF2 u v)) false := by
  induction L with
  | nil =>
    simp only [xorSum, List.foldl_nil]
    unfold dotF2 zeroVec
    have h0 : ∀ (K : List (Fin n)), K.foldl (fun acc i => xor acc (false && v i)) false = false := by
      intro K
      have hcongr : (fun (acc : Bool) (i : Fin n) => xor acc (false && v i)) = (fun acc _ => acc) := by
        funext acc i; simp
      rw [hcongr]
      induction K with
      | nil => rfl
      | cons _ _ ih_k => exact ih_k
    exact h0 (List.finRange n)
  | cons a t ih =>
    rw [xorSum_cons, dotF2_xor_left, ih]
    simp only [List.foldl_cons]
    have hfold : ∀ (init : Bool) (K : List (Fin n → Bool)),
        K.foldl (fun acc u => xor acc (dotF2 u v)) init =
          xor init (K.foldl (fun acc u => xor acc (dotF2 u v)) false) := by
      intro init K
      induction K generalizing init with
      | nil => simp
      | cons x xs ih_k =>
        simp only [List.foldl_cons]
        rw [ih_k (xor init (dotF2 x v)), ih_k (xor false (dotF2 x v)), Bool.false_xor, Bool.xor_assoc]
    rw [hfold (xor false (dotF2 a v)) t, Bool.false_xor]

theorem dotF2_comm {n : Nat} (u v : Fin n → Bool) : dotF2 u v = dotF2 v u := by
  unfold dotF2
  congr 1
  funext acc i
  rw [Bool.and_comm]

theorem dotF2_eq_interWeight_mod2 {n : Nat} (u v : Fin n → Bool) :
    dotF2 u v = decide (interWeight u v % 2 = 1) := by
  unfold dotF2 interWeight
  have hgen : ∀ (L : List (Fin n)),
      L.foldl (fun acc i => xor acc (u i && v i)) false =
        decide ((L.filter (fun i => u i && v i)).length % 2 = 1) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, List.filter_cons]
      rw [foldl_xor_bool_init, ih, Bool.false_xor]
      cases h_ua : (u a && v a)
      · simp
      · simp only [↓reduceIte, List.length_cons]
        by_cases hpar : (List.filter (fun i => u i && v i) t).length % 2 = 1
        · have hpar' : ((List.filter (fun i => u i && v i) t).length + 1) % 2 ≠ 1 := by omega
          simp [hpar, hpar']
        · have hpar' : ((List.filter (fun i => u i && v i) t).length + 1) % 2 = 1 := by omega
          simp [hpar, hpar']
  exact hgen (List.finRange n)

theorem dotF2_self_eq_weight_mod2 {n : Nat} (u : Fin n → Bool) :
    dotF2 u u = decide (hammingWeight u % 2 = 1) := by
  rw [dotF2_eq_interWeight_mod2]
  unfold interWeight hammingWeight
  have hcongr : (List.finRange n).filter (fun i => u i && u i) =
      (List.finRange n).filter (fun i => u i) := by
    congr 1; funext i; cases u i <;> rfl
  rw [hcongr]

/-- `F_2`-linear independence: no nonempty sublist sums to `0`. -/
def LinIndepF2 {n : Nat} (F : List (Fin n → Bool)) : Prop :=
  ∀ S : List (Fin n → Bool), S.Sublist F → xorSum S = zeroVec n → S = []

theorem linIndepF2_sublist {n : Nat} {F1 F2 : List (Fin n → Bool)}
    (hsub : F1.Sublist F2) (h : LinIndepF2 F2) : LinIndepF2 F1 :=
  fun S hS hsum => h S (hS.trans hsub) hsum

theorem linIndepF2_nodup {n : Nat} {F : List (Fin n → Bool)} (h : LinIndepF2 F) : F.Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (linIndepF2_sublist (List.Sublist.cons a (List.Sublist.refl t)) h)⟩
    intro ha
    have hsub : [a, a].Sublist (a :: t) := by
      apply List.Sublist.cons_cons
      exact List.singleton_sublist.mpr ha
    have hzero : xorSum [a, a] = zeroVec n := by
      rw [xorSum_cons, xorSum_cons]
      simp [xorSum, xorVec_zero_right, xorVec_self]
    have heq := h [a, a] hsub hzero
    cases heq

private def restrictVec {m : Nat} (v : Fin (m + 1) → Bool) : Fin m → Bool :=
  fun i => v i.castSucc

private theorem xorVec_restrict {m : Nat} (u v : Fin (m + 1) → Bool) :
    restrictVec (xorVec u v) = xorVec (restrictVec u) (restrictVec v) := rfl

private theorem xorSum_restrict {m : Nat} (S : List (Fin (m + 1) → Bool)) :
    xorSum (S.map restrictVec) = restrictVec (xorSum S) := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorSum_cons, ih, xorVec_restrict]

private theorem xorSum_map_xorVec {n : Nat} (p : Fin n → Bool) (L : List (Fin n → Bool)) :
    xorSum (L.map (fun v => xorVec v p)) =
      if L.length % 2 = 0 then xorSum L else xorVec (xorSum L) p := by
  induction L with
  | nil => simp [xorSum]
  | cons a t ih =>
    simp only [List.map_cons, xorSum_cons, ih, List.length_cons]
    by_cases hmod : t.length % 2 = 0
    · have hmod1 : (t.length + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, hmod1]
      rw [xorVec_assoc, xorVec_comm p (xorSum t), ← xorVec_assoc]
    · have hmod1 : (t.length + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, hmod1]
      rw [xorVec_assoc, xorVec_comm p (xorVec (xorSum t) p), xorVec_assoc,
          xorVec_self, xorVec_zero_right]

private theorem sublist_map_lift {α β : Type} {f : α → β} {L : List α} {S' : List β}
    (hS' : S'.Sublist (L.map f)) :
    ∃ S : List α, S.Sublist L ∧ S.map f = S' := by
  induction L generalizing S' with
  | nil =>
    simp at hS'
    subst hS'
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons a t ih =>
    simp only [List.map_cons] at hS'
    cases hS' with
    | cons _ h =>
      rcases ih h with ⟨S, hS, rfl⟩
      exact ⟨S, List.Sublist.cons a hS, rfl⟩
    | cons_cons _ h =>
      rcases ih h with ⟨S, hS, rfl⟩
      exact ⟨a :: S, List.Sublist.cons_cons a hS, rfl⟩

private theorem sublist_append_split {α : Type} {L1 L2 S : List α}
    (hS : S.Sublist (L1 ++ L2)) :
    ∃ S1 S2 : List α, S1.Sublist L1 ∧ S2.Sublist L2 ∧ S = S1 ++ S2 := by
  induction L1 generalizing S with
  | nil => exact ⟨[], S, List.Sublist.slnil, hS, rfl⟩
  | cons a t ih =>
    simp only [List.cons_append] at hS
    cases hS with
    | cons _ h =>
      rcases ih h with ⟨S1, S2, hS1, hS2, rfl⟩
      exact ⟨S1, S2, List.Sublist.cons a hS1, hS2, rfl⟩
    | cons_cons _ h =>
      rcases ih h with ⟨S1, S2, hS1, hS2, rfl⟩
      exact ⟨a :: S1, S2, List.Sublist.cons_cons a hS1, hS2, rfl⟩

/-- **Theorem 1 (`F_2` Linear Independence Dimension Bound)**:
    Any `F_2`-linearly independent list in `F_2^n` has length at most `n`. -/
theorem linIndepF2_card_le :
    ∀ (n : Nat) (F : List (Fin n → Bool)), LinIndepF2 F → F.length ≤ n
  | 0, F, h => by
    cases F with
    | nil => exact Nat.zero_le 0
    | cons v t =>
      exfalso
      have hsub : [v].Sublist (v :: t) := List.Sublist.cons_cons v (List.nil_sublist t)
      have hzero : xorSum [v] = zeroVec 0 := by funext i; exact Fin.elim0 i
      have := h [v] hsub hzero
      cases this
  | m + 1, F, h => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let F0 := F.filter (fun v => !v last)
    let F1 := F.filter (fun v => v last)
    have hpart : F0.length + F1.length = F.length := by
      clear h
      induction F with
      | nil => rfl
      | cons a t ih =>
        dsimp only [F0, F1] at ih ⊢
        simp only [List.filter_cons, List.length_cons]
        cases a last <;> simp <;> omega
    have hF0_last : ∀ v ∈ F0, v last = false := fun v hv => by
      have := (List.mem_filter.mp hv).2
      cases hv_last : v last <;> simp_all
    have hF1_last : ∀ v ∈ F1, v last = true := fun v hv =>
      of_decide_eq_true (by simpa using (List.mem_filter.mp hv).2)
    have hF0_sub : F0.Sublist F := List.filter_sublist
    have hl_sub : ∀ (L : List (Fin (m + 1) → Bool)) (p_pred : (Fin (m + 1) → Bool) → Bool)
        (S0 : List (Fin (m + 1) → Bool)) (S1 : List (Fin (m + 1) → Bool)),
        S0.Sublist (L.filter (fun v => !p_pred v)) → S1.Sublist (L.filter p_pred) →
        ∃ S : List (Fin (m + 1) → Bool), S.Sublist L ∧
          xorSum S = xorVec (xorSum S0) (xorSum S1) ∧ S.length = S0.length + S1.length := by
      intro L p_pred
      induction L with
      | nil =>
        intro S0 S1 hS0 hS1
        simp at hS0 hS1
        subst hS0; subst hS1
        exact ⟨[], List.Sublist.slnil, by simp [xorSum, xorVec_zero_left], rfl⟩
      | cons a t ih_l =>
        intro S0 S1 hS0 hS1
        simp only [List.filter_cons] at hS0 hS1
        by_cases ha : p_pred a = true
        · simp only [ha] at hS0 hS1
          cases hS1 with
          | cons _ hS1' =>
            rcases ih_l S0 S1 hS0 hS1' with ⟨S, hSL, hSsum, hSlen⟩
            exact ⟨S, List.Sublist.cons a hSL, hSsum, hSlen⟩
          | cons_cons _ hS1' =>
            rename_i S1'
            rcases ih_l S0 S1' hS0 hS1' with ⟨S, hSL, hSsum, hSlen⟩
            refine ⟨a :: S, List.Sublist.cons_cons a hSL, ?_, by simp [hSlen]; omega⟩
            rw [xorSum_cons, hSsum, xorSum_cons, ← xorVec_assoc, xorVec_comm a (xorSum S0), xorVec_assoc]
        · have ha_f : p_pred a = false := Bool.eq_false_iff.mpr ha
          simp only [ha_f, Bool.not_false] at hS0 hS1
          cases hS0 with
          | cons _ hS0' =>
            rcases ih_l S0 S1 hS0' hS1 with ⟨S, hSL, hSsum, hSlen⟩
            exact ⟨S, List.Sublist.cons a hSL, hSsum, hSlen⟩
          | cons_cons _ hS0' =>
            rename_i S0'
            rcases ih_l S0' S1 hS0' hS1 with ⟨S, hSL, hSsum, hSlen⟩
            refine ⟨a :: S, List.Sublist.cons_cons a hSL, ?_, by simp [hSlen]; omega⟩
            rw [xorSum_cons, hSsum, xorSum_cons, xorVec_assoc]
    cases hF1_eq : F1 with
    | nil =>
      let F' := F0.map restrictVec
      have hF'_ind : LinIndepF2 F' := by
        intro S' hS' hsum'
        rcases sublist_map_lift hS' with ⟨S, hS_F0, rfl⟩
        have hS_F : S.Sublist F := hS_F0.trans hF0_sub
        have hS_last : (xorSum S) last = false := by
          have hmem : ∀ v ∈ S, v last = false := fun v hv => hF0_last v (hS_F0.mem hv)
          clear hS' hsum' hS_F0 hS_F
          induction S with
          | nil => rfl
          | cons a t ih_s =>
            rw [xorSum_cons]
            change xor (a last) ((xorSum t) last) = false
            rw [hmem a (by simp), ih_s (fun v hv => hmem v (List.mem_cons_of_mem _ hv))]
            rfl
        have hS_zero : xorSum S = zeroVec (m + 1) := by
          funext i
          by_cases hi : i.val < m
          · have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hi_eq]
            have := congrFun hsum' ⟨i.val, hi⟩
            simpa [xorSum_restrict, restrictVec, zeroVec] using this
          · have hi_eq : i = last := Fin.ext (by dsimp only [last]; omega)
            rw [hi_eq, hS_last]; rfl
        have := h S hS_F hS_zero
        subst this; rfl
      have hlen' := linIndepF2_card_le m F' hF'_ind
      have hF'_len : F'.length = F0.length := by simp [F']
      have hF1_len : F1.length = 0 := by rw [hF1_eq]; rfl
      omega
    | cons p rest1 =>
      let rest1' := rest1.map (fun v => xorVec v p)
      let F' := (F0 ++ rest1').map restrictVec
      have hrest1'_last : ∀ v ∈ rest1', v last = false := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        have hw_last : w last = true := hF1_last w (by rw [hF1_eq]; exact List.mem_cons_of_mem _ hw)
        have hp_last : p last = true := hF1_last p (by rw [hF1_eq]; exact List.mem_cons_self)
        change xor (w last) (p last) = false
        rw [hw_last, hp_last]; rfl
      have hF'_ind : LinIndepF2 F' := by
        intro S' hS' hsum'
        rcases sublist_map_lift hS' with ⟨S, hS_app, rfl⟩
        rcases sublist_append_split hS_app with ⟨S0, S1', hS0_F0, hS1'_rest1', rfl⟩
        rcases sublist_map_lift hS1'_rest1' with ⟨S1, hS1_rest1, rfl⟩
        have hS_last : (xorSum (S0 ++ S1.map (fun v => xorVec v p))) last = false := by
          have hmem : ∀ v ∈ S0 ++ S1.map (fun v => xorVec v p), v last = false := by
            intro v hv
            rcases List.mem_append.mp hv with hv0 | hv1
            · exact hF0_last v (hS0_F0.mem hv0)
            · exact hrest1'_last v ((List.Sublist.map _ hS1_rest1).mem hv1)
          have hlast_gen : ∀ (L : List (Fin (m + 1) → Bool)), (∀ v ∈ L, v last = false) → (xorSum L) last = false := by
            intro L
            induction L with
            | nil => intro _; rfl
            | cons a t ih_s =>
              intro hL
              rw [xorSum_cons]
              change xor (a last) ((xorSum t) last) = false
              rw [hL a (by simp), ih_s (fun v hv => hL v (List.mem_cons_of_mem _ hv))]
              rfl
          exact hlast_gen _ hmem
        have hS_zero : xorSum (S0 ++ S1.map (fun v => xorVec v p)) = zeroVec (m + 1) := by
          funext i
          by_cases hi : i.val < m
          · have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hi_eq]
            have h1 := congrFun hsum' ⟨i.val, hi⟩
            rw [xorSum_restrict] at h1
            exact h1
          · have hi_eq : i = last := Fin.ext (by dsimp only [last]; omega)
            rw [hi_eq, hS_last]; rfl
        rw [xorSum_append, xorSum_map_xorVec] at hS_zero
        by_cases hpar : S1.length % 2 = 0
        · simp only [hpar, ↓reduceIte] at hS_zero
          have hS1_F1 : S1.Sublist F1 := by rw [hF1_eq]; exact List.Sublist.cons p hS1_rest1
          rcases hl_sub F (fun v => v last) S0 S1 hS0_F0 hS1_F1 with ⟨S_F, hSF, hSF_sum, hSF_len⟩
          have hzero_F : xorSum S_F = zeroVec (m + 1) := by rw [hSF_sum, hS_zero]
          have hSF_nil := h S_F hSF hzero_F
          have hS0_nil : S0 = [] := by
            cases S0 with
            | nil => rfl
            | cons _ _ => exfalso; rw [hSF_nil] at hSF_len; simp only [List.length_nil, List.length_cons] at hSF_len; omega
          have hS1_nil : S1 = [] := by
            cases S1 with
            | nil => rfl
            | cons _ _ => exfalso; rw [hSF_nil] at hSF_len; simp only [List.length_nil, List.length_cons] at hSF_len; omega
          subst hS0_nil; subst hS1_nil; rfl
        · simp only [hpar, ↓reduceIte] at hS_zero
          have hS1_F1 : (p :: S1).Sublist F1 := by rw [hF1_eq]; exact List.Sublist.cons_cons p hS1_rest1
          rcases hl_sub F (fun v => v last) S0 (p :: S1) hS0_F0 hS1_F1 with ⟨S_F, hSF, hSF_sum, hSF_len⟩
          have hzero_F : xorSum S_F = zeroVec (m + 1) := by
            rw [hSF_sum, xorSum_cons, xorVec_comm p (xorSum S1), ← xorVec_assoc]
            rw [xorVec_assoc]
            exact hS_zero
          have hSF_nil := h S_F hSF hzero_F
          rw [hSF_nil] at hSF_len
          simp at hSF_len
      have hlen' := linIndepF2_card_le m F' hF'_ind
      have hF'_len : F'.length = F0.length + rest1.length := by
        simp [F', rest1']
      have hF1_len : F1.length = rest1.length + 1 := by rw [hF1_eq]; rfl
      omega

/-! ## Part 2: Self-Orthogonal Subspace Bound, Oddtown & Eventown Theorems -/

def basisVec (n : Nat) (p : Fin n) : Fin n → Bool := fun i => decide (i = p)

theorem dotF2_basisVec {n : Nat} (p : Fin n) (v : Fin n → Bool) :
    dotF2 (basisVec n p) v = v p := by
  unfold dotF2 basisVec
  have hgen : ∀ (L : List (Fin n)), L.Nodup →
      L.foldl (fun acc i => xor acc (decide (i = p) && v i)) false =
        if p ∈ L then v p else false := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [foldl_xor_bool_init, ih hnd.2, Bool.false_xor]
      by_cases hap : a = p
      · subst hap
        simp [hnd.1]
      · have hne : decide (p = a) = false := decide_eq_false (Ne.symm hap)
        simp [hne, hap]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => allSublists t ++ (allSublists t).map (a :: ·)

private theorem allSublists_length {α : Type} (L : List α) :
    (allSublists L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [allSublists, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.pow_succ]; omega

private theorem sublist_mem_allSublists {α : Type} {S L : List α} (h : S.Sublist L) :
    S ∈ allSublists L := by
  induction h with
  | slnil => simp [allSublists]
  | cons a _ ih =>
    simp only [allSublists, List.mem_append]
    exact Or.inl ih
  | cons_cons a _ ih =>
    simp only [allSublists, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

private theorem card_le_pow_two_of_span {n : Nat} (F B : List (Fin n → Bool))
    (hF : F.Nodup) (hspan : ∀ v ∈ F, ∃ S : List (Fin n → Bool), S.Sublist B ∧ xorSum S = v) :
    F.length ≤ 2 ^ B.length := by
  classical
  have hsub : ∀ v ∈ F, v ∈ (allSublists B).map xorSum := by
    intro v hv
    rcases hspan v hv with ⟨S, hSB, rfl⟩
    exact List.mem_map.mpr ⟨S, sublist_mem_allSublists hSB, rfl⟩
  have hle := length_le_of_nodup_subset hF hsub
  rw [List.length_map, allSublists_length] at hle
  exact hle

private theorem sublist_insert_in_order {α : Type} :
    ∀ {F B : List α} {v : α}, F.Nodup → B.Sublist F → v ∈ F → v ∉ B →
      ∃ B' : List α, B'.Sublist F ∧ B'.length = B.length + 1 ∧
        ∀ {n : Nat} (f : α → (Fin n → Bool)),
          (∀ S' : List α, S'.Sublist B' → ∃ S0 : List α, S0.Sublist B ∧
            ((S'.length = S0.length ∧ xorSum (S'.map f) = xorSum (S0.map f)) ∨
             (S'.length = S0.length + 1 ∧ xorSum (S'.map f) = xorVec (f v) (xorSum (S0.map f)))))
  | [], _, _, _, _, hvF, _ => by cases hvF
  | a :: t, B, v, hF, hBF, hvF, hvB => by
    rw [List.nodup_cons] at hF
    cases hBF with
    | cons _ hBt =>
      by_cases hva : v = a
      · subst hva
        refine ⟨v :: B, List.Sublist.cons_cons v hBt, rfl, ?_⟩
        intro n f S' hS'
        cases hS' with
        | cons _ hS'B => exact ⟨S', hS'B, Or.inl ⟨rfl, rfl⟩⟩
        | cons_cons _ hS'B =>
          rename_i S0
          exact ⟨S0, hS'B, Or.inr ⟨rfl, by simp [xorSum_cons]⟩⟩
      · have hvt : v ∈ t := by
          simp only [List.mem_cons] at hvF
          rcases hvF with rfl | h
          · exact absurd rfl hva
          · exact h
        rcases sublist_insert_in_order hF.2 hBt hvt hvB with ⟨B', hB't, hlen', hlift'⟩
        refine ⟨B', List.Sublist.cons a hB't, hlen', ?_⟩
        intro n f S' hS'
        exact hlift' f S' hS'
    | cons_cons _ hBt =>
      rename_i B_t
      have hva : v ≠ a := fun h => hvB (h ▸ List.mem_cons_self)
      have hvt : v ∈ t := by
        simp only [List.mem_cons] at hvF
        rcases hvF with rfl | h
        · exact absurd rfl hva
        · exact h
      have hvBt : v ∉ B_t := fun h => hvB (List.mem_cons_of_mem _ h)
      rcases sublist_insert_in_order hF.2 hBt hvt hvBt with ⟨B', hB't, hlen', hlift'⟩
      refine ⟨a :: B', List.Sublist.cons_cons a hB't, by simp [hlen'], ?_⟩
      intro n f S' hS'
      cases hS' with
      | cons _ hS'B' =>
        rcases hlift' f S' hS'B' with ⟨S0, hS0, hcase⟩
        exact ⟨S0, List.Sublist.cons a hS0, hcase⟩
      | cons_cons _ hS'B' =>
        rename_i S0'
        rcases hlift' f S0' hS'B' with ⟨S0, hS0, hcase⟩
        refine ⟨a :: S0, List.Sublist.cons_cons a hS0, ?_⟩
        rcases hcase with ⟨h1l, h1s⟩ | ⟨h2l, h2s⟩
        · left; refine ⟨by simp [h1l], ?_⟩; simp only [List.map_cons, xorSum_cons, h1s]
        · right; refine ⟨by simp [h2l], ?_⟩
          simp only [List.map_cons, xorSum_cons, h2s]
          rw [← xorVec_assoc, xorVec_comm (f a) (f v), xorVec_assoc]

private theorem exists_maximal_basis {n : Nat} (F : List (Fin n → Bool)) (hF : F.Nodup) :
    ∃ B : List (Fin n → Bool), B.Sublist F ∧ LinIndepF2 B ∧
      ∀ v ∈ F, ∃ S : List (Fin n → Bool), S.Sublist B ∧ xorSum S = v := by
  classical
  have hmax : ∀ k : Nat, ∀ B : List (Fin n → Bool),
      B.Sublist F → LinIndepF2 B → F.length - B.length ≤ k →
      ∃ Bmax : List (Fin n → Bool), Bmax.Sublist F ∧ LinIndepF2 Bmax ∧
        ∀ v ∈ F, ∃ S : List (Fin n → Bool), S.Sublist Bmax ∧ xorSum S = v := by
    intro k
    induction k with
    | zero =>
      intro B hBF hBind hlen
      have hsub_len : B.length ≤ F.length := hBF.length_le
      have heq : B.length = F.length := by omega
      refine ⟨B, hBF, hBind, fun v hv => ?_⟩
      have hvB : v ∈ B := (FiniteFieldChar.nodup_subset_iff_equiv_of_length_eq (hBF.nodup hF) hF
        heq (fun x hx => hBF.mem hx) v).mpr hv
      exact ⟨[v], List.singleton_sublist.mpr hvB, by simp [xorSum, xorVec_zero_left]⟩
    | succ k' ih =>
      intro B hBF hBind hlen
      by_cases hfull : ∀ v ∈ F, ∃ S : List (Fin n → Bool), S.Sublist B ∧ xorSum S = v
      · exact ⟨B, hBF, hBind, hfull⟩
      · have hex : ∃ v ∈ F, ¬ ∃ S : List (Fin n → Bool), S.Sublist B ∧ xorSum S = v := by
          apply Classical.byContradiction
          intro hno
          apply hfull
          intro v hv
          apply Classical.byContradiction
          intro hno_v
          exact hno ⟨v, hv, hno_v⟩
        rcases hex with ⟨v, hvF, hv_nospan⟩
        have hvB : v ∉ B := fun h => hv_nospan ⟨[v], List.singleton_sublist.mpr h, by simp [xorSum, xorVec_zero_left]⟩
        rcases sublist_insert_in_order hF hBF hvF hvB with ⟨B', hB'F, hB'len, hlift⟩
        have hB'ind : LinIndepF2 B' := by
          intro S' hS' hsum'
          rcases hlift id S' hS' with ⟨S0, hS0B, hcase⟩
          simp only [List.map_id] at hcase
          rcases hcase with ⟨hl1, h1⟩ | ⟨hl2, h2⟩
          · have hS0_nil := hBind S0 hS0B (h1.symm.trans hsum')
            cases S' with
            | nil => rfl
            | cons _ _ => rw [hS0_nil] at hl1; simp at hl1
          · exfalso
            apply hv_nospan
            refine ⟨S0, hS0B, ?_⟩
            rw [hsum'] at h2
            have hvv := congrArg (xorVec · (xorSum S0)) h2
            simp only [xorVec_zero_left, xorVec_assoc, xorVec_self, xorVec_zero_right] at hvv
            simpa using hvv
        exact ih B' hB'F hB'ind (by omega)
  exact hmax F.length [] (List.nil_sublist F) (fun S hS _ => by cases hS; rfl) (by omega)

private def InSpan {n : Nat} (B : List (Fin n → Bool)) (u : Fin n → Bool) : Prop :=
  ∃ L : List (Fin n → Bool), (∀ x ∈ L, x ∈ B) ∧ xorSum L = u

private theorem inSpan_zero {n : Nat} (B : List (Fin n → Bool)) : InSpan B (zeroVec n) :=
  ⟨[], (fun _ h => by cases h), rfl⟩

private theorem inSpan_mem {n : Nat} {B : List (Fin n → Bool)} {u : Fin n → Bool} (hu : u ∈ B) :
    InSpan B u :=
  ⟨[u], fun x hx => by simp at hx; subst hx; exact hu, by simp [xorSum, xorVec_zero_left]⟩

private theorem inSpan_xor {n : Nat} {B : List (Fin n → Bool)} {u v : Fin n → Bool}
    (hu : InSpan B u) (hv : InSpan B v) : InSpan B (xorVec u v) := by
  rcases hu with ⟨L1, hL1, rfl⟩
  rcases hv with ⟨L2, hL2, rfl⟩
  refine ⟨L1 ++ L2, fun x hx => ?_, xorSum_append L1 L2⟩
  rcases List.mem_append.mp hx with h1 | h2
  · exact hL1 x h1
  · exact hL2 x h2

private theorem inSpan_mono {n : Nat} {B1 B2 : List (Fin n → Bool)} (hsub : ∀ x ∈ B1, x ∈ B2)
    {u : Fin n → Bool} (hu : InSpan B1 u) : InSpan B2 u := by
  rcases hu with ⟨L, hL, rfl⟩
  exact ⟨L, fun x hx => hsub x (hL x hx), rfl⟩

private theorem inSpan_imp_sublist {n : Nat} :
    ∀ (B L : List (Fin n → Bool)), (∀ x ∈ L, x ∈ B) →
      ∃ S : List (Fin n → Bool), S.Sublist B ∧ xorSum S = xorSum L
  | [], L, hL => by
    cases L with
    | nil => exact ⟨[], List.Sublist.slnil, rfl⟩
    | cons x _ => exfalso; exact (by cases hL x List.mem_cons_self)
  | b :: rest, L, hL => by
    classical
    let L_rest := L.filter (fun x => decide (x ≠ b))
    let cnt := (L.filter (fun x => decide (x = b))).length
    have hL_rest_sub : ∀ x ∈ L_rest, x ∈ rest := by
      intro x hx
      have hxL := (List.mem_filter.mp hx).1
      have hne : x ≠ b := of_decide_eq_true (List.mem_filter.mp hx).2
      have hxB := hL x hxL
      simp only [List.mem_cons] at hxB
      rcases hxB with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    have hsum_L : ∀ (K : List (Fin n → Bool)),
        xorSum K = if (K.filter (fun x => decide (x = b))).length % 2 = 0
                   then xorSum (K.filter (fun x => decide (x ≠ b)))
                   else xorVec b (xorSum (K.filter (fun x => decide (x ≠ b)))) := by
      intro K
      induction K with
      | nil => simp [xorSum]
      | cons a t ih =>
        simp only [List.filter_cons, xorSum_cons, ih]
        by_cases hab : a = b
        · subst hab
          have h1 : decide (a = a) = true := decide_eq_true rfl
          have h2 : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
          simp only [h2, ↓reduceIte, Bool.false_eq_true]
          by_cases hpar : (t.filter (fun x => decide (x = a))).length % 2 = 0
          · have hpar1 : ((t.filter (fun x => decide (x = a))).length + 1) % 2 ≠ 0 := by omega
            simp [hpar, hpar1]
          · have hpar1 : ((t.filter (fun x => decide (x = a))).length + 1) % 2 = 0 := by omega
            simp [hpar, hpar1, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
        · have h1 : decide (a = b) = false := decide_eq_false hab
          have h2 : decide (a ≠ b) = true := decide_eq_true hab
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, xorSum_cons]
          by_cases hpar : (t.filter (fun x => decide (x = b))).length % 2 = 0
          · simp only [hpar, ↓reduceIte]
          · simp only [hpar, ↓reduceIte]
            rw [← xorVec_assoc, xorVec_comm a b, xorVec_assoc]
    rcases inSpan_imp_sublist rest L_rest hL_rest_sub with ⟨S_r, hS_r, hsum_r⟩
    have hL_eq := hsum_L L
    by_cases hpar : cnt % 2 = 0
    · simp only [cnt] at hpar
      simp only [hpar, ↓reduceIte] at hL_eq
      exact ⟨S_r, List.Sublist.cons b hS_r, hsum_r.trans hL_eq.symm⟩
    · simp only [cnt] at hpar
      simp only [hpar, ↓reduceIte] at hL_eq
      exact ⟨b :: S_r, List.Sublist.cons_cons b hS_r, by rw [xorSum_cons, hsum_r, ← hL_eq]⟩

private theorem dotF2_inSpan {n : Nat} {B : List (Fin n → Bool)}
    (hortho : ∀ u ∈ B, ∀ v ∈ B, dotF2 u v = false)
    {u v : Fin n → Bool} (hu : InSpan B u) (hv : InSpan B v) : dotF2 u v = false := by
  rcases hu with ⟨L1, hL1, rfl⟩
  rcases hv with ⟨L2, hL2, rfl⟩
  have h1 : ∀ w ∈ B, dotF2 (xorSum L1) w = false := by
    intro w hw
    rw [dotF2_xorSum_left]
    have hgen : ∀ (K : List (Fin n → Bool)), (∀ x ∈ K, x ∈ B) →
        K.foldl (fun acc x => xor acc (dotF2 x w)) false = false := by
      intro K
      induction K with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hK
        rw [List.foldl_cons, hortho a (hK a List.mem_cons_self) w hw, Bool.xor_false]
        exact ih (fun x hx => hK x (List.mem_cons_of_mem _ hx))
    exact hgen L1 hL1
  rw [dotF2_comm, dotF2_xorSum_left]
  have hgen2 : ∀ (K : List (Fin n → Bool)), (∀ y ∈ K, y ∈ B) →
      K.foldl (fun acc y => xor acc (dotF2 y (xorSum L1))) false = false := by
    intro K
    induction K with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hK
      rw [List.foldl_cons, dotF2_comm a (xorSum L1), h1 a (hK a List.mem_cons_self), Bool.xor_false]
      exact ih (fun y hy => hK y (List.mem_cons_of_mem _ hy))
  exact hgen2 L2 hL2

private theorem row_reduce_basis {n : Nat} (B : List (Fin n → Bool)) (hB : LinIndepF2 B) :
    ∃ (B' : List (Fin n → Bool)) (P : List (Fin n)),
      B'.length = B.length ∧ P.length = B.length ∧
      (∀ u ∈ B', InSpan B u) ∧
      (∀ r s (hr : r < B'.length) (hs : s < P.length),
        (B'[r]'hr) (P[s]'hs) = decide (r = s)) := by
  induction B with
  | nil => exact ⟨[], [], rfl, rfl, (fun _ h => by cases h), (fun _ _ hr => by simp at hr)⟩
  | cons a rest ih =>
    have hrest : LinIndepF2 rest := linIndepF2_sublist (List.Sublist.cons a (List.Sublist.refl rest)) hB
    rcases ih hrest with ⟨B_r, P_r, hB_len, hP_len, hB_span, hB_piv⟩
    have helim : ∀ (k : Nat), k ≤ B_r.length →
        ∃ a' : Fin n → Bool,
          InSpan rest (xorVec a a') ∧
          ∀ s (hs : s < P_r.length), s < k → a' (P_r[s]'hs) = false := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨a, by rw [xorVec_self]; exact inSpan_zero rest, fun _ _ hs => by omega⟩
      | succ k' ih_k =>
        intro hk
        rcases ih_k (by omega) with ⟨a1, ha1_span, ha1_piv⟩
        have hk'_B : k' < B_r.length := by omega
        have hk'_P : k' < P_r.length := by omega
        by_cases ha1_k : a1 (P_r[k']'hk'_P) = true
        · let b_k := B_r[k']'hk'_B
          have hb_span : InSpan rest b_k := hB_span b_k (List.getElem_mem hk'_B)
          let a2 := xorVec a1 b_k
          have ha2_span : InSpan rest (xorVec a a2) := by
            have heq : xorVec a a2 = xorVec (xorVec a a1) b_k := by
              dsimp only [a2]; rw [xorVec_assoc]
            rw [heq]
            exact inSpan_xor ha1_span hb_span
          refine ⟨a2, ha2_span, fun s hs hsk => ?_⟩
          by_cases hsk' : s < k'
          · have hb_s : b_k (P_r[s]'hs) = false := by
              dsimp only [b_k]; rw [hB_piv k' s hk'_B hs]; exact decide_eq_false (by omega)
            change xor (a1 (P_r[s]'hs)) (b_k (P_r[s]'hs)) = false
            rw [ha1_piv s hs hsk', hb_s]; rfl
          · have hs_eq : s = k' := by omega
            subst hs_eq
            have hb_s : b_k (P_r[s]'hs) = true := by
              dsimp only [b_k]; rw [hB_piv s s hk'_B hs]; exact decide_eq_true rfl
            change xor (a1 (P_r[s]'hs)) (b_k (P_r[s]'hs)) = false
            rw [ha1_k, hb_s]; rfl
        · refine ⟨a1, ha1_span, fun s hs hsk => ?_⟩
          by_cases hsk' : s < k'
          · exact ha1_piv s hs hsk'
          · have hs_eq : s = k' := by omega
            subst hs_eq
            exact Bool.eq_false_iff.mpr ha1_k
    rcases helim B_r.length (Nat.le_refl _) with ⟨a', ha'_span, ha'_piv⟩
    have ha'_ne_zero : a' ≠ zeroVec n := by
      intro ha'0
      rw [ha'0, xorVec_zero_right] at ha'_span
      rcases ha'_span with ⟨L, hL, hsumL⟩
      rcases inSpan_imp_sublist rest L hL with ⟨S, hS_rest, hsumS⟩
      have hS_sub : (a :: S).Sublist (a :: rest) := List.Sublist.cons_cons a hS_rest
      have hS_zero : xorSum (a :: S) = zeroVec n := by
        rw [xorSum_cons, hsumS, hsumL, xorVec_self]
      have := hB (a :: S) hS_sub hS_zero
      cases this
    have hex_piv : ∃ p_new : Fin n, a' p_new = true := by
      apply Classical.byContradiction
      intro hno
      apply ha'_ne_zero
      funext i
      apply Bool.eq_false_iff.mpr
      intro hi
      exact hno ⟨i, hi⟩
    rcases hex_piv with ⟨p_new, hp_new⟩
    let B_r' := B_r.map (fun b => if b p_new then xorVec b a' else b)
    have ha'_inSpan : InSpan (a :: rest) a' := by
      have h1 : xorVec a (xorVec a a') = a' := by
        rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
      rw [← h1]
      exact inSpan_xor (inSpan_mem List.mem_cons_self)
        (inSpan_mono (fun x hx => List.mem_cons_of_mem _ hx) ha'_span)
    refine ⟨a' :: B_r', p_new :: P_r, by simp [B_r', hB_len], by simp [hP_len], ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ha'_inSpan
      · rcases List.mem_map.mp hu' with ⟨b, hb, rfl⟩
        have hb_in : InSpan (a :: rest) b :=
          inSpan_mono (fun x hx => List.mem_cons_of_mem _ hx) (hB_span b hb)
        split
        · exact inSpan_xor hb_in ha'_inSpan
        · exact hb_in
    · intro r s hr hs
      cases r with
      | zero =>
        cases s with
        | zero => simp [hp_new]
        | succ s' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hs'_P : s' < P_r.length := by simp at hs; omega
          rw [ha'_piv s' hs'_P (hB_len ▸ hP_len ▸ hs'_P)]
          rfl
      | succ r' =>
        have hr'_B : r' < B_r.length := by simp [B_r'] at hr; omega
        cases s with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [B_r']
          rw [List.getElem_map]
          by_cases hbp : (B_r[r']'hr'_B) p_new = true
          · simp only [hbp, ↓reduceIte]
            change xor ((B_r[r']'hr'_B) p_new) (a' p_new) = _
            rw [hbp, hp_new]; rfl
          · simp only [hbp, Bool.false_eq_true, ↓reduceIte]
            have hbp_f : (B_r[r']'hr'_B) p_new = false := Bool.eq_false_iff.mpr hbp
            simp
        | succ s' =>
          have hs'_P : s' < P_r.length := by simp at hs; omega
          simp only [List.getElem_cons_succ]
          dsimp only [B_r']
          rw [List.getElem_map]
          by_cases hbp : (B_r[r']'hr'_B) p_new = true
          · simp only [hbp, ↓reduceIte]
            change xor ((B_r[r']'hr'_B) (P_r[s']'hs'_P)) (a' (P_r[s']'hs'_P)) = _
            rw [ha'_piv s' hs'_P (hB_len ▸ hP_len ▸ hs'_P), Bool.xor_false, hB_piv r' s' hr'_B hs'_P]
            simp
          · simp only [hbp, Bool.false_eq_true, ↓reduceIte]
            rw [hB_piv r' s' hr'_B hs'_P]
            simp

private theorem nodup_of_pairwise_getElem {α : Type} :
    ∀ (L : List α), (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i]'hi ≠ L[j]'hj) →
      L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_pairwise_getElem t (fun i j hi hj hij =>
      h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega))⟩
    intro ha
    have hmem := List.mem_iff_getElem.mp ha
    rcases hmem with ⟨j, hj, hget⟩
    have hneq := h 0 (j + 1) (by simp) (by simp; omega) (by omega)
    exact hneq hget.symm

private theorem foldl_xor_unique_true {α : Type} (L : List α) (f : α → Bool) (x : α)
    (hL : L.Nodup) (hx : x ∈ L) (hfx : f x = true) (hother : ∀ y ∈ L, y ≠ x → f y = false) :
    L.foldl (fun acc y => xor acc (f y)) false = true := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.foldl_cons]
    have hfold : ∀ (init : Bool) (K : List α),
        K.foldl (fun acc y => xor acc (f y)) init =
          xor init (K.foldl (fun acc y => xor acc (f y)) false) := by
      intro init K
      induction K generalizing init with
      | nil => simp
      | cons b s ih_k =>
        simp only [List.foldl_cons]
        rw [ih_k (xor init (f b)), ih_k (xor false (f b)), Bool.false_xor, Bool.xor_assoc]
    rw [hfold, Bool.false_xor]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · have h0 : ∀ (K : List α), (∀ y ∈ K, f y = false) →
          K.foldl (fun acc y => xor acc (f y)) false = false := by
        intro K
        induction K with
        | nil => intro _; rfl
        | cons b s ih_k =>
          intro hK
          simp only [List.foldl_cons, hK b List.mem_cons_self, Bool.xor_false]
          exact ih_k (fun y hy => hK y (List.mem_cons_of_mem _ hy))
      rw [hfx, h0 t (fun y hy => hother y (List.mem_cons_of_mem _ hy) (fun heq => hL.1 (heq ▸ hy)))]
      rfl
    · have hfa : f a = false := hother a List.mem_cons_self (fun heq => hL.1 (heq ▸ hxt))
      rw [hfa, Bool.false_xor]
      exact ih hL.2 hxt (fun y hy hne => hother y (List.mem_cons_of_mem _ hy) hne)

/-- **Theorem 2 (Self-Orthogonal Subspace Bound in `F_2^n`)**:
    If `F` is a `Nodup` family of vectors in `F_2^n` with `dotF2 u v = false` for all `u, v ∈ F`
    (including `u = v`), then `F.length ≤ 2 ^ (n / 2)`. -/
theorem self_ortho_f2_card_le {n : Nat} (F : List (Fin n → Bool)) (hF : F.Nodup)
    (hortho : ∀ u ∈ F, ∀ v ∈ F, dotF2 u v = false) :
    F.length ≤ 2 ^ (n / 2) := by
  rcases exists_maximal_basis F hF with ⟨B, hBF, hBind, hspan⟩
  have hF_le := card_le_pow_two_of_span F B hF hspan
  have hB_ortho : ∀ u ∈ B, ∀ v ∈ B, dotF2 u v = false :=
    fun u hu v hv => hortho u (hBF.mem hu) v (hBF.mem hv)
  rcases row_reduce_basis B hBind with ⟨B', P, hB'_len, hP_len, hB'_span, hB'_piv⟩
  let D := P.map (basisVec n)
  have hP_nd : P.Nodup := by
    apply nodup_of_pairwise_getElem
    intro i j hi hj hij heq
    have hi_B : i < B'.length := by omega
    have h1 := hB'_piv i i hi_B hi
    have h2 := hB'_piv i j hi_B hj
    rw [heq] at h1
    rw [h1] at h2
    simp [hij] at h2
  have hB'_nd : B'.Nodup := by
    apply nodup_of_pairwise_getElem
    intro i j hi hj hij heq
    have hi_P : i < P.length := by omega
    have h1 := hB'_piv i i hi hi_P
    have h2 := hB'_piv j i hj hi_P
    rw [heq] at h1
    rw [h1] at h2
    simp at h2
    exact hij h2.symm
  have hD_nd : D.Nodup := by
    apply nodup_map_inj _ hP_nd
    intro p1 _ p2 _ h
    have h1 := congrFun h p1
    simp [basisVec] at h1
    exact h1
  have hBD_ind : LinIndepF2 (B' ++ D) := by
    intro S hS hsum
    rcases sublist_append_split hS with ⟨SB, SD, hSB, hSD, rfl⟩
    have hSD_nil : SD = [] := by
      cases hSD_eq : SD with
      | nil => rfl
      | cons d rest_d =>
        exfalso
        have hd_mem : d ∈ D := hSD.mem (by rw [hSD_eq]; exact List.mem_cons_self)
        rcases List.mem_map.mp hd_mem with ⟨p_t, hp_t_mem, rfl⟩
        rcases List.mem_iff_getElem.mp hp_t_mem with ⟨t, ht_P, rfl⟩
        have ht_B : t < B'.length := by omega
        let bt := B'[t]'ht_B
        have hdot_zero : dotF2 (xorSum (SB ++ SD)) bt = false := by
          rw [hsum]
          unfold dotF2 zeroVec
          have h0 : ∀ (K : List (Fin n)), K.foldl (fun acc i => xor acc (false && bt i)) false = false := by
            intro K
            have hcongr : (fun (acc : Bool) (i : Fin n) => xor acc (false && bt i)) = (fun acc _ => acc) := by
              funext acc i; simp
            rw [hcongr]
            induction K with
            | nil => rfl
            | cons _ _ ih_k => exact ih_k
          exact h0 (List.finRange n)
        rw [xorSum_append, dotF2_xor_left] at hdot_zero
        have hdot_SB : dotF2 (xorSum SB) bt = false := by
          have hSB_span_gen : ∀ (L : List (Fin n → Bool)), (∀ u ∈ L, InSpan B u) → InSpan B (xorSum L) := by
            intro L hL
            induction L with
            | nil => exact inSpan_zero B
            | cons u su ih_sb =>
              rw [xorSum_cons]
              exact inSpan_xor (hL u List.mem_cons_self) (ih_sb (fun w hw => hL w (List.mem_cons_of_mem _ hw)))
          have hSB_span : InSpan B (xorSum SB) := hSB_span_gen SB (fun u hu => hB'_span u (hSB.mem hu))
          exact dotF2_inSpan hB_ortho hSB_span (hB'_span bt (List.getElem_mem ht_B))
        have hdot_SD : dotF2 (xorSum SD) bt = true := by
          rw [dotF2_xorSum_left]
          apply foldl_xor_unique_true SD (fun d => dotF2 d bt) (basisVec n (P[t]'ht_P))
          · exact hSD.nodup hD_nd
          · rw [hSD_eq]; exact List.mem_cons_self
          · rw [dotF2_basisVec]; dsimp only [bt]; rw [hB'_piv t t ht_B ht_P]; simp
          · intro y hy hne
            rcases List.mem_map.mp (hSD.mem hy) with ⟨p_s, hp_s, rfl⟩
            rcases List.mem_iff_getElem.mp hp_s with ⟨s, hs_P, rfl⟩
            have hst : t ≠ s := fun heq => hne (by subst heq; rfl)
            rw [dotF2_basisVec]; dsimp only [bt]; rw [hB'_piv t s ht_B hs_P]
            exact decide_eq_false hst
        rw [hdot_SB, hdot_SD] at hdot_zero
        cases hdot_zero
    subst hSD_nil
    simp only [List.append_nil] at hsum
    have hSB_nil : SB = [] := by
      cases hSB_eq : SB with
      | nil => rfl
      | cons b rest_b =>
        exfalso
        have hb_mem : b ∈ B' := hSB.mem (by rw [hSB_eq]; exact List.mem_cons_self)
        rcases List.mem_iff_getElem.mp hb_mem with ⟨r, hr_B, rfl⟩
        have hr_P : r < P.length := by omega
        let pr := P[r]'hr_P
        have hdot_zero : dotF2 (basisVec n pr) (xorSum SB) = false := by
          rw [hsum]
          unfold dotF2 zeroVec
          have h0 : ∀ (K : List (Fin n)), K.foldl (fun acc i => xor acc (basisVec n pr i && false)) false = false := by
            intro K
            have hcongr : (fun (acc : Bool) (i : Fin n) => xor acc (basisVec n pr i && false)) = (fun acc _ => acc) := by
              funext acc i; simp
            rw [hcongr]
            induction K with
            | nil => rfl
            | cons _ _ ih_k => exact ih_k
          exact h0 (List.finRange n)
        rw [dotF2_comm, dotF2_xorSum_left] at hdot_zero
        have hdot_true : SB.foldl (fun acc u => xor acc (dotF2 u (basisVec n pr))) false = true := by
          apply foldl_xor_unique_true SB (fun u => dotF2 u (basisVec n pr)) (B'[r]'hr_B)
          · exact hSB.nodup hB'_nd
          · rw [hSB_eq]; exact List.mem_cons_self
          · rw [dotF2_comm, dotF2_basisVec]; dsimp only [pr]; rw [hB'_piv r r hr_B hr_P]; simp
          · intro y hy hne
            rcases List.mem_iff_getElem.mp (hSB.mem hy) with ⟨s, hs_B, rfl⟩
            have hsr : s ≠ r := fun heq => hne (by subst heq; rfl)
            rw [dotF2_comm, dotF2_basisVec]; dsimp only [pr]; rw [hB'_piv s r hs_B hr_P]
            exact decide_eq_false hsr
        rw [hdot_true] at hdot_zero
        cases hdot_zero
    subst hSB_nil
    rfl
  have hlen_le := linIndepF2_card_le n (B' ++ D) hBD_ind
  simp only [List.length_append, D, List.length_map, hB'_len, hP_len] at hlen_le
  have hB_half : B.length ≤ n / 2 := by omega
  exact Nat.le_trans hF_le (Nat.pow_le_pow_right (by decide) hB_half)

/-- **Theorem 3 (Berlekamp's Oddtown Theorem, 1969)**:
    Every `Nodup` family of subsets of `[n]` of odd size with even pairwise intersections
    has cardinality at most `n`. -/
theorem oddtown_bound {n : Nat} (F : List (Fin n → Bool)) (hF : F.Nodup)
    (hodd : ∀ A ∈ F, hammingWeight A % 2 = 1)
    (heven_inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → interWeight A B % 2 = 0) :
    F.length ≤ n := by
  apply linIndepF2_card_le n F
  intro S hS hsum
  cases hS_eq : S with
  | nil => rfl
  | cons a t =>
    exfalso
    have ha_F : a ∈ F := hS.mem (by rw [hS_eq]; exact List.mem_cons_self)
    have hdot_zero : dotF2 (xorSum S) a = false := by
      rw [hsum]
      unfold dotF2 zeroVec
      have h0 : ∀ (K : List (Fin n)), K.foldl (fun acc i => xor acc (false && a i)) false = false := by
        intro K
        have hcongr : (fun (acc : Bool) (i : Fin n) => xor acc (false && a i)) = (fun acc _ => acc) := by
          funext acc i; simp
        rw [hcongr]
        induction K with
        | nil => rfl
        | cons _ _ ih_k => exact ih_k
      exact h0 (List.finRange n)
    rw [dotF2_xorSum_left] at hdot_zero
    have hdot_true : S.foldl (fun acc u => xor acc (dotF2 u a)) false = true := by
      apply foldl_xor_unique_true S (fun u => dotF2 u a) a (hS.nodup hF)
      · rw [hS_eq]; exact List.mem_cons_self
      · rw [dotF2_self_eq_weight_mod2, hodd a ha_F]; rfl
      · intro y hy hne
        rw [dotF2_eq_interWeight_mod2, heven_inter y (hS.mem hy) a ha_F hne]; rfl
    rw [hdot_true] at hdot_zero
    cases hdot_zero

/-- Explicit Oddtown sharpness: `n` singletons achieve `n`. -/
theorem oddtown_sharp (n : Nat) :
    ∃ F : List (Fin n → Bool), F.Nodup ∧ F.length = n ∧
      (∀ A ∈ F, hammingWeight A % 2 = 1) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → interWeight A B % 2 = 0) := by
  let F := (List.finRange n).map (basisVec n)
  refine ⟨F, ?_, by simp [F], ?_, ?_⟩
  · apply nodup_map_inj _ (List.nodup_finRange n)
    intro i _ j _ h
    have h1 := congrFun h i
    simp [basisVec] at h1
    exact h1
  · intro A hA
    rcases List.mem_map.mp hA with ⟨p, _, rfl⟩
    have h1 : dotF2 (basisVec n p) (basisVec n p) = true := by
      rw [dotF2_basisVec]; simp [basisVec]
    rw [dotF2_self_eq_weight_mod2] at h1
    exact of_decide_eq_true h1
  · intro A hA B hB hne
    rcases List.mem_map.mp hA with ⟨p, _, rfl⟩
    rcases List.mem_map.mp hB with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h => hne (by subst h; rfl)
    have h0 : dotF2 (basisVec n p) (basisVec n q) = false := by
      rw [dotF2_basisVec]; simp [basisVec, hpq]
    rw [dotF2_eq_interWeight_mod2] at h0
    have hmod := of_decide_eq_false h0
    have hlt : interWeight (basisVec n p) (basisVec n q) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

/-- **Theorem 4 (Berlekamp's Eventown Theorem, 1969)**:
    Every `Nodup` family of subsets of `[n]` of even size with even pairwise intersections
    has cardinality at most `2 ^ (n / 2)`. -/
theorem eventown_bound {n : Nat} (F : List (Fin n → Bool)) (hF : F.Nodup)
    (heven : ∀ A ∈ F, hammingWeight A % 2 = 0)
    (heven_inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → interWeight A B % 2 = 0) :
    F.length ≤ 2 ^ (n / 2) := by
  apply self_ortho_f2_card_le F hF
  intro u hu v hv
  by_cases huv : u = v
  · subst huv
    rw [dotF2_self_eq_weight_mod2, heven u hu]; rfl
  · rw [dotF2_eq_interWeight_mod2, heven_inter u hu v hv huv]; rfl

private def pairBlockVec (n : Nat) (mask : List Bool) : Fin n → Bool :=
  fun i => mask.getD (i.val / 2) false && decide (i.val / 2 * 2 + 1 < n)

private def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

private theorem allBoolLists_length (k : Nat) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [allBoolLists, ih, Nat.pow_succ]; omega

private theorem allBoolLists_nodup (k : Nat) : (allBoolLists k).Nodup := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k' ih =>
    simp only [allBoolLists]
    apply List.nodup_append.mpr
    refine ⟨nodup_map_inj _ ih (fun a _ b _ h => by injection h),
            nodup_map_inj _ ih (fun a _ b _ h => by injection h), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    cases heq

private theorem allBoolLists_mem_length (k : Nat) : ∀ m ∈ allBoolLists k, m.length = k := by
  induction k with
  | zero => intro m hm; simp [allBoolLists] at hm; subst hm; rfl
  | succ k' ih =>
    intro m hm
    simp only [allBoolLists, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> simp [ih a ha]

/-- Explicit Eventown sharpness: paired-block family achieves `2 ^ (n / 2)`. -/
theorem eventown_sharp (n : Nat) :
    ∃ F : List (Fin n → Bool), F.Nodup ∧ F.length = 2 ^ (n / 2) ∧
      (∀ A ∈ F, hammingWeight A % 2 = 0) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → interWeight A B % 2 = 0) := by
  let k := n / 2
  let masks := allBoolLists k
  let F := masks.map (pairBlockVec n)
  have hpair_count : ∀ (f : Fin n → Bool),
      (∀ j (hj0 : 2 * j < n) (hj1 : 2 * j + 1 < n), f ⟨2 * j, hj0⟩ = f ⟨2 * j + 1, hj1⟩) →
      (∀ (hk : 2 * k < n), f ⟨2 * k, hk⟩ = false) →
      ((List.finRange n).filter (fun i => f i)).length % 2 = 0 := by
    intro f hpair hlast
    have hgen : ∀ (m : Nat), 2 * m ≤ n →
        ((List.range (2 * m)).filter (fun idx =>
          if h : idx < n then f ⟨idx, h⟩ else false)).length % 2 = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih_m =>
        intro hm'
        have ih' := ih_m (by omega)
        have h2m : 2 * (m' + 1) = 2 * m' + 1 + 1 := by omega
        rw [h2m, List.range_succ, List.range_succ, List.filter_append, List.filter_append]
        simp only [List.length_append]
        have h0 : 2 * m' < n := by omega
        have h1 : 2 * m' + 1 < n := by omega
        have heq := hpair m' h0 h1
        simp only [List.filter_cons, List.filter_nil, h0, h1, ↓reduceDIte]
        cases hf0 : f ⟨2 * m', h0⟩ <;> rw [hf0] at heq <;> simp [← heq] <;> omega
    have h2k_le : 2 * k ≤ n := by dsimp only [k]; have := Nat.div_add_mod n 2; omega
    have hlen_eq : ((List.finRange n).filter (fun i => f i)).length =
        ((List.range n).filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length := by
      have hfin : List.finRange n = (List.range n).pmap (fun idx h => ⟨idx, h⟩) (fun _ h => List.mem_range.mp h) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      clear hpair hlast
      have hgen_r : ∀ (L : List Nat) (hL : ∀ x ∈ L, x < n),
          ((L.pmap (fun idx h => (⟨idx, h⟩ : Fin n)) hL).filter (fun i => f i)).length =
          (L.filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons a t ih_r =>
          intro hL
          have ha : a < n := hL a List.mem_cons_self
          simp only [List.pmap, List.filter_cons, ha, ↓reduceDIte]
          cases f ⟨a, ha⟩ <;> simp [ih_r (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
      rw [hfin, hgen_r]
    rw [hlen_eq]
    by_cases hn_even : 2 * k = n
    · have hlen_r : ((List.range n).filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length =
          ((List.range (2 * k)).filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length := by
        rw [hn_even]
      rw [hlen_r]
      exact hgen k h2k_le
    · have hn_odd : n = 2 * k + 1 := by dsimp only [k]; have := Nat.div_add_mod n 2; omega
      have hlen_r : ((List.range n).filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length =
          ((List.range (2 * k + 1)).filter (fun idx => if h : idx < n then f ⟨idx, h⟩ else false)).length := by
        congr 3
      rw [hlen_r, List.range_succ, List.filter_append]
      simp only [List.length_append, List.filter_cons, List.filter_nil]
      have hlt : 2 * k < n := by omega
      simp only [hlt, ↓reduceDIte, hlast hlt]
      simpa [hn_odd] using hgen k h2k_le
  refine ⟨F, ?_, by simp [F, masks, allBoolLists_length, k], ?_, ?_⟩
  · apply nodup_map_inj _ (allBoolLists_nodup k)
    intro m1 hm1 m2 hm2 heq
    have hl1 := allBoolLists_mem_length k m1 hm1
    have hl2 := allBoolLists_mem_length k m2 hm2
    apply List.ext_getElem
    · omega
    · intro j hj1 hj2
      have h2j1 : 2 * j + 1 < n := by dsimp only [k] at hl1; omega
      have h2j0 : 2 * j < n := by omega
      have hfun := congrFun heq ⟨2 * j, h2j0⟩
      simp only [pairBlockVec] at hfun
      have hdiv : (2 * j) / 2 = j := by omega
      have hlt_blk : j * 2 + 1 < n := by omega
      simp only [hdiv, decide_eq_true hlt_blk, Bool.and_true] at hfun
      simpa [List.getD_eq_getElem?_getD, m1.getElem?_eq_getElem hj1, m2.getElem?_eq_getElem hj2] using hfun
  · intro A hA
    rcases List.mem_map.mp hA with ⟨m, _, rfl⟩
    apply hpair_count
    · intro j hj0 hj1
      simp only [pairBlockVec]
      have hd0 : (2 * j) / 2 = j := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      simp [hd0, hd1]
    · intro hlt
      simp only [pairBlockVec]
      have hd : (2 * k) / 2 = k := by omega
      have hnot : ¬ (k * 2 + 1 < n) := by dsimp only [k]; omega
      simp [hd, decide_eq_false hnot]
  · intro A hA B hB _
    rcases List.mem_map.mp hA with ⟨m1, _, rfl⟩
    rcases List.mem_map.mp hB with ⟨m2, _, rfl⟩
    unfold interWeight
    apply hpair_count (fun i => pairBlockVec n m1 i && pairBlockVec n m2 i)
    · intro j hj0 hj1
      simp only [pairBlockVec]
      have hd0 : (2 * j) / 2 = j := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      simp [hd0, hd1]
    · intro hlt
      simp only [pairBlockVec]
      have hd : (2 * k) / 2 = k := by omega
      have hnot : ¬ (k * 2 + 1 < n) := by dsimp only [k]; omega
      simp [hd, decide_eq_false hnot]

/-! ## Part 3: Non-Uniform Fisher's Inequality (Majumdar 1953 / Babai–Frankl) -/

private def restrictIntVec {m : Nat} (v : Fin (m + 1) → Int) : Fin m → Int :=
  fun i => v i.castSucc

private def dotZipInt (c v : List Int) : Int :=
  sumList (List.zipWith (· * ·) c v)

private theorem dotZipInt_append (c1 c2 v1 v2 : List Int) (h1 : c1.length = v1.length) :
    dotZipInt (c1 ++ c2) (v1 ++ v2) = dotZipInt c1 v1 + dotZipInt c2 v2 := by
  unfold dotZipInt
  rw [List.zipWith_append h1, sumList_append]

private theorem dotZipInt_map_mul (a : Int) (c v : List Int) :
    dotZipInt (c.map (a * ·)) v = a * dotZipInt c v := by
  unfold dotZipInt
  induction c generalizing v with
  | nil => simp
  | cons x xs ih =>
    cases v with
    | nil => change 0 = a * 0; simp
    | cons y ys =>
      simp only [List.map_cons, List.zipWith_cons_cons, sumList, ih ys, Int.mul_add, Int.mul_assoc]

private theorem dotZipInt_sub (c v w : List Int) (a : Int) (hv : v.length = w.length) :
    dotZipInt c (List.zipWith (fun x y => a * x - y) v w) = a * dotZipInt c v - dotZipInt c w := by
  unfold dotZipInt
  induction c generalizing v w with
  | nil => simp
  | cons ci cs ih =>
    cases v with
    | nil =>
      cases w with
      | nil => simp
      | cons _ _ => simp at hv
    | cons vi vs =>
      cases w with
      | nil => simp only [List.length_cons, List.length_nil] at hv; omega
      | cons wi ws =>
        simp only [List.zipWith_cons_cons, sumList]
        have hmul : ci * (a * vi) = a * (ci * vi) := by
          rw [← Int.mul_assoc, Int.mul_comm ci a, Int.mul_assoc]
        rw [ih vs ws (by simp at hv; omega), Int.mul_sub, hmul, Int.mul_add]
        omega

private theorem dotZipInt_replicate_zero (c : List Int) (k : Nat) :
    dotZipInt c (List.replicate k 0) = 0 := by
  unfold dotZipInt
  induction c generalizing k with
  | nil => simp
  | cons ci cs ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [List.replicate, List.zipWith_cons_cons, sumList, Int.mul_zero, Int.zero_add, ih k']

private theorem dotZipInt_map_mul_right (c v : List Int) (b : Int) :
    dotZipInt c (v.map (· * b)) = dotZipInt c v * b := by
  unfold dotZipInt
  induction c generalizing v with
  | nil => simp
  | cons ci cs ih =>
    cases v with
    | nil => change 0 = 0 * b; simp
    | cons y ys =>
      simp only [List.map_cons, List.zipWith_cons_cons, sumList, ih ys, Int.add_mul, Int.mul_assoc]

private theorem split_nonzero_at {m : Nat} (last : Fin (m + 1)) :
    ∀ (V : List (Fin (m + 1) → Int)),
      (∀ v ∈ V, v last = 0) ∨
      ∃ L1 p L2, V = L1 ++ p :: L2 ∧ p last ≠ 0
  | [] => Or.inl (fun _ h => by cases h)
  | v :: t => by
    by_cases hv : v last = 0
    · rcases split_nonzero_at last t with ht0 | ⟨L1, p, L2, rfl, hp⟩
      · left
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hwt
        · exact hv
        · exact ht0 w hwt
      · right
        exact ⟨v :: L1, p, L2, rfl, hp⟩
    · right
      exact ⟨[], v, t, rfl, hv⟩

/-- **Theorem 5 (Fraction-Free Integer Gaussian Elimination)**:
    Any `m` vectors in `ℤ^n` with `m > n` admit a nontrivial integer linear dependence. -/
theorem linIndepInt_card_le :
    ∀ (n : Nat) (V : List (Fin n → Int)), n < V.length →
      ∃ c : List Int, c.length = V.length ∧ (∃ x ∈ c, x ≠ 0) ∧
        ∀ j : Fin n, dotZipInt c (V.map (· j)) = 0
  | 0, V, hV => by
    cases V with
    | nil => simp at hV
    | cons _ t =>
      refine ⟨1 :: List.replicate t.length 0, by simp, ⟨1, List.mem_cons_self, by decide⟩,
        fun j => Fin.elim0 j⟩
  | m + 1, V, hV => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    rcases split_nonzero_at last V with hall0 | ⟨L1, p, L2, rfl, hp⟩
    · have hV' : m < (V.map restrictIntVec).length := by simp; omega
      rcases linIndepInt_card_le m (V.map restrictIntVec) hV' with ⟨c, hclen, hcnz, hczero⟩
      refine ⟨c, by simpa using hclen, hcnz, fun j => ?_⟩
      by_cases hj : j.val < m
      · have hj_eq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hj_eq]
        have h1 := hczero ⟨j.val, hj⟩
        simpa [List.map_map, restrictIntVec, Function.comp_def] using h1
      · have hj_eq : j = last := Fin.ext (by dsimp only [last]; omega)
        rw [hj_eq]
        have hmap0 : V.map (· last) = List.replicate V.length 0 := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate]
            exact hall0 _ (List.getElem_mem (by simp at hi1; exact hi1))
        rw [hmap0]
        exact dotZipInt_replicate_zero c V.length
    · let a := p last
      let rest := L1 ++ L2
      let W := rest.map (fun v => fun i => a * v i - v last * p i)
      have hW_len : m < (W.map restrictIntVec).length := by
        simp [W, rest] at hV ⊢; omega
      rcases linIndepInt_card_le m (W.map restrictIntVec) hW_len with ⟨d, hdlen, hdnz, hdzero⟩
      have hdlen_rest : d.length = rest.length := by simpa [W] using hdlen
      let d1 := d.take L1.length
      let d2 := d.drop L1.length
      have hd1_len : d1.length = L1.length := by simp [d1, hdlen_rest, rest]
      have hd2_len : d2.length = L2.length := by simp [d2, hdlen_rest, rest]
      have hd_eq : d = d1 ++ d2 := (List.take_append_drop L1.length d).symm
      let cp : Int := -(dotZipInt d (rest.map (· last)))
      let c := d1.map (a * ·) ++ [cp] ++ d2.map (a * ·)
      refine ⟨c, ?_, ?_, ?_⟩
      · simp [c, hd1_len, hd2_len]
      · rcases hdnz with ⟨dx, hdx, hdx0⟩
        rw [hd_eq, List.mem_append] at hdx
        rcases hdx with hx1 | hx2
        · refine ⟨a * dx, ?_, Int.mul_ne_zero hp hdx0⟩
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨dx, hx1, rfl⟩))
        · refine ⟨a * dx, ?_, Int.mul_ne_zero hp hdx0⟩
          exact List.mem_append_right _ (List.mem_map.mpr ⟨dx, hx2, rfl⟩)
      · intro j
        have hsplit_c : c = d1.map (a * ·) ++ (cp :: d2.map (a * ·)) := by
          simp [c, List.append_assoc]
        have hsplit_V : (L1 ++ p :: L2).map (· j) = L1.map (· j) ++ (p j :: L2.map (· j)) := by
          simp [List.map_append]
        rw [hsplit_c, hsplit_V, dotZipInt_append _ _ _ _ (by simp [hd1_len])]
        unfold dotZipInt
        simp only [List.zipWith_cons_cons, sumList]
        change dotZipInt (d1.map (a * ·)) (L1.map (· j)) +
            (cp * p j + dotZipInt (d2.map (a * ·)) (L2.map (· j))) = 0
        rw [dotZipInt_map_mul, dotZipInt_map_mul]
        have hrest_sum : a * dotZipInt d1 (L1.map (· j)) + a * dotZipInt d2 (L2.map (· j)) =
            a * dotZipInt d (rest.map (· j)) := by
          rw [← Int.mul_add, hd_eq]
          dsimp only [rest]
          rw [List.map_append, dotZipInt_append _ _ _ _ (by simpa using hd1_len)]
        have hW_j : dotZipInt d (W.map (· j)) = 0 := by
          by_cases hj : j.val < m
          · have hj_eq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
            rw [hj_eq]
            have h1 := hdzero ⟨j.val, hj⟩
            simpa [List.map_map, restrictIntVec, Function.comp_def] using h1
          · have hj_eq : j = last := Fin.ext (by dsimp only [last]; omega)
            rw [hj_eq]
            have hW_last : W.map (· last) = List.replicate W.length 0 := by
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp only [List.getElem_map, List.getElem_replicate, W]
                dsimp only [a]
                rw [Int.mul_comm (p last)]
                exact Int.sub_self _
            rw [hW_last]
            exact dotZipInt_replicate_zero d W.length
        have hW_expand : dotZipInt d (W.map (· j)) =
            a * dotZipInt d (rest.map (· j)) - dotZipInt d (rest.map (· last)) * p j := by
          have hzip_eq : W.map (· j) =
              List.zipWith (fun x y => a * x - y) (rest.map (· j)) (List.map (· * p j) (rest.map (· last))) := by
            apply List.ext_getElem
            · simp [W]
            · intro i hi1 hi2
              simp [W]
          rw [hzip_eq, dotZipInt_sub _ _ _ a (by simp), dotZipInt_map_mul_right]
        rw [hW_expand] at hW_j
        dsimp only [cp]
        rw [Int.neg_mul]
        omega

private theorem sumList_map_add_int {α : Type} (L : List α) (f g : α → Int) :
    sumList (L.map (fun x => f x + g x)) = sumList (L.map f) + sumList (L.map g) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, sumList, ih]; omega

private theorem sumList_map_mul_int {α : Type} (L : List α) (a : Int) (f : α → Int) :
    sumList (L.map (fun x => a * f x)) = a * sumList (L.map f) := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, sumList, ih, Int.mul_add]

private theorem sumList_prod_expand {α β : Type} (L1 : List α) (L2 : List β) (f : α → Int) (g : β → Int) :
    sumList (L1.map f) * sumList (L2.map g) =
      sumList (L1.map (fun i => sumList (L2.map (fun j => f i * g j)))) := by
  induction L1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, sumList, Int.add_mul, ih, sumList_map_mul_int]

private theorem sumList_ite_eq_single_fin {m : Nat} (i : Fin m) (val : Int) :
    sumList ((List.finRange m).map (fun j => if i = j then val else 0)) = val := by
  have hgen : ∀ (L : List (Fin m)), L.Nodup → i ∈ L →
      sumList (L.map (fun j => if i = j then val else 0)) = val := by
    intro L
    induction L with
    | nil => intro _ hi; cases hi
    | cons a t ih =>
      intro hnd hi
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, sumList, List.mem_cons] at hi ⊢
      rcases hi with rfl | hit
      · have h0 : ∀ (K : List (Fin m)), i ∉ K →
            sumList (K.map (fun j => if i = j then val else 0)) = 0 := by
          intro K
          induction K with
          | nil => intro _; rfl
          | cons b s ih_k =>
            intro hb
            have hne : i ≠ b := fun h => hb (h ▸ List.mem_cons_self)
            simp only [List.map_cons, sumList, hne, ↓reduceIte, Int.zero_add]
            exact ih_k (fun h => hb (List.mem_cons_of_mem _ h))
        simp only [↓reduceIte, h0 t hnd.1, Int.add_zero]
      · have hne : i ≠ a := fun h => hnd.1 (h ▸ hit)
        simp only [hne, ↓reduceIte, Int.zero_add]
        exact ih hnd.2 hit
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)

private theorem sumList_zipWith_finRange {n : Nat} (c : List Int) (V : List (Fin n → Int))
    (hc : c.length = V.length) (k : Fin n) :
    sumList (List.zipWith (· * ·) c (V.map (· k))) =
      sumList ((List.finRange V.length).map (fun i =>
        c.getD i.val 0 * (V.getD i.val (fun _ => 0)) k)) := by
  have hgen : ∀ (m : Nat) (c' : List Int) (V' : List (Fin n → Int)),
      c'.length = m → V'.length = m →
      sumList (List.zipWith (· * ·) c' (V'.map (· k))) =
        sumList ((List.finRange m).map (fun i => c'.getD i.val 0 * (V'.getD i.val (fun _ => 0)) k)) := by
    intro m
    induction m with
    | zero =>
      intro c' V' hc' hV'
      cases c' <;> cases V' <;> simp at hc' hV' ⊢
    | succ m' ih =>
      intro c' V' hc' hV'
      cases c' with
      | nil => simp at hc'
      | cons ci cs =>
        cases V' with
        | nil => simp at hV'
        | cons vi vs =>
          simp only [List.length_cons] at hc' hV'
          simp only [List.finRange_succ, List.map_cons, sumList]
          simp only [List.zipWith_cons_cons, sumList]
          have ih' := ih cs vs (by omega) (by omega)
          rw [ih']
          congr 1
          rw [List.map_map]
          rfl
  exact hgen V.length c V hc rfl

/-- **Theorem 6 (Non-Uniform Fisher's Inequality, Majumdar 1953 / Babai–Frankl)**:
    For any `λ ≥ 1`, if a family `F` of `m` subsets of `[n]` satisfies `|A_i| > λ` for all `i`
    and `|A_i ∩ A_j| = λ` for all `i ≠ j`, then `m ≤ n`. -/
theorem nonuniform_fisher_inequality {n lam : Nat} (_hlam : 1 ≤ lam)
    (F : List (Fin n → Bool))
    (hsize : ∀ A ∈ F, lam < hammingWeight A)
    (hinter : ∀ i j (hi : i < F.length) (hj : j < F.length), i ≠ j →
      interWeight (F[i]'hi) (F[j]'hj) = lam) :
    F.length ≤ n := by
  by_cases hgt : n < F.length
  · exfalso
    let V : List (Fin n → Int) := F.map (fun A k => if A k then 1 else 0)
    have hV_len : n < V.length := by simp [V, hgt]
    rcases linIndepInt_card_le n V hV_len with ⟨c, hclen, hcnz, hczero⟩
    let m := F.length
    have hcm : c.length = m := by simpa [V] using hclen
    have hLHS : sumList ((List.finRange n).map (fun k =>
        dotZipInt c (V.map (· k)) * dotZipInt c (V.map (· k)))) = 0 := by
      have h0 : ∀ (K : List (Fin n)), (∀ k ∈ K, dotZipInt c (V.map (· k)) = 0) →
          sumList (K.map (fun k => dotZipInt c (V.map (· k)) * dotZipInt c (V.map (· k)))) = 0 := by
        intro K
        induction K with
        | nil => intro _; rfl
        | cons a t ih_k =>
          intro hK
          simp only [List.map_cons, sumList, hK a List.mem_cons_self, Int.mul_zero, Int.zero_add]
          exact ih_k (fun k hk => hK k (List.mem_cons_of_mem _ hk))
      exact h0 (List.finRange n) (fun k _ => hczero k)
    let ci : Fin m → Int := fun i => c.getD i.val 0
    let vi : Fin m → Fin n → Int := fun i k => if (F[i.val]'(i.isLt)) k then 1 else 0
    have hdot_eq : ∀ k : Fin n,
        dotZipInt c (V.map (· k)) = sumList ((List.finRange m).map (fun i => ci i * vi i k)) := by
      intro k
      unfold dotZipInt
      rw [sumList_zipWith_finRange c V hclen k]
      have hlen_V : V.length = m := by simp [V, m]
      rw [hlen_V]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [ci, vi]
      simp only [V, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
    have hweight_sum : ∀ i : Fin m,
        sumList ((List.finRange n).map (fun k => vi i k * vi i k)) = (hammingWeight (F[i.val]'i.isLt) : Int) := by
      intro i
      unfold hammingWeight
      dsimp only [vi]
      clear hLHS hczero hcnz hclen hcm
      induction (List.finRange n) with
      | nil => rfl
      | cons a t ih_k =>
        simp only [List.map_cons, List.filter_cons, sumList]
        cases (F[i.val]'i.isLt) a <;> simp [ih_k] <;> omega
    have hinter_sum : ∀ i j : Fin m, i ≠ j →
        sumList ((List.finRange n).map (fun k => vi i k * vi j k)) = (lam : Int) := by
      intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hlam_eq := hinter i.val j.val i.isLt j.isLt hij'
      rw [← hlam_eq]
      unfold interWeight
      dsimp only [vi]
      clear hLHS hczero hcnz hclen hcm
      induction (List.finRange n) with
      | nil => rfl
      | cons a t ih_k =>
        simp only [List.map_cons, List.filter_cons, sumList]
        cases (F[i.val]'i.isLt) a <;> cases (F[j.val]'j.isLt) a <;> simp [ih_k] <;> omega
    have hsum_swap : ∀ {α β : Type} (LA : List α) (LB : List β) (f : α → β → Int),
        sumList (LA.map (fun k => sumList (LB.map (f k)))) =
        sumList (LB.map (fun i => sumList (LA.map (fun k => f k i)))) := by
      intro α β LA LB f
      induction LA with
      | nil =>
        simp only [List.map_nil, sumList]
        induction LB with
        | nil => rfl
        | cons _ _ ih => change 0 = 0 + _; rw [← ih]; rfl
      | cons k ks ih_n =>
        simp only [List.map_cons, sumList, ih_n]
        rw [← sumList_map_add_int]
    have h1 : sumList ((List.finRange n).map (fun k =>
        dotZipInt c (V.map (· k)) * dotZipInt c (V.map (· k)))) =
        sumList ((List.finRange m).map (fun i =>
          ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i))) +
        (lam : Int) * (sumList ((List.finRange m).map ci) * sumList ((List.finRange m).map ci)) := by
      have hexp1 : sumList ((List.finRange n).map (fun k =>
          dotZipInt c (V.map (· k)) * dotZipInt c (V.map (· k)))) =
          sumList ((List.finRange n).map (fun k =>
            sumList ((List.finRange m).map (fun i =>
              sumList ((List.finRange m).map (fun j => (ci i * ci j) * (vi i k * vi j k))))))) := by
        congr 1
        apply List.map_congr_left
        intro k _
        rw [hdot_eq k, sumList_prod_expand]
        congr 1
        apply List.map_congr_left
        intro i _
        congr 1
        apply List.map_congr_left
        intro j _
        rw [Int.mul_assoc (ci i) (vi i k), ← Int.mul_assoc (vi i k) (ci j) (vi j k),
            Int.mul_comm (vi i k) (ci j), Int.mul_assoc (ci j) (vi i k) (vi j k),
            ← Int.mul_assoc (ci i) (ci j)]
      rw [hexp1, hsum_swap]
      have hswap_inner : sumList ((List.finRange m).map (fun i =>
          sumList ((List.finRange n).map (fun k =>
            sumList ((List.finRange m).map (fun j => (ci i * ci j) * (vi i k * vi j k))))))) =
          sumList ((List.finRange m).map (fun i =>
            sumList ((List.finRange m).map (fun j =>
              (ci i * ci j) * sumList ((List.finRange n).map (fun k => vi i k * vi j k)))))) := by
        congr 1
        apply List.map_congr_left
        intro i _
        rw [hsum_swap]
        congr 1
        apply List.map_congr_left
        intro j _
        rw [sumList_map_mul_int]
      rw [hswap_inner]
      have hsplit_j : ∀ i : Fin m,
          sumList ((List.finRange m).map (fun j =>
            (ci i * ci j) * sumList ((List.finRange n).map (fun k => vi i k * vi j k)))) =
          ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i) +
          (lam : Int) * sumList ((List.finRange m).map (fun j => ci i * ci j)) := by
        intro i
        have hcongr : (List.finRange m).map (fun j =>
            (ci i * ci j) * sumList ((List.finRange n).map (fun k => vi i k * vi j k))) =
            (List.finRange m).map (fun j =>
              (if i = j then ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i) else 0) +
              (lam : Int) * (ci i * ci j)) := by
          apply List.map_congr_left
          intro j _
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            rw [hweight_sum i, ← Int.add_mul]
            have : (hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int) + (lam : Int) =
                (hammingWeight (F[i.val]'i.isLt) : Int) := by omega
            rw [this, Int.mul_comm]
          · simp only [hij, ↓reduceIte, Int.zero_add]
            rw [hinter_sum i j hij, Int.mul_comm]
        rw [hcongr, sumList_map_add_int, sumList_ite_eq_single_fin, sumList_map_mul_int]
      have hmap_split : (List.finRange m).map (fun i =>
          sumList ((List.finRange m).map (fun j =>
            (ci i * ci j) * sumList ((List.finRange n).map (fun k => vi i k * vi j k))))) =
          (List.finRange m).map (fun i =>
            ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i) +
            (lam : Int) * sumList ((List.finRange m).map (fun j => ci i * ci j))) := by
        apply List.map_congr_left
        intro i _
        exact hsplit_j i
      rw [hmap_split, sumList_map_add_int, sumList_map_mul_int, sumList_prod_expand]
    rw [hLHS] at h1
    rcases hcnz with ⟨cx, hcx_mem, hcx0⟩
    rcases List.mem_iff_getElem.mp hcx_mem with ⟨i0, hi0_c, rfl⟩
    have hi0_m : i0 < m := by omega
    let idx0 : Fin m := ⟨i0, hi0_m⟩
    have hci0 : ci idx0 ≠ 0 := by
      dsimp only [ci, idx0]
      simpa [List.getD_eq_getElem?_getD, c.getElem?_eq_getElem hi0_c] using hcx0
    have int_sq_nonneg : ∀ x : Int, 0 ≤ x * x := by
      intro x
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have hn : 0 ≤ -x := by omega
        simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hn hn
    have hterm_nonneg : ∀ i : Fin m,
        0 ≤ ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i) := by
      intro i
      have hwi := hsize _ (List.getElem_mem i.isLt)
      exact Int.mul_nonneg (by omega) (int_sq_nonneg (ci i))
    have hterm_pos : 1 ≤ ((hammingWeight (F[idx0.val]'idx0.isLt) : Int) - (lam : Int)) * (ci idx0 * ci idx0) := by
      have hwi := hsize _ (List.getElem_mem idx0.isLt)
      have hsq1 : 1 ≤ ci idx0 * ci idx0 := by
        by_cases hpos : 0 < ci idx0
        · have h1' : (1 : Int) * 1 ≤ ci idx0 * ci idx0 :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          exact h1'
        · have hneg : ci idx0 ≤ -1 := by omega
          have h1' : (1 : Int) * 1 ≤ (-ci idx0) * (-ci idx0) :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h1'
      have h1' : (1 : Int) * 1 ≤ ((hammingWeight (F[idx0.val]'idx0.isLt) : Int) - (lam : Int)) * (ci idx0 * ci idx0) :=
        Int.mul_le_mul (by omega) hsq1 (by omega) (by omega)
      exact h1'
    have hsum_ge_one : ∀ (L : List (Fin m)), idx0 ∈ L →
        1 ≤ sumList (L.map (fun i => ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i))) := by
      intro L hL
      have hnonneg_gen : ∀ (K : List (Fin m)),
          0 ≤ sumList (K.map (fun i => ((hammingWeight (F[i.val]'i.isLt) : Int) - (lam : Int)) * (ci i * ci i))) := by
        intro K
        induction K with
        | nil => simp
        | cons a t ih_k =>
          simp only [List.map_cons, sumList]
          have := hterm_nonneg a
          omega
      induction L with
      | nil => cases hL
      | cons a t ih_L =>
        simp only [List.map_cons, sumList, List.mem_cons] at hL ⊢
        rcases hL with rfl | ht
        · have := hnonneg_gen t; omega
        · have := hterm_nonneg a; have := ih_L ht; omega
    have hge1 := hsum_ge_one (List.finRange m) (List.mem_finRange idx0)
    have hlam_sq : 0 ≤ (lam : Int) * (sumList ((List.finRange m).map ci) * sumList ((List.finRange m).map ci)) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg _)
    omega
  · omega

end ExtremalSetTheory
