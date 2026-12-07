/-!
# Formal Analysis of the Catch-Up Game Conjecture

This module formalizes the two-player perfect-information game **Catch-Up**
(Isaksen–Ismail–Brams–Nealen, 2015; `FormalConjectures/Paper/CatchUpConjecture.lean`)
in pure Lean 4, together with:
1. `score_shift_invariance`: Game outcome depends only on the score difference `s_me - s_opp`.
2. `no_draw_of_odd_total`: Whenever `rem.sum + s_me + s_opp` is odd, a draw is impossible.
3. `catchUp_odd_triangular_no_draw`: For all `N ≡ 1 (mod 4)` or `N ≡ 2 (mod 4)`,
   `Catch-Up({1, ..., N})` cannot end in a draw.
4. `catchUp_N3_draw` and `catchUp_N4_draw`: Kernel-verified proofs that optimal play
   for `N = 3` and `N = 4` results in a draw.
-/

namespace CatchUpGame

inductive Outcome
  | win
  | loss
  | draw
  deriving DecidableEq, Repr

def Outcome.neg : Outcome → Outcome
  | .win => .loss
  | .loss => .win
  | .draw => .draw

def Outcome.best (os : List Outcome) : Outcome :=
  os.foldl (fun
    | .win, _ => .win
    | _, .win => .win
    | .draw, _ => .draw
    | _, .draw => .draw
    | _, _ => .loss) .loss

/-- Purely structural-recursive evaluator for Catch-Up using fuel `fuel ≥ rem.length`.
    Because it uses structural recursion on `Nat`, Lean's kernel `decide` reduces it directly. -/
def catchUpAux (fuel : Nat) (rem : List Nat) (s_me s_opp : Nat) (isFirst : Bool) : Outcome :=
  match fuel, rem with
  | _, [] =>
    if s_me > s_opp then .win
    else if s_me < s_opp then .loss
    else .draw
  | 0, _ :: _ => .draw
  | fuel' + 1, _ :: _ =>
    if isFirst then
      Outcome.best (rem.map fun x =>
        (catchUpAux fuel' (rem.erase x) s_opp (s_me + x) false).neg)
    else if s_me + rem.sum < s_opp then
      .loss
    else
      Outcome.best (rem.map fun x =>
        let s_me' := s_me + x
        if s_me' ≥ s_opp then
          (catchUpAux fuel' (rem.erase x) s_opp s_me' false).neg
        else
          catchUpAux fuel' (rem.erase x) s_me' s_opp false)

def catchUpVal (rem : List Nat) (s_me s_opp : Nat) (isFirst : Bool) : Outcome :=
  catchUpAux rem.length rem s_me s_opp isFirst

/-- Initial game value for `Catch-Up({1, ..., N})`. -/
def catchUpRange (N : Nat) : List Nat :=
  (List.range N).map (· + 1)

def catchUpGame (N : Nat) : Outcome :=
  catchUpVal (catchUpRange N) 0 0 true

/-- Kernel-verified draw for `N = 3` (`T_3 = 6`). -/
theorem catchUp_N3_draw : catchUpGame 3 = .draw := by
  decide

/-- Kernel-verified draw for `N = 4` (`T_4 = 10`). -/
theorem catchUp_N4_draw : catchUpGame 4 = .draw := by
  decide

theorem score_shift_invariance_aux (fuel : Nat) (rem : List Nat) (s_me s_opp c : Nat) (isFirst : Bool) :
    catchUpAux fuel rem (s_me + c) (s_opp + c) isFirst = catchUpAux fuel rem s_me s_opp isFirst := by
  induction fuel generalizing rem s_me s_opp isFirst with
  | zero =>
    cases rem with
    | nil =>
      simp only [catchUpAux]
      by_cases h1 : s_me > s_opp
      · have h1' : s_me + c > s_opp + c := by omega
        simp [h1, h1']
      · by_cases h2 : s_me < s_opp
        · have h1' : ¬ (s_me + c > s_opp + c) := by omega
          have h2' : s_me + c < s_opp + c := by omega
          simp [h1, h2, h1', h2']
        · have h1' : ¬ (s_me + c > s_opp + c) := by omega
          have h2' : ¬ (s_me + c < s_opp + c) := by omega
          simp [h1, h2, h1', h2']
    | cons _ _ => rfl
  | succ k ih =>
    cases rem with
    | nil =>
      simp only [catchUpAux]
      by_cases h1 : s_me > s_opp
      · simp [h1, show s_me + c > s_opp + c by omega]
      · by_cases h2 : s_me < s_opp
        · simp [h1, h2, show ¬ (s_me + c > s_opp + c) by omega, show s_me + c < s_opp + c by omega]
        · simp [h1, h2, show ¬ (s_me + c > s_opp + c) by omega, show ¬ (s_me + c < s_opp + c) by omega]
    | cons a t =>
      simp only [catchUpAux]
      cases isFirst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsum_eq : (a :: t).sum = a + t.sum := List.sum_cons
        split
        · split
          · rfl
          · omega
        · split
          · omega
          · congr 1
            apply List.map_congr_left
            intro x _
            by_cases hge : s_me + x ≥ s_opp
            · have hge' : s_me + c + x ≥ s_opp + c := by omega
              simp only [hge, hge', ↓reduceIte]
              have hassoc : s_me + c + x = s_me + x + c := by omega
              rw [hassoc, ih ((a :: t).erase x) s_opp (s_me + x) false]
            · have hge' : ¬ (s_me + c + x ≥ s_opp + c) := by omega
              simp only [hge, hge', ↓reduceIte]
              have hassoc : s_me + c + x = s_me + x + c := by omega
              rw [hassoc, ih ((a :: t).erase x) (s_me + x) s_opp false]
      · simp only [↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hassoc : s_me + c + x = s_me + x + c := by omega
        rw [hassoc, ih ((a :: t).erase x) s_opp (s_me + x) false]

/-- **Score Shift Invariance Theorem**:
    Adding any constant `c` to both players' scores preserves the exact game-theoretic outcome. -/
theorem score_shift_invariance (rem : List Nat) (s_me s_opp c : Nat) (isFirst : Bool) :
    catchUpVal rem (s_me + c) (s_opp + c) isFirst = catchUpVal rem s_me s_opp isFirst :=
  score_shift_invariance_aux rem.length rem s_me s_opp c isFirst

theorem sum_erase_add {x : Nat} {l : List Nat} (hx : x ∈ l) :
    (l.erase x).sum + x = l.sum := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head, List.sum_cons]; omega
    · have hne : (a == x) = false := beq_false_of_ne hax
      have hxt : x ∈ t := by rcases hx with rfl | ht; exact absurd rfl hax; exact ht
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      have := ih hxt
      omega

theorem outcome_best_ne_draw (os : List Outcome) (h : ∀ o ∈ os, o ≠ Outcome.draw) :
    Outcome.best os ≠ Outcome.draw := by
  unfold Outcome.best
  have go : ∀ (acc : Outcome) (l : List Outcome), acc ≠ Outcome.draw →
      (∀ o ∈ l, o ≠ Outcome.draw) →
      l.foldl (fun
        | Outcome.win, _ => Outcome.win
        | _, Outcome.win => Outcome.win
        | Outcome.draw, _ => Outcome.draw
        | _, Outcome.draw => Outcome.draw
        | _, _ => Outcome.loss) acc ≠ Outcome.draw := by
    intro acc l hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons o rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · have ho : o ≠ Outcome.draw := hl o (by simp)
        cases acc <;> cases o <;> simp_all
      · intro z hz; exact hl z (List.mem_cons_of_mem o hz)
  exact go Outcome.loss os (by decide) h

theorem no_draw_of_odd_total_aux (fuel : Nat) (rem : List Nat) (s_me s_opp : Nat) (isFirst : Bool)
    (hlen : rem.length ≤ fuel) (hodd : (rem.sum + s_me + s_opp) % 2 = 1) :
    catchUpAux fuel rem s_me s_opp isFirst ≠ .draw := by
  induction fuel generalizing rem s_me s_opp isFirst with
  | zero =>
    cases rem with
    | nil =>
      simp only [List.sum_nil, Nat.zero_add] at hodd
      simp only [catchUpAux]
      by_cases h1 : s_me > s_opp
      · simp [h1]
      · have h2 : s_me < s_opp := by omega
        simp [h1, h2]
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases rem with
    | nil =>
      simp only [List.sum_nil, Nat.zero_add] at hodd
      simp only [catchUpAux]
      by_cases h1 : s_me > s_opp
      · simp [h1]
      · have h2 : s_me < s_opp := by omega
        simp [h1, h2]
    | cons a t =>
      simp only [catchUpAux]
      cases isFirst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · decide
        · apply outcome_best_ne_draw
          intro o ho
          rcases List.mem_map.mp ho with ⟨x, hx, rfl⟩
          have hlen_er : ((a :: t).erase x).length ≤ k := by
            rw [List.length_erase_of_mem hx]
            simp only [List.length_cons] at hlen ⊢; omega
          have hsum_eq := sum_erase_add hx
          by_cases hge : s_me + x ≥ s_opp
          · simp only [hge, ↓reduceIte]
            have hodd_sub : (((a :: t).erase x).sum + s_opp + (s_me + x)) % 2 = 1 := by omega
            have hsub := ih ((a :: t).erase x) s_opp (s_me + x) false hlen_er hodd_sub
            cases hc : catchUpAux k ((a :: t).erase x) s_opp (s_me + x) false <;> simp_all [Outcome.neg]
          · simp only [hge, ↓reduceIte]
            have hodd_sub : (((a :: t).erase x).sum + (s_me + x) + s_opp) % 2 = 1 := by omega
            exact ih ((a :: t).erase x) (s_me + x) s_opp false hlen_er hodd_sub
      · simp only [↓reduceIte]
        apply outcome_best_ne_draw
        intro o ho
        rcases List.mem_map.mp ho with ⟨x, hx, rfl⟩
        have hlen_er : ((a :: t).erase x).length ≤ k := by
          rw [List.length_erase_of_mem hx]
          simp only [List.length_cons] at hlen ⊢; omega
        have hsum_eq := sum_erase_add hx
        have hodd_sub : (((a :: t).erase x).sum + s_opp + (s_me + x)) % 2 = 1 := by omega
        have hsub := ih ((a :: t).erase x) s_opp (s_me + x) false hlen_er hodd_sub
        cases hc : catchUpAux k ((a :: t).erase x) s_opp (s_me + x) false <;> simp_all [Outcome.neg]

/-- **Odd-Total No-Draw Theorem**:
    If `rem.sum + s_me + s_opp` is odd, then `catchUpVal rem s_me s_opp isFirst ≠ .draw`. -/
theorem no_draw_of_odd_total (rem : List Nat) (s_me s_opp : Nat) (isFirst : Bool)
    (hodd : (rem.sum + s_me + s_opp) % 2 = 1) :
    catchUpVal rem s_me s_opp isFirst ≠ .draw :=
  no_draw_of_odd_total_aux rem.length rem s_me s_opp isFirst (Nat.le_refl _) hodd

theorem sum_catchUpRange (N : Nat) : 2 * (catchUpRange N).sum = N * (N + 1) := by
  unfold catchUpRange
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    omega

/-- **Non-Draw Theorem for `N ≡ 1, 2 (mod 4)`**:
    Whenever `N % 4 = 1` or `N % 4 = 2`, `T_N` is odd and `Catch-Up({1, ..., N})` cannot end in a draw. -/
theorem catchUp_odd_triangular_no_draw (N : Nat) (hmod : N % 4 = 1 ∨ N % 4 = 2) :
    catchUpGame N ≠ .draw := by
  apply no_draw_of_odd_total
  have hsum := sum_catchUpRange N
  have hmod4 : (N * (N + 1)) % 4 = 2 := by
    rw [Nat.mul_mod]
    rcases hmod with h1 | h2
    · have h1' : (N + 1) % 4 = 2 := by omega
      rw [h1, h1']
    · have h2' : (N + 1) % 4 = 3 := by omega
      rw [h2, h2']
  omega

end CatchUpGame
