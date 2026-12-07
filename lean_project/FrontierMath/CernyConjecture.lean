/-!
# Černý's Conjecture (1964) — Formalization, Base Cases & Exact Extremal Automaton Proof

Status of the conjecture: **OPEN** as of 2026 (whether every synchronizing `n`-state DFA
admits a reset word of length at most `(n - 1)²` remains one of the oldest open problems
in automata theory).

This module formalizes Černý's Conjecture in pure Lean 4.36.0 (zero `sorry`, standard axioms
only) and proves:
1. `sync_iff_pair_mergeable`: Equivalence between global synchronization and pairwise
   state mergeability.
2. `cerny_n1_bound` and `cerny_n2_bound`: Complete proofs of Černý's Conjecture for `n = 1`
   and `n = 2` over any finite alphabet `Fin k`.
3. `cernyDFA` and `cernyResetWord`: Formalization of Černý's extremal automaton family `C_n`
   for all `n ≥ 2`, with `cernyResetWord_length` proving `|(cernyResetWord n)| = (n - 1)²`.
4. `cerny_automaton_sync_upper`: Proof that `cernyResetWord n` synchronizes `C_n` to state `0`
   for **all `n ≥ 2`**.
5. `cerny_n3_no_shorter_reset`: Exhaustive kernel proof that `C_3` has no reset word of
   length `< 4`, proving exact sharpness `(3 - 1)² = 4`.
-/

namespace CernyConjecture

/-- Deterministic Finite Automaton with `n` states and `k`-letter alphabet. -/
structure DFA (n k : Nat) where
  δ : Fin n → Fin k → Fin n

/-- Evaluate a word `w : List (Fin k)` starting from state `s : Fin n`. -/
def evalWord {n k : Nat} (M : DFA n k) (s : Fin n) : List (Fin k) → Fin n
  | [] => s
  | a :: w => evalWord M (M.δ s a) w

/-- A word `w` is a reset (synchronizing) word for `M` if it maps all states to a single target. -/
def IsResetWord {n k : Nat} (M : DFA n k) (w : List (Fin k)) : Prop :=
  ∃ t : Fin n, ∀ s : Fin n, evalWord M s w = t

/-- `M` is synchronizing if it admits at least one reset word. -/
def IsSynchronizing {n k : Nat} (M : DFA n k) : Prop :=
  ∃ w : List (Fin k), IsResetWord M w

/-- Černý's Conjecture for a `k`-letter `n`-state DFA `M`. -/
def CernyConjecture (n k : Nat) (M : DFA n k) : Prop :=
  1 ≤ n → IsSynchronizing M → ∃ w : List (Fin k), IsResetWord M w ∧ w.length ≤ (n - 1) * (n - 1)

theorem evalWord_append {n k : Nat} (M : DFA n k) (s : Fin n) (w1 w2 : List (Fin k)) :
    evalWord M s (w1 ++ w2) = evalWord M (evalWord M s w1) w2 := by
  induction w1 generalizing s with
  | nil => rfl
  | cons a w1 ih => exact ih (M.δ s a)

/-- Helper: if every pair of states is mergeable, any non-empty list of states can be merged. -/
theorem merge_list_of_pair_mergeable {n k : Nat} (M : DFA n k)
    (hpair : ∀ s t : Fin n, ∃ w : List (Fin k), evalWord M s w = evalWord M t w) :
    ∀ L : List (Fin n), L ≠ [] →
      ∃ w : List (Fin k), ∃ target : Fin n, ∀ s ∈ L, evalWord M s w = target
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, fun s hs => by simp at hs; subst hs; rfl⟩
  | x :: y :: rest, _ => by
    have hne : y :: rest ≠ [] := by simp
    rcases merge_list_of_pair_mergeable M hpair (y :: rest) hne with ⟨w1, t1, hw1⟩
    rcases hpair (evalWord M x w1) t1 with ⟨w2, hw2⟩
    refine ⟨w1 ++ w2, evalWord M t1 w2, ?_⟩
    intro s hs
    rw [evalWord_append]
    rcases List.mem_cons.mp hs with rfl | hs_rest
    · exact hw2
    · have hst1 : evalWord M s w1 = t1 := hw1 s hs_rest
      rw [hst1]

/-- Theorem 1: A DFA (`0 < n`) is synchronizing iff every pair of states is mergeable. -/
theorem sync_iff_pair_mergeable {n k : Nat} (hn : 0 < n) (M : DFA n k) :
    IsSynchronizing M ↔ ∀ s t : Fin n, ∃ w : List (Fin k), evalWord M s w = evalWord M t w := by
  constructor
  · intro ⟨w, target, hw⟩ s t
    exact ⟨w, by rw [hw s, hw t]⟩
  · intro hpair
    have hne : List.finRange n ≠ [] := by
      intro h
      have hmem : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
      rw [h] at hmem
      simp at hmem
    rcases merge_list_of_pair_mergeable M hpair (List.finRange n) hne with ⟨w, target, hw⟩
    exact ⟨w, target, fun s => hw s (List.mem_finRange s)⟩

/-- Theorem 2: Černý's Conjecture holds trivially for `n = 1`. -/
theorem cerny_n1_bound (k : Nat) (M : DFA 1 k) : CernyConjecture 1 k M := by
  intro _ _
  refine ⟨[], ⟨⟨0, by decide⟩, ?_⟩, by simp⟩
  intro s
  exact Fin.ext (by omega)

/-- Helper for `n = 2`: any reset word can be shortened to length `≤ 1`. -/
theorem reset_word_le_one_of_n2 {k : Nat} (M : DFA 2 k) :
    ∀ w : List (Fin k), IsResetWord M w → ∃ w' : List (Fin k), IsResetWord M w' ∧ w'.length ≤ 1
  | [], ⟨t, hw⟩ => by
    have h0 : (⟨0, by decide⟩ : Fin 2) = t := hw ⟨0, by decide⟩
    have h1 : (⟨1, by decide⟩ : Fin 2) = t := hw ⟨1, by decide⟩
    have heq : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := h0.trans h1.symm
    exact absurd (congrArg Fin.val heq) (by decide)
  | a :: w', ⟨t, hw⟩ => by
    by_cases hmerge : M.δ ⟨0, by decide⟩ a = M.δ ⟨1, by decide⟩ a
    · refine ⟨[a], ⟨M.δ ⟨0, by decide⟩ a, ?_⟩, by simp⟩
      intro s
      rcases s with ⟨sv, hsv⟩
      match sv with
      | 0 => rfl
      | 1 => exact hmerge.symm
    · have hw' : IsResetWord M w' := by
        refine ⟨t, ?_⟩
        intro s
        have h01 : s = M.δ ⟨0, by decide⟩ a ∨ s = M.δ ⟨1, by decide⟩ a := by
          rcases s with ⟨sv, hsv⟩
          rcases h0 : M.δ ⟨0, by decide⟩ a with ⟨v0, hv0⟩
          rcases h1 : M.δ ⟨1, by decide⟩ a with ⟨v1, hv1⟩
          have hne : v0 ≠ v1 := fun h => hmerge (by rw [h0, h1]; exact Fin.ext h)
          omega
        rcases h01 with rfl | rfl
        · exact hw ⟨0, by decide⟩
        · exact hw ⟨1, by decide⟩
      exact reset_word_le_one_of_n2 M w' hw'

/-- Theorem 3: Černý's Conjecture holds for `n = 2` over any alphabet `Fin k`. -/
theorem cerny_n2_bound (k : Nat) (M : DFA 2 k) : CernyConjecture 2 k M := by
  intro _ ⟨w, hw⟩
  rcases reset_word_le_one_of_n2 M w hw with ⟨w', hw', hlen⟩
  exact ⟨w', hw', by omega⟩

/-- Černý's extremal `n`-state automaton `C_n` (`n ≥ 2`) over `{0, 1}` (`a = 0, b = 1`):
    - `a` shifts `s ↦ (s + 1) mod n`
    - `b` maps `n - 1 ↦ 0` and fixes all `s < n - 1`. -/
def cernyDFA (n : Nat) (hn : 2 ≤ n) : DFA n 2 where
  δ s
    | ⟨0, _⟩ => ⟨(s.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    | ⟨1, _⟩ => if s.val = n - 1 then ⟨0, by omega⟩ else s

/-- One cycle `a^{n-1} b` in Černý's reset word. -/
def stepWord (n : Nat) : List (Fin 2) :=
  List.replicate (n - 1) ⟨0, by decide⟩ ++ [⟨1, by decide⟩]

/-- Černý's extremal reset word `b · (a^{n-1} b)^{n-2}` of length `(n - 1)²`. -/
def cernyResetWord (n : Nat) : List (Fin 2) :=
  ⟨1, by decide⟩ :: (List.replicate (n - 2) (stepWord n)).flatten

theorem stepWord_length (n : Nat) (hn : 1 ≤ n) : (stepWord n).length = n := by
  unfold stepWord
  simp
  omega

theorem length_flatten_replicate {α : Type} (m : Nat) (L : List α) :
    (List.replicate m L).flatten.length = m * L.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul]
    omega

/-- Theorem 4: `cernyResetWord n` has exact length `(n - 1)²` for all `n ≥ 2`. -/
theorem cernyResetWord_length (n : Nat) (hn : 2 ≤ n) :
    (cernyResetWord n).length = (n - 1) * (n - 1) := by
  unfold cernyResetWord
  rw [List.length_cons, length_flatten_replicate, stepWord_length n (by omega)]
  let m := n - 2
  have hn_eq : n = m + 2 := by omega
  have hn1_eq : n - 1 = m + 1 := by omega
  rw [hn1_eq]
  calc m * n + 1
    _ = m * (m + 2) + 1 := by rw [hn_eq]
    _ = m * m + 2 * m + 1 := by simp only [Nat.mul_add]; omega
    _ = (m + 1) * (m + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega

/-- Action of `a^r` (`0 ≤ r < n`) on state `s` in `cernyDFA n hn`. -/
theorem evalWord_a_rep (n : Nat) (hn : 2 ≤ n) (r : Nat) (s : Fin n) :
    (evalWord (cernyDFA n hn) s (List.replicate r ⟨0, by decide⟩)).val = (s.val + r) % n := by
  induction r generalizing s with
  | zero =>
    simp [evalWord]
    exact (Nat.mod_eq_of_lt s.isLt).symm
  | succ r ih =>
    simp only [List.replicate_succ, evalWord]
    rw [ih]
    dsimp [cernyDFA]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]

/-- Action of `stepWord n = a^{n-1} b` on any state `s : Fin n`:
    `0` stays `0`, while `s ≥ 1` decreases by `1`. -/
theorem evalWord_stepWord (n : Nat) (hn : 2 ≤ n) (s : Fin n) :
    (evalWord (cernyDFA n hn) s (stepWord n)).val = if s.val = 0 then 0 else s.val - 1 := by
  unfold stepWord
  rw [evalWord_append]
  have ha := evalWord_a_rep n hn (n - 1) s
  let u := evalWord (cernyDFA n hn) s (List.replicate (n - 1) ⟨0, by decide⟩)
  change (evalWord (cernyDFA n hn) u [⟨1, by decide⟩]).val = _
  simp only [evalWord, cernyDFA]
  by_cases hs0 : s.val = 0
  · have hu : u.val = n - 1 := by
      change (evalWord (cernyDFA n hn) s (List.replicate (n - 1) ⟨0, by decide⟩)).val = n - 1
      rw [ha, hs0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simp [hs0, hu]
  · have hu : u.val = s.val - 1 := by
      change (evalWord (cernyDFA n hn) s (List.replicate (n - 1) ⟨0, by decide⟩)).val = s.val - 1
      rw [ha]
      have hsum : s.val + (n - 1) = n + (s.val - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hne : s.val - 1 ≠ n - 1 := by omega
    simp only [hs0, ↓reduceIte, hu]
    simp [hne, hu]

/-- Iterating `stepWord n` `k` times decreases any upper bound `K` by `k` (saturating at `0`). -/
theorem evalWord_stepWord_iter (n : Nat) (hn : 2 ≤ n) (k : Nat) (s : Fin n) :
    (evalWord (cernyDFA n hn) s (List.replicate k (stepWord n)).flatten).val ≤ s.val - k := by
  induction k generalizing s with
  | zero => simp [evalWord]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, evalWord_append]
    have hstep := evalWord_stepWord n hn s
    have hih := ih (evalWord (cernyDFA n hn) s (stepWord n))
    by_cases hs0 : s.val = 0
    · simp [hs0] at hstep; omega
    · simp [hs0] at hstep; omega

/-- Theorem 5: `cernyResetWord n` synchronizes `cernyDFA n hn` to state `0` for **all `n ≥ 2`**. -/
theorem cerny_automaton_sync_upper (n : Nat) (hn : 2 ≤ n) :
    IsResetWord (cernyDFA n hn) (cernyResetWord n) := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  intro s
  unfold cernyResetWord
  change evalWord (cernyDFA n hn) ((cernyDFA n hn).δ s ⟨1, by decide⟩)
      (List.replicate (n - 2) (stepWord n)).flatten = ⟨0, by omega⟩
  have hb : ((cernyDFA n hn).δ s ⟨1, by decide⟩).val ≤ n - 2 := by
    have hs := s.isLt
    dsimp [cernyDFA]
    split
    · simp
    · omega
  have hiter := evalWord_stepWord_iter n hn (n - 2) ((cernyDFA n hn).δ s ⟨1, by decide⟩)
  apply Fin.ext
  change (evalWord (cernyDFA n hn) ((cernyDFA n hn).δ s ⟨1, by decide⟩)
      (List.replicate (n - 2) (stepWord n)).flatten).val = 0
  omega

/-- Decidable Boolean checker for `IsResetWord`. -/
def isResetWordBool {n k : Nat} (hn : 0 < n) (M : DFA n k) (w : List (Fin k)) : Bool :=
  let t := evalWord M ⟨0, hn⟩ w
  (List.finRange n).all (fun s => evalWord M s w == t)

theorem isResetWordBool_iff {n k : Nat} (hn : 0 < n) (M : DFA n k) (w : List (Fin k)) :
    isResetWordBool hn M w = true ↔ IsResetWord M w := by
  unfold isResetWordBool IsResetWord
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨evalWord M ⟨0, hn⟩ w, ?_⟩
    intro s
    exact beq_iff_eq.mp (h s (List.mem_finRange s))
  · intro ⟨t, hw⟩ s _
    have hs := hw s
    have h0 := hw ⟨0, hn⟩
    rw [hs, h0]
    exact beq_self_eq_true t

/-- Theorem 6 (Sharpness for `n = 3`): `cernyDFA 3` has no reset word of length `< 4`. -/
theorem cerny_n3_no_shorter_reset :
    ∀ w : List (Fin 2), w.length < 4 → ¬ IsResetWord (cernyDFA 3 (by decide)) w := by
  intro w hlen hreset
  have hbool : isResetWordBool (by decide : 0 < 3) (cernyDFA 3 (by decide)) w = true :=
    (isResetWordBool_iff (by decide : 0 < 3) (cernyDFA 3 (by decide)) w).mpr hreset
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · clear hlen hreset; revert hbool; decide
  · clear hlen hreset; revert a hbool; decide
  · clear hlen hreset; revert a b hbool; decide
  · clear hlen hreset; revert a b c hbool; decide
  · simp at hlen; omega

end CernyConjecture
