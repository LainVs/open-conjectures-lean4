import FrontierMath.WowConjecture84

namespace WowConjecture84

open Classical

section ListHelpers

theorem mem_iff_exists_getElem {α : Type} {l : List α} {x : α} :
    x ∈ l ↔ ∃ i, ∃ hi : i < l.length, l[i] = x := by
  constructor
  · intro hx
    induction l with
    | nil => contradiction
    | cons a t ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact ⟨0, by simp, rfl⟩
      · rcases ih ht with ⟨i, hi, heq⟩
        exact ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.getElem_mem hi

theorem nodup_filter_self {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, List.nodup_cons, List.mem_filter, ite_true]
      exact ⟨fun ⟨hm, _⟩ => h.1 hm, ih h.2⟩
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf]
      exact ih h.2

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < t.length := by simp only [List.length_cons] at hj; omega
        have hmem : t[j'] ∈ t := List.getElem_mem hj'
        have ha : a = t[j'] := by simpa using heq
        rw [ha] at h
        exact absurd hmem h.1
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < t.length := by simp only [List.length_cons] at hi; omega
        have hmem : t[i'] ∈ t := List.getElem_mem hi'
        have ha : t[i'] = a := by simpa using heq
        rw [← ha] at h
        exact absurd hmem h.1
      | succ j' =>
        have hi' : i' < t.length := by simp only [List.length_cons] at hi; omega
        have hj' : j' < t.length := by simp only [List.length_cons] at hj; omega
        have heq' : t[i'] = t[j'] := by simpa using heq
        congr 1
        exact ih h.2 hi' hj' heq'

theorem exists_dup_of_not_nodup {α : Type} {l : List α} (h : ¬ l.Nodup) :
    ∃ i j, ∃ (hij : i < j) (hj : j < l.length), l[i]'(Nat.lt_trans hij hj) = l[j]'hj := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    exact Classical.byCases
      (fun hat : a ∈ t => by
        rcases mem_iff_exists_getElem.mp hat with ⟨j, hj, heq⟩
        refine ⟨0, j + 1, by omega, by simp only [List.length_cons]; omega, ?_⟩
        simpa using heq.symm)
      (fun hnot : a ∉ t => by
        have hnt : ¬ t.Nodup := fun ht => h ⟨hnot, ht⟩
        rcases ih hnt with ⟨i, j, hij, hj, heq⟩
        refine ⟨i + 1, j + 1, by omega, by simp only [List.length_cons]; omega, ?_⟩
        simpa using heq)

end ListHelpers

section WalkHelpers

variable {n : Nat} (G : FinGraph n)

theorem isWalkList_ne_nil {p : List (Fin n)} (hp : IsWalkList G p) : p ≠ [] := by
  intro h; subst h; exact hp

theorem isWalkList_iff_getElem (p : List (Fin n)) :
    IsWalkList G p ↔ p ≠ [] ∧ ∀ (i : Nat) (hi : i + 1 < p.length), G.adj p[i] p[i + 1] = true := by
  induction p with
  | nil => simp [IsWalkList]
  | cons a l ih =>
    cases l with
    | nil => simp [IsWalkList]
    | cons b l2 =>
      constructor
      · intro h
        rcases h with ⟨hab, hrest⟩
        have hih := (ih).mp hrest
        refine ⟨by simp, fun i hi => ?_⟩
        cases i with
        | zero => simpa using hab
        | succ k =>
          have hk : k + 1 < (b :: l2).length := by
            simp only [List.length_cons] at hi ⊢; omega
          simpa using hih.2 k hk
      · rintro ⟨_, hget⟩
        refine ⟨?_, ?_⟩
        · have h0 : 0 + 1 < (a :: b :: l2).length := by simp
          simpa using hget 0 h0
        · apply (ih).mpr
          refine ⟨by simp, fun k hk => ?_⟩
          have hk' : (k + 1) + 1 < (a :: b :: l2).length := by
            simp only [List.length_cons] at hk ⊢; omega
          simpa using hget (k + 1) hk'

theorem isWalk_head_getElem {u v : Fin n} {p : List (Fin n)} (hp : IsWalk G u v p)
    (h0 : 0 < p.length) : p[0] = u := by
  cases p with
  | nil => simp at h0
  | cons a l =>
    have hh := hp.2.1
    simp only [List.head?, Option.some.injEq] at hh
    simpa using hh

theorem isWalk_last_getElem {u v : Fin n} {p : List (Fin n)} (hp : IsWalk G u v p)
    (hl : 0 < p.length) : p[p.length - 1] = v := by
  have hlast := hp.2.2
  rw [List.getLast?_eq_getElem?] at hlast
  have hget : p[p.length - 1]? = some p[p.length - 1] := List.getElem?_eq_getElem (by omega)
  rw [hget, Option.some.injEq] at hlast
  exact hlast

/-- Splicing out a segment `[i+1 .. j-1]` when `G.adj p[i] p[j] = true` produces a shorter walk. -/
theorem splice_walk {u v : Fin n} {p : List (Fin n)} (hp : IsWalk G u v p)
    (i j : Nat) (hi : i < j) (hj : j < p.length) (hadj : G.adj p[i] p[j] = true) :
    let q := p.take (i + 1) ++ p.drop j
    IsWalk G u v q ∧ q.length = p.length - (j - i - 1) := by
  intro q
  have hwalk := (isWalkList_iff_getElem G p).mp hp.1
  have ht_len : (p.take (i + 1)).length = i + 1 := by
    simp only [List.length_take]; omega
  have hd_len : (p.drop j).length = p.length - j := List.length_drop
  have hq_len : q.length = p.length - (j - i - 1) := by
    dsimp [q]; rw [List.length_append, ht_len, hd_len]; omega
  have hq_ne : q ≠ [] := by
    intro h; rw [h] at hq_len; simp at hq_len; omega
  have hq_elem_left : ∀ m (hm : m < i + 1), q[m]'(by omega) = p[m]'(by omega) := by
    intro m hm
    dsimp [q]
    rw [List.getElem_append_left (by omega)]
    exact List.getElem_take
  have hq_elem_right : ∀ m (hm1 : i + 1 ≤ m) (hm2 : m < q.length),
      q[m]'hm2 = p[j + (m - (i + 1))]'(by omega) := by
    intro m hm1 hm2
    dsimp [q]
    rw [List.getElem_append_right (by omega)]
    simp only [ht_len, List.getElem_drop]
  have hq_walk : IsWalkList G q := by
    apply (isWalkList_iff_getElem G q).mpr
    refine ⟨hq_ne, fun k hk => ?_⟩
    have hlt1 : k < i ∨ k = i ∨ i < k := by omega
    rcases hlt1 with hki | heq_ki | hik
    · rw [hq_elem_left k (by omega), hq_elem_left (k + 1) (by omega)]
      exact hwalk.2 k (by omega)
    · subst heq_ki
      rw [hq_elem_left k (by omega), hq_elem_right (k + 1) (by omega) hk]
      have hz : j + (k + 1 - (k + 1)) = j := by omega
      simp only [hz]; exact hadj
    · rw [hq_elem_right k (by omega) (by omega), hq_elem_right (k + 1) (by omega) hk]
      have hidx : j + (k + 1 - (i + 1)) = (j + (k - (i + 1))) + 1 := by omega
      simp only [hidx]
      exact hwalk.2 (j + (k - (i + 1))) (by omega)
  have hq_head : q.head? = some u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [hq_elem_left 0 (by omega)]
    exact isWalk_head_getElem G hp (by omega)
  have hq_last : q.getLast? = some v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [hq_elem_right (q.length - 1) (by omega) (by omega)]
    have hidx : j + (q.length - 1 - (i + 1)) = p.length - 1 := by omega
    simp only [hidx]
    exact isWalk_last_getElem G hp (by omega)
  exact ⟨⟨hq_walk, hq_head, hq_last⟩, hq_len⟩

/-- Splicing out a cycle when `p[i] = p[j]` (`i < j`) produces a strictly shorter walk. -/
theorem splice_dup_walk {u v : Fin n} {p : List (Fin n)} (hp : IsWalk G u v p)
    (i j : Nat) (hi : i < j) (hj : j < p.length) (heq : p[i] = p[j]) :
    let q := p.take (i + 1) ++ p.drop (j + 1)
    IsWalk G u v q ∧ q.length = p.length - (j - i) := by
  intro q
  have hwalk := (isWalkList_iff_getElem G p).mp hp.1
  have ht_len : (p.take (i + 1)).length = i + 1 := by
    simp only [List.length_take]; omega
  have hd_len : (p.drop (j + 1)).length = p.length - (j + 1) := List.length_drop
  have hq_len : q.length = p.length - (j - i) := by
    dsimp [q]; rw [List.length_append, ht_len, hd_len]; omega
  have hq_ne : q ≠ [] := by
    intro h; rw [h] at hq_len; simp at hq_len; omega
  have hq_elem_left : ∀ m (hm : m < i + 1), q[m]'(by omega) = p[m]'(by omega) := by
    intro m hm; dsimp [q]; rw [List.getElem_append_left (by omega)]; exact List.getElem_take
  have hq_elem_right : ∀ m (hm1 : i + 1 ≤ m) (hm2 : m < q.length),
      q[m]'hm2 = p[j + 1 + (m - (i + 1))]'(by omega) := by
    intro m hm1 hm2; dsimp [q]; rw [List.getElem_append_right (by omega)]; simp only [ht_len, List.getElem_drop]
  have hq_walk : IsWalkList G q := by
    apply (isWalkList_iff_getElem G q).mpr
    refine ⟨hq_ne, fun k hk => ?_⟩
    have hlt1 : k < i ∨ k = i ∨ i < k := by omega
    rcases hlt1 with hki | heq_ki | hik
    · rw [hq_elem_left k (by omega), hq_elem_left (k + 1) (by omega)]
      exact hwalk.2 k (by omega)
    · subst heq_ki
      rw [hq_elem_left k (by omega), hq_elem_right (k + 1) (by omega) hk]
      have hz : j + 1 + (k + 1 - (k + 1)) = j + 1 := by omega
      simp only [hz, heq]
      exact hwalk.2 j (by omega)
    · rw [hq_elem_right k (by omega) (by omega), hq_elem_right (k + 1) (by omega) hk]
      have hidx : j + 1 + (k + 1 - (i + 1)) = (j + 1 + (k - (i + 1))) + 1 := by omega
      simp only [hidx]
      exact hwalk.2 (j + 1 + (k - (i + 1))) (by omega)
  have hq_head : q.head? = some u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; rw [hq_elem_left 0 (by omega)]; exact isWalk_head_getElem G hp (by omega)
  have hq_last : q.getLast? = some v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    have hcases : j + 1 < p.length ∨ j + 1 = p.length := by omega
    rcases hcases with hlt | hlast_idx
    · rw [hq_elem_right (q.length - 1) (by omega) (by omega)]
      have hidx : j + 1 + (q.length - 1 - (i + 1)) = p.length - 1 := by omega
      simp only [hidx]; exact isWalk_last_getElem G hp (by omega)
    · have hlen_q : q.length = i + 1 := by omega
      rw [hq_elem_left (q.length - 1) (by omega)]
      have hi_eq : q.length - 1 = i := by omega
      simp only [hi_eq, heq]
      have hj_eq : j = p.length - 1 := by omega
      simp only [hj_eq]; exact isWalk_last_getElem G hp (by omega)
  exact ⟨⟨hq_walk, hq_head, hq_last⟩, hq_len⟩

/-- Every shortest walk has no duplicate vertices. -/
theorem shortest_walk_nodup (hconn : Connected G) {u v : Fin n} {p : List (Fin n)}
    (hp : IsWalk G u v p) (hmin : p.length = dist G hconn u v + 1) : p.Nodup :=
  Classical.byContradiction fun hdup => by
    rcases exists_dup_of_not_nodup hdup with ⟨i, j, hij, hj, heq⟩
    have hsp := splice_dup_walk G hp i j hij hj heq
    have hle := dist_min G hconn u v (p.take (i + 1) ++ p.drop (j + 1)) hsp.1
    omega

/-- Every shortest walk is chordless: `G.adj p[i] p[j] = false` whenever `i + 1 < j`. -/
theorem shortest_walk_chordless (hconn : Connected G) {u v : Fin n} {p : List (Fin n)}
    (hp : IsWalk G u v p) (hmin : p.length = dist G hconn u v + 1)
    (i j : Nat) (hij : i + 1 < j) (hj : j < p.length) :
    G.adj p[i] p[j] = false :=
  Classical.byContradiction fun hne => by
    have hadj : G.adj p[i] p[j] = true := by
      cases h : G.adj p[i] p[j]
      · exact absurd h hne
      · rfl
    have hsp := splice_walk G hp i j (by omega) hj hadj
    have hle := dist_min G hconn u v (p.take (i + 1) ++ p.drop j) hsp.1
    omega

end WalkHelpers

section InducedTreeFromPath

variable {n : Nat} (G : FinGraph n)

/-- Reversing a walk list preserves `IsWalkList`. -/
theorem isWalkList_reverse {p : List (Fin n)} (hp : IsWalkList G p) :
    IsWalkList G p.reverse := by
  have hw := (isWalkList_iff_getElem G p).mp hp
  apply (isWalkList_iff_getElem G p.reverse).mpr
  refine ⟨by simp [hw.1], fun k hk => ?_⟩
  have hk_len : k + 1 < p.length := by simpa using hk
  rw [List.getElem_reverse, List.getElem_reverse, G.symm]
  have hidx : p.length - 1 - (k + 1) + 1 = p.length - 1 - k := by omega
  have hbound : p.length - 1 - (k + 1) + 1 < p.length := by omega
  have hadj := hw.2 (p.length - 1 - (k + 1)) hbound
  simpa [hidx] using hadj

/-- Sublist `[i .. j]` of a walk is a walk from `p[i]` to `p[j]`. -/
theorem subwalk_of_le {p : List (Fin n)} (hp : IsWalkList G p)
    (i j : Nat) (hij : i ≤ j) (hj : j < p.length) :
    let sub := (p.drop i).take (j - i + 1)
    IsWalk G (p[i]'(by omega)) (p[j]'hj) sub ∧ ∀ x ∈ sub, x ∈ p := by
  intro sub
  have hw := (isWalkList_iff_getElem G p).mp hp
  have hsub_len : sub.length = j - i + 1 := by
    dsimp [sub]; simp only [List.length_take, List.length_drop]; omega
  have hsub_get : ∀ k (hk : k < sub.length), sub[k] = p[i + k]'(by omega) := by
    intro k hk; dsimp [sub]; rw [List.getElem_take, List.getElem_drop]
  have hsub_walk : IsWalkList G sub := by
    apply (isWalkList_iff_getElem G sub).mpr
    refine ⟨by intro h; rw [h] at hsub_len; simp at hsub_len, fun k hk => ?_⟩
    rw [hsub_get k (by omega), hsub_get (k + 1) hk]
    have hidx : i + (k + 1) = (i + k) + 1 := by omega
    simp only [hidx]
    exact hw.2 (i + k) (by omega)
  have hhead : sub.head? = some (p[i]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; simpa using hsub_get 0 (by omega)
  have hlast : sub.getLast? = some (p[j]'hj) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [hsub_get (sub.length - 1) (by omega)]
    have hidx : i + (sub.length - 1) = j := by omega
    simp only [hidx]
  have hmem : ∀ x ∈ sub, x ∈ p := fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  exact ⟨⟨hsub_walk, hhead, hlast⟩, hmem⟩

/-- Sublist reversed gives a walk from `p[j]` to `p[i]`. -/
theorem subwalk_rev {p : List (Fin n)} (hp : IsWalkList G p)
    (i j : Nat) (hij : i ≤ j) (hj : j < p.length) :
    let sub := ((p.drop i).take (j - i + 1)).reverse
    IsWalk G (p[j]'hj) (p[i]'(by omega)) sub ∧ ∀ x ∈ sub, x ∈ p := by
  intro sub
  have hs := subwalk_of_le G hp i j hij hj
  refine ⟨⟨isWalkList_reverse G hs.1.1, ?_, ?_⟩, fun x hx => hs.2 x (List.mem_reverse.mp hx)⟩
  · rw [List.head?_reverse]; exact hs.1.2.2
  · rw [List.getLast?_reverse]; exact hs.1.2.1

/-- Every chordless `Nodup` walk's vertex set induces a subtree of `G`. -/
theorem chordless_walk_is_induced_tree {p : List (Fin n)}
    (hp : IsWalkList G p) (_hnodup : p.Nodup)
    (hchord : ∀ i j (hij : i + 1 < j) (hj : j < p.length),
      G.adj (p[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hij) hj)) (p[j]'hj) = false) :
    IsInducedTree G (fun x => p.elem x) := by
  have hne : p ≠ [] := isWalkList_ne_nil G hp
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  let S : Fin n → Bool := fun x => p.elem x
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨p[0]'hp_pos, by simp [List.getElem_mem hp_pos]⟩
  · intro u v hu hv
    have hu_mem : u ∈ p := by simpa [S] using hu
    have hv_mem : v ∈ p := by simpa [S] using hv
    rcases mem_iff_exists_getElem.mp hu_mem with ⟨i, hi, rfl⟩
    rcases mem_iff_exists_getElem.mp hv_mem with ⟨j, hj, rfl⟩
    by_cases hij : i ≤ j
    · rcases subwalk_of_le G hp i j hij hj with ⟨hw, hmem⟩
      exact ⟨_, hw, fun x hx => by simp [hmem x hx]⟩
    · have hji : j ≤ i := by omega
      rcases subwalk_rev G hp j i hji hi with ⟨hw, hmem⟩
      exact ⟨_, hw, fun x hx => by simp [hmem x hx]⟩
  · rintro ⟨c, hlen, hcnodup, hcS, hcwalk, hclast⟩
    have hc_mem : ∀ k (hk : k < c.length), ∃ idx, ∃ _ : idx < p.length, p[idx] = c[k] := by
      intro k hk
      have hck : c[k] ∈ p := by
        have := hcS c[k] (List.getElem_mem hk)
        simpa [S] using this
      exact mem_iff_exists_getElem.mp hck
    let f : Nat → Nat := fun k =>
      if hk : k < c.length then Classical.choose (hc_mem k hk) else 0
    have hf_spec : ∀ k (hk : k < c.length), ∃ h : f k < p.length, p[f k] = c[k] := by
      intro k hk
      have h := Classical.choose_spec (hc_mem k hk)
      dsimp [f]; simp only [hk]; exact h
    have hmax_exists : ∃ k0, k0 < c.length ∧ ∀ k, k < c.length → f k ≤ f k0 := by
      have hbd : ∀ m, (∃ k < c.length, f k = m) → m ≤ p.length := by
        rintro m ⟨k, hk, rfl⟩
        exact Nat.le_of_lt (hf_spec k hk).1
      have hbase : (∃ k < c.length, f k = 0) ∨ ∃ m ≤ p.length, (∃ k < c.length, f k = m) :=
        Or.inr ⟨f 0, Nat.le_of_lt (hf_spec 0 (by omega)).1, 0, by omega, rfl⟩
      rcases exists_greatest_le (fun m => ∃ k < c.length, f k = m) p.length hbase hbd with
        ⟨m, ⟨k0, hk0, hfk0⟩, hmmax⟩
      exact ⟨k0, hk0, fun k hk => by rw [hfk0]; exact hmmax (f k) ⟨k, hk, rfl⟩⟩
    rcases hmax_exists with ⟨k0, hk0, hk0_max⟩
    let k_prev := (k0 + c.length - 1) % c.length
    let k_next := (k0 + 1) % c.length
    have hkp_lt : k_prev < c.length := Nat.mod_lt _ (by omega)
    have hkn_lt : k_next < c.length := Nat.mod_lt _ (by omega)
    have hk0_eq_next_prev : k0 = (k_prev + 1) % c.length := by
      dsimp [k_prev]
      by_cases hk0z : k0 = 0
      · subst hk0z
        have h1 : (0 + c.length - 1) % c.length = c.length - 1 := by
          simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : c.length - 1 + 1 = c.length := by omega
        rw [h2, Nat.mod_self]
      · have h1 : (k0 + c.length - 1) % c.length = k0 - 1 := by
          have : k0 + c.length - 1 = (k0 - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : k0 - 1 + 1 = k0 := by omega
        rw [h2, Nat.mod_eq_of_lt hk0]
    have hkp_ne_kn : k_prev ≠ k_next := by
      dsimp [k_prev, k_next]
      by_cases hk0z : k0 = 0
      · subst hk0z
        have h1 : (0 + c.length - 1) % c.length = c.length - 1 := by
          simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (0 + 1) % c.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]; omega
      · have h1 : (k0 + c.length - 1) % c.length = k0 - 1 := by
          have : k0 + c.length - 1 = (k0 - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_cases hk0l : k0 + 1 = c.length
        · rw [hk0l, Nat.mod_self]; omega
        · have h2 : (k0 + 1) % c.length = k0 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h2]; omega
    have hc_adj_step : ∀ a b (ha : a < c.length) (hb : b < c.length),
        b = (a + 1) % c.length → G.adj c[a] c[b] = true := by
      intro a b ha hb hab
      have hcw := (isWalkList_iff_getElem G c).mp hcwalk
      by_cases hlast : a + 1 < c.length
      · have : b = a + 1 := by rw [hab, Nat.mod_eq_of_lt hlast]
        subst this; exact hcw.2 a hlast
      · have ha_eq : a = c.length - 1 := by omega
        have hb_eq : b = 0 := by
          rw [hab, ha_eq]
          have : c.length - 1 + 1 = c.length := by omega
          rw [this, Nat.mod_self]
        subst ha_eq; subst hb_eq
        have hhead : c.head? = some c[0] := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        have hgl : c.getLast? = some c[c.length - 1] := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        exact hclast c[0] c[c.length - 1] hhead hgl
    have hadj_prev : G.adj c[k_prev] c[k0] = true :=
      hc_adj_step k_prev k0 hkp_lt hk0 hk0_eq_next_prev
    have hadj_next : G.adj c[k0] c[k_next] = true :=
      hc_adj_step k0 k_next hk0 hkn_lt rfl
    have hfp := hf_spec k_prev hkp_lt
    have hfn := hf_spec k_next hkn_lt
    have hf0 := hf_spec k0 hk0
    have hadj_p_prev : G.adj (p[f k_prev]'hfp.1) (p[f k0]'hf0.1) = true := by
      rw [hfp.2, hf0.2]; exact hadj_prev
    have hadj_p_next : G.adj (p[f k_next]'hfn.1) (p[f k0]'hf0.1) = true := by
      rw [hfn.2, hf0.2, G.symm]; exact hadj_next
    have hle_prev : f k_prev ≤ f k0 := hk0_max k_prev hkp_lt
    have hle_next : f k_next ≤ f k0 := hk0_max k_next hkn_lt
    have heq_prev : f k_prev + 1 = f k0 := by
      by_cases hlt : f k_prev + 1 < f k0
      · have hf_false := hchord (f k_prev) (f k0) hlt hf0.1
        rw [hadj_p_prev] at hf_false; contradiction
      · by_cases heq : f k_prev = f k0
        · have heq' : (p[f k_prev]'hfp.1) = (p[f k0]'hf0.1) := by simp only [heq]
          rw [heq', G.loopless] at hadj_p_prev; contradiction
        · omega
    have heq_next : f k_next + 1 = f k0 := by
      by_cases hlt : f k_next + 1 < f k0
      · have hf_false := hchord (f k_next) (f k0) hlt hf0.1
        rw [hadj_p_next] at hf_false; contradiction
      · by_cases heq : f k_next = f k0
        · have heq' : (p[f k_next]'hfn.1) = (p[f k0]'hf0.1) := by simp only [heq]
          rw [heq', G.loopless] at hadj_p_next; contradiction
        · omega
    have hf_eq : f k_prev = f k_next := by omega
    have hc_eq : c[k_prev] = c[k_next] := by
      rw [← hfp.2, ← hfn.2]
      simp only [hf_eq]
    have hidx_eq : k_prev = k_next := nodup_getElem_inj hcnodup hkp_lt hkn_lt hc_eq
    exact hkp_ne_kn hidx_eq

/-- Cardinality of `(fun x => p.elem x)` equals `p.length` when `p.Nodup`. -/
theorem subsetCard_elem_eq_length {p : List (Fin n)} (hnodup : p.Nodup) :
    subsetCard (fun x => p.elem x) = p.length := by
  unfold subsetCard
  have h1 : (List.finRange n).countP (fun x => p.elem x) =
      ((List.finRange n).filter (fun x => p.elem x)).length := List.countP_eq_length_filter
  rw [h1]
  have hperm : List.Perm ((List.finRange n).filter (fun x => p.elem x)) p := by
    apply (List.perm_ext_iff_of_nodup (nodup_filter_self _ (List.nodup_finRange n)) hnodup).mpr
    intro x
    simp [List.mem_filter, List.mem_finRange]
  exact hperm.length_eq

end InducedTreeFromPath

section MainTheorems

variable {n : Nat} (G : FinGraph n)

/-- **Core Structural Theorem 1**: For any finite connected graph,
    `diam(G) + 1 ≤ maxInducedTree(G)`. -/
theorem tree_ge_diam_add_one (hn : 0 < n) (hconn : Connected G) :
    diam G hconn + 1 ≤ maxInducedTree G hn := by
  rcases diam_attained G hn hconn with ⟨u, v, huv⟩
  rcases dist_spec G hconn u v with ⟨p, hp, hlen⟩
  have hmin : p.length = dist G hconn u v + 1 := hlen
  have hnodup := shortest_walk_nodup G hconn hp hmin
  have hchord := shortest_walk_chordless G hconn hp hmin
  have htree := chordless_walk_is_induced_tree G hp.1 hnodup hchord
  have hle := le_maxInducedTree G hn (fun x => p.elem x) htree
  rw [subsetCard_elem_eq_length hnodup, hlen, huv] at hle
  exact hle

/-- **Core Structural Theorem 2**: For any finite connected graph,
    `rad(G) + 1 ≤ maxInducedTree(G)`. -/
theorem tree_ge_rad_add_one (hn : 0 < n) (hconn : Connected G) :
    rad G hn hconn + 1 ≤ maxInducedTree G hn :=
  Nat.le_trans (Nat.succ_le_succ (rad_le_diam G hn hconn)) (tree_ge_diam_add_one G hn hconn)

/-- **WOWII Conjecture 84 — Case `δ(G) ≥ 2`**:
    For every finite connected graph with minimum degree at least 2,
    `2 * rad(G) < minDeg(G) * maxInducedTree(G)`. -/
theorem conjecture84_of_minDeg_ge_two (hn : 0 < n) (hconn : Connected G)
    (hdeg : 2 ≤ minDeg G hn) :
    2 * rad G hn hconn < minDeg G hn * maxInducedTree G hn := by
  have htree := tree_ge_rad_add_one G hn hconn
  have h1 : 2 * rad G hn hconn ≤ minDeg G hn * rad G hn hconn :=
    Nat.mul_le_mul_right _ hdeg
  have hpos : 0 < minDeg G hn := Nat.lt_of_lt_of_le (by omega) hdeg
  have h2 : minDeg G hn * rad G hn hconn < minDeg G hn * (rad G hn hconn + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_add_of_pos_right hpos
  have h3 : minDeg G hn * (rad G hn hconn + 1) ≤ minDeg G hn * maxInducedTree G hn :=
    Nat.mul_le_mul_left _ htree
  omega

/-- **WOWII Conjecture 84 — Case `diam(G) + 1 ≥ 2 * rad(G)`**:
    For every finite connected graph with positive minimum degree and `2 * rad(G) ≤ diam(G) + 1`,
    WOWII Conjecture 84 holds. -/
theorem conjecture84_of_diam_ge (hn : 0 < n) (hconn : Connected G)
    (hdeg : 1 ≤ minDeg G hn) (hdiam : 2 * rad G hn hconn ≤ diam G hconn + 1) :
    2 * rad G hn hconn ≤ minDeg G hn * maxInducedTree G hn := by
  have htree := tree_ge_diam_add_one G hn hconn
  have h1 : diam G hconn + 1 ≤ 1 * maxInducedTree G hn := by simpa using htree
  have h2 : 1 * maxInducedTree G hn ≤ minDeg G hn * maxInducedTree G hn :=
    Nat.mul_le_mul_right _ hdeg
  omega

/-- **Core Reduction Theorem (Necessary Conditions for Any Counterexample)**:
    Any finite connected graph with positive minimum degree violating WOWII Conjecture 84
    must satisfy `minDeg G = 1`, `diam G + 2 ≤ 2 * rad G`, and `2 ≤ rad G`. -/
theorem conjecture84_counterexample_necessary_conditions (hn : 0 < n) (hconn : Connected G)
    (hdeg : 1 ≤ minDeg G hn)
    (hviol : minDeg G hn * maxInducedTree G hn < 2 * rad G hn hconn) :
    minDeg G hn = 1 ∧ diam G hconn + 2 ≤ 2 * rad G hn hconn ∧ 2 ≤ rad G hn hconn := by
  have hmd1 : minDeg G hn = 1 :=
    Classical.byContradiction fun hne => by
      have hge2 : 2 ≤ minDeg G hn := by omega
      have hok := conjecture84_of_minDeg_ge_two G hn hconn hge2
      omega
  have hdiam : diam G hconn + 2 ≤ 2 * rad G hn hconn :=
    Classical.byContradiction fun hnot => by
      have hge : 2 * rad G hn hconn ≤ diam G hconn + 1 := by omega
      have hok := conjecture84_of_diam_ge G hn hconn hdeg hge
      omega
  have hrad2 : 2 ≤ rad G hn hconn :=
    Classical.byContradiction fun hlt2 => by
      have hr_le1 : rad G hn hconn ≤ 1 := by omega
      have htree := tree_ge_rad_add_one G hn hconn
      rw [hmd1] at hviol
      omega
  exact ⟨hmd1, hdiam, hrad2⟩

theorem listMin_mem_or_init (a : Nat) (l : List Nat) :
    listMin a l = a ∨ listMin a l ∈ l := by
  induction l generalizing a with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [listMin]
    rcases ih (Nat.min a x) with h | h
    · rw [h]
      by_cases hax : a ≤ x
      · left; simp [Nat.min_eq_left hax]
      · right; simp [Nat.min_eq_right (Nat.le_of_not_le hax)]
    · right; exact List.mem_cons_of_mem x h

theorem minDeg_attained (hn : 0 < n) : ∃ v : Fin n, degree G v = minDeg G hn := by
  unfold minDeg
  rcases listMin_mem_or_init (degree G ⟨0, hn⟩) ((List.finRange n).map (degree G)) with h0 | hmem
  · exact ⟨⟨0, hn⟩, h0.symm⟩
  · rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv⟩

theorem exists_unique_of_countP_eq_one {α : Type} (p : α → Bool) (l : List α)
    (hl : l.countP p = 1) : ∃ w ∈ l, p w = true ∧ ∀ x ∈ l, p x = true → x = w := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    simp only [List.countP_cons] at hl
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ite_false, Nat.add_zero] at hl
      rcases ih hl with ⟨w, hw_mem, hw_p, hw_uniq⟩
      refine ⟨w, List.mem_cons_of_mem a hw_mem, hw_p, fun x hx hpx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · rw [hpa] at hpx; contradiction
      · exact hw_uniq x hxt hpx
    · simp only [hpa, ite_true] at hl
      have ht0 : t.countP p = 0 := by omega
      have ht_false : ∀ x ∈ t, p x = false := by
        clear ih hl hpa
        induction t with
        | nil => intro x hx; contradiction
        | cons b r ihr =>
          simp only [List.countP_cons] at ht0
          intro x hx
          simp only [List.mem_cons] at hx
          cases hpb : p b
          · simp only [hpb, Bool.false_eq_true, ite_false, Nat.add_zero] at ht0
            rcases hx with rfl | hxr
            · exact hpb
            · exact ihr ht0 x hxr
          · simp only [hpb, ite_true] at ht0; omega
      refine ⟨a, by simp, hpa, fun x hx hpx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · rfl
      · rw [ht_false x hxt] at hpx; contradiction

/-- **Radius-Diameter Separation under `δ(G) = 1`**:
    If `G` is connected with `minDeg G = 1` and `2 ≤ diam G`, then the unique neighbor `w`
    of any degree-1 vertex has eccentricity at most `diam G - 1`, so `rad G + 1 ≤ diam G`. -/
theorem diam_ge_rad_add_one_of_minDeg_eq_one (hn : 0 < n) (hconn : Connected G)
    (hmd : minDeg G hn = 1) (hdiam2 : 2 ≤ diam G hconn) :
    rad G hn hconn + 1 ≤ diam G hconn := by
  rcases minDeg_attained G hn with ⟨v, hv⟩
  rw [hmd] at hv
  unfold degree at hv
  rcases exists_unique_of_countP_eq_one (fun x => G.adj v x) (List.finRange n) hv with
    ⟨w, _, hvw, hw_uniq⟩
  have huniq : ∀ x : Fin n, G.adj v x = true → x = w := fun x hx =>
    hw_uniq x (List.mem_finRange x) hx
  have hecc_w : ecc G hconn w ≤ diam G hconn - 1 := by
    rcases ecc_attained G hconn w with ⟨z, hz⟩
    rw [← hz]
    by_cases hzv : z = v
    · have hwalk : IsWalk G w z [w, z] := by
        refine ⟨⟨by rw [hzv, G.symm]; exact hvw, trivial⟩, rfl, rfl⟩
      have hmin := dist_min G hconn w z [w, z] hwalk
      simp only [List.length_cons, List.length_nil] at hmin
      omega
    · rcases dist_spec G hconn v z with ⟨p, hp, hlen⟩
      have hvz_ge1 : 1 ≤ dist G hconn v z := by
        exact Classical.byContradiction fun h0 => by
          have hdz : dist G hconn v z = 0 := by omega
          rw [hdz] at hlen
          have hu0 : p[0]'(by omega) = v := isWalk_head_getElem G hp (by omega)
          have hl0 : p[p.length - 1]'(by omega) = z := isWalk_last_getElem G hp (by omega)
          have h0_eq : p.length - 1 = 0 := by omega
          simp only [h0_eq, hu0] at hl0
          exact hzv hl0.symm
      have hw_p := (isWalkList_iff_getElem G p).mp hp.1
      have hp0 : p[0]'(by omega) = v := isWalk_head_getElem G hp (by omega)
      have hp1_adj : G.adj v (p[1]'(by omega)) = true := by
        have hadj0 := hw_p.2 0 (by omega)
        simp only [hp0] at hadj0
        exact hadj0
      have hp1_w : p[1]'(by omega) = w := huniq _ hp1_adj
      have htail_walk : IsWalk G w z p.tail := by
        cases p with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil => simp at hlen; omega
          | cons b r =>
            have hp1_eq : (a :: b :: r)[1] = b := rfl
            have hb_w : b = w := by simpa [hp1_eq] using hp1_w
            have hwt : IsWalkList G (b :: r) := hp.1.2
            have hhead_t : (b :: r).head? = some w := by simp [hb_w]
            have hlast_t : (b :: r).getLast? = some z := by
              have hgl := hp.2.2
              simpa [List.getLast?] using hgl
            exact ⟨hwt, hhead_t, hlast_t⟩
      have hmin_wz := dist_min G hconn w z p.tail htail_walk
      have htail_len : p.tail.length = dist G hconn v z := by
        rw [List.length_tail, hlen]; omega
      have hvz_diam : dist G hconn v z ≤ diam G hconn :=
        Nat.le_trans (dist_le_ecc G hconn v z) (ecc_le_diam G hconn v)
      omega
  have hrad_le := rad_le_ecc G hn hconn w
  omega

/-- **WOWII Conjecture 84 — Complete Resolution for `rad(G) ≤ 2`**:
    Every finite connected graph with positive minimum degree and `rad(G) ≤ 2`
    satisfies WOWII Conjecture 84. -/
theorem conjecture84_of_rad_le_two (hn : 0 < n) (hconn : Connected G)
    (hdeg : 1 ≤ minDeg G hn) (hrad : rad G hn hconn ≤ 2) :
    2 * rad G hn hconn ≤ minDeg G hn * maxInducedTree G hn := by
  by_cases hmd2 : 2 ≤ minDeg G hn
  · exact Nat.le_of_lt (conjecture84_of_minDeg_ge_two G hn hconn hmd2)
  · have hmd1 : minDeg G hn = 1 := by omega
    by_cases hrad1 : rad G hn hconn ≤ 1
    · have htree := tree_ge_rad_add_one G hn hconn
      rw [hmd1]; omega
    · have hrad2 : rad G hn hconn = 2 := by omega
      have hdiam2 : 2 ≤ diam G hconn := by
        have := rad_le_diam G hn hconn; omega
      have hsep := diam_ge_rad_add_one_of_minDeg_eq_one G hn hconn hmd1 hdiam2
      have htree := tree_ge_diam_add_one G hn hconn
      rw [hmd1]; omega

/-- **Strengthened Core Reduction Theorem**:
    Any finite connected graph with positive minimum degree violating WOWII Conjecture 84
    must satisfy `minDeg G = 1`, `diam G + 2 ≤ 2 * rad G`, and `3 ≤ rad G`. -/
theorem conjecture84_counterexample_necessary_conditions_strong (hn : 0 < n) (hconn : Connected G)
    (hdeg : 1 ≤ minDeg G hn)
    (hviol : minDeg G hn * maxInducedTree G hn < 2 * rad G hn hconn) :
    minDeg G hn = 1 ∧ diam G hconn + 2 ≤ 2 * rad G hn hconn ∧ 3 ≤ rad G hn hconn := by
  have hbase := conjecture84_counterexample_necessary_conditions G hn hconn hdeg hviol
  have hrad3 : 3 ≤ rad G hn hconn :=
    Classical.byContradiction fun hlt3 => by
      have hle2 : rad G hn hconn ≤ 2 := by omega
      have hok := conjecture84_of_rad_le_two G hn hconn hdeg hle2
      omega
  exact ⟨hbase.1, hbase.2.1, hrad3⟩

end MainTheorems

end WowConjecture84
