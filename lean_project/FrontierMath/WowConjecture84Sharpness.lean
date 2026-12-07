import FrontierMath.WowConjecture84Proofs

namespace WowConjecture84

open Classical

section SharpnessC4Pendant

/-- The 5-vertex extremal graph `C4 + pendant`:
    Vertices `0, 1, 2, 3` form a 4-cycle `0-1-2-3-0`, and vertex `4` is a pendant attached to `0`. -/
def c4pAdj (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 0 | 0, 3 => true
  | 0, 4 | 4, 0 => true
  | _, _ => false

def C4Pendant : FinGraph 5 where
  adj := c4pAdj
  symm := by decide
  loopless := by decide

theorem c4p_minDeg : minDeg C4Pendant (by decide) = 1 := by decide

theorem fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; left; rfl
  | 4 => right; right; right; right; rfl

/-- Walk from any vertex `u : Fin 5` to `0`. -/
def walkToZero : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [1, 0]
  | ⟨2, _⟩ => [2, 1, 0]
  | ⟨3, _⟩ => [3, 0]
  | ⟨4, _⟩ => [4, 0]

/-- Walk from `0` to any vertex `v : Fin 5`. -/
def walkFromZero : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [0, 1]
  | ⟨2, _⟩ => [0, 1, 2]
  | ⟨3, _⟩ => [0, 3]
  | ⟨4, _⟩ => [0, 4]

theorem walkToZero_valid (u : Fin 5) : IsWalk C4Pendant u 0 (walkToZero u) := by
  rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [walkToZero, IsWalkList], rfl, rfl⟩
  · exact ⟨by simp [walkToZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkToZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkToZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkToZero, IsWalkList]; decide, rfl, rfl⟩

theorem walkFromZero_valid (v : Fin 5) : IsWalk C4Pendant 0 v (walkFromZero v) := by
  rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [walkFromZero, IsWalkList], rfl, rfl⟩
  · exact ⟨by simp [walkFromZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkFromZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkFromZero, IsWalkList]; decide, rfl, rfl⟩
  · exact ⟨by simp [walkFromZero, IsWalkList]; decide, rfl, rfl⟩

theorem isWalk_append_mid {n : Nat} {G : FinGraph n} {u m v : Fin n}
    {p q : List (Fin n)} (hp : IsWalk G u m p) (hq : IsWalk G m v q) :
    IsWalk G u v (p ++ q.tail) := by
  have hp_w := (isWalkList_iff_getElem G p).mp hp.1
  have hq_w := (isWalkList_iff_getElem G q).mp hq.1
  have hp_pos : 0 < p.length := by cases p with | nil => exact absurd rfl hp_w.1 | cons _ _ => simp
  have hq_pos : 0 < q.length := by cases q with | nil => exact absurd rfl hq_w.1 | cons _ _ => simp
  have hq_tail_len : q.tail.length = q.length - 1 := List.length_tail
  have hres_ne : p ++ q.tail ≠ [] := by
    intro h
    have : (p ++ q.tail).length = 0 := by rw [h]; rfl
    rw [List.length_append] at this
    omega
  have hp_last : p[p.length - 1] = m := isWalk_last_getElem G hp hp_pos
  have hq_head : q[0] = m := isWalk_head_getElem G hq hq_pos
  have hq_tail_get : ∀ k (hk : k < q.tail.length), q.tail[k] = q[k + 1]'(by omega) := by
    intro k hk
    cases q with
    | nil => simp at hq_pos
    | cons a t => simp
  have hwalk : IsWalkList G (p ++ q.tail) := by
    apply (isWalkList_iff_getElem G (p ++ q.tail)).mpr
    refine ⟨hres_ne, fun k hk => ?_⟩
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < p.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hp_w.2 k h1
    · by_cases h2 : k < p.length
      · have hk_eq : k = p.length - 1 := by omega
        subst hk_eq
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hz : p.length - 1 + 1 - p.length = 0 := by omega
        simp only [hz]
        rw [hq_tail_get 0 (by omega), hp_last, ← hq_head]
        exact hq_w.2 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        rw [hq_tail_get (k - p.length) (by omega), hq_tail_get (k + 1 - p.length) (by omega)]
        have hidx : k + 1 - p.length + 1 = (k - p.length + 1) + 1 := by omega
        simp only [hidx]
        exact hq_w.2 (k - p.length + 1) (by omega)
  have hhead : (p ++ q.tail).head? = some u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_append]; omega)]
    congr 1
    rw [List.getElem_append_left hp_pos]
    exact isWalk_head_getElem G hp hp_pos
  have hlast : (p ++ q.tail).getLast? = some v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_append]; omega)]
    congr 1
    by_cases hqt : q.tail = []
    · have hq1 : q.length = 1 := by
        rw [hqt] at hq_tail_len; simp at hq_tail_len; omega
      have hlen_app : (p ++ q.tail).length - 1 = p.length - 1 := by
        rw [hqt, List.append_nil]
      simp only [hlen_app]
      rw [List.getElem_append_left (by omega), hp_last, ← hq_head]
      have hql : q.length - 1 = 0 := by omega
      have hql_elem : q[0] = q[q.length - 1] := by simp only [hql]
      rw [hql_elem]
      exact isWalk_last_getElem G hq hq_pos
    · have hqt_pos : 0 < q.tail.length := by
        cases hqt' : q.tail with
        | nil => exact absurd hqt' hqt
        | cons _ _ => simp
      have hlen_app : (p ++ q.tail).length - 1 = p.length + (q.tail.length - 1) := by
        rw [List.length_append]; omega
      simp only [hlen_app]
      rw [List.getElem_append_right (by omega)]
      have hsub : p.length + (q.tail.length - 1) - p.length = q.tail.length - 1 := by omega
      simp only [hsub]
      rw [hq_tail_get (q.tail.length - 1) (by omega)]
      have hidx : q.tail.length - 1 + 1 = q.length - 1 := by omega
      simp only [hidx]
      exact isWalk_last_getElem G hq hq_pos
  exact ⟨hwalk, hhead, hlast⟩

theorem c4p_connected : Connected C4Pendant := fun u v =>
  ⟨_, isWalk_append_mid (walkToZero_valid u) (walkFromZero_valid v)⟩

/-- Helper: if `u ≠ v` and `G.adj u v = false`, then `2 ≤ dist G hconn u v`. -/
theorem dist_ge_two_of_nonadj {n : Nat} {G : FinGraph n} (hconn : Connected G)
    {u v : Fin n} (hne : u ≠ v) (hnadj : G.adj u v = false) :
    2 ≤ dist G hconn u v := by
  rcases dist_spec G hconn u v with ⟨p, hp, hlen⟩
  have hw := (isWalkList_iff_getElem G p).mp hp.1
  have h1 : p.length ≠ 1 := by
    intro hp1
    have hu : p[0]'(by omega) = u := isWalk_head_getElem G hp (by omega)
    have hv : p[p.length - 1]'(by omega) = v := isWalk_last_getElem G hp (by omega)
    have h0 : p.length - 1 = 0 := by omega
    simp only [h0, hu] at hv
    exact hne hv
  have h2 : p.length ≠ 2 := by
    intro hp2
    have hu : p[0]'(by omega) = u := isWalk_head_getElem G hp (by omega)
    have hv_last : p[p.length - 1]'(by omega) = v := isWalk_last_getElem G hp (by omega)
    have h1_idx : p.length - 1 = 1 := by omega
    have hv : p[1]'(by omega) = v := by simp only [h1_idx] at hv_last; exact hv_last
    have hadj : G.adj (p[0]'(by omega)) (p[1]'(by omega)) = true := hw.2 0 (by omega)
    rw [hu, hv, hnadj] at hadj
    contradiction
  omega

theorem c4p_rad : rad C4Pendant (by decide) c4p_connected = 2 := by
  apply Nat.le_antisymm
  · apply Nat.le_trans (rad_le_ecc C4Pendant (by decide) c4p_connected 0)
    unfold ecc
    have hd_all : ∀ v : Fin 5, dist C4Pendant c4p_connected 0 v ≤ 2 := by
      intro v
      have hmin := dist_min C4Pendant c4p_connected 0 v (walkFromZero v) (walkFromZero_valid v)
      rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;>
        · simp [walkFromZero] at hmin; omega
    have hmax_le : ∀ (a : Nat) (l : List Nat), a ≤ 2 → (∀ x ∈ l, x ≤ 2) → listMax a l ≤ 2 := by
      intro a l ha hl
      induction l generalizing a with
      | nil => exact ha
      | cons y ys ih =>
        apply ih
        · exact Nat.max_le.mpr ⟨ha, hl y (by simp)⟩
        · intro x hx; exact hl x (List.mem_cons_of_mem y hx)
    apply hmax_le 0 _ (by omega)
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact hd_all v
  · have hecc_ge2 : ∀ u : Fin 5, 2 ≤ ecc C4Pendant c4p_connected u := by
      intro u
      have witness : ∃ v : Fin 5, u ≠ v ∧ C4Pendant.adj u v = false := by
        rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
      rcases witness with ⟨v, hne, hnadj⟩
      exact Nat.le_trans (dist_ge_two_of_nonadj c4p_connected hne hnadj)
        (dist_le_ecc C4Pendant c4p_connected u v)
    unfold rad
    have hmin_ge2 : ∀ (a : Nat) (l : List Nat), 2 ≤ a → (∀ x ∈ l, 2 ≤ x) → 2 ≤ listMin a l := by
      intro a l ha hl
      induction l generalizing a with
      | nil => exact ha
      | cons y ys ih =>
        apply ih
        · exact Nat.le_min.mpr ⟨ha, hl y (by simp)⟩
        · intro x hx; exact hl x (List.mem_cons_of_mem y hx)
    apply hmin_ge2 _ _ (hecc_ge2 _)
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact hecc_ge2 u

theorem c4p_only_zero_nbr (x y : Fin 5)
    (hx : (x != 2) = true) (hy : (y != 2) = true) (hx0 : x ≠ 0)
    (hadj : C4Pendant.adj x y = true) : y = 0 := by
  revert hx hy hx0 hadj
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
  decide

theorem c4p_tree : maxInducedTree C4Pendant (by decide) = 4 := by
  apply Nat.le_antisymm
  · have hbound : ∀ S : Fin 5 → Bool, IsInducedTree C4Pendant S → subsetCard S ≤ 4 := by
      intro S hS
      exact Classical.byContradiction fun hgt => by
        have hge5 : 5 ≤ subsetCard S := Nat.lt_of_not_le hgt
        have hall : ∀ x : Fin 5, S x = true := by
          intro x
          exact Classical.byContradiction fun hfalse => by
            have hxf : S x = false := Bool.eq_false_iff.mpr hfalse
            have hle4 : (List.finRange 5).countP S ≤ 4 := by
              have hsub : ∀ y ∈ (List.finRange 5).filter S, y ∈ (List.finRange 5).erase x := by
                intro y hy
                rw [List.mem_filter] at hy
                have hne : y ≠ x := fun h => by rw [h, hxf] at hy; simp at hy
                exact (List.mem_erase_of_ne hne).mpr hy.1
              have hperm_len : ((List.finRange 5).filter S).length ≤ ((List.finRange 5).erase x).length := by
                have hnd : ((List.finRange 5).filter S).Nodup := nodup_filter_self S (List.nodup_finRange 5)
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
                exact hsub_len _ _ hnd hsub
              have herase : ((List.finRange 5).erase x).length = 4 := by
                rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange]
              rw [← List.countP_eq_length_filter] at hperm_len
              omega
            unfold subsetCard at hge5
            omega
        apply hS.2.2
        refine ⟨[0, 1, 2, 3], by decide, by decide, fun x _ => hall x, ?_, ?_⟩
        · simp [IsWalkList]; decide
        · intro u v hu hv
          simp [List.head?] at hu; simp [List.getLast?] at hv
          subst hu; subst hv; decide
    have hspec := (Classical.choose_spec (maxInducedTree_exists C4Pendant (by decide))).1
    rcases hspec with ⟨S, hS, hcard⟩
    unfold maxInducedTree
    rw [← hcard]
    exact hbound S hS
  · let S : Fin 5 → Bool := fun x => x != 2
    have hcard : subsetCard S = 4 := by decide
    have htree : IsInducedTree C4Pendant S := by
      refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · intro u v hu hv
        have hu_ne2 : u ≠ 2 := by simpa [S] using hu
        have hv_ne2 : v ≠ 2 := by simpa [S] using hv
        have walkS_to0 : ∀ x : Fin 5, x ≠ 2 →
            ∃ p, IsWalk C4Pendant x 0 p ∧ ∀ y ∈ p, S y = true := by
          intro x hx
          rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
          · exact ⟨[0], ⟨by simp [IsWalkList], rfl, rfl⟩, by decide⟩
          · exact ⟨[1, 0], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
          · exact absurd rfl hx
          · exact ⟨[3, 0], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
          · exact ⟨[4, 0], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
        have walkS_from0 : ∀ x : Fin 5, x ≠ 2 →
            ∃ p, IsWalk C4Pendant 0 x p ∧ ∀ y ∈ p, S y = true := by
          intro x hx
          rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
          · exact ⟨[0], ⟨by simp [IsWalkList], rfl, rfl⟩, by decide⟩
          · exact ⟨[0, 1], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
          · exact absurd rfl hx
          · exact ⟨[0, 3], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
          · exact ⟨[0, 4], ⟨by simp [IsWalkList]; decide, rfl, rfl⟩, by decide⟩
        rcases walkS_to0 u hu_ne2 with ⟨p1, hp1, hs1⟩
        rcases walkS_from0 v hv_ne2 with ⟨p2, hp2, hs2⟩
        refine ⟨p1 ++ p2.tail, isWalk_append_mid hp1 hp2, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hs1 y hy1
        · exact hs2 y (List.mem_of_mem_tail hy2)
      · rintro ⟨c, hlen, hcnodup, hcS, hcwalk, hclast⟩
        have hcw := (isWalkList_iff_getElem C4Pendant c).mp hcwalk
        have hex_nz : ∃ k, ∃ hk : k < c.length, c[k] ≠ 0 :=
          Classical.byContradiction fun hno => by
            have hc0 : ∀ k (hk : k < c.length), c[k] = 0 := fun k hk =>
              Classical.byContradiction fun hne => hno ⟨k, hk, hne⟩
            have heq01 : c[0]'(by omega) = c[1]'(by omega) := by
              rw [hc0 0 (by omega), hc0 1 (by omega)]
            have h01 := nodup_getElem_inj hcnodup (by omega) (by omega) heq01
            omega
        rcases hex_nz with ⟨k0, hk0, hck0_ne0⟩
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
            b = (a + 1) % c.length → C4Pendant.adj c[a] c[b] = true := by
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
        have hadj_prev : C4Pendant.adj c[k0] c[k_prev] = true := by
          rw [C4Pendant.symm]; exact hc_adj_step k_prev k0 hkp_lt hk0 hk0_eq_next_prev
        have hadj_next : C4Pendant.adj c[k0] c[k_next] = true :=
          hc_adj_step k0 k_next hk0 hkn_lt rfl
        have hck0_S : S c[k0] = true := hcS c[k0] (List.getElem_mem hk0)
        have hkp_S : S c[k_prev] = true := hcS c[k_prev] (List.getElem_mem hkp_lt)
        have hkn_S : S c[k_next] = true := hcS c[k_next] (List.getElem_mem hkn_lt)
        have hp0 : c[k_prev] = 0 := c4p_only_zero_nbr c[k0] c[k_prev] hck0_S hkp_S hck0_ne0 hadj_prev
        have hn0 : c[k_next] = 0 := c4p_only_zero_nbr c[k0] c[k_next] hck0_S hkn_S hck0_ne0 hadj_next
        have hc_eq : c[k_prev] = c[k_next] := by rw [hp0, hn0]
        exact hkp_ne_kn (nodup_getElem_inj hcnodup hkp_lt hkn_lt hc_eq)
    rw [← hcard]
    exact le_maxInducedTree C4Pendant (by decide) S htree

/-- **Sharpness Theorem**: On `C4Pendant`, equality holds in WOWII Conjecture 84:
    `2 * rad(G) = minDeg(G) * maxInducedTree(G)`. -/
theorem conjecture84_sharp_C4_pendant :
    2 * rad C4Pendant (by decide) c4p_connected =
      minDeg C4Pendant (by decide) * maxInducedTree C4Pendant (by decide) := by
  rw [c4p_rad, c4p_minDeg, c4p_tree]

end SharpnessC4Pendant

end WowConjecture84
