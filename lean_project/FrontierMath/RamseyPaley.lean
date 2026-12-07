import FrontierMath.FiniteFieldChar

/-!
# Ramsey Theory × Strongly Regular Graphs × Finite Field Character Sums

This module transfers the finite-field character theory (`FiniteFieldChar.lean`) into
Extremal Graph Theory & Ramsey Theory in pure Lean 4.36.0 (zero Mathlib, zero `sorry`,
standard axioms only), proving:
1. `paleyGraph_regular`, `paleyGraph_self_complementary`, & `paleyGraph_srg_common_neighbors`:
   For **every** prime `p ≡ 1 (mod 4)`, `paleyGraph p` is a `(p, (p-1)/2, (p-5)/4, (p-1)/4)`
   self-complementary strongly regular graph.
2. `handshaking_even`: Handshaking parity lemma (`2 ∣ ∑ deg(v)`).
3. `ramsey_erdos_szekeres` & `ramsey_parity_bound`: Erdős–Szekeres Ramsey recurrence and
   handshaking parity tightening (`R(3,4) ≤ 9`, `R(3,3) ≤ 6`, `R(4,4) ≤ 18`).
4. `ramsey_3_3_exact` & `ramsey_4_4_exact`: Exact classical Ramsey theorems
   `R(3, 3) = 6` (via `P(5)`) and `R(4, 4) = 18` (via `P(17)`).
-/

namespace RamseyPaley

open FiniteFieldChar

/-- Finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := (u != v) && !G.adj u v
  loopless v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h), G.symm u v]

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

def commonNeighbors {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => G.adj u w && G.adj v w)).length

def HasClique {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ S.length = k ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

def HasIndep {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  HasClique (complement G) k

def RamseyUpper (n s t : Nat) : Prop :=
  ∀ G : SimpleGraph n, HasClique G s ∨ HasIndep G t

/-! ## Part 1: Paley Strongly Regular Graph (`p ≡ 1 (mod 4)`) -/

private theorem mod_diff_ne_zero {p a b : Nat} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a + p - b) % p ≠ 0 := by
  intro hz
  rcases Nat.dvd_of_mod_eq_zero hz with ⟨q, hq⟩
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => omega
    | succ q =>
      have : p * (q + 1 + 1) ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
      omega

private theorem nodup_getElem_inj {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: t, hn, 0, j + 1, hi, hj, heq => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hn).1
    have hmem : t[j]'(by simp at hj; omega) ∈ t := List.getElem_mem _
    have hget : (a :: t)[j + 1]'hj = t[j]'(by simp at hj; omega) := rfl
    have h0 : (a :: t)[0]'hi = a := rfl
    rw [← hget, ← heq, h0] at hmem
    exact absurd hmem ha_not
  | a :: t, hn, i + 1, 0, hi, hj, heq => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hn).1
    have hmem : t[i]'(by simp at hi; omega) ∈ t := List.getElem_mem _
    have hget : (a :: t)[i + 1]'hi = t[i]'(by simp at hi; omega) := rfl
    have h0 : (a :: t)[0]'hj = a := rfl
    rw [← hget, heq, h0] at hmem
    exact absurd hmem ha_not
  | _ :: t, hn, i + 1, j + 1, hi, hj, heq => by
    have ht : t.Nodup := (List.nodup_cons.mp hn).2
    have h := nodup_getElem_inj ht (by simp at hi; omega) (by simp at hj; omega) heq
    omega

private theorem chi_diff_symm {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    {u v : Nat} (hu : u < p) (hv : v < p) :
    chi p ((v + p - u) % p) = chi p ((u + p - v) % p) := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  have hpos1 : chi p (p - 1) = 1 := chi_neg_one_of_mod4_eq1 hp hp4
  have hsum_2p : (u + p - v) + (v + p - u) = 2 * p := by omega
  have hmul_neg : ((p - 1) * (v + p - u)) % p = (u + p - v) % p := by
    have h1 : (p - 1) * (v + p - u) + (v + p - u) = p * (v + p - u) := by
      simp only [Nat.sub_mul, Nat.one_mul]
      have : v + p - u ≤ p * (v + p - u) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h2 : ((p - 1) * (v + p - u) + (v + p - u)) % p = 0 := by rw [h1, Nat.mul_mod_right]
    have h3 : ((u + p - v) + (v + p - u)) % p = 0 := by rw [hsum_2p, Nat.mul_mod_left]
    rw [Nat.add_mod ((p - 1) * (v + p - u))] at h2
    rw [Nat.add_mod (u + p - v)] at h3
    let a := ((p - 1) * (v + p - u)) % p
    let b := (u + p - v) % p
    let d := (v + p - u) % p
    have ha : a < p := Nat.mod_lt _ (by omega)
    have hb : b < p := Nat.mod_lt _ (by omega)
    have hd : d < p := Nat.mod_lt _ (by omega)
    change (a + d) % p = 0 at h2
    change (b + d) % p = 0 at h3
    by_cases hd0 : d = 0
    · rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h2
      rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt hb] at h3
      exact h2.trans h3.symm
    · have hge1 : p ≤ a + d := by
        by_cases hlt : a + d < p
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · omega
      have hge2 : p ≤ b + d := by
        by_cases hlt : b + d < p
        · rw [Nat.mod_eq_of_lt hlt] at h3; omega
        · omega
      have h1' : a + d = p + (a + d - p) := by omega
      have h2' : b + d = p + (b + d - p) := by omega
      rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
      rw [h2', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3
      omega
  rw [← hmul_neg, chi_mod p ((p - 1) * (v + p - u)), chi_mul hp hodd, hpos1, Int.one_mul, chi_mod]

private theorem isQuadRes_diff_symm {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    {u v : Nat} (hu : u < p) (hv : v < p) (hne : u ≠ v) :
    isQuadRes p ((v + p - u) % p) = isQuadRes p ((u + p - v) % p) := by
  have hchi := chi_diff_symm hp hp4 hu hv
  have hne1 : (v + p - u) % p ≠ 0 := mod_diff_ne_zero hv hu (Ne.symm hne)
  have hne2 : (u + p - v) % p ≠ 0 := mod_diff_ne_zero hu hv hne
  cases h1 : isQuadRes p ((v + p - u) % p) <;> cases h2 : isQuadRes p ((u + p - v) % p) <;>
    simp [chi, hne1, hne2, h1, h2] at hchi ⊢

/-- Paley graph `P(p)` for prime `p ≡ 1 (mod 4)`. -/
def paleyGraph (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) : SimpleGraph p where
  adj u v := (u != v) && isQuadRes p ((v.val + p - u.val) % p)
  loopless v := by simp
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have h1 : (u != v) = true := bne_iff_ne.mpr huv
      have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm huv)
      simp only [h1, h2, Bool.true_and]
      exact isQuadRes_diff_symm hp hp4 u.isLt v.isLt hne

/-- Theorem 1: `paleyGraph p` is `(p - 1) / 2`-regular. -/
theorem paleyGraph_regular {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1) (v : Fin p) :
    deg (paleyGraph p hp hp4) v = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  unfold deg
  let N := (List.finRange p).filter (fun u => (paleyGraph p hp hp4).adj v u)
  let f : Fin p → Nat := fun u => (u.val + p - v.val) % p
  have hinj : ∀ x ∈ N, ∀ y ∈ N, f x = f y → x = y := by
    intro x _ y _ hfeq
    dsimp only [f] at hfeq
    apply Fin.ext
    have hxlt := x.isLt
    have hylt := y.isLt
    by_cases hxp : x.val + p - v.val < p <;> by_cases hyp : y.val + p - v.val < p
    · rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hfeq; omega
    · have h1 : y.val + p - v.val = p + (y.val - v.val) := by omega
      rw [Nat.mod_eq_of_lt hxp, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hfeq; omega
    · have h1 : x.val + p - v.val = p + (x.val - v.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyp] at hfeq; omega
    · have h1 : x.val + p - v.val = p + (x.val - v.val) := by omega
      have h2 : y.val + p - v.val = p + (y.val - v.val) := by omega
      rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hfeq; omega
  have hmem : ∀ u ∈ N, f u ∈ qrList p := by
    intro u hu
    dsimp only [N] at hu
    rw [List.mem_filter] at hu
    have hadj := hu.2
    dsimp only [paleyGraph] at hadj
    rw [Bool.and_eq_true] at hadj
    have hne : v ≠ u := by
      have := bne_iff_ne.mp hadj.1
      exact this
    have hne0 : 0 < f u ∧ f u < p := by
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      dsimp only [f]
      have hnz := mod_diff_ne_zero u.isLt v.isLt (fun h => hne (Fin.ext h.symm))
      omega
    unfold qrList
    rw [List.mem_filter, mem_nzList_iff (by omega)]
    exact ⟨hne0, hadj.2⟩
  have hsurj : ∀ a ∈ qrList p, a ∈ N.map f := by
    intro a ha
    unfold qrList at ha
    rw [List.mem_filter, mem_nzList_iff (by omega)] at ha
    let uval := (v.val + a) % p
    have hu_lt : uval < p := Nat.mod_lt _ (by omega)
    let u : Fin p := ⟨uval, hu_lt⟩
    have hfu : f u = a := by
      dsimp only [f, u, uval]
      by_cases hlt : v.val + a < p
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : v.val + a + p - v.val = p + a := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt ha.1.2]
      · have h1 : v.val + a = p + (v.val + a - p) := by omega
        have halt : a < p := ha.1.2
        have hvlt : v.val < p := v.isLt
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v.val + a - p < p)]
        have h2 : (v.val + a - p) + p - v.val = a := by omega
        rw [h2, Nat.mod_eq_of_lt halt]
    have hvu : v ≠ u := by
      intro heq
      have hv_eq : v.val = u.val := congrArg Fin.val heq
      dsimp only [f] at hfu
      rw [← hv_eq] at hfu
      have h0 : (v.val + p - v.val) % p = 0 := by
        have : v.val + p - v.val = p := by omega
        rw [this, Nat.mod_self]
      omega
    have huN : u ∈ N := by
      dsimp only [N]
      rw [List.mem_filter]
      refine ⟨List.mem_finRange u, ?_⟩
      dsimp only [paleyGraph]
      rw [Bool.and_eq_true]
      refine ⟨bne_iff_ne.mpr hvu, ?_⟩
      change isQuadRes p (f u) = true
      rw [hfu]
      exact ha.2
    rw [List.mem_map]
    exact ⟨u, huN, hfu⟩
  have hN_nodup : N.Nodup := (List.nodup_finRange p).filter _
  have hmap_nodup : (N.map f).Nodup := nodup_map_inj f hN_nodup hinj
  have hqr_nodup : (qrList p).Nodup := (nzList_nodup p).filter _
  have h1 : (N.map f).length ≤ (qrList p).length := by
    apply length_le_of_nodup_subset hmap_nodup
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨u, hu, rfl⟩
    exact hmem u hu
  have h2 : (qrList p).length ≤ (N.map f).length :=
    length_le_of_nodup_subset hqr_nodup hsurj
  rw [List.length_map, card_quadRes_eq hp hodd] at h1 h2
  change N.length = (p - 1) / 2
  omega

/-- Theorem 2: `paleyGraph p` is self-complementary (`HasClique ↔ HasIndep`). -/
theorem paleyGraph_self_complementary {p k : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1) :
    HasClique (paleyGraph p hp hp4) k ↔ HasIndep (paleyGraph p hp hp4) k := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  have hqnr_pos : 0 < (qnrList p).length := by
    rw [card_qnr_eq hp hodd]; omega
  cases hqnr : qnrList p with
  | nil => simp [hqnr] at hqnr_pos
  | cons g _ =>
    have hg_mem : g ∈ qnrList p := by simp [hqnr]
    unfold qnrList at hg_mem
    rw [List.mem_filter, mem_nzList_iff (by omega)] at hg_mem
    have hg0 : g % p ≠ 0 := by rw [Nat.mod_eq_of_lt hg_mem.1.2]; omega
    have hg_false : isQuadRes p g = false := by
      cases h : isQuadRes p g <;> simp_all
    have hchi_g : chi p g = -1 := by simp [chi, hg0, hg_false]
    let φ : Fin p → Fin p := fun u => ⟨(g * u.val) % p, Nat.mod_lt _ (by omega)⟩
    have hφ_inj : ∀ u v : Fin p, φ u = φ v → u = v := by
      intro u v heq
      have hval := congrArg Fin.val heq
      dsimp only [φ] at hval
      have hinv := mul_invMod_eq_one hp hg0
      have hu : (invMod p g * ((g * u.val) % p)) % p = u.val := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_comm (invMod p g) g, Nat.mul_mod, hinv, Nat.one_mul,
            Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
      have hv : (invMod p g * ((g * v.val) % p)) % p = v.val := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_comm (invMod p g) g, Nat.mul_mod, hinv, Nat.one_mul,
            Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
      rw [hval] at hu
      exact Fin.ext (hu.symm.trans hv)
    have hφ_edge : ∀ u v : Fin p, u ≠ v →
        ((paleyGraph p hp hp4).adj u v = true ↔
         (complement (paleyGraph p hp hp4)).adj (φ u) (φ v) = true) := by
      intro u v huv
      have hne_φ : φ u ≠ φ v := fun h => huv (hφ_inj u v h)
      have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hne_φval : (φ u).val ≠ (φ v).val := fun h => hne_φ (Fin.ext h)
      have hmod_diff : ((g * ((v.val + p - u.val) % p)) % p) =
          (((φ v).val + p - (φ u).val) % p) := by
        dsimp only [φ]
        rw [Nat.mul_mod g, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : (g * (v.val + p - u.val) + g * u.val) % p = (g * v.val) % p := by
          rw [← Nat.mul_add]
          have : v.val + p - u.val + u.val = p + v.val := by omega
          rw [this, Nat.mul_add, Nat.add_comm (g * p), Nat.mul_comm g p, Nat.add_mul_mod_self_left]
        have h2 : (((φ v).val + p - (φ u).val) + (φ u).val) % p = (φ v).val % p := by
          have : (φ v).val + p - (φ u).val + (φ u).val = p + (φ v).val := by omega
          rw [this, Nat.add_mod_left]
        dsimp only [φ] at h2
        rw [Nat.mod_mod] at h2
        rw [Nat.add_mod (g * (v.val + p - u.val)) (g * u.val)] at h1
        rw [Nat.add_mod ((g * v.val % p + p - g * u.val % p)) (g * u.val % p)] at h2
        let a := (g * (v.val + p - u.val)) % p
        let b := ((g * v.val) % p + p - (g * u.val) % p) % p
        let d := (g * u.val) % p
        let r := (g * v.val) % p
        have ha : a < p := Nat.mod_lt _ (by omega)
        have hb : b < p := Nat.mod_lt _ (by omega)
        have hd : d < p := Nat.mod_lt _ (by omega)
        have hr : r < p := Nat.mod_lt _ (by omega)
        change (a + d) % p = r at h1
        change (b + d % p) % p = r at h2
        rw [Nat.mod_mod] at h2
        by_cases hsum1 : a + d < p <;> by_cases hsum2 : b + d < p
        · rw [Nat.mod_eq_of_lt hsum1] at h1
          rw [Nat.mod_eq_of_lt hsum2] at h2
          omega
        · have : b + d = p + (b + d - p) := by omega
          rw [Nat.mod_eq_of_lt hsum1] at h1
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
          omega
        · have : a + d = p + (a + d - p) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          rw [Nat.mod_eq_of_lt hsum2] at h2
          omega
        · have h1' : a + d = p + (a + d - p) := by omega
          have h2' : b + d = p + (b + d - p) := by omega
          rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          rw [h2', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
          omega
      have hchi_eq : chi p (((φ v).val + p - (φ u).val) % p) = - chi p ((v.val + p - u.val) % p) := by
        rw [← hmod_diff, chi_mod, chi_mul hp hodd, hchi_g, chi_mod]
        omega
      have hne_vu : (v.val + p - u.val) % p ≠ 0 := mod_diff_ne_zero v.isLt u.isLt (Ne.symm hne_val)
      have hne_φvu : ((φ v).val + p - (φ u).val) % p ≠ 0 :=
        mod_diff_ne_zero (φ v).isLt (φ u).isLt (Ne.symm hne_φval)
      dsimp only [complement, paleyGraph]
      simp only [bne_iff_ne.mpr huv, bne_iff_ne.mpr hne_φ, Bool.true_and, Bool.not_eq_true']
      cases h1 : isQuadRes p ((v.val + p - u.val) % p) <;>
        cases h2 : isQuadRes p (((φ v).val + p - (φ u).val) % p) <;>
        simp [chi, hne_vu, hne_φvu, h1, h2] at hchi_eq ⊢
    constructor
    · intro ⟨S, hnodup, hlen, hcl⟩
      refine ⟨S.map φ, nodup_map_inj φ hnodup (fun x _ y _ => hφ_inj x y), ?_, ?_⟩
      · simpa [List.length_map] using hlen
      · intro a ha b hb hab
        rw [List.mem_map] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h => hab (congrArg φ h)
        exact (hφ_edge u v huv).mp (hcl u hu v hv huv)
    · intro ⟨S, hnodup, hlen, hcl⟩
      have hinv_mem : ∀ w : Fin p, ∃ u : Fin p, φ u = w := by
        intro w
        refine ⟨⟨(invMod p g * w.val) % p, Nat.mod_lt _ (by omega)⟩, ?_⟩
        apply Fin.ext
        dsimp only [φ]
        have hinv := mul_invMod_eq_one hp hg0
        rw [Nat.mul_mod g, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (g * invMod p g), hinv, Nat.one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt w.isLt]
      let ψ : Fin p → Fin p := fun w => ⟨(invMod p g * w.val) % p, Nat.mod_lt _ (by omega)⟩
      have hφψ : ∀ w, φ (ψ w) = w := by
        intro w; apply Fin.ext; dsimp only [φ, ψ]
        have hinv := mul_invMod_eq_one hp hg0
        rw [Nat.mul_mod g, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (g * invMod p g), hinv, Nat.one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt w.isLt]
      have hψ_inj : ∀ a b : Fin p, ψ a = ψ b → a = b := by
        intro a b h
        have := congrArg φ h
        rwa [hφψ a, hφψ b] at this
      refine ⟨S.map ψ, nodup_map_inj ψ hnodup (fun x _ y _ => hψ_inj x y), ?_, ?_⟩
      · simpa [List.length_map] using hlen
      · intro u hu v hv huv
        rw [List.mem_map] at hu hv
        rcases hu with ⟨a, ha, rfl⟩
        rcases hv with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => huv (congrArg ψ h)
        have hadj := hcl a ha b hb hab
        rw [← hφψ a, ← hφψ b] at hadj
        exact (hφ_edge (ψ a) (ψ b) huv).mpr hadj

/-- Theorem 3 (Paley Strongly Regular Graph Parameters):
    For `u ≠ v`, `4 * commonNeighbors (paleyGraph p) u v` equals `p - 5` if `adj u v = true`,
    and `p - 1` if `adj u v = false`. -/
theorem paleyGraph_srg_common_neighbors {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    (u v : Fin p) (huv : u ≠ v) :
    4 * (commonNeighbors (paleyGraph p hp hp4) u v : Int) =
      if (paleyGraph p hp hp4).adj u v then (p : Int) - 5 else (p : Int) - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hodd : p % 2 = 1 := by omega
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  -- Sum `S := ∑_{w ∈ range p} (1 + χ(w - u)) * (1 + χ(w - v))`.
  -- Expansion 1: `S = p + 0 + 0 + (-1) = p - 1`.
  let f1 : Nat → Int := fun w => 1 + chi p ((w + p - u.val) % p)
  let f2 : Nat → Int := fun w => 1 + chi p ((w + p - v.val) % p)
  have hS_exp : sumList ((List.range p).map (fun w => f1 w * f2 w)) = (p : Int) - 1 := by
    have hcongr : (List.range p).map (fun w => f1 w * f2 w) =
        (List.range p).map (fun w =>
          (1 : Int) + chi p ((w + p - u.val) % p) + chi p ((w + p - v.val) % p) +
          chi p ((w + p - u.val) % p) * chi p ((w + p - v.val) % p)) := by
      apply List.map_congr_left
      intro w _
      dsimp only [f1, f2]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.one_mul, Int.mul_one]
      omega
    rw [hcongr, sumList_map_add, sumList_map_add, sumList_map_add]
    have h1s : sumList ((List.range p).map (fun _ => (1 : Int))) = (p : Int) := by
      rw [sumList_map_const, List.length_range, Int.mul_one]
    have hshift : ∀ s : Nat, s < p →
        ∀ x ∈ List.range p, ∀ y ∈ List.range p, (x + p - s) % p = (y + p - s) % p → x = y := by
      intro s hs x hx y hy hfeq
      have hxlt := List.mem_range.mp hx
      have hylt := List.mem_range.mp hy
      by_cases hxp : x + p - s < p <;> by_cases hyp : y + p - s < p
      · rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hfeq; omega
      · have h1 : y + p - s = p + (y - s) := by omega
        rw [Nat.mod_eq_of_lt hxp, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hfeq; omega
      · have h1 : x + p - s = p + (x - s) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyp] at hfeq; omega
      · have h1 : x + p - s = p + (x - s) := by omega
        have h2 : y + p - s = p + (y - s) := by omega
        rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hfeq; omega
    have hu_zero : sumList ((List.range p).map (fun w => chi p ((w + p - u.val) % p))) = 0 := by
      rw [sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl
            (fun w => (w + p - u.val) % p)
            (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
            (hshift u.val u.isLt)]
      exact sum_chi_zero hp hodd
    have hv_zero : sumList ((List.range p).map (fun w => chi p ((w + p - v.val) % p))) = 0 := by
      rw [sumList_map_bij (chi p) List.nodup_range List.nodup_range rfl
            (fun w => (w + p - v.val) % p)
            (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
            (hshift v.val v.isLt)]
      exact sum_chi_zero hp hodd
    let c := (u.val + p - v.val) % p
    have hc : c % p ≠ 0 := by
      dsimp only [c]; rw [Nat.mod_mod]
      exact mod_diff_ne_zero u.isLt v.isLt huv_val
    have hjac : sumList ((List.range p).map (fun w =>
        chi p ((w + p - u.val) % p) * chi p ((w + p - v.val) % p))) = -1 := by
      have hcongr_j : (List.range p).map (fun w => chi p ((w + p - u.val) % p) * chi p ((w + p - v.val) % p)) =
          (List.range p).map (fun w => chi p ((w + p - u.val) % p) * chi p ((w + p - u.val) % p + c)) := by
        apply List.map_congr_left
        intro w hw
        have hwp := List.mem_range.mp hw
        dsimp only [c]
        rw [chi_mod p (w + p - u.val)]
        have hmod_eq : ((w + p - u.val) % p + (u.val + p - v.val) % p) % p = (w + p - v.val) % p := by
          rw [← Nat.add_mod]
          have : (w + p - u.val) + (u.val + p - v.val) = p + (w + p - v.val) := by omega
          rw [this, Nat.add_mod_left]
        rw [← chi_mod p ((w + p - u.val) % p + (u.val + p - v.val) % p), hmod_eq, chi_mod]
      rw [hcongr_j]
      rw [sumList_map_bij (fun x => chi p x * chi p (x + c))
            List.nodup_range List.nodup_range rfl
            (fun w => (w + p - u.val) % p)
            (fun _ _ => List.mem_range.mpr (Nat.mod_lt _ (by omega)))
            (hshift u.val u.isLt)]
      exact jacobsthal_sum hp hodd hc
    rw [h1s, hu_zero, hv_zero, hjac]
    omega
  -- Expansion 2: `S = (1 + χ(u - v)) + (1 + χ(v - u)) + 4 * commonNeighbors`.
  have hS_cnt : sumList ((List.range p).map (fun w => f1 w * f2 w)) =
      (1 + chi p ((u.val + p - v.val) % p)) + (1 + chi p ((v.val + p - u.val) % p)) +
      4 * (commonNeighbors (paleyGraph p hp hp4) u v : Int) := by
    have hcnt_eq : (commonNeighbors (paleyGraph p hp hp4) u v : Int) =
        sumList ((List.range p).map (fun w =>
          if hk : w < p then
            if (paleyGraph p hp hp4).adj u ⟨w, hk⟩ && (paleyGraph p hp hp4).adj v ⟨w, hk⟩ then 1 else 0
          else 0)) := by
      unfold commonNeighbors
      have hcongr_fr : ∀ n : Nat, ∀ g : Nat → Int,
          sumList ((List.finRange n).map (fun w => g w.val)) = sumList ((List.range n).map g) := by
        intro n g
        induction n with
        | zero => rfl
        | succ n ih =>
          have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
            apply List.ext_getElem
            · simp only [List.length_finRange, List.length_append, List.length_map, List.length_singleton]
            · intro i h1 h2
              simp only [List.getElem_finRange]
              by_cases hin : i < n
              · have hlt : i < ((List.finRange n).map Fin.castSucc).length := by simp [hin]
                rw [List.getElem_append_left hlt]; simp
              · have hieq : i = n := by simp at h1; omega
                subst hieq
                have hge : ((List.finRange i).map Fin.castSucc).length ≤ i := by simp
                rw [List.getElem_append_right hge]; simp
          rw [hfr, List.range_succ, List.map_append, List.map_append, sumList_append, sumList_append]
          have hm : ((List.finRange n).map Fin.castSucc).map (fun w : Fin (n + 1) => g w.val) =
              (List.finRange n).map (fun w : Fin n => g w.val) := by
            rw [List.map_map]; rfl
          rw [hm, ih]; simp
      have hlen_filter : ∀ (L : List (Fin p)) (pred : Fin p → Bool),
          ((L.filter pred).length : Int) = sumList (L.map (fun w => if pred w then 1 else 0)) := by
        intro L pred
        induction L with
        | nil => simp
        | cons x t ih =>
          cases h : pred x <;> simp [h, ih, Int.natCast_add] <;> omega
      rw [hlen_filter]
      have hmap_val : (List.finRange p).map (fun w =>
            if (paleyGraph p hp hp4).adj u w && (paleyGraph p hp hp4).adj v w then (1 : Int) else 0) =
          (List.finRange p).map (fun w =>
            (fun k => if hk : k < p then
              if (paleyGraph p hp hp4).adj u ⟨k, hk⟩ && (paleyGraph p hp hp4).adj v ⟨k, hk⟩ then (1 : Int) else 0
            else 0) w.val) := by
        apply List.map_congr_left
        intro ⟨k, hk⟩ _
        simp [hk]
      rw [hmap_val]
      exact hcongr_fr p (fun k => if hk : k < p then
        if (paleyGraph p hp hp4).adj u ⟨k, hk⟩ && (paleyGraph p hp hp4).adj v ⟨k, hk⟩ then (1 : Int) else 0
        else 0)
    rw [hcnt_eq, ← sumList_map_mul_left]
    have hsplit_body : (List.range p).map (fun w => f1 w * f2 w) =
        (List.range p).map (fun w =>
          (if w == u.val then 1 + chi p ((u.val + p - v.val) % p) else 0) +
          (if w == v.val then 1 + chi p ((v.val + p - u.val) % p) else 0) +
          4 * (if hk : w < p then
            if (paleyGraph p hp hp4).adj u ⟨w, hk⟩ && (paleyGraph p hp hp4).adj v ⟨w, hk⟩ then 1 else 0
          else 0)) := by
      apply List.map_congr_left
      intro w hw
      have hwp := List.mem_range.mp hw
      dsimp only [f1, f2]
      by_cases hwu : w = u.val
      · rw [hwu]
        have hsub : (u.val + p - u.val) % p = 0 := by
          have : u.val + p - u.val = p := by omega
          rw [this, Nat.mod_self]
        have hne : (u.val == v.val) = false := beq_false_of_ne huv_val
        simp [chi, hne, paleyGraph]
      · by_cases hwv : w = v.val
        · rw [hwv]
          have hsub : (v.val + p - v.val) % p = 0 := by
            have : v.val + p - v.val = p := by omega
            rw [this, Nat.mod_self]
          have hne : (v.val == u.val) = false := beq_false_of_ne (Ne.symm huv_val)
          simp [chi, hne, paleyGraph]
        · have hne1 : (w == u.val) = false := beq_false_of_ne hwu
          have hne2 : (w == v.val) = false := beq_false_of_ne hwv
          have huw_ne : u ≠ ⟨w, hwp⟩ := fun h => hwu (by rw [h])
          have hvw_ne : v ≠ ⟨w, hwp⟩ := fun h => hwv (by rw [h])
          have hne_wu : (w + p - u.val) % p ≠ 0 := mod_diff_ne_zero hwp u.isLt hwu
          have hne_wv : (w + p - v.val) % p ≠ 0 := mod_diff_ne_zero hwp v.isLt hwv
          simp only [hne1, hne2, hwp, ↓reduceDIte, paleyGraph,
                     bne_iff_ne.mpr huw_ne, bne_iff_ne.mpr hvw_ne, Bool.true_and]
          cases h1 : isQuadRes p ((w + p - u.val) % p) <;>
            cases h2 : isQuadRes p ((w + p - v.val) % p) <;>
            simp [chi, hne_wu, hne_wv, h1, h2]
    rw [hsplit_body, sumList_map_add, sumList_map_add]
    have hite_single : ∀ idx : Nat, idx < p → ∀ val : Int,
        sumList ((List.range p).map (fun w => if w == idx then val else 0)) = val := by
      intro idx hidx val
      have himem : idx ∈ List.range p := List.mem_range.mpr hidx
      have her := sumList_map_erase (fun w => if w == idx then val else 0) himem
      have hhead : (if idx == idx then val else 0) = val := by simp
      have h0s : ((List.range p).erase idx).map (fun w => if w == idx then val else 0) =
          ((List.range p).erase idx).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro w hw
        simp [beq_false_of_ne (ne_of_mem_erase_nodup List.nodup_range hw)]
      rw [hhead, h0s, sumList_map_const, Int.mul_zero, Int.add_zero] at her
      exact her.symm
    rw [hite_single u.val u.isLt, hite_single v.val v.isLt]
  have hsym_chi := chi_diff_symm hp hp4 u.isLt v.isLt
  have hne_vu : (v.val + p - u.val) % p ≠ 0 := mod_diff_ne_zero v.isLt u.isLt (Ne.symm huv_val)
  have hadj_eq : (paleyGraph p hp hp4).adj u v = isQuadRes p ((v.val + p - u.val) % p) := by
    simp [paleyGraph, bne_iff_ne.mpr huv]
  rw [hadj_eq]
  cases hqr : isQuadRes p ((v.val + p - u.val) % p)
  · have hchi_v : chi p ((v.val + p - u.val) % p) = -1 := by simp [chi, hne_vu, hqr]
    rw [hS_exp] at hS_cnt
    rw [← hsym_chi, hchi_v] at hS_cnt
    simp; omega
  · have hchi_v : chi p ((v.val + p - u.val) % p) = 1 := by simp [chi, hne_vu, hqr]
    rw [hS_exp] at hS_cnt
    rw [← hsym_chi, hchi_v] at hS_cnt
    simp; omega

/-! ## Part 2: Handshaking Parity, Erdős–Szekeres Recurrence & Exact Ramsey Numbers -/

private theorem sumList_filter_sublist_even {n : Nat} (G : SimpleGraph n) :
    ∀ L : List (Fin n), L.Nodup →
      2 ∣ sumList (L.map (fun v => ((L.filter (fun u => G.adj v u)).length : Int)))
  | [], _ => ⟨0, rfl⟩
  | a :: t, hn => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hn).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hn).2
    have ih := sumList_filter_sublist_even G t ht_nodup
    have hloop : G.adj a a = false := G.loopless a
    simp only [List.map_cons, sumList_cons, List.filter_cons, hloop]
    have hfalse_if : (if false = true then a :: t.filter (fun u => G.adj a u) else t.filter (fun u => G.adj a u)) =
        t.filter (fun u => G.adj a u) := rfl
    rw [hfalse_if]
    have ht_split : sumList (t.map (fun v => (((if G.adj v a then a :: t.filter (fun u => G.adj v u)
          else t.filter (fun u => G.adj v u)).length : Nat) : Int))) =
        sumList (t.map (fun v => if G.adj a v then (1 : Int) else 0)) +
        sumList (t.map (fun v => ((t.filter (fun u => G.adj v u)).length : Int))) := by
      rw [← sumList_map_add]
      congr 1
      apply List.map_congr_left
      intro v _
      rw [G.symm v a]
      cases h : G.adj a v
      · simp
      · simp [Int.natCast_add]; omega
    have hdeg_a : ((t.filter (fun u => G.adj a u)).length : Int) =
        sumList (t.map (fun v => if G.adj a v then (1 : Int) else 0)) := by
      clear ih ht_split hn ha_not ht_nodup hloop hfalse_if
      induction t with
      | nil => simp
      | cons x rest ih' =>
        simp only [List.filter_cons, List.map_cons, sumList_cons]
        cases h : G.adj a x
        · simp; exact ih'
        · simp [Int.natCast_add]; omega
    rw [ht_split, ← hdeg_a]
    rcases ih with ⟨m, hm⟩
    refine ⟨m + ((t.filter (fun u => G.adj a u)).length : Int), ?_⟩
    omega

/-- Theorem 4 (Handshaking Parity Lemma): The sum of all vertex degrees is even. -/
theorem handshaking_even {n : Nat} (G : SimpleGraph n) :
    2 ∣ sumList ((List.finRange n).map (fun v => (deg G v : Int))) :=
  sumList_filter_sublist_even G (List.finRange n) (List.nodup_finRange n)

/-- Induced subgraph on a `Nodup` list `L` of length `≥ m`. -/
private def inducedGraph {n m : Nat} (G : SimpleGraph n) (L : List (Fin n)) (hm : m ≤ L.length) :
    SimpleGraph m where
  adj i j := G.adj (L[i.val]'(Nat.lt_of_lt_of_le i.isLt hm))
                   (L[j.val]'(Nat.lt_of_lt_of_le j.isLt hm))
  loopless _ := G.loopless _
  symm _ _ := G.symm _ _

private theorem lift_clique_of_induced {n m k : Nat} (G : SimpleGraph n) (L : List (Fin n))
    (hL : L.Nodup) (hm : m ≤ L.length) (hcl : HasClique (inducedGraph G L hm) k) :
    HasClique G k := by
  rcases hcl with ⟨S, hSnodup, hSlen, hSadj⟩
  let embed : Fin m → Fin n := fun i => L[i.val]'(Nat.lt_of_lt_of_le i.isLt hm)
  have hinj : ∀ x y : Fin m, embed x = embed y → x = y := by
    intro x y heq
    apply Fin.ext
    exact nodup_getElem_inj hL _ _ heq
  refine ⟨S.map embed, nodup_map_inj embed hSnodup (fun x _ y _ => hinj x y), ?_, ?_⟩
  · simpa [List.length_map] using hSlen
  · intro u hu v hv huv
    rw [List.mem_map] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => huv (congrArg embed h)
    exact hSadj a ha b hb hab

private theorem lift_indep_of_induced {n m k : Nat} (G : SimpleGraph n) (L : List (Fin n))
    (hL : L.Nodup) (hm : m ≤ L.length) (hind : HasIndep (inducedGraph G L hm) k) :
    HasIndep G k := by
  rcases hind with ⟨S, hSnodup, hSlen, hSadj⟩
  let embed : Fin m → Fin n := fun i => L[i.val]'(Nat.lt_of_lt_of_le i.isLt hm)
  have hinj : ∀ x y : Fin m, embed x = embed y → x = y := by
    intro x y heq
    apply Fin.ext
    exact nodup_getElem_inj hL _ _ heq
  refine ⟨S.map embed, nodup_map_inj embed hSnodup (fun x _ y _ => hinj x y), ?_, ?_⟩
  · simpa [List.length_map] using hSlen
  · intro u hu v hv huv
    rw [List.mem_map] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => huv (congrArg embed h)
    have hcomp := hSadj a ha b hb hab
    dsimp only [complement, inducedGraph] at hcomp ⊢
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcomp ⊢
    exact ⟨bne_iff_ne.mpr huv, hcomp.2⟩

private theorem ramsey_step_at_vertex {n s t n1 n2 : Nat} (G : SimpleGraph n)
    (v0 : Fin n) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h1 : RamseyUpper n1 (s - 1) t) (h2 : RamseyUpper n2 s (t - 1))
    (hsplit : n1 ≤ deg G v0 ∨ n2 ≤ (n - 1) - deg G v0) :
    HasClique G s ∨ HasIndep G t := by
  let N1 := (List.finRange n).filter (fun u => G.adj v0 u)
  let N2 := ((List.finRange n).erase v0).filter (fun u => !G.adj v0 u)
  have hN1_nodup : N1.Nodup := (List.nodup_finRange n).filter _
  have hN2_nodup : N2.Nodup := ((List.nodup_finRange n).erase v0).filter _
  have hN2_len : N1.length + N2.length = n - 1 := by
    have hv0_mem : v0 ∈ List.finRange n := List.mem_finRange v0
    have hN1_sub : N1 = ((List.finRange n).erase v0).filter (fun u => G.adj v0 u) := by
      have hfilt : ∀ L : List (Fin n), v0 ∈ L → L.Nodup →
          L.filter (fun u => G.adj v0 u) = (L.erase v0).filter (fun u => G.adj v0 u) := by
        intro L hm hn
        induction L with
        | nil => simp at hm
        | cons x rest ih =>
          by_cases hxv : x = v0
          · subst hxv; simp [List.erase_cons_head, G.loopless]
          · have hm' : v0 ∈ rest := by
              rcases List.mem_cons.mp hm with rfl | hr
              · exact absurd rfl hxv
              · exact hr
            have hne : (x == v0) = false := beq_false_of_ne hxv
            rw [List.erase_cons]
            simp only [hne, List.filter_cons]
            cases hax : G.adj v0 x <;> simp [hax, ih hm' (List.nodup_cons.mp hn).2]
      exact hfilt (List.finRange n) hv0_mem (List.nodup_finRange n)
    have hpart : ∀ L : List (Fin n),
        (L.filter (fun u => G.adj v0 u)).length + (L.filter (fun u => !G.adj v0 u)).length = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons]
        cases h : G.adj v0 x <;> simp <;> omega
    change N1.length + N2.length = n - 1
    rw [hN1_sub]
    dsimp only [N2]
    rw [hpart ((List.finRange n).erase v0), List.length_erase_of_mem hv0_mem, List.length_finRange]
  rcases hsplit with hn1 | hn2
  · have hm1 : n1 ≤ N1.length := hn1
    rcases h1 (inducedGraph G N1 hm1) with hcl | hind
    · left
      rcases hcl with ⟨S, hSnodup, hSlen, hSadj⟩
      let embed : Fin n1 → Fin n := fun i => N1[i.val]'(Nat.lt_of_lt_of_le i.isLt hm1)
      have hinj : ∀ x y : Fin n1, embed x = embed y → x = y := by
        intro x y heq; exact Fin.ext (nodup_getElem_inj hN1_nodup _ _ heq)
      have hv0_not : v0 ∉ S.map embed := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have hmem_N1 : v0 ∈ N1 := hi ▸ List.getElem_mem _
        dsimp only [N1] at hmem_N1
        rw [List.mem_filter] at hmem_N1
        rw [G.loopless] at hmem_N1
        simp at hmem_N1
      refine ⟨v0 :: S.map embed, List.nodup_cons.mpr ⟨hv0_not, nodup_map_inj embed hSnodup (fun x _ y _ => hinj x y)⟩, ?_, ?_⟩
      · simp [hSlen]; omega
      · intro u hu v hv huv
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · rw [List.mem_map] at hv'
          rcases hv' with ⟨b, _, rfl⟩
          have hb_N1 : embed b ∈ N1 := List.getElem_mem _
          exact (List.mem_filter.mp hb_N1).2
        · rw [List.mem_map] at hu'
          rcases hu' with ⟨a, _, rfl⟩
          have ha_N1 : embed a ∈ N1 := List.getElem_mem _
          rw [G.symm]
          exact (List.mem_filter.mp ha_N1).2
        · rw [List.mem_map] at hu' hv'
          rcases hu' with ⟨a, ha, rfl⟩
          rcases hv' with ⟨b, hb, rfl⟩
          exact hSadj a ha b hb (fun h => huv (congrArg embed h))
    · right
      exact lift_indep_of_induced G N1 hN1_nodup hm1 hind
  · have hm2 : n2 ≤ N2.length := by change n2 ≤ (n - 1) - N1.length at hn2; omega
    rcases h2 (inducedGraph G N2 hm2) with hcl | hind
    · left
      exact lift_clique_of_induced G N2 hN2_nodup hm2 hcl
    · right
      rcases hind with ⟨S, hSnodup, hSlen, hSadj⟩
      let embed : Fin n2 → Fin n := fun i => N2[i.val]'(Nat.lt_of_lt_of_le i.isLt hm2)
      have hinj : ∀ x y : Fin n2, embed x = embed y → x = y := by
        intro x y heq; exact Fin.ext (nodup_getElem_inj hN2_nodup _ _ heq)
      have hv0_not : v0 ∉ S.map embed := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have hmem_N2 : v0 ∈ N2 := hi ▸ List.getElem_mem _
        dsimp only [N2] at hmem_N2
        have hne := ne_of_mem_erase_nodup (List.nodup_finRange n) (List.mem_filter.mp hmem_N2).1
        exact hne rfl
      refine ⟨v0 :: S.map embed, List.nodup_cons.mpr ⟨hv0_not, nodup_map_inj embed hSnodup (fun x _ y _ => hinj x y)⟩, ?_, ?_⟩
      · simp [hSlen]; omega
      · intro u hu v hv huv
        dsimp only [complement]
        rw [Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨bne_iff_ne.mpr huv, ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · rw [List.mem_map] at hv'
          rcases hv' with ⟨b, _, rfl⟩
          have hb_N2 := (List.mem_filter.mp (List.getElem_mem _ : embed b ∈ N2)).2
          simpa using hb_N2
        · rw [List.mem_map] at hu'
          rcases hu' with ⟨a, _, rfl⟩
          have ha_N2 := (List.mem_filter.mp (List.getElem_mem _ : embed a ∈ N2)).2
          rw [G.symm]
          simpa using ha_N2
        · rw [List.mem_map] at hu' hv'
          rcases hu' with ⟨a, ha, rfl⟩
          rcases hv' with ⟨b, hb, rfl⟩
          have hcomp := hSadj a ha b hb (fun h => huv (congrArg embed h))
          dsimp only [complement, inducedGraph] at hcomp
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hcomp
          exact hcomp.2

/-- Theorem 5 (Base Cases `s = 2` and `t = 2`): `RamseyUpper t 2 t` and `RamseyUpper s s 2`. -/
theorem ramsey_2_left {t : Nat} (_ht : 1 ≤ t) : RamseyUpper t 2 t := by
  intro G
  by_cases hadj : ∃ u v : Fin t, u ≠ v ∧ G.adj u v = true
  · left
    rcases hadj with ⟨u, v, huv, hadj_uv⟩
    refine ⟨[u, v], ?_, by simp, ?_⟩
    · simp [huv]
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj_uv
      · rw [G.symm]; exact hadj_uv
      · exact absurd rfl hab
  · right
    refine ⟨List.finRange t, List.nodup_finRange t, List.length_finRange, ?_⟩
    intro u _ v _ huv
    dsimp only [complement]
    rw [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨bne_iff_ne.mpr huv, ?_⟩
    cases h : G.adj u v
    · rfl
    · exact absurd ⟨u, v, huv, h⟩ hadj

theorem ramsey_2_right {s : Nat} (_hs : 1 ≤ s) : RamseyUpper s s 2 := by
  intro G
  by_cases hadj : ∃ u v : Fin s, u ≠ v ∧ (complement G).adj u v = true
  · right
    rcases hadj with ⟨u, v, huv, hadj_uv⟩
    refine ⟨[u, v], ?_, by simp, ?_⟩
    · simp [huv]
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj_uv
      · rw [(complement G).symm]; exact hadj_uv
      · exact absurd rfl hab
  · left
    refine ⟨List.finRange s, List.nodup_finRange s, List.length_finRange, ?_⟩
    intro u _ v _ huv
    cases h : G.adj u v
    · exfalso
      apply hadj
      refine ⟨u, v, huv, ?_⟩
      simp [complement, bne_iff_ne.mpr huv, h]
    · rfl

/-- Theorem 6 (Erdős–Szekeres Recurrence): `R(s, t) ≤ R(s - 1, t) + R(s, t - 1)`. -/
theorem ramsey_erdos_szekeres {n1 n2 s t : Nat} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h1 : RamseyUpper n1 (s - 1) t) (h2 : RamseyUpper n2 s (t - 1)) :
    RamseyUpper (n1 + n2) s t := by
  intro G
  let v0 : Fin (n1 + n2) := ⟨0, by omega⟩
  have hsplit : n1 ≤ deg G v0 ∨ n2 ≤ (n1 + n2 - 1) - deg G v0 := by omega
  exact ramsey_step_at_vertex G v0 hs ht h1 h2 hsplit

/-- Theorem 7 (Handshaking Parity Tightening): If `n1` and `n2` are both even (`≥ 2`),
    then `RamseyUpper (n1 + n2 - 1) s t`. -/
theorem ramsey_parity_bound {n1 n2 s t : Nat} (hn1 : 2 ≤ n1) (hn2 : 2 ≤ n2)
    (he1 : n1 % 2 = 0) (he2 : n2 % 2 = 0) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h1 : RamseyUpper n1 (s - 1) t) (h2 : RamseyUpper n2 s (t - 1)) :
    RamseyUpper (n1 + n2 - 1) s t := by
  intro G
  by_cases hex : ∃ v : Fin (n1 + n2 - 1), n1 ≤ deg G v ∨ n2 ≤ ((n1 + n2 - 1) - 1) - deg G v
  · rcases hex with ⟨v0, hsplit⟩
    exact ramsey_step_at_vertex G v0 hs ht h1 h2 hsplit
  · exfalso
    have hall : ∀ v : Fin (n1 + n2 - 1), (deg G v : Int) = (n1 : Int) - 1 := by
      intro v
      have hnot : ¬ (n1 ≤ deg G v ∨ n2 ≤ ((n1 + n2 - 1) - 1) - deg G v) := fun h => hex ⟨v, h⟩
      omega
    have hsum_eq : sumList ((List.finRange (n1 + n2 - 1)).map (fun v => (deg G v : Int))) =
        ((n1 + n2 - 1 : Nat) : Int) * ((n1 : Int) - 1) := by
      have hcongr : (List.finRange (n1 + n2 - 1)).map (fun v => (deg G v : Int)) =
          (List.finRange (n1 + n2 - 1)).map (fun _ => (n1 : Int) - 1) := by
        apply List.map_congr_left
        intro v _
        exact hall v
      rw [hcongr, sumList_map_const, List.length_finRange]
    have heven := handshaking_even G
    rw [hsum_eq] at heven
    rcases heven with ⟨k, hk⟩
    have hmod : (((n1 + n2 - 1 : Nat) : Int) * ((n1 : Int) - 1)) % 2 = 0 := by
      rw [hk, Int.mul_emod_right]
    have hodd1 : ((n1 + n2 - 1 : Nat) : Int) % 2 = 1 := by omega
    have hodd2 : ((n1 : Int) - 1) % 2 = 1 := by omega
    rw [Int.mul_emod, hodd1, hodd2] at hmod
    omega

/-- Upper bounds: `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`, `R(4, 4) ≤ 18`. -/
theorem ramsey_3_3_upper : RamseyUpper 6 3 3 :=
  ramsey_erdos_szekeres (n1 := 3) (n2 := 3) (by decide) (by decide) (by decide) (by decide)
    (ramsey_2_left (by decide)) (ramsey_2_right (by decide))

theorem ramsey_3_4_upper : RamseyUpper 9 3 4 :=
  ramsey_parity_bound (n1 := 4) (n2 := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ramsey_2_left (by decide)) ramsey_3_3_upper

theorem ramsey_4_3_upper : RamseyUpper 9 4 3 := by
  intro G
  rcases ramsey_3_4_upper (complement G) with hcl | hind
  · right
    rcases hcl with ⟨S, hn, hl, ha⟩
    refine ⟨S, hn, hl, fun u hu v hv huv => ?_⟩
    exact ha u hu v hv huv
  · left
    rcases hind with ⟨S, hn, hl, ha⟩
    refine ⟨S, hn, hl, fun u hu v hv huv => ?_⟩
    have hcc := ha u hu v hv huv
    dsimp only [complement] at hcc
    cases hadj : G.adj u v
    · simp [hadj] at hcc
    · rfl

theorem ramsey_4_4_upper : RamseyUpper 18 4 4 :=
  ramsey_erdos_szekeres (n1 := 9) (n2 := 9) (by decide) (by decide) (by decide) (by decide)
    ramsey_3_4_upper ramsey_4_3_upper

/-! ## Part 3: Exact Lower Bounds via `P(5)` & `P(17)` → `R(3, 3) = 6` and `R(4, 4) = 18` -/

private theorem paley_shift_clique {p k : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hpos : 0 < k) (hcl : HasClique (paleyGraph p hp hp4) k) :
    ∃ T : List (Fin p), T.Nodup ∧ T.length = k - 1 ∧
      (∀ x ∈ T, x.val ∈ qrList p) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (paleyGraph p hp hp4).adj x y = true) := by
  rcases hcl with ⟨S, hSnodup, hSlen, hSadj⟩
  cases S with
  | nil => simp at hSlen; omega
  | cons u rest =>
    have hp2 : 2 ≤ p := hp.1
    let shift : Fin p → Fin p := fun v => ⟨(v.val + p - u.val) % p, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : ∀ x y : Fin p, shift x = shift y → x = y := by
      intro x y heq
      have hval := congrArg Fin.val heq
      dsimp only [shift] at hval
      apply Fin.ext
      have hx := x.isLt; have hy := y.isLt; have hu := u.isLt
      by_cases hxp : x.val + p - u.val < p <;> by_cases hyp : y.val + p - u.val < p
      · rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hval; omega
      · have h1 : y.val + p - u.val = p + (y.val - u.val) := by omega
        rw [Nat.mod_eq_of_lt hxp, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have h1 : x.val + p - u.val = p + (x.val - u.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyp] at hval; omega
      · have h1 : x.val + p - u.val = p + (x.val - u.val) := by omega
        have h2 : y.val + p - u.val = p + (y.val - u.val) := by omega
        rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hshift_adj : ∀ x y : Fin p, x ≠ y →
        ((paleyGraph p hp hp4).adj x y = true ↔
         (paleyGraph p hp hp4).adj (shift x) (shift y) = true) := by
      intro x y hxy
      have hne_s : shift x ≠ shift y := fun h => hxy (hshift_inj x y h)
      have hdiff_eq : ((shift y).val + p - (shift x).val) % p = (y.val + p - x.val) % p := by
        dsimp only [shift]
        let rx := (x.val + p - u.val) % p
        let ry := (y.val + p - u.val) % p
        have hrx : rx < p := Nat.mod_lt _ (by omega)
        have hry : ry < p := Nat.mod_lt _ (by omega)
        have h1 : (ry + p - rx + rx) % p = ry := by
          have : ry + p - rx + rx = p + ry := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hry]
        have h2 : (y.val + p - x.val + rx) % p = ry := by
          rw [Nat.add_mod (y.val + p - x.val) rx, Nat.mod_mod, ← Nat.add_mod]
          have hx : x.val < p := x.isLt
          have hy : y.val < p := y.isLt
          have hu : u.val < p := u.isLt
          have hcas : y.val + p - x.val + (x.val + p - u.val) = p + (y.val + p - u.val) := by omega
          dsimp only [ry]
          rw [hcas, Nat.add_mod_left]
        let a := (ry + p - rx) % p
        let b := (y.val + p - x.val) % p
        have ha : a < p := Nat.mod_lt _ (by omega)
        have hb : b < p := Nat.mod_lt _ (by omega)
        rw [Nat.add_mod (ry + p - rx) rx] at h1
        rw [Nat.add_mod (y.val + p - x.val) rx] at h2
        change (a + rx % p) % p = ry at h1
        change (b + rx % p) % p = ry at h2
        rw [Nat.mod_eq_of_lt hrx] at h1 h2
        have heq_ab : (a + rx) % p = (b + rx) % p := h1.trans h2.symm
        have hcancel : ∀ x y r : Nat, x < p → y < p → r < p → (x + r) % p = (y + r) % p → x = y := by
          intro x y r hx hy hr hxy
          by_cases hx_sum : x + r < p <;> by_cases hy_sum : y + r < p
          · rw [Nat.mod_eq_of_lt hx_sum, Nat.mod_eq_of_lt hy_sum] at hxy; omega
          · have h1' : y + r = p + (y + r - p) := by omega
            rw [Nat.mod_eq_of_lt hx_sum, h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hxy; omega
          · have h1' : x + r = p + (x + r - p) := by omega
            rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy_sum] at hxy; omega
          · have h1' : x + r = p + (x + r - p) := by omega
            have h2' : y + r = p + (y + r - p) := by omega
            rw [h1', h2', Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at hxy
            omega
        exact hcancel a b rx ha hb hrx heq_ab
      dsimp only [paleyGraph]
      simp only [bne_iff_ne.mpr hxy, bne_iff_ne.mpr hne_s, Bool.true_and, hdiff_eq]
    have hu_not : u ∉ rest := (List.nodup_cons.mp hSnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hSnodup).2
    refine ⟨rest.map shift, nodup_map_inj shift hrest_nodup (fun x _ y _ => hshift_inj x y), ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hSlen; simp only [List.length_map]; omega
    · intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      have hvu : u ≠ v := fun h => hu_not (h ▸ hv)
      have hadj := hSadj u (by simp) v (by simp [hv]) hvu
      have hadj_s := (hshift_adj u v hvu).mp hadj
      have hsu0 : (shift u).val = 0 := by
        dsimp only [shift]
        have : u.val + p - u.val = p := by omega
        rw [this, Nat.mod_self]
      have hsv_ne : (shift v).val ≠ 0 := by
        intro h0
        have heq : shift v = shift u := Fin.ext (h0.trans hsu0.symm)
        exact hvu (hshift_inj v u heq).symm
      dsimp only [paleyGraph] at hadj_s
      rw [Bool.and_eq_true] at hadj_s
      have hdiff0 : ((shift v).val + p - (shift u).val) % p = (shift v).val := by
        rw [hsu0, Nat.sub_zero]
        have : (shift v).val < p := (shift v).isLt
        have : (shift v).val + p = p + (shift v).val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (shift v).isLt]
      have hqr : isQuadRes p (shift v).val = true := by
        have := hadj_s.2
        rwa [hdiff0] at this
      unfold qrList
      rw [List.mem_filter, mem_nzList_iff (by omega)]
      exact ⟨⟨by omega, (shift v).isLt⟩, hqr⟩
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg shift h)
      exact (hshift_adj a b hab).mp (hSadj a (by simp [ha]) b (by simp [hb]) hab)

private def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || (p % d != 0))

private theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro d hd2 hdp hdvd
  have hmem := h.2 d (List.mem_range.mpr hdp)
  rw [Bool.or_eq_true] at hmem
  rcases hmem with hlt | hmod
  · have : d < 2 := of_decide_eq_true hlt; omega
  · have h0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [h0] at hmod

theorem isPrime_5 : IsPrime 5 := isPrime_of_bool (by decide)
theorem isPrime_17 : IsPrime 17 := isPrime_of_bool (by decide)

private def hasNoPairInQR (p : Nat) : Bool :=
  (qrList p).all (fun a => (qrList p).all (fun b =>
    (a == b) || !isQuadRes p ((b + p - a) % p)))

private def hasNoTripleInQR (p : Nat) : Bool :=
  (qrList p).all (fun a => (qrList p).all (fun b => (qrList p).all (fun c =>
    (a == b) || (a == c) || (b == c) ||
    !isQuadRes p ((b + p - a) % p) ||
    !isQuadRes p ((c + p - a) % p) ||
    !isQuadRes p ((c + p - b) % p))))

theorem paley5_no_K3 : ¬ HasClique (paleyGraph 5 isPrime_5 (by decide)) 3 := by
  intro hcl
  rcases paley_shift_clique isPrime_5 (by decide) (by decide) hcl with ⟨T, hTnodup, hTlen, hTqr, hTadj⟩
  cases T with
  | nil => simp at hTlen
  | cons a rest =>
    cases rest with
    | nil => simp at hTlen
    | cons b rest2 =>
      have hab : a ≠ b := by
        intro heq; subst heq; simp at hTnodup
      have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have ha_qr : a.val ∈ qrList 5 := hTqr a (by simp)
      have hb_qr : b.val ∈ qrList 5 := hTqr b (by simp)
      have hadj := hTadj a (by simp) b (by simp) hab
      dsimp only [paleyGraph] at hadj
      rw [Bool.and_eq_true] at hadj
      have hchk : hasNoPairInQR 5 = true := by decide
      unfold hasNoPairInQR at hchk
      rw [List.all_eq_true] at hchk
      have h1 := hchk a.val ha_qr
      rw [List.all_eq_true] at h1
      have h2 := h1 b.val hb_qr
      simp [beq_false_of_ne hab_val, hadj.2] at h2

theorem paley17_no_K4 : ¬ HasClique (paleyGraph 17 isPrime_17 (by decide)) 4 := by
  intro hcl
  rcases paley_shift_clique isPrime_17 (by decide) (by decide) hcl with ⟨T, hTnodup, hTlen, hTqr, hTadj⟩
  cases T with
  | nil => simp at hTlen
  | cons a r1 =>
    cases r1 with
    | nil => simp at hTlen
    | cons b r2 =>
      cases r2 with
      | nil => simp at hTlen
      | cons c _ =>
        have hab : a ≠ b := fun h => by subst h; simp at hTnodup
        have hac : a ≠ c := fun h => by subst h; simp at hTnodup
        have hbc : b ≠ c := fun h => by subst h; simp at hTnodup
        have hab_v : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hac_v : a.val ≠ c.val := fun h => hac (Fin.ext h)
        have hbc_v : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have hadj_ab := hTadj a (by simp) b (by simp) hab
        have hadj_ac := hTadj a (by simp) c (by simp) hac
        have hadj_bc := hTadj b (by simp) c (by simp) hbc
        dsimp only [paleyGraph] at hadj_ab hadj_ac hadj_bc
        rw [Bool.and_eq_true] at hadj_ab hadj_ac hadj_bc
        have hchk : hasNoTripleInQR 17 = true := by decide
        unfold hasNoTripleInQR at hchk
        rw [List.all_eq_true] at hchk
        have h1 := hchk a.val (hTqr a (by simp))
        rw [List.all_eq_true] at h1
        have h2 := h1 b.val (hTqr b (by simp))
        rw [List.all_eq_true] at h2
        have h3 := h2 c.val (hTqr c (by simp))
        simp [beq_false_of_ne hab_v, beq_false_of_ne hac_v, beq_false_of_ne hbc_v,
              hadj_ab.2, hadj_ac.2, hadj_bc.2] at h3

/-- Theorem 8 (Exact Ramsey Theorem `R(3, 3) = 6`):
    `RamseyUpper 6 3 3 ∧ ¬ RamseyUpper 5 3 3`. -/
theorem ramsey_3_3_exact : RamseyUpper 6 3 3 ∧ ¬ RamseyUpper 5 3 3 := by
  refine ⟨ramsey_3_3_upper, ?_⟩
  intro h5
  rcases h5 (paleyGraph 5 isPrime_5 (by decide)) with hcl | hind
  · exact paley5_no_K3 hcl
  · exact paley5_no_K3 ((paleyGraph_self_complementary isPrime_5 (by decide)).mpr hind)

/-- Theorem 9 (Exact Ramsey Theorem `R(4, 4) = 18`):
    `RamseyUpper 18 4 4 ∧ ¬ RamseyUpper 17 4 4`. -/
theorem ramsey_4_4_exact : RamseyUpper 18 4 4 ∧ ¬ RamseyUpper 17 4 4 := by
  refine ⟨ramsey_4_4_upper, ?_⟩
  intro h17
  rcases h17 (paleyGraph 17 isPrime_17 (by decide)) with hcl | hind
  · exact paley17_no_K4 hcl
  · exact paley17_no_K4 ((paleyGraph_self_complementary isPrime_17 (by decide)).mpr hind)

end RamseyPaley
