import FrontierMath.FiniteFieldChar

/-!
# The Lonely Runner Conjecture (OPEN, Wills 1967 / Cusick 1973)

The Lonely Runner Conjecture (formulated by Jörg M. Wills in 1967 and named by Thomas W. Cusick
in 1973) asserts that if `k` runners with pairwise distinct nonzero speeds run on a unit circle
starting from the same point at time `t = 0`, then for every runner (and by frame shifting,
equivalently for a stationary runner vs `k` moving runners with speeds `v_1, ..., v_k`), there is
a time `t` at which all `k` moving runners are at distance at least `1 / (k + 1)` from `0`
on `ℝ / ℤ`. The conjecture is verified for `k ≤ 6` (up to `7` runners total) and remains
**OPEN** for `k ≥ 7` (`8` or more runners).

This module formalizes in pure Lean 4.36.0 (zero Mathlib, zero `sorry`, standard axioms only),
using exact integer arithmetic `t = a / q` (zero floating-point error):

1. **Part 1 — Exact Rational Loneliness, Scaling & Small-`k` Resolutions**:
   - `lonely_scaling_invariance`: scaling all speeds by `c ≥ 1` preserves loneliness.
   - `lonely_runner_k1`: complete resolution for `k = 1` (`2` runners).
   - `lonely_runner_k2`: complete resolution for `k = 2` (`3` runners).
2. **Part 2 — Congruence, Arithmetic Progression & Lacunary Resolutions**:
   - `lonely_runner_not_dvd_k_add_one`: complete resolution whenever `(k + 1) ∤ v_i` for all `i`.
   - `lonely_runner_arith_prog`: complete resolution for `[d, 2d, ..., kd]`.
   - `lonely_runner_lacunary`: complete resolution for lacunary sequences `(k - 1) * v_{i+1} ≥ 2 * k * v_i` (`k ≥ 2`) via nested exact integer intervals.
   - `lonely_runner_lacunary_factor_three`: corollary for `v_{i+1} ≥ 3 * v_i` (`k ≥ 3`).
3. **Part 3 — Universal `1 / (2k)` Bound & Sharpness of `1 / (k + 1)`**:
   - `lonely_runner_universal_half_bound`: every `k`-speed instance achieves distance `≥ 1 / (2k)` via prime modular bijection & pigeonhole.
   - `lonely_runner_sharpness`: no open bound `> 1 / (k + 1)` can hold on `[1, 2, ..., k]` for any `k ≥ 1`.
-/

namespace LonelyRunner

open FiniteFieldChar

/-- Exact integer formulation of `‖(a / q) * v‖ ≥ 1 / denom`:
    `0 < q` and `q ≤ denom * ((a * v) % q) ≤ (denom - 1) * q`. -/
def IsLonelyAt (denom q a v : Nat) : Prop :=
  0 < q ∧ q ≤ denom * ((a * v) % q) ∧ denom * ((a * v) % q) ≤ (denom - 1) * q

/-- All speeds in `V` are simultaneously lonely at `t = a / q` with threshold `1 / denom`. -/
def AllLonelyAt (denom q a : Nat) (V : List Nat) : Prop :=
  ∀ v ∈ V, IsLonelyAt denom q a v

/-- There exists a rational time `t = a / q` witnessing `AllLonelyAt denom q a V`. -/
def HasLonelyTime (denom : Nat) (V : List Nat) : Prop :=
  ∃ q a : Nat, AllLonelyAt denom q a V

/-! ## Part 1: Scaling Invariance & Small-`k` Resolutions (`k = 1, 2`) -/

/-- **Theorem 1 (`lonely_scaling_invariance`)**: Scaling all speeds by `c ≥ 1` preserves
    the existence of a lonely time. -/
theorem lonely_scaling_invariance {d c : Nat} {V : List Nat} (hc : 1 ≤ c)
    (h : HasLonelyTime d V) : HasLonelyTime d (V.map (fun v => c * v)) := by
  rcases h with ⟨q, a, ha⟩
  refine ⟨c * q, a, ?_⟩
  intro w hw
  rw [List.mem_map] at hw
  rcases hw with ⟨v, hv, rfl⟩
  have hv_l := ha v hv
  have hmod : (a * (c * v)) % (c * q) = c * ((a * v) % q) := by
    rw [Nat.mul_left_comm a c v, Nat.mul_mod_mul_left]
  refine ⟨Nat.mul_pos (by omega) hv_l.1, ?_, ?_⟩
  · rw [hmod, Nat.mul_left_comm d c ((a * v) % q)]
    exact Nat.mul_le_mul_left c hv_l.2.1
  · rw [hmod, Nat.mul_left_comm d c ((a * v) % q), Nat.mul_left_comm (d - 1) c q]
    exact Nat.mul_le_mul_left c hv_l.2.2

/-- **Theorem 2 (`lonely_runner_k1`)**: The Lonely Runner Conjecture holds for `k = 1` (`2` runners). -/
theorem lonely_runner_k1 {v : Nat} (hv : 0 < v) : HasLonelyTime 2 [v] := by
  refine ⟨2 * v, 1, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [hw]
  have hmod : (1 * v) % (2 * v) = v := by
    rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hmod]; omega
  · rw [hmod]; omega

/-- **Theorem 3 (`lonely_runner_k2`)**: The Lonely Runner Conjecture holds for `k = 2` (`3` runners). -/
theorem lonely_runner_k2 {v1 v2 : Nat} (hv1 : 0 < v1) (hlt : v1 < v2) :
    HasLonelyTime 3 [v1, v2] := by
  by_cases hsmall : v2 ≤ 2 * v1
  · refine ⟨3 * v1, 1, ?_⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw1 | hw2
    · rw [hw1]
      have hmod : (1 * v1) % (3 * v1) = v1 := by
        rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
    · rw [hw2]
      have hmod : (1 * v2) % (3 * v1) = v2 := by
        rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
  · have h2v1 : 2 * v1 < v2 := by omega
    let m := v2 / (3 * v1)
    let r := v2 % (3 * v1)
    have hdiv : (3 * v1) * m + r = v2 := Nat.div_add_mod v2 (3 * v1)
    have hr_lt : r < 3 * v1 := Nat.mod_lt v2 (by omega)
    by_cases hmid : v1 ≤ r ∧ r ≤ 2 * v1
    · refine ⟨3 * v1, 1, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw1 | hw2
      · rw [hw1]
        have hmod : (1 * v1) % (3 * v1) = v1 := by
          rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
      · rw [hw2]
        have hmod : (1 * v2) % (3 * v1) = r := by
          rw [Nat.one_mul]
        refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
    · by_cases hr_low : r < v1
      · refine ⟨3 * v2, 3 * m + 1, ?_⟩
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw1 | hw2
        · rw [hw1]
          have heq : (3 * m + 1) * v1 = (v2 - r) + v1 := by
            have h1 : 3 * m * v1 = (3 * v1) * m := by simp only [Nat.mul_assoc, Nat.mul_comm]
            rw [Nat.add_mul, Nat.one_mul, h1]
            omega
          have hbound : (v2 - r) + v1 < 3 * v2 := by omega
          have hmod : ((3 * m + 1) * v1) % (3 * v2) = (v2 - r) + v1 := by
            rw [heq]; exact Nat.mod_eq_of_lt hbound
          refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
        · rw [hw2]
          have heq : (3 * m + 1) * v2 = (3 * v2) * m + v2 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm m v2, ← Nat.mul_assoc]
          have hmod : ((3 * m + 1) * v2) % (3 * v2) = v2 := by
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
      · have hr_hi : 2 * v1 < r := by omega
        refine ⟨3 * v2, 3 * m + 4, ?_⟩
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw1 | hw2
        · rw [hw1]
          have heq : (3 * m + 4) * v1 = (v2 - r) + 4 * v1 := by
            have h1 : 3 * m * v1 = (3 * v1) * m := by simp only [Nat.mul_assoc, Nat.mul_comm]
            rw [Nat.add_mul, h1]
            omega
          have hbound : (v2 - r) + 4 * v1 < 3 * v2 := by omega
          have hmod : ((3 * m + 4) * v1) % (3 * v2) = (v2 - r) + 4 * v1 := by
            rw [heq]; exact Nat.mod_eq_of_lt hbound
          refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega
        · rw [hw2]
          have heq : (3 * m + 4) * v2 = (3 * v2) * (m + 1) + v2 := by
            have h1 : (3 * m + 4) * v2 = 3 * m * v2 + 3 * v2 + v2 := by
              rw [Nat.add_mul]; omega
            have h2 : (3 * v2) * (m + 1) + v2 = 3 * v2 * m + 3 * v2 + v2 := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [h1, h2, Nat.mul_assoc 3 m v2, Nat.mul_comm m v2, ← Nat.mul_assoc 3 v2 m]
          have hmod : ((3 * m + 4) * v2) % (3 * v2) = v2 := by
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by omega, ?_, ?_⟩ <;> rw [hmod] <;> omega

/-! ## Part 2: Congruence, Arithmetic Progression & Lacunary Resolutions -/

/-- **Theorem 4 (`lonely_runner_not_dvd_k_add_one`)**: If no speed in `V` is divisible by
    `k + 1` (`k ≥ 1`), then `t = 1 / (k + 1)` simultaneously separates all runners. -/
theorem lonely_runner_not_dvd_k_add_one {k : Nat} (hk : 1 ≤ k) {V : List Nat}
    (hndvd : ∀ v ∈ V, ¬ ((k + 1) ∣ v)) : HasLonelyTime (k + 1) V := by
  refine ⟨k + 1, 1, ?_⟩
  intro v hv
  have hnot := hndvd v hv
  have hlt : v % (k + 1) < k + 1 := Nat.mod_lt v (by omega)
  have hpos : 0 < v % (k + 1) := by
    by_cases h0 : v % (k + 1) = 0
    · exfalso; apply hnot
      exact ⟨v / (k + 1), by have := Nat.div_add_mod v (k + 1); omega⟩
    · omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.one_mul]
    have : (k + 1) * 1 ≤ (k + 1) * (v % (k + 1)) := Nat.mul_le_mul_left (k + 1) hpos
    omega
  · rw [Nat.one_mul]
    have : (k + 1) * (v % (k + 1)) ≤ (k + 1) * k := Nat.mul_le_mul_left (k + 1) (by omega)
    simpa [Nat.mul_comm] using this

/-- **Theorem 5 (`lonely_runner_arith_prog`)**: Every arithmetic progression
    `[d, 2d, ..., kd]` (`k ≥ 1, d ≥ 1`) has a lonely time at `t = 1 / ((k + 1) * d)`. -/
theorem lonely_runner_arith_prog {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    HasLonelyTime (k + 1) ((List.range k).map (fun i => (i + 1) * d)) := by
  refine ⟨(k + 1) * d, 1, ?_⟩
  intro v hv
  rw [List.mem_map] at hv
  rcases hv with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  have hlt : (i + 1) * d < (k + 1) * d := by
    have : (i + 1) * d + d ≤ (k + 1) * d := by
      have h1 : (i + 1) + 1 ≤ k + 1 := by omega
      calc (i + 1) * d + d = (i + 1) * d + 1 * d := by rw [Nat.one_mul]
        _ = ((i + 1) + 1) * d := (Nat.add_mul _ _ _).symm
        _ ≤ (k + 1) * d := Nat.mul_le_mul_right d h1
    omega
  have hmod : (1 * ((i + 1) * d)) % ((k + 1) * d) = (i + 1) * d := by
    rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hlt
  refine ⟨Nat.mul_pos (by omega) hd, ?_, ?_⟩
  · rw [hmod]
    have h1 : 1 * d ≤ (i + 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.one_mul] at h1
    exact Nat.mul_le_mul_left (k + 1) h1
  · rw [hmod]
    have h1 : (i + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (k + 1) * ((i + 1) * d) ≤ (k + 1) * (k * d) := Nat.mul_le_mul_left (k + 1) h1
    calc (k + 1) * ((i + 1) * d) ≤ (k + 1) * (k * d) := h2
      _ = ((k + 1) - 1) * ((k + 1) * d) := by
          have : (k + 1) - 1 = k := by omega
          rw [this, Nat.mul_comm (k + 1) (k * d), Nat.mul_assoc, Nat.mul_comm d (k + 1), ← Nat.mul_assoc]

/-- Lacunary speed sequence condition: `2k * v_i ≤ (k - 1) * v_{i+1}` for all consecutive pairs. -/
inductive IsLacunary (k : Nat) : List Nat → Prop
  | nil : IsLacunary k []
  | single (v : Nat) : 0 < v → IsLacunary k [v]
  | cons (u v : Nat) (t : List Nat) :
      0 < u → 2 * k * u ≤ (k - 1) * v → IsLacunary k (v :: t) → IsLacunary k (u :: v :: t)

private theorem lonely_at_of_interval {k q a u m : Nat} (hq : 0 < q) (_hu : 0 < u)
    (hlo : ((k + 1) * m + 1) * q ≤ a * ((k + 1) * u))
    (hhi : a * ((k + 1) * u) ≤ ((k + 1) * m + k) * q) :
    IsLonelyAt (k + 1) q a u := by
  have h1 : m * q ≤ a * u := by
    have hmul : (m * q) * (k + 1) < (a * u) * (k + 1) + (k + 1) := by
      have : (m * q) * (k + 1) ≤ (a * u) * (k + 1) := by
        calc (m * q) * (k + 1) = ((k + 1) * m) * q := by simp only [Nat.mul_assoc, Nat.mul_comm]
          _ ≤ ((k + 1) * m + 1) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ a * ((k + 1) * u) := hlo
          _ = (a * u) * (k + 1) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      omega
    by_cases hle : m * q ≤ a * u
    · exact hle
    · exfalso
      have hgt : a * u + 1 ≤ m * q := by omega
      have : (a * u + 1) * (k + 1) ≤ (m * q) * (k + 1) := Nat.mul_le_mul_right (k + 1) hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  have h2 : a * u < (m + 1) * q := by
    have hmul : (a * u) * (k + 1) < ((m + 1) * q) * (k + 1) := by
      calc (a * u) * (k + 1) = a * ((k + 1) * u) := by simp only [Nat.mul_assoc, Nat.mul_comm]
        _ ≤ ((k + 1) * m + k) * q := hhi
        _ < ((k + 1) * m + (k + 1)) * q := Nat.mul_lt_mul_of_pos_right (by omega) hq
        _ = ((m + 1) * q) * (k + 1) := by
            have hfac : (k + 1) * m + (k + 1) = (k + 1) * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
            rw [hfac]
            simp only [Nat.mul_left_comm, Nat.mul_comm]
    by_cases hlt : a * u < (m + 1) * q
    · exact hlt
    · exfalso
      have hge : (m + 1) * q ≤ a * u := by omega
      have : ((m + 1) * q) * (k + 1) ≤ (a * u) * (k + 1) := Nat.mul_le_mul_right (k + 1) hge
      omega
  have hmod : (a * u) % q = a * u - m * q := by
    have hsub : a * u = q * m + (a * u - m * q) := by rw [Nat.mul_comm q m]; omega
    have hlt_rem : a * u - m * q < q := by
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    calc (a * u) % q = (q * m + (a * u - m * q)) % q := by rw [← hsub]
      _ = (a * u - m * q) % q := Nat.mul_add_mod q m (a * u - m * q)
      _ = a * u - m * q := Nat.mod_eq_of_lt hlt_rem
  refine ⟨hq, ?_, ?_⟩
  · rw [hmod, Nat.mul_sub_left_distrib]
    have hmul_lo : ((k + 1) * m) * q + q ≤ (k + 1) * (a * u) := by
      calc ((k + 1) * m) * q + q = ((k + 1) * m + 1) * q := (Nat.succ_mul ((k + 1) * m) q).symm
        _ ≤ a * ((k + 1) * u) := hlo
        _ = (k + 1) * (a * u) := by simp only [Nat.mul_assoc, Nat.mul_comm]
    have hmq : (k + 1) * (m * q) = ((k + 1) * m) * q := (Nat.mul_assoc (k + 1) m q).symm
    have hmq2 : ((k + 1) * m) * q + q = ((k + 1) * m + 1) * q := (Nat.succ_mul ((k + 1) * m) q).symm
    have hle_mq : (k + 1) * (m * q) ≤ (k + 1) * (a * u) := Nat.mul_le_mul_left (k + 1) h1
    omega
  · rw [hmod, Nat.mul_sub_left_distrib]
    have hmul_hi : (k + 1) * (a * u) ≤ ((k + 1) * m) * q + k * q := by
      calc (k + 1) * (a * u) = a * ((k + 1) * u) := by simp only [Nat.mul_assoc, Nat.mul_comm]
        _ ≤ ((k + 1) * m + k) * q := hhi
        _ = ((k + 1) * m) * q + k * q := Nat.add_mul _ _ _
    have hmq : (k + 1) * (m * q) = ((k + 1) * m) * q := (Nat.mul_assoc (k + 1) m q).symm
    have hk1 : (k + 1) - 1 = k := by omega
    rw [hmq, hk1]
    omega

private theorem lacunary_interval_aux (k : Nat) (hk : 2 ≤ k) :
    ∀ (V : List Nat) (u num : Nat), 0 < u → 0 < num → IsLacunary k (u :: V) →
      ∃ q a : Nat, 0 < q ∧
        num * q ≤ a * ((k + 1) * u) ∧ a * ((k + 1) * u) ≤ (num + k - 1) * q ∧
        AllLonelyAt (k + 1) q a V := by
  intro V
  induction V with
  | nil =>
    intro u num hu hnum _
    refine ⟨(k + 1) * u, num, Nat.mul_pos (by omega) hu, Nat.le_refl _, ?_, fun _ h => by simp at h⟩
    exact Nat.mul_le_mul_right ((k + 1) * u) (by omega)
  | cons v t ih =>
    intro u num hu hnum hLac
    cases hLac with
    | cons _ _ _ _ hgap hLac_vt =>
      have hv : 0 < v := by
        cases hLac_vt with
        | single _ hv' => exact hv'
        | cons _ _ _ hv' _ _ => exact hv'
      let m := if num * v ≤ u then 0 else (num * v - u + (k + 1) * u - 1) / ((k + 1) * u)
      let num' := (k + 1) * m + 1
      have hnum'_pos : 0 < num' := by dsimp only [num']; omega
      have hstep_lo : num * v ≤ num' * u := by
        dsimp only [num', m]
        by_cases hle : num * v ≤ u
        · simp only [hle, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
        · simp only [hle, ↓reduceIte]
          have hgt : u < num * v := by omega
          let D := (k + 1) * u
          have hD_pos : 0 < D := Nat.mul_pos (by omega) hu
          have hdiv := Nat.div_add_mod (num * v - u + D - 1) D
          have hmod_lt : (num * v - u + D - 1) % D < D := Nat.mod_lt _ hD_pos
          have hmul_D : D * ((num * v - u + D - 1) / D) + D ≥ num * v - u + D := by omega
          calc num * v ≤ D * ((num * v - u + D - 1) / D) + u := by omega
            _ = ((k + 1) * ((num * v - u + D - 1) / D) + 1) * u := by
                simp only [D, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hstep_hi : (num' + k - 1) * u ≤ (num + k - 1) * v := by
        have hlo_ub : num' * u ≤ num * v + (k + 1) * u := by
          dsimp only [num', m]
          by_cases hle : num * v ≤ u
          · simp only [hle, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
            have hu_le : u ≤ (k + 1) * u := Nat.le_mul_of_pos_left u (by omega)
            omega
          · simp only [hle, ↓reduceIte]
            let D := (k + 1) * u
            have hD_pos : 0 < D := Nat.mul_pos (by omega) hu
            have hdiv := Nat.div_add_mod (num * v - u + D - 1) D
            have hmul_D : D * ((num * v - u + D - 1) / D) ≤ num * v - u + D - 1 := by omega
            have hmul_D' : ((k + 1) * ((num * v - u + D - 1) / D) + 1) * u =
                D * ((num * v - u + D - 1) / D) + u := by
              rw [Nat.add_mul, Nat.one_mul]
              simp only [D, Nat.mul_assoc, Nat.mul_comm]
            dsimp only [D] at hmul_D' hmul_D
            rw [hmul_D']
            omega
        calc (num' + k - 1) * u = num' * u + (k - 1) * u := by
              have h1 : num' + k - 1 = num' + (k - 1) := by omega
              rw [h1, Nat.add_mul]
          _ ≤ num * v + (k + 1) * u + (k - 1) * u := by omega
          _ = num * v + 2 * k * u := by
              have h1 : (k + 1) * u + (k - 1) * u = ((k + 1) + (k - 1)) * u := (Nat.add_mul _ _ _).symm
              have h2 : (k + 1) + (k - 1) = 2 * k := by omega
              rw [Nat.add_assoc, h1, h2]
          _ ≤ num * v + (k - 1) * v := by omega
          _ = (num + k - 1) * v := by
              have h1 : num + k - 1 = num + (k - 1) := by omega
              rw [h1, Nat.add_mul]
      rcases ih v num' hv hnum'_pos hLac_vt with ⟨q, a, hq_pos, hlo', hhi', hAll⟩
      refine ⟨q, a, hq_pos, ?_, ?_, ?_⟩
      · have hmul : (num * q) * v ≤ (a * ((k + 1) * u)) * v := by
          calc (num * q) * v = (num * v) * q := by simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (num' * u) * q := Nat.mul_le_mul_right q hstep_lo
            _ = (num' * q) * u := by simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (a * ((k + 1) * v)) * u := Nat.mul_le_mul_right u hlo'
            _ = (a * ((k + 1) * u)) * v := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_right hmul hv
      · have hmul : (a * ((k + 1) * u)) * v ≤ ((num + k - 1) * q) * v := by
          calc (a * ((k + 1) * u)) * v = (a * ((k + 1) * v)) * u := by simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ ((num' + k - 1) * q) * u := Nat.mul_le_mul_right u hhi'
            _ = ((num' + k - 1) * u) * q := by simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ ((num + k - 1) * v) * q := Nat.mul_le_mul_right q hstep_hi
            _ = ((num + k - 1) * q) * v := by simp only [Nat.mul_left_comm, Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_right hmul hv
      · intro w hw
        rcases List.mem_cons.mp hw with hw_eq | hwt
        · rw [hw_eq]
          have hlo'' : ((k + 1) * m + 1) * q ≤ a * ((k + 1) * v) := hlo'
          have hhi'' : a * ((k + 1) * v) ≤ ((k + 1) * m + k) * q := by
            have heq : num' + k - 1 = (k + 1) * m + k := by dsimp only [num']; omega
            rw [← heq]; exact hhi'
          exact lonely_at_of_interval hq_pos hv hlo'' hhi''
        · exact hAll w hwt

/-- **Theorem 6 (`lonely_runner_lacunary`)**: Any lacunary speed sequence (`2k * v_i ≤ (k - 1) * v_{i+1}`,
    `k ≥ 2`) admits a simultaneous lonely time at threshold `1 / (k + 1)`. -/
theorem lonely_runner_lacunary {k : Nat} (hk : 2 ≤ k) {V : List Nat} (hV : IsLacunary k V) :
    HasLonelyTime (k + 1) V := by
  cases V with
  | nil => exact ⟨1, 0, fun _ h => by simp at h⟩
  | cons u t =>
    have hu : 0 < u := by
      cases hV with
      | single _ hu' => exact hu'
      | cons _ _ _ hu' _ _ => exact hu'
    rcases lacunary_interval_aux k hk t u 1 hu (by omega) hV with ⟨q, a, hq_pos, hlo, hhi, hAll⟩
    refine ⟨q, a, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with hw_eq | hwt
    · rw [hw_eq]
      have hlo' : ((k + 1) * 0 + 1) * q ≤ a * ((k + 1) * u) := by simpa using hlo
      have hhi' : a * ((k + 1) * u) ≤ ((k + 1) * 0 + k) * q := by simpa using hhi
      exact lonely_at_of_interval hq_pos hu hlo' hhi'
    · exact hAll w hwt

/-- **Theorem 7 (`lonely_runner_lacunary_factor_three`)**: If consecutive speeds satisfy
    `3 * v_i ≤ v_{i+1}` (`k ≥ 3`), a lonely time at `1 / (k + 1)` always exists. -/
theorem lonely_runner_lacunary_factor_three {k : Nat} (hk : 3 ≤ k) {V : List Nat}
    (hpos : ∀ v ∈ V, 0 < v)
    (h3 : ∀ i : Nat, i + 1 < V.length → 3 * V[i]! ≤ V[i + 1]!) :
    HasLonelyTime (k + 1) V := by
  apply lonely_runner_lacunary (by omega)
  induction V with
  | nil => exact IsLacunary.nil
  | cons u t ih =>
    cases t with
    | nil => exact IsLacunary.single u (hpos u List.mem_cons_self)
    | cons v t2 =>
      have hu : 0 < u := hpos u List.mem_cons_self
      have h3uv : 3 * u ≤ v := by
        have := h3 0 (by simp)
        simpa using this
      have h2ku : 2 * k * u ≤ (k - 1) * v := by
        have h1 : 2 * k ≤ 3 * (k - 1) := by omega
        calc 2 * k * u ≤ 3 * (k - 1) * u := Nat.mul_le_mul_right u h1
          _ = (k - 1) * (3 * u) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (k - 1) * v := Nat.mul_le_mul_left (k - 1) h3uv
      refine IsLacunary.cons u v t2 hu h2ku ?_
      apply ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      intro i hi
      exact h3 (i + 1) (by simp at hi ⊢; omega)

/-! ## Part 3: Universal `1 / (2k)` Bound & Sharpness of `1 / (k + 1)` -/

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax {x : Nat} {L : List Nat} (hx : x ∈ L) : x ≤ listMax L := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · simp [listMax]; exact Nat.le_max_left _ _
    · simp [listMax]; exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem dvd_fact {x n : Nat} (hx1 : 1 ≤ x) (hxn : x ≤ n) : x ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hxeq : x = n + 1
    · subst hxeq; exact ⟨fact n, rfl⟩
    · exact Nat.dvd_trans (ih (by omega)) ⟨n + 1, Nat.mul_comm _ _⟩

private theorem exists_prime_gt_not_mod_one (M d : Nat) (_hM : 2 ≤ M) (hd : 3 ≤ d) (_hdM : d ≤ M) :
    ∃ P : Nat, IsPrime P ∧ M < P ∧ P % d ≠ 1 := by
  let N := d * fact M - 1
  have hfact_pos : 1 ≤ fact M := fact_pos M
  have hN_ge : 2 ≤ N := by
    have : d * fact M ≥ 3 * 1 := Nat.mul_le_mul hd hfact_pos
    omega
  have hN_mod : N % d = d - 1 := by
    have heq : d * fact M - 1 = d * (fact M - 1) + (d - 1) := by
      have : d * fact M = d * (fact M - 1) + d := by
        calc d * fact M = d * ((fact M - 1) + 1) := by congr 1; omega
          _ = d * (fact M - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
      omega
    dsimp only [N]
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- Strong induction on k ∣ N: if k % d ≠ 1, k has a prime factor p with p % d ≠ 1
  have aux : ∀ k : Nat, 2 ≤ k → k ∣ N → k % d ≠ 1 → ∃ P : Nat, IsPrime P ∧ P ∣ k ∧ P % d ≠ 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk2 hkd hkmod
      by_cases hkp : IsPrime k
      · exact ⟨k, hkp, Nat.dvd_refl k, hkmod⟩
      · have hex : ∃ a, 2 ≤ a ∧ a < k ∧ a ∣ k := by
          apply Classical.byContradiction
          intro hno
          apply hkp
          refine ⟨hk2, fun a ha2 halt had => hno ⟨a, ha2, halt, had⟩⟩
        rcases hex with ⟨a, ha2, halt, ⟨b, hkab⟩⟩
        have hb2 : 2 ≤ b := by
          by_cases hb1 : b ≤ 1
          · have hb_eq : b = 0 ∨ b = 1 := by omega
            rcases hb_eq with rfl | rfl
            · rw [Nat.mul_zero] at hkab; omega
            · rw [Nat.mul_one] at hkab; omega
          · omega
        have hb_lt : b < k := by
          by_cases hle : k ≤ b
          · exfalso
            have : 2 * k ≤ a * b := Nat.mul_le_mul ha2 hle
            omega
          · omega
        by_cases hamod : a % d ≠ 1
        · rcases ih a halt ha2 (Nat.dvd_trans ⟨b, hkab⟩ hkd) hamod with ⟨P, hPp, hPa, hPmod⟩
          exact ⟨P, hPp, Nat.dvd_trans hPa ⟨b, hkab⟩, hPmod⟩
        · have ha1 : a % d = 1 := by omega
          have hbmod : b % d ≠ 1 := by
            intro hb1
            have hk1 : k % d = 1 := by
              rw [hkab, Nat.mul_mod, ha1, hb1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
            exact hkmod hk1
          rcases ih b hb_lt hb2 (Nat.dvd_trans ⟨a, by rw [hkab, Nat.mul_comm]⟩ hkd) hbmod with ⟨P, hPp, hPb, hPmod⟩
          exact ⟨P, hPp, Nat.dvd_trans hPb ⟨a, by rw [hkab, Nat.mul_comm]⟩, hPmod⟩
  rcases aux N hN_ge (Nat.dvd_refl N) (by rw [hN_mod]; omega) with ⟨P, hPp, hPN, hPmod⟩
  refine ⟨P, hPp, ?_, hPmod⟩
  by_cases hPM : P ≤ M
  · exfalso
    have hP_fact : P ∣ fact M := dvd_fact (by have := hPp.1; omega) hPM
    have hP_mul : P ∣ d * fact M := Nat.dvd_trans hP_fact ⟨d, Nat.mul_comm _ _⟩
    have hP_1 : P ∣ 1 := by
      rcases hP_mul with ⟨x, hx⟩
      rcases hPN with ⟨y, hy⟩
      have hN1 : N + 1 = d * fact M := by dsimp only [N]; omega
      have hsub : P * x = P * y + 1 := by rw [← hx, ← hy, hN1]
      refine ⟨x - y, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have := Nat.dvd_one.mp hP_1
    have := hPp.1; omega
  · omega

private theorem filter_length_le_of_inj {α β : Type} (f : α → β) (L1 : List α) (L2 : List β)
    (hnd1 : L1.Nodup) (hinj : ∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y)
    (hsub : ∀ x ∈ L1, f x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd1
    have ha2 : f a ∈ L2 := hsub a List.mem_cons_self
    -- remove first occurrence of f a from L2? Use Classical decidability on β!
    have hrem : ∃ L2' : List β, L2'.length + 1 = L2.length ∧ ∀ y, y ∈ L2 → y ≠ f a → y ∈ L2' := by
      clear hnd1 hinj hsub hpt ih t
      induction L2 with
      | nil => simp at ha2
      | cons z zs ih2 =>
        by_cases hza : z = f a
        · subst hza; exact ⟨zs, by simp, fun y hy hne => by
            rcases List.mem_cons.mp hy with rfl | hzs
            · exact absurd rfl hne
            · exact hzs⟩
        · have hazs : f a ∈ zs := by
            rcases List.mem_cons.mp ha2 with rfl | h
            · exact absurd rfl hza
            · exact h
          rcases ih2 hazs with ⟨zs', hlen, hmem⟩
          refine ⟨z :: zs', by simp [hlen], fun y hy hne => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hzs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem y hzs hne)
    rcases hrem with ⟨L2', hlen, hmem⟩
    have iht := ih L2' hpt.2
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
      (fun x hx => hmem (f x) (hsub x (List.mem_cons_of_mem _ hx)) (fun hfx => hpt.1 (by
        have := hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hfx
        subst this; exact hx)))
    simp only [List.length_cons]
    omega

private theorem nodup_filter_aux {α : Type} (p : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hpa : p a
    · exact ih hpt.2
    · refine List.nodup_cons.mpr ⟨?_, ih hpt.2⟩
      intro hm
      exact hpt.1 (List.mem_filter.mp hm).1

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hpt := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hpt.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    have : x = a := hinj x a hfx
    subst this
    exact hpt.1 hx

private theorem exists_mem_not_mem {α : Type} (L1 L2 : List α) (hnd1 : L1.Nodup)
    (hlen : L2.length < L1.length) : ∃ x ∈ L1, x ∉ L2 := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ x ∈ L1, x ∈ L2 := fun x hx =>
    Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩
  have hle := filter_length_le_of_inj id L1 L2 hnd1 (fun _ _ _ _ h => h) hsub
  omega

private theorem inv_mod_mul_cancel {P v a b : Nat} (hP : IsPrime P) (hv_pos : 0 < v)
    (hv_lt : v < P) (ha_lt : a < P) (hb_lt : b < P) (heq : (a * v) % P = (b * v) % P) :
    a = b := by
  have hP_pos : 0 < P := by have := hP.1; omega
  let w := invMod P v
  have hvw : (v * w) % P = 1 := mul_invMod_eq_one hP (by rw [Nat.mod_eq_of_lt hv_lt]; omega)
  have ha_mod : a % P = (a * (v * w)) % P := by
    rw [Nat.mul_mod a (v * w) P, hvw, Nat.mul_one, Nat.mod_mod]
  have hb_mod : b % P = (b * (v * w)) % P := by
    rw [Nat.mul_mod b (v * w) P, hvw, Nat.mul_one, Nat.mod_mod]
  have h1 : (a * (v * w)) % P = (b * (v * w)) % P := by
    rw [← Nat.mul_assoc a v w, ← Nat.mul_assoc b v w]
    rw [Nat.mul_mod (a * v) w P, Nat.mul_mod (b * v) w P, heq]
  rw [← ha_mod, ← hb_mod, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1
  exact h1

/-- **Theorem 8 (`lonely_runner_universal_half_bound`)**: Every nonempty positive speed list `V`
    of length `k` admits a rational time `t = a / q` where all runners are at distance `≥ 1 / (2k)`. -/
theorem lonely_runner_universal_half_bound {V : List Nat} (hne : 1 ≤ V.length)
    (hpos : ∀ v ∈ V, 0 < v) : HasLonelyTime (2 * V.length) V := by
  by_cases hk1 : V.length = 1
  · cases V with
    | nil => simp at hne
    | cons v t =>
      cases t with
      | nil =>
        have hv : 0 < v := hpos v List.mem_cons_self
        simpa [hk1] using lonely_runner_k1 hv
      | cons _ _ => simp at hk1
  · have hk2 : 2 ≤ V.length := by omega
    let k := V.length
    let d := 2 * k
    let M := max d (listMax V) + 1
    have hM : 2 ≤ M := by dsimp only [M, d]; omega
    have hd : 3 ≤ d := by dsimp only [d]; omega
    have hdM : d ≤ M := by dsimp only [M]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
    rcases exists_prime_gt_not_mod_one M d hM hd hdM with ⟨P, hP_p, hPM, hPmod⟩
    have hP_ge5 : 5 ≤ P := by have := hP_p.1; omega
    have hv_lt_P : ∀ v ∈ V, v < P := fun v hv => by
      have h1 : v ≤ listMax V := le_listMax hv
      have h2 : listMax V ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      omega
    let badR := (List.range P).filter (fun r =>
      decide (1 ≤ r ∧ (d * r < P ∨ (d - 1) * P < d * r)))
    let badLo := (List.range P).filter (fun r => decide (1 ≤ r ∧ d * r < P))
    let badHi := (List.range P).filter (fun r => decide (1 ≤ r ∧ (d - 1) * P < d * r))
    have hbadLo_len : badLo.length ≤ (P - 1) / d := by
      let T := (List.range ((P - 1) / d)).map (fun i => i + 1)
      have hle := filter_length_le_of_inj id badLo T
        (nodup_filter_aux _ List.nodup_range) (fun _ _ _ _ h => h) (fun r hr => by
          simp only [badLo, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
          simp only [T, List.mem_map, List.mem_range]
          refine ⟨r - 1, ?_, by dsimp only [id]; omega⟩
          have hdiv := Nat.div_add_mod (P - 1) d
          have hdr : d * r ≤ P - 1 := by omega
          by_cases hlt : r - 1 < (P - 1) / d
          · exact hlt
          · exfalso
            have hge : (P - 1) / d + 1 ≤ r := by omega
            have hmul : d * ((P - 1) / d + 1) ≤ d * r := Nat.mul_le_mul_left d hge
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hmod_lt : (P - 1) % d < d := Nat.mod_lt _ (by omega)
            have hmul_le : d * ((P - 1) / d) + d ≤ P - 1 := by omega
            omega)
      simpa [T, List.length_map, List.length_range] using hle
    have hbadHi_len : badHi.length ≤ badLo.length := by
      refine filter_length_le_of_inj (fun r => P - r) badHi badLo
        (nodup_filter_aux _ List.nodup_range) ?_ ?_
      · intro x hx y hy hxy
        simp only [badHi, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
        omega
      · intro r hr
        simp only [badHi, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
        simp only [badLo, List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have h1 : (d - 1) * P + P = d * P := by
          calc (d - 1) * P + P = (d - 1) * P + 1 * P := by rw [Nat.one_mul]
            _ = ((d - 1) + 1) * P := (Nat.add_mul _ _ _).symm
            _ = d * P := by congr 1; omega
        omega
    have hbadR_sub : ∀ r ∈ badR, r ∈ badLo ++ badHi := by
      intro r hr
      simp only [badR, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
      rw [List.mem_append]
      rcases hr.2.2 with hlo | hhi
      · left; simp only [badLo, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hr.1, hr.2.1, hlo⟩
      · right; simp only [badHi, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hr.1, hr.2.1, hhi⟩
    have hbadR_len : badR.length ≤ 2 * ((P - 1) / d) := by
      have hle := filter_length_le_of_inj id badR (badLo ++ badHi)
        (nodup_filter_aux _ List.nodup_range) (fun _ _ _ _ h => h) hbadR_sub
      rw [List.length_append] at hle
      omega
    let badA (v : Nat) : List Nat :=
      (List.range P).filter (fun a =>
        decide (1 ≤ a ∧ (d * ((a * v) % P) < P ∨ (d - 1) * P < d * ((a * v) % P))))
    have hbadA_len : ∀ v ∈ V, (badA v).length ≤ 2 * ((P - 1) / d) := by
      intro v hv
      have hv_pos := hpos v hv
      have hv_lt := hv_lt_P v hv
      have hle := filter_length_le_of_inj (fun a => (a * v) % P) (badA v) badR
        (nodup_filter_aux _ List.nodup_range)
        (fun a ha b hb heq => by
          simp only [badA, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
          exact inv_mod_mul_cancel hP_p hv_pos hv_lt ha.1 hb.1 heq)
        (fun a ha => by
          simp only [badA, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
          simp only [badR, List.mem_filter, List.mem_range, decide_eq_true_eq]
          have hmod_lt : (a * v) % P < P := Nat.mod_lt _ (by omega)
          have hmod_pos : 1 ≤ (a * v) % P := by
            by_cases h0 : (a * v) % P = 0
            · exfalso
              have heq0 : (a * v) % P = (0 * v) % P := by simp [h0]
              have ha0 := inv_mod_mul_cancel hP_p hv_pos hv_lt ha.1 (by omega) heq0
              omega
            · omega
          exact ⟨hmod_lt, hmod_pos, ha.2.2⟩)
      omega
    let allBad := V.flatMap badA
    have hallBad_len : allBad.length ≤ k * (2 * ((P - 1) / d)) := by
      have aux : ∀ L : List Nat, (∀ v ∈ L, (badA v).length ≤ 2 * ((P - 1) / d)) →
          (L.flatMap badA).length ≤ L.length * (2 * ((P - 1) / d)) := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have hx := hL x List.mem_cons_self
          have ixs := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
          rw [Nat.add_mul, Nat.one_mul]
          omega
      exact aux V hbadA_len
    have hallBad_lt : allBad.length < P - 1 := by
      have hdiv := Nat.div_add_mod (P - 1) d
      have hmod_ne0 : (P - 1) % d ≠ 0 := by
        intro h0
        apply hPmod
        have h1 : P = d * ((P - 1) / d) + 1 := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmul_eq : k * (2 * ((P - 1) / d)) = d * ((P - 1) / d) := by
        dsimp only [d]; rw [← Nat.mul_assoc, Nat.mul_comm k 2]
      omega
    let goodList := (List.range (P - 1)).map (fun i => i + 1)
    have hgood_nd : goodList.Nodup :=
      nodup_map_of_inj (fun x y h => by omega) List.nodup_range
    have hgood_len : goodList.length = P - 1 := by simp [goodList]
    rcases exists_mem_not_mem goodList allBad hgood_nd (by omega) with ⟨a, ha_good, ha_not_bad⟩
    simp only [goodList, List.mem_map, List.mem_range] at ha_good
    rcases ha_good with ⟨i, hi, rfl⟩
    refine ⟨P, i + 1, ?_⟩
    intro v hv
    have hnot : i + 1 ∉ badA v := fun hmem =>
      ha_not_bad (List.mem_flatMap.mpr ⟨v, hv, hmem⟩)
    simp only [badA, List.mem_filter, List.mem_range, decide_eq_true_eq] at hnot
    have h1 : ¬ (d * (((i + 1) * v) % P) < P ∨ (d - 1) * P < d * (((i + 1) * v) % P)) := fun h =>
      hnot ⟨by omega, by omega, h⟩
    refine ⟨by omega, ?_, ?_⟩
    · exact Nat.le_of_not_lt (fun h => h1 (Or.inl h))
    · exact Nat.le_of_not_lt (fun h => h1 (Or.inr h))

/-- **Theorem 9 (`lonely_runner_sharpness`)**: For every `k ≥ 1`, the threshold `1 / (k + 1)`
    cannot be strictly improved on `[1, 2, ..., k]`: no `q > 0, a` can achieve
    `q < (k + 1) * ((a * i) % q) < k * q` simultaneously for all `1 ≤ i ≤ k`. -/
theorem lonely_runner_sharpness {k : Nat} (hk : 1 ≤ k) :
    ¬ ∃ q a : Nat, 0 < q ∧ ∀ i : Nat, 1 ≤ i → i ≤ k →
      q < (k + 1) * ((a * i) % q) ∧ (k + 1) * ((a * i) % q) < k * q := by
  rintro ⟨q, a, hq_pos, hall⟩
  let bin := fun i : Nat => ((k + 1) * ((a * i) % q)) / q
  let L1 := (List.range k).map (fun i => i + 1)
  let B := (List.range (k - 1)).map (fun b => b + 1)
  have hL1_nd : L1.Nodup := nodup_map_of_inj (fun x y h => by omega) List.nodup_range
  have hL1_len : L1.length = k := by simp [L1]
  have hB_len : B.length = k - 1 := by simp [B]
  have hbin_in : ∀ i ∈ L1, bin i ∈ B := by
    intro i hi
    simp only [L1, List.mem_map, List.mem_range] at hi
    rcases hi with ⟨j, hj, rfl⟩
    have hi1 := hall (j + 1) (by omega) (by omega)
    simp only [B, List.mem_map, List.mem_range]
    have hdiv := Nat.div_add_mod ((k + 1) * ((a * (j + 1)) % q)) q
    have hmod_lt := Nat.mod_lt ((k + 1) * ((a * (j + 1)) % q)) hq_pos
    have hb_ge1 : 1 ≤ bin (j + 1) := by
      by_cases h0 : bin (j + 1) = 0
      · exfalso; dsimp only [bin] at h0; rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
      · omega
    have hb_le : bin (j + 1) ≤ k - 1 := by
      by_cases hge : k ≤ bin (j + 1)
      · exfalso
        have hmul : q * k ≤ q * bin (j + 1) := Nat.mul_le_mul_left q hge
        rw [Nat.mul_comm q k] at hmul
        dsimp only [bin] at hmul hdiv
        omega
      · omega
    exact ⟨bin (j + 1) - 1, by omega, by omega⟩
  have hnot_inj : ¬ (∀ i ∈ L1, ∀ j ∈ L1, bin i = bin j → i = j) := by
    intro hinj
    have hle := filter_length_le_of_inj bin L1 B hL1_nd hinj hbin_in
    omega
  have hex_pair : ∃ i ∈ L1, ∃ j ∈ L1, i < j ∧ bin i = bin j := by
    apply Classical.byContradiction
    intro hno
    apply hnot_inj
    intro i hi j hj heq
    by_cases hij : i = j
    · exact hij
    · exfalso
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact hno ⟨i, hi, j, hj, hlt, heq⟩
      · exact hno ⟨j, hj, i, hi, hgt, heq.symm⟩
  rcases hex_pair with ⟨i, hi, j, hj, hij_lt, hbin_eq⟩
  simp only [L1, List.mem_map, List.mem_range] at hi hj
  rcases hi with ⟨i', hi', rfl⟩
  rcases hj with ⟨j', hj', rfl⟩
  let x := (a * (i' + 1)) % q
  let y := (a * (j' + 1)) % q
  have hx_lt : x < q := Nat.mod_lt _ hq_pos
  have hy_lt : y < q := Nat.mod_lt _ hq_pos
  let b := bin (i' + 1)
  have hbx : b * q ≤ (k + 1) * x ∧ (k + 1) * x < (b + 1) * q := by
    have hdiv : q * b + ((k + 1) * x) % q = (k + 1) * x := Nat.div_add_mod ((k + 1) * x) q
    have hmod_lt := Nat.mod_lt ((k + 1) * x) hq_pos
    rw [Nat.mul_comm q b] at hdiv
    have hbq1 : (b + 1) * q = b * q + q := Nat.succ_mul b q
    omega
  have hby : b * q ≤ (k + 1) * y ∧ (k + 1) * y < (b + 1) * q := by
    have hdiv : q * b + ((k + 1) * y) % q = (k + 1) * y := by
      dsimp only [b]; rw [hbin_eq]; exact Nat.div_add_mod ((k + 1) * y) q
    have hmod_lt := Nat.mod_lt ((k + 1) * y) hq_pos
    rw [Nat.mul_comm q b] at hdiv
    have hbq1 : (b + 1) * q = b * q + q := Nat.succ_mul b q
    omega
  let d := (j' + 1) - (i' + 1)
  have hd_bounds : 1 ≤ d ∧ d ≤ k := by dsimp only [d]; omega
  have hd_hall := hall d hd_bounds.1 hd_bounds.2
  have haj_eq : a * (j' + 1) = a * (i' + 1) + a * d := by
    have h1 : (i' + 1) + d = j' + 1 := by dsimp only [d]; omega
    rw [← h1, Nat.mul_add]
  by_cases hxy : x ≤ y
  · have had_mod : (a * d) % q = y - x := by
      have hsub_lt : y - x < q := by omega
      have hq1 : a * (i' + 1) = q * (a * (i' + 1) / q) + x := (Nat.div_add_mod (a * (i' + 1)) q).symm
      have hq2 : a * (j' + 1) = q * (a * (j' + 1) / q) + y := (Nat.div_add_mod (a * (j' + 1)) q).symm
      have hdiff_eq : q * (a * (j' + 1) / q) + y = q * (a * (i' + 1) / q) + x + a * d := by
        rw [← hq2, ← hq1, haj_eq]
      have hq_le : a * (i' + 1) / q ≤ a * (j' + 1) / q := Nat.div_le_div_right (by omega)
      have hq_mul_le : q * (a * (i' + 1) / q) ≤ q * (a * (j' + 1) / q) := Nat.mul_le_mul_left q hq_le
      have hms : q * (a * (j' + 1) / q - a * (i' + 1) / q) = q * (a * (j' + 1) / q) - q * (a * (i' + 1) / q) :=
        Nat.mul_sub_left_distrib _ _ _
      have had_eq : a * d = q * (a * (j' + 1) / q - a * (i' + 1) / q) + (y - x) := by
        rw [hms]
        omega
      rw [had_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
    have hdiff_mul : (k + 1) * (y - x) < q := by
      rw [Nat.mul_sub_left_distrib]
      have hbq : (b + 1) * q = b * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [had_mod] at hd_hall
    omega
  · have hyx : y < x := by omega
    have had_mod : (a * d) % q = q - (x - y) := by
      have hsub_lt : q - (x - y) < q := by omega
      have hq1 : a * (i' + 1) = q * (a * (i' + 1) / q) + x := (Nat.div_add_mod (a * (i' + 1)) q).symm
      have hq2 : a * (j' + 1) = q * (a * (j' + 1) / q) + y := (Nat.div_add_mod (a * (j' + 1)) q).symm
      have hdiff_eq : q * (a * (j' + 1) / q) + y = q * (a * (i' + 1) / q) + x + a * d := by
        rw [← hq2, ← hq1, haj_eq]
      have hq_lt : a * (i' + 1) / q < a * (j' + 1) / q := by
        by_cases hle : a * (j' + 1) / q ≤ a * (i' + 1) / q
        · exfalso
          have : q * (a * (j' + 1) / q) ≤ q * (a * (i' + 1) / q) := Nat.mul_le_mul_left q hle
          omega
        · omega
      have h1 : q * (a * (i' + 1) / q) + q ≤ q * (a * (j' + 1) / q) := by
        have : a * (i' + 1) / q + 1 ≤ a * (j' + 1) / q := hq_lt
        have hmul := Nat.mul_le_mul_left q this
        rw [Nat.mul_add, Nat.mul_one] at hmul
        exact hmul
      have hms1 : q * (a * (j' + 1) / q - a * (i' + 1) / q - 1) =
          q * (a * (j' + 1) / q - a * (i' + 1) / q) - q * 1 :=
        Nat.mul_sub_left_distrib _ _ _
      have hms2 : q * (a * (j' + 1) / q - a * (i' + 1) / q) =
          q * (a * (j' + 1) / q) - q * (a * (i' + 1) / q) :=
        Nat.mul_sub_left_distrib _ _ _
      have had_eq : a * d = q * (a * (j' + 1) / q - a * (i' + 1) / q - 1) + (q - (x - y)) := by
        rw [hms1, hms2, Nat.mul_one]
        omega
      rw [had_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
    have hdiff_mul : (k + 1) * (x - y) < q := by
      rw [Nat.mul_sub_left_distrib]
      have hbq : (b + 1) * q = b * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul_hi : k * q < (k + 1) * (q - (x - y)) := by
      rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.one_mul]
      omega
    rw [had_mod] at hd_hall
    omega

end LonelyRunner
