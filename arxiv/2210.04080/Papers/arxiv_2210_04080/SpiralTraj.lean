module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.NoAxisVisible

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantized-Speed Carrier and Spiral-Search Trajectories (`NoAxis / VisibleBoundary`)

This module defines the speed quantization grid (`spiralAlpha = 51 / 50`, `qSpeed`, `inferSpeed`)
and pre-collision carrier/search trajectories (`spiralSoloTraj`, `spiralSearchTraj`) used by
`spiralVisibleBoundaryAlg` in `Papers.arxiv_2210_04080.SpiralAlg`.

## Main definitions

- `spiralAlpha`, `spiralWait`, `spiralRadius`: parameters `51 / 50`, `23 / 25`, `1 / 2`.
- `qSpeed`, `inferSpeed`: quantized speed and exact arrival-time recovery.
- `spiralDepTime`, `spiralSoloEnd`, `spiralSoloTraj`, `spiralSearchTraj`: carrier and spiral-search
  trajectories.

## Main results

- `inferSpeed_eq_qSpeed`: exact recovery of `qSpeed v` from `t_arr ∈ (w D / u, α w D / u]`.
- `spiralSoloTraj_lip`, `spiralSearchTraj_lip`: Lipschitz bounds.
- `spiralSoloTraj_transform`, `spiralSearchTraj_transform`: rigid-motion equivariance.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Speed quantization and exact arrival-time inference -/

/-- Quantization grid base `α = 51 / 50`. -/
@[expose]
public noncomputable def spiralAlpha : ℝ := 51 / 50

/-- Target departure threshold `w = 23 / 25` (relative to `D / qSpeed v`). -/
@[expose]
public noncomputable def spiralWait : ℝ := 23 / 25

/-- Spiral interception radius fraction `r₀ = 1 / 2`. -/
@[expose]
public noncomputable def spiralRadius : ℝ := 1 / 2

/-- Value of `spiralAlpha`. -/
public lemma spiralAlpha_val : spiralAlpha = 51 / 50 := rfl

/-- Value of `spiralWait`. -/
public lemma spiralWait_val : spiralWait = 23 / 25 := rfl

/-- Value of `spiralRadius`. -/
public lemma spiralRadius_val : spiralRadius = 1 / 2 := rfl

/-- Quantized speed `u = α ^ ⌊log_α v⌋ ∈ (v / α, v]`. -/
public noncomputable def qSpeed (v : ℝ) : ℝ :=
  spiralAlpha ^ (⌊Real.log v / Real.log spiralAlpha⌋ : ℤ)

/-- Speed inferred by a late-arriving robot from its arrival time `t_arr` and critical distance `D`
alone: `u₀ = α ^ (⌊log_α (w * D / t_arr)⌋ + 1)`. -/
public noncomputable def inferSpeed (D t_arr : ℝ) : ℝ :=
  spiralAlpha ^ (⌊Real.log (spiralWait * D / t_arr) / Real.log spiralAlpha⌋ + 1 : ℤ)

private lemma log_spiralAlpha_pos : 0 < Real.log spiralAlpha :=
  Real.log_pos (by norm_num [spiralAlpha])

private lemma spiralAlpha_pos : 0 < spiralAlpha := by norm_num [spiralAlpha]

private lemma exp_int_mul_log_alpha (k : ℤ) :
    Real.exp ((k : ℝ) * Real.log spiralAlpha) = spiralAlpha ^ k := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos spiralAlpha_pos k)]

/-- Positivity of `qSpeed v`. -/
public lemma qSpeed_pos (v : ℝ) : 0 < qSpeed v :=
  zpow_pos spiralAlpha_pos _

/-- Upper bound `qSpeed v ≤ v` for `0 < v`. -/
public lemma qSpeed_le {v : ℝ} (hv : 0 < v) : qSpeed v ≤ v := by
  unfold qSpeed
  have hlog : 0 < Real.log spiralAlpha := log_spiralAlpha_pos
  let k : ℤ := ⌊Real.log v / Real.log spiralAlpha⌋
  have hk : (k : ℝ) * Real.log spiralAlpha ≤ Real.log v :=
    (le_div_iff₀ hlog).mp (Int.floor_le _)
  have hexp : Real.exp ((k : ℝ) * Real.log spiralAlpha) ≤ Real.exp (Real.log v) :=
    Real.exp_le_exp.mpr hk
  rw [Real.exp_log hv, exp_int_mul_log_alpha] at hexp
  exact hexp

/-- Lower bound `v < spiralAlpha * qSpeed v` for `0 < v`. -/
public lemma lt_mul_qSpeed {v : ℝ} (hv : 0 < v) : v < spiralAlpha * qSpeed v := by
  unfold qSpeed
  have hlog : 0 < Real.log spiralAlpha := log_spiralAlpha_pos
  let k : ℤ := ⌊Real.log v / Real.log spiralAlpha⌋
  have hk : Real.log v < ((k : ℝ) + 1) * Real.log spiralAlpha :=
    (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)
  have hexp : Real.exp (Real.log v) < Real.exp (((k : ℝ) + 1) * Real.log spiralAlpha) :=
    Real.exp_lt_exp.mpr hk
  rw [Real.exp_log hv, add_mul, one_mul, Real.exp_add, exp_int_mul_log_alpha,
    Real.exp_log spiralAlpha_pos, mul_comm] at hexp
  exact hexp

/-- Positivity of `inferSpeed D t_arr`. -/
public lemma inferSpeed_pos (D t_arr : ℝ) : 0 < inferSpeed D t_arr :=
  zpow_pos spiralAlpha_pos _

/-- The inferred departure time `w * D / inferSpeed D t_arr` is strictly earlier than `t_arr`. -/
public lemma spiralWait_div_inferSpeed_lt {D t_arr : ℝ} (hD : 0 < D) (ht : 0 < t_arr) :
    spiralWait * D / inferSpeed D t_arr < t_arr := by
  unfold inferSpeed
  have hlog : 0 < Real.log spiralAlpha := log_spiralAlpha_pos
  have hq : 0 < spiralWait * D / t_arr :=
    div_pos (mul_pos (by norm_num [spiralWait]) hD) ht
  let m : ℤ := ⌊Real.log (spiralWait * D / t_arr) / Real.log spiralAlpha⌋
  have hm : Real.log (spiralWait * D / t_arr) < ((m : ℝ) + 1) * Real.log spiralAlpha :=
    (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)
  have hexp : spiralWait * D / t_arr < spiralAlpha ^ (m + 1 : ℤ) := by
    have h1 := Real.exp_lt_exp.mpr hm
    rw [Real.exp_log hq, ← Int.cast_one, ← Int.cast_add, exp_int_mul_log_alpha] at h1
    exact h1
  rw [div_lt_iff₀ (zpow_pos spiralAlpha_pos _)]
  have := (div_lt_iff₀ ht).mp hexp
  linarith

/-- Whenever `t_arr ∈ (w * D / qSpeed v, α * (w * D / qSpeed v)]`, `inferSpeed D t_arr` recovers
`qSpeed v` exactly without knowing `v`. -/
public lemma inferSpeed_eq_qSpeed {D t_arr v : ℝ} (hD : 0 < D)
    (hlo : spiralWait * D / qSpeed v < t_arr)
    (hhi : t_arr ≤ spiralAlpha * (spiralWait * D / qSpeed v)) :
    inferSpeed D t_arr = qSpeed v := by
  have ht : 0 < t_arr :=
    lt_trans (div_pos (mul_pos (by norm_num [spiralWait]) hD) (qSpeed_pos v)) hlo
  have hlog : 0 < Real.log spiralAlpha := log_spiralAlpha_pos
  let k : ℤ := ⌊Real.log v / Real.log spiralAlpha⌋
  have hq : qSpeed v = spiralAlpha ^ k := rfl
  have hlt : spiralWait * D / t_arr < spiralAlpha ^ k := by
    rw [div_lt_iff₀ ht]
    have h1 := (div_lt_iff₀ (qSpeed_pos v)).mp hlo
    rw [hq] at h1; linarith
  have hge : spiralAlpha ^ (k - 1 : ℤ) ≤ spiralWait * D / t_arr := by
    rw [le_div_iff₀ ht, zpow_sub₀ spiralAlpha_pos.ne', zpow_one]
    have h1 : t_arr * (spiralAlpha ^ k / spiralAlpha) ≤
        (spiralAlpha * (spiralWait * D / spiralAlpha ^ k)) * (spiralAlpha ^ k / spiralAlpha) :=
      mul_le_mul_of_nonneg_right (by rwa [hq] at hhi)
        (div_nonneg (zpow_pos spiralAlpha_pos _).le spiralAlpha_pos.le)
    have hsimp : (spiralAlpha * (spiralWait * D / spiralAlpha ^ k)) *
        (spiralAlpha ^ k / spiralAlpha) = spiralWait * D := by
      have ha : spiralAlpha ≠ 0 := spiralAlpha_pos.ne'
      have hak : spiralAlpha ^ k ≠ 0 := (zpow_pos spiralAlpha_pos _).ne'
      field_simp
    linarith
  have hq_pos : 0 < spiralWait * D / t_arr :=
    div_pos (mul_pos (by norm_num [spiralWait]) hD) ht
  have hfloor_lo :
      ((k - 1 : ℤ) : ℝ) ≤ Real.log (spiralWait * D / t_arr) / Real.log spiralAlpha := by
    rw [le_div_iff₀ hlog]
    have := Real.log_le_log (zpow_pos spiralAlpha_pos _) hge
    rwa [Real.log_zpow] at this
  have hfloor_hi :
      Real.log (spiralWait * D / t_arr) / Real.log spiralAlpha < ((k - 1 : ℤ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hlog]
    have h1 := Real.log_lt_log hq_pos hlt
    rw [Real.log_zpow] at h1
    have hcast : (((k - 1 : ℤ) : ℝ) + 1) = (k : ℝ) := by push_cast; ring
    rwa [hcast]
  have hfl : ⌊Real.log (spiralWait * D / t_arr) / Real.log spiralAlpha⌋ = k - 1 :=
    Int.floor_eq_iff.mpr ⟨hfloor_lo, hfloor_hi⟩
  unfold inferSpeed
  rw [hfl, sub_add_cancel]
  exact hq.symm

/-! ### Pre-collision carrier and spiral-search trajectories -/

/-- Departure time from `S` for a robot with initial position `p`, critical distance `D`, and
speed `v`: waits until global time `w * D / qSpeed v` if it arrives early, or waits `D / v`
if it arrives late. -/
public noncomputable def spiralDepTime (p S : Plane) (D v : ℝ) : ℝ :=
  let t_arr := dist p S / v
  let u := qSpeed v
  if t_arr ≤ spiralWait * D / u then spiralWait * D / u else t_arr + D / v

/-- Solo delivery completion time for `spiralSoloTraj`. -/
public noncomputable def spiralSoloEnd (p S : Plane) (D v : ℝ) : ℝ :=
  let t_arr := dist p S / v
  let u := qSpeed v
  if t_arr ≤ spiralWait * D / u then
    (spiralWait + spiralRadius) * D / u + (1 - spiralRadius) * D / v
  else
    t_arr + 2 * D / v

/-- Pre-collision solo carrier trajectory of `spiralVisibleBoundaryAlg`. -/
public noncomputable def spiralSoloTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let t_arr := dist p S / v
  let u := qSpeed v
  if t_arr ≤ spiralWait * D / u then
    let t_dep := spiralWait * D / u
    let t_mid := t_dep + spiralRadius * D / u
    if t ≤ t_arr then segTraj p S 0 t_arr t
    else if t ≤ t_dep then S
    else if t ≤ t_mid then S + (u * (t - t_dep)) • O eastVec
    else S + (spiralRadius * D + v * (t - t_mid)) • O eastVec
  else
    waitThenRay p S (O eastVec) v (t_arr + D / v) t

/-- Pre-collision spiral-interception search trajectory when arriving at `S` after the bomb is
already gone: executes at most one radial segment and one finite `2π` logarithmic spiral. -/
public noncomputable def spiralSearchTraj (p S : Plane) (O : PlaneIsometry) (D v t : ℝ) : Plane :=
  let t_arr := dist p S / v
  if t ≤ t_arr then segTraj p S 0 t_arr t
  else if 0 < t_arr then
    let u₀ := inferSpeed D t_arr
    let t_base := spiralWait * D / u₀
    if u₀ < v then
      let t_cone := (v * t_arr - u₀ * t_base) / (v - u₀)
      let t_cap := t_base + spiralRadius * D / u₀
      if t_cone ≤ t_cap then
        let t_stop := min (spiralEndTime u₀ v t_base t_cone) t_cap
        if t ≤ t_cone then S + (v * (t - t_arr)) • O eastVec
        else if t ≤ t_stop then S + O (spiralTraj u₀ v t_base t_cone 0 t)
        else S + O (spiralTraj u₀ v t_base t_cone 0 t_stop)
      else S
    else S
  else S

/-- `spiralDepTime` in the early regime. -/
public lemma spiralDepTime_of_le {p S : Plane} {D v : ℝ}
    (h : dist p S / v ≤ spiralWait * D / qSpeed v) :
    spiralDepTime p S D v = spiralWait * D / qSpeed v := by
  unfold spiralDepTime; simp only [h, ↓reduceIte]

/-- `spiralDepTime` in the late regime. -/
public lemma spiralDepTime_of_gt {p S : Plane} {D v : ℝ}
    (h : spiralWait * D / qSpeed v < dist p S / v) :
    spiralDepTime p S D v = dist p S / v + D / v := by
  unfold spiralDepTime; simp only [not_le.mpr h, ↓reduceIte]

/-- `spiralSoloEnd` in the early regime. -/
public lemma spiralSoloEnd_of_le {p S : Plane} {D v : ℝ}
    (h : dist p S / v ≤ spiralWait * D / qSpeed v) :
    spiralSoloEnd p S D v =
      (spiralWait + spiralRadius) * D / qSpeed v + (1 - spiralRadius) * D / v := by
  unfold spiralSoloEnd; simp only [h, ↓reduceIte]

/-- `spiralSoloEnd` in the late regime. -/
public lemma spiralSoloEnd_of_gt {p S : Plane} {D v : ℝ}
    (h : spiralWait * D / qSpeed v < dist p S / v) :
    spiralSoloEnd p S D v = dist p S / v + 2 * D / v := by
  unfold spiralSoloEnd; simp only [not_le.mpr h, ↓reduceIte]

/-- Arrival time never exceeds `spiralDepTime`. -/
public lemma arr_le_spiralDepTime {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    dist p S / v ≤ spiralDepTime p S D v := by
  unfold spiralDepTime
  dsimp only
  split_ifs with h
  · exact h
  · linarith [div_pos hD hv]

/-- `spiralDepTime` is strictly positive. -/
public lemma spiralDepTime_pos {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    0 < spiralDepTime p S D v := by
  unfold spiralDepTime
  dsimp only
  split_ifs
  · exact div_pos (mul_pos (by norm_num [spiralWait]) hD) (qSpeed_pos v)
  · linarith [div_nonneg (dist_nonneg (x := p) (y := S)) hv.le, div_pos hD hv]

/-- `spiralDepTime` is at most the Algorithm 3 wait time `t_arr + D / v`. -/
public lemma spiralDepTime_le_arr_add {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    spiralDepTime p S D v ≤ dist p S / v + D / v := by
  unfold spiralDepTime
  dsimp only
  split_ifs
  · have hlt := lt_mul_qSpeed hv
    have hu := qSpeed_pos v
    have h1 : spiralWait * D / qSpeed v ≤ D / v := by
      rw [div_le_div_iff₀ hu hv]
      have hαw : spiralWait * spiralAlpha < 1 := by norm_num [spiralWait, spiralAlpha]
      have hw : 0 < spiralWait := by norm_num [spiralWait]
      have hmul : spiralWait * v < qSpeed v := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hmul hD]
    linarith [div_nonneg (dist_nonneg (x := p) (y := S)) hv.le]
  · exact le_rfl

/-- `spiralDepTime` never exceeds `spiralSoloEnd`. -/
public lemma spiralDepTime_le_soloEnd {p S : Plane} {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    spiralDepTime p S D v ≤ spiralSoloEnd p S D v := by
  unfold spiralDepTime spiralSoloEnd
  dsimp only
  split_ifs
  · have h1 : (spiralWait + spiralRadius) * D / qSpeed v =
        spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := by ring
    have h2 : 0 < spiralRadius * D / qSpeed v :=
      div_pos (mul_pos (by norm_num [spiralRadius]) hD) (qSpeed_pos v)
    have h3 : 0 < (1 - spiralRadius) * D / v :=
      div_pos (mul_pos (by norm_num [spiralRadius]) hD) hv
    linarith
  · have : dist p S / v + 2 * D / v = dist p S / v + D / v + D / v := by ring
    linarith [div_pos hD hv]

/-- Initial position of `spiralSoloTraj`. -/
public lemma spiralSoloTraj_zero {p S : Plane} {O : PlaneIsometry} {D v : ℝ} (hv : 0 < v) :
    spiralSoloTraj p S O D v 0 = p := by
  unfold spiralSoloTraj
  dsimp only
  have h0 : (0 : ℝ) ≤ dist p S / v := div_nonneg dist_nonneg hv.le
  by_cases he : dist p S / v ≤ spiralWait * D / qSpeed v
  · simp only [he, h0, ↓reduceIte, segTraj_of_le le_rfl]
  · simp only [he, ↓reduceIte]
    rw [waitThenRay_of_le_arr h0, segTraj_of_le le_rfl]

/-- Initial position of `spiralSearchTraj`. -/
public lemma spiralSearchTraj_zero {p S : Plane} {O : PlaneIsometry} {D v : ℝ} (hv : 0 < v) :
    spiralSearchTraj p S O D v 0 = p := by
  unfold spiralSearchTraj
  have h0 : (0 : ℝ) ≤ dist p S / v := div_nonneg dist_nonneg hv.le
  simp only [h0, ↓reduceIte, segTraj_of_le le_rfl]

/-- `spiralSoloTraj` is at `S` at departure time `spiralDepTime`. -/
public lemma spiralSoloTraj_at_dep {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    spiralSoloTraj p S O D v (spiralDepTime p S D v) = S := by
  by_cases h : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralDepTime_of_le h]
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    have hdep_nn : 0 ≤ dist p S / v := div_nonneg dist_nonneg hv.le
    by_cases ha : spiralWait * D / qSpeed v ≤ dist p S / v
    · simp only [ha, ↓reduceIte]
      rw [le_antisymm ha h]
      exact segTraj_right hdep_nn fun h0 ↦
        dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
    · simp only [ha, le_refl, ↓reduceIte]
  · rw [spiralDepTime_of_gt (lt_of_not_ge h)]
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    exact waitThenRay_of_arr_le_rel hv (by linarith [div_pos hD hv]) le_rfl

/-- `spiralSoloTraj` reaches distance `≥ D` from `S` at `spiralSoloEnd`. -/
public lemma spiralSoloTraj_at_end {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    D ≤ dist (spiralSoloTraj p S O D v (spiralSoloEnd p S D v)) S := by
  by_cases h : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralSoloEnd_of_le h]
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    have hu : 0 < qSpeed v := qSpeed_pos v
    have hdep_eq : (spiralWait + spiralRadius) * D / qSpeed v =
        spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := by ring
    have hrem_pos : 0 < (1 - spiralRadius) * D / v :=
      div_pos (mul_pos (by norm_num [spiralRadius]) hD) hv
    have hrad_pos : 0 < spiralRadius * D / qSpeed v :=
      div_pos (mul_pos (by norm_num [spiralRadius]) hD) hu
    have hn1 : ¬ (spiralWait + spiralRadius) * D / qSpeed v + (1 - spiralRadius) * D / v ≤
        dist p S / v := by linarith
    have hn2 : ¬ (spiralWait + spiralRadius) * D / qSpeed v + (1 - spiralRadius) * D / v ≤
        spiralWait * D / qSpeed v := by linarith
    have hn3 : ¬ (spiralWait + spiralRadius) * D / qSpeed v + (1 - spiralRadius) * D / v ≤
        spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := by linarith
    simp only [hn1, hn2, hn3, ↓reduceIte]
    have hcoef : spiralRadius * D + v * ((spiralWait + spiralRadius) * D / qSpeed v +
        (1 - spiralRadius) * D / v - (spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v)) =
        D := by
      have hv' : v ≠ 0 := hv.ne'; field_simp; ring
    rw [hcoef, dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
      Real.norm_eq_abs, abs_of_pos hD]
  · rw [spiralSoloEnd_of_gt (lt_of_not_ge h)]
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    rw [waitThenRay_of_ge_rel hv (by linarith [div_pos hD hv])
      (by have : dist p S / v + 2 * D / v = dist p S / v + D / v + D / v := by ring
          linarith [div_pos hD hv])]
    have hcoef : v * (dist p S / v + 2 * D / v - (dist p S / v + D / v)) = D := by
      have hv' : v ≠ 0 := hv.ne'; field_simp; ring
    rw [hcoef, dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
      Real.norm_eq_abs, abs_of_pos hD]

/-- `spiralSoloTraj` is `v`-Lipschitz on `[0, spiralSoloEnd]`. -/
public lemma spiralSoloTraj_lip {p S : Plane} {O : PlaneIsometry} {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 (spiralSoloEnd p S D v),
    ∀ t' ∈ Set.Icc 0 (spiralSoloEnd p S D v),
      dist (spiralSoloTraj p S O D v t) (spiralSoloTraj p S O D v t') ≤ v * |t - t'| := by
  by_cases h : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralSoloEnd_of_le h]
    let t_arr := dist p S / v
    let u := qSpeed v
    let t_dep := spiralWait * D / u
    let t_mid := t_dep + spiralRadius * D / u
    let T := (spiralWait + spiralRadius) * D / u + (1 - spiralRadius) * D / v
    have hu : 0 < u := qSpeed_pos v
    have huv : u ≤ v := qSpeed_le hv
    have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
    have h1 : t_arr ≤ t_dep := h
    have h2 : t_dep < t_mid := by
      have hr : (0 : ℝ) < spiralRadius := by norm_num [spiralRadius]
      linarith [div_pos (mul_pos hr hD) hu]
    have h3 : t_mid < T := by
      have : (spiralWait + spiralRadius) * D / u = t_mid := by dsimp only [t_mid, t_dep]; ring
      have h1r : (0 : ℝ) < 1 - spiralRadius := by norm_num [spiralRadius]
      linarith [div_pos (mul_pos h1r hD) hv]
    have hu_norm : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
    have hval_arr : segTraj p S 0 t_arr t_arr = S :=
      segTraj_right ht_arr_nn fun h0 ↦
        dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
    have hval_mid : u * (t_mid - t_dep) = spiralRadius * D := by
      dsimp only [t_mid]; have hu' : u ≠ 0 := hu.ne'; field_simp; ring
    refine dist_le_of_split (c := t_arr) ?_ (dist_le_of_split (c := t_dep) ?_
      (dist_le_of_split (c := t_mid) ?_ ?_))
    · intro t ht t' ht'
      have ht1 : t ≤ dist p S / v := ht.2
      have ht'1 : t' ≤ dist p S / v := ht'.2
      unfold spiralSoloTraj
      simp only [h, ht1, ht'1, ↓reduceIte]
      exact segTraj_lip hv.le ht_arr_nn (by
        have hv' : v ≠ 0 := hv.ne'
        simp only [sub_zero]; rw [mul_div_cancel₀ _ hv']) t t'
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_arr t_dep, spiralSoloTraj p S O D v s = S := by
        intro s hs; unfold spiralSoloTraj; simp only [h, ↓reduceIte]
        by_cases ha : s ≤ dist p S / v
        · simp only [ha, ↓reduceIte]
          have hse : s = t_arr := le_antisymm ha hs.1
          rw [hse]; exact hval_arr
        · have hd : s ≤ spiralWait * D / qSpeed v := hs.2
          simp only [ha, hd, ↓reduceIte]
      rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_dep t_mid,
          spiralSoloTraj p S O D v s = S + (u * (s - t_dep)) • O eastVec := by
        intro s hs; unfold spiralSoloTraj; simp only [h, ↓reduceIte]
        by_cases ha : s ≤ dist p S / v
        · simp only [ha, ↓reduceIte]
          have hs_eq : s = t_dep := le_antisymm (ha.trans h1) hs.1
          have ha_eq : s = t_arr := le_antisymm ha (hs_eq ▸ h1)
          rw [ha_eq, hval_arr, ← ha_eq, hs_eq]; simp
        · by_cases hd : s ≤ spiralWait * D / qSpeed v
          · simp only [ha, hd, ↓reduceIte]
            have hse : s = t_dep := le_antisymm hd hs.1
            rw [hse]; simp
          · have hm : s ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := hs.2
            simp only [ha, hd, hm, ↓reduceIte]; rfl
      rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu_norm]
      have : u * (t - t_dep) - u * (t' - t_dep) = u * (t - t') := by ring
      rw [this, abs_mul, abs_of_pos hu]
      exact mul_le_mul_of_nonneg_right huv (abs_nonneg _)
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_mid T,
          spiralSoloTraj p S O D v s = S + (spiralRadius * D + v * (s - t_mid)) • O eastVec := by
        intro s hs; unfold spiralSoloTraj; simp only [h, ↓reduceIte]
        have ha : ¬ s ≤ dist p S / v := by dsimp only [t_arr] at h1; linarith [hs.1]
        have hd : ¬ s ≤ spiralWait * D / qSpeed v := by dsimp only [t_dep] at h2; linarith [hs.1]
        by_cases hm : s ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v
        · simp only [ha, hd, hm, ↓reduceIte]
          have hse : s = t_mid := le_antisymm hm hs.1
          rw [hse, hval_mid]; simp
        · simp only [ha, hd, hm, ↓reduceIte]; rfl
      rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu_norm]
      have : (spiralRadius * D + v * (t - t_mid)) - (spiralRadius * D + v * (t' - t_mid)) =
          v * (t - t') := by ring
      rw [this, abs_mul, abs_of_pos hv]
  · intro t _ t' _
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    exact waitThenRay_lip hv (by rw [O.norm_map, norm_eastVec])
      (by linarith [div_pos hD hv]) t t'

/-- `spiralSearchTraj` is `v`-Lipschitz on `[0, T]`. -/
public lemma spiralSearchTraj_lip {p S : Plane} {O : PlaneIsometry} {D v T : ℝ}
    (hD : 0 < D) (hv : 0 < v) :
    ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      dist (spiralSearchTraj p S O D v t) (spiralSearchTraj p S O D v t') ≤ v * |t - t'| := by
  let t_arr := dist p S / v
  have ht_arr_nn : 0 ≤ t_arr := div_nonneg dist_nonneg hv.le
  have hval_arr : segTraj p S 0 t_arr t_arr = S :=
    segTraj_right ht_arr_nn fun h0 ↦
      dist_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hv.ne')
  have hu_norm : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  refine dist_le_of_split (c := t_arr) ?_ ?_
  · intro t ht t' ht'
    have ht1 : t ≤ dist p S / v := ht.2
    have ht'1 : t' ≤ dist p S / v := ht'.2
    unfold spiralSearchTraj
    simp only [ht1, ht'1, ↓reduceIte]
    exact segTraj_lip hv.le ht_arr_nn (by
      have hv' : v ≠ 0 := hv.ne'
      simp only [sub_zero]; rw [mul_div_cancel₀ _ hv']) t t'
  · by_cases hpos : 0 < t_arr
    · let u₀ := inferSpeed D t_arr
      have hu₀ : 0 < u₀ := inferSpeed_pos D t_arr
      let t_base := spiralWait * D / u₀
      have htb_lt : t_base < t_arr := spiralWait_div_inferSpeed_lt hD hpos
      by_cases huv : u₀ < v
      · let t_cone := (v * t_arr - u₀ * t_base) / (v - u₀)
        let t_cap := t_base + spiralRadius * D / u₀
        have ht_arr_lt_cone : t_arr < t_cone := by
          dsimp only [t_cone]; rw [lt_div_iff₀ (sub_pos.mpr huv)]; nlinarith
        have htb_lt_cone : t_base < t_cone := lt_trans htb_lt ht_arr_lt_cone
        have hcone_rad : v * (t_cone - t_arr) = u₀ * (t_cone - t_base) := by
          dsimp only [t_cone]; have hne : v - u₀ ≠ 0 := (sub_pos.mpr huv).ne'; field_simp; ring
        by_cases hcap : t_cone ≤ t_cap
        · let t_stop := min (spiralEndTime u₀ v t_base t_cone) t_cap
          have hcone_le_stop : t_cone ≤ t_stop :=
            le_min (spiralEndTime_gt hu₀ huv htb_lt_cone).le hcap
          refine dist_le_of_split (c := t_cone) ?_ (dist_le_of_split (c := t_stop) ?_ ?_)
          · intro t ht t' ht'
            have heq : ∀ s ∈ Set.Icc t_arr t_cone,
                spiralSearchTraj p S O D v s = S + (v * (s - t_arr)) • O eastVec := by
              intro s hs; unfold spiralSearchTraj
              change (if s ≤ t_arr then segTraj p S 0 t_arr s
                else if 0 < t_arr then
                  if u₀ < v then
                    if t_cone ≤ t_cap then
                      if s ≤ t_cone then S + (v * (s - t_arr)) • O eastVec
                      else if s ≤ t_stop then S + O (spiralTraj u₀ v t_base t_cone 0 s)
                      else S + O (spiralTraj u₀ v t_base t_cone 0 t_stop)
                    else S
                  else S
                else S) = _
              by_cases ha : s ≤ t_arr
              · simp only [ha, ↓reduceIte]
                have hse : s = t_arr := le_antisymm ha hs.1
                rw [hse, hval_arr]; simp
              · simp only [ha, hpos, huv, hcap, hs.2, ↓reduceIte]
            rw [heq t ht, heq t' ht', dist_ray_points S (O eastVec) hu_norm]
            have : v * (t - t_arr) - v * (t' - t_arr) = v * (t - t') := by ring
            rw [this, abs_mul, abs_of_pos hv]
          · intro t ht t' ht'
            have heq : ∀ s ∈ Set.Icc t_cone t_stop,
                spiralSearchTraj p S O D v s = S + O (spiralTraj u₀ v t_base t_cone 0 s) := by
              intro s hs; unfold spiralSearchTraj
              change (if s ≤ t_arr then segTraj p S 0 t_arr s
                else if 0 < t_arr then
                  if u₀ < v then
                    if t_cone ≤ t_cap then
                      if s ≤ t_cone then S + (v * (s - t_arr)) • O eastVec
                      else if s ≤ t_stop then S + O (spiralTraj u₀ v t_base t_cone 0 s)
                      else S + O (spiralTraj u₀ v t_base t_cone 0 t_stop)
                    else S
                  else S
                else S) = _
              have ha : ¬ s ≤ t_arr := not_le.mpr (lt_of_lt_of_le ht_arr_lt_cone hs.1)
              simp only [ha, hpos, huv, hcap, ↓reduceIte]
              by_cases hs1 : s ≤ t_cone
              · simp only [hs1, ↓reduceIte]
                have hse : s = t_cone := le_antisymm hs1 hs.1
                rw [hse, hcone_rad, spiralTraj_start htb_lt_cone, map_smul]
              · simp only [hs1, hs.2, ↓reduceIte]
            rw [heq t ht, heq t' ht']
            have hd : dist (S + O (spiralTraj u₀ v t_base t_cone 0 t))
                (S + O (spiralTraj u₀ v t_base t_cone 0 t')) =
                dist (spiralTraj u₀ v t_base t_cone 0 t) (spiralTraj u₀ v t_base t_cone 0 t') := by
              simp [dist_eq_norm, ← map_sub]
            rw [hd]
            exact spiralTraj_lip hu₀ huv htb_lt_cone htb_lt_cone t ht t' ht'
          · intro t ht t' ht'
            have heq : ∀ s ∈ Set.Icc t_stop T,
                spiralSearchTraj p S O D v s =
                  S + O (spiralTraj u₀ v t_base t_cone 0 t_stop) := by
              intro s hs; unfold spiralSearchTraj
              change (if s ≤ t_arr then segTraj p S 0 t_arr s
                else if 0 < t_arr then
                  if u₀ < v then
                    if t_cone ≤ t_cap then
                      if s ≤ t_cone then S + (v * (s - t_arr)) • O eastVec
                      else if s ≤ t_stop then S + O (spiralTraj u₀ v t_base t_cone 0 s)
                      else S + O (spiralTraj u₀ v t_base t_cone 0 t_stop)
                    else S
                  else S
                else S) = _
              have ha : ¬ s ≤ t_arr :=
                not_le.mpr (lt_of_lt_of_le ht_arr_lt_cone (hcone_le_stop.trans hs.1))
              simp only [ha, hpos, huv, hcap, ↓reduceIte]
              by_cases hs1 : s ≤ t_cone
              · simp only [hs1, ↓reduceIte]
                have hs_eq : s = t_cone := le_antisymm hs1 (hcone_le_stop.trans hs.1)
                have hst_eq : t_stop = t_cone := le_antisymm (hs_eq ▸ hs.1) hcone_le_stop
                rw [hs_eq, hst_eq, hcone_rad, spiralTraj_start htb_lt_cone, map_smul]
              · by_cases hs2 : s ≤ t_stop
                · simp only [hs1, hs2, ↓reduceIte]
                  rw [le_antisymm hs2 hs.1]
                · simp only [hs1, hs2, ↓reduceIte]
            rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
        · intro t ht t' ht'
          have heq : ∀ s ∈ Set.Icc t_arr T, spiralSearchTraj p S O D v s = S := by
            intro s hs; unfold spiralSearchTraj
            change (if s ≤ t_arr then segTraj p S 0 t_arr s
              else if 0 < t_arr then
                if u₀ < v then
                  if t_cone ≤ t_cap then _ else S
                else S
              else S) = S
            by_cases ha : s ≤ t_arr
            · simp only [ha, ↓reduceIte]
              rw [le_antisymm ha hs.1, hval_arr]
            · simp only [ha, hpos, huv, hcap, ↓reduceIte]
          rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
      · intro t ht t' ht'
        have heq : ∀ s ∈ Set.Icc t_arr T, spiralSearchTraj p S O D v s = S := by
          intro s hs; unfold spiralSearchTraj
          change (if s ≤ t_arr then segTraj p S 0 t_arr s
            else if 0 < t_arr then
              if u₀ < v then _ else S
            else S) = S
          by_cases ha : s ≤ t_arr
          · simp only [ha, ↓reduceIte]
            rw [le_antisymm ha hs.1, hval_arr]
          · simp only [ha, hpos, huv, ↓reduceIte]
        rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)
    · intro t ht t' ht'
      have heq : ∀ s ∈ Set.Icc t_arr T, spiralSearchTraj p S O D v s = S := by
        intro s hs; unfold spiralSearchTraj
        change (if s ≤ t_arr then segTraj p S 0 t_arr s
          else if 0 < t_arr then _ else S) = S
        by_cases ha : s ≤ t_arr
        · simp only [ha, ↓reduceIte]
          rw [le_antisymm ha hs.1, hval_arr]
        · simp only [ha, hpos, ↓reduceIte]
      rw [heq t ht, heq t' ht', dist_self]; exact mul_nonneg hv.le (abs_nonneg _)

/-- Rigid-motion equivariance of `spiralSoloTraj`. -/
public lemma spiralSoloTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    spiralSoloTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (spiralSoloTraj p S O D v t - S) := by
  unfold spiralSoloTraj
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa only [sub_self, map_zero, add_zero] using
      segTraj_transform Q p S S S' 0 (dist p S / v) t
  · simp
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left, map_smul]; rfl
  · exact waitThenRay_transform Q p S (O eastVec) S' v _ t

/-- Rigid-motion equivariance of `spiralSearchTraj`. -/
public lemma spiralSearchTraj_transform (Q O : PlaneIsometry) (p S S' : Plane) (D v t : ℝ) :
    spiralSearchTraj (S' + Q (p - S)) S' (O.trans Q) D v t =
      S' + Q (spiralSearchTraj p S O D v t - S) := by
  unfold spiralSearchTraj
  have hd : dist (S' + Q (p - S)) S' = dist p S := by simp [dist_eq_norm, -map_sub]
  simp only [hd]
  split_ifs
  · simpa only [sub_self, map_zero, add_zero] using
      segTraj_transform Q p S S S' 0 (dist p S / v) t
  · rw [add_sub_cancel_left, map_smul]; rfl
  · rw [add_sub_cancel_left]; rfl
  · rw [add_sub_cancel_left]; rfl
  · simp
  · simp
  · simp

/-- After `spiralDepTime`, `spiralSoloTraj` is strictly away from `S`. -/
public lemma spiralSoloTraj_ne_source_of_gt_dep {p S : Plane} {O : PlaneIsometry} {D v t : ℝ}
    (hD : 0 < D) (hv : 0 < v) (ht : spiralDepTime p S D v < t) :
    spiralSoloTraj p S O D v t ≠ S := by
  by_cases h : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralDepTime_of_le h] at ht
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    have hn1 : ¬ t ≤ dist p S / v := not_le.mpr (lt_of_le_of_lt h ht)
    have hn2 : ¬ t ≤ spiralWait * D / qSpeed v := not_le.mpr ht
    simp only [hn1, hn2, ↓reduceIte]
    by_cases hm : t ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v
    · simp only [hm, ↓reduceIte]
      intro heq
      have hpos : 0 < qSpeed v * (t - spiralWait * D / qSpeed v) :=
        mul_pos (qSpeed_pos v) (sub_pos.mpr ht)
      have hnorm := congrArg (fun x ↦ ‖x - S‖) heq
      simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, O.norm_map, norm_eastVec,
        mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
      linarith
    · simp only [hm, ↓reduceIte]
      intro heq
      have hpos : 0 < spiralRadius * D + v * (t - (spiralWait * D / qSpeed v +
          spiralRadius * D / qSpeed v)) := by
        have : spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v < t := lt_of_not_ge hm
        nlinarith [hD, hv, (by norm_num [spiralRadius] : (0 : ℝ) < spiralRadius)]
      have hnorm := congrArg (fun x ↦ ‖x - S‖) heq
      simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, O.norm_map, norm_eastVec,
        mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
      linarith
  · rw [spiralDepTime_of_gt (lt_of_not_ge h)] at ht
    unfold spiralSoloTraj
    simp only [h, ↓reduceIte]
    rw [waitThenRay_of_ge_rel hv (by linarith [div_pos hD hv]) ht.le]
    intro heq
    have hpos : 0 < v * (t - (dist p S / v + D / v)) := mul_pos hv (sub_pos.mpr ht)
    have hnorm := congrArg (fun x ↦ ‖x - S‖) heq
    simp only [add_sub_cancel_left, sub_self, norm_zero, norm_smul, O.norm_map, norm_eastVec,
      mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
    linarith

/-- Local-frame formula for `spiralSoloTraj`. -/
public lemma spiral_local_solo (O : PlaneIsometry) (p S : Plane) {D v : ℝ}
    (hD : 0 < D) (hv : 0 < v) (t : ℝ) :
    O.symm (spiralSoloTraj p S O D v t - S) =
      let t_arr := dist p S / v
      let u := qSpeed v
      if t_arr ≤ spiralWait * D / u then
        let t_dep := spiralWait * D / u
        let t_mid := t_dep + spiralRadius * D / u
        if t ≤ t_arr then segTraj (O.symm (p - S)) 0 0 t_arr t
        else if t ≤ t_dep then 0
        else if t ≤ t_mid then (u * (t - t_dep)) • eastVec
        else (spiralRadius * D + v * (t - t_mid)) • eastVec
      else
        if t ≤ t_arr then segTraj (O.symm (p - S)) 0 0 t_arr t
        else if t ≤ t_arr + D / v then 0
        else (v * (t - (t_arr + D / v))) • eastVec := by
  unfold spiralSoloTraj
  dsimp only
  by_cases h : dist p S / v ≤ spiralWait * D / qSpeed v
  · simp only [h, ↓reduceIte]
    split_ifs
    · exact symm_segTraj_to_source O p S _ t
    · simp
    · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
    · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
  · simp only [h, ↓reduceIte]
    by_cases ha : t ≤ dist p S / v
    · simp only [ha, ↓reduceIte]
      rw [waitThenRay_of_le_arr ha, symm_segTraj_to_source]
    · by_cases hd : t ≤ dist p S / v + D / v
      · simp only [ha, hd, ↓reduceIte]
        rw [waitThenRay_of_arr_le_rel hv (le_of_not_ge ha) hd, sub_self, map_zero]
      · simp only [ha, hd, ↓reduceIte]
        rw [waitThenRay_of_ge_rel hv (by linarith [div_pos hD hv]) (le_of_not_ge hd),
          add_sub_cancel_left, map_smul, O.symm_apply_apply]

/-- Local-frame formula for `spiralSearchTraj`. -/
public lemma spiral_local_search (O : PlaneIsometry) (p S : Plane) (D v t : ℝ) :
    O.symm (spiralSearchTraj p S O D v t - S) =
      let t_arr := dist p S / v
      if t ≤ t_arr then segTraj (O.symm (p - S)) 0 0 t_arr t
      else if 0 < t_arr then
        let u₀ := inferSpeed D t_arr
        let t_base := spiralWait * D / u₀
        if u₀ < v then
          let t_cone := (v * t_arr - u₀ * t_base) / (v - u₀)
          let t_cap := t_base + spiralRadius * D / u₀
          if t_cone ≤ t_cap then
            let t_stop := min (spiralEndTime u₀ v t_base t_cone) t_cap
            if t ≤ t_cone then (v * (t - t_arr)) • eastVec
            else if t ≤ t_stop then spiralTraj u₀ v t_base t_cone 0 t
            else spiralTraj u₀ v t_base t_cone 0 t_stop
          else 0
        else 0
      else 0 := by
  unfold spiralSearchTraj
  dsimp only
  split_ifs
  · exact symm_segTraj_to_source O p S _ t
  · rw [add_sub_cancel_left, map_smul, O.symm_apply_apply]
  · rw [add_sub_cancel_left, O.symm_apply_apply]
  · rw [add_sub_cancel_left, O.symm_apply_apply]
  · simp
  · simp
  · simp

/-- Distance of `spiralSearchTraj` from `S` before arrival at `S`. -/
public lemma dist_spiralSearchTraj_of_le {p S : Plane} {O : PlaneIsometry} {D v t : ℝ}
    (hv : 0 < v) (ht0 : 0 ≤ t) (ht : t ≤ dist p S / v) :
    dist (spiralSearchTraj p S O D v t) S = dist p S - v * t := by
  unfold spiralSearchTraj
  simp only [ht, ↓reduceIte]
  exact dist_segTraj_to_source hv ht0 ht

/-- Distance of `spiralSoloTraj` from `S` before departure `spiralDepTime`. -/
public lemma dist_spiralSoloTraj_of_le_dep {p S : Plane} {O : PlaneIsometry} {D v t : ℝ}
    (hv : 0 < v) (ht0 : 0 ≤ t) (ht : t ≤ spiralDepTime p S D v) :
    dist (spiralSoloTraj p S O D v t) S =
      if t ≤ dist p S / v then dist p S - v * t else 0 := by
  by_cases he : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralDepTime_of_le he] at ht
    unfold spiralSoloTraj
    simp only [he, ↓reduceIte]
    by_cases ha : t ≤ dist p S / v
    · simp only [ha, ↓reduceIte]
      exact dist_segTraj_to_source hv ht0 ha
    · simp only [ha, ht, ↓reduceIte, dist_self]
  · rw [spiralDepTime_of_gt (lt_of_not_ge he)] at ht
    unfold spiralSoloTraj
    simp only [he, ↓reduceIte]
    by_cases ha : t ≤ dist p S / v
    · simp only [ha, ↓reduceIte]
      rw [waitThenRay_of_le_arr ha]
      exact dist_segTraj_to_source hv ht0 ha
    · simp only [ha, ↓reduceIte]
      rw [waitThenRay_of_arr_le_rel hv (le_of_not_ge ha) ht, dist_self]

/-- Distance of `spiralSoloTraj` from `S` after departure `spiralDepTime`. -/
public lemma dist_spiralSoloTraj_of_ge_dep {p S : Plane} {O : PlaneIsometry} {D v t : ℝ}
    (hD : 0 < D) (hv : 0 < v) (ht : spiralDepTime p S D v ≤ t) :
    dist (spiralSoloTraj p S O D v t) S =
      if dist p S / v ≤ spiralWait * D / qSpeed v then
        let u := qSpeed v
        let t_dep := spiralWait * D / u
        let t_mid := t_dep + spiralRadius * D / u
        if t ≤ t_mid then u * (t - t_dep) else spiralRadius * D + v * (t - t_mid)
      else v * (t - (dist p S / v + D / v)) := by
  by_cases he : dist p S / v ≤ spiralWait * D / qSpeed v
  · rw [spiralDepTime_of_le he] at ht
    unfold spiralSoloTraj
    simp only [he, ↓reduceIte]
    by_cases ha : t ≤ dist p S / v
    · have hteq : t = spiralWait * D / qSpeed v := le_antisymm (ha.trans he) ht
      have haeq : t = dist p S / v := le_antisymm ha (hteq ▸ he)
      have hm : t ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := by
        have hr : (0 : ℝ) < spiralRadius := by norm_num [spiralRadius]
        linarith [div_pos (mul_pos hr hD) (qSpeed_pos v)]
      simp only [ha, hm, ↓reduceIte]
      rw [haeq, segTraj_right (div_nonneg dist_nonneg hv.le) fun hz ↦
        dist_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right hv.ne'),
        dist_self, ← haeq, hteq, sub_self, mul_zero]
    · by_cases hd : t ≤ spiralWait * D / qSpeed v
      · have hteq : t = spiralWait * D / qSpeed v := le_antisymm hd ht
        have hm : t ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v := by
          have hr : (0 : ℝ) < spiralRadius := by norm_num [spiralRadius]
          linarith [div_pos (mul_pos hr hD) (qSpeed_pos v)]
        simp only [ha, hd, hm, ↓reduceIte]
        rw [hteq, dist_self, sub_self, mul_zero]
      · by_cases hm : t ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v
        · simp only [ha, hd, hm, ↓reduceIte]
          have hnn : 0 ≤ qSpeed v * (t - spiralWait * D / qSpeed v) :=
            mul_nonneg (qSpeed_pos v).le (sub_nonneg.mpr ht)
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
            Real.norm_eq_abs, abs_of_nonneg hnn]
        · simp only [ha, hd, hm, ↓reduceIte]
          have hpos : 0 < spiralRadius * D + v * (t - (spiralWait * D / qSpeed v +
              spiralRadius * D / qSpeed v)) := by
            nlinarith [hD, hv, lt_of_not_ge hm,
              (by norm_num [spiralRadius] : (0 : ℝ) < spiralRadius)]
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
            Real.norm_eq_abs, abs_of_pos hpos]
  · rw [spiralDepTime_of_gt (lt_of_not_ge he)] at ht
    unfold spiralSoloTraj
    simp only [he, ↓reduceIte]
    rw [waitThenRay_of_ge_rel hv (by linarith [div_pos hD hv]) ht]
    have hnn : 0 ≤ v * (t - (dist p S / v + D / v)) := mul_nonneg hv.le (sub_nonneg.mpr ht)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, O.norm_map, norm_eastVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hnn]

/-- Exact value of `spiralSoloTraj` on the constant-speed cone `(t_dep, t_cap]` in the early
regime. -/
public lemma spiralSoloTraj_on_cone {p S : Plane} {O : PlaneIsometry} {D v t : ℝ}
    (he : dist p S / v ≤ spiralWait * D / qSpeed v)
    (hlo : spiralWait * D / qSpeed v < t)
    (hhi : t ≤ spiralWait * D / qSpeed v + spiralRadius * D / qSpeed v) :
    spiralSoloTraj p S O D v t =
      S + O ((qSpeed v * (t - spiralWait * D / qSpeed v)) • eastVec) := by
  unfold spiralSoloTraj
  have hn1 : ¬ t ≤ dist p S / v := not_le.mpr (lt_of_le_of_lt he hlo)
  have hn2 : ¬ t ≤ spiralWait * D / qSpeed v := not_le.mpr hlo
  simp only [he, hn1, hn2, hhi, ↓reduceIte, map_smul]

/-- Exact value of `spiralSearchTraj` on the active spiral interval `[t_cone, t_stop]`. -/
public lemma spiralSearchTraj_on_spiral {p S : Plane} {O : PlaneIsometry} {D v u₀ t : ℝ}
    (hD : 0 < D) (ht_pos : 0 < dist p S / v) (hu₀_eq : inferSpeed D (dist p S / v) = u₀)
    (huv : u₀ < v)
    (hlo : (v * (dist p S / v) - u₀ * (spiralWait * D / u₀)) / (v - u₀) ≤ t)
    (hend : spiralEndTime u₀ v (spiralWait * D / u₀)
      ((v * (dist p S / v) - u₀ * (spiralWait * D / u₀)) / (v - u₀)) ≤
      spiralWait * D / u₀ + spiralRadius * D / u₀)
    (hhi : t ≤ spiralEndTime u₀ v (spiralWait * D / u₀)
      ((v * (dist p S / v) - u₀ * (spiralWait * D / u₀)) / (v - u₀))) :
    spiralSearchTraj p S O D v t =
      S + O (spiralTraj u₀ v (spiralWait * D / u₀)
        ((v * (dist p S / v) - u₀ * (spiralWait * D / u₀)) / (v - u₀)) 0 t) := by
  let t_arr := dist p S / v
  let t_base := spiralWait * D / u₀
  let t_cone := (v * t_arr - u₀ * t_base) / (v - u₀)
  let t_cap := t_base + spiralRadius * D / u₀
  have hu₀ : 0 < u₀ := hu₀_eq ▸ inferSpeed_pos D t_arr
  have htb_lt : t_base < t_arr := by
    dsimp only [t_base, t_arr]; rw [← hu₀_eq]; exact spiralWait_div_inferSpeed_lt hD ht_pos
  have ht_arr_lt_cone : t_arr < t_cone := by
    dsimp only [t_cone]; rw [lt_div_iff₀ (sub_pos.mpr huv)]; nlinarith
  have htb_lt_cone : t_base < t_cone := lt_trans htb_lt ht_arr_lt_cone
  have hcone_le_cap : t_cone ≤ t_cap :=
    (spiralEndTime_gt hu₀ huv htb_lt_cone).le.trans hend
  have hn1 : ¬ t ≤ t_arr := not_le.mpr (lt_of_lt_of_le ht_arr_lt_cone hlo)
  have hmin : min (spiralEndTime u₀ v t_base t_cone) t_cap =
      spiralEndTime u₀ v t_base t_cone := min_eq_left hend
  unfold spiralSearchTraj
  dsimp only
  simp only [show ¬ t ≤ dist p S / v from hn1, ht_pos, hu₀_eq, huv, ↓reduceIte]
  change (if t_cone ≤ t_cap then
      if t ≤ t_cone then S + (v * (t - t_arr)) • O eastVec
      else if t ≤ min (spiralEndTime u₀ v t_base t_cone) t_cap then
        S + O (spiralTraj u₀ v t_base t_cone 0 t)
      else S + O (spiralTraj u₀ v t_base t_cone 0 (min (spiralEndTime u₀ v t_base t_cone) t_cap))
    else S) = S + O (spiralTraj u₀ v t_base t_cone 0 t)
  simp only [hcone_le_cap, hmin, ↓reduceIte]
  by_cases hct : t ≤ t_cone
  · have heq : t = t_cone := le_antisymm hct hlo
    simp only [hct, ↓reduceIte]
    have hcr : v * (t_cone - t_arr) = u₀ * (t_cone - t_base) := by
      dsimp only [t_cone]; have hne : v - u₀ ≠ 0 := (sub_pos.mpr huv).ne'; field_simp; ring
    rw [heq, hcr, spiralTraj_start htb_lt_cone, map_smul]
  · have hhi' : t ≤ spiralEndTime u₀ v t_base t_cone := hhi
    simp only [hct, hhi', ↓reduceIte]

end Papers.arxiv_2210_04080
end
