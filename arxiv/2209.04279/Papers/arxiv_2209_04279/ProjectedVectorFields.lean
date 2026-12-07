module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.CylinderProjection
public import Papers.arxiv_2209_04279.FiniteCriticalPoints
public import Papers.arxiv_2209_04279.PlanarIndexAndMorse
public import Papers.arxiv_2209_04279.Preliminaries

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Section 3.3a: Projected Normal-Map Vector Fields and Local Poincaré Indices

Constructs the continuous equatorial-plane vector fields `northProjectedField` and
`southProjectedField` obtained by projecting the cylinder normal-map vector field onto the unit
sphere `S²` and vertically onto the northern and southern equatorial disks (`‖w‖ < 1`), and proves
that local Poincaré indices at all finite critical points are preserved under both charts:

* **Projected vector fields**: `unitRadialR2`, `circleNormalMap`, `scaledNorthCylinderField`,
  `scaledSouthCylinderField`, `northProjectedField`, and `southProjectedField`, with continuity
  everywhere (`continuous_northProjectedField`, `continuous_southProjectedField`) and exact
  chart pushforward formulas (`northProjectedField_cylinderToPlane`,
  `southProjectedField_cylinderToPlaneSouth`).
* **Local Poincaré index preservation**: `planarPoincareIndexR2_northProjectedField_of_crit` and
  `planarPoincareIndexR2_southProjectedField_of_crit`, proving via the local inverse function
  theorem and positive Jacobian determinants that each nondegenerate finite critical point `q`
  maps to a critical point of the projected equatorial vector field with identical Poincaré index.

## Main declarations

* `Papers.arxiv_2209_04279.unitRadialR2`, `Papers.arxiv_2209_04279.circleNormalMap`,
  `Papers.arxiv_2209_04279.scaledNorthCylinderField`,
  `Papers.arxiv_2209_04279.scaledSouthCylinderField`,
  `Papers.arxiv_2209_04279.northProjectedField`,
  `Papers.arxiv_2209_04279.southProjectedField`.
* `Papers.arxiv_2209_04279.continuous_northProjectedField`,
  `Papers.arxiv_2209_04279.continuous_southProjectedField`.
* `Papers.arxiv_2209_04279.northProjectedField_cylinderToPlane`,
  `Papers.arxiv_2209_04279.southProjectedField_cylinderToPlaneSouth`.
* `Papers.arxiv_2209_04279.planarPoincareIndexR2_northProjectedField_of_crit`,
  `Papers.arxiv_2209_04279.planarPoincareIndexR2_southProjectedField_of_crit`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 3,
  lines 85–91).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

section ProjectedVectorFields

/-- Unit radial direction `w / ‖w‖` in `EuclideanSpace ℝ (Fin 2)` for `w ≠ 0` (and `0` at `0`). -/
def unitRadialR2 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if w = 0 then 0 else (‖w‖⁻¹ : ℝ) • w

theorem unitRadialR2_def (w : EuclideanSpace ℝ (Fin 2)) :
    unitRadialR2 w = if w = 0 then 0 else (‖w‖⁻¹ : ℝ) • w := by rfl

/-- Normal map vector field `F_p(z, ρ) = α(z) + ρ • n(z) - p` parametrized by `z : Circle` and
`ρ : ℝ` for an `L`-periodic (`0 < L`) regular `C¹` curve `α`. -/
def circleNormalMap {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (z : Circle) (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  periodicToCircle hL α hα.continuous hper z +
    ρ • periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
      (periodic_planarUnitNormal hα hper) z - p

theorem circleNormalMap_def {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (z : Circle) (ρ : ℝ) :
    circleNormalMap hL α hα hper hreg p z ρ =
      periodicToCircle hL α hα.continuous hper z +
        ρ • periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
          (periodic_planarUnitNormal hα hper) z - p := by rfl

theorem circleNormalMap_circleParam {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (s ρ : ℝ) :
    circleNormalMap hL α hα hper hreg p (circleParam L s) ρ =
      planarNormalMap α p (WithLp.toLp 2 ![s, ρ]) := by
  simp [circleNormalMap, planarNormalMap_apply]

/-- Scaled normal map `‖w‖ • F_p(z, √(max(0, 1 - ‖w‖²)) / ‖w‖)` on `EuclideanSpace ℝ (Fin 2)`,
extending continuously to `n(z)` at `w = 0` (`ρ → +∞`). -/
def scaledNorthCylinderField {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if hw : w = 0 then 0
  else
    let z : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex w)
      (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simpa using h)))
    let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
    ‖w‖ • (periodicToCircle hL α hα.continuous hper z - p) +
      rad • periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
        (periodic_planarUnitNormal hα hper) z

/-- Scaled normal map on the southern hemisphere (`ρ < 0`), extending continuously to `-n(z)` at
`w = 0` (`ρ → -∞`). -/
def scaledSouthCylinderField {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if hw : w = 0 then 0
  else
    let z : Circle := Circle.conjHomeomorph (unitCircleOfNeZero (euclideanFin2EquivComplex w)
      (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simpa using h))))
    let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
    ‖w‖ • (periodicToCircle hL α hα.continuous hper z - p) -
      rad • periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
        (periodic_planarUnitNormal hα hper) z

/-- Projected normal-map vector field `V_N : ℝ² → ℝ²` on the northern equatorial disk (`‖w‖ < 1`),
defined by pushing `scaledNorthCylinderField` forward through the northern hemisphere frame
`(e_θ(w), -e_r(w))` and multiplying by `‖w‖` so `V_N` is continuous everywhere and vanishes at
`0` (the north pole `N`) and at all projected finite critical points in `0 < ‖w‖ < 1`. -/
def northProjectedField {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if w = 0 then 0
  else
    let er := unitRadialR2 w
    let eθ := rot90 er
    let f := scaledNorthCylinderField hL α hα hper hreg p w
    let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
    ‖w‖ • (((2 * π / L) * f 0) • eθ - ((‖w‖ * rad) * f 1) • er)

theorem northProjectedField_zero {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    northProjectedField hL α hα hper hreg p 0 = 0 := by
  simp [northProjectedField]

/-- Projected normal-map vector field `V_S : ℝ² → ℝ²` on the southern equatorial disk (`‖w‖ < 1`),
defined around the south pole `S = (0, 0, -1)` in the positively oriented chart
`cylinderToPlaneSouth L`. -/
def southProjectedField {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if w = 0 then 0
  else
    let er := unitRadialR2 w
    let eθ := rot90 er
    let f := scaledSouthCylinderField hL α hα hper hreg p w
    let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
    ‖w‖ • (-((2 * π / L) * f 0) • eθ + ((‖w‖ * rad) * f 1) • er)

theorem southProjectedField_zero {L : ℝ} (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L) (hreg : ∀ s, deriv α s ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    southProjectedField hL α hα hper hreg p 0 = 0 := by
  simp [southProjectedField]

private lemma continuous_projectedField_aux {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2))
    (conjFlag : Bool) (radSign angSign radialSign : ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      if hw : w = 0 then (0 : EuclideanSpace ℝ (Fin 2))
      else
        let z0 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex w)
          (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simpa using h)))
        let z : Circle := if conjFlag then Circle.conjHomeomorph z0 else z0
        let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
        let f := ‖w‖ • (periodicToCircle hL α hα.continuous hper z - p) +
          (radSign * rad) • periodicToCircle hL (planarUnitNormal α)
            (continuous_planarUnitNormal hα hreg) (periodic_planarUnitNormal hα hper) z
        let er := (‖w‖⁻¹ : ℝ) • w
        let eθ := rot90 er
        ‖w‖ • ((angSign * (2 * π / L) * f 0) • eθ + (radialSign * (‖w‖ * rad) * f 1) • er)) := by
  let aC := periodicToCircle hL α hα.continuous hper
  let nC := periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
    (periodic_planarUnitNormal hα hper)
  obtain ⟨Mα, hMα⟩ := (isCompact_univ (X := Circle)).image
    (continuous_norm.comp (aC.continuous.sub continuous_const)) |>.isBounded.subset_closedBall 0
  have hMα_le : ∀ z : Circle, ‖aC z - p‖ ≤ Mα := fun z ↦ by
    have h := hMα (mem_image_of_mem _ (mem_univ z))
    rw [mem_closedBall_zero_iff] at h
    change ‖‖aC z - p‖‖ ≤ Mα at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    rw [ContinuousAt]
    have hzero : (if hw : (0 : EuclideanSpace ℝ (Fin 2)) = 0 then (0 : EuclideanSpace ℝ (Fin 2))
        else
          let z0 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex 0)
            (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simp)))
          let z : Circle := if conjFlag then Circle.conjHomeomorph z0 else z0
          let rad := Real.sqrt (max 0 (1 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))
          let f := ‖(0 : EuclideanSpace ℝ (Fin 2))‖ • (aC z - p) + (radSign * rad) • nC z
          let er := (‖(0 : EuclideanSpace ℝ (Fin 2))‖⁻¹ : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))
          let eθ := rot90 er
          ‖(0 : EuclideanSpace ℝ (Fin 2))‖ •
            ((angSign * (2 * π / L) * f 0) • eθ +
              (radialSign * (‖(0 : EuclideanSpace ℝ (Fin 2))‖ * rad) * f 1) • er)) = 0 := by
      simp only [↓reduceDIte]
    rw [hzero, Metric.tendsto_nhds]
    intro ε hε
    let C0 : ℝ := |angSign| * (2 * π / L) + |radialSign| + 1
    have hC0 : 0 < C0 := by positivity
    let Mf : ℝ := max Mα 0 + |radSign| + 1
    have hMf : 0 < Mf := by positivity
    let B : ℝ := Mf * C0 + 1
    have hB : 0 < B := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (show 0 < min 1 (ε / B) by positivity)] with w hw
    rw [mem_ball_zero_iff, lt_min_iff] at hw
    rw [dist_zero_right]
    by_cases hw0 : w = 0
    · simp [hw0, hε]
    · rw [dite_eq_right hw0]
      set z0 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex w) _
      set z : Circle := if conjFlag then Circle.conjHomeomorph z0 else z0
      set rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
      set f := ‖w‖ • (aC z - p) + (radSign * rad) • nC z
      set er := (‖w‖⁻¹ : ℝ) • w
      set eθ := rot90 er
      have her_norm : ‖er‖ = 1 := by
        simp only [er, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      have heθ_norm : ‖eθ‖ = 1 := by rw [norm_rot90, her_norm]
      have hrad_le : rad ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact max_le zero_le_one (by linarith [sq_nonneg ‖w‖])
      have hn_norm : ‖nC z‖ = 1 := by
        obtain ⟨s, hs⟩ := circleParam_surjective hL z
        rw [← hs]
        change ‖periodicToCircle hL (planarUnitNormal α) _ _ (circleParam L s)‖ = 1
        rw [periodicToCircle_circleParam]
        exact norm_planarUnitNormal (hreg s)
      have hf_norm : ‖f‖ ≤ Mf := by
        calc
          ‖f‖ ≤ ‖‖w‖ • (aC z - p)‖ + ‖(radSign * rad) • nC z‖ := norm_add_le _ _
          _ = ‖w‖ * ‖aC z - p‖ + |radSign| * rad * 1 := by
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg w), norm_smul, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hn_norm]
          _ ≤ 1 * max Mα 0 + |radSign| * 1 * 1 := by
            gcongr
            · exact hw.1.le
            · exact (hMα_le z).trans (le_max_left Mα 0)
          _ ≤ Mf := by dsimp [Mf]; linarith
      have hf0 : |f 0| ≤ Mf :=
        (show |f 0| ≤ ‖f‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le f 0).trans hf_norm
      have hf1 : |f 1| ≤ Mf :=
        (show |f 1| ≤ ‖f‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le f 1).trans hf_norm
      have hinner_bound :
          ‖(angSign * (2 * π / L) * f 0) • eθ + (radialSign * (‖w‖ * rad) * f 1) • er‖ ≤ B := by
        calc
          ‖(angSign * (2 * π / L) * f 0) • eθ + (radialSign * (‖w‖ * rad) * f 1) • er‖
            ≤ ‖(angSign * (2 * π / L) * f 0) • eθ‖ + ‖(radialSign * (‖w‖ * rad) * f 1) • er‖ :=
              norm_add_le _ _
          _ = |angSign| * (2 * π / L) * |f 0| + |radialSign| * (‖w‖ * rad) * |f 1| := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (div_pos Real.two_pi_pos hL),
              heθ_norm, mul_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (mul_nonneg (norm_nonneg w) (Real.sqrt_nonneg _)), her_norm, mul_one]
          _ ≤ |angSign| * (2 * π / L) * Mf + |radialSign| * 1 * Mf := by
            gcongr
            nlinarith [hw.1, norm_nonneg w, Real.sqrt_nonneg (max 0 (1 - ‖w‖ ^ 2))]
          _ ≤ B := by dsimp [B, C0]; linarith
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
      calc
        ‖w‖ * ‖(angSign * (2 * π / L) * f 0) • eθ + (radialSign * (‖w‖ * rad) * f 1) • er‖
          ≤ ‖w‖ * B := mul_le_mul_of_nonneg_left hinner_bound (norm_nonneg w)
        _ < (ε / B) * B := mul_lt_mul_of_pos_right hw.2 hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
  · let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | w ≠ 0}
    have hU_open : IsOpen U := isOpen_ne
    let hz0Map : C(U, Circle) :=
      normalizeCircleMap (fun w : U ↦ euclideanFin2EquivComplex w.1)
        (euclideanFin2EquivComplex.continuous.comp continuous_subtype_val)
        (fun w h ↦ w.2 (euclideanFin2EquivComplex.injective (by simpa using h)))
    let dirU : U → Circle := fun w ↦
      if conjFlag then Circle.conjHomeomorph (hz0Map w) else hz0Map w
    have hdirU_cont : Continuous dirU := by
      by_cases hc : conjFlag
      · simp only [dirU, hc, ↓reduceIte]
        exact Circle.conjHomeomorph.continuous.comp hz0Map.continuous
      · simp only [dirU, hc, Bool.false_eq_true, ↓reduceIte]
        exact hz0Map.continuous
    let radU : U → ℝ := fun w ↦ Real.sqrt (max 0 (1 - ‖w.1‖ ^ 2))
    have hradU_cont : Continuous radU :=
      Real.continuous_sqrt.comp (continuous_const.max
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))
    let fU : U → EuclideanSpace ℝ (Fin 2) := fun w ↦
      ‖w.1‖ • (aC (dirU w) - p) + (radSign * radU w) • nC (dirU w)
    have hfU_cont : Continuous fU :=
      ((continuous_norm.comp continuous_subtype_val).smul
        ((aC.continuous.comp hdirU_cont).sub continuous_const)).add
        ((continuous_const.mul hradU_cont).smul (nC.continuous.comp hdirU_cont))
    let erU : U → EuclideanSpace ℝ (Fin 2) := fun w ↦ (‖w.1‖⁻¹ : ℝ) • w.1
    have herU_cont : Continuous erU :=
      (((continuous_norm.comp continuous_subtype_val).inv₀
        fun w ↦ norm_ne_zero_iff.2 w.2).smul continuous_subtype_val)
    let eθU : U → EuclideanSpace ℝ (Fin 2) := fun w ↦ rot90 (erU w)
    have hrot_cont : Continuous rot90 := by
      have heq : rot90 = fun v ↦
          euclideanFin2EquivComplex.symm (Complex.I * euclideanFin2EquivComplex v) :=
        funext fun v ↦
          (euclideanFin2EquivComplex.symm_apply_eq.2 (euclideanFin2EquivComplex_rot90 v).symm).symm
      rw [heq]
      exact euclideanFin2EquivComplex.symm.continuous.comp
        (continuous_const.mul euclideanFin2EquivComplex.continuous)
    have heθU_cont : Continuous eθU := hrot_cont.comp herU_cont
    let gU : U → EuclideanSpace ℝ (Fin 2) := fun w ↦
      ‖w.1‖ • ((angSign * (2 * π / L) * (fU w) 0) • eθU w +
        (radialSign * (‖w.1‖ * radU w) * (fU w) 1) • erU w)
    have hgU_cont : Continuous gU :=
      (continuous_norm.comp continuous_subtype_val).smul
        (((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp hfU_cont)).smul heθU_cont).add
          (((continuous_const.mul
              ((continuous_norm.comp continuous_subtype_val).mul hradU_cont)).mul
            ((PiLp.continuous_apply 2 _ 1).comp hfU_cont)).smul herU_cont))
    have hg_on : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
        if hw : w = 0 then (0 : EuclideanSpace ℝ (Fin 2))
        else
          let z0 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex w)
            (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simpa using h)))
          let z : Circle := if conjFlag then Circle.conjHomeomorph z0 else z0
          let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
          let f := ‖w‖ • (aC z - p) + (radSign * rad) • nC z
          let er := (‖w‖⁻¹ : ℝ) • w
          let eθ := rot90 er
          ‖w‖ • ((angSign * (2 * π / L) * f 0) • eθ +
            (radialSign * (‖w‖ * rad) * f 1) • er)) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrestrict : U.domRestrict (fun w : EuclideanSpace ℝ (Fin 2) ↦
          if hw : w = 0 then (0 : EuclideanSpace ℝ (Fin 2))
          else
            let z0 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex w)
              (fun h ↦ hw (euclideanFin2EquivComplex.injective (by simpa using h)))
            let z : Circle := if conjFlag then Circle.conjHomeomorph z0 else z0
            let rad := Real.sqrt (max 0 (1 - ‖w‖ ^ 2))
            let f := ‖w‖ • (aC z - p) + (radSign * rad) • nC z
            let er := (‖w‖⁻¹ : ℝ) • w
            let eθ := rot90 er
            ‖w‖ • ((angSign * (2 * π / L) * f 0) • eθ +
              (radialSign * (‖w‖ * rad) * f 1) • er)) = gU := by
        ext w i
        have hz0_eq :
            unitCircleOfNeZero (euclideanFin2EquivComplex w.1)
              (fun h ↦ w.2 (euclideanFin2EquivComplex.injective (by simpa using h))) =
            hz0Map w := by
          apply Circle.ext
          rw [coe_unitCircleOfNeZero, coe_normalizeCircleMap_apply]
        simp [U, domRestrict, dite_eq_right (show (w : EuclideanSpace ℝ (Fin 2)) ≠ 0 from w.2),
          gU, fU, erU, eθU, radU, dirU, hz0_eq, aC, nC]
      rw [hrestrict]
      exact hgU_cont
    exact hg_on.continuousAt (hU_open.mem_nhds hw₀)

theorem continuous_northProjectedField {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (northProjectedField hL α hα hper hreg p) := by
  convert continuous_projectedField_aux hL α hα hper hreg p false 1 1 (-1) using 1
  ext w
  by_cases hw : w = 0
  · simp [northProjectedField, hw]
  · simp [northProjectedField, scaledNorthCylinderField, unitRadialR2, hw, sub_eq_add_neg]

theorem continuous_southProjectedField {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (southProjectedField hL α hα hper hreg p) := by
  convert continuous_projectedField_aux hL α hα hper hreg p true (-1) (-1) 1 using 1
  ext w
  by_cases hw : w = 0
  · simp [southProjectedField, hw]
  · simp [southProjectedField, scaledSouthCylinderField, unitRadialR2, hw, sub_eq_add_neg]

/-- On the open northern hemisphere (`q 1 > 0`), `northProjectedField` at `w = cylinderToPlane L q`
equals `‖w‖ • D(cylinderToPlane L)(q)(planarNormalMap α p q)`. -/
theorem northProjectedField_cylinderToPlane {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2))
    {q : EuclideanSpace ℝ (Fin 2)} (hq1 : 0 < q 1) :
    northProjectedField hL α hα hper hreg p (cylinderToPlane L q) =
      ‖cylinderToPlane L q‖ • cylinderToPlaneFDeriv L q (planarNormalMap α p q) := by
  set w := cylinderToPlane L q
  have hw_pos : 0 < ‖w‖ := norm_cylinderToPlane_pos L q
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.1 hw_pos.ne'
  have hw_norm : ‖w‖ = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ := norm_cylinderToPlane L q
  have hw_lt : ‖w‖ < 1 := norm_cylinderToPlane_lt_one_of_ne_zero L hq1.ne'
  have hrad : Real.sqrt (max 0 (1 - ‖w‖ ^ 2)) = q 1 * ‖w‖ := by
    rw [max_eq_right (by nlinarith [hw_lt])]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hq1.le hw_pos.le),
      Real.sq_sqrt (by nlinarith [hw_lt]), mul_pow, hw_norm, inv_pow,
      Real.sq_sqrt (by positivity)]
    have hpos : 0 < 1 + (q 1) ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  have hz : unitCircleOfNeZero (euclideanFin2EquivComplex w)
      (fun h ↦ hw_ne (euclideanFin2EquivComplex.injective (by simpa using h))) =
      circleParam L (q 0) := by
    apply Circle.ext
    rw [coe_unitCircleOfNeZero, euclideanFin2EquivComplex.norm_map, hw_norm, circleParam_def,
      Circle.coe_exp]
    have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [w, cylinderToPlane_def]
      field_simp [hsr_pos.ne']
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [w, cylinderToPlane_def]
      field_simp [hsr_pos.ne']
  have hf : scaledNorthCylinderField hL α hα hper hreg p w =
      ‖w‖ • planarNormalMap α p q := by
    rw [scaledNorthCylinderField, dite_eq_right hw_ne]
    dsimp only
    rw [hz, hrad]
    simp only [periodicToCircle_circleParam, planarNormalMap_apply]
    rw [mul_comm (q 1) ‖w‖, mul_smul, ← smul_add, add_sub_right_comm]
  have her : unitRadialR2 w =
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)] := by
    rw [unitRadialR2_def, ite_eq_right hw_ne, hw_norm]
    ext i
    have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    fin_cases i <;>
      · simp [w, cylinderToPlane_def]
        field_simp [hsr_pos.ne']
  have hrot : rot90 (WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)]) =
      WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] := by
    apply euclideanFin2EquivComplex.injective
    apply Complex.ext <;> simp
  have heθ : rot90 (unitRadialR2 w) =
      WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] := by
    rw [her, hrot]
  rw [northProjectedField, ite_eq_right hw_ne]
  dsimp only
  rw [hf, heθ, her, hrad, hw_norm, cylinderToPlaneFDeriv_apply]
  congr 1
  ext i
  have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  fin_cases i <;>
    · simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      field_simp [hsr_pos.ne']
      ring

/-- On the open southern hemisphere (`q 1 < 0`), `southProjectedField` at
`w = cylinderToPlaneSouth L q` equals
`‖w‖ • D(cylinderToPlaneSouth L)(q)(planarNormalMap α p q)`. -/
theorem southProjectedField_cylinderToPlaneSouth {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2))
    {q : EuclideanSpace ℝ (Fin 2)} (hq1 : q 1 < 0) :
    southProjectedField hL α hα hper hreg p (cylinderToPlaneSouth L q) =
      ‖cylinderToPlaneSouth L q‖ • cylinderToPlaneSouthFDeriv L q (planarNormalMap α p q) := by
  set w := cylinderToPlaneSouth L q
  have hw_pos : 0 < ‖w‖ := norm_cylinderToPlaneSouth_pos L q
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.1 hw_pos.ne'
  have hw_norm : ‖w‖ = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ := norm_cylinderToPlaneSouth L q
  have hw_lt : ‖w‖ < 1 := norm_cylinderToPlaneSouth_lt_one_of_ne_zero L hq1.ne
  have hrad : Real.sqrt (max 0 (1 - ‖w‖ ^ 2)) = (-q 1) * ‖w‖ := by
    rw [max_eq_right (by nlinarith [hw_lt])]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (neg_nonneg.2 hq1.le) hw_pos.le),
      Real.sq_sqrt (by nlinarith [hw_lt]), mul_pow, hw_norm, inv_pow,
      Real.sq_sqrt (by positivity)]
    have hpos : 0 < 1 + (q 1) ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  have hz : Circle.conjHomeomorph (unitCircleOfNeZero (euclideanFin2EquivComplex w)
      (fun h ↦ hw_ne (euclideanFin2EquivComplex.injective (by simpa using h)))) =
      circleParam L (q 0) := by
    rw [circleParam_def, ← neg_neg (2 * π * q 0 / L), ← Circle.conjHomeomorph_exp]
    congr 1
    apply Circle.ext
    rw [coe_unitCircleOfNeZero, euclideanFin2EquivComplex.norm_map, hw_norm, Circle.coe_exp]
    have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [w, cylinderToPlaneSouth_def]
      field_simp [hsr_pos.ne']
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [w, cylinderToPlaneSouth_def]
      field_simp [hsr_pos.ne']
  have hf : scaledSouthCylinderField hL α hα hper hreg p w =
      ‖w‖ • planarNormalMap α p q := by
    rw [scaledSouthCylinderField, dite_eq_right hw_ne]
    dsimp only
    rw [hz, hrad]
    simp only [periodicToCircle_circleParam, planarNormalMap_apply]
    rw [mul_comm (-q 1) ‖w‖]
    module
  have her : unitRadialR2 w =
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)] := by
    rw [unitRadialR2_def, ite_eq_right hw_ne, hw_norm]
    ext i
    have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    fin_cases i <;>
      · simp [w, cylinderToPlaneSouth_def]
        field_simp [hsr_pos.ne']
  have hrot : rot90 (WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)]) =
      WithLp.toLp 2 ![Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] := by
    apply euclideanFin2EquivComplex.injective
    apply Complex.ext <;> simp
  have heθ : rot90 (unitRadialR2 w) =
      WithLp.toLp 2 ![Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] := by
    rw [her, hrot]
  rw [southProjectedField, ite_eq_right hw_ne]
  dsimp only
  rw [hf, heθ, her, hrad, hw_norm, cylinderToPlaneSouthFDeriv_apply]
  congr 1
  ext i
  have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  fin_cases i <;>
    · simp [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
      field_simp [hsr_pos.ne']

private lemma hasFDerivAt_clm_apply_of_zero
    {B : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Dg : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hB : ContinuousAt B x₀) (hg0 : g x₀ = 0) (hg : HasFDerivAt g Dg x₀) :
    HasFDerivAt (fun x ↦ B x (g x)) ((B x₀).comp Dg) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hB0 : B x₀ (g x₀) = 0 := by rw [hg0, map_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC_pos, hC⟩ := hg.isBigO_sub.exists_pos
  have hshift : Tendsto (fun h : EuclideanSpace ℝ (Fin 2) ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    have h1 : Tendsto (fun h : EuclideanSpace ℝ (Fin 2) ↦ x₀ + h) (𝓝 0) (𝓝 (x₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at h1
  have hC_nhds : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖g (x₀ + h)‖ ≤ C * ‖h‖ := by
    filter_upwards [hshift.eventually hC.bound] with (h : EuclideanSpace ℝ (Fin 2)) hh
    calc
      ‖g (x₀ + h)‖ = ‖g (x₀ + h) - g x₀‖ := by rw [hg0, sub_zero]
      _ ≤ C * ‖(x₀ + h) - x₀‖ := hh
      _ = C * ‖h‖ := by rw [add_sub_cancel_left]
  have hB_nhds : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖B (x₀ + h) - B x₀‖ ≤ c / (2 * C) :=
    (Metric.tendsto_nhds.1 (hB.tendsto.comp hshift) (c / (2 * C)) (by positivity)).mono
      fun _ hh ↦ by rw [← dist_eq_norm]; exact hh.le
  have hg_diff : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ‖g (x₀ + h) - g x₀ - Dg h‖ ≤ (c / (2 * (‖B x₀‖ + 1))) * ‖h‖ :=
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hg)
      (show 0 < c / (2 * (‖B x₀‖ + 1)) by positivity)).mono fun h hh ↦ by simpa using hh
  filter_upwards [hC_nhds, hB_nhds, hg_diff] with h hh1 hh2 hh3
  have hsplit : B (x₀ + h) (g (x₀ + h)) - B x₀ (g x₀) - (B x₀).comp Dg h =
      (B (x₀ + h) - B x₀) (g (x₀ + h)) + B x₀ (g (x₀ + h) - g x₀ - Dg h) := by
    rw [hB0, sub_zero, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
      map_sub, hg0, map_zero, sub_zero]
    abel
  rw [hsplit]
  calc
    ‖(B (x₀ + h) - B x₀) (g (x₀ + h)) + B x₀ (g (x₀ + h) - g x₀ - Dg h)‖
      ≤ ‖(B (x₀ + h) - B x₀) (g (x₀ + h))‖ + ‖B x₀ (g (x₀ + h) - g x₀ - Dg h)‖ :=
        norm_add_le _ _
    _ ≤ ‖B (x₀ + h) - B x₀‖ * ‖g (x₀ + h)‖ + ‖B x₀‖ * ‖g (x₀ + h) - g x₀ - Dg h‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (c / (2 * C)) * (C * ‖h‖) + (‖B x₀‖ + 1) * ((c / (2 * (‖B x₀‖ + 1))) * ‖h‖) := by
        gcongr
        linarith
    _ = c * ‖h‖ := by
        have hB1 : ‖B x₀‖ + 1 ≠ 0 := by positivity
        field_simp [hC_pos.ne', hB1]
        ring

private lemma clm_fin2_apply_eq
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    A v = WithLp.toLp 2
      ![(A (WithLp.toLp 2 ![1, 0])) 0 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 0 * v 1,
        (A (WithLp.toLp 2 ![1, 0])) 1 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 1 * v 1] := by
  have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext i; fin_cases i <;> simp [mul_comm]

private lemma clm_fin2_det_eq
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = (A (WithLp.toLp 2 ![1, 0])) 0 * (A (WithLp.toLp 2 ![0, 1])) 1 -
      (A (WithLp.toLp 2 ![0, 1])) 0 * (A (WithLp.toLp 2 ![1, 0])) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1]

private def clEquivOfDetNeZero
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hdet : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a := (A (WithLp.toLp 2 ![1, 0])) 0
  let b₁ := (A (WithLp.toLp 2 ![0, 1])) 0
  let c := (A (WithLp.toLp 2 ![1, 0])) 1
  let d := (A (WithLp.toLp 2 ![0, 1])) 1
  let Δ := a * d - b₁ * c
  have hΔ : Δ ≠ 0 := by rwa [clm_fin2_det_eq] at hdet
  let invCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (((d / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 -
        (b₁ / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![1, 0])) +
    (((-c / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (a / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![0, 1]))
  { toFun := A
    invFun := invCLM
    map_add' := A.map_add
    map_smul' := A.map_smul
    left_inv := fun v ↦ by
      rw [clm_fin2_apply_eq A v]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    right_inv := fun w ↦ by
      rw [clm_fin2_apply_eq A (invCLM w)]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    continuous_toFun := A.continuous
    continuous_invFun := invCLM.continuous }

private lemma continuous_cylinderToPlaneFDeriv (L : ℝ) :
    Continuous (cylinderToPlaneFDeriv L) := by
  rw [continuous_clm_apply]
  intro v
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hθ : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * q 0 / L :=
    (continuous_const.mul h0).div_const L
  have hsr : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + (q 1) ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (h1.pow 2))
  have hsr_ne : ∀ q : EuclideanSpace ℝ (Fin 2), Real.sqrt (1 + (q 1) ^ 2) ≠ 0 :=
    fun q ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hfun : (fun q ↦ cylinderToPlaneFDeriv L q v) = fun q ↦
      (v 0 * (2 * π / L) * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) •
        ((-Real.sin (2 * π * q 0 / L)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          Real.cos (2 * π * q 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 1) +
      (v 1 * (-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) •
        (Real.cos (2 * π * q 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          Real.sin (2 * π * q 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    ext q i; fin_cases i <;> simp [cylinderToPlaneFDeriv_apply, EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact ((continuous_const.mul (hsr.inv₀ hsr_ne)).smul
    (((Real.continuous_sin.comp hθ).neg.smul continuous_const).add
      ((Real.continuous_cos.comp hθ).smul continuous_const))).add
    (((continuous_const.mul h1.neg).mul
      ((hsr.pow 3).inv₀ fun q ↦ pow_ne_zero 3 (hsr_ne q))).smul
      (((Real.continuous_cos.comp hθ).smul continuous_const).add
        ((Real.continuous_sin.comp hθ).smul continuous_const)))

private lemma det_scaled_conj_eq
    (A D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hA : A.det ≠ 0) (c : ℝ) :
    ((c • A).comp (D.comp ((clEquivOfDetNeZero A hA).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))).det =
      c ^ 2 * D.det := by
  let e := clEquivOfDetNeZero A hA
  change ((c • A.toLinearMap).comp (D.toLinearMap.comp
    (e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).det =
    c ^ 2 * D.toLinearMap.det
  rw [LinearMap.det_comp, LinearMap.det_comp,
    LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hinv_det : (e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det *
      A.toLinearMap.det = 1 := by
    have hcomp : ((e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        A.toLinearMap) = LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      exact e.symm_apply_apply v
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  calc
    c ^ 2 * A.toLinearMap.det * (D.toLinearMap.det *
        (e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det)
      = c ^ 2 * D.toLinearMap.det *
          ((e.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det *
            A.toLinearMap.det) := by ring
    _ = c ^ 2 * D.toLinearMap.det := by rw [hinv_det, mul_one]

/-- **Preservation of Poincaré index under northern hemisphere projection**: at any nondegenerate
finite critical point `q = (s, ρ)` with `ρ > 0`, `northProjectedField` has the same local
Poincaré index at `cylinderToPlane L q` as `planarNormalMap α p` at `q`. -/
theorem planarPoincareIndexR2_northProjectedField_of_crit {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p q : EuclideanSpace ℝ (Fin 2))
    (hq1 : 0 < q 1) (hcrit : planarNormalMap α p q = 0)
    (hdet : (planarNormalMapFDeriv α q).det ≠ 0) :
    planarPoincareIndexR2 (northProjectedField hL α hα.of_succ hper hreg p)
        (continuous_northProjectedField hL α hα.of_succ hper hreg p) (cylinderToPlane L q) =
      planarPoincareIndexR2 (planarNormalMap α p)
        (continuous_planarNormalMap hα.of_succ hreg p) q := by
  have hAdet : (cylinderToPlaneFDeriv L q).det ≠ 0 := (det_cylinderToPlaneFDeriv_pos hL hq1).ne'
  let e := clEquivOfDetNeZero (cylinderToPlaneFDeriv L q) hAdet
  have hcd_q : ContDiffAt ℝ (2 : WithTop ℕ∞) (cylinderToPlane L) q :=
    (contDiff_cylinderToPlane L (2 : WithTop ℕ∞)).contDiffAt
  have he_coe : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      cylinderToPlaneFDeriv L q := ContinuousLinearMap.ext fun _ ↦ rfl
  have hfd_q : HasFDerivAt (cylinderToPlane L) (e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) q := he_coe ▸ hasFDerivAt_cylinderToPlane L q
  have hstrict := hcd_q.hasStrictFDerivAt hfd_q (by norm_num)
  let ψ := hstrict.localInverse (cylinderToPlane L) e q
  have hψ_w0 : ψ (cylinderToPlane L q) = q := hstrict.localInverse_apply_image
  have hψ_fd : HasFDerivAt ψ (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) (cylinderToPlane L q) :=
    hstrict.to_localInverse.hasFDerivAt
  have hψ_cont : ContinuousAt ψ (cylinderToPlane L q) := hψ_fd.continuousAt
  have hright_inv : ∀ᶠ w in 𝓝 (cylinderToPlane L q), cylinderToPlane L (ψ w) = w :=
    hstrict.eventually_right_inverse
  have hψ_pos : ∀ᶠ w in 𝓝 (cylinderToPlane L q), 0 < (ψ w) 1 := by
    have hcont1 : ContinuousAt (fun w ↦ (ψ w) 1) (cylinderToPlane L q) :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt).comp hψ_cont
    have h0 : 0 < (ψ (cylinderToPlane L q)) 1 := by rw [hψ_w0]; exact hq1
    exact hcont1.eventually (Ioi_mem_nhds h0)
  have hev_V : northProjectedField hL α hα.of_succ hper hreg p =ᶠ[𝓝 (cylinderToPlane L q)]
      fun w ↦ (‖w‖ • cylinderToPlaneFDeriv L (ψ w)) (planarNormalMap α p (ψ w)) := by
    filter_upwards [hright_inv, hψ_pos] with w hw_inv hw_pos
    calc
      northProjectedField hL α hα.of_succ hper hreg p w
        = northProjectedField hL α hα.of_succ hper hreg p (cylinderToPlane L (ψ w)) := by
          rw [hw_inv]
      _ = ‖cylinderToPlane L (ψ w)‖ •
            cylinderToPlaneFDeriv L (ψ w) (planarNormalMap α p (ψ w)) :=
          northProjectedField_cylinderToPlane hL α hα.of_succ hper hreg p hw_pos
      _ = (‖w‖ • cylinderToPlaneFDeriv L (ψ w)) (planarNormalMap α p (ψ w)) := by
          rw [hw_inv, smul_apply]
  have hB_cont : ContinuousAt (fun w ↦ ‖w‖ • cylinderToPlaneFDeriv L (ψ w))
      (cylinderToPlane L q) :=
    continuous_norm.continuousAt.smul ((continuous_cylinderToPlaneFDeriv L).continuousAt.comp
      (hψ_w0 ▸ hψ_cont))
  have hg_fd : HasFDerivAt (fun w ↦ planarNormalMap α p (ψ w))
      ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (cylinderToPlane L q) := by
    have h1 : HasFDerivAt (planarNormalMap α p) (planarNormalMapFDeriv α q)
        (ψ (cylinderToPlane L q)) := by
      rw [hψ_w0]
      exact hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))
    exact h1.comp (cylinderToPlane L q) hψ_fd
  have hV_fd : HasFDerivAt (northProjectedField hL α hα.of_succ hper hreg p)
      ((‖cylinderToPlane L q‖ • cylinderToPlaneFDeriv L (ψ (cylinderToPlane L q))).comp
        ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)))) (cylinderToPlane L q) :=
    (hasFDerivAt_clm_apply_of_zero hB_cont (by rw [hψ_w0]; exact hcrit) hg_fd).congr_of_eventuallyEq
      hev_V
  let DV := (‖cylinderToPlane L q‖ • cylinderToPlaneFDeriv L (ψ (cylinderToPlane L q))).comp
    ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)))
  have hDV_det : DV.det = ‖cylinderToPlane L q‖ ^ 2 * (planarNormalMapFDeriv α q).det := by
    dsimp only [DV]
    rw [hψ_w0]
    exact det_scaled_conj_eq (cylinderToPlaneFDeriv L q) (planarNormalMapFDeriv α q) hAdet
      ‖cylinderToPlane L q‖
  have hw_sq_pos : 0 < ‖cylinderToPlane L q‖ ^ 2 := sq_pos_of_pos (norm_cylinderToPlane_pos L q)
  have hDV_det_ne : DV.det ≠ 0 := by
    rw [hDV_det]
    exact mul_ne_zero hw_sq_pos.ne' hdet
  have hV_zero : northProjectedField hL α hα.of_succ hper hreg p (cylinderToPlane L q) = 0 := by
    rw [northProjectedField_cylinderToPlane hL α hα.of_succ hper hreg p hq1, hcrit, map_zero,
      smul_zero]
  rw [planarPoincareIndexR2_eq_sign_det _ hV_zero hV_fd hDV_det_ne,
    planarPoincareIndexR2_eq_sign_det _ hcrit
      (hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))) hdet,
    hDV_det, sign_mul, sign_pos hw_sq_pos, one_mul]

/-- **Preservation of Poincaré index under southern hemisphere projection**: at any nondegenerate
finite critical point `q = (s, ρ)` with `ρ < 0`, `southProjectedField` has the same local
Poincaré index at `cylinderToPlaneSouth L q` as `planarNormalMap α p` at `q`. -/
theorem planarPoincareIndexR2_southProjectedField_of_crit {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p q : EuclideanSpace ℝ (Fin 2))
    (hq1 : q 1 < 0) (hcrit : planarNormalMap α p q = 0)
    (hdet : (planarNormalMapFDeriv α q).det ≠ 0) :
    planarPoincareIndexR2 (southProjectedField hL α hα.of_succ hper hreg p)
        (continuous_southProjectedField hL α hα.of_succ hper hreg p) (cylinderToPlaneSouth L q) =
      planarPoincareIndexR2 (planarNormalMap α p)
        (continuous_planarNormalMap hα.of_succ hreg p) q := by
  have hAdet : (cylinderToPlaneSouthFDeriv L q).det ≠ 0 :=
    (det_cylinderToPlaneSouthFDeriv_pos hL hq1).ne'
  let e := clEquivOfDetNeZero (cylinderToPlaneSouthFDeriv L q) hAdet
  have hcd_q : ContDiffAt ℝ (2 : WithTop ℕ∞) (cylinderToPlaneSouth L) q :=
    (contDiff_cylinderToPlaneSouth L (2 : WithTop ℕ∞)).contDiffAt
  have he_coe : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      cylinderToPlaneSouthFDeriv L q := ContinuousLinearMap.ext fun _ ↦ rfl
  have hfd_q : HasFDerivAt (cylinderToPlaneSouth L) (e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) q := he_coe ▸ hasFDerivAt_cylinderToPlaneSouth L q
  have hstrict := hcd_q.hasStrictFDerivAt hfd_q (by norm_num)
  let ψ := hstrict.localInverse (cylinderToPlaneSouth L) e q
  have hψ_w0 : ψ (cylinderToPlaneSouth L q) = q := hstrict.localInverse_apply_image
  have hψ_fd : HasFDerivAt ψ (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) (cylinderToPlaneSouth L q) :=
    hstrict.to_localInverse.hasFDerivAt
  have hψ_cont : ContinuousAt ψ (cylinderToPlaneSouth L q) := hψ_fd.continuousAt
  have hright_inv : ∀ᶠ w in 𝓝 (cylinderToPlaneSouth L q), cylinderToPlaneSouth L (ψ w) = w :=
    hstrict.eventually_right_inverse
  have hψ_neg : ∀ᶠ w in 𝓝 (cylinderToPlaneSouth L q), (ψ w) 1 < 0 := by
    have hcont1 : ContinuousAt (fun w ↦ (ψ w) 1) (cylinderToPlaneSouth L q) :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt).comp hψ_cont
    have h0 : (ψ (cylinderToPlaneSouth L q)) 1 < 0 := by rw [hψ_w0]; exact hq1
    exact hcont1.eventually (Iio_mem_nhds h0)
  have hev_V : southProjectedField hL α hα.of_succ hper hreg p =ᶠ[𝓝 (cylinderToPlaneSouth L q)]
      fun w ↦ (‖w‖ • cylinderToPlaneSouthFDeriv L (ψ w)) (planarNormalMap α p (ψ w)) := by
    filter_upwards [hright_inv, hψ_neg] with w hw_inv hw_neg
    calc
      southProjectedField hL α hα.of_succ hper hreg p w
        = southProjectedField hL α hα.of_succ hper hreg p (cylinderToPlaneSouth L (ψ w)) := by
          rw [hw_inv]
      _ = ‖cylinderToPlaneSouth L (ψ w)‖ •
            cylinderToPlaneSouthFDeriv L (ψ w) (planarNormalMap α p (ψ w)) :=
          southProjectedField_cylinderToPlaneSouth hL α hα.of_succ hper hreg p hw_neg
      _ = (‖w‖ • cylinderToPlaneSouthFDeriv L (ψ w)) (planarNormalMap α p (ψ w)) := by
          rw [hw_inv, smul_apply]
  have hB_cont : ContinuousAt (fun w ↦ ‖w‖ • cylinderToPlaneSouthFDeriv L (ψ w))
      (cylinderToPlaneSouth L q) := by
    have heq_fderiv : cylinderToPlaneSouthFDeriv L =
        fun x ↦ reflectY.toContinuousLinearMap.comp (cylinderToPlaneFDeriv L x) := by
      ext x v i; fin_cases i <;>
        simp [cylinderToPlaneSouthFDeriv_apply, cylinderToPlaneFDeriv_apply, add_comm]
    rw [heq_fderiv]
    exact continuous_norm.continuousAt.smul
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) reflectY.toContinuousLinearMap).continuous.continuousAt).comp
        ((continuous_cylinderToPlaneFDeriv L).continuousAt.comp (hψ_w0 ▸ hψ_cont)))
  have hg_fd : HasFDerivAt (fun w ↦ planarNormalMap α p (ψ w))
      ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (cylinderToPlaneSouth L q) := by
    have h1 : HasFDerivAt (planarNormalMap α p) (planarNormalMapFDeriv α q)
        (ψ (cylinderToPlaneSouth L q)) := by
      rw [hψ_w0]
      exact hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))
    exact h1.comp (cylinderToPlaneSouth L q) hψ_fd
  have hV_fd : HasFDerivAt (southProjectedField hL α hα.of_succ hper hreg p)
      ((‖cylinderToPlaneSouth L q‖ •
          cylinderToPlaneSouthFDeriv L (ψ (cylinderToPlaneSouth L q))).comp
        ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)))) (cylinderToPlaneSouth L q) :=
    (hasFDerivAt_clm_apply_of_zero hB_cont (by rw [hψ_w0]; exact hcrit) hg_fd).congr_of_eventuallyEq
      hev_V
  let DV := (‖cylinderToPlaneSouth L q‖ •
      cylinderToPlaneSouthFDeriv L (ψ (cylinderToPlaneSouth L q))).comp
    ((planarNormalMapFDeriv α q).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)))
  have hDV_det : DV.det = ‖cylinderToPlaneSouth L q‖ ^ 2 * (planarNormalMapFDeriv α q).det := by
    dsimp only [DV]
    rw [hψ_w0]
    exact det_scaled_conj_eq (cylinderToPlaneSouthFDeriv L q) (planarNormalMapFDeriv α q) hAdet
      ‖cylinderToPlaneSouth L q‖
  have hw_sq_pos : 0 < ‖cylinderToPlaneSouth L q‖ ^ 2 :=
    sq_pos_of_pos (norm_cylinderToPlaneSouth_pos L q)
  have hDV_det_ne : DV.det ≠ 0 := by
    rw [hDV_det]
    exact mul_ne_zero hw_sq_pos.ne' hdet
  have hV_zero :
      southProjectedField hL α hα.of_succ hper hreg p (cylinderToPlaneSouth L q) = 0 := by
    rw [southProjectedField_cylinderToPlaneSouth hL α hα.of_succ hper hreg p hq1, hcrit, map_zero,
      smul_zero]
  rw [planarPoincareIndexR2_eq_sign_det _ hV_zero hV_fd hDV_det_ne,
    planarPoincareIndexR2_eq_sign_det _ hcrit
      (hasFDerivAt_planarNormalMap p q hα.contDiffAt (hreg (q 0))) hdet,
    hDV_det, sign_mul, sign_pos hw_sq_pos, one_mul]

end ProjectedVectorFields

end Papers.arxiv_2209_04279
