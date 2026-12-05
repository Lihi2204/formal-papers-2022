module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v1), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03482.Defs

import PaperLib.Analysis.PDE.Green.FluxDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# 3D Cylinder Gauss–Divergence Flux Balance and Mirror-Symmetric Flux Identity

This module formalizes the three-dimensional right-circular-cylinder Gauss–divergence flux balance
and the symmetric absolute flux identity $2 \pi r^2 |\langle S_y \rangle| =
4 \pi r |y \langle S_r \rangle|$ around a three-dimensional singular point in `arXiv:2205.03482v1`
(M. I. Tribelsky and B. Y. Rubinstein, *Nature of the Poynting Vector Field Singularities in
Resonant Light Scattering by Nanoparticles*, *Nanomaterials* 2022, 12(11), 1878).

## Main declarations

* `Papers.arxiv_2205_03482.closedCylinderXZ`: closed solid right circular cylinder of base radius
  $r$ and half-height $h$ centered at $\mathbf{r}_0 \in \mathbb{R}^3$ with bases parallel to the
  $(x, z)$ plane.
* `Papers.arxiv_2205_03482.cylinder_flux_balance_of_div3D_zero`: exact signed flux balance
  $4 \pi r h \langle S_r \rangle + \pi r^2 (\langle S_y \rangle_{y=+h} -
  \langle S_y \rangle_{y=-h}) = 0$ for any $C^1$ divergence-free vector field on an open
  neighborhood of the closed cylinder.
* `Papers.arxiv_2205_03482.poyntingField_reflectY_one_of_eOscillation`,
  `Papers.arxiv_2205_03482.poyntingField_reflectY_one_of_hOscillation`,
  `Papers.arxiv_2205_03482.poyntingField_embedXZ_neg_one_of_eOscillation`,
  `Papers.arxiv_2205_03482.poyntingField_embedXZ_neg_one_of_hOscillation`: odd transversal
  symmetry $S_y(x, -y, z) = -S_y(x, y, z)$ of the Poynting field under electric- or
  magnetic-oscillation mirror symmetry across $y = 0$.
* `Papers.arxiv_2205_03482.cylinder_flux_abs_eq`,
  `Papers.arxiv_2205_03482.cylinder_flux_abs_eq_of_eOscillation`,
  `Papers.arxiv_2205_03482.cylinder_flux_abs_eq_of_hOscillation`: symmetric absolute flux
  identity $2 \pi r^2 |\langle S_y \rangle| = 4 \pi r |y \langle S_r \rangle|$ under transversal
  oddness and under electric- or magnetic-oscillation mirror symmetry across $y = 0$.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.1,  (lines 266–271): `closedCylinderXZ`,
    `cylinder_flux_balance_of_div3D_zero`, `poyntingField_reflectY_one_of_eOscillation`,
    `poyntingField_reflectY_one_of_hOscillation`,
    `poyntingField_embedXZ_neg_one_of_eOscillation`,
    `poyntingField_embedXZ_neg_one_of_hOscillation`, `cylinder_flux_abs_eq`,
    `cylinder_flux_abs_eq_of_eOscillation`, `cylinder_flux_abs_eq_of_hOscillation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Function MeasureTheory Metric Set PaperLib.Green
open TauCeti.Green (windingWeight)
open scoped ContDiff Topology

/-! ### 1. Closed Right Circular Cylinder and Cylindrical Slice Calculus -/

/-- Closed solid right circular cylinder of base radius `r` and half-height `h` centered at
$\mathbf{r}_0 \in \mathbb{R}^3$ with circular bases parallel to the $(x, z)$ plane:
$\{\mathbf{p} \in \mathbb{R}^3 \mid (p_x - r_{0,x})^2 + (p_z - r_{0,z})^2 \le r^2 \text{ and }
|p_y - r_{0,y}| \le h\}$. -/
def closedCylinderXZ (r₀ : Euclid3) (r h : ℝ) : Set Euclid3 :=
  {p | (p 0 - r₀ 0) ^ 2 + (p 2 - r₀ 2) ^ 2 ≤ r ^ 2 ∧ |p 1 - r₀ 1| ≤ h}

lemma closedCylinderXZ_def (r₀ : Euclid3) (r h : ℝ) :
    closedCylinderXZ r₀ r h =
      {p | (p 0 - r₀ 0) ^ 2 + (p 2 - r₀ 2) ^ 2 ≤ r ^ 2 ∧ |p 1 - r₀ 1| ≤ h} := by rfl

@[simp]
lemma mem_closedCylinderXZ {r₀ p : Euclid3} {r h : ℝ} :
    p ∈ closedCylinderXZ r₀ r h ↔
      (p 0 - r₀ 0) ^ 2 + (p 2 - r₀ 2) ^ 2 ≤ r ^ 2 ∧ |p 1 - r₀ 1| ≤ h := by rfl

/-- For `0 ≤ r`, a cylindrical slice point `embedXZ r₀ y' w` belongs to `closedCylinderXZ r₀ r h`
if and only if `w ∈ closedBall 0 r` and `|y'| ≤ h`. -/
lemma embedXZ_mem_closedCylinderXZ_iff {r₀ : Euclid3} {r h y' : ℝ} {w : ℂ} (hr : 0 ≤ r) :
    embedXZ r₀ y' w ∈ closedCylinderXZ r₀ r h ↔ w ∈ closedBall (0 : ℂ) r ∧ |y'| ≤ h := by
  rw [mem_closedCylinderXZ, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg w) hr,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [embedXZ_apply_zero, embedXZ_apply_one, embedXZ_apply_two, add_sub_cancel_left]
  ring_nf

/-- A closed right circular cylinder of nonnegative radius `r` and half-height `h` around `r₀` is
contained in the closed Euclidean ball `closedBall r₀ (r + h)`. -/
lemma closedCylinderXZ_subset_closedBall {r₀ : Euclid3} {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    closedCylinderXZ r₀ r h ⊆ closedBall r₀ (r + h) := by
  intro p hp
  rw [mem_closedCylinderXZ] at hp
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  have hy : (p 1 - r₀ 1) ^ 2 ≤ h ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hh]
    exact hp.2
  nlinarith [hp.1, hy]

private def embedXZLinear : ℂ →L[ℝ] Euclid3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

private lemma embedXZLinear_one : embedXZLinear 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [embedXZLinear]

private lemma embedXZLinear_I : embedXZLinear Complex.I = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [embedXZLinear]

private def embedXZProdLinear : (ℝ × ℂ) →L[ℝ] Euclid3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (EuclideanSpace.single 1 1) +
    embedXZLinear.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

private lemma embedXZ_eq_add_prodLinear (r₀ : Euclid3) (y : ℝ) (w : ℂ) :
    embedXZ r₀ y w = r₀ + embedXZProdLinear (y, w) := by
  ext i; fin_cases i <;> simp [embedXZProdLinear, embedXZLinear]

private lemma contDiff_embedXZ_uncurry (r₀ : Euclid3) {n : ℕ∞ω} :
    ContDiff ℝ n (uncurry (embedXZ r₀)) := by
  have hfun : uncurry (embedXZ r₀) = fun p : ℝ × ℂ ↦ r₀ + embedXZProdLinear p := by
    funext p; exact embedXZ_eq_add_prodLinear r₀ p.1 p.2
  rw [hfun]
  exact contDiff_const.add embedXZProdLinear.contDiff

private lemma contDiff_embedXZ_right (r₀ : Euclid3) (y : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (embedXZ r₀ y) := by
  have hfun : embedXZ r₀ y = fun w : ℂ ↦ (r₀ + embedXZProdLinear (y, 0)) + embedXZLinear w := by
    funext w; ext i; fin_cases i <;> simp [embedXZProdLinear, embedXZLinear]
  rw [hfun]
  exact contDiff_const.add embedXZLinear.contDiff

private lemma hasFDerivAt_embedXZ_right (r₀ : Euclid3) (y : ℝ) (w : ℂ) :
    HasFDerivAt (embedXZ r₀ y) embedXZLinear w := by
  have hfun : embedXZ r₀ y = fun z : ℂ ↦ (r₀ + embedXZProdLinear (y, 0)) + embedXZLinear z := by
    funext z; ext i; fin_cases i <;> simp [embedXZProdLinear, embedXZLinear]
  rw [hfun]
  simpa using (embedXZLinear.hasFDerivAt (x := w)).const_add (r₀ + embedXZProdLinear (y, 0))

private lemma hasDerivAt_embedXZ_left (r₀ : Euclid3) (w : ℂ) (y : ℝ) :
    HasDerivAt (fun t ↦ embedXZ r₀ t w) (EuclideanSpace.single 1 1) y := by
  have hfun : (fun t ↦ embedXZ r₀ t w) =
      fun t : ℝ ↦ (r₀ + embedXZLinear w) + t • EuclideanSpace.single 1 1 := by
    funext t; ext i; fin_cases i <;> simp [embedXZLinear]
  rw [hfun]
  simpa using ((hasDerivAt_id y).smul_const
    (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1)).const_add (r₀ + embedXZLinear w)

private lemma continuous_embedXZ_left (r₀ : Euclid3) (w : ℂ) :
    Continuous (fun t ↦ embedXZ r₀ t w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_embedXZ_left r₀ w t).continuousAt

private lemma contDiffOn_coord {S : Euclid3 → Euclid3} {U : Set Euclid3} {n : ℕ∞ω}
    (hS : ContDiffOn ℝ n S U) (i : Fin 3) :
    ContDiffOn ℝ n (fun p ↦ S p i) U := by
  have hfun : (fun p ↦ S p i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ S := by
    funext p; simp
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hS

private lemma continuousOn_partialDerivReal {φ : Euclid3 → ℝ} {U : Set Euclid3}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (j : Fin 3) :
    ContinuousOn (partialDerivReal j φ) U := by
  have hf : ContinuousOn (fderiv ℝ φ) U :=
    (hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen hU hp).symm
  have hfun : partialDerivReal j φ =
      ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ := by
    funext p; simp
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp_continuousOn hf

private lemma integrableOn_baseSlice {S : Euclid3 → Euclid3} {U : Set Euclid3}
    {r₀ : Euclid3} {r y : ℝ} (hS : ContDiffOn ℝ 1 S U)
    (hsub : ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y w ∈ U) :
    IntegrableOn (fun w ↦ S (embedXZ r₀ y w) 1) (ball (0 : ℂ) r) volume := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r) ?_).mono_set
    ball_subset_closedBall
  exact (contDiffOn_coord hS 1).continuousOn.comp
    (contDiff_embedXZ_right r₀ y (n := 1)).continuous.continuousOn hsub

private lemma volume_real_ball_complex {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

/-- Area-weighted form of `meanBaseSy`: for `0 < r`, multiplying $\langle S_y \rangle$ by the disk
area $\pi r^2$ recovers the planar integral of $S_y$ over the open disk `ball 0 r`. -/
lemma mul_meanBaseSy_eq_setIntegral (S : Euclid3 → Euclid3) (r₀ : Euclid3) {r : ℝ}
    (hr : 0 < r) (y : ℝ) :
    Real.pi * r ^ 2 * meanBaseSy S r₀ r y = ∫ w in ball (0 : ℂ) r, S (embedXZ r₀ y w) 1 := by
  rw [meanBaseSy_def, ← volume_real_ball_complex hr.le, ← smul_eq_mul]
  exact measure_smul_setAverage _ measure_ball_lt_top.ne

/-- Area-weighted form of `meanSideSr`: for `h ≠ 0`, multiplying $\langle S_r \rangle$ by the
cylinder side-wall area $4 \pi r h$ recovers the iterated surface integral of $r S_r$. -/
lemma mul_meanSideSr_eq_intervalIntegral (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    4 * Real.pi * r * h * meanSideSr S r₀ r h =
      r * ∫ y' in (-h)..h, ∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ := by
  rw [meanSideSr_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ### 2. Exact 3D Cylinder Gauss–Divergence Flux Balance and Mirror Symmetry -/

private lemma circle_flux_slice_eq_neg_setIntegral_partialY
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r h y' : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hcyl : closedCylinderXZ r₀ r h ⊆ U)
    (hS : ContDiffOn ℝ 1 S U) (hdiv : ∀ p ∈ U, div3D S p = 0) (hy' : |y'| ≤ h) :
    r * (∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ) =
      -∫ w in ball (0 : ℂ) r, partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w) := by
  let V : Set ℂ := {w : ℂ | embedXZ r₀ y' w ∈ U}
  have hV : IsOpen V := hU.preimage (contDiff_embedXZ_right r₀ y' (n := 1)).continuous
  have hcbV : closedBall (0 : ℂ) r ⊆ V := fun w hw ↦
    hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, hy'⟩)
  have htrace : circleMap 0 r '' uIcc 0 (2 * Real.pi) ⊆ V := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hr]
    exact sphere_subset_closedBall.trans hcbV
  have hindex : ∀ z ∉ V, TauCeti.Contour.windingNumber (circleMap 0 r) 0 (2 * Real.pi) z = 0 := by
    intro z hz
    have hnotcb : z ∉ closedBall (0 : ℂ) r := fun hm ↦ hz (hcbV hm)
    rw [mem_closedBall] at hnotcb
    exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le (lt_of_not_ge hnotcb)
  let X : ℂ → ℝ := fun w ↦ S (embedXZ r₀ y' w) 0
  let Y : ℂ → ℝ := fun w ↦ S (embedXZ r₀ y' w) 2
  have hS0 : ContDiffOn ℝ 1 (fun p ↦ S p 0) U := contDiffOn_coord hS 0
  have hS2 : ContDiffOn ℝ 1 (fun p ↦ S p 2) U := contDiffOn_coord hS 2
  have hX : ContDiffOn ℝ 1 X V :=
    hS0.comp (contDiff_embedXZ_right r₀ y').contDiffOn fun _ hw ↦ hw
  have hY : ContDiffOn ℝ 1 Y V :=
    hS2.comp (contDiff_embedXZ_right r₀ y').contDiffOn fun _ hw ↦ hw
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)
  have hclosed : circleMap 0 r 0 = circleMap 0 r (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 r) 0).symm
  have hgreen :=
    (green_ac_flux_winding Real.two_pi_pos hac hclosed hV htrace hX hY hindex).2.2
  have hlhs : (∫ φ in (0 : ℝ)..(2 * Real.pi), fluxFun X Y (circleMap 0 r) φ) =
      r * ∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ := by
    have hfun : ∀ φ, fluxFun X Y (circleMap 0 r) φ = r * radialComponent S r₀ r y' φ := by
      intro φ
      rw [fluxFun_apply, deriv_circleMap, radialComponent_apply]
      simp only [X, Y, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub, add_zero, circleMap_zero_re, circleMap_zero_im]
      ring
    simp_rw [hfun, intervalIntegral.integral_const_mul]
  have hwgt : (fun w ↦ windingWeight (circleMap 0 r) 0 (2 * Real.pi) w * planarDiv X Y w) =
      (ball (0 : ℂ) r).indicator (planarDiv X Y) := by
    funext w
    rw [TauCeti.Green.Examples.windingWeight_circleMap hr]
    by_cases hw : w ∈ ball (0 : ℂ) r <;> simp [hw]
  have hdiv_slice : ∀ w ∈ ball (0 : ℂ) r,
      planarDiv X Y w = -partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w) := by
    intro w hw
    have hpU : embedXZ r₀ y' w ∈ U := hcbV (ball_subset_closedBall hw)
    have hd0 : DifferentiableAt ℝ (fun p ↦ S p 0) (embedXZ r₀ y' w) :=
      ((hS0 _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun p ↦ S p 2) (embedXZ r₀ y' w) :=
      ((hS2 _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero
    have hfX : fderiv ℝ X w =
        (fderiv ℝ (fun p ↦ S p 0) (embedXZ r₀ y' w)).comp embedXZLinear :=
      (hd0.hasFDerivAt.comp w (hasFDerivAt_embedXZ_right r₀ y' w)).fderiv
    have hfY : fderiv ℝ Y w =
        (fderiv ℝ (fun p ↦ S p 2) (embedXZ r₀ y' w)).comp embedXZLinear :=
      (hd2.hasFDerivAt.comp w (hasFDerivAt_embedXZ_right r₀ y' w)).fderiv
    rw [planarDiv_apply, hfX, hfY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      embedXZLinear_one, embedXZLinear_I, ← partialDerivReal_apply, ← partialDerivReal_apply]
    have h0 := hdiv (embedXZ r₀ y' w) hpU
    rw [div3D_def] at h0
    linarith
  rw [hlhs, hwgt, setIntegral_indicator measurableSet_ball,
    inter_eq_right.mpr (ball_subset_closedBall.trans hcbV)] at hgreen
  rw [hgreen, setIntegral_congr_fun measurableSet_ball hdiv_slice, integral_neg]

private lemma base_sub_eq_intervalIntegral
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r a b : ℝ}
    (hU : IsOpen U)
    (hcyl : ∀ y' ∈ uIcc a b, ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y' w ∈ U)
    (hS : ContDiffOn ℝ 1 S U) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
    S (embedXZ r₀ b w) 1 - S (embedXZ r₀ a w) 1 =
      ∫ y' in a..b, partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w) := by
  have hS1 : ContDiffOn ℝ 1 (fun p ↦ S p 1) U := contDiffOn_coord hS 1
  have hg_cont : ContinuousOn (partialDerivReal 1 (fun p ↦ S p 1)) U :=
    continuousOn_partialDerivReal hU hS1 1
  have hderiv : ∀ y' ∈ uIcc a b,
      HasDerivAt (fun t ↦ S (embedXZ r₀ t w) 1)
        (partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w)) y' := by
    intro y' hy'
    have hpU : embedXZ r₀ y' w ∈ U := hcyl y' hy' w hw
    have hd1 : DifferentiableAt ℝ (fun p ↦ S p 1) (embedXZ r₀ y' w) :=
      ((hS1 _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero
    have hcomp :=
      (hd1.hasFDerivAt.comp y' (hasDerivAt_embedXZ_left r₀ w y').hasFDerivAt).hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, partialDerivReal_apply] using hcomp
  have hint : IntervalIntegrable
      (fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w)) volume a b :=
    ContinuousOn.intervalIntegrable
      (hg_cont.comp (continuous_embedXZ_left r₀ w).continuousOn fun t ht ↦ hcyl t ht w hw)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- **3D Cylinder Gauss–Divergence Flux Balance**: for any $C^1$ vector field
$\mathbf{S} : \mathbb{R}^3 \to \mathbb{R}^3$ with vanishing divergence on an open neighborhood `U`
of the closed right circular cylinder `closedCylinderXZ r₀ r h` (`0 < r`, `0 < h`), the total
outward flux through the side wall and the top and bottom circular bases vanishes:
$4 \pi r h \langle S_r \rangle + \pi r^2 (\langle S_y \rangle_{y=+h} -
\langle S_y \rangle_{y=-h}) = 0$. -/
theorem cylinder_flux_balance_of_div3D_zero
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r h : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hh : 0 < h)
    (hcyl : closedCylinderXZ r₀ r h ⊆ U)
    (hS : ContDiffOn ℝ 1 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0) :
    4 * Real.pi * r * h * meanSideSr S r₀ r h +
      Real.pi * r ^ 2 * (meanBaseSy S r₀ r h - meanBaseSy S r₀ r (-h)) = 0 := by
  rw [mul_meanSideSr_eq_intervalIntegral S r₀ r hh.ne', ← intervalIntegral.integral_const_mul]
  have huIcc : uIcc (-h) h = Icc (-h) h := uIcc_of_le (by linarith)
  have hcongr : (∫ y' in (-h)..h,
        r * ∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ) =
      ∫ y' in (-h)..h,
        -∫ w in ball (0 : ℂ) r, partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w) := by
    refine intervalIntegral.integral_congr fun y' hy' ↦ ?_
    rw [huIcc] at hy'
    exact circle_flux_slice_eq_neg_setIntegral_partialY hU hr hcyl hS hdiv
      (abs_le.mpr ⟨hy'.1, hy'.2⟩)
  rw [hcongr, intervalIntegral.integral_neg]
  let f : ℝ → ℂ → ℝ := fun y' w ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w)
  have hS1 : ContDiffOn ℝ 1 (fun p ↦ S p 1) U := contDiffOn_coord hS 1
  have hg_cont : ContinuousOn (partialDerivReal 1 (fun p ↦ S p 1)) U :=
    continuousOn_partialDerivReal hU hS1 1
  have hK_sub : uncurry (embedXZ r₀) '' (Icc (-h) h ×ˢ closedBall (0 : ℂ) r) ⊆ U := by
    rintro _ ⟨⟨y', w⟩, ⟨hy', hw⟩, rfl⟩
    exact hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, abs_le.mpr ⟨hy'.1, hy'.2⟩⟩)
  have hf_cont : ContinuousOn (uncurry f) (Icc (-h) h ×ˢ closedBall (0 : ℂ) r) :=
    hg_cont.comp (contDiff_embedXZ_uncurry r₀ (n := 1)).continuous.continuousOn
      (mapsTo_iff_image_subset.mpr hK_sub)
  have hf_intK : IntegrableOn (uncurry f) (Icc (-h) h ×ˢ closedBall (0 : ℂ) r) volume :=
    hf_cont.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r))
  have hf_prod : Integrable (uncurry f)
      ((volume.restrict (uIoc (-h) h)).prod (volume.restrict (ball (0 : ℂ) r))) := by
    rw [Measure.prod_restrict]
    refine hf_intK.mono_set (prod_mono ?_ ball_subset_closedBall)
    rw [uIoc_of_le (by linarith)]
    exact Ioc_subset_Icc_self
  rw [intervalIntegral_integral_swap hf_prod]
  have hcyl_mem : ∀ y' ∈ uIcc (-h) h, ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y' w ∈ U := by
    intro y' hy' w hw
    rw [huIcc] at hy'
    exact hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, abs_le.mpr ⟨hy'.1, hy'.2⟩⟩)
  have hftc : ∀ w ∈ ball (0 : ℂ) r,
      (∫ y' in (-h)..h, f y' w) = S (embedXZ r₀ h w) 1 - S (embedXZ r₀ (-h) w) 1 := by
    intro w hw
    exact (base_sub_eq_intervalIntegral hU hcyl_mem hS w (ball_subset_closedBall hw)).symm
  have hint_pos : IntegrableOn (fun w ↦ S (embedXZ r₀ h w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS fun w hw ↦
      hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, by simp [abs_of_pos hh]⟩)
  have hint_neg : IntegrableOn (fun w ↦ S (embedXZ r₀ (-h) w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS fun w hw ↦
      hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, by simp [abs_of_pos hh]⟩)
  rw [setIntegral_congr_fun measurableSet_ball hftc, integral_sub hint_pos hint_neg,
    ← mul_meanBaseSy_eq_setIntegral S r₀ hr h, ← mul_meanBaseSy_eq_setIntegral S r₀ hr (-h)]
  ring

/-- Under electric-oscillation mirror symmetry across $y = 0$, the transversal Poynting component
$S_y$ is odd under $y \mapsto -y$: $S_y(x, -y, z) = -S_y(x, y, z)$. -/
theorem poyntingField_reflectY_one_of_eOscillation {E H : Euclid3 → Vec3C}
    (hEH : IsEOscillationMirrorField E H) (p : Euclid3) :
    poyntingField E H (reflectY p) 1 = -poyntingField E H p 1 := by
  rcases isEOscillationMirrorField_iff.mp hEH p with ⟨hE0, _, hE2, hH0, _, hH2⟩
  simp only [poyntingField_apply, poyntingVecAt_apply_one, hE0, hE2, hH0, hH2, map_neg]
  ring_nf
  simp only [← Complex.neg_re]
  congr 1
  ring

/-- Under magnetic-oscillation mirror symmetry across $y = 0$, the transversal Poynting component
$S_y$ is odd under $y \mapsto -y$: $S_y(x, -y, z) = -S_y(x, y, z)$. -/
theorem poyntingField_reflectY_one_of_hOscillation {E H : Euclid3 → Vec3C}
    (hEH : IsHOscillationMirrorField E H) (p : Euclid3) :
    poyntingField E H (reflectY p) 1 = -poyntingField E H p 1 := by
  rcases isHOscillationMirrorField_iff.mp hEH p with ⟨hE0, _, hE2, hH0, _, hH2⟩
  simp only [poyntingField_apply, poyntingVecAt_apply_one, hE0, hE2, hH0, hH2]
  simp only [← Complex.neg_re]
  congr 1
  ring

private lemma reflectY_embedXZ_of_zero {r₀ : Euclid3} (hr₀ : r₀ 1 = 0) (y : ℝ) (w : ℂ) :
    reflectY (embedXZ r₀ y w) = embedXZ r₀ (-y) w := by
  ext i; fin_cases i <;> simp [hr₀]

/-- For a center $\mathbf{r}_0$ on the plane $y = 0$, electric-oscillation mirror symmetry implies
odd transversal symmetry $S_y(\mathbf{r}_0 + (\mathrm{Re}\,w, -y, \mathrm{Im}\,w)) =
-S_y(\mathbf{r}_0 + (\mathrm{Re}\,w, y, \mathrm{Im}\,w))$ across opposite cylinder bases. -/
theorem poyntingField_embedXZ_neg_one_of_eOscillation {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hEH : IsEOscillationMirrorField E H) (hr₀ : r₀ 1 = 0) (y : ℝ) (w : ℂ) :
    poyntingField E H (embedXZ r₀ (-y) w) 1 = -poyntingField E H (embedXZ r₀ y w) 1 := by
  rw [← reflectY_embedXZ_of_zero hr₀, poyntingField_reflectY_one_of_eOscillation hEH]

/-- For a center $\mathbf{r}_0$ on the plane $y = 0$, magnetic-oscillation mirror symmetry implies
odd transversal symmetry $S_y(\mathbf{r}_0 + (\mathrm{Re}\,w, -y, \mathrm{Im}\,w)) =
-S_y(\mathbf{r}_0 + (\mathrm{Re}\,w, y, \mathrm{Im}\,w))$ across opposite cylinder bases. -/
theorem poyntingField_embedXZ_neg_one_of_hOscillation {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hEH : IsHOscillationMirrorField E H) (hr₀ : r₀ 1 = 0) (y : ℝ) (w : ℂ) :
    poyntingField E H (embedXZ r₀ (-y) w) 1 = -poyntingField E H (embedXZ r₀ y w) 1 := by
  rw [← reflectY_embedXZ_of_zero hr₀, poyntingField_reflectY_one_of_hOscillation hEH]

/-- **Symmetric 3D Cylinder Flux Identity**: for a $C^1$ divergence-free vector field $\mathbf{S}$
on an open neighborhood `U` of the closed right circular cylinder of base radius `r > 0` and height
$2|y|$ (`y ≠ 0`) around $\mathbf{r}_0$ whose transversal component $S_y$ is odd between the top and
bottom bases, the base and side-wall surface averages satisfy
$2 \pi r^2 |\langle S_y \rangle| = 4 \pi r |y \langle S_r \rangle|$. -/
theorem cylinder_flux_abs_eq
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r y : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hy : y ≠ 0)
    (hcyl : closedCylinderXZ r₀ r |y| ⊆ U)
    (hS : ContDiffOn ℝ 1 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0)
    (hodd : ∀ w ∈ ball (0 : ℂ) r, S (embedXZ r₀ (-y) w) 1 = -S (embedXZ r₀ y w) 1) :
    2 * Real.pi * r ^ 2 * |meanBaseSy S r₀ r y| =
      4 * Real.pi * r * |y * meanSideSr S r₀ r (|y|)| := by
  have habs_y : 0 < |y| := abs_pos.mpr hy
  have hbal := cylinder_flux_balance_of_div3D_zero hU hr habs_y hcyl hS hdiv
  have hmean_odd : meanBaseSy S r₀ r (-y) = -meanBaseSy S r₀ r y := by
    rw [meanBaseSy_def, meanBaseSy_def, setAverage_eq, setAverage_eq,
      setIntegral_congr_fun measurableSet_ball hodd, integral_neg, smul_neg]
  have hdiff_abs :
      |meanBaseSy S r₀ r |y| - meanBaseSy S r₀ r (-|y|)| = 2 * |meanBaseSy S r₀ r y| := by
    rcases lt_or_gt_of_ne hy with hylt | hygt
    · rw [abs_of_neg hylt, neg_neg, hmean_odd,
        show -meanBaseSy S r₀ r y - meanBaseSy S r₀ r y = -(2 * meanBaseSy S r₀ r y) by ring,
        abs_neg, abs_mul, abs_of_pos two_pos]
    · rw [abs_of_pos hygt, hmean_odd, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]
  have heq : Real.pi * r ^ 2 * (meanBaseSy S r₀ r |y| - meanBaseSy S r₀ r (-|y|)) =
      -(4 * Real.pi * r * (|y| * meanSideSr S r₀ r |y|)) := by linarith
  have habs_eq := congrArg abs heq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi * r ^ 2), hdiff_abs, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi * r), abs_mul, abs_abs, ← abs_mul] at habs_eq
  linarith

/-- Specialization of `cylinder_flux_abs_eq` to a monochromatic Poynting field
$\mathbf{S} = \mathrm{Re}(\mathbf{E} \times \overline{\mathbf{H}})$ with electric-oscillation
mirror symmetry across $y = 0$ centered at a point $\mathbf{r}_0$ in the invariant plane $y = 0$. -/
theorem cylinder_flux_abs_eq_of_eOscillation
    {E H : Euclid3 → Vec3C} {U : Set Euclid3} {r₀ : Euclid3} {r y : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hy : y ≠ 0) (hr₀ : r₀ 1 = 0)
    (hcyl : closedCylinderXZ r₀ r |y| ⊆ U)
    (hS : ContDiffOn ℝ 1 (poyntingField E H) U)
    (hdiv : ∀ p ∈ U, div3D (poyntingField E H) p = 0)
    (hEH : IsEOscillationMirrorField E H) :
    2 * Real.pi * r ^ 2 * |meanBaseSy (poyntingField E H) r₀ r y| =
      4 * Real.pi * r * |y * meanSideSr (poyntingField E H) r₀ r (|y|)| :=
  cylinder_flux_abs_eq hU hr hy hcyl hS hdiv fun w _ ↦
    poyntingField_embedXZ_neg_one_of_eOscillation hEH hr₀ y w

/-- Specialization of `cylinder_flux_abs_eq` to a monochromatic Poynting field
$\mathbf{S} = \mathrm{Re}(\mathbf{E} \times \overline{\mathbf{H}})$ with magnetic-oscillation
mirror symmetry across $y = 0$ centered at a point $\mathbf{r}_0$ in the invariant plane $y = 0$. -/
theorem cylinder_flux_abs_eq_of_hOscillation
    {E H : Euclid3 → Vec3C} {U : Set Euclid3} {r₀ : Euclid3} {r y : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hy : y ≠ 0) (hr₀ : r₀ 1 = 0)
    (hcyl : closedCylinderXZ r₀ r |y| ⊆ U)
    (hS : ContDiffOn ℝ 1 (poyntingField E H) U)
    (hdiv : ∀ p ∈ U, div3D (poyntingField E H) p = 0)
    (hEH : IsHOscillationMirrorField E H) :
    2 * Real.pi * r ^ 2 * |meanBaseSy (poyntingField E H) r₀ r y| =
      4 * Real.pi * r * |y * meanSideSr (poyntingField E H) r₀ r (|y|)| :=
  cylinder_flux_abs_eq hU hr hy hcyl hS hdiv fun w _ ↦
    poyntingField_embedXZ_neg_one_of_hOscillation hEH hr₀ y w

end Papers.arxiv_2205_03482
