module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_06617.Defs
public import Papers.arxiv_2212_06617.Objectivity
public import Papers.arxiv_2212_06617.Objectivization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Three-Dimensional ABC Flow Examples (Section 4.2)

This module formalizes Section 4.2 of Kaszás, Pedergnana, and Haller (`arXiv:2212.06617v1`) on
canonical `Mathlib`, `TauCeti`, and `Papers.arxiv_2212_06617` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `cubeDomain3D`, `cubeMeasure3D`, `cubeMeasure3D_real_univ`, `centerOfMass_cubeMeasure3D`,
  `inertiaTensor_cubeMeasure3D`, `inertiaTensor_cubeMeasure3D_posDef`: Cubic domain
  $U = [-\pi, \pi]^3$ with uniform unit-density mass measure of total mass $8\pi^3$, center of
  mass $\bar{\mathbf{x}} = \mathbf{0}$, and isotropic positive-definite moment of inertia tensor
  $\boldsymbol{\Theta} = \frac{16}{3}\pi^5 \mathbf{I}_3$.
- `abcVel`, `meanVel_abcVel`, `optimalAngularVel_abcVel`, `deformationVel_abcVel`: Classic
  three-dimensional Arnold–Beltrami–Childress (ABC) flow (`eq:abc`, lines 952–961), vanishing mean
  velocity $\bar{\mathbf{v}} = \mathbf{0}$, optimal angular velocity
  $\boldsymbol{\omega} = \frac{3}{2\pi^2}(C, A, B)^T$ (`eq:abcomega`, lines 967–971), and
  deformation velocity $\mathbf{v}_d = \mathbf{v} - \boldsymbol{\omega} \times \mathbf{x}$.
- `vecCurl_abcVel`, `vecCurl_deformationVel_abcVel`, `enstrophy_abcVel`, `helicity_abcVel`,
  `deformationKineticEnergy_not_prop_enstrophy_helicity`: Beltrami identity
  $\nabla \times \mathbf{v} = \mathbf{v}$, deformation vorticity
  $\nabla \times \mathbf{v}_d = \mathbf{v} - 2\boldsymbol{\omega}$, classic relations
  $\mathcal{E} = 2E$ and $H = 4E^2$, and proof that $E_d$ is proportional to neither
  $\mathcal{E}_d$ nor $H_d$ for $A = \sqrt{3}$, $B = \sqrt{2}$, $C = 1$ (Figure 5).
- `rotatingFrameZ`, `rotatingFrameZDeriv`, `rotatingFrameZ_mem_SO3`, `hasDerivAt_rotatingFrameZ`,
  `crossProductMatrix_axisZ_eq`, `deformationKineticEnergy_transformedVel_abcVel`,
  `kineticEnergy_transformedVel_abcVel_time_dependent`: Rotating-frame transformation around the
  $z$-axis (`eq:rotatingFrameABC`, `eq:transformed velocity`), verifying frame-indifference of
  $E_d$ alongside explicit time dependence of $\hat{E}(\mathbf{y}, t)$ at $\omega_r = 5$,
  $t = 0$ versus $t = \pi / 10$ (Figure 6).

## Source correspondence

- Section 4.2 (`eq:abc`–`eq:transformed velocity`, lines 943–1081) and Figures 5–6 in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- On lines 974–981, the paper prints $\mathbf{v}_d = \mathbf{v} - \frac{3}{2\pi^2}
  (B x_2 - A x_3,\, C x_3 - B x_1,\, A x_1 - C x_2)^T$, reversing the sign of
  $\boldsymbol{\omega} \times \mathbf{x} = \frac{3}{2\pi^2}(A x_3 - B x_2,\, B x_1 - C x_3,\,
  C x_2 - A x_1)^T$; `deformationVel_abcVel` states the exact identity for
  $\mathbf{v} - \boldsymbol{\omega} \times \mathbf{x}$.
- On line 992, the paper states that classic helicity equals twice the kinetic energy, whereas
  $H = |\mathbf{v} \cdot (\nabla \times \mathbf{v})|^2 = |\mathbf{v}|^4 = 4E^2$ (`helicity_abcVel`).
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Cubic Domain $U = [-\pi, \pi]^3$ and Inertia Tensor -/

/-- Three-dimensional periodic cube domain $U = [-\pi, \pi]^3 \subset \mathbb{R}^3$
(`line 963`). -/
@[expose] noncomputable def cubeDomain3D : Set Vec3 :=
  Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi

/-- Unfolding lemma for `cubeDomain3D`. -/
lemma cubeDomain3D_def :
    cubeDomain3D = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi := rfl

/-- Uniform unit-density mass measure on the cubic domain $U = [-\pi, \pi]^3$. -/
@[expose] noncomputable def cubeMeasure3D : Measure Vec3 :=
  massMeasure cubeDomain3D 1

/-- Unfolding lemma for `cubeMeasure3D`. -/
lemma cubeMeasure3D_def : cubeMeasure3D = massMeasure cubeDomain3D 1 := rfl

private lemma cubeMeasure3D_eq_restrict :
    cubeMeasure3D = volume.restrict cubeDomain3D := by
  simp [cubeMeasure3D_def, massMeasure_def]

private lemma cubeDomain3D_measurableSet : MeasurableSet cubeDomain3D :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma cubeDomain3D_isCompact : IsCompact cubeDomain3D :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private def reflectCoord3D (i : Fin 3) (x : Vec3) : Vec3 :=
  Function.update x i (-x i)

private def reflectCoord3DHomeo (i : Fin 3) : Vec3 ≃ₜ Vec3 where
  toFun := reflectCoord3D i
  invFun := reflectCoord3D i
  left_inv x := by
    ext j
    simp only [reflectCoord3D, Function.update_apply]
    split_ifs with hji
    · subst hji; ring
    · rfl
  right_inv x := by
    ext j
    simp only [reflectCoord3D, Function.update_apply]
    split_ifs with hji
    · subst hji; ring
    · rfl
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro j
    simp only [reflectCoord3D, Function.update_apply]
    split_ifs with hji
    · subst hji; exact (continuous_apply j).neg
    · exact continuous_apply j
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro j
    simp only [reflectCoord3D, Function.update_apply]
    split_ifs with hji
    · subst hji; exact (continuous_apply j).neg
    · exact continuous_apply j

private lemma volume_real_neg_mp3D :
    MeasurePreserving Neg.neg (volume : Measure ℝ) volume := by
  refine ⟨measurable_neg, (Measure.ext_of_Ioc _ _ fun c d _ ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_neg measurableSet_Ioc, Real.volume_Ioc]
  have hpre : Neg.neg ⁻¹' Set.Ioc c d = Set.Ico (-d) (-c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre, Real.volume_Ico]
  ring_nf

private lemma reflectCoord3D_preimage_cubeDomain3D (i : Fin 3) :
    reflectCoord3D i ⁻¹' cubeDomain3D = cubeDomain3D := by
  ext x
  simp only [Set.mem_preimage, cubeDomain3D_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    reflectCoord3D, Function.update_apply, Set.mem_Icc]
  constructor
  · intro hx j
    by_cases hji : j = i
    · subst hji
      have h := hx j
      simp only [ite_true] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · have h := hx j
      simp only [hji, ite_false] at h
      exact h
  · intro hx j
    by_cases hji : j = i
    · subst hji
      simp only [ite_true]
      exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
    · simp only [hji, ite_false]
      exact hx j

private lemma integral_cubeDomain3D_eq_zero_of_reflect_neg (i : Fin 3) {f : Vec3 → ℝ}
    (hf : ∀ x, f (reflectCoord3D i x) = -f x) :
    ∫ x in cubeDomain3D, f x = 0 := by
  have hmp_vol : MeasurePreserving (reflectCoord3D i) volume volume := by
    have hfun : reflectCoord3D i =
        fun x : Vec3 ↦ fun j ↦ (if j = i then Neg.neg else id) (x j) := by
      ext x j
      simp only [reflectCoord3D, Function.update_apply]
      split_ifs with hji
      · subst hji; rfl
      · rfl
    rw [hfun]
    refine MeasureTheory.volume_preserving_pi fun j ↦ ?_
    split_ifs
    · exact volume_real_neg_mp3D
    · exact MeasurePreserving.id volume
  have hmp : MeasurePreserving (reflectCoord3D i)
      (volume.restrict cubeDomain3D) (volume.restrict cubeDomain3D) := by
    have h := hmp_vol.restrict_preimage cubeDomain3D_measurableSet
    rwa [reflectCoord3D_preimage_cubeDomain3D i] at h
  have hmap : Measure.map (⇑(reflectCoord3DHomeo i)) (volume.restrict cubeDomain3D) =
      volume.restrict cubeDomain3D :=
    hmp.map_eq
  have heq : ∫ x, f (reflectCoord3D i x) ∂(volume.restrict cubeDomain3D) =
      ∫ x, f x ∂(volume.restrict cubeDomain3D) :=
    ((reflectCoord3DHomeo i).measurableEmbedding.integral_map f).symm.trans (by rw [hmap])
  simp_rw [hf] at heq
  rw [integral_neg] at heq
  linarith

private lemma integral_cubeDomain3D_prod (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ x in cubeDomain3D, f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      (∫ t in (-Real.pi)..Real.pi, f₀ t) *
        (∫ t in (-Real.pi)..Real.pi, f₁ t) *
        (∫ t in (-Real.pi)..Real.pi, f₂ t) := by
  let s : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-Real.pi) Real.pi
  let g : Fin 3 → ℝ → ℝ := fun i ↦ (s i).indicator (fun t ↦
    match i with
    | 0 => f₀ t
    | 1 => f₁ t
    | 2 => f₂ t)
  have hs_meas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hU_eq : cubeDomain3D = Set.univ.pi s := rfl
  rw [hU_eq, ← MeasureTheory.integral_indicator hs_meas]
  have hind : (Set.univ.pi s).indicator (fun x : Vec3 ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) =
      fun x : Vec3 ↦ ∏ i : Fin 3, g i (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · have hx0 : x 0 ∈ s 0 := hx 0 (Set.mem_univ 0)
      have hx1 : x 1 ∈ s 1 := hx 1 (Set.mem_univ 1)
      have hx2 : x 2 ∈ s 2 := hx 2 (Set.mem_univ 2)
      simp [Set.indicator_of_mem hx, Fin.prod_univ_three, g, Set.indicator_of_mem hx0,
        Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
    · simp only [Set.indicator_of_notMem hx, Fin.prod_univ_three, g]
      by_cases hx0 : x 0 ∈ s 0
      · by_cases hx1 : x 1 ∈ s 1
        · have hx2 : x 2 ∉ s 2 := fun h2 ↦ hx fun i _ ↦ by fin_cases i <;> assumption
          simp [Set.indicator_of_notMem hx2]
        · simp [Set.indicator_of_notMem hx1]
      · simp [Set.indicator_of_notMem hx0]
  rw [hind, MeasureTheory.integral_fin_nat_prod_volume_eq_prod g]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [Fin.prod_univ_three, g, s, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]

private lemma intervalIntegral_pi_one :
    ∫ _t in (-Real.pi)..Real.pi, (1 : ℝ) = 2 * Real.pi := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private lemma intervalIntegral_pi_sq :
    ∫ t in (-Real.pi)..Real.pi, t ^ 2 = (2 / 3 : ℝ) * Real.pi ^ 3 := by
  rw [integral_pow]
  norm_num
  ring

private lemma intervalIntegral_pi_cos :
    ∫ t in (-Real.pi)..Real.pi, Real.cos t = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt Real.sin (Real.cos t) t :=
    fun t _ ↦ Real.hasDerivAt_sin t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Real.continuous_cos.intervalIntegrable _ _)
  rw [h]
  simp

private lemma intervalIntegral_pi_mul_sin :
    ∫ t in (-Real.pi)..Real.pi, t * Real.sin t = 2 * Real.pi := by
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul Real.continuous_sin).intervalIntegrable _ _)
  rw [h]
  simp
  ring

/-- Total mass of `cubeMeasure3D` on $U = [-\pi, \pi]^3$ equals $8\pi^3$. -/
theorem cubeMeasure3D_real_univ : cubeMeasure3D.real Set.univ = 8 * Real.pi ^ 3 := by
  rw [cubeMeasure3D_eq_restrict, Measure.real, Measure.restrict_apply_univ]
  have h1 : (volume cubeDomain3D).toReal = ∫ x in cubeDomain3D, (1 : ℝ) := by
    simp [Measure.real]
  rw [h1]
  have hprod : (fun _ : Vec3 ↦ (1 : ℝ)) =
      fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
    ext x; ring
  rw [hprod, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1),
    intervalIntegral_pi_one]
  ring

/-- Total mass of `cubeMeasure3D` is strictly positive. -/
theorem cubeMeasure3D_real_univ_pos : 0 < cubeMeasure3D.real Set.univ := by
  rw [cubeMeasure3D_real_univ]
  have hpi := Real.pi_pos
  positivity

/-- Center of mass of `cubeMeasure3D` on $U = [-\pi, \pi]^3$ is $\bar{\mathbf{x}} = \mathbf{0}$
(`eq:abcomega`, line 967). -/
theorem centerOfMass_cubeMeasure3D : centerOfMass cubeMeasure3D = 0 := by
  have hx : Integrable (fun x : Vec3 ↦ x) cubeMeasure3D := by
    rw [cubeMeasure3D_eq_restrict]
    exact continuous_id.continuousOn.integrableOn_compact cubeDomain3D_isCompact
  ext j
  change (cubeMeasure3D.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
      (∫ x, x ∂cubeMeasure3D) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hx,
    cubeMeasure3D_eq_restrict]
  simp only [ContinuousLinearMap.proj_apply]
  have hz : ∫ x in cubeDomain3D, x j = 0 :=
    integral_cubeDomain3D_eq_zero_of_reflect_neg j fun x ↦ by simp [reflectCoord3D]
  rw [hz, mul_zero]

private lemma integral_cubeDomain3D_coord_sq (k : Fin 3) :
    ∫ x in cubeDomain3D, x k ^ 2 = (8 / 3 : ℝ) * Real.pi ^ 5 := by
  match k with
  | 0 =>
    have h1 : (fun x : Vec3 ↦ x 0 ^ 2) =
        fun x ↦ (fun t ↦ t ^ 2) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun t ↦ t ^ 2) (fun _ ↦ 1) (fun _ ↦ 1),
      intervalIntegral_pi_sq, intervalIntegral_pi_one]
    ring
  | 1 =>
    have h1 : (fun x : Vec3 ↦ x 1 ^ 2) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun t ↦ t ^ 2) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1),
      intervalIntegral_pi_sq, intervalIntegral_pi_one]
    ring
  | 2 =>
    have h1 : (fun x : Vec3 ↦ x 2 ^ 2) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun t ↦ t ^ 2) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t ^ 2),
      intervalIntegral_pi_sq, intervalIntegral_pi_one]
    ring

private lemma integrable_inertiaIntegrand_cubeMeasure3D (i j : Fin 3) :
    Integrable (fun x ↦ inertiaIntegrand x (centerOfMass cubeMeasure3D) i j) cubeMeasure3D := by
  rw [cubeMeasure3D_eq_restrict]
  have hc : Continuous
      (fun x : Vec3 ↦ inertiaIntegrand x (centerOfMass (volume.restrict cubeDomain3D)) i j) := by
    simp only [inertiaIntegrand_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact (((Continuous.dotProduct (continuous_id.sub continuous_const)
      (continuous_id.sub continuous_const)).mul continuous_const).sub
      (((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
        ((continuous_apply j).comp (continuous_id.sub continuous_const))))
  exact hc.continuousOn.integrableOn_compact cubeDomain3D_isCompact

/-- Moment of inertia tensor of `cubeMeasure3D` on $U = [-\pi, \pi]^3$ is isotropic:
$\boldsymbol{\Theta} = \frac{16}{3}\pi^5 \mathbf{I}_3$. -/
theorem inertiaTensor_cubeMeasure3D :
    inertiaTensor cubeMeasure3D = ((16 / 3 : ℝ) * Real.pi ^ 5) • (1 : Mat3) := by
  have hint_fn : ∀ g : Vec3 → ℝ, Continuous g → IntegrableOn g cubeDomain3D volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact cubeDomain3D_isCompact
  ext i j
  rw [inertiaTensor_apply_eq_integral cubeMeasure3D_real_univ_pos, centerOfMass_cubeMeasure3D,
    cubeMeasure3D_eq_restrict]
  match i, j with
  | 0, 0 =>
    have heq : (fun x : Vec3 ↦ inertiaIntegrand x 0 0 0) = fun x ↦ x 1 ^ 2 + x 2 ^ 2 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [heq, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_cubeDomain3D_coord_sq 1, integral_cubeDomain3D_coord_sq 2]
    simp; ring
  | 0, 1 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 0 1 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 0 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 0, 2 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 0 2 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 0 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 1, 0 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 1 0 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 1 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 1, 1 =>
    have heq : (fun x : Vec3 ↦ inertiaIntegrand x 0 1 1) = fun x ↦ x 0 ^ 2 + x 2 ^ 2 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [heq, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_cubeDomain3D_coord_sq 0, integral_cubeDomain3D_coord_sq 2]
    simp; ring
  | 1, 2 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 1 2 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 1 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 2, 0 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 2 0 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 2 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 2, 1 =>
    have hodd : ∫ x in cubeDomain3D, inertiaIntegrand x 0 2 1 = 0 :=
      integral_cubeDomain3D_eq_zero_of_reflect_neg 2 fun x ↦ by
        simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, reflectCoord3D]
    rw [hodd]; simp
  | 2, 2 =>
    have heq : (fun x : Vec3 ↦ inertiaIntegrand x 0 2 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [heq, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_cubeDomain3D_coord_sq 0, integral_cubeDomain3D_coord_sq 1]
    simp; ring

/-- The moment of inertia tensor of `cubeMeasure3D` is positive definite. -/
theorem inertiaTensor_cubeMeasure3D_posDef : (inertiaTensor cubeMeasure3D).PosDef := by
  rw [inertiaTensor_cubeMeasure3D]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun ω hω ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hc : 0 < (16 / 3 : ℝ) * Real.pi ^ 5 := by
      have hpi := Real.pi_pos
      positivity
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_pos hc ?_
    simp only [dotProduct, Fin.sum_univ_three]
    by_contra hle
    push Not at hle
    apply hω
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]

/-! ### 2. ABC Velocity Field (`eq:abc`) and Optimal Rigid-Body Decomposition (`eq:abcomega`) -/

/-- Classic three-dimensional Arnold–Beltrami–Childress (ABC) velocity field (`eq:abc`,
lines 952–961). -/
@[expose] noncomputable def abcVel (A B C : ℝ) (x : Vec3) : Vec3 :=
  ![A * Real.sin (x 2) + C * Real.cos (x 1),
    B * Real.sin (x 0) + A * Real.cos (x 2),
    C * Real.sin (x 1) + B * Real.cos (x 0)]

/-- Unfolding lemma for `abcVel`. -/
lemma abcVel_def (A B C : ℝ) (x : Vec3) :
    abcVel A B C x =
      ![A * Real.sin (x 2) + C * Real.cos (x 1),
        B * Real.sin (x 0) + A * Real.cos (x 2),
        C * Real.sin (x 1) + B * Real.cos (x 0)] := rfl

@[simp]
lemma abcVel_zero (A B C : ℝ) (x : Vec3) :
    abcVel A B C x 0 = A * Real.sin (x 2) + C * Real.cos (x 1) := rfl

@[simp]
lemma abcVel_one (A B C : ℝ) (x : Vec3) :
    abcVel A B C x 1 = B * Real.sin (x 0) + A * Real.cos (x 2) := rfl

@[simp]
lemma abcVel_two (A B C : ℝ) (x : Vec3) :
    abcVel A B C x 2 = C * Real.sin (x 1) + B * Real.cos (x 0) := rfl

/-- The ABC velocity field is everywhere differentiable. -/
theorem differentiable_abcVel (A B C : ℝ) : Differentiable ℝ (abcVel A B C) := by
  rw [differentiable_pi]
  intro i
  match i with
  | 0 => simp only [abcVel_zero]; fun_prop
  | 1 => simp only [abcVel_one]; fun_prop
  | 2 => simp only [abcVel_two]; fun_prop

private lemma continuous_abcVel (A B C : ℝ) : Continuous (abcVel A B C) :=
  (differentiable_abcVel A B C).continuous

private lemma integrable_abcVel (A B C : ℝ) : Integrable (abcVel A B C) cubeMeasure3D := by
  rw [cubeMeasure3D_eq_restrict]
  exact (continuous_abcVel A B C).continuousOn.integrableOn_compact cubeDomain3D_isCompact

private lemma integral_cubeDomain3D_sin (k : Fin 3) :
    ∫ x in cubeDomain3D, Real.sin (x k) = 0 :=
  integral_cubeDomain3D_eq_zero_of_reflect_neg k fun x ↦ by
    simp [reflectCoord3D, Real.sin_neg]

private lemma integral_cubeDomain3D_cos (k : Fin 3) :
    ∫ x in cubeDomain3D, Real.cos (x k) = 0 := by
  match k with
  | 0 =>
    have h1 : (fun x : Vec3 ↦ Real.cos (x 0)) =
        fun x ↦ Real.cos (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod Real.cos (fun _ ↦ 1) (fun _ ↦ 1), intervalIntegral_pi_cos]
    ring
  | 1 =>
    have h1 : (fun x : Vec3 ↦ Real.cos (x 1)) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * Real.cos (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) Real.cos (fun _ ↦ 1), intervalIntegral_pi_cos]
    ring
  | 2 =>
    have h1 : (fun x : Vec3 ↦ Real.cos (x 2)) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * Real.cos (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun _ ↦ 1) Real.cos, intervalIntegral_pi_cos]
    ring

/-- Mean velocity of the ABC flow on $U = [-\pi, \pi]^3$ is $\bar{\mathbf{v}} = \mathbf{0}$
(`eq:abcomega`, line 967). -/
theorem meanVel_abcVel (A B C : ℝ) : meanVel cubeMeasure3D (abcVel A B C) = 0 := by
  have hint_fn : ∀ g : Vec3 → ℝ, Continuous g → IntegrableOn g cubeDomain3D volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact cubeDomain3D_isCompact
  ext j
  change (cubeMeasure3D.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
      (∫ x, abcVel A B C x ∂cubeMeasure3D) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (integrable_abcVel A B C),
    cubeMeasure3D_eq_restrict]
  simp only [ContinuousLinearMap.proj_apply]
  match j with
  | 0 =>
    simp only [abcVel_zero]
    rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_cubeDomain3D_sin 2, integral_cubeDomain3D_cos 1]
    ring
  | 1 =>
    simp only [abcVel_one]
    rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_cubeDomain3D_sin 0, integral_cubeDomain3D_cos 2]
    ring
  | 2 =>
    simp only [abcVel_two]
    rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_cubeDomain3D_sin 1, integral_cubeDomain3D_cos 0]
    ring

private lemma integral_cubeDomain3D_coord_mul_sin (k : Fin 3) :
    ∫ x in cubeDomain3D, x k * Real.sin (x k) = 8 * Real.pi ^ 3 := by
  match k with
  | 0 =>
    have h1 : (fun x : Vec3 ↦ x 0 * Real.sin (x 0)) =
        fun x ↦ (fun t ↦ t * Real.sin t) (x 0) *
          (fun _ ↦ (1 : ℝ)) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun t ↦ t * Real.sin t) (fun _ ↦ 1) (fun _ ↦ 1),
      intervalIntegral_pi_mul_sin, intervalIntegral_pi_one]
    ring
  | 1 =>
    have h1 : (fun x : Vec3 ↦ x 1 * Real.sin (x 1)) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) *
          (fun t ↦ t * Real.sin t) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun t ↦ t * Real.sin t) (fun _ ↦ 1),
      intervalIntegral_pi_mul_sin, intervalIntegral_pi_one]
    ring
  | 2 =>
    have h1 : (fun x : Vec3 ↦ x 2 * Real.sin (x 2)) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) *
          (fun _ ↦ (1 : ℝ)) (x 1) * (fun t ↦ t * Real.sin t) (x 2) := by
      ext x; ring
    rw [h1, integral_cubeDomain3D_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t * Real.sin t),
      intervalIntegral_pi_mul_sin, intervalIntegral_pi_one]
    ring

private lemma integrable_cross_abcVel (A B C : ℝ) :
    Integrable (fun x ↦ (x - centerOfMass cubeMeasure3D) ⨯₃
      (abcVel A B C x - meanVel cubeMeasure3D (abcVel A B C))) cubeMeasure3D := by
  rw [cubeMeasure3D_eq_restrict]
  have hc : Continuous (fun x ↦ (x - centerOfMass (volume.restrict cubeDomain3D)) ⨯₃
      (abcVel A B C x - meanVel (volume.restrict cubeDomain3D) (abcVel A B C))) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp only [cross_apply, Pi.sub_apply]
    · exact (((continuous_apply 1).sub continuous_const).mul
        ((continuous_apply 2).comp (continuous_abcVel A B C) |>.sub continuous_const)).sub
        (((continuous_apply 2).sub continuous_const).mul
        ((continuous_apply 1).comp (continuous_abcVel A B C) |>.sub continuous_const))
    · exact (((continuous_apply 2).sub continuous_const).mul
        ((continuous_apply 0).comp (continuous_abcVel A B C) |>.sub continuous_const)).sub
        (((continuous_apply 0).sub continuous_const).mul
        ((continuous_apply 2).comp (continuous_abcVel A B C) |>.sub continuous_const))
    · exact (((continuous_apply 0).sub continuous_const).mul
        ((continuous_apply 1).comp (continuous_abcVel A B C) |>.sub continuous_const)).sub
        (((continuous_apply 1).sub continuous_const).mul
        ((continuous_apply 0).comp (continuous_abcVel A B C) |>.sub continuous_const))
  exact hc.continuousOn.integrableOn_compact cubeDomain3D_isCompact

private lemma angularMomentum_abcVel (A B C : ℝ) :
    angularMomentum cubeMeasure3D (abcVel A B C) = (8 * Real.pi ^ 3) • ![C, A, B] := by
  have hint_fn : ∀ g : Vec3 → ℝ, Continuous g → IntegrableOn g cubeDomain3D volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact cubeDomain3D_isCompact
  ext j
  change cubeMeasure3D.real Set.univ *
    ((cubeMeasure3D.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
        (∫ x, (x - centerOfMass cubeMeasure3D) ⨯₃
          (abcVel A B C x - meanVel cubeMeasure3D (abcVel A B C)) ∂cubeMeasure3D)) = _
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
    (integrable_cross_abcVel A B C),
    centerOfMass_cubeMeasure3D, meanVel_abcVel]
  simp only [ContinuousLinearMap.proj_apply, sub_zero]
  rw [mul_inv_cancel_left₀ cubeMeasure3D_real_univ_pos.ne', cubeMeasure3D_eq_restrict]
  match j with
  | 0 =>
    have hdecomp : (fun x : Vec3 ↦ (x ⨯₃ abcVel A B C x) 0) =
        fun x ↦ C * (x 1 * Real.sin (x 1)) +
          (B * x 1 * Real.cos (x 0) - B * x 2 * Real.sin (x 0) - A * x 2 * Real.cos (x 2)) := by
      ext x; simp [cross_apply, abcVel_def]; ring
    have hodd : ∫ x in cubeDomain3D,
        (B * x 1 * Real.cos (x 0) - B * x 2 * Real.sin (x 0) - A * x 2 * Real.cos (x 2)) = 0 := by
      have h1 : ∫ x in cubeDomain3D, B * x 1 * Real.cos (x 0) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 1 fun x ↦ by simp [reflectCoord3D]
      have h2 : ∫ x in cubeDomain3D, B * x 2 * Real.sin (x 0) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 2 fun x ↦ by simp [reflectCoord3D]
      have h3 : ∫ x in cubeDomain3D, A * x 2 * Real.cos (x 2) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 2 fun x ↦ by simp [reflectCoord3D]
      rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)), h1, h2, h3]
      ring
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_cubeDomain3D_coord_mul_sin 1, hodd]
    simp; ring
  | 1 =>
    have hdecomp : (fun x : Vec3 ↦ (x ⨯₃ abcVel A B C x) 1) =
        fun x ↦ A * (x 2 * Real.sin (x 2)) +
          (C * x 2 * Real.cos (x 1) - C * x 0 * Real.sin (x 1) - B * x 0 * Real.cos (x 0)) := by
      ext x; simp [cross_apply, abcVel_def]; ring
    have hodd : ∫ x in cubeDomain3D,
        (C * x 2 * Real.cos (x 1) - C * x 0 * Real.sin (x 1) - B * x 0 * Real.cos (x 0)) = 0 := by
      have h1 : ∫ x in cubeDomain3D, C * x 2 * Real.cos (x 1) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 2 fun x ↦ by simp [reflectCoord3D]
      have h2 : ∫ x in cubeDomain3D, C * x 0 * Real.sin (x 1) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 0 fun x ↦ by simp [reflectCoord3D]
      have h3 : ∫ x in cubeDomain3D, B * x 0 * Real.cos (x 0) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 0 fun x ↦ by simp [reflectCoord3D]
      rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)), h1, h2, h3]
      ring
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_cubeDomain3D_coord_mul_sin 2, hodd]
    simp; ring
  | 2 =>
    have hdecomp : (fun x : Vec3 ↦ (x ⨯₃ abcVel A B C x) 2) =
        fun x ↦ B * (x 0 * Real.sin (x 0)) +
          (A * x 0 * Real.cos (x 2) - A * x 1 * Real.sin (x 2) - C * x 1 * Real.cos (x 1)) := by
      ext x; simp [cross_apply, abcVel_def]; ring
    have hodd : ∫ x in cubeDomain3D,
        (A * x 0 * Real.cos (x 2) - A * x 1 * Real.sin (x 2) - C * x 1 * Real.cos (x 1)) = 0 := by
      have h1 : ∫ x in cubeDomain3D, A * x 0 * Real.cos (x 2) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 0 fun x ↦ by simp [reflectCoord3D]
      have h2 : ∫ x in cubeDomain3D, A * x 1 * Real.sin (x 2) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 1 fun x ↦ by simp [reflectCoord3D]
      have h3 : ∫ x in cubeDomain3D, C * x 1 * Real.cos (x 1) = 0 :=
        integral_cubeDomain3D_eq_zero_of_reflect_neg 1 fun x ↦ by simp [reflectCoord3D]
      rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)), h1, h2, h3]
      ring
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_cubeDomain3D_coord_mul_sin 0, hodd]
    simp; ring

/-- Optimal rigid-body angular velocity for the ABC flow on $U = [-\pi, \pi]^3$
(`eq:abcomega`, lines 967–971):
$\boldsymbol{\omega} = \frac{3}{2\pi^2}(C, A, B)^T$. -/
theorem optimalAngularVel_abcVel (A B C : ℝ) :
    optimalAngularVel cubeMeasure3D (abcVel A B C) =
      ((3 / (2 * Real.pi ^ 2) : ℝ)) • ![C, A, B] := by
  refine (eq_optimalAngularVel_of_inertiaTensor_mulVec_eq
    inertiaTensor_cubeMeasure3D_posDef.isUnit ?_).symm
  rw [inertiaTensor_cubeMeasure3D, angularMomentum_abcVel]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  ext i
  fin_cases i <;> simp [Matrix.smul_mulVec, Matrix.one_mulVec] <;> field_simp <;> ring

/-- Explicit component formula for the deformation velocity $\mathbf{v}_d = \mathbf{v} -
\boldsymbol{\omega} \times \mathbf{x}$ of the ABC flow on $U = [-\pi, \pi]^3$
(lines 973–982). -/
theorem deformationVel_abcVel (A B C : ℝ) (x : Vec3) :
    deformationVel cubeMeasure3D (abcVel A B C) x =
      ![A * Real.sin (x 2) + C * Real.cos (x 1) - (3 / (2 * Real.pi ^ 2)) * (A * x 2 - B * x 1),
        B * Real.sin (x 0) + A * Real.cos (x 2) - (3 / (2 * Real.pi ^ 2)) * (B * x 0 - C * x 2),
        C * Real.sin (x 1) + B * Real.cos (x 0) -
          (3 / (2 * Real.pi ^ 2)) * (C * x 1 - A * x 0)] := by
  rw [deformationVel_apply, meanVel_abcVel, centerOfMass_cubeMeasure3D, optimalAngularVel_abcVel]
  ext i
  fin_cases i <;> simp [abcVel_def, cross_apply] <;> ring

/-! ### 3. Curl, Beltrami Identity, and Non-Proportionality of Deformation Scalars (Fig. 5) -/

private lemma partial_coord_eval (x : Vec3) (j : Fin 3) (s : ℝ) (k : Fin 3) :
    (x + s • (Pi.single j 1 : Vec3)) k = if k = j then x k + s else x k := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hkj
  · subst hkj; ring
  · ring

private lemma velGrad_abcVel_entry (A B C : ℝ) (x : Vec3) (i j : Fin 3) :
    velGrad (abcVel A B C) x i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -C * Real.sin (x 1)
      | 0, 2 => A * Real.cos (x 2)
      | 1, 0 => B * Real.cos (x 0)
      | 1, 1 => 0
      | 1, 2 => -A * Real.sin (x 2)
      | 2, 0 => -B * Real.sin (x 0)
      | 2, 1 => C * Real.cos (x 1)
      | 2, 2 => 0 := by
  rw [velGrad_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ abcVel A B C (x + s • Pi.single j 1) i)
      (fderiv ℝ (fun y ↦ abcVel A B C y i) x (Pi.single j 1)) (0 : ℝ) := by
    have hdiff_i : DifferentiableAt ℝ (fun y ↦ abcVel A B C y i) x :=
      (differentiableAt_pi.mp (differentiable_abcVel A B C x)) i
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (Pi.single j 1 : Vec3))
        (Pi.single j 1) (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j 1)).const_add x).congr_deriv
        (one_smul ℝ _)
    have hfderiv : HasFDerivAt (fun y ↦ abcVel A B C y i)
        (fderiv ℝ (fun y ↦ abcVel A B C y i) x)
        (x + (0 : ℝ) • (Pi.single j 1 : Vec3)) := by
      rw [zero_smul, add_zero]
      exact hdiff_i.hasFDerivAt
    exact hfderiv.comp_hasDerivAt (0 : ℝ) hpath
  refine hline.unique ?_
  match i, j with
  | 0, 0 =>
    simp only [abcVel_zero, partial_coord_eval, Fin.reduceEq, ite_false]
    exact hasDerivAt_const (0 : ℝ) _
  | 0, 1 =>
    simp only [abcVel_zero, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_cos (x 1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 1))).const_mul C).const_add
      (A * Real.sin (x 2))).congr_deriv (by rw [add_zero]; ring)
  | 0, 2 =>
    simp only [abcVel_zero, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_sin (x 2 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 2))).const_mul A).add_const
      (C * Real.cos (x 1))).congr_deriv (by rw [add_zero]; ring)
  | 1, 0 =>
    simp only [abcVel_one, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_sin (x 0 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))).const_mul B).add_const
      (A * Real.cos (x 2))).congr_deriv (by rw [add_zero]; ring)
  | 1, 1 =>
    simp only [abcVel_one, partial_coord_eval, Fin.reduceEq, ite_false]
    exact hasDerivAt_const (0 : ℝ) _
  | 1, 2 =>
    simp only [abcVel_one, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_cos (x 2 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 2))).const_mul A).const_add
      (B * Real.sin (x 0))).congr_deriv (by rw [add_zero]; ring)
  | 2, 0 =>
    simp only [abcVel_two, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_cos (x 0 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))).const_mul B).const_add
      (C * Real.sin (x 1))).congr_deriv (by rw [add_zero]; ring)
  | 2, 1 =>
    simp only [abcVel_two, partial_coord_eval, Fin.reduceEq, ite_false, ite_true]
    exact ((((Real.hasDerivAt_sin (x 1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (x 1))).const_mul C).add_const
      (B * Real.cos (x 0))).congr_deriv (by rw [add_zero]; ring)
  | 2, 2 =>
    simp only [abcVel_two, partial_coord_eval, Fin.reduceEq, ite_false]
    exact hasDerivAt_const (0 : ℝ) _

/-- Beltrami property of the ABC flow: $\nabla \times \mathbf{v} = \mathbf{v}$
(`line 991`). -/
theorem vecCurl_abcVel (A B C : ℝ) (x : Vec3) :
    vecCurl (abcVel A B C) x = abcVel A B C x := by
  ext i
  match i with
  | 0 =>
    rw [vecCurl_zero, velGrad_abcVel_entry, velGrad_abcVel_entry, abcVel_zero]
    ring
  | 1 =>
    rw [vecCurl_one, velGrad_abcVel_entry, velGrad_abcVel_entry, abcVel_one]
    ring
  | 2 =>
    rw [vecCurl_two, velGrad_abcVel_entry, velGrad_abcVel_entry, abcVel_two]
    ring

/-- Vorticity of the ABC deformation velocity:
$\nabla \times \mathbf{v}_d = \mathbf{v} - 2\boldsymbol{\omega}$ (`line 995`). -/
theorem vecCurl_deformationVel_abcVel (A B C : ℝ) (x : Vec3) :
    vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) x =
      abcVel A B C x - (2 : ℝ) • optimalAngularVel cubeMeasure3D (abcVel A B C) := by
  rw [vecCurl_deformationVel cubeMeasure3D (differentiable_abcVel A B C x), vecCurl_abcVel]

/-- For the ABC flow, pointwise enstrophy equals twice pointwise kinetic energy:
$\mathcal{E}(\mathbf{x}) = 2 E(\mathbf{x})$ (`line 992`). -/
theorem enstrophy_abcVel (A B C : ℝ) (x : Vec3) :
    enstrophy (abcVel A B C) x = 2 * kineticEnergy (abcVel A B C) x := by
  simp only [enstrophy_apply, kineticEnergy_apply, vecCurl_abcVel]
  ring

/-- For the ABC flow, pointwise squared helicity equals four times the square of pointwise
kinetic energy: $H(\mathbf{x}) = 4 E(\mathbf{x})^2$. -/
theorem helicity_abcVel (A B C : ℝ) (x : Vec3) :
    helicity (abcVel A B C) x = 4 * kineticEnergy (abcVel A B C) x ^ 2 := by
  simp only [helicity_apply, kineticEnergy_apply, vecCurl_abcVel]
  ring

private lemma abc_param_bounds :
    let A := Real.sqrt 3
    let B := Real.sqrt 2
    let α : ℝ := 3 / (2 * Real.pi ^ 2)
    (0.151 : ℝ) < α ∧ α < (0.153 : ℝ) ∧ (2.44 : ℝ) < A * B ∧ A * B < (2.45 : ℝ) := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hA_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hB_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hAB_pos : 0 < Real.sqrt 3 * Real.sqrt 2 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  have hAB_sq : (Real.sqrt 3 * Real.sqrt 2) ^ 2 = 6 := by
    calc (Real.sqrt 3 * Real.sqrt 2) ^ 2 = Real.sqrt 3 ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 3 * 2 := by rw [hA_sq, hB_sq]
      _ = 6 := by norm_num
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- For the chaotic benchmark parameters $A = \sqrt{3}$, $B = \sqrt{2}$, $C = 1$ (Figure 5,
lines 986–998), the deformation kinetic energy $E_d$ is proportional to neither the deformation
enstrophy $\mathcal{E}_d$ nor the deformation helicity $H_d$. -/
theorem deformationKineticEnergy_not_prop_enstrophy_helicity :
    let A := Real.sqrt 3
    let B := Real.sqrt 2
    let C := (1 : ℝ)
    (¬∃ c : ℝ, ∀ x : Vec3,
      deformationEnstrophy cubeMeasure3D (abcVel A B C) x =
        c * deformationKineticEnergy cubeMeasure3D (abcVel A B C) x) ∧
    (¬∃ c : ℝ, ∀ x : Vec3,
      deformationHelicity cubeMeasure3D (abcVel A B C) x =
        c * deformationKineticEnergy cubeMeasure3D (abcVel A B C) x) := by
  dsimp only
  let A := Real.sqrt 3
  let B := Real.sqrt 2
  let C := (1 : ℝ)
  let α : ℝ := 3 / (2 * Real.pi ^ 2)
  let p : Vec3 := ![Real.pi, 0, 0]
  obtain ⟨hα_gt, hα_lt, hAB_gt, hAB_lt⟩ := abc_param_bounds
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := by linarith
  have hA_sq : A ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hB_sq : B ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hVd0 : deformationVel cubeMeasure3D (abcVel A B C) 0 = ![C, A, B] := by
    rw [deformationVel_abcVel]
    ext i
    fin_cases i <;> simp
  have hEd0 : deformationKineticEnergy cubeMeasure3D (abcVel A B C) 0 = 3 := by
    rw [deformationKineticEnergy_apply, hVd0]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    dsimp [C]
    nlinarith only [hA_sq, hB_sq]
  have hCurl0 : vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) 0 =
      ![1 - 2 * α, A * (1 - 2 * α), B * (1 - 2 * α)] := by
    rw [vecCurl_deformationVel_abcVel, optimalAngularVel_abcVel]
    ext i
    fin_cases i <;> simp [abcVel_def, α, C] <;> ring
  have hEnd0 : deformationEnstrophy cubeMeasure3D (abcVel A B C) 0 =
      6 * (1 - 2 * α) ^ 2 := by
    rw [deformationEnstrophy_apply, hCurl0]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    nlinarith only [hA_sq, hB_sq]
  have hHd0 : deformationHelicity cubeMeasure3D (abcVel A B C) 0 =
      36 * (1 - 2 * α) ^ 2 := by
    rw [deformationHelicity_apply, hCurl0, hVd0]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have hdot :
        C * (1 - 2 * α) + A * (A * (1 - 2 * α)) + B * (B * (1 - 2 * α)) =
          6 * (1 - 2 * α) := by
      calc
        C * (1 - 2 * α) + A * (A * (1 - 2 * α)) + B * (B * (1 - 2 * α))
          = (1 + A ^ 2 + B ^ 2) * (1 - 2 * α) := by dsimp [C]; ring
        _ = 6 * (1 - 2 * α) := by rw [hA_sq, hB_sq]; ring
    rw [hdot]
    ring
  have hVdp : deformationVel cubeMeasure3D (abcVel A B C) p =
      ![1, A - B * (3 / (2 * Real.pi)), -B + A * (3 / (2 * Real.pi))] := by
    rw [deformationVel_abcVel]
    ext i
    fin_cases i <;> simp [p, C] <;> field_simp
  have hCurlp : vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) p =
      ![1 - 2 * α, A * (1 - 2 * α), -B * (1 + 2 * α)] := by
    rw [vecCurl_deformationVel_abcVel, optimalAngularVel_abcVel]
    ext i
    fin_cases i <;> simp [p, abcVel_def, α, C] <;> ring
  have hEdp_eq : deformationKineticEnergy cubeMeasure3D (abcVel A B C) p =
      (1 / 2 : ℝ) * (6 - 6 * (A * B) / Real.pi + 45 / (4 * Real.pi ^ 2)) := by
    rw [deformationKineticEnergy_apply, hVdp]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have hring :
        1 * 1 + (A - B * (3 / (2 * Real.pi))) * (A - B * (3 / (2 * Real.pi))) +
          (-B + A * (3 / (2 * Real.pi))) * (-B + A * (3 / (2 * Real.pi))) =
        (1 + A ^ 2 + B ^ 2) - 6 * (A * B) / Real.pi + 9 * (A ^ 2 + B ^ 2) / (4 * Real.pi ^ 2) := by
      field_simp
      ring
    rw [hring, hA_sq, hB_sq]
    ring
  have hEndp_eq : deformationEnstrophy cubeMeasure3D (abcVel A B C) p =
      4 * (1 - 2 * α) ^ 2 + 2 * (1 + 2 * α) ^ 2 := by
    rw [deformationEnstrophy_apply, hCurlp]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have hring :
        (1 - 2 * α) * (1 - 2 * α) + (A * (1 - 2 * α)) * (A * (1 - 2 * α)) +
          (-B * (1 + 2 * α)) * (-B * (1 + 2 * α)) =
        (1 + A ^ 2) * (1 - 2 * α) ^ 2 + B ^ 2 * (1 + 2 * α) ^ 2 := by
      ring
    rw [hring, hA_sq, hB_sq]
    ring
  have hHdp_dot :
      deformationVel cubeMeasure3D (abcVel A B C) p ⬝ᵥ
        vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) p =
      6 - 4 * α - 3 * (A * B) / Real.pi := by
    rw [hVdp, hCurlp]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have hring :
        1 * (1 - 2 * α) + (A - B * (3 / (2 * Real.pi))) * (A * (1 - 2 * α)) +
          (-B + A * (3 / (2 * Real.pi))) * (-B * (1 + 2 * α)) =
        (1 + A ^ 2) * (1 - 2 * α) + B ^ 2 * (1 + 2 * α) - 3 * (A * B) / Real.pi := by
      field_simp
      ring
    rw [hring, hA_sq, hB_sq]
    ring
  have hEdp_lt : deformationKineticEnergy cubeMeasure3D (abcVel A B C) p < 1.3 := by
    rw [hEdp_eq]
    have hterm1 : (4.64 : ℝ) < 6 * (A * B) / Real.pi := by
      rw [lt_div_iff₀ (by linarith only [hpi_gt])]
      nlinarith only [hAB_gt, hpi_lt]
    have hterm2 : 45 / (4 * Real.pi ^ 2) < (1.15 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hpi_gt]
    linarith only [hterm1, hterm2]
  have hEdp_nonneg : 0 ≤ deformationKineticEnergy cubeMeasure3D (abcVel A B C) p := by
    rw [deformationKineticEnergy_apply]
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 := sq_nonneg (deformationVel cubeMeasure3D (abcVel A B C) p 0)
    have h1 := sq_nonneg (deformationVel cubeMeasure3D (abcVel A B C) p 1)
    have h2 := sq_nonneg (deformationVel cubeMeasure3D (abcVel A B C) p 2)
    nlinarith only [h0, h1, h2]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hc0 := hc 0
    rw [hEnd0, hEd0] at hc0
    have hc_eq : c = 2 * (1 - 2 * α) ^ 2 := by linarith only [hc0]
    have hc_lt : c < 1 := by
      rw [hc_eq]
      nlinarith only [hα_gt, hα_lt]
    have hEndp_gt : (4.8 : ℝ) < deformationEnstrophy cubeMeasure3D (abcVel A B C) p := by
      rw [hEndp_eq]
      nlinarith only [hα_gt, hα_lt]
    have hcp := hc p
    have hcp_le : c * deformationKineticEnergy cubeMeasure3D (abcVel A B C) p ≤ 1.3 := by
      by_cases hc_nonneg : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_left hEdp_lt.le hc_nonneg).trans (by nlinarith only [hc_lt])
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc_nonneg) hEdp_nonneg).trans
          (by norm_num)
    linarith only [hcp, hEndp_gt, hcp_le]
  · rintro ⟨c, hc⟩
    have hc0 := hc 0
    rw [hHd0, hEd0] at hc0
    have hc_eq : c = 12 * (1 - 2 * α) ^ 2 := by linarith only [hc0]
    have hc_lt : c < 5.9 := by
      rw [hc_eq]
      nlinarith only [hα_gt, hα_lt]
    have hdot_gt : (3.04 : ℝ) <
        deformationVel cubeMeasure3D (abcVel A B C) p ⬝ᵥ
          vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) p := by
      rw [hHdp_dot]
      have hterm : 3 * (A * B) / Real.pi < (2.341 : ℝ) := by
        rw [div_lt_iff₀ (by linarith only [hpi_gt])]
        nlinarith only [hAB_lt, hpi_gt]
      linarith only [hterm, hα_lt]
    have hHdp_gt : (9.2 : ℝ) < deformationHelicity cubeMeasure3D (abcVel A B C) p := by
      rw [deformationHelicity_apply]
      have hsq : (3.04 : ℝ) ^ 2 <
          (deformationVel cubeMeasure3D (abcVel A B C) p ⬝ᵥ
            vecCurl (deformationVel cubeMeasure3D (abcVel A B C)) p) ^ 2 := by
        nlinarith only [hdot_gt]
      linarith only [hsq]
    have hcp := hc p
    have hcp_le : c * deformationKineticEnergy cubeMeasure3D (abcVel A B C) p ≤ 5.9 * 1.3 := by
      by_cases hc_nonneg : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_left hEdp_lt.le hc_nonneg).trans (by nlinarith only [hc_lt])
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc_nonneg) hEdp_nonneg).trans
          (by norm_num)
    linarith only [hcp, hHdp_gt, hcp_le]

/-! ### 4. Rotating-Frame Objectivity of $E_d$ vs Time-Dependence of $\hat{E}$ (Fig. 6) -/

/-- Proper orthogonal rotation matrix around the $z$-axis with constant angular velocity
$\omega_r$ (`eq:rotatingFrameABC`, lines 1025–1031). -/
@[expose] noncomputable def rotatingFrameZ (ωr t : ℝ) : Mat3 :=
  !![Real.cos (ωr * t), -Real.sin (ωr * t), 0;
     Real.sin (ωr * t), Real.cos (ωr * t), 0;
     0, 0, 1]

/-- Unfolding lemma for `rotatingFrameZ`. -/
lemma rotatingFrameZ_def (ωr t : ℝ) :
    rotatingFrameZ ωr t =
      !![Real.cos (ωr * t), -Real.sin (ωr * t), 0;
         Real.sin (ωr * t), Real.cos (ωr * t), 0;
         0, 0, 1] := rfl

/-- Time derivative $\dot{\mathbf{Q}}(t)$ of `rotatingFrameZ ωr`. -/
@[expose] noncomputable def rotatingFrameZDeriv (ωr t : ℝ) : Mat3 :=
  !![-ωr * Real.sin (ωr * t), -ωr * Real.cos (ωr * t), 0;
     ωr * Real.cos (ωr * t), -ωr * Real.sin (ωr * t), 0;
     0, 0, 0]

/-- Unfolding lemma for `rotatingFrameZDeriv`. -/
lemma rotatingFrameZDeriv_def (ωr t : ℝ) :
    rotatingFrameZDeriv ωr t =
      !![-ωr * Real.sin (ωr * t), -ωr * Real.cos (ωr * t), 0;
         ωr * Real.cos (ωr * t), -ωr * Real.sin (ωr * t), 0;
         0, 0, 0] := rfl

/-- `rotatingFrameZ ωr t` belongs to $\mathrm{SO}(3)$ for every $\omega_r, t \in \mathbb{R}$. -/
theorem rotatingFrameZ_mem_SO3 (ωr t : ℝ) :
    rotatingFrameZ ωr t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine (Matrix.mem_specialOrthogonalGroup_iff).mpr ⟨?_, ?_⟩
  · refine (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_
    ext i j
    have hcs := Real.cos_sq_add_sin_sq (ωr * t)
    fin_cases i <;> fin_cases j <;>
      simp [rotatingFrameZ_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  · rw [Matrix.det_fin_three]
    have hcs := Real.cos_sq_add_sin_sq (ωr * t)
    simp only [rotatingFrameZ_def, Matrix.of_apply, Matrix.cons_val]
    linarith

/-- Time derivative of `rotatingFrameZ ωr` equals `rotatingFrameZDeriv ωr t`. -/
theorem hasDerivAt_rotatingFrameZ (ωr t : ℝ) :
    HasDerivAt (rotatingFrameZ ωr) (rotatingFrameZDeriv ωr t) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have harg : HasDerivAt (fun s : ℝ ↦ ωr * s) ωr t :=
    ((hasDerivAt_id' t).const_mul ωr).congr_deriv (mul_one ωr)
  match i, j with
  | 0, 0 =>
    change HasDerivAt (fun s ↦ Real.cos (ωr * s)) (-ωr * Real.sin (ωr * t)) t
    exact ((Real.hasDerivAt_cos (ωr * t)).comp t harg).congr_deriv (by ring)
  | 0, 1 =>
    change HasDerivAt (fun s ↦ -Real.sin (ωr * s)) (-ωr * Real.cos (ωr * t)) t
    exact (((Real.hasDerivAt_sin (ωr * t)).comp t harg).neg).congr_deriv (by ring)
  | 0, 2 =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)
  | 1, 0 =>
    change HasDerivAt (fun s ↦ Real.sin (ωr * s)) (ωr * Real.cos (ωr * t)) t
    exact ((Real.hasDerivAt_sin (ωr * t)).comp t harg).congr_deriv (by ring)
  | 1, 1 =>
    change HasDerivAt (fun s ↦ Real.cos (ωr * s)) (-ωr * Real.sin (ωr * t)) t
    exact ((Real.hasDerivAt_cos (ωr * t)).comp t harg).congr_deriv (by ring)
  | 1, 2 =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)
  | 2, 0 =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)
  | 2, 1 =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)
  | 2, 2 =>
    change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t
    exact hasDerivAt_const t (1 : ℝ)

/-- The spin matrix $\dot{\mathbf{Q}}(t)\mathbf{Q}(t)^T$ of `rotatingFrameZ ωr t` equals
$\mathrm{crossProductMatrix}((0, 0, \omega_r)^T)$. -/
theorem crossProductMatrix_axisZ_eq (ωr t : ℝ) :
    TauCeti.crossProductMatrix ℝ ![0, 0, ωr] =
      rotatingFrameZDeriv ωr t * (rotatingFrameZ ωr t)ᵀ := by
  have hcs :
      ωr * Real.cos (ωr * t) * Real.cos (ωr * t) +
        ωr * Real.sin (ωr * t) * Real.sin (ωr * t) = ωr := by
    calc
      ωr * Real.cos (ωr * t) * Real.cos (ωr * t) +
          ωr * Real.sin (ωr * t) * Real.sin (ωr * t)
        = ωr * (Real.cos (ωr * t) ^ 2 + Real.sin (ωr * t) ^ 2) := by ring
      _ = ωr := by rw [Real.cos_sq_add_sin_sq, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, rotatingFrameZ_def, rotatingFrameZDeriv_def,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith [hcs]

/-- Pointwise frame-indifference of the deformation kinetic energy of the ABC flow observed in
the rotating $\mathbf{y}$-frame (`eq:rotatingFrameABC`, `eq:transformed velocity`, lines 1021–1080,
Figure 6 panels (d)–(f)): $\hat{E}_d(\mathbf{y}, t) = E_d(\mathbf{Q}(t)\mathbf{y})$. -/
theorem deformationKineticEnergy_transformedVel_abcVel (A B C ωr t : ℝ) (y : Vec3) :
    deformationKineticEnergy
        (pullbackMeasure (rotatingFrameZ ωr t) 0 cubeMeasure3D)
        (transformedVel (rotatingFrameZ ωr t) (rotatingFrameZDeriv ωr t) 0 0 (abcVel A B C)) y =
      deformationKineticEnergy cubeMeasure3D (abcVel A B C) (rotatingFrameZ ωr t *ᵥ y) := by
  have hx : Integrable (fun x : Vec3 ↦ x) cubeMeasure3D := by
    rw [cubeMeasure3D_eq_restrict]
    exact continuous_id.continuousOn.integrableOn_compact cubeDomain3D_isCompact
  have hobj := deformationKineticEnergy_objective
    (rotatingFrameZ_mem_SO3 ωr t) (crossProductMatrix_axisZ_eq ωr t) 0 0
    cubeMeasure3D_real_univ_pos hx (integrable_abcVel A B C)
    integrable_inertiaIntegrand_cubeMeasure3D (integrable_cross_abcVel A B C)
    inertiaTensor_cubeMeasure3D_posDef.isUnit y
  simpa only [add_zero] using hobj

/-- Explicit time dependence of the transformed kinetic energy
$\hat{E}(\mathbf{y}, t) = \frac{1}{2}|\hat{\mathbf{v}}(\mathbf{y}, t)|^2$ in the rotating
frame with $\omega_r = 5$ and $A = \sqrt{3}$, $B = \sqrt{2}$, $C = 1$: at
$\mathbf{y} = (1, 0, 0)^T$, $\hat{E}(\mathbf{y}, 0) \neq \hat{E}(\mathbf{y}, \pi / 10)$
(Figure 6 panels (b)–(c)). -/
theorem kineticEnergy_transformedVel_abcVel_time_dependent :
    kineticEnergy
        (transformedVel (rotatingFrameZ 5 0) (rotatingFrameZDeriv 5 0) 0 0
          (abcVel (Real.sqrt 3) (Real.sqrt 2) 1)) ![1, 0, 0] ≠
      kineticEnergy
        (transformedVel (rotatingFrameZ 5 (Real.pi / 10))
          (rotatingFrameZDeriv 5 (Real.pi / 10)) 0 0
          (abcVel (Real.sqrt 3) (Real.sqrt 2) 1)) ![1, 0, 0] := by
  let v := abcVel (Real.sqrt 3) (Real.sqrt 2) 1
  let y : Vec3 := ![1, 0, 0]
  have hE0_vec :
      transformedVel (rotatingFrameZ 5 0) (rotatingFrameZDeriv 5 0) 0 0 v y =
        ![1, Real.sqrt 2 * Real.sin 1 + Real.sqrt 3 - 5, Real.sqrt 2 * Real.cos 1] := by
    rw [transformedVel_def]
    ext i
    fin_cases i <;>
      simp [rotatingFrameZ_def, rotatingFrameZDeriv_def, v, y, abcVel_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  have hE1_vec :
      transformedVel (rotatingFrameZ 5 (Real.pi / 10))
          (rotatingFrameZDeriv 5 (Real.pi / 10)) 0 0 v y =
        ![Real.sqrt 3, -(Real.cos 1 + 5), Real.sin 1 + Real.sqrt 2] := by
    have harg : (5 : ℝ) * (Real.pi / 10) = Real.pi / 2 := by ring
    rw [transformedVel_def]
    ext i
    fin_cases i <;>
      simp [rotatingFrameZ_def, rotatingFrameZDeriv_def, v, y, abcVel_def, harg,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  have hE0_val :
      kineticEnergy (transformedVel (rotatingFrameZ 5 0) (rotatingFrameZDeriv 5 0) 0 0 v) y =
        (1 / 2 : ℝ) *
          (1 + (Real.sqrt 2 * Real.sin 1 + Real.sqrt 3 - 5) ^ 2 + 2 * Real.cos 1 ^ 2) := by
    rw [kineticEnergy_apply, hE0_vec]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [h2]
  have hE1_val :
      kineticEnergy
          (transformedVel (rotatingFrameZ 5 (Real.pi / 10))
            (rotatingFrameZDeriv 5 (Real.pi / 10)) 0 0 v) y =
        (1 / 2 : ℝ) *
          ((Real.cos 1 + 5) ^ 2 + 3 + (Real.sin 1 + Real.sqrt 2) ^ 2) := by
    rw [kineticEnergy_apply, hE1_vec]
    simp only [Matrix.cons_val, dotProduct, Fin.sum_univ_three]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [h3]
  have hs2 : Real.sqrt 2 < (1.5 : ℝ) := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs3 : Real.sqrt 3 < (1.8 : ℝ) := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsin_le : Real.sin 1 ≤ 1 := Real.sin_le_one 1
  have hcos_sq_le : Real.cos 1 ^ 2 ≤ 1 := by
    nlinarith only [Real.cos_sq_add_sin_sq 1, sq_nonneg (Real.sin 1)]
  have hcos_gt : (0.5 : ℝ) < Real.cos 1 := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1_lt : (1 : ℝ) < Real.pi / 3 := by linarith
    have hcos_strict : Real.cos (Real.pi / 3) < Real.cos 1 :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ h1_lt
    rw [Real.cos_pi_div_three] at hcos_strict
    linarith
  have hE1_gt :
      (16 : ℝ) <
        kineticEnergy
          (transformedVel (rotatingFrameZ 5 (Real.pi / 10))
            (rotatingFrameZDeriv 5 (Real.pi / 10)) 0 0 v) y := by
    rw [hE1_val]
    nlinarith only [hcos_gt, sq_nonneg (Real.sin 1 + Real.sqrt 2)]
  have hE0_tight :
      kineticEnergy (transformedVel (rotatingFrameZ 5 0) (rotatingFrameZDeriv 5 0) 0 0 v) y <
        16 := by
    rw [hE0_val]
    have hsin_pos : (0.5 : ℝ) < Real.sin 1 := by
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi_lt : Real.pi < (4 : ℝ) := Real.pi_lt_four
      have hsin_strict : Real.sin (Real.pi / 6) < Real.sin 1 :=
        Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)
      rw [Real.sin_pi_div_six] at hsin_strict
      linarith
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmid_lo : 0 < Real.sqrt 2 * Real.sin 1 + Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 2, hs3_pos, hsin_pos]
    have hmid_hi : Real.sqrt 2 * Real.sin 1 + Real.sqrt 3 < 3.3 := by
      nlinarith only [hs2, hs3, hsin_le, Real.sqrt_nonneg 2]
    have hsq_hi : (Real.sqrt 2 * Real.sin 1 + Real.sqrt 3 - 5) ^ 2 < 25 := by
      nlinarith only [hmid_lo, hmid_hi]
    linarith only [hsq_hi, hcos_sq_le]
  linarith only [hE1_gt, hE0_tight]

end Papers.arxiv_2212_06617
