module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v1),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2206_05644.InvariantMeasure

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concrete Two-Dimensional Euclidean Unit-Circle Witness

Non-degenerate intended-domain Euclidean witness for the Surface Augmented Sampler
(`arXiv:2206.05644v1`) on $\mathbb{R}^2$ with the unit-circle constraint $q(x) = \|x\|^2 - 1$,
ambient Lebesgue measure on $\Omega_1 = S^c$, $1$-dimensional Hausdorff measure on $\Omega_2 = S$,
asymmetric label proposal probabilities, and strictly positive Gaussian proposals.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2206_05644.sasKernel_euclidean_witness`: non-degenerate witness verifying
  $\sigma$-finiteness of $\mu_2$, $0 < Z$, probability normalization of $\rho$, and
  $\rho$-reversibility and $\rho$-invariance of the Surface Augmented Sampler Markov kernel.

## Source correspondence

* `arXiv:2206.05644v1`, Section 2 (Equation (2.1)) and Section 5 (Verifying the Invariant Measure,
  Equations (5.1)–(5.3) and (5.12)–(5.13)).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory InnerProductSpace Matrix

namespace Papers.arxiv_2206_05644

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def unitCircleConstraint : Euc2 → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 ![‖x‖ ^ 2 - 1]

private lemma mem_onConstraintSet_unitCircle_iff (x : Euc2) :
    x ∈ onConstraintSet unitCircleConstraint ↔ x ∈ Metric.sphere (0 : Euc2) 1 := by
  rw [mem_onConstraintSet_iff, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hx
    have h0 : (unitCircleConstraint x).ofLp 0 = 0 := by rw [hx]; rfl
    simp only [unitCircleConstraint, Matrix.cons_val_zero] at h0
    nlinarith [norm_nonneg x]
  · intro hx
    ext i
    fin_cases i
    simp [unitCircleConstraint, hx]

private noncomputable def circleParam (θ : ℝ) : Euc2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma circleParam_image_eq_sphere :
    circleParam '' Set.Icc 0 (2 * Real.pi) = Metric.sphere (0 : Euc2) 1 := by
  ext x
  simp only [Set.mem_image, Set.mem_Icc, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨θ, _, rfl⟩
    have hsq : ‖circleParam θ‖ ^ 2 = 1 := by
      simp [circleParam, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (circleParam θ)]
  · intro hx
    have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by
      have : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
    have ha_le : x.ofLp 0 ≤ 1 := by nlinarith [sq_nonneg (x.ofLp 1)]
    have ha_ge : -1 ≤ x.ofLp 0 := by nlinarith [sq_nonneg (x.ofLp 1)]
    set φ := Real.arccos (x.ofLp 0)
    have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg (x.ofLp 0)
    have hφ_le_pi : φ ≤ Real.pi := Real.arccos_le_pi (x.ofLp 0)
    have hcos_φ : Real.cos φ = x.ofLp 0 := Real.cos_arccos ha_ge ha_le
    have hsin_φ : Real.sin φ = Real.sqrt (1 - (x.ofLp 0) ^ 2) := Real.sin_arccos (x.ofLp 0)
    have hsin_sq : Real.sin φ ^ 2 = (x.ofLp 1) ^ 2 := by
      rw [hsin_φ, Real.sq_sqrt (by nlinarith [sq_nonneg (x.ofLp 1)])]
      linarith
    have hsin_nn : 0 ≤ Real.sin φ := by rw [hsin_φ]; exact Real.sqrt_nonneg _
    rcases le_total 0 (x.ofLp 1) with hb | hb
    · refine ⟨φ, ⟨hφ_nonneg, hφ_le_pi.trans (by linarith [Real.pi_pos])⟩, ?_⟩
      have hsin_eq : Real.sin φ = x.ofLp 1 := by nlinarith
      ext i; fin_cases i <;> simp [circleParam, hcos_φ, hsin_eq]
    · refine ⟨2 * Real.pi - φ, ⟨by linarith [hφ_le_pi, Real.pi_pos], by linarith [hφ_nonneg]⟩, ?_⟩
      have hsin_eq : Real.sin φ = -x.ofLp 1 := by nlinarith
      ext i; fin_cases i
      · simp [circleParam, Real.cos_two_pi_sub, hcos_φ]
      · simp [circleParam, Real.sin_two_pi_sub, hsin_eq]

private lemma lipschitzWith_circleParam : LipschitzWith 1 circleParam := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  have h_sq : ‖circleParam θ₁ - circleParam θ₂‖ ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
    have h1 : ‖circleParam θ₁ - circleParam θ₂‖ ^ 2 =
        (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
      simp [circleParam, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h2 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos_id : Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ =
          Real.cos (θ₁ - θ₂) := (Real.cos_sub θ₁ θ₂).symm
      have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
        have hsin2 := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
        have harg : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
        rw [harg] at this
        linarith
      have hcs1 := Real.cos_sq_add_sin_sq θ₁
      have hcs2 := Real.cos_sq_add_sin_sq θ₂
      nlinarith
    have hsin_le : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| :=
      Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
    have hsin_sq_le : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      have hmul := mul_self_le_mul_self (abs_nonneg _) hsin_le
      simpa only [← sq, sq_abs] using hmul
    rw [h1, h2, sq_abs]
    linarith
  nlinarith [norm_nonneg (circleParam θ₁ - circleParam θ₂), abs_nonneg (θ₁ - θ₂)]

private lemma hausdorffMeasure_unitCircle_le :
    MeasureTheory.Measure.hausdorffMeasure 1 (onConstraintSet unitCircleConstraint) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  have h_eq : onConstraintSet unitCircleConstraint = circleParam '' Set.Icc 0 (2 * Real.pi) := by
    rw [circleParam_image_eq_sphere]
    ext x
    exact mem_onConstraintSet_unitCircle_iff x
  rw [h_eq]
  calc
    MeasureTheory.Measure.hausdorffMeasure 1 (circleParam '' Set.Icc 0 (2 * Real.pi))
      ≤ (1 : ℝ≥0) ^ (1 : ℝ) *
          MeasureTheory.Measure.hausdorffMeasure 1 (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        lipschitzWith_circleParam.hausdorffMeasure_image_le (by norm_num) _
    _ = volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
        simp [MeasureTheory.hausdorffMeasure_real]
    _ = ENNReal.ofReal (2 * Real.pi) := by
        rw [Real.volume_Icc, sub_zero]

private lemma jacobianTranspose_unitCircle (x : Euc2) (j : Fin 2) :
    jacobianTranspose unitCircleConstraint x j 0 = 2 * x.ofLp j := by
  let proj : Fin 2 → Euc2 →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj k).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let toE1 : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h_coord : ∀ k : Fin 2,
      HasFDerivAt (fun y : Euc2 ↦ (y.ofLp k) ^ 2) ((2 * x.ofLp k) • proj k) x := by
    intro k
    have hm : HasFDerivAt (fun y : Euc2 ↦ proj k y * proj k y)
        (proj k x • proj k + proj k x • proj k) x :=
      (proj k).hasFDerivAt.mul (proj k).hasFDerivAt
    have hfn : (fun y : Euc2 ↦ (y.ofLp k) ^ 2) = fun y ↦ proj k y * proj k y := by
      ext y; simp [proj, pow_two]
    have hder : proj k x • proj k + proj k x • proj k = (2 * x.ofLp k) • proj k := by
      ext v; simp [proj]; ring
    rw [hfn, ← hder]
    exact hm
  have h_sq : HasFDerivAt (fun y : Euc2 ↦ ‖y‖ ^ 2 - 1)
      ((2 * x.ofLp 0) • proj 0 + (2 * x.ofLp 1) • proj 1) x := by
    have heq : (fun y : Euc2 ↦ ‖y‖ ^ 2 - 1) =
        fun y ↦ ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) - 1 := by
      ext y
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((h_coord 0).add (h_coord 1)).sub_const 1
  have h_vec : HasFDerivAt unitCircleConstraint
      (toE1.comp (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * x.ofLp 0) • proj 0 + (2 * x.ofLp 1) • proj 1)) x := by
    refine toE1.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    simpa using h_sq
  rw [jacobianTranspose_apply, h_vec.fderiv]
  fin_cases j <;> simp [toE1, proj, EuclideanSpace.single]

private lemma regimeTwoDensity_unitCircle_eq {x : Euc2}
    (hx : x ∈ onConstraintSet unitCircleConstraint) :
    regimeTwoDensity unitCircleConstraint 1 x = 1 / 2 := by
  have hx_norm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using (mem_onConstraintSet_unitCircle_iff x).mp hx
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have hdet : Matrix.det
      ((jacobianTranspose unitCircleConstraint x)ᵀ * jacobianTranspose unitCircleConstraint x) =
      4 := by
    rw [Matrix.det_unique]
    simp only [Fin.default_eq_zero, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [jacobianTranspose_unitCircle, jacobianTranspose_unitCircle]
    linarith
  rw [regimeTwoDensity_apply, hdet, one_mul]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul zero_le_two]
  norm_num

private lemma measurable_regimeOneDensity_unitCircle :
    Measurable (regimeOneDensity unitCircleConstraint 1 1) := by
  have hq : (fun x : Euc2 ↦ ‖unitCircleConstraint x‖ ^ 2) = fun x ↦ (‖x‖ ^ 2 - 1) ^ 2 :=
    funext fun x ↦ by
      simp [unitCircleConstraint, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [regimeOneDensity_def, softDensity_def, softPotential_def, hq]
  refine measurable_const.mul (Real.measurable_exp.comp ?_)
  exact ((((continuous_norm.pow 2).sub
    (continuous_const : Continuous fun _ : Euc2 ↦ (1 : ℝ))).pow 2).measurable.neg.div_const _)

private lemma integrable_regimeOneDensity_unitCircle :
    Integrable (regimeOneDensity unitCircleConstraint 1 1) (volume : Measure Euc2) := by
  have h_meas := measurable_regimeOneDensity_unitCircle
  let domFn : (Fin 2 → ℝ) → ℝ :=
    fun u ↦ Real.exp 1 * ∏ i : Fin 2, Real.exp (-(1 / 2 : ℝ) * u i ^ 2)
  have h_dom_pi : Integrable domFn (volume : Measure (Fin 2 → ℝ)) :=
    (Integrable.fintype_prod fun _ : Fin 2 ↦
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp 1)
  have h_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h_dom_euc : Integrable (fun x : Euc2 ↦ domFn x.ofLp) (volume : Measure Euc2) :=
    (h_mp.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)).mpr h_dom_pi
  refine h_dom_euc.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by
    rw [regimeOneDensity_apply, softDensity_apply]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _))]
  rw [regimeOneDensity_apply, softDensity_apply, softPotential_apply, one_mul]
  have hq_norm : ‖unitCircleConstraint x‖ ^ 2 = (‖x‖ ^ 2 - 1) ^ 2 := by
    simp [unitCircleConstraint, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hx_norm : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h_alg : -((‖x‖ ^ 2 - 1) ^ 2) / (2 * 1 ^ 2) ≤
      1 + (-(1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + -(1 / 2 : ℝ) * (x.ofLp 1) ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ ^ 2 - 3 / 2)]
  calc
    Real.exp (-‖unitCircleConstraint x‖ ^ 2 / (2 * 1 ^ 2))
      ≤ Real.exp (1 + (-(1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + -(1 / 2 : ℝ) * (x.ofLp 1) ^ 2)) :=
        Real.exp_le_exp.mpr (by rw [hq_norm]; exact h_alg)
    _ = domFn x.ofLp := by
        simp only [domFn, Fin.prod_univ_two, Real.exp_add]

private lemma gaussian2D_integral_eq_one (x : Euc2) :
    ∫ y : Euc2, (2 * Real.pi)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / 2) ∂(volume : Measure Euc2) = 1 := by
  have h_trans :
      (∫ y : Euc2, (2 * Real.pi)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / 2) ∂(volume : Measure Euc2)) =
      ∫ y : Euc2, (2 * Real.pi)⁻¹ * Real.exp (-‖y‖ ^ 2 / 2) ∂(volume : Measure Euc2) :=
    integral_sub_right_eq_self (fun y : Euc2 ↦ (2 * Real.pi)⁻¹ * Real.exp (-‖y‖ ^ 2 / 2)) x
  rw [h_trans, integral_const_mul]
  let g1 : (Fin 2 → ℝ) → ℝ := fun u ↦ ∏ i : Fin 2, Real.exp (-(1 / 2 : ℝ) * u i ^ 2)
  have h_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h_eq : (∫ y : Euc2, Real.exp (-‖y‖ ^ 2 / 2)) =
      ∫ u : Fin 2 → ℝ, g1 u := by
    have h_pt : (fun y : Euc2 ↦ Real.exp (-‖y‖ ^ 2 / 2)) =
        fun y ↦ g1 ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y) := by
      ext y
      have hy0 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y) 0 = y.ofLp 0 := rfl
      have hy1 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm y) 1 = y.ofLp 1 := rfl
      simp only [g1, Fin.prod_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, ← Real.exp_add, hy0, hy1]
      congr 1; ring
    rw [h_pt]
    exact h_mp.integral_comp
      (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) g1
  rw [h_eq]
  have h_prod : (∫ u : Fin 2 → ℝ, g1 u) =
      ∏ _ : Fin 2, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    dsimp only [g1]
    convert integral_fintype_prod_eq_prod
      (fun _ : Fin 2 ↦ fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2))
    infer_instance
  rw [h_prod, Fin.prod_univ_two, integral_gaussian (1 / 2)]
  have h_pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h_pi, Real.mul_self_sqrt Real.two_pi_pos.le, inv_mul_cancel₀ Real.two_pi_pos.ne']

/-- Concrete non-degenerate intended-domain Euclidean witness on $E = \mathbb{R}^2$ with the
unit-circle constraint $q(x) = \|x\|^2 - 1$, Lebesgue ambient measure $\mu_1$ on $\Omega_1$,
$1$-dimensional Hausdorff surface measure $\mu_2 = \mathcal{H}^1|_{\Omega_2}$, asymmetric label
proposal probabilities, and strictly positive Gaussian proposals $h_{ij}(x, y) > 0$:
$\mu_2$ is $\sigma$-finite, $Z > 0$, the augmented measure $\rho$ is a probability measure, and the
Surface Augmented Sampler transition kernel $R$ is $\rho$-reversible and $\rho$-invariant. -/
theorem sasKernel_euclidean_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let q : E → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![‖x‖ ^ 2 - 1]
    let Ω₁ := offConstraintSet q
    let Ω₂ := onConstraintSet q
    let μ₁ := (volume : Measure E)
    let μ₂ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure E).restrict Ω₂
    let f₁ := regimeOneDensity q 1 1
    let f₂ := regimeTwoDensity q 1
    let Z := augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂
    ∃ (L : LabelProbs) (h : Fin 2 → Fin 2 → E → E → ℝ),
      L.lam11 ≠ L.lam12 ∧
      L.lam21 ≠ L.lam22 ∧
      (∀ i j x y, 0 < h i j x y) ∧
      (∀ i j, Measurable (Function.uncurry (h i j))) ∧
      (∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
        ∫⁻ y in regimeSet Ω₁ Ω₂ j,
          mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1) ∧
      ∃ (_ : SFinite μ₂),
        0 < Z ∧
        IsProbabilityMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) ∧
        (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h).IsReversible
          (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) ∧
        (sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h).Invariant
          (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  dsimp only
  let Ω₁ := offConstraintSet unitCircleConstraint
  let Ω₂ := onConstraintSet unitCircleConstraint
  let μ₁ := (volume : Measure Euc2)
  let μ₂ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Euc2).restrict Ω₂
  let f₁ := regimeOneDensity unitCircleConstraint 1 1
  let f₂ := regimeTwoDensity unitCircleConstraint 1
  let L : LabelProbs := {
    lam11 := 1 / 4, lam12 := 3 / 4, lam21 := 1 / 3, lam22 := 2 / 3
    lam11_nonneg := by norm_num, lam12_nonneg := by norm_num
    lam21_nonneg := by norm_num, lam22_nonneg := by norm_num
    row1_sum := by norm_num, row2_sum := by norm_num
  }
  let h : Fin 2 → Fin 2 → Euc2 → Euc2 → ℝ :=
    fun _ _ x y ↦ (2 * Real.pi)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / 2)
  have h_sphere : Ω₂ = Metric.sphere (0 : Euc2) 1 := by
    ext x; exact mem_onConstraintSet_unitCircle_iff x
  have hΩ₂ : MeasurableSet Ω₂ := by
    rw [h_sphere]; exact Metric.isClosed_sphere.measurableSet
  have hΩ₁ : MeasurableSet Ω₁ := by
    dsimp only [Ω₁, Ω₂] at hΩ₂ ⊢
    rw [offConstraintSet_def, ← onConstraintSet_def]; exact hΩ₂.compl
  have h_disj : Disjoint Ω₁ Ω₂ := by
    dsimp only [Ω₁, Ω₂]; rw [offConstraintSet_def, ← onConstraintSet_def]; exact disjoint_compl_left
  have h_union : Ω₁ ∪ Ω₂ = Set.univ := by
    dsimp only [Ω₁, Ω₂]; rw [offConstraintSet_def, ← onConstraintSet_def]; exact compl_union_self _
  have h_fin_μ₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    dsimp only [μ₂, Ω₂]
    rw [Measure.restrict_apply_univ]
    exact hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top
  have h_sfin_μ₂ : SFinite μ₂ := inferInstance
  have hf₁_meas : Measurable f₁ := measurable_regimeOneDensity_unitCircle
  have hf₂_meas : Measurable f₂ := by
    dsimp only [f₂]
    rw [regimeTwoDensity_def]
    refine measurable_const.mul (Measurable.pow_const ?_ _)
    have h0 : Measurable (fun x : Euc2 ↦ jacobianTranspose unitCircleConstraint x 0 0) := by
      simp_rw [jacobianTranspose_unitCircle]
      exact measurable_const.mul
        ((continuous_apply (0 : Fin 2)).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous).measurable
    have h1 : Measurable (fun x : Euc2 ↦ jacobianTranspose unitCircleConstraint x 1 0) := by
      simp_rw [jacobianTranspose_unitCircle]
      exact measurable_const.mul
        ((continuous_apply (1 : Fin 2)).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous).measurable
    have hdet : (fun x : Euc2 ↦ Matrix.det
        ((jacobianTranspose unitCircleConstraint x)ᵀ *
          jacobianTranspose unitCircleConstraint x)) =
        fun x ↦ jacobianTranspose unitCircleConstraint x 0 0 *
          jacobianTranspose unitCircleConstraint x 0 0 +
          jacobianTranspose unitCircleConstraint x 1 0 *
          jacobianTranspose unitCircleConstraint x 1 0 := by
      ext x; rw [Matrix.det_unique]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hdet]
    exact (h0.mul h0).add (h1.mul h1)
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ by
    dsimp only [f₁]; rw [regimeOneDensity_apply, softDensity_apply]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ by
    dsimp only [f₂]; rw [regimeTwoDensity_apply, one_mul]
    refine Real.rpow_nonneg ?_ _
    rw [Matrix.det_unique]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hf₁_int : IntegrableOn f₁ Ω₁ μ₁ := integrable_regimeOneDensity_unitCircle.integrableOn
  have hf₂_int : IntegrableOn f₂ Ω₂ μ₂ := by
    refine Integrable.of_bound hf₂_meas.aestronglyMeasurable (1 / 2) ?_
    filter_upwards [ae_restrict_mem hΩ₂] with x hx
    dsimp only [f₂]; rw [regimeTwoDensity_unitCircle_eq hx, Real.norm_of_nonneg (by norm_num)]
  have hZ_pos : 0 < augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ := by
    rw [augmentedNormalizingConst_def]
    have h2_nn : 0 ≤ ∫ x in Ω₂, f₂ x ∂μ₂ := setIntegral_nonneg_of_ae (ae_of_all _ hf₂_nn)
    have h_ball_sub : Metric.ball (0 : Euc2) (1 / 2) ⊆ Ω₁ := by
      intro x hx
      dsimp only [Ω₁]; rw [mem_offConstraintSet_iff]; intro hqx
      have hx_sph : x ∈ Metric.sphere (0 : Euc2) 1 :=
        (mem_onConstraintSet_unitCircle_iff x).mp ((mem_onConstraintSet_iff _ _).mpr hqx)
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_sphere, dist_zero_right] at hx_sph
      linarith
    have h_ball_pos : 0 < ∫ x in Metric.ball (0 : Euc2) (1 / 2), f₁ x ∂μ₁ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf₁_nn)
        integrable_regimeOneDensity_unitCircle.integrableOn]
      have h_supp : Function.support f₁ = Set.univ := by
        ext x
        simp only [f₁, Function.mem_support, ne_eq, Set.mem_univ, iff_true, regimeOneDensity_apply,
          softDensity_apply, one_mul]
        exact (Real.exp_pos _).ne'
      rw [h_supp, Set.univ_inter]
      exact Metric.measure_ball_pos μ₁ 0 (by norm_num)
    have h1_pos : 0 < ∫ x in Ω₁, f₁ x ∂μ₁ :=
      h_ball_pos.trans_le (setIntegral_mono_set hf₁_int (ae_of_all _ hf₁_nn)
        (Eventually.of_forall h_ball_sub))
    linarith
  have hh_pos : ∀ i j x y, 0 < h i j x y := fun _ _ x y ↦
    mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.exp_pos _)
  have hh_nn : ∀ i j x y, 0 ≤ h i j x y := fun i j x y ↦ (hh_pos i j x y).le
  have hh_meas : ∀ i j, Measurable (Function.uncurry (h i j)) := fun _ _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_snd.sub continuous_fst).norm.pow 2).neg.div_const 2))).measurable
  have h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1 := by
    intro i j x _
    have h_le_h : ∀ y,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ≤ ENNReal.ofReal (h i j x y) := fun y ↦ by
      rw [mhProposalKernelDensity_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      have hacc := mhAccept_le_one (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y
      nlinarith [hh_nn i j x y]
    refine (lintegral_mono h_le_h).trans ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [regimeSet_zero, regimeMeasure_zero]
      have h_int_eq : (∫⁻ y : Euc2, ENNReal.ofReal (h i 0 x y) ∂μ₁) = 1 := by
        have hm := (hh_meas i 0).of_uncurry_left (x := x)
        have h_real := gaussian2D_integral_eq_one x
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ hh_nn i 0 x y)
          hm.aestronglyMeasurable] at h_real
        have h_fin : ∫⁻ y : Euc2, ENNReal.ofReal (h i 0 x y) ∂μ₁ < ⊤ := by
          by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at h_real; norm_num at h_real
        have h_of := congrArg ENNReal.ofReal h_real
        rw [ENNReal.ofReal_toReal h_fin.ne, ENNReal.ofReal_one] at h_of
        exact h_of
      exact (setLIntegral_le_lintegral _ _).trans_eq h_int_eq
    · rw [regimeSet_one, regimeMeasure_one]
      have h_pt : ∀ y, ENNReal.ofReal (h i 1 x y) ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ := fun y ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (-‖y - x‖ ^ 2 / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖y - x‖]
        have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr Real.two_pi_pos.le
        nlinarith
      calc
        ∫⁻ y in Ω₂, ENNReal.ofReal (h i 1 x y) ∂μ₂
          ≤ ∫⁻ _ in Ω₂, ENNReal.ofReal (2 * Real.pi)⁻¹ ∂μ₂ :=
            setLIntegral_mono' hΩ₂ fun y _ ↦ h_pt y
        _ = ENNReal.ofReal (2 * Real.pi)⁻¹ *
              MeasureTheory.Measure.hausdorffMeasure 1 Ω₂ := by
            dsimp only [μ₂]; rw [setLIntegral_const, Measure.restrict_apply hΩ₂, Set.inter_self]
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) :=
            mul_le_mul_right hausdorffMeasure_unitCircle_le _
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
              inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
  refine ⟨L, h, by norm_num [L], by norm_num [L], hh_pos, hh_meas, h_subprob,
    h_sfin_μ₂, hZ_pos, ?_, ?_, ?_⟩
  · exact isProbabilityMeasure_augmentedMeasure hf₁_meas hf₂_meas hf₁_nn hf₂_nn
      hf₁_int hf₂_int hZ_pos
  · exact sasKernel_isReversible L h_disj h_union hΩ₁ μ₁ μ₂ hf₁_meas hf₂_meas
      hf₁_nn hf₂_nn hf₁_int hf₂_int _ hZ_pos hh_meas hh_nn h_subprob
  · exact sasKernel_invariant L h_disj h_union hΩ₁ μ₁ μ₂ hf₁_meas hf₂_meas
      hf₁_nn hf₂_nn hf₁_int hf₂_int _ hZ_pos hh_meas hh_nn h_subprob

end Papers.arxiv_2206_05644
