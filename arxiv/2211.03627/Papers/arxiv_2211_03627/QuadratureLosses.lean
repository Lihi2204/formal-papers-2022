module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.NeuralNetworkDiscretization
public import Papers.arxiv_2211_03627.Quadrature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadrature-Sampled Neural Network Loss Functions and Convergence

Formalization of Section 3.3 (`\label{equation:integral_functional vs losses}`, Algorithms 3–5) of
Carlos Uriarte, David Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method
(D²RM) for solving Partial Differential Equations using Neural Networks* (`arXiv:2211.03627v1`,
`main.tex`, lines 360–436):

1. **Concrete PDE variational bilinear forms**: `dirichletWeakBilin` (`DirichletH10`),
   `dirichletStrongBilin` (`DirichletH2 × UnitIntervalL2`), and `transportStrongBilin`
   (`TransportInflowH1 × UnitSquareL2`), with Nečas–Babuška inf–sup and adjoint nondegeneracy.
2. **Sampled 1D and 2D quadrature loss functionals**: `quadRitzLoss1D`, `quadInnerRitzLoss1D`,
   `quadGenRitzLoss1D`, `quadStrongInnerRitzLoss1D`, `quadSaddleLoss1D`, `quadRitzLoss2D`,
   `quadGenRitzLoss2D`, and `quadInnerRitzLoss2D`, exact integral representations on `C¹`/`C²`
   trial/test functions, explicit `O(h)` Lipschitz error bounds, and convergence on uniform
   interior quadrature grids as `N → ∞`.
3. **Domain-authentic depth-2 `Real.tanh` ANN witnesses**: `witnessANN1D` (`dims = [1, 2, 1]`) and
   `witnessANN2D` (`dims = [2, 2, 1]`) lifting to nonzero elements in all seven function spaces and
   satisfying quadrature loss convergence (`nnDiscretization_nonvacuity_witness`).

## Main declarations

- `dirichletWeakBilin`, `dirichletStrongBilin`, `transportStrongBilin`.
- `quadRitzLoss1D`, `quadInnerRitzLoss1D`, `quadGenRitzLoss1D`, `quadStrongInnerRitzLoss1D`,
  `quadSaddleLoss1D`, `abs_ritzFunctional_sub_quadRitzLoss1D_le_of_lip`,
  `abs_innerRitzFunctional_sub_quadInnerRitzLoss1D_le_of_lip`,
  `tendsto_quadRitzLoss1D_uniform`, `tendsto_quadGenRitzLoss1D_uniform`,
  `tendsto_quadSaddleLoss1D_uniform`.
- `prodToEuclid2`, `quadRitzLoss2D`, `quadGenRitzLoss2D`, `quadInnerRitzLoss2D`,
  `abs_genRitzFunctional_transport_sub_quadGenRitzLoss2D_le_of_lip`,
  `tendsto_quadGenRitzLoss2D_uniform`.
- `witnessANN1D`, `witnessANN2D`, `nnDiscretization_nonvacuity_witness`.

## Source correspondence

- `main.tex`, Section 3.3
  (`\label{equation:integral_functional vs losses}`, lines 360–436).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal RealInnerProductSpace

local instance instIsFiniteMeasureΩ₁QuadLoss : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 4. Section 3.3 Quadrature-Sampled Loss Functions and Non-Vacuity Witnesses -/

section QuadratureLosses

/-! #### 4.1 Concrete PDE Variational Bilinear Forms -/

/-- Weak 1D Dirichlet Poisson bilinear form `b(u, v) = ⟪u, v⟫` on `DirichletH10`. -/
def dirichletWeakBilin : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ := innerSL ℝ
lemma dirichletWeakBilin_def :
    dirichletWeakBilin = (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) := by rfl
@[simp, grind =] lemma dirichletWeakBilin_apply (u v : DirichletH10) :
    dirichletWeakBilin u v = ⟪u, v⟫_ℝ := by rfl
theorem trialToTest_dirichletWeakBilin :
    trialToTest dirichletWeakBilin = ContinuousLinearMap.id ℝ DirichletH10 := by
  ext1 u; exact (eq_trialToTest_of_inner fun _ ↦ rfl).symm
theorem satisfiesInfSupWith_dirichletWeakBilin : dirichletWeakBilin.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun u ↦ ?_⟩; rw [one_mul]
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnorm : ‖(‖u‖)⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    calc ‖u‖ = ⟪u, (‖u‖)⁻¹ • u⟫_ℝ := by
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ |dirichletWeakBilin u ((‖u‖)⁻¹ • u)| := le_abs_self _
      _ ≤ ‖dirichletWeakBilin u‖ * ‖(‖u‖)⁻¹ • u‖ := (dirichletWeakBilin u).le_opNorm _
      _ = ‖dirichletWeakBilin u‖ := by rw [hnorm, mul_one]
theorem isAdjointNondegenerate_dirichletWeakBilin : dirichletWeakBilin.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
  intro v hv; exact inner_self_eq_zero.mp (hv v)

/-- Strong 1D Dirichlet Poisson bilinear form `b(u, v) = ⟪-u'', v⟫_{L²}`. -/
def dirichletStrongBilin : DirichletH2 →L[ℝ] UnitIntervalL2 →L[ℝ] ℝ :=
  (innerSL ℝ).comp negSecondDerivL
lemma dirichletStrongBilin_def : dirichletStrongBilin = (innerSL ℝ).comp negSecondDerivL := by rfl
@[simp, grind =] lemma dirichletStrongBilin_apply (u : DirichletH2) (v : UnitIntervalL2) :
    dirichletStrongBilin u v = ⟪negSecondDerivL u, v⟫_ℝ := by rfl
theorem trialToTest_dirichletStrongBilin : trialToTest dirichletStrongBilin = negSecondDerivL := by
  ext1 u; exact (eq_trialToTest_of_inner fun _ ↦ rfl).symm
theorem satisfiesInfSupWith_dirichletStrongBilin :
    dirichletStrongBilin.SatisfiesInfSupWith (Real.sqrt 17)⁻¹ := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), fun u ↦ ?_⟩
  rw [← norm_trialToTest_eq, trialToTest_dirichletStrongBilin]
  exact inv_sqrt17_mul_norm_le_norm_negSecondDerivL u
theorem isAdjointNondegenerate_dirichletStrongBilin :
    dirichletStrongBilin.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]; intro v hv
  have h := hv (negSecondDerivCLE.symm v)
  rw [dirichletStrongBilin_apply, negSecondDerivL_negSecondDerivCLE_symm] at h
  exact inner_self_eq_zero.mp h

/-- Strong 2D pure convection bilinear form `b(u, v) = ⟪(∂_x + ∂_y) u, v⟫_{L²}`. -/
def transportStrongBilin : TransportInflowH1 →L[ℝ] UnitSquareL2 →L[ℝ] ℝ :=
  (innerSL ℝ).comp TransportInflowH1.advL
lemma transportStrongBilin_def :
    transportStrongBilin = (innerSL ℝ).comp TransportInflowH1.advL := by rfl
@[simp, grind =] lemma transportStrongBilin_apply (u : TransportInflowH1) (v : UnitSquareL2) :
    transportStrongBilin u v = ⟪TransportInflowH1.advL u, v⟫_ℝ := by rfl
theorem trialToTest_transportStrongBilin :
    trialToTest transportStrongBilin = TransportInflowH1.advL := by
  ext1 u; exact (eq_trialToTest_of_inner fun _ ↦ rfl).symm
theorem satisfiesInfSupWith_transportStrongBilin :
    transportStrongBilin.SatisfiesInfSupWith (1 / Real.sqrt 5) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨by positivity, fun u ↦ ?_⟩
  rw [← norm_trialToTest_eq, trialToTest_transportStrongBilin]
  exact TransportInflowH1.one_div_sqrt_five_mul_norm_le_norm_advL u
theorem isAdjointNondegenerate_transportStrongBilin :
    transportStrongBilin.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]; intro v hv
  obtain ⟨u, hu⟩ := TransportInflowH1.surjective_advL v
  have h := hv u; rw [transportStrongBilin_apply, hu] at h; exact inner_self_eq_zero.mp h

/-! #### 4.2 Sampled 1D Quadrature Losses and Convergence -/

/-- Sampled 1D weak-Poisson Ritz loss. -/
def quadRitzLoss1D (f v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * deriv v t ^ 2 - f t * v t) x
/-- Sampled 1D weak-Poisson inner Ritz loss. -/
def quadInnerRitzLoss1D (u v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * deriv v t ^ 2 - deriv u t * deriv v t) x
/-- Sampled 1D strong-Poisson generalized Ritz loss. -/
def quadGenRitzLoss1D (f u : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * (-iteratedDeriv 2 u t) ^ 2 -
    f t * (-iteratedDeriv 2 u t)) x
/-- Sampled 1D strong-Poisson inner Ritz loss. -/
def quadStrongInnerRitzLoss1D (u v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * v t ^ 2 - (-iteratedDeriv 2 u t) * v t) x
/-- Sampled 1D WAN normalized saddle loss guarded when the denominator `≤ 0`. -/
def quadSaddleLoss1D (f u v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  let d := intermediateQuad1D (fun t ↦ deriv v t ^ 2) x
  if d ≤ 0 then 0
  else intermediateQuad1D (fun t ↦ deriv u t * deriv v t - f t * v t) x / Real.sqrt d

lemma quadRitzLoss1D_def (f v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : quadRitzLoss1D f v x =
    intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * deriv v t ^ 2 - f t * v t) x := by rfl
lemma quadInnerRitzLoss1D_def (u v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : quadInnerRitzLoss1D u v x =
    intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * deriv v t ^ 2 - deriv u t * deriv v t) x := by rfl
lemma quadGenRitzLoss1D_def (f u : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) : quadGenRitzLoss1D f u x =
    intermediateQuad1D (fun t ↦ (1 / 2 : ℝ) * (-iteratedDeriv 2 u t) ^ 2 -
      f t * (-iteratedDeriv 2 u t)) x := by rfl
lemma quadSaddleLoss1D_def (f u v : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) :
    quadSaddleLoss1D f u v x = let d := intermediateQuad1D (fun t ↦ deriv v t ^ 2) x
      if d ≤ 0 then 0
      else intermediateQuad1D (fun t ↦ deriv u t * deriv v t - f t * v t) x / Real.sqrt d := by
  rfl

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae h

private lemma intervalIntegrable_mul_of_memLp {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ f t * g t) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hf.integrable_mul hg)

private lemma intervalIntegrable_half_sq_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * f t ^ 2) volume 0 1 := by
  simpa only [sq] using (intervalIntegrable_mul_of_memLp hf hf).const_mul (1 / 2 : ℝ)

private lemma integral_sq_deriv_eq_norm_sq_dirichletH10 {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ‖contDiffOnIccToDirichletH10 v hv hv0 hv1‖ ^ 2 = ∫ t in (0 : ℝ)..1, deriv v t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, DirichletH10.inner_eq_intervalIntegral]
  refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [dirichletH10DerivL_contDiffOnIcc_ae v hv hv0 hv1] with t ht
  rw [dirichletH10DerivL_apply] at ht; rw [ht, sq]

private lemma inner_dirichletH10_contDiffOn_Icc {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ⟪contDiffOnIccToDirichletH10 u hu hu0 hu1,
      contDiffOnIccToDirichletH10 v hv hv0 hv1⟫_ℝ = ∫ t in (0 : ℝ)..1, deriv u t * deriv v t := by
  rw [DirichletH10.inner_eq_intervalIntegral]; refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [dirichletH10DerivL_contDiffOnIcc_ae u hu hu0 hu1,
    dirichletH10DerivL_contDiffOnIcc_ae v hv hv0 hv1] with t ht1 ht2
  simp only [dirichletH10DerivL_apply] at ht1 ht2; rw [ht1, ht2]

private lemma forcing_dirichletH10_contDiffOn_Icc {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f)
      (contDiffOnIccToDirichletH10 v hv hv0 hv1) = ∫ t in (0 : ℝ)..1, f t * v t := by
  rw [dirichletH10Forcing_apply, inner_unitIntervalL2_eq_intervalIntegral]
  refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [(memLp_unitInterval_of_continuousOn hf).coeFn_toLp,
    dirichletH10ValueL_contDiffOnIcc_ae v hv hv0 hv1] with t hft hvt
  rw [dirichletH10ValueL_apply] at hvt; rw [hft, hvt]

/-- Exact integral formula for `ritzFunctional` on `DirichletH10` for `C¹([0, 1])` data. -/
theorem ritzFunctional_dirichletH10_eq_integral {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ritzFunctional (dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH10 v hv hv0 hv1) =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * deriv v t ^ 2 - f t * v t) := by
  rw [ritzFunctional_def, integral_sq_deriv_eq_norm_sq_dirichletH10 hv hv0 hv1,
    forcing_dirichletH10_contDiffOn_Icc hf hv hv0 hv1, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_sub
    (intervalIntegrable_half_sq_of_memLp (memLp_deriv_of_contDiffOn_Icc hv))
    (intervalIntegrable_mul_of_memLp (memLp_unitInterval_of_continuousOn hf)
      (memLp_unitInterval_of_continuousOn hv.continuousOn))).symm

/-- Exact integral formula for `innerRitzFunctional dirichletWeakBilin` on `C¹([0, 1])` data. -/
theorem innerRitzFunctional_dirichletWeakBilin_eq_integral {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    innerRitzFunctional dirichletWeakBilin (contDiffOnIccToDirichletH10 u hu hu0 hu1)
        (contDiffOnIccToDirichletH10 v hv hv0 hv1) =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * deriv v t ^ 2 - deriv u t * deriv v t) := by
  rw [innerRitzFunctional_def, dirichletWeakBilin_apply,
    integral_sq_deriv_eq_norm_sq_dirichletH10 hv hv0 hv1,
    inner_dirichletH10_contDiffOn_Icc hu hu0 hu1 hv hv0 hv1, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_sub
    (intervalIntegrable_half_sq_of_memLp (memLp_deriv_of_contDiffOn_Icc hv))
    (intervalIntegrable_mul_of_memLp (memLp_deriv_of_contDiffOn_Icc hu)
      (memLp_deriv_of_contDiffOn_Icc hv))).symm

/-- Exact integral formula for `genRitzFunctional dirichletStrongBilin` on `C²([0, 1])` data. -/
theorem genRitzFunctional_dirichletStrongBilin_eq_integral {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    genRitzFunctional dirichletStrongBilin
        (innerSL ℝ ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH2 u hu hu0 hu1) =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * (-iteratedDeriv 2 u t) ^ 2 -
        f t * (-iteratedDeriv 2 u t)) := by
  let uH2 := contDiffOnIccToDirichletH2 u hu hu0 hu1
  have hnorm : ‖negSecondDerivL uH2‖ ^ 2 = ∫ t in (0 : ℝ)..1, (-iteratedDeriv 2 u t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitIntervalL2_eq_intervalIntegral]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [negSecondDerivL_contDiffOnIcc_ae u hu hu0 hu1] with t ht; rw [ht, sq]
  have hinner : ⟪(memLp_unitInterval_of_continuousOn hf).toLp f, negSecondDerivL uH2⟫_ℝ =
      ∫ t in (0 : ℝ)..1, f t * (-iteratedDeriv 2 u t) := by
    rw [inner_unitIntervalL2_eq_intervalIntegral]; refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [(memLp_unitInterval_of_continuousOn hf).coeFn_toLp,
      negSecondDerivL_contDiffOnIcc_ae u hu hu0 hu1] with t hft hut; rw [hft, hut]
  have hneg2 : MemLp (fun t ↦ -iteratedDeriv 2 u t) 2 (volume.restrict (Ioo 0 1)) :=
    (memLp_iteratedDeriv2_of_contDiffOn_Icc hu).neg
  rw [genRitzFunctional_apply, trialToTest_dirichletStrongBilin, innerSL_apply_apply,
    hnorm, hinner, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_sub (intervalIntegrable_half_sq_of_memLp hneg2)
    (intervalIntegrable_mul_of_memLp (memLp_unitInterval_of_continuousOn hf) hneg2)).symm

/-- Explicit `O(h)` Lipschitz error bound between `ritzFunctional` and `quadRitzLoss1D`. -/
theorem abs_ritzFunctional_sub_quadRitzLoss1D_le_of_lip {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Ioo (0 : ℝ) 1) {L h : ℝ}
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * deriv v s ^ 2 - f s * v s) -
        ((1 / 2 : ℝ) * deriv v t ^ 2 - f t * v t)| ≤ L * |s - t|)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |ritzFunctional (dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH10 v hv hv0 hv1) - quadRitzLoss1D f v x| ≤ L * h := by
  rw [ritzFunctional_dirichletH10_eq_integral hf hv hv0 hv1, quadRitzLoss1D_def]
  exact abs_integral_sub_intermediateQuad1D_le_of_lip hx_mono hx_mem hL hx_bound

/-- Explicit `O(h)` Lipschitz error bound for `quadInnerRitzLoss1D`. -/
theorem abs_innerRitzFunctional_sub_quadInnerRitzLoss1D_le_of_lip {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    {N : ℕ} [NeZero N] {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin N, x i ∈ Ioo (0 : ℝ) 1) {L h : ℝ}
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * deriv v s ^ 2 - deriv u s * deriv v s) -
        ((1 / 2 : ℝ) * deriv v t ^ 2 - deriv u t * deriv v t)| ≤ L * |s - t|)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |innerRitzFunctional dirichletWeakBilin (contDiffOnIccToDirichletH10 u hu hu0 hu1)
        (contDiffOnIccToDirichletH10 v hv hv0 hv1) - quadInnerRitzLoss1D u v x| ≤ L * h := by
  rw [innerRitzFunctional_dirichletWeakBilin_eq_integral hu hu0 hu1 hv hv0 hv1,
    quadInnerRitzLoss1D_def]
  exact abs_integral_sub_intermediateQuad1D_le_of_lip hx_mono hx_mem hL hx_bound

/-- Convergence of `quadRitzLoss1D f v (uniformInteriorNodes N)` to `ritzFunctional` as `N → ∞`. -/
theorem tendsto_quadRitzLoss1D_uniform {f v : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    Tendsto (fun N : ℕ ↦ quadRitzLoss1D f v (uniformInteriorNodes N)) atTop
      (nhds (ritzFunctional (dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH10 v hv.contDiffOn hv0 hv1))) := by
  rw [ritzFunctional_dirichletH10_eq_integral hf hv.contDiffOn hv0 hv1]
  exact tendsto_intermediateQuad1D_uniform_of_continuousOn
    ((continuousOn_const.mul ((hv.continuous_deriv le_rfl).continuousOn.pow 2)).sub
      (hf.mul hv.continuous.continuousOn))

/-- Convergence of `quadGenRitzLoss1D f u (uniformInteriorNodes N)` to `genRitzFunctional
dirichletStrongBilin` as `N → ∞`. -/
theorem tendsto_quadGenRitzLoss1D_uniform {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    Tendsto (fun N : ℕ ↦ quadGenRitzLoss1D f u (uniformInteriorNodes N)) atTop
      (nhds (genRitzFunctional dirichletStrongBilin
        (innerSL ℝ ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH2 u hu.contDiffOn hu0 hu1))) := by
  rw [genRitzFunctional_dirichletStrongBilin_eq_integral hf hu.contDiffOn hu0 hu1]
  have hu2 : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 le_rfl
  exact tendsto_intermediateQuad1D_uniform_of_continuousOn
    ((continuousOn_const.mul (hu2.continuousOn.neg.pow 2)).sub (hf.mul hu2.continuousOn.neg))

/-- Convergence of `quadSaddleLoss1D f u v (uniformInteriorNodes N)` to `wanNormalizedJ` on
`DirichletH10` as `N → ∞` whenever `v ≠ 0` in `DirichletH10`. -/
theorem tendsto_quadSaddleLoss1D_uniform {f u v : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hv_ne : contDiffOnIccToDirichletH10 v hv.contDiffOn hv0 hv1 ≠ 0) :
    Tendsto (fun N : ℕ ↦ quadSaddleLoss1D f u v (uniformInteriorNodes N)) atTop
      (nhds (wanNormalizedJ dirichletWeakBilin
        (dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f))
        (contDiffOnIccToDirichletH10 u hu.contDiffOn hu0 hu1)
        (contDiffOnIccToDirichletH10 v hv.contDiffOn hv0 hv1))) := by
  let uH := contDiffOnIccToDirichletH10 u hu.contDiffOn hu0 hu1
  let vH := contDiffOnIccToDirichletH10 v hv.contDiffOn hv0 hv1
  let l := dirichletH10Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f)
  have hnorm_pos : 0 < ‖vH‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hnum_int : (dirichletWeakBilin uH - l) vH =
      ∫ t in (0 : ℝ)..1, (deriv u t * deriv v t - f t * v t) := by
    rw [sub_apply, dirichletWeakBilin_apply,
      inner_dirichletH10_contDiffOn_Icc hu.contDiffOn hu0 hu1 hv.contDiffOn hv0 hv1,
      forcing_dirichletH10_contDiffOn_Icc hf hv.contDiffOn hv0 hv1]
    exact (intervalIntegral.integral_sub
      (intervalIntegrable_mul_of_memLp (memLp_deriv_of_contDiffOn_Icc hu.contDiffOn)
        (memLp_deriv_of_contDiffOn_Icc hv.contDiffOn))
      (intervalIntegrable_mul_of_memLp (memLp_unitInterval_of_continuousOn hf)
        (memLp_unitInterval_of_continuousOn hv.continuous.continuousOn))).symm
  have hden_lim : Tendsto (fun N : ℕ ↦
      intermediateQuad1D (fun t ↦ deriv v t ^ 2) (uniformInteriorNodes N))
      atTop (nhds (‖vH‖ ^ 2)) :=
    (integral_sq_deriv_eq_norm_sq_dirichletH10 hv.contDiffOn hv0 hv1).symm ▸
      tendsto_intermediateQuad1D_uniform_of_continuousOn
        ((hv.continuous_deriv le_rfl).continuousOn.pow 2)
  have hnum_lim : Tendsto (fun N : ℕ ↦
      intermediateQuad1D (fun t ↦ deriv u t * deriv v t - f t * v t) (uniformInteriorNodes N))
      atTop (nhds ((dirichletWeakBilin uH - l) vH)) :=
    hnum_int.symm ▸ tendsto_intermediateQuad1D_uniform_of_continuousOn
      (((hu.continuous_deriv le_rfl).continuousOn.mul
        (hv.continuous_deriv le_rfl).continuousOn).sub (hf.mul hv.continuous.continuousOn))
  have hdiv_lim := hnum_lim.div (by simpa [Real.sqrt_sq (norm_nonneg vH)] using hden_lim.sqrt)
    (norm_pos_iff.mpr hv_ne).ne'
  rw [wanNormalizedJ_of_ne_zero dirichletWeakBilin l uH hv_ne, map_smul, smul_eq_mul,
    inv_mul_eq_div]
  refine hdiv_lim.congr' ?_
  filter_upwards [hden_lim.eventually (eventually_gt_nhds hnorm_pos)] with N hN
  rw [quadSaddleLoss1D_def]; exact (ite_eq_right (not_le.mpr hN)).symm

/-! #### 4.3 Sampled 2D Quadrature Losses and Convergence -/

/-- Canonical embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)` matching `TwoDimTransportSpace`. -/
def prodToEuclid2 (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q.1, q.2]
@[simp, grind =] lemma prodToEuclid2_apply_zero (q : ℝ × ℝ) : prodToEuclid2 q 0 = q.1 := by rfl
@[simp, grind =] lemma prodToEuclid2_apply_one (q : ℝ × ℝ) : prodToEuclid2 q 1 = q.2 := by rfl

lemma contDiff_prodToEuclid2 {k : WithTop ℕ∞} : ContDiff ℝ k prodToEuclid2 := by
  have hfun : prodToEuclid2 = fun q : ℝ × ℝ ↦
      q.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        q.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext q i; fin_cases i <;> simp
  rw [hfun]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma setIntegral_unitSquare_eq_prod (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p in (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))), g p =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g (prodToEuclid2 q) := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : ∀ q, e q = prodToEuclid2 q := fun q ↦ by ext i; fin_cases i <;> rfl
  have hmp : MeasurePreserving e volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by ext q; simp [he, mem_unitSquare_iff]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding g UnitSquare, hpre]; simp_rw [he]

/-- Sampled 2D Ritz loss on `(0, 1) × (0, 1)`. -/
def quadRitzLoss2D (f v : ℝ × ℝ → ℝ) {Nx Ny : ℕ} (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) : ℝ :=
  intermediateQuad2D (fun p ↦ (1 / 2 : ℝ) * v p ^ 2 - f p * v p) x y
/-- Sampled 2D strong-convection generalized Ritz loss. -/
def quadGenRitzLoss2D (f u : EuclideanSpace ℝ (Fin 2) → ℝ) {Nx Ny : ℕ}
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) : ℝ :=
  quadRitzLoss2D (fun p ↦ f (prodToEuclid2 p)) (fun p ↦ lineDeriv ℝ u (prodToEuclid2 p) advDir) x y
/-- Sampled 2D strong-convection inner Ritz loss. -/
def quadInnerRitzLoss2D (u v : EuclideanSpace ℝ (Fin 2) → ℝ) {Nx Ny : ℕ}
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) : ℝ :=
  quadRitzLoss2D (fun p ↦ lineDeriv ℝ u (prodToEuclid2 p) advDir) (fun p ↦ v (prodToEuclid2 p)) x y

lemma quadRitzLoss2D_def (f v : ℝ × ℝ → ℝ) {Nx Ny : ℕ} (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    quadRitzLoss2D f v x y =
      intermediateQuad2D (fun p ↦ (1 / 2 : ℝ) * v p ^ 2 - f p * v p) x y := by rfl
lemma quadGenRitzLoss2D_def (f u : EuclideanSpace ℝ (Fin 2) → ℝ) {Nx Ny : ℕ}
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) : quadGenRitzLoss2D f u x y = quadRitzLoss2D
      (fun p ↦ f (prodToEuclid2 p)) (fun p ↦ lineDeriv ℝ u (prodToEuclid2 p) advDir) x y := by rfl

/-- Exact 2D integral representation of `genRitzFunctional transportStrongBilin`. -/
theorem genRitzFunctional_transportStrongBilin_eq_integral
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (hu : ContDiff ℝ 1 u)
    (hu_left : ∀ y ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 1 y) = 0)
    (hu_bot : ∀ x ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 0 x) = 0) :
    genRitzFunctional transportStrongBilin
        (innerSL ℝ ((memLp_unitSquare_of_continuous hf).toLp f))
        (TransportInflowH1.ofContDiff u hu hu_left hu_bot) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ((1 / 2 : ℝ) * lineDeriv ℝ u (prodToEuclid2 p) advDir ^ 2 -
          f (prodToEuclid2 p) * lineDeriv ℝ u (prodToEuclid2 p) advDir) := by
  let du := fun p : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ u p advDir
  have hnorm : ‖TransportInflowH1.advL (TransportInflowH1.ofContDiff u hu hu_left hu_bot)‖ ^ 2 =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, du (prodToEuclid2 q) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← setIntegral_unitSquare_eq_prod (fun p ↦ du p ^ 2)]
    refine integral_congr_ae ?_
    filter_upwards [TransportInflowH1.advL_ofContDiff_ae u hu hu_left hu_bot] with p hp
    simp only [du, hp, RCLike.inner_apply, conj_trivial, sq]
  have hinner : ⟪(memLp_unitSquare_of_continuous hf).toLp f,
        TransportInflowH1.advL (TransportInflowH1.ofContDiff u hu hu_left hu_bot)⟫_ℝ =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        f (prodToEuclid2 q) * du (prodToEuclid2 q) := by
    rw [L2.inner_def, ← setIntegral_unitSquare_eq_prod (fun p ↦ f p * du p)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_unitSquare_of_continuous hf).coeFn_toLp,
      TransportInflowH1.advL_ofContDiff_ae u hu hu_left hu_bot] with p hfp hup
    rw [hfp, hup, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdu_cont : Continuous (fun q ↦ du (prodToEuclid2 q)) :=
    (continuous_lineDeriv_advDir hu).comp (contDiff_prodToEuclid2 (k := 1)).continuous
  have hf_cont := hf.comp (contDiff_prodToEuclid2 (k := 1)).continuous
  have hint_prod : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      IntegrableOn g (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume := fun hg ↦
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [genRitzFunctional_apply, trialToTest_transportStrongBilin, innerSL_apply_apply,
    hnorm, hinner, ← integral_const_mul]
  exact (integral_sub (hint_prod (continuous_const.mul (hdu_cont.pow 2)))
    (hint_prod (hf_cont.mul hdu_cont))).symm

/-- Explicit 2D Lipschitz error bound `Lx * hx + Ly * hy` for `quadGenRitzLoss2D`. -/
theorem abs_genRitzFunctional_transport_sub_quadGenRitzLoss2D_le_of_lip
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (hu : ContDiff ℝ 1 u)
    (hu_left : ∀ y ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 1 y) = 0)
    (hu_bot : ∀ x ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 0 x) = 0)
    {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Ioo (0 : ℝ) 1) {Lx Ly hx hy : ℝ}
    (hLx : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * lineDeriv ℝ u (prodToEuclid2 (s₁, t)) advDir ^ 2 -
          f (prodToEuclid2 (s₁, t)) * lineDeriv ℝ u (prodToEuclid2 (s₁, t)) advDir) -
        ((1 / 2 : ℝ) * lineDeriv ℝ u (prodToEuclid2 (s₂, t)) advDir ^ 2 -
          f (prodToEuclid2 (s₂, t)) * lineDeriv ℝ u (prodToEuclid2 (s₂, t)) advDir)| ≤
        Lx * |s₁ - s₂|)
    (hLy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * lineDeriv ℝ u (prodToEuclid2 (s, t₁)) advDir ^ 2 -
          f (prodToEuclid2 (s, t₁)) * lineDeriv ℝ u (prodToEuclid2 (s, t₁)) advDir) -
        ((1 / 2 : ℝ) * lineDeriv ℝ u (prodToEuclid2 (s, t₂)) advDir ^ 2 -
          f (prodToEuclid2 (s, t₂)) * lineDeriv ℝ u (prodToEuclid2 (s, t₂)) advDir)| ≤
        Ly * |t₁ - t₂|)
    (hx_bound : ∀ i : Fin Nx, intermediateWeight x i ≤ hx)
    (hy_bound : ∀ j : Fin Ny, intermediateWeight y j ≤ hy) :
    |genRitzFunctional transportStrongBilin
        (innerSL ℝ ((memLp_unitSquare_of_continuous hf).toLp f))
        (TransportInflowH1.ofContDiff u hu hu_left hu_bot) -
      quadGenRitzLoss2D f u x y| ≤ Lx * hx + Ly * hy := by
  rw [genRitzFunctional_transportStrongBilin_eq_integral hf hu hu_left hu_bot,
    quadGenRitzLoss2D_def, quadRitzLoss2D_def]
  exact abs_setIntegral_sub_intermediateQuad2D_le_of_lip hx_mono hx_mem hy_mono hy_mem
    hLx hLy hx_bound hy_bound

private lemma exists_coord_lip_of_contDiff_prod {I : ℝ × ℝ → ℝ} (hI : ContDiff ℝ 1 I) :
    ∃ L ≥ 0, (∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |I (s₁, t) - I (s₂, t)| ≤ L * |s₁ - s₂|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        |I (s, t₁) - I (s, t₂)| ≤ L * |t₁ - t₂|) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hI.continuous_fderiv one_ne_zero).norm.continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith L I K := by
    refine hK_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun p _ ↦ (hI.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt) fun p hp ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h1 := hC p hp; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left C 0)
  refine ⟨(L : ℝ), L.2, fun s₁ hs₁ s₂ hs₂ t ht ↦ ?_, fun s hs t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · simpa [Real.dist_eq, Prod.dist_eq] using hlip.dist_le_mul (s₁, t) ⟨hs₁, ht⟩ (s₂, t) ⟨hs₂, ht⟩
  · simpa [Real.dist_eq, Prod.dist_eq] using hlip.dist_le_mul (s, t₁) ⟨hs, ht₁⟩ (s, t₂) ⟨hs, ht₂⟩

/-- Convergence of `quadGenRitzLoss2D f u (uniformInteriorNodes N) (uniformInteriorNodes N)` to
`genRitzFunctional transportStrongBilin` as `N → ∞`. -/
theorem tendsto_quadGenRitzLoss2D_uniform {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hu_left : ∀ y ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 1 y) = 0)
    (hu_bot : ∀ x ∈ Icc (0 : ℝ) 1, u (EuclideanSpace.single 0 x) = 0) :
    Tendsto (fun N : ℕ ↦ quadGenRitzLoss2D f u (uniformInteriorNodes N) (uniformInteriorNodes N))
      atTop (nhds (genRitzFunctional transportStrongBilin
        (innerSL ℝ ((memLp_unitSquare_of_continuous hf.continuous).toLp f))
        (TransportInflowH1.ofContDiff u (hu.of_le one_le_two) hu_left hu_bot))) := by
  have hdu_c1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ u p advDir) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ u p advDir) =
        fun p ↦ fderiv ℝ u p advDir := funext fun p ↦
      ((hu.of_le one_le_two).differentiable one_ne_zero p).hasFDerivAt.hasLineDerivAt
        advDir |>.lineDeriv
    rw [hfun]; exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  obtain ⟨L, _, hLx, hLy⟩ := exists_coord_lip_of_contDiff_prod
    ((contDiff_const.mul ((hdu_c1.comp contDiff_prodToEuclid2).pow 2)).sub
      ((hf.comp contDiff_prodToEuclid2).mul (hdu_c1.comp contDiff_prodToEuclid2)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ N in atTop, ‖quadGenRitzLoss2D f u (uniformInteriorNodes N)
      (uniformInteriorNodes N) - genRitzFunctional transportStrongBilin
        (innerSL ℝ ((memLp_unitSquare_of_continuous hf.continuous).toLp f))
        (TransportInflowH1.ofContDiff u (hu.of_le one_le_two) hu_left hu_bot)‖ ≤
      (4 * L) * (1 / ((N : ℝ) + 1)) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩; have : NeZero N := ⟨by omega⟩
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (abs_genRitzFunctional_transport_sub_quadGenRitzLoss2D_le_of_lip hf.continuous
      (hu.of_le one_le_two) hu_left hu_bot (uniformInteriorNodes_strictMono N)
      (uniformInteriorNodes_mem_Ioo N) (uniformInteriorNodes_strictMono N)
      (uniformInteriorNodes_mem_Ioo N) hLx hLy (intermediateWeight_uniformInteriorNodes_le N)
      (intermediateWeight_uniformInteriorNodes_le N)).trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using
      (tendsto_const_nhds (x := 4 * L)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-! #### 4.4 Concrete Non-Degenerate Depth-2 `Real.tanh` ANN Witnesses (Anti-Vacuity) -/

/-- Non-degenerate 1D depth-2 `NeuralNetwork.ANN` with `dims = [1, 2, 1]`. -/
def witnessANN1D : NeuralNetwork.ANN :=
  ⟨1, 1, NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 2,
      fun i ↦ if i = 0 then (0 : ℝ) else 1⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ), 0⟩)⟩
lemma witnessANN1D_dims : witnessANN1D.dims = [1, 2, 1] := by rfl
lemma witnessANN1D_inDim_outDim : witnessANN1D.inDim = 1 ∧ witnessANN1D.outDim = 1 := ⟨rfl, rfl⟩
lemma annScalarRealize1D_witnessANN1D (x : ℝ) :
    annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim x =
      Real.tanh x + Real.tanh (2 * x + 1) := by
  simp [annScalarRealize1D_apply, witnessANN1D, NeuralNetwork.ANN.realizeAt_apply,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Non-degenerate 2D depth-2 `NeuralNetwork.ANN` with `dims = [2, 2, 1]`. -/
def witnessANN2D : NeuralNetwork.ANN :=
  ⟨2, 1, NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else 2,
      fun i ↦ if i = 0 then (0 : ℝ) else 1⟩
    (NeuralNetwork.ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ), 0⟩)⟩
lemma witnessANN2D_dims : witnessANN2D.dims = [2, 2, 1] := by rfl
lemma witnessANN2D_inDim_outDim : witnessANN2D.inDim = 2 ∧ witnessANN2D.outDim = 1 := ⟨rfl, rfl⟩
lemma annScalarRealize2D_witnessANN2D (p : EuclideanSpace ℝ (Fin 2)) :
    annScalarRealize2D Real.tanh witnessANN2D witnessANN2D_inDim_outDim p =
      Real.tanh (p 0 + p 1) + Real.tanh (p 0 + 2 * p 1 + 1) := by
  simp only [annScalarRealize2D_apply, witnessANN2D, NeuralNetwork.ANN.realizeAt_apply,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, add_zero, Fin.isValue,
    NeuralNetwork.castVec_apply, Fin.cast_zero, NeuralNetwork.multidimAct_apply, one_mul]
  simp [add_assoc]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma unitSquare_absurd_of_ae_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hae : g =ᵐ[volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0)
    (hpos : ∀ p ∈ (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))), 0 < g p) : False := by
  have hfalse : ∀ᵐ p ∂volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))), False := by
    filter_upwards [hae, ae_restrict_mem UnitSquare.isOpen.measurableSet] with p hp hmem
    have hg := hpos p hmem; rw [Pi.zero_apply] at hp; linarith
  have hpos_vol : 0 < volume (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) :=
    UnitSquare.isOpen.measure_pos volume ⟨prodToEuclid2 (1 / 2, 1 / 2), by
      simp [mem_unitSquare_iff]; norm_num⟩
  have hvol0 : volume (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    simpa using ae_iff.mp hfalse
  exact hpos_vol.ne' hvol0

private lemma witnessANN1D_lifts_ne_zero :
    annToDirichletH10 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 ∧
      annToDirichletH2 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 ∧
      annToDirichletH2Lap witnessANN1D witnessANN1D_inDim_outDim ≠ 0 ∧
      annToRightZeroH1 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 ∧
      annToUnitIntervalL2 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := by
  have hval_half :
      0 < annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim (1 / 2) := by
    rw [annScalarRealize1D_witnessANN1D]
    exact add_pos (tanh_pos_of_pos (by norm_num)) (tanh_pos_of_pos (by norm_num))
  have hu1 : annToDirichletH10 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := fun h0 ↦ by
    have he := congrArg (dirichletH10EvalAt ⟨1 / 2, by norm_num⟩) h0
    rw [map_zero, dirichletH10EvalAt_annToDirichletH10] at he
    linarith [mul_pos (by norm_num : (0 : ℝ) < (1 / 2) * (1 - 1 / 2)) hval_half]
  have hu2 : annToDirichletH2 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := fun h0 ↦ hu1 (by
    rw [← dirichletH2ToH10L_annToDirichletH2 witnessANN1D witnessANN1D_inDim_outDim, h0, map_zero])
  have hu2l : annToDirichletH2Lap witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := fun h0 ↦
    hu2 (by
      have h := congrArg DirichletH2Lap.toDirichletH2 h0
      rwa [toDirichletH2_annToDirichletH2Lap] at h)
  have hrz : annToRightZeroH1 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := fun h0 ↦ by
    have he := congrArg (rightZeroH1EvalAt ⟨1 / 2, by norm_num⟩) h0
    rw [map_zero, rightZeroH1EvalAt_annToRightZeroH1] at he
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) hval_half]
  have hl2 : annToUnitIntervalL2 witnessANN1D witnessANN1D_inDim_outDim ≠ 0 := fun h0 ↦ by
    have hae := (annToUnitIntervalL2_ae witnessANN1D witnessANN1D_inDim_outDim).symm.trans
      (by simpa [h0] using Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    have hfalse : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [Pi.zero_apply, annScalarRealize1D_witnessANN1D] at ht
      have hpos : 0 < Real.tanh t + Real.tanh (2 * t + 1) :=
        add_pos (tanh_pos_of_pos hmem.1) (tanh_pos_of_pos (by linarith [hmem.1]))
      linarith
    have hvol0 : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ = 0 := by simpa using ae_iff.mp hfalse
    simp at hvol0
  exact ⟨hu1, hu2, hu2l, hrz, hl2⟩

private lemma witnessANN2D_lifts_ne_zero :
    annToTransportInflowH1 witnessANN2D witnessANN2D_inDim_outDim ≠ 0 ∧
      annToUnitSquareL2 witnessANN2D witnessANN2D_inDim_outDim ≠ 0 := by
  have htr : annToTransportInflowH1 witnessANN2D witnessANN2D_inDim_outDim ≠ 0 := fun h0 ↦ by
    have hval0 : TransportInflowH1.valL (annToTransportInflowH1 witnessANN2D
        witnessANN2D_inDim_outDim) = 0 := by rw [h0, map_zero]
    have hae := (valL_annToTransportInflowH1_ae witnessANN2D witnessANN2D_inDim_outDim).symm.trans
      (by simpa [hval0] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    exact unitSquare_absurd_of_ae_zero hae fun p hp ↦ by
      have hp' := (mem_unitSquare_iff p).mp hp; rw [annScalarRealize2D_witnessANN2D]
      exact mul_pos (mul_pos hp'.1.1 hp'.2.1) (add_pos
        (tanh_pos_of_pos (by linarith [hp'.1.1, hp'.2.1]))
        (tanh_pos_of_pos (by linarith [hp'.1.1, hp'.2.1])))
  have hl2 : annToUnitSquareL2 witnessANN2D witnessANN2D_inDim_outDim ≠ 0 := fun h0 ↦ by
    have hae := (annToUnitSquareL2_ae witnessANN2D witnessANN2D_inDim_outDim).symm.trans
      (by simpa [h0] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    exact unitSquare_absurd_of_ae_zero hae fun p hp ↦ by
      have hp' := (mem_unitSquare_iff p).mp hp; rw [annScalarRealize2D_witnessANN2D]
      exact add_pos (tanh_pos_of_pos (by linarith [hp'.1.1, hp'.2.1]))
        (tanh_pos_of_pos (by linarith [hp'.1.1, hp'.2.1]))
  exact ⟨htr, hl2⟩

/-- Joint non-vacuity witness establishing that `witnessANN1D` and `witnessANN2D` have depth ≥ 1
hidden layers, lift to **nonzero** elements of `DirichletH10`, `DirichletH2`, `DirichletH2Lap`,
`RightZeroH1`, `UnitIntervalL2`, `TransportInflowH1`, and `UnitSquareL2`, and satisfy uniform-grid
quadrature loss convergence. -/
theorem nnDiscretization_nonvacuity_witness :
    let u1D_H10 := annToDirichletH10 witnessANN1D witnessANN1D_inDim_outDim
    let u1D_H2 := annToDirichletH2 witnessANN1D witnessANN1D_inDim_outDim
    let u1D_H2Lap := annToDirichletH2Lap witnessANN1D witnessANN1D_inDim_outDim
    let v1D_RZ := annToRightZeroH1 witnessANN1D witnessANN1D_inDim_outDim
    let u1D_L2 := annToUnitIntervalL2 witnessANN1D witnessANN1D_inDim_outDim
    let u2D_Tr := annToTransportInflowH1 witnessANN2D witnessANN2D_inDim_outDim
    let u2D_L2 := annToUnitSquareL2 witnessANN2D witnessANN2D_inDim_outDim
    let l1 := dirichletH10Forcing
      ((memLp_unitInterval_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).toLp (fun _ ↦ 1))
    let l2 : StrongDual ℝ UnitSquareL2 := innerSL ℝ
      ((memLp_unitSquare_of_continuous (continuous_const (y := (1 : ℝ)))).toLp (fun _ ↦ 1))
    witnessANN1D ∈ annParamsWithDims [1, 2, 1] ∧ 1 ≤ witnessANN1D.hiddenLength ∧
      witnessANN2D ∈ annParamsWithDims [2, 2, 1] ∧ 1 ≤ witnessANN2D.hiddenLength ∧
      u1D_H10 ≠ 0 ∧ u1D_H10 ∈ annSubspaceDirichletH10 [1, 2, 1] ∧
      u1D_H2 ≠ 0 ∧ u1D_H2 ∈ annSubspaceDirichletH2 [1, 2, 1] ∧
      u1D_H2Lap ≠ 0 ∧ u1D_H2Lap ∈ annSubspaceDirichletH2Lap [1, 2, 1] ∧
      v1D_RZ ≠ 0 ∧ v1D_RZ ∈ annSubspaceRightZeroH1 [1, 2, 1] ∧
      u1D_L2 ≠ 0 ∧ u1D_L2 ∈ annSubspaceUnitIntervalL2 [1, 2, 1] ∧
      u2D_Tr ≠ 0 ∧ u2D_Tr ∈ annSubspaceTransportInflowH1 [2, 2, 1] ∧
      u2D_L2 ≠ 0 ∧ u2D_L2 ∈ annSubspaceUnitSquareL2 [2, 2, 1] ∧
      Tendsto (fun N : ℕ ↦ quadRitzLoss1D (fun _ ↦ 1) (fun x ↦ x * (1 - x) *
          annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim x)
          (uniformInteriorNodes N))
        atTop (nhds (genRitzFunctional dirichletWeakBilin l1 u1D_H10)) ∧
      Tendsto (fun N : ℕ ↦ quadGenRitzLoss2D (fun _ ↦ 1) (fun p ↦ p 0 * p 1 *
          annScalarRealize2D Real.tanh witnessANN2D witnessANN2D_inDim_outDim p)
          (uniformInteriorNodes N) (uniformInteriorNodes N))
        atTop (nhds (genRitzFunctional transportStrongBilin l2 u2D_Tr)) := by
  intro u1D_H10 u1D_H2 u1D_H2Lap v1D_RZ u1D_L2 u2D_Tr u2D_L2 l1 l2
  have h1_mem : witnessANN1D ∈ annParamsWithDims [1, 2, 1] :=
    (mem_annParamsWithDims_iff [1, 2, 1] witnessANN1D).mpr witnessANN1D_dims
  have h2_mem : witnessANN2D ∈ annParamsWithDims [2, 2, 1] :=
    (mem_annParamsWithDims_iff [2, 2, 1] witnessANN2D).mpr witnessANN2D_dims
  obtain ⟨hu1, hu2, hu2l, hrz, hl2_1⟩ := witnessANN1D_lifts_ne_zero
  obtain ⟨htr2, hl2_2⟩ := witnessANN2D_lifts_ne_zero
  have htend1 : Tendsto (fun N : ℕ ↦ quadRitzLoss1D (fun _ ↦ 1) (fun x ↦ x * (1 - x) *
      annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim x)
      (uniformInteriorNodes N)) atTop (nhds (genRitzFunctional dirichletWeakBilin l1 u1D_H10)) := by
    rw [genRitzFunctional_def, trialToTest_dirichletWeakBilin, ContinuousLinearMap.id_apply]
    have hreg : ContDiff ℝ 1 (fun x ↦ x * (1 - x) *
        annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim x) :=
      ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
        (contDiff_annScalarRealize1D_tanh witnessANN1D witnessANN1D_inDim_outDim)).of_le le_top
    have hu1_eq : u1D_H10 = contDiffOnIccToDirichletH10
        (fun x ↦ x * (1 - x) *
          annScalarRealize1D Real.tanh witnessANN1D witnessANN1D_inDim_outDim x)
        hreg.contDiffOn (by simp) (by simp) :=
      annToDirichletH10_def witnessANN1D witnessANN1D_inDim_outDim
    rw [hu1_eq]; exact tendsto_quadRitzLoss1D_uniform continuousOn_const hreg (by simp) (by simp)
  have htend2 : Tendsto (fun N : ℕ ↦ quadGenRitzLoss2D (fun _ ↦ 1) (fun p ↦ p 0 * p 1 *
      annScalarRealize2D Real.tanh witnessANN2D witnessANN2D_inDim_outDim p)
      (uniformInteriorNodes N) (uniformInteriorNodes N)) atTop
      (nhds (genRitzFunctional transportStrongBilin l2 u2D_Tr)) := by
    have hreg : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 * p 1 *
        annScalarRealize2D Real.tanh witnessANN2D witnessANN2D_inDim_outDim p) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).mul
        (contDiff_annScalarRealize2D_tanh witnessANN2D witnessANN2D_inDim_outDim)).of_le le_top
    have hu2_eq : u2D_Tr = TransportInflowH1.ofContDiff
        (fun p ↦ p 0 * p 1 * annScalarRealize2D Real.tanh witnessANN2D witnessANN2D_inDim_outDim p)
        (hreg.of_le one_le_two) (fun y _ ↦ by simp) (fun x _ ↦ by simp) :=
      annToTransportInflowH1_def witnessANN2D witnessANN2D_inDim_outDim
    rw [hu2_eq]; exact tendsto_quadGenRitzLoss2D_uniform
      (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
      contDiff_const hreg (fun y _ ↦ by simp) (fun x _ ↦ by simp)
  exact ⟨h1_mem, one_le_hiddenLength_of_mem_annParamsWithDims h1_mem (by decide),
    h2_mem, one_le_hiddenLength_of_mem_annParamsWithDims h2_mem (by decide),
    hu1, (mem_annSubspaceDirichletH10_iff [1, 2, 1] u1D_H10).mpr
      ⟨witnessANN1D, witnessANN1D_inDim_outDim, h1_mem, rfl⟩,
    hu2, (mem_annSubspaceDirichletH2_iff [1, 2, 1] u1D_H2).mpr
      ⟨witnessANN1D, witnessANN1D_inDim_outDim, h1_mem, rfl⟩,
    hu2l, (mem_annSubspaceDirichletH2Lap_iff [1, 2, 1] u1D_H2Lap).mpr
      ⟨witnessANN1D, witnessANN1D_inDim_outDim, h1_mem, rfl⟩,
    hrz, (mem_annSubspaceRightZeroH1_iff [1, 2, 1] v1D_RZ).mpr
      ⟨witnessANN1D, witnessANN1D_inDim_outDim, h1_mem, rfl⟩,
    hl2_1, (mem_annSubspaceUnitIntervalL2_iff [1, 2, 1] u1D_L2).mpr
      ⟨witnessANN1D, witnessANN1D_inDim_outDim, h1_mem, rfl⟩,
    htr2, (mem_annSubspaceTransportInflowH1_iff [2, 2, 1] u2D_Tr).mpr
      ⟨witnessANN2D, witnessANN2D_inDim_outDim, h2_mem, rfl⟩,
    hl2_2, (mem_annSubspaceUnitSquareL2_iff [2, 2, 1] u2D_L2).mpr
      ⟨witnessANN2D, witnessANN2D_inDim_outDim, h2_mem, rfl⟩, htend1, htend2⟩

end QuadratureLosses

end Papers.arxiv_2211_03627

end
