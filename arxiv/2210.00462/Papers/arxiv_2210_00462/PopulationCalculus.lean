module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.MatrixLogDet
public import Papers.arxiv_2210_00462.RKHSBounds

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Population-Limit Calculus, Contraction, and Pushforward Change of Variables

Analytical machinery for the population-limit $\beta$-SVGD map
$\phi_n(x) = x - \gamma g_n(x)$ in *Improved Stein Variational Gradient Descent with Importance
Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik), proved under standard Lean
axioms.

## Main declarations

* `frobeniusNorm_jacobian_popLimitVecField_le`, `ae_differentiableAt_min_weight`,
  `ae_frobeniusNorm_jacobian_popLimitVecField_le`: pointwise and almost-everywhere Jacobian
  Frobenius bound $\|\nabla g_n(x)\|_F \le (C + M) B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$
  (`iclr2023_conference.tex:783-789`, `\label{eq:uiui}`) via Rademacher's theorem.
* `popLimitMapHomeomorph`, `popLimitMapHomeomorph_apply`, `lipschitzWith_popLimitMap`,
  `popLimitMap_homeomorph`, `jacobianMatrix_popLimitMap`: contraction homeomorphism and
  bilipschitz bounds for $\phi_n(x) = x - \gamma g_n(x)$.
* `det_fderiv_popLimitMap_pos`, `det_fderiv_popLimitMap_pos_ae`: almost-everywhere strict
  positivity of $\det \mathrm{D}\phi_n(x)$ under the contraction threshold.
* `pushforwardDensity`, `pushforwardDensity_def`, `map_densityMeasure_popLimitMap`,
  `integral_map_popLimitMap`: explicit Lebesgue pushforward density $(\phi_n)_\# \rho$ and
  change of variables.
* `exp_mul_renyiDiv_popLimitMap_eq`, `exp_mul_renyiDiv_popLimitMap_eq_of_neg`: pushforward
  Rényi divergence change-of-variables identity (`iclr2023_conference.tex:674-681`).

## Source correspondence

* `iclr2023_conference.tex:674-681`: pushforward Rényi change-of-variables identity.
* `iclr2023_conference.tex:782-789` (`\label{eq:uiui}`): Jacobian Frobenius norm bound on
  the truncated vector field $g_n$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### Jacobian Frobenius Bound on the Population-Limit Vector Field -/

section PopLimitVecFieldJacobian

private lemma norm_gradient_min_le_of_differentiableAt {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 1 w) {M C : ℝ}
    (hC0 : 0 ≤ C) (hgrad : ∀ x, w x ≤ M → ‖gradient w x‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} :
    ‖gradient (fun y ↦ min (w y) M) x‖ ≤ C := by
  rcases lt_trichotomy (w x) M with hlt | heq | hgt
  · have hev : (fun y ↦ min (w y) M) =ᶠ[𝓝 x] w := by
      filter_upwards [(hw.continuous.tendsto x).eventually (gt_mem_nhds hlt)] with y hy
      exact min_eq_left hy.le
    rw [hev.gradient_eq]; exact hgrad x hlt.le
  · have hmax : IsLocalMax (fun y ↦ min (w y) M) x :=
      Filter.Eventually.of_forall fun y ↦
        (min_le_right _ _).trans_eq (min_eq_right heq.ge).symm
    have hg0 : gradient (fun y ↦ min (w y) M) x = 0 := by simp [gradient, hmax.fderiv_eq_zero]
    simpa [hg0] using hC0
  · have hev : (fun y ↦ min (w y) M) =ᶠ[𝓝 x] (fun _ ↦ M) := by
      filter_upwards [(hw.continuous.tendsto x).eventually (lt_mem_nhds hgt)] with y hy
      exact min_eq_right hy.le
    rw [hev.gradient_eq, gradient_fun_const, norm_zero]; exact hC0

/-- Jacobian Frobenius norm bound on `popLimitVecField` (`\label{eq:uiui}`):
at every point where `x ↦ min ((π x / ρ x)^β) M` is differentiable, `popLimitVecField` is
differentiable and satisfies
$\|\nabla g_n(x)\|_F \le (C + M) B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$. -/
theorem frobeniusNorm_jacobian_popLimitVecField_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin d)}
    (hmin_diff : DifferentiableAt ℝ (fun y ↦ min ((π y / ρ y) ^ β) M) x) :
    DifferentiableAt ℝ (popLimitVecField (rkhsKernel H₀) ρ π β M) x ∧
      frobeniusNorm (jacobianMatrix (popLimitVecField (rkhsKernel H₀) ρ π β M) x) ≤
        (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, hgrad_bd⟩ := (hasTruncatedWeightGradBound_def ρ π β M C).mp hw
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ min ((π y / ρ y) ^ β) M
  let s := kernelizedWassersteinGrad (rkhsKernel H₀) ρ π
  have hpv : popLimitVecField (rkhsKernel H₀) ρ π β M = fun y ↦ m y • s y :=
    funext fun y ↦ popLimitVecField_def _ _ _ _ _ y
  rw [hpv]
  have hs_diff : DifferentiableAt ℝ s x := differentiable_kernelizedWassersteinGrad hH hlog x
  refine ⟨hmin_diff.smul hs_diff, ?_⟩
  have hfd : fderiv ℝ (fun y ↦ m y • s y) x =
      m x • fderiv ℝ s x + (fderiv ℝ m x).smulRight (s x) :=
    (hmin_diff.hasFDerivAt.smul hs_diff.hasFDerivAt).fderiv
  let gm : EuclideanSpace ℝ (Fin d) := gradient m x
  have hmat : jacobianMatrix (fun y ↦ m y • s y) x =
      Matrix.vecMulVec (s x) gm + m x • jacobianMatrix s x := by
    ext i j
    rw [jacobianMatrix_apply, hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      jacobianMatrix_apply]
    rw [← inner_gradient_left (f := m) (x := x), EuclideanSpace.inner_basisFun_real]; ring
  rw [hmat]
  have hm_nonneg : 0 ≤ m x :=
    le_min (Real.rpow_nonneg (div_pos (hπ.pos x) (hρ.pos x)).le _) hM.le
  have hgrad_le : ‖gm‖ ≤ C :=
    norm_gradient_min_le_of_differentiableAt (contDiff_importanceWeight hρ hπ β) hC0 hgrad_bd
  calc frobeniusNorm (Matrix.vecMulVec (s x) gm + m x • jacobianMatrix s x)
      ≤ frobeniusNorm (Matrix.vecMulVec (s x) gm) +
          frobeniusNorm (m x • jacobianMatrix s x) := frobeniusNorm_add_le _ _
    _ = ‖s x‖ * ‖gm‖ + |m x| * frobeniusNorm (jacobianMatrix s x) := by
        rw [frobeniusNorm_vecMulVec, frobeniusNorm_smul]
    _ ≤ (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) * C +
          M * (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) := add_le_add
        (mul_le_mul (norm_kernelizedWassersteinGrad_le hρ hH hlog x) hgrad_le
          (norm_nonneg _) (mul_nonneg hB0.le (Real.sqrt_nonneg _)))
        (mul_le_mul ((abs_of_nonneg hm_nonneg).trans_le (min_le_right _ _))
          (frobeniusNorm_jacobian_kernelizedWassersteinGrad_le hρ hH hlog x)
          (frobeniusNorm_nonneg _) hM.le)
    _ = (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by ring

/-- Almost-everywhere differentiability of the truncated importance weight
`x ↦ min ((π x / ρ x) ^ β) M` by Rademacher's theorem. -/
theorem ae_differentiableAt_min_weight {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M C : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hw : HasTruncatedWeightGradBound ρ π β M C) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun y ↦ min ((π y / ρ y) ^ β) M) x := by
  obtain ⟨hC0, hgrad_bd⟩ := (hasTruncatedWeightGradBound_def ρ π β M C).mp hw
  exact (lipschitzWith_min_of_grad_bound
    (contDiff_importanceWeight hρ hπ β) hC0 hgrad_bd).ae_differentiableAt

/-- Almost-everywhere Jacobian Frobenius norm bound on `popLimitVecField` (`\label{eq:uiui}`). -/
theorem ae_frobeniusNorm_jacobian_popLimitVecField_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (popLimitVecField (rkhsKernel H₀) ρ π β M) x ∧
      frobeniusNorm (jacobianMatrix (popLimitVecField (rkhsKernel H₀) ρ π β M) x) ≤
        (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
  filter_upwards [ae_differentiableAt_min_weight hρ hπ hw] with x hx
  exact frobeniusNorm_jacobian_popLimitVecField_le hρ hπ hH hlog hw hM hx

end PopLimitVecFieldJacobian

/-! ### Contraction Homeomorphism and Pushforward Change of Variables -/

section ContractionAndPushforward

private noncomputable def homeomorphSubSmulOfLipschitz {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hF : LipschitzWith L F) {γ : ℝ} (hγ : 0 ≤ γ) (hcontr : γ * (L : ℝ) < 1) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  let q : ℝ≥0 := ⟨γ * (L : ℝ), mul_nonneg hγ L.2⟩
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z x ↦ z + γ • F x
  have hT : ∀ z, ContractingWith q (T z) := fun z ↦ by
    refine ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hγ]
    change γ * ‖F x - F y‖ ≤ (γ * (L : ℝ)) * ‖x - y‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul x y) hγ
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x - γ • F x
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ (hT z).fixedPoint (T z)
  have hright : ∀ z, φ (ψ z) = z := fun z ↦
    sub_eq_of_eq_add ((hT z).fixedPoint_isFixedPt : z + γ • F (ψ z) = ψ z).symm
  have hleft : ∀ x, ψ (φ x) = x := fun x ↦
    ((hT (φ x)).fixedPoint_unique
      (sub_add_cancel x (γ • F x) : (x - γ • F x) + γ • F x = x)).symm
  have hψ_cont : Continuous ψ := by
    have hpos : 0 < 1 - γ * (L : ℝ) := sub_pos.2 hcontr
    refine LipschitzWith.continuous (K := (1 - γ * (L : ℝ))⁻¹.toNNReal)
      (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_)
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    calc (1 - γ * (L : ℝ)) * dist (ψ z₁) (ψ z₂)
        = dist (ψ z₁) (ψ z₂) - γ * ((L : ℝ) * dist (ψ z₁) (ψ z₂)) := by ring
      _ ≤ dist (ψ z₁) (ψ z₂) - γ * dist (F (ψ z₁)) (F (ψ z₂)) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left (hF.dist_le_mul (ψ z₁) (ψ z₂)) hγ) _
      _ = ‖ψ z₁ - ψ z₂‖ - ‖γ • F (ψ z₁) - γ • F (ψ z₂)‖ := by
          simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
      _ ≤ ‖(ψ z₁ - γ • F (ψ z₁)) - (ψ z₂ - γ • F (ψ z₂))‖ :=
          (norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
      _ = dist z₁ z₂ := by change ‖φ (ψ z₁) - φ (ψ z₂)‖ = dist z₁ z₂; simp [hright, dist_eq_norm]
  { toFun := φ, invFun := ψ, left_inv := hleft, right_inv := hright
    continuous_toFun := continuous_id.sub (hF.continuous.const_smul γ)
    continuous_invFun := hψ_cont }

/-- Contraction homeomorphism for the population-limit map `popLimitMap (rkhsKernel H₀) ρ π β M γ`
when `0 ≤ γ` and `γ * (C + M) * B * √I_Stein < 1`. -/
noncomputable def popLimitMapHomeomorph {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  let Lg : ℝ := (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
  have hLg_nonneg : 0 ≤ Lg := mul_nonneg (mul_nonneg (add_nonneg
    ((hasTruncatedWeightGradBound_def ρ π β M C).mp hw).1 hM.le)
    ((isKernelBoundedDeriv_def H₀ B).mp hH).1.le) (Real.sqrt_nonneg _)
  homeomorphSubSmulOfLipschitz (lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM) hγ
    (by rwa [Real.coe_toNNReal Lg hLg_nonneg])

/-- The forward map of `popLimitMapHomeomorph` is `popLimitMap`. -/
@[simp]
theorem popLimitMapHomeomorph_apply {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr x =
      popLimitMap (rkhsKernel H₀) ρ π β M γ x := by
  rw [popLimitMap_def]; rfl

/-- Global Lipschitz continuity of `popLimitMap (rkhsKernel H₀) ρ π β M γ`. -/
theorem lipschitzWith_popLimitMap {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M) (hγ : 0 ≤ γ) :
    LipschitzWith
      (1 + γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π))).toNNReal
      (popLimitMap (rkhsKernel H₀) ρ π β M γ) := by
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C).mp hw
  let Lg := (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
  have hLg_nonneg : 0 ≤ Lg :=
    mul_nonneg (mul_nonneg (add_nonneg hC0 hM.le) hB0.le) (Real.sqrt_nonneg _)
  have hlip := lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), popLimitMap_def, popLimitMap_def, dist_eq_norm]
  calc ‖(x - γ • popLimitVecField (rkhsKernel H₀) ρ π β M x) -
          (y - γ • popLimitVecField (rkhsKernel H₀) ρ π β M y)‖
      = ‖(x - y) - γ • (popLimitVecField (rkhsKernel H₀) ρ π β M x -
          popLimitVecField (rkhsKernel H₀) ρ π β M y)‖ := by congr 1; simp only [smul_sub]; abel
    _ ≤ ‖x - y‖ + γ * ‖popLimitVecField (rkhsKernel H₀) ρ π β M x -
          popLimitVecField (rkhsKernel H₀) ρ π β M y‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ])
    _ ≤ ‖x - y‖ + γ * (Lg * ‖x - y‖) := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ) _
        have h1 := hlip.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal Lg hLg_nonneg] at h1
    _ = (1 + γ * Lg) * dist x y := by rw [dist_eq_norm]; ring

/-- Bilipschitz homeomorphism existence for `popLimitMap` under the contraction condition
`γ * (C + M) * B * √I_Stein < 1`. -/
theorem popLimitMap_homeomorph {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d),
      (∀ x, e x = popLimitMap (rkhsKernel H₀) ρ π β M γ x) ∧
      ∀ x y, (1 - γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π))) *
        ‖x - y‖ ≤ ‖e x - e y‖ ∧
        ‖e x - e y‖ ≤
          (1 + γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π))) *
            ‖x - y‖ := by
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C).mp hw
  let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
  let Lg := (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
  have hLg_nonneg : 0 ≤ Lg :=
    mul_nonneg (mul_nonneg (add_nonneg hC0 hM.le) hB0.le) (Real.sqrt_nonneg _)
  have hlip_g := lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM
  have hlip_φ := lipschitzWith_popLimitMap hρ hπ hH hlog hw hM hγ
  refine ⟨e, fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x,
    fun x y ↦ ⟨?_, ?_⟩⟩
  · have h1 : ‖popLimitVecField (rkhsKernel H₀) ρ π β M x -
        popLimitVecField (rkhsKernel H₀) ρ π β M y‖ ≤ Lg * ‖x - y‖ := by
      have h' := hlip_g.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal Lg hLg_nonneg] at h'
    calc (1 - γ * Lg) * ‖x - y‖ = ‖x - y‖ - γ * (Lg * ‖x - y‖) := by ring
      _ ≤ ‖x - y‖ - γ * ‖popLimitVecField (rkhsKernel H₀) ρ π β M x -
            popLimitVecField (rkhsKernel H₀) ρ π β M y‖ :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left h1 hγ) _
      _ = ‖x - y‖ - ‖γ • popLimitVecField (rkhsKernel H₀) ρ π β M x -
            γ • popLimitVecField (rkhsKernel H₀) ρ π β M y‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
      _ ≤ ‖(x - γ • popLimitVecField (rkhsKernel H₀) ρ π β M x) -
            (y - γ • popLimitVecField (rkhsKernel H₀) ρ π β M y)‖ :=
          (norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
      _ = ‖e x - e y‖ := by simp only [e, popLimitMapHomeomorph_apply, popLimitMap_def]
  · have h' := hlip_φ.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h'
    simpa only [e, popLimitMapHomeomorph_apply] using h'

/-- Jacobian matrix of `popLimitMap` at any point where `popLimitVecField` is differentiable:
$\mathrm{D}\phi_n(x) = I - \gamma \mathrm{D} g_n(x)$. -/
theorem jacobianMatrix_popLimitMap {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M γ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (popLimitVecField k ρ π β M) x) :
    jacobianMatrix (popLimitMap k ρ π β M γ) x =
      1 - γ • jacobianMatrix (popLimitVecField k ρ π β M) x := by
  have hpm : popLimitMap k ρ π β M γ = fun y ↦ y - γ • popLimitVecField k ρ π β M y :=
    funext fun y ↦ popLimitMap_def _ _ _ _ _ _ y
  have hfd : fderiv ℝ (popLimitMap k ρ π β M γ) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        γ • fderiv ℝ (popLimitVecField k ρ π β M) x := by
    rw [hpm]; exact ((hasFDerivAt_id x).sub (hdiff.hasFDerivAt.const_smul γ)).fderiv
  rw [jacobianMatrix_def, hfd]
  have hlin : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      γ • fderiv ℝ (popLimitVecField k ρ π β M) x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      LinearMap.id - γ • (fderiv ℝ (popLimitVecField k ρ π β M) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
  rw [hlin, map_sub, map_smul, LinearMap.toMatrix_id, jacobianMatrix_def]

private lemma det_id_sub_pos_of_opNorm_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : E →L[ℝ] E) (hS : ‖S‖ < 1) :
    0 < LinearMap.det ((ContinuousLinearMap.id ℝ E - S : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearMap.det ((ContinuousLinearMap.id ℝ E - t • S : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
    intro t ht
    have htS : ‖t • S‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg S)).trans_lt (by simpa using hS)
    let L : E →ₗ[ℝ] E := (ContinuousLinearMap.id ℝ E - t • S : E →L[ℝ] E)
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
      by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hnorm_eq : ‖v‖ = ‖(t • S) v‖ := congrArg norm (sub_eq_zero.1 hv)
      linarith [ContinuousLinearMap.le_opNorm (t • S) v, mul_lt_of_lt_one_left hv_pos htS]
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective L
      ⟨hinj, LinearMap.range_eq_top.mp (LinearMap.ker_eq_bot_iff_range_eq_top.mp
        (LinearMap.ker_eq_bot_of_injective hinj))⟩
    have hmul : LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (e.symm : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]; simp
    exact left_ne_zero_of_mul_eq_one hmul
  let f : ℝ → ℝ := fun t ↦
    LinearMap.det ((ContinuousLinearMap.id ℝ E - t • S : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hf_cont : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  by_contra hnot; push Not at hnot
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
    ⟨by simpa [f] using hnot, by simp [f]⟩
  exact hne t ht hft

/-- At every differentiability point of the truncated weight, if `0 ≤ γ` and
`γ * (C + M) * B * √I_Stein < 1`, then `popLimitMap` has positive Jacobian determinant. -/
theorem det_fderiv_popLimitMap_pos {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hmin_diff : DifferentiableAt ℝ (fun y ↦ min ((π y / ρ y) ^ β) M) x) :
    DifferentiableAt ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x ∧
      0 < (fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x).det := by
  have hgn := frobeniusNorm_jacobian_popLimitVecField_le hρ hπ hH hlog hw hM hmin_diff
  have hpm : popLimitMap (rkhsKernel H₀) ρ π β M γ =
      fun y ↦ y - γ • popLimitVecField (rkhsKernel H₀) ρ π β M y :=
    funext fun y ↦ popLimitMap_def _ _ _ _ _ _ y
  refine ⟨by rw [hpm]; exact differentiableAt_id.sub (hgn.1.const_smul γ), ?_⟩
  have hfd : fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        γ • fderiv ℝ (popLimitVecField (rkhsKernel H₀) ρ π β M) x := by
    rw [hpm]; exact ((hasFDerivAt_id x).sub (hgn.1.hasFDerivAt.const_smul γ)).fderiv
  rw [hfd, ContinuousLinearMap.det]
  refine det_id_sub_pos_of_opNorm_lt_one _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
  exact (mul_le_mul_of_nonneg_left
    ((norm_fderiv_le_frobeniusNorm_jacobianMatrix _ x).trans hgn.2) hγ).trans_lt hcontr

/-- Almost everywhere positivity of `det (D φ_n x)` under the contraction condition
`γ * (C + M) * B * √I_Stein < 1`. -/
theorem det_fderiv_popLimitMap_pos_ae {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x ∧
      0 < (fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x).det := by
  filter_upwards [ae_differentiableAt_min_weight hρ hπ hw] with x hx
  exact det_fderiv_popLimitMap_pos hρ hπ hH hlog hw hM hγ hcontr hx

/-- Canonical Lebesgue pushforward density of `ρ` under `φ := popLimitMap k ρ π β M γ`,
given at $y$ by $\rho(\phi^{-1}(y)) / |\det \mathrm{D}\phi(\phi^{-1}(y))|$. -/
noncomputable def pushforwardDensity {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let φ := popLimitMap k ρ π β M γ
  let x := Function.invFun φ y
  ρ x / |(fderiv ℝ φ x).det|

/-- Definitional unfolding of `pushforwardDensity`. -/
theorem pushforwardDensity_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    pushforwardDensity k ρ π β M γ y =
      let φ := popLimitMap k ρ π β M γ
      let x := Function.invFun φ y
      ρ x / |(fderiv ℝ φ x).det| := (rfl)

private lemma exists_fullMeasure_diffSet {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S ∧
      volume Sᶜ = 0 ∧
      ∀ x ∈ S, DifferentiableAt ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x ∧
        0 < (fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x).det := by
  have hae := det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr
  rw [ae_iff] at hae
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hae
  exact ⟨Nᶜ, hN_meas.compl, by simpa using hN_vol, fun x hx ↦
    by_contra fun hnot ↦ hx (hN_sub hnot)⟩

private lemma map_symm_densityMeasure_eq {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π q : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    (hq_nonneg : ∀ x, 0 ≤ q x) :
    let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
    (densityMeasure q).map e.toMeasurableEquiv.symm =
      densityMeasure (fun x ↦ q (e x) * |(fderiv ℝ e x).det|) := by
  intro e
  obtain ⟨S, hS_meas, hSc_vol, hS_prop⟩ :=
    exists_fullMeasure_diffSet hρ hπ hH hlog hw hM hγ hcontr
  have hφ_lip := lipschitzWith_popLimitMap hρ hπ hH hlog hw hM hγ
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      popLimitMap (rkhsKernel H₀) ρ π β M γ :=
    funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x
  have he_lip : LipschitzWith
      (1 + γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π))).toNNReal e := by
    rwa [he_eq]
  ext t ht
  rw [Measure.map_apply e.toMeasurableEquiv.symm.measurable ht, densityMeasure_def,
    densityMeasure_def, withDensity_apply _ ht,
    withDensity_apply _ (e.toMeasurableEquiv.symm.measurable ht)]
  have hpre : e.toMeasurableEquiv.symm ⁻¹' t = e '' t := by
    ext y; change e.symm y ∈ t ↔ y ∈ e '' t
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩
  rw [hpre]
  have himg_null : volume (e '' (t \ S)) = 0 :=
    he_lip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null (fun _ hx ↦ hx.2) hSc_vol)
  have hae_img : (e '' t : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] e '' (t ∩ S) := by
    rw [show e '' t = e '' (t ∩ S) ∪ e '' (t \ S) by
      rw [← image_union]; congr 1; ext x; by_cases hx : x ∈ S <;> simp]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr himg_null)
  rw [setLIntegral_congr hae_img,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ht.inter hS_meas)
      (fun x hx ↦ (he_eq ▸ (hS_prop x hx.2).1).hasFDerivAt.hasFDerivWithinAt)
      e.injective.injOn,
    setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hSc_vol))]
  refine setLIntegral_congr_fun ht fun x _ ↦ ?_
  rw [mul_comm, ← ENNReal.ofReal_mul (hq_nonneg (e x))]

/-- Characterization of the pushforward `(densityMeasure ρ).map (popLimitMap ...)` as the Lebesgue
density measure `densityMeasure (pushforwardDensity (rkhsKernel H₀) ρ π β M γ)`. -/
theorem map_densityMeasure_popLimitMap {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1) :
    (densityMeasure ρ).map (popLimitMap (rkhsKernel H₀) ρ π β M γ) =
      densityMeasure (pushforwardDensity (rkhsKernel H₀) ρ π β M γ) := by
  let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
  let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
  let ρ₁ := pushforwardDensity (rkhsKernel H₀) ρ π β M γ
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
    funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x
  have hinv_eq : ∀ y, Function.invFun φ y = e.symm y := fun y ↦ by
    apply e.injective; rw [e.apply_symm_apply, ← he_eq]
    exact Function.invFun_eq (⟨e.symm y, he_eq ▸ e.apply_symm_apply y⟩)
  have hpull := map_symm_densityMeasure_eq (q := ρ₁) hρ hπ hH hlog hw hM hγ hcontr
    fun y ↦ div_nonneg (hρ.pos _).le (abs_nonneg _)
  have hdensity_eq : densityMeasure (fun x ↦ ρ₁ (e x) * |(fderiv ℝ e x).det|) =
      densityMeasure ρ := by
    rw [densityMeasure_def, densityMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr] with x hx
    have hdet_ne : |(fderiv ℝ φ x).det| ≠ 0 := (abs_pos.2 hx.2.ne').ne'
    have hinv_x : Function.invFun φ (e x) = x := by rw [hinv_eq, e.symm_apply_apply]
    have hinv_x' : Function.invFun (⇑e) (e x) = x := by rw [← he_eq] at hinv_x; exact hinv_x
    dsimp only [ρ₁]; rw [pushforwardDensity_def]; dsimp only
    rw [show popLimitMap (rkhsKernel H₀) ρ π β M γ = ⇑e from he_eq.symm, hinv_x', he_eq,
      div_mul_cancel₀ _ hdet_ne]
  dsimp only at hpull; rw [hdensity_eq] at hpull
  calc (densityMeasure ρ).map φ
      = (densityMeasure ρ).map e.toMeasurableEquiv := by rw [← he_eq]; rfl
    _ = ((densityMeasure ρ₁).map e.toMeasurableEquiv.symm).map e.toMeasurableEquiv := by
        rw [hpull]
    _ = densityMeasure ρ₁ := by
        rw [Measure.map_map e.toMeasurableEquiv.measurable e.toMeasurableEquiv.symm.measurable]
        simp

/-- Integral of `g` against the pushforward `(densityMeasure ρ).map (popLimitMap ...)` equals the
`densityMeasure ρ`-integral of `g ∘ popLimitMap ...`. -/
theorem integral_map_popLimitMap {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y, g y ∂((densityMeasure ρ).map (popLimitMap (rkhsKernel H₀) ρ π β M γ)) =
      ∫ x, g (popLimitMap (rkhsKernel H₀) ρ π β M γ x) ∂(densityMeasure ρ) := by
  let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      popLimitMap (rkhsKernel H₀) ρ π β M γ :=
    funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x
  simpa [← he_eq] using MeasureTheory.integral_map_equiv e.toMeasurableEquiv g

/-- Pushforward Rényi divergence change-of-variables identity (`iclr2023_conference.tex:674-681`):
$\exp(\beta D_{\beta+1}(\phi_\# \rho \mid \pi)) - \exp(\beta D_{\beta+1}(\rho \mid \pi)) =
\int (\rho/\pi)^\beta(x)
(\exp(\beta(\log(\pi(x)/\pi(\phi(x))) - \log|\det \mathrm{D}\phi(x)|)) - 1)\, d\rho(x)$. -/
theorem exp_mul_renyiDiv_popLimitMap_eq {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    (hβ_gt : -1 < β) (hβ_ne : β ≠ 0)
    (hint_old : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x))
    (hπ_int : Integrable (fun x ↦
      (ρ x / (π (popLimitMap (rkhsKernel H₀) ρ π β M γ x) *
        |(fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x).det|)) ^ β * ρ x)) :
    let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
    let μ_next := (densityMeasure ρ).map φ
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        μ_next (densityMeasure π)).toReal) -
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) (densityMeasure π)).toReal) =
      ∫ x, (ρ x / π x) ^ β * (Real.exp (β * (Real.log (π x / π (φ x)) -
        Real.log |(fderiv ℝ φ x).det|)) - 1) ∂(densityMeasure ρ) := by
  intro φ μ_next
  have := hρ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
    funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x
  let ν_pull := (densityMeasure π).map e.toMeasurableEquiv.symm
  have hprob_pull : IsProbabilityMeasure ν_pull :=
    (Measure.isProbabilityMeasure_map_iff e.toMeasurableEquiv.symm.measurable.aemeasurable).2
      inferInstance
  have hdiv_eq : InformationTheory.renyiDiv (ENNReal.ofReal (β + 1)) μ_next (densityMeasure π) =
      InformationTheory.renyiDiv (ENNReal.ofReal (β + 1)) (densityMeasure ρ) ν_pull := by
    have hinv := InformationTheory.renyiDiv_map_measurableEquiv
      (μ := densityMeasure ρ) (ν := ν_pull) (ENNReal.ofReal (β + 1)) e.toMeasurableEquiv
    have hmap_ν : ν_pull.map e.toMeasurableEquiv = densityMeasure π := by
      dsimp only [ν_pull]
      rw [Measure.map_map e.toMeasurableEquiv.measurable e.toMeasurableEquiv.symm.measurable]
      simp
    rwa [hmap_ν, show (densityMeasure ρ).map e.toMeasurableEquiv = μ_next from
      by change (densityMeasure ρ).map e = μ_next; rw [he_eq]] at hinv
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ π (φ x) * |(fderiv ℝ φ x).det|
  have hν_eq : ν_pull = densityMeasure q := by
    have h0 := map_symm_densityMeasure_eq hρ hπ hH hlog hw hM hγ hcontr fun x ↦ (hπ.pos x).le
    dsimp only at h0
    rwa [show (fun x ↦ π (e x) * |(fderiv ℝ e x).det|) = q from by ext x; rw [he_eq]] at h0
  have hq_meas : Measurable q :=
    (hπ.measurable.comp (he_eq ▸ e.continuous.measurable)).mul
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ)))
  have hq_pos_ae : ∀ᵐ x ∂volume, 0 < q x := by
    filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr] with x hx
    exact mul_pos (hπ.pos (φ x)) (abs_pos.2 hx.2.ne')
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ mul_nonneg (hπ.pos (φ x)).le (abs_nonneg _)
  have hac_pull : densityMeasure ρ ≪ ν_pull := by
    rw [hν_eq, densityMeasure_def, densityMeasure_def]
    exact (withDensity_absolutelyContinuous volume _).trans
      (withDensity_absolutelyContinuous' hq_meas.ennreal_ofReal.aemeasurable
        (hq_pos_ae.mono fun x hx ↦ (ENNReal.ofReal_pos.2 hx).ne'))
  have hα_pos : 0 < β + 1 := by linarith
  have hα_ne1 : β + 1 ≠ 1 := fun h ↦ hβ_ne (by linarith)
  have h0 : ENNReal.ofReal (β + 1) ≠ 0 := (ENNReal.ofReal_pos.2 hα_pos).ne'
  have h1 : ENNReal.ofReal (β + 1) ≠ 1 := fun h ↦
    hα_ne1 (by simpa [hα_pos.le] using congrArg ENNReal.toReal h)
  have : SigmaFinite (densityMeasure ρ) := sigmaFinite_densityMeasure ρ
  have hrn_vol : (densityMeasure ρ).rnDeriv (densityMeasure q) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ρ x / q x) := by
    have h1rn : (densityMeasure ρ).rnDeriv (densityMeasure q) =ᵐ[volume]
        fun x ↦ (ENNReal.ofReal (q x))⁻¹ * (densityMeasure ρ).rnDeriv volume x := by
      rw [densityMeasure_def q]
      exact Measure.rnDeriv_withDensity_right (densityMeasure ρ) volume
        hq_meas.ennreal_ofReal.aemeasurable
        (hq_pos_ae.mono fun x hx ↦ (ENNReal.ofReal_pos.2 hx).ne')
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    have h2rn : (densityMeasure ρ).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (ρ x) :=
      densityMeasure_def ρ ▸ Measure.rnDeriv_withDensity volume hρ.measurable.ennreal_ofReal
    filter_upwards [h1rn, h2rn, hq_pos_ae] with x hx1 hx2 hqx
    rw [hx1, hx2, ← ENNReal.ofReal_inv_of_pos hqx,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hqx.le), div_eq_inv_mul]
  have hhell_pull :
      InformationTheory.hellingerIntegral (β + 1) (densityMeasure ρ) ν_pull =
        ENNReal.ofReal (∫ x, (ρ x / q x) ^ β * ρ x) := by
    rw [InformationTheory.hellingerIntegral_of_pos_of_ac hα_pos hac_pull, hν_eq,
      densityMeasure_def]
    have hcongr : (fun x ↦ (densityMeasure ρ).rnDeriv
        (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) x ^ (β + 1)) =ᵐ[
        volume.withDensity (fun y ↦ ENNReal.ofReal (q y))]
        fun x ↦ ENNReal.ofReal ((ρ x / q x) ^ (β + 1)) := by
      refine (withDensity_absolutelyContinuous volume _).ae_eq ?_
      rw [← densityMeasure_def q]
      filter_upwards [hrn_vol, hq_pos_ae] with x hx hqx
      rw [hx, ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hρ.pos x).le hqx.le) hα_pos.le]
    have hg : Measurable (fun x ↦ ENNReal.ofReal ((ρ x / q x) ^ (β + 1))) :=
      ((hρ.measurable.div hq_meas).pow_const (β + 1)).ennreal_ofReal
    rw [lintegral_congr_ae hcongr,
      lintegral_withDensity_eq_lintegral_mul₀ hq_meas.ennreal_ofReal.aemeasurable hg.aemeasurable]
    have hfun : ((fun x ↦ ENNReal.ofReal (q x)) *
        fun x ↦ ENNReal.ofReal ((ρ x / q x) ^ (β + 1))) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal ((ρ x / q x) ^ β * ρ x) := by
      filter_upwards [hq_pos_ae] with x hqx
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq_nonneg x)]
      congr 1
      rw [Real.rpow_add (div_pos (hρ.pos x) hqx), Real.rpow_one]
      field_simp [hqx.ne']
    rw [lintegral_congr_ae hfun, ofReal_integral_eq_lintegral_ofReal hπ_int]
    exact ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (div_nonneg (hρ.pos x).le (hq_nonneg x)) _) (hρ.pos x).le
  have hexp_next : Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      μ_next (densityMeasure π)).toReal) = ∫ x, (ρ x / q x) ^ β * ρ x := by
    rw [hdiv_eq]
    have hexp := InformationTheory.exp_mul_renyiDiv (μ := densityMeasure ρ) (ν := ν_pull)
      h0 h1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα_pos.le, add_sub_cancel_right, hhell_pull] at hexp
    have hint_pos : 0 < ∫ x, (ρ x / q x) ^ β * ρ x := by
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦
        mul_nonneg (Real.rpow_nonneg (div_nonneg (hρ.pos x).le (hq_nonneg x)) _)
          (hρ.pos x).le) hπ_int]
      have hcomp : volume (Function.support (fun x ↦ (ρ x / q x) ^ β * ρ x))ᶜ = 0 :=
        ae_iff.1 (hq_pos_ae.mono fun x hqx ↦ by
          simp only [Function.mem_support, ne_eq]
          exact (mul_pos (Real.rpow_pos_of_pos (div_pos (hρ.pos x) hqx) _) (hρ.pos x)).ne')
      by_contra hle; push Not at hle
      have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        rw [← union_compl_self (Function.support (fun x ↦ (ρ x / q x) ^ β * ρ x))]
        exact measure_union_null (nonpos_iff_eq_zero.1 hle) hcomp
      exact (isOpen_univ.measure_pos volume univ_nonempty).ne' huniv
    have hne_top : InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) ν_pull ≠ ∞ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top] at hexp
      rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
      · rw [EReal.coe_mul_top_of_neg hneg, EReal.exp_bot,
          eq_comm, ENNReal.ofReal_eq_zero] at hexp
        linarith
      · rw [EReal.coe_mul_top_of_pos hpos, EReal.exp_top] at hexp
        exact absurd hexp.symm ENNReal.ofReal_ne_top
    rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_mul, EReal.exp_coe] at hexp
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hint_pos.le] using
      congrArg ENNReal.toReal hexp
  have hexp_old : Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π)).toReal) = ∫ x, (ρ x / π x) ^ β * ρ x :=
    exp_mul_renyiDiv_densityMeasure hρ hπ hβ_gt hβ_ne hint_old
  rw [hexp_next, hexp_old, ← integral_sub hπ_int hint_old,
    integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
  refine integral_congr_ae ?_
  filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr] with x hx
  have hdet_pos : 0 < |(fderiv ℝ φ x).det| := abs_pos.2 hx.2.ne'
  have hdiv_eq_exp : (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β =
      (ρ x / π x) ^ β * Real.exp (β * (Real.log (π x / π (φ x)) -
        Real.log |(fderiv ℝ φ x).det|)) := by
    have hr1 : ρ x / (π (φ x) * |(fderiv ℝ φ x).det|) =
        (ρ x / π x) * (π x / (π (φ x) * |(fderiv ℝ φ x).det|)) := by
      field_simp [(hπ.pos x).ne', (hπ.pos (φ x)).ne', hdet_pos.ne']
    rw [hr1, Real.mul_rpow (div_pos (hρ.pos x) (hπ.pos x)).le
      (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)).le]
    congr 1
    rw [Real.rpow_def_of_pos (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)), mul_comm]
    congr 2
    rw [Real.log_div (hπ.pos x).ne' (mul_pos (hπ.pos (φ x)) hdet_pos).ne',
      Real.log_mul (hπ.pos (φ x)).ne' hdet_pos.ne',
      Real.log_div (hπ.pos x).ne' (hπ.pos (φ x)).ne']
    ring
  change (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x - (ρ x / π x) ^ β * ρ x =
    ρ x • ((ρ x / π x) ^ β * (Real.exp (β * (Real.log (π x / π (φ x)) -
      Real.log |(fderiv ℝ φ x).det|)) - 1))
  rw [hdiv_eq_exp, smul_eq_mul]; ring

/-- Pushforward Rényi divergence change-of-variables identity (`iclr2023_conference.tex:674-681`)
specialized to the subcritical negative-order regime `-1 < β < 0`. -/
theorem exp_mul_renyiDiv_popLimitMap_eq_of_neg {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    (hβ_gt : -1 < β) (hβ_neg : β < 0)
    (hπ_int : Integrable (fun x ↦
      (ρ x / (π (popLimitMap (rkhsKernel H₀) ρ π β M γ x) *
        |(fderiv ℝ (popLimitMap (rkhsKernel H₀) ρ π β M γ) x).det|)) ^ β * ρ x)) :
    let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
    let μ_next := (densityMeasure ρ).map φ
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        μ_next (densityMeasure π)).toReal) -
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) (densityMeasure π)).toReal) =
      ∫ x, (ρ x / π x) ^ β * (Real.exp (β * (Real.log (π x / π (φ x)) -
        Real.log |(fderiv ℝ φ x).det|)) - 1) ∂(densityMeasure ρ) :=
  exp_mul_renyiDiv_popLimitMap_eq hρ hπ hH hlog hw hM hγ hcontr hβ_gt hβ_neg.ne
    (integrable_rpow_ratio_mul_of_nonpos hρ hπ hβ_gt hβ_neg.le) hπ_int

end ContractionAndPushforward

end Papers.arxiv_2210_00462
