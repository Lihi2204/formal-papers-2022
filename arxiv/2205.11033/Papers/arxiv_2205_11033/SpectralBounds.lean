module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_11033.SpectralLemmas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Gradient Dual-Norm Bounds and Step-Regularity Curvature Bounds

This module formalizes under standard Lean axioms the gradient dual-norm lower bounds, the
sharp sublevel counterexample outside $\mathcal{Q}_\rho$, the dual-curvature lower bounds under
`IsAnmStepRegular`, and the regularized metric sandwich Rayleigh bounds from Section 4 (Lemmas 12
and 13) of Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global Linear Rate and
Momentum Interpretation* (`arXiv:2205.11033v1`).

## Main declarations

- `Papers.arxiv_2205_11033.quadNormSq_regInvMatrix_gradient_ge_condConstAt`,
  `Papers.arxiv_2205_11033.condConstAt_mul_quadNormSq_pinv_ge_condConst`,
  `Papers.arxiv_2205_11033.quadNormSq_regInvMatrix_gradient_ge_condConst`, and
  `Papers.arxiv_2205_11033.exists_not_condConstAt_ge_condConst_outside_levelSet`: gradient
  quadratic-form lower bounds in terms of $\xi(x)$ and $\xi$, together with a smooth convex
  counterexample outside $\mathcal{Q}_\rho$.
- `Papers.arxiv_2205_11033.minPosEigenvalue_dualCurvMatrix_eq_condConstAt`,
  `Papers.arxiv_2205_11033.quadNormSq_dualCurvMatrix_sub_ge_minPosEigenvalue`, and
  `Papers.arxiv_2205_11033.quadNormSq_dualCurvMatrix_sub_ge_condConstAt`: dual-curvature lower
  bounds on consecutive iterate differences under `IsAnmStepRegular`.
- `Papers.arxiv_2205_11033.posDef_sqrt_regInvMatrix_mul_mul_sqrt` and
  `Papers.arxiv_2205_11033.quadNormSq_regInvMatrix_mul_ge_minEigenvalue`: positive definiteness
  and Rayleigh lower bound for the regularized metric sandwich
  $\mathbf{K}(x)^{1/2} G \mathbf{K}(x)^{1/2}$.

## Source correspondence

- Section 4, Lemma 12 (`\label{als:an:lem:12}`, Equation (47)
  `\label{als:an:47}`): `quadNormSq_regInvMatrix_gradient_ge_condConstAt`,
  `condConstAt_mul_quadNormSq_pinv_ge_condConst`, `quadNormSq_regInvMatrix_gradient_ge_condConst`,
  `exists_not_condConstAt_ge_condConst_outside_levelSet`.
- Section 4, Lemma 13 (`\label{als:an:lem:13}`, Equation (50) `\label{als:an:50}`):
  `minPosEigenvalue_dualCurvMatrix_eq_condConstAt`,
  `quadNormSq_dualCurvMatrix_sub_ge_minPosEigenvalue`,
  `quadNormSq_dualCurvMatrix_sub_ge_condConstAt`.

## Formalization Notes

- In `arXiv:2205.11033v1`, Lemma 12 (`\label{als:an:lem:12}`, Equation (47)) states
  $\|\nabla f(x)\|_{\mathbf{K}(x)}^2 \ge \xi(x) \|\nabla f(x)\|_{\mathbf{H}^\dagger(x)}^2 \ge
  \xi \|\nabla f(x)\|_{\mathbf{H}^\dagger(x)}^2$ for all $x \in \mathbb{R}^n$, whereas
  $\xi = \min_{z \in \mathcal{Q}_\rho} \xi(z)$ in Equation (39) minimizes $\xi(z)$ only over the
  sublevel set $\mathcal{Q}_\rho$. While the first inequality holds for every $x \in \mathbb{R}^n$
  (`quadNormSq_regInvMatrix_gradient_ge_condConstAt`), the second inequality requires
  $x \in \mathcal{Q}_\rho$: when the Hessian decreases outside $\mathcal{Q}_\rho$ (for instance
  $f(t) = \sqrt{1 + t^2} + \frac{1}{2} t^2$ on $\mathbb{R}^1$), one can have $\xi(x) < \xi$ and
  strict reversal of the second inequality at $x \notin \mathcal{Q}_\rho$ even under all standing
  convexity, smoothness, minimizer-existence, relative smoothness/convexity, and gradient-range
  assumptions; see `exists_not_condConstAt_ge_condConst_outside_levelSet`. Restricting the second
  inequality to $x \in \mathcal{Q}_\rho$ yields `condConstAt_mul_quadNormSq_pinv_ge_condConst` and
  `quadNormSq_regInvMatrix_gradient_ge_condConst`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Gradient quadratic-form lower bounds and smooth convex counterexample outside `levelSet`
-/

/-- Pointwise gradient lower bound (valid for every `x : EuclideanSpace ℝ (Fin n)`): under
`(hessianMatrix f x).PosSemidef`, `G.PosDef`, `0 < ρ`, and `IsGradInHessianRange f`,
`quadNormSq (regInvMatrix f G ρ x) (gradient f x) ≥
condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x)`. -/
theorem quadNormSq_regInvMatrix_gradient_ge_condConstAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ)
    (hrange : IsGradInHessianRange f) :
    quadNormSq (regInvMatrix f G ρ x) (gradient f x) ≥
      condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x) := by
  let H := hessianMatrix f x
  let K := regInvMatrix f G ρ x
  let g := gradient f x
  let M₁ := CFC.sqrt H * K * CFC.sqrt H
  let v := (CFC.sqrt H.pinv).toEuclideanLin g
  have hproj : (CFC.sqrt H).toEuclideanLin v = g := by
    simpa only [v, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      toEuclideanLin_sqrt_mul_sqrt_pinv_of_mem_range hH (isGradInHessianRange_iff.mp hrange x)
  have hv_M₁ : v ∈ LinearMap.range M₁.toEuclideanLin := by
    rw [← range_hessianMatrix_eq_range_sqrt_mul_regInvMatrix hH hG hρ,
      ← range_toEuclideanLin_sqrt_pinv_of_posSemidef hH]
    exact ⟨g, rfl⟩
  have hray := minPosEigenvalue_mul_norm_sq_le_of_mem_range
    (posSemidef_sqrt_hessianMatrix_mul_regInvMatrix hH hG hρ) hv_M₁
  have hv_norm : ‖v‖ ^ 2 = quadNormSq H.pinv g :=
    norm_sq_sqrt_toEuclideanLin (posSemidef_pinv_of_posSemidef hH) g
  have hM₁_quad : quadNormSq M₁ v = quadNormSq K g := by
    dsimp only [M₁]; rw [quadNormSq_sqrt_mul_mul_sqrt, hproj]
  rwa [← condConstAt_eq_minPosEigenvalue hH hG hρ, hv_norm, hM₁_quad] at hray

/-- Under convexity, twice differentiability, `G.PosDef`, `0 < ρ`, and `x ∈ levelSet f G L ρ x₀ y₀`,
`condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x) ≥
condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x)`. -/
theorem condConstAt_mul_quadNormSq_pinv_ge_condConst {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    {x₀ y₀ x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hG : G.PosDef) (hρ : 0 < ρ)
    (hx : x ∈ levelSet f G L ρ x₀ y₀) :
    condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x) ≥
      condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x) :=
  mul_le_mul_of_nonneg_right
    (condConst_le_condConstAt (fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)) hG hρ hx)
    (quadNormSq_nonneg_of_posSemidef
      (posSemidef_pinv_of_posSemidef (posSemidef_hessianMatrix hconv hdf (hdg x))) (gradient f x))

/-- Under convexity, twice differentiability, `G.PosDef`, `0 < ρ`, `IsGradInHessianRange f`, and
`x ∈ levelSet f G L ρ x₀ y₀`,
`quadNormSq (regInvMatrix f G ρ x) (gradient f x) ≥
condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x)`. -/
theorem quadNormSq_regInvMatrix_gradient_ge_condConst {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ}
    {x₀ y₀ x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hG : G.PosDef) (hρ : 0 < ρ)
    (hrange : IsGradInHessianRange f) (hx : x ∈ levelSet f G L ρ x₀ y₀) :
    quadNormSq (regInvMatrix f G ρ x) (gradient f x) ≥
      condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x) :=
  (condConstAt_mul_quadNormSq_pinv_ge_condConst hconv hdf hdg hG hρ hx).trans
    (quadNormSq_regInvMatrix_gradient_ge_condConstAt
      (posSemidef_hessianMatrix hconv hdf (hdg x)) hG hρ hrange)

private noncomputable def pseudoHuberQuadObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (1 + (x 0) ^ 2) + (1 / 2 : ℝ) * (x 0) ^ 2

private lemma hasDerivAt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
  ((hasDerivAt_const t (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 t)).congr_deriv (zero_add _)

private lemma hasGradientAt_pseudoHuberQuadObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt pseudoHuberQuadObj
      ((x 0 / Real.sqrt (1 + (x 0) ^ 2) + x 0) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  have hcoord : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v; simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hlin]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hpos : 0 < 1 + (x 0) ^ 2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
    simpa using hasDerivAt_pow 2 (x 0)
  have h1d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * s ^ 2)
      (x 0 / Real.sqrt (1 + (x 0) ^ 2) + x 0) (x 0) := by
    refine (((hasDerivAt_one_add_sq (x 0)).sqrt hpos.ne').add
      (hsq.const_mul (1 / 2 : ℝ))).congr_deriv ?_
    have hne : Real.sqrt (1 + (x 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  exact HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h1d hcoord

private lemma hasFDerivAt_gradient_pseudoHuberQuadObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (gradient pseudoHuberQuadObj)
      ((1 / ((1 + (x 0) ^ 2) * Real.sqrt (1 + (x 0) ^ 2)) + 1) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have hpos : 0 < 1 + (x 0) ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + (x 0) ^ 2) := Real.sqrt_pos.mpr hpos
  have hquot : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
      ((1 * Real.sqrt (1 + (x 0) ^ 2) - x 0 * ((2 * x 0) / (2 * Real.sqrt (1 + (x 0) ^ 2)))) /
        Real.sqrt (1 + (x 0) ^ 2) ^ 2) (x 0) :=
    (hasDerivAt_id (x 0)).div ((hasDerivAt_one_add_sq (x 0)).sqrt hpos.ne') hspos.ne'
  have h1d : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2) + s)
      (1 / ((1 + (x 0) ^ 2) * Real.sqrt (1 + (x 0) ^ 2)) + 1) (x 0) := by
    refine (hquot.add (hasDerivAt_id (x 0))).congr_deriv ?_
    have hsq_sqrt : Real.sqrt (1 + (x 0) ^ 2) ^ 2 = 1 + (x 0) ^ 2 := Real.sq_sqrt hpos.le
    have hne1 : 1 + (x 0) ^ 2 ≠ 0 := hpos.ne'
    have hne2 : Real.sqrt (1 + (x 0) ^ 2) ≠ 0 := hspos.ne'
    rw [hsq_sqrt]; field_simp [hne1, hne2]; nlinarith [hsq_sqrt]
  have hcomp : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (z 0 / Real.sqrt (1 + (z 0) ^ 2) + z 0) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      ((1 / ((1 + (x 0) ^ 2) * Real.sqrt (1 + (x 0) ^ 2)) + 1) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    refine ((h1d.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
    ext v i; fin_cases i; simp [EuclideanSpace.single, mul_comm]
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ (hasGradientAt_pseudoHuberQuadObj z).gradient)

private lemma minPosEigenvalue_smul_one_fin1 {c : ℝ} (hc : 0 < c) :
    minPosEigenvalue (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c := by
  have hspec : spectrum ℝ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = {c} := by
    ext μ
    simp only [spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    exact ⟨fun hnot ↦ by by_contra hne; exact hnot (isUnit_smul_one_matrix (sub_ne_zero.mpr hne)),
      by rintro rfl; rw [sub_self, zero_smul]; exact not_isUnit_zero⟩
  have hset : {μ ∈ spectrum ℝ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) | 0 < μ} = {c} := by
    ext μ; simp only [Set.mem_ofPred_eq, hspec, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hc⟩⟩
  rw [minPosEigenvalue_def, hset]
  simp

private lemma cfcSqrt_one_inv_fin1 :
    (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsq : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    (CFC.sqrt_eq_iff (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      Matrix.PosDef.one.posSemidef.nonneg Matrix.PosDef.one.posSemidef.nonneg).mpr
      (Matrix.one_mul 1)
  rw [hsq]
  exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma pseudoHuberQuad_relSmoothConvex :
    IsRelSmoothConvexOn pseudoHuberQuadObj Set.univ (1 / 2) 2 := by
  rw [isRelSmoothConvexOn_iff]
  refine ⟨by norm_num, by norm_num, fun u _ v _ ↦ ?_⟩
  let c := fun z : EuclideanSpace ℝ (Fin 1) ↦
    1 / ((1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2)) + 1
  have hH_eq : hessianMatrix pseudoHuberQuadObj v = c v • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hessianMatrix_def, (hasFDerivAt_gradient_pseudoHuberQuadObj v).fderiv, map_smul]
    change c v • (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm 1 = _; rw [map_one]
  have hgrad_inner : ⟪gradient pseudoHuberQuadObj v, u - v⟫_ℝ =
      (v 0 / Real.sqrt (1 + (v 0) ^ 2) + v 0) * (u 0 - v 0) := by
    rw [(hasGradientAt_pseudoHuberQuadObj v).gradient, real_inner_smul_left]
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hquad_hess : quadNormSq (hessianMatrix pseudoHuberQuadObj v) (u - v) =
      c v * (u 0 - v 0) ^ 2 := by
    rw [hH_eq, quadNormSq_smul_left, quadNormSq_one, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply]; simp [sq]
  rw [hgrad_inner, hquad_hess]; simp only [pseudoHuberQuadObj]
  let A := Real.sqrt (1 + (u 0) ^ 2); let B := Real.sqrt (1 + (v 0) ^ 2)
  have hA2 : A ^ 2 = 1 + (u 0) ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 1 + (v 0) ^ 2 := Real.sq_sqrt (by positivity)
  have hB1 : 1 ≤ B := by
    simpa [B] using Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 0)] : (1 : ℝ) ≤ 1 + (v 0) ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hAB_ge : 1 - u 0 * v 0 ≤ A * B := by
    by_cases hsign : 1 - u 0 * v 0 ≤ 0
    · linarith [mul_pos hA_pos hB_pos]
    · have hsq_le : (1 - u 0 * v 0) ^ 2 ≤ (A * B) ^ 2 := by
        rw [mul_pow, hA2, hB2]; nlinarith [sq_nonneg (u 0 + v 0)]
      nlinarith [mul_pos hA_pos hB_pos]
  have hden_ge2 : 2 ≤ B * (A * B + 1 + u 0 * v 0) := by nlinarith
  have hden_pos : 0 < B * (A * B + 1 + u 0 * v 0) := by linarith
  have hbreg_sqrt : A - B - (v 0 / B) * (u 0 - v 0) =
      (u 0 - v 0) ^ 2 / (B * (A * B + 1 + u 0 * v 0)) := by
    rw [eq_div_iff hden_pos.ne']; have hB_ne : B ≠ 0 := hB_pos.ne'
    field_simp [hB_ne]; nlinarith [hA2, hB2]
  have hbreg_nonneg : 0 ≤ A - B - (v 0 / B) * (u 0 - v 0) := by rw [hbreg_sqrt]; positivity
  have hbreg_le_half : A - B - (v 0 / B) * (u 0 - v 0) ≤ (1 / 2 : ℝ) * (u 0 - v 0) ^ 2 := by
    rw [hbreg_sqrt, div_le_iff₀ hden_pos]; nlinarith [sq_nonneg (u 0 - v 0)]
  have h1 : 1 ≤ 1 + (v 0) ^ 2 := by linarith [sq_nonneg (v 0)]
  have hprod1 : 1 ≤ (1 + (v 0) ^ 2) * B := by nlinarith
  have hdiv_pos : 0 < 1 / ((1 + (v 0) ^ 2) * B) := by positivity
  have hc_gt1 : 1 < c v := by dsimp only [c]; linarith
  have hc_le2 : c v ≤ 2 := by
    dsimp only [c]; linarith [div_le_one_of_le₀ hprod1 (by positivity)]
  change A + (1 / 2) * (u 0) ^ 2 ≤
      B + (1 / 2) * (v 0) ^ 2 + (v 0 / B + v 0) * (u 0 - v 0) + (2 / 2) * (c v * (u 0 - v 0) ^ 2) ∧
    B + (1 / 2) * (v 0) ^ 2 + (v 0 / B + v 0) * (u 0 - v 0) +
        ((1 / 2) / 2) * (c v * (u 0 - v 0) ^ 2) ≤
      A + (1 / 2) * (u 0) ^ 2
  exact ⟨by nlinarith [sq_nonneg (u 0 - v 0)], by nlinarith [sq_nonneg (u 0 - v 0)]⟩

/-- Smooth strongly convex `Fin 1` counterexample showing that the second inequality
`condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x) ≥
condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x)` can fail strictly
for `x ∉ levelSet f G L ρ x₀ y₀`, even when `f` is convex, twice differentiable, bounded below with
a unique global minimizer `xStar`, `x₀ ≠ xStar`, `G = 1` is positive definite, `0 < ρ`,
`(hessianMatrix f z).PosDef` holds everywhere, `IsRelSmoothConvexOn f Set.univ μ L` (hence on
`levelSet`) holds, and `IsGradInHessianRange f` holds. -/
theorem exists_not_condConstAt_ge_condConst_outside_levelSet :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ) (μ L ρ : ℝ)
      (x₀ y₀ xStar x : EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
      BddBelow (Set.range f) ∧ IsMinOn f Set.univ xStar ∧ x₀ ≠ xStar ∧
      G.PosDef ∧ 0 < ρ ∧ (∀ z, (hessianMatrix f z).PosDef) ∧
      IsRelSmoothConvexOn f Set.univ μ L ∧
      IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L ∧
      IsGradInHessianRange f ∧ x ∉ levelSet f G L ρ x₀ y₀ ∧
      condConstAt f G ρ x * quadNormSq (hessianMatrix f x).pinv (gradient f x) <
        condConst f G L ρ x₀ y₀ * quadNormSq (hessianMatrix f x).pinv (gradient f x) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 1) := e₀; let xOut : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have hx₀_0 : x₀ 0 = 1 := he₀_0; have hxOut_0 : xOut 0 = 2 := by simp [xOut, he₀_0]
  have hdf : Differentiable ℝ pseudoHuberQuadObj := fun z ↦
    (hasGradientAt_pseudoHuberQuadObj z).differentiableAt
  have hdg : Differentiable ℝ (gradient pseudoHuberQuadObj) := fun z ↦
    (hasFDerivAt_gradient_pseudoHuberQuadObj z).differentiableAt
  let c : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ 1 / ((1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2)) + 1
  have hc_gt1 : ∀ z, 1 < c z := fun z ↦ by
    dsimp only [c]; have : 0 < 1 / ((1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2)) := by positivity
    linarith
  have hH_eq : ∀ z, hessianMatrix pseudoHuberQuadObj z = c z • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro z; rw [hessianMatrix_def, (hasFDerivAt_gradient_pseudoHuberQuadObj z).fderiv, map_smul]
    change c z • (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm 1 = _; rw [map_one]
  have hHpos : ∀ z, (hessianMatrix pseudoHuberQuadObj z).PosDef := fun z ↦ by
    rw [hH_eq z]; exact Matrix.PosDef.one.smul (zero_lt_one.trans (hc_gt1 z))
  have hconv : ConvexOn ℝ Set.univ pseudoHuberQuadObj := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun z _ ↦ hdf z) (fun z _ ↦ hasFDerivAt_gradient_pseudoHuberQuadObj z) (fun z _ v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg (zero_lt_one.trans (hc_gt1 z)).le (sq_nonneg _)
  have hmin : IsMinOn pseudoHuberQuadObj Set.univ 0 := fun z _ ↦ by
    change Real.sqrt (1 + ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2) +
        (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 ≤
      Real.sqrt (1 + (z 0) ^ 2) + (1 / 2 : ℝ) * (z 0) ^ 2
    rw [PiLp.zero_apply]
    have h1 : 1 ≤ Real.sqrt (1 + (z 0) ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg (z 0)] : (1 : ℝ) ≤ 1 + (z 0) ^ 2)
    have h0 : Real.sqrt (1 + (0 : ℝ) ^ 2) + (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 1 := by norm_num
    rw [h0]; linarith [sq_nonneg (z 0)]
  have hG : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hrel_univ := pseudoHuberQuad_relSmoothConvex
  have hxi_formula : ∀ z, condConstAt pseudoHuberQuadObj 1 1 z = c z / (1 + c z) := fun z ↦ by
    rw [condConstAt_eq_div_minPosEigenvalue
      (posSemidef_hessianMatrix hconv hdf (hdg z)) hG zero_lt_one]
    have hS : (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * hessianMatrix pseudoHuberQuadObj z *
        (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c z • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [cfcSqrt_one_inv_fin1, Matrix.one_mul, Matrix.mul_one, hH_eq z]
    rw [hS, minPosEigenvalue_smul_one_fin1 (zero_lt_one.trans (hc_gt1 z)), one_mul]
  have hRHS_val : pseudoHuberQuadObj x₀ +
      (2 / (2 * 1) : ℝ) * quadNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) (x₀ - x₀) =
      Real.sqrt 2 + 1 / 2 := by
    rw [sub_self, quadNormSq_zero_right, mul_zero, add_zero, pseudoHuberQuadObj, hx₀_0]; norm_num
  have hcond_ge : (5 / 9 : ℝ) ≤ condConst pseudoHuberQuadObj 1 2 1 x₀ x₀ := by
    rw [condConst_def]
    refine le_csInf ⟨condConstAt pseudoHuberQuadObj 1 1 x₀,
      ⟨x₀, self_mem_levelSet _ _ _ _ _ _, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_levelSet_iff hG (by norm_num) zero_lt_one, hRHS_val] at hz
    change Real.sqrt (1 + (z 0) ^ 2) + (1 / 2 : ℝ) * (z 0) ^ 2 ≤ Real.sqrt 2 + 1 / 2 at hz
    have hz_sq : (z 0) ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      have := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (2 : ℝ) < 1 + (z 0) ^ 2); linarith
    have hsqrt_le2 : Real.sqrt (1 + (z 0) ^ 2) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith : 1 + (z 0) ^ 2 ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hprod_le4 : (1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2) ≤ 4 := by
      nlinarith [Real.sqrt_nonneg (1 + (z 0) ^ 2)]
    have hc_ge : (5 / 4 : ℝ) ≤ c z := by
      dsimp only [c]
      have hpos_prod : 0 < (1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2) := by positivity
      have hq : (1 / 4 : ℝ) ≤ 1 / ((1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2)) := by
        rw [div_le_div_iff₀ (by norm_num) hpos_prod]; linarith
      linarith
    rw [hxi_formula z, le_div_iff₀ (by linarith [hc_gt1 z])]; linarith
  have hxOut_notMem : xOut ∉ levelSet pseudoHuberQuadObj 1 2 1 x₀ x₀ := by
    rw [mem_levelSet_iff hG (by norm_num) zero_lt_one, hRHS_val]
    have hLHS : pseudoHuberQuadObj xOut = Real.sqrt 5 + 2 := by
      rw [pseudoHuberQuadObj, hxOut_0]; norm_num
    rw [hLHS]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hsqrt5_ge : 2 ≤ Real.sqrt 5 :=
      (Real.sqrt_sq (by norm_num)).symm.trans_le
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ^ 2 ≤ 5))
    linarith
  have hxi_lt : condConstAt pseudoHuberQuadObj 1 1 xOut <
      condConst pseudoHuberQuadObj 1 2 1 x₀ x₀ := by
    have hsqrt5_gt2 : 2 < Real.sqrt 5 :=
      (Real.sqrt_sq (by norm_num)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5))
    have hc_lt : c xOut < 11 / 10 := by
      have hc_val : c xOut = 1 / (5 * Real.sqrt 5) + 1 := by
        dsimp only [c]; rw [hxOut_0]; ring_nf
      rw [hc_val]
      have hdiv_lt : 1 / (5 * Real.sqrt 5) < (1 / 10 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hxiOut_lt : condConstAt pseudoHuberQuadObj 1 1 xOut < 11 / 21 := by
      rw [hxi_formula xOut, div_lt_iff₀ (by linarith [hc_gt1 xOut])]; linarith
    linarith
  have hquad_pos : 0 < quadNormSq (hessianMatrix pseudoHuberQuadObj xOut).pinv
      (gradient pseudoHuberQuadObj xOut) := by
    have hpinv_pd : (hessianMatrix pseudoHuberQuadObj xOut).pinv.PosDef := by
      rw [Matrix.IsUnit.pinv_eq_inv (hHpos xOut).isUnit]; exact (hHpos xOut).inv
    have hgrad_ne : gradient pseudoHuberQuadObj xOut ≠ 0 := by
      intro h0
      have h0_coord : gradient pseudoHuberQuadObj xOut 0 = 0 := by simp [h0]
      rw [(hasGradientAt_pseudoHuberQuadObj xOut).gradient, PiLp.smul_apply, he₀_0,
        smul_eq_mul, mul_one, hxOut_0] at h0_coord
      have hpos_g : 0 < 2 / Real.sqrt (1 + 2 ^ 2) + 2 := by positivity
      linarith
    exact quadNormSq_pos_of_posDef hpinv_pd hgrad_ne
  refine ⟨pseudoHuberQuadObj, 1, 1 / 2, 2, 1, x₀, x₀, 0, xOut, hconv, hdf, hdg,
    bddBelow_range_of_isMinOn hmin, hmin, ?_, hG, zero_lt_one, hHpos, hrel_univ,
    hrel_univ.mono (Set.subset_univ _), isGradInHessianRange_of_posDef hHpos, hxOut_notMem,
    mul_lt_mul_of_pos_right hxi_lt hquad_pos⟩
  intro h0; have : x₀ 0 = 0 := by simp [h0]
  linarith [hx₀_0]

/-! ### 2. Dual curvature lower bounds under `IsAnmStepRegular` and regularized Rayleigh bounds -/

/-- Iterate-indexed equality
`minPosEigenvalue ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ (x k) * (CFC.sqrt G)⁻¹) =
condConstAt f G ρ (x k)` for convex twice-differentiable `f`, `G.PosDef`, and `0 < ρ`. -/
theorem minPosEigenvalue_dualCurvMatrix_eq_condConstAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hG : G.PosDef) (hρ : 0 < ρ) :
    minPosEigenvalue ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ (x k) * (CFC.sqrt G)⁻¹) =
      condConstAt f G ρ (x k) := by
  have hH := posSemidef_hessianMatrix hconv hdf (hdg (x k))
  rw [condConstAt_eq_minPosEigenvalue hH hG hρ,
    minPosEigenvalue_regInvMatrix_eq_dualCurvMatrix hH hG hρ]

/-- Under convexity, twice differentiability, `G.PosDef`, `0 < ρ`, and `IsAnmStepRegular f G x`,
every iterate step `k ≥ 1` satisfies
`quadNormSq (dualCurvMatrix f G ρ (x k)) (x k - x (k - 1)) ≥
minPosEigenvalue ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ (x k) * (CFC.sqrt G)⁻¹) *
quadNormSq G (x k - x (k - 1))`. -/
theorem quadNormSq_dualCurvMatrix_sub_ge_minPosEigenvalue {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hG : G.PosDef) (hρ : 0 < ρ)
    (hreg : IsAnmStepRegular f G x) {k : ℕ} (hk : 1 ≤ k) :
    quadNormSq (dualCurvMatrix f G ρ (x k)) (x k - x (k - 1)) ≥
      minPosEigenvalue ((CFC.sqrt G)⁻¹ * dualCurvMatrix f G ρ (x k) * (CFC.sqrt G)⁻¹) *
        quadNormSq G (x k - x (k - 1)) := by
  let d := x k - x (k - 1)
  let H := hessianMatrix f (x k)
  let L_mat := dualCurvMatrix f G ρ (x k)
  let M₂ := (CFC.sqrt G)⁻¹ * L_mat * (CFC.sqrt G)⁻¹
  let v := (CFC.sqrt G).toEuclideanLin d
  have hH : H.PosSemidef := posSemidef_hessianMatrix hconv hdf (hdg (x k))
  have hv_norm : ‖v‖ ^ 2 = quadNormSq G d := norm_sq_sqrt_toEuclideanLin hG.posSemidef d
  have hM₂_quad : quadNormSq M₂ v = quadNormSq L_mat d := by
    dsimp only [v, M₂]; rw [quadNormSq_toEuclideanLin, transpose_cfcSqrt]
    have hcongr : CFC.sqrt G * ((CFC.sqrt G)⁻¹ * L_mat * (CFC.sqrt G)⁻¹) * CFC.sqrt G = L_mat := by
      calc CFC.sqrt G * ((CFC.sqrt G)⁻¹ * L_mat * (CFC.sqrt G)⁻¹) * CFC.sqrt G
          = (CFC.sqrt G * (CFC.sqrt G)⁻¹) * L_mat * ((CFC.sqrt G)⁻¹ * CFC.sqrt G) := by
              simp only [Matrix.mul_assoc]
        _ = L_mat := by
              rw [cfcSqrt_mul_inv_of_posDef hG, inv_cfcSqrt_mul_of_posDef hG, Matrix.one_mul,
                Matrix.mul_one]
    rw [hcongr]
  rcases isAnmStepRegular_iff.mp hreg k hk with hH_pd | hd_range
  · have hM₂_pd : M₂.PosDef := by
      let Y := CFC.sqrt H * (CFC.sqrt G)⁻¹
      let Q := ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + Y * Yᵀ
      have hQ_pd : Q.PosDef := by
        dsimp only [Q, Y]; rw [self_mul_transpose_sqrt_hessian_inv_sqrt f (x k) hG]
        exact posDef_inv_smul_one_add_sqrt_hessian_mul_inv hG hρ
      have hY_unit : IsUnit Y :=
        (posDef_cfcSqrt_of_posDef hH_pd).isUnit.mul (posDef_cfcSqrt_of_posDef hG).inv.isUnit
      have hM₂_eq : M₂ = Yᵀ * Q⁻¹ * Y := inv_sqrt_mul_dualCurvMatrix_eq f ρ (x k) hG
      rw [hM₂_eq]
      exact posDef_transpose_mul_mul_of_isUnit hQ_pd.inv hY_unit
    have hray := minEigenvalue_mul_norm_sq_le hM₂_pd.isHermitian v
    rwa [← minPosEigenvalue_eq_minEigenvalue_of_posDef hM₂_pd, hv_norm, hM₂_quad] at hray
  · rw [← hH.range_toEuclideanLin_sqrt] at hd_range
    obtain ⟨u, hu⟩ := hd_range
    let Y := CFC.sqrt H * (CFC.sqrt G)⁻¹
    have hYt : Yᵀ = (CFC.sqrt G)⁻¹ * CFC.sqrt H := by
      dsimp only [Y]
      rw [Matrix.transpose_mul, transpose_cfcSqrt, transpose_inv_cfcSqrt_of_posDef hG]
    have hv_Yt : v ∈ LinearMap.range Yᵀ.toEuclideanLin := by
      refine ⟨u, ?_⟩
      have h1 := congrArg (CFC.sqrt G)⁻¹.toEuclideanLin hu
      have hLHS : (CFC.sqrt G)⁻¹.toEuclideanLin ((CFC.sqrt H).toEuclideanLin u) =
          Yᵀ.toEuclideanLin u := by rw [hYt]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hRHS : (CFC.sqrt G)⁻¹.toEuclideanLin (G.toEuclideanLin d) = v := by
        have hcomp : ((CFC.sqrt G)⁻¹ * G).toEuclideanLin d = v := by rw [inv_cfcSqrt_mul_self hG]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
          hcomp
      rwa [hLHS, hRHS] at h1
    let N := (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + Y * Yᵀ)⁻¹
    have hN_pd : N.PosDef := by
      dsimp only [N, Y]; rw [self_mul_transpose_sqrt_hessian_inv_sqrt f (x k) hG]
      exact (posDef_inv_smul_one_add_sqrt_hessian_mul_inv hG hρ).inv
    have hker : LinearMap.ker N.toEuclideanLin ≤ LinearMap.ker Yᵀ.toEuclideanLin := by
      intro w hw
      have hw0 : w = 0 :=
        (quadNormSq_eq_zero_iff_of_posDef hN_pd).mp
          ((quadNormSq_eq_zero_iff_of_posSemidef hN_pd.posSemidef).mpr (LinearMap.mem_ker.mp hw))
      simp [hw0]
    have hrange_eq : LinearMap.range Yᵀ.toEuclideanLin = LinearMap.range M₂.toEuclideanLin := by
      have hlem6 := range_toEuclideanLin_transpose_eq_transpose_mul_posSemidef_mul
        hN_pd.posSemidef hker
      have hM₂_eq : M₂ = Yᵀ * N * Y := inv_sqrt_mul_dualCurvMatrix_eq f ρ (x k) hG
      rwa [← hM₂_eq] at hlem6
    have hray := minPosEigenvalue_mul_norm_sq_le_of_mem_range
      (posSemidef_inv_sqrt_mul_dualCurvMatrix hG hρ) (hrange_eq ▸ hv_Yt)
    rwa [hv_norm, hM₂_quad] at hray

/-- Under convexity, twice differentiability, `G.PosDef`, `0 < ρ`, and `IsAnmStepRegular f G x`,
every iterate step `k ≥ 1` satisfies
`quadNormSq (dualCurvMatrix f G ρ (x k)) (x k - x (k - 1)) ≥
condConstAt f G ρ (x k) * quadNormSq G (x k - x (k - 1))`. -/
theorem quadNormSq_dualCurvMatrix_sub_ge_condConstAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hG : G.PosDef) (hρ : 0 < ρ)
    (hreg : IsAnmStepRegular f G x) {k : ℕ} (hk : 1 ≤ k) :
    quadNormSq (dualCurvMatrix f G ρ (x k)) (x k - x (k - 1)) ≥
      condConstAt f G ρ (x k) * quadNormSq G (x k - x (k - 1)) := by
  rw [← minPosEigenvalue_dualCurvMatrix_eq_condConstAt x k hconv hdf hdg hG hρ]
  exact quadNormSq_dualCurvMatrix_sub_ge_minPosEigenvalue hconv hdf hdg hG hρ hreg hk

/-- For `(hessianMatrix f x).PosSemidef`, `G.PosDef`, and `0 < ρ`, the regularized metric sandwich
`CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x)` is positive definite. -/
theorem posDef_sqrt_regInvMatrix_mul_mul_sqrt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x)).PosDef := by
  let R := CFC.sqrt (regInvMatrix f G ρ x)
  have hR_unit : IsUnit R :=
    (posDef_cfcSqrt_of_posDef (posDef_regInvMatrix hG hρ hH)).isUnit
  have hcongr : Rᵀ * G * R = R * G * R := by rw [transpose_cfcSqrt]
  rw [← hcongr]
  exact posDef_transpose_mul_mul_of_isUnit hG hR_unit

/-- Rayleigh lower bound for `regInvMatrix f G ρ x * G * regInvMatrix f G ρ x` in terms of
`minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x))`. -/
theorem quadNormSq_regInvMatrix_mul_ge_minEigenvalue {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (regInvMatrix f G ρ x * G * regInvMatrix f G ρ x) v ≥
      minEigenvalue (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x)) *
        quadNormSq (regInvMatrix f G ρ x) v := by
  let K := regInvMatrix f G ρ x
  have hK : K.PosSemidef := posSemidef_regInvMatrix hG hρ hH
  have hRG_symm : (CFC.sqrt K * G * CFC.sqrt K).IsHermitian :=
    (posDef_sqrt_regInvMatrix_mul_mul_sqrt hH hG hρ).isHermitian
  have hcongr : CFC.sqrt K * (CFC.sqrt K * G * CFC.sqrt K) * CFC.sqrt K = K * G * K := by
    calc CFC.sqrt K * (CFC.sqrt K * G * CFC.sqrt K) * CFC.sqrt K
        = (CFC.sqrt K * CFC.sqrt K) * G * (CFC.sqrt K * CFC.sqrt K) := by
            simp only [Matrix.mul_assoc]
      _ = K * G * K := by rw [CFC.sqrt_mul_sqrt_self K hK.nonneg]
  have hw := minEigenvalue_mul_norm_sq_le hRG_symm ((CFC.sqrt K).toEuclideanLin v)
  rw [norm_sq_sqrt_toEuclideanLin hK v] at hw
  rwa [← hcongr, quadNormSq_sqrt_mul_mul_sqrt]

end Papers.arxiv_2205_11033
