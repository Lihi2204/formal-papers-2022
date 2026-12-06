module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v1),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15235.ExponentiatedGradient
public import Papers.arxiv_2205_15235.MainRegret

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Smoothed Filled-In Simplex and `\tilde{O}(T^{22/23})` EG Regret (`arXiv:2205.15235v1`)

This module formalizes the `δ`-smoothed filled-in simplex construction and Appendix B
(`appendix.tex`, , lines 35–44) of Ghai–Lu–Hazan (`arXiv:2205.15235v1`),
stated on the canonical negative Shannon entropy `Convex.negEntropy` from
`PaperLib.Analysis.Convex.SemiconvexSmooth`:

1. **Smoothed domains and `ReparamJacobian` (`algorithm.tex:70`, `appendix.tex:36`)**:
   `smoothedFilledSimplex d δ` (`{x | (∀ i, δ ≤ x i) ∧ ∑ i, x i ≤ 1}`),
   `smoothedPositiveL2Ball d δ` (`{u | (∀ i, 2 √δ ≤ u i) ∧ ∑ i, (u i)^2 ≤ 4}`), and
   `egSmoothedReparam` (`ReparamJacobian d` for `0 < δ` and `d * δ ≤ 1`).
2. **Derivative, Bregman diameter, and `ReparamLipschitz` bounds (`appendix.tex:38-44`)**:
   `quadReparam_lipschitz_on_smoothedPositiveL2Ball`,
   `strongConvexOn_negEntropy_smoothedFilledSimplex`,
   `norm_fderiv_negEntropy_le_smoothedFilledSimplex`,
   `norm_fderiv3_negEntropy_le_smoothedFilledSimplex`,
   `norm_fderiv_quadReparamInv_le_smoothedFilledSimplex`,
   `norm_fderiv2_quadReparamInv_le_smoothedFilledSimplex`,
   `bregmanDivergence_negEntropy_le_smoothedFilledSimplex`,
   `bregmanDivergence_negEntropy_lipschitz_right_smoothedFilledSimplex`, and
   `egSmoothedReparam_lipschitz` (`G = 2 √d δ^{-2}`).
3. **Comparator shrinkage and unsmoothed `\tilde{O}(T^{22/23})` regret (`appendix.tex:36-44`)**:
   `smoothShrink`, `ocoRegret_filledSimplex_le_smoothedFilledSimplex`, and the headline bound
   `smoothed_eg_ogd_regret_le` achieving `O((1 + log T)^{1/3} T^{22/23})` against the full
   unsmoothed `filledSimplex d` at `δ = T^{-1/23}` (`ε = 1 / 23`).
4. **Implicit OMD instantiation (`application.tex:6-19`)**:
   `quadDiagonalReparam` instantiates `DiagonalReparam d` on `smoothedPositiveL2Ball d δ` for
   arbitrary dimension `d` and yields `quadDiagonalReparam_implicit_omd_regret_le` via
   `implicit_omd_regret_le`.

## Main declarations

- `Papers.arxiv_2205_15235.smoothedFilledSimplex`,
  `Papers.arxiv_2205_15235.smoothedPositiveL2Ball`
- `Papers.arxiv_2205_15235.egSmoothedReparam`,
  `Papers.arxiv_2205_15235.egSmoothedReparam_lipschitz`
- `Papers.arxiv_2205_15235.smoothShrink`,
  `Papers.arxiv_2205_15235.ocoRegret_filledSimplex_le_smoothedFilledSimplex`
- `Papers.arxiv_2205_15235.smoothed_eg_ogd_regret_le`
- `Papers.arxiv_2205_15235.quadDiagonalReparam`,
  `Papers.arxiv_2205_15235.quadDiagonalReparam_implicit_omd_regret_le`

## Source correspondence

- `algorithm.tex` (line 70) & `appendix.tex` (, lines 35–44):
  `smoothedFilledSimplex`, `smoothedPositiveL2Ball`, `egSmoothedReparam`,
  `quadReparam_lipschitz_on_smoothedPositiveL2Ball`,
  `strongConvexOn_negEntropy_smoothedFilledSimplex`,
  `norm_fderiv_negEntropy_le_smoothedFilledSimplex`,
  `norm_fderiv3_negEntropy_le_smoothedFilledSimplex`,
  `norm_fderiv_quadReparamInv_le_smoothedFilledSimplex`,
  `norm_fderiv2_quadReparamInv_le_smoothedFilledSimplex`,
  `bregmanDivergence_negEntropy_le_smoothedFilledSimplex`,
  `bregmanDivergence_negEntropy_lipschitz_right_smoothedFilledSimplex`,
  `egSmoothedReparam_lipschitz`, `smoothShrink`,
  `ocoRegret_filledSimplex_le_smoothedFilledSimplex`, `smoothed_eg_ogd_regret_le`.
- `application.tex` (,  instantiated on smoothed
  quadratic reparameterization): `quadDiagonalReparam`,
  `quadDiagonalReparam_implicit_omd_regret_le`.

## Formalization Notes

- `appendix.tex:44` writes "`\eta = \frac{1}{23}` gives an `O(T^{\frac{22}{23}})` regret bound"
  immediately after `\eta = D^{2/3} G_F^{-1} T^{-(20\epsilon+2)/3}`; `\eta = 1/23` is a typo for
  the smoothing exponent `\epsilon = 1/23`.
- `appendix.tex:38` casually attributes logarithmic `T`-dependence to the right-Lipschitz constant
  of `D_R(x ‖ ·)`, whereas `∇_y D_R(x ‖ y)_i = 1 - x_i / y_i` scales as `O(δ⁻¹) = O(T^ε)`; since
  `T^ε ≤ T^{2ε}` for `T ≥ 1`, `G = O(T^{2ε})` holds unchanged, giving
  `O((1 + log T)^{1/3} T^{22/23})` (`\tilde{O}(T^{22/23})`).
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

section CoordinateCalculusHelpers

variable {d : ℕ}

private noncomputable def coordProj (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

@[simp] private lemma coordProj_apply (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordProj d i u = u i := rfl

private abbrev coordMap (d : ℕ) (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ φ (u i))

private abbrev coordSum (d : ℕ) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ρ (x i)

private noncomputable def singleCLM (d : ℕ) (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))

private lemma singleCLM_apply (i : Fin d) (c : ℝ) (j : Fin d) :
    singleCLM d i c j = if j = i then c else 0 := by simp [singleCLM, PiLp.single_apply]

private lemma coordMap_eq_sum (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    coordMap d φ u = ∑ i : Fin d, singleCLM d i (φ (coordProj d i u)) := by
  ext j; simp [singleCLM_apply]

private lemma hasFDerivAt_comp_coordProj {φ : ℝ → ℝ} {c : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (h : HasDerivAt φ c (u i)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (coordProj d i z))
      (c • coordProj d i) u := by
  have hsmul : (ContinuousLinearMap.toSpanSingleton ℝ c).comp (coordProj d i) =
      c • coordProj d i := by ext v; simp [mul_comm]
  simpa only [Function.comp_def, hsmul] using h.hasFDerivAt.comp u (coordProj d i).hasFDerivAt

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, show (x i) ^ 2 = ‖x i‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma sum_abs_mul_le_norm_mul_norm (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |u i| * |v i| ≤ ‖u‖ * ‖v‖ := by
  let uA : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ |u i|)
  let vA : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ |v i|)
  have hEq : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (fun i ↦ |w i|) : EuclideanSpace ℝ (Fin d))‖ = ‖w‖ := fun w ↦ by
    have h2 : ‖(WithLp.toLp 2 (fun i ↦ |w i|) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖w‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ |w i|) : EuclideanSpace ℝ (Fin d)),
      norm_nonneg w]
  have hinner : ⟪uA, vA⟫_ℝ = ∑ i : Fin d, |u i| * |v i| := by
    simp [uA, vA, PiLp.inner_apply, mul_comm]
  rw [← hinner, ← hEq u, ← hEq v]; exact real_inner_le_norm uA vA

private lemma norm_toLp_le_sqrt_mul {g : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i, |g i| ≤ M) : ‖WithLp.toLp 2 g‖ ≤ Real.sqrt d * M := by
  have hsq : ‖WithLp.toLp 2 g‖ ^ 2 ≤ (Real.sqrt d * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖WithLp.toLp 2 g i‖ ^ 2 ≤ ∑ _ : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
      _ = (d : ℝ) * M ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 g), mul_nonneg (Real.sqrt_nonneg d) hM]

private lemma norm_toLp_mul_le {w : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, |w i| ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun i ↦ w i * v i)‖ ≤ M * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (fun i ↦ w i * v i)‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change |w i * v i| ^ 2 ≤ M ^ 2 * ‖v i‖ ^ 2
    rw [abs_mul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ w i * v i)), mul_nonneg hM (norm_nonneg v)]

private lemma isOpen_coordBox {I : Set ℝ} (hI : IsOpen I) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} = ⋂ i, (coordProj d i) ⁻¹' I by
    ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ hI.preimage (coordProj d i).continuous

private lemma isClosed_coordBox {I : Set ℝ} (hI : IsClosed I) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} = ⋂ i, (coordProj d i) ⁻¹' I by
    ext x; simp]
  exact isClosed_iInter fun i ↦ hI.preimage (coordProj d i).continuous

private lemma contDiffOn_coordMap {n : WithTop ℕ∞} {φ : ℝ → ℝ} {I : Set ℝ}
    (hφ : ContDiffOn ℝ n φ I) : ContDiffOn ℝ n (coordMap d φ) {u | ∀ i, u i ∈ I} := by
  rw [funext (coordMap_eq_sum φ)]
  exact ContDiffOn.sum fun i _ ↦ (singleCLM d i).contDiff.comp_contDiffOn
    (hφ.comp (coordProj d i).contDiff.contDiffOn (fun _ hu ↦ hu i))

private lemma contDiffOn_coordSum {n : WithTop ℕ∞} {ρ : ℝ → ℝ} {I : Set ℝ}
    (hρ : ContDiffOn ℝ n ρ I) : ContDiffOn ℝ n (coordSum d ρ) {x | ∀ i, x i ∈ I} :=
  ContDiffOn.sum fun i _ ↦ hρ.comp (coordProj d i).contDiff.contDiffOn (fun _ hx ↦ hx i)

private lemma hasFDerivAt_coordMap {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) :
    HasFDerivAt (coordMap d φ)
      (∑ i : Fin d, (singleCLM d i).comp (φ' (u i) • coordProj d i)) u := by
  rw [funext (coordMap_eq_sum φ)]
  exact HasFDerivAt.fun_sum fun i _ ↦
    (singleCLM d i).hasFDerivAt.comp u (hasFDerivAt_comp_coordProj i (hφ i))

private lemma fderiv_coordMap_apply {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (coordMap d φ) u v = WithLp.toLp 2 (fun i ↦ φ' (u i) * v i) := by
  rw [(hasFDerivAt_coordMap hφ).fderiv]; ext j; simp [singleCLM_apply]

private lemma norm_fderiv_coordMap_le (φ φ' : ℝ → ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, |φ' (u i)| ≤ M) : ‖fderiv ℝ (coordMap d φ) u‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ by
    rw [fderiv_coordMap_apply hφ]; exact norm_toLp_mul_le hM hbound v

private lemma norm_fderiv2_coordMap_le (φ φ' φ'' : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hφ' : ∀ t ∈ I, HasDerivAt φ' (φ'' t) t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, |φ'' (x i)| ≤ M) : ‖fderiv ℝ (fderiv ℝ (coordMap d φ)) x‖ ≤ M := by
  let P : Fin d → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((singleCLM d i).comp (coordProj d i))
  have hev : fderiv ℝ (coordMap d φ) =ᶠ[𝓝 x] fun z ↦ ∑ i, P i (φ' (coordProj d i z)) := by
    filter_upwards [(isOpen_coordBox hI).mem_nhds hx] with z hz
    rw [(hasFDerivAt_coordMap (fun i ↦ hφ (z i) (hz i))).fderiv]
    ext v j; simp [P, singleCLM_apply, mul_comm]
  have hd2 : HasFDerivAt (fun z ↦ ∑ i, P i (φ' (coordProj d i z)))
      (∑ i, (P i).comp (φ'' (x i) • coordProj d i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (P i).hasFDerivAt.comp x (hasFDerivAt_comp_coordProj i (hφ' (x i) (hx i)))
  rw [hev.fderiv_eq, hd2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg u)) fun v ↦ ?_
  rw [show ((∑ i, (P i).comp (φ'' (x i) • coordProj d i)) u) v =
      WithLp.toLp 2 (fun i ↦ (φ'' (x i) * u i) * v i) by
    ext j; simp [P, singleCLM_apply, mul_assoc, mul_comm]]
  exact norm_toLp_mul_le (mul_nonneg hM (norm_nonneg u)) (fun i ↦ by
    rw [abs_mul]; exact mul_le_mul (hbound i) (abs_coord_le_norm u i) (abs_nonneg _) hM) v

private lemma toDual_toLp_eq_sum (w : Fin d → ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w) =
      ∑ i : Fin d, w i • coordProj d i := by
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

private lemma hasGradientAt_coordSum {ρ ρ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) :
    HasGradientAt (coordSum d ρ) (WithLp.toLp 2 (fun i ↦ ρ' (x i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_eq_sum]
  exact HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_comp_coordProj i (hρ i)

private lemma gradient_coordSum {ρ ρ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) :
    gradient (coordSum d ρ) x = WithLp.toLp 2 (fun i ↦ ρ' (x i)) :=
  (hasGradientAt_coordSum hρ).gradient

private lemma fderiv_coordSum_apply {ρ ρ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (coordSum d ρ) x v = ∑ i : Fin d, ρ' (x i) * v i := by
  rw [(hasGradientAt_coordSum hρ).hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

private lemma norm_fderiv_coordSum_le (ρ ρ' : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, |ρ' (x i)| ≤ M) : ‖fderiv ℝ (coordSum d ρ) x‖ ≤ Real.sqrt d * M := by
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, gradient_coordSum hρ]
  exact norm_toLp_le_sqrt_mul hM hbound

private lemma bregmanDivergence_coordSum (ρ ρ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hρ : ∀ i, HasDerivAt ρ (ρ' (y i)) (y i)) :
    bregmanDivergence (coordSum d ρ) x y =
      ∑ i : Fin d, (ρ (x i) - ρ (y i) - ρ' (y i) * (x i - y i)) := by
  rw [bregmanDivergence_def, fderiv_coordSum_apply hρ]
  simp only [coordSum, PiLp.sub_apply, ← Finset.sum_sub_distrib]

private lemma fderiv3_coordSum_apply (ρ ρ' ρ'' ρ''' : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    (hρ'' : ∀ t ∈ I, HasDerivAt ρ'' (ρ''' t) t) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (coordSum d ρ))) x u v w =
      ∑ i : Fin d, ρ''' (x i) * u i * v i * w i := by
  let L₁ : Fin d → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coordProj d i)
  let L₂ : Fin d → ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((L₁ i).comp (coordProj d i))
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ I} := isOpen_coordBox hI
  have hev2 : fderiv ℝ (fderiv ℝ (coordSum d ρ)) =ᶠ[𝓝 x]
      fun z ↦ ∑ i, L₂ i (ρ'' (coordProj d i z)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hev1 : fderiv ℝ (coordSum d ρ) =ᶠ[𝓝 z] fun y ↦ ∑ i, L₁ i (ρ' (coordProj d i y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      ext p; rw [fderiv_coordSum_apply (fun i ↦ hρ (y i) (hy i))]; simp [L₁]
    have hdf : HasFDerivAt (fun y ↦ ∑ i, L₁ i (ρ' (coordProj d i y)))
        (∑ i, (L₁ i).comp (ρ'' (z i) • coordProj d i)) z :=
      HasFDerivAt.fun_sum fun i _ ↦
        (L₁ i).hasFDerivAt.comp z (hasFDerivAt_comp_coordProj i (hρ' (z i) (hz i)))
    rw [hev1.fderiv_eq, hdf.fderiv]; ext p q; simp [L₁, L₂]
  have hdf3 : HasFDerivAt (fun z ↦ ∑ i, L₂ i (ρ'' (coordProj d i z)))
      (∑ i, (L₂ i).comp (ρ''' (x i) • coordProj d i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (L₂ i).hasFDerivAt.comp x (hasFDerivAt_comp_coordProj i (hρ'' (x i) (hx i)))
  rw [hev2.fderiv_eq, hdf3.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, L₂, L₁, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, coordProj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma opNorm3_le_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u v w, |T u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖) : ‖T‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg u)) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hM (norm_nonneg u)) (norm_nonneg v)) fun w ↦ by
          simpa only [Real.norm_eq_abs] using h u v w

private lemma norm_fderiv3_coordSum_le (ρ ρ' ρ'' ρ''' : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    (hρ'' : ∀ t ∈ I, HasDerivAt ρ'' (ρ''' t) t) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, |ρ''' (x i)| ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (coordSum d ρ))) x‖ ≤ M := by
  refine opNorm3_le_bound _ hM fun u v w ↦ ?_
  rw [fderiv3_coordSum_apply ρ ρ' ρ'' ρ''' hI hρ hρ' hρ'' hx u v w]
  calc |∑ i : Fin d, ρ''' (x i) * u i * v i * w i|
      ≤ ∑ i : Fin d, |ρ''' (x i) * u i * v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, (M * ‖u‖) * (|v i| * |w i|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hbound i) (abs_coord_le_norm u i) (abs_nonneg _) hM)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (M * ‖u‖) * ∑ i : Fin d, |v i| * |w i| := (Finset.mul_sum _ _ _).symm
    _ ≤ (M * ‖u‖) * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left
          (sum_abs_mul_le_norm_mul_norm v w) (mul_nonneg hM (norm_nonneg u))
    _ = M * ‖u‖ * ‖v‖ * ‖w‖ := by ring

private lemma strongConvexOn_coordSum {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {I U_I : Set ℝ} (hI : Convex ℝ I) (hUI : IsOpen U_I) (hsub : I ⊆ U_I)
    (hKI : ∀ x ∈ K, ∀ i, x i ∈ I) {ρ ρ' ρ'' : ℝ → ℝ} {m : ℝ}
    (hρ : ∀ t ∈ U_I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ U_I, HasDerivAt ρ' (ρ'' t) t)
    (hm : ∀ t ∈ I, m ≤ ρ'' t) : StrongConvexOn K m (coordSum d ρ) := by
  rw [strongConvexOn_iff_convex,
    show (fun x : EuclideanSpace ℝ (Fin d) ↦ coordSum d ρ x - m / 2 * ‖x‖ ^ 2) =
        fun x ↦ ∑ i : Fin d, (ρ (x i) - m / 2 * (x i) ^ 2) by
      ext x; rw [coordSum, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_sub_distrib]]
  refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let g : ℝ → ℝ := fun t ↦ ρ t - m / 2 * t ^ 2
  have hg1 : ∀ t ∈ U_I, HasDerivAt g (ρ' t - m * t) t := fun t ht ↦
    (hρ t ht).sub (by convert (hasDerivAt_pow 2 t).const_mul (m / 2) using 1; ring)
  have hg2 : ∀ t ∈ U_I, HasDerivAt (deriv g) (ρ'' t - m) t := fun t ht ↦ by
    have hev : deriv g =ᶠ[𝓝 t] fun s ↦ ρ' s - m * s := by
      filter_upwards [hUI.mem_nhds ht] with s hs using (hg1 s hs).deriv
    exact ((hρ' t ht).sub (by simpa using (hasDerivAt_id t).const_mul m)).congr_of_eventuallyEq hev
  exact (convexOn_of_deriv2_nonneg' hI
    (fun t ht ↦ (hg1 t (hsub ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg2 t (hsub ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      rw [(hg2 t (hsub ht)).deriv, sub_nonneg]; exact hm t ht).2 (hKI x hx i) (hKI y hy i) ha hb hab

private lemma norm_sub_le_of_fderiv_le_on_convex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) {g : EuclideanSpace ℝ (Fin d) → F}
    {M : ℝ} (hg_diff : ∀ x ∈ K, DifferentiableAt ℝ g x) (hg_bound : ∀ x ∈ K, ‖fderiv ℝ g x‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) : ‖g x - g y‖ ≤ M * ‖x - y‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y + t • (x - y)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using hK.add_smul_sub_mem hy hx ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (g ∘ γ) (fderiv ℝ g (γ t) (x - y)) (Icc 0 1) t := fun t ht ↦
    ((hg_diff (γ t) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t
      (by simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ g (γ t) (x - y)‖ ≤ M * ‖x - y‖ := fun t ht ↦
    ((fderiv ℝ g (γ t)).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right
      (hg_bound (γ t) (hseg t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa [γ] using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    (right_mem_Icc.mpr zero_le_one)

private lemma bregman_right_lipschitz_coordSum (ρ ρ' ρ'' : ℝ → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ y ∈ K, ∀ i, HasDerivAt ρ (ρ' (y i)) (y i))
    (hρ' : ∀ y ∈ K, ∀ i, HasDerivAt ρ' (ρ'' (y i)) (y i))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ K, ∀ i, |ρ'' (y i) * (y i - x i)| ≤ M)
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
    |bregmanDivergence (coordSum d ρ) x y₁ - bregmanDivergence (coordSum d ρ) x y₂| ≤
      Real.sqrt d * M * ‖y₁ - y₂‖ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ i : Fin d, (ρ (x i) - ρ (y i) - ρ' (y i) * (x i - y i))
  have hg_eq : ∀ y ∈ K, bregmanDivergence (coordSum d ρ) x y = g y :=
    fun y hy ↦ bregmanDivergence_coordSum ρ ρ' x (hρ y hy)
  have hg_deriv : ∀ y ∈ K,
      HasFDerivAt g (∑ i : Fin d, (ρ'' (y i) * (y i - x i)) • coordProj d i) y := fun y hy ↦
    HasFDerivAt.fun_sum fun i _ ↦ by
      have h1 := (hρ y hy i).const_sub (ρ (x i))
      have h2 := (hρ' y hy i).mul (by simpa using (hasDerivAt_id (y i)).const_sub (x i))
      exact hasFDerivAt_comp_coordProj i ((h1.sub h2).congr_deriv (by ring))
  rw [hg_eq y₁ hy₁, hg_eq y₂ hy₂]
  have hnorm : ∀ y ∈ K, ‖fderiv ℝ g y‖ ≤ Real.sqrt d * M := fun y hy ↦ by
    rw [(hg_deriv y hy).fderiv, ← toDual_toLp_eq_sum, LinearIsometryEquiv.norm_map]
    exact norm_toLp_le_sqrt_mul hM (hbound y hy)
  simpa only [Real.norm_eq_abs] using norm_sub_le_of_fderiv_le_on_convex hK
    (fun y hy ↦ (hg_deriv y hy).differentiableAt) hnorm hy₁ hy₂

private lemma fderiv_coordMap_comp_eq_id (φ ψ φ' ψ' : ℝ → ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ i, HasDerivAt ψ (ψ' (φ (u i))) (φ (u i)))
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) (hinv : ∀ i, ψ' (φ (u i)) * φ' (u i) = 1) :
    (fderiv ℝ (coordMap d ψ) (coordMap d φ u)).comp (fderiv ℝ (coordMap d φ) u) =
      ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [fderiv_coordMap_apply hφ, fderiv_coordMap_apply hψ]; ext i; simp [← mul_assoc, hinv i]

private lemma hasDerivAt_quadCoord {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * t) t := by
  convert (hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ) using 1; ring

private lemma hasDerivAt_quadInvCoord {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (s ^ (-(1 / 2 : ℝ))) s := by
  refine ((Real.hasDerivAt_sqrt hs.ne').const_mul 2).congr_deriv ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le, inv_eq_one_div]
  field_simp [(Real.rpow_pos_of_pos hs ((1 : ℝ) / 2)).ne']

private lemma hasDerivAt_quadInvCoord_d1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  convert Real.hasDerivAt_rpow_const (Or.inl hs.ne') using 2; norm_num

private lemma hasDerivAt_negEntCoord {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log s + 1) s := Real.hasDerivAt_mul_log hs.ne'

private lemma hasDerivAt_negEntCoord_d1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ Real.log y + 1) (s⁻¹) s := by
  simpa using (Real.hasDerivAt_log hs.ne').add_const (1 : ℝ)

private lemma hasDerivAt_negEntCoord_d2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(s ^ (-2 : ℝ))) s := by
  convert hasDerivAt_inv hs.ne' using 1; rw [Real.rpow_neg hs.le, Real.rpow_two]

end CoordinateCalculusHelpers

section SmoothedEGAndAppendixB

variable {d : ℕ}

/-- `δ`-smoothed filled-in simplex `{x ∈ ℝ^d | (∀ i, δ ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
@[expose] def smoothedFilledSimplex (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, δ ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1}

/-- `δ`-smoothed positive Euclidean ball `{u ∈ ℝ^d | (∀ i, 2 √δ ≤ u i) ∧ ∑ i, (u i) ^ 2 ≤ 4}`. -/
@[expose] def smoothedPositiveL2Ball (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | (∀ i, 2 * Real.sqrt δ ≤ u i) ∧ ∑ i : Fin d, (u i) ^ 2 ≤ 4}

/-- Inclusion `smoothedFilledSimplex d δ ⊆ filledSimplex d` for `0 ≤ δ`. -/
theorem smoothedFilledSimplex_subset_filledSimplex {δ : ℝ} (hδ : 0 ≤ δ) :
    smoothedFilledSimplex d δ ⊆ filledSimplex d := fun _ hx ↦ ⟨fun i ↦ hδ.trans (hx.1 i), hx.2⟩

private lemma smoothedFilledSimplex_coord_le_one {δ : ℝ} (hδ : 0 ≤ δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ) (i : Fin d) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hδ.trans (hx.1 j)) (Finset.mem_univ i)).trans hx.2

private lemma smoothedPositiveL2Ball_coord_le_two {δ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ smoothedPositiveL2Ball d δ) (i : Fin d) : u i ≤ 2 := by
  have : (u i) ^ 2 ≤ 2 ^ 2 :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (by linarith [hu.2])
  nlinarith [mul_nonneg two_pos.le (Real.sqrt_nonneg δ), hu.1 i]

/-- `smoothedFilledSimplex d δ` is convex. -/
theorem convex_smoothedFilledSimplex (d : ℕ) (δ : ℝ) : Convex ℝ (smoothedFilledSimplex d δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
    change δ ≤ a * x i + b * y i
    linarith [show a * δ + b * δ = δ by rw [← add_mul, hab, one_mul]]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; nlinarith [hx.2, hy.2]

/-- `smoothedFilledSimplex d δ` is compact for `0 ≤ δ`. -/
theorem isCompact_smoothedFilledSimplex {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCompact (smoothedFilledSimplex d δ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isCompact_filledSimplex d).isBounded.subset (smoothedFilledSimplex_subset_filledSimplex hδ))
  rw [show smoothedFilledSimplex d δ = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ici δ} ∩
      {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, x i ≤ 1} by ext x; rfl]
  exact (isClosed_coordBox isClosed_Ici).inter
    (isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, x i)
      continuous_const)

/-- `smoothedPositiveL2Ball d δ` is convex. -/
theorem convex_smoothedPositiveL2Ball (d : ℕ) (δ : ℝ) : Convex ℝ (smoothedPositiveL2Ball d δ) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ ?_, (convex_twoPositiveL2Ball d
    ⟨fun i ↦ (mul_nonneg two_pos.le (Real.sqrt_nonneg δ)).trans (hu.1 i), hu.2⟩
    ⟨fun i ↦ (mul_nonneg two_pos.le (Real.sqrt_nonneg δ)).trans (hv.1 i), hv.2⟩ ha hb hab).2⟩
  have h1 := mul_le_mul_of_nonneg_left (hu.1 i) ha
  have h2 := mul_le_mul_of_nonneg_left (hv.1 i) hb
  change 2 * Real.sqrt δ ≤ a * u i + b * v i
  linarith [show a * (2 * Real.sqrt δ) + b * (2 * Real.sqrt δ) = 2 * Real.sqrt δ by
    rw [← add_mul, hab, one_mul]]

/-- `smoothedPositiveL2Ball d δ` is compact. -/
theorem isCompact_smoothedPositiveL2Ball (d : ℕ) (δ : ℝ) :
    IsCompact (smoothedPositiveL2Ball d δ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_iff_forall_norm_le.mpr ⟨2, fun u hu ↦ by
      have : ‖u‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hu.2
      nlinarith [norm_nonneg u]⟩)
  rw [show smoothedPositiveL2Ball d δ =
      {u : EuclideanSpace ℝ (Fin d) | ∀ i, u i ∈ Ici (2 * Real.sqrt δ)} ∩
        {u : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, (u i) ^ 2 ≤ 4} by ext u; rfl]
  exact (isClosed_coordBox isClosed_Ici).inter
    (isClosed_le (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i, (u i) ^ 2)
      continuous_const)

/-- Jacobian-compatible reparameterization data for smoothed Exponentiated Gradient:
`quadReparam` between `smoothedPositiveL2Ball d δ` and `smoothedFilledSimplex d δ` with
regularizer `Convex.negEntropy` (`0 < δ`, `d * δ ≤ 1`). -/
noncomputable def egSmoothedReparam (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    ReparamJacobian d where
  K := smoothedFilledSimplex d δ
  K' := smoothedPositiveL2Ball d δ
  U := {x | ∀ i, x i ∈ Ioi (δ / 2)}
  U' := {u | ∀ i, u i ∈ Ioi (Real.sqrt δ)}
  R := Convex.negEntropy
  q := quadReparam
  qInv := quadReparamInv
  K_nonempty := ⟨WithLp.toLp 2 (fun _ ↦ δ), fun _ ↦ le_rfl, by simpa using hdδ⟩
  K_compact := isCompact_smoothedFilledSimplex hδ.le
  K_convex := convex_smoothedFilledSimplex d δ
  K'_nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 2 * Real.sqrt δ), fun _ ↦ le_rfl, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (2 * Real.sqrt δ) ^ 2 = 4 * δ by rw [mul_pow, Real.sq_sqrt hδ.le]; ring]; linarith⟩
  K'_compact := isCompact_smoothedPositiveL2Ball d δ
  K'_convex := convex_smoothedPositiveL2Ball d δ
  U_open := isOpen_coordBox isOpen_Ioi
  U'_open := isOpen_coordBox isOpen_Ioi
  K_subset_U := fun _ hx i ↦ lt_of_lt_of_le (half_lt_self hδ) (hx.1 i)
  K'_subset_U' := fun _ hu i ↦ lt_of_lt_of_le (by linarith [Real.sqrt_pos.mpr hδ]) (hu.1 i)
  mapsTo_q := fun u hu ↦ by
    refine ⟨fun i ↦ ?_, ((bijOn_quadReparam_twoPositiveL2Ball d).mapsTo ⟨fun i ↦
      by linarith [Real.sqrt_nonneg δ, hu.1 i], hu.2⟩).2⟩
    have hsq : (2 * Real.sqrt δ) ^ 2 ≤ (u i) ^ 2 := by nlinarith [Real.sqrt_nonneg δ, hu.1 i]
    have h2 : (2 * Real.sqrt δ) ^ 2 = 4 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]; ring
    simp only [quadReparam_apply]; linarith
  mapsTo_qInv := fun x hx ↦
    ⟨fun i ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hx.1 i)) two_pos.le, by
      have hsq : ∀ i : Fin d, (2 * Real.sqrt (x i)) ^ 2 = 4 * x i := fun i ↦ by
        rw [mul_pow, Real.sq_sqrt (hδ.le.trans (hx.1 i))]; ring
      simp only [quadReparamInv_apply, hsq, ← Finset.mul_sum]; linarith [hx.2]⟩
  leftInvOn := fun u hu ↦ by
    ext i; simp only [quadReparamInv_apply, quadReparam_apply]
    rw [show (1 / 4 : ℝ) * (u i) ^ 2 = (u i / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [Real.sqrt_nonneg δ, hu.1 i])]; ring
  rightInvOn := fun x hx ↦ by
    ext i; simp only [quadReparam_apply, quadReparamInv_apply]
    rw [mul_pow, Real.sq_sqrt (hδ.le.trans (hx.1 i))]; ring
  q_contDiffOn := contDiffOn_coordMap
    (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2)).contDiffOn
  qInv_contDiffOn := contDiffOn_coordMap (contDiffOn_const.mul
    (ContDiffOn.sqrt contDiffOn_id fun s (hs : δ / 2 < s) ↦ by change s ≠ 0; linarith))
  R_contDiffOn := by
    rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
        coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def]
    exact contDiffOn_coordSum (contDiffOn_id.mul
      (ContDiffOn.log contDiffOn_id fun s (hs : δ / 2 < s) ↦ by linarith))
  fderiv_qInv_comp_q := fun u hu ↦ by
    have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le (by positivity) (hu.1 i)
    exact fderiv_coordMap_comp_eq_id (fun s ↦ (1 / 4 : ℝ) * s ^ 2) (fun y ↦ 2 * Real.sqrt y)
      (fun s ↦ (1 / 2 : ℝ) * s) (fun y ↦ y ^ (-(1 / 2 : ℝ)))
      (fun i ↦ hasDerivAt_quadInvCoord (mul_pos (by positivity) (sq_pos_of_pos (hu_pos i))))
      (fun _ ↦ hasDerivAt_quadCoord) fun i ↦ by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
          show (1 / 4 : ℝ) * (u i) ^ 2 = (u i / 2) ^ 2 by ring,
          Real.sqrt_sq (by linarith [hu_pos i])]
        field_simp [(hu_pos i).ne']
  fderiv_q_comp_qInv := fun x hx ↦
    fderiv_coordMap_comp_eq_id (fun y ↦ 2 * Real.sqrt y) (fun s ↦ (1 / 4 : ℝ) * s ^ 2)
      (fun y ↦ y ^ (-(1 / 2 : ℝ))) (fun s ↦ (1 / 2 : ℝ) * s)
      (fun _ ↦ hasDerivAt_quadCoord)
      (fun i ↦ hasDerivAt_quadInvCoord (lt_of_lt_of_le hδ (hx.1 i))) fun i ↦ by
        have hxi : 0 < x i := lt_of_lt_of_le hδ (hx.1 i)
        rw [Real.rpow_neg hxi.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hxi).ne']
  hessian_eq_jacInv := fun _ hu ↦
    negEntropy_hessian_comp_quadReparam_jac fun i ↦ lt_of_lt_of_le (by positivity) (hu.1 i)

@[simp] theorem egSmoothedReparam_K (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (egSmoothedReparam d δ hδ hdδ).K = smoothedFilledSimplex d δ := by rfl
@[simp] theorem egSmoothedReparam_K' (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (egSmoothedReparam d δ hδ hdδ).K' = smoothedPositiveL2Ball d δ := by rfl
@[simp] theorem egSmoothedReparam_R (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (egSmoothedReparam d δ hδ hdδ).R = Convex.negEntropy := by rfl
@[simp] theorem egSmoothedReparam_q (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (egSmoothedReparam d δ hδ hdδ).q = quadReparam := by rfl
@[simp] theorem egSmoothedReparam_qInv (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (egSmoothedReparam d δ hδ hdδ).qInv = quadReparamInv := by rfl

/-- `quadReparam` is `1`-Lipschitz on `smoothedPositiveL2Ball d δ`. -/
theorem quadReparam_lipschitz_on_smoothedPositiveL2Ball {δ : ℝ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ smoothedPositiveL2Ball d δ)
    (hv : v ∈ smoothedPositiveL2Ball d δ) : ‖quadReparam u - quadReparam v‖ ≤ ‖u - v‖ := by
  have hsq : ‖quadReparam u - quadReparam v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change |(1 / 4 : ℝ) * (u i) ^ 2 - (1 / 4 : ℝ) * (v i) ^ 2| ^ 2 ≤ |u i - v i| ^ 2
    have hu_nn : 0 ≤ u i := (mul_nonneg two_pos.le (Real.sqrt_nonneg δ)).trans (hu.1 i)
    have hv_nn : 0 ≤ v i := (mul_nonneg two_pos.le (Real.sqrt_nonneg δ)).trans (hv.1 i)
    have habs : |(1 / 4 : ℝ) * (u i) ^ 2 - (1 / 4 : ℝ) * (v i) ^ 2| ≤ |u i - v i| := by
      rw [show (1 / 4 : ℝ) * (u i) ^ 2 - (1 / 4 : ℝ) * (v i) ^ 2 =
        ((u i + v i) / 4) * (u i - v i) by ring, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [smoothedPositiveL2Ball_coord_le_two hu i,
        smoothedPositiveL2Ball_coord_le_two hv i, abs_nonneg (u i - v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith [norm_nonneg (quadReparam u - quadReparam v), norm_nonneg (u - v)]

/-- `Convex.negEntropy` is `1`-strongly convex on `smoothedFilledSimplex d δ` for `0 < δ`. -/
theorem strongConvexOn_negEntropy_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ) :
    StrongConvexOn (smoothedFilledSimplex d δ) 1 Convex.negEntropy := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
      coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def]
  exact strongConvexOn_coordSum (convex_smoothedFilledSimplex d δ) (convex_Icc δ 1)
    isOpen_Ioi (fun _ ht ↦ lt_of_lt_of_le hδ ht.1)
    (fun _ hx i ↦ ⟨hx.1 i, smoothedFilledSimplex_coord_le_one hδ.le hx i⟩)
    (fun _ ht ↦ hasDerivAt_negEntCoord ht) (fun _ ht ↦ hasDerivAt_negEntCoord_d1 ht)
    (fun _ ht ↦ (one_le_inv₀ (lt_of_lt_of_le hδ ht.1)).mpr ht.2)

/-- First Fréchet derivative bound `‖D(Convex.negEntropy)(x)‖ ≤ √d (1 + log(1/δ))` on
`smoothedFilledSimplex d δ` (`0 < δ ≤ 1`). -/
theorem norm_fderiv_negEntropy_le_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ) :
    ‖fderiv ℝ Convex.negEntropy x‖ ≤ Real.sqrt d * (1 + Real.log (1 / δ)) := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
      coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def]
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  refine norm_fderiv_coordSum_le (fun s ↦ s * Real.log s) (fun s ↦ Real.log s + 1)
    (fun i ↦ hasDerivAt_negEntCoord (lt_of_lt_of_le hδ (hx.1 i))) (by linarith) fun i ↦ ?_
  have hlog_lo : -Real.log (1 / δ) ≤ Real.log (x i) := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_le_log hδ (hx.1 i)
  have hlog_hi : Real.log (x i) ≤ 0 :=
    Real.log_nonpos (lt_of_lt_of_le hδ (hx.1 i)).le (smoothedFilledSimplex_coord_le_one hδ.le hx i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Third Fréchet derivative bound `‖D³(Convex.negEntropy)(x)‖ ≤ δ^{-2}` on
`smoothedFilledSimplex d δ` (`0 < δ`). -/
theorem norm_fderiv3_negEntropy_le_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x‖ ≤ δ ^ (-2 : ℝ) := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
      coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def]
  refine norm_fderiv3_coordSum_le (fun s ↦ s * Real.log s) (fun s ↦ Real.log s + 1)
    (fun s ↦ s⁻¹) (fun s ↦ -(s ^ (-2 : ℝ))) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_negEntCoord ht) (fun _ ht ↦ hasDerivAt_negEntCoord_d1 ht)
    (fun _ ht ↦ hasDerivAt_negEntCoord_d2 ht) (fun i ↦ lt_of_lt_of_le hδ (hx.1 i))
    (Real.rpow_nonneg hδ.le _) fun i ↦ ?_
  rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (hx.1 i)) (-2))]
  exact Real.rpow_le_rpow_of_nonpos hδ (hx.1 i) (by norm_num)

/-- First Fréchet derivative bound `‖D(quadReparamInv)(x)‖ ≤ δ^{-1/2}` on
`smoothedFilledSimplex d δ` (`0 < δ`). -/
theorem norm_fderiv_quadReparamInv_le_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ) :
    ‖fderiv ℝ quadReparamInv x‖ ≤ δ ^ (-(1 / 2 : ℝ)) := by
  refine norm_fderiv_coordMap_le (fun y ↦ 2 * Real.sqrt y) (fun y ↦ y ^ (-(1 / 2 : ℝ)))
    (fun i ↦ hasDerivAt_quadInvCoord (lt_of_lt_of_le hδ (hx.1 i)))
    (Real.rpow_nonneg hδ.le _) fun i ↦ ?_
  rw [abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (hx.1 i)) _)]
  exact Real.rpow_le_rpow_of_nonpos hδ (hx.1 i) (by norm_num)

/-- Second Fréchet derivative bound `‖D²(quadReparamInv)(x)‖ ≤ (1 / 2) δ^{-3/2}` on
`smoothedFilledSimplex d δ` (`0 < δ`). -/
theorem norm_fderiv2_quadReparamInv_le_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ) :
    ‖fderiv ℝ (fderiv ℝ quadReparamInv) x‖ ≤ (1 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) := by
  refine norm_fderiv2_coordMap_le (fun y ↦ 2 * Real.sqrt y) (fun y ↦ y ^ (-(1 / 2 : ℝ)))
    (fun y ↦ -(1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_quadInvCoord ht) (fun _ ht ↦ hasDerivAt_quadInvCoord_d1 ht)
    (fun i ↦ lt_of_lt_of_le hδ (hx.1 i)) (by positivity) fun i ↦ ?_
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (hx.1 i)) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ (hx.1 i) (by norm_num))
    (by positivity)

/-- Bregman diameter bound `bregmanDivergence Convex.negEntropy x y ≤ 1 + log(1 / δ)` on
`smoothedFilledSimplex d δ` (`0 < δ ≤ 1`). -/
theorem bregmanDivergence_negEntropy_le_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ smoothedFilledSimplex d δ) (hy : y ∈ smoothedFilledSimplex d δ) :
    bregmanDivergence Convex.negEntropy x y ≤ 1 + Real.log (1 / δ) := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
        coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def,
    bregmanDivergence_coordSum (fun s ↦ s * Real.log s) (fun s ↦ Real.log s + 1) x
      (fun i ↦ hasDerivAt_negEntCoord (lt_of_lt_of_le hδ (hy.1 i)))]
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  calc ∑ i : Fin d, (x i * Real.log (x i) - y i * Real.log (y i) -
          (Real.log (y i) + 1) * (x i - y i))
      ≤ ∑ i : Fin d, (x i * Real.log (1 / δ) + y i) := Finset.sum_le_sum fun i _ ↦ by
        have hxi_pos : 0 < x i := lt_of_lt_of_le hδ (hx.1 i)
        have hxlog : x i * Real.log (x i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi_pos.le
          (Real.log_nonpos hxi_pos.le (smoothedFilledSimplex_coord_le_one hδ.le hx i))
        have hylog : -Real.log (1 / δ) ≤ Real.log (y i) := by
          rw [one_div, Real.log_inv, neg_neg]; exact Real.log_le_log hδ (hy.1 i)
        nlinarith
    _ = (∑ i : Fin d, x i) * Real.log (1 / δ) + ∑ i : Fin d, y i := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 1 + Real.log (1 / δ) := by nlinarith [hx.2, hy.2]

/-- Right-Lipschitz bound for relative-entropy Bregman divergence on `smoothedFilledSimplex d δ`:
`|D_R(x ‖ y₁) - D_R(x ‖ y₂)| ≤ √d (1 + δ⁻¹) ‖y₁ - y₂‖` (`0 < δ`). -/
theorem bregmanDivergence_negEntropy_lipschitz_right_smoothedFilledSimplex {δ : ℝ} (hδ : 0 < δ)
    {x y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ smoothedFilledSimplex d δ)
    (hy₁ : y₁ ∈ smoothedFilledSimplex d δ) (hy₂ : y₂ ∈ smoothedFilledSimplex d δ) :
    |bregmanDivergence Convex.negEntropy x y₁ - bregmanDivergence Convex.negEntropy x y₂| ≤
      Real.sqrt d * (1 + δ⁻¹) * ‖y₁ - y₂‖ := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
      coordSum d (fun s ↦ s * Real.log s) from funext Convex.negEntropy_def]
  exact bregman_right_lipschitz_coordSum (fun s ↦ s * Real.log s) (fun s ↦ Real.log s + 1) Inv.inv
    (convex_smoothedFilledSimplex d δ)
    (fun _ hy i ↦ hasDerivAt_negEntCoord (lt_of_lt_of_le hδ (hy.1 i)))
    (fun _ hy i ↦ hasDerivAt_negEntCoord_d1 (lt_of_lt_of_le hδ (hy.1 i)))
    (by positivity) (fun y hy i ↦ by
      have hyi : 0 < y i := lt_of_lt_of_le hδ (hy.1 i)
      rw [show (y i)⁻¹ * (y i - x i) = 1 - x i * (y i)⁻¹ by field_simp [hyi.ne']]
      have hfrac_le : x i * (y i)⁻¹ ≤ δ⁻¹ :=
        (mul_le_mul_of_nonneg_right (smoothedFilledSimplex_coord_le_one hδ.le hx i)
          (inv_nonneg.mpr hyi.le)).trans ((one_mul _).trans_le ((inv_le_inv₀ hyi hδ).mpr (hy.1 i)))
      have hfrac_nn : 0 ≤ x i * (y i)⁻¹ := mul_nonneg (hδ.le.trans (hx.1 i)) (inv_nonneg.mpr hyi.le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩) hy₁ hy₂

/-- Regularity and Lipschitz bundle `ReparamLipschitz` for `egSmoothedReparam d δ` with constant
`G = 2 * √d * δ ^ (-2 : ℝ)` (`0 < d`, `0 < δ`, `d * δ ≤ 1`). -/
theorem egSmoothedReparam_lipschitz (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    ReparamLipschitz (egSmoothedReparam d δ hδ hdδ) (2 * Real.sqrt d * δ ^ (-2 : ℝ)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hsqrtd_ge1 : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd_ge1
  have hδ_le1 : δ ≤ 1 := by nlinarith
  have hinv_ge1 : 1 ≤ δ⁻¹ := by simpa [one_div] using (one_le_div hδ).mpr hδ_le1
  have hinv2_ge1 : 1 ≤ δ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hδ.le, Real.rpow_two, ← inv_pow]; exact one_le_pow₀ hinv_ge1
  have hinv_le2 : δ⁻¹ ≤ δ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hδ.le, Real.rpow_two, ← inv_pow]; nlinarith
  have hG_gt1 : 1 < 2 * Real.sqrt d * δ ^ (-2 : ℝ) := by nlinarith
  have hnn2 : 0 ≤ δ ^ (-2 : ℝ) := Real.rpow_nonneg hδ.le _
  refine
    { one_lt_G := hG_gt1
      q_lipschitz := fun _ hu _ hv ↦ by
        rw [egSmoothedReparam_q]
        exact (quadReparam_lipschitz_on_smoothedPositiveL2Ball hu hv).trans
          (le_mul_of_one_le_left (norm_nonneg _) hG_gt1.le)
      R_strongConvex := by
        rw [egSmoothedReparam_K, egSmoothedReparam_R]
        exact strongConvexOn_negEntropy_smoothedFilledSimplex hδ
      R_fderiv_le := fun _ hx ↦ by
        rw [egSmoothedReparam_R]
        have h1 := norm_fderiv_negEntropy_le_smoothedFilledSimplex hδ hδ_le1 hx
        have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hδ)
        rw [one_div] at hlog h1
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log δ⁻¹ ≤ δ ^ (-2 : ℝ))
          (Real.sqrt_nonneg d)
        nlinarith [mul_nonneg (Real.sqrt_nonneg d) hnn2]
      R_d3_le := fun _ hx ↦ by
        rw [egSmoothedReparam_R]
        have := norm_fderiv3_negEntropy_le_smoothedFilledSimplex hδ hx; nlinarith
      qInv_fderiv_le := fun _ hx ↦ by
        rw [egSmoothedReparam_qInv]
        have h1 := norm_fderiv_quadReparamInv_le_smoothedFilledSimplex hδ hx
        have := Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num : (-2 : ℝ) ≤ -(1 / 2))
        nlinarith
      qInv_d2_le := fun _ hx ↦ by
        rw [egSmoothedReparam_qInv]
        have h1 := norm_fderiv2_quadReparamInv_le_smoothedFilledSimplex hδ hx
        have := Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num : (-2 : ℝ) ≤ -(3 / 2))
        nlinarith
      bregman_lipschitz_right := fun _ hx _ hy₁ _ hy₂ ↦ by
        rw [egSmoothedReparam_R]
        have h1 := bregmanDivergence_negEntropy_lipschitz_right_smoothedFilledSimplex hδ hx hy₁ hy₂
        have hmul : Real.sqrt d * (1 + δ⁻¹) ≤ 2 * Real.sqrt d * δ ^ (-2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left (by linarith : 1 + δ⁻¹ ≤ 2 * δ ^ (-2 : ℝ))
            (Real.sqrt_nonneg d); linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)) }

/-- Affine shrinkage `x_δ = (1 - d * δ) • x + (δ, ..., δ)` mapping `filledSimplex d` into
`smoothedFilledSimplex d δ`. -/
@[expose] noncomputable def smoothShrink (d : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 - (d : ℝ) * δ) • x + WithLp.toLp 2 (fun _ ↦ δ)

/-- `smoothShrink d δ` maps `filledSimplex d` into `smoothedFilledSimplex d δ` when `d * δ ≤ 1`. -/
theorem smoothShrink_mem_smoothedFilledSimplex {δ : ℝ} (hdδ : (d : ℝ) * δ ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ filledSimplex d) :
    smoothShrink d δ x ∈ smoothedFilledSimplex d δ :=
  ⟨fun i ↦ by simp only [smoothShrink, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              nlinarith [hx.1 i],
   by simp only [smoothShrink, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; nlinarith [hx.2]⟩

/-- Displacement bound `‖smoothShrink d δ x - x‖ ≤ 2 * d * δ` for `x ∈ filledSimplex d` (`0 ≤ δ`).
-/
theorem norm_smoothShrink_sub_le {δ : ℝ} (hδ : 0 ≤ δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ filledSimplex d) : ‖smoothShrink d δ x - x‖ ≤ 2 * (d : ℝ) * δ := by
  have heq : smoothShrink d δ x - x = WithLp.toLp 2 (fun _ ↦ δ) - ((d : ℝ) * δ) • x := by
    ext i; simp [smoothShrink]; ring
  have hnorm_δ : ‖(WithLp.toLp 2 (fun _ : Fin d ↦ δ) : EuclideanSpace ℝ (Fin d))‖ ≤
      (d : ℝ) * δ := by
    have h1 := norm_toLp_le_sqrt_mul (d := d) (g := fun _ ↦ δ) hδ (fun _ ↦ by rw [abs_of_nonneg hδ])
    have hsqrt : Real.sqrt d ≤ (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        have : Real.sqrt d ^ 2 ≤ (d : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]; nlinarith
        nlinarith [Real.sqrt_nonneg d]
    exact h1.trans (mul_le_mul_of_nonneg_right hsqrt hδ)
  have hnorm_x : ‖x‖ ≤ 1 := by
    have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_sq : ∑ i : Fin d, (x i) ^ 2 ≤ (∑ i : Fin d, x i) ^ 2 := by
        calc ∑ i : Fin d, (x i) ^ 2 ≤ ∑ i : Fin d, x i * ∑ j : Fin d, x j :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [sq]; exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)) (hx.1 i)
          _ = (∑ i : Fin d, x i) ^ 2 := by rw [← Finset.sum_mul, sq]
      simpa [Real.norm_eq_abs, sq_abs] using hsum_sq
    exact (by nlinarith [norm_nonneg x,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hx.1 i] : ‖x‖ ≤ ∑ i : Fin d, x i).trans hx.2
  rw [heq]
  calc ‖(WithLp.toLp 2 (fun _ : Fin d ↦ δ) : EuclideanSpace ℝ (Fin d)) - ((d : ℝ) * δ) • x‖
      ≤ ‖(WithLp.toLp 2 (fun _ : Fin d ↦ δ) : EuclideanSpace ℝ (Fin d))‖ + ‖((d : ℝ) * δ) • x‖ :=
          norm_sub_le _ _
    _ ≤ (d : ℝ) * δ + ((d : ℝ) * δ) * 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact add_le_add hnorm_δ (mul_le_mul_of_nonneg_left hnorm_x (by positivity))
    _ = 2 * (d : ℝ) * δ := by ring

/-- Comparator smoothing bias: for `G_F`-Lipschitz losses on `filledSimplex d`, OCO regret against
`filledSimplex d` exceeds regret against `smoothedFilledSimplex d δ` by at most
`2 * d * G_F * T * δ`. -/
theorem ocoRegret_filledSimplex_le_smoothedFilledSimplex {δ G_F : ℝ} (hδ : 0 ≤ δ)
    (hdδ : (d : ℝ) * δ ≤ 1) (hGF : 0 ≤ G_F) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    (hf_lip : ∀ t < T, ∀ x ∈ filledSimplex d, ∀ y ∈ filledSimplex d,
      |f t x - f t y| ≤ G_F * ‖x - y‖) (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ocoRegret (filledSimplex d) f T xSeq ≤
      ocoRegret (smoothedFilledSimplex d δ) f T xSeq + 2 * (d : ℝ) * G_F * (T : ℝ) * δ := by
  refine ocoRegret_le_of_forall_le (nonempty_filledSimplex d) fun xStar hxStar ↦ ?_
  let xδ := smoothShrink d δ xStar
  have hxδ_mem : xδ ∈ smoothedFilledSimplex d δ := smoothShrink_mem_smoothedFilledSimplex hdδ hxStar
  have hxδ_filled : xδ ∈ filledSimplex d := smoothedFilledSimplex_subset_filledSimplex hδ hxδ_mem
  have hsum_diff : (∑ t : Fin T, f t xδ) - (∑ t : Fin T, f t xStar) ≤
      2 * (d : ℝ) * G_F * (T : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ t : Fin T, (f t xδ - f t xStar)
        ≤ ∑ _ : Fin T, (2 * (d : ℝ) * G_F * δ) := Finset.sum_le_sum fun t _ ↦ by
          have h1 := (abs_le.mp (hf_lip t.1 t.2 xδ hxδ_filled xStar hxStar)).2
          have h2 := mul_le_mul_of_nonneg_left (norm_smoothShrink_sub_le hδ hxStar) hGF
          linarith [show G_F * (2 * (d : ℝ) * δ) = 2 * (d : ℝ) * G_F * δ by ring]
      _ = 2 * (d : ℝ) * G_F * (T : ℝ) * δ := by simp; ring
  have hbdd : BddBelow ((fun x ↦ ∑ t : Fin T, f t x) '' smoothedFilledSimplex d δ) := by
    refine ⟨(∑ t : Fin T, f t xStar) - (T : ℝ) * (G_F * Real.sqrt d), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_f := smoothedFilledSimplex_subset_filledSimplex hδ hz
    have hdiff : (∑ t : Fin T, f t xStar) - (∑ t : Fin T, f t z) ≤
        (T : ℝ) * (G_F * Real.sqrt d) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ t : Fin T, (f t xStar - f t z)
          ≤ ∑ _ : Fin T, (G_F * Real.sqrt d) := Finset.sum_le_sum fun t _ ↦ by
            have h1 := (abs_le.mp (hf_lip t.1 t.2 xStar hxStar z hz_f)).2
            have hdist : ‖xStar - z‖ ≤ Real.sqrt d * 1 :=
              norm_toLp_le_sqrt_mul zero_le_one fun i ↦ by
                have hx1 := (Finset.single_le_sum (fun j _ ↦ hxStar.1 j) (Finset.mem_univ i)).trans
                  hxStar.2
                have hz1 := (Finset.single_le_sum (fun j _ ↦ hz_f.1 j) (Finset.mem_univ i)).trans
                  hz_f.2
                change |xStar.ofLp i - z.ofLp i| ≤ 1
                exact abs_le.mpr ⟨by linarith [hxStar.1 i, hz_f.1 i],
                  by linarith [hxStar.1 i, hz_f.1 i]⟩
            have h2 := mul_le_mul_of_nonneg_left hdist hGF
            linarith [show G_F * (Real.sqrt d * 1) = G_F * Real.sqrt d by ring]
        _ = (T : ℝ) * (G_F * Real.sqrt d) := by simp
    linarith
  have hinf_le := csInf_le hbdd ⟨xδ, hxδ_mem, rfl⟩
  rw [ocoRegret_def]; linarith

/-- Sublinear `O((1 + log T)^{1/3} T^{22/23})` regret bound for smoothed quadratic-reparameterized
online gradient descent against the full unsmoothed `filledSimplex d`: for `0 < d`, `d ^ 23 ≤ T`,
`0 < G_F`, and convex differentiable losses `f_t` on `filledSimplex d` satisfying
`‖gradient (f t) x‖ ≤ G_F`, running `reparamOgdSeq` with `quadReparam` on
`smoothedPositiveL2Ball d δ` at `δ = T^{-1/23}` and `η = (1 + log T)^{2/3} G_F^{-1} T^{-22/23}`
achieves regret at most `100 * (√d)^5 * G_F * (1 + log T)^{1/3} * T^{22/23}`. -/
theorem smoothed_eg_ogd_regret_le {T : ℕ} (hd : 0 < d) (hT : d ^ 23 ≤ T)
    {G_F : ℝ} (hGF : 0 < G_F) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t < T, ConvexOn ℝ (filledSimplex d) (f t))
    (hf_diff : ∀ t < T, ∀ x ∈ filledSimplex d, DifferentiableAt ℝ (f t) x)
    (hf_grad : ∀ t < T, ∀ x ∈ filledSimplex d, ‖gradient (f t) x‖ ≤ G_F)
    {u₁ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ∈ smoothedPositiveL2Ball d ((T : ℝ) ^ (-(1 / 23 : ℝ)))) :
    let δ : ℝ := (T : ℝ) ^ (-(1 / 23 : ℝ))
    let D : ℝ := 1 + Real.log (T : ℝ)
    let η : ℝ := D ^ ((2 : ℝ) / 3) * G_F⁻¹ * (T : ℝ) ^ (-(22 : ℝ) / 23)
    ocoRegret (filledSimplex d) f T
        (fun t ↦ quadReparam (reparamOgdSeq (smoothedPositiveL2Ball d δ) quadReparam f η u₁ t)) ≤
      100 * (Real.sqrt d) ^ 5 * G_F * (1 + Real.log (T : ℝ)) ^ ((1 : ℝ) / 3) *
        (T : ℝ) ^ ((22 : ℝ) / 23) := by
  intro δ D η
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (le_trans (Nat.one_le_pow 23 d hd) hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hT_pos _
  have hdδ : (d : ℝ) * δ ≤ 1 := by
    have hd23 : (d : ℝ) ^ ((23 : ℕ) : ℝ) ≤ (T : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hT
    have hd_le : (d : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 23) :=
      (by rw [← Real.rpow_mul hd_pos.le]; norm_num :
          (d : ℝ) = ((d : ℝ) ^ ((23 : ℕ) : ℝ)) ^ ((1 : ℝ) / 23)).trans_le
        (Real.rpow_le_rpow (by positivity) hd23 (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hd_le hδ_pos.le
    have hcancel : (T : ℝ) ^ ((1 : ℝ) / 23) * δ = 1 := by
      dsimp [δ]; rw [← Real.rpow_add hT_pos]; norm_num
    linarith
  have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith [Real.log_nonneg hT_ge1]
  have hD_pos : 0 < D := by linarith
  have hη_pos : 0 < η := mul_pos (mul_pos (Real.rpow_pos_of_pos hD_pos _) (inv_pos.mpr hGF))
    (Real.rpow_pos_of_pos hT_pos _)
  let S : ReparamJacobian d := egSmoothedReparam d δ hδ_pos hdδ
  let G : ℝ := 2 * Real.sqrt d * δ ^ (-2 : ℝ)
  have hL : ReparamLipschitz S G := egSmoothedReparam_lipschitz hd hδ_pos hdδ
  have hB : BoundedLossAndDiameter S.K S.R f T G_F D := by
    refine ⟨hGF.le, hD_pos.le,
      fun t ht ↦ (hf_conv t ht).subset (smoothedFilledSimplex_subset_filledSimplex hδ_pos.le)
        (convex_smoothedFilledSimplex d δ),
      fun t ht x hx ↦ hf_diff t ht x (smoothedFilledSimplex_subset_filledSimplex hδ_pos.le hx),
      fun t ht x hx ↦ hf_grad t ht x (smoothedFilledSimplex_subset_filledSimplex hδ_pos.le hx),
      fun _ hx _ hy ↦ ?_⟩
    rw [show S.R = Convex.negEntropy from egSmoothedReparam_R d δ hδ_pos hdδ]
    have h1 := bregmanDivergence_negEntropy_le_smoothedFilledSimplex hδ_pos (by nlinarith) hx hy
    have hinv_δ : 1 / δ = (T : ℝ) ^ ((1 : ℝ) / 23) := by
      dsimp [δ]; rw [one_div, ← Real.rpow_neg hT_pos.le]; norm_num
    have hlog_δ : Real.log (1 / δ) ≤ Real.log (T : ℝ) := by
      rw [hinv_δ, Real.log_rpow hT_pos]; linarith [Real.log_nonneg hT_ge1]
    dsimp [D]; linarith
  let uSeq := reparamOgdSeq (smoothedPositiveL2Ball d δ) quadReparam f η u₁
  let xSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ quadReparam (uSeq t)
  have hu_mem : ∀ t, uSeq t ∈ S.K' := fun t ↦
    reparamOgdSeq_mem S.K'_nonempty S.K'_compact.isClosed S.K'_convex quadReparam f η hu₁ t
  let C : ℝ := 3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)
  have hreg_smooth : ocoRegret S.K f T xSeq ≤
      C * (T : ℝ) * G / η + D / η + η * G_F ^ 2 * (T : ℝ) / 2 :=
    perturbed_omd_regret_le_of_reparamJacobian hL hB hη_pos (fun t _ ↦ S.mapsTo_q (hu_mem t))
      fun t ht ↦ by
        rw [norm_sub_rev]; exact one_step_equivalence_of_boundedLoss hL hB hη_pos ht (hu_mem t)
  have hreg_full : ocoRegret (filledSimplex d) f T xSeq ≤
      ocoRegret S.K f T xSeq + 2 * (d : ℝ) * G_F * (T : ℝ) * δ :=
    ocoRegret_filledSimplex_le_smoothedFilledSimplex hδ_pos.le hdδ hGF.le
      (fun t ht x hx y hy ↦ by
        simpa only [Real.norm_eq_abs] using norm_sub_le_of_fderiv_le_on_convex
          (convex_filledSimplex d) (fun z hz ↦ hf_diff t ht z hz)
          (fun z hz ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hf_grad t ht z hz)
          hx hy) xSeq
  have hG_eq : G = 2 * Real.sqrt d * (T : ℝ) ^ ((2 : ℝ) / 23) := by
    dsimp [G, δ]; rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hsqrtd_ge1 : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd_ge1
  have hd_le5 : (d : ℝ) ≤ (Real.sqrt d) ^ 5 :=
    (Real.sq_sqrt hd_pos.le).symm.trans_le (pow_le_pow_right₀ hsqrtd_ge1 (by norm_num : 2 ≤ 5))
  have h1_le5 : (1 : ℝ) ≤ (Real.sqrt d) ^ 5 := one_le_pow₀ hsqrtd_ge1
  have hD13_ge1 : 1 ≤ D ^ ((1 : ℝ) / 3) := Real.one_le_rpow hD_ge1 (by positivity)
  let B₀ : ℝ := (Real.sqrt d) ^ 5 * G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23)
  have hterm1 : C * (T : ℝ) * G / η = 96 * B₀ := by
    have hη_half : η ^ ((3 : ℝ) / 2) / η = η ^ ((1 : ℝ) / 2) := by
      have : η ^ ((3 : ℝ) / 2) = η ^ ((1 : ℝ) / 2) * η := by
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hη_pos, Real.rpow_one]
      rw [this]; field_simp [hη_pos.ne']
    have hη_sqrt : η ^ ((1 : ℝ) / 2) =
        D ^ ((1 : ℝ) / 3) * G_F ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (-(11 : ℝ) / 23) := by
      dsimp [η]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hT_pos.le,
        Real.inv_rpow hGF.le, ← Real.rpow_neg hGF.le]; norm_num
    have hG5 : G ^ 5 = 32 * (Real.sqrt d) ^ 5 * (T : ℝ) ^ ((10 : ℝ) / 23) := by
      rw [hG_eq, mul_pow, mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ ((2 : ℝ) / 23)) 5,
        ← Real.rpow_mul hT_pos.le]; norm_num
    have hGF_pow : G_F ^ ((3 : ℝ) / 2) * G_F ^ (-(1 / 2 : ℝ)) = G_F := by
      rw [← Real.rpow_add hGF, show ((3 : ℝ) / 2) + -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hT_pow : (T : ℝ) ^ ((10 : ℝ) / 23) * (T : ℝ) * (T : ℝ) ^ (-(11 : ℝ) / 23) =
        (T : ℝ) ^ ((22 : ℝ) / 23) := by
      calc (T : ℝ) ^ ((10 : ℝ) / 23) * (T : ℝ) * (T : ℝ) ^ (-(11 : ℝ) / 23)
          = (T : ℝ) ^ ((10 : ℝ) / 23) * (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-(11 : ℝ) / 23) := by
              rw [Real.rpow_one]
        _ = (T : ℝ) ^ ((22 : ℝ) / 23) := by
              rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; norm_num
    dsimp [C]
    calc 3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * (T : ℝ) * G / η
        = 3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * (η ^ ((3 : ℝ) / 2) / η) := by ring
      _ = 96 * (Real.sqrt d) ^ 5 * (G_F ^ ((3 : ℝ) / 2) * G_F ^ (-(1 / 2 : ℝ))) *
            D ^ ((1 : ℝ) / 3) *
            ((T : ℝ) ^ ((10 : ℝ) / 23) * (T : ℝ) * (T : ℝ) ^ (-(11 : ℝ) / 23)) := by
            rw [hη_half, hη_sqrt, hG5]; ring
      _ = 96 * B₀ := by rw [hGF_pow, hT_pow]; dsimp [B₀]; ring
  have hterm2 : D / η ≤ B₀ := by
    have hD_split : D = D ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hD_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    have hT_inv : ((T : ℝ) ^ (-(22 : ℝ) / 23))⁻¹ = (T : ℝ) ^ ((22 : ℝ) / 23) := by
      rw [← Real.rpow_neg hT_pos.le]; norm_num
    have heq : D / η = G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23) := by
      have hD23_ne : D ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      dsimp [η]; rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv, hT_inv]
      calc D * ((D ^ ((2 : ℝ) / 3))⁻¹ * G_F * (T : ℝ) ^ ((22 : ℝ) / 23))
          = (D ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3)) *
              ((D ^ ((2 : ℝ) / 3))⁻¹ * G_F * (T : ℝ) ^ ((22 : ℝ) / 23)) := by rw [← hD_split]
        _ = (D ^ ((2 : ℝ) / 3) * (D ^ ((2 : ℝ) / 3))⁻¹) *
              (G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23)) := by ring
        _ = G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23) := by
              rw [mul_inv_cancel₀ hD23_ne, one_mul]
    rw [heq]; dsimp [B₀]
    calc G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23)
        = 1 * (G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23)) := by ring
      _ ≤ (Real.sqrt d) ^ 5 * (G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23)) :=
          mul_le_mul_of_nonneg_right h1_le5 (by positivity)
      _ = (Real.sqrt d) ^ 5 * G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23) := by ring
  have hterm3 : η * G_F ^ 2 * (T : ℝ) / 2 ≤ (1 / 2 : ℝ) * B₀ := by
    have hD_le_T63 : D ≤ (T : ℝ) ^ ((63 : ℝ) / 23) := by
      have hlog := Real.log_le_sub_one_of_pos hT_pos
      have hT_le : (T : ℝ) ≤ (T : ℝ) ^ ((63 : ℝ) / 23) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 63 / 23)
      dsimp [D]; linarith
    have hD13_le : D ^ ((1 : ℝ) / 3) ≤ (T : ℝ) ^ ((21 : ℝ) / 23) :=
      (Real.rpow_le_rpow hD_pos.le hD_le_T63 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hT_pos.le]; norm_num)
    have hD23 : D ^ ((2 : ℝ) / 3) = D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    have hT_comb : (T : ℝ) ^ (-(22 : ℝ) / 23) * (T : ℝ) = (T : ℝ) ^ ((1 : ℝ) / 23) := by
      calc (T : ℝ) ^ (-(22 : ℝ) / 23) * (T : ℝ)
          = (T : ℝ) ^ (-(22 : ℝ) / 23) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ ((1 : ℝ) / 23) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hT22 : (T : ℝ) ^ ((21 : ℝ) / 23) * (T : ℝ) ^ ((1 : ℝ) / 23) =
        (T : ℝ) ^ ((22 : ℝ) / 23) := by rw [← Real.rpow_add hT_pos]; norm_num
    have heq : η * G_F ^ 2 * (T : ℝ) / 2 = (1 / 2 : ℝ) * G_F * D ^ ((1 : ℝ) / 3) *
        (D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 23)) := by
      dsimp [η]; rw [hD23]
      calc (D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) * G_F⁻¹ *
              (T : ℝ) ^ (-(22 : ℝ) / 23) * G_F ^ 2 * (T : ℝ) / 2
          = (1 / 2 : ℝ) * (G_F⁻¹ * G_F ^ 2) * D ^ ((1 : ℝ) / 3) *
              (D ^ ((1 : ℝ) / 3) * ((T : ℝ) ^ (-(22 : ℝ) / 23) * (T : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * G_F * D ^ ((1 : ℝ) / 3) *
              (D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 23)) := by
              rw [show G_F⁻¹ * G_F ^ 2 = G_F by field_simp [hGF.ne'], hT_comb]
    rw [heq]
    calc (1 / 2 : ℝ) * G_F * D ^ ((1 : ℝ) / 3) *
            (D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 23))
        ≤ (1 / 2 : ℝ) * G_F * D ^ ((1 : ℝ) / 3) *
            ((T : ℝ) ^ ((21 : ℝ) / 23) * (T : ℝ) ^ ((1 : ℝ) / 23)) := by gcongr
      _ = (1 / 2 : ℝ) * (1 * (G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23))) := by
          rw [hT22]; ring
      _ ≤ (1 / 2 : ℝ) * ((Real.sqrt d) ^ 5 *
            (G_F * D ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((22 : ℝ) / 23))) := by gcongr
      _ = (1 / 2 : ℝ) * B₀ := by dsimp [B₀]; ring
  have hterm4 : 2 * (d : ℝ) * G_F * (T : ℝ) * δ ≤ 2 * B₀ := by
    have hTδ : (T : ℝ) * δ = (T : ℝ) ^ ((22 : ℝ) / 23) := by
      dsimp [δ]
      calc (T : ℝ) * (T : ℝ) ^ (-(1 / 23 : ℝ))
          = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-(1 / 23 : ℝ)) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ ((22 : ℝ) / 23) := by rw [← Real.rpow_add hT_pos]; norm_num
    calc 2 * (d : ℝ) * G_F * (T : ℝ) * δ
        = 2 * (d : ℝ) * 1 * (G_F * (T : ℝ) ^ ((22 : ℝ) / 23)) := by rw [← hTδ]; ring
      _ ≤ 2 * (Real.sqrt d) ^ 5 * D ^ ((1 : ℝ) / 3) *
            (G_F * (T : ℝ) ^ ((22 : ℝ) / 23)) := by gcongr
      _ = 2 * B₀ := by dsimp [B₀]; ring
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hbound : ocoRegret (filledSimplex d) f T xSeq ≤ 100 * B₀ := by linarith
  exact hbound.trans_eq (by dsimp [B₀, D]; ring)

/-- Separable diagonal reparameterization instance `DiagonalReparam d` for `quadReparam` on
`smoothedPositiveL2Ball d δ` (`0 < δ`, `d * δ ≤ 1`). -/
noncomputable def quadDiagonalReparam (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    DiagonalReparam d where
  K' := smoothedPositiveL2Ball d δ
  I' := fun _ ↦ Ioi (Real.sqrt δ)
  basepoint := fun _ ↦ 2 * Real.sqrt δ
  qCoord := fun _ s ↦ (1 / 4 : ℝ) * s ^ 2
  q := quadReparam
  K'_nonempty := (egSmoothedReparam d δ hδ hdδ).K'_nonempty
  K'_compact := isCompact_smoothedPositiveL2Ball d δ
  K'_convex := convex_smoothedPositiveL2Ball d δ
  I'_open := fun _ ↦ isOpen_Ioi
  I'_convex := fun _ ↦ convex_Ioi _
  basepoint_mem := fun _ ↦ by
    change Real.sqrt δ < 2 * Real.sqrt δ
    linarith [Real.sqrt_pos.mpr hδ]
  coord_mem_I' := fun _ hu i ↦ lt_of_lt_of_le (by linarith [Real.sqrt_pos.mpr hδ]) (hu.1 i)
  q_eq_coord := fun _ ↦ rfl
  qCoord_contDiffOn := fun _ ↦
    (by fun_prop : ContDiff ℝ 3 (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2)).contDiffOn
  deriv_qCoord_ne_zero := fun _ t (ht : Real.sqrt δ < t) ↦ by
    rw [hasDerivAt_quadCoord.deriv]
    have hrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    linarith
  image_convex := by
    have himg : quadReparam '' smoothedPositiveL2Ball d δ = smoothedFilledSimplex d δ :=
      (egSmoothedReparam d δ hδ hdδ).image_q_eq_K
    exact himg.symm ▸ convex_smoothedFilledSimplex d δ
  image_compact := by
    have himg : quadReparam '' smoothedPositiveL2Ball d δ = smoothedFilledSimplex d δ :=
      (egSmoothedReparam d δ hδ hdδ).image_q_eq_K
    exact himg.symm ▸ isCompact_smoothedFilledSimplex hδ.le

@[simp] theorem quadDiagonalReparam_K' (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (quadDiagonalReparam d hδ hdδ).K' = smoothedPositiveL2Ball d δ := by rfl
@[simp] theorem quadDiagonalReparam_q (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hdδ : (d : ℝ) * δ ≤ 1) :
    (quadDiagonalReparam d hδ hdδ).q = quadReparam := by rfl

/-- Instantiation of `implicit_omd_regret_le` on `quadDiagonalReparam d hδ hdδ`: for fixed `0 < δ`
with `d * δ ≤ 1`, quadratic-reparameterized OGD on `smoothedPositiveL2Ball d δ` achieves pure
`O(T^{2/3})` regret via the implicit OMD ODE construction. -/
theorem quadDiagonalReparam_implicit_omd_regret_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hdδ : (d : ℝ) * δ ≤ 1) :
    ∃ (c_η C_reg : ℝ), 0 < c_η ∧ 0 < C_reg ∧
      ∀ {T : ℕ}, 0 < T → ∀ {G_F' : ℝ}, 0 < G_F' →
        ∀ {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ t < T, ConvexOn ℝ (smoothedFilledSimplex d δ) (f t)) →
          (∀ t < T, ∀ x ∈ smoothedFilledSimplex d δ, DifferentiableAt ℝ (f t) x) →
          (∀ t < T, ∀ u ∈ smoothedPositiveL2Ball d δ,
            ‖gradient (fun z ↦ f t (quadReparam z)) u‖ ≤ G_F') →
          ∀ {u₁ : EuclideanSpace ℝ (Fin d)}, u₁ ∈ smoothedPositiveL2Ball d δ →
            ocoRegret (smoothedPositiveL2Ball d δ) (fun t u ↦ f t (quadReparam u)) T
                (reparamOgdSeq (smoothedPositiveL2Ball d δ) quadReparam f
                  (c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))) u₁) ≤
              C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
  have himg : quadReparam '' smoothedPositiveL2Ball d δ = smoothedFilledSimplex d δ :=
    (egSmoothedReparam d δ hδ hdδ).image_q_eq_K
  simpa only [quadDiagonalReparam_K', quadDiagonalReparam_q, himg] using
    implicit_omd_regret_le (quadDiagonalReparam d hδ hdδ)

end SmoothedEGAndAppendixB

end Papers.arxiv_2205_15235
