module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v2),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_15235.MainRegret

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Log-Barrier and Tempered Bregman Reparameterizations (`arXiv:2205.15235v2`)

This module formalizes the remaining two mirror-descent reparameterization families in Section 3.1
(`algorithm.tex`, lines 79–87) of Ghai–Lu–Hazan (`arXiv:2205.15235v2`), together with an
arbitrary-dimension `DiagonalReparam` instantiation on the log-box domain:

1. **Log-barrier with exponential reparameterization (`algorithm.tex:79-82`)**:
   `boxDomain d ε` (`[ε, 1]^d`), `logBoxDomain d ε` (`[log ε, 0]^d`), `expReparam`, `logBarrier`,
   `logBarrier_hessian_comp_expReparam_jac`, `logBarrierReparam`,
   `exists_logBarrierReparam_lipschitz`, and the separable implicit-OMD instance
   `expDiagonalReparam` (`expDiagonalReparam_implicit_omd_regret_le`).
2. **Tempered Bregman divergences with power reparameterization (`algorithm.tex:84-87`)**:
   `temperedLog` (including its `τ = 0` Euclidean limit `temperedLog_zero` and `τ → 1` natural-log
   limit `tendsto_temperedLog_nhdsWithin_one`), `temperedPotential`, `gradient_temperedPotential`,
   exact normalized `powerReparam` (`temperedPotential_hessian_comp_powerReparam_jac`),
   unnormalized `unnormPowerReparam` (`4 / (2 - τ)^2` scaling in
   `temperedPotential_hessian_comp_unnormPowerReparam_jac`), and `posLpBall` convexity and
   bijectivity (`convex_posLpBall_preimage`, `bijOn_unnormPowerReparam_posLpBall`).

## Main declarations

- `Papers.arxiv_2205_15235.boxDomain`, `Papers.arxiv_2205_15235.logBoxDomain`,
  `Papers.arxiv_2205_15235.expReparam`, `Papers.arxiv_2205_15235.logBarrier`
- `Papers.arxiv_2205_15235.logBarrier_hessian_comp_expReparam_jac`,
  `Papers.arxiv_2205_15235.logBarrierReparam`,
  `Papers.arxiv_2205_15235.exists_logBarrierReparam_lipschitz`
- `Papers.arxiv_2205_15235.expDiagonalReparam`,
  `Papers.arxiv_2205_15235.expDiagonalReparam_implicit_omd_regret_le`
- `Papers.arxiv_2205_15235.temperedLog`, `Papers.arxiv_2205_15235.temperedLog_zero`,
  `Papers.arxiv_2205_15235.tendsto_temperedLog_nhdsWithin_one`,
  `Papers.arxiv_2205_15235.temperedPotential`, `Papers.arxiv_2205_15235.powerReparam`,
  `Papers.arxiv_2205_15235.unnormPowerReparam`, `Papers.arxiv_2205_15235.posLpBall`
- `Papers.arxiv_2205_15235.gradient_temperedPotential`,
  `Papers.arxiv_2205_15235.temperedPotential_hessian_comp_powerReparam_jac`,
  `Papers.arxiv_2205_15235.temperedPotential_hessian_comp_unnormPowerReparam_jac`
- `Papers.arxiv_2205_15235.convex_posLpBall`,
  `Papers.arxiv_2205_15235.convex_posLpBall_preimage`,
  `Papers.arxiv_2205_15235.bijOn_unnormPowerReparam_posLpBall`,
  `Papers.arxiv_2205_15235.unnormPowerReparam_image_posLpBall`

## Source correspondence

- `algorithm.tex` (Section 3.1, lines 79–82): `boxDomain`, `logBoxDomain`, `expReparam`,
  `logBarrier`, `logBarrier_hessian_comp_expReparam_jac`, `logBarrierReparam`,
  `exists_logBarrierReparam_lipschitz`.
- `application.tex` (,  instantiated on exponential
  reparameterization): `expDiagonalReparam`, `expDiagonalReparam_implicit_omd_regret_le`.
- `algorithm.tex` (Section 3.1, lines 84–87): `temperedLog`, `temperedLog_zero`,
  `tendsto_temperedLog_nhdsWithin_one`, `temperedPotential`, `powerReparam`, `unnormPowerReparam`,
  `posLpBall`, `gradient_temperedPotential`, `temperedPotential_hessian_comp_powerReparam_jac`,
  `temperedPotential_hessian_comp_unnormPowerReparam_jac`, `convex_posLpBall`,
  `convex_posLpBall_preimage`, `bijOn_unnormPowerReparam_posLpBall`,
  `unnormPowerReparam_image_posLpBall`.

## Formalization Notes

- `algorithm.tex:86` explicitly notes "ignoring constant factors" when writing `q(u) = u^{2/(2-τ)}`;
  for unnormalized `unnormPowerReparam`, `∇² R_τ(q(u)) (J_q(u) J_q(u)ᵀ) = (4 / (2 - τ)^2) • I`,
  whereas `powerReparam` (`(((2 - τ) / 2) u_i)^{2/(2-τ)}`) gives exact identity `I`. Moreover,
  `B_{2p/(2-τ)}^+` is already convex at the boundary `p = 1 - τ / 2` (`2p / (2 - τ) = 1`).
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

private lemma convex_coordBox {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hI (hx i) (hy i) ha hb hab

private lemma isCompact_coordIcc (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc a b} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_coordBox isClosed_Icc)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d * max |a| |b|, fun x hx ↦
      norm_toLp_le_sqrt_mul (by positivity) fun i ↦ abs_le.mpr
        ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (hx i).1),
         (hx i).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩⟩)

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

private lemma adjoint_fderiv_coordMap_apply {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) (v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (coordMap d φ) u).adjoint v = WithLp.toLp 2 (fun i ↦ φ' (u i) * v i) := by
  apply ext_inner_right ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_coordMap_apply hφ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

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

private lemma hessianOperator_coordSum_apply {ρ ρ' ρ'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I) (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator (coordSum d ρ) x v = WithLp.toLp 2 (fun i ↦ ρ'' (x i) * v i) := by
  have hev : gradient (coordSum d ρ) =ᶠ[𝓝 x] coordMap d ρ' := by
    filter_upwards [(isOpen_coordBox hI).mem_nhds hx] with z hz
    exact gradient_coordSum (fun i ↦ hρ (z i) (hz i))
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  exact fderiv_coordMap_apply (fun i ↦ hρ' (x i) (hx i)) v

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

private lemma hessianOperator_coordSum_comp_coordMap_jac (ρ ρ' ρ'' φ φ' : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    {u : EuclideanSpace ℝ (Fin d)} (hφu : ∀ i, φ (u i) ∈ I)
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) {c : ℝ}
    (hdiag : ∀ i, ρ'' (φ (u i)) * (φ' (u i)) ^ 2 = c) :
    (TauCeti.hessianOperator (coordSum d ρ) (coordMap d φ u)).comp
        ((fderiv ℝ (coordMap d φ) u).comp (fderiv ℝ (coordMap d φ) u).adjoint) =
      c • ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  rw [adjoint_fderiv_coordMap_apply hφ, fderiv_coordMap_apply hφ,
    hessianOperator_coordSum_apply hI hρ hρ' hφu]
  ext i; simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show ρ'' (φ (u i)) * (φ' (u i) * (φ' (u i) * v i)) =
    (ρ'' (φ (u i)) * (φ' (u i)) ^ 2) * v i by ring, hdiag i]

private lemma fderiv_zero_of_subsingleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    fderiv ℝ g x = 0 :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [Subsingleton.elim v 0, map_zero, zero_apply]

end CoordinateCalculusHelpers

section LogBarrierExample

variable {d : ℕ}

/-- Primal box domain `K = [ε, 1]^d`. -/
@[expose] def boxDomain (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc ε 1}

/-- Logarithmic box domain `K' = [log ε, 0]^d`. -/
@[expose] def logBoxDomain (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i, u i ∈ Icc (Real.log ε) 0}

/-- Elementwise exponential reparameterization `q(u) = exp(u)`. -/
@[expose] noncomputable def expReparam (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Real.exp (u i))

/-- Logarithmic barrier potential `R(x) = - ∑ i, log(x_i)`. -/
@[expose] noncomputable def logBarrier (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (-Real.log (x i))

@[simp] theorem expReparam_apply (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    expReparam u i = Real.exp (u i) := rfl

/-- Definitional unfolding of `logBarrier`. -/
theorem logBarrier_def (x : EuclideanSpace ℝ (Fin d)) :
    logBarrier x = ∑ i : Fin d, (-Real.log (x i)) := rfl

private lemma hasDerivAt_negLog {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ -Real.log y) (-(s⁻¹)) s := (Real.hasDerivAt_log hs.ne').neg

private lemma hasDerivAt_negLog_d1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ -(y⁻¹)) ((s ^ 2)⁻¹) s := by
  convert (hasDerivAt_inv hs.ne').neg using 1; ring

private lemma hasDerivAt_negLog_d2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹) (-2 * (s ^ 3)⁻¹) s := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by
    convert hasDerivAt_pow 2 s using 1; ring
  convert hpow.inv (pow_ne_zero 2 hs.ne') using 1; field_simp [hs.ne']

/-- Hessian–Jacobian identity for `logBarrier` and `expReparam`:
`∇²(logBarrier)(expReparam u) (J_q(u) J_q(u)ᵀ) = I` for every `u ∈ ℝ^d`. -/
theorem logBarrier_hessian_comp_expReparam_jac (u : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.hessianOperator logBarrier (expReparam u)).comp
      ((fderiv ℝ expReparam u).comp (fderiv ℝ expReparam u).adjoint) =
      ContinuousLinearMap.id ℝ _ := by
  rw [show logBarrier = coordSum d (fun s ↦ -Real.log s) from rfl,
    show expReparam = coordMap d Real.exp from rfl]
  simpa only [one_smul] using hessianOperator_coordSum_comp_coordMap_jac
    (fun s ↦ -Real.log s) (fun s ↦ -(s⁻¹)) (fun s ↦ (s ^ 2)⁻¹)
    Real.exp Real.exp isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_negLog ht) (fun _ ht ↦ hasDerivAt_negLog_d1 ht)
    (fun i ↦ Real.exp_pos (u i)) (fun i ↦ Real.hasDerivAt_exp (u i)) (c := 1) fun i ↦
      inv_mul_cancel₀ (pow_ne_zero 2 (Real.exp_pos (u i)).ne')

/-- Jacobian-compatible reparameterization data for `logBarrier` and `expReparam` between
`logBoxDomain d ε` and `boxDomain d ε` (`0 < ε ≤ 1`). -/
noncomputable def logBarrierReparam (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ReparamJacobian d where
  K := boxDomain d ε
  K' := logBoxDomain d ε
  U := {x | ∀ i, x i ∈ Ioi (ε / 2)}
  U' := Set.univ
  R := logBarrier
  q := expReparam
  qInv := fun x ↦ WithLp.toLp 2 (fun i ↦ Real.log (x i))
  K_nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ ⟨hε1, le_rfl⟩⟩
  K_compact := isCompact_coordIcc ε 1
  K_convex := convex_coordBox (convex_Icc ε 1)
  K'_nonempty := ⟨0, fun _ ↦ ⟨Real.log_nonpos hε0.le hε1, le_rfl⟩⟩
  K'_compact := isCompact_coordIcc (Real.log ε) 0
  K'_convex := convex_coordBox (convex_Icc (Real.log ε) 0)
  U_open := isOpen_coordBox isOpen_Ioi
  U'_open := isOpen_univ
  K_subset_U := fun _ hx i ↦ lt_of_lt_of_le (half_lt_self hε0) (hx i).1
  K'_subset_U' := subset_univ _
  mapsTo_q := fun _ hu i ↦ ⟨by rw [← Real.exp_log hε0]; exact Real.exp_le_exp.mpr (hu i).1,
    by simpa using Real.exp_le_exp.mpr (hu i).2⟩
  mapsTo_qInv := fun _ hx i ↦ ⟨Real.log_le_log hε0 (hx i).1,
    Real.log_nonpos (hε0.trans_le (hx i).1).le (hx i).2⟩
  leftInvOn := fun u _ ↦ by ext i; exact Real.log_exp (u i)
  rightInvOn := fun _ hx ↦ by ext i; exact Real.exp_log (hε0.trans_le (hx i).1)
  q_contDiffOn := (contDiffOn_coordMap Real.contDiff_exp.contDiffOn).mono (fun _ _ _ ↦ mem_univ _)
  qInv_contDiffOn := contDiffOn_coordMap
    (ContDiffOn.log contDiffOn_id fun s (hs : ε / 2 < s) ↦ by linarith)
  R_contDiffOn := contDiffOn_coordSum
    (ContDiffOn.log contDiffOn_id fun s (hs : ε / 2 < s) ↦ by change s ≠ 0; linarith).neg
  fderiv_qInv_comp_q := fun u _ ↦
    fderiv_coordMap_comp_eq_id Real.exp Real.log Real.exp Inv.inv
      (fun i ↦ Real.hasDerivAt_log (Real.exp_pos (u i)).ne')
      (fun i ↦ Real.hasDerivAt_exp (u i)) (fun i ↦ inv_mul_cancel₀ (Real.exp_pos (u i)).ne')
  fderiv_q_comp_qInv := fun x hx ↦
    fderiv_coordMap_comp_eq_id Real.log Real.exp Inv.inv Real.exp
      (fun i ↦ Real.hasDerivAt_exp (Real.log (x i)))
      (fun i ↦ Real.hasDerivAt_log (hε0.trans_le (hx i).1).ne')
      (fun i ↦ by
        rw [Real.exp_log (hε0.trans_le (hx i).1)]
        exact mul_inv_cancel₀ (hε0.trans_le (hx i).1).ne')
  hessian_eq_jacInv := fun u _ ↦ logBarrier_hessian_comp_expReparam_jac u

@[simp] theorem logBarrierReparam_K (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (logBarrierReparam d hε0 hε1).K = boxDomain d ε := by rfl
@[simp] theorem logBarrierReparam_K' (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (logBarrierReparam d hε0 hε1).K' = logBoxDomain d ε := by rfl
@[simp] theorem logBarrierReparam_R (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (logBarrierReparam d hε0 hε1).R = logBarrier := by rfl
@[simp] theorem logBarrierReparam_q (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (logBarrierReparam d hε0 hε1).q = expReparam := by rfl
@[simp] theorem logBarrierReparam_qInv (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (logBarrierReparam d hε0 hε1).qInv = fun x ↦ WithLp.toLp 2 (fun i ↦ Real.log (x i)) := by rfl

/-- For every `0 < ε ≤ 1`, there exists `G > 1` satisfying `ReparamLipschitz` for
`logBarrierReparam d hε0 hε1`. -/
theorem exists_logBarrierReparam_lipschitz (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G > 1, ReparamLipschitz (logBarrierReparam d hε0 hε1) G := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨2, by norm_num,
      { one_lt_G := by norm_num
        q_lipschitz := fun u _ v _ ↦ by obtain rfl := Subsingleton.elim u v; simp
        R_strongConvex := by
          rw [strongConvexOn_iff_convex]
          refine ⟨(logBarrierReparam 0 hε0 hε1).K_convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
          obtain rfl := Subsingleton.elim x y
          dsimp only; rw [← add_smul, hab, one_smul]; simp only [smul_eq_mul]
          rw [← add_mul, hab, one_mul]
        R_fderiv_le := fun x _ ↦ by rw [fderiv_zero_of_subsingleton, norm_zero]; norm_num
        R_d3_le := fun x _ ↦ by rw [fderiv_zero_of_subsingleton, norm_zero]; norm_num
        qInv_fderiv_le := fun x _ ↦ by rw [fderiv_zero_of_subsingleton, norm_zero]; norm_num
        qInv_d2_le := fun x _ ↦ by rw [fderiv_zero_of_subsingleton, norm_zero]; norm_num
        bregman_lipschitz_right := fun _ _ y₁ _ y₂ _ ↦ by
          obtain rfl := Subsingleton.elim y₁ y₂; simp }⟩
  · let G : ℝ := max 2 (2 * Real.sqrt d * (ε ^ 3)⁻¹)
    have hG_gt1 : 1 < G := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
    have hsqrtd : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
    have hinv_ge1 : 1 ≤ ε⁻¹ := by simpa [one_div] using (one_le_div hε0).mpr hε1
    have hinv2_ge1 : 1 ≤ (ε ^ 2)⁻¹ := by rw [← inv_pow]; exact one_le_pow₀ hinv_ge1
    have hinv_le3 : ε⁻¹ ≤ (ε ^ 3)⁻¹ := by rw [← inv_pow]; nlinarith [sq_nonneg ε⁻¹]
    have hinv2_le3 : (ε ^ 2)⁻¹ ≤ (ε ^ 3)⁻¹ := by rw [← inv_pow, ← inv_pow]; nlinarith
    have hterm_le_G : 2 * Real.sqrt d * (ε ^ 3)⁻¹ ≤ G := le_max_right 2 _
    refine ⟨G, hG_gt1,
      { one_lt_G := hG_gt1
        q_lipschitz := fun u hu v hv ↦ by
          rw [logBarrierReparam_q]; rw [logBarrierReparam_K'] at hu hv
          have hlip : ‖expReparam u - expReparam v‖ ≤ 1 * ‖u - v‖ :=
            norm_sub_le_of_fderiv_le_on_convex (convex_coordBox (convex_Icc (Real.log ε) 0))
              (fun w _ ↦ (hasFDerivAt_coordMap fun i ↦ Real.hasDerivAt_exp (w i)).differentiableAt)
              (fun w hw ↦ norm_fderiv_coordMap_le Real.exp Real.exp
                (fun i ↦ Real.hasDerivAt_exp (w i)) zero_le_one fun i ↦ by
                  rw [abs_of_pos (Real.exp_pos _)]; simpa using Real.exp_le_exp.mpr (hw i).2) hu hv
          nlinarith [norm_nonneg (u - v)]
        R_strongConvex := by
          rw [logBarrierReparam_K, logBarrierReparam_R]
          refine strongConvexOn_coordSum (convex_coordBox (convex_Icc ε 1)) (convex_Icc ε 1)
            isOpen_Ioi (fun _ ht ↦ hε0.trans_le ht.1) (fun _ hx i ↦ hx i)
            (fun _ ht ↦ hasDerivAt_negLog ht) (fun _ ht ↦ hasDerivAt_negLog_d1 ht) fun t ht ↦ by
              obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
              exact (one_le_inv₀ (sq_pos_of_pos (hε0.trans_le ht1))).mpr (by nlinarith)
        R_fderiv_le := fun x hx ↦ by
          rw [logBarrierReparam_R]; rw [logBarrierReparam_K] at hx
          have h1 := norm_fderiv_coordSum_le (fun s ↦ -Real.log s) (fun s ↦ -(s⁻¹))
            (fun i ↦ hasDerivAt_negLog (hε0.trans_le (hx i).1)) (inv_nonneg.mpr hε0.le) fun i ↦ by
              rw [abs_neg, abs_of_pos (inv_pos.mpr (hε0.trans_le (hx i).1))]
              exact (inv_le_inv₀ (hε0.trans_le (hx i).1) hε0).mpr (hx i).1
          have hmul : Real.sqrt d * ε⁻¹ ≤ 2 * Real.sqrt d * (ε ^ 3)⁻¹ := by
            have := mul_le_mul_of_nonneg_left hinv_le3 (Real.sqrt_nonneg d)
            nlinarith [mul_nonneg (Real.sqrt_nonneg d) (inv_nonneg.mpr (pow_nonneg hε0.le 3))]
          exact h1.trans (hmul.trans hterm_le_G)
        R_d3_le := fun x hx ↦ by
          rw [logBarrierReparam_R]; rw [logBarrierReparam_K] at hx
          have h1 := norm_fderiv3_coordSum_le (fun s ↦ -Real.log s) (fun s ↦ -(s⁻¹))
            (fun s ↦ (s ^ 2)⁻¹) (fun s ↦ -2 * (s ^ 3)⁻¹) isOpen_Ioi
            (fun _ ht ↦ hasDerivAt_negLog ht) (fun _ ht ↦ hasDerivAt_negLog_d1 ht)
            (fun _ ht ↦ hasDerivAt_negLog_d2 ht) (fun i ↦ hε0.trans_le (hx i).1)
            (M := 2 * (ε ^ 3)⁻¹) (by positivity) fun i ↦ by
              have hxi : 0 < x i := hε0.trans_le (hx i).1
              rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr (pow_pos hxi 3))]
              exact mul_le_mul_of_nonneg_left
                ((inv_le_inv₀ (pow_pos hxi 3) (pow_pos hε0 3)).mpr
                  (pow_le_pow_left₀ hε0.le (hx i).1 3)) two_pos.le
          have hnn : 0 ≤ (ε ^ 3)⁻¹ := by positivity
          exact h1.trans ((by nlinarith : 2 * (ε ^ 3)⁻¹ ≤ 2 * Real.sqrt d * (ε ^ 3)⁻¹).trans
            hterm_le_G)
        qInv_fderiv_le := fun x hx ↦ by
          rw [logBarrierReparam_qInv]; rw [logBarrierReparam_K] at hx
          have h1 := norm_fderiv_coordMap_le Real.log Inv.inv
            (fun i ↦ Real.hasDerivAt_log (hε0.trans_le (hx i).1).ne')
            (inv_nonneg.mpr hε0.le) fun i ↦ by
              rw [abs_of_pos (inv_pos.mpr (hε0.trans_le (hx i).1))]
              exact (inv_le_inv₀ (hε0.trans_le (hx i).1) hε0).mpr (hx i).1
          have hnn : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0.le
          exact h1.trans ((by nlinarith : ε⁻¹ ≤ 2 * Real.sqrt d * (ε ^ 3)⁻¹).trans hterm_le_G)
        qInv_d2_le := fun x hx ↦ by
          rw [logBarrierReparam_qInv]; rw [logBarrierReparam_K] at hx
          have h1 := norm_fderiv2_coordMap_le Real.log Inv.inv (fun s ↦ -(s ^ 2)⁻¹) isOpen_Ioi
            (fun _ ht ↦ Real.hasDerivAt_log ht.ne')
            (fun _ ht ↦ by convert hasDerivAt_inv ht.ne' using 1)
            (fun i ↦ hε0.trans_le (hx i).1) (M := (ε ^ 2)⁻¹) (by positivity) fun i ↦ by
              have hxi : 0 < x i := hε0.trans_le (hx i).1
              rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hxi 2))]
              exact (inv_le_inv₀ (pow_pos hxi 2) (pow_pos hε0 2)).mpr
                (pow_le_pow_left₀ hε0.le (hx i).1 2)
          have hnn : 0 ≤ (ε ^ 2)⁻¹ := by positivity
          exact h1.trans
            ((by nlinarith : (ε ^ 2)⁻¹ ≤ 2 * Real.sqrt d * (ε ^ 3)⁻¹).trans hterm_le_G)
        bregman_lipschitz_right := fun x hx y₁ hy₁ y₂ hy₂ ↦ by
          rw [logBarrierReparam_R]; rw [logBarrierReparam_K] at hx hy₁ hy₂
          have h1 := bregman_right_lipschitz_coordSum (fun s ↦ -Real.log s) (fun s ↦ -(s⁻¹))
            (fun s ↦ (s ^ 2)⁻¹) (convex_coordBox (convex_Icc ε 1))
            (fun _ hy i ↦ hasDerivAt_negLog (hε0.trans_le (hy i).1))
            (fun _ hy i ↦ hasDerivAt_negLog_d1 (hε0.trans_le (hy i).1))
            (M := ε⁻¹ + (ε ^ 2)⁻¹) (by positivity) (fun y hy i ↦ by
              have hyi : 0 < y i := hε0.trans_le (hy i).1
              rw [show (y i ^ 2)⁻¹ * (y i - x i) = (y i)⁻¹ - x i * (y i ^ 2)⁻¹ by
                field_simp [hyi.ne']]
              have hy_inv : (y i)⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hyi hε0).mpr (hy i).1
              have hxy_le : x i * (y i ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
                (mul_le_mul_of_nonneg_right (hx i).2 (by positivity)).trans
                  ((one_mul _).trans_le ((inv_le_inv₀ (pow_pos hyi 2) (pow_pos hε0 2)).mpr
                    (pow_le_pow_left₀ hε0.le (hy i).1 2)))
              have hxy_nn : 0 ≤ x i * (y i ^ 2)⁻¹ :=
                mul_nonneg (hε0.trans_le (hx i).1).le (by positivity)
              exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr hyi.le], by linarith⟩) hy₁ hy₂
          have hmul : Real.sqrt d * (ε⁻¹ + (ε ^ 2)⁻¹) ≤ G :=
            (mul_le_mul_of_nonneg_left (by linarith : ε⁻¹ + (ε ^ 2)⁻¹ ≤ 2 * (ε ^ 3)⁻¹)
              (Real.sqrt_nonneg d)).trans (by linarith [hterm_le_G])
          exact h1.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)) }⟩

/-- Separable diagonal reparameterization instance `DiagonalReparam d` for `expReparam` on
`logBoxDomain d ε` (`0 < ε ≤ 1`). -/
noncomputable def expDiagonalReparam (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    DiagonalReparam d where
  K' := logBoxDomain d ε
  I' := fun _ ↦ Set.univ
  basepoint := fun _ ↦ 0
  qCoord := fun _ ↦ Real.exp
  q := expReparam
  K'_nonempty := (logBarrierReparam d hε0 hε1).K'_nonempty
  K'_compact := (logBarrierReparam d hε0 hε1).K'_compact
  K'_convex := (logBarrierReparam d hε0 hε1).K'_convex
  I'_open := fun _ ↦ isOpen_univ
  I'_convex := fun _ ↦ convex_univ
  basepoint_mem := fun _ ↦ mem_univ 0
  coord_mem_I' := fun _ _ _ ↦ mem_univ _
  q_eq_coord := fun _ ↦ rfl
  qCoord_contDiffOn := fun _ ↦ Real.contDiff_exp.contDiffOn
  deriv_qCoord_ne_zero := fun _ t _ ↦ by
    rw [(Real.hasDerivAt_exp t).deriv]; exact (Real.exp_pos t).ne'
  image_convex := by
    have himg : expReparam '' logBoxDomain d ε = boxDomain d ε :=
      (logBarrierReparam d hε0 hε1).image_q_eq_K
    exact himg.symm ▸ convex_coordBox (convex_Icc ε 1)
  image_compact := by
    have himg : expReparam '' logBoxDomain d ε = boxDomain d ε :=
      (logBarrierReparam d hε0 hε1).image_q_eq_K
    exact himg.symm ▸ isCompact_coordIcc ε 1

@[simp] theorem expDiagonalReparam_K' (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (expDiagonalReparam d hε0 hε1).K' = logBoxDomain d ε := by rfl
@[simp] theorem expDiagonalReparam_q (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (expDiagonalReparam d hε0 hε1).q = expReparam := by rfl

/-- Instantiation of `implicit_omd_regret_le` on `expDiagonalReparam d hε0 hε1`: exponential-
reparameterized OGD on `logBoxDomain d ε` (`0 < ε ≤ 1`) achieves pure `O(T^{2/3})` regret. -/
theorem expDiagonalReparam_implicit_omd_regret_le (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (c_η C_reg : ℝ), 0 < c_η ∧ 0 < C_reg ∧
      ∀ {T : ℕ}, 0 < T → ∀ {G_F' : ℝ}, 0 < G_F' →
        ∀ {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ t < T, ConvexOn ℝ (boxDomain d ε) (f t)) →
          (∀ t < T, ∀ x ∈ boxDomain d ε, DifferentiableAt ℝ (f t) x) →
          (∀ t < T, ∀ u ∈ logBoxDomain d ε,
            ‖gradient (fun z ↦ f t (expReparam z)) u‖ ≤ G_F') →
          ∀ {u₁ : EuclideanSpace ℝ (Fin d)}, u₁ ∈ logBoxDomain d ε →
            ocoRegret (logBoxDomain d ε) (fun t u ↦ f t (expReparam u)) T
                (reparamOgdSeq (logBoxDomain d ε) expReparam f
                  (c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))) u₁) ≤
              C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
  have himg : expReparam '' logBoxDomain d ε = boxDomain d ε :=
    (logBarrierReparam d hε0 hε1).image_q_eq_K
  simpa only [expDiagonalReparam_K', expDiagonalReparam_q, himg] using
    implicit_omd_regret_le (expDiagonalReparam d hε0 hε1)

end LogBarrierExample

section TemperedBregmanExample

variable {d : ℕ}

/-- Scalar `(1 - τ)`-tempered logarithm `log_τ(s) = (s^{1 - τ} - 1) / (1 - τ)`. -/
@[expose] noncomputable def temperedLog (τ s : ℝ) : ℝ := (s ^ (1 - τ) - 1) / (1 - τ)

/-- Tempered Bregman potential
`R_τ(x) = ∑ i, (x_i^{2 - τ} / ((1 - τ)(2 - τ)) - x_i / (1 - τ))`. -/
@[expose] noncomputable def temperedPotential (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ((1 / ((1 - τ) * (2 - τ))) * (x i) ^ (2 - τ) - (1 / (1 - τ)) * x i)

/-- Normalized power reparameterization `q_τ(u)_i = (((2 - τ) / 2) u_i)^{2 / (2 - τ)}`
satisfying `[∇² R_τ(q_τ(u))]⁻¹ = J_{q_τ}(u) J_{q_τ}(u)ᵀ`. -/
@[expose] noncomputable def powerReparam (τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (((2 - τ) / 2) * u i) ^ (2 / (2 - τ)))

/-- Unnormalized power reparameterization `q(u)_i = u_i^{2 / (2 - τ)}`. -/
@[expose] noncomputable def unnormPowerReparam (τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (u i) ^ (2 / (2 - τ)))

/-- Positive `ℓ_p` ball `B_p^+ = {x ∈ ℝ^d | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i)^p ≤ 1}`. -/
@[expose] def posLpBall (d : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin d, (x i) ^ p ≤ 1}

@[simp] theorem temperedLog_def (τ s : ℝ) : temperedLog τ s = (s ^ (1 - τ) - 1) / (1 - τ) := rfl

/-- At temperature `τ = 0`, `temperedLog 0 s = s - 1` (linear link corresponding to Euclidean
regularization). -/
theorem temperedLog_zero (s : ℝ) : temperedLog 0 s = s - 1 := by
  simp [temperedLog]

/-- As temperature `τ → 1` (`τ ≠ 1`), `temperedLog τ s` converges to `Real.log s` for every `s > 0`.
-/
theorem tendsto_temperedLog_nhdsWithin_one {s : ℝ} (hs : 0 < s) :
    Tendsto (fun τ ↦ temperedLog τ s) (𝓝[≠] 1) (𝓝 (Real.log s)) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ s ^ (1 - τ)) (-Real.log s) 1 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ s ^ h) (Real.log s) (1 - 1) := by
      simpa using (Real.hasStrictDerivAt_const_rpow hs 0).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    simpa [Function.comp_def] using h1.comp 1 h2
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have heq : (fun τ ↦ -(slope (fun y : ℝ ↦ s ^ (1 - y)) 1 τ)) =ᶠ[𝓝[≠] 1]
      (fun τ ↦ temperedLog τ s) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 1)
    have hne : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ
    have hne' : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
    simp only [slope_def_field, sub_self, Real.rpow_zero, temperedLog_def]
    field_simp [hne, hne']; ring
  simpa using (hslope.neg).congr' heq

@[simp] theorem powerReparam_apply (τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    powerReparam τ u i = (((2 - τ) / 2) * u i) ^ (2 / (2 - τ)) := rfl

@[simp] theorem unnormPowerReparam_apply (τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    unnormPowerReparam τ u i = (u i) ^ (2 / (2 - τ)) := rfl

private lemma hasDerivAt_temperedCoord {τ s : ℝ} (hτ1 : τ < 1) (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ (1 / ((1 - τ) * (2 - τ))) * y ^ (2 - τ) - (1 / (1 - τ)) * y)
      (temperedLog τ s) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (2 - τ)) ((2 - τ) * s ^ (1 - τ)) s := by
    convert Real.hasDerivAt_rpow_const (Or.inl hs.ne') using 2; ring_nf
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / (1 - τ)) * y) (1 / (1 - τ)) s := by
    simpa using (hasDerivAt_id s).const_mul (1 / (1 - τ))
  refine ((h1.const_mul (1 / ((1 - τ) * (2 - τ)))).sub h2).congr_deriv ?_
  have h1τ : 1 - τ ≠ 0 := by linarith
  have h2τ : 2 - τ ≠ 0 := by linarith
  simp only [temperedLog_def]; field_simp [h1τ, h2τ]

private lemma hasDerivAt_temperedLog {τ s : ℝ} (hτ1 : τ < 1) (hs : 0 < s) :
    HasDerivAt (temperedLog τ) (s ^ (-τ)) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (1 - τ)) ((1 - τ) * s ^ (-τ)) s := by
    convert Real.hasDerivAt_rpow_const (Or.inl hs.ne') using 2; ring_nf
  refine ((h1.sub_const 1).div_const (1 - τ)).congr_deriv ?_
  field_simp [(by linarith : 1 - τ ≠ 0)]

private lemma hasDerivAt_unnormPowerCoord {τ t : ℝ} (hτ1 : τ < 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (2 / (2 - τ))) ((2 / (2 - τ)) * t ^ (τ / (2 - τ))) t := by
  convert Real.hasDerivAt_rpow_const (Or.inl ht.ne') using 2
  field_simp [(by linarith : 2 - τ ≠ 0)]; ring_nf

private lemma hasDerivAt_powerCoord {τ t : ℝ} (hτ1 : τ < 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (((2 - τ) / 2) * s) ^ (2 / (2 - τ)))
      ((((2 - τ) / 2) * t) ^ (τ / (2 - τ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ((2 - τ) / 2) * s) ((2 - τ) / 2) t := by
    simpa using (hasDerivAt_id t).const_mul ((2 - τ) / 2)
  refine ((hasDerivAt_unnormPowerCoord hτ1 (mul_pos (by linarith) ht)).comp t hlin).congr_deriv ?_
  field_simp [(by linarith : 2 - τ ≠ 0)]

/-- Gradient link identity `∇(temperedPotential τ)(x)_i = temperedLog τ (x_i)` for `τ < 1` and
`∀ i, 0 < x i`. -/
theorem gradient_temperedPotential {τ : ℝ} (hτ1 : τ < 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, 0 < x i) :
    gradient (temperedPotential τ) x = WithLp.toLp 2 (fun i ↦ temperedLog τ (x i)) :=
  gradient_coordSum fun i ↦ hasDerivAt_temperedCoord hτ1 (hx i)

/-- Exact Hessian–Jacobian identity for `temperedPotential τ` and normalized `powerReparam τ`:
for `τ < 1` and `∀ i, 0 < u i`, `∇² R_τ(q_τ(u)) (J_{q_τ}(u) J_{q_τ}(u)ᵀ) = I`. -/
theorem temperedPotential_hessian_comp_powerReparam_jac {τ : ℝ} (hτ1 : τ < 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, 0 < u i) :
    (TauCeti.hessianOperator (temperedPotential τ) (powerReparam τ u)).comp
      ((fderiv ℝ (powerReparam τ) u).comp (fderiv ℝ (powerReparam τ) u).adjoint) =
      ContinuousLinearMap.id ℝ _ := by
  have h2τ_pos : 0 < (2 - τ) / 2 := by linarith
  have h2τ : 2 - τ ≠ 0 := by linarith
  rw [show temperedPotential τ =
        coordSum d (fun y : ℝ ↦ (1 / ((1 - τ) * (2 - τ))) * y ^ (2 - τ) - (1 / (1 - τ)) * y)
      from rfl,
    show powerReparam τ = coordMap d (fun s : ℝ ↦ (((2 - τ) / 2) * s) ^ (2 / (2 - τ))) from rfl]
  simpa only [one_smul] using hessianOperator_coordSum_comp_coordMap_jac
    (fun y : ℝ ↦ (1 / ((1 - τ) * (2 - τ))) * y ^ (2 - τ) - (1 / (1 - τ)) * y)
    (temperedLog τ) (fun s : ℝ ↦ s ^ (-τ))
    (fun s : ℝ ↦ (((2 - τ) / 2) * s) ^ (2 / (2 - τ)))
    (fun t : ℝ ↦ (((2 - τ) / 2) * t) ^ (τ / (2 - τ))) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_temperedCoord hτ1 ht) (fun _ ht ↦ hasDerivAt_temperedLog hτ1 ht)
    (fun i ↦ Real.rpow_pos_of_pos (mul_pos h2τ_pos (hu i)) _)
    (fun i ↦ hasDerivAt_powerCoord hτ1 (hu i)) (c := 1) fun i ↦ by
      have hb : 0 < ((2 - τ) / 2) * u i := mul_pos h2τ_pos (hu i)
      rw [← Real.rpow_mul hb.le, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hb.le,
        ← Real.rpow_add hb,
        show (2 / (2 - τ)) * (-τ) + (τ / (2 - τ)) * (2 : ℕ) = 0 by field_simp [h2τ]; ring,
        Real.rpow_zero]

/-- Unnormalized Hessian–Jacobian scaling for `temperedPotential τ` and `unnormPowerReparam τ`:
for `τ < 1` and `∀ i, 0 < u i`, `∇² R_τ(q(u)) (J_q(u) J_q(u)ᵀ) = (4 / (2 - τ)^2) • I`. -/
theorem temperedPotential_hessian_comp_unnormPowerReparam_jac {τ : ℝ} (hτ1 : τ < 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, 0 < u i) :
    (TauCeti.hessianOperator (temperedPotential τ) (unnormPowerReparam τ u)).comp
      ((fderiv ℝ (unnormPowerReparam τ) u).comp (fderiv ℝ (unnormPowerReparam τ) u).adjoint) =
      (4 / (2 - τ) ^ 2) • ContinuousLinearMap.id ℝ _ := by
  have h2τ : 2 - τ ≠ 0 := by linarith
  rw [show temperedPotential τ =
        coordSum d (fun y : ℝ ↦ (1 / ((1 - τ) * (2 - τ))) * y ^ (2 - τ) - (1 / (1 - τ)) * y)
      from rfl,
    show unnormPowerReparam τ = coordMap d (fun s : ℝ ↦ s ^ (2 / (2 - τ))) from rfl]
  exact hessianOperator_coordSum_comp_coordMap_jac
    (fun y : ℝ ↦ (1 / ((1 - τ) * (2 - τ))) * y ^ (2 - τ) - (1 / (1 - τ)) * y)
    (temperedLog τ) (fun s : ℝ ↦ s ^ (-τ))
    (fun s : ℝ ↦ s ^ (2 / (2 - τ))) (fun t : ℝ ↦ (2 / (2 - τ)) * t ^ (τ / (2 - τ))) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_temperedCoord hτ1 ht) (fun _ ht ↦ hasDerivAt_temperedLog hτ1 ht)
    (fun i ↦ Real.rpow_pos_of_pos (hu i) _)
    (fun i ↦ hasDerivAt_unnormPowerCoord hτ1 (hu i)) (c := 4 / (2 - τ) ^ 2) fun i ↦ by
      have hpow : ((u i) ^ (2 / (2 - τ))) ^ (-τ) *
          ((2 / (2 - τ)) * (u i) ^ (τ / (2 - τ))) ^ 2 =
          (4 / (2 - τ) ^ 2) *
            ((u i) ^ ((2 / (2 - τ)) * (-τ)) * (u i) ^ ((τ / (2 - τ)) * (2 : ℕ))) := by
        rw [← Real.rpow_mul (hu i).le, mul_pow, ← Real.rpow_natCast (_ ^ _) 2,
          ← Real.rpow_mul (hu i).le]; field_simp [h2τ]; ring
      rw [hpow, ← Real.rpow_add (hu i),
        show (2 / (2 - τ)) * (-τ) + (τ / (2 - τ)) * (2 : ℕ) = 0 by field_simp [h2τ]; ring,
        Real.rpow_zero, mul_one]

/-- Positive `ℓ_p` ball `posLpBall d p` is convex for all `1 ≤ p`. -/
theorem convex_posLpBall (d : ℕ) {p : ℝ} (hp : 1 ≤ p) : Convex ℝ (posLpBall d p) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  calc ∑ i : Fin d, (a * u i + b * v i) ^ p
      ≤ ∑ i : Fin d, (a * (u i) ^ p + b * (v i) ^ p) :=
        Finset.sum_le_sum fun i _ ↦ (convexOn_rpow hp).2 (hu.1 i) (hv.1 i) ha hb hab
    _ = a * ∑ i : Fin d, (u i) ^ p + b * ∑ i : Fin d, (v i) ^ p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 1 := by nlinarith [hu.2, hv.2]

/-- For `τ < 2` and `1 - τ / 2 ≤ p`, the preimage ball `posLpBall d (2 * p / (2 - τ))` is convex.
-/
theorem convex_posLpBall_preimage (d : ℕ) {τ p : ℝ} (hτ2 : τ < 2) (hp : 1 - τ / 2 ≤ p) :
    Convex ℝ (posLpBall d (2 * p / (2 - τ))) :=
  convex_posLpBall d ((le_div_iff₀ (by linarith)).mpr (by linarith))

/-- For `τ < 2` and `0 < p`, `unnormPowerReparam τ` maps `posLpBall d (2 * p / (2 - τ))`
bijectively onto `posLpBall d p`. -/
theorem bijOn_unnormPowerReparam_posLpBall (d : ℕ) {τ p : ℝ} (hτ2 : τ < 2) (hp : 0 < p) :
    BijOn (unnormPowerReparam τ) (posLpBall d (2 * p / (2 - τ))) (posLpBall d p) := by
  let qInv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ (x i) ^ ((2 - τ) / 2))
  have h2τ : 2 - τ ≠ 0 := by linarith
  have hexp_ne : 2 / (2 - τ) ≠ 0 := div_ne_zero two_ne_zero h2τ
  have hinv_exp : (2 / (2 - τ))⁻¹ = (2 - τ) / 2 := inv_div 2 (2 - τ)
  refine ⟨fun u hu ↦ ⟨fun i ↦ Real.rpow_nonneg (hu.1 i) _, ?_⟩, ?_, ?_⟩
  · simpa only [unnormPowerReparam_apply, ← Real.rpow_mul (hu.1 _),
      show (2 / (2 - τ)) * p = 2 * p / (2 - τ) by ring] using hu.2
  · intro u₁ hu₁ u₂ hu₂ heq; ext i
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) heq
    simp only [unnormPowerReparam_apply] at hi
    calc u₁ i = ((u₁ i) ^ (2 / (2 - τ))) ^ (2 / (2 - τ))⁻¹ :=
          (Real.rpow_rpow_inv (hu₁.1 i) hexp_ne).symm
      _ = ((u₂ i) ^ (2 / (2 - τ))) ^ (2 / (2 - τ))⁻¹ := by rw [hi]
      _ = u₂ i := Real.rpow_rpow_inv (hu₂.1 i) hexp_ne
  · intro x hx
    refine ⟨qInv x, ⟨fun i ↦ Real.rpow_nonneg (hx.1 i) _, ?_⟩, ?_⟩
    · simpa only [qInv, ← Real.rpow_mul (hx.1 _),
        show ((2 - τ) / 2) * (2 * p / (2 - τ)) = p by field_simp [h2τ]] using hx.2
    · ext i; simp only [unnormPowerReparam_apply, qInv, ← hinv_exp]
      exact Real.rpow_inv_rpow (hx.1 i) hexp_ne

/-- Image identity `unnormPowerReparam τ '' posLpBall d (2 * p / (2 - τ)) = posLpBall d p`
(`τ < 2`, `0 < p`). -/
theorem unnormPowerReparam_image_posLpBall (d : ℕ) {τ p : ℝ} (hτ2 : τ < 2) (hp : 0 < p) :
    unnormPowerReparam τ '' posLpBall d (2 * p / (2 - τ)) = posLpBall d p :=
  (bijOn_unnormPowerReparam_posLpBall d hτ2 hp).image_eq

end TemperedBregmanExample

end Papers.arxiv_2205_15235
