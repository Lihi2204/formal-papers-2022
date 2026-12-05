module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_12573.SubsampleNewton

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2210_12573.LinearChebyshev
import Papers.arxiv_2210_12573.QuasiNewton
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic `nlTGCR` Convergence Theory and Counterexamples (`arXiv:2210.12573v1`)

Connected convergence theory for stochastic `nlTGCR` (and linearized `linNlTgcrX`),
probability-space counterexamples on `boolUnifMeasure`, and an infinite-horizon product-measure
witness on `EuclideanSpace ℝ (Fin 2)` from Section 3.2.2 (`method.tex`, lines 361–392) and
Appendix B.4 (`supplement.tex`, lines 896–948) of `arXiv:2210.12573v1`, formalized on
`MeasureTheory.Measure Ω` (`[IsProbabilityMeasure P]`), `batchGradAvg`, `batchHessAvg`,
`ProbabilityTheory.IndepFun`, `TauCeti.covMatrix`, and the Loewner matrix order under standard Lean
axioms.

## Main declarations & source correspondence

- Connected stochastic `nlTGCR` (`method.tex` lines 361–392, `supplement.tex` lines 903–948):
  `stochastic_nlTgcr_noisy_step_bound`, `stochastic_nlTgcr_unbiased_radius_convergence`,
  `stochastic_linNlTgcr_unbiased_radius_convergence`, `stochastic_nlTgcr_linear_convergence`,
  `stochastic_linNlTgcr_linear_convergence`, and multi-step `Measure.infinitePi` witness
  `exists_stochastic_nlTgcr_witness_fin2`.
- Probability-space counterexamples on `boolUnifMeasure` (`boolUnifMeasure`,
  `isProbabilityMeasure_boolUnifMeasure`): `unbiased_hessian_unsquared_variance_counterexample`
  (`A_4` / `E_4`), `stochastic_nlTgcr_noisy_grad_counterexample` (`C > 0`),
  `stochastic_nlTgcr_batch_power_counterexample` (`16 * σ ^ 2 / μ_β ^ 2 ≤ β`),
  `stochastic_nlTgcr_eta_scaling_counterexample` (`η ≤ μ_β / (4 * L)`), and
  `stochastic_nlTgcr_proof_mu_substitution_counterexample` (`supplement.tex` lines 917–920).
- Under Section B.4's standing unbiasedness assumption (`supplement.tex` line 830), linear
  convergence holds on the un-narrowed initial neighborhood `∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ μ / (2*M*γ)`
  with factor `13 / 16` via the resolvent identity (`stochastic_nlTgcr_unbiased_radius_convergence`,
  `stochastic_linNlTgcr_unbiased_radius_convergence`), and with factor `3 / 4` on
  `max (μ_β / (2 * M * γ)) (2 * μ / (5 * M * γ))` (`stochastic_nlTgcr_linear_convergence`).
-/

public section

namespace Papers.arxiv_2210_12573

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

/-! ### 1. Internal Spectral, Regularity, and Measurability Helpers -/

section InternalHelpers

private lemma inner_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ I) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 v.ofLp
  rwa [show ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) from by
    simpa [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M v v]

private lemma eigenvalues_ge_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (j : I) :
    μ_β ≤ (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hLow) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, hH.eigenvalues j • b - μ_β • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j] at hnn; linarith

private lemma eigenvalues_le_of_le_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {L_β : ℝ} (hSymm : H.IsSymm) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) (j : I) :
    (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j ≤ L_β := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hUpp) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, L_β • b - hH.eigenvalues j • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j] at hnn; linarith

private lemma posDef_of_smul_one_le {I : Type*} [Finite I] [DecidableEq I] {H : Matrix I I ℝ}
    {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) :
    H.PosDef := by
  cases nonempty_fintype I
  exact (Matrix.isHermitian_iff_isSymm.2 hSymm).posDef_iff_eigenvalues_pos.2 fun j ↦
    hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)

private lemma isUnit_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) : IsUnit H :=
  (posDef_of_smul_one_le hSymm hμ hLow).isUnit

private lemma norm_sq_eq_sum_repr_sq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (u : EuclideanSpace ℝ I) :
    ‖u‖ ^ 2 = ∑ j : I, (b.repr u j) ^ 2 := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq, ← b.sum_repr u]
  rw [b.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

private lemma inv_toEuclideanLin_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hUnit : IsUnit H) (u : EuclideanSpace ℝ I) :
    H⁻¹.toEuclideanLin (H.toEuclideanLin u) = u :=
  WithLp.ofLp_injective 2 <| by change H⁻¹ *ᵥ (H *ᵥ u.ofLp) = u.ofLp; rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.1 hUnit), Matrix.one_mulVec]

private lemma toEuclideanLin_inv_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hUnit : IsUnit H) (u : EuclideanSpace ℝ I) :
    H.toEuclideanLin (H⁻¹.toEuclideanLin u) = u :=
  WithLp.ofLp_injective 2 <| by change H *ᵥ (H⁻¹ *ᵥ u.ofLp) = u.ofLp; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.1 hUnit), Matrix.one_mulVec]

private lemma norm_inv_toEuclideanLin_le_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β)
    (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (u : EuclideanSpace ℝ I) :
    ‖H⁻¹.toEuclideanLin u‖ ≤ μ_β⁻¹ * ‖u‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis
  have hinv_b (j : I) : H⁻¹.toEuclideanLin (b j) = (hH.eigenvalues j)⁻¹ • b j := by
    have hpos : 0 < hH.eigenvalues j := hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)
    have h1 := congrArg H⁻¹.toEuclideanLin (hH.toEuclideanLin_eigenvectorBasis j)
    rw [inv_toEuclideanLin_toEuclideanLin (isUnit_of_smul_one_le hSymm hμ hLow)] at h1
    simpa [map_smul, smul_smul, inv_mul_cancel₀ hpos.ne'] using
      congrArg (fun v ↦ (hH.eigenvalues j)⁻¹ • v) h1.symm
  have hinv_u : H⁻¹.toEuclideanLin u = ∑ j : I, ((hH.eigenvalues j)⁻¹ * b.repr u j) • b j := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hinv_b, smul_smul]; ring_nf
  have hninv : ‖H⁻¹.toEuclideanLin u‖ ^ 2 =
      ∑ j : I, ((hH.eigenvalues j)⁻¹) ^ 2 * (b.repr u j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinv_u, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hμ.le) (norm_nonneg _))).1 ?_
  rw [hninv, mul_pow, norm_sq_eq_sum_repr_sq b u, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.2 (hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)).le)
      (inv_anti₀ hμ (eigenvalues_ge_of_smul_one_le hSymm hLow j)) 2) (sq_nonneg _)

private lemma norm_toEuclideanLin_le_of_loewner_sandwich {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ L : ℝ} (hSymm : H.IsSymm) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hLow : μ • (1 : Matrix I I ℝ) ≤ H) (hUpp : H ≤ L • (1 : Matrix I I ℝ))
    (u : EuclideanSpace ℝ I) : ‖H.toEuclideanLin u‖ ≤ L * ‖u‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis
  have hHu : H.toEuclideanLin u = ∑ j : I, (hH.eigenvalues j * b.repr u j) • b j := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, show H.toEuclideanLin (b j) = hH.eigenvalues j • b j from
      hH.toEuclideanLin_eigenvectorBasis j, smul_smul, mul_comm]
  have hnHu : ‖H.toEuclideanLin u‖ ^ 2 = ∑ j : I, (hH.eigenvalues j) ^ 2 * (b.repr u j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hHu, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).1 ?_
  rw [hnHu, mul_pow, norm_sq_eq_sum_repr_sq b u, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hμ.trans (eigenvalues_ge_of_smul_one_le hSymm hLow j))
      (eigenvalues_le_of_le_smul_one hSymm hUpp j) 2) (sq_nonneg _)

private lemma norm_apply_le_of_jacobian_loewner {I : Type*} [Fintype I] [DecidableEq I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {xStar : EuclideanSpace ℝ I} {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hRoot : F xStar = 0)
    (hDeriv : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hJ_symm : ∀ x, (J x).IsSymm) (hJ_low : ∀ x, μ • (1 : Matrix I I ℝ) ≤ J x)
    (hJ_upp : ∀ x, J x ≤ L • (1 : Matrix I I ℝ)) (x : EuclideanSpace ℝ I) :
    ‖F x‖ ≤ L * ‖x - xStar‖ := by
  have hop (z : EuclideanSpace ℝ I) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)‖ ≤ L :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)).opNorm_le_bound hL fun u ↦ by
      simpa [Matrix.toEuclideanCLM_apply] using
        norm_toEuclideanLin_le_of_loewner_sandwich (hJ_symm z) hμ hL (hJ_low z) (hJ_upp z) u
  set v := x - xStar
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ ↦ xStar + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add xStar
  have hγ_deriv (t : ℝ) := (hDeriv (xStar + t • v)).comp_hasDerivAt t (hlin t)
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := F ∘ fun s : ℝ ↦ xStar + s • v) (a := 0) (b := 1) (C := L * ‖v‖)
    (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt)
    (fun t _ ↦ ((Matrix.toEuclideanCLM (𝕜 := ℝ) (J (xStar + t • v))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hop _) (norm_nonneg v))) 1 (right_mem_Icc.2 zero_le_one)
  have h1 : xStar + (1 : ℝ) • v = x := by dsimp only [v]; rw [one_smul, add_sub_cancel]
  simpa [Function.comp_apply, hRoot, h1, v] using hseg

private lemma measurable_euclidean_of_continuous {I : Type*} [Finite I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} (hF : Continuous F) : Measurable F := by
  cases nonempty_fintype I
  have hg := (EuclideanSpace.equiv I ℝ).continuous.comp
    (hF.comp (EuclideanSpace.equiv I ℝ).symm.continuous)
  exact ((WithLp.measurable_toLp 2 (I → ℝ)).comp
    (measurable_pi_iff.2 fun i ↦ ((continuous_apply i).comp hg).measurable)).comp
    (WithLp.measurable_ofLp 2 (I → ℝ))

private lemma measurable_of_hasFDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    (hDeriv : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x) : Measurable F :=
  measurable_euclidean_of_continuous (Differentiable.continuous fun x ↦ (hDeriv x).differentiableAt)

private lemma measurable_of_lipschitz_jacobian {I : Type*} [Fintype I] [DecidableEq I]
    {J : EuclideanSpace ℝ I → Matrix I I ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hLipJ : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x - J y)‖ ≤ M * ‖x - y‖) : Measurable J := by
  have hentry (i k : I) : Continuous (fun x : EuclideanSpace ℝ I ↦ J x i k) := by
    refine Metric.continuous_iff.2 fun x ε hε ↦
      ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢; set ek : EuclideanSpace ℝ I := EuclideanSpace.single k 1
    have hle1 : ‖J y i k - J x i k‖ ≤ ‖(J y - J x).toEuclideanLin ek‖ := by
      rw [show J y i k - J x i k = ((J y - J x).toEuclideanLin ek).ofLp i by
        simp [ek, Pi.single_apply, Matrix.mulVec, dotProduct]]; exact PiLp.norm_apply_le _ i
    have hle2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J x)).le_opNorm ek
    rw [Matrix.toEuclideanCLM_apply, show ‖ek‖ = 1 by simp [ek], mul_one] at hle2
    linarith [hle1.trans (hle2.trans (hLipJ y x)),
      mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1) (norm_nonneg (y - x)),
      (mul_lt_mul_of_pos_left hy (by linarith : 0 < M + 1)).trans_eq
        (mul_div_cancel₀ ε (by linarith))]
  exact (Matrix.measurable_of I I ℝ).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦
    (((hentry i k).comp (EuclideanSpace.equiv I ℝ).symm.continuous).measurable).comp
      (WithLp.measurable_ofLp 2 (I → ℝ)))

private lemma aemeasurable_euclidean_of_aestronglyMeasurable {Ω I : Type*} [Finite I]
    [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → EuclideanSpace ℝ I}
    (hf : AEStronglyMeasurable f P) : AEMeasurable f P := by
  cases nonempty_fintype I; exact (WithLp.measurable_toLp 2 (I → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ (((continuous_apply i).comp
      (EuclideanSpace.equiv I ℝ).continuous).comp_aestronglyMeasurable hf).aemeasurable)

private lemma aemeasurable_of_memLp_sub {Ω I : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} {xCur : Ω → EuclideanSpace ℝ I} {xStar : EuclideanSpace ℝ I}
    (hL2 : MemLp (fun ω ↦ xCur ω - xStar) 2 P) : AEMeasurable xCur P := by
  have h := aemeasurable_euclidean_of_aestronglyMeasurable
    (hL2.aestronglyMeasurable.add (aestronglyMeasurable_const (b := xStar)))
  rwa [show ((fun ω ↦ xCur ω - xStar) + fun _ ↦ xStar) = xCur from
    funext fun ω ↦ sub_add_cancel (xCur ω) xStar] at h

private lemma unbiased_toEuclideanLin_of_toEuclideanCLM {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {ζ : Fin β → Ω → Ξ} (x v : EuclideanSpace ℝ I) (j : Fin β)
    (hL2 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hunb : ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) :
    ∫ ω, (J_ξ x (ζ j ω)).toEuclideanLin v ∂P = (J x).toEuclideanLin v := by
  simpa [Matrix.toEuclideanCLM_apply] using ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) v
    |>.integral_comp_comm (hL2.integrable one_le_two)).trans (congrArg (fun L ↦ L v) hunb))

private lemma abstract_nlTgcr_noisy_step_bound {I Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {xStar : EuclideanSpace ℝ I} {μ L M μ_β σ γ η η_n C : ℝ} {β b_n : ℕ}
    {x_n d_n g_n : Ω → EuclideanSpace ℝ I} {H_n : Ω → Matrix I I ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hμβ : 0 < μ_β) (hη0 : 0 ≤ η_n) (hη : η_n ≤ η)
    (hRoot : F xStar = 0) (hDeriv : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hJ_symm : ∀ x, (J x).IsSymm) (hJ_low : ∀ x, μ • (1 : Matrix I I ℝ) ≤ J x)
    (hJ_upp : ∀ x, J x ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x - J y)‖ ≤ M * ‖x - y‖)
    (hH_symm : ∀ ω, (H_n ω).IsSymm) (hH_low : ∀ ω, μ_β • (1 : Matrix I I ℝ) ≤ H_n ω)
    (hRes : ∀ ω, ‖g_n ω + (H_n ω).toEuclideanLin (d_n ω)‖ ≤ η_n * ‖g_n ω‖)
    (hErr_L2 : MemLp (fun ω ↦ x_n ω - xStar) 2 P) (hd_asm : AEStronglyMeasurable d_n P)
    (hInt_hess : Integrable (fun ω ↦ ‖(H_n ω - J (x_n ω)).toEuclideanLin (x_n ω - xStar)‖) P)
    (hInt_grad : Integrable (fun ω ↦ ‖g_n ω - F (x_n ω)‖) P)
    (hHess_var : ∫ ω, ‖(H_n ω - J (x_n ω)).toEuclideanLin (x_n ω - xStar)‖ ∂P ≤
      (σ / Real.sqrt β) * ∫ ω, ‖x_n ω - xStar‖ ∂P)
    (hGrad_var : ∫ ω, ‖g_n ω - F (x_n ω)‖ ∂P ≤ C / Real.sqrt b_n)
    (hMoment : ∫ ω, ‖x_n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x_n ω - xStar‖ ∂P) ^ 2) :
    ∫ ω, ‖(x_n ω + d_n ω) - xStar‖ ∂P ≤
      (M * γ / (2 * μ_β) * (∫ ω, ‖x_n ω - xStar‖ ∂P) + σ / (μ_β * Real.sqrt β) + η * L / μ_β) *
        (∫ ω, ‖x_n ω - xStar‖ ∂P) + ((1 + η) / μ_β) * (C / Real.sqrt b_n) := by
  have hη_nn : 0 ≤ η := hη0.trans hη
  have hErr_int : Integrable (fun ω ↦ ‖x_n ω - xStar‖) P := (hErr_L2.integrable one_le_two).norm
  have hErr_sq : Integrable (fun ω ↦ ‖x_n ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hErr_L2.aestronglyMeasurable).1 hErr_L2
  have hpt (ω : Ω) : ‖(x_n ω + d_n ω) - xStar‖ ≤
      ((M / (2 * μ_β)) * ‖x_n ω - xStar‖ ^ 2 +
        (1 / μ_β) * ‖(H_n ω - J (x_n ω)).toEuclideanLin (x_n ω - xStar)‖ +
        (η * L / μ_β) * ‖x_n ω - xStar‖) + ((1 + η) / μ_β) * ‖g_n ω - F (x_n ω)‖ := by
    have hUnit := isUnit_of_smul_one_le (hH_symm ω) hμβ (hH_low ω)
    set xSN := subsampleNewtonStep (x_n ω) 1 (H_n ω) (g_n ω)
    have hsplit : (x_n ω + d_n ω) - xStar =
        (xSN - xStar) + (H_n ω)⁻¹.toEuclideanLin (g_n ω + (H_n ω).toEuclideanLin (d_n ω)) := by
      dsimp only [xSN]; rw [subsampleNewtonStep_def, one_smul, map_add,
        inv_toEuclideanLin_toEuclideanLin hUnit (d_n ω)]; abel
    have hsn := norm_subsampleNewtonStep_sub_le hμβ hRoot hDeriv hLipJ (hH_symm ω) (hH_low ω)
      (x := x_n ω) (g := g_n ω)
    have hinexact : ‖(H_n ω)⁻¹.toEuclideanLin (g_n ω + (H_n ω).toEuclideanLin (d_n ω))‖ ≤
        μ_β⁻¹ * (η * (L * ‖x_n ω - xStar‖ + ‖g_n ω - F (x_n ω)‖)) := by
      refine (norm_inv_toEuclideanLin_le_of_smul_one_le (hH_symm ω) hμβ (hH_low ω) _).trans
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμβ.le))
      have hF := norm_apply_le_of_jacobian_loewner hμ hL hRoot hDeriv hJ_symm hJ_low hJ_upp (x_n ω)
      have hg_tri : ‖g_n ω‖ ≤ L * ‖x_n ω - xStar‖ + ‖g_n ω - F (x_n ω)‖ := by
        have h := norm_add_le (F (x_n ω)) (g_n ω - F (x_n ω)); rw [add_sub_cancel] at h; linarith
      exact ((hRes ω).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hg_tri hη_nn)
    have htri : ‖(x_n ω + d_n ω) - xStar‖ ≤
        ‖xSN - xStar‖ + ‖(H_n ω)⁻¹.toEuclideanLin (g_n ω + (H_n ω).toEuclideanLin (d_n ω))‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have halg : μ_β⁻¹ * (M / 2 * ‖x_n ω - xStar‖ ^ 2 +
          ‖(H_n ω - J (x_n ω)).toEuclideanLin (x_n ω - xStar)‖ + ‖g_n ω - F (x_n ω)‖) +
        μ_β⁻¹ * (η * (L * ‖x_n ω - xStar‖ + ‖g_n ω - F (x_n ω)‖)) =
      ((M / (2 * μ_β)) * ‖x_n ω - xStar‖ ^ 2 +
        (1 / μ_β) * ‖(H_n ω - J (x_n ω)).toEuclideanLin (x_n ω - xStar)‖ +
        (η * L / μ_β) * ‖x_n ω - xStar‖) + ((1 + η) / μ_β) * ‖g_n ω - F (x_n ω)‖ := by
      have := hμβ.ne'; field_simp; ring
    linarith
  have hi1 := hErr_sq.const_mul (M / (2 * μ_β)); have hi2 := hInt_hess.const_mul (1 / μ_β)
  have hi3 := hErr_int.const_mul (η * L / μ_β); have hi4 := hInt_grad.const_mul ((1 + η) / μ_β)
  have hi12 := hi1.add hi2; have hi123 := hi12.add hi3; have hi1234 := hi123.add hi4
  have hNext_asm : AEStronglyMeasurable (fun ω ↦ ‖(x_n ω + d_n ω) - xStar‖) P :=
    ((hErr_L2.aestronglyMeasurable.add hd_asm).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply]; abel)).norm
  have hInt_next : Integrable (fun ω ↦ ‖(x_n ω + d_n ω) - xStar‖) P :=
    hi1234.mono' hNext_asm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  have hint := integral_mono hInt_next hi1234 hpt
  rw [Pi.add_def, integral_add hi123 hi4, Pi.add_def, integral_add hi12 hi3, Pi.add_def,
    integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hint
  set En := ∫ ω, ‖x_n ω - xStar‖ ∂P
  have h1 := (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ M / (2 * μ_β))).trans_eq
    (show (M / (2 * μ_β)) * (γ * En ^ 2) = (M * γ / (2 * μ_β)) * En ^ 2 by ring)
  have h2 := (mul_le_mul_of_nonneg_left hHess_var (by positivity : 0 ≤ 1 / μ_β)).trans_eq
    (show (1 / μ_β) * ((σ / Real.sqrt β) * En) = (σ / (μ_β * Real.sqrt β)) * En by ring)
  have h3 := mul_le_mul_of_nonneg_left hGrad_var (by positivity : 0 ≤ (1 + η) / μ_β)
  linarith [show (M * γ / (2 * μ_β) * En + σ / (μ_β * Real.sqrt β) + η * L / μ_β) * En =
    (M * γ / (2 * μ_β)) * En ^ 2 + (σ / (μ_β * Real.sqrt β)) * En + (η * L / μ_β) * En by ring]

private lemma measurable_inv_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    {J : EuclideanSpace ℝ I → Matrix I I ℝ} {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hJ : Measurable J) (hF : Measurable F) :
    Measurable (fun z ↦ (J z)⁻¹.toEuclideanLin (F z)) := by
  have hJinv : Measurable (fun z ↦ (J z)⁻¹) := by
    have hinv : Measurable (fun M : Matrix I I ℝ ↦ M⁻¹) := by
      rw [show (fun M : Matrix I I ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
        funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
      exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
    exact hinv.comp hJ
  rw [show (fun z ↦ (J z)⁻¹.toEuclideanLin (F z)) =
      fun z ↦ WithLp.toLp 2 fun i ↦ ∑ k : I, (J z)⁻¹ i k * (F z).ofLp k from by
    ext z i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  refine (WithLp.measurable_toLp 2 (I → ℝ)).comp (measurable_pi_iff.2 fun i ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hJinv.eval_matrix (i := i) (j := k)).mul
    (((measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 (I → ℝ))).comp hF)

private lemma resolvent_nlTgcr_exact_grad_step_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {xStar : EuclideanSpace ℝ I}
    {μ L M μ_β σ γ η η_n : ℝ} {β : ℕ} {ζ : Fin β → Ω → Ξ} {x_n d_n : Ω → EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hμβ : 0 < μ_β) (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hη0 : 0 ≤ η_n) (hη : η_n ≤ η) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hJ_symm : ∀ z, (J z).IsSymm) (hJ_low : ∀ z, μ • (1 : Matrix I I ℝ) ≤ J z)
    (hJ_upp : ∀ z, J z ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hH_symm : ∀ ω, (batchHessAvg J_ξ ζ (x_n ω) ω).IsSymm)
    (hH_low : ∀ ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ ζ (x_n ω) ω)
    (hRes : ∀ ω, SatisfiesResidualCheck F
      (batchHessAvg J_ξ ζ (x_n ω) ω).toEuclideanLin η_n (x_n ω) (d_n ω))
    (hJξ_meas : Measurable (uncurry J_ξ)) (hζ_meas : ∀ j, AEMeasurable (ζ j) P)
    (hIndep_step : x_n ⟂ᵢ[P] (fun ω j ↦ ζ j ω)) (hIndep_batch : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hHess_L2 : ∀ z j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω))) 2 P)
    (hHess_unbiased : ∀ z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J z))
    (hHess_var : ∀ z j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hErr_L2 : MemLp (fun ω ↦ x_n ω - xStar) 2 P) (hd_asm : AEStronglyMeasurable d_n P)
    (hMoment : ∫ ω, ‖x_n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x_n ω - xStar‖ ∂P) ^ 2) :
    ∫ ω, ‖(x_n ω + d_n ω) - xStar‖ ∂P ≤
      ((1 + σ / (μ_β * Real.sqrt β)) * (M * γ / (2 * μ)) * (∫ ω, ‖x_n ω - xStar‖ ∂P) +
        σ / (μ_β * Real.sqrt β) + η * L / μ_β) * (∫ ω, ‖x_n ω - xStar‖ ∂P) := by
  have hη_nn : 0 ≤ η := hη0.trans hη
  have hJ_meas := measurable_of_lipschitz_jacobian hM hLipJ
  have hF_meas := measurable_of_hasFDerivAt hDeriv
  set w : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun z ↦ (J z)⁻¹.toEuclideanLin (F z)
  have hw_meas : Measurable w := measurable_inv_toEuclideanLin_apply hJ_meas hF_meas
  have hw_sm : StronglyMeasurable w :=
    (EuclideanSpace.equiv I ℝ).symm.continuous.comp_stronglyMeasurable
      (measurable_pi_iff.2 fun i ↦ (((measurable_pi_apply i).comp
        (WithLp.measurable_ofLp 2 (I → ℝ))).comp hw_meas)).stronglyMeasurable
  have hx_meas : AEMeasurable x_n P := aemeasurable_of_memLp_sub hErr_L2
  have hErr_int : Integrable (fun ω ↦ ‖x_n ω - xStar‖) P := (hErr_L2.integrable one_le_two).norm
  have hErr_sq : Integrable (fun ω ↦ ‖x_n ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hErr_L2.aestronglyMeasurable).1 hErr_L2
  have hu_norm (z) : ‖(z - xStar) - w z‖ ≤ (M / (2 * μ)) * ‖z - xStar‖ ^ 2 := by
    have hsn := norm_subsampleNewtonStep_sub_le hμ hRoot hDeriv hLipJ (hJ_symm z) (hJ_low z)
      (x := z) (g := F z)
    rw [subsampleNewtonStep_def, one_smul, show z - w z - xStar = (z - xStar) - w z by abel] at hsn
    exact hsn.trans_eq (by simp; ring)
  have hw_norm (z) : ‖w z‖ ≤ ‖z - xStar‖ + (M / (2 * μ)) * ‖z - xStar‖ ^ 2 := by
    linarith [hu_norm z, show ‖w z‖ ≤ ‖z - xStar‖ + ‖(z - xStar) - w z‖ by
      simpa only [sub_sub_cancel] using norm_sub_le (z - xStar) ((z - xStar) - w z)]
  have hw_dom := hErr_int.add (hErr_sq.const_mul (M / (2 * μ)))
  have hw_int : Integrable (fun ω ↦ w (x_n ω)) P :=
    hw_dom.mono' (hw_sm.aestronglyMeasurable.comp_aemeasurable hx_meas)
      (Eventually.of_forall fun ω ↦ hw_norm (x_n ω))
  obtain ⟨hInt_hess_w, hHess_w_L1⟩ := batchHessAvg_random_opNorm_vecField_variance_bound hβ J_ξ J ζ
    x_n w hσ hJξ_meas hJ_meas hw_meas hx_meas hw_int hζ_meas hIndep_step hIndep_batch hHess_L2
    (fun z j ↦ unbiased_toEuclideanLin_of_toEuclideanCLM z (w z) j
      (hHess_L2 z j) (hHess_unbiased z j)) hHess_var
  have hpt (ω : Ω) : ‖(x_n ω + d_n ω) - xStar‖ ≤
      (M / (2 * μ)) * ‖x_n ω - xStar‖ ^ 2 +
        (1 / μ_β) * ‖(batchHessAvg J_ξ ζ (x_n ω) ω - J (x_n ω)).toEuclideanLin (w (x_n ω))‖ +
        (η * L / μ_β) * ‖x_n ω - xStar‖ := by
    set z := x_n ω; set H := batchHessAvg J_ξ ζ z ω
    have hUnitH := isUnit_of_smul_one_le (hH_symm ω) hμβ (hH_low ω)
    have hJw : (J z).toEuclideanLin (w z) = F z :=
      toEuclideanLin_inv_toEuclideanLin (isUnit_of_smul_one_le (hJ_symm z) hμ (hJ_low z)) (F z)
    have hsplit : (z + d_n ω) - xStar =
        ((z - xStar) - w z) + H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z)) +
          H⁻¹.toEuclideanLin (H.toEuclideanLin (d_n ω) + F z) := by
      have h2 : H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z)) =
          w z - H⁻¹.toEuclideanLin (F z) := by
        rw [map_sub, LinearMap.sub_apply, hJw, map_sub, inv_toEuclideanLin_toEuclideanLin hUnitH]
      have h3 : H⁻¹.toEuclideanLin (H.toEuclideanLin (d_n ω) + F z) =
          d_n ω + H⁻¹.toEuclideanLin (F z) := by
        rw [map_add, inv_toEuclideanLin_toEuclideanLin hUnitH]
      rw [h2, h3]; abel
    have htri : ‖(z + d_n ω) - xStar‖ ≤
        ‖(z - xStar) - w z‖ + ‖H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z))‖ +
          ‖H⁻¹.toEuclideanLin (H.toEuclideanLin (d_n ω) + F z)‖ := by
      rw [hsplit]
      linarith [norm_add_le (((z - xStar) - w z) +
          H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z)))
          (H⁻¹.toEuclideanLin (H.toEuclideanLin (d_n ω) + F z)),
        norm_add_le ((z - xStar) - w z) (H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z)))]
    have hb2 : ‖H⁻¹.toEuclideanLin ((H - J z).toEuclideanLin (w z))‖ ≤
        (1 / μ_β) * ‖(H - J z).toEuclideanLin (w z)‖ :=
      (norm_inv_toEuclideanLin_le_of_smul_one_le (hH_symm ω) hμβ (hH_low ω)
        ((H - J z).toEuclideanLin (w z))).trans_eq (by rw [← one_div])
    have hF_le := norm_apply_le_of_jacobian_loewner hμ.le hL hRoot hDeriv hJ_symm hJ_low hJ_upp z
    have hres_le : ‖H.toEuclideanLin (d_n ω) + F z‖ ≤ η * (L * ‖z - xStar‖) :=
      ((satisfiesResidualCheck_iff.1 (hRes ω)).trans
        (mul_le_mul_of_nonneg_right hη (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hF_le hη_nn)
    have hb3 : ‖H⁻¹.toEuclideanLin (H.toEuclideanLin (d_n ω) + F z)‖ ≤
        (η * L / μ_β) * ‖z - xStar‖ :=
      ((norm_inv_toEuclideanLin_le_of_smul_one_le (hH_symm ω) hμβ (hH_low ω) _).trans
        (mul_le_mul_of_nonneg_left hres_le (inv_nonneg.2 hμβ.le))).trans_eq
        (by have := hμβ.ne'; field_simp)
    linarith [hu_norm z]
  have hi1 := hErr_sq.const_mul (M / (2 * μ))
  have hi2 := hInt_hess_w.const_mul (1 / μ_β)
  have hi3 := hErr_int.const_mul (η * L / μ_β)
  have hi12 := hi1.add hi2; have hi123 := hi12.add hi3
  have hNext_asm : AEStronglyMeasurable (fun ω ↦ ‖(x_n ω + d_n ω) - xStar‖) P :=
    ((hErr_L2.aestronglyMeasurable.add hd_asm).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply]; abel)).norm
  have hInt_next : Integrable (fun ω ↦ ‖(x_n ω + d_n ω) - xStar‖) P :=
    hi123.mono' hNext_asm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  have hint := integral_mono hInt_next hi123 hpt
  rw [Pi.add_def, integral_add hi12 hi3, Pi.add_def, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  set En := ∫ ω, ‖x_n ω - xStar‖ ∂P
  have h1 := (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ M / (2 * μ))).trans_eq
    (show (M / (2 * μ)) * (γ * En ^ 2) = (M * γ / (2 * μ)) * En ^ 2 by ring)
  have hw_int_le : ∫ ω, ‖w (x_n ω)‖ ∂P ≤ En + (M * γ / (2 * μ)) * En ^ 2 := by
    have hle := integral_mono hw_int.norm hw_dom fun ω ↦ hw_norm (x_n ω)
    rw [Pi.add_def, integral_add hErr_int (hErr_sq.const_mul _), integral_const_mul] at hle
    linarith
  have h2a := (mul_le_mul_of_nonneg_left hHess_w_L1 (by positivity : 0 ≤ 1 / μ_β)).trans_eq
    (show (1 / μ_β) * ((σ / Real.sqrt β) * ∫ ω, ‖w (x_n ω)‖ ∂P) =
      (σ / (μ_β * Real.sqrt β)) * ∫ ω, ‖w (x_n ω)‖ ∂P by ring)
  have h2b := mul_le_mul_of_nonneg_left hw_int_le (by positivity : 0 ≤ σ / (μ_β * Real.sqrt β))
  linarith [show ((1 + σ / (μ_β * Real.sqrt β)) * (M * γ / (2 * μ)) * En +
      σ / (μ_β * Real.sqrt β) + η * L / μ_β) * En =
    (M * γ / (2 * μ)) * En ^ 2 + (σ / (μ_β * Real.sqrt β)) * (En + (M * γ / (2 * μ)) * En ^ 2) +
      (η * L / μ_β) * En by ring]

end InternalHelpers

/-! ### 2. Connected Stochastic `nlTGCR` Convergence Theory -/

section StochasticNlTGCR

/-- One-step expected error bound for stochastic `nlTGCR` with subsampled gradient
`batchGradAvg F_ξ ξ (x_n ω) ω` and subsampled Hessian `batchHessAvg J_ξ ζ (x_n ω) ω`, deriving the
mini-batch gradient `L^1` error `C / √b_n` and Hessian variance `(σ / √β) * ∫ ω, ‖x_n ω - xStar‖ ∂P`
from fresh-batch independence, unbiasedness, covariance-trace `C^2`, and variance `σ^2`. -/
theorem stochastic_nlTgcr_noisy_step_bound {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {F_ξ : EuclideanSpace ℝ I → Ξ → EuclideanSpace ℝ I}
    {J : EuclideanSpace ℝ I → Matrix I I ℝ} {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ}
    {xStar : EuclideanSpace ℝ I} {μ L M μ_β C σ γ η_n : ℝ} {b_n β : ℕ}
    {ξ : Fin b_n → Ω → Ξ} {ζ : Fin β → Ω → Ξ} {x_n d_n : Ω → EuclideanSpace ℝ I}
    (hb : 0 < b_n) (hβ : 0 < β) (hμβ : 0 < μ_β) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hη : 0 ≤ η_n) (hRoot : F xStar = 0)
    (hDeriv : ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hJ_symm : ∀ x, (J x).IsSymm) (hJ_low : ∀ x, μ • (1 : Matrix I I ℝ) ≤ J x)
    (hJ_upp : ∀ x, J x ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x - J y)‖ ≤ M * ‖x - y‖)
    (hH_symm : ∀ ω, (batchHessAvg J_ξ ζ (x_n ω) ω).IsSymm)
    (hH_low : ∀ ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ ζ (x_n ω) ω)
    (hFξ_meas : Measurable (uncurry F_ξ)) (hJξ_meas : Measurable (uncurry J_ξ))
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hζ_meas : ∀ j, AEMeasurable (ζ j) P)
    (hIndep_grad_step : x_n ⟂ᵢ[P] (fun ω j ↦ ξ j ω))
    (hIndep_grad_batch : Pairwise fun i j ↦ ξ i ⟂ᵢ[P] ξ j)
    (hIndep_hess_step : x_n ⟂ᵢ[P] (fun ω j ↦ ζ j ω))
    (hIndep_hess_batch : Pairwise fun i j ↦ ζ i ⟂ᵢ[P] ζ j)
    (hGrad_L2 : ∀ x j, MemLp (fun ω ↦ F_ξ x (ξ j ω)) 2 P)
    (hGrad_unbiased : ∀ x j, ∫ ω, F_ξ x (ξ j ω) ∂P = F x)
    (hGrad_cov : ∀ x j, (TauCeti.covMatrix (P.map (fun ω ↦ F_ξ x (ξ j ω)))).trace ≤ C ^ 2)
    (hHess_L2 : ∀ x j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω))) 2 P)
    (hHess_unbiased : ∀ x j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (hHess_var : ∀ x j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hErr_L2 : MemLp (fun ω ↦ x_n ω - xStar) 2 P) (hd_asm : AEStronglyMeasurable d_n P)
    (hMoment : ∫ ω, ‖x_n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x_n ω - xStar‖ ∂P) ^ 2)
    (hRes : ∀ ω,
      ‖batchGradAvg F_ξ ξ (x_n ω) ω + (batchHessAvg J_ξ ζ (x_n ω) ω).toEuclideanLin (d_n ω)‖ ≤
        η_n * ‖batchGradAvg F_ξ ξ (x_n ω) ω‖) :
    ∫ ω, ‖(x_n ω + d_n ω) - xStar‖ ∂P ≤
      (M * γ / (2 * μ_β) * ∫ ω, ‖x_n ω - xStar‖ ∂P + σ / (μ_β * Real.sqrt β) + η_n * L / μ_β) *
        ∫ ω, ‖x_n ω - xStar‖ ∂P + ((1 + η_n) / μ_β) * (C / Real.sqrt b_n) := by
  obtain ⟨hGrad_mem, _, hGrad_L1⟩ := batchGradAvg_random_variance_bound hb F_ξ F ξ x_n hC
    hFξ_meas (measurable_of_hasFDerivAt hDeriv) (aemeasurable_of_memLp_sub hErr_L2) hξ_meas
    hIndep_grad_step hIndep_grad_batch hGrad_L2 hGrad_unbiased hGrad_cov
  obtain ⟨hInt_hess, hHess_L1⟩ := batchHessAvg_random_opNorm_variance_bound hβ J_ξ J ζ x_n xStar
    hσ hJξ_meas (measurable_of_lipschitz_jacobian hM hLipJ) (hErr_L2.integrable one_le_two)
    hζ_meas hIndep_hess_step hIndep_hess_batch hHess_L2
    (fun x j ↦ unbiased_toEuclideanLin_of_toEuclideanCLM x (x - xStar) j
      (hHess_L2 x j) (hHess_unbiased x j)) hHess_var
  exact abstract_nlTgcr_noisy_step_bound hμ hL hM hμβ hη le_rfl hRoot hDeriv hJ_symm hJ_low hJ_upp
    hLipJ hH_symm hH_low hRes hErr_L2 hd_asm hInt_hess
    ((hGrad_mem.integrable one_le_two).norm) hHess_L1 hGrad_L1 hMoment

private lemma contraction_tendsto_zero {Eseq : ℕ → ℝ} {R ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hnn : ∀ n, 0 ≤ Eseq n) (h0 : Eseq 0 ≤ R)
    (hstep : ∀ n, Eseq n ≤ R → Eseq (n + 1) ≤ ρ * Eseq n) :
    (∀ n, Eseq (n + 1) ≤ ρ * Eseq n) ∧ Tendsto Eseq atTop (𝓝 0) := by
  have hind (n : ℕ) : Eseq n ≤ R ∧ Eseq (n + 1) ≤ ρ * Eseq n := by
    induction n with
    | zero => exact ⟨h0, hstep 0 h0⟩
    | succ n ih =>
      have hnext := (ih.2.trans (mul_le_of_le_one_left (hnn n) hρ1.le)).trans ih.1
      exact ⟨hnext, hstep (n + 1) hnext⟩
  refine ⟨fun n ↦ (hind n).2, ?_⟩
  have hgeom (n : ℕ) : Eseq n ≤ ρ ^ n * Eseq 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ((hind n).2.trans (mul_le_mul_of_nonneg_left ih hρ0)).trans_eq (by rw [pow_succ']; ring)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ρ ^ n * Eseq 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hnn hgeom

private lemma sigma_and_eta_quarter_bounds {μ L μ_β σ η : ℝ} {β : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμβ : 0 < μ_β) (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hβ_bound : 16 * σ ^ 2 / μ_β ^ 2 ≤ (β : ℝ)) (hη_bound : η ≤ μ_β / (4 * L)) :
    σ / (μ_β * Real.sqrt β) ≤ 1 / 4 ∧ η * L / μ_β ≤ 1 / 4 := by
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨?_, (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη_bound hL.le) hμβ.le).trans_eq
    (by have := hL.ne'; have := hμβ.ne'; field_simp)⟩
  have hden_pos : 0 < μ_β * Real.sqrt β := mul_pos hμβ (Real.sqrt_pos.2 (Nat.cast_pos.2 hβ))
  have hmul : 16 * σ ^ 2 ≤ (β : ℝ) * μ_β ^ 2 := (div_le_iff₀ (sq_pos_of_pos hμβ)).1 hβ_bound
  have hsq : (4 * σ) ^ 2 ≤ (μ_β * Real.sqrt β) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg β)]; linarith
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  linarith [(sq_le_sq₀ (mul_nonneg (by positivity) hσ) hden_pos.le).1 hsq]

/-- Linear convergence of stochastic `nlTGCR` with exact gradients (`C = 0`) and unbiased
mini-batch Hessians `batchHessAvg J_ξ (ζ n) (x n ω) ω` on the paper's un-narrowed initial
neighborhood `∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ μ / (2 * M * γ)`, achieving geometric contraction factor
`13 / 16` via the resolvent identity under `16 * σ ^ 2 / μ_β ^ 2 ≤ β` and `η ≤ μ_β / (4 * L)`. -/
theorem stochastic_nlTgcr_unbiased_radius_convergence {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {xStar : EuclideanSpace ℝ I}
    {μ L M μ_β σ γ η : ℝ} {β : ℕ} {ηSeq : ℕ → ℝ}
    {ζ : ℕ → Fin β → Ω → Ξ} {x d : ℕ → Ω → EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hM : 0 < M) (hμβ : 0 < μ_β) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hβ : 0 < β) (hβ_bound : 16 * σ ^ 2 / μ_β ^ 2 ≤ (β : ℝ))
    (hη_seq : ∀ n, 0 ≤ ηSeq n ∧ ηSeq n ≤ η) (hη_bound : η ≤ μ_β / (4 * L)) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hJ_symm : ∀ z, (J z).IsSymm) (hJ_low : ∀ z, μ • (1 : Matrix I I ℝ) ≤ J z)
    (hJ_upp : ∀ z, J z ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hStep : ∀ n ω, x (n + 1) ω = x n ω + d n ω) (hErr_L2 : ∀ n, MemLp (fun ω ↦ x n ω - xStar) 2 P)
    (hH_symm : ∀ n ω, (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm)
    (hH_low : ∀ n ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω)
    (hRes : ∀ n ω, SatisfiesResidualCheck F
      (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin (ηSeq n) (x n ω) (d n ω))
    (hJξ_meas : Measurable (uncurry J_ξ)) (hζ_meas : ∀ n j, AEMeasurable (ζ n j) P)
    (hIndep_step : ∀ n, x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω))
    (hIndep_batch : ∀ n, Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j)
    (hHess_L2 : ∀ n z j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω))) 2 P)
    (hHess_unbiased : ∀ n z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J z))
    (hHess_var : ∀ n z j,
      ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hMoment : ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x n ω - xStar‖ ∂P) ^ 2)
    (hInit : ∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ μ / (2 * M * γ)) :
    (∀ n, ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P ≤ (13 / 16 : ℝ) * ∫ ω, ‖x n ω - xStar‖ ∂P) ∧
      Tendsto (fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) atTop (𝓝 0) := by
  have hL : 0 < L := hμ.trans_le hμL
  obtain ⟨hσ_term, hη_term⟩ := sigma_and_eta_quarter_bounds hμ hμL hμβ hσ hβ hβ_bound hη_bound
  refine contraction_tendsto_zero (Eseq := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) (ρ := 13 / 16)
    (by norm_num) (by norm_num) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hInit
    fun n hEn_le ↦ ?_
  have hd_asm : AEStronglyMeasurable (d n) P :=
    ((hErr_L2 (n + 1)).aestronglyMeasurable.sub (hErr_L2 n).aestronglyMeasurable).congr
      (Eventually.of_forall fun ω ↦ by simp [hStep n])
  have hone := resolvent_nlTgcr_exact_grad_step_bound hμ hL.le hM.le hμβ hσ hβ (hη_seq n).1
    (hη_seq n).2 hRoot hDeriv hJ_symm hJ_low hJ_upp hLipJ (hH_symm n) (hH_low n) (hRes n)
    hJξ_meas (hζ_meas n) (hIndep_step n) (hIndep_batch n) (hHess_L2 n) (hHess_unbiased n)
    (hHess_var n) (hErr_L2 n) hd_asm (hMoment n)
  rw [show ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P = ∫ ω, ‖(x n ω + d n ω) - xStar‖ ∂P by simp [hStep n]]
  have hquad : (M * γ / (2 * μ)) * (∫ ω, ‖x n ω - xStar‖ ∂P) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hEn_le (by positivity)).trans_eq
      (by have := hM.ne'; have := hγ.ne'; have := hμ.ne'; field_simp; ring)
  have hprod_le : (1 + σ / (μ_β * Real.sqrt β)) * ((M * γ / (2 * μ)) *
      (∫ ω, ‖x n ω - xStar‖ ∂P)) ≤ (5 / 4 : ℝ) * (1 / 4) :=
    mul_le_mul (by linarith) hquad
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)) (by norm_num)
  have hrate : (1 + σ / (μ_β * Real.sqrt β)) * (M * γ / (2 * μ)) *
      (∫ ω, ‖x n ω - xStar‖ ∂P) + σ / (μ_β * Real.sqrt β) + η * L / μ_β ≤ 13 / 16 := by
    linarith [hprod_le]
  exact hone.trans (mul_le_mul_of_nonneg_right hrate (integral_nonneg fun _ ↦ norm_nonneg _))

/-- Repaired `(3 / 4)`-rate linear convergence of stochastic `nlTGCR` with exact gradients (`C = 0`)
and unbiased mini-batch Hessians `batchHessAvg J_ξ (ζ n) (x n ω) ω` under
`16 * σ ^ 2 / μ_β ^ 2 ≤ β`, `ηSeq n ≤ η ≤ μ_β / (4 * L)`, and
`∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ max (μ_β / (2 * M * γ)) (2 * μ / (5 * M * γ))`. -/
theorem stochastic_nlTgcr_linear_convergence {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {xStar : EuclideanSpace ℝ I}
    {μ L M μ_β σ γ η : ℝ} {β : ℕ} {ηSeq : ℕ → ℝ}
    {ζ : ℕ → Fin β → Ω → Ξ} {x d : ℕ → Ω → EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hM : 0 < M) (hμβ : 0 < μ_β) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hβ : 0 < β) (hβ_bound : 16 * σ ^ 2 / μ_β ^ 2 ≤ (β : ℝ))
    (hη_seq : ∀ n, 0 ≤ ηSeq n ∧ ηSeq n ≤ η) (hη_bound : η ≤ μ_β / (4 * L)) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hJ_symm : ∀ z, (J z).IsSymm) (hJ_low : ∀ z, μ • (1 : Matrix I I ℝ) ≤ J z)
    (hJ_upp : ∀ z, J z ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hStep : ∀ n ω, x (n + 1) ω = x n ω + d n ω) (hErr_L2 : ∀ n, MemLp (fun ω ↦ x n ω - xStar) 2 P)
    (hH_symm : ∀ n ω, (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm)
    (hH_low : ∀ n ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω)
    (hRes : ∀ n ω, SatisfiesResidualCheck F
      (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin (ηSeq n) (x n ω) (d n ω))
    (hJξ_meas : Measurable (uncurry J_ξ)) (hζ_meas : ∀ n j, AEMeasurable (ζ n j) P)
    (hIndep_step : ∀ n, x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω))
    (hIndep_batch : ∀ n, Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j)
    (hHess_L2 : ∀ n z j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω))) 2 P)
    (hHess_unbiased : ∀ n z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J z))
    (hHess_var : ∀ n z j,
      ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hMoment : ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x n ω - xStar‖ ∂P) ^ 2)
    (hInit : ∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ max (μ_β / (2 * M * γ)) (2 * μ / (5 * M * γ))) :
    (∀ n, ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P ≤ (3 / 4 : ℝ) * ∫ ω, ‖x n ω - xStar‖ ∂P) ∧
      Tendsto (fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) atTop (𝓝 0) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hJ_meas := measurable_of_lipschitz_jacobian hM.le hLipJ
  obtain ⟨hσ_term, hη_term⟩ := sigma_and_eta_quarter_bounds hμ hμL hμβ hσ hβ hβ_bound hη_bound
  rcases le_max_iff.1 hInit with hInit_β | hInit_μ
  · refine contraction_tendsto_zero (Eseq := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) (ρ := 3 / 4)
      (by norm_num) (by norm_num) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hInit_β
      fun n hEn_le ↦ ?_
    obtain ⟨hInt_hess, hHess_L1⟩ := batchHessAvg_random_opNorm_variance_bound hβ J_ξ J (ζ n) (x n)
      xStar hσ hJξ_meas hJ_meas ((hErr_L2 n).integrable one_le_two) (hζ_meas n) (hIndep_step n)
      (hIndep_batch n) (hHess_L2 n)
      (fun z j ↦ unbiased_toEuclideanLin_of_toEuclideanCLM z (z - xStar) j
        (hHess_L2 n z j) (hHess_unbiased n z j)) (hHess_var n)
    have hd_asm : AEStronglyMeasurable (d n) P :=
      ((hErr_L2 (n + 1)).aestronglyMeasurable.sub (hErr_L2 n).aestronglyMeasurable).congr
        (Eventually.of_forall fun ω ↦ by simp [hStep n])
    have hone := abstract_nlTgcr_noisy_step_bound (C := 0) (b_n := 1) (g_n := fun ω ↦ F (x n ω))
      hμ.le hL.le hM.le hμβ (hη_seq n).1 (hη_seq n).2 hRoot hDeriv hJ_symm hJ_low hJ_upp hLipJ
      (hH_symm n) (hH_low n)
      (fun ω ↦ by rw [add_comm]; exact satisfiesResidualCheck_iff.1 (hRes n ω))
      (hErr_L2 n) hd_asm hInt_hess (by simp) hHess_L1 (by simp) (hMoment n)
    rw [show ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P = ∫ ω, ‖(x n ω + d n ω) - xStar‖ ∂P by simp [hStep n]]
    simp only [zero_div, mul_zero, add_zero] at hone
    have hquad : M * γ / (2 * μ_β) * (∫ ω, ‖x n ω - xStar‖ ∂P) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hEn_le (by positivity)).trans_eq
        (by have := hM.ne'; have := hγ.ne'; have := hμβ.ne'; field_simp; ring)
    exact hone.trans (mul_le_mul_of_nonneg_right (by linarith)
      (integral_nonneg fun _ ↦ norm_nonneg _))
  · refine contraction_tendsto_zero (Eseq := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) (ρ := 3 / 4)
      (by norm_num) (by norm_num) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hInit_μ
      fun n hEn_le ↦ ?_
    have hd_asm : AEStronglyMeasurable (d n) P :=
      ((hErr_L2 (n + 1)).aestronglyMeasurable.sub (hErr_L2 n).aestronglyMeasurable).congr
        (Eventually.of_forall fun ω ↦ by simp [hStep n])
    have hone := resolvent_nlTgcr_exact_grad_step_bound hμ hL.le hM.le hμβ hσ hβ (hη_seq n).1
      (hη_seq n).2 hRoot hDeriv hJ_symm hJ_low hJ_upp hLipJ (hH_symm n) (hH_low n) (hRes n)
      hJξ_meas (hζ_meas n) (hIndep_step n) (hIndep_batch n) (hHess_L2 n) (hHess_unbiased n)
      (hHess_var n) (hErr_L2 n) hd_asm (hMoment n)
    rw [show ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P = ∫ ω, ‖(x n ω + d n ω) - xStar‖ ∂P by simp [hStep n]]
    have hquad : (M * γ / (2 * μ)) * (∫ ω, ‖x n ω - xStar‖ ∂P) ≤ 1 / 5 :=
      (mul_le_mul_of_nonneg_left hEn_le (by positivity)).trans_eq
        (by have := hM.ne'; have := hγ.ne'; have := hμ.ne'; field_simp)
    have hprod_le : (1 + σ / (μ_β * Real.sqrt β)) * ((M * γ / (2 * μ)) *
        (∫ ω, ‖x n ω - xStar‖ ∂P)) ≤ (5 / 4 : ℝ) * (1 / 5) :=
      mul_le_mul (by linarith) hquad
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)) (by norm_num)
    have hrate : (1 + σ / (μ_β * Real.sqrt β)) * (M * γ / (2 * μ)) *
        (∫ ω, ‖x n ω - xStar‖ ∂P) + σ / (μ_β * Real.sqrt β) + η * L / μ_β ≤ 3 / 4 := by
      linarith [hprod_le]
    exact hone.trans (mul_le_mul_of_nonneg_right hrate (integral_nonneg fun _ ↦ norm_nonneg _))

private lemma l2CondNumber_bounds_of_loewner {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℝ} {μ_β L_β : ℝ} (hSymm : H.IsSymm) (hμβ : 0 < μ_β)
    (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) :
    1 ≤ H.l2CondNumber ∧ H.l2CondNumber ≤ L_β / μ_β := by
  have hPD := posDef_of_smul_one_le hSymm hμβ hLow
  let lam := hPD.isHermitian.eigenvalues; let eigs := Set.range lam
  have hfin : eigs.Finite := Set.finite_range _
  have hmem_min : sInf eigs ∈ eigs := IsCompact.sInf_mem hfin.isCompact (Set.range_nonempty _)
  have hmem_max : sSup eigs ∈ eigs := IsCompact.sSup_mem hfin.isCompact (Set.range_nonempty _)
  have hIcc (i : I) : lam i ∈ Set.Icc (sInf eigs) (sSup eigs) :=
    ⟨csInf_le hfin.bddBelow ⟨i, rfl⟩, le_csSup hfin.bddAbove ⟨i, rfl⟩⟩
  have hmin : IsLeast (spectrum ℝ H) (sInf eigs) := by
    rw [hPD.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨hmem_min, fun _ ⟨i, hi⟩ ↦ hi ▸ (hIcc i).1⟩
  have hmax : IsGreatest (spectrum ℝ H) (sSup eigs) := by
    rw [hPD.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨hmem_max, fun _ ⟨i, hi⟩ ↦ hi ▸ (hIcc i).2⟩
  rw [hPD.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax]
  obtain ⟨imin, himin⟩ := hmem_min; obtain ⟨imax, himax⟩ := hmem_max; obtain ⟨i₀⟩ := ‹Nonempty I›
  have hge : μ_β ≤ sInf eigs := himin ▸ eigenvalues_ge_of_smul_one_le hSymm hLow imin
  have hle : sSup eigs ≤ L_β := himax ▸ eigenvalues_le_of_le_smul_one hSymm hUpp imax
  have hmin_pos : 0 < sInf eigs := hμβ.trans_le hge
  have hmin_le_max : sInf eigs ≤ sSup eigs := (hIcc i₀).1.trans (hIcc i₀).2
  exact ⟨(one_le_div hmin_pos).2 hmin_le_max, (div_le_div_of_nonneg_right hle hmin_pos.le).trans
    (div_le_div_of_nonneg_left (hmin_pos.le.trans (hmin_le_max.trans hle)) hμβ hge)⟩

private lemma linNlTgcrX_satisfiesResidualCheck_of_chebyshev {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {H : Matrix I I ℝ}
    {x₀ x₁ : EuclideanSpace ℝ I} {μ_β L_β η_n : ℝ} {m k : ℕ}
    (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β) (hm : 0 < m)
    (hk : 2 * ((Real.sqrt (L_β / μ_β) - 1) / (Real.sqrt (L_β / μ_β) + 1)) ^ k ≤ η_n)
    (hx₁ : x₁ = linNlTgcrX (fun z ↦ F x₀ + H.toEuclideanLin (z - x₀)) H x₀ m k)
    (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) :
    0 ≤ η_n ∧ SatisfiesResidualCheck F H.toEuclideanLin η_n x₀ (x₁ - x₀) := by
  have h1_le_rat : 1 ≤ Real.sqrt (L_β / μ_β) := by
    rw [Real.le_sqrt zero_le_one (div_nonneg (hμβ.le.trans hLβ) hμβ.le), one_pow]
    exact (one_le_div hμβ).2 hLβ
  refine ⟨(mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.2 h1_le_rat)
    (by positivity)) k)).trans hk, satisfiesResidualCheck_iff.2 ?_⟩
  set b := H.toEuclideanLin x₀ - F x₀
  have htgcr : x₁ = tgcrX H b x₀ m k := by rw [hx₁, linNlTgcrX_eq_tgcrX _ H x₀ hm k]; simp [b]
  have hres_eq : ‖H.toEuclideanLin (x₁ - x₀) + F x₀‖ = ‖tgcrR H b x₀ m k‖ := by
    rw [htgcr, tgcrR_eq_linearResidual, Matrix.linearResidual_def, map_sub, ← norm_neg]
    exact congrArg norm (by simp [b]; abel)
  have hr0_eq : ‖tgcrR H b x₀ m 0‖ = ‖F x₀‖ := by
    rw [tgcrR_zero, Matrix.linearResidual_def, show b - H.toEuclideanLin x₀ = -F x₀ by simp [b],
      norm_neg]
  have hcheb := norm_tgcrR_le_chebyshev_l2CondNumber_of_posDef
    (posDef_of_smul_one_le hSymm hμβ hLow) b x₀ hm k
  rw [hres_eq]; rw [hr0_eq] at hcheb
  obtain ⟨hκ1, hκ_le⟩ := l2CondNumber_bounds_of_loewner hSymm hμβ hLow hUpp
  have hs1 : 1 ≤ Real.sqrt H.l2CondNumber := by
    rw [Real.le_sqrt zero_le_one (zero_le_one.trans hκ1), one_pow]; exact hκ1
  have hs_le : Real.sqrt H.l2CondNumber ≤ Real.sqrt (L_β / μ_β) := Real.sqrt_le_sqrt hκ_le
  have hfrac_le : (Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1) ≤
      (Real.sqrt (L_β / μ_β) - 1) / (Real.sqrt (L_β / μ_β) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpow_le : 2 * ((Real.sqrt H.l2CondNumber - 1) / (Real.sqrt H.l2CondNumber + 1)) ^ k ≤ η_n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 hs1) (by positivity))
      hfrac_le k) zero_le_two).trans hk
  exact hcheb.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (F x₀)))

private lemma nonempty_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h; have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1; exact zero_ne_one h1

/-- Linear convergence of stochastic `nlTGCR(m)` (`0 < m`) on the paper's un-narrowed initial
neighborhood `∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ μ / (2 * M * γ)` when each outer iterate `x (n + 1) ω` is
computed by `kInner n` inner steps of linearized `linNlTgcrX` on the unbiased subsampled Hessian
`batchHessAvg J_ξ (ζ n) (x n ω) ω` (`μ_β • 1 ≤ H_n ≤ L_β • 1`). -/
theorem stochastic_linNlTgcr_unbiased_radius_convergence {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {xStar : EuclideanSpace ℝ I}
    {μ L M μ_β L_β σ γ η : ℝ} {β m : ℕ} {kInner : ℕ → ℕ} {ηSeq : ℕ → ℝ}
    {ζ : ℕ → Fin β → Ω → Ξ} {x : ℕ → Ω → EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hM : 0 < M) (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β) (hσ : 0 ≤ σ)
    (hγ : 0 < γ) (hβ : 0 < β) (hm : 0 < m) (hβ_bound : 16 * σ ^ 2 / μ_β ^ 2 ≤ (β : ℝ))
    (hkInner : ∀ n,
      2 * ((Real.sqrt (L_β / μ_β) - 1) / (Real.sqrt (L_β / μ_β) + 1)) ^ kInner n ≤ ηSeq n)
    (hη_le : ∀ n, ηSeq n ≤ η) (hη_bound : η ≤ μ_β / (4 * L)) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hJ_symm : ∀ z, (J z).IsSymm) (hJ_low : ∀ z, μ • (1 : Matrix I I ℝ) ≤ J z)
    (hJ_upp : ∀ z, J z ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hStep : ∀ n ω, x (n + 1) ω = linNlTgcrX
      (fun z ↦ F (x n ω) + (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin (z - x n ω))
      (batchHessAvg J_ξ (ζ n) (x n ω) ω) (x n ω) m (kInner n))
    (hH_symm : ∀ n ω, (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm)
    (hH_low : ∀ n ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω)
    (hH_upp : ∀ n ω, batchHessAvg J_ξ (ζ n) (x n ω) ω ≤ L_β • (1 : Matrix I I ℝ))
    (hJξ_meas : Measurable (uncurry J_ξ)) (hζ_meas : ∀ n j, AEMeasurable (ζ n j) P)
    (hIndep_step : ∀ n, x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω))
    (hIndep_batch : ∀ n, Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j)
    (hHess_L2 : ∀ n z j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω))) 2 P)
    (hHess_unbiased : ∀ n z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J z))
    (hHess_var : ∀ n z j,
      ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hErr_L2 : ∀ n, MemLp (fun ω ↦ x n ω - xStar) 2 P)
    (hMoment : ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x n ω - xStar‖ ∂P) ^ 2)
    (hInit : ∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ μ / (2 * M * γ)) :
    (∀ n, ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P ≤ (13 / 16 : ℝ) * ∫ ω, ‖x n ω - xStar‖ ∂P) ∧
      Tendsto (fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) atTop (𝓝 0) := by
  have hres (n : ℕ) := fun ω ↦ linNlTgcrX_satisfiesResidualCheck_of_chebyshev hμβ hLβ hm (hkInner n)
    (hStep n ω) (hH_symm n ω) (hH_low n ω) (hH_upp n ω)
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  exact stochastic_nlTgcr_unbiased_radius_convergence (d := fun n ω ↦ x (n + 1) ω - x n ω)
    hμ hμL hM hμβ hσ hγ hβ hβ_bound (fun n ↦ ⟨(hres n ω₀).1, hη_le n⟩) hη_bound hRoot hDeriv
    hJ_symm hJ_low hJ_upp hLipJ (fun n ω ↦ (add_sub_cancel (x n ω) (x (n + 1) ω)).symm) hErr_L2
    hH_symm hH_low (fun n ω ↦ (hres n ω).2) hJξ_meas hζ_meas hIndep_step hIndep_batch hHess_L2
    hHess_unbiased hHess_var hMoment hInit

/-- `(3 / 4)`-rate linear convergence of stochastic `nlTGCR(m)` (`0 < m`) when each outer iterate
`x (n + 1) ω` is computed by `kInner n` inner steps of linearized `linNlTgcrX` on the subsampled
Hessian `batchHessAvg J_ξ (ζ n) (x n ω) ω` (`μ_β • 1 ≤ H_n ≤ L_β • 1`), deriving
`SatisfiesResidualCheck` automatically from the positive-definite Chebyshev residual bound. -/
theorem stochastic_linNlTgcr_linear_convergence {I Ξ Ω : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {J : EuclideanSpace ℝ I → Matrix I I ℝ}
    {J_ξ : EuclideanSpace ℝ I → Ξ → Matrix I I ℝ} {xStar : EuclideanSpace ℝ I}
    {μ L M μ_β L_β σ γ η : ℝ} {β m : ℕ} {kInner : ℕ → ℕ} {ηSeq : ℕ → ℝ}
    {ζ : ℕ → Fin β → Ω → Ξ} {x : ℕ → Ω → EuclideanSpace ℝ I}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hM : 0 < M) (hμβ : 0 < μ_β) (hLβ : μ_β ≤ L_β) (hσ : 0 ≤ σ)
    (hγ : 0 < γ) (hβ : 0 < β) (hm : 0 < m) (hβ_bound : 16 * σ ^ 2 / μ_β ^ 2 ≤ (β : ℝ))
    (hkInner : ∀ n,
      2 * ((Real.sqrt (L_β / μ_β) - 1) / (Real.sqrt (L_β / μ_β) + 1)) ^ kInner n ≤ ηSeq n)
    (hη_le : ∀ n, ηSeq n ≤ η) (hη_bound : η ≤ μ_β / (4 * L)) (hRoot : F xStar = 0)
    (hDeriv : ∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z)
    (hJ_symm : ∀ z, (J z).IsSymm) (hJ_low : ∀ z, μ • (1 : Matrix I I ℝ) ≤ J z)
    (hJ_upp : ∀ z, J z ≤ L • (1 : Matrix I I ℝ))
    (hLipJ : ∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖)
    (hStep : ∀ n ω, x (n + 1) ω = linNlTgcrX
      (fun z ↦ F (x n ω) + (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin (z - x n ω))
      (batchHessAvg J_ξ (ζ n) (x n ω) ω) (x n ω) m (kInner n))
    (hH_symm : ∀ n ω, (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm)
    (hH_low : ∀ n ω, μ_β • (1 : Matrix I I ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω)
    (hH_upp : ∀ n ω, batchHessAvg J_ξ (ζ n) (x n ω) ω ≤ L_β • (1 : Matrix I I ℝ))
    (hJξ_meas : Measurable (uncurry J_ξ)) (hζ_meas : ∀ n j, AEMeasurable (ζ n j) P)
    (hIndep_step : ∀ n, x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω))
    (hIndep_batch : ∀ n, Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j)
    (hHess_L2 : ∀ n z j, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω))) 2 P)
    (hHess_unbiased : ∀ n z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J z))
    (hHess_var : ∀ n z j,
      ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hErr_L2 : ∀ n, MemLp (fun ω ↦ x n ω - xStar) 2 P)
    (hMoment : ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x n ω - xStar‖ ∂P) ^ 2)
    (hInit : ∫ ω, ‖x 0 ω - xStar‖ ∂P ≤ max (μ_β / (2 * M * γ)) (2 * μ / (5 * M * γ))) :
    (∀ n, ∫ ω, ‖x (n + 1) ω - xStar‖ ∂P ≤ (3 / 4 : ℝ) * ∫ ω, ‖x n ω - xStar‖ ∂P) ∧
      Tendsto (fun n ↦ ∫ ω, ‖x n ω - xStar‖ ∂P) atTop (𝓝 0) := by
  have hres (n : ℕ) := fun ω ↦ linNlTgcrX_satisfiesResidualCheck_of_chebyshev hμβ hLβ hm (hkInner n)
    (hStep n ω) (hH_symm n ω) (hH_low n ω) (hH_upp n ω)
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  exact stochastic_nlTgcr_linear_convergence (d := fun n ω ↦ x (n + 1) ω - x n ω)
    hμ hμL hM hμβ hσ hγ hβ hβ_bound (fun n ↦ ⟨(hres n ω₀).1, hη_le n⟩) hη_bound hRoot hDeriv
    hJ_symm hJ_low hJ_upp hLipJ (fun n ω ↦ (add_sub_cancel (x n ω) (x (n + 1) ω)).symm) hErr_L2
    hH_symm hH_low (fun n ω ↦ (hres n ω).2) hJξ_meas hζ_meas hIndep_step hIndep_batch hHess_L2
    hHess_unbiased hHess_var hMoment hInit

end StochasticNlTGCR

end Papers.arxiv_2210_12573
