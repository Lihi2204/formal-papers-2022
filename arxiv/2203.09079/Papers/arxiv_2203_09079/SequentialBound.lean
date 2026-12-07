module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Jimyeong Kim, "On the
   convergence of decentralized gradient descent with diminishing stepsize, revisited",
   arXiv:2203.09079v2, https://arxiv.org/abs/2203.09079v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09079.Mixing

import TauCeti.Analysis.Calculus.Gradient

/-!
# Sequential Error Inequalities, Uniform Boundedness, Consensus Rate, and Sharpness

This module formalizes the coupled sequential inequalities for the consensus-averaged optimality
error and consensus disagreement, uniform trajectory boundedness under small initial stepsize,
the consensus-error convergence rate, and the two-agent non-convex quadratic sharpness analysis
from Woocheol Choi and Jimyeong Kim, *On the convergence of decentralized gradient descent with
diminishing stepsize, revisited* (`arXiv:2203.09079v2`, Sections 3 and 4, and Theorem 2.1).

## Main declarations

* **Sequential error inequalities (Section 3)**:
  - `Papers.arxiv_2203_09079.inner_gradient_dgdTotalCost_sub_dgdOpt_ge`,
    `Papers.arxiv_2203_09079.norm_dgdAvg_sub_stepsize_gradient_le`,
    `Papers.arxiv_2203_09079.norm_dgdAvgVec_dgdStep_sub_le`,
    `Papers.arxiv_2203_09079.norm_dgdAvgVec_dgdIter_succ_sub_le`,
    `Papers.arxiv_2203_09079.norm_dgdStep_sub_dgdAvgVec_le`,
    `Papers.arxiv_2203_09079.norm_dgdIter_succ_sub_dgdAvgVec_le`.
* **Uniform boundedness and consensus error estimate (Section 4, Theorem 2.1, Remark 2.4)**:
  - `Papers.arxiv_2203_09079.dgdUniformBoundR`,
    `Papers.arxiv_2203_09079.dgdUniformBoundR_nonneg`,
    `Papers.arxiv_2203_09079.dgdIter_uniform_bound`,
    `Papers.arxiv_2203_09079.consensus_error_bound_of_uniform_bound`,
    `Papers.arxiv_2203_09079.consensus_error_bound`.
* **Two-agent sharpness construction and counterexample on sub-eigenspace (Subsection 4.1)**:
  - `Papers.arxiv_2203_09079.sharpnessCost`,
    `Papers.arxiv_2203_09079.sharpnessLip`,
    `Papers.arxiv_2203_09079.sharpnessMatrix`,
    `Papers.arxiv_2203_09079.sharpnessStepMatrix`,
    `Papers.arxiv_2203_09079.sharpnessMaxEig`,
    `Papers.arxiv_2203_09079.sharpnessMaxEigVec`,
    `Papers.arxiv_2203_09079.sharpness_eigenvalue_gt_one`,
    `Papers.arxiv_2203_09079.sharpness_dgd_diverges_of_not_orth`,
    `Papers.arxiv_2203_09079.sharpness_dgd_diverges_of_same_sign`,
    `Papers.arxiv_2203_09079.sharpness_dgd_converges_counterexample`,
    `Papers.arxiv_2203_09079.sharpness_threshold_instantiation`,
    `Papers.arxiv_2203_09079.sharpness_threshold_tendsto_atTop`,
    `Papers.arxiv_2203_09079.sharpness_threshold_tendsto_nhdsWithin_zero`.

## Source correspondence

* `Unconstrained_DGD_with_general_stepsize.tex` (`arXiv:2203.09079v2`):
  - Section 3:
    - Nesterov interpolation inequality and Eq. (3.5) (`line 381`):
      `inner_gradient_dgdTotalCost_sub_dgdOpt_ge`, `norm_dgdAvg_sub_stepsize_gradient_le`.
    - Lemma 3.1 (`line 349`, Eq. (3.3)):
      `norm_dgdAvgVec_dgdStep_sub_le`, `norm_dgdAvgVec_dgdIter_succ_sub_le`.
    - Lemma 3.2 (`line 407`, Eq. (3.7)):
      `norm_dgdStep_sub_dgdAvgVec_le`, `norm_dgdIter_succ_sub_dgdAvgVec_le`.
  - Section 4 and Section 2.1:
    - Theorem 4.1 (`line 450`, Eq. (4.1)):
      `dgdUniformBoundR`, `dgdIter_uniform_bound`.
    - Theorem 2.1 (`line 267`, Eq. (2.5)) and Remark 2.4 (`line 328`):
      `consensus_error_bound_of_uniform_bound`, `consensus_error_bound`.
  - Subsection 4.1:
    - Lemma 4.1 (`line 538`, Eq. (4.5)):
      `sharpnessCost`, `sharpnessMatrix`, `sharpnessStepMatrix`, `sharpness_eigenvalue_gt_one`,
      `sharpness_dgd_diverges_of_not_orth`, `sharpness_dgd_converges_counterexample`.
    - Corollary 4.3 (`line 585`, Eqs. (4.6), (4.7)):
      `sharpness_threshold_instantiation`, `sharpness_threshold_tendsto_atTop`,
      `sharpness_threshold_tendsto_nhdsWithin_zero`.

## Formalization Notes

* In Lemma 4.1 (`Unconstrained_DGD_with_general_stepsize.tex:538`), the statement asserts that
  the two-agent system with `f₁(x) = a₁ x²`, `f₂(x) = -a₂ x²`, and `W = !![1 - γ, γ; γ, 1 - γ]`
  diverges for *any* initial state `(x₁(0), x₂(0)) ∈ (ℝ \ {0})²` whenever
  `α > γ (a₁ - a₂) / (2 a₁ a₂)`. Because `M` is symmetric with eigenvalues `λ_+ > 1` and
  `λ_- ∈ (-1, 1)` when `α` is close to the threshold, initial states lying on the one-dimensional
  `λ_-`-eigenspace converge geometrically to `(0, 0)` despite having nonzero coordinates;
  `sharpness_dgd_converges_counterexample` exhibits the explicit witness
  `(a₁, a₂, γ, α) = (2, 1, 1/4, 1/8)` and `(x₁(0), x₂(0)) = (2, 3 - √13)`.
-/

public section

namespace Papers.arxiv_2203_09079

open Filter Set Topology
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Sequential Error Inequalities -/

section SequentialEstimates

variable {m d : ℕ}

/-- Nesterov strong-convexity–smoothness interpolation inequality for `dgdTotalCost f` evaluated
at `x` and the unique global minimizer `dgdOpt f`. -/
theorem inner_gradient_dgdTotalCost_sub_dgdOpt_ge [NeZero m] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (x : EuclideanSpace ℝ (Fin d)) :
    dgdEta μ (dgdMaxLip L_loc) * ‖x - dgdOpt f‖ ^ 2 +
      (μ + dgdMaxLip L_loc)⁻¹ * ‖∇ (dgdTotalCost f) x‖ ^ 2 ≤
      ⟪∇ (dgdTotalCost f) x, x - dgdOpt f⟫_ℝ := by
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ
    hf.dgdMaxLip_pos hsc hf.hasLipschitzGrad_dgdTotalCost x (dgdOpt f)
  rw [gradient_dgdTotalCost_dgdOpt hμ hsc, sub_zero, one_div] at hnest
  simpa only [dgdEta_def] using hnest

/-- Averaged gradient-step contraction at `dgdAvg X`: for `0 ≤ α ≤ 2 / (μ + L)`,
`‖dgdAvg X - dgdOpt f - α • ∇ (dgdTotalCost f) (dgdAvg X)‖ ≤ (1 - η * α) * ‖dgdAvg X - dgdOpt f‖`.
-/
theorem norm_dgdAvg_sub_stepsize_gradient_le [NeZero m] {L_loc : Fin m → ℝ} {μ α : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (hα0 : 0 ≤ α) (hα : α ≤ 2 / (μ + dgdMaxLip L_loc))
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖dgdAvg X - dgdOpt f - α • ∇ (dgdTotalCost f) (dgdAvg X)‖ ≤
      (1 - dgdEta μ (dgdMaxLip L_loc) * α) * ‖dgdAvg X - dgdOpt f‖ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [Subsingleton.elim (dgdAvg X) (dgdOpt f), sub_self, gradient_dgdTotalCost_dgdOpt hμ hsc,
      smul_zero, sub_zero, norm_zero, mul_zero]
  · have : NeZero d := ⟨hd⟩
    set L : ℝ := dgdMaxLip L_loc
    set η : ℝ := dgdEta μ L
    set xbar : EuclideanSpace ℝ (Fin d) := dgdAvg X
    set xstar : EuclideanSpace ℝ (Fin d) := dgdOpt f
    set g : EuclideanSpace ℝ (Fin d) := ∇ (dgdTotalCost f) xbar
    have hL : 0 < L := hf.dgdMaxLip_pos
    have hμL : μ ≤ L := le_dgdMaxLip_of_strongConvexOn hf hsc
    have hsum : 0 < μ + L := add_pos hμ hL
    have hη_le : η ≤ (μ + L) / 2 := by
      dsimp only [η]
      rw [dgdEta_def, div_le_div_iff₀ hsum zero_lt_two]
      nlinarith [sq_nonneg (L - μ)]
    have hα_mul : α * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hα
    have hηα : η * α ≤ 1 := by
      have h1 : η * α ≤ (μ + L) / 2 * α := mul_le_mul_of_nonneg_right hη_le hα0
      linarith
    have hrhs_nn : 0 ≤ (1 - η * α) * ‖xbar - xstar‖ :=
      mul_nonneg (sub_nonneg.mpr hηα) (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
    have hexp : ‖xbar - xstar - α • g‖ ^ 2 =
        ‖xbar - xstar‖ ^ 2 - 2 * α * ⟪g, xbar - xstar⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hnest : η * ‖xbar - xstar‖ ^ 2 + (μ + L)⁻¹ * ‖g‖ ^ 2 ≤ ⟪g, xbar - xstar⟫_ℝ :=
      inner_gradient_dgdTotalCost_sub_dgdOpt_ge hf hμ hsc xbar
    have h2α : 2 * α * (η * ‖xbar - xstar‖ ^ 2 + (μ + L)⁻¹ * ‖g‖ ^ 2) ≤
        2 * α * ⟪g, xbar - xstar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hnest (by linarith)
    have hα_inv : α ≤ 2 * (μ + L)⁻¹ := by simpa only [div_eq_mul_inv] using hα
    have hg_term : (α ^ 2 - 2 * α * (μ + L)⁻¹) * ‖g‖ ^ 2 ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      nlinarith
    have hsq_bound : ‖xbar - xstar - α • g‖ ^ 2 ≤ (1 - 2 * η * α) * ‖xbar - xstar‖ ^ 2 := by
      linarith
    rw [mul_pow]
    nlinarith [sq_nonneg (η * α), sq_nonneg ‖xbar - xstar‖]

private lemma sqrt_mul_inv_sum_norm_sub_dgdAvg_le [NeZero m]
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    Real.sqrt m * ((m : ℝ)⁻¹ * ∑ i, ‖X i - dgdAvg X‖) ≤ ‖X - dgdAvgVec X‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hlhs_nn : 0 ≤ Real.sqrt m * ((m : ℝ)⁻¹ * ∑ i, ‖X i - dgdAvg X‖) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine (sq_le_sq₀ hlhs_nn (norm_nonneg _)).mp ?_
  have hcs : (∑ i : Fin m, ‖X i - dgdAvg X‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖X i - dgdAvg X‖ ^ 2 := by
    set a : Fin m → ℝ := fun i ↦ ‖X i - dgdAvg X‖
    change (∑ i, a i) ^ 2 ≤ (m : ℝ) * ∑ i, a i ^ 2
    have hpair : ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin m)), 2 * a p.1 * a p.2 ≤
        ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin m)), (a p.1 ^ 2 + a p.2 ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (a p.1 - a p.2)]
    rw [Finset.sum_product, Finset.sum_product] at hpair
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq] at hpair ⊢
    nlinarith
  rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, dgdAvgVec_apply]
  have hmul : (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, ‖X i - dgdAvg X‖) ^ 2) ≤
      (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖X i - dgdAvg X‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) hm_pos.le
  have hsimp : (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖X i - dgdAvg X‖ ^ 2)) =
      ∑ i : Fin m, ‖X i - dgdAvg X‖ ^ 2 := by
    field_simp [hm_pos.ne']
  exact hmul.trans_eq hsimp

/-- Single-step bound on the distance between the consensus-averaged iterate
`dgdAvgVec (dgdStep W f α X)` and the replicated minimizer `dgdOptVec f` (Lemma 3.1). -/
theorem norm_dgdAvgVec_dgdStep_sub_le [NeZero m] {L_loc : Fin m → ℝ} {μ α : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (hW : W ∈ doublyStochastic ℝ (Fin m)) (hα0 : 0 ≤ α)
    (hα : α ≤ 2 / (μ + dgdMaxLip L_loc))
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖dgdAvgVec (dgdStep W f α X) - dgdOptVec f‖ ≤
      (1 - dgdEta μ (dgdMaxLip L_loc) * α) * ‖dgdAvgVec X - dgdOptVec f‖ +
        dgdMaxLip L_loc * α * ‖X - dgdAvgVec X‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  set L : ℝ := dgdMaxLip L_loc
  have hsplit : dgdAvg (dgdStep W f α X) - dgdOpt f =
      (dgdAvg X - dgdOpt f - α • ∇ (dgdTotalCost f) (dgdAvg X)) +
        α • ((m : ℝ)⁻¹ • ∑ i, (∇ (f i) (dgdAvg X) - ∇ (f i) (X i))) := by
    rw [dgdAvg_dgdStep_of_mem_doublyStochastic hW, hf.gradient_dgdTotalCost (dgdAvg X)]
    simp only [dgdAvg_def, dgdGradStack_def, Finset.sum_sub_distrib, smul_sub]
    abel
  have h1 : ‖dgdAvg (dgdStep W f α X) - dgdOpt f‖ ≤
      (1 - dgdEta μ L * α) * ‖dgdAvg X - dgdOpt f‖ +
        L * α * ((m : ℝ)⁻¹ * ∑ i, ‖X i - dgdAvg X‖) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add
      (norm_dgdAvg_sub_stepsize_gradient_le hf hμ hsc hα0 hα X) ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0,
      Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hsum_le : ‖∑ i, (∇ (f i) (dgdAvg X) - ∇ (f i) (X i))‖ ≤
        L * ∑ i, ‖X i - dgdAvg X‖ := by
      calc
        ‖∑ i, (∇ (f i) (dgdAvg X) - ∇ (f i) (X i))‖
            ≤ ∑ i, ‖∇ (f i) (dgdAvg X) - ∇ (f i) (X i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, L * ‖X i - dgdAvg X‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_sub_rev (X i) (dgdAvg X)]
              exact (hf.norm_gradient_sub_le i (X i) (dgdAvg X)).trans
                (mul_le_mul_of_nonneg_right (le_dgdMaxLip L_loc i) (norm_nonneg _))
        _ = L * ∑ i, ‖X i - dgdAvg X‖ := (Finset.mul_sum _ _ _).symm
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg hα0 (inv_nonneg.mpr hm_pos.le))
    linarith
  conv_lhs => rw [dgdAvgVec_def, dgdOptVec_def, norm_dgdReplicate_sub]
  conv_rhs => rw [dgdAvgVec_def, dgdOptVec_def, norm_dgdReplicate_sub, ← dgdAvgVec_def]
  have hmul_sqrt := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg m)
  have hcs := sqrt_mul_inv_sum_norm_sub_dgdAvg_le X
  have hLα : 0 ≤ L * α := mul_nonneg hf.dgdMaxLip_pos.le hα0
  nlinarith

/-- **Lemma 3.1 (`Unconstrained_DGD_with_general_stepsize.tex:349`, Eq. (3.3)):** sequential bound
on the distance between the consensus-averaged iterate `dgdAvgVec (dgdIter W f α X₀ t)` and the
replicated minimizer `dgdOptVec f`. -/
theorem norm_dgdAvgVec_dgdIter_succ_sub_le [NeZero m] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {W : Matrix (Fin m) (Fin m) ℝ}
    {α : ℕ → ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (hW : W ∈ doublyStochastic ℝ (Fin m)) (hα_anti : Antitone α)
    (hα_nonneg : ∀ t, 0 ≤ α t) (hα0 : α 0 ≤ 2 / (μ + dgdMaxLip L_loc))
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖dgdAvgVec (dgdIter W f α X₀ (t + 1)) - dgdOptVec f‖ ≤
      (1 - dgdEta μ (dgdMaxLip L_loc) * α t) *
        ‖dgdAvgVec (dgdIter W f α X₀ t) - dgdOptVec f‖ +
      dgdMaxLip L_loc * α t *
        ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ := by
  simpa [dgdIter_succ] using
    norm_dgdAvgVec_dgdStep_sub_le hf hμ hsc hW (hα_nonneg t)
      ((hα_anti (Nat.zero_le t)).trans hα0) (dgdIter W f α X₀ t)

/-- Single-step consensus-disagreement bound (Lemma 3.2, Eq. (3.7)): for any doubly
stochastic `W`, smooth cost family `f`, `0 ≤ α`, and reference point `xStar`,
`‖dgdStep W f α X - dgdAvgVec (dgdStep W f α X)‖` is bounded linearly in `‖X - dgdAvgVec X‖`,
`‖dgdAvgVec X - dgdReplicate m xStar‖`, and `√m * dgdGradBound f xStar * α`. -/
theorem norm_dgdStep_sub_dgdAvgVec_le [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {W : Matrix (Fin m) (Fin m) ℝ} {α : ℝ}
    (hf : IsSmoothCostFamily L_loc f) (hW : W ∈ doublyStochastic ℝ (Fin m)) (hα : 0 ≤ α)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    ‖dgdStep W f α X - dgdAvgVec (dgdStep W f α X)‖ ≤
      (mixingSpectralNorm W + dgdMaxLip L_loc * α) * ‖X - dgdAvgVec X‖ +
        dgdMaxLip L_loc * α * ‖dgdAvgVec X - dgdReplicate m xStar‖ +
        Real.sqrt m * dgdGradBound f xStar * α := by
  set L : ℝ := dgdMaxLip L_loc
  have hdecomp : dgdStep W f α X - dgdAvgVec (dgdStep W f α X) =
      Matrix.kronIdMap W (X - dgdAvgVec X) -
        α • Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin m)) (dgdGradStack f X) := by
    rw [dgdStep_eq_kronIdMap_sub, dgdAvgVec_sub, dgdAvgVec_smul, sub_sub_sub_comm,
      kronIdMap_sub_dgdAvgVec_kronIdMap hW, ← smul_sub,
      sub_dgdAvgVec_eq_kronIdMap_consensusProjMatrix,
      sub_dgdAvgVec_eq_kronIdMap_consensusProjMatrix]
  have hgrad_split : dgdGradStack f X =
      (dgdGradStack f X - dgdGradStack f (dgdAvgVec X)) +
        (dgdGradStack f (dgdAvgVec X) - dgdGradStack f (dgdReplicate m xStar)) +
        dgdGradStack f (dgdReplicate m xStar) := by
    abel
  have hgrad_norm : ‖dgdGradStack f X‖ ≤
      L * ‖X - dgdAvgVec X‖ + L * ‖dgdAvgVec X - dgdReplicate m xStar‖ +
        Real.sqrt m * dgdGradBound f xStar := by
    rw [hgrad_split]
    have htri := norm_add_le
      ((dgdGradStack f X - dgdGradStack f (dgdAvgVec X)) +
        (dgdGradStack f (dgdAvgVec X) - dgdGradStack f (dgdReplicate m xStar)))
      (dgdGradStack f (dgdReplicate m xStar))
    have htri1 := norm_add_le (dgdGradStack f X - dgdGradStack f (dgdAvgVec X))
      (dgdGradStack f (dgdAvgVec X) - dgdGradStack f (dgdReplicate m xStar))
    have h1 := hf.norm_dgdGradStack_sub_le X (dgdAvgVec X)
    have h2 := hf.norm_dgdGradStack_sub_le (dgdAvgVec X) (dgdReplicate m xStar)
    have h3 := norm_dgdGradStack_dgdReplicate_le f xStar
    linarith
  rw [hdecomp]
  refine (norm_sub_le (Matrix.kronIdMap W (X - dgdAvgVec X))
    (α • Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin m)) (dgdGradStack f X))).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hα]
  have hproj : α * ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin m)) (dgdGradStack f X)‖ ≤
      α * ‖dgdGradStack f X‖ :=
    mul_le_mul_of_nonneg_left (norm_kronIdMap_consensusProjMatrix_le _) hα
  have hgrad_mul : α * ‖dgdGradStack f X‖ ≤
      α * (L * ‖X - dgdAvgVec X‖ + L * ‖dgdAvgVec X - dgdReplicate m xStar‖ +
        Real.sqrt m * dgdGradBound f xStar) :=
    mul_le_mul_of_nonneg_left hgrad_norm hα
  have hmix := norm_kronIdMap_sub_dgdAvgVec_le W X
  linarith

/-- **Lemma 3.2 (`Unconstrained_DGD_with_general_stepsize.tex:407`, Eq. (3.7)):** sequential bound
on the consensus error `‖dgdIter W f α X₀ (t + 1) - dgdAvgVec (dgdIter W f α X₀ (t + 1))‖`. -/
theorem norm_dgdIter_succ_sub_dgdAvgVec_le [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {W : Matrix (Fin m) (Fin m) ℝ}
    {α : ℕ → ℝ} (hf : IsSmoothCostFamily L_loc f) (hW : W ∈ doublyStochastic ℝ (Fin m))
    (hα_nonneg : ∀ t, 0 ≤ α t)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖dgdIter W f α X₀ (t + 1) - dgdAvgVec (dgdIter W f α X₀ (t + 1))‖ ≤
      (mixingSpectralNorm W + dgdMaxLip L_loc * α t) *
        ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ +
      dgdMaxLip L_loc * α t *
        ‖dgdAvgVec (dgdIter W f α X₀ t) - dgdOptVec f‖ +
      Real.sqrt m * dgdGradBound f (dgdOpt f) * α t := by
  simpa only [dgdIter_succ, dgdOptVec_def] using
    norm_dgdStep_sub_dgdAvgVec_le hf hW (hα_nonneg t) (dgdIter W f α X₀ t) (dgdOpt f)

end SequentialEstimates

/-! ### 2. Uniform Boundedness and Consensus Error Rate -/

section UniformBoundAndConsensus

variable {m d : ℕ}

/-- Uniform trajectory bound radius `R` from Theorem 4.1:
`R = max opt0 (max (L / η * cons0) (√m * D * α0 / (η * (1 - β) / L - (η + L) * α0)))`. -/
@[expose] noncomputable def dgdUniformBoundR (m : ℕ) (L μ β D α0 cons0 opt0 : ℝ) : ℝ :=
  max opt0 (max (L / dgdEta μ L * cons0)
    (Real.sqrt m * D * α0 / (dgdEta μ L * (1 - β) / L - (dgdEta μ L + L) * α0)))

/-- Definitional formula for `dgdUniformBoundR`. -/
theorem dgdUniformBoundR_def (m : ℕ) (L μ β D α0 cons0 opt0 : ℝ) :
    dgdUniformBoundR m L μ β D α0 cons0 opt0 =
      max opt0 (max (L / dgdEta μ L * cons0)
        (Real.sqrt m * D * α0 / (dgdEta μ L * (1 - β) / L - (dgdEta μ L + L) * α0))) := rfl

/-- Nonnegativity of `dgdUniformBoundR` whenever `0 ≤ opt0`. -/
theorem dgdUniformBoundR_nonneg (m : ℕ) (L μ β D α0 cons0 opt0 : ℝ) (hopt0 : 0 ≤ opt0) :
    0 ≤ dgdUniformBoundR m L μ β D α0 cons0 opt0 :=
  le_max_of_le_left hopt0

private lemma stepsize_le_two_div_add_of_uniform_cond {μ L β α0 : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμL : μ ≤ L) (hβ0 : 0 ≤ β)
    (hbound : α0 < dgdEta μ L * (1 - β) / (L * (dgdEta μ L + L))) :
    α0 ≤ 2 / (μ + L) := by
  set η : ℝ := dgdEta μ L
  have hη : 0 < η := dgdEta_pos hμ hL
  have hsum : 0 < μ + L := add_pos hμ hL
  have hLη : 0 < L * (η + L) := mul_pos hL (add_pos hη hL)
  have h1 : α0 ≤ η * (1 - β) / (L * (η + L)) := hbound.le
  have h2 : η * (1 - β) / (L * (η + L)) ≤ η / (L * (η + L)) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hη.le (by linarith)) hLη.le
  have h3 : η / (L * (η + L)) ≤ η / (L * L) :=
    div_le_div_of_nonneg_left hη.le (mul_pos hL hL) (mul_le_mul_of_nonneg_left (by linarith) hL.le)
  have h4 : η / (L * L) = μ / (L * (μ + L)) := by
    dsimp only [η]; rw [dgdEta_def]; field_simp [hL.ne', hsum.ne']
  have h5 : μ / (L * (μ + L)) ≤ L / (L * (μ + L)) :=
    div_le_div_of_nonneg_right hμL (mul_pos hL hsum).le
  have h6 : L / (L * (μ + L)) ≤ 2 / (μ + L) := by
    rw [div_le_div_iff₀ (mul_pos hL hsum) hsum]; nlinarith
  exact h1.trans (h2.trans (h3.trans (h4 ▸ h5.trans h6)))

/-- **Theorem 4.1 (`Unconstrained_DGD_with_general_stepsize.tex:450`, Eq. (4.1)):** uniform
boundedness of the consensus-average optimality error and consensus disagreement along the DGD
trajectory when `α 0 < η * (1 - β) / (L * (η + L))`. -/
theorem dgdIter_uniform_bound [NeZero m] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {α : ℕ → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (hG : G.Connected) (hW : IsMixingMatrix G W) (hα_anti : Antitone α)
    (hα_nonneg : ∀ t, 0 ≤ α t)
    (hα0 : α 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let R := dgdUniformBoundR m L μ (mixingSpectralNorm W) (dgdGradBound f (dgdOpt f))
      (α 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    ‖dgdAvgVec (dgdIter W f α X₀ t) - dgdOptVec f‖ ≤ R ∧
      ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ ≤ dgdEta μ L / L * R ∧
      (0 < R → dgdEta μ L / L * R < R) := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set η : ℝ := dgdEta μ L
  set β : ℝ := mixingSpectralNorm W
  set D : ℝ := dgdGradBound f (dgdOpt f)
  set R : ℝ := dgdUniformBoundR m L μ β D (α 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
  have hL : 0 < L := hf.dgdMaxLip_pos
  have hη : 0 < η := dgdEta_pos hμ hL
  have hη_lt_L : η < L := dgdEta_lt_right hμ hL
  have hR_nn : 0 ≤ R := dgdUniformBoundR_nonneg m L μ β D (α 0) ‖X₀ - dgdAvgVec X₀‖
    ‖dgdAvgVec X₀ - dgdOptVec f‖ (norm_nonneg _)
  have hstrict : 0 < R → η / L * R < R := fun hR ↦
    mul_lt_of_lt_one_left hR ((div_lt_one hL).mpr hη_lt_L)
  rcases eq_or_ne d 0 with rfl | hd
  · have : Subsingleton (PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 0)) := inferInstance
    refine ⟨?_, ?_, hstrict⟩
    · rw [Subsingleton.elim (dgdAvgVec (dgdIter W f α X₀ t)) (dgdOptVec f), sub_self, norm_zero]
      exact hR_nn
    · have hz : dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t) = 0 := Subsingleton.elim _ _
      rw [hz, norm_zero]
      exact mul_nonneg (div_nonneg hη.le hL.le) hR_nn
  · have : NeZero d := ⟨hd⟩
    have hβ0 : 0 ≤ β := mixingSpectralNorm_nonneg W
    have hβ1 : β < 1 := mixingSpectralNorm_lt_one hG hW
    have hμL : μ ≤ L := le_dgdMaxLip_of_strongConvexOn hf hsc
    have hα0_le : α 0 ≤ 2 / (μ + L) :=
      stepsize_le_two_div_add_of_uniform_cond hμ hL hμL hβ0 hα0
    have hdenom : 0 < η * (1 - β) / L - (η + L) * α 0 := by
      have hmul := (lt_div_iff₀ (mul_pos hL (add_pos hη hL))).mp hα0
      have hmul' : (η + L) * α 0 * L < η * (1 - β) := by
        linarith [show (η + L) * α 0 * L = α 0 * (L * (η + L)) by ring]
      have hdiv := (lt_div_iff₀ hL).mpr hmul'
      linarith
    suffices hboth : ∀ k : ℕ,
        ‖dgdAvgVec (dgdIter W f α X₀ k) - dgdOptVec f‖ ≤ R ∧
          ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ ≤ η / L * R from
      ⟨(hboth t).1, (hboth t).2, hstrict⟩
    intro k
    induction k with
    | zero =>
      simp only [dgdIter_zero]
      refine ⟨le_max_left _ _, ?_⟩
      have h2 : L / η * ‖X₀ - dgdAvgVec X₀‖ ≤ R := le_max_of_le_right (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left h2 (div_pos hη hL).le
      have hid : η / L * (L / η * ‖X₀ - dgdAvgVec X₀‖) = ‖X₀ - dgdAvgVec X₀‖ := by
        field_simp [hη.ne', hL.ne']
      rwa [hid] at hmul
    | succ k ih =>
      have hαk_le0 : α k ≤ α 0 := hα_anti (Nat.zero_le k)
      have hηα_le1 : η * α k ≤ 1 := by
        have h1 : η * α k ≤ η * α 0 := mul_le_mul_of_nonneg_left hαk_le0 hη.le
        have h2 : η * α 0 ≤ 1 := by
          have hη_half : η ≤ (μ + L) / 2 := by
            dsimp only [η]
            rw [dgdEta_def, div_le_div_iff₀ (add_pos hμ hL) zero_lt_two]
            nlinarith [sq_nonneg (L - μ)]
          have hα0_mul : α 0 * (μ + L) ≤ 2 := (le_div_iff₀ (add_pos hμ hL)).mp hα0_le
          have h3 : η * α 0 ≤ (μ + L) / 2 * α 0 :=
            mul_le_mul_of_nonneg_right hη_half (hα_nonneg 0)
          linarith
        linarith
      refine ⟨?_, ?_⟩
      · have hstep1 := norm_dgdAvgVec_dgdIter_succ_sub_le hf hμ hsc hW.mem_doublyStochastic
          hα_anti hα_nonneg hα0_le X₀ k
        have hm1 := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr hηα_le1)
        have hm2 := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hL.le (hα_nonneg k))
        have hid : (1 - η * α k) * R + L * α k * (η / L * R) = R := by
          field_simp [hL.ne']; ring
        linarith
      · have hstep2 := norm_dgdIter_succ_sub_dgdAvgVec_le hf hW.mem_doublyStochastic hα_nonneg X₀ k
        have hm1 := mul_le_mul_of_nonneg_left ih.2
          (add_nonneg hβ0 (mul_nonneg hL.le (hα_nonneg k)))
        have hm2 := mul_le_mul_of_nonneg_left ih.1 (mul_nonneg hL.le (hα_nonneg k))
        have h3 : Real.sqrt m * D * α k / (η * (1 - β) / L - (η + L) * α 0) ≤ R := by
          refine (div_le_div_of_nonneg_right ?_ hdenom.le).trans
            (le_max_of_le_right (le_max_right _ _))
          exact mul_le_mul_of_nonneg_left hαk_le0
            (mul_nonneg (Real.sqrt_nonneg _) (dgdGradBound_nonneg f (dgdOpt f)))
        have h4 : Real.sqrt m * D * α k ≤ (η * (1 - β) / L - (η + L) * α 0) * R :=
          ((div_le_iff₀ hdenom).mp h3).trans_eq (mul_comm _ _)
        have h5 : (η + L) * α k * R ≤ (η + L) * α 0 * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαk_le0 (add_pos hη hL).le) hR_nn
        have hid : (β + L * α k) * (η / L * R) + L * α k * R =
            β * η / L * R + (η + L) * α k * R := by
          field_simp [hL.ne']; ring
        have hid2 : β * η / L * R + (η + L) * α 0 * R +
            (η * (1 - β) / L - (η + L) * α 0) * R = η / L * R := by
          field_simp [hL.ne']; ring
        calc
          ‖dgdIter W f α X₀ (k + 1) - dgdAvgVec (dgdIter W f α X₀ (k + 1))‖
              ≤ (β + L * α k) * ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ +
                  L * α k * ‖dgdAvgVec (dgdIter W f α X₀ k) - dgdOptVec f‖ +
                  Real.sqrt m * D * α k := hstep2
          _ ≤ (β + L * α k) * (η / L * R) + L * α k * R + Real.sqrt m * D * α k :=
                add_le_add (add_le_add hm1 hm2) le_rfl
          _ = β * η / L * R + (η + L) * α k * R + Real.sqrt m * D * α k := by rw [hid]
          _ ≤ β * η / L * R + (η + L) * α 0 * R + (η * (1 - β) / L - (η + L) * α 0) * R :=
                add_le_add (add_le_add le_rfl h5) h4
          _ = η / L * R := hid2

private lemma geom_sum_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, β ^ j ≤ (1 - β)⁻¹ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [← one_div, le_div_iff₀ h1β]
  have hid : (∑ j ∈ Finset.range k, β ^ j) * (1 - β) = 1 - β ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid]
  linarith [pow_nonneg hβ0 k]

private lemma sum_pow_sub_mul_stepsize_le {β : ℝ} {α : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα_anti : Antitone α) (hα_nonneg : ∀ t, 0 ≤ α t) {t : ℕ} (ht : 2 ≤ t) :
    ∑ s ∈ Finset.range t, β ^ (t - 1 - s) * α s ≤
      Real.rpow β ((t : ℝ) / 2) / (1 - β) * α 0 + 1 / (1 - β) * α (t / 2) := by
  set k : ℕ := t / 2
  have hk_le : k ≤ t := Nat.div_le_self t 2
  have hk_pos : 1 ≤ k := Nat.div_pos ht zero_lt_two
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [← Finset.sum_range_add_sum_Ico _ hk_le]
  have hfirst : ∑ s ∈ Finset.range k, β ^ (t - 1 - s) * α s ≤
      Real.rpow β ((t : ℝ) / 2) / (1 - β) * α 0 := by
    have h1 : ∑ s ∈ Finset.range k, β ^ (t - 1 - s) * α s ≤
        (∑ s ∈ Finset.range k, β ^ (t - 1 - s)) * α 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hα_anti (Nat.zero_le s)) (pow_nonneg hβ0 _)
    have h2 : ∑ s ∈ Finset.range k, β ^ (t - 1 - s) =
        β ^ (t - k) * ∑ j ∈ Finset.range k, β ^ j := by
      have hfactor : ∀ s ∈ Finset.range k, β ^ (t - 1 - s) = β ^ (t - k) * β ^ (k - 1 - s) := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      congr 1
      have hrefl := Finset.sum_range_reflect (fun j ↦ β ^ j) k
      simpa using hrefl
    have h3 : β ^ (t - k) ≤ Real.rpow β ((t : ℝ) / 2) := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
      · have htk : t - k ≠ 0 := by omega
        rw [zero_pow htk]
        exact Real.rpow_nonneg le_rfl _
      · rw [← Real.rpow_natCast β (t - k)]
        refine Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ1.le ?_
        have h2k : 2 * k ≤ t := Nat.mul_div_le t 2
        rw [Nat.cast_sub hk_le]
        have : (2 : ℝ) * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2k
        linarith
    have h4 : ∑ s ∈ Finset.range k, β ^ (t - 1 - s) ≤ Real.rpow β ((t : ℝ) / 2) / (1 - β) := by
      rw [h2, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hβ0 hβ1 k) (pow_nonneg hβ0 _)).trans
        (mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr h1β.le))
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (hα_nonneg 0))
  have hsecond : ∑ s ∈ Finset.Ico k t, β ^ (t - 1 - s) * α s ≤ 1 / (1 - β) * α k := by
    have h1 : ∑ s ∈ Finset.Ico k t, β ^ (t - 1 - s) * α s ≤
        (∑ s ∈ Finset.Ico k t, β ^ (t - 1 - s)) * α k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      exact mul_le_mul_of_nonneg_left (hα_anti hs.1) (pow_nonneg hβ0 _)
    have h2 : ∑ s ∈ Finset.Ico k t, β ^ (t - 1 - s) = ∑ j ∈ Finset.range (t - k), β ^ j := by
      have hrefl := Finset.sum_range_reflect (fun j ↦ β ^ j) (t - k)
      rw [← hrefl]
      refine Finset.sum_bij (fun s _ ↦ s - k) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Ico] at hs; congr 1; omega
    have h3 : ∑ s ∈ Finset.Ico k t, β ^ (t - 1 - s) ≤ 1 / (1 - β) := by
      rw [h2, one_div]; exact geom_sum_le_inv_one_sub hβ0 hβ1 (t - k)
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (hα_nonneg k))
  linarith

/-- **Remark 2.4 (`Unconstrained_DGD_with_general_stepsize.tex:328`) & Theorem 2.1 under prior
uniform boundedness:** given a uniform bound `R ≥ 0` on both the optimality error and consensus
disagreement along the trajectory, the consensus error satisfies Eq. (2.5) for all `t : ℕ`. -/
theorem consensus_error_bound_of_uniform_bound [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {α : ℕ → ℝ} {R : ℝ}
    (hf : IsSmoothCostFamily L_loc f) (hG : G.Connected) (hW : IsMixingMatrix G W)
    (hα_anti : Antitone α) (hα_nonneg : ∀ t, 0 ≤ α t) (hR : 0 ≤ R)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (hunif : ∀ t, ‖dgdAvgVec (dgdIter W f α X₀ t) - dgdOptVec f‖ ≤ R ∧
      ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ ≤ R) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let d := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ ≤
      d / (1 - β) * α (t / 2) + β ^ t * ‖X₀ - dgdAvgVec X₀‖ +
        Real.rpow β ((t : ℝ) / 2) * d / (1 - β) * α 0 := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set D : ℝ := dgdGradBound f (dgdOpt f)
  set stepD : ℝ := dgdStepD L R m D
  have hL : 0 < L := hf.dgdMaxLip_pos
  have hβ0 : 0 ≤ β := mixingSpectralNorm_nonneg W
  have hβ1 : β < 1 := mixingSpectralNorm_lt_one hG hW
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hD : 0 ≤ D := dgdGradBound_nonneg f (dgdOpt f)
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le hR m hD
  have hlin : ∀ k : ℕ, ‖dgdIter W f α X₀ (k + 1) - dgdAvgVec (dgdIter W f α X₀ (k + 1))‖ ≤
      β * ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ + stepD * α k := by
    intro k
    have hstep := norm_dgdIter_succ_sub_dgdAvgVec_le hf hW.mem_doublyStochastic hα_nonneg X₀ k
    have hLα : 0 ≤ L * α k := mul_nonneg hL.le (hα_nonneg k)
    have hm1 := mul_le_mul_of_nonneg_left (hunif k).2 hLα
    have hm2 := mul_le_mul_of_nonneg_left (hunif k).1 hLα
    have hid : (β + L * α k) * ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ +
        L * α k * ‖dgdAvgVec (dgdIter W f α X₀ k) - dgdOptVec f‖ +
        Real.sqrt m * D * α k =
        β * ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ +
          (L * α k * ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ +
            L * α k * ‖dgdAvgVec (dgdIter W f α X₀ k) - dgdOptVec f‖ +
            Real.sqrt m * D * α k) := by ring
    have hstepD_id : L * α k * R + L * α k * R + Real.sqrt m * D * α k = stepD * α k := by
      dsimp only [stepD]; rw [dgdStepD_def]; ring
    linarith
  have hiter : ∀ k : ℕ, ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ ≤
      β ^ k * ‖X₀ - dgdAvgVec X₀‖ + stepD * ∑ s ∈ Finset.range k, β ^ (k - 1 - s) * α s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hlin k
      have hm := mul_le_mul_of_nonneg_left ih hβ0
      have hsum_eq : β * (stepD * ∑ s ∈ Finset.range k, β ^ (k - 1 - s) * α s) + stepD * α k =
          stepD * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * α s := by
        rw [Finset.sum_range_succ, mul_add, ← mul_assoc, mul_comm β stepD, mul_assoc,
          Finset.mul_sum]
        simp only [Nat.sub_self, pow_zero, one_mul]
        congr 2
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hexp : k - s = (k - 1 - s) + 1 := by omega
        rw [hexp, pow_succ']; ring
      have hpow : β * (β ^ k * ‖X₀ - dgdAvgVec X₀‖) = β ^ (k + 1) * ‖X₀ - dgdAvgVec X₀‖ := by
        rw [pow_succ']; ring
      simpa only [Nat.add_sub_cancel] using hk.trans (by linarith)
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht0
    simp only [dgdIter_zero, Nat.zero_div, pow_zero, one_mul, Nat.cast_zero, zero_div]
    have hterm1 : 0 ≤ stepD / (1 - β) * α 0 :=
      mul_nonneg (div_nonneg hstepD h1β.le) (hα_nonneg 0)
    have hterm3 : 0 ≤ Real.rpow β 0 * stepD / (1 - β) * α 0 :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hβ0 _) hstepD) h1β.le) (hα_nonneg 0)
    linarith
  · have hdiv12 : (1 : ℕ) / 2 = 0 := rfl
    rw [hdiv12]
    simp only [pow_one, Nat.cast_one] at hiter ⊢
    have h1_le : 1 ≤ (1 - β)⁻¹ := (one_le_inv₀ h1β).mpr (by linarith)
    have hterm1 : stepD * α 0 ≤ stepD / (1 - β) * α 0 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hstepD h1_le) (hα_nonneg 0)
    have hterm3 : 0 ≤ Real.rpow β (1 / 2) * stepD / (1 - β) * α 0 :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hβ0 _) hstepD) h1β.le) (hα_nonneg 0)
    have h1 := hiter 1
    simp only [Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero, one_mul] at h1
    linarith
  · have ht_ge2 : 2 ≤ t := ht2
    have hsum := sum_pow_sub_mul_stepsize_le hβ0 hβ1 hα_anti hα_nonneg ht_ge2
    have h1 := hiter t
    have hmul := mul_le_mul_of_nonneg_left hsum hstepD
    have hring : stepD * (Real.rpow β ((t : ℝ) / 2) / (1 - β) * α 0 + 1 / (1 - β) * α (t / 2)) =
        stepD / (1 - β) * α (t / 2) + Real.rpow β ((t : ℝ) / 2) * stepD / (1 - β) * α 0 := by
      ring
    linarith

/-- **Theorem 2.1 (`Unconstrained_DGD_with_general_stepsize.tex:267`, Eq. (2.5)):** unconditional
consensus-error bound for diminishing stepsizes satisfying `α 0 < η * (1 - β) / (L * (η + L))`. -/
theorem consensus_error_bound [NeZero m] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {α : ℕ → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f))
    (hG : G.Connected) (hW : IsMixingMatrix G W) (hα_anti : Antitone α)
    (hα_nonneg : ∀ t, 0 ≤ α t)
    (hα0 : α 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let R := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f))
      (α 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    let d := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    ‖dgdIter W f α X₀ t - dgdAvgVec (dgdIter W f α X₀ t)‖ ≤
      d / (1 - β) * α (t / 2) + β ^ t * ‖X₀ - dgdAvgVec X₀‖ +
        Real.rpow β ((t : ℝ) / 2) * d / (1 - β) * α 0 := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set R : ℝ := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f))
    (α 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
  have hR : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  have hη_le : dgdEta μ L / L * R ≤ R :=
    mul_le_of_le_one_left hR ((div_le_one hf.dgdMaxLip_pos).mpr
      (dgdEta_lt_right hμ hf.dgdMaxLip_pos).le)
  exact consensus_error_bound_of_uniform_bound hf hG hW hα_anti hα_nonneg hR X₀
    (fun k ↦ ⟨(dgdIter_uniform_bound hf hμ hsc hG hW hα_anti hα_nonneg hα0 X₀ k).1,
      (dgdIter_uniform_bound hf hμ hsc hG hW hα_anti hα_nonneg hα0 X₀ k).2.1.trans hη_le⟩) t

end UniformBoundAndConsensus

/-! ### 3. Two-Agent Sharpness Construction and Sub-Eigenspace Counterexample -/

section SharpnessExample

/-- Two-agent local quadratic cost family `f_0(x) = a_1 * ‖x‖^2`, `f_1(x) = -a_2 * ‖x‖^2` on
`EuclideanSpace ℝ (Fin 1)` from Subsection 4.1. -/
@[expose] noncomputable def sharpnessCost (a₁ a₂ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => fun x ↦ a₁ * ‖x‖ ^ 2
  | 1 => fun x ↦ -a₂ * ‖x‖ ^ 2

/-- Definitional characterization of `sharpnessCost`. -/
theorem sharpnessCost_def (a₁ a₂ : ℝ) :
    (∀ x, sharpnessCost a₁ a₂ 0 x = a₁ * ‖x‖ ^ 2) ∧
      ∀ x, sharpnessCost a₁ a₂ 1 x = -a₂ * ‖x‖ ^ 2 := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem sharpnessCost_zero_apply (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    sharpnessCost a₁ a₂ 0 x = a₁ * ‖x‖ ^ 2 := rfl

@[simp, grind =] theorem sharpnessCost_one_apply (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    sharpnessCost a₁ a₂ 1 x = -a₂ * ‖x‖ ^ 2 := rfl

/-- Local gradient Lipschitz constants `(2 * a₁, 2 * a₂)` for `sharpnessCost a₁ a₂`. -/
@[expose] def sharpnessLip (a₁ a₂ : ℝ) : Fin 2 → ℝ
  | 0 => 2 * a₁
  | 1 => 2 * a₂

/-- Definitional characterization of `sharpnessLip`. -/
theorem sharpnessLip_def (a₁ a₂ : ℝ) :
    sharpnessLip a₁ a₂ 0 = 2 * a₁ ∧ sharpnessLip a₁ a₂ 1 = 2 * a₂ := ⟨rfl, rfl⟩

@[simp, grind =] theorem sharpnessLip_zero (a₁ a₂ : ℝ) : sharpnessLip a₁ a₂ 0 = 2 * a₁ := rfl

@[simp, grind =] theorem sharpnessLip_one (a₁ a₂ : ℝ) : sharpnessLip a₁ a₂ 1 = 2 * a₂ := rfl

/-- `sharpnessCost a₁ a₂` satisfies `IsSmoothCostFamily (sharpnessLip a₁ a₂)` for positive
`a₁, a₂`. -/
theorem sharpnessCost_isSmoothCostFamily {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsSmoothCostFamily (sharpnessLip a₁ a₂) (sharpnessCost a₁ a₂) := by
  rw [isSmoothCostFamily_iff]
  intro i; fin_cases i
  · simp only [Fin.zero_eta]
    refine ⟨by simp; linarith, fun z ↦ ?_, fun x y ↦ ?_⟩
    · have h0 : sharpnessCost a₁ a₂ 0 = fun w ↦ (2 * a₁) / 2 * ‖w‖ ^ 2 + 0 := by ext w; simp
      rw [h0]
      exact (TauCeti.hasGradientAt_mul_norm_sq_add (2 * a₁) 0 z).differentiableAt
    · have h0 : sharpnessCost a₁ a₂ 0 = fun w ↦ (2 * a₁) / 2 * ‖w‖ ^ 2 + 0 := by ext w; simp
      rw [h0, TauCeti.gradient_mul_norm_sq_add (2 * a₁) 0 y,
        TauCeti.gradient_mul_norm_sq_add (2 * a₁) 0 x, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      simp
  · simp only [Fin.mk_one]
    refine ⟨by simp; linarith, fun z ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : sharpnessCost a₁ a₂ 1 = fun w ↦ (-2 * a₂) / 2 * ‖w‖ ^ 2 + 0 := by
        ext w; simp; ring
      rw [h1]
      exact (TauCeti.hasGradientAt_mul_norm_sq_add (-2 * a₂) 0 z).differentiableAt
    · have h1 : sharpnessCost a₁ a₂ 1 = fun w ↦ (-2 * a₂) / 2 * ‖w‖ ^ 2 + 0 := by
        ext w; simp; ring
      rw [h1, TauCeti.gradient_mul_norm_sq_add (-2 * a₂) 0 y,
        TauCeti.gradient_mul_norm_sq_add (-2 * a₂) 0 x, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos ha₂]
      simp

/-- The average total cost `dgdTotalCost (sharpnessCost a₁ a₂)` is `(a₁ - a₂)`-strongly convex on
`Set.univ`. -/
theorem sharpnessCost_strongConvexOn (a₁ a₂ : ℝ) :
    StrongConvexOn Set.univ (a₁ - a₂) (dgdTotalCost (sharpnessCost a₁ a₂)) := by
  have heq : dgdTotalCost (sharpnessCost a₁ a₂) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (a₁ - a₂) / 2 * ‖x‖ ^ 2 := by
    ext x; rw [dgdTotalCost_def, Fin.sum_univ_two]; simp; ring
  rw [heq]
  exact TauCeti.strongConvexOn_half_mul_norm_sq (a₁ - a₂)

/-- Maximum local Lipschitz constant `dgdMaxLip (sharpnessLip a₁ a₂) = 2 * a₁` when `a₂ ≤ a₁`. -/
theorem dgdMaxLip_sharpnessLip {a₁ a₂ : ℝ} (ha : a₂ ≤ a₁) :
    dgdMaxLip (sharpnessLip a₁ a₂) = 2 * a₁ := by
  refine le_antisymm ?_ (by simpa using le_dgdMaxLip (sharpnessLip a₁ a₂) 0)
  rw [dgdMaxLip_le_iff]
  intro i; fin_cases i
  · simp
  · simp; linarith

/-- Symmetric `2 × 2` doubly stochastic mixing matrix `!![1 - γ, γ; γ, 1 - γ]` from Subsection 4.1.
-/
@[expose] def sharpnessMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - γ, γ; γ, 1 - γ]

/-- Definitional formula for `sharpnessMatrix`. -/
theorem sharpnessMatrix_def (γ : ℝ) : sharpnessMatrix γ = !![1 - γ, γ; γ, 1 - γ] := rfl

@[simp, grind =] theorem sharpnessMatrix_apply_zero_zero (γ : ℝ) :
    sharpnessMatrix γ 0 0 = 1 - γ := rfl

@[simp, grind =] theorem sharpnessMatrix_apply_zero_one (γ : ℝ) :
    sharpnessMatrix γ 0 1 = γ := rfl

@[simp, grind =] theorem sharpnessMatrix_apply_one_zero (γ : ℝ) :
    sharpnessMatrix γ 1 0 = γ := rfl

@[simp, grind =] theorem sharpnessMatrix_apply_one_one (γ : ℝ) :
    sharpnessMatrix γ 1 1 = 1 - γ := rfl

/-- For `0 < γ ≤ 1 / 2`, `sharpnessMatrix γ` satisfies `IsMixingMatrix ⊤ (sharpnessMatrix γ)` on
the connected complete graph `⊤ : SimpleGraph (Fin 2)`. -/
theorem sharpnessMatrix_isMixingMatrix {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    IsMixingMatrix (⊤ : SimpleGraph (Fin 2)) (sharpnessMatrix γ) := by
  rw [isMixingMatrix_iff]
  refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]
    · fin_cases j <;> simp [Fin.sum_univ_two]
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp_all [hγ0.ne']

/-- For `0 < γ ≤ 1 / 2`, the spectral norm `mixingSpectralNorm (sharpnessMatrix γ)` equals
`1 - 2 * γ`. -/
theorem sharpnessMatrix_mixingSpectralNorm {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    mixingSpectralNorm (sharpnessMatrix γ) = 1 - 2 * γ := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
  set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (sharpnessMatrix γ - J)).toContinuousLinearMap
  have hTv_sq : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖T v‖ ^ 2 = 2 * (1 / 2 - γ) ^ 2 * (v.ofLp 0 - v.ofLp 1) ^ 2 := by
    intro v
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : (T v).ofLp 0 = (1 / 2 - γ) * (v.ofLp 0 - v.ofLp 1) := by
      change ∑ j : Fin 2, (sharpnessMatrix γ - J) 0 j * v.ofLp j = _
      rw [Fin.sum_univ_two]; simp [J]; ring
    have h1 : (T v).ofLp 1 = -(1 / 2 - γ) * (v.ofLp 0 - v.ofLp 1) := by
      change ∑ j : Fin 2, (sharpnessMatrix γ - J) 1 j * v.ofLp j = _
      rw [Fin.sum_univ_two]; simp [J]; ring
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    change (T v).ofLp 0 ^ 2 + (T v).ofLp 1 ^ 2 = _
    rw [h0, h1]; ring
  have hle : ‖T‖ ≤ 1 - 2 * γ := by
    refine T.opNorm_le_bound (by linarith) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp ?_
    rw [hTv_sq v, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    change 2 * (1 / 2 - γ) ^ 2 * (v.ofLp 0 - v.ofLp 1) ^ 2 ≤
      (1 - 2 * γ) ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
    nlinarith [sq_nonneg (v.ofLp 0 + v.ofLp 1)]
  have hge : 1 - 2 * γ ≤ ‖T‖ := by
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have he_sq : ‖e‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [e]; norm_num
    have hTe_sq : ‖T e‖ ^ 2 = ((1 - 2 * γ) * ‖e‖) ^ 2 := by
      rw [hTv_sq e, mul_pow, he_sq]; simp [e]; ring
    have hTe : ‖T e‖ = (1 - 2 * γ) * ‖e‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hTe_sq
    have he_pos : 0 < ‖e‖ := by
      have : ‖e‖ ^ 2 > 0 := by linarith
      exact sq_pos_iff.mp this |> fun h ↦ (norm_nonneg e).lt_of_ne' h
    have hbound := T.le_opNorm e
    rw [hTe] at hbound
    exact le_of_mul_le_mul_right hbound he_pos
  rw [mixingSpectralNorm_def]
  exact le_antisymm hle hge

/-- Iteration transition matrix `M = !![1 - γ - 2 * α * a₁, γ; γ, 1 - γ + 2 * α * a₂]` from
Eq. (4.5) in Subsection 4.1 (`Unconstrained_DGD_with_general_stepsize.tex:551`). -/
@[expose] def sharpnessStepMatrix (a₁ a₂ γ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - γ - 2 * α * a₁, γ; γ, 1 - γ + 2 * α * a₂]

/-- Definitional formula for `sharpnessStepMatrix`. -/
theorem sharpnessStepMatrix_def (a₁ a₂ γ α : ℝ) :
    sharpnessStepMatrix a₁ a₂ γ α = !![1 - γ - 2 * α * a₁, γ; γ, 1 - γ + 2 * α * a₂] := rfl

@[simp, grind =] theorem sharpnessStepMatrix_apply_zero_zero (a₁ a₂ γ α : ℝ) :
    sharpnessStepMatrix a₁ a₂ γ α 0 0 = 1 - γ - 2 * α * a₁ := rfl

@[simp, grind =] theorem sharpnessStepMatrix_apply_zero_one (a₁ a₂ γ α : ℝ) :
    sharpnessStepMatrix a₁ a₂ γ α 0 1 = γ := rfl

@[simp, grind =] theorem sharpnessStepMatrix_apply_one_zero (a₁ a₂ γ α : ℝ) :
    sharpnessStepMatrix a₁ a₂ γ α 1 0 = γ := rfl

@[simp, grind =] theorem sharpnessStepMatrix_apply_one_one (a₁ a₂ γ α : ℝ) :
    sharpnessStepMatrix a₁ a₂ γ α 1 1 = 1 - γ + 2 * α * a₂ := rfl

/-- Coordinate projection `X ↦ (X 0 0, X 1 0)` of a 2-agent state in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def sharpnessState (X : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  fun i ↦ X i 0

/-- Definitional formula for `sharpnessState`. -/
theorem sharpnessState_def (X : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :
    sharpnessState X = fun i ↦ X i 0 := rfl

@[simp, grind =] theorem sharpnessState_apply
    (X : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    sharpnessState X i = X i 0 := rfl

/-- Norm identity `‖X‖ ^ 2 = (sharpnessState X 0) ^ 2 + (sharpnessState X 1) ^ 2`. -/
theorem norm_sq_eq_sharpnessState (X : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :
    ‖X‖ ^ 2 = sharpnessState X 0 ^ 2 + sharpnessState X 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  simp [Real.norm_eq_abs, sq_abs]

/-- Exact matrix-vector evolution (Eq. (4.5), `Unconstrained_DGD_with_general_stepsize.tex:551`) for
constant-stepsize DGD on `sharpnessCost a₁ a₂` and `sharpnessMatrix γ`. -/
theorem sharpness_dgdIter_eq_mulVec (a₁ a₂ γ α : ℝ)
    (X₀ : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    sharpnessState (dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t) =
      (sharpnessStepMatrix a₁ a₂ γ α ^ t) *ᵥ sharpnessState X₀ := by
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (sharpnessCost a₁ a₂ 0) x = (2 * a₁) • x := by
    intro x
    have heq : sharpnessCost a₁ a₂ 0 = fun z ↦ (2 * a₁) / 2 * ‖z‖ ^ 2 + 0 := by ext z; simp
    rw [heq, TauCeti.gradient_mul_norm_sq_add (2 * a₁) 0 x]
  have hg1 : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (sharpnessCost a₁ a₂ 1) x = (-2 * a₂) • x := by
    intro x
    have heq : sharpnessCost a₁ a₂ 1 = fun z ↦ (-2 * a₂) / 2 * ‖z‖ ^ 2 + 0 := by ext z; simp; ring
    rw [heq, TauCeti.gradient_mul_norm_sq_add (-2 * a₂) 0 x]
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      sharpnessState
          (dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ (t + 1))
          = sharpnessState (dgdStep (sharpnessMatrix γ) (sharpnessCost a₁ a₂) α
              (dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t)) := by
            rw [dgdIter_succ]
      _ = sharpnessStepMatrix a₁ a₂ γ α *ᵥ
            sharpnessState
              (dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t) := by
            set X := dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t
            ext i; fin_cases i
            · simp only [Fin.zero_eta, sharpnessState_apply, dgdStep_apply, Fin.sum_univ_two,
                hg0, sharpnessMatrix_apply_zero_zero, sharpnessMatrix_apply_zero_one,
                PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                Matrix.mulVec, dotProduct, sharpnessStepMatrix_apply_zero_zero,
                sharpnessStepMatrix_apply_zero_one]
              ring
            · simp only [Fin.mk_one, sharpnessState_apply, dgdStep_apply, Fin.sum_univ_two,
                hg1, sharpnessMatrix_apply_one_zero, sharpnessMatrix_apply_one_one,
                PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                Matrix.mulVec, dotProduct, sharpnessStepMatrix_apply_one_zero,
                sharpnessStepMatrix_apply_one_one]
              ring
      _ = sharpnessStepMatrix a₁ a₂ γ α *ᵥ
            ((sharpnessStepMatrix a₁ a₂ γ α ^ t) *ᵥ sharpnessState X₀) := by rw [ih]
      _ = (sharpnessStepMatrix a₁ a₂ γ α ^ (t + 1)) *ᵥ sharpnessState X₀ := by
            rw [pow_succ', Matrix.mulVec_mulVec]

/-- Largest eigenvalue `λ_+ = (1 - γ) + (a₂ - a₁) * α + √((a₁ + a₂)^2 * α^2 + γ^2)` of
`sharpnessStepMatrix a₁ a₂ γ α`. -/
@[expose] noncomputable def sharpnessMaxEig (a₁ a₂ γ α : ℝ) : ℝ :=
  (1 - γ) + (a₂ - a₁) * α + Real.sqrt ((a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2)

/-- Definitional formula for `sharpnessMaxEig`. -/
theorem sharpnessMaxEig_def (a₁ a₂ γ α : ℝ) :
    sharpnessMaxEig a₁ a₂ γ α =
      (1 - γ) + (a₂ - a₁) * α + Real.sqrt ((a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2) := rfl

/-- Positive eigenvector `(γ, λ_+ - (1 - γ - 2 * α * a₁))` associated with
`sharpnessMaxEig a₁ a₂ γ α`. -/
@[expose] noncomputable def sharpnessMaxEigVec (a₁ a₂ γ α : ℝ) : Fin 2 → ℝ :=
  ![γ, sharpnessMaxEig a₁ a₂ γ α - (1 - γ - 2 * α * a₁)]

/-- Definitional formula for `sharpnessMaxEigVec`. -/
theorem sharpnessMaxEigVec_def (a₁ a₂ γ α : ℝ) :
    sharpnessMaxEigVec a₁ a₂ γ α = ![γ, sharpnessMaxEig a₁ a₂ γ α - (1 - γ - 2 * α * a₁)] := rfl

@[simp, grind =] theorem sharpnessMaxEigVec_zero (a₁ a₂ γ α : ℝ) :
    sharpnessMaxEigVec a₁ a₂ γ α 0 = γ := by rw [sharpnessMaxEigVec_def]; rfl

@[simp, grind =] theorem sharpnessMaxEigVec_one (a₁ a₂ γ α : ℝ) :
    sharpnessMaxEigVec a₁ a₂ γ α 1 = sharpnessMaxEig a₁ a₂ γ α - (1 - γ - 2 * α * a₁) := by
  rw [sharpnessMaxEigVec_def]; rfl

/-- **Lemma 4.1 (`Unconstrained_DGD_with_general_stepsize.tex:538`, eigenvalue part):** for
`0 < a₂ < a₁`, `0 < γ ≤ 1 / 2`, and `α > γ * (a₁ - a₂) / (2 * a₁ * a₂)`,
`sharpnessMaxEig a₁ a₂ γ α > 1` is an eigenvalue of `sharpnessStepMatrix a₁ a₂ γ α` with strictly
positive eigenvector `sharpnessMaxEigVec a₁ a₂ γ α`. -/
theorem sharpness_eigenvalue_gt_one {a₁ a₂ γ α : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hγ0 : 0 < γ) (hα : γ * (a₁ - a₂) / (2 * a₁ * a₂) < α) :
    1 < sharpnessMaxEig a₁ a₂ γ α ∧
      0 < sharpnessMaxEigVec a₁ a₂ γ α 0 ∧
      0 < sharpnessMaxEigVec a₁ a₂ γ α 1 ∧
      sharpnessStepMatrix a₁ a₂ γ α *ᵥ sharpnessMaxEigVec a₁ a₂ γ α =
        sharpnessMaxEig a₁ a₂ γ α • sharpnessMaxEigVec a₁ a₂ γ α := by
  have ha₁ : 0 < a₁ := ha₂.trans ha
  have hthresh_pos : 0 < γ * (a₁ - a₂) / (2 * a₁ * a₂) :=
    div_pos (mul_pos hγ0 (sub_pos.mpr ha)) (by positivity)
  have hα_pos : 0 < α := hthresh_pos.trans hα
  have hgt1 : 1 < sharpnessMaxEig a₁ a₂ γ α := by
    rw [sharpnessMaxEig_def]
    have hmul : γ * (a₁ - a₂) < α * (2 * a₁ * a₂) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * a₁ * a₂)).mp hα
    have hsq_lt : (γ + (a₁ - a₂) * α) ^ 2 < (a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2 := by nlinarith
    have hlt_sqrt : γ + (a₁ - a₂) * α < Real.sqrt ((a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    linarith
  have hv1 : 0 < sharpnessMaxEigVec a₁ a₂ γ α 1 := by
    rw [sharpnessMaxEigVec_one, sharpnessMaxEig_def]
    have hsqrt_nn : 0 ≤ Real.sqrt ((a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have heig : sharpnessStepMatrix a₁ a₂ γ α *ᵥ sharpnessMaxEigVec a₁ a₂ γ α =
      sharpnessMaxEig a₁ a₂ γ α • sharpnessMaxEigVec a₁ a₂ γ α := by
    set lam : ℝ := sharpnessMaxEig a₁ a₂ γ α
    have hchar : (lam - ((1 - γ) + (a₂ - a₁) * α)) ^ 2 = (a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2 := by
      have hsub : lam - ((1 - γ) + (a₂ - a₁) * α) = Real.sqrt ((a₁ + a₂) ^ 2 * α ^ 2 + γ ^ 2) := by
        dsimp only [lam]; rw [sharpnessMaxEig_def]; ring
      rw [hsub, Real.sq_sqrt (by positivity)]
    dsimp only [lam] at hchar
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sharpnessStepMatrix_apply_zero_zero, sharpnessStepMatrix_apply_zero_one,
        sharpnessMaxEigVec_zero, sharpnessMaxEigVec_one, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sharpnessStepMatrix_apply_one_zero, sharpnessStepMatrix_apply_one_one,
        sharpnessMaxEigVec_zero, sharpnessMaxEigVec_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -hchar
  exact ⟨hgt1, by simp [hγ0], hv1, heig⟩

/-- **Lemma 4.1 (`Unconstrained_DGD_with_general_stepsize.tex:538`, divergence on complement of
sub-eigenspace):** whenever `α > γ * (a₁ - a₂) / (2 * a₁ * a₂)` and the initial state `X₀` has
nonzero inner product with the positive eigenvector `sharpnessMaxEigVec a₁ a₂ γ α`, the DGD
trajectory diverges to `+∞`. -/
theorem sharpness_dgd_diverges_of_not_orth {a₁ a₂ γ α : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hγ0 : 0 < γ) (hα : γ * (a₁ - a₂) / (2 * a₁ * a₂) < α)
    (X₀ : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))
    (horth : sharpnessMaxEigVec a₁ a₂ γ α ⬝ᵥ sharpnessState X₀ ≠ 0) :
    Tendsto (fun t ↦
      ‖dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t‖) atTop atTop := by
  obtain ⟨hgt1, hv0, _, heig⟩ := sharpness_eigenvalue_gt_one ha₂ ha hγ0 hα
  set M : Matrix (Fin 2) (Fin 2) ℝ := sharpnessStepMatrix a₁ a₂ γ α
  set v : Fin 2 → ℝ := sharpnessMaxEigVec a₁ a₂ γ α
  set lam : ℝ := sharpnessMaxEig a₁ a₂ γ α
  have hsymm : Mᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdot_step : ∀ u : Fin 2 → ℝ, v ⬝ᵥ (M *ᵥ u) = lam * (v ⬝ᵥ u) := by
    intro u
    calc
      v ⬝ᵥ (M *ᵥ u) = (v ᵥ* M) ⬝ᵥ u := Matrix.dotProduct_mulVec v M u
      _ = (Mᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ v) ⬝ᵥ u := by rw [hsymm]
      _ = (lam • v) ⬝ᵥ u := by rw [heig]
      _ = lam * (v ⬝ᵥ u) := smul_dotProduct lam v u
  have hdot_pow : ∀ t : ℕ, v ⬝ᵥ ((M ^ t) *ᵥ sharpnessState X₀) =
      lam ^ t * (v ⬝ᵥ sharpnessState X₀) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        v ⬝ᵥ ((M ^ (t + 1)) *ᵥ sharpnessState X₀)
            = v ⬝ᵥ ((M * M ^ t) *ᵥ sharpnessState X₀) := by rw [pow_succ']
        _ = v ⬝ᵥ (M *ᵥ ((M ^ t) *ᵥ sharpnessState X₀)) := by rw [Matrix.mulVec_mulVec]
        _ = lam * (v ⬝ᵥ ((M ^ t) *ᵥ sharpnessState X₀)) := hdot_step _
        _ = lam ^ (t + 1) * (v ⬝ᵥ sharpnessState X₀) := by rw [ih, pow_succ']; ring
  set vnorm : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hvnorm_pos : 0 < vnorm := Real.sqrt_pos.mpr (by positivity)
  have hcs : ∀ t : ℕ, |v ⬝ᵥ sharpnessState X₀| / vnorm * lam ^ t ≤
      ‖dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t‖ := by
    intro t
    set Xt := dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t
    have hst : sharpnessState Xt = (M ^ t) *ᵥ sharpnessState X₀ :=
      sharpness_dgdIter_eq_mulVec a₁ a₂ γ α X₀ t
    have hdot_eq : v ⬝ᵥ sharpnessState Xt = lam ^ t * (v ⬝ᵥ sharpnessState X₀) := by
      rw [hst, hdot_pow]
    have hsq_cs : (v ⬝ᵥ sharpnessState Xt) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * ‖Xt‖ ^ 2 := by
      rw [norm_sq_eq_sharpnessState Xt]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0 * sharpnessState Xt 1 - v 1 * sharpnessState Xt 0)]
    have habs_le : |lam ^ t * (v ⬝ᵥ sharpnessState X₀)| ≤ vnorm * ‖Xt‖ := by
      rw [← hdot_eq]
      refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hvnorm_pos.le (norm_nonneg _))).mp ?_
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq_cs
    rw [abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hgt1) t)] at habs_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hvnorm_pos]
    linarith
  have hc_pos : 0 < |v ⬝ᵥ sharpnessState X₀| / vnorm :=
    div_pos (abs_pos.mpr horth) hvnorm_pos
  have htend : Tendsto (fun t : ℕ ↦ |v ⬝ᵥ sharpnessState X₀| / vnorm * lam ^ t) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hgt1)
  exact tendsto_atTop_mono hcs htend

/-- Corollary of Lemma 4.1: every nonzero initial state `(x₁(0), x₂(0))` with non-opposite signs
(`0 ≤ x₁(0) * x₂(0)`) diverges to `+∞` whenever `α > γ * (a₁ - a₂) / (2 * a₁ * a₂)`. -/
theorem sharpness_dgd_diverges_of_same_sign {a₁ a₂ γ α : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hγ0 : 0 < γ) (hα : γ * (a₁ - a₂) / (2 * a₁ * a₂) < α)
    (X₀ : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))
    (hne : sharpnessState X₀ ≠ 0) (hsign : 0 ≤ sharpnessState X₀ 0 * sharpnessState X₀ 1) :
    Tendsto (fun t ↦
      ‖dgdIter (sharpnessMatrix γ) (sharpnessCost a₁ a₂) (fun _ ↦ α) X₀ t‖) atTop atTop := by
  obtain ⟨_, hv0, hv1, _⟩ := sharpness_eigenvalue_gt_one ha₂ ha hγ0 hα
  refine sharpness_dgd_diverges_of_not_orth ha₂ ha hγ0 hα X₀ fun horth ↦ ?_
  simp only [dotProduct, Fin.sum_univ_two] at horth
  have hx0_ne_or_x1_ne : sharpnessState X₀ 0 ≠ 0 ∨ sharpnessState X₀ 1 ≠ 0 := by
    by_contra! hall
    apply hne; ext i; fin_cases i <;> simp_all
  rcases hx0_ne_or_x1_ne with hx0 | hx1
  · rcases lt_trichotomy (sharpnessState X₀ 0) 0 with hneg | heq0 | hpos
    · have hx1_le : sharpnessState X₀ 1 ≤ 0 := nonpos_of_mul_nonneg_right hsign hneg
      nlinarith
    · exact hx0 heq0
    · have hx1_ge : 0 ≤ sharpnessState X₀ 1 := nonneg_of_mul_nonneg_right hsign hpos
      nlinarith
  · rcases lt_trichotomy (sharpnessState X₀ 1) 0 with hneg | heq0 | hpos
    · have hx0_le : sharpnessState X₀ 0 ≤ 0 := nonpos_of_mul_nonneg_left hsign hneg
      nlinarith
    · exact hx1 heq0
    · have hx0_ge : 0 ≤ sharpnessState X₀ 0 := nonneg_of_mul_nonneg_left hsign hpos
      nlinarith

/-- **Sub-eigenspace counterexample to unrestricted Lemma 4.1:** for
`(a₁, a₂, γ, α) = (2, 1, 1/4, 1/8)` and initial state `X₀` with coordinates `(2, 3 - √13)`, both
initial coordinates are nonzero and `α = 1/8 > 1/16 = γ (a₁ - a₂) / (2 a₁ a₂)`, yet the DGD
trajectory converges geometrically to `0` at rate `(5 - √13) / 8 ∈ (0, 1)`. -/
theorem sharpness_dgd_converges_counterexample
    (X₀ : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))
    (hX₀0 : sharpnessState X₀ 0 = 2) (hX₀1 : sharpnessState X₀ 1 = 3 - Real.sqrt 13) :
    (1 / 4 : ℝ) * (2 - 1) / (2 * 2 * 1) < (1 / 8 : ℝ) ∧
      sharpnessState X₀ 0 ≠ 0 ∧ sharpnessState X₀ 1 ≠ 0 ∧
      Tendsto (fun t ↦
        ‖dgdIter (sharpnessMatrix (1 / 4)) (sharpnessCost 2 1) (fun _ ↦ (1 / 8 : ℝ)) X₀ t‖)
        atTop (nhds 0) := by
  have hsqrt13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsqrt13_gt3 : (3 : ℝ) < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt13_lt4 : Real.sqrt 13 < (4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx1_ne : (3 : ℝ) - Real.sqrt 13 ≠ 0 := by linarith
  set lam : ℝ := (5 - Real.sqrt 13) / 8
  have hlam0 : 0 ≤ lam := by simp only [lam]; linarith
  have hlam1 : lam < 1 := by simp only [lam]; linarith
  have heig : sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) *ᵥ sharpnessState X₀ =
      lam • sharpnessState X₀ := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sharpnessStepMatrix_apply_zero_zero, sharpnessStepMatrix_apply_zero_one,
        hX₀0, hX₀1, Pi.smul_apply, smul_eq_mul, lam]
      ring
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sharpnessStepMatrix_apply_one_zero, sharpnessStepMatrix_apply_one_one,
        hX₀0, hX₀1, Pi.smul_apply, smul_eq_mul, lam]
      nlinarith
  have hpow : ∀ t : ℕ, sharpnessState
      (dgdIter (sharpnessMatrix (1 / 4)) (sharpnessCost 2 1) (fun _ ↦ (1 / 8 : ℝ)) X₀ t) =
      lam ^ t • sharpnessState X₀ := by
    intro t
    rw [sharpness_dgdIter_eq_mulVec]
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        (sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) ^ (t + 1)) *ᵥ sharpnessState X₀
            = (sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) *
                sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) ^ t) *ᵥ sharpnessState X₀ := by
              rw [pow_succ']
        _ = sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) *ᵥ
              (sharpnessStepMatrix 2 1 (1 / 4) (1 / 8) ^ t *ᵥ sharpnessState X₀) := by
              rw [Matrix.mulVec_mulVec]
        _ = lam ^ (t + 1) • sharpnessState X₀ := by
              rw [ih, Matrix.mulVec_smul, heig, smul_smul, mul_comm (lam ^ t) lam, ← pow_succ']
  have hnorm_eq : ∀ t : ℕ,
      ‖dgdIter (sharpnessMatrix (1 / 4)) (sharpnessCost 2 1) (fun _ ↦ (1 / 8 : ℝ)) X₀ t‖ =
        ‖X₀‖ * lam ^ t := by
    intro t
    set Xt :=
      dgdIter (sharpnessMatrix (1 / 4)) (sharpnessCost 2 1) (fun _ ↦ (1 / 8 : ℝ)) X₀ t
    refine (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hlam0 t))).mp ?_
    rw [norm_sq_eq_sharpnessState Xt, hpow t, mul_pow, norm_sq_eq_sharpnessState X₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨by norm_num, by rw [hX₀0]; norm_num, by rw [hX₀1]; exact hx1_ne, ?_⟩
  simp_rw [hnorm_eq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).const_mul ‖X₀‖

/-- **Corollary 4.3 (`Unconstrained_DGD_with_general_stepsize.tex:585`, parameter instantiation):**
setting `a₁ = L / 2`, `a₂ = L / 2 - μ` (`0 < μ`, `2 * μ < L`), and
`β = mixingSpectralNorm (sharpnessMatrix γ) = 1 - 2 * γ` yields a `μ`-strongly convex total cost
with `L`-smooth local costs and divergence threshold
`γ * (a₁ - a₂) / (2 * a₁ * a₂) = μ * (1 - β) / (L * (L - 2 * μ))`. -/
theorem sharpness_threshold_instantiation {L μ γ : ℝ} (hμ : 0 < μ) (hL : 2 * μ < L)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    let a₁ := L / 2
    let a₂ := L / 2 - μ
    let β := mixingSpectralNorm (sharpnessMatrix γ)
    0 < a₂ ∧ a₂ < a₁ ∧
      dgdMaxLip (sharpnessLip a₁ a₂) = L ∧
      StrongConvexOn Set.univ μ (dgdTotalCost (sharpnessCost a₁ a₂)) ∧
      γ * (a₁ - a₂) / (2 * a₁ * a₂) = μ * (1 - β) / (L * (L - 2 * μ)) := by
  dsimp only
  have ha₂ : 0 < L / 2 - μ := by linarith
  have ha : L / 2 - μ < L / 2 := by linarith
  have hβ : mixingSpectralNorm (sharpnessMatrix γ) = 1 - 2 * γ :=
    sharpnessMatrix_mixingSpectralNorm hγ0 hγ1
  have hsub : L / 2 - (L / 2 - μ) = μ := by ring
  refine ⟨ha₂, ha, ?_, ?_, ?_⟩
  · rw [dgdMaxLip_sharpnessLip ha.le]; ring
  · have hsc := sharpnessCost_strongConvexOn (L / 2) (L / 2 - μ)
    rwa [hsub] at hsc
  · rw [hβ]
    have hL_ne : L ≠ 0 := by linarith
    have hL2μ_ne : L - 2 * μ ≠ 0 := by linarith
    field_simp [hL_ne, hL2μ_ne]
    ring

/-- **Corollary 4.3 (`Unconstrained_DGD_with_general_stepsize.tex:585`, large-`L` asymptotic
sharpness):** for fixed `0 < μ` and `β ≠ 1`, the ratio of the sufficient stepsize bound to the
two-agent divergence threshold tends to `1` as `L → +∞`. -/
theorem sharpness_threshold_tendsto_atTop {μ β : ℝ} (hμ : 0 < μ) (hβ : β ≠ 1) :
    Tendsto (fun L ↦
      (dgdEta μ L * (1 - β) / (L * (dgdEta μ L + L))) /
        (μ * (1 - β) / (L * (L - 2 * μ)))) atTop (nhds 1) ∧
    Tendsto (fun L ↦
      (dgdEta μ L * (1 - β) / (L * (μ + L))) /
        (μ * (1 - β) / (L * (L - 2 * μ)))) atTop (nhds 1) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hev : ∀ᶠ L in atTop, max 0 (2 * μ) < L := eventually_gt_atTop (max 0 (2 * μ))
  refine ⟨?_, ?_⟩
  · have heq : (fun L ↦
        (dgdEta μ L * (1 - β) / (L * (dgdEta μ L + L))) /
          (μ * (1 - β) / (L * (L - 2 * μ)))) =ᶠ[atTop]
        fun L ↦ (1 - 2 * μ * L⁻¹) / (1 + 2 * μ * L⁻¹) := by
      filter_upwards [hev] with L hL
      have hL0 : L ≠ 0 := ((le_max_left 0 (2 * μ)).trans_lt hL).ne'
      have hL2μ : L - 2 * μ ≠ 0 := sub_ne_zero.mpr ((le_max_right 0 (2 * μ)).trans_lt hL).ne'
      have hμL : μ + L ≠ 0 := by linarith [(le_max_left 0 (2 * μ)).trans_lt hL]
      have h2μL : 2 * μ + L ≠ 0 := by linarith [(le_max_left 0 (2 * μ)).trans_lt hL]
      rw [dgdEta_def]
      field_simp [hμ.ne', h1β, hL0, hL2μ, hμL, h2μL]
      ring
    have hlim : Tendsto (fun L : ℝ ↦ (1 - 2 * μ * L⁻¹) / (1 + 2 * μ * L⁻¹)) atTop
        (nhds ((1 - 2 * μ * 0) / (1 + 2 * μ * 0))) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (2 * μ))).div
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (2 * μ))) (by norm_num)
    conv_rhs => rw [show (1 : ℝ) = (1 - 2 * μ * 0) / (1 + 2 * μ * 0) by norm_num]
    exact Tendsto.congr' heq.symm hlim
  · have heq : (fun L ↦
        (dgdEta μ L * (1 - β) / (L * (μ + L))) /
          (μ * (1 - β) / (L * (L - 2 * μ)))) =ᶠ[atTop]
        fun L ↦ (1 - 2 * μ * L⁻¹) / (1 + μ * L⁻¹) ^ 2 := by
      filter_upwards [hev] with L hL
      have hL0 : L ≠ 0 := ((le_max_left 0 (2 * μ)).trans_lt hL).ne'
      have hL2μ : L - 2 * μ ≠ 0 := sub_ne_zero.mpr ((le_max_right 0 (2 * μ)).trans_lt hL).ne'
      have hμL : μ + L ≠ 0 := by linarith [(le_max_left 0 (2 * μ)).trans_lt hL]
      have hnum : 1 - 2 * μ * L⁻¹ = (L - 2 * μ) / L := by field_simp [hL0]
      have hden : 1 + μ * L⁻¹ = (μ + L) / L := by field_simp [hL0]; ring
      calc
        (dgdEta μ L * (1 - β) / (L * (μ + L))) / (μ * (1 - β) / (L * (L - 2 * μ)))
            = L * (L - 2 * μ) / (μ + L) ^ 2 := by
              rw [dgdEta_def]; field_simp [hμ.ne', h1β, hL0, hL2μ, hμL]
        _ = ((L - 2 * μ) / L) / ((μ + L) / L) ^ 2 := by
              field_simp [hL0, hμL]
        _ = (1 - 2 * μ * L⁻¹) / (1 + μ * L⁻¹) ^ 2 := by rw [hnum, hden]
    have hlim : Tendsto (fun L : ℝ ↦ (1 - 2 * μ * L⁻¹) / (1 + μ * L⁻¹) ^ 2) atTop
        (nhds ((1 - 2 * μ * 0) / (1 + μ * 0) ^ 2)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (2 * μ))).div
        ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul μ)).pow 2) (by norm_num)
    conv_rhs => rw [show (1 : ℝ) = (1 - 2 * μ * 0) / (1 + μ * 0) ^ 2 by norm_num]
    exact Tendsto.congr' heq.symm hlim

/-- **Corollary 4.3 (`Unconstrained_DGD_with_general_stepsize.tex:585`, small-`μ` asymptotic
sharpness):** for fixed `0 < L` and `β ≠ 1`, the ratio of the sufficient stepsize bound to the
two-agent divergence threshold tends to `1` as `μ → 0⁺`. -/
theorem sharpness_threshold_tendsto_nhdsWithin_zero {L β : ℝ} (hL : 0 < L) (hβ : β ≠ 1) :
    Tendsto (fun μ ↦
      (dgdEta μ L * (1 - β) / (L * (dgdEta μ L + L))) /
        (μ * (1 - β) / (L * (L - 2 * μ)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto (fun μ ↦
      (dgdEta μ L * (1 - β) / (L * (μ + L))) /
        (μ * (1 - β) / (L * (L - 2 * μ)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hev : ∀ᶠ μ in nhdsWithin 0 (Set.Ioi 0), μ ∈ Set.Ioo 0 (L / 2) :=
    Ioo_mem_nhdsGT (half_pos hL)
  refine ⟨?_, ?_⟩
  · have heq : (fun μ ↦
        (dgdEta μ L * (1 - β) / (L * (dgdEta μ L + L))) /
          (μ * (1 - β) / (L * (L - 2 * μ)))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun μ ↦ (L - 2 * μ) / (L + 2 * μ) := by
      filter_upwards [hev] with μ hμ
      have hμ0 : μ ≠ 0 := hμ.1.ne'
      have hL2μ : L - 2 * μ ≠ 0 := by linarith [hμ.2]
      have hμL : μ + L ≠ 0 := by linarith [hμ.1]
      have h2μL : 2 * μ + L ≠ 0 := by linarith [hμ.1]
      rw [dgdEta_def]
      field_simp [hμ0, h1β, hL.ne', hL2μ, hμL, h2μL]
      ring
    have hcont : ContinuousAt (fun μ : ℝ ↦ (L - 2 * μ) / (L + 2 * μ)) 0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by linarith)
    have hval : (L - 2 * (0 : ℝ)) / (L + 2 * 0) = 1 := by
      simp [div_self hL.ne']
    exact Tendsto.congr' heq.symm (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)
  · have heq : (fun μ ↦
        (dgdEta μ L * (1 - β) / (L * (μ + L))) /
          (μ * (1 - β) / (L * (L - 2 * μ)))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun μ ↦ L * (L - 2 * μ) / (μ + L) ^ 2 := by
      filter_upwards [hev] with μ hμ
      have hμ0 : μ ≠ 0 := hμ.1.ne'
      have hL2μ : L - 2 * μ ≠ 0 := by linarith [hμ.2]
      have hμL : μ + L ≠ 0 := by linarith [hμ.1]
      rw [dgdEta_def]
      field_simp [hμ0, h1β, hL.ne', hL2μ, hμL]
    have hcont : ContinuousAt (fun μ : ℝ ↦ L * (L - 2 * μ) / (μ + L) ^ 2) 0 :=
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
        ((continuousAt_id.add continuousAt_const).pow 2) (by positivity)
    have hval : L * (L - 2 * (0 : ℝ)) / (0 + L) ^ 2 = 1 := by
      simp [sq, hL.ne']
    exact Tendsto.congr' heq.symm (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)

end SharpnessExample

end Papers.arxiv_2203_09079
