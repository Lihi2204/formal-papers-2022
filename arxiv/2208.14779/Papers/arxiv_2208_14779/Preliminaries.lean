module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, "Necessary and
   sufficient conditions for a family of continuous functions to form a Karhunen-Lo\`eve basis",
   arXiv:2208.14779, https://arxiv.org/abs/2208.14779. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Process.CovarianceKernelClosure
public import Papers.arxiv_2208_14779.Defs

import PaperLib.Analysis.PositiveDefinite.MercerExpansion

/-!
# Covariance Kernel Bridges and Introductory Karhunen–Loève Kernel Identities

This module establishes the covariance-kernel partial-sum closure and introductory spectral,
$L^2(D \times D)$, and $L^1(D)$ identities for continuous Karhunen–Loève expansions on compact
subsets of Euclidean space (`arXiv:2208.14779v1`, Ricardo Carrizo Vergara, *Necessary and
sufficient conditions for a family of continuous functions to form a Karhunen-Loève basis*,
August 2022), proved in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Covariance Kernel Partial-Sum Closure**:
   Application of `ProbabilityTheory.isCovarianceKernel_finset_sum`,
   `ProbabilityTheory.isCovarianceKernel_rankOne`, and
   `ProbabilityTheory.isCovarianceKernel_of_tendsto` to truncated Karhunen–Loève partial sums and
   their uniform limits
   (`Papers.«arxiv-2208.14779».isCovarianceKernel_klKernelPartialSum`,
   `Papers.«arxiv-2208.14779».isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum`).
2. **Introductory Spectral, Mercer, $L^2(D \times D)$, and $L^1(D)$ Identities**:
   Square-summability of nonnegative $\ell^1$ sequences
   (`Papers.«arxiv-2208.14779».summable_sq_of_summable_of_nonneg`), continuity and $L^2(D)$
   membership of nonzero-eigenvalue integral eigenfunctions
   (`Papers.«arxiv-2208.14779».continuous_eigenfunction_of_integral_kernel_eq`,
   `Papers.«arxiv-2208.14779».memLp_two_eigenfunction_of_integral_kernel_eq`,
   `Papers.«arxiv-2208.14779».continuous_eigenfunction_of_memLp_two_integral_kernel_eq`,
   `Papers.«arxiv-2208.14779».exists_continuous_eigenfunction_ae_eq_of_memLp_two`),
   Mercer's Karhunen–Loève expansion in $C(D \times D)$ and $L^2(D \times D)$ and full
   eigenfunction Hilbert basis under open-positive measure
   (`Papers.«arxiv-2208.14779».exists_mercer_klExpansion_of_isOpenPosMeasure`,
   `Papers.«arxiv-2208.14779».exists_hilbertBasis_klEigenfunctions_of_isOpenPosMeasure`),
   tensor-square orthonormality and unconditional $L^2(D \times D)$ convergence of Karhunen–Loève
   partial sums (`Papers.«arxiv-2208.14779».inner_klTensorTerm_toCompactProdL2`,
   `Papers.«arxiv-2208.14779».orthonormal_klTensorTerm_toCompactProdL2`,
   `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum_of_summable_sq`,
   `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum`), continuity of
   `Papers.«arxiv-2208.14779».toCompactProdL2` under uniform convergence and the Dini-Mercer
   converse from continuous $L^2(D \times D)$ limits to uniform convergence
   (`Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_of_tendstoUniformly`,
   `Papers.«arxiv-2208.14779».tendstoUniformly_of_tendsto_toCompactProdL2`), diagonal $L^1(D)$
   identities (`Papers.«arxiv-2208.14779».integral_klDiagPartialSum`,
   `Papers.«arxiv-2208.14779».dist_klDiagPartialSum_toCompactDomainL1`), and eigenfunction and trace
   identities for uniform limits
   (`Papers.«arxiv-2208.14779».integral_limitKernel_mul_eigenfunction`,
   `Papers.«arxiv-2208.14779».integral_diag_limitKernel_eq_tsum`).

## Main declarations

* `Papers.«arxiv-2208.14779».isCovarianceKernel_klKernelPartialSum`,
  `Papers.«arxiv-2208.14779».isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum`.
* `Papers.«arxiv-2208.14779».summable_sq_of_summable_of_nonneg`,
  `Papers.«arxiv-2208.14779».continuous_eigenfunction_of_integral_kernel_eq`,
  `Papers.«arxiv-2208.14779».memLp_two_eigenfunction_of_integral_kernel_eq`,
  `Papers.«arxiv-2208.14779».continuous_eigenfunction_of_memLp_two_integral_kernel_eq`,
  `Papers.«arxiv-2208.14779».exists_continuous_eigenfunction_ae_eq_of_memLp_two`,
  `Papers.«arxiv-2208.14779».exists_mercer_klExpansion_of_isOpenPosMeasure`,
  `Papers.«arxiv-2208.14779».exists_hilbertBasis_klEigenfunctions_of_isOpenPosMeasure`,
  `Papers.«arxiv-2208.14779».inner_klTensorTerm_toCompactProdL2`,
  `Papers.«arxiv-2208.14779».orthonormal_klTensorTerm_toCompactProdL2`,
  `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum_of_summable_sq`,
  `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum`,
  `Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_of_tendstoUniformly`,
  `Papers.«arxiv-2208.14779».integral_klDiagPartialSum`,
  `Papers.«arxiv-2208.14779».dist_klDiagPartialSum_toCompactDomainL1`,
  `Papers.«arxiv-2208.14779».integral_limitKernel_mul_eigenfunction`,
  `Papers.«arxiv-2208.14779».integral_diag_limitKernel_eq_tsum`,
  `Papers.«arxiv-2208.14779».tendstoUniformly_of_tendsto_toCompactProdL2`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`):
  * `\label{Eq:KExpansion}`: `Papers.«arxiv-2208.14779».summable_sq_of_summable_of_nonneg`,
    `Papers.«arxiv-2208.14779».exists_mercer_klExpansion_of_isOpenPosMeasure`,
    `Papers.«arxiv-2208.14779».exists_hilbertBasis_klEigenfunctions_of_isOpenPosMeasure`,
    `Papers.«arxiv-2208.14779».integral_limitKernel_mul_eigenfunction`,
    `Papers.«arxiv-2208.14779».integral_diag_limitKernel_eq_tsum`.
  * `\label{Eq:fnLnEigen}`:
    `Papers.«arxiv-2208.14779».continuous_eigenfunction_of_integral_kernel_eq`,
    `Papers.«arxiv-2208.14779».memLp_two_eigenfunction_of_integral_kernel_eq`,
    `Papers.«arxiv-2208.14779».continuous_eigenfunction_of_memLp_two_integral_kernel_eq`,
    `Papers.«arxiv-2208.14779».exists_continuous_eigenfunction_ae_eq_of_memLp_two`,
    `Papers.«arxiv-2208.14779».integral_limitKernel_mul_eigenfunction`.
  * `\label{Eq:LimitExpansion}`:
    `Papers.«arxiv-2208.14779».isCovarianceKernel_klKernelPartialSum`,
    `Papers.«arxiv-2208.14779».isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum`,
    `Papers.«arxiv-2208.14779».orthonormal_klTensorTerm_toCompactProdL2`,
    `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum_of_summable_sq`,
    `Papers.«arxiv-2208.14779».exists_productL2_tendsto_klKernelPartialSum`,
    `Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_of_tendstoUniformly`,
    `Papers.«arxiv-2208.14779».tendstoUniformly_of_tendsto_toCompactProdL2`.
  * `\label{Eq:DefVn}`: `Papers.«arxiv-2208.14779».integral_klDiagPartialSum`,
    `Papers.«arxiv-2208.14779».dist_klDiagPartialSum_toCompactDomainL1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Covariance kernel partial-sum closure -/

section CovarianceKernelBridges

variable {X : Type*} [TopologicalSpace X]

/-- Every truncated Karhunen–Loève partial sum with nonnegative weights `0 ≤ lam j` is a covariance
kernel. -/
theorem isCovarianceKernel_klKernelPartialSum (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (n : ℕ) :
    IsCovarianceKernel (Function.curry (klKernelPartialSum f lam n)) := by
  have heq : Function.curry (klKernelPartialSum f lam n) =
      fun x y ↦ ∑ j ∈ Finset.Iic n, lam j * (f j x * f j y) := by
    ext x y
    simp [Function.curry]
  rw [heq]
  exact ProbabilityTheory.isCovarianceKernel_finset_sum (Finset.Iic n) fun j _ ↦
    (ProbabilityTheory.isCovarianceKernel_rankOne (f j)).smul (hlam j)

/-- Any continuous uniform limit of `klKernelPartialSum f lam n` with nonnegative weights
`0 ≤ lam j` is a covariance kernel. -/
theorem isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum {f : ℕ → C(X, ℝ)}
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {K : C(X × X, ℝ)}
    (hunif : TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) :
    IsCovarianceKernel (Function.curry K) :=
  ProbabilityTheory.isCovarianceKernel_of_tendsto
    (Eventually.of_forall fun n ↦ isCovarianceKernel_klKernelPartialSum f hlam n)
    fun x y ↦ hunif.tendsto_at (x, y)

end CovarianceKernelBridges

/-! ### 2. Introductory spectral, `L²(D × D)`, and `L¹(D)` identities -/

section IntroductoryResults

/-- Every nonnegative summable real sequence is square-summable (`∑' n, (lam n) ^ 2 < ∞`). -/
theorem summable_sq_of_summable_of_nonneg {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    (hsum : Summable lam) :
    Summable (fun n ↦ (lam n) ^ 2) := by
  refine hsum.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(Metric.tendsto_nhds.mp hsum.tendsto_atTop_zero) 1 zero_lt_one] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam n)] at hn
  rw [Real.norm_of_nonneg (sq_nonneg (lam n)), sq]
  nlinarith [hlam n]

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma continuous_compact_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ}
    (hg : Continuous g) :
    Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma tendsto_integral_of_tendstoUniformly {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {F : ℕ → α → ℝ} {G : α → ℝ} (hF : ∀ m, Continuous (F m)) (hG : Continuous G)
    (hunif : TendstoUniformly F G atTop) :
    Tendsto (fun m ↦ ∫ x, F m x ∂ν) atTop (𝓝 (∫ x, G x ∂ν)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden_pos : 0 < ν.real Set.univ + 1 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / (ν.real Set.univ + 1)) (div_pos hε hden_pos))
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (continuous_compact_integrable (hF m))
    (continuous_compact_integrable hG)]
  calc |∫ x, (F m x - G x) ∂ν|
      = ‖∫ x, (F m x - G x) ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖F m x - G x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (ε / (ν.real Set.univ + 1)) ∂ν := by
        refine integral_mono ((continuous_compact_integrable (hF m)).sub
          (continuous_compact_integrable hG)).norm (integrable_const _) fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
        exact (hN m hm x).le
    _ = ν.real Set.univ * (ε / (ν.real Set.univ + 1)) := by rw [integral_const, smul_eq_mul]
    _ < (ν.real Set.univ + 1) * (ε / (ν.real Set.univ + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hden_pos)
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

/-- If `K : C(D × D, ℝ)` is a continuous kernel on a compact domain `D ⊆ ℝ^d` and `g : D → ℝ` is
integrable against the subtype Lebesgue measure and satisfies the integral eigenvalue equation
`c * g x = ∫ y : D, K (x, y) * g y ∂μ` with `c ≠ 0`, then `g` is continuous on `D`. -/
theorem continuous_eigenfunction_of_integral_kernel_eq (hD : IsCompact D) (K : C(D × D, ℝ))
    {g : D → ℝ}
    (hg_int : Integrable g (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume))
    {c : ℝ} (hc : c ≠ 0)
    (heig : ∀ x : D,
      c * g x = ∫ y : D, K (x, y) * g y
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) :
    Continuous g := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
  have hint_cont : Continuous (fun x : D ↦ ∫ y : D, K (x, y) * g y ∂μ) := by
    refine continuous_of_dominated (bound := fun y ↦ max M 0 * ‖g y‖) ?_ ?_ ?_ ?_
    · intro x
      exact (K.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable
    · intro x
      refine .of_forall fun y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM (x, y) (Set.mem_univ _)).trans (le_max_left M 0)) (norm_nonneg (g y))
    · exact hg_int.norm.const_mul (max M 0)
    · exact .of_forall fun y ↦ (K.continuous.comp (Continuous.prodMk_left y)).mul continuous_const
  have hfun : g = fun x : D ↦ c⁻¹ * ∫ y : D, K (x, y) * g y ∂μ := by
    ext x
    rw [← heig x, inv_mul_cancel_left₀ hc]
  rw [hfun]
  exact continuous_const.mul hint_cont

/-- Under the hypotheses of `continuous_eigenfunction_of_integral_kernel_eq`, the eigenfunction `g`
automatically belongs to `L²(D)`. -/
theorem memLp_two_eigenfunction_of_integral_kernel_eq (hD : IsCompact D) (K : C(D × D, ℝ))
    {g : D → ℝ}
    (hg_int : Integrable g (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume))
    {c : ℝ} (hc : c ≠ 0)
    (heig : ∀ x : D,
      c * g x = ∫ y : D, K (x, y) * g y
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) :
    MemLp g 2 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  let G : C(D, ℝ) := ⟨g, continuous_eigenfunction_of_integral_kernel_eq hD K hg_int hc heig⟩
  exact G.memLp (p := 2) (μ := μ) ℝ

/-- If `K : C(D × D, ℝ)` is a continuous kernel on a compact domain `D ⊆ ℝ^d` and `g ∈ L²(D)`
satisfies the integral eigenvalue equation `c * g x = ∫ y : D, K (x, y) * g y ∂μ` with `c ≠ 0`
(`\label{Eq:fnLnEigen}`), then `g` is continuous on `D`. -/
theorem continuous_eigenfunction_of_memLp_two_integral_kernel_eq (hD : IsCompact D)
    (K : C(D × D, ℝ)) {g : D → ℝ}
    (hg_l2 : MemLp g 2 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume))
    {c : ℝ} (hc : c ≠ 0)
    (heig : ∀ x : D,
      c * g x = ∫ y : D, K (x, y) * g y
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) :
    Continuous g := by
  let _ : IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
    isFiniteMeasure_comap_subtype_volume hD
  exact continuous_eigenfunction_of_integral_kernel_eq hD K (hg_l2.integrable one_le_two) hc heig

private lemma continuous_integral_kernel_mul_of_integrable (hD : IsCompact D) (K : C(D × D, ℝ))
    {g : D → ℝ}
    (hg_int : Integrable g (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) :
    Continuous (fun x : D ↦ ∫ y : D, K (x, y) * g y
      ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
  refine continuous_of_dominated (bound := fun y ↦ max M 0 * ‖g y‖) ?_ ?_ ?_ ?_
  · intro x
    exact (K.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable.mul
      hg_int.aestronglyMeasurable
  · intro x
    refine .of_forall fun y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM (x, y) (Set.mem_univ _)).trans (le_max_left M 0)) (norm_nonneg (g y))
  · exact hg_int.norm.const_mul (max M 0)
  · exact .of_forall fun y ↦ (K.continuous.comp (Continuous.prodMk_left y)).mul continuous_const

/-- If `K : C(D × D, ℝ)` is a continuous kernel on a compact domain `D ⊆ ℝ^d` and `g ∈ L²(D)`
satisfies the integral eigenvalue equation `c * g x = ∫ y : D, K (x, y) * g y ∂μ` almost
everywhere with `c ≠ 0` (`\label{Eq:fnLnEigen}`), then `g` agrees almost everywhere with a
continuous eigenfunction `g_cont : C(D, ℝ)` satisfying the equation everywhere on `D`. -/
theorem exists_continuous_eigenfunction_ae_eq_of_memLp_two (hD : IsCompact D) (K : C(D × D, ℝ))
    {g : D → ℝ}
    (hg_l2 : MemLp g 2 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume))
    {c : ℝ} (hc : c ≠ 0)
    (heig :
      (fun x : D ↦ c * g x) =ᵐ[Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume]
        fun x : D ↦ ∫ y : D, K (x, y) * g y
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) :
    ∃ g_cont : C(D, ℝ),
      g =ᵐ[Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume] g_cont ∧
        ∀ x : D, c * g_cont x = ∫ y : D, K (x, y) * g_cont y
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) := by
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hg_int : Integrable g μ := hg_l2.integrable one_le_two
  let g_cont : C(D, ℝ) :=
    ⟨fun x : D ↦ c⁻¹ * ∫ y : D, K (x, y) * g y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul_of_integrable hD K hg_int)⟩
  have hg_ae : g =ᵐ[μ] g_cont := by
    filter_upwards [heig] with x hx
    dsimp only [g_cont, ContinuousMap.coe_mk]
    rw [← hx, inv_mul_cancel_left₀ hc]
  refine ⟨g_cont, hg_ae, fun x ↦ ?_⟩
  have heq_rhs : (∫ y : D, K (x, y) * g y ∂μ) = ∫ y : D, K (x, y) * g_cont y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with y hy
    rw [hy]
  change c * (c⁻¹ * ∫ y : D, K (x, y) * g y ∂μ) = ∫ y : D, K (x, y) * g_cont y ∂μ
  rw [mul_inv_cancel_left₀ hc, heq_rhs]

/-- The `L²(D × D)` inner product of two tensor-square kernels `klTensorTerm g₁` and
`klTensorTerm g₂` equals the square of the `L²(D)` inner product of `g₁` and `g₂`. -/
theorem inner_klTensorTerm_toCompactProdL2 (hD : IsCompact D) (g₁ g₂ : C(D, ℝ)) :
    ⟪toCompactProdL2 hD (klTensorTerm g₁), toCompactProdL2 hD (klTensorTerm g₂)⟫_ℝ =
      (⟪toCompactDomainL2 hD g₁, toCompactDomainL2 hD g₂⟫_ℝ) ^ 2 := by
  let _ : IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
    isFiniteMeasure_comap_subtype_volume hD
  rw [inner_toCompactProdL2, inner_toCompactDomainL2, sq]
  have hrew : (fun p : D × D ↦ klTensorTerm g₁ p * klTensorTerm g₂ p) =
      fun p : D × D ↦ (g₁ p.1 * g₂ p.1) * (g₁ p.2 * g₂ p.2) := by
    ext p
    simp only [klTensorTerm_apply]
    ring
  rw [hrew, integral_prod_mul (fun x : D ↦ g₁ x * g₂ x) (fun y : D ↦ g₁ y * g₂ y)]

/-- If `(f_n)` is an orthonormal family in `L²(D)` consisting of continuous functions on a compact
domain `D ⊆ ℝ^d`, then the tensor-square family `(f_n ⊗ f_n)` is orthonormal in `L²(D × D)`. -/
theorem orthonormal_klTensorTerm_toCompactProdL2 (hD : IsCompact D) {ι : Type*}
    {f : ι → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) :
    Orthonormal ℝ (fun n ↦ toCompactProdL2 hD (klTensorTerm (f n))) := by
  refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
  · have hsq : ‖toCompactProdL2 hD (klTensorTerm (f n))‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_klTensorTerm_toCompactProdL2,
        real_inner_self_eq_norm_sq, hf.1 n]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · dsimp only
    rw [inner_klTensorTerm_toCompactProdL2, hf.2 hnm, zero_pow two_ne_zero]

/-- For any `L²(D)`-orthonormal sequence of continuous functions `f : ℕ → C(D, ℝ)` on a compact
domain `D ⊆ ℝ^d` and any square-summable coefficient sequence `lam : ℕ → ℝ`, the truncated
Karhunen–Loève partial sums converge in `L²(D × D)`. -/
theorem exists_productL2_tendsto_klKernelPartialSum_of_summable_sq (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_sq : Summable (fun n ↦ (lam n) ^ 2)) :
    ∃ K_L2 : Lp ℝ 2 ((Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).prod
        (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)),
      Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop (𝓝 K_L2) := by
  have horth := orthonormal_klTensorTerm_toCompactProdL2 hD hf
  have hnorm_sq : Summable (fun n ↦ ‖lam n‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hlam_sq
  have hsum_vec : Summable (fun j ↦ lam j • toCompactProdL2 hD (klTensorTerm (f j))) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (horth.orthogonalFamily.summable_iff_norm_sq_summable lam).mpr hnorm_sq
  refine ⟨∑' j, lam j • toCompactProdL2 hD (klTensorTerm (f j)), ?_⟩
  have hpartial : (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) =
      fun n ↦ ∑ j ∈ Finset.range (n + 1), lam j • toCompactProdL2 hD (klTensorTerm (f j)) := by
    funext n
    rw [klKernelPartialSum_def, map_sum, Nat.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun j _ ↦
      (toCompactProdL2 hD).map_smul (lam j) (klTensorTerm (f j))
  rw [hpartial]
  exact hsum_vec.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- For any `L²(D)`-orthonormal sequence of continuous functions `f : ℕ → C(D, ℝ)` on a compact
domain `D ⊆ ℝ^d` and any nonnegative summable sequence `lam : ℕ → ℝ`, the Karhunen–Loève partial
sums `\sum_{j \le n} \lambda_j f_j \otimes f_j` converge unconditionally in `L²(D × D)`. -/
theorem exists_productL2_tendsto_klKernelPartialSum (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hsum : Summable lam) :
    ∃ K_L2 : Lp ℝ 2 ((Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).prod
        (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)),
      Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop (𝓝 K_L2) :=
  exists_productL2_tendsto_klKernelPartialSum_of_summable_sq hD hf
    (summable_sq_of_summable_of_nonneg hlam hsum)

/-- Uniform convergence of continuous kernels `F n → K` on `D × D` implies `L²(D × D)` convergence
of their embeddings `toCompactProdL2 hD (F n) → toCompactProdL2 hD K`. -/
theorem tendsto_toCompactProdL2_of_tendstoUniformly (hD : IsCompact D)
    {F : ℕ → C(D × D, ℝ)} {K : C(D × D, ℝ)}
    (hunif : TendstoUniformly (fun n p ↦ F n p) K atTop) :
    Tendsto (fun n ↦ toCompactProdL2 hD (F n)) atTop (𝓝 (toCompactProdL2 hD K)) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hunif_sq : TendstoUniformly (fun n (p : D × D) ↦ (F n p - K p) ^ 2)
      (fun _ : D × D ↦ (0 : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (Real.sqrt ε) (Real.sqrt_pos.mpr hε))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn p ↦ ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hd : |F n p - K p| < Real.sqrt ε := by
      simpa only [Real.dist_eq, abs_sub_comm] using hN n hn p
    calc (F n p - K p) ^ 2
        = |F n p - K p| ^ 2 := (sq_abs _).symm
      _ < (Real.sqrt ε) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.sqrt_pos.mpr hε)]
          exact hd)
      _ = ε := Real.sq_sqrt hε.le
  have htend_sq : Tendsto (fun n ↦ ‖toCompactProdL2 hD (F n) - toCompactProdL2 hD K‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm_eq : (fun n ↦ ‖toCompactProdL2 hD (F n) - toCompactProdL2 hD K‖ ^ 2) =
        fun n ↦ ∫ p : D × D, (F n p - K p) ^ 2 ∂(μ.prod μ) := by
      funext n
      rw [← map_sub, norm_sq_toCompactProdL2 hD]
      rfl
    rw [hnorm_eq]
    have hcont_sq : ∀ n, Continuous (fun p : D × D ↦ (F n p - K p) ^ 2) :=
      fun n ↦ ((F n).continuous.sub K.continuous).pow 2
    simpa only [integral_zero] using
      tendsto_integral_of_tendstoUniformly (μ.prod μ) hcont_sq continuous_const hunif_sq
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_eq : (fun n ↦ dist (toCompactProdL2 hD (F n)) (toCompactProdL2 hD K)) =
      fun n ↦ Real.sqrt (‖toCompactProdL2 hD (F n) - toCompactProdL2 hD K‖ ^ 2) := by
    funext n
    rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hdist_eq]
  simpa only [Real.sqrt_zero,
    Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htend_sq

/-- Mercer's theorem (`\label{Eq:KExpansion}`) on a compact domain `D ⊆ ℝ^d` with open-positive
subtype Lebesgue measure: every continuous covariance kernel `K : C(D × D, ℝ)` admits a
nonnegative, antitone, `ℓ¹`-summable eigenvalue sequence `lam` with trace
`∑' k, lam k = ∫ x, K (x, x)` and continuous eigenfunctions `e k` such that
`klKernelPartialSum e lam n` converges to `K` pointwise (`HasSum`), uniformly on `D × D`, and in
`L²(D × D)`. -/
theorem exists_mercer_klExpansion_of_isOpenPosMeasure (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {K : C(D × D, ℝ)} (hK : IsCovarianceKernel (Function.curry K)) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(D, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      Memℓp lam 1 ∧
      (∑' k, lam k = ∫ x : D, K (x, x)
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k →
        ∫ x : D, e j x * e k x
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = 0) ∧
      (∀ k, 0 < lam k →
        ∫ x : D, (e k x) ^ 2
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = 1) ∧
      (∀ k x,
        ∫ y : D, K (x, y) * e k y
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) =
          lam k * e k x) ∧
      (∀ x y : D, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum e lam n p) K atTop ∧
      Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum e lam n)) atTop
        (𝓝 (toCompactProdL2 hD K)) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hK_psd : ∀ (n : ℕ) (x : Fin n → D), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    ProbabilityTheory.isCovarianceKernel_iff_forall_fin.mp hK
  obtain ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, he_zero, he_orth_ne, he_orth_sq,
    he_eig, he_hasSum, hunif_range⟩ := MeasureTheory.exists_mercer_expansion (μ := μ) hK_psd
  have hlam_l1 : Memℓp lam 1 := (memℓp_one_iff_summable_of_nonneg hlam_nn).mpr hlam_sum
  have hunif_kl : TendstoUniformly (fun n p ↦ klKernelPartialSum e lam n p) K atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif_range ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_range ε hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
    have hsum_eq : klKernelPartialSum e lam n p =
        ∑ k ∈ Finset.range (n + 1), lam k * e k p.1 * e k p.2 := by
      rw [klKernelPartialSum_apply, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    exact hN (n + 1) (Nat.le_succ_of_le hn) p
  exact ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, hlam_l1, hlam_tsum, he_zero, he_orth_ne,
    he_orth_sq, he_eig, he_hasSum, hunif_kl,
    tendsto_toCompactProdL2_of_tendstoUniformly hD hunif_kl⟩

/-- Full orthonormal Hilbert basis of `L²(D)` consisting of eigenfunctions of the integral
operator induced by a continuous covariance kernel `K : C(D × D, ℝ)` on a compact domain `D ⊆ ℝ^d`
with open-positive subtype Lebesgue measure (`\label{Eq:KExpansion}`), together with the
corresponding continuous eigenfunctions on the positive-eigenvalue subspace and the pointwise
Mercer expansion. -/
theorem exists_hilbertBasis_klEigenfunctions_of_isOpenPosMeasure (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {K : C(D × D, ℝ)} (hK : IsCovarianceKernel (Function.curry K)) :
    let _ : IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
      isFiniteMeasure_comap_subtype_volume hD
    ∃ (ι : Type)
      (b : HilbertBasis ι ℝ
        (Lp ℝ 2 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)))
      (nu : ι → ℝ) (φ : ι → C(D, ℝ)),
      (∀ i, hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) (b i) = nu i • b i) ∧
      (∀ i, 0 ≤ nu i) ∧
      Tendsto nu cofinite (𝓝 0) ∧
      Summable nu ∧
      (∑' i, nu i = ∫ x : D, K (x, x)
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)) ∧
      (∀ i, 0 < nu i → toCompactDomainL2 hD (φ i) = b i) ∧
      (∀ i, nu i = 0 → φ i = 0) ∧
      (∀ i x,
        ∫ y : D, K (x, y) * φ i y
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) =
          nu i * φ i x) ∧
      (∀ i j, i ≠ j →
        ∫ x : D, φ i x * φ j x
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = 0) ∧
      (∀ i, 0 < nu i →
        ∫ x : D, (φ i x) ^ 2
          ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = 1) ∧
      (∀ (f : Finset ι) (x : D), ∑ i ∈ f, nu i * (φ i x) ^ 2 ≤ K (x, x)) ∧
      (∀ x y : D, HasSum (fun i ↦ nu i * φ i x * φ i y) (K (x, y))) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hK_psd : ∀ (n : ℕ) (x : Fin n → D), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    ProbabilityTheory.isCovarianceKernel_iff_forall_fin.mp hK
  exact MeasureTheory.exists_hilbertBasis_continuous_eigenfunctions (μ := μ) hK_psd

/-- Integral of the diagonal variance partial sum `klDiagPartialSum f lam n` against the subtype
Lebesgue measure for an `L²(D)`-orthonormal sequence `f`. -/
theorem integral_klDiagPartialSum (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) (lam : ℕ → ℝ) (n : ℕ) :
    ∫ x : D, klDiagPartialSum f lam n x
      ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) =
      ∑ j ∈ Finset.Iic n, lam j := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have horth := (orthonormal_toCompactDomainL2_iff hD).mp hf
  simp only [klDiagPartialSum_apply]
  rw [integral_finsetSum (f := fun j x ↦ lam j * (f j x) ^ 2) _ fun j _ ↦
    continuous_compact_integrable (g := fun x ↦ lam j * (f j x) ^ 2)
      (continuous_const.mul ((f j).continuous.pow 2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, horth.1 j, mul_one]

/-- Exact `L¹(D)` distance between diagonal partial sums `v_n` and `v_m` for an `L²(D)`-orthonormal
sequence `f` and nonnegative weights `0 ≤ lam j`. -/
theorem dist_klDiagPartialSum_toCompactDomainL1 (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (n m : ℕ) :
    dist (toCompactDomainL1 hD (klDiagPartialSum f lam n))
        (toCompactDomainL1 hD (klDiagPartialSum f lam m)) =
      ∑ j ∈ Finset.Ioc (min n m) (max n m), lam j := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have horth := (orthonormal_toCompactDomainL2_iff hD).mp hf
  rw [dist_toCompactDomainL1]
  simp_rw [abs_klDiagPartialSum_sub_eq f hlam n m]
  rw [integral_finsetSum (f := fun j x ↦ lam j * (f j x) ^ 2) _ fun j _ ↦
    continuous_compact_integrable (g := fun x ↦ lam j * (f j x) ^ 2)
      (continuous_const.mul ((f j).continuous.pow 2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, horth.1 j, mul_one]

/-- If the truncated Karhunen–Loève partial sums associated with an `L²(D)`-orthonormal continuous
family `f` converge uniformly on `D × D` to `K : C(D × D, ℝ)`, then every `f n` satisfies the
integral eigenvalue equation `∫ y : D, K (x, y) * f n y ∂μ = lam n * f n x`. -/
theorem integral_limitKernel_mul_eigenfunction (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) {lam : ℕ → ℝ} {K : C(D × D, ℝ)}
    (hunif : TendstoUniformly (fun m p ↦ klKernelPartialSum f lam m p) K atTop)
    (n : ℕ) (x : D) :
    ∫ y : D, K (x, y) * f n y
      ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = lam n * f n x := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have horth := (orthonormal_toCompactDomainL2_iff hD).mp hf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f n).continuous.continuousOn
  let slice (m : ℕ) (y : D) : ℝ := klKernelPartialSum f lam m (x, y) * f n y
  have hunif_slice : TendstoUniformly slice (fun y : D ↦ K (x, y) * f n y) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hM_pos : 0 < max M 0 + 1 := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (ε / (max M 0 + 1)) (div_pos hε hM_pos))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun m hm y ↦ ?_⟩
    rw [Real.dist_eq]
    have hK_diff : |K (x, y) - klKernelPartialSum f lam m (x, y)| < ε / (max M 0 + 1) := by
      simpa only [Real.dist_eq] using hN m hm (x, y)
    have hf_bound : |f n y| ≤ max M 0 :=
      (Real.norm_eq_abs (f n y)).symm.trans_le
        ((hM y (Set.mem_univ y)).trans (le_max_left M 0))
    calc |K (x, y) * f n y - slice m y|
        = |K (x, y) - klKernelPartialSum f lam m (x, y)| * |f n y| := by
            dsimp only [slice]
            rw [← sub_mul, abs_mul]
      _ ≤ (ε / (max M 0 + 1)) * max M 0 :=
          mul_le_mul hK_diff.le hf_bound (abs_nonneg _) (div_pos hε hM_pos).le
      _ < (ε / (max M 0 + 1)) * (max M 0 + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have htend_int : Tendsto (fun m ↦ ∫ y : D, slice m y ∂μ) atTop
      (𝓝 (∫ y : D, K (x, y) * f n y ∂μ)) :=
    tendsto_integral_of_tendstoUniformly μ
      (fun m ↦ ((klKernelPartialSum f lam m).continuous.comp
        (Continuous.prodMk_right x)).mul (f n).continuous)
      ((K.continuous.comp (Continuous.prodMk_right x)).mul (f n).continuous)
      hunif_slice
  have hev_const :
      (fun _ : ℕ ↦ lam n * f n x) =ᶠ[atTop] fun m ↦ ∫ y : D, slice m y ∂μ := by
    filter_upwards [eventually_ge_atTop n] with m hm
    symm
    have hslice_eq (y : D) : slice m y = ∑ j ∈ Finset.Iic m, (lam j * f j x) * (f j y * f n y) := by
      dsimp only [slice]
      rw [klKernelPartialSum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hslice_eq]
    rw [integral_finsetSum (f := fun j y ↦ (lam j * f j x) * (f j y * f n y)) _ fun j _ ↦
      continuous_compact_integrable (g := fun y ↦ (lam j * f j x) * (f j y * f n y))
        (continuous_const.mul ((f j).continuous.mul (f n).continuous))]
    calc ∑ j ∈ Finset.Iic m, ∫ y : D, (lam j * f j x) * (f j y * f n y) ∂μ
        = ∑ j ∈ Finset.Iic m, (lam j * f j x) * ∫ y : D, f j y * f n y ∂μ :=
            Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = (lam n * f n x) * ∫ y : D, f n y * f n y ∂μ := by
            refine Finset.sum_eq_single n (fun j _ hjn ↦ ?_) (fun hn_not ↦ ?_)
            · rw [horth.2 j n hjn, mul_zero]
            · exact (hn_not (Finset.mem_Iic.mpr hm)).elim
      _ = lam n * f n x := by
            have hsq : (∫ y : D, f n y * f n y ∂μ) = ∫ y : D, (f n y) ^ 2 ∂μ :=
              integral_congr_ae (.of_forall fun y ↦ (sq (f n y)).symm)
            rw [hsq, horth.1 n, mul_one]
  exact tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' hev_const)

/-- If the truncated Karhunen–Loève partial sums associated with an `L²(D)`-orthonormal continuous
family `f` and summable sequence `lam` converge uniformly on `D × D` to `K : C(D × D, ℝ)`, then
the diagonal integral of `K` equals the total eigenvalue sum `∑' n, lam n`. -/
theorem integral_diag_limitKernel_eq_tsum (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) {lam : ℕ → ℝ} (hsum : Summable lam)
    {K : C(D × D, ℝ)}
    (hunif : TendstoUniformly (fun m p ↦ klKernelPartialSum f lam m p) K atTop) :
    ∫ x : D, K (x, x)
      ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) = ∑' n, lam n := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hunif_diag :
      TendstoUniformly (fun m (x : D) ↦ klDiagPartialSum f lam m x)
        (fun x : D ↦ K (x, x)) atTop := by
    have hcomp := hunif.comp fun x : D ↦ (x, x)
    simpa only [Function.comp_def, klKernelPartialSum_diag] using hcomp
  have htend_int : Tendsto (fun m ↦ ∫ x : D, klDiagPartialSum f lam m x ∂μ) atTop
      (𝓝 (∫ x : D, K (x, x) ∂μ)) :=
    tendsto_integral_of_tendstoUniformly μ
      (fun m ↦ (klDiagPartialSum f lam m).continuous)
      (K.continuous.comp (continuous_id.prodMk continuous_id)) hunif_diag
  have hint_eq (m : ℕ) :
      (∫ x : D, klDiagPartialSum f lam m x ∂μ) = ∑ j ∈ Finset.range (m + 1), lam j := by
    rw [integral_klDiagPartialSum hD hf lam m, Nat.range_succ_eq_Iic]
  simp_rw [hint_eq] at htend_int
  exact tendsto_nhds_unique htend_int (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private lemma adjointKernelL2_toCompactProdL2_eq_of_tendsto (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    {lam : ℕ → ℝ} {K : C(D × D, ℝ)}
    (hL2 : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (toCompactProdL2 hD K))) :
    let _ : IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
      isFiniteMeasure_comap_subtype_volume hD
    adjointKernelL2 (toCompactProdL2 hD K) = toCompactProdL2 hD K := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hadj_swap (G : C(D × D, ℝ)) :
      adjointKernelL2 (toCompactProdL2 hD G) =
        toCompactProdL2 hD (G.comp ⟨Prod.swap, continuous_swap⟩) := by
    rw [adjointKernelL2_eq_iff]
    filter_upwards [coeFn_toCompactProdL2 hD (G.comp ⟨Prod.swap, continuous_swap⟩),
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        (coeFn_toCompactProdL2 hD G)] with q hGswap hGqswap
    change starRingEnd ℝ ((toCompactProdL2 hD G) q.swap) =
      (toCompactProdL2 hD (G.comp ⟨Prod.swap, continuous_swap⟩)) q
    rw [hGswap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, starRingEnd_apply, star_trivial]
    exact hGqswap
  have hadj_partial (n : ℕ) :
      adjointKernelL2 (toCompactProdL2 hD (klKernelPartialSum f lam n)) =
        toCompactProdL2 hD (klKernelPartialSum f lam n) := by
    rw [hadj_swap]
    congr 1
    ext ⟨x, y⟩
    simp [mul_comm]
  have hL2_adj : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (adjointKernelL2 (toCompactProdL2 hD K))) := by
    have hcomp :=
      ((adjointKernelL2 (𝕜 := ℝ) (μ := μ) (ν := μ)).continuous.tendsto
        (toCompactProdL2 hD K)).comp hL2
    simpa only [Function.comp_def, hadj_partial] using hcomp
  exact (tendsto_nhds_unique hL2 hL2_adj).symm

private lemma symm_of_adjointKernelL2_toCompactProdL2_eq (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {K : C(D × D, ℝ)}
    (hK_adj :
      let _ : IsFiniteMeasure
          (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
        isFiniteMeasure_comap_subtype_volume hD
      adjointKernelL2 (toCompactProdL2 hD K) = toCompactProdL2 hD K) :
    ∀ x y : D, K (x, y) = K (y, x) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  let Kswap : C(D × D, ℝ) := K.comp ⟨Prod.swap, continuous_swap⟩
  have hK_swap_eq : toCompactProdL2 hD Kswap = toCompactProdL2 hD K := by
    rw [← hK_adj]
    symm
    rw [adjointKernelL2_eq_iff]
    filter_upwards [coeFn_toCompactProdL2 hD Kswap,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        (coeFn_toCompactProdL2 hD K)] with q hswap hq
    change starRingEnd ℝ ((toCompactProdL2 hD K) q.swap) = (toCompactProdL2 hD Kswap) q
    rw [hswap, starRingEnd_apply, star_trivial]
    exact hq
  intro x y
  have h := DFunLike.congr_fun (toCompactProdL2_injective hD hK_swap_eq) (x, y)
  exact h.symm

private lemma hilbertSchmidtIntegralCLM_klKernelPartialSum (hD : IsCompact D) (f : ℕ → C(D, ℝ))
    (lam : ℕ → ℝ) (n : ℕ) :
    let _ : IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
      isFiniteMeasure_comap_subtype_volume hD
    ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume),
      hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n)) u =
        ∑ j ∈ Finset.Iic n, (lam j * ⟪toCompactDomainL2 hD (f j), u⟫_ℝ) •
          toCompactDomainL2 hD (f j) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  intro _ u
  have hsum_lp : toCompactProdL2 hD (klKernelPartialSum f lam n) =
      ∑ j ∈ Finset.Iic n, lam j • (mercerRankOneKernel (f j) (f j)).toLp 2 (μ.prod μ) ℝ := by
    rw [klKernelPartialSum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (toCompactProdL2 hD).map_smul (lam j) (klTensorTerm (f j))
  rw [hsum_lp, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, hilbertSchmidtIntegralCLM_mercerRankOneKernel, smul_smul]

private lemma posSemidef_of_tendsto_toCompactProdL2 (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {f : ℕ → C(D, ℝ)} {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {K : C(D × D, ℝ)}
    (hL2 : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (toCompactProdL2 hD K))) :
    ∀ (n : ℕ) (x : Fin n → D), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hK_adj := adjointKernelL2_toCompactProdL2_eq_of_tendsto hD hL2
  have hK_symm := symm_of_adjointKernelL2_toCompactProdL2_eq hD hK_adj
  have hTK_sa : IsSelfAdjoint (hilbertSchmidtIntegralCLM (toCompactProdL2 hD K)) :=
    isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hK_adj
  have hTK_pos : (hilbertSchmidtIntegralCLM (toCompactProdL2 hD K)).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hTK_sa, fun u ↦ ?_⟩
    have hcont_eval :
        Continuous (fun A : Lp ℝ 2 (μ.prod μ) ↦ hilbertSchmidtIntegralCLM A u) :=
      ((hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := μ) (ν := μ)).flip u).continuous
    have hcont_inner :
        Continuous (fun A : Lp ℝ 2 (μ.prod μ) ↦ ⟪hilbertSchmidtIntegralCLM A u, u⟫_ℝ) :=
      hcont_eval.inner continuous_const
    have htend_inner :
        Tendsto
          (fun n ↦
            ⟪hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n)) u, u⟫_ℝ)
          atTop (𝓝 ⟪hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) u, u⟫_ℝ) :=
      (hcont_inner.tendsto (toCompactProdL2 hD K)).comp hL2
    refine ge_of_tendsto htend_inner (Eventually.of_forall fun n ↦ ?_)
    have hcov_n := isCovarianceKernel_klKernelPartialSum f hlam n
    have hpsd_n := ProbabilityTheory.isCovarianceKernel_iff_forall_fin.mp hcov_n
    exact (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hpsd_n).inner_nonneg_left u
  exact (forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM hK_symm).mpr hTK_pos

private lemma eigenfunction_eq_of_tendsto_toCompactProdL2 (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {f : ℕ → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} {K : C(D × D, ℝ)}
    (hL2 : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (toCompactProdL2 hD K))) :
    ∀ i x,
      ∫ y : D, K (x, y) * f i y
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) =
        lam i * f i x := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  intro i x
  have heig_lp :
      hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) (toCompactDomainL2 hD (f i)) =
        lam i • toCompactDomainL2 hD (f i) := by
    have hcont_eval :
        Continuous (fun A : Lp ℝ 2 (μ.prod μ) ↦
          hilbertSchmidtIntegralCLM A (toCompactDomainL2 hD (f i))) :=
      ((hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := μ) (ν := μ)).flip
        (toCompactDomainL2 hD (f i))).continuous
    have htend_eval :
        Tendsto
          (fun n ↦ hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n))
            (toCompactDomainL2 hD (f i)))
          atTop
          (𝓝 (hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) (toCompactDomainL2 hD (f i)))) :=
      (hcont_eval.tendsto (toCompactProdL2 hD K)).comp hL2
    have hev_eq :
        (fun n ↦ hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n))
          (toCompactDomainL2 hD (f i))) =ᶠ[atTop]
          fun _ ↦ lam i • toCompactDomainL2 hD (f i) := by
      filter_upwards [eventually_ge_atTop i] with n hn
      rw [hilbertSchmidtIntegralCLM_klKernelPartialSum hD f lam n (toCompactDomainL2 hD (f i))]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi_not ↦ ?_)]
      · rw [real_inner_self_eq_norm_sq, hf.1 i, one_pow, mul_one]
      · rw [hf.2 hji, mul_zero, zero_smul]
      · exact (hi_not (Finset.mem_Iic.mpr hn)).elim
    exact tendsto_nhds_unique htend_eval (tendsto_const_nhds.congr' hev_eq.symm)
  let lhs : C(D, ℝ) :=
    ⟨fun z : D ↦ ∫ y : D, K (z, y) * f i y ∂μ,
      continuous_integral_kernel_mul_of_integrable hD K
        (continuous_compact_integrable (f i).continuous)⟩
  let rhs : C(D, ℝ) := lam i • f i
  have h_ae : (lhs : D → ℝ) =ᵐ[μ] rhs := by
    have hae_TK := coeFn_hilbertSchmidtIntegralCLM (toCompactProdL2 hD K)
      (toCompactDomainL2 hD (f i))
    have hae_K := Measure.ae_ae_of_ae_prod (coeFn_toCompactProdL2 hD K)
    have hae_f := coeFn_toCompactDomainL2 hD (f i)
    have hae_smul := Lp.coeFn_smul (lam i) (toCompactDomainL2 hD (f i))
    filter_upwards [hae_TK, hae_K, hae_smul, hae_f] with z hz_TK hz_K hz_smul hz_f
    have hint_eq :
        (∫ y : D, (toCompactProdL2 hD K) (z, y) * (toCompactDomainL2 hD (f i)) y ∂μ) =
          ∫ y : D, K (z, y) * f i y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hz_K, hae_f] with y hy_K hy_f
      rw [hy_K, hy_f]
    have hz_val : (hilbertSchmidtIntegralCLM (toCompactProdL2 hD K)
        (toCompactDomainL2 hD (f i))) z = (lam i • toCompactDomainL2 hD (f i)) z := by
      rw [heig_lp]
    dsimp only [lhs, rhs, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
    rw [← hint_eq, ← hz_TK, hz_val, hz_smul, Pi.smul_apply, smul_eq_mul, hz_f]
  have h_lp_eq : toCompactDomainL2 hD lhs = toCompactDomainL2 hD rhs := by
    refine Lp.ext ?_
    filter_upwards [coeFn_toCompactDomainL2 hD lhs, coeFn_toCompactDomainL2 hD rhs, h_ae]
      with z hz_l hz_r hz_eq
    rw [hz_l, hz_r, hz_eq]
  exact DFunLike.congr_fun (toCompactDomainL2_injective hD h_lp_eq) x

private lemma ker_orth_of_tendsto_toCompactProdL2 (hD : IsCompact D) {f : ℕ → C(D, ℝ)}
    {lam : ℕ → ℝ} {K : C(D × D, ℝ)}
    (hL2 : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (toCompactProdL2 hD K))) :
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
    let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
    ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(f i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) u = 0 := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  intro _ _ _ u hu
  have hcont_eval : Continuous (fun A : Lp ℝ 2 (μ.prod μ) ↦ hilbertSchmidtIntegralCLM A u) :=
    ((hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := μ) (ν := μ)).flip u).continuous
  have htend_eval :
      Tendsto
        (fun n ↦ hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n)) u)
        atTop (𝓝 (hilbertSchmidtIntegralCLM (toCompactProdL2 hD K) u)) :=
    (hcont_eval.tendsto (toCompactProdL2 hD K)).comp hL2
  have hzero (n : ℕ) :
      hilbertSchmidtIntegralCLM (toCompactProdL2 hD (klKernelPartialSum f lam n)) u = 0 := by
    rw [hilbertSchmidtIntegralCLM_klKernelPartialSum hD f lam n u]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hinner0 : ⟪toCompactDomainL2 hD (f j), u⟫_ℝ = 0 := hu j
      rw [hinner0, mul_zero, zero_smul]
  simp_rw [hzero] at htend_eval
  exact tendsto_nhds_unique htend_eval tendsto_const_nhds

/-- If the `L²(D × D)` limit of `klKernelPartialSum f lam n` for an `L²(D)`-orthonormal continuous
family `f` and nonnegative weights `0 ≤ lam n` agrees with a continuous kernel `K : C(D × D, ℝ)`
on an open-positive compact domain `D ⊆ ℝ^d` (`\label{Eq:LimitExpansion}`), then `K` is a
covariance kernel and `klKernelPartialSum f lam n` converges uniformly to `K` on `D × D`. -/
theorem tendstoUniformly_of_tendsto_toCompactProdL2 (hD : IsCompact D)
    [Measure.IsOpenPosMeasure
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume)]
    {f : ℕ → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {K : C(D × D, ℝ)}
    (hL2 : Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
      (𝓝 (toCompactProdL2 hD K))) :
    IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hK_psd := posSemidef_of_tendsto_toCompactProdL2 hD hlam hL2
  have hK_cov : IsCovarianceKernel (Function.curry K) :=
    ProbabilityTheory.isCovarianceKernel_iff_forall_fin.mpr hK_psd
  have heig := eigenfunction_eq_of_tendsto_toCompactProdL2 hD hf hL2
  have hspan := ker_orth_of_tendsto_toCompactProdL2 hD hL2
  have hunif_range :
      TendstoUniformly
        (fun (N : ℕ) (p : D × D) ↦ ∑ i ∈ Finset.range N, lam i * f i p.1 * f i p.2) K atTop :=
    MeasureTheory.tendstoUniformly_nat_mercer hK_psd hf heig hspan
  refine ⟨hK_cov, ?_⟩
  rw [Metric.tendstoUniformly_iff] at hunif_range ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_range ε hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
  have hsum_eq : klKernelPartialSum f lam n p =
      ∑ k ∈ Finset.range (n + 1), lam k * f k p.1 * f k p.2 := by
    rw [klKernelPartialSum_apply, ← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  exact hN (n + 1) (Nat.le_succ_of_le hn) p

end IntroductoryResults

end Papers.arxiv_2208_14779
