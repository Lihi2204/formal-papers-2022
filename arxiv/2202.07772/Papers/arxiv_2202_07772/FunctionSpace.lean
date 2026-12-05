module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel M. Cohen, Mauro Pagliacci, Massimo A
   Picardello, "Universal properties of the isotropic Laplace operator on homogeneous trees",
   arXiv:2202.07772 (v2), https://arxiv.org/abs/2202.07772 (DOI:
   https://doi.org/10.1016/j.aim.2022.108311). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Papers.arxiv_2202_07772.Polyharmonic
public import Papers.arxiv_2202_07772.WeightedSpace

import Mathlib.Analysis.Complex.Liouville

/-!
# Banach Spaces of $\lambda$-Polyharmonic Functions on Homogeneous Trees

Formalizes Section 3 (pointwise convergence, Cauchy estimates, unscaled-norm divergence at
$\lambda = 1$, injectivity of the generalized Poisson series, and the Banach function space
$Y_{\lambda, R}(E)$) of `arxiv-2202.07772` on a homogeneous tree `G : SimpleGraph V` of degree
`q + 1` (`2 ≤ q`) rooted at `o : V`:

1. **Pointwise bounds & Poisson series evaluation (`Papers.«arxiv_2202_07772».evalPoissonSeries`)**:
   proves the elementary total-variation pointwise bound on `poissonTransformMeasure`, establishes
   absolute summability and continuous pointwise evaluation of
   $\Phi(\sigma)(x) = \sum_{j=0}^\infty \mathbf{K}_\lambda^{(j)}(\sigma_j)(x)$ under both
   $0 < R < \mathrm{specDist}\, q\, \lambda$ and $(R = 1,\; 1 \le \mathrm{specDist}\, q\, \lambda)$,
   proves Proposition 3.3 (Cauchy sequences converge pointwise to their norm limit), and proves
   the exact intertwining $(P - \lambda I)\Phi(\sigma) = \Phi(S\sigma)$ and agreement on
   $\mathcal{H}_\lambda$.
2. **Unscaled-norm divergence witness
   (`Papers.«arxiv_2202_07772».exists_cauchySeq_polyharmonic_no_pointwise_limit`)**:
   at $\lambda = 1$ (and whenever $\mathrm{branchDist}\, q\, \lambda < 1$), exhibits a Cauchy
   sequence of $\lambda$-polyharmonic functions in the unscaled norm ($R = 1$) with no pointwise
   limit.
3. **Injectivity & faithful function-space realization
   (`Papers.«arxiv_2202_07772».injective_evalPoissonSeries`,
   `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace`)**: proves injectivity of $\Phi$ for
   $0 < R < \mathrm{specDist}\, q\, \lambda$ and realizes $Y_{\lambda, R}(E)$ as a genuine Banach
   space of functions $V \to \mathbb{C}$ isometrically isomorphic to `WeightedSeqSpace E R`.

## Main declarations

- `Papers.«arxiv_2202_07772».norm_poissonTransformMeasure_le`,
  `Papers.«arxiv_2202_07772».norm_poissonTransformMeasure_le_of_cauchyBound`,
  `Papers.«arxiv_2202_07772».summable_poissonTransformMeasure_of_lt_specDist`,
  `Papers.«arxiv_2202_07772».summable_poissonTransformMeasure_one`
- `Papers.«arxiv_2202_07772».evalPoissonSeries`,
  `Papers.«arxiv_2202_07772».norm_evalPoissonSeries_le`,
  `Papers.«arxiv_2202_07772».continuous_evalPoissonSeries_at`,
  `Papers.«arxiv_2202_07772».cauchySeq_evalPoissonSeries_of_lt_specDist`,
  `Papers.«arxiv_2202_07772».cauchySeq_evalPoissonSeries_one`,
  `Papers.«arxiv_2202_07772».transitionSub_evalPoissonSeries`,
  `Papers.«arxiv_2202_07772».transitionSub_pow_evalPoissonSeries`
- `Papers.«arxiv_2202_07772».exists_cauchySeq_polyharmonic_no_pointwise_limit`,
  `Papers.«arxiv_2202_07772».exists_cauchySeq_polyharmonic_no_pointwise_limit_at_one`
- `Papers.«arxiv_2202_07772».injective_evalPoissonSeries`,
  `Papers.«arxiv_2202_07772».WeightedSeqSpace.mapCLM`,
  `Papers.«arxiv_2202_07772».evalPoissonSeriesOn`,
  `Papers.«arxiv_2202_07772».injective_evalPoissonSeriesOn`
- `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace`,
  `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace.ofWeightedSeqₗᵢ`,
  `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace.toWeightedSeqₗᵢ`,
  `Papers.«arxiv_2202_07772».PolyharmonicBanachSpace.dense_polyharmonic`,
  `Papers.«arxiv_2202_07772».PolyharmonicLpOneSpace`

## Source correspondence

- `def:the_p-norm_of_lambda-polyharmonic_functions`, `eq:the_norm_of_lambda-polyharmonic_functions`:
  `evalPoissonSeries_of_isFinitelySupported`,
  `evalPoissonSeries_mem_polyharmonicSubmodule_of_isFinitelySupported`.
- `prop:norm_convergence=>pointwise_convergence`, Eq. (3.3)–(3.4):
  `norm_poissonTransformMeasure_le_of_cauchyBound`, `norm_evalPoissonSeries_le`,
  `continuous_evalPoissonSeries_at`, `cauchySeq_evalPoissonSeries_of_lt_specDist`,
  `cauchySeq_evalPoissonSeries_one`, `exists_cauchySeq_polyharmonic_no_pointwise_limit`,
  `exists_cauchySeq_polyharmonic_no_pointwise_limit_at_one`.
- `def:the_right_space`, `rem:surjectivity_of_P-lambda_on_a_dense_subspace`:
  `injective_evalPoissonSeries`, `PolyharmonicBanachSpace`,
  `PolyharmonicBanachSpace.dense_polyharmonic`, `PolyharmonicLpOneSpace`.
-/

@[expose] public section

namespace Papers.«arxiv_2202_07772»

open MeasureTheory SimpleGraph
open scoped Topology ENNReal NNReal

/-! ### Pointwise Bounds and Generalized Poisson Series Evaluation -/

section PoissonSeries

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma sum_norm_boundarySector_le_variation (hG : G.IsTree) (o : V)
    (μ : MeasureTheory.VectorMeasure (hG.GeodesicRay o) ℂ) (n : ℕ) :
    ∑ u ∈ hG.sphereFinset o n, ‖μ (hG.boundarySector o u)‖ ≤ μ.variation.real Set.univ := by
  classical
  let s₀ := (hG.sphereFinset o n).filter fun u ↦ (hG.boundarySector o u).Nonempty
  have hsum_eq : ∑ u ∈ hG.sphereFinset o n, ‖μ (hG.boundarySector o u)‖ =
      ∑ u ∈ s₀, ‖μ (hG.boundarySector o u)‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not (hG.sphereFinset o n)
      (fun u ↦ (hG.boundarySector o u).Nonempty)]
    have hzero : ∑ u ∈ (hG.sphereFinset o n).filter
        (fun u ↦ ¬ (hG.boundarySector o u).Nonempty), ‖μ (hG.boundarySector o u)‖ = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hu).2]; simp
    rw [hzero, add_zero]
  have hdisj_sph : ∀ u₁ ∈ s₀, ∀ u₂ ∈ s₀, u₁ ≠ u₂ →
      Disjoint (hG.boundarySector o u₁) (hG.boundarySector o u₂) := fun u₁ hu₁ u₂ hu₂ huv ↦ by
    have h1 := (hG.mem_sphereFinset_iff).mp (Finset.mem_filter.mp hu₁).1
    have h2 := (hG.mem_sphereFinset_iff).mp (Finset.mem_filter.mp hu₂).1
    exact hG.disjoint_boundarySector_of_not_isAncestor (o := o)
      (fun ha ↦ by have := hG.vertexLength_lt_of_isAncestor_ne ha huv; omega)
      (fun ha ↦ by have := hG.vertexLength_lt_of_isAncestor_ne ha (Ne.symm huv); omega)
  have hinj : Set.InjOn (hG.boundarySector o) (s₀ : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    by_contra hne
    have hdisj := hdisj_sph u₁ hu₁ u₂ hu₂ hne
    rw [heq] at hdisj
    exact (Finset.mem_filter.mp hu₂).2.ne_empty (disjoint_self.mp hdisj)
  have hP_disj : ((s₀.image (hG.boundarySector o) : Finset (Set (hG.GeodesicRay o))) :
      Set (Set (hG.GeodesicRay o))).PairwiseDisjoint id := by
    rintro _ hp₁ _ hp₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
    exact hdisj_sph u₁ hu₁ u₂ hu₂ (fun h ↦ hne (congrArg _ h))
  have hle_var : ∑ u ∈ s₀, ‖μ (hG.boundarySector o u)‖ₑ ≤ μ.variation Set.univ := by
    rw [← Finset.sum_image (f := fun p ↦ ‖μ p‖ₑ) (fun u₁ hu₁ u₂ hu₂ h ↦ hinj hu₁ hu₂ h)]
    exact VectorMeasure.le_variation μ MeasurableSet.univ (fun _ _ ↦ Set.subset_univ _) hP_disj
  rw [hsum_eq, measureReal_def]
  have hreal := ENNReal.toReal_mono (measure_ne_top μ.variation Set.univ) hle_var
  rwa [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hreal

/-- Elementary pointwise bound on `poissonTransformMeasure` in terms of the supremum of the
kernel derivative and the total-variation norm `‖μ‖`. -/
theorem norm_poissonTransformMeasure_le (hG : G.IsTree) (q j : ℕ) (o x : V) (lam : ℂ)
    (μ : ComplexMeasureBanach (hG.GeodesicRay o)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ : hG.GeodesicRay o, ‖poissonKernelDeriv hG q j o x ξ lam‖ ≤ C) :
    ‖poissonTransformMeasure hG q j o lam μ.toMeasure x‖ ≤ C * ‖μ‖ := by
  classical
  rw [poissonTransformMeasure_eq_dist, poissonTransformDist_apply, distIntegral_def]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ u ∈ hG.sphereFinset o (G.vertexLength o x),
        ‖if h : (hG.boundarySector o u).Nonempty then
          poissonKernelDeriv hG q j o x h.some lam *
            (ofComplexMeasure hG o μ.toMeasure).val u else 0‖
        ≤ ∑ u ∈ hG.sphereFinset o (G.vertexLength o x),
            C * ‖μ.toMeasure (hG.boundarySector o u)‖ := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with h
          · rw [norm_mul, ofComplexMeasure_val]
            exact mul_le_mul_of_nonneg_right (hC h.some) (norm_nonneg _)
          · rw [norm_zero]; exact mul_nonneg hC0 (norm_nonneg _)
    _ = C * ∑ u ∈ hG.sphereFinset o (G.vertexLength o x),
          ‖μ.toMeasure (hG.boundarySector o u)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ‖μ‖ := by
          rw [ComplexMeasureBanach.norm_def]
          exact mul_le_mul_of_nonneg_left
            (sum_norm_boundarySector_le_variation hG o μ.toMeasure (G.vertexLength o x)) hC0

/-- Pointwise bound for each term of the generalized Poisson series under a Cauchy bound
`‖kernelDerivPow q j h lam‖ ≤ j! * R⁻¹ ^ j * M ^ |h|`. -/
theorem norm_poissonTransformMeasure_le_of_cauchyBound (hG : G.IsTree) (q j : ℕ) (o x : V)
    (lam : ℂ) {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hbound : ∀ h : ℤ, ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (μ : ComplexMeasureBanach (hG.GeodesicRay o)) :
    ‖poissonTransformMeasure hG q j o lam μ.toMeasure x‖ ≤
      factorialWeight R j * M ^ G.vertexLength o x * ‖μ‖ := by
  refine norm_poissonTransformMeasure_le hG q j o x lam μ
    (mul_nonneg (factorialWeight_pos hR j).le (pow_nonneg (by linarith) _)) fun ξ ↦ ?_
  rw [poissonKernelDeriv_def]
  refine (hbound (hG.horIndex o x ξ)).trans (mul_le_mul_of_nonneg_left ?_
    (factorialWeight_pos hR j).le)
  exact pow_le_pow_right₀ hM <| Int.ofNat_le.mp <| by
    simpa [Int.natCast_natAbs] using hG.abs_horIndex_le o x ξ

/-- Summability of the generalized Poisson series at every vertex `x` under a Cauchy derivative
bound. -/
theorem summable_poissonTransformMeasure (hG : G.IsTree) (q : ℕ) (o x : V) (lam : ℂ)
    {R M : ℝ} [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    Summable fun j : ℕ ↦ poissonTransformMeasure hG q j o lam (σ j).toMeasure x := by
  refine Summable.of_norm_bounded
    (g := fun j : ℕ ↦ M ^ G.vertexLength o x * (factorialWeight R j * ‖σ j‖))
    (σ.summable_factorialWeight.mul_left _) fun j ↦ ?_
  calc
    ‖poissonTransformMeasure hG q j o lam (σ j).toMeasure x‖
        ≤ factorialWeight R j * M ^ G.vertexLength o x * ‖σ j‖ :=
          norm_poissonTransformMeasure_le_of_cauchyBound hG q j o x lam Fact.out hM (hbound j) (σ j)
    _ = M ^ G.vertexLength o x * (factorialWeight R j * ‖σ j‖) := by ring

/-- Summability of the generalized Poisson series for every `0 < R < specDist q lam`. -/
theorem summable_poissonTransformMeasure_of_lt_specDist (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (o x : V) {lam : ℂ} {R : ℝ} [Fact (0 < R)] (hR : R < specDist q lam)
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    Summable fun j : ℕ ↦ poissonTransformMeasure hG q j o lam (σ j).toMeasure x := by
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq Fact.out hR
  exact summable_poissonTransformMeasure hG q o x lam hM
    (fun j h ↦ by simpa [factorialWeight_def] using hbound j h) σ

/-- Summability of the unscaled (`R = 1`) generalized Poisson series whenever
`1 ≤ specDist q lam`. -/
theorem summable_poissonTransformMeasure_one (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o x : V)
    {lam : ℂ} (hdist : 1 ≤ specDist q lam)
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1) :
    Summable fun j : ℕ ↦ poissonTransformMeasure hG q j o lam (σ j).toMeasure x := by
  have _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow_one hq hdist
  exact summable_poissonTransformMeasure hG q o x lam hM
    (fun j h ↦ by rw [factorialWeight_one]; exact hbound j h) σ

/-- Pointwise Poisson series evaluation $\Phi(\sigma)(x) =
\sum_{j=0}^\infty \mathbf{K}_\lambda^{(j)}(\sigma_j)(x)$ for a weighted sequence of complex
Borel boundary measures. -/
noncomputable def evalPoissonSeries (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) (x : V) : ℂ :=
  ∑' j : ℕ, poissonTransformMeasure hG q j o lam (σ j).toMeasure x

theorem evalPoissonSeries_def (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) (x : V) :
    evalPoissonSeries hG q o lam σ x =
      ∑' j : ℕ, poissonTransformMeasure hG q j o lam (σ j).toMeasure x := rfl

@[simp]
theorem evalPoissonSeries_zero (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) (R : ℝ) :
    evalPoissonSeries hG q o lam
        (0 : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) = 0 := by
  ext x; simp [evalPoissonSeries_def]

theorem evalPoissonSeries_add (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R M : ℝ}
    [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (σ τ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    evalPoissonSeries hG q o lam (σ + τ) =
      evalPoissonSeries hG q o lam σ + evalPoissonSeries hG q o lam τ := by
  ext x
  simp only [evalPoissonSeries_def, Pi.add_apply, WeightedSeqSpace.add_apply,
    ComplexMeasureBanach.toMeasure_add, map_add]
  exact (summable_poissonTransformMeasure hG q o x lam hM hbound σ).tsum_add
    (summable_poissonTransformMeasure hG q o x lam hM hbound τ)

theorem evalPoissonSeries_smul (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    (c : ℂ) (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    evalPoissonSeries hG q o lam (c • σ) = c • evalPoissonSeries hG q o lam σ := by
  ext x
  simp only [evalPoissonSeries_def, Pi.smul_apply, smul_eq_mul, WeightedSeqSpace.smul_apply,
    ComplexMeasureBanach.toMeasure_smul, map_smul, tsum_mul_left]

/-- On finitely supported sequences, `evalPoissonSeries` reduces to the finite Poisson transform
sum. -/
theorem evalPoissonSeries_of_isFinitelySupported (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ)
    {R : ℝ} (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) {m : ℕ}
    (hm : ∀ j ≥ m, σ j = 0) :
    evalPoissonSeries hG q o lam σ =
      ∑ j ∈ Finset.range m, poissonTransformMeasure hG q j o lam (σ j).toMeasure := by
  ext x
  rw [evalPoissonSeries_def, Finset.sum_apply]
  exact tsum_eq_sum fun j hj ↦ by simp [hm j (not_lt.mp (Finset.mem_range.not.mp hj))]

/-- Every finitely supported sequence maps under `evalPoissonSeries` into
`polyharmonicSubmodule G q lam` (for `λ ∉ l2Spectrum q`). -/
theorem evalPoissonSeries_mem_polyharmonicSubmodule_of_isFinitelySupported (hG : G.IsTree)
    {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {R : ℝ}
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R)
    (hsupp : σ.isFinitelySupported) :
    evalPoissonSeries hG q o lam σ ∈ polyharmonicSubmodule G q lam := by
  obtain ⟨m, hm⟩ := hsupp
  rw [evalPoissonSeries_of_isFinitelySupported hG q o lam σ hm, mem_polyharmonicSubmodule_iff]
  refine ⟨m, (isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam m _).mpr ?_⟩
  refine ⟨fun j ↦ ofComplexMeasure hG o (σ j.1).toMeasure, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦
    poissonTransformMeasure_eq_dist hG q j.1 o lam (σ j.1).toMeasure

/-- Pointwise norm bound `‖Φ(σ)(x)‖ ≤ M ^ |x| * ‖σ‖` from uniform Cauchy estimates on kernel
derivatives. -/
theorem norm_evalPoissonSeries_le (hG : G.IsTree) (q : ℕ) (o x : V) (lam : ℂ) {R M : ℝ}
    [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    ‖evalPoissonSeries hG q o lam σ x‖ ≤ M ^ G.vertexLength o x * ‖σ‖ := by
  rw [evalPoissonSeries_def, WeightedSeqSpace.norm_def, ← tsum_mul_left]
  have hsum := (summable_poissonTransformMeasure hG q o x lam hM hbound σ).norm
  refine (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum (fun j ↦ ?_) hsum (σ.summable_factorialWeight.mul_left _))
  calc
    ‖poissonTransformMeasure hG q j o lam (σ j).toMeasure x‖
        ≤ factorialWeight R j * M ^ G.vertexLength o x * ‖σ j‖ :=
          norm_poissonTransformMeasure_le_of_cauchyBound hG q j o x lam Fact.out hM (hbound j) (σ j)
    _ = M ^ G.vertexLength o x * (factorialWeight R j * ‖σ j‖) := by ring

/-- Pointwise evaluation `σ ↦ Φ(σ)(x)` is continuous at every vertex `x`. -/
theorem continuous_evalPoissonSeries_at (hG : G.IsTree) (q : ℕ) (o x : V) (lam : ℂ) {R M : ℝ}
    [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs) :
    Continuous (fun σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R ↦
      evalPoissonSeries hG q o lam σ x) := by
  let L : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R →ₗ[ℂ] ℂ :=
    { toFun := fun σ ↦ evalPoissonSeries hG q o lam σ x
      map_add' := fun σ τ ↦ by rw [evalPoissonSeries_add hG q o lam hM hbound, Pi.add_apply]
      map_smul' := fun c σ ↦ by
        rw [evalPoissonSeries_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul] }
  exact (L.mkContinuous (M ^ G.vertexLength o x) fun σ ↦
    norm_evalPoissonSeries_le hG q o x lam hM hbound σ).continuous

/-- Norm convergence implies pointwise convergence in the rescaled regime `0 < R < specDist q lam`:
every Cauchy sequence in `WeightedSeqSpace ... R` converges in norm and pointwise at every vertex
`x : V`. -/
theorem cauchySeq_evalPoissonSeries_of_lt_specDist (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (o : V) {lam : ℂ} {R : ℝ} [Fact (0 < R)] (hR : R < specDist q lam)
    {f : ℕ → WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R}
    (hf : CauchySeq f) :
    ∃ g : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R,
      Filter.Tendsto f Filter.atTop (𝓝 g) ∧
      ∀ x : V, Filter.Tendsto (fun n ↦ evalPoissonSeries hG q o lam (f n) x)
        Filter.atTop (𝓝 (evalPoissonSeries hG q o lam g x)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq Fact.out hR
  have hcont : ∀ x : V, Continuous (fun σ ↦ evalPoissonSeries hG q o lam σ x) := fun x ↦
    continuous_evalPoissonSeries_at hG q o x lam hM
      (fun j h ↦ by simpa [factorialWeight_def] using hbound j h)
  exact ⟨g, hg, fun x ↦ ((hcont x).tendsto g).comp hg⟩

/-- Norm convergence implies pointwise convergence in the unscaled regime `R = 1` whenever
`1 ≤ specDist q lam`. -/
theorem cauchySeq_evalPoissonSeries_one (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V)
    {lam : ℂ} (hdist : 1 ≤ specDist q lam)
    {f : ℕ → WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1}
    (hf : CauchySeq f) :
    ∃ g : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1,
      Filter.Tendsto f Filter.atTop (𝓝 g) ∧
      ∀ x : V, Filter.Tendsto (fun n ↦ evalPoissonSeries hG q o lam (f n) x)
        Filter.atTop (𝓝 (evalPoissonSeries hG q o lam g x)) := by
  have _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow_one hq hdist
  have hcont : ∀ x : V, Continuous (fun σ ↦ evalPoissonSeries hG q o lam σ x) := fun x ↦
    continuous_evalPoissonSeries_at hG q o x lam hM
      (fun j h ↦ by rw [factorialWeight_one]; exact hbound j h)
  exact ⟨g, hg, fun x ↦ ((hcont x).tendsto g).comp hg⟩

/-- Exact intertwining `(P - λ I) Φ(σ) = Φ(S σ)` under a Cauchy derivative bound. -/
theorem transitionSub_evalPoissonSeries (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    {R M : ℝ} [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (evalPoissonSeries hG q o lam σ) =
      evalPoissonSeries hG q o lam
        (weightedShift (ComplexMeasureBanach (hG.GeodesicRay o)) R σ) := by
  ext x
  have hsum : ∀ y : V,
      Summable fun j : ℕ ↦ poissonTransformMeasure hG q j o lam (σ j).toMeasure y :=
    fun y ↦ summable_poissonTransformMeasure hG q o y lam hM hbound σ
  have hsum_nb : Summable fun j : ℕ ↦
      ∑ w ∈ G.neighborFinset x, poissonTransformMeasure hG q j o lam (σ j).toMeasure w :=
    summable_sum fun w _ ↦ hsum w
  have hsum_step : Summable fun j : ℕ ↦
      ((q + 1 : ℂ)⁻¹ *
          ∑ w ∈ G.neighborFinset x, poissonTransformMeasure hG q j o lam (σ j).toMeasure w -
        lam * poissonTransformMeasure hG q j o lam (σ j).toMeasure x) :=
    (hsum_nb.mul_left _).sub ((hsum x).mul_left _)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, isotropicTransition_apply, evalPoissonSeries_def]
  rw [← Summable.tsum_finsetSum (fun w _ ↦ hsum w), ← tsum_mul_left, ← tsum_mul_left,
    ← (hsum_nb.mul_left _).tsum_sub ((hsum x).mul_left _), hsum_step.tsum_eq_zero_add]
  have h0 :
      (q + 1 : ℂ)⁻¹ *
          (∑ w ∈ G.neighborFinset x, poissonTransformMeasure hG q 0 o lam (σ 0).toMeasure w) -
        lam * poissonTransformMeasure hG q 0 o lam (σ 0).toMeasure x = 0 := by
    have h := congrFun (transitionSub_poissonTransformDist_zero hG hq hreg o lam
      (ofComplexMeasure hG o (σ 0).toMeasure)) x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, isotropicTransition_apply, Pi.zero_apply] at h
    simpa only [poissonTransformMeasure_eq_dist] using h
  rw [h0, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hstep := congrFun (transitionSub_poissonTransformDist hG hq hreg k o hlam
    (ofComplexMeasure hG o (σ (k + 1)).toMeasure)) x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, isotropicTransition_apply] at hstep
  have hrhs : (k + 1 : ℂ) *
      poissonTransformDist hG q k o lam (ofComplexMeasure hG o (σ (k + 1)).toMeasure) x =
      poissonTransformDist hG q k o lam
        (ofComplexMeasure hG o
          ((weightedShift (ComplexMeasureBanach (hG.GeodesicRay o)) R σ k).toMeasure)) x := by
    rw [weightedShift_apply_coord, ComplexMeasureBanach.toMeasure_smul, ← ofComplexMeasureLM_apply,
      ← ofComplexMeasureLM_apply, show (((k + 1 : ℕ) : ℂ)) = (k + 1 : ℂ) by push_cast; rfl,
      map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [poissonTransformMeasure_eq_dist]
  exact hstep.trans hrhs

/-- Iterated intertwining `(P - λ I)^k Φ(σ) = Φ(S^k σ)` under a Cauchy derivative bound. -/
theorem transitionSub_pow_evalPoissonSeries (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    {R M : ℝ} [Fact (0 < R)] (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs)
    (k : ℕ) (σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R) :
    ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ k)
        (evalPoissonSeries hG q o lam σ) =
      evalPoissonSeries hG q o lam
        ((weightedShift (ComplexMeasureBanach (hG.GeodesicRay o)) R ^ k) σ) := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih σ,
      transitionSub_evalPoissonSeries hG hq hreg o hlam hM hbound]
    congr 1
    rw [Dynamics.clm_pow_apply_eq_iterate, Dynamics.clm_pow_apply_eq_iterate,
      Function.iterate_succ_apply']

end PoissonSeries

/-! ### Failure of Unscaled Norm Convergence Implying Pointwise Convergence -/

section UnscaledDivergence

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma poissonTransformMeasure_dirac_step_one (hG : G.IsTree) (q j : ℕ) (o : V)
    (lam : ℂ) (ξ₀ : hG.GeodesicRay o) (c : ℂ) :
    poissonTransformMeasure hG q j o lam (diracMeasure ξ₀ c).toMeasure (ξ₀ 1) =
      c * kernelDerivPow q j 1 lam := by
  classical
  have hlen : G.vertexLength o (ξ₀ 1) = 1 := ξ₀.vertexLength_apply 1
  rw [poissonTransformMeasure_eq_dist, poissonTransformDist_apply, distIntegral_def, hlen]
  have hx₀_mem : ξ₀ 1 ∈ hG.sphereFinset o 1 := (hG.mem_sphereFinset_iff).mpr hlen
  have hξ₀_mem : ξ₀ ∈ hG.boundarySector o (ξ₀ 1) := by rw [hG.mem_boundarySector_iff, hlen]
  rw [Finset.sum_eq_single (ξ₀ 1)]
  · have hne : (hG.boundarySector o (ξ₀ 1)).Nonempty := ⟨ξ₀, hξ₀_mem⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), poissonKernelDeriv_def,
      hG.horIndex_of_mem_boundarySector hne.some_mem, hlen, Nat.cast_one,
      ofComplexMeasure_val, toMeasure_diracMeasure,
      VectorMeasure.dirac_apply_of_mem (hG.measurableSet_boundarySector o (ξ₀ 1)) hξ₀_mem,
      mul_comm]
  · intro u hu hne
    have hu_len : G.vertexLength o u = 1 := (hG.mem_sphereFinset_iff).mp hu
    have hnot : ξ₀ ∉ hG.boundarySector o u := fun hm ↦
      hne ((hG.mem_boundarySector_iff.mp hm).symm.trans (by rw [hu_len]))
    split_ifs with h
    · rw [ofComplexMeasure_val, toMeasure_diracMeasure, VectorMeasure.dirac_apply_of_notMem hnot,
        mul_zero]
    · rfl
  · exact fun hnot ↦ (hnot hx₀_mem).elim

/-- Counterexample to unscaled (`R = 1`) pointwise convergence: for any `2 ≤ q` and
`λ ∉ l2Spectrum q` with `branchDist q lam < 1`, there exists a Cauchy sequence of `λ`-polyharmonic
functions in the unscaled factorial norm (`R = 1`) with no pointwise limit. -/
theorem exists_cauchySeq_polyharmonic_no_pointwise_limit (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (hbranch : branchDist q lam < 1) :
    ∃ (x₀ : V) (σ : ℕ → WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1),
      (∀ N : ℕ, (σ N).isFinitelySupported) ∧
      (∀ N : ℕ, evalPoissonSeries hG q o lam (σ N) ∈ polyharmonicSubmodule G q lam) ∧
      CauchySeq σ ∧
      ∀ L : ℂ, ¬ Filter.Tendsto (fun N : ℕ ↦ evalPoissonSeries hG q o lam (σ N) x₀)
        Filter.atTop (𝓝 L) := by
  have _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let ξ₀ : hG.GeodesicRay o :=
    hG.cantorHomeomorph hreg o (⟨0, Nat.succ_pos q⟩, fun _ ↦ ⟨0, by omega⟩)
  let r₀ : ℝ := (1 + branchDist q lam) / 2
  have hr₀_pos : 0 < r₀ := by have := branchDist_nonneg q lam; dsimp only [r₀]; linarith
  have hr₀_lt_one : r₀ < 1 := by dsimp only [r₀]; linarith
  have hbranch_lt_r₀ : branchDist q lam < r₀ := by dsimp only [r₀]; linarith
  let σ₀ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1 :=
    ⟨fun j ↦ diracMeasure ξ₀ ((r₀ : ℂ) ^ j / (j.factorial : ℂ)), by
      have heq : (fun j : ℕ ↦ |factorialWeight 1 j| *
          ‖diracMeasure ξ₀ ((r₀ : ℂ) ^ j / (j.factorial : ℂ))‖) = fun j : ℕ ↦ r₀ ^ j := by
        ext j
        rw [factorialWeight_one, abs_of_nonneg (Nat.cast_nonneg _), norm_diracMeasure, norm_div,
          norm_pow, Complex.norm_of_nonneg hr₀_pos.le, Complex.norm_natCast,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne')]
      rw [heq]
      exact summable_geometric_of_lt_one hr₀_pos.le hr₀_lt_one⟩
  refine ⟨ξ₀ 1, fun N ↦ σ₀.trunc N, fun N ↦ σ₀.isFinitelySupported_trunc N,
    fun N ↦ evalPoissonSeries_mem_polyharmonicSubmodule_of_isFinitelySupported hG hq hreg o hlam
      (σ₀.trunc N) (σ₀.isFinitelySupported_trunc N),
    σ₀.tendsto_trunc.cauchySeq, fun L htend ↦ ?_⟩
  have heval : ∀ N : ℕ, evalPoissonSeries hG q o lam (σ₀.trunc N) (ξ₀ 1) =
      ∑ j ∈ Finset.range N, ((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 lam := by
    intro N
    rw [evalPoissonSeries_of_isFinitelySupported hG q o lam (σ₀.trunc N) (m := N)
      (fun j hj ↦ by simp [show ¬ j < N by omega]), Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [WeightedSeqSpace.trunc_apply]
    split_ifs with h
    · exact poissonTransformMeasure_dirac_step_one hG q j o lam ξ₀ _
    · exact (h (Finset.mem_range.mp hj)).elim
  simp_rw [heval] at htend
  exact not_tendsto_partialSums_kernelDerivPow_of_branchDist_lt hq hlam hbranch_lt_r₀ L htend

/-- Concrete divergence witness at `λ = 1`: for every `2 ≤ q`, there is a Cauchy sequence of
`1`-polyharmonic functions in the unscaled norm (`R = 1`) with no pointwise limit. -/
theorem exists_cauchySeq_polyharmonic_no_pointwise_limit_at_one (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    ∃ (x₀ : V) (σ : ℕ → WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) 1),
      (∀ N : ℕ, (σ N).isFinitelySupported) ∧
      (∀ N : ℕ, evalPoissonSeries hG q o 1 (σ N) ∈ polyharmonicSubmodule G q 1) ∧
      CauchySeq σ ∧
      ∀ L : ℂ, ¬ Filter.Tendsto (fun N : ℕ ↦ evalPoissonSeries hG q o 1 (σ N) x₀)
        Filter.atTop (𝓝 L) :=
  exists_cauchySeq_polyharmonic_no_pointwise_limit hG hq hreg o (one_notMem_l2Spectrum hq)
    (branchDist_one_lt_one hq)

end UnscaledDivergence

/-! ### Injectivity of Poisson Series Evaluation for `0 < R < specDist q lam` -/

section Injectivity

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma boundarySector_nonempty_of_reg (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o u : V) : (hG.boundarySector o u).Nonempty := by
  have hnt : G.HasNoTerminalVertices := fun v ⟨w, _, huniq⟩ ↦ by
    have hcard : G.degree v ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr
        (huniq z ((SimpleGraph.mem_neighborFinset G v z).mp hz))).trans (by simp)
    rw [hreg v] at hcard; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg o]; omega)
  have _ : Nontrivial V := ⟨⟨o, w, ((SimpleGraph.mem_neighborFinset G o w).mp hw).ne⟩⟩
  exact hG.boundarySector_nonempty_of_hasNoTerminalVertices o hnt u

private lemma distIntegral_succ_eq_of_const (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) {o : V} (σ : TreeDistribution hG o) (n : ℕ)
    {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    distIntegral σ (n + 1) g = distIntegral σ n g := by
  classical
  have hdisj : Set.PairwiseDisjoint (hG.sphereFinset o n : Set V) (hG.childrenFinset o) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <|
      ((IsTree.mem_childrenFinset_iff hG).mp hv₁).unique_parent
        ((IsTree.mem_childrenFinset_iff hG).mp hv₂)
  have hsphere : hG.sphereFinset o (n + 1) =
      (hG.sphereFinset o n).disjiUnion (hG.childrenFinset o) hdisj := by
    ext v
    simp only [IsTree.mem_sphereFinset_iff, Finset.mem_disjiUnion, IsTree.mem_childrenFinset_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hu, hcu⟩ ↦ by rw [hcu.vertexLength_eq, hu]⟩
    have hvne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv; omega
    have := hG.vertexLength_treeParent_add_one hvne
    exact ⟨hG.treeParent o v, by omega, hG.isChild_treeParent hvne⟩
  rw [distIntegral_def, hsphere, Finset.sum_disjiUnion, distIntegral_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hne_u := boundarySector_nonempty_of_reg hG hq hreg o u
  rw [dite_eq_left_of_eq_true (eq_true hne_u)]
  have hsum_ch :
      (∑ v ∈ hG.childrenFinset o u,
        if h : (hG.boundarySector o v).Nonempty then g h.some * σ.val v else 0) =
      ∑ v ∈ hG.childrenFinset o u, g hne_u.some * σ.val v :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hne_v := boundarySector_nonempty_of_reg hG hq hreg o v
      have hanc := ((IsTree.mem_childrenFinset_iff hG).mp hv).isAncestor
      rw [dite_eq_left_of_eq_true (eq_true hne_v),
        hg u hu hne_v.some (hG.boundarySector_subset_of_isAncestor hanc hne_v.some_mem)
          hne_u.some hne_u.some_mem]
  rw [hsum_ch, ← Finset.mul_sum, σ.add_children u]

theorem notMem_l2Spectrum_of_lt_specDist {q : ℕ} {lam : ℂ} {R : ℝ}
    (hR0 : 0 < R) (hR : R < specDist q lam) : lam ∉ l2Spectrum q := fun hmem ↦ by
  have h0 : specDist q lam = 0 := by rw [specDist_def, Metric.infDist_zero_of_mem hmem]
  linarith

private noncomputable def jumpPoly (q n : ℕ) (w : ℂ) : ℂ :=
  outerRoot q w ^ ((n + 1 : ℕ) : ℤ) - outerRoot q w ^ (((n + 1 : ℕ) : ℤ) - 2)

private lemma analyticAt_jumpPoly {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {w : ℂ}
    (hw : w ∉ l2Spectrum q) : AnalyticAt ℂ (jumpPoly q n) w :=
  (analyticAt_outerRoot_zpow hq hw _).sub (analyticAt_outerRoot_zpow hq hw _)

private lemma jumpPoly_ne_zero {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {w : ℂ}
    (hw : w ∉ l2Spectrum q) : jumpPoly q n w ≠ 0 := by
  have hζ0 : outerRoot q w ≠ 0 := outerRoot_ne_zero hq w
  have hfac : jumpPoly q n w =
      outerRoot q w ^ (((n + 1 : ℕ) : ℤ) - 2) * (outerRoot q w ^ 2 - 1) := by
    dsimp only [jumpPoly]
    have h2 : outerRoot q w ^ (2 : ℤ) = outerRoot q w ^ 2 := rfl
    conv_lhs =>
      lhs
      rw [show ((n + 1 : ℕ) : ℤ) = (((n + 1 : ℕ) : ℤ) - 2) + (2 : ℤ) by ring,
        zpow_add₀ hζ0, h2]
    ring
  rw [hfac]
  exact mul_ne_zero (zpow_ne_zero _ hζ0) (sub_ne_zero.mpr (outerRoot_sq_ne_one hq hw))

omit [G.LocallyFinite] in
private lemma poissonKernelDeriv_jump_decomp (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V)
    {u : V} (hu : u ≠ o) (n : ℕ) (hn : G.vertexLength o u = n + 1) (j : ℕ)
    (ξ : hG.GeodesicRay o) [Decidable (ξ ∈ hG.boundarySector o u)]
    {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    poissonKernelDeriv hG q j o u ξ lam =
      kernelDerivPow q j (hG.horIndex o (hG.treeParent o u) ξ - 1) lam +
        if ξ ∈ hG.boundarySector o u then iteratedDeriv j (jumpPoly q n) lam else 0 := by
  have hev : (fun w ↦ outerRoot q w ^ hG.horIndex o u ξ) =ᶠ[𝓝 lam]
      (fun w ↦ outerRoot q w ^ (hG.horIndex o (hG.treeParent o u) ξ - 1) +
        if ξ ∈ hG.boundarySector o u then jumpPoly q n w else 0) := by
    filter_upwards [(isOpen_compl_l2Spectrum q).mem_nhds hlam] with w hw
    have hζ0 : outerRoot q w ≠ 0 := outerRoot_ne_zero hq w
    have hjump := poissonKernel_sub_inv_mul_treeParent hG hq o hu ξ w
    simp only [poissonKernel_def] at hjump
    have hinv : (outerRoot q w)⁻¹ * outerRoot q w ^ hG.horIndex o (hG.treeParent o u) ξ =
        outerRoot q w ^ (hG.horIndex o (hG.treeParent o u) ξ - 1) := by
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add₀ hζ0, zpow_neg_one]
    rw [hinv, hn] at hjump
    exact eq_add_of_sub_eq' hjump
  have h1 : ContDiffAt ℂ j (fun w ↦ outerRoot q w ^ (hG.horIndex o (hG.treeParent o u) ξ - 1))
      lam := (analyticAt_outerRoot_zpow hq hlam _).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ j (fun w ↦ if ξ ∈ hG.boundarySector o u then jumpPoly q n w else 0)
      lam := by
    by_cases hmem : ξ ∈ hG.boundarySector o u
    · simpa [hmem] using (analyticAt_jumpPoly hq n hlam).contDiffAt.of_le le_top
    · simpa [hmem] using (contDiffAt_const (c := (0 : ℂ)))
  rw [poissonKernelDeriv_def, kernelDerivPow_def, hev.iteratedDeriv_eq j,
    iteratedDeriv_fun_add h1 h2, ← kernelDerivPow_def]
  congr 1
  by_cases hmem : ξ ∈ hG.boundarySector o u <;> simp [hmem]

private lemma poissonTransformMeasure_eq_iteratedDeriv_of_sphere_zero (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {u : V} (hu : u ≠ o) (n : ℕ) (hn : G.vertexLength o u = n + 1)
    (j : ℕ) (μ : ComplexMeasureBanach (hG.GeodesicRay o))
    (hzero : ∀ v ∈ hG.sphereFinset o n, μ.toMeasure (hG.boundarySector o v) = 0) :
    poissonTransformMeasure hG q j o lam μ.toMeasure u =
      iteratedDeriv j (jumpPoly q n) lam * μ.toMeasure (hG.boundarySector o u) := by
  classical
  let σ : TreeDistribution hG o := ofComplexMeasure hG o μ.toMeasure
  have hpar_len : G.vertexLength o (hG.treeParent o u) = n := by
    have := hG.vertexLength_treeParent_add_one hu; omega
  let g₁ : hG.GeodesicRay o → ℂ :=
    fun ξ ↦ kernelDerivPow q j (hG.horIndex o (hG.treeParent o u) ξ - 1) lam
  let g₂ : hG.GeodesicRay o → ℂ :=
    fun ξ ↦ if ξ ∈ hG.boundarySector o u then iteratedDeriv j (jumpPoly q n) lam else 0
  have hg₁_const : ∀ v ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o v, ∀ ξ₂ ∈ hG.boundarySector o v, g₁ ξ₁ = g₁ ξ₂ := by
    intro v hv ξ₁ h₁ ξ₂ h₂
    have hv_len : G.vertexLength o v = n := (hG.mem_sphereFinset_iff).mp hv
    have hhor := hG.horIndex_eq_of_eq_on_le o (hG.treeParent o u) fun k hk ↦
      ξ₁.eq_of_apply_eq ξ₂ (hk.trans (by omega))
        ((hG.mem_boundarySector_iff.mp h₁).trans (hG.mem_boundarySector_iff.mp h₂).symm)
    simp [g₁, hhor]
  have hdist₁ : distIntegral σ (n + 1) g₁ = 0 := by
    rw [distIntegral_succ_eq_of_const hG hq hreg σ n hg₁_const, distIntegral_def]
    exact Finset.sum_eq_zero fun v hv ↦ by split_ifs <;> simp [σ, hzero v hv]
  have hdist₂ : distIntegral σ (n + 1) g₂ =
      iteratedDeriv j (jumpPoly q n) lam * μ.toMeasure (hG.boundarySector o u) := by
    rw [distIntegral_def, Finset.sum_eq_single u]
    · have hne := boundarySector_nonempty_of_reg hG hq hreg o u
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      simp only [g₂, hne.some_mem, ↓reduceIte, σ, ofComplexMeasure_val]
    · intro v hv hvu
      have hv_len : G.vertexLength o v = n + 1 := (hG.mem_sphereFinset_iff).mp hv
      have hdisj := hG.disjoint_boundarySector_of_not_isAncestor (o := o)
        (fun ha ↦ by have := hG.vertexLength_lt_of_isAncestor_ne ha (Ne.symm hvu); omega)
        (fun ha ↦ by have := hG.vertexLength_lt_of_isAncestor_ne ha hvu; omega)
      split_ifs with h
      · have hnot : h.some ∉ hG.boundarySector o u := Set.disjoint_right.mp hdisj h.some_mem
        simp only [g₂, hnot, ↓reduceIte, zero_mul]
      · rfl
    · exact fun hnot ↦ (hnot ((hG.mem_sphereFinset_iff).mpr hn)).elim
  rw [poissonTransformMeasure_eq_dist, poissonTransformDist_apply, hn]
  have heq_sum : distIntegral σ (n + 1) (fun ξ ↦ poissonKernelDeriv hG q j o u ξ lam) =
      distIntegral σ (n + 1) g₁ + distIntegral σ (n + 1) g₂ := by
    rw [distIntegral_def, distIntegral_def, distIntegral_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rw [poissonKernelDeriv_jump_decomp hG hq o hu n hn j h.some hlam]
      change (g₁ h.some + g₂ h.some) * σ.val v = g₁ h.some * σ.val v + g₂ h.some * σ.val v
      ring
    · simp
  rw [heq_sum, hdist₁, zero_add, hdist₂]

private lemma cauchy_taylor_bound {f : ℂ → ℂ} {R' r₁ : ℝ} {lamC : ℂ} (hr₁_pos : 0 < r₁)
    (hr₁_lt : r₁ < R') (hf : DifferentiableOn ℂ f (Metric.ball lamC R')) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ‖iteratedDeriv j f lamC / (j.factorial : ℂ)‖ ≤ M * r₁⁻¹ ^ j := by
  have hclosed_sub : Metric.closedBall lamC r₁ ⊆ Metric.ball lamC R' :=
    Metric.closedBall_subset_ball hr₁_lt
  obtain ⟨M, hM⟩ := (isCompact_sphere lamC r₁).exists_bound_of_continuousOn
    (hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans hclosed_sub))
  refine ⟨max M 0, le_max_right M 0, fun j ↦ ?_⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := max M 0) j
    hr₁_pos ((hf.mono (Metric.closure_ball_subset_closedBall.trans hclosed_sub)).diffContOnCl)
    fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  calc ‖iteratedDeriv j f lamC‖ ≤ (j.factorial : ℝ) * max M 0 / r₁ ^ j := hcauchy
    _ = max M 0 * r₁⁻¹ ^ j * (j.factorial : ℝ) := by rw [inv_pow, div_eq_mul_inv]; ring

private lemma analytic_recip_vanish_lemma {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {lam : ℂ} {R : ℝ}
    (hR0 : 0 < R) (hR : R < specDist q lam) {b : ℕ → ℂ}
    (hb_sum : Summable fun m : ℕ ↦ ‖b m‖ * R⁻¹ ^ m)
    (hvan : ∀ k : ℕ,
      ∑' j : ℕ, (iteratedDeriv j (jumpPoly q n) lam / (j.factorial : ℂ)) * b (j + k) = 0) :
    ∀ m : ℕ, b m = 0 := by
  have hlam : lam ∉ l2Spectrum q := notMem_l2Spectrum_of_lt_specDist hR0 hR
  let R' : ℝ := (R + specDist q lam) / 2
  let r₁ : ℝ := (R + R') / 2
  have hr₁_gt : R < r₁ := by dsimp only [r₁, R']; linarith
  have hr₁_pos : 0 < r₁ := hR0.trans hr₁_gt
  have hr₁_lt : r₁ < R' := by dsimp only [r₁, R']; linarith
  have hR'_lt : R' < specDist q lam := by dsimp only [R']; linarith
  have hball_sub : Metric.ball lam R' ⊆ (l2Spectrum q)ᶜ := fun w hw hmem ↦ by
    have hle : specDist q lam ≤ dist lam w := Metric.infDist_le_dist_of_mem hmem
    linarith [show dist lam w < R' by simpa [dist_comm w lam] using Metric.mem_ball.mp hw]
  let g : ℂ → ℂ := fun w ↦ (jumpPoly q n w)⁻¹
  have hh_diff : DifferentiableOn ℂ (jumpPoly q n) (Metric.ball lam R') := fun w hw ↦
    (analyticAt_jumpPoly hq n (hball_sub hw)).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g (Metric.ball lam R') :=
    hh_diff.inv fun w hw ↦ jumpPoly_ne_zero hq n (hball_sub hw)
  obtain ⟨Mh, _, hc_bound⟩ := cauchy_taylor_bound hr₁_pos hr₁_lt hh_diff
  obtain ⟨Mg, _, hd_bound⟩ := cauchy_taylor_bound hr₁_pos hr₁_lt hg_diff
  let c : ℕ → ℂ := fun j ↦ iteratedDeriv j (jumpPoly q n) lam / (j.factorial : ℂ)
  let d : ℕ → ℂ := fun l ↦ iteratedDeriv l g lam / (l.factorial : ℂ)
  have hRr₁ : R * r₁⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hr₁_pos]; exact hr₁_gt
  have hc_sum : Summable fun j : ℕ ↦ ‖c j‖ * R ^ j :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      calc ‖c j‖ * R ^ j ≤ (Mh * r₁⁻¹ ^ j) * R ^ j :=
            mul_le_mul_of_nonneg_right (hc_bound j) (pow_nonneg hR0.le _)
        _ = Mh * (R * r₁⁻¹) ^ j := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hRr₁).mul_left Mh)
  have hd_sum : Summable fun l : ℕ ↦ ‖d l‖ * R ^ l :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ by
      calc ‖d l‖ * R ^ l ≤ (Mg * r₁⁻¹ ^ l) * R ^ l :=
            mul_le_mul_of_nonneg_right (hd_bound l) (pow_nonneg hR0.le _)
        _ = Mg * (R * r₁⁻¹) ^ l := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hRr₁).mul_left Mg)
  have hcauchy_id : ∀ r : ℕ,
      ∑ l ∈ Finset.range (r + 1), d l * c (r - l) = if r = 0 then 1 else 0 := fun r ↦ by
    have hev : (fun w ↦ g w * jumpPoly q n w) =ᶠ[𝓝 lam] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds lam (hR0.trans (hr₁_gt.trans hr₁_lt))] with w hw
      exact inv_mul_cancel₀ (jumpPoly_ne_zero hq n (hball_sub hw))
    have hmul_iter := hev.iteratedDeriv_eq r
    have hg_an : AnalyticAt ℂ g lam :=
      (analyticAt_jumpPoly hq n hlam).inv (jumpPoly_ne_zero hq n hlam)
    rw [iteratedDeriv_fun_mul (hg_an.contDiffAt.of_le le_top)
      ((analyticAt_jumpPoly hq n hlam).contDiffAt.of_le le_top)] at hmul_iter
    have hr1 : iteratedDeriv r (fun _ : ℂ ↦ (1 : ℂ)) lam = if r = 0 then 1 else 0 := by
      cases r <;> simp [iteratedDeriv_const]
    rw [hr1] at hmul_iter
    have hr_fac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
    calc
      ∑ l ∈ Finset.range (r + 1), d l * c (r - l)
          = (r.factorial : ℂ)⁻¹ *
              ∑ l ∈ Finset.range (r + 1),
                (r.choose l : ℂ) * iteratedDeriv l g lam *
                  iteratedDeriv (r - l) (jumpPoly q n) lam := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hle : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            have hch : ((r.choose l * l.factorial * (r - l).factorial : ℕ) : ℂ) =
                (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
            have hl_fac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos l).ne'
            have hrl_fac : ((r - l).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_pos (r - l)).ne'
            dsimp only [d, c]
            field_simp [hr_fac, hl_fac, hrl_fac]
            push_cast at hch
            linear_combination
              iteratedDeriv l g lam * iteratedDeriv (r - l) (jumpPoly q n) lam * hch.symm
      _ = (r.factorial : ℂ)⁻¹ * (if r = 0 then 1 else 0) := by rw [hmul_iter]
      _ = if r = 0 then 1 else 0 := by cases r <;> simp
  let B : ℝ := ∑' p : ℕ, ‖b p‖ * R⁻¹ ^ p
  have hb_le : ∀ p : ℕ, ‖b p‖ * R⁻¹ ^ p ≤ B := fun p ↦ hb_sum.le_tsum p fun _ _ ↦ by positivity
  intro m
  let F : ℕ × ℕ → ℂ := fun p ↦ d p.1 * c p.2 * b (m + p.1 + p.2)
  have hF_sum : Summable F := by
    have hprod := hd_sum.mul_of_nonneg hc_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
        (B * R ^ m) * ((‖d p.1‖ * R ^ p.1) * (‖c p.2‖ * R ^ p.2)))
      (hprod.mul_left _) fun p ↦ ?_
    have hbp : ‖b (m + p.1 + p.2)‖ ≤ B * R ^ (m + p.1 + p.2) := by
      calc ‖b (m + p.1 + p.2)‖ =
            (‖b (m + p.1 + p.2)‖ * R⁻¹ ^ (m + p.1 + p.2)) * R ^ (m + p.1 + p.2) := by
              rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, mul_one]
        _ ≤ B * R ^ (m + p.1 + p.2) := mul_le_mul_of_nonneg_right (hb_le _) (pow_nonneg hR0.le _)
    calc ‖F p‖ = ‖d p.1‖ * ‖c p.2‖ * ‖b (m + p.1 + p.2)‖ := by simp only [F, norm_mul]
      _ ≤ ‖d p.1‖ * ‖c p.2‖ * (B * R ^ (m + p.1 + p.2)) :=
        mul_le_mul_of_nonneg_left hbp (by positivity)
      _ = (B * R ^ m) * ((‖d p.1‖ * R ^ p.1) * (‖c p.2‖ * R ^ p.2)) := by
        rw [pow_add, pow_add]; ring
  have htsum_row : ∑' p : ℕ × ℕ, F p = 0 := by
    rw [hF_sum.tsum_prod]
    exact (tsum_congr fun l ↦ by
      have hinner : ∑' j : ℕ, F (l, j) = d l * ∑' j : ℕ, c j * b (j + (m + l)) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun j ↦ by
          dsimp only [F]; rw [show m + l + j = j + (m + l) by omega]; ring
      rw [hinner, hvan (m + l), mul_zero]).trans tsum_zero
  have htsum_diag : ∑' p : ℕ × ℕ, F p = b m := by
    have hsig : Summable (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).mpr hF_sum
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
    change ∑' (p : (b : ℕ) × ↥(Finset.antidiagonal b)),
      (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) p = b m
    rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    have hterm : ∀ r : ℕ,
        (∑' x : Finset.antidiagonal r,
          (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨r, x⟩) =
        (if r = 0 then 1 else 0) * b (m + r) := fun r ↦ by
      rw [tsum_fintype (L := .unconditional _)]
      change (∑ kl : Finset.antidiagonal r, F kl.1) = (if r = 0 then 1 else 0) * b (m + r)
      rw [Finset.sum_coe_sort (Finset.antidiagonal r) F]
      calc
        ∑ kl ∈ Finset.antidiagonal r, d kl.1 * c kl.2 * b (m + kl.1 + kl.2)
            = (∑ kl ∈ Finset.antidiagonal r, d kl.1 * c kl.2) * b (m + r) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun kl hkl ↦ by
                rw [add_assoc, Finset.mem_antidiagonal.mp hkl]
        _ = (∑ l ∈ Finset.range (r + 1), d l * c (r - l)) * b (m + r) := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l j ↦ d l * c j)]
        _ = (if r = 0 then 1 else 0) * b (m + r) := by rw [hcauchy_id r]
    simp_rw [hterm]
    rw [tsum_eq_single 0 (fun r hr ↦ by simp [hr])]
    simp only [↓reduceIte, one_mul, add_zero]
  exact htsum_diag.symm.trans htsum_row

/-- Injectivity of `evalPoissonSeries` for every `2 ≤ q` and `0 < R < specDist q lam`:
every function in $Y_{\lambda, R}$ has a unique coefficient sequence in `WeightedSeqSpace`. -/
theorem injective_evalPoissonSeries (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} {R : ℝ} [Fact (0 < R)]
    (hR : R < specDist q lam) :
    Function.Injective (evalPoissonSeries hG q o lam (R := R)) := by
  classical
  have hR0 : 0 < R := Fact.out
  have hlam : lam ∉ l2Spectrum q := notMem_l2Spectrum_of_lt_specDist hR0 hR
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq hR0 hR
  have hbound' : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs := fun j h ↦ by
    simpa [factorialWeight_def] using hbound j h
  suffices hzero : ∀ σ : WeightedSeqSpace (ComplexMeasureBanach (hG.GeodesicRay o)) R,
      evalPoissonSeries hG q o lam σ = 0 → σ = 0 by
    intro σ τ heq
    have hdiff : evalPoissonSeries hG q o lam (σ - τ) = 0 := by
      rw [sub_eq_add_neg, show -τ = (-1 : ℂ) • τ from (neg_one_smul ℂ τ).symm,
        evalPoissonSeries_add hG q o lam hM hbound', evalPoissonSeries_smul, heq,
        neg_one_smul, add_neg_cancel]
    exact sub_eq_zero.mp (hzero (σ - τ) hdiff)
  intro σ hσ
  suffices hsec : ∀ (n : ℕ) (u : V), G.vertexLength o u = n →
      ∀ m : ℕ, (σ m).toMeasure (hG.boundarySector o u) = 0 from
    WeightedSeqSpace.ext fun m ↦ ComplexMeasureBanach.ext <|
      VectorMeasure.ext_of_boundarySector fun u ↦ hsec (G.vertexLength o u) u rfl m
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn m
    have hpow_zero : ∀ k : ℕ, evalPoissonSeries hG q o lam
        ((weightedShift (ComplexMeasureBanach (hG.GeodesicRay o)) R ^ k) σ) u = 0 := fun k ↦ by
      have hk := congrFun (transitionSub_pow_evalPoissonSeries hG hq hreg o hlam hM hbound' k σ) u
      rw [hσ, map_zero, Pi.zero_apply] at hk
      exact hk.symm
    cases n with
    | zero =>
      have hu : u = o := (hG.vertexLength_eq_zero_iff).mp hn
      have h0 := hpow_zero m
      rw [hu, evalPoissonSeries_def, tsum_eq_single 0] at h0
      · rw [weightedShift_pow_apply_coord, zero_add, Nat.factorial_zero, Nat.div_one,
          ComplexMeasureBanach.toMeasure_smul, poissonTransformMeasure_eq_dist,
          poissonTransformDist_apply, vertexLength_self, distIntegral_def, hG.sphereFinset_zero,
          Finset.sum_singleton] at h0
        have hne := boundarySector_nonempty_of_reg hG hq hreg o o
        rw [dite_eq_left_of_eq_true (eq_true hne)] at h0
        simp only [poissonKernelDeriv_zero, poissonKernel_root, one_mul, ofComplexMeasure_val,
          smul_apply, smul_eq_mul] at h0
        rw [hu]
        exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')
      · intro j hj
        rw [poissonTransformMeasure_eq_dist, poissonTransformDist_apply, vertexLength_self,
          distIntegral_def, hG.sphereFinset_zero, Finset.sum_singleton]
        split_ifs with h
        · simp [poissonKernelDeriv_root_of_pos hG q (Nat.pos_of_ne_zero hj)]
        · rfl
    | succ n =>
      have hu : u ≠ o := by rintro rfl; rw [vertexLength_self] at hn; omega
      have hsph_zero : ∀ j : ℕ, ∀ v ∈ hG.sphereFinset o n,
          (σ j).toMeasure (hG.boundarySector o v) = 0 := fun j v hv ↦
        ih n (Nat.lt_succ_self n) v ((hG.mem_sphereFinset_iff).mp hv) j
      let b : ℕ → ℂ := fun p ↦ (p.factorial : ℂ) * (σ p).toMeasure (hG.boundarySector o u)
      have hb_sum : Summable fun p : ℕ ↦ ‖b p‖ * R⁻¹ ^ p := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
          σ.summable_factorialWeight
        have hmeas : ‖(σ p).toMeasure (hG.boundarySector o u)‖ ≤ ‖σ p‖ := by
          rw [ComplexMeasureBanach.norm_def, measureReal_def]
          have h1 : ‖(σ p).toMeasure (hG.boundarySector o u)‖ₑ ≤
              (σ p).toMeasure.variation Set.univ :=
            (VectorMeasure.eNorm_measure_le_variation _ _).trans (measure_mono (Set.subset_univ _))
          simpa [eNorm_eq_nnNorm] using
            ENNReal.toReal_mono (measure_ne_top (σ p).toMeasure.variation Set.univ) h1
        calc
          ‖b p‖ * R⁻¹ ^ p = (p.factorial : ℝ) * R⁻¹ ^ p *
              ‖(σ p).toMeasure (hG.boundarySector o u)‖ := by
            simp only [b, norm_mul, Complex.norm_natCast]; ring
          _ ≤ factorialWeight R p * ‖σ p‖ := by
            rw [factorialWeight_def]; exact mul_le_mul_of_nonneg_left hmeas (by positivity)
      have hvan : ∀ k : ℕ, ∑' j : ℕ,
          (iteratedDeriv j (jumpPoly q n) lam / (j.factorial : ℂ)) * b (j + k) = 0 := fun k ↦ by
        have hk := hpow_zero k
        rw [evalPoissonSeries_def] at hk
        have hterm : ∀ j : ℕ,
            poissonTransformMeasure hG q j o lam
              (((weightedShift (ComplexMeasureBanach (hG.GeodesicRay o)) R ^ k) σ j).toMeasure) u =
            (iteratedDeriv j (jumpPoly q n) lam / (j.factorial : ℂ)) * b (j + k) := fun j ↦ by
          rw [weightedShift_pow_apply_coord, ComplexMeasureBanach.toMeasure_smul]
          have hzero_smul : ∀ v ∈ hG.sphereFinset o n,
              ((((j + k).factorial / j.factorial : ℕ) : ℂ) • (σ (j + k)).toMeasure)
                (hG.boundarySector o v) = 0 := fun v hv ↦ by simp [hsph_zero (j + k) v hv]
          rw [poissonTransformMeasure_eq_iteratedDeriv_of_sphere_zero hG hq hreg o hlam hu n hn
            j _ hzero_smul]
          simp only [smul_apply, smul_eq_mul]
          have hdvd : j.factorial ∣ (j + k).factorial := Nat.factorial_dvd_factorial (by omega)
          have hmul : (((j + k).factorial / j.factorial : ℕ) : ℂ) * (j.factorial : ℂ) =
              ((j + k).factorial : ℂ) := by exact_mod_cast Nat.div_mul_cancel hdvd
          have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
          dsimp only [b]; field_simp [hj_ne]
          linear_combination
            iteratedDeriv j (jumpPoly q n) lam * (σ (j + k)).toMeasure (hG.boundarySector o u) *
              hmul
        simpa [hterm] using hk
      have hbm : b m = 0 := analytic_recip_vanish_lemma hq n hR0 hR hb_sum hvan m
      exact (mul_eq_zero.mp hbm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')

end Injectivity

/-! ### Faithful Banach Function Space Realization `PolyharmonicBanachSpace` -/

section FunctionSpace

/-- Continuous `ℂ`-linear map on `WeightedSeqSpace` induced coordinatewise by `ι : E →L[ℂ] F`. -/
noncomputable def WeightedSeqSpace.mapCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (R : ℝ) [Fact (0 < R)] (ι : E →L[ℂ] F) :
    WeightedSeqSpace E R →L[ℂ] WeightedSeqSpace F R :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ ⟨fun j ↦ ι (σ j), by
        have hR : 0 < R := Fact.out
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (fun j ↦ ?_) (σ.summable_factorialWeight.mul_left ‖ι‖)
        calc
          |factorialWeight R j| * ‖ι (σ j)‖
              = factorialWeight R j * ‖ι (σ j)‖ := by rw [abs_of_pos (factorialWeight_pos hR j)]
          _ ≤ factorialWeight R j * (‖ι‖ * ‖σ j‖) :=
            mul_le_mul_of_nonneg_left (ι.le_opNorm _) (factorialWeight_pos hR j).le
          _ = ‖ι‖ * (factorialWeight R j * ‖σ j‖) := by ring⟩
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    ‖ι‖
    fun σ ↦ by
      have hR : 0 < R := Fact.out
      rw [WeightedSeqSpace.norm_def, WeightedSeqSpace.norm_def, ← tsum_mul_left]
      have hle : ∀ j : ℕ, factorialWeight R j * ‖ι (σ j)‖ ≤ ‖ι‖ * (factorialWeight R j * ‖σ j‖) :=
        fun j ↦ by
          calc factorialWeight R j * ‖ι (σ j)‖ ≤ factorialWeight R j * (‖ι‖ * ‖σ j‖) :=
                mul_le_mul_of_nonneg_left (ι.le_opNorm _) (factorialWeight_pos hR j).le
            _ = ‖ι‖ * (factorialWeight R j * ‖σ j‖) := by ring
      exact Summable.tsum_le_tsum hle
        (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (factorialWeight_pos hR j).le (norm_nonneg _))
          hle (σ.summable_factorialWeight.mul_left _))
        (σ.summable_factorialWeight.mul_left _)

@[simp]
theorem WeightedSeqSpace.mapCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (R : ℝ) [Fact (0 < R)] (ι : E →L[ℂ] F)
    (σ : WeightedSeqSpace E R) (j : ℕ) :
    WeightedSeqSpace.mapCLM R ι σ j = ι (σ j) := rfl

theorem WeightedSeqSpace.injective_mapCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (R : ℝ) [Fact (0 < R)] {ι : E →L[ℂ] F}
    (hι : Function.Injective ι) :
    Function.Injective (WeightedSeqSpace.mapCLM R ι) := fun _ _ h ↦ by
  ext j; exact hι (congrArg (fun τ : WeightedSeqSpace F R ↦ τ j) h)

theorem WeightedSeqSpace.mapCLM_weightedShift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (R : ℝ) [Fact (0 < R)]
    (ι : E →L[ℂ] F) (σ : WeightedSeqSpace E R) :
    WeightedSeqSpace.mapCLM R ι (weightedShift E R σ) =
      weightedShift F R (WeightedSeqSpace.mapCLM R ι σ) := by
  ext j; simp

theorem WeightedSeqSpace.mapCLM_weightedRightInv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (R : ℝ) [Fact (0 < R)]
    (ι : E →L[ℂ] F) (σ : WeightedSeqSpace E R) :
    WeightedSeqSpace.mapCLM R ι (weightedRightInv E R σ) =
      weightedRightInv F R (WeightedSeqSpace.mapCLM R ι σ) := by
  ext j; cases j <;> simp

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Poisson series evaluation $\Phi(\sigma)(x) =
\sum_{j=0}^\infty \mathbf{K}_\lambda^{(j)}(\iota(\sigma_j))(x)$ for sequences in a normed
space $E$ embedded into `ComplexMeasureBanach (hG.GeodesicRay o)` via `ι`. -/
noncomputable def evalPoissonSeriesOn (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    [Fact (0 < R)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) (σ : WeightedSeqSpace E R)
    (x : V) : ℂ :=
  evalPoissonSeries hG q o lam (WeightedSeqSpace.mapCLM R ι σ) x

theorem evalPoissonSeriesOn_def (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    [Fact (0 < R)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) (σ : WeightedSeqSpace E R)
    (x : V) :
    evalPoissonSeriesOn hG q o lam ι σ x =
      evalPoissonSeries hG q o lam (WeightedSeqSpace.mapCLM R ι σ) x := rfl

@[simp]
theorem evalPoissonSeriesOn_zero (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) (R : ℝ)
    [Fact (0 < R)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) :
    evalPoissonSeriesOn hG q o lam ι (0 : WeightedSeqSpace E R) = 0 := by
  ext x; simp [evalPoissonSeriesOn_def]

theorem evalPoissonSeriesOn_add (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V) {lam : ℂ}
    {R : ℝ} [Fact (0 < R)] (hR : R < specDist q lam) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o))
    (σ τ : WeightedSeqSpace E R) :
    evalPoissonSeriesOn hG q o lam ι (σ + τ) =
      evalPoissonSeriesOn hG q o lam ι σ + evalPoissonSeriesOn hG q o lam ι τ := by
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq Fact.out hR
  ext x
  have heq := evalPoissonSeries_add hG q o lam hM
    (fun j h ↦ by simpa [factorialWeight_def] using hbound j h)
    (WeightedSeqSpace.mapCLM R ι σ) (WeightedSeqSpace.mapCLM R ι τ)
  simp only [evalPoissonSeriesOn_def, map_add]
  exact congrFun heq x

theorem evalPoissonSeriesOn_smul (hG : G.IsTree) (q : ℕ) (o : V) (lam : ℂ) {R : ℝ}
    [Fact (0 < R)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) (c : ℂ)
    (σ : WeightedSeqSpace E R) :
    evalPoissonSeriesOn hG q o lam ι (c • σ) = c • evalPoissonSeriesOn hG q o lam ι σ := by
  ext x
  have heq := evalPoissonSeries_smul hG q o lam c (WeightedSeqSpace.mapCLM R ι σ)
  simp only [evalPoissonSeriesOn_def, map_smul]
  exact congrFun heq x

/-- Injectivity of `evalPoissonSeriesOn` when `0 < R < specDist q lam` and `ι` is injective. -/
theorem injective_evalPoissonSeriesOn (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} {R : ℝ} [Fact (0 < R)]
    (hR : R < specDist q lam) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)} (hι : Function.Injective ι) :
    Function.Injective (evalPoissonSeriesOn hG q o lam (R := R) ι) :=
  (injective_evalPoissonSeries hG hq hreg o hR).comp
    (WeightedSeqSpace.injective_mapCLM R hι)

/-- `ℂ`-linear map version of `evalPoissonSeriesOn`. -/
noncomputable def evalPoissonSeriesOnLM (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V)
    {lam : ℂ} {R : ℝ} [Fact (0 < R)] (hR : R < specDist q lam) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) :
    WeightedSeqSpace E R →ₗ[ℂ] (V → ℂ) where
  toFun := evalPoissonSeriesOn hG q o lam ι
  map_add' := evalPoissonSeriesOn_add hG hq o hR ι
  map_smul' := evalPoissonSeriesOn_smul hG q o lam ι

/-- The kernel of `evalPoissonSeriesOnLM` is closed in `WeightedSeqSpace E R`. -/
theorem isClosed_ker_evalPoissonSeriesOnLM (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V)
    {lam : ℂ} {R : ℝ} [Fact (0 < R)] (hR : R < specDist q lam) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) :
    IsClosed
      (LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι) : Set (WeightedSeqSpace E R)) := by
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq Fact.out hR
  have hbound' : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs := fun j h ↦ by
    simpa [factorialWeight_def] using hbound j h
  have hker :
      (LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι) : Set (WeightedSeqSpace E R)) =
        ⋂ x : V,
          (fun σ : WeightedSeqSpace E R ↦ evalPoissonSeriesOn hG q o lam ι σ x) ⁻¹' {0} := by
    ext σ; simp [LinearMap.mem_ker, evalPoissonSeriesOnLM, funext_iff]
  rw [hker]
  refine isClosed_iInter fun x ↦ isClosed_singleton.preimage ?_
  exact (continuous_evalPoissonSeries_at hG q o x lam hM hbound').comp
    (WeightedSeqSpace.mapCLM R ι).continuous

/-- The Banach space $Y_{\lambda, R}(E)$ of genuine functions $V \to \mathbb{C}$ realized via the
Poisson series evaluation map $\Phi(\sigma)(x) =
\sum_{j=0}^\infty \mathbf{K}_\lambda^{(j)}(\iota(\sigma_j))(x)$ for
$\sigma \in \mathrm{WeightedSeqSpace}\,E\,R$. -/
@[ext]
structure PolyharmonicBanachSpace {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (o : V) (lam : ℂ) (R : ℝ) [Fact (0 < R)] (hR : R < specDist q lam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)) where
  /-- The underlying function on tree vertices `V → ℂ`. -/
  toFun : V → ℂ
  /-- Membership in the range of `evalPoissonSeriesOn hG q o lam ι`. -/
  mem_range : toFun ∈ Set.range (evalPoissonSeriesOn hG q o lam (R := R) ι)

namespace PolyharmonicBanachSpace

section API

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : G.IsTree} {q : ℕ} {hq : 2 ≤ q} {hreg : G.IsRegularOfDegree (q + 1)}
  {o : V} {lam : ℂ} {R : ℝ} [Fact (0 < R)] {hR : R < specDist q lam}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)}

instance instFunLike :
    FunLike (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) V ℂ where
  coe f := f.toFun
  coe_injective _ _ h := PolyharmonicBanachSpace.ext h

@[simp]
theorem coe_mk (f : V → ℂ) (hf : f ∈ Set.range (evalPoissonSeriesOn hG q o lam (R := R) ι))
    (x : V) :
    (PolyharmonicBanachSpace.mk (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
      (R := R) (hR := hR) (ι := ι) f hf) x = f x := rfl

noncomputable instance : Zero (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨⟨0, ⟨0, evalPoissonSeriesOn_zero hG q o lam R ι⟩⟩⟩

noncomputable instance : Add (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, let ⟨σ, hσ⟩ := f.mem_range; let ⟨τ, hτ⟩ := g.mem_range
    ⟨σ + τ, by rw [evalPoissonSeriesOn_add hG hq o hR ι, hσ, hτ]; rfl⟩⟩⟩

noncomputable instance : Neg (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun f ↦ ⟨-⇑f, let ⟨σ, hσ⟩ := f.mem_range
    ⟨-σ, by rw [show -σ = (-1 : ℂ) • σ from (neg_one_smul ℂ σ).symm,
      evalPoissonSeriesOn_smul, hσ, neg_one_smul]; rfl⟩⟩⟩

noncomputable instance : Sub (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, let ⟨σ, hσ⟩ := f.mem_range; let ⟨τ, hτ⟩ := g.mem_range
    ⟨σ - τ, by rw [sub_eq_add_neg, show -τ = (-1 : ℂ) • τ from (neg_one_smul ℂ τ).symm,
      evalPoissonSeriesOn_add hG hq o hR ι, evalPoissonSeriesOn_smul, hσ, hτ,
      neg_one_smul, ← sub_eq_add_neg]; rfl⟩⟩⟩

noncomputable instance : SMul ℂ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun c f ↦ ⟨c • ⇑f, let ⟨σ, hσ⟩ := f.mem_range
    ⟨c • σ, by rw [evalPoissonSeriesOn_smul, hσ]; rfl⟩⟩⟩

noncomputable instance : SMul ℕ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun n f ↦ ⟨(n : ℂ) • ⇑f, let ⟨σ, hσ⟩ := f.mem_range
    ⟨(n : ℂ) • σ, by rw [evalPoissonSeriesOn_smul, hσ]; rfl⟩⟩⟩

noncomputable instance : SMul ℤ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  ⟨fun n f ↦ ⟨(n : ℂ) • ⇑f, let ⟨σ, hσ⟩ := f.mem_range
    ⟨(n : ℂ) • σ, by rw [evalPoissonSeriesOn_smul, hσ]; rfl⟩⟩⟩

@[simp] theorem zero_apply (x : V) :
    (0 : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) x = 0 := rfl
@[simp] theorem add_apply (f g : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) (x : V) :
    (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) (x : V) :
    (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) (x : V) :
    (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply (c : ℂ) (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι)
    (x : V) : (c • f) x = c * f x := rfl

noncomputable instance instAddCommGroup :
    AddCommGroup (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ (nsmul_eq_mul _ _).symm)
    (fun _ _ ↦ funext fun _ ↦ (zsmul_eq_mul _ _).symm)

noncomputable instance instModuleComplex :
    Module ℂ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Canonical `ℂ`-linear equivalence between `PolyharmonicBanachSpace` and the closed-kernel
quotient of `WeightedSeqSpace E R`. -/
noncomputable def toQuotient :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι ≃ₗ[ℂ]
      (WeightedSeqSpace E R ⧸ LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι)) :=
  ({ toFun := fun f ↦ ⟨⇑f, f.mem_range⟩
     invFun := fun g ↦ ⟨g.1, g.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι ≃ₗ[ℂ]
      LinearMap.range (evalPoissonSeriesOnLM hG hq o hR ι)).trans
    (evalPoissonSeriesOnLM hG hq o hR ι).quotKerEquivRange.symm

private lemma toQuotient_mk (σ : WeightedSeqSpace E R) :
    toQuotient (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R) (hR := hR)
        (ι := ι) ⟨evalPoissonSeriesOn hG q o lam ι σ, ⟨σ, rfl⟩⟩ =
      Submodule.Quotient.mk σ := by
  dsimp only [toQuotient, LinearEquiv.trans_apply]
  exact (evalPoissonSeriesOnLM hG hq o hR ι).quotKerEquivRange.symm_apply_apply
    (Submodule.Quotient.mk σ)

private instance instIsClosedKer :
    IsClosed
      (LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι) : Set (WeightedSeqSpace E R)) :=
  isClosed_ker_evalPoissonSeriesOnLM hG hq o hR ι

noncomputable instance instNorm : Norm (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) where
  norm f := ‖toQuotient f‖

theorem norm_def (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ‖f‖ = ‖toQuotient f‖ := rfl

/-- `NormedSpace.Core` witness transferring the quotient Banach norm onto
`PolyharmonicBanachSpace`. -/
theorem normedSpaceCore :
    NormedSpace.Core ℂ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) where
  norm_nonneg f := by rw [norm_def]; exact norm_nonneg _
  norm_smul c f := by simp only [norm_def, map_smul, norm_smul]
  norm_triangle f g := by simp only [norm_def, map_add]; exact norm_add_le _ _
  norm_eq_zero_iff f := by simp [norm_def, norm_eq_zero]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  .ofCore normedSpaceCore

noncomputable instance instNormedSpace :
    NormedSpace ℂ (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  .ofCore normedSpaceCore

/-- Isometric `ℂ`-linear equivalence between `PolyharmonicBanachSpace` and the closed-kernel
quotient of `WeightedSeqSpace E R`. -/
noncomputable def toQuotientₗᵢ :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι ≃ₗᵢ[ℂ]
      (WeightedSeqSpace E R ⧸ LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι)) where
  toLinearEquiv := toQuotient
  norm_map' _ := rfl

noncomputable instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  (toQuotientₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
    (hR := hR) (ι := ι)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance instSeparableSpace [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) := by
  let f : WeightedSeqSpace E R → PolyharmonicBanachSpace hG hq hreg o lam R hR ι :=
    fun σ ↦ toQuotientₗᵢ.symm (Submodule.Quotient.mk σ)
  have hf_cont : Continuous f :=
    (toQuotientₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι)).symm.continuous.comp continuous_quot_mk
  have hf_surj : Function.Surjective f :=
    toQuotientₗᵢ.symm.surjective.comp (Submodule.Quotient.mk_surjective _)
  exact hf_surj.denseRange.separableSpace hf_cont

/-- Canonical `ℂ`-linear isomorphism from `WeightedSeqSpace E R` onto `PolyharmonicBanachSpace`
when `ι` is injective. -/
noncomputable def ofWeightedSeqₗ (hι : Function.Injective ι) :
    WeightedSeqSpace E R ≃ₗ[ℂ] PolyharmonicBanachSpace hG hq hreg o lam R hR ι where
  toFun σ := ⟨evalPoissonSeriesOn hG q o lam ι σ, ⟨σ, rfl⟩⟩
  invFun f := Classical.choose f.mem_range
  left_inv σ := injective_evalPoissonSeriesOn hG hq hreg o hR hι <|
    Classical.choose_spec (⟨σ, rfl⟩ :
      evalPoissonSeriesOn hG q o lam ι σ ∈ Set.range (evalPoissonSeriesOn hG q o lam ι))
  right_inv f := PolyharmonicBanachSpace.ext (Classical.choose_spec f.mem_range)
  map_add' σ τ := PolyharmonicBanachSpace.ext (evalPoissonSeriesOn_add hG hq o hR ι σ τ)
  map_smul' c σ := PolyharmonicBanachSpace.ext (evalPoissonSeriesOn_smul hG q o lam ι c σ)

/-- Canonical `ℂ`-linear isomorphism from `PolyharmonicBanachSpace` onto `WeightedSeqSpace E R`
when `ι` is injective. -/
noncomputable def toWeightedSeqₗ (hι : Function.Injective ι) :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι ≃ₗ[ℂ] WeightedSeqSpace E R :=
  (ofWeightedSeqₗ hι).symm

@[simp]
theorem ofWeightedSeqₗ_apply_eval (hι : Function.Injective ι) (σ : WeightedSeqSpace E R)
    (x : V) :
    (ofWeightedSeqₗ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι) hι σ) x =
      evalPoissonSeriesOn hG q o lam ι σ x := rfl

@[simp]
theorem ofWeightedSeqₗ_toWeightedSeqₗ (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ofWeightedSeqₗ hι (toWeightedSeqₗ hι f) = f := (ofWeightedSeqₗ hι).apply_symm_apply f

@[simp]
theorem toWeightedSeqₗ_ofWeightedSeqₗ (hι : Function.Injective ι) (σ : WeightedSeqSpace E R) :
    toWeightedSeqₗ hι
      (ofWeightedSeqₗ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
        (hR := hR) (ι := ι) hι σ) = σ := (ofWeightedSeqₗ hι).symm_apply_apply σ

/-- Isometric `ℂ`-linear equivalence from `WeightedSeqSpace E R` onto `PolyharmonicBanachSpace`
when `ι` is injective. -/
noncomputable def ofWeightedSeqₗᵢ (hι : Function.Injective ι) :
    WeightedSeqSpace E R ≃ₗᵢ[ℂ] PolyharmonicBanachSpace hG hq hreg o lam R hR ι where
  toLinearEquiv := ofWeightedSeqₗ hι
  norm_map' σ := by
    rw [norm_def]
    change ‖toQuotient ⟨evalPoissonSeriesOn hG q o lam ι σ, ⟨σ, rfl⟩⟩‖ = ‖σ‖
    rw [toQuotient_mk]
    refine le_antisymm (Submodule.Quotient.norm_mk_le _ σ) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm_eq, hm_lt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk σ :
        WeightedSeqSpace E R ⧸ LinearMap.ker (evalPoissonSeriesOnLM hG hq o hR ι)) hε
    rw [Submodule.Quotient.eq] at hm_eq
    have hm_sub : evalPoissonSeriesOnLM hG hq o hR ι m -
        evalPoissonSeriesOnLM hG hq o hR ι σ = 0 := by
      rw [← map_sub]; exact LinearMap.mem_ker.mp hm_eq
    have hms : m = σ := injective_evalPoissonSeriesOn hG hq hreg o hR hι (sub_eq_zero.mp hm_sub)
    exact (hms ▸ hm_lt).le

/-- Isometric `ℂ`-linear equivalence from `PolyharmonicBanachSpace` onto `WeightedSeqSpace E R`
when `ι` is injective. -/
noncomputable def toWeightedSeqₗᵢ (hι : Function.Injective ι) :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι ≃ₗᵢ[ℂ] WeightedSeqSpace E R :=
  (ofWeightedSeqₗᵢ hι).symm

@[simp]
theorem ofWeightedSeqₗᵢ_apply (hι : Function.Injective ι) (σ : WeightedSeqSpace E R) (x : V) :
    (ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι) hι σ) x =
      evalPoissonSeriesOn hG q o lam ι σ x := rfl

@[simp]
theorem toWeightedSeqₗᵢ_ofWeightedSeqₗᵢ (hι : Function.Injective ι)
    (σ : WeightedSeqSpace E R) :
    toWeightedSeqₗᵢ hι
      (ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
        (hR := hR) (ι := ι) hι σ) = σ := (ofWeightedSeqₗᵢ hι).symm_apply_apply σ

@[simp]
theorem ofWeightedSeqₗᵢ_toWeightedSeqₗᵢ (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ofWeightedSeqₗᵢ hι (toWeightedSeqₗᵢ hι f) = f := (ofWeightedSeqₗᵢ hι).apply_symm_apply f

theorem nontrivial [Nontrivial E] (hι : Function.Injective ι) :
    Nontrivial (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
  (ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
    (hR := hR) (ι := ι) hι).injective.nontrivial

/-- If `E` is not separable and `ι` is injective, then `PolyharmonicBanachSpace` is not
separable. -/
theorem not_separableSpace (hι : Function.Injective ι)
    (hns : ¬ TopologicalSpace.SeparableSpace E) :
    ¬ TopologicalSpace.SeparableSpace (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) := by
  intro hsep
  have _ : SecondCountableTopology (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
    UniformSpace.secondCountable_of_separable _
  have _ : SecondCountableTopology (WeightedSeqSpace E R) :=
    (toWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι) hι).symm.isometry.isEmbedding.secondCountableTopology
  exact not_separableSpace_weightedSeqSpace hns
    (TopologicalSpace.SecondCountableTopology.to_separableSpace (α := WeightedSeqSpace E R))

/-- Every finitely supported sequence yields a `λ`-polyharmonic function in
`PolyharmonicBanachSpace`, and these finite-order polyharmonic functions form a dense subspace of
`PolyharmonicBanachSpace`. -/
theorem dense_polyharmonic :
    Dense {f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι |
      ⇑f ∈ polyharmonicSubmodule G q lam} := by
  have hlam : lam ∉ l2Spectrum q := notMem_l2Spectrum_of_lt_specDist Fact.out hR
  let e : WeightedSeqSpace E R → PolyharmonicBanachSpace hG hq hreg o lam R hR ι :=
    fun σ ↦ ⟨evalPoissonSeriesOn hG q o lam ι σ, ⟨σ, rfl⟩⟩
  have he_eq : e = fun σ ↦ toQuotientₗᵢ.symm (Submodule.Quotient.mk σ) := by
    ext σ x
    have hq_eq : toQuotientₗᵢ.symm (Submodule.Quotient.mk σ) = e σ := by
      apply (toQuotientₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
        (hR := hR) (ι := ι)).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (toQuotient_mk σ).symm
    exact congrArg (fun f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι ↦ f x) hq_eq.symm
  have he_cont : Continuous e := by
    rw [he_eq]
    exact (toQuotientₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι)).symm.continuous.comp continuous_quot_mk
  have he_surj : Function.Surjective e := fun f ↦
    let ⟨σ, hσ⟩ := f.mem_range; ⟨σ, PolyharmonicBanachSpace.ext hσ⟩
  have hsub : e '' {σ : WeightedSeqSpace E R | σ.isFinitelySupported} ⊆
      {f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι |
        ⇑f ∈ polyharmonicSubmodule G q lam} := by
    rintro _ ⟨σ, ⟨m, hm⟩, rfl⟩
    change evalPoissonSeries hG q o lam (WeightedSeqSpace.mapCLM R ι σ) ∈
      polyharmonicSubmodule G q lam
    exact evalPoissonSeries_mem_polyharmonicSubmodule_of_isFinitelySupported hG hq hreg o hlam _
      ⟨m, fun j hj ↦ by simp [hm j hj]⟩
  exact (he_surj.denseRange.dense_image he_cont
    WeightedSeqSpace.dense_finitelySupported).mono hsub

end API

end PolyharmonicBanachSpace

/-- Canonical separable Banach function space $Y_{\lambda, R}(L^1(\partial T, \nu_o))$ of
polyharmonic series represented by $\nu_o$-absolutely continuous boundary measures. -/
abbrev PolyharmonicLpOneSpace {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (o : V) (lam : ℂ) (R : ℝ) [Fact (0 < R)] (hR : R < specDist q lam) :=
  PolyharmonicBanachSpace hG hq hreg o lam R hR
    (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).toContinuousLinearMap

end FunctionSpace

end Papers.«arxiv_2202_07772»
