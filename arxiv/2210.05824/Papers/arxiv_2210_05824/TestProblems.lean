module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isha Slavin and Daniel McKenzie, "Adapting Zeroth Order Algorithms for Comparison-Based
Optimization", arXiv:2210.05824 (2022), https://arxiv.org/abs/2210.05824. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, algorithms, statements, and proofs formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Data.Fin.DescendingSort
public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import TauCeti.Analysis.Calculus.Gradient

/-!
# Random Sampling Distributions, Benchmark Test Problems, and Performance Profiles

Formalization of the random direction distributions (Appendix A, Algorithms A.4–A.5) and
experimental benchmark suite (Section 4, including the PyCUTEst problem table and
Dolan–Moré performance profiles) from Isha Slavin and Daniel McKenzie, *Adapting Zeroth Order
Algorithms for Comparison-Based Optimization* (`arXiv:2210.05824`,
`main.tex`).

## Main declarations

- **Part A — Four Random Sampling Direction Distributions**:
  `Papers.arxiv_2210_05824.basisDirectionMeasure`,
  `Papers.arxiv_2210_05824.gaussianDirectionMeasure`,
  `Papers.arxiv_2210_05824.sphereDirectionMeasure`,
  `Papers.arxiv_2210_05824.rademacherDirectionMeasure`, with probability-measure instances,
  almost-everywhere unit-norm laws, exact means, isotropic second moments for canonical basis and
  uniform sphere directions, Gaussian radial normalization equivalence, and the Rademacher sampling
  erratum (`Papers.arxiv_2210_05824.rademacherBuggyCoord`,
  `Papers.arxiv_2210_05824.rademacherBuggyCoord_mem_and_ne_neg_one`,
  `Papers.arxiv_2210_05824.rademacherRepairedCoord_mem`).
- **Part B — Benchmark Test Problems and Gradient Sparsity**:
  `Papers.arxiv_2210_05824.sparseQuadratic`,
  `Papers.arxiv_2210_05824.paperSparseQuadratic`,
  `Papers.arxiv_2210_05824.nonSparseQuadratic`,
  `Papers.arxiv_2210_05824.paperNonSparseQuadratic`,
  `Papers.arxiv_2210_05824.maxKLiteral`,
  `Papers.arxiv_2210_05824.maxKAbs`,
  `Papers.arxiv_2210_05824.paperMaxK`, exact gradient formulas, $\ell_0$-sparsity bounds,
  majorization inequalities, open-locus differentiability and gradient sparsity under a strict
  $k$-vs-$(k+1)$ gap (`Papers.arxiv_2210_05824.l0Norm_gradient_paperMaxK_topTwenty_le`), and
  tie-point non-differentiability counterexamples at the all-ones vector.
- **Part C — PyCUTEst Table and Performance Profiles**:
  `Papers.arxiv_2210_05824.CBOSolver`,
  `Papers.arxiv_2210_05824.pyCUTEstDimensions`,
  `Papers.arxiv_2210_05824.pyCUTEstDimensions_bounds`, relative function-value and gradient-norm
  success criteria (`Papers.arxiv_2210_05824.funcSuccessCriterion`,
  `Papers.arxiv_2210_05824.gradSuccessCriterion`), performance-profile bridges wrapping
  `MonotoneEquation.minSolverCost`, `MonotoneEquation.perfRatio`, and
  `MonotoneEquation.perfProfile` (including the solved-within-$\tau$ characterization and `[1, ∞)`
  monotonicity), and the concrete solver witness
  `Papers.arxiv_2210_05824.cboSample_perfProfile_witness`.

## Source correspondence

- `main.tex` (`arXiv:2210.05824`):
  - Appendix A, Algorithms A.4 and A.5 (`\label{alg:random sampling}`, lines 838–920):
    `basisDirectionMeasure`,
    `gaussianDirectionMeasure`, `sphereDirectionMeasure`, `rademacherDirectionMeasure`,
    `rademacherBuggyCoord`.
  - Section 4, Definitions 4.1–4.3 (`\label{def:SparseQuadratic}`,
    `MaxK`, lines 445–471) and Equation (4.7) (lines 485–487):
    `sparseQuadratic`, `paperSparseQuadratic`, `maxKLiteral`, `maxKAbs`, `paperMaxK`,
    `nonSparseQuadratic`, `paperNonSparseQuadratic`, and their gradient and non-differentiability
    theorems.
  - Section 4.1, Table 1 (`\label{tab:PyCUTEst_problems_dimensions}`, lines 493–523): `CBOSolver`,
    `pyCUTEstDimensions`, `funcSuccessCriterion`, `gradSuccessCriterion`, performance-profile
    bridges, and `cboSample_perfProfile_witness`.

## Formalization Notes

1. **Rademacher sampling formula (Appendix A, Algorithm A.5 `\label{alg:random sampling 2}`,
   `main.tex:903, 909`)**:
   The pseudocode specifies $s_k = 2 \cdot \mathrm{round}(d) + 1$ for $d \in [0, 1)$, which only
   takes values in $\{1, 3\}$ and never equals $-1$. The repaired formula
   $2 \cdot \mathrm{round}(d) - 1$ takes values in $\{-1, 1\}$, matching the Rademacher law.
2. **Global gradient sparsity of `MaxK` (Section 4, Equation (4.7), `main.tex:485–487`)**:
   The claim $\|\nabla f_{\mathrm{max-k}}(x)\|_0 \le 20$ for all $x \in \mathbb{R}^n$ omits the
   open-locus restriction where the $k$-th and $(k+1)$-th sorted entries are strictly separated.
   At tie points such as $x_0 = (1, \dots, 1)$ (for $0 < k < n$, including $n = 200, k = 20$),
   both `maxKLiteral` and `maxKAbs` fail to be differentiable
   (`not_differentiableAt_paperMaxK_ones`, `not_differentiableAt_maxKAbs_ones`). Under the
   strict-gap hypothesis on the $k$-th and $(k+1)$-th largest entries, differentiability and
   $\|\nabla f(x)\|_0 \le k$ hold (`l0Norm_gradient_maxKLiteral_le_of_strictGap`,
   `l0Norm_gradient_maxKAbs_le_of_strictGap`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2210_05824

/-! ### Part A: Four Random Sampling Direction Distributions -/

section RandomSamplingDirections

/-- Uniform distribution over the canonical basis vectors $\{e_i : i \in \mathrm{Fin}\,n\}$ in
$\mathbb{R}^n$, corresponding to the "Original" sampling distribution option. -/
noncomputable def basisDirectionMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (uniformOn (Set.univ : Set (Fin n))).map (fun i ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional equality for `basisDirectionMeasure`. -/
lemma basisDirectionMeasure_def (n : ℕ) :
    basisDirectionMeasure n =
      (uniformOn (Set.univ : Set (Fin n))).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
  unfold basisDirectionMeasure
  rfl

/-- For nonzero dimension $n$, `basisDirectionMeasure n` is a probability measure. -/
instance isProbabilityMeasure_basisDirectionMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (basisDirectionMeasure n) := by
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [basisDirectionMeasure_def]
  infer_instance

/-- Each canonical basis vector $e_i$ has probability $n^{-1}$ under `basisDirectionMeasure n`. -/
theorem basisDirectionMeasure_singleton {n : ℕ} (i : Fin n) :
    basisDirectionMeasure n {EuclideanSpace.single i (1 : ℝ)} = (n : ℝ≥0∞)⁻¹ := by
  rw [basisDirectionMeasure_def,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) ⁻¹'
      {EuclideanSpace.single i (1 : ℝ)} = {i} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) h
      by_contra hne
      simp [hne] at hj
    · rintro rfl
      rfl
  rw [hpre, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

/-- Samples from `basisDirectionMeasure n` have Euclidean norm $1$ almost everywhere. -/
theorem basisDirectionMeasure_ae_norm_eq_one (n : ℕ) :
    ∀ᵐ v ∂basisDirectionMeasure n, ‖v‖ = 1 := by
  rw [basisDirectionMeasure_def, ae_map_iff (measurable_of_finite _).aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall fun i ↦ by simp

/-- The mean of `basisDirectionMeasure n` is $n^{-1} \sum_{i=0}^{n-1} e_i$. -/
theorem integral_id_basisDirectionMeasure (n : ℕ) :
    ∫ v, v ∂basisDirectionMeasure n =
      (n : ℝ)⁻¹ • ∑ i : Fin n, EuclideanSpace.single i (1 : ℝ) := by
  change ∫ v, id v ∂basisDirectionMeasure n = _
  rw [basisDirectionMeasure_def, integral_map (measurable_of_finite _).aemeasurable
    continuous_id.aestronglyMeasurable, TauCeti.Probability.integral_uniformOn_univ]
  simp

/-- Isotropic second-moment identity for `basisDirectionMeasure n`:
$\mathbb{E}[\langle u, v \rangle \langle w, v \rangle] = \langle u, w \rangle / n$. -/
theorem integral_inner_mul_inner_basisDirectionMeasure (n : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ∫ v, ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ ∂basisDirectionMeasure n = ⟪u, w⟫_ℝ / n := by
  rw [basisDirectionMeasure_def, integral_map (measurable_of_finite _).aemeasurable
    (by fun_prop), TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin]
  have hinner (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  simp_rw [hinner, smul_eq_mul]
  rw [PiLp.inner_apply, div_eq_mul_inv, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Standard multivariate Gaussian direction measure $\mathcal{N}(0, I_n)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gaussianDirectionMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Definitional equality for `gaussianDirectionMeasure`. -/
lemma gaussianDirectionMeasure_def (n : ℕ) :
    gaussianDirectionMeasure n = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  unfold gaussianDirectionMeasure
  rfl

/-- `gaussianDirectionMeasure n` is always a probability measure. -/
instance isProbabilityMeasure_gaussianDirectionMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussianDirectionMeasure n) := by
  rw [gaussianDirectionMeasure_def]
  infer_instance

/-- The mean of `gaussianDirectionMeasure n` is $0$. -/
theorem integral_id_gaussianDirectionMeasure (n : ℕ) :
    ∫ v, v ∂gaussianDirectionMeasure n = 0 := by
  rw [gaussianDirectionMeasure_def, integral_id_stdGaussian]

/-- Uniform distribution on the Euclidean unit sphere in $\mathbb{R}^n$, pushed forward to
`EuclideanSpace ℝ (Fin n)` via `Subtype.val`. -/
noncomputable def sphereDirectionMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map Subtype.val

/-- Definitional equality for `sphereDirectionMeasure`. -/
lemma sphereDirectionMeasure_def (n : ℕ) :
    sphereDirectionMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map Subtype.val := by
  unfold sphereDirectionMeasure
  rfl

/-- For nonzero dimension $n$, `sphereDirectionMeasure n` is a probability measure. -/
instance isProbabilityMeasure_sphereDirectionMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (sphereDirectionMeasure n) := by
  rw [sphereDirectionMeasure_def]
  infer_instance

/-- Normalizing a standard Gaussian vector via `TauCeti.sphereDirection e` pushes
`gaussianDirectionMeasure n` forward to `sphereDirectionMeasure n`. -/
theorem map_sphereDirection_gaussianDirectionMeasure {n : ℕ}
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (gaussianDirectionMeasure n).map
        (fun x ↦ (TauCeti.sphereDirection e x : EuclideanSpace ℝ (Fin n))) =
      sphereDirectionMeasure n := by
  have hm : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.sphereDirection e x : EuclideanSpace ℝ (Fin n))) =
      Subtype.val ∘ TauCeti.sphereDirection e := rfl
  rw [gaussianDirectionMeasure_def, sphereDirectionMeasure_def, hm,
    ← Measure.map_map measurable_subtype_coe (TauCeti.measurable_sphereDirection e),
    TauCeti.Probability.stdGaussian_map_sphereDirection e]

/-- Samples from `sphereDirectionMeasure n` have Euclidean norm $1$ almost surely. -/
theorem sphereDirectionMeasure_ae_norm_eq_one (n : ℕ) :
    ∀ᵐ v ∂sphereDirectionMeasure n, ‖v‖ = 1 := by
  rw [sphereDirectionMeasure_def, ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall fun u ↦ mem_sphere_zero_iff_norm.mp u.2

/-- The mean of `sphereDirectionMeasure n` is $0$. -/
theorem integral_id_sphereDirectionMeasure (n : ℕ) :
    ∫ v, v ∂sphereDirectionMeasure n = 0 := by
  change ∫ v, id v ∂sphereDirectionMeasure n = 0
  rw [sphereDirectionMeasure_def,
    integral_map (f := id) measurable_subtype_coe.aemeasurable continuous_id.aestronglyMeasurable]
  exact TauCeti.Probability.integral_coe_uniformSphereMeasure

/-- Isotropic second-moment identity for `sphereDirectionMeasure n`:
$\mathbb{E}[\langle u, v \rangle \langle w, v \rangle] = \langle u, w \rangle / n$. -/
theorem integral_inner_mul_inner_sphereDirectionMeasure (n : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ∫ v, ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ ∂sphereDirectionMeasure n = ⟪u, w⟫_ℝ / n := by
  rw [sphereDirectionMeasure_def,
    integral_map measurable_subtype_coe.aemeasurable (by fun_prop),
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure u w,
    finrank_euclideanSpace_fin]

/-- Normalized Rademacher sampling distribution on $\mathbb{R}^n$: i.i.d. Rademacher coordinates
in $\{-1, 1\}^n$ scaled by $1 / \sqrt{n}$. -/
noncomputable def rademacherDirectionMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)).map
    (fun v : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ • (WithLp.equiv 2 (Fin n → ℝ)).symm v)

/-- Definitional equality for `rademacherDirectionMeasure`. -/
lemma rademacherDirectionMeasure_def (n : ℕ) :
    rademacherDirectionMeasure n =
      (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)).map
        (fun v : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ • (WithLp.equiv 2 (Fin n → ℝ)).symm v) := by
  unfold rademacherDirectionMeasure
  rfl

private lemma continuous_rademacherDirectionMap (n : ℕ) :
    Continuous (fun v : Fin n → ℝ ↦
      (Real.sqrt n)⁻¹ • (WithLp.equiv 2 (Fin n → ℝ)).symm v) := by
  change Continuous (fun v : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ • WithLp.toLp 2 v)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).const_smul ((Real.sqrt n)⁻¹)

/-- `rademacherDirectionMeasure n` is always a probability measure. -/
instance isProbabilityMeasure_rademacherDirectionMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherDirectionMeasure n) := by
  rw [rademacherDirectionMeasure_def]
  infer_instance

/-- For nonzero dimension $n$, samples from `rademacherDirectionMeasure n` have Euclidean norm $1$
almost surely. -/
theorem rademacherDirectionMeasure_ae_norm_eq_one (n : ℕ) [NeZero n] :
    ∀ᵐ v ∂rademacherDirectionMeasure n, ‖v‖ = 1 := by
  rw [rademacherDirectionMeasure_def,
    ae_map_iff (continuous_rademacherDirectionMap n).measurable.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)]
  have hcoord : ∀ i : Fin n,
      ∀ᵐ v ∂(Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)),
        v i = 1 ∨ v i = -1 := fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval _ i).map_eq
  filter_upwards [ae_all_iff.mpr hcoord] with v hv
  have hnorm_sq : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ i : Fin n, (v i) ^ 2 = 1 := fun i ↦ by
      rcases hv i with h1 | h1 <;> simp [h1]
    simp [hsq]
  have hnorm : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), hnorm,
    inv_mul_cancel₀ hn_pos.ne']

/-- The mean of `rademacherDirectionMeasure n` is $0$ (in particular for all `[NeZero n]`). -/
theorem integral_id_rademacherDirectionMeasure (n : ℕ) :
    ∫ v, v ∂rademacherDirectionMeasure n = 0 := by
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (rademacherDirectionMeasure n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Integrable.of_bound aestronglyMeasurable_id 0
        (Filter.Eventually.of_forall fun v ↦ by simp [Subsingleton.elim v 0])
    · have hn' : NeZero n := ⟨hn⟩
      exact Integrable.of_bound aestronglyMeasurable_id 1
        ((rademacherDirectionMeasure_ae_norm_eq_one n).mono fun v hv ↦ by simp [hv])
  ext i
  have hproj : (∫ v, v ∂rademacherDirectionMeasure n) i =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, v ∂rademacherDirectionMeasure n) := rfl
  rw [PiLp.zero_apply, hproj, ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm hint_id,
    rademacherDirectionMeasure_def,
    integral_map (continuous_rademacherDirectionMap n).aemeasurable (by fun_prop)]
  change ∫ v : Fin n → ℝ, (Real.sqrt n)⁻¹ * v i
      ∂(Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) = 0
  rw [integral_const_mul]
  have heval : ∫ v : Fin n → ℝ, v i
      ∂(Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure := by
    let mp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
    change _ = ∫ x : ℝ, id x ∂TauCeti.Probability.rademacherMeasure
    conv_rhs =>
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable continuous_id.aestronglyMeasurable]
    rfl
  rw [heval, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]

/-- Coordinate formula `2 * round d + 1` for `d ∈ [0, 1)`. -/
noncomputable def rademacherBuggyCoord (d : ℝ) : ℝ :=
  2 * (round d : ℝ) + 1

/-- Definitional equality for `rademacherBuggyCoord`. -/
lemma rademacherBuggyCoord_def (d : ℝ) :
    rademacherBuggyCoord d = 2 * (round d : ℝ) + 1 := by
  unfold rademacherBuggyCoord
  rfl

private lemma round_mem_zero_one_of_mem_Ico {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) :
    round d = 0 ∨ round d = 1 := by
  have hr0 : 0 ≤ round d := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith [hd.1])
  have hr2 : round d < 2 := by
    rw [round_eq]
    exact Int.floor_lt.mpr (by linarith [hd.2])
  omega

/-- For every $d \in [0, 1)$, `rademacherBuggyCoord d` lies in $\{1, 3\}$ and never equals $-1$. -/
theorem rademacherBuggyCoord_mem_and_ne_neg_one :
    ∀ d ∈ Set.Ico (0 : ℝ) 1,
      rademacherBuggyCoord d ∈ ({1, 3} : Set ℝ) ∧ rademacherBuggyCoord d ≠ -1 := by
  intro d hd
  rw [rademacherBuggyCoord_def]
  rcases round_mem_zero_one_of_mem_Ico hd with h | h <;> simp [h] <;> norm_num

/-- Repaired Rademacher coordinate formula: for $d \in [0, 1)$, $2 \cdot \mathrm{round}(d) - 1$
lies in $\{-1, 1\}$. -/
theorem rademacherRepairedCoord_mem :
    ∀ d ∈ Set.Ico (0 : ℝ) 1, 2 * (round d : ℝ) - 1 ∈ ({-1, 1} : Set ℝ) := by
  intro d hd
  rcases round_mem_zero_one_of_mem_Ico hd with h | h <;> simp [h]; norm_num

end RandomSamplingDirections

/-! ### Part B: Benchmark Test Problems and Gradient Sparsity -/

section TestProblems

private lemma hasGradientAt_sum_finset_sq {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ S, (y i) ^ 2)
      (∑ i ∈ S, EuclideanSpace.single i (2 * x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).pow 2
  refine hp.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma l0Norm_sum_single_le {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) :
    EuclideanSpace.l0Norm (∑ i ∈ S, EuclideanSpace.single i (c i)) ≤ S.card := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  by_contra hjS
  apply hj.2
  simp [Finset.sum_apply, hjS]

/-- The `SparseQuadratic` test objective $f(x) = \sum_{i=0}^{k-1} x_i^2$ on $\mathbb{R}^n$. -/
def sparseQuadratic (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin k, (x (Fin.castLE hk i)) ^ 2

/-- Definitional equality for `sparseQuadratic`. -/
lemma sparseQuadratic_def (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    sparseQuadratic n k hk x = ∑ i : Fin k, (x (Fin.castLE hk i)) ^ 2 := by
  unfold sparseQuadratic
  rfl

/-- Paper specialization of `SparseQuadratic` with $n = 200$ and $k = 20$. -/
def paperSparseQuadratic : EuclideanSpace ℝ (Fin 200) → ℝ :=
  sparseQuadratic 200 20 (by decide)

/-- Definitional equality for `paperSparseQuadratic`. -/
lemma paperSparseQuadratic_def :
    paperSparseQuadratic = sparseQuadratic 200 20 (by decide) := by
  unfold paperSparseQuadratic
  rfl

/-- `sparseQuadratic` is everywhere nonnegative. -/
theorem sparseQuadratic_nonneg (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sparseQuadratic n k hk x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `sparseQuadratic` vanishes at the origin. -/
@[simp]
theorem sparseQuadratic_zero (n k : ℕ) (hk : k ≤ n) :
    sparseQuadratic n k hk 0 = 0 := by
  simp [sparseQuadratic_def]

/-- Exact gradient of `sparseQuadratic n k hk` at any $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_sparseQuadratic (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (sparseQuadratic n k hk)
      (∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i) (2 * x (Fin.castLE hk i))) x := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have heq : sparseQuadratic n k hk = fun y ↦ ∑ i ∈ S, (y i) ^ 2 := by
    ext y
    rw [sparseQuadratic_def, Finset.sum_image]
    intro a _ b _ hab
    exact Fin.castLE_injective hk hab
  have hgrad : (∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i) (2 * x (Fin.castLE hk i))) =
      ∑ i ∈ S, EuclideanSpace.single i (2 * x i) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.castLE_injective hk hab
  rw [heq, hgrad]
  exact hasGradientAt_sum_finset_sq S x

/-- Exact formula for `∇ (sparseQuadratic n k hk) x`. -/
theorem gradient_sparseQuadratic (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (sparseQuadratic n k hk) x =
      ∑ i : Fin k, EuclideanSpace.single (Fin.castLE hk i) (2 * x (Fin.castLE hk i)) :=
  (hasGradientAt_sparseQuadratic n k hk x).gradient

/-- Global $\ell_0$ gradient sparsity of `sparseQuadratic n k hk`: $\|\nabla f(x)\|_0 \le k$ for all
$x \in \mathbb{R}^n$. -/
theorem l0Norm_gradient_sparseQuadratic_le (n k : ℕ) (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (∇ (sparseQuadratic n k hk) x) ≤ k := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have hgrad : ∇ (sparseQuadratic n k hk) x = ∑ i ∈ S, EuclideanSpace.single i (2 * x i) := by
    rw [gradient_sparseQuadratic]
    symm
    exact Finset.sum_image (f := fun i ↦ EuclideanSpace.single i (2 * x i)) (g := Fin.castLE hk)
      (fun a _ b _ hab ↦ Fin.castLE_injective hk hab)
  rw [hgrad]
  calc EuclideanSpace.l0Norm (∑ i ∈ S, EuclideanSpace.single i (2 * x i))
      ≤ S.card := l0Norm_sum_single_le S (fun i ↦ 2 * x i)
    _ ≤ k := by simpa [S] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))

/-- Global $\ell_0$ gradient sparsity of `paperSparseQuadratic`: $\|\nabla f(x)\|_0 \le 20$ for all
$x \in \mathbb{R}^{200}$. -/
theorem l0Norm_gradient_paperSparseQuadratic_le (x : EuclideanSpace ℝ (Fin 200)) :
    EuclideanSpace.l0Norm (∇ paperSparseQuadratic x) ≤ 20 := by
  rw [paperSparseQuadratic_def]
  exact l0Norm_gradient_sparseQuadratic_le 200 20 (by decide) x

/-- Sharpness witness for `paperSparseQuadratic`: at the all-ones vector,
$\|\nabla \mathrm{paperSparseQuadratic}(x_{\mathbf{1}})\|_0 = 20$. -/
theorem l0Norm_gradient_paperSparseQuadratic_ones :
    EuclideanSpace.l0Norm
      (∇ paperSparseQuadratic ((WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1))) = 20 := by
  classical
  let x1 : EuclideanSpace ℝ (Fin 200) := (WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1)
  have hk : (20 : ℕ) ≤ 200 := by decide
  rw [paperSparseQuadratic_def, gradient_sparseQuadratic, EuclideanSpace.l0Norm_def]
  have hfilt : (Finset.univ.filter fun j : Fin 200 ↦
      (∑ i : Fin 20, EuclideanSpace.single (Fin.castLE hk i) (2 * x1 (Fin.castLE hk i))) j ≠ 0) =
      Finset.univ.image (Fin.castLE hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      by_contra hnot
      apply hj
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right (fun h ↦ hnot ⟨i, h.symm⟩)
    · rintro ⟨i, rfl⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [x1]
      · intro b _ hb
        exact ite_eq_right (fun h ↦ hb (Fin.castLE_injective hk h).symm)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
  simp

/-- The non-sparse quadratic test objective $f(x) = \sum_{i=0}^{n-1} x_i^2$ on $\mathbb{R}^n$. -/
def nonSparseQuadratic (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Definitional equality for `nonSparseQuadratic`. -/
lemma nonSparseQuadratic_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nonSparseQuadratic n x = ∑ i : Fin n, (x i) ^ 2 := by
  unfold nonSparseQuadratic
  rfl

/-- Paper specialization of `NonSparseQuadratic` with $n = 200$. -/
def paperNonSparseQuadratic : EuclideanSpace ℝ (Fin 200) → ℝ :=
  nonSparseQuadratic 200

/-- Definitional equality for `paperNonSparseQuadratic`. -/
lemma paperNonSparseQuadratic_def :
    paperNonSparseQuadratic = nonSparseQuadratic 200 := by
  unfold paperNonSparseQuadratic
  rfl

/-- `nonSparseQuadratic n x` equals the squared Euclidean norm $\|x\|_2^2$. -/
theorem nonSparseQuadratic_eq_norm_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nonSparseQuadratic n x = ‖x‖ ^ 2 := by
  rw [nonSparseQuadratic_def, EuclideanSpace.real_norm_sq_eq]

/-- `nonSparseQuadratic` is everywhere nonnegative. -/
theorem nonSparseQuadratic_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nonSparseQuadratic n x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `nonSparseQuadratic` vanishes at the origin. -/
@[simp]
theorem nonSparseQuadratic_zero (n : ℕ) :
    nonSparseQuadratic n 0 = 0 := by
  simp [nonSparseQuadratic_def]

/-- `nonSparseQuadratic n` has gradient $2 x$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_nonSparseQuadratic (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nonSparseQuadratic n) ((2 : ℝ) • x) x := by
  have heq : nonSparseQuadratic n = fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - 0‖ ^ 2 := by
    ext y
    rw [sub_zero, nonSparseQuadratic_eq_norm_sq]
  rw [heq]
  simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x

/-- Exact gradient formula `∇ (nonSparseQuadratic n) x = 2 • x`. -/
theorem gradient_nonSparseQuadratic (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (nonSparseQuadratic n) x = (2 : ℝ) • x :=
  (hasGradientAt_nonSparseQuadratic n x).gradient

/-- Non-sparsity witness for `paperNonSparseQuadratic`: at the all-ones vector,
$\|\nabla \mathrm{paperNonSparseQuadratic}(x_{\mathbf{1}})\|_0 = 200$. -/
theorem l0Norm_gradient_paperNonSparseQuadratic_ones :
    EuclideanSpace.l0Norm
      (∇ paperNonSparseQuadratic ((WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1))) = 200 := by
  classical
  rw [paperNonSparseQuadratic_def, gradient_nonSparseQuadratic,
    EuclideanSpace.l0Norm_smul_of_ne_zero (by norm_num), EuclideanSpace.l0Norm_def]
  have huniv : (Finset.univ.filter fun i : Fin 200 ↦
      ((WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ (1 : ℝ))) i ≠ 0) = Finset.univ := by
    ext i
    simp
  rw [huniv]
  simp

/-- Coordinate-order `MaxK` objective: the sum of squares of the top $k$ coordinates of $x$ sorted
in descending order of $x_i$. -/
noncomputable def maxKLiteral (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin k, (Tuple.descendingSort (WithLp.ofLp x) (Fin.castLE hk i)) ^ 2

/-- Definitional equality for `maxKLiteral`. -/
lemma maxKLiteral_def (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    maxKLiteral n k hk x =
      ∑ i : Fin k, (Tuple.descendingSort (WithLp.ofLp x) (Fin.castLE hk i)) ^ 2 := by
  unfold maxKLiteral
  rfl

/-- Magnitude-sorted `MaxK` objective: the sum of the $k$ largest squared coordinates $x_i^2$. -/
noncomputable def maxKAbs (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin k, Tuple.descendingSort (fun j ↦ (x j) ^ 2) (Fin.castLE hk i)

/-- Definitional equality for `maxKAbs`. -/
lemma maxKAbs_def (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    maxKAbs n k hk x =
      ∑ i : Fin k, Tuple.descendingSort (fun j ↦ (x j) ^ 2) (Fin.castLE hk i) := by
  unfold maxKAbs
  rfl

/-- Paper specialization of `MaxK` with $n = 200$ and $k = 20$. -/
noncomputable def paperMaxK : EuclideanSpace ℝ (Fin 200) → ℝ :=
  maxKLiteral 200 20 (by decide)

/-- Definitional equality for `paperMaxK`. -/
lemma paperMaxK_def :
    paperMaxK = maxKLiteral 200 20 (by decide) := by
  unfold paperMaxK
  rfl

/-- `maxKLiteral` is everywhere nonnegative. -/
theorem maxKLiteral_nonneg (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxKLiteral n k hk x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `maxKLiteral` vanishes at the origin. -/
@[simp]
theorem maxKLiteral_zero (n k : ℕ) (hk : k ≤ n) :
    maxKLiteral n k hk 0 = 0 := by
  have hconst : Tuple.descendingSort (0 : Fin n → ℝ) = 0 :=
    Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)
  rw [maxKLiteral_def]
  have hz : WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n)) = 0 := rfl
  rw [hz, hconst]
  simp

/-- `maxKAbs` is everywhere nonnegative. -/
theorem maxKAbs_nonneg (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxKAbs n k hk x := by
  rw [maxKAbs_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Tuple.descendingSort_apply]
  exact sq_nonneg _

/-- `maxKAbs` vanishes at the origin. -/
@[simp]
theorem maxKAbs_zero (n k : ℕ) (hk : k ≤ n) :
    maxKAbs n k hk 0 = 0 := by
  have hconst : Tuple.descendingSort (fun _ : Fin n ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)
  rw [maxKAbs_def]
  have hz : (fun j : Fin n ↦ ((0 : EuclideanSpace ℝ (Fin n)) j) ^ 2) = fun _ ↦ 0 := by
    ext j
    simp
  rw [hz, hconst]
  simp

/-- Every $k$-element subset sum of squared coordinates is bounded above by `maxKAbs n k hk x`. -/
theorem sum_finset_sq_le_maxKAbs {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (s : Finset (Fin n)) (hs : s.card = k) :
    ∑ i ∈ s, (x i) ^ 2 ≤ maxKAbs n k hk x := by
  rw [maxKAbs_def]
  exact Tuple.sum_finset_le_sum_descendingSort (fun j ↦ (x j) ^ 2) s hs hk

/-- `sparseQuadratic` is always bounded above by `maxKAbs`. -/
theorem sparseQuadratic_le_maxKAbs (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    sparseQuadratic n k hk x ≤ maxKAbs n k hk x := by
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
    simp
  have hsum : sparseQuadratic n k hk x = ∑ i ∈ s, (x i) ^ 2 := by
    rw [sparseQuadratic_def, Finset.sum_image]
    intro a _ b _ hab
    exact Fin.castLE_injective hk hab
  rw [hsum]
  exact sum_finset_sq_le_maxKAbs hk x s hs

/-- `maxKAbs` is bounded above by `nonSparseQuadratic`. -/
theorem maxKAbs_le_nonSparseQuadratic (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    maxKAbs n k hk x ≤ nonSparseQuadratic n x := by
  let e : Fin k ↪ Fin n :=
    (Fin.castLEEmb hk).trans (Tuple.sortDesc (fun j ↦ (x j) ^ 2)).toEmbedding
  have hsum : maxKAbs n k hk x = ∑ i ∈ Finset.univ.map e, (x i) ^ 2 := by
    rw [maxKAbs_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Tuple.descendingSort_apply]
    rfl
  rw [hsum, nonSparseQuadratic_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- `maxKLiteral` is bounded above by `nonSparseQuadratic`. -/
theorem maxKLiteral_le_nonSparseQuadratic (n k : ℕ) (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    maxKLiteral n k hk x ≤ nonSparseQuadratic n x := by
  let e : Fin k ↪ Fin n :=
    (Fin.castLEEmb hk).trans (Tuple.sortDesc (WithLp.ofLp x)).toEmbedding
  have hsum : maxKLiteral n k hk x = ∑ i ∈ Finset.univ.map e, (x i) ^ 2 := by
    rw [maxKLiteral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Tuple.descendingSort_apply]
    rfl
  rw [hsum, nonSparseQuadratic_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- On the nonnegative orthant, `maxKLiteral` and `maxKAbs` coincide. -/
theorem maxKLiteral_eq_maxKAbs_of_nonneg {n k : ℕ} (hk : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    maxKLiteral n k hk x = maxKAbs n k hk x := by
  let σ := Tuple.sortDesc (WithLp.ofLp x)
  have hanti : Antitone ((fun j : Fin n ↦ (x j) ^ 2) ∘ σ) := by
    intro i j hij
    have hle : WithLp.ofLp x (σ j) ≤ WithLp.ofLp x (σ i) := by
      simpa [σ, Tuple.descendingSort_apply] using
        Tuple.descendingSort_le_of_le (WithLp.ofLp x) hij
    exact pow_le_pow_left₀ (hx (σ j)) hle 2
  have hds : Tuple.descendingSort (fun j : Fin n ↦ (x j) ^ 2) =
      (fun j : Fin n ↦ (x j) ^ 2) ∘ σ :=
    (Tuple.comp_eq_descendingSort_iff_antitone.mpr hanti).symm
  rw [maxKLiteral_def, maxKAbs_def, hds]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Tuple.descendingSort_apply]
  rfl

private lemma descendingSort_sum_eventuallyEq_of_gap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    (f : Fin n → ℝ)
    (hgap : Tuple.descendingSort f ⟨k, hk⟩ < Tuple.descendingSort f ⟨k - 1, by omega⟩)
    (ψ : ℝ → ℝ) :
    ∃ (S : Finset (Fin n)) (δ : ℝ), S.card = k ∧ 0 < δ ∧
      ∀ g : Fin n → ℝ, (∀ i : Fin n, |g i - f i| < δ) →
        ∑ r : Fin k, ψ (Tuple.descendingSort g (Fin.castLE hk.le r)) = ∑ i ∈ S, ψ (g i) := by
  let tLo := Tuple.descendingSort f ⟨k, hk⟩
  let tHi := Tuple.descendingSort f ⟨k - 1, by omega⟩
  let m := (tLo + tHi) / 2
  let δ := (tHi - tLo) / 2
  have hδ : 0 < δ := by dsimp [δ, tLo, tHi]; linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ m < f i)
  have hS_eq : S = Finset.univ.image
      (fun r : Fin k ↦ Tuple.sortDesc f (Fin.castLE hk.le r)) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      let j := (Tuple.sortDesc f).symm i
      have hj_lt : (j : ℕ) < k := by
        by_contra hge
        push Not at hge
        have hle : Tuple.descendingSort f j ≤ tLo :=
          Tuple.antitone_descendingSort f (Fin.le_def.mpr hge)
        have hfj : Tuple.descendingSort f j = f i := by
          simp [j, Tuple.descendingSort_symm_apply]
        dsimp [m, tLo, tHi] at hi hle
        linarith
      exact ⟨⟨j, hj_lt⟩, by simp [j]⟩
    · rintro ⟨r, rfl⟩
      have hr_le : Fin.castLE hk.le r ≤ ⟨k - 1, by omega⟩ := by
        rw [Fin.le_def]
        change (r : ℕ) ≤ k - 1
        omega
      have hge : tHi ≤ Tuple.descendingSort f (Fin.castLE hk.le r) :=
        Tuple.antitone_descendingSort f hr_le
      rw [Tuple.descendingSort_apply] at hge
      dsimp [m, tLo, tHi] at hge ⊢
      linarith
  have hS_card : S.card = k := by
    rw [hS_eq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.castLE_injective hk.le ((Tuple.sortDesc f).injective hab)
  refine ⟨S, δ, hS_card, hδ, fun g hg ↦ ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ m < g i) = S := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgi := abs_lt.mp (hg i)
    by_cases hiS : i ∈ S
    · rw [hS_eq, Finset.mem_image] at hiS
      rcases hiS with ⟨r, _, rfl⟩
      have hr_le : Fin.castLE hk.le r ≤ ⟨k - 1, by omega⟩ := by
        rw [Fin.le_def]
        change (r : ℕ) ≤ k - 1
        omega
      have hge : tHi ≤ f (Tuple.sortDesc f (Fin.castLE hk.le r)) := by
        rw [← Tuple.descendingSort_apply f (Fin.castLE hk.le r)]
        exact Tuple.antitone_descendingSort f hr_le
      have h1 : m < f (Tuple.sortDesc f (Fin.castLE hk.le r)) := by
        dsimp [m, tLo, tHi] at hge ⊢
        linarith
      have h2 : m < g (Tuple.sortDesc f (Fin.castLE hk.le r)) := by
        dsimp [m, δ, tLo, tHi] at hge hgi ⊢
        linarith
      exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · have hi_not : ¬ m < f i := by simpa [S] using hiS
      let j := (Tuple.sortDesc f).symm i
      have hj_ge : k ≤ (j : ℕ) := by
        by_contra hlt
        push Not at hlt
        apply hiS
        rw [hS_eq, Finset.mem_image]
        exact ⟨⟨j, hlt⟩, Finset.mem_univ _, by simp [j]⟩
      have hle : f i ≤ tLo := by
        have hanti := Tuple.antitone_descendingSort f
          (Fin.le_def.mpr (show (⟨k, hk⟩ : Fin n).1 ≤ j.1 from hj_ge))
        rw [Tuple.descendingSort_symm_apply] at hanti
        exact hanti
      have h2 : ¬ m < g i := by
        dsimp [m, δ, tLo, tHi] at hle hgi ⊢
        linarith
      exact ⟨fun hm ↦ absurd hm h2, fun hm ↦ absurd hm hi_not⟩
  let e : Fin k ↪ Fin n :=
    (Fin.castLEEmb hk.le).trans (Tuple.sortDesc g).toEmbedding
  have he_mem : ∀ r : Fin k, e r ∈ S := fun r ↦ by
    have hlt : m < Tuple.descendingSort g (Fin.castLE hk.le r) := by
      rw [Tuple.lt_descendingSort_iff, hfilt, hS_card]
      exact r.isLt
    rw [← hfilt, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [e, Tuple.descendingSort_apply] using hlt⟩
  have himg : Finset.univ.image e = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      exact he_mem r
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
        hS_card]
  calc ∑ r : Fin k, ψ (Tuple.descendingSort g (Fin.castLE hk.le r))
      = ∑ r : Fin k, ψ (g (e r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [e, Tuple.descendingSort_apply]
    _ = ∑ i ∈ Finset.univ.image e, ψ (g i) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
    _ = ∑ i ∈ S, ψ (g i) := by rw [himg]

/-- Open-locus local quadratic representation for `maxKLiteral`: when the $k$-th and $(k+1)$-th
descendingly sorted coordinates at $x$ are strictly separated, `maxKLiteral` agrees on a
neighborhood of $x$ with a fixed $k$-element coordinate sum of squares. -/
theorem exists_finset_eventuallyEq_maxKLiteral_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (WithLp.ofLp x) ⟨k, hk⟩ <
      Tuple.descendingSort (WithLp.ofLp x) ⟨k - 1, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∀ᶠ y in 𝓝 x, maxKLiteral n k hk.le y = ∑ i ∈ S, (y i) ^ 2 := by
  obtain ⟨S, δ, hS_card, hδ, hcongr⟩ :=
    descendingSort_sum_eventuallyEq_of_gap hk1 hk (WithLp.ofLp x) hgap (fun t ↦ t ^ 2)
  refine ⟨S, hS_card, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [maxKLiteral_def]
  refine hcongr (WithLp.ofLp y) fun i ↦ ?_
  have hpi : |y i - x i| ≤ ‖y - x‖ := by
    simpa [PiLp.sub_apply] using (EuclideanSpace.abs_apply_le_pi_norm (y - x) i).trans
      (EuclideanSpace.pi_norm_le_norm (y - x))
  exact hpi.trans_lt (Metric.mem_ball.mp hy)

/-- On the strict-gap locus, `maxKLiteral` is differentiable at $x$ with gradient supported on a
$k$-element coordinate subset. -/
theorem hasGradientAt_maxKLiteral_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (WithLp.ofLp x) ⟨k, hk⟩ <
      Tuple.descendingSort (WithLp.ofLp x) ⟨k - 1, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = k ∧
      HasGradientAt (maxKLiteral n k hk.le) (∑ i ∈ S, EuclideanSpace.single i (2 * x i)) x := by
  obtain ⟨S, hS_card, hev⟩ := exists_finset_eventuallyEq_maxKLiteral_of_strictGap hk1 hk hgap
  exact ⟨S, hS_card, (hasGradientAt_sum_finset_sq S x).congr_of_eventuallyEq hev⟩

/-- On the strict-gap locus, `maxKLiteral` is differentiable at $x$. -/
theorem differentiableAt_maxKLiteral_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (WithLp.ofLp x) ⟨k, hk⟩ <
      Tuple.descendingSort (WithLp.ofLp x) ⟨k - 1, by omega⟩) :
    DifferentiableAt ℝ (maxKLiteral n k hk.le) x :=
  (hasGradientAt_maxKLiteral_of_strictGap hk1 hk hgap).choose_spec.2.differentiableAt

/-- On the strict-gap locus, `maxKLiteral` has gradient sparsity $\|\nabla f(x)\|_0 \le k$. -/
theorem l0Norm_gradient_maxKLiteral_le_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (WithLp.ofLp x) ⟨k, hk⟩ <
      Tuple.descendingSort (WithLp.ofLp x) ⟨k - 1, by omega⟩) :
    EuclideanSpace.l0Norm (∇ (maxKLiteral n k hk.le) x) ≤ k := by
  obtain ⟨S, hS_card, hg⟩ := hasGradientAt_maxKLiteral_of_strictGap hk1 hk hgap
  rw [hg.gradient]
  exact (l0Norm_sum_single_le S (fun i ↦ 2 * x i)).trans_eq hS_card

/-- Paper specialization ($n = 200, k = 20$) of strict-gap gradient sparsity for `paperMaxK`:
$\|\nabla \mathrm{paperMaxK}(x)\|_0 \le 20$. -/
theorem l0Norm_gradient_paperMaxK_le_of_strictGap {x : EuclideanSpace ℝ (Fin 200)}
    (hgap : Tuple.descendingSort (WithLp.ofLp x) ⟨20, by decide⟩ <
      Tuple.descendingSort (WithLp.ofLp x) ⟨19, by decide⟩) :
    EuclideanSpace.l0Norm (∇ paperMaxK x) ≤ 20 := by
  rw [paperMaxK_def]
  exact l0Norm_gradient_maxKLiteral_le_of_strictGap (n := 200) (k := 20)
    (by decide) (by decide) hgap

/-- Concrete strict-gap non-vacuity witness for `paperMaxK` on $\mathbb{R}^{200}$: the vector
with coordinates $0, \dots, 19$ equal to $1$ and $20, \dots, 199$ equal to $0$ satisfies the strict
$20$-vs-$21$ sorted-entry gap and has $\|\nabla \mathrm{paperMaxK}(x_0)\|_0 \le 20$. -/
theorem l0Norm_gradient_paperMaxK_topTwenty_le :
    Tuple.descendingSort
        (WithLp.ofLp ((WithLp.equiv 2 (Fin 200 → ℝ)).symm
          (fun j : Fin 200 ↦ if j.val < 20 then (1 : ℝ) else 0))) ⟨20, by decide⟩ <
      Tuple.descendingSort
        (WithLp.ofLp ((WithLp.equiv 2 (Fin 200 → ℝ)).symm
          (fun j : Fin 200 ↦ if j.val < 20 then (1 : ℝ) else 0))) ⟨19, by decide⟩ ∧
      EuclideanSpace.l0Norm
        (∇ paperMaxK ((WithLp.equiv 2 (Fin 200 → ℝ)).symm
          (fun j : Fin 200 ↦ if j.val < 20 then (1 : ℝ) else 0))) ≤ 20 := by
  let v : Fin 200 → ℝ := fun j : Fin 200 ↦ if j.val < 20 then (1 : ℝ) else 0
  have hanti : Antitone v := by
    intro i j hij
    dsimp only [v]
    split_ifs with hj hi hi
    · exact le_rfl
    · exfalso; exact hi (Nat.lt_of_le_of_lt (Fin.le_def.mp hij) hj)
    · norm_num
    · exact le_rfl
  have hsort : Tuple.descendingSort
      (WithLp.ofLp ((WithLp.equiv 2 (Fin 200 → ℝ)).symm v)) = v :=
    Tuple.descendingSort_eq_self_iff_antitone.mpr hanti
  have hgap : Tuple.descendingSort
      (WithLp.ofLp ((WithLp.equiv 2 (Fin 200 → ℝ)).symm v)) ⟨20, by decide⟩ <
      Tuple.descendingSort
        (WithLp.ofLp ((WithLp.equiv 2 (Fin 200 → ℝ)).symm v)) ⟨19, by decide⟩ := by
    rw [hsort]
    dsimp only [v]
    norm_num
  exact ⟨hgap, l0Norm_gradient_paperMaxK_le_of_strictGap hgap⟩

/-- Open-locus local quadratic representation for `maxKAbs`: when the $k$-th and $(k+1)$-th
largest squared coordinates at $x$ are strictly separated, `maxKAbs` agrees on a neighborhood of $x$
with a fixed $k$-element coordinate sum of squares. -/
theorem exists_finset_eventuallyEq_maxKAbs_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k, hk⟩ <
      Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k - 1, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∀ᶠ y in 𝓝 x, maxKAbs n k hk.le y = ∑ i ∈ S, (y i) ^ 2 := by
  obtain ⟨S, δ, hS_card, hδ, hcongr⟩ :=
    descendingSort_sum_eventuallyEq_of_gap hk1 hk (fun j ↦ (x j) ^ 2) hgap id
  refine ⟨S, hS_card, ?_⟩
  have hev_coord : ∀ i : Fin n,
      ∀ᶠ y in 𝓝 x, |(y i) ^ 2 - (x i) ^ 2| < δ := fun i ↦ by
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |(y i) ^ 2 - (x i) ^ 2|) x := by
      have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      exact ((hcoord.pow 2).sub continuous_const).abs.continuousAt
    exact hcont.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [Filter.eventually_all.mpr hev_coord] with y hy
  rw [maxKAbs_def]
  simpa only [id_eq] using hcongr (fun j ↦ (y j) ^ 2) hy

/-- On the strict-gap locus, `maxKAbs` is differentiable at $x$ with gradient supported on a
$k$-element coordinate subset. -/
theorem hasGradientAt_maxKAbs_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k, hk⟩ <
      Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k - 1, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = k ∧
      HasGradientAt (maxKAbs n k hk.le) (∑ i ∈ S, EuclideanSpace.single i (2 * x i)) x := by
  obtain ⟨S, hS_card, hev⟩ := exists_finset_eventuallyEq_maxKAbs_of_strictGap hk1 hk hgap
  exact ⟨S, hS_card, (hasGradientAt_sum_finset_sq S x).congr_of_eventuallyEq hev⟩

/-- On the strict-gap locus, `maxKAbs` is differentiable at $x$. -/
theorem differentiableAt_maxKAbs_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k, hk⟩ <
      Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k - 1, by omega⟩) :
    DifferentiableAt ℝ (maxKAbs n k hk.le) x :=
  (hasGradientAt_maxKAbs_of_strictGap hk1 hk hgap).choose_spec.2.differentiableAt

/-- On the strict-gap locus, `maxKAbs` has gradient sparsity $\|\nabla f(x)\|_0 \le k$. -/
theorem l0Norm_gradient_maxKAbs_le_of_strictGap {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hgap : Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k, hk⟩ <
      Tuple.descendingSort (fun j ↦ (x j) ^ 2) ⟨k - 1, by omega⟩) :
    EuclideanSpace.l0Norm (∇ (maxKAbs n k hk.le) x) ≤ k := by
  obtain ⟨S, hS_card, hg⟩ := hasGradientAt_maxKAbs_of_strictGap hk1 hk hgap
  rw [hg.gradient]
  exact (l0Norm_sum_single_le S (fun i ↦ 2 * x i)).trans_eq hS_card

private lemma not_differentiableAt_of_directional_slope_ne {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ v : EuclideanSpace ℝ (Fin n))
    {d₁ d₂ : ℝ} (hne : d₁ ≠ d₂)
    (h1 : HasDerivWithinAt (fun t : ℝ ↦ f (x₀ + t • v)) d₁ (Set.Ioi 0) 0)
    (h2 : HasDerivWithinAt (fun t : ℝ ↦ f (x₀ + t • v)) d₂ (Set.Iio 0) 0) :
    ¬ DifferentiableAt ℝ f x₀ := by
  intro hf
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hf' : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • v)) (fderiv ℝ f x₀ v) 0 := by
    simpa [Function.comp_def] using hf'.comp_hasDerivAt (0 : ℝ) hline
  have hd1 : fderiv ℝ f x₀ v = d₁ :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (h1.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hd2 : fderiv ℝ f x₀ v = d₂ :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Iio 0))
  exact hne (hd1.symm.trans hd2)

private lemma descendingSort_ite_zero_of_ge {n : ℕ} [NeZero n] {a c : ℝ} (hle : c ≤ a) :
    Tuple.descendingSort (fun j : Fin n ↦ if j = 0 then a else c) =
      fun j : Fin n ↦ if j = 0 then a else c := by
  rw [Tuple.descendingSort_eq_self_iff_antitone]
  intro i j hij
  dsimp only
  split_ifs with hj hi hi
  · exact le_rfl
  · exfalso; exact hi (le_antisymm (hij.trans (hj ▸ le_rfl)) (Fin.zero_le _))
  · exact hle
  · exact le_rfl

private lemma descendingSort_ite_zero_of_le {n k : ℕ} [NeZero n] (hk : k < n) {a c : ℝ}
    (hle : a ≤ c) (i : Fin k) :
    Tuple.descendingSort (fun j : Fin n ↦ if j = 0 then a else c)
      (Fin.castLE hk.le i) = c := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap 0 last
  have hcomp : (fun j : Fin n ↦ if j = 0 then a else c) ∘ σ =
      fun j : Fin n ↦ if j = last then a else c := by
    ext j
    simp only [Function.comp_apply, σ]
    have hiff : Equiv.swap 0 last j = 0 ↔ j = last := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    by_cases hj : j = last
    · simp [hj]
    · have hne : Equiv.swap 0 last j ≠ 0 := fun h ↦ hj (hiff.mp h)
      simp [hj, hne]
  have hanti : Antitone ((fun j : Fin n ↦ if j = 0 then a else c) ∘ σ) := by
    rw [hcomp]
    intro p q hpq
    dsimp only
    split_ifs with hq hp hp
    · exact le_rfl
    · exact hle
    · exfalso
      exact hq (Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt q.isLt)
        ((Fin.val_eq_of_eq hp) ▸ Fin.le_def.mp hpq)))
    · exact le_rfl
  rw [← Tuple.comp_eq_descendingSort_iff_antitone.mpr hanti, hcomp]
  have hne : Fin.castLE hk.le i ≠ last := fun h ↦ by
    have hval := congrArg Fin.val h
    simp [last] at hval
    omega
  simp [hne]

private lemma sum_castLE_ite_zero {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k ≤ n) (a c : ℝ) :
    ∑ i : Fin k, (if Fin.castLE hkn i = (0 : Fin n) then a else c) =
      a + ((k - 1 : ℕ) : ℝ) * c := by
  let i0 : Fin k := ⟨0, hk0⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : Fin.castLE hkn i0 = (0 : Fin n) := rfl
  have hrest : ∑ i ∈ Finset.univ.erase i0,
      (if Fin.castLE hkn i = (0 : Fin n) then a else c) = ((k - 1 : ℕ) : ℝ) * c := by
    have hterm : ∀ i ∈ Finset.univ.erase i0,
        (if Fin.castLE hkn i = (0 : Fin n) then a else c) = c := fun i hi ↦ by
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hne0 : Fin.castLE hkn i ≠ (0 : Fin n) := fun h ↦
        hne (Fin.ext (by simpa [i0] using congrArg Fin.val h))
      exact ite_eq_right hne0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hi0, ite_eq_left rfl, hrest]

/-- Tie-point non-differentiability witness for `maxKLiteral`: for every $0 < k < n$,
`maxKLiteral n k hk` is not differentiable at the all-ones vector. -/
theorem not_differentiableAt_maxKLiteral_ones {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ¬ DifferentiableAt ℝ (maxKLiteral n k hkn.le)
      ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)) := by
  have hn : NeZero n := ⟨by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  refine not_differentiableAt_of_directional_slope_ne x₀ e₀ (d₁ := 2) (d₂ := 0) (by norm_num) ?_ ?_
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 + ((k - 1 : ℕ) : ℝ) * 1) 2 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
      simpa using h1.add_const (((k - 1 : ℕ) : ℝ) * 1)
    refine hderiv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hfun : WithLp.ofLp (x₀ + t • e₀) = fun j : Fin n ↦ if j = 0 then 1 + t else 1 := by
        ext j
        simp [x₀, e₀, PiLp.single_apply]
        split_ifs <;> ring
      rw [maxKLiteral_def, hfun, descendingSort_ite_zero_of_ge (by linarith)]
      have hsq : ∀ j : Fin k,
          (if Fin.castLE hkn.le j = (0 : Fin n) then 1 + t else 1) ^ 2 =
            if Fin.castLE hkn.le j = (0 : Fin n) then (1 + t) ^ 2 else 1 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hsq]
      exact sum_castLE_ite_zero hk0 hkn.le ((1 + t) ^ 2) 1
    · have h0 : x₀ + (0 : ℝ) • e₀ = x₀ := by simp
      rw [h0, maxKLiteral_def]
      have hx0 : WithLp.ofLp x₀ = fun _ : Fin n ↦ (1 : ℝ) := by ext j; simp [x₀]
      rw [hx0, Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, add_zero]
      exact_mod_cast (Nat.add_sub_cancel' hk0).symm
  · have hderiv : HasDerivAt (fun _ : ℝ ↦ (k : ℝ)) 0 0 := hasDerivAt_const 0 (k : ℝ)
    refine hderiv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_neg : t < 0 := ht
      have hfun : WithLp.ofLp (x₀ + t • e₀) = fun j : Fin n ↦ if j = 0 then 1 + t else 1 := by
        ext j
        simp [x₀, e₀, PiLp.single_apply]
        split_ifs <;> ring
      rw [maxKLiteral_def, hfun]
      have hterm : ∀ i : Fin k,
          (Tuple.descendingSort (fun j : Fin n ↦ if j = 0 then 1 + t else 1)
            (Fin.castLE hkn.le i)) ^ 2 = 1 := fun i ↦ by
        rw [descendingSort_ite_zero_of_le hkn (by linarith) i, one_pow]
      simp [hterm]
    · have h0 : x₀ + (0 : ℝ) • e₀ = x₀ := by simp
      rw [h0, maxKLiteral_def]
      have hx0 : WithLp.ofLp x₀ = fun _ : Fin n ↦ (1 : ℝ) := by ext j; simp [x₀]
      rw [hx0, Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)]
      simp

/-- Tie-point non-differentiability witness for `maxKAbs`: for every $0 < k < n$,
`maxKAbs n k hk` is not differentiable at the all-ones vector. -/
theorem not_differentiableAt_maxKAbs_ones {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ¬ DifferentiableAt ℝ (maxKAbs n k hkn.le)
      ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)) := by
  have hn : NeZero n := ⟨by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  refine not_differentiableAt_of_directional_slope_ne x₀ e₀ (d₁ := 2) (d₂ := 0) (by norm_num) ?_ ?_
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 + ((k - 1 : ℕ) : ℝ) * 1) 2 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
      simpa using h1.add_const (((k - 1 : ℕ) : ℝ) * 1)
    refine hderiv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hfun : (fun j : Fin n ↦ ((x₀ + t • e₀) j) ^ 2) =
          fun j : Fin n ↦ if j = 0 then (1 + t) ^ 2 else 1 := by
        ext j
        simp [x₀, e₀, PiLp.single_apply]
        split_ifs <;> ring
      rw [maxKAbs_def, hfun, descendingSort_ite_zero_of_ge (by nlinarith)]
      exact sum_castLE_ite_zero hk0 hkn.le ((1 + t) ^ 2) 1
    · have h0 : x₀ + (0 : ℝ) • e₀ = x₀ := by simp
      rw [h0, maxKAbs_def]
      have hx0 : (fun j : Fin n ↦ (x₀ j) ^ 2) = fun _ : Fin n ↦ (1 : ℝ) := by ext j; simp [x₀]
      rw [hx0, Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        add_zero]
      exact_mod_cast (Nat.add_sub_cancel' hk0).symm
  · have hderiv : HasDerivAt (fun _ : ℝ ↦ (k : ℝ)) 0 0 := hasDerivAt_const 0 (k : ℝ)
    refine hderiv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
      have hfun : (fun j : Fin n ↦ ((x₀ + t • e₀) j) ^ 2) =
          fun j : Fin n ↦ if j = 0 then (1 + t) ^ 2 else 1 := by
        ext j
        simp [x₀, e₀, PiLp.single_apply]
        split_ifs <;> ring
      rw [maxKAbs_def, hfun]
      have hle : (1 + t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hterm : ∀ i : Fin k,
          Tuple.descendingSort (fun j : Fin n ↦ if j = 0 then (1 + t) ^ 2 else 1)
            (Fin.castLE hkn.le i) = 1 := fun i ↦
        descendingSort_ite_zero_of_le hkn hle i
      simp [hterm]
    · have h0 : x₀ + (0 : ℝ) • e₀ = x₀ := by simp
      rw [h0, maxKAbs_def]
      have hx0 : (fun j : Fin n ↦ (x₀ j) ^ 2) = fun _ : Fin n ↦ (1 : ℝ) := by ext j; simp [x₀]
      rw [hx0, Tuple.descendingSort_eq_self_iff_antitone.mpr (fun _ _ _ ↦ le_rfl)]
      simp

/-- Paper specialization ($n = 200, k = 20$) of the tie-point non-differentiability witness for
`paperMaxK`. -/
theorem not_differentiableAt_paperMaxK_ones :
    ¬ DifferentiableAt ℝ paperMaxK ((WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1)) := by
  rw [paperMaxK_def]
  exact not_differentiableAt_maxKLiteral_ones (n := 200) (k := 20) (by decide) (by decide)

end TestProblems

/-! ### Part C: Performance Profiles and PyCUTEst Benchmark Table -/

section PerformanceProfiles

/-- The five benchmarked comparison-based optimization solvers (`scobo`, `signOPT`, `gld`,
`cmaES`, `stp`). -/
inductive CBOSolver
  | scobo
  | signOPT
  | gld
  | cmaES
  | stp
  deriving DecidableEq

/-- Finite enumeration of the five benchmarked CBO solvers. -/
instance instFintypeCBOSolver : Fintype CBOSolver where
  elems := {.scobo, .signOPT, .gld, .cmaES, .stp}
  complete x := by cases x <;> simp

/-- There are five benchmarked CBO solvers in `CBOSolver`. -/
theorem card_cboSolver : Fintype.card CBOSolver = 5 := by
  decide

/-- The 22 PyCUTEst benchmark problem names and their ambient dimensions. -/
def pyCUTEstDimensions : Fin 22 → String × ℕ :=
  ![("CHNROSNB", 50), ("CHNRSNBM", 50), ("ERRINROS", 50), ("ERRINRSM", 50),
    ("HILBERTB", 10), ("QING", 100), ("LUKSAN11LS", 100), ("LUKSAN12LS", 98),
    ("LUKSAN13LS", 98), ("LUKSAN14LS", 98), ("LUKSAN15LS", 100), ("LUKSAN16LS", 100),
    ("LUKSAN17LS", 100), ("LUKSAN21LS", 100), ("LUKSAN22LS", 100), ("MANCINO", 100),
    ("STRTCHDV", 10), ("SENSORS", 100), ("VANDANMSLS", 22), ("WATSON", 12),
    ("TRIGON1", 10), ("TRIGON2", 10)]

/-- Every PyCUTEst benchmark problem in `pyCUTEstDimensions` has ambient dimension in
$[10, 100]$. -/
theorem pyCUTEstDimensions_bounds :
    ∀ i : Fin 22, 10 ≤ (pyCUTEstDimensions i).2 ∧ (pyCUTEstDimensions i).2 ≤ 100 := by
  intro i
  fin_cases i <;> decide

/-- Function-value PyCUTEst performance-profile success criterion: iterate $x_k$ succeeds relative
to initial point $x_0$ when $f(x_k) \le 0.05\,f(x_0)$. -/
def funcSuccessCriterion {E : Type*} (f : E → ℝ) (x₀ xk : E) : Prop :=
  f xk ≤ (1 / 20 : ℝ) * f x₀

/-- Definitional characterization of `funcSuccessCriterion`. -/
@[simp]
theorem funcSuccessCriterion_def {E : Type*} (f : E → ℝ) (x₀ xk : E) :
    funcSuccessCriterion f x₀ xk ↔ f xk ≤ (1 / 20 : ℝ) * f x₀ :=
  Iff.rfl

/-- Any point with nonpositive objective value satisfies `funcSuccessCriterion` against itself. -/
theorem funcSuccessCriterion_self_of_nonpos {E : Type*} {f : E → ℝ} {x₀ : E} (hx₀ : f x₀ ≤ 0) :
    funcSuccessCriterion f x₀ x₀ := by
  rw [funcSuccessCriterion_def]
  linarith

/-- Positive scalar rescaling of the objective preserves `funcSuccessCriterion`. -/
theorem funcSuccessCriterion_smul_pos {E : Type*} {f : E → ℝ} {x₀ xk : E} {c : ℝ} (hc : 0 < c) :
    funcSuccessCriterion (fun x ↦ c * f x) x₀ xk ↔ funcSuccessCriterion f x₀ xk := by
  rw [funcSuccessCriterion_def, funcSuccessCriterion_def]
  constructor <;> intro h <;> nlinarith

/-- Gradient-norm PyCUTEst performance-profile success criterion: iterate $x_k$ succeeds relative
to initial point $x_0$ when $\|\nabla f(x_k)\|_2 \le 0.05\,\|\nabla f(x_0)\|_2$. -/
noncomputable def gradSuccessCriterion {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xk : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖∇ f xk‖ ≤ (1 / 20 : ℝ) * ‖∇ f x₀‖

/-- Definitional characterization of `gradSuccessCriterion`. -/
@[simp]
theorem gradSuccessCriterion_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ xk : EuclideanSpace ℝ (Fin n)) :
    gradSuccessCriterion f x₀ xk ↔ ‖∇ f xk‖ ≤ (1 / 20 : ℝ) * ‖∇ f x₀‖ :=
  Iff.rfl

/-- The global minimizer $0$ satisfies `gradSuccessCriterion` for `paperNonSparseQuadratic`
starting from the all-ones vector. -/
theorem gradSuccessCriterion_zero_of_isMinOn_paperNonSparseQuadratic :
    gradSuccessCriterion paperNonSparseQuadratic
      ((WithLp.equiv 2 (Fin 200 → ℝ)).symm (fun _ ↦ 1)) 0 := by
  rw [gradSuccessCriterion_def, paperNonSparseQuadratic_def, gradient_nonSparseQuadratic,
    gradient_nonSparseQuadratic, smul_zero, norm_zero]
  positivity

/-- Solved-within-$\tau$ characterization of `MonotoneEquation.perfRatio`: under positive solver
costs, $r_{p, s} \le \tau$ holds if and only if solver $s$ solves $p$ with cost at most
$\tau \cdot \min_{s' \in S} t_{p, s'}$. -/
theorem perfRatio_le_coe_iff {σ ι : Type*} {S : Finset σ} {solves : σ → ι → Prop}
    {cost : σ → ι → ℝ} {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) (τ : ℝ) :
    MonotoneEquation.perfRatio S solves cost s p ≤ (τ : WithTop ℝ) ↔
      solves s p ∧ cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p := by
  by_cases hsol : solves s p
  · have hm_pos := MonotoneEquation.minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos
    rw [MonotoneEquation.perfRatio_of_solves S solves cost hsol, WithTop.coe_le_coe,
      div_le_iff₀ hm_pos]
    exact ⟨fun h ↦ ⟨hsol, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · rw [MonotoneEquation.perfRatio_eq_top_of_not_solves S solves cost hsol]
    simp [hsol]

/-- Solved-within-$\tau$ formula for `MonotoneEquation.perfProfile`: when all solver costs on $P$
are positive and $s \in S$, $\rho_s(\tau)$ is the proportion of problems in $P$ solved by $s$ with
cost at most $\tau \cdot \min_{s' \in S} t_{p, s'}$. -/
theorem perfProfile_eq_card_filter_solves_le {σ ι : Type*} {S : Finset σ} {P : Finset ι}
    {solves : σ → ι → Prop} {cost : σ → ι → ℝ} {s : σ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p) (τ : ℝ)
    [DecidablePred (fun p ↦ solves s p ∧
      cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p)] :
    MonotoneEquation.perfProfile S P solves cost s τ =
      ((P.filter (fun p ↦ solves s p ∧
        cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p)).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [MonotoneEquation.perfProfile_def]
  have hfilt : P.filter (fun p ↦ MonotoneEquation.perfRatio S solves cost s p ≤ (τ : WithTop ℝ)) =
      P.filter (fun p ↦ solves s p ∧
        cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p) := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    exact perfRatio_le_coe_iff hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol') τ
  rw [hfilt]

section CBOSolverBridges

variable {ι : Type*} (S : Finset CBOSolver) (P : Finset ι)
  (solves : CBOSolver → ι → Prop) (cost : CBOSolver → ι → ℝ)

/-- Performance profiles for `CBOSolver` are everywhere nonnegative. -/
theorem cboPerfProfile_nonneg (s : CBOSolver) (τ : ℝ) :
    0 ≤ MonotoneEquation.perfProfile S P solves cost s τ :=
  MonotoneEquation.perfProfile_nonneg S P solves cost s τ

/-- Performance profiles for `CBOSolver` are bounded above by $1$. -/
theorem cboPerfProfile_le_one (s : CBOSolver) (τ : ℝ) :
    MonotoneEquation.perfProfile S P solves cost s τ ≤ 1 :=
  MonotoneEquation.perfProfile_le_one S P solves cost s τ

/-- Performance profiles for `CBOSolver` take values in $[0, 1]$. -/
theorem cboPerfProfile_mem_Icc (s : CBOSolver) (τ : ℝ) :
    MonotoneEquation.perfProfile S P solves cost s τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cboPerfProfile_nonneg S P solves cost s τ, cboPerfProfile_le_one S P solves cost s τ⟩

/-- Performance profiles for `CBOSolver` are monotone on $[1, \infty)$. -/
theorem cboPerfProfile_monotoneOn_Ici (s : CBOSolver) :
    MonotoneOn (MonotoneEquation.perfProfile S P solves cost s) (Set.Ici 1) :=
  (MonotoneEquation.perfProfile_mono S P solves cost s).monotoneOn _

/-- At $\tau = 1$, the `CBOSolver` performance profile equals the win fraction among problems in
$P$. -/
theorem cboPerfProfile_one_eq {s : CBOSolver} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p)
    [DecidablePred (fun p ↦ solves s p ∧
      cost s p = MonotoneEquation.minSolverCost S solves cost p)] :
    MonotoneEquation.perfProfile S P solves cost s 1 =
      ((P.filter (fun p ↦ solves s p ∧
        cost s p = MonotoneEquation.minSolverCost S solves cost p)).card : ℝ) /
        (P.card : ℝ) :=
  MonotoneEquation.perfProfile_one_eq S P solves cost hs hpos

/-- Solved-within-$\tau$ characterization of `CBOSolver` performance profiles. -/
theorem cboPerfProfile_eq_card_filter_solves_le {s : CBOSolver} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p) (τ : ℝ)
    [DecidablePred (fun p ↦ solves s p ∧
      cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p)] :
    MonotoneEquation.perfProfile S P solves cost s τ =
      ((P.filter (fun p ↦ solves s p ∧
        cost s p ≤ τ * MonotoneEquation.minSolverCost S solves cost p)).card : ℝ) /
        (P.card : ℝ) :=
  perfProfile_eq_card_filter_solves_le hs hpos τ

end CBOSolverBridges

/-- Sample two-problem solve predicate for `CBOSolver`: every solver except `stp` solves both
problems, while `stp` solves only problem `0`. -/
def cboSampleSolves (s : CBOSolver) (p : Fin 2) : Prop :=
  s ≠ .stp ∨ p = 0

/-- Sample positive oracle-query cost table over `CBOSolver × Fin 2`. -/
def cboSampleCost (s : CBOSolver) (p : Fin 2) : ℝ :=
  if p = 0 then
    match s with
    | .scobo => 10
    | .gld => 20
    | .signOPT => 25
    | .cmaES => 30
    | .stp => 40
  else
    match s with
    | .gld => 15
    | .scobo => 30
    | .signOPT => 45
    | .cmaES => 60
    | .stp => 50

/-- Every entry of `cboSampleCost` is strictly positive. -/
theorem cboSampleCost_pos (s : CBOSolver) (p : Fin 2) : 0 < cboSampleCost s p := by
  cases s <;> fin_cases p <;> norm_num [cboSampleCost]

private lemma minSolverCost_cboSample_zero :
    MonotoneEquation.minSolverCost (Finset.univ : Finset CBOSolver)
      cboSampleSolves cboSampleCost 0 = 10 := by
  refine le_antisymm ?_
    (MonotoneEquation.le_minSolverCost _ _ _ ⟨.scobo, Finset.mem_univ _, Or.inr rfl⟩
      fun s _ _ ↦ by cases s <;> norm_num [cboSampleCost])
  simpa [cboSampleCost] using MonotoneEquation.minSolverCost_le
    (Finset.univ : Finset CBOSolver) cboSampleSolves cboSampleCost
    (s := CBOSolver.scobo) (p := (0 : Fin 2)) (Finset.mem_univ _) (Or.inr rfl)

private lemma minSolverCost_cboSample_one :
    MonotoneEquation.minSolverCost (Finset.univ : Finset CBOSolver)
      cboSampleSolves cboSampleCost 1 = 15 := by
  refine le_antisymm ?_
    (MonotoneEquation.le_minSolverCost _ _ _
      ⟨.gld, Finset.mem_univ _, Or.inl (by decide)⟩
      fun s _ hsol ↦ by cases s <;> norm_num [cboSampleCost] at hsol ⊢)
  simpa [cboSampleCost] using MonotoneEquation.minSolverCost_le
    (Finset.univ : Finset CBOSolver) cboSampleSolves cboSampleCost
    (s := CBOSolver.gld) (p := (1 : Fin 2)) (Finset.mem_univ _) (Or.inl (by decide))

/-- Concrete `CBOSolver` performance-profile witness evaluating win fractions at $\tau = 1$ and
robustness fractions at $\tau = 2, 4$ for `scobo`, `gld`, and `stp`. -/
theorem cboSample_perfProfile_witness :
    MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .scobo 1 = 1 / 2 ∧
      MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .scobo 2 = 1 ∧
      MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .gld 1 = 1 / 2 ∧
      MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .gld 2 = 1 ∧
      MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .stp 1 = 0 ∧
      MonotoneEquation.perfProfile Finset.univ Finset.univ
        cboSampleSolves cboSampleCost .stp 4 = 1 / 2 := by
  classical
  have hpos : ∀ s' ∈ (Finset.univ : Finset CBOSolver), ∀ p ∈ (Finset.univ : Finset (Fin 2)),
      cboSampleSolves s' p → 0 < cboSampleCost s' p := fun s' _ p _ _ ↦ cboSampleCost_pos s' p
  rw [cboPerfProfile_one_eq _ _ _ _ (Finset.mem_univ _) hpos,
    cboPerfProfile_eq_card_filter_solves_le _ _ _ _ (Finset.mem_univ _) hpos 2,
    cboPerfProfile_one_eq _ _ _ _ (Finset.mem_univ _) hpos,
    cboPerfProfile_eq_card_filter_solves_le _ _ _ _ (Finset.mem_univ _) hpos 2,
    cboPerfProfile_one_eq _ _ _ _ (Finset.mem_univ _) hpos,
    cboPerfProfile_eq_card_filter_solves_le _ _ _ _ (Finset.mem_univ _) hpos 4]
  have hf_scobo1 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .scobo p ∧ cboSampleCost .scobo p =
        MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) = {0} := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero,
      minSolverCost_cboSample_one]
  have hf_scobo2 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .scobo p ∧ cboSampleCost .scobo p ≤
        2 * MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) =
      Finset.univ := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero,
      minSolverCost_cboSample_one]; norm_num
  have hf_gld1 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .gld p ∧ cboSampleCost .gld p =
        MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) = {1} := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero,
      minSolverCost_cboSample_one]
  have hf_gld2 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .gld p ∧ cboSampleCost .gld p ≤
        2 * MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) =
      Finset.univ := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero,
      minSolverCost_cboSample_one]; norm_num
  have hf_stp1 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .stp p ∧ cboSampleCost .stp p =
        MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) = ∅ := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero]
  have hf_stp4 : (Finset.univ : Finset (Fin 2)).filter
      (fun p ↦ cboSampleSolves .stp p ∧ cboSampleCost .stp p ≤
        4 * MonotoneEquation.minSolverCost Finset.univ cboSampleSolves cboSampleCost p) = {0} := by
    ext p
    fin_cases p <;> simp [cboSampleSolves, cboSampleCost, minSolverCost_cboSample_zero]; norm_num
  rw [hf_scobo1, hf_scobo2, hf_gld1, hf_gld2, hf_stp1, hf_stp4]
  norm_num

end PerformanceProfiles

end Papers.arxiv_2210_05824
