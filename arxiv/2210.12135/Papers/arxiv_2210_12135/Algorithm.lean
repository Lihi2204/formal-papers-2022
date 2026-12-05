module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Mueller, Shuchin Aeron, James M.
   Murphy, Abiy Tasissa, "Geometric Sparse Coding in Wasserstein Space", arXiv:2210.12135 (v1),
   https://arxiv.org/abs/2210.12135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12135.Objectives

/-!
# Fixed-Support Measures, Entropic Gibbs Kernel, and the GeoSWDL Algorithm

This module formalizes Section 4 ("Proposed Algorithm") of Marshall Mueller, Shuchin Aeron,
James M. Murphy, and Abiy Tasissa, *"Geometric Sparse Coding in Wasserstein Space"*
(`arXiv:2210.12135v1`), proved entirely under standard Lean axioms:

1. **Shared fixed support** (`fixedSupportMeasure`): discrete probability measures
   $\mu = \sum_{i=1}^N a_i \delta_{\mathbf{x}_i}$ supported on a fixed finite point cloud
   $\{\mathbf{x}_i\}_{i=1}^N \subset \mathbb{R}^d$, proving probability-measure validity,
   finite $p$-th moments for every exponent $p \in [0, \infty]$, Dirac vertex evaluation,
   singleton mass recovery, and injectivity on nonnegative weight vectors when the support
   points are distinct.
2. **Pairwise squared Euclidean cost matrix and Gibbs kernel** (`pairwiseCostMatrix`,
   `gibbsKernel`): the upfront cost matrix $C_{ij} = \|\mathbf{x}_i - \mathbf{x}_j\|_2^2$
   (including its identification with $W_2^2(\delta_{\mathbf{x}_i}, \delta_{\mathbf{x}_j})$ and
   the exact formula $W_2^2(\mu, \delta_{\mathbf{x}_j}) = \sum_i a_i C_{ij}$) and the entropic
   regularization kernel $K_{ij} = \exp(-C_{ij} / \varepsilon)$ for $\varepsilon > 0$
   (positivity, unit diagonal, symmetry, upper bound by `1`, and monotonicity in $\varepsilon$).
3. **Fixed-support dictionaries and GeoSWDL iteration** (`fixedSupportDict`, `geoswdlStep`,
   `geoswdlParams`, `geoswdlOutput`, `geoswdlFixedSupportLoss`, `geoswdlRun`): formalization of
   Algorithm 1 (`alg:WDL-l`) with unconstrained matrix parameters
   $\boldsymbol{\alpha} \in \mathbb{R}^{m \times N}$ and
   $\boldsymbol{\beta} \in \mathbb{R}^{n \times m}$ mapped row-wise through `softmaxCoVRows`
   (resolving the minor pseudocode dimension swap in line 2 of `alg:WDL-l` relative to line 5).
   We prove that at every iteration $L$, every row of $\mathcal{D}^{(L)}$ and
   $\mathbf{\Lambda}^{(L)}$ is strictly positive and lies in the probability simplex, and every
   dictionary atom induces a finite-second-moment probability measure.
4. **Non-vacuity sanity check** (`exists_fin2_algorithm_benchmark`): an explicit
   $d = 1$, $N = 2$, $m = 2$, $n = 2$ instantiation verifying exact evaluations of
   `pairwiseCostMatrix`, `gibbsKernel`, `fixedSupportMeasure`, `geoswdlFixedSupportLoss`,
   `geoswdlOutput`, and `geoswdlRun`.

## Main declarations

- Fixed support: `fixedSupportMeasure`, `isProbabilityMeasure_fixedSupportMeasure`,
  `hasFiniteMoment_fixedSupportMeasure`, `fixedSupportMeasure_single`,
  `fixedSupportMeasure_apply_singleton`, `fixedSupportMeasure_injective`.
- Cost & Gibbs kernel: `pairwiseCostMatrix`, `pairwiseCostMatrix_eq_w2Sq_dirac`,
  `w2Sq_fixedSupportMeasure_dirac`, `gibbsKernel`, `gibbsKernel_pos`, `gibbsKernel_diag`,
  `gibbsKernel_isSymm`, `gibbsKernel_le_one`, `gibbsKernel_mono_eps`.
- GeoSWDL algorithm: `fixedSupportDict`, `fixedSupportDict_feasible`, `geoswdlStep`,
  `geoswdlParams`, `geoswdlOutput`, `geoswdlFixedSupportLoss`, `geoswdlRun`,
  `geoswdlOutput_mem_simplex`, `geoswdlRun_mem_simplex`.
- Non-vacuity benchmark: `exists_fin2_algorithm_benchmark`.

## Source correspondence

- `arxiv.tex`, Section 4 ("Proposed Algorithm", including
  Algorithm 1 `alg:WDL-l`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2210_12135

/-! ### 1. Shared Fixed Support Measures -/

section FixedSupport

/-- Discrete measure $\sum_{i=1}^N a_i \delta_{\mathbf{x}_i}$ supported on a fixed finite point
cloud `supp : Fin N → EuclideanSpace ℝ (Fin d)` with real weight vector `a`. -/
def fixedSupportMeasure {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (supp i)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».fixedSupportMeasure`. -/
theorem fixedSupportMeasure_def {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) :
    fixedSupportMeasure supp a = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (supp i) :=
  rfl

/-- Evaluation of `Papers.«arxiv-2210.12135».fixedSupportMeasure` on any set `s`. -/
@[simp]
theorem fixedSupportMeasure_apply {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    fixedSupportMeasure supp a s = ∑ i, ENNReal.ofReal (a i) * Measure.dirac (supp i) s := by
  simp [fixedSupportMeasure_def]

/-- Every fixed-support discrete measure is carried almost everywhere by `Set.range supp`. -/
theorem fixedSupportMeasure_ae_mem_range {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) :
    ∀ᵐ x ∂fixedSupportMeasure supp a, x ∈ Set.range supp := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x | x ∉ Set.range supp} :=
    (Set.finite_range supp).measurableSet.compl
  rw [fixedSupportMeasure_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.dirac_apply' (supp i) hmeas, Set.indicator_of_notMem, mul_zero]
  exact fun h ↦ h ⟨i, rfl⟩

/-- When `a ∈ simplex N`, `fixedSupportMeasure supp a` is a probability measure. -/
theorem isProbabilityMeasure_fixedSupportMeasure {d N : ℕ}
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) {a : Fin N → ℝ} (ha : a ∈ simplex N) :
    MeasureTheory.IsProbabilityMeasure (fixedSupportMeasure supp a) := by
  refine ⟨?_⟩
  rw [fixedSupportMeasure_apply]
  have hha := mem_simplex_iff.1 ha
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hha.nonneg i), hha.sum_eq_one,
    ENNReal.ofReal_one]

/-- When `a ∈ simplex N`, `fixedSupportMeasure supp a` has finite `p`-th moment for every
exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_fixedSupportMeasure {d N : ℕ} (p : ℝ≥0∞)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) {a : Fin N → ℝ} (ha : a ∈ simplex N) :
    TauCeti.HasFiniteMoment p (fixedSupportMeasure supp a) := by
  have : MeasureTheory.IsProbabilityMeasure (fixedSupportMeasure supp a) :=
    isProbabilityMeasure_fixedSupportMeasure supp ha
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Set.finite_range supp).isBounded
    (fixedSupportMeasure_ae_mem_range supp a)

/-- At a simplex vertex placing mass `1` on index `i₀`, `fixedSupportMeasure` equals the Dirac
mass at `supp i₀`. -/
theorem fixedSupportMeasure_single {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin N) :
    fixedSupportMeasure supp (fun i ↦ if i = i₀ then (1 : ℝ) else 0) =
      Measure.dirac (supp i₀) := by
  rw [fixedSupportMeasure_def]
  have hterm : ∀ i : Fin N,
      ENNReal.ofReal (if i = i₀ then (1 : ℝ) else 0) • Measure.dirac (supp i) =
        if i = i₀ then Measure.dirac (supp i₀) else 0 := by
    intro i
    split_ifs with h
    · subst h
      simp
    · simp
  simp [hterm]

/-- When the support map `supp` is injective, the mass of `fixedSupportMeasure supp a` on the
singleton `{supp i₀}` equals `ENNReal.ofReal (a i₀)`. -/
theorem fixedSupportMeasure_apply_singleton {d N : ℕ}
    {supp : Fin N → EuclideanSpace ℝ (Fin d)} (hsupp : Function.Injective supp)
    (a : Fin N → ℝ) (i₀ : Fin N) :
    fixedSupportMeasure supp a {supp i₀} = ENNReal.ofReal (a i₀) := by
  rw [fixedSupportMeasure_apply]
  have hterm : ∀ i : Fin N,
      ENNReal.ofReal (a i) * Measure.dirac (supp i) {supp i₀} =
        if i = i₀ then ENNReal.ofReal (a i₀) else 0 := by
    intro i
    rw [Measure.dirac_apply' (supp i) (MeasurableSet.singleton _)]
    by_cases h : i = i₀
    · subst h
      simp
    · have hne : supp i ≠ supp i₀ := fun heq ↦ h (hsupp heq)
      simp [h, hne]
  simp_rw [hterm]
  simp

/-- When `supp` is injective and `a` is coordinatewise nonnegative, the real-valued mass of
`fixedSupportMeasure supp a` on `{supp i₀}` recovers `a i₀`. -/
theorem fixedSupportMeasure_toReal_singleton {d N : ℕ}
    {supp : Fin N → EuclideanSpace ℝ (Fin d)} (hsupp : Function.Injective supp)
    {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (i₀ : Fin N) :
    (fixedSupportMeasure supp a {supp i₀}).toReal = a i₀ := by
  rw [fixedSupportMeasure_apply_singleton hsupp a i₀, ENNReal.toReal_ofReal (ha i₀)]

/-- When `supp` is injective, nonnegative weight vectors are uniquely determined by their induced
fixed-support discrete measures. -/
theorem fixedSupportMeasure_injective {d N : ℕ}
    {supp : Fin N → EuclideanSpace ℝ (Fin d)} (hsupp : Function.Injective supp)
    {a b : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (heq : fixedSupportMeasure supp a = fixedSupportMeasure supp b) :
    a = b := by
  ext i₀
  rw [← fixedSupportMeasure_toReal_singleton hsupp ha i₀,
    ← fixedSupportMeasure_toReal_singleton hsupp hb i₀, heq]

end FixedSupport

/-! ### 2. Pairwise Cost Matrix and Entropic Gibbs Kernel -/

section CostAndKernel

/-- The pairwise squared Euclidean cost matrix $C_{ij} = \|\mathbf{x}_i - \mathbf{x}_j\|_2^2$ on
a fixed support `supp : Fin N → EuclideanSpace ℝ (Fin d)`. -/
def pairwiseCostMatrix {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ‖supp i - supp j‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».pairwiseCostMatrix`. -/
theorem pairwiseCostMatrix_def {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) :
    pairwiseCostMatrix supp = Matrix.of fun i j ↦ ‖supp i - supp j‖ ^ 2 :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2210.12135».pairwiseCostMatrix`. -/
@[simp]
theorem pairwiseCostMatrix_apply {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    pairwiseCostMatrix supp i j = ‖supp i - supp j‖ ^ 2 :=
  rfl

/-- Every entry of `pairwiseCostMatrix` is nonnegative. -/
theorem pairwiseCostMatrix_nonneg {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    0 ≤ pairwiseCostMatrix supp i j :=
  sq_nonneg _

/-- Diagonal entries of `pairwiseCostMatrix` vanish. -/
theorem pairwiseCostMatrix_diag {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pairwiseCostMatrix supp i i = 0 := by
  simp

/-- The pairwise squared Euclidean cost matrix is symmetric. -/
theorem pairwiseCostMatrix_isSymm {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) :
    (pairwiseCostMatrix supp).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- Each entry of `pairwiseCostMatrix supp` equals the squared 2-Wasserstein distance between the
corresponding Dirac point masses. -/
theorem pairwiseCostMatrix_eq_w2Sq_dirac {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    pairwiseCostMatrix supp i j = w2Sq (Measure.dirac (supp i)) (Measure.dirac (supp j)) := by
  rw [pairwiseCostMatrix_apply, w2Sq_def, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]

/-- Exact squared 2-Wasserstein distance between a fixed-support probability measure and a Dirac
mass at support point `supp j`, expressed linearly via `pairwiseCostMatrix`. -/
theorem w2Sq_fixedSupportMeasure_dirac {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    {a : Fin N → ℝ} (ha : a ∈ simplex N) (j : Fin N) :
    w2Sq (fixedSupportMeasure supp a) (Measure.dirac (supp j)) =
      ∑ i, a i * pairwiseCostMatrix supp i j := by
  have : MeasureTheory.IsProbabilityMeasure (fixedSupportMeasure supp a) :=
    isProbabilityMeasure_fixedSupportMeasure supp ha
  have hha := mem_simplex_iff.1 ha
  rw [w2Sq_def, ← ENNReal.toReal_pow, TauCeti.wassersteinEDist_dirac_right measurable_edist]
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x (supp j))
      (fixedSupportMeasure supp a) :=
    (measurable_edist.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hrpow :
      eLpNorm (fun x ↦ edist x (supp j)) 2 (fixedSupportMeasure supp a) ^ (2 : ℕ) =
        ∫⁻ x, edist x (supp j) ^ (2 : ℝ) ∂fixedSupportMeasure supp a := by
    rw [← ENNReal.rpow_two]
    simpa only [ENNReal.toReal_ofNat] using
      TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top hmeas
  have hsum_lint : ∀ (s : Finset (Fin N)),
      ∫⁻ x, edist x (supp j) ^ (2 : ℝ) ∂(∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (supp i)) =
        ∑ i ∈ s, ∫⁻ x, edist x (supp j) ^ (2 : ℝ)
          ∂(ENNReal.ofReal (a i) • Measure.dirac (supp i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, lintegral_add_measure, ih]
  rw [hrpow, fixedSupportMeasure_def, hsum_lint Finset.univ]
  have hmeas_rpow : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x (supp j) ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_edist.comp (measurable_id.prodMk measurable_const))
  have hterm : ∀ i : Fin N,
      ∫⁻ x, edist x (supp j) ^ (2 : ℝ) ∂(ENNReal.ofReal (a i) • Measure.dirac (supp i)) =
        ENNReal.ofReal (a i * pairwiseCostMatrix supp i j) := by
    intro i
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hmeas_rpow,
      edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (hha.nonneg i), pairwiseCostMatrix_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (hha.nonneg i) (pairwiseCostMatrix_nonneg supp i j)),
    ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hha.nonneg i) (pairwiseCostMatrix_nonneg supp i j))]

/-- The entropic regularization Gibbs kernel $K_{ij} = \exp(-C_{ij} / \varepsilon)$ associated
with a fixed support `supp` and regularization parameter `eps`. -/
def gibbsKernel {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-pairwiseCostMatrix supp i j / eps)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».gibbsKernel`. -/
theorem gibbsKernel_def {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    gibbsKernel supp eps = Matrix.of fun i j ↦ Real.exp (-pairwiseCostMatrix supp i j / eps) :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2210.12135».gibbsKernel`. -/
@[simp]
theorem gibbsKernel_apply {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i j : Fin N) :
    gibbsKernel supp eps i j = Real.exp (-pairwiseCostMatrix supp i j / eps) :=
  rfl

/-- Every entry of `gibbsKernel` is strictly positive. -/
theorem gibbsKernel_pos {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i j : Fin N) :
    0 < gibbsKernel supp eps i j :=
  Real.exp_pos _

/-- Diagonal entries of `gibbsKernel` equal `1`. -/
theorem gibbsKernel_diag {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i : Fin N) :
    gibbsKernel supp eps i i = 1 := by
  simp

/-- The entropic Gibbs kernel matrix is symmetric. -/
theorem gibbsKernel_isSymm {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    (gibbsKernel supp eps).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- For positive entropic regularization `0 < eps`, every entry of `gibbsKernel` is at most `1`. -/
theorem gibbsKernel_le_one {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d)) {eps : ℝ}
    (heps : 0 < eps) (i j : Fin N) :
    gibbsKernel supp eps i j ≤ 1 := by
  rw [gibbsKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (pairwiseCostMatrix_nonneg supp i j))
    heps.le

/-- Entrywise monotonicity of `gibbsKernel` in the positive regularization parameter `eps`: larger
`eps` yields larger kernel entries. -/
theorem gibbsKernel_mono_eps {d N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    {eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (hle : eps₁ ≤ eps₂) (i j : Fin N) :
    gibbsKernel supp eps₁ i j ≤ gibbsKernel supp eps₂ i j := by
  rw [gibbsKernel_apply, gibbsKernel_apply, Real.exp_le_exp]
  have hc : 0 ≤ pairwiseCostMatrix supp i j := pairwiseCostMatrix_nonneg supp i j
  have hdiv : pairwiseCostMatrix supp i j / eps₂ ≤ pairwiseCostMatrix supp i j / eps₁ :=
    div_le_div_of_nonneg_left hc heps₁ hle
  linarith [neg_div eps₁ (pairwiseCostMatrix supp i j),
    neg_div eps₂ (pairwiseCostMatrix supp i j)]

end CostAndKernel

/-! ### 3. Fixed-Support Dictionaries and GeoSWDL Iteration -/

section GeoSWDLAlgorithm

/-- Dictionary of `m` fixed-support discrete measures induced by the rows of a matrix
`D : Matrix (Fin m) (Fin N) ℝ`. -/
def fixedSupportDict {d m N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin m) (Fin N) ℝ) : Fin m → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun j ↦ fixedSupportMeasure supp (D j)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».fixedSupportDict`. -/
theorem fixedSupportDict_def {d m N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin m) (Fin N) ℝ) :
    fixedSupportDict supp D = fun j ↦ fixedSupportMeasure supp (D j) :=
  rfl

/-- Atom evaluation of `Papers.«arxiv-2210.12135».fixedSupportDict`. -/
@[simp]
theorem fixedSupportDict_apply {d m N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin m) (Fin N) ℝ) (j : Fin m) :
    fixedSupportDict supp D j = fixedSupportMeasure supp (D j) :=
  rfl

/-- When every row of `D` belongs to `simplex N`, every atom in `fixedSupportDict supp D` is a
probability measure with finite second moment. -/
theorem fixedSupportDict_feasible {d m N : ℕ} (supp : Fin N → EuclideanSpace ℝ (Fin d))
    {D : Matrix (Fin m) (Fin N) ℝ} (hD : ∀ j, D j ∈ simplex N) :
    ∀ j, MeasureTheory.IsProbabilityMeasure (fixedSupportDict supp D j) ∧
      TauCeti.HasFiniteMoment 2 (fixedSupportDict supp D j) :=
  fun j ↦ ⟨isProbabilityMeasure_fixedSupportMeasure supp (hD j),
    hasFiniteMoment_fixedSupportMeasure 2 supp (hD j)⟩

variable {m n N : ℕ}
  (step : Matrix (Fin m) (Fin N) ℝ → Matrix (Fin n) (Fin m) ℝ → ℝ →
    Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ)
  (lossFn : Matrix (Fin m) (Fin N) ℝ → Matrix (Fin n) (Fin m) ℝ → ℝ)

/-- One GeoSWDL optimization step: maps unconstrained parameters `(α, β)` row-wise through
`softmaxCoVRows` to `(D, Λ)`, evaluates `lossFn D Λ`, and applies the optimizer update `step`. -/
def geoswdlStep (state : Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let D := softmaxCoVRows state.1
  let Lam := softmaxCoVRows state.2
  step state.1 state.2 (lossFn D Lam)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlStep`. -/
theorem geoswdlStep_def (α : Matrix (Fin m) (Fin N) ℝ) (β : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlStep step lossFn (α, β) =
      step α β (lossFn (softmaxCoVRows α) (softmaxCoVRows β)) :=
  rfl

/-- Unconstrained parameter pair $(\boldsymbol{\alpha}^{(L)}, \boldsymbol{\beta}^{(L)})$ after
`L` iterations of `geoswdlStep` starting from `(α₀, β₀)`. -/
def geoswdlParams (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  (geoswdlStep step lossFn)^[L] (α₀, β₀)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlParams`. -/
theorem geoswdlParams_def (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ)
    (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlParams step lossFn L α₀ β₀ = (geoswdlStep step lossFn)^[L] (α₀, β₀) :=
  rfl

/-- At `L = 0`, `geoswdlParams` returns the initial unconstrained parameters `(α₀, β₀)`. -/
@[simp]
theorem geoswdlParams_zero (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlParams step lossFn 0 α₀ β₀ = (α₀, β₀) :=
  rfl

/-- Successor recurrence for `geoswdlParams`. -/
theorem geoswdlParams_succ (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ)
    (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlParams step lossFn (L + 1) α₀ β₀ =
      geoswdlStep step lossFn (geoswdlParams step lossFn L α₀ β₀) :=
  Function.iterate_succ_apply' (geoswdlStep step lossFn) L (α₀, β₀)

/-- Constrained dictionary and barycentric weight matrices
$(\mathcal{D}^{(L)}, \mathbf{\Lambda}^{(L)}) =
(\mathrm{CoV}(\boldsymbol{\alpha}^{(L)}), \mathrm{CoV}(\boldsymbol{\beta}^{(L)}))$
produced after `L` iterations. -/
def geoswdlOutput (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let params := geoswdlParams step lossFn L α₀ β₀
  (softmaxCoVRows params.1, softmaxCoVRows params.2)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlOutput`. -/
theorem geoswdlOutput_def (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ)
    (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlOutput step lossFn L α₀ β₀ =
      (softmaxCoVRows (geoswdlParams step lossFn L α₀ β₀).1,
        softmaxCoVRows (geoswdlParams step lossFn L α₀ β₀).2) :=
  rfl

/-- First projection of `geoswdlOutput`: the learned dictionary matrix $\mathcal{D}^{(L)}$. -/
@[simp]
theorem geoswdlOutput_fst (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ)
    (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    (geoswdlOutput step lossFn L α₀ β₀).1 =
      softmaxCoVRows (geoswdlParams step lossFn L α₀ β₀).1 :=
  rfl

/-- Second projection of `geoswdlOutput`: the learned weight matrix $\mathbf{\Lambda}^{(L)}$. -/
@[simp]
theorem geoswdlOutput_snd (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ)
    (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    (geoswdlOutput step lossFn L α₀ β₀).2 =
      softmaxCoVRows (geoswdlParams step lossFn L α₀ β₀).2 :=
  rfl

/-- Fixed-support GeoSWDL objective evaluated on a dictionary matrix `D` and weight matrix `Lam`
over support `supp` and training histograms `data`. On simplex-feasible `(D, Lam, data)` this
agrees with `geoswdlObj` on the induced fixed-support measures, and defaults to `0` outside the
simplex domain. -/
def geoswdlFixedSupportLoss {d : ℕ} (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) (data : Matrix (Fin n) (Fin N) ℝ)
    (D : Matrix (Fin m) (Fin N) ℝ) (Lam : Matrix (Fin n) (Fin m) ℝ) : ℝ := by
  classical
  exact if h : (∀ j, D j ∈ simplex N) ∧ (∀ i, Lam i ∈ simplex m) ∧ (∀ i, data i ∈ simplex N) then
    geoswdlObj rho (fixedSupportDict supp D) (fun i ↦ Lam i)
      (fixedSupportDict supp data)
      (fixedSupportDict_feasible supp h.1) h.2.1 (fixedSupportDict_feasible supp h.2.2)
  else 0

/-- On simplex-feasible matrices `(D, Lam, data)`, `geoswdlFixedSupportLoss` equals `geoswdlObj`
on the induced fixed-support dictionary and data measures. -/
theorem geoswdlFixedSupportLoss_eq_geoswdlObj {d : ℕ} (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) {data : Matrix (Fin n) (Fin N) ℝ}
    {D : Matrix (Fin m) (Fin N) ℝ} {Lam : Matrix (Fin n) (Fin m) ℝ}
    (hD : ∀ j, D j ∈ simplex N) (hLam : ∀ i, Lam i ∈ simplex m)
    (hdata : ∀ i, data i ∈ simplex N) :
    geoswdlFixedSupportLoss rho supp data D Lam =
      geoswdlObj rho (fixedSupportDict supp D) (fun i ↦ Lam i)
        (fixedSupportDict supp data)
        (fixedSupportDict_feasible supp hD) hLam (fixedSupportDict_feasible supp hdata) := by
  dsimp only [geoswdlFixedSupportLoss]
  split_ifs with h
  · rfl
  · exact absurd ⟨hD, hLam, hdata⟩ h

/-- For `1 ≤ N`, `1 ≤ m`, and simplex-feasible training histograms `data`, evaluating
`geoswdlFixedSupportLoss` on softmax-parameterized matrices `(softmaxCoVRows α, softmaxCoVRows β)`
yields the exact `geoswdlObj` value. -/
theorem geoswdlFixedSupportLoss_softmaxCoVRows {d : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) {data : Matrix (Fin n) (Fin N) ℝ}
    (hdata : ∀ i, data i ∈ simplex N)
    (α : Matrix (Fin m) (Fin N) ℝ) (β : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlFixedSupportLoss rho supp data (softmaxCoVRows α) (softmaxCoVRows β) =
      geoswdlObj rho (fixedSupportDict supp (softmaxCoVRows α))
        (fun i ↦ softmaxCoVRows β i)
        (fixedSupportDict supp data)
        (fixedSupportDict_feasible supp (softmaxCoVRows_mem_simplex hN α))
        (softmaxCoVRows_mem_simplex hm β)
        (fixedSupportDict_feasible supp hdata) :=
  geoswdlFixedSupportLoss_eq_geoswdlObj rho supp
    (softmaxCoVRows_mem_simplex hN α) (softmaxCoVRows_mem_simplex hm β) hdata

/-- When `0 ≤ rho`, `geoswdlFixedSupportLoss` is nonnegative. -/
theorem geoswdlFixedSupportLoss_nonneg {d : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) (data : Matrix (Fin n) (Fin N) ℝ)
    (D : Matrix (Fin m) (Fin N) ℝ) (Lam : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ geoswdlFixedSupportLoss rho supp data D Lam := by
  dsimp only [geoswdlFixedSupportLoss]
  split_ifs with h
  · exact geoswdlObj_nonneg hrho _ _ _ _ _ _
  · exact le_rfl

/-- At every iteration of `geoswdlStep` with `geoswdlFixedSupportLoss` (`1 ≤ N`, `1 ≤ m`, and
simplex-feasible training data `data`), the optimizer update receives the exact `geoswdlObj` value
on the softmax-induced fixed-support dictionary measures. -/
theorem geoswdlStep_fixedSupport {d : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) {data : Matrix (Fin n) (Fin N) ℝ}
    (hdata : ∀ i, data i ∈ simplex N)
    (α : Matrix (Fin m) (Fin N) ℝ) (β : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlStep step (geoswdlFixedSupportLoss rho supp data) (α, β) =
      step α β (geoswdlObj rho (fixedSupportDict supp (softmaxCoVRows α))
        (fun i ↦ softmaxCoVRows β i)
        (fixedSupportDict supp data)
        (fixedSupportDict_feasible supp (softmaxCoVRows_mem_simplex hN α))
        (softmaxCoVRows_mem_simplex hm β)
        (fixedSupportDict_feasible supp hdata)) := by
  rw [geoswdlStep_def, geoswdlFixedSupportLoss_softmaxCoVRows hN hm rho supp hdata]

/-- Full GeoSWDL execution on a fixed support `supp` with training histograms `data`, balance
parameter `rho`, optimizer rule `step`, iteration budget `L`, and initialization `(α₀, β₀)`. -/
def geoswdlRun {d : ℕ} (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) (data : Matrix (Fin n) (Fin N) ℝ)
    (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin N) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  geoswdlOutput step (geoswdlFixedSupportLoss rho supp data) L α₀ β₀

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlRun`. -/
theorem geoswdlRun_def {d : ℕ} (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) (data : Matrix (Fin n) (Fin N) ℝ)
    (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    geoswdlRun step rho supp data L α₀ β₀ =
      geoswdlOutput step (geoswdlFixedSupportLoss rho supp data) L α₀ β₀ :=
  rfl

/-- Simplex invariance and measure feasibility of GeoSWDL iterates: for `1 ≤ N`, `1 ≤ m`, and
every iteration count `L`, the output dictionary `D^(L)` and weight matrix `Λ^(L)` have strictly
positive simplex rows, and `fixedSupportDict supp D^(L)` consists of probability measures with
finite second moments. -/
theorem geoswdlOutput_mem_simplex {d : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (supp : Fin N → EuclideanSpace ℝ (Fin d))
    (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    (∀ j, (geoswdlOutput step lossFn L α₀ β₀).1 j ∈ simplex N) ∧
    (∀ j l, 0 < (geoswdlOutput step lossFn L α₀ β₀).1 j l) ∧
    (∀ i, (geoswdlOutput step lossFn L α₀ β₀).2 i ∈ simplex m) ∧
    (∀ i j, 0 < (geoswdlOutput step lossFn L α₀ β₀).2 i j) ∧
    (∀ j, MeasureTheory.IsProbabilityMeasure
        (fixedSupportDict supp (geoswdlOutput step lossFn L α₀ β₀).1 j) ∧
      TauCeti.HasFiniteMoment 2
        (fixedSupportDict supp (geoswdlOutput step lossFn L α₀ β₀).1 j)) := by
  have hD : ∀ j, (geoswdlOutput step lossFn L α₀ β₀).1 j ∈ simplex N :=
    softmaxCoVRows_mem_simplex hN _
  have hDpos : ∀ j l, 0 < (geoswdlOutput step lossFn L α₀ β₀).1 j l :=
    fun j l ↦ softmaxCoV_pos hN _ l
  have hLam : ∀ i, (geoswdlOutput step lossFn L α₀ β₀).2 i ∈ simplex m :=
    softmaxCoVRows_mem_simplex hm _
  have hLamPos : ∀ i j, 0 < (geoswdlOutput step lossFn L α₀ β₀).2 i j :=
    fun i j ↦ softmaxCoV_pos hm _ j
  exact ⟨hD, hDpos, hLam, hLamPos, fixedSupportDict_feasible supp hD⟩

/-- Simplex invariance and measure feasibility specialized to `geoswdlRun`. -/
theorem geoswdlRun_mem_simplex {d : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (rho : ℝ)
    (supp : Fin N → EuclideanSpace ℝ (Fin d)) (data : Matrix (Fin n) (Fin N) ℝ)
    (L : ℕ) (α₀ : Matrix (Fin m) (Fin N) ℝ) (β₀ : Matrix (Fin n) (Fin m) ℝ) :
    (∀ j, (geoswdlRun step rho supp data L α₀ β₀).1 j ∈ simplex N) ∧
    (∀ j l, 0 < (geoswdlRun step rho supp data L α₀ β₀).1 j l) ∧
    (∀ i, (geoswdlRun step rho supp data L α₀ β₀).2 i ∈ simplex m) ∧
    (∀ i j, 0 < (geoswdlRun step rho supp data L α₀ β₀).2 i j) ∧
    (∀ j, MeasureTheory.IsProbabilityMeasure
        (fixedSupportDict supp (geoswdlRun step rho supp data L α₀ β₀).1 j) ∧
      TauCeti.HasFiniteMoment 2
        (fixedSupportDict supp (geoswdlRun step rho supp data L α₀ β₀).1 j)) :=
  geoswdlOutput_mem_simplex step (geoswdlFixedSupportLoss rho supp data) hN hm supp L α₀ β₀

end GeoSWDLAlgorithm

/-! ### 4. Concrete Non-Vacuity Sanity Check -/

section SanityCheck

private def algPoint0 : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0]

private def algPoint2 : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![2]

private def algSupp : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![algPoint0, algPoint2]

private theorem norm_algPoint0_sub_algPoint2 : ‖algPoint0 - algPoint2‖ = 2 := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  simp [algPoint0, algPoint2]

private theorem algSupp_injective : Function.Injective algSupp := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have hnorm : ‖algPoint0 - algPoint2‖ = 0 := by
      simpa [algSupp] using congrArg (fun x ↦ ‖x - algPoint2‖) hij
    linarith [norm_algPoint0_sub_algPoint2]
  · exfalso
    have hnorm : ‖algPoint0 - algPoint2‖ = 0 := by
      simpa [algSupp, norm_sub_rev] using congrArg (fun x ↦ ‖x - algPoint0‖) hij
    linarith [norm_algPoint0_sub_algPoint2]
  · rfl

private theorem bary_const {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (lam : Fin m → ℝ) (hlam : lam ∈ simplex m) :
    bary (fun _ : Fin m ↦ μ) lam (fun _ ↦ ⟨inferInstance, hμ2⟩) hlam = μ := by
  let hD : ∀ _ : Fin m, MeasureTheory.IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ :=
    fun _ ↦ ⟨inferInstance, hμ2⟩
  set ν := bary (fun _ : Fin m ↦ μ) lam hD hlam
  have hν : IsBary (fun _ : Fin m ↦ μ) lam ν := bary_isBary _ lam hD hlam
  have : MeasureTheory.IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmin :
      ∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 2 ν μ ^ (2 : ℕ) ≤
        ∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 2 μ μ ^ (2 : ℕ) := by
    simpa only [ENNReal.rpow_two] using
      isMinOn_iff.1 hν.isMinOn μ (show MeasureTheory.IsProbabilityMeasure μ from inferInstance)
  have hha := mem_simplex_iff.1 hlam
  have hsum : ∑ j : Fin m, ENNReal.ofReal (lam j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hha.nonneg j), hha.sum_eq_one,
      ENNReal.ofReal_one]
  have hrhs : (∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 2 μ μ ^ 2) = 0 := by
    simp
  have hlhs : (∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 2 ν μ ^ 2) =
      TauCeti.wassersteinEDist 2 ν μ ^ 2 := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsq : TauCeti.wassersteinEDist 2 ν μ ^ 2 = 0 :=
    nonpos_iff_eq_zero.1 (by simpa only [hlhs, hrhs] using hmin)
  have hzero : TauCeti.wassersteinEDist 2 ν μ = 0 := by
    simpa [sq_eq_zero_iff] using hsq
  exact (TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top ν μ).1 hzero

/-- Concrete `d = 1`, `N = 2`, `m = 2`, `n = 2` non-vacuity witness verifying exact evaluations
of `pairwiseCostMatrix`, `gibbsKernel`, `fixedSupportMeasure`, `geoswdlFixedSupportLoss`,
`geoswdlOutput`, and `geoswdlRun` together with simplex invariance and measure feasibility. -/
theorem exists_fin2_algorithm_benchmark :
    ∃ (supp : Fin 2 → EuclideanSpace ℝ (Fin 1)) (data : Matrix (Fin 2) (Fin 2) ℝ)
      (step : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ →
        Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
      (α₀ β₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective supp ∧
      pairwiseCostMatrix supp 0 0 = 0 ∧
      pairwiseCostMatrix supp 0 1 = 4 ∧
      pairwiseCostMatrix supp 1 0 = 4 ∧
      pairwiseCostMatrix supp 1 1 = 0 ∧
      gibbsKernel supp 2 0 0 = 1 ∧
      gibbsKernel supp 2 0 1 = Real.exp (-2) ∧
      gibbsKernel supp 2 1 0 = Real.exp (-2) ∧
      gibbsKernel supp 2 1 1 = 1 ∧
      fixedSupportMeasure supp (data 0) = Measure.dirac (supp 0) ∧
      fixedSupportMeasure supp (data 1) = Measure.dirac (supp 1) ∧
      fixedSupportMeasure supp ![1 / 2, 1 / 2] {supp 0} = ENNReal.ofReal (1 / 2) ∧
      geoswdlFixedSupportLoss 1 supp data (softmaxCoVRows α₀) (softmaxCoVRows β₀) = 8 ∧
      (geoswdlOutput step (geoswdlFixedSupportLoss 1 supp data) 0 α₀ β₀).1 0 0 = 1 / 2 ∧
      (geoswdlRun step 1 supp data 1 α₀ β₀).1 0 0 = Real.exp 1 / (Real.exp 1 + 1) ∧
      (geoswdlRun step 1 supp data 1 α₀ β₀).1 0 1 = 1 / (Real.exp 1 + 1) ∧
      (∀ j, (geoswdlRun step 1 supp data 1 α₀ β₀).1 j ∈ simplex 2) ∧
      (∀ i, (geoswdlRun step 1 supp data 1 α₀ β₀).2 i ∈ simplex 2) := by
  let data : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let diagM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let step : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ →
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
    fun α β loss ↦ (α + (loss / 8) • diagM, β + (loss / 8) • diagM)
  let α₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let β₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hc00 : pairwiseCostMatrix algSupp 0 0 = 0 := pairwiseCostMatrix_diag algSupp 0
  have hc11 : pairwiseCostMatrix algSupp 1 1 = 0 := pairwiseCostMatrix_diag algSupp 1
  have hc01 : pairwiseCostMatrix algSupp 0 1 = 4 := by
    simp [pairwiseCostMatrix_apply, algSupp, norm_algPoint0_sub_algPoint2]
    norm_num
  have hc10 : pairwiseCostMatrix algSupp 1 0 = 4 := by
    have hsym : pairwiseCostMatrix algSupp 1 0 = pairwiseCostMatrix algSupp 0 1 :=
      congrFun (congrFun (pairwiseCostMatrix_isSymm algSupp) 0) 1
    rw [hsym, hc01]
  have hk00 : gibbsKernel algSupp 2 0 0 = 1 := gibbsKernel_diag algSupp 2 0
  have hk11 : gibbsKernel algSupp 2 1 1 = 1 := gibbsKernel_diag algSupp 2 1
  have hk01 : gibbsKernel algSupp 2 0 1 = Real.exp (-2) := by
    rw [gibbsKernel_apply, hc01]
    norm_num
  have hk10 : gibbsKernel algSupp 2 1 0 = Real.exp (-2) := by
    rw [gibbsKernel_apply, hc10]
    norm_num
  have hdata0 : fixedSupportMeasure algSupp (data 0) = Measure.dirac (algSupp 0) := by
    convert fixedSupportMeasure_single algSupp 0 using 2
    ext i
    fin_cases i <;> simp [data]
  have hdata1 : fixedSupportMeasure algSupp (data 1) = Measure.dirac (algSupp 1) := by
    convert fixedSupportMeasure_single algSupp 1 using 2
    ext i
    fin_cases i <;> simp [data]
  have hhalf_sing :
      fixedSupportMeasure algSupp ![1 / 2, 1 / 2] {algSupp 0} = ENNReal.ofReal (1 / 2) :=
    fixedSupportMeasure_apply_singleton algSupp_injective ![1 / 2, 1 / 2] 0
  have h2 : (1 : ℕ) ≤ 2 := by omega
  have hcov0 : ∀ j l, softmaxCoVRows α₀ j l = 1 / 2 := by
    intro j l
    fin_cases j <;> fin_cases l <;>
      simp [α₀, softmaxCoVRows_apply, softmaxCoV_apply]
  have hcov_row : ∀ j, softmaxCoVRows α₀ j = ![1 / 2, 1 / 2] := by
    intro j
    ext l
    fin_cases l
    · exact hcov0 j 0
    · exact hcov0 j 1
  have hhalf_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ simplex 2 := by
    rw [← hcov_row 0]
    exact softmaxCoVRows_mem_simplex h2 α₀ 0
  set μhalf := fixedSupportMeasure algSupp ![1 / 2, 1 / 2]
  have hμhalf_prob : MeasureTheory.IsProbabilityMeasure μhalf :=
    isProbabilityMeasure_fixedSupportMeasure algSupp hhalf_mem
  have hμhalf_mom : TauCeti.HasFiniteMoment 2 μhalf :=
    hasFiniteMoment_fixedSupportMeasure 2 algSupp hhalf_mem
  have hdict_eq : fixedSupportDict algSupp (softmaxCoVRows α₀) = fun _ : Fin 2 ↦ μhalf := by
    ext j
    simp [fixedSupportDict_apply, hcov_row j, μhalf]
  have hw0 : w2Sq μhalf (Measure.dirac (algSupp 0)) = 2 := by
    rw [w2Sq_fixedSupportMeasure_dirac algSupp hhalf_mem 0, Fin.sum_univ_two, hc00, hc10]
    norm_num
  have hw1 : w2Sq μhalf (Measure.dirac (algSupp 1)) = 2 := by
    rw [w2Sq_fixedSupportMeasure_dirac algSupp hhalf_mem 1, Fin.sum_univ_two, hc01, hc11]
    norm_num
  have hdata_mem : ∀ i : Fin 2, data i ∈ simplex 2 := by
    intro i
    rw [mem_simplex_iff, MeasureTheory.isSimplexWeight_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [data]
    · fin_cases i <;> simp [data, Fin.sum_univ_two]
  have hloss : geoswdlFixedSupportLoss 1 algSupp data (softmaxCoVRows α₀) (softmaxCoVRows β₀) =
      8 := by
    rw [geoswdlFixedSupportLoss_softmaxCoVRows h2 h2 1 algSupp hdata_mem, geoswdlObj_def,
      wdlLoss_def, geomSparseReg_def]
    have hbary : ∀ i : Fin 2,
        bary (fixedSupportDict algSupp (softmaxCoVRows α₀)) (softmaxCoVRows β₀ i)
          (fixedSupportDict_feasible algSupp (softmaxCoVRows_mem_simplex h2 α₀))
          (softmaxCoVRows_mem_simplex h2 β₀ i) = μhalf := by
      intro i
      simpa only [hdict_eq] using
        bary_const μhalf hμhalf_mom (softmaxCoVRows β₀ i) (softmaxCoVRows_mem_simplex h2 β₀ i)
    have hβ0 : ∀ i j, softmaxCoVRows β₀ i j = 1 / 2 := hcov0
    simp only [Fin.sum_univ_two, hbary]
    simp only [hdict_eq]
    simp only [fixedSupportDict_apply, hβ0, hdata0, hdata1, hw0, hw1]
    norm_num
  have hout0 : (geoswdlOutput step (geoswdlFixedSupportLoss 1 algSupp data) 0 α₀ β₀).1 0 0 =
      1 / 2 := by
    simpa [geoswdlOutput_fst, geoswdlParams_zero] using hcov0 0 0
  have hparams1 :
      geoswdlParams step (geoswdlFixedSupportLoss 1 algSupp data) 1 α₀ β₀ = (diagM, diagM) := by
    rw [geoswdlParams_succ, geoswdlParams_zero, geoswdlStep_def, hloss]
    simp [step, α₀, β₀]
  have hrun00 :
      (geoswdlRun step 1 algSupp data 1 α₀ β₀).1 0 0 = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [geoswdlRun_def, geoswdlOutput_fst, hparams1]
    simp [diagM, softmaxCoVRows_apply, softmaxCoV_apply, Fin.sum_univ_two]
  have hrun01 :
      (geoswdlRun step 1 algSupp data 1 α₀ β₀).1 0 1 = 1 / (Real.exp 1 + 1) := by
    rw [geoswdlRun_def, geoswdlOutput_fst, hparams1]
    simp [diagM, softmaxCoVRows_apply, softmaxCoV_apply, Fin.sum_univ_two]
  have hmem := geoswdlRun_mem_simplex step h2 h2 1 algSupp data 1 α₀ β₀
  exact ⟨algSupp, data, step, α₀, β₀, algSupp_injective, hc00, hc01, hc10, hc11,
    hk00, hk01, hk10, hk11, hdata0, hdata1, hhalf_sing, hloss, hout0, hrun00, hrun01,
    hmem.1, hmem.2.2.1⟩

end SanityCheck

end Papers.arxiv_2210_12135
