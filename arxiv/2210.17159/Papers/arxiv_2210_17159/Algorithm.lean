module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin,
   "PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks", arXiv:2210.17159
   (revised 2024-03-19), https://arxiv.org/abs/2210.17159. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# PAGE Algorithm: Clustering, Prototype Scoring, and Subgraph Search

This module formalizes the two-phase prototype discovery algorithm of
*PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks* (`arXiv:2210.17159`,
revised 2024-03-19) under standard Lean axioms:

1. **Phase 1: GMM EM Updates and Mahalanobis Selection**: Gaussian mixture densities built on
   `TauCeti.Probability.multivariateGaussianPDFReal` and `ProbabilityTheory.mixtureDensity`
   (matching `TauCeti.Probability.multivariateGaussianMixturePDFReal` on `StdSimplex ℝ≥0`),
   E-step posterior responsibilities via `ProbabilityTheory.normalizeWeights`, M-step updates
   (`gmmEffectiveCount`, `gmmWeightUpdate`, `gmmMeanUpdate`, `gmmCovUpdate` with positive
   semidefiniteness `gmmCovUpdate_posSemidef`), iterative EM loop (`gmmEMStep`, `runGMMEM`),
   cluster assignment (`IsAssignedCluster`, `gmmAssignCluster`), and Mahalanobis distance
   nearest-neighbor selection (`ProbabilityTheory.mahalanobisDist`, `selectKNNClosest`).
2. **Prototype Scoring Function**: the multilinear scoring functional `prototypeScore`, reduction
   to the Euclidean dot product at $k = 2$, permutation invariance, nonnegativity, and exact
   scalar multiplication counts (`prototypeScoreMulCount` vs. `pairwiseInnerProdMulCount`).
3. **Matching Tensors and Feature Masking**: order-$k$ raw matching tensor `rawMatchingTensor`,
   slice softmax `sliceSoftmax`, slice sigmoid average `sliceSigmoidAvg`, normalized matching
   tensor `normMatchingTensor` in $(0, 1)$, and feature-coincidence masking
   `maskedMatchingTensor`.
4. **Iterative Subgraph Search and Prototype Retrieval**: walk-chain search states
   `SearchSessionState`, neighbor-tuple Cartesian products `neighborTupleCandidates`, slice weight
   decay `decaySliceWeights`, bounded search `runSearchSession`, guaranteed connectedness and
   vertex bounds (`inducedSubgraph_connected_of_isChain`, `runSearchSession_connected`), argmax
   retrieval (`retrieveSessionCandidate`, `selectBestPrototype`), and concrete verification of the
   3-graph neighbor-tuple candidate example (`example_mainiteration_candidates`).
-/

public section

namespace Papers.arxiv_2210_17159

open scoped MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Phase 1: GMM EM Updates and Mahalanobis Selection -/

section Phase1GMM

section DensityAndEstep

variable {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

/-- Marginal Gaussian mixture density `p(h) = ∑ i, π i * 𝒩(h | μ i, cov i)`, defined via
`ProbabilityTheory.mixtureDensity` and `TauCeti.Probability.multivariateGaussianPDFReal`. -/
noncomputable def gmmMixtureDensity {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ)
    (h : EuclideanSpace ℝ I₀) : ℝ :=
  ProbabilityTheory.mixtureDensity π (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i)
    (cov i)) h

/-- Definitional expansion of `gmmMixtureDensity`. -/
theorem gmmMixtureDensity_def {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ) :
    gmmMixtureDensity π μ cov = fun h ↦
      ProbabilityTheory.mixtureDensity π
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (cov i)) h := by
  ext h; rw [gmmMixtureDensity]

/-- Pointwise evaluation formula for `gmmMixtureDensity`. -/
@[simp, grind =]
theorem gmmMixtureDensity_apply {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ) (h : EuclideanSpace ℝ I₀) :
    gmmMixtureDensity π μ cov h =
      ∑ i : Fin L, π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (cov i) h := by
  rw [gmmMixtureDensity, ProbabilityTheory.mixtureDensity_apply]

/-- When mixture weights come from `Convexity.StdSimplex ℝ≥0 (Fin L)` and every positive-weight
component has positive-definite covariance, `gmmMixtureDensity` agrees identically with
`TauCeti.Probability.multivariateGaussianMixturePDFReal`. -/
theorem gmmMixtureDensity_eq_tauCeti {L : ℕ} (π : Convexity.StdSimplex ℝ≥0 (Fin L))
    (μ : Fin L → EuclideanSpace ℝ I₀) {cov : Fin L → Matrix I₀ I₀ ℝ}
    (hcov : ∀ l, 0 < π.weights l → (cov l).PosDef) (h : EuclideanSpace ℝ I₀) :
    gmmMixtureDensity (fun l ↦ (π.weights l : ℝ)) μ cov h =
      TauCeti.Probability.multivariateGaussianMixturePDFReal π μ cov h := by
  rw [gmmMixtureDensity_apply,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef hcov]

/-- Under nonnegative mixture weights with at least one positive weight and positive definite
covariances, `gmmMixtureDensity` is strictly positive. -/
theorem gmmMixtureDensity_pos {L : ℕ} {π : Fin L → ℝ}
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_pos : ∃ i, 0 < π i)
    (μ : Fin L → EuclideanSpace ℝ I₀) {cov : Fin L → Matrix I₀ I₀ ℝ}
    (hcov : ∀ i, (cov i).PosDef) (h : EuclideanSpace ℝ I₀) :
    0 < gmmMixtureDensity π μ cov h := by
  obtain ⟨i₀, hi₀⟩ := hπ_pos
  rw [gmmMixtureDensity_apply]
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hπ_nonneg i)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ i) (cov i) h))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos hi₀ (TauCeti.Probability.multivariateGaussianPDFReal_pos (hcov i₀).det_pos _ _)⟩

/-- E-step posterior responsibility `γ_{nl}^{(t)}` assigning embedding `h` to cluster `l`, defined
via `ProbabilityTheory.normalizeWeights`. -/
noncomputable def gmmResponsibility {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ)
    (h : EuclideanSpace ℝ I₀) (l : Fin L) : ℝ :=
  ProbabilityTheory.normalizeWeights
    (fun i ↦ π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (cov i) h) l

/-- Definitional expansion of `gmmResponsibility`. -/
theorem gmmResponsibility_def {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ) (h : EuclideanSpace ℝ I₀) :
    gmmResponsibility π μ cov h = fun l ↦
      π l * TauCeti.Probability.multivariateGaussianPDFReal (μ l) (cov l) h /
        gmmMixtureDensity π μ cov h := by
  ext l; rw [gmmResponsibility, ProbabilityTheory.normalizeWeights_apply, gmmMixtureDensity_apply]

/-- Pointwise evaluation formula for `gmmResponsibility`. -/
@[simp, grind =]
theorem gmmResponsibility_apply {L : ℕ} (π : Fin L → ℝ)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ)
    (h : EuclideanSpace ℝ I₀) (l : Fin L) :
    gmmResponsibility π μ cov h l =
      π l * TauCeti.Probability.multivariateGaussianPDFReal (μ l) (cov l) h /
        gmmMixtureDensity π μ cov h := by
  rw [gmmResponsibility, ProbabilityTheory.normalizeWeights_apply, gmmMixtureDensity_apply]

/-- Posterior responsibilities are nonnegative whenever mixture weights are nonnegative. -/
theorem gmmResponsibility_nonneg {L : ℕ} {π : Fin L → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (μ : Fin L → EuclideanSpace ℝ I₀) (cov : Fin L → Matrix I₀ I₀ ℝ)
    (h : EuclideanSpace ℝ I₀) (l : Fin L) :
    0 ≤ gmmResponsibility π μ cov h l := by
  rw [gmmResponsibility]
  exact ProbabilityTheory.normalizeWeights_nonneg
    (fun i ↦ mul_nonneg (hπ i)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)) l

/-- Under a positive mixture denominator, posterior responsibilities sum to `1` over clusters. -/
theorem sum_gmmResponsibility_eq_one {L : ℕ} {π : Fin L → ℝ}
    {μ : Fin L → EuclideanSpace ℝ I₀} {cov : Fin L → Matrix I₀ I₀ ℝ}
    {h : EuclideanSpace ℝ I₀} (hden : 0 < gmmMixtureDensity π μ cov h) :
    ∑ l : Fin L, gmmResponsibility π μ cov h l = 1 := by
  rw [gmmMixtureDensity_apply] at hden
  simp_rw [gmmResponsibility]
  exact ProbabilityTheory.sum_normalizeWeights_eq_one hden.ne'

end DensityAndEstep

section MstepAndKNN

/-- Effective sample count `N_l = ∑ n, γ_{nl}` for a cluster in the GMM M-step. -/
def gmmEffectiveCount {κ : Type*} [Fintype κ] (γ : κ → ℝ) : ℝ := ∑ n : κ, γ n

/-- Definitional expansion of `gmmEffectiveCount`. -/
theorem gmmEffectiveCount_def {κ : Type*} [Fintype κ] (γ : κ → ℝ) :
    gmmEffectiveCount γ = ∑ n : κ, γ n := by rw [gmmEffectiveCount]

/-- M-step updated mixture weight `π_l^{(t+1)} = N_l / |κ|`. -/
noncomputable def gmmWeightUpdate {κ : Type*} [Fintype κ] (γ : κ → ℝ) : ℝ :=
  gmmEffectiveCount γ / (Fintype.card κ : ℝ)

/-- Definitional expansion of `gmmWeightUpdate`. -/
theorem gmmWeightUpdate_def {κ : Type*} [Fintype κ] (γ : κ → ℝ) :
    gmmWeightUpdate γ = gmmEffectiveCount γ / (Fintype.card κ : ℝ) := by rw [gmmWeightUpdate]

/-- When responsibilities sum to `1` at every sample and `κ` is nonempty, the M-step updated
mixture weights `π_l^{(t+1)}` are nonnegative and sum to `1`. -/
theorem gmmWeightUpdate_nonneg_and_sum_one {L : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {γ : κ → Fin L → ℝ} (hγ_nn : ∀ n l, 0 ≤ γ n l) (hγ_sum : ∀ n, ∑ l : Fin L, γ n l = 1) :
    (∀ l : Fin L, 0 ≤ gmmWeightUpdate (fun n ↦ γ n l)) ∧
      ∑ l : Fin L, gmmWeightUpdate (fun n ↦ γ n l) = 1 := by
  refine ⟨fun l ↦ div_nonneg (Finset.sum_nonneg fun n _ ↦ hγ_nn n l) (Nat.cast_nonneg _), ?_⟩
  simp_rw [gmmWeightUpdate_def, gmmEffectiveCount_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hγ_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- M-step updated mean vector `μ_l^{(t+1)} = N_l⁻¹ • ∑ n, γ_{nl} • h_n`. -/
noncomputable def gmmMeanUpdate {I₀ κ : Type*} [Fintype κ] (γ : κ → ℝ)
    (h : κ → EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
  (gmmEffectiveCount γ)⁻¹ • ∑ n : κ, γ n • h n

/-- Definitional expansion of `gmmMeanUpdate`. -/
theorem gmmMeanUpdate_def {I₀ κ : Type*} [Fintype κ] (γ : κ → ℝ)
    (h : κ → EuclideanSpace ℝ I₀) :
    gmmMeanUpdate γ h = (gmmEffectiveCount γ)⁻¹ • ∑ n : κ, γ n • h n := by rw [gmmMeanUpdate]

/-- M-step updated covariance matrix
`Σ_l^{(t+1)} = N_l⁻¹ • ∑ n, γ_{nl} • (h_n - μ_l^{(t+1)}) (h_n - μ_l^{(t+1)})^T`. -/
noncomputable def gmmCovUpdate {I₀ κ : Type*} [Fintype κ] (γ : κ → ℝ)
    (h : κ → EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  (gmmEffectiveCount γ)⁻¹ • ∑ n : κ, γ n • Matrix.vecMulVec
    (h n - gmmMeanUpdate γ h).ofLp (h n - gmmMeanUpdate γ h).ofLp

/-- Definitional expansion of `gmmCovUpdate`. -/
theorem gmmCovUpdate_def {I₀ κ : Type*} [Fintype κ] (γ : κ → ℝ)
    (h : κ → EuclideanSpace ℝ I₀) :
    gmmCovUpdate γ h = (gmmEffectiveCount γ)⁻¹ • ∑ n : κ, γ n • Matrix.vecMulVec
      (h n - gmmMeanUpdate γ h).ofLp (h n - gmmMeanUpdate γ h).ofLp := by rw [gmmCovUpdate]

/-- For nonnegative responsibilities `γ_{nl} ≥ 0` and positive effective count `N_l > 0`, the
M-step covariance update `gmmCovUpdate γ h` is positive semidefinite. -/
theorem gmmCovUpdate_posSemidef {I₀ κ : Type*} [Finite I₀] [Fintype κ] {γ : κ → ℝ}
    (hγ : ∀ n, 0 ≤ γ n) (hN : 0 < gmmEffectiveCount γ) (h : κ → EuclideanSpace ℝ I₀) :
    (gmmCovUpdate γ h).PosSemidef := by
  rw [gmmCovUpdate_def]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun n _ ↦ ?_)
    (inv_nonneg.mpr hN.le)
  refine Matrix.PosSemidef.smul ?_ (hγ n)
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (h n - gmmMeanUpdate γ h).ofLp

/-- Parameters `(π, μ, cov)` of an `L`-component Gaussian mixture model in `EuclideanSpace ℝ I₀`.
-/
structure GMMParams (I₀ : Type*) (L : ℕ) where
  /-- Component mixture weights `π_l`. -/
  weights : Fin L → ℝ
  /-- Component mean vectors `μ_l`. -/
  means : Fin L → EuclideanSpace ℝ I₀
  /-- Component covariance matrices `Σ_l`. -/
  covs : Fin L → Matrix I₀ I₀ ℝ

/-- One full E-step + M-step EM iteration updating `(π, μ, cov)` on sample vectors `h`. -/
noncomputable def gmmEMStep {I₀ κ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype κ] {L : ℕ}
    (h : κ → EuclideanSpace ℝ I₀) (params : GMMParams I₀ L) : GMMParams I₀ L :=
  let γ : κ → Fin L → ℝ := fun n l ↦
    gmmResponsibility params.weights params.means params.covs (h n) l
  { weights := fun l ↦ gmmWeightUpdate (fun n ↦ γ n l)
    means := fun l ↦ gmmMeanUpdate (fun n ↦ γ n l) h
    covs := fun l ↦ gmmCovUpdate (fun n ↦ γ n l) h }

/-- Under positive mixture densities on a nonempty sample, one EM iteration `gmmEMStep` preserves
nonnegativity and unit sum of component weights. -/
theorem gmmEMStep_weights_simplex {I₀ κ : Type*} [Fintype I₀] [DecidableEq I₀]
    [Fintype κ] [Nonempty κ] {L : ℕ} {h : κ → EuclideanSpace ℝ I₀} {params : GMMParams I₀ L}
    (hw : ∀ l, 0 ≤ params.weights l)
    (hden : ∀ n, 0 < gmmMixtureDensity params.weights params.means params.covs (h n)) :
    (∀ l : Fin L, 0 ≤ (gmmEMStep h params).weights l) ∧
      ∑ l : Fin L, (gmmEMStep h params).weights l = 1 :=
  gmmWeightUpdate_nonneg_and_sum_one
    (fun n l ↦ gmmResponsibility_nonneg hw params.means params.covs (h n) l)
    (fun n ↦ sum_gmmResponsibility_eq_one (hden n))

/-- Every updated component covariance matrix `(gmmEMStep h params).covs l` with positive effective
count is positive semidefinite. -/
theorem gmmEMStep_covs_posSemidef {I₀ κ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype κ] {L : ℕ}
    {h : κ → EuclideanSpace ℝ I₀} {params : GMMParams I₀ L} (hw : ∀ l, 0 ≤ params.weights l)
    (l : Fin L) (hN : 0 < gmmEffectiveCount
      (fun n ↦ gmmResponsibility params.weights params.means params.covs (h n) l)) :
    ((gmmEMStep h params).covs l).PosSemidef :=
  gmmCovUpdate_posSemidef (fun n ↦ gmmResponsibility_nonneg hw params.means params.covs (h n) l)
    hN h

/-- Execute `steps` EM iterations starting from initial GMM parameters `init`. -/
noncomputable def runGMMEM {I₀ κ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype κ] {L : ℕ}
    (h : κ → EuclideanSpace ℝ I₀) (steps : ℕ) (init : GMMParams I₀ L) : GMMParams I₀ L :=
  (gmmEMStep h)^[steps] init

/-- Cluster assignment predicate: `l` maximizes the responsibility vector `γ`. -/
def IsAssignedCluster {L : ℕ} (γ : Fin L → ℝ) (l : Fin L) : Prop := ∀ l' : Fin L, γ l' ≤ γ l

/-- Definitional expansion of `IsAssignedCluster`. -/
@[simp, grind =]
theorem isAssignedCluster_iff {L : ℕ} (γ : Fin L → ℝ) (l : Fin L) :
    IsAssignedCluster γ l ↔ ∀ l' : Fin L, γ l' ≤ γ l := by rw [IsAssignedCluster]

/-- For any positive number of clusters `L > 0`, at least one maximizing cluster exists. -/
theorem exists_assignedCluster {L : ℕ} (hL : 0 < L) (γ : Fin L → ℝ) :
    ∃ l : Fin L, IsAssignedCluster γ l := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ γ Finset.univ_nonempty
  exact ⟨l, fun l' ↦ hl l' (Finset.mem_univ l')⟩

/-- Deterministic argmax cluster assignment under GMM parameters `(π, μ, cov)`: selects a cluster
`l` maximizing posterior responsibility `gmmResponsibility params.weights params.means params.covs
h`. -/
noncomputable def gmmAssignCluster {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {L : ℕ}
    (hL : 0 < L) (params : GMMParams I₀ L) (h : EuclideanSpace ℝ I₀) : Fin L :=
  Classical.choose
    (exists_assignedCluster hL (gmmResponsibility params.weights params.means params.covs h))

/-- `gmmAssignCluster` produces a cluster satisfying `IsAssignedCluster` for posterior
responsibilities. -/
theorem gmmAssignCluster_spec {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {L : ℕ}
    (hL : 0 < L) (params : GMMParams I₀ L) (h : EuclideanSpace ℝ I₀) :
    IsAssignedCluster (gmmResponsibility params.weights params.means params.covs h)
      (gmmAssignCluster hL params h) :=
  Classical.choose_spec
    (exists_assignedCluster hL (gmmResponsibility params.weights params.means params.covs h))

variable {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

/-- Select the `k` nearest items in `cluster` to centroid `μ` under
`ProbabilityTheory.mahalanobisDist cov μ`. -/
noncomputable def selectKNNClosest {α : Type*} (cov : Matrix I₀ I₀ ℝ)
    (μ : EuclideanSpace ℝ I₀) (emb : α → EuclideanSpace ℝ I₀) (k : ℕ) (cluster : List α) :
    List α := by
  classical
  exact (cluster.insertionSort
    (fun a b ↦ ProbabilityTheory.mahalanobisDist cov μ (emb a) ≤
      ProbabilityTheory.mahalanobisDist cov μ (emb b))).take k

/-- Length of `selectKNNClosest`. -/
theorem selectKNNClosest_length {α : Type*} (cov : Matrix I₀ I₀ ℝ)
    (μ : EuclideanSpace ℝ I₀) (emb : α → EuclideanSpace ℝ I₀) (k : ℕ) (cluster : List α) :
    (selectKNNClosest cov μ emb k cluster).length = min k cluster.length := by
  classical simp [selectKNNClosest]

/-- Every selected nearest-neighbor element belongs to `cluster`. -/
theorem selectKNNClosest_mem {α : Type*} {cov : Matrix I₀ I₀ ℝ}
    {μ : EuclideanSpace ℝ I₀} {emb : α → EuclideanSpace ℝ I₀}
    {k : ℕ} {cluster : List α} {a : α} (ha : a ∈ selectKNNClosest cov μ emb k cluster) :
    a ∈ cluster := by
  classical rw [selectKNNClosest] at ha
  exact (List.mem_insertionSort _).mp (List.mem_of_mem_take ha)

/-- When `cluster.length ≤ k`, `selectKNNClosest` returns a permutation of `cluster`. -/
theorem selectKNNClosest_perm {α : Type*} (cov : Matrix I₀ I₀ ℝ)
    (μ : EuclideanSpace ℝ I₀) (emb : α → EuclideanSpace ℝ I₀)
    {k : ℕ} {cluster : List α} (hk : cluster.length ≤ k) :
    (selectKNNClosest cov μ emb k cluster).Perm cluster := by
  classical
  rw [selectKNNClosest, List.take_of_length_le (by simpa using hk)]
  exact List.perm_insertionSort _ _

/-- Correctness of `selectKNNClosest`: every selected item `a` is at least as close to `μ` in
Mahalanobis distance as any unselected item `b ∈ cluster`. -/
theorem selectKNNClosest_le_of_notMem {α : Type*} {cov : Matrix I₀ I₀ ℝ}
    {μ : EuclideanSpace ℝ I₀} {emb : α → EuclideanSpace ℝ I₀}
    {k : ℕ} {cluster : List α} {a b : α}
    (ha : a ∈ selectKNNClosest cov μ emb k cluster)
    (hb : b ∈ cluster) (hb_not : b ∉ selectKNNClosest cov μ emb k cluster) :
    ProbabilityTheory.mahalanobisDist cov μ (emb a) ≤
      ProbabilityTheory.mahalanobisDist cov μ (emb b) := by
  classical
  let r : α → α → Prop := fun x y ↦
    ProbabilityTheory.mahalanobisDist cov μ (emb x) ≤
      ProbabilityTheory.mahalanobisDist cov μ (emb y)
  have : Std.Total r := ⟨fun x y ↦ le_total _ _⟩
  have : IsTrans α r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  let sorted := cluster.insertionSort r
  have hpair : sorted.Pairwise r := List.pairwise_insertionSort r cluster
  have hsplit : sorted = sorted.take k ++ sorted.drop k := (List.take_append_drop k sorted).symm
  rw [hsplit, List.pairwise_append] at hpair
  have ha' : a ∈ sorted.take k := by simpa [selectKNNClosest, sorted, r] using ha
  have hb_not' : b ∉ sorted.take k := by simpa [selectKNNClosest, sorted, r] using hb_not
  have hb_drop : b ∈ sorted.drop k :=
    (List.mem_append.mp (hsplit ▸ (List.mem_insertionSort r).mpr hb)).resolve_left hb_not'
  exact hpair.2.2 a ha' b hb_drop

end MstepAndKNN

end Phase1GMM

/-! ### 2. Prototype Scoring Function -/

section PrototypeScoring

/-- Prototype scoring function `s(v₁, ..., v_k) = 1^T (v₁ ⊙ ... ⊙ v_k)`. -/
def prototypeScore {k b : ℕ} (v : Fin k → Fin b → ℝ) : ℝ := ∑ j : Fin b, ∏ i : Fin k, v i j

/-- Definitional expansion of `prototypeScore`. -/
theorem prototypeScore_def {k b : ℕ} :
    prototypeScore (k := k) (b := b) = fun v ↦ ∑ j : Fin b, ∏ i : Fin k, v i j := by
  ext v; rw [prototypeScore]

/-- Pointwise evaluation formula for `prototypeScore`. -/
@[simp, grind =]
theorem prototypeScore_apply {k b : ℕ} (v : Fin k → Fin b → ℝ) :
    prototypeScore v = ∑ j : Fin b, ∏ i : Fin k, v i j := by rw [prototypeScore]

/-- When `k = 2`, `prototypeScore` reduces to the Euclidean inner product `v 0 ⬝ᵥ v 1`. -/
theorem prototypeScore_fin2_eq_dotProduct {b : ℕ} (v : Fin 2 → Fin b → ℝ) :
    prototypeScore v = v 0 ⬝ᵥ v 1 := by simp [prototypeScore_apply, Fin.prod_univ_two, dotProduct]

/-- `prototypeScore` is invariant under arbitrary permutations of the `k` input vectors. -/
theorem prototypeScore_perm {k b : ℕ} (σ : Equiv.Perm (Fin k)) (v : Fin k → Fin b → ℝ) :
    prototypeScore (v ∘ σ) = prototypeScore v := by
  simp only [prototypeScore_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Equiv.prod_comp σ (fun i ↦ v i j)

/-- `prototypeScore` is nonnegative for entrywise nonnegative vectors. -/
theorem prototypeScore_nonneg {k b : ℕ} {v : Fin k → Fin b → ℝ} (hv : ∀ i j, 0 ≤ v i j) :
    0 ≤ prototypeScore v := by
  rw [prototypeScore_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hv i j

/-- Scalar multiplication count `(k - 1) * b` of computing `prototypeScore` directly. -/
def prototypeScoreMulCount (k b : ℕ) : ℕ := (k - 1) * b

/-- Definitional expansion of `prototypeScoreMulCount`. -/
@[simp, grind =]
theorem prototypeScoreMulCount_def (k b : ℕ) : prototypeScoreMulCount k b = (k - 1) * b := by
  rw [prototypeScoreMulCount]

/-- Scalar multiplication count `(k * (k - 1) / 2) * b` for all pairwise inner products among `k`
vectors in `ℝ^b`. -/
def pairwiseInnerProdMulCount (k b : ℕ) : ℕ := (k * (k - 1) / 2) * b

/-- Definitional expansion of `pairwiseInnerProdMulCount`. -/
@[simp, grind =]
theorem pairwiseInnerProdMulCount_def (k b : ℕ) :
    pairwiseInnerProdMulCount k b = (k * (k - 1) / 2) * b := by rw [pairwiseInnerProdMulCount]

/-- `pairwiseInnerProdMulCount` equals `Nat.choose k 2 * b`. -/
theorem pairwiseInnerProdMulCount_eq_choose (k b : ℕ) :
    pairwiseInnerProdMulCount k b = Nat.choose k 2 * b := by
  rw [pairwiseInnerProdMulCount_def, Nat.choose_two_right]

/-- At `k = 2`, the direct multiplication count matches the pairwise inner product count. -/
theorem prototypeScoreMulCount_eq_pairwise_two (b : ℕ) :
    prototypeScoreMulCount 2 b = pairwiseInnerProdMulCount 2 b := by
  simp [prototypeScoreMulCount_def, pairwiseInnerProdMulCount_def]

/-- For `k ≥ 2`, `prototypeScore` uses no more scalar multiplications than pairwise inner
products. -/
theorem prototypeScoreMulCount_le_pairwise {k : ℕ} (hk : 2 ≤ k) (b : ℕ) :
    prototypeScoreMulCount k b ≤ pairwiseInnerProdMulCount k b := by
  rw [prototypeScoreMulCount_def, pairwiseInnerProdMulCount_def]
  refine Nat.mul_le_mul_right b ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
  rw [Nat.mul_comm k (k - 1)]
  exact Nat.mul_le_mul_left (k - 1) hk

/-- For `k ≥ 3` and `b ≥ 1`, `prototypeScore` uses strictly fewer scalar multiplications than
pairwise inner products. -/
theorem prototypeScoreMulCount_lt_pairwise {k b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) :
    prototypeScoreMulCount k b < pairwiseInnerProdMulCount k b := by
  rw [prototypeScoreMulCount_def, pairwiseInnerProdMulCount_def]
  refine Nat.mul_lt_mul_of_pos_right ?_ hb
  refine (Nat.lt_div_iff_mul_lt' (Nat.even_mul_pred_self k).two_dvd _).mpr ?_
  have : 0 < k - 1 := by omega
  nlinarith

end PrototypeScoring

/-! ### 3. Matching Tensors X_l, Y_l and Feature Masking -/

section MatchingTensors

/-- Dependent $k$-tuple index `∀ i : Fin k, Fin (dims i)` into an order-$k$ matching tensor. -/
abbrev TupleIndex {k : ℕ} (dims : Fin k → ℕ) : Type := ∀ i : Fin k, Fin (dims i)

/-- Raw order-$k$ matching tensor `X_l[i₁, ..., i_k] = s(h_{G_1}^{i₁}, ..., h_{G_k}^{i_k})`. -/
def rawMatchingTensor {k b : ℕ} {dims : Fin k → ℕ}
    (nodeEmb : ∀ i : Fin k, Fin (dims i) → Fin b → ℝ) (idx : TupleIndex dims) : ℝ :=
  prototypeScore (fun i ↦ nodeEmb i (idx i))

/-- Definitional expansion of `rawMatchingTensor`. -/
theorem rawMatchingTensor_def {k b : ℕ} {dims : Fin k → ℕ}
    (nodeEmb : ∀ i : Fin k, Fin (dims i) → Fin b → ℝ) :
    rawMatchingTensor nodeEmb = fun idx ↦ prototypeScore (fun i ↦ nodeEmb i (idx i)) := by
  ext idx; rw [rawMatchingTensor]

/-- Pointwise evaluation formula for `rawMatchingTensor`. -/
@[simp, grind =]
theorem rawMatchingTensor_apply {k b : ℕ} {dims : Fin k → ℕ}
    (nodeEmb : ∀ i : Fin k, Fin (dims i) → Fin b → ℝ) (idx : TupleIndex dims) :
    rawMatchingTensor nodeEmb idx = prototypeScore (fun i ↦ nodeEmb i (idx i)) := by
  rw [rawMatchingTensor]

/-- Slice-wise softmax operation `u_{k'}^1(X)` along dimension `k'`. -/
noncomputable def sliceSoftmax {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) : ℝ :=
  Finset.softmax Finset.univ (fun j ↦ X (Function.update idx k' j)) (idx k')

/-- Definitional expansion of `sliceSoftmax`. -/
theorem sliceSoftmax_def {k : ℕ} {dims : Fin k → ℕ} (X : TupleIndex dims → ℝ) (k' : Fin k) :
    sliceSoftmax X k' =
      fun idx ↦ Finset.softmax Finset.univ (fun j ↦ X (Function.update idx k' j)) (idx k') := by
  ext idx; rw [sliceSoftmax]

/-- Pointwise evaluation formula for `sliceSoftmax`. -/
@[simp, grind =]
theorem sliceSoftmax_apply {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    sliceSoftmax X k' idx =
      Finset.softmax Finset.univ (fun j ↦ X (Function.update idx k' j)) (idx k') := by
  rw [sliceSoftmax]

/-- Whenever `0 < dims k'`, every entry of `sliceSoftmax` is strictly positive. -/
theorem sliceSoftmax_pos {k : ℕ} {dims : Fin k → ℕ} (hdims : ∀ i, 0 < dims i)
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    0 < sliceSoftmax X k' idx := by
  have : Nonempty (Fin (dims k')) := Fin.pos_iff_nonempty.mp (hdims k')
  rw [sliceSoftmax_apply]; exact Finset.softmax_pos Finset.univ_nonempty _ _

/-- Every entry of `sliceSoftmax` is at most `1`. -/
theorem sliceSoftmax_le_one {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    sliceSoftmax X k' idx ≤ 1 := by
  rw [sliceSoftmax_apply]; exact Finset.softmax_le_one _ (Finset.mem_univ _)

/-- Along any fiber in dimension `k'`, `sliceSoftmax` sums to `1` provided `0 < dims k'`. -/
theorem sum_sliceSoftmax_eq_one {k : ℕ} {dims : Fin k → ℕ} (hdims : ∀ i, 0 < dims i)
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    ∑ j : Fin (dims k'), sliceSoftmax X k' (Function.update idx k' j) = 1 := by
  have : Nonempty (Fin (dims k')) := Fin.pos_iff_nonempty.mp (hdims k')
  have hcong : ∀ j : Fin (dims k'),
      sliceSoftmax X k' (Function.update idx k' j) =
        Finset.softmax Finset.univ (fun r ↦ X (Function.update idx k' r)) j := fun j ↦ by
    rw [sliceSoftmax_apply, Function.update_self]
    congr 1; funext r; simp only [Function.update_idem]
  simp_rw [hcong]; exact Finset.sum_softmax Finset.univ_nonempty _

/-- Slice-wise sigmoid-averaged score `u_{k'}^2(X) = σ(∑ j, X[..., j, ...]) / |V_{k'}|`. -/
noncomputable def sliceSigmoidAvg {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) : ℝ :=
  Real.sigmoid (∑ j : Fin (dims k'), X (Function.update idx k' j)) / (dims k' : ℝ)

/-- Definitional expansion of `sliceSigmoidAvg`. -/
theorem sliceSigmoidAvg_def {k : ℕ} {dims : Fin k → ℕ} (X : TupleIndex dims → ℝ) (k' : Fin k) :
    sliceSigmoidAvg X k' = fun idx ↦
      Real.sigmoid (∑ j : Fin (dims k'), X (Function.update idx k' j)) / (dims k' : ℝ) := by
  ext idx; rw [sliceSigmoidAvg]

/-- Pointwise evaluation formula for `sliceSigmoidAvg`. -/
@[simp, grind =]
theorem sliceSigmoidAvg_apply {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    sliceSigmoidAvg X k' idx =
      Real.sigmoid (∑ j : Fin (dims k'), X (Function.update idx k' j)) / (dims k' : ℝ) := by
  rw [sliceSigmoidAvg]

/-- Whenever `0 < dims k'`, every entry of `sliceSigmoidAvg` is strictly positive. -/
theorem sliceSigmoidAvg_pos {k : ℕ} {dims : Fin k → ℕ} (hdims : ∀ i, 0 < dims i)
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    0 < sliceSigmoidAvg X k' idx := by
  rw [sliceSigmoidAvg_apply]; exact div_pos (Real.sigmoid_pos _) (Nat.cast_pos.mpr (hdims k'))

/-- Whenever `0 < dims k'`, every entry of `sliceSigmoidAvg` is strictly less than `1`. -/
theorem sliceSigmoidAvg_lt_one {k : ℕ} {dims : Fin k → ℕ} (hdims : ∀ i, 0 < dims i)
    (X : TupleIndex dims → ℝ) (k' : Fin k) (idx : TupleIndex dims) :
    sliceSigmoidAvg X k' idx < 1 := by
  rw [sliceSigmoidAvg_apply]
  exact (div_lt_one (Nat.cast_pos.mpr (hdims k'))).mpr
    (lt_of_lt_of_le (Real.sigmoid_lt_one _) (Nat.one_le_cast.mpr (hdims k')))

/-- Normalized order-$k$ matching tensor `Y_l = k⁻¹ * ∑ k', u_{k'}^1(X) ⊙ u_{k'}^2(X)`. -/
noncomputable def normMatchingTensor {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (idx : TupleIndex dims) : ℝ :=
  (∑ k' : Fin k, sliceSoftmax X k' idx * sliceSigmoidAvg X k' idx) / (k : ℝ)

/-- Definitional expansion of `normMatchingTensor`. -/
theorem normMatchingTensor_def {k : ℕ} {dims : Fin k → ℕ} (X : TupleIndex dims → ℝ) :
    normMatchingTensor X =
      fun idx ↦ (∑ k' : Fin k, sliceSoftmax X k' idx * sliceSigmoidAvg X k' idx) / (k : ℝ) := by
  ext idx; rw [normMatchingTensor]

/-- Pointwise evaluation formula for `normMatchingTensor`. -/
@[simp, grind =]
theorem normMatchingTensor_apply {k : ℕ} {dims : Fin k → ℕ}
    (X : TupleIndex dims → ℝ) (idx : TupleIndex dims) :
    normMatchingTensor X idx =
      (∑ k' : Fin k, sliceSoftmax X k' idx * sliceSigmoidAvg X k' idx) / (k : ℝ) := by
  rw [normMatchingTensor]

/-- For `k ≥ 1` and positive graph sizes `dims i > 0`, every entry of `normMatchingTensor` is
strictly positive. -/
theorem normMatchingTensor_pos {k : ℕ} (hk : 0 < k) {dims : Fin k → ℕ}
    (hdims : ∀ i, 0 < dims i) (X : TupleIndex dims → ℝ) (idx : TupleIndex dims) :
    0 < normMatchingTensor X idx := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [normMatchingTensor_apply]
  exact div_pos (Finset.sum_pos
    (fun k' _ ↦ mul_pos (sliceSoftmax_pos hdims X k' idx) (sliceSigmoidAvg_pos hdims X k' idx))
    Finset.univ_nonempty) (Nat.cast_pos.mpr hk)

/-- For `k ≥ 1` and positive graph sizes `dims i > 0`, every entry of `normMatchingTensor` is
strictly less than `1`. -/
theorem normMatchingTensor_lt_one {k : ℕ} (hk : 0 < k) {dims : Fin k → ℕ}
    (hdims : ∀ i, 0 < dims i) (X : TupleIndex dims → ℝ) (idx : TupleIndex dims) :
    normMatchingTensor X idx < 1 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [normMatchingTensor_apply]
  refine (div_lt_one (Nat.cast_pos.mpr hk)).mpr ?_
  have hterm : ∀ k' ∈ (Finset.univ : Finset (Fin k)),
      sliceSoftmax X k' idx * sliceSigmoidAvg X k' idx < (1 : ℝ) := fun k' _ ↦
    lt_of_lt_of_le (mul_lt_of_lt_one_right (sliceSoftmax_pos hdims X k' idx)
      (sliceSigmoidAvg_lt_one hdims X k' idx)) (sliceSoftmax_le_one X k' idx)
  simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm

/-- Feature-coincidence masking of the matching tensor `Y_l`: zeroes tuples whose node feature
vectors do not all coincide. -/
noncomputable def maskedMatchingTensor {k : ℕ} {dims : Fin k → ℕ} {α : Type*}
    (feat : ∀ i : Fin k, Fin (dims i) → α) (Y : TupleIndex dims → ℝ) (idx : TupleIndex dims) :
    ℝ := by
  classical
  exact if ∀ i j : Fin k, feat i (idx i) = feat j (idx j) then Y idx else 0

/-- When all node features in the tuple coincide, `maskedMatchingTensor` preserves `Y idx`. -/
theorem maskedMatchingTensor_eq_of_match {k : ℕ} {dims : Fin k → ℕ} {α : Type*}
    (feat : ∀ i : Fin k, Fin (dims i) → α) (Y : TupleIndex dims → ℝ)
    {idx : TupleIndex dims} (h : ∀ i j : Fin k, feat i (idx i) = feat j (idx j)) :
    maskedMatchingTensor feat Y idx = Y idx := by
  classical
  rw [maskedMatchingTensor]; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

/-- Whenever two nodes in the tuple have mismatched features, `maskedMatchingTensor` returns `0`.
-/
theorem maskedMatchingTensor_eq_zero_of_mismatch {k : ℕ} {dims : Fin k → ℕ} {α : Type*}
    (feat : ∀ i : Fin k, Fin (dims i) → α) (Y : TupleIndex dims → ℝ)
    {idx : TupleIndex dims} (h : ∃ i j : Fin k, feat i (idx i) ≠ feat j (idx j)) :
    maskedMatchingTensor feat Y idx = 0 := by
  classical
  rw [maskedMatchingTensor]
  exact ite_eq_right_iff.mpr fun hm ↦ let ⟨i, j, hij⟩ := h; (hij (hm i j)).elim

/-- Feature masking preserves nonnegativity of `Y`. -/
theorem maskedMatchingTensor_nonneg {k : ℕ} {dims : Fin k → ℕ} {α : Type*}
    (feat : ∀ i : Fin k, Fin (dims i) → α) {Y : TupleIndex dims → ℝ}
    (hY : ∀ idx, 0 ≤ Y idx) (idx : TupleIndex dims) :
    0 ≤ maskedMatchingTensor feat Y idx := by
  classical
  rw [maskedMatchingTensor]; split_ifs <;> [exact hY idx; exact le_rfl]

end MatchingTensors

/-! ### 4. Iterative Subgraph Search, Connectedness, Retrieval & Neighbor-Tuple Example -/

section SubgraphSearch

/-- State of a single search session, bundling the selected node lists `lists i`, the decayed
matching weights `weights`, and the nonemptiness and walk-chain invariants. -/
structure SearchSessionState {k : ℕ} {V : Fin k → Type*}
    (G : ∀ i : Fin k, SimpleGraph (V i)) where
  /-- Node lists `𝒮₁, ..., 𝒮_k` selected along the search trajectory. -/
  lists : ∀ i : Fin k, List (V i)
  /-- Current decayed matching tensor weights. -/
  weights : (∀ i : Fin k, V i) → ℝ
  /-- Each node list is nonempty after initialization. -/
  nonempty : ∀ i : Fin k, lists i ≠ []
  /-- Consecutive vertices in each `lists i` form an edge walk in `G i`. -/
  isChain : ∀ i : Fin k, (lists i).IsChain (G i).Adj

/-- Latest selected vertex in each graph during a search session. -/
def SearchSessionState.latestVertices {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (st : SearchSessionState G) (i : Fin k) : V i :=
  (st.lists i).getLast (st.nonempty i)

/-- Pointwise evaluation formula for `SearchSessionState.latestVertices`. -/
@[simp, grind =]
theorem SearchSessionState.latestVertices_apply {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (st : SearchSessionState G) (i : Fin k) :
    st.latestVertices i = (st.lists i).getLast (st.nonempty i) := by
  rw [SearchSessionState.latestVertices]

/-- Valid next-step tuple candidates: Cartesian product of the neighbor sets of `latest` in
each graph `G i`. -/
def neighborTupleCandidates {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (latest : ∀ i : Fin k, V i) : Finset (∀ i : Fin k, V i) :=
  Fintype.piFinset fun i ↦ (G i).neighborFinset (latest i)

/-- Definitional expansion of `neighborTupleCandidates`. -/
theorem neighborTupleCandidates_def {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    neighborTupleCandidates G =
      fun latest ↦ Fintype.piFinset fun i ↦ (G i).neighborFinset (latest i) := by
  ext latest; rw [neighborTupleCandidates]

/-- Membership characterization for `neighborTupleCandidates`. -/
@[simp, grind =]
theorem mem_neighborTupleCandidates {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i : Fin k, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
    {latest u : ∀ i : Fin k, V i} :
    u ∈ neighborTupleCandidates G latest ↔ ∀ i : Fin k, (G i).Adj (latest i) (u i) := by
  simp [neighborTupleCandidates, Fintype.mem_piFinset, SimpleGraph.mem_neighborFinset]

/-- Decay weight update along every coordinate slice passing through the selected tuple `u`. -/
def decaySliceWeights {k : ℕ} {V : Fin k → Type*} [∀ i, DecidableEq (V i)]
    (decayFactor : ℝ) (u : ∀ i : Fin k, V i) (weights : (∀ i : Fin k, V i) → ℝ)
    (idx : ∀ i : Fin k, V i) : ℝ :=
  weights idx * ∏ i : Fin k, (if idx i = u i then decayFactor else 1)

/-- Definitional expansion of `decaySliceWeights`. -/
theorem decaySliceWeights_def {k : ℕ} {V : Fin k → Type*} [∀ i, DecidableEq (V i)]
    (decayFactor : ℝ) (u : ∀ i : Fin k, V i) (weights : (∀ i : Fin k, V i) → ℝ) :
    decaySliceWeights decayFactor u weights =
      fun idx ↦ weights idx * ∏ i : Fin k, (if idx i = u i then decayFactor else 1) := by
  ext idx; rw [decaySliceWeights]

/-- Pointwise evaluation formula for `decaySliceWeights`. -/
@[simp, grind =]
theorem decaySliceWeights_apply {k : ℕ} {V : Fin k → Type*} [∀ i, DecidableEq (V i)]
    (decayFactor : ℝ) (u : ∀ i : Fin k, V i) (weights : (∀ i : Fin k, V i) → ℝ)
    (idx : ∀ i : Fin k, V i) :
    decaySliceWeights decayFactor u weights idx =
      weights idx * ∏ i : Fin k, (if idx i = u i then decayFactor else 1) := by
  rw [decaySliceWeights]

/-- `decaySliceWeights` preserves nonnegativity when `0 ≤ decayFactor`. -/
theorem decaySliceWeights_nonneg {k : ℕ} {V : Fin k → Type*} [∀ i, DecidableEq (V i)]
    {decayFactor : ℝ} (hd : 0 ≤ decayFactor) (u : ∀ i : Fin k, V i)
    {weights : (∀ i : Fin k, V i) → ℝ} (hw : ∀ idx, 0 ≤ weights idx) (idx : ∀ i : Fin k, V i) :
    0 ≤ decaySliceWeights decayFactor u weights idx := by
  rw [decaySliceWeights_apply]
  refine mul_nonneg (hw idx) (Finset.prod_nonneg fun i _ ↦ ?_)
  split_ifs <;> [exact hd; exact zero_le_one]

/-- Select the `b`-th highest-scoring tuple (0-indexed) over all vertex combinations for
session `b` initialization. -/
noncomputable def kthBestTuple {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (weights : (∀ i : Fin k, V i) → ℝ) (b : ℕ) : ∀ i : Fin k, V i := by
  classical
  let sorted := (Finset.univ : Finset (∀ i : Fin k, V i)).toList.insertionSort
    (fun u v ↦ weights v ≤ weights u)
  have hlen : 0 < sorted.length := by
    rw [List.length_insertionSort, Finset.length_toList]; exact Fintype.card_pos
  exact sorted[min b (sorted.length - 1)]'(Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    (Nat.sub_lt hlen zero_lt_one))

/-- At session index `b = 0`, `kthBestTuple weights 0` attains the global maximum of `weights`.
-/
theorem kthBestTuple_zero_max {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (weights : (∀ i : Fin k, V i) → ℝ) (u : ∀ i : Fin k, V i) :
    weights u ≤ weights (kthBestTuple weights 0) := by
  classical
  let r : (∀ i : Fin k, V i) → (∀ i : Fin k, V i) → Prop := fun x y ↦ weights y ≤ weights x
  have : Std.Total r := ⟨fun x y ↦ le_total _ _⟩
  have : IsTrans (∀ i : Fin k, V i) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
  let sorted := (Finset.univ : Finset (∀ i : Fin k, V i)).toList.insertionSort r
  have hpair : sorted.Pairwise r := List.pairwise_insertionSort r _
  have hlen : 0 < sorted.length := by
    rw [List.length_insertionSort, Finset.length_toList]; exact Fintype.card_pos
  have h0 : kthBestTuple weights 0 = sorted[0]'hlen := by simp [kthBestTuple, sorted, r]
  rw [h0]
  have hu_mem : u ∈ sorted :=
    (List.mem_insertionSort r).mpr (Finset.mem_toList.mpr (Finset.mem_univ u))
  rcases List.getElem_of_mem hu_mem with ⟨j, hj, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpair 0 j hlen hj hjpos

/-- Initialize search session `b` by picking the `b`-th highest-scoring tuple and decaying
weights along its slices. -/
noncomputable def initSearchSession {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) (decayFactor : ℝ)
    (weights : (∀ i : Fin k, V i) → ℝ) (b : ℕ) : SearchSessionState G :=
  let u₀ := kthBestTuple weights b
  { lists := fun i ↦ [u₀ i]
    weights := decaySliceWeights decayFactor u₀ weights
    nonempty := fun i ↦ List.cons_ne_nil (u₀ i) []
    isChain := fun i ↦ List.IsChain.singleton (u₀ i) }

/-- Perform one iteration of subgraph search: stop if any subgraph size exceeds `maxSubgraphSize`
or no neighbor tuple exists; otherwise append the maximizing neighbor tuple and decay slice
weights. -/
noncomputable def searchStep {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (decayFactor : ℝ) (maxSubgraphSize : ℕ) (st : SearchSessionState G) :
    SearchSessionState G := by
  classical
  let cands := neighborTupleCandidates G st.latestVertices
  exact if hstop : (∃ i : Fin k, maxSubgraphSize < (st.lists i).toFinset.card) ∨
      ¬ cands.Nonempty then st
  else
    let hmax := Finset.exists_max_image cands st.weights (not_not.mp (not_or.mp hstop).2)
    let u := Classical.choose hmax
    have hu : u ∈ cands := (Classical.choose_spec hmax).1
    { lists := fun i ↦ st.lists i ++ [u i]
      weights := decaySliceWeights decayFactor u st.weights
      nonempty := fun i ↦ List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      isChain := fun i ↦ List.IsChain.append (st.isChain i) (List.IsChain.singleton _)
        fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast (st.nonempty i)] at hx
          rw [(Option.mem_some_iff.mp hx).symm, (Option.mem_some_iff.mp hy).symm]
          exact mem_neighborTupleCandidates.mp hu i }

/-- Execute at most `maxIter` iterations of `searchStep` from initial state `init`. -/
noncomputable def runSearchSession {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) (init : SearchSessionState G) :
    SearchSessionState G :=
  (searchStep G decayFactor maxSubgraphSize)^[maxIter] init

/-- Each `searchStep` increases every list length by at most `1`. -/
theorem searchStep_length_le {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (decayFactor : ℝ) (maxSubgraphSize : ℕ) (st : SearchSessionState G) (i : Fin k) :
    ((searchStep G decayFactor maxSubgraphSize st).lists i).length ≤ (st.lists i).length + 1 := by
  classical rw [searchStep]; split_ifs <;> [exact Nat.le_succ _; simp]

/-- After `maxIter` search steps, every vertex list has length at most `(init.lists i).length +
maxIter`. -/
theorem runSearchSession_length_le {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) (init : SearchSessionState G) (i : Fin k) :
    ((runSearchSession G decayFactor maxIter maxSubgraphSize init).lists i).length ≤
      (init.lists i).length + maxIter := by
  induction maxIter with
  | zero => simp [runSearchSession]
  | succ n ih =>
    rw [runSearchSession, Function.iterate_succ_apply', ← runSearchSession]
    exact le_trans (searchStep_length_le G decayFactor maxSubgraphSize _ i) (by omega)

private lemma reachable_head_of_isChain {V : Type*} (G : SimpleGraph V) :
    ∀ (a : V) (t : List V), (a :: t).IsChain G.Adj →
      ∀ (v : V) (hv : v ∈ a :: t),
        (G.induce {w | w ∈ a :: t}).Reachable ⟨a, List.mem_cons_self⟩ ⟨v, hv⟩
  | a, [], _, v, hv => by
    have hva : v = a := List.mem_singleton.mp hv
    subst hva; exact SimpleGraph.Reachable.refl _
  | a, b :: t, hchain, v, hv => by
    have ⟨hab, ht⟩ := List.isChain_cons_cons.mp hchain
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · let incl : G.induce {w | w ∈ b :: t} →g G.induce {w | w ∈ a :: b :: t} :=
        ⟨fun x ↦ ⟨x.1, List.mem_cons_of_mem a x.2⟩, fun h ↦ h⟩
      have hab' : (G.induce {w | w ∈ a :: b :: t}).Adj
          ⟨a, List.mem_cons_self⟩ ⟨b, List.mem_cons_of_mem a List.mem_cons_self⟩ := hab
      exact hab'.reachable.trans ((reachable_head_of_isChain G b t ht v hv').map incl)

/-- **Induced subgraph connectedness**: for any nonempty vertex list `l` satisfying
`l.IsChain G.Adj`, the induced subgraph `G.induce {v | v ∈ l}` is connected (and nonempty). -/
theorem inducedSubgraph_connected_of_isChain {V : Type*} (G : SimpleGraph V)
    {l : List V} (hl : l ≠ []) (hchain : l.IsChain G.Adj) :
    (G.induce {v | v ∈ l}).Connected := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t =>
    exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr
      ⟨⟨a, List.mem_cons_self⟩, fun ⟨v, hv⟩ ↦ reachable_head_of_isChain G a t hchain v hv⟩

/-- Induced vertex set cardinality is bounded by the walk-list length. -/
theorem inducedSubgraph_ncard_le_length {V : Type*} (l : List V) :
    Set.ncard {v : V | v ∈ l} ≤ l.length := by
  classical
  have hset : ({v : V | v ∈ l} : Set V) = (l.toFinset : Set V) := by ext v; simp
  rw [hset, Set.ncard_coe_finset]; exact l.toFinset_card_le

/-- **Connectedness invariant of `runSearchSession`**: for every graph `i`, the discovered
induced subgraph `(G i).induce {v | v ∈ lists i}` is connected (and nonempty) with vertex
cardinality at most `(lists i).length`. -/
theorem runSearchSession_connected {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin k, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) (init : SearchSessionState G) (i : Fin k) :
    let st := runSearchSession G decayFactor maxIter maxSubgraphSize init
    ((G i).induce {v | v ∈ st.lists i}).Connected ∧
      Set.ncard {v | v ∈ st.lists i} ≤ (st.lists i).length :=
  ⟨inducedSubgraph_connected_of_isChain (G i)
      ((runSearchSession G decayFactor maxIter maxSubgraphSize init).nonempty i)
      ((runSearchSession G decayFactor maxIter maxSubgraphSize init).isChain i),
   inducedSubgraph_ncard_le_length _⟩

/-- Induced `SimpleGraph.Subgraph` of `G i` extracted from a session state `st`. -/
def sessionSubgraph {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (st : SearchSessionState G) (i : Fin k) :
    (G i).Subgraph :=
  (⊤ : (G i).Subgraph).induce {v | v ∈ st.lists i}

/-- Every `sessionSubgraph` is connected (and nonempty). -/
theorem sessionSubgraph_connected {k : ℕ} {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (st : SearchSessionState G) (i : Fin k) :
    (sessionSubgraph st i).Connected := by
  rw [sessionSubgraph, SimpleGraph.Subgraph.connected_iff',
    ← SimpleGraph.induce_eq_coe_induce_top]
  exact inducedSubgraph_connected_of_isChain (G i) (st.nonempty i) (st.isChain i)

/-- Retrieve the induced subgraph `sessionSubgraph st i` maximizing `pGNN i` across `i : Fin k`.
-/
noncomputable def retrieveSessionCandidate {k : ℕ} (hk : 0 < k) {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ)
    (st : SearchSessionState G) : Σ i : Fin k, (G i).Subgraph :=
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let i₀ := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i ↦ pGNN i (sessionSubgraph st i)) Finset.univ_nonempty)
  ⟨i₀, sessionSubgraph st i₀⟩

/-- `retrieveSessionCandidate` returns a connected subgraph. -/
theorem retrieveSessionCandidate_connected {k : ℕ} (hk : 0 < k) {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ)
    (st : SearchSessionState G) :
    (retrieveSessionCandidate hk pGNN st).2.Connected := by
  rw [retrieveSessionCandidate]; exact sessionSubgraph_connected st _

/-- `retrieveSessionCandidate` maximizes `pGNN` across all `k` subgraphs of the session. -/
theorem retrieveSessionCandidate_max {k : ℕ} (hk : 0 < k) {V : Fin k → Type*}
    {G : ∀ i : Fin k, SimpleGraph (V i)} (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ)
    (st : SearchSessionState G) (i : Fin k) :
    pGNN i (sessionSubgraph st i) ≤
      pGNN (retrieveSessionCandidate hk pGNN st).1 (retrieveSessionCandidate hk pGNN st).2 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [retrieveSessionCandidate]
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j ↦ pGNN j (sessionSubgraph st j)) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Select the candidate prototype graph maximizing `pGNN` across `budget` search sessions. -/
noncomputable def selectBestPrototype {budget k : ℕ} (hb : 0 < budget) (hk : 0 < k)
    {V : Fin k → Type*} {G : ∀ i : Fin k, SimpleGraph (V i)}
    (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ)
    (sessions : Fin budget → SearchSessionState G) : Σ i : Fin k, (G i).Subgraph :=
  have : Nonempty (Fin budget) := Fin.pos_iff_nonempty.mp hb
  let cands := fun b ↦ retrieveSessionCandidate hk pGNN (sessions b)
  cands (Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin budget))
    (fun b ↦ pGNN (cands b).1 (cands b).2) Finset.univ_nonempty))

/-- The final prototype graph selected by `selectBestPrototype` is connected. -/
theorem selectBestPrototype_connected {budget k : ℕ} (hb : 0 < budget) (hk : 0 < k)
    {V : Fin k → Type*} {G : ∀ i : Fin k, SimpleGraph (V i)}
    (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ) (sessions : Fin budget → SearchSessionState G) :
    (selectBestPrototype hb hk pGNN sessions).2.Connected := by
  rw [selectBestPrototype]; exact retrieveSessionCandidate_connected hk pGNN _

/-- `selectBestPrototype` achieves the maximum `pGNN` across all `budget` sessions and all `k`
graphs in the cluster subset. -/
theorem selectBestPrototype_max {budget k : ℕ} (hb : 0 < budget) (hk : 0 < k)
    {V : Fin k → Type*} {G : ∀ i : Fin k, SimpleGraph (V i)}
    (pGNN : ∀ i : Fin k, (G i).Subgraph → ℝ) (sessions : Fin budget → SearchSessionState G)
    (b : Fin budget) (i : Fin k) :
    pGNN i (sessionSubgraph (sessions b) i) ≤
      pGNN (selectBestPrototype hb hk pGNN sessions).1
        (selectBestPrototype hb hk pGNN sessions).2 := by
  have : Nonempty (Fin budget) := Fin.pos_iff_nonempty.mp hb
  rw [selectBestPrototype]
  let cands := fun s ↦ retrieveSessionCandidate hk pGNN (sessions s)
  exact le_trans (retrieveSessionCandidate_max hk pGNN (sessions b) i)
    ((Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin budget))
      (fun s ↦ pGNN (cands s).1 (cands s).2) Finset.univ_nonempty)).2 b (Finset.mem_univ b))

/-! #### Neighbor-Tuple Iteration Witness on Three Concrete Graphs -/

/-- Adjacency predicate for the 6-vertex graph `G₁` (`0..5` corresponding to `1..6`). -/
@[expose] def exG1Adj (u v : Fin 6) : Bool :=
  let a := min u.val v.val; let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 0 && b == 3) ||
    (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 4 && b == 5)

/-- Adjacency predicate for the 5-vertex graph `G₂` (`0..4` corresponding to `1..5`). -/
@[expose] def exG2Adj (u v : Fin 5) : Bool :=
  let a := min u.val v.val; let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
    (a == 2 && b == 3) || (a == 2 && b == 4) || (a == 3 && b == 4)

/-- Adjacency predicate for the 5-vertex graph `G₃` (`0..4` corresponding to `1..5`). -/
@[expose] def exG3Adj (u v : Fin 5) : Bool :=
  let a := min u.val v.val; let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
    (a == 2 && b == 3) || (a == 2 && b == 4)

/-- Concrete 6-vertex graph `G₁` (`0..5` corresponding to `1..6`). -/
@[expose] def exG1 : SimpleGraph (Fin 6) where
  Adj u v := exG1Adj u v = true
  symm := ⟨fun u v h ↦ by simpa [exG1Adj, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Concrete 5-vertex graph `G₂` (`0..4` corresponding to `1..5`). -/
@[expose] def exG2 : SimpleGraph (Fin 5) where
  Adj u v := exG2Adj u v = true
  symm := ⟨fun u v h ↦ by simpa [exG2Adj, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Concrete 5-vertex graph `G₃` (`0..4` corresponding to `1..5`). -/
@[expose] def exG3 : SimpleGraph (Fin 5) where
  Adj u v := exG3Adj u v = true
  symm := ⟨fun u v h ↦ by simpa [exG3Adj, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Vertex counts `(6, 5, 5)` of the three example graphs. -/
abbrev exDims (i : Fin 3) : ℕ := if i.val = 0 then 6 else 5

/-- Family of three concrete graphs `(G₁, G₂, G₃)`. -/
@[expose] def exGraphs : ∀ i : Fin 3, SimpleGraph (Fin (exDims i))
  | ⟨0, _⟩ => exG1
  | ⟨1, _⟩ => exG2
  | ⟨2, _⟩ => exG3

/-- Decidable adjacency for `exG1`. -/
local instance instDecidableExG1 : DecidableRel exG1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exG1Adj u v = true))

/-- Decidable adjacency for `exG2`. -/
local instance instDecidableExG2 : DecidableRel exG2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exG2Adj u v = true))

/-- Decidable adjacency for `exG3`. -/
local instance instDecidableExG3 : DecidableRel exG3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exG3Adj u v = true))

/-- Decidable adjacency for `exGraphs`. -/
local instance instDecidableExGraphs (i : Fin 3) : DecidableRel (exGraphs i).Adj :=
  match i with
  | ⟨0, _⟩ => instDecidableExG1
  | ⟨1, _⟩ => instDecidableExG2
  | ⟨2, _⟩ => instDecidableExG3

/-- Starting from nodes `(6, 5, 5)` (0-indexed `(5, 4, 4)`), the neighbor sets are `{4, 5}`,
`{3, 4}`, `{3}`, so `neighborTupleCandidates` yields the exact candidate set
`{(4,3,3), (4,4,3), (5,3,3), (5,4,3)}` in 1-based node numbering; moreover, the walk lists
`[6,4,6,5]`, `[5,3,4,5]`, `[5,3,4,3]` yield connected induced subgraphs. -/
theorem example_mainiteration_candidates :
    let init : TupleIndex exDims := fun
      | ⟨0, _⟩ => (5 : Fin 6)
      | ⟨1, _⟩ => (4 : Fin 5)
      | ⟨2, _⟩ => (4 : Fin 5)
    let toOneBased : TupleIndex exDims → ℕ × ℕ × ℕ :=
      fun u ↦ ((u 0).val + 1, (u 1).val + 1, (u 2).val + 1)
    (neighborTupleCandidates exGraphs init).image toOneBased =
      {(4, 3, 3), (4, 4, 3), (5, 3, 3), (5, 4, 3)} ∧
      (exG1.induce {v | v ∈ ([5, 3, 5, 4] : List (Fin 6))}).Connected ∧
      (exG2.induce {v | v ∈ ([4, 2, 3, 4] : List (Fin 5))}).Connected ∧
      (exG3.induce {v | v ∈ ([4, 2, 3, 2] : List (Fin 5))}).Connected :=
  ⟨by decide,
   inducedSubgraph_connected_of_isChain exG1 (by simp)
     (by simp [List.isChain_cons_cons, exG1, exG1Adj]),
   inducedSubgraph_connected_of_isChain exG2 (by simp)
     (by simp [List.isChain_cons_cons, exG2, exG2Adj]),
   inducedSubgraph_connected_of_isChain exG3 (by simp)
     (by simp [List.isChain_cons_cons, exG3, exG3Adj])⟩

end SubgraphSearch

end Papers.arxiv_2210_17159
