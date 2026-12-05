module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: translated and
   formalized in Lean 4; no author endorsement implied. See README.md. -/

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Likelihood Adjusted Semidefinite Programs: Mathematical Model and Relaxations

Mathematical model, profile likelihood, convex semidefinite relaxations, EM evidence lower bound,
and Burer–Monteiro factorization for *Likelihood Adjusted Semidefinite Programs for Clustering
Heterogeneous Data* (Yubo Zhuang, Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized in Lean
with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Sec. 2 (`\label{sec:likelihood_model}`, `\label{eqn:gmm}`, `\label{eqn:profile_loglik}`):
  `IsLabelPartition`, `mahalanobisInner`, `sampleMean`, `gmmLogLik`, `profileLogLik`,
  `two_mul_gmmLogLik_add_eq_profileLogLik_sub`, `gmmLogLik_le_profileLogLik`,
  `gmmLogLik_eq_profileLogLik_iff`.
- Sec. 3.1 (`\label{subsec:LA-SDP_oracle}`, `\label{eqn:kmeans_sdp}`, `\label{eqn:A_k}`,
  `\label{eqn:kmeans_asdp}`, `\label{prop:asdp_to_sdp}`, Fig. 1): `clusterIndicator`,
  `assignmentMatrix`, `clusterLiftedMatrix`, `liftedPartitionMatrix`,
  `exists_perm_of_sum_clusterLiftedMatrix_eq`, `dataMatrix`, `laSimMatrix`, `IsKMeansSDPFeasible`,
  `IsLASDPFeasible`, `kmeansSDPObjective`, `lasdpObjective`,
  `lasdpObjective_clusterLiftedMatrix_eq_profileLogLik`, `lasdpObjective_isotropic_eq`.
- Sec. 3.3 (`\label{subsec:connections}`, `\label{eqn:EM_algo}`): `emELBO`, `emELBO_le_logLik`,
  `emELBO_eq_logLik_iff`.
- Sec. 4 (`\label{sec:real_data}`, `\label{eqn:kmeans_asdp_BM}`): `IsBMFeasible`, `bmObjective`,
  `isLASDPFeasible_of_isBMFeasible`, `bmObjective_eq_lasdpObjective`,
  `exists_mul_transpose_of_posSemidef`, `bm_exact_recovery_of_lasdp`.

## Formalization notes

- `gmmLogLik` faithfully transcribes `MAIN.tex` lines 472–473 (`log (2 * π * |Σ_k|)`), which in
  the source paper omits the dimension exponent `p` on `2 * π`. Because `2 * π` is independent of
  `(G, μ, Σ)`, this produces a constant shift independent of parameters and leaves centroid
  profiling (`two_mul_gmmLogLik_add_eq_profileLogLik_sub`, `gmmLogLik_le_profileLogLik`,
  `gmmLogLik_eq_profileLogLik_iff`) and all optimization results unaffected (see
  `Papers/arxiv-2209.15097/README.md`, `## Formalization Notes`).
-/

public section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2209_15097

private lemma posSemidef_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Label Partitions, Assignment Matrices, and Lifted Membership Matrices -/

section PartitionsAndLifting

/-- A `K`-cluster partition of `Fin n` via `ProbabilityTheory.IsClusterPartition`. -/
@[expose] def IsLabelPartition (n K : ℕ) (G : Fin K → Finset (Fin n)) : Prop :=
  ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ G
/-- Definitional unfolding of `IsLabelPartition`. -/
lemma isLabelPartition_def (n K : ℕ) (G : Fin K → Finset (Fin n)) : IsLabelPartition n K G =
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ G := by rfl
/-- Characterization of `IsLabelPartition` via union and pairwise disjointness. -/
@[grind =] lemma isLabelPartition_iff (n K : ℕ) (G : Fin K → Finset (Fin n)) :
    IsLabelPartition n K G ↔ Finset.univ.biUnion G = Finset.univ ∧
      ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint G := Iff.rfl
/-- `G` is a label partition of `Fin n` iff every `i : Fin n` belongs to a unique `G k`. -/
theorem isLabelPartition_iff_existsUnique (n K : ℕ) (G : Fin K → Finset (Fin n)) :
    IsLabelPartition n K G ↔ ∀ i : Fin n, ∃! k : Fin K, i ∈ G k := by
  refine ⟨fun h i ↦ by simpa only [Finset.mem_univ, true_and] using
      h.existsUnique_mem_of_mem (Finset.mem_univ i), fun h ↦ ⟨Finset.ext fun i ↦ ?_,
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_⟩⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨k, hk, _⟩ := h i; exact ⟨k, hk⟩
  · obtain ⟨_, _, huniq⟩ := h i; exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
/-- The cluster fibers of any label map `z : Fin n → Fin K` form a valid `IsLabelPartition`. -/
theorem isLabelPartition_fiber {n K : ℕ} (z : Fin n → Fin K) : IsLabelPartition n K
    (ProbabilityTheory.clusterFiber z) := ProbabilityTheory.isClusterPartition_clusterFiber z
/-- Cluster cardinalities in a label partition sum to `n`. -/
theorem IsLabelPartition.card_sum {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) : ∑ k : Fin K, (G k).card = n := by simpa only
  [Finset.card_univ, Fintype.card_fin] using ProbabilityTheory.IsClusterPartition.card_sum hG
/-- Every index `i : Fin n` belongs to a unique cluster in a label partition. -/
theorem IsLabelPartition.existsUnique {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (i : Fin n) : ∃! k : Fin K, i ∈ G k :=
  (isLabelPartition_iff_existsUnique n K G).mp hG i
/-- Real indicator vector `1_{G_k} : Fin n → ℝ` of cluster `G k`. -/
@[expose] def clusterIndicator {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) : Fin n → ℝ :=
  fun i ↦ if i ∈ G k then 1 else 0
/-- Definitional unfolding of `clusterIndicator`. -/
lemma clusterIndicator_def {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    clusterIndicator G k = fun i ↦ if i ∈ G k then 1 else 0 := by rfl
/-- Pointwise evaluation of `clusterIndicator`. -/
@[grind =] lemma clusterIndicator_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (k : Fin K) (i : Fin n) : clusterIndicator G k i = if i ∈ G k then 1 else 0 := by rfl
/-- Nonnegativity of `clusterIndicator`. -/
lemma clusterIndicator_nonneg {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) (i : Fin n) :
    0 ≤ clusterIndicator G k i := by rw [clusterIndicator_apply]; split_ifs <;> norm_num
/-- Entries of `clusterIndicator G k` sum to `(G k).card`. -/
theorem sum_clusterIndicator_eq_card {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    ∑ i : Fin n, clusterIndicator G k i = ((G k).card : ℝ) := by
  simp only [clusterIndicator_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
/-- Binary cluster assignment matrix `H ∈ {0, 1}^{n × K}` with `H_{ik} = 1` iff `i ∈ G k`. -/
@[expose] def assignmentMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) : Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun i k ↦ clusterIndicator G k i
/-- Definitional unfolding of `assignmentMatrix`. -/
lemma assignmentMatrix_def {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    assignmentMatrix G = Matrix.of fun i k ↦ clusterIndicator G k i := by rfl
/-- Entrywise evaluation of `assignmentMatrix`. -/
@[grind =] lemma assignmentMatrix_apply {n K : ℕ} (G : Fin K → Finset (Fin n)) (i : Fin n)
    (k : Fin K) : assignmentMatrix G i k = clusterIndicator G k i := by rfl
/-- Row-sum identity `H 1_K = 1_n` for any label partition `G`. -/
theorem assignmentMatrix_mulVec_ones {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) : (assignmentMatrix G).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; obtain ⟨k₀, hk₀, huniq⟩ := hG.existsUnique i
  simp only [Matrix.mulVec, dotProduct, assignmentMatrix_apply, clusterIndicator_apply, mul_one]
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hne; have hik : i ∉ G k := fun hik ↦ hne (huniq k hik); simp [hik]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
/-- Column-sum identity `(Hᵀ 1_n)_k = |G_k|` for any cluster family `G`. -/
theorem transpose_assignmentMatrix_mulVec_ones {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    (assignmentMatrix G)ᵀ.mulVec (fun _ ↦ 1) = fun k ↦ ((G k).card : ℝ) := by
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, assignmentMatrix_apply,
    mul_one]; exact sum_clusterIndicator_eq_card G k
/-- Lifted cluster membership matrix `Z_k = |G_k|⁻¹ 1_{G_k} 1_{G_k}ᵀ`. -/
@[expose] noncomputable def clusterLiftedMatrix {n K : ℕ} (G : Fin K → Finset (Fin n))
    (k : Fin K) : Matrix (Fin n) (Fin n) ℝ := ((G k).card : ℝ)⁻¹ •
  Matrix.vecMulVec (clusterIndicator G k) (clusterIndicator G k)
/-- Definitional unfolding of `clusterLiftedMatrix`. -/
lemma clusterLiftedMatrix_def {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    clusterLiftedMatrix G k =
      ((G k).card : ℝ)⁻¹ • Matrix.vecMulVec (clusterIndicator G k) (clusterIndicator G k) := by rfl
/-- Entrywise evaluation of `clusterLiftedMatrix G k`. -/
@[simp, grind =] lemma clusterLiftedMatrix_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (k : Fin K) (i j : Fin n) :
    clusterLiftedMatrix G k i j = if i ∈ G k ∧ j ∈ G k then ((G k).card : ℝ)⁻¹ else 0 := by
  rw [clusterLiftedMatrix_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    clusterIndicator_apply]
  by_cases hi : i ∈ G k <;> by_cases hj : j ∈ G k <;> simp [clusterIndicator_apply, hi, hj]
/-- Entrywise nonnegativity of `clusterLiftedMatrix G k`. -/
lemma clusterLiftedMatrix_nonneg {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K)
    (i j : Fin n) : 0 ≤ clusterLiftedMatrix G k i j := by
  rw [clusterLiftedMatrix_apply]; split_ifs <;> positivity
/-- `clusterLiftedMatrix G k` is Hermitian (symmetric). -/
theorem isHermitian_clusterLiftedMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    (clusterLiftedMatrix G k).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, clusterLiftedMatrix_apply, and_comm]
/-- `clusterLiftedMatrix G k` is positive semidefinite. -/
theorem posSemidef_clusterLiftedMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    (clusterLiftedMatrix G k).PosSemidef := by
  rw [clusterLiftedMatrix_def]
  have hvec : (Matrix.vecMulVec (clusterIndicator G k) (clusterIndicator G k)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (clusterIndicator G k)
  exact hvec.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
/-- Trace of `clusterLiftedMatrix G k`: `1` when `G k` is nonempty and `0` otherwise. -/
theorem trace_clusterLiftedMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) (k : Fin K) :
    (clusterLiftedMatrix G k).trace = if (G k).Nonempty then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, clusterLiftedMatrix_apply, and_self]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  by_cases hk : (G k).Nonempty
  · have hne : ((G k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.card_ne_zero
    simp [hk, mul_inv_cancel₀ hne]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hk]; simp
/-- When `G k` is nonempty, `(clusterLiftedMatrix G k).trace = 1`. -/
@[simp] theorem trace_clusterLiftedMatrix_of_nonempty {n K : ℕ} {G : Fin K → Finset (Fin n)}
    {k : Fin K} (hk : (G k).Nonempty) : (clusterLiftedMatrix G k).trace = 1 := by
  rw [trace_clusterLiftedMatrix]; split_ifs; rfl
/-- Overall lifted partition membership matrix `Z = ∑ k, clusterLiftedMatrix G k`. -/
@[expose] noncomputable def liftedPartitionMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin K, clusterLiftedMatrix G k
/-- Definitional unfolding of `liftedPartitionMatrix`. -/
lemma liftedPartitionMatrix_def {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    liftedPartitionMatrix G = ∑ k : Fin K, clusterLiftedMatrix G k := by rfl
/-- Entrywise evaluation of `liftedPartitionMatrix`. -/
@[simp, grind =] lemma liftedPartitionMatrix_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (i j : Fin n) : liftedPartitionMatrix G i j = ∑ k : Fin K, clusterLiftedMatrix G k i j := by
  simp only [liftedPartitionMatrix_def, Matrix.sum_apply]
/-- Entrywise nonnegativity of `liftedPartitionMatrix G`. -/
lemma liftedPartitionMatrix_nonneg {n K : ℕ} (G : Fin K → Finset (Fin n)) (i j : Fin n) :
    0 ≤ liftedPartitionMatrix G i j := by
  rw [liftedPartitionMatrix_apply]
  exact Finset.sum_nonneg fun k _ ↦ clusterLiftedMatrix_nonneg G k i j
/-- `liftedPartitionMatrix G` is Hermitian (symmetric). -/
theorem isHermitian_liftedPartitionMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    (liftedPartitionMatrix G).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, liftedPartitionMatrix_apply,
    clusterLiftedMatrix_apply, and_comm]
/-- `liftedPartitionMatrix G` is positive semidefinite. -/
theorem posSemidef_liftedPartitionMatrix {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    (liftedPartitionMatrix G).PosSemidef := posSemidef_sum Finset.univ (clusterLiftedMatrix G)
  fun k _ ↦ posSemidef_clusterLiftedMatrix G k
/-- When all clusters `G k` are nonempty, `(liftedPartitionMatrix G).trace = K`. -/
theorem trace_liftedPartitionMatrix {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hne : ∀ k : Fin K, (G k).Nonempty) : (liftedPartitionMatrix G).trace = K := by
  rw [liftedPartitionMatrix_def, Matrix.trace_sum]
  simp [trace_clusterLiftedMatrix_of_nonempty (hne _)]
/-- Row-sum identity `(liftedPartitionMatrix G) 1_n = 1_n` for any label partition `G`. -/
theorem liftedPartitionMatrix_mulVec_ones {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) : (liftedPartitionMatrix G).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; obtain ⟨k₀, hk₀, huniq⟩ := hG.existsUnique i
  simp only [Matrix.mulVec, dotProduct, liftedPartitionMatrix_apply, mul_one]
  rw [Finset.sum_comm, Finset.sum_eq_single k₀]
  · have hcard : ((G k₀).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨i, hk₀⟩)
    simp [hk₀, mul_inv_cancel₀ hcard]
  · intro k _ hne; have hik : i ∉ G k := fun hik ↦ hne (huniq k hik); simp [hik]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
/-- Matrix factorization `H diag(|G_1|⁻¹, ..., |G_K|⁻¹) Hᵀ = liftedPartitionMatrix G`. -/
theorem assignmentMatrix_mul_diagonal_mul_transpose {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    assignmentMatrix G * Matrix.diagonal (fun k ↦ ((G k).card : ℝ)⁻¹) * (assignmentMatrix G)ᵀ =
      liftedPartitionMatrix G := by
  ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    assignmentMatrix_apply, liftedPartitionMatrix_apply, clusterLiftedMatrix_def,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; ring
  · intro l _ hlk; split_ifs with hkl <;> [exact absurd hkl hlk; ring]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma liftedPartitionMatrix_apply_of_ne {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) {i j : Fin n}
    (hi : i ∈ G k₁) (hj : j ∈ G k₂) : liftedPartitionMatrix G i j = 0 := by
  rw [liftedPartitionMatrix_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [clusterLiftedMatrix_apply, ite_eq_right_iff]; rintro ⟨hik, hjk⟩
  exact absurd ((hG.existsUnique i).unique hik hi |>.symm.trans
    ((hG.existsUnique j).unique hjk hj)) hne

private lemma liftedPartitionMatrix_apply_of_mem {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) {k : Fin K} {i j : Fin n} (hi : i ∈ G k) (hj : j ∈ G k) :
    liftedPartitionMatrix G i j = ((G k).card : ℝ)⁻¹ := by
  rw [liftedPartitionMatrix_apply, Finset.sum_eq_single k]
  · simp [hi, hj]
  · intro l _ hlk
    have hil : i ∉ G l := fun hil ↦ hlk ((hG.existsUnique i).unique hil hi)
    simp [hil]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma mem_iff_liftedPartitionMatrix_pos {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) {k : Fin K} {rep j : Fin n} (hrep : rep ∈ G k) :
    j ∈ G k ↔ 0 < liftedPartitionMatrix G rep j := by
  obtain ⟨kj, hkj, _⟩ := hG.existsUnique j
  refine ⟨fun hj ↦ ?_, fun hpos ↦ ?_⟩
  · rw [liftedPartitionMatrix_apply_of_mem hG hrep hj]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨rep, hrep⟩))
  · by_cases heq : k = kj
    · exact heq ▸ hkj
    · rw [liftedPartitionMatrix_apply_of_ne hG heq hrep hkj] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- **Exact block-partition recovery**: two nonempty `K`-partitions of `Fin n` with equal
overall lifted membership matrices agree up to `σ : Equiv.Perm (Fin K)`. -/
theorem exists_perm_of_sum_clusterLiftedMatrix_eq {n K : ℕ}
    {G G' : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G) (hG' : IsLabelPartition n K G')
    (hne : ∀ k : Fin K, (G k).Nonempty) (hne' : ∀ k : Fin K, (G' k).Nonempty)
    (heq : liftedPartitionMatrix G' = liftedPartitionMatrix G) :
    ∃ σ : Equiv.Perm (Fin K), ∀ k : Fin K, G' k = G (σ k) := by
  choose rep hrep using hne; choose rep' hrep' using hne'
  choose f hf _ using fun k ↦ hG.existsUnique (rep' k)
  choose g hg _ using fun k ↦ hG'.existsUnique (rep k)
  have hcluster : ∀ k : Fin K, G' k = G (f k) := fun k ↦ Finset.ext fun j ↦ by
    rw [mem_iff_liftedPartitionMatrix_pos hG' (hrep' k),
      mem_iff_liftedPartitionMatrix_pos hG (hf k), heq]
  have hcluster' : ∀ k : Fin K, G k = G' (g k) := fun k ↦ Finset.ext fun j ↦ by
    rw [mem_iff_liftedPartitionMatrix_pos hG (hrep k),
      mem_iff_liftedPartitionMatrix_pos hG' (hg k), heq]
  refine ⟨⟨f, g, fun k ↦ ?_, fun k ↦ ?_⟩, hcluster⟩
  · exact (hG'.existsUnique (rep' k)).unique ((hcluster' (f k)) ▸ (hf k)) (hrep' k)
  · exact (hG.existsUnique (rep k)).unique ((hcluster (g k)) ▸ (hg k)) (hrep k)

end PartitionsAndLifting

/-! ### 2. Mahalanobis Geometry, GMM Log-Likelihood, and Centroid Profiling -/

section MahalanobisAndProfileLikelihood

/-- Precision-weighted Mahalanobis bilinear pairing `⟨u, v⟩_Ω = uᵀ Ω v`. -/
@[expose] noncomputable def mahalanobisInner {p : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) : ℝ := ⟪u, Ω.toEuclideanLin v⟫
/-- Definitional unfolding of `mahalanobisInner`. -/
lemma mahalanobisInner_def {p : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω u v = ⟪u, Ω.toEuclideanLin v⟫ := by rfl
/-- Pointwise evaluation of `mahalanobisInner`. -/
@[grind =] lemma mahalanobisInner_apply {p : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω u v = ⟪u, Ω.toEuclideanLin v⟫ := by rfl
/-- Coordinate dot-product formula `u ⬝ᵥ (Ω *ᵥ v)` for `mahalanobisInner`. -/
theorem mahalanobisInner_eq_dotProduct {p : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω u v = u.ofLp ⬝ᵥ Ω.mulVec v.ofLp := by
  simp only [mahalanobisInner_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

section
variable {p : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
/-- Left additivity of `mahalanobisInner`. -/
lemma mahalanobisInner_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω
    (u₁ + u₂) v = mahalanobisInner Ω u₁ v + mahalanobisInner Ω u₂ v := inner_add_left _ _ _
/-- Right additivity of `mahalanobisInner`. -/
lemma mahalanobisInner_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω u (v₁ + v₂) = mahalanobisInner Ω u v₁ + mahalanobisInner Ω u v₂ := by
  simp only [mahalanobisInner_apply, map_add, inner_add_right]
/-- Left scalar homogeneity of `mahalanobisInner`. -/
lemma mahalanobisInner_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω (c • u) v = c * mahalanobisInner Ω u v := real_inner_smul_left _ _ c
/-- Right scalar homogeneity of `mahalanobisInner`. -/
lemma mahalanobisInner_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω u (c • v) = c * mahalanobisInner Ω u v := by
  simp only [mahalanobisInner_apply, map_smul, real_inner_smul_right]
/-- Left subtraction for `mahalanobisInner`. -/
lemma mahalanobisInner_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω
    (u₁ - u₂) v = mahalanobisInner Ω u₁ v - mahalanobisInner Ω u₂ v := inner_sub_left _ _ _
/-- Right subtraction for `mahalanobisInner`. -/
lemma mahalanobisInner_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω u (v₁ - v₂) = mahalanobisInner Ω u v₁ - mahalanobisInner Ω u v₂ := by
  simp only [mahalanobisInner_apply, map_sub, inner_sub_right]
/-- Left zero for `mahalanobisInner`. -/
lemma mahalanobisInner_zero_left (v : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω 0 v = 0 := inner_zero_left _
/-- Right zero for `mahalanobisInner`. -/
lemma mahalanobisInner_zero_right (u : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω u 0 = 0 := by simp only [mahalanobisInner_apply, map_zero, inner_zero_right]
/-- Left sum distribution for `mahalanobisInner`. -/
lemma mahalanobisInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω (∑ i ∈ s, u i) v =
    ∑ i ∈ s, mahalanobisInner Ω (u i) v := sum_inner s u (Ω.toEuclideanLin v)
/-- Right sum distribution for `mahalanobisInner`. -/
lemma mahalanobisInner_sum_right {ι : Type*} (s : Finset ι) (u : EuclideanSpace ℝ (Fin p))
    (v : ι → EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Ω u (∑ i ∈ s, v i) = ∑ i ∈ s, mahalanobisInner Ω u (v i) := by
  simp only [mahalanobisInner_apply, map_sum, inner_sum]
end

/-- Symmetry of `mahalanobisInner` for Hermitian (symmetric) `Ω`. -/
theorem mahalanobisInner_comm {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω u v = mahalanobisInner Ω v u := by
  conv_lhs => rw [mahalanobisInner_apply, ← hΩ.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, real_inner_comm]
  rfl
/-- Quadratic expansion of `mahalanobisInner Ω (u - v) (u - v)` for symmetric `Ω`. -/
theorem mahalanobisInner_sub_self {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω (u - v) (u - v) =
    mahalanobisInner Ω u u + mahalanobisInner Ω v v - 2 * mahalanobisInner Ω u v := by
  rw [mahalanobisInner_sub_left, mahalanobisInner_sub_right, mahalanobisInner_sub_right,
    mahalanobisInner_comm hΩ v u]; ring
/-- Nonnegativity of `mahalanobisInner Ω u u` for positive semidefinite `Ω`. -/
theorem mahalanobisInner_self_nonneg {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω.PosSemidef)
    (u : EuclideanSpace ℝ (Fin p)) : 0 ≤ mahalanobisInner Ω u u := by
  rw [mahalanobisInner_eq_dotProduct]
  simpa only [star_trivial] using hΩ.dotProduct_mulVec_nonneg u.ofLp
/-- Strict positivity of `mahalanobisInner Ω u u` for positive definite `Ω` and nonzero `u`. -/
theorem mahalanobisInner_self_pos {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω.PosDef)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ≠ 0) : 0 < mahalanobisInner Ω u u := by
  rw [mahalanobisInner_eq_dotProduct]
  have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu ((WithLp.ofLp_eq_zero 2).mp h0)
  simpa only [star_trivial] using hΩ.dotProduct_mulVec_pos hu'
/-- For positive definite `Ω`, `mahalanobisInner Ω u u = 0` iff `u = 0`. -/
@[grind =] theorem mahalanobisInner_self_eq_zero_iff {p : ℕ} {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : Ω.PosDef) (u : EuclideanSpace ℝ (Fin p)) : mahalanobisInner Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, mahalanobisInner_zero_right]⟩
  by_contra hu; exact (mahalanobisInner_self_pos hΩ hu).ne' h0
/-- Empirical cluster centroid `|G_k|⁻¹ ∑_{i ∈ G_k} X_i`. -/
@[expose] noncomputable def sampleMean {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin K) : EuclideanSpace ℝ (Fin p) :=
  ((G k).card : ℝ)⁻¹ • ∑ i ∈ G k, X i
/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    sampleMean G X k = ((G k).card : ℝ)⁻¹ • ∑ i ∈ G k, X i := by rfl
/-- Pointwise evaluation of `sampleMean`. -/
@[grind =] lemma sampleMean_apply {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    sampleMean G X k = ((G k).card : ℝ)⁻¹ • ∑ i ∈ G k, X i := by rfl
/-- On any nonempty cluster `G k`, deviations from `sampleMean G X k` sum to zero. -/
theorem sum_sub_sampleMean {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {k : Fin K} (hk : (G k).Nonempty) :
    ∑ i ∈ G k, (X i - sampleMean G X k) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, sampleMean_apply,
    ← mul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.card_ne_zero), one_smul, sub_self]
/-- Quadratic-form identity relating `|G_k| * ⟨sampleMean, sampleMean⟩_Ω` to the pairwise sum. -/
theorem mahalanobisInner_sampleMean_sampleMean {p n K : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (G : Fin K → Finset (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin p)) {k : Fin K}
    (hk : (G k).Nonempty) :
    ((G k).card : ℝ) * mahalanobisInner Ω (sampleMean G X k) (sampleMean G X k) =
      ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner Ω (X i) (X j) := by
  rw [sampleMean_apply, mahalanobisInner_smul_left, mahalanobisInner_smul_right,
    mahalanobisInner_sum_left]; simp only [mahalanobisInner_sum_right]
  field_simp [Nat.cast_ne_zero.mpr hk.card_ne_zero]
/-- Full Gaussian mixture log-likelihood `ℓ((G_k, μ_k, Sigma_k)_{k=1}^K | X)`. Faithfully
transcribes `MAIN.tex` lines 472–473 (`log (2π |Σ_k|)` without the dimension exponent `p` on `2π`,
a benign constant shift independent of `(G, μ, Sigma)`). -/
noncomputable def gmmLogLik {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  -∑ k : Fin K, ((G k).card : ℝ) / 2 * Real.log (2 * Real.pi * (Sigma k).det) -
    (1 / 2 : ℝ) * ∑ k : Fin K, ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i - μ k) (X i - μ k)
/-- Definitional unfolding of `gmmLogLik`. -/
lemma gmmLogLik_def {p n K : ℕ} (G : Fin K → Finset (Fin n)) (μ : Fin K → EuclideanSpace ℝ
    (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gmmLogLik G μ Sigma X =
      -∑ k : Fin K, ((G k).card : ℝ) / 2 * Real.log (2 * Real.pi * (Sigma k).det) - (1 / 2 : ℝ) *
        ∑ k, ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i - μ k) (X i - μ k) := by rfl
/-- Pointwise evaluation of `gmmLogLik`. -/
@[grind =] lemma gmmLogLik_apply {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : gmmLogLik G μ Sigma X =
      -∑ k : Fin K, ((G k).card : ℝ) / 2 * Real.log (2 * Real.pi * (Sigma k).det) - (1 / 2 : ℝ) *
        ∑ k, ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i - μ k) (X i - μ k) := by rfl
/-- Profile log-likelihood `ℓ((G_k, Sigma_k)_{k=1}^K | X)` after profiling out `μ`. -/
noncomputable def profileLogLik {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  -∑ k : Fin K, ((G k).card : ℝ) * Real.log (Sigma k).det - ∑ k : Fin K, ∑ i ∈ G k,
    mahalanobisInner (Sigma k)⁻¹ (X i) (X i) + ∑ k : Fin K, ((G k).card : ℝ)⁻¹ *
    ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X j)
/-- Definitional unfolding of `profileLogLik`. -/
lemma profileLogLik_def {p n K : ℕ} (G : Fin K → Finset (Fin n)) (Sigma : Fin K →
    Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) : profileLogLik G Sigma X =
    -∑ k : Fin K, ((G k).card : ℝ) * Real.log (Sigma k).det - ∑ k : Fin K, ∑ i ∈ G k,
      mahalanobisInner (Sigma k)⁻¹ (X i) (X i) + ∑ k : Fin K, ((G k).card : ℝ)⁻¹ *
      ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X j) := by rfl
/-- Pointwise evaluation of `profileLogLik`. -/
@[grind =] lemma profileLogLik_apply {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    profileLogLik G Sigma X = -∑ k : Fin K, ((G k).card : ℝ) * Real.log (Sigma k).det -
      ∑ k : Fin K, ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X i) + ∑ k, ((G k).card : ℝ)⁻¹ *
      ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X j) := by rfl

private lemma cluster_mahalanobis_pythagorean {p n K : ℕ} (G : Fin K → Finset (Fin n))
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef) (X : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i - μ k) (X i - μ k) =
      (∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X i) -
        ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X j)) +
      ((G k).card : ℝ) *
        mahalanobisInner (Sigma k)⁻¹ (sampleMean G X k - μ k) (sampleMean G X k - μ k) := by
  by_cases hk : (G k).Nonempty
  · set Ω := (Sigma k)⁻¹; set m := sampleMean G X k; set c := ((G k).card : ℝ)
    have hΩ : Ω.IsHermitian := (hSigma k).inv.isHermitian
    have hsplit : ∀ i ∈ G k, mahalanobisInner Ω (X i - μ k) (X i - μ k) =
        mahalanobisInner Ω (X i - m) (X i - m) + 2 * mahalanobisInner Ω (m - μ k) (X i - m) +
          mahalanobisInner Ω (m - μ k) (m - μ k) := fun i _ ↦ by
      rw [(by abel : X i - μ k = (X i - m) + (m - μ k)), mahalanobisInner_add_left,
        mahalanobisInner_add_right, mahalanobisInner_add_right,
        mahalanobisInner_comm hΩ (X i - m) (m - μ k)]; ring
    have hcross : ∑ i ∈ G k, mahalanobisInner Ω (m - μ k) (X i - m) = 0 := by
      rw [← mahalanobisInner_sum_right, sum_sub_sampleMean G X hk, mahalanobisInner_zero_right]
    have hwithin : ∑ i ∈ G k, mahalanobisInner Ω (X i - m) (X i - m) =
        ∑ i ∈ G k, mahalanobisInner Ω (X i) (X i) -
          c⁻¹ * ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner Ω (X i) (X j) := by
      rw [Finset.sum_congr rfl fun i _ ↦ mahalanobisInner_sub_self hΩ (X i) m,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, ← mahalanobisInner_sum_left]
      have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hk.card_ne_zero
      have hsumX : ∑ i ∈ G k, X i = c • m := by
        dsimp only [m, c]; rw [sampleMean_apply, ← mul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [hsumX, mahalanobisInner_smul_left, ← mahalanobisInner_sampleMean_sampleMean Ω G X hk]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross, mul_zero, add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_mul, hwithin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hk]; simp

/-- **Pythagorean centroid profiling identity**: `2 * gmmLogLik G μ Sigma X + n log(2π)` equals
`profileLogLik G Sigma X` minus the cluster-size weighted Mahalanobis quadratic deviation from
`sampleMean G X k` (matching the `log(2π |Σ_k|)` convention in `MAIN.tex` lines 472–473). -/
theorem two_mul_gmmLogLik_add_eq_profileLogLik_sub {p n K : ℕ}
    {G : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    2 * gmmLogLik G μ Sigma X + (n : ℝ) * Real.log (2 * Real.pi) = profileLogLik G Sigma X -
      ∑ k : Fin K, ((G k).card : ℝ) *
        mahalanobisInner (Sigma k)⁻¹ (sampleMean G X k - μ k) (sampleMean G X k - μ k) := by
  have hcard : ∑ k : Fin K, ((G k).card : ℝ) = (n : ℝ) := by exact_mod_cast hG.card_sum
  have h2det : 2 * ∑ k : Fin K, ((G k).card : ℝ) / 2 * Real.log (2 * Real.pi * (Sigma k).det) =
      (n : ℝ) * Real.log (2 * Real.pi) +
        ∑ k : Fin K, ((G k).card : ℝ) * Real.log (Sigma k).det := by
    rw [Finset.mul_sum, (Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.log_mul (by positivity) (hSigma k).det_pos.ne']; ring :
      (∑ k : Fin K, 2 * (((G k).card : ℝ) / 2 * Real.log (2 * Real.pi * (Sigma k).det))) =
        ∑ k : Fin K, (((G k).card : ℝ) * Real.log (2 * Real.pi) +
          ((G k).card : ℝ) * Real.log (Sigma k).det))]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcard]
  rw [gmmLogLik_apply, profileLogLik_apply,
    Finset.sum_congr rfl fun k _ ↦ cluster_mahalanobis_pythagorean G μ hSigma X k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; linarith
/-- **Global centroid maximization bound**: `2 * gmmLogLik G μ Sigma X + n log(2π) ≤
profileLogLik G Sigma X` for every label partition `G`, positive definite `Sigma`, and `μ`. -/
theorem gmmLogLik_le_profileLogLik {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    2 * gmmLogLik G μ Sigma X + (n : ℝ) * Real.log (2 * Real.pi) ≤ profileLogLik G Sigma X := by
  rw [two_mul_gmmLogLik_add_eq_profileLogLik_sub hG μ hSigma X]; linarith [Finset.sum_nonneg
    fun (k : Fin K) (_ : k ∈ Finset.univ) ↦ mul_nonneg (Nat.cast_nonneg (G k).card)
      (mahalanobisInner_self_nonneg (hSigma k).inv.posSemidef (sampleMean G X k - μ k))]
/-- **Unique global centroid optimality**: when every cluster `G k` is nonempty and every
`Sigma k` is positive definite, `2 * gmmLogLik G μ Sigma X + n log(2π) = profileLogLik G Sigma X`
if and only if `μ k = sampleMean G X k` for all `k`. -/
theorem gmmLogLik_eq_profileLogLik_iff {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    2 * gmmLogLik G μ Sigma X + (n : ℝ) * Real.log (2 * Real.pi) = profileLogLik G Sigma X ↔
      ∀ k : Fin K, μ k = sampleMean G X k := by
  rw [two_mul_gmmLogLik_add_eq_profileLogLik_sub hG μ hSigma X, sub_eq_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mahalanobisInner_self_nonneg (hSigma k).inv.posSemidef _)]
  simp only [Finset.mem_univ, forall_true_left]; refine forall_congr' fun k ↦ ?_
  rw [mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (hne k).card_ne_zero),
    mahalanobisInner_self_eq_zero_iff (hSigma k).inv, sub_eq_zero, eq_comm]

end MahalanobisAndProfileLikelihood

/-! ### 3. K-Means SDP and Likelihood-Adjusted SDP (LA-SDP) Relaxations -/

section KMeansAndLASDP

/-- Data matrix `X ∈ ℝ^{p × n}` whose `i`-th column is `X i ∈ EuclideanSpace ℝ (Fin p)`. -/
@[expose] def dataMatrix {p n : ℕ} (X : Fin n →
  EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun r i ↦ X i r
/-- Definitional unfolding of `dataMatrix`. -/
lemma dataMatrix_def {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    dataMatrix X = Matrix.of fun r i ↦ X i r := by rfl
/-- Entrywise evaluation of `dataMatrix`. -/
@[grind =] lemma dataMatrix_apply {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (r : Fin p) (i : Fin n) : dataMatrix X r i = X i r := by rfl
/-- Congruence identity `((dataMatrix X)ᵀ * Ω * dataMatrix X) i j = mahalanobisInner Ω (X i) (X j)`.
-/
theorem transpose_dataMatrix_mul_mul_dataMatrix {p n : ℕ} (Ω : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    ((dataMatrix X)ᵀ * Ω * dataMatrix X) i j = mahalanobisInner Ω (X i) (X j) := by
  have hlhs : ((dataMatrix X)ᵀ * Ω * dataMatrix X) i j =
      ∑ r : Fin p, ∑ s : Fin p, (X i).ofLp r * Ω r s * (X j).ofLp s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dataMatrix_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hrhs : mahalanobisInner Ω (X i) (X j) =
      ∑ r : Fin p, ∑ s : Fin p, (X i).ofLp r * Ω r s * (X j).ofLp s := by
    rw [mahalanobisInner_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  exact hlhs.trans hrhs.symm
/-- Cluster-specific likelihood-adjusted similarity matrix `A^{(k)}` for covariance `Sigma` and
data `X`. -/
@[expose] noncomputable def laSimMatrix {p n : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      -Real.log Sigma.det - (1 / 2 : ℝ) * (mahalanobisInner Sigma⁻¹ (X i) (X i) +
        mahalanobisInner Sigma⁻¹ (X j) (X j)) + mahalanobisInner Sigma⁻¹ (X i) (X j)
/-- Definitional unfolding of `laSimMatrix`. -/
lemma laSimMatrix_def {p n : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : laSimMatrix Sigma X = Matrix.of fun i j ↦
      -Real.log Sigma.det - (1 / 2 : ℝ) * (mahalanobisInner Sigma⁻¹ (X i) (X i) +
        mahalanobisInner Sigma⁻¹ (X j) (X j)) + mahalanobisInner Sigma⁻¹ (X i) (X j) := by rfl
/-- Entrywise evaluation of `laSimMatrix`. -/
@[grind =] lemma laSimMatrix_apply {p n : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin n) : laSimMatrix Sigma X i j =
      -Real.log Sigma.det - (1 / 2 : ℝ) * (mahalanobisInner Sigma⁻¹ (X i) (X i) +
        mahalanobisInner Sigma⁻¹ (X j) (X j)) + mahalanobisInner Sigma⁻¹ (X i) (X j) := by rfl
/-- `laSimMatrix Sigma X` is Hermitian (symmetric) whenever `Sigma` is Hermitian. -/
theorem isHermitian_laSimMatrix {p n : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.IsHermitian) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (laSimMatrix Sigma X).IsHermitian := by
  have hinv : Sigma⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hSigma.eq]
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, laSimMatrix_apply]
  rw [mahalanobisInner_comm hinv (X j) (X i), add_comm (mahalanobisInner Sigma⁻¹ (X j) (X j))]
/-- Feasibility predicate for the standard $K$-means SDP relaxation on `Matrix (Fin n) (Fin n) ℝ`.
-/
@[expose] def IsKMeansSDPFeasible (n K : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Z.PosSemidef ∧ Z.trace = K ∧ Z.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ i j, 0 ≤ Z i j
/-- Definitional unfolding of `IsKMeansSDPFeasible`. -/
lemma isKMeansSDPFeasible_def (n K : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) : IsKMeansSDPFeasible n K Z =
    (Z.PosSemidef ∧ Z.trace = K ∧ Z.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ i j, 0 ≤ Z i j) := by rfl
/-- Characterization of `IsKMeansSDPFeasible`. -/
@[grind =] lemma isKMeansSDPFeasible_iff (n K : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsKMeansSDPFeasible n K Z ↔
      Z.PosSemidef ∧ Z.trace = K ∧ Z.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ i j, 0 ≤ Z i j := Iff.rfl
/-- Conic characterization of `IsKMeansSDPFeasible` via `ProperCone.psdCone (Fin n)`. -/
theorem isKMeansSDPFeasible_iff_mem_psdCone (n K : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsKMeansSDPFeasible n K Z ↔ (∃ X ∈ ProperCone.psdCone (Fin n), X.toMatrix = Z) ∧
      Z.trace = K ∧ Z.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ i j, 0 ≤ Z i j := by
  rw [isKMeansSDPFeasible_iff]; refine and_congr_left fun _ ↦ ⟨fun hZ ↦
      ⟨Matrix.SymmFrobenius.ofIsSymm Z (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian),
        (ProperCone.mem_psdCone_iff).mpr hZ, Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _⟩,
    fun ⟨X, hX, hXZ⟩ ↦ by rw [← hXZ]; exact (ProperCone.mem_psdCone_iff).mp hX⟩
/-- Feasibility predicate for the Likelihood-Adjusted SDP (LA-SDP) relaxation. -/
@[expose] def IsLASDPFeasible (n K : ℕ) (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, (Z k).PosSemidef) ∧ (∑ k : Fin K, (Z k).trace) = K ∧
    (∑ k : Fin K, Z k).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i j, 0 ≤ Z k i j
/-- Definitional unfolding of `IsLASDPFeasible`. -/
lemma isLASDPFeasible_def (n K : ℕ) (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    IsLASDPFeasible n K Z = ((∀ k, (Z k).PosSemidef) ∧ (∑ k : Fin K, (Z k).trace) = K ∧
      (∑ k : Fin K, Z k).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i j, 0 ≤ Z k i j) := by rfl
/-- Characterization of `IsLASDPFeasible`. -/
@[grind =] lemma isLASDPFeasible_iff (n K : ℕ) (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    IsLASDPFeasible n K Z ↔ (∀ k, (Z k).PosSemidef) ∧ (∑ k : Fin K, (Z k).trace) = K ∧
      (∑ k : Fin K, Z k).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i j, 0 ≤ Z k i j := Iff.rfl
/-- Conic characterization of `IsLASDPFeasible` via `ProperCone.psdCone (Fin n)`. -/
theorem isLASDPFeasible_iff_mem_psdCone (n K : ℕ) (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    IsLASDPFeasible n K Z ↔ (∀ k, ∃ X ∈ ProperCone.psdCone (Fin n), X.toMatrix = Z k) ∧
      (∑ k : Fin K, (Z k).trace) = K ∧
      (∑ k : Fin K, Z k).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i j, 0 ≤ Z k i j := by
  rw [isLASDPFeasible_iff]; refine and_congr_left fun _ ↦ forall_congr' fun k ↦ ⟨fun hZ ↦
      ⟨Matrix.SymmFrobenius.ofIsSymm (Z k) (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian),
        (ProperCone.mem_psdCone_iff).mpr hZ, Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _⟩,
    fun ⟨X, hX, hXZ⟩ ↦ by rw [← hXZ]; exact (ProperCone.mem_psdCone_iff).mp hX⟩
/-- Frobenius inner product objective `⟨A, Z⟩ = ∑ i j, A_{ij} Z_{ij}` for the $K$-means SDP. -/
@[expose] noncomputable def kmeansSDPObjective {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * Z i j
/-- Definitional unfolding of `kmeansSDPObjective`. -/
lemma kmeansSDPObjective_def {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A Z = ∑ i : Fin n, ∑ j : Fin n, A i j * Z i j := by rfl
/-- Pointwise evaluation of `kmeansSDPObjective`. -/
@[grind =] lemma kmeansSDPObjective_apply {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A Z = ∑ i : Fin n, ∑ j : Fin n, A i j * Z i j := by rfl
/-- Trace-product equivalence `kmeansSDPObjective A Z = tr(A Z)` for Hermitian `A`. -/
theorem kmeansSDPObjective_eq_trace_mul {n : ℕ} {A Z : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : kmeansSDPObjective A Z = (A * Z).trace := by
  rw [kmeansSDPObjective_apply, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA i) j
  rw [hji]
/-- LA-SDP objective `∑ k, ⟨A_k, Z_k⟩`. -/
@[expose] noncomputable def lasdpObjective {n K : ℕ} (A Z : Fin K → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin K, kmeansSDPObjective (A k) (Z k)
/-- Definitional unfolding of `lasdpObjective`. -/
lemma lasdpObjective_def {n K : ℕ} (A Z : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    lasdpObjective A Z = ∑ k : Fin K, kmeansSDPObjective (A k) (Z k) := by rfl
/-- Pointwise evaluation of `lasdpObjective`. -/
@[grind =] lemma lasdpObjective_apply {n K : ℕ} (A Z : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    lasdpObjective A Z = ∑ k : Fin K, kmeansSDPObjective (A k) (Z k) := by rfl
/-- Summing any LA-SDP feasible family `(Z_k)_{k=1}^K` produces a $K$-means SDP feasible matrix. -/
theorem isKMeansSDPFeasible_sum_of_isLASDPFeasible {n K : ℕ}
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z) :
    IsKMeansSDPFeasible n K (∑ k : Fin K, Z k) := by
  rcases hZ with ⟨hpsd, htr, hrow, hnn⟩
  refine ⟨posSemidef_sum Finset.univ Z fun k _ ↦ hpsd k, by rw [Matrix.trace_sum, htr], hrow,
    fun i j ↦ by rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun k _ ↦ hnn k i j⟩
/-- For any label partition `G` with nonempty clusters, `clusterLiftedMatrix G` is LA-SDP
feasible. -/
theorem isLASDPFeasible_clusterLiftedMatrix {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty) :
    IsLASDPFeasible n K (clusterLiftedMatrix G) := ⟨fun k ↦ posSemidef_clusterLiftedMatrix G k,
  by simp [trace_clusterLiftedMatrix_of_nonempty (hne _)],
  by simpa only [liftedPartitionMatrix_def] using liftedPartitionMatrix_mulVec_ones hG,
  fun k i j ↦ clusterLiftedMatrix_nonneg G k i j⟩
/-- For any label partition `G` with nonempty clusters, `liftedPartitionMatrix G` is $K$-means SDP
feasible. -/
theorem isKMeansSDPFeasible_liftedPartitionMatrix {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty) :
    IsKMeansSDPFeasible n K (liftedPartitionMatrix G) :=
  isKMeansSDPFeasible_sum_of_isLASDPFeasible (isLASDPFeasible_clusterLiftedMatrix hG hne)

private lemma sum_mul_ite_mem_mem {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (c : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f i j * (if i ∈ s ∧ j ∈ s then c else 0) =
      c * ∑ i ∈ s, ∑ j ∈ s, f i j := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, f i j * (if i ∈ s ∧ j ∈ s then c else 0) =
      if i ∈ s then c * ∑ j ∈ s, f i j else 0 := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [hi, true_and, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_mem,
        Finset.univ_inter, ← Finset.sum_mul, mul_comm c]
    · simp [hi]
  simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

/-- **Exact lifting objective identity**: `lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X)
(clusterLiftedMatrix G) = profileLogLik G Sigma X`. -/
theorem lasdpObjective_clusterLiftedMatrix_eq_profileLogLik {p n K : ℕ}
    (G : Fin K → Finset (Fin n)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) (clusterLiftedMatrix G) =
      profileLogLik G Sigma X := by
  rw [lasdpObjective_apply, profileLogLik_apply]
  have hterm (k : Fin K) : kmeansSDPObjective (laSimMatrix (Sigma k) X) (clusterLiftedMatrix G k) =
      -((G k).card : ℝ) * Real.log (Sigma k).det - ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹
        (X i) (X i) + ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ∑ j ∈ G k,
        mahalanobisInner (Sigma k)⁻¹ (X i) (X j) := by
    rw [kmeansSDPObjective_apply]; simp_rw [clusterLiftedMatrix_apply]
    rw [sum_mul_ite_mem_mem (G k) (laSimMatrix (Sigma k) X) ((G k).card : ℝ)⁻¹]
    by_cases hk : (G k).Nonempty
    · set d := ((G k).card : ℝ); have hd : d ≠ 0 := Nat.cast_ne_zero.mpr hk.card_ne_zero
      have hsum : (∑ i ∈ G k, ∑ j ∈ G k, laSimMatrix (Sigma k) X i j) = d * d *
          (-Real.log (Sigma k).det) - d * ∑ i ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X i) +
          ∑ i ∈ G k, ∑ j ∈ G k, mahalanobisInner (Sigma k)⁻¹ (X i) (X j) := by
        simp only [laSimMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum]
        dsimp only [d]; ring
      rw [hsum]; field_simp [hd]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hk]; simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, neg_mul]
/-- Every $K$-means SDP feasible matrix `Z` is the sum of an LA-SDP feasible family when `0 < K`.
-/
theorem exists_isLASDPFeasible_sum_eq {n K : ℕ} (hK : 0 < K) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsKMeansSDPFeasible n K Z) :
    ∃ Zs : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zs ∧ ∑ k : Fin K, Zs k = Z := by
  rcases hZ with ⟨hpsd, htr, hrow, hnn⟩; have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : (∑ _ : Fin K, (K : ℝ)⁻¹ • Z) = Z := by rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hKR,
    one_smul]
  refine ⟨fun _ ↦ (K : ℝ)⁻¹ • Z, ⟨fun _ ↦ hpsd.smul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ?_, ?_, fun _ i j ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hnn i j)⟩, hsum⟩
  · simp only [Matrix.trace_smul, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, htr]; field_simp [hKR]
  · rw [hsum, hrow]
/-- **Isotropic reduction of LA-SDP to $K$-means SDP**: when all cluster covariances equal
`σ^2 I_p` (`σ ≠ 0`), the LA-SDP objective is an affine increasing function of the $K$-means SDP
objective at `∑ k, Z_k`. -/
theorem lasdpObjective_isotropic_eq {p n K : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsLASDPFeasible n K Z) :
    lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Z =
      -(n : ℝ) * Real.log ((σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)).det) -
        σ⁻¹ ^ 2 * ∑ i : Fin n, ‖X i‖ ^ 2 +
        σ⁻¹ ^ 2 * kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) (∑ k : Fin K, Z k) := by
  set Sigma₀ : Matrix (Fin p) (Fin p) ℝ := σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)
  set Zbar : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin K, Z k
  have hZbar : IsKMeansSDPFeasible n K Zbar := isKMeansSDPFeasible_sum_of_isLASDPFeasible hZ
  have hinv : Sigma₀⁻¹ = σ⁻¹ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) := Matrix.inv_eq_left_inv
    (by rw [smul_mul_smul_comm, Matrix.one_mul, (by field_simp [hσ] : σ⁻¹ ^ 2 * σ ^ 2 = 1),
      one_smul])
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin p),
      mahalanobisInner Sigma₀⁻¹ u v = σ⁻¹ ^ 2 * ⟪u, v⟫ := fun u v ↦ by
    rw [mahalanobisInner_eq_dotProduct, hinv, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; simp; ring
  have hrow : ∀ i : Fin n, ∑ j : Fin n, Zbar i j = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hZbar.2.2.1 i
  have hcol : ∀ j : Fin n, ∑ i : Fin n, Zbar i j = 1 := fun j ↦ by
    have hji : ∀ i, Zbar i j = Zbar j i := fun i ↦ by
      simpa [star_trivial] using congrFun (congrFun hZbar.1.isHermitian j) i
    simp_rw [hji]; exact hrow j
  have hgram : ∀ i j : Fin n, ((dataMatrix X)ᵀ * dataMatrix X) i j = ⟪X i, X j⟫ := fun i j ↦ by
    have h1 := transpose_dataMatrix_mul_mul_dataMatrix (1 : Matrix (Fin p) (Fin p) ℝ) X i j
    rw [Matrix.mul_one] at h1; rw [h1, mahalanobisInner_apply]; simp
  have hswap : lasdpObjective (fun _ ↦ laSimMatrix Sigma₀ X) Z =
      ∑ i : Fin n, ∑ j : Fin n, laSimMatrix Sigma₀ X i j * Zbar i j := by
    rw [lasdpObjective_apply]; simp only [kmeansSDPObjective_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_sum, (Matrix.sum_apply i j Finset.univ Z).symm]
  have hpoint : ∀ i j : Fin n, laSimMatrix Sigma₀ X i j * Zbar i j =
      (-Real.log Sigma₀.det) * Zbar i j - (1 / 2 : ℝ) * σ⁻¹ ^ 2 * (‖X i‖ ^ 2 * Zbar i j) -
        (1 / 2 : ℝ) * σ⁻¹ ^ 2 * (‖X j‖ ^ 2 * Zbar i j) +
        σ⁻¹ ^ 2 * (⟪X i, X j⟫ * Zbar i j) := fun i j ↦ by
    rw [laSimMatrix_apply, hinner, hinner, hinner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]; ring
  have hs3 : ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * σ⁻¹ ^ 2 * (‖X j‖ ^ 2 * Zbar i j) =
      (1 / 2 : ℝ) * σ⁻¹ ^ 2 * ∑ j : Fin n, ‖X j‖ ^ 2 := by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, hcol]
  rw [hswap]; simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs3]
  simp [kmeansSDPObjective_apply, ← Finset.mul_sum, hrow, hgram]; ring

end KMeansAndLASDP

/-! ### 4. EM ELBO Minorization and Burer–Monteiro Relaxation -/

section EMAndBurerMonteiro

/-- Evidence Lower Bound (ELBO) `L(q, jointLik) = ∑ y, q(y) log(jointLik(y) / q(y))`. -/
noncomputable def emELBO {α : Type*} [Fintype α] (q jointLik : α → ℝ) : ℝ :=
  ∑ y : α, q y * Real.log (jointLik y / q y)
/-- Definitional unfolding of `emELBO`. -/
lemma emELBO_def {α : Type*} [Fintype α] (q jointLik : α → ℝ) :
    emELBO q jointLik = ∑ y : α, q y * Real.log (jointLik y / q y) := by rfl
/-- Pointwise evaluation of `emELBO`. -/
@[grind =] lemma emELBO_apply {α : Type*} [Fintype α] (q jointLik : α → ℝ) :
    emELBO q jointLik = ∑ y : α, q y * Real.log (jointLik y / q y) := by rfl

private lemma emELBO_eq_neg_kl_sum {α : Type*} [Fintype α] {q jointLik : α → ℝ}
    (hq : ∀ y : α, 0 ≤ q y) (hlik : ∀ y : α, 0 < jointLik y) :
    emELBO q jointLik = -∑ y : α, q y * Real.log (q y / jointLik y) := by
  rw [emELBO_apply, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases (hq y).eq_or_lt with hy0 | hypos
  · simp [← hy0]
  · rw [Real.log_div (hlik y).ne' hypos.ne', Real.log_div hypos.ne' (hlik y).ne']; ring

/-- **EM ELBO minorization inequality**: `emELBO q jointLik ≤ Real.log (∑ y, jointLik y)`. -/
theorem emELBO_le_logLik {α : Type*} [Fintype α] [Nonempty α] {q jointLik : α → ℝ}
    (hq_nonneg : ∀ y : α, 0 ≤ q y) (hq_sum : ∑ y : α, q y = 1) (hlik : ∀ y : α, 0 < jointLik y) :
    emELBO q jointLik ≤ Real.log (∑ y : α, jointLik y) := by
  have hls := InformationTheory.sum_mul_log_div_le (Finset.univ_nonempty (α := α))
    (fun y _ ↦ hq_nonneg y) (fun y _ ↦ hlik y)
  have hsum_pos : 0 < ∑ y : α, jointLik y :=
    Finset.sum_pos (fun y _ ↦ hlik y) Finset.univ_nonempty
  rw [hq_sum, one_mul, Real.log_div one_ne_zero hsum_pos.ne', Real.log_one, zero_sub] at hls
  rw [emELBO_eq_neg_kl_sum hq_nonneg hlik]; linarith
/-- **Unique posterior equality in EM minorization**: `emELBO q jointLik =
Real.log (∑ y, jointLik y)` iff `q y = jointLik y / ∑ y', jointLik y'` for all `y`. -/
theorem emELBO_eq_logLik_iff {α : Type*} [Fintype α] [Nonempty α] {q jointLik : α → ℝ}
    (hq_nonneg : ∀ y : α, 0 ≤ q y) (hq_sum : ∑ y : α, q y = 1) (hlik : ∀ y : α, 0 < jointLik y) :
    emELBO q jointLik = Real.log (∑ y : α, jointLik y) ↔
      ∀ y : α, q y = jointLik y / ∑ y' : α, jointLik y' := by
  have hls := InformationTheory.sum_mul_log_div_eq_iff (Finset.univ_nonempty (α := α))
    (fun y _ ↦ hq_nonneg y) (fun y _ ↦ hlik y)
  have hsum_pos : 0 < ∑ y : α, jointLik y :=
    Finset.sum_pos (fun y _ ↦ hlik y) Finset.univ_nonempty
  rw [hq_sum, one_mul, Real.log_div one_ne_zero hsum_pos.ne', Real.log_one, zero_sub] at hls
  rw [emELBO_eq_neg_kl_sum hq_nonneg hlik, (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
    (-∑ y : α, q y * Real.log (q y / jointLik y) = Real.log (∑ y : α, jointLik y)) ↔
      (-Real.log (∑ y : α, jointLik y) = ∑ y : α, q y * Real.log (q y / jointLik y))), hls]
  simp only [Finset.mem_univ, forall_true_left, mul_one, eq_div_iff hsum_pos.ne']
/-- Feasibility predicate for the Burer–Monteiro (BM) factorized relaxation of LA-SDP. -/
@[expose] def IsBMFeasible (n K s : ℕ) (U : Fin K → Matrix (Fin n) (Fin s) ℝ) : Prop :=
  (∑ k : Fin K, ∑ i : Fin n, ∑ m : Fin s, U k i m ^ 2 = K) ∧
    (∑ k : Fin K, U k * (U k)ᵀ).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i m, 0 ≤ U k i m
/-- Definitional unfolding of `IsBMFeasible`. -/
lemma isBMFeasible_def (n K s : ℕ) (U : Fin K → Matrix (Fin n) (Fin s) ℝ) : IsBMFeasible n K s
    U = ((∑ k : Fin K, ∑ i : Fin n, ∑ m : Fin s, U k i m ^ 2 = K) ∧
      (∑ k : Fin K, U k * (U k)ᵀ).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i m, 0 ≤ U k i m) := by rfl
/-- Characterization of `IsBMFeasible`. -/
@[grind =] lemma isBMFeasible_iff (n K s : ℕ) (U : Fin K → Matrix (Fin n) (Fin s) ℝ) :
    IsBMFeasible n K s U ↔ (∑ k : Fin K, ∑ i : Fin n, ∑ m : Fin s, U k i m ^ 2 = K) ∧
      (∑ k : Fin K, U k * (U k)ᵀ).mulVec (fun _ ↦ 1) = (fun _ ↦ 1) ∧ ∀ k i m, 0 ≤ U k i m := Iff.rfl
/-- Burer–Monteiro objective `∑ k, ⟨A_k, U_k U_kᵀ⟩`. -/
@[expose] noncomputable def bmObjective {n K s : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (U : Fin K → Matrix (Fin n) (Fin s) ℝ) : ℝ :=
  ∑ k : Fin K, kmeansSDPObjective (A k) (U k * (U k)ᵀ)
/-- Definitional unfolding of `bmObjective`. -/
lemma bmObjective_def {n K s : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (U : Fin K → Matrix (Fin n) (Fin s) ℝ) :
    bmObjective A U = ∑ k : Fin K, kmeansSDPObjective (A k) (U k * (U k)ᵀ) := by rfl
/-- Pointwise evaluation of `bmObjective`. -/
@[grind =] lemma bmObjective_apply {n K s : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (U : Fin K → Matrix (Fin n) (Fin s) ℝ) :
    bmObjective A U = ∑ k : Fin K, kmeansSDPObjective (A k) (U k * (U k)ᵀ) := by rfl
/-- Every BM-feasible tuple `U` lifts to an LA-SDP feasible tuple `Z_k = U_k U_kᵀ`. -/
theorem isLASDPFeasible_of_isBMFeasible {n K s : ℕ}
    {U : Fin K → Matrix (Fin n) (Fin s) ℝ} (hU : IsBMFeasible n K s U) :
    IsLASDPFeasible n K (fun k ↦ U k * (U k)ᵀ) := by
  rcases hU with ⟨hnorm, hrow, hnn⟩
  have hgram : ∀ k : Fin K, U k * (U k)ᵀ =
      ∑ m : Fin s, Matrix.vecMulVec (fun i ↦ U k i m) (fun i ↦ U k i m) := fun k ↦ by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  refine ⟨fun k ↦ ?_, ?_, hrow, fun k i j ↦ ?_⟩
  · dsimp only; rw [hgram k]
    exact posSemidef_sum Finset.univ _ fun m _ ↦ by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun i ↦ U k i m)
  · have htr : ∀ k : Fin K, (U k * (U k)ᵀ).trace = ∑ i : Fin n, ∑ m : Fin s, U k i m ^ 2 :=
      fun k ↦ by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, sq]
    simp_rw [htr]; exact hnorm
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn k i m) (hnn k j m)
/-- Exact objective equivalence between `bmObjective A U` and
`lasdpObjective A (fun k ↦ U k * (U k)ᵀ)`. -/
theorem bmObjective_eq_lasdpObjective {n K s : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (U : Fin K → Matrix (Fin n) (Fin s) ℝ) :
    bmObjective A U = lasdpObjective A (fun k ↦ U k * (U k)ᵀ) := by rfl
/-- **Positive semidefinite symmetric factorization** via `CFC.sqrt`: every `Z.PosSemidef`
admits a square factor `U` with `U * Uᵀ = Z`. -/
theorem exists_mul_transpose_of_posSemidef {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.PosSemidef) : ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = Z := by
  refine ⟨CFC.sqrt Z, ?_⟩
  have hR : (CFC.sqrt Z).IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z)).isHermitian
  rw [(by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.eq :
      (CFC.sqrt Z)ᵀ = CFC.sqrt Z), CFC.sqrt_mul_sqrt_self Z hZ.nonneg]
/-- For any label partition `G` with nonempty clusters and `0 < s`, there exists a BM-feasible
factorization `U` satisfying `U_k U_kᵀ = clusterLiftedMatrix G k`. -/
theorem exists_isBMFeasible_mul_transpose_eq_clusterLiftedMatrix {n K s : ℕ}
    {G : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G)
    (hne : ∀ k : Fin K, (G k).Nonempty) (hs : 0 < s) :
    ∃ U : Fin K → Matrix (Fin n) (Fin s) ℝ,
      IsBMFeasible n K s U ∧ ∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix G k := by
  let m₀ : Fin s := ⟨0, hs⟩
  let U : Fin K → Matrix (Fin n) (Fin s) ℝ := fun k ↦ Matrix.of fun i m ↦
    if m = m₀ then Real.sqrt ((G k).card : ℝ)⁻¹ * clusterIndicator G k i else 0
  have hmul : ∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix G k := fun k ↦ by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      clusterLiftedMatrix_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m₀]
    · simp only [↓reduceIte, mul_mul_mul_comm,
        Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
  have hnorm : ∀ k : Fin K, ∑ i : Fin n, ∑ m : Fin s, U k i m ^ 2 = 1 := fun k ↦ by
    have hcard : ((G k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne k).card_ne_zero
    have hrow : ∀ i : Fin n, ∑ m : Fin s, U k i m ^ 2 =
        ((G k).card : ℝ)⁻¹ * clusterIndicator G k i := fun i ↦ by
      rw [Finset.sum_eq_single m₀]
      · simp only [U, Matrix.of_apply, ↓reduceIte, mul_pow,
          Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
        rw [clusterIndicator_apply]; split_ifs <;> norm_num
      · intro m _ hm; simp [U, hm]
      · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
    simp_rw [hrow, ← Finset.mul_sum, sum_clusterIndicator_eq_card, inv_mul_cancel₀ hcard]
  refine ⟨U, ⟨by simp [hnorm], by simp_rw [hmul]; simpa only [liftedPartitionMatrix_def] using
      liftedPartitionMatrix_mulVec_ones hG, fun k i m ↦ ?_⟩, hmul⟩
  dsimp only [U, Matrix.of_apply]; split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) (clusterIndicator_nonneg G k i)
  · exact le_rfl
/-- **Exact recovery transfer from LA-SDP to Burer–Monteiro**: if `clusterLiftedMatrix G` is the
unique global maximizer of `lasdpObjective A` over `IsLASDPFeasible n K`, then for any `0 < s`
there exists a BM-feasible factorization `U_star` that globally maximizes `bmObjective A`, and
every BM global maximizer `U` satisfies `U_k U_kᵀ = clusterLiftedMatrix G k` and
`∑ k, U_k U_kᵀ = liftedPartitionMatrix G`. -/
theorem bm_exact_recovery_of_lasdp {n K s : ℕ} (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    {G : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G) (hne : ∀ k, (G k).Nonempty)
    (hs : 0 < s) (hmax : ∀ Z : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z →
      lasdpObjective A Z ≤ lasdpObjective A (clusterLiftedMatrix G))
    (huniq : ∀ Z : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z →
      lasdpObjective A Z = lasdpObjective A (clusterLiftedMatrix G) → Z = clusterLiftedMatrix G) :
    ∃ U_star : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U_star ∧
      (∀ k : Fin K, U_star k * (U_star k)ᵀ = clusterLiftedMatrix G k) ∧
      (∑ k : Fin K, U_star k * (U_star k)ᵀ = liftedPartitionMatrix G) ∧
      (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
        bmObjective A U ≤ bmObjective A U_star) ∧
      (∀ U : Fin K → Matrix (Fin n) (Fin s) ℝ, IsBMFeasible n K s U →
        bmObjective A U = bmObjective A U_star →
          (∀ k : Fin K, U k * (U k)ᵀ = clusterLiftedMatrix G k) ∧
          (∑ k : Fin K, U k * (U k)ᵀ = liftedPartitionMatrix G)) := by
  obtain ⟨U_star, hU_star, hmul_star⟩ :=
    exists_isBMFeasible_mul_transpose_eq_clusterLiftedMatrix hG hne hs
  have hobj_star : bmObjective A U_star = lasdpObjective A (clusterLiftedMatrix G) := by
    rw [bmObjective_eq_lasdpObjective]; simp_rw [hmul_star]
  refine ⟨U_star, hU_star, hmul_star, by simp_rw [hmul_star]; rfl, fun U hU ↦ by
    rw [bmObjective_eq_lasdpObjective, hobj_star]
    exact hmax (fun k ↦ U k * (U k)ᵀ) (isLASDPFeasible_of_isBMFeasible hU), fun U hU heq ↦ ?_⟩
  rw [bmObjective_eq_lasdpObjective, hobj_star] at heq
  have hZeq : (fun k ↦ U k * (U k)ᵀ) = clusterLiftedMatrix G :=
    huniq (fun k ↦ U k * (U k)ᵀ) (isLASDPFeasible_of_isBMFeasible hU) heq
  refine ⟨fun k ↦ congrFun hZeq k, ?_⟩; simp_rw [congrFun hZeq]; rfl

end EMAndBurerMonteiro

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma posDef_diagonal_fin2 {d₀ d₁ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁) :
    (Matrix.diagonal ![d₀, d₁]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (by by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2]) :
      x 0 ≠ 0 ∨ x 1 ≠ 0) with hne | hne
  · nlinarith [mul_pos h₀ (sq_pos_of_ne_zero hne), sq_nonneg (x 1)]
  · nlinarith [mul_pos h₁ (sq_pos_of_ne_zero hne), sq_nonneg (x 0)]

/-- Non-vacuity witness on `Fin 4` in `EuclideanSpace ℝ (Fin 2)` with two anisotropic positive
definite covariances `Sigma 0 ≠ Sigma 1` and strict centroid suboptimality in `gmmLogLik`. -/
theorem exists_anisotropic_model_witness : ∃ (G : Fin 2 → Finset (Fin 4))
    (Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ),
    IsLabelPartition 4 2 G ∧ (∀ k, (G k).Nonempty) ∧ (∀ k, (Sigma k).PosDef) ∧ Sigma 0 ≠ Sigma 1 ∧
    IsLASDPFeasible 4 2 (clusterLiftedMatrix G) ∧
    IsKMeansSDPFeasible 4 2 (liftedPartitionMatrix G) ∧ IsBMFeasible 4 2 2 U ∧
    (∀ k, U k * (U k)ᵀ = clusterLiftedMatrix G k) ∧
    2 * gmmLogLik G μ Sigma X + 4 * Real.log (2 * Real.pi) < profileLogLik G Sigma X := by
  let z : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let G : Fin 2 → Finset (Fin 4) := ProbabilityTheory.clusterFiber z
  let Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 3]]
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -2]]
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 0]]
  have hG : IsLabelPartition 4 2 G := isLabelPartition_fiber z
  have hG0 : G 0 = {0, 1} := by ext i; fin_cases i <;> simp [G, z]
  have hG1 : G 1 = {2, 3} := by ext i; fin_cases i <;> simp [G, z]
  have hne : ∀ k : Fin 2, (G k).Nonempty :=
    Fin.forall_fin_two.mpr ⟨⟨0, by rw [hG0]; simp⟩, ⟨2, by rw [hG1]; simp⟩⟩
  have hSigma : ∀ k : Fin 2, (Sigma k).PosDef := Fin.forall_fin_two.mpr ⟨posDef_diagonal_fin2
    (by norm_num) (by norm_num), posDef_diagonal_fin2 (by norm_num) (by norm_num)⟩
  have hSigma_ne : Sigma 0 ≠ Sigma 1 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0; simp [Sigma] at h00
  obtain ⟨U, hU, hmul⟩ :=
    exists_isBMFeasible_mul_transpose_eq_clusterLiftedMatrix hG hne (by norm_num : 0 < 2)
  have hμ_ne : ¬ (∀ k : Fin 2, μ k = sampleMean G X k) := fun hall ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hall 0)
    have hsm : (sampleMean G X 0).ofLp 0 = 0 := by simp [sampleMean_apply, hG0, X]
    change (μ 0).ofLp 0 = (sampleMean G X 0).ofLp 0 at h0; rw [hsm] at h0; norm_num [μ] at h0
  have hstrict : 2 * gmmLogLik G μ Sigma X + (4 : ℕ) * Real.log (2 * Real.pi) <
      profileLogLik G Sigma X := lt_of_le_of_ne (gmmLogLik_le_profileLogLik hG μ hSigma X)
    ((gmmLogLik_eq_profileLogLik_iff hG hne μ hSigma X).not.mpr hμ_ne)
  exact ⟨G, Sigma, X, μ, U, hG, hne, hSigma, hSigma_ne, isLASDPFeasible_clusterLiftedMatrix hG hne,
    isKMeansSDPFeasible_liftedPartitionMatrix hG hne, hU, hmul, by simpa using hstrict⟩
/-- Sharpness witness for `emELBO` exhibiting a strict ELBO minorization gap. -/
theorem exists_strict_emELBO_witness :
    ∃ (q jointLik : Fin 2 → ℝ), (∀ y, 0 ≤ q y) ∧ (∑ y : Fin 2, q y = 1) ∧ (∀ y, 0 < jointLik y) ∧
      emELBO q jointLik < Real.log (∑ y : Fin 2, jointLik y) := by
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let jointLik : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hq_nn : ∀ y : Fin 2, 0 ≤ q y := fun y ↦ by fin_cases y <;> norm_num [q]
  have hq_sum : ∑ y : Fin 2, q y = 1 := by norm_num [Fin.sum_univ_two, q]
  have hlik_pos : ∀ y : Fin 2, 0 < jointLik y := fun y ↦ by fin_cases y <;> norm_num [jointLik]
  have hnot_post : ¬ (∀ y : Fin 2, q y = jointLik y / ∑ y' : Fin 2, jointLik y') := fun hall ↦ by
    have h0 := hall 0
    rw [(by norm_num [Fin.sum_univ_two, jointLik] : (∑ y' : Fin 2, jointLik y') = 1),
      div_one] at h0; norm_num [q, jointLik] at h0
  exact ⟨q, jointLik, hq_nn, hq_sum, hlik_pos,
    lt_of_le_of_ne (emELBO_le_logLik hq_nn hq_sum hlik_pos)
      ((emELBO_eq_logLik_iff hq_nn hq_sum hlik_pos).not.mpr hnot_post)⟩

end Witnesses

end Papers.arxiv_2209_15097
