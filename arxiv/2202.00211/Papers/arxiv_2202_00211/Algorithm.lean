module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v1),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00211.Losses
public import Papers.arxiv_2202_00211.OrthogonalProjection
public import Papers.arxiv_2202_00211.SphereQuadratic
public import Papers.arxiv_2202_00211.PGDConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Complex.Basic

/-!
# Directed Graph Neural Network Ranking Architecture and Unfolded Proximal Steps

This module formalizes the GNNRank architecture and unfolded optimization pipeline from
Sections 3.4–3.6, Section 4.1, Figure 1, and Appendix D of Yixuan He, Quan Gan, David Wipf,
Gesine Reinert, Junchi Yan, and Mihai Cucuringu, *"GNNRank: Learning Global Rankings from Pairwise
Comparisons via Directed Graph Neural Networks"* (`arXiv:2202.00211v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Hermitian skew-adjacency spectral features** (Section 4.1 & Appendix D):
  `Papers.arxiv_2202_00211.hermitianSkewAdjacency`,
  `Papers.arxiv_2202_00211.hermitianSkewAdjacency_isHermitian`,
  `Papers.arxiv_2202_00211.hermitianSpectralFeatures`,
  `Papers.arxiv_2202_00211.hermitianSpectralFeatures_pair_norm_sq`.
- **Directed GNN aggregators (interface and simplified concrete DIMPA / IB encoders)**
  (Section 3.4 & Section 4.1):
  `Papers.arxiv_2202_00211.DigraphGNNEncoder`,
  `Papers.arxiv_2202_00211.DIMPAWeights`,
  `Papers.arxiv_2202_00211.dimpaStep`,
  `Papers.arxiv_2202_00211.dimpaEncoder`,
  `Papers.arxiv_2202_00211.InceptionBlockWeights`,
  `Papers.arxiv_2202_00211.inceptionBlockEncoder`.
- **Gaussian RBF similarity, combinatorial Laplacian, and pretraining loss** (Sections 3.5–3.6):
  `Papers.arxiv_2202_00211.nodeEmbedding`,
  `Papers.arxiv_2202_00211.gaussianSimilarity`,
  `Papers.arxiv_2202_00211.gaussianSimilarity_isSymm`,
  `Papers.arxiv_2202_00211.gaussianSimilarity_mem_Ioc`,
  `Papers.arxiv_2202_00211.graphLaplacian`,
  `Papers.arxiv_2202_00211.graphLaplacian_isSymm`,
  `Papers.arxiv_2202_00211.graphLaplacian_mulVec_one`,
  `Papers.arxiv_2202_00211.graphLaplacian_quadForm_eq_sum_sq`,
  `Papers.arxiv_2202_00211.graphLaplacian_posSemidef`,
  `Papers.arxiv_2202_00211.similarityPretrainLoss`,
  `Papers.arxiv_2202_00211.similarityPretrainLoss_nonneg`.
- **Algorithm 1 (`algo:proximal`) and monotone objective descent** (Section 3.6):
  `Papers.arxiv_2202_00211.zeroCenter`,
  `Papers.arxiv_2202_00211.reduceVec_zeroCenter`,
  `Papers.arxiv_2202_00211.proximalInit`,
  `Papers.arxiv_2202_00211.proximalLoop`,
  `Papers.arxiv_2202_00211.proximalGradientSteps`,
  `Papers.arxiv_2202_00211.proximalGradientSteps_mem_feasible`,
  `Papers.arxiv_2202_00211.quadForm_pgdStep_zero_le`,
  `Papers.arxiv_2202_00211.quadForm_proximalGradientSteps_antitone`.
- **Algorithm 2 (`algo:framework`) and 5 ranking variants** (Section 3.6 & Figure 1):
  `Papers.arxiv_2202_00211.GNNRankVariant`,
  `Papers.arxiv_2202_00211.distScores`,
  `Papers.arxiv_2202_00211.innerProductScores`,
  `Papers.arxiv_2202_00211.gnnRankScores`,
  `Papers.arxiv_2202_00211.norm_gnnRankScores_of_isProximal`,
  `Papers.arxiv_2202_00211.sum_gnnRankScores_of_isProximal`,
  `Papers.arxiv_2202_00211.exists_inducedRanking_gnnRankScores`.

## Source correspondence

Corresponds to `icml_arxiv.tex` and `ranking_framework_plot.pdf`:
- Section 3.4 (lines 315–318): `DigraphGNNEncoder`, `dimpaEncoder`, `inceptionBlockEncoder`,
  `nodeEmbedding`.
- Section 3.5 (, lines 327–333): `gaussianSimilarity`,
  `graphLaplacian`, `graphLaplacian_posSemidef`.
- Section 3.6 (Algorithm 1 , lines 403–427): `zeroCenter`,
  `proximalInit`, `proximalLoop`, `proximalGradientSteps`, `quadForm_pgdStep_zero_le`,
  `quadForm_proximalGradientSteps_antitone`.
- Section 3.6 (Algorithm 2 , lines 428–472, and Figure 1):
  `GNNRankVariant`, `distScores`, `innerProductScores`, `gnnRankScores`,
  `similarityPretrainLoss`.
- Section 4.1 (lines 519–520) and Appendix D (,
  lines 943–945): `hermitianSkewAdjacency`, `hermitianSkewAdjacency_isHermitian`,
  `hermitianSpectralFeatures`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00211

/-! ### 1. Hermitian Skew-Adjacency Matrix and Spectral Input Features -/

section HermitianFeatures

/-- Complex Hermitian skew-adjacency matrix $\mathbf{H}(\mathbf{A}) = i(\mathbf{A} -
\mathbf{A}^\top) \in \mathbb{C}^{n \times n}$ used to construct node input features when raw
node attributes are unavailable (Cucuringu et al., 2020; Section 4.1 & Appendix D). -/
@[expose] noncomputable def hermitianSkewAdjacency {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • ((A - Aᵀ).map Complex.ofReal)

theorem hermitianSkewAdjacency_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    hermitianSkewAdjacency A i j = Complex.I * ((A i j - A j i : ℝ) : ℂ) := rfl

/-- For every real adjacency matrix $\mathbf{A}$, the skew-adjacency matrix
$\mathbf{H}(\mathbf{A}) = i(\mathbf{A} - \mathbf{A}^\top)$ is Hermitian. -/
theorem hermitianSkewAdjacency_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (hermitianSkewAdjacency A).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, hermitianSkewAdjacency, Matrix.smul_apply,
    Matrix.map_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_I, Complex.ofReal_sub, map_sub, Complex.conj_ofReal]
  ring

/-- The diagonal entries of $\mathbf{H}(\mathbf{A})$ are zero. -/
@[simp]
theorem hermitianSkewAdjacency_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    hermitianSkewAdjacency A i i = 0 := by
  simp [hermitianSkewAdjacency_apply]

/-- Stacked $2K$-dimensional real input feature matrix $\mathbf{X} \in \mathbb{R}^{n \times 2K}$
formed by concatenating the real and imaginary parts of the top $K$ orthonormal eigenvectors of
$\mathbf{H}(\mathbf{A}) = i(\mathbf{A} - \mathbf{A}^\top)$ (Section 4.1 & Appendix D). -/
@[expose] noncomputable def hermitianSpectralFeatures {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (hK : K ≤ n) : Matrix (Fin n) (Fin (2 * K)) ℝ :=
  let hH := hermitianSkewAdjacency_isHermitian A
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  Matrix.of fun i c ↦
    if hc : c.1 < K then
      (hH.eigenvectorBasis (e ⟨c.1, by rw [Fintype.card_fin]; omega⟩) i).re
    else
      (hH.eigenvectorBasis (e ⟨c.1 - K, by rw [Fintype.card_fin]; omega⟩) i).im

/-- Each paired `(real, imag)` column block $(k, K + k)$ of `hermitianSpectralFeatures` has
unit Euclidean norm in $\mathbb{R}^{2n}$. -/
theorem hermitianSpectralFeatures_pair_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (hK : K ≤ n) (k : Fin K) :
    ∑ i : Fin n,
        ((hermitianSpectralFeatures A K hK i ⟨k.1, by omega⟩) ^ 2 +
          (hermitianSpectralFeatures A K hK i ⟨K + k.1, by omega⟩) ^ 2) = 1 := by
  let hH := hermitianSkewAdjacency_isHermitian A
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx : Fin (Fintype.card (Fin n)) := ⟨k.1, by rw [Fintype.card_fin]; omega⟩
  let v := hH.eigenvectorBasis (e idx)
  have hcol : ∀ i : Fin n,
      (hermitianSpectralFeatures A K hK i ⟨k.1, by omega⟩) ^ 2 +
        (hermitianSpectralFeatures A K hK i ⟨K + k.1, by omega⟩) ^ 2 = ‖v i‖ ^ 2 := by
    intro i
    have hk_lt : k.1 < K := k.2
    have hk_not_lt : ¬ (K + k.1 < K) := by omega
    have hre : hermitianSpectralFeatures A K hK i ⟨k.1, by omega⟩ = (v i).re := by
      dsimp only [hermitianSpectralFeatures]
      rw [Matrix.of_apply, dite_eq_left hk_lt]
    have him : hermitianSpectralFeatures A K hK i ⟨K + k.1, by omega⟩ = (v i).im := by
      dsimp only [hermitianSpectralFeatures]
      rw [Matrix.of_apply, dite_eq_right hk_not_lt]
      have hidx : (⟨K + k.1 - K, by rw [Fintype.card_fin]; omega⟩ :
          Fin (Fintype.card (Fin n))) = idx := by
        ext; dsimp [idx]; omega
      rw [hidx]
    rw [hre, him, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp_rw [hcol]
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.orthonormal.1 _, one_pow]
  rw [← hv_norm, EuclideanSpace.norm_sq_eq]

end HermitianFeatures

/-! ### 2. Directed Graph Neural Network Aggregators (DIMPA and Inception Block) -/

section DigraphGNN

/-- Elementwise ReLU applied to a matrix (using `Real.relu`). -/
@[expose] def reluMatrix {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ Real.relu (M i j)

theorem reluMatrix_nonneg {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    0 ≤ reluMatrix M i j := by
  rw [reluMatrix, Matrix.of_apply]
  exact Real.relu_nonneg (M i j)

/-- Row-normalized directed transition matrix $\mathbf{D}_{\text{out}}^{-1}\mathbf{A}$ with
zero rows preserved when a node has zero out-degree. -/
@[expose] noncomputable def rowNormalize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let deg := ∑ k : Fin n, A i k
    if deg = 0 then 0 else A i j / deg

theorem rowNormalize_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ rowNormalize A i j := by
  dsimp [rowNormalize]
  split_ifs with hdeg
  · exact le_rfl
  · exact div_nonneg (hA i j) (Finset.sum_nonneg fun k _ ↦ hA i k)

theorem rowNormalize_row_sum_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i : Fin n} (hpos : 0 < ∑ k : Fin n, A i k) :
    ∑ j : Fin n, rowNormalize A i j = 1 := by
  have hne : ∑ k : Fin n, A i k ≠ 0 := hpos.ne'
  simp only [rowNormalize, Matrix.of_apply, hne, ↓reduceIte, ← Finset.sum_div, div_self hne]

/-- General interface for a Directed Graph Neural Network (DGNN) encoder mapping a digraph
adjacency matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$ and node feature matrix
$\mathbf{X} \in \mathbb{R}^{n \times d_{\text{in}}}$ to node embeddings
$\mathbf{Z} \in \mathbb{R}^{n \times d}$ (Section 3.4). -/
structure DigraphGNNEncoder (n d_in d : ℕ) where
  /-- Forward embedding map $(\mathbf{A}, \mathbf{X}) \mapsto \mathbf{Z}$. -/
  encode : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin d_in) ℝ → Matrix (Fin n) (Fin d) ℝ

/-- Trainable weight matrices for a simplified concrete DIMPA-style directed message-passing layer
(motivated by He et al., 2021; Section 3.4 does not print explicit layer equations), separating
outgoing, incoming, and self-feature transformations. -/
structure DIMPAWeights (d_in d_out : ℕ) where
  /-- Outgoing-edge message weight matrix $\mathbf{W}_{\text{out}}$. -/
  wOut : Matrix (Fin d_in) (Fin d_out) ℝ
  /-- Incoming-edge message weight matrix $\mathbf{W}_{\text{in}}$. -/
  wIn : Matrix (Fin d_in) (Fin d_out) ℝ
  /-- Self-feature skip weight matrix $\mathbf{W}_{\text{self}}$. -/
  wSelf : Matrix (Fin d_in) (Fin d_out) ℝ

/-- Single simplified DIMPA-style directed message-passing layer:
$\mathbf{H}' = \mathrm{ReLU}(\widetilde{\mathbf{A}}_{\text{out}} \mathbf{H} \mathbf{W}_{\text{out}}
+ \widetilde{\mathbf{A}}_{\text{in}} \mathbf{H} \mathbf{W}_{\text{in}}
+ \mathbf{H} \mathbf{W}_{\text{self}})$. -/
noncomputable def dimpaStep {n d_in d_out : ℕ} (W : DIMPAWeights d_in d_out)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin d_in) ℝ) :
    Matrix (Fin n) (Fin d_out) ℝ :=
  reluMatrix (rowNormalize A * H * W.wOut + rowNormalize Aᵀ * H * W.wIn + H * W.wSelf)

theorem dimpaStep_nonneg {n d_in d_out : ℕ} (W : DIMPAWeights d_in d_out)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin d_in) ℝ)
    (i : Fin n) (j : Fin d_out) :
    0 ≤ dimpaStep W A H i j :=
  reluMatrix_nonneg _ i j

/-- Simplified multi-layer DIMPA-style concrete instantiation of `DigraphGNNEncoder` illustrating
direction-sensitive message passing (Section 3.4). -/
noncomputable def dimpaEncoder {n d_in d : ℕ} (wFirst : DIMPAWeights d_in d)
    (wHidden : List (DIMPAWeights d d)) : DigraphGNNEncoder n d_in d where
  encode A X := wHidden.foldl (fun H W ↦ dimpaStep W A H) (dimpaStep wFirst A X)

/-- `dimpaEncoder` distinguishes edge directionality: on the two-node directed edge $0 \to 1$,
transposing the adjacency matrix swaps incoming and outgoing features. -/
theorem dimpaEncoder_direction_sensitive :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let W : DIMPAWeights 1 1 := ⟨Matrix.of ![![1]], Matrix.of ![![0]], Matrix.of ![![0]]⟩
    (dimpaEncoder W []).encode A X 1 0 ≠ (dimpaEncoder W []).encode Aᵀ X 1 0 := by
  intro A X W
  simp only [dimpaEncoder, List.foldl_nil, dimpaStep, reluMatrix, Matrix.of_apply,
    rowNormalize, Real.relu_def]
  norm_num [Fin.sum_univ_two, Matrix.mul_apply, A, X, W]

/-- Trainable multi-scale branch weights for a simplified concrete Inception-Block-style
directed GNN instantiation (motivated by Tong et al., 2020; Section 3.4 does not print explicit
layer equations). -/
structure InceptionBlockWeights (numScales d_in d : ℕ) where
  /-- Outgoing $s$-step directed walk branch weights for $0 \le s < \text{numScales}$. -/
  wOut : Fin numScales → Matrix (Fin d_in) (Fin d) ℝ
  /-- Incoming $s$-step directed walk branch weights for $0 \le s < \text{numScales}$. -/
  wIn : Fin numScales → Matrix (Fin d_in) (Fin d) ℝ

/-- Simplified multi-scale Inception-Block-style concrete instantiation of `DigraphGNNEncoder`
aggregating $s$-step directed powers $(\widetilde{\mathbf{A}}_{\text{out}})^s$ and
$(\widetilde{\mathbf{A}}_{\text{in}})^s$ (Section 3.4). -/
noncomputable def inceptionBlockEncoder {n numScales d_in d : ℕ}
    (W : InceptionBlockWeights numScales d_in d) : DigraphGNNEncoder n d_in d where
  encode A X :=
    reluMatrix
      (∑ s : Fin numScales,
        ((rowNormalize A) ^ s.1 * X * W.wOut s + (rowNormalize Aᵀ) ^ s.1 * X * W.wIn s))

theorem inceptionBlockEncoder_nonneg {n numScales d_in d : ℕ}
    (W : InceptionBlockWeights numScales d_in d)
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin d_in) ℝ)
    (i : Fin n) (j : Fin d) :
    0 ≤ (inceptionBlockEncoder W).encode A X i j :=
  reluMatrix_nonneg _ i j

end DigraphGNN

/-! ### 3. Gaussian RBF Similarity Matrix, Combinatorial Laplacian, and Pretraining Loss -/

section SimilarityAndLaplacian

/-- Row vector $\mathbf{z}_i = (\mathbf{Z})_{(i,:)} \in \mathbb{R}^d$ of node embeddings
for node $v_i$ (Section 3.4, line 317). -/
@[expose] noncomputable def nodeEmbedding {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun c ↦ Z i c)

@[simp]
theorem nodeEmbedding_apply {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (c : Fin d) :
    nodeEmbedding Z i c = Z i c := rfl

/-- Gaussian RBF similarity matrix $\mathbf{S} \in \mathbb{R}^{n \times n}$ constructed from
node embeddings $\mathbf{Z} \in \mathbb{R}^{n \times d}$ with bandwidth parameter $\sigma$:
$\mathbf{S}_{i,j} = \exp(-\|\mathbf{z}_j - \mathbf{z}_i\|_2^2 / (\sigma^2 d))$
(Section 3.5, line 327; Algorithm 2, line 8). -/
@[expose] noncomputable def gaussianSimilarity {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Real.exp (- ‖nodeEmbedding Z j - nodeEmbedding Z i‖ ^ 2 / (σ ^ 2 * (d : ℝ)))

theorem gaussianSimilarity_apply {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (i j : Fin n) :
    gaussianSimilarity Z σ i j =
      Real.exp (- ‖nodeEmbedding Z j - nodeEmbedding Z i‖ ^ 2 / (σ ^ 2 * (d : ℝ))) := rfl

/-- The Gaussian RBF similarity matrix $\mathbf{S}$ is symmetric. -/
theorem gaussianSimilarity_isSymm {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) :
    (gaussianSimilarity Z σ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianSimilarity_apply, norm_sub_rev]

/-- Every diagonal entry of $\mathbf{S}$ equals $1$. -/
@[simp]
theorem gaussianSimilarity_diag {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) (i : Fin n) :
    gaussianSimilarity Z σ i i = 1 := by
  simp [gaussianSimilarity_apply]

/-- Every entry of $\mathbf{S}$ is strictly positive. -/
theorem gaussianSimilarity_pos {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (i j : Fin n) :
    0 < gaussianSimilarity Z σ i j :=
  Real.exp_pos _

/-- Every entry of $\mathbf{S}$ is at most $1$. -/
theorem gaussianSimilarity_le_one {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (i j : Fin n) :
    gaussianSimilarity Z σ i j ≤ 1 := by
  rw [gaussianSimilarity_apply, Real.exp_le_one_iff]
  have hnum : 0 ≤ ‖nodeEmbedding Z j - nodeEmbedding Z i‖ ^ 2 := sq_nonneg _
  have hden : 0 ≤ σ ^ 2 * (d : ℝ) := mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg hnum hden)

/-- Every entry of $\mathbf{S}$ lies in $(0, 1]$. -/
theorem gaussianSimilarity_mem_Ioc {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (i j : Fin n) :
    gaussianSimilarity Z σ i j ∈ Set.Ioc 0 1 :=
  ⟨gaussianSimilarity_pos Z σ i j, gaussianSimilarity_le_one Z σ i j⟩

/-- Degree $d_i = \sum_{j=1}^n \mathbf{S}_{i,j}$ of node $i$ in the similarity graph. -/
@[expose] def graphDegree {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, S i j

/-- Unnormalized (combinatorial) graph Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$, where
$\mathbf{D} = \mathrm{diag}(d_1, \dots, d_n)$ with $d_i = \sum_j \mathbf{S}_{i,j}$
(Section 3.5, lines 331–332). -/
@[expose] def graphLaplacian {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (graphDegree S) - S

theorem graphLaplacian_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    graphLaplacian S i j = (if i = j then ∑ k : Fin n, S i k else 0) - S i j := by
  simp [graphLaplacian, Matrix.diagonal_apply, graphDegree]

/-- The combinatorial Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$ of a symmetric matrix
$\mathbf{S}$ is symmetric. -/
theorem graphLaplacian_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (graphLaplacian S).IsSymm := by
  rw [graphLaplacian]
  exact (Matrix.isSymm_diagonal _).sub hS

/-- The all-ones vector $\mathbf{1}$ lies in the kernel of
$\mathbf{L} = \mathbf{D} - \mathbf{S}$. -/
theorem graphLaplacian_mulVec_one {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    graphLaplacian S *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, graphLaplacian_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, Pi.zero_apply]

/-- Exact edge-difference quadratic form identity for the combinatorial Laplacian:
$\mathbf{x}^\top \mathbf{L} \mathbf{x} = \frac{1}{2} \sum_{i,j} \mathbf{S}_{i,j} (x_i - x_j)^2$
whenever $\mathbf{S}$ is symmetric. -/
theorem graphLaplacian_quadForm_eq_sum_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (graphLaplacian S *ᵥ x.ofLp) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, S i j * (x i - x j) ^ 2 := by
  have h1 : x.ofLp ⬝ᵥ (graphLaplacian S *ᵥ x.ofLp) =
      ∑ i : Fin n, ∑ j : Fin n, S i j * (x.ofLp i ^ 2 - x.ofLp i * x.ofLp j) := by
    simp only [dotProduct, Matrix.mulVec, graphLaplacian_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ j : Fin n, ((if i = j then ∑ k : Fin n, S i k else 0) - S i j) * x.ofLp j) =
        (∑ k : Fin n, S i k) * x.ofLp i - ∑ j : Fin n, S i j * x.ofLp j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hdiag, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, S i j * (x.ofLp i ^ 2 - x.ofLp i * x.ofLp j) =
      ∑ i : Fin n, ∑ j : Fin n, S i j * (x.ofLp j ^ 2 - x.ofLp j * x.ofLp i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : S j i = S i j := congr_fun (congr_fun hS i) j
    rw [hsym]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, S i j * (x.ofLp i ^ 2 - x.ofLp i * x.ofLp j)) +
      (∑ i : Fin n, ∑ j : Fin n, S i j * (x.ofLp j ^ 2 - x.ofLp j * x.ofLp i)) =
      ∑ i : Fin n, ∑ j : Fin n, S i j * (x i - x j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Whenever $\mathbf{S}$ is symmetric and entrywise nonnegative, the combinatorial Laplacian
$\mathbf{L} = \mathbf{D} - \mathbf{S}$ is positive semi-definite. -/
theorem graphLaplacian_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hnonneg : ∀ i j, 0 ≤ S i j) :
    (graphLaplacian S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (graphLaplacian_isSymm hS), fun x ↦ ?_⟩
  rw [star_trivial]
  have hq := graphLaplacian_quadForm_eq_sum_sq hS (WithLp.toLp 2 x)
  change (WithLp.toLp 2 x).ofLp ⬝ᵥ (graphLaplacian S *ᵥ (WithLp.toLp 2 x).ofLp) ≥ 0
  rw [hq]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hnonneg i j) (sq_nonneg _))

/-- The Gaussian RBF Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$ is symmetric, annihilates
$\mathbf{1}$, and is positive semi-definite for every embedding matrix $\mathbf{Z}$ and
parameter $\sigma$. -/
theorem gaussianLaplacian_posSemidef {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) :
    (graphLaplacian (gaussianSimilarity Z σ)).PosSemidef :=
  graphLaplacian_posSemidef (gaussianSimilarity_isSymm Z σ)
    (fun i j ↦ (gaussianSimilarity_pos Z σ i j).le)

/-- Diagonal entries of $\mathbf{L} = \mathbf{D} - \mathbf{S}$ lie in $[0, n - 1]$ whenever
$\mathbf{S}_{i,j} \in [0, 1]$ for all $i, j$. -/
theorem graphLaplacian_diag_mem_Icc {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1) (i : Fin n) :
    0 ≤ graphLaplacian S i i ∧ graphLaplacian S i i ≤ (n : ℝ) - 1 := by
  rw [graphLaplacian_apply, ite_eq_left rfl]
  have hsplit : ∑ k : Fin n, S i k = S i i + ∑ k ∈ Finset.univ.erase i, S i k :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ S i k) (Finset.mem_univ i)).symm
  rw [hsplit, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ ↦ (hS i k).1, ?_⟩
  calc ∑ k ∈ Finset.univ.erase i, S i k
      ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hS i k).2
    _ = ((Finset.univ.erase i).card : ℝ) := by simp
    _ = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hn : 1 ≤ n := Fin.pos i
        simpa using Nat.cast_sub hn

/-- Maximum entry $\max_{i,j} \mathbf{M}_{i,j}$ of a matrix $\mathbf{M} \in \mathbb{R}^{n \times n}$
(defaulting to $0$ when $n = 0$). -/
noncomputable def maxMatrixEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.sup' Finset.univ
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
      (fun p : Fin n × Fin n ↦ M p.1 p.2)
  else 0

/-- Similarity pretraining loss comparing the GNN similarity matrix $\mathbf{S}$ against the
entrywise max-normalized SerialRank similarity matrix $\mathbf{S}' / \max(\mathbf{S}')$:
$\mathcal{L}_{\text{similarity}} = n^{-2} \|\mathbf{S} - \mathbf{S}' / \max(\mathbf{S}')\|_F^2$
(Section 3.6, line 472). -/
noncomputable def similarityPretrainLoss {n : ℕ}
    (S S' : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobeniusNormSq (S - (maxMatrixEntry S')⁻¹ • S') / (n : ℝ) ^ 2

theorem similarityPretrainLoss_nonneg {n : ℕ} (S S' : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ similarityPretrainLoss S S' :=
  div_nonneg (frobeniusNormSq_nonneg _) (sq_nonneg _)

theorem similarityPretrainLoss_eq_zero_of_eq {n : ℕ} (S' : Matrix (Fin n) (Fin n) ℝ) :
    similarityPretrainLoss ((maxMatrixEntry S')⁻¹ • S') S' = 0 := by
  simp [similarityPretrainLoss, frobeniusNormSq_def]

end SimilarityAndLaplacian

/-! ### 4. Algorithm 1 (`algo:proximal`) and Monotone Objective Descent -/

section ProximalGradientSteps

/-- Mean-centering of a score vector $\mathbf{r}' \in \mathbb{R}^n$:
$\mathbf{r}' - \left(\frac{1}{n}\sum_{i=1}^n r'_i\right)\mathbf{1}$ (Algorithm 1, line 1). -/
@[expose] noncomputable def zeroCenter {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  r - ((∑ i : Fin n, r i) / (n : ℝ)) • WithLp.toLp 2 (fun _ ↦ 1)

@[simp]
theorem zeroCenter_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    zeroCenter r i = r i - (∑ j : Fin n, r j) / (n : ℝ) := by
  simp [zeroCenter]

/-- For $n \ge 1$, `zeroCenter r` has zero coordinate sum. -/
theorem sum_zeroCenter {n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, zeroCenter r i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [zeroCenter_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne, sub_self]

/-- Left-multiplying by the truncated upper Hessenberg matrix $\mathbf{Q}'$ (`reduceVec`) is
invariant under mean-centering because $\mathbf{Q}'\mathbf{1} = \mathbf{0}$
(Section 3.6, lines 399–400 & Algorithm 1, lines 1–2). -/
theorem reduceVec_zeroCenter {m : ℕ} (r : EuclideanSpace ℝ (Fin (m + 1))) :
    reduceVec (zeroCenter r) = reduceVec r := by
  ext j
  simp only [reduceVec_apply, zeroCenter, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hQ1 : (upperHessenbergOrtho (m + 1) *ᵥ (fun _ ↦ (1 : ℝ))) j.succ = 0 := by
    rw [upperHessenbergOrtho_mulVec_one (m + 1) (Nat.succ_pos m)]
    simp
  change (upperHessenbergOrtho (m + 1) *ᵥ r.ofLp) j.succ -
      ((∑ i, r i) / ((m + 1 : ℕ) : ℝ)) *
        (upperHessenbergOrtho (m + 1) *ᵥ (fun _ ↦ (1 : ℝ))) j.succ =
    (upperHessenbergOrtho (m + 1) *ᵥ r.ofLp) j.succ
  rw [hQ1, mul_zero, sub_zero]

/-- Initial reduced unit-sphere iterate $\mathbf{y}^{(0)} \in \mathcal{S}^{n-2}$ in Algorithm 1
(lines 1–3): zero-center $\mathbf{r}'$, project via $\mathbf{Q}'$, and normalize onto
$\mathcal{S}^{n-2}$. -/
@[expose] noncomputable def proximalInit {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  sphereProj hm (reduceVec (zeroCenter r'))

theorem proximalInit_def {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    proximalInit hm r' = sphereProj hm (reduceVec (zeroCenter r')) := rfl

@[simp]
theorem norm_proximalInit {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖proximalInit hm r'‖ = 1 :=
  norm_sphereProj hm _

/-- Unfolded proximal gradient loop in reduced coordinates $\mathbf{y} \in \mathbb{R}^{n-1}$
(Algorithm 1, lines 5–9):
$\mathbf{y}^{(\gamma+1)} = \mathcal{P}_{\mathcal{S}^{n-2}}(\mathbf{y}^{(\gamma)} -
\alpha_\gamma (2\widetilde{\mathbf{L}})\mathbf{y}^{(\gamma)} / n)$. -/
@[expose] noncomputable def proximalLoop {m : ℕ} (hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (α : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => y₀
  | γ + 1 =>
      pgdStep hm (reducedMatrix L) 0 (2 * α γ / ((m + 1 : ℕ) : ℝ))
        (proximalLoop hm L α y₀ γ)

@[simp]
theorem proximalLoop_zero {m : ℕ} (hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (α : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    proximalLoop hm L α y₀ 0 = y₀ := rfl

@[simp]
theorem proximalLoop_succ {m : ℕ} (hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (α : ℕ → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (γ : ℕ) :
    proximalLoop hm L α y₀ (γ + 1) =
      pgdStep hm (reducedMatrix L) 0 (2 * α γ / ((m + 1 : ℕ) : ℝ))
        (proximalLoop hm L α y₀ γ) := rfl

/-- When the step sizes are constant $\alpha_\gamma = \alpha$, `proximalLoop` coincides with
`pgdIter` at effective step size $\beta = 2\alpha / n$. -/
theorem proximalLoop_const_eq_pgdIter {m : ℕ} (hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (α₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (γ : ℕ) :
    proximalLoop hm L (fun _ ↦ α₀) y₀ γ =
      pgdIter hm (reducedMatrix L) 0 (2 * α₀ / ((m + 1 : ℕ) : ℝ)) y₀ γ := by
  induction γ with
  | zero => rfl
  | succ k ih => rw [proximalLoop_succ, pgdIter_succ, ih]

/-- **Algorithm 1 (`algo:proximal`, Proximal Gradient Steps)**: Given an initial score vector
$\mathbf{r}' \in \mathbb{R}^n$ ($n = m + 1 \ge 2$), graph Laplacian $\mathbf{L}$, step count
$\Gamma$, and step sizes $\{\alpha_\gamma\}$, computes the updated score vector
$\mathbf{r} = \mathbf{Q}^\top \mathrm{CONCAT}(0, \mathbf{y}^{(\Gamma)}) \in \mathbb{R}^n$. -/
@[expose] noncomputable def proximalGradientSteps {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  liftVec (proximalLoop hm L α (proximalInit hm r') Γ)

theorem proximalGradientSteps_def {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) :
    proximalGradientSteps hm r' L Γ α =
      liftVec (proximalLoop hm L α (proximalInit hm r') Γ) := rfl

/-- Every iterate of `proximalLoop` starting from `proximalInit hm r'` has unit norm. -/
theorem norm_proximalLoop {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (α : ℕ → ℝ) (γ : ℕ) :
    ‖proximalLoop hm L α (proximalInit hm r') γ‖ = 1 := by
  cases γ with
  | zero => exact norm_sphereProj hm _
  | succ k => exact norm_sphereProj hm _

/-- The output $\mathbf{r}$ of Algorithm 1 always has unit $\ell_2$-norm
($\|\mathbf{r}\|_2 = 1$). -/
theorem norm_proximalGradientSteps {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) :
    ‖proximalGradientSteps hm r' L Γ α‖ = 1 := by
  rw [proximalGradientSteps, norm_liftVec, norm_proximalLoop]

/-- The output $\mathbf{r}$ of Algorithm 1 always satisfies the zero-sum constraint
$\mathbf{r}^\top \mathbf{1} = 0$. -/
theorem sum_proximalGradientSteps {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) :
    ∑ i : Fin (m + 1), proximalGradientSteps hm r' L Γ α i = 0 :=
  sum_liftVec _

/-- The output of Algorithm 1 always lies in the feasible set
$\{\mathbf{r} \in \mathbb{R}^n : \|\mathbf{r}\|_2^2 = 1 \wedge \mathbf{r}^\top \mathbf{1} = 0\}$
of Problem (5). -/
theorem proximalGradientSteps_mem_feasible {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) :
    proximalGradientSteps hm r' L Γ α ∈
      {r : EuclideanSpace ℝ (Fin (m + 1)) | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} :=
  ⟨by rw [norm_proximalGradientSteps, one_pow], sum_proximalGradientSteps hm r' L Γ α⟩

/-- **Monotone Descent of Homogeneous Spherical PGD**: For any symmetric matrix
$\mathbf{B} \in \mathbb{R}^{m \times m}$, unit vector $\mathbf{y} \in \mathcal{S}^{m-1}$, and
step size $\beta \ge 0$ satisfying $\beta \lambda_k(\mathbf{B}) \le 1$ for all eigenvalues
$\lambda_k(\mathbf{B})$, one homogeneous PGD step
$\mathbf{y}^+ = \mathcal{P}_{\mathcal{S}^{m-1}}(\mathbf{y} - \beta \mathbf{B}\mathbf{y})$
never increases $\mathbf{y}^\top \mathbf{B}\mathbf{y}$. -/
theorem quadForm_pgdStep_zero_le {m : ℕ} (hm : 0 < m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) {y : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hβ_eig : ∀ k : Fin m, β * (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues k ≤ 1) :
    (pgdStep hm B 0 β y).ofLp ⬝ᵥ (B *ᵥ (pgdStep hm B 0 β y).ofLp) ≤
      y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
  let hBh := Matrix.isHermitian_iff_isSymm.mpr hB
  let q := hBh.eigenvectorBasis
  let μ := hBh.eigenvalues
  have hqeig : ∀ k : Fin m, matrixOp B (q k) = μ k • q k := fun k ↦ by
    ext j
    exact congr_fun (hBh.mulVec_eigenvectorBasis k) j
  have hquad_spec : ∀ v : EuclideanSpace ℝ (Fin m),
      v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = ∑ k : Fin m, μ k * (q.repr v k) ^ 2 := by
    intro v
    have hrepr : ∀ k : Fin m, q.repr (matrixOp B v) k = μ k * q.repr v k := fun k ↦ by
      rw [q.repr_apply_apply, q.repr_apply_apply, inner_matrixOp_comm hB, hqeig k,
        inner_smul_left, RCLike.conj_to_real]
    rw [← inner_matrixOp_eq_dotProduct]
    calc ⟪v, matrixOp B v⟫_ℝ = ⟪q.repr v, q.repr (matrixOp B v)⟫_ℝ :=
          (q.repr.inner_map_map _ _).symm
      _ = ∑ k : Fin m, μ k * (q.repr v k) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_spec : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ^ 2 = ∑ k : Fin m, (q.repr v k) ^ 2 := by
    intro v
    rw [← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  let c : Fin m → ℝ := fun k ↦ q.repr y k
  have hc_sum : ∑ k : Fin m, c k ^ 2 = 1 := by
    simpa [c, hy] using (hnorm_spec y).symm
  let u : EuclideanSpace ℝ (Fin m) := y - β • (matrixOp B y - 0)
  have hu_repr : ∀ k : Fin m, q.repr u k = (1 - β * μ k) * c k := fun k ↦ by
    have hrepr_By : q.repr (matrixOp B y) k = μ k * c k := by
      rw [q.repr_apply_apply, inner_matrixOp_comm hB, hqeig k, inner_smul_left,
        RCLike.conj_to_real, ← q.repr_apply_apply]
    simp only [u, sub_zero, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hrepr_By, c]
    ring
  by_cases hu0 : u = 0
  · have hex_nz : ∃ k₀ : Fin m, c k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : Fin m, c k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_nz
    have hμk₀ : 1 - β * μ k₀ = 0 := by
      have h0 : (1 - β * μ k₀) * c k₀ = 0 := by
        rw [← hu_repr k₀, hu0, map_zero]
        rfl
      exact (mul_eq_zero.mp h0).resolve_right hk₀
    have hβ_pos : 0 < β := by
      by_contra hle
      have hβ0 : β = 0 := le_antisymm (not_lt.mp hle) hβ
      rw [hβ0, zero_mul, sub_zero] at hμk₀
      exact one_ne_zero hμk₀
    have hμ_le : ∀ k : Fin m, μ k ≤ β⁻¹ := fun k ↦ by
      rw [inv_eq_one_div, le_div_iff₀' hβ_pos]
      exact hβ_eig k
    have hy_val : y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) = β⁻¹ := by
      rw [hquad_spec y]
      have hterm : ∀ k : Fin m, μ k * c k ^ 2 = β⁻¹ * c k ^ 2 := fun k ↦ by
        by_cases hck : c k = 0
        · simp [hck]
        · have h1 : 1 - β * μ k = 0 := by
            have h0 : (1 - β * μ k) * c k = 0 := by
              rw [← hu_repr k, hu0, map_zero]
              rfl
            exact (mul_eq_zero.mp h0).resolve_right hck
          have hμ_eq : μ k = β⁻¹ := by
            have : β * μ k = 1 := by linarith
            exact eq_inv_of_mul_eq_one_right this
          rw [hμ_eq]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, hc_sum, mul_one]
    have hw_val : (pgdStep hm B 0 β y).ofLp ⬝ᵥ (B *ᵥ (pgdStep hm B 0 β y).ofLp) ≤ β⁻¹ := by
      rw [hquad_spec]
      calc ∑ k : Fin m, μ k * (q.repr (pgdStep hm B 0 β y) k) ^ 2
          ≤ ∑ k : Fin m, β⁻¹ * (q.repr (pgdStep hm B 0 β y) k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hμ_le k) (sq_nonneg _)
        _ = β⁻¹ * ∑ k : Fin m, (q.repr (pgdStep hm B 0 β y) k) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = β⁻¹ * ‖pgdStep hm B 0 β y‖ ^ 2 := by rw [← hnorm_spec]
        _ = β⁻¹ := by rw [pgdStep_def, norm_sphereProj hm _, one_pow, mul_one]
    linarith
  · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hstep_eq : pgdStep hm B 0 β y = (‖u‖)⁻¹ • u := by
      rw [pgdStep_def]
      exact sphereProj_of_ne_zero hm hu0
    have hstep_quad :
        (pgdStep hm B 0 β y).ofLp ⬝ᵥ (B *ᵥ (pgdStep hm B 0 β y).ofLp) =
          (‖u‖ ^ 2)⁻¹ * (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) := by
      rw [hstep_eq, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← inv_pow, sq]
    rw [hstep_quad, inv_mul_le_iff₀ hu_pos]
    have hdiff_nonneg :
        0 ≤ (y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) * ‖u‖ ^ 2 - (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) := by
      have h1 : (y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) * ‖u‖ ^ 2 =
          ∑ j : Fin m, ∑ k : Fin m, c j ^ 2 * c k ^ 2 * (μ j * (1 - β * μ k) ^ 2) := by
        rw [hquad_spec y, hnorm_spec u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hu_repr k]
        dsimp [c]
        ring
      have h2 : u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) =
          ∑ j : Fin m, ∑ k : Fin m, c j ^ 2 * c k ^ 2 * (μ k * (1 - β * μ k) ^ 2) := by
        have hmul1 : u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) =
            (∑ j : Fin m, c j ^ 2) * (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) := by
          rw [hc_sum, one_mul]
        rw [hmul1, hquad_spec u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hu_repr k]
        ring
      have hsub_double :
          (y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) * ‖u‖ ^ 2 - (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) =
            ∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * ((μ j - μ k) * (1 - β * μ k) ^ 2) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsym_double :
          (∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * ((μ j - μ k) * (1 - β * μ k) ^ 2)) =
            ∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * ((μ k - μ j) * (1 - β * μ j) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have htwice :
          2 * ((y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) * ‖u‖ ^ 2 - (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp))) =
            ∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * (β * (μ j - μ k) ^ 2 * (2 - β * (μ j + μ k))) := by
        have hadd : (∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * ((μ j - μ k) * (1 - β * μ k) ^ 2)) +
            (∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * ((μ k - μ j) * (1 - β * μ j) ^ 2)) =
            ∑ j : Fin m, ∑ k : Fin m,
              c j ^ 2 * c k ^ 2 * (β * (μ j - μ k) ^ 2 * (2 - β * (μ j + μ k))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      have htwice_nonneg :
          0 ≤ 2 * ((y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) * ‖u‖ ^ 2 - (u.ofLp ⬝ᵥ (B *ᵥ u.ofLp))) := by
        rw [htwice]
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
        have h1 : 0 ≤ c j ^ 2 * c k ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have h2 : 0 ≤ β * (μ j - μ k) ^ 2 := mul_nonneg hβ (sq_nonneg _)
        have h3 : 0 ≤ 2 - β * (μ j + μ k) := by
          have hj := hβ_eig j
          have hk := hβ_eig k
          linarith [show β * (μ j + μ k) = β * μ j + β * μ k by ring]
        exact mul_nonneg h1 (mul_nonneg h2 h3)
      linarith
    linarith

/-- **Algorithm 1 (`algo:proximal`) Monotone Descent**: When $\mathbf{L}$ is symmetric and the
step sizes satisfy $0 \le \alpha_\gamma$ and
$\frac{2\alpha_\gamma}{n}\lambda_k(\widetilde{\mathbf{L}}) \le 1$ for all eigenvalues of
$\widetilde{\mathbf{L}}$, the Problem (5) objective $\mathbf{r}^\top \mathbf{L} \mathbf{r}$ of
Algorithm 1 is nonincreasing in the iteration count $\Gamma$ (Section 3.6, line 402). -/
theorem quadForm_proximalGradientSteps_antitone {m : ℕ} (hm : 0 < m)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsSymm) (α : ℕ → ℝ) (hα_nonneg : ∀ γ : ℕ, 0 ≤ α γ)
    (hα_eig : ∀ (γ : ℕ) (k : Fin m),
      (2 * α γ / ((m + 1 : ℕ) : ℝ)) *
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_reducedMatrix hL)).eigenvalues k ≤ 1) :
    Antitone (fun Γ : ℕ ↦
      (proximalGradientSteps hm r' L Γ α).ofLp ⬝ᵥ
        (L *ᵥ (proximalGradientSteps hm r' L Γ α).ofLp)) := by
  refine antitone_nat_of_succ_le fun Γ ↦ ?_
  dsimp only [proximalGradientSteps]
  rw [quadForm_liftVec, quadForm_liftVec, proximalLoop_succ]
  have hy_sph : ‖proximalLoop hm L α (proximalInit hm r') Γ‖ ^ 2 = 1 := by
    rw [norm_proximalLoop, one_pow]
  have hβ_nonneg : 0 ≤ 2 * α Γ / ((m + 1 : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (hα_nonneg Γ)) (Nat.cast_nonneg _)
  exact quadForm_pgdStep_zero_le hm (isSymm_reducedMatrix hL) hy_sph hβ_nonneg (hα_eig Γ)

end ProximalGradientSteps

/-! ### 5. Algorithm 2 (`algo:framework`), Five Variants, and 1D Ordering -/

section GNNRankFramework

/-- The five GNNRank model variants in Algorithm 2 (`algo:framework`) and Figure 1:
two non-proximal variants (`dist`, `innerProduct`) and three proximal variants
(`proximalDist`, `proximalInnerProduct`, `proximalBaseline`). -/
inductive GNNRankVariant where
  /-- Non-proximal Gaussian RBF distance head:
  $r_i = \exp(-\|\mathbf{a} - \mathbf{z}_i\|_2^2 / (\sigma^2 d))$. -/
  | dist
  /-- Non-proximal inner-product sigmoid head:
  $r_i = \mathrm{sigmoid}(\mathbf{z}_i \cdot \mathbf{a} + b)$. -/
  | innerProduct
  /-- Proximal variant initialized from the `"dist"` score vector. -/
  | proximalDist
  /-- Proximal variant initialized from the `"innerproduct"` score vector. -/
  | proximalInnerProduct
  /-- Proximal variant initialized from an external baseline score vector $\mathbf{r}'$. -/
  | proximalBaseline
  deriving DecidableEq, Repr

/-- Whether a `GNNRankVariant` applies Algorithm 1 proximal gradient unfolding. -/
@[expose] def GNNRankVariant.isProximal : GNNRankVariant → Bool
  | .dist => false
  | .innerProduct => false
  | .proximalDist => true
  | .proximalInnerProduct => true
  | .proximalBaseline => true

/-- Non-proximal `"dist"` score vector (Algorithm 2, line 3 & Section 3.6, line 464):
$r_i = \exp(-\|\mathbf{a} - \mathbf{z}_i\|_2^2 / (\sigma^2 d))$. -/
@[expose] noncomputable def distScores {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Real.exp (- ‖a - nodeEmbedding Z i‖ ^ 2 / (σ ^ 2 * (d : ℝ)))

theorem distScores_apply {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n) :
    distScores Z a σ i = Real.exp (- ‖a - nodeEmbedding Z i‖ ^ 2 / (σ ^ 2 * (d : ℝ))) := rfl

theorem distScores_pos {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n) :
    0 < distScores Z a σ i :=
  Real.exp_pos _

theorem distScores_le_one {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n) :
    distScores Z a σ i ≤ 1 := by
  rw [distScores_apply, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)))

/-- Non-proximal `"innerproduct"` score vector (Algorithm 2, line 5 & Section 3.6, line 462):
$r_i = \mathrm{sigmoid}(\mathbf{z}_i \cdot \mathbf{a} + b)$. -/
@[expose] noncomputable def innerProductScores {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Real.sigmoid (⟪nodeEmbedding Z i, a⟫_ℝ + b)

theorem innerProductScores_apply {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin n) :
    innerProductScores Z a b i = Real.sigmoid (⟪nodeEmbedding Z i, a⟫_ℝ + b) := rfl

theorem innerProductScores_pos {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin n) :
    0 < innerProductScores Z a b i :=
  Real.sigmoid_pos _

theorem innerProductScores_lt_one {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin n) :
    innerProductScores Z a b i < 1 :=
  Real.sigmoid_lt_one _

/-- **Algorithm 2 (`algo:framework`, GNNRank: Proposed Ranking Framework)** (lines 1–16 & Fig. 1):
Given digraph adjacency matrix $\mathbf{A}$, node features $\mathbf{X}$, directed GNN encoder,
variant choice, trainable head parameters $(\mathbf{a}, b, \sigma)$, proximal parameters
$(\Gamma, \alpha)$, and baseline score vector $\mathbf{r}'$, returns the output score vector
$\mathbf{r} \in \mathbb{R}^{m+1}$. -/
@[expose] noncomputable def gnnRankScores {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (variant : GNNRankVariant)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ)
    (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  let Z := encoder.encode A X
  let rInit :=
    match variant with
    | .dist | .proximalDist => distScores Z a σ
    | .innerProduct | .proximalInnerProduct => innerProductScores Z a b
    | .proximalBaseline => r'
  if variant.isProximal then
    let L := graphLaplacian (gaussianSimilarity Z σ)
    proximalGradientSteps hm rInit L Γ α
  else
    rInit

theorem gnnRankScores_dist {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    gnnRankScores hm encoder A X .dist a b σ Γ α r' =
      distScores (encoder.encode A X) a σ := rfl

theorem gnnRankScores_innerProduct {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    gnnRankScores hm encoder A X .innerProduct a b σ Γ α r' =
      innerProductScores (encoder.encode A X) a b := rfl

theorem gnnRankScores_proximalDist {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    gnnRankScores hm encoder A X .proximalDist a b σ Γ α r' =
      proximalGradientSteps hm (distScores (encoder.encode A X) a σ)
        (graphLaplacian (gaussianSimilarity (encoder.encode A X) σ)) Γ α := rfl

theorem gnnRankScores_proximalInnerProduct {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    gnnRankScores hm encoder A X .proximalInnerProduct a b σ Γ α r' =
      proximalGradientSteps hm (innerProductScores (encoder.encode A X) a b)
        (graphLaplacian (gaussianSimilarity (encoder.encode A X) σ)) Γ α := rfl

theorem gnnRankScores_proximalBaseline {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    gnnRankScores hm encoder A X .proximalBaseline a b σ Γ α r' =
      proximalGradientSteps hm r'
        (graphLaplacian (gaussianSimilarity (encoder.encode A X) σ)) Γ α := rfl

/-- Every proximal variant of Algorithm 2 outputs a unit-norm score vector
($\|\mathbf{r}\|_2 = 1$). -/
theorem norm_gnnRankScores_of_isProximal {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    {variant : GNNRankVariant} (hprox : variant.isProximal = true)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖gnnRankScores hm encoder A X variant a b σ Γ α r'‖ = 1 := by
  simp only [gnnRankScores, hprox, ↓reduceIte]
  exact norm_proximalGradientSteps hm _ _ Γ α

/-- Every proximal variant of Algorithm 2 outputs a zero-sum score vector
($\mathbf{r}^\top \mathbf{1} = 0$). -/
theorem sum_gnnRankScores_of_isProximal {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    {variant : GNNRankVariant} (hprox : variant.isProximal = true)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ i : Fin (m + 1), gnnRankScores hm encoder A X variant a b σ Γ α r' i = 0 := by
  simp only [gnnRankScores, hprox, ↓reduceIte]
  exact sum_proximalGradientSteps hm _ _ Γ α

/-- Every GNNRank output score vector induces a global 1D ordering permutation
$\sigma \in \mathfrak{S}_n$ (Figure 1, "1D ordering" & Section 3.1, line 238). -/
theorem exists_inducedRanking_gnnRankScores {m d_in d : ℕ} (hm : 0 < m)
    (encoder : DigraphGNNEncoder (m + 1) d_in d)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Matrix (Fin (m + 1)) (Fin d_in) ℝ)
    (variant : GNNRankVariant)
    (a : EuclideanSpace ℝ (Fin d)) (b σ : ℝ)
    (Γ : ℕ) (α : ℕ → ℝ) (r' : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      IsInducedRanking (gnnRankScores hm encoder A X variant a b σ Γ α r').ofLp π :=
  exists_isInducedRanking _

end GNNRankFramework

end Papers.arxiv_2202_00211
