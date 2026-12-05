module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.Defs

/-!
# SimCLR, MDS, BarlowTwins, CCA, and Downstream Probe Definitions

This module formalizes the contrastive graph-estimation objectives, SimCLR similarity and loss
variants, Multi-Dimensional Scaling (MDS / Kernel MDS), BarlowTwins, Canonical Correlation
Analysis (CCA), and downstream linear-probe objectives of Randall Balestriero and Yann LeCun,
*Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
Embedding Methods* (`arXiv:2205.11508v1`).

## Main declarations

* `Papers.«arxiv-2205.11508».IsZeroDiagNonneg`, `Papers.«arxiv-2205.11508».IsSymmetricGraph`,
  `Papers.«arxiv-2205.11508».IsRightStochasticGraph`, `Papers.«arxiv-2205.11508».regLog`,
  `Papers.«arxiv-2205.11508».regQuadHalf`, `Papers.«arxiv-2205.11508».regQuadFull`,
  `Papers.«arxiv-2205.11508».graphEstObjective`: graph spaces and regularizers (`\label{eq:opti_W}`,
  `\label{eq:R_C}`).
* `Papers.«arxiv-2205.11508».expGraphEst`, `Papers.«arxiv-2205.11508».softmaxGraphEst`,
  `Papers.«arxiv-2205.11508».cosineSim`, `Papers.«arxiv-2205.11508».cosineDist`,
  `Papers.«arxiv-2205.11508».simclrSimilarity`, `Papers.«arxiv-2205.11508».reluGraphEst`,
  `Papers.«arxiv-2205.11508».reluRightStochPaper`,
  `Papers.«arxiv-2205.11508».reluRightStochMasked`,
  `Papers.«arxiv-2205.11508».simclrEuclidLoss`, `Papers.«arxiv-2205.11508».simclrCrossEntropyLoss`,
  `Papers.«arxiv-2205.11508».mdsLoss`, `Papers.«arxiv-2205.11508».kernelMdsLoss`: SimCLR pairwise
  estimates, losses, and MDS / Kernel MDS objectives.
* `Papers.«arxiv-2205.11508».crossCorrNormalized`, `Papers.«arxiv-2205.11508».whitenedCrossCorr`,
  `Papers.«arxiv-2205.11508».barlowTwinsLoss`, `Papers.«arxiv-2205.11508».IsCCAWhitened`,
  `Papers.«arxiv-2205.11508».IsCCADiagFeasible`, `Papers.«arxiv-2205.11508».ccaTraceObjective`,
  `Papers.«arxiv-2205.11508».linearProbeLoss`, `Papers.«arxiv-2205.11508».affineProbeLoss`:
  BarlowTwins, CCA, and downstream linear/affine probe losses.

## Source correspondence

* `content/background.tex` (`\label{eq:simCLR}`, `\label{eq:simclr}`, `\label{eq:BT}`).
* `content/simclr.tex` (`\label{eq:opti_W}`, `\label{eq:R_C}`, `\label{eq:opti_W_simclr}`,
  `\label{eq:simclr_G1}`, `\label{eq:simclr_G2}`, `\label{eq:simCLR2}`).
* `content/barlowtwins.tex` (`\label{eq:CCA}`).
* `content/downstream.tex` (`\label{sec:MSE}`).

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for minor notation fixes noted
in the definitions (off-diagonal indicator in `eq:simCLR`/`eq:opti_W_simclr` and off-diagonal index
`k'` in `eq:BT`, confirmed by the source's companion Python implementations and proofs).
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius

/-! ### SimCLR Graph Estimation, Regularizers, and MDS Objectives -/

/-- Nonnegative `N × N` weight matrices with zero diagonal. -/
def IsZeroDiagNonneg {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i : Fin N, W i i = 0) ∧ ∀ i j : Fin N, 0 ≤ W i j

@[simp]
theorem isZeroDiagNonneg_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    IsZeroDiagNonneg W ↔ (∀ i : Fin N, W i i = 0) ∧ ∀ i j : Fin N, 0 ≤ W i j := by rfl

/-- Space $\mathcal{G}$ of symmetric nonnegative weight matrices with zero diagonal
(`content/simclr.tex`, line 36). -/
def IsSymmetricGraph {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  W.IsSymm ∧ IsZeroDiagNonneg W

@[simp]
theorem isSymmetricGraph_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    IsSymmetricGraph W ↔ W.IsSymm ∧ IsZeroDiagNonneg W := by rfl

/-- Space of zero-diagonal nonnegative right-stochastic weight matrices
($W \mathbf{1} = \mathbf{1}$) used in SimCLR (`content/background.tex`, line 48;
`content/proof.tex`, line 250). -/
def IsRightStochasticGraph {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsZeroDiagNonneg W ∧ ∀ i : Fin N, ∑ j : Fin N, W i j = 1

@[simp]
theorem isRightStochasticGraph_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    IsRightStochasticGraph W ↔ IsZeroDiagNonneg W ∧ ∀ i : Fin N, ∑ j : Fin N, W i j = 1 := by
  rfl

/-- Negative-entropy regularizer $\mathcal{R}_{\mathrm{log}}(W) = \sum_{i \neq j} \tau W_{i,j}
(\log W_{i,j} - 1)$ (`\label{eq:R_C}`, with $0 \log 0 = 0$). -/
noncomputable def regLog {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (Real.log (W i j) - 1)

theorem regLog_def {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    regLog τ W = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (Real.log (W i j) - 1) := by
  rfl

/-- Quadratic regularizer $\sum_{i \neq j} \tau W_{i,j}(W_{i,j}/2 - 1)$ used in the proof of
`\label{eq:simclr_G1}` and `\label{eq:simclr_G2}` (`content/proof.tex`, line 294). -/
noncomputable def regQuadHalf {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (W i j / 2 - 1)

theorem regQuadHalf_def {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    regQuadHalf τ W = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (W i j / 2 - 1) := by
  rfl

/-- Unhalved display quadratic regularizer $\mathcal{R}_{\mathrm{F}}(W) = \sum_{i \neq j} \tau
W_{i,j}(W_{i,j} - 1)$ written in `\label{eq:R_C}` (`content/simclr.tex`, line 39). -/
def regQuadFull {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (W i j - 1)

theorem regQuadFull_def {N : ℕ} (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    regQuadFull τ W = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, τ * W i j * (W i j - 1) := by rfl

/-- Graph weight estimation objective $\sum_{i,j} D_{i,j} W_{i,j} + \mathcal{R}(W)$
(`\label{eq:opti_W}`). -/
def graphEstObjective {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, D i j * W i j) + R W

theorem graphEstObjective_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    graphEstObjective D R W = (∑ i : Fin N, ∑ j : Fin N, D i j * W i j) + R W := by rfl

/-- Unconstrained entropic graph weight estimate
$(\widehat{G}_{d,\mathcal{R}_{\mathrm{log}}})_{i,j} = e^{-D_{i,j}/\tau}\mathbf{1}_{i \neq j}$
(`content/simclr.tex`, line 56). -/
noncomputable def expGraphEst {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then Real.exp (-D i j / τ) else 0

@[simp]
theorem expGraphEst_apply {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    expGraphEst τ D i j = if i ≠ j then Real.exp (-D i j / τ) else 0 := by rfl

/-- Right-stochastic softmax graph weight estimate
$(\widehat{G}_{d,\mathcal{R}_{\mathrm{log}}})_{i,j} = \frac{e^{-D_{i,j}/\tau}}{\sum_{k \neq i}
e^{-D_{i,k}/\tau}}\mathbf{1}_{i \neq j}$ (`\label{eq:opti_W_simclr}`). -/
noncomputable def softmaxGraphEst {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i ≠ j then
      Real.exp (-D i j / τ) / ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ)
    else 0

@[simp]
theorem softmaxGraphEst_apply {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    softmaxGraphEst τ D i j =
      if i ≠ j then
        Real.exp (-D i j / τ) / ∑ k ∈ Finset.univ.erase i, Real.exp (-D i k / τ)
      else 0 := by rfl

/-- Cosine similarity $\frac{\langle u, v \rangle}{\|u\|_2 \|v\|_2}$ on `Fin K → ℝ`. -/
noncomputable def cosineSim {K : ℕ} (u v : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, u k * v k) /
    (Real.sqrt (∑ k : Fin K, u k ^ 2) * Real.sqrt (∑ k : Fin K, v k ^ 2))

theorem cosineSim_def {K : ℕ} (u v : Fin K → ℝ) :
    cosineSim u v =
      (∑ k : Fin K, u k * v k) /
        (Real.sqrt (∑ k : Fin K, u k ^ 2) * Real.sqrt (∑ k : Fin K, v k ^ 2)) := by rfl

/-- Cosine distance $d_{\mathrm{cos}}(u, v) = 1 - \mathrm{CoSim}(u, v)$
(`content/proof.tex`, line 286). -/
noncomputable def cosineDist {K : ℕ} (u v : Fin K → ℝ) : ℝ :=
  1 - cosineSim u v

theorem cosineDist_def {K : ℕ} (u v : Fin K → ℝ) :
    cosineDist u v = 1 - cosineSim u v := by rfl

/-- SimCLR cosine-similarity softmax matrix (`\label{eq:simCLR}`, `content/background.tex`,
lines 46 and 55–58, with off-diagonal indicator $\mathbf{1}_{i \neq j}$). -/
noncomputable def simclrSimilarity {N K : ℕ} (τ : ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i ≠ j then
      Real.exp (cosineSim (Z i) (Z j) / τ) /
        ∑ k ∈ Finset.univ.erase i, Real.exp (cosineSim (Z i) (Z k) / τ)
    else 0

@[simp]
theorem simclrSimilarity_apply {N K : ℕ} (τ : ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) (i j : Fin N) :
    simclrSimilarity τ Z i j =
      if i ≠ j then
        Real.exp (cosineSim (Z i) (Z j) / τ) /
          ∑ k ∈ Finset.univ.erase i, Real.exp (cosineSim (Z i) (Z k) / τ)
      else 0 := by rfl

/-- ReLU graph weight estimate $\mathrm{ReLU}(\mathbf{1}\mathbf{1}^T - I - D/\tau)$
(`\label{eq:simclr_G1}`). -/
noncomputable def reluGraphEst {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ max 0 ((onesMatrix N - 1 - τ⁻¹ • D) i j)

@[simp]
theorem reluGraphEst_apply {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    reluGraphEst τ D i j = max 0 ((onesMatrix N - 1 - τ⁻¹ • D) i j) := by rfl

/-- Unmasked matrix display formula from `\label{eq:simclr_G2}`:
$\mathrm{ReLU}(\frac{1}{N-1}(\mathbf{1}\mathbf{1}^T - I) -
\frac{1}{\tau} D(I - \frac{1}{N-1}\mathbf{1}\mathbf{1}^T))$. -/
noncomputable def reluRightStochPaper {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let M := ((N : ℝ) - 1)⁻¹ • (onesMatrix N - 1) -
    τ⁻¹ • (D * (1 - ((N : ℝ) - 1)⁻¹ • onesMatrix N))
  Matrix.of fun i j ↦ max 0 (M i j)

/-- Zero-diagonal off-diagonal right-stochastic quadratic estimate from `content/proof.tex`,
line 338: $W_{i,j} = \mathbf{1}_{i \neq j}(\frac{1}{N-1} - \frac{1}{\tau}(D_{i,j} -
\frac{1}{N-1}\sum_{k \neq i} D_{i,k}))$. -/
noncomputable def reluRightStochMasked {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i ≠ j then
      ((N : ℝ) - 1)⁻¹ -
        τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k)
    else 0

@[simp]
theorem reluRightStochMasked_apply {N : ℕ} (τ : ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    reluRightStochMasked τ D i j =
      if i ≠ j then
        ((N : ℝ) - 1)⁻¹ -
          τ⁻¹ * (D i j - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase i, D i k)
      else 0 := by rfl

/-- Euclidean SimCLR graph-matching loss $\|G - \widehat{G}\|_F^2$ (`\label{eq:simCLR2}` first
branch). -/
noncomputable def simclrEuclidLoss {N : ℕ} (G Ghat : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ‖G - Ghat‖ ^ 2

theorem simclrEuclidLoss_def {N : ℕ} (G Ghat : Matrix (Fin N) (Fin N) ℝ) :
    simclrEuclidLoss G Ghat = ‖G - Ghat‖ ^ 2 := by rfl

/-- InfoNCE / cross-entropy graph-matching loss $-\sum_{i,j} G_{i,j} \log \widehat{G}_{i,j}$
(`\label{eq:simclr}` and `\label{eq:simCLR2}` second branch for row-normalized matrices). -/
noncomputable def simclrCrossEntropyLoss {N : ℕ} (G Ghat : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  -∑ i : Fin N, ∑ j : Fin N, G i j * Real.log (Ghat i j)

theorem simclrCrossEntropyLoss_def {N : ℕ} (G Ghat : Matrix (Fin N) (Fin N) ℝ) :
    simclrCrossEntropyLoss G Ghat = -∑ i : Fin N, ∑ j : Fin N, G i j * Real.log (Ghat i j) := by
  rfl

/-- Classical / generalized MDS outer-product objective $\|G - Z Z^T\|_F^2$
(`content/simclr.tex`, line 181). -/
noncomputable def mdsLoss {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ‖G - Z * Zᵀ‖ ^ 2

theorem mdsLoss_def {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    mdsLoss G Z = ‖G - Z * Zᵀ‖ ^ 2 := by rfl

/-- Input-space Kernel MDS / Kernel ISOMAP objective $\|G - \Phi W W^T \Phi^T\|_F^2$
(`content/simclr.tex`, line 192). -/
noncomputable def kernelMdsLoss {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) : ℝ :=
  ‖G - Φ * W * Wᵀ * Φᵀ‖ ^ 2

theorem kernelMdsLoss_def {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    kernelMdsLoss G Φ W = ‖G - Φ * W * Wᵀ * Φᵀ‖ ^ 2 := by rfl

/-! ### BarlowTwins, Canonical Correlation Analysis, and Downstream Linear Probe -/

/-- Column-cosine cross-correlation matrix
$C_{i,j} = \frac{\langle (Z_a)_{:,i}, (Z_b)_{:,j} \rangle}{\|(Z_a)_{:,i}\|_2
\|(Z_b)_{:,j}\|_2 + \epsilon}$ (`content/background.tex`, line 72). -/
noncomputable def crossCorrNormalized {N K : ℕ} (ε : ℝ)
    (Za Zb : Matrix (Fin N) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k1 k2 ↦
    (∑ n : Fin N, Za n k1 * Zb n k2) /
      (Real.sqrt (∑ n : Fin N, Za n k1 ^ 2) * Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2) + ε)

@[simp]
theorem crossCorrNormalized_apply {N K : ℕ} (ε : ℝ)
    (Za Zb : Matrix (Fin N) (Fin K) ℝ) (k1 k2 : Fin K) :
    crossCorrNormalized ε Za Zb k1 k2 =
      (∑ n : Fin N, Za n k1 * Zb n k2) /
        (Real.sqrt (∑ n : Fin N, Za n k1 ^ 2) * Real.sqrt (∑ n : Fin N, Zb n k2 ^ 2) + ε) := by
  rfl

/-- Normalized sample cross-covariance $\frac{1}{N} Z_a^T Z_b$ (which coincides with
`crossCorrNormalized 0 Za Zb` whenever $\frac{1}{N} Z_a^T Z_a = I_K$ and
$\frac{1}{N} Z_b^T Z_b = I_K$ with $N > 0$). -/
noncomputable def whitenedCrossCorr {N K : ℕ} (Za Zb : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (N : ℝ)⁻¹ • (Zaᵀ * Zb)

theorem whitenedCrossCorr_def {N K : ℕ} (Za Zb : Matrix (Fin N) (Fin K) ℝ) :
    whitenedCrossCorr Za Zb = (N : ℝ)⁻¹ • (Zaᵀ * Zb) := by rfl

/-- BarlowTwins objective $\mathcal{L}_{\mathrm{BT}}(C) = \sum_{k=1}^K (C_{k,k} - 1)^2 +
\alpha \sum_{k=1}^K \sum_{k' \neq k} C_{k,k'}^2$ (`\label{eq:BT}`). -/
def barlowTwinsLoss {K : ℕ} (α : ℝ) (C : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (∑ k : Fin K, (C k k - 1) ^ 2) + α * ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k, (C k k') ^ 2

theorem barlowTwinsLoss_def {K : ℕ} (α : ℝ) (C : Matrix (Fin K) (Fin K) ℝ) :
    barlowTwinsLoss α C =
      (∑ k : Fin K, (C k k - 1) ^ 2) +
        α * ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k, (C k k') ^ 2 := by rfl

/-- Whitening constraints $\frac{1}{N} W_a^T X_a^T X_a W_a = I_K$ and
$\frac{1}{N} W_b^T X_b^T X_b W_b = I_K$ of Canonical Correlation Analysis (`\label{eq:CCA}`). -/
def IsCCAWhitened {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) : Prop :=
  (N : ℝ)⁻¹ • (Waᵀ * (Xaᵀ * Xa) * Wa) = 1 ∧ (N : ℝ)⁻¹ • (Wbᵀ * (Xbᵀ * Xb) * Wb) = 1

@[simp]
theorem isCCAWhitened_iff {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) :
    IsCCAWhitened Xa Xb Wa Wb ↔
      (N : ℝ)⁻¹ • (Waᵀ * (Xaᵀ * Xa) * Wa) = 1 ∧ (N : ℝ)⁻¹ • (Wbᵀ * (Xbᵀ * Xb) * Wb) = 1 := by
  rfl

/-- Full CCA feasibility (`\label{eq:CCA}`): whitened projections with diagonal cross-covariance
$W_a^T X_a^T X_b W_b$. -/
def IsCCADiagFeasible {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) : Prop :=
  IsCCAWhitened Xa Xb Wa Wb ∧ Matrix.IsDiag (Waᵀ * (Xaᵀ * Xb) * Wb)

@[simp]
theorem isCCADiagFeasible_iff {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) :
    IsCCADiagFeasible Xa Xb Wa Wb ↔
      IsCCAWhitened Xa Xb Wa Wb ∧ Matrix.IsDiag (Waᵀ * (Xaᵀ * Xb) * Wb) := by rfl

/-- Normalized CCA correlation objective $\frac{1}{N} \mathrm{Tr}(W_a^T X_a^T X_b W_b)$
(equal to the ratio in `\label{eq:CCA}` on any `IsCCAWhitened` pair when $K > 0$). -/
noncomputable def ccaTraceObjective {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (Waᵀ * (Xaᵀ * Xb) * Wb).trace

theorem ccaTraceObjective_def {N Da Db K : ℕ} (Xa : Matrix (Fin N) (Fin Da) ℝ)
    (Xb : Matrix (Fin N) (Fin Db) ℝ) (Wa : Matrix (Fin Da) (Fin K) ℝ)
    (Wb : Matrix (Fin Db) (Fin K) ℝ) :
    ccaTraceObjective Xa Xb Wa Wb = (N : ℝ)⁻¹ * (Waᵀ * (Xaᵀ * Xb) * Wb).trace := by rfl

/-- Downstream linear-probe least-squares loss $\mathcal{L}(W) = \frac{1}{2} \|Y - Z W\|_F^2$
(`content/downstream.tex`, line 21). -/
noncomputable def linearProbeLoss {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ‖Y - Z * W‖ ^ 2

theorem linearProbeLoss_def {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) :
    linearProbeLoss Y Z W = (2 : ℝ)⁻¹ * ‖Y - Z * W‖ ^ 2 := by rfl

/-- Downstream affine-probe least-squares loss
$\mathcal{L}(W, b) = \frac{1}{2} \|Y - Z W - \mathbf{1} b^T\|_F^2$
(`content/downstream.tex`, line 8). -/
noncomputable def affineProbeLoss {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ‖Y - Z * W - rowConstMatrix N b‖ ^ 2

theorem affineProbeLoss_def {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ) :
    affineProbeLoss Y Z W b = (2 : ℝ)⁻¹ * ‖Y - Z * W - rowConstMatrix N b‖ ^ 2 := by rfl

end Papers.arxiv_2205_11508
