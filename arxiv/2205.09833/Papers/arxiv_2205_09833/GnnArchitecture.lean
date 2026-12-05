module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_09833.OptimizedSchwarz
public import Papers.arxiv_2205_09833.StochasticSpectralLoss

/-!
# MLORAS Graph Neural Network Architecture and End-to-End Preconditioner

Formalization of the genuine normalization layers, polynomial TAGConv graph filters, residual node
feature encoders, node convolution blocks, edge feature preprocessing, feature stacking, edge
convolution, interface masking, and the end-to-end MLORAS GNN preconditioner and stochastic
spectral loss convergence guarantee from Section 3.2 and Appendix C of Taghibakhshi et al.,
*Learning Interface Conditions in Domain Decomposition Solvers* (`arXiv:2205.09833v1`), under
standard Lean axioms.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2205_09833`:

- **Normalization layers**: `vecMean`, `vecMean_const`, `vecVar`, `vecVar_nonneg`, `vecVar_const`,
  `AffineNormWeights`, `evalLayerNorm`, `evalLayerNorm_const`, `evalInstanceNorm`,
  `evalInstanceNorm_const`.
- **TAGConv polynomial filters**: `tagConvFilter`, `tagConvFilter_zero_degree`,
  `tagConvSingleOutput`, `tagConvLayer`, `pow_mulVec_eq_iterate`,
  `tagConvFilter_mulVec_eq_sum_iterate`.
- **MLORAS GNN building blocks**: `gnnBoundaryNodeFeature`, `gnnReluVec`, `gnnAffine`,
  `ResNetBlock`, `evalResNetBlock`, `evalResNetBlock_nonneg`, `evalFeatureNetwork`,
  `evalFeatureNetwork_zero`, `evalFeatureNetwork_nonneg`, `NodeConvBlock`, `evalNodeConvBlock`,
  `evalNodeConvBlock_nonneg`, `EdgePreprocessNet`, `evalEdgePreprocess`, `gnnStackEdgeFeatures`,
  `gnnStackDim_mloras`, `EdgeConvNet`, `evalEdgeConv`, `gnnMaskInterfaceMatrix`,
  `isInterfaceBoundaryMatrix_gnnMaskInterfaceMatrix`.
- **End-to-end MLORAS GNN & Remark 2**: `evalPreprocessedAdj`, `MlorasGNN`,
  `evalMlorasRawEdgeWeights`, `evalMlorasInterfaceMatrix`,
  `isInterfaceBoundaryMatrix_evalMlorasInterfaceMatrix`, `mlorasPreconditioner`,
  `mlorasPreconditioner_eq_orasPreconditioner_zero_of_zero_head`,
  `mlorasPreconditioner_eq_rasPreconditioner_of_zero_head`, `mlorasErrorPropagation`,
  `exists_nat_measure_abs_realSpectralRadius_sub_mloras_loss_lt_gt`.

## Source correspondence

- `paper-oras-neurips.tex` (`arXiv:2205.09833v1`):
  - Section 3.2, Eq. (7) (, lines 332–339): `evalPreprocessedAdj`, `MlorasGNN`,
    `evalMlorasRawEdgeWeights`, `evalMlorasInterfaceMatrix`, `mlorasPreconditioner`,
    `mlorasErrorPropagation`.
  - Section 3.2, Remark 2 (, lines 389–393):
    `exists_nat_measure_abs_realSpectralRadius_sub_mloras_loss_lt_gt`.
  - Section 3.2, proof of Theorem 2 (, line 400): `tagConvFilter`,
    `tagConvSingleOutput`, `tagConvLayer`, `pow_mulVec_eq_iterate`,
    `tagConvFilter_mulVec_eq_sum_iterate`.
  - Appendix C (, lines 572–626) and Figures 10–13 (`GNN_Fig.pdf`,
    `Node_conv_block.pdf`, `Edge_feature_preprocessing.pdf`, `Feature_ResNet_Fig.pdf`,
    `Edge_Conv_Fig.pdf`): `AffineNormWeights`, `evalLayerNorm`, `evalInstanceNorm`,
    `gnnBoundaryNodeFeature`, `ResNetBlock`, `evalResNetBlock`, `evalFeatureNetwork`,
    `NodeConvBlock`, `evalNodeConvBlock`, `EdgePreprocessNet`, `evalEdgePreprocess`,
    `evalPreprocessedAdj`, `gnnStackEdgeFeatures`, `gnnStackDim_mloras`, `EdgeConvNet`,
    `evalEdgeConv`, `gnnMaskInterfaceMatrix`, `isInterfaceBoundaryMatrix_gnnMaskInterfaceMatrix`.
    Note: Figure 11 right (`Edge_feature_preprocessing.pdf`) prints `"InstanceNorm: 128"`
    immediately between the `64 : 32` and `32 : 1` linear layers; this is a diagram label typo
    for width `32`, which `EdgePreprocessNet.instNorm : AffineNormWeights 32` faithfully models.
    Figure 10 (`GNN_Fig.pdf`) and Sections 3.3 and 4.3 use 4 node convolution blocks, captured by
    `MlorasGNN numExtraBlocks numResBlocks J` with `numExtraBlocks = 3`, `numResBlocks = 8`, and
    `J = 2` (`1 + numExtraBlocks = 4` total blocks).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09833

open Matrix

/-! ### 1. Genuine Normalization Layers -/

section Normalization

/-- Arithmetic mean `(1 / d) ∑_{i=1}^d z_i` of a `d`-dimensional real feature vector. -/
noncomputable def vecMean {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, z i) / (d : ℝ)

/-- Definitional expansion of `vecMean`. -/
theorem vecMean_def {d : ℕ} (z : Fin d → ℝ) :
    vecMean z = (∑ i : Fin d, z i) / (d : ℝ) := by rfl

/-- The mean of a constant vector on a nonempty index set `Fin d` (`d ≠ 0`) equals the constant. -/
@[simp]
theorem vecMean_const {d : ℕ} (hd : d ≠ 0) (c : ℝ) :
    vecMean (fun _ : Fin d ↦ c) = c := by
  rw [vecMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hd)

/-- Empirical variance `(1 / d) ∑_{i=1}^d (z_i - vecMean z)^2` of a `d`-dimensional feature
vector. -/
noncomputable def vecVar {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (z i - vecMean z) ^ 2) / (d : ℝ)

/-- Definitional expansion of `vecVar`. -/
theorem vecVar_def {d : ℕ} (z : Fin d → ℝ) :
    vecVar z = (∑ i : Fin d, (z i - vecMean z) ^ 2) / (d : ℝ) := by rfl

/-- The empirical variance of any real feature vector is nonnegative. -/
theorem vecVar_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ vecVar z := by
  rw [vecVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg d)

/-- The empirical variance of a constant vector vanishes. -/
@[simp]
theorem vecVar_const {d : ℕ} (c : ℝ) :
    vecVar (fun _ : Fin d ↦ c) = 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [vecVar_def]
  · simp [vecVar_def, vecMean_const hd]

/-- Learnable affine rescaling parameters `(gamma, beta)` and numerical stability constant `eps`
for a `d`-channel normalization layer (LayerNorm or InstanceNorm). -/
structure AffineNormWeights (d : ℕ) where
  /-- Per-channel multiplicative scale vector `γ ∈ ℝ^d`. -/
  gamma : Fin d → ℝ
  /-- Per-channel additive shift vector `β ∈ ℝ^d`. -/
  beta : Fin d → ℝ
  /-- Numerical stability constant `ε` added under the square root. -/
  eps : ℝ

/-- Genuine LayerNorm evaluation on a single `d`-dimensional feature vector:
`y_i = γ_i · (z_i - μ(z)) / √(Var(z) + ε) + β_i`. -/
noncomputable def evalLayerNorm {d : ℕ} (w : AffineNormWeights d) (z : Fin d → ℝ) (i : Fin d) : ℝ :=
  w.gamma i * ((z i - vecMean z) / Real.sqrt (vecVar z + w.eps)) + w.beta i

/-- Definitional expansion of `evalLayerNorm`. -/
theorem evalLayerNorm_def {d : ℕ} (w : AffineNormWeights d) (z : Fin d → ℝ) (i : Fin d) :
    evalLayerNorm w z i =
      w.gamma i * ((z i - vecMean z) / Real.sqrt (vecVar z + w.eps)) + w.beta i := by rfl

/-- Evaluating LayerNorm on any constant feature vector yields its affine shift `w.beta`. -/
@[simp]
theorem evalLayerNorm_const {d : ℕ} (w : AffineNormWeights d) (c : ℝ) (i : Fin d) :
    evalLayerNorm w (fun _ ↦ c) i = w.beta i := by
  have hd : d ≠ 0 := (Fin.pos i).ne'
  simp [evalLayerNorm_def, vecMean_const hd]

/-- Genuine InstanceNorm evaluation across a finite graph index set `ι` (nodes or edges) with `d`
feature channels: for each channel `c`, normalizes `{X u c | u ∈ ι}` by its empirical mean and
variance across `ι` and applies the affine map `(w.gamma c, w.beta c)`. -/
noncomputable def evalInstanceNorm {ι : Type*} [Fintype ι] {d : ℕ} (w : AffineNormWeights d)
    (X : ι → Fin d → ℝ) (v : ι) (c : Fin d) : ℝ :=
  let μ := (∑ u : ι, X u c) / (Fintype.card ι : ℝ)
  let σsq := (∑ u : ι, (X u c - μ) ^ 2) / (Fintype.card ι : ℝ)
  w.gamma c * ((X v c - μ) / Real.sqrt (σsq + w.eps)) + w.beta c

/-- Definitional expansion of `evalInstanceNorm`. -/
theorem evalInstanceNorm_def {ι : Type*} [Fintype ι] {d : ℕ} (w : AffineNormWeights d)
    (X : ι → Fin d → ℝ) (v : ι) (c : Fin d) :
    evalInstanceNorm w X v c =
      let μ := (∑ u : ι, X u c) / (Fintype.card ι : ℝ)
      let σsq := (∑ u : ι, (X u c - μ) ^ 2) / (Fintype.card ι : ℝ)
      w.gamma c * ((X v c - μ) / Real.sqrt (σsq + w.eps)) + w.beta c := by rfl

/-- Evaluating InstanceNorm on features constant across all instances `u : ι` yields `w.beta`. -/
@[simp]
theorem evalInstanceNorm_const {ι : Type*} [Fintype ι] {d : ℕ} (w : AffineNormWeights d)
    (a : Fin d → ℝ) (v : ι) (c : Fin d) :
    evalInstanceNorm w (fun _ ↦ a) v c = w.beta c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨v⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : (∑ _u : ι, a c) / (Fintype.card ι : ℝ) = a c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  rw [evalInstanceNorm_def]
  dsimp only
  rw [hmean]
  simp

end Normalization

/-! ### 2. TAGConv Polynomial Graph Filters and Layers -/

section TAGConv

/-- Polynomial graph convolution filter `G_ℓ = ∑_{j=0}^J g_{ℓ, j} M^j` of degree `J` in the graph
adjacency matrix `M : Matrix V V ℝ`. -/
def tagConvFilter {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (J : ℕ)
    (g : Fin (J + 1) → ℝ) : Matrix V V ℝ :=
  ∑ j : Fin (J + 1), g j • M ^ (j : ℕ)

/-- Definitional expansion of `tagConvFilter`. -/
theorem tagConvFilter_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (J : ℕ)
    (g : Fin (J + 1) → ℝ) :
    tagConvFilter M J g = ∑ j : Fin (J + 1), g j • M ^ (j : ℕ) := by rfl

/-- A degree-0 TAGConv filter reduces to a scalar multiple `g 0 • 1` of the identity matrix. -/
@[simp, grind =]
theorem tagConvFilter_zero_degree {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (g : Fin 1 → ℝ) : tagConvFilter M 0 g = g 0 • (1 : Matrix V V ℝ) := by
  simp [tagConvFilter_def]

/-- Single-channel TAGConv output `y = ∑_{ℓ=1}^L G_ℓ x_ℓ + b 1_n` combining `L` input node-feature
channels `x : Fin L → V → ℝ` via degree-`J` polynomial filters `g : Fin L → Fin (J + 1) → ℝ` and
scalar bias `b : ℝ`. -/
def tagConvSingleOutput {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (L J : ℕ)
    (g : Fin L → Fin (J + 1) → ℝ) (b : ℝ) (x : Fin L → V → ℝ) : V → ℝ :=
  (∑ l : Fin L, (tagConvFilter M J (g l)) *ᵥ (x l)) + fun _ ↦ b

/-- Definitional expansion of `tagConvSingleOutput`. -/
theorem tagConvSingleOutput_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (L J : ℕ) (g : Fin L → Fin (J + 1) → ℝ) (b : ℝ) (x : Fin L → V → ℝ) :
    tagConvSingleOutput M L J g b x =
      (∑ l : Fin L, (tagConvFilter M J (g l)) *ᵥ (x l)) + fun _ ↦ b := by rfl

/-- Pointwise evaluation of `tagConvSingleOutput` at vertex `v : V`. -/
@[simp, grind =]
theorem tagConvSingleOutput_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (L J : ℕ) (g : Fin L → Fin (J + 1) → ℝ) (b : ℝ) (x : Fin L → V → ℝ) (v : V) :
    tagConvSingleOutput M L J g b x v =
      (∑ l : Fin L, ((tagConvFilter M J (g l)) *ᵥ (x l)) v) + b := by
  simp [tagConvSingleOutput_def, Finset.sum_apply]

/-- Multi-channel TAGConv layer mapping `Lin` input node-feature channels to `Lout` output
channels via a bank of polynomial graph filters `g` and per-channel biases `b`. -/
def tagConvLayer {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (Lin Lout J : ℕ)
    (g : Fin Lout → Fin Lin → Fin (J + 1) → ℝ) (b : Fin Lout → ℝ)
    (x : Fin Lin → V → ℝ) (k : Fin Lout) : V → ℝ :=
  tagConvSingleOutput M Lin J (g k) (b k) x

/-- Definitional expansion of `tagConvLayer`. -/
theorem tagConvLayer_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (Lin Lout J : ℕ) (g : Fin Lout → Fin Lin → Fin (J + 1) → ℝ) (b : Fin Lout → ℝ)
    (x : Fin Lin → V → ℝ) (k : Fin Lout) :
    tagConvLayer M Lin Lout J g b x k = tagConvSingleOutput M Lin J (g k) (b k) x := by rfl

/-- Pointwise evaluation of `tagConvLayer` at output channel `k` and vertex `v`. -/
@[simp, grind =]
theorem tagConvLayer_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (Lin Lout J : ℕ) (g : Fin Lout → Fin Lin → Fin (J + 1) → ℝ) (b : Fin Lout → ℝ)
    (x : Fin Lin → V → ℝ) (k : Fin Lout) (v : V) :
    tagConvLayer M Lin Lout J g b x k v =
      (∑ l : Fin Lin, ((tagConvFilter M J (g k l)) *ᵥ (x l)) v) + b k := by
  simp [tagConvLayer_def]

/-- Matrix-power action `(M ^ j) *ᵥ v` equals `j`-fold iterated matrix-vector multiplication
`(fun w ↦ M *ᵥ w)^[j] v`, avoiding explicit formation of dense powers `M ^ j`. -/
theorem pow_mulVec_eq_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (j : ℕ) (v : V → ℝ) :
    (M ^ j) *ᵥ v = (fun w : V → ℝ ↦ M *ᵥ w)^[j] v := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← mulVec_mulVec, ih, Function.iterate_succ_apply']

/-- The action of `tagConvFilter M J g` on a node-feature vector `v : V → ℝ` decomposes into
a linear combination of `j`-fold iterated matrix-vector products `(fun w ↦ M *ᵥ w)^[j] v`. -/
theorem tagConvFilter_mulVec_eq_sum_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (J : ℕ) (g : Fin (J + 1) → ℝ) (v : V → ℝ) :
    (tagConvFilter M J g) *ᵥ v =
      ∑ j : Fin (J + 1), g j • ((fun w : V → ℝ ↦ M *ᵥ w)^[(j : ℕ)] v) := by
  rw [tagConvFilter_def, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mulVec, pow_mulVec_eq_iterate]

end TAGConv

/-! ### 3. MLORAS GNN Building Blocks -/

section BuildingBlocks

/-- Binary subdomain-boundary node feature `D_{node}`: equals `1` if node `v` lies on a subdomain
boundary (`v ∈ boundaryNodes`) and `0` otherwise. -/
def gnnBoundaryNodeFeature {V : Type*} [DecidableEq V] (boundaryNodes : Finset V) (v : V) : ℝ :=
  if v ∈ boundaryNodes then 1 else 0

/-- Definitional expansion of `gnnBoundaryNodeFeature`. -/
theorem gnnBoundaryNodeFeature_def {V : Type*} [DecidableEq V] (boundaryNodes : Finset V)
    (v : V) :
    gnnBoundaryNodeFeature boundaryNodes v = if v ∈ boundaryNodes then 1 else 0 := by rfl

/-- `gnnBoundaryNodeFeature` evaluates to `1` on subdomain boundary nodes. -/
@[simp, grind =]
theorem gnnBoundaryNodeFeature_of_mem {V : Type*} [DecidableEq V] (boundaryNodes : Finset V)
    {v : V} (hv : v ∈ boundaryNodes) : gnnBoundaryNodeFeature boundaryNodes v = 1 := by
  simp [gnnBoundaryNodeFeature_def, hv]

/-- `gnnBoundaryNodeFeature` evaluates to `0` on non-boundary interior nodes. -/
@[simp, grind =]
theorem gnnBoundaryNodeFeature_of_notMem {V : Type*} [DecidableEq V] (boundaryNodes : Finset V)
    {v : V} (hv : v ∉ boundaryNodes) : gnnBoundaryNodeFeature boundaryNodes v = 0 := by
  simp [gnnBoundaryNodeFeature_def, hv]

/-- Every binary node feature `gnnBoundaryNodeFeature boundaryNodes v` takes value `0` or `1`. -/
theorem gnnBoundaryNodeFeature_eq_zero_or_one {V : Type*} [DecidableEq V]
    (boundaryNodes : Finset V) (v : V) :
    gnnBoundaryNodeFeature boundaryNodes v = 0 ∨ gnnBoundaryNodeFeature boundaryNodes v = 1 := by
  by_cases hv : v ∈ boundaryNodes <;> simp [hv]

/-- Componentwise ReLU activation `max(z_i, 0)` on a feature vector `z : Fin d → ℝ`. -/
def gnnReluVec {d : ℕ} (z : Fin d → ℝ) (i : Fin d) : ℝ := max (z i) 0

/-- Definitional expansion of `gnnReluVec`. -/
theorem gnnReluVec_def {d : ℕ} (z : Fin d → ℝ) :
    gnnReluVec z = fun i ↦ max (z i) 0 := by rfl

/-- Coordinate evaluation of `gnnReluVec`. -/
@[simp, grind =]
theorem gnnReluVec_apply {d : ℕ} (z : Fin d → ℝ) (i : Fin d) :
    gnnReluVec z i = max (z i) 0 := by rfl

/-- Componentwise nonnegativity of `gnnReluVec`. -/
theorem gnnReluVec_nonneg {d : ℕ} (z : Fin d → ℝ) (i : Fin d) :
    0 ≤ gnnReluVec z i := le_max_right (z i) 0

/-- Fully connected affine transformation `W *ᵥ z + b` mapping `ℝ^{dIn}` to `ℝ^{dOut}`. -/
def gnnAffine {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (z : Fin dIn → ℝ) : Fin dOut → ℝ :=
  W *ᵥ z + b

/-- Definitional expansion of `gnnAffine`. -/
theorem gnnAffine_def {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (z : Fin dIn → ℝ) : gnnAffine W b z = W *ᵥ z + b := by rfl

/-- Coordinate evaluation of `gnnAffine`. -/
@[simp, grind =]
theorem gnnAffine_apply {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (z : Fin dIn → ℝ) (i : Fin dOut) :
    gnnAffine W b z i = (W *ᵥ z) i + b i := by rfl

/-- A single residual block of width `d` in the GNN feature network: genuine LayerNorm weights
`norm` together with two `d × d` fully connected affine layers `(W₁, b₁)` and `(W₂, b₂)`. -/
structure ResNetBlock (d : ℕ) where
  /-- LayerNorm affine weights and stability constant of width `d`. -/
  norm : AffineNormWeights d
  /-- First fully connected weight matrix of size `d × d`. -/
  W₁ : Matrix (Fin d) (Fin d) ℝ
  /-- First fully connected bias vector of size `d`. -/
  b₁ : Fin d → ℝ
  /-- Second fully connected weight matrix of size `d × d`. -/
  W₂ : Matrix (Fin d) (Fin d) ℝ
  /-- Second fully connected bias vector of size `d`. -/
  b₂ : Fin d → ℝ

/-- Evaluation of a single residual feature-network block:
`LayerNorm → Affine(d → d) → ReLU → Affine(d → d) → (+ z) → ReLU`. -/
noncomputable def evalResNetBlock {d : ℕ} (blk : ResNetBlock d) (z : Fin d → ℝ) : Fin d → ℝ :=
  gnnReluVec
    (gnnAffine blk.W₂ blk.b₂ (gnnReluVec (gnnAffine blk.W₁ blk.b₁ (evalLayerNorm blk.norm z))) + z)

/-- Definitional expansion of `evalResNetBlock`. -/
theorem evalResNetBlock_def {d : ℕ} (blk : ResNetBlock d) (z : Fin d → ℝ) :
    evalResNetBlock blk z =
      gnnReluVec
        (gnnAffine blk.W₂ blk.b₂
          (gnnReluVec (gnnAffine blk.W₁ blk.b₁ (evalLayerNorm blk.norm z))) + z) := by rfl

/-- Every coordinate output by `evalResNetBlock` is nonnegative. -/
theorem evalResNetBlock_nonneg {d : ℕ} (blk : ResNetBlock d) (z : Fin d → ℝ) (i : Fin d) :
    0 ≤ evalResNetBlock blk z i :=
  gnnReluVec_nonneg _ i

/-- Sequential evaluation of a stack of `B` residual blocks in the feature network
(8 blocks of width `d = 128` in the MLORAS architecture). -/
noncomputable def evalFeatureNetwork {d B : ℕ} (blocks : Fin B → ResNetBlock d)
    (z : Fin d → ℝ) : Fin d → ℝ :=
  (List.ofFn blocks).foldl (fun acc blk ↦ evalResNetBlock blk acc) z

/-- Definitional expansion of `evalFeatureNetwork`. -/
theorem evalFeatureNetwork_def {d B : ℕ} (blocks : Fin B → ResNetBlock d) (z : Fin d → ℝ) :
    evalFeatureNetwork blocks z =
      (List.ofFn blocks).foldl (fun acc blk ↦ evalResNetBlock blk acc) z := by rfl

/-- Evaluating a 0-block feature network is the identity on `z`. -/
@[simp, grind =]
theorem evalFeatureNetwork_zero {d : ℕ} (blocks : Fin 0 → ResNetBlock d) (z : Fin d → ℝ) :
    evalFeatureNetwork blocks z = z := by rfl

private theorem foldl_evalResNetBlock_nonneg {d : ℕ} :
    ∀ (l : List (ResNetBlock d)), l ≠ [] →
      ∀ (z : Fin d → ℝ) (i : Fin d),
        0 ≤ l.foldl (fun acc blk ↦ evalResNetBlock blk acc) z i
  | [], h, _, _ => (h rfl).elim
  | [blk], _, z, i => by
      simpa using evalResNetBlock_nonneg blk z i
  | blk₁ :: blk₂ :: rest, _, z, i => by
      simpa using foldl_evalResNetBlock_nonneg (blk₂ :: rest) (List.cons_ne_nil _ _)
        (evalResNetBlock blk₁ z) i

/-- Every coordinate output by a nonempty stack (`0 < B`) of residual blocks is nonnegative. -/
theorem evalFeatureNetwork_nonneg {d B : ℕ} (hB : 0 < B) (blocks : Fin B → ResNetBlock d)
    (z : Fin d → ℝ) (i : Fin d) :
    0 ≤ evalFeatureNetwork blocks z i := by
  rw [evalFeatureNetwork_def]
  refine foldl_evalResNetBlock_nonneg (List.ofFn blocks) ?_ z i
  intro hnil
  have hlen := congrArg List.length hnil
  rw [List.length_ofFn, List.length_nil] at hlen
  exact hB.ne' hlen

/-- A node convolution block mapping `dIn` to `dOut` node feature channels:
`TAGConv(dIn → dOut, degree J) → ReLU → InstanceNorm(dOut) → FeatureNetwork(B blocks)`. -/
structure NodeConvBlock (dIn dOut J B : ℕ) where
  /-- Bank of degree-`J` TAGConv polynomial filter coefficients (`dOut × dIn × (J + 1)`). -/
  filterCoeff : Fin dOut → Fin dIn → Fin (J + 1) → ℝ
  /-- Per-output-channel TAGConv biases (`dOut`). -/
  bias : Fin dOut → ℝ
  /-- Instance normalization weights of width `dOut` applied across graph nodes. -/
  instNorm : AffineNormWeights dOut
  /-- Stack of `B` residual feature-network blocks of width `dOut`. -/
  featureBlocks : Fin B → ResNetBlock dOut

/-- Evaluation of a node convolution block on graph adjacency matrix `M` and node feature matrix
`H : V → Fin dIn → ℝ`: applies `tagConvLayer`, pointwise ReLU, graph-wide `evalInstanceNorm`, and
finally the per-node `evalFeatureNetwork`. -/
noncomputable def evalNodeConvBlock {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut J B : ℕ} (blk : NodeConvBlock dIn dOut J B) (M : Matrix V V ℝ)
    (H : V → Fin dIn → ℝ) : V → Fin dOut → ℝ :=
  let conv : Fin dOut → V → ℝ :=
    tagConvLayer M dIn dOut J blk.filterCoeff blk.bias (fun l v ↦ H v l)
  let activated : V → Fin dOut → ℝ := fun v ↦ gnnReluVec (fun k ↦ conv k v)
  let normed : V → Fin dOut → ℝ := evalInstanceNorm blk.instNorm activated
  fun v ↦ evalFeatureNetwork blk.featureBlocks (normed v)

/-- Definitional expansion of `evalNodeConvBlock`. -/
theorem evalNodeConvBlock_def {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut J B : ℕ} (blk : NodeConvBlock dIn dOut J B) (M : Matrix V V ℝ)
    (H : V → Fin dIn → ℝ) :
    evalNodeConvBlock blk M H =
      let conv : Fin dOut → V → ℝ :=
        tagConvLayer M dIn dOut J blk.filterCoeff blk.bias (fun l v ↦ H v l)
      let activated : V → Fin dOut → ℝ := fun v ↦ gnnReluVec (fun k ↦ conv k v)
      let normed : V → Fin dOut → ℝ := evalInstanceNorm blk.instNorm activated
      fun v ↦ evalFeatureNetwork blk.featureBlocks (normed v) := by rfl

/-- When a node convolution block has at least one residual feature block (`0 < B`), every output
node feature coordinate is nonnegative. -/
theorem evalNodeConvBlock_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut J B : ℕ} (hB : 0 < B) (blk : NodeConvBlock dIn dOut J B) (M : Matrix V V ℝ)
    (H : V → Fin dIn → ℝ) (v : V) (c : Fin dOut) :
    0 ≤ evalNodeConvBlock blk M H v c := by
  rw [evalNodeConvBlock_def]
  exact evalFeatureNetwork_nonneg hB blk.featureBlocks _ c

/-- Edge feature preprocessing network: four fully connected affine layers
`2 → 32 → 64 → 32 → 1` with ReLU activations and genuine width-32 instance normalization across
all edges before the final `32 → 1` projection. -/
structure EdgePreprocessNet where
  /-- First affine layer weights (`2 → 32`). -/
  W₁ : Matrix (Fin 32) (Fin 2) ℝ
  /-- First affine layer bias (`32`). -/
  b₁ : Fin 32 → ℝ
  /-- Second affine layer weights (`32 → 64`). -/
  W₂ : Matrix (Fin 64) (Fin 32) ℝ
  /-- Second affine layer bias (`64`). -/
  b₂ : Fin 64 → ℝ
  /-- Third affine layer weights (`64 → 32`). -/
  W₃ : Matrix (Fin 32) (Fin 64) ℝ
  /-- Third affine layer bias (`32`). -/
  b₃ : Fin 32 → ℝ
  /-- Instance normalization weights of width `32` applied across the edge set. -/
  instNorm : AffineNormWeights 32
  /-- Final affine layer weights (`32 → 1`). -/
  W₄ : Matrix (Fin 1) (Fin 32) ℝ
  /-- Final affine layer bias (`1`). -/
  b₄ : Fin 1 → ℝ

/-- Evaluation of the edge feature preprocessing network across an edge index set `ι`:
applies `Affine(2 → 32) → ReLU → Affine(32 → 64) → ReLU → Affine(64 → 32) → ReLU` per edge,
then genuine `evalInstanceNorm` across all edges `ι`, then `Affine(32 → 1)`. -/
noncomputable def evalEdgePreprocess {ι : Type*} [Fintype ι] (net : EdgePreprocessNet)
    (E : ι → Fin 2 → ℝ) : ι → Fin 1 → ℝ :=
  let h₃ : ι → Fin 32 → ℝ := fun e ↦
    let h₁ := gnnReluVec (gnnAffine net.W₁ net.b₁ (E e))
    let h₂ := gnnReluVec (gnnAffine net.W₂ net.b₂ h₁)
    gnnReluVec (gnnAffine net.W₃ net.b₃ h₂)
  let hNorm : ι → Fin 32 → ℝ := evalInstanceNorm net.instNorm h₃
  fun e ↦ gnnAffine net.W₄ net.b₄ (hNorm e)

/-- Definitional expansion of `evalEdgePreprocess`. -/
theorem evalEdgePreprocess_def {ι : Type*} [Fintype ι] (net : EdgePreprocessNet)
    (E : ι → Fin 2 → ℝ) :
    evalEdgePreprocess net E =
      let h₃ : ι → Fin 32 → ℝ := fun e ↦
        let h₁ := gnnReluVec (gnnAffine net.W₁ net.b₁ (E e))
        let h₂ := gnnReluVec (gnnAffine net.W₂ net.b₂ h₁)
        gnnReluVec (gnnAffine net.W₃ net.b₃ h₂)
      let hNorm : ι → Fin 32 → ℝ := evalInstanceNorm net.instNorm h₃
      fun e ↦ gnnAffine net.W₄ net.b₄ (hNorm e) := by rfl

/-- Stack block concatenating the endpoint node feature vectors `Eu, Ev : Fin dNode → ℝ` and the
edge feature vector `Euv : Fin dEdge → ℝ` into a combined vector of dimension
`dNode + dNode + dEdge` on edge `(u, v)`. -/
def gnnStackEdgeFeatures {dNode dEdge : ℕ} (Eu Ev : Fin dNode → ℝ)
    (Euv : Fin dEdge → ℝ) : Fin (dNode + dNode + dEdge) → ℝ :=
  Fin.append (Fin.append Eu Ev) Euv

/-- Definitional expansion of `gnnStackEdgeFeatures`. -/
theorem gnnStackEdgeFeatures_def {dNode dEdge : ℕ} (Eu Ev : Fin dNode → ℝ)
    (Euv : Fin dEdge → ℝ) :
    gnnStackEdgeFeatures Eu Ev Euv = Fin.append (Fin.append Eu Ev) Euv := by rfl

/-- Lookup of the first endpoint's node feature `Eu i` inside `gnnStackEdgeFeatures`. -/
@[simp, grind =]
theorem gnnStackEdgeFeatures_first {dNode dEdge : ℕ} (Eu Ev : Fin dNode → ℝ)
    (Euv : Fin dEdge → ℝ) (i : Fin dNode) :
    gnnStackEdgeFeatures Eu Ev Euv (Fin.castAdd dEdge (Fin.castAdd dNode i)) = Eu i := by
  simp [gnnStackEdgeFeatures_def]

/-- Lookup of the second endpoint's node feature `Ev i` inside `gnnStackEdgeFeatures`. -/
@[simp, grind =]
theorem gnnStackEdgeFeatures_second {dNode dEdge : ℕ} (Eu Ev : Fin dNode → ℝ)
    (Euv : Fin dEdge → ℝ) (i : Fin dNode) :
    gnnStackEdgeFeatures Eu Ev Euv (Fin.castAdd dEdge (i.addNat dNode)) = Ev i := by
  rw [gnnStackEdgeFeatures_def, Fin.append_left, ← Fin.natAdd_eq_addNat, Fin.append_right]

/-- Lookup of the edge feature `Euv k` inside `gnnStackEdgeFeatures`. -/
@[simp, grind =]
theorem gnnStackEdgeFeatures_edge {dNode dEdge : ℕ} (Eu Ev : Fin dNode → ℝ)
    (Euv : Fin dEdge → ℝ) (k : Fin dEdge) :
    gnnStackEdgeFeatures Eu Ev Euv (Fin.natAdd (dNode + dNode) k) = Euv k := by
  simp [gnnStackEdgeFeatures_def]

/-- Stacking two 128-dimensional node embeddings and one 1-dimensional preprocessed edge feature
produces the 257-dimensional input to the MLORAS edge convolution block. -/
theorem gnnStackDim_mloras : 128 + 128 + 1 = 257 := rfl

/-- Edge convolution block: six fully connected affine layers
`257 → 128 → 64 → 64 → 32 → 32 → 1` with ReLU activations and genuine layer normalizations of
widths `128` and `64`. -/
structure EdgeConvNet where
  /-- First affine layer weights (`257 → 128`). -/
  W₁ : Matrix (Fin 128) (Fin 257) ℝ
  /-- First affine layer bias (`128`). -/
  b₁ : Fin 128 → ℝ
  /-- LayerNorm weights of width `128`. -/
  norm128 : AffineNormWeights 128
  /-- Second affine layer weights (`128 → 64`). -/
  W₂ : Matrix (Fin 64) (Fin 128) ℝ
  /-- Second affine layer bias (`64`). -/
  b₂ : Fin 64 → ℝ
  /-- Third affine layer weights (`64 → 64`). -/
  W₃ : Matrix (Fin 64) (Fin 64) ℝ
  /-- Third affine layer bias (`64`). -/
  b₃ : Fin 64 → ℝ
  /-- LayerNorm weights of width `64`. -/
  norm64 : AffineNormWeights 64
  /-- Fourth affine layer weights (`64 → 32`). -/
  W₄ : Matrix (Fin 32) (Fin 64) ℝ
  /-- Fourth affine layer bias (`32`). -/
  b₄ : Fin 32 → ℝ
  /-- Fifth affine layer weights (`32 → 32`). -/
  W₅ : Matrix (Fin 32) (Fin 32) ℝ
  /-- Fifth affine layer bias (`32`). -/
  b₅ : Fin 32 → ℝ
  /-- Final affine layer weights (`32 → 1`). -/
  W₆ : Matrix (Fin 1) (Fin 32) ℝ
  /-- Final affine layer bias (`1`). -/
  b₆ : Fin 1 → ℝ

/-- Evaluation of the edge convolution block mapping a 257-dimensional stacked node-and-edge
feature vector to a scalar edge weight in `Fin 1 → ℝ`:
`257 → 128 → ReLU → LayerNorm(128) → 64 → ReLU → 64 → ReLU → LayerNorm(64) → 32 → ReLU → 32 →
ReLU → 1`. -/
noncomputable def evalEdgeConv (net : EdgeConvNet) (z : Fin 257 → ℝ) : Fin 1 → ℝ :=
  let h₁ := evalLayerNorm net.norm128 (gnnReluVec (gnnAffine net.W₁ net.b₁ z))
  let h₂ := gnnReluVec (gnnAffine net.W₂ net.b₂ h₁)
  let h₃ := evalLayerNorm net.norm64 (gnnReluVec (gnnAffine net.W₃ net.b₃ h₂))
  let h₄ := gnnReluVec (gnnAffine net.W₄ net.b₄ h₃)
  let h₅ := gnnReluVec (gnnAffine net.W₅ net.b₅ h₄)
  gnnAffine net.W₆ net.b₆ h₅

/-- Definitional expansion of `evalEdgeConv`. -/
theorem evalEdgeConv_def (net : EdgeConvNet) (z : Fin 257 → ℝ) :
    evalEdgeConv net z =
      let h₁ := evalLayerNorm net.norm128 (gnnReluVec (gnnAffine net.W₁ net.b₁ z))
      let h₂ := gnnReluVec (gnnAffine net.W₂ net.b₂ h₁)
      let h₃ := evalLayerNorm net.norm64 (gnnReluVec (gnnAffine net.W₃ net.b₃ h₂))
      let h₄ := gnnReluVec (gnnAffine net.W₄ net.b₄ h₃)
      let h₅ := gnnReluVec (gnnAffine net.W₅ net.b₅ h₄)
      gnnAffine net.W₆ net.b₆ h₅ := by rfl

/-- When the final linear head `(W₆, b₆)` of `EdgeConvNet` vanishes, `evalEdgeConv` outputs `0`. -/
theorem evalEdgeConv_eq_zero_of_zero_head {net : EdgeConvNet}
    (hW : net.W₆ = 0) (hb : net.b₆ = 0) (z : Fin 257 → ℝ) :
    evalEdgeConv net z = 0 := by
  ext i
  simp [evalEdgeConv_def, hW, hb]

/-- Boundary masking block producing the learned subdomain interface matrix
`L_i^(θ) : Matrix U U ℝ` from raw GNN edge predictions `rawEdgeWeight : U → U → ℝ` by multiplying
non-boundary or non-adjacent edge values by zero. -/
noncomputable def gnnMaskInterfaceMatrix {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (globalBoundary U : Finset D) (rawEdgeWeight : U → U → ℝ) :
    Matrix U U ℝ :=
  Matrix.of fun u v ↦
    if u ∈ subdomainBoundaryNodes A globalBoundary U ∧
        v ∈ subdomainBoundaryNodes A globalBoundary U ∧
        (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0) then
      rawEdgeWeight u v
    else 0

/-- Definitional expansion of `gnnMaskInterfaceMatrix`. -/
theorem gnnMaskInterfaceMatrix_def {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (globalBoundary U : Finset D) (rawEdgeWeight : U → U → ℝ) :
    gnnMaskInterfaceMatrix A globalBoundary U rawEdgeWeight =
      Matrix.of fun u v ↦
        if u ∈ subdomainBoundaryNodes A globalBoundary U ∧
            v ∈ subdomainBoundaryNodes A globalBoundary U ∧
            (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0) then
          rawEdgeWeight u v
        else 0 := by rfl

/-- Entry formula for `gnnMaskInterfaceMatrix`. -/
@[simp, grind =]
theorem gnnMaskInterfaceMatrix_apply {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (globalBoundary U : Finset D) (rawEdgeWeight : U → U → ℝ) (u v : U) :
    gnnMaskInterfaceMatrix A globalBoundary U rawEdgeWeight u v =
      if u ∈ subdomainBoundaryNodes A globalBoundary U ∧
          v ∈ subdomainBoundaryNodes A globalBoundary U ∧
          (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0) then
        rawEdgeWeight u v
      else 0 := by rfl

/-- Masking zero edge weights produces the zero interface matrix. -/
@[simp, grind =]
theorem gnnMaskInterfaceMatrix_zero {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (globalBoundary U : Finset D) :
    gnnMaskInterfaceMatrix A globalBoundary U (fun _ _ ↦ 0) = 0 := by
  ext u v
  simp [gnnMaskInterfaceMatrix_apply]

/-- For any raw GNN edge predictions `rawEdgeWeight : U → U → ℝ`, the masked output
`gnnMaskInterfaceMatrix A globalBoundary U rawEdgeWeight` satisfies the interface boundary
sparsity constraint `IsInterfaceBoundaryMatrix A globalBoundary U`. -/
theorem isInterfaceBoundaryMatrix_gnnMaskInterfaceMatrix {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (globalBoundary U : Finset D) (rawEdgeWeight : U → U → ℝ) :
    IsInterfaceBoundaryMatrix A globalBoundary U
      (gnnMaskInterfaceMatrix A globalBoundary U rawEdgeWeight) := by
  rw [isInterfaceBoundaryMatrix_iff]
  intro u v huv
  rw [gnnMaskInterfaceMatrix_apply] at huv
  split_ifs at huv with h
  · exact h
  · exact (huv rfl).elim

end BuildingBlocks

/-! ### 4. End-to-End MLORAS GNN, Preconditioner, and Loss Convergence -/

section EndToEndMLORAS

/-- Sparse weighted adjacency matrix `M_E : Matrix D D ℝ` assembled from preprocessed scalar edge
features `E_prep : edgeSet → Fin 1 → ℝ` on the graph edge set `edgeSet : Finset (D × D)`, placing
`E_prep ⟨(u, v), h⟩ 0` on edges `(u, v) ∈ edgeSet` and `0` on non-edges. This couples the edge
feature preprocessing branch into every TAGConv node convolution block as depicted in Figure 10
(`GNN_Fig.pdf`) and Appendix C. -/
def evalPreprocessedAdj {D : Type*} [DecidableEq D] (edgeSet : Finset (D × D))
    (E_prep : edgeSet → Fin 1 → ℝ) : Matrix D D ℝ :=
  Matrix.of fun u v ↦ if h : (u, v) ∈ edgeSet then E_prep ⟨(u, v), h⟩ 0 else 0

/-- Definitional expansion of `evalPreprocessedAdj`. -/
theorem evalPreprocessedAdj_def {D : Type*} [DecidableEq D] (edgeSet : Finset (D × D))
    (E_prep : edgeSet → Fin 1 → ℝ) :
    evalPreprocessedAdj edgeSet E_prep =
      Matrix.of fun u v ↦ if h : (u, v) ∈ edgeSet then E_prep ⟨(u, v), h⟩ 0 else 0 := by rfl

/-- Entry formula for `evalPreprocessedAdj`. -/
@[simp, grind =]
theorem evalPreprocessedAdj_apply {D : Type*} [DecidableEq D] (edgeSet : Finset (D × D))
    (E_prep : edgeSet → Fin 1 → ℝ) (u v : D) :
    evalPreprocessedAdj edgeSet E_prep u v =
      if h : (u, v) ∈ edgeSet then E_prep ⟨(u, v), h⟩ 0 else 0 := by rfl

/-- Non-edges `(u, v) ∉ edgeSet` have zero weight in `evalPreprocessedAdj`. -/
theorem evalPreprocessedAdj_eq_zero_of_notMem {D : Type*} [DecidableEq D]
    (edgeSet : Finset (D × D)) (E_prep : edgeSet → Fin 1 → ℝ) {u v : D}
    (h : (u, v) ∉ edgeSet) :
    evalPreprocessedAdj edgeSet E_prep u v = 0 := by
  simp [h]

/-- Complete MLORAS Graph Neural Network parameter structure consisting of an edge feature
preprocessing network, an initial `1 → 128` node convolution block, `numExtraBlocks` subsequent
`128 → 128` node convolution blocks (each using degree-`J` TAGConv filters and `numResBlocks`
residual feature-network blocks), and an edge convolution head. Taking `numExtraBlocks = 3`,
`numResBlocks = 8`, `J = 2` gives the paper's 4-block MLORAS configuration (Figure 10 and
Sections 3.3 and 4.3). -/
structure MlorasGNN (numExtraBlocks numResBlocks J : ℕ) where
  /-- Edge feature preprocessing network (`2 → 32 → 64 → 32 → 1`). -/
  edgePreprocess : EdgePreprocessNet
  /-- First node convolution block mapping scalar binary boundary indicators to width `128`. -/
  firstConv : NodeConvBlock 1 128 J numResBlocks
  /-- Subsequent `128 → 128` node convolution blocks (`1 + numExtraBlocks` total). -/
  hiddenConvs : Fin numExtraBlocks → NodeConvBlock 128 128 J numResBlocks
  /-- Edge convolution head mapping 257-dimensional stacked features to scalar edge weights. -/
  edgeConv : EdgeConvNet

/-- Forward pass of `MlorasGNN` producing raw scalar edge weights on a graph with sparse edge set
`edgeSet : Finset (D × D)`: preprocesses edge features `edgeFeat : edgeSet → Fin 2 → ℝ` strictly
over `edgeSet` via `evalEdgePreprocess` (so InstanceNorm normalizes over actual graph edges),
assembles the sparse weighted adjacency matrix `M_E := evalPreprocessedAdj edgeSet E_prep` feeding
into `firstConv` and `hiddenConvs`, initializes scalar node features from `gnnBoundaryNodeFeature`,
stacks endpoint node embeddings with `E_prep ⟨(u, v), h⟩` into `ℝ^257`, and evaluates
`evalEdgeConv` on edges `(u, v) ∈ edgeSet` (returning `0` for non-edges). -/
noncomputable def evalMlorasRawEdgeWeights {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (edgeSet : Finset (D × D)) (boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (u v : D) : ℝ :=
  if h : (u, v) ∈ edgeSet then
    let E_prep : edgeSet → Fin 1 → ℝ := evalEdgePreprocess gnn.edgePreprocess edgeFeat
    let M_E : Matrix D D ℝ := evalPreprocessedAdj edgeSet E_prep
    let H₀ : D → Fin 1 → ℝ := fun w _ ↦ gnnBoundaryNodeFeature boundaryNodes w
    let H₁ : D → Fin 128 → ℝ := evalNodeConvBlock gnn.firstConv M_E H₀
    let H_final : D → Fin 128 → ℝ :=
      (List.ofFn gnn.hiddenConvs).foldl (fun acc blk ↦ evalNodeConvBlock blk M_E acc) H₁
    evalEdgeConv gnn.edgeConv
      (gnnStackEdgeFeatures (H_final u) (H_final v) (E_prep ⟨(u, v), h⟩)) 0
  else 0

/-- Definitional expansion of `evalMlorasRawEdgeWeights`. -/
theorem evalMlorasRawEdgeWeights_def {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (edgeSet : Finset (D × D)) (boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (u v : D) :
    evalMlorasRawEdgeWeights gnn edgeSet boundaryNodes edgeFeat u v =
      if h : (u, v) ∈ edgeSet then
        let E_prep : edgeSet → Fin 1 → ℝ := evalEdgePreprocess gnn.edgePreprocess edgeFeat
        let M_E : Matrix D D ℝ := evalPreprocessedAdj edgeSet E_prep
        let H₀ : D → Fin 1 → ℝ := fun w _ ↦ gnnBoundaryNodeFeature boundaryNodes w
        let H₁ : D → Fin 128 → ℝ := evalNodeConvBlock gnn.firstConv M_E H₀
        let H_final : D → Fin 128 → ℝ :=
          (List.ofFn gnn.hiddenConvs).foldl (fun acc blk ↦ evalNodeConvBlock blk M_E acc) H₁
        evalEdgeConv gnn.edgeConv
          (gnnStackEdgeFeatures (H_final u) (H_final v) (E_prep ⟨(u, v), h⟩)) 0
      else 0 := by rfl

/-- End-to-end learned subdomain interface matrix `L_i^(θ) : Matrix U U ℝ` produced by masking the
raw `MlorasGNN` edge predictions on sparse edge set `edgeSet` to adjacent subdomain-boundary pairs
of `U`. -/
noncomputable def evalMlorasInterfaceMatrix {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (U : Finset D) : Matrix U U ℝ :=
  gnnMaskInterfaceMatrix A globalBoundary U
    (fun u v ↦ evalMlorasRawEdgeWeights gnn edgeSet boundaryNodes edgeFeat u.1 v.1)

/-- Definitional expansion of `evalMlorasInterfaceMatrix`. -/
theorem evalMlorasInterfaceMatrix_def {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (U : Finset D) :
    evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat U =
      gnnMaskInterfaceMatrix A globalBoundary U
        (fun u v ↦ evalMlorasRawEdgeWeights gnn edgeSet boundaryNodes edgeFeat u.1 v.1) := by rfl

/-- The learned interface matrix output by the end-to-end `MlorasGNN` always satisfies the
subdomain interface boundary sparsity constraint `IsInterfaceBoundaryMatrix A globalBoundary U`. -/
theorem isInterfaceBoundaryMatrix_evalMlorasInterfaceMatrix
    {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (U : Finset D) :
    IsInterfaceBoundaryMatrix A globalBoundary U
      (evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat U) :=
  isInterfaceBoundaryMatrix_gnnMaskInterfaceMatrix A globalBoundary U _

/-- When the final edge-convolution head `(W₆, b₆)` vanishes, `evalMlorasInterfaceMatrix` produces
the zero interface matrix. -/
theorem evalMlorasInterfaceMatrix_eq_zero_of_zero_head
    {D : Type*} [Fintype D] [DecidableEq D]
    {numExtraBlocks numResBlocks J : ℕ}
    {gnn : MlorasGNN numExtraBlocks numResBlocks J}
    (hW : gnn.edgeConv.W₆ = 0) (hb : gnn.edgeConv.b₆ = 0)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (U : Finset D) :
    evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat U = 0 := by
  rw [evalMlorasInterfaceMatrix_def]
  have hraw :
      (fun u v : U ↦ evalMlorasRawEdgeWeights gnn edgeSet boundaryNodes edgeFeat u.1 v.1) =
        fun _ _ ↦ 0 := by
    funext u v
    rw [evalMlorasRawEdgeWeights_def]
    split_ifs with h
    · exact congrFun (evalEdgeConv_eq_zero_of_zero_head hW hb _) 0
    · rfl
  rw [hraw, gnnMaskInterfaceMatrix_zero]

/-- The Machine Learning Optimized Restricted Additive Schwarz (MLORAS) preconditioner
`M_{ORAS}^(θ)` assembled from subdomain operators `Ai` (such as Neumann subdomain discretizations
or Galerkin projections `subdomainGalerkinMatrix A (U i)`) and the end-to-end `MlorasGNN` interface
matrices `L_i^(θ)`. -/
noncomputable def mlorasPreconditioner {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ) : Matrix D D ℝ :=
  orasPreconditioner D0 U Ai
    (fun i ↦ evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat (U i))

/-- Definitional expansion of `mlorasPreconditioner`. -/
theorem mlorasPreconditioner_def {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ) :
    mlorasPreconditioner gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai =
      orasPreconditioner D0 U Ai
        (fun i ↦
          evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat (U i)) := by
  rfl

/-- When the final edge-convolution head vanishes (`W₆ = 0`, `b₆ = 0`), `mlorasPreconditioner`
reduces to `orasPreconditioner` with zero interface matrices. -/
theorem mlorasPreconditioner_eq_orasPreconditioner_zero_of_zero_head
    {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    {gnn : MlorasGNN numExtraBlocks numResBlocks J}
    (hW : gnn.edgeConv.W₆ = 0) (hb : gnn.edgeConv.b₆ = 0)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ) :
    mlorasPreconditioner gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai =
      orasPreconditioner D0 U Ai (fun _ ↦ 0) := by
  rw [mlorasPreconditioner_def]
  have hzero :
      (fun i : S ↦
        evalMlorasInterfaceMatrix gnn A edgeSet globalBoundary boundaryNodes edgeFeat (U i)) =
        fun _ ↦ 0 := by
    funext i
    exact evalMlorasInterfaceMatrix_eq_zero_of_zero_head hW hb A edgeSet globalBoundary
      boundaryNodes edgeFeat _
  rw [hzero]

/-- When the final edge-convolution head vanishes (`W₆ = 0`, `b₆ = 0`), the end-to-end
`mlorasPreconditioner` with Galerkin subdomain matrices on `δ`-overlap subdomains recovers the
conventional RAS preconditioner `rasPreconditioner A D0 δ`. -/
theorem mlorasPreconditioner_eq_rasPreconditioner_of_zero_head
    {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    {gnn : MlorasGNN numExtraBlocks numResBlocks J}
    (hW : gnn.edgeConv.W₆ = 0) (hb : gnn.edgeConv.b₆ = 0)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 : S → Finset D) (δ : ℕ) :
    mlorasPreconditioner gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0
        (fun i ↦ overlapSubdomain A (D0 i) δ)
        (fun i ↦ subdomainGalerkinMatrix A (overlapSubdomain A (D0 i) δ)) =
      rasPreconditioner A D0 δ := by
  rw [mlorasPreconditioner_eq_orasPreconditioner_zero_of_zero_head hW hb,
    orasPreconditioner_zero_interface]

/-- The learned MLORAS stationary error-propagation operator
`T^(θ) = I - M_{ORAS}^(θ) A` induced by an end-to-end `MlorasGNN`. -/
noncomputable def mlorasErrorPropagation {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ) : Matrix D D ℝ :=
  orasErrorPropagation A
    (mlorasPreconditioner gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai)

/-- Definitional expansion of `mlorasErrorPropagation`. -/
theorem mlorasErrorPropagation_def {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ) :
    mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai =
      orasErrorPropagation A
        (mlorasPreconditioner gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai) := by
  rfl

/-- **Convergence guarantee for the end-to-end MLORAS stochastic spectral loss.**
For any nonzero learned MLORAS error-propagation matrix
`T^(θ) = mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai`,
any accuracy `ε > 0`, and any failure probability `δ ∈ (0, 1)`, there exist a sample threshold
`M_samp` and iteration count `K > 0` such that for every sample size `m > M_samp`, drawing `m`
independent uniform samples on the unit Euclidean sphere satisfies
`P(|ρ(T^(θ)) - (ℒ^(θ))^(1/K)| < ε) > 1 - δ`, where `ρ(T^(θ)) = realSpectralRadius T^(θ)`. -/
theorem exists_nat_measure_abs_realSpectralRadius_sub_mloras_loss_lt_gt
    {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {numExtraBlocks numResBlocks J : ℕ}
    (gnn : MlorasGNN numExtraBlocks numResBlocks J)
    (A : Matrix D D ℝ) (edgeSet : Finset (D × D)) (globalBoundary boundaryNodes : Finset D)
    (edgeFeat : edgeSet → Fin 2 → ℝ) (D0 U : S → Finset D)
    (Ai : ∀ i : S, Matrix (U i) (U i) ℝ)
    (hT : mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai ≠ 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ M_samp K : ℕ, 0 < K ∧ ∀ m : ℕ, M_samp < m →
      1 - δ < (MeasureTheory.Measure.pi (fun _ : Fin m ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ D))).real
        {x : Fin m → Metric.sphere (0 : EuclideanSpace ℝ D) 1 |
          |realSpectralRadius
              (mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai) -
            (stochasticMaxLoss
              (mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai)
              K x) ^ (1 / (K : ℝ))| < ε} :=
  exists_nat_measure_abs_realSpectralRadius_sub_stochasticMaxLoss_rpow_lt_gt
    (mlorasErrorPropagation gnn A edgeSet globalBoundary boundaryNodes edgeFeat D0 U Ai)
    hT hε hδ₀ hδ₁

end EndToEndMLORAS

end Papers.arxiv_2205_09833
