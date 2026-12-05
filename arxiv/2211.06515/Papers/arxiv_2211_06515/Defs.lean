module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ponce, Ruipeng Li, Christina Mao,
   Panayot Vassilevski, "Multilevel-in-Layer Training for Deep Neural Network Regression",
   arXiv:2211.06515 (v1), https://arxiv.org/abs/2211.06515. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Core Definitions for Multilevel-in-Layer FAS Neural Network Training

Foundational definitions, parameter spaces, objective functionals, and transfer operators for the
two-level and multilevel Full Approximation Scheme (FAS) applied to optimization and feedforward
deep neural network (DNN) regression, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.06515».tauCorrection`: the exact FAS $\tau$-correction
  $\nabla g_c(\Pi x) - R \nabla g(x)$ between fine and coarse optimization functionals.
- `Papers.«arxiv-2211.06515».coarseFASObj`: the $\tau$-corrected coarse auxiliary functional
  $\widehat{g}_c(x_c) = g_c(x_c) - \langle x_c, \tau \rangle$.
- `Papers.«arxiv-2211.06515».fasUpdate`: the coarse-to-fine FAS parameter update
  $x_{\mathrm{new}} = x + P(x_c - \Pi x)$.
- `Papers.«arxiv-2211.06515».galerkinCoarseObj`: the exact Galerkin coarse functional
  $g_c(x_c) = g(P x_c)$.
- `Papers.«arxiv-2211.06515».LayerDims`, `Papers.«arxiv-2211.06515».DNNParams`: layer-width
  architecture and $\ell^2$-Hilbert space of unrolled layerwise weight matrices and bias vectors,
  with interoperability bridges to `NeuralNetwork.AffineLayer` and `NeuralNetwork.ANNChain`.
- `Papers.«arxiv-2211.06515».evalDNN`, `Papers.«arxiv-2211.06515».dnnObj`,
  `Papers.«arxiv-2211.06515».dnnMSEObj`, `Papers.«arxiv-2211.06515».dnnBatchObj`: feedforward DNN
  forward-pass recurrence and full-dataset, mean-squared, and minibatch training objectives.
- `Papers.«arxiv-2211.06515».LayerTransferOps`, `Papers.«arxiv-2211.06515».fineToCoarseMap`,
  `Papers.«arxiv-2211.06515».prolongationMap`, `Papers.«arxiv-2211.06515».restrictionMap`:
  layerwise coarsening/prolongation matrices $(\pi_k, P_k)$ and induced parameter-space continuous
  linear transfer operators $\Pi$, $P$, and $R = P^T$ (alongside `paperRawRestrictionMap` capturing
  the unshifted bias index in Equation (16) for discrepancy analysis).
- `Papers.«arxiv-2211.06515».stochasticTau`: minibatch stochastic $\tau$-correction estimator.

## Source correspondence

- `arXiv:2211.06515v1`, Section 3 (`fas.tex`, Equations `fine level problem`,
  `eq:tau_corrected_aux`, `TL FAS correction`, `coarse level projection`, `exact choice`).
- `arXiv:2211.06515v1`, Section 4 (`fas.tex`, Equations `unrolled`, `DNN recurrence`, `eq:nn_obj`,
  `mean squared  loss functional`, `batch functional`).
- `arXiv:2211.06515v1`, Section 5 (`fas.tex`, Equations `layer projection property`,
  `coarse DNN recurrence`, `eq:coarse_nn_obj`, `fine-to-coarse transfer mapping`,
  `interpolation mapping`, `restriction mapping`, `tau`).
- `arXiv:2211.06515v1`, Section 6 (`fas.tex`, Equation `momentum correction` and Section 6.1.4
  stability damping).
-/

public section

namespace Papers.arxiv_2211_06515

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Abstract Two-Level FAS Optimization Operators -/

section AbstractFASGradient

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]

/-- Exact FAS $\tau$-correction $\nabla g_c(\Pi x) - R(\nabla g(x))$ at a fine iterate $x$. -/
noncomputable def tauCorrection (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ)
    (x : E) : E_c :=
  gradient g_c (PiOp x) - ROp (gradient g x)

/-- Unapplied definitional form of `tauCorrection`. -/
theorem tauCorrection_def (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ) :
    tauCorrection PiOp ROp g g_c = fun x ↦ gradient g_c (PiOp x) - ROp (gradient g x) := by
  rfl

@[simp, grind =]
theorem tauCorrection_apply (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ) (x : E) :
    tauCorrection PiOp ROp g g_c x = gradient g_c (PiOp x) - ROp (gradient g x) := by
  rfl

end AbstractFASGradient

section AbstractFASInner

variable {E_c : Type*} [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]

/-- Auxiliary $\tau$-corrected coarse objective
$\widehat{g}_c(x_c) = g_c(x_c) - \langle x_c, \tau \rangle$ for a vector $\tau \in E_c$. -/
noncomputable def auxCoarseObj (g_c : E_c → ℝ) (τ : E_c) (x_c : E_c) : ℝ :=
  g_c x_c - ⟪x_c, τ⟫_ℝ

/-- Unapplied definitional form of `auxCoarseObj`. -/
theorem auxCoarseObj_def (g_c : E_c → ℝ) (τ : E_c) :
    auxCoarseObj g_c τ = fun x_c ↦ g_c x_c - ⟪x_c, τ⟫_ℝ := by
  rfl

@[simp, grind =]
theorem auxCoarseObj_apply (g_c : E_c → ℝ) (τ x_c : E_c) :
    auxCoarseObj g_c τ x_c = g_c x_c - ⟪x_c, τ⟫_ℝ := by
  rfl

/-- Damped coarse FAS objective
$\widehat{g}_{c,\gamma}(x_c) = g_c(x_c) - \gamma \langle x_c, \tau \rangle$ used for stability
control with $\gamma \in [0, 1]$. -/
noncomputable def dampedCoarseObj (g_c : E_c → ℝ) (γ : ℝ) (τ x_c : E_c) : ℝ :=
  g_c x_c - γ * ⟪x_c, τ⟫_ℝ

/-- Unapplied definitional form of `dampedCoarseObj`. -/
theorem dampedCoarseObj_def (g_c : E_c → ℝ) (γ : ℝ) (τ : E_c) :
    dampedCoarseObj g_c γ τ = fun x_c ↦ g_c x_c - γ * ⟪x_c, τ⟫_ℝ := by
  rfl

@[simp, grind =]
theorem dampedCoarseObj_apply (g_c : E_c → ℝ) (γ : ℝ) (τ x_c : E_c) :
    dampedCoarseObj g_c γ τ x_c = g_c x_c - γ * ⟪x_c, τ⟫_ℝ := by
  rfl

end AbstractFASInner

section AbstractFASCoarseObj

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]

/-- Exact two-level FAS coarse objective
$\widehat{g}_c(x_c) = g_c(x_c) - \langle x_c, \nabla g_c(\Pi x) - R \nabla g(x) \rangle$. -/
noncomputable def coarseFASObj (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ)
    (x : E) (x_c : E_c) : ℝ :=
  auxCoarseObj g_c (tauCorrection PiOp ROp g g_c x) x_c

/-- Unapplied definitional form of `coarseFASObj`. -/
theorem coarseFASObj_def (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ) (x : E) :
    coarseFASObj PiOp ROp g g_c x =
      fun x_c ↦ g_c x_c - ⟪x_c, gradient g_c (PiOp x) - ROp (gradient g x)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem coarseFASObj_apply (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) (g_c : E_c → ℝ)
    (x : E) (x_c : E_c) :
    coarseFASObj PiOp ROp g g_c x x_c =
      g_c x_c - ⟪x_c, gradient g_c (PiOp x) - ROp (gradient g x)⟫_ℝ := by
  rfl

end AbstractFASCoarseObj

section AbstractFASLinear

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]

/-- Coarse-to-fine FAS correction update $x_{\mathrm{new}} = x + P(x_c - \Pi x)$. -/
def fasUpdate (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (x : E) (x_c : E_c) : E :=
  x + POp (x_c - PiOp x)

/-- Unapplied definitional form of `fasUpdate`. -/
theorem fasUpdate_def (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (x : E) :
    fasUpdate PiOp POp x = fun x_c ↦ x + POp (x_c - PiOp x) := by
  rfl

@[simp, grind =]
theorem fasUpdate_apply (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (x : E) (x_c : E_c) :
    fasUpdate PiOp POp x x_c = x + POp (x_c - PiOp x) := by
  rfl

/-- Scaled coarse-to-fine FAS correction $x + \alpha P(x_c - \Pi x)$ used for parameter and
momentum stability damping with $\alpha \in (0, 1]$. -/
def dampedFASUpdate (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (α : ℝ) (x : E) (x_c : E_c) : E :=
  x + α • POp (x_c - PiOp x)

/-- Unapplied definitional form of `dampedFASUpdate`. -/
theorem dampedFASUpdate_def (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (α : ℝ) (x : E) :
    dampedFASUpdate PiOp POp α x = fun x_c ↦ x + α • POp (x_c - PiOp x) := by
  rfl

@[simp, grind =]
theorem dampedFASUpdate_apply (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (α : ℝ)
    (x : E) (x_c : E_c) :
    dampedFASUpdate PiOp POp α x x_c = x + α • POp (x_c - PiOp x) := by
  rfl

/-- Exact Galerkin coarse objective $g_c(x_c) = g(P x_c)$ induced by prolongation $P$. -/
def galerkinCoarseObj (POp : E_c →L[ℝ] E) (g : E → ℝ) (x_c : E_c) : ℝ :=
  g (POp x_c)

/-- Unapplied definitional form of `galerkinCoarseObj`. -/
theorem galerkinCoarseObj_def (POp : E_c →L[ℝ] E) (g : E → ℝ) :
    galerkinCoarseObj POp g = fun x_c ↦ g (POp x_c) := by
  rfl

@[simp, grind =]
theorem galerkinCoarseObj_apply (POp : E_c →L[ℝ] E) (g : E → ℝ) (x_c : E_c) :
    galerkinCoarseObj POp g x_c = g (POp x_c) := by
  rfl

/-- Coarse-space approximation operator $Q = P \circ \Pi : E \to E$. -/
def coarseProjector (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) : E →L[ℝ] E :=
  POp.comp PiOp

/-- Unapplied definitional form of `coarseProjector`. -/
theorem coarseProjector_def (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) :
    coarseProjector PiOp POp = POp.comp PiOp := by
  rfl

@[simp, grind =]
theorem coarseProjector_apply (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (x : E) :
    coarseProjector PiOp POp x = POp (PiOp x) := by
  rfl

end AbstractFASLinear

/-! ### 2. Feedforward Deep Neural Network Architecture and Unrolled Parameter Space -/

section DNNArchitecture

/-- Layer-width specification for a feedforward DNN with `n_L + 1` affine transitions
$\{W_k, b_k\}_{k=0}^{n_L}$ mapping layer $k$ of width `width k` to layer $k + 1$ of width
`width (k + 1)` (with input width `width 0` and output width `width (n_L + 1)`). -/
@[ext]
structure LayerDims (n_L : ℕ) where
  /-- Neuron count at layer index $k \in \{0, \dots, n_L + 1\}$. -/
  width : Fin (n_L + 2) → ℕ

/-- Input dimension $d_{\mathrm{in}} = n_0$ of a `LayerDims` architecture. -/
abbrev LayerDims.inDim {n_L : ℕ} (d : LayerDims n_L) : ℕ :=
  d.width 0

/-- Output dimension $d_{\mathrm{out}} = n_{n_L + 1}$ of a `LayerDims` architecture. -/
abbrev LayerDims.outDim {n_L : ℕ} (d : LayerDims n_L) : ℕ :=
  d.width (Fin.last (n_L + 1))

/-- Input width of affine transition $k \in \{0, \dots, n_L\}$. -/
abbrev LayerDims.layerIn {n_L : ℕ} (d : LayerDims n_L) (k : Fin (n_L + 1)) : ℕ :=
  d.width k.castSucc

/-- Output width of affine transition $k \in \{0, \dots, n_L\}$. -/
abbrev LayerDims.layerOut {n_L : ℕ} (d : LayerDims n_L) (k : Fin (n_L + 1)) : ℕ :=
  d.width k.succ

/-- Total number of learnable scalar parameters $\sum_{k=0}^{n_L} (n_{k+1} n_k + n_{k+1})$. -/
def LayerDims.paramCount {n_L : ℕ} (d : LayerDims n_L) : ℕ :=
  ∑ k : Fin (n_L + 1), (d.layerOut k * d.layerIn k + d.layerOut k)

theorem LayerDims.paramCount_def {n_L : ℕ} (d : LayerDims n_L) :
    d.paramCount = ∑ k : Fin (n_L + 1), (d.layerOut k * d.layerIn k + d.layerOut k) := by
  rfl

/-- Entrywise $\ell^2$ (Frobenius) Hilbert space of $m \times n$ real weight matrices, represented
canonically as `EuclideanSpace ℝ (Fin m × Fin n)` so all normed and inner-product instances resolve
globally without non-canonical instance diamonds. -/
abbrev WeightMatrixSpace (m n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m × Fin n)

/-- Hilbert space of layerwise weight matrices $(W_k)_{k=0}^{n_L}$ equipped with the Frobenius
inner product. -/
abbrev WeightSpace {n_L : ℕ} (d : LayerDims n_L) : Type :=
  PiLp 2 fun k : Fin (n_L + 1) ↦ WeightMatrixSpace (d.layerOut k) (d.layerIn k)

/-- Hilbert space of layerwise bias vectors $(b_k)_{k=0}^{n_L}$ equipped with the $\ell^2$ inner
product. -/
abbrev BiasSpace {n_L : ℕ} (d : LayerDims n_L) : Type :=
  PiLp 2 fun k : Fin (n_L + 1) ↦ EuclideanSpace ℝ (Fin (d.layerOut k))

/-- Complete real inner product space of unrolled DNN parameters $x = [(W_k), (b_k)]$. -/
abbrev DNNParams {n_L : ℕ} (d : LayerDims n_L) : Type :=
  WithLp 2 (WeightSpace d × BiasSpace d)

/-- Construct an unrolled parameter vector $[(W_k), (b_k)] \in \mathrm{DNNParams}(d)$ from
layerwise weight matrices and bias vectors. -/
def mkDNNParams {n_L : ℕ} {d : LayerDims n_L}
    (W : ∀ k : Fin (n_L + 1), Matrix (Fin (d.layerOut k)) (Fin (d.layerIn k)) ℝ)
    (b : ∀ k : Fin (n_L + 1), Fin (d.layerOut k) → ℝ) : DNNParams d :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun p ↦ W k p.1 p.2,
      WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (b k))

/-- Extract the $k$-th weight matrix $W_k \in \mathbb{R}^{n_{k+1} \times n_k}$ from $x$. -/
def weightAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d) (k : Fin (n_L + 1)) :
    Matrix (Fin (d.layerOut k)) (Fin (d.layerIn k)) ℝ :=
  Matrix.of fun r s ↦ WithLp.ofLp ((WithLp.ofLp (WithLp.ofLp x).1) k) (r, s)

/-- Extract the $k$-th bias vector $b_k \in \mathbb{R}^{n_{k+1}}$ from $x$. -/
def biasAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d) (k : Fin (n_L + 1)) :
    Fin (d.layerOut k) → ℝ :=
  WithLp.ofLp ((WithLp.ofLp (WithLp.ofLp x).2) k)

@[simp, grind =]
theorem weightAt_mkDNNParams {n_L : ℕ} {d : LayerDims n_L}
    (W : ∀ k : Fin (n_L + 1), Matrix (Fin (d.layerOut k)) (Fin (d.layerIn k)) ℝ)
    (b : ∀ k : Fin (n_L + 1), Fin (d.layerOut k) → ℝ) (k : Fin (n_L + 1)) :
    weightAt (mkDNNParams W b) k = W k := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_mkDNNParams {n_L : ℕ} {d : LayerDims n_L}
    (W : ∀ k : Fin (n_L + 1), Matrix (Fin (d.layerOut k)) (Fin (d.layerIn k)) ℝ)
    (b : ∀ k : Fin (n_L + 1), Fin (d.layerOut k) → ℝ) (k : Fin (n_L + 1)) :
    biasAt (mkDNNParams W b) k = b k := by
  rfl

@[simp, grind =]
theorem mkDNNParams_weightAt_biasAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d) :
    mkDNNParams (weightAt x) (biasAt x) = x := by
  rfl

@[ext]
theorem DNNParams.ext {n_L : ℕ} {d : LayerDims n_L} {x y : DNNParams d}
    (hW : ∀ k, weightAt x k = weightAt y k) (hb : ∀ k, biasAt x k = biasAt y k) :
    x = y := by
  rw [← mkDNNParams_weightAt_biasAt x, ← mkDNNParams_weightAt_biasAt y]
  have hW' : weightAt x = weightAt y := funext hW
  have hb' : biasAt x = biasAt y := funext hb
  rw [hW', hb']

@[simp, grind =]
theorem weightAt_zero {n_L : ℕ} {d : LayerDims n_L} (k : Fin (n_L + 1)) :
    weightAt (0 : DNNParams d) k = 0 := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_zero {n_L : ℕ} {d : LayerDims n_L} (k : Fin (n_L + 1)) :
    biasAt (0 : DNNParams d) k = 0 := by
  rfl

@[simp, grind =]
theorem weightAt_add {n_L : ℕ} {d : LayerDims n_L} (x y : DNNParams d) (k : Fin (n_L + 1)) :
    weightAt (x + y) k = weightAt x k + weightAt y k := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_add {n_L : ℕ} {d : LayerDims n_L} (x y : DNNParams d) (k : Fin (n_L + 1)) :
    biasAt (x + y) k = biasAt x k + biasAt y k := by
  rfl

@[simp, grind =]
theorem weightAt_sub {n_L : ℕ} {d : LayerDims n_L} (x y : DNNParams d) (k : Fin (n_L + 1)) :
    weightAt (x - y) k = weightAt x k - weightAt y k := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_sub {n_L : ℕ} {d : LayerDims n_L} (x y : DNNParams d) (k : Fin (n_L + 1)) :
    biasAt (x - y) k = biasAt x k - biasAt y k := by
  rfl

@[simp, grind =]
theorem weightAt_smul {n_L : ℕ} {d : LayerDims n_L} (c : ℝ) (x : DNNParams d)
    (k : Fin (n_L + 1)) :
    weightAt (c • x) k = c • weightAt x k := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_smul {n_L : ℕ} {d : LayerDims n_L} (c : ℝ) (x : DNNParams d)
    (k : Fin (n_L + 1)) :
    biasAt (c • x) k = c • biasAt x k := by
  rfl

/-- Explicit coordinate expansion of the Euclidean inner product on unrolled DNN parameters:
$\langle x, y \rangle = \sum_k \sum_{r,s} (W_k)_{r,s} (W'_k)_{r,s} +
\sum_k \sum_i b_{k,i} b'_{k,i}$. -/
theorem inner_dnnParams_eq_sum {n_L : ℕ} {d : LayerDims n_L} (x y : DNNParams d) :
    ⟪x, y⟫_ℝ =
      (∑ k : Fin (n_L + 1),
        ∑ r : Fin (d.layerOut k), ∑ s : Fin (d.layerIn k),
          weightAt x k r s * weightAt y k r s) +
      (∑ k : Fin (n_L + 1),
        ∑ i : Fin (d.layerOut k), biasAt x k i * biasAt y k i) := by
  change ⟪(WithLp.ofLp x).1, (WithLp.ofLp y).1⟫_ℝ +
      ⟪(WithLp.ofLp x).2, (WithLp.ofLp y).2⟫_ℝ = _
  congr 1
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (∑ p : Fin (d.layerOut k) × Fin (d.layerIn k),
        weightAt x k p.1 p.2 * weightAt y k p.1 p.2) = _
    exact Fintype.sum_prod_type _
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl

/-- View the $k$-th layer of `DNNParams` as a canonical `NeuralNetwork.AffineLayer`. -/
def affineLayerAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d) (k : Fin (n_L + 1)) :
    NeuralNetwork.AffineLayer (d.layerIn k) (d.layerOut k) where
  weight := weightAt x k
  bias := biasAt x k

@[simp, grind =]
theorem weight_affineLayerAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d)
    (k : Fin (n_L + 1)) :
    (affineLayerAt x k).weight = weightAt x k := by
  rfl

@[simp, grind =]
theorem bias_affineLayerAt {n_L : ℕ} {d : LayerDims n_L} (x : DNNParams d)
    (k : Fin (n_L + 1)) :
    (affineLayerAt x k).bias = biasAt x k := by
  rfl

/-- State vector $y_k \in \mathbb{R}^{n_k}$ at layer $k \in \{0, \dots, n_L + 1\}$ computed by the
feedforward recurrence $y_0 = y^{\mathrm{in}}$,
$y_{k+1} = \varphi(W_k y_k + b_k)$ for $0 \le k \le n_L$. -/
def dnnLayerState {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in : Fin d.inDim → ℝ) : (k : Fin (n_L + 2)) → (Fin (d.width k) → ℝ) :=
  Fin.induction y_in fun k y_k ↦
    NeuralNetwork.multidimAct φ ((affineLayerAt x k).eval y_k)

@[simp, grind =]
theorem dnnLayerState_zero {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in : Fin d.inDim → ℝ) :
    dnnLayerState φ x y_in 0 = y_in :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem dnnLayerState_succ {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in : Fin d.inDim → ℝ) (k : Fin (n_L + 1)) :
    dnnLayerState φ x y_in k.succ =
      NeuralNetwork.multidimAct φ
        (weightAt x k *ᵥ dnnLayerState φ x y_in k.castSucc + biasAt x k) := by
  change NeuralNetwork.multidimAct φ ((affineLayerAt x k).eval (dnnLayerState φ x y_in k.castSucc))
    = _
  rw [NeuralNetwork.AffineLayer.eval_def, weight_affineLayerAt, bias_affineLayerAt]

/-- Forward evaluation $\mathrm{DNN}(x; y^{\mathrm{in}}) = y_{n_L + 1}$ of the feedforward DNN
with activation $\varphi$ applied after every layer $0 \le k \le n_L$ (Equation (6)). -/
def evalDNN {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in : Fin d.inDim → ℝ) : Fin d.outDim → ℝ :=
  dnnLayerState φ x y_in (Fin.last (n_L + 1))

/-- Unapplied definitional form of `evalDNN`. -/
theorem evalDNN_def {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d) :
    evalDNN φ x = fun y_in ↦ dnnLayerState φ x y_in (Fin.last (n_L + 1)) := by
  rfl

@[simp, grind =]
theorem evalDNN_apply {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in : Fin d.inDim → ℝ) :
    evalDNN φ x y_in = dnnLayerState φ x y_in (Fin.last (n_L + 1)) := by
  rfl

/-- Convert `DNNParams` into a canonical `NeuralNetwork.ANNChain`, whose `realize φ` computes the
hidden-layer recurrence up to the final pre-activation $W_{n_L} y_{n_L} + b_{n_L}$, so that
`evalDNN φ x y_in = multidimAct φ ((toANNChain x).realize φ y_in)`. -/
def toANNChain : {n_L : ℕ} → {d : LayerDims n_L} → DNNParams d →
    NeuralNetwork.ANNChain d.inDim d.outDim
  | 0, _, x => NeuralNetwork.ANNChain.single (affineLayerAt x 0)
  | n_L + 1, d, x =>
      let dTail : LayerDims n_L := ⟨fun j ↦ d.width j.succ⟩
      let xTail : DNNParams dTail :=
        mkDNNParams (fun j ↦ weightAt x j.succ) (fun j ↦ biasAt x j.succ)
      NeuralNetwork.ANNChain.cons (affineLayerAt x 0) (toANNChain xTail)

/-- Equivalence between `evalDNN` (which applies $\varphi$ on the output layer per Equation (6))
and `NeuralNetwork.ANNChain.realize` followed by `NeuralNetwork.multidimAct φ`. -/
theorem evalDNN_eq_multidimAct_realize_toANNChain :
    ∀ {n_L : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ),
      evalDNN φ x y_in = NeuralNetwork.multidimAct φ ((toANNChain x).realize φ y_in)
  | 0, d, φ, x, y_in => by
      change dnnLayerState φ x y_in (0 : Fin 1).succ =
        NeuralNetwork.multidimAct φ
          ((NeuralNetwork.ANNChain.single (affineLayerAt x 0)).realize φ
            (y_in : Fin (d.layerIn 0) → ℝ))
      rw [dnnLayerState_succ, NeuralNetwork.ANNChain.realize_single,
        NeuralNetwork.AffineLayer.eval_def, weight_affineLayerAt, bias_affineLayerAt]
      have h0 : dnnLayerState φ x y_in (Fin.castSucc (0 : Fin 1)) = y_in :=
        dnnLayerState_zero φ x y_in
      rw [h0]
  | n_L + 1, d, φ, x, y_in => by
      let dTail : LayerDims n_L := ⟨fun j ↦ d.width j.succ⟩
      let xTail : DNNParams dTail :=
        mkDNNParams (fun j ↦ weightAt x j.succ) (fun j ↦ biasAt x j.succ)
      let y1 : Fin dTail.inDim → ℝ :=
        NeuralNetwork.multidimAct φ ((affineLayerAt x 0).eval y_in)
      have hrec := evalDNN_eq_multidimAct_realize_toANNChain φ xTail y1
      have hcons :
          (toANNChain x).realize φ y_in = (toANNChain xTail).realize φ y1 :=
        NeuralNetwork.ANNChain.realize_cons (affineLayerAt x 0) (toANNChain xTail) φ
          (y_in : Fin (d.layerIn 0) → ℝ)
      rw [hcons, ← hrec, evalDNN_apply, evalDNN_apply]
      have hstate : ∀ j : Fin (n_L + 2),
          dnnLayerState φ x y_in j.succ = dnnLayerState φ xTail y1 j := by
        refine Fin.induction ?_ ?_
        · rw [dnnLayerState_succ, dnnLayerState_zero]
          have h0 : dnnLayerState φ x y_in (Fin.castSucc (0 : Fin (n_L + 2))) = y_in :=
            dnnLayerState_zero φ x y_in
          have heval : (affineLayerAt x 0).eval (y_in : Fin (d.layerIn 0) → ℝ) =
              weightAt x 0 *ᵥ (y_in : Fin (d.layerIn 0) → ℝ) + biasAt x 0 :=
            NeuralNetwork.AffineLayer.eval_def (affineLayerAt x 0) y_in
          change NeuralNetwork.multidimAct φ
              (weightAt x 0 *ᵥ dnnLayerState φ x y_in (Fin.castSucc 0) + biasAt x 0) =
            NeuralNetwork.multidimAct φ ((affineLayerAt x 0).eval (y_in : Fin (d.layerIn 0) → ℝ))
          rw [h0, heval]
        · intro k ih
          rw [dnnLayerState_succ, dnnLayerState_succ]
          have ih' : dnnLayerState φ x y_in k.succ.castSucc =
              dnnLayerState φ xTail y1 k.castSucc := ih
          rw [ih']
          rfl
      exact hstate (Fin.last (n_L + 1))

/-- Full-dataset DNN training objective
$g(x) = \sum_{s=1}^N L_s(\mathrm{DNN}(x; y_s^{\mathrm{in}}))$ (Equation (7)). -/
def dnnObj {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (x : DNNParams d) : ℝ :=
  ∑ s : Fin N, L s (evalDNN φ x (y_in s))

theorem dnnObj_def {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ) :
    dnnObj φ y_in L = fun x ↦ ∑ s : Fin N, L s (evalDNN φ x (y_in s)) := by
  rfl

@[simp, grind =]
theorem dnnObj_apply {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ) (x : DNNParams d) :
    dnnObj φ y_in L x = ∑ s : Fin N, L s (evalDNN φ x (y_in s)) := by
  rfl

/-- Mean-squared error (MSE) DNN training objective
$g(x) = \frac{1}{N} \sum_{s=1}^N \| y_s^{\mathrm{out}} - \mathrm{DNN}(x; y_s^{\mathrm{in}}) \|_2^2$
(Equation (8)). -/
noncomputable def dnnMSEObj {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim))
    (x : DNNParams d) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, ‖y_out s - WithLp.toLp 2 (evalDNN φ x (y_in s))‖ ^ 2

theorem dnnMSEObj_def {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim)) :
    dnnMSEObj φ y_in y_out =
      fun x ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, ‖y_out s - WithLp.toLp 2 (evalDNN φ x (y_in s))‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem dnnMSEObj_apply {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim))
    (x : DNNParams d) :
    dnnMSEObj φ y_in y_out x =
      (N : ℝ)⁻¹ * ∑ s : Fin N, ‖y_out s - WithLp.toLp 2 (evalDNN φ x (y_in s))‖ ^ 2 := by
  rfl

/-- Averaged minibatch objective
$g_{\mathbf{s}}(x) = \frac{1}{m} \sum_{j=1}^m L_{s_j}(\mathrm{DNN}(x; y_{s_j}^{\mathrm{in}}))$
(Equation (9)). -/
noncomputable def dnnBatchObj {n_L N m : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (batch : Fin m → Fin N) (x : DNNParams d) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, L (batch j) (evalDNN φ x (y_in (batch j)))

theorem dnnBatchObj_def {n_L N m : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (batch : Fin m → Fin N) :
    dnnBatchObj φ y_in L batch =
      fun x ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, L (batch j) (evalDNN φ x (y_in (batch j))) := by
  rfl

@[simp, grind =]
theorem dnnBatchObj_apply {n_L N m : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (batch : Fin m → Fin N) (x : DNNParams d) :
    dnnBatchObj φ y_in L batch x =
      (m : ℝ)⁻¹ * ∑ j : Fin m, L (batch j) (evalDNN φ x (y_in (batch j))) := by
  rfl

/-- Unnormalized minibatch sum objective
$\sum_{j=1}^m L_{s_j}(\mathrm{DNN}(x; y_{s_j}^{\mathrm{in}}))$ appearing in the stochastic
$\tau$-correction formula (Equation (19)). -/
def dnnBatchSumObj {n_L N m : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (batch : Fin m → Fin N) (x : DNNParams d) : ℝ :=
  ∑ j : Fin m, L (batch j) (evalDNN φ x (y_in (batch j)))

@[simp, grind =]
theorem dnnBatchSumObj_apply {n_L N m : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (batch : Fin m → Fin N) (x : DNNParams d) :
    dnnBatchSumObj φ y_in L batch x =
      ∑ j : Fin m, L (batch j) (evalDNN φ x (y_in (batch j))) := by
  rfl

end DNNArchitecture

/-! ### 3. Layerwise Transfer Operators ($\Pi$, $P$, $R$) and Stochastic $\tau$-Correction -/

section TransferOperators

/-- Layerwise fine-to-coarse restriction matrices $\{\pi_k\}_{k=0}^{n_L+1}$ and coarse-to-fine
prolongation matrices $\{P_k\}_{k=0}^{n_L+1}$ between a fine architecture `d` and a coarse
architecture `d_c` of the same depth `n_L`. -/
@[ext]
structure LayerTransferOps {n_L : ℕ} (d d_c : LayerDims n_L) where
  /-- Layerwise fine-to-coarse transfer matrix $\pi_k \in \mathbb{R}^{n_k^c \times n_k}$. -/
  π : ∀ k : Fin (n_L + 2), Matrix (Fin (d_c.width k)) (Fin (d.width k)) ℝ
  /-- Layerwise coarse-to-fine prolongation matrix $P_k \in \mathbb{R}^{n_k \times n_k^c}$. -/
  P : ∀ k : Fin (n_L + 2), Matrix (Fin (d.width k)) (Fin (d_c.width k)) ℝ

/-- Layerwise projection condition $\pi_k P_k = I$ for all $0 \le k \le n_L + 1$ (Equation (10)). -/
def LayerTransferOps.HasLayerProjection {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) : Prop :=
  ∀ k : Fin (n_L + 2), T.π k * T.P k = 1

theorem LayerTransferOps.hasLayerProjection_def {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) :
    T.HasLayerProjection = ∀ k : Fin (n_L + 2), T.π k * T.P k = 1 := by
  rfl

@[simp, grind =]
theorem LayerTransferOps.hasLayerProjection_iff {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) :
    T.HasLayerProjection ↔ ∀ k : Fin (n_L + 2), T.π k * T.P k = 1 := by
  rfl

private noncomputable def mkDNNParamsCLM {n_L : ℕ} {d d' : LayerDims n_L}
    (fW : ∀ k : Fin (n_L + 1),
      Matrix (Fin (d.layerOut k)) (Fin (d.layerIn k)) ℝ →ₗ[ℝ]
        Matrix (Fin (d'.layerOut k)) (Fin (d'.layerIn k)) ℝ)
    (fb : ∀ k : Fin (n_L + 1),
      (Fin (d.layerOut k) → ℝ) →ₗ[ℝ] (Fin (d'.layerOut k) → ℝ)) :
    DNNParams d →L[ℝ] DNNParams d' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkDNNParams (fun k ↦ fW k (weightAt x k)) (fun k ↦ fb k (biasAt x k))
      map_add' := fun x y ↦ by
        ext k <;> simp
      map_smul' := fun c x ↦ by
        ext k <;> simp }

/-- Fine-to-coarse parameter transfer operator
$\Pi[(W_k), (b_k)] = [(\pi_{k+1} W_k P_k), (\pi_{k+1} b_k)]$ (Equation (14)). -/
noncomputable def fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) : DNNParams d →L[ℝ] DNNParams d_c :=
  mkDNNParamsCLM
    (fun k ↦
      { toFun := fun W ↦ T.π k.succ * W * T.P k.castSucc
        map_add' := fun W₁ W₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c W ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl })
    (fun k ↦ Matrix.mulVecLin (T.π k.succ))

@[simp, grind =]
theorem weightAt_fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (k : Fin (n_L + 1)) :
    weightAt (fineToCoarseMap T x) k = T.π k.succ * weightAt x k * T.P k.castSucc := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (k : Fin (n_L + 1)) :
    biasAt (fineToCoarseMap T x) k = T.π k.succ *ᵥ biasAt x k := by
  rfl

/-- Coarse-to-fine parameter interpolation (prolongation) operator
$P[(W_k^c), (b_k^c)] = [(P_{k+1} W_k^c \pi_k), (P_{k+1} b_k^c)]$ (Equation (15)). -/
noncomputable def prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) : DNNParams d_c →L[ℝ] DNNParams d :=
  mkDNNParamsCLM
    (fun k ↦
      { toFun := fun W_c ↦ T.P k.succ * W_c * T.π k.castSucc
        map_add' := fun W₁ W₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c W_c ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl })
    (fun k ↦ Matrix.mulVecLin (T.P k.succ))

@[simp, grind =]
theorem weightAt_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x_c : DNNParams d_c) (k : Fin (n_L + 1)) :
    weightAt (prolongationMap T x_c) k = T.P k.succ * weightAt x_c k * T.π k.castSucc := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x_c : DNNParams d_c) (k : Fin (n_L + 1)) :
    biasAt (prolongationMap T x_c) k = T.P k.succ *ᵥ biasAt x_c k := by
  rfl

/-- Fine-to-coarse gradient restriction operator
$R[(W_k), (b_k)] = [(P_{k+1}^T W_k \pi_k^T), (P_{k+1}^T b_k)]$ (Equation (16) with matched bias
layer index $k + 1$ so that $R = P^T$ holds across arbitrary layer widths). -/
noncomputable def restrictionMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) : DNNParams d →L[ℝ] DNNParams d_c :=
  mkDNNParamsCLM
    (fun k ↦
      { toFun := fun W ↦ (T.P k.succ)ᵀ * W * (T.π k.castSucc)ᵀ
        map_add' := fun W₁ W₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c W ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl })
    (fun k ↦ Matrix.mulVecLin (T.P k.succ)ᵀ)

@[simp, grind =]
theorem weightAt_restrictionMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (k : Fin (n_L + 1)) :
    weightAt (restrictionMap T x) k = (T.P k.succ)ᵀ * weightAt x k * (T.π k.castSucc)ᵀ := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_restrictionMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (k : Fin (n_L + 1)) :
    biasAt (restrictionMap T x) k = (T.P k.succ)ᵀ *ᵥ biasAt x k := by
  rfl

/-- Constant-width architecture where every layer $0 \le k \le n_L + 1$ has width $w$, used to
evaluate the literal unshifted bias index $P_k^T b_k$ printed in Equation (16). -/
abbrev uniformLayerDims (n_L w : ℕ) : LayerDims n_L :=
  { width := fun _ ↦ w }

/-- Literal unshifted formula
$R_{\mathrm{raw}}[(W_k), (b_k)] = [(P_{k+1}^T W_k \pi_k^T), (P_k^T b_k)]$ from `fas.tex` Equation
(16) on constant-width architectures, retained strictly to witness why $P_{k+1}^T b_k$ is required
for Lemma 5.1 ($R = P^T$). -/
noncomputable def paperRawRestrictionMap {n_L w w_c : ℕ}
    (T : LayerTransferOps (uniformLayerDims n_L w) (uniformLayerDims n_L w_c)) :
    DNNParams (uniformLayerDims n_L w) →L[ℝ] DNNParams (uniformLayerDims n_L w_c) :=
  mkDNNParamsCLM
    (fun k ↦
      { toFun := fun W ↦ (T.P k.succ)ᵀ * W * (T.π k.castSucc)ᵀ
        map_add' := fun W₁ W₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c W ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl })
    (fun k ↦ Matrix.mulVecLin (T.P k.castSucc)ᵀ)

@[simp, grind =]
theorem weightAt_paperRawRestrictionMap {n_L w w_c : ℕ}
    (T : LayerTransferOps (uniformLayerDims n_L w) (uniformLayerDims n_L w_c))
    (x : DNNParams (uniformLayerDims n_L w)) (k : Fin (n_L + 1)) :
    weightAt (paperRawRestrictionMap T x) k =
      (T.P k.succ)ᵀ * weightAt x k * (T.π k.castSucc)ᵀ := by
  ext r s
  rfl

@[simp, grind =]
theorem biasAt_paperRawRestrictionMap {n_L w w_c : ℕ}
    (T : LayerTransferOps (uniformLayerDims n_L w) (uniformLayerDims n_L w_c))
    (x : DNNParams (uniformLayerDims n_L w)) (k : Fin (n_L + 1)) :
    biasAt (paperRawRestrictionMap T x) k = (T.P k.castSucc)ᵀ *ᵥ biasAt x k := by
  rfl

/-- Stochastic $\tau$-correction estimator
$\tau = \frac{N}{m} \big( (\nabla_{x_c} g_{\mathbf{s}}^c)(\Pi x) -
R \nabla_x g_{\mathbf{s}}(x) \big)$ over a $\tau$-batch of size $m$ out of $N$ total
samples/minibatches (Equation (19)). -/
noncomputable def stochasticTau {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    (N m : ℕ) (PiOp ROp : E →L[ℝ] E_c) (g_batch : E → ℝ) (g_c_batch : E_c → ℝ)
    (x : E) : E_c :=
  ((N : ℝ) / (m : ℝ)) • (gradient g_c_batch (PiOp x) - ROp (gradient g_batch x))

theorem stochasticTau_def {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    (N m : ℕ) (PiOp ROp : E →L[ℝ] E_c) (g_batch : E → ℝ) (g_c_batch : E_c → ℝ) :
    stochasticTau N m PiOp ROp g_batch g_c_batch =
      fun x ↦ ((N : ℝ) / (m : ℝ)) • (gradient g_c_batch (PiOp x) - ROp (gradient g_batch x)) := by
  rfl

@[simp, grind =]
theorem stochasticTau_apply {E E_c : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]
    (N m : ℕ) (PiOp ROp : E →L[ℝ] E_c) (g_batch : E → ℝ) (g_c_batch : E_c → ℝ) (x : E) :
    stochasticTau N m PiOp ROp g_batch g_c_batch x =
      ((N : ℝ) / (m : ℝ)) • (gradient g_c_batch (PiOp x) - ROp (gradient g_batch x)) := by
  rfl

end TransferOperators

end Papers.arxiv_2211_06515
