module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v2, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2209_06753.InterwovenMatrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Interconnected Bilayer Input-Output Dynamical Systems and Homogeneous Steady States

Formalizes the multi-input multi-output (MIMO) cellular input-output dynamical system coupled via
interwoven connectivity matrices, bilayer block adjacency matrices and the 2D periodic contact
bilayer, steady-state correspondence with the auxiliary transfer map, Brouwer existence, mean-value
intracellular root uniqueness, Banach contraction uniqueness, and competitive sign-pattern and
equitable bilayer quotient carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.06753».IOSystem`, `IOSystem.outputVec`, `IOSystem.inputVec`,
  `IOSystem.vectorField`, `homogeneousVec`, `IOSystem.IsSteadyState`,
  `IOSystem.IsHomogeneousSteadyState`, `stackedTransfer`, `auxiliaryMap`, `auxiliaryVectorField`,
  `IsConnectivityMatrix`.
* `Papers.«arxiv-2209.06753».bilayerBlockMatrix`, `rawBilayerMatrix`, `bilayerAdjMatrix`,
  `cycleBlock`, `contactInterlayerBlock`, `exampleContactBilayer`.
* `Papers.«arxiv-2209.06753».IOSystem.isSteadyState_of_auxiliaryMap_eq`,
  `IOSystem.isHomogeneousSteadyState_of_transfer_fixedPt`,
  `IOSystem.eq_and_auxiliaryMap_eq_of_isSteadyState`,
  `IOSystem.transfer_fixedPt_of_isHomogeneousSteadyState`,
  `exists_fixedPt_of_continuous_norm_le`, `exists_fixedPt_of_continuous_euclideanNorm_le`,
  `IOSystem.exists_isHomogeneousSteadyState_of_bounded`,
  `IOSystem.eq_of_f_eq_zero_of_dotProduct_mulVec_ne_zero`, `IOSystem.eq_of_f_eq_zero_unique_state`,
  `existsUnique_fixedPt_of_lipschitzWith`, `existsUnique_fixedPt_of_euclideanLipschitz`,
  `IOSystem.existsUnique_isHomogeneousSteadyState_of_euclideanLipschitz`.
* `Papers.«arxiv-2209.06753».HasSignPatternS1`, `HasSignPatternS2`, `IsCompetitiveTransfer`,
  `altSignDiag`, `bilayerPartition`, `reducedBilayerMatrix`, `polarityFraction`,
  `laminarEigenvalue`, `laminarDiag`, `reducedInterwovenMatrix`, `laminarSignSmall`,
  `bilayerSignDiag`, `bilayerLiftMatrix`.

## Source correspondence

* `arXiv:2209.06753v2`, Sec. 2.1 (`\label{sec:model_definition}`, lines 231–353):
  `\label{eqn:IO_system}`, `\mathcal{W}`, `\label{eqn:w_block_form}`, Example 2.2,
  `\label{eqn:aux_input_output}`.
* `arXiv:2209.06753v2`, Sec. 2.2 (`\label{sec:large_Scale_instability}`, lines 355–413):
  Lemma 2.1 (`\label{lemma:aux_ss}`, `\label{eqn:lemma_aux_eqn}`), Lemma 2.2
  (`\label{lemma:exist_and_uni_HSS}`), Remark 2.1.
* `arXiv:2209.06753v2`, Secs. 3.1, 3.2, 3.4, App. C: (A1), `\pi_2`
  (`\label{eqn:quotient_constants}`), `\label{eqn:reduced_interweave}`,
  `\label{eqn:reduce_adj_mat}`, `\label{eqn:a_b_def}`, `\bm{L}`.

## Formalization notes

* Lemma 2.1 (`arXiv:2209.06753v2`, line 372): injectivity of `S : ℝ^r → ℝ^n` does not prevent roots
  `f(x₀, u₀) = 0` outside the image of `S` when `r < n`; the converse holds under intracellular
  root uniqueness `∀ u x, f(x, u) = 0 → x = S(u)`.
* Lemma 2.2 (`arXiv:2209.06753v2`, lines 385–405): row-wise scalar MVT evaluates rows of `∂f/∂x` at
  distinct points; fixed-`u₀` uniqueness holds in 1D (`Unique State`) under injective `Df` and in
  finite dimensions when `v ⬝ᵥ (Jf(z) *ᵥ v) ≠ 0` for all `z ∈ X` and `v ≠ 0`.
* Remark 2.1 (`arXiv:2209.06753v2`, line 408): Banach contraction requires `k ∈ [0, 1)` rather than
  `k ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix
open scoped Kronecker Matrix NNReal

/-! ### 1. Interconnected MIMO input-output dynamical systems and auxiliary transfer maps -/

/-- Intracellular input-output dynamical system with kinetics `f(x, u)` and output map `h(x)`. -/
@[ext]
structure IOSystem (State Chan : Type*) where
  /-- Intracellular kinetics mapping single-cell state `x` and channel input `u` to `x'`. -/
  f : (State → ℝ) → (Chan → ℝ) → State → ℝ
  /-- Cellular signal output map translating single-cell state `x` to channel output `y`. -/
  h : (State → ℝ) → Chan → ℝ

section PointwiseIO

variable {Cell State Chan : Type*}

/-- Global cellular signal output vector `y_(i, j) = h(x_i)_j` across `Cell × Chan`. -/
def IOSystem.outputVec (sys : IOSystem State Chan) (x : Cell × State → ℝ) : Cell × Chan → ℝ :=
  fun p ↦ sys.h (fun s ↦ x (p.1, s)) p.2
theorem IOSystem.outputVec_def (sys : IOSystem State Chan) (x : Cell × State → ℝ) :
    sys.outputVec x = fun p ↦ sys.h (fun s ↦ x (p.1, s)) p.2 := by rfl
@[simp] theorem IOSystem.outputVec_apply (sys : IOSystem State Chan) (x : Cell × State → ℝ)
    (p : Cell × Chan) : sys.outputVec x p = sys.h (fun s ↦ x (p.1, s)) p.2 := by rfl

/-- Spatially homogeneous tissue vector `1_Cell ⊗ v` assigning `v` identically to every cell. -/
def homogeneousVec (Cell : Type*) {α : Type*} (v : α → ℝ) : Cell × α → ℝ := fun p ↦ v p.2
theorem homogeneousVec_def (Cell : Type*) {α : Type*} (v : α → ℝ) :
    homogeneousVec Cell v = fun p ↦ v p.2 := by rfl
@[simp] theorem homogeneousVec_apply (Cell : Type*) {α : Type*} (v : α → ℝ) (p : Cell × α) :
    homogeneousVec Cell v p = v p.2 := by rfl

private lemma homogeneousVec_inj {α : Type*} [Nonempty Cell] :
    Function.Injective (homogeneousVec Cell (α := α)) := by
  intro v₁ v₂ h; obtain ⟨c⟩ := ‹Nonempty Cell›; ext a; exact congr_fun h (c, a)

@[simp] theorem IOSystem.outputVec_homogeneousVec (sys : IOSystem State Chan) (x₀ : State → ℝ) :
    sys.outputVec (homogeneousVec Cell x₀) = homogeneousVec Cell (sys.h x₀) := by ext ⟨i, j⟩; simp

/-- Cellwise application `[T(z_1), ..., T(z_N)]ᵀ` of a single-cell transfer map `T`. -/
def stackedTransfer (Cell : Type*) (T : (Chan → ℝ) → Chan → ℝ) (z : Cell × Chan → ℝ) :
    Cell × Chan → ℝ := fun p ↦ T (fun j ↦ z (p.1, j)) p.2
theorem stackedTransfer_def (Cell : Type*) (T : (Chan → ℝ) → Chan → ℝ) (z : Cell × Chan → ℝ) :
    stackedTransfer Cell T z = fun p ↦ T (fun j ↦ z (p.1, j)) p.2 := by rfl
@[simp] theorem stackedTransfer_apply (Cell : Type*) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) (p : Cell × Chan) :
    stackedTransfer Cell T z p = T (fun j ↦ z (p.1, j)) p.2 := by rfl
@[simp] theorem stackedTransfer_homogeneousVec (Cell : Type*) (T : (Chan → ℝ) → Chan → ℝ)
    (u₀ : Chan → ℝ) :
    stackedTransfer Cell T (homogeneousVec Cell u₀) = homogeneousVec Cell (T u₀) := by
  ext ⟨i, j⟩; simp

end PointwiseIO

section CoupledIO

variable {Cell State Chan : Type*} [Fintype Cell] [Fintype Chan] [DecidableEq Chan]

/-- Global cellular signal input vector `u = P *ᵥ y` coupled via `interwovenMatrix W`. -/
def IOSystem.inputVec (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : Cell × Chan → ℝ := inputFromOutput W (sys.outputVec x)
theorem IOSystem.inputVec_def (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : sys.inputVec W x = inputFromOutput W (sys.outputVec x) := by rfl
@[simp] theorem IOSystem.inputVec_apply (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) (i : Cell) (j : Chan) :
    sys.inputVec W x (i, j) = ∑ k : Cell, W j i k * sys.h (fun s ↦ x (k, s)) j := by
  simp [IOSystem.inputVec_def]

/-- Global interconnected vector field `x'_(i, s) = f(x_i, u_i)_s` on `Cell × State → ℝ`. -/
def IOSystem.vectorField (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : Cell × State → ℝ :=
  fun p ↦ sys.f (fun s ↦ x (p.1, s)) (fun j ↦ sys.inputVec W x (p.1, j)) p.2
theorem IOSystem.vectorField_def (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : sys.vectorField W x =
      fun p ↦ sys.f (fun s ↦ x (p.1, s)) (fun j ↦ sys.inputVec W x (p.1, j)) p.2 := by rfl
@[simp] theorem IOSystem.vectorField_apply (sys : IOSystem State Chan)
    (W : Chan → Matrix Cell Cell ℝ) (x : Cell × State → ℝ) (p : Cell × State) :
    sys.vectorField W x p =
      sys.f (fun s ↦ x (p.1, s)) (fun j ↦ sys.inputVec W x (p.1, j)) p.2 := by rfl

/-- Under unit-row-sum connectivity, `sys.inputVec W` preserves spatial homogeneity. -/
theorem IOSystem.inputVec_homogeneousVec (sys : IOSystem State Chan) {W : Chan → Matrix Cell Cell ℝ}
    (hW : ∀ j, W j *ᵥ 1 = 1) (x₀ : State → ℝ) :
    sys.inputVec W (homogeneousVec Cell x₀) = homogeneousVec Cell (sys.h x₀) := by
  rw [IOSystem.inputVec_def, IOSystem.outputVec_homogeneousVec, inputFromOutput_def]
  exact interwovenMatrix_mulVec_const_fst hW (sys.h x₀)

/-- Under unit-row-sum connectivity, `sys.vectorField W` preserves spatial homogeneity. -/
theorem IOSystem.vectorField_homogeneousVec (sys : IOSystem State Chan)
    {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1) (x₀ : State → ℝ) :
    sys.vectorField W (homogeneousVec Cell x₀) = homogeneousVec Cell (sys.f x₀ (sys.h x₀)) := by
  rw [IOSystem.vectorField_def]; ext ⟨i, s⟩; rw [sys.inputVec_homogeneousVec hW x₀]; rfl

/-- Equilibrium predicate `sys.vectorField W x = 0` for the global interconnected IO system. -/
def IOSystem.IsSteadyState (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : Prop := sys.vectorField W x = 0
theorem IOSystem.isSteadyState_def (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x : Cell × State → ℝ) : sys.IsSteadyState W x ↔ sys.vectorField W x = 0 := by rfl
@[simp] theorem IOSystem.isSteadyState_iff {sys : IOSystem State Chan}
    {W : Chan → Matrix Cell Cell ℝ} {x : Cell × State → ℝ} :
    sys.IsSteadyState W x ↔ sys.vectorField W x = 0 := by rfl

/-- Homogeneous steady-state (HSS) predicate: `homogeneousVec Cell x₀` is a steady state. -/
def IOSystem.IsHomogeneousSteadyState (sys : IOSystem State Chan) (W : Chan → Matrix Cell Cell ℝ)
    (x₀ : State → ℝ) : Prop := sys.IsSteadyState W (homogeneousVec Cell x₀)
theorem IOSystem.isHomogeneousSteadyState_def (sys : IOSystem State Chan)
    (W : Chan → Matrix Cell Cell ℝ) (x₀ : State → ℝ) :
    sys.IsHomogeneousSteadyState W x₀ ↔ sys.IsSteadyState W (homogeneousVec Cell x₀) := by rfl
@[simp] theorem IOSystem.isHomogeneousSteadyState_iff {sys : IOSystem State Chan}
    {W : Chan → Matrix Cell Cell ℝ} {x₀ : State → ℝ} :
    sys.IsHomogeneousSteadyState W x₀ ↔ sys.vectorField W (homogeneousVec Cell x₀) = 0 := by rfl

/-- Cellwise characterization of a homogeneous steady state under unit-row-sum connectivity. -/
theorem IOSystem.isHomogeneousSteadyState_iff_f_eq_zero [Nonempty Cell] (sys : IOSystem State Chan)
    {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1) (x₀ : State → ℝ) :
    sys.IsHomogeneousSteadyState W x₀ ↔ sys.f x₀ (sys.h x₀) = 0 := by
  rw [IOSystem.isHomogeneousSteadyState_iff, sys.vectorField_homogeneousVec hW]
  exact ⟨fun h ↦ homogeneousVec_inj (Cell := Cell) h, fun h ↦ by ext ⟨i, s⟩; simp [h]⟩

/-- Auxiliary input-to-output fixed-point operator `z ↦ P *ᵥ [T(z_1), ..., T(z_N)]ᵀ`. -/
def auxiliaryMap (W : Chan → Matrix Cell Cell ℝ) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) : Cell × Chan → ℝ := interwovenMatrix W *ᵥ stackedTransfer Cell T z
theorem auxiliaryMap_def (W : Chan → Matrix Cell Cell ℝ) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) :
    auxiliaryMap W T z = interwovenMatrix W *ᵥ stackedTransfer Cell T z := by rfl
@[simp] theorem auxiliaryMap_apply (W : Chan → Matrix Cell Cell ℝ) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) (i : Cell) (j : Chan) :
    auxiliaryMap W T z (i, j) = ∑ k : Cell, W j i k * T (fun c ↦ z (k, c)) j := by
  simp [auxiliaryMap_def]

/-- Under unit-row-sum connectivity, `auxiliaryMap W T` maps `homogeneousVec Cell u₀` to
`homogeneousVec Cell (T u₀)`. -/
theorem auxiliaryMap_homogeneousVec {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    (T : (Chan → ℝ) → Chan → ℝ) (u₀ : Chan → ℝ) :
    auxiliaryMap W T (homogeneousVec Cell u₀) = homogeneousVec Cell (T u₀) := by
  rw [auxiliaryMap_def, stackedTransfer_homogeneousVec]
  exact interwovenMatrix_mulVec_const_fst hW (T u₀)

/-- Auxiliary macroscopic ODE vector field `F(z) = -z + P *ᵥ [T(z_1), ..., T(z_N)]ᵀ`. -/
def auxiliaryVectorField (W : Chan → Matrix Cell Cell ℝ) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) : Cell × Chan → ℝ := -z + auxiliaryMap W T z
theorem auxiliaryVectorField_def (W : Chan → Matrix Cell Cell ℝ) (T : (Chan → ℝ) → Chan → ℝ)
    (z : Cell × Chan → ℝ) : auxiliaryVectorField W T z = -z + auxiliaryMap W T z := by rfl
@[simp] theorem auxiliaryVectorField_apply (W : Chan → Matrix Cell Cell ℝ)
    (T : (Chan → ℝ) → Chan → ℝ) (z : Cell × Chan → ℝ) (p : Cell × Chan) :
    auxiliaryVectorField W T z p = -z p + auxiliaryMap W T z p := by rfl

end CoupledIO

/-- Connectivity matrix class `\mathcal{W}`: row-stochastic, real symmetric, and irreducible. -/
def IsConnectivityMatrix {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (W : Matrix Cell Cell ℝ) : Prop :=
  W ∈ Matrix.rowStochastic ℝ Cell ∧ W.IsSymm ∧ W.IsIrreducible
theorem isConnectivityMatrix_def {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (W : Matrix Cell Cell ℝ) :
    IsConnectivityMatrix W ↔ W ∈ Matrix.rowStochastic ℝ Cell ∧ W.IsSymm ∧ W.IsIrreducible := by rfl
@[simp] theorem isConnectivityMatrix_iff {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {W : Matrix Cell Cell ℝ} :
    IsConnectivityMatrix W ↔ W ∈ Matrix.rowStochastic ℝ Cell ∧ W.IsSymm ∧ W.IsIrreducible := by rfl

/-! ### 2. Bilayer block adjacency matrices and the periodic contact bilayer example -/

section BilayerGraphs

variable {L₁ L₂ : Type*}

/-- Symmetric-interlayer block matrix `[[W₁₁, W₁₂], [W₁₂ᵀ, W₂₂]]` on `L₁ ⊕ L₂`. -/
def bilayerBlockMatrix (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ) (W₂₂ : Matrix L₂ L₂ ℝ) :
    Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ := Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂
theorem bilayerBlockMatrix_def (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) :
    bilayerBlockMatrix W₁₁ W₁₂ W₂₂ = Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂ := by rfl
@[simp] theorem bilayerBlockMatrix_inl_inl (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) (i j : L₁) :
    bilayerBlockMatrix W₁₁ W₁₂ W₂₂ (Sum.inl i) (Sum.inl j) = W₁₁ i j := by rfl
@[simp] theorem bilayerBlockMatrix_inl_inr (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) (i : L₁) (j : L₂) :
    bilayerBlockMatrix W₁₁ W₁₂ W₂₂ (Sum.inl i) (Sum.inr j) = W₁₂ i j := by rfl
@[simp] theorem bilayerBlockMatrix_inr_inl (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) (i : L₂) (j : L₁) :
    bilayerBlockMatrix W₁₁ W₁₂ W₂₂ (Sum.inr i) (Sum.inl j) = W₁₂ j i := by rfl
@[simp] theorem bilayerBlockMatrix_inr_inr (W₁₁ : Matrix L₁ L₁ ℝ) (W₁₂ : Matrix L₁ L₂ ℝ)
    (W₂₂ : Matrix L₂ L₂ ℝ) (i j : L₂) :
    bilayerBlockMatrix W₁₁ W₁₂ W₂₂ (Sum.inr i) (Sum.inr j) = W₂₂ i j := by rfl

/-- `bilayerBlockMatrix W₁₁ W₁₂ W₂₂` is symmetric iff both intralayer blocks are symmetric. -/
@[simp] theorem isSymm_bilayerBlockMatrix_iff {W₁₁ : Matrix L₁ L₁ ℝ} {W₁₂ : Matrix L₁ L₂ ℝ}
    {W₂₂ : Matrix L₂ L₂ ℝ} :
    (bilayerBlockMatrix W₁₁ W₁₂ W₂₂).IsSymm ↔ W₁₁.IsSymm ∧ W₂₂.IsSymm := by
  refine ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j),
    Matrix.ext fun i j ↦ congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩; ext (i | i) (j | j)
  · exact congr_fun (congr_fun h₁ i) j
  · rfl
  · rfl
  · exact congr_fun (congr_fun h₂ i) j

/-- Unnormalised edge-weighted bilayer adjacency matrix (`w₁` intralayer, `w₂` interlayer). -/
noncomputable def rawBilayerMatrix (G : SimpleGraph (L₁ ⊕ L₂)) (w₁ w₂ : ℝ) :
    Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ :=
  Matrix.of fun u v ↦ @ite ℝ (G.Adj u v) (Classical.propDecidable _)
    (if Sum.isLeft u = Sum.isLeft v then w₁ else w₂) 0
theorem rawBilayerMatrix_def (G : SimpleGraph (L₁ ⊕ L₂)) (w₁ w₂ : ℝ) :
    rawBilayerMatrix G w₁ w₂ = Matrix.of fun u v ↦ @ite ℝ (G.Adj u v) (Classical.propDecidable _)
      (if Sum.isLeft u = Sum.isLeft v then w₁ else w₂) 0 := by rfl

private lemma rawBilayerMatrix_of_adj {G : SimpleGraph (L₁ ⊕ L₂)} {w₁ w₂ : ℝ} {u v : L₁ ⊕ L₂}
    (h : G.Adj u v) :
    rawBilayerMatrix G w₁ w₂ u v = if Sum.isLeft u = Sum.isLeft v then w₁ else w₂ := by
  classical simp [rawBilayerMatrix_def, h]

private lemma rawBilayerMatrix_of_not_adj {G : SimpleGraph (L₁ ⊕ L₂)} {w₁ w₂ : ℝ} {u v : L₁ ⊕ L₂}
    (h : ¬ G.Adj u v) : rawBilayerMatrix G w₁ w₂ u v = 0 := by
  classical simp [rawBilayerMatrix_def, h]

/-- `rawBilayerMatrix G w₁ w₂` is symmetric for every undirected simple graph `G`. -/
theorem isSymm_rawBilayerMatrix (G : SimpleGraph (L₁ ⊕ L₂)) (w₁ w₂ : ℝ) :
    (rawBilayerMatrix G w₁ w₂).IsSymm := by
  ext u v
  by_cases h : G.Adj v u
  · rw [Matrix.transpose_apply, rawBilayerMatrix_of_adj h, rawBilayerMatrix_of_adj h.symm]
    by_cases hl : v.isLeft = u.isLeft
    · simp [hl]
    · simp [hl, Ne.symm hl]
  · rw [Matrix.transpose_apply, rawBilayerMatrix_of_not_adj h,
      rawBilayerMatrix_of_not_adj fun huv ↦ h huv.symm]

/-- Row-normalised weighted adjacency matrix of a bilayer graph `G` on `L₁ ⊕ L₂`. -/
noncomputable def bilayerAdjMatrix [Fintype L₁] [Fintype L₂] (G : SimpleGraph (L₁ ⊕ L₂))
    (w₁ w₂ : ℝ) : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ :=
  Matrix.of fun u v ↦
    rawBilayerMatrix G w₁ w₂ u v / ∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k
theorem bilayerAdjMatrix_def [Fintype L₁] [Fintype L₂] (G : SimpleGraph (L₁ ⊕ L₂)) (w₁ w₂ : ℝ) :
    bilayerAdjMatrix G w₁ w₂ = Matrix.of fun u v ↦
      rawBilayerMatrix G w₁ w₂ u v / ∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k := by rfl
@[simp] theorem bilayerAdjMatrix_apply [Fintype L₁] [Fintype L₂] (G : SimpleGraph (L₁ ⊕ L₂))
    (w₁ w₂ : ℝ) (u v : L₁ ⊕ L₂) : bilayerAdjMatrix G w₁ w₂ u v =
      rawBilayerMatrix G w₁ w₂ u v / ∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k := by rfl

/-- Constant raw row sum `s` implies symmetry of `bilayerAdjMatrix G w₁ w₂`. -/
theorem isSymm_bilayerAdjMatrix_of_const_rowSum [Fintype L₁] [Fintype L₂]
    {G : SimpleGraph (L₁ ⊕ L₂)} {w₁ w₂ s : ℝ}
    (hrow : ∀ u : L₁ ⊕ L₂, (∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k) = s) :
    (bilayerAdjMatrix G w₁ w₂).IsSymm := by
  ext u v
  have hsym := congr_fun (congr_fun (isSymm_rawBilayerMatrix G w₁ w₂) u) v
  rw [Matrix.transpose_apply, bilayerAdjMatrix_apply, bilayerAdjMatrix_apply, hrow u, hrow v,
    ← Matrix.transpose_apply (rawBilayerMatrix G w₁ w₂), hsym]

private lemma rawBilayerMatrix_nonneg {G : SimpleGraph (L₁ ⊕ L₂)} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (u v : L₁ ⊕ L₂) : 0 ≤ rawBilayerMatrix G w₁ w₂ u v := by
  by_cases h : G.Adj u v
  · rw [rawBilayerMatrix_of_adj h]; split_ifs <;> assumption
  · rw [rawBilayerMatrix_of_not_adj h]

/-- Nonnegative weights and positive raw row sums yield row-stochasticity of `bilayerAdjMatrix`. -/
theorem bilayerAdjMatrix_mem_rowStochastic [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
    [DecidableEq L₂] {G : SimpleGraph (L₁ ⊕ L₂)} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hpos : ∀ u : L₁ ⊕ L₂, 0 < ∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k) :
    bilayerAdjMatrix G w₁ w₂ ∈ Matrix.rowStochastic ℝ (L₁ ⊕ L₂) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun u v ↦ div_nonneg (rawBilayerMatrix_nonneg hw₁ hw₂ u v) (hpos u).le, ?_⟩
  ext u; simp only [Matrix.mulVec, dotProduct, bilayerAdjMatrix_apply, Pi.one_apply, mul_one,
    ← Finset.sum_div]
  exact div_self (hpos u).ne'

private lemma quiverPath_of_walk_rev {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hedge : ∀ {u v : V}, G.Adj u v → 0 < M u v) {u v : V} (p : G.Walk v u) :
    let := Matrix.toQuiver M; ∃ q : Quiver.Path u v, q.length = p.length := by
  let := Matrix.toQuiver M
  induction p with
  | nil => exact ⟨Quiver.Path.nil, rfl⟩
  | @cons a b _ hadj rest ih =>
    obtain ⟨q, hq⟩ := ih; exact ⟨q.cons (PLift.up (hedge hadj.symm)), by simp [hq]⟩

/-- Connected `G` on nontrivial `L₁ ⊕ L₂` with `w₁, w₂ > 0` gives irreducible
`bilayerAdjMatrix`. -/
theorem isIrreducible_bilayerAdjMatrix [Fintype L₁] [Fintype L₂] [Nontrivial (L₁ ⊕ L₂)]
    {G : SimpleGraph (L₁ ⊕ L₂)} (hG : G.Connected) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (bilayerAdjMatrix G w₁ w₂).IsIrreducible := by
  have hraw_pos : ∀ {u v : L₁ ⊕ L₂}, G.Adj u v → 0 < rawBilayerMatrix G w₁ w₂ u v := fun huv ↦ by
    rw [rawBilayerMatrix_of_adj huv]; split_ifs <;> assumption
  have hpos : ∀ u : L₁ ⊕ L₂, 0 < ∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ u k := fun u ↦ by
    obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨p⟩ := hG u v
    cases p with
    | nil => exact False.elim (huv rfl)
    | @cons _ k _ hadj _ =>
      exact Finset.sum_pos' (fun x _ ↦ rawBilayerMatrix_nonneg hw₁.le hw₂.le u x)
        ⟨k, Finset.mem_univ k, hraw_pos hadj⟩
  have hedge : ∀ {u v : L₁ ⊕ L₂}, G.Adj u v → 0 < bilayerAdjMatrix G w₁ w₂ u v := fun huv ↦
    div_pos (hraw_pos huv) (hpos _)
  refine ⟨fun u v ↦ div_nonneg (rawBilayerMatrix_nonneg hw₁.le hw₂.le u v) (hpos u).le, ?_⟩
  let := Matrix.toQuiver (bilayerAdjMatrix G w₁ w₂)
  rw [Quiver.isSStronglyConnected_iff]; intro u v
  by_cases huv : u = v
  · subst huv; obtain ⟨w, hwu⟩ := exists_ne u; obtain ⟨p⟩ := hG u w
    cases p with
    | nil => exact False.elim (hwu rfl)
    | @cons _ k _ hadj _ =>
      exact ⟨(Quiver.Path.nil.cons (PLift.up (hedge hadj))).cons (PLift.up (hedge hadj.symm)),
        by simp⟩
  · obtain ⟨p⟩ := hG v u; obtain ⟨q, hq⟩ := quiverPath_of_walk_rev hedge p
    have hp : 0 < p.length := by cases p with | nil => exact False.elim (huv rfl) | cons _ _ => simp
    exact ⟨q, hq ▸ hp⟩

end BilayerGraphs

section ContactBilayerExample

/-- Intralayer periodic cycle block of size `m × m` with weight `w` between adjacent indices. -/
def cycleBlock (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val then w else 0
theorem cycleBlock_def (m : ℕ) (w : ℝ) : cycleBlock m w = Matrix.of fun i j ↦
    if (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val then w else 0 := by rfl
@[simp] theorem cycleBlock_apply (m : ℕ) (w : ℝ) (i j : Fin m) :
    cycleBlock m w i j =
      if (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val then w else 0 := by rfl
@[simp] theorem isSymm_cycleBlock (m : ℕ) (w : ℝ) : (cycleBlock m w).IsSymm := by
  ext i j; simp [or_comm]

/-- Diagonal interlayer block `w • 1` representing one-to-one contact between opposing cells. -/
def contactInterlayerBlock (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  w • (1 : Matrix (Fin m) (Fin m) ℝ)
theorem contactInterlayerBlock_def (m : ℕ) (w : ℝ) :
    contactInterlayerBlock m w = w • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl
@[simp] theorem contactInterlayerBlock_apply (m : ℕ) (w : ℝ) (i j : Fin m) :
    contactInterlayerBlock m w i j = if i = j then w else 0 := by
  by_cases h : i = j <;> simp [contactInterlayerBlock_def, h]

/-- Row-normalised 2D periodic contact bilayer adjacency matrix on `Fin m ⊕ Fin m`. -/
noncomputable def exampleContactBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let s := 2 * w₁ + w₂
  bilayerBlockMatrix (cycleBlock m (w₁ / s)) (contactInterlayerBlock m (w₂ / s))
    (cycleBlock m (w₁ / s))
theorem exampleContactBilayer_def (m : ℕ) (w₁ w₂ : ℝ) :
    exampleContactBilayer m w₁ w₂ = bilayerBlockMatrix (cycleBlock m (w₁ / (2 * w₁ + w₂)))
      (contactInterlayerBlock m (w₂ / (2 * w₁ + w₂))) (cycleBlock m (w₁ / (2 * w₁ + w₂))) := by rfl

/-- The two intralayer diagonal blocks of `exampleContactBilayer m w₁ w₂` coincide. -/
theorem exampleContactBilayer_intralayer_eq (m : ℕ) (w₁ w₂ : ℝ) (i j : Fin m) :
    exampleContactBilayer m w₁ w₂ (Sum.inl i) (Sum.inl j) =
      exampleContactBilayer m w₁ w₂ (Sum.inr i) (Sum.inr j) := by rfl

/-- `exampleContactBilayer m w₁ w₂` is symmetric for all `m, w₁, w₂`. -/
@[simp] theorem isSymm_exampleContactBilayer (m : ℕ) (w₁ w₂ : ℝ) :
    (exampleContactBilayer m w₁ w₂).IsSymm := by
  rw [exampleContactBilayer_def, isSymm_bilayerBlockMatrix_iff]
  exact ⟨isSymm_cycleBlock _ _, isSymm_cycleBlock _ _⟩

private lemma succ_mod_eq_of_fin {m : ℕ} (a : Fin m) :
    (a.val + 1) % m = if a.val + 1 < m then a.val + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

private lemma sum_cycleBlock_row {m : ℕ} (hm : 3 ≤ m) (w : ℝ) (i : Fin m) :
    (∑ j : Fin m, cycleBlock m w i j) = 2 * w := by
  let j₁ : Fin m := if h1 : i.val + 1 < m then ⟨i.val + 1, h1⟩ else ⟨0, by omega⟩
  let j₂ : Fin m := if h0 : i.val = 0 then ⟨m - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hj₁ : j₁.val = if i.val + 1 < m then i.val + 1 else 0 := by dsimp [j₁]; split_ifs <;> rfl
  have hj₂ : j₂.val = if i.val = 0 then m - 1 else i.val - 1 := by dsimp [j₂]; split_ifs <;> rfl
  have hj₁₂ : j₁ ≠ j₂ := by
    intro h; have hv := congrArg Fin.val h; rw [hj₁, hj₂] at hv; split_ifs at hv <;> omega
  have hiff : ∀ j : Fin m,
      ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ↔ j = j₁ ∨ j = j₂ := fun j ↦ by
    rw [succ_mod_eq_of_fin i, succ_mod_eq_of_fin j, Fin.ext_iff, Fin.ext_iff, hj₁, hj₂]
    split_ifs <;> omega
  have hsum : (∑ j : Fin m, cycleBlock m w i j) = ∑ j ∈ ({j₁, j₂} : Finset (Fin m)), w := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [(hiff j).mpr (by simpa using hj)]
    · intro j _ hj; simp [show ¬((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) from
        fun h ↦ hj (by simpa using (hiff j).mp h)]
  rw [hsum, Finset.sum_pair hj₁₂, two_mul]

/-- For `3 ≤ m` and `0 < w₁, 0 < w₂`, `exampleContactBilayer m w₁ w₂` is row-stochastic. -/
theorem exampleContactBilayer_mem_rowStochastic {m : ℕ} (hm : 3 ≤ m) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    exampleContactBilayer m w₁ w₂ ∈ Matrix.rowStochastic ℝ (Fin m ⊕ Fin m) := by
  have hs : 0 < 2 * w₁ + w₂ := by linarith
  have hw1' : 0 ≤ w₁ / (2 * w₁ + w₂) := div_nonneg hw₁.le hs.le
  have hw2' : 0 ≤ w₂ / (2 * w₁ + w₂) := div_nonneg hw₂.le hs.le
  rw [Matrix.mem_rowStochastic]; refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) <;>
      simp only [exampleContactBilayer_def, bilayerBlockMatrix_inl_inl, bilayerBlockMatrix_inl_inr,
        bilayerBlockMatrix_inr_inl, bilayerBlockMatrix_inr_inr, cycleBlock_apply,
        contactInterlayerBlock_apply] <;> split_ifs <;> linarith
  · ext (i | i)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, exampleContactBilayer_def,
        bilayerBlockMatrix_inl_inl, bilayerBlockMatrix_inl_inr, Pi.one_apply, mul_one,
        sum_cycleBlock_row hm, contactInterlayerBlock_apply, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      field_simp [hs.ne']
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, exampleContactBilayer_def,
        bilayerBlockMatrix_inr_inl, bilayerBlockMatrix_inr_inr, Pi.one_apply, mul_one,
        sum_cycleBlock_row hm, contactInterlayerBlock_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [add_comm]; field_simp [hs.ne']

end ContactBilayerExample

/-! ### 3. Steady-state correspondence, Brouwer existence, and Banach uniqueness -/

section SteadyStateCorrespondence

variable {Cell State Chan : Type*} [Fintype Cell] [Fintype Chan] [DecidableEq Chan]

/-- **Forward steady-state correspondence**: if `f(S u, u) = 0` and `T u = h(S u)` for every `u`,
then any fixed point `u` of `auxiliaryMap W T` induces a steady state of `sys`. -/
theorem IOSystem.isSteadyState_of_auxiliaryMap_eq (sys : IOSystem State Chan)
    (W : Chan → Matrix Cell Cell ℝ) {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hT : ∀ u, T u = sys.h (S u)) {u : Cell × Chan → ℝ}
    (hu : auxiliaryMap W T u = u) :
    sys.IsSteadyState W (fun p ↦ S (fun j ↦ u (p.1, j)) p.2) := by
  let x : Cell × State → ℝ := fun p ↦ S (fun j ↦ u (p.1, j)) p.2
  have hout : sys.outputVec x = stackedTransfer Cell T u := by ext ⟨i, j⟩; simp [x, hT]
  have hin : sys.inputVec W x = u := by
    rw [IOSystem.inputVec_def, inputFromOutput_def, hout, ← auxiliaryMap_def, hu]
  rw [IOSystem.isSteadyState_iff]; ext ⟨i, s⟩
  change sys.f (S (fun j ↦ u (i, j))) (fun j ↦ sys.inputVec W x (i, j)) s = 0
  rw [hin]; exact congr_fun (hS (fun j ↦ u (i, j))) s

/-- Equivalence between `T u₀ = u₀` and the homogeneous auxiliary equation on a nonempty tissue. -/
theorem auxiliaryMap_homogeneousVec_eq_iff [Nonempty Cell] {W : Chan → Matrix Cell Cell ℝ}
    (hW : ∀ j, W j *ᵥ 1 = 1) (T : (Chan → ℝ) → Chan → ℝ) (u₀ : Chan → ℝ) :
    auxiliaryMap W T (homogeneousVec Cell u₀) = homogeneousVec Cell u₀ ↔ T u₀ = u₀ := by
  rw [auxiliaryMap_homogeneousVec hW]
  exact ⟨fun h ↦ homogeneousVec_inj (Cell := Cell) h, fun h ↦ congrArg _ h⟩

/-- **Homogeneous forward steady-state correspondence**: `T u₀ = u₀` yields an HSS `S u₀`. -/
theorem IOSystem.isHomogeneousSteadyState_of_transfer_fixedPt (sys : IOSystem State Chan)
    {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hT : ∀ u, T u = sys.h (S u))
    {u₀ : Chan → ℝ} (hu₀ : T u₀ = u₀) : sys.IsHomogeneousSteadyState W (S u₀) := by
  have haux : auxiliaryMap W T (homogeneousVec Cell u₀) = homogeneousVec Cell u₀ := by
    rw [auxiliaryMap_homogeneousVec hW, hu₀]
  exact sys.isSteadyState_of_auxiliaryMap_eq W hS hT haux

/-- **Converse steady-state correspondence**: under intracellular root uniqueness `f(x, u) = 0 →
x = S u`, every steady state `x` satisfies `x = fun p ↦ S(u_{p.1})_{p.2}` and `auxiliaryMap W T u
= u` for `u = sys.inputVec W x`. -/
theorem IOSystem.eq_and_auxiliaryMap_eq_of_isSteadyState (sys : IOSystem State Chan)
    (W : Chan → Matrix Cell Cell ℝ) {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS_uniq : ∀ u x, sys.f x u = 0 → x = S u) (hT : ∀ u, T u = sys.h (S u))
    {x : Cell × State → ℝ} (hx : sys.IsSteadyState W x) :
    let u := sys.inputVec W x
    (x = fun p ↦ S (fun j ↦ u (p.1, j)) p.2) ∧ auxiliaryMap W T u = u := by
  intro u
  have hcell : ∀ i : Cell, (fun s ↦ x (i, s)) = S (fun j ↦ u (i, j)) := fun i ↦
    hS_uniq (fun j ↦ u (i, j)) (fun s ↦ x (i, s))
      (funext fun s ↦ congr_fun (IOSystem.isSteadyState_iff.mp hx) (i, s))
  refine ⟨by ext ⟨i, s⟩; exact congr_fun (hcell i) s, ?_⟩
  have hout : sys.outputVec x = stackedTransfer Cell T u := by
    ext ⟨i, j⟩; simp [IOSystem.outputVec_apply, hcell i, hT]
  rw [auxiliaryMap_def, ← hout, ← inputFromOutput_def, ← IOSystem.inputVec_def]

/-- **Homogeneous converse steady-state correspondence**: every HSS `x₀` satisfies
`x₀ = S (sys.h x₀)`, `T (sys.h x₀) = sys.h x₀`, and the homogeneous auxiliary equation. -/
theorem IOSystem.transfer_fixedPt_of_isHomogeneousSteadyState [Nonempty Cell]
    (sys : IOSystem State Chan) {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS_uniq : ∀ u x, sys.f x u = 0 → x = S u) (hT : ∀ u, T u = sys.h (S u))
    {x₀ : State → ℝ} (hx₀ : sys.IsHomogeneousSteadyState W x₀) :
    x₀ = S (sys.h x₀) ∧ T (sys.h x₀) = sys.h x₀ ∧
      auxiliaryMap W T (homogeneousVec Cell (sys.h x₀)) = homogeneousVec Cell (sys.h x₀) := by
  have hxS : x₀ = S (sys.h x₀) :=
    hS_uniq (sys.h x₀) x₀ ((sys.isHomogeneousSteadyState_iff_f_eq_zero hW x₀).mp hx₀)
  have hTu : T (sys.h x₀) = sys.h x₀ := by rw [hT, ← hxS]
  exact ⟨hxS, hTu, by rw [auxiliaryMap_homogeneousVec hW, hTu]⟩

end SteadyStateCorrespondence

section ExistenceAndUniqueness

/-- **Brouwer fixed-point existence for bounded continuous transfer maps (`Pi` norm)**. -/
theorem exists_fixedPt_of_continuous_norm_le {Chan : Type*} [Fintype Chan]
    {T : (Chan → ℝ) → Chan → ℝ} (hT : Continuous T) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u, ‖T u‖ ≤ M) : ∃ u₀ : Chan → ℝ, ‖u₀‖ ≤ M ∧ T u₀ = u₀ := by
  have hmaps : Set.MapsTo T (Metric.closedBall 0 M) (Metric.closedBall 0 M) := by
    intro u _; rw [Metric.mem_closedBall, dist_zero_right]; exact hbound u
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : Chan → ℝ) hM
    ⟨hmaps.restrict T _ _, hT.continuousOn.mapsToRestrict hmaps⟩
  have hy_mem : y.1 ∈ Metric.closedBall (0 : Chan → ℝ) M := y.2
  rw [Metric.mem_closedBall, dist_zero_right] at hy_mem
  exact ⟨y.1, hy_mem, congrArg Subtype.val hy⟩

/-- **Brouwer fixed-point existence in the Euclidean `L²` ball `B_M`**. -/
theorem exists_fixedPt_of_continuous_euclideanNorm_le {Chan : Type*} [Fintype Chan]
    {T : (Chan → ℝ) → Chan → ℝ} (hT : Continuous T) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u, ‖(EuclideanSpace.equiv Chan ℝ).symm (T u)‖ ≤ M) :
    ∃ u₀ : Chan → ℝ, ‖(EuclideanSpace.equiv Chan ℝ).symm u₀‖ ≤ M ∧ T u₀ = u₀ := by
  let e := EuclideanSpace.equiv Chan ℝ
  let F : EuclideanSpace ℝ Chan → EuclideanSpace ℝ Chan := fun v ↦ e.symm (T (e v))
  have hF : Continuous F := e.symm.continuous.comp (hT.comp e.continuous)
  have hmaps : Set.MapsTo F (Metric.closedBall 0 M) (Metric.closedBall 0 M) := by
    intro v _; rw [Metric.mem_closedBall, dist_zero_right]; exact hbound (e v)
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℝ Chan) hM
    ⟨hmaps.restrict F _ _, hF.continuousOn.mapsToRestrict hmaps⟩
  have hy_mem : y.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ Chan) M := y.2
  rw [Metric.mem_closedBall, dist_zero_right] at hy_mem
  refine ⟨e y.1, ?_, by simpa [F] using congrArg e (congrArg Subtype.val hy)⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]; exact hy_mem

/-- **Existence of a homogeneous steady state for bounded continuous transfer maps**. -/
theorem IOSystem.exists_isHomogeneousSteadyState_of_bounded {Cell State Chan : Type*}
    [Fintype Cell] [Fintype Chan] [DecidableEq Chan] (sys : IOSystem State Chan)
    {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hT_eq : ∀ u, T u = sys.h (S u))
    (hT_cont : Continuous T) (hbound : ∃ M ≥ 0, ∀ u, ‖T u‖ ≤ M) :
    ∃ (u₀ : Chan → ℝ) (x₀ : State → ℝ),
      x₀ = S u₀ ∧ T u₀ = u₀ ∧ sys.IsHomogeneousSteadyState W x₀ := by
  obtain ⟨M, hM, hb⟩ := hbound
  obtain ⟨u₀, _, hu₀⟩ := exists_fixedPt_of_continuous_norm_le hT_cont hM hb
  exact ⟨u₀, S u₀, rfl, hu₀, sys.isHomogeneousSteadyState_of_transfer_fixedPt hW hS hT_eq hu₀⟩

/-- **Finite-dimensional intracellular root uniqueness via the mean value theorem**: on a convex
domain `X`, if `v ⬝ᵥ (Jf z *ᵥ v) ≠ 0` for all `z ∈ X` and `v ≠ 0`, `f(·, u₀) = 0` has at most one
root in `X`. -/
theorem IOSystem.eq_of_f_eq_zero_of_dotProduct_mulVec_ne_zero {State Chan : Type*}
    [Fintype State] (sys : IOSystem State Chan) {X : Set (State → ℝ)} (hX : Convex ℝ X)
    {u₀ : Chan → ℝ} {Jf : (State → ℝ) → Matrix State State ℝ}
    (hf : ∀ x ∈ X,
      HasFDerivAt (fun y ↦ sys.f y u₀) (LinearMap.toContinuousLinearMap (Jf x).mulVecLin) x)
    (hJf : ∀ z ∈ X, ∀ v : State → ℝ, v ≠ 0 → v ⬝ᵥ (Jf z *ᵥ v) ≠ 0)
    {x₁ x₂ : State → ℝ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (h₁ : sys.f x₁ u₀ = 0) (h₂ : sys.f x₂ u₀ = 0) : x₁ = x₂ := by
  by_contra hne
  have hv : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let z : ℝ → State → ℝ := fun t ↦ (1 - t) • x₁ + t • x₂
  have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ X := fun t ht ↦
    hX hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (x₂ - x₁) t := fun t ↦ by
    have hadd : HasDerivAt z ((0 - 1 : ℝ) • x₁ + (1 : ℝ) • x₂) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x₁).add
        ((hasDerivAt_id t).smul_const x₂)
    rwa [show (0 - 1 : ℝ) • x₁ + (1 : ℝ) • x₂ = x₂ - x₁ by
      ext s; simp [sub_eq_add_neg, add_comm]] at hadd
  let g : ℝ → ℝ := fun t ↦ (x₂ - x₁) ⬝ᵥ sys.f (z t) u₀
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((x₂ - x₁) ⬝ᵥ (Jf (z t) *ᵥ (x₂ - x₁))) t := fun t ht ↦ by
    have hcomp := (hf (z t) (hz_mem t ht)).comp_hasDerivAt t (hz_deriv t)
    have hcoord : ∀ s : State, HasDerivAt (fun τ ↦ (x₂ s - x₁ s) * sys.f (z τ) u₀ s)
        ((x₂ s - x₁ s) * (Jf (z t) *ᵥ (x₂ - x₁)) s) t := fun s ↦ by
      let pr : (State → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
      have hs : HasDerivAt (fun τ ↦ sys.f (z τ) u₀ s) ((Jf (z t) *ᵥ (x₂ - x₁)) s) t :=
        pr.hasFDerivAt.comp_hasDerivAt t hcomp
      exact hs.const_mul (x₂ s - x₁ s)
    simpa only [g, dotProduct, Pi.sub_apply] using HasDerivAt.fun_sum fun s _ ↦ hcoord s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht)
  have hg0 : g 0 = 0 := by simp [g, z, h₁]
  have hg1 : g 1 = 0 := by simp [g, z, h₂]
  rw [hg0, hg1, sub_self, zero_div] at hslope
  exact hJf (z c) (hz_mem c (Set.Ioo_subset_Icc_self hc)) (x₂ - x₁) hv hslope

/-- **Scalar (`Unique State`) intracellular root uniqueness under injective derivative**. -/
theorem IOSystem.eq_of_f_eq_zero_unique_state {State Chan : Type*} [Unique State]
    (sys : IOSystem State Chan) {X : Set (State → ℝ)} (hX : Convex ℝ X) {u₀ : Chan → ℝ}
    {Df : (State → ℝ) → (State → ℝ) →L[ℝ] (State → ℝ)}
    (hf : ∀ x ∈ X, HasFDerivAt (fun y ↦ sys.f y u₀) (Df x) x)
    (hDf : ∀ x ∈ X, Function.Injective (Df x))
    {x₁ x₂ : State → ℝ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (h₁ : sys.f x₁ u₀ = 0) (h₂ : sys.f x₂ u₀ = 0) : x₁ = x₂ := by
  let Jf : (State → ℝ) → Matrix State State ℝ := fun z ↦ Matrix.of fun i _ ↦ Df z (fun _ ↦ 1) i
  refine sys.eq_of_f_eq_zero_of_dotProduct_mulVec_ne_zero hX (Jf := Jf) ?_ ?_ hx₁ hx₂ h₁ h₂
  · intro x hx; convert hf x hx using 1; ext v i
    have hv : v = v default • fun _ : State ↦ (1 : ℝ) := by ext j; rw [Unique.eq_default j]; simp
    conv_rhs => rw [hv, map_smul]
    simp [Jf, Matrix.mulVec, dotProduct, Unique.eq_default i, mul_comm]
  · intro z hz v hv hdot
    simp only [Jf, Matrix.mulVec, dotProduct, Fintype.univ_ofSubsingleton, Unique.eq_default,
      Finset.sum_singleton, Matrix.of_apply] at hdot
    have hv0 : v default ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by rw [Unique.eq_default j]; exact h0)
    rcases mul_eq_zero.mp hdot with h0 | h0
    · exact hv0 h0
    · rcases mul_eq_zero.mp h0 with hDf0 | h0'
      · have hzero : Df z (fun _ ↦ 1) = Df z 0 := by
          ext j; rw [Unique.eq_default j, map_zero, Pi.zero_apply]; exact hDf0
        exact one_ne_zero (congr_fun (hDf z hz hzero) default)
      · exact hv0 h0'

/-- **Banach contraction uniqueness (`Pi` metric)** for `(k : ℝ) < 1`. -/
theorem existsUnique_fixedPt_of_lipschitzWith {Chan : Type*} [Fintype Chan]
    {T : (Chan → ℝ) → Chan → ℝ} {k : ℝ≥0} (hk : (k : ℝ) < 1) (hLip : LipschitzWith k T) :
    ∃! u₀ : Chan → ℝ, T u₀ = u₀ := by
  have hc : ContractingWith k T := ⟨NNReal.coe_lt_one.mp hk, hLip⟩
  exact ⟨hc.fixedPoint T, hc.fixedPoint_isFixedPt, fun y hy ↦ hc.fixedPoint_unique hy⟩

/-- **Banach contraction uniqueness in Euclidean `L²` norm** for `k ∈ [0, 1)`. -/
theorem existsUnique_fixedPt_of_euclideanLipschitz {Chan : Type*} [Fintype Chan]
    {T : (Chan → ℝ) → Chan → ℝ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hLip : ∀ u v : Chan → ℝ,
      ‖(EuclideanSpace.equiv Chan ℝ).symm (T u - T v)‖ ≤
        k * ‖(EuclideanSpace.equiv Chan ℝ).symm (u - v)‖) : ∃! u₀ : Chan → ℝ, T u₀ = u₀ := by
  let e := EuclideanSpace.equiv Chan ℝ
  let F : EuclideanSpace ℝ Chan → EuclideanSpace ℝ Chan := fun x ↦ e.symm (T (e x))
  have hFLip : LipschitzWith ⟨k, hk0⟩ F := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      show F x - F y = e.symm (T (e x) - T (e y)) by simp [F, map_sub],
      show x - y = e.symm (e x - e y) by simp [map_sub]]
    exact hLip (e x) (e y)
  have hc : ContractingWith ⟨k, hk0⟩ F := ⟨NNReal.coe_lt_one.mp hk1, hFLip⟩
  refine ⟨e (hc.fixedPoint F), by simpa [F] using congrArg e hc.fixedPoint_isFixedPt, fun u hu ↦ ?_⟩
  simpa using congrArg e (hc.fixedPoint_unique (show F (e.symm u) = e.symm u by simp [F, hu]))

/-- **Global uniqueness of the homogeneous steady state for Euclidean-contracting transfer
maps**. -/
theorem IOSystem.existsUnique_isHomogeneousSteadyState_of_euclideanLipschitz
    {Cell State Chan : Type*} [Fintype Cell] [Nonempty Cell] [Fintype Chan] [DecidableEq Chan]
    (sys : IOSystem State Chan) {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hS_uniq : ∀ u x, sys.f x u = 0 → x = S u)
    (hT : ∀ u, T u = sys.h (S u)) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hLip : ∀ u v : Chan → ℝ,
      ‖(EuclideanSpace.equiv Chan ℝ).symm (T u - T v)‖ ≤
        k * ‖(EuclideanSpace.equiv Chan ℝ).symm (u - v)‖) :
    ∃! x₀ : State → ℝ, sys.IsHomogeneousSteadyState W x₀ := by
  obtain ⟨u₀, hu₀_fix, hu₀_uniq⟩ := existsUnique_fixedPt_of_euclideanLipschitz hk0 hk1 hLip
  refine ⟨S u₀, sys.isHomogeneousSteadyState_of_transfer_fixedPt hW hS hT hu₀_fix, fun x' hx' ↦ ?_⟩
  obtain ⟨hx'S, hTu', _⟩ := sys.transfer_fixedPt_of_isHomogeneousSteadyState hW hS_uniq hT hx'
  rw [hx'S, hu₀_uniq (sys.h x') hTu']

end ExistenceAndUniqueness

/-! ### 4. Competitive transfer sign patterns and equitable bilayer quotient definitions -/

section CompetitiveAndQuotientDefs

/-- Checkerboard competitive sign pattern `\mathcal{S}_1` with irreducible `|K|`. -/
def HasSignPatternS1 {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i j : Fin r, (-1 : ℝ) ^ (i.val + j.val) * K i j ≤ 0) ∧ (K.map abs).IsIrreducible
theorem hasSignPatternS1_def {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) : HasSignPatternS1 K ↔
    (∀ i j : Fin r, (-1 : ℝ) ^ (i.val + j.val) * K i j ≤ 0) ∧ (K.map abs).IsIrreducible := by rfl
@[simp] theorem hasSignPatternS1_iff {r : ℕ} {K : Matrix (Fin r) (Fin r) ℝ} : HasSignPatternS1 K ↔
    (∀ i j : Fin r, (-1 : ℝ) ^ (i.val + j.val) * K i j ≤ 0) ∧ (K.map abs).IsIrreducible := by rfl

/-- Uniformly non-positive competitive sign pattern `\mathcal{S}_2` with `-K` irreducible. -/
def HasSignPatternS2 {Chan : Type*} (K : Matrix Chan Chan ℝ) : Prop :=
  (∀ i j : Chan, K i j ≤ 0) ∧ (-K).IsIrreducible
theorem hasSignPatternS2_def {Chan : Type*} (K : Matrix Chan Chan ℝ) :
    HasSignPatternS2 K ↔ (∀ i j : Chan, K i j ≤ 0) ∧ (-K).IsIrreducible := by rfl
@[simp] theorem hasSignPatternS2_iff {Chan : Type*} {K : Matrix Chan Chan ℝ} :
    HasSignPatternS2 K ↔ (∀ i j : Chan, K i j ≤ 0) ∧ (-K).IsIrreducible := by rfl

/-- Competitive transfer assumption (A1): uniform `HasSignPatternS1` or `HasSignPatternS2`. -/
def IsCompetitiveTransfer {r : ℕ} (DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (U : Set (Fin r → ℝ)) : Prop :=
  (∀ u ∈ U, HasSignPatternS1 (DT u)) ∨ (∀ u ∈ U, HasSignPatternS2 (DT u))
theorem isCompetitiveTransfer_def {r : ℕ} (DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (U : Set (Fin r → ℝ)) : IsCompetitiveTransfer DT U ↔
      (∀ u ∈ U, HasSignPatternS1 (DT u)) ∨ (∀ u ∈ U, HasSignPatternS2 (DT u)) := by rfl
@[simp] theorem isCompetitiveTransfer_iff {r : ℕ} {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    {U : Set (Fin r → ℝ)} : IsCompetitiveTransfer DT U ↔
      (∀ u ∈ U, HasSignPatternS1 (DT u)) ∨ (∀ u ∈ U, HasSignPatternS2 (DT u)) := by rfl

/-- Alternating channel sign reflection matrix `diag((-1)^1, ..., (-1)^r)` on `Fin r`. -/
def altSignDiag (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i : Fin r ↦ (-1 : ℝ) ^ (i.val + 1)
theorem altSignDiag_def (r : ℕ) :
    altSignDiag r = Matrix.diagonal fun i : Fin r ↦ (-1 : ℝ) ^ (i.val + 1) := by rfl
@[simp] theorem altSignDiag_apply (r : ℕ) (i j : Fin r) :
    altSignDiag r i j = if i = j then (-1 : ℝ) ^ (i.val + 1) else 0 := by
  simp [altSignDiag_def, Matrix.diagonal_apply]

/-- Canonical two-layer partition `\pi_2 : L₁ ⊕ L₂ → Fin 2` mapping `L₁` to `0` and `L₂` to `1`. -/
def bilayerPartition {L₁ L₂ : Type*} : L₁ ⊕ L₂ → Fin 2 :=
  fun u ↦ Sum.casesOn u (fun _ ↦ 0) (fun _ ↦ 1)
theorem bilayerPartition_def {L₁ L₂ : Type*} : (bilayerPartition : L₁ ⊕ L₂ → Fin 2) =
    fun u ↦ Sum.casesOn u (fun _ ↦ 0) (fun _ ↦ 1) := by rfl
@[simp] theorem bilayerPartition_inl {L₁ L₂ : Type*} (x : L₁) :
    bilayerPartition (L₂ := L₂) (Sum.inl x) = 0 := by rfl
@[simp] theorem bilayerPartition_inr {L₁ L₂ : Type*} (y : L₂) :
    bilayerPartition (L₁ := L₁) (Sum.inr y) = 1 := by rfl

/-- Reduced `2 × 2` row-stochastic bilayer quotient matrix `[[a, 1 - a], [1 - b, b]]`. -/
def reducedBilayerMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, 1 - a], ![1 - b, b]]
theorem reducedBilayerMatrix_def (a b : ℝ) :
    reducedBilayerMatrix a b = Matrix.of ![![a, 1 - a], ![1 - b, b]] := by rfl
@[simp] theorem reducedBilayerMatrix_zero_zero (a b : ℝ) :
    reducedBilayerMatrix a b 0 0 = a := by rfl
@[simp] theorem reducedBilayerMatrix_zero_one (a b : ℝ) :
    reducedBilayerMatrix a b 0 1 = 1 - a := by rfl
@[simp] theorem reducedBilayerMatrix_one_zero (a b : ℝ) :
    reducedBilayerMatrix a b 1 0 = 1 - b := by rfl
@[simp] theorem reducedBilayerMatrix_one_one (a b : ℝ) :
    reducedBilayerMatrix a b 1 1 = b := by rfl

/-- Normalized intralayer weight fraction `(n₁ * w₁) / (n₁ * w₁ + n₂ * w₂)`. -/
noncomputable def polarityFraction (n₁ n₂ : ℕ) (w₁ w₂ : ℝ) : ℝ :=
  (n₁ * w₁) / (n₁ * w₁ + n₂ * w₂)
theorem polarityFraction_def (n₁ n₂ : ℕ) (w₁ w₂ : ℝ) :
    polarityFraction n₁ n₂ w₁ w₂ = (n₁ * w₁) / (n₁ * w₁ + n₂ * w₂) := by rfl

/-- Polarity-dependent second eigenvalue `a + b - 1` of `reducedBilayerMatrix a b`. -/
def laminarEigenvalue (a b : ℝ) : ℝ := a + b - 1
theorem laminarEigenvalue_def (a b : ℝ) : laminarEigenvalue a b = a + b - 1 := by rfl

/-- Diagonal matrix `\overline{\Lambda}_2 = diag_k (a_k + b_k - 1)` across channels `k : Chan`. -/
def laminarDiag {Chan : Type*} [DecidableEq Chan] (a b : Chan → ℝ) : Matrix Chan Chan ℝ :=
  Matrix.diagonal fun k ↦ laminarEigenvalue (a k) (b k)
theorem laminarDiag_def {Chan : Type*} [DecidableEq Chan] (a b : Chan → ℝ) :
    laminarDiag a b = Matrix.diagonal fun k ↦ laminarEigenvalue (a k) (b k) := by rfl
@[simp] theorem laminarDiag_apply {Chan : Type*} [DecidableEq Chan] (a b : Chan → ℝ) (i j : Chan) :
    laminarDiag a b i j = if i = j then a i + b i - 1 else 0 := by
  simp [laminarDiag_def, laminarEigenvalue_def, Matrix.diagonal_apply]

/-- Reduced interwoven interconnection matrix `\overline{P} = ∑ k, \overline{W}_k ⊗ₖ D_k`. -/
def reducedInterwovenMatrix {Chan : Type*} [Fintype Chan] [DecidableEq Chan] (a b : Chan → ℝ) :
    Matrix (Fin 2 × Chan) (Fin 2 × Chan) ℝ :=
  interwovenMatrix fun k ↦ reducedBilayerMatrix (a k) (b k)
theorem reducedInterwovenMatrix_def {Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (a b : Chan → ℝ) : reducedInterwovenMatrix a b =
      interwovenMatrix fun k ↦ reducedBilayerMatrix (a k) (b k) := by rfl
@[simp] theorem reducedInterwovenMatrix_apply {Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (a b : Chan → ℝ) (p q : Fin 2 × Chan) : reducedInterwovenMatrix a b p q =
      if p.2 = q.2 then reducedBilayerMatrix (a p.2) (b p.2) p.1 q.1 else 0 := by
  simp [reducedInterwovenMatrix_def]

/-- Quotient two-cell competitive-to-cooperative sign matrix `diag(-1, 1)` on `Fin 2`. -/
def laminarSignSmall : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
theorem laminarSignSmall_def : laminarSignSmall = Matrix.diagonal ![-1, 1] := by rfl
@[simp] theorem laminarSignSmall_apply (i j : Fin 2) :
    laminarSignSmall i j = if i = j then (![-1, 1] : Fin 2 → ℝ) i else 0 := by
  simp [laminarSignSmall_def, Matrix.diagonal_apply]

/-- Large-scale bilayer sign orientation matrix `diag(1_{L₁}, -1_{L₂})` on `L₁ ⊕ L₂`. -/
def bilayerSignDiag (L₁ L₂ : Type*) [DecidableEq L₁] [DecidableEq L₂] :
    Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ :=
  Matrix.diagonal fun u ↦ Sum.casesOn u (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
theorem bilayerSignDiag_def (L₁ L₂ : Type*) [DecidableEq L₁] [DecidableEq L₂] :
    bilayerSignDiag L₁ L₂ =
      Matrix.diagonal fun u ↦ Sum.casesOn u (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) := by rfl
@[simp] theorem bilayerSignDiag_apply (L₁ L₂ : Type*) [DecidableEq L₁] [DecidableEq L₂]
    (u v : L₁ ⊕ L₂) : bilayerSignDiag L₁ L₂ u v =
      if u = v then Sum.casesOn u (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) else 0 := by
  simp [bilayerSignDiag_def, Matrix.diagonal_apply]

/-- Partition indicator lifting matrix `L : Matrix (L₁ ⊕ L₂) (Fin 2) ℝ` for `bilayerPartition`. -/
def bilayerLiftMatrix (L₁ L₂ : Type*) : Matrix (L₁ ⊕ L₂) (Fin 2) ℝ :=
  Matrix.of fun u c ↦ Sum.casesOn u (fun _ ↦ if c = 0 then 1 else 0)
    (fun _ ↦ if c = 1 then 1 else 0)
theorem bilayerLiftMatrix_def (L₁ L₂ : Type*) : bilayerLiftMatrix L₁ L₂ =
    Matrix.of fun u c ↦ Sum.casesOn u (fun _ ↦ if c = 0 then 1 else 0)
      (fun _ ↦ if c = 1 then 1 else 0) := by rfl
@[simp] theorem bilayerLiftMatrix_inl (L₁ L₂ : Type*) (x : L₁) (c : Fin 2) :
    bilayerLiftMatrix L₁ L₂ (Sum.inl x) c = if c = 0 then 1 else 0 := by rfl
@[simp] theorem bilayerLiftMatrix_inr (L₁ L₂ : Type*) (y : L₂) (c : Fin 2) :
    bilayerLiftMatrix L₁ L₂ (Sum.inr y) c = if c = 1 then 1 else 0 := by rfl
@[simp] theorem bilayerLiftMatrix_mulVec (L₁ L₂ : Type*) (v : Fin 2 → ℝ) :
    bilayerLiftMatrix L₁ L₂ *ᵥ v = v ∘ bilayerPartition := by
  ext (x | y) <;> simp [Matrix.mulVec, dotProduct]

end CompetitiveAndQuotientDefs

end Papers.arxiv_2209_06753
