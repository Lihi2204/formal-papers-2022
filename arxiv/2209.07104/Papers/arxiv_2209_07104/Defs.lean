module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Kong, Salah Sukkarieh, Travis J.
   Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, "Identifiability Analysis of Noise
   Covariances for LTI Stochastic Systems with Unknown Inputs", arXiv:2209.07104,
   https://arxiv.org/abs/2209.07104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions, Stochastic Realization, and Autocovariance Identities (`arXiv:2209.07104`)

This module defines the discrete-time linear time-invariant (LTI) stochastic plant with arbitrary
unknown inputs, the single-step measurement difference construction, real probability-space
second-order white-noise realizations, exact lag-0, lag-1, and lag-`≥ 2` autocovariance identities,
the four unknown-input decoupling cases, and the Kronecker least-squares design matrices from
Sections II–III of He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, and
Wei Xing Zheng, *Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with
Unknown Inputs* (`arXiv:2209.07104`, `NCI_TAC_V3.tex`).

## Main declarations

- **Plant model and trajectories**:
  `IsAdmissiblePlant`, `plantState`, `plantOutput`.
- **Single-step measurement difference and decoupling**:
  `leftPseudoInv`, `isUnit_transpose_mul_self_of_rank_eq_card`, `leftPseudoInv_mul_self`,
  `leftPseudoInv_eq_pinv`, `decouplingMat`, `rawMeasDiff`, `decoupledMeasDiff`,
  `plantOutput_succ`, `plantState_eq_leftPseudoInv`, `rawMeasDiff_plantOutput`,
  `decoupledMeasDiff_plantOutput_of_mul_eq_zero`.
- **Second-order stochastic autocovariance identities**:
  `autoCovZero`, `autoCovOne`, `memLp_decoupledMeasDiff`,
  `vecMean_decoupledMeasDiff_eq_zero`, `vecCov_decoupledMeasDiff`,
  `integral_decoupledMeasDiff_mul_self`, `vecCrossCov_decoupledMeasDiff_succ`,
  `integral_decoupledMeasDiff_succ_mul`, `vecCrossCov_decoupledMeasDiff_add_of_two_le`,
  `integral_decoupledMeasDiff_add_mul_of_two_le`, `fromRows_autoCov_eq`,
  `exists_secondOrderRealization_stationary`.
- **Four cases and vanishing of case (d)**:
  `IsCaseA`, `IsCaseB`, `IsCaseC`, `IsCaseD`, `isCase_exhaustive`, `eq_zero_of_isCaseD`.
- **Design matrices and sample autocovariances**:
  `kronBar`, `kronBar_def`, `calA₁`, `calA₁_def`, `calA₂`, `calA₂_def`, `designMat`,
  `designMat_def`, `designMatQ`, `designMatQ_def`, `designMatR`, `designMatR_def`, `kmMatrix`,
  `kmMatrix_def`, `sampleAutoCovZero`, `sampleAutoCovZero_def`, `sampleAutoCovOne`,
  `sampleAutoCovOne_def`, `vec_autoCovZero`, `vec_autoCovOne`, `designMat_mulVec_vec`,
  `designMatQ_mulVec_vec`, `designMatR_mulVec_vec`, `isDetectable_of_rank_eq_card`.

## Source correspondence

All references are to `NCI_TAC_V3.tex`:
- Section II (`\label{plant}`, lines 250–269): `IsAdmissiblePlant`, `plantState`, `plantOutput`.
- Section III.A (`\label{output}`, lines 365–448):
  `leftPseudoInv`, `decouplingMat`, `rawMeasDiff`, `decoupledMeasDiff`, `IsCaseA`–`IsCaseD`,
  `eq_zero_of_isCaseD`.
- Section III.B–D (`\label{final_time}`, lines 585–1034):
  `autoCovZero`, `autoCovOne`, `kronBar`, `calA₁`, `calA₂`, `designMat`, `designMatQ`,
  `designMatR`, `kmMatrix`, `sampleAutoCovZero`, `sampleAutoCovOne`, `designMat_mulVec_vec`,
  `designMatQ_mulVec_vec`, `designMatR_mulVec_vec`.

## Formalization Notes

None in the definitions and autocovariance identities of this module. For statement discrepancies
in downstream propositions, see `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Kronecker Matrix

namespace Papers.arxiv_2209_07104

/-! ### 1. Standing plant assumptions and stochastic state-space trajectories -/

section PlantModel

/-- Standing structural assumptions on the discrete-time LTI plant: `(A, C)` is
detectable, `|g| ≤ |n|`, and the process-noise shaping matrix `G` has full column rank `|g|`. -/
def IsAdmissiblePlant {n g p : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype p]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) : Prop :=
  Matrix.IsDetectable A C ∧ Fintype.card g ≤ Fintype.card n ∧ G.rank = Fintype.card g

/-- Definitional unfolding of `IsAdmissiblePlant`. -/
theorem isAdmissiblePlant_def {n g p : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype p]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) :
    IsAdmissiblePlant A G C =
      (Matrix.IsDetectable A C ∧ Fintype.card g ≤ Fintype.card n ∧ G.rank = Fintype.card g) := rfl

/-- Characterization of `IsAdmissiblePlant`. -/
@[simp, grind =]
theorem isAdmissiblePlant_iff {n g p : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype p]
    {A : Matrix n n ℝ} {G : Matrix n g ℝ} {C : Matrix p n ℝ} :
    IsAdmissiblePlant A G C ↔
      Matrix.IsDetectable A C ∧ Fintype.card g ≤ Fintype.card n ∧ G.rank = Fintype.card g := Iff.rfl

section PlantTrajectories

variable {n q g p Ω : Type*} [Fintype n] [Fintype q] [Fintype g]

/-- State trajectory $x_k(\omega)$ of the discrete-time LTI stochastic plant
$x_{k+1} = A x_k + B d_k + G w_k$. -/
def plantState (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (d : ℕ → q → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) : ℕ → Ω → n → ℝ :=
  stateTrajectory (fun _ ↦ A) (fun _ ↦ B) d (fun _ ↦ G) x₀ w

/-- Definitional unfolding of `plantState`. -/
theorem plantState_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (d : ℕ → q → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) :
    plantState A B G d x₀ w = stateTrajectory (fun _ ↦ A) (fun _ ↦ B) d (fun _ ↦ G) x₀ w := rfl

/-- Initial state `plantState A B G d x₀ w 0 = x₀`. -/
@[simp, grind =]
theorem plantState_zero (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (d : ℕ → q → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) :
    plantState A B G d x₀ w 0 = x₀ := rfl

/-- One-step state update $x_{k+1}(\omega) = A x_k(\omega) + B d_k + G w_k(\omega)$. -/
@[simp, grind =]
theorem plantState_succ (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (d : ℕ → q → ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) (k : ℕ) (ω : Ω) :
    plantState A B G d x₀ w (k + 1) ω =
      A *ᵥ plantState A B G d x₀ w k ω + B *ᵥ d k + G *ᵥ w k ω := rfl

/-- Output process $y_k(\omega) = C x_k(\omega) + D d_k + v_k(\omega)$. -/
def plantOutput (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ)
    (v : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) : p → ℝ :=
  C *ᵥ plantState A B G d x₀ w k ω + D *ᵥ d k + v k ω

/-- Definitional unfolding of `plantOutput`. -/
theorem plantOutput_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    plantOutput A B G C D d x₀ w v k ω =
      C *ᵥ plantState A B G d x₀ w k ω + D *ᵥ d k + v k ω := rfl

/-- Pointwise formula for `plantOutput`. -/
@[simp, grind =]
theorem plantOutput_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    plantOutput A B G C D d x₀ w v k ω =
      C *ᵥ plantState A B G d x₀ w k ω + D *ᵥ d k + v k ω := rfl

/-- One-step output expansion:
$y_{k+1} = C A x_k + C B d_k + C G w_k + D d_{k+1} + v_{k+1}$. -/
theorem plantOutput_succ (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    plantOutput A B G C D d x₀ w v (k + 1) ω =
      (C * A) *ᵥ plantState A B G d x₀ w k ω + (C * B) *ᵥ d k + (C * G) *ᵥ w k ω +
        D *ᵥ d (k + 1) + v (k + 1) ω := by
  simp only [plantOutput_apply, plantState_succ, mulVec_add, mulVec_mulVec]

end PlantTrajectories

end PlantModel

/-! ### 2. Left pseudoinverse `M`, decoupling matrix `H`, and measurement differences -/

section DecouplingSetup

section LeftPseudoInv

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Left pseudoinverse $M = (C^\top C)^{-1} C^\top$. When `C` has full column rank,
`Cᵀ * C` is invertible and `leftPseudoInv C * C = 1`. -/
noncomputable def leftPseudoInv (C : Matrix p n ℝ) : Matrix n p ℝ :=
  (Cᵀ * C)⁻¹ * Cᵀ

/-- Definitional unfolding of `leftPseudoInv`. -/
theorem leftPseudoInv_def (C : Matrix p n ℝ) :
    leftPseudoInv C = (Cᵀ * C)⁻¹ * Cᵀ := rfl

/-- Entrywise evaluation of `leftPseudoInv`. -/
@[simp, grind =]
theorem leftPseudoInv_apply (C : Matrix p n ℝ) (i : n) (j : p) :
    leftPseudoInv C i j = ((Cᵀ * C)⁻¹ * Cᵀ) i j := rfl

/-- When `C : Matrix p n ℝ` has full column rank `|n|`, its Gram matrix `Cᵀ * C` is invertible. -/
theorem isUnit_transpose_mul_self_of_rank_eq_card {C : Matrix p n ℝ}
    (hC : C.rank = Fintype.card n) : IsUnit (Cᵀ * C) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card C).mpr hC

/-- When `C : Matrix p n ℝ` has full column rank `|n|`, `leftPseudoInv C * C = 1`. -/
theorem leftPseudoInv_mul_self {C : Matrix p n ℝ} (hC : C.rank = Fintype.card n) :
    leftPseudoInv C * C = 1 := by
  rw [leftPseudoInv_def, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Cᵀ * C)
    ((isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq_card hC))

/-- When `C : Matrix p n ℝ` has full column rank `|n|`, `leftPseudoInv C` coincides with the
canonical Moore–Penrose pseudoinverse `Matrix.pinv C`. -/
theorem leftPseudoInv_eq_pinv {C : Matrix p n ℝ} (hC : C.rank = Fintype.card n) :
    leftPseudoInv C = Matrix.pinv C := by
  have hinj : Function.Injective C.mulVec := (rank_eq_card_iff_mulVec_injective C).mp hC
  simpa only [leftPseudoInv_def, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.pinv_eq_of_mulVec_injective hinj).symm

/-- Unknown-input decoupling matrix $H = [C(B - A M D),\, D] \in \mathbb{R}^{p \times 2q}$. -/
noncomputable def decouplingMat {q : Type*} (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Matrix p (q ⊕ q) ℝ :=
  Matrix.fromCols (C * (B - A * leftPseudoInv C * D)) D

/-- Definitional unfolding of `decouplingMat`. -/
theorem decouplingMat_def {q : Type*} (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    decouplingMat A B C D = Matrix.fromCols (C * (B - A * leftPseudoInv C * D)) D := rfl

/-- Left-block column evaluation of `decouplingMat`. -/
@[simp, grind =]
theorem decouplingMat_apply_inl {q : Type*} (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (i : p) (j : q) :
    decouplingMat A B C D i (Sum.inl j) = (C * (B - A * leftPseudoInv C * D)) i j := rfl

/-- Right-block column evaluation of `decouplingMat`. -/
@[simp, grind =]
theorem decouplingMat_apply_inr {q : Type*} (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (i : p) (j : q) :
    decouplingMat A B C D i (Sum.inr j) = D i j := rfl

/-- Splitting the decoupling equation $K H = 0$ into its two block
equations $K C (B - A M D) = 0$ and $K D = 0$. -/
theorem mul_decouplingMat_eq_zero_iff {q r : Type*} {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ} {K : Matrix r p ℝ} :
    K * decouplingMat A B C D = 0 ↔
      K * (C * (B - A * leftPseudoInv C * D)) = 0 ∧ K * D = 0 := by
  rw [decouplingMat_def, mul_fromCols]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j; simpa using congrFun (congrFun h i) (Sum.inl j)
    · ext i j; simpa using congrFun (congrFun h i) (Sum.inr j)
  · rintro ⟨h1, h2⟩
    ext i (j | j)
    · simpa using congrFun (congrFun h1 i) j
    · simpa using congrFun (congrFun h2 i) j

/-- Single-step measurement difference $\overline{z}_k = y_{k+1} - C A M y_k$. -/
noncomputable def rawMeasDiff (A : Matrix n n ℝ) (C : Matrix p n ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : p → ℝ :=
  y (k + 1) - (C * A * leftPseudoInv C) *ᵥ y k

/-- Definitional unfolding of `rawMeasDiff`. -/
theorem rawMeasDiff_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    rawMeasDiff A C y k = y (k + 1) - (C * A * leftPseudoInv C) *ᵥ y k := rfl

/-- Evaluation of `rawMeasDiff`. -/
@[simp, grind =]
theorem rawMeasDiff_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    rawMeasDiff A C y k = y (k + 1) - (C * A * leftPseudoInv C) *ᵥ y k := rfl

/-- Decoupled measurement difference $z_k = K \overline{z}_k = K(y_{k+1} - C A M y_k)$. -/
noncomputable def decoupledMeasDiff {r : Type*} (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (y : ℕ → p → ℝ) (k : ℕ) : r → ℝ :=
  K *ᵥ rawMeasDiff A C y k

/-- Definitional unfolding of `decoupledMeasDiff`. -/
theorem decoupledMeasDiff_def {r : Type*} (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    decoupledMeasDiff A C K y k = K *ᵥ rawMeasDiff A C y k := rfl

/-- Evaluation of `decoupledMeasDiff`. -/
@[simp, grind =]
theorem decoupledMeasDiff_apply {r : Type*} (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    decoupledMeasDiff A C K y k = K *ᵥ rawMeasDiff A C y k := rfl

end LeftPseudoInv

section PathwiseDecoupling

variable {n q g p r Ω : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype g] [Fintype p]

/-- Exact state reconstruction: when `C` has full column rank,
$x_k = M y_k - M D d_k - M v_k$. -/
theorem plantState_eq_leftPseudoInv (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    {C : Matrix p n ℝ} (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ) (hC : C.rank = Fintype.card n) (k : ℕ) (ω : Ω) :
    plantState A B G d x₀ w k ω =
      leftPseudoInv C *ᵥ plantOutput A B G C D d x₀ w v k ω -
        (leftPseudoInv C * D) *ᵥ d k - leftPseudoInv C *ᵥ v k ω := by
  rw [plantOutput_apply, mulVec_add, mulVec_add, mulVec_mulVec, leftPseudoInv_mul_self hC,
    one_mulVec, mulVec_mulVec]
  abel

/-- Exact pathwise expansion of $\overline{z}_k = y_{k+1} - C A M y_k$ along the plant
trajectories when `C` has full column rank. -/
theorem rawMeasDiff_plantOutput (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    {C : Matrix p n ℝ} (D : Matrix p q ℝ) (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ)
    (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ) (hC : C.rank = Fintype.card n) (k : ℕ) (ω : Ω) :
    rawMeasDiff A C (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k =
      (C * (B - A * leftPseudoInv C * D)) *ᵥ d k + D *ᵥ d (k + 1) +
        (C * G) *ᵥ w k ω + v (k + 1) ω - (C * A * leftPseudoInv C) *ᵥ v k ω := by
  rw [rawMeasDiff_apply, plantOutput_succ, plantOutput_apply, mulVec_add, mulVec_add]
  have hCAMC : (C * A * leftPseudoInv C) * C = C * A := by
    rw [Matrix.mul_assoc (C * A), leftPseudoInv_mul_self hC, Matrix.mul_one]
  have h1 : (C * A * leftPseudoInv C) *ᵥ (C *ᵥ plantState A B G d x₀ w k ω) =
      (C * A) *ᵥ plantState A B G d x₀ w k ω := by
    rw [mulVec_mulVec, hCAMC]
  have h2 : (C * (B - A * leftPseudoInv C * D)) *ᵥ d k =
      (C * B) *ᵥ d k - (C * A * leftPseudoInv C) *ᵥ (D *ᵥ d k) := by
    rw [Matrix.mul_sub, sub_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  abel

/-- Pathwise unknown-input decoupling: when `C`
has full column rank and `K * decouplingMat A B C D = 0`, the unknown input sequence `d` cancels
identically and $z_k = K C G w_k + K v_{k+1} - K C A M v_k$. -/
theorem decoupledMeasDiff_plantOutput_of_mul_eq_zero (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) {C : Matrix p n ℝ} (D : Matrix p q ℝ) {K : Matrix r p ℝ}
    (d : ℕ → q → ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ)
    (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0) (k : ℕ) (ω : Ω) :
    decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k =
      (K * C * G) *ᵥ w k ω + K *ᵥ v (k + 1) ω - (K * C * A * leftPseudoInv C) *ᵥ v k ω := by
  obtain ⟨hKCB, hKD⟩ := mul_decouplingMat_eq_zero_iff.mp hKH
  rw [decoupledMeasDiff_apply, rawMeasDiff_plantOutput A B G D d x₀ w v hC k ω]
  simp only [mulVec_sub, mulVec_add, mulVec_mulVec, hKCB, hKD, zero_mulVec, zero_add, add_zero]
  simp only [Matrix.mul_assoc]

end PathwiseDecoupling

end DecouplingSetup

/-! ### 3. Vector cross-covariance and exact lag-0, lag-1, lag-`≥ 2` autocovariances -/

section Autocovariances

section CrossCovAPI

variable {Ω ι ι' κ κ' : Type*} [MeasurableSpace Ω]

private theorem vecCrossCov_eq_integral_of_vecMean_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXm : vecMean P X = 0) (hYm : vecMean P Y = 0)
    (i : ι) (j : κ) :
    vecCrossCov P X Y i j = ∫ ω, X ω i * Y ω j ∂P := by
  rw [vecCrossCov_apply, covariance_eq_sub (hX i) (hY j)]
  have hxi : ∫ ω, X ω i ∂P = 0 := by simpa [vecMean_apply] using congrFun hXm i
  have hyj : ∫ ω, Y ω j ∂P = 0 := by simpa [vecMean_apply] using congrFun hYm j
  simp [Pi.mul_apply, hxi, hyj]

private theorem vecCrossCov_add_left {P : Measure Ω} [IsFiniteMeasure P] {X₁ X₂ : Ω → ι → ℝ}
    {Y : Ω → κ → ℝ} (h₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P)
    (h₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ X₁ ω + X₂ ω) Y = vecCrossCov P X₁ Y + vecCrossCov P X₂ Y := by
  ext i j
  exact covariance_add_left (h₁ i) (h₂ i) (hY j)

private theorem vecCrossCov_add_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    {Y₁ Y₂ : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (h₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 P) (h₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 P) :
    vecCrossCov P X (fun ω ↦ Y₁ ω + Y₂ ω) = vecCrossCov P X Y₁ + vecCrossCov P X Y₂ := by
  ext i j
  exact covariance_add_right (hX i) (h₁ j) (h₂ j)

private theorem vecCrossCov_sub_left {P : Measure Ω} [IsFiniteMeasure P] {X₁ X₂ : Ω → ι → ℝ}
    {Y : Ω → κ → ℝ} (h₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P)
    (h₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ X₁ ω - X₂ ω) Y = vecCrossCov P X₁ Y - vecCrossCov P X₂ Y := by
  ext i j
  exact covariance_fun_sub_left (h₁ i) (h₂ i) (hY j)

private theorem vecCrossCov_sub_right {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    {Y₁ Y₂ : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (h₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 P) (h₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 P) :
    vecCrossCov P X (fun ω ↦ Y₁ ω - Y₂ ω) = vecCrossCov P X Y₁ - vecCrossCov P X Y₂ := by
  ext i j
  exact covariance_fun_sub_right (hX i) (h₁ j) (h₂ j)

private theorem vecCrossCov_mulVec [Fintype ι] [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι' ι ℝ) (B : Matrix κ' κ ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ Y ω) = A * vecCrossCov P X Y * Bᵀ := by
  ext i' j'
  simp only [vecCrossCov_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [covariance_fun_sum_fun_sum (fun a ↦ (hX a).const_mul (A i' a))
    (fun b ↦ (hY b).const_mul (B j' b)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

end CrossCovAPI

section StationaryAutocovariance

section AutoCovDefs

variable {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype p]

/-- Theoretical lag-0 autocovariance matrix $S_0 = (K C G) Q (K C G)^\top + K R K^\top +
(K C A M) R (K C A M)^\top$. -/
noncomputable def autoCovZero (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) : Matrix r r ℝ :=
  (K * C * G) * Q * (K * C * G)ᵀ + K * R * Kᵀ +
    (K * C * A * leftPseudoInv C) * R * (K * C * A * leftPseudoInv C)ᵀ

/-- Definitional unfolding of `autoCovZero`. -/
theorem autoCovZero_def (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    autoCovZero A G C K Q R =
      (K * C * G) * Q * (K * C * G)ᵀ + K * R * Kᵀ +
        (K * C * A * leftPseudoInv C) * R * (K * C * A * leftPseudoInv C)ᵀ := rfl

/-- Entrywise evaluation of `autoCovZero`. -/
@[simp, grind =]
theorem autoCovZero_apply (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) (i j : r) :
    autoCovZero A G C K Q R i j =
      ((K * C * G) * Q * (K * C * G)ᵀ + K * R * Kᵀ +
        (K * C * A * leftPseudoInv C) * R * (K * C * A * leftPseudoInv C)ᵀ) i j := rfl

/-- Theoretical lag-1 autocovariance matrix $S_1 = -(K C A M) R K^\top$. -/
noncomputable def autoCovOne (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (R : Matrix p p ℝ) : Matrix r r ℝ :=
  -(K * C * A * leftPseudoInv C) * R * Kᵀ

/-- Definitional unfolding of `autoCovOne`. -/
theorem autoCovOne_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (R : Matrix p p ℝ) :
    autoCovOne A C K R = -(K * C * A * leftPseudoInv C) * R * Kᵀ := rfl

/-- Entrywise evaluation of `autoCovOne`. -/
@[simp, grind =]
theorem autoCovOne_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (R : Matrix p p ℝ) (i j : r) :
    autoCovOne A C K R i j = (-(K * C * A * leftPseudoInv C) * R * Kᵀ) i j := rfl

/-- Stacked autocovariance factorization:
$\begin{bmatrix} S_0 \\ S_1 \end{bmatrix}
 = \begin{bmatrix} K C G \\ 0 \end{bmatrix} Q (K C G)^\top
 + \begin{bmatrix} K \\ -K C A M \end{bmatrix} R K^\top
 + \begin{bmatrix} K C A M \\ 0 \end{bmatrix} R (K C A M)^\top$. -/
theorem fromRows_autoCov_eq (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    Matrix.fromRows (autoCovZero A G C K Q R) (autoCovOne A C K R) =
      Matrix.fromRows (K * C * G) 0 * Q * (K * C * G)ᵀ +
        Matrix.fromRows K (-(K * C * A * leftPseudoInv C)) * R * Kᵀ +
        Matrix.fromRows (K * C * A * leftPseudoInv C) 0 * R *
          (K * C * A * leftPseudoInv C)ᵀ := by
  ext (i | i) j <;>
    simp [autoCovZero_def, autoCovOne_def, fromRows_mul, Matrix.zero_mul]

end AutoCovDefs

section RealizationMoments

variable {n q g p r Ω : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype g] [Fintype p]
  [MeasurableSpace Ω]

/-- Under a second-order white-noise realization and decoupling condition `K * H = 0`, the
decoupled measurement difference `z_k` belongs coordinatewise to $L^2(P)$. -/
theorem memLp_decoupledMeasDiff {P : Measure Ω} (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ} (D : Matrix p q ℝ)
    {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) (i : r) :
    MemLp (fun ω ↦ decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k i)
      2 P := by
  have hfun : (fun ω ↦ decoupledMeasDiff A C K
        (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k i) =
      fun ω ↦ (((K * C * G) *ᵥ w k ω + K *ᵥ v (k + 1) ω) -
        (K * C * A * leftPseudoInv C) *ᵥ v k ω) i :=
    funext fun ω ↦
      congrFun (decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH k ω) i
  rw [hfun]
  exact ((memLp_mulVec (K * C * G) (hSO.2.1 k) i).add (memLp_mulVec K (hSO.2.2.1 (k + 1)) i)).sub
    (memLp_mulVec (K * C * A * leftPseudoInv C) (hSO.2.2.1 k) i)

/-- Under a second-order white-noise realization and decoupling condition `K * H = 0`, the
decoupled measurement difference `z_k` has zero mean. -/
theorem vecMean_decoupledMeasDiff_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) :
    vecMean P (fun ω ↦ decoupledMeasDiff A C K
      (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) = 0 := by
  let X₁ : Ω → r → ℝ := fun ω ↦ (K * C * G) *ᵥ w k ω
  let X₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + 1) ω
  let X₃ : Ω → r → ℝ := fun ω ↦ (K * C * A * leftPseudoInv C) *ᵥ v k ω
  have hfun : (fun ω ↦ decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) =
      fun ω ↦ (X₁ ω + X₂ ω) - X₃ ω :=
    funext fun ω ↦ decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH k ω
  rw [hfun]
  have hw_int : ∀ i, Integrable (fun ω ↦ w k ω i) P :=
    fun i ↦ (hSO.2.1 k i).integrable one_le_two
  have hv1_int : ∀ i, Integrable (fun ω ↦ v (k + 1) ω i) P :=
    fun i ↦ (hSO.2.2.1 (k + 1) i).integrable one_le_two
  have hv0_int : ∀ i, Integrable (fun ω ↦ v k ω i) P :=
    fun i ↦ (hSO.2.2.1 k i).integrable one_le_two
  have ht1 : ∀ i, Integrable (fun ω ↦ X₁ ω i) P :=
    fun i ↦ (memLp_mulVec (K * C * G) (hSO.2.1 k) i).integrable one_le_two
  have ht2 : ∀ i, Integrable (fun ω ↦ X₂ ω i) P :=
    fun i ↦ (memLp_mulVec K (hSO.2.2.1 (k + 1)) i).integrable one_le_two
  have ht12 : ∀ i, Integrable (fun ω ↦ (X₁ ω + X₂ ω) i) P := fun i ↦ (ht1 i).add (ht2 i)
  have ht3 : ∀ i, Integrable (fun ω ↦ X₃ ω i) P :=
    fun i ↦ (memLp_mulVec (K * C * A * leftPseudoInv C) (hSO.2.2.1 k) i).integrable one_le_two
  rw [vecMean_sub ht12 ht3, vecMean_add ht1 ht2]
  dsimp only [X₁, X₂, X₃]
  rw [vecMean_mulVec (K * C * G) hw_int, vecMean_mulVec K hv1_int,
    vecMean_mulVec (K * C * A * leftPseudoInv C) hv0_int,
    hSO.2.2.2.2.1 k, hSO.2.2.2.2.2.1 (k + 1), hSO.2.2.2.2.2.1 k]
  simp

/-- Exact lag-0 autocovariance: under a second-order white-noise realization
and `K * H = 0`, $\mathrm{Cov}_P(z_k) = S_0$. -/
theorem vecCov_decoupledMeasDiff {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ} (D : Matrix p q ℝ)
    {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) :
    vecCov P (fun ω ↦ decoupledMeasDiff A C K
      (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) =
      autoCovZero A G C K Q R := by
  let X₁ : Ω → r → ℝ := fun ω ↦ (K * C * G) *ᵥ w k ω
  let X₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + 1) ω
  let X₃ : Ω → r → ℝ := fun ω ↦ (-(K * C * A * leftPseudoInv C)) *ᵥ v k ω
  have hfun : (fun ω ↦ decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) =
      fun ω ↦ (X₁ ω + X₂ ω) + X₃ ω := funext fun ω ↦ by
    rw [decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH k ω]
    simp [X₁, X₂, X₃, sub_eq_add_neg, Matrix.neg_mulVec]
  rw [hfun]
  have hL1 : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 P := memLp_mulVec (K * C * G) (hSO.2.1 k)
  have hL2 : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 P := memLp_mulVec K (hSO.2.2.1 (k + 1))
  have hL12 : ∀ i, MemLp (fun ω ↦ (X₁ ω + X₂ ω) i) 2 P := fun i ↦ (hL1 i).add (hL2 i)
  have hL3 : ∀ i, MemLp (fun ω ↦ X₃ ω i) 2 P :=
    memLp_mulVec (-(K * C * A * leftPseudoInv C)) (hSO.2.2.1 k)
  have h12 : IsVecUncorrelated P X₁ X₂ :=
    isVecUncorrelated_mulVec_right hL1 (hSO.2.2.1 (k + 1))
      (isVecUncorrelated_mulVec_left (hSO.2.1 k) (hSO.2.2.1 (k + 1))
        (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k (k + 1)) (K * C * G)) K
  have h13 : IsVecUncorrelated P X₁ X₃ :=
    isVecUncorrelated_mulVec_right hL1 (hSO.2.2.1 k)
      (isVecUncorrelated_mulVec_left (hSO.2.1 k) (hSO.2.2.1 k)
        (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k k) (K * C * G)) _
  have h23 : IsVecUncorrelated P X₂ X₃ :=
    isVecUncorrelated_mulVec_right hL2 (hSO.2.2.1 k)
      (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + 1)) (hSO.2.2.1 k)
        (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) k (by omega)) K) _
  have h12_3 : IsVecUncorrelated P (fun ω ↦ X₁ ω + X₂ ω) X₃ :=
    isVecUncorrelated_add_left hL1 hL2 hL3 h13 h23
  rw [vecCov_add_of_isVecUncorrelated hL12 hL3 h12_3,
    vecCov_add_of_isVecUncorrelated hL1 hL2 h12]
  dsimp only [X₁, X₂, X₃]
  rw [vecCov_mulVec (K * C * G) (hSO.2.1 k), vecCov_mulVec K (hSO.2.2.1 (k + 1)),
    vecCov_mulVec (-(K * C * A * leftPseudoInv C)) (hSO.2.2.1 k),
    hSO.2.2.2.2.2.2.2.1 k, hSO.2.2.2.2.2.2.2.2.1 (k + 1), hSO.2.2.2.2.2.2.2.2.1 k]
  simp [autoCovZero_def]

/-- Uncentered expectation form of lag-0 autocovariance:
$\mathbb{E}[z_k z_k^\top]_{ij} = (S_0)_{ij}$. -/
theorem integral_decoupledMeasDiff_mul_self {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) (i j : r) :
    ∫ ω, decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k i *
      decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k j ∂P =
      autoCovZero A G C K Q R i j := by
  have hm := vecMean_decoupledMeasDiff_eq_zero A B G D d hC hKH hSO k
  have hlp := memLp_decoupledMeasDiff A B G D d hC hKH hSO k
  rw [← vecCrossCov_eq_integral_of_vecMean_zero hlp hlp hm hm i j, vecCrossCov_self,
    vecCov_decoupledMeasDiff A B G D d hC hKH hSO k]

/-- Exact lag-1 autocovariance: under a second-order white-noise realization
and `K * H = 0`, $\mathrm{Cov}_P(z_{k+1}, z_k) = S_1 = -K C A M R K^\top$. -/
theorem vecCrossCov_decoupledMeasDiff_succ {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) :
    vecCrossCov P
      (fun ω ↦ decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) (k + 1))
      (fun ω ↦ decoupledMeasDiff A C K (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) =
      autoCovOne A C K R := by
  let L₁ := K * C * G
  let L₃ := K * C * A * leftPseudoInv C
  let U₁ : Ω → r → ℝ := fun ω ↦ L₁ *ᵥ w (k + 1) ω
  let U₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + 2) ω
  let U₃ : Ω → r → ℝ := fun ω ↦ L₃ *ᵥ v (k + 1) ω
  let V₁ : Ω → r → ℝ := fun ω ↦ L₁ *ᵥ w k ω
  let V₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + 1) ω
  let V₃ : Ω → r → ℝ := fun ω ↦ L₃ *ᵥ v k ω
  have hfun1 : (fun ω ↦ decoupledMeasDiff A C K
        (fun j ↦ plantOutput A B G C D d x₀ w v j ω) (k + 1)) =
      fun ω ↦ (U₁ ω + U₂ ω) - U₃ ω :=
    funext fun ω ↦ decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH (k + 1) ω
  have hfun0 : (fun ω ↦ decoupledMeasDiff A C K
        (fun j ↦ plantOutput A B G C D d x₀ w v j ω) k) =
      fun ω ↦ (V₁ ω + V₂ ω) - V₃ ω :=
    funext fun ω ↦ decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH k ω
  rw [hfun1, hfun0]
  have hw1 : ∀ i, MemLp (fun ω ↦ U₁ ω i) 2 P := memLp_mulVec L₁ (hSO.2.1 (k + 1))
  have hv2 : ∀ i, MemLp (fun ω ↦ U₂ ω i) 2 P := memLp_mulVec K (hSO.2.2.1 (k + 2))
  have hu12 : ∀ i, MemLp (fun ω ↦ (U₁ ω + U₂ ω) i) 2 P := fun i ↦ (hw1 i).add (hv2 i)
  have hv1' : ∀ i, MemLp (fun ω ↦ U₃ ω i) 2 P := memLp_mulVec L₃ (hSO.2.2.1 (k + 1))
  have hw0 : ∀ i, MemLp (fun ω ↦ V₁ ω i) 2 P := memLp_mulVec L₁ (hSO.2.1 k)
  have hv1 : ∀ i, MemLp (fun ω ↦ V₂ ω i) 2 P := memLp_mulVec K (hSO.2.2.1 (k + 1))
  have hv12 : ∀ i, MemLp (fun ω ↦ (V₁ ω + V₂ ω) i) 2 P := fun i ↦ (hw0 i).add (hv1 i)
  have hv0' : ∀ i, MemLp (fun ω ↦ V₃ ω i) 2 P := memLp_mulVec L₃ (hSO.2.2.1 k)
  have hz0 : ∀ i, MemLp (fun ω ↦ ((V₁ ω + V₂ ω) - V₃ ω) i) 2 P := fun i ↦ (hv12 i).sub (hv0' i)
  rw [vecCrossCov_sub_left hu12 hv1' hz0, vecCrossCov_add_left hw1 hv2 hz0,
    vecCrossCov_sub_right hw1 hv12 hv0', vecCrossCov_add_right hw1 hw0 hv1,
    vecCrossCov_sub_right hv2 hv12 hv0', vecCrossCov_add_right hv2 hw0 hv1,
    vecCrossCov_sub_right hv1' hv12 hv0', vecCrossCov_add_right hv1' hw0 hv1]
  have h_w1w0 : vecCrossCov P U₁ V₁ = 0 := by
    rw [vecCrossCov_mulVec L₁ L₁ (hSO.2.1 (k + 1)) (hSO.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated (hSO.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) k (by omega))]
    simp
  have h_w1v1 : vecCrossCov P U₁ V₂ = 0 := by
    rw [vecCrossCov_mulVec L₁ K (hSO.2.1 (k + 1)) (hSO.2.2.1 (k + 1)),
      vecCrossCov_eq_zero_of_isVecUncorrelated (hSO.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) (k + 1))]
    simp
  have h_w1v0 : vecCrossCov P U₁ V₃ = 0 := by
    rw [vecCrossCov_mulVec L₁ L₃ (hSO.2.1 (k + 1)) (hSO.2.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated (hSO.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) k)]
    simp
  have h_v2w0 : vecCrossCov P U₂ V₁ = 0 := by
    rw [vecCrossCov_mulVec K L₁ (hSO.2.2.1 (k + 2)) (hSO.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k (k + 2)).symm]
    simp
  have h_v2v1 : vecCrossCov P U₂ V₂ = 0 := by
    rw [vecCrossCov_mulVec K K (hSO.2.2.1 (k + 2)) (hSO.2.2.1 (k + 1)),
      vecCrossCov_eq_zero_of_isVecUncorrelated
        (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 2) (k + 1) (by omega))]
    simp
  have h_v2v0 : vecCrossCov P U₂ V₃ = 0 := by
    rw [vecCrossCov_mulVec K L₃ (hSO.2.2.1 (k + 2)) (hSO.2.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated
        (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 2) k (by omega))]
    simp
  have h_v1w0 : vecCrossCov P U₃ V₁ = 0 := by
    rw [vecCrossCov_mulVec L₃ L₁ (hSO.2.2.1 (k + 1)) (hSO.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k (k + 1)).symm]
    simp
  have h_v1v0 : vecCrossCov P U₃ V₃ = 0 := by
    rw [vecCrossCov_mulVec L₃ L₃ (hSO.2.2.1 (k + 1)) (hSO.2.2.1 k),
      vecCrossCov_eq_zero_of_isVecUncorrelated
        (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) k (by omega))]
    simp
  have h_v1v1 : vecCrossCov P U₃ V₂ = L₃ * R * Kᵀ := by
    rw [vecCrossCov_mulVec L₃ K (hSO.2.2.1 (k + 1)) (hSO.2.2.1 (k + 1)), vecCrossCov_self,
      hSO.2.2.2.2.2.2.2.2.1 (k + 1)]
  rw [h_w1w0, h_w1v1, h_w1v0, h_v2w0, h_v2v1, h_v2v0, h_v1w0, h_v1v0, h_v1v1]
  simp [autoCovOne_def, L₃]

/-- Uncentered expectation form of lag-1 autocovariance:
$\mathbb{E}[z_{k+1} z_k^\top]_{ij} = (S_1)_{ij}$. -/
theorem integral_decoupledMeasDiff_succ_mul {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ) (i j : r) :
    ∫ ω, decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) (k + 1) i *
      decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k j ∂P =
      autoCovOne A C K R i j := by
  have hm1 := vecMean_decoupledMeasDiff_eq_zero A B G D d hC hKH hSO (k + 1)
  have hm0 := vecMean_decoupledMeasDiff_eq_zero A B G D d hC hKH hSO k
  have hlp1 := memLp_decoupledMeasDiff A B G D d hC hKH hSO (k + 1)
  have hlp0 := memLp_decoupledMeasDiff A B G D d hC hKH hSO k
  rw [← vecCrossCov_eq_integral_of_vecMean_zero hlp1 hlp0 hm1 hm0 i j,
    vecCrossCov_decoupledMeasDiff_succ A B G D d hC hKH hSO k]

/-- Exact vanishing of lag-`≥ 2` autocovariances: for every `j ≥ 2`,
$\mathrm{Cov}_P(z_{k+j}, z_k) = 0$. -/
theorem vecCrossCov_decoupledMeasDiff_add_of_two_le {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ)
    {j : ℕ} (hj : 2 ≤ j) :
    vecCrossCov P
      (fun ω ↦ decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) (k + j))
      (fun ω ↦ decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k) = 0 := by
  let L₁ := K * C * G
  let L₃ := K * C * A * leftPseudoInv C
  let U₁ : Ω → r → ℝ := fun ω ↦ L₁ *ᵥ w (k + j) ω
  let U₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + j + 1) ω
  let U₃ : Ω → r → ℝ := fun ω ↦ L₃ *ᵥ v (k + j) ω
  let V₁ : Ω → r → ℝ := fun ω ↦ L₁ *ᵥ w k ω
  let V₂ : Ω → r → ℝ := fun ω ↦ K *ᵥ v (k + 1) ω
  let V₃ : Ω → r → ℝ := fun ω ↦ L₃ *ᵥ v k ω
  have hfun1 : (fun ω ↦ decoupledMeasDiff A C K
        (fun t ↦ plantOutput A B G C D d x₀ w v t ω) (k + j)) =
      fun ω ↦ (U₁ ω + U₂ ω) - U₃ ω :=
    funext fun ω ↦ decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH (k + j) ω
  have hfun0 : (fun ω ↦ decoupledMeasDiff A C K
        (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k) =
      fun ω ↦ (V₁ ω + V₂ ω) - V₃ ω :=
    funext fun ω ↦ decoupledMeasDiff_plantOutput_of_mul_eq_zero A B G D d x₀ w v hC hKH k ω
  rw [hfun1, hfun0]
  have hwj : ∀ i, MemLp (fun ω ↦ U₁ ω i) 2 P := memLp_mulVec L₁ (hSO.2.1 (k + j))
  have hvj1 : ∀ i, MemLp (fun ω ↦ U₂ ω i) 2 P := memLp_mulVec K (hSO.2.2.1 (k + j + 1))
  have huj12 : ∀ i, MemLp (fun ω ↦ (U₁ ω + U₂ ω) i) 2 P := fun i ↦ (hwj i).add (hvj1 i)
  have hvj0 : ∀ i, MemLp (fun ω ↦ U₃ ω i) 2 P := memLp_mulVec L₃ (hSO.2.2.1 (k + j))
  have hw0 : ∀ i, MemLp (fun ω ↦ V₁ ω i) 2 P := memLp_mulVec L₁ (hSO.2.1 k)
  have hv1 : ∀ i, MemLp (fun ω ↦ V₂ ω i) 2 P := memLp_mulVec K (hSO.2.2.1 (k + 1))
  have hv12 : ∀ i, MemLp (fun ω ↦ (V₁ ω + V₂ ω) i) 2 P := fun i ↦ (hw0 i).add (hv1 i)
  have hv0 : ∀ i, MemLp (fun ω ↦ V₃ ω i) 2 P := memLp_mulVec L₃ (hSO.2.2.1 k)
  have hz0 : ∀ i, MemLp (fun ω ↦ ((V₁ ω + V₂ ω) - V₃ ω) i) 2 P := fun i ↦ (hv12 i).sub (hv0 i)
  have h_uncorr_right : ∀ {X : Ω → r → ℝ}, (∀ i, MemLp (fun ω ↦ X ω i) 2 P) →
      IsVecUncorrelated P X (w k) → IsVecUncorrelated P X (v (k + 1)) →
      IsVecUncorrelated P X (v k) →
      IsVecUncorrelated P X (fun ω ↦ (V₁ ω + V₂ ω) - V₃ ω) :=
    fun hX hXw hXv1 hXv0 ↦
      isVecUncorrelated_sub_right hX hv12 hv0
        (isVecUncorrelated_add_right hX hw0 hv1
          (isVecUncorrelated_mulVec_right hX (hSO.2.1 k) hXw L₁)
          (isVecUncorrelated_mulVec_right hX (hSO.2.2.1 (k + 1)) hXv1 K))
        (isVecUncorrelated_mulVec_right hX (hSO.2.2.1 k) hXv0 L₃)
  have h1 := h_uncorr_right hwj
    (isVecUncorrelated_mulVec_left (hSO.2.1 (k + j)) (hSO.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + j) k (by omega)) L₁)
    (isVecUncorrelated_mulVec_left (hSO.2.1 (k + j)) (hSO.2.2.1 (k + 1))
      (hSO.2.2.2.2.2.2.2.2.2.2.2.1 (k + j) (k + 1)) L₁)
    (isVecUncorrelated_mulVec_left (hSO.2.1 (k + j)) (hSO.2.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.1 (k + j) k) L₁)
  have h2 := h_uncorr_right hvj1
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j + 1)) (hSO.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k (k + j + 1)).symm K)
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j + 1)) (hSO.2.2.1 (k + 1))
      (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + j + 1) (k + 1) (by omega)) K)
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j + 1)) (hSO.2.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + j + 1) k (by omega)) K)
  have h3 := h_uncorr_right hvj0
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j)) (hSO.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.1 k (k + j)).symm L₃)
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j)) (hSO.2.2.1 (k + 1))
      (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + j) (k + 1) (by omega)) L₃)
    (isVecUncorrelated_mulVec_left (hSO.2.2.1 (k + j)) (hSO.2.2.1 k)
      (hSO.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + j) k (by omega)) L₃)
  exact vecCrossCov_eq_zero_of_isVecUncorrelated
    (isVecUncorrelated_sub_left huj12 hvj0 hz0
      (isVecUncorrelated_add_left hwj hvj1 hz0 h1 h2) h3)

/-- Uncentered expectation form of lag-`≥ 2` autocovariance vanishing:
for every `j ≥ 2`, $\mathbb{E}[z_{k+j} z_k^\top]_{ab} = 0$. -/
theorem integral_decoupledMeasDiff_add_mul_of_two_le {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {C : Matrix p n ℝ}
    (D : Matrix p q ℝ) {K : Matrix r p ℝ} (d : ℕ → q → ℝ) {m₀ : n → ℝ} {P₀ : Matrix n n ℝ}
    {Q : Matrix g g ℝ} {R : Matrix p p ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hC : C.rank = Fintype.card n) (hKH : K * decouplingMat A B C D = 0)
    (hSO : IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v) (k : ℕ)
    {j : ℕ} (hj : 2 ≤ j) (a b : r) :
    ∫ ω, decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) (k + j) a *
      decoupledMeasDiff A C K (fun t ↦ plantOutput A B G C D d x₀ w v t ω) k b ∂P = 0 := by
  have hm1 := vecMean_decoupledMeasDiff_eq_zero A B G D d hC hKH hSO (k + j)
  have hm0 := vecMean_decoupledMeasDiff_eq_zero A B G D d hC hKH hSO k
  have hlp1 := memLp_decoupledMeasDiff A B G D d hC hKH hSO (k + j)
  have hlp0 := memLp_decoupledMeasDiff A B G D d hC hKH hSO k
  rw [← vecCrossCov_eq_integral_of_vecMean_zero hlp1 hlp0 hm1 hm0 a b,
    vecCrossCov_decoupledMeasDiff_add_of_two_le A B G D d hC hKH hSO k hj]
  rfl

end RealizationMoments

private lemma moments_of_hasLaw_multivariateGaussian_fin {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin k → ℝ} {μ : Fin k → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 μ) S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : Fin k,
      HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 μ) hS (i := i)).hasLaw.comp hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ (Fin k) ↦ z i)
    (Y := fun z : EuclideanSpace ℝ (Fin k) ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Existence of a genuine stationary second-order Gaussian white-noise realization on a
probability space for arbitrary positive semidefinite covariances $P_0 \succeq 0$, $Q \succeq 0$,
$R \succeq 0$. -/
theorem exists_secondOrderRealization_stationary {n g p : Type*} [Finite n] [Finite g] [Finite p]
    (m₀ : n → ℝ) {P₀ : Matrix n n ℝ} {Q : Matrix g g ℝ} {R : Matrix p p ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → n → ℝ) (w : ℕ → Ω → g → ℝ) (v : ℕ → Ω → p → ℝ),
      IsSecondOrderRealization m₀ P₀ (fun _ ↦ Q) (fun _ ↦ R) P x₀ w v := by
  obtain ⟨kn, ⟨en⟩⟩ := Finite.exists_equiv_fin n
  obtain ⟨kg, ⟨eg⟩⟩ := Finite.exists_equiv_fin g
  obtain ⟨kp, ⟨ep⟩⟩ := Finite.exists_equiv_fin p
  let m₀' : Fin kn → ℝ := m₀ ∘ en.symm
  let P₀' : Matrix (Fin kn) (Fin kn) ℝ := P₀.submatrix en.symm en.symm
  let Q' : Matrix (Fin kg) (Fin kg) ℝ := Q.submatrix eg.symm eg.symm
  let R' : Matrix (Fin kp) (Fin kp) ℝ := R.submatrix ep.symm ep.symm
  let E : Unit ⊕ ℕ ⊕ ℕ → Type
    | Sum.inl () => EuclideanSpace ℝ (Fin kn)
    | Sum.inr (Sum.inl _) => EuclideanSpace ℝ (Fin kg)
    | Sum.inr (Sum.inr _) => EuclideanSpace ℝ (Fin kp)
  let _ : ∀ idx, MeasurableSpace (E idx) := fun
    | Sum.inl () => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin kn)))
    | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin kg)))
    | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin kp)))
  let μFam : (idx : Unit ⊕ ℕ ⊕ ℕ) → Measure (E idx)
    | Sum.inl () => multivariateGaussian (toLp 2 m₀') P₀'
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 Q'
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 R'
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ := exists_hasLaw_indepFun E μFam
  let x₀' : Ω → Fin kn → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w' : ℕ → Ω → Fin kg → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v' : ℕ → Ω → Fin kp → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hind' : iIndepFun (shockFamily x₀' w' v') P := by
    let gMap : (idx : Unit ⊕ ℕ ⊕ ℕ) → E idx → ShockSpace (Fin kn) (Fin kg) (Fin kp) idx
      | Sum.inl () => ofLp
      | Sum.inr (Sum.inl _) => ofLp
      | Sum.inr (Sum.inr _) => ofLp
    have hg_meas : ∀ idx, Measurable (gMap idx) := by
      rintro (⟨⟨⟩⟩ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp gMap hg_meas using 1
    ext idx
    rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  obtain ⟨hx₀_mom, hx₀_mean, hx₀_cov⟩ :=
    moments_of_hasLaw_multivariateGaussian_fin (hP₀.submatrix en.symm)
      (by simpa [x₀', μFam] using hX_law (Sum.inl ()))
  have hw := fun k ↦ moments_of_hasLaw_multivariateGaussian_fin (μ := 0) (hQ.submatrix eg.symm)
    (by simpa [w', μFam] using hX_law (Sum.inr (Sum.inl k)))
  have hv := fun k ↦ moments_of_hasLaw_multivariateGaussian_fin (μ := 0) (hR.submatrix ep.symm)
    (by simpa [v', μFam] using hX_law (Sum.inr (Sum.inr k)))
  let x₀ : Ω → n → ℝ := fun ω i ↦ x₀' ω (en i)
  let w : ℕ → Ω → g → ℝ := fun k ω i ↦ w' k ω (eg i)
  let v : ℕ → Ω → p → ℝ := fun k ω i ↦ v' k ω (ep i)
  refine ⟨Ω, mΩ, P, hP, x₀, w, v, fun i ↦ hx₀_mom (en i), fun k i ↦ (hw k).1 (eg i),
    fun k i ↦ (hv k).1 (ep i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simpa [x₀, m₀', vecMean_apply] using congrFun hx₀_mean (en i)
  · intro k; ext i; simpa [w, vecMean_apply] using congrFun (hw k).2.1 (eg i)
  · intro k; ext i; simpa [v, vecMean_apply] using congrFun (hv k).2.1 (ep i)
  · ext i j; simpa [x₀, P₀', vecCov_apply] using congrFun (congrFun hx₀_cov (en i)) (en j)
  · intro k; ext i j; simpa [w, Q', vecCov_apply] using congrFun (congrFun (hw k).2.2 (eg i)) (eg j)
  · intro k; ext i j; simpa [v, R', vecCov_apply] using congrFun (congrFun (hv k).2.2 (ep i)) (ep j)
  · intro k i j
    exact (hind'.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inl k))
      (by simp)).isVecUncorrelated hx₀_mom (hw k).1 (en i) (eg j)
  · intro k i j
    exact (hind'.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inr k))
      (by simp)).isVecUncorrelated hx₀_mom (hv k).1 (en i) (ep j)
  · intro j k a b
    exact (hind'.indepFun (i := Sum.inr (Sum.inl j)) (j := Sum.inr (Sum.inr k))
      (by simp)).isVecUncorrelated (hw j).1 (hv k).1 (eg a) (ep b)
  · intro j k hjk a b
    exact (hind'.indepFun (i := Sum.inr (Sum.inl j)) (j := Sum.inr (Sum.inl k))
      (by simp [hjk])).isVecUncorrelated (hw j).1 (hw k).1 (eg a) (eg b)
  · intro j k hjk a b
    exact (hind'.indepFun (i := Sum.inr (Sum.inr j)) (j := Sum.inr (Sum.inr k))
      (by simp [hjk])).isVecUncorrelated (hv j).1 (hv k).1 (ep a) (ep b)

end StationaryAutocovariance

end Autocovariances

/-! ### 4. Four unknown-input scenarios -/

section FourCases

variable {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Case (a) of: $C(B - A M D) \neq 0$ and $D \neq 0$. -/
def IsCaseA (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  C * (B - A * leftPseudoInv C * D) ≠ 0 ∧ D ≠ 0

/-- Definitional unfolding of `IsCaseA`. -/
theorem isCaseA_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsCaseA A B C D = (C * (B - A * leftPseudoInv C * D) ≠ 0 ∧ D ≠ 0) := rfl

/-- Characterization of `IsCaseA`. -/
@[simp, grind =]
theorem isCaseA_iff {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} :
    IsCaseA A B C D ↔ C * (B - A * leftPseudoInv C * D) ≠ 0 ∧ D ≠ 0 := Iff.rfl

/-- Case (b) of: $C(B - A M D) = C B \neq 0$ and $D = 0$. -/
def IsCaseB (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  C * (B - A * leftPseudoInv C * D) = C * B ∧ C * B ≠ 0 ∧ D = 0

/-- Definitional unfolding of `IsCaseB`. -/
theorem isCaseB_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsCaseB A B C D = (C * (B - A * leftPseudoInv C * D) = C * B ∧ C * B ≠ 0 ∧ D = 0) := rfl

/-- Characterization of `IsCaseB`. -/
@[simp, grind =]
theorem isCaseB_iff {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} :
    IsCaseB A B C D ↔ C * B ≠ 0 ∧ D = 0 := by
  constructor
  · rintro ⟨_, hCB, hD⟩; exact ⟨hCB, hD⟩
  · rintro ⟨hCB, hD⟩; exact ⟨by simp [hD], hCB, hD⟩

/-- Case (c) of: $C(B - A M D) = 0$ and $D \neq 0$. -/
def IsCaseC (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  C * (B - A * leftPseudoInv C * D) = 0 ∧ D ≠ 0

/-- Definitional unfolding of `IsCaseC`. -/
theorem isCaseC_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsCaseC A B C D = (C * (B - A * leftPseudoInv C * D) = 0 ∧ D ≠ 0) := rfl

/-- Characterization of `IsCaseC`. -/
@[simp, grind =]
theorem isCaseC_iff {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} :
    IsCaseC A B C D ↔ C * (B - A * leftPseudoInv C * D) = 0 ∧ D ≠ 0 := Iff.rfl

/-- Case (d) of: $C(B - A M D) = C B = 0$ and $D = 0$. -/
def IsCaseD (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  C * (B - A * leftPseudoInv C * D) = C * B ∧ C * B = 0 ∧ D = 0

/-- Definitional unfolding of `IsCaseD`. -/
theorem isCaseD_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsCaseD A B C D = (C * (B - A * leftPseudoInv C * D) = C * B ∧ C * B = 0 ∧ D = 0) := rfl

/-- Characterization of `IsCaseD`. -/
@[simp, grind =]
theorem isCaseD_iff {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} :
    IsCaseD A B C D ↔ C * B = 0 ∧ D = 0 := by
  constructor
  · rintro ⟨_, hCB, hD⟩; exact ⟨hCB, hD⟩
  · rintro ⟨hCB, hD⟩; exact ⟨by simp [hD], hCB, hD⟩

/-- Exhaustive four-way partition into cases (a), (b), (c), (d) of. -/
theorem isCase_exhaustive (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) :
    IsCaseA A B C D ∨ IsCaseB A B C D ∨ IsCaseC A B C D ∨ IsCaseD A B C D := by
  by_cases hD : D = 0
  · by_cases hCB : C * B = 0
    · exact Or.inr (Or.inr (Or.inr (isCaseD_iff.mpr ⟨hCB, hD⟩)))
    · exact Or.inr (Or.inl (isCaseB_iff.mpr ⟨hCB, hD⟩))
  · by_cases hH : C * (B - A * leftPseudoInv C * D) = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hH, hD⟩))
    · exact Or.inl ⟨hH, hD⟩

/-- Impossibility of case (d) with active unknown inputs: when `C` has
full column rank, `IsCaseD A B C D` forces `B = 0 ∧ D = 0`. -/
theorem eq_zero_of_isCaseD {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n) (hD : IsCaseD A B C D) :
    B = 0 ∧ D = 0 := by
  obtain ⟨hCB, hD0⟩ := isCaseD_iff.mp hD
  refine ⟨?_, hD0⟩
  calc B = (leftPseudoInv C * C) * B := by rw [leftPseudoInv_mul_self hC, Matrix.one_mul]
    _ = leftPseudoInv C * (C * B) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hCB, Matrix.mul_zero]

end FourCases

/-! ### 5. Kronecker least-squares design matrices and empirical autocovariances -/

section DesignMatrices

/-- Kronecker square $\overline{K} = K \otimes K$. -/
def kronBar {p r : Type*} (K : Matrix r p ℝ) : Matrix (r × r) (p × p) ℝ :=
  K ⊗ₖ K

/-- Definitional unfolding of `kronBar`. -/
theorem kronBar_def {p r : Type*} (K : Matrix r p ℝ) : kronBar K = K ⊗ₖ K := rfl

/-- Entrywise evaluation of `kronBar`. -/
@[simp, grind =]
theorem kronBar_apply {p r : Type*} (K : Matrix r p ℝ) (i : r × r) (j : p × p) :
    kronBar K i j = K i.1 j.1 * K i.2 j.2 := rfl

/-- Process-noise Kronecker block $\mathcal{A}_1 = (C G) \otimes (C G)$. -/
def calA₁ {n g p : Type*} [Fintype n] (C : Matrix p n ℝ) (G : Matrix n g ℝ) :
    Matrix (p × p) (g × g) ℝ :=
  (C * G) ⊗ₖ (C * G)

/-- Definitional unfolding of `calA₁`. -/
theorem calA₁_def {n g p : Type*} [Fintype n] (C : Matrix p n ℝ) (G : Matrix n g ℝ) :
    calA₁ C G = (C * G) ⊗ₖ (C * G) := rfl

/-- Entrywise evaluation of `calA₁`. -/
@[simp, grind =]
theorem calA₁_apply {n g p : Type*} [Fintype n] (C : Matrix p n ℝ) (G : Matrix n g ℝ)
    (i : p × p) (j : g × g) :
    calA₁ C G i j = (C * G) i.1 j.1 * (C * G) i.2 j.2 := rfl

/-- Measurement-noise lag-0 Kronecker block $\mathcal{A}_2 = (I_p \otimes I_p) +
(C A M \otimes C A M)$. -/
noncomputable def calA₂ {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Matrix (p × p) (p × p) ℝ :=
  (1 : Matrix p p ℝ) ⊗ₖ (1 : Matrix p p ℝ) +
    (C * A * leftPseudoInv C) ⊗ₖ (C * A * leftPseudoInv C)

/-- Definitional unfolding of `calA₂`. -/
theorem calA₂_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    calA₂ A C = (1 : Matrix p p ℝ) ⊗ₖ (1 : Matrix p p ℝ) +
      (C * A * leftPseudoInv C) ⊗ₖ (C * A * leftPseudoInv C) := rfl

/-- Entrywise evaluation of `calA₂`. -/
@[simp, grind =]
theorem calA₂_apply {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (i j : p × p) :
    calA₂ A C i j =
      ((1 : Matrix p p ℝ) ⊗ₖ (1 : Matrix p p ℝ) +
        (C * A * leftPseudoInv C) ⊗ₖ (C * A * leftPseudoInv C)) i j := rfl

/-- Joint noise-covariance least-squares design matrix $\mathcal{A}$. -/
noncomputable def designMat {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) : Matrix ((r × r) ⊕ (r × r)) ((g × g) ⊕ (p × p)) ℝ :=
  Matrix.fromBlocks (kronBar K) 0 0 (kronBar K) *
    Matrix.fromBlocks (calA₁ C G) (calA₂ A C) 0
      (-((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C)))

/-- Definitional unfolding of `designMat`. -/
theorem designMat_def {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMat A G C K =
      Matrix.fromBlocks (kronBar K) 0 0 (kronBar K) *
        Matrix.fromBlocks (calA₁ C G) (calA₂ A C) 0
          (-((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C))) := rfl

/-- Block-expanded form of `designMat`. -/
theorem designMat_eq_fromBlocks {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMat A G C K =
      Matrix.fromBlocks (kronBar K * calA₁ C G) (kronBar K * calA₂ A C) 0
        (-(kronBar K * ((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C)))) := by
  rw [designMat_def, fromBlocks_multiply]
  simp [Matrix.mul_neg]

/-- Known-`R` design matrix $\mathcal{A}_Q = \overline{K} \mathcal{A}_1$.
-/
def designMatQ {n g p r : Type*} [Fintype n] [Fintype p] (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) : Matrix (r × r) (g × g) ℝ :=
  kronBar K * calA₁ C G

/-- Definitional unfolding of `designMatQ`. -/
theorem designMatQ_def {n g p r : Type*} [Fintype n] [Fintype p] (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMatQ G C K = kronBar K * calA₁ C G := rfl

/-- Kronecker simplification $\mathcal{A}_Q = (K C G) \otimes (K C G)$. -/
@[simp, grind =]
theorem designMatQ_eq_kronecker {n g p r : Type*} [Fintype n] [Fintype p] (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMatQ G C K = (K * C * G) ⊗ₖ (K * C * G) := by
  rw [designMatQ_def, kronBar_def, calA₁_def, ← mul_kronecker_mul, Matrix.mul_assoc]

/-- Known-`Q` design matrix $\mathcal{A}_R = \begin{bmatrix} \overline{K}\mathcal{A}_2 \\
-\overline{K}(I_p \otimes C A M) \end{bmatrix}$. -/
noncomputable def designMatR {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    Matrix ((r × r) ⊕ (r × r)) (p × p) ℝ :=
  Matrix.fromRows (kronBar K * calA₂ A C)
    (-(kronBar K * ((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C))))

/-- Definitional unfolding of `designMatR`. -/
theorem designMatR_def {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMatR A C K =
      Matrix.fromRows (kronBar K * calA₂ A C)
        (-(kronBar K * ((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C)))) := rfl

/-- Stacked decoupling matrix $K_M = \begin{bmatrix} K \\ K C A M \end{bmatrix}$. -/
noncomputable def kmMatrix {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) : Matrix (r ⊕ r) p ℝ :=
  Matrix.fromRows K (K * C * A * leftPseudoInv C)

/-- Definitional unfolding of `kmMatrix`. -/
theorem kmMatrix_def {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    kmMatrix A C K = Matrix.fromRows K (K * C * A * leftPseudoInv C) := rfl

/-- Top-row evaluation of `kmMatrix`. -/
@[simp, grind =]
theorem kmMatrix_apply_inl {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) (i : r) (j : p) :
    kmMatrix A C K (Sum.inl i) j = K i j := rfl

/-- Bottom-row evaluation of `kmMatrix`. -/
@[simp, grind =]
theorem kmMatrix_apply_inr {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) (i : r) (j : p) :
    kmMatrix A C K (Sum.inr i) j = (K * C * A * leftPseudoInv C) i j := rfl

/-- Empirical lag-0 sample autocovariance
$\widetilde{S}_0 = \frac{1}{N+1} \sum_{k=0}^{N} z_k z_k^\top$. -/
noncomputable def sampleAutoCovZero {r : Type*} (z : ℕ → r → ℝ) (N : ℕ) : Matrix r r ℝ :=
  ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), Matrix.vecMulVec (z k) (z k)

/-- Definitional unfolding of `sampleAutoCovZero`. -/
theorem sampleAutoCovZero_def {r : Type*} (z : ℕ → r → ℝ) (N : ℕ) :
    sampleAutoCovZero z N =
      ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), Matrix.vecMulVec (z k) (z k) := rfl

/-- Empirical lag-1 sample autocovariance
$\widetilde{S}_1 = \frac{1}{N} \sum_{k=0}^{N-1} z_{k+1} z_k^\top$ (`\label{appro}`; requires
`0 < N` for normalization). -/
noncomputable def sampleAutoCovOne {r : Type*} (z : ℕ → r → ℝ) (N : ℕ) : Matrix r r ℝ :=
  ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, Matrix.vecMulVec (z (k + 1)) (z k)

/-- Definitional unfolding of `sampleAutoCovOne`. -/
theorem sampleAutoCovOne_def {r : Type*} (z : ℕ → r → ℝ) (N : ℕ) :
    sampleAutoCovOne z N =
      ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, Matrix.vecMulVec (z (k + 1)) (z k) := rfl

/-- Vectorization identity for lag-0 autocovariance:
$\mathrm{vec}(S_0) = \mathcal{A}_Q \mathrm{vec}(Q) + \overline{K} \mathcal{A}_2 \mathrm{vec}(R)$. -/
theorem vec_autoCovZero {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    (autoCovZero A G C K Q R).vec =
      designMatQ G C K *ᵥ Q.vec + (kronBar K * calA₂ A C) *ᵥ R.vec := by
  rw [autoCovZero_def, vec_add, vec_add, designMatQ_eq_kronecker, kronBar_def, calA₂_def,
    Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, add_mulVec,
    kronecker_mulVec_vec, kronecker_mulVec_vec, kronecker_mulVec_vec, add_assoc]
  simp only [Matrix.mul_assoc]

/-- Vectorization identity for lag-1 autocovariance:
$\mathrm{vec}(S_1) = -\overline{K} (I_p \otimes C A M) \mathrm{vec}(R)$. -/
theorem vec_autoCovOne {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) (R : Matrix p p ℝ) :
    (autoCovOne A C K R).vec =
      -(kronBar K * ((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C))) *ᵥ R.vec := by
  rw [autoCovOne_def, kronBar_def, ← mul_kronecker_mul, Matrix.mul_one, neg_mulVec,
    kronecker_mulVec_vec, ← vec_neg]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- Joint least-squares vectorization identity:
$\mathcal{A}\,[\mathrm{vec}(Q)^\top, \mathrm{vec}(R)^\top]^\top
 = [\mathrm{vec}(S_0)^\top, \mathrm{vec}(S_1)^\top]^\top$. -/
theorem designMat_mulVec_vec {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    designMat A G C K *ᵥ Sum.elim Q.vec R.vec =
      Sum.elim (autoCovZero A G C K Q R).vec (autoCovOne A C K R).vec := by
  rw [designMat_eq_fromBlocks, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, ← designMatQ_def, ← vec_autoCovZero A G C K Q R,
    ← vec_autoCovOne A C K R]

/-- Known-`R` least-squares vectorization identity:
$\mathcal{A}_Q \mathrm{vec}(Q) = \mathrm{vec}(S_0) - \overline{K} \mathcal{A}_2 \mathrm{vec}(R)$. -/
theorem designMatQ_mulVec_vec {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    designMatQ G C K *ᵥ Q.vec = (autoCovZero A G C K Q R).vec - (kronBar K * calA₂ A C) *ᵥ R.vec :=
  eq_sub_of_add_eq (vec_autoCovZero A G C K Q R).symm

/-- Known-`Q` least-squares vectorization identity:
$\mathcal{A}_R \mathrm{vec}(R)$ equals
$[\mathrm{vec}(S_0)^\top, \mathrm{vec}(S_1)^\top]^\top -
 [\overline{K}\mathcal{A}_1 \mathrm{vec}(Q)^\top, 0]^\top$. -/
theorem designMatR_mulVec_vec {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (Q : Matrix g g ℝ) (R : Matrix p p ℝ) :
    designMatR A C K *ᵥ R.vec =
      Sum.elim (autoCovZero A G C K Q R).vec (autoCovOne A C K R).vec -
        Sum.elim ((kronBar K * calA₁ C G) *ᵥ Q.vec) 0 := by
  rw [designMatR_def, fromRows_mulVec, vec_autoCovZero A G C K Q R, designMatQ_def,
    vec_autoCovOne A C K R]
  ext (i | i) <;> simp

/-- Any pair `(A, C)` with `C` of full column rank is automatically detectable via
`L = A * leftPseudoInv C` (since `A - L * C = 0`). -/
theorem isDetectable_of_rank_eq_card {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) {C : Matrix p n ℝ} (hC : C.rank = Fintype.card n) :
    Matrix.IsDetectable A C := by
  rw [Matrix.isDetectable_iff]
  refine ⟨A * leftPseudoInv C, ?_⟩
  rw [Matrix.mul_assoc, leftPseudoInv_mul_self hC, Matrix.mul_one, sub_self]
  exact Matrix.isSchurStable_zero

end DesignMatrices

end Papers.arxiv_2209_07104
