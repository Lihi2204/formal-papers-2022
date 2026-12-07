module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v3),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.SystemAndTube

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Constraint Reformulations (`arXiv:2204.02134v3`)

Formalization of Section 3.2 (and Appendix A.1–A.2) of *Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets* (`arXiv:2204.02134v3`):

1. **Initial state second-order cone constraint (`\eqref{eq:InitCond}`)**:
   `Papers.«arxiv-2204.02134».initCondConstraint` and its equivalence with initial state
   containment `x₀ ∈ tubeEllipsoid P z₀ α₀`
   (`Papers.«arxiv-2204.02134».initCondConstraint_iff_mem_tubeEllipsoid`).
2. **One-step ellipsoidal tube inclusion LMI (`\eqref{eq:InclusionRefo}`, Proposition 1)**:
   `Papers.«arxiv-2204.02134».inclusionLMI` and the exact sufficiency theorem
   `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI` (together with its LFT specialization
   `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI_delta`).
3. **Polytopic state-input constraint tightening (`\eqref{eq:StateInputCons}`, Lemma 4)**:
   `Papers.«arxiv-2204.02134».stateInputTightening`, its exact support-function representation on
   `baseEllipsoid P` (`Papers.«arxiv-2204.02134».stateInputTightening_eq_sSup`), and
   `Papers.«arxiv-2204.02134».mem_constraintPolytope_iff_tightening`.
4. **Terminal ellipsoid inclusion LMI (`\eqref{eq:TermConsRefo}`, Proposition 2)**:
   `Papers.«arxiv-2204.02134».termConsLMI` and the necessary-and-sufficient equivalence
   `Papers.«arxiv-2204.02134».subset_baseEllipsoid_iff_termConsLMI`.

## Main declarations

- `Papers.«arxiv-2204.02134».initCondConstraint`,
  `Papers.«arxiv-2204.02134».initCondConstraint_iff_mem_tubeEllipsoid`.
- `Papers.«arxiv-2204.02134».InclusionIdx`, `Papers.«arxiv-2204.02134».inclusionVec`,
  `Papers.«arxiv-2204.02134».inclusionLMI`,
  `Papers.«arxiv-2204.02134».dotProduct_inclusionLMI_mulVec`,
  `Papers.«arxiv-2204.02134».inclusionLMI_sound_delta`,
  `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI_delta`,
  `Papers.«arxiv-2204.02134».inclusionLMI_sound`,
  `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI`.
- `Papers.«arxiv-2204.02134».stateInputTightening`,
  `Papers.«arxiv-2204.02134».stateInputTightening_eq_sSup`,
  `Papers.«arxiv-2204.02134».mem_constraintPolytope_iff_tightening`,
  `Papers.«arxiv-2204.02134».constraintPolytope_of_tightening`.
- `Papers.«arxiv-2204.02134».TermConsIdx`, `Papers.«arxiv-2204.02134».termConsLMI`,
  `Papers.«arxiv-2204.02134».subset_baseEllipsoid_iff_termConsLMI`.

## Source correspondence

- `\eqref{eq:InitCond}` (`main.tex`, lines 260--263):
  `Papers.«arxiv-2204.02134».initCondConstraint`,
  `Papers.«arxiv-2204.02134».initCondConstraint_iff_mem_tubeEllipsoid`.
- Proposition 1 (`\label{Prop:Inclusion}`, `\eqref{eq:InclusionRefo}`, lines 265--277):
  `Papers.«arxiv-2204.02134».inclusionLMI`,
  `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI_delta`,
  `Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI`.
- Lemma 4 (`\label{Lem:StateCons}`, `\eqref{eq:StateInputCons}`, lines 522--528, proof in
  Appendix `\ref{Ap:StateConsProof}`, lines 1003--1012):
  `Papers.«arxiv-2204.02134».stateInputTightening`,
  `Papers.«arxiv-2204.02134».stateInputTightening_eq_sSup`,
  `Papers.«arxiv-2204.02134».constraintPolytope_of_tightening`.
- Proposition 2 (`\label{Prop:TermCons}`, `\eqref{eq:TermConsRefo}`, lines 530--540, proof in
  Appendix `\ref{Ap:TermConsProof}`, lines 1016--1038):
  `Papers.«arxiv-2204.02134».termConsLMI`,
  `Papers.«arxiv-2204.02134».subset_baseEllipsoid_iff_termConsLMI`.

## Formalization notes

- **Block-diagonality of `P_Δ` in Proposition 1 (`\eqref{eq:InclusionRefo}`)**: when
  `Δ ∈ plant.deltaSet` (`\eqref{eq:DeltaUncert}`–`\eqref{eq:DeltaBound}`), `inclusionLMI ≤ 0`
  guarantees one-step tube inclusion for any `P ≻ 0` without assuming block-diagonality of `P_Δ`
  (`Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI_delta`). Under the componentwise bound
  `\eqref{eq:pq_Delta}` (`plant.pqBlockBound`), Proposition 1 additionally requires
  `IsBlockDiag nΔ plant.PΔ` (`Papers.«arxiv-2204.02134».inclusion_of_inclusionLMI`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder InnerProductSpace

namespace Papers.arxiv_2204_02134

/-! ### Section 3.2: Initial Condition and Tube Inclusion LMI (`Prop:Inclusion`) -/

section InitialAndInclusion

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Initial state second-order cone constraint `‖L (x₀ - z₀)‖₂ ≤ α₀` (`\eqref{eq:InitCond}`). -/
def initCondConstraint [Fintype nx] [DecidableEq nx]
    (L : Matrix nx nx ℝ) (x₀ z₀ : nx → ℝ) (α₀ : ℝ) : Prop :=
  ‖L.toEuclideanLin (WithLp.toLp 2 (x₀ - z₀))‖ ≤ α₀

/-- Definitional expansion of `Papers.«arxiv-2204.02134».initCondConstraint`. -/
lemma initCondConstraint_def [Fintype nx] [DecidableEq nx]
    (L : Matrix nx nx ℝ) (x₀ z₀ : nx → ℝ) (α₀ : ℝ) :
    initCondConstraint L x₀ z₀ α₀ =
      (‖L.toEuclideanLin (WithLp.toLp 2 (x₀ - z₀))‖ ≤ α₀) :=
  rfl

/-- Characterization of `Papers.«arxiv-2204.02134».initCondConstraint`. -/
@[simp, grind =]
lemma initCondConstraint_iff [Fintype nx] [DecidableEq nx]
    (L : Matrix nx nx ℝ) (x₀ z₀ : nx → ℝ) (α₀ : ℝ) :
    initCondConstraint L x₀ z₀ α₀ ↔
      ‖L.toEuclideanLin (WithLp.toLp 2 (x₀ - z₀))‖ ≤ α₀ :=
  Iff.rfl

/-- Equivalence between the second-order cone initial state constraint `\eqref{eq:InitCond}` and
ellipsoidal set membership `x₀ ∈ tubeEllipsoid P z₀ α₀` for `P = Lᵀ * L` and `0 ≤ α₀`. -/
theorem initCondConstraint_iff_mem_tubeEllipsoid [Fintype nx] [DecidableEq nx]
    {P L : Matrix nx nx ℝ} (hL : P = Lᵀ * L) (x₀ z₀ : nx → ℝ) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    initCondConstraint L x₀ z₀ α₀ ↔ x₀ ∈ tubeEllipsoid P z₀ α₀ := by
  rw [initCondConstraint_iff, ← mem_tubeEllipsoid_iff_cholesky hL z₀ hα₀ x₀]

/-- Row and column index type for the 6-block tube inclusion LMI (`\eqref{eq:InclusionRefo}`). -/
abbrev InclusionIdx (nx nw : Type*) {δ : ℕ} (nΔ : Fin δ → Type*) : Type _ :=
  ((nx ⊕ (Σ j, nΔ j)) ⊕ (nw ⊕ Unit)) ⊕ (nx ⊕ (Σ j, nΔ j))

/-- Block vector constructor for `Papers.«arxiv-2204.02134».InclusionIdx`. -/
def inclusionVec (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ) (u₄ : ℝ)
    (u₅ : nx → ℝ) (u₆ : (Σ j, nΔ j) → ℝ) : InclusionIdx nx nw nΔ → ℝ :=
  Sum.elim (Sum.elim (Sum.elim u₁ u₂) (Sum.elim u₃ fun _ ↦ u₄)) (Sum.elim u₅ u₆)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».inclusionVec`. -/
lemma inclusionVec_def (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ) (u₄ : ℝ)
    (u₅ : nx → ℝ) (u₆ : (Σ j, nΔ j) → ℝ) :
    inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ =
      Sum.elim (Sum.elim (Sum.elim u₁ u₂) (Sum.elim u₃ fun _ ↦ u₄)) (Sum.elim u₅ u₆) :=
  rfl

/-- Linear matrix inequality block matrix `\eqref{eq:InclusionRefo}` certifying one-step
ellipsoidal tube inclusion under `u = K(x - z) + v`. -/
def inclusionLMI [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z z_next : nx → ℝ) (v : nu → ℝ) (α α_next τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ) :
    Matrix (InclusionIdx nx nw nΔ) (InclusionIdx nx nw nΔ) ℝ :=
  let T₂ := blockScale nΔ τ₂
  let d := plant.A *ᵥ z + plant.B *ᵥ v - z_next
  let cqzduv := plant.Cq *ᵥ z + plant.Du *ᵥ v
  let M₁₁ :=
    fromBlocks
      (fromBlocks (-τ₁ • P) 0 0 (-T₂ * plant.PΔ))
      0
      0
      (fromBlocks (-τ₃ • plant.Pw) 0 0 (Matrix.of fun _ _ ↦ τ₁ + τ₃ - α_next))
  let Btop : Matrix (nx ⊕ (Σ j, nΔ j)) (nx ⊕ (Σ j, nΔ j)) ℝ :=
    fromBlocks (α • (plant.A + plant.B * K)ᵀ) (α • (plant.Cq + plant.Du * K)ᵀ)
      (T₂ * plant.Bpᵀ) 0
  let Bbot : Matrix (nw ⊕ Unit) (nx ⊕ (Σ j, nΔ j)) ℝ :=
    fromBlocks plant.Bwᵀ plant.Dwᵀ
      (Matrix.of fun _ j ↦ d j) (Matrix.of fun _ j ↦ cqzduv j)
  let M₁₂ : Matrix ((nx ⊕ (Σ j, nΔ j)) ⊕ (nw ⊕ Unit)) (nx ⊕ (Σ j, nΔ j)) ℝ :=
    Matrix.of (Sum.elim Btop Bbot)
  let M₂₂ := fromBlocks (-α_next • P⁻¹) 0 0 (-T₂)
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».inclusionLMI`. -/
lemma inclusionLMI_def [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z z_next : nx → ℝ) (v : nu → ℝ) (α α_next τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ) :
    inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ =
      let T₂ := blockScale nΔ τ₂
      let d := plant.A *ᵥ z + plant.B *ᵥ v - z_next
      let cqzduv := plant.Cq *ᵥ z + plant.Du *ᵥ v
      let M₁₁ :=
        fromBlocks
          (fromBlocks (-τ₁ • P) 0 0 (-T₂ * plant.PΔ))
          0
          0
          (fromBlocks (-τ₃ • plant.Pw) 0 0 (Matrix.of fun _ _ ↦ τ₁ + τ₃ - α_next))
      let Btop : Matrix (nx ⊕ (Σ j, nΔ j)) (nx ⊕ (Σ j, nΔ j)) ℝ :=
        fromBlocks (α • (plant.A + plant.B * K)ᵀ) (α • (plant.Cq + plant.Du * K)ᵀ)
          (T₂ * plant.Bpᵀ) 0
      let Bbot : Matrix (nw ⊕ Unit) (nx ⊕ (Σ j, nΔ j)) ℝ :=
        fromBlocks plant.Bwᵀ plant.Dwᵀ
          (Matrix.of fun _ j ↦ d j) (Matrix.of fun _ j ↦ cqzduv j)
      let M₁₂ := Matrix.of (Sum.elim Btop Bbot)
      let M₂₂ := fromBlocks (-α_next • P⁻¹) 0 0 (-T₂)
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».inclusionLMI`. -/
theorem dotProduct_inclusionLMI_mulVec
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z z_next : nx → ℝ) (v : nu → ℝ) (α α_next τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ)
    (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ) (u₄ : ℝ)
    (u₅ : nx → ℝ) (u₆ : (Σ j, nΔ j) → ℝ) :
    inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ ⬝ᵥ
        inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ *ᵥ
          inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ =
      -τ₁ * (u₁ ⬝ᵥ P *ᵥ u₁)
      - u₂ ⬝ᵥ (blockScale nΔ τ₂ * plant.PΔ) *ᵥ u₂
      - τ₃ * (u₃ ⬝ᵥ plant.Pw *ᵥ u₃)
      + (τ₁ + τ₃ - α_next) * u₄ ^ 2
      - α_next * (u₅ ⬝ᵥ P⁻¹ *ᵥ u₅)
      - u₆ ⬝ᵥ blockScale nΔ τ₂ *ᵥ u₆
      + 2 * u₅ ⬝ᵥ (α • ((plant.A + plant.B * K) *ᵥ u₁) +
          plant.Bp *ᵥ (blockScale nΔ τ₂ *ᵥ u₂) + plant.Bw *ᵥ u₃ +
          u₄ • (plant.A *ᵥ z + plant.B *ᵥ v - z_next))
      + 2 * u₆ ⬝ᵥ (α • ((plant.Cq + plant.Du * K) *ᵥ u₁) +
          plant.Dw *ᵥ u₃ + u₄ • (plant.Cq *ᵥ z + plant.Du *ᵥ v)) := by
  rw [inclusionLMI_def, inclusionVec_def]
  dsimp only
  change _ ⬝ᵥ fromBlocks _ (fromRows₂ _ _) (fromRows₂ _ _)ᵀ _ *ᵥ _ = _
  rw [dotProduct_fromBlocks_symm_mulVec]
  rw [dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec,
    dotProduct_fromBlocks_mulVec]
  rw [fromRows₂_transpose, fromCols₂_mulVec_elim, fromBlocks_transpose_eq, fromBlocks_transpose_eq,
    fromBlocks_mulVec_elim, fromBlocks_mulVec_elim, dotProduct_add,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  have hT₂_symm : (blockScale nΔ τ₂)ᵀ = blockScale nΔ τ₂ :=
    blockScale_transpose nΔ τ₂
  have hd_vec :
      (Matrix.of fun (_ : Unit) (j : nx) ↦
          (plant.A *ᵥ z + plant.B *ᵥ v - z_next) j)ᵀ *ᵥ (fun _ ↦ u₄) =
        u₄ • (plant.A *ᵥ z + plant.B *ᵥ v - z_next) := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hcq_vec :
      (Matrix.of fun (_ : Unit) (j : Σ j, nΔ j) ↦
          (plant.Cq *ᵥ z + plant.Du *ᵥ v) j)ᵀ *ᵥ (fun _ ↦ u₄) =
        u₄ • (plant.Cq *ᵥ z + plant.Du *ᵥ v) := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hBp_T₂ : (blockScale nΔ τ₂ * plant.Bpᵀ)ᵀ *ᵥ u₂ =
      plant.Bp *ᵥ (blockScale nΔ τ₂ *ᵥ u₂) := by
    rw [transpose_mul, transpose_transpose, hT₂_symm, mulVec_mulVec]
  simp only [Matrix.neg_mul, neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, add_zero, transpose_zero, transpose_smul, transpose_transpose,
    hd_vec, hcq_vec, hBp_T₂, dotProduct_add]
  have hunit :
      (fun _ : Unit ↦ u₄) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ τ₁ + τ₃ - α_next) *ᵥ (fun _ : Unit ↦ u₄) =
        (τ₁ + τ₃ - α_next) * u₄ ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [hunit]
  ring

private lemma inclusionLMI_mulVec_inr_inr
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (z z_next : nx → ℝ) (v : nu → ℝ) (α α_next τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ)
    (u₁ : nx → ℝ) (u₃ : nw → ℝ) (k : Σ j, nΔ j) :
    (inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ *ᵥ
        inclusionVec u₁ 0 u₃ 1 0 0) (Sum.inr (Sum.inr k)) =
      (α • ((plant.Cq + plant.Du * K) *ᵥ u₁) +
        plant.Dw *ᵥ u₃ + (plant.Cq *ᵥ z + plant.Du *ᵥ v)) k := by
  rw [inclusionLMI_def, inclusionVec_def]
  dsimp only
  change (fromBlocks _ (fromRows₂ _ _) (fromRows₂ _ _)ᵀ _ *ᵥ
    Sum.elim (Sum.elim (Sum.elim u₁ 0) (Sum.elim u₃ fun _ ↦ 1)) (Sum.elim 0 0))
    (Sum.inr (Sum.inr k)) = _
  have hzero : Sum.elim (0 : nx → ℝ) (0 : (Σ j, nΔ j) → ℝ) = 0 := by
    ext (i | i) <;> rfl
  rw [hzero, fromBlocks_mulVec_elim, mulVec_zero, add_zero]
  simp only [Sum.elim_inr]
  rw [fromRows₂_transpose, fromCols₂_mulVec_elim, fromBlocks_transpose_eq,
    fromBlocks_transpose_eq, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
  have hcq_vec :
      (Matrix.of fun (_ : Unit) (j : Σ j, nΔ j) ↦
          (plant.Cq *ᵥ z + plant.Du *ᵥ v) j)ᵀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
        plant.Cq *ᵥ z + plant.Du *ᵥ v := by
    ext j
    simp [mulVec, dotProduct]
  simp only [Pi.add_apply, Sum.elim_inr, transpose_smul, transpose_transpose, transpose_zero,
    mulVec_zero, Pi.zero_apply, add_zero, smul_mulVec]
  rw [show (fun x : Unit ↦ fun j : Σ j, nΔ j ↦ (plant.Cq *ᵥ z) j + (plant.Du *ᵥ v) j) =
      (fun _ j ↦ (plant.Cq *ᵥ z + plant.Du *ᵥ v) j) from rfl, hcq_vec, Pi.add_apply, add_assoc]

/-- LFT soundness lemma for `Papers.«arxiv-2204.02134».inclusionLMI` (`\eqref{eq:InclusionRefo}`,
Proposition 1): holds for any positive definite `P` and block-diagonal perturbation
`Δ ∈ plant.deltaSet` without requiring `P_Δ` to be block-diagonal. -/
theorem inclusionLMI_sound_delta
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z z_next : nx → ℝ) (v : nu → ℝ) {α α_next τ₁ : ℝ}
    (hα : 0 ≤ α) (hα_next : 0 < α_next) (hτ₁ : 0 ≤ τ₁)
    (τ₂ : Fin δ → ℝ) (hτ₂ : ∀ j, 0 ≤ τ₂ j) {τ₃ : ℝ} (hτ₃ : 0 ≤ τ₃)
    (hLMI : inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ ≤ 0)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P z α)
    {Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : Δ ∈ plant.deltaSet)
    {w : nw → ℝ} (hw : w ∈ plant.disturbanceSet) :
    plant.closedLoopStep Δ x (tubeControlLaw K z v x) w ∈ tubeEllipsoid P z_next α_next := by
  classical
  rw [LFTPlant.closedLoopStep_def]
  rw [LFTPlant.mem_deltaSet_iff] at hΔ
  obtain ⟨hΔ_diag, hΔ_bound⟩ := hΔ
  set T₂ := blockScale nΔ τ₂
  set e : nx → ℝ := x - z
  set u : nu → ℝ := tubeControlLaw K z v x
  set q : (Σ j, nΔ j) → ℝ := plant.perturbationOutput x u w
  set p : (Σ j, nΔ j) → ℝ := Δ *ᵥ q
  set x_next : nx → ℝ := plant.nextState x u p w
  set e_next : nx → ℝ := x_next - z_next
  obtain ⟨u₁, hu₁_smul, hu₁_quad⟩ :
      ∃ u₁ : nx → ℝ, α • u₁ = e ∧ u₁ ⬝ᵥ P *ᵥ u₁ ≤ 1 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have he_le : e ⬝ᵥ P *ᵥ e ≤ 0 := by
        simpa [e] using (mem_tubeEllipsoid_iff P z 0 x).mp hx
      have he_ge : 0 ≤ e ⬝ᵥ P *ᵥ e := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg e
      have he0 : e = 0 :=
        (posDef_dotProduct_mulVec_eq_zero_iff hP e).mp (le_antisymm he_le he_ge)
      exact ⟨0, by simp [he0], by simp⟩
    · refine ⟨α⁻¹ • e, ?_, ?_⟩
      · rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hid : α⁻¹ * (α⁻¹ * (e ⬝ᵥ P *ᵥ e)) = (e ⬝ᵥ P *ᵥ e) / α ^ 2 := by ring
        rw [hid, div_le_one (sq_pos_of_pos hα_pos)]
        exact (mem_tubeEllipsoid_iff P z α x).mp hx
  have hx_eq : x = α • u₁ + z := by
    have he_eq : x - z = α • u₁ := hu₁_smul.symm
    rw [← he_eq, sub_add_cancel]
  have hT₂_comm : T₂ * plant.PΔ = plant.PΔ * T₂ := by
    have hSymm : (inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃).IsSymm :=
      (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).1
    have hneg_comm : (-T₂ * plant.PΔ)ᵀ = -T₂ * plant.PΔ := by
      ext i j
      exact hSymm.apply (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))
    have hPΔ_symm : plant.PΔᵀ = plant.PΔ :=
      (isHermitian_iff_isSymm.mp plant.hPΔ_pos.isHermitian).eq
    have hT₂_symm : T₂ᵀ = T₂ := blockScale_transpose nΔ τ₂
    calc
      T₂ * plant.PΔ = -(-T₂ * plant.PΔ) := by rw [← neg_mul, neg_neg]
      _ = -(-T₂ * plant.PΔ)ᵀ := by rw [hneg_comm]
      _ = plant.PΔ * T₂ := by
        rw [transpose_mul, transpose_neg, hPΔ_symm, hT₂_symm, Matrix.mul_neg, neg_neg]
  have hq_zero : ∀ j : Fin δ, τ₂ j = 0 → ∀ a : nΔ j, q ⟨j, a⟩ = 0 := by
    intro j hj a
    have hdiag :
        inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃
          (Sum.inr (Sum.inr ⟨j, a⟩)) (Sum.inr (Sum.inr ⟨j, a⟩)) = 0 := by
      change (-T₂) ⟨j, a⟩ ⟨j, a⟩ = 0
      simp [T₂, blockScale_def, Matrix.blockDiagonal'_apply, hj]
    have hrow := row_eq_zero_of_le_zero_diag_eq_zero hLMI hdiag
    have hmv0 :
        (inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ *ᵥ
            inclusionVec u₁ 0 w 1 0 0) (Sum.inr (Sum.inr ⟨j, a⟩)) = 0 := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [(hrow k).1, zero_mul]
    rw [inclusionLMI_mulVec_inr_inr] at hmv0
    have hqx : q = α • ((plant.Cq + plant.Du * K) *ᵥ u₁) +
        plant.Dw *ᵥ w + (plant.Cq *ᵥ z + plant.Du *ᵥ v) := by
      simp only [q, LFTPlant.perturbationOutput_def, u, tubeControlLaw_def]
      have he_eq : x - z = α • u₁ := hu₁_smul.symm
      rw [he_eq]
      ext k
      conv_lhs => rw [hx_eq]
      simp only [add_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rwa [← hqx] at hmv0
  let σ : Fin δ → ℝ := fun j ↦ if τ₂ j = 0 then 0 else (√(τ₂ j))⁻¹
  let R : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockScale nΔ σ
  let T₂inv : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ :=
    blockScale nΔ (fun j ↦ if τ₂ j = 0 then 0 else (τ₂ j)⁻¹)
  have hRR : R * R = T₂inv := by
    rw [blockScale_mul]
    congr 1
    ext j
    by_cases hj : τ₂ j = 0
    · simp [σ, hj]
    · simp only [σ, hj, ↓reduceIte, ← mul_inv, Real.mul_self_sqrt (hτ₂ j)]
  have hRTR : R * T₂ * R = blockScale nΔ (fun j ↦ if τ₂ j = 0 then 0 else 1) := by
    rw [blockScale_mul, blockScale_mul]
    congr 1
    ext j
    by_cases hj : τ₂ j = 0
    · simp [σ, hj]
    · simp only [σ, hj, ↓reduceIte]
      have hsq : √(τ₂ j) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hτ₂ j) (Ne.symm hj))).ne'
      field_simp [hsq, hj]
      rw [Real.sq_sqrt (hτ₂ j)]
  have hR_PΔ : R * plant.PΔ = plant.PΔ * R :=
    blockScale_mul_comm_comp hT₂_comm (fun t ↦ if t = 0 then (0 : ℝ) else (√t)⁻¹)
  have hRTR_PΔ : (R * T₂ * R) * plant.PΔ = plant.PΔ * (R * T₂ * R) := by
    rw [hRTR]
    exact blockScale_mul_comm_comp hT₂_comm (fun t ↦ if t = 0 then (0 : ℝ) else 1)
  have hR_Δ : R * Δ = Δ * R := hΔ_diag.blockScale_mul_comm σ
  let u₂ : (Σ j, nΔ j) → ℝ := T₂inv *ᵥ p
  let u₅ : nx → ℝ := α_next⁻¹ • (P *ᵥ e_next)
  let u₆ : (Σ j, nΔ j) → ℝ := T₂inv *ᵥ q
  have hT₂_u₆ : T₂ *ᵥ u₆ = q := by
    ext ⟨j, a⟩
    rw [mulVec_mulVec, blockScale_mul, blockScale_mulVec_apply]
    by_cases hj : τ₂ j = 0
    · simp [hj, hq_zero j hj a]
    · simp [hj]
  have hT₂_u₂ : T₂ *ᵥ u₂ = p := by
    ext ⟨j, a⟩
    rw [mulVec_mulVec, blockScale_mul, blockScale_mulVec_apply]
    by_cases hj : τ₂ j = 0
    · have hpja : p ⟨j, a⟩ = 0 := by
        simp only [p, mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [hq_zero j hj b, mul_zero]
        · intro k _ hk
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [hΔ_diag j k hk.symm a b, zero_mul]
        · intro hj_mem
          exact False.elim (hj_mem (Finset.mem_univ j))
      simp [hj, hpja]
    · simp [hj]
  have hex_step :
      α • ((plant.A + plant.B * K) *ᵥ u₁) +
          plant.Bp *ᵥ (T₂ *ᵥ u₂) + plant.Bw *ᵥ w +
          (1 : ℝ) • (plant.A *ᵥ z + plant.B *ᵥ v - z_next) = e_next := by
    rw [hT₂_u₂, one_smul]
    simp only [e_next, x_next, LFTPlant.nextState_def, u, tubeControlLaw_def]
    have he_eq : x - z = α • u₁ := hu₁_smul.symm
    rw [he_eq]
    ext k
    conv_rhs => rw [hx_eq]
    simp only [add_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hq_step :
      α • ((plant.Cq + plant.Du * K) *ᵥ u₁) +
          plant.Dw *ᵥ w + (1 : ℝ) • (plant.Cq *ᵥ z + plant.Du *ᵥ v) = q := by
    rw [one_smul]
    simp only [q, LFTPlant.perturbationOutput_def, u, tubeControlLaw_def]
    have he_eq : x - z = α • u₁ := hu₁_smul.symm
    rw [he_eq]
    ext k
    conv_rhs => rw [hx_eq]
    simp only [add_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hquad_nonpos :
      inclusionVec u₁ u₂ w 1 u₅ u₆ ⬝ᵥ
          inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ *ᵥ
            inclusionVec u₁ u₂ w 1 u₅ u₆ ≤ 0 :=
    dotProduct_mulVec_nonpos_of_le_zero hLMI _
  rw [dotProduct_inclusionLMI_mulVec, hex_step, hq_step] at hquad_nonpos
  let qtilde : (Σ j, nΔ j) → ℝ := R *ᵥ q
  have hRp_eq : R *ᵥ p = Δ *ᵥ qtilde := by
    rw [mulVec_mulVec, hR_Δ, ← mulVec_mulVec]
  have hRT₂q : (R * T₂ * R) *ᵥ qtilde = qtilde := by
    ext ⟨j, a⟩
    rw [hRTR, blockScale_mulVec_apply]
    dsimp [qtilde]
    rw [blockScale_mulVec_apply]
    by_cases hj : τ₂ j = 0 <;> simp [σ, hj]
  have hRT₂p : (R * T₂ * R) *ᵥ (R *ᵥ p) = R *ᵥ p := by
    ext ⟨j, a⟩
    rw [hRTR, blockScale_mulVec_apply, blockScale_mulVec_apply]
    by_cases hj : τ₂ j = 0 <;> simp [σ, hj]
  have hR_symm : R.IsSymm := blockScale_transpose nΔ σ
  have hq_quad : u₆ ⬝ᵥ T₂ *ᵥ u₆ = qtilde ⬝ᵥ qtilde := by
    have hu₆_eq : u₆ = R *ᵥ qtilde := by
      rw [mulVec_mulVec, hRR]
    have hmove : ∀ (M : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (v : (Σ j, nΔ j) → ℝ),
        (R *ᵥ v) ⬝ᵥ M *ᵥ (R *ᵥ v) = v ⬝ᵥ (R * M * R) *ᵥ v := by
      intro M v
      symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hR_symm.eq, dotProduct_mulVec,
        vecMul_transpose]
      simp only [hR_symm.eq]
    rw [hu₆_eq, hmove T₂ qtilde, hRT₂q]
  have hp_quad :
      u₂ ⬝ᵥ (T₂ * plant.PΔ) *ᵥ u₂ = qtilde ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
    have hu₂_eq : u₂ = R *ᵥ (R *ᵥ p) := by
      rw [mulVec_mulVec, hRR]
    have hR_comm3 : R * (T₂ * plant.PΔ) * R = plant.PΔ * (R * T₂ * R) := by
      calc
        R * (T₂ * plant.PΔ) * R = (R * T₂) * (plant.PΔ * R) := by
          simp only [Matrix.mul_assoc]
        _ = (R * T₂) * (R * plant.PΔ) := by rw [hR_PΔ]
        _ = (R * T₂ * R) * plant.PΔ := by simp only [Matrix.mul_assoc]
        _ = plant.PΔ * (R * T₂ * R) := hRTR_PΔ
    have hmoveR :
        (R *ᵥ (R *ᵥ p)) ⬝ᵥ (T₂ * plant.PΔ) *ᵥ (R *ᵥ (R *ᵥ p)) =
          (R *ᵥ p) ⬝ᵥ (R * (T₂ * plant.PΔ) * R) *ᵥ (R *ᵥ p) := by
      symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hR_symm.eq, dotProduct_mulVec,
        vecMul_transpose]
      simp only [hR_symm.eq]
    have hmoveΔ :
        (Δ *ᵥ qtilde) ⬝ᵥ plant.PΔ *ᵥ (Δ *ᵥ qtilde) = qtilde ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
      symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hu₂_eq, hmoveR, hR_comm3, ← mulVec_mulVec, hRT₂p, hRp_eq, hmoveΔ]
  have hΔ_diff : 0 ≤ u₆ ⬝ᵥ T₂ *ᵥ u₆ - u₂ ⬝ᵥ (T₂ * plant.PΔ) *ᵥ u₂ := by
    rw [hq_quad, hp_quad]
    have hsub : 0 ≤ qtilde ⬝ᵥ (1 - Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
      simpa only [star_trivial] using
        (Matrix.le_iff.mp hΔ_bound).dotProduct_mulVec_nonneg qtilde
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at hsub
    exact hsub
  have hu₆_q : u₆ ⬝ᵥ q = u₆ ⬝ᵥ T₂ *ᵥ u₆ := by
    rw [← hT₂_u₆]
  have hnext_quad :
      2 * u₅ ⬝ᵥ e_next - α_next * (u₅ ⬝ᵥ P⁻¹ *ᵥ u₅) =
        (e_next ⬝ᵥ P *ᵥ e_next) / α_next := by
    have hterm1 : u₅ ⬝ᵥ e_next = (e_next ⬝ᵥ P *ᵥ e_next) / α_next := by
      dsimp only [u₅]
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm _ e_next, ← div_eq_inv_mul]
    have hterm2 :
        u₅ ⬝ᵥ P⁻¹ *ᵥ u₅ = (e_next ⬝ᵥ P *ᵥ e_next) / α_next ^ 2 := by
      dsimp only [u₅]
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        posDef_inv_mul_mulVec hP, dotProduct_comm _ e_next]
      ring
    rw [hterm1, hterm2]
    field_simp [hα_next.ne']
    ring
  have hx_diff : τ₁ * (u₁ ⬝ᵥ P *ᵥ u₁) ≤ τ₁ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu₁_quad hτ₁
  have hw_diff : τ₃ * (w ⬝ᵥ plant.Pw *ᵥ w) ≤ τ₃ := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((plant.mem_disturbanceSet_iff w).mp hw) hτ₃
  simp only [one_pow, mul_one] at hquad_nonpos
  have hfinal_div : (e_next ⬝ᵥ P *ᵥ e_next) / α_next ≤ α_next := by
    linarith
  rw [mem_tubeEllipsoid_iff]
  rw [div_le_iff₀ hα_next, ← sq] at hfinal_div
  exact hfinal_div

/-- LFT closed-loop version of **Proposition 1 (`Prop:Inclusion`, `\eqref{eq:InclusionRefo}`)**:
every state update `plant.closedLoopStep Δ x (tubeControlLaw K z v x) w` for `Δ ∈ plant.deltaSet`
and `w ∈ plant.disturbanceSet` maps `tubeEllipsoid P z α` into `tubeEllipsoid P z_next α_next`
(without assuming block-diagonality of `P_Δ`). -/
theorem inclusion_of_inclusionLMI_delta
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z z_next : nx → ℝ) (v : nu → ℝ) {α α_next : ℝ}
    (hα : 0 ≤ α) (hα_next : 0 < α_next)
    (hEx : ∃ (τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ),
      0 ≤ τ₁ ∧ (∀ j, 0 ≤ τ₂ j) ∧ 0 ≤ τ₃ ∧
        inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ ≤ 0) :
    ∀ x ∈ tubeEllipsoid P z α,
      ∀ Δ ∈ plant.deltaSet, ∀ w ∈ plant.disturbanceSet,
        plant.closedLoopStep Δ x (tubeControlLaw K z v x) w ∈ tubeEllipsoid P z_next α_next := by
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hLMI⟩ := hEx
  intro x hx Δ hΔ w hw
  exact inclusionLMI_sound_delta plant hP K z z_next v hα hα_next hτ₁ τ₂ hτ₂ hτ₃ hLMI hx hΔ hw

/-- Core soundness lemma for `Papers.«arxiv-2204.02134».inclusionLMI` under `\eqref{eq:pq_Delta}`
(`plant.pqBlockBound`) when `P_Δ` is block-diagonal. -/
theorem inclusionLMI_sound
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (hDiag : IsBlockDiag nΔ plant.PΔ)
    {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z z_next : nx → ℝ) (v : nu → ℝ) {α α_next τ₁ : ℝ}
    (hα : 0 ≤ α) (hα_next : 0 < α_next) (hτ₁ : 0 ≤ τ₁)
    (τ₂ : Fin δ → ℝ) (hτ₂ : ∀ j, 0 ≤ τ₂ j) {τ₃ : ℝ} (hτ₃ : 0 ≤ τ₃)
    (hLMI : inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ ≤ 0)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P z α)
    {p : (Σ j, nΔ j) → ℝ} {w : nw → ℝ} (hw : w ∈ plant.disturbanceSet)
    (hpq : plant.pqBlockBound p
      (plant.perturbationOutput x (tubeControlLaw K z v x) w)) :
    plant.nextState x (tubeControlLaw K z v x) p w ∈ tubeEllipsoid P z_next α_next := by
  obtain ⟨Δ, hΔ, rfl⟩ :=
    (pqBlockBound_iff_exists_delta_of_isBlockDiag plant hDiag p
      (plant.perturbationOutput x (tubeControlLaw K z v x) w)).mp hpq
  exact inclusionLMI_sound_delta plant hP K z z_next v hα hα_next hτ₁ τ₂ hτ₂ hτ₃ hLMI hx hΔ hw

/-- **Proposition 1 (`Prop:Inclusion`, `\eqref{eq:InclusionRefo}`)**:
Under the tube control law `u = K(x - z) + v`, if `P_Δ` is block-diagonal and there exist
nonnegative multipliers `τ₁, {τ₂ j}_{j=1}^δ, τ₃ ≥ 0` satisfying
`inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ ≤ 0` with `P ≻ 0`, `0 ≤ α`, and `0 < α_next`,
then every trajectory starting in `tubeEllipsoid P z α` under any perturbation satisfying
`plant.pqBlockBound` and any disturbance in `plant.disturbanceSet` remains in
`tubeEllipsoid P z_next α_next`. -/
theorem inclusion_of_inclusionLMI
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (hDiag : IsBlockDiag nΔ plant.PΔ)
    {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z z_next : nx → ℝ) (v : nu → ℝ) {α α_next : ℝ}
    (hα : 0 ≤ α) (hα_next : 0 < α_next)
    (hEx : ∃ (τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ),
      0 ≤ τ₁ ∧ (∀ j, 0 ≤ τ₂ j) ∧ 0 ≤ τ₃ ∧
        inclusionLMI plant P K z z_next v α α_next τ₁ τ₂ τ₃ ≤ 0) :
    ∀ x ∈ tubeEllipsoid P z α,
      ∀ p : (Σ j, nΔ j) → ℝ, ∀ w ∈ plant.disturbanceSet,
        plant.pqBlockBound p
          (plant.perturbationOutput x (tubeControlLaw K z v x) w) →
        plant.nextState x (tubeControlLaw K z v x) p w ∈ tubeEllipsoid P z_next α_next := by
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hLMI⟩ := hEx
  intro x hx p w hw hpq
  exact inclusionLMI_sound plant hDiag hP K z z_next v hα hα_next hτ₁ τ₂ hτ₂ hτ₃ hLMI hx hw hpq

end InitialAndInclusion

/-! ### Section 3.2: State-Input Constraint Tightening (`Lem:StateCons`) and Terminal LMI
(`\eqref{eq:TermConsRefo}`) -/

section StateAndTerminalConstraints

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Offline constraint tightening constant
`\bar{f}_i = \max_{e \in \bar{\mathcal{X}}} [(F + G K)]_i e` for the `i`-th polytopic inequality
(`\eqref{eq:StateInputCons}`, Lemma 4). -/
def stateInputTightening [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (i : nc) : ℝ :=
  √((fun j ↦ (plant.F + plant.G * K) i j) ⬝ᵥ
      P⁻¹ *ᵥ (fun j ↦ (plant.F + plant.G * K) i j))

/-- Definitional expansion of `Papers.«arxiv-2204.02134».stateInputTightening`. -/
lemma stateInputTightening_def [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (i : nc) :
    stateInputTightening plant P K i =
      √((fun j ↦ (plant.F + plant.G * K) i j) ⬝ᵥ
          P⁻¹ *ᵥ (fun j ↦ (plant.F + plant.G * K) i j)) :=
  rfl

/-- Nonnegativity of `Papers.«arxiv-2204.02134».stateInputTightening`. -/
@[simp]
lemma stateInputTightening_nonneg [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (i : nc) :
    0 ≤ stateInputTightening plant P K i :=
  Real.sqrt_nonneg _

/-- Dual-norm Cauchy–Schwarz inequality on `baseEllipsoid P`: for every `e ∈ baseEllipsoid P`
and linear functional `f`, `f ⬝ᵥ e ≤ √(f ⬝ᵥ P⁻¹ *ᵥ f)`. -/
lemma dotProduct_le_sqrt_inv_of_mem_baseEllipsoid [Fintype nx] [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (f : nx → ℝ)
    {e : nx → ℝ} (he : e ∈ baseEllipsoid P) :
    f ⬝ᵥ e ≤ √(f ⬝ᵥ P⁻¹ *ᵥ f) := by
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  by_cases hf0 : f = 0
  · simp [hf0]
  · set qf : ℝ := f ⬝ᵥ P⁻¹ *ᵥ f
    have hqf_pos : 0 < qf := by
      simpa only [star_trivial, qf] using hPinv.dotProduct_mulVec_pos hf0
    set s : ℝ := √qf
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hqf_pos
    have hs_sq : s ^ 2 = qf := Real.sq_sqrt hqf_pos.le
    set diff : nx → ℝ := s • e - P⁻¹ *ᵥ f
    have hquad_nonneg : 0 ≤ diff ⬝ᵥ P *ᵥ diff := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg diff
    have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
    have hterm1 : e ⬝ᵥ P *ᵥ (P⁻¹ *ᵥ f) = f ⬝ᵥ e := by
      rw [posDef_mul_inv_mulVec hP f, dotProduct_comm]
    have hterm2 : (P⁻¹ *ᵥ f) ⬝ᵥ P *ᵥ (P⁻¹ *ᵥ f) = qf := by
      rw [posDef_mul_inv_mulVec hP f, dotProduct_comm _ f]
    have hterm3 : (P⁻¹ *ᵥ f) ⬝ᵥ P *ᵥ e = f ⬝ᵥ e := by
      rw [dotProduct_comm_of_isSymm hP_symm, hterm1]
    have hexp :
        diff ⬝ᵥ P *ᵥ diff =
          s ^ 2 * (e ⬝ᵥ P *ᵥ e) - 2 * s * (f ⬝ᵥ e) + qf := by
      simp only [diff, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hterm1, hterm2, hterm3]
      ring
    rw [hexp] at hquad_nonneg
    have he_le : e ⬝ᵥ P *ᵥ e ≤ 1 := (mem_baseEllipsoid_iff P e).mp he
    have hmul : s ^ 2 * (e ⬝ᵥ P *ᵥ e) ≤ s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left he_le (sq_nonneg s)
    nlinarith

/-- Attainment of the maximum linear functional value on `baseEllipsoid P` when `P.PosDef`. -/
lemma exists_mem_baseEllipsoid_dotProduct_eq_sqrt_inv [Fintype nx] [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (f : nx → ℝ) :
    ∃ e ∈ baseEllipsoid P, f ⬝ᵥ e = √(f ⬝ᵥ P⁻¹ *ᵥ f) := by
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  by_cases hf0 : f = 0
  · exact ⟨0, zero_mem_baseEllipsoid P, by simp [hf0]⟩
  · set qf : ℝ := f ⬝ᵥ P⁻¹ *ᵥ f
    have hqf_pos : 0 < qf := by
      simpa only [star_trivial, qf] using hPinv.dotProduct_mulVec_pos hf0
    set s : ℝ := √qf
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hqf_pos
    have hs_sq : s ^ 2 = qf := Real.sq_sqrt hqf_pos.le
    refine ⟨s⁻¹ • (P⁻¹ *ᵥ f), ?_, ?_⟩
    · rw [mem_baseEllipsoid_iff, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, posDef_mul_inv_mulVec hP f]
      have hcomm : (P⁻¹ *ᵥ f) ⬝ᵥ f = qf := dotProduct_comm _ _
      rw [hcomm, ← hs_sq]
      have hid : s⁻¹ * (s⁻¹ * s ^ 2) = 1 := by
        field_simp [hs_pos.ne']
      rw [hid]
    · rw [dotProduct_smul, smul_eq_mul]
      change s⁻¹ * qf = s
      rw [← hs_sq]
      field_simp [hs_pos.ne']

/-- Exact maximum representation `\bar{f}_i = \max_{e \in \bar{\mathcal{X}}} [(F + G K)]_i e`
(`Eq. (17)`, `\eqref{eq:StateInputCons}`). -/
theorem stateInputTightening_isGreatest [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (i : nc) :
    IsGreatest ((fun e ↦ ((plant.F + plant.G * K) *ᵥ e) i) '' baseEllipsoid P)
      (stateInputTightening plant P K i) := by
  let f : nx → ℝ := fun j ↦ (plant.F + plant.G * K) i j
  have hrow : ∀ e : nx → ℝ, ((plant.F + plant.G * K) *ᵥ e) i = f ⬝ᵥ e := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, hfe⟩ := exists_mem_baseEllipsoid_dotProduct_eq_sqrt_inv hP f
    exact ⟨e, he, by simpa only [hrow, stateInputTightening_def] using hfe⟩
  · rintro y ⟨e, he, rfl⟩
    exact dotProduct_le_sqrt_inv_of_mem_baseEllipsoid hP f he

/-- Support-function identity
`stateInputTightening plant P K i = sSup ((fun e ↦ ((F + G K) *ᵥ e) i) '' baseEllipsoid P)`. -/
theorem stateInputTightening_eq_sSup [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (i : nc) :
    stateInputTightening plant P K i =
      sSup ((fun e ↦ ((plant.F + plant.G * K) *ᵥ e) i) '' baseEllipsoid P) :=
  (stateInputTightening_isGreatest plant hP K i).csSup_eq.symm

/-- Exact equivalence between uniform polytopic constraint satisfaction on `tubeEllipsoid P z α`
and the tightened linear inequalities `F z + G v + α \bar{f} ≤ 1` (`\eqref{eq:StateInputCons}`). -/
theorem mem_constraintPolytope_iff_tightening [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (∀ x ∈ tubeEllipsoid P z α,
        (x, tubeControlLaw K z v x) ∈ plant.constraintPolytope) ↔
      ∀ i : nc,
        (plant.F *ᵥ z + plant.G *ᵥ v) i + α * stateInputTightening plant P K i ≤ 1 := by
  have hid :
      ∀ e : nx → ℝ, ∀ i : nc,
        (plant.F *ᵥ (z + α • e) + plant.G *ᵥ tubeControlLaw K z v (z + α • e)) i =
          (plant.F *ᵥ z + plant.G *ᵥ v) i + α * ((plant.F + plant.G * K) *ᵥ e) i := by
    intro e i
    simp only [tubeControlLaw_def, add_sub_cancel_left, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_add, mulVec_smul, add_mulVec, mulVec_mulVec]
    ring
  rw [tubeEllipsoid_eq_vadd_smul hP z hα]
  constructor
  · intro hPoly i
    let f : nx → ℝ := fun j ↦ (plant.F + plant.G * K) i j
    obtain ⟨e, he, hfe⟩ := exists_mem_baseEllipsoid_dotProduct_eq_sqrt_inv hP f
    have hmem : z + α • e ∈ { x | ∃ e ∈ baseEllipsoid P, x = z + α • e } := ⟨e, he, rfl⟩
    have hi := (plant.mem_constraintPolytope_iff (z + α • e)
      (tubeControlLaw K z v (z + α • e))).mp (hPoly (z + α • e) hmem) i
    rw [hid e i] at hi
    have htight : ((plant.F + plant.G * K) *ᵥ e) i = stateInputTightening plant P K i := by
      change f ⬝ᵥ e = √(f ⬝ᵥ P⁻¹ *ᵥ f)
      exact hfe
    rwa [htight] at hi
  · rintro hTight x ⟨e, he, rfl⟩
    rw [plant.mem_constraintPolytope_iff]
    intro i
    rw [hid e i]
    have hdot : ((plant.F + plant.G * K) *ᵥ e) i ≤ stateInputTightening plant P K i :=
      dotProduct_le_sqrt_inv_of_mem_baseEllipsoid hP
        (fun j ↦ (plant.F + plant.G * K) i j) he
    have hmul : α * ((plant.F + plant.G * K) *ᵥ e) i ≤ α * stateInputTightening plant P K i :=
      mul_le_mul_of_nonneg_left hdot hα
    linarith [hTight i]

/-- **Lemma 4 (`Lem:StateCons`, `\eqref{eq:StateInputCons}`)**:
If `F z + G v + α \bar{f} ≤ 1` with `P ≻ 0` and `0 ≤ α`, then `(x, K(x - z) + v) ∈ \mathcal{C}` for
all `x ∈ tubeEllipsoid P z α`. -/
theorem constraintPolytope_of_tightening [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hTight : ∀ i : nc,
      (plant.F *ᵥ z + plant.G *ᵥ v) i + α * stateInputTightening plant P K i ≤ 1) :
    ∀ x ∈ tubeEllipsoid P z α, (x, tubeControlLaw K z v x) ∈ plant.constraintPolytope :=
  (mem_constraintPolytope_iff_tightening plant hP K z v hα).mpr hTight

/-- Index type for the 4×4 block matrix in the terminal constraint LMI
(`\eqref{eq:TermConsRefo}`). -/
abbrev TermConsIdx (nx : Type*) : Type _ :=
  (nx ⊕ Unit) ⊕ (Unit ⊕ nx)

/-- Linear matrix inequality block matrix `\eqref{eq:TermConsRefo}` certifying terminal set
inclusion `tubeEllipsoid P z α ⊆ baseEllipsoid P`. -/
def termConsLMI [Fintype nx] [DecidableEq nx]
    (P : Matrix nx nx ℝ) (z : nx → ℝ) (α τ₁ : ℝ) :
    Matrix (TermConsIdx nx) (TermConsIdx nx) ℝ :=
  let M₁₁ := fromBlocks (-τ₁ • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -1)
  let M₁₂ :=
    fromBlocks (0 : Matrix nx Unit ℝ) (τ₁ • (1 : Matrix nx nx ℝ))
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α) (Matrix.of fun (_ : Unit) j ↦ z j)
  let M₂₂ := fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₁) 0 0 (-P⁻¹)
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».termConsLMI`. -/
lemma termConsLMI_def [Fintype nx] [DecidableEq nx]
    (P : Matrix nx nx ℝ) (z : nx → ℝ) (α τ₁ : ℝ) :
    termConsLMI P z α τ₁ =
      let M₁₁ := fromBlocks (-τ₁ • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -1)
      let M₁₂ :=
        fromBlocks (0 : Matrix nx Unit ℝ) (τ₁ • (1 : Matrix nx nx ℝ))
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α) (Matrix.of fun (_ : Unit) j ↦ z j)
      let M₂₂ := fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₁) 0 0 (-P⁻¹)
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».termConsLMI`. -/
lemma dotProduct_termConsLMI_mulVec [Fintype nx] [DecidableEq nx]
    (P : Matrix nx nx ℝ) (z : nx → ℝ) (α τ₁ : ℝ)
    (v₁ : nx → ℝ) (v₂ v₃ : ℝ) (v₄ : nx → ℝ) :
    Sum.elim (Sum.elim v₁ fun _ ↦ v₂) (Sum.elim (fun _ ↦ v₃) v₄) ⬝ᵥ
        termConsLMI P z α τ₁ *ᵥ
          Sum.elim (Sum.elim v₁ fun _ ↦ v₂) (Sum.elim (fun _ ↦ v₃) v₄) =
      -τ₁ * (v₁ ⬝ᵥ P *ᵥ v₁) - v₂ ^ 2 - τ₁ * v₃ ^ 2 - v₄ ⬝ᵥ P⁻¹ *ᵥ v₄ +
        2 * τ₁ * (v₁ ⬝ᵥ v₄) + 2 * α * v₂ * v₃ + 2 * v₂ * (z ⬝ᵥ v₄) := by
  rw [termConsLMI_def]
  dsimp only
  rw [dotProduct_fromBlocks_symm_mulVec, dotProduct_fromBlocks_mulVec,
    dotProduct_fromBlocks_mulVec]
  rw [fromBlocks_transpose_eq, fromBlocks_mulVec_elim, sumElim_dotProduct_sumElim]
  have hz_vec :
      (Matrix.of fun (_ : Unit) (j : nx) ↦ z j)ᵀ *ᵥ (fun _ ↦ v₂) = v₂ • z := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have hv₁₄ : v₄ ⬝ᵥ v₁ = v₁ ⬝ᵥ v₄ := dotProduct_comm _ _
  have hzv₄ : v₄ ⬝ᵥ z = z ⬝ᵥ v₄ := dotProduct_comm _ _
  simp only [neg_mulVec, smul_mulVec, zero_mulVec, one_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, transpose_zero, transpose_smul, transpose_one, dotProduct_zero, add_zero,
    zero_add, hz_vec, dotProduct_add, hv₁₄, hzv₄]
  have h1 :
      (fun _ : Unit ↦ v₂) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) *ᵥ (fun _ : Unit ↦ v₂) =
        -(v₂ ^ 2) := by
    simp [dotProduct, mulVec, sq]
  have h2 :
      (fun _ : Unit ↦ v₃) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₁) *ᵥ (fun _ : Unit ↦ v₃) =
        -(τ₁ * v₃ ^ 2) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  have h3 :
      (fun _ : Unit ↦ v₃) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α)ᵀ *ᵥ (fun _ ↦ v₂) =
        α * v₂ * v₃ := by
    simp [dotProduct, mulVec, mul_comm, mul_left_comm]
  rw [h1, h2, h3]
  ring

private lemma isSymm_termConsLMI {nx : Type*} [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP_symm : P.IsSymm) {Pinv : Matrix nx nx ℝ} (hPinv_symm : Pinv.IsSymm)
    (z : nx → ℝ) (α τ₁ : ℝ) :
    (fromBlocks
      (fromBlocks (-τ₁ • P) 0 0 (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -1))
      (fromBlocks (0 : Matrix nx Unit ℝ) (τ₁ • (1 : Matrix nx nx ℝ))
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α) (Matrix.of fun (_ : Unit) j ↦ z j))
      (fromBlocks (0 : Matrix nx Unit ℝ) (τ₁ • (1 : Matrix nx nx ℝ))
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ α) (Matrix.of fun (_ : Unit) j ↦ z j))ᵀ
      (fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) ↦ -τ₁) 0 0 (-Pinv))).IsSymm :=
  isSymm_fromBlocks_symm
    (isSymm_fromBlocks_diag (by rw [IsSymm, transpose_smul, hP_symm.eq])
      (by ext ⟨⟩ ⟨⟩; rfl))
    (isSymm_fromBlocks_diag (by ext ⟨⟩ ⟨⟩; rfl)
      (by rw [IsSymm, transpose_neg, hPinv_symm.eq]))

/-- **Proposition 2 (`Prop:TermCons`, `\eqref{eq:TermConsRefo}`)**:
For `P ≻ 0` and `0 < α`, `tubeEllipsoid P z α ⊆ baseEllipsoid P` holds if and only if there exists
`τ₁ > 0` such that `termConsLMI P z α τ₁ ≤ 0`. -/
theorem subset_baseEllipsoid_iff_termConsLMI [Fintype nx] [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (z : nx → ℝ) {α : ℝ} (hα : 0 < α) :
    tubeEllipsoid P z α ⊆ baseEllipsoid P ↔ ∃ τ₁ : ℝ, 0 < τ₁ ∧ termConsLMI P z α τ₁ ≤ 0 := by
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  have hPinv_symm : P⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPinv.isHermitian
  constructor
  · intro hSub
    by_cases hne : Nonempty nx
    · have hSlater : ∃ e₀ : nx → ℝ, inhomogQuad P 0 (-(α ^ 2)) e₀ < 0 :=
        ⟨0, by simp [inhomogQuad_apply, sq_pos_of_pos hα]⟩
      have hQuad :
          ∀ e : nx → ℝ, inhomogQuad P 0 (-(α ^ 2)) e ≤ 0 →
            inhomogQuad P (P *ᵥ z) (z ⬝ᵥ P *ᵥ z - 1) e ≤ 0 := by
        intro e he
        have hx : z + e ∈ tubeEllipsoid P z α := by
          rw [mem_tubeEllipsoid_iff, add_sub_cancel_left]
          simp only [inhomogQuad_apply, zero_dotProduct, mul_zero, add_zero] at he
          linarith
        have hmem := hSub hx
        rw [mem_baseEllipsoid_iff] at hmem
        have hPz_comm : e ⬝ᵥ P *ᵥ z = (P *ᵥ z) ⬝ᵥ e := dotProduct_comm _ _
        simp only [inhomogQuad_apply, mulVec_add, add_dotProduct, dotProduct_add,
          dotProduct_comm_of_isSymm hP_symm z e, hPz_comm] at hmem ⊢
        linarith
      obtain ⟨μ, _, hSproc⟩ :=
        (sProcedure_iff_of_slater hP_symm hP_symm hSlater).mp hQuad
      obtain ⟨i₀⟩ := hne
      let e₀ : nx → ℝ := Pi.single i₀ 1
      have he₀_ne : e₀ ≠ 0 := by
        intro h0
        have h := congrFun h0 i₀
        simp [e₀] at h
      have hq₀_pos : 0 < e₀ ⬝ᵥ P *ᵥ e₀ := by
        simpa only [star_trivial] using hP.dotProduct_mulVec_pos he₀_ne
      have hμ_ge_one : 1 ≤ μ := by
        by_contra hlt
        push Not at hlt
        have h1m_pos : 0 < 1 - μ := sub_pos.mpr hlt
        let c0 : ℝ := z ⬝ᵥ P *ᵥ z + μ * α ^ 2 - 1
        let t : ℝ := (|c0| + 2 * |z ⬝ᵥ P *ᵥ e₀| + 1) / ((1 - μ) * (e₀ ⬝ᵥ P *ᵥ e₀)) + 1
        have ht_pos : 0 < t := by positivity
        have hs := hSproc (t • e₀)
        have hexp :
            inhomogQuad P (P *ᵥ z) (z ⬝ᵥ P *ᵥ z - 1) (t • e₀) -
                μ * inhomogQuad P 0 (-(α ^ 2)) (t • e₀) =
              t * ((1 - μ) * t * (e₀ ⬝ᵥ P *ᵥ e₀) + 2 * (z ⬝ᵥ P *ᵥ e₀)) + c0 := by
          have hPz_comm : (P *ᵥ z) ⬝ᵥ e₀ = z ⬝ᵥ P *ᵥ e₀ := by
            rw [dotProduct_comm, dotProduct_comm_of_isSymm hP_symm]
          simp only [c0, inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
            zero_dotProduct, smul_eq_mul, hPz_comm]
          ring
        rw [hexp] at hs
        have hlin : |c0| + 1 ≤ (1 - μ) * t * (e₀ ⬝ᵥ P *ᵥ e₀) + 2 * (z ⬝ᵥ P *ᵥ e₀) := by
          have hte : (1 - μ) * t * (e₀ ⬝ᵥ P *ᵥ e₀) =
              |c0| + 2 * |z ⬝ᵥ P *ᵥ e₀| + 1 + (1 - μ) * (e₀ ⬝ᵥ P *ᵥ e₀) := by
            dsimp [t]
            field_simp [h1m_pos.ne', hq₀_pos.ne']
          have hneg : -(2 * |z ⬝ᵥ P *ᵥ e₀|) ≤ 2 * (z ⬝ᵥ P *ᵥ e₀) := by
            linarith [neg_abs_le (z ⬝ᵥ P *ᵥ e₀)]
          have hnonneg : 0 ≤ (1 - μ) * (e₀ ⬝ᵥ P *ᵥ e₀) := mul_nonneg h1m_pos.le hq₀_pos.le
          linarith
        have ht_ge_one : 1 ≤ t := by
          have hnum : 0 ≤ (|c0| + 2 * |z ⬝ᵥ P *ᵥ e₀| + 1) / ((1 - μ) * (e₀ ⬝ᵥ P *ᵥ e₀)) := by
            positivity
          linarith
        have h1 : 1 * (|c0| + 1) ≤
            t * ((1 - μ) * t * (e₀ ⬝ᵥ P *ᵥ e₀) + 2 * (z ⬝ᵥ P *ᵥ e₀)) :=
          mul_le_mul ht_ge_one hlin (by positivity) ht_pos.le
        have hc0_neg : -c0 ≤ |c0| := neg_le_abs c0
        linarith
      have hμ_pos : 0 < μ := by linarith
      set τ₁ : ℝ := μ⁻¹
      have hτ₁_pos : 0 < τ₁ := inv_pos.mpr hμ_pos
      refine ⟨τ₁, hτ₁_pos, ?_⟩
      rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨isSymm_termConsLMI hP_symm hPinv_symm z α τ₁, ?_⟩
      intro w
      let v₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
      let v₂ : ℝ := w (Sum.inl (Sum.inr ()))
      let v₃ : ℝ := w (Sum.inr (Sum.inl ()))
      let v₄ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
      have hw_eq : w = Sum.elim (Sum.elim v₁ fun _ ↦ v₂) (Sum.elim (fun _ ↦ v₃) v₄) := by
        ext ((i | ⟨⟩) | (⟨⟩ | i)) <;> rfl
      rw [hw_eq, dotProduct_termConsLMI_mulVec]
      let e : nx → ℝ := if v₂ = 0 then v₁ else (τ₁ / v₂) • v₁
      have hs_e := hSproc e
      have hs_scaled :
          (τ₁ ^ 2 - τ₁) * (v₁ ⬝ᵥ P *ᵥ v₁) + 2 * τ₁ * v₂ * (z ⬝ᵥ P *ᵥ v₁) -
              (v₂ ^ 2 - v₂ ^ 2 * (z ⬝ᵥ P *ᵥ z) - α ^ 2 * v₂ ^ 2 / τ₁) ≤ 0 := by
        by_cases hv₂ : v₂ = 0
        · have hq0 : 0 ≤ v₁ ⬝ᵥ P *ᵥ v₁ := by
            simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v₁
          have hτ₁_le_one : τ₁ ≤ 1 := by
            rw [← inv_one]
            exact inv_anti₀ zero_lt_one hμ_ge_one
          have hdiff_nonpos : (τ₁ ^ 2 - τ₁) * (v₁ ⬝ᵥ P *ᵥ v₁) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hq0
          simp only [hv₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, zero_mul, zero_div, sub_zero, add_zero]
          exact hdiff_nonpos
        · have he_eq : e = (τ₁ / v₂) • v₁ := by simp [e, hv₂]
          rw [he_eq] at hs_e
          simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
            zero_dotProduct, smul_eq_mul] at hs_e
          have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v₂) hs_e
          have hcomm_zv : (P *ᵥ z) ⬝ᵥ v₁ = z ⬝ᵥ P *ᵥ v₁ := by
            rw [dotProduct_comm, dotProduct_comm_of_isSymm hP_symm]
          have hid :
              v₂ ^ 2 * ((τ₁ / v₂ * (τ₁ / v₂ * (v₁ ⬝ᵥ P *ᵥ v₁)) +
                  2 * (τ₁ / v₂ * ((P *ᵥ z) ⬝ᵥ v₁)) + (z ⬝ᵥ P *ᵥ z - 1)) -
                  μ * (τ₁ / v₂ * (τ₁ / v₂ * (v₁ ⬝ᵥ P *ᵥ v₁)) + 2 * (τ₁ / v₂ * 0) + -(α ^ 2))) =
                (τ₁ ^ 2 - τ₁) * (v₁ ⬝ᵥ P *ᵥ v₁) + 2 * τ₁ * v₂ * (z ⬝ᵥ P *ᵥ v₁) -
                  (v₂ ^ 2 - v₂ ^ 2 * (z ⬝ᵥ P *ᵥ z) - α ^ 2 * v₂ ^ 2 / τ₁) := by
            have hμ_inv : μ = τ₁⁻¹ := (inv_inv μ).symm
            rw [hμ_inv, hcomm_zv]
            field_simp [hv₂, hτ₁_pos.ne']
            ring
          rwa [hid] at hmul
      let diff₄ : nx → ℝ := v₄ - P *ᵥ (τ₁ • v₁ + v₂ • z)
      have hsq₄ : 0 ≤ diff₄ ⬝ᵥ P⁻¹ *ᵥ diff₄ := by
        simpa only [star_trivial] using hPinv.posSemidef.dotProduct_mulVec_nonneg diff₄
      have hexp₄ :
          diff₄ ⬝ᵥ P⁻¹ *ᵥ diff₄ =
            v₄ ⬝ᵥ P⁻¹ *ᵥ v₄ - 2 * τ₁ * (v₁ ⬝ᵥ v₄) - 2 * v₂ * (z ⬝ᵥ v₄) +
              τ₁ ^ 2 * (v₁ ⬝ᵥ P *ᵥ v₁) + 2 * τ₁ * v₂ * (z ⬝ᵥ P *ᵥ v₁) +
              v₂ ^ 2 * (z ⬝ᵥ P *ᵥ z) := by
        have hA : (P *ᵥ (τ₁ • v₁ + v₂ • z)) ⬝ᵥ P⁻¹ *ᵥ v₄ =
            τ₁ * (v₁ ⬝ᵥ v₄) + v₂ * (z ⬝ᵥ v₄) := by
          rw [dotProduct_comm_of_isSymm hPinv_symm, posDef_inv_mul_mulVec hP,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            dotProduct_comm v₄ v₁, dotProduct_comm v₄ z]
        have hB : v₄ ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ (τ₁ • v₁ + v₂ • z)) =
            τ₁ * (v₁ ⬝ᵥ v₄) + v₂ * (z ⬝ᵥ v₄) := by
          rw [posDef_inv_mul_mulVec hP, dotProduct_add, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, dotProduct_comm v₄ v₁, dotProduct_comm v₄ z]
        have hC :
            (P *ᵥ (τ₁ • v₁ + v₂ • z)) ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ (τ₁ • v₁ + v₂ • z)) =
              τ₁ ^ 2 * (v₁ ⬝ᵥ P *ᵥ v₁) + 2 * τ₁ * v₂ * (z ⬝ᵥ P *ᵥ v₁) +
                v₂ ^ 2 * (z ⬝ᵥ P *ᵥ z) := by
          rw [posDef_inv_mul_mulVec hP, dotProduct_comm]
          simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul,
            dotProduct_comm_of_isSymm hP_symm v₁ z]
          ring
        simp only [diff₄, mulVec_sub, sub_dotProduct, dotProduct_sub, hA, hB, hC]
        ring
      have hsq₃ : 0 ≤ τ₁ * (v₃ - (α / τ₁) * v₂) ^ 2 :=
        mul_nonneg hτ₁_pos.le (sq_nonneg _)
      have hexp₃ :
          τ₁ * (v₃ - (α / τ₁) * v₂) ^ 2 =
            τ₁ * v₃ ^ 2 - 2 * α * v₂ * v₃ + α ^ 2 * v₂ ^ 2 / τ₁ := by
        field_simp [hτ₁_pos.ne']
        ring
      have hid_total :
          -τ₁ * (v₁ ⬝ᵥ P *ᵥ v₁) - v₂ ^ 2 - τ₁ * v₃ ^ 2 - v₄ ⬝ᵥ P⁻¹ *ᵥ v₄ +
              2 * τ₁ * (v₁ ⬝ᵥ v₄) + 2 * α * v₂ * v₃ + 2 * v₂ * (z ⬝ᵥ v₄) =
            -(diff₄ ⬝ᵥ P⁻¹ *ᵥ diff₄) - τ₁ * (v₃ - (α / τ₁) * v₂) ^ 2 +
              ((τ₁ ^ 2 - τ₁) * (v₁ ⬝ᵥ P *ᵥ v₁) + 2 * τ₁ * v₂ * (z ⬝ᵥ P *ᵥ v₁) -
                (v₂ ^ 2 - v₂ ^ 2 * (z ⬝ᵥ P *ᵥ z) - α ^ 2 * v₂ ^ 2 / τ₁)) := by
        rw [hexp₄, hexp₃]
        ring
      linarith
    · refine ⟨α ^ 2 + 1, by positivity, ?_⟩
      rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨isSymm_termConsLMI hP_symm hPinv_symm z α (α ^ 2 + 1), ?_⟩
      intro w
      let v₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
      let v₂ : ℝ := w (Sum.inl (Sum.inr ()))
      let v₃ : ℝ := w (Sum.inr (Sum.inl ()))
      let v₄ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
      have hw_eq : w = Sum.elim (Sum.elim v₁ fun _ ↦ v₂) (Sum.elim (fun _ ↦ v₃) v₄) := by
        ext ((i | ⟨⟩) | (⟨⟩ | i)) <;> rfl
      rw [hw_eq, dotProduct_termConsLMI_mulVec]
      have h_empty : IsEmpty nx := not_nonempty_iff.mp hne
      have hv₁0 : v₁ ⬝ᵥ P *ᵥ v₁ = 0 := by simp
      have hv₄0 : v₄ ⬝ᵥ P⁻¹ *ᵥ v₄ = 0 := by simp
      have hv₁₄ : v₁ ⬝ᵥ v₄ = 0 := by simp
      have hzv₄ : z ⬝ᵥ v₄ = 0 := by simp
      rw [hv₁0, hv₄0, hv₁₄, hzv₄]
      nlinarith [sq_nonneg (v₂ - α * v₃), sq_nonneg v₃]
  · rintro ⟨τ₁, hτ₁_pos, hLMI⟩ x hx
    rw [mem_tubeEllipsoid_iff] at hx
    rw [mem_baseEllipsoid_iff]
    set e : nx → ℝ := x - z
    let u : TermConsIdx nx → ℝ :=
      Sum.elim (Sum.elim (τ₁ • e) fun _ ↦ τ₁ ^ 2)
        (Sum.elim (fun _ ↦ τ₁ * α) (τ₁ ^ 2 • (P *ᵥ x)))
    have hquad_nonpos : u ⬝ᵥ termConsLMI P z α τ₁ *ᵥ u ≤ 0 :=
      dotProduct_mulVec_nonpos_of_le_zero hLMI u
    rw [dotProduct_termConsLMI_mulVec] at hquad_nonpos
    have hPx_dot : (P *ᵥ x) ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ x) = x ⬝ᵥ P *ᵥ x := by
      rw [posDef_inv_mul_mulVec hP x, dotProduct_comm]
    have hex_dot : e ⬝ᵥ (P *ᵥ x) + z ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ P *ᵥ x := by
      rw [← add_dotProduct]
      change (x - z + z) ⬝ᵥ P *ᵥ x = x ⬝ᵥ P *ᵥ x
      rw [sub_add_cancel]
    have hid :
        -τ₁ * ((τ₁ • e) ⬝ᵥ P *ᵥ (τ₁ • e)) - (τ₁ ^ 2) ^ 2 - τ₁ * (τ₁ * α) ^ 2 -
            (τ₁ ^ 2 • (P *ᵥ x)) ⬝ᵥ P⁻¹ *ᵥ (τ₁ ^ 2 • (P *ᵥ x)) +
            2 * τ₁ * ((τ₁ • e) ⬝ᵥ (τ₁ ^ 2 • (P *ᵥ x))) +
            2 * α * (τ₁ ^ 2) * (τ₁ * α) +
            2 * (τ₁ ^ 2) * (z ⬝ᵥ (τ₁ ^ 2 • (P *ᵥ x))) =
          τ₁ ^ 4 * (x ⬝ᵥ P *ᵥ x - 1) + τ₁ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hPx_dot]
      have hpoly :
          -τ₁ * (τ₁ * (τ₁ * (e ⬝ᵥ P *ᵥ e))) - (τ₁ ^ 2) ^ 2 - τ₁ * (τ₁ * α) ^ 2 -
              τ₁ ^ 2 * (τ₁ ^ 2 * (x ⬝ᵥ P *ᵥ x)) +
              2 * τ₁ * (τ₁ ^ 2 * (τ₁ * (e ⬝ᵥ (P *ᵥ x)))) +
              2 * α * τ₁ ^ 2 * (τ₁ * α) +
              2 * τ₁ ^ 2 * (τ₁ ^ 2 * (z ⬝ᵥ (P *ᵥ x))) =
            τ₁ ^ 4 * (2 * (e ⬝ᵥ (P *ᵥ x) + z ⬝ᵥ (P *ᵥ x)) - x ⬝ᵥ P *ᵥ x - 1) +
              τ₁ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) := by ring
      rw [hpoly, hex_dot]
      ring
    rw [hid] at hquad_nonpos
    have hτ₁_pow3 : 0 < τ₁ ^ 3 := pow_pos hτ₁_pos 3
    have hτ₁_pow4 : 0 < τ₁ ^ 4 := pow_pos hτ₁_pos 4
    have hrem : 0 ≤ τ₁ ^ 3 * (α ^ 2 - e ⬝ᵥ P *ᵥ e) :=
      mul_nonneg hτ₁_pow3.le (sub_nonneg.mpr hx)
    have hmain : τ₁ ^ 4 * (x ⬝ᵥ P *ᵥ x - 1) ≤ 0 := by linarith
    have hsub1 : x ⬝ᵥ P *ᵥ x - 1 ≤ 0 :=
      (mul_le_mul_iff_right₀ hτ₁_pow4).mp (by simpa using hmain)
    linarith

end StateAndTerminalConstraints

end Papers.arxiv_2204_02134
