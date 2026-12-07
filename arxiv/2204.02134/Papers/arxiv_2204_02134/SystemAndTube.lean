module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v3),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.Preliminaries
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncertain LFT Dynamics, Perturbation Bounds, and Homothetic Ellipsoidal Tubes

Formalization of Sections 2 and 3.1 of *Scalable tube model predictive control of uncertain linear
systems using ellipsoidal sets* (`arXiv:2204.02134v3`):

1. **Uncertain linear fractional transformation (LFT) dynamics**:
   `Papers.«arxiv-2204.02134».LFTPlant`, `LFTPlant.perturbationOutput`, `LFTPlant.nextState`,
   `LFTPlant.closedLoopStep`, the block-structured norm-bounded perturbation set
   `LFTPlant.deltaSet` (`\eqref{eq:DeltaUncert}`–`\eqref{eq:DeltaBound}`), the block-wise quadratic
   perturbation constraint `LFTPlant.pqBlockBound` (`\eqref{eq:pq_Delta}`), the exogenous
   disturbance ellipsoid `LFTPlant.disturbanceSet` (`\eqref{eq:wBound}`), and the polytopic
   state-input constraint set `LFTPlant.constraintPolytope` (`\eqref{eq:Constraints}`).
2. **Block-diagonal equivalence and Erratum 1 counterexample**:
   Proof of `Papers.«arxiv-2204.02134».pqBlockBound_iff_exists_delta_of_isBlockDiag` under
   `IsBlockDiag nΔ plant.PΔ`, together with the explicit counterexample
   `Papers.«arxiv-2204.02134».erratum1_pqBlockBound_not_implies_exists_delta` showing that
   `\eqref{eq:pq_Delta}` is strictly weaker than `\eqref{eq:DeltaUncert}`–`\eqref{eq:DeltaBound}`
   when `P_Δ` has nonzero off-diagonal blocks across uncertainty channels.
3. **Homothetic ellipsoidal state tubes and terminal sets**:
   `Papers.«arxiv-2204.02134».baseEllipsoid`, `Papers.«arxiv-2204.02134».tubeEllipsoid`,
   Minkowski-sum scaling `Papers.«arxiv-2204.02134».tubeEllipsoid_eq_vadd_smul`, Cholesky factor
   characterization `Papers.«arxiv-2204.02134».mem_baseEllipsoid_iff_cholesky`, canonical
   `Matrix.quadraticEllipsoid` bridges, convexity, closedness, compactness, interior nonemptiness,
   quadratic coercivity bounds, and the affine feedback law
   `Papers.«arxiv-2204.02134».tubeControlLaw` (`\eqref{eq:InputParameterization}`).

## Main declarations

- `Papers.«arxiv-2204.02134».LFTPlant`, `Papers.«arxiv-2204.02134».LFTPlant.perturbationOutput`,
  `Papers.«arxiv-2204.02134».LFTPlant.nextState`,
  `Papers.«arxiv-2204.02134».LFTPlant.closedLoopStep`,
  `Papers.«arxiv-2204.02134».LFTPlant.deltaSet`, `Papers.«arxiv-2204.02134».LFTPlant.pqBlockBound`,
  `Papers.«arxiv-2204.02134».LFTPlant.disturbanceSet`,
  `Papers.«arxiv-2204.02134».LFTPlant.constraintPolytope`.
- `Papers.«arxiv-2204.02134».pqBlockBound_of_exists_delta`,
  `Papers.«arxiv-2204.02134».pqBlockBound_iff_exists_delta_of_isBlockDiag`,
  `Papers.«arxiv-2204.02134».erratum1_pqBlockBound_not_implies_exists_delta`.
- `Papers.«arxiv-2204.02134».baseEllipsoid`, `Papers.«arxiv-2204.02134».tubeEllipsoid`,
  `Papers.«arxiv-2204.02134».tubeEllipsoid_eq_vadd_smul_of_pos`,
  `Papers.«arxiv-2204.02134».tubeEllipsoid_eq_vadd_smul`,
  `Papers.«arxiv-2204.02134».mem_baseEllipsoid_iff_cholesky`,
  `Papers.«arxiv-2204.02134».mem_tubeEllipsoid_iff_cholesky`,
  `Papers.«arxiv-2204.02134».mem_baseEllipsoid_iff_mem_quadraticEllipsoid`,
  `Papers.«arxiv-2204.02134».mem_tubeEllipsoid_iff_mem_quadraticEllipsoid`,
  `Papers.«arxiv-2204.02134».convex_tubeEllipsoid`,
  `Papers.«arxiv-2204.02134».isClosed_tubeEllipsoid`,
  `Papers.«arxiv-2204.02134».isCompact_tubeEllipsoid`,
  `Papers.«arxiv-2204.02134».center_mem_interior_tubeEllipsoid`,
  `Papers.«arxiv-2204.02134».exists_pos_dotProduct_mulVec_ge`,
  `Papers.«arxiv-2204.02134».exists_pos_smul_posDef_le`,
  `Papers.«arxiv-2204.02134».tubeControlLaw`.

## Source correspondence

- `\eqref{eq:Dynamics1}`–`\eqref{eq:CostDefn}` (`main.tex`,
  lines 151--183): `Papers.«arxiv-2204.02134».LFTPlant` and its set and dynamics definitions.
- `\eqref{eq:Ellipsoid_X0}`–`\eqref{eq:TermSetPara}` (`main.tex`,
  lines 225--256): `Papers.«arxiv-2204.02134».baseEllipsoid`,
  `Papers.«arxiv-2204.02134».tubeEllipsoid`, and `Papers.«arxiv-2204.02134».tubeControlLaw`.

## Formalization notes

- **Erratum 1 (`\eqref{eq:DeltaBound}`–`\eqref{eq:pq_Delta}`)**: in `arXiv:2204.02134v3`
  (lines 163--170), $P_\Delta \succ 0$ is not assumed to be block-diagonal across the $\delta$
  uncertainty blocks. When $\delta \ge 2$ and $P_\Delta$ has nonzero off-diagonal blocks,
  `\eqref{eq:pq_Delta}` does not imply existence of block-diagonal $\Delta \in \mathcal{D}$ with
  $p = \Delta q$ (`Papers.«arxiv-2204.02134».erratum1_pqBlockBound_not_implies_exists_delta`).
  Requiring `IsBlockDiag nΔ plant.PΔ` restores exact equivalence
  (`Papers.«arxiv-2204.02134».pqBlockBound_iff_exists_delta_of_isBlockDiag`).
- **Domain typo in Section 3.1**: line 228 writes $P \in \mathbb{R}^{n \times n}$ and
  $z_{l|k} \in \mathbb{R}^n$ where $n = n_x$ is the state dimension (matching line 249).
- **Index range in `\eqref{eq:InputParameterization}`**: line 246 writes $l > N$ for the terminal
  feedback law $u_{l|k} = K x_{l|k}$, whereas
  $x_{N|k} \in \mathcal{X}_{N|k} \subseteq \mathcal{X}_T$ already lies in the terminal set at
  step $l = N$ (see line 1060).
- **Empty-interior remark in Section 3.3**: line 583 states that $\mathcal{X}_{l|k}$ has
  nonempty interior; `0 ∈ interior (baseEllipsoid P)` and `z ∈ interior (tubeEllipsoid P z α)`
  hold for every $P \succ 0$ and $\alpha > 0$
  (`Papers.«arxiv-2204.02134».center_mem_interior_tubeEllipsoid`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder InnerProductSpace

namespace Papers.arxiv_2204_02134

/-! ### Section 2: LFT Uncertain Linear Dynamics and Constraint Sets -/

/-- Uncertain discrete-time linear time-invariant plant in linear fractional transformation (LFT)
form (`\eqref{eq:Dynamics1}`–`\eqref{eq:CostDefn}`). -/
structure LFTPlant (nx nu nw nc : Type*) (δ : ℕ) (nΔ : Fin δ → Type*) where
  /-- Nominal state transition matrix `A`. -/
  A : Matrix nx nx ℝ
  /-- Control input matrix `B`. -/
  B : Matrix nx nu ℝ
  /-- Perturbation input matrix `B_p`. -/
  Bp : Matrix nx (Σ j, nΔ j) ℝ
  /-- Exogenous disturbance input matrix `B_w`. -/
  Bw : Matrix nx nw ℝ
  /-- Perturbation output state matrix `C_q`. -/
  Cq : Matrix (Σ j, nΔ j) nx ℝ
  /-- Perturbation output input matrix `D_u`. -/
  Du : Matrix (Σ j, nΔ j) nu ℝ
  /-- Perturbation output disturbance matrix `D_w`. -/
  Dw : Matrix (Σ j, nΔ j) nw ℝ
  /-- Positive definite perturbation scaling matrix `P_Δ`. -/
  PΔ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ
  /-- Positive definite disturbance ellipsoid matrix `P_w`. -/
  Pw : Matrix nw nw ℝ
  /-- Polytopic state constraint matrix `F`. -/
  F : Matrix nc nx ℝ
  /-- Polytopic input constraint matrix `G`. -/
  G : Matrix nc nu ℝ
  /-- Positive definite stage state cost matrix `Q_x`. -/
  Qx : Matrix nx nx ℝ
  /-- Positive definite stage input cost matrix `Q_u`. -/
  Qu : Matrix nu nu ℝ
  /-- Proof that `P_Δ` is positive definite. -/
  hPΔ_pos : PΔ.PosDef
  /-- Proof that `P_w` is positive definite. -/
  hPw_pos : Pw.PosDef
  /-- Proof that `Q_x` is positive definite. -/
  hQx_pos : Qx.PosDef
  /-- Proof that `Q_u` is positive definite. -/
  hQu_pos : Qu.PosDef

namespace LFTPlant

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Perturbation output vector `q = C_q x + D_u u + D_w w` (`\eqref{eq:Dynamics2}`). -/
def perturbationOutput [Fintype nx] [Fintype nu] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (x : nx → ℝ) (u : nu → ℝ) (w : nw → ℝ) :
    (Σ j, nΔ j) → ℝ :=
  plant.Cq *ᵥ x + plant.Du *ᵥ u + plant.Dw *ᵥ w

/-- Definitional expansion of `LFTPlant.perturbationOutput`. -/
lemma perturbationOutput_def [Fintype nx] [Fintype nu] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (x : nx → ℝ) (u : nu → ℝ) (w : nw → ℝ) :
    plant.perturbationOutput x u w = plant.Cq *ᵥ x + plant.Du *ᵥ u + plant.Dw *ᵥ w :=
  rfl

/-- State transition map `x^+ = A x + B u + B_p p + B_w w` (`\eqref{eq:Dynamics1}`). -/
def nextState [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (x : nx → ℝ) (u : nu → ℝ) (p : (Σ j, nΔ j) → ℝ)
    (w : nw → ℝ) : nx → ℝ :=
  plant.A *ᵥ x + plant.B *ᵥ u + plant.Bp *ᵥ p + plant.Bw *ᵥ w

/-- Definitional expansion of `LFTPlant.nextState`. -/
lemma nextState_def [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (x : nx → ℝ) (u : nu → ℝ) (p : (Σ j, nΔ j) → ℝ)
    (w : nw → ℝ) :
    plant.nextState x u p w = plant.A *ᵥ x + plant.B *ᵥ u + plant.Bp *ᵥ p + plant.Bw *ᵥ w :=
  rfl

/-- Full LFT state update `x^+ = A x + B u + B_p Δ (C_q x + D_u u + D_w w) + B_w w`
(`\eqref{eq:Dynamics1}`–`\eqref{eq:Dynamics3}`). -/
def closedLoopStep [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ)
    (x : nx → ℝ) (u : nu → ℝ) (w : nw → ℝ) : nx → ℝ :=
  plant.nextState x u (Δ *ᵥ plant.perturbationOutput x u w) w

/-- Definitional expansion of `LFTPlant.closedLoopStep`. -/
lemma closedLoopStep_def [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ)
    (x : nx → ℝ) (u : nu → ℝ) (w : nw → ℝ) :
    plant.closedLoopStep Δ x u w =
      plant.nextState x u (Δ *ᵥ plant.perturbationOutput x u w) w :=
  rfl

/-- Admissible block-diagonal LFT uncertainty set `\mathcal{D}`
(`\eqref{eq:DeltaUncert}`–`\eqref{eq:DeltaBound}`). -/
def deltaSet [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) :
    Set (Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) :=
  { Δ | IsBlockDiag nΔ Δ ∧ Δᵀ * plant.PΔ * Δ ≤ 1 }

/-- Membership characterization for `LFTPlant.deltaSet`. -/
@[simp, grind =]
lemma mem_deltaSet_iff [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) :
    Δ ∈ plant.deltaSet ↔ IsBlockDiag nΔ Δ ∧ Δᵀ * plant.PΔ * Δ ≤ 1 :=
  Iff.rfl

/-- Zero matrix belongs to `LFTPlant.deltaSet`. -/
theorem zero_mem_deltaSet [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) :
    (0 : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) ∈ plant.deltaSet := by
  rw [mem_deltaSet_iff]
  refine ⟨fun i k _ a b ↦ rfl, ?_⟩
  simp only [transpose_zero, Matrix.zero_mul]
  exact zero_le_one

/-- Componentwise quadratic uncertainty bound `\eqref{eq:pq_Delta}`:
`pᵀ Π_jᵀ P_Δ Π_j p ≤ qᵀ Π_jᵀ Π_j q` for all `j : Fin δ`. -/
def pqBlockBound [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (p q : (Σ j, nΔ j) → ℝ) : Prop :=
  ∀ j : Fin δ,
    p ⬝ᵥ ((blockProj nΔ j)ᵀ * plant.PΔ * blockProj nΔ j) *ᵥ p ≤
      q ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ q

/-- Definitional expansion of `LFTPlant.pqBlockBound`. -/
lemma pqBlockBound_def [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (p q : (Σ j, nΔ j) → ℝ) :
    plant.pqBlockBound p q =
      (∀ j : Fin δ,
        p ⬝ᵥ ((blockProj nΔ j)ᵀ * plant.PΔ * blockProj nΔ j) *ᵥ p ≤
          q ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ q) :=
  rfl

/-- Exogenous disturbance ellipsoid `\mathcal{W} = { w | wᵀ P_w w ≤ 1 }` (`\eqref{eq:wBound}`). -/
def disturbanceSet [Fintype nw] (plant : LFTPlant nx nu nw nc δ nΔ) :
    Set (nw → ℝ) :=
  { w | w ⬝ᵥ plant.Pw *ᵥ w ≤ 1 }

/-- Membership characterization for `LFTPlant.disturbanceSet`. -/
@[simp, grind =]
lemma mem_disturbanceSet_iff [Fintype nw] (plant : LFTPlant nx nu nw nc δ nΔ)
    (w : nw → ℝ) :
    w ∈ plant.disturbanceSet ↔ w ⬝ᵥ plant.Pw *ᵥ w ≤ 1 :=
  Iff.rfl

/-- Zero disturbance belongs to `LFTPlant.disturbanceSet`. -/
theorem zero_mem_disturbanceSet [Fintype nw] (plant : LFTPlant nx nu nw nc δ nΔ) :
    (0 : nw → ℝ) ∈ plant.disturbanceSet := by
  simp

/-- Joint state-input polytopic constraint set `\mathcal{C} = { (x, u) | F x + G u ≤ 1 }`
(`\eqref{eq:Constraints}`). -/
def constraintPolytope [Fintype nx] [Fintype nu] (plant : LFTPlant nx nu nw nc δ nΔ) :
    Set ((nx → ℝ) × (nu → ℝ)) :=
  { xu | ∀ i : nc, (plant.F *ᵥ xu.1 + plant.G *ᵥ xu.2) i ≤ 1 }

/-- Membership characterization for `LFTPlant.constraintPolytope`. -/
@[simp, grind =]
lemma mem_constraintPolytope_iff [Fintype nx] [Fintype nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (x : nx → ℝ) (u : nu → ℝ) :
    (x, u) ∈ plant.constraintPolytope ↔ ∀ i : nc, (plant.F *ᵥ x + plant.G *ᵥ u) i ≤ 1 :=
  Iff.rfl

/-- Origin `(0, 0)` belongs to `LFTPlant.constraintPolytope`. -/
theorem zero_mem_constraintPolytope [Fintype nx] [Fintype nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) :
    ((0 : nx → ℝ), (0 : nu → ℝ)) ∈ plant.constraintPolytope := by
  simp

end LFTPlant

/-! ### Block-Diagonal Perturbation Equivalence and Erratum 1 Counterexample -/

section PerturbationEquivalence

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}
  [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]

private lemma blockProj_mul_comm_of_isBlockDiag
    {M : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hM : IsBlockDiag nΔ M) (j : Fin δ) :
    blockProj nΔ j * M = M * blockProj nΔ j := by
  rw [(isBlockDiag_iff_eq_blockDiagonal' M).mp hM, blockProj_def, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  ext i a b
  split_ifs with hij
  · subst hij
    simp
  · simp

private lemma blockProj_mulVec_comm_of_isBlockDiag
    {M : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hM : IsBlockDiag nΔ M) (j : Fin δ)
    (v : (Σ j, nΔ j) → ℝ) :
    blockProj nΔ j *ᵥ (M *ᵥ v) = M *ᵥ (blockProj nΔ j *ᵥ v) := by
  rw [mulVec_mulVec, blockProj_mul_comm_of_isBlockDiag hM j, ← mulVec_mulVec]

private lemma dotProduct_transpose_mul_mul_mulVec {m : Type*} [Fintype m]
    (P M : Matrix m m ℝ) (u v : m → ℝ) :
    u ⬝ᵥ (Pᵀ * M * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ M *ᵥ (P *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [(j : Fin δ) → DecidableEq (nΔ j)] in
private lemma blockDiagonal'_mulVec_apply (B : ∀ j : Fin δ, Matrix (nΔ j) (nΔ j) ℝ)
    (v : (Σ i, nΔ i) → ℝ) (j : Fin δ) (a : nΔ j) :
    (blockDiagonal' B *ᵥ v) ⟨j, a⟩ = ∑ b : nΔ j, B j a b * v ⟨j, b⟩ := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply, hk.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma dotProduct_blockProj_mul_blockDiagonal'
    (B : ∀ j : Fin δ, Matrix (nΔ j) (nΔ j) ℝ) (j : Fin δ) (x : (Σ i, nΔ i) → ℝ) :
    x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockDiagonal' B * blockProj nΔ j) *ᵥ x =
      (fun a ↦ x ⟨j, a⟩) ⬝ᵥ B j *ᵥ (fun a ↦ x ⟨j, a⟩) := by
  rw [dotProduct_transpose_mul_mul_mulVec]
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp only [blockDiagonal'_mulVec_apply]
    simp only [blockProj_mulVec, ↓reduceIte]
    simp only [mulVec, dotProduct]
  · intro i _ hi
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [blockProj_mulVec]
    split_ifs
    · contradiction
    · exact zero_mul _
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma dotProduct_blockProj_mul_self (j : Fin δ) (x : (Σ i, nΔ i) → ℝ) :
    x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ x =
      (fun a ↦ x ⟨j, a⟩) ⬝ᵥ (fun a ↦ x ⟨j, a⟩) := by
  have hdiag1 : blockDiagonal' (fun k : Fin δ ↦ (1 : Matrix (nΔ k) (nΔ k) ℝ)) = 1 :=
    blockDiagonal'_one
  have h1 : (blockProj nΔ j)ᵀ * blockProj nΔ j =
      (blockProj nΔ j)ᵀ *
        blockDiagonal' (fun k : Fin δ ↦ (1 : Matrix (nΔ k) (nΔ k) ℝ)) *
        blockProj nΔ j := by
    rw [hdiag1, Matrix.mul_one]
  rw [h1, dotProduct_blockProj_mul_blockDiagonal']
  simp

private def liftBlockVec (nΔ : Fin δ → Type*) (j : Fin δ) (x : nΔ j → ℝ) :
    (Σ i, nΔ i) → ℝ :=
  fun p ↦ if h : p.1 = j then x (h ▸ p.2) else 0

@[simp]
private lemma liftBlockVec_apply_same (nΔ : Fin δ → Type*) (j : Fin δ) (x : nΔ j → ℝ)
    (a : nΔ j) : liftBlockVec nΔ j x ⟨j, a⟩ = x a := by
  simp [liftBlockVec]

@[simp]
private lemma liftBlockVec_apply_ne (nΔ : Fin δ → Type*) {i j : Fin δ} (hij : i ≠ j)
    (x : nΔ j → ℝ) (a : nΔ i) : liftBlockVec nΔ j x ⟨i, a⟩ = 0 := by
  simp [liftBlockVec, hij]

/-- Forward implication from `\eqref{eq:DeltaBound}` to `\eqref{eq:pq_Delta}`: if
`Δ ∈ plant.deltaSet` and `p = Δ *ᵥ q`, then `plant.pqBlockBound p q` holds (even without
block-diagonality of `P_Δ`). -/
theorem pqBlockBound_of_exists_delta (plant : LFTPlant nx nu nw nc δ nΔ)
    {p q : (Σ j, nΔ j) → ℝ} (hΔ : ∃ Δ ∈ plant.deltaSet, p = Δ *ᵥ q) :
    plant.pqBlockBound p q := by
  obtain ⟨Δ, hΔ_mem, rfl⟩ := hΔ
  rw [LFTPlant.mem_deltaSet_iff] at hΔ_mem
  obtain ⟨hΔ_diag, hΔ_bound⟩ := hΔ_mem
  intro j
  set qj : (Σ j, nΔ j) → ℝ := blockProj nΔ j *ᵥ q
  have hpj : blockProj nΔ j *ᵥ (Δ *ᵥ q) = Δ *ᵥ qj :=
    blockProj_mulVec_comm_of_isBlockDiag hΔ_diag j q
  have hlhs :
      (Δ *ᵥ q) ⬝ᵥ ((blockProj nΔ j)ᵀ * plant.PΔ * blockProj nΔ j) *ᵥ (Δ *ᵥ q) =
        qj ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qj := by
    rw [dotProduct_transpose_mul_mul_mulVec, hpj, ← dotProduct_transpose_mul_mul_mulVec]
  have hrhs :
      q ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ q = qj ⬝ᵥ (1 *ᵥ qj) := by
    have h1 : (blockProj nΔ j)ᵀ * blockProj nΔ j = (blockProj nΔ j)ᵀ * 1 * blockProj nΔ j := by
      rw [Matrix.mul_one]
    rw [h1, dotProduct_transpose_mul_mul_mulVec]
  have hdiff : 0 ≤ qj ⬝ᵥ (1 - Δᵀ * plant.PΔ * Δ) *ᵥ qj := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hΔ_bound).dotProduct_mulVec_nonneg qj
  rw [sub_mulVec, dotProduct_sub] at hdiff
  rw [hlhs, hrhs]
  linarith

/-- Equivalence between `\eqref{eq:DeltaBound}` and `\eqref{eq:pq_Delta}` when `plant.PΔ` is
block-diagonal (`IsBlockDiag nΔ plant.PΔ`). -/
theorem pqBlockBound_iff_exists_delta_of_isBlockDiag (plant : LFTPlant nx nu nw nc δ nΔ)
    (hDiag : IsBlockDiag nΔ plant.PΔ) (p q : (Σ j, nΔ j) → ℝ) :
    plant.pqBlockBound p q ↔ ∃ Δ ∈ plant.deltaSet, p = Δ *ᵥ q := by
  refine ⟨fun hpq ↦ ?_, pqBlockBound_of_exists_delta plant⟩
  classical
  let qBlock : ∀ j : Fin δ, nΔ j → ℝ := fun j a ↦ q ⟨j, a⟩
  let pBlock : ∀ j : Fin δ, nΔ j → ℝ := fun j a ↦ p ⟨j, a⟩
  let B : ∀ j : Fin δ, Matrix (nΔ j) (nΔ j) ℝ := fun j ↦
    if qBlock j ⬝ᵥ qBlock j = 0 then 0
    else (qBlock j ⬝ᵥ qBlock j)⁻¹ • Matrix.of fun a b ↦ pBlock j a * qBlock j b
  let Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockDiagonal' B
  have hPΔ_eq : plant.PΔ = blockDiagonal' (blockDiag' plant.PΔ) :=
    (isBlockDiag_iff_eq_blockDiagonal' plant.PΔ).mp hDiag
  have hPΔ_block_pos : ∀ j : Fin δ, (blockDiag' plant.PΔ j).PosDef := by
    intro j
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isHermitian_iff_isSymm]
      ext a b
      exact plant.hPΔ_pos.isHermitian.apply ⟨j, a⟩ ⟨j, b⟩
    · let y : (Σ i, nΔ i) → ℝ := liftBlockVec nΔ j x
      have hy : y ≠ 0 := by
        intro hy0
        apply hx
        ext a
        have hya := congrFun hy0 ⟨j, a⟩
        simpa [y] using hya
      have hpos := plant.hPΔ_pos.dotProduct_mulVec_pos hy
      have hquad : star y ⬝ᵥ plant.PΔ *ᵥ y = star x ⬝ᵥ blockDiag' plant.PΔ j *ᵥ x := by
        nth_rw 1 [hPΔ_eq]
        simp only [star_trivial, dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [y]
          · intro k _ hk
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [y, hk]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        · intro i _ hi
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [y, hi]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rwa [hquad] at hpos
  have hpq_block : ∀ j : Fin δ,
      pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j ≤ qBlock j ⬝ᵥ qBlock j := by
    intro j
    have hj := hpq j
    rw [hPΔ_eq, dotProduct_blockProj_mul_blockDiagonal', dotProduct_blockProj_mul_self] at hj
    exact hj
  refine ⟨Δ, ?_, ?_⟩
  · rw [LFTPlant.mem_deltaSet_iff]
    refine ⟨isBlockDiag_blockDiagonal' B, ?_⟩
    rw [← sub_nonpos, le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
        (isHermitian_iff_isSymm.mp plant.hPΔ_pos.isHermitian).eq, Matrix.mul_assoc]
    · rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonpos]
      have hprod : Δᵀ * plant.PΔ * Δ =
          blockDiagonal' fun j ↦ (B j)ᵀ * blockDiag' plant.PΔ j * B j := by
        nth_rw 1 [hPΔ_eq]
        rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      rw [hprod]
      have hquad_lhs :
          v ⬝ᵥ blockDiagonal' (fun j ↦ (B j)ᵀ * blockDiag' plant.PΔ j * B j) *ᵥ v =
            ∑ j : Fin δ, (fun a ↦ v ⟨j, a⟩) ⬝ᵥ
              ((B j)ᵀ * blockDiag' plant.PΔ j * B j) *ᵥ (fun a ↦ v ⟨j, a⟩) := by
        simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Matrix.blockDiagonal'_apply, hk.symm]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      have hquad_rhs :
          v ⬝ᵥ v = ∑ j : Fin δ, (fun a ↦ v ⟨j, a⟩) ⬝ᵥ (fun a ↦ v ⟨j, a⟩) := by
        simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [hquad_lhs, hquad_rhs]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set vj : nΔ j → ℝ := fun a ↦ v ⟨j, a⟩
      by_cases hq0 : qBlock j ⬝ᵥ qBlock j = 0
      · have hB0 : B j = 0 := by simp [B, hq0]
        rw [hB0]
        simp only [transpose_zero, Matrix.zero_mul, zero_mulVec, dotProduct_zero]
        exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (vj a)
      · have hBne :
            B j = (qBlock j ⬝ᵥ qBlock j)⁻¹ • Matrix.of fun a b ↦ pBlock j a * qBlock j b := by
          change (if qBlock j ⬝ᵥ qBlock j = 0 then (0 : Matrix (nΔ j) (nΔ j) ℝ)
            else (qBlock j ⬝ᵥ qBlock j)⁻¹ • Matrix.of fun a b ↦ pBlock j a * qBlock j b) = _
          split_ifs
          rfl
        have hmul_vj : B j *ᵥ vj = ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) • pBlock j := by
          ext a
          rw [hBne, smul_mulVec]
          simp_rw [Pi.smul_apply, smul_eq_mul]
          simp only [mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        have hstep :
            vj ⬝ᵥ ((B j)ᵀ * blockDiag' plant.PΔ j * B j) *ᵥ vj =
              ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) ^ 2 *
                (pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j) := by
          rw [dotProduct_transpose_mul_mul_mulVec, hmul_vj,
            mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hstep]
        have hcs : (qBlock j ⬝ᵥ vj) ^ 2 ≤ (qBlock j ⬝ᵥ qBlock j) * (vj ⬝ᵥ vj) := by
          simpa only [dotProduct, sq] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (qBlock j) vj
        have hqpos : 0 < qBlock j ⬝ᵥ qBlock j :=
          lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (qBlock j a)) (Ne.symm hq0)
        have hp_nonneg : 0 ≤ pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j := by
          simpa only [star_trivial] using
            (hPΔ_block_pos j).posSemidef.dotProduct_mulVec_nonneg (pBlock j)
        have hle_pq := hpq_block j
        have hcoef :
            ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) ^ 2 * (qBlock j ⬝ᵥ qBlock j) ≤
              vj ⬝ᵥ vj := by
          have hid :
              ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) ^ 2 * (qBlock j ⬝ᵥ qBlock j) =
                (qBlock j ⬝ᵥ vj) ^ 2 / (qBlock j ⬝ᵥ qBlock j) := by
            field_simp [hq0]
          rw [hid, div_le_iff₀ hqpos]
          linarith
        calc
          ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) ^ 2 *
              (pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j)
              ≤ ((qBlock j ⬝ᵥ qBlock j)⁻¹ * (qBlock j ⬝ᵥ vj)) ^ 2 * (qBlock j ⬝ᵥ qBlock j) :=
                  mul_le_mul_of_nonneg_left hle_pq (sq_nonneg _)
          _ ≤ vj ⬝ᵥ vj := hcoef
  · ext ⟨j, a⟩
    simp only [Δ, mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp only [blockDiagonal'_apply_eq]
      by_cases hq0 : qBlock j ⬝ᵥ qBlock j = 0
      · have hB0 : B j = 0 := by simp [B, hq0]
        rw [hB0]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
        have hqzero : qBlock j = 0 := dotProduct_self_eq_zero.mp hq0
        have hp_nonpos : pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j ≤ 0 := by
          simpa [hqzero] using hpq_block j
        have hp_nonneg : 0 ≤ pBlock j ⬝ᵥ blockDiag' plant.PΔ j *ᵥ pBlock j := by
          simpa only [star_trivial] using
            (hPΔ_block_pos j).posSemidef.dotProduct_mulVec_nonneg (pBlock j)
        have hp0 : pBlock j = 0 :=
          (posDef_dotProduct_mulVec_eq_zero_iff (hPΔ_block_pos j) (pBlock j)).mp
            (le_antisymm hp_nonpos hp_nonneg)
        exact congrFun hp0 a
      · have hBne :
            B j = (qBlock j ⬝ᵥ qBlock j)⁻¹ • Matrix.of fun a b ↦ pBlock j a * qBlock j b := by
          change (if qBlock j ⬝ᵥ qBlock j = 0 then (0 : Matrix (nΔ j) (nΔ j) ℝ)
            else (qBlock j ⬝ᵥ qBlock j)⁻¹ • Matrix.of fun a b ↦ pBlock j a * qBlock j b) = _
          split_ifs
          rfl
        rw [hBne]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        have hterm :
            ∀ b : nΔ j,
              (qBlock j ⬝ᵥ qBlock j)⁻¹ * (pBlock j a * qBlock j b) * q ⟨j, b⟩ =
                ((qBlock j ⬝ᵥ qBlock j)⁻¹ * pBlock j a) * (qBlock j b * qBlock j b) := by
          intro b
          change (qBlock j ⬝ᵥ qBlock j)⁻¹ * (pBlock j a * qBlock j b) * qBlock j b =
            ((qBlock j ⬝ᵥ qBlock j)⁻¹ * pBlock j a) * (qBlock j b * qBlock j b)
          ring
        rw [Finset.sum_congr rfl fun b _ ↦ hterm b, ← Finset.mul_sum]
        have hdot : (∑ b : nΔ j, qBlock j b * qBlock j b) = qBlock j ⬝ᵥ qBlock j := rfl
        rw [hdot]
        have hcancel :
            (qBlock j ⬝ᵥ qBlock j)⁻¹ * pBlock j a * (qBlock j ⬝ᵥ qBlock j) = pBlock j a := by
          rw [mul_assoc, mul_comm (pBlock j a), ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
        exact hcancel.symm
    · intro k _ hk
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Matrix.blockDiagonal'_apply, hk.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-- **Erratum 1 (set non-equivalence without block-diagonal `P_Δ`)**:
In `arXiv:2204.02134v3` (lines 163--170), $P_\Delta \succ 0$ is not assumed to be block-diagonal
across the $\delta$ perturbation blocks. For $\delta = 2$, $n_\Delta = (1, 1)$, and the positive
definite matrix $P_\Delta = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$, the vectors
$p = (2/3, 2/3)^\top$ and $q = (1, 1)^\top$ satisfy `\eqref{eq:pq_Delta}` ($8/9 \le 1$ on both
blocks), yet no block-diagonal $\Delta = \mathrm{diag}(d_0, d_1)$ satisfies $\Delta^\top P_\Delta
\Delta \preccurlyeq I_2$ and $p = \Delta q$. -/
theorem erratum1_pqBlockBound_not_implies_exists_delta :
    ∃ (plant : LFTPlant Unit Unit Unit Unit 2 (fun _ ↦ Unit))
      (p q : (Σ _ : Fin 2, Unit) → ℝ),
      plant.pqBlockBound p q ∧ ¬ ∃ Δ ∈ plant.deltaSet, p = Δ *ᵥ q := by
  let PΔ : Matrix (Σ _ : Fin 2, Unit) (Σ _ : Fin 2, Unit) ℝ :=
    Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ ↦ if i = j then 2 else 1
  have hPΔ_symm : PΔ.IsSymm := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [PΔ, eq_comm]
  have hPΔ_pos : PΔ.PosDef := by
    refine posDef_of_diag_dom hPΔ_symm fun ⟨i, ⟨⟩⟩ ↦ ?_
    fin_cases i
    · have herase :
          (Finset.univ.erase (⟨0, ()⟩ : Σ _ : Fin 2, Unit)) = {⟨1, ()⟩} := by
        decide
      change ∑ j ∈ Finset.univ.erase (⟨0, ()⟩ : Σ _ : Fin 2, Unit), |PΔ ⟨0, ()⟩ j| <
        PΔ ⟨0, ()⟩ ⟨0, ()⟩
      rw [herase]
      norm_num [PΔ]
    · have herase :
          (Finset.univ.erase (⟨1, ()⟩ : Σ _ : Fin 2, Unit)) = {⟨0, ()⟩} := by
        decide
      change ∑ j ∈ Finset.univ.erase (⟨1, ()⟩ : Σ _ : Fin 2, Unit), |PΔ ⟨1, ()⟩ j| <
        PΔ ⟨1, ()⟩ ⟨1, ()⟩
      rw [herase]
      norm_num [PΔ]
  let plant : LFTPlant Unit Unit Unit Unit 2 (fun _ ↦ Unit) :=
    { A := 0
      B := 0
      Bp := 0
      Bw := 0
      Cq := 0
      Du := 0
      Dw := 0
      PΔ := PΔ
      Pw := 1
      F := 0
      G := 0
      Qx := 1
      Qu := 1
      hPΔ_pos := hPΔ_pos
      hPw_pos := PosDef.one
      hQx_pos := PosDef.one
      hQu_pos := PosDef.one }
  let p : (Σ _ : Fin 2, Unit) → ℝ := fun _ ↦ 2 / 3
  let q : (Σ _ : Fin 2, Unit) → ℝ := fun _ ↦ 1
  refine ⟨plant, p, q, fun j ↦ ?_, ?_⟩
  · have hp :
        p ⬝ᵥ ((blockProj (fun _ : Fin 2 ↦ Unit) j)ᵀ * plant.PΔ *
          blockProj (fun _ : Fin 2 ↦ Unit) j) *ᵥ p =
          (blockProj (fun _ : Fin 2 ↦ Unit) j *ᵥ p) ⬝ᵥ plant.PΔ *ᵥ
            (blockProj (fun _ : Fin 2 ↦ Unit) j *ᵥ p) :=
      dotProduct_transpose_mul_mul_mulVec _ plant.PΔ p p
    have hq :
        q ⬝ᵥ ((blockProj (fun _ : Fin 2 ↦ Unit) j)ᵀ *
          blockProj (fun _ : Fin 2 ↦ Unit) j) *ᵥ q =
          (blockProj (fun _ : Fin 2 ↦ Unit) j *ᵥ q) ⬝ᵥ
            (blockProj (fun _ : Fin 2 ↦ Unit) j *ᵥ q) := by
      have h1 :
          (blockProj (fun _ : Fin 2 ↦ Unit) j)ᵀ * blockProj (fun _ : Fin 2 ↦ Unit) j =
            (blockProj (fun _ : Fin 2 ↦ Unit) j)ᵀ * 1 * blockProj (fun _ : Fin 2 ↦ Unit) j := by
        rw [Matrix.mul_one]
      rw [h1, dotProduct_transpose_mul_mul_mulVec, one_mulVec]
    rw [hp, hq]
    fin_cases j <;>
    · simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        blockProj_def, Matrix.blockDiagonal'_apply, Fin.sum_univ_two, Fintype.sum_unique]
      norm_num [plant, PΔ, p, q]
  · rintro ⟨Δ, hΔ_mem, hpq⟩
    rw [LFTPlant.mem_deltaSet_iff] at hΔ_mem
    obtain ⟨hΔ_diag, hΔ_bound⟩ := hΔ_mem
    have h01 : Δ ⟨0, ()⟩ ⟨1, ()⟩ = 0 := hΔ_diag 0 1 (by decide) () ()
    have h10 : Δ ⟨1, ()⟩ ⟨0, ()⟩ = 0 := hΔ_diag 1 0 (by decide) () ()
    have h00 : Δ ⟨0, ()⟩ ⟨0, ()⟩ = 2 / 3 := by
      have hp0 := congrFun hpq ⟨0, ()⟩
      simp only [p, q, mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fin.sum_univ_two, Fintype.sum_unique, h01, add_zero, mul_one] at hp0
      exact hp0.symm
    have h11 : Δ ⟨1, ()⟩ ⟨1, ()⟩ = 2 / 3 := by
      have hp1 := congrFun hpq ⟨1, ()⟩
      simp only [p, q, mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Fin.sum_univ_two, Fintype.sum_unique, h10, zero_add, mul_one] at hp1
      exact hp1.symm
    let v : (Σ _ : Fin 2, Unit) → ℝ := fun _ ↦ 1
    have hdiff : 0 ≤ v ⬝ᵥ (1 - Δᵀ * plant.PΔ * Δ) *ᵥ v := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hΔ_bound).dotProduct_mulVec_nonneg v
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at hdiff
    simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, ← Finset.univ_sigma_univ,
      Finset.sum_sigma, Fin.sum_univ_two, Fintype.sum_unique, plant, PΔ, v,
      h00, h01, h10, h11] at hdiff
    norm_num at hdiff

end PerturbationEquivalence

/-! ### Section 3.1: Homothetic Ellipsoidal State Tubes and Affine Input Parameterization -/

section EllipsoidalTubes

variable {nx nu : Type*}

/-- Base ellipsoid `\bar{\mathcal{X}} = { x | xᵀ P x ≤ 1 }`
(`\eqref{eq:Ellipsoid_X0}` and `\eqref{eq:TermSetPara}`). -/
def baseEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) : Set (nx → ℝ) :=
  { x | x ⬝ᵥ P *ᵥ x ≤ 1 }

/-- Definitional expansion of `Papers.«arxiv-2204.02134».baseEllipsoid`. -/
lemma baseEllipsoid_def [Fintype nx] (P : Matrix nx nx ℝ) :
    baseEllipsoid P = { x | x ⬝ᵥ P *ᵥ x ≤ 1 } :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2204.02134».baseEllipsoid`. -/
@[simp, grind =]
lemma mem_baseEllipsoid_iff [Fintype nx] (P : Matrix nx nx ℝ) (x : nx → ℝ) :
    x ∈ baseEllipsoid P ↔ x ⬝ᵥ P *ᵥ x ≤ 1 :=
  Iff.rfl

/-- Zero belongs to `baseEllipsoid P`. -/
theorem zero_mem_baseEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) :
    (0 : nx → ℝ) ∈ baseEllipsoid P := by
  simp

/-- Parameterized homothetic tube ellipsoid
`\mathcal{X}(z, \alpha) = { x | (x - z)ᵀ P (x - z) ≤ \alpha^2 }`
(`\eqref{eq:TubeParameterization}`). -/
def tubeEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ) (α : ℝ) : Set (nx → ℝ) :=
  { x | (x - z) ⬝ᵥ P *ᵥ (x - z) ≤ α ^ 2 }

/-- Definitional expansion of `Papers.«arxiv-2204.02134».tubeEllipsoid`. -/
lemma tubeEllipsoid_def [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ) (α : ℝ) :
    tubeEllipsoid P z α = { x | (x - z) ⬝ᵥ P *ᵥ (x - z) ≤ α ^ 2 } :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2204.02134».tubeEllipsoid`. -/
@[simp, grind =]
lemma mem_tubeEllipsoid_iff [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ) (α : ℝ) (x : nx → ℝ) :
    x ∈ tubeEllipsoid P z α ↔ (x - z) ⬝ᵥ P *ᵥ (x - z) ≤ α ^ 2 :=
  Iff.rfl

/-- `tubeEllipsoid P 0 1` coincides with `baseEllipsoid P`. -/
@[simp]
theorem tubeEllipsoid_zero_one [Fintype nx] (P : Matrix nx nx ℝ) :
    tubeEllipsoid P 0 1 = baseEllipsoid P := by
  ext x
  simp

/-- Center `z` belongs to `tubeEllipsoid P z α`. -/
theorem center_mem_tubeEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ) (α : ℝ) :
    z ∈ tubeEllipsoid P z α := by
  rw [mem_tubeEllipsoid_iff, sub_self, mulVec_zero, dotProduct_zero]
  exact sq_nonneg α

/-- Homothetic Minkowski-sum characterization
`\mathcal{X}(z, \alpha) = z \oplus \alpha \bar{\mathcal{X}}` for strictly positive scaling `0 < α`
(`\eqref{eq:TubeParameterization}`). -/
theorem tubeEllipsoid_eq_vadd_smul_of_pos [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ)
    {α : ℝ} (hα : 0 < α) :
    tubeEllipsoid P z α = { x | ∃ e ∈ baseEllipsoid P, x = z + α • e } := by
  ext x
  simp only [mem_tubeEllipsoid_iff, mem_baseEllipsoid_iff, mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨α⁻¹ • (x - z), ?_, ?_⟩
    · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hid :
          α⁻¹ * (α⁻¹ * ((x - z) ⬝ᵥ P *ᵥ (x - z))) = ((x - z) ⬝ᵥ P *ᵥ (x - z)) / α ^ 2 := by
        ring
      rw [hid, div_le_one (sq_pos_of_pos hα)]
      exact hx
    · rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul, add_sub_cancel]
  · rintro ⟨e, he, rfl⟩
    rw [add_sub_cancel_left, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    calc
      α * (α * (e ⬝ᵥ P *ᵥ e)) = α ^ 2 * (e ⬝ᵥ P *ᵥ e) := by ring
      _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left he (sq_nonneg α)
      _ = α ^ 2 := mul_one _

/-- Homothetic Minkowski-sum characterization
`\mathcal{X}(z, \alpha) = z \oplus \alpha \bar{\mathcal{X}}` for all `0 ≤ α` when `P.PosDef`
(`\eqref{eq:TubeParameterization}`). -/
theorem tubeEllipsoid_eq_vadd_smul [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) (z : nx → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    tubeEllipsoid P z α = { x | ∃ e ∈ baseEllipsoid P, x = z + α • e } := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · ext x
    simp only [mem_tubeEllipsoid_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mem_baseEllipsoid_iff, zero_smul, add_zero, mem_ofPred_eq]
    constructor
    · intro hx
      have hnonneg : 0 ≤ (x - z) ⬝ᵥ P *ᵥ (x - z) := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x - z)
      have hsub : x - z = 0 :=
        (posDef_dotProduct_mulVec_eq_zero_iff hP (x - z)).mp (le_antisymm hx hnonneg)
      exact ⟨0, by simp, sub_eq_zero.mp hsub⟩
    · rintro ⟨_, -, rfl⟩
      simp
  · exact tubeEllipsoid_eq_vadd_smul_of_pos P z hpos

/-- Cholesky factor characterization `{ x | xᵀ P x ≤ 1 } = { x | ‖L x‖₂ ≤ 1 }` for `P = Lᵀ * L`
(`\eqref{eq:Ellipsoid_X0}`). -/
theorem mem_baseEllipsoid_iff_cholesky [Fintype nx] [DecidableEq nx] {P L : Matrix nx nx ℝ}
    (hL : P = Lᵀ * L) (x : nx → ℝ) :
    x ∈ baseEllipsoid P ↔ ‖L.toEuclideanLin (WithLp.toLp 2 x)‖ ≤ 1 := by
  rw [mem_baseEllipsoid_iff]
  have hnorm :
      x ⬝ᵥ P *ᵥ x = ‖L.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
    have hin := inner_transpose_mul_self_toEuclideanLin L (WithLp.toLp 2 x)
    rw [inner_toEuclideanLin_eq_dotProduct, ← hL] at hin
    exact hin
  rw [hnorm]
  constructor
  · intro hx
    have hsq : ‖L.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg zero_le_one] at habs
  · intro hx
    nlinarith [norm_nonneg (L.toEuclideanLin (WithLp.toLp 2 x))]

/-- Cholesky factor characterization of `tubeEllipsoid` for `0 ≤ α` and `P = Lᵀ * L`
(`\eqref{eq:TubeParameterization}`). -/
theorem mem_tubeEllipsoid_iff_cholesky [Fintype nx] [DecidableEq nx] {P L : Matrix nx nx ℝ}
    (hL : P = Lᵀ * L) (z : nx → ℝ) {α : ℝ} (hα : 0 ≤ α) (x : nx → ℝ) :
    x ∈ tubeEllipsoid P z α ↔ ‖L.toEuclideanLin (WithLp.toLp 2 (x - z))‖ ≤ α := by
  rw [mem_tubeEllipsoid_iff]
  have hnorm :
      (x - z) ⬝ᵥ P *ᵥ (x - z) = ‖L.toEuclideanLin (WithLp.toLp 2 (x - z))‖ ^ 2 := by
    have hin := inner_transpose_mul_self_toEuclideanLin L (WithLp.toLp 2 (x - z))
    rw [inner_toEuclideanLin_eq_dotProduct, ← hL] at hin
    exact hin
  rw [hnorm]
  constructor
  · intro hx
    have habs := sq_le_sq.mp hx
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hα] at habs
  · intro hx
    nlinarith [norm_nonneg (L.toEuclideanLin (WithLp.toLp 2 (x - z)))]

/-- Convexity of `tubeEllipsoid P z α` for positive definite `P`. -/
theorem convex_tubeEllipsoid [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) (z : nx → ℝ)
    (α : ℝ) :
    Convex ℝ (tubeEllipsoid P z α) := by
  have hSymm : P.IsSymm := hP.isHermitian
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_tubeEllipsoid_iff] at hx₁ hx₂ ⊢
  set e₁ : nx → ℝ := x₁ - z
  set e₂ : nx → ℝ := x₂ - z
  have hsub : (a • x₁ + b • x₂) - z = a • e₁ + b • e₂ := by
    ext i
    simp only [e₁, e₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x₁ i + b * x₂ i - z i = a * x₁ i + b * x₂ i - (a + b) * z i := by rw [hab, one_mul]
      _ = a * (x₁ i - z i) + b * (x₂ i - z i) := by ring
  rw [hsub]
  have hcomm : e₂ ⬝ᵥ P *ᵥ e₁ = e₁ ⬝ᵥ P *ᵥ e₂ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hquad_diff : 0 ≤ (e₁ - e₂) ⬝ᵥ P *ᵥ (e₁ - e₂) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (e₁ - e₂)
  have hexp_diff :
      (e₁ - e₂) ⬝ᵥ P *ᵥ (e₁ - e₂) =
        e₁ ⬝ᵥ P *ᵥ e₁ - 2 * (e₁ ⬝ᵥ P *ᵥ e₂) + e₂ ⬝ᵥ P *ᵥ e₂ := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hcross : 2 * (e₁ ⬝ᵥ P *ᵥ e₂) ≤ e₁ ⬝ᵥ P *ᵥ e₁ + e₂ ⬝ᵥ P *ᵥ e₂ := by linarith
  have hexp_comb :
      (a • e₁ + b • e₂) ⬝ᵥ P *ᵥ (a • e₁ + b • e₂) =
        a ^ 2 * (e₁ ⬝ᵥ P *ᵥ e₁) + 2 * a * b * (e₁ ⬝ᵥ P *ᵥ e₂) + b ^ 2 * (e₂ ⬝ᵥ P *ᵥ e₂) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hcomm]
    ring
  rw [hexp_comb]
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
  calc
    a ^ 2 * (e₁ ⬝ᵥ P *ᵥ e₁) + 2 * a * b * (e₁ ⬝ᵥ P *ᵥ e₂) + b ^ 2 * (e₂ ⬝ᵥ P *ᵥ e₂)
        = a ^ 2 * (e₁ ⬝ᵥ P *ᵥ e₁) + (a * b) * (2 * (e₁ ⬝ᵥ P *ᵥ e₂)) +
            b ^ 2 * (e₂ ⬝ᵥ P *ᵥ e₂) := by ring
    _ ≤ a ^ 2 * (e₁ ⬝ᵥ P *ᵥ e₁) + (a * b) * (e₁ ⬝ᵥ P *ᵥ e₁ + e₂ ⬝ᵥ P *ᵥ e₂) +
          b ^ 2 * (e₂ ⬝ᵥ P *ᵥ e₂) := by gcongr
    _ = a * (a + b) * (e₁ ⬝ᵥ P *ᵥ e₁) + (a + b) * b * (e₂ ⬝ᵥ P *ᵥ e₂) := by ring
    _ = a * (e₁ ⬝ᵥ P *ᵥ e₁) + b * (e₂ ⬝ᵥ P *ᵥ e₂) := by rw [hab, mul_one, one_mul]
    _ ≤ a * α ^ 2 + b * α ^ 2 := by gcongr
    _ = (a + b) * α ^ 2 := by ring
    _ = α ^ 2 := by rw [hab, one_mul]

/-- Convexity of `baseEllipsoid P` for positive definite `P`. -/
theorem convex_baseEllipsoid [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    Convex ℝ (baseEllipsoid P) := by
  simpa only [tubeEllipsoid_zero_one] using convex_tubeEllipsoid hP 0 1

/-- Closedness of `tubeEllipsoid P z α`. -/
theorem isClosed_tubeEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ) (α : ℝ) :
    IsClosed (tubeEllipsoid P z α) := by
  rw [tubeEllipsoid_def]
  exact isClosed_le (by fun_prop) continuous_const

/-- Closedness of `baseEllipsoid P`. -/
theorem isClosed_baseEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) : IsClosed (baseEllipsoid P) := by
  simpa only [tubeEllipsoid_zero_one] using isClosed_tubeEllipsoid P 0 1

/-- Quadratic coercivity lower bound for positive definite real matrices:
`∃ m > 0, ∀ y, m * ‖y‖ ^ 2 ≤ y ⬝ᵥ P *ᵥ y`. -/
theorem exists_pos_dotProduct_mulVec_ge [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : nx → ℝ, m * ‖y‖ ^ 2 ≤ y ⬝ᵥ P *ᵥ y := by
  classical
  by_cases hne : Nonempty nx
  · obtain ⟨i₀⟩ := hne
    let e₀ : nx → ℝ := Pi.single i₀ 1
    have he₀ : e₀ ∈ Metric.sphere (0 : nx → ℝ) 1 := by simp [e₀, Pi.norm_single]
    have hcont : Continuous fun y : nx → ℝ ↦ y ⬝ᵥ P *ᵥ y := by fun_prop
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : nx → ℝ) 1).exists_isMinOn ⟨e₀, he₀⟩ hcont.continuousOn
    have hy₀_ne : y₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨y₀, hy₀_mem⟩
    have hm_pos : 0 < y₀ ⬝ᵥ P *ᵥ y₀ := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos hy₀_ne
    refine ⟨y₀ ⬝ᵥ P *ᵥ y₀, hm_pos, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hunit : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : nx → ℝ) 1 := by
        simp [norm_smul, hny.ne']
      have hle : y₀ ⬝ᵥ P *ᵥ y₀ ≤ (‖y‖⁻¹ • y) ⬝ᵥ P *ᵥ (‖y‖⁻¹ • y) := hy₀_min hunit
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hle
      have hid : ‖y‖⁻¹ * (‖y‖⁻¹ * (y ⬝ᵥ P *ᵥ y)) = (y ⬝ᵥ P *ᵥ y) / ‖y‖ ^ 2 := by ring
      rw [hid, le_div_iff₀ (sq_pos_of_pos hny)] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hy0 : y = 0 := funext fun i ↦ (not_nonempty_iff.mp hne).elim i
    simp [hy0]

/-- Quadratic upper bound for any real square matrix:
`∃ M > 0, ∀ y, y ⬝ᵥ Q *ᵥ y ≤ M * ‖y‖ ^ 2`. -/
theorem exists_pos_dotProduct_mulVec_le [Fintype nx] (Q : Matrix nx nx ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : nx → ℝ, y ⬝ᵥ Q *ᵥ y ≤ M * ‖y‖ ^ 2 := by
  refine ⟨1 + ∑ i : nx, ∑ j : nx, |Q i j|, by positivity, fun y ↦ ?_⟩
  have hsum_le : y ⬝ᵥ Q *ᵥ y ≤ (∑ i : nx, ∑ j : nx, |Q i j|) * ‖y‖ ^ 2 := by
    calc
      y ⬝ᵥ Q *ᵥ y = ∑ i : nx, ∑ j : nx, y i * (Q i j * y j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : nx, ∑ j : nx, |y i * (Q i j * y j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ i : nx, ∑ j : nx, |Q i j| * (|y i| * |y j|) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        ring
      _ ≤ ∑ i : nx, ∑ j : nx, |Q i j| * (‖y‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm y j) (abs_nonneg _) (norm_nonneg _)
      _ = (∑ i : nx, ∑ j : nx, |Q i j|) * ‖y‖ ^ 2 := by
        simp only [← Finset.sum_mul, sq]
  have hnonneg : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  linarith

/-- For any positive definite `P` and symmetric `Q`, there exists `c > 0` such that `Q ≤ c • P`. -/
theorem exists_pos_smul_posDef_le [Finite nx] {P Q : Matrix nx nx ℝ} (hP : P.PosDef)
    (hQ : Q.IsSymm) :
    ∃ c : ℝ, 0 < c ∧ Q ≤ c • P := by
  classical
  let _ : Fintype nx := Fintype.ofFinite nx
  obtain ⟨m, hm_pos, hm_ge⟩ := exists_pos_dotProduct_mulVec_ge hP
  obtain ⟨M, hM_pos, hM_le⟩ := exists_pos_dotProduct_mulVec_le Q
  refine ⟨M / m + 1, by positivity, ?_⟩
  rw [← sub_nonpos, le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [IsSymm, transpose_sub, transpose_smul,
      (isHermitian_iff_isSymm.mp hP.isHermitian).eq, hQ.eq]
  · rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 := hm_ge y
    have h2 := hM_le y
    have hid : (M / m + 1) * (m * ‖y‖ ^ 2) = M * ‖y‖ ^ 2 + m * ‖y‖ ^ 2 := by
      field_simp [hm_pos.ne']
    have h3 : (M / m + 1) * (m * ‖y‖ ^ 2) ≤ (M / m + 1) * (y ⬝ᵥ P *ᵥ y) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ m * ‖y‖ ^ 2 := by positivity
    linarith

/-- Compactness of `tubeEllipsoid P z α` for positive definite `P`. -/
theorem isCompact_tubeEllipsoid [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) (z : nx → ℝ)
    (α : ℝ) :
    IsCompact (tubeEllipsoid P z α) := by
  obtain ⟨m, hm_pos, hm_ge⟩ := exists_pos_dotProduct_mulVec_ge hP
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tubeEllipsoid P z α, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨|α| / √m + ‖z‖, fun x hx ↦ ?_⟩
  rw [mem_tubeEllipsoid_iff] at hx
  have h1 : m * ‖x - z‖ ^ 2 ≤ α ^ 2 := le_trans (hm_ge (x - z)) hx
  have hsqrt_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
  have hsq : (√m * ‖x - z‖) ^ 2 ≤ |α| ^ 2 := by
    calc
      (√m * ‖x - z‖) ^ 2 = (√m) ^ 2 * ‖x - z‖ ^ 2 := by ring
      _ = m * ‖x - z‖ ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
      _ ≤ α ^ 2 := h1
      _ = |α| ^ 2 := (sq_abs α).symm
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (mul_nonneg hsqrt_pos.le (norm_nonneg _)), abs_abs] at habs
  have hnorm_sub : ‖x - z‖ ≤ |α| / √m := (le_div_iff₀' hsqrt_pos).mpr habs
  have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    calc
      ‖x‖ = ‖(x - z) + z‖ := by simp
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
  linarith

/-- Compactness of `baseEllipsoid P` for positive definite `P`. -/
theorem isCompact_baseEllipsoid [Fintype nx] {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    IsCompact (baseEllipsoid P) := by
  simpa only [tubeEllipsoid_zero_one] using isCompact_tubeEllipsoid hP 0 1

/-- For `0 < α`, the center `z` lies in the topological interior of `tubeEllipsoid P z α`. -/
theorem center_mem_interior_tubeEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) (z : nx → ℝ)
    {α : ℝ} (hα : 0 < α) :
    z ∈ interior (tubeEllipsoid P z α) := by
  refine mem_interior.mpr ⟨{ x | (x - z) ⬝ᵥ P *ᵥ (x - z) < α ^ 2 }, ?_, ?_, ?_⟩
  · intro x (hx : (x - z) ⬝ᵥ P *ᵥ (x - z) < α ^ 2)
    exact le_of_lt hx
  · exact isOpen_lt (by fun_prop) continuous_const
  · simp [sq_pos_of_pos hα]

/-- Zero lies in the topological interior of `baseEllipsoid P`. -/
theorem zero_mem_interior_baseEllipsoid [Fintype nx] (P : Matrix nx nx ℝ) :
    (0 : nx → ℝ) ∈ interior (baseEllipsoid P) := by
  simpa only [tubeEllipsoid_zero_one] using center_mem_interior_tubeEllipsoid P 0 zero_lt_one

/-- Affine tube MPC control law `u = K (x - z) + v` (`\eqref{eq:InputParameterization}`). -/
def tubeControlLaw [Fintype nx] (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) (x : nx → ℝ) :
    nu → ℝ :=
  K *ᵥ (x - z) + v

/-- Definitional expansion of `Papers.«arxiv-2204.02134».tubeControlLaw`. -/
lemma tubeControlLaw_def [Fintype nx] (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ)
    (x : nx → ℝ) :
    tubeControlLaw K z v x = K *ᵥ (x - z) + v :=
  rfl

/-- Evaluation of `Papers.«arxiv-2204.02134».tubeControlLaw` at the center `z`. -/
@[simp]
lemma tubeControlLaw_self [Fintype nx] (K : Matrix nu nx ℝ) (z : nx → ℝ) (v : nu → ℝ) :
    tubeControlLaw K z v z = v := by
  simp [tubeControlLaw_def]

/-- Bridge connecting `baseEllipsoid P` to `Matrix.quadraticEllipsoid 0 P⁻¹` when `P.PosDef`. -/
theorem mem_baseEllipsoid_iff_mem_quadraticEllipsoid [Fintype nx] [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (x : nx → ℝ) :
    x ∈ baseEllipsoid P ↔ WithLp.toLp 2 x ∈ Matrix.quadraticEllipsoid 0 P⁻¹ := by
  rw [mem_baseEllipsoid_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct]
  let _ : Invertible P⁻¹ := invertibleOfRightInverse P⁻¹ P (posDef_inv_mul_self hP)
  have hinv : P⁻¹⁻¹ = P := Matrix.inv_eq_right_inv (posDef_inv_mul_self hP)
  have h_of : (WithLp.toLp 2 x - (0 : EuclideanSpace ℝ nx)).ofLp = x := by
    ext i
    simp
  rw [hinv, h_of]

/-- Bridge connecting `tubeEllipsoid P z α` to `Matrix.quadraticEllipsoid` when `P.PosDef` and
`0 < α`. -/
theorem mem_tubeEllipsoid_iff_mem_quadraticEllipsoid [Fintype nx] [DecidableEq nx]
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (z : nx → ℝ) {α : ℝ} (hα : 0 < α) (x : nx → ℝ) :
    x ∈ tubeEllipsoid P z α ↔
      WithLp.toLp 2 x ∈ Matrix.quadraticEllipsoid (WithLp.toLp 2 z) (α ^ 2 • P⁻¹) := by
  rw [mem_tubeEllipsoid_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct]
  have ha2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hsc : α ^ 2 * (α ^ 2)⁻¹ = (1 : ℝ) := mul_inv_cancel₀ ha2
  have hmul : (α ^ 2 • P⁻¹) * ((α ^ 2)⁻¹ • P) = 1 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, posDef_inv_mul_self hP, hsc,
      one_smul]
  let _ : Invertible (α ^ 2 • P⁻¹) :=
    invertibleOfRightInverse (α ^ 2 • P⁻¹) ((α ^ 2)⁻¹ • P) hmul
  have hinv_eq : (α ^ 2 • P⁻¹)⁻¹ = (α ^ 2)⁻¹ • P :=
    Matrix.inv_eq_right_inv hmul
  have h_of : (WithLp.toLp 2 x - WithLp.toLp 2 z).ofLp = x - z := rfl
  rw [hinv_eq, h_of, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have ha2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [inv_mul_le_iff₀ ha2_pos, mul_one]

end EllipsoidalTubes

end Papers.arxiv_2204_02134
