module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v1),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.CostReformulations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Terminal Set, Controller, and Contractivity Design (`arXiv:2204.02134v1`)

Formalization of Section 3.4 (equations `\eqref{eq:Invariance_normal}`–`\eqref{eq:OfflineOpt}`,
Proposition 4) of *Scalable tube model predictive control of uncertain linear systems using
ellipsoidal sets* (`arXiv:2204.02134v1`):

1. **Terminal robust positive invariance (`\eqref{eq:Invariance_normal}` and
   `\eqref{eq:Invariance_def}`)**:
   `Papers.«arxiv-2204.02134».IsTerminalInvariant`, its bridge
   `Papers.«arxiv-2204.02134».isTerminalInvariant_iff_isRobustPositiveInvariantSet` to canonical
   `Dynamics.IsRobustPositiveInvariantSet`, `Papers.«arxiv-2204.02134».IsTubeTerminalInvariant`,
   and `Papers.«arxiv-2204.02134».tubeTerminalInvariant_of_terminalInvariant`.
2. **Offline invariance LMI (`\eqref{eq:Invariance1}`–`\eqref{eq:Invariance2}`, Proposition 4)**:
   `Papers.«arxiv-2204.02134».invarianceLMI`, energy decay bounds
   `Papers.«arxiv-2204.02134».invarianceLMI_quadratic_bound_delta` and
   `Papers.«arxiv-2204.02134».invarianceLMI_quadratic_bound`, terminal invariance
   `Papers.«arxiv-2204.02134».proposition_4_invariance`, and the explicit one-step candidate
   inclusion LMI builder `Papers.«arxiv-2204.02134».candidate_inclusionLMI_of_invarianceLMI`.
3. **Offline polytopic constraint LMI (`\eqref{eq:Constr_off}`) and `\lambda_c`-contractivity
   (`\eqref{eq:Contractivity_cond}`)**:
   `Papers.«arxiv-2204.02134».offlineConstraintLMI`,
   `Papers.«arxiv-2204.02134».offlineConstraintLMI_iff`,
   `Papers.«arxiv-2204.02134».IsTerminalContractiveLFT`,
   `Papers.«arxiv-2204.02134».IsTerminalContractivePQ`,
   `Papers.«arxiv-2204.02134».contractive_lft_of_invarianceLMI`, and
   `Papers.«arxiv-2204.02134».contractive_pq_of_invarianceLMI_of_isBlockDiag`.
4. **Offline semidefinite program (`\eqref{eq:OfflineOpt}`)**:
   `Papers.«arxiv-2204.02134».OfflineSolution`, `Papers.«arxiv-2204.02134».IsOfflineFeasible`,
   and extracted terminal controller `P, K` guarantees.

## Main declarations

- `Papers.«arxiv-2204.02134».IsTerminalInvariant`,
  `Papers.«arxiv-2204.02134».isTerminalInvariant_iff_isRobustPositiveInvariantSet`,
  `Papers.«arxiv-2204.02134».IsTubeTerminalInvariant`,
  `Papers.«arxiv-2204.02134».tubeTerminalInvariant_of_terminalInvariant`.
- `Papers.«arxiv-2204.02134».InvarianceIdx`, `Papers.«arxiv-2204.02134».invarianceVec`,
  `Papers.«arxiv-2204.02134».invarianceLMI`,
  `Papers.«arxiv-2204.02134».dotProduct_invarianceLMI_mulVec`,
  `Papers.«arxiv-2204.02134».invarianceLMI_quadratic_bound_delta`,
  `Papers.«arxiv-2204.02134».invarianceLMI_quadratic_bound`,
  `Papers.«arxiv-2204.02134».proposition_4_invariance`,
  `Papers.«arxiv-2204.02134».candidate_inclusionLMI_of_invarianceLMI`.
- `Papers.«arxiv-2204.02134».offlineConstraintLMI`,
  `Papers.«arxiv-2204.02134».offlineConstraintLMI_iff`.
- `Papers.«arxiv-2204.02134».IsTerminalContractiveLFT`,
  `Papers.«arxiv-2204.02134».IsTerminalContractivePQ`,
  `Papers.«arxiv-2204.02134».contractive_lft_of_invarianceLMI`,
  `Papers.«arxiv-2204.02134».contractive_pq_of_invarianceLMI_of_isBlockDiag`.
- `Papers.«arxiv-2204.02134».OfflineSolution`,
  `Papers.«arxiv-2204.02134».IsOfflineFeasible`.

## Source correspondence

- `\eqref{eq:Invariance_normal}` and `\eqref{eq:Invariance_def}`
  (`main.tex`, lines 590--602):
  `Papers.«arxiv-2204.02134».IsTerminalInvariant`,
  `Papers.«arxiv-2204.02134».IsTubeTerminalInvariant`.
- Proposition 4 (`\label{Prop:Invariance}`, `\eqref{eq:Invariance1}`--`\eqref{eq:Invariance2}`,
  lines 610--625):
  `Papers.«arxiv-2204.02134».invarianceLMI`,
  `Papers.«arxiv-2204.02134».proposition_4_invariance`.
- `\eqref{eq:Constr_off}` (lines 684--693):
  `Papers.«arxiv-2204.02134».offlineConstraintLMI`,
  `Papers.«arxiv-2204.02134».offlineConstraintLMI_iff`.
- `\eqref{eq:Contractivity_cond}` (lines 695--700):
  `Papers.«arxiv-2204.02134».IsTerminalContractiveLFT`,
  `Papers.«arxiv-2204.02134».IsTerminalContractivePQ`,
  `Papers.«arxiv-2204.02134».contractive_lft_of_invarianceLMI`,
  `Papers.«arxiv-2204.02134».contractive_pq_of_invarianceLMI_of_isBlockDiag`.
- `\eqref{eq:OfflineOpt}` (lines 713--722):
  `Papers.«arxiv-2204.02134».OfflineSolution`,
  `Papers.«arxiv-2204.02134».IsOfflineFeasible`.

## Formalization notes

- **Contractivity under `\eqref{eq:pq_Delta}` (`\eqref{eq:Contractivity_cond}`, line 699)**: along
  actual LFT perturbations `p = Δ (C_q + D_u K) x` (`Δ ∈ \mathcal{D}`), `\eqref{eq:Invariance}`
  implies `λ_c`-contractivity for any `λ_c ≥ √τ_{1,O}` without extra structure on `P_Δ`
  (`Papers.«arxiv-2204.02134».contractive_lft_of_invarianceLMI`); when `P_Δ` is block-diagonal,
  the same bound also holds for all `(x, p)` satisfying the componentwise bound
  `\eqref{eq:pq_Delta}` with `w = 0`
  (`Papers.«arxiv-2204.02134».contractive_pq_of_invarianceLMI_of_isBlockDiag`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

/-! ### Section 3.4: Terminal Set Invariance and Offline Invariance LMI (`Prop:Invariance`) -/

section TerminalInvariance

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Robust positive invariance of `baseEllipsoid P` under terminal state feedback `u = K x`
(`\eqref{eq:Invariance_normal}`). -/
def IsTerminalInvariant
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) : Prop :=
  ∀ x ∈ baseEllipsoid P, ∀ Δ ∈ plant.deltaSet, ∀ w ∈ plant.disturbanceSet,
    plant.closedLoopStep Δ x (K *ᵥ x) w ∈ baseEllipsoid P

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsTerminalInvariant`. -/
lemma isTerminalInvariant_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) :
    IsTerminalInvariant plant P K =
      (∀ x ∈ baseEllipsoid P, ∀ Δ ∈ plant.deltaSet, ∀ w ∈ plant.disturbanceSet,
        plant.closedLoopStep Δ x (K *ᵥ x) w ∈ baseEllipsoid P) :=
  rfl

/-- Bridge connecting `IsTerminalInvariant` to canonical `Dynamics.IsRobustPositiveInvariantSet`
with disturbance pairs `(Δ, w) ∈ plant.deltaSet ×ˢ plant.disturbanceSet`. -/
theorem isTerminalInvariant_iff_isRobustPositiveInvariantSet
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) :
    IsTerminalInvariant plant P K ↔
      Dynamics.IsRobustPositiveInvariantSet
        (fun x (dw : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ × (nw → ℝ)) ↦
          plant.closedLoopStep dw.1 x (K *ᵥ x) dw.2)
        (baseEllipsoid P)
        (plant.deltaSet ×ˢ plant.disturbanceSet)
        (baseEllipsoid P) := by
  simp only [isTerminalInvariant_def, Dynamics.isRobustPositiveInvariantSet_iff, Subset.rfl,
    true_and, mem_prod, and_imp, Prod.forall]
  constructor
  · intro h x hx Δ w hΔ hw
    exact h x hx Δ hΔ w hw
  · intro h x hx Δ hΔ w hw
    exact h x hx Δ w hΔ hw

/-- Set-dynamics invariance of the ellipsoidal tube under terminal state feedback `u = K x`
(`\eqref{eq:Invariance_def}`). -/
def IsTubeTerminalInvariant
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) : Prop :=
  ∀ (z : nx → ℝ) (α : ℝ), tubeEllipsoid P z α ⊆ baseEllipsoid P →
    ∃ (z_next : nx → ℝ) (α_next : ℝ), 0 < α_next ∧
      tubeEllipsoid P z_next α_next ⊆ baseEllipsoid P ∧
      ∀ x ∈ tubeEllipsoid P z α, ∀ Δ ∈ plant.deltaSet, ∀ w ∈ plant.disturbanceSet,
        plant.closedLoopStep Δ x (K *ᵥ x) w ∈ tubeEllipsoid P z_next α_next

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsTubeTerminalInvariant`. -/
lemma isTubeTerminalInvariant_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) :
    IsTubeTerminalInvariant plant P K =
      (∀ (z : nx → ℝ) (α : ℝ), tubeEllipsoid P z α ⊆ baseEllipsoid P →
        ∃ (z_next : nx → ℝ) (α_next : ℝ), 0 < α_next ∧
          tubeEllipsoid P z_next α_next ⊆ baseEllipsoid P ∧
          ∀ x ∈ tubeEllipsoid P z α, ∀ Δ ∈ plant.deltaSet, ∀ w ∈ plant.disturbanceSet,
            plant.closedLoopStep Δ x (K *ᵥ x) w ∈ tubeEllipsoid P z_next α_next) :=
  rfl

/-- Pointwise robust positive invariance of `baseEllipsoid P` (`\eqref{eq:Invariance_normal}`)
implies homothetic tube invariance `\eqref{eq:Invariance_def}` via `(z⁺, α⁺) = (0, 1)`. -/
theorem tubeTerminalInvariant_of_terminalInvariant
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (hInv : IsTerminalInvariant plant P K) :
    IsTubeTerminalInvariant plant P K := by
  intro z α hSub
  refine ⟨0, 1, zero_lt_one, by simp, fun x hx Δ hΔ w hw ↦ ?_⟩
  rw [tubeEllipsoid_zero_one]
  exact hInv x (hSub hx) Δ hΔ w hw

/-- Index type for the 5-block offline invariance LMI (`\eqref{eq:Invariance1}`). -/
abbrev InvarianceIdx (nx nw : Type*) {δ : ℕ} (nΔ : Fin δ → Type*) : Type _ :=
  ((nx ⊕ (Σ j, nΔ j)) ⊕ nw) ⊕ (nx ⊕ (Σ j, nΔ j))

/-- Block vector constructor for `Papers.«arxiv-2204.02134».InvarianceIdx`. -/
def invarianceVec (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ)
    (u₄ : nx → ℝ) (u₅ : (Σ j, nΔ j) → ℝ) : InvarianceIdx nx nw nΔ → ℝ :=
  Sum.elim (Sum.elim (Sum.elim u₁ u₂) u₃) (Sum.elim u₄ u₅)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».invarianceVec`. -/
lemma invarianceVec_def (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ)
    (u₄ : nx → ℝ) (u₅ : (Σ j, nΔ j) → ℝ) :
    invarianceVec u₁ u₂ u₃ u₄ u₅ =
      Sum.elim (Sum.elim (Sum.elim u₁ u₂) u₃) (Sum.elim u₄ u₅) :=
  rfl

/-- Offline terminal invariance LMI block matrix `\eqref{eq:Invariance1}` in decision variables
`(P⁻¹, Y, τ_{1,O}, T_{2,O}, τ_{3,O})`. -/
def invarianceLMI
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ)
    (τ₁O : ℝ) (τ₂O : Fin δ → ℝ) (τ₃O : ℝ) :
    Matrix (InvarianceIdx nx nw nΔ) (InvarianceIdx nx nw nΔ) ℝ :=
  let T₂ := blockScale nΔ τ₂O
  let M₁₁ :=
    fromBlocks
      (fromBlocks (-τ₁O • Pinv) 0 0 (-T₂ * plant.PΔ))
      0
      0
      (-τ₃O • plant.Pw)
  let Btop : Matrix (nx ⊕ (Σ j, nΔ j)) (nx ⊕ (Σ j, nΔ j)) ℝ :=
    fromBlocks (Pinv * plant.Aᵀ + Yᵀ * plant.Bᵀ) (Pinv * plant.Cqᵀ + Yᵀ * plant.Duᵀ)
      (T₂ * plant.Bpᵀ) 0
  let Bbot : Matrix nw (nx ⊕ (Σ j, nΔ j)) ℝ :=
    fromCols₂ plant.Bwᵀ plant.Dwᵀ
  let M₁₂ : Matrix ((nx ⊕ (Σ j, nΔ j)) ⊕ nw) (nx ⊕ (Σ j, nΔ j)) ℝ :=
    fromRows₂ Btop Bbot
  let M₂₂ := fromBlocks (-Pinv) 0 0 (-T₂)
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».invarianceLMI`. -/
lemma invarianceLMI_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ)
    (τ₁O : ℝ) (τ₂O : Fin δ → ℝ) (τ₃O : ℝ) :
    invarianceLMI plant Pinv Y τ₁O τ₂O τ₃O =
      let T₂ := blockScale nΔ τ₂O
      let M₁₁ :=
        fromBlocks
          (fromBlocks (-τ₁O • Pinv) 0 0 (-T₂ * plant.PΔ))
          0
          0
          (-τ₃O • plant.Pw)
      let Btop : Matrix (nx ⊕ (Σ j, nΔ j)) (nx ⊕ (Σ j, nΔ j)) ℝ :=
        fromBlocks (Pinv * plant.Aᵀ + Yᵀ * plant.Bᵀ) (Pinv * plant.Cqᵀ + Yᵀ * plant.Duᵀ)
          (T₂ * plant.Bpᵀ) 0
      let Bbot : Matrix nw (nx ⊕ (Σ j, nΔ j)) ℝ :=
        fromCols₂ plant.Bwᵀ plant.Dwᵀ
      let M₁₂ := fromRows₂ Btop Bbot
      let M₂₂ := fromBlocks (-Pinv) 0 0 (-T₂)
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».invarianceLMI`. -/
theorem dotProduct_invarianceLMI_mulVec
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {Pinv : Matrix nx nx ℝ} (hPinv : Pinv.IsSymm)
    (Y : Matrix nu nx ℝ) (τ₁O : ℝ) (τ₂O : Fin δ → ℝ) (τ₃O : ℝ)
    (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) (u₃ : nw → ℝ)
    (u₄ : nx → ℝ) (u₅ : (Σ j, nΔ j) → ℝ) :
    invarianceVec u₁ u₂ u₃ u₄ u₅ ⬝ᵥ
        invarianceLMI plant Pinv Y τ₁O τ₂O τ₃O *ᵥ invarianceVec u₁ u₂ u₃ u₄ u₅ =
      -τ₁O * (u₁ ⬝ᵥ Pinv *ᵥ u₁)
      - u₂ ⬝ᵥ (blockScale nΔ τ₂O * plant.PΔ) *ᵥ u₂
      - τ₃O * (u₃ ⬝ᵥ plant.Pw *ᵥ u₃)
      - u₄ ⬝ᵥ Pinv *ᵥ u₄
      - u₅ ⬝ᵥ blockScale nΔ τ₂O *ᵥ u₅
      + 2 * u₄ ⬝ᵥ (plant.A *ᵥ (Pinv *ᵥ u₁) + plant.B *ᵥ (Y *ᵥ u₁) +
          plant.Bp *ᵥ (blockScale nΔ τ₂O *ᵥ u₂) + plant.Bw *ᵥ u₃)
      + 2 * u₅ ⬝ᵥ (plant.Cq *ᵥ (Pinv *ᵥ u₁) + plant.Du *ᵥ (Y *ᵥ u₁) + plant.Dw *ᵥ u₃) := by
  rw [invarianceLMI_def, invarianceVec_def]
  dsimp only
  rw [dotProduct_fromBlocks_symm_mulVec, dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec,
    dotProduct_fromBlocks_mulVec]
  rw [fromRows₂_transpose, fromCols₂_mulVec_elim, fromBlocks_transpose_eq, fromCols₂_transpose,
    fromRows₂_mulVec, fromBlocks_mulVec_elim, dotProduct_add, sumElim_dotProduct_sumElim,
    sumElim_dotProduct_sumElim]
  have hT₂_symm : (blockScale nΔ τ₂O)ᵀ = blockScale nΔ τ₂O :=
    (isHermitian_iff_isSymm.mp (blockScale_isHermitian nΔ τ₂O)).eq
  simp only [Matrix.neg_mul, neg_mulVec, smul_mulVec, zero_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, dotProduct_zero, add_zero, transpose_add, transpose_mul, transpose_zero,
    transpose_transpose, hPinv.eq, hT₂_symm, add_mulVec, mulVec_mulVec, dotProduct_add]
  ring

/-- Core energy inequality from `\eqref{eq:Invariance1}` for LFT perturbations `p = Δ q`
(`Δ ∈ plant.deltaSet`): whenever `invarianceLMI ≤ 0` with `P ≻ 0` and positive perturbation
multipliers `τ₂O > 0`, every transition `x⁺ = (A + B K) x + B_p Δ (C_q x + D_u K x + D_w w) + B_w w`
satisfies `x⁺ᵀ P x⁺ ≤ τ_{1,O} xᵀ P x + τ_{3,O} wᵀ P_w w` without requiring block-diagonality of
`P_Δ`. -/
theorem invarianceLMI_quadratic_bound_delta
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (τ₁O : ℝ) (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0)
    (x : nx → ℝ) {Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : Δ ∈ plant.deltaSet)
    (w : nw → ℝ) :
    let p := Δ *ᵥ plant.perturbationOutput x (K *ᵥ x) w
    plant.nextState x (K *ᵥ x) p w ⬝ᵥ P *ᵥ plant.nextState x (K *ᵥ x) p w ≤
      τ₁O * (x ⬝ᵥ P *ᵥ x) + τ₃O * (w ⬝ᵥ plant.Pw *ᵥ w) := by
  classical
  dsimp only
  rw [LFTPlant.mem_deltaSet_iff] at hΔ
  obtain ⟨hΔ_diag, hΔ_bound⟩ := hΔ
  set T₂ := blockScale nΔ τ₂O
  set q : (Σ j, nΔ j) → ℝ := plant.perturbationOutput x (K *ᵥ x) w
  set p : (Σ j, nΔ j) → ℝ := Δ *ᵥ q
  set x_next : nx → ℝ := plant.nextState x (K *ᵥ x) p w
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  have hPinv_symm : P⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPinv.isHermitian
  have hT₂_comm : T₂ * plant.PΔ = plant.PΔ * T₂ := by
    have hSymm : (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O).IsSymm :=
      (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).1
    have hneg_comm : (-T₂ * plant.PΔ)ᵀ = -T₂ * plant.PΔ := by
      ext i j
      change (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O)
          (Sum.inl (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inl (Sum.inr i))) =
        (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O)
          (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))
      exact hSymm.apply (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))
    have hPΔ_symm : plant.PΔᵀ = plant.PΔ :=
      (isHermitian_iff_isSymm.mp plant.hPΔ_pos.isHermitian).eq
    have hT₂_symm : T₂ᵀ = T₂ := blockScale_transpose nΔ τ₂O
    calc
      T₂ * plant.PΔ = -(-T₂ * plant.PΔ) := by rw [← neg_mul, neg_neg]
      _ = -(-T₂ * plant.PΔ)ᵀ := by rw [hneg_comm]
      _ = plant.PΔ * T₂ := by
        rw [transpose_mul, transpose_neg, hPΔ_symm, hT₂_symm, Matrix.mul_neg, neg_neg]
  let σ : Fin δ → ℝ := fun j ↦ (√(τ₂O j))⁻¹
  let R : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockScale nΔ σ
  let T₂inv : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockScale nΔ (fun j ↦ (τ₂O j)⁻¹)
  have hRR : R * R = T₂inv := by
    rw [blockScale_mul]
    congr 1
    ext j
    simp only [σ, ← mul_inv, Real.mul_self_sqrt (hτ₂O j).le]
  have hRTR : R * T₂ * R = 1 := by
    rw [blockScale_mul, blockScale_mul, ← blockScale_one]
    congr 1
    ext j
    have hsq : √(τ₂O j) ≠ 0 := (Real.sqrt_pos.mpr (hτ₂O j)).ne'
    dsimp [σ]
    field_simp [hsq, (hτ₂O j).ne']
    rw [Real.sq_sqrt (hτ₂O j).le]
  have hT₂inv_T₂ : T₂ * T₂inv = 1 := by
    rw [blockScale_mul, ← blockScale_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (hτ₂O j).ne'
  have hR_PΔ : R * plant.PΔ = plant.PΔ * R :=
    blockScale_mul_comm_comp hT₂_comm (fun t ↦ (√t)⁻¹)
  have hR_Δ : R * Δ = Δ * R := hΔ_diag.blockScale_mul_comm σ
  have hR_symm : R.IsSymm := blockScale_transpose nΔ σ
  let u₁ : nx → ℝ := P *ᵥ x
  let u₂ : (Σ j, nΔ j) → ℝ := T₂inv *ᵥ p
  let u₄ : nx → ℝ := P *ᵥ x_next
  let u₅ : (Σ j, nΔ j) → ℝ := T₂inv *ᵥ q
  have hu₁ : P⁻¹ *ᵥ u₁ = x := posDef_inv_mul_mulVec hP x
  have hYu₁ : (K * P⁻¹) *ᵥ u₁ = K *ᵥ x := by
    rw [← mulVec_mulVec, hu₁]
  have hT₂_u₂ : T₂ *ᵥ u₂ = p := by
    rw [mulVec_mulVec, hT₂inv_T₂, one_mulVec]
  have hT₂_u₅ : T₂ *ᵥ u₅ = q := by
    rw [mulVec_mulVec, hT₂inv_T₂, one_mulVec]
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI (invarianceVec u₁ u₂ w u₄ u₅)
  rw [dotProduct_invarianceLMI_mulVec plant hPinv_symm, hu₁, hYu₁, hT₂_u₂, hT₂_u₅] at hquad
  let qtilde : (Σ j, nΔ j) → ℝ := R *ᵥ q
  have hRp_eq : R *ᵥ p = Δ *ᵥ qtilde := by
    rw [mulVec_mulVec, hR_Δ, ← mulVec_mulVec]
  have hq_quad : u₅ ⬝ᵥ T₂ *ᵥ u₅ = qtilde ⬝ᵥ qtilde := by
    have hu₅_eq : u₅ = R *ᵥ qtilde := by
      rw [mulVec_mulVec, hRR]
    have hmove : (R *ᵥ qtilde) ⬝ᵥ T₂ *ᵥ (R *ᵥ qtilde) = qtilde ⬝ᵥ (R * T₂ * R) *ᵥ qtilde := by
      symm
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hR_symm.eq, dotProduct_mulVec,
        vecMul_transpose]
      simp only [hR_symm.eq]
    rw [hu₅_eq, hmove, hRTR, one_mulVec]
  have hp_quad :
      u₂ ⬝ᵥ (T₂ * plant.PΔ) *ᵥ u₂ = qtilde ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
    have hu₂_eq : u₂ = R *ᵥ (R *ᵥ p) := by
      rw [mulVec_mulVec, hRR]
    have hR_comm3 : R * (T₂ * plant.PΔ) * R = plant.PΔ := by
      calc
        R * (T₂ * plant.PΔ) * R = (R * T₂) * (plant.PΔ * R) := by
          simp only [Matrix.mul_assoc]
        _ = (R * T₂) * (R * plant.PΔ) := by rw [hR_PΔ]
        _ = (R * T₂ * R) * plant.PΔ := by simp only [Matrix.mul_assoc]
        _ = 1 * plant.PΔ := by rw [hRTR]
        _ = plant.PΔ := Matrix.one_mul _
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
    rw [hu₂_eq, hmoveR, hR_comm3, hRp_eq, hmoveΔ]
  have hΔ_diff : 0 ≤ u₅ ⬝ᵥ T₂ *ᵥ u₅ - u₂ ⬝ᵥ (T₂ * plant.PΔ) *ᵥ u₂ := by
    rw [hq_quad, hp_quad]
    have hsub : 0 ≤ qtilde ⬝ᵥ (1 - Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
      simpa only [star_trivial] using
        (Matrix.le_iff.mp hΔ_bound).dotProduct_mulVec_nonneg qtilde
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at hsub
    exact hsub
  have hx_quad : u₁ ⬝ᵥ x = x ⬝ᵥ P *ᵥ x := dotProduct_comm _ _
  have hx_next_quad : u₄ ⬝ᵥ P⁻¹ *ᵥ u₄ = x_next ⬝ᵥ P *ᵥ x_next := by
    simp only [u₄, posDef_inv_mul_mulVec hP, dotProduct_comm _ x_next]
  have hcross4 :
      u₄ ⬝ᵥ (plant.A *ᵥ x + plant.B *ᵥ (K *ᵥ x) + plant.Bp *ᵥ p + plant.Bw *ᵥ w) =
        x_next ⬝ᵥ P *ᵥ x_next := by
    have hstep : plant.A *ᵥ x + plant.B *ᵥ (K *ᵥ x) + plant.Bp *ᵥ p + plant.Bw *ᵥ w = x_next :=
      rfl
    rw [hstep]
    exact dotProduct_comm (P *ᵥ x_next) x_next
  have hcross5 : u₅ ⬝ᵥ (plant.Cq *ᵥ x + plant.Du *ᵥ (K *ᵥ x) + plant.Dw *ᵥ w) =
      u₅ ⬝ᵥ T₂ *ᵥ u₅ := by
    have hqeq : plant.Cq *ᵥ x + plant.Du *ᵥ (K *ᵥ x) + plant.Dw *ᵥ w = q := rfl
    rw [hqeq, hT₂_u₅]
  have hu₅_q : u₅ ⬝ᵥ q = u₅ ⬝ᵥ T₂ *ᵥ u₅ := by rw [← hT₂_u₅]
  rw [hx_quad, hx_next_quad, hcross4, hcross5, hu₅_q] at hquad
  linarith

/-- Core energy inequality from `\eqref{eq:Invariance1}` under `\eqref{eq:pq_Delta}`
(`plant.pqBlockBound`) when `P_Δ` is block-diagonal. -/
theorem invarianceLMI_quadratic_bound
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (hDiag : IsBlockDiag nΔ plant.PΔ)
    {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (τ₁O : ℝ) (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0)
    (x : nx → ℝ) (p : (Σ j, nΔ j) → ℝ) (w : nw → ℝ)
    (hpq : plant.pqBlockBound p (plant.perturbationOutput x (K *ᵥ x) w)) :
    plant.nextState x (K *ᵥ x) p w ⬝ᵥ P *ᵥ plant.nextState x (K *ᵥ x) p w ≤
      τ₁O * (x ⬝ᵥ P *ᵥ x) + τ₃O * (w ⬝ᵥ plant.Pw *ᵥ w) := by
  obtain ⟨Δ, hΔ, rfl⟩ :=
    (pqBlockBound_iff_exists_delta_of_isBlockDiag plant hDiag p
      (plant.perturbationOutput x (K *ᵥ x) w)).mp hpq
  exact invarianceLMI_quadratic_bound_delta plant hP K τ₁O τ₂O hτ₂O τ₃O hLMI x hΔ w

/-- **Proposition 4 (`Prop:Invariance`, `\eqref{eq:Invariance1}`–`\eqref{eq:Invariance2}`)**:
If `(P⁻¹, Y, τ_{1,O}, T_{2,O}, τ_{3,O})` satisfies `P⁻¹ ≻ 0`, `τ_{1,O} > 0`, `T_{2,O} ≻ 0`,
`τ_{3,O} > 0`, `invarianceLMI ≤ 0`, and `τ_{1,O} + τ_{3,O} ≤ 1`, then with `P = (P⁻¹)⁻¹` and
`K = Y P`, `baseEllipsoid P` is robustly positively invariant (`\eqref{eq:Invariance_normal}`) and
satisfies tube set-dynamics invariance (`\eqref{eq:Invariance_def}`). -/
theorem proposition_4_invariance
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ) (hPinv : Pinv.PosDef)
    (Y : Matrix nu nx ℝ) (τ₁O : ℝ) (hτ₁O : 0 < τ₁O)
    (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ) (hτ₃O : 0 < τ₃O)
    (hLMI : invarianceLMI plant Pinv Y τ₁O τ₂O τ₃O ≤ 0)
    (hSum : τ₁O + τ₃O ≤ 1) :
    IsTubeTerminalInvariant plant Pinv⁻¹ (Y * Pinv⁻¹) := by
  have hP : Pinv⁻¹.PosDef := posDef_inv hPinv
  have hInvEq : Pinv⁻¹⁻¹ = Pinv := Matrix.inv_eq_right_inv (posDef_inv_mul_self hPinv)
  have hYEq : (Y * Pinv⁻¹) * (Pinv⁻¹)⁻¹ = Y := by
    rw [hInvEq, Matrix.mul_assoc, posDef_inv_mul_self hPinv, Matrix.mul_one]
  refine tubeTerminalInvariant_of_terminalInvariant plant Pinv⁻¹ (Y * Pinv⁻¹) ?_
  intro x hx Δ hΔ w hw
  rw [mem_baseEllipsoid_iff] at hx ⊢
  rw [LFTPlant.closedLoopStep_def]
  have hbound :=
    invarianceLMI_quadratic_bound_delta plant hP (Y * Pinv⁻¹) τ₁O τ₂O hτ₂O τ₃O
      (by rwa [hYEq, hInvEq]) x hΔ w
  have hw_le : w ⬝ᵥ plant.Pw *ᵥ w ≤ 1 := (plant.mem_disturbanceSet_iff w).mp hw
  have h1 : τ₁O * (x ⬝ᵥ Pinv⁻¹ *ᵥ x) ≤ τ₁O * 1 := mul_le_mul_of_nonneg_left hx hτ₁O.le
  have h3 : τ₃O * (w ⬝ᵥ plant.Pw *ᵥ w) ≤ τ₃O * 1 := mul_le_mul_of_nonneg_left hw_le hτ₃O.le
  linarith

/-- Explicit one-step tube inclusion LMI `\eqref{eq:InclusionRefo}` for any terminal sub-ellipsoid
`tubeEllipsoid P z α ⊆ baseEllipsoid P` resetting to `(0, 1)` under `v = K z`. Used in the
recursive-feasibility transition step of Theorem 1 (`Th:RecFeasStab`). -/
theorem candidate_inclusionLMI_of_invarianceLMI
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (τ₁O : ℝ) (hτ₁O : 0 < τ₁O)
    (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ) (hτ₃O : 0 < τ₃O)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0)
    (hSum : τ₁O + τ₃O ≤ 1)
    (z : nx → ℝ) {α : ℝ} (hα : 0 < α)
    (hSub : tubeEllipsoid P z α ⊆ baseEllipsoid P) :
    ∃ (τ₁ : ℝ) (τ₂ : Fin δ → ℝ) (τ₃ : ℝ),
      0 < τ₁ ∧ (∀ j, 0 < τ₂ j) ∧ 0 < τ₃ ∧
        inclusionLMI plant P K z 0 (K *ᵥ z) α 1 τ₁ τ₂ τ₃ ≤ 0 := by
  classical
  let _ : Fintype nw := Fintype.ofFinite nw
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  have hPinv_symm : P⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPinv.isHermitian
  have hInvarSymm : (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O).IsSymm :=
    (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).1
  have hT₂PΔ_symm : (-blockScale nΔ τ₂O * plant.PΔ).IsSymm := by
    ext i j
    change (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O)
        (Sum.inl (Sum.inl (Sum.inr j))) (Sum.inl (Sum.inl (Sum.inr i))) =
      (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O)
        (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))
    exact hInvarSymm.apply (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))
  have hT₂_symm : (-blockScale nΔ τ₂O).IsSymm :=
    (isHermitian_iff_isSymm.mp (blockScale_isHermitian nΔ τ₂O).neg).eq
  have hPw_symm : (-plant.Pw).IsSymm :=
    isHermitian_iff_isSymm.mp plant.hPw_pos.isHermitian.neg
  by_cases hne : Nonempty nx
  · obtain ⟨i₀⟩ := hne
    set θ : ℝ := √(z ⬝ᵥ P *ᵥ z)
    have hzP_nonneg : 0 ≤ z ⬝ᵥ P *ᵥ z := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg z
    have hθ_nonneg : 0 ≤ θ := Real.sqrt_nonneg _
    have hθ_sq : θ ^ 2 = z ⬝ᵥ P *ᵥ z := Real.sq_sqrt hzP_nonneg
    set s : ℝ := θ + α
    have hs_pos : 0 < s := by positivity
    have hs_sq_le : s ^ 2 ≤ 1 := by
      rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
      · have hs_eq : s = α := by simp [s, hθ0]
        rw [hs_eq]
        let e₀ : nx → ℝ := Pi.single i₀ 1
        have he₀_ne : e₀ ≠ 0 := by
          intro h0
          have h := congrFun h0 i₀
          simp [e₀] at h
        have hq₀_pos : 0 < e₀ ⬝ᵥ P *ᵥ e₀ := by
          simpa only [star_trivial] using hP.dotProduct_mulVec_pos he₀_ne
        set r : ℝ := √(e₀ ⬝ᵥ P *ᵥ e₀)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hq₀_pos
        have hr_sq : r ^ 2 = e₀ ⬝ᵥ P *ᵥ e₀ := Real.sq_sqrt hq₀_pos.le
        let x : nx → ℝ := z + (α / r) • e₀
        have hx_mem : x ∈ tubeEllipsoid P z α := by
          rw [mem_tubeEllipsoid_iff]
          simp only [x, add_sub_cancel_left, mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, ← hr_sq]
          have hid : α / r * (α / r * r ^ 2) = α ^ 2 := by
            field_simp [hr_pos.ne']
          rw [hid]
        have hx_base := hSub hx_mem
        rw [mem_baseEllipsoid_iff] at hx_base
        have hz_eq : z = 0 :=
          (posDef_dotProduct_mulVec_eq_zero_iff hP z).mp (by rw [← hθ_sq, ← hθ0]; norm_num)
        simp only [x, hz_eq, zero_add, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          ← hr_sq] at hx_base
        have hid : α / r * (α / r * r ^ 2) = α ^ 2 := by
          field_simp [hr_pos.ne']
        rwa [hid] at hx_base
      · let x : nx → ℝ := (1 + α / θ) • z
        have hx_sub : x - z = (α / θ) • z := by
          ext j
          simp [x]
          ring
        have hx_mem : x ∈ tubeEllipsoid P z α := by
          simp only [mem_tubeEllipsoid_iff, hx_sub, mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, ← hθ_sq]
          have hid : α / θ * (α / θ * θ ^ 2) = α ^ 2 := by
            field_simp [hθ_pos.ne']
          rw [hid]
        have hx_base := hSub hx_mem
        rw [mem_baseEllipsoid_iff] at hx_base
        simp only [x, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hθ_sq]
          at hx_base
        have hid : (1 + α / θ) * ((1 + α / θ) * θ ^ 2) = s ^ 2 := by
          dsimp [s]
          field_simp [hθ_pos.ne']
        rwa [hid] at hx_base
    refine ⟨τ₁O * α * s, τ₂O, τ₃O, by positivity, hτ₂O, hτ₃O, ?_⟩
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, ?_⟩
    · rw [inclusionLMI_def]
      dsimp only
      refine isSymm_fromBlocks_symm
        (isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag
            (by rw [IsSymm, transpose_smul, hP_symm.eq])
            hT₂PΔ_symm)
          (isSymm_fromBlocks_diag
            (by rw [IsSymm, transpose_smul,
              (isHermitian_iff_isSymm.mp plant.hPw_pos.isHermitian).eq])
            (by ext ⟨⟩ ⟨⟩; rfl)))
        (isSymm_fromBlocks_diag
          (by rw [IsSymm, transpose_smul, hPinv_symm.eq])
          hT₂_symm)
    · intro w
      let u₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ j, nΔ j) → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : nw → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
      let u₄ : ℝ := w (Sum.inl (Sum.inr (Sum.inr ())))
      let u₅ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
      let u₆ : (Σ j, nΔ j) → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
      have hw_eq : w = inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ := by
        ext (((i | i) | (i | ⟨⟩)) | (i | i)) <;> rfl
      rw [hw_eq, dotProduct_inclusionLMI_mulVec]
      set xtilde : nx → ℝ := α • u₁ + u₄ • z
      have hquad_inv :=
        dotProduct_mulVec_nonpos_of_le_zero hLMI (invarianceVec (P *ᵥ xtilde) u₂ u₃ u₅ u₆)
      rw [dotProduct_invarianceLMI_mulVec plant hPinv_symm] at hquad_inv
      have hxtilde_quad : (P *ᵥ xtilde) ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ xtilde) = xtilde ⬝ᵥ P *ᵥ xtilde := by
        rw [posDef_inv_mul_mulVec hP xtilde, dotProduct_comm]
      have hPinv_xtilde : P⁻¹ *ᵥ (P *ᵥ xtilde) = xtilde :=
        posDef_inv_mul_mulVec hP xtilde
      have hY_xtilde : (K * P⁻¹) *ᵥ (P *ᵥ xtilde) = K *ᵥ xtilde := by
        rw [← mulVec_mulVec, hPinv_xtilde]
      have hstep_eq :
          plant.A *ᵥ xtilde + plant.B *ᵥ (K *ᵥ xtilde) +
              plant.Bp *ᵥ (blockScale nΔ τ₂O *ᵥ u₂) + plant.Bw *ᵥ u₃ =
            α • ((plant.A + plant.B * K) *ᵥ u₁) +
              plant.Bp *ᵥ (blockScale nΔ τ₂O *ᵥ u₂) + plant.Bw *ᵥ u₃ +
              u₄ • (plant.A *ᵥ z + plant.B *ᵥ (K *ᵥ z) - 0) := by
        simp only [xtilde, sub_zero]
        ext k
        simp [mulVec_add, mulVec_smul, add_mulVec, mulVec_mulVec]
        ring
      have hq_eq :
          plant.Cq *ᵥ xtilde + plant.Du *ᵥ (K *ᵥ xtilde) + plant.Dw *ᵥ u₃ =
            α • ((plant.Cq + plant.Du * K) *ᵥ u₁) +
              plant.Dw *ᵥ u₃ + u₄ • (plant.Cq *ᵥ z + plant.Du *ᵥ (K *ᵥ z)) := by
        simp only [xtilde]
        ext k
        simp [mulVec_add, mulVec_smul, add_mulVec, mulVec_mulVec]
        ring
      rw [hxtilde_quad, hPinv_xtilde, hY_xtilde, hstep_eq, hq_eq] at hquad_inv
      have hcs : 2 * u₄ * (u₁ ⬝ᵥ P *ᵥ z) ≤ θ * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * u₄ ^ 2 := by
        rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
        · have hz0 : z = 0 :=
            (posDef_dotProduct_mulVec_eq_zero_iff hP z).mp (by rw [← hθ_sq, ← hθ0]; norm_num)
          simp [hz0, ← hθ0]
        · have hsq : 0 ≤ (θ • u₁ - u₄ • z) ⬝ᵥ P *ᵥ (θ • u₁ - u₄ • z) := by
            simpa only [star_trivial] using
              hP.posSemidef.dotProduct_mulVec_nonneg (θ • u₁ - u₄ • z)
          simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
            smul_dotProduct, dotProduct_smul, smul_eq_mul,
            dotProduct_comm_of_isSymm hP_symm z u₁, ← hθ_sq] at hsq
          have hfact :
              θ * (θ * (u₁ ⬝ᵥ P *ᵥ u₁) - u₄ * (u₁ ⬝ᵥ P *ᵥ z)) -
                  u₄ * (θ * (u₁ ⬝ᵥ P *ᵥ z) - u₄ * θ ^ 2) =
                θ * (θ * (u₁ ⬝ᵥ P *ᵥ u₁) - 2 * u₄ * (u₁ ⬝ᵥ P *ᵥ z) + θ * u₄ ^ 2) := by ring
          rw [hfact] at hsq
          have hinner : 0 ≤ θ * (u₁ ⬝ᵥ P *ᵥ u₁) - 2 * u₄ * (u₁ ⬝ᵥ P *ᵥ z) + θ * u₄ ^ 2 := by
            nlinarith
          linarith
      have hxtilde_exp :
          xtilde ⬝ᵥ P *ᵥ xtilde ≤ α * s * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * s * u₄ ^ 2 := by
        simp only [xtilde, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm_of_isSymm hP_symm z u₁, ← hθ_sq]
        have hid1 :
            α * (α * (u₁ ⬝ᵥ P *ᵥ u₁)) + α * (u₄ * (u₁ ⬝ᵥ P *ᵥ z)) +
                (u₄ * (α * (u₁ ⬝ᵥ P *ᵥ z)) + u₄ * (u₄ * θ ^ 2)) =
              α ^ 2 * (u₁ ⬝ᵥ P *ᵥ u₁) + α * (2 * u₄ * (u₁ ⬝ᵥ P *ᵥ z)) + θ ^ 2 * u₄ ^ 2 := by
          ring
        have hid2 :
            α ^ 2 * (u₁ ⬝ᵥ P *ᵥ u₁) + α * (θ * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * u₄ ^ 2) + θ ^ 2 * u₄ ^ 2 =
              α * s * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * s * u₄ ^ 2 := by
          dsimp [s]
          ring
        nlinarith
      have hs_quad : τ₁O * s ^ 2 + τ₃O - 1 ≤ 0 := by
        have h1 : τ₁O * s ^ 2 ≤ τ₁O * 1 := mul_le_mul_of_nonneg_left hs_sq_le hτ₁O.le
        linarith
      have hterm1 : -τ₁O * (xtilde ⬝ᵥ P *ᵥ xtilde) ≤ 0 := by
        have hqp : 0 ≤ xtilde ⬝ᵥ P *ᵥ xtilde := by
          simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg xtilde
        nlinarith
      have hdiff_id :
          -(τ₁O * α * s) * (u₁ ⬝ᵥ P *ᵥ u₁) + (τ₁O * α * s + τ₃O - 1) * u₄ ^ 2 =
            -τ₁O * (xtilde ⬝ᵥ P *ᵥ xtilde) +
              τ₁O * (xtilde ⬝ᵥ P *ᵥ xtilde - (α * s * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * s * u₄ ^ 2)) +
              (τ₁O * s ^ 2 + τ₃O - 1) * u₄ ^ 2 := by
        dsimp [s]
        ring
      have hrem1 :
          τ₁O * (xtilde ⬝ᵥ P *ᵥ xtilde - (α * s * (u₁ ⬝ᵥ P *ᵥ u₁) + θ * s * u₄ ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hτ₁O.le (sub_nonpos.mpr hxtilde_exp)
      have hrem2 : (τ₁O * s ^ 2 + τ₃O - 1) * u₄ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hs_quad (sq_nonneg u₄)
      linarith
  · have h_empty : IsEmpty nx := not_nonempty_iff.mp hne
    refine ⟨τ₁O, τ₂O, τ₃O, hτ₁O, hτ₂O, hτ₃O, ?_⟩
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, ?_⟩
    · rw [inclusionLMI_def]
      dsimp only
      refine isSymm_fromBlocks_symm
        (isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag
            (by rw [IsSymm, transpose_smul, hP_symm.eq])
            hT₂PΔ_symm)
          (isSymm_fromBlocks_diag
            (by rw [IsSymm, transpose_smul,
              (isHermitian_iff_isSymm.mp plant.hPw_pos.isHermitian).eq])
            (by ext ⟨⟩ ⟨⟩; rfl)))
        (isSymm_fromBlocks_diag
          (by rw [IsSymm, transpose_smul, hPinv_symm.eq])
          hT₂_symm)
    · intro w
      let u₁ : nx → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ j, nΔ j) → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : nw → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
      let u₄ : ℝ := w (Sum.inl (Sum.inr (Sum.inr ())))
      let u₅ : nx → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
      let u₆ : (Σ j, nΔ j) → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
      have hw_eq : w = inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ := by
        ext (((i | i) | (i | ⟨⟩)) | (i | i)) <;> rfl
      rw [hw_eq, dotProduct_inclusionLMI_mulVec]
      have hquad_inv :=
        dotProduct_mulVec_nonpos_of_le_zero hLMI (invarianceVec 0 u₂ u₃ 0 u₆)
      rw [dotProduct_invarianceLMI_mulVec plant hPinv_symm] at hquad_inv
      have hu1_eq : u₁ = 0 := funext fun i ↦ h_empty.elim i
      have hu5_eq : u₅ = 0 := funext fun i ↦ h_empty.elim i
      have hz_eq : z = 0 := funext fun i ↦ h_empty.elim i
      have hsum_nonpos : (τ₁O + τ₃O - 1) * u₄ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u₄)
      simp only [hu1_eq, hu5_eq, hz_eq, mulVec_zero, smul_zero, dotProduct_zero, zero_dotProduct,
        mul_zero, sub_zero, add_zero, zero_add] at hquad_inv ⊢
      linarith

end TerminalInvariance

/-! ### Section 3.4: Offline Polytopic Constraint LMI (`\eqref{eq:Constr_off}`) and Contractivity -/

section OfflineConstraintsAndContractivity

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Offline state-input polytopic constraint LMI `\eqref{eq:Constr_off}` for row `i : nc`
in variables `(P⁻¹, Y)`. -/
def offlineConstraintLMI [Fintype nx] [Fintype nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ) (i : nc) :
    Matrix (Unit ⊕ nx) (Unit ⊕ nx) ℝ :=
  fromBlocks
    (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ))
    (Matrix.of fun (_ : Unit) (j : nx) ↦ (plant.F * Pinv + plant.G * Y) i j)
    (Matrix.of fun (j : nx) (_ : Unit) ↦ (plant.F * Pinv + plant.G * Y) i j)
    (-Pinv)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».offlineConstraintLMI`. -/
lemma offlineConstraintLMI_def [Fintype nx] [Fintype nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ) (Y : Matrix nu nx ℝ) (i : nc) :
    offlineConstraintLMI plant Pinv Y i =
      fromBlocks
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ))
        (Matrix.of fun (_ : Unit) (j : nx) ↦ (plant.F * Pinv + plant.G * Y) i j)
        (Matrix.of fun (j : nx) (_ : Unit) ↦ (plant.F * Pinv + plant.G * Y) i j)
        (-Pinv) :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».offlineConstraintLMI`. -/
lemma dotProduct_offlineConstraintLMI_mulVec [Fintype nx] [Fintype nu]
    (plant : LFTPlant nx nu nw nc δ nΔ) (Pinv : Matrix nx nx ℝ)
    (Y : Matrix nu nx ℝ) (i : nc) (u₁ : ℝ) (u₂ : nx → ℝ) :
    Sum.elim (fun _ ↦ u₁) u₂ ⬝ᵥ
        offlineConstraintLMI plant Pinv Y i *ᵥ Sum.elim (fun _ ↦ u₁) u₂ =
      -(u₁ ^ 2) + 2 * u₁ * (((plant.F * Pinv + plant.G * Y) *ᵥ u₂) i) -
        u₂ ⬝ᵥ Pinv *ᵥ u₂ := by
  rw [offlineConstraintLMI_def, dotProduct_fromBlocks_mulVec]
  have h1 :
      (fun _ : Unit ↦ u₁) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) *ᵥ (fun _ : Unit ↦ u₁) =
        -(u₁ ^ 2) := by
    simp [dotProduct, mulVec, sq]
  have h12 :
      (fun _ : Unit ↦ u₁) ⬝ᵥ
          (Matrix.of fun (_ : Unit) (j : nx) ↦ (plant.F * Pinv + plant.G * Y) i j) *ᵥ u₂ =
        u₁ * (((plant.F * Pinv + plant.G * Y) *ᵥ u₂) i) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have h21 :
      u₂ ⬝ᵥ
          (Matrix.of fun (j : nx) (_ : Unit) ↦ (plant.F * Pinv + plant.G * Y) i j) *ᵥ
            (fun _ : Unit ↦ u₁) =
        u₁ * (((plant.F * Pinv + plant.G * Y) *ᵥ u₂) i) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h12, h21]
  simp only [neg_mulVec, dotProduct_neg]
  ring

/-- Equivalence between terminal state-input constraint satisfaction on `baseEllipsoid P` under
`u = K x` and the offline LMIs `\eqref{eq:Constr_off}`. -/
theorem offlineConstraintLMI_iff [Fintype nx] [Fintype nu] [DecidableEq nx]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) :
    (∀ x ∈ baseEllipsoid P, (x, K *ᵥ x) ∈ plant.constraintPolytope) ↔
      ∀ i : nc, offlineConstraintLMI plant P⁻¹ (K * P⁻¹) i ≤ 0 := by
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  have hPinv_symm : P⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPinv.isHermitian
  have hid :
      ∀ u₂ : nx → ℝ, ∀ i : nc,
        ((plant.F * P⁻¹ + plant.G * (K * P⁻¹)) *ᵥ u₂) i =
          (plant.F *ᵥ (P⁻¹ *ᵥ u₂) + plant.G *ᵥ (K *ᵥ (P⁻¹ *ᵥ u₂))) i := by
    intro u₂ i
    simp [add_mulVec, mulVec_mulVec]
  constructor
  · intro hPoly i
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, ?_⟩
    · rw [offlineConstraintLMI_def]
      ext (a | a) (b | b)
      · rfl
      · rfl
      · rfl
      · simp only [transpose_apply, fromBlocks_apply₂₂, Matrix.neg_apply, neg_inj]
        exact (hPinv_symm.apply b a).symm
    · intro w
      let u₁ : ℝ := w (Sum.inl ())
      let u₂ : nx → ℝ := fun j ↦ w (Sum.inr j)
      have hw_eq : w = Sum.elim (fun _ ↦ u₁) u₂ := by
        ext (⟨⟩ | j) <;> rfl
      rw [hw_eq, dotProduct_offlineConstraintLMI_mulVec plant, hid u₂ i]
      by_cases hu₂ : u₂ = 0
      · simp [hu₂, sq_nonneg u₁]
      · have hq_pos : 0 < u₂ ⬝ᵥ P⁻¹ *ᵥ u₂ := by
          simpa only [star_trivial] using hPinv.dotProduct_mulVec_pos hu₂
        set r : ℝ := √(u₂ ⬝ᵥ P⁻¹ *ᵥ u₂)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
        have hr_sq : r ^ 2 = u₂ ⬝ᵥ P⁻¹ *ᵥ u₂ := Real.sq_sqrt hq_pos.le
        let e : nx → ℝ := r⁻¹ • (P⁻¹ *ᵥ u₂)
        have he_mem : e ∈ baseEllipsoid P := by
          rw [mem_baseEllipsoid_iff, mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, posDef_mul_inv_mulVec hP u₂]
          have hcomm : (P⁻¹ *ᵥ u₂) ⬝ᵥ u₂ = u₂ ⬝ᵥ P⁻¹ *ᵥ u₂ := dotProduct_comm _ _
          rw [hcomm, ← hr_sq]
          have h1 : r⁻¹ * (r⁻¹ * r ^ 2) = 1 := by field_simp [hr_pos.ne']
          rw [h1]
        have he_poly := (plant.mem_constraintPolytope_iff e (K *ᵥ e)).mp (hPoly e he_mem) i
        have hlin :
            (plant.F *ᵥ (P⁻¹ *ᵥ u₂) + plant.G *ᵥ (K *ᵥ (P⁻¹ *ᵥ u₂))) i =
              r * (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i := by
          have he_mul : r • e = P⁻¹ *ᵥ u₂ := by
            simp [e, smul_smul, mul_inv_cancel₀ hr_pos.ne']
          rw [← he_mul]
          simp [mulVec_smul]
          ring
        rw [hlin, ← hr_sq]
        have hbound :
            2 * u₁ * (r * (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i) ≤ u₁ ^ 2 + r ^ 2 := by
          by_cases hu₁ : 0 ≤ u₁
          · have hmul : 2 * u₁ * (r * (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i) ≤
                2 * u₁ * (r * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left he_poly hr_pos.le) (by positivity)
            nlinarith [sq_nonneg (u₁ - r)]
          · push Not at hu₁
            have he_neg_mem : -e ∈ baseEllipsoid P := by
              rw [mem_baseEllipsoid_iff] at he_mem ⊢
              simpa [mulVec_neg, dotProduct_neg, neg_dotProduct] using he_mem
            have he_neg_poly :=
              (plant.mem_constraintPolytope_iff (-e) (K *ᵥ (-e))).mp
                (hPoly (-e) he_neg_mem) i
            have he_ge : -1 ≤ (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i := by
              simp only [mulVec_neg, Pi.add_apply, Pi.neg_apply] at he_neg_poly ⊢
              linarith
            have hr_neg : r * (-1) ≤ r * (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i :=
              mul_le_mul_of_nonneg_left he_ge hr_pos.le
            have hmul :
                2 * u₁ * (r * (plant.F *ᵥ e + plant.G *ᵥ (K *ᵥ e)) i) ≤
                  2 * u₁ * (r * (-1)) := by
              nlinarith
            nlinarith [sq_nonneg (u₁ + r)]
        linarith
  · intro hLMI x hx
    rw [mem_baseEllipsoid_iff] at hx
    rw [plant.mem_constraintPolytope_iff]
    intro i
    have hquad := dotProduct_mulVec_nonpos_of_le_zero (hLMI i) (Sum.elim (fun _ ↦ (1 : ℝ)) (P *ᵥ x))
    rw [dotProduct_offlineConstraintLMI_mulVec plant, hid (P *ᵥ x) i,
      posDef_inv_mul_mulVec hP x] at hquad
    have hPx_quad : (P *ᵥ x) ⬝ᵥ x = x ⬝ᵥ P *ᵥ x := dotProduct_comm _ _
    rw [hPx_quad] at hquad
    linarith

/-- Closed-loop `\lambda_c`-contractivity on `\mathbb{R}^{n_x}` for actual LFT perturbations
`p = Δ (C_q + D_u K) x` (`Δ ∈ \mathcal{D}`) (`\eqref{eq:Contractivity_cond}`). -/
def IsTerminalContractiveLFT
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (lamC : ℝ) : Prop :=
  ∀ x : nx → ℝ, ∀ Δ ∈ plant.deltaSet,
    let p := Δ *ᵥ ((plant.Cq + plant.Du * K) *ᵥ x)
    let x_next := (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p
    √(x_next ⬝ᵥ P *ᵥ x_next) ≤ lamC * √(x ⬝ᵥ P *ᵥ x)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsTerminalContractiveLFT`. -/
lemma isTerminalContractiveLFT_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (lamC : ℝ) :
    IsTerminalContractiveLFT plant P K lamC =
      (∀ x : nx → ℝ, ∀ Δ ∈ plant.deltaSet,
        let p := Δ *ᵥ ((plant.Cq + plant.Du * K) *ᵥ x)
        let x_next := (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p
        √(x_next ⬝ᵥ P *ᵥ x_next) ≤ lamC * √(x ⬝ᵥ P *ᵥ x)) :=
  rfl

/-- Componentwise `\lambda_c`-contractivity under `\eqref{eq:pq_Delta}`
(`\eqref{eq:Contractivity_cond}`). -/
def IsTerminalContractivePQ
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (lamC : ℝ) : Prop :=
  ∀ x : nx → ℝ, ∀ p : (Σ j, nΔ j) → ℝ,
    plant.pqBlockBound p ((plant.Cq + plant.Du * K) *ᵥ x) →
    let x_next := (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p
    √(x_next ⬝ᵥ P *ᵥ x_next) ≤ lamC * √(x ⬝ᵥ P *ᵥ x)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsTerminalContractivePQ`. -/
lemma isTerminalContractivePQ_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (P : Matrix nx nx ℝ) (K : Matrix nu nx ℝ)
    (lamC : ℝ) :
    IsTerminalContractivePQ plant P K lamC =
      (∀ x : nx → ℝ, ∀ p : (Σ j, nΔ j) → ℝ,
        plant.pqBlockBound p ((plant.Cq + plant.Du * K) *ᵥ x) →
        let x_next := (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p
        √(x_next ⬝ᵥ P *ᵥ x_next) ≤ lamC * √(x ⬝ᵥ P *ᵥ x)) :=
  rfl

/-- Closed-loop `\lambda_c`-contractivity along LFT perturbations `\mathcal{D}` for any
`λ_c ≥ √τ_{1,O}` whenever `\eqref{eq:Invariance}` holds. -/
theorem contractive_lft_of_invarianceLMI
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (τ₁O : ℝ) (hτ₁O : 0 ≤ τ₁O)
    (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0)
    {lamC : ℝ} (hlamC : √τ₁O ≤ lamC) :
    IsTerminalContractiveLFT plant P K lamC := by
  let _ : Fintype nw := Fintype.ofFinite nw
  intro x Δ hΔ
  dsimp only
  set p : (Σ j, nΔ j) → ℝ := Δ *ᵥ ((plant.Cq + plant.Du * K) *ᵥ x)
  set x_next : nx → ℝ := (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p
  have hquad := invarianceLMI_quadratic_bound_delta plant hP K τ₁O τ₂O hτ₂O τ₃O hLMI x hΔ 0
  dsimp only at hquad
  have hx_next_eq :
      plant.nextState x (K *ᵥ x) (Δ *ᵥ plant.perturbationOutput x (K *ᵥ x) 0) 0 = x_next := by
    rw [LFTPlant.nextState_def, LFTPlant.perturbationOutput_def]
    dsimp only [x_next, p]
    simp only [add_mulVec, mulVec_mulVec, mulVec_zero, add_zero]
  have hw0 : (0 : nw → ℝ) ⬝ᵥ plant.Pw *ᵥ (0 : nw → ℝ) = 0 := by simp
  rw [hx_next_eq, hw0, mul_zero, add_zero] at hquad
  have hx_nonneg : 0 ≤ x ⬝ᵥ P *ᵥ x := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x
  have hsqrt_le : √(x_next ⬝ᵥ P *ᵥ x_next) ≤ √(τ₁O * (x ⬝ᵥ P *ᵥ x)) :=
    Real.sqrt_le_sqrt hquad
  rw [Real.sqrt_mul hτ₁O] at hsqrt_le
  exact le_trans hsqrt_le (mul_le_mul_of_nonneg_right hlamC (Real.sqrt_nonneg _))

/-- Equivalence between `IsTerminalContractivePQ` and `IsTerminalContractiveLFT` when `P_Δ` is
block-diagonal, proving `\eqref{eq:Contractivity_cond}` for any `λ_c ≥ √τ_{1,O}`. -/
theorem contractive_pq_of_invarianceLMI_of_isBlockDiag
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (hDiag : IsBlockDiag nΔ plant.PΔ)
    {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) (τ₁O : ℝ) (hτ₁O : 0 ≤ τ₁O)
    (τ₂O : Fin δ → ℝ) (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0)
    {lamC : ℝ} (hlamC : √τ₁O ≤ lamC) :
    IsTerminalContractivePQ plant P K lamC := by
  intro x p hpq
  dsimp only
  obtain ⟨Δ, hΔ, rfl⟩ :=
    (pqBlockBound_iff_exists_delta_of_isBlockDiag plant hDiag p
      ((plant.Cq + plant.Du * K) *ᵥ x)).mp hpq
  exact contractive_lft_of_invarianceLMI plant hP K τ₁O hτ₁O τ₂O hτ₂O τ₃O hLMI hlamC x Δ hΔ

end OfflineConstraintsAndContractivity

/-! ### Section 3.4: Offline Semidefinite Program (`\eqref{eq:OfflineOpt}`) -/

section OfflineProgram

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Decision variables `(P⁻¹, Y, τ_{1,O}, τ_{2,O}, τ_{3,O})` of the offline design problem
`\eqref{eq:OfflineOpt}`. -/
@[ext]
structure OfflineSolution (nx nu : Type*) (δ : ℕ) where
  /-- Inverse shape matrix `P⁻¹` of the terminal and base ellipsoid `\bar{\mathcal{X}}`. -/
  Pinv : Matrix nx nx ℝ
  /-- Transformed terminal feedback matrix `Y = K P⁻¹`. -/
  Y : Matrix nu nx ℝ
  /-- State ellipsoid multiplier `τ_{1,O}`. -/
  τ₁O : ℝ
  /-- Perturbation channel multipliers `{τ_{2,O,j}}_{j=1}^δ`. -/
  τ₂O : Fin δ → ℝ
  /-- Exogenous disturbance multiplier `τ_{3,O}`. -/
  τ₃O : ℝ

/-- Extracted ellipsoid shape matrix `P = (P⁻¹)⁻¹` from
`Papers.«arxiv-2204.02134».OfflineSolution`. -/
def OfflineSolution.P [Fintype nx] [DecidableEq nx] (sol : OfflineSolution nx nu δ) :
    Matrix nx nx ℝ :=
  sol.Pinv⁻¹

/-- Definitional expansion of `Papers.«arxiv-2204.02134».OfflineSolution.P`. -/
lemma offlineSolution_p_def [Fintype nx] [DecidableEq nx] (sol : OfflineSolution nx nu δ) :
    sol.P = sol.Pinv⁻¹ :=
  rfl

/-- Extracted terminal feedback gain `K = Y (P⁻¹)⁻¹` from
`Papers.«arxiv-2204.02134».OfflineSolution`. -/
def OfflineSolution.K [Fintype nx] [DecidableEq nx] (sol : OfflineSolution nx nu δ) :
    Matrix nu nx ℝ :=
  sol.Y * sol.Pinv⁻¹

/-- Definitional expansion of `Papers.«arxiv-2204.02134».OfflineSolution.K`. -/
lemma offlineSolution_k_def [Fintype nx] [DecidableEq nx] (sol : OfflineSolution nx nu δ) :
    sol.K = sol.Y * sol.Pinv⁻¹ :=
  rfl

/-- Objective function `-\log \det(P⁻¹)` of the offline design program `\eqref{eq:OfflineOpt}`. -/
def OfflineSolution.logDetCost [Fintype nx] [DecidableEq nx] (sol : OfflineSolution nx nu δ) :
    ℝ :=
  -Real.log sol.Pinv.det

/-- Definitional expansion of `Papers.«arxiv-2204.02134».OfflineSolution.logDetCost`. -/
lemma offlineSolution_logDetCost_def [Fintype nx] [DecidableEq nx]
    (sol : OfflineSolution nx nu δ) :
    sol.logDetCost = -Real.log sol.Pinv.det :=
  rfl

/-- Feasibility predicate for the offline optimization problem `\eqref{eq:OfflineOpt}`. -/
def IsOfflineFeasible
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (sol : OfflineSolution nx nu δ) : Prop :=
  sol.Pinv.PosDef ∧
  (∀ j, 0 < sol.τ₂O j) ∧
  0 < sol.τ₁O ∧
  0 < sol.τ₃O ∧
  invarianceLMI plant sol.Pinv sol.Y sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 ∧
  sol.τ₁O + sol.τ₃O ≤ 1 ∧
  ∀ i : nc, offlineConstraintLMI plant sol.Pinv sol.Y i ≤ 0

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsOfflineFeasible`. -/
lemma isOfflineFeasible_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (sol : OfflineSolution nx nu δ) :
    IsOfflineFeasible plant sol =
      (sol.Pinv.PosDef ∧
        (∀ j, 0 < sol.τ₂O j) ∧
        0 < sol.τ₁O ∧
        0 < sol.τ₃O ∧
        invarianceLMI plant sol.Pinv sol.Y sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 ∧
        sol.τ₁O + sol.τ₃O ≤ 1 ∧
        ∀ i : nc, offlineConstraintLMI plant sol.Pinv sol.Y i ≤ 0) :=
  rfl

namespace IsOfflineFeasible

variable [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
  {plant : LFTPlant nx nu nw nc δ nΔ} {sol : OfflineSolution nx nu δ}

/-- Positivity of `sol.P = sol.Pinv⁻¹` for any feasible offline solution. -/
theorem p_posDef [DecidableEq nx] (h : IsOfflineFeasible plant sol) : sol.P.PosDef := by
  rw [offlineSolution_p_def]
  exact posDef_inv h.1

/-- Inverse identity `sol.P⁻¹ = sol.Pinv` for any feasible offline solution. -/
theorem p_inv_eq [DecidableEq nx] (h : IsOfflineFeasible plant sol) : sol.P⁻¹ = sol.Pinv := by
  rw [offlineSolution_p_def]
  exact Matrix.inv_eq_right_inv (posDef_inv_mul_self h.1)

/-- Gain identity `sol.K * sol.P⁻¹ = sol.Y` for any feasible offline solution. -/
theorem k_mul_p_inv_eq [DecidableEq nx] (h : IsOfflineFeasible plant sol) :
    sol.K * sol.P⁻¹ = sol.Y := by
  rw [offlineSolution_k_def, h.p_inv_eq, Matrix.mul_assoc, posDef_inv_mul_self h.1, Matrix.mul_one]

/-- Strict contractivity parameter bound `sol.τ₁O < 1` from `\eqref{eq:Invariance2}` and
`τ_{3,O} > 0`. -/
theorem tau1O_lt_one (h : IsOfflineFeasible plant sol) : sol.τ₁O < 1 := by
  linarith [h.2.2.2.1, h.2.2.2.2.2.1]

/-- Pointwise robust positive invariance `\eqref{eq:Invariance_normal}` of `baseEllipsoid sol.P`
under `u = sol.K x` for any feasible offline solution. -/
theorem terminalInvariant [Fintype nw] [DecidableEq nx] (h : IsOfflineFeasible plant sol) :
    IsTerminalInvariant plant sol.P sol.K := by
  intro x hx Δ hΔ w hw
  rw [mem_baseEllipsoid_iff] at hx ⊢
  rw [LFTPlant.closedLoopStep_def]
  have hLMI : invarianceLMI plant sol.P⁻¹ (sol.K * sol.P⁻¹) sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
    rw [h.k_mul_p_inv_eq, h.p_inv_eq]
    exact h.2.2.2.2.1
  have hbound :=
    invarianceLMI_quadratic_bound_delta plant h.p_posDef sol.K sol.τ₁O sol.τ₂O h.2.1 sol.τ₃O hLMI
      x hΔ w
  have hw_le : w ⬝ᵥ plant.Pw *ᵥ w ≤ 1 := (plant.mem_disturbanceSet_iff w).mp hw
  have h1 : sol.τ₁O * (x ⬝ᵥ sol.P *ᵥ x) ≤ sol.τ₁O * 1 :=
    mul_le_mul_of_nonneg_left hx h.2.2.1.le
  have h3 : sol.τ₃O * (w ⬝ᵥ plant.Pw *ᵥ w) ≤ sol.τ₃O * 1 :=
    mul_le_mul_of_nonneg_left hw_le h.2.2.2.1.le
  linarith [h.2.2.2.2.2.1]

/-- Set-dynamics invariance `\eqref{eq:Invariance_def}` of the ellipsoidal tube under `u = sol.K x`
for any feasible offline solution. -/
theorem tubeTerminalInvariant [Fintype nw] [DecidableEq nx] (h : IsOfflineFeasible plant sol) :
    IsTubeTerminalInvariant plant sol.P sol.K :=
  tubeTerminalInvariant_of_terminalInvariant plant sol.P sol.K h.terminalInvariant

/-- Polytopic state-input constraint satisfaction `\eqref{eq:Constr_off}` on `baseEllipsoid sol.P`
under `u = sol.K x` for any feasible offline solution. -/
theorem terminal_constraints [DecidableEq nx] (h : IsOfflineFeasible plant sol) :
    ∀ x ∈ baseEllipsoid sol.P, (x, sol.K *ᵥ x) ∈ plant.constraintPolytope := by
  rw [offlineConstraintLMI_iff plant h.p_posDef sol.K, h.k_mul_p_inv_eq, h.p_inv_eq]
  exact h.2.2.2.2.2.2

/-- Closed-loop `\lambda_c`-contractivity (`\eqref{eq:Contractivity_cond}`) on `ℝ^{n_x}` for
`λ_c = √sol.τ₁O ∈ (0, 1)`. -/
theorem contractive_lft [Finite nw] [DecidableEq nx] (h : IsOfflineFeasible plant sol) :
    IsTerminalContractiveLFT plant sol.P sol.K √sol.τ₁O := by
  have hLMI : invarianceLMI plant sol.P⁻¹ (sol.K * sol.P⁻¹) sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
    rw [h.k_mul_p_inv_eq, h.p_inv_eq]
    exact h.2.2.2.2.1
  exact contractive_lft_of_invarianceLMI plant h.p_posDef sol.K sol.τ₁O h.2.2.1.le sol.τ₂O
    h.2.1 sol.τ₃O hLMI (le_refl _)

end IsOfflineFeasible

end OfflineProgram

end Papers.arxiv_2204_02134
