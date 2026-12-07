module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v3),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.OfflineDesign
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Terminal Cost Matrix Design (`arXiv:2204.02134v3`)

Formalization of the terminal cost design procedure at the end of Section 3.4 (`Prop:P_Cdesign`,
`\eqref{eq:P_Cdesign1}`–`\eqref{eq:P_Cbound}`, and Appendix `\ref{Ap:P_Cdesignproof}`) of
*Scalable tube model predictive control of uncertain linear systems using ellipsoidal sets*
(`arXiv:2204.02134v3`):

1. **Terminal cost LMI (`\eqref{eq:P_Cdesign1}`–`\eqref{eq:P_Cdesign2}`)**:
   `Papers.«arxiv-2204.02134».PCDesignIdx`, `Papers.«arxiv-2204.02134».pcDesignLMI`,
   `Papers.«arxiv-2204.02134».dotProduct_pcDesignLMI_mulVec`, and one-step Lyapunov cost bounds
   `Papers.«arxiv-2204.02134».pcDesignLMI_step_le_delta` and
   `Papers.«arxiv-2204.02134».pcDesignLMI_step_le`.
2. **Infinite-horizon disturbance-free cost bound (`Prop:P_Cdesign`, `\eqref{eq:P_Cbound}`)**:
   `Papers.«arxiv-2204.02134».pcDesignLMI_finite_sum_le` and
   `Papers.«arxiv-2204.02134».proposition_5_pcDesign` under `w l = 0` for all `l ≥ k`.
3. **Constructive existence of positive definite `P_C`**:
   `Papers.«arxiv-2204.02134».exists_pcDesign_of_invarianceLMI` and
   `Papers.«arxiv-2204.02134».IsOfflineFeasible.exists_pcDesign`, showing every feasible offline
   design `(P, K)` admits `PC.PosDef` and `τ_{4,O} > 0` satisfying `\eqref{eq:P_Cdesign}`.
4. **Erratum 2 counterexample (`Papers.«arxiv-2204.02134».erratum2_pcDesign_disturbance_at_k`)**:
   explicit non-degenerate LFT plant satisfying `IsOfflineFeasible` and `pcDesignLMI ≤ 0` with
   `PC.PosDef`, showing that `w l = 0` for all `l > k` (or `l > 0` at `k = 0`) is insufficient for
   `\eqref{eq:P_Cbound}` when `w k ≠ 0`.

## Main declarations

- `Papers.«arxiv-2204.02134».PCDesignIdx`, `Papers.«arxiv-2204.02134».pcDesignLMI`,
  `Papers.«arxiv-2204.02134».dotProduct_pcDesignLMI_mulVec`.
- `Papers.«arxiv-2204.02134».pcDesignLMI_step_le_delta`,
  `Papers.«arxiv-2204.02134».pcDesignLMI_step_le`,
  `Papers.«arxiv-2204.02134».pcDesignLMI_finite_sum_le`,
  `Papers.«arxiv-2204.02134».proposition_5_pcDesign`.
- `Papers.«arxiv-2204.02134».exists_pcDesign_of_invarianceLMI`,
  `Papers.«arxiv-2204.02134».IsOfflineFeasible.exists_pcDesign`.
- `Papers.«arxiv-2204.02134».erratum2_pcDesign_disturbance_at_k`.

## Source correspondence

- Proposition 5 (`\label{Prop:P_Cdesign}`, `\eqref{eq:P_Cdesign1}`–`\eqref{eq:P_Cbound}`,
  `main.tex`, lines 733--749) and Appendix `\ref{Ap:P_Cdesignproof}`
  (lines 1043--1053): `Papers.«arxiv-2204.02134».pcDesignLMI`,
  `Papers.«arxiv-2204.02134».proposition_5_pcDesign`.

## Formalization notes

- **Erratum 2 (disturbance-free index condition in `Prop:P_Cdesign`)**: `arXiv:2204.02134v3`
  states `w_k = 0 for all k > 0` in Proposition 5 (line 745) and `w_l = 0 for all l > k` in
  Appendix `\ref{Ap:P_Cdesignproof}` (line 1044). If `w_k ≠ 0` while `x_k = 0` and `w_l = 0` for
  all `l > k`, the `l = k + 1` stage cost in `\eqref{eq:P_Cbound}` can be strictly positive even
  though `x_kᵀ P_C x_k = 0` (`Papers.«arxiv-2204.02134».erratum2_pcDesign_disturbance_at_k`).
  The sharp condition required for `\eqref{eq:P_Cbound}` is `w_l = 0` for all `l ≥ k`
  (`Papers.«arxiv-2204.02134».proposition_5_pcDesign`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

section TerminalCostDesign

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Index type for the terminal cost LMI `\eqref{eq:P_Cdesign1}`. -/
abbrev PCDesignIdx (nx : Type*) {δ : ℕ} (nΔ : Fin δ → Type*) : Type _ :=
  nx ⊕ (Σ j, nΔ j)

/-- Terminal cost design LMI matrix `\eqref{eq:P_Cdesign1}` for `(P_C, T_{4,O})`. -/
def pcDesignLMI
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (τ₄O : Fin δ → ℝ) : Matrix (PCDesignIdx nx nΔ) (PCDesignIdx nx nΔ) ℝ :=
  let T₄ := blockScale nΔ τ₄O
  let Acl := plant.A + plant.B * K
  let Ccl := plant.Cq + plant.Du * K
  let M₁₁ := Aclᵀ * PC * Acl - PC + plant.Qx + Kᵀ * plant.Qu * K + Cclᵀ * T₄ * Ccl
  let M₁₂ := Aclᵀ * PC * plant.Bp
  let M₂₂ := -T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp
  fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂

/-- Definitional expansion of `Papers.«arxiv-2204.02134».pcDesignLMI`. -/
lemma pcDesignLMI_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (τ₄O : Fin δ → ℝ) :
    pcDesignLMI plant K PC τ₄O =
      let T₄ := blockScale nΔ τ₄O
      let Acl := plant.A + plant.B * K
      let Ccl := plant.Cq + plant.Du * K
      let M₁₁ := Aclᵀ * PC * Acl - PC + plant.Qx + Kᵀ * plant.Qu * K + Cclᵀ * T₄ * Ccl
      let M₁₂ := Aclᵀ * PC * plant.Bp
      let M₂₂ := -T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp
      fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ :=
  rfl

/-- Explicit quadratic-form expansion of `Papers.«arxiv-2204.02134».pcDesignLMI`. -/
theorem dotProduct_pcDesignLMI_mulVec
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ) {PC : Matrix nx nx ℝ}
    (hPC : PC.IsSymm) (τ₄O : Fin δ → ℝ) (u₁ : nx → ℝ) (u₂ : (Σ j, nΔ j) → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ pcDesignLMI plant K PC τ₄O *ᵥ Sum.elim u₁ u₂ =
      ((plant.A + plant.B * K) *ᵥ u₁ + plant.Bp *ᵥ u₂) ⬝ᵥ
          PC *ᵥ ((plant.A + plant.B * K) *ᵥ u₁ + plant.Bp *ᵥ u₂) -
        u₁ ⬝ᵥ PC *ᵥ u₁ + u₁ ⬝ᵥ plant.Qx *ᵥ u₁ +
        (K *ᵥ u₁) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ u₁) +
        ((plant.Cq + plant.Du * K) *ᵥ u₁) ⬝ᵥ
          blockScale nΔ τ₄O *ᵥ ((plant.Cq + plant.Du * K) *ᵥ u₁) -
        u₂ ⬝ᵥ (blockScale nΔ τ₄O * plant.PΔ) *ᵥ u₂ := by
  rw [pcDesignLMI_def]
  dsimp only
  rw [dotProduct_fromBlocks_mulVec]
  set Acl := plant.A + plant.B * K
  set Ccl := plant.Cq + plant.Du * K
  set T₄ := blockScale nΔ τ₄O
  have hM₁₁ :
      u₁ ⬝ᵥ (Aclᵀ * PC * Acl - PC + plant.Qx + Kᵀ * plant.Qu * K + Cclᵀ * T₄ * Ccl) *ᵥ u₁ =
        (Acl *ᵥ u₁) ⬝ᵥ PC *ᵥ (Acl *ᵥ u₁) - u₁ ⬝ᵥ PC *ᵥ u₁ + u₁ ⬝ᵥ plant.Qx *ᵥ u₁ +
          (K *ᵥ u₁) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ u₁) + (Ccl *ᵥ u₁) ⬝ᵥ T₄ *ᵥ (Ccl *ᵥ u₁) := by
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]
    have hA : u₁ ⬝ᵥ (Aclᵀ * PC * Acl) *ᵥ u₁ = (Acl *ᵥ u₁) ⬝ᵥ PC *ᵥ (Acl *ᵥ u₁) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hK : u₁ ⬝ᵥ (Kᵀ * plant.Qu * K) *ᵥ u₁ = (K *ᵥ u₁) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ u₁) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hC : u₁ ⬝ᵥ (Cclᵀ * T₄ * Ccl) *ᵥ u₁ = (Ccl *ᵥ u₁) ⬝ᵥ T₄ *ᵥ (Ccl *ᵥ u₁) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hA, hK, hC]
  have hM₁₂ : u₁ ⬝ᵥ (Aclᵀ * PC * plant.Bp) *ᵥ u₂ = (Acl *ᵥ u₁) ⬝ᵥ PC *ᵥ (plant.Bp *ᵥ u₂) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hM₂₁ : u₂ ⬝ᵥ (Aclᵀ * PC * plant.Bp)ᵀ *ᵥ u₁ = (plant.Bp *ᵥ u₂) ⬝ᵥ PC *ᵥ (Acl *ᵥ u₁) := by
    calc
      u₂ ⬝ᵥ (Aclᵀ * PC * plant.Bp)ᵀ *ᵥ u₁ =
          ((Aclᵀ * PC * plant.Bp)ᵀ *ᵥ u₁) ⬝ᵥ u₂ := dotProduct_comm _ _
      _ = (u₁ ᵥ* (Aclᵀ * PC * plant.Bp)) ⬝ᵥ u₂ := by rw [← vecMul_transpose, transpose_transpose]
      _ = u₁ ⬝ᵥ (Aclᵀ * PC * plant.Bp) *ᵥ u₂ := (dotProduct_mulVec _ _ _).symm
      _ = (Acl *ᵥ u₁) ⬝ᵥ PC *ᵥ (plant.Bp *ᵥ u₂) := hM₁₂
      _ = (plant.Bp *ᵥ u₂) ⬝ᵥ PC *ᵥ (Acl *ᵥ u₁) :=
        dotProduct_comm_of_isSymm hPC (Acl *ᵥ u₁) (plant.Bp *ᵥ u₂)
  have hM₂₂ :
      u₂ ⬝ᵥ (-T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp) *ᵥ u₂ =
        -(u₂ ⬝ᵥ (T₄ * plant.PΔ) *ᵥ u₂) + (plant.Bp *ᵥ u₂) ⬝ᵥ PC *ᵥ (plant.Bp *ᵥ u₂) := by
    rw [Matrix.neg_mul, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hcross : (plant.Bp *ᵥ u₂) ⬝ᵥ PC *ᵥ (Acl *ᵥ u₁) =
      (Acl *ᵥ u₁) ⬝ᵥ PC *ᵥ (plant.Bp *ᵥ u₂) :=
    dotProduct_comm_of_isSymm hPC (plant.Bp *ᵥ u₂) (Acl *ᵥ u₁)
  rw [hM₁₁, hM₁₂, hM₂₁, hM₂₂]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hcross]
  ring

/-- Nonnegativity of all block multipliers `τ j ≥ 0` implies positive semidefiniteness of
`blockScale nΔ τ` (`0 ≤ blockScale nΔ τ`). -/
theorem blockScale_posSemidef_of_nonneg (nΔ : Fin δ → Type*) [∀ j, Finite (nΔ j)]
    [∀ j, DecidableEq (nΔ j)] {τ : Fin δ → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ blockScale nΔ τ := by
  let _ : ∀ j, Fintype (nΔ j) := fun j ↦ Fintype.ofFinite (nΔ j)
  rw [Matrix.nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm]; exact blockScale_transpose nΔ τ, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_blockScale_mulVec]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hτ j) ?_
  have h1 : (blockProj nΔ j)ᵀ * blockProj nΔ j = (blockProj nΔ j)ᵀ * 1 * blockProj nΔ j := by
    rw [Matrix.mul_one]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Single-step Lyapunov stage-cost decrease under `\eqref{eq:P_Cdesign}` for any admissible LFT
uncertainty `Δ ∈ plant.deltaSet` and zero exogenous disturbance `w = 0`. -/
theorem pcDesignLMI_step_le_delta
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    {PC : Matrix nx nx ℝ} (hPC_nonneg : 0 ≤ PC) {τ₄O : Fin δ → ℝ} (hτ₄O : ∀ j, 0 ≤ τ₄O j)
    (hLMI : pcDesignLMI plant K PC τ₄O ≤ 0)
    (x : nx → ℝ) {Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : Δ ∈ plant.deltaSet) :
    let x_next := plant.closedLoopStep Δ x (K *ᵥ x) 0
    x_next ⬝ᵥ PC *ᵥ x_next + x ⬝ᵥ plant.Qx *ᵥ x + (K *ᵥ x) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x) ≤
      x ⬝ᵥ PC *ᵥ x := by
  classical
  dsimp only
  rw [LFTPlant.mem_deltaSet_iff] at hΔ
  obtain ⟨hΔ_diag, hΔ_bound⟩ := hΔ
  have hPC_pos : PC.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hPC_nonneg
  have hPC_symm : PC.IsSymm := isHermitian_iff_isSymm.mp hPC_pos.isHermitian
  set T₄ := blockScale nΔ τ₄O
  have hT₄_comm : T₄ * plant.PΔ = plant.PΔ * T₄ := by
    have hSymm : (pcDesignLMI plant K PC τ₄O).IsSymm :=
      (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).1
    have hM₂₂_symm : (-T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp).IsSymm := by
      ext i j
      change (pcDesignLMI plant K PC τ₄O) (Sum.inr j) (Sum.inr i) =
        (pcDesignLMI plant K PC τ₄O) (Sum.inr i) (Sum.inr j)
      exact hSymm.apply (Sum.inr i) (Sum.inr j)
    have hBp_symm : (plant.Bpᵀ * PC * plant.Bp).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hPC_symm.eq, Matrix.mul_assoc]
    have hneg_symm : (-T₄ * plant.PΔ).IsSymm := by
      have hsub : (-T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp - plant.Bpᵀ * PC * plant.Bp) =
          -T₄ * plant.PΔ := add_sub_cancel_right _ _
      rw [← hsub]
      exact hM₂₂_symm.sub hBp_symm
    have hPΔ_symm : plant.PΔᵀ = plant.PΔ :=
      (isHermitian_iff_isSymm.mp plant.hPΔ_pos.isHermitian).eq
    have hT₄_symm : T₄ᵀ = T₄ := blockScale_transpose nΔ τ₄O
    calc
      T₄ * plant.PΔ = -(-T₄ * plant.PΔ) := by rw [← Matrix.neg_mul, neg_neg]
      _ = -(-T₄ * plant.PΔ)ᵀ := by rw [hneg_symm.eq]
      _ = plant.PΔ * T₄ := by
        rw [transpose_mul, transpose_neg, hPΔ_symm, hT₄_symm, Matrix.mul_neg, neg_neg]
  let S : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockScale nΔ (fun j ↦ √(τ₄O j))
  have hSS : S * S = T₄ := by
    rw [blockScale_mul]
    congr 1
    ext j
    exact Real.mul_self_sqrt (hτ₄O j)
  have hS_PΔ : S * plant.PΔ = plant.PΔ * S := blockScale_mul_comm_comp hT₄_comm Real.sqrt
  have hS_Δ : S * Δ = Δ * S := hΔ_diag.blockScale_mul_comm (fun j ↦ √(τ₄O j))
  have hS_symm : S.IsSymm := blockScale_transpose nΔ (fun j ↦ √(τ₄O j))
  let q : (Σ j, nΔ j) → ℝ := (plant.Cq + plant.Du * K) *ᵥ x
  let p : (Σ j, nΔ j) → ℝ := Δ *ᵥ q
  have hx_next :
      plant.closedLoopStep Δ x (K *ᵥ x) 0 = (plant.A + plant.B * K) *ᵥ x + plant.Bp *ᵥ p := by
    rw [LFTPlant.closedLoopStep_def, LFTPlant.nextState_def, LFTPlant.perturbationOutput_def]
    simp only [p, q, add_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero]
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI (Sum.elim x p)
  rw [dotProduct_pcDesignLMI_mulVec plant K hPC_symm] at hquad
  let qtilde : (Σ j, nΔ j) → ℝ := S *ᵥ q
  have hq_quad : q ⬝ᵥ T₄ *ᵥ q = qtilde ⬝ᵥ qtilde := by
    calc
      q ⬝ᵥ T₄ *ᵥ q = q ⬝ᵥ (Sᵀ * S) *ᵥ q := by rw [← hSS, hS_symm.eq]
      _ = q ⬝ᵥ Sᵀ *ᵥ qtilde := by rw [← mulVec_mulVec]
      _ = qtilde ⬝ᵥ qtilde := by rw [dotProduct_mulVec, vecMul_transpose]
  have hp_quad : p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p = qtilde ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
    have hTp_step : p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p = (S *ᵥ p) ⬝ᵥ plant.PΔ *ᵥ (S *ᵥ p) := by
      calc
        p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p = p ⬝ᵥ ((Sᵀ * plant.PΔ) * S) *ᵥ p := by
          rw [← hSS, Matrix.mul_assoc, hS_PΔ, ← Matrix.mul_assoc, hS_symm.eq]
        _ = p ⬝ᵥ Sᵀ *ᵥ (plant.PΔ *ᵥ (S *ᵥ p)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = (S *ᵥ p) ⬝ᵥ plant.PΔ *ᵥ (S *ᵥ p) := by rw [dotProduct_mulVec, vecMul_transpose]
    have hSp : S *ᵥ p = Δ *ᵥ qtilde := by
      rw [show p = Δ *ᵥ q from rfl, mulVec_mulVec, hS_Δ, ← mulVec_mulVec]
    calc
      p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p = (S *ᵥ p) ⬝ᵥ plant.PΔ *ᵥ (S *ᵥ p) := hTp_step
      _ = (Δ *ᵥ qtilde) ⬝ᵥ plant.PΔ *ᵥ (Δ *ᵥ qtilde) := by rw [hSp]
      _ = (qtilde ᵥ* Δᵀ) ⬝ᵥ plant.PΔ *ᵥ (Δ *ᵥ qtilde) := by rw [vecMul_transpose]
      _ = qtilde ⬝ᵥ Δᵀ *ᵥ (plant.PΔ *ᵥ (Δ *ᵥ qtilde)) := by rw [← dotProduct_mulVec]
      _ = qtilde ⬝ᵥ (Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by rw [mulVec_mulVec, mulVec_mulVec]
  have hΔ_diff : 0 ≤ q ⬝ᵥ T₄ *ᵥ q - p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p := by
    rw [hq_quad, hp_quad]
    have hsub : 0 ≤ qtilde ⬝ᵥ (1 - Δᵀ * plant.PΔ * Δ) *ᵥ qtilde := by
      simpa only [star_trivial] using
        (Matrix.le_iff.mp hΔ_bound).dotProduct_mulVec_nonneg qtilde
    rwa [sub_mulVec, one_mulVec, dotProduct_sub] at hsub
  rw [← hx_next] at hquad
  change plant.closedLoopStep Δ x (K *ᵥ x) 0 ⬝ᵥ PC *ᵥ plant.closedLoopStep Δ x (K *ᵥ x) 0 -
      x ⬝ᵥ PC *ᵥ x + x ⬝ᵥ plant.Qx *ᵥ x + (K *ᵥ x) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x) +
      q ⬝ᵥ T₄ *ᵥ q - p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p ≤ 0 at hquad
  linarith

/-- Componentwise single-step Lyapunov stage-cost decrease under `\eqref{eq:P_Cdesign}` when `P_Δ`
is block-diagonal (`IsBlockDiag nΔ plant.PΔ`). -/
theorem pcDesignLMI_step_le
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (hDiag : IsBlockDiag nΔ plant.PΔ)
    (K : Matrix nu nx ℝ) {PC : Matrix nx nx ℝ} (hPC_nonneg : 0 ≤ PC)
    {τ₄O : Fin δ → ℝ} (hτ₄O : ∀ j, 0 ≤ τ₄O j) (hLMI : pcDesignLMI plant K PC τ₄O ≤ 0)
    (x : nx → ℝ) (p : (Σ j, nΔ j) → ℝ)
    (hpq : plant.pqBlockBound p ((plant.Cq + plant.Du * K) *ᵥ x)) :
    let x_next := plant.nextState x (K *ᵥ x) p 0
    x_next ⬝ᵥ PC *ᵥ x_next + x ⬝ᵥ plant.Qx *ᵥ x + (K *ᵥ x) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x) ≤
      x ⬝ᵥ PC *ᵥ x := by
  obtain ⟨Δ, hΔ, rfl⟩ :=
    (pqBlockBound_iff_exists_delta_of_isBlockDiag plant hDiag p
      ((plant.Cq + plant.Du * K) *ᵥ x)).mp hpq
  have hstep := pcDesignLMI_step_le_delta plant K hPC_nonneg hτ₄O hLMI x hΔ
  have hnext : plant.closedLoopStep Δ x (K *ᵥ x) 0 =
      plant.nextState x (K *ᵥ x) (Δ *ᵥ ((plant.Cq + plant.Du * K) *ᵥ x)) 0 := by
    rw [LFTPlant.closedLoopStep_def, LFTPlant.perturbationOutput_def]
    simp only [add_mulVec, mulVec_mulVec, mulVec_zero, add_zero]
  simpa only [hnext] using hstep

/-- Finite-horizon telescoping stage-cost bound from `\eqref{eq:P_Cdesign}` along any closed-loop
trajectory with `w l = 0` for all `l ≥ k`. -/
theorem pcDesignLMI_finite_sum_le
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    {PC : Matrix nx nx ℝ} (hPC_nonneg : 0 ≤ PC) {τ₄O : Fin δ → ℝ} (hτ₄O : ∀ j, 0 ≤ τ₄O j)
    (hLMI : pcDesignLMI plant K PC τ₄O ≤ 0)
    (x : ℕ → nx → ℝ) (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ)
    (hΔ : ∀ l, Δ l ∈ plant.deltaSet)
    (hDyn : ∀ l, x (l + 1) = plant.closedLoopStep (Δ l) (x l) (K *ᵥ x l) (w l))
    (k : ℕ) (hw : ∀ l ≥ k, w l = 0) (M : ℕ) :
    (∑ i ∈ Finset.range M,
        (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
          (K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x (k + i)))) +
        x (k + M) ⬝ᵥ PC *ᵥ x (k + M) ≤ x k ⬝ᵥ PC *ᵥ x k := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := pcDesignLMI_step_le_delta plant K hPC_nonneg hτ₄O hLMI (x (k + m)) (hΔ (k + m))
    have hnext : plant.closedLoopStep (Δ (k + m)) (x (k + m)) (K *ᵥ x (k + m)) 0 =
        x (k + (m + 1)) := by
      rw [← hw (k + m) (Nat.le_add_right k m), ← hDyn (k + m), Nat.add_assoc]
    rw [hnext] at hstep
    linarith

/-- **Proposition 5 (`Prop:P_Cdesign`, `\eqref{eq:P_Cdesign1}`–`\eqref{eq:P_Cbound}`)**:
if `P_C ≥ 0`, `T_{4,O} ≥ 0`, and `pcDesignLMI plant K PC τ₄O ≤ 0`, then any closed-loop LFT
trajectory under `u_l = K x_l` with `w_l = 0` for all `l ≥ k` has summable stage costs bounded
above by `x_kᵀ P_C x_k`. -/
theorem proposition_5_pcDesign
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    {PC : Matrix nx nx ℝ} (hPC_nonneg : 0 ≤ PC) {τ₄O : Fin δ → ℝ} (hτ₄O : ∀ j, 0 ≤ τ₄O j)
    (hLMI : pcDesignLMI plant K PC τ₄O ≤ 0)
    (x : ℕ → nx → ℝ) (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ)
    (hΔ : ∀ l, Δ l ∈ plant.deltaSet)
    (hDyn : ∀ l, x (l + 1) = plant.closedLoopStep (Δ l) (x l) (K *ᵥ x l) (w l))
    (k : ℕ) (hw : ∀ l ≥ k, w l = 0) :
    Summable (fun i : ℕ ↦
        x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
          (K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x (k + i))) ∧
      (∑' i : ℕ,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x (k + i)))) ≤
        x k ⬝ᵥ PC *ᵥ x k := by
  have hPC_pos : PC.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hPC_nonneg
  set f : ℕ → ℝ := fun i ↦
    x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) + (K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x (k + i))
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ by
    have hqx : 0 ≤ x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) := by
      simpa only [star_trivial] using plant.hQx_pos.posSemidef.dotProduct_mulVec_nonneg _
    have hqu : 0 ≤ (K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x (k + i)) := by
      simpa only [star_trivial] using plant.hQu_pos.posSemidef.dotProduct_mulVec_nonneg _
    exact add_nonneg hqx hqu
  have hpartial : ∀ M : ℕ, ∑ i ∈ Finset.range M, f i ≤ x k ⬝ᵥ PC *ᵥ x k := fun M ↦ by
    have hfin := pcDesignLMI_finite_sum_le plant K hPC_nonneg hτ₄O hLMI x Δ w hΔ hDyn k hw M
    have htail : 0 ≤ x (k + M) ⬝ᵥ PC *ᵥ x (k + M) := by
      simpa only [star_trivial] using hPC_pos.dotProduct_mulVec_nonneg _
    linarith
  have hsum : Summable f := summable_of_sum_range_le hf_nonneg hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Constructive existence of a positive definite terminal cost matrix `P_C ≻ 0` and multipliers
`τ_{4,O} > 0` satisfying `\eqref{eq:P_Cdesign1}` from any feasible offline invariance LMI with
`τ_{1,O} < 1`. -/
theorem exists_pcDesign_of_invarianceLMI
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ) {P : Matrix nx nx ℝ} (hP : P.PosDef)
    (K : Matrix nu nx ℝ) {τ₁O : ℝ} (hτ₁O_lt : τ₁O < 1)
    {τ₂O : Fin δ → ℝ} (hτ₂O : ∀ j, 0 < τ₂O j) (τ₃O : ℝ)
    (hLMI : invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O ≤ 0) :
    ∃ (PC : Matrix nx nx ℝ) (τ₄O : Fin δ → ℝ),
      PC.PosDef ∧ (∀ j, 0 < τ₄O j) ∧ pcDesignLMI plant K PC τ₄O ≤ 0 := by
  let _ : Fintype nw := Fintype.ofFinite nw
  have hPinv : P⁻¹.PosDef := posDef_inv hP
  have hPinv_symm : P⁻¹.IsSymm := isHermitian_iff_isSymm.mp hPinv.isHermitian
  have hQx_symm : plant.Qx.IsSymm := isHermitian_iff_isSymm.mp plant.hQx_pos.isHermitian
  have hQu_symm : plant.Qu.IsSymm := isHermitian_iff_isSymm.mp plant.hQu_pos.isHermitian
  let Qeff : Matrix nx nx ℝ := plant.Qx + Kᵀ * plant.Qu * K
  have hQeff_symm : Qeff.IsSymm := by
    simp only [Qeff, IsSymm, transpose_add, transpose_mul, transpose_transpose, hQx_symm.eq,
      hQu_symm.eq, Matrix.mul_assoc]
  obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_smul_posDef_le hP hQeff_symm
  have h1τ : 0 < 1 - τ₁O := sub_pos.mpr hτ₁O_lt
  let c : ℝ := d / (1 - τ₁O)
  have hc_pos : 0 < c := div_pos hd_pos h1τ
  let PC : Matrix nx nx ℝ := c • P
  let τ₄O : Fin δ → ℝ := fun j ↦ c * (τ₂O j)⁻¹
  have hPC_pos : PC.PosDef := hP.smul hc_pos
  have hPC_symm : PC.IsSymm := isHermitian_iff_isSymm.mp hPC_pos.isHermitian
  have hτ₄O_pos : ∀ j, 0 < τ₄O j := fun j ↦ mul_pos hc_pos (inv_pos.mpr (hτ₂O j))
  refine ⟨PC, τ₄O, hPC_pos, hτ₄O_pos, ?_⟩
  set T₂ := blockScale nΔ τ₂O
  set T₄ := blockScale nΔ τ₄O
  have hT₂_comm : T₂ * plant.PΔ = plant.PΔ * T₂ := by
    have hSymm : (invarianceLMI plant P⁻¹ (K * P⁻¹) τ₁O τ₂O τ₃O).IsSymm :=
      (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).1
    have hneg_symm : (-T₂ * plant.PΔ).IsSymm := by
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
      T₂ * plant.PΔ = -(-T₂ * plant.PΔ) := by rw [← Matrix.neg_mul, neg_neg]
      _ = -(-T₂ * plant.PΔ)ᵀ := by rw [hneg_symm.eq]
      _ = plant.PΔ * T₂ := by
        rw [transpose_mul, transpose_neg, hPΔ_symm, hT₂_symm, Matrix.mul_neg, neg_neg]
  have hT₄_comm : T₄ * plant.PΔ = plant.PΔ * T₄ :=
    blockScale_mul_comm_comp hT₂_comm (fun t ↦ c * t⁻¹)
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [pcDesignLMI_def]
    dsimp only
    set Acl := plant.A + plant.B * K
    set Ccl := plant.Cq + plant.Du * K
    have hM₁₁_symm :
        (Aclᵀ * PC * Acl - PC + plant.Qx + Kᵀ * plant.Qu * K + Cclᵀ * T₄ * Ccl).IsSymm := by
      have hT₄_symm : T₄.IsSymm := blockScale_transpose nΔ τ₄O
      rw [IsSymm]
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hPC_symm.eq,
        hQx_symm.eq, hQu_symm.eq, hT₄_symm.eq, Matrix.mul_assoc]
    have hM₂₂_symm : (-T₄ * plant.PΔ + plant.Bpᵀ * PC * plant.Bp).IsSymm := by
      have hPΔ_symm : plant.PΔᵀ = plant.PΔ :=
        (isHermitian_iff_isSymm.mp plant.hPΔ_pos.isHermitian).eq
      have hT₄_symm : T₄ᵀ = T₄ := blockScale_transpose nΔ τ₄O
      rw [IsSymm, transpose_add, Matrix.neg_mul, transpose_neg, transpose_mul, hPΔ_symm,
        hT₄_symm, ← hT₄_comm, transpose_mul, transpose_mul, transpose_transpose, hPC_symm.eq,
        Matrix.mul_assoc]
    exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
  · set x : nx → ℝ := fun i ↦ v (Sum.inl i)
    set p : (Σ j, nΔ j) → ℝ := fun i ↦ v (Sum.inr i)
    have hv_eq : v = Sum.elim x p := by
      ext (i | i) <;> rfl
    rw [hv_eq, dotProduct_pcDesignLMI_mulVec plant K hPC_symm]
    let T₂inv : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ := blockScale nΔ (fun j ↦ (τ₂O j)⁻¹)
    have hT₄_eq : T₄ = c • T₂inv := by
      ext ⟨i, a⟩ ⟨k, b⟩
      by_cases hik : i = k
      · subst hik
        simp [T₄, T₂inv, τ₄O, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      · simp [T₄, T₂inv, blockScale_apply_ne, hik]
    have hT₂_T₂inv : T₂ * T₂inv = 1 := by
      rw [blockScale_mul, ← blockScale_one]
      congr 1
      ext j
      exact mul_inv_cancel₀ (hτ₂O j).ne'
    let Acl := plant.A + plant.B * K
    let Ccl := plant.Cq + plant.Du * K
    let x_next := Acl *ᵥ x + plant.Bp *ᵥ p
    let q := Ccl *ᵥ x
    let wvec := invarianceVec (P *ᵥ x) (T₂inv *ᵥ p) (0 : nw → ℝ) (P *ᵥ x_next) (T₂inv *ᵥ q)
    have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI wvec
    dsimp only [wvec] at hquad
    rw [dotProduct_invarianceLMI_mulVec plant hPinv_symm] at hquad
    have hx_inv : P⁻¹ *ᵥ (P *ᵥ x) = x := posDef_inv_mul_mulVec hP x
    have hKx_inv : (K * P⁻¹) *ᵥ (P *ᵥ x) = K *ᵥ x := by
      rw [← mulVec_mulVec, hx_inv]
    have hx_next_inv : P⁻¹ *ᵥ (P *ᵥ x_next) = x_next := posDef_inv_mul_mulVec hP x_next
    have hT₂_p : T₂ *ᵥ (T₂inv *ᵥ p) = p := by
      rw [mulVec_mulVec, hT₂_T₂inv, one_mulVec]
    have hT₂_q : T₂ *ᵥ (T₂inv *ᵥ q) = q := by
      rw [mulVec_mulVec, hT₂_T₂inv, one_mulVec]
    have hT₂inv_symm : T₂inv.IsSymm := blockScale_transpose nΔ _
    have hTp_dot :
        (T₂inv *ᵥ p) ⬝ᵥ (T₂ * plant.PΔ) *ᵥ (T₂inv *ᵥ p) = p ⬝ᵥ (T₂inv * plant.PΔ) *ᵥ p := by
      have hcomm : T₂ * plant.PΔ * T₂inv = plant.PΔ := by
        calc
          T₂ * plant.PΔ * T₂inv = plant.PΔ * (T₂ * T₂inv) := by rw [hT₂_comm, Matrix.mul_assoc]
          _ = plant.PΔ := by rw [hT₂_T₂inv, Matrix.mul_one]
      calc
        (T₂inv *ᵥ p) ⬝ᵥ (T₂ * plant.PΔ) *ᵥ (T₂inv *ᵥ p) =
            (T₂inv *ᵥ p) ⬝ᵥ (T₂ * plant.PΔ * T₂inv) *ᵥ p := by rw [mulVec_mulVec]
        _ = (T₂inv *ᵥ p) ⬝ᵥ plant.PΔ *ᵥ p := by rw [hcomm]
        _ = (p ᵥ* T₂invᵀ) ⬝ᵥ plant.PΔ *ᵥ p := by rw [vecMul_transpose]
        _ = p ⬝ᵥ T₂invᵀ *ᵥ (plant.PΔ *ᵥ p) := (dotProduct_mulVec _ _ _).symm
        _ = p ⬝ᵥ (T₂inv * plant.PΔ) *ᵥ p := by rw [hT₂inv_symm.eq, mulVec_mulVec]
    have hTq_dot : (T₂inv *ᵥ q) ⬝ᵥ T₂ *ᵥ (T₂inv *ᵥ q) = q ⬝ᵥ T₂inv *ᵥ q := by
      rw [hT₂_q, dotProduct_comm]
    have hcross4 :
        (P *ᵥ x_next) ⬝ᵥ
            (plant.A *ᵥ (P⁻¹ *ᵥ (P *ᵥ x)) + plant.B *ᵥ ((K * P⁻¹) *ᵥ (P *ᵥ x)) +
              plant.Bp *ᵥ (T₂ *ᵥ (T₂inv *ᵥ p)) + plant.Bw *ᵥ (0 : nw → ℝ)) =
          x_next ⬝ᵥ P *ᵥ x_next := by
      rw [hx_inv, hKx_inv, hT₂_p, mulVec_zero, add_zero]
      have hsum : plant.A *ᵥ x + plant.B *ᵥ (K *ᵥ x) + plant.Bp *ᵥ p = x_next := by
        simp only [x_next, Acl, add_mulVec, mulVec_mulVec]
      rw [hsum, dotProduct_comm]
    have hcross5 :
        (T₂inv *ᵥ q) ⬝ᵥ
            (plant.Cq *ᵥ (P⁻¹ *ᵥ (P *ᵥ x)) + plant.Du *ᵥ ((K * P⁻¹) *ᵥ (P *ᵥ x)) +
              plant.Dw *ᵥ (0 : nw → ℝ)) =
          q ⬝ᵥ T₂inv *ᵥ q := by
      rw [hx_inv, hKx_inv, mulVec_zero, add_zero]
      have hqsum : plant.Cq *ᵥ x + plant.Du *ᵥ (K *ᵥ x) = q := by
        simp only [q, Ccl, add_mulVec, mulVec_mulVec]
      rw [hqsum, dotProduct_comm]
    have hw0 : (0 : nw → ℝ) ⬝ᵥ plant.Pw *ᵥ (0 : nw → ℝ) = 0 := by simp
    have hPx_inv_dot : (P *ᵥ x) ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ x) = x ⬝ᵥ P *ᵥ x := by
      rw [hx_inv, dotProduct_comm]
    have hPxn_inv_dot : (P *ᵥ x_next) ⬝ᵥ P⁻¹ *ᵥ (P *ᵥ x_next) = x_next ⬝ᵥ P *ᵥ x_next := by
      rw [hx_next_inv, dotProduct_comm]
    rw [hPx_inv_dot, hTp_dot, hw0, hPxn_inv_dot, hTq_dot, hcross4, hcross5] at hquad
    have hQeff_bound : x ⬝ᵥ Qeff *ᵥ x ≤ d * (x ⬝ᵥ P *ᵥ x) := by
      have hdiff : 0 ≤ x ⬝ᵥ (d • P - Qeff) *ᵥ x := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hd_le).dotProduct_mulVec_nonneg x
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdiff
      linarith
    have hQeff_eq : x ⬝ᵥ Qeff *ᵥ x =
        x ⬝ᵥ plant.Qx *ᵥ x + (K *ᵥ x) ⬝ᵥ plant.Qu *ᵥ (K *ᵥ x) := by
      simp only [Qeff, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have hPC_x : x ⬝ᵥ PC *ᵥ x = c * (x ⬝ᵥ P *ᵥ x) := by
      simp only [PC, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hPC_xn : x_next ⬝ᵥ PC *ᵥ x_next = c * (x_next ⬝ᵥ P *ᵥ x_next) := by
      simp only [PC, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hT₄_q : q ⬝ᵥ T₄ *ᵥ q = c * (q ⬝ᵥ T₂inv *ᵥ q) := by
      simp only [hT₄_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hT₄_p : p ⬝ᵥ (T₄ * plant.PΔ) *ᵥ p = c * (p ⬝ᵥ (T₂inv * plant.PΔ) *ᵥ p) := by
      simp only [hT₄_eq, Algebra.smul_mul_assoc, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hdc : d = c * (1 - τ₁O) := (div_mul_cancel₀ d h1τ.ne').symm
    have hscale :
        c * (-τ₁O * (x ⬝ᵥ P *ᵥ x) - p ⬝ᵥ (T₂inv * plant.PΔ) *ᵥ p - τ₃O * 0 -
            x_next ⬝ᵥ P *ᵥ x_next - q ⬝ᵥ T₂inv *ᵥ q + 2 * (x_next ⬝ᵥ P *ᵥ x_next) +
            2 * (q ⬝ᵥ T₂inv *ᵥ q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_pos.le hquad
    rw [hQeff_eq, hdc] at hQeff_bound
    rw [hPC_xn, hPC_x, hT₄_q, hT₄_p]
    linarith

/-- Every feasible solution of the offline design problem `\eqref{eq:OfflineOpt}` admits a positive
definite terminal cost matrix `P_C ≻ 0` and positive scalars `τ_{4,O} > 0` satisfying
`\eqref{eq:P_Cdesign1}`. -/
theorem IsOfflineFeasible.exists_pcDesign
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [∀ j, DecidableEq (nΔ j)]
    {plant : LFTPlant nx nu nw nc δ nΔ} {sol : OfflineSolution nx nu δ}
    (h : IsOfflineFeasible plant sol) :
    ∃ (PC : Matrix nx nx ℝ) (τ₄O : Fin δ → ℝ),
      PC.PosDef ∧ (∀ j, 0 < τ₄O j) ∧ pcDesignLMI plant sol.K PC τ₄O ≤ 0 := by
  have hLMI : invarianceLMI plant sol.P⁻¹ (sol.K * sol.P⁻¹) sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
    rw [h.k_mul_p_inv_eq, h.p_inv_eq]
    exact h.2.2.2.2.1
  exact exists_pcDesign_of_invarianceLMI plant h.p_posDef sol.K h.tau1O_lt_one h.2.1 sol.τ₃O hLMI

/-- **Erratum 2 (`Prop:P_Cdesign` and Appendix `\ref{Ap:P_Cdesignproof}`)**: in `arXiv:2204.02134v3`
(lines 745 and 1044), assuming `w_l = 0` only for `l > k` (or `w_k = 0` for `k > 0` when `k = 0`)
does not imply `\eqref{eq:P_Cbound}` when `w_k ≠ 0`. Constructed here on a non-degenerate LFT
plant satisfying `IsOfflineFeasible` and `pcDesignLMI ≤ 0` with `PC.PosDef` and `x 0 ∈ 𝕏_T`. -/
theorem erratum2_pcDesign_disturbance_at_k (k : ℕ) :
    ∃ (plant : LFTPlant (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 (fun _ ↦ Fin 1))
      (sol : OfflineSolution (Fin 1) (Fin 1) 1)
      (PC : Matrix (Fin 1) (Fin 1) ℝ) (τ₄O : Fin 1 → ℝ)
      (x : ℕ → Fin 1 → ℝ)
      (Δ : ℕ → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
      (w : ℕ → Fin 1 → ℝ),
      plant.A ≠ 0 ∧ plant.B ≠ 0 ∧ plant.Bp ≠ 0 ∧ plant.Bw ≠ 0 ∧
      plant.Cq ≠ 0 ∧ plant.F ≠ 0 ∧ plant.G ≠ 0 ∧
      IsOfflineFeasible plant sol ∧
      PC.PosDef ∧ (∀ j, 0 < τ₄O j) ∧ pcDesignLMI plant sol.K PC τ₄O ≤ 0 ∧
      (∀ l, Δ l ∈ plant.deltaSet) ∧ (∀ l, w l ∈ plant.disturbanceSet) ∧
      (∀ l > k, w l = 0) ∧
      x 0 ∈ baseEllipsoid sol.P ∧
      (∀ l, x (l + 1) = plant.closedLoopStep (Δ l) (x l) (sol.K *ᵥ x l) (w l)) ∧
      x k ⬝ᵥ PC *ᵥ x k <
        (∑ i ∈ Finset.range 2,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i)))) ∧
      x k ⬝ᵥ PC *ᵥ x k <
        (∑' i : ℕ,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i)))) := by
  let plant : LFTPlant (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 (fun _ ↦ Fin 1) :=
    { A := (1 / 2 : ℝ) • 1
      B := 1
      Bp := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
      Bw := (1 / 4 : ℝ) • 1
      Cq := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      Du := 0
      Dw := 0
      PΔ := 1
      Pw := 1
      F := 1
      G := 1
      Qx := 1
      Qu := 1
      hPΔ_pos := PosDef.one
      hPw_pos := PosDef.one
      hQx_pos := PosDef.one
      hQu_pos := PosDef.one }
  let sol : OfflineSolution (Fin 1) (Fin 1) 1 :=
    { Pinv := 1
      Y := -(1 / 2 : ℝ) • 1
      τ₁O := 1 / 2
      τ₂O := fun _ ↦ 1
      τ₃O := 1 / 2 }
  let PC : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
  let τ₄O : Fin 1 → ℝ := fun _ ↦ 4
  let x : ℕ → Fin 1 → ℝ := fun l ↦ if l = k + 1 then (fun _ ↦ (1 / 4 : ℝ)) else 0
  let Δ : ℕ → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := fun _ ↦ 0
  let w : ℕ → Fin 1 → ℝ := fun l ↦ if l = k then (fun _ ↦ (1 : ℝ)) else 0
  have hA0 : plant.A ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [plant] at h0
  have hB0 : plant.B ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [plant] at h0
  have hBp0 : plant.Bp ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) ⟨0, 0⟩
    norm_num [plant] at h0
  have hBw0 : plant.Bw ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [plant] at h0
  have hCq0 : plant.Cq ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h ⟨0, 0⟩) 0
    norm_num [plant] at h0
  have hF0 : plant.F ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [plant] at h0
  have hG0 : plant.G ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [plant] at h0
  have hsolP : sol.P = 1 := by
    rw [offlineSolution_p_def]
    simp [sol]
  have hsolK : sol.K = -(1 / 2 : ℝ) • 1 := by
    rw [offlineSolution_k_def]
    simp [sol]
  have hInvLMI : invarianceLMI plant sol.Pinv sol.Y sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [invarianceLMI_def]
      have hT₂ : blockScale (fun _ : Fin 1 ↦ Fin 1) sol.τ₂O = 1 := by
        simp [sol]
      have hM₁₁_symm :
          (fromBlocks
            (fromBlocks (-sol.τ₁O • sol.Pinv) 0 0 (-blockScale (fun _ ↦ Fin 1) sol.τ₂O * plant.PΔ))
            0 0 (-sol.τ₃O • plant.Pw)).IsSymm := by
        refine isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag
            (by simp [IsSymm, sol])
            (by rw [hT₂]; simp [IsSymm, plant]))
          (by simp [IsSymm, plant])
      have hM₂₂_symm :
          (fromBlocks (-sol.Pinv) 0 0 (-blockScale (fun _ ↦ Fin 1) sol.τ₂O)).IsSymm :=
        isSymm_fromBlocks_diag (by simp [IsSymm, sol]) (by rw [hT₂]; simp [IsSymm])
      exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
    · let u₁ : Fin 1 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ _ : Fin 1, Fin 1) → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : Fin 1 → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
      let u₄ : Fin 1 → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
      let u₅ : (Σ _ : Fin 1, Fin 1) → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
      have hv_eq : v = invarianceVec u₁ u₂ u₃ u₄ u₅ := by
        ext (((i | i) | i) | (i | i)) <;> rfl
      rw [hv_eq, dotProduct_invarianceLMI_mulVec plant (by simp [IsSymm, sol])]
      have hT₂ : blockScale (fun _ : Fin 1 ↦ Fin 1) sol.τ₂O = 1 := by
        simp [sol]
      simp only [plant, sol, hT₂, Matrix.mul_one, one_mulVec, zero_mulVec, smul_mulVec,
        add_zero, dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.one_apply_eq,
        Pi.zero_apply]
      nlinarith [sq_nonneg (u₁ 0 - u₅ ⟨0, 0⟩), sq_nonneg (u₅ ⟨0, 0⟩),
        sq_nonneg (u₄ 0 - u₂ ⟨0, 0⟩ / 2), sq_nonneg (u₂ ⟨0, 0⟩),
        sq_nonneg (u₄ 0 - u₃ 0 / 2), sq_nonneg (u₃ 0)]
  have hConstrLMI : ∀ i : Fin 1, offlineConstraintLMI plant sol.Pinv sol.Y i ≤ 0 := by
    have hP_pos : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := PosDef.one
    have hPoly :
        ∀ y ∈ baseEllipsoid (1 : Matrix (Fin 1) (Fin 1) ℝ),
          (y, (-(1 / 2 : ℝ) • 1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y) ∈ plant.constraintPolytope := by
      intro y hy
      rw [mem_baseEllipsoid_iff, one_mulVec, dotProduct, Fin.sum_univ_one] at hy
      rw [plant.mem_constraintPolytope_iff]
      intro i
      fin_cases i
      simp only [plant, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change y 0 + -(1 / 2 : ℝ) * y 0 ≤ 1
      nlinarith
    have hiff :=
      (offlineConstraintLMI_iff plant hP_pos (-(1 / 2 : ℝ) • 1)).mp hPoly
    simpa [sol, inv_one] using hiff
  have hFeas : IsOfflineFeasible plant sol :=
    ⟨PosDef.one, fun _ ↦ zero_lt_one, by norm_num [sol], by norm_num [sol], hInvLMI,
      by norm_num [sol], hConstrLMI⟩
  have hPC_pos : PC.PosDef := PosDef.one.smul (by norm_num)
  have hPC_LMI : pcDesignLMI plant sol.K PC τ₄O ≤ 0 := by
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [pcDesignLMI_def]
      have hT₄ : blockScale (fun _ : Fin 1 ↦ Fin 1) τ₄O = (4 : ℝ) • 1 := by
        ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases i; fin_cases j; fin_cases a; fin_cases b
        simp [τ₄O]
      have hM₁₁_symm :
          ((plant.A + plant.B * sol.K)ᵀ * PC * (plant.A + plant.B * sol.K) - PC + plant.Qx +
              sol.Kᵀ * plant.Qu * sol.K +
              (plant.Cq + plant.Du * sol.K)ᵀ *
                blockScale (fun _ : Fin 1 ↦ Fin 1) τ₄O *
                (plant.Cq + plant.Du * sol.K)).IsSymm := by
        have hAcl : plant.A + plant.B * sol.K = 0 := by
          rw [hsolK]
          ext i j; fin_cases i; fin_cases j
          norm_num [plant]
        rw [hAcl, hsolK, hT₄]
        ext i j; fin_cases i; fin_cases j; simp [PC, plant]
      have hM₂₂_symm :
          (-blockScale (fun _ : Fin 1 ↦ Fin 1) τ₄O * plant.PΔ +
              plant.Bpᵀ * PC * plant.Bp).IsSymm := by
        rw [hT₄]
        ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases i; fin_cases j; fin_cases a; fin_cases b
        simp [PC, plant]
      exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
    · let u₁ : Fin 1 → ℝ := fun i ↦ v (Sum.inl i)
      let u₂ : (Σ _ : Fin 1, Fin 1) → ℝ := fun i ↦ v (Sum.inr i)
      have hv_eq : v = Sum.elim u₁ u₂ := by
        ext (i | i) <;> rfl
      have hPC_symm : PC.IsSymm := isHermitian_iff_isSymm.mp hPC_pos.isHermitian
      rw [hv_eq, dotProduct_pcDesignLMI_mulVec plant sol.K hPC_symm]
      have hT₄ : blockScale (fun _ : Fin 1 ↦ Fin 1) τ₄O = (4 : ℝ) • 1 := by
        ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases i; fin_cases j; fin_cases a; fin_cases b
        simp [τ₄O]
      have hAcl : plant.A + plant.B * sol.K = 0 := by
        rw [hsolK]
        ext i j; fin_cases i; fin_cases j
        norm_num [plant]
      have hCcl : plant.Cq + plant.Du * sol.K = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
        simp [plant]
      rw [hAcl, hCcl, hsolK, hT₄]
      simp only [plant, PC, zero_mulVec, zero_add, dotProduct, mulVec, Fintype.sum_sigma,
        Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.mul_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      nlinarith [sq_nonneg (u₁ 0), sq_nonneg (u₂ ⟨0, 0⟩)]
  have hx0_mem : x 0 ∈ baseEllipsoid sol.P := by
    rw [hsolP, mem_baseEllipsoid_iff]
    simp [x]
  have hDyn : ∀ l, x (l + 1) = plant.closedLoopStep (Δ l) (x l) (sol.K *ᵥ x l) (w l) := by
    intro l
    rw [LFTPlant.closedLoopStep_def, LFTPlant.nextState_def]
    simp only [Δ, zero_mulVec, mulVec_zero, add_zero]
    have hAcl_x : plant.A *ᵥ x l + plant.B *ᵥ (sol.K *ᵥ x l) = 0 := by
      rw [mulVec_mulVec, ← add_mulVec]
      have hAcl : plant.A + plant.B * sol.K = 0 := by
        rw [hsolK]
        ext i j; fin_cases i; fin_cases j
        norm_num [plant]
      rw [hAcl, zero_mulVec]
    rw [hAcl_x, zero_add]
    ext i
    fin_cases i
    simp only [x, w, plant, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hlk : l = k
    · subst hlk
      simp
    · simp [hlk]
  have hw_dist : ∀ l, w l ∈ plant.disturbanceSet := by
    intro l
    rw [LFTPlant.mem_disturbanceSet_iff]
    simp only [w, plant, one_mulVec, dotProduct, Fin.sum_univ_one]
    split_ifs <;> norm_num
  have hxk_zero : x k = 0 := by
    simp [x]
  have hx_succ : x (k + 1) = fun _ ↦ (1 / 4 : ℝ) := by
    simp [x]
  have hterm0 :
      x (k + 0) ⬝ᵥ plant.Qx *ᵥ x (k + 0) +
          (sol.K *ᵥ x (k + 0)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + 0)) = 0 := by
    simp [hxk_zero]
  have hterm1 :
      0 < x (k + 1) ⬝ᵥ plant.Qx *ᵥ x (k + 1) +
          (sol.K *ᵥ x (k + 1)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + 1)) := by
    rw [hx_succ, hsolK]
    simp only [plant, one_mulVec, smul_mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul]
    norm_num
  have hterm_ge2 :
      ∀ i ≥ 2,
        x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i)) = 0 := by
    intro i hi
    have hne : i ≠ 1 := by omega
    have hxi : x (k + i) = 0 := by simp [x, hne]
    simp [hxi]
  have htsum_eq :
      (∑' i : ℕ,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i)))) =
        ∑ i ∈ Finset.range 2,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i))) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    exact hterm_ge2 i hi
  have hfin_pos :
      x k ⬝ᵥ PC *ᵥ x k <
        ∑ i ∈ Finset.range 2,
          (x (k + i) ⬝ᵥ plant.Qx *ᵥ x (k + i) +
            (sol.K *ᵥ x (k + i)) ⬝ᵥ plant.Qu *ᵥ (sol.K *ᵥ x (k + i))) := by
    rw [hxk_zero, mulVec_zero, dotProduct_zero, Finset.sum_range_succ, Finset.sum_range_one,
      hterm0, zero_add]
    exact hterm1
  refine ⟨plant, sol, PC, τ₄O, x, Δ, w, hA0, hB0, hBp0, hBw0, hCq0, hF0, hG0, hFeas,
    hPC_pos, fun _ ↦ by norm_num [τ₄O], hPC_LMI, fun _ ↦ plant.zero_mem_deltaSet, hw_dist,
    fun l hl ↦ by simp [w, Nat.ne_of_gt hl], hx0_mem, hDyn, hfin_pos, ?_⟩
  rwa [htsum_eq]

end TerminalCostDesign

end Papers.arxiv_2204_02134
