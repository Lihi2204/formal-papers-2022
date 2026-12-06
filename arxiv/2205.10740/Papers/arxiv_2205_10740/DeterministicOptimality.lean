module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas, "Exact
   SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost",
   arXiv:2205.10740, https://arxiv.org/abs/2205.10740. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10740.SdpFormulation

import PaperLib.Analysis.Matrix.BlockSVD
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Optimality of Deterministic State-Feedback Policies (Section 5, Theorem 3)

Formalizes Theorem 3 of Balci–Bakolas (`arXiv:2205.10740v1`): whenever every state transition
matrix `A_k` is invertible, `R_k ≻ 0`, `Σ_0 ≻ 0`, `Σ_d ≻ 0`, `λ ≥ 0`, and the optimal state
covariance sequence is non-singular (`NonSingularStateCov`, Assumption 1, invoked explicitly at
`main.tex` line 641), every minimizer `π' ∈ Π₂` of the NLP (Eq. (20)) — and equivalently every
SDP minimizer `x''` of Eq. (28) — satisfies `Q_k = 0` for all `k ∈ {0, ..., N - 1}` (hence the
optimal policy is deterministic state feedback `u_k = v_k + K_k (x_k - μ_k)`).

## Proof strategy

The paper's proof passes to the single-step subproblem (Eqs. (30)–(31)): for fixed `Σ ≻ 0`,
`Z = A⁻¹ (Σ_{k+1} - W) A⁻ᵀ`, `Y = A⁻¹ B`, and `R ≻ 0`, minimize `tr(R M)` subject to
`Z = Σ + Pᵀ Yᵀ + Y P + Y M Yᵀ` and `[M, P; Pᵀ, Σ] ⪰ 0`. The paper invokes strong SDP duality
and complementary slackness without verifying Slater's condition (indeed strict feasibility can
fail when `Y` is rank-deficient or `Z - Σ` lies on the boundary of the feasible set; moreover the
dual constraint `(32b)` contains a sign/transpose typo `Y H Yᵀ` instead of `Yᵀ H Y` and `H` is
not guaranteed to exist at boundary points).

We prove the exact single-step Theorem 3 result (`singleStep_zero_excess_of_min`) unconditionally
without invoking SDP duality, via an exact deterministic replacement:

1. **Whitening**: set `R^{1/2} = CFC.sqrt R`, `Σ^{1/2} = CFC.sqrt Σ`,
   `Y' = Σ^{-1/2} Y R^{-1/2}`, `K' = R^{1/2} P Σ^{-1/2}`, and
   `Q' = R^{1/2} (M - P Σ⁻¹ Pᵀ) R^{1/2} ⪰ 0`. Then
   `Σ^{-1/2} Z Σ^{-1/2} = (1 + Y' K')(1 + Y' K')ᵀ + Y' Q' (Y')ᵀ` and
   `tr(R M) = tr((K')ᵀ K') + tr(Q')`.
2. **SVD block reduction & Orthogonal Procrustes drop**: decompose `Y'` via
   `Matrix.exists_isBlockSVD` (`PaperLib.Analysis.Matrix.BlockSVD`). If the active block of
   `Q'` vanishes, `K'` already attains the target covariance at strictly lower cost; otherwise
   on the active positive singular-value diagonal `D ≻ 0`, maximizing `tr(D⁻¹ H̃)` over
   `H̃ H̃ᵀ = H Hᵀ + Q₁₁` via `Matrix.exists_orthogonal_mem_traceMaximizerSet` achieves
   `tr(D⁻¹ H̃) = tr((D⁻¹ (H Hᵀ + Q₁₁) D⁻¹)^{1/2}) > tr((D⁻¹ H Hᵀ D⁻¹)^{1/2}) ≥ tr(D⁻¹ H)`
   by strict monotonicity of `A ↦ tr(A^{1/2})` (from Loewner–Heinz monotonicity).

## Main declarations

- `SingleStepFeasible`: feasible pairs `(M, P)` of Eqs. (30)–(31).
- `singleStep_zero_excess_of_min`: any minimizer `(M, P)` of `tr(R M)` in Eq. (31) satisfies
  `M - P Σ⁻¹ Pᵀ = 0`.
- `singleStep_weak_duality` & `singleStep_zero_excess_of_complementary_slackness`: the paper's
  corrected dual problem Eq. (32) (`Q₁₁ = R - Yᵀ H Y`, `Q₁₂ᵀ = -H Y`) and its complementary
  slackness step Eqs. (33)–(35), formalized faithfully alongside the Slater-free main proof.
- `nlp_minimizer_Q_eq_zero`, `nlp_minimizer_Q_eq_zero_of_nonSingularStateCov`,
  `nlp_minimizer_Q_eq_zero_of_posDef_noise`: Theorem 3 (`main.tex` lines 558–561) for NLP
  minimizers `π' ∈ Π₂`.
- `sdp_minimizer_deterministic`, `sdp_minimizer_deterministic_of_nonSingularStateCov`,
  `sdp_minimizer_deterministic_of_posDef_noise`: Theorem 3 corollary for SDP minimizers `x''` of
  Eq. (28): `x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ` and `x''.toRandomized`
  is deterministic (`IsDeterministicCausal`).

## Source correspondence

- `main.tex` (lines 556–662):
  - Eqs. `\eqref{eq:theorem3-problem}`, `\eqref{eq:theorem3-problem-compact}`:
    `SingleStepFeasible`, `singleStep_zero_excess_of_min`.
  - Eqs. `\eqref{eq:theorem3-dual-objective}`–`\eqref{eq:comp-slack-eqns}`:
    `SingleStepDualFeasible`, `singleStep_weak_duality`,
    `singleStep_zero_excess_of_complementary_slackness`.
  - Theorem 3 (`\begin{theorem}` at line 558): `nlp_minimizer_Q_eq_zero`,
    `nlp_minimizer_Q_eq_zero_of_nonSingularStateCov`, `sdp_minimizer_deterministic`,
    `sdp_minimizer_deterministic_of_nonSingularStateCov`.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Papers.arxiv_2205_10740

section SingleStepSubproblem

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feasible set for the compact single-step subproblem Eq. `\eqref{eq:theorem3-problem-compact}`:
pairs `(M, P)` satisfying `Z = Σ + Pᵀ Yᵀ + Y P + Y M Yᵀ` and `[M, P; Pᵀ, Σ] ⪰ 0`. -/
structure SingleStepFeasible (S Z : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) where
  /-- Control second-moment variable `M ∈ S_m^+`. -/
  M : Matrix κ κ ℝ
  /-- Cross-covariance variable `P ∈ ℝ^{m × n}`. -/
  P : Matrix κ ι ℝ
  /-- Equality constraint `Z = Σ + Pᵀ Yᵀ + Y P + Y M Yᵀ` (Eq. (31b)). -/
  eq_Z : Z = S + Pᵀ * Yᵀ + Y * P + Y * M * Yᵀ
  /-- Block PSD constraint `[M, P; Pᵀ, Σ] ⪰ 0` (Eq. (31c)). -/
  lmi : (Matrix.fromBlocks M P Pᵀ S).PosSemidef

/-- Dual feasible variables `(H, Q₁₁, Q₁₂, Q₂₂)` for the corrected dual problem Eq. (32):
`Q = [Q₁₁, Q₁₂; Q₁₂ᵀ, Q₂₂] ⪰ 0`, `Hᵀ = H`, `Q₁₁ = R - Yᵀ H Y`, `Q₁₂ᵀ = -H Y`.
(Note `main.tex` line 603 writes `Y H Yᵀ` instead of `Yᵀ H Y` and line 602 writes `Q ∈ S_n^+`
instead of `S_{m+n}^+`.) -/
structure SingleStepDualFeasible (R : Matrix κ κ ℝ) (Y : Matrix ι κ ℝ) where
  /-- Symmetric Lagrange multiplier `H ∈ S_n` for the equality constraint Eq. (31b). -/
  H : Matrix ι ι ℝ
  /-- Top-left block `Q₁₁ ∈ S_m` of the dual PSD multiplier. -/
  Q₁₁ : Matrix κ κ ℝ
  /-- Off-diagonal block `Q₁₂ ∈ ℝ^{m × n}` of the dual PSD multiplier. -/
  Q₁₂ : Matrix κ ι ℝ
  /-- Bottom-right block `Q₂₂ ∈ S_n` of the dual PSD multiplier. -/
  Q₂₂ : Matrix ι ι ℝ
  /-- Symmetry `Hᵀ = H`. -/
  symm_H : Hᵀ = H
  /-- Dual PSD constraint `Q = [Q₁₁, Q₁₂; Q₁₂ᵀ, Q₂₂] ⪰ 0`. -/
  posSemidef_Q : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂).PosSemidef
  /-- Corrected stationarity condition Eq. (32b): `Q₁₁ = R - Yᵀ H Y`. -/
  eq_Q₁₁ : Q₁₁ = R - Yᵀ * H * Y
  /-- Stationarity condition Eq. (32c): `Q₁₂ᵀ = -H Y`. -/
  eq_Q₁₂T : Q₁₂ᵀ = -(H * Y)

/-- Weak duality for the corrected single-step dual Eq. (32):
`tr(H (Z - Σ) - Q₂₂ Σ) ≤ tr(R M)` for every primal feasible `(M, P)` and dual feasible `(H, Q)`. -/
theorem singleStep_weak_duality {S Z : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {Y : Matrix ι κ ℝ}
    (x : SingleStepFeasible S Z Y) (d : SingleStepDualFeasible R Y) :
    (d.H * (Z - S) - d.Q₂₂ * S).trace ≤ (R * x.M).trace := by
  have hQ_tr : 0 ≤ (Matrix.fromBlocks d.Q₁₁ d.Q₁₂ d.Q₁₂ᵀ d.Q₂₂ *
      Matrix.fromBlocks x.M x.P x.Pᵀ S).trace :=
    Matrix.PosSemidef.trace_mul_nonneg d.posSemidef_Q x.lmi
  have hblk_tr : (Matrix.fromBlocks d.Q₁₁ d.Q₁₂ d.Q₁₂ᵀ d.Q₂₂ *
      Matrix.fromBlocks x.M x.P x.Pᵀ S).trace =
      (d.Q₁₁ * x.M).trace + (d.Q₁₂ * x.Pᵀ).trace + (d.Q₁₂ᵀ * x.P).trace +
        (d.Q₂₂ * S).trace := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Finset.sum_add_distrib]
    ring
  have hQ₁₁M : (d.Q₁₁ * x.M).trace = (R * x.M).trace - (d.H * (Y * x.M * Yᵀ)).trace := by
    rw [d.eq_Q₁₁, Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    calc (Yᵀ * d.H * Y * x.M).trace = (Yᵀ * (d.H * (Y * x.M))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (d.H * (Y * x.M) * Yᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (d.H * (Y * x.M * Yᵀ)).trace := by simp only [Matrix.mul_assoc]
  have hQ₁₂P : (d.Q₁₂ᵀ * x.P).trace = -(d.H * (Y * x.P)).trace := by
    rw [d.eq_Q₁₂T, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  have hQ₁₂PT : (d.Q₁₂ * x.Pᵀ).trace = -(d.H * (x.Pᵀ * Yᵀ)).trace := by
    have h1 : d.Q₁₂ = -(Yᵀ * d.H) := by
      have ht := congrArg Matrix.transpose d.eq_Q₁₂T
      simp only [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
        d.symm_H] at ht
      exact ht
    rw [h1, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc (Yᵀ * d.H * x.Pᵀ).trace = (Yᵀ * (d.H * x.Pᵀ)).trace := by rw [Matrix.mul_assoc]
      _ = (d.H * x.Pᵀ * Yᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (d.H * (x.Pᵀ * Yᵀ)).trace := by rw [Matrix.mul_assoc]
  have hZS : (d.H * (Z - S)).trace =
      (d.H * (x.Pᵀ * Yᵀ)).trace + (d.H * (Y * x.P)).trace + (d.H * (Y * x.M * Yᵀ)).trace := by
    have hsub : Z - S = x.Pᵀ * Yᵀ + Y * x.P + Y * x.M * Yᵀ := by
      calc Z - S = (S + x.Pᵀ * Yᵀ + Y * x.P + Y * x.M * Yᵀ) - S := by rw [← x.eq_Z]
        _ = x.Pᵀ * Yᵀ + Y * x.P + Y * x.M * Yᵀ := by abel
    rw [hsub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
  rw [Matrix.trace_sub, hZS]
  rw [hblk_tr, hQ₁₁M, hQ₁₂P, hQ₁₂PT] at hQ_tr
  linarith

/-- Complementary slackness algebra of Eqs. (33)–(35) (`main.tex` lines 626–659):
if a dual feasible point `(H, Q)` exists with zero duality gap (`Q · [M, P; Pᵀ, Σ] = 0`), `Σ ≻ 0`,
and `R ≻ 0`, then `M - P Σ⁻¹ Pᵀ = 0`. -/
theorem singleStep_zero_excess_of_complementary_slackness [DecidableEq ι]
    {S Z : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {Y : Matrix ι κ ℝ}
    (hS : S.PosDef) (hR : R.PosDef)
    (x : SingleStepFeasible S Z Y) (d : SingleStepDualFeasible R Y)
    (hcs : Matrix.fromBlocks d.Q₁₁ d.Q₁₂ d.Q₁₂ᵀ d.Q₂₂ *
      Matrix.fromBlocks x.M x.P x.Pᵀ S = 0) :
    x.M - x.P * S⁻¹ * x.Pᵀ = 0 := by
  classical
  let ℳ : Matrix κ κ ℝ := x.M - x.P * S⁻¹ * x.Pᵀ
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hfact : Matrix.fromBlocks x.M x.P x.Pᵀ S =
      Matrix.fromBlocks (1 : Matrix κ κ ℝ) (x.P * S⁻¹) 0 (1 : Matrix ι ι ℝ) *
      Matrix.fromBlocks ℳ 0 0 S *
      Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 (S⁻¹ * x.Pᵀ) (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · calc x.M = ℳ + x.P * (1 * S⁻¹) * x.Pᵀ := by
            rw [Matrix.one_mul]; dsimp only [ℳ]; abel
        _ = ℳ + x.P * ((S⁻¹ * S) * S⁻¹) * x.Pᵀ := by rw [hS_inv_mul]
        _ = ℳ + x.P * S⁻¹ * (S * (S⁻¹ * x.Pᵀ)) := by simp only [Matrix.mul_assoc]
        _ = ℳ + x.P * S⁻¹ * S * (S⁻¹ * x.Pᵀ) := by simp only [Matrix.mul_assoc]
    · calc x.P = x.P * (S⁻¹ * S) := by rw [hS_inv_mul, Matrix.mul_one]
        _ = x.P * S⁻¹ * S := by rw [Matrix.mul_assoc]
    · calc x.Pᵀ = (S * S⁻¹) * x.Pᵀ := by rw [hS_mul_inv, Matrix.one_mul]
        _ = S * (S⁻¹ * x.Pᵀ) := by rw [Matrix.mul_assoc]
  have hR_inv : Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 (S⁻¹ * x.Pᵀ) (1 : Matrix ι ι ℝ) *
      Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 (-(S⁻¹ * x.Pᵀ)) (1 : Matrix ι ι ℝ) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      add_neg_cancel]
  have hcs' : Matrix.fromBlocks d.Q₁₁ d.Q₁₂ d.Q₁₂ᵀ d.Q₂₂ *
      Matrix.fromBlocks (1 : Matrix κ κ ℝ) (x.P * S⁻¹) 0 (1 : Matrix ι ι ℝ) *
      Matrix.fromBlocks ℳ 0 0 S = 0 := by
    have hmul := congrArg (· * Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 (-(S⁻¹ * x.Pᵀ))
      (1 : Matrix ι ι ℝ)) hcs
    rw [Matrix.zero_mul, hfact, Matrix.mul_assoc, Matrix.mul_assoc, hR_inv, Matrix.mul_one] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hcs'
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hcs'
  have hQ₁₁ℳ : d.Q₁₁ * ℳ = 0 := by
    ext i j
    have hij := congrFun (congrFun hcs' (Sum.inl i)) (Sum.inl j)
    simpa only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply] using hij
  have hQ₁₂Tℳ : d.Q₁₂ᵀ * ℳ = 0 := by
    ext i j
    have hij := congrFun (congrFun hcs' (Sum.inr i)) (Sum.inl j)
    simpa only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using hij
  have hℳ_symm : ℳᵀ = ℳ := by
    have hM_symm : x.Mᵀ = x.M := by
      have hM_psd : x.M.PosSemidef := posSemidef_of_fromBlocks_posSemidef hS x.lmi
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_psd.isHermitian.eq
    dsimp only [ℳ]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM_symm, hSinv_symm, Matrix.mul_assoc]
  have hQ₁₁_symm : d.Q₁₁ᵀ = d.Q₁₁ := by
    have h1 := d.posSemidef_Q.isHermitian.eq
    have h11 := congrArg Matrix.toBlocks₁₁ h1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.toBlocks_fromBlocks₁₁] using h11
  have hℳQ₁₁ : ℳ * d.Q₁₁ = 0 := by
    have ht := congrArg Matrix.transpose hQ₁₁ℳ
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero, hℳ_symm, hQ₁₁_symm] using ht
  have hℳYT_H : ℳ * Yᵀ * d.H = 0 := by
    have hHYℳ : d.H * Y * ℳ = 0 := by
      rw [d.eq_Q₁₂T, Matrix.neg_mul] at hQ₁₂Tℳ
      exact neg_eq_zero.mp hQ₁₂Tℳ
    have ht := congrArg Matrix.transpose hHYℳ
    simp only [Matrix.transpose_mul, Matrix.transpose_zero, hℳ_symm, d.symm_H,
      Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht
  have hℳR : ℳ * R = 0 := by
    have hstep : ℳ * d.Q₁₁ = ℳ * R - ℳ * Yᵀ * d.H * Y := by
      rw [d.eq_Q₁₁, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [hℳQ₁₁, hℳYT_H, Matrix.zero_mul, sub_zero] at hstep
    exact hstep.symm
  calc ℳ = ℳ * (R * R⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
          Matrix.mul_one]
    _ = (ℳ * R) * R⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hℳR, Matrix.zero_mul]

end SingleStepSubproblem

section DeterministicReduction

private lemma trace_sqrt_diag_inv_mul_strict {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, 0 < d i) {H Q : Matrix r r ℝ} (hQ : Q.PosSemidef) (hQ_ne : Q ≠ 0) :
    ((diagonal d)⁻¹ * H).trace <
      (CFC.sqrt ((diagonal d)⁻¹ * (H * Hᵀ + Q) * (diagonal d)⁻¹)).trace := by
  let Dinv : Matrix r r ℝ := (diagonal d)⁻¹
  have hDinv_pd : Dinv.PosDef := (Matrix.PosDef.diagonal hd).inv
  have hDinv_symm : Dinvᵀ = Dinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hDinv_pd.isHermitian.eq
  let M₀ : Matrix r r ℝ := Dinv * (H * Hᵀ) * Dinv
  let M₁ : Matrix r r ℝ := Dinv * (H * Hᵀ + Q) * Dinv
  have hM₀_psd : M₀.PosSemidef := by
    have hHH : (H * Hᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
        (Matrix.PosSemidef.one (n := r) (R := ℝ)).mul_mul_conjTranspose_same H
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hDinv_symm] using
      hHH.mul_mul_conjTranspose_same Dinv
  have hM_diff : M₁ - M₀ = Dinv * Q * Dinv := by
    dsimp only [M₀, M₁]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  have hdiff_psd : (M₁ - M₀).PosSemidef := by
    rw [hM_diff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hDinv_symm] using
      hQ.mul_mul_conjTranspose_same Dinv
  have hM_le : M₀ ≤ M₁ := Matrix.le_iff.mpr hdiff_psd
  have hDinv_u : IsUnit Dinv.det := (Matrix.isUnit_iff_isUnit_det _).mp hDinv_pd.isUnit
  have hDinv_mul : Dinv * Dinv⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDinv_u
  have hDinv_inv_mul : Dinv⁻¹ * Dinv = 1 := Matrix.nonsing_inv_mul _ hDinv_u
  have hM_ne : M₀ ≠ M₁ := by
    intro heq
    have hsub0 : Dinv * Q * Dinv = 0 := by rw [← hM_diff, heq, sub_self]
    have hQ0 : Q = 0 := by
      calc Q = (Dinv⁻¹ * Dinv) * Q * (Dinv * Dinv⁻¹) := by
            rw [hDinv_inv_mul, hDinv_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Dinv⁻¹ * (Dinv * Q * Dinv) * Dinv⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsub0, Matrix.mul_zero, Matrix.zero_mul]
    exact hQ_ne hQ0
  have hstrict : (CFC.sqrt M₀).trace < (CFC.sqrt M₁).trace := by
    have hM₁_psd : M₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hM₀_psd.nonneg.trans hM_le)
    have hsqrt_le : CFC.sqrt M₀ ≤ CFC.sqrt M₁ := by
      rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow]
      exact hM₀_psd.rpow_le_rpow_of_mem_Icc_zero_one (by norm_num) hM_le
    have hdiff : (CFC.sqrt M₁ - CFC.sqrt M₀).PosSemidef := Matrix.le_iff.mp hsqrt_le
    have hdiff_ne : CFC.sqrt M₁ - CFC.sqrt M₀ ≠ 0 := by
      intro h0
      have heq : CFC.sqrt M₀ = CFC.sqrt M₁ := (sub_eq_zero.mp h0).symm
      have hsq₀ : CFC.sqrt M₀ * CFC.sqrt M₀ = M₀ := CFC.sqrt_mul_sqrt_self M₀ hM₀_psd.nonneg
      have hsq₁ : CFC.sqrt M₁ * CFC.sqrt M₁ = M₁ := CFC.sqrt_mul_sqrt_self M₁ hM₁_psd.nonneg
      apply hM_ne
      rw [← hsq₀, ← hsq₁, heq]
    have htr_ne : (CFC.sqrt M₁ - CFC.sqrt M₀).trace ≠ 0 :=
      mt hdiff.trace_eq_zero_iff.mp hdiff_ne
    have htr_pos : 0 < (CFC.sqrt M₁ - CFC.sqrt M₀).trace :=
      lt_of_le_of_ne hdiff.trace_nonneg htr_ne.symm
    rw [Matrix.trace_sub] at htr_pos
    linarith
  have hnuc : (CFC.sqrt M₀).trace = Matrix.nuclearNorm (Hᵀ * Dinv) := by
    have hM₀_eq : M₀ = (Hᵀ * Dinv)ᵀ * (Hᵀ * Dinv) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hDinv_symm]
      simp only [M₀, Matrix.mul_assoc]
    rw [hM₀_eq, ← Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]
  have htr_le : (Dinv * H).trace ≤ Matrix.nuclearNorm (Hᵀ * Dinv) := by
    have h1 : (Dinv * H).trace = ((Hᵀ * Dinv) * 1).trace := by
      rw [Matrix.mul_one, ← Matrix.trace_transpose, Matrix.transpose_mul, hDinv_symm]
    rw [h1]
    refine (le_abs_self _).trans ?_
    refine Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one ?_
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  linarith

private lemma fullRank_procrustes_strict_drop {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, 0 < d i) (K₁ : Matrix r r ℝ) {Q₁ : Matrix r r ℝ}
    (hQ₁ : Q₁.PosSemidef) (hQ₁_ne : Q₁ ≠ 0) :
    ∃ K₂ : Matrix r r ℝ,
      (1 + diagonal d * K₂) * (1 + diagonal d * K₂)ᵀ =
        (1 + diagonal d * K₁) * (1 + diagonal d * K₁)ᵀ + diagonal d * Q₁ * (diagonal d)ᵀ ∧
      (K₂ᵀ * K₂).trace < (K₁ᵀ * K₁).trace + Q₁.trace := by
  let D : Matrix r r ℝ := diagonal d
  let Dinv : Matrix r r ℝ := D⁻¹
  have hD_pd : D.PosDef := Matrix.PosDef.diagonal hd
  have hD_u : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pd.isUnit
  have hDDinv : D * Dinv = 1 := Matrix.mul_nonsing_inv _ hD_u
  have hDinv_symm : Dinvᵀ = Dinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD_pd.inv.isHermitian.eq
  let H : Matrix r r ℝ := Dinv + K₁
  let T : Matrix r r ℝ := H * Hᵀ + Q₁
  have hT_psd : T.PosSemidef := by
    have hHH : (H * Hᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
        (Matrix.PosSemidef.one (n := r) (R := ℝ)).mul_mul_conjTranspose_same H
    exact hHH.add hQ₁
  let S_T : Matrix r r ℝ := CFC.sqrt T
  have hST_psd : S_T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have hST_symm : S_Tᵀ = S_T := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hST_psd.isHermitian.eq
  have hST_sq : S_T * S_Tᵀ = T := by
    rw [hST_symm]
    exact CFC.sqrt_mul_sqrt_self T hT_psd.nonneg
  let C : Matrix r r ℝ := Dinv * S_T
  obtain ⟨W, hW_orth, hW_max⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet C
  have hW_mul : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
  let H₂ : Matrix r r ℝ := S_T * W
  let K₂ : Matrix r r ℝ := H₂ - Dinv
  have hH₂_sq : H₂ * H₂ᵀ = T := by
    calc H₂ * H₂ᵀ = S_T * (W * Wᵀ) * S_Tᵀ := by
          dsimp only [H₂]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S_T * S_Tᵀ := by rw [hW_mul, Matrix.mul_one]
      _ = T := hST_sq
  refine ⟨K₂, ?_, ?_⟩
  · have hstep1 : 1 + D * K₂ = D * H₂ := by
      rw [show K₂ = H₂ - Dinv from rfl, Matrix.mul_sub, hDDinv, add_sub_cancel]
    have hstep2 : 1 + D * K₁ = D * H := by
      rw [show H = Dinv + K₁ from rfl, Matrix.mul_add, hDDinv]
    rw [hstep1, hstep2]
    calc D * H₂ * (D * H₂)ᵀ = D * (H₂ * H₂ᵀ) * Dᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D * (H * Hᵀ + Q₁) * Dᵀ := by rw [hH₂_sq]
      _ = D * H * (D * H)ᵀ + D * Q₁ * Dᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · have htr_H₂ : (H₂ᵀ * H₂).trace = (Hᵀ * H).trace + Q₁.trace := by
      calc (H₂ᵀ * H₂).trace = (H₂ * H₂ᵀ).trace := Matrix.trace_mul_comm _ _
        _ = (H * Hᵀ + Q₁).trace := by rw [hH₂_sq]
        _ = (H * Hᵀ).trace + Q₁.trace := Matrix.trace_add _ _
        _ = (Hᵀ * H).trace + Q₁.trace := by rw [Matrix.trace_mul_comm]
    have hK₂_exp : (K₂ᵀ * K₂).trace =
        (H₂ᵀ * H₂).trace - 2 * (Dinv * H₂).trace + (Dinv * Dinv).trace := by
      have hsym : (H₂ᵀ * Dinv).trace = (Dinv * H₂).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hDinv_symm,
          Matrix.trace_mul_comm]
      have hKt : K₂ᵀ = H₂ᵀ - Dinv := by
        dsimp only [K₂]; rw [Matrix.transpose_sub, hDinv_symm]
      rw [hKt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub, hsym]
      ring
    have hK₁_exp : (K₁ᵀ * K₁).trace =
        (Hᵀ * H).trace - 2 * (Dinv * H).trace + (Dinv * Dinv).trace := by
      have hK₁_eq : K₁ = H - Dinv := by dsimp only [H]; abel
      have hsym : (Hᵀ * Dinv).trace = (Dinv * H).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hDinv_symm,
          Matrix.trace_mul_comm]
      conv_lhs => rw [hK₁_eq]
      rw [Matrix.transpose_sub, hDinv_symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hsym]
      ring
    have hmax_eq : (Dinv * H₂).trace = Matrix.nuclearNorm C := by
      calc (Dinv * H₂).trace = (C * W).trace := by dsimp only [C, H₂]; rw [Matrix.mul_assoc]
        _ = Matrix.nuclearNorm C := (Matrix.mem_traceMaximizerSet_iff.mp hW_max).2
    have hnuc_eq : Matrix.nuclearNorm C =
        (CFC.sqrt (Dinv * (H * Hᵀ + Q₁) * Dinv)).trace := by
      rw [← Matrix.nuclearNorm_transpose C, Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self,
        Matrix.transpose_transpose]
      have hCCt : C * Cᵀ = Dinv * (H * Hᵀ + Q₁) * Dinv := by
        calc C * Cᵀ = (Dinv * S_T) * (S_Tᵀ * Dinvᵀ) := by dsimp only [C]; rw [Matrix.transpose_mul]
          _ = Dinv * (S_T * S_Tᵀ) * Dinv := by rw [hDinv_symm]; simp only [Matrix.mul_assoc]
          _ = Dinv * (H * Hᵀ + Q₁) * Dinv := by rw [hST_sq]
      rw [hCCt]
    have hstrict := trace_sqrt_diag_inv_mul_strict hd (H := H) hQ₁ hQ₁_ne
    dsimp only [Dinv, D] at hmax_eq hnuc_eq hK₂_exp hK₁_exp
    linarith

private lemma trace_blockReconstruct_eq_trace_diag
    {n m r n₂ m₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype r] [Fintype n₂] [Fintype m₂]
    (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (X : Matrix r r ℝ) (Y : Matrix r m₂ ℝ) (Z : Matrix n₂ r ℝ) (W : Matrix n₂ m₂ ℝ) :
    ((Matrix.blockReconstruct eRow eCol U V X Y Z W)ᵀ *
      Matrix.blockReconstruct eRow eCol U V X Y Z W).trace =
      (Xᵀ * X).trace + (Yᵀ * Y).trace + (Zᵀ * Z).trace + (Wᵀ * W).trace := by
  classical
  let B : Matrix (r ⊕ n₂) (r ⊕ m₂) ℝ := Matrix.fromBlocks X Y Z W
  let R : Matrix n m ℝ := Matrix.reindex eCol eRow B
  have hrec : Matrix.blockReconstruct eRow eCol U V X Y Z W = V * R * Uᵀ := rfl
  have hprod : (V * R * Uᵀ)ᵀ * (V * R * Uᵀ) = U * (Rᵀ * R) * Uᵀ := by
    calc (V * R * Uᵀ)ᵀ * (V * R * Uᵀ)
        = (U * Rᵀ * Vᵀ) * (V * R * Uᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U * Rᵀ * (Vᵀ * V) * R * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Rᵀ * R) * Uᵀ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr1 : (U * (Rᵀ * R) * Uᵀ).trace = (Rᵀ * R).trace := by
    calc (U * (Rᵀ * R) * Uᵀ).trace = (Uᵀ * U * (Rᵀ * R)).trace := Matrix.trace_mul_cycle _ _ _
      _ = (Rᵀ * R).trace := by rw [hU, Matrix.one_mul]
  have htr2 : (Rᵀ * R).trace = (Bᵀ * B).trace := by
    have hRt : Rᵀ = Matrix.reindex eRow eCol Bᵀ := by
      ext i j; simp [R, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hRt]
    have hRmul : Matrix.reindex eRow eCol Bᵀ * Matrix.reindex eCol eRow B =
        Matrix.reindex eRow eRow (Bᵀ * B) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← eCol.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hRmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eRow.symm]
  have htr3 : (Bᵀ * B).trace =
      (Xᵀ * X).trace + (Yᵀ * Y).trace + (Zᵀ * Z).trace + (Wᵀ * W).trace := by
    dsimp only [B]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Finset.sum_add_distrib]
    change (∑ i, (Xᵀ * X) i i + ∑ i, (Zᵀ * Z) i i) +
        (∑ i, (Yᵀ * Y) i i + ∑ i, (Wᵀ * W) i i) =
      ∑ i, (Xᵀ * X) i i + ∑ i, (Yᵀ * Y) i i + ∑ i, (Zᵀ * Z) i i + ∑ i, (Wᵀ * W) i i
    ring
  rw [hrec, hprod, htr1, htr2, htr3]

private lemma reindex_mul_reindex_local {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (e₁ : a ≃ a') (e₂ : b ≃ b') (e₃ : c ≃ c') (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e₂.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma transpose_reindex_fromBlocks_local {a₁ a₂ b₁ b₂ a b : Type*}
    (e₁ : a₁ ⊕ a₂ ≃ a) (e₂ : b₁ ⊕ b₂ ≃ b)
    (X : Matrix a₁ b₁ ℝ) (Y : Matrix a₁ b₂ ℝ) (Z : Matrix a₂ b₁ ℝ) (W : Matrix a₂ b₂ ℝ) :
    (Matrix.reindex e₁ e₂ (Matrix.fromBlocks X Y Z W))ᵀ =
      Matrix.reindex e₂ e₁ (Matrix.fromBlocks Xᵀ Zᵀ Yᵀ Wᵀ) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Matrix.fromBlocks_transpose]

private lemma normalized_exists_deterministic_lt {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y' : Matrix ι κ ℝ) (K' : Matrix κ ι ℝ) {Q' : Matrix κ κ ℝ}
    (hQ' : Q'.PosSemidef) (hQ'_ne : Q' ≠ 0) :
    ∃ Ktilde : Matrix κ ι ℝ,
      (1 + Y' * Ktilde) * (1 + Y' * Ktilde)ᵀ =
        (1 + Y' * K') * (1 + Y' * K')ᵀ + Y' * Q' * Y'ᵀ ∧
      (Ktildeᵀ * Ktilde).trace < (K'ᵀ * K').trace + Q'.trace := by
  classical
  obtain ⟨eRow, eCol, U, d, V, hsvd⟩ := Matrix.exists_isBlockSVD Y'
  have hU_orth := hsvd.mem_orthogonalGroup_left
  have hV_orth := hsvd.mem_orthogonalGroup_right
  have hU_ut : U * Uᵀ = 1 := hsvd.mul_transpose_left
  have hU_tu : Uᵀ * U = 1 := hsvd.transpose_mul_left
  have hV_vt : V * Vᵀ = 1 := hsvd.mul_transpose_right
  have hV_tv : Vᵀ * V = 1 := hsvd.transpose_mul_right
  let r := Fin Y'.rank
  let m₂ := Fin (Fintype.card ι - Y'.rank)
  let n₂ := Fin (Fintype.card κ - Y'.rank)
  let Q₁₁ : Matrix r r ℝ := Matrix.blockX eCol eCol V V Q'
  let Q₁₂ : Matrix r n₂ ℝ := Matrix.blockY eCol eCol V V Q'
  let Q₂₁ : Matrix n₂ r ℝ := Matrix.blockZ eCol eCol V V Q'
  let Q₂₂ : Matrix n₂ n₂ ℝ := Matrix.blockW eCol eCol V V Q'
  have hQ_blk_psd : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosSemidef := by
    have hconj : (Vᵀ * Q' * V).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hQ'.mul_mul_conjTranspose_same Vᵀ
    have hsub : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ = (Vᵀ * Q' * V).submatrix eCol eCol := by
      dsimp only [Q₁₁, Q₁₂, Q₂₁, Q₂₂]
      rw [Matrix.blockX_def, Matrix.blockY_def, Matrix.blockZ_def, Matrix.blockW_def,
        Matrix.fromBlocks_toBlocks]
    rw [hsub]
    exact hconj.submatrix eCol
  have hQ₁₁_psd : Q₁₁.PosSemidef := by
    simpa only [Matrix.toBlocks_fromBlocks₁₁] using hQ_blk_psd.toBlocks₁₁
  have hQ_tr : Q'.trace = Q₁₁.trace + Q₂₂.trace := by
    calc Q'.trace = (V * (Vᵀ * Q')).trace := by
          rw [← Matrix.mul_assoc, hV_vt, Matrix.one_mul]
      _ = (Vᵀ * Q' * V).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᵀ * Q' * V).submatrix eCol eCol).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          rw [← eCol.sum_comp]
      _ = (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).trace := by
          dsimp only [Q₁₁, Q₁₂, Q₂₁, Q₂₂]
          rw [Matrix.blockX_def, Matrix.blockY_def, Matrix.blockZ_def, Matrix.blockW_def,
            Matrix.fromBlocks_toBlocks]
      _ = Q₁₁.trace + Q₂₂.trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  have hQ'_pos : 0 < Q'.trace :=
    lt_of_le_of_ne hQ'.trace_nonneg (Ne.symm (mt hQ'.trace_eq_zero_iff.mp hQ'_ne))
  have hQ_block_mul :
      Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ n₂ ℝ) *
        Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
        (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ n₂ ℝ))ᵀ =
      Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) (0 : Matrix r m₂ ℝ)
        (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero, add_zero]
  have hYQY :
      Y' * Q' * Y'ᵀ =
        U * Matrix.reindex eRow eRow
          (Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) (0 : Matrix r m₂ ℝ)
            (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ)) * Uᵀ := by
    have hre_Q : Q' = V * Matrix.reindex eCol eCol (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) * Vᵀ := by
      have hb := @Matrix.blockReconstruct_blocks κ κ r n₂ n₂ ℝ _ _ _ _ _ eCol eCol V V
        hV_orth hV_orth Q'
      rw [← hb]
      rfl
    have hYt :
        Y'ᵀ = V * Matrix.reindex eCol eRow
          (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) 0)ᵀ * Uᵀ := by
      have hYeq : Y' = U * Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) * Vᵀ :=
        hsvd.eq_mul
      calc Y'ᵀ = (U * Matrix.reindex eRow eCol
            (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) 0) * Vᵀ)ᵀ :=
            congrArg Matrix.transpose hYeq
        _ = V * (Matrix.reindex eRow eCol
              (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) 0))ᵀ * Uᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.reindex eCol eRow
              (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) 0)ᵀ * Uᵀ := by
            rw [transpose_reindex_fromBlocks_local, Matrix.fromBlocks_transpose]
    conv_lhs =>
      rhs; rw [hYt]
    conv_lhs =>
      lhs; lhs; rw [hsvd.eq_mul]
    conv_lhs =>
      lhs; rhs; rw [hre_Q]
    calc (U * Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) * Vᵀ) *
          (V * Matrix.reindex eCol eCol (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) * Vᵀ) *
          (V * Matrix.reindex eCol eRow (Matrix.fromBlocks (diagonal d) 0 0 0)ᵀ * Uᵀ)
        = U * (Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) *
            ((Vᵀ * V) * Matrix.reindex eCol eCol (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) *
              (Vᵀ * V)) *
            Matrix.reindex eCol eRow (Matrix.fromBlocks (diagonal d) 0 0 0)ᵀ) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) *
            Matrix.reindex eCol eCol (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) *
            Matrix.reindex eCol eRow (Matrix.fromBlocks (diagonal d) 0 0 0)ᵀ) * Uᵀ := by
          rw [hV_tv, Matrix.one_mul, Matrix.mul_one]
      _ = U * Matrix.reindex eRow eRow
            (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ n₂ ℝ) *
              Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
              (Matrix.fromBlocks (diagonal d) 0 (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ n₂ ℝ))ᵀ) *
            Uᵀ := by
          rw [reindex_mul_reindex_local, reindex_mul_reindex_local]
      _ = U * Matrix.reindex eRow eRow
            (Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) 0 0 0) * Uᵀ := by
          rw [hQ_block_mul]
  let K₁₁ : Matrix r r ℝ := Matrix.blockX eRow eCol U V K'
  let K₁₂ : Matrix r m₂ ℝ := Matrix.blockY eRow eCol U V K'
  let K₂₁ : Matrix n₂ r ℝ := Matrix.blockZ eRow eCol U V K'
  let K₂₂ : Matrix n₂ m₂ ℝ := Matrix.blockW eRow eCol U V K'
  have hK'_rec : K' = Matrix.blockReconstruct eRow eCol U V K₁₁ K₁₂ K₂₁ K₂₂ :=
    (Matrix.blockReconstruct_blocks hU_orth hV_orth K').symm
  have hK'_tr :
      (K'ᵀ * K').trace =
        (K₁₁ᵀ * K₁₁).trace + (K₁₂ᵀ * K₁₂).trace + (K₂₁ᵀ * K₂₁).trace + (K₂₂ᵀ * K₂₂).trace := by
    conv_lhs => rw [hK'_rec]
    exact trace_blockReconstruct_eq_trace_diag eRow eCol hU_tu hV_tv K₁₁ K₁₂ K₂₁ K₂₂
  have hYK_fn : ∀ (X : Matrix r r ℝ) (Y₁₂ : Matrix r m₂ ℝ)
      (Z₁ : Matrix n₂ r ℝ) (W₁ : Matrix n₂ m₂ ℝ),
      1 + Y' * Matrix.blockReconstruct eRow eCol U V X Y₁₂ Z₁ W₁ =
        U * Matrix.reindex eRow eRow
          (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) (0 : Matrix m₂ r ℝ) 1) *
          Uᵀ := by
    intro X Y₁₂ Z₁ W₁
    have h1 : (1 : Matrix ι ι ℝ) =
        U * Matrix.reindex eRow eRow (Matrix.fromBlocks (1 : Matrix r r ℝ) 0 0
          (1 : Matrix m₂ m₂ ℝ)) * Uᵀ := by
      have hid : Matrix.reindex eRow eRow (Matrix.fromBlocks (1 : Matrix r r ℝ) 0 0
          (1 : Matrix m₂ m₂ ℝ)) = 1 := by
        rw [Matrix.fromBlocks_one]
        ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [hid, Matrix.mul_one, hU_ut]
    have h2 : Y' * Matrix.blockReconstruct eRow eCol U V X Y₁₂ Z₁ W₁ =
        U * Matrix.reindex eRow eRow
          (Matrix.fromBlocks (diagonal d * X) (diagonal d * Y₁₂) 0 0) * Uᵀ := by
      rw [Matrix.blockReconstruct_def]
      conv_lhs => lhs; rw [hsvd.eq_mul]
      calc (U * Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) * Vᵀ) *
            (V * Matrix.reindex eCol eRow (Matrix.fromBlocks X Y₁₂ Z₁ W₁) * Uᵀ)
          = U * (Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) *
              ((Vᵀ * V) * Matrix.reindex eCol eRow (Matrix.fromBlocks X Y₁₂ Z₁ W₁))) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.reindex eRow eCol (Matrix.fromBlocks (diagonal d) 0 0 0) *
              Matrix.reindex eCol eRow (Matrix.fromBlocks X Y₁₂ Z₁ W₁)) * Uᵀ := by
            rw [hV_tv, Matrix.one_mul]
        _ = U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks (diagonal d) 0 0 0 * Matrix.fromBlocks X Y₁₂ Z₁ W₁) * Uᵀ := by
            rw [reindex_mul_reindex_local]
        _ = U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks (diagonal d * X) (diagonal d * Y₁₂) 0 0) * Uᵀ := by
            rw [Matrix.fromBlocks_multiply]
            simp only [Matrix.zero_mul, add_zero]
    rw [h1, h2]
    have hre_add : ∀ A B : Matrix (r ⊕ m₂) (r ⊕ m₂) ℝ,
        Matrix.reindex eRow eRow A + Matrix.reindex eRow eRow B =
          Matrix.reindex eRow eRow (A + B) := fun A B ↦ by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    calc U * Matrix.reindex eRow eRow (Matrix.fromBlocks 1 0 0 1) * Uᵀ +
          U * Matrix.reindex eRow eRow
            (Matrix.fromBlocks (diagonal d * X) (diagonal d * Y₁₂) 0 0) * Uᵀ
        = U * (Matrix.reindex eRow eRow (Matrix.fromBlocks 1 0 0 1) +
            Matrix.reindex eRow eRow
              (Matrix.fromBlocks (diagonal d * X) (diagonal d * Y₁₂) 0 0)) * Uᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.reindex eRow eRow
            (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1) * Uᵀ := by
          rw [hre_add, Matrix.fromBlocks_add, add_zero, zero_add, add_zero]
  have hYKt_fn : ∀ (X : Matrix r r ℝ) (Y₁₂ : Matrix r m₂ ℝ)
      (Z₁ : Matrix n₂ r ℝ) (W₁ : Matrix n₂ m₂ ℝ),
      (1 + Y' * Matrix.blockReconstruct eRow eCol U V X Y₁₂ Z₁ W₁) *
        (1 + Y' * Matrix.blockReconstruct eRow eCol U V X Y₁₂ Z₁ W₁)ᵀ =
        U * Matrix.reindex eRow eRow
          (Matrix.fromBlocks
            ((1 + diagonal d * X) * (1 + diagonal d * X)ᵀ +
              (diagonal d * Y₁₂) * (diagonal d * Y₁₂)ᵀ)
            (diagonal d * Y₁₂)
            (diagonal d * Y₁₂)ᵀ
            (1 : Matrix m₂ m₂ ℝ)) * Uᵀ := by
    intro X Y₁₂ Z₁ W₁
    rw [hYK_fn X Y₁₂ Z₁ W₁]
    have ht : (U * Matrix.reindex eRow eRow
        (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1) * Uᵀ)ᵀ =
        U * (Matrix.reindex eRow eRow
          (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1))ᵀ * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [ht]
    calc (U * Matrix.reindex eRow eRow
          (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1) * Uᵀ) *
          (U * (Matrix.reindex eRow eRow
            (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1))ᵀ * Uᵀ)
        = U * (Matrix.reindex eRow eRow
            (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1) *
            ((Uᵀ * U) * (Matrix.reindex eRow eRow
              (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1))ᵀ)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.reindex eRow eRow
            (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1) *
            (Matrix.reindex eRow eRow
              (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1))ᵀ) * Uᵀ := by
          rw [hU_tu, Matrix.one_mul]
      _ = U * Matrix.reindex eRow eRow
            (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1 *
              (Matrix.fromBlocks (1 + diagonal d * X) (diagonal d * Y₁₂) 0 1)ᵀ) * Uᵀ := by
          rw [transpose_reindex_fromBlocks_local, ← Matrix.fromBlocks_transpose,
            reindex_mul_reindex_local]
      _ = _ := by
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
            Matrix.transpose_zero, Matrix.transpose_one, zero_add]
  by_cases hQ₁₁_zero : Q₁₁ = 0
  · refine ⟨K', ?_, ?_⟩
    · have hYQY0 : Y' * Q' * Y'ᵀ = 0 := by
        rw [hYQY, hQ₁₁_zero, Matrix.mul_zero, Matrix.zero_mul]
        have hz : Matrix.reindex eRow eRow (Matrix.fromBlocks (0 : Matrix r r ℝ)
            (0 : Matrix r m₂ ℝ) (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ)) = 0 := by
          ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hz, Matrix.mul_zero, Matrix.zero_mul]
      rw [hYQY0, add_zero]
    · linarith
  · obtain ⟨K₂, hK₂_cov, hK₂_tr⟩ :=
      fullRank_procrustes_strict_drop hsvd.pos K₁₁ hQ₁₁_psd hQ₁₁_zero
    let Ktilde : Matrix κ ι ℝ := Matrix.blockReconstruct eRow eCol U V K₂ K₁₂ 0 0
    refine ⟨Ktilde, ?_, ?_⟩
    · have h1 := hYKt_fn K₂ K₁₂ 0 0
      have h2 := hYKt_fn K₁₁ K₁₂ K₂₁ K₂₂
      rw [← hK'_rec] at h2
      rw [h1, h2, hYQY]
      have hre_add : ∀ A B : Matrix (r ⊕ m₂) (r ⊕ m₂) ℝ,
          Matrix.reindex eRow eRow A + Matrix.reindex eRow eRow B =
            Matrix.reindex eRow eRow (A + B) := fun A B ↦ by
        ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      calc U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks
                ((1 + diagonal d * K₂) * (1 + diagonal d * K₂)ᵀ +
                  (diagonal d * K₁₂) * (diagonal d * K₁₂)ᵀ)
                (diagonal d * K₁₂) (diagonal d * K₁₂)ᵀ (1 : Matrix m₂ m₂ ℝ)) * Uᵀ
          = U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks
                ((1 + diagonal d * K₁₁) * (1 + diagonal d * K₁₁)ᵀ +
                  (diagonal d * K₁₂) * (diagonal d * K₁₂)ᵀ)
                (diagonal d * K₁₂) (diagonal d * K₁₂)ᵀ (1 : Matrix m₂ m₂ ℝ) +
                Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) (0 : Matrix r m₂ ℝ)
                  (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ)) * Uᵀ := by
              rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero, hK₂_cov]
              congr 4
              exact (add_right_comm ((1 + diagonal d * K₁₁) * (1 + diagonal d * K₁₁)ᵀ)
                (diagonal d * K₁₂ * (diagonal d * K₁₂)ᵀ) (diagonal d * Q₁₁ * (diagonal d)ᵀ)).symm
        _ = U * (Matrix.reindex eRow eRow
                (Matrix.fromBlocks
                  ((1 + diagonal d * K₁₁) * (1 + diagonal d * K₁₁)ᵀ +
                    (diagonal d * K₁₂) * (diagonal d * K₁₂)ᵀ)
                  (diagonal d * K₁₂) (diagonal d * K₁₂)ᵀ (1 : Matrix m₂ m₂ ℝ)) +
                Matrix.reindex eRow eRow
                  (Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) (0 : Matrix r m₂ ℝ)
                    (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ))) * Uᵀ := by
              rw [← hre_add]
        _ = U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks
                ((1 + diagonal d * K₁₁) * (1 + diagonal d * K₁₁)ᵀ +
                  (diagonal d * K₁₂) * (diagonal d * K₁₂)ᵀ)
                (diagonal d * K₁₂) (diagonal d * K₁₂)ᵀ (1 : Matrix m₂ m₂ ℝ)) * Uᵀ +
            U * Matrix.reindex eRow eRow
              (Matrix.fromBlocks (diagonal d * Q₁₁ * (diagonal d)ᵀ) (0 : Matrix r m₂ ℝ)
                (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ m₂ ℝ)) * Uᵀ := by
              simp only [Matrix.mul_add, Matrix.add_mul]
    · have hKt_tr :
          (Ktildeᵀ * Ktilde).trace = (K₂ᵀ * K₂).trace + (K₁₂ᵀ * K₁₂).trace := by
        have h := trace_blockReconstruct_eq_trace_diag eRow eCol hU_tu hV_tv K₂ K₁₂
          (0 : Matrix n₂ r ℝ) (0 : Matrix n₂ m₂ ℝ)
        simpa only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] using h
      have hQ₂₂_psd : Q₂₂.PosSemidef := by
        simpa only [Matrix.toBlocks_fromBlocks₂₂] using hQ_blk_psd.toBlocks₂₂
      have hK₂₁_nonneg : 0 ≤ (K₂₁ᵀ * K₂₁).trace := by
        have hpsd : (K₂₁ᵀ * K₂₁).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self K₂₁
        exact hpsd.trace_nonneg
      have hK₂₂_nonneg : 0 ≤ (K₂₂ᵀ * K₂₂).trace := by
        have hpsd : (K₂₂ᵀ * K₂₂).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self K₂₂
        exact hpsd.trace_nonneg
      have hQ₂₂_nonneg : 0 ≤ Q₂₂.trace := hQ₂₂_psd.trace_nonneg
      linarith

/-- Slater-free single-step theorem (Eqs. (30)–(31)):
if `Σ ≻ 0`, `R ≻ 0`, and `(M, P)` minimizes `tr(R M)` over `SingleStepFeasible S Z Y`, then
`M - P Σ⁻¹ Pᵀ = 0` (i.e., the excess randomization vanishes identically). -/
theorem singleStep_zero_excess_of_min {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {S Z : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {Y : Matrix ι κ ℝ}
    (hS : S.PosDef) (hR : R.PosDef)
    (x : SingleStepFeasible S Z Y)
    (hmin : ∀ y : SingleStepFeasible S Z Y, (R * x.M).trace ≤ (R * y.M).trace) :
    x.M - x.P * S⁻¹ * x.Pᵀ = 0 := by
  classical
  let S_half : Matrix ι ι ℝ := CFC.sqrt S
  let R_half : Matrix κ κ ℝ := CFC.sqrt R
  have hS_half_pd : S_half.PosDef := by
    dsimp only [S_half]; rw [CFC.sqrt_eq_rpow]; exact hS.rpow_posDef (1 / 2 : ℝ)
  have hR_half_pd : R_half.PosDef := by
    dsimp only [R_half]; rw [CFC.sqrt_eq_rpow]; exact hR.rpow_posDef (1 / 2 : ℝ)
  have hS_half_symm : S_halfᵀ = S_half := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_half_pd.isHermitian.eq
  have hR_half_symm : R_halfᵀ = R_half := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_half_pd.isHermitian.eq
  have hS_half_inv_symm : S_half⁻¹ᵀ = S_half⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_half_pd.inv.isHermitian.eq
  have hR_half_inv_symm : R_half⁻¹ᵀ = R_half⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_half_pd.inv.isHermitian.eq
  have hS_half_u : IsUnit S_half.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_half_pd.isUnit
  have hR_half_u : IsUnit R_half.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_half_pd.isUnit
  have hS_half_sq : S_half * S_half = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_half_sq : R_half * R_half = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hS_half_inv_sq : S_half⁻¹ * S_half⁻¹ = S⁻¹ := by
    calc S_half⁻¹ * S_half⁻¹ = (S_half * S_half)⁻¹ := (Matrix.mul_inv_rev S_half S_half).symm
      _ = S⁻¹ := by rw [hS_half_sq]
  have hS_hm : S_half * S_half⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_half_u
  have hS_mh : S_half⁻¹ * S_half = 1 := Matrix.nonsing_inv_mul _ hS_half_u
  have hR_hm : R_half * R_half⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR_half_u
  have hR_mh : R_half⁻¹ * R_half = 1 := Matrix.nonsing_inv_mul _ hR_half_u
  by_contra hM_ne
  let ℳ : Matrix κ κ ℝ := x.M - x.P * S⁻¹ * x.Pᵀ
  have hℳ_psd : ℳ.PosSemidef := by
    have h1 := (exists_posSemidef_sub_quad_iff_fromBlocks x.M hS x.P).mpr x.lmi
    rcases h1 with ⟨Q, hQ, hQ_eq⟩
    have hQm : ℳ = Q := by dsimp only [ℳ]; rw [hQ_eq]; abel
    exact hQm ▸ hQ
  let Y' : Matrix ι κ ℝ := S_half⁻¹ * Y * R_half⁻¹
  let K' : Matrix κ ι ℝ := R_half * x.P * S_half⁻¹
  let Q' : Matrix κ κ ℝ := R_half * ℳ * R_half
  have hQ'_psd : Q'.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hR_half_symm] using
      hℳ_psd.mul_mul_conjTranspose_same R_half
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    apply hM_ne
    calc ℳ = (R_half⁻¹ * R_half) * ℳ * (R_half * R_half⁻¹) := by
          rw [hR_mh, hR_hm, Matrix.one_mul, Matrix.mul_one]
      _ = R_half⁻¹ * Q' * R_half⁻¹ := by dsimp only [Q']; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨Ktilde, hcov_eq, hcost_lt⟩ := normalized_exists_deterministic_lt Y' K' hQ'_psd hQ'_ne
  let Ptilde : Matrix κ ι ℝ := R_half⁻¹ * Ktilde * S_half
  let Mtilde : Matrix κ κ ℝ := Ptilde * S⁻¹ * Ptildeᵀ
  have hPtilde_mul : Mtilde = R_half⁻¹ * (Ktilde * Ktildeᵀ) * R_half⁻¹ := by
    dsimp only [Mtilde, Ptilde]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_half_symm, hR_half_inv_symm,
      ← hS_half_inv_sq]
    calc (R_half⁻¹ * Ktilde * S_half) * (S_half⁻¹ * S_half⁻¹) * (S_half * (Ktildeᵀ * R_half⁻¹))
        = R_half⁻¹ * Ktilde * ((S_half * S_half⁻¹) * (S_half⁻¹ * S_half)) *
            (Ktildeᵀ * R_half⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R_half⁻¹ * (Ktilde * Ktildeᵀ) * R_half⁻¹ := by
          rw [hS_hm, hS_mh, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hx_M_eq : x.M = R_half⁻¹ * (K' * K'ᵀ + Q') * R_half⁻¹ := by
    have hK'K' : R_half⁻¹ * (K' * K'ᵀ) * R_half⁻¹ = x.P * S⁻¹ * x.Pᵀ := by
      dsimp only [K']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_half_inv_symm, hR_half_symm]
      calc R_half⁻¹ * (R_half * x.P * S_half⁻¹ * (S_half⁻¹ * (x.Pᵀ * R_half))) * R_half⁻¹
          = (R_half⁻¹ * R_half) * x.P * (S_half⁻¹ * S_half⁻¹) * x.Pᵀ * (R_half * R_half⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = x.P * S⁻¹ * x.Pᵀ := by
            rw [hR_mh, hR_hm, hS_half_inv_sq, Matrix.one_mul, Matrix.mul_one]
    have hQ'un : R_half⁻¹ * Q' * R_half⁻¹ = ℳ := by
      calc R_half⁻¹ * (R_half * ℳ * R_half) * R_half⁻¹
          = (R_half⁻¹ * R_half) * ℳ * (R_half * R_half⁻¹) := by simp only [Matrix.mul_assoc]
        _ = ℳ := by rw [hR_mh, hR_hm, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, hK'K', hQ'un]
    dsimp only [ℳ]; abel
  have hZ_tilde : Z = S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ := by
    have hZ_norm : S_half⁻¹ * Z * S_half⁻¹ = (1 + Y' * K') * (1 + Y' * K')ᵀ + Y' * Q' * Y'ᵀ := by
      have h1 : S_half⁻¹ * S * S_half⁻¹ = 1 := by
        rw [← hS_half_sq]
        calc S_half⁻¹ * (S_half * S_half) * S_half⁻¹
            = (S_half⁻¹ * S_half) * (S_half * S_half⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hS_mh, hS_hm, Matrix.one_mul]
      have h2 : S_half⁻¹ * (Y * x.P) * S_half⁻¹ = Y' * K' := by
        dsimp only [Y', K']
        calc S_half⁻¹ * (Y * x.P) * S_half⁻¹
            = S_half⁻¹ * Y * (R_half⁻¹ * R_half) * x.P * S_half⁻¹ := by
              rw [hR_mh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (S_half⁻¹ * Y * R_half⁻¹) * (R_half * x.P * S_half⁻¹) := by
              simp only [Matrix.mul_assoc]
      have h3 : S_half⁻¹ * (x.Pᵀ * Yᵀ) * S_half⁻¹ = (Y' * K')ᵀ := by
        calc S_half⁻¹ * (x.Pᵀ * Yᵀ) * S_half⁻¹
            = S_half⁻¹ᵀ * (x.Pᵀ * Yᵀ) * S_half⁻¹ᵀ := by rw [hS_half_inv_symm]
          _ = (S_half⁻¹ * (Y * x.P) * S_half⁻¹)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = (Y' * K')ᵀ := by rw [h2]
      have h4 : S_half⁻¹ * (Y * x.M * Yᵀ) * S_half⁻¹ = Y' * K' * K'ᵀ * Y'ᵀ + Y' * Q' * Y'ᵀ := by
        rw [hx_M_eq]
        have hY_R : S_half⁻¹ * Y * R_half⁻¹ = Y' := rfl
        have hRYt : R_half⁻¹ * Yᵀ * S_half⁻¹ = Y'ᵀ := by
          dsimp only [Y']
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_half_inv_symm, hS_half_inv_symm]
          simp only [Matrix.mul_assoc]
        calc S_half⁻¹ * (Y * (R_half⁻¹ * (K' * K'ᵀ + Q') * R_half⁻¹) * Yᵀ) * S_half⁻¹
            = (S_half⁻¹ * Y * R_half⁻¹) * (K' * K'ᵀ + Q') * (R_half⁻¹ * Yᵀ * S_half⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = Y' * (K' * K'ᵀ + Q') * Y'ᵀ := by rw [hY_R, hRYt]
          _ = Y' * K' * K'ᵀ * Y'ᵀ + Y' * Q' * Y'ᵀ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [x.eq_Z]
      calc S_half⁻¹ * (S + x.Pᵀ * Yᵀ + Y * x.P + Y * x.M * Yᵀ) * S_half⁻¹
          = S_half⁻¹ * S * S_half⁻¹ + S_half⁻¹ * (x.Pᵀ * Yᵀ) * S_half⁻¹ +
              S_half⁻¹ * (Y * x.P) * S_half⁻¹ + S_half⁻¹ * (Y * x.M * Yᵀ) * S_half⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = 1 + (Y' * K')ᵀ + Y' * K' + (Y' * K' * K'ᵀ * Y'ᵀ + Y' * Q' * Y'ᵀ) := by
            rw [h1, h2, h3, h4]
        _ = (1 + Y' * K') * (1 + Y' * K')ᵀ + Y' * Q' * Y'ᵀ := by
            simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
              Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
    have hZ_norm' : S_half⁻¹ * (S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ) * S_half⁻¹ =
        (1 + Y' * Ktilde) * (1 + Y' * Ktilde)ᵀ := by
      have h1 : S_half⁻¹ * S * S_half⁻¹ = 1 := by
        rw [← hS_half_sq]
        calc S_half⁻¹ * (S_half * S_half) * S_half⁻¹
            = (S_half⁻¹ * S_half) * (S_half * S_half⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hS_mh, hS_hm, Matrix.one_mul]
      have h2 : S_half⁻¹ * (Y * Ptilde) * S_half⁻¹ = Y' * Ktilde := by
        dsimp only [Y', Ptilde]
        calc S_half⁻¹ * (Y * (R_half⁻¹ * Ktilde * S_half)) * S_half⁻¹
            = (S_half⁻¹ * Y * R_half⁻¹) * Ktilde * (S_half * S_half⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = (S_half⁻¹ * Y * R_half⁻¹) * Ktilde := by rw [hS_hm, Matrix.mul_one]
      have h3 : S_half⁻¹ * (Ptildeᵀ * Yᵀ) * S_half⁻¹ = (Y' * Ktilde)ᵀ := by
        have h : (Y' * Ktilde)ᵀ = S_half⁻¹ * (Ptildeᵀ * Yᵀ) * S_half⁻¹ := by
          calc (Y' * Ktilde)ᵀ = (S_half⁻¹ * (Y * Ptilde) * S_half⁻¹)ᵀ := by rw [h2]
            _ = S_half⁻¹ᵀ * (Ptildeᵀ * Yᵀ * S_half⁻¹ᵀ) := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
            _ = S_half⁻¹ * (Ptildeᵀ * Yᵀ) * S_half⁻¹ := by
                rw [hS_half_inv_symm]; simp only [Matrix.mul_assoc]
        exact h.symm
      have h4 : S_half⁻¹ * (Y * Mtilde * Yᵀ) * S_half⁻¹ = Y' * Ktilde * Ktildeᵀ * Y'ᵀ := by
        rw [hPtilde_mul]
        have hY_R : S_half⁻¹ * Y * R_half⁻¹ = Y' := rfl
        have hRYt : R_half⁻¹ * Yᵀ * S_half⁻¹ = Y'ᵀ := by
          dsimp only [Y']
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_half_inv_symm, hS_half_inv_symm]
          simp only [Matrix.mul_assoc]
        calc S_half⁻¹ * (Y * (R_half⁻¹ * (Ktilde * Ktildeᵀ) * R_half⁻¹) * Yᵀ) * S_half⁻¹
            = (S_half⁻¹ * Y * R_half⁻¹) * (Ktilde * Ktildeᵀ) * (R_half⁻¹ * Yᵀ * S_half⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = Y' * Ktilde * Ktildeᵀ * Y'ᵀ := by rw [hY_R, hRYt]; simp only [Matrix.mul_assoc]
      calc S_half⁻¹ * (S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ) * S_half⁻¹
          = S_half⁻¹ * S * S_half⁻¹ + S_half⁻¹ * (Ptildeᵀ * Yᵀ) * S_half⁻¹ +
              S_half⁻¹ * (Y * Ptilde) * S_half⁻¹ + S_half⁻¹ * (Y * Mtilde * Yᵀ) * S_half⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = 1 + (Y' * Ktilde)ᵀ + Y' * Ktilde + Y' * Ktilde * Ktildeᵀ * Y'ᵀ := by
            rw [h1, h2, h3, h4]
        _ = (1 + Y' * Ktilde) * (1 + Y' * Ktilde)ᵀ := by
            simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
              Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
    have hconj :
        S_half⁻¹ * Z * S_half⁻¹ =
          S_half⁻¹ * (S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ) * S_half⁻¹ := by
      rw [hZ_norm, hZ_norm', hcov_eq]
    calc Z = (S_half * S_half⁻¹) * Z * (S_half⁻¹ * S_half) := by
          rw [hS_hm, hS_mh, Matrix.one_mul, Matrix.mul_one]
      _ = S_half * (S_half⁻¹ * Z * S_half⁻¹) * S_half := by simp only [Matrix.mul_assoc]
      _ = S_half * (S_half⁻¹ * (S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ) * S_half⁻¹) *
            S_half := by rw [hconj]
      _ = (S_half * S_half⁻¹) * (S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ) *
            (S_half⁻¹ * S_half) := by simp only [Matrix.mul_assoc]
      _ = S + Ptildeᵀ * Yᵀ + Y * Ptilde + Y * Mtilde * Yᵀ := by
          rw [hS_hm, hS_mh, Matrix.one_mul, Matrix.mul_one]
  have hlmi_tilde : (Matrix.fromBlocks Mtilde Ptilde Ptildeᵀ S).PosSemidef := by
    rw [← exists_posSemidef_sub_quad_iff_fromBlocks Mtilde hS Ptilde]
    exact ⟨0, Matrix.PosSemidef.zero, by simp [Mtilde]⟩
  let y : SingleStepFeasible S Z Y := ⟨Mtilde, Ptilde, hZ_tilde, hlmi_tilde⟩
  have hcost_x : (R * x.M).trace = (K'ᵀ * K').trace + Q'.trace := by
    rw [hx_M_eq, ← hR_half_sq]
    calc (R_half * R_half * (R_half⁻¹ * (K' * K'ᵀ + Q') * R_half⁻¹)).trace
        = (R_half * ((R_half * R_half⁻¹) * (K' * K'ᵀ + Q')) * R_half⁻¹).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R_half * (K' * K'ᵀ + Q') * R_half⁻¹).trace := by rw [hR_hm, Matrix.one_mul]
      _ = ((R_half⁻¹ * R_half) * (K' * K'ᵀ + Q')).trace := Matrix.trace_mul_cycle _ _ _
      _ = (K' * K'ᵀ + Q').trace := by rw [hR_mh, Matrix.one_mul]
      _ = (K'ᵀ * K').trace + Q'.trace := by rw [Matrix.trace_add, Matrix.trace_mul_comm]
  have hcost_y : (R * y.M).trace = (Ktildeᵀ * Ktilde).trace := by
    dsimp only [y]
    rw [hPtilde_mul, ← hR_half_sq]
    calc (R_half * R_half * (R_half⁻¹ * (Ktilde * Ktildeᵀ) * R_half⁻¹)).trace
        = (R_half * ((R_half * R_half⁻¹) * (Ktilde * Ktildeᵀ)) * R_half⁻¹).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R_half * (Ktilde * Ktildeᵀ) * R_half⁻¹).trace := by rw [hR_hm, Matrix.one_mul]
      _ = ((R_half⁻¹ * R_half) * (Ktilde * Ktildeᵀ)).trace := Matrix.trace_mul_cycle _ _ _
      _ = (Ktilde * Ktildeᵀ).trace := by rw [hR_mh, Matrix.one_mul]
      _ = (Ktildeᵀ * Ktilde).trace := Matrix.trace_mul_comm _ _
  have hmin_y := hmin y
  linarith

end DeterministicReduction

section Theorem3

variable {N : ℕ} {ι κ : Type*}

/-- Sufficient condition ensuring positive definiteness of every induced state covariance
`randStateCov P K Q k` along any randomized policy `π ∈ Π₂`: whenever `Σ₀ ≻ 0` and `W_k ≻ 0`
(or `Σ₀ ≻ 0`, `A_k` invertible, and `Q_k = 0`), every `Σ_k ≻ 0`. Here `Σ₀ ≻ 0` and `W_k ≻ 0`
yield `Σ_k ≻ 0` unconditionally for all `(K, Q)`. -/
theorem randStateCov_posDef_of_posDef [Fintype ι] [Fintype κ]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosDef)
    (hW : ∀ k : Fin N, (P.W k).PosDef)
    (K : Fin N → Matrix κ ι ℝ) {Q : Fin N → Matrix κ κ ℝ}
    (hQ : ∀ k, (Q k).PosSemidef) (k : Fin (N + 1)) :
    (randStateCov P K Q k).PosDef := by
  classical
  induction k using Fin.induction with
  | zero => simpa only [randStateCov_zero] using hS₀
  | succ k ih =>
    rw [randStateCov_succ]
    have h1 : ((P.A k + P.B k * K k) * randStateCov P K Q k.castSucc *
        (P.A k + P.B k * K k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.posSemidef.mul_mul_conjTranspose_same (P.A k + P.B k * K k)
    have h2 : (P.B k * Q k * (P.B k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hQ k).mul_mul_conjTranspose_same (P.B k)
    exact (hW k).add_posSemidef (h1.add h2) |> fun h ↦ by
      simpa only [add_comm (P.W k)] using h

/-- **Theorem 3** (`main.tex` lines 558–561), NLP form:
suppose every state transition matrix `A_k` is non-singular (`IsUnit (P.A k)`), `R_k ≻ 0`,
and `π' ∈ Π₂` minimizes `J_NLP` with non-singular induced state covariances `Σ_k' ≻ 0`
(Assumption 1, `main.tex` line 641). Then `π'.Q k = 0` for all `k ∈ {0, ..., N - 1}`. -/
theorem nlp_minimizer_Q_eq_zero [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (π' : RandomizedPolicy N ι κ)
    (hmin : ∀ π : RandomizedPolicy N ι κ, nlpObjective P π' ≤ nlpObjective P π)
    (hS_pos : ∀ k : Fin N, (randStateCov P π'.K π'.Q k.castSucc).PosDef) :
    ∀ k : Fin N, π'.Q k = 0 := by
  intro ℓ
  let S := randStateCov P π'.K π'.Q ℓ.castSucc
  have hS_pd : S.PosDef := hS_pos ℓ
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.isHermitian.eq
  let A := P.A ℓ
  let B := P.B ℓ
  let Ainv := A⁻¹
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (hA ℓ)
  have hAAinv : A * Ainv = 1 := Matrix.mul_nonsing_inv _ hAu
  have hAinvA : Ainv * A = 1 := Matrix.nonsing_inv_mul _ hAu
  have hAt_AinvT : Aᵀ * Ainvᵀ = 1 := by
    calc Aᵀ * Ainvᵀ = (Ainv * A)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hAinvA, Matrix.transpose_one]
  have hAinvT_At : Ainvᵀ * Aᵀ = 1 := by
    calc Ainvᵀ * Aᵀ = (A * Ainv)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hAAinv, Matrix.transpose_one]
  let Y : Matrix ι κ ℝ := Ainv * B
  let Z : Matrix ι ι ℝ := Ainv * (randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ) * Ainvᵀ
  let P₀ : Matrix κ ι ℝ := π'.K ℓ * S
  let M₀ : Matrix κ κ ℝ := P₀ * S⁻¹ * P₀ᵀ + π'.Q ℓ
  have hS_u : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_u
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS_u
  have hM₀_eq : M₀ = randControlCov P π'.K π'.Q ℓ := by
    dsimp only [M₀, P₀]
    rw [randControlCov_def, Matrix.transpose_mul, hS_symm]
    calc π'.K ℓ * S * S⁻¹ * (S * (π'.K ℓ)ᵀ) + π'.Q ℓ
        = π'.K ℓ * (S * S⁻¹) * (S * (π'.K ℓ)ᵀ) + π'.Q ℓ := by simp only [Matrix.mul_assoc]
      _ = π'.K ℓ * S * (π'.K ℓ)ᵀ + π'.Q ℓ := by
          rw [hSSinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have heq_Z : Z = S + P₀ᵀ * Yᵀ + Y * P₀ + Y * M₀ * Yᵀ := by
    have hsucc : randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ =
        A * S * Aᵀ + A * P₀ᵀ * Bᵀ + B * P₀ * Aᵀ + B * M₀ * Bᵀ := by
      rw [randStateCov_succ, hM₀_eq, randControlCov_def]
      have hexp : (A + B * π'.K ℓ) * S * (A + B * π'.K ℓ)ᵀ =
          A * S * Aᵀ + A * (S * (π'.K ℓ)ᵀ) * Bᵀ + B * (π'.K ℓ * S) * Aᵀ +
            B * (π'.K ℓ * S * (π'.K ℓ)ᵀ) * Bᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc]
        abel
      have hP₀T : P₀ᵀ = S * (π'.K ℓ)ᵀ := by
        dsimp only [P₀]; rw [Matrix.transpose_mul, hS_symm]
      rw [hexp, ← hP₀T]
      dsimp only [A, B, P₀]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    dsimp only [Z, Y]
    rw [hsucc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
    have ht1 : Ainv * (A * S * Aᵀ) * Ainvᵀ = S := by
      calc Ainv * (A * S * Aᵀ) * Ainvᵀ
          = (Ainv * A) * S * (Aᵀ * Ainvᵀ) := by simp only [Matrix.mul_assoc]
        _ = S := by rw [hAinvA, hAt_AinvT, Matrix.one_mul, Matrix.mul_one]
    have ht2 : Ainv * (A * P₀ᵀ * Bᵀ) * Ainvᵀ = P₀ᵀ * (Bᵀ * Ainvᵀ) := by
      calc Ainv * (A * P₀ᵀ * Bᵀ) * Ainvᵀ
          = (Ainv * A) * P₀ᵀ * (Bᵀ * Ainvᵀ) := by simp only [Matrix.mul_assoc]
        _ = P₀ᵀ * (Bᵀ * Ainvᵀ) := by rw [hAinvA, Matrix.one_mul]
    have ht3 : Ainv * (B * P₀ * Aᵀ) * Ainvᵀ = Ainv * B * P₀ := by
      calc Ainv * (B * P₀ * Aᵀ) * Ainvᵀ
          = Ainv * B * P₀ * (Aᵀ * Ainvᵀ) := by simp only [Matrix.mul_assoc]
        _ = Ainv * B * P₀ := by rw [hAt_AinvT, Matrix.mul_one]
    have ht4 : Ainv * (B * M₀ * Bᵀ) * Ainvᵀ = Ainv * B * M₀ * (Bᵀ * Ainvᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2, ht3, ht4]
  have hlmi₀ : (Matrix.fromBlocks M₀ P₀ P₀ᵀ S).PosSemidef := by
    rw [← exists_posSemidef_sub_quad_iff_fromBlocks M₀ hS_pd P₀]
    exact ⟨π'.Q ℓ, π'.posSemidef_Q ℓ, rfl⟩
  let x₀ : SingleStepFeasible S Z Y := ⟨M₀, P₀, heq_Z, hlmi₀⟩
  have hmin_step : ∀ y : SingleStepFeasible S Z Y, (P.R ℓ * x₀.M).trace ≤ (P.R ℓ * y.M).trace := by
    intro y
    let Ktilde := y.P * S⁻¹
    let Qtilde := y.M - y.P * S⁻¹ * y.Pᵀ
    have hQtilde_psd : Qtilde.PosSemidef := by
      obtain ⟨Q, hQ, hQ_eq⟩ := (exists_posSemidef_sub_quad_iff_fromBlocks y.M hS_pd y.P).mpr y.lmi
      have hQt : Qtilde = Q := by dsimp only [Qtilde]; rw [hQ_eq]; exact add_sub_cancel_left _ _
      exact hQt ▸ hQ
    have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.inv.isHermitian.eq
    have hMy : y.M = Ktilde * S * Ktildeᵀ + Qtilde := by
      dsimp only [Ktilde, Qtilde]
      rw [Matrix.transpose_mul, hSinv_symm]
      calc y.M = y.P * ((S⁻¹ * S) * S⁻¹) * y.Pᵀ + (y.M - y.P * S⁻¹ * y.Pᵀ) := by
            rw [hSinvS, Matrix.one_mul]; abel
        _ = y.P * S⁻¹ * S * (S⁻¹ * y.Pᵀ) + (y.M - y.P * S⁻¹ * y.Pᵀ) := by
            simp only [Matrix.mul_assoc]
    have hstep_cov :
        (A + B * Ktilde) * S * (A + B * Ktilde)ᵀ + B * Qtilde * Bᵀ + P.W ℓ =
        (A + B * π'.K ℓ) * S * (A + B * π'.K ℓ)ᵀ + B * π'.Q ℓ * Bᵀ + P.W ℓ := by
      have hPyT : y.Pᵀ = S * Ktildeᵀ := by
        dsimp only [Ktilde]
        rw [Matrix.transpose_mul, hSinv_symm]
        calc y.Pᵀ = (S * S⁻¹) * y.Pᵀ := by rw [hSSinv, Matrix.one_mul]
          _ = S * (S⁻¹ * y.Pᵀ) := by rw [Matrix.mul_assoc]
      have hPy : y.P = Ktilde * S := by
        dsimp only [Ktilde]; rw [Matrix.mul_assoc, hSinvS, Matrix.mul_one]
      have hLHS_Z : A * Z * Aᵀ =
          (A + B * Ktilde) * S * (A + B * Ktilde)ᵀ + B * Qtilde * Bᵀ := by
        have hLHS_exp : A * Z * Aᵀ =
            A * (S * Aᵀ) + A * (S * (Ktildeᵀ * Bᵀ)) + B * (Ktilde * (S * Aᵀ)) +
              (B * (Ktilde * (S * (Ktildeᵀ * Bᵀ))) + B * (Qtilde * Bᵀ)) := by
          rw [y.eq_Z]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Y]
          have hu1 : A * (y.Pᵀ * (Bᵀ * Ainvᵀ)) * Aᵀ = A * (S * Ktildeᵀ) * Bᵀ := by
            calc A * (y.Pᵀ * (Bᵀ * Ainvᵀ)) * Aᵀ
                = A * y.Pᵀ * Bᵀ * (Ainvᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
              _ = A * (S * Ktildeᵀ) * Bᵀ := by rw [hAinvT_At, Matrix.mul_one, hPyT]
          have hu2 : A * (Ainv * B * y.P) * Aᵀ = B * (Ktilde * S) * Aᵀ := by
            calc A * (Ainv * B * y.P) * Aᵀ
                = (A * Ainv) * B * y.P * Aᵀ := by simp only [Matrix.mul_assoc]
              _ = B * (Ktilde * S) * Aᵀ := by rw [hAAinv, Matrix.one_mul, hPy]
          have hu3 : A * (Ainv * B * y.M * (Bᵀ * Ainvᵀ)) * Aᵀ =
              B * (Ktilde * S * Ktildeᵀ) * Bᵀ + B * Qtilde * Bᵀ := by
            calc A * (Ainv * B * y.M * (Bᵀ * Ainvᵀ)) * Aᵀ
                = (A * Ainv) * B * y.M * Bᵀ * (Ainvᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
              _ = B * (Ktilde * S * Ktildeᵀ + Qtilde) * Bᵀ := by
                  rw [hAAinv, hAinvT_At, Matrix.one_mul, Matrix.mul_one, hMy]
              _ = B * (Ktilde * S * Ktildeᵀ) * Bᵀ + B * Qtilde * Bᵀ := by
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          simp only [Matrix.mul_assoc] at hu1 hu2 hu3 ⊢
          rw [hu1, hu2, hu3]
        have hRHS_exp : (A + B * Ktilde) * S * (A + B * Ktilde)ᵀ + B * Qtilde * Bᵀ =
            A * (S * Aᵀ) + A * (S * (Ktildeᵀ * Bᵀ)) + B * (Ktilde * (S * Aᵀ)) +
              (B * (Ktilde * (S * (Ktildeᵀ * Bᵀ))) + B * (Qtilde * Bᵀ)) := by
          simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_assoc]
          abel
        exact hLHS_exp.trans hRHS_exp.symm
      have hAZ : A * Z * Aᵀ = randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ := by
        dsimp only [Z]
        calc A * (Ainv * (randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ) * Ainvᵀ) * Aᵀ
            = (A * Ainv) * (randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ) * (Ainvᵀ * Aᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ := by
              rw [hAAinv, hAinvT_At, Matrix.one_mul, Matrix.mul_one]
      have hsub := hLHS_Z.symm.trans hAZ
      have hsucc_rhs : randStateCov P π'.K π'.Q ℓ.succ =
          (A + B * π'.K ℓ) * S * (A + B * π'.K ℓ)ᵀ + B * π'.Q ℓ * Bᵀ + P.W ℓ :=
        randStateCov_succ P π'.K π'.Q ℓ
      calc (A + B * Ktilde) * S * (A + B * Ktilde)ᵀ + B * Qtilde * Bᵀ + P.W ℓ
          = (randStateCov P π'.K π'.Q ℓ.succ - P.W ℓ) + P.W ℓ := by rw [← hsub]
        _ = (A + B * π'.K ℓ) * S * (A + B * π'.K ℓ)ᵀ + B * π'.Q ℓ * Bᵀ + P.W ℓ := by
            rw [hsucc_rhs]; abel
    let πtilde : RandomizedPolicy N ι κ :=
      { v := π'.v
        K := fun k ↦ if k = ℓ then Ktilde else π'.K k
        Q := fun k ↦ if k = ℓ then Qtilde else π'.Q k
        posSemidef_Q := fun k ↦ by
          by_cases hk : k = ℓ
          · subst hk; simpa using hQtilde_psd
          · simp [hk, π'.posSemidef_Q k] }
    have hcov_all : ∀ k : Fin (N + 1),
        randStateCov P πtilde.K πtilde.Q k = randStateCov P π'.K π'.Q k := by
      intro k
      induction k using Fin.induction with
      | zero => simp [randStateCov_zero]
      | succ k ih =>
        rw [randStateCov_succ, randStateCov_succ, ih]
        by_cases hk : k = ℓ
        · subst hk; simpa [πtilde] using hstep_cov
        · simp [πtilde, hk]
    have hctrl_eq : ∀ k : Fin N, k ≠ ℓ →
        randControlCov P πtilde.K πtilde.Q k = randControlCov P π'.K π'.Q k := by
      intro k hk
      rw [randControlCov_def, randControlCov_def, hcov_all k.castSucc]
      simp [πtilde, hk]
    have hctrl_ℓ : randControlCov P πtilde.K πtilde.Q ℓ = y.M := by
      rw [randControlCov_def, hcov_all ℓ.castSucc]
      dsimp only [πtilde]; simp only [↓reduceIte]
      exact hMy.symm
    have hmin_pi := hmin πtilde
    rw [nlpObjective_def, nlpObjective_def, hcov_all (Fin.last N)] at hmin_pi
    have hsum_diff :
        (∑ k : Fin N,
          ((inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k))) +
            (P.R k * randControlCov P π'.K π'.Q k).trace)) ≤
          ∑ k : Fin N,
            ((inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k))) +
              (P.R k * randControlCov P πtilde.K πtilde.Q k).trace) := by
      have hv_eq : πtilde.v = π'.v := rfl
      rw [hv_eq] at hmin_pi
      linarith
    have hsplit_sum : ∀ f : Fin N → ℝ,
        ∑ k : Fin N, f k = f ℓ + ∑ k ∈ Finset.univ.erase ℓ, f k := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ℓ)).symm
    have h1 := hsplit_sum fun k ↦
      inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k)) +
        (P.R k * randControlCov P π'.K π'.Q k).trace
    have h2 := hsplit_sum fun k ↦
      inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k)) +
        (P.R k * randControlCov P πtilde.K πtilde.Q k).trace
    have hrest :
        ∑ k ∈ Finset.univ.erase ℓ,
          (inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k)) +
            (P.R k * randControlCov P πtilde.K πtilde.Q k).trace) =
        ∑ k ∈ Finset.univ.erase ℓ,
          (inner ℝ (π'.v k) ((P.R k).toEuclideanLin (π'.v k)) +
            (P.R k * randControlCov P π'.K π'.Q k).trace) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hctrl_eq k (Finset.ne_of_mem_erase hk)]
    rw [h1, h2, hrest] at hsum_diff
    rw [hctrl_ℓ, ← hM₀_eq] at hsum_diff
    change (P.R ℓ * x₀.M).trace ≤ (P.R ℓ * y.M).trace
    linarith
  have hexcess0 := singleStep_zero_excess_of_min hS_pd (hR ℓ) x₀ hmin_step
  have hQeq : π'.Q ℓ = x₀.M - x₀.P * S⁻¹ * x₀.Pᵀ := by
    dsimp only [x₀, M₀, P₀]; exact (add_sub_cancel_left _ _).symm
  rw [hQeq, hexcess0]

/-- **Theorem 3** (`main.tex` lines 558–561), positive-definite noise corollary:
when `Σ₀ ≻ 0` and `W_k ≻ 0` (which automatically guarantees `Σ_k' ≻ 0`), every NLP minimizer
`π' ∈ Π₂` satisfies `π'.Q k = 0` for all `k`. -/
theorem nlp_minimizer_Q_eq_zero_of_posDef_noise
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (hS₀ : P.S₀.PosDef) (hW : ∀ k : Fin N, (P.W k).PosDef)
    (π' : RandomizedPolicy N ι κ)
    (hmin : ∀ π : RandomizedPolicy N ι κ, nlpObjective P π' ≤ nlpObjective P π) :
    ∀ k : Fin N, π'.Q k = 0 :=
  nlp_minimizer_Q_eq_zero P hA hR π' hmin
    fun k ↦ randStateCov_posDef_of_posDef P hS₀ hW π'.K π'.posSemidef_Q k.castSucc

/-- **Theorem 3** (`main.tex` lines 558–561), SDP corollary:
for any SDP minimizer `x'' : SdpFeasible P` whose state covariances `x''.S k` are positive
definite (`k : Fin N`), `x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ` for every
`k`, and the induced optimal policy `x''.toRandomized.toCausalPolicy P` is deterministic
(`IsDeterministicCausal`). -/
theorem sdp_minimizer_deterministic [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k : Fin N, (P.W k).PosSemidef)
    (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam)
    (x'' : SdpFeasible P)
    (hmin : ∀ x : SdpFeasible P, sdpObjective P x'' ≤ sdpObjective P x)
    (hS_pos : ∀ k : Fin N, (x''.S k.castSucc).PosDef) :
    (∀ k : Fin N, x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ) ∧
      IsDeterministicCausal (x''.toRandomized.toCausalPolicy P) := by
  have heq := (sdp_nlp_minimizer_equivalence P hS₀ hW hSd hlam).1 x'' hmin
  have hS_rand : ∀ k : Fin N,
      (randStateCov P x''.toRandomized.K x''.toRandomized.Q k.castSucc).PosDef := fun k ↦ by
    rw [x''.randStateCov_toRandomized k.castSucc]
    exact hS_pos k
  have hQ0 : ∀ k : Fin N, x''.toRandomized.Q k = 0 :=
    nlp_minimizer_Q_eq_zero P hA hR x''.toRandomized heq.1 hS_rand
  refine ⟨fun k ↦ ?_, x''.toRandomized.isDeterministicCausal_of_Q_eq_zero P hQ0⟩
  have hQk := (heq.2.2.2.2.2 k (hS_pos k)).2
  rw [hQ0 k] at hQk
  have hsub : x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ + 0 := by
    calc x''.M k
        = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ +
            (x''.M k - x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ) := by abel
      _ = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ + 0 := by rw [← hQk]
  simpa only [add_zero] using hsub

/-- **Theorem 3** (`main.tex` lines 558–561), SDP corollary under `Σ₀ ≻ 0` and `W_k ≻ 0`:
since `Σ₀ ≻ 0` and `W_k ≻ 0` guarantee `x''.S k ≻ 0` for every SDP feasible point `x''`,
any SDP minimizer `x''` automatically yields a deterministic optimal policy. -/
theorem sdp_minimizer_deterministic_of_posDef_noise
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (hS₀ : P.S₀.PosDef) (hW : ∀ k : Fin N, (P.W k).PosDef)
    (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam)
    (x'' : SdpFeasible P)
    (hmin : ∀ x : SdpFeasible P, sdpObjective P x'' ≤ sdpObjective P x) :
    (∀ k : Fin N, x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ) ∧
      IsDeterministicCausal (x''.toRandomized.toCausalPolicy P) := by
  refine sdp_minimizer_deterministic P hA hR hS₀.posSemidef (fun k ↦ (hW k).posSemidef)
    hSd hlam x'' hmin fun k ↦ ?_
  rw [← x''.randStateCov_toRandomized k.castSucc]
  exact randStateCov_posDef_of_posDef P hS₀ hW x''.toRandomized.K
    x''.toRandomized.posSemidef_Q k.castSucc

/-- Sufficient condition connecting Assumption 1 (`NonSingularStateCov P`) directly to any
randomized policy `π ∈ Π₂`: since setting `Q_k = 0` realizes a deterministic state-history policy
`π₁ ∈ Π₁` whose state covariance is a Loewner lower bound on `randStateCov P K Q k`, Assumption 1
forces `(randStateCov P K Q k).PosDef` for every `(K, Q)`. -/
theorem randStateCov_posDef_of_nonSingularStateCov
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hAssump : NonSingularStateCov P)
    (K : Fin N → Matrix κ ι ℝ) {Q : Fin N → Matrix κ κ ℝ}
    (hQ : ∀ k, (Q k).PosSemidef) (k : Fin (N + 1)) :
    (randStateCov P K Q k).PosDef := by
  let π₁ : StateHistoryPolicy N ι κ :=
    { v := 0
      K := fun j τ ↦ if τ.1 = j.1 then K j else 0 }
  let π₀ : RandomizedPolicy N ι κ :=
    { v := 0
      K := K
      Q := 0
      posSemidef_Q := fun _ ↦ Matrix.PosSemidef.zero }
  have hseq_eq : ∀ (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (j : Fin (N + 1)),
      stateSeq P (π₁.toCausalPolicy P) ω j = stateSeq P (π₀.toCausalPolicy P) ω j := by
    intro ω j
    induction j using Fin.induction with
    | zero => rw [stateSeq_zero, stateSeq_zero]
    | succ j ih =>
      have hctrl : controlSeq P (π₁.toCausalPolicy P) ω j =
          controlSeq P (π₀.toCausalPolicy P) ω j := by
        rw [controlSeq_eq, StateHistoryPolicy.toCausalPolicy_law,
          controlSeq_eq, RandomizedPolicy.toCausalPolicy_law]
        have hsqrt0 : CFC.sqrt (π₀.Q j) = 0 := by
          change CFC.sqrt (0 : Matrix κ κ ℝ) = 0
          exact CFC.sqrt_zero
        have hzeroLin : (0 : Matrix κ κ ℝ).toEuclideanLin = 0 := map_zero _
        rw [hsqrt0, hzeroLin, LinearMap.zero_apply, add_zero]
        have hlast : stateSeq P (π₁.toCausalPolicy P) ω
            (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.2)) (Fin.last j.1)) =
            stateSeq P (π₀.toCausalPolicy P) ω j.castSucc := by
          change stateSeq P (π₁.toCausalPolicy P) ω j.castSucc = _
          exact ih
        have hlast' : stateSeq P (π₀.toCausalPolicy P) ω
            (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.2)) (Fin.last j.1)) =
            stateSeq P (π₀.toCausalPolicy P) ω j.castSucc := by
          congr 1
        have hm : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.2)) (Fin.last j.1) =
            j.castSucc := by
          ext; rfl
        have hsum : (∑ τ : Fin (j.1 + 1),
            (π₁.K j τ).toEuclideanLin
              (stateSeq P (π₁.toCausalPolicy P) ω
                (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.2)) τ) -
                stateMean P π₁.v (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.2)) τ))) =
            (π₀.K j).toEuclideanLin
              (stateSeq P (π₀.toCausalPolicy P) ω j.castSucc -
                stateMean P π₀.v j.castSucc) := by
          rw [Finset.sum_eq_single (Fin.last j.1)]
          · have hKeq : π₁.K j (Fin.last j.1) = π₀.K j := by
              dsimp only [π₁, π₀]; simp
            rw [hKeq, hlast, hm]
          · intro τ _ hτ
            have hne : τ.1 ≠ j.1 := fun heq ↦ hτ (Fin.ext (by simpa using heq))
            have hKz : π₁.K j τ = 0 := by dsimp only [π₁]; simp [hne]
            have hKzLin : (0 : Matrix κ ι ℝ).toEuclideanLin = 0 := map_zero _
            rw [hKz, hKzLin, LinearMap.zero_apply]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hsum, hlast']
      rw [stateSeq_succ, stateSeq_succ, ih, hctrl]
  have hcov0 : randStateCov P K 0 k =
      TauCeti.covMatrix
        ((noiseMeasure P).map fun ω ↦ stateSeq P (π₁.toCausalPolicy P) ω k) := by
    have hfun : (fun ω ↦ stateSeq P (π₁.toCausalPolicy P) ω k) =
        fun ω ↦ stateSeq P (π₀.toCausalPolicy P) ω k := funext fun ω ↦ hseq_eq ω k
    rw [hfun, covMatrix_stateSeq_randomized P hS₀ hW π₀ k]
  have hpd0 : (randStateCov P K 0 k).PosDef := by
    rw [nonSingularStateCov_iff] at hAssump
    rw [hcov0]
    exact hAssump π₁ k
  have hdiff : ∀ j : Fin (N + 1), (randStateCov P K Q j - randStateCov P K 0 j).PosSemidef := by
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [randStateCov_zero, randStateCov_zero, sub_self]
      exact Matrix.PosSemidef.zero
    | succ j ih =>
      rw [randStateCov_succ, randStateCov_succ]
      have h1 : ((P.A j + P.B j * K j) *
          (randStateCov P K Q j.castSucc - randStateCov P K 0 j.castSucc) *
          (P.A j + P.B j * K j)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          ih.mul_mul_conjTranspose_same (P.A j + P.B j * K j)
      have h2 : (P.B j * Q j * (P.B j)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hQ j).mul_mul_conjTranspose_same (P.B j)
      have heq : ((P.A j + P.B j * K j) * randStateCov P K Q j.castSucc *
            (P.A j + P.B j * K j)ᵀ + P.B j * Q j * (P.B j)ᵀ + P.W j) -
          ((P.A j + P.B j * K j) * randStateCov P K 0 j.castSucc *
            (P.A j + P.B j * K j)ᵀ + P.B j * (0 : Fin N → Matrix κ κ ℝ) j * (P.B j)ᵀ +
            P.W j) =
          (P.A j + P.B j * K j) *
            (randStateCov P K Q j.castSucc - randStateCov P K 0 j.castSucc) *
            (P.A j + P.B j * K j)ᵀ + P.B j * Q j * (P.B j)ᵀ := by
        simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_sub,
          Matrix.sub_mul]
        abel
      rw [heq]
      exact h1.add h2
  have hsum_eq : randStateCov P K 0 k + (randStateCov P K Q k - randStateCov P K 0 k) =
      randStateCov P K Q k := add_sub_cancel _ _
  rw [← hsum_eq]
  exact hpd0.add_posSemidef (hdiff k)

/-- **Theorem 3** (`main.tex` lines 558–561), NLP form under Assumption 1 (`NonSingularStateCov`):
whenever every `A_k` is invertible, `R_k ≻ 0`, `Σ₀ ⪰ 0`, `W_k ⪰ 0`, and Assumption 1 holds,
every NLP minimizer `π' ∈ Π₂` satisfies `π'.Q k = 0` for all `k`. -/
theorem nlp_minimizer_Q_eq_zero_of_nonSingularStateCov
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hAssump : NonSingularStateCov P)
    (π' : RandomizedPolicy N ι κ)
    (hmin : ∀ π : RandomizedPolicy N ι κ, nlpObjective P π' ≤ nlpObjective P π) :
    ∀ k : Fin N, π'.Q k = 0 :=
  nlp_minimizer_Q_eq_zero P hA hR π' hmin
    fun k ↦ randStateCov_posDef_of_nonSingularStateCov P hS₀ hW hAssump π'.K π'.posSemidef_Q
      k.castSucc

/-- **Theorem 3** (`main.tex` lines 558–561), SDP form under Assumption 1 (`NonSingularStateCov`):
whenever every `A_k` is invertible, `R_k ≻ 0`, `Σ₀ ⪰ 0`, `W_k ⪰ 0`, `Σ_d ≻ 0`, `λ ≥ 0`, and
Assumption 1 holds, every SDP minimizer `x''` yields a deterministic optimal policy. -/
theorem sdp_minimizer_deterministic_of_nonSingularStateCov
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hA : ∀ k : Fin N, IsUnit (P.A k)) (hR : ∀ k : Fin N, (P.R k).PosDef)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam)
    (hAssump : NonSingularStateCov P)
    (x'' : SdpFeasible P)
    (hmin : ∀ x : SdpFeasible P, sdpObjective P x'' ≤ sdpObjective P x) :
    (∀ k : Fin N, x''.M k = x''.Pmat k * (x''.S k.castSucc)⁻¹ * (x''.Pmat k)ᵀ) ∧
      IsDeterministicCausal (x''.toRandomized.toCausalPolicy P) := by
  refine sdp_minimizer_deterministic P hA hR hS₀ hW hSd hlam x'' hmin fun k ↦ ?_
  rw [← x''.randStateCov_toRandomized k.castSucc]
  exact randStateCov_posDef_of_nonSingularStateCov P hS₀ hW hAssump x''.toRandomized.K
    x''.toRandomized.posSemidef_Q k.castSucc

end Theorem3

end Papers.arxiv_2205_10740

