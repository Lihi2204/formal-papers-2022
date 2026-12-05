module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for the Switched Linear-Quadratic Controller

This module defines the weighted Euclidean vector and matrix norms, the discrete-time linear
plant dynamics, the dwell-time switching mechanism (Algorithm 1), the nominal un-switched
linear-feedback trajectory, the infinite-horizon average linear-quadratic (LQ) cost, and the
renewal-block transformed system $(\tilde{x}_j, \tilde{A}_j, \tilde{w}_j)$.

## Main declarations

- `Papers.«arxiv-2210.14595».posDefVecNorm`: $P$-weighted vector norm $\|v\|_P = \|P^{1/2} v\|_2$.
- `Papers.«arxiv-2210.14595».posDefMatNorm`: $P$-weighted matrix norm
  $\|Q\|_P = \|P^{-1/2} Q P^{-1/2}\|_2$.
- `Papers.«arxiv-2210.14595».inducedMatNorm`: induced $Q$-operator norm
  $\|M\|_{Q,\mathrm{op}} = \|Q^{1/2} M Q^{-1/2}\|_2$.
- `Papers.«arxiv-2210.14595».switchStep`: single-step state-counter switching law (Algorithm 1).
- `Papers.«arxiv-2210.14595».switchedTrajectory`, `Papers.«arxiv-2210.14595».switchedState`,
  `Papers.«arxiv-2210.14595».switchedCounter`, `Papers.«arxiv-2210.14595».switchedInput`:
  closed-loop state, dwell counter, and control input processes driven by noise sequence `w`.
- `Papers.«arxiv-2210.14595».linearFeedbackState`: nominal closed-loop trajectory $\check{x}_k$
  under a fixed linear feedback gain $K$.
- `Papers.«arxiv-2210.14595».stageCost`, `Papers.«arxiv-2210.14595».lqCost`: instantaneous
  quadratic stage cost $\|x\|_Q^2 + \|u\|_R^2$ and infinite-horizon expected average LQ cost $J$.
- `Papers.«arxiv-2210.14595».renewalIndex`, `Papers.«arxiv-2210.14595».transformedState`,
  `Papers.«arxiv-2210.14595».transformedMat`, `Papers.«arxiv-2210.14595».transformedNoise`,
  `Papers.«arxiv-2210.14595».blockNoise`, `Papers.«arxiv-2210.14595».steadyStateNoiseCov`:
  renewal-time subsequence $i(j)$ and transformed system dynamics.

## Source correspondence

- `intro.tex` (`\subsection*{Notations}`, line 42):
  `posDefVecNorm`, `posDefMatNorm`, `inducedMatNorm`.
- `problem.tex` (`\label{eq:dynamics}`, `\label{eq:J}`,
  `\label{fig:block_diagram}`, `\label{alg:main}`): `switchStep`, `switchedTrajectory`,
  `switchedState`, `switchedCounter`, `switchedInput`, `stageCost`, `lqCost`.
- `theory.tex` (lines 105, 147): `steadyStateNoiseCov`,
  `linearFeedbackState`.
- `proof_opt.tex` (`\label{eq:subseq_notation}`,
  `\label{eq:transformed_sys}`, `\label{eq:Atk}`, `\label{eq:wtk}`): `renewalIndex`,
  `transformedState`, `transformedMat`, `transformedNoise`, `blockNoise`.

## Formalization notes

None in the definitions of Section 2 (`problem.tex`); `intro.tex` line 42 defines $\|Q\|_P$ only
for positive semidefinite matrices, whereas `theory.tex` line 139 and `extension.tex` line 49
apply a $Q_1$-norm to the non-symmetric matrix $\Delta_1 = B(K_0 - K_1)$, which we formalize via
`inducedMatNorm`. In `proof_opt.tex` line 142,
$x_k = (A + BK_0)^{k - i(j)} \tilde{x}_j + \tilde{w}_j$ uses the full $t$-step block noise
$\tilde{w}_j$ even when $i(j) < k < i(j+1)$; we formalize the exact $(k - i(j))$-step truncated
block sum `blockNoise`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2210_14595

/-! ### Helper Lemmas for Euclidean Matrix Maps -/

section MatrixLinHelpers

variable {r c d : ℕ}

private lemma norm_toEuclideanLin_le (M : Matrix (Fin r) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

/-- Continuity of `Matrix.toEuclideanLin M` for rectangular real matrices. -/
theorem continuous_toEuclideanLin (M : Matrix (Fin r) (Fin c) ℝ) :
    Continuous (Matrix.toEuclideanLin M) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.continuous

/-- Measurability of `Matrix.toEuclideanLin M` for rectangular real matrices. -/
theorem measurable_toEuclideanLin (M : Matrix (Fin r) (Fin c) ℝ) :
    Measurable (Matrix.toEuclideanLin M) :=
  (continuous_toEuclideanLin M).measurable

/-- Composition `(A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x)`. -/
theorem toEuclideanLin_mul_apply (A : Matrix (Fin r) (Fin c) ℝ) (B : Matrix (Fin c) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Identity matrix acts as the identity under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_add_apply (A B : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    Matrix.toEuclideanLin (A + B) x = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B x := by
  rw [map_add, LinearMap.add_apply]

private lemma toEuclideanLin_sub_apply (A B : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    Matrix.toEuclideanLin (A - B) x = Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x := by
  rw [map_sub, LinearMap.sub_apply]

/-- Monotonicity of the `ℓ²` operator norm under the Loewner order on PSD matrices:
if `0 ⪯ S` and `0 ⪯ T - S`, then `‖S‖ ≤ ‖T‖`. -/
theorem opNorm_le_of_posSemidef_sub {S T : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosSemidef) (hTS : (T - S).PosSemidef) : ‖S‖ ≤ ‖T‖ := by
  have hT : T.PosSemidef := add_sub_cancel S T ▸ hS.add hTS
  have hS_norm : ‖S‖ = ‖CFC.sqrt S‖ ^ 2 := by
    have hh : (CFC.sqrt S).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hh.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hT_norm : ‖T‖ = ‖CFC.sqrt T‖ ^ 2 := by
    have hh : (CFC.sqrt T).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hh.eq, CFC.sqrt_mul_sqrt_self T hT.nonneg]
  rw [hS_norm, hT_norm]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) x‖ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S (1 : Matrix (Fin r) (Fin r) ℝ) x
    have h2 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin T (1 : Matrix (Fin r) (Fin r) ℝ) x
    simp only [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, CFC.sqrt_mul_sqrt_self T hT.nonneg] at h1 h2
    rw [h1, h2, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
    have hnn : 0 ≤ x.ofLp ⬝ᵥ (T - S) *ᵥ x.ofLp := by
      simpa using hTS.dotProduct_mulVec_nonneg x.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
    linarith
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) x‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _

/-- Monotonicity of `trace (S * P)` in `S` under Loewner order when `P ⪰ 0` and `T - S ⪰ 0`. -/
theorem trace_mul_le_of_posSemidef_sub {S T P : Matrix (Fin r) (Fin r) ℝ}
    (hTS : (T - S).PosSemidef) (hP : P.PosSemidef) :
    (S * P).trace ≤ (T * P).trace := by
  have hdiff : (T * P).trace - (S * P).trace =
      (CFC.sqrt P * (T - S) * CFC.sqrt P).trace := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← hP.trace_sqrt_mul_mul_sqrt (T - S)]
  have hpsd : (CFC.sqrt P * (T - S) * CFC.sqrt P).PosSemidef := by
    have hh : (CFC.sqrt P).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    have heq : CFC.sqrt P * (T - S) * CFC.sqrt P = (CFC.sqrt P)ᴴ * (T - S) * CFC.sqrt P := by
      rw [hh.eq]
    rw [heq]
    exact hTS.conjTranspose_mul_mul_same (CFC.sqrt P)
  have htr : 0 ≤ (CFC.sqrt P * (T - S) * CFC.sqrt P).trace := by
    rw [Matrix.trace]
    exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg
  linarith

end MatrixLinHelpers

/-! ### Weighted Norms on Euclidean Space and Matrices -/

section WeightedNorms

variable {n : ℕ}

/-- The $P$-weighted Euclidean vector norm $\|v\|_P = \|P^{1/2} v\|_2$. -/
noncomputable def posDefVecNorm (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v‖

/-- Definitional unfolding of `posDefVecNorm`. -/
theorem posDefVecNorm_def (P : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v‖ := rfl

/-- Nonnegativity of `posDefVecNorm`. -/
theorem posDefVecNorm_nonneg (P : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ posDefVecNorm P v :=
  norm_nonneg _

/-- `posDefVecNorm` vanishes at `0`. -/
@[simp]
theorem posDefVecNorm_zero (P : Matrix (Fin n) (Fin n) ℝ) : posDefVecNorm P 0 = 0 := by
  simp [posDefVecNorm_def]

/-- `posDefVecNorm` is invariant under negation. -/
@[simp]
theorem posDefVecNorm_neg (P : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (-v) = posDefVecNorm P v := by
  simp [posDefVecNorm_def]

/-- Positive homogeneity of `posDefVecNorm`. -/
theorem posDefVecNorm_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (c • v) = |c| * posDefVecNorm P v := by
  simp [posDefVecNorm_def, norm_smul]

/-- Triangle inequality for `posDefVecNorm`. -/
theorem posDefVecNorm_add_le (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (u + v) ≤ posDefVecNorm P u + posDefVecNorm P v := by
  simpa only [posDefVecNorm_def, map_add] using norm_add_le _ _

/-- Reverse/difference triangle inequality for `posDefVecNorm`. -/
theorem posDefVecNorm_sub_le (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (u - v) ≤ posDefVecNorm P u + posDefVecNorm P v := by
  simpa only [posDefVecNorm_def, map_sub] using norm_sub_le _ _

/-- For positive semidefinite `P`, `posDefVecNorm P v ^ 2` equals the quadratic form
`⟪v, P v⟫ = vᵀ P v`. -/
theorem posDefVecNorm_sq_eq_inner {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v ^ 2 = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ := by
  rw [posDefVecNorm_def, ← real_inner_self_eq_norm_sq]
  have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin P (1 : Matrix (Fin n) (Fin n) ℝ) v
  simp only [toEuclideanLin_one_apply, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self P hP.nonneg] at h1
  rwa [Matrix.toEuclideanCLM_apply]

/-- Quadratic dot-product form of `posDefVecNorm P v ^ 2` for positive semidefinite `P`. -/
theorem posDefVecNorm_sq_eq_dotProduct {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v ^ 2 = v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := by
  rw [posDefVecNorm_sq_eq_inner hP, Matrix.inner_toEuclideanCLM]

/-- Monotonicity of `posDefVecNorm` in the Loewner order: if `Q - P` is positive semidefinite and
`P` is positive semidefinite, then `‖v‖_P ≤ ‖v‖_Q`. -/
theorem posDefVecNorm_le_of_posSemidef_sub {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQP : (Q - P).PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v ≤ posDefVecNorm Q v := by
  have hQ : Q.PosSemidef := add_sub_cancel P Q ▸ hP.add hQP
  have hsq : posDefVecNorm P v ^ 2 ≤ posDefVecNorm Q v ^ 2 := by
    rw [posDefVecNorm_sq_eq_dotProduct hP, posDefVecNorm_sq_eq_dotProduct hQ]
    have hnonneg : 0 ≤ v.ofLp ⬝ᵥ ((Q - P) *ᵥ v.ofLp) := by
      simpa using hQP.dotProduct_mulVec_nonneg v.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
    linarith
  exact le_of_sq_le_sq hsq (posDefVecNorm_nonneg Q v)

/-- Upper bound `‖v‖_P ≤ ‖P^{1/2}‖ * ‖v‖` in terms of the $\ell^2$ operator norm. -/
theorem posDefVecNorm_le_sqrt_opNorm_mul (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v ≤ ‖CFC.sqrt P‖ * ‖v‖ := by
  rw [posDefVecNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Squared upper bound `‖v‖_P^2 ≤ ‖P‖ * ‖v‖^2` for positive semidefinite `P`. -/
theorem posDefVecNorm_sq_le_opNorm_mul_sq {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P v ^ 2 ≤ ‖P‖ * ‖v‖ ^ 2 := by
  have hsq : ‖CFC.sqrt P‖ ^ 2 = ‖P‖ := by
    have hherm : (CFC.sqrt P).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    calc ‖CFC.sqrt P‖ ^ 2
        = ‖(CFC.sqrt P)ᴴ * CFC.sqrt P‖ := by
            rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖CFC.sqrt P * CFC.sqrt P‖ := by rw [hherm.eq]
      _ = ‖P‖ := by rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]
  calc posDefVecNorm P v ^ 2
      ≤ (‖CFC.sqrt P‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (posDefVecNorm_nonneg P v) (posDefVecNorm_le_sqrt_opNorm_mul P v) 2
    _ = ‖CFC.sqrt P‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ = ‖P‖ * ‖v‖ ^ 2 := by rw [hsq]

/-- Lower bound `‖v‖ ≤ ‖(P^{1/2})⁻¹‖ * ‖v‖_P` for positive definite `P`. -/
theorem norm_le_inv_sqrt_opNorm_mul_posDefVecNorm {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ‖(CFC.sqrt P)⁻¹‖ * posDefVecNorm P v := by
  have hunit : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt P)).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hinv : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v) = v := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ hunit, toEuclideanLin_one_apply]
  calc ‖v‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v)‖ := by rw [hinv]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖(CFC.sqrt P)⁻¹‖ * posDefVecNorm P v := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, posDefVecNorm_def]

/-- Squared lower bound `‖v‖^2 ≤ ‖P⁻¹‖ * ‖v‖_P^2` for positive definite `P`. -/
theorem norm_sq_le_inv_opNorm_mul_posDefVecNorm_sq {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 ≤ ‖P⁻¹‖ * posDefVecNorm P v ^ 2 := by
  have hinv_symm : ((CFC.sqrt P)⁻¹)ᴴ = (CFC.sqrt P)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  have hinv_sq : ‖(CFC.sqrt P)⁻¹‖ ^ 2 = ‖P⁻¹‖ := by
    calc ‖(CFC.sqrt P)⁻¹‖ ^ 2
        = ‖((CFC.sqrt P)⁻¹)ᴴ * (CFC.sqrt P)⁻¹‖ := by
            rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖(CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹‖ := by rw [hinv_symm]
      _ = ‖(CFC.sqrt P * CFC.sqrt P)⁻¹‖ := by rw [Matrix.mul_inv_rev]
      _ = ‖P⁻¹‖ := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  calc ‖v‖ ^ 2
      ≤ (‖(CFC.sqrt P)⁻¹‖ * posDefVecNorm P v) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) (norm_le_inv_sqrt_opNorm_mul_posDefVecNorm hP v) 2
    _ = ‖(CFC.sqrt P)⁻¹‖ ^ 2 * posDefVecNorm P v ^ 2 := by ring
    _ = ‖P⁻¹‖ * posDefVecNorm P v ^ 2 := by rw [hinv_sq]

/-- Lower bound `‖v‖ ≤ √‖P⁻¹‖ * ‖v‖_P` for positive definite `P`. -/
theorem norm_le_sqrt_inv_opNorm_mul_posDefVecNorm {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ Real.sqrt ‖P⁻¹‖ * posDefVecNorm P v := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt ‖P⁻¹‖ * posDefVecNorm P v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact norm_sq_le_inv_opNorm_mul_posDefVecNorm_sq hP v
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (posDefVecNorm_nonneg P v))

/-- The $P$-weighted matrix norm $\|Q\|_P = \|P^{-1/2} Q P^{-1/2}\|_2$. -/
noncomputable def posDefMatNorm (P Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹‖

/-- Definitional unfolding of `posDefMatNorm`. -/
theorem posDefMatNorm_def (P Q : Matrix (Fin n) (Fin n) ℝ) :
    posDefMatNorm P Q = ‖(CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹‖ := rfl

/-- Nonnegativity of `posDefMatNorm`. -/
theorem posDefMatNorm_nonneg (P Q : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ posDefMatNorm P Q :=
  norm_nonneg _

/-- Operator-norm upper bound `‖Q‖_P ≤ ‖Q‖ * ‖P⁻¹‖` for positive definite `P`. -/
theorem posDefMatNorm_le_opNorm_mul_inv {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    posDefMatNorm P Q ≤ ‖Q‖ * ‖P⁻¹‖ := by
  have hinv_symm : ((CFC.sqrt P)⁻¹)ᴴ = (CFC.sqrt P)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  have hinv_sq : ‖(CFC.sqrt P)⁻¹‖ ^ 2 = ‖P⁻¹‖ := by
    calc ‖(CFC.sqrt P)⁻¹‖ ^ 2
        = ‖((CFC.sqrt P)⁻¹)ᴴ * (CFC.sqrt P)⁻¹‖ := by
            rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖(CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹‖ := by rw [hinv_symm]
      _ = ‖(CFC.sqrt P * CFC.sqrt P)⁻¹‖ := by rw [Matrix.mul_inv_rev]
      _ = ‖P⁻¹‖ := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  rw [posDefMatNorm_def]
  calc ‖(CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹‖
      ≤ ‖(CFC.sqrt P)⁻¹ * Q‖ * ‖(CFC.sqrt P)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(CFC.sqrt P)⁻¹‖ * ‖Q‖) * ‖(CFC.sqrt P)⁻¹‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = ‖Q‖ * ‖(CFC.sqrt P)⁻¹‖ ^ 2 := by ring
    _ = ‖Q‖ * ‖P⁻¹‖ := by rw [hinv_sq]

/-- Quadratic comparison `‖v‖_Q^2 ≤ ‖Q‖_P * ‖v‖_P^2` for `P ≻ 0` and `Q ⪰ 0`. -/
theorem posDefVecNorm_sq_le_posDefMatNorm_mul {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm Q v ^ 2 ≤ posDefMatNorm P Q * posDefVecNorm P v ^ 2 := by
  have hunit : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt P)).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hsqrt_herm : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hinv_herm : ((CFC.sqrt P)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hsqrt_herm.eq]
  let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v
  have hv : v = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹ y := by
    dsimp [y]
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ hunit, toEuclideanLin_one_apply]
  have hquad : posDefVecNorm Q v ^ 2 =
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹) y⟫_ℝ := by
    rw [posDefVecNorm_sq_eq_inner hQ, hv, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hconj : ((CFC.sqrt P)⁻¹)ᴴ = (CFC.sqrt P)⁻¹ := hinv_herm.eq
    rw [hconj, Matrix.mul_assoc]
  rw [hquad, posDefMatNorm_def, posDefVecNorm_def]
  change ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹) y⟫_ℝ ≤
    ‖(CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹‖ * ‖y‖ ^ 2
  calc ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹) y⟫_ℝ
      ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹) y‖ :=
        real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y)
    _ = ‖(CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹‖ * ‖y‖ ^ 2 := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Vector norm comparison `‖v‖_Q ≤ √‖Q‖_P * ‖v‖_P` for `P ≻ 0` and `Q ⪰ 0`. -/
theorem posDefVecNorm_le_sqrt_posDefMatNorm_mul {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm Q v ≤ Real.sqrt (posDefMatNorm P Q) * posDefVecNorm P v := by
  have hsq : posDefVecNorm Q v ^ 2 ≤ (Real.sqrt (posDefMatNorm P Q) * posDefVecNorm P v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (posDefMatNorm_nonneg P Q)]
    exact posDefVecNorm_sq_le_posDefMatNorm_mul hP hQ v
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (posDefVecNorm_nonneg P v))

/-- Fourth-power comparison `‖v‖_Q^4 ≤ ‖Q‖_P^2 * ‖v‖_P^4` for `P ≻ 0` and `Q ⪰ 0`. -/
theorem posDefVecNorm_pow_four_le {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm Q v ^ 4 ≤ posDefMatNorm P Q ^ 2 * posDefVecNorm P v ^ 4 := by
  have h2 := posDefVecNorm_sq_le_posDefMatNorm_mul hP hQ v
  calc posDefVecNorm Q v ^ 4
      = (posDefVecNorm Q v ^ 2) ^ 2 := by ring
    _ ≤ (posDefMatNorm P Q * posDefVecNorm P v ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = posDefMatNorm P Q ^ 2 * posDefVecNorm P v ^ 4 := by ring

/-- The induced $Q$-operator norm $\|M\|_{Q,\mathrm{op}} = \|Q^{1/2} M Q^{-1/2}\|_2$ for a
square matrix $M$. -/
noncomputable def inducedMatNorm (Q M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖CFC.sqrt Q * M * (CFC.sqrt Q)⁻¹‖

/-- Definitional unfolding of `inducedMatNorm`. -/
theorem inducedMatNorm_def (Q M : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatNorm Q M = ‖CFC.sqrt Q * M * (CFC.sqrt Q)⁻¹‖ := rfl

/-- Nonnegativity of `inducedMatNorm`. -/
theorem inducedMatNorm_nonneg (Q M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ inducedMatNorm Q M :=
  norm_nonneg _

/-- Induced $Q$-norm of the identity matrix is at most `1` (and equals `1` when `Q ≻ 0` and
`n ≥ 1`). -/
theorem inducedMatNorm_one_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    inducedMatNorm Q 1 ≤ 1 := by
  have hunit : IsUnit (CFC.sqrt Q).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  rw [inducedMatNorm_def, Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]
  exact Matrix.l2_opNorm_one_le

/-- Submultiplicativity of `inducedMatNorm` for `Q ≻ 0`. -/
theorem inducedMatNorm_mul_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatNorm Q (M₁ * M₂) ≤ inducedMatNorm Q M₁ * inducedMatNorm Q M₂ := by
  have hunit : IsUnit (CFC.sqrt Q).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  have hsplit : CFC.sqrt Q * (M₁ * M₂) * (CFC.sqrt Q)⁻¹ =
      (CFC.sqrt Q * M₁ * (CFC.sqrt Q)⁻¹) * (CFC.sqrt Q * M₂ * (CFC.sqrt Q)⁻¹) := by
    calc CFC.sqrt Q * (M₁ * M₂) * (CFC.sqrt Q)⁻¹
        = CFC.sqrt Q * M₁ * 1 * M₂ * (CFC.sqrt Q)⁻¹ := by simp [Matrix.mul_assoc]
      _ = CFC.sqrt Q * M₁ * ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) * M₂ * (CFC.sqrt Q)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (CFC.sqrt Q * M₁ * (CFC.sqrt Q)⁻¹) * (CFC.sqrt Q * M₂ * (CFC.sqrt Q)⁻¹) := by
          simp only [Matrix.mul_assoc]
  rw [inducedMatNorm_def, hsplit]
  exact Matrix.l2_opNorm_mul _ _

/-- Power bound `‖M^s‖_{Q,op} ≤ ‖M‖_{Q,op}^s` for `s ≥ 1` and `Q ≻ 0`. -/
theorem inducedMatNorm_pow_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (M : Matrix (Fin n) (Fin n) ℝ) {s : ℕ} (hs : 1 ≤ s) :
    inducedMatNorm Q (M ^ s) ≤ inducedMatNorm Q M ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (inducedMatNorm_mul_le hQ (M ^ (k + 1)) M).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.le_add_left 1 k)) (inducedMatNorm_nonneg Q M))

/-- Operator bound `‖M v‖_Q ≤ ‖M‖_{Q,op} * ‖v‖_Q` for `Q ≻ 0`. -/
theorem posDefVecNorm_toEuclideanLin_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm Q (Matrix.toEuclideanLin M v) ≤
      inducedMatNorm Q M * posDefVecNorm Q v := by
  have hunit : IsUnit (CFC.sqrt Q).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)
      (Matrix.toEuclideanLin M v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q * M * (CFC.sqrt Q)⁻¹)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) v) := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  rw [posDefVecNorm_def, hmul, inducedMatNorm_def, posDefVecNorm_def,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ _

end WeightedNorms

/-! ### Switched Control Law, Closed-Loop Trajectory, and LQ Cost -/

section SwitchedSystem

variable {n m : ℕ}

/-- Single-step switching logic (Algorithm 1): given current state `x` and counter `ξ`, returns
`(u, ξ')` where `u` is the control input and `ξ'` is the next dwell counter. -/
noncomputable def switchStep (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℕ) : EuclideanSpace ℝ (Fin m) × ℕ :=
  if 0 < ξ then
    (Matrix.toEuclideanLin K₀ x, ξ - 1)
  else if M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) x‖ then
    (Matrix.toEuclideanLin K₀ x, t - 1)
  else
    (Matrix.toEuclideanLin K₁ x, 0)

/-- Definitional unfolding of `switchStep`. -/
theorem switchStep_def (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℕ) :
    switchStep K₁ K₀ M t x ξ =
      if 0 < ξ then
        (Matrix.toEuclideanLin K₀ x, ξ - 1)
      else if M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) x‖ then
        (Matrix.toEuclideanLin K₀ x, t - 1)
      else
        (Matrix.toEuclideanLin K₁ x, 0) := rfl

/-- Evaluation of `switchStep` when the dwell counter is positive (`ξ > 0`). -/
@[simp]
theorem switchStep_of_pos (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {ξ : ℕ} (hξ : 0 < ξ) :
    switchStep K₁ K₀ M t x ξ = (Matrix.toEuclideanLin K₀ x, ξ - 1) := by
  rw [switchStep_def]; split_ifs; rfl

/-- Evaluation of `switchStep` when `ξ = 0` and the switching threshold is reached. -/
theorem switchStep_of_zero_ge (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) x‖) :
    switchStep K₁ K₀ M t x 0 = (Matrix.toEuclideanLin K₀ x, t - 1) := by
  rw [switchStep_def]; split_ifs <;> first | rfl | omega

/-- Evaluation of `switchStep` when `ξ = 0` and the switching threshold is not reached. -/
theorem switchStep_of_zero_lt (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖Matrix.toEuclideanLin (K₁ - K₀) x‖ < M) :
    switchStep K₁ K₀ M t x 0 = (Matrix.toEuclideanLin K₁ x, 0) := by
  rw [switchStep_def]; split_ifs <;> first | rfl | omega | linarith

/-- The difference `u - K₀ x` under `switchStep` always has norm at most `M` when `0 ≤ M`. -/
theorem switchStep_diff_norm_le (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) (ξ : ℕ) :
    ‖(switchStep K₁ K₀ M t x ξ).1 - Matrix.toEuclideanLin K₀ x‖ ≤ M := by
  rw [switchStep_def]
  split_ifs with hξ hx
  · simpa using hM
  · simpa using hM
  · rw [not_le] at hx
    simpa [toEuclideanLin_sub_apply] using hx.le

/-- If `switchStep` does not apply `K₁ x`, then it applies `K₀ x` and either `0 < ξ` or
`M ≤ ‖(K₁ - K₀) x‖`. -/
theorem eq_K₀_of_switchStep_ne_K₁ (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℕ)
    (hne : (switchStep K₁ K₀ M t x ξ).1 ≠ Matrix.toEuclideanLin K₁ x) :
    (switchStep K₁ K₀ M t x ξ).1 = Matrix.toEuclideanLin K₀ x ∧
      (0 < ξ ∨ M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) x‖) := by
  rw [switchStep_def] at hne ⊢
  split_ifs at hne ⊢ with hξ hx
  · exact ⟨rfl, Or.inl hξ⟩
  · exact ⟨rfl, Or.inr hx⟩
  · exact (hne rfl).elim

/-- Measurability of `switchStep`. -/
theorem measurable_switchStep (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℕ ↦ switchStep K₁ K₀ M t p.1 p.2) := by
  have hm0 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℕ ↦
      (Matrix.toEuclideanLin K₀ p.1, p.2 - 1)) :=
    ((continuous_toEuclideanLin K₀).comp continuous_fst).measurable.prodMk
      (by fun_prop)
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℕ ↦
      (Matrix.toEuclideanLin K₀ p.1, t - 1)) :=
    ((continuous_toEuclideanLin K₀).comp continuous_fst).measurable.prodMk
      measurable_const
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℕ ↦
      (Matrix.toEuclideanLin K₁ p.1, (0 : ℕ))) :=
    ((continuous_toEuclideanLin K₁).comp continuous_fst).measurable.prodMk
      measurable_const
  have hs1 : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℕ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hs2 : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℕ |
      M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) p.1‖} :=
    measurableSet_le measurable_const
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.comp continuous_fst).measurable
  change Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℕ ↦
    if 0 < p.2 then (Matrix.toEuclideanLin K₀ p.1, p.2 - 1)
    else if M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) p.1‖ then
      (Matrix.toEuclideanLin K₀ p.1, t - 1)
    else (Matrix.toEuclideanLin K₁ p.1, 0))
  exact Measurable.ite hs1 hm0 (Measurable.ite hs2 hm1 hm2)

/-- Joint state-counter trajectory `(x_k, ξ_k)` of the closed-loop switched system driven by
noise sequence `w : ℕ → EuclideanSpace ℝ (Fin n)` from `(x_0, ξ_0) = (0, 0)`. -/
noncomputable def switchedTrajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := switchedTrajectory A B K₁ K₀ M t w k
    let step := switchStep K₁ K₀ M t p.1 p.2
    (Matrix.toEuclideanLin A p.1 + Matrix.toEuclideanLin B step.1 + w k, step.2)

/-- Closed-loop state sequence $x_k$ of the switched system. -/
noncomputable def switchedState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (switchedTrajectory A B K₁ K₀ M t w k).1

/-- Closed-loop dwell-time counter sequence $\xi_k$ of the switched system. -/
noncomputable def switchedCounter (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℕ :=
  (switchedTrajectory A B K₁ K₀ M t w k).2

/-- Closed-loop control input sequence $u_k$ of the switched system. -/
noncomputable def switchedInput (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (switchStep K₁ K₀ M t (switchedState A B K₁ K₀ M t w k)
    (switchedCounter A B K₁ K₀ M t w k)).1

/-- Definitional unfolding of `switchedInput`. -/
theorem switchedInput_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedInput A B K₁ K₀ M t w k =
      (switchStep K₁ K₀ M t (switchedState A B K₁ K₀ M t w k)
        (switchedCounter A B K₁ K₀ M t w k)).1 := rfl

/-- Initial state $x_0 = 0$. -/
@[simp]
theorem switchedState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    switchedState A B K₁ K₀ M t w 0 = 0 := rfl

/-- Initial counter $\xi_0 = 0$. -/
@[simp]
theorem switchedCounter_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    switchedCounter A B K₁ K₀ M t w 0 = 0 := rfl

/-- One-step state equation $x_{k+1} = A x_k + B u_k + w_k$. -/
@[simp]
theorem switchedState_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedState A B K₁ K₀ M t w (k + 1) =
      Matrix.toEuclideanLin A (switchedState A B K₁ K₀ M t w k) +
        Matrix.toEuclideanLin B (switchedInput A B K₁ K₀ M t w k) + w k := rfl

/-- One-step counter transition $\xi_{k+1} = (\mathrm{switchStep}\; x_k\; \xi_k).2$. -/
@[simp]
theorem switchedCounter_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedCounter A B K₁ K₀ M t w (k + 1) =
      (switchStep K₁ K₀ M t (switchedState A B K₁ K₀ M t w k)
        (switchedCounter A B K₁ K₀ M t w k)).2 := rfl

/-- Decomposition $x_{k+1} = (A + B K_0) x_k + B(u_k - K_0 x_k) + w_k$. -/
theorem switchedState_succ_eq_K₀_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedState A B K₁ K₀ M t w (k + 1) =
      Matrix.toEuclideanLin (A + B * K₀) (switchedState A B K₁ K₀ M t w k) +
        Matrix.toEuclideanLin B
          (switchedInput A B K₁ K₀ M t w k -
            Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t w k)) + w k := by
  rw [switchedState_succ, toEuclideanLin_add_apply, toEuclideanLin_mul_apply, map_sub]
  abel

/-- Decomposition
$x_{k+1} = (A + B K_1) x_k + \mathbf{1}_{\{u_k \neq K_1 x_k\}} B(K_0 - K_1) x_k + w_k$. -/
theorem switchedState_succ_eq_K₁_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    switchedState A B K₁ K₀ M t w (k + 1) =
      Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t w k) +
        (if switchedInput A B K₁ K₀ M t w k =
            Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w k) then 0
          else Matrix.toEuclideanLin (B * (K₀ - K₁))
            (switchedState A B K₁ K₀ M t w k)) + w k := by
  rw [switchedState_succ, toEuclideanLin_add_apply, toEuclideanLin_mul_apply]
  split_ifs with heq
  · rw [heq, add_zero]
  · have hK₀ := (eq_K₀_of_switchStep_ne_K₁ K₁ K₀ M t _ _ heq).1
    change Matrix.toEuclideanLin A _ + Matrix.toEuclideanLin B
      (switchStep K₁ K₀ M t _ _).1 + w k = _
    rw [hK₀, Matrix.mul_sub, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    abel

/-- `switchedTrajectory` at step `k` depends only on noise inputs `w s` for `s < k`. -/
theorem switchedTrajectory_congr_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hw : ∀ s < k, w₁ s = w₂ s) :
    switchedTrajectory A B K₁ K₀ M t w₁ k = switchedTrajectory A B K₁ K₀ M t w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun s hs ↦ hw s (Nat.lt_succ_of_lt hs)
    simp only [switchedTrajectory, ih', hw k (Nat.lt_succ_self k)]

/-- `switchedState` at step `k` depends only on noise inputs `w s` for `s < k`. -/
theorem switchedState_congr_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hw : ∀ s < k, w₁ s = w₂ s) :
    switchedState A B K₁ K₀ M t w₁ k = switchedState A B K₁ K₀ M t w₂ k :=
  congrArg Prod.fst (switchedTrajectory_congr_of_lt A B K₁ K₀ M t hw)

/-- Measurability of `switchedTrajectory ... k` on the path space `ℕ → EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_switchedTrajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (k : ℕ) :
    Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦
      switchedTrajectory A B K₁ K₀ M t w k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hstep := (measurable_switchStep K₁ K₀ M t).comp ih
    have hx : Measurable (fun w ↦
        Matrix.toEuclideanLin A (switchedTrajectory A B K₁ K₀ M t w k).1 +
          Matrix.toEuclideanLin B
            (switchStep K₁ K₀ M t (switchedTrajectory A B K₁ K₀ M t w k).1
              (switchedTrajectory A B K₁ K₀ M t w k).2).1 + w k) :=
      (((measurable_toEuclideanLin A).comp (measurable_fst.comp ih)).add
        ((measurable_toEuclideanLin B).comp (measurable_fst.comp hstep))).add
        (measurable_pi_apply k)
    exact hx.prodMk (measurable_snd.comp hstep)

/-- Measurability of `switchedState ... k` on the noise path space. -/
theorem measurable_switchedState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (k : ℕ) :
    Measurable (fun w ↦ switchedState A B K₁ K₀ M t w k) :=
  measurable_fst.comp (measurable_switchedTrajectory A B K₁ K₀ M t k)

/-- Measurability of `switchedCounter ... k` on the noise path space. -/
theorem measurable_switchedCounter (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (k : ℕ) :
    Measurable (fun w ↦ switchedCounter A B K₁ K₀ M t w k) :=
  measurable_snd.comp (measurable_switchedTrajectory A B K₁ K₀ M t k)

/-- Measurability of `switchedInput ... k` on the noise path space. -/
theorem measurable_switchedInput (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (k : ℕ) :
    Measurable (fun w ↦ switchedInput A B K₁ K₀ M t w k) :=
  measurable_fst.comp ((measurable_switchStep K₁ K₀ M t).comp
    (measurable_switchedTrajectory A B K₁ K₀ M t k))

/-- Nominal closed-loop state sequence $\check{x}_k$ under fixed linear feedback $u_k = K x_k$
from $\check{x}_0 = 0$. -/
noncomputable def linearFeedbackState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | k + 1 =>
    Matrix.toEuclideanLin (A + B * K) (linearFeedbackState A B K w k) + w k

/-- Initial nominal state $\check{x}_0 = 0$. -/
@[simp]
theorem linearFeedbackState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    linearFeedbackState A B K w 0 = 0 := rfl

/-- One-step nominal state recursion $\check{x}_{k+1} = (A + BK)\check{x}_k + w_k$. -/
@[simp]
theorem linearFeedbackState_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    linearFeedbackState A B K w (k + 1) =
      Matrix.toEuclideanLin (A + B * K) (linearFeedbackState A B K w k) + w k := rfl

/-- Closed-form convolution expansion $\check{x}_k = \sum_{s=0}^{k-1} (A+BK)^{k-s-1} w_s$. -/
theorem linearFeedbackState_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    linearFeedbackState A B K w k =
      ∑ s ∈ Finset.range k,
        Matrix.toEuclideanLin ((A + B * K) ^ (k - s - 1)) (w s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [linearFeedbackState_succ, ih, Finset.sum_range_succ, map_sum]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, toEuclideanLin_one_apply]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < k := Finset.mem_range.mp hs
    rw [← toEuclideanLin_mul_apply, ← pow_succ', show k + 1 - s - 1 = k - s - 1 + 1 by omega]

/-- Measurability of `linearFeedbackState ... k` on the noise path space. -/
theorem measurable_linearFeedbackState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Measurable (fun w ↦ linearFeedbackState A B K w k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact ((measurable_toEuclideanLin (A + B * K)).comp ih).add (measurable_pi_apply k)

/-- Instantaneous quadratic stage cost $\|x\|_Q^2 + \|u\|_R^2$. -/
noncomputable def stageCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  posDefVecNorm Q x ^ 2 + posDefVecNorm R u ^ 2

/-- Definitional unfolding of `stageCost`. -/
theorem stageCost_def (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    stageCost Q R x u = posDefVecNorm Q x ^ 2 + posDefVecNorm R u ^ 2 := rfl

/-- Nonnegativity of `stageCost`. -/
theorem stageCost_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stageCost Q R x u := by
  rw [stageCost_def]; positivity

/-- Dot-product expansion $x^\top Q x + u^\top R u$ of `stageCost` for `Q ⪰ 0, R ⪰ 0`. -/
theorem stageCost_eq_dotProduct {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    stageCost Q R x u = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
  rw [stageCost_def, posDefVecNorm_sq_eq_dotProduct hQ, posDefVecNorm_sq_eq_dotProduct hR]

/-- Infinite-horizon expected average linear-quadratic cost
$J = \limsup_{T \to \infty} \frac{1}{T}
\mathbb{E}\left[\sum_{k=0}^{T-1} (x_k^\top Q x_k + u_k^\top R u_k)\right]$. -/
noncomputable def lqCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Filter.limsup
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ)
    Filter.atTop

/-- Definitional unfolding of `lqCost`. -/
theorem lqCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin m)) :
    lqCost μ Q R x u =
      Filter.limsup
        (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ)
        Filter.atTop := rfl

/-- Uniform stage-cost expectation bound implies `lqCost ≤ C`. -/
theorem lqCost_le_of_forall_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ k, Integrable (fun ω ↦ stageCost Q R (x k ω) (u k ω)) μ)
    (hbound : ∀ k, ∫ ω, stageCost Q R (x k ω) (u k ω) ∂μ ≤ C) :
    lqCost μ Q R x u ≤ C := by
  rw [lqCost_def]
  have hnonneg : ∀ T : ℕ,
      0 ≤ (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ := by
    intro T
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
    exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ stageCost_nonneg Q R _ _
  have hle : ∀ T : ℕ,
      (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ ≤ C := by
    intro T
    by_cases hT : T = 0
    · subst hT; simpa using hC
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      rw [integral_finsetSum _ fun k _ ↦ hint k]
      calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, stageCost Q R (x k ω) (u k ω) ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, C := by
            gcongr with k _
            exact hbound k
        _ = (T : ℝ)⁻¹ * ((T : ℝ) * C) := by simp
        _ = C := inv_mul_cancel_left₀ hTpos.ne' C
  exact Filter.limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
    (Filter.Eventually.frequently (Filter.Eventually.of_forall hnonneg)))
    (Filter.Eventually.of_forall hle)

/-- Uniform stage-cost difference bound implies `lqCost x u - lqCost x' u' ≤ C` whenever `x', u'`
has uniformly bounded stage-cost expectations. -/
theorem lqCost_sub_le_of_forall_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (x' : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (u' : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hint : ∀ k, Integrable (fun ω ↦ stageCost Q R (x k ω) (u k ω)) μ)
    (hint' : ∀ k, Integrable (fun ω ↦ stageCost Q R (x' k ω) (u' k ω)) μ)
    (hbdd' : ∀ k, ∫ ω, stageCost Q R (x' k ω) (u' k ω) ∂μ ≤ C')
    (hdiff : ∀ k, ∫ ω, stageCost Q R (x k ω) (u k ω) ∂μ -
        ∫ ω, stageCost Q R (x' k ω) (u' k ω) ∂μ ≤ C) :
    lqCost μ Q R x u - lqCost μ Q R x' u' ≤ C := by
  let a : ℕ → ℝ := fun T ↦
    (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ
  let b : ℕ → ℝ := fun T ↦
    (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x' k ω) (u' k ω) ∂μ
  have hb_bdd : ∀ T, b T ≤ C' := by
    intro T
    by_cases hT : T = 0
    · subst hT; simpa [b] using hC'
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      dsimp [b]
      rw [integral_finsetSum _ fun k _ ↦ hint' k]
      calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, stageCost Q R (x' k ω) (u' k ω) ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, C' := by gcongr with k _; exact hbdd' k
        _ = C' := by simp [inv_mul_cancel_left₀ hTpos.ne']
  have hab : ∀ T, a T ≤ b T + C := by
    intro T
    by_cases hT : T = 0
    · subst hT; simpa [a, b] using hC
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have hsum : (∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ) ≤
          (∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x' k ω) (u' k ω) ∂μ) + (T : ℝ) * C := by
        rw [integral_finsetSum _ fun k _ ↦ hint k, integral_finsetSum _ fun k _ ↦ hint' k]
        calc ∑ k ∈ Finset.range T, ∫ ω, stageCost Q R (x k ω) (u k ω) ∂μ
            ≤ ∑ k ∈ Finset.range T, ((∫ ω, stageCost Q R (x' k ω) (u' k ω) ∂μ) + C) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              linarith [hdiff k]
          _ = (∑ k ∈ Finset.range T, ∫ ω, stageCost Q R (x' k ω) (u' k ω) ∂μ) + (T : ℝ) * C := by
              simp [Finset.sum_add_distrib]
      dsimp [a, b]
      calc (T : ℝ)⁻¹ * ∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x k ω) (u k ω) ∂μ
          ≤ (T : ℝ)⁻¹ * ((∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x' k ω) (u' k ω) ∂μ) +
              (T : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg T))
        _ = (T : ℝ)⁻¹ * (∫ ω, ∑ k ∈ Finset.range T, stageCost Q R (x' k ω) (u' k ω) ∂μ) + C := by
            rw [mul_add, inv_mul_cancel_left₀ hTpos.ne']
  have hbdd_b : IsBoundedUnder (· ≤ ·) Filter.atTop b :=
    isBoundedUnder_of_eventually_le (a := C') (Filter.Eventually.of_forall hb_bdd)
  have ha_nonneg : ∀ T, 0 ≤ a T := fun T ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ stageCost_nonneg Q R _ _)
  have hcob_a : IsCoboundedUnder (· ≤ ·) Filter.atTop a :=
    IsCoboundedUnder.of_frequently_ge
      (Filter.Eventually.frequently (Filter.Eventually.of_forall ha_nonneg))
  have hle_add : Filter.limsup a Filter.atTop ≤ Filter.limsup b Filter.atTop + C := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_b : ∀ᶠ T in Filter.atTop, b T < Filter.limsup b Filter.atTop + ε :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hbdd_b
    refine Filter.limsup_le_of_le hcob_a (hev_b.mono fun T hT ↦ ?_)
    linarith [hab T]
  rw [lqCost_def, lqCost_def]
  change Filter.limsup a Filter.atTop - Filter.limsup b Filter.atTop ≤ C
  linarith

/-! ### Renewal Subsequence and Transformed Linear Time-Varying System -/

/-- Steady-state closed-loop noise covariance matrix
$\tilde{W} = \sum_{\tau=0}^\infty (A+BK_0)^\tau W ((A+BK_0)^\tau)^\top$. -/
noncomputable def steadyStateNoiseCov (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.steinSeries (A + B * K₀)ᵀ W

/-- Partial $r$-step closed-loop noise covariance matrix
$\sum_{\tau=0}^{r-1} (A+BK_0)^\tau W ((A+BK_0)^\tau)^\top$. -/
noncomputable def blockNoiseCov (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ τ ∈ Finset.range r, ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ

/-- Definitional unfolding of `blockNoiseCov`. -/
theorem blockNoiseCov_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    blockNoiseCov A B K₀ W r =
      ∑ τ ∈ Finset.range r, ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ := rfl

/-- `steadyStateNoiseCov` is positive definite when `A + B * K₀` is Schur stable and `W ≻ 0`. -/
theorem posDef_steadyStateNoiseCov {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K₀ : Matrix (Fin m) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hstab : (A + B * K₀).IsSchurStable) (hW : W.PosDef) :
    (steadyStateNoiseCov A B K₀ W).PosDef :=
  hstab.transpose.posDef_steinSeries hW

/-- `steadyStateNoiseCov` is symmetric when `W` is symmetric. -/
theorem isSymm_steadyStateNoiseCov {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K₀ : Matrix (Fin m) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hstab : (A + B * K₀).IsSchurStable) (hW : W.IsSymm) :
    (steadyStateNoiseCov A B K₀ W).IsSymm :=
  hstab.transpose.isSymm_steinSeries hW

/-- `blockNoiseCov` is positive semidefinite when `W ⪰ 0`. -/
theorem posSemidef_blockNoiseCov (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) (r : ℕ) :
    (blockNoiseCov A B K₀ W r).PosSemidef := by
  refine Matrix.posSemidef_sum (Finset.range r) fun τ _ ↦ ?_
  have hterm : ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ =
      (((A + B * K₀) ^ τ)ᵀ)ᴴ * W * ((A + B * K₀) ^ τ)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hterm]
  exact hW.conjTranspose_mul_mul_same _

/-- Loewner dominance `blockNoiseCov ... r ⪯ steadyStateNoiseCov` when `A + B * K₀` is Schur
stable and `W ⪰ 0`. -/
theorem posSemidef_steadyStateNoiseCov_sub_blockNoiseCov
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K₀ : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hstab : (A + B * K₀).IsSchurStable) (hW : W.PosSemidef) (r : ℕ) :
    (steadyStateNoiseCov A B K₀ W - blockNoiseCov A B K₀ W r).PosSemidef := by
  have hsum : HasSum (fun τ : ℕ ↦ ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ)
      (steadyStateNoiseCov A B K₀ W) := by
    simpa [steadyStateNoiseCov, Matrix.transpose_pow] using
      hstab.transpose.hasSum_steinSeries W
  have hlim : Tendsto
      (fun N : ℕ ↦ (∑ τ ∈ Finset.range (N + r),
        ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ) - blockNoiseCov A B K₀ W r)
      atTop (𝓝 (steadyStateNoiseCov A B K₀ W - blockNoiseCov A B K₀ W r)) :=
    (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat r)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hsplit : (∑ τ ∈ Finset.range (N + r),
      ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ) - blockNoiseCov A B K₀ W r =
      ∑ τ ∈ Finset.Ico r (N + r), ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ := by
    rw [blockNoiseCov, add_comm N r, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right r N),
      add_sub_cancel_left]
  rw [hsplit]
  refine Matrix.posSemidef_sum _ fun τ _ ↦ ?_
  have hterm : ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ =
      (((A + B * K₀) ^ τ)ᵀ)ᴴ * W * ((A + B * K₀) ^ τ)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hterm]
  exact hW.conjTranspose_mul_mul_same _

/-- Renewal time indices $i(j)$ of the transformed system (`proof_opt.tex`, eq. (14)):
$i(0) = 0$, $i(j+1) = i(j) + 1$ when no fallback is triggered ($\|(K_1 - K_0) x_{i(j)}\| < M$),
and $i(j+1) = i(j) + t$ when fallback is triggered ($M \le \|(K_1 - K_0) x_{i(j)}\|$). -/
noncomputable def renewalIndex (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let k := renewalIndex A B K₁ K₀ M t w j
    let xk := switchedState A B K₁ K₀ M t w k
    if ‖Matrix.toEuclideanLin (K₁ - K₀) xk‖ < M then k + 1 else k + t

/-- Initial renewal index $i(0) = 0$. -/
@[simp]
theorem renewalIndex_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    renewalIndex A B K₁ K₀ M t w 0 = 0 := rfl

/-- Step recurrence for `renewalIndex`. -/
theorem renewalIndex_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    renewalIndex A B K₁ K₀ M t w (j + 1) =
      if ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j))‖ < M then
        renewalIndex A B K₁ K₀ M t w j + 1
      else renewalIndex A B K₁ K₀ M t w j + t := rfl

/-- `renewalIndex` strictly increases at every step when `1 ≤ t`. -/
theorem renewalIndex_lt_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    renewalIndex A B K₁ K₀ M t w j < renewalIndex A B K₁ K₀ M t w (j + 1) := by
  rw [renewalIndex_succ]
  split_ifs <;> omega

/-- `renewalIndex` is strictly monotone in `j` when `1 ≤ t`. -/
theorem renewalIndex_strictMono (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    StrictMono (renewalIndex A B K₁ K₀ M t w) :=
  strictMono_nat_of_lt_succ (renewalIndex_lt_succ A B K₁ K₀ M ht w)

/-- Lower bound `j ≤ i(j)` when `1 ≤ t`. -/
theorem le_renewalIndex (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    j ≤ renewalIndex A B K₁ K₀ M t w j :=
  (renewalIndex_strictMono A B K₁ K₀ M ht w).id_le j

/-- Upper bound `i(j) ≤ j * t` when `1 ≤ t`. -/
theorem renewalIndex_le_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    renewalIndex A B K₁ K₀ M t w j ≤ j * t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [renewalIndex_succ]
    split_ifs
    · calc renewalIndex A B K₁ K₀ M t w j + 1
          ≤ j * t + 1 := by omega
        _ ≤ j * t + t := by omega
        _ = (j + 1) * t := by ring
    · calc renewalIndex A B K₁ K₀ M t w j + t
          ≤ j * t + t := by omega
        _ = (j + 1) * t := by ring

/-- `renewalIndex` at step `j` depends only on noise inputs `w s` for `s < renewalIndex ... j`. -/
theorem renewalIndex_eq_of_eq_lt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)} (j : ℕ)
    (hw : ∀ s < renewalIndex A B K₁ K₀ M t w₁ j, w₁ s = w₂ s) :
    renewalIndex A B K₁ K₀ M t w₁ j = renewalIndex A B K₁ K₀ M t w₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt := renewalIndex_lt_succ A B K₁ K₀ M ht w₁ j
    have ih' := ih fun s hs ↦ hw s (hs.trans hlt)
    have hx := switchedState_congr_of_lt A B K₁ K₀ M t
      (w₁ := w₁) (w₂ := w₂) (k := renewalIndex A B K₁ K₀ M t w₁ j)
      (fun s hs ↦ hw s (hs.trans hlt))
    rw [renewalIndex_succ, renewalIndex_succ, ← ih', ← hx]

/-- Truncated $r$-step closed-loop disturbance sum
$\sum_{\tau=0}^{r-1} (A + BK_0)^{r - 1 - \tau} w_{k + \tau}$. -/
noncomputable def blockNoise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k r : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ τ ∈ Finset.range r, Matrix.toEuclideanLin ((A + B * K₀) ^ (r - 1 - τ)) (w (k + τ))

/-- Definitional unfolding of `blockNoise`. -/
theorem blockNoise_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k r : ℕ) :
    blockNoise A B K₀ w k r =
      ∑ τ ∈ Finset.range r, Matrix.toEuclideanLin ((A + B * K₀) ^ (r - 1 - τ)) (w (k + τ)) := rfl

/-- `blockNoise` at `r = 0` is `0`. -/
@[simp]
theorem blockNoise_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockNoise A B K₀ w k 0 = 0 := by
  simp [blockNoise]

/-- One-step recursion for `blockNoise` in `r`. -/
theorem blockNoise_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k r : ℕ) :
    blockNoise A B K₀ w k (r + 1) =
      Matrix.toEuclideanLin (A + B * K₀) (blockNoise A B K₀ w k r) + w (k + r) := by
  simp only [blockNoise, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    toEuclideanLin_one_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ < r := Finset.mem_range.mp hτ
  rw [← toEuclideanLin_mul_apply, ← pow_succ', show r - τ = r - 1 - τ + 1 by omega]

/-- Measurability of `blockNoise A B K₀ w k r` in `w`. -/
theorem measurable_blockNoise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (k r : ℕ) :
    Measurable (fun w ↦ blockNoise A B K₀ w k r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    have h1 : Measurable (fun w ↦ Matrix.toEuclideanLin (A + B * K₀) (blockNoise A B K₀ w k r)) :=
      (measurable_toEuclideanLin (A + B * K₀)).comp ih
    have h2 : Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ w (k + r)) :=
      measurable_pi_apply (k + r)
    have heq : (fun w ↦ blockNoise A B K₀ w k (r + 1)) =
        ((fun w ↦ Matrix.toEuclideanLin (A + B * K₀) (blockNoise A B K₀ w k r)) +
          fun w ↦ w (k + r)) :=
      funext fun w ↦ blockNoise_succ A B K₀ w k r
    rw [heq]
    exact h1.add h2

/-- Transformed state sequence $\tilde{x}_j = x_{i(j)}$. -/
noncomputable def transformedState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) : EuclideanSpace ℝ (Fin n) :=
  switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j)

/-- Definitional unfolding of `transformedState`. -/
theorem transformedState_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    transformedState A B K₁ K₀ M t w j =
      switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j) := rfl

/-- Initial transformed state $\tilde{x}_0 = 0$. -/
@[simp]
theorem transformedState_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    transformedState A B K₁ K₀ M t w 0 = 0 := rfl

/-- Transformed transition matrix $\tilde{A}_j$. -/
noncomputable def transformedMat (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
    A + B * K₁
  else
    (A + B * K₀) ^ t

/-- Definitional unfolding of `transformedMat`. -/
theorem transformedMat_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    transformedMat A B K₁ K₀ M t w j =
      if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
        A + B * K₁
      else
        (A + B * K₀) ^ t := rfl

/-- Transformed noise vector $\tilde{w}_j$. -/
noncomputable def transformedNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let k := renewalIndex A B K₁ K₀ M t w j
  if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
    w k
  else
    blockNoise A B K₀ w k t

/-- Definitional unfolding of `transformedNoise`. -/
theorem transformedNoise_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    transformedNoise A B K₁ K₀ M t w j =
      if ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M then
        w (renewalIndex A B K₁ K₀ M t w j)
      else
        blockNoise A B K₀ w (renewalIndex A B K₁ K₀ M t w j) t := rfl

/-- Inside a triggered fallback block (`ξ_k = 0` and `M ≤ ‖(K₁ - K₀) x_k‖`), for all `1 ≤ r ≤ t`,
`ξ_{k + r} = t - r`, `u_{k + r - 1} = K₀ x_{k + r - 1}`, and
`x_{k + r} = (A + B K₀)^r x_k + blockNoise A B K₀ w k r`. -/
theorem fallback_block_evolution (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (w : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hξ : switchedCounter A B K₁ K₀ M t w k = 0)
    (htrig : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w k)‖) :
    ∀ r ≤ t,
      switchedCounter A B K₁ K₀ M t w (k + r) = (if r = 0 then 0 else t - r) ∧
      switchedState A B K₁ K₀ M t w (k + r) =
        Matrix.toEuclideanLin ((A + B * K₀) ^ r) (switchedState A B K₁ K₀ M t w k) +
          blockNoise A B K₀ w k r ∧
      (∀ τ < r, switchedInput A B K₁ K₀ M t w (k + τ) =
        Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t w (k + τ))) := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨by simpa using hξ, by simp, fun τ hτ ↦ (Nat.not_lt_zero τ hτ).elim⟩
  | succ r ih =>
    obtain ⟨hξr, hxr, hur⟩ := ih (Nat.le_of_succ_le hr)
    have hξr_eq : switchedCounter A B K₁ K₀ M t w (k + r) = if r = 0 then 0 else t - r := hξr
    have hu_kr : switchedInput A B K₁ K₀ M t w (k + r) =
        Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t w (k + r)) := by
      rw [switchedInput]
      by_cases hr0 : r = 0
      · subst hr0
        rw [add_zero, hξ, switchStep_of_zero_ge K₁ K₀ M t htrig]
      · have hpos : 0 < switchedCounter A B K₁ K₀ M t w (k + r) := by
          rw [hξr_eq]; split_ifs; omega
        rw [switchStep_of_pos K₁ K₀ M t _ hpos]
    have hξ_next : switchedCounter A B K₁ K₀ M t w (k + (r + 1)) = t - (r + 1) := by
      rw [← add_assoc, switchedCounter_succ]
      by_cases hr0 : r = 0
      · subst hr0
        rw [add_zero, hξ, switchStep_of_zero_ge K₁ K₀ M t htrig]
      · have hpos : 0 < switchedCounter A B K₁ K₀ M t w (k + r) := by
          rw [hξr_eq]; split_ifs; omega
        rw [switchStep_of_pos K₁ K₀ M t _ hpos, hξr_eq]
        split_ifs
        omega
    have hx_next : switchedState A B K₁ K₀ M t w (k + (r + 1)) =
        Matrix.toEuclideanLin ((A + B * K₀) ^ (r + 1)) (switchedState A B K₁ K₀ M t w k) +
          blockNoise A B K₀ w k (r + 1) := by
      rw [← add_assoc, switchedState_succ, hu_kr, ← toEuclideanLin_mul_apply,
        ← toEuclideanLin_add_apply, hxr, map_add, ← toEuclideanLin_mul_apply, ← pow_succ',
        blockNoise_succ]
      abel
    refine ⟨by simp [hξ_next], hx_next, fun τ hτ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | rfl
    · exact hur τ hlt
    · exact hu_kr

/-- At every renewal index `i(j)`, the dwell counter is `0`. -/
theorem switchedCounter_renewalIndex_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    switchedCounter A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [renewalIndex_succ]
    split_ifs with hlt
    · rw [switchedCounter_succ, ih, switchStep_of_zero_lt K₁ K₀ M t hlt]
    · have hge : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j))‖ := not_lt.mp hlt
      have hfb := (fallback_block_evolution A B K₁ K₀ M w ih hge t le_rfl).1
      rw [hfb]
      split_ifs <;> simp

/-- Transformed state recursion $\tilde{x}_{j+1} = \tilde{A}_j \tilde{x}_j + \tilde{w}_j$. -/
theorem transformedState_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    transformedState A B K₁ K₀ M t w (j + 1) =
      Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t w j)
        (transformedState A B K₁ K₀ M t w j) +
        transformedNoise A B K₁ K₀ M t w j := by
  have hξ := switchedCounter_renewalIndex_eq_zero A B K₁ K₀ M t w j
  by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ < M
  · have hlt' : ‖Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j))‖ < M := hlt
    simp only [transformedState, transformedMat, transformedNoise, renewalIndex_succ, hlt',
      ↓reduceIte]
    rw [switchedState_succ, switchedInput, hξ, switchStep_of_zero_lt K₁ K₀ M t hlt',
      toEuclideanLin_add_apply, toEuclideanLin_mul_apply]
  · have hlt' : ¬‖Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j))‖ < M := hlt
    simp only [transformedState, transformedMat, transformedNoise, renewalIndex_succ, hlt',
      ↓reduceIte]
    exact (fallback_block_evolution A B K₁ K₀ M w hξ (not_lt.mp hlt') t le_rfl).2.1

/-- Every time index `k` lies in a unique renewal block `[i(j), i(j+1))` with `j ≤ k`. -/
theorem exists_renewal_block (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∃ j ≤ k,
      renewalIndex A B K₁ K₀ M t w j ≤ k ∧
      k < renewalIndex A B K₁ K₀ M t w (j + 1) := by
  induction k with
  | zero =>
    exact ⟨0, le_rfl, le_rfl, renewalIndex_lt_succ A B K₁ K₀ M ht w 0⟩
  | succ k ih =>
    obtain ⟨j, hjk, hle, hlt⟩ := ih
    by_cases hlt' : k + 1 < renewalIndex A B K₁ K₀ M t w (j + 1)
    · exact ⟨j, Nat.le_succ_of_le hjk, Nat.le_succ_of_le hle, hlt'⟩
    · have heq : k + 1 = renewalIndex A B K₁ K₀ M t w (j + 1) := by omega
      exact ⟨j + 1, Nat.succ_le_succ hjk, heq.symm.le,
        heq ▸ renewalIndex_lt_succ A B K₁ K₀ M ht w (j + 1)⟩

/-- On any block `i(j) ≤ k < i(j+1)`, either `k = i(j)` or `k - i(j) < t` with fallback active
and `x_k = (A + B K₀)^{k - i(j)} x_{i(j)} + blockNoise A B K₀ w (i(j)) (k - i(j))`. -/
theorem state_in_renewal_block (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (w : ℕ → EuclideanSpace ℝ (Fin n)) {j k : ℕ}
    (hle : renewalIndex A B K₁ K₀ M t w j ≤ k)
    (hlt : k < renewalIndex A B K₁ K₀ M t w (j + 1)) :
    (k = renewalIndex A B K₁ K₀ M t w j) ∨
      (k - renewalIndex A B K₁ K₀ M t w j < t ∧
       M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ ∧
       switchedState A B K₁ K₀ M t w k =
         Matrix.toEuclideanLin ((A + B * K₀) ^ (k - renewalIndex A B K₁ K₀ M t w j))
           (transformedState A B K₁ K₀ M t w j) +
           blockNoise A B K₀ w (renewalIndex A B K₁ K₀ M t w j)
             (k - renewalIndex A B K₁ K₀ M t w j)) := by
  by_cases heq : k = renewalIndex A B K₁ K₀ M t w j
  · exact Or.inl heq
  · right
    rw [renewalIndex_succ] at hlt
    split_ifs at hlt with htrig
    · omega
    · have hge : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) (transformedState A B K₁ K₀ M t w j)‖ :=
        not_lt.mp htrig
      have hξ := switchedCounter_renewalIndex_eq_zero A B K₁ K₀ M t w j
      set r := k - renewalIndex A B K₁ K₀ M t w j
      have hr_lt : r < t := by omega
      have hfb := (fallback_block_evolution A B K₁ K₀ M w hξ hge r hr_lt.le).2.1
      have hkr : renewalIndex A B K₁ K₀ M t w j + r = k := Nat.add_sub_of_le hle
      rw [hkr] at hfb
      exact ⟨hr_lt, hge, hfb⟩

/-- If `switchedInput ... k ≠ K₁ x_k`, then there exist `τ < t` with `τ ≤ k` and `j ≤ k` such
that `i(j) = k - τ` and `M ≤ ‖(K₁ - K₀) x_{k - τ}‖`. -/
theorem switchedInput_ne_K₁_imp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (w : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hne : switchedInput A B K₁ K₀ M t w k ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t w k)) :
    ∃ τ < t, ∃ _ : τ ≤ k, ∃ j ≤ k,
      renewalIndex A B K₁ K₀ M t w j = k - τ ∧
      M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w (k - τ))‖ := by
  obtain ⟨j, hjk, hle, hlt⟩ := exists_renewal_block A B K₁ K₀ M ht w k
  have hξ := switchedCounter_renewalIndex_eq_zero A B K₁ K₀ M t w j
  rw [renewalIndex_succ] at hlt
  split_ifs at hlt with htrig
  · have hkeq : k = renewalIndex A B K₁ K₀ M t w j := by omega
    subst hkeq
    rw [switchedInput, hξ, switchStep_of_zero_lt K₁ K₀ M t htrig] at hne
    exact (hne rfl).elim
  · have hge : M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t w (renewalIndex A B K₁ K₀ M t w j))‖ := not_lt.mp htrig
    refine ⟨k - renewalIndex A B K₁ K₀ M t w j, by omega, Nat.sub_le k _, j, hjk, ?_, ?_⟩
    · omega
    · have heq : k - (k - renewalIndex A B K₁ K₀ M t w j) = renewalIndex A B K₁ K₀ M t w j := by
        omega
      rwa [heq]

end SwitchedSystem

end Papers.arxiv_2210_14595
