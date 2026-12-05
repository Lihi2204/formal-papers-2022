module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2210_14445.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Bifurcation Regimes for `μ < 0` in `Q_4`

This module formalizes Section 3 (`\S\ref{sec:muNegative}`) of Fatoyinbo and Simpson
(`arXiv:2210.14445v1`) for the border-collision normal form `\eqref{eq:bcnf}` with `μ < 0` and
`(δ_L, δ_R) ∈ Q_4`:

- Vertical red fixed-point stability strip `-δ_L - 1 < τ_L < δ_L + 1` (`δ_L < 1`) and unit-circle
  complex-conjugate eigenvalues on `δ_L = 1` (`-2 < τ_L < 2`).
- Period-2 `LR`-cycle cyan stability region, exact `+1`/`-1` boundary characterizations, and
  impossibility below `γ_2` (`δ_R < -1 / δ_L`).
- Seven-subset partition `(i)`–`(vii)` of `Q_4`, ordering of `γ_2` and `γ_3`, instability of the
  `LRR`-cycle below `γ_3` (`det(A_L A_R^2) > 1`), and Farey period-adding mediant bounds.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 3 (`\S\ref{sec:muNegative}`, lines 375–652) and Section 3.3
  (`lines 631–635`).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Matrix Polynomial Real

/-! ### Section 3.1–3.2: Fixed-Point Strip and `LR`-Cycle Stability for `μ < 0` -/

/-- A point `z` is an admissible Schur-stable fixed point of `bcnfMap τL δL τR δR μ` if it is a
fixed point and the Jacobian matrix of its active half-plane piece is Schur-stable. -/
def isAdmissibleSchurFixedPt (τL δL τR δR μ : ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt (bcnfMap τL δL τR δR μ) z ∧
    IsSchurMatrix2 (if z.1 ≤ 0 then leftPieceMatrix τL δL else rightPieceMatrix τR δR)

lemma isAdmissibleSchurFixedPt_def (τL δL τR δR μ : ℝ) (z : ℝ × ℝ) :
    isAdmissibleSchurFixedPt τL δL τR δR μ z =
      (Function.IsFixedPt (bcnfMap τL δL τR δR μ) z ∧
        IsSchurMatrix2 (if z.1 ≤ 0 then leftPieceMatrix τL δL else rightPieceMatrix τR δR)) := by
  delta isAdmissibleSchurFixedPt; rfl

/-- For `μ < 0` and `(δ_L, δ_R) ∈ Q_4`, `bcnfMap` admits an admissible Schur-stable fixed point
if and only if `δ_L < 1` and `-δ_L - 1 < τ_L < δ_L + 1` (the vertical red strip). -/
theorem exists_admissibleSchurFixedPt_neg_mu_iff {τL δL τR δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (hμ : μ < 0) :
    (∃ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL δL τR δR μ z) ↔
      δL < 1 ∧ -δL - 1 < τL ∧ τL < δL + 1 := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, _⟩
  constructor
  · rintro ⟨⟨x, y⟩, hfix, hschur⟩
    rw [isSchurMatrix2_iff_trace_det] at hschur
    by_cases hx : x ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), det_leftPieceMatrix, trace_leftPieceMatrix,
        abs_of_pos hδL, abs_lt] at hschur
      exact ⟨hschur.1, by linarith [hschur.2.1], by linarith [hschur.2.2]⟩
    · push Not at hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)), det_rightPieceMatrix,
        trace_rightPieceMatrix, abs_lt, abs_lt] at hschur
      rw [Function.IsFixedPt, bcnfMap_of_pos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hpos : 0 < 1 - τR + δR := by linarith [hschur.2.2]
      have hmul : (1 - τR + δR) * x = μ := by linarith [hfix.1, hfix.2]
      nlinarith
  · rintro ⟨hδL1, hτL_lo, hτL_hi⟩
    have hden : 0 < 1 - τL + δL := by linarith
    have hx : μ / (1 - τL + δL) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hμ) (le_of_lt hden)
    refine ⟨(μ / (1 - τL + δL), -δL * μ / (1 - τL + δL)), ?_, ?_⟩
    · rw [Function.IsFixedPt, bcnfMap_of_nonpos τL δL τR δR μ hx, Prod.mk.injEq]
      exact ⟨by field_simp [ne_of_gt hden]; ring, by ring⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), isSchurMatrix2_iff_trace_det,
        det_leftPieceMatrix, trace_leftPieceMatrix, abs_of_pos hδL, abs_lt]
      exact ⟨hδL1, by linarith, by linarith⟩

/-- In the vertical red strip `δ_L < 1`, `-δ_L - 1 < τ_L < δ_L + 1` with `μ < 0`, the unique
admissible Schur-stable fixed point is `(μ / (1 - τ_L + δ_L), -δ_L μ / (1 - τ_L + δ_L))`. -/
theorem unique_admissibleSchurFixedPt_neg_mu {τL δL τR δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (hμ : μ < 0)
    (hδL1 : δL < 1) (hτL_lo : -δL - 1 < τL) (hτL_hi : τL < δL + 1) :
    let z₀ : ℝ × ℝ := (μ / (1 - τL + δL), -δL * μ / (1 - τL + δL))
    z₀.1 < 0 ∧ isAdmissibleSchurFixedPt τL δL τR δR μ z₀ ∧
      ∀ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL δL τR δR μ z → z = z₀ := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, _⟩
  have hden : 0 < 1 - τL + δL := by linarith
  let z₀ : ℝ × ℝ := (μ / (1 - τL + δL), -δL * μ / (1 - τL + δL))
  have hx0 : z₀.1 < 0 := div_neg_of_neg_of_pos hμ hden
  refine ⟨hx0, ⟨?_, ?_⟩, ?_⟩
  · rw [Function.IsFixedPt, bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt hx0), Prod.mk.injEq]
    dsimp only [z₀]; exact ⟨by field_simp [ne_of_gt hden]; ring, by ring⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hx0) h), isSchurMatrix2_iff_trace_det,
      det_leftPieceMatrix, trace_leftPieceMatrix, abs_of_pos hδL, abs_lt]
    exact ⟨hδL1, by linarith, by linarith⟩
  · rintro ⟨x, y⟩ ⟨hfix, hschur⟩
    by_cases hx : x ≤ 0
    · rw [Function.IsFixedPt, bcnfMap_of_nonpos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hx_eq : x = μ / (1 - τL + δL) := by
        rw [eq_div_iff (ne_of_gt hden)]; linarith [hfix.1, hfix.2]
      rw [Prod.mk.injEq]; exact ⟨hx_eq, by rw [← hfix.2, hx_eq]; ring⟩
    · push Not at hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)), isSchurMatrix2_iff_trace_det,
        det_rightPieceMatrix, trace_rightPieceMatrix, abs_lt, abs_lt] at hschur
      rw [Function.IsFixedPt, bcnfMap_of_pos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hpos : 0 < 1 - τR + δR := by linarith [hschur.2.2]
      have hmul : (1 - τR + δR) * x = μ := by linarith [hfix.1, hfix.2]
      exfalso; nlinarith

/-- On the left boundary `τ_L = -δ_L - 1` of the red strip, `A_L` has eigenvalue `-1`. -/
theorem leftPieceMatrix_hasEigenvalue_neg_one_at_left_strip (δL : ℝ) :
    ((leftPieceMatrix (-δL - 1) δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) := by
  rw [hasEigenvalue_neg_one_iff_trace_det, trace_leftPieceMatrix, det_leftPieceMatrix]; ring

/-- On the boundary `δ_L = 1` with `-2 < τ_L < 2`, the left half-map matrix `A_L` has a pair of
non-real complex-conjugate eigenvalues on the unit circle (`‖λ‖ = 1`, `λ.im ≠ 0`,
`λ.re = τ_L / 2`). (Note: `NoninvertibleBCNF1.tex` line 478 refers to these non-real
unit-circle eigenvalues loosely as "purely imaginary"; `λ.re = 0` holds iff `τ_L = 0`.) -/
theorem leftPieceMatrix_det_one_unit_circle_eigenvalues {τL : ℝ} (hlo : -2 < τL) (hhi : τL < 2) :
    (∃ lam : ℂ,
      ((leftPieceMatrix τL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot lam ∧
        ‖lam‖ = 1 ∧ 0 < lam.im ∧ lam.re = τL / 2) ∧
    (∀ lam : ℂ,
      ((leftPieceMatrix τL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot lam →
        ‖lam‖ = 1 ∧ lam.im ≠ 0 ∧ lam.re = τL / 2) := by
  have hchar : ∀ lam : ℂ,
      ((leftPieceMatrix τL 1).map (algebraMap ℝ ℂ)).charpoly.IsRoot lam ↔
        lam ^ 2 - (τL : ℂ) * lam + 1 = 0 := by
    intro lam
    have hpoly : ((leftPieceMatrix τL 1).map (algebraMap ℝ ℂ)).charpoly =
        Polynomial.X ^ 2 - Polynomial.C (τL : ℂ) * Polynomial.X + 1 := by
      simp [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix]
      ring
    rw [Polynomial.IsRoot, hpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  have hdisc : 0 < 1 - (τL / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - (τL / 2) ^ 2) ^ 2 = 1 - (τL / 2) ^ 2 := Real.sq_sqrt hdisc.le
  let lam0 : ℂ := ⟨τL / 2, Real.sqrt (1 - (τL / 2) ^ 2)⟩
  have hnorm_sq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 → ‖z‖ = 1 := by
    intro z hz
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  constructor
  · refine ⟨lam0, (hchar lam0).mpr ?_, hnorm_sq lam0 ?_, Real.sqrt_pos.mpr hdisc, rfl⟩
    · have hmul_sq : Real.sqrt (1 - (τL / 2) ^ 2) * Real.sqrt (1 - (τL / 2) ^ 2) =
          1 - (τL / 2) ^ 2 := Real.mul_self_sqrt hdisc.le
      rw [sq]
      apply Complex.ext
      · simp only [lam0, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.zero_re]
        linarith
      · simp only [lam0, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, Complex.zero_im]
        ring
    · dsimp only [lam0]; linarith [hsq]
  · intro lam hlam
    have heq := (hchar lam).mp hlam
    have hre : lam.re ^ 2 - lam.im ^ 2 - τL * lam.re + 1 = 0 := by
      have := congrArg Complex.re heq
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.zero_re] at this
      linarith
    have him : 2 * lam.re * lam.im - τL * lam.im = 0 := by
      have := congrArg Complex.im heq
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, Complex.zero_im] at this
      linarith
    have him_ne : lam.im ≠ 0 := by
      intro him0
      rw [him0] at hre
      have : (2 * lam.re - τL) ^ 2 = τL ^ 2 - 4 := by linarith
      nlinarith [sq_nonneg (2 * lam.re - τL)]
    have hfac : (2 * lam.re - τL) * lam.im = 0 := by linarith
    have hre_eq : lam.re = τL / 2 := by
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · exact absurd h him_ne
    have hns : lam.re ^ 2 + lam.im ^ 2 = 1 := by
      rw [hre_eq] at hre ⊢
      linarith
    exact ⟨hnorm_sq lam hns, him_ne, hre_eq⟩

/-- Trace of the period-2 `LR` monodromy matrix `A_R A_L`. -/
@[simp]
theorem trace_rightPiece_mul_leftPiece (τL δL τR δR : ℝ) :
    Matrix.trace (rightPieceMatrix τR δR * leftPieceMatrix τL δL) = τL * τR - δL - δR := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Determinant of the period-2 `LR` monodromy matrix `A_R A_L`. -/
theorem det_rightPiece_mul_leftPiece (τL δL τR δR : ℝ) :
    Matrix.det (rightPieceMatrix τR δR * leftPieceMatrix τL δL) = δL * δR := by
  simp [Matrix.det_fin_two]; ring

/-- For `τ_L ≠ 0`, `A_R A_L` has eigenvalue `+1` iff `τ_R = (1 + δ_L)(1 + δ_R) / τ_L`
(the lower cyan boundary in Section 3.2 and the codimension-2 boundary in Section 5). -/
theorem lrCycle_eigenvalue_one_iff {τL δL τR δR : ℝ} (hτL : τL ≠ 0) :
    ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ↔
      τR = (1 + δL) * (1 + δR) / τL := by
  rw [hasEigenvalue_one_iff_trace_det, trace_rightPiece_mul_leftPiece,
    det_rightPiece_mul_leftPiece, eq_div_iff hτL]
  have hexp : (1 + δL) * (1 + δR) = 1 + δL + δR + δL * δR := by ring
  constructor <;> intro h <;> linarith

/-- For `τ_L ≠ 0`, `A_R A_L` has eigenvalue `-1` iff `τ_R = (δ_L - 1)(1 - δ_R) / τ_L`
(the upper cyan boundary in Section 3.2). -/
theorem lrCycle_eigenvalue_neg_one_iff {τL δL τR δR : ℝ} (hτL : τL ≠ 0) :
    ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) ↔
      τR = (δL - 1) * (1 - δR) / τL := by
  rw [hasEigenvalue_neg_one_iff_trace_det, trace_rightPiece_mul_leftPiece,
    det_rightPiece_mul_leftPiece, eq_div_iff hτL]
  have hexp : (δL - 1) * (1 - δR) = δL - δL * δR - 1 + δR := by ring
  constructor <;> intro h <;> linarith

/-- Below `γ_2` (`δ_R < -1 / δ_L`), `det(A_R A_L) < -1`, so no `LR`-cycle can be Schur-stable. -/
theorem not_isSchurMatrix2_lr_below_gammaTwo {τL δL τR δR : ℝ}
    (hδL : 0 < δL) (hbelow : δR < gammaTwoCurve δL) :
    ¬ IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) := by
  rw [gammaTwoCurve_def, lt_div_iff₀ hδL] at hbelow
  rw [isSchurMatrix2_iff_trace_det, det_rightPiece_mul_leftPiece]
  rintro ⟨hdet, _⟩; rw [abs_lt] at hdet; linarith

/-- Above `γ_2` (`γ_2(δ_L) < δ_R`) in `Q_4` with `τ_L < 0`, `A_R A_L` is Schur-stable iff `τ_R` lies
strictly between `(1 + δ_L)(1 + δ_R) / τ_L` and `(δ_L - 1)(1 - δ_R) / τ_L`. -/
theorem isSchurMatrix2_lr_iff_above_gammaTwo {τL δL τR δR : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (habove : gammaTwoCurve δL < δR) (hτL : τL < 0) :
    IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ↔
      (1 + δL) * (1 + δR) / τL < τR ∧ τR < (δL - 1) * (1 - δR) / τL := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, hδR⟩
  rw [gammaTwoCurve_def, div_lt_iff₀ hδL] at habove
  rw [isSchurMatrix2_iff_trace_det, det_rightPiece_mul_leftPiece, trace_rightPiece_mul_leftPiece]
  have hdet_lt : |δL * δR| < 1 := by rw [abs_lt]; exact ⟨by linarith, by nlinarith⟩
  rw [abs_lt (a := τL * τR - δL - δR), div_lt_iff_of_neg hτL, lt_div_iff_of_neg hτL]
  constructor
  · rintro ⟨_, htr_lo, htr_hi⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨hdet_lt, by nlinarith, by nlinarith⟩

/-- On the lower cyan boundary `τ_R = (1 + δ_L)(1 + δ_R) / τ_L`, `A_R A_L` has eigenvalue `+1`. -/
theorem lr_boundary_hasEigenvalue_one {τL δL δR : ℝ} (hτL : τL ≠ 0) :
    let τR := (1 + δL) * (1 + δR) / τL
    ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 :=
  (lrCycle_eigenvalue_one_iff hτL).mpr rfl

/-- On the upper cyan boundary `τ_R = (δ_L - 1)(1 - δ_R) / τ_L`, `A_R A_L` has eigenvalue `-1`. -/
theorem lr_boundary_hasEigenvalue_neg_one {τL δL δR : ℝ} (hτL : τL ≠ 0) :
    let τR := (δL - 1) * (1 - δR) / τL
    ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) :=
  (lrCycle_eigenvalue_neg_one_iff hτL).mpr rfl

/-- Whenever `(δ_L, δ_R) ∈ Q_4` lies above `γ_2` and `μ < 0`, there exist parameters `(τ_L, τ_R)`
for which `bcnfMap` has a strictly admissible (`x_0 < 0 < x_1`), Schur-stable `LR`-cycle. -/
theorem exists_admissibleSchurLRCycle_of_above_gammaTwo {δL δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (habove : gammaTwoCurve δL < δR) (hμ : μ < 0) :
    ∃ τL τR : ℝ, ∃ z₀ z₁ : ℝ × ℝ,
      z₀.1 < 0 ∧ 0 < z₁.1 ∧
        bcnfMap τL δL τR δR μ z₀ = z₁ ∧ bcnfMap τL δL τR δR μ z₁ = z₀ ∧
        IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, hδR⟩
  rw [gammaTwoCurve_def, div_lt_iff₀ hδL] at habove
  have hΔ : 0 < 1 + δL * δR := by linarith
  have hΔ_lt : δL * δR < 0 := by nlinarith
  let s : ℝ := if 0 ≤ 1 + δR then (1 + δL * δR) / (4 * (1 + δR) + 1)
    else (1 + δL * δR) / (-(1 + δR))
  have hs_pos : 0 < s := by
    dsimp only [s]; split_ifs with h1; · positivity
    · push Not at h1; exact div_pos hΔ (by linarith)
  have hs_bound : -(3 / 2 : ℝ) * (1 + δL * δR) < s * (1 + δR) ∧
      s * (1 + δR) < (1 / 2 : ℝ) * (1 + δL * δR) := by
    dsimp only [s]; split_ifs with h1
    · have hden : 0 < 4 * (1 + δR) + 1 := by linarith
      have hmul : (1 + δL * δR) / (4 * (1 + δR) + 1) * (1 + δR) <
          (1 / 2 : ℝ) * (1 + δL * δR) := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
      have hnn : 0 ≤ (1 + δL * δR) / (4 * (1 + δR) + 1) * (1 + δR) :=
        mul_nonneg (div_nonneg (le_of_lt hΔ) (le_of_lt hden)) h1
      exact ⟨by linarith, hmul⟩
    · push Not at h1
      have heq : (1 + δL * δR) / (-(1 + δR)) * (1 + δR) = -(1 + δL * δR) := by
        field_simp [show -(1 + δR) ≠ 0 by linarith, show 1 + δR ≠ 0 by linarith]
      rw [heq]; exact ⟨by linarith, by linarith⟩
  let τL : ℝ := -1 - δL - s
  have h1δLs : 0 < 1 + δL + s := by linarith
  let ε : ℝ := (1 + δL * δR) / (2 * (1 + δL + s))
  have hε_pos : 0 < ε := by positivity
  let τR : ℝ := ε - 1 - δR
  have htr_id : τL * τR - δL - δR = (1 + δL * δR) / 2 + s * (1 + δR) := by
    dsimp only [τL, τR, ε]; field_simp [ne_of_gt h1δLs]; ring
  have hschur : IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) := by
    rw [isSchurMatrix2_iff_trace_det, det_rightPiece_mul_leftPiece, trace_rightPiece_mul_leftPiece]
    refine ⟨by rw [abs_lt]; exact ⟨by linarith, by linarith⟩, ?_⟩
    rw [htr_id, abs_lt]; exact ⟨by linarith [hs_bound.1], by linarith [hs_bound.2]⟩
  let D : ℝ := (1 + δL) * (1 + δR) - τL * τR
  have hD_pos : 0 < D := by
    have : D = 1 + δL * δR - (τL * τR - δL - δR) := by dsimp only [D]; ring
    linarith [hs_bound.1]
  have hD' : D ≠ 0 := ne_of_gt hD_pos
  let x₀ : ℝ := μ * (1 + δR + τR) / D
  let x₁ : ℝ := μ * (1 + δL + τL) / D
  have hx₀ : x₀ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ (by dsimp only [τR]; linarith)) hD_pos
  have hx₁ : 0 < x₁ := div_pos
    (mul_pos_of_neg_of_neg hμ (by dsimp only [τL]; linarith)) hD_pos
  refine ⟨τL, τR, (x₀, -δR * x₁), (x₁, -δL * x₀), hx₀, hx₁, ?_, ?_, hschur⟩
  · rw [bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt hx₀), Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    calc τL * x₀ + (-δR * x₁) + μ
        = (τL * (μ * (1 + δR + τR)) + -δR * (μ * (1 + δL + τL)) + μ * D) / D := by
          dsimp only [x₀, x₁]; field_simp [hD']
      _ = x₁ := by dsimp only [x₁, D]; congr 1; ring
  · rw [bcnfMap_of_pos τL δL τR δR μ hx₁, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    calc τR * x₁ + (-δL * x₀) + μ
        = (τR * (μ * (1 + δL + τL)) + -δL * (μ * (1 + δR + τR)) + μ * D) / D := by
          dsimp only [x₀, x₁]; field_simp [hD']
      _ = x₀ := by dsimp only [x₀, D]; congr 1; ring

/-! ### Section 3.2–3.3: Seven Subsets `(i)`–`(vii)`, `LRR` Instability, and Farey Addition -/

/-- The seven subsets `(i)`–`(vii)` partitioning the fourth quadrant `Q_4` in Fig. 2
(`a1.pdf`, lines 389–395 and 451–585) according to the curves `δ_L = 1`, `γ_2`, `γ_3`, and `ζ_3`. -/
inductive Q4Subset
  | i | ii | iii | iv | v | vi | vii
  deriving DecidableEq, Repr

/-- Membership predicate `p ∈ subset s` for `p = (δ_L, δ_R) ∈ Q_4`. -/
def inQ4Subset (s : Q4Subset) (p : ℝ × ℝ) : Prop :=
  let δL := p.1
  let δR := p.2
  match s with
  | .i => 0 < δL ∧ δL < 1 ∧ -1 < δR ∧ δR < 0 ∧ 0 < zetaThreeDiscriminant δL δR
  | .ii => 1 < δL ∧ gammaTwoCurve δL < δR ∧ δR < 0
  | .iii => 1 < δL ∧ gammaThreeCurve δL < δR ∧ δR < gammaTwoCurve δL
  | .iv => 1 < δL ∧ δR < gammaThreeCurve δL
  | .v => 0 < δL ∧ δL < 1 ∧ δR < gammaTwoCurve δL
  | .vi => 0 < δL ∧ δL < 1 ∧ gammaTwoCurve δL < δR ∧ δR < gammaThreeCurve δL
  | .vii => 0 < δL ∧ δL < 1 ∧ gammaThreeCurve δL < δR ∧ δR < 0 ∧ zetaThreeDiscriminant δL δR < 0

@[simp]
theorem inQ4Subset_i_iff (p : ℝ × ℝ) :
    inQ4Subset .i p ↔
      0 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 0 ∧ 0 < zetaThreeDiscriminant p.1 p.2 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_ii_iff (p : ℝ × ℝ) :
    inQ4Subset .ii p ↔ 1 < p.1 ∧ gammaTwoCurve p.1 < p.2 ∧ p.2 < 0 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_iii_iff (p : ℝ × ℝ) :
    inQ4Subset .iii p ↔ 1 < p.1 ∧ gammaThreeCurve p.1 < p.2 ∧ p.2 < gammaTwoCurve p.1 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_iv_iff (p : ℝ × ℝ) :
    inQ4Subset .iv p ↔ 1 < p.1 ∧ p.2 < gammaThreeCurve p.1 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_v_iff (p : ℝ × ℝ) :
    inQ4Subset .v p ↔ 0 < p.1 ∧ p.1 < 1 ∧ p.2 < gammaTwoCurve p.1 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_vi_iff (p : ℝ × ℝ) :
    inQ4Subset .vi p ↔
      0 < p.1 ∧ p.1 < 1 ∧ gammaTwoCurve p.1 < p.2 ∧ p.2 < gammaThreeCurve p.1 := by
  delta inQ4Subset; rfl

@[simp]
theorem inQ4Subset_vii_iff (p : ℝ × ℝ) :
    inQ4Subset .vii p ↔
      0 < p.1 ∧ p.1 < 1 ∧ gammaThreeCurve p.1 < p.2 ∧ p.2 < 0 ∧
        zetaThreeDiscriminant p.1 p.2 < 0 := by
  delta inQ4Subset; rfl

/-- The curve `γ_2` passes through the common junction point `(1, -1)`. -/
@[simp]
theorem gammaTwoCurve_one : gammaTwoCurve 1 = -1 := by rw [gammaTwoCurve_def]; norm_num

/-- The curve `γ_3` passes through the common junction point `(1, -1)`. -/
@[simp]
theorem gammaThreeCurve_one : gammaThreeCurve 1 = -1 := by
  rw [gammaThreeCurve_def, Real.sqrt_one]; norm_num

/-- For `0 < δ_L < 1`, the curves satisfy `γ_2(δ_L) < γ_3(δ_L) < -1`. -/
theorem gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one {δL : ℝ} (h0 : 0 < δL) (h1 : δL < 1) :
    gammaTwoCurve δL < gammaThreeCurve δL ∧ gammaThreeCurve δL < -1 := by
  rw [gammaTwoCurve_def, gammaThreeCurve_def]
  let s := Real.sqrt δL
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hsq : s ^ 2 = δL := Real.sq_sqrt (le_of_lt h0)
  have hs1 : s < 1 := by by_contra hge; push Not at hge; nlinarith
  have hssq : δL < s := by rw [← hsq]; nlinarith
  exact ⟨by rw [div_lt_div_iff₀ h0 hs0]; nlinarith, by rw [div_lt_iff₀ hs0]; linarith⟩

/-- For `1 < δ_L`, the curves satisfy `-1 < γ_3(δ_L) < γ_2(δ_L) < 0`. -/
theorem neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve {δL : ℝ} (h1 : 1 < δL) :
    -1 < gammaThreeCurve δL ∧ gammaThreeCurve δL < gammaTwoCurve δL ∧ gammaTwoCurve δL < 0 := by
  rw [gammaTwoCurve_def, gammaThreeCurve_def]
  have h0 : 0 < δL := by linarith
  let s := Real.sqrt δL
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hsq : s ^ 2 = δL := Real.sq_sqrt (le_of_lt h0)
  have hs1 : 1 < s := by by_contra hle; push Not at hle; nlinarith
  have hssq : s < δL := by rw [← hsq]; nlinarith
  exact ⟨by rw [lt_div_iff₀ hs0]; linarith, by rw [div_lt_div_iff₀ hs0 h0]; nlinarith,
    div_neg_of_neg_of_pos (by norm_num) h0⟩

/-- Every subset `(i)`–`(vii)` is contained in `Q_4`. -/
theorem inQ4Subset_subset_fourthQuadrant (s : Q4Subset) {p : ℝ × ℝ} (hp : inQ4Subset s p) :
    p ∈ fourthQuadrant := by
  rw [mem_fourthQuadrant_iff]
  cases s <;> dsimp only [inQ4Subset] at hp
  · exact ⟨hp.1, hp.2.2.2.1⟩
  · exact ⟨by linarith [hp.1], hp.2.2⟩
  · have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve hp.1
    exact ⟨by linarith [hp.1], by linarith [hp.2.2, hord.2.2]⟩
  · have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve hp.1
    exact ⟨by linarith [hp.1], by linarith [hp.2, hord.2.1, hord.2.2]⟩
  · have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one hp.1 hp.2.1
    exact ⟨hp.1, by linarith [hp.2.2, hord.1, hord.2]⟩
  · have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one hp.1 hp.2.1
    exact ⟨hp.1, by linarith [hp.2.2.2, hord.2]⟩
  · exact ⟨hp.1, hp.2.2.2.1⟩

/-- The seven subsets `(i)`–`(vii)` of `Q_4` are pairwise disjoint. -/
theorem inQ4Subset_disjoint {s₁ s₂ : Q4Subset} (hne : s₁ ≠ s₂) {p : ℝ × ℝ} :
    ¬ (inQ4Subset s₁ p ∧ inQ4Subset s₂ p) := by
  rintro ⟨h1, h2⟩
  cases s₁ <;> cases s₂ <;> dsimp only [inQ4Subset] at h1 h2
  all_goals try exact hne rfl
  all_goals
    first
    | linarith
    | have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one h1.1 h1.2.1; linarith
    | have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve h1.1; linarith

/-- For `μ < 0`, a subset `s` of `Q_4` admits a vertical red strip (Schur-stable fixed point)
if and only if `s` is one of `(i)`, `(v)`, `(vi)`, or `(vii)`. -/
theorem exists_admissibleSchurFixedPt_inQ4Subset_iff {s : Q4Subset} {p : ℝ × ℝ}
    (hp : inQ4Subset s p) {μ : ℝ} (hμ : μ < 0) :
    (∃ τL τR : ℝ, ∃ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL p.1 τR p.2 μ z) ↔
      s = .i ∨ s = .v ∨ s = .vi ∨ s = .vii := by
  have hq := inQ4Subset_subset_fourthQuadrant s hp
  constructor
  · rintro ⟨τL, τR, z, hz⟩
    have hδL1 : p.1 < 1 := ((exists_admissibleSchurFixedPt_neg_mu_iff hq hμ).mp ⟨z, hz⟩).1
    cases s <;> dsimp only [inQ4Subset] at hp
    · exact Or.inl rfl
    · linarith
    · linarith
    · linarith
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    all_goals
      dsimp only [inQ4Subset] at hp
      exact ⟨0, 0, (exists_admissibleSchurFixedPt_neg_mu_iff hq hμ).mpr
        ⟨hp.2.1, by linarith [hp.1], by linarith [hp.1]⟩⟩

/-- For `μ < 0`, a subset `s` of `Q_4` admits a cyan region (strictly admissible Schur-stable
`LR`-cycle) if and only if `s` is one of `(i)`, `(ii)`, `(vi)`, or `(vii)`. -/
theorem exists_admissibleSchurLRCycle_inQ4Subset_iff {s : Q4Subset} {p : ℝ × ℝ}
    (hp : inQ4Subset s p) {μ : ℝ} (hμ : μ < 0) :
    (∃ τL τR : ℝ, ∃ z₀ z₁ : ℝ × ℝ,
      z₀.1 < 0 ∧ 0 < z₁.1 ∧
        bcnfMap τL p.1 τR p.2 μ z₀ = z₁ ∧ bcnfMap τL p.1 τR p.2 μ z₁ = z₀ ∧
        IsSchurMatrix2 (rightPieceMatrix τR p.2 * leftPieceMatrix τL p.1)) ↔
      s = .i ∨ s = .ii ∨ s = .vi ∨ s = .vii := by
  have hq := inQ4Subset_subset_fourthQuadrant s hp
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, _⟩
  constructor
  · rintro ⟨τL, τR, _, _, _, _, _, _, hschur⟩
    cases s <;> dsimp only [inQ4Subset] at hp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hschur (not_isSchurMatrix2_lr_below_gammaTwo hδL hp.2.2)
    · have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve hp.1
      exact absurd hschur
        (not_isSchurMatrix2_lr_below_gammaTwo hδL (by linarith [hp.2, hord.2.1]))
    · exact absurd hschur (not_isSchurMatrix2_lr_below_gammaTwo hδL hp.2.2)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · dsimp only [inQ4Subset] at hp
      have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one hp.1 hp.2.1
      exact exists_admissibleSchurLRCycle_of_above_gammaTwo hq
        (by linarith [hp.2.2.1, hord.1, hord.2]) hμ
    · dsimp only [inQ4Subset] at hp
      exact exists_admissibleSchurLRCycle_of_above_gammaTwo hq hp.2.1 hμ
    · dsimp only [inQ4Subset] at hp
      exact exists_admissibleSchurLRCycle_of_above_gammaTwo hq hp.2.2.1 hμ
    · dsimp only [inQ4Subset] at hp
      have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one hp.1 hp.2.1
      exact exists_admissibleSchurLRCycle_of_above_gammaTwo hq
        (by linarith [hp.2.2.1, hord.1, hord.2]) hμ

/-- Trace of the `LRR`-cycle monodromy matrix `M = A_L A_R^2`. -/
@[simp]
theorem trace_leftPiece_mul_rightPiece_sq (τL δL τR δR : ℝ) :
    Matrix.trace (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) =
      τL * (τR ^ 2 - δR) - τR * (δL + δR) := by
  rw [sq]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Determinant of the `LRR`-cycle monodromy matrix `M = A_L A_R^2`. -/
theorem det_leftPiece_mul_rightPiece_sq (τL δL τR δR : ℝ) :
    Matrix.det (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) = δL * δR ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_pow, det_leftPieceMatrix, det_rightPieceMatrix]

/-- Below `γ_3` (`δ_R < -1 / √δ_L`), `det(A_L A_R^2) = δ_L δ_R^2 > 1`, so no `LRR`-cycle can be
Schur-stable (covering subsets `(iv)`, `(v)`, and `(vi)` in Section 3.2, lines 532–533, 580). -/
theorem not_isSchurMatrix2_lrr_below_gammaThree {τL δL τR δR : ℝ}
    (hδL : 0 < δL) (hbelow : δR < gammaThreeCurve δL) :
    ¬ IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
  rw [gammaThreeCurve_def] at hbelow
  have hs0 : 0 < Real.sqrt δL := Real.sqrt_pos.mpr hδL
  have hneg : 1 / Real.sqrt δL < -δR := by
    have : δR < -(1 / Real.sqrt δL) := by
      linarith [show -1 / Real.sqrt δL = -(1 / Real.sqrt δL) by ring]
    linarith
  have hsq : (1 / Real.sqrt δL) ^ 2 < (-δR) ^ 2 := by
    have hpos : 0 < 1 / Real.sqrt δL := one_div_pos.mpr hs0
    nlinarith
  have hinv : (1 / Real.sqrt δL) ^ 2 = 1 / δL := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hδL)]
  rw [hinv] at hsq
  have hdet_gt : 1 < δL * δR ^ 2 := by
    have h1 : 1 / δL < δR ^ 2 := by linarith [show (-δR) ^ 2 = δR ^ 2 by ring]
    have h2 := (div_lt_iff₀ hδL).mp h1
    linarith
  rw [isSchurMatrix2_iff_trace_det, det_leftPiece_mul_rightPiece_sq, abs_lt]
  rintro ⟨⟨_, hdet⟩, _⟩
  linarith

/-- Farey unimodularity between the left parent `(m_1, p_1)` and the mediant
`(m_1 + m_2, p_1 + p_2)` (`\S 3.3`, lines 631–635). -/
private lemma farey_unimodular_left (m₁ p₁ m₂ p₂ : ℤ) :
    m₁ * (p₁ + p₂) - (m₁ + m₂) * p₁ = m₁ * p₂ - m₂ * p₁ := by ring

/-- Farey unimodularity between the mediant `(m_1 + m_2, p_1 + p_2)` and the right parent
`(m_2, p_2)` (`\S 3.3`, lines 631–635). -/
private lemma farey_unimodular_right (m₁ p₁ m₂ p₂ : ℤ) :
    (m₁ + m₂) * p₂ - m₂ * (p₁ + p₂) = m₁ * p₂ - m₂ * p₁ := by ring

/-- When `m_2 p_1 - m_1 p_2 = 1` with `p_1, p_2 > 0`, the Farey mediant `(m_1 + m_2)/(p_1 + p_2)`
lies strictly between `m_1/p_1` and `m_2/p_2`. -/
theorem farey_mediant_lt_of_pos {m₁ p₁ m₂ p₂ : ℤ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (huni : m₂ * p₁ - m₁ * p₂ = 1) :
    (m₁ : ℝ) / p₁ < (m₁ + m₂ : ℝ) / (p₁ + p₂) ∧
      (m₁ + m₂ : ℝ) / (p₁ + p₂) < (m₂ : ℝ) / p₂ := by
  have hp₁r : (0 : ℝ) < p₁ := Int.cast_pos.mpr hp₁
  have hp₂r : (0 : ℝ) < p₂ := Int.cast_pos.mpr hp₂
  have hsum : (0 : ℝ) < (p₁ : ℝ) + p₂ := by linarith
  have hunir : (m₂ : ℝ) * p₁ - (m₁ : ℝ) * p₂ = 1 := by exact_mod_cast huni
  rw [div_lt_div_iff₀ hp₁r hsum, div_lt_div_iff₀ hsum hp₂r]
  exact ⟨by linarith, by linarith⟩

/-- When `m_1 p_2 - m_2 p_1 = 1` with `p_1, p_2 > 0`, the Farey mediant `(m_1 + m_2)/(p_1 + p_2)`
lies strictly between `m_2/p_2` and `m_1/p_1`. -/
theorem farey_mediant_lt_of_neg {m₁ p₁ m₂ p₂ : ℤ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (huni : m₁ * p₂ - m₂ * p₁ = 1) :
    (m₂ : ℝ) / p₂ < (m₁ + m₂ : ℝ) / (p₁ + p₂) ∧
      (m₁ + m₂ : ℝ) / (p₁ + p₂) < (m₁ : ℝ) / p₁ := by
  have h := farey_mediant_lt_of_pos hp₂ hp₁ huni
  exact ⟨by simpa [add_comm] using h.1, by simpa [add_comm] using h.2⟩

end Papers.arxiv_2210_14445
