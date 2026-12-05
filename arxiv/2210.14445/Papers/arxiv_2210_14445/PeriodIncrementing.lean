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

public import Papers.arxiv_2210_14445.BifurcationRegimes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: `μ > 0` Fixed-Point Strip, `γ_p` Curves, and Period-Incrementing `L^(p-1) R`-Cycles

This module formalizes Section 4 (`\S\ref{sec:muPositive}`) of Fatoyinbo and Simpson
(`arXiv:2210.14445v1`) for the border-collision normal form `\eqref{eq:bcnf}` with `μ > 0` and
`(δ_L, δ_R) ∈ Q_4`:

- Horizontal red fixed-point stability strip `-δ_R - 1 < τ_R < δ_R + 1` (`-1 < δ_R`).
- Stability strip `-det(M_p) - 1 < tr(M_p) < det(M_p) + 1` for `M_p = A_R A_L^(p - 1)`.
- Complete analysis of the existence curves `γ_p` (`δ_R = -1 / δ_L^(p - 1)`): coincidence of the
  period-`p` boundaries on `γ_p`, impossibility below `γ_p`, monotonicity in `p` for both
  `0 < δ_L < 1` and `1 < δ_L`, monotonicity in `δ_L`, and limiting behavior as `p → ∞`.
- Constructive existence of strictly admissible (`x_0, …, x_{p-2} < 0 < x_{p-1}`), Schur-stable
  `L^(p-1) R`-cycles for every `p ≥ 2` strictly above `γ_p`.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 4 (`\S\ref{sec:muPositive}`, lines 654–782).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Filter Matrix Real Topology

/-! ### Horizontal Fixed-Point Strip (`μ > 0`) -/

/-- For `μ > 0` and `(δ_L, δ_R) ∈ Q_4`, `bcnfMap` admits an admissible Schur-stable fixed point
if and only if `-1 < δ_R` and `-δ_R - 1 < τ_R < δ_R + 1` (the horizontal red strip). -/
theorem exists_admissibleSchurFixedPt_pos_mu_iff {τL δL τR δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (hμ : 0 < μ) :
    (∃ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL δL τR δR μ z) ↔
      -1 < δR ∧ -δR - 1 < τR ∧ τR < δR + 1 := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨_, hδR⟩
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    rw [isAdmissibleSchurFixedPt_def] at h
    rcases h with ⟨hfix, hschur⟩
    rw [isSchurMatrix2_iff_trace_det] at hschur
    by_cases hx : x ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), det_leftPieceMatrix, trace_leftPieceMatrix,
        abs_lt, abs_lt] at hschur
      rw [Function.IsFixedPt, bcnfMap_of_nonpos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hpos : 0 < 1 - τL + δL := by linarith [hschur.2.2]
      have hmul : (1 - τL + δL) * x = μ := by linarith [hfix.1, hfix.2]
      nlinarith
    · push Not at hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)), det_rightPieceMatrix,
        trace_rightPieceMatrix, abs_lt, abs_lt] at hschur
      exact ⟨hschur.1.1, by linarith [hschur.2.1], by linarith [hschur.2.2]⟩
  · rintro ⟨hδR1, hτR_lo, hτR_hi⟩
    have hden : 0 < 1 - τR + δR := by linarith
    have hx : 0 < μ / (1 - τR + δR) := div_pos hμ hden
    refine ⟨(μ / (1 - τR + δR), -δR * μ / (1 - τR + δR)), ?_⟩
    rw [isAdmissibleSchurFixedPt_def]
    constructor
    · rw [Function.IsFixedPt, bcnfMap_of_pos τL δL τR δR μ hx, Prod.mk.injEq]
      exact ⟨by field_simp [ne_of_gt hden]; ring, by ring⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)),
        isSchurMatrix2_iff_trace_det, det_rightPieceMatrix, trace_rightPieceMatrix,
        abs_lt, abs_lt]
      exact ⟨⟨hδR1, by linarith⟩, by linarith, by linarith⟩

/-- In the horizontal red strip `-1 < δ_R`, `-δ_R - 1 < τ_R < δ_R + 1` with `μ > 0`, the unique
admissible Schur-stable fixed point is `(μ / (1 - τ_R + δ_R), -δ_R μ / (1 - τ_R + δ_R))`. -/
theorem unique_admissibleSchurFixedPt_pos_mu {τL δL τR δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (hμ : 0 < μ)
    (hδR1 : -1 < δR) (hτR_lo : -δR - 1 < τR) (hτR_hi : τR < δR + 1) :
    let z₀ : ℝ × ℝ := (μ / (1 - τR + δR), -δR * μ / (1 - τR + δR))
    0 < z₀.1 ∧ isAdmissibleSchurFixedPt τL δL τR δR μ z₀ ∧
      ∀ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL δL τR δR μ z → z = z₀ := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨_, hδR⟩
  have hden : 0 < 1 - τR + δR := by linarith
  let z₀ : ℝ × ℝ := (μ / (1 - τR + δR), -δR * μ / (1 - τR + δR))
  have hx0 : 0 < z₀.1 := div_pos hμ hden
  refine ⟨hx0, ?_, ?_⟩
  · rw [isAdmissibleSchurFixedPt_def]
    constructor
    · rw [Function.IsFixedPt, bcnfMap_of_pos τL δL τR δR μ hx0, Prod.mk.injEq]
      dsimp only [z₀]; exact ⟨by field_simp [ne_of_gt hden]; ring, by ring⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx0)),
        isSchurMatrix2_iff_trace_det, det_rightPieceMatrix, trace_rightPieceMatrix,
        abs_lt, abs_lt]
      exact ⟨⟨hδR1, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨x, y⟩ h
    rw [isAdmissibleSchurFixedPt_def] at h
    rcases h with ⟨hfix, hschur⟩
    by_cases hx : x ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), isSchurMatrix2_iff_trace_det,
        det_leftPieceMatrix, trace_leftPieceMatrix, abs_lt, abs_lt] at hschur
      rw [Function.IsFixedPt, bcnfMap_of_nonpos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hpos : 0 < 1 - τL + δL := by linarith [hschur.2.2]
      have hmul : (1 - τL + δL) * x = μ := by linarith [hfix.1, hfix.2]
      exfalso; nlinarith
    · push Not at hx
      rw [Function.IsFixedPt, bcnfMap_of_pos τL δL τR δR μ hx, Prod.mk.injEq] at hfix
      have hx_eq : x = μ / (1 - τR + δR) := by
        rw [eq_div_iff (ne_of_gt hden)]; linarith [hfix.1, hfix.2]
      rw [Prod.mk.injEq]; exact ⟨hx_eq, by rw [← hfix.2, hx_eq]; ring⟩

/-! ### Monodromy Matrix `M_p` and Curves `γ_p` (`\S 4`, lines 669–730) -/

/-- Monodromy matrix `M_p = A_R A_L^(p - 1)` governing stability of an `L^(p-1) R`-cycle (`p ≥ 2`).
-/
def lPowerRMatrix (p : ℕ) (τL δL τR δR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rightPieceMatrix τR δR * leftPieceMatrix τL δL ^ (p - 1)

lemma lPowerRMatrix_def (p : ℕ) (τL δL τR δR : ℝ) :
    lPowerRMatrix p τL δL τR δR = rightPieceMatrix τR δR * leftPieceMatrix τL δL ^ (p - 1) := by
  delta lPowerRMatrix; rfl

/-- Determinant of `M_p = A_R A_L^(p - 1)` is `δ_R δ_L^(p - 1)`. -/
@[simp]
theorem det_lPowerRMatrix (p : ℕ) (τL δL τR δR : ℝ) :
    Matrix.det (lPowerRMatrix p τL δL τR δR) = δR * δL ^ (p - 1) := by
  rw [lPowerRMatrix_def, Matrix.det_mul, Matrix.det_pow, det_rightPieceMatrix, det_leftPieceMatrix]

/-- On `Q_4`, `det(M_p) < 0` for every `p ≥ 2`. -/
theorem det_lPowerRMatrix_neg (p : ℕ) (τL δL τR δR : ℝ) (hq : (δL, δR) ∈ fourthQuadrant) :
    Matrix.det (lPowerRMatrix p τL δL τR δR) < 0 := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, hδR⟩
  rw [det_lPowerRMatrix]; exact mul_neg_of_neg_of_pos hδR (pow_pos hδL _)

/-- Schur stability strip `-det(M_p) - 1 < trace(M_p) < det(M_p) + 1` in `Q_4`
(`\S 4`, lines 680–695). -/
theorem isSchurMatrix2_lPowerRMatrix_iff (p : ℕ) {τL δL τR δR : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) :
    IsSchurMatrix2 (lPowerRMatrix p τL δL τR δR) ↔
      -1 < δR * δL ^ (p - 1) ∧
        -Matrix.det (lPowerRMatrix p τL δL τR δR) - 1 <
          Matrix.trace (lPowerRMatrix p τL δL τR δR) ∧
        Matrix.trace (lPowerRMatrix p τL δL τR δR) <
          Matrix.det (lPowerRMatrix p τL δL τR δR) + 1 := by
  have hneg := det_lPowerRMatrix_neg p τL δL τR δR hq
  rw [det_lPowerRMatrix] at hneg
  rw [isSchurMatrix2_iff_trace_det, det_lPowerRMatrix, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1, _⟩, htr1, htr2⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, htr1, htr2⟩
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩

/-- On the left boundary `trace(M_p) = det(M_p) + 1`, `M_p` has eigenvalue `+1`. -/
theorem lPowerRMatrix_left_boundary_eig_one {p : ℕ} {τL δL τR δR : ℝ}
    (hb : Matrix.trace (lPowerRMatrix p τL δL τR δR) =
      Matrix.det (lPowerRMatrix p τL δL τR δR) + 1) :
    ((lPowerRMatrix p τL δL τR δR).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 := by
  rw [hasEigenvalue_one_iff_trace_det]; linarith

/-- On the right boundary `trace(M_p) = -det(M_p) - 1`, `M_p` has eigenvalue `-1`. -/
theorem lPowerRMatrix_right_boundary_eig_neg_one {p : ℕ} {τL δL τR δR : ℝ}
    (hb : Matrix.trace (lPowerRMatrix p τL δL τR δR) =
      -Matrix.det (lPowerRMatrix p τL δL τR δR) - 1) :
    ((lPowerRMatrix p τL δL τR δR).map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) := by
  rw [hasEigenvalue_neg_one_iff_trace_det]; linarith

/-- Every curve `γ_p` passes through `(1, -1)`. -/
@[simp]
theorem gammaPCurve_one (p : ℕ) : gammaPCurve p 1 = -1 := by
  rw [gammaPCurve_def, one_pow]; norm_num

/-- `γ_2` coincides with `gammaTwoCurve`. -/
theorem gammaPCurve_eq_gammaTwo (δL : ℝ) : gammaPCurve 2 δL = gammaTwoCurve δL := by
  rw [gammaPCurve_def, gammaTwoCurve_def]; norm_num

/-- For `0 < δ_L < 1` and `p ≥ 2`, `γ_p(δ_L) < -1`. -/
theorem gammaPCurve_lt_neg_one_of_lt_one {p : ℕ} (hp : 2 ≤ p) {δL : ℝ}
    (h0 : 0 < δL) (h1 : δL < 1) : gammaPCurve p δL < -1 := by
  rw [gammaPCurve_def, div_lt_iff₀ (pow_pos h0 _)]
  have hpow : δL ^ (p - 1) < 1 := pow_lt_one₀ (le_of_lt h0) h1 (by omega)
  linarith

/-- For `1 < δ_L` and `p ≥ 2`, `-1 < γ_p(δ_L) < 0` (`\S 4`, Fig. 6). -/
theorem gammaPCurve_neg_one_lt_lt_zero_of_gt_one {p : ℕ} (hp : 2 ≤ p) {δL : ℝ} (h1 : 1 < δL) :
    -1 < gammaPCurve p δL ∧ gammaPCurve p δL < 0 := by
  have h0 : 0 < δL := by linarith
  have hpow : 1 < δL ^ (p - 1) := one_lt_pow₀ h1 (by omega)
  rw [gammaPCurve_def, lt_div_iff₀ (pow_pos h0 _)]
  exact ⟨by linarith, div_neg_of_neg_of_pos (by norm_num) (pow_pos h0 _)⟩

/-- For `0 < δ_L < 1` and `p ≥ 1`, `γ_p(δ_L)` strictly decreases with `p`. -/
theorem gammaPCurve_strictAnti_of_lt_one {p : ℕ} (hp : 1 ≤ p) {δL : ℝ} (h0 : 0 < δL) (h1 : δL < 1) :
    gammaPCurve (p + 1) δL < gammaPCurve p δL := by
  rw [gammaPCurve_def, gammaPCurve_def, div_lt_div_iff₀ (pow_pos h0 _) (pow_pos h0 _)]
  simp only [Nat.add_sub_cancel]
  have hpow : δL ^ p < δL ^ (p - 1) := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  linarith

/-- For `1 < δ_L` and `p ≥ 1`, `γ_p(δ_L)` strictly increases with `p`, explaining why
the `L^(p-1) R`-cycle regions vanish for successively decreasing `p` as `δ_L` increases
at fixed `-1 < δ_R < 0` (`\S 4`, lines 718–723). -/
theorem gammaPCurve_strictMono_of_gt_one {p : ℕ} (hp : 1 ≤ p) {δL : ℝ} (h1 : 1 < δL) :
    gammaPCurve p δL < gammaPCurve (p + 1) δL := by
  have h0 : 0 < δL := by linarith
  rw [gammaPCurve_def, gammaPCurve_def, div_lt_div_iff₀ (pow_pos h0 _) (pow_pos h0 _)]
  simp only [Nat.add_sub_cancel]
  have hpow : δL ^ (p - 1) < δL ^ p := pow_lt_pow_right₀ h1 (by omega)
  linarith

/-- For every `p ≥ 2`, `γ_p(δ_L)` is strictly increasing in `δ_L` on `(0, ∞)`. -/
theorem gammaPCurve_strictMono_in_deltaL {p : ℕ} (hp : 2 ≤ p) {δL₁ δL₂ : ℝ}
    (h0 : 0 < δL₁) (hlt : δL₁ < δL₂) :
    gammaPCurve p δL₁ < gammaPCurve p δL₂ := by
  have h02 : 0 < δL₂ := by linarith
  rw [gammaPCurve_def, gammaPCurve_def, div_lt_div_iff₀ (pow_pos h0 _) (pow_pos h02 _)]
  have hpow : δL₁ ^ (p - 1) < δL₂ ^ (p - 1) := pow_lt_pow_left₀ hlt h0.le (by omega)
  linarith

/-- For `1 < δ_L`, `γ_p(δ_L) → 0` as `p → ∞` (converging to the `δ_L`-axis, `\S 4`, line 710). -/
theorem tendsto_gammaPCurve_atTop_of_gt_one {δL : ℝ} (h1 : 1 < δL) :
    Tendsto (fun p : ℕ ↦ gammaPCurve p δL) atTop (𝓝 0) := by
  have h0 : 0 < 1 / δL := by positivity
  have hlt : 1 / δL < 1 := (div_lt_one (by linarith)).mpr h1
  have hpow : Tendsto (fun p : ℕ ↦ (1 / δL) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hlt
  have hshift : Tendsto (fun p : ℕ ↦ -((1 / δL) ^ (p - 1))) atTop (𝓝 (-0)) :=
    (hpow.comp (tendsto_sub_atTop_nat 1)).neg
  have heq : (fun p : ℕ ↦ -((1 / δL) ^ (p - 1))) = fun p : ℕ ↦ gammaPCurve p δL := by
    ext p; rw [gammaPCurve_def, one_div, inv_pow]; ring
  rwa [heq, neg_zero] at hshift

/-- For `0 < δ_L < 1`, `γ_p(δ_L) → -∞` as `p → ∞` (`\S 4`, lines 710, 716–717). -/
theorem tendsto_gammaPCurve_atTop_of_lt_one {δL : ℝ} (h0 : 0 < δL) (h1 : δL < 1) :
    Tendsto (fun p : ℕ ↦ gammaPCurve p δL) atTop atBot := by
  have hinv : 1 < 1 / δL := (one_lt_div h0).mpr h1
  have hpow : Tendsto (fun p : ℕ ↦ (1 / δL) ^ p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hinv
  have hshift : Tendsto (fun p : ℕ ↦ -((1 / δL) ^ (p - 1))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hpow.comp (tendsto_sub_atTop_nat 1))
  have heq : (fun p : ℕ ↦ -((1 / δL) ^ (p - 1))) = fun p : ℕ ↦ gammaPCurve p δL := by
    ext p; rw [gammaPCurve_def, one_div, inv_pow]; ring
  rwa [heq] at hshift

/-- For every fixed `δ_R < 0`, the unique horizontal coordinate `δ_L(p) = (-1 / δ_R)^(1 / (p - 1))`
lying on `γ_p` converges to `1` as `p → ∞` (`\S 4`, line 710: convergence to `δ_L = 1`). -/
theorem tendsto_gammaPCurve_horizontal_to_one {δR : ℝ} (hδR : δR < 0) :
    let δLOf : ℕ → ℝ := fun p ↦ (-1 / δR) ^ ((1 : ℝ) / ((p : ℝ) - 1))
    (∀ p : ℕ, 2 ≤ p → 0 < δLOf p ∧ gammaPCurve p (δLOf p) = δR) ∧
      Tendsto δLOf atTop (𝓝 1) := by
  intro δLOf
  have hbase : 0 < -1 / δR := div_pos_of_neg_of_neg (by norm_num) hδR
  constructor
  · intro p hp
    have hpos : 0 < δLOf p := Real.rpow_pos_of_pos hbase _
    have hpm1 : ((p : ℝ) - 1) ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hpow : (δLOf p) ^ (p - 1) = -1 / δR := by
      dsimp only [δLOf]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, one_div_mul_cancel hpm1, Real.rpow_one]
    refine ⟨hpos, ?_⟩
    rw [gammaPCurve_def, hpow]
    field_simp [hδR.ne]
  · have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun p : ℕ ↦ (p : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsub
    have hcont : ContinuousAt (fun x : ℝ ↦ (-1 / δR) ^ x) 0 :=
      Real.continuousAt_const_rpow hbase.ne'
    have hcomp : Tendsto δLOf atTop (𝓝 ((-1 / δR) ^ (0 : ℝ))) := hcont.tendsto.comp hexp
    rwa [Real.rpow_zero] at hcomp

/-- On `γ_p` (`δ_R = γ_p(δ_L)` with `0 < δ_L`), `det(M_p) = -1` and the two period-`p` stability
boundary trace bounds `det(M_p) + 1` and `-det(M_p) - 1` coincide at `0` (`\S 4`, lines 702–708). -/
theorem lPowerRMatrix_boundaries_coincide_at_gammaP {p : ℕ} {τL δL τR : ℝ} (hδL : 0 < δL) :
    let δR := gammaPCurve p δL
    Matrix.det (lPowerRMatrix p τL δL τR δR) = -1 ∧
      Matrix.det (lPowerRMatrix p τL δL τR δR) + 1 = 0 ∧
      -Matrix.det (lPowerRMatrix p τL δL τR δR) - 1 = 0 := by
  intro δR
  have hpow : δL ^ (p - 1) ≠ 0 := (pow_pos hδL (p - 1)).ne'
  have hdet : Matrix.det (lPowerRMatrix p τL δL τR δR) = -1 := by
    dsimp only [δR]
    rw [det_lPowerRMatrix, gammaPCurve_def]
    field_simp [hpow]
  exact ⟨hdet, by linarith, by linarith⟩

/-- Below `γ_p` (`δ_R < γ_p(δ_L)` with `0 < δ_L`), `det(M_p) < -1`, so no `L^(p-1) R`-cycle can
be Schur-stable (`\S 4`, lines 702–708). -/
theorem not_isSchurMatrix2_lPowerRMatrix_below_gammaP (p : ℕ) {τL δL τR δR : ℝ}
    (hδL : 0 < δL) (hbelow : δR < gammaPCurve p δL) :
    ¬ IsSchurMatrix2 (lPowerRMatrix p τL δL τR δR) := by
  rw [gammaPCurve_def, lt_div_iff₀ (pow_pos hδL _)] at hbelow
  rw [isSchurMatrix2_iff_trace_det, det_lPowerRMatrix, abs_lt]
  rintro ⟨⟨h1, _⟩, _⟩
  linarith

/-- For `1 < δ_L` and `δ_R < -1`, `det(M_p) < -1` for all `p ≥ 2`, so no `L^(p-1) R`-cycle can be
Schur-stable (bottom-right panel of Fig. 6). -/
theorem not_isSchurMatrix2_lPowerRMatrix_of_gt_one_lt_neg_one {p : ℕ} (hp : 2 ≤ p)
    {τL δL τR δR : ℝ} (hδL : 1 < δL) (hδR : δR < -1) :
    ¬ IsSchurMatrix2 (lPowerRMatrix p τL δL τR δR) := by
  have hγ := (gammaPCurve_neg_one_lt_lt_zero_of_gt_one hp hδL).1
  exact not_isSchurMatrix2_lPowerRMatrix_below_gammaP p (by linarith) (by linarith)

/-! ### Constructive Existence of Strictly Admissible Schur-Stable `L^(p-1) R`-Cycles -/

private def lucasSeq (τL δL : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => τL * lucasSeq τL δL (k + 1) - δL * lucasSeq τL δL k

private lemma leftPieceMatrix_pow_succ (τL δL : ℝ) (k : ℕ) :
    leftPieceMatrix τL δL ^ (k + 1) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then lucasSeq τL δL (k + 2) else lucasSeq τL δL (k + 1))
        else (if j = 0 then -δL * lucasSeq τL δL (k + 1) else -δL * lucasSeq τL δL k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [lucasSeq]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, lucasSeq] <;> ring

private lemma trace_lPowerRMatrix_of_ge_two {p : ℕ} (hp : 2 ≤ p) (τL δL τR δR : ℝ) :
    Matrix.trace (lPowerRMatrix p τL δL τR δR) =
      τR * lucasSeq τL δL p - (δL + δR) * lucasSeq τL δL (p - 1) := by
  rw [lPowerRMatrix_def, (by omega : p - 1 = (p - 2) + 1), leftPieceMatrix_pow_succ,
    (by omega : (p - 2) + 2 = p)]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

private lemma lucasSeq_cassini (τL δL : ℝ) (k : ℕ) :
    lucasSeq τL δL (k + 1) ^ 2 - lucasSeq τL δL (k + 2) * lucasSeq τL δL k = δL ^ k := by
  induction k with
  | zero => simp [lucasSeq]
  | succ k ih =>
    have hrec2 : lucasSeq τL δL (k + 2) =
        τL * lucasSeq τL δL (k + 1) - δL * lucasSeq τL δL k := rfl
    have hrec3 : lucasSeq τL δL (k + 3) =
        τL * lucasSeq τL δL (k + 2) - δL * lucasSeq τL δL (k + 1) := rfl
    have h1 : lucasSeq τL δL (k + 2) ^ 2 -
        lucasSeq τL δL (k + 3) * lucasSeq τL δL (k + 1) =
        δL * (lucasSeq τL δL (k + 1) ^ 2 - lucasSeq τL δL (k + 2) * lucasSeq τL δL k) := by
      rw [hrec3, hrec2]
      ring
    rw [h1, ih, pow_succ']

private lemma lucasSeq_trig {δL θ : ℝ} (hδL : 0 < δL) (hsin : Real.sin θ ≠ 0) (k : ℕ) :
    lucasSeq (2 * Real.sqrt δL * Real.cos θ) δL k =
      if k = 0 then 0 else Real.sqrt δL ^ (k - 1) * Real.sin (k * θ) / Real.sin θ := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [lucasSeq]
    · simp [lucasSeq, hsin]
    · rw [lucasSeq, ih (k + 1) (by omega), ih k (by omega)]
      rcases k with _ | k
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, pow_one, one_mul, mul_zero, sub_zero, Nat.cast_add,
          Nat.cast_one, zero_add]
        have hsin2 : Real.sin ((1 + 1) * θ) = 2 * Real.sin θ * Real.cos θ := by
          rw [add_mul, one_mul, Real.sin_add]; ring
        rw [hsin2]; field_simp [hsin]; ring
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hsq : Real.sqrt δL ^ 2 = δL := Real.sq_sqrt (le_of_lt hδL)
        have hpow_k1 : Real.sqrt δL ^ (k + 1) = Real.sqrt δL ^ k * Real.sqrt δL := pow_succ _ k
        have hpow_k2 : Real.sqrt δL ^ (k + 2) = Real.sqrt δL ^ k * δL := by
          rw [pow_add, hsq]
        have htrig : 2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
            Real.sin (((k + 1 : ℕ) : ℝ) * θ) = Real.sin (((k + 3 : ℕ) : ℝ) * θ) := by
          have ha : ((k + 3 : ℕ) : ℝ) * θ = ((k + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
          have hb : ((k + 1 : ℕ) : ℝ) * θ = ((k + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        calc 2 * Real.sqrt δL * Real.cos θ *
              (Real.sqrt δL ^ (k + 1) * Real.sin (((k + 2 : ℕ) : ℝ) * θ) / Real.sin θ) -
            δL * (Real.sqrt δL ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ)
            = Real.sqrt δL ^ (k + 2) *
                (2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) -
                  Real.sin (((k + 1 : ℕ) : ℝ) * θ)) / Real.sin θ := by
              rw [hpow_k1, hpow_k2]
              linear_combination
                2 * Real.cos θ * Real.sin (((k + 2 : ℕ) : ℝ) * θ) *
                  Real.sqrt δL ^ k * hsq / Real.sin θ
          _ = Real.sqrt δL ^ (k + 2) * Real.sin (((k + 3 : ℕ) : ℝ) * θ) / Real.sin θ := by
              rw [htrig]

private lemma sin_lower_bound_on_inner {x α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2)
    (hlo : α ≤ x) (hhi : x ≤ Real.pi - α) : Real.sin α ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx hlo
  · push Not at hx; rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private def lucasSum (τL δL : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, lucasSeq τL δL (j + 1)

private lemma lucasSum_succ (τL δL : ℝ) (k : ℕ) :
    lucasSum τL δL (k + 1) = lucasSum τL δL k + lucasSeq τL δL (k + 1) := by
  simp [lucasSum, Finset.sum_range_succ]

private lemma lucasSum_recurrence (τL δL : ℝ) : ∀ k : ℕ,
    (τL - δL - 1) * lucasSum τL δL k + 1 = lucasSeq τL δL (k + 1) - δL * lucasSeq τL δL k
  | 0 => by simp [lucasSum, lucasSeq]
  | k + 1 => by
    rw [lucasSum_succ]
    have ih := lucasSum_recurrence τL δL k
    have hu2 : lucasSeq τL δL (k + 1 + 1) =
        τL * lucasSeq τL δL (k + 1) - δL * lucasSeq τL δL k := rfl
    rw [hu2]
    linear_combination ih

private lemma lucas_orbit_step (τL δL μ x₀ y₀ : ℝ) (k : ℕ) :
    let u := lucasSeq τL δL
    let S := lucasSum τL δL
    let x := u (k + 1) * x₀ + u k * y₀ + μ * S k
    let y := -δL * u k * x₀ + (if k = 0 then y₀ else -δL * u (k - 1) * y₀ - μ * δL * S (k - 1))
    let x' := u (k + 2) * x₀ + u (k + 1) * y₀ + μ * S (k + 1)
    let y' := -δL * u (k + 1) * x₀ - δL * u k * y₀ - μ * δL * S k
    (τL * x + y + μ, -δL * x) = (x', y') := by
  dsimp only; rcases k with _ | k
  · simp [lucasSum, lucasSeq]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hu2 : lucasSeq τL δL (k + 1 + 1) =
        τL * lucasSeq τL δL (k + 1) - δL * lucasSeq τL δL k := rfl
    have hu3 : lucasSeq τL δL (k + 1 + 2) =
        τL * lucasSeq τL δL (k + 1 + 1) - δL * lucasSeq τL δL (k + 1) := rfl
    have hsum := lucasSum_recurrence τL δL (k + 1)
    rw [lucasSum_succ τL δL k] at hsum
    rw [lucasSum_succ τL δL (k + 1), lucasSum_succ τL δL k]
    conv_rhs => rw [hu3]
    rw [hu2, Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    linear_combination μ * hsum + μ * hu2

private lemma lucas_trig_estimates {p : ℕ} (hp : 2 ≤ p) {δL sgn : ℝ}
    (hδL : 0 < δL) (hsgn : sgn = -1 ∨ sgn = 1) :
    ∃ B_u B_S c_min C_up : ℝ,
      1 ≤ B_u ∧ 0 < B_S ∧ 0 < c_min ∧ 0 < C_up ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ Real.pi / (2 * (p : ℝ) ^ 2) →
        let τL := 2 * Real.sqrt δL * Real.cos (Real.pi / (p : ℝ) + sgn * ε)
        let u := lucasSeq τL δL
        let S := lucasSum τL δL
        (∀ k ≤ p, |u k| ≤ B_u) ∧ (∀ k ≤ p, |S k| ≤ B_S) ∧
        (∀ k, 1 ≤ k → k ≤ p - 1 → c_min ≤ u k ∧ 0 < u k) ∧
        0 < (-sgn) * u p ∧ |u p| ≤ C_up * ε := by
  let s := Real.sqrt δL
  have hs0 : 0 < s := Real.sqrt_pos.mpr hδL
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let α : ℝ := Real.pi / (2 * (p : ℝ))
  have hα0 : 0 < α := by positivity
  have hαpi : α ≤ Real.pi / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  let σ₀ : ℝ := Real.sin α
  have hσ₀ : 0 < σ₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hσ₀_le1 : σ₀ ≤ 1 := Real.sin_le_one α
  let M : ℝ := max 1 s ^ p
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left 1 s)
  have hpow_le_M : ∀ j ≤ p, s ^ j ≤ M := fun j hj ↦
    le_trans (pow_le_pow_left₀ (le_of_lt hs0) (le_max_right 1 s) j)
      (pow_le_pow_right₀ (le_max_left 1 s) hj)
  let c_min : ℝ := min 1 s ^ (p - 1) * σ₀
  have hcmin : 0 < c_min := mul_pos (pow_pos (lt_min zero_lt_one hs0) _) hσ₀
  refine ⟨M / σ₀, (p : ℝ) * (M / σ₀), c_min, M * (p : ℝ) / σ₀,
    (one_le_div hσ₀).mpr (by linarith), by positivity, hcmin, by positivity, ?_⟩
  intro ε hε0 hε1
  have hpε_le : (p : ℝ) * ε ≤ α := by
    calc (p : ℝ) * ε ≤ (p : ℝ) * (Real.pi / (2 * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hε1 (le_of_lt hp_pos)
      _ = α := by dsimp only [α]; field_simp [ne_of_gt hp_pos]
  have hε_le_α : ε ≤ α := by nlinarith
  have h2α : Real.pi / (p : ℝ) = 2 * α := by dsimp only [α]; field_simp [ne_of_gt hp_pos]
  let θ : ℝ := Real.pi / (p : ℝ) + sgn * ε
  have hθ_lo : α ≤ θ := by dsimp only [θ]; rcases hsgn with rfl | rfl <;> linarith
  have hθ_hi : θ ≤ Real.pi - α := by
    have h4α : 2 * α ≤ Real.pi / 2 := by
      have : 2 * α = Real.pi / (p : ℝ) := h2α.symm
      rw [this, div_le_div_iff₀ hp_pos (by norm_num)]; nlinarith [Real.pi_pos]
    dsimp only [θ]; rcases hsgn with rfl | rfl <;> linarith
  have hsinθ_ge : σ₀ ≤ Real.sin θ := sin_lower_bound_on_inner hα0 hαpi hθ_lo hθ_hi
  have hsinθ_pos : 0 < Real.sin θ := lt_of_lt_of_le hσ₀ hsinθ_ge
  let τL := 2 * s * Real.cos θ
  let u := lucasSeq τL δL
  let S := lucasSum τL δL
  have hu_eq : ∀ k : ℕ, u k =
      if k = 0 then 0 else s ^ (k - 1) * Real.sin (k * θ) / Real.sin θ :=
    fun k ↦ lucasSeq_trig hδL (ne_of_gt hsinθ_pos) k
  have hu_ub : ∀ k ≤ p, |u k| ≤ M / σ₀ := by
    intro k hk; rw [hu_eq]; split_ifs with hz
    · simp only [abs_zero]; positivity
    · rw [abs_div, abs_mul, abs_of_pos (pow_pos hs0 _), abs_of_pos hsinθ_pos]
      have hnum : s ^ (k - 1) * |Real.sin ((k : ℝ) * θ)| ≤ M := by
        have := mul_le_mul (hpow_le_M (k - 1) (by omega))
          (Real.abs_sin_le_one (x := (k : ℝ) * θ)) (abs_nonneg _) (by linarith)
        linarith
      exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hsinθ_pos))
        (div_le_div_of_nonneg_left (by linarith) hσ₀ hsinθ_ge)
  refine ⟨hu_ub, ?_, ?_, ?_, ?_⟩
  · intro k hk; dsimp only [S, lucasSum]
    calc |∑ j ∈ Finset.range k, u (j + 1)| ≤ ∑ j ∈ Finset.range k, |u (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (M / σ₀) :=
          Finset.sum_le_sum fun j hj ↦ hu_ub (j + 1) (by rw [Finset.mem_range] at hj; omega)
      _ = (k : ℝ) * (M / σ₀) := by simp
      _ ≤ (p : ℝ) * (M / σ₀) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt (div_pos (by linarith) hσ₀))
  · intro k hk1 hkm
    have hk_ne : k ≠ 0 := by omega
    have hk_r1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk_rm : (k : ℝ) ≤ (p : ℝ) - 1 := by
      have hk_p1 : (k : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : k + 1 ≤ p)
      linarith
    have hk_2α : 2 * α ≤ (k : ℝ) * (Real.pi / (p : ℝ)) := by rw [h2α]; nlinarith
    have hk_hi_2α : (k : ℝ) * (Real.pi / (p : ℝ)) ≤ Real.pi - 2 * α := by
      rw [h2α]
      have hp_eq : (p : ℝ) * (2 * α) = Real.pi := by dsimp only [α]; field_simp [ne_of_gt hp_pos]
      nlinarith
    have hkε : (k : ℝ) * ε ≤ α := by nlinarith
    have hkθ_lo : α ≤ (k : ℝ) * θ := by dsimp only [θ]; rcases hsgn with rfl | rfl <;> nlinarith
    have hkθ_hi : (k : ℝ) * θ ≤ Real.pi - α := by
      dsimp only [θ]; rcases hsgn with rfl | rfl <;> nlinarith
    have hsink_ge : σ₀ ≤ Real.sin ((k : ℝ) * θ) := sin_lower_bound_on_inner hα0 hαpi hkθ_lo hkθ_hi
    have hsink_pos : 0 < Real.sin ((k : ℝ) * θ) := lt_of_lt_of_le hσ₀ hsink_ge
    change c_min ≤ u k ∧ 0 < u k
    rw [hu_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne)]
    refine ⟨?_, div_pos (mul_pos (pow_pos hs0 _) hsink_pos) hsinθ_pos⟩
    have hs_pow : min 1 s ^ (p - 1) ≤ s ^ (k - 1) :=
      le_trans (pow_le_pow_of_le_one (le_of_lt (lt_min zero_lt_one hs0)) (min_le_left 1 s)
        (by omega)) (pow_le_pow_left₀ (le_of_lt (lt_min zero_lt_one hs0)) (min_le_right 1 s) _)
    have hnum_ge : c_min ≤ s ^ (k - 1) * Real.sin ((k : ℝ) * θ) :=
      mul_le_mul hs_pow hsink_ge (le_of_lt hσ₀) (le_of_lt (pow_pos hs0 _))
    exact le_trans ((le_div_iff₀ hsinθ_pos).mpr (mul_le_of_le_one_right (le_of_lt hcmin)
      (Real.sin_le_one θ))) (div_le_div_of_nonneg_right hnum_ge (le_of_lt hsinθ_pos))
  · have hp_ne : p ≠ 0 := by omega
    have hpθ : (p : ℝ) * θ = Real.pi + sgn * ((p : ℝ) * ε) := by
      dsimp only [θ]; field_simp [ne_of_gt hp_pos]
    have hpε_pos : 0 < (p : ℝ) * ε := mul_pos hp_pos hε0
    have hsinp_pos : 0 < Real.sin ((p : ℝ) * ε) :=
      Real.sin_pos_of_pos_of_lt_pi hpε_pos (by linarith)
    change 0 < (-sgn) * u p
    rw [hu_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), hpθ]
    rcases hsgn with rfl | rfl
    · have hsin_eq : Real.sin (Real.pi + -1 * ((p : ℝ) * ε)) = Real.sin ((p : ℝ) * ε) := by
        convert Real.sin_pi_sub ((p : ℝ) * ε) using 2; ring
      rw [hsin_eq]
      have hpos_val : 0 < s ^ (p - 1) * Real.sin ((p : ℝ) * ε) / Real.sin θ := by positivity
      linarith
    · have hsin_eq : Real.sin (Real.pi + 1 * ((p : ℝ) * ε)) = -Real.sin ((p : ℝ) * ε) := by
        rw [one_mul, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
      rw [hsin_eq]
      have hpos_val : 0 < s ^ (p - 1) * Real.sin ((p : ℝ) * ε) / Real.sin θ := by positivity
      have hneg_val : s ^ (p - 1) * (-Real.sin ((p : ℝ) * ε)) / Real.sin θ < 0 := by
        have heq : s ^ (p - 1) * (-Real.sin ((p : ℝ) * ε)) / Real.sin θ =
            -(s ^ (p - 1) * Real.sin ((p : ℝ) * ε) / Real.sin θ) := by ring
        linarith
      linarith
  · have hp_ne : p ≠ 0 := by omega
    have hpθ : (p : ℝ) * θ = Real.pi + sgn * ((p : ℝ) * ε) := by
      dsimp only [θ]; field_simp [ne_of_gt hp_pos]
    have hpε_pos : 0 < (p : ℝ) * ε := mul_pos hp_pos hε0
    change |u p| ≤ M * (p : ℝ) / σ₀ * ε
    rw [hu_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), hpθ, abs_div, abs_mul,
      abs_of_pos (pow_pos hs0 _), abs_of_pos hsinθ_pos]
    have habs_sin : |Real.sin (Real.pi + sgn * ((p : ℝ) * ε))| ≤ (p : ℝ) * ε := by
      rcases hsgn with rfl | rfl
      · have hsin_eq : Real.sin (Real.pi + -1 * ((p : ℝ) * ε)) = Real.sin ((p : ℝ) * ε) := by
          convert Real.sin_pi_sub ((p : ℝ) * ε) using 2; ring
        rw [hsin_eq, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpε_pos (by linarith))]
        exact Real.sin_le (le_of_lt hpε_pos)
      · have hsin_eq : Real.sin (Real.pi + 1 * ((p : ℝ) * ε)) = -Real.sin ((p : ℝ) * ε) := by
          rw [one_mul, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
        rw [hsin_eq, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpε_pos (by linarith))]
        exact Real.sin_le (le_of_lt hpε_pos)
    have hnum : s ^ (p - 1) * |Real.sin (Real.pi + sgn * ((p : ℝ) * ε))| ≤ M * ((p : ℝ) * ε) :=
      mul_le_mul (hpow_le_M (p - 1) (by omega)) habs_sin (abs_nonneg _) (by linarith)
    calc s ^ (p - 1) * |Real.sin (Real.pi + sgn * ((p : ℝ) * ε))| / Real.sin θ
          ≤ M * ((p : ℝ) * ε) / Real.sin θ := div_le_div_of_nonneg_right hnum (le_of_lt hsinθ_pos)
      _ ≤ M * ((p : ℝ) * ε) / σ₀ :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) (le_of_lt hpε_pos)) hσ₀ hsinθ_ge
      _ = M * (p : ℝ) / σ₀ * ε := by ring

private lemma lPowerR_cycle_of_coords {p : ℕ} (hp : 2 ≤ p) {τL δL τR δR : ℝ} (μ : ℝ)
    (hD : 1 - (τR * lucasSeq τL δL p - (δL + δR) * lucasSeq τL δL (p - 1)) +
      δR * δL ^ (p - 1) ≠ 0) :
    let m := p - 1
    let u := lucasSeq τL δL
    let S := lucasSum τL δL
    let D := 1 - (τR * u p - (δL + δR) * u m) + δR * δL ^ m
    let Nm := S p + δL * (u m * S p - u p * S m)
    let N0 := 1 + δR * u m + τR * S m - δL * S (m - 1) +
      δL * δR * (u (m - 1) * S m - u m * S (m - 1))
    let xm := μ * Nm / D
    let x0 := μ * N0 / D
    let y0 := -δR * xm
    let z : Fin p → ℝ × ℝ := fun k ↦
      (u (k.1 + 1) * x0 + u k.1 * y0 + μ * S k.1,
        if k.1 = 0 then y0 else -δL * u k.1 * x0 - δL * u (k.1 - 1) * y0 - μ * δL * S (k.1 - 1))
    (z ⟨m, by omega⟩).1 = xm ∧
      ((∀ k : Fin (p - 1), (z ⟨k.1, by omega⟩).1 < 0) → 0 < (z ⟨m, by omega⟩).1 →
        (∀ k : Fin (p - 1), bcnfMap τL δL τR δR μ (z ⟨k.1, by omega⟩) = z ⟨k.1 + 1, by omega⟩) ∧
        bcnfMap τL δL τR δR μ (z ⟨m, by omega⟩) = z ⟨0, by omega⟩) := by
  intro m u S D Nm N0 xm x0 y0 z
  have hmp : m + 1 = p := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_sub : (m - 1) + 1 = m := by omega
  have hSp : S p = S m + u p := by rw [← hmp]; exact lucasSum_succ τL δL m
  have hSm : S m = S (m - 1) + u m := by
    dsimp only [S, u]; conv_lhs => rw [← hm_sub]
    rw [lucasSum_succ, hm_sub]
  have hcass : u m ^ 2 - u p * u (m - 1) = δL ^ (m - 1) := by
    have hc := lucasSeq_cassini τL δL (m - 1)
    rwa [(by omega : (m - 1) + 1 = m), (by omega : (m - 1) + 2 = p)] at hc
  have hδLm : δL ^ m = δL * δL ^ (m - 1) := by
    conv_lhs => rw [← hm_sub]
    rw [pow_succ']
  have hD_atom : D ≠ 0 := hD
  have hxm_eq : (z ⟨m, by omega⟩).1 = xm := by
    calc (z ⟨m, by omega⟩).1
        = (u p * (μ * N0) + u m * (-δR * (μ * Nm)) + μ * S m * D) / D := by
          dsimp only [z, x0, y0, xm]; rw [hmp]; field_simp [hD_atom]
      _ = xm := by
          dsimp only [xm]; congr 1
          have hid : u p * N0 - δR * u m * Nm + D * S m = Nm := by
            dsimp only [N0, Nm, D]; rw [hSp, hSm, hδLm, ← hcass]; ring
          linear_combination μ * hid
  refine ⟨hxm_eq, fun hleft hright ↦ ⟨?_, ?_⟩⟩
  · intro k; rw [bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt (hleft k))]
    have hstep := lucas_orbit_step τL δL μ x0 y0 k.1
    dsimp only [u, S] at hstep
    rw [Prod.mk.injEq] at hstep
    dsimp only [z]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Prod.mk.injEq]; refine ⟨?_, hstep.2⟩
    split_ifs at hstep ⊢ with hk0
    · dsimp only [u, S] at hstep ⊢
      simp only [hk0, lucasSeq, lucasSum, Finset.range_zero, Finset.sum_empty] at hstep ⊢
      linear_combination hstep.1
    · linear_combination hstep.1
  · rw [bcnfMap_of_pos τL δL τR δR μ hright]
    have hm_ne : m ≠ 0 := by omega
    rw [Prod.mk.injEq]; refine ⟨?_, ?_⟩
    · rw [hxm_eq]
      have hid : (-δL * u m - 1) * N0 +
          (τR + δL * δR * u (m - 1)) * Nm +
          D * (1 - δL * S (m - 1)) = 0 := by
        dsimp only [N0, Nm, D]; rw [hSp, hSm, hδLm, ← hcass]; ring
      have hdiv_add (a b : ℝ) : a / D + b / D = (a + b) / D := (add_div a b D).symm
      have hdiv_sub (a b : ℝ) : a / D - b / D = (a - b) / D := (sub_div a b D).symm
      have hdiv_c (a c : ℝ) : a / D - c = (a - c * D) / D := by
        rw [sub_eq_add_neg, div_add' _ _ _ hD_atom]; ring
      have hdiv_p (a c : ℝ) : a / D + c = (a + c * D) / D := div_add' a c D hD_atom
      have hu0 : u 0 = 0 := rfl
      have hu1 : u 1 = 1 := rfl
      have hS0 : S 0 = 0 := by simp [S, lucasSum]
      dsimp only [z, x0, y0, xm]; simp only [hm_ne, ↓reduceIte]
      have hlhs1 : τR * (μ * Nm / D) = (τR * (μ * Nm)) / D := by ring
      have hlhs2 : -δL * u m * (μ * N0 / D) -
          δL * u (m - 1) * (-δR * (μ * Nm / D)) - μ * δL * S (m - 1) =
          (-δL * u m * (μ * N0) - δL * u (m - 1) * (-δR * (μ * Nm)) -
            μ * δL * S (m - 1) * D) / D := by
        have ha : -δL * u m * (μ * N0 / D) = (-δL * u m * (μ * N0)) / D := by ring
        have hb : δL * u (m - 1) * (-δR * (μ * Nm / D)) =
            (δL * u (m - 1) * (-δR * (μ * Nm))) / D := by ring
        rw [ha, hb, hdiv_sub, hdiv_c]
      have hrhs : u (0 + 1) * (μ * N0 / D) + u 0 * (-δR * (μ * Nm / D)) + μ * S 0 =
          (μ * N0) / D := by
        rw [hu1, hu0, hS0]; ring
      rw [hlhs1, hlhs2, hdiv_add, hdiv_p, hrhs]
      congr 1
      dsimp only [N0, Nm, D]
      linear_combination μ * hid
    · dsimp only [z, y0]; simp only [↓reduceIte]
      have hxm_unfold : u (m + 1) * x0 + u m * (-δR * xm) + μ * S m = xm := hxm_eq
      rw [hxm_unfold]

private lemma lPowerR_scalar_bounds {p : ℕ}
    {δL δR μ B_u B_S c_min C_up ε u_m1 u_m u_p S_m1 S_m S_p : ℝ}
    (hδL : 0 < δL) (habove : -1 < δR * δL ^ (p - 1)) (hμ : 0 < μ)
    (hBu1 : 1 ≤ B_u) (hBS : 0 < B_S) (hcmin : 0 < c_min)
    (hSp_eq : S_p = S_m + u_p)
    (hum1_ub : |u_m1| ≤ B_u) (hum_ge : c_min ≤ u_m) (hum_ub : |u_m| ≤ B_u)
    (hSm1_ub : |S_m1| ≤ B_S) (hSm_ge1 : 1 ≤ S_m) (hSm_ge : c_min ≤ S_m) (hSm_ub : |S_m| ≤ B_S)
    (hSp_ub : |S_p| ≤ B_S)
    (hup_ne : u_p ≠ 0) (hprod_neg : δL + δR ≠ 0 → (δL + δR) * u_p < 0) (hup_le : |u_p| ≤ C_up * ε)
    (hε2 : C_up * ε ≤ 1 / (2 * (δL * B_S + 1)))
    (hε3 : C_up * ε ≤ (1 + δR * δL ^ (p - 1)) /
      (4 * (1 + |δR| * B_u + δL * B_S + 2 * δL * |δR| * B_u * B_S + B_u *
        (((|δR| * B_u * (2 * μ * (1 + 2 * δL * B_u) * B_S / (1 + δR * δL ^ (p - 1)) + 1) +
          μ * B_S + 1) / c_min) * (2 * (1 + δR * δL ^ (p - 1))) / μ + 1))))
    (hε4 : δL + δR ≠ 0 → C_up * ε ≤ |δL + δR| * c_min /
      (2 * (1 + |δR| * B_u + δL * B_S + 2 * δL * |δR| * B_u * B_S + B_u *
        (((|δR| * B_u * (2 * μ * (1 + 2 * δL * B_u) * B_S / (1 + δR * δL ^ (p - 1)) + 1) +
          μ * B_S + 1) / c_min) * (2 * (1 + δR * δL ^ (p - 1))) / μ + 1)))) :
    let m := p - 1
    let Xm_hi := 2 * μ * (1 + 2 * δL * B_u) * B_S / (1 + δR * δL ^ m) + 1
    let X0_req := ((|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min) * (2 * (1 + δR * δL ^ m)) / μ + 1
    let C_rem := 1 + |δR| * B_u + δL * B_S + 2 * δL * |δR| * B_u * B_S + B_u * X0_req
    let τR := if δL + δR = 0 then -C_rem / S_m else (δL + δR) * u_m / u_p
    let trM := τR * u_p - (δL + δR) * u_m
    let D := 1 - trM + δR * δL ^ m
    let Nm := S_p + δL * (u_m * S_p - u_p * S_m)
    let N0 := 1 + δR * u_m + τR * S_m - δL * S_m1 + δL * δR * (u_m1 * S_m - u_m * S_m1)
    0 - δR * δL ^ m - 1 < trM ∧ trM < δR * δL ^ m + 1 ∧ 0 < D ∧ 0 < μ * Nm / D ∧
      (∀ uk uprev Sk : ℝ, c_min ≤ uk → |uprev| ≤ B_u → |Sk| ≤ B_S →
        uk * (μ * N0 / D) + uprev * (-δR * (μ * Nm / D)) + μ * Sk < 0) := by
  intro m Xm_hi X0_req C_rem τR trM D Nm N0
  have hBu : 0 < B_u := by linarith
  have hDp : 0 < 1 + δR * δL ^ m := by dsimp only [m]; linarith
  have hum_pos : 0 < u_m := lt_of_lt_of_le hcmin hum_ge
  have hSm_pos : 0 < S_m := lt_of_lt_of_le hcmin hSm_ge
  have hXm_hi : 0 < Xm_hi := by dsimp only [Xm_hi]; positivity
  have hX0_req : 0 < X0_req := by dsimp only [X0_req]; positivity
  have hCrem : 0 < C_rem := by dsimp only [C_rem]; positivity
  have htr_val : trM = if δL + δR = 0 then (-C_rem / S_m) * u_p else 0 := by
    dsimp only [trM, τR]; split_ifs with hz
    · rw [hz]; ring
    · field_simp [hup_ne]; ring
  have hzero_tr : |(-C_rem / S_m) * u_p| ≤ (1 + δR * δL ^ m) / 2 := by
    have hdiv : |u_p| / S_m ≤ (1 + δR * δL ^ m) / (4 * C_rem) :=
      le_trans (div_le_self (abs_nonneg _) hSm_ge1) (le_trans hup_le hε3)
    have habs_eq : |(-C_rem / S_m) * u_p| = C_rem * (|u_p| / S_m) := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hCrem, abs_of_pos hSm_pos]; ring
    have hmul : C_rem * (|u_p| / S_m) ≤ (1 + δR * δL ^ m) / 4 := by
      calc C_rem * (|u_p| / S_m) ≤ C_rem * ((1 + δR * δL ^ m) / (4 * C_rem)) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hCrem)
        _ = (1 + δR * δL ^ m) / 4 := by field_simp [ne_of_gt hCrem]
    linarith
  have htr_lo : 0 - δR * δL ^ m - 1 < trM := by
    rw [htr_val]; split_ifs with hz
    · linarith [(abs_le.mp hzero_tr).1]
    · linarith [hDp]
  have htr_hi : trM < δR * δL ^ m + 1 := by
    rw [htr_val]; split_ifs with hz
    · linarith [(abs_le.mp hzero_tr).2]
    · linarith [hDp]
  have hD_lo : (1 + δR * δL ^ m) / 2 ≤ D := by
    dsimp only [D]; rw [htr_val]; split_ifs with hz
    · linarith [(abs_le.mp hzero_tr).2]
    · linarith [hDp]
  have hD_hi : D ≤ 2 * (1 + δR * δL ^ m) := by
    dsimp only [D]; rw [htr_val]; split_ifs with hz
    · linarith [(abs_le.mp hzero_tr).1]
    · linarith [hDp]
  have hD_pos : 0 < D := by linarith
  have hup_small : |u_p| ≤ 1 / (2 * (δL * B_S + 1)) := le_trans hup_le hε2
  have hSp_ge : 1 / 2 ≤ S_p := by
    have h1 : |u_p| ≤ 1 / 2 := le_trans hup_small
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    linarith [(abs_le.mp h1).1]
  have hNm_pos : 0 < Nm := by
    have hNm_eq : Nm = S_p + δL * (u_m * S_p) + (-δL * u_p * S_m) := by dsimp only [Nm]; ring
    have ha : |-δL * u_p * S_m| ≤ δL * |u_p| * B_S := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hδL]
      exact mul_le_mul_of_nonneg_left hSm_ub (by positivity)
    have h2 : δL * |u_p| * B_S ≤ 1 / 2 := by
      calc δL * |u_p| * B_S = (δL * B_S) * |u_p| := by ring
        _ ≤ (δL * B_S) * (1 / (2 * (δL * B_S + 1))) :=
            mul_le_mul_of_nonneg_left hup_small (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h3 : 0 < δL * (u_m * S_p) := by positivity
    rw [hNm_eq]; linarith [(abs_le.mp ha).1]
  have hxm_pos : 0 < μ * Nm / D := div_pos (mul_pos hμ hNm_pos) hD_pos
  have hxm_le : μ * Nm / D ≤ Xm_hi := by
    have hNm_le : Nm ≤ (1 + 2 * δL * B_u) * B_S := by
      have hNm_eq : Nm = S_p + δL * (u_m * S_p) + (-δL * u_p * S_m) := by dsimp only [Nm]; ring
      have h1 : S_p ≤ B_S := le_trans (le_abs_self _) hSp_ub
      have h2 : u_m * S_p ≤ B_u * B_S :=
        mul_le_mul (le_trans (le_abs_self _) hum_ub) h1 (by linarith) (le_of_lt hBu)
      have h3 : δL * (u_m * S_p) ≤ δL * (B_u * B_S) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hδL)
      have hup_Bu : |u_p| ≤ B_u := by
        refine le_trans hup_small ?_
        rw [div_le_iff₀ (by positivity)]
        have hprod : B_u * (2 * (δL * B_S + 1)) = 2 * B_u + B_u * (2 * δL * B_S) := by ring
        have hnn : 0 ≤ B_u * (2 * δL * B_S) := by positivity
        linarith [hBu1]
      have ha : |-δL * u_p * S_m| ≤ δL * B_u * B_S := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hδL]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hup_Bu (le_of_lt hδL))
          hSm_ub (abs_nonneg _) (by positivity)
      have hprod : (1 + 2 * δL * B_u) * B_S = B_S + δL * (B_u * B_S) + δL * B_u * B_S := by ring
      rw [hNm_eq]; linarith [(abs_le.mp ha).2]
    have hq' : μ * Nm / D ≤ μ * ((1 + 2 * δL * B_u) * B_S) / ((1 + δR * δL ^ m) / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNm_le (le_of_lt hμ))
        (by positivity) hD_lo
    have hdb : μ * ((1 + 2 * δL * B_u) * B_S) / ((1 + δR * δL ^ m) / 2) =
        2 * μ * (1 + 2 * δL * B_u) * B_S / (1 + δR * δL ^ m) := by
      field_simp [ne_of_gt hDp]
    dsimp only [Xm_hi]; linarith
  have hrem_ub : 1 + δR * u_m - δL * S_m1 +
      δL * δR * (u_m1 * S_m - u_m * S_m1) ≤ C_rem - B_u * X0_req := by
    have h1 : δR * u_m ≤ |δR| * B_u := by
      have ha : |δR * u_m| ≤ |δR| * B_u := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hum_ub (abs_nonneg _)
      linarith [(abs_le.mp ha).2]
    have h2 : -δL * S_m1 ≤ δL * B_S := by
      have ha : |-δL * S_m1| ≤ δL * B_S := by
        rw [abs_mul, abs_neg, abs_of_pos hδL]
        exact mul_le_mul_of_nonneg_left hSm1_ub (le_of_lt hδL)
      linarith [(abs_le.mp ha).2]
    have h3 : δL * δR * (u_m1 * S_m - u_m * S_m1) ≤ 2 * δL * |δR| * B_u * B_S := by
      have h4 : |u_m1 * S_m - u_m * S_m1| ≤ 2 * B_u * B_S := by
        calc |u_m1 * S_m - u_m * S_m1| ≤ |u_m1 * S_m| + |u_m * S_m1| := abs_sub _ _
          _ = |u_m1| * |S_m| + |u_m| * |S_m1| := by rw [abs_mul, abs_mul]
          _ ≤ B_u * B_S + B_u * B_S := add_le_add
              (mul_le_mul hum1_ub hSm_ub (abs_nonneg _) (le_of_lt hBu))
              (mul_le_mul hum_ub hSm1_ub (abs_nonneg _) (le_of_lt hBu))
          _ = 2 * B_u * B_S := by ring
      have ha : |δL * δR * (u_m1 * S_m - u_m * S_m1)| ≤ 2 * δL * |δR| * B_u * B_S := by
        rw [abs_mul, abs_mul, abs_of_pos hδL]
        calc δL * |δR| * |u_m1 * S_m - u_m * S_m1| ≤ δL * |δR| * (2 * B_u * B_S) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 2 * δL * |δR| * B_u * B_S := by ring
      linarith [(abs_le.mp ha).2]
    dsimp only [C_rem]; linarith
  have hN0_le : N0 ≤ -X0_req := by
    have hN0_eq : N0 = (1 + δR * u_m - δL * S_m1 +
        δL * δR * (u_m1 * S_m - u_m * S_m1)) + τR * S_m := by
      dsimp only [N0]; clear_value τR; ring
    rw [hN0_eq]
    have hBX : X0_req ≤ B_u * X0_req := le_mul_of_one_le_left (le_of_lt hX0_req) hBu1
    by_cases hz : δL + δR = 0
    · have hτR_eq : τR * S_m = -C_rem := by
        dsimp only [τR]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
        field_simp [ne_of_gt hSm_pos]
      linarith
    · have habs_pos : 0 < |δL + δR| := abs_pos.mpr hz
      have hneg : (δL + δR) * u_p < 0 := hprod_neg hz
      have hup_le' : |u_p| ≤ |δL + δR| * c_min / (2 * C_rem) := le_trans hup_le (hε4 hz)
      have hb1 : C_rem * |u_p| ≤ |δL + δR| * c_min := by
        calc C_rem * |u_p| ≤ (2 * C_rem) * (|δL + δR| * c_min / (2 * C_rem)) :=
              mul_le_mul (by linarith) hup_le' (abs_nonneg _) (by positivity)
          _ = |δL + δR| * c_min := by field_simp [ne_of_gt hCrem]
      have hb2 : C_rem * u_p ^ 2 ≤ -((δL + δR) * u_p) * (u_m * S_m) := by
        have habs_prod : -((δL + δR) * u_p) = |δL + δR| * |u_p| := by
          rw [← abs_of_neg hneg, abs_mul]
        have hsq_abs : u_p ^ 2 = |u_p| ^ 2 := (sq_abs u_p).symm
        have hucm : c_min ≤ u_m * S_m := by
          simpa using mul_le_mul hum_ge hSm_ge1 zero_le_one (le_of_lt hum_pos)
        rw [habs_prod, hsq_abs]
        calc C_rem * |u_p| ^ 2 = (C_rem * |u_p|) * |u_p| := by ring
          _ ≤ (|δL + δR| * c_min) * |u_p| :=
              mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
          _ ≤ (|δL + δR| * (u_m * S_m)) * |u_p| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hucm (le_of_lt habs_pos)) (abs_nonneg _)
          _ = |δL + δR| * |u_p| * (u_m * S_m) := by ring
      have hτR_le : τR * S_m ≤ -C_rem := by
        have hup2 : 0 < u_p ^ 2 := sq_pos_of_ne_zero hup_ne
        have heq : τR * S_m = ((δL + δR) * u_p) * (u_m * S_m) / u_p ^ 2 := by
          dsimp only [τR]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
          field_simp [hup_ne]
        rw [heq, div_le_iff₀ hup2]; linarith
      linarith
  have hX0_def : X0_req =
      ((|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min) * (2 * (1 + δR * δL ^ m)) / μ + 1 := rfl
  clear_value Xm_hi X0_req C_rem τR trM D Nm N0
  have hx0_le : μ * N0 / D ≤ -((|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min) := by
    let K : ℝ := (|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min
    have hK : 0 < K := by dsimp only [K]; positivity
    have hKD : K * D ≤ μ * X0_req := by
      have h1 : K * D ≤ K * (2 * (1 + δR * δL ^ m)) :=
        mul_le_mul_of_nonneg_left hD_hi (le_of_lt hK)
      have h2 : K * (2 * (1 + δR * δL ^ m)) = μ * (K * (2 * (1 + δR * δL ^ m)) / μ) := by
        field_simp [ne_of_gt hμ]
      have h3 : K * (2 * (1 + δR * δL ^ m)) / μ ≤ X0_req := by
        rw [hX0_def]; dsimp only [K]; linarith
      have h4 : μ * (K * (2 * (1 + δR * δL ^ m)) / μ) ≤ μ * X0_req :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hμ)
      linarith
    have hmul_N0 : μ * N0 ≤ μ * (-X0_req) := mul_le_mul_of_nonneg_left hN0_le (le_of_lt hμ)
    rw [div_le_iff₀ hD_pos]; linarith
  refine ⟨htr_lo, htr_hi, hD_pos, hxm_pos, fun uk uprev Sk huk huprev hSk ↦ ?_⟩
  let K : ℝ := (|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min
  have hK : 0 < K := by dsimp only [K]; positivity
  have hterm1 : uk * (μ * N0 / D) ≤ -(|δR| * B_u * Xm_hi + μ * B_S + 1) := by
    have h1 : uk * (μ * N0 / D) ≤ uk * (-K) :=
      mul_le_mul_of_nonneg_left hx0_le (le_trans (le_of_lt hcmin) huk)
    have h2 : uk * (-K) ≤ c_min * (-K) := by
      rw [mul_neg, mul_neg, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_right huk (le_of_lt hK)
    have h3 : c_min * (-K) = -(|δR| * B_u * Xm_hi + μ * B_S + 1) := by
      dsimp only [K]; field_simp [ne_of_gt hcmin]
    linarith
  have hterm2 : uprev * (-δR * (μ * Nm / D)) ≤ |δR| * B_u * Xm_hi := by
    have ha : |uprev * (-δR * (μ * Nm / D))| ≤ |δR| * B_u * Xm_hi := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hxm_pos]
      calc |uprev| * (|δR| * (μ * Nm / D)) ≤ B_u * (|δR| * Xm_hi) :=
            mul_le_mul huprev (mul_le_mul_of_nonneg_left hxm_le (abs_nonneg _))
              (by positivity) (le_of_lt hBu)
        _ = |δR| * B_u * Xm_hi := by ring
    linarith [(abs_le.mp ha).2]
  have hterm3 : μ * Sk ≤ μ * B_S := by
    have ha : |μ * Sk| ≤ μ * B_S := by
      rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hSk (le_of_lt hμ)
    linarith [(abs_le.mp ha).2]
  linarith

/-- For every `p ≥ 2`, `(δ_L, δ_R) ∈ Q_4` strictly above `γ_p`, and `μ > 0`, there exist parameters
`(τ_L, τ_R)` for which `bcnfMap` admits a strictly admissible (`x_0, …, x_{p-2} < 0 < x_{p-1}`),
Schur-stable `L^(p-1) R`-cycle (`\S 4`, lines 669–730). -/
theorem exists_admissibleSchurLPowerRCycle {p : ℕ} (hp : 2 ≤ p) {δL δR μ : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (habove : gammaPCurve p δL < δR) (hμ : 0 < μ) :
    ∃ τL τR : ℝ, ∃ z : Fin p → ℝ × ℝ,
      (∀ k : Fin (p - 1), (z ⟨k.1, by omega⟩).1 < 0) ∧
      0 < (z ⟨p - 1, by omega⟩).1 ∧
      (∀ k : Fin (p - 1), bcnfMap τL δL τR δR μ (z ⟨k.1, by omega⟩) = z ⟨k.1 + 1, by omega⟩) ∧
      bcnfMap τL δL τR δR μ (z ⟨p - 1, by omega⟩) = z ⟨0, by omega⟩ ∧
      IsSchurMatrix2 (lPowerRMatrix p τL δL τR δR) := by
  rcases mem_fourthQuadrant_iff.mp hq with ⟨hδL, hδR⟩
  rw [gammaPCurve_def, div_lt_iff₀ (pow_pos hδL _)] at habove
  let sgn : ℝ := if 0 < δL + δR then 1 else -1
  have hsgn : sgn = -1 ∨ sgn = 1 := by dsimp only [sgn]; split_ifs <;> simp
  obtain ⟨B_u, B_S, c_min, C_up, hBu1, hBS, hcmin, hCup, hest⟩ := lucas_trig_estimates hp hδL hsgn
  let m := p - 1
  let Xm_hi := 2 * μ * (1 + 2 * δL * B_u) * B_S / (1 + δR * δL ^ m) + 1
  let X0_req := ((|δR| * B_u * Xm_hi + μ * B_S + 1) / c_min) * (2 * (1 + δR * δL ^ m)) / μ + 1
  let C_rem := 1 + |δR| * B_u + δL * B_S + 2 * δL * |δR| * B_u * B_S + B_u * X0_req
  have hDp : 0 < 1 + δR * δL ^ m := by dsimp only [m]; linarith
  have hXm_hi : 0 < Xm_hi := by dsimp only [Xm_hi]; positivity
  have hX0_req : 0 < X0_req := by dsimp only [X0_req]; positivity
  have hCrem : 0 < C_rem := by dsimp only [C_rem]; positivity
  let B_ε := min (Real.pi / (2 * (p : ℝ) ^ 2))
    (min (1 / (2 * (δL * B_S + 1) * C_up))
      (min ((1 + δR * δL ^ m) / (4 * C_rem * C_up))
        (if δL + δR = 0 then 1 else |δL + δR| * c_min / (2 * C_rem * C_up))))
  have hBε : 0 < B_ε := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    dsimp only [B_ε]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
    split_ifs with hz
    · exact zero_lt_one
    · have := abs_pos.mpr hz; positivity
  let ε := B_ε / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε_le : ε ≤ B_ε := by dsimp only [ε]; linarith
  have hε1 : ε ≤ Real.pi / (2 * (p : ℝ) ^ 2) := le_trans hε_le (min_le_left _ _)
  obtain ⟨hu_ub, hS_ub, hu_pos, hup_sgn, hup_le⟩ := hest hε0 hε1
  let τL := 2 * Real.sqrt δL * Real.cos (Real.pi / (p : ℝ) + sgn * ε)
  let u := lucasSeq τL δL
  let S := lucasSum τL δL
  have hSp_eq : S p = S m + u p := by
    have hmp : m + 1 = p := by omega
    rw [← hmp]; exact lucasSum_succ τL δL m
  have hup_ne : u p ≠ 0 := by
    intro h0; dsimp only [u] at h0; rw [h0, mul_zero] at hup_sgn; exact lt_irrefl 0 hup_sgn
  have hprod_neg : δL + δR ≠ 0 → (δL + δR) * u p < 0 := by
    intro hz; dsimp only [u, τL]; dsimp only [sgn] at hup_sgn ⊢; split_ifs at hup_sgn ⊢ with hpos
    · nlinarith
    · push Not at hpos; have : δL + δR < 0 := lt_of_le_of_ne hpos hz; nlinarith
  have hSm_ge1 : 1 ≤ S m := by
    have hm1 : 1 ≤ m := by omega
    have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm1
    have hu1 : u 1 = 1 := by simp [u, lucasSeq]
    have hnonneg : ∀ j ∈ Finset.range m, 0 ≤ u (j + 1) := fun j hj ↦
      le_of_lt (hu_pos (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)).2
    have hle := Finset.single_le_sum hnonneg hmem
    dsimp only [S, lucasSum]; linarith
  have hSm_ge : c_min ≤ S m := by
    have hm1 : 1 ≤ m := by omega
    have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range m, 0 ≤ u (j + 1) := fun j hj ↦
      le_of_lt (hu_pos (j + 1) (by omega) (by rw [Finset.mem_range] at hj; omega)).2
    have hle := Finset.single_le_sum hnonneg hmem
    rw [(by omega : (m - 1) + 1 = m)] at hle
    have hum_ge := (hu_pos m hm1 le_rfl).1
    dsimp only [S, lucasSum] at hle ⊢; linarith
  have hε2 : C_up * ε ≤ 1 / (2 * (δL * B_S + 1)) := by
    have h1 := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc C_up * ε ≤ C_up * (1 / (2 * (δL * B_S + 1) * C_up)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hCup)
      _ = 1 / (2 * (δL * B_S + 1)) := by field_simp [ne_of_gt hCup]
  have hε3 : C_up * ε ≤ (1 + δR * δL ^ m) / (4 * C_rem) := by
    have h1 := le_trans hε_le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc C_up * ε ≤ C_up * ((1 + δR * δL ^ m) / (4 * C_rem * C_up)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hCup)
      _ = (1 + δR * δL ^ m) / (4 * C_rem) := by field_simp [ne_of_gt hCup]
  have hε4 : δL + δR ≠ 0 → C_up * ε ≤ |δL + δR| * c_min / (2 * C_rem) := by
    intro hz
    have h1 := le_trans hε_le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)] at h1
    calc C_up * ε ≤ C_up * (|δL + δR| * c_min / (2 * C_rem * C_up)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hCup)
      _ = |δL + δR| * c_min / (2 * C_rem) := by field_simp [ne_of_gt hCup]
  obtain ⟨htr_lo, htr_hi, hD_pos, hxm_pos, hleft_neg⟩ :=
    lPowerR_scalar_bounds hδL habove hμ hBu1 hBS hcmin hSp_eq
      (hu_ub (m - 1) (by omega)) (hu_pos m (by omega) le_rfl).1 (hu_ub m (by omega))
      (hS_ub (m - 1) (by omega)) hSm_ge1 hSm_ge (hS_ub m (by omega)) (hS_ub p le_rfl)
      hup_ne hprod_neg hup_le hε2 hε3 hε4
  let τR := if δL + δR = 0 then -C_rem / S m else (δL + δR) * u m / u p
  obtain ⟨hxm_eq, hcyc⟩ := lPowerR_cycle_of_coords hp μ (ne_of_gt hD_pos)
  let D := 1 - (τR * u p - (δL + δR) * u m) + δR * δL ^ m
  let Nm := S p + δL * (u m * S p - u p * S m)
  let N0 := 1 + δR * u m + τR * S m - δL * S (m - 1) +
    δL * δR * (u (m - 1) * S m - u m * S (m - 1))
  let xm := μ * Nm / D
  let x0 := μ * N0 / D
  let y0 := -δR * xm
  let z : Fin p → ℝ × ℝ := fun k ↦
    (u (k.1 + 1) * x0 + u k.1 * y0 + μ * S k.1,
      if k.1 = 0 then y0 else -δL * u k.1 * x0 - δL * u (k.1 - 1) * y0 - μ * δL * S (k.1 - 1))
  have hleft_all : ∀ k : Fin (p - 1), (z ⟨k.1, by omega⟩).1 < 0 := fun k ↦ by
    dsimp only [z, x0, y0, xm, N0, Nm, D]
    exact hleft_neg (u (k.1 + 1)) (u k.1) (S k.1)
      (hu_pos (k.1 + 1) (by omega) (by omega)).1 (hu_ub k.1 (by omega)) (hS_ub k.1 (by omega))
  have hright_pos : 0 < (z ⟨p - 1, by omega⟩).1 := by
    change 0 < (z ⟨m, by omega⟩).1
    rw [hxm_eq]
    exact hxm_pos
  obtain ⟨hstep_left, hstep_right⟩ := hcyc hleft_all hright_pos
  refine ⟨τL, τR, z, hleft_all, hright_pos, hstep_left, hstep_right, ?_⟩
  rw [isSchurMatrix2_lPowerRMatrix_iff p hq, det_lPowerRMatrix, trace_lPowerRMatrix_of_ge_two hp]
  exact ⟨habove, by linarith [htr_lo], htr_hi⟩

/-- Specialization of `exists_admissibleSchurLPowerRCycle` to the normalized parameter `μ = 1`
(`NoninvertibleBCNF1.tex`, lines 669–730). -/
theorem exists_admissibleSchurLPowerRCycle_one {p : ℕ} (hp : 2 ≤ p) {δL δR : ℝ}
    (hq : (δL, δR) ∈ fourthQuadrant) (habove : gammaPCurve p δL < δR) :
    ∃ τL τR : ℝ, ∃ z : Fin p → ℝ × ℝ,
      (∀ k : Fin (p - 1), (z ⟨k.1, by omega⟩).1 < 0) ∧
      0 < (z ⟨p - 1, by omega⟩).1 ∧
      (∀ k : Fin (p - 1), bcnfMap τL δL τR δR 1 (z ⟨k.1, by omega⟩) = z ⟨k.1 + 1, by omega⟩) ∧
      bcnfMap τL δL τR δR 1 (z ⟨p - 1, by omega⟩) = z ⟨0, by omega⟩ ∧
      IsSchurMatrix2 (lPowerRMatrix p τL δL τR δR) :=
  exists_admissibleSchurLPowerRCycle hp hq habove zero_lt_one

end Papers.arxiv_2210_14445
