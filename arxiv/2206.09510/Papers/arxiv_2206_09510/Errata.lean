module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2206_09510.PantographGlobal
public import Papers.arxiv_2206_09510.SkewEvolutes

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Discrepancy Witnesses and Repaired Statements for `arXiv:2206.09510v1`

This module records compiling Lean 4 counterexamples on genuine mathematical objects for four
compiled-source discrepancies in Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's
angle of inclination* (`arXiv:2206.09510v1`, `main.tex`), paired with
references to their sharp repaired counterparts:

1. **Line 240 (`\eqref{SkewSimi}` parameter shift)**: relabeling `α = β - π / 2` omits `+ φ`.
2. **Lines 442–448 (`\eqref{TanEst}` tangent power-series indexing)**: the formula
   `2 * (2 ^ (2 * n) - 1) / π ^ (2 * n) * ζ (2 * n)` is shifted by one index relative to
   `θ ^ (2 * n + 1)` (giving `0` at `n = 0` and `1` instead of `1 / 3` at `n = 1`).
3. **Lines 450–478 (Lemma `\ref{SolQ}` and `\eqref{anRec}`)**: the same-sign claim fails at
   `k ∈ {-3, -2, -1}` (where `a_{k+2}` has opposite sign to `a_k`, e.g., `a₁ = -1 / 21 < 0` at
   `k = -1`) and at `k = 0` (`a_{2j} = 0` for `j ≥ 1`); the opposite-parity vanishing claim admits
   nonzero `a_{-2}` at `k = -3`; the literal recursion upper limit `⌊(n - 1) / 2⌋` omits active
   terms for `k < 0`; and the denominator `2 ^ (n + 3) * a - n - 4` is strictly negative for
   `k ≤ -4` (`n > k`), with linear growth `-m` at `k = -4, a = 0`.
4. **Line 480 (Theorem in Section 5)**: the statement references the auxiliary equation
   `\eqref{RefPantQ}` instead of the mirror pantograph equation `\eqref{RefPant}`.

## Main declarations

* `Papers.arxiv_2206_09510.erratum_skew_relabeling_alpha`
* `Papers.arxiv_2206_09510.erratum_tanCoeff_index_shift`
* `Papers.arxiv_2206_09510.erratum_solQ_neg_one_opposite_sign`
* `Papers.arxiv_2206_09510.erratum_solQ_zero_vanishing`
* `Papers.arxiv_2206_09510.erratum_solQ_neg_three_opposite_parity`
* `Papers.arxiv_2206_09510.erratum_solQ_neg_four_denom_neg`
* `Papers.arxiv_2206_09510.erratum_solQ_rec_upper_bound_omits_term`
* `Papers.arxiv_2206_09510.erratum_global_thm_eq_label_m0`

## Source correspondence

* `main.tex` (ll. 240, 442–480).

## Formalization notes

All four items are documented collegially under `## Formalization Notes` in
`Papers/arxiv_2206_09510/README.md`.
-/

public section

open Filter
open scoped Real

namespace Papers.arxiv_2206_09510

/-! ### 1. Parameter relabeling shift in `\eqref{SkewSimi}` (l. 240) -/

/-- Disproof of the constant-tilt similarity relabeling `α = β - π / 2` (omitting `+ φ₀`):
for the exponential curve `R(θ) = exp θ` with constant tilting angle `φ₀ = π / 4`, `β = 0`, and
`sgn = 1`, `SimEq` holds with similarity factor `a = √2 * exp (-π / 4)`, whereas substituting
`α = β - π / 2 = -π / 2` into `cos φ₀ * R' θ + sin φ₀ * R θ = a * R (θ - α)` violates the
equation at every `θ : ℝ`. -/
theorem erratum_skew_relabeling_alpha :
    let R : ℝ → ℝ := fun θ ↦ Real.exp θ
    let φ₀ : ℝ := π / 4
    let β : ℝ := 0
    let a : ℝ := Real.sqrt 2 * Real.exp (-(π / 4))
    let α_lit : ℝ := β - π / 2
    (∀ θ : ℝ, SimEq R R (fun _ ↦ φ₀) (fun _ ↦ 0) (fun _ ↦ 0) a β 1 θ) ∧
      (∀ θ : ℝ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ ≠ a * R (θ - α_lit)) := by
  intro R φ₀ β a α_lit
  have hcos_sin : Real.cos φ₀ + Real.sin φ₀ = Real.sqrt 2 := by
    dsimp [φ₀]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  refine ⟨fun θ ↦ ?_, fun θ heq ↦ ?_⟩
  · rw [simEq_const_tilt_iff]
    simp only [Int.cast_one, one_mul, R, φ₀, β, a]
    rw [show θ - (0 - π / 2 + π / 4) = θ + π / 4 by ring, Real.exp_add,
      show Real.sqrt 2 * Real.exp (-(π / 4)) * (Real.exp θ * Real.exp (π / 4)) =
          Real.sqrt 2 * Real.exp θ by
        rw [mul_assoc (Real.sqrt 2), mul_left_comm (Real.exp (-(π / 4))), ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]]
    linear_combination Real.exp θ * hcos_sin
  · have hd : deriv R θ = Real.exp θ := congrFun Real.deriv_exp θ
    rw [hd] at heq
    have h1 : Real.cos φ₀ * R θ + Real.sin φ₀ * R θ = Real.sqrt 2 * Real.exp θ := by
      dsimp [R]
      linear_combination Real.exp θ * hcos_sin
    have h2 : a * R (θ - α_lit) = Real.sqrt 2 * Real.exp (π / 4) * Real.exp θ := by
      dsimp [a, R, α_lit, β]
      rw [show θ - (0 - π / 2) = θ + π / 2 by ring, mul_assoc,
        ← Real.exp_add, show -(π / 4) + (θ + π / 2) = π / 4 + θ by ring, Real.exp_add]
      ring
    rw [h1, h2] at heq
    have hcancel : Real.exp (π / 4) = 1 := by
      have hpos : Real.sqrt 2 * Real.exp θ ≠ 0 := mul_ne_zero (by positivity) (Real.exp_ne_zero θ)
      apply mul_left_cancel₀ hpos
      linarith
    have hpi4 : (0 : ℝ) < π / 4 := by positivity
    exact (Real.one_lt_exp_iff.mpr hpi4).ne' hcancel

/-! ### 2. Index shift in the `\tan θ` power-series coefficient formula (ll. 442–448) -/

/-- Disproof of the unshifted formula `2 * (2 ^ (2 * n) - 1) / π ^ (2 * n) * ζ (2 * n)` as the
coefficient of `θ ^ (2 * n + 1)` in `\tan θ`:
at `n = 0` it evaluates to `0 ≠ 1 = iteratedDeriv 1 Real.tan 0 = tanSeriesCoeff 0`, and at
`n = 1` it evaluates to `1 ≠ 1 / 3 = iteratedDeriv 3 Real.tan 0 / 6 = tanSeriesCoeff 1`. -/
theorem erratum_tanCoeff_index_shift :
    let paperTau : ℕ → ℝ := fun n ↦
      2 * ((2 : ℝ) ^ (2 * n) - 1) / Real.pi ^ (2 * n) * (riemannZeta ((2 * n : ℕ) : ℝ)).re
    paperTau 0 = 0 ∧
      iteratedDeriv 1 Real.tan 0 = 1 ∧
      Real.tanSeriesCoeff 0 = 1 ∧
      paperTau 0 ≠ Real.tanSeriesCoeff 0 ∧
      paperTau 1 = 1 ∧
      iteratedDeriv 3 Real.tan 0 / 6 = 1 / 3 ∧
      Real.tanSeriesCoeff 1 = 1 / 3 ∧
      paperTau 1 ≠ Real.tanSeriesCoeff 1 := by
  intro paperTau
  have hp0 : paperTau 0 = 0 := by simp [paperTau]
  have hp1 : paperTau 1 = 1 := by
    dsimp [paperTau]
    have hz2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
      rw [riemannZeta_two]
      have hpi : ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = (((Real.pi ^ 2 / 6 : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hpi, Complex.ofReal_re]
    norm_num
    rw [hz2]
    field_simp [Real.pi_ne_zero]
  have hd3 : iteratedDeriv 3 Real.tan 0 / 6 = 1 / 3 := by
    rw [Real.iteratedDeriv_tan_three_zero]
    norm_num
  refine ⟨hp0, Real.iteratedDeriv_tan_one_zero, Real.tanSeriesCoeff_zero, ?_, hp1, hd3,
    Real.tanSeriesCoeff_one, ?_⟩
  · rw [hp0, Real.tanSeriesCoeff_zero]; norm_num
  · rw [hp1, Real.tanSeriesCoeff_one]; norm_num

/-! ### 3. Discrepancies in Lemma `\ref{SolQ}` and `\eqref{anRec}` (ll. 450–478) -/

/-- Counterexample at `k = -1`, `a = 3 / 4`, `a_{-1} = 1 > 0`:
the unique Laurent solution to `tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)` has `θ ^ 1`
coefficient `-1 / 21 < 0`, strictly opposite in sign to `a_{-1} = 1` (contradicting the claim that
all same-parity coefficients have the same sign as `a_k`). -/
theorem erratum_solQ_neg_one_opposite_sign :
    IsAuxPantographSolOn (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (3 / 4)
        (auxPantographSol (-1) 1 0) ∧
      auxPantographCoeff (-1) 1 0 0 = 1 ∧
      auxPantographCoeff (-1) 1 0 2 = -1 / 21 ∧
      auxPantographCoeff (-1) 1 0 0 * auxPantographCoeff (-1) 1 0 2 < 0 := by
  refine ⟨auxPantographSol_neg_one_witness.2.2, by simp, auxPantographSol_neg_one_witness.2.1, ?_⟩
  rw [auxPantographSol_neg_one_witness.2.1]
  simp only [auxPantographCoeff_zero]
  norm_num

/-- Counterexample at `k = 0`, `a = 1 / 2`, `a₀ = 1 > 0`:
the unique analytic solution to `tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)` is constant `1`, so
every higher even coefficient `a_{2j}` (`j ≥ 1`) vanishes rather than being strictly positive or
nonzero. -/
theorem erratum_solQ_zero_vanishing :
    IsAuxPantographSolOn (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (1 / 2)
        (auxPantographSol 0 1 0) ∧
      auxPantographCoeff 0 1 0 0 = 1 ∧
      ∀ m : ℕ, 1 ≤ m → auxPantographCoeff 0 1 0 m = 0 :=
  ⟨by simpa only [pantographRatio_zero] using isAuxPantographSolOn_auxPantographSol 0 1 0,
    by simp, fun _ hm ↦ auxPantographCoeff_zero_eq_zero hm 1 0⟩

/-- Counterexample at `k = -3`, `a = 1`:
the two-parameter Laurent solution with `a_{-3} = 1` and `a_{-2} = 1` solves the auxiliary
pantograph equation `tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)` while having a nonzero
opposite-parity coefficient `a_{-2} = 1 ≠ 0`. -/
theorem erratum_solQ_neg_three_opposite_parity :
    IsAuxPantographSolOn (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) 1
        (auxPantographSol (-3) 1 1) ∧
      auxPantographCoeff (-3) 1 1 0 = 1 ∧
      auxPantographCoeff (-3) 1 1 1 = 1 ∧
      auxPantographCoeff (-3) 1 1 1 ≠ 0 :=
  ⟨auxPantographSol_neg_three_two_param_witness.2.2.2.2.2, by simp, by simp, by simp⟩

/-- Counterexample at `k = -4`, `a = 0`:
for every `m ≥ 1` (`n = -4 + m > -4`), the recurrence denominator `2 ^ (n + 3) * a - n - 4` is
strictly negative (`-m < 0`) and grows only linearly in `m`, so both the claim of strict
positivity and the convergence ratio `((n - ⌊n / 2⌋) * ⌊n / 2⌋) / (2 ^ (n + 4) * a - n - 5) *
(π ^ 2 / 3)` fail to stay positive or bounded above by `1` as `n → ∞`. -/
theorem erratum_solQ_neg_four_denom_neg :
    pantographRatio (-4) = 0 ∧
      (∀ m : ℕ, 1 ≤ m → auxPantographDenom (-4) m = -(m : ℝ) ∧ auxPantographDenom (-4) m < 0) ∧
      (∀ n : ℕ, 2 ≤ n →
        ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) * ((n / 2 : ℕ) : ℝ) /
          (-((n : ℝ) + 5)) * (Real.pi ^ 2 / 3) < 0) := by
  refine ⟨pantographRatio_neg_four, fun m hm ↦ ?_, fun n hn ↦ ?_⟩
  · have h : auxPantographDenom (-4) m = -(m : ℝ) := by
      rw [auxPantographDenom_eq]; norm_num
    refine ⟨h, ?_⟩
    rw [h, neg_lt_zero]
    exact_mod_cast hm
  · have hhalf_ge : 1 ≤ n / 2 := by omega
    have hhalf_le : n / 2 < n := by omega
    have hnum : 0 < ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) * ((n / 2 : ℕ) : ℝ) := by
      apply mul_pos
      · have : ((n / 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hhalf_le
        linarith
      · exact_mod_cast hhalf_ge
    have hden : -((n : ℝ) + 5) < 0 := neg_lt_zero.mpr (by positivity)
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum hden) (by positivity)

/-- Disproof of the literal recurrence upper summation bound `⌊(n - 1) / 2⌋`:
at `k = -1`, `n = 1` (`m = 2`), `Int.floor ((1 - 1 : ℝ) / 2) = 0`, so the literal sum over
`1 ≤ i ≤ 0` evaluates to `0`, whereas the actual coefficient is `a_1 = -1 / 21 ≠ 0` from the
`i = 1` term (the exact bound is `⌊(n - k) / 2⌋`). -/
theorem erratum_solQ_rec_upper_bound_omits_term :
    Int.floor (((1 : ℝ) - 1) / 2) = 0 ∧
      Finset.Icc (1 : ℤ) (Int.floor (((1 : ℝ) - 1) / 2)) = ∅ ∧
      auxPantographCoeff (-1) 1 0 2 = -1 / 21 ∧
      auxPantographCoeff (-1) 1 0 2 ≠ 0 := by
  have hfl : Int.floor (((1 : ℝ) - 1) / 2) = 0 := by norm_num
  refine ⟨hfl, ?_, auxPantographSol_neg_one_witness.2.1, ?_⟩
  · rw [hfl]; rfl
  · rw [auxPantographSol_neg_one_witness.2.1]; norm_num

/-! ### 4. Equation-label mismatch in the Section 5 Global Theorem (l. 480) -/

/-- Counterexample showing why the global analytic theorem at order `m : ℕ` applies to the mirror
pantograph equation `sin θ * R'(θ) = 4 * a * R(2 * θ) - 3 * cos θ * R(θ)` rather than the
auxiliary pantograph equation `tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)`:
at `m = 0` and `a = (0 + 3) / 2 ^ (0 + 2) = 3 / 4`, there is NO analytic function `Q` near `0`
with `Q 0 ≠ 0` (`Q(θ) ~ θ^0`) solving `IsAuxPantographSolOn (ball 0 ε \ {0}) (3 / 4) Q`, whereas
the mirror pantograph equation DOES admit the unique global analytic solution
`globalMirrorPantograph 0 1`. -/
theorem erratum_global_thm_eq_label_m0 :
    ((0 : ℝ) + 3) / (2 : ℝ) ^ (0 + 2) = 3 / 4 ∧
      (¬ ∃ (Q : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ AnalyticAt ℝ Q 0 ∧ Q 0 ≠ 0 ∧
        IsAuxPantographSolOn (Metric.ball 0 ε \ {0}) (3 / 4) Q) ∧
      (AnalyticOnNhd ℝ (globalMirrorPantograph 0 1) Set.univ ∧
        HasOrderAtZero (globalMirrorPantograph 0 1) 0 ∧
        IsMirrorPantographSolOn (Set.Ici 0) (3 / 4) (globalMirrorPantograph 0 1)) := by
  refine ⟨by norm_num, ?_,
    ⟨analyticOnNhd_globalMirrorPantograph 0 1,
      hasOrderAtZero_globalMirrorPantograph 0 one_ne_zero,
      by simpa only [mirrorRatio_zero] using isMirrorPantographSolOn_globalMirrorPantograph 0 1⟩⟩
  rintro ⟨Q, ε, hε, hQ, hQ0, hsol⟩
  have heq : (3 / 4 : ℝ) = pantographRatio 0 :=
    (isAuxPantographSolOn_analytic_uniqueness hε hQ hQ0
      (Eventually.of_forall fun θ ↦ by simp) hsol).1
  rw [pantographRatio_zero] at heq
  norm_num at heq

end Papers.arxiv_2206_09510
