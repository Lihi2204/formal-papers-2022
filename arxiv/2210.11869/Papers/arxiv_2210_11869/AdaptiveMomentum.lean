module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_11869.OneStepSynthesis

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adaptive Momentum Formula, Constant-Momentum Trade-Offs, and Regime Analysis

Formalization of the adaptive momentum selection rule, step-size fracture optimization,
constant-$\beta$ variance-versus-smoothness trade-offs, and analytical regime properties of the
adaptive schedule from Section 4 (`short_sections/synthesis.tex`) and Appendix A
(`short_sections/additional_theory.tex`, lines 1–17) of Dmitry A. Pasechnyuk, Alexander Gasnikov,
and Martin Takáč, *"Effects of momentum scaling for SGD"* (`arXiv:2210.11869v1`).

## Main declarations

* `stepBranchSmooth`, `stepBranchVar`, `fractureBetaRoot`,
  `isGreatest_range_min_stepBranch`: smoothness and variance step-size branches and the
  unique fracture root maximizing their minimum.
* `adaptiveBetaUnclamped`, `adaptiveBetaFormula`,
  `adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot`,
  `exists_adaptiveBetaUnclamped_ne_fractureBetaRoot`,
  `exists_adaptiveBetaUnclamped_planar_counterexample`,
  `stepBranchVar_le_quad_div`, `quad_div_le_variance_step_bound`,
  `stepBranchVar_le_variance_step_bound`: adaptive momentum formula, $(1 + \kappa_t)$
  fracture discrepancy, planar counterexample, and conservative-decay rational step-size chain.
* `fixedDeltaVarPenalty`, `strictAntiOn_fixedDeltaVarPenalty_Icc`,
  `isGreatest_fixedDeltaVarPenalty_Icc`, `isLeast_fixedDeltaVarPenalty_Icc`:
  fixed-$\delta_t^+$ variance penalty $1 + \frac{1 - \beta}{1 / \delta_t^+ + \beta}$, its strict
  antitonicity on $[0, 1]$, maximum $1 + \delta_t^+$ at $\beta = 0$, and minimum $1$ at $\beta = 1$.
* `constBetaVarPenalty`, `isLeast_constBetaVarPenalty_Icc`,
  `isLeast_smoothMultiplier_Icc`,
  `isGreatest_one_add_constBetaVarPenalty_Icc`: constant-$\beta$ variance and
  smoothness
  extrema and worst-case variance multiplier $1 + \frac{1}{2}(\sqrt{\kappa + 1} - 1)$.
* `adaptiveBetaUnclamped_nonpos_iff`, `adaptiveBetaUnclamped_neg_iff`,
  `adaptiveBetaUnclamped_zero_grad`, `tendsto_adaptiveBetaUnclamped_zero`,
  `adaptiveBetaUnclamped_zero_lt_one_iff`,
  `strictMono_adaptiveBetaUnclamped_kappa`,
  `strictAntiOn_adaptiveBetaUnclamped_chi`: analytical regime thresholds, zero-gradient
  limit, unit-interval characterization, and monotonicity in $\kappa_t$ and $\chi_t$.

## Source correspondence

* `short_sections/onestep.tex` (remark after `\ref{variance}`, line 68):
  `fixedDeltaVarPenalty`, `strictAntiOn_fixedDeltaVarPenalty_Icc`,
  `isGreatest_fixedDeltaVarPenalty_Icc`, `isLeast_fixedDeltaVarPenalty_Icc`.
* `short_sections/synthesis.tex` (`\label{beta_formula}`, lines 14, 19–25) &
  `short_sections/omitted_proofs.tex` (lines 153–156): `stepBranchSmooth`, `stepBranchVar`,
  `fractureBetaRoot`, `adaptiveBetaUnclamped`, `adaptiveBetaFormula`, `stepBranchVar_le_quad_div`,
  `quad_div_le_variance_step_bound`.
* `short_sections/additional_theory.tex` (lines 1–17): `constBetaVarPenalty` extrema and
  `adaptiveBetaUnclamped` nonpositivity, limit, unit bound, and monotonicity.

## Formalization notes

One statement discrepancy in `arXiv:2210.11869v1` is documented with verified counterexamples on
`ℝ` and `EuclideanSpace ℝ (Fin 2)` (see `Papers/arxiv_2210_11869/README.md`):

* **$(1 + \kappa_t)$ factor in `\eqref{beta_formula}`** (`short_sections/synthesis.tex`,
  lines 19–25): solving `stepBranchSmooth = stepBranchVar` yields `fractureBetaRoot`, whereas the
  unclamped branch of `\eqref{beta_formula}` (`adaptiveBetaUnclamped`) equals
  $(1 + \kappa_t) \cdot \mathrm{fractureBetaRoot}$
  (`adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot`,
  `exists_adaptiveBetaUnclamped_planar_counterexample`). Appendix A lines 15–17 analyze
  `adaptiveBetaUnclamped` directly and hold as stated.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

/-! ### Adaptive Momentum Fracture Equation and Conservative-Decay Step Bound -/

section FractureAndAdaptiveFormula

/-- Smoothness-controlled upper-bound branch $\frac{1 - \beta \chi}{(1 + \sigma) g_{\mathrm{term}}}$
for the Scaled SGD step size (`short_sections/synthesis.tex`, lines 14, 19). -/
noncomputable def stepBranchSmooth (σ χ g_term β : ℝ) : ℝ :=
  (1 - β * χ) / ((1 + σ) * g_term)

theorem stepBranchSmooth_def (σ χ g_term β : ℝ) :
    stepBranchSmooth σ χ g_term β = (1 - β * χ) / ((1 + σ) * g_term) := rfl

@[simp, grind =]
theorem stepBranchSmooth_zero (σ χ g_term : ℝ) :
    stepBranchSmooth σ χ g_term 0 = 1 / ((1 + σ) * g_term) := by
  simp [stepBranchSmooth_def]

/-- Variance-controlled upper-bound branch $\frac{1 / (1 + \kappa) + \beta}{1 - p}$ for the Scaled
SGD step size (`short_sections/synthesis.tex`, lines 14, 19). -/
noncomputable def stepBranchVar (p κ β : ℝ) : ℝ :=
  (1 / (1 + κ) + β) / (1 - p)

theorem stepBranchVar_def (p κ β : ℝ) :
    stepBranchVar p κ β = (1 / (1 + κ) + β) / (1 - p) := rfl

@[simp, grind =]
theorem stepBranchVar_zero (p κ : ℝ) :
    stepBranchVar p κ 0 = 1 / (1 + κ) / (1 - p) := by
  simp [stepBranchVar_def]

/-- `stepBranchSmooth` is antitone in `β` when `0 ≤ χ`, `0 ≤ 1 + σ`, and
`0 ≤ g_term`. -/
theorem antitone_stepBranchSmooth {σ χ g_term : ℝ}
    (hχ : 0 ≤ χ) (hσ : 0 ≤ 1 + σ) (hg : 0 ≤ g_term) :
    Antitone (stepBranchSmooth σ χ g_term) := by
  intro β₁ β₂ hle
  rw [stepBranchSmooth_def, stepBranchSmooth_def]
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_nonneg hσ hg)

/-- `stepBranchSmooth` is strictly antitone in `β` when `0 < χ`, `0 < 1 + σ`, and
`0 < g_term`. -/
theorem strictAnti_stepBranchSmooth {σ χ g_term : ℝ}
    (hχ : 0 < χ) (hσ : 0 < 1 + σ) (hg : 0 < g_term) :
    StrictAnti (stepBranchSmooth σ χ g_term) := by
  intro β₁ β₂ hlt
  rw [stepBranchSmooth_def, stepBranchSmooth_def]
  exact div_lt_div_of_pos_right (by nlinarith) (mul_pos hσ hg)

/-- `stepBranchVar` is strictly monotone in `β` whenever `p < 1`. -/
theorem strictMono_stepBranchVar {p : ℝ} (hp : p < 1) (κ : ℝ) :
    StrictMono (stepBranchVar p κ) := by
  intro β₁ β₂ hlt
  rw [stepBranchVar_def, stepBranchVar_def]
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hp)

/-- Exact root $\beta_{\mathrm{root}}$ solving the fracture balance equation
`stepBranchSmooth σ χ (Real.goldenRatio + √(M' / 6 * g_norm)) β = stepBranchVar p κ β`
(`short_sections/synthesis.tex`, line 19). -/
noncomputable def fractureBetaRoot (p κ χ σ M' g_norm : ℝ) : ℝ :=
  ((1 - p) - (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) / (1 + κ)) /
    ((1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ)

theorem fractureBetaRoot_def (p κ χ σ M' g_norm : ℝ) :
    fractureBetaRoot p κ χ σ M' g_norm =
      ((1 - p) - (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) / (1 + κ)) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ) := rfl

private lemma golden_grad_term_pos (M' g_norm : ℝ) :
    0 < Real.goldenRatio + √(M' / 6 * g_norm) :=
  add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _)

private lemma adaptive_denom_pos {p χ σ : ℝ} (hp : p ≤ 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ)
    (M' g_norm : ℝ) :
    0 < (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ := by
  have hg := golden_grad_term_pos M' g_norm
  have h1σ : 0 < 1 + σ := by linarith
  have hpχ : 0 ≤ (1 - p) * χ := mul_nonneg (sub_nonneg.mpr hp) hχ
  linarith [mul_pos h1σ hg]

/-- **Exact fracture-equation root characterization**: for `p < 1`, `0 ≤ χ`, and `0 ≤ σ`, the
smoothness and variance step-size branches coincide at `β` if and only if
`β = fractureBetaRoot p κ χ σ M' g_norm`. -/
theorem stepBranchSmooth_eq_stepBranchVar_iff {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' g_norm β : ℝ) :
    stepBranchSmooth σ χ (Real.goldenRatio + √(M' / 6 * g_norm)) β =
        stepBranchVar p κ β ↔
      β = fractureBetaRoot p κ χ σ M' g_norm := by
  let g_term := Real.goldenRatio + √(M' / 6 * g_norm)
  have hg : 0 < g_term := golden_grad_term_pos M' g_norm
  have h1σ : 0 < 1 + σ := by linarith
  have hG : 0 < (1 + σ) * g_term := mul_pos h1σ hg
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hD : 0 < (1 + σ) * g_term + (1 - p) * χ := adaptive_denom_pos hp.le hχ hσ M' g_norm
  rw [stepBranchSmooth_def, stepBranchVar_def, fractureBetaRoot_def,
    div_eq_div_iff hG.ne' h1p.ne', eq_div_iff hD.ne']
  change (1 - β * χ) * (1 - p) = (1 / (1 + κ) + β) * ((1 + σ) * g_term) ↔
    β * ((1 + σ) * g_term + (1 - p) * χ) = 1 - p - (1 + σ) * g_term / (1 + κ)
  have hdiv : (1 / (1 + κ)) * ((1 + σ) * g_term) = (1 + σ) * g_term / (1 + κ) :=
    one_div_mul_eq_div _ _
  constructor <;> intro h <;> linarith

/-- Evaluation of `stepBranchSmooth` at `fractureBetaRoot` equals
`stepBranchVar` at `fractureBetaRoot`. -/
theorem stepBranchSmooth_fractureBetaRoot {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' g_norm : ℝ) :
    stepBranchSmooth σ χ (Real.goldenRatio + √(M' / 6 * g_norm))
        (fractureBetaRoot p κ χ σ M' g_norm) =
      stepBranchVar p κ (fractureBetaRoot p κ χ σ M' g_norm) :=
  (stepBranchSmooth_eq_stepBranchVar_iff hp hχ hσ κ M' g_norm _).mpr rfl

/-- **Pointwise optimality of the fracture root**: for `p < 1`, `0 ≤ χ`, `0 ≤ σ`, and every
`β : ℝ`, `min (stepBranchSmooth ...) (stepBranchVar ...)` is bounded above by its value at
`fractureBetaRoot p κ χ σ M' g_norm`. -/
theorem min_stepBranchSmooth_stepBranchVar_le {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' g_norm β : ℝ) :
    min (stepBranchSmooth σ χ (Real.goldenRatio + √(M' / 6 * g_norm)) β)
        (stepBranchVar p κ β) ≤
      stepBranchVar p κ (fractureBetaRoot p κ χ σ M' g_norm) := by
  let β_star := fractureBetaRoot p κ χ σ M' g_norm
  rcases le_total β β_star with hle | hge
  · exact (min_le_right _ _).trans ((strictMono_stepBranchVar hp κ).monotone hle)
  · have hanti := antitone_stepBranchSmooth hχ (by linarith : 0 ≤ 1 + σ)
      (golden_grad_term_pos M' g_norm).le hge
    exact (min_le_left _ _).trans
      (hanti.trans_eq (stepBranchSmooth_fractureBetaRoot hp hχ hσ κ M' g_norm))

/-- **Global maximum characterization of the fracture root**:
`stepBranchVar p κ (fractureBetaRoot ...)` is the greatest element of the range of
`β ↦ min (stepBranchSmooth ... β) (stepBranchVar p κ β)` over all `β : ℝ`. -/
theorem isGreatest_range_min_stepBranch {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' g_norm : ℝ) :
    IsGreatest
      (Set.range fun β : ℝ ↦
        min (stepBranchSmooth σ χ (Real.goldenRatio + √(M' / 6 * g_norm)) β)
          (stepBranchVar p κ β))
      (stepBranchVar p κ (fractureBetaRoot p κ χ σ M' g_norm)) := by
  refine ⟨⟨fractureBetaRoot p κ χ σ M' g_norm, ?_⟩, ?_⟩
  · dsimp only
    rw [stepBranchSmooth_fractureBetaRoot hp hχ hσ, min_self]
  · rintro _ ⟨β, rfl⟩
    exact min_stepBranchSmooth_stepBranchVar_le hp hχ hσ κ M' g_norm β

/-- Unclamped adaptive momentum expression
$\frac{(1 - p)(1 + \kappa + \chi)}{(1 + \sigma)(\Phi + \sqrt{M'/6 \cdot g}) + (1 - p)\chi} - 1$
appearing as the second argument of `\max` in `\eqref{beta_formula}`
(`short_sections/synthesis.tex`, line 23). -/
noncomputable def adaptiveBetaUnclamped (p κ χ σ M' g_norm : ℝ) : ℝ :=
  (1 - p) * (1 + κ + χ) /
    ((1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ) - 1

theorem adaptiveBetaUnclamped_def (p κ χ σ M' g_norm : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm =
      (1 - p) * (1 + κ + χ) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ) - 1 := rfl

/-- Adaptive momentum update formula `\eqref{beta_formula}` with conservative half-decay clamping
$\beta_t = \max\{\beta_{t-1} / 2, \beta_{t,\mathrm{unclamped}}\}$
(`short_sections/synthesis.tex`, lines 21–25; `short_sections/omitted_proofs.tex`, line 153). -/
noncomputable def adaptiveBetaFormula (β_prev p κ χ σ M' g_norm : ℝ) : ℝ :=
  max (β_prev / 2) (adaptiveBetaUnclamped p κ χ σ M' g_norm)

theorem adaptiveBetaFormula_def (β_prev p κ χ σ M' g_norm : ℝ) :
    adaptiveBetaFormula β_prev p κ χ σ M' g_norm =
      max (β_prev / 2) (adaptiveBetaUnclamped p κ χ σ M' g_norm) := rfl

/-- Conservative half-decay lower bound $\beta_{\mathrm{prev}} / 2 \le \beta_t$ enforced by
`adaptiveBetaFormula` (`short_sections/omitted_proofs.tex`, line 153). -/
theorem le_adaptiveBetaFormula_half (β_prev p κ χ σ M' g_norm : ℝ) :
    β_prev / 2 ≤ adaptiveBetaFormula β_prev p κ χ σ M' g_norm :=
  le_max_left _ _

/-- Lower bound `adaptiveBetaUnclamped ≤ adaptiveBetaFormula`. -/
theorem adaptiveBetaUnclamped_le_adaptiveBetaFormula (β_prev p κ χ σ M' g_norm : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm ≤ adaptiveBetaFormula β_prev p κ χ σ M' g_norm :=
  le_max_right _ _

/-- Numerator-simplified quotient representation of `adaptiveBetaUnclamped` when
`p ≤ 1`, `0 ≤ χ`, and `0 ≤ σ`. -/
theorem adaptiveBetaUnclamped_eq_div {p χ σ : ℝ}
    (hp : p ≤ 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' g_norm : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm =
      ((1 - p) * (1 + κ) - (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm))) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ) := by
  have hD := adaptive_denom_pos hp hχ hσ M' g_norm
  rw [adaptiveBetaUnclamped_def, div_sub_one hD.ne']
  congr 1
  ring

/-- **Exact algebraic relation between `\eqref{beta_formula}` and the fracture root**: for
`p ≤ 1`, `0 ≤ κ`, `0 ≤ χ`, and `0 ≤ σ`, `adaptiveBetaUnclamped` equals `(1 + κ)` times
`fractureBetaRoot`. -/
theorem adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot {p κ χ σ : ℝ}
    (hp : p ≤ 1) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (M' g_norm : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm =
      (1 + κ) * fractureBetaRoot p κ χ σ M' g_norm := by
  have hD := adaptive_denom_pos hp hχ hσ M' g_norm
  have h1κ : 0 < 1 + κ := by linarith
  rw [adaptiveBetaUnclamped_eq_div hp hχ hσ, fractureBetaRoot_def]
  field_simp [hD.ne', h1κ.ne']

/-- At zero upper curvature ratio `κ = 0`, `adaptiveBetaUnclamped` coincides with
`fractureBetaRoot`. -/
theorem adaptiveBetaUnclamped_zero_kappa_eq_fractureBetaRoot {p χ σ : ℝ}
    (hp : p ≤ 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (M' g_norm : ℝ) :
    adaptiveBetaUnclamped p 0 χ σ M' g_norm = fractureBetaRoot p 0 χ σ M' g_norm := by
  rw [adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot hp le_rfl hχ hσ, add_zero, one_mul]

/-- **Scalar counterexample to `\eqref{beta_formula}` solving the fracture equation**: at
`(p, κ, χ, σ, M', g_norm) = (0, 2, 0, 0, 0, 0)`, `adaptiveBetaUnclamped ≠ fractureBetaRoot` and
`stepBranchSmooth ≠ stepBranchVar` at `adaptiveBetaUnclamped`. -/
theorem exists_adaptiveBetaUnclamped_ne_fractureBetaRoot :
    let p : ℝ := 0
    let κ : ℝ := 2
    let χ : ℝ := 0
    let σ : ℝ := 0
    let M' : ℝ := 0
    let g_norm : ℝ := 0
    let g_term : ℝ := Real.goldenRatio + √(M' / 6 * g_norm)
    let β_printed := adaptiveBetaUnclamped p κ χ σ M' g_norm
    let β_root := fractureBetaRoot p κ χ σ M' g_norm
    β_printed ≠ β_root ∧
      stepBranchSmooth σ χ g_term β_printed ≠ stepBranchVar p κ β_printed := by
  dsimp only
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_lt_two : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hroot : fractureBetaRoot 0 2 0 0 0 0 = (3 - Real.goldenRatio) / (3 * Real.goldenRatio) := by
    rw [fractureBetaRoot_def]
    simp only [sub_zero, one_mul, zero_div, Real.sqrt_zero, add_zero, mul_zero]
    field_simp [hφ_pos.ne']
    ring
  have hprinted : adaptiveBetaUnclamped 0 2 0 0 0 0 = 3 * fractureBetaRoot 0 2 0 0 0 0 := by
    have h := adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot
      (p := 0) (κ := 2) (χ := 0) (σ := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0 0
    norm_num at h
    exact h
  have hroot_pos : 0 < fractureBetaRoot 0 2 0 0 0 0 := by
    rw [hroot]
    exact div_pos (by linarith) (by positivity)
  have hne : adaptiveBetaUnclamped 0 2 0 0 0 0 ≠ fractureBetaRoot 0 2 0 0 0 0 := by linarith
  refine ⟨hne, fun heq ↦ ?_⟩
  exact hne ((stepBranchSmooth_eq_stepBranchVar_iff
    (by norm_num) (by norm_num) (by norm_num) 2 0 0 _).mp heq)

private lemma planar_aniso_quad_derivs (a : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (a / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
    ContDiff ℝ ⊤ f ∧
      (∀ x, gradient f x = (a * x.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x.ofLp 1) • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ x, hessianMatrix f x = Matrix.diagonal ![a, 2]) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (a / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  have hf_eq : f = fun x ↦ (a / 2) * (c₀ x) ^ 2 + (c₁ x) ^ 2 := by
    ext x; simp [f, c₀, c₁, EuclideanSpace.inner_single_left]
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (a • c₀).smulRight c₀ + ((2 : ℝ) • c₁).smulRight c₁
  have hsq : ∀ (c : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun y ↦ c y * c y) ((2 * c x) • c) x := fun c x ↦ by
    have hd := (isBoundedBilinearMap_mul.hasFDerivAt (c x, c x)).comp x
      (c.hasFDerivAt.prodMk c.hasFDerivAt)
    exact hd.congr_fderiv (by ext v; change c x * c v + c v * c x = (2 * c x) * c v; ring)
  have hf1 : ∀ x, HasFDerivAt f (L₂ x) x := fun x ↦ by
    have hf_alt : f = fun y ↦ (a / 2) • (c₀ y * c₀ y) + c₁ y * c₁ y := by
      rw [hf_eq]; ext y; simp only [sq, smul_eq_mul]
    rw [hf_alt]
    exact (((hsq c₀ x).fun_const_smul (a / 2)).add (hsq c₁ x)).congr_fderiv
      (by ext v; change (a / 2) * ((2 * c₀ x) * c₀ v) + (2 * c₁ x) * c₁ v =
        (a * c₀ x) * c₀ v + (2 * c₁ x) * c₁ v; ring)
  have hfderiv_eq : fderiv ℝ f = ⇑L₂ := funext fun x ↦ (hf1 x).fderiv
  refine ⟨by change ContDiff ℝ ⊤ f; rw [hf_eq]
             exact (contDiff_const.mul (c₀.contDiff.pow 2)).add (c₁.contDiff.pow 2),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hf1 x).fderiv]; ext v; simp [L₂, c₀, c₁, EuclideanSpace.inner_single_left]
  · have hfd2 : HasFDerivAt (fderiv ℝ f) L₂ x := hfderiv_eq ▸ L₂.hasFDerivAt
    ext i j; rw [hessianMatrix_apply, iteratedFDeriv_two_apply, hfd2.fderiv]
    fin_cases i <;> fin_cases j <;> simp [L₂, c₀, c₁, EuclideanSpace.inner_single_left]

/-- **Planar `EuclideanSpace ℝ (Fin 2)` counterexample to `\eqref{beta_formula}` maximizing the
step-size bound**: on the smooth strongly convex anisotropic quadratic
$f(x) = \frac{1}{8} x_0^2 + x_1^2$ with $P_0 = I$, $d_0 = \mathrm{diag}(\nabla^2 f(x_0))$,
$p = 1 / 10$, $\sigma = 0$, and $M' = 1 / 10$, both $\kappa_0 > 0$ and $\chi_0 \in (0, 1)$, while
`adaptiveBetaUnclamped` violates the fracture equation and gives a strictly smaller step-size bound
than `fractureBetaRoot`. -/
theorem exists_adaptiveBetaUnclamped_planar_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1; let d₀ := hessianDiag f x₀
      let κ₀ := precondKappa P₀ d₀; let χ₀ := precondChi P₀ d₀
      let g_norm := precondDualNorm P₀ (gradient f x₀)
      let p : ℝ := 1 / 10; let σ : ℝ := 0; let M' : ℝ := 1 / 10
      let g_term := Real.goldenRatio + √(M' / 6 * g_norm)
      let β_printed := adaptiveBetaUnclamped p κ₀ χ₀ σ M' g_norm
      let β_root := fractureBetaRoot p κ₀ χ₀ σ M' g_norm
      ContDiff ℝ ⊤ f ∧ StrongConvexOn Set.univ (1 / 4) f ∧ d₀.PosDef ∧ 0 < κ₀ ∧
      χ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < g_norm ∧ 0 < β_root ∧ β_printed ≠ β_root ∧
      stepBranchSmooth σ χ₀ g_term β_printed ≠ stepBranchVar p κ₀ β_printed ∧
      min (stepBranchSmooth σ χ₀ g_term β_printed) (stepBranchVar p κ₀ β_printed) <
        min (stepBranchSmooth σ χ₀ g_term β_root) (stepBranchVar p κ₀ β_root) := by
  obtain ⟨hf_cd, hgrad, hhess⟩ := planar_aniso_quad_derivs (1 / 4)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ((1 / 4 : ℝ) / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  let q : Fin 2 → ℝ := ![1 / 4, 2]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hd_eq : ∀ x, hessianDiag f x = Matrix.diagonal q := fun x ↦ by
    rw [hessianDiag_def, hhess x]; congr 1; ext i; fin_cases i <;> simp [q]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 / 5 : ℝ)
  have hg_norm : precondDualNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (gradient f x₀) = 1 / 10 := by
    have hgx₀ : gradient f x₀ = (1 / 10 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
      rw [hgrad x₀]; ext i; fin_cases i <;> simp [x₀]; norm_num
    rw [precondDualNorm_one, hgx₀, norm_smul, PiLp.norm_single]; norm_num
  have hmaxP : diagMax (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.diagonal_one, diagMax_def]; simp
  have hminP : diagMin (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.diagonal_one, diagMin_def]; simp
  have hmind : diagMin (hessianDiag f x₀) = 1 / 4 := by
    rw [hd_eq x₀]; refine le_antisymm ((diagMin_le _ 0).trans (by simp [q])) ?_
    rw [le_diagMin_iff]; intro i; fin_cases i <;> simp [q]; norm_num
  have hmaxd : diagMax (hessianDiag f x₀) = 2 := by
    rw [hd_eq x₀]
    refine le_antisymm ?_ ((by simp [q] : (2 : ℝ) ≤ (Matrix.diagonal q) 1 1).trans (le_diagMax _ 1))
    rw [diagMax_le_iff]; intro i; fin_cases i <;> simp [q]; norm_num
  have hκ : precondKappa 1 (hessianDiag f x₀) = 3 := by
    rw [precondKappa_def, hmaxP, hmind]; norm_num
  have hχ : precondChi 1 (hessianDiag f x₀) = 1 / 2 := by
    rw [precondChi_def, hminP, hmaxd]; norm_num
  have hroot_pos : 0 < fractureBetaRoot (1 / 10) 3 (1 / 2) 0 (1 / 10) (1 / 10) := by
    rw [fractureBetaRoot_def]
    refine div_pos ?_ (adaptive_denom_pos (by norm_num) (by norm_num) (by norm_num) _ _)
    have h5 : √(5 : ℝ) < 12 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_lt : √((1 / 10 : ℝ) / 6 * (1 / 10)) < 1 / 20 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Real.goldenRatio]; linarith
  have hmul := adaptiveBetaUnclamped_eq_one_add_mul_fractureBetaRoot
    (p := 1 / 10) (κ := 3) (χ := 1 / 2) (σ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 10) (1 / 10)
  have hlt_beta : fractureBetaRoot (1 / 10) 3 (1 / 2) 0 (1 / 10) (1 / 10) <
      adaptiveBetaUnclamped (1 / 10) 3 (1 / 2) 0 (1 / 10) (1 / 10) := by linarith
  refine ⟨f, x₀, hf_cd, ?_, ?_, by linarith, ⟨by linarith, by linarith⟩, by linarith,
    by rwa [hκ, hχ, hg_norm], by rw [hκ, hχ, hg_norm]; exact hlt_beta.ne', ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))
    have hsub : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 / 4 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x ↦ (7 / 8 : ℝ) • (c₁ x) ^ 2 := by
      ext x; simp only [f, c₁, innerSL_apply_apply, EuclideanSpace.inner_single_left,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, smul_eq_mul, one_mul, starRingEnd_apply,
        star_trivial]; ring
    rw [hsub]
    have hconv_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := ⟨convex_univ,
      fun u _ v _ a b ha hb hab ↦ by
        dsimp only [smul_eq_mul]; have hb_eq : b = 1 - a := by linarith
        have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
          rw [hb_eq]; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]⟩
    exact (hconv_sq.comp_linearMap c₁.toLinearMap).smul (by norm_num)
  · rw [hd_eq x₀]; exact Matrix.posDef_diagonal_iff.mpr hq_pos
  · rw [hκ, hχ, hg_norm]; exact fun heq ↦ hlt_beta.ne'
      ((stepBranchSmooth_eq_stepBranchVar_iff (by norm_num) (by norm_num) (by norm_num)
        3 (1 / 10) (1 / 10) _).mp heq)
  · rw [hκ, hχ, hg_norm, stepBranchSmooth_fractureBetaRoot (by norm_num) (by norm_num)
      (by norm_num), min_self]
    exact (min_le_left _ _).trans_lt ((strictAnti_stepBranchSmooth (by norm_num) (by norm_num)
      (golden_grad_term_pos _ _) hlt_beta).trans_eq
      (stepBranchSmooth_fractureBetaRoot (by norm_num) (by norm_num) (by norm_num) _ _ _))

/-- **First rational step-size bound in the conservative-decay chain**
(`short_sections/omitted_proofs.tex`, line 155): for `p < 1`, `0 < κ`, and `0 ≤ β_t ≤ 1`,
`(1 / (1 + κ) + β_t) / (1 - p) ≤ (2 / κ + β_t ^ 2) / ((1 - p) * (1 / κ + β_t))`. -/
theorem stepBranchVar_le_quad_div {p κ β_t : ℝ}
    (hp : p < 1) (hκ : 0 < κ) (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) :
    (1 / (1 + κ) + β_t) / (1 - p) ≤ (2 / κ + β_t ^ 2) / ((1 - p) * (1 / κ + β_t)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have h1κ : 0 < 1 + κ := by linarith
  have hrec_β : 0 < 1 / κ + β_t := add_pos_of_pos_of_nonneg (one_div_pos.mpr hκ) hβ0
  have hdenom : 0 < (1 - p) * (1 / κ + β_t) := mul_pos h1p hrec_β
  rw [div_le_div_iff₀ h1p hdenom]
  have hcore : (1 / (1 + κ) + β_t) * (1 / κ + β_t) ≤ 2 / κ + β_t ^ 2 := by
    have hmul : κ * (1 + κ) * ((2 / κ + β_t ^ 2) - (1 / (1 + κ) + β_t) * (1 / κ + β_t)) =
        (2 * κ + 1) * (1 - β_t) := by
      field_simp [hκ.ne', h1κ.ne']
      ring
    have hnonneg : 0 ≤ κ * (1 + κ) *
        ((2 / κ + β_t ^ 2) - (1 / (1 + κ) + β_t) * (1 / κ + β_t)) := by
      rw [hmul]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hβ1)
    have hpos_f : 0 < κ * (1 + κ) := mul_pos hκ h1κ
    linarith [nonneg_of_mul_nonneg_right hnonneg hpos_f]
  calc (1 / (1 + κ) + β_t) * ((1 - p) * (1 / κ + β_t))
      = (1 - p) * ((1 / (1 + κ) + β_t) * (1 / κ + β_t)) := by ring
    _ ≤ (1 - p) * (2 / κ + β_t ^ 2) := mul_le_mul_of_nonneg_left hcore h1p.le
    _ = (2 / κ + β_t ^ 2) * (1 - p) := mul_comm _ _

/-- **Second rational step-size bound in the conservative-decay chain**
(`short_sections/omitted_proofs.tex`, line 155): for `p < 1`, `0 < κ`, `0 < β_t`, and
`β_t / 2 ≤ β_next`,
`(2 / κ + β_t ^ 2) / ((1 - p) * (1 / κ + β_t)) ≤
  2 / ((1 - p) * (1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next)))`. -/
theorem quad_div_le_variance_step_bound {p κ β_t β_next : ℝ}
    (hp : p < 1) (hκ : 0 < κ) (hβ0 : 0 < β_t) (hdecay : β_t / 2 ≤ β_next) :
    (2 / κ + β_t ^ 2) / ((1 - p) * (1 / κ + β_t)) ≤
      2 / ((1 - p) * (1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hβ_next_pos : 0 < β_next := (half_pos hβ0).trans_le hdecay
  have hrec1 : 0 < 1 / κ + β_t := add_pos (one_div_pos.mpr hκ) hβ0
  have hrec2 : 0 < 1 / κ + β_t * β_next := add_pos (one_div_pos.mpr hκ) (mul_pos hβ0 hβ_next_pos)
  have hdenom1 : 0 < (1 - p) * (1 / κ + β_t) := mul_pos h1p hrec1
  have hrhs_eq :
      2 / ((1 - p) * (1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next))) =
        (2 / κ + 2 * β_t * β_next) / ((1 - p) * (1 / κ + β_t)) := by
    have hfactor : 1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next) =
        (1 / κ + β_t) / (1 / κ + β_t * β_next) := by
      rw [one_add_div hrec2.ne']
      congr 1
      ring
    rw [hfactor]
    field_simp [h1p.ne', hrec1.ne', hrec2.ne', hκ.ne']
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right ?_ hdenom1.le
  nlinarith

/-- **Combined conservative-decay step-size upper-bound chain**
(`short_sections/omitted_proofs.tex`, lines 151, 155): when `p < 1`, `0 < κ`, `0 < β_t ≤ 1`, and
`β_t / 2 ≤ β_next`, `stepBranchVar p κ β_t` is bounded above by
`2 / ((1 - p) * (1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next)))`. -/
theorem stepBranchVar_le_variance_step_bound {p κ β_t β_next : ℝ}
    (hp : p < 1) (hκ : 0 < κ) (hβ0 : 0 < β_t) (hβ1 : β_t ≤ 1) (hdecay : β_t / 2 ≤ β_next) :
    stepBranchVar p κ β_t ≤
      2 / ((1 - p) * (1 + (1 - β_next) * β_t / (1 / κ + β_t * β_next))) := by
  rw [stepBranchVar_def]
  exact (stepBranchVar_le_quad_div hp hκ hβ0.le hβ1).trans
    (quad_div_le_variance_step_bound hp hκ hβ0 hdecay)

end FractureAndAdaptiveFormula

/-! ### Fixed-$\delta_t^+$ Variance Penalty Monotonicity and Extrema -/

section FixedDeltaVariancePenalty

/-- Fixed-$\delta_t^+$ variance penalty $1 + \frac{1 - \beta}{1 / \delta + \beta}$ appearing in
the preconditioner norm-change bound (`short_sections/onestep.tex`, line 68). -/
noncomputable def fixedDeltaVarPenalty (δ β : ℝ) : ℝ :=
  1 + (1 - β) / (1 / δ + β)

theorem fixedDeltaVarPenalty_def (δ β : ℝ) :
    fixedDeltaVarPenalty δ β = 1 + (1 - β) / (1 / δ + β) := rfl

/-- Evaluation of `fixedDeltaVarPenalty` at `β = 0` for `δ ≠ 0`:
`fixedDeltaVarPenalty δ 0 = 1 + δ` (`short_sections/onestep.tex`, line 68). -/
@[simp, grind =]
theorem fixedDeltaVarPenalty_zero_right {δ : ℝ} (hδ : δ ≠ 0) :
    fixedDeltaVarPenalty δ 0 = 1 + δ := by
  rw [fixedDeltaVarPenalty_def, sub_zero, add_zero]
  congr 1
  rw [div_eq_iff (one_div_ne_zero hδ), mul_one_div_cancel hδ]

/-- Evaluation of `fixedDeltaVarPenalty` at `β = 1`:
`fixedDeltaVarPenalty δ 1 = 1` (`short_sections/onestep.tex`, line 68). -/
@[simp, grind =]
theorem fixedDeltaVarPenalty_one_right (δ : ℝ) :
    fixedDeltaVarPenalty δ 1 = 1 := by
  simp [fixedDeltaVarPenalty_def]

/-- **Strict antitonicity of the fixed-$\delta_t^+$ variance penalty on `[0, 1]`**
(`short_sections/onestep.tex`, line 68): for `0 < δ`, `β ↦ 1 + (1 - β) / (1 / δ + β)` is strictly
decreasing on `[0, 1]`. -/
theorem strictAntiOn_fixedDeltaVarPenalty_Icc {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (fixedDeltaVarPenalty δ) (Set.Icc 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hinv : 0 < 1 / δ := one_div_pos.mpr hδ
  have hd₁ : 0 < 1 / δ + β₁ := add_pos_of_pos_of_nonneg hinv hβ₁.1
  have hd₂ : 0 < 1 / δ + β₂ := add_pos_of_pos_of_nonneg hinv hβ₂.1
  have hrew : ∀ {β : ℝ}, 0 < 1 / δ + β →
      fixedDeltaVarPenalty δ β = (1 / δ + 1) / (1 / δ + β) := fun {β} hpos ↦ by
    rw [fixedDeltaVarPenalty_def, one_add_div hpos.ne']
    congr 1; ring
  rw [hrew hd₁, hrew hd₂]
  exact div_lt_div_of_pos_left (by linarith) hd₁ (by linarith)

/-- **Maximum of the fixed-$\delta_t^+$ variance penalty on `[0, 1]`**
(`short_sections/onestep.tex`, line 68): for `0 < δ`, the maximum of `fixedDeltaVarPenalty δ` on
`[0, 1]` is `1 + δ`, attained at `β = 0`. -/
theorem isGreatest_fixedDeltaVarPenalty_Icc {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest (fixedDeltaVarPenalty δ '' Set.Icc 0 1) (1 + δ) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨0, h0_mem, fixedDeltaVarPenalty_zero_right hδ.ne'⟩, fun _ ⟨β, hβ, h⟩ ↦ ?_⟩
  rw [← h, ← fixedDeltaVarPenalty_zero_right hδ.ne']
  exact (strictAntiOn_fixedDeltaVarPenalty_Icc hδ).antitoneOn h0_mem hβ hβ.1

/-- **Minimum of the fixed-$\delta_t^+$ variance penalty on `[0, 1]`**
(`short_sections/onestep.tex`, line 68): for `0 < δ`, the minimum of `fixedDeltaVarPenalty δ` on
`[0, 1]` is `1`, attained at `β = 1`. -/
theorem isLeast_fixedDeltaVarPenalty_Icc {δ : ℝ} (hδ : 0 < δ) :
    IsLeast (fixedDeltaVarPenalty δ '' Set.Icc 0 1) 1 := by
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨1, h1_mem, fixedDeltaVarPenalty_one_right δ⟩, fun _ ⟨β, hβ, h⟩ ↦ ?_⟩
  rw [← h, ← fixedDeltaVarPenalty_one_right δ]
  exact (strictAntiOn_fixedDeltaVarPenalty_Icc hδ).antitoneOn hβ h1_mem hβ.2

end FixedDeltaVariancePenalty

/-! ### Constant-Momentum Variance Penalty and Worst-Case Multiplier -/

section ConstantMomentumTradeoff

/-- Constant-momentum variance penalty $\frac{(1 - \beta)\beta}{1 / \kappa + \beta^2}$ obtained by
setting $\beta_t = \beta_{t+1} = \beta$ in the one-step descent bound
(`short_sections/additional_theory.tex`, lines 4, 10). -/
noncomputable def constBetaVarPenalty (κ β : ℝ) : ℝ :=
  ((1 - β) * β) / (1 / κ + β ^ 2)

theorem constBetaVarPenalty_def (κ β : ℝ) :
    constBetaVarPenalty κ β = ((1 - β) * β) / (1 / κ + β ^ 2) := rfl

@[simp, grind =]
theorem constBetaVarPenalty_zero_right (κ : ℝ) : constBetaVarPenalty κ 0 = 0 := by
  simp [constBetaVarPenalty_def]

@[simp, grind =]
theorem constBetaVarPenalty_one_right (κ : ℝ) : constBetaVarPenalty κ 1 = 0 := by
  simp [constBetaVarPenalty_def]

/-- Nonnegativity of `constBetaVarPenalty κ β` for `0 < κ` and `β ∈ [0, 1]`. -/
theorem constBetaVarPenalty_nonneg {κ β : ℝ} (hκ : 0 < κ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ constBetaVarPenalty κ β := by
  rw [constBetaVarPenalty_def]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) hβ.1)
    (add_nonneg (one_div_nonneg.mpr hκ.le) (sq_nonneg β))

/-- For `0 < κ`, `constBetaVarPenalty κ β = 0` holds if and only if `β = 0` or `β = 1`. -/
theorem constBetaVarPenalty_eq_zero_iff {κ β : ℝ} (hκ : 0 < κ) :
    constBetaVarPenalty κ β = 0 ↔ β = 0 ∨ β = 1 := by
  have hdenom : 0 < 1 / κ + β ^ 2 := add_pos_of_pos_of_nonneg (one_div_pos.mpr hκ) (sq_nonneg β)
  rw [constBetaVarPenalty_def, div_eq_zero_iff, or_iff_left hdenom.ne', mul_eq_zero, sub_eq_zero]
  exact ⟨fun | Or.inl h1 => Or.inr h1.symm | Or.inr h0 => Or.inl h0,
    fun | Or.inl rfl => by simp | Or.inr rfl => by simp⟩

/-- Minimization of `constBetaVarPenalty κ` on `[0, 1]` at `0` with value `0`
(`short_sections/additional_theory.tex`, line 4). -/
theorem isLeast_constBetaVarPenalty_Icc {κ : ℝ} (hκ : 0 < κ) :
    IsLeast (constBetaVarPenalty κ '' Set.Icc 0 1) 0 :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, constBetaVarPenalty_zero_right κ⟩,
    fun _ ⟨_, hβ, h⟩ ↦ h ▸ constBetaVarPenalty_nonneg hκ hβ⟩

/-- Strict monotonicity of $\beta \mapsto \frac{1 + \sigma}{1 - \beta \chi}$ on `[0, 1]` when
`0 < 1 + σ` and `0 < χ < 1` (`short_sections/additional_theory.tex`, line 4). -/
theorem strictMonoOn_smoothMultiplier_Icc {σ χ : ℝ}
    (hσ : 0 < 1 + σ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    StrictMonoOn (fun β ↦ (1 + σ) / (1 - β * χ)) (Set.Icc 0 1) := fun _ _ _ hβ₂ hlt ↦
  div_lt_div_of_pos_left hσ (by nlinarith [hβ₂.1, hβ₂.2]) (by nlinarith)

/-- Unique minimization of $\beta \mapsto \frac{1 + \sigma}{1 - \beta \chi}$ on `[0, 1]` at `β = 0`
(`short_sections/additional_theory.tex`, line 4). -/
theorem isLeast_smoothMultiplier_Icc {σ χ : ℝ}
    (hσ : 0 < 1 + σ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    IsLeast ((fun β ↦ (1 + σ) / (1 - β * χ)) '' Set.Icc 0 1) (1 + σ) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, (1 + σ) / (1 - β * χ) = 1 + σ ↔ β = 0 := by
  have hsm := strictMonoOn_smoothMultiplier_Icc hσ hχ0 hχ1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0_val : (1 + σ) / (1 - 0 * χ) = 1 + σ := by simp
  refine ⟨⟨⟨0, h0_mem, h0_val⟩, fun _ ⟨β, hβ, h⟩ ↦ h ▸ h0_val.symm.trans_le
    (hsm.monotoneOn h0_mem hβ hβ.1)⟩, fun β hβ ↦ ⟨fun heq ↦ ?_, fun h0 ↦ by simp [h0]⟩⟩
  by_contra hne; linarith [hsm h0_mem hβ (lt_of_le_of_ne hβ.1 (Ne.symm hne))]

/-- **Closed-form upper bound on the constant-momentum variance multiplier**
(`short_sections/additional_theory.tex`, line 10): for `0 < κ` and every `β : ℝ`,
`1 + constBetaVarPenalty κ β ≤ 1 + (1 / 2) * (√(κ + 1) - 1)`. -/
theorem one_add_constBetaVarPenalty_le {κ : ℝ} (hκ : 0 < κ) (β : ℝ) :
    1 + constBetaVarPenalty κ β ≤ 1 + (1 / 2) * (√(κ + 1) - 1) := by
  let r : ℝ := √(κ + 1); have hr_sq : r ^ 2 = κ + 1 := Real.sq_sqrt (by linarith)
  have hr_gt_one : 1 < r := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hdenom : 0 < 1 / κ + β ^ 2 := add_pos_of_pos_of_nonneg (one_div_pos.mpr hκ) (sq_nonneg β)
  suffices constBetaVarPenalty κ β ≤ (r - 1) / 2 by linarith
  rw [constBetaVarPenalty_def, div_le_div_iff₀ hdenom zero_lt_two]
  have hident : (r - 1) * (1 / κ + β ^ 2) - (1 - β) * β * 2 =
      ((r - 1) / κ) * (1 - (r + 1) * β) ^ 2 := by field_simp [hκ.ne']; nlinarith [hr_sq]
  linarith [hident ▸ mul_nonneg (div_nonneg (by linarith : 0 ≤ r - 1) hκ.le)
    (sq_nonneg (1 - (r + 1) * β))]

/-- The maximizer $\beta_* = \frac{1}{\sqrt{\kappa + 1} + 1} \in (0, 1)$ attains
`1 + constBetaVarPenalty κ β_* = 1 + (1 / 2) * (√(κ + 1) - 1)` for `0 < κ`. -/
theorem one_add_constBetaVarPenalty_maximizer_eq {κ : ℝ} (hκ : 0 < κ) :
    1 / (√(κ + 1) + 1) ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 + constBetaVarPenalty κ (1 / (√(κ + 1) + 1)) = 1 + (1 / 2) * (√(κ + 1) - 1) := by
  let r : ℝ := √(κ + 1); have hr_sq : r ^ 2 = κ + 1 := Real.sq_sqrt (by linarith)
  have hr_gt_one : 1 < r := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hr1_pos : 0 < r + 1 := by linarith
  refine ⟨⟨one_div_pos.mpr hr1_pos, (div_lt_one hr1_pos).mpr (by linarith)⟩, ?_⟩
  rw [constBetaVarPenalty_def]
  have hdenom_ne : 1 / κ + (1 / (r + 1)) ^ 2 ≠ 0 :=
    (add_pos (one_div_pos.mpr hκ) (sq_pos_of_pos (one_div_pos.mpr hr1_pos))).ne'
  have hcore : (1 - 1 / (r + 1)) * (1 / (r + 1)) =
      (1 / 2 * (r - 1)) * (1 / κ + (1 / (r + 1)) ^ 2) := by
    field_simp [hκ.ne', hr1_pos.ne']; nlinarith [hr_sq]
  linarith [(div_eq_iff hdenom_ne).mpr hcore]

/-- **Exact worst-case constant-momentum variance multiplier on `[0, 1]`**
(`short_sections/additional_theory.tex`, line 10): for `0 < κ`, the maximum of
`β ↦ 1 + constBetaVarPenalty κ β` over `β ∈ [0, 1]` is `1 + (1 / 2) * (√(κ + 1) - 1)`. -/
theorem isGreatest_one_add_constBetaVarPenalty_Icc {κ : ℝ} (hκ : 0 < κ) :
    IsGreatest ((fun β ↦ 1 + constBetaVarPenalty κ β) '' Set.Icc 0 1)
      (1 + (1 / 2) * (√(κ + 1) - 1)) := by
  obtain ⟨hm, hv⟩ := one_add_constBetaVarPenalty_maximizer_eq hκ
  exact ⟨⟨1 / (√(κ + 1) + 1), ⟨hm.1.le, hm.2.le⟩, hv⟩,
    fun _ ⟨β, _, h⟩ ↦ h ▸ one_add_constBetaVarPenalty_le hκ β⟩

end ConstantMomentumTradeoff

/-! ### Analytical Regime Properties of the Adaptive Momentum Formula -/

section AdaptiveFormulaRegimes

/-- **Early-iteration nonpositivity threshold for `\eqref{beta_formula}`**
(`short_sections/additional_theory.tex`, line 16): when `p < 1`, `0 ≤ χ`, `0 ≤ σ`, `0 < M'`,
`0 ≤ g_norm`, and `Real.goldenRatio ≤ (1 - p) * (1 + κ) / (1 + σ)`,
`adaptiveBetaUnclamped p κ χ σ M' g_norm ≤ 0` holds iff
`(6 / M') * ((1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio) ^ 2 ≤ g_norm`. -/
theorem adaptiveBetaUnclamped_nonpos_iff {p κ χ σ M' g_norm : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (hM' : 0 < M') (hg : 0 ≤ g_norm)
    (hcond : Real.goldenRatio ≤ (1 - p) * (1 + κ) / (1 + σ)) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm ≤ 0 ↔
      (6 / M') * ((1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio) ^ 2 ≤ g_norm := by
  have hD := adaptive_denom_pos hp.le hχ hσ M' g_norm; have h1σ : 0 < 1 + σ := by linarith
  rw [adaptiveBetaUnclamped_eq_div hp.le hχ hσ, div_le_iff₀ hD, zero_mul]
  have hlin : (1 - p) * (1 + κ) - (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) ≤ 0 ↔
      (1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio ≤ √(M' / 6 * g_norm) := by
    rw [sub_nonpos, ← div_le_iff₀' h1σ]; constructor <;> intro h <;> linarith
  rw [hlin, Real.le_sqrt (sub_nonneg.mpr hcond) (by positivity)]
  refine ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6 / M')).trans_eq
    (by field_simp [hM'.ne']), fun h ↦ ?_⟩
  exact (show _ = (M' / 6) * ((6 / M') * _) by field_simp [hM'.ne']).trans_le
    (mul_le_mul_of_nonneg_left h (by positivity))

/-- **Strict negativity threshold for `\eqref{beta_formula}`**
(`short_sections/additional_theory.tex`, line 16): when `p < 1`, `0 ≤ χ`, `0 ≤ σ`, `0 < M'`, and
`Real.goldenRatio ≤ (1 - p) * (1 + κ) / (1 + σ)`, `adaptiveBetaUnclamped p κ χ σ M' g_norm < 0`
holds iff `(6 / M') * ((1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio) ^ 2 < g_norm`. -/
theorem adaptiveBetaUnclamped_neg_iff {p κ χ σ M' g_norm : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (hM' : 0 < M')
    (hcond : Real.goldenRatio ≤ (1 - p) * (1 + κ) / (1 + σ)) :
    adaptiveBetaUnclamped p κ χ σ M' g_norm < 0 ↔
      (6 / M') * ((1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio) ^ 2 < g_norm := by
  have hD := adaptive_denom_pos hp.le hχ hσ M' g_norm; have h1σ : 0 < 1 + σ := by linarith
  rw [adaptiveBetaUnclamped_eq_div hp.le hχ hσ, div_lt_iff₀ hD, zero_mul]
  have hlin : (1 - p) * (1 + κ) - (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) < 0 ↔
      (1 - p) * (1 + κ) / (1 + σ) - Real.goldenRatio < √(M' / 6 * g_norm) := by
    rw [sub_neg, ← div_lt_iff₀' h1σ]; constructor <;> intro h <;> linarith
  rw [hlin, Real.lt_sqrt (sub_nonneg.mpr hcond)]
  refine ⟨fun h ↦ (mul_lt_mul_of_pos_left h (by positivity : 0 < 6 / M')).trans_eq
    (by field_simp [hM'.ne']), fun h ↦ ?_⟩
  exact (show _ = (M' / 6) * ((6 / M') * _) by field_simp [hM'.ne']).trans_lt
    (mul_lt_mul_of_pos_left h (by positivity))

/-- **Zero-gradient evaluation of `\eqref{beta_formula}`**
(`short_sections/additional_theory.tex`, line 16): for `p ≤ 1`, `0 ≤ χ`, and `0 ≤ σ`,
`adaptiveBetaUnclamped p κ χ σ M' 0 = ((1 - p) * (1 + κ) - (1 + σ) * Real.goldenRatio) /
  ((1 - p) * χ + (1 + σ) * Real.goldenRatio)`. -/
theorem adaptiveBetaUnclamped_zero_grad {p χ σ : ℝ}
    (hp : p ≤ 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' 0 =
      ((1 - p) * (1 + κ) - (1 + σ) * Real.goldenRatio) /
        ((1 - p) * χ + (1 + σ) * Real.goldenRatio) := by
  rw [adaptiveBetaUnclamped_eq_div hp hχ hσ]; simp only [mul_zero, Real.sqrt_zero, add_zero]
  rw [add_comm ((1 + σ) * Real.goldenRatio) ((1 - p) * χ)]

/-- **Small-gradient asymptotic limit of `\eqref{beta_formula}`**
(`short_sections/additional_theory.tex`, line 16): as `g_norm → 0` within `[0, ∞)`,
`adaptiveBetaUnclamped p κ χ σ M' g_norm` converges to its `g_norm = 0` value. -/
theorem tendsto_adaptiveBetaUnclamped_zero {p χ σ : ℝ}
    (hp : p ≤ 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' : ℝ) :
    Tendsto (fun g_norm ↦ adaptiveBetaUnclamped p κ χ σ M' g_norm) (𝓝[≥] (0 : ℝ))
      (𝓝 (((1 - p) * (1 + κ) - (1 + σ) * Real.goldenRatio) /
        ((1 - p) * χ + (1 + σ) * Real.goldenRatio))) := by
  rw [← adaptiveBetaUnclamped_zero_grad hp hχ hσ κ M']
  have hD0 := adaptive_denom_pos hp hχ hσ M' 0
  have hden : ContinuousAt
      (fun g_norm ↦ (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) + (1 - p) * χ) 0 := by
    fun_prop
  exact ((continuousAt_const.div hden hD0.ne').sub continuousAt_const).tendsto.mono_left
    nhdsWithin_le_nhds

/-- **Asymptotic `< 1` criterion for `\eqref{beta_formula}`**
(`short_sections/additional_theory.tex`, line 16): for `p < 1`, `0 ≤ χ`, and `0 ≤ σ`,
`adaptiveBetaUnclamped p κ χ σ M' 0 < 1 ↔ 1 + κ - χ < 2 * Real.goldenRatio * (1 + σ) / (1 - p)`. -/
theorem adaptiveBetaUnclamped_zero_lt_one_iff {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (κ M' : ℝ) :
    adaptiveBetaUnclamped p κ χ σ M' 0 < 1 ↔
      1 + κ - χ < 2 * Real.goldenRatio * (1 + σ) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hD : 0 < (1 - p) * χ + (1 + σ) * Real.goldenRatio := by
    have h := adaptive_denom_pos hp.le hχ hσ M' 0
    simp only [mul_zero, Real.sqrt_zero, add_zero] at h; linarith
  rw [adaptiveBetaUnclamped_zero_grad hp.le hχ hσ, div_lt_one hD, lt_div_iff₀ h1p]
  constructor <;> intro h <;> linarith

/-- **Strict monotonicity of `adaptiveBetaUnclamped` in `κ`**
(`short_sections/additional_theory.tex`, line 16): for `p < 1`, `0 ≤ χ`, and `0 ≤ σ`,
`κ ↦ adaptiveBetaUnclamped p κ χ σ M' g_norm` is strictly increasing. -/
theorem strictMono_adaptiveBetaUnclamped_kappa {p χ σ : ℝ}
    (hp : p < 1) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (M' g_norm : ℝ) :
    StrictMono (fun κ ↦ adaptiveBetaUnclamped p κ χ σ M' g_norm) := fun _ _ hlt ↦ by
  dsimp only
  rw [adaptiveBetaUnclamped_eq_div hp.le hχ hσ, adaptiveBetaUnclamped_eq_div hp.le hχ hσ]
  exact div_lt_div_of_pos_right (by nlinarith [sub_pos.mpr hp])
    (adaptive_denom_pos hp.le hχ hσ M' g_norm)

/-- **Strict antitonicity of `adaptiveBetaUnclamped` in `χ`** on `[0, ∞)` in the
positive-momentum regime `(1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) < (1 - p) * (1 + κ)`
(`short_sections/additional_theory.tex`, line 16). -/
theorem strictAntiOn_adaptiveBetaUnclamped_chi {p κ σ M' g_norm : ℝ} (hp : p < 1) (hσ : 0 ≤ σ)
    (hpos : (1 + σ) * (Real.goldenRatio + √(M' / 6 * g_norm)) < (1 - p) * (1 + κ)) :
    StrictAntiOn (fun χ ↦ adaptiveBetaUnclamped p κ χ σ M' g_norm) (Set.Ici 0) :=
  fun _ hχ₁ _ hχ₂ hlt ↦ by
    dsimp only; rw [adaptiveBetaUnclamped_eq_div hp.le hχ₁ hσ,
      adaptiveBetaUnclamped_eq_div hp.le hχ₂ hσ]
    exact div_lt_div_of_pos_left (sub_pos.mpr hpos) (adaptive_denom_pos hp.le hχ₁ hσ M' g_norm)
      (by nlinarith [sub_pos.mpr hp])

end AdaptiveFormulaRegimes

end Papers.arxiv_2210_11869
