module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.ScalingAndGlobalBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone

/-!
# Model Reduction, QSSA Root Approximations, and Peak-Time Dynamics

This module formalizes under standard Lean axioms the quasi-steady-state algebraic root bounds,
quadratic root approximation, source discrepancy counterexamples and repaired `10%`-accuracy bound,
perturbation dynamics around `qssaRoot`, unconditional existence and uniqueness of the peak
diacylglycerol time `dgPeakTime`, initial-layer substrate decay bounds, and linear stability
eigenvalue from Section 4 of Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner
(`arXiv:2209.06667v1`, lines 839–1064).

## Main declarations

- `Papers.arxiv_2209_06667.vKappaCond_iff`,
  `Papers.arxiv_2209_06667.admissible_of_two_thirds`,
  `Papers.arxiv_2209_06667.qssaRoot_le_half_of_two_thirds`,
  `Papers.arxiv_2209_06667.qssaRoot_le_half`: parameter equivalences and `1 / 2` upper bounds on
  `qssaRoot`.
- `Papers.arxiv_2209_06667.qssaRoot_le_m1_div_V`,
  `Papers.arxiv_2209_06667.qssaRoot_le_sqrt_div_two_kappa_V`: asymptotic `O(1 / V)` and
  `O(1 / √(2 κ V))` bounds on `qssaRoot`.
- `Papers.arxiv_2209_06667.qssaQuadApprox`, `Papers.arxiv_2209_06667.qssaQuadApprox_quad_eq`,
  `Papers.arxiv_2209_06667.radicand_pos_of_vKappaCond`,
  `Papers.arxiv_2209_06667.dgLoss_cubic_decomp`, `Papers.arxiv_2209_06667.cubic_rem_le_twelfth`:
  quadratic approximation formula, radicand positivity, and cubic remainder estimate.
- `Papers.arxiv_2209_06667.errata_lemma_4_1_missing_m1`,
  `Papers.arxiv_2209_06667.errata_lemma_4_1_ten_percent_counterexample`,
  `Papers.arxiv_2209_06667.qssaQuadApprox_rel_error_le_tenth`: real-carrier counterexamples to
  the printed Lemma 4.1 accuracy claim under `4 / (1 + 2 * κ) ≤ V` and sharp repaired `10%`
  relative-accuracy theorem under `6 / (1 + 2 * κ) ≤ V`.
- `Papers.arxiv_2209_06667.qssaPerturb`, `Papers.arxiv_2209_06667.qpiBracket`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_q_eq_qpi`,
  `Papers.arxiv_2209_06667.existsUnique_dgPeakTime`,
  `Papers.arxiv_2209_06667.dgPeakTime`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_qssaPerturb`,
  `Papers.arxiv_2209_06667.qssaLinearEigenvalue_neg`: perturbation variable `π(t)`, factored
  `q'` equation, unconditional peak-time existence/uniqueness and monotonicity, initial-layer
  substrate velocity bounds, `π` evolution equation, and linear stability eigenvalue.

## Source correspondence

- `ArXiv.tex`, Section 4, Lemma 4.1 (`\label{lem:tildeq}`,
  `\eqref{Vkappacon}`, `\eqref{QSSAapprox}`, `\eqref{QSSAApprox}`, `\eqref{VVVVV}`, lines 884–953):
  `vKappaCond_iff`, `qssaRoot_le_half_of_two_thirds`, `qssaRoot_le_half`, `qssaRoot_le_m1_div_V`,
  `qssaRoot_le_sqrt_div_two_kappa_V`, `qssaQuadApprox`, `radicand_pos_of_vKappaCond`,
  `dgLoss_cubic_decomp`, `cubic_rem_le_twelfth`, `qssaQuadApprox_rel_error_le_tenth`.
- `ArXiv.tex`, Section 4.1 (`\eqref{eq:qpi}`, `\eqref{useful}`,
  `\eqref{eq:pi}`, lines 971–1064): `qssaPerturb`, `qpiBracket`, `qpiBracket_pos`,
  `hasDerivWithinAt_q_eq_qpi`, `existsUnique_dgPeakTime`, `dgPeakTime`,
  `strictMonoOn_q_Icc_dgPeakTime`, `strictAntiOn_q_Ici_dgPeakTime`,
  `initial_layer_s_deriv_bounds`, `hasDerivWithinAt_qssaPerturb`, `qssaLinearEigenvalue_neg`.

## Formalization Notes

In `arXiv:2209.06667v1`, Lemma 4.1 (`\label{lem:tildeq}`, lines 898–906), display
`\eqref{QSSAapprox}` omits the substrate factor `m1 K s` from `I = m1 K s / V` (used in the proof
on lines 911 and 926–927), and even with `I = m1 K s / V` restored, the hypothesis
`4 / (1 + 2 * κ) ≤ V` permits relative and absolute errors strictly exceeding `1 / 10` (for
instance at `K = 1 / 99, V = 4, κ = 0, s = 1`, formalized in
`errata_lemma_4_1_ten_percent_counterexample`). Strengthening the threshold to
`6 / (1 + 2 * κ) ≤ V` yields `10%` relative accuracy uniformly for all `0 < K` and `0 ≤ s`
(`qssaQuadApprox_rel_error_le_tenth`).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Lemma 4.1 Parameter Conditions, Asymptotic Bounds, and Quadratic Approximation -/

/-- Equivalence between `4 / (1 + 2 * κ) ≤ V` and `2 / V - 1 / 2 ≤ κ` for `0 < V` and `0 ≤ κ`. -/
theorem vKappaCond_iff {V κ : ℝ} (hV : 0 < V) (hκ : 0 ≤ κ) :
    4 / (1 + 2 * κ) ≤ V ↔ 2 / V - 1 / 2 ≤ κ := by
  have hden : 0 < 1 + 2 * κ := by linarith
  rw [div_le_iff₀ hden]
  constructor <;> intro h
  · rw [sub_le_iff_le_add]
    have hmul : 2 ≤ (κ + 1 / 2) * V := by nlinarith
    exact (div_le_iff₀ hV).mpr hmul
  · have hmul : 2 ≤ (κ + 1 / 2) * V := (div_le_iff₀ hV).mp (by linarith)
    nlinarith

/-- Characterization of `1 / V ≤ dgLoss κ (1 / 2)` as `2 / V - 2 / 3 ≤ κ` for `0 < V`. -/
theorem inv_V_le_dgLoss_half_iff {V κ : ℝ} (hV : 0 < V) :
    1 / V ≤ dgLoss κ (1 / 2) ↔ 2 / V - 2 / 3 ≤ κ := by
  have hdg : dgLoss κ (1 / 2) = 1 / 3 + κ / 2 := by
    rw [dgLoss_def, m2_def]
    norm_num
    ring
  rw [hdg]
  constructor <;> intro h
  · have h2 : 2 / V ≤ 2 / 3 + κ := by
      have hm := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (1 / V) = 2 / V by ring]
    linarith
  · have h2 : 2 / V ≤ 2 / 3 + κ := by linarith
    have hm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hV0 : 0 ≤ 1 / V := by positivity
    linarith [show (1 / 2) * (2 / V) = 1 / V by ring]

/-- Whenever `2 / V - 2 / 3 ≤ κ` (with `0 < K`, `0 < V`, `0 ≤ κ`, `0 ≤ s`), the QSSA admissibility
condition `0 < κ ∨ m1 K s < V` holds automatically. -/
theorem admissible_of_two_thirds {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hcond : 2 / V - 2 / 3 ≤ κ) :
    0 < κ ∨ m1 K s < V := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · right
    have h2V : 2 / V ≤ 2 / 3 := by linarith
    have hV3 : 3 ≤ V := by
      have hm := (div_le_iff₀ hV).mp h2V
      linarith
    exact (m1_lt_one hK hs).trans_le (by linarith)
  · exact Or.inl hκ_pos

/-- Under `2 / V - 2 / 3 ≤ κ` (with `0 < K`, `0 < V`, `0 ≤ κ`, `0 ≤ s`), the QSSA root satisfies
`qssaRoot K V κ s ≤ 1 / 2`. -/
theorem qssaRoot_le_half_of_two_thirds {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hcond : 2 / V - 2 / 3 ≤ κ) :
    qssaRoot K V κ s ≤ 1 / 2 := by
  have hadm := admissible_of_two_thirds hK hV hκ hs hcond
  have hspec := qssaRoot_spec hK hV hκ hs hadm
  have hm1_lt : m1 K s < 1 := m1_lt_one hK hs
  have hdg_lt : dgLoss κ (qssaRoot K V κ s) < 1 / V := by
    rw [lt_div_iff₀ hV]
    linarith
  have hdg_half : 1 / V ≤ dgLoss κ (1 / 2) := (inv_V_le_dgLoss_half_iff hV).mpr hcond
  by_contra hgt
  push Not at hgt
  have hmono := strictMonoOn_dgLoss hκ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (qssaRoot_nonneg K V κ s) hgt
  linarith

/-- Under `4 / (1 + 2 * κ) ≤ V` (with `0 < K`, `0 < V`, `0 ≤ κ`, `0 ≤ s`), the QSSA root satisfies
`qssaRoot K V κ s ≤ 1 / 2`. -/
theorem qssaRoot_le_half {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hvκ : 4 / (1 + 2 * κ) ≤ V) :
    qssaRoot K V κ s ≤ 1 / 2 := by
  have h1 := (vKappaCond_iff hV hκ).mp hvκ
  exact qssaRoot_le_half_of_two_thirds hK hV hκ hs (by linarith)

/-- Large-`V` regime bounds on `qssaRoot`: in general
`qssaRoot K V κ s ≤ (1 + qssaRoot K V κ s) * m1 K s / V`; when `4 / (1 + 2 * κ) ≤ V`,
`qssaRoot K V κ s ≤ (3 / 2) * (m1 K s / V) ≤ 3 / (2 * V)`; and when `1 / 2 ≤ κ`,
`qssaRoot K V κ s ≤ m1 K s / V ≤ 1 / V`. -/
theorem qssaRoot_le_m1_div_V {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hadm : 0 < κ ∨ m1 K s < V) :
    qssaRoot K V κ s ≤ (1 + qssaRoot K V κ s) * m1 K s / V ∧
    (4 / (1 + 2 * κ) ≤ V →
      qssaRoot K V κ s ≤ (3 / 2) * (m1 K s / V) ∧ (3 / 2) * (m1 K s / V) ≤ 3 / (2 * V)) ∧
    (1 / 2 ≤ κ → qssaRoot K V κ s ≤ m1 K s / V ∧ m1 K s / V ≤ 1 / V) := by
  let q := qssaRoot K V κ s
  have hq_nn : 0 ≤ q := qssaRoot_nonneg K V κ s
  have h1q_pos : 0 < 1 + q := by linarith
  have hspec : V * dgLoss κ q = m1 K s := qssaRoot_spec hK hV hκ hs hadm
  have hm1_le : m1 K s ≤ 1 := (m1_lt_one hK hs).le
  have hm1_nn : 0 ≤ m1 K s := m1_nonneg hK hs
  have hbase : q ≤ (1 + q) * m1 K s / V := by
    have hdg_ge : q / (1 + q) ≤ dgLoss κ q := by
      rw [dgLoss_def, m2_def]
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ) (sq_nonneg q)]
    have hVm : V * (q / (1 + q)) ≤ m1 K s := by
      calc V * (q / (1 + q)) ≤ V * dgLoss κ q := mul_le_mul_of_nonneg_left hdg_ge hV.le
        _ = m1 K s := hspec
    rw [le_div_iff₀ hV]
    have hVq : V * q / (1 + q) ≤ m1 K s := by rwa [mul_div_assoc]
    have hm := (div_le_iff₀ h1q_pos).mp hVq
    linarith
  refine ⟨hbase, fun hvκ ↦ ?_, fun hκ_half ↦ ?_⟩
  · have hq_half : q ≤ 1 / 2 := qssaRoot_le_half hK hV hκ hs hvκ
    have h1 : q ≤ (3 / 2) * (m1 K s / V) := by
      calc q ≤ (1 + q) * m1 K s / V := hbase
        _ = (1 + q) * (m1 K s / V) := by ring
        _ ≤ (3 / 2) * (m1 K s / V) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hm1_nn hV.le)
    have h2 : (3 / 2) * (m1 K s / V) ≤ 3 / (2 * V) := by
      have hdiv : m1 K s / V ≤ 1 / V := div_le_div_of_nonneg_right hm1_le hV.le
      calc (3 / 2) * (m1 K s / V) ≤ (3 / 2) * (1 / V) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 3 / (2 * V) := by ring
    exact ⟨h1, h2⟩
  · have hdg_ge_q : q ≤ dgLoss κ q := by
      rw [dgLoss_def, m2_def]
      have hdiff : q / (1 + q) + 2 * κ * q ^ 2 - q =
          q ^ 2 * (2 * κ * (1 + q) - 1) / (1 + q) := by
        field_simp [h1q_pos.ne']
        ring
      have hnum_nn : 0 ≤ q ^ 2 * (2 * κ * (1 + q) - 1) :=
        mul_nonneg (sq_nonneg q) (by nlinarith)
      linarith [div_nonneg hnum_nn h1q_pos.le]
    have h1 : q ≤ m1 K s / V := by
      rw [le_div_iff₀ hV]
      nlinarith
    exact ⟨h1, div_le_div_of_nonneg_right hm1_le hV.le⟩

/-- Large-`κ V` regime bound on `qssaRoot`: for `0 < K`, `0 < V`, `0 < κ`, and `0 ≤ s`,
`qssaRoot K V κ s ≤ √(m1 K s / (2 * κ * V)) ≤ 1 / √(2 * κ * V)`. -/
theorem qssaRoot_le_sqrt_div_two_kappa_V {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ) (hs : 0 ≤ s) :
    qssaRoot K V κ s ≤ Real.sqrt (m1 K s / (2 * κ * V)) ∧
    Real.sqrt (m1 K s / (2 * κ * V)) ≤ 1 / Real.sqrt (2 * κ * V) := by
  let q := qssaRoot K V κ s
  have hq_nn : 0 ≤ q := qssaRoot_nonneg K V κ s
  have hspec := qssaRoot_spec hK hV hκ.le hs (Or.inl hκ)
  have hm2_nn : 0 ≤ m2 q := m2_nonneg hq_nn
  have h2κV_pos : 0 < 2 * κ * V := by positivity
  have hsq_le : q ^ 2 ≤ m1 K s / (2 * κ * V) := by
    rw [le_div_iff₀ h2κV_pos]
    rw [dgLoss_def] at hspec
    nlinarith
  have h1 : q ≤ Real.sqrt (m1 K s / (2 * κ * V)) := by
    calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq_nn).symm
      _ ≤ Real.sqrt (m1 K s / (2 * κ * V)) := Real.sqrt_le_sqrt hsq_le
  have h2 : Real.sqrt (m1 K s / (2 * κ * V)) ≤ 1 / Real.sqrt (2 * κ * V) := by
    have hdiv : m1 K s / (2 * κ * V) ≤ 1 / (2 * κ * V) :=
      div_le_div_of_nonneg_right (m1_lt_one hK hs).le h2κV_pos.le
    calc Real.sqrt (m1 K s / (2 * κ * V))
      _ ≤ Real.sqrt (1 / (2 * κ * V)) := Real.sqrt_le_sqrt hdiv
      _ = 1 / Real.sqrt (2 * κ * V) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact ⟨h1, h2⟩

/-- Quadratic leading-order approximation `2 * I / (√(1 + 4 * I * (2 * κ - 1)) + 1)` to the QSSA
root for input `I = m1 K s / V`. -/
def qssaQuadApprox (κ I : ℝ) : ℝ :=
  2 * I / (Real.sqrt (1 + 4 * I * (2 * κ - 1)) + 1)

/-- Defining equality for `qssaQuadApprox`. -/
theorem qssaQuadApprox_def (κ I : ℝ) :
    qssaQuadApprox κ I = 2 * I / (Real.sqrt (1 + 4 * I * (2 * κ - 1)) + 1) := rfl

/-- Pointwise evaluation of `qssaQuadApprox` at `I = 0`. -/
@[simp, grind =]
theorem qssaQuadApprox_zero (κ : ℝ) : qssaQuadApprox κ 0 = 0 := by
  rw [qssaQuadApprox_def]
  simp only [mul_zero, zero_mul, add_zero, zero_div]

/-- Exact quadratic equation `(2 * κ - 1) * q₀ ^ 2 + q₀ = I` satisfied by
`q₀ = qssaQuadApprox κ I` whenever the radicand `1 + 4 * I * (2 * κ - 1)` is nonnegative. -/
theorem qssaQuadApprox_quad_eq (κ I : ℝ) (hrad : 0 ≤ 1 + 4 * I * (2 * κ - 1)) :
    (2 * κ - 1) * (qssaQuadApprox κ I) ^ 2 + qssaQuadApprox κ I = I := by
  rw [qssaQuadApprox_def]
  let S := Real.sqrt (1 + 4 * I * (2 * κ - 1))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS1_ne : S + 1 ≠ 0 := by linarith
  have hS_sq : 1 + 4 * I * (2 * κ - 1) = S ^ 2 := (Real.sq_sqrt hrad).symm
  calc (2 * κ - 1) * (2 * I / (S + 1)) ^ 2 + 2 * I / (S + 1)
    _ = I * ((1 + 4 * I * (2 * κ - 1)) + 2 * S + 1) / (S + 1) ^ 2 := by
        field_simp [hS1_ne]; ring
    _ = I * (S + 1) ^ 2 / (S + 1) ^ 2 := by rw [hS_sq]; ring
    _ = I := mul_div_cancel_right₀ I (pow_ne_zero 2 hS1_ne)

private lemma one_add_two_mul_qssaQuadApprox (κ I : ℝ) (hrad : 0 ≤ 1 + 4 * I * (2 * κ - 1)) :
    1 + 2 * (2 * κ - 1) * qssaQuadApprox κ I = Real.sqrt (1 + 4 * I * (2 * κ - 1)) := by
  rw [qssaQuadApprox_def]
  let S := Real.sqrt (1 + 4 * I * (2 * κ - 1))
  have hS1_ne : S + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + 4 * I * (2 * κ - 1))]
  have hS_sq : 1 + 4 * I * (2 * κ - 1) = S ^ 2 := (Real.sq_sqrt hrad).symm
  calc 1 + 2 * (2 * κ - 1) * (2 * I / (S + 1))
    _ = ((1 + 4 * I * (2 * κ - 1)) + S) / (S + 1) := by field_simp [hS1_ne]; ring
    _ = S * (S + 1) / (S + 1) := by rw [hS_sq]; ring
    _ = S := mul_div_cancel_right₀ S hS1_ne

/-- Cubic remainder decomposition `dgLoss κ q = (2 * κ - 1) * q ^ 2 + q + q ^ 3 / (1 + q)` for
`1 + q ≠ 0`. -/
theorem dgLoss_cubic_decomp (κ : ℝ) {q : ℝ} (hq : 1 + q ≠ 0) :
    dgLoss κ q = (2 * κ - 1) * q ^ 2 + q + q ^ 3 / (1 + q) := by
  rw [dgLoss_def, m2_def]
  field_simp [hq]
  ring

/-- Uniform bound `q ^ 3 / (1 + q) ≤ 1 / 12` on the cubic remainder for `0 ≤ q ≤ 1 / 2`. -/
theorem cubic_rem_le_twelfth {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    q ^ 3 / (1 + q) ≤ 1 / 12 := by
  rw [div_le_iff₀ (by linarith)]
  have hfac : 1 + q - 12 * q ^ 3 = (1 - 2 * q) * (6 * q ^ 2 + 3 * q + 1) := by ring
  have hpos : 0 ≤ (1 - 2 * q) * (6 * q ^ 2 + 3 * q + 1) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg q])
  linarith

/-- Under `4 / (1 + 2 * κ) ≤ V` (`0 < K`, `0 < V`, `0 ≤ κ`, `0 ≤ s`), the discriminant radicand
`1 + 4 * (m1 K s / V) * (2 * κ - 1)` is strictly positive,
`qssaQuadApprox κ (m1 K s / V) ≤ 1 / 2`, `qssaRoot K V κ s ≤ qssaQuadApprox κ (m1 K s / V)`,
and the inequality is strict whenever `0 < s`. -/
theorem radicand_pos_of_vKappaCond {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hvκ : 4 / (1 + 2 * κ) ≤ V) :
    0 < 1 + 4 * (m1 K s / V) * (2 * κ - 1) ∧
    qssaQuadApprox κ (m1 K s / V) ≤ 1 / 2 ∧
    qssaRoot K V κ s ≤ qssaQuadApprox κ (m1 K s / V) ∧
    (0 < s → qssaRoot K V κ s < qssaQuadApprox κ (m1 K s / V)) := by
  let I := m1 K s / V
  have hm1_nn : 0 ≤ m1 K s := m1_nonneg hK hs
  have hm1_lt : m1 K s < 1 := m1_lt_one hK hs
  have hI_nn : 0 ≤ I := div_nonneg hm1_nn hV.le
  have hI_lt : I < 1 / V := div_lt_div_of_pos_right hm1_lt hV
  have h12κ : 0 < 1 + 2 * κ := by linarith
  have hV_mul : 4 ≤ V * (1 + 2 * κ) := (div_le_iff₀ h12κ).mp hvκ
  have hI_bound : I < (1 + 2 * κ) / 4 := by
    have h1V : 1 / V ≤ (1 + 2 * κ) / 4 := by
      rw [div_le_div_iff₀ hV (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact hI_lt.trans_le h1V
  have hrad_pos : 0 < 1 + 4 * I * (2 * κ - 1) := by
    rcases le_or_gt (1 / 2 : ℝ) κ with hκ_ge | hκ_lt
    · have : 0 ≤ 4 * I * (2 * κ - 1) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have hprod : (1 + 2 * κ) * (1 - 2 * κ) ≤ 1 := by nlinarith [sq_nonneg κ]
      have h4I : 4 * I * (1 - 2 * κ) < 1 := by
        calc 4 * I * (1 - 2 * κ)
          _ < 4 * ((1 + 2 * κ) / 4) * (1 - 2 * κ) :=
              mul_lt_mul_of_pos_right (by linarith) (by linarith)
          _ = (1 + 2 * κ) * (1 - 2 * κ) := by ring
          _ ≤ 1 := hprod
      linarith
  let S := Real.sqrt (1 + 4 * I * (2 * κ - 1))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have hq0_half : qssaQuadApprox κ I ≤ 1 / 2 := by
    rw [qssaQuadApprox_def, div_le_iff₀ (by linarith : (0 : ℝ) < S + 1)]
    rcases le_or_gt (4 * I) 1 with h4I | h4I
    · linarith
    · suffices h : 4 * I - 1 ≤ S by linarith
      have hsq : (4 * I - 1) ^ 2 ≤ 1 + 4 * I * (2 * κ - 1) := by nlinarith [hI_bound]
      calc 4 * I - 1 = Real.sqrt ((4 * I - 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ S := Real.sqrt_le_sqrt hsq
  have hstrict : 0 < s → qssaRoot K V κ s < qssaQuadApprox κ I := fun hs_pos ↦ by
    let q := qssaRoot K V κ s
    let q₀ := qssaQuadApprox κ I
    have hadm : 0 < κ ∨ m1 K s < V :=
      admissible_of_two_thirds hK hV hκ hs (by linarith [(vKappaCond_iff hV hκ).mp hvκ])
    have hq_pos : 0 < q := qssaRoot_pos hK hV hκ hs_pos hadm
    have hq_half : q ≤ 1 / 2 := qssaRoot_le_half hK hV hκ hs hvκ
    have hspec : dgLoss κ q = I := by
      have hVspec := qssaRoot_spec hK hV hκ hs hadm
      dsimp only [I]
      rw [← hVspec, mul_div_cancel_left₀ _ hV.ne']
    have hcub := dgLoss_cubic_decomp κ (q := q) (by linarith)
    have hquad := qssaQuadApprox_quad_eq κ I hrad_pos.le
    have hdiff : (q₀ - q) * (1 + (2 * κ - 1) * (q + q₀)) = q ^ 3 / (1 + q) := by
      calc (q₀ - q) * (1 + (2 * κ - 1) * (q + q₀))
        _ = ((2 * κ - 1) * q₀ ^ 2 + q₀) - ((2 * κ - 1) * q ^ 2 + q) := by ring
        _ = I - (dgLoss κ q - q ^ 3 / (1 + q)) := by rw [hquad, hcub]; ring
        _ = q ^ 3 / (1 + q) := by rw [hspec]; ring
    have h1q_nn : 0 ≤ 1 + 2 * (2 * κ - 1) * q := by nlinarith
    have h1q0_pos : 0 < 1 + 2 * (2 * κ - 1) * q₀ := by
      rw [one_add_two_mul_qssaQuadApprox κ I hrad_pos.le]
      exact hS_pos
    have hfac_pos : 0 < 1 + (2 * κ - 1) * (q + q₀) := by linarith
    have hrhs_pos : 0 < q ^ 3 / (1 + q) := div_pos (pow_pos hq_pos 3) (by linarith)
    nlinarith
  have hle : qssaRoot K V κ s ≤ qssaQuadApprox κ I := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [I, m1_zero, zero_div, qssaRoot_zero, qssaQuadApprox_zero, le_rfl]
    · exact (hstrict hs_pos).le
  exact ⟨hrad_pos, hq0_half, hle, hstrict⟩

/-! ## 2. Errata 1 Counterexamples and Repaired 10%-Accuracy Theorem -/

/-- Counterexample witnessing that the `s`-independent rational quadratic formula (with `I`
replaced by `1 / V`) violates `10%` relative accuracy at `K = 1, V = 4, κ = 0, s = 1`:
`qssaRoot 1 4 0 1 = 1 / 7`, whereas the `s`-independent formula evaluates to `1 / 2`. -/
theorem errata_lemma_4_1_missing_m1 :
    4 / (1 + 2 * (0 : ℝ)) ≤ (4 : ℝ) ∧
    qssaRoot 1 4 0 1 = 1 / 7 ∧
    (1 / (4 : ℝ)) * (2 / (Real.sqrt (1 + 4 * (2 * (0 : ℝ) - 1) / 4) + 1)) = 1 / 2 ∧
    |(1 / 2 : ℝ) - qssaRoot 1 4 0 1| > (1 / 10) * qssaRoot 1 4 0 1 := by
  have hq : qssaRoot 1 4 0 1 = 1 / 7 := by
    symm
    refine eq_qssaRoot_of_dgLoss_eq zero_lt_one (by norm_num) le_rfl zero_le_one (by norm_num) ?_
    rw [dgLoss_def, m2_def, m1_def]
    norm_num
  have hrhs : (1 / (4 : ℝ)) * (2 / (Real.sqrt (1 + 4 * (2 * (0 : ℝ) - 1) / 4) + 1)) = 1 / 2 := by
    have h0 : 1 + 4 * (2 * (0 : ℝ) - 1) / 4 = 0 := by norm_num
    rw [h0, Real.sqrt_zero]
    norm_num
  refine ⟨by norm_num, hq, hrhs, ?_⟩
  rw [hq]
  norm_num

/-- Counterexample witnessing that even with `I = m1 K s / V`, the weaker parameter condition
`4 / (1 + 2 * κ) ≤ V` permits relative and absolute errors strictly exceeding `1 / 10` at the
admissible parameter choice `K = 1 / 99, V = 4, κ = 0, s = 1`: `qssaRoot = 99 / 301` while
`qssaQuadApprox = 9 / 20`. -/
theorem errata_lemma_4_1_ten_percent_counterexample :
    4 / (1 + 2 * (0 : ℝ)) ≤ (4 : ℝ) ∧
    qssaRoot (1 / 99) 4 0 1 = 99 / 301 ∧
    qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) = 9 / 20 ∧
    (qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) - qssaRoot (1 / 99) 4 0 1) /
      qssaRoot (1 / 99) 4 0 1 > 1 / 10 ∧
    (qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) - qssaRoot (1 / 99) 4 0 1) /
      qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) > 1 / 10 ∧
    qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) - qssaRoot (1 / 99) 4 0 1 > 1 / 10 := by
  have hq : qssaRoot (1 / 99) 4 0 1 = 99 / 301 := by
    symm
    refine eq_qssaRoot_of_dgLoss_eq (by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num) ?_
    rw [dgLoss_def, m2_def, m1_def]
    norm_num
  have hq0 : qssaQuadApprox 0 (m1 (1 / 99) 1 / 4) = 9 / 20 := by
    rw [qssaQuadApprox_def, m1_def]
    have hrad : (1 : ℝ) + 4 * (1 / (1 / 99 + 1) / 4) * (2 * 0 - 1) = (1 / 10) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  refine ⟨by norm_num, hq, hq0, ?_, ?_, ?_⟩ <;> rw [hq, hq0] <;> norm_num

/-- Uniform `10%` relative accuracy of `qssaQuadApprox`: for all `0 < K`, `0 < V`, `0 ≤ κ`, and
`0 ≤ s` satisfying `6 / (1 + 2 * κ) ≤ V`, the quadratic approximation
`qssaQuadApprox κ (m1 K s / V)` approximates `qssaRoot K V κ s` from above within `10%` relative
error. -/
theorem qssaQuadApprox_rel_error_le_tenth {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hvκ : 6 / (1 + 2 * κ) ≤ V) :
    qssaRoot K V κ s ≤ qssaQuadApprox κ (m1 K s / V) ∧
    qssaQuadApprox κ (m1 K s / V) - qssaRoot K V κ s ≤ (1 / 10) * qssaRoot K V κ s ∧
    |qssaQuadApprox κ (m1 K s / V) - qssaRoot K V κ s| ≤ (1 / 10) * qssaRoot K V κ s := by
  have h12κ : 0 < 1 + 2 * κ := by linarith
  have hvκ4 : 4 / (1 + 2 * κ) ≤ V :=
    (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) h12κ.le).trans hvκ
  obtain ⟨hrad_pos, _, hle, _⟩ := radicand_pos_of_vKappaCond hK hV hκ hs hvκ4
  suffices herr :
      qssaQuadApprox κ (m1 K s / V) - qssaRoot K V κ s ≤ (1 / 10) * qssaRoot K V κ s by
    exact ⟨hle, herr, by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact herr⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [m1_zero, zero_div, qssaQuadApprox_zero, qssaRoot_zero, sub_zero, mul_zero, le_rfl]
  let I := m1 K s / V
  let q := qssaRoot K V κ s
  let q₀ := qssaQuadApprox κ I
  have hadm : 0 < κ ∨ m1 K s < V :=
    admissible_of_two_thirds hK hV hκ hs_pos.le (by linarith [(vKappaCond_iff hV hκ).mp hvκ4])
  have hq_pos : 0 < q := qssaRoot_pos hK hV hκ hs_pos hadm
  have hspec : dgLoss κ q = I := by
    have hVspec := qssaRoot_spec hK hV hκ hs_pos.le hadm
    dsimp only [I]
    rw [← hVspec, mul_div_cancel_left₀ _ hV.ne']
  have hdg_lt : dgLoss κ q < (1 + 2 * κ) / 6 := by
    have hI_lt : I < 1 / V := div_lt_div_of_pos_right (m1_lt_one hK hs_pos.le) hV
    have h1V : 1 / V ≤ (1 + 2 * κ) / 6 := by
      rw [div_le_div_iff₀ hV (by norm_num : (0 : ℝ) < 6)]
      have hm := (div_le_iff₀ h12κ).mp hvκ
      linarith
    rw [hspec]
    exact hI_lt.trans_le h1V
  have h1_6q2 : 0 < 1 - 6 * q ^ 2 := by
    by_contra hle0
    push Not at hle0
    have hq_gt_fifth : 1 / 5 < q := by nlinarith
    have hm2_gt : 1 / 6 < q / (1 + q) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by linarith)]
      linarith
    have hκ_ge : κ / 3 ≤ 2 * κ * q ^ 2 := by nlinarith
    have hdg_ge : (1 + 2 * κ) / 6 < dgLoss κ q := by
      rw [dgLoss_def, m2_def]
      linarith
    linarith
  have hq_lt_5_12 : q < 5 / 12 := by nlinarith
  have hfac_pos : 0 < 1 + (2 * κ - 1) * (q₀ + (11 / 10) * q) := by
    have h1 : 0 < 1 + 2 * (2 * κ - 1) * q₀ := by
      rw [one_add_two_mul_qssaQuadApprox κ I hrad_pos.le]
      exact Real.sqrt_pos.mpr hrad_pos
    have h2 : 0 < 1 + 2 * (2 * κ - 1) * ((11 / 10) * q) := by nlinarith
    linarith
  have hquad_diff :
      ((11 / 10) * q - q₀) * (1 + (2 * κ - 1) * (q₀ + (11 / 10) * q)) =
        (21 / 100) * (2 * κ - 1) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q) := by
    have hquad := qssaQuadApprox_quad_eq κ I hrad_pos.le
    have hcub := dgLoss_cubic_decomp κ (q := q) (by linarith)
    calc ((11 / 10) * q - q₀) * (1 + (2 * κ - 1) * (q₀ + (11 / 10) * q))
      _ = ((2 * κ - 1) * ((11 / 10) * q) ^ 2 + (11 / 10) * q) -
            ((2 * κ - 1) * q₀ ^ 2 + q₀) := by ring
      _ = ((121 / 100) * (2 * κ - 1) * q ^ 2 + (11 / 10) * q) - I := by
            rw [hquad]; ring
      _ = ((121 / 100) * (2 * κ - 1) * q ^ 2 + (11 / 10) * q) -
            ((2 * κ - 1) * q ^ 2 + q + q ^ 3 / (1 + q)) := by
            rw [← hspec, hcub]
      _ = (21 / 100) * (2 * κ - 1) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q) := by ring
  have hrhs_nn : 0 ≤ (21 / 100) * (2 * κ - 1) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q) := by
    have h1q_pos : 0 < 1 + q := by linarith
    rcases le_or_gt q (6 / 25) with hq_small | hq_mid
    · have hκ_lb : -(21 / 100) * q ^ 2 ≤ (21 / 100) * (2 * κ - 1) * q ^ 2 := by
        nlinarith [sq_nonneg q]
      have hrat : -(21 / 100) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q) =
          q * (10 - 11 * q - 121 * q ^ 2) / (100 * (1 + q)) := by
        field_simp [h1q_pos.ne']
        ring
      have hpoly_pos : 0 ≤ 10 - 11 * q - 121 * q ^ 2 := by
        have hq2_le : q ^ 2 ≤ (6 / 25) ^ 2 := by nlinarith
        linarith
      have hdiv_nn : 0 ≤ q * (10 - 11 * q - 121 * q ^ 2) / (100 * (1 + q)) :=
        div_nonneg (mul_nonneg hq_pos.le hpoly_pos) (by positivity)
      linarith
    · have hκ_ineq : 6 * q ^ 3 + 6 * q ^ 2 + 4 * q - 2 <
          (2 * κ - 1) * (1 + q) * (1 - 6 * q ^ 2) := by
        rw [dgLoss_def, m2_def] at hdg_lt
        have hmul6 := (div_lt_div_iff₀ h1q_pos (by norm_num : (0 : ℝ) < 6)).mp
          (by
            have hrew : q / (1 + q) + 2 * κ * q ^ 2 =
                (q + 2 * κ * q ^ 2 * (1 + q)) / (1 + q) := by
              field_simp [h1q_pos.ne']
            linarith : (q + 2 * κ * q ^ 2 * (1 + q)) / (1 + q) < (1 + 2 * κ) / 6)
        nlinarith
      let P : ℝ := 100 * (1 + q) * (1 - 6 * q ^ 2)
      have hP_pos : 0 < P := mul_pos (mul_pos (by norm_num) h1q_pos) h1_6q2
      have hP_mul :
          P * ((21 / 100) * (2 * κ - 1) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q)) =
            21 * q ^ 2 * ((2 * κ - 1) * (1 + q) * (1 - 6 * q ^ 2)) +
              10 * q * (1 + q) * (1 - 6 * q ^ 2) - 100 * q ^ 3 * (1 - 6 * q ^ 2) := by
        dsimp only [P]
        field_simp [h1q_pos.ne']
        ring
      have hquintic_sos :
          726 * q ^ 4 + 66 * q ^ 3 - 76 * q ^ 2 - 32 * q + 10 =
            4 * (13 * q ^ 2 - 1) ^ 2 + 5 * (3 * q - 1) ^ 2 + (q - 1) ^ 2 +
              q ^ 2 * (50 * q ^ 2 + 66 * q - 18) := by ring
      have hquad_tail : 0 < 50 * q ^ 2 + 66 * q - 18 := by
        have hq2_gt : (6 / 25) ^ 2 < q ^ 2 := by nlinarith
        linarith
      have hquartic_pos : 0 < 726 * q ^ 4 + 66 * q ^ 3 - 76 * q ^ 2 - 32 * q + 10 := by
        rw [hquintic_sos]
        have hs1 : 0 ≤ 4 * (13 * q ^ 2 - 1) ^ 2 := by positivity
        have hs2 : 0 ≤ 5 * (3 * q - 1) ^ 2 := by positivity
        have hs3 : 0 ≤ (q - 1) ^ 2 := sq_nonneg _
        have hs4 : 0 < q ^ 2 * (50 * q ^ 2 + 66 * q - 18) :=
          mul_pos (sq_pos_of_pos hq_pos) hquad_tail
        linarith
      have hprod_pos :
          0 < P * ((21 / 100) * (2 * κ - 1) * q ^ 2 + (1 / 10) * q - q ^ 3 / (1 + q)) := by
        rw [hP_mul]
        have hlb : q * (726 * q ^ 4 + 66 * q ^ 3 - 76 * q ^ 2 - 32 * q + 10) <
            21 * q ^ 2 * ((2 * κ - 1) * (1 + q) * (1 - 6 * q ^ 2)) +
              10 * q * (1 + q) * (1 - 6 * q ^ 2) - 100 * q ^ 3 * (1 - 6 * q ^ 2) := by
          have h1 : 21 * q ^ 2 * (6 * q ^ 3 + 6 * q ^ 2 + 4 * q - 2) <
              21 * q ^ 2 * ((2 * κ - 1) * (1 + q) * (1 - 6 * q ^ 2)) :=
            mul_lt_mul_of_pos_left hκ_ineq (by positivity)
          linarith [show 21 * q ^ 2 * (6 * q ^ 3 + 6 * q ^ 2 + 4 * q - 2) +
              10 * q * (1 + q) * (1 - 6 * q ^ 2) - 100 * q ^ 3 * (1 - 6 * q ^ 2) =
              q * (726 * q ^ 4 + 66 * q ^ 3 - 76 * q ^ 2 - 32 * q + 10) by ring]
        exact (mul_pos hq_pos hquartic_pos).trans hlb
      exact nonneg_of_mul_nonneg_right hprod_pos.le hP_pos
  have hmul_nn : 0 ≤ ((11 / 10) * q - q₀) * (1 + (2 * κ - 1) * (q₀ + (11 / 10) * q)) :=
    hquad_diff.symm ▸ hrhs_nn
  have h11_ge : 0 ≤ (11 / 10) * q - q₀ := nonneg_of_mul_nonneg_left hmul_nn hfac_pos
  linarith

/-! ## 3. Perturbation Variable `qssaPerturb` and Factored `q'` Dynamics -/

/-- Perturbation variable `π(t) = q(t) - qssaRoot K V κ (s(t))` measuring the deviation of `q(t)`
from its instantaneous quasi-steady-state value. -/
def qssaPerturb (K V κ : ℝ) (s q : ℝ → ℝ) (t : ℝ) : ℝ :=
  q t - qssaRoot K V κ (s t)

/-- Defining equality for `qssaPerturb`. -/
theorem qssaPerturb_def (K V κ : ℝ) (s q : ℝ → ℝ) (t : ℝ) :
    qssaPerturb K V κ s q t = q t - qssaRoot K V κ (s t) := rfl

/-- Initial value `π(0) = -qssaRoot K V κ 1` when `s(0) = 1` and `q(0) = 0`. -/
theorem qssaPerturb_zero_of_q_zero {K V κ : ℝ} {s q : ℝ → ℝ}
    (hs0 : s 0 = 1) (hq0 : q 0 = 0) :
    qssaPerturb K V κ s q 0 = -qssaRoot K V κ 1 := by
  rw [qssaPerturb_def, hs0, hq0, zero_sub]

/-- Strictly positive bracket factor
`2 * κ * (2 * qTilde + w) + 1 / ((1 + qTilde) * (1 + qTilde + w))` appearing in the factored `q'`
and `π'` differential equations. -/
def qpiBracket (κ qTilde w : ℝ) : ℝ :=
  2 * κ * (2 * qTilde + w) + 1 / ((1 + qTilde) * (1 + qTilde + w))

/-- Defining equality for `qpiBracket`. -/
theorem qpiBracket_def (κ qTilde w : ℝ) :
    qpiBracket κ qTilde w =
      2 * κ * (2 * qTilde + w) + 1 / ((1 + qTilde) * (1 + qTilde + w)) := rfl

/-- Evaluation of `qpiBracket` at `w = 0`, recovering `(dgLoss κ)'(qTilde)`. -/
@[simp, grind =]
theorem qpiBracket_zero (κ qTilde : ℝ) :
    qpiBracket κ qTilde 0 = 1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde := by
  rw [qpiBracket_def]
  ring

/-- Strict positivity of `qpiBracket κ qTilde w` whenever `0 ≤ κ`, `0 ≤ qTilde`, and
`0 ≤ qTilde + w`. -/
theorem qpiBracket_pos {κ qTilde w : ℝ}
    (hκ : 0 ≤ κ) (hqT : 0 ≤ qTilde) (hq : 0 ≤ qTilde + w) :
    0 < qpiBracket κ qTilde w := by
  rw [qpiBracket_def]
  have h1 : 0 ≤ 2 * κ * (2 * qTilde + w) :=
    mul_nonneg (mul_nonneg (by norm_num) hκ) (by linarith)
  have h2 : 0 < 1 / ((1 + qTilde) * (1 + qTilde + w)) :=
    div_pos zero_lt_one (mul_pos (by linarith) (by linarith))
  linarith

/-- Exact algebraic factorization
`m1 K s - V * dgLoss κ (qTilde + w) = -V * w * qpiBracket κ qTilde w` whenever
`V * dgLoss κ qTilde = m1 K s`, `0 ≤ qTilde`, and `0 ≤ qTilde + w`. -/
theorem m1_sub_V_dgLoss_eq_qpi {K V κ s qTilde w : ℝ}
    (hqT : 0 ≤ qTilde) (hq : 0 ≤ qTilde + w) (heq : V * dgLoss κ qTilde = m1 K s) :
    m1 K s - V * dgLoss κ (qTilde + w) = -V * w * qpiBracket κ qTilde w := by
  have h1 : 1 + qTilde ≠ 0 := by linarith
  have h2 : 1 + (qTilde + w) ≠ 0 := by linarith
  have h3 : 1 + qTilde + w ≠ 0 := by linarith
  rw [← heq, dgLoss_def, dgLoss_def, m2_def, m2_def, qpiBracket_def]
  field_simp [h1, h2, h3]
  ring

/-- Factored right-hand derivative of `q` in terms of the QSSA perturbation `π(t)`. -/
theorem hasDerivWithinAt_q_eq_qpi {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hs : 0 ≤ s t) (hq : 0 ≤ q t) (hadm : 0 < κ ∨ m1 K (s t) < V) :
    HasDerivWithinAt q
      (-L * V * qssaPerturb K V κ s q t *
        qpiBracket κ (qssaRoot K V κ (s t)) (qssaPerturb K V κ s q t))
      (Ici 0) t := by
  refine (hsq t ht).2.congr_deriv ?_
  have hsum : qssaRoot K V κ (s t) + qssaPerturb K V κ s q t = q t := by
    rw [qssaPerturb_def]; ring
  have hfac := m1_sub_V_dgLoss_eq_qpi (qssaRoot_nonneg K V κ (s t)) (hsum ▸ hq)
    (qssaRoot_spec hK hV hκ hs hadm)
  rw [hsum] at hfac
  rw [hfac]
  ring

/-- Sign anti-alignment between the `q` velocity `L * (m1 K (s t) - V * dgLoss κ (q t))` and the
perturbation `w = qssaPerturb K V κ s q t`: `q' > 0 ↔ w < 0`, `q' = 0 ↔ w = 0`, and
`q' < 0 ↔ w > 0`. -/
theorem q_deriv_sign_iff_qssaPerturb {K L V κ : ℝ} {s q : ℝ → ℝ} {t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s t) (hq : 0 ≤ q t) (hadm : 0 < κ ∨ m1 K (s t) < V) :
    let qDeriv := L * (m1 K (s t) - V * dgLoss κ (q t))
    let w := qssaPerturb K V κ s q t
    (0 < qDeriv ↔ w < 0) ∧ (qDeriv = 0 ↔ w = 0) ∧ (qDeriv < 0 ↔ 0 < w) := by
  intro qDeriv w
  let qT := qssaRoot K V κ (s t)
  have hsum : qT + w = q t := by dsimp only [qT, w]; rw [qssaPerturb_def]; ring
  have hpos : 0 < L * V * qpiBracket κ qT w :=
    mul_pos (mul_pos hL hV) (qpiBracket_pos hκ (qssaRoot_nonneg K V κ (s t)) (hsum ▸ hq))
  have hrew : qDeriv = -(L * V * qpiBracket κ qT w) * w := by
    dsimp only [qDeriv]
    have hfac := m1_sub_V_dgLoss_eq_qpi (qssaRoot_nonneg K V κ (s t)) (hsum ▸ hq)
      (qssaRoot_spec hK hV hκ hs hadm)
    rw [hsum] at hfac
    rw [hfac]
    ring
  rw [hrew]
  refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h, mul_zero]⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

/-! ## 4. Unconditional Existence and Uniqueness of Peak Time `dgPeakTime` -/

private lemma hasDerivAt_qRhs_pureTG {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) {t : ℝ} (ht : 0 < t) :
    let s := lipolysisSolS K L V κ 0
    let q := lipolysisSolQ K L V κ 0
    let qRhs := fun τ ↦ L * (m1 K (s τ) - V * dgLoss κ (q τ))
    HasDerivAt qRhs
      (L * ((K / (K + s t) ^ 2) * (-m1 K (s t) + V * κ * q t ^ 2) -
        V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qRhs t)) t := by
  intro s q qRhs
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hs_pos : 0 < s t := hsq.s_pos hK hL hV hκ hs0 (by linarith) ht.le
  have hq_nn : 0 ≤ q t := hsq.q_nonneg hK hL hV hκ (by linarith) (by linarith) ht.le
  have hm1_d : HasDerivAt (fun τ ↦ m1 K (s τ))
      ((K / (K + s t) ^ 2) * (-m1 K (s t) + V * κ * q t ^ 2)) t :=
    (hasDerivAt_m1 (by linarith)).comp t (hsq.hasDerivAt_s ht)
  have hdg_d : HasDerivAt (fun τ ↦ dgLoss κ (q τ))
      ((1 / (1 + q t) ^ 2 + 4 * κ * q t) * qRhs t) t :=
    (hasDerivAt_dgLoss κ (by linarith)).comp t (hsq.hasDerivAt_q ht)
  exact ((hm1_d.sub (hdg_d.const_mul V)).const_mul L).congr_deriv (by ring)

private lemma qRhs_sign_around_zero_pureTG {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) {t : ℝ} (ht : 0 < t)
    (hz : L * (m1 K (lipolysisSolS K L V κ 0 t) - V * dgLoss κ (lipolysisSolQ K L V κ 0 t)) = 0) :
    let s := lipolysisSolS K L V κ 0
    let q := lipolysisSolQ K L V κ 0
    let qRhs := fun τ ↦ L * (m1 K (s τ) - V * dgLoss κ (q τ))
    (∀ᶠ τ in 𝓝[<] t, 0 < qRhs τ) ∧ (∀ᶠ τ in 𝓝[>] t, qRhs τ < 0) := by
  intro s q qRhs
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hs_pos : 0 < s t := hsq.s_pos hK hL hV hκ hs0 (by linarith) ht.le
  have hs_vel_neg : -m1 K (s t) + V * κ * q t ^ 2 < 0 := by
    refine hsq.s_deriv_neg hK hL hV hκ hs0 (by linarith) ?_ ht.le
    rw [hq0]
    have hm1_1 : 0 < m1 K 1 := m1_pos hK zero_lt_one
    nlinarith
  have hd := hasDerivAt_qRhs_pureTG hK hL hV hκ ht
  dsimp only at hd
  have hd_val_neg :
      L * ((K / (K + s t) ^ 2) * (-m1 K (s t) + V * κ * q t ^ 2) -
        V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qRhs t) < 0 := by
    have hz' : qRhs t = 0 := hz
    rw [hz', mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hL (mul_neg_of_pos_of_neg (by positivity) hs_vel_neg)
  have hsl_lt : Tendsto (slope qRhs t) (𝓝[<] t)
      (𝓝 (L * ((K / (K + s t) ^ 2) * (-m1 K (s t) + V * κ * q t ^ 2) -
        V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qRhs t))) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.hasDerivWithinAt
  have hsl_gt : Tendsto (slope qRhs t) (𝓝[>] t)
      (𝓝 (L * ((K / (K + s t) ^ 2) * (-m1 K (s t) + V * κ * q t ^ 2) -
        V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qRhs t))) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.hasDerivWithinAt
  constructor
  · filter_upwards [hsl_lt.eventually (Iio_mem_nhds hd_val_neg), self_mem_nhdsWithin] with τ hsl hτ
    have hτ_lt : τ < t := hτ
    rw [slope_def_field, show qRhs t = 0 from hz, sub_zero,
      div_lt_iff_of_neg (sub_neg.mpr hτ_lt), zero_mul] at hsl
    exact hsl
  · filter_upwards [hsl_gt.eventually (Iio_mem_nhds hd_val_neg), self_mem_nhdsWithin] with τ hsl hτ
    have hτ_gt : t < τ := hτ
    rw [slope_def_field, show qRhs t = 0 from hz, sub_zero,
      div_lt_iff₀ (sub_pos.mpr hτ_gt), zero_mul] at hsl
    exact hsl

/-- Unconditional existence and uniqueness of a positive peak time `t_m > 0` at which
`deriv (lipolysisSolQ K L V κ 0) t_m = 0` for all `0 < K`, `0 < L`, `0 < V`, and `0 ≤ κ`
(requiring no QSSA admissibility hypothesis at `s = 1`). -/
theorem existsUnique_dgPeakTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    ∃! t_m : ℝ, 0 < t_m ∧ deriv (lipolysisSolQ K L V κ 0) t_m = 0 := by
  let s := lipolysisSolS K L V κ 0
  let q := lipolysisSolQ K L V κ 0
  let qRhs : ℝ → ℝ := fun τ ↦ L * (m1 K (s τ) - V * dgLoss κ (q τ))
  obtain ⟨hsol, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hqRhs_cont : ContinuousOn qRhs (Ici 0) := by
    have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) :=
      hsq.continuousOn_s.div (continuousOn_const.add hsq.continuousOn_s) fun τ hτ ↦ by
        linarith [hsq.s_pos hK hL hV hκ hs0 (by linarith) hτ]
    have hdg_c : ContinuousOn (fun τ ↦ dgLoss κ (q τ)) (Ici 0) := by
      have hm2_c : ContinuousOn (fun τ ↦ m2 (q τ)) (Ici 0) :=
        hsq.continuousOn_q.div (continuousOn_const.add hsq.continuousOn_q) fun τ hτ ↦ by
          linarith [hsq.q_nonneg hK hL hV hκ (by linarith) (by linarith) hτ]
      exact (hm2_c.add (continuousOn_const.mul (hsq.continuousOn_q.pow 2))).congr
        fun τ _ ↦ (dgLoss_def κ (q τ)).symm
    exact continuousOn_const.mul (hm1_c.sub (continuousOn_const.mul hdg_c))
  have hq1_pos : 0 < q 1 := hsq.q_pos hK hL hV hκ hs0 (by linarith) zero_lt_one
  have hq_tendsto := (hsol.tendsto_equilibrium hK hL hV hκ hs0 (by linarith) hp0 hf0).2.1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hq_tendsto.eventually (Iio_mem_nhds hq1_pos))
  let T : ℝ := max T₁ 2
  have hT_gt1 : 1 < T := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  obtain ⟨t_m, ht_m_mem, ht_m_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT_pos.le) (hsq.continuousOn_q.mono Icc_subset_Ici_self)
  have hq1_le : q 1 ≤ q t_m := ht_m_max ⟨zero_le_one, hT_gt1.le⟩
  have ht_m_gt0 : 0 < t_m := lt_of_le_of_ne ht_m_mem.1 fun heq ↦ by
    dsimp only [q] at hq1_le
    rw [← heq, hq0] at hq1_le; linarith
  have ht_m_ltT : t_m < T := lt_of_le_of_ne ht_m_mem.2 fun heq ↦ by
    have hqT_lt : q T < q 1 := hT₁ T (le_max_left _ _)
    rw [heq] at hq1_le; linarith
  have hloc : IsLocalMax q t_m := ht_m_max.isLocalMax (Icc_mem_nhds ht_m_gt0 ht_m_ltT)
  refine ⟨t_m, ⟨ht_m_gt0, hloc.deriv_eq_zero⟩, fun t' ⟨ht'_pos, ht'_z⟩ ↦ ?_⟩
  have huniq : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ < t₂ → deriv q t₁ = 0 → deriv q t₂ = 0 → False := by
    intro t₁ t₂ ht₁ hlt hz₁ hz₂
    have hR₁ : qRhs t₁ = 0 := (hsq.hasDerivAt_q ht₁).deriv.symm.trans hz₁
    have hR₂ : qRhs t₂ = 0 := (hsq.hasDerivAt_q (ht₁.trans hlt)).deriv.symm.trans hz₂
    have hev_neg := (qRhs_sign_around_zero_pureTG hK hL hV hκ ht₁ hR₁).2
    have hev_pos := (qRhs_sign_around_zero_pureTG hK hL hV hκ (ht₁.trans hlt) hR₂).1
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
    let τ₁ := min (t₁ + δ₁ / 2) ((t₁ + t₂) / 2)
    have hτ₁_gt : t₁ < τ₁ := lt_min (by linarith) (by linarith)
    have hτ₁_lt : τ₁ < t₂ := (min_le_right _ _).trans_lt (by linarith)
    have hR_τ₁ : qRhs τ₁ < 0 := hδ₁_spec (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ₁_gt)]
      linarith [min_le_left (t₁ + δ₁ / 2) ((t₁ + t₂) / 2)]) hτ₁_gt
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_pos)
    let τ₂ := max (t₂ - δ₂ / 2) ((τ₁ + t₂) / 2)
    have hτ₂_gt : τ₁ < τ₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hτ₂_lt : τ₂ < t₂ := max_lt (by linarith) (by linarith)
    have hR_τ₂ : 0 < qRhs τ₂ := hδ₂_spec (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ₂_lt)]
      linarith [le_max_left (t₂ - δ₂ / 2) ((τ₁ + t₂) / 2)]) hτ₂_lt
    let S : Set ℝ := {τ ∈ Icc τ₁ τ₂ | 0 ≤ qRhs τ}
    have hS_closed : IsClosed S :=
      (hqRhs_cont.mono (fun u (hu : u ∈ Icc τ₁ τ₂) ↦
        (ht₁.trans hτ₁_gt).le.trans hu.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht₃_mem : sInf S ∈ S :=
      hS_closed.csInf_mem ⟨τ₂, ⟨hτ₂_gt.le, le_rfl⟩, hR_τ₂.le⟩ ⟨τ₁, fun _ hx ↦ hx.1.1⟩
    let t₃ := sInf S
    have ht₃_gt_τ₁ : τ₁ < t₃ := lt_of_le_of_ne ht₃_mem.1.1 fun heq ↦ by
      have h0 : 0 ≤ qRhs τ₁ := heq ▸ ht₃_mem.2; linarith
    have ht₃_pos : 0 < t₃ := (ht₁.trans hτ₁_gt).trans ht₃_gt_τ₁
    have hlt_on : ∀ u ∈ Ico τ₁ t₃, qRhs u < 0 := fun u hu ↦ by
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hu.2) (csInf_le ⟨τ₁, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hu.1, hu.2.le.trans ht₃_mem.1.2⟩, hge⟩)
    have hR₃_eq : qRhs t₃ = 0 := by
      apply le_antisymm _ ht₃_mem.2
      have hcont_left : ContinuousWithinAt qRhs (Ico τ₁ t₃) t₃ :=
        (hqRhs_cont t₃ ht₃_pos.le).mono fun u hu ↦ (ht₁.trans hτ₁_gt).le.trans hu.1
      have hne : (𝓝[Ico τ₁ t₃] t₃).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₃_gt_τ₁]; infer_instance
      exact le_of_tendsto hcont_left (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_on u hu).le)
    have hev₃ := (qRhs_sign_around_zero_pureTG hK hL hV hκ ht₃_pos hR₃_eq).1
    obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev₃)
    let u₀ := max τ₁ (t₃ - δ₃ / 2)
    have hu₀_lt : u₀ < t₃ := max_lt ht₃_gt_τ₁ (by linarith)
    have hpos_u₀ : 0 < qRhs u₀ := hδ₃_spec (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₀_lt)]
      linarith [le_max_right τ₁ (t₃ - δ₃ / 2)]) hu₀_lt
    have hneg_u₀ : qRhs u₀ < 0 := hlt_on u₀ ⟨le_max_left _ _, hu₀_lt⟩
    linarith
  rcases lt_trichotomy t' t_m with hlt | rfl | hgt
  · exact False.elim (huniq ht'_pos hlt ht'_z hloc.deriv_eq_zero)
  · rfl
  · exact False.elim (huniq ht_m_gt0 hgt hloc.deriv_eq_zero ht'_z)

/-- Unique peak time `t_m > 0` at which the pure-TG diacylglycerol concentration
`lipolysisSolQ K L V κ 0` attains its maximum (`deriv q t_m = 0`), returning `0` outside
`0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ`. -/
noncomputable def dgPeakTime (K L V κ : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ then
    (existsUnique_dgPeakTime h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- Defining equality for `dgPeakTime`. -/
theorem dgPeakTime_def (K L V κ : ℝ) :
    dgPeakTime K L V κ =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ then
        (existsUnique_dgPeakTime h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
      else 0 := rfl

/-- Strict positivity `0 < dgPeakTime K L V κ`. -/
theorem dgPeakTime_pos {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    0 < dgPeakTime K L V κ := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ := ⟨hK, hL, hV, hκ⟩
  rw [dgPeakTime_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_dgPeakTime hK hL hV hκ).exists.choose_spec.1

/-- Vanishing derivative `deriv (lipolysisSolQ K L V κ 0) (dgPeakTime K L V κ) = 0` at the peak
time. -/
theorem dgPeakTime_deriv_q_eq_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    deriv (lipolysisSolQ K L V κ 0) (dgPeakTime K L V κ) = 0 := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ := ⟨hK, hL, hV, hκ⟩
  rw [dgPeakTime_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_dgPeakTime hK hL hV hκ).exists.choose_spec.2

/-- Uniqueness characterization of `dgPeakTime`: any `t > 0` with
`deriv (lipolysisSolQ K L V κ 0) t = 0` equals `dgPeakTime K L V κ`. -/
theorem eq_dgPeakTime_of_deriv_q_eq_zero {K L V κ t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (ht : 0 < t) (hz : deriv (lipolysisSolQ K L V κ 0) t = 0) :
    t = dgPeakTime K L V κ := by
  have hex := existsUnique_dgPeakTime hK hL hV hκ
  exact hex.unique ⟨ht, hz⟩ ⟨dgPeakTime_pos hK hL hV hκ, dgPeakTime_deriv_q_eq_zero hK hL hV hκ⟩

/-- Gain-loss balance `V * dgLoss κ (q(t_m)) = m1 K (s(t_m))` at `t_m = dgPeakTime K L V κ`. -/
theorem dgPeakTime_dgLoss_eq {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    V * dgLoss κ (lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ)) =
      m1 K (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) := by
  obtain ⟨hsol, _, _, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hd := (hsol.toSQSubsystem.hasDerivAt_q (dgPeakTime_pos hK hL hV hκ)).deriv
  rw [dgPeakTime_deriv_q_eq_zero hK hL hV hκ] at hd
  have hsub : m1 K (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) -
      V * dgLoss κ (lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ)) = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left hL.ne'
  linarith

/-- Unconditional QSSA admissibility `0 < κ ∨ m1 K (s(t_m)) < V` at `t_m = dgPeakTime K L V κ`
(and hence on `[t_m, ∞)` by substrate decay). -/
theorem dgPeakTime_admissible {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    0 < κ ∨ m1 K (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) < V := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have htm := dgPeakTime_pos hK hL hV hκ
  have hs_nn : 0 ≤ lipolysisSolS K L V κ 0 (dgPeakTime K L V κ) :=
    (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le htm.le).le
  have hq_nn : 0 ≤ lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ) :=
    hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le htm.le
  have heq := dgPeakTime_dgLoss_eq hK hL hV hκ
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · right
    have hdg : dgLoss 0 (lipolysisSolQ K L V 0 0 (dgPeakTime K L V 0)) < 1 := by
      rw [dgLoss_def]; simpa using m2_lt_one hq_nn
    nlinarith [hs_nn]
  · exact Or.inl hκ_pos

/-- Exact QSSA crossing `q(t_m) = qssaRoot K V κ (s(t_m))` and `π(t_m) = 0` at
`t_m = dgPeakTime K L V κ`. -/
theorem dgPeakTime_q_eq_qssaRoot {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ) =
      qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) ∧
    qssaPerturb K V κ (lipolysisSolS K L V κ 0) (lipolysisSolQ K L V κ 0)
      (dgPeakTime K L V κ) = 0 := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have htm := dgPeakTime_pos hK hL hV hκ
  have hs_nn := (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le htm.le).le
  have hq_nn := hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le htm.le
  have heq := eq_qssaRoot_of_dgLoss_eq hK hV hκ hs_nn hq_nn (dgPeakTime_dgLoss_eq hK hL hV hκ)
  exact ⟨heq, by rw [qssaPerturb_def, heq, sub_self]⟩

/-- Strict positivity of the `q` velocity on `[0, dgPeakTime K L V κ)` and strict monotonicity of
`q` on `[0, dgPeakTime K L V κ]`. -/
theorem strictMonoOn_q_Icc_dgPeakTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s := lipolysisSolS K L V κ 0
    let q := lipolysisSolQ K L V κ 0
    let t_m := dgPeakTime K L V κ
    (∀ t ∈ Ico 0 t_m, 0 < L * (m1 K (s t) - V * dgLoss κ (q t))) ∧
    StrictMonoOn q (Icc 0 t_m) := by
  intro s q t_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hpos_on : ∀ t ∈ Ico 0 t_m, 0 < L * (m1 K (s t) - V * dgLoss κ (q t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp only [s, q]
      rw [hs0, hq0, dgLoss_zero, mul_zero, sub_zero]
      exact mul_pos hL (m1_pos hK zero_lt_one)
    · by_contra hle
      push Not at hle
      let qRhs : ℝ → ℝ := fun τ ↦ L * (m1 K (s τ) - V * dgLoss κ (q τ))
      have hcont : ContinuousOn qRhs (Icc 0 t) := by
        have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Icc 0 t) :=
          (hsq.continuousOn_s.mono Icc_subset_Ici_self).div
            (continuousOn_const.add (hsq.continuousOn_s.mono Icc_subset_Ici_self))
            fun τ hτ ↦ by linarith [hsq.s_pos hK hL hV hκ hs0 hq0.symm.le hτ.1]
        have hm2_c : ContinuousOn (fun τ ↦ m2 (q τ)) (Icc 0 t) :=
          (hsq.continuousOn_q.mono Icc_subset_Ici_self).div
            (continuousOn_const.add (hsq.continuousOn_q.mono Icc_subset_Ici_self))
            fun τ hτ ↦ by linarith [hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le hτ.1]
        have hq_sub : ContinuousOn q (Icc 0 t) := hsq.continuousOn_q.mono Icc_subset_Ici_self
        have hdg_c : ContinuousOn (fun τ ↦ dgLoss κ (q τ)) (Icc 0 t) :=
          (hm2_c.add (continuousOn_const.mul (hq_sub.pow 2))).congr
            fun τ _ ↦ (dgLoss_def κ (q τ)).symm
        exact continuousOn_const.mul (hm1_c.sub (continuousOn_const.mul hdg_c))
      have hR0 : 0 < qRhs 0 := by
        dsimp only [qRhs, s, q]
        rw [hs0, hq0, dgLoss_zero, mul_zero, sub_zero]
        exact mul_pos hL (m1_pos hK zero_lt_one)
      obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' ht_pos.le hcont ⟨hle, hR0.le⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 fun heq ↦ by
        rw [← heq] at hτ_eq; linarith
      have hdτ : deriv q τ = 0 := (hsq.hasDerivAt_q hτ_pos).deriv.trans hτ_eq
      have heq_tm := eq_dgPeakTime_of_deriv_q_eq_zero hK hL hV hκ hτ_pos hdτ
      linarith [hτ_mem.2, ht.2]
  refine ⟨hpos_on, strictMonoOn_of_deriv_pos (convex_Icc 0 t_m)
    (hsq.continuousOn_q.mono Icc_subset_Ici_self) fun t ht ↦ ?_⟩
  rw [interior_Icc] at ht
  rw [(hsq.hasDerivAt_q ht.1).deriv]
  exact hpos_on t ⟨ht.1.le, ht.2⟩

/-- Strict negativity of the `q` velocity on `(dgPeakTime K L V κ, ∞)` and strict decay of `q` on
`[dgPeakTime K L V κ, ∞)`. -/
theorem strictAntiOn_q_Ici_dgPeakTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s := lipolysisSolS K L V κ 0
    let q := lipolysisSolQ K L V κ 0
    let t_m := dgPeakTime K L V κ
    (∀ t ∈ Ioi t_m, L * (m1 K (s t) - V * dgLoss κ (q t)) < 0) ∧
    StrictAntiOn q (Ici t_m) := by
  intro s q t_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have htm_pos : 0 < t_m := dgPeakTime_pos hK hL hV hκ
  let qRhs : ℝ → ℝ := fun τ ↦ L * (m1 K (s τ) - V * dgLoss κ (q τ))
  have hR_tm : qRhs t_m = 0 := by
    have hd := (hsq.hasDerivAt_q htm_pos).deriv
    rw [dgPeakTime_deriv_q_eq_zero hK hL hV hκ] at hd
    exact hd.symm
  have hneg_on : ∀ t ∈ Ioi t_m, qRhs t < 0 := by
    intro t (ht : t_m < t)
    by_contra hge
    push Not at hge
    have hev := (qRhs_sign_around_zero_pureTG hK hL hV hκ htm_pos hR_tm).2
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let τ₁ := min (t_m + δ / 2) ((t_m + t) / 2)
    have hτ₁_gt : t_m < τ₁ := lt_min (by linarith) (by linarith)
    have hτ₁_lt : τ₁ < t := (min_le_right _ _).trans_lt (by linarith)
    have hR_τ₁ : qRhs τ₁ < 0 := hδ_spec (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ₁_gt)]
      linarith [min_le_left (t_m + δ / 2) ((t_m + t) / 2)]) hτ₁_gt
    have hcont : ContinuousOn qRhs (Icc τ₁ t) := by
      have hsub : Icc τ₁ t ⊆ Ici 0 := fun u hu ↦ (htm_pos.trans hτ₁_gt).le.trans hu.1
      have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Icc τ₁ t) :=
        (hsq.continuousOn_s.mono hsub).div
          (continuousOn_const.add (hsq.continuousOn_s.mono hsub))
          fun τ hτ ↦ by linarith [hsq.s_pos hK hL hV hκ hs0 hq0.symm.le (hsub hτ)]
      have hm2_c : ContinuousOn (fun τ ↦ m2 (q τ)) (Icc τ₁ t) :=
        (hsq.continuousOn_q.mono hsub).div
          (continuousOn_const.add (hsq.continuousOn_q.mono hsub))
          fun τ hτ ↦ by linarith [hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le (hsub hτ)]
      have hdg_c : ContinuousOn (fun τ ↦ dgLoss κ (q τ)) (Icc τ₁ t) :=
        (hm2_c.add (continuousOn_const.mul ((hsq.continuousOn_q.mono hsub).pow 2))).congr
          fun τ _ ↦ (dgLoss_def κ (q τ)).symm
      exact continuousOn_const.mul (hm1_c.sub (continuousOn_const.mul hdg_c))
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hτ₁_lt.le hcont ⟨hR_τ₁.le, hge⟩
    have hτ_gt_tm : t_m < τ := hτ₁_gt.trans_le hτ_mem.1
    have hdτ : deriv q τ = 0 := (hsq.hasDerivAt_q (htm_pos.trans hτ_gt_tm)).deriv.trans hτ_eq
    have heq_tm := eq_dgPeakTime_of_deriv_q_eq_zero hK hL hV hκ (htm_pos.trans hτ_gt_tm) hdτ
    linarith
  refine ⟨hneg_on, strictAntiOn_of_deriv_neg (convex_Ici t_m)
    (hsq.continuousOn_q.mono fun u (hu : t_m ≤ u) ↦ htm_pos.le.trans hu) fun t ht ↦ ?_⟩
  rw [interior_Ici] at ht
  rw [(hsq.hasDerivAt_q (htm_pos.trans ht)).deriv]
  exact hneg_on t ht

/-- `dgPeakTime K L V κ` is the unique strict global maximizer of `lipolysisSolQ K L V κ 0` on
`[0, ∞)`. -/
theorem isMaxOn_q_dgPeakTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    IsMaxOn (lipolysisSolQ K L V κ 0) (Ici 0) (dgPeakTime K L V κ) ∧
    ∀ t ∈ Ici (0 : ℝ), t ≠ dgPeakTime K L V κ →
      lipolysisSolQ K L V κ 0 t < lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ) := by
  have htm_pos := dgPeakTime_pos hK hL hV hκ
  have hmono := (strictMonoOn_q_Icc_dgPeakTime hK hL hV hκ).2
  have hanti := (strictAntiOn_q_Ici_dgPeakTime hK hL hV hκ).2
  have hstrict : ∀ t ∈ Ici (0 : ℝ), t ≠ dgPeakTime K L V κ →
      lipolysisSolQ K L V κ 0 t < lipolysisSolQ K L V κ 0 (dgPeakTime K L V κ) := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨ht, hlt.le⟩ ⟨htm_pos.le, le_rfl⟩ hlt
    · exact hanti (le_refl _) hgt.le hgt
  refine ⟨fun t ht ↦ ?_, hstrict⟩
  rcases eq_or_ne t (dgPeakTime K L V κ) with rfl | hne
  · exact le_rfl
  · exact (hstrict t ht hne).le

/-- Initial-layer substrate decay bounds on `[0, dgPeakTime K L V κ]`: throughout the initial layer
`[0, t_m]`, the negative substrate velocity `-s'(t) = m1 K (s t) - V * κ * q t ^ 2` satisfies
`m1 K (s t) / 2 ≤ m1 K (s t) / 2 + V * m2 (q t) / 2 ≤ -s'(t) ≤ m1 K (s t)`, with strict inequality
`m1 K (s t) / 2 < -s'(t)` on `[0, t_m)`. -/
theorem initial_layer_s_deriv_bounds {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s := lipolysisSolS K L V κ 0
    let q := lipolysisSolQ K L V κ 0
    let t_m := dgPeakTime K L V κ
    (∀ t ∈ Icc 0 t_m,
      m1 K (s t) / 2 ≤ m1 K (s t) / 2 + V * m2 (q t) / 2 ∧
      m1 K (s t) / 2 + V * m2 (q t) / 2 ≤ m1 K (s t) - V * κ * q t ^ 2 ∧
      m1 K (s t) - V * κ * q t ^ 2 ≤ m1 K (s t)) ∧
    (∀ t ∈ Ico 0 t_m, m1 K (s t) / 2 < m1 K (s t) - V * κ * q t ^ 2) := by
  intro s q t_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hpos_on := (strictMonoOn_q_Icc_dgPeakTime hK hL hV hκ).1
  have htm_eq := dgPeakTime_dgLoss_eq hK hL hV hκ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hq_nn : 0 ≤ q t := hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le ht.1
    have hm2_nn : 0 ≤ V * m2 (q t) / 2 :=
      div_nonneg (mul_nonneg hV.le (m2_nonneg hq_nn)) (by norm_num)
    have hdg_le : V * dgLoss κ (q t) ≤ m1 K (s t) := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact htm_eq.le
      · have hq' := hpos_on t ⟨ht.1, hlt⟩
        nlinarith
    rw [dgLoss_def] at hdg_le
    refine ⟨by linarith, by linarith, ?_⟩
    have hVK_nn : 0 ≤ V * κ * q t ^ 2 := by positivity
    linarith
  · have hq_nn : 0 ≤ q t := hsq.q_nonneg hK hL hV hκ (by linarith) hq0.symm.le ht.1
    have hm2_nn : 0 ≤ V * m2 (q t) / 2 :=
      div_nonneg (mul_nonneg hV.le (m2_nonneg hq_nn)) (by norm_num)
    have hq' := hpos_on t ht
    have hdg_lt : V * dgLoss κ (q t) < m1 K (s t) := by nlinarith
    rw [dgLoss_def] at hdg_lt
    linarith

/-! ## 5. Perturbation Evolution Equation and Linear Stability Eigenvalue -/

/-- Evolution differential equation within `[0, ∞)` for the QSSA perturbation `π(t)`. -/
theorem hasDerivWithinAt_qssaPerturb {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : 0 ≤ s 0) (hq0 : 0 ≤ q 0)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hadm : 0 < κ ∨ m1 K (s t) < V) :
    HasDerivWithinAt (qssaPerturb K V κ s q)
      (-L * V * qssaPerturb K V κ s q t *
          qpiBracket κ (qssaRoot K V κ (s t)) (qssaPerturb K V κ s q t) -
        (K / (K + s t) ^ 2) /
          (V * (1 / (1 + qssaRoot K V κ (s t)) ^ 2 + 4 * κ * qssaRoot K V κ (s t))) *
          (-m1 K (s t) + V * κ * q t ^ 2))
      (Ici 0) t := by
  have hs_maps : MapsTo s (Ici 0) (Ici 0) :=
    fun τ hτ ↦ (hsq.sq_nonneg hK hL hV hκ hs0 hq0 hτ).1
  obtain ⟨hst, hqt⟩ := hsq.sq_nonneg hK hL hV hκ hs0 hq0 ht
  have hq_d := hasDerivWithinAt_q_eq_qpi hK hV hκ hsq ht hst hqt hadm
  have hqT_d : HasDerivWithinAt (fun τ ↦ qssaRoot K V κ (s τ))
      ((K / (K + s t) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ (s t)) ^ 2 + 4 * κ * qssaRoot K V κ (s t))) *
        (-m1 K (s t) + V * κ * q t ^ 2))
      (Ici 0) t :=
    ((hasDerivWithinAt_qssaRoot hK hV hκ hst hadm).comp t (hsq t ht).1 hs_maps).congr_deriv
      (by ring)
  exact (hq_d.sub hqT_d).congr (fun τ _ ↦ (qssaPerturb_def K V κ s q τ).symm)
    (qssaPerturb_def K V κ s q t).symm

/-- Two-sided derivative of the QSSA perturbation `π(t)` at any interior time `0 < t`. -/
theorem hasDerivAt_qssaPerturb {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q)
    (hs0 : 0 ≤ s 0) (hq0 : 0 ≤ q 0)
    {t : ℝ} (ht : 0 < t) (hadm : 0 < κ ∨ m1 K (s t) < V) :
    HasDerivAt (qssaPerturb K V κ s q)
      (-L * V * qssaPerturb K V κ s q t *
          qpiBracket κ (qssaRoot K V κ (s t)) (qssaPerturb K V κ s q t) -
        (K / (K + s t) ^ 2) /
          (V * (1 / (1 + qssaRoot K V κ (s t)) ^ 2 + 4 * κ * qssaRoot K V κ (s t))) *
          (-m1 K (s t) + V * κ * q t ^ 2))
      t :=
  (hasDerivWithinAt_qssaPerturb hK hL hV hκ hsq hs0 hq0 ht.le hadm).hasDerivAt (Ici_mem_nhds ht)

/-- Linear stability eigenvalue `-L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde)` of the fast QSSA
relaxation operator around `w = 0` when substrate decay is negligible. -/
def qssaLinearEigenvalue (L V κ qTilde : ℝ) : ℝ :=
  -L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde)

/-- Defining equality for `qssaLinearEigenvalue`. -/
theorem qssaLinearEigenvalue_def (L V κ qTilde : ℝ) :
    qssaLinearEigenvalue L V κ qTilde = -L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde) := rfl

/-- Linearization of the fast relaxation term `-L * V * w * qpiBracket κ qTilde w` at `w = 0` yields
`qssaLinearEigenvalue L V κ qTilde`. -/
theorem hasDerivAt_qpi_linearization (L V κ : ℝ) {qTilde : ℝ} (hqT : 1 + qTilde ≠ 0) :
    HasDerivAt (fun w ↦ -L * V * w * qpiBracket κ qTilde w)
      (qssaLinearEigenvalue L V κ qTilde) 0 := by
  have hcont : ContinuousAt (fun w ↦ qpiBracket κ qTilde w) 0 := by
    rw [funext (qpiBracket_def κ qTilde)]
    refine (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add ?_
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (by simpa using mul_ne_zero hqT hqT)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev : (fun h : ℝ ↦ (-L * V) * qpiBracket κ qTilde h) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun h ↦ h⁻¹ • (-L * V * (0 + h) * qpiBracket κ qTilde (0 + h) -
        -L * V * 0 * qpiBracket κ qTilde 0) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp [hh]
  have h0 : Tendsto (fun h : ℝ ↦ (-L * V) * qpiBracket κ qTilde h) (𝓝[≠] (0 : ℝ))
      (𝓝 ((-L * V) * qpiBracket κ qTilde 0)) :=
    (continuousAt_const.mul hcont).tendsto.mono_left nhdsWithin_le_nhds
  rw [show (-L * V) * qpiBracket κ qTilde 0 = qssaLinearEigenvalue L V κ qTilde by
    rw [qpiBracket_zero, qssaLinearEigenvalue_def]] at h0
  exact h0.congr' hev

/-- Strict negativity `qssaLinearEigenvalue L V κ qTilde < 0` for `0 < L`, `0 < V`, `0 ≤ κ`, and
`0 ≤ qTilde`, establishing linear exponential stability of `w = 0` in the frozen-substrate limit. -/
theorem qssaLinearEigenvalue_neg {L V κ qTilde : ℝ}
    (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hqT : 0 ≤ qTilde) :
    qssaLinearEigenvalue L V κ qTilde < 0 := by
  rw [qssaLinearEigenvalue_def]
  have hd_pos : 0 < 1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hLV_neg : -L * V < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos hLV_neg hd_pos

end Papers.arxiv_2209_06667
end
