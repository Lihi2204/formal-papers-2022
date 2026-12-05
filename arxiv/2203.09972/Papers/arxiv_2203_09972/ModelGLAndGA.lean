module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoliang Li, "Cournot duopoly games with isoelastic demands and diseconomies of scale",
arXiv:2203.09972 (v1), https://arxiv.org/abs/2203.09972. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_09972.LocalStabilityFramework

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Stability Analysis for Cournot Duopoly Models GL and GA

This module formalizes the exact Jury/Schur local asymptotic stability conditions at the unique
positive Nash equilibrium for Model `GL` (gradiently adjusting firm 1 and LMA firm 2) and Model `GA`
(gradiently adjusting firm 1 and adaptive firm 2) under both quadratic costs $C_i(q_i) = c_i q_i^2$
and linear costs $C_i(q_i) = c_i q_i$, following Subsections 2.3 and 2.4 of Xiaoliang Li,
*Cournot duopoly games with isoelastic demands and diseconomies of scale* (`arXiv:2203.09972v1`),
under standard Lean axioms.

## Main declarations

- `R_GL1`, `R_GL2`, `R_GL3`: stability boundary polynomials for Model `GL`.
- `isLocallyStableAt_stepGL_iff`, `isLocallyStableAt_linStepGL_iff`: necessary and sufficient
  local stability conditions for quadratic-cost and linear-cost Model `GL`.
- `not_linGL_stable_subset_quadGL_stable_large_costs`: counterexample showing that even for
  $c_1 > 10^{100}$ and $c_2 > 10^{100}$, the linear-cost stability region of Model `GL` is not
  contained in the quadratic-cost stability region.
- `R_GA1`, `R_GA2`, `R_GA3`, `juryGAQuadPoly`: stability boundary polynomials for Model `GA`.
- `isLocallyStableAt_stepGA_iff_juryGAQuadPoly`, `isLocallyStableAt_stepGA_iff`,
  `isLocallyStableAt_linStepGA_iff`: necessary and sufficient local stability conditions for
  quadratic-cost and linear-cost Model `GA`.
- `erratum_linGA_counterexample`: genuine-carrier counterexample to the misprinted condition
  $R_{GA}^2 > 0 \wedge R_{GA}^2 < 0$ in `duopoly_G.tex`.

## Source correspondence

- `duopoly_G.tex` Subsection 2.3 (`\label{eq:semi-gl}`,
  `\label{fig:par-gl}`): Theorem 4 and Propositions 4–5 on Model `GL` Jury inequalities,
  quadratic-cost stability polynomial $R_{GL}^1$, linear-cost stability polynomials
  $R_{GL}^2, R_{GL}^3$, and non-inclusion for $c_1, c_2 > 10^{100}$.
- `duopoly_G.tex` Subsection 2.4 (`\label{eq:semi-gg}`): Theorems 5–6 on Model `GA` Jury
  inequalities, quadratic-cost resultant polynomial $R_{GA}^1$, and linear-cost stability
  polynomials $R_{GA}^2, R_{GA}^3$ (with Proposition 6 duplicating Proposition 7 from
  Subsection 2.5).

## Formalization notes

- In `duopoly_G.tex:489` (Theorem 5, Subsection 2.4, Model `GA`), the theorem sentence prints
  `Model GG` and $R_{GG}^1 < 0$ where the display formula immediately following defines $R_{GA}^1$.
  The polynomial condition $R_{GA}^1 < 0$ itself is mathematically exact
  (`isLocallyStableAt_stepGA_iff`).
- In `duopoly_G.tex:595-596` (Theorem 6, Subsection 2.4, linear-cost Model `GA`), the theorem
  prints "locally stable if $R_{GA}^2 > 0$ and $R_{GA}^2 < 0$", which is unsatisfiable as a
  stability-region characterization. `erratum_linGA_counterexample` refutes the printed condition as
  a stability-region characterization, while `isLocallyStableAt_linStepGA_iff` supplies the sharp
  equivalence $R_{GA}^2 < 0 \wedge R_{GA}^3 > 0$.
-/

public section

namespace Papers.arxiv_2203_09972

open scoped Matrix

noncomputable section

/-! ### Model GL Stability Polynomials and Theorems -/

/-- Stability boundary polynomial $R_{GL}^1(c_1, c_2, K)$ for quadratic-cost Model `GL`. -/
def R_GL1 (c₁ c₂ K : ℝ) : ℝ :=
  64 * c₁ ^ 7 * c₂ * K ^ 4 - 672 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 + 1796 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 -
    168 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 + 4 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 + 384 * c₁ ^ 6 * c₂ * K ^ 2 -
    400 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 - 2136 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 +
    96 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 + 8 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 - 256 * c₁ ^ 6 +
    544 * c₁ ^ 5 * c₂ - 353 * c₁ ^ 4 * c₂ ^ 2 + 100 * c₁ ^ 3 * c₂ ^ 3 -
    38 * c₁ ^ 2 * c₂ ^ 4 + 4 * c₁ * c₂ ^ 5 - c₂ ^ 6

theorem R_GL1_def (c₁ c₂ K : ℝ) :
    R_GL1 c₁ c₂ K =
      64 * c₁ ^ 7 * c₂ * K ^ 4 - 672 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 + 1796 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 -
        168 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 + 4 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 + 384 * c₁ ^ 6 * c₂ * K ^ 2 -
        400 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 - 2136 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 +
        96 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 + 8 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 - 256 * c₁ ^ 6 +
        544 * c₁ ^ 5 * c₂ - 353 * c₁ ^ 4 * c₂ ^ 2 + 100 * c₁ ^ 3 * c₂ ^ 3 -
        38 * c₁ ^ 2 * c₂ ^ 4 + 4 * c₁ * c₂ ^ 5 - c₂ ^ 6 := by
  unfold R_GL1; rfl

/-- First linear-cost stability boundary polynomial $R_{GL}^2(c_1, c_2, K)$ for Model `GL`. -/
def R_GL2 (c₁ c₂ K : ℝ) : ℝ :=
  3 * c₁ * K - c₂ * K + 2

theorem R_GL2_def (c₁ c₂ K : ℝ) :
    R_GL2 c₁ c₂ K = 3 * c₁ * K - c₂ * K + 2 := by
  unfold R_GL2; rfl

/-- Second linear-cost stability boundary polynomial $R_{GL}^3(c_1, c_2, K)$ for Model `GL`. -/
def R_GL3 (c₁ c₂ K : ℝ) : ℝ :=
  7 * c₁ * c₂ * K - c₂ ^ 2 * K - 8 * c₁ - 4 * c₂

theorem R_GL3_def (c₁ c₂ K : ℝ) :
    R_GL3 c₁ c₂ K = 7 * c₁ * c₂ * K - c₂ ^ 2 * K - 8 * c₁ - 4 * c₂ := by
  unfold R_GL3; rfl

private lemma rGL1_factorization (u v K : ℝ) :
    R_GL1 (u ^ 2) (v ^ 2) K =
      (2 * u ^ 3 * v * (2 * u ^ 2 + 5 * u * v + v ^ 2) ^ 2 * K ^ 2 -
        (u + v) ^ 2 * (4 * u ^ 2 + 3 * u * v + v ^ 2) ^ 2) *
      (2 * u ^ 3 * v * (2 * u ^ 2 - 5 * u * v + v ^ 2) ^ 2 * K ^ 2 +
        (u - v) ^ 2 * (4 * u ^ 2 - 3 * u * v + v ^ 2) ^ 2) := by
  unfold R_GL1
  ring

private lemma rGL1_cofactor_pos {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K) :
    0 < 2 * u ^ 3 * v * (2 * u ^ 2 - 5 * u * v + v ^ 2) ^ 2 * K ^ 2 +
      (u - v) ^ 2 * (4 * u ^ 2 - 3 * u * v + v ^ 2) ^ 2 := by
  have h1 : 0 ≤ 2 * u ^ 3 * v * (2 * u ^ 2 - 5 * u * v + v ^ 2) ^ 2 * K ^ 2 := by positivity
  have h2 : 0 ≤ (u - v) ^ 2 * (4 * u ^ 2 - 3 * u * v + v ^ 2) ^ 2 := by positivity
  by_cases huv : u = v
  · subst huv
    have hpos1 : 0 < 2 * u ^ 3 * u * (2 * u ^ 2 - 5 * u * u + u ^ 2) ^ 2 * K ^ 2 := by
      have hid : 2 * u ^ 2 - 5 * u * u + u ^ 2 = -2 * u ^ 2 := by ring
      rw [hid]
      positivity
    linarith
  · have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hquad_pos : 0 < 4 * u ^ 2 - 3 * u * v + v ^ 2 := by
      have hid : 4 * u ^ 2 - 3 * u * v + v ^ 2 =
          (2 * u - 3 / 4 * v) ^ 2 + 7 / 16 * v ^ 2 := by ring
      rw [hid]
      positivity
    have hpos2 : 0 < (u - v) ^ 2 * (4 * u ^ 2 - 3 * u * v + v ^ 2) ^ 2 := by positivity
    linarith

private lemma quadGL_det_implication_identity (u v K Q : ℝ) :
    (2 * u ^ 2 + 5 * u * v + v ^ 2) *
      (v * (u + v) * (3 * u + v) * Q + K * u * (2 * u ^ 2 + 3 * u * v - v ^ 2)) =
    8 * u * (u + v) ^ 4 * Q +
      (v ^ 2 - 2 * u ^ 2 - 3 * u * v) *
        ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q -
          K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) := by
  ring

/-- Jury local stability characterization (`\label{eq:semi-gl}`) for the quadratic-cost Model `GL`
Jacobian matrix at `quadEq c₁ c₂`: satisfied if and only if $R_{GL}^1(c_1, c_2, K) < 0$. -/
theorem isJuryStable2D_quadGL_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsJuryStable2D
      !![1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
          ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
            (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))),
        K * (Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
          ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
            (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))));
        Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
          ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂)),
        2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))] ↔
      R_GL1 c₁ c₂ K < 0 := by
  rw [isJuryStable2D_iff]
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))),
      K * (Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))));
      Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂)),
      2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))]
  have htr : J.trace =
      1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))) +
        2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂)) := by
    simp [J, Matrix.trace, Fin.sum_univ_two]
  have hdet : J.det =
      (1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))))) *
        (2 * c₁ / ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))) -
      (K * (Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))))) *
        (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
          ((Real.sqrt c₁ + Real.sqrt c₂) * (2 * Real.sqrt c₁ + Real.sqrt c₂))) := by
    simp [J, Matrix.det_fin_two]
  rw [htr, hdet]
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
  have hu : 0 < u := Real.sqrt_pos.mpr hc₁
  have hv : 0 < v := Real.sqrt_pos.mpr hc₂
  have hQ : 0 < Q := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hQsq : Q ^ 2 = 1 / (2 * u * v) := by
    dsimp [Q, u, v]
    rw [one_div_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul hc₁.le]
    ring
  have hc1 : c₁ = u ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = v ^ 2 := (Real.sq_sqrt hc₂.le).symm
  clear_value u v Q
  rw [hc1, hc2]
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have h2uv : 2 * u + v ≠ 0 := by positivity
  have hden_pos : 0 < (u + v) ^ 2 * (2 * u + v) * Q := by positivity
  have hJ1 : 1 + (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q)) +
      2 * u ^ 2 / ((u + v) * (2 * u + v))) +
      ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) *
        (2 * u ^ 2 / ((u + v) * (2 * u + v))) -
        K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
          (u * (u - v) / ((u + v) * (2 * u + v)))) =
      2 * ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q -
        K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) / ((u + v) ^ 2 * (2 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h2uv]
    ring
  have hJ2 : 1 - (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q)) +
      2 * u ^ 2 / ((u + v) * (2 * u + v))) +
      ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) *
        (2 * u ^ 2 / ((u + v) * (2 * u + v))) -
        K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
          (u * (u - v) / ((u + v) * (2 * u + v)))) =
      4 * K * u * v / ((u + v) * (2 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h2uv]
    ring
  have hJ3 : 1 - ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) *
      (2 * u ^ 2 / ((u + v) * (2 * u + v))) -
      K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
        (u * (u - v) / ((u + v) * (2 * u + v)))) =
      (v * (u + v) * (3 * u + v) * Q + K * u * (2 * u ^ 2 + 3 * u * v - v ^ 2)) /
        ((u + v) ^ 2 * (2 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h2uv]
    ring
  rw [hJ1, hJ2, hJ3]
  have hcond2 : 0 < 4 * K * u * v / ((u + v) * (2 * u + v) * Q) := by positivity
  have hcond1_iff :
      0 < 2 * ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q -
        K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) / ((u + v) ^ 2 * (2 * u + v) * Q) ↔
      K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2) <
        (u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q := by
    rw [div_pos_iff_of_pos_right hden_pos]
    constructor <;> intro h <;> linarith
  have hcond1_imp_cond3 :
      K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2) <
        (u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q →
      0 < (v * (u + v) * (3 * u + v) * Q + K * u * (2 * u ^ 2 + 3 * u * v - v ^ 2)) /
        ((u + v) ^ 2 * (2 * u + v) * Q) := by
    intro h1
    rw [div_pos_iff_of_pos_right hden_pos]
    by_cases hsign : 0 ≤ 2 * u ^ 2 + 3 * u * v - v ^ 2
    · have ha : 0 < v * (u + v) * (3 * u + v) * Q := by positivity
      have hb : 0 ≤ K * u * (2 * u ^ 2 + 3 * u * v - v ^ 2) := by positivity
      linarith
    · push Not at hsign
      have hdiff_pos : 0 < v ^ 2 - 2 * u ^ 2 - 3 * u * v := by linarith
      have hpos_wt : 0 < 2 * u ^ 2 + 5 * u * v + v ^ 2 := by positivity
      have hrhs : 0 < 8 * u * (u + v) ^ 4 * Q +
          (v ^ 2 - 2 * u ^ 2 - 3 * u * v) *
            ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q -
              K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) := by
        have ht1 : 0 < 8 * u * (u + v) ^ 4 * Q := by positivity
        have ht2 : 0 < (v ^ 2 - 2 * u ^ 2 - 3 * u * v) *
            ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q -
              K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) :=
          mul_pos hdiff_pos (by linarith)
        linarith
      rw [← quadGL_det_implication_identity u v K Q] at hrhs
      exact pos_of_mul_pos_right hrhs hpos_wt.le
  have hpoly_iff :
      K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2) <
        (u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q ↔
      R_GL1 (u ^ 2) (v ^ 2) K < 0 := by
    rw [rGL1_factorization]
    set F1 := 2 * u ^ 3 * v * (2 * u ^ 2 + 5 * u * v + v ^ 2) ^ 2 * K ^ 2 -
      (u + v) ^ 2 * (4 * u ^ 2 + 3 * u * v + v ^ 2) ^ 2
    set F2 := 2 * u ^ 3 * v * (2 * u ^ 2 - 5 * u * v + v ^ 2) ^ 2 * K ^ 2 +
      (u - v) ^ 2 * (4 * u ^ 2 - 3 * u * v + v ^ 2) ^ 2
    have hF2 : 0 < F2 := rGL1_cofactor_pos hu hv hK
    have hF1_rel :
        F1 = 2 * u * v * ((K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 -
          ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q) ^ 2) := by
      dsimp [F1]
      calc
        2 * u ^ 3 * v * (2 * u ^ 2 + 5 * u * v + v ^ 2) ^ 2 * K ^ 2 -
            (u + v) ^ 2 * (4 * u ^ 2 + 3 * u * v + v ^ 2) ^ 2
            = 2 * u * v * ((K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 -
                ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2)) ^ 2 * (1 / (2 * u * v))) := by
              field_simp [hu.ne', hv.ne']
        _ = 2 * u * v * ((K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 -
              ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q) ^ 2) := by
            rw [← hQsq]
            ring
    have hA_pos : 0 < K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2) := by positivity
    have hB_pos : 0 < (u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q := by positivity
    constructor
    · intro hlt
      have hsq : (K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 <
          ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hA_pos, abs_of_pos hB_pos]; exact hlt)
      have hF1_neg : F1 < 0 := by
        rw [hF1_rel]
        exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsq)
      exact mul_neg_of_neg_of_pos hF1_neg hF2
    · intro hprod
      have hF1_neg : F1 < 0 := neg_of_mul_neg_left hprod hF2.le
      rw [hF1_rel] at hF1_neg
      have hsub : (K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 -
          ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q) ^ 2 < 0 :=
        neg_of_mul_neg_right hF1_neg (by positivity)
      have hsq : (K * u * (2 * u ^ 2 + 5 * u * v + v ^ 2)) ^ 2 <
          ((u + v) * (4 * u ^ 2 + 3 * u * v + v ^ 2) * Q) ^ 2 := sub_neg.mp hsub
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos hA_pos, abs_of_pos hB_pos] at habs
  constructor
  · rintro ⟨h1, _, _⟩
    exact hpoly_iff.mp (hcond1_iff.mp h1)
  · intro hR
    have h1_raw := hpoly_iff.mpr hR
    exact ⟨hcond1_iff.mpr h1_raw, hcond2, hcond1_imp_cond3 h1_raw⟩

/-- Jury local stability characterization (`\label{eq:semi-gl}`) for the linear-cost Model `GL`
Jacobian matrix at `linEq c₁ c₂`: satisfied if and only if $R_{GL}^2(c_1, c_2, K) > 0$ and
$R_{GL}^3(c_1, c_2, K) < 0$. -/
theorem isJuryStable2D_linGL_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsJuryStable2D
      !![1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)), K * (c₂ * (c₂ - c₁) / (c₁ + c₂));
        (c₁ - c₂) / (2 * (c₁ + c₂)), c₁ / (c₁ + c₂)] ↔
      R_GL2 c₁ c₂ K > 0 ∧ R_GL3 c₁ c₂ K < 0 := by
  rw [isJuryStable2D_iff]
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)), K * (c₂ * (c₂ - c₁) / (c₁ + c₂));
      (c₁ - c₂) / (2 * (c₁ + c₂)), c₁ / (c₁ + c₂)]
  have htr : J.trace = 1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)) + c₁ / (c₁ + c₂) := by
    simp [J, Matrix.trace, Fin.sum_univ_two]
  have hdet : J.det =
      (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (c₁ / (c₁ + c₂)) -
        (K * (c₂ * (c₂ - c₁) / (c₁ + c₂))) * ((c₁ - c₂) / (2 * (c₁ + c₂))) := by
    simp [J, Matrix.det_fin_two]
  rw [htr, hdet]
  unfold R_GL2 R_GL3
  have hsum : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  have hden2 : 0 < 2 * (c₁ + c₂) := by positivity
  have hJ1 : 1 + (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)) + c₁ / (c₁ + c₂)) +
      ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (c₁ / (c₁ + c₂)) -
        K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * (c₁ + c₂)))) =
      -(7 * c₁ * c₂ * K - c₂ ^ 2 * K - 8 * c₁ - 4 * c₂) / (2 * (c₁ + c₂)) := by
    field_simp [hsum]
    ring
  have hJ2 : 1 - (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)) + c₁ / (c₁ + c₂)) +
      ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (c₁ / (c₁ + c₂)) -
        K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * (c₁ + c₂)))) =
      c₂ * K / 2 := by
    field_simp [hsum]
    ring
  have hJ3 : 1 - ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (c₁ / (c₁ + c₂)) -
      K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * (c₁ + c₂)))) =
      c₂ * (3 * c₁ * K - c₂ * K + 2) / (2 * (c₁ + c₂)) := by
    field_simp [hsum]
    ring
  rw [hJ1, hJ2, hJ3]
  have hcond2 : 0 < c₂ * K / 2 := by positivity
  constructor
  · rintro ⟨h1, _, h3⟩
    rw [div_pos_iff_of_pos_right hden2] at h1 h3
    have hR2 : 0 < 3 * c₁ * K - c₂ * K + 2 := pos_of_mul_pos_right h3 hc₂.le
    exact ⟨hR2, by linarith⟩
  · rintro ⟨hR2, hR3⟩
    refine ⟨?_, hcond2, ?_⟩
    · rw [div_pos_iff_of_pos_right hden2]
      linarith
    · rw [div_pos_iff_of_pos_right hden2]
      exact mul_pos hc₂ hR2

/-- For Model `GL`, even when $c_1 > 10^{100}$ and $c_2 > 10^{100}$, the linear-cost stability
region is not contained in the quadratic-cost stability region (`duopoly_G.tex:444-446`). -/
theorem not_linGL_juryStable_subset_quadGL_large_costs :
    ∃ c₁ c₂ K : ℝ, 10 ^ (100 : ℕ) < c₁ ∧ 10 ^ (100 : ℕ) < c₂ ∧ 0 < K ∧
      (R_GL2 c₁ c₂ K > 0 ∧ R_GL3 c₁ c₂ K < 0) ∧ ¬ (R_GL1 c₁ c₂ K < 0) := by
  refine ⟨10 ^ (350 : ℕ), 10 ^ (101 : ℕ), 1 / 10 ^ (101 : ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  · exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  · positivity
  · unfold R_GL2 R_GL3
    generalize ha_def : (10 : ℝ) ^ (101 : ℕ) = a
    generalize hb_def : (10 : ℝ) ^ (350 : ℕ) = b
    have ha : 0 < a := by rw [← ha_def]; positivity
    have hb : 0 < b := by rw [← hb_def]; positivity
    clear ha_def hb_def
    refine ⟨?_, ?_⟩
    · have hid : 3 * b * (1 / a) - a * (1 / a) + 2 = 3 * (b / a) + 1 := by
        field_simp [ha.ne']
        ring
      rw [hid]
      positivity
    · have hid : 7 * b * a * (1 / a) - a ^ 2 * (1 / a) - 8 * b - 4 * a = -(b + 5 * a) := by
        field_simp [ha.ne']
        ring
      rw [hid]
      have hpos_sum : 0 < b + 5 * a := by positivity
      linarith
  · push Not
    unfold R_GL1
    have ha1_raw : 1 < (10 : ℝ) ^ (101 : ℕ) := by
      have h0 : (10 : ℝ) ^ (0 : ℕ) < (10 : ℝ) ^ (101 : ℕ) :=
        pow_lt_pow_right₀ (by norm_num) (by norm_num)
      simpa using h0
    have hab_raw : 10000 * ((10 : ℝ) ^ (101 : ℕ)) ^ 3 < (10 : ℝ) ^ (350 : ℕ) := by
      have hp : (10 : ℝ) ^ (307 : ℕ) < (10 : ℝ) ^ (350 : ℕ) :=
        pow_lt_pow_right₀ (by norm_num) (by norm_num)
      have h307 : (307 : ℕ) = 4 + 3 * 101 := by norm_num
      have heq : (10 : ℝ) ^ (307 : ℕ) = 10000 * ((10 : ℝ) ^ (101 : ℕ)) ^ 3 := by
        rw [h307, pow_add, pow_mul]
        norm_num
      rwa [heq] at hp
    generalize ha_def : (10 : ℝ) ^ (101 : ℕ) = a at ha1_raw hab_raw ⊢
    generalize hb_def : (10 : ℝ) ^ (350 : ℕ) = b at hab_raw ⊢
    clear ha_def hb_def
    have ha : 0 < a := by linarith
    have ha3 : 0 < a ^ 3 := by positivity
    have hb : 0 < b := by linarith
    have hb6 : 0 < b ^ 6 := pow_pos hb 6
    have ha_lt_b : a < b := by
      have ha_le_a3 : a ≤ a ^ 3 := by
        simpa using pow_le_pow_right₀ ha1_raw.le (by norm_num : 1 ≤ 3)
      linarith
    have hb1 : 1 < b := lt_trans ha1_raw ha_lt_b
    have ha2_lt_b2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ ha_lt_b ha.le (by norm_num)
    have hb4 : b ^ 4 < b ^ 6 := pow_lt_pow_right₀ hb1 (by norm_num : 4 < 6)
    have hb5 : b ^ 5 < b ^ 6 := by nlinarith [pow_pos hb 5]
    have hlead : 10000 * b ^ 6 < 64 * b ^ 7 / a ^ 3 := by
      rw [lt_div_iff₀ ha3]
      have h1 : 10000 * b ^ 6 * a ^ 3 = (10000 * a ^ 3) * b ^ 6 := by ring
      have h2 : 64 * b ^ 7 = (64 * b) * b ^ 6 := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right (by linarith) hb6
    have hneg1 : 672 * b ^ 6 * a ^ 2 * (1 / a) ^ 4 < 672 * b ^ 6 := by
      have hid : 672 * b ^ 6 * a ^ 2 * (1 / a) ^ 4 = 672 * b ^ 6 / a ^ 2 := by
        field_simp [ha.ne']
      rw [hid, div_lt_iff₀ (sq_pos_of_pos ha)]
      have ha2 : 1 < a ^ 2 := by nlinarith
      nlinarith
    have hneg2 : 168 * b ^ 4 * a ^ 4 * (1 / a) ^ 4 < 168 * b ^ 6 := by
      have hid : 168 * b ^ 4 * a ^ 4 * (1 / a) ^ 4 = 168 * b ^ 4 := by
        field_simp [ha.ne']
      rw [hid]
      linarith
    have hneg3 : 400 * b ^ 5 * a ^ 2 * (1 / a) ^ 2 < 400 * b ^ 6 := by
      have hid : 400 * b ^ 5 * a ^ 2 * (1 / a) ^ 2 = 400 * b ^ 5 := by
        field_simp [ha.ne']
      rw [hid]
      linarith
    have hneg4 : 2136 * b ^ 4 * a ^ 3 * (1 / a) ^ 2 < 2136 * b ^ 6 := by
      have hid : 2136 * b ^ 4 * a ^ 3 * (1 / a) ^ 2 = 2136 * b ^ 4 * a := by
        field_simp [ha.ne']
      rw [hid]
      have h1 : b ^ 4 * a < b ^ 5 := mul_lt_mul_of_pos_left ha_lt_b (pow_pos hb 4)
      linarith
    have hneg5 : 353 * b ^ 4 * a ^ 2 < 353 * b ^ 6 := by
      have h1 : b ^ 4 * a ^ 2 < b ^ 4 * b ^ 2 := mul_lt_mul_of_pos_left ha2_lt_b2 (pow_pos hb 4)
      have h2 : b ^ 4 * b ^ 2 = b ^ 6 := by ring
      linarith
    have hneg6 : 38 * b ^ 2 * a ^ 4 < 38 * b ^ 6 := by
      have h1 : b ^ 2 * a ^ 4 < b ^ 6 := by nlinarith [sq_pos_of_pos hb, pow_pos ha 4]
      linarith
    have hneg7 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ ha_lt_b ha.le (by norm_num)
    have hlead0 : 10000 * b ^ 6 < 64 * b ^ 7 * a * (1 / a) ^ 4 := by
      have hid : 64 * b ^ 7 * a * (1 / a) ^ 4 = 64 * b ^ 7 / a ^ 3 := by
        field_simp [ha.ne']
      rwa [hid]
    have hpos_rem : 0 ≤ 1796 * b ^ 5 * a ^ 3 * (1 / a) ^ 4 + 4 * b ^ 3 * a ^ 5 * (1 / a) ^ 4 +
        384 * b ^ 6 * a * (1 / a) ^ 2 + 96 * b ^ 3 * a ^ 4 * (1 / a) ^ 2 +
        8 * b ^ 2 * a ^ 5 * (1 / a) ^ 2 + 544 * b ^ 5 * a + 100 * b ^ 3 * a ^ 3 +
        4 * b * a ^ 5 := by positivity
    linarith

/-- Quadratic-cost Model `GL` (`\label{eq:semi-gl}`) is locally asymptotically stable at the
unique positive Nash equilibrium `quadEq c₁ c₂` if and only if $R_{GL}^1(c_1, c_2, K) < 0$. -/
theorem isLocallyStableAt_stepGL_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStableAt (stepGL c₁ c₂ K) (quadEq c₁ c₂) ↔ R_GL1 c₁ c₂ K < 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_stepGL_at_quadEq hc₁ hc₂),
    quadGrad11_def, quadGrad12_def, quadLma21_def, quadLma22_def]
  exact isJuryStable2D_quadGL_iff hc₁ hc₂ hK

/-- Linear-cost Model `GL` (`\label{eq:semi-gl}`) is locally asymptotically stable at the unique
positive Nash equilibrium `linEq c₁ c₂` if and only if $R_{GL}^2(c_1, c_2, K) > 0$ and
$R_{GL}^3(c_1, c_2, K) < 0$. -/
theorem isLocallyStableAt_linStepGL_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStableAt (linStepGL c₁ c₂ K) (linEq c₁ c₂) ↔
      R_GL2 c₁ c₂ K > 0 ∧ R_GL3 c₁ c₂ K < 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_linStepGL_at_linEq hc₁ hc₂),
    linGrad11_def, linGrad12_def, linLma21_def, linLma22_def]
  exact isJuryStable2D_linGL_iff hc₁ hc₂ hK

/-- For Model `GL`, even when $c_1 > 10^{100}$ and $c_2 > 10^{100}$, the linear-cost stability
region is not contained in the quadratic-cost stability region (`duopoly_G.tex:444-446`). -/
theorem not_linGL_stable_subset_quadGL_stable_large_costs :
    ∃ c₁ c₂ K : ℝ, 10 ^ (100 : ℕ) < c₁ ∧ 10 ^ (100 : ℕ) < c₂ ∧ 0 < K ∧
      IsLocallyStableAt (linStepGL c₁ c₂ K) (linEq c₁ c₂) ∧
      ¬ IsLocallyStableAt (stepGL c₁ c₂ K) (quadEq c₁ c₂) := by
  rcases not_linGL_juryStable_subset_quadGL_large_costs with
    ⟨c₁, c₂, K, hc₁_big, hc₂_big, hK, hlin, hquad⟩
  have hc₁ : 0 < c₁ := lt_trans (by positivity) hc₁_big
  have hc₂ : 0 < c₂ := lt_trans (by positivity) hc₂_big
  refine ⟨c₁, c₂, K, hc₁_big, hc₂_big, hK, ?_, ?_⟩
  · rwa [isLocallyStableAt_linStepGL_iff hc₁ hc₂ hK]
  · rwa [isLocallyStableAt_stepGL_iff hc₁ hc₂ hK]

/-! ### Model GA Stability Polynomials and Theorems -/

/-- Degree-4-in-$K$ component of $R_{GA}^1(c_1, c_2, K, L)$. -/
def rGA1_K4 (c₁ c₂ K L : ℝ) : ℝ :=
  64 * c₁ ^ 7 * c₂ * K ^ 4 * L ^ 4 - 256 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 * L ^ 4 +
    384 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 * L ^ 4 - 256 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 * L ^ 4 +
    64 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 * L ^ 4 - 384 * c₁ ^ 7 * c₂ * K ^ 4 * L ^ 3 +
    2560 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 * L ^ 3 - 4352 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 * L ^ 3 +
    2560 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 * L ^ 3 - 384 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 * L ^ 3 +
    864 * c₁ ^ 7 * c₂ * K ^ 4 * L ^ 2 - 8576 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 * L ^ 2 +
    19520 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 * L ^ 2 - 8576 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 * L ^ 2 +
    864 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 * L ^ 2 - 864 * c₁ ^ 7 * c₂ * K ^ 4 * L +
    11904 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 * L - 38464 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 * L +
    11904 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 * L - 864 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 * L +
    324 * c₁ ^ 7 * c₂ * K ^ 4 - 5904 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 +
    27544 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 - 5904 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 +
    324 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4

/-- Degree-2-in-$K$ component of $R_{GA}^1(c_1, c_2, K, L)$. -/
def rGA1_K2 (c₁ c₂ K L : ℝ) : ℝ :=
  -96 * c₁ ^ 6 * c₂ * K ^ 2 * L ^ 4 + 384 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 * L ^ 4 -
    576 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 * L ^ 4 + 384 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 * L ^ 4 -
    96 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 * L ^ 4 + 96 * c₁ ^ 6 * c₂ * K ^ 2 * L ^ 3 -
    2944 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 * L ^ 3 + 6208 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 * L ^ 3 -
    3968 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 * L ^ 3 + 608 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 * L ^ 3 +
    1416 * c₁ ^ 6 * c₂ * K ^ 2 * L ^ 2 + 5728 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 * L ^ 2 -
    27344 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 * L ^ 2 + 13408 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 * L ^ 2 -
    1400 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 * L ^ 2 - 3744 * c₁ ^ 6 * c₂ * K ^ 2 * L +
    128 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 * L + 53312 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 * L -
    18304 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 * L + 1376 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 * L +
    2592 * c₁ ^ 6 * c₂ * K ^ 2 - 5760 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 -
    37696 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 + 8576 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 -
    480 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2

/-- Degree-0-in-$K$ component of $R_{GA}^1(c_1, c_2, K, L)$. -/
def rGA1_K0 (c₁ c₂ L : ℝ) : ℝ :=
  -81 * c₁ ^ 6 * L ^ 4 + 342 * c₁ ^ 5 * c₂ * L ^ 4 - 559 * c₁ ^ 4 * c₂ ^ 2 * L ^ 4 +
    436 * c₁ ^ 3 * c₂ ^ 3 * L ^ 4 - 159 * c₁ ^ 2 * c₂ ^ 4 * L ^ 4 + 22 * c₁ * c₂ ^ 5 * L ^ 4 -
    c₂ ^ 6 * L ^ 4 + 648 * c₁ ^ 6 * L ^ 3 - 2736 * c₁ ^ 5 * c₂ * L ^ 3 +
    4472 * c₁ ^ 4 * c₂ ^ 2 * L ^ 3 - 3488 * c₁ ^ 3 * c₂ ^ 3 * L ^ 3 +
    1272 * c₁ ^ 2 * c₂ ^ 4 * L ^ 3 - 176 * c₁ * c₂ ^ 5 * L ^ 3 + 8 * c₂ ^ 6 * L ^ 3 -
    1944 * c₁ ^ 6 * L ^ 2 + 8208 * c₁ ^ 5 * c₂ * L ^ 2 - 13416 * c₁ ^ 4 * c₂ ^ 2 * L ^ 2 +
    10464 * c₁ ^ 3 * c₂ ^ 3 * L ^ 2 - 3816 * c₁ ^ 2 * c₂ ^ 4 * L ^ 2 +
    528 * c₁ * c₂ ^ 5 * L ^ 2 - 24 * c₂ ^ 6 * L ^ 2 + 2592 * c₁ ^ 6 * L -
    10944 * c₁ ^ 5 * c₂ * L + 17888 * c₁ ^ 4 * c₂ ^ 2 * L - 13952 * c₁ ^ 3 * c₂ ^ 3 * L +
    5088 * c₁ ^ 2 * c₂ ^ 4 * L - 704 * c₁ * c₂ ^ 5 * L + 32 * c₂ ^ 6 * L - 1296 * c₁ ^ 6 +
    5472 * c₁ ^ 5 * c₂ - 8944 * c₁ ^ 4 * c₂ ^ 2 + 6976 * c₁ ^ 3 * c₂ ^ 3 -
    2544 * c₁ ^ 2 * c₂ ^ 4 + 352 * c₁ * c₂ ^ 5 - 16 * c₂ ^ 6

/-- Stability boundary polynomial $R_{GA}^1(c_1, c_2, K, L)$ for quadratic-cost Model `GA`
(`duopoly_G.tex:493-578`). -/
def R_GA1 (c₁ c₂ K L : ℝ) : ℝ :=
  rGA1_K4 c₁ c₂ K L + rGA1_K2 c₁ c₂ K L + rGA1_K0 c₁ c₂ L

theorem R_GA1_def (c₁ c₂ K L : ℝ) :
    R_GA1 c₁ c₂ K L = rGA1_K4 c₁ c₂ K L + rGA1_K2 c₁ c₂ K L + rGA1_K0 c₁ c₂ L := by
  unfold R_GA1; rfl

/-- First linear-cost stability boundary polynomial $R_{GA}^2(c_1, c_2, K, L)$ for Model `GA`. -/
def R_GA2 (c₁ c₂ K L : ℝ) : ℝ :=
  c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L - 4 * c₁ * c₂ * K - 2 * c₁ * L - 2 * c₂ * L

theorem R_GA2_def (c₁ c₂ K L : ℝ) :
    R_GA2 c₁ c₂ K L =
      c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L -
        4 * c₁ * c₂ * K - 2 * c₁ * L - 2 * c₂ * L := by
  unfold R_GA2; rfl

/-- Second linear-cost stability boundary polynomial $R_{GA}^3(c_1, c_2, K, L)$ for Model `GA`. -/
def R_GA3 (c₁ c₂ K L : ℝ) : ℝ :=
  c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L -
    8 * c₁ * c₂ * K - 4 * c₁ * L - 4 * c₂ * L + 8 * c₁ + 8 * c₂

theorem R_GA3_def (c₁ c₂ K L : ℝ) :
    R_GA3 c₁ c₂ K L =
      c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L -
        8 * c₁ * c₂ * K - 4 * c₁ * L - 4 * c₂ * L + 8 * c₁ + 8 * c₂ := by
  unfold R_GA3; rfl

/-- Reduced Jury polynomial for quadratic-cost Model `GA` in terms of $\sqrt{c_1}$ and
$\sqrt{c_2}$. -/
def juryGAQuadPoly (c₁ c₂ K L : ℝ) : ℝ :=
  2 * (Real.sqrt c₁) ^ 3 * Real.sqrt c₂ *
    ((2 - L) * (Real.sqrt c₁ + 3 * Real.sqrt c₂) * (3 * Real.sqrt c₁ + Real.sqrt c₂) -
      L * (Real.sqrt c₁ - Real.sqrt c₂) ^ 2) ^ 2 * K ^ 2 -
    4 * (2 - L) ^ 2 * (Real.sqrt c₁ + Real.sqrt c₂) ^ 4 * (3 * Real.sqrt c₁ + Real.sqrt c₂) ^ 2

theorem juryGAQuadPoly_def (c₁ c₂ K L : ℝ) :
    juryGAQuadPoly c₁ c₂ K L =
      2 * (Real.sqrt c₁) ^ 3 * Real.sqrt c₂ *
        ((2 - L) * (Real.sqrt c₁ + 3 * Real.sqrt c₂) * (3 * Real.sqrt c₁ + Real.sqrt c₂) -
          L * (Real.sqrt c₁ - Real.sqrt c₂) ^ 2) ^ 2 * K ^ 2 -
        4 * (2 - L) ^ 2 * (Real.sqrt c₁ + Real.sqrt c₂) ^ 4 *
          (3 * Real.sqrt c₁ + Real.sqrt c₂) ^ 2 := by
  unfold juryGAQuadPoly; rfl

private lemma rGA1_K4_eq (u v K L : ℝ) :
    16 * rGA1_K4 (u ^ 2) (v ^ 2) K L =
      4 * u ^ 6 * v ^ 2 *
        ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 *
        ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 4 := by
  unfold rGA1_K4
  ring

private lemma rGA1_K2_eq (u v K L : ℝ) :
    16 * rGA1_K2 (u ^ 2) (v ^ 2) K L =
      2 * u ^ 3 * v *
        (((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 *
          (4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) -
        ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 *
          (4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2)) * K ^ 2 := by
  unfold rGA1_K2
  ring

private lemma rGA1_K0_eq (u v L : ℝ) :
    16 * rGA1_K0 (u ^ 2) (v ^ 2) L =
      -(4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2) *
        (4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) := by
  unfold rGA1_K0
  ring

private lemma rGA1_factorization (u v K L : ℝ) :
    16 * R_GA1 (u ^ 2) (v ^ 2) K L =
      (2 * u ^ 3 * v *
        ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
        4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2) *
      (2 * u ^ 3 * v *
        ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 +
        4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) := by
  unfold R_GA1
  have h4 := rGA1_K4_eq u v K L
  have h2 := rGA1_K2_eq u v K L
  have h0 := rGA1_K0_eq u v L
  linarith [show (2 * u ^ 3 * v *
      ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
      4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2) *
    (2 * u ^ 3 * v *
      ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 +
      4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) =
    4 * u ^ 6 * v ^ 2 *
      ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 *
      ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 4 +
    2 * u ^ 3 * v *
      (((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 *
        (4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) -
      ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 *
        (4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2)) * K ^ 2 +
    -(4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2) *
      (4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) by ring]

private lemma rGA1_cofactor_pos {u v K L : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K)
    (hL0 : 0 < L) (hL1 : L < 1) :
    0 < 2 * u ^ 3 * v *
        ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 +
      4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2 := by
  have h1 : 0 ≤ 2 * u ^ 3 * v *
      ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 := by positivity
  have h2 : 0 ≤ 4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2 := by positivity
  by_cases huv : u = v
  · subst huv
    have hpos1 : 0 < 2 * u ^ 3 * u *
        ((2 - L) * (u - 3 * u) * (3 * u - u) - L * (u + u) ^ 2) ^ 2 * K ^ 2 := by
      have hid : (2 - L) * (u - 3 * u) * (3 * u - u) - L * (u + u) ^ 2 = -8 * u ^ 2 := by ring
      rw [hid]
      positivity
    linarith
  · by_cases h3uv : 3 * u = v
    · subst h3uv
      have hpos1 : 0 < 2 * u ^ 3 * (3 * u) *
          ((2 - L) * (u - 3 * (3 * u)) * (3 * u - 3 * u) - L * (u + 3 * u) ^ 2) ^ 2 * K ^ 2 := by
        have hid : (2 - L) * (u - 3 * (3 * u)) * (3 * u - 3 * u) - L * (u + 3 * u) ^ 2 =
            -16 * L * u ^ 2 := by ring
        rw [hid]
        positivity
      linarith
    · have hsub1 : u - v ≠ 0 := sub_ne_zero.mpr huv
      have hsub2 : 3 * u - v ≠ 0 := sub_ne_zero.mpr h3uv
      have h2L : 0 < 2 - L := by linarith
      have hpos2 : 0 < 4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2 := by positivity
      linarith

private lemma juryGA_cond3_identity (u v K L Q : ℝ) :
    ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) *
      (L * (u + v) ^ 2 * (3 * u + v) * Q +
        K * u * ((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) =
    (-((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) *
      (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q -
        K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) +
      4 * (((2 - L) * (u + v)) ^ 2 - (u - v) ^ 2) * (u + v) ^ 2 * (3 * u + v) * Q := by
  ring

/-- Quadratic-cost Model `GA` (`\label{eq:semi-gg}`) is locally asymptotically stable at
`quadEq c₁ c₂` if and only if `juryGAQuadPoly c₁ c₂ K L < 0`. -/
theorem isLocallyStableAt_stepGA_iff_juryGAQuadPoly {c₁ c₂ K L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK : 0 < K) (hL0 : 0 < L) (hL1 : L < 1) :
    IsLocallyStableAt (stepGA c₁ c₂ K L) (quadEq c₁ c₂) ↔ juryGAQuadPoly c₁ c₂ K L < 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_stepGA_at_quadEq hc₁ hc₂),
    isJuryStable2D_iff, quadGrad11_def, quadGrad12_def, quadRat21_def]
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))),
      K * (Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))));
      L * (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
        (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))),
      1 - L]
  have htr : J.trace =
      (1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))))) +
        (1 - L) := by
    simp [J, Matrix.trace, Fin.sum_univ_two]
  have hdet : J.det =
      (1 + K * (-Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) /
        ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))))) *
        (1 - L) -
        K * (Real.sqrt c₂ * (Real.sqrt c₂ - Real.sqrt c₁) /
          ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))) *
        (L * (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
          (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))) := by
    simp [J, Matrix.det_fin_two]
  rw [htr, hdet]
  unfold juryGAQuadPoly
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
  have hu : 0 < u := Real.sqrt_pos.mpr hc₁
  have hv : 0 < v := Real.sqrt_pos.mpr hc₂
  have hQ : 0 < Q := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hQsq : Q ^ 2 = 1 / (2 * u * v) := by
    dsimp [Q, u, v]
    rw [one_div_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul hc₁.le]
    ring
  clear_value u v Q
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have h3uv : 3 * u + v ≠ 0 := by positivity
  have hden1 : 0 < (u + v) ^ 2 * (3 * u + v) * Q := by positivity
  have hden2 : 0 < (3 * u + v) * Q := by positivity
  have h2L : 0 < 2 - L := by linarith
  have h1L : 0 < 1 - L := by linarith
  have hJ1 : 1 + (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q)) + (1 - L)) +
      ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) * (1 - L) -
        K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
          (L * (u * (u - v) / (v * (3 * u + v))))) =
      (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q -
        K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) /
        ((u + v) ^ 2 * (3 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]
    ring
  have hJ2 : 1 - (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q)) + (1 - L)) +
      ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) * (1 - L) -
        K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
          (L * (u * (u - v) / (v * (3 * u + v))))) =
      4 * K * L * u / ((3 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]
    ring
  have hJ3 : 1 - ((1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) * (1 - L) -
      K * (v * (v - u) / ((u + v) ^ 2 * Q)) *
        (L * (u * (u - v) / (v * (3 * u + v))))) =
      (L * (u + v) ^ 2 * (3 * u + v) * Q +
        K * u * ((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) /
        ((u + v) ^ 2 * (3 * u + v) * Q) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]
    ring
  rw [hJ1, hJ2, hJ3]
  have hcond2 : 0 < 4 * K * L * u / ((3 * u + v) * Q) := by positivity
  have hC1_pos : 0 < (2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2 := by
    have hid : (2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2 =
        (2 - 2 * L) * (u + 3 * v) * (3 * u + v) +
          L * (2 * u ^ 2 + 12 * u * v + 2 * v ^ 2) := by ring
    rw [hid]
    have h22L : 0 < 2 - 2 * L := by linarith
    positivity
  have hcond1_iff :
      0 < (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q -
        K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) /
        ((u + v) ^ 2 * (3 * u + v) * Q) ↔
      K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) <
        2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q := by
    rw [div_pos_iff_of_pos_right hden1]
    constructor <;> intro h <;> linarith
  have hcond1_imp_cond3 :
      K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) <
        2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q →
      0 < (L * (u + v) ^ 2 * (3 * u + v) * Q +
        K * u * ((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) /
        ((u + v) ^ 2 * (3 * u + v) * Q) := by
    intro h1
    rw [div_pos_iff_of_pos_right hden1]
    by_cases hsign : 0 ≤ (1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2
    · have ha : 0 < L * (u + v) ^ 2 * (3 * u + v) * Q := by positivity
      have hb : 0 ≤ K * u * ((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) := by
        positivity
      linarith
    · push Not at hsign
      have hD3 : 0 < -((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) := by linarith
      have hsq_gap : 0 < ((2 - L) * (u + v)) ^ 2 - (u - v) ^ 2 := by
        have hlt1 : u - v < (2 - L) * (u + v) := by nlinarith
        have hlt2 : -(u - v) < (2 - L) * (u + v) := by nlinarith
        nlinarith
      have hrhs :
          0 < (-((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) *
            (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q -
              K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) +
          4 * (((2 - L) * (u + v)) ^ 2 - (u - v) ^ 2) * (u + v) ^ 2 * (3 * u + v) * Q := by
        have ht1 :
            0 < (-((1 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) *
              (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q -
                K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) :=
          mul_pos hD3 (by linarith)
        have ht2 : 0 < 4 * (((2 - L) * (u + v)) ^ 2 - (u - v) ^ 2) *
            (u + v) ^ 2 * (3 * u + v) * Q := by positivity
        linarith
      rw [← juryGA_cond3_identity u v K L Q] at hrhs
      exact pos_of_mul_pos_right hrhs hC1_pos.le
  have hpoly_iff :
      K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) <
        2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q ↔
      2 * u ^ 3 * v * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
        4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 < 0 := by
    have hA_pos : 0 < K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) := by
      positivity
    have hB_pos : 0 < 2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q := by positivity
    have hrel :
        2 * u ^ 3 * v * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
          4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 =
        2 * u * v * ((K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) ^ 2 -
          (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q) ^ 2) := by
      calc
        2 * u ^ 3 * v * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
            4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2
            = 2 * u * v * ((K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) ^ 2 -
                (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v)) ^ 2 * (1 / (2 * u * v))) := by
              field_simp [hu.ne', hv.ne']
              ring
        _ = 2 * u * v * ((K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) ^ 2 -
              (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q) ^ 2) := by
            rw [← hQsq]
            ring
    constructor
    · intro hlt
      have hsq : (K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) ^ 2 <
          (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hA_pos, abs_of_pos hB_pos]; exact hlt)
      rw [hrel]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsq)
    · intro hneg
      rw [hrel] at hneg
      have hsub : (K * u * ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2)) ^ 2 -
          (2 * (2 - L) * (u + v) ^ 2 * (3 * u + v) * Q) ^ 2 < 0 :=
        neg_of_mul_neg_right hneg (by positivity)
      have habs := sq_lt_sq.mp (sub_neg.mp hsub)
      rwa [abs_of_pos hA_pos, abs_of_pos hB_pos] at habs
  constructor
  · rintro ⟨h1, _, _⟩
    exact hpoly_iff.mp (hcond1_iff.mp h1)
  · intro hP
    have h1_raw := hpoly_iff.mpr hP
    exact ⟨hcond1_iff.mpr h1_raw, hcond2, hcond1_imp_cond3 h1_raw⟩

/-- Quadratic-cost Model `GA` (`\label{eq:semi-gg}`) is locally asymptotically stable at
`quadEq c₁ c₂` if and only if $R_{GA}^1(c_1, c_2, K, L) < 0$. -/
theorem isLocallyStableAt_stepGA_iff {c₁ c₂ K L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK : 0 < K) (hL0 : 0 < L) (hL1 : L < 1) :
    IsLocallyStableAt (stepGA c₁ c₂ K L) (quadEq c₁ c₂) ↔ R_GA1 c₁ c₂ K L < 0 := by
  rw [isLocallyStableAt_stepGA_iff_juryGAQuadPoly hc₁ hc₂ hK hL0 hL1]
  unfold juryGAQuadPoly
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  have hu : 0 < u := Real.sqrt_pos.mpr hc₁
  have hv : 0 < v := Real.sqrt_pos.mpr hc₂
  have hc1 : c₁ = u ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = v ^ 2 := (Real.sq_sqrt hc₂.le).symm
  clear_value u v
  rw [hc1, hc2]
  have hfac := rGA1_factorization u v K L
  have hcof : 0 < 2 * u ^ 3 * v *
      ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 +
    4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2 :=
    rGA1_cofactor_pos hu hv hK hL0 hL1
  constructor
  · intro hlt
    have hmul : 16 * R_GA1 (u ^ 2) (v ^ 2) K L < 0 := by
      rw [hfac]
      exact mul_neg_of_neg_of_pos hlt hcof
    linarith
  · intro hR
    have hmul : (2 * u ^ 3 * v *
        ((2 - L) * (u + 3 * v) * (3 * u + v) - L * (u - v) ^ 2) ^ 2 * K ^ 2 -
        4 * (2 - L) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2) *
      (2 * u ^ 3 * v *
        ((2 - L) * (u - 3 * v) * (3 * u - v) - L * (u + v) ^ 2) ^ 2 * K ^ 2 +
        4 * (2 - L) ^ 2 * (u - v) ^ 4 * (3 * u - v) ^ 2) < 0 := by
      rw [← hfac]
      linarith
    exact neg_of_mul_neg_left hmul hcof.le

/-- Linear-cost Model `GA` (`\label{eq:semi-gg}`) is locally asymptotically stable at `linEq c₁ c₂`
if and only if $R_{GA}^2(c_1, c_2, K, L) < 0$ and $R_{GA}^3(c_1, c_2, K, L) > 0$. -/
theorem isLocallyStableAt_linStepGA_iff {c₁ c₂ K L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK : 0 < K) (hL0 : 0 < L) (hL1 : L < 1) :
    IsLocallyStableAt (linStepGA c₁ c₂ K L) (linEq c₁ c₂) ↔
      R_GA2 c₁ c₂ K L < 0 ∧ R_GA3 c₁ c₂ K L > 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_linStepGA_at_linEq hc₁ hc₂),
    isJuryStable2D_iff, linGrad11_def, linGrad12_def, linRat21_def]
  set J : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)), K * (c₂ * (c₂ - c₁) / (c₁ + c₂));
      L * ((c₁ - c₂) / (2 * c₂)), 1 - L]
  have htr : J.trace = (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) + (1 - L) := by
    simp [J, Matrix.trace, Fin.sum_univ_two]
  have hdet : J.det =
      (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (1 - L) -
        K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * (L * ((c₁ - c₂) / (2 * c₂))) := by
    simp [J, Matrix.det_fin_two]
  rw [htr, hdet]
  unfold R_GA2 R_GA3
  have hsum : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  have hden2 : 0 < 2 * (c₁ + c₂) := by positivity
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  have hJ1 : 1 + (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)) + (1 - L)) +
      ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (1 - L) -
        K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * (L * ((c₁ - c₂) / (2 * c₂)))) =
      (c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L -
        8 * c₁ * c₂ * K - 4 * c₁ * L - 4 * c₂ * L + 8 * c₁ + 8 * c₂) / (2 * (c₁ + c₂)) := by
    field_simp [hsum, hc₂.ne']
    ring
  have hJ2 : 1 - (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂)) + (1 - L)) +
      ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (1 - L) -
        K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * (L * ((c₁ - c₂) / (2 * c₂)))) =
      (K * L * (c₁ + c₂) / 2) * (L + (1 - L)) := by
    field_simp [hsum, hc₂.ne']
    ring
  have hJ3 : 1 - ((1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) * (1 - L) -
      K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * (L * ((c₁ - c₂) / (2 * c₂)))) =
      -(c₁ ^ 2 * K * L + 2 * c₁ * c₂ * K * L + c₂ ^ 2 * K * L -
        4 * c₁ * c₂ * K - 2 * c₁ * L - 2 * c₂ * L) / (2 * (c₁ + c₂)) := by
    field_simp [hsum, hc₂.ne']
    ring
  rw [hJ1, hJ2, hJ3]
  have hpart : 0 < L + (1 - L) := add_pos hL0 h1L
  have hcond2 : 0 < (K * L * (c₁ + c₂) / 2) * (L + (1 - L)) := by positivity
  constructor
  · rintro ⟨h1, _, h3⟩
    rw [div_pos_iff_of_pos_right hden2] at h1 h3
    exact ⟨by linarith, h1⟩
  · rintro ⟨hR2, hR3⟩
    refine ⟨?_, hcond2, ?_⟩
    · rw [div_pos_iff_of_pos_right hden2]
      exact hR3
    · rw [div_pos_iff_of_pos_right hden2]
      linarith

/-- Genuine-carrier counterexample to the misprinted condition $R_{GA}^2 > 0 \wedge R_{GA}^2 < 0$
in `duopoly_G.tex:596`: at $(c_1, c_2, K, L) = (1, 1, 1/10, 1/2)$, the linear-cost Model `GA`
equilibrium is locally asymptotically stable while $R_{GA}^2 > 0 \wedge R_{GA}^2 < 0$ is false. -/
theorem erratum_linGA_counterexample :
    ¬ (R_GA2 1 1 (1 / 10) (1 / 2) > 0 ∧ R_GA2 1 1 (1 / 10) (1 / 2) < 0) ∧
      IsLocallyStableAt (linStepGA 1 1 (1 / 10) (1 / 2)) (linEq 1 1) := by
  refine ⟨fun ⟨h1, h2⟩ => lt_irrefl _ (h1.trans h2), ?_⟩
  rw [isLocallyStableAt_linStepGA_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  unfold R_GA2 R_GA3
  constructor <;> norm_num

end

end Papers.arxiv_2203_09972
