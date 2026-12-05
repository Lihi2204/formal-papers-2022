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
# Local Stability and Formalization Analysis for Model GG

This module formalizes Subsection 2.5 of Xiaoliang Li, *Cournot duopoly games with isoelastic
demands and diseconomies of scale* (`arXiv:2203.09972v1`), analyzing local asymptotic stability of
the unique positive Nash equilibrium in Model `GG` (two gradiently adjusting firms) under both
quadratic costs $C_i(q_i) = c_i q_i^2$ and linear costs $C_i(q_i) = c_i q_i$.

## Main declarations

- `R_GG1`, `R_GG2`, `R_GG3`, `R_GG4`: boundary polynomials for Model `GG` under quadratic and
  linear costs (`duopoly_G.tex:670-680, 701-702`).
- `isLocallyStableAt_stepGG_iff`, `isLocallyStableAt_stepGG_of_R_GG`: sharp necessary and
  sufficient Jury characterization and the sufficient condition $R_{GG}^1 > 0 \wedge R_{GG}^2 < 0$
  for quadratic-cost Model `GG` (Theorem 7).
- `isLocallyStableAt_linStepGG_iff`, `erratum_linGG_counterexample`: sharp characterization
  $R_{GG}^3 < 0 \wedge R_{GG}^4 > 0$ for linear-cost Model `GG` (Theorem 8) and an explicit
  counterexample showing the paper's reversed inequalities $R_{GG}^3 > 0 \wedge R_{GG}^4 < 0$ do
  not imply local stability.
- `linGG_equalGain_ssubset_quadGG`, `erratum_prop2_6_equalGain_counterexample`: sharp equal-gain
  comparison when $c_1 c_2 > 4$ together with a small-cost counterexample ($c_1 = c_2 = 1$,
  $K_1 = K_2 = 3/2$) to the unrestricted claim of Proposition 7 (and duplicate Proposition 6).
- `not_linGG_stable_subset_quadGG_stable_large_costs`: failure of linear-to-quadratic stability
  inclusion for asymmetric large costs $c_1, c_2 > 10^{100}$ (Proposition 8).

## Source correspondence

- `duopoly_G.tex` Subsection 2.5 (`\label{eq:semi-gg}`,
  lines 627–729): Theorem 7, Theorem 8, Proposition 7, and Proposition 8 (with Proposition 6 at
  lines 606–608 duplicating Proposition 7).

## Formalization notes

- In `duopoly_G.tex:698` (Theorem 8), the linear-cost stability condition is printed as
  "locally stable if $R_{GG}^3 > 0$ and $R_{GG}^4 < 0$"; the true Jury equivalence is
  $R_{GG}^3 < 0 \wedge R_{GG}^4 > 0$ (`isLocallyStableAt_linStepGG_iff`), and the printed
  implication is disproved at $(c_1, c_2, K_1, K_2) = (10, 10, 1/6, 3)$ by
  `erratum_linGG_counterexample`.
- In `duopoly_G.tex:606-608, 707-709` (Propositions 6 and 7), the equal-gain inclusion for
  $K_1 = K_2$ holds strictly when $c_1 c_2 > 4$ (`linGG_equalGain_ssubset_quadGG`), but fails for
  small marginal costs, witnessed at $(c_1, c_2, K_1, K_2) = (1, 1, 3/2, 3/2)$ by
  `erratum_prop2_6_equalGain_counterexample`.
-/

public section

namespace Papers.arxiv_2203_09972

open scoped Matrix

noncomputable section

/-! ### Boundary Polynomials for Model GG -/

/-- First stability boundary polynomial $R_{GG}^1$ (`duopoly_G.tex:670-672`) for quadratic-cost
Model `GG`. -/
def R_GG1 (c₁ c₂ K₁ K₂ : ℝ) : ℝ :=
  -1024 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 4 * K₂ ^ 4 + 384 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 4 * K₂ ^ 2 +
    384 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 3 * K₂ ^ 3 + 384 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 3 * K₂ ^ 3 +
    384 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 4 + c₁ ^ 4 * K₁ ^ 4 - 18 * c₁ ^ 3 * c₂ * K₁ ^ 4 -
    32 * c₁ ^ 3 * c₂ * K₁ ^ 3 * K₂ - 18 * c₁ ^ 3 * c₂ * K₁ ^ 2 * K₂ ^ 2 +
    81 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 4 + 288 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 3 * K₂ +
    420 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 2 * K₂ ^ 2 + 288 * c₁ ^ 2 * c₂ ^ 2 * K₁ * K₂ ^ 3 +
    81 * c₁ ^ 2 * c₂ ^ 2 * K₂ ^ 4 - 18 * c₁ * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 2 -
    32 * c₁ * c₂ ^ 3 * K₁ * K₂ ^ 3 - 18 * c₁ * c₂ ^ 3 * K₂ ^ 4 + c₂ ^ 4 * K₂ ^ 4

theorem R_GG1_def (c₁ c₂ K₁ K₂ : ℝ) :
    R_GG1 c₁ c₂ K₁ K₂ =
      -1024 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 4 * K₂ ^ 4 + 384 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 4 * K₂ ^ 2 +
        384 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 3 * K₂ ^ 3 + 384 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 3 * K₂ ^ 3 +
        384 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 4 + c₁ ^ 4 * K₁ ^ 4 - 18 * c₁ ^ 3 * c₂ * K₁ ^ 4 -
        32 * c₁ ^ 3 * c₂ * K₁ ^ 3 * K₂ - 18 * c₁ ^ 3 * c₂ * K₁ ^ 2 * K₂ ^ 2 +
        81 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 4 + 288 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 3 * K₂ +
        420 * c₁ ^ 2 * c₂ ^ 2 * K₁ ^ 2 * K₂ ^ 2 + 288 * c₁ ^ 2 * c₂ ^ 2 * K₁ * K₂ ^ 3 +
        81 * c₁ ^ 2 * c₂ ^ 2 * K₂ ^ 4 - 18 * c₁ * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 2 -
        32 * c₁ * c₂ ^ 3 * K₁ * K₂ ^ 3 - 18 * c₁ * c₂ ^ 3 * K₂ ^ 4 + c₂ ^ 4 * K₂ ^ 4 := by
  unfold R_GG1; rfl

/-- Second stability boundary polynomial $R_{GG}^2$ (`duopoly_G.tex:676-680`) for quadratic-cost
Model `GG`. -/
def R_GG2 (c₁ c₂ K₁ K₂ : ℝ) : ℝ :=
  -64 * c₁ ^ 4 * c₂ ^ 4 * K₁ ^ 4 * K₂ ^ 4 + 96 * c₁ ^ 4 * c₂ ^ 3 * K₁ ^ 4 * K₂ ^ 2 -
    32 * c₁ ^ 4 * c₂ ^ 3 * K₁ ^ 3 * K₂ ^ 3 - 32 * c₁ ^ 3 * c₂ ^ 4 * K₁ ^ 3 * K₂ ^ 3 +
    96 * c₁ ^ 3 * c₂ ^ 4 * K₁ ^ 2 * K₂ ^ 4 + c₁ ^ 5 * c₂ * K₁ ^ 4 -
    18 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 4 + 32 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 3 * K₂ -
    18 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 2 * K₂ ^ 2 + 81 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 4 +
    96 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 3 * K₂ - 92 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 2 +
    96 * c₁ ^ 3 * c₂ ^ 3 * K₁ * K₂ ^ 3 + 81 * c₁ ^ 3 * c₂ ^ 3 * K₂ ^ 4 -
    18 * c₁ ^ 2 * c₂ ^ 4 * K₁ ^ 2 * K₂ ^ 2 + 32 * c₁ ^ 2 * c₂ ^ 4 * K₁ * K₂ ^ 3 -
    18 * c₁ ^ 2 * c₂ ^ 4 * K₂ ^ 4 + c₁ * c₂ ^ 5 * K₂ ^ 4 + 8 * c₁ ^ 4 * c₂ * K₁ ^ 2 -
    8 * c₁ ^ 4 * c₂ * K₁ * K₂ - 16 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 2 -
    120 * c₁ ^ 3 * c₂ ^ 2 * K₁ * K₂ - 120 * c₁ ^ 3 * c₂ ^ 2 * K₂ ^ 2 -
    120 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 2 - 120 * c₁ ^ 2 * c₂ ^ 3 * K₁ * K₂ -
    16 * c₁ ^ 2 * c₂ ^ 3 * K₂ ^ 2 - 8 * c₁ * c₂ ^ 4 * K₁ * K₂ + 8 * c₁ * c₂ ^ 4 * K₂ ^ 2 -
    4 * c₁ ^ 4 + 16 * c₁ ^ 3 * c₂ - 24 * c₁ ^ 2 * c₂ ^ 2 + 16 * c₁ * c₂ ^ 3 - 4 * c₂ ^ 4

theorem R_GG2_def (c₁ c₂ K₁ K₂ : ℝ) :
    R_GG2 c₁ c₂ K₁ K₂ =
      -64 * c₁ ^ 4 * c₂ ^ 4 * K₁ ^ 4 * K₂ ^ 4 + 96 * c₁ ^ 4 * c₂ ^ 3 * K₁ ^ 4 * K₂ ^ 2 -
        32 * c₁ ^ 4 * c₂ ^ 3 * K₁ ^ 3 * K₂ ^ 3 - 32 * c₁ ^ 3 * c₂ ^ 4 * K₁ ^ 3 * K₂ ^ 3 +
        96 * c₁ ^ 3 * c₂ ^ 4 * K₁ ^ 2 * K₂ ^ 4 + c₁ ^ 5 * c₂ * K₁ ^ 4 -
        18 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 4 + 32 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 3 * K₂ -
        18 * c₁ ^ 4 * c₂ ^ 2 * K₁ ^ 2 * K₂ ^ 2 + 81 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 4 +
        96 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 3 * K₂ - 92 * c₁ ^ 3 * c₂ ^ 3 * K₁ ^ 2 * K₂ ^ 2 +
        96 * c₁ ^ 3 * c₂ ^ 3 * K₁ * K₂ ^ 3 + 81 * c₁ ^ 3 * c₂ ^ 3 * K₂ ^ 4 -
        18 * c₁ ^ 2 * c₂ ^ 4 * K₁ ^ 2 * K₂ ^ 2 + 32 * c₁ ^ 2 * c₂ ^ 4 * K₁ * K₂ ^ 3 -
        18 * c₁ ^ 2 * c₂ ^ 4 * K₂ ^ 4 + c₁ * c₂ ^ 5 * K₂ ^ 4 + 8 * c₁ ^ 4 * c₂ * K₁ ^ 2 -
        8 * c₁ ^ 4 * c₂ * K₁ * K₂ - 16 * c₁ ^ 3 * c₂ ^ 2 * K₁ ^ 2 -
        120 * c₁ ^ 3 * c₂ ^ 2 * K₁ * K₂ - 120 * c₁ ^ 3 * c₂ ^ 2 * K₂ ^ 2 -
        120 * c₁ ^ 2 * c₂ ^ 3 * K₁ ^ 2 - 120 * c₁ ^ 2 * c₂ ^ 3 * K₁ * K₂ -
        16 * c₁ ^ 2 * c₂ ^ 3 * K₂ ^ 2 - 8 * c₁ * c₂ ^ 4 * K₁ * K₂ + 8 * c₁ * c₂ ^ 4 * K₂ ^ 2 -
        4 * c₁ ^ 4 + 16 * c₁ ^ 3 * c₂ - 24 * c₁ ^ 2 * c₂ ^ 2 + 16 * c₁ * c₂ ^ 3 - 4 * c₂ ^ 4 := by
  unfold R_GG2; rfl

/-- First stability boundary polynomial $R_{GG}^3$ (`duopoly_G.tex:701`) for linear-cost
Model `GG`. -/
def R_GG3 (c₁ c₂ K₁ K₂ : ℝ) : ℝ :=
  c₁ * K₁ * K₂ + c₂ * K₁ * K₂ - 2 * K₁ - 2 * K₂

theorem R_GG3_def (c₁ c₂ K₁ K₂ : ℝ) :
    R_GG3 c₁ c₂ K₁ K₂ = c₁ * K₁ * K₂ + c₂ * K₁ * K₂ - 2 * K₁ - 2 * K₂ := by
  unfold R_GG3; rfl

/-- Second stability boundary polynomial $R_{GG}^4$ (`duopoly_G.tex:702`) for linear-cost
Model `GG`. -/
def R_GG4 (c₁ c₂ K₁ K₂ : ℝ) : ℝ :=
  c₁ ^ 2 * c₂ * K₁ * K₂ + c₁ * c₂ ^ 2 * K₁ * K₂ - 4 * c₁ * c₂ * K₁ - 4 * c₁ * c₂ * K₂ +
    4 * c₁ + 4 * c₂

theorem R_GG4_def (c₁ c₂ K₁ K₂ : ℝ) :
    R_GG4 c₁ c₂ K₁ K₂ =
      c₁ ^ 2 * c₂ * K₁ * K₂ + c₁ * c₂ ^ 2 * K₁ * K₂ - 4 * c₁ * c₂ * K₁ - 4 * c₁ * c₂ * K₂ +
        4 * c₁ + 4 * c₂ := by
  unfold R_GG4; rfl

/-! ### Algebraic Identities and Factorization Helpers -/

private lemma R_GG1_factor (u v K₁ K₂ : ℝ) :
    u ^ 2 * v ^ 2 * R_GG1 (u ^ 2) (v ^ 2) K₁ K₂ =
      -(32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 -
          u * v * (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) ^ 2) *
        (32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 +
          u * v * (K₁ * u * (u - 3 * v) + K₂ * v * (v - 3 * u)) ^ 2) := by
  rw [R_GG1_def]
  ring

private lemma R_GG2_factor (u v K₁ K₂ : ℝ) :
    4 * R_GG2 (u ^ 2) (v ^ 2) K₁ K₂ =
      -(4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 -
          2 * u * v * (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) ^ 2) *
        (4 * ((u - v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 +
          2 * u * v * (K₁ * u * (u - 3 * v) + K₂ * v * (v - 3 * u)) ^ 2) := by
  rw [R_GG2_def]
  ring

private lemma quadJury_algebra {u v Q K₁ K₂ : ℝ} (hu : 0 < u) (hv : 0 < v) (hQ : 0 < Q)
    (hQsq : Q ^ 2 = 1 / (2 * u * v)) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 + K₁ * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q)),
         K₁ * (v * (v - u) / ((u + v) ^ 2 * Q));
         K₂ * (u * (u - v) / ((u + v) ^ 2 * Q)),
         1 + K₂ * (-v * (3 * u + v) / ((u + v) ^ 2 * Q))]
    IsJuryStable2D J ↔
      32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 -
          u * v * (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) ^ 2 < 0 ∧
        0 < 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 -
          2 * u * v * (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) ^ 2 := by
  intro J
  rw [isJuryStable2D_iff]
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have hden : (u + v) ^ 2 * Q ≠ 0 := by positivity
  have htr : J.trace =
      2 - (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) / ((u + v) ^ 2 * Q) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    dsimp [J]
    field_simp [hden]
    ring
  have hdet : J.det =
      1 - (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) / ((u + v) ^ 2 * Q) +
        8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2 := by
    rw [Matrix.det_fin_two]
    dsimp [J]
    have h1 : (1 + K₁ * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) *
        (1 + K₂ * (-v * (3 * u + v) / ((u + v) ^ 2 * Q))) -
        K₁ * (v * (v - u) / ((u + v) ^ 2 * Q)) * (K₂ * (u * (u - v) / ((u + v) ^ 2 * Q))) =
        1 - (K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)) / ((u + v) ^ 2 * Q) +
          4 * u * v * K₁ * K₂ / ((u + v) ^ 2 * Q ^ 2) := by
      field_simp [hden]
      ring
    rw [h1, hQsq]
    field_simp [hu.ne', hv.ne', huv]
    ring
  rw [htr, hdet]
  set S : ℝ := K₁ * u * (u + 3 * v) + K₂ * v * (3 * u + v)
  have hS : 0 < S := by
    dsimp [S]
    positivity
  have hmid : 0 < 1 - (2 - S / ((u + v) ^ 2 * Q)) +
      (1 - S / ((u + v) ^ 2 * Q) + 8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2) := by
    have heq : 1 - (2 - S / ((u + v) ^ 2 * Q)) +
        (1 - S / ((u + v) ^ 2 * Q) + 8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2) =
        8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2 := by ring
    rw [heq]
    positivity
  have hcond3 : (0 < 1 - (1 - S / ((u + v) ^ 2 * Q) +
      8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2)) ↔
      32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 - u * v * S ^ 2 < 0 := by
    have heq : 1 - (1 - S / ((u + v) ^ 2 * Q) + 8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2) =
        (S - 8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) / ((u + v) ^ 2 * Q) := by
      field_simp [hden]
      ring
    rw [heq, div_pos_iff_of_pos_right (by positivity), sub_pos]
    have hR_pos : 0 < 8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q := by positivity
    constructor
    · intro hlt
      have hsq : (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2 < S ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hR_pos, abs_of_pos hS]; exact hlt)
      have hsq_eq : (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2 =
          32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2 := by
        calc
          (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2
              = 64 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 * Q ^ 2 := by ring
          _ = 64 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 * (1 / (2 * u * v)) := by rw [hQsq]
          _ = 32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2 := by field_simp [hu.ne', hv.ne']; ring
      rw [hsq_eq] at hsq
      have hmul : u * v * (32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2) < u * v * S ^ 2 :=
        mul_lt_mul_of_pos_left hsq (by positivity)
      linarith [show u * v * (32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2) =
        32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 by ring]
    · intro hlt
      have hmul : u * v * (32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2) < u * v * S ^ 2 := by
        linarith [show u * v * (32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2) =
          32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 by ring]
      have hsq : (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2 < S ^ 2 := by
        have h1 := lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ u * v)
        have hsq_eq : (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2 =
            32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2 := by
          calc
            (8 * u ^ 2 * v ^ 2 * K₁ * K₂ * Q) ^ 2
                = 64 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 * Q ^ 2 := by ring
            _ = 64 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 * (1 / (2 * u * v)) := by rw [hQsq]
            _ = 32 * u ^ 3 * v ^ 3 * K₁ ^ 2 * K₂ ^ 2 := by field_simp [hu.ne', hv.ne']; ring
        rwa [hsq_eq]
      have habs := sq_lt_sq.mp hsq
      rw [abs_of_pos hR_pos, abs_of_pos hS] at habs
      exact habs
  have hcond1 : (0 < 1 + (2 - S / ((u + v) ^ 2 * Q)) +
      (1 - S / ((u + v) ^ 2 * Q) + 8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2)) ↔
      0 < 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 - 2 * u * v * S ^ 2 := by
    have heq : 1 + (2 - S / ((u + v) ^ 2 * Q)) +
        (1 - S / ((u + v) ^ 2 * Q) + 8 * u ^ 2 * v ^ 2 * K₁ * K₂ / (u + v) ^ 2) =
        2 * (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q - S) / ((u + v) ^ 2 * Q) := by
      field_simp [hden]
      ring
    rw [heq, div_pos_iff_of_pos_right (by positivity)]
    have hL_pos : 0 < 2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q := by positivity
    constructor
    · intro hpos
      have hlt : S < 2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q := by linarith
      have hsq : S ^ 2 < (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hS, abs_of_pos hL_pos]; exact hlt)
      have hsq_eq : (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2 =
          4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * (1 / (2 * u * v)) := by
        calc
          (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2
              = 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * Q ^ 2 := by ring
          _ = 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * (1 / (2 * u * v)) := by
              rw [hQsq]
      rw [hsq_eq] at hsq
      have hmul : 2 * u * v * S ^ 2 <
          2 * u * v * (4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 *
            (1 / (2 * u * v))) :=
        mul_lt_mul_of_pos_left hsq (by positivity)
      have hrhs : 2 * u * v * (4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 *
          (1 / (2 * u * v))) =
          4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 := by
        field_simp [hu.ne', hv.ne']
      linarith
    · intro hpos
      have hmul : 2 * u * v * S ^ 2 <
          2 * u * v * (4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 *
            (1 / (2 * u * v))) := by
        have hrhs : 2 * u * v * (4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 *
            (1 / (2 * u * v))) =
            4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 := by
          field_simp [hu.ne', hv.ne']
        linarith
      have hsq : S ^ 2 < (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2 := by
        have h1 := lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ 2 * u * v)
        have hsq_eq : (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2 =
            4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * (1 / (2 * u * v)) := by
          calc
            (2 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) * Q) ^ 2
                = 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * Q ^ 2 := by ring
            _ = 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 * (1 / (2 * u * v)) := by
                rw [hQsq]
        rwa [hsq_eq]
      have habs := sq_lt_sq.mp hsq
      rw [abs_of_pos hS, abs_of_pos hL_pos] at habs
      linarith
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨hcond3.mp h3, hcond1.mp h1⟩,
    fun ⟨h3, h1⟩ => ⟨hcond1.mpr h1, hmid, hcond3.mpr h3⟩⟩

private lemma linJury_algebra {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 + K₁ * (-2 * c₁ * c₂ / (c₁ + c₂)), K₁ * (c₂ * (c₂ - c₁) / (c₁ + c₂));
         K₂ * (c₁ * (c₁ - c₂) / (c₁ + c₂)), 1 + K₂ * (-2 * c₁ * c₂ / (c₁ + c₂))]
    IsJuryStable2D J ↔ R_GG3 c₁ c₂ K₁ K₂ < 0 ∧ 0 < R_GG4 c₁ c₂ K₁ K₂ := by
  intro J
  rw [isJuryStable2D_iff, R_GG3_def, R_GG4_def]
  have hsum : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  have htr : J.trace = 2 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    dsimp [J]
    field_simp [hsum]
    ring
  have hdet : J.det =
      1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂ := by
    rw [Matrix.det_fin_two]
    dsimp [J]
    field_simp [hsum]
    ring
  rw [htr, hdet]
  have hmid : 0 < 1 - (2 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂)) +
      (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂) := by
    have heq : 1 - (2 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂)) +
        (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂) =
        c₁ * c₂ * K₁ * K₂ := by ring
    rw [heq]
    positivity
  have hcond3 : (0 < 1 - (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂)) ↔
      c₁ * K₁ * K₂ + c₂ * K₁ * K₂ - 2 * K₁ - 2 * K₂ < 0 := by
    have heq : 1 - (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂) =
        c₁ * c₂ * (-(c₁ * K₁ * K₂ + c₂ * K₁ * K₂ - 2 * K₁ - 2 * K₂)) / (c₁ + c₂) := by
      field_simp [hsum]
      ring
    rw [heq, div_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (by positivity)]
    constructor <;> intro h <;> linarith
  have hcond1 : (0 < 1 + (2 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂)) +
      (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂)) ↔
      0 < c₁ ^ 2 * c₂ * K₁ * K₂ + c₁ * c₂ ^ 2 * K₁ * K₂ - 4 * c₁ * c₂ * K₁ -
        4 * c₁ * c₂ * K₂ + 4 * c₁ + 4 * c₂ := by
    have heq : 1 + (2 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂)) +
        (1 - 2 * c₁ * c₂ * (K₁ + K₂) / (c₁ + c₂) + c₁ * c₂ * K₁ * K₂) =
        (c₁ ^ 2 * c₂ * K₁ * K₂ + c₁ * c₂ ^ 2 * K₁ * K₂ - 4 * c₁ * c₂ * K₁ -
          4 * c₁ * c₂ * K₂ + 4 * c₁ + 4 * c₂) / (c₁ + c₂) := by
      field_simp [hsum]
      ring
    rw [heq, div_pos_iff_of_pos_right (by positivity)]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨hcond3.mp h3, hcond1.mp h1⟩,
    fun ⟨h3, h1⟩ => ⟨hcond1.mpr h1, hmid, hcond3.mpr h3⟩⟩

/-! ### Theorem 7: Quadratic-Cost Model GG Local Stability -/

/-- Exact necessary and sufficient Jury characterization of local asymptotic stability for
quadratic-cost Model `GG` at `quadEq c₁ c₂`, expressed in terms of $u = \sqrt{c_1}$ and
$v = \sqrt{c_2}$. -/
theorem isLocallyStableAt_stepGG_iff {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsLocallyStableAt (stepGG c₁ c₂ K₁ K₂) (quadEq c₁ c₂) ↔
      32 * Real.sqrt c₁ ^ 4 * Real.sqrt c₂ ^ 4 * K₁ ^ 2 * K₂ ^ 2 -
          Real.sqrt c₁ * Real.sqrt c₂ *
            (K₁ * Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) +
              K₂ * Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)) ^ 2 < 0 ∧
        0 < 4 * ((Real.sqrt c₁ + Real.sqrt c₂) ^ 2 +
            2 * Real.sqrt c₁ ^ 2 * Real.sqrt c₂ ^ 2 * K₁ * K₂) ^ 2 -
          2 * Real.sqrt c₁ * Real.sqrt c₂ *
            (K₁ * Real.sqrt c₁ * (Real.sqrt c₁ + 3 * Real.sqrt c₂) +
              K₂ * Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)) ^ 2 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_stepGG_at_quadEq hc₁ hc₂),
    quadGrad11_def, quadGrad12_def, quadGrad21_def, quadGrad22_def]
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
  exact quadJury_algebra hu hv hQ hQsq hK₁ hK₂

/-- Theorem 7 (`duopoly_G.tex:666-687`): for quadratic-cost Model `GG` with
$c_1, c_2, K_1, K_2 > 0$, the unique positive equilibrium `quadEq c₁ c₂` is locally asymptotically
stable whenever $R_{GG}^1 > 0$ and $R_{GG}^2 < 0$. -/
theorem isLocallyStableAt_stepGG_of_R_GG {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hR1 : 0 < R_GG1 c₁ c₂ K₁ K₂)
    (hR2 : R_GG2 c₁ c₂ K₁ K₂ < 0) :
    IsLocallyStableAt (stepGG c₁ c₂ K₁ K₂) (quadEq c₁ c₂) := by
  rw [isLocallyStableAt_stepGG_iff hc₁ hc₂ hK₁ hK₂]
  have hc1 : c₁ = Real.sqrt c₁ ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = Real.sqrt c₂ ^ 2 := (Real.sq_sqrt hc₂.le).symm
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  have hu : 0 < u := Real.sqrt_pos.mpr hc₁
  have hv : 0 < v := Real.sqrt_pos.mpr hc₂
  have hR1_scaled : 0 < u ^ 2 * v ^ 2 * R_GG1 (u ^ 2) (v ^ 2) K₁ K₂ := by
    rw [← hc1, ← hc2]
    exact mul_pos (by positivity) hR1
  have hR2_scaled : 4 * R_GG2 (u ^ 2) (v ^ 2) K₁ K₂ < 0 := by
    rw [← hc1, ← hc2]
    linarith
  rw [R_GG1_factor] at hR1_scaled
  rw [R_GG2_factor] at hR2_scaled
  clear_value u v
  have hB1 : 0 < 32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 +
      u * v * (K₁ * u * (u - 3 * v) + K₂ * v * (v - 3 * u)) ^ 2 := by
    have h1 : 0 < 32 * u ^ 4 * v ^ 4 * K₁ ^ 2 * K₂ ^ 2 := by positivity
    have h2 : 0 ≤ u * v * (K₁ * u * (u - 3 * v) + K₂ * v * (v - 3 * u)) ^ 2 := by positivity
    linarith
  have hB2 : 0 ≤ 4 * ((u - v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₁ * K₂) ^ 2 +
      2 * u * v * (K₁ * u * (u - 3 * v) + K₂ * v * (v - 3 * u)) ^ 2 := by
    positivity
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-! ### Theorem 8: Linear-Cost Model GG Local Stability -/

/-- Theorem 8 (adjusted, `duopoly_G.tex:696-704`): for linear-cost Model `GG` with
$c_1, c_2, K_1, K_2 > 0$, the unique positive equilibrium `linEq c₁ c₂` is locally asymptotically
stable if and only if $R_{GG}^3 < 0$ and $R_{GG}^4 > 0$. -/
theorem isLocallyStableAt_linStepGG_iff {c₁ c₂ K₁ K₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsLocallyStableAt (linStepGG c₁ c₂ K₁ K₂) (linEq c₁ c₂) ↔
      R_GG3 c₁ c₂ K₁ K₂ < 0 ∧ 0 < R_GG4 c₁ c₂ K₁ K₂ := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_linStepGG_at_linEq hc₁ hc₂),
    linGrad11_def, linGrad12_def, linGrad21_def, linGrad22_def]
  exact linJury_algebra hc₁ hc₂ hK₁ hK₂

/-- Counterexample to Theorem 8 (`duopoly_G.tex:698`): at $(c_1, c_2, K_1, K_2) = (10, 10, 1/6, 3)$,
the paper's printed inequalities $R_{GG}^3 > 0$ and $R_{GG}^4 < 0$ both hold ($R_{GG}^3 = 11/3$ and
$R_{GG}^4 = -560/3$), yet `linStepGG` is not locally stable at `linEq 10 10`. -/
theorem erratum_linGG_counterexample :
    0 < R_GG3 10 10 (1 / 6) 3 ∧ R_GG4 10 10 (1 / 6) 3 < 0 ∧
      ¬ IsLocallyStableAt (linStepGG 10 10 (1 / 6) 3) (linEq 10 10) := by
  have h3 : 0 < R_GG3 10 10 (1 / 6) 3 := by
    rw [R_GG3_def]
    norm_num
  have h4 : R_GG4 10 10 (1 / 6) 3 < 0 := by
    rw [R_GG4_def]
    norm_num
  refine ⟨h3, h4, ?_⟩
  rw [isLocallyStableAt_linStepGG_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨h3', _⟩
  linarith

/-! ### Propositions 7 and 8: Comparison Between Linear and Quadratic Costs -/

private lemma equalGain_quad_of_bound {u v K : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv_prod : 2 ≤ u * v) (hK : 0 < K) (hK_bound : (u ^ 2 + v ^ 2) * K < 4) :
    32 * u ^ 4 * v ^ 4 * K ^ 2 * K ^ 2 -
        u * v * (K * u * (u + 3 * v) + K * v * (3 * u + v)) ^ 2 < 0 ∧
      0 < 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K * K) ^ 2 -
        2 * u * v * (K * u * (u + 3 * v) + K * v * (3 * u + v)) ^ 2 := by
  set t : ℝ := u * v
  set r : ℝ := (u - v) ^ 2
  have ht : 2 ≤ t := huv_prod
  have hr : 0 ≤ r := sq_nonneg _
  have hs_eq : u ^ 2 + v ^ 2 = r + 2 * t := by
    dsimp [r, t]; ring
  have hK_lt : K < 4 / (r + 2 * t) := by
    rw [hs_eq] at hK_bound
    exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hK2_lt : K ^ 2 < 16 / (r + 2 * t) ^ 2 := by
    have h1 : K ^ 2 < (4 / (r + 2 * t)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hK, abs_of_pos (by positivity)]; exact hK_lt)
    have h2 : (4 / (r + 2 * t)) ^ 2 = 16 / (r + 2 * t) ^ 2 := by
      field_simp [(by positivity : r + 2 * t ≠ 0)]
      ring
    linarith
  refine ⟨?_, ?_⟩
  · have hfac1 : 32 * u ^ 4 * v ^ 4 * K ^ 2 * K ^ 2 -
        u * v * (K * u * (u + 3 * v) + K * v * (3 * u + v)) ^ 2 =
        t * K ^ 2 * (32 * t ^ 3 * K ^ 2 - (r + 8 * t) ^ 2) := by
      dsimp [t, r]; ring
    rw [hfac1]
    have hneg : 32 * t ^ 3 * K ^ 2 - (r + 8 * t) ^ 2 < 0 := by
      have h1 : 32 * t ^ 3 * K ^ 2 < 32 * t ^ 3 * (16 / (r + 2 * t) ^ 2) :=
        mul_lt_mul_of_pos_left hK2_lt (by positivity)
      have h2 : 32 * t ^ 3 * (16 / (r + 2 * t) ^ 2) ≤ (r + 8 * t) ^ 2 := by
        have hrew : 32 * t ^ 3 * (16 / (r + 2 * t) ^ 2) =
            (32 * t ^ 3 * 16) / (r + 2 * t) ^ 2 := by ring
        rw [hrew, div_le_iff₀ (by positivity)]
        have hid : (r + 8 * t) ^ 2 * (r + 2 * t) ^ 2 - 32 * t ^ 3 * 16 =
            256 * t ^ 3 * (t - 2) +
              r * (320 * t ^ 3 + r * (132 * t ^ 2 + r * (20 * t + r))) := by
          ring
        have hpos : 0 ≤ 256 * t ^ 3 * (t - 2) +
            r * (320 * t ^ 3 + r * (132 * t ^ 2 + r * (20 * t + r))) := by
          have : 0 ≤ t - 2 := by linarith
          positivity
        linarith
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  · have hfac2 : 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K * K) ^ 2 -
        2 * u * v * (K * u * (u + 3 * v) + K * v * (3 * u + v)) ^ 2 =
        4 * (r + 4 * t + 2 * t ^ 2 * K ^ 2) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * K ^ 2 := by
      dsimp [t, r]; ring
    rw [hfac2]
    set x : ℝ := K ^ 2
    set b : ℝ := 16 / (r + 2 * t) ^ 2
    have hx : x < b := hK2_lt
    have hdec : 4 * (r + 4 * t + 2 * t ^ 2 * b) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * b <
        4 * (r + 4 * t + 2 * t ^ 2 * x) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * x := by
      have hdiff : (4 * (r + 4 * t + 2 * t ^ 2 * x) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * x) -
          (4 * (r + 4 * t + 2 * t ^ 2 * b) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * b) =
          2 * t * (b - x) *
            (((r + 8 * t) ^ 2 - 8 * t * (r + 4 * t)) - 8 * t ^ 3 * (b + x)) := by
        ring
      have hbx : 0 < b - x := by linarith
      have h2b : x + b < 2 * b := by linarith
      have hbracket : 0 < ((r + 8 * t) ^ 2 - 8 * t * (r + 4 * t)) - 8 * t ^ 3 * (b + x) := by
        have h1 : 8 * t ^ 3 * (b + x) < 8 * t ^ 3 * (2 * b) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        have h2 : 8 * t ^ 3 * (2 * b) ≤ (r + 8 * t) ^ 2 - 8 * t * (r + 4 * t) := by
          dsimp [b]
          have hrew : 8 * t ^ 3 * (2 * (16 / (r + 2 * t) ^ 2)) =
              (8 * t ^ 3 * 32) / (r + 2 * t) ^ 2 := by ring
          rw [hrew, div_le_iff₀ (by positivity)]
          have hid : ((r + 8 * t) ^ 2 - 8 * t * (r + 4 * t)) * (r + 2 * t) ^ 2 -
              8 * t ^ 3 * 32 =
              128 * t ^ 3 * (t - 2) +
                r * (160 * t ^ 3 + r * (68 * t ^ 2 + r * (12 * t + r))) := by
            ring
          have hpos : 0 ≤ 128 * t ^ 3 * (t - 2) +
              r * (160 * t ^ 3 + r * (68 * t ^ 2 + r * (12 * t + r))) := by
            have : 0 ≤ t - 2 := by linarith
            positivity
          linarith
        linarith
      have hprod : 0 < 2 * t * (b - x) *
          (((r + 8 * t) ^ 2 - 8 * t * (r + 4 * t)) - 8 * t ^ 3 * (b + x)) :=
        mul_pos (mul_pos (by positivity) hbx) hbracket
      linarith
    have hend : 0 ≤ 4 * (r + 4 * t + 2 * t ^ 2 * b) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * b := by
      dsimp [b]
      have hmul_eq : (r + 2 * t) ^ 4 *
          (4 * (r + 4 * t + 2 * t ^ 2 * (16 / (r + 2 * t) ^ 2)) ^ 2 -
            2 * t * (r + 8 * t) ^ 2 * (16 / (r + 2 * t) ^ 2)) =
          1024 * t ^ 4 * (t - 2) ^ 2 + 2560 * t ^ 4 * (t - 2) * r +
            t ^ 3 * (2624 * t - 2176) * r ^ 2 + t ^ 2 * (1408 * t - 384) * r ^ 3 +
            t * (416 * t - 32) * r ^ 4 + 64 * t * r ^ 5 + 4 * r ^ 6 := by
        field_simp [(by positivity : r + 2 * t ≠ 0)]
        ring
      have hpoly : 0 ≤ 1024 * t ^ 4 * (t - 2) ^ 2 + 2560 * t ^ 4 * (t - 2) * r +
          t ^ 3 * (2624 * t - 2176) * r ^ 2 + t ^ 2 * (1408 * t - 384) * r ^ 3 +
          t * (416 * t - 32) * r ^ 4 + 64 * t * r ^ 5 + 4 * r ^ 6 := by
        have h_t2 : 0 ≤ t - 2 := by linarith
        have h_c2 : 0 ≤ 2624 * t - 2176 := by linarith
        have h_c3 : 0 ≤ 1408 * t - 384 := by linarith
        have h_c4 : 0 ≤ 416 * t - 32 := by linarith
        positivity
      rw [← hmul_eq] at hpoly
      exact nonneg_of_mul_nonneg_right hpoly (by positivity)
    linarith

/-- Proposition 7 (adjusted, `duopoly_G.tex:707-709`; also duplicated as Proposition 6 at
`duopoly_G.tex:606-608`): for Model `GG` with equal adjustment speeds $K_1 = K_2 = K > 0$ and
marginal costs satisfying $c_1 c_2 > 4$, the linear-cost stable region is strictly contained in the
quadratic-cost stable region. -/
theorem linGG_equalGain_ssubset_quadGG {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc_prod : 4 < c₁ * c₂) :
    (∀ K : ℝ, 0 < K → IsLocallyStableAt (linStepGG c₁ c₂ K K) (linEq c₁ c₂) →
      IsLocallyStableAt (stepGG c₁ c₂ K K) (quadEq c₁ c₂)) ∧
    (∃ K : ℝ, 0 < K ∧ IsLocallyStableAt (stepGG c₁ c₂ K K) (quadEq c₁ c₂) ∧
      ¬ IsLocallyStableAt (linStepGG c₁ c₂ K K) (linEq c₁ c₂)) := by
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  have hu : 0 < u := Real.sqrt_pos.mpr hc₁
  have hv : 0 < v := Real.sqrt_pos.mpr hc₂
  have hc1 : c₁ = u ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = v ^ 2 := (Real.sq_sqrt hc₂.le).symm
  have huv_prod : 2 < u * v := by
    have hsq : (2 : ℝ) ^ 2 < (u * v) ^ 2 := by
      calc
        (2 : ℝ) ^ 2 = 4 := by norm_num
        _ < c₁ * c₂ := hc_prod
        _ = (u * v) ^ 2 := by rw [hc1, hc2]; ring
    nlinarith [mul_pos hu hv]
  constructor
  · intro K hK hlin
    rw [isLocallyStableAt_linStepGG_iff hc₁ hc₂ hK hK, R_GG3_def] at hlin
    have hK_bound : (u ^ 2 + v ^ 2) * K < 4 := by
      have h1 : K * ((u ^ 2 + v ^ 2) * K - 4) < 0 := by
        linarith [hlin.1, show c₁ * K * K + c₂ * K * K - 2 * K - 2 * K =
          K * ((u ^ 2 + v ^ 2) * K - 4) by rw [hc1, hc2]; ring]
      have h2 : (u ^ 2 + v ^ 2) * K - 4 < 0 :=
        (mul_neg_iff.mp h1).resolve_right (fun h => by linarith [h.1]) |>.2
      linarith
    rw [isLocallyStableAt_stepGG_iff hc₁ hc₂ hK hK]
    exact equalGain_quad_of_bound hu hv huv_prod.le hK hK_bound
  · refine ⟨4 / (c₁ + c₂), div_pos (by norm_num) (add_pos hc₁ hc₂), ?_, ?_⟩
    · rw [isLocallyStableAt_stepGG_iff hc₁ hc₂ (div_pos (by norm_num) (add_pos hc₁ hc₂))
        (div_pos (by norm_num) (add_pos hc₁ hc₂))]
      set t : ℝ := u * v
      set r : ℝ := (u - v) ^ 2
      have ht : 2 < t := huv_prod
      have hr : 0 ≤ r := sq_nonneg _
      have hs_eq : c₁ + c₂ = r + 2 * t := by
        rw [hc1, hc2]; dsimp [r, t]; ring
      set K₀ : ℝ := 4 / (c₁ + c₂)
      have hK₀_eq : K₀ = 4 / (r + 2 * t) := by rw [← hs_eq]
      refine ⟨?_, ?_⟩
      · have hfac1 : 32 * u ^ 4 * v ^ 4 * K₀ ^ 2 * K₀ ^ 2 -
            u * v * (K₀ * u * (u + 3 * v) + K₀ * v * (3 * u + v)) ^ 2 =
            t * K₀ ^ 2 * (32 * t ^ 3 * K₀ ^ 2 - (r + 8 * t) ^ 2) := by
          dsimp [t, r]; ring
        rw [hfac1]
        have hneg : 32 * t ^ 3 * K₀ ^ 2 - (r + 8 * t) ^ 2 < 0 := by
          rw [hK₀_eq]
          have hdiv_eq : 32 * t ^ 3 * (4 / (r + 2 * t)) ^ 2 =
              (32 * t ^ 3 * 16) / (r + 2 * t) ^ 2 := by
            field_simp [(by positivity : r + 2 * t ≠ 0)]
            ring
          rw [hdiv_eq, sub_lt_zero, div_lt_iff₀ (by positivity)]
          have hid : (r + 8 * t) ^ 2 * (r + 2 * t) ^ 2 - 32 * t ^ 3 * 16 =
              256 * t ^ 3 * (t - 2) +
                r * (320 * t ^ 3 + r * (132 * t ^ 2 + r * (20 * t + r))) := by
            ring
          have hpos : 0 < 256 * t ^ 3 * (t - 2) +
              r * (320 * t ^ 3 + r * (132 * t ^ 2 + r * (20 * t + r))) := by
            have h_t2 : 0 < t - 2 := by linarith
            have h1 : 0 < 256 * t ^ 3 * (t - 2) := by positivity
            have h2 : 0 ≤ r * (320 * t ^ 3 + r * (132 * t ^ 2 + r * (20 * t + r))) := by
              positivity
            linarith
          linarith
        exact mul_neg_of_pos_of_neg (by positivity) hneg
      · have hfac2 : 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * K₀ * K₀) ^ 2 -
            2 * u * v * (K₀ * u * (u + 3 * v) + K₀ * v * (3 * u + v)) ^ 2 =
            4 * (r + 4 * t + 2 * t ^ 2 * K₀ ^ 2) ^ 2 - 2 * t * (r + 8 * t) ^ 2 * K₀ ^ 2 := by
          dsimp [t, r]; ring
        rw [hfac2, hK₀_eq]
        have hmul_eq : (r + 2 * t) ^ 4 *
            (4 * (r + 4 * t + 2 * t ^ 2 * (4 / (r + 2 * t)) ^ 2) ^ 2 -
              2 * t * (r + 8 * t) ^ 2 * (4 / (r + 2 * t)) ^ 2) =
            1024 * t ^ 4 * (t - 2) ^ 2 + 2560 * t ^ 4 * (t - 2) * r +
              t ^ 3 * (2624 * t - 2176) * r ^ 2 + t ^ 2 * (1408 * t - 384) * r ^ 3 +
              t * (416 * t - 32) * r ^ 4 + 64 * t * r ^ 5 + 4 * r ^ 6 := by
          field_simp [(by positivity : r + 2 * t ≠ 0)]
          ring
        have hpoly : 0 < 1024 * t ^ 4 * (t - 2) ^ 2 + 2560 * t ^ 4 * (t - 2) * r +
            t ^ 3 * (2624 * t - 2176) * r ^ 2 + t ^ 2 * (1408 * t - 384) * r ^ 3 +
            t * (416 * t - 32) * r ^ 4 + 64 * t * r ^ 5 + 4 * r ^ 6 := by
          have h_t2 : 0 < t - 2 := by linarith
          have h_c2 : 0 ≤ 2624 * t - 2176 := by linarith
          have h_c3 : 0 ≤ 1408 * t - 384 := by linarith
          have h_c4 : 0 ≤ 416 * t - 32 := by linarith
          have h1 : 0 < 1024 * t ^ 4 * (t - 2) ^ 2 := by positivity
          have h2 : 0 ≤ 2560 * t ^ 4 * (t - 2) * r +
              t ^ 3 * (2624 * t - 2176) * r ^ 2 + t ^ 2 * (1408 * t - 384) * r ^ 3 +
              t * (416 * t - 32) * r ^ 4 + 64 * t * r ^ 5 + 4 * r ^ 6 := by positivity
          linarith
        rw [← hmul_eq] at hpoly
        exact pos_of_mul_pos_right hpoly (by positivity)
    · rw [isLocallyStableAt_linStepGG_iff hc₁ hc₂ (div_pos (by norm_num) (add_pos hc₁ hc₂))
        (div_pos (by norm_num) (add_pos hc₁ hc₂)), R_GG3_def]
      have h0 : c₁ * (4 / (c₁ + c₂)) * (4 / (c₁ + c₂)) +
          c₂ * (4 / (c₁ + c₂)) * (4 / (c₁ + c₂)) -
          2 * (4 / (c₁ + c₂)) - 2 * (4 / (c₁ + c₂)) = 0 := by
        field_simp [(add_pos hc₁ hc₂).ne']
        ring
      rintro ⟨hneg, _⟩
      linarith [h0, hneg]

/-- Counterexample to Propositions 6 and 7 (`duopoly_G.tex:606-608, 707-709`): without a lower
bound on the marginal costs, the equal-gain inclusion fails even for $K_1 = K_2$: at
$(c_1, c_2, K_1, K_2) = (1, 1, 3/2, 3/2)$, linear-cost Model `GG` is locally stable whereas
quadratic-cost Model `GG` is locally unstable. -/
theorem erratum_prop2_6_equalGain_counterexample :
    IsLocallyStableAt (linStepGG 1 1 (3 / 2) (3 / 2)) (linEq 1 1) ∧
      ¬ IsLocallyStableAt (stepGG 1 1 (3 / 2) (3 / 2)) (quadEq 1 1) := by
  refine ⟨?_, ?_⟩
  · rw [isLocallyStableAt_linStepGG_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      R_GG3_def, R_GG4_def]
    norm_num
  · rw [isLocallyStableAt_stepGG_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      Real.sqrt_one]
    norm_num

/-- Proposition 8 (`duopoly_G.tex:712-714`): for Model `GG` with unequal adjustment speeds
$K_1 \ne K_2$, even when $c_1 > 10^{100}$ and $c_2 > 10^{100}$, the linear-cost stable region is
not contained in the quadratic-cost stable region, witnessed by $c_1 = B^5$, $c_2 = B$,
$K_1 = B^{-1}$, and $K_2 = (10 B^5)^{-1}$ with $B = 10^{101}$. -/
theorem not_linGG_stable_subset_quadGG_stable_large_costs :
    ∃ c₁ c₂ K₁ K₂ : ℝ, 10 ^ (100 : ℕ) < c₁ ∧ 10 ^ (100 : ℕ) < c₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧
      IsLocallyStableAt (linStepGG c₁ c₂ K₁ K₂) (linEq c₁ c₂) ∧
      ¬ IsLocallyStableAt (stepGG c₁ c₂ K₁ K₂) (quadEq c₁ c₂) := by
  set B : ℝ := (10 : ℝ) ^ (101 : ℕ)
  have h100_lt_B : (10 : ℝ) ^ (100 : ℕ) < B := by
    dsimp [B]
    exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have h100_lt : (100 : ℝ) < B := by
    have h2 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
    have h3 : (10 : ℝ) ^ (2 : ℕ) < (10 : ℝ) ^ (100 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have hB : 0 < B := by linarith
  clear_value B
  refine ⟨B ^ 5, B, B⁻¹, (10 * B ^ 5)⁻¹, ?_, h100_lt_B, by positivity, by positivity, ?_, ?_⟩
  · have hB1 : 1 < B := by linarith
    have hpow : B < B ^ 5 := lt_self_pow₀ hB1 (by norm_num)
    linarith
  · rw [isLocallyStableAt_linStepGG_iff (by positivity) hB (by positivity) (by positivity),
      R_GG3_def, R_GG4_def]
    refine ⟨?_, ?_⟩
    · have h3_eq : B ^ 5 * B⁻¹ * (10 * B ^ 5)⁻¹ + B * B⁻¹ * (10 * B ^ 5)⁻¹ -
          2 * B⁻¹ - 2 * (10 * B ^ 5)⁻¹ =
          -(19 * B ^ 4 + 1) / (10 * B ^ 5) := by
        field_simp [hB.ne']
        ring
      rw [h3_eq]
      exact div_neg_of_neg_of_pos (by linarith [show 0 < 19 * B ^ 4 + 1 by positivity])
        (by positivity)
    · have h4_eq : (B ^ 5) ^ 2 * B * B⁻¹ * (10 * B ^ 5)⁻¹ +
          B ^ 5 * B ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹ - 4 * B ^ 5 * B * B⁻¹ -
          4 * B ^ 5 * B * (10 * B ^ 5)⁻¹ + 4 * B ^ 5 + 4 * B =
          (B ^ 5 + 37 * B) / 10 := by
        field_simp [hB.ne']
        ring
      rw [h4_eq]
      positivity
  · rw [isLocallyStableAt_stepGG_iff (by positivity) hB (by positivity) (by positivity)]
    set u := Real.sqrt (B ^ 5)
    set v := Real.sqrt B
    have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hv : 0 < v := Real.sqrt_pos.mpr hB
    have hu2 : u ^ 2 = B ^ 5 := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = B := Real.sq_sqrt hB.le
    have huv : u * v = B ^ 3 := by
      dsimp [u, v]
      rw [← Real.sqrt_mul (by positivity)]
      have hp : B ^ 5 * B = (B ^ 3) ^ 2 := by ring
      rw [hp, Real.sqrt_sq (by positivity)]
    clear_value u v
    rintro ⟨_, hpos⟩
    have hS_lb : B ^ 4 <
        B⁻¹ * u * (u + 3 * v) + (10 * B ^ 5)⁻¹ * v * (3 * u + v) := by
      have hK1_term : B⁻¹ * u * u = B ^ 4 := by
        calc
          B⁻¹ * u * u = B⁻¹ * u ^ 2 := by ring
          _ = B⁻¹ * B ^ 5 := by rw [hu2]
          _ = B ^ 4 := by field_simp [hB.ne']
      have hrest : 0 < 3 * B⁻¹ * u * v + (10 * B ^ 5)⁻¹ * v * (3 * u + v) := by positivity
      linarith [show B⁻¹ * u * (u + 3 * v) + (10 * B ^ 5)⁻¹ * v * (3 * u + v) =
        B⁻¹ * u * u + (3 * B⁻¹ * u * v + (10 * B ^ 5)⁻¹ * v * (3 * u + v)) by ring]
    have hS2_lb : (B ^ 4) ^ 2 <
        (B⁻¹ * u * (u + 3 * v) + (10 * B ^ 5)⁻¹ * v * (3 * u + v)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact hS_lb)
    have h_rhs_lb : 200 * B ^ 10 <
        2 * u * v * (B⁻¹ * u * (u + 3 * v) + (10 * B ^ 5)⁻¹ * v * (3 * u + v)) ^ 2 := by
      have hmul : 2 * u * v * (B ^ 4) ^ 2 <
          2 * u * v * (B⁻¹ * u * (u + 3 * v) + (10 * B ^ 5)⁻¹ * v * (3 * u + v)) ^ 2 :=
        mul_lt_mul_of_pos_left hS2_lb (by positivity)
      have heq : 2 * u * v * (B ^ 4) ^ 2 = 2 * B * B ^ 10 := by
        calc
          2 * u * v * (B ^ 4) ^ 2 = 2 * (u * v) * B ^ 8 := by ring
          _ = 2 * B ^ 3 * B ^ 8 := by rw [huv]
          _ = 2 * B * B ^ 10 := by ring
      have h200 : 200 * B ^ 10 < 2 * B * B ^ 10 :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith
    have h_lhs_ub : 4 * ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹) ^ 2 <
        100 * B ^ 10 := by
      have hB1 : 1 < B := by linarith
      have hsum_lt : (u + v) ^ 2 < 4 * B ^ 5 := by
        have hexp : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
        rw [hexp, hu2, hv2, huv]
        have h1 : B < B ^ 5 := lt_self_pow₀ hB1 (by norm_num)
        have h2 : B ^ 3 < B ^ 5 := pow_lt_pow_right₀ hB1 (by norm_num)
        linarith
      have hprod_lt : 2 * u ^ 2 * v ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹ < B ^ 5 := by
        have heq : 2 * u ^ 2 * v ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹ = 1 / 5 := by
          rw [hu2, hv2]
          field_simp [hB.ne']
          ring
        have h5 : (1 : ℝ) < B ^ 5 := one_lt_pow₀ hB1 (by norm_num)
        linarith
      have hinner : (u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹ < 5 * B ^ 5 := by
        linarith
      have hsq : ((u + v) ^ 2 + 2 * u ^ 2 * v ^ 2 * B⁻¹ * (10 * B ^ 5)⁻¹) ^ 2 <
          (5 * B ^ 5) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact hinner)
      linarith [show 4 * (5 * B ^ 5) ^ 2 = 100 * B ^ 10 by ring]
    have hB10 : 0 < B ^ 10 := by positivity
    linarith

end

end Papers.arxiv_2203_09972
