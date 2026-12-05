module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.AlgebraicDegreePoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Variable Quadratic Step Maximization and Rational Recurrence Bridge

This module formalizes the two-variable quadratic maximization step and its rational recurrence
evaluation bridge from Section 5.3 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:

1. **Two-variable quadratic step maximization (`quadStep`, `quadStepOptU`, `quadStepOptV`,
   `quadStepMax`)**:
   explicit sum-of-squares maximization of
   $f(u, v) = 2\rho u(1 - u) + 2v(1 - u - v) + (1 - u - v)^2 g$ for $\rho > 1$ and $g \le 1$,
   establishing strict positivity and simplex feasibility of $(u^*, v^*)$ together with uniqueness
   of the global maximizer.
2. **Rational recurrence evaluation bridge**:
   connects `quadStepMax` to `polyRecPair`, `evenPolyP`/`evenPolyQ`, and `oddPolyP`/`oddPolyQ`,
   showing that iterating `quadStepMax ρ` along $P_k(\rho) / Q_k(\rho)$ advances to
   $P_{k+1}(\rho) / Q_{k+1}(\rho)$ with positive denominators and characterizes when the ratio
   equals $1$ via roots of `evenPolyDiff k` and `oddPolyDiff k`.

## Main declarations

- `Papers.arxiv_2210_12888.quadStep`, `Papers.arxiv_2210_12888.quadStepOptU`,
  `Papers.arxiv_2210_12888.quadStepOptV`, `Papers.arxiv_2210_12888.quadStepMax`
- `Papers.arxiv_2210_12888.quadStep_denom_pos`,
  `Papers.arxiv_2210_12888.quadStepMax_denom_pos`
- `Papers.arxiv_2210_12888.quadStep_opt_eq_quadStepMax`,
  `Papers.arxiv_2210_12888.quadStep_le_quadStepMax`,
  `Papers.arxiv_2210_12888.quadStep_eq_quadStepMax_iff`
- `Papers.arxiv_2210_12888.quadStepMax_polyRecPair_div`,
  `Papers.arxiv_2210_12888.quadStepMax_evenPoly_div`,
  `Papers.arxiv_2210_12888.quadStepMax_oddPoly_div`
- `Papers.arxiv_2210_12888.aeval_evenPolyDiff_eq_zero_of_div_eq_one`,
  `Papers.arxiv_2210_12888.aeval_oddPolyDiff_eq_zero_of_div_eq_one`

## Source correspondence

- `arxiv_submission.tex`:
  - Section 5.3, Proposition (maximizing vector for $B_{k+1}$) and `\label{prop.alg-recur-g}`:
    `quadStep`, `quadStepOptU`, `quadStepOptV`, `quadStepMax`, `quadStep_opt_eq_quadStepMax`,
    `quadStep_le_quadStepMax`, `quadStep_eq_quadStepMax_iff`.
  - Section 5.3, proof of `\label{thm.alg-degree}` (rational evaluation recurrence):
    `quadStepMax_polyRecPair_div`, `quadStepMax_evenPoly_div`, `quadStepMax_oddPoly_div`,
    `aeval_evenPolyDiff_eq_zero_of_div_eq_one`, `aeval_oddPolyDiff_eq_zero_of_div_eq_one`.

## Formalization Notes

The odd-degree evaluation lemmas (`quadStepMax_oddPoly_div`,
`aeval_oddPolyDiff_eq_zero_of_div_eq_one`) instantiate the unified recurrence at the corrected
initial pair `(X, 2)` from `AlgebraicDegreePoly.lean` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Polynomial

/-! ## Two-Variable Quadratic Step Maximization and Rational Recurrence Bridge -/

section QuadraticStep

/-- The two-variable quadratic objective
`2 * ρ * u * (1 - u) + 2 * v * (1 - u - v) + (1 - u - v) ^ 2 * g` arising from prepending the
two extension vertices `(u, v)` to a mixed adjacency matrix with optimal density `g`. -/
def quadStep (ρ g u v : ℝ) : ℝ :=
  2 * ρ * u * (1 - u) + 2 * v * (1 - u - v) + (1 - u - v) ^ 2 * g

/-- The maximizing first coordinate `u* = (ρ * (2 - g) - 1) / (4 * ρ - 2 * ρ * g - 1)` for
`quadStep ρ g`. -/
noncomputable def quadStepOptU (ρ g : ℝ) : ℝ :=
  (ρ * (2 - g) - 1) / (4 * ρ - 2 * ρ * g - 1)

/-- The maximizing second coordinate `v* = (ρ * (1 - g)) / (4 * ρ - 2 * ρ * g - 1)` for
`quadStep ρ g`. -/
noncomputable def quadStepOptV (ρ g : ℝ) : ℝ :=
  ρ * (1 - g) / (4 * ρ - 2 * ρ * g - 1)

/-- The optimal value `ρ ^ 2 * (2 - g) / (2 * ρ * (2 - g) - 1)` of `quadStep ρ g`. -/
noncomputable def quadStepMax (ρ g : ℝ) : ℝ :=
  ρ ^ 2 * (2 - g) / (2 * ρ * (2 - g) - 1)

lemma quadStep_def (ρ g u v : ℝ) :
    quadStep ρ g u v = 2 * ρ * u * (1 - u) + 2 * v * (1 - u - v) + (1 - u - v) ^ 2 * g := rfl

lemma quadStepOptU_def (ρ g : ℝ) :
    quadStepOptU ρ g = (ρ * (2 - g) - 1) / (4 * ρ - 2 * ρ * g - 1) := rfl

lemma quadStepOptV_def (ρ g : ℝ) :
    quadStepOptV ρ g = ρ * (1 - g) / (4 * ρ - 2 * ρ * g - 1) := rfl

lemma quadStepMax_def (ρ g : ℝ) :
    quadStepMax ρ g = ρ ^ 2 * (2 - g) / (2 * ρ * (2 - g) - 1) := rfl

/-- When `1 < ρ` and `g ≤ 1`, the common denominator `4 * ρ - 2 * ρ * g - 1` is strictly
positive. -/
theorem quadStep_denom_pos {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    0 < 4 * ρ - 2 * ρ * g - 1 := by
  nlinarith

/-- Equivalent factored form of denominator positivity: `0 < 2 * ρ * (2 - g) - 1`. -/
theorem quadStepMax_denom_pos {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    0 < 2 * ρ * (2 - g) - 1 := by
  nlinarith

/-- The optimal first coordinate `quadStepOptU ρ g` is strictly positive for `1 < ρ` and
`g ≤ 1`. -/
theorem quadStepOptU_pos {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) : 0 < quadStepOptU ρ g := by
  rw [quadStepOptU_def]
  exact div_pos (by nlinarith) (quadStep_denom_pos hρ hg)

/-- The optimal first coordinate `quadStepOptU ρ g` is nonnegative for `1 < ρ` and `g ≤ 1`. -/
theorem quadStepOptU_nonneg {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) : 0 ≤ quadStepOptU ρ g :=
  (quadStepOptU_pos hρ hg).le

/-- The optimal second coordinate `quadStepOptV ρ g` is nonnegative for `1 < ρ` and `g ≤ 1`. -/
theorem quadStepOptV_nonneg {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) : 0 ≤ quadStepOptV ρ g := by
  rw [quadStepOptV_def]
  exact div_nonneg (by nlinarith) (quadStep_denom_pos hρ hg).le

/-- The optimal second coordinate `quadStepOptV ρ g` is strictly positive for `1 < ρ` and
`g < 1`. -/
theorem quadStepOptV_pos {ρ g : ℝ} (hρ : 1 < ρ) (hg : g < 1) : 0 < quadStepOptV ρ g := by
  rw [quadStepOptV_def]
  exact div_pos (by nlinarith) (quadStep_denom_pos hρ hg.le)

/-- Explicit formula for the remaining simplex mass `1 - u* - v*`. -/
theorem one_sub_quadStepOptU_sub_quadStepOptV {ρ g : ℝ} (hD : 4 * ρ - 2 * ρ * g - 1 ≠ 0) :
    1 - quadStepOptU ρ g - quadStepOptV ρ g = ρ / (4 * ρ - 2 * ρ * g - 1) := by
  rw [quadStepOptU_def, quadStepOptV_def]
  set D : ℝ := 4 * ρ - 2 * ρ * g - 1
  field_simp [hD]
  dsimp only [D]
  ring

/-- The sum `quadStepOptU ρ g + quadStepOptV ρ g` is strictly less than `1` for `1 < ρ` and
`g ≤ 1`. -/
theorem quadStepOptU_add_quadStepOptV_lt_one {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    quadStepOptU ρ g + quadStepOptV ρ g < 1 := by
  have hD : 0 < 4 * ρ - 2 * ρ * g - 1 := quadStep_denom_pos hρ hg
  have hrem : 0 < 1 - quadStepOptU ρ g - quadStepOptV ρ g := by
    rw [one_sub_quadStepOptU_sub_quadStepOptV hD.ne']
    exact div_pos (by linarith) hD
  linarith

/-- The sum `quadStepOptU ρ g + quadStepOptV ρ g` is at most `1` for `1 < ρ` and `g ≤ 1`. -/
theorem quadStepOptU_add_quadStepOptV_le_one {ρ g : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    quadStepOptU ρ g + quadStepOptV ρ g ≤ 1 :=
  (quadStepOptU_add_quadStepOptV_lt_one hρ hg).le

/-- Evaluating `quadStep ρ g` at `(quadStepOptU ρ g, quadStepOptV ρ g)` yields
`quadStepMax ρ g`. -/
theorem quadStep_opt_eq_quadStepMax {ρ g : ℝ} (hD : 4 * ρ - 2 * ρ * g - 1 ≠ 0) :
    quadStep ρ g (quadStepOptU ρ g) (quadStepOptV ρ g) = quadStepMax ρ g := by
  rw [quadStep_def, quadStepOptU_def, quadStepOptV_def, quadStepMax_def]
  have hfac : 2 * ρ * (2 - g) - 1 = 4 * ρ - 2 * ρ * g - 1 := by ring
  rw [hfac]
  set D : ℝ := 4 * ρ - 2 * ρ * g - 1
  field_simp [hD]
  dsimp only [D]
  ring

/-- Exact sum-of-squares defect identity for `quadStep ρ g` around `(u*, v*)`. -/
theorem quadStep_opt_sub_eq {ρ g u v : ℝ} (hD : 4 * ρ - 2 * ρ * g - 1 ≠ 0) :
    quadStep ρ g (quadStepOptU ρ g) (quadStepOptV ρ g) - quadStep ρ g u v =
      (2 * ρ - 1) * (u - quadStepOptU ρ g) ^ 2 + (v - quadStepOptV ρ g) ^ 2 +
        (1 - g) * ((u - quadStepOptU ρ g) + (v - quadStepOptV ρ g)) ^ 2 := by
  rw [quadStep_def, quadStep_def, quadStepOptU_def, quadStepOptV_def]
  set D : ℝ := 4 * ρ - 2 * ρ * g - 1
  field_simp [hD]
  dsimp only [D]
  ring

/-- For `1 < ρ` and `g ≤ 1`, `(quadStepOptU ρ g, quadStepOptV ρ g)` globally maximizes
`quadStep ρ g` over `ℝ × ℝ`. -/
theorem quadStep_le_quadStep_opt {ρ g u v : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    quadStep ρ g u v ≤ quadStep ρ g (quadStepOptU ρ g) (quadStepOptV ρ g) := by
  have hD : 4 * ρ - 2 * ρ * g - 1 ≠ 0 := (quadStep_denom_pos hρ hg).ne'
  have hsub := quadStep_opt_sub_eq (u := u) (v := v) hD
  have h1 : 0 ≤ (2 * ρ - 1) * (u - quadStepOptU ρ g) ^ 2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (v - quadStepOptV ρ g) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (1 - g) * ((u - quadStepOptU ρ g) + (v - quadStepOptV ρ g)) ^ 2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- For `1 < ρ` and `g ≤ 1`, `quadStep ρ g u v ≤ quadStepMax ρ g` for all `u, v ∈ ℝ`. -/
theorem quadStep_le_quadStepMax {ρ g u v : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    quadStep ρ g u v ≤ quadStepMax ρ g := by
  rw [← quadStep_opt_eq_quadStepMax (quadStep_denom_pos hρ hg).ne']
  exact quadStep_le_quadStep_opt hρ hg

/-- For `1 < ρ` and `g ≤ 1`, `quadStep ρ g u v` achieves `quadStepMax ρ g` if and only if
`(u, v) = (quadStepOptU ρ g, quadStepOptV ρ g)`. -/
theorem quadStep_eq_quadStepMax_iff {ρ g u v : ℝ} (hρ : 1 < ρ) (hg : g ≤ 1) :
    quadStep ρ g u v = quadStepMax ρ g ↔ u = quadStepOptU ρ g ∧ v = quadStepOptV ρ g := by
  have hD : 4 * ρ - 2 * ρ * g - 1 ≠ 0 := (quadStep_denom_pos hρ hg).ne'
  constructor
  · intro heq
    have hsub := quadStep_opt_sub_eq (u := u) (v := v) hD
    rw [quadStep_opt_eq_quadStepMax hD, heq, sub_self] at hsub
    have h1 : 0 ≤ (2 * ρ - 1) * (u - quadStepOptU ρ g) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (v - quadStepOptV ρ g) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (1 - g) * ((u - quadStepOptU ρ g) + (v - quadStepOptV ρ g)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hu_sq : (2 * ρ - 1) * (u - quadStepOptU ρ g) ^ 2 = 0 := by linarith
    have hv_sq : (v - quadStepOptV ρ g) ^ 2 = 0 := by linarith
    have hu : u - quadStepOptU ρ g = 0 := by
      have hsq0 : (u - quadStepOptU ρ g) ^ 2 = 0 :=
        (mul_eq_zero.mp hu_sq).resolve_left (by linarith)
      exact sq_eq_zero_iff.mp hsq0
    have hv : v - quadStepOptV ρ g = 0 := sq_eq_zero_iff.mp hv_sq
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  · rintro ⟨rfl, rfl⟩
    exact quadStep_opt_eq_quadStepMax hD

/-! ### Rational Recurrence Evaluation Bridge -/

/-- Factoring the evaluated denominator `Q_{k+1}(ρ)` in terms of `Q_k(ρ)` and `P_k(ρ) / Q_k(ρ)`. -/
theorem aeval_polyRecPair_snd_succ (P₀ Q₀ : Polynomial ℤ) (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2 ≠ 0) :
    Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).2 =
      (2 * ρ * (2 - Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).1 /
          Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2) - 1) *
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2 := by
  simp only [polyRecPair_succ_snd, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
  field_simp [hQ]
  ring

/-- Nonvanishing of the next evaluated denominator `Q_{k+1}(ρ)` along `polyRecPair`. -/
theorem aeval_polyRecPair_snd_succ_ne_zero (P₀ Q₀ : Polynomial ℤ) (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2 ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).1 /
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2) - 1 ≠ 0) :
    Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).2 ≠ 0 := by
  rw [aeval_polyRecPair_snd_succ P₀ Q₀ k hQ]
  exact mul_ne_zero hD hQ

/-- Positivity of the next evaluated denominator `Q_{k+1}(ρ)` when `1 < ρ` and
`P_k(ρ) / Q_k(ρ) ≤ 1`. -/
theorem aeval_polyRecPair_snd_succ_pos (P₀ Q₀ : Polynomial ℤ) (k : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (hQ : 0 < Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2)
    (hg : Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).1 /
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2 ≤ 1) :
    0 < Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).2 := by
  rw [aeval_polyRecPair_snd_succ P₀ Q₀ k hQ.ne']
  exact mul_pos (quadStepMax_denom_pos hρ hg) hQ

/-- Rational recurrence evaluation identity: applying `quadStepMax ρ` to `P_k(ρ) / Q_k(ρ)`
produces `P_{k+1}(ρ) / Q_{k+1}(ρ)`. -/
theorem quadStepMax_polyRecPair_div (P₀ Q₀ : Polynomial ℤ) (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2 ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).1 /
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2) - 1 ≠ 0) :
    quadStepMax ρ (Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).1 /
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ k).2) =
      Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).1 /
        Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).2 := by
  have hQnext : Polynomial.aeval ρ (polyRecPair P₀ Q₀ (k + 1)).2 ≠ 0 :=
    aeval_polyRecPair_snd_succ_ne_zero P₀ Q₀ k hQ hD
  rw [quadStepMax_def]
  simp only [polyRecPair_succ_fst, polyRecPair_succ_snd, map_sub, map_mul, map_pow, map_ofNat,
    map_one, Polynomial.aeval_X] at hQnext ⊢
  field_simp [hQ, hD, hQnext]
  ring

/-- Nonvanishing of `aeval ρ (evenPolyQ (k + 1))` from `aeval ρ (evenPolyQ k) ≠ 0` and
nonvanishing of `quadStepMax`'s denominator. -/
theorem aeval_evenPolyQ_succ_ne_zero (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (evenPolyQ k) ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (evenPolyP k) /
        Polynomial.aeval ρ (evenPolyQ k)) - 1 ≠ 0) :
    Polynomial.aeval ρ (evenPolyQ (k + 1)) ≠ 0 :=
  aeval_polyRecPair_snd_succ_ne_zero 0 1 k hQ hD

/-- Positivity of `aeval ρ (evenPolyQ (k + 1))` when `1 < ρ`, `0 < aeval ρ (evenPolyQ k)`, and
`aeval ρ (evenPolyP k) / aeval ρ (evenPolyQ k) ≤ 1`. -/
theorem aeval_evenPolyQ_succ_pos (k : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (hQ : 0 < Polynomial.aeval ρ (evenPolyQ k))
    (hg : Polynomial.aeval ρ (evenPolyP k) / Polynomial.aeval ρ (evenPolyQ k) ≤ 1) :
    0 < Polynomial.aeval ρ (evenPolyQ (k + 1)) :=
  aeval_polyRecPair_snd_succ_pos 0 1 k hρ hQ hg

/-- Applying `quadStepMax ρ` to `P_k(ρ) / Q_k(ρ)` yields `P_{k+1}(ρ) / Q_{k+1}(ρ)` for the
even-degree sequence. -/
theorem quadStepMax_evenPoly_div (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (evenPolyQ k) ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (evenPolyP k) /
        Polynomial.aeval ρ (evenPolyQ k)) - 1 ≠ 0) :
    quadStepMax ρ (Polynomial.aeval ρ (evenPolyP k) / Polynomial.aeval ρ (evenPolyQ k)) =
      Polynomial.aeval ρ (evenPolyP (k + 1)) / Polynomial.aeval ρ (evenPolyQ (k + 1)) :=
  quadStepMax_polyRecPair_div 0 1 k hQ hD

/-- If `evenPolyP k (ρ) / evenPolyQ k (ρ) = 1` with nonzero denominator, then `ρ` is a root of
`evenPolyDiff k`. -/
theorem aeval_evenPolyDiff_eq_zero_of_div_eq_one (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (evenPolyQ k) ≠ 0)
    (hdiv : Polynomial.aeval ρ (evenPolyP k) / Polynomial.aeval ρ (evenPolyQ k) = 1) :
    Polynomial.aeval ρ (evenPolyDiff k) = 0 := by
  rw [evenPolyDiff_def, map_sub, sub_eq_zero]
  exact (div_eq_one_iff_eq hQ).mp hdiv

/-- Nonvanishing of `aeval ρ (oddPolyQ (k + 1))` from `aeval ρ (oddPolyQ k) ≠ 0` and
nonvanishing of `quadStepMax`'s denominator. -/
theorem aeval_oddPolyQ_succ_ne_zero (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (oddPolyQ k) ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (oddPolyP k) /
        Polynomial.aeval ρ (oddPolyQ k)) - 1 ≠ 0) :
    Polynomial.aeval ρ (oddPolyQ (k + 1)) ≠ 0 :=
  aeval_polyRecPair_snd_succ_ne_zero Polynomial.X 2 k hQ hD

/-- Positivity of `aeval ρ (oddPolyQ (k + 1))` when `1 < ρ`, `0 < aeval ρ (oddPolyQ k)`, and
`aeval ρ (oddPolyP k) / aeval ρ (oddPolyQ k) ≤ 1`. -/
theorem aeval_oddPolyQ_succ_pos (k : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (hQ : 0 < Polynomial.aeval ρ (oddPolyQ k))
    (hg : Polynomial.aeval ρ (oddPolyP k) / Polynomial.aeval ρ (oddPolyQ k) ≤ 1) :
    0 < Polynomial.aeval ρ (oddPolyQ (k + 1)) :=
  aeval_polyRecPair_snd_succ_pos Polynomial.X 2 k hρ hQ hg

/-- Applying `quadStepMax ρ` to `P'_k(ρ) / Q'_k(ρ)` yields `P'_{k+1}(ρ) / Q'_{k+1}(ρ)` for the
odd-degree sequence. -/
theorem quadStepMax_oddPoly_div (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (oddPolyQ k) ≠ 0)
    (hD : 2 * ρ * (2 - Polynomial.aeval ρ (oddPolyP k) /
        Polynomial.aeval ρ (oddPolyQ k)) - 1 ≠ 0) :
    quadStepMax ρ (Polynomial.aeval ρ (oddPolyP k) / Polynomial.aeval ρ (oddPolyQ k)) =
      Polynomial.aeval ρ (oddPolyP (k + 1)) / Polynomial.aeval ρ (oddPolyQ (k + 1)) :=
  quadStepMax_polyRecPair_div Polynomial.X 2 k hQ hD

/-- If `oddPolyP k (ρ) / oddPolyQ k (ρ) = 1` with nonzero denominator, then `ρ` is a root of
`oddPolyDiff k`. -/
theorem aeval_oddPolyDiff_eq_zero_of_div_eq_one (k : ℕ) {ρ : ℝ}
    (hQ : Polynomial.aeval ρ (oddPolyQ k) ≠ 0)
    (hdiv : Polynomial.aeval ρ (oddPolyP k) / Polynomial.aeval ρ (oddPolyQ k) = 1) :
    Polynomial.aeval ρ (oddPolyDiff k) = 0 := by
  rw [oddPolyDiff_def, map_sub, sub_eq_zero]
  exact (div_eq_one_iff_eq hQ).mp hdiv

end QuadraticStep

end Papers.arxiv_2210_12888
