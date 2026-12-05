module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.SingularPoints

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump Conditions, Jump Polynomial, and Rational Frequency Formula

This module formalizes the elimination core of Section 4.1 (`(J1)`–`(J2)` and `(Sol1)`–`(Sol2)`) of
Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`).

We define the vertical-tangency jump conditions `(J1)`–`(J2)` (`IsJumpPoint`) and physical
steady-state jump points (`IsPhysicalJumpPoint`), prove automatic physical realizability of every
real solution of `f(Ω, A₀) = 0` when `γ > 0, F ≠ 0, F₀ > 0`, define the degree-`21` jump manifold
polynomial `J(A₀; γ, ζ, F, F₀)` (`jumpPolyA0`, `jumpFn`, Table 2, `(Sol1)`) with its exact 4-term
factored form (`jumpFn_eq_factored`), and establish the full algebraic equivalence
`(J1)`–`(J2)` ↔ `(Sol1)`–`(Sol2)` (`isJumpPoint_iff_jumpFn_and_sol2`) together with nonvanishing
of `jumpFreqDen` and `jumpFreqSq` at every real root of `J`.

## Main declarations

* `Papers.arxiv_2203_05017.IsJumpPoint`, `Papers.arxiv_2203_05017.IsPhysicalJumpPoint`:
  vertical-tangency jump conditions `(J1)`–`(J2)` and physical steady-state realizability, with
  automatic positivity `Papers.arxiv_2203_05017.pos_and_cube_lt_of_steadyFn_eq_zero` and
  `Papers.arxiv_2203_05017.exists_pos_isPhysicalJumpPoint_iff_isJumpPoint`.
* `Papers.arxiv_2203_05017.jumpPolyA0`, `Papers.arxiv_2203_05017.jumpFn`:
  degree-`21` jump polynomial `J(A₀; γ, ζ, F, F₀)` (`(Sol1)`, Table 2), verified against all
  Table 2 coefficients and proved equal to its 4-term factored form
  `Papers.arxiv_2203_05017.jumpFn_eq_factored`.
* `Papers.arxiv_2203_05017.jumpFreqNum`, `Papers.arxiv_2203_05017.jumpFreqDen`,
  `Papers.arxiv_2203_05017.jumpFreqSq`:
  rational frequency formula `(Sol2)`, full algebraic equivalence
  `Papers.arxiv_2203_05017.isJumpPoint_iff_jumpFn_and_sol2`, and root nondegeneracy lemmas
  `Papers.arxiv_2203_05017.jumpFreqDen_ne_zero_of_jumpFn_eq_zero` and
  `Papers.arxiv_2203_05017.jumpFreqSq_ne_zero_of_jumpFn_eq_zero`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Section 4.1,  (`(J1)`–`(J2)`): `Papers.arxiv_2203_05017.IsJumpPoint`,
    `Papers.arxiv_2203_05017.IsPhysicalJumpPoint`.
  - Section 4.1, , Table 2:
    `Papers.arxiv_2203_05017.jumpPolyA0`, `Papers.arxiv_2203_05017.jumpFn`,
    `Papers.arxiv_2203_05017.jumpFn_eq_factored`.
  - Section 4.1, : `Papers.arxiv_2203_05017.jumpFreqNum`,
    `Papers.arxiv_2203_05017.jumpFreqDen`, `Papers.arxiv_2203_05017.jumpFreqSq`,
    `Papers.arxiv_2203_05017.isJumpPoint_iff_jumpFn_and_sol2`.

## Formalization Notes

None in this module (see `JumpProjection` for the projected locus `𝒥_⊥` analysis).
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Jump Conditions `(J1)`–`(J2)` and Physical Realizability -/

/-- Vertical-tangency jump conditions `(J1)`–`(J2)`:
`f(Ω, A₀; γ, ζ, F, F₀) = 0` and `∂f/∂A₀(Ω, A₀; γ, ζ, F, F₀) = 0`. -/
def IsJumpPoint (Ω A₀ γ ζ F F₀ : ℝ) : Prop :=
  steadyFn Ω A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0

/-- Definitional expansion of `Papers.arxiv_2203_05017.IsJumpPoint`. -/
theorem isJumpPoint_def (Ω A₀ γ ζ F F₀ : ℝ) :
    IsJumpPoint Ω A₀ γ ζ F F₀ =
      (steadyFn Ω A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0) := by
  rfl

@[simp, grind =]
theorem isJumpPoint_iff (Ω A₀ γ ζ F F₀ : ℝ) :
    IsJumpPoint Ω A₀ γ ζ F F₀ ↔
      steadyFn Ω A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0 := by
  rfl

/-- Physical jump point `(Ω, A₀, A₁)` solving the steady-state implicit system `(1d)`–`(1e)`
together with the vertical-tangency jump condition `(J2)`. -/
def IsPhysicalJumpPoint (Ω A₀ A₁ γ ζ F F₀ : ℝ) : Prop :=
  ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0

/-- Definitional expansion of `Papers.arxiv_2203_05017.IsPhysicalJumpPoint`. -/
theorem isPhysicalJumpPoint_def (Ω A₀ A₁ γ ζ F F₀ : ℝ) :
    IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀ =
      (ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0) := by
  rfl

@[simp, grind =]
theorem isPhysicalJumpPoint_iff (Ω A₀ A₁ γ ζ F F₀ : ℝ) :
    IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀ ↔
      ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀ ∧ deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0 := by
  rfl

/-- Every physical jump point `(Ω, A₀, A₁)` induces a jump point `(Ω, A₀)`. -/
theorem IsPhysicalJumpPoint.isJumpPoint {Ω A₀ A₁ γ ζ F F₀ : ℝ}
    (h : IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀) :
    IsJumpPoint Ω A₀ γ ζ F F₀ := by
  rw [isPhysicalJumpPoint_iff] at h
  exact ⟨steadyFn_eq_zero_of_implicitSteadyState h.1, h.2⟩

/-- For `γ ≠ 0` and `A₀ ≠ 0`, a jump point `(Ω, A₀)` lifts to a physical steady-state jump point
`(Ω, A₀, A₁)` if and only if `(F₀ - γ A₀^3) / (γ A₀) ≥ 0` (so `A₁^2 ≥ 0`). -/
theorem exists_isPhysicalJumpPoint_iff {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hA0 : A₀ ≠ 0) (hnonneg : 0 ≤ (F₀ - γ * A₀ ^ 3) / (γ * A₀)) :
    (∃ A₁ : ℝ, IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀) ↔ IsJumpPoint Ω A₀ γ ζ F F₀ := by
  constructor
  · rintro ⟨A₁, h⟩
    exact h.isJumpPoint
  · intro hj
    rw [isJumpPoint_iff] at hj
    obtain ⟨A₁, himp⟩ :=
      (exists_implicitSteadyState_iff_steadyFn_eq_zero hγ hA0 hnonneg).mpr hj.1
    exact ⟨A₁, by rw [isPhysicalJumpPoint_iff]; exact ⟨himp, hj.2⟩⟩

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, no steady-state solution `f = 0` can have `A₀ ≤ 0`. -/
theorem steadyFn_neg_of_nonpos {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) (hA0 : A₀ ≤ 0) :
    steadyFn Ω A₀ γ ζ F F₀ < 0 := by
  rw [steadyFn_eq_factored]
  have hA0_3 : A₀ ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) hA0
  have hfac1 : γ * A₀ ^ 3 - F₀ < 0 := by
    have : γ * A₀ ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le hA0_3
    linarith
  have hfac2 : 0 ≤ (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2 := by
    positivity
  have htail : 6 * γ * F ^ 2 * A₀ ^ 3 ≤ 0 := by
    have : 0 ≤ 6 * γ * F ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this hA0_3
  by_cases hz : (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 +
      16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2 = 0
  · rw [hz, mul_zero, zero_add]
    have hA0_neg : A₀ < 0 := by
      rcases hA0.eq_or_lt with rfl | hlt
      · exfalso
        have hsq1 : (5 * γ * (0 : ℝ) ^ 3 - 2 * 0 * Ω ^ 2 + F₀) ^ 2 = 0 := by linarith
        have hsq0 : 5 * γ * (0 : ℝ) ^ 3 - 2 * 0 * Ω ^ 2 + F₀ = 0 := sq_eq_zero_iff.mp hsq1
        linarith
      · exact hlt
    have h3 : A₀ ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hA0_neg
    have h6pos : 0 < 6 * γ * F ^ 2 := by
      have : 0 < F ^ 2 := sq_pos_of_ne_zero hF
      positivity
    exact mul_neg_of_pos_of_neg h6pos h3
  · have hpos2 : 0 < (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 +
        16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2 :=
      lt_of_le_of_ne hfac2 (Ne.symm hz)
    have hstrict1 : (γ * A₀ ^ 3 - F₀) *
        ((5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hfac1 hpos2
    linarith

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, any steady-state solution `f = 0` has `A₀ > 0`. -/
theorem pos_of_steadyFn_eq_zero {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) (hf : steadyFn Ω A₀ γ ζ F F₀ = 0) :
    0 < A₀ := by
  by_contra! hle
  have := steadyFn_neg_of_nonpos (Ω := Ω) (ζ := ζ) hγ hF hF0 hle
  linarith

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, every solution of `steadyFn Ω A₀ γ ζ F F₀ = 0`
automatically satisfies `0 < A₀` and `γ * A₀ ^ 3 < F₀` (so `A₁^2 > 0`). -/
theorem pos_and_cube_lt_of_steadyFn_eq_zero {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) (hf : steadyFn Ω A₀ γ ζ F F₀ = 0) :
    0 < A₀ ∧ γ * A₀ ^ 3 < F₀ := by
  have hA0 : 0 < A₀ := pos_of_steadyFn_eq_zero hγ hF hF0 hf
  refine ⟨hA0, ?_⟩
  rw [steadyFn_eq_factored] at hf
  have h6 : 0 < 6 * γ * F ^ 2 * A₀ ^ 3 := by
    have : 0 < F ^ 2 := sq_pos_of_ne_zero hF
    positivity
  have hnn : 0 ≤ (5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2 := by
    positivity
  by_contra! hle
  have h1 : 0 ≤ (γ * A₀ ^ 3 - F₀) *
      ((5 * γ * A₀ ^ 3 - 2 * A₀ * Ω ^ 2 + F₀) ^ 2 + 16 * Ω ^ 2 * ζ ^ 2 * A₀ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hle) hnn
  linarith

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, every physical steady-state solution `(Ω, A₀, A₁)`
of `(1d)`–`(1e)` satisfies `0 < A₀` and `γ * A₀^3 < F₀` (hence `A₁ ≠ 0`). -/
theorem pos_and_cube_lt_of_implicitSteadyState {Ω A₀ A₁ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) (h : ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀) :
    0 < A₀ ∧ γ * A₀ ^ 3 < F₀ :=
  pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0 (steadyFn_eq_zero_of_implicitSteadyState h)

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, `steadyFn Ω A₀ γ ζ F F₀ = 0` holds if and only if there
exists a unique positive first-harmonic amplitude `A₁ > 0` solving `(1d)`–`(1e)`. -/
theorem exists_pos_implicitSteadyState_iff_steadyFn_eq_zero {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) :
    (∃ A₁ > 0, ImplicitSteadyState Ω A₀ A₁ γ ζ F F₀) ↔ steadyFn Ω A₀ γ ζ F F₀ = 0 := by
  constructor
  · rintro ⟨A₁, -, h⟩
    exact steadyFn_eq_zero_of_implicitSteadyState h
  · intro hf
    obtain ⟨hA0, hcube⟩ := pos_and_cube_lt_of_steadyFn_eq_zero hγ hF hF0 hf
    have hpos : 0 < (F₀ - γ * A₀ ^ 3) / (γ * A₀) :=
      div_pos (sub_pos.mpr hcube) (mul_pos hγ hA0)
    obtain ⟨A₁, himp⟩ :=
      (exists_implicitSteadyState_iff_steadyFn_eq_zero hγ.ne' hA0.ne' hpos.le).mpr hf
    have hA1_ne : A₁ ≠ 0 := by
      rintro rfl
      have h1e := (implicitSteadyState_iff .. |>.mp himp).2
      rw [eq1e_def] at h1e
      linarith
    rcases lt_or_gt_of_ne hA1_ne with hneg | hgt
    · refine ⟨-A₁, neg_pos.mpr hneg, ?_⟩
      rw [implicitSteadyState_iff, eq1d_iff, eq1e_iff] at himp ⊢
      refine ⟨?_, ?_⟩ <;> linarith [himp.1, himp.2, sq_abs A₁]
    · exact ⟨A₁, hgt, himp⟩

/-- When `γ > 0`, `F ≠ 0`, and `F₀ > 0`, every vertical-tangency jump point `(Ω, A₀)` lifts to a
physical jump point with `A₁ > 0`, and conversely. -/
theorem exists_pos_isPhysicalJumpPoint_iff_isJumpPoint {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) :
    (∃ A₁ > 0, IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀) ↔ IsJumpPoint Ω A₀ γ ζ F F₀ := by
  constructor
  · rintro ⟨A₁, -, h⟩
    exact h.isJumpPoint
  · intro hj
    rw [isJumpPoint_iff] at hj
    obtain ⟨A₁, hA1, himp⟩ :=
      (exists_pos_implicitSteadyState_iff_steadyFn_eq_zero hγ hF hF0).mpr hj.1
    exact ⟨A₁, hA1, by rw [isPhysicalJumpPoint_iff]; exact ⟨himp, hj.2⟩⟩

/-! ### 2. Jump Manifold Polynomial `J(A₀)` (`(Sol1)`, Table 2) -/

/-- Degree-`21` jump manifold polynomial `J(·; γ, ζ, F, F₀)` from Eq. `(Sol1)` and Table 2. -/
noncomputable def jumpPolyA0 (γ ζ F F₀ : ℝ) : Polynomial ℝ :=
  C (4000 * γ ^ 7 * ζ ^ 2) * X ^ 21 +
    C (-16000 * γ ^ 6 * ζ ^ 2 * F₀) * X ^ 18 +
    C (600 * F ^ 2 * γ ^ 6) * X ^ 17 +
    C (23880 * γ ^ 5 * ζ ^ 2 * F₀ ^ 2 - 480 * F ^ 2 * γ ^ 5 * ζ ^ 2) * X ^ 15 +
    C (-1920 * F ^ 2 * γ ^ 5 * F₀) * X ^ 14 +
    C (768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * F₀ - 15512 * γ ^ 4 * ζ ^ 2 * F₀ ^ 3) * X ^ 12 +
    C (36 * F ^ 4 * γ ^ 4 + 2166 * F ^ 2 * γ ^ 4 * F₀ ^ 2) * X ^ 11 +
    C (3248 * γ ^ 3 * ζ ^ 2 * F₀ ^ 4 - 72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * F₀ ^ 2) * X ^ 9 +
    C (36 * F ^ 4 * γ ^ 3 * F₀ - 978 * F ^ 2 * γ ^ 3 * F₀ ^ 3) * X ^ 8 +
    C (528 * γ ^ 2 * ζ ^ 2 * F₀ ^ 5 - 240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * F₀ ^ 3) * X ^ 6 +
    C (9 * F ^ 4 * γ ^ 2 * F₀ ^ 2 + 138 * F ^ 2 * γ ^ 2 * F₀ ^ 4) * X ^ 5 +
    C (24 * F ^ 2 * γ * ζ ^ 2 * F₀ ^ 4 - 152 * γ * ζ ^ 2 * F₀ ^ 6) * X ^ 3 +
    C (-6 * F ^ 2 * γ * F₀ ^ 5) * X ^ 2 +
    C (8 * ζ ^ 2 * F₀ ^ 7)

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpPolyA0`. -/
theorem jumpPolyA0_def (γ ζ F F₀ : ℝ) :
    jumpPolyA0 γ ζ F F₀ =
      C (4000 * γ ^ 7 * ζ ^ 2) * X ^ 21 +
        C (-16000 * γ ^ 6 * ζ ^ 2 * F₀) * X ^ 18 +
        C (600 * F ^ 2 * γ ^ 6) * X ^ 17 +
        C (23880 * γ ^ 5 * ζ ^ 2 * F₀ ^ 2 - 480 * F ^ 2 * γ ^ 5 * ζ ^ 2) * X ^ 15 +
        C (-1920 * F ^ 2 * γ ^ 5 * F₀) * X ^ 14 +
        C (768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * F₀ - 15512 * γ ^ 4 * ζ ^ 2 * F₀ ^ 3) * X ^ 12 +
        C (36 * F ^ 4 * γ ^ 4 + 2166 * F ^ 2 * γ ^ 4 * F₀ ^ 2) * X ^ 11 +
        C (3248 * γ ^ 3 * ζ ^ 2 * F₀ ^ 4 - 72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * F₀ ^ 2) * X ^ 9 +
        C (36 * F ^ 4 * γ ^ 3 * F₀ - 978 * F ^ 2 * γ ^ 3 * F₀ ^ 3) * X ^ 8 +
        C (528 * γ ^ 2 * ζ ^ 2 * F₀ ^ 5 - 240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * F₀ ^ 3) * X ^ 6 +
        C (9 * F ^ 4 * γ ^ 2 * F₀ ^ 2 + 138 * F ^ 2 * γ ^ 2 * F₀ ^ 4) * X ^ 5 +
        C (24 * F ^ 2 * γ * ζ ^ 2 * F₀ ^ 4 - 152 * γ * ζ ^ 2 * F₀ ^ 6) * X ^ 3 +
        C (-6 * F ^ 2 * γ * F₀ ^ 5) * X ^ 2 +
        C (8 * ζ ^ 2 * F₀ ^ 7) := by
  rfl

/-- Evaluation `J(A₀; γ, ζ, F, F₀)` of `jumpPolyA0` at `A₀`. -/
noncomputable def jumpFn (A₀ γ ζ F F₀ : ℝ) : ℝ :=
  (jumpPolyA0 γ ζ F F₀).eval A₀

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpFn`. -/
theorem jumpFn_def (A₀ γ ζ F F₀ : ℝ) :
    jumpFn A₀ γ ζ F F₀ = (jumpPolyA0 γ ζ F F₀).eval A₀ := by
  rfl

/-- Coefficient `a₀ = 8 ζ² F₀⁷` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_zero (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 0 = 8 * ζ ^ 2 * F₀ ^ 7 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₂ = -6 F² γ F₀⁵` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_two (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 2 = -6 * F ^ 2 * γ * F₀ ^ 5 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₃ = 24 F² γ ζ² F₀⁴ - 152 γ ζ² F₀⁶` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_three (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 3 = 24 * F ^ 2 * γ * ζ ^ 2 * F₀ ^ 4 - 152 * γ * ζ ^ 2 * F₀ ^ 6 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₅ = 9 F⁴ γ² F₀² + 138 F² γ² F₀⁴` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_five (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 5 = 9 * F ^ 4 * γ ^ 2 * F₀ ^ 2 + 138 * F ^ 2 * γ ^ 2 * F₀ ^ 4 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₆ = 528 γ² ζ² F₀⁵ - 240 F² γ² ζ² F₀³` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_six (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 6 =
      528 * γ ^ 2 * ζ ^ 2 * F₀ ^ 5 - 240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * F₀ ^ 3 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₈ = 36 F⁴ γ³ F₀ - 978 F² γ³ F₀³` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_eight (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 8 = 36 * F ^ 4 * γ ^ 3 * F₀ - 978 * F ^ 2 * γ ^ 3 * F₀ ^ 3 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₉ = 3248 γ³ ζ² F₀⁴ - 72 F² γ³ ζ² F₀²` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_nine (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 9 =
      3248 * γ ^ 3 * ζ ^ 2 * F₀ ^ 4 - 72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * F₀ ^ 2 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₁ = 36 F⁴ γ⁴ + 2166 F² γ⁴ F₀²` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_eleven (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 11 = 36 * F ^ 4 * γ ^ 4 + 2166 * F ^ 2 * γ ^ 4 * F₀ ^ 2 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₂ = 768 F² γ⁴ ζ² F₀ - 15512 γ⁴ ζ² F₀³` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_twelve (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 12 =
      768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * F₀ - 15512 * γ ^ 4 * ζ ^ 2 * F₀ ^ 3 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₄ = -1920 F² γ⁵ F₀` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_fourteen (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 14 = -1920 * F ^ 2 * γ ^ 5 * F₀ := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₅ = 23880 γ⁵ ζ² F₀² - 480 F² γ⁵ ζ²` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_fifteen (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 15 =
      23880 * γ ^ 5 * ζ ^ 2 * F₀ ^ 2 - 480 * F ^ 2 * γ ^ 5 * ζ ^ 2 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₇ = 600 F² γ⁶` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_seventeen (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 17 = 600 * F ^ 2 * γ ^ 6 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₁₈ = -16000 γ⁶ ζ² F₀` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_eighteen (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 18 = -16000 * γ ^ 6 * ζ ^ 2 * F₀ := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Coefficient `a₂₁ = 4000 γ⁷ ζ²` of `jumpPolyA0` matching Table 2. -/
theorem coeff_jumpPolyA0_twentyOne (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 21 = 4000 * γ ^ 7 * ζ ^ 2 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- All remaining coefficients (`k ∈ {1, 4, 7, 10, 13, 16, 19, 20}`) of `jumpPolyA0` vanish,
confirming Table 2 lists every non-zero term. -/
theorem coeff_jumpPolyA0_vanishing (γ ζ F F₀ : ℝ) :
    (jumpPolyA0 γ ζ F F₀).coeff 1 = 0 ∧ (jumpPolyA0 γ ζ F F₀).coeff 4 = 0 ∧
      (jumpPolyA0 γ ζ F F₀).coeff 7 = 0 ∧ (jumpPolyA0 γ ζ F F₀).coeff 10 = 0 ∧
      (jumpPolyA0 γ ζ F F₀).coeff 13 = 0 ∧ (jumpPolyA0 γ ζ F F₀).coeff 16 = 0 ∧
      (jumpPolyA0 γ ζ F F₀).coeff 19 = 0 ∧ (jumpPolyA0 γ ζ F F₀).coeff 20 = 0 := by
  simp only [jumpPolyA0_def, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
  norm_num

/-- Whenever `γ ≠ 0` and `ζ ≠ 0`, `jumpPolyA0` has exact `natDegree = 21` and nonzero
leading coefficient `4000 * γ ^ 7 * ζ ^ 2`. -/
theorem natDegree_jumpPolyA0 {γ ζ F F₀ : ℝ} (hγ : γ ≠ 0) (hζ : ζ ≠ 0) :
    (jumpPolyA0 γ ζ F F₀).natDegree = 21 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [jumpPolyA0_def]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [natDegree_C]; norm_num))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)))
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num)
  · rw [coeff_jumpPolyA0_twentyOne]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 hγ)) (pow_ne_zero 2 hζ)

/-- Leading coefficient of `jumpPolyA0` when `γ ≠ 0` and `ζ ≠ 0`. -/
theorem leadingCoeff_jumpPolyA0 {γ ζ F F₀ : ℝ} (hγ : γ ≠ 0) (hζ : ζ ≠ 0) :
    (jumpPolyA0 γ ζ F F₀).leadingCoeff = 4000 * γ ^ 7 * ζ ^ 2 := by
  rw [Polynomial.leadingCoeff, natDegree_jumpPolyA0 hγ hζ, coeff_jumpPolyA0_twentyOne]

/-- Exact 4-term factored representation of `J(A₀; γ, ζ, F, F₀)`:
`8 ζ^2 (γ A₀^3 - F₀)^4 (10 γ A₀^3 - F₀)^2 (5 γ A₀^3 + F₀)`
`+ 6 F^2 γ A₀^2 (γ A₀^3 - F₀)^3 (10 γ A₀^3 - F₀)^2`
`- 24 F^2 γ ζ^2 A₀^3 (γ A₀^3 - F₀)^2 (10 γ A₀^3 - F₀) (2 γ A₀^3 + F₀)`
`+ 9 F^4 γ^2 A₀^5 (2 γ A₀^3 + F₀)^2`. -/
theorem jumpFn_eq_factored (A₀ γ ζ F F₀ : ℝ) :
    jumpFn A₀ γ ζ F F₀ =
      8 * ζ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 4 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 * (5 * γ * A₀ ^ 3 + F₀) +
        6 * F ^ 2 * γ * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 3 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 -
        24 * F ^ 2 * γ * ζ ^ 2 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) ^ 2 * (10 * γ * A₀ ^ 3 - F₀) *
          (2 * γ * A₀ ^ 3 + F₀) +
        9 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * γ * A₀ ^ 3 + F₀) ^ 2 := by
  rw [jumpFn_def, jumpPolyA0_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-! ### 3. Rational Frequency Formula `(Sol2)` and Equivalence `(J1)`–`(J2)` ↔ `(Sol1)`–`(Sol2)` -/

/-- Numerator of the frequency formula `(Sol2)` for `Ω^2`. -/
def jumpFreqNum (A₀ γ F F₀ : ℝ) : ℝ :=
  -50 * γ ^ 4 * A₀ ^ 12 + 95 * γ ^ 3 * F₀ * A₀ ^ 9 +
    (6 * F ^ 2 * γ ^ 2 - 39 * γ ^ 2 * F₀ ^ 2) * A₀ ^ 6 +
    (3 * F ^ 2 * γ * F₀ - 7 * γ * F₀ ^ 3) * A₀ ^ 3 + F₀ ^ 4

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpFreqNum`. -/
theorem jumpFreqNum_def (A₀ γ F F₀ : ℝ) :
    jumpFreqNum A₀ γ F F₀ =
      -50 * γ ^ 4 * A₀ ^ 12 + 95 * γ ^ 3 * F₀ * A₀ ^ 9 +
        (6 * F ^ 2 * γ ^ 2 - 39 * γ ^ 2 * F₀ ^ 2) * A₀ ^ 6 +
        (3 * F ^ 2 * γ * F₀ - 7 * γ * F₀ ^ 3) * A₀ ^ 3 + F₀ ^ 4 := by
  rfl

/-- Denominator of the frequency formula `(Sol2)` for `Ω^2`. -/
def jumpFreqDen (A₀ γ F₀ : ℝ) : ℝ :=
  2 * A₀ * (F₀ - 10 * γ * A₀ ^ 3) * (F₀ - γ * A₀ ^ 3) ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpFreqDen`. -/
theorem jumpFreqDen_def (A₀ γ F₀ : ℝ) :
    jumpFreqDen A₀ γ F₀ = 2 * A₀ * (F₀ - 10 * γ * A₀ ^ 3) * (F₀ - γ * A₀ ^ 3) ^ 2 := by
  rfl

/-- Right-hand side of Eq. `(Sol2)` for `Ω^2`. -/
noncomputable def jumpFreqSq (A₀ γ F F₀ : ℝ) : ℝ :=
  jumpFreqNum A₀ γ F F₀ / jumpFreqDen A₀ γ F₀

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpFreqSq`. -/
theorem jumpFreqSq_def (A₀ γ F F₀ : ℝ) :
    jumpFreqSq A₀ γ F F₀ = jumpFreqNum A₀ γ F F₀ / jumpFreqDen A₀ γ F₀ := by
  rfl

/-- Along `F₀ = 10 γ A₀^3`, the numerator of `(Sol2)` simplifies to `36 F^2 γ^2 A₀^6`. -/
theorem jumpFreqNum_at_ten (A₀ γ F : ℝ) :
    jumpFreqNum A₀ γ F (10 * γ * A₀ ^ 3) = 36 * F ^ 2 * γ ^ 2 * A₀ ^ 6 := by
  rw [jumpFreqNum_def]
  ring

/-- Quadratic coefficient of `Ω^2` in `f`. -/
def fCoeff2 (A₀ γ F₀ : ℝ) : ℝ := 4 * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀)

/-- Definitional expansion of `Papers.arxiv_2203_05017.fCoeff2`. -/
theorem fCoeff2_def (A₀ γ F₀ : ℝ) :
    fCoeff2 A₀ γ F₀ = 4 * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) := by rfl

/-- Linear coefficient of `Ω^2` in `f`. -/
def fCoeff1 (A₀ γ ζ F₀ : ℝ) : ℝ :=
  4 * A₀ * F₀ ^ 2 - 16 * A₀ ^ 2 * ζ ^ 2 * F₀ + 16 * A₀ ^ 4 * γ * F₀ +
    16 * A₀ ^ 5 * ζ ^ 2 * γ - 20 * A₀ ^ 7 * γ ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.fCoeff1`. -/
theorem fCoeff1_def (A₀ γ ζ F₀ : ℝ) :
    fCoeff1 A₀ γ ζ F₀ =
      4 * A₀ * F₀ ^ 2 - 16 * A₀ ^ 2 * ζ ^ 2 * F₀ + 16 * A₀ ^ 4 * γ * F₀ +
        16 * A₀ ^ 5 * ζ ^ 2 * γ - 20 * A₀ ^ 7 * γ ^ 2 := by rfl

/-- Constant coefficient in `Ω^2` of `f`. -/
def fCoeff0 (A₀ γ F F₀ : ℝ) : ℝ :=
  -F₀ ^ 3 - 9 * A₀ ^ 3 * γ * F₀ ^ 2 + 6 * A₀ ^ 3 * γ * F ^ 2 -
    15 * A₀ ^ 6 * γ ^ 2 * F₀ + 25 * A₀ ^ 9 * γ ^ 3

/-- Definitional expansion of `Papers.arxiv_2203_05017.fCoeff0`. -/
theorem fCoeff0_def (A₀ γ F F₀ : ℝ) :
    fCoeff0 A₀ γ F F₀ =
      -F₀ ^ 3 - 9 * A₀ ^ 3 * γ * F₀ ^ 2 + 6 * A₀ ^ 3 * γ * F ^ 2 -
        15 * A₀ ^ 6 * γ ^ 2 * F₀ + 25 * A₀ ^ 9 * γ ^ 3 := by rfl

/-- Quadratic coefficient of `Ω^2` in `∂f/∂A₀`. -/
def gCoeff2 (A₀ γ F₀ : ℝ) : ℝ := 4 * A₀ * (5 * γ * A₀ ^ 3 - 2 * F₀)

/-- Definitional expansion of `Papers.arxiv_2203_05017.gCoeff2`. -/
theorem gCoeff2_def (A₀ γ F₀ : ℝ) :
    gCoeff2 A₀ γ F₀ = 4 * A₀ * (5 * γ * A₀ ^ 3 - 2 * F₀) := by rfl

/-- Linear coefficient of `Ω^2` in `∂f/∂A₀`. -/
def gCoeff1 (A₀ γ ζ F₀ : ℝ) : ℝ :=
  4 * F₀ ^ 2 - 32 * A₀ * ζ ^ 2 * F₀ + 64 * A₀ ^ 3 * γ * F₀ +
    80 * A₀ ^ 4 * ζ ^ 2 * γ - 140 * A₀ ^ 6 * γ ^ 2

/-- Definitional expansion of `Papers.arxiv_2203_05017.gCoeff1`. -/
theorem gCoeff1_def (A₀ γ ζ F₀ : ℝ) :
    gCoeff1 A₀ γ ζ F₀ =
      4 * F₀ ^ 2 - 32 * A₀ * ζ ^ 2 * F₀ + 64 * A₀ ^ 3 * γ * F₀ +
        80 * A₀ ^ 4 * ζ ^ 2 * γ - 140 * A₀ ^ 6 * γ ^ 2 := by rfl

/-- Constant coefficient in `Ω^2` of `∂f/∂A₀`. -/
def gCoeff0 (A₀ γ F F₀ : ℝ) : ℝ :=
  -27 * A₀ ^ 2 * γ * F₀ ^ 2 + 18 * A₀ ^ 2 * γ * F ^ 2 -
    90 * A₀ ^ 5 * γ ^ 2 * F₀ + 225 * A₀ ^ 8 * γ ^ 3

/-- Definitional expansion of `Papers.arxiv_2203_05017.gCoeff0`. -/
theorem gCoeff0_def (A₀ γ F F₀ : ℝ) :
    gCoeff0 A₀ γ F F₀ =
      -27 * A₀ ^ 2 * γ * F₀ ^ 2 + 18 * A₀ ^ 2 * γ * F ^ 2 -
        90 * A₀ ^ 5 * γ ^ 2 * F₀ + 225 * A₀ ^ 8 * γ ^ 3 := by rfl

private lemma steadyFn_as_quad (Ω A₀ γ ζ F F₀ : ℝ) :
    steadyFn Ω A₀ γ ζ F F₀ =
      fCoeff2 A₀ γ F₀ * (Ω ^ 2) ^ 2 + fCoeff1 A₀ γ ζ F₀ * Ω ^ 2 + fCoeff0 A₀ γ F F₀ := by
  rw [steadyFn_eq_factored, fCoeff2_def, fCoeff1_def, fCoeff0_def]
  ring

private lemma deriv_A0_as_quad (Ω A₀ γ ζ F F₀ : ℝ) :
    deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ =
      gCoeff2 A₀ γ F₀ * (Ω ^ 2) ^ 2 + gCoeff1 A₀ γ ζ F₀ * Ω ^ 2 + gCoeff0 A₀ γ F F₀ := by
  rw [deriv_steadyFn_A0_eq_factored, gCoeff2_def, gCoeff1_def, gCoeff0_def]
  ring

/-- Linear elimination of `Ω^4` between `(J1)` and `(J2)` yields
`8 A₀ (jumpFreqNum - jumpFreqDen * Ω^2)`. -/
theorem steadyFn_and_deriv_elim_freq (Ω A₀ γ ζ F F₀ : ℝ) :
    gCoeff2 A₀ γ F₀ * steadyFn Ω A₀ γ ζ F F₀ -
        fCoeff2 A₀ γ F₀ * deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ =
      8 * A₀ * (jumpFreqNum A₀ γ F F₀ - jumpFreqDen A₀ γ F₀ * Ω ^ 2) := by
  rw [steadyFn_as_quad, deriv_A0_as_quad, fCoeff2_def, fCoeff1_def, fCoeff0_def,
    gCoeff2_def, gCoeff1_def, gCoeff0_def, jumpFreqNum_def, jumpFreqDen_def]
  ring

/-- Exact `2 × 2` resultant identity connecting the quadratic coefficients in `Ω^2` of `(J1)`
and `(J2)` to `64 * A₀^3 * jumpFn A₀ γ ζ F F₀`. -/
theorem jumpResultant_identity (A₀ γ ζ F F₀ : ℝ) :
    (fCoeff2 A₀ γ F₀ * gCoeff0 A₀ γ F F₀ - gCoeff2 A₀ γ F₀ * fCoeff0 A₀ γ F F₀) ^ 2 -
        (fCoeff2 A₀ γ F₀ * gCoeff1 A₀ γ ζ F₀ - gCoeff2 A₀ γ F₀ * fCoeff1 A₀ γ ζ F₀) *
          (fCoeff1 A₀ γ ζ F₀ * gCoeff0 A₀ γ F F₀ - gCoeff1 A₀ γ ζ F₀ * fCoeff0 A₀ γ F F₀) =
      64 * A₀ ^ 3 * jumpFn A₀ γ ζ F F₀ := by
  rw [jumpFn_eq_factored, fCoeff2_def, fCoeff1_def, fCoeff0_def,
    gCoeff2_def, gCoeff1_def, gCoeff0_def]
  ring

/-- Evaluating the quadratic `(J1)` at `Ω^2 = jumpFreqNum / jumpFreqDen` (cleared of
denominators) yields `4 * A₀^3 * (γ * A₀^3 - F₀) * jumpFn A₀ γ ζ F F₀`. -/
theorem steadyFn_at_sol2_identity (A₀ γ ζ F F₀ : ℝ) :
    fCoeff2 A₀ γ F₀ * jumpFreqNum A₀ γ F F₀ ^ 2 +
        fCoeff1 A₀ γ ζ F₀ * jumpFreqNum A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ +
        fCoeff0 A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2 =
      4 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) * jumpFn A₀ γ ζ F F₀ := by
  rw [jumpFn_eq_factored, fCoeff2_def, fCoeff1_def, fCoeff0_def, jumpFreqNum_def, jumpFreqDen_def]
  ring

/-- Full algebraic equivalence between the vertical-tangency jump conditions `(J1)`–`(J2)` and
the jump-manifold / frequency system `(Sol1)`–`(Sol2)` when `γ ≠ 0, F ≠ 0, F₀ ≠ 0`. -/
theorem isJumpPoint_iff_jumpFn_and_sol2 {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0) :
    IsJumpPoint Ω A₀ γ ζ F F₀ ↔
      jumpFn A₀ γ ζ F F₀ = 0 ∧
        jumpFreqDen A₀ γ F₀ ≠ 0 ∧
        Ω ^ 2 = jumpFreqSq A₀ γ F F₀ := by
  constructor
  · intro hj
    rw [isJumpPoint_iff] at hj
    rcases hj with ⟨hf, hdf⟩
    have hA0 : A₀ ≠ 0 := by
      rintro rfl
      rw [steadyFn_eq_factored] at hf
      have : F₀ ^ 3 = 0 := by linarith
      exact hF0 ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp this)
    have hF0_1 : F₀ - γ * A₀ ^ 3 ≠ 0 := by
      intro heq
      have h1 : γ * A₀ ^ 3 = F₀ := by linarith
      rw [steadyFn_eq_factored, h1] at hf
      have h6 : 6 * γ * F ^ 2 * A₀ ^ 3 = 0 := by linarith
      have hne : 6 * γ * F ^ 2 * A₀ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hF))
          (pow_ne_zero 3 hA0)
      exact hne h6
    have helim := steadyFn_and_deriv_elim_freq Ω A₀ γ ζ F F₀
    rw [hf, hdf] at helim
    have helim0 : 8 * A₀ * (jumpFreqNum A₀ γ F F₀ - jumpFreqDen A₀ γ F₀ * Ω ^ 2) = 0 := by
      linarith
    have hnum_den : jumpFreqNum A₀ γ F F₀ - jumpFreqDen A₀ γ F₀ * Ω ^ 2 = 0 :=
      (mul_eq_zero.mp helim0).resolve_left (mul_ne_zero (by norm_num) hA0)
    have hF0_10 : F₀ - 10 * γ * A₀ ^ 3 ≠ 0 := by
      intro heq
      have h10 : F₀ = 10 * γ * A₀ ^ 3 := by linarith
      have hden0 : jumpFreqDen A₀ γ F₀ = 0 := by
        rw [jumpFreqDen_def, heq]
        ring
      rw [hden0, zero_mul, sub_zero] at hnum_den
      rw [h10, jumpFreqNum_at_ten] at hnum_den
      have hne : 36 * F ^ 2 * γ ^ 2 * A₀ ^ 6 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hF))
          (pow_ne_zero 2 hγ)) (pow_ne_zero 6 hA0)
      exact hne hnum_den
    have hden_ne : jumpFreqDen A₀ γ F₀ ≠ 0 := by
      rw [jumpFreqDen_def]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA0) hF0_10)
        (pow_ne_zero 2 hF0_1)
    have hsol2 : Ω ^ 2 = jumpFreqSq A₀ γ F F₀ := by
      rw [jumpFreqSq_def, eq_div_iff hden_ne]
      linarith
    have hf_q : fCoeff2 A₀ γ F₀ * (Ω ^ 2) ^ 2 + fCoeff1 A₀ γ ζ F₀ * Ω ^ 2 +
        fCoeff0 A₀ γ F F₀ = 0 := by
      rw [← steadyFn_as_quad]
      exact hf
    have hdf_q : gCoeff2 A₀ γ F₀ * (Ω ^ 2) ^ 2 + gCoeff1 A₀ γ ζ F₀ * Ω ^ 2 +
        gCoeff0 A₀ γ F F₀ = 0 := by
      rw [← deriv_A0_as_quad]
      exact hdf
    have hres0 :
        (fCoeff2 A₀ γ F₀ * gCoeff0 A₀ γ F F₀ - gCoeff2 A₀ γ F₀ * fCoeff0 A₀ γ F F₀) ^ 2 -
          (fCoeff2 A₀ γ F₀ * gCoeff1 A₀ γ ζ F₀ - gCoeff2 A₀ γ F₀ * fCoeff1 A₀ γ ζ F₀) *
            (fCoeff1 A₀ γ ζ F₀ * gCoeff0 A₀ γ F F₀ -
              gCoeff1 A₀ γ ζ F₀ * fCoeff0 A₀ γ F F₀) = 0 := by
      set a₂ := fCoeff2 A₀ γ F₀
      set a₁ := fCoeff1 A₀ γ ζ F₀
      set a₀ := fCoeff0 A₀ γ F F₀
      set b₂ := gCoeff2 A₀ γ F₀
      set b₁ := gCoeff1 A₀ γ ζ F₀
      set b₀ := gCoeff0 A₀ γ F F₀
      set x := Ω ^ 2
      have eq1 : (b₂ * a₁ - a₂ * b₁) * x + (b₂ * a₀ - a₂ * b₀) = 0 := by
        calc
          (b₂ * a₁ - a₂ * b₁) * x + (b₂ * a₀ - a₂ * b₀)
              = b₂ * (a₂ * x ^ 2 + a₁ * x + a₀) - a₂ * (b₂ * x ^ 2 + b₁ * x + b₀) := by ring
          _ = 0 := by rw [hf_q, hdf_q]; ring
      have eq2 : (b₂ * a₀ - a₂ * b₀) * x + (b₁ * a₀ - a₁ * b₀) = 0 := by
        calc
          (b₂ * a₀ - a₂ * b₀) * x + (b₁ * a₀ - a₁ * b₀)
              = (b₂ * x + b₁) * (a₂ * x ^ 2 + a₁ * x + a₀) -
                  (a₂ * x + a₁) * (b₂ * x ^ 2 + b₁ * x + b₀) := by ring
          _ = 0 := by rw [hf_q, hdf_q]; ring
      calc
        (a₂ * b₀ - b₂ * a₀) ^ 2 - (a₂ * b₁ - b₂ * a₁) * (a₁ * b₀ - b₁ * a₀)
            = -(a₂ * b₀ - b₂ * a₀) * ((b₂ * a₁ - a₂ * b₁) * x + (b₂ * a₀ - a₂ * b₀)) +
                (a₂ * b₁ - b₂ * a₁) * ((b₂ * a₀ - a₂ * b₀) * x + (b₁ * a₀ - a₁ * b₀)) := by ring
        _ = 0 := by rw [eq1, eq2]; ring
    rw [jumpResultant_identity] at hres0
    have hJ : jumpFn A₀ γ ζ F F₀ = 0 :=
      (mul_eq_zero.mp hres0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA0))
    exact ⟨hJ, hden_ne, hsol2⟩
  · rintro ⟨hJ, hden_ne, hsol2⟩
    have hA0 : A₀ ≠ 0 := by
      intro h0
      rw [jumpFreqDen_def, h0] at hden_ne
      exact hden_ne (by ring)
    have hF0_1 : γ * A₀ ^ 3 - F₀ ≠ 0 := by
      intro h0
      have h1 : F₀ - γ * A₀ ^ 3 = 0 := by linarith
      rw [jumpFreqDen_def, h1] at hden_ne
      exact hden_ne (by ring)
    have hnum_eq : jumpFreqNum A₀ γ F F₀ = jumpFreqDen A₀ γ F₀ * Ω ^ 2 := by
      rw [jumpFreqSq_def] at hsol2
      field_simp [hden_ne] at hsol2
      linarith
    have hf_mul : steadyFn Ω A₀ γ ζ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2 = 0 := by
      calc
        steadyFn Ω A₀ γ ζ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2
            = (fCoeff2 A₀ γ F₀ * (Ω ^ 2) ^ 2 + fCoeff1 A₀ γ ζ F₀ * Ω ^ 2 +
                fCoeff0 A₀ γ F F₀) * jumpFreqDen A₀ γ F₀ ^ 2 := by rw [steadyFn_as_quad]
        _ = fCoeff2 A₀ γ F₀ * (jumpFreqDen A₀ γ F₀ * Ω ^ 2) ^ 2 +
              fCoeff1 A₀ γ ζ F₀ * (jumpFreqDen A₀ γ F₀ * Ω ^ 2) * jumpFreqDen A₀ γ F₀ +
              fCoeff0 A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2 := by ring
        _ = fCoeff2 A₀ γ F₀ * jumpFreqNum A₀ γ F F₀ ^ 2 +
              fCoeff1 A₀ γ ζ F₀ * jumpFreqNum A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ +
              fCoeff0 A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2 := by rw [← hnum_eq]
        _ = 4 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) * jumpFn A₀ γ ζ F F₀ := steadyFn_at_sol2_identity ..
        _ = 0 := by rw [hJ, mul_zero]
    have hf : steadyFn Ω A₀ γ ζ F F₀ = 0 :=
      (mul_eq_zero.mp hf_mul).resolve_right (pow_ne_zero 2 hden_ne)
    have helim := steadyFn_and_deriv_elim_freq Ω A₀ γ ζ F F₀
    rw [hf, mul_zero, zero_sub, hnum_eq, sub_self, mul_zero] at helim
    have hf2_ne : fCoeff2 A₀ γ F₀ ≠ 0 := by
      rw [fCoeff2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA0)) hF0_1
    have hdf : deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0 := by
      have hprod : fCoeff2 A₀ γ F₀ * deriv (fun a ↦ steadyFn Ω a γ ζ F F₀) A₀ = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hf2_ne
    rw [isJumpPoint_iff]
    exact ⟨hf, hdf⟩

/-- Whenever `γ ≠ 0, ζ ≠ 0, F ≠ 0, F₀ ≠ 0`, every real root `A₀` of `J(A₀; γ, ζ, F, F₀) = 0`
automatically has nonvanishing denominator `jumpFreqDen A₀ γ F₀ ≠ 0` in Eq. `(Sol2)`. -/
theorem jumpFreqDen_ne_zero_of_jumpFn_eq_zero {A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hζ : ζ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0)
    (hJ : jumpFn A₀ γ ζ F F₀ = 0) :
    jumpFreqDen A₀ γ F₀ ≠ 0 := by
  have hA0 : A₀ ≠ 0 := by
    rintro rfl
    rw [jumpFn_eq_factored] at hJ
    have h0 : 8 * ζ ^ 2 * F₀ ^ 7 = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ)) (pow_ne_zero 7 hF0)) h0
  have h1 : F₀ - γ * A₀ ^ 3 ≠ 0 := by
    intro heq
    have hu : F₀ = γ * A₀ ^ 3 := by linarith
    rw [jumpFn_eq_factored, hu] at hJ
    have h0 : 81 * F ^ 4 * γ ^ 4 * A₀ ^ 11 = 0 := by linear_combination hJ
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 4 hF)) (pow_ne_zero 4 hγ)) (pow_ne_zero 11 hA0)) h0
  have h10 : F₀ - 10 * γ * A₀ ^ 3 ≠ 0 := by
    intro heq
    have hu : F₀ = 10 * γ * A₀ ^ 3 := by linarith
    rw [jumpFn_eq_factored, hu] at hJ
    have h0 : 1296 * F ^ 4 * γ ^ 4 * A₀ ^ 11 = 0 := by linear_combination hJ
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 4 hF)) (pow_ne_zero 4 hγ)) (pow_ne_zero 11 hA0)) h0
  rw [jumpFreqDen_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA0) h10) (pow_ne_zero 2 h1)

/-- Whenever `γ ≠ 0, ζ ≠ 0, F ≠ 0, F₀ ≠ 0`, every real root `A₀` of `J(A₀; γ, ζ, F, F₀) = 0`
has `jumpFreqSq A₀ γ F F₀ ≠ 0` (otherwise `Ω = 0` would produce a real singular point). -/
theorem jumpFreqSq_ne_zero_of_jumpFn_eq_zero {A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hζ : ζ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0)
    (hJ : jumpFn A₀ γ ζ F F₀ = 0) :
    jumpFreqSq A₀ γ F F₀ ≠ 0 := by
  intro hsq0
  have hden := jumpFreqDen_ne_zero_of_jumpFn_eq_zero hγ hζ hF hF0 hJ
  have hj0 : IsJumpPoint 0 A₀ γ ζ F F₀ :=
    (isJumpPoint_iff_jumpFn_and_sol2 hγ hF hF0).mpr ⟨hJ, hden, by rw [hsq0]; ring⟩
  rw [isJumpPoint_iff] at hj0
  exact (steadyFn_and_deriv_A0_degenerate_impossible hγ hF hF0 hj0.1 hj0.2).2.2 rfl

end Papers.arxiv_2203_05017
