module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054 (2022-08-03),
https://arxiv.org/abs/2208.02054.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_02054.Discussion

import PaperLib.Analysis.SpecialFunctions.TrigProducts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Witnesses and Sharp Repairs for `arXiv:2208.02054`

Formal counterexamples on genuine intended-domain objects and sharp repaired statements for the
seven mathematical discrepancies verified in the compiled LaTeX source
`Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`, `2022-08-03`):

1. **Proof of Theorem 1 (`\label{01}`, line 243)**:
   The intermediate inequality `0 < γ₁ < 1` fails at `N = 1` on `X` (`γ₁ = 1`) and at `N = 2` on
   `X - (1 / 3) X^3` (`γ₁ = 4 / 3 > 1`, an exact degree-`3` normalized odd schlicht polynomial).
   Only `0 < γ₁` is needed and true (`erratum_theorem1_gamma1_repaired`).
2. **Proof of Statement B (lines 429--446)**:
   The `Even N` and `Odd N` cases are swapped in the product factorizations of `cos ((N + 1) t)`
   and `cos ((N + 1) t) / (cos (2t) - cos (π / (N + 1)))`, disproved at `N = 2, t = π / 3` and
   `N = 3, t = π / 3` and repaired with parity-matched Gradshteyn--Ryzhik products.
3. **Proof of Statement D, formula for `v'(t)` (line 472)**:
   The outer denominator misses a square (`sin^2 t - sin^2(π / (2N + 2))` vs squared), disproved
   at `N = 3, t = π / 3 ∈ (π / 4, π / 2)` and repaired with the exact squared denominator.
4. **Proof of Statement D, midpoint identity (line 498)**:
   Prints `2 cos^2(π / (2N + 2)) + 1` instead of `+ 1 / 2`, disproved at `N = 2` (`2 ≠ 5 / 2`);
   the exact identity with `+ 1 / 2` still satisfies `≥ 2` for `2 ≤ N`.
5. **Proof of Statement D, Case 1 (lines 540--541)**:
   Asserts `|cos ((N + 1) τ)| (1 + 4 √2 sin^2 τ) ≤ (1 - (N + 1)^2 τ^2 / 2) (1 + 4 √2 τ^2)`
   for odd `N` and `τ ∈ (0, π / (2N + 2)]`, disproved at `N = 3, τ = π / 8` (`0 > RHS`) and
   repaired via the quartic bound `cos θ ≤ 1 - θ^2 / 2 + θ^4 / 24`.
6. **Proof of `\eqref{aux}` (line 637)**:
   Prints `+ (3 / 13824) x^{12}` instead of `+ (1 / 13824) x^{12}`, disproved for every `x ≠ 0`
   (including `x = π / 7`) and repaired identically.
7. **Conjecture 2 (`\label{con2}`, line 724)**:
   States "degree $N$" rather than $T$-symmetric order `N` (degree `(N - 1) T + 1`): at `T = 2`,
   no normalized `2`-symmetric polynomial has exact `natDegree = 2`, and every normalized
   `2`-symmetric schlicht polynomial with `natDegree ≤ 2` equals `X` with Koebe radius `1 ≠ 2 / 3`,
   whereas at order `N = 2` (`degree = 3`) the bound `2 / 3` is sharp.

## Main declarations

* `Papers.arxiv_2208_02054.erratum_theorem1_gamma1_lt_one_false_at_one`,
  `Papers.arxiv_2208_02054.erratum_theorem1_gamma1_lt_one_false_at_two`,
  `Papers.arxiv_2208_02054.erratum_theorem1_gamma1_repaired`.
* `Papers.arxiv_2208_02054.erratum_statementB_even_prod_false`,
  `Papers.arxiv_2208_02054.erratum_statementB_even_quot_false`,
  `Papers.arxiv_2208_02054.erratum_statementB_odd_prod_false`,
  `Papers.arxiv_2208_02054.erratum_statementB_odd_quot_false`,
  `Papers.arxiv_2208_02054.erratum_statementB_cos_prod_repaired`,
  `Papers.arxiv_2208_02054.erratum_statementB_quot_repaired`.
* `Papers.arxiv_2208_02054.erratum_statementD_deriv_false`,
  `Papers.arxiv_2208_02054.erratum_statementD_deriv_repaired`.
* `Papers.arxiv_2208_02054.erratum_statementD_midpoint_identity_false`,
  `Papers.arxiv_2208_02054.erratum_statementD_midpoint_identity_repaired`.
* `Papers.arxiv_2208_02054.erratum_statementD_case1_quad_bound_false`,
  `Papers.arxiv_2208_02054.erratum_statementD_case1_quartic_bound_repaired`.
* `Papers.arxiv_2208_02054.erratum_aux_cube_expansion_false`,
  `Papers.arxiv_2208_02054.erratum_aux_cube_expansion_false_at_pi_div_seven`,
  `Papers.arxiv_2208_02054.erratum_aux_cube_expansion_repaired`.
* `Papers.arxiv_2208_02054.erratum_conjecture2_exact_degree_two_empty`,
  `Papers.arxiv_2208_02054.erratum_conjecture2_deg_le_two_not_sharp`,
  `Papers.arxiv_2208_02054.erratum_conjecture2_order_two_repaired`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* Line 243 (Theorem 1 proof): `erratum_theorem1_gamma1_lt_one_false_at_one`,
  `erratum_theorem1_gamma1_lt_one_false_at_two`, `erratum_theorem1_gamma1_repaired`.
* Lines 429--446 (Statement B proof): `erratum_statementB_even_prod_false`,
  `erratum_statementB_even_quot_false`, `erratum_statementB_odd_prod_false`,
  `erratum_statementB_odd_quot_false`, `erratum_statementB_cos_prod_repaired`,
  `erratum_statementB_quot_repaired`.
* Line 472 (Statement D derivative): `erratum_statementD_deriv_false`,
  `erratum_statementD_deriv_repaired`.
* Line 498 (Statement D midpoint identity): `erratum_statementD_midpoint_identity_false`,
  `erratum_statementD_midpoint_identity_repaired`.
* Lines 540--541 (Statement D Case 1): `erratum_statementD_case1_quad_bound_false`,
  `erratum_statementD_case1_quartic_bound_repaired`.
* Line 637 (`\eqref{aux}` expansion): `erratum_aux_cube_expansion_false`,
  `erratum_aux_cube_expansion_false_at_pi_div_seven`, `erratum_aux_cube_expansion_repaired`.
* Line 724 (Conjecture 2): `erratum_conjecture2_exact_degree_two_empty`,
  `erratum_conjecture2_deg_le_two_not_sharp`, `erratum_conjecture2_order_two_repaired`.

## Formalization Notes

All seven verified source discrepancies in `arXiv:2208.02054` are formalized in this module;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02054

open Metric Set
open scoped Polynomial Real

/-! ### 1. Proof of Theorem 1 (`\label{01}`, line 243): `0 < γ₁ < 1` -/

/-- Counterexample at `N = 1` to the intermediate upper bound `γ₁ < 1`: `Polynomial.X` is a
normalized odd schlicht polynomial of order `1` (degree `1`), yet
`γ₁ = imagEvalAtI Polynomial.X = 1`. -/
theorem erratum_theorem1_gamma1_lt_one_false_at_one :
    IsOddSchlichtPoly 1 Polynomial.X ∧
      IsOddTypicallyRealRotPoly 1 Polynomial.X ∧
      imagEvalAtI Polynomial.X = 1 ∧
      ¬ (imagEvalAtI Polynomial.X < 1) := by
  have hS : IsOddSchlichtPoly 1 Polynomial.X := isOddSchlichtPoly_X le_rfl
  have him : imagEvalAtI Polynomial.X = 1 := by
    rw [imagEvalAtI_def]
    simp
  exact ⟨hS, hS.isOddTypicallyRealRotPoly, him, by linarith⟩

/-- Non-degenerate degree-`3` counterexample at `N = 2` to the intermediate upper bound
`γ₁ < 1`: `X - (1 / 3) X^3` belongs to `IsOddSchlichtPoly 2` (and `IsOddTypicallyRealRotPoly 2`)
with exact `natDegree = 3 = 2 * 2 - 1`, yet `γ₁ = imagEvalAtI _ = 4 / 3 > 1`. -/
theorem erratum_theorem1_gamma1_lt_one_false_at_two :
    let F : ℝ[X] := Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3
    IsOddSchlichtPoly 2 F ∧
      IsOddTypicallyRealRotPoly 2 F ∧
      F.natDegree = 3 ∧
      imagEvalAtI F = 4 / 3 ∧
      ¬ (imagEvalAtI F < 1) := by
  let F : ℝ[X] := Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3
  have hS : IsOddSchlichtPoly 2 F := isOddSchlichtPoly_X_sub_third_cube le_rfl
  have hdeg : F.natDegree = 3 := by
    dsimp [F]
    have hXdeg : (Polynomial.X : ℝ[X]).natDegree <
        (Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3).natDegree := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow,
        Polynomial.natDegree_X]
      decide
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hXdeg,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  have him : imagEvalAtI F = 4 / 3 := by
    rw [imagEvalAtI_def]
    simp only [F, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Complex.coe_algebraMap]
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    norm_num
  exact ⟨hS, hS.isOddTypicallyRealRotPoly, hdeg, him, by linarith⟩

/-- Sharp lower-bound statement without an upper bound on `γ₁`: for every `1 ≤ N` and `F` with
`IsOddTypicallyRealRotPoly N F`, `γ₁ = imagEvalAtI F` satisfies `0 < imagEvalAtI F` and
`extremalValue N ≤ imagEvalAtI F`. -/
theorem erratum_theorem1_gamma1_repaired {N : ℕ} {F : ℝ[X]} (hN : 1 ≤ N)
    (hF : IsOddTypicallyRealRotPoly N F) :
    0 < imagEvalAtI F ∧ extremalValue N ≤ imagEvalAtI F := by
  have hle := extremalValue_le_imagEvalAtI_of_isOddTypicallyRealRotPoly hN hF
  exact ⟨lt_of_lt_of_le (extremalValue_pos hN) hle, hle⟩

/-! ### 2. Proof of Statement B (lines 429--446): swapped parity cases -/

/-- Counterexample at `N = 2, t = π / 3` to the swapped `Even N` product formula omitting the
`cos t` factor when `N` is even (`N + 1` is odd). -/
theorem erratum_statementB_even_prod_false :
    Real.cos (((2 : ℝ) + 1) * (Real.pi / 3)) ≠
      ∏ k ∈ Finset.Icc (1 : ℕ) (2 / 2),
        (1 - Real.sin (Real.pi / 3) ^ 2 /
          Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (2 : ℝ) + 2)) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) (2 / 2) = {1} := by decide
  rw [hIcc, Finset.prod_singleton]
  have harg1 : ((2 : ℝ) + 1) * (Real.pi / 3) = Real.pi := by ring
  have harg2 : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (2 : ℝ) + 2) = Real.pi / 6 := by
    norm_num
  rw [harg1, harg2, Real.cos_pi, Real.sin_pi_div_three, Real.sin_pi_div_six, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Counterexample at `N = 2, t = π / 3` to the swapped `Even N` quotient formula omitting the
`cos t` factor when `N` is even. -/
theorem erratum_statementB_even_quot_false :
    Real.cos (((2 : ℝ) + 1) * (Real.pi / 3)) /
        (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((2 : ℝ) + 1))) ≠
      (1 / (2 * Real.sin (Real.pi / (2 * (2 : ℝ) + 2)) ^ 2)) *
        ∏ k ∈ Finset.Icc (2 : ℕ) (2 / 2),
          (1 - Real.sin (Real.pi / 3) ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (2 : ℝ) + 2)) ^ 2) := by
  have hIcc : Finset.Icc (2 : ℕ) (2 / 2) = ∅ := by decide
  rw [hIcc, Finset.prod_empty, mul_one]
  have harg1 : ((2 : ℝ) + 1) * (Real.pi / 3) = Real.pi := by ring
  have hcos2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [harg1, hcos2, show Real.pi / ((2 : ℝ) + 1) = Real.pi / 3 by norm_num,
    show Real.pi / (2 * (2 : ℝ) + 2) = Real.pi / 6 by norm_num, Real.cos_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_six]
  norm_num

/-- Counterexample at `N = 3, t = π / 3` to the swapped `Odd N` product formula inserting an
extraneous `cos t` factor when `N` is odd (`N + 1` is even). -/
theorem erratum_statementB_odd_prod_false :
    Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) ≠
      Real.cos (Real.pi / 3) *
        ∏ k ∈ Finset.Icc (1 : ℕ) ((3 + 1) / 2),
          (1 - Real.sin (Real.pi / 3) ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (3 : ℝ) + 2)) ^ 2) := by
  have hIcc : Finset.Icc (1 : ℕ) ((3 + 1) / 2) = {1, 2} := by decide
  rw [hIcc, Finset.prod_pair (by decide)]
  have hcos4 : Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) = -(1 / 2) := by
    rw [show ((3 : ℝ) + 1) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have ha1 : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (3 : ℝ) + 2) = Real.pi / 8 := by norm_num
  have ha2 : (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (2 * (3 : ℝ) + 2) = 3 * (Real.pi / 8) := by
    norm_num; ring
  have hprod := Real.cos_two_mul_eq_prod 2 (Real.pi / 3)
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_pair (by decide)] at hprod
  have harg0 : 2 * ((2 : ℕ) : ℝ) * (Real.pi / 3) = ((3 : ℝ) + 1) * (Real.pi / 3) := by norm_num
  have hb1 : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (4 * ((2 : ℕ) : ℝ)) = Real.pi / 8 := by norm_num
  have hb2 : (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (4 * ((2 : ℕ) : ℝ)) = 3 * (Real.pi / 8) := by
    norm_num; ring
  rw [harg0, hcos4, hb1, hb2] at hprod
  rw [hcos4, Real.cos_pi_div_three, ha1, ha2, ← hprod]
  norm_num

/-- Counterexample at `N = 3, t = π / 3` to the swapped `Odd N` quotient formula inserting an
extraneous `cos t` factor when `N` is odd. -/
theorem erratum_statementB_odd_quot_false :
    Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) /
        (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))) ≠
      (Real.cos (Real.pi / 3) / (2 * Real.sin (Real.pi / (2 * (3 : ℝ) + 2)) ^ 2)) *
        ∏ k ∈ Finset.Icc (2 : ℕ) ((3 + 1) / 2),
          (1 - Real.sin (Real.pi / 3) ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (3 : ℝ) + 2)) ^ 2) := by
  have hprod := Real.cos_two_mul_eq_prod 2 (Real.pi / 3)
  have hIcc1 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hIcc2 : Finset.Icc (2 : ℕ) ((3 + 1) / 2) = {2} := by decide
  rw [hIcc1, Finset.prod_pair (by decide)] at hprod
  rw [hIcc2, Finset.prod_singleton]
  have ha1 : (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (4 * ((2 : ℕ) : ℝ)) = Real.pi / 8 := by norm_num
  have ha2 : (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (4 * ((2 : ℕ) : ℝ)) = 3 * (Real.pi / 8) := by
    norm_num; ring
  have hb2 : (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (2 * (3 : ℝ) + 2) = 3 * (Real.pi / 8) := by
    norm_num; ring
  have hc0 : Real.pi / (2 * (3 : ℝ) + 2) = Real.pi / 8 := by norm_num
  have hd0 : 2 * ((2 : ℕ) : ℝ) * (Real.pi / 3) = ((3 : ℝ) + 1) * (Real.pi / 3) := by norm_num
  rw [ha1, ha2, hd0] at hprod
  rw [hb2, hc0]
  have hsin8 : 0 < Real.sin (Real.pi / 8) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num)) ?_
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith [Real.pi_pos]
  have h1 : 1 - Real.sin (Real.pi / 3) ^ 2 / Real.sin (Real.pi / 8) ^ 2 =
      (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))) /
        (2 * Real.sin (Real.pi / 8) ^ 2) := by
    have h2pi4 : Real.pi / ((3 : ℝ) + 1) = 2 * (Real.pi / 8) := by ring
    rw [h2pi4, Real.cos_two_mul (Real.pi / 3), Real.cos_two_mul (Real.pi / 8)]
    have hsq1 : Real.cos (Real.pi / 3) ^ 2 = 1 - Real.sin (Real.pi / 3) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 3)]
    have hsq2 : Real.cos (Real.pi / 8) ^ 2 = 1 - Real.sin (Real.pi / 8) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    rw [hsq1, hsq2]
    field_simp [hsin8.ne']
    ring
  rw [h1] at hprod
  have hden_ne : Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1)) ≠ 0 := by
    have hcos2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
      rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hcos4 : Real.cos (Real.pi / ((3 : ℝ) + 1)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / ((3 : ℝ) + 1) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
    rw [hcos2, hcos4]
    have hpos : 0 < Real.sqrt 2 := by positivity
    linarith
  have hquot : Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) /
      (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))) =
      (1 / (2 * Real.sin (Real.pi / 8) ^ 2)) *
        (1 - Real.sin (Real.pi / 3) ^ 2 / Real.sin (3 * (Real.pi / 8)) ^ 2) := by
    rw [hprod]
    set Δ : ℝ := Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))
    set S : ℝ := Real.sin (Real.pi / 8)
    set P : ℝ := 1 - Real.sin (Real.pi / 3) ^ 2 / Real.sin (3 * (Real.pi / 8)) ^ 2
    calc (Δ / (2 * S ^ 2) * P) / Δ
        = (Δ / Δ) * ((1 / (2 * S ^ 2)) * P) := by ring
      _ = (1 / (2 * S ^ 2)) * P := by rw [div_self hden_ne, one_mul]
  have hquot_ne : Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) /
      (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))) ≠ 0 := by
    have hcos4 : Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) = -(1 / 2) := by
      rw [show ((3 : ℝ) + 1) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]
    exact div_ne_zero (by rw [hcos4]; norm_num) hden_ne
  intro hbad
  have hbad' : Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) /
      (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1))) =
      Real.cos (Real.pi / 3) *
        (Real.cos (((3 : ℝ) + 1) * (Real.pi / 3)) /
          (Real.cos (2 * (Real.pi / 3)) - Real.cos (Real.pi / ((3 : ℝ) + 1)))) := by
    rw [hquot]
    linarith [show Real.cos (Real.pi / 3) / (2 * Real.sin (Real.pi / 8) ^ 2) *
        (1 - Real.sin (Real.pi / 3) ^ 2 / Real.sin (3 * (Real.pi / 8)) ^ 2) =
      Real.cos (Real.pi / 3) * ((1 / (2 * Real.sin (Real.pi / 8) ^ 2)) *
        (1 - Real.sin (Real.pi / 3) ^ 2 / Real.sin (3 * (Real.pi / 8)) ^ 2)) by ring]
  rw [Real.cos_pi_div_three] at hbad'
  exact hquot_ne (by linarith)

/-- Repaired parity-matched Gradshteyn--Ryzhik cosine product factorization for `cos ((N + 1) t)`
(swapping the paper's `Even N` and `Odd N` labels). -/
theorem erratum_statementB_cos_prod_repaired (N : ℕ) (t : ℝ) :
    Real.cos (((N : ℝ) + 1) * t) =
      if Even N then
        Real.cos t * ∏ k ∈ Finset.Icc 1 (N / 2),
          (1 - Real.sin t ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
      else
        ∏ k ∈ Finset.Icc 1 ((N + 1) / 2),
          (1 - Real.sin t ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
  by_cases hNeven : Even N
  · simp only [hNeven, ↓reduceIte]
    obtain ⟨r, hr⟩ := hNeven
    have hdiv2 : N / 2 = r := by omega
    have hN1 : (N : ℝ) + 1 = 2 * (r : ℝ) + 1 := by exact_mod_cast show N + 1 = 2 * r + 1 by omega
    have hden : 4 * (r : ℝ) + 2 = 2 * (N : ℝ) + 2 := by linarith
    rw [hdiv2, hN1, Real.cos_two_mul_add_one_eq_prod r t, hden]
  · simp only [hNeven, ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hNeven
    have hdiv2 : (N + 1) / 2 = r + 1 := by omega
    have hN1 : (N : ℝ) + 1 = 2 * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast show N + 1 = 2 * (r + 1) by omega
    have hden : 4 * ((r + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 2 := by linarith
    rw [hdiv2, hN1, Real.cos_two_mul_eq_prod (r + 1) t, hden]

/-- Repaired parity-matched quotient factorization of
`cos ((N + 1) t) / (cos (2t) - cos (π / (N + 1)))` for all `1 ≤ N` away from the removable zeros
of the denominator. -/
theorem erratum_statementB_quot_repaired {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1))) :
    Real.cos (((N : ℝ) + 1) * t) / (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) =
      (1 / (2 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) *
        if Even N then
          Real.cos t * ∏ k ∈ Finset.Icc 2 (N / 2),
            (1 - Real.sin t ^ 2 /
              Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
        else
          ∏ k ∈ Finset.Icc 2 ((N + 1) / 2),
            (1 - Real.sin t ^ 2 /
              Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi := by
    dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hden_ne : Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) ≠ 0 := sub_ne_zero.mpr ht
  have hΔ : Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 * (Real.sin α ^ 2 - Real.sin t ^ 2) := by
    have h2 : Real.pi / ((N : ℝ) + 1) = 2 * α := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp [α]; field_simp [hN1]
    rw [h2, Real.cos_two_mul t, Real.cos_two_mul α]
    linarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq α]
  have hf1 :
      1 - Real.sin t ^ 2 / Real.sin ((2 * (1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 =
        (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) / (2 * Real.sin α ^ 2) := by
    have ha : (2 * (1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2) = α := by dsimp [α]; ring
    rw [ha, hΔ]
    field_simp [hsinα_pos.ne']
  rw [erratum_statementB_cos_prod_repaired N t]
  by_cases hNeven : Even N
  · simp only [hNeven, ↓reduceIte]
    have h2N : 2 ≤ N := by
      rcases hNeven with ⟨r, rfl⟩
      omega
    have hsplit : Finset.Icc 1 (N / 2) = insert 1 (Finset.Icc 2 (N / 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Nat.cast_one, hf1]
    change _ = (1 / (2 * Real.sin α ^ 2)) * (Real.cos t * _)
    field_simp [hsinα_pos.ne', hden_ne]
  · simp only [hNeven, ↓reduceIte]
    have hsplit : Finset.Icc 1 ((N + 1) / 2) = insert 1 (Finset.Icc 2 ((N + 1) / 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Nat.cast_one, hf1]
    change _ = (1 / (2 * Real.sin α ^ 2)) * _
    field_simp [hsinα_pos.ne', hden_ne]

/-! ### 3. Proof of Statement D, formula for `v'(t)` (line 472) -/

/-- Counterexample at `N = 3, t = π / 3 ∈ (π / 4, π / 2)` to the derivative formula whose outer
denominator omits the square on `sin^2 t - sin^2(π / (2N + 2))`. -/
theorem erratum_statementD_deriv_false :
    let N : ℕ := 3
    let t : ℝ := Real.pi / 3
    let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
    let paperExpr : ℝ :=
      (1 / (Real.sin t ^ 2 - Real.sin α ^ 2)) *
        (-(Real.cos t / 2) * (Real.sin t ^ 2 + Real.sin α ^ 2) +
          Real.sin α ^ 2 * Real.cos t * Real.cos ((2 * (N : ℝ) + 2) * t) -
          (Real.sin α ^ 2 / (2 * (N : ℝ) + 2)) * Real.sin ((2 * (N : ℝ) + 2) * t) * Real.sin t *
            (1 + 4 * Real.cos t ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2)))
    t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2) ∧
      paperExpr ≠ deriv (extBoundaryIm N) t ∧
      ¬ HasDerivAt (extBoundaryIm N) paperExpr t := by
  let N : ℕ := 3
  let t : ℝ := Real.pi / 3
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · dsimp [t, N]; linarith [Real.pi_pos]
    · dsimp [t]; linarith [Real.pi_pos]
  have hd := hasDerivAt_extBoundaryIm (N := N) (by decide) ht
  have hneg := deriv_extBoundaryIm_neg_of_mem_Ioo (N := N) (by decide) ht
  have hα_pos : 0 < α := div_pos Real.pi_pos (by norm_num [N])
  have hα_lt : α < Real.pi := by
    dsimp [α, N]; linarith [Real.pi_pos]
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsin_t_sq : Real.sin t ^ 2 = 3 / 4 := by
    dsimp [t]; rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hΔ_lt_one : Real.sin t ^ 2 - Real.sin α ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos hsinα_pos]
  have hΔ_pos : 0 < Real.sin t ^ 2 - Real.sin α ^ 2 := by
    have hα_le : α ≤ Real.pi / 6 := by dsimp [α, N]; linarith [Real.pi_pos]
    have hsinα_le : Real.sin α ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hα_le
    nlinarith [hsin_t_sq, hsinα_pos]
  have hcos_ne : Real.cos t ≠ 0 := by dsimp [t]; rw [Real.cos_pi_div_three]; norm_num
  have hD_ne : 2 * (N : ℝ) + 2 ≠ 0 := by norm_num [N]
  have hrel :
      (1 / (Real.sin t ^ 2 - Real.sin α ^ 2)) *
          (-(Real.cos t / 2) * (Real.sin t ^ 2 + Real.sin α ^ 2) +
            Real.sin α ^ 2 * Real.cos t * Real.cos ((2 * (N : ℝ) + 2) * t) -
            (Real.sin α ^ 2 / (2 * (N : ℝ) + 2)) *
              Real.sin ((2 * (N : ℝ) + 2) * t) * Real.sin t *
              (1 + 4 * Real.cos t ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2))) =
        (Real.sin t ^ 2 - Real.sin α ^ 2) * deriv (extBoundaryIm N) t := by
    rw [hd.deriv, Real.tan_eq_sin_div_cos]
    dsimp only [α] at hsinα_pos hΔ_pos ⊢
    set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
    set X : ℝ := Real.sin t ^ 2 - S ^ 2
    have hS_ne : S ≠ 0 := hsinα_pos.ne'
    have hX_ne : X ≠ 0 := hΔ_pos.ne'
    field_simp [hX_ne, hS_ne, hcos_ne, hD_ne]
  have hne :
      (1 / (Real.sin t ^ 2 - Real.sin α ^ 2)) *
          (-(Real.cos t / 2) * (Real.sin t ^ 2 + Real.sin α ^ 2) +
            Real.sin α ^ 2 * Real.cos t * Real.cos ((2 * (N : ℝ) + 2) * t) -
            (Real.sin α ^ 2 / (2 * (N : ℝ) + 2)) *
              Real.sin ((2 * (N : ℝ) + 2) * t) * Real.sin t *
              (1 + 4 * Real.cos t ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2))) ≠
        deriv (extBoundaryIm N) t := by
    rw [hrel]
    intro heq
    have hlt : deriv (extBoundaryIm N) t <
        (Real.sin t ^ 2 - Real.sin α ^ 2) * deriv (extBoundaryIm N) t := by
      nlinarith
    linarith
  exact ⟨ht, hne, fun hbad ↦ hne (by simpa [N, t, α] using hbad.deriv.symm)⟩

/-- Repaired derivative formula for `v(t) = extBoundaryIm N t` on `(π / (N + 1), π / 2)` (`2 ≤ N`),
restoring the square on the outer denominator `(sin^2 t - sin^2 (π / (2N + 2)))^2`. -/
theorem erratum_statementD_deriv_repaired {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
    HasDerivAt (extBoundaryIm N)
      ((1 / (Real.sin t ^ 2 - Real.sin α ^ 2) ^ 2) *
        (-(Real.cos t / 2) * (Real.sin t ^ 2 + Real.sin α ^ 2) +
          Real.sin α ^ 2 * Real.cos t * Real.cos ((2 * (N : ℝ) + 2) * t) -
          (Real.sin α ^ 2 / (2 * (N : ℝ) + 2)) * Real.sin ((2 * (N : ℝ) + 2) * t) * Real.sin t *
            (1 + 4 * Real.cos t ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2))))
      t := by
  intro α
  have hd := hasDerivAt_extBoundaryIm hN ht
  refine hd.congr_deriv ?_
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < t := by
    have h1 : α < Real.pi / ((N : ℝ) + 1) := by
      dsimp [α]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
      linarith
    exact h1.trans ht.1
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [ht.2])
  have hsin_lt : Real.sin α < Real.sin t :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht.2.le hα_lt
  have hΔ_ne : Real.sin t ^ 2 - Real.sin α ^ 2 ≠ 0 := by nlinarith
  have ht1_pos : 0 < Real.pi / ((N : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have hcos_ne : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht1_pos, ht.1], ht.2⟩).ne'
  have hD_ne : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
  rw [Real.tan_eq_sin_div_cos]
  dsimp only [α] at hsinα_pos hΔ_ne ⊢
  set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
  set X : ℝ := Real.sin t ^ 2 - S ^ 2
  have hS_ne : S ≠ 0 := hsinα_pos.ne'
  have hX_ne : X ≠ 0 := hΔ_ne
  field_simp [hX_ne, hS_ne, hcos_ne, hD_ne]

/-! ### 4. Proof of Statement D, midpoint identity (line 498) -/

/-- Counterexample at `N = 2` to the midpoint identity with `+ 1` instead of `+ 1 / 2`. -/
theorem erratum_statementD_midpoint_identity_false :
    (Real.sin (Real.pi / ((2 : ℝ) + 1)) ^ 2 + Real.sin (Real.pi / (2 * (2 : ℝ) + 2)) ^ 2) /
        (2 * Real.sin (Real.pi / (2 * (2 : ℝ) + 2)) ^ 2) ≠
      2 * Real.cos (Real.pi / (2 * (2 : ℝ) + 2)) ^ 2 + 1 := by
  rw [show Real.pi / ((2 : ℝ) + 1) = Real.pi / 3 by norm_num,
    show Real.pi / (2 * (2 : ℝ) + 2) = Real.pi / 6 by norm_num,
    Real.sin_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq]
  norm_num

/-- Sharp repaired midpoint identity: the quotient equals `2 cos^2(π / (2N + 2)) + 1 / 2` for
every `N : ℕ`, and still satisfies `2 ≤ ...` for all `2 ≤ N`. -/
theorem erratum_statementD_midpoint_identity_repaired (N : ℕ) :
    (Real.sin (Real.pi / ((N : ℝ) + 1)) ^ 2 + Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) /
        (2 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) =
      2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 + 1 / 2 ∧
      (2 ≤ N → (2 : ℝ) ≤ 2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 + 1 / 2) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi := by
    dsimp [α]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
  have hdbl : Real.pi / ((N : ℝ) + 1) = 2 * α := by
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp [α]; field_simp [hden]
  refine ⟨?_, fun hN ↦ ?_⟩
  · change (Real.sin (Real.pi / ((N : ℝ) + 1)) ^ 2 + Real.sin α ^ 2) /
        (2 * Real.sin α ^ 2) = 2 * Real.cos α ^ 2 + 1 / 2
    rw [hdbl, Real.sin_two_mul]
    field_simp [hsin_ne]
  · have hα_le : α ≤ Real.pi / 6 := by
      dsimp [α]; rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
      have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos α := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le (by linarith [Real.pi_pos]) hα_le
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos α ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hcos_ge
      rwa [← sq, ← sq] at h1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    change (2 : ℝ) ≤ 2 * Real.cos α ^ 2 + 1 / 2
    nlinarith

/-! ### 5. Proof of Statement D, Case 1 (lines 540--541) -/

/-- Counterexample at `N = 3` (`Odd 3`), `τ = π / 8 ∈ (0, π / 8]` to the quadratic cosine upper
bound, where `LHS = 0 > RHS`. -/
theorem erratum_statementD_case1_quad_bound_false :
    let N : ℕ := 3
    let τ : ℝ := Real.pi / (2 * (N : ℝ) + 2)
    Odd N ∧
      2 ≤ N ∧
      τ ∈ Set.Ioc 0 (Real.pi / (2 * (N : ℝ) + 2)) ∧
      ¬ (|Real.cos (((N : ℝ) + 1) * τ)| * (1 + 4 * Real.sqrt 2 * Real.sin τ ^ 2) ≤
        (1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2) * (1 + 4 * Real.sqrt 2 * τ ^ 2)) := by
  let N : ℕ := 3
  let τ : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hmem : τ ∈ Set.Ioc 0 (Real.pi / (2 * (N : ℝ) + 2)) :=
    ⟨div_pos Real.pi_pos (by norm_num [N]), le_rfl⟩
  have harg : ((N : ℝ) + 1) * τ = Real.pi / 2 := by dsimp [N, τ]; ring
  have hnot :
      ¬ (|Real.cos (((N : ℝ) + 1) * τ)| * (1 + 4 * Real.sqrt 2 * Real.sin τ ^ 2) ≤
        (1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2) * (1 + 4 * Real.sqrt 2 * τ ^ 2)) := by
    rw [harg, Real.cos_pi_div_two, abs_zero, zero_mul]
    have hsq_eq : ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2 = (Real.pi / 2) ^ 2 / 2 := by
      rw [← mul_pow, harg]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfac1 : 1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2 < 0 := by
      rw [hsq_eq]
      nlinarith
    have hfac2 : 0 < 1 + 4 * Real.sqrt 2 * τ ^ 2 := by
      have : 0 ≤ 4 * Real.sqrt 2 * τ ^ 2 := by positivity
      linarith
    have hprod : (1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2) * (1 + 4 * Real.sqrt 2 * τ ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hfac1 hfac2
    linarith
  exact ⟨⟨1, rfl⟩, by decide, hmem, hnot⟩

/-- Repaired quartic upper bound for odd `N ≥ 3` and `τ ∈ (0, π / (2N + 2)]`: the quartic
polynomial bound `(1 - θ^2 / 2 + θ^4 / 24)(1 + 4 √2 τ^2)` (`θ = (N + 1) τ`) bounds the
left-hand side and stays `≤ 1`. -/
theorem erratum_statementD_case1_quartic_bound_repaired {N : ℕ} (hN_odd : Odd N) (hN : 2 ≤ N)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 (Real.pi / (2 * (N : ℝ) + 2))) :
    |Real.cos (((N : ℝ) + 1) * τ)| * (1 + 4 * Real.sqrt 2 * Real.sin τ ^ 2) ≤
        (1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2 + ((N : ℝ) + 1) ^ 4 * τ ^ 4 / 24) *
          (1 + 4 * Real.sqrt 2 * τ ^ 2) ∧
      (1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2 + ((N : ℝ) + 1) ^ 4 * τ ^ 4 / 24) *
          (1 + 4 * Real.sqrt 2 * τ ^ 2) ≤ 1 := by
  let θ : ℝ := ((N : ℝ) + 1) * τ
  have hθ_pos : 0 < θ := mul_pos (by positivity) hτ.1
  have hθ_le : θ ≤ Real.pi / 2 := by
    have hden : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
    have h1 : ((N : ℝ) + 1) * (Real.pi / (2 * (N : ℝ) + 2)) = Real.pi / 2 := by
      field_simp [hden]
    dsimp [θ]
    nlinarith [hτ.2, h1]
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hcos_quartic : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
    let f : ℝ → ℝ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
    have hf_anti : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (Real.continuous_cos.sub (by fun_prop)).continuousOn
        (Real.differentiable_cos.sub (by fun_prop)).differentiableOn fun x hx ↦ ?_
      have hx0 : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt f (-Real.sin x + x - x ^ 3 / 6) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x :=
          (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
            ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos x).fun_sub hp).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.sin_ge_sub_cube hx0]
    have hle := hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ_pos.le) hθ_pos.le
    dsimp [f] at hle
    norm_num at hle
    linarith
  have hsin_le : Real.sin τ ^ 2 ≤ τ ^ 2 := by
    have h0 : 0 ≤ Real.sin τ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hτ.1.le (hτ.2.trans (by
        rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]))
    have h1 : Real.sin τ ≤ τ := (Real.sin_lt hτ.1).le
    nlinarith
  have hfac2_le : 1 + 4 * Real.sqrt 2 * Real.sin τ ^ 2 ≤ 1 + 4 * Real.sqrt 2 * τ ^ 2 := by
    have hrt : 0 ≤ 4 * Real.sqrt 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsin_le hrt]
  have hlhs_le :
      |Real.cos (((N : ℝ) + 1) * τ)| * (1 + 4 * Real.sqrt 2 * Real.sin τ ^ 2) ≤
        (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + 4 * Real.sqrt 2 * τ ^ 2) := by
    rw [show ((N : ℝ) + 1) * τ = θ by rfl, abs_of_nonneg hcos_nn]
    exact mul_le_mul hcos_quartic hfac2_le (by positivity) (hcos_nn.trans hcos_quartic)
  have hθ_rew :
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 =
        1 - ((N : ℝ) + 1) ^ 2 * τ ^ 2 / 2 + ((N : ℝ) + 1) ^ 4 * τ ^ 4 / 24 := by
    dsimp [θ]; ring
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by
    rcases hN_odd with ⟨k, rfl⟩
    exact_mod_cast show 3 ≤ 2 * k + 1 by omega
  have hθ_sq : θ ^ 2 ≤ 2.5 := by
    have h1 : θ ≤ 1.575 := by linarith only [hθ_le, Real.pi_lt_d4]
    have h2 : θ ^ 2 ≤ 1.575 ^ 2 := pow_le_pow_left₀ hθ_pos.le h1 2
    linarith only [h2]
  have hq_le_one : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 ≤ 1 := by
    have h1 : θ ^ 4 ≤ 2.5 * θ ^ 2 := by
      rw [show θ ^ 4 = θ ^ 2 * θ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hθ_sq (sq_nonneg θ)
    linarith only [h1, sq_nonneg θ]
  let c : ℝ := 4 * Real.sqrt 2 / ((N : ℝ) + 1) ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hc_le : c ≤ Real.sqrt 2 / 4 := by
    dsimp [c]
    have hsq : (16 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith only [hN3]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg 2)
    linarith only [hmul]
  have htau_sq : 4 * Real.sqrt 2 * τ ^ 2 = c * θ ^ 2 := by
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp [c, θ]; field_simp [hN1]
  have hrt_lt : Real.sqrt 2 / 4 < 19 / 48 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [h2, Real.sqrt_nonneg 2]
  have hpoly_le : (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + 4 * Real.sqrt 2 * τ ^ 2) ≤ 1 := by
    rw [htau_sq]
    have h1 : c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) ≤ Real.sqrt 2 / 4 := by
      calc c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24)
          ≤ c * 1 := mul_le_mul_of_nonneg_left hq_le_one hc_nn
        _ = c := mul_one c
        _ ≤ Real.sqrt 2 / 4 := hc_le
    have h2 : 19 / 48 ≤ 1 / 2 - θ ^ 2 / 24 := by linarith only [hθ_sq]
    have hneg : c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24) ≤ 0 := by
      linarith only [h1, hrt_lt, h2]
    have hmul : θ ^ 2 * (c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hneg
    have hid : (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + c * θ ^ 2) - 1 =
        θ ^ 2 * (c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24)) := by ring
    linarith only [hmul, hid]
  rw [← hθ_rew]
  exact ⟨hlhs_le, hpoly_le⟩

/-! ### 6. Proof of `\eqref{aux}` (line 637): leading `x^{12}` coefficient -/

/-- Counterexample for every `x ≠ 0` to the twelfth-degree cube expansion with `x^{12}` coefficient
`3 / 13824`. -/
theorem erratum_aux_cube_expansion_false {x : ℝ} (hx : x ≠ 0) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3 ≠
      1 - (3 / 2) * x ^ 2 + (7 / 8) * x ^ 4 - (1 / 4) * x ^ 6 +
        (7 / 192) * x ^ 8 - (1 / 384) * x ^ 10 + (3 / 13824) * x ^ 12 := by
  intro heq
  have hdiff : (2 / 13824 : ℝ) * x ^ 12 = 0 := by linear_combination -heq
  exact pow_ne_zero 12 hx ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

/-- Concrete witness inside `(0, π / 7]` to `erratum_aux_cube_expansion_false`. -/
theorem erratum_aux_cube_expansion_false_at_pi_div_seven :
    Real.pi / 7 ∈ Set.Ioc 0 (Real.pi / 7) ∧
      (1 - (Real.pi / 7) ^ 2 / 2 + (Real.pi / 7) ^ 4 / 24) ^ 3 ≠
        1 - (3 / 2) * (Real.pi / 7) ^ 2 + (7 / 8) * (Real.pi / 7) ^ 4 -
          (1 / 4) * (Real.pi / 7) ^ 6 + (7 / 192) * (Real.pi / 7) ^ 8 -
          (1 / 384) * (Real.pi / 7) ^ 10 + (3 / 13824) * (Real.pi / 7) ^ 12 :=
  ⟨⟨div_pos Real.pi_pos (by norm_num), le_rfl⟩,
    erratum_aux_cube_expansion_false (div_ne_zero Real.pi_ne_zero (by norm_num))⟩

/-- Exact repaired cube expansion identity with `x^{12}` coefficient `(1 / 24)^3 = 1 / 13824`. -/
theorem erratum_aux_cube_expansion_repaired (x : ℝ) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3 =
      1 - (3 / 2) * x ^ 2 + (7 / 8) * x ^ 4 - (1 / 4) * x ^ 6 +
        (7 / 192) * x ^ 8 - (1 / 384) * x ^ 10 + (1 / 13824) * x ^ 12 := by
  ring

/-! ### 7. Conjecture 2 (`\label{con2}`, line 724): "degree `N`" vs order `N` -/

/-- Counterexample at `T = 2, N = 2` to reading "degree `N`" literally in the $T$-symmetric Koebe
radius lower bound: no normalized `2`-symmetric real polynomial has exact `natDegree = 2`, and
`tSymmExtPolynomial 2 2` has `natDegree = 3`. -/
theorem erratum_conjecture2_exact_degree_two_empty :
    (∀ M : ℕ, ∀ F : ℝ[X], IsNormalizedTSymmRealPoly 2 M F → F.natDegree ≠ 2) ∧
      (tSymmExtPolynomial 2 2).natDegree = 3 := by
  refine ⟨fun M F hF hdeg ↦ ?_, ?_⟩
  · rw [isNormalizedTSymmRealPoly_iff] at hF
    rcases hF with ⟨a, -, rfl⟩
    rw [tSymmRealPoly_two] at hdeg
    have hc2 : (oddRealPoly M a).coeff 2 = 0 := by
      simpa using oddRealPoly_coeff_two_mul M a 1
    have hne : oddRealPoly M a ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, hdeg] at hlead
    exact hlead hc2
  · rw [tSymmExtPolynomial_two, extPolynomial_two]
    have hXdeg : (Polynomial.X : ℝ[X]).natDegree <
        (Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3).natDegree := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow,
        Polynomial.natDegree_X]
      decide
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hXdeg,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]

/-- Counterexample at `T = 2, N = 2` to sharpness of the $T$-symmetric Koebe radius lower bound
under `natDegree ≤ 2`: every normalized `2`-symmetric schlicht polynomial `F` with
`F.natDegree ≤ 2` equals `X` and has Koebe radius `1`, whereas
`tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3 ≠ 1`. -/
theorem erratum_conjecture2_deg_le_two_not_sharp :
    (∀ M : ℕ, ∀ F : ℝ[X], IsTSymmSchlichtPoly 2 M F → F.natDegree ≤ 2 →
      F = Polynomial.X ∧
        Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1) = 1) ∧
      tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3 ∧
      IsTSymmSchlichtPoly 2 1 Polynomial.X ∧
      (Polynomial.X : ℝ[X]).natDegree ≤ 2 ∧
      ¬ ∃ M : ℕ, ∃ F : ℝ[X], IsTSymmSchlichtPoly 2 M F ∧ F.natDegree ≤ 2 ∧
        Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1) = tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) := by
  have hclass : ∀ M : ℕ, ∀ F : ℝ[X], IsTSymmSchlichtPoly 2 M F → F.natDegree ≤ 2 →
      F = Polynomial.X ∧
        Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1) = 1 := by
    intro M F hF hdeg
    have hodd : IsOddSchlichtPoly M F := isTSymmSchlichtPoly_two_iff.mp hF
    have hM1 : 1 ≤ M := hodd.one_le
    have hnorm : IsNormalizedOddRealPoly M F := (isOddSchlichtPoly_iff.mp hodd).1
    rcases (isNormalizedOddRealPoly_iff.mp hnorm) with ⟨a, ha0, rfl⟩
    have hF_X : oddRealPoly M a = Polynomial.X := by
      ext k
      rw [Polynomial.coeff_X]
      match k with
      | 0 => simpa using oddRealPoly_coeff_two_mul M a 0
      | 1 => simpa [show 0 < M by omega, ha0] using oddRealPoly_coeff_two_mul_add_one M a 0
      | 2 => simpa using oddRealPoly_coeff_two_mul M a 1
      | k + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right (by omega)]
    have hkr : Complex.koebeRadius ((fun z : ℂ ↦ ((Polynomial.X : ℝ[X]).map
        (algebraMap ℝ ℂ)).eval z) '' Metric.ball 0 1) = 1 := by
      simpa [extPolynomial_one] using koebeRadius_extPolynomial_one
    exact ⟨hF_X, by rw [hF_X]; exact hkr⟩
  have heval : tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3 := by
    rw [tSymmExtPolynomial_two,
      tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial (by decide)),
      imagEvalAtI_extPolynomial (by decide), extremalValue_two, abs_of_pos (by norm_num)]
  have hX : IsTSymmSchlichtPoly 2 1 Polynomial.X :=
    isTSymmSchlichtPoly_two_iff.mpr (isOddSchlichtPoly_X le_rfl)
  have hdegX : (Polynomial.X : ℝ[X]).natDegree ≤ 2 := by rw [Polynomial.natDegree_X]; decide
  refine ⟨hclass, heval, hX, hdegX, ?_⟩
  rintro ⟨M, F, hF, hdeg, hrad⟩
  have hkr := (hclass M F hF hdeg).2
  rw [hkr, heval] at hrad
  norm_num at hrad

/-- Sharp repaired `T = 2`, order `N = 2` (degree `3`) Koebe radius lower bound: every `F` with
`IsTSymmSchlichtPoly 2 2 F` has Koebe radius at least
`tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3`, attained by `tSymmExtPolynomial 2 2`. -/
theorem erratum_conjecture2_order_two_repaired :
    (∀ F : ℝ[X], IsTSymmSchlichtPoly 2 2 F →
      tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) ≤
        Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
          Metric.ball 0 1)) ∧
      IsTSymmSchlichtPoly 2 2 (tSymmExtPolynomial 2 2) ∧
      Complex.koebeRadius
          ((fun z : ℂ ↦ ((tSymmExtPolynomial 2 2).map (algebraMap ℝ ℂ)).eval z) ''
            Metric.ball 0 1) =
        tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) := by
  have heval : tSymmEvalAtRoot 2 (tSymmExtPolynomial 2 2) = 2 / 3 := by
    rw [tSymmExtPolynomial_two,
      tSymmEvalAtRoot_two (isNormalizedOddRealPoly_extPolynomial (by decide)),
      imagEvalAtI_extPolynomial (by decide), extremalValue_two, abs_of_pos (by norm_num)]
  rw [heval]
  refine ⟨fun F hF ↦ two_thirds_le_koebeRadius_of_isOddSchlichtPoly_two
    (isTSymmSchlichtPoly_two_iff.mp hF), ?_, ?_⟩
  · rw [tSymmExtPolynomial_two, isTSymmSchlichtPoly_two_iff]
    exact isOddSchlichtPoly_extPolynomial (by decide)
  · rw [tSymmExtPolynomial_two]
    exact koebeRadius_extPolynomial_two

end Papers.arxiv_2208_02054
