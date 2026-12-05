module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2203_16469.FourierTransfer

import all Papers.arxiv_2203_16469.FourierTransfer
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Formulas for $\bar{S}(2^k)$ and $\bar{S}(3 \cdot 2^k)$

This module formalizes Section 4 of Rob Burns, *Factorials and Legendre's three-square theorem: II*
(`arXiv:2203.16469`), establishing the minimal polynomial $h(x)$ annihilating the Fourier transfer
matrices, its root structure, and the exact modulo-$24$ closed formulas for $\bar{S}(2^k)$
($k \ge 2$) and $\bar{S}(3 \cdot 2^k)$ ($k \ge 5$).

## Main declarations

- `Papers.arxiv_2203_16469.hPoly`, `Papers.arxiv_2203_16469.hPoly_factorization`,
  `Papers.arxiv_2203_16469.hPoly_root_pow_24`,
  `Papers.arxiv_2203_16469.fourierMat_aeval_hPoly`,
  `Papers.arxiv_2203_16469.printed_hPoly_root_counterexample`:
  the degree-$20$ minimal polynomial $h(x)$ over $\mathbb{Z}$, its exact $\mathbb{Z}[x]$
  factorization, proof that every root $z \notin \{0, 1, 2\}$ satisfies $z^{24} = 4096$, proof that
  $h(A_\chi) = 0$ for all eight Fourier transfer matrices $A_\chi$, and a counterexample to a
  printed real linear factor of $h(x)$ in the source proof.
- `Papers.arxiv_2203_16469.sbarTwoPowFormula`,
  `Papers.arxiv_2203_16469.sbarTwoPowFormulaNat`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_formula`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_formula_real`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_formula_nat`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_three`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_27`,
  `Papers.arxiv_2203_16469.sbarCount_two_pow_51`,
  `Papers.arxiv_2203_16469.proof_two_pow_linear_system_solution`:
  the exact modulo-$24$ formula for $\bar{S}(2^k)$ ($k \ge 2$ in $\mathbb{Q}$ and $\mathbb{R}$,
  and $k \ge 5$ in $\mathbb{N}$), together with the proof's linear-system values.
- `Papers.arxiv_2203_16469.sbarThreeTwoPowFormula`,
  `Papers.arxiv_2203_16469.sbarThreeTwoPowFormulaRat`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_formula`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_formula_rat`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_formula_real`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_three`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_27`,
  `Papers.arxiv_2203_16469.sbarCount_three_mul_two_pow_51`,
  `Papers.arxiv_2203_16469.proof_three_two_pow_linear_system_solution`:
  the exact modulo-$24$ formula for $\bar{S}(3 \cdot 2^k)$ ($k \ge 5$ in $\mathbb{N}$ and
  $\mathbb{R}$, and $k \ge 2$ in $\mathbb{Q}$), together with the proof's linear-system values.

## Source correspondence

- `factorial-Part2.tex`:
  - , , : `hPoly`, `hPoly_factorization`,
    `hPoly_root_pow_24`, `fourierMat_aeval_hPoly`, `sbarTwoPowFormula`,
    `sbarCount_two_pow_formula`, `sbarCount_two_pow_three`, `sbarCount_two_pow_27`,
    `sbarCount_two_pow_51`.
  - Second theorem of , , :
    `sbarThreeTwoPowFormula`, `sbarCount_three_mul_two_pow_formula`,
    `sbarCount_three_mul_two_pow_three`, `sbarCount_three_mul_two_pow_27`,
    `sbarCount_three_mul_two_pow_51`.

## Formalization Notes

- In the proof of , the displayed complex factorization of $h(x)$ prints four real
  linear factors $(x \pm \frac{1}{2}\sqrt{2}\sqrt{3} \pm \frac{1}{2}\sqrt{2})$ instead of the
  complex roots of $x^4 - 2x^3 + 2x^2 - 4x + 4$; `printed_hPoly_root_counterexample` confirms that
  $\frac{1}{2}\sqrt{2}\sqrt{3} - \frac{1}{2}\sqrt{2}$ is not a root of $h(x)$.
- In the proof of the $\bar{S}(3 \cdot 2^k)$ theorem, the prose after the $3 \times 3$ linear
  system prints $c_1 = 0$ instead of $c_1 = 1$ (which is then used in );
  `proof_three_two_pow_linear_system_solution` confirms $c_0 = 3/8$, $c_1 = 1$, and $\tau = -1$.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Minimal polynomial $h(x)$ and its roots -/

section MinimalPolynomial

open Polynomial

/-- The degree-$20$ minimal polynomial $h(x) \in \mathbb{Z}[x]$ of the binary linear
representation transfer matrix $M_0$. -/
noncomputable def hPoly : Polynomial ℤ :=
  X ^ 20 - 7 * X ^ 19 + 20 * X ^ 18 - 30 * X ^ 17 + 24 * X ^ 16 - 40 * X ^ 14 +
    64 * X ^ 13 - 128 * X ^ 11 + 160 * X ^ 10 - 384 * X ^ 8 + 960 * X ^ 7 -
    1280 * X ^ 6 + 896 * X ^ 5 - 256 * X ^ 4

/-- Defining formula for `hPoly`. -/
theorem hPoly_def :
    hPoly =
      X ^ 20 - 7 * X ^ 19 + 20 * X ^ 18 - 30 * X ^ 17 + 24 * X ^ 16 - 40 * X ^ 14 +
        64 * X ^ 13 - 128 * X ^ 11 + 160 * X ^ 10 - 384 * X ^ 8 + 960 * X ^ 7 -
        1280 * X ^ 6 + 896 * X ^ 5 - 256 * X ^ 4 := by
  rfl

/-- Exact factorization of $h(x)$ into irreducible integer factors (and $x^4$). -/
theorem hPoly_factorization :
    hPoly =
      (X - 2) * (X - 1) * X ^ 4 * (X ^ 2 - 2) * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
        (X ^ 4 - 2 * X ^ 2 + 4) * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4) := by
  rw [hPoly_def]
  ring

/-- Every complex root $z$ of $h(x)$ satisfies $z \in \{0, 1, 2\}$ or $z^{24} = 4096 = 2^{12}$,
so all roots other than $0, 1, 2$ equal $\sqrt{2}$ times a $24$-th root of unity. -/
theorem hPoly_root_pow_24 {z : ℂ} (hz : Polynomial.aeval z hPoly = 0) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z ^ 24 = 4096 := by
  rw [hPoly_factorization] at hz
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, aeval_X] at hz
  rcases mul_eq_zero.mp hz with h | h8
  · rcases mul_eq_zero.mp h with h | h7
    · rcases mul_eq_zero.mp h with h | h6
      · rcases mul_eq_zero.mp h with h | h5
        · rcases mul_eq_zero.mp h with h | h4
          · rcases mul_eq_zero.mp h with h | h3
            · rcases mul_eq_zero.mp h with h1 | h2
              · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h1)))
              · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
            · left
              by_contra hne
              exact pow_ne_zero 4 hne h3
          · refine Or.inr (Or.inr (Or.inr ?_))
            have h2 : z ^ 2 = 2 := sub_eq_zero.mp h4
            rw [show (24 : ℕ) = 2 * 12 by decide, pow_mul, h2]
            norm_num
        · refine Or.inr (Or.inr (Or.inr ?_))
          have h2 : z ^ 2 = -2 := eq_neg_of_add_eq_zero_left h5
          rw [show (24 : ℕ) = 2 * 12 by decide, pow_mul, h2]
          norm_num
      · refine Or.inr (Or.inr (Or.inr ?_))
        have h4 : z ^ 4 + 4 = 0 := by
          calc
            z ^ 4 + 4 = (z ^ 2 - 2 * z + 2) * (z ^ 2 + 2 * z + 2) := by ring
            _ = 0 := by rw [h6, zero_mul]
        have h4' : z ^ 4 = -4 := eq_neg_of_add_eq_zero_left h4
        rw [show (24 : ℕ) = 4 * 6 by decide, pow_mul, h4']
        norm_num
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h6 : z ^ 6 + 8 = 0 := by
        calc
          z ^ 6 + 8 = (z ^ 4 - 2 * z ^ 2 + 4) * (z ^ 2 + 2) := by ring
          _ = 0 := by rw [h7, zero_mul]
      have h6' : z ^ 6 = -8 := eq_neg_of_add_eq_zero_left h6
      rw [show (24 : ℕ) = 6 * 4 by decide, pow_mul, h6']
      norm_num
  · refine Or.inr (Or.inr (Or.inr ?_))
    have h12 : z ^ 12 + 64 = 0 := by
      calc
        z ^ 12 + 64
          = (z ^ 4 - 2 * z ^ 3 + 2 * z ^ 2 - 4 * z + 4) *
              (z ^ 8 + 2 * z ^ 7 + 2 * z ^ 6 + 4 * z ^ 5 + 8 * z ^ 4 + 8 * z ^ 3 +
                8 * z ^ 2 + 16 * z + 16) := by ring
        _ = 0 := by rw [h8, zero_mul]
    have h12' : z ^ 12 = -64 := eq_neg_of_add_eq_zero_left h12
    rw [show (24 : ℕ) = 12 * 2 by decide, pow_mul, h12']
    norm_num

private noncomputable def fourierBlockPoly : Bool × Bool × Bool → Polynomial ℤ
  | (false, false, false) => X ^ 3 * (X - 2)
  | (false, false, true) => X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4
  | (false, true, false) => (X ^ 2 - 2) * (X ^ 2 - 2 * X + 2)
  | (false, true, true) => X ^ 2 * (X ^ 2 - 2 * X + 2)
  | (true, false, false) => X ^ 4
  | (true, false, true) => X ^ 4 - 2 * X ^ 2 + 4
  | (true, true, false) => (X ^ 2 - 2) * (X ^ 2 + 2)
  | (true, true, true) => X ^ 2 * (X ^ 2 - 2)

private lemma fourierBlockPoly_dvd_hPoly (χ : Bool × Bool × Bool) :
    fourierBlockPoly χ ∣ hPoly := by
  rcases χ with ⟨u, v, w⟩
  cases u <;> cases v <;> cases w
  · refine ⟨(X - 1) * X * (X ^ 2 - 2) * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
      (X ^ 4 - 2 * X ^ 2 + 4) * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 4 * (X ^ 2 - 2) * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
      (X ^ 4 - 2 * X ^ 2 + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 4 * (X ^ 2 + 2) * (X ^ 4 - 2 * X ^ 2 + 4) *
      (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 2 * (X ^ 2 - 2) * (X ^ 2 + 2) *
      (X ^ 4 - 2 * X ^ 2 + 4) * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * (X ^ 2 - 2) * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
      (X ^ 4 - 2 * X ^ 2 + 4) * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 4 * (X ^ 2 - 2) * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
      (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 4 * (X ^ 2 - 2 * X + 2) * (X ^ 4 - 2 * X ^ 2 + 4) *
      (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring
  · refine ⟨(X - 2) * (X - 1) * X ^ 2 * (X ^ 2 + 2) * (X ^ 2 - 2 * X + 2) *
      (X ^ 4 - 2 * X ^ 2 + 4) * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 4), ?_⟩
    rw [hPoly_factorization]; dsimp only [fourierBlockPoly]; ring

private lemma fourierMat_aeval_blockPoly (χ : Bool × Bool × Bool) :
    Polynomial.aeval (fourierMat χ) (fourierBlockPoly χ) = 0 := by
  rcases χ with ⟨u, v, w⟩
  cases u <;> cases v <;> cases w <;>
    simp only [fourierBlockPoly, map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_X] <;>
    decide

/-- Every $4 \times 4$ Fourier transfer matrix $A_\chi$ ($\chi \in \mathrm{Bool}^3$) is
annihilated by $h(x)$. -/
theorem fourierMat_aeval_hPoly (χ : Bool × Bool × Bool) :
    Polynomial.aeval (fourierMat χ) hPoly = 0 := by
  rcases fourierBlockPoly_dvd_hPoly χ with ⟨q, hq⟩
  rw [hq, map_mul, fourierMat_aeval_blockPoly χ, zero_mul]

/-- The real number $\frac{1}{2}\sqrt{2}\sqrt{3} - \frac{1}{2}\sqrt{2}$ (the root of one of the
printed real linear factors in the source factorization of $h(x)$) is not a root of $h(x)$. -/
theorem printed_hPoly_root_counterexample :
    Polynomial.aeval (((Real.sqrt 2 * Real.sqrt 3 / 2 - Real.sqrt 2 / 2 : ℝ) : ℂ)) hPoly ≠ 0 := by
  set r : ℝ := Real.sqrt 2 * Real.sqrt 3 / 2 - Real.sqrt 2 / 2
  have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_pos : 0 < r := by dsimp only [r]; nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_sq : r ^ 2 = 2 - Real.sqrt 3 := by
    calc
      r ^ 2 = Real.sqrt 2 ^ 2 * (Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 + 1) / 4 := by
        dsimp only [r]; ring
      _ = 2 * (3 - 2 * Real.sqrt 3 + 1) / 4 := by rw [hsq2, hsq3]
      _ = 2 - Real.sqrt 3 := by ring
  have hr_sq_lt : r ^ 2 < 1 := by linarith
  have hr_lt : r < 1 := by nlinarith
  have hr24_lt : r ^ 24 < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt (by decide)
  intro hz
  rcases hPoly_root_pow_24 hz with h0 | h1 | h2 | h24
  · have hre : r = 0 := by exact_mod_cast h0
    linarith
  · have hre : r = 1 := by exact_mod_cast h1
    linarith
  · have hre : r = 2 := by exact_mod_cast h2
    linarith
  · have hre : r ^ 24 = 4096 := by exact_mod_cast h24
    linarith

end MinimalPolynomial

/-! ### Exact formula for $\bar{S}(2^k)$ -/

section PowerTwoFormula

/-- Exact rational closed formula for $\bar{S}(2^k)$ ($k \ge 2$) by residue class modulo $24$. -/
def sbarTwoPowFormula (k : ℕ) : ℚ :=
  let r := k % 24
  if r ∈ ({0, 2, 22} : Finset ℕ) then
    (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r ∈ ({1, 3} : Finset ℕ) then
    (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
  else if r = 11 then
    (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
  else if r ∈ ({14, 16, 18} : Finset ℕ) then
    (2 : ℚ) ^ ((k : ℤ) - 3) + (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r = 17 then
    (2 : ℚ) ^ ((k : ℤ) - 3) + (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
  else if r = 23 then
    (2 : ℚ) ^ ((k : ℤ) - 3) - 3 * (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
  else
    (2 : ℚ) ^ ((k : ℤ) - 3)

/-- Defining formula for `sbarTwoPowFormula`. -/
theorem sbarTwoPowFormula_def (k : ℕ) :
    sbarTwoPowFormula k =
      let r := k % 24
      if r ∈ ({0, 2, 22} : Finset ℕ) then
        (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r ∈ ({1, 3} : Finset ℕ) then
        (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
      else if r = 11 then
        (2 : ℚ) ^ ((k : ℤ) - 3) - (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
      else if r ∈ ({14, 16, 18} : Finset ℕ) then
        (2 : ℚ) ^ ((k : ℤ) - 3) + (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r = 17 then
        (2 : ℚ) ^ ((k : ℤ) - 3) + (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
      else if r = 23 then
        (2 : ℚ) ^ ((k : ℤ) - 3) - 3 * (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
      else (2 : ℚ) ^ ((k : ℤ) - 3) := by
  rfl

/-- Natural-number closed formula for $\bar{S}(2^k)$ ($k \ge 5$) by residue class modulo $24$. -/
def sbarTwoPowFormulaNat (k : ℕ) : ℕ :=
  let r := k % 24
  if r ∈ ({0, 2, 22} : Finset ℕ) then 2 ^ (k - 3) - 2 ^ ((k - 4) / 2)
  else if r ∈ ({1, 3} : Finset ℕ) then 2 ^ (k - 3) - 2 ^ ((k - 3) / 2)
  else if r = 11 then 2 ^ (k - 3) - 2 ^ ((k - 5) / 2)
  else if r ∈ ({14, 16, 18} : Finset ℕ) then 2 ^ (k - 3) + 2 ^ ((k - 4) / 2)
  else if r = 17 then 2 ^ (k - 3) + 2 ^ ((k - 3) / 2)
  else if r = 23 then 2 ^ (k - 3) - 3 * 2 ^ ((k - 5) / 2)
  else 2 ^ (k - 3)

/-- Defining formula for `sbarTwoPowFormulaNat`. -/
theorem sbarTwoPowFormulaNat_def (k : ℕ) :
    sbarTwoPowFormulaNat k =
      let r := k % 24
      if r ∈ ({0, 2, 22} : Finset ℕ) then 2 ^ (k - 3) - 2 ^ ((k - 4) / 2)
      else if r ∈ ({1, 3} : Finset ℕ) then 2 ^ (k - 3) - 2 ^ ((k - 3) / 2)
      else if r = 11 then 2 ^ (k - 3) - 2 ^ ((k - 5) / 2)
      else if r ∈ ({14, 16, 18} : Finset ℕ) then 2 ^ (k - 3) + 2 ^ ((k - 4) / 2)
      else if r = 17 then 2 ^ (k - 3) + 2 ^ ((k - 3) / 2)
      else if r = 23 then 2 ^ (k - 3) - 3 * 2 ^ ((k - 5) / 2)
      else 2 ^ (k - 3) := by
  rfl

private def sbarTwoPowEightInt (k : ℕ) : ℤ :=
  match k % 24 with
  | 0 | 2 | 22 => (2 : ℤ) ^ k - 2 ^ ((k + 2) / 2)
  | 1 | 3 => (2 : ℤ) ^ k - 2 ^ ((k + 3) / 2)
  | 11 => (2 : ℤ) ^ k - 2 ^ ((k + 1) / 2)
  | 14 | 16 | 18 => (2 : ℤ) ^ k + 2 ^ ((k + 2) / 2)
  | 17 => (2 : ℤ) ^ k + 2 ^ ((k + 3) / 2)
  | 23 => (2 : ℤ) ^ k - 3 * 2 ^ ((k + 1) / 2)
  | _ => (2 : ℤ) ^ k

private lemma twoPow_branch_eq {α : Type*} (k : ℕ) (a0 a1 a2 a3 a4 a5 a6 : α) :
    (let r := k % 24
     if r ∈ ({0, 2, 22} : Finset ℕ) then a0
     else if r ∈ ({1, 3} : Finset ℕ) then a1
     else if r = 11 then a2
     else if r ∈ ({14, 16, 18} : Finset ℕ) then a3
     else if r = 17 then a4
     else if r = 23 then a5
     else a6) =
    match k % 24 with
    | 0 | 2 | 22 => a0
    | 1 | 3 => a1
    | 11 => a2
    | 14 | 16 | 18 => a3
    | 17 => a4
    | 23 => a5
    | _ => a6 := by
  have hlt : k % 24 < 24 := Nat.mod_lt k (by decide)
  generalize k % 24 = r at hlt
  interval_cases r <;> simp +decide only [↓reduceIte]

private lemma eight_mul_zpow_two (e : ℤ) (n : ℕ) (h : 3 + e = (n : ℤ)) :
    (8 : ℚ) * (2 : ℚ) ^ e = (2 : ℚ) ^ n := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  calc
    (8 : ℚ) * (2 : ℚ) ^ e = (2 : ℚ) ^ (3 : ℤ) * (2 : ℚ) ^ e := by norm_num
    _ = (2 : ℚ) ^ (3 + e) := (zpow_add₀ h2 3 e).symm
    _ = (2 : ℚ) ^ (n : ℤ) := by rw [h]
    _ = (2 : ℚ) ^ n := zpow_natCast 2 n

private lemma eight_mul_sbarTwoPowFormula (k : ℕ) :
    8 * sbarTwoPowFormula k = (sbarTwoPowEightInt k : ℚ) := by
  rw [sbarTwoPowFormula_def, twoPow_branch_eq]
  dsimp only [sbarTwoPowEightInt]
  have h0 := eight_mul_zpow_two ((k : ℤ) - 3) k (by omega)
  have h3 := eight_mul_zpow_two (((k : ℤ) - 3) / 2) ((k + 3) / 2) (by omega)
  have h4 := eight_mul_zpow_two (((k : ℤ) - 4) / 2) ((k + 2) / 2) (by omega)
  have h5 := eight_mul_zpow_two (((k : ℤ) - 5) / 2) ((k + 1) / 2) (by omega)
  split <;> push_cast <;> linarith

private lemma sbarTwoPowEightInt_add_24 (k : ℕ) :
    sbarTwoPowEightInt (k + 24) - 2 ^ (k + 24) = 4096 * (sbarTwoPowEightInt k - 2 ^ k) := by
  have hmod : (k + 24) % 24 = k % 24 := by omega
  dsimp only [sbarTwoPowEightInt]
  rw [hmod]
  have hd1 : (k + 24 + 1) / 2 = (k + 1) / 2 + 12 := by omega
  have hd2 : (k + 24 + 2) / 2 = (k + 2) / 2 + 12 := by omega
  have hd3 : (k + 24 + 3) / 2 = (k + 3) / 2 + 12 := by omega
  split <;> simp only [hd1, hd2, hd3, pow_add] <;> ring

private lemma sbarTwoPowEightInt_base :
    ∀ j : Fin 24,
      sbarTripleCount0TwoPowEval (false, false, true) (j.val + 2) =
        sbarTwoPowEightInt (j.val + 2) := by
  decide

/-- Period-$24$ dyadic error recurrence for $\bar{S}(2^k)$ ($k \ge 2$). -/
theorem sbarCount_two_pow_add_24 {k : ℕ} (hk : 2 ≤ k) :
    8 * (sbarCount (2 ^ (k + 24)) : ℤ) - 2 ^ (k + 24) =
      4096 * (8 * (sbarCount (2 ^ k) : ℤ) - 2 ^ k) := by
  rw [sbarCount_two_pow_eq_count0 (by omega), sbarCount_two_pow_eq_count0 hk]
  exact sbarTripleCount0_two_pow_add_24 (0, 0, 1) hk

private lemma sbarCount_two_pow_add_24_mul {r : ℕ} (hr : 2 ≤ r) (q : ℕ) :
    8 * (sbarCount (2 ^ (r + 24 * q)) : ℤ) - 2 ^ (r + 24 * q) =
      4096 ^ q * (8 * (sbarCount (2 ^ r) : ℤ) - 2 ^ r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega,
        sbarCount_two_pow_add_24 (by omega), ih, pow_succ']
      ring

private lemma sbarTwoPowEightInt_add_24_mul (r q : ℕ) :
    sbarTwoPowEightInt (r + 24 * q) - 2 ^ (r + 24 * q) =
      4096 ^ q * (sbarTwoPowEightInt r - 2 ^ r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega,
        sbarTwoPowEightInt_add_24, ih, pow_succ']
      ring

private lemma eight_mul_sbarCount_two_pow_eq_int {k : ℕ} (hk : 2 ≤ k) :
    8 * (sbarCount (2 ^ k) : ℤ) = sbarTwoPowEightInt k := by
  let q := (k - 2) / 24
  let j : Fin 24 := ⟨(k - 2) % 24, Nat.mod_lt _ (by decide)⟩
  have hk_eq : k = (j.val + 2) + 24 * q := by dsimp only [q, j]; omega
  rw [hk_eq]
  have h1 := sbarCount_two_pow_add_24_mul (r := j.val + 2) (by omega) q
  have h2 := sbarTwoPowEightInt_add_24_mul (j.val + 2) q
  have hbase : 8 * (sbarCount (2 ^ (j.val + 2)) : ℤ) = sbarTwoPowEightInt (j.val + 2) := by
    rw [sbarCount_two_pow_eq_count0 (by omega),
      eight_mul_sbarTripleCount0_two_pow_eq_eval (0, 0, 1) (by omega)]
    exact sbarTwoPowEightInt_base j
  rw [hbase] at h1
  linarith

/-- Exact closed formula for $\bar{S}(2^k)$ over $\mathbb{Q}$ for all $k \ge 2$. -/
theorem sbarCount_two_pow_formula {k : ℕ} (hk : 2 ≤ k) :
    (sbarCount (2 ^ k) : ℚ) = sbarTwoPowFormula k := by
  have h1 : (8 : ℚ) * (sbarCount (2 ^ k) : ℚ) = 8 * sbarTwoPowFormula k := by
    rw [eight_mul_sbarTwoPowFormula]
    exact_mod_cast eight_mul_sbarCount_two_pow_eq_int hk
  linarith

/-- Exact closed formula for $\bar{S}(2^k)$ over $\mathbb{R}$ for all $k \ge 2$. -/
theorem sbarCount_two_pow_formula_real {k : ℕ} (hk : 2 ≤ k) :
    (sbarCount (2 ^ k) : ℝ) = (sbarTwoPowFormula k : ℝ) := by
  exact_mod_cast sbarCount_two_pow_formula hk

private lemma eight_mul_int_pow_two (a b : ℕ) (h : 3 + a = b) :
    (8 : ℤ) * (2 : ℤ) ^ a = 2 ^ b := by
  rw [show (8 : ℤ) = 2 ^ 3 by decide, ← pow_add, h]

/-- Exact closed formula for $\bar{S}(2^k)$ in $\mathbb{N}$ for all $k \ge 5$. -/
theorem sbarCount_two_pow_formula_nat {k : ℕ} (hk : 5 ≤ k) :
    sbarCount (2 ^ k) = sbarTwoPowFormulaNat k := by
  have h8 : 8 * (sbarTwoPowFormulaNat k : ℤ) = sbarTwoPowEightInt k := by
    have h0 := eight_mul_int_pow_two (k - 3) k (by omega)
    have h3 := eight_mul_int_pow_two ((k - 3) / 2) ((k + 3) / 2) (by omega)
    have h4 := eight_mul_int_pow_two ((k - 4) / 2) ((k + 2) / 2) (by omega)
    have h5 := eight_mul_int_pow_two ((k - 5) / 2) ((k + 1) / 2) (by omega)
    have hle3 : 2 ^ ((k - 3) / 2) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle4 : 2 ^ ((k - 4) / 2) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle5 : 2 ^ ((k - 5) / 2) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc3 : ((2 ^ (k - 3) - 2 ^ ((k - 3) / 2) : ℕ) : ℤ) =
        (2 : ℤ) ^ (k - 3) - (2 : ℤ) ^ ((k - 3) / 2) := by
      rw [Nat.cast_sub hle3]; push_cast; rfl
    have hc4 : ((2 ^ (k - 3) - 2 ^ ((k - 4) / 2) : ℕ) : ℤ) =
        (2 : ℤ) ^ (k - 3) - (2 : ℤ) ^ ((k - 4) / 2) := by
      rw [Nat.cast_sub hle4]; push_cast; rfl
    have hc5 : ((2 ^ (k - 3) - 2 ^ ((k - 5) / 2) : ℕ) : ℤ) =
        (2 : ℤ) ^ (k - 3) - (2 : ℤ) ^ ((k - 5) / 2) := by
      rw [Nat.cast_sub hle5]; push_cast; rfl
    have hc23 : k % 24 = 23 →
        ((2 ^ (k - 3) - 3 * 2 ^ ((k - 5) / 2) : ℕ) : ℤ) =
          (2 : ℤ) ^ (k - 3) - 3 * (2 : ℤ) ^ ((k - 5) / 2) := by
      intro hmod
      have hle23 : 3 * 2 ^ ((k - 5) / 2) ≤ 2 ^ (k - 3) := by
        calc
          3 * 2 ^ ((k - 5) / 2) ≤ 4 * 2 ^ ((k - 5) / 2) := by omega
          _ = 2 ^ ((k - 5) / 2 + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub hle23]; push_cast; rfl
    rw [sbarTwoPowFormulaNat_def, twoPow_branch_eq]
    dsimp only [sbarTwoPowEightInt]
    split
    any_goals (try rw [hc4]); (try rw [hc3]); (try rw [hc5]); push_cast; linarith
    · rename_i hmod
      rw [hc23 hmod]
      linarith
  have heq := eight_mul_sbarCount_two_pow_eq_int (by omega : 2 ≤ k)
  omega

/-- Exact count $\bar{S}(2^3) = 0$. -/
theorem sbarCount_two_pow_three : sbarCount (2 ^ 3) = 0 := by
  have h := eight_mul_sbarCount_two_pow_eq_int (k := 3) (by decide)
  have hv : sbarTwoPowEightInt 3 = 0 := by decide
  omega

/-- Exact count $\bar{S}(2^{27}) = 16773120$. -/
theorem sbarCount_two_pow_27 : sbarCount (2 ^ 27) = 16773120 := by
  have h := eight_mul_sbarCount_two_pow_eq_int (k := 27) (by decide)
  have hv : sbarTwoPowEightInt 27 = 8 * 16773120 := by decide
  omega

/-- Exact count $\bar{S}(2^{51}) = 281474959933440$. -/
theorem sbarCount_two_pow_51 : sbarCount (2 ^ 51) = 281474959933440 := by
  have h := eight_mul_sbarCount_two_pow_eq_int (k := 51) (by decide)
  have hv : sbarTwoPowEightInt 51 = 8 * 281474959933440 := by decide
  omega

/-- Unique solution of the $3 \times 3$ linear system used to determine $c_0, c_1, \tau$ in the
$\bar{S}(2^k)$ recurrence. -/
theorem proof_two_pow_linear_system_solution {c0 c1 tau : ℚ}
    (h1 : 8 * c0 + c1 + tau = 0)
    (h2 : 2 ^ 27 * c0 + c1 + 4096 * tau = 16773120)
    (h3 : 2 ^ 51 * c0 + c1 + 2 ^ 24 * tau = 281474959933440) :
    c0 = 1 / 8 ∧ c1 = 0 ∧ tau = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end PowerTwoFormula

/-! ### Exact formula for $\bar{S}(3 \cdot 2^k)$ -/

section ThreeMulPowerTwoFormula

/-- Exact natural-number closed formula for $\bar{S}(3 \cdot 2^k)$ ($k \ge 5$) by residue class
modulo $24$. -/
def sbarThreeTwoPowFormula (k : ℕ) : ℕ :=
  let r := k % 24
  if r ∈ ({7, 9, 13, 18, 19} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1
  else if r ∈ ({1, 3, 5} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 3) / 2)
  else if r ∈ ({0, 4, 10} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 2) / 2)
  else if r ∈ ({2, 6, 8, 12} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 4) / 2)
  else if r ∈ ({11, 23} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 5) / 2)
  else if r = 14 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 4) / 2)
  else if r = 15 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 1) / 2)
  else if r = 16 then 3 * 2 ^ (k - 3) + 1 + 3 * 2 ^ ((k - 4) / 2)
  else if r = 17 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 3) / 2)
  else if r ∈ ({20, 22} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 3 * 2 ^ ((k - 4) / 2)
  else if r = 21 then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 1) / 2)
  else 3 * 2 ^ (k - 3) + 1

/-- Defining formula for `sbarThreeTwoPowFormula`. -/
theorem sbarThreeTwoPowFormula_def (k : ℕ) :
    sbarThreeTwoPowFormula k =
      let r := k % 24
      if r ∈ ({7, 9, 13, 18, 19} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1
      else if r ∈ ({1, 3, 5} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 3) / 2)
      else if r ∈ ({0, 4, 10} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 2) / 2)
      else if r ∈ ({2, 6, 8, 12} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 4) / 2)
      else if r ∈ ({11, 23} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 5) / 2)
      else if r = 14 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 4) / 2)
      else if r = 15 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 1) / 2)
      else if r = 16 then 3 * 2 ^ (k - 3) + 1 + 3 * 2 ^ ((k - 4) / 2)
      else if r = 17 then 3 * 2 ^ (k - 3) + 1 + 2 ^ ((k - 3) / 2)
      else if r ∈ ({20, 22} : Finset ℕ) then 3 * 2 ^ (k - 3) + 1 - 3 * 2 ^ ((k - 4) / 2)
      else if r = 21 then 3 * 2 ^ (k - 3) + 1 - 2 ^ ((k - 1) / 2)
      else 3 * 2 ^ (k - 3) + 1 := by
  rfl

/-- Exact rational closed formula for $\bar{S}(3 \cdot 2^k)$ ($k \ge 2$) by residue class
modulo $24$. -/
def sbarThreeTwoPowFormulaRat (k : ℕ) : ℚ :=
  let r := k % 24
  if r ∈ ({7, 9, 13, 18, 19} : Finset ℕ) then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1
  else if r ∈ ({1, 3, 5} : Finset ℕ) then
    3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
  else if r ∈ ({0, 4, 10} : Finset ℕ) then
    3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 2) / 2)
  else if r ∈ ({2, 6, 8, 12} : Finset ℕ) then
    3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r ∈ ({11, 23} : Finset ℕ) then
    3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
  else if r = 14 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r = 15 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 1) / 2)
  else if r = 16 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + 3 * (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r = 17 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
  else if r ∈ ({20, 22} : Finset ℕ) then
    3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - 3 * (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
  else if r = 21 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 1) / 2)
  else 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1

/-- Defining formula for `sbarThreeTwoPowFormulaRat`. -/
theorem sbarThreeTwoPowFormulaRat_def (k : ℕ) :
    sbarThreeTwoPowFormulaRat k =
      let r := k % 24
      if r ∈ ({7, 9, 13, 18, 19} : Finset ℕ) then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1
      else if r ∈ ({1, 3, 5} : Finset ℕ) then
        3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
      else if r ∈ ({0, 4, 10} : Finset ℕ) then
        3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 2) / 2)
      else if r ∈ ({2, 6, 8, 12} : Finset ℕ) then
        3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r ∈ ({11, 23} : Finset ℕ) then
        3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 5) / 2)
      else if r = 14 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r = 15 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 1) / 2)
      else if r = 16 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + 3 * (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r = 17 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 + (2 : ℚ) ^ (((k : ℤ) - 3) / 2)
      else if r ∈ ({20, 22} : Finset ℕ) then
        3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - 3 * (2 : ℚ) ^ (((k : ℤ) - 4) / 2)
      else if r = 21 then 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 - (2 : ℚ) ^ (((k : ℤ) - 1) / 2)
      else 3 * (2 : ℚ) ^ ((k : ℤ) - 3) + 1 := by
  rfl

private def sbarThreeTwoPowEightInt (k : ℕ) : ℤ :=
  match k % 24 with
  | 0 | 4 | 10 => 3 * (2 : ℤ) ^ k - 2 ^ ((k + 4) / 2)
  | 1 | 3 | 5 => 3 * (2 : ℤ) ^ k - 2 ^ ((k + 3) / 2)
  | 2 | 6 | 8 | 12 => 3 * (2 : ℤ) ^ k - 2 ^ ((k + 2) / 2)
  | 11 | 23 => 3 * (2 : ℤ) ^ k - 2 ^ ((k + 1) / 2)
  | 14 => 3 * (2 : ℤ) ^ k + 2 ^ ((k + 2) / 2)
  | 15 => 3 * (2 : ℤ) ^ k + 2 ^ ((k + 5) / 2)
  | 16 => 3 * (2 : ℤ) ^ k + 3 * 2 ^ ((k + 2) / 2)
  | 17 => 3 * (2 : ℤ) ^ k + 2 ^ ((k + 3) / 2)
  | 20 | 22 => 3 * (2 : ℤ) ^ k - 3 * 2 ^ ((k + 2) / 2)
  | 21 => 3 * (2 : ℤ) ^ k - 2 ^ ((k + 5) / 2)
  | _ => 3 * (2 : ℤ) ^ k

private lemma threeTwoPow_branch_eq {α : Type*} (k : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (let r := k % 24
     if r ∈ ({7, 9, 13, 18, 19} : Finset ℕ) then a0
     else if r ∈ ({1, 3, 5} : Finset ℕ) then a1
     else if r ∈ ({0, 4, 10} : Finset ℕ) then a2
     else if r ∈ ({2, 6, 8, 12} : Finset ℕ) then a3
     else if r ∈ ({11, 23} : Finset ℕ) then a4
     else if r = 14 then a5
     else if r = 15 then a6
     else if r = 16 then a7
     else if r = 17 then a8
     else if r ∈ ({20, 22} : Finset ℕ) then a9
     else if r = 21 then a10
     else a0) =
    match k % 24 with
    | 0 | 4 | 10 => a2
    | 1 | 3 | 5 => a1
    | 2 | 6 | 8 | 12 => a3
    | 11 | 23 => a4
    | 14 => a5
    | 15 => a6
    | 16 => a7
    | 17 => a8
    | 20 | 22 => a9
    | 21 => a10
    | _ => a0 := by
  have hlt : k % 24 < 24 := Nat.mod_lt k (by decide)
  generalize k % 24 = r at hlt
  interval_cases r <;> simp +decide only [↓reduceIte]

private lemma eight_mul_sbarThreeTwoPowFormulaRat (k : ℕ) :
    8 * (sbarThreeTwoPowFormulaRat k - 1) = (sbarThreeTwoPowEightInt k : ℚ) := by
  rw [sbarThreeTwoPowFormulaRat_def, threeTwoPow_branch_eq]
  dsimp only [sbarThreeTwoPowEightInt]
  have h0 := eight_mul_zpow_two ((k : ℤ) - 3) k (by omega)
  have h1 := eight_mul_zpow_two (((k : ℤ) - 1) / 2) ((k + 5) / 2) (by omega)
  have h2 := eight_mul_zpow_two (((k : ℤ) - 2) / 2) ((k + 4) / 2) (by omega)
  have h3 := eight_mul_zpow_two (((k : ℤ) - 3) / 2) ((k + 3) / 2) (by omega)
  have h4 := eight_mul_zpow_two (((k : ℤ) - 4) / 2) ((k + 2) / 2) (by omega)
  have h5 := eight_mul_zpow_two (((k : ℤ) - 5) / 2) ((k + 1) / 2) (by omega)
  split <;> push_cast <;> linarith

private lemma sbarThreeTwoPowEightInt_add_24 (k : ℕ) :
    sbarThreeTwoPowEightInt (k + 24) - 3 * 2 ^ (k + 24) =
      4096 * (sbarThreeTwoPowEightInt k - 3 * 2 ^ k) := by
  have hmod : (k + 24) % 24 = k % 24 := by omega
  dsimp only [sbarThreeTwoPowEightInt]
  rw [hmod]
  have hd1 : (k + 24 + 1) / 2 = (k + 1) / 2 + 12 := by omega
  have hd2 : (k + 24 + 2) / 2 = (k + 2) / 2 + 12 := by omega
  have hd3 : (k + 24 + 3) / 2 = (k + 3) / 2 + 12 := by omega
  have hd4 : (k + 24 + 4) / 2 = (k + 4) / 2 + 12 := by omega
  have hd5 : (k + 24 + 5) / 2 = (k + 5) / 2 + 12 := by omega
  split <;> simp only [hd1, hd2, hd3, hd4, hd5, pow_add] <;> ring

private lemma sbarThreeTwoPowEightInt_base :
    ∀ j : Fin 24,
      sbarTripleCount0ThreeTwoPowEval (false, false, true) (j.val + 2) =
        sbarThreeTwoPowEightInt (j.val + 2) := by
  decide

/-- Period-$24$ dyadic error recurrence for $\bar{S}(3 \cdot 2^k)$ ($k \ge 2$). -/
theorem sbarCount_three_mul_two_pow_add_24 {k : ℕ} (hk : 2 ≤ k) :
    8 * ((sbarCount (3 * 2 ^ (k + 24)) : ℤ) - 1) - 3 * 2 ^ (k + 24) =
      4096 * (8 * ((sbarCount (3 * 2 ^ k) : ℤ) - 1) - 3 * 2 ^ k) := by
  rw [sbarCount_three_mul_two_pow_eq_count0_add_one (by omega),
    sbarCount_three_mul_two_pow_eq_count0_add_one hk]
  push_cast
  simp only [add_sub_cancel_right]
  exact sbarTripleCount0_three_mul_two_pow_add_24 (0, 0, 1) hk

private lemma sbarCount_three_mul_two_pow_add_24_mul {r : ℕ} (hr : 2 ≤ r) (q : ℕ) :
    8 * ((sbarCount (3 * 2 ^ (r + 24 * q)) : ℤ) - 1) - 3 * 2 ^ (r + 24 * q) =
      4096 ^ q * (8 * ((sbarCount (3 * 2 ^ r) : ℤ) - 1) - 3 * 2 ^ r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega,
        sbarCount_three_mul_two_pow_add_24 (by omega), ih, pow_succ']
      ring

private lemma sbarThreeTwoPowEightInt_add_24_mul (r q : ℕ) :
    sbarThreeTwoPowEightInt (r + 24 * q) - 3 * 2 ^ (r + 24 * q) =
      4096 ^ q * (sbarThreeTwoPowEightInt r - 3 * 2 ^ r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 24 * (q + 1) = (r + 24 * q) + 24 by omega,
        sbarThreeTwoPowEightInt_add_24, ih, pow_succ']
      ring

private lemma eight_mul_sbarCount_three_mul_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    8 * ((sbarCount (3 * 2 ^ k) : ℤ) - 1) = sbarThreeTwoPowEightInt k := by
  let q := (k - 2) / 24
  let j : Fin 24 := ⟨(k - 2) % 24, Nat.mod_lt _ (by decide)⟩
  have hk_eq : k = (j.val + 2) + 24 * q := by dsimp only [q, j]; omega
  rw [hk_eq]
  have h1 := sbarCount_three_mul_two_pow_add_24_mul (r := j.val + 2) (by omega) q
  have h2 := sbarThreeTwoPowEightInt_add_24_mul (j.val + 2) q
  have hbase :
      8 * ((sbarCount (3 * 2 ^ (j.val + 2)) : ℤ) - 1) = sbarThreeTwoPowEightInt (j.val + 2) := by
    rw [sbarCount_three_mul_two_pow_eq_count0_add_one (by omega)]
    push_cast
    rw [add_sub_cancel_right,
      eight_mul_sbarTripleCount0_three_mul_two_pow_eq_eval (0, 0, 1) (by omega)]
    exact sbarThreeTwoPowEightInt_base j
  rw [hbase] at h1
  linarith

/-- Exact closed formula for $\bar{S}(3 \cdot 2^k)$ in $\mathbb{N}$ for all $k \ge 5$. -/
theorem sbarCount_three_mul_two_pow_formula {k : ℕ} (hk : 5 ≤ k) :
    sbarCount (3 * 2 ^ k) = sbarThreeTwoPowFormula k := by
  have h8 : 8 * ((sbarThreeTwoPowFormula k : ℤ) - 1) = sbarThreeTwoPowEightInt k := by
    have h0 := eight_mul_int_pow_two (k - 3) k (by omega)
    have h1 := eight_mul_int_pow_two ((k - 1) / 2) ((k + 5) / 2) (by omega)
    have h2 := eight_mul_int_pow_two ((k - 2) / 2) ((k + 4) / 2) (by omega)
    have h3 := eight_mul_int_pow_two ((k - 3) / 2) ((k + 3) / 2) (by omega)
    have h4 := eight_mul_int_pow_two ((k - 4) / 2) ((k + 2) / 2) (by omega)
    have h5 := eight_mul_int_pow_two ((k - 5) / 2) ((k + 1) / 2) (by omega)
    have hc : ∀ {m : ℕ}, m ≤ 3 * 2 ^ (k - 3) + 1 →
        ((3 * 2 ^ (k - 3) + 1 - m : ℕ) : ℤ) = 3 * (2 : ℤ) ^ (k - 3) + 1 - (m : ℤ) := by
      intro m hm
      rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_ofNat, Nat.cast_one]
    have hle1 : 2 ^ ((k - 1) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 1) / 2 ≤ k - 3 by omega)
      omega
    have hle2 : 2 ^ ((k - 2) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 2) / 2 ≤ k - 3 by omega)
      omega
    have hle3 : 2 ^ ((k - 3) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 3) / 2 ≤ k - 3 by omega)
      omega
    have hle4 : 2 ^ ((k - 4) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 4) / 2 ≤ k - 3 by omega)
      omega
    have hle4' : 3 * 2 ^ ((k - 4) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 4) / 2 ≤ k - 3 by omega)
      omega
    have hle5 : 2 ^ ((k - 5) / 2) ≤ 3 * 2 ^ (k - 3) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show (k - 5) / 2 ≤ k - 3 by omega)
      omega
    have e1 := hc hle1
    have e2 := hc hle2
    have e3 := hc hle3
    have e4 := hc hle4
    have e4' := hc hle4'
    have e5 := hc hle5
    rw [sbarThreeTwoPowFormula_def, threeTwoPow_branch_eq]
    dsimp only [sbarThreeTwoPowEightInt]
    split <;>
      (try rw [e1]) <;> (try rw [e2]) <;> (try rw [e3]) <;>
      (try rw [e4]) <;> (try rw [e4']) <;> (try rw [e5]) <;>
      push_cast <;> linarith
  have heq := eight_mul_sbarCount_three_mul_two_pow_sub_one (by omega : 2 ≤ k)
  omega

/-- Exact closed formula for $\bar{S}(3 \cdot 2^k)$ over $\mathbb{Q}$ for all $k \ge 2$. -/
theorem sbarCount_three_mul_two_pow_formula_rat {k : ℕ} (hk : 2 ≤ k) :
    (sbarCount (3 * 2 ^ k) : ℚ) = sbarThreeTwoPowFormulaRat k := by
  have h1 : (8 : ℚ) * ((sbarCount (3 * 2 ^ k) : ℚ) - 1) =
      8 * (sbarThreeTwoPowFormulaRat k - 1) := by
    rw [eight_mul_sbarThreeTwoPowFormulaRat]
    exact_mod_cast eight_mul_sbarCount_three_mul_two_pow_sub_one hk
  linarith

/-- Exact closed formula for $\bar{S}(3 \cdot 2^k)$ over $\mathbb{R}$ for all $k \ge 5$. -/
theorem sbarCount_three_mul_two_pow_formula_real {k : ℕ} (hk : 5 ≤ k) :
    (sbarCount (3 * 2 ^ k) : ℝ) = (sbarThreeTwoPowFormula k : ℝ) := by
  exact_mod_cast sbarCount_three_mul_two_pow_formula hk

/-- Exact count $\bar{S}(3 \cdot 2^3) = 3$. -/
theorem sbarCount_three_mul_two_pow_three : sbarCount (3 * 2 ^ 3) = 3 := by
  have h := eight_mul_sbarCount_three_mul_two_pow_sub_one (k := 3) (by decide)
  have hv : sbarThreeTwoPowEightInt 3 = 16 := by decide
  omega

/-- Exact count $\bar{S}(3 \cdot 2^{27}) = 50327553$. -/
theorem sbarCount_three_mul_two_pow_27 : sbarCount (3 * 2 ^ 27) = 50327553 := by
  have h := eight_mul_sbarCount_three_mul_two_pow_sub_one (k := 27) (by decide)
  have hv : sbarThreeTwoPowEightInt 27 = 8 * (50327553 - 1) := by decide
  omega

/-- Exact count $\bar{S}(3 \cdot 2^{51}) = 844424913354753$. -/
theorem sbarCount_three_mul_two_pow_51 : sbarCount (3 * 2 ^ 51) = 844424913354753 := by
  have h := eight_mul_sbarCount_three_mul_two_pow_sub_one (k := 51) (by decide)
  have hv : sbarThreeTwoPowEightInt 51 = 8 * (844424913354753 - 1) := by decide
  omega

/-- Unique solution of the $3 \times 3$ linear system in the $\bar{S}(3 \cdot 2^k)$ proof,
confirming $c_0 = 3/8$, $c_1 = 1$ (rather than $0$), and $\tau = -1$. -/
theorem proof_three_two_pow_linear_system_solution {c0 c1 tau : ℚ}
    (h1 : 8 * c0 + c1 + tau = 3)
    (h2 : 2 ^ 27 * c0 + c1 + 4096 * tau = 50327553)
    (h3 : 2 ^ 51 * c0 + c1 + 2 ^ 24 * tau = 844424913354753) :
    c0 = 3 / 8 ∧ c1 = 1 ∧ tau = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ThreeMulPowerTwoFormula

end Papers.arxiv_2203_16469
