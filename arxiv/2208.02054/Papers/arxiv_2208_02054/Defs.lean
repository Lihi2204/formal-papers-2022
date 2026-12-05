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

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.Fourier.EgervarySzaszUniqueness
public import PaperLib.Analysis.UnivalentFunctions.TypicallyReal
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2208_02054.AlternatingTail

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevIIDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Positivity

/-!
# Definitions and Extremal Polynomial Infrastructure for Odd Univalent Polynomials

Core definitions, algebraic identities, trigonometric formulas, and intended-domain witnesses for
the extremal problem of Dmitrishin, Gray, Stokolos, and Tarasenko on normalized odd univalent real
polynomials (`arXiv:2208.02054`, `2022-08-03`):

1. **Odd real polynomials and function-theoretic classes**:
   `Papers.arxiv_2208_02054.oddRealPoly`,
   `Papers.arxiv_2208_02054.IsNormalizedOddRealPoly`,
   `Papers.arxiv_2208_02054.IsOddSchlichtPoly`,
   `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly`, and
   `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly`, together with the equivalence between the
   semidisc-to-right-half-plane class and typically real rotations and the inclusion of normalized
   odd schlicht polynomials into both classes.
2. **Objective functional and optimal value**:
   `Papers.arxiv_2208_02054.imagEvalAtI`, `Papers.arxiv_2208_02054.extremalValue`,
   `Papers.arxiv_2208_02054.schlichtMinValue`, and
   `Papers.arxiv_2208_02054.semidiscMinValue`.
3. **Extremal coefficients and polynomial**:
   `Papers.arxiv_2208_02054.extCoeff` (defined via ratios of Chebyshev second-kind polynomial
   derivatives $U'_{2(N-s)}(\cos(\pi / (2N + 2))) / U'_{2N}(\cos(\pi / (2N + 2)))$), trigonometric
   and Egerváry--Szász sum representations, strict positivity, top-coefficient closed form, and
   `Papers.arxiv_2208_02054.extPolynomial` attaining
   `Papers.arxiv_2208_02054.extremalValue` at `Complex.I`.
4. **Non-degenerate intended-domain witnesses and semidisc-polynomial properties**:
   `Papers.arxiv_2208_02054.isOddSchlichtPoly_X`,
   `Papers.arxiv_2208_02054.isOddSchlichtPoly_X_sub_third_cube`,
   `Papers.arxiv_2208_02054.coeff_im_eq_zero_of_mapsTo_semidisc_rhp`,
   `Papers.arxiv_2208_02054.exists_real_poly_of_mapsTo_semidisc_rhp`,
   `Papers.arxiv_2208_02054.mapsTo_semidisc_rhp_sub_cube`,
   `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_X_sub_cube`, and
   `Papers.arxiv_2208_02054.not_mapsTo_semidisc_rhp_pow_three`.

## Main declarations

* `Papers.arxiv_2208_02054.oddRealPoly`,
  `Papers.arxiv_2208_02054.IsNormalizedOddRealPoly`,
  `Papers.arxiv_2208_02054.isNormalizedOddRealPoly_coeff_iff`.
* `Papers.arxiv_2208_02054.IsOddSchlichtPoly`,
  `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly`,
  `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.IsOddSchlichtPoly.isOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.IsOddSchlichtPoly.isOddSemidiscRHPPoly`.
* `Papers.arxiv_2208_02054.imagEvalAtI`, `Papers.arxiv_2208_02054.extremalValue`,
  `Papers.arxiv_2208_02054.schlichtMinValue`, `Papers.arxiv_2208_02054.semidiscMinValue`.
* `Papers.arxiv_2208_02054.extCoeff`,
  `Papers.arxiv_2208_02054.derivative_U_two_mul_eval_cos_pos`,
  `Papers.arxiv_2208_02054.extCoeff_eq_sin_div`,
  `Papers.arxiv_2208_02054.extCoeff_eq_egervarySzasz_add`,
  `Papers.arxiv_2208_02054.extCoeff_pos`, `Papers.arxiv_2208_02054.extCoeff_top`,
  `Papers.arxiv_2208_02054.extPolynomial`,
  `Papers.arxiv_2208_02054.imagEvalAtI_extPolynomial`.
* `Papers.arxiv_2208_02054.isOddSchlichtPoly_X`,
  `Papers.arxiv_2208_02054.isOddSchlichtPoly_X_sub_third_cube`,
  `Papers.arxiv_2208_02054.coeff_im_eq_zero_of_mapsTo_semidisc_rhp`,
  `Papers.arxiv_2208_02054.exists_real_poly_of_mapsTo_semidisc_rhp`,
  `Papers.arxiv_2208_02054.mapsTo_semidisc_rhp_sub_cube`,
  `Papers.arxiv_2208_02054.isOddSemidiscRHPPoly_X_sub_cube`,
  `Papers.arxiv_2208_02054.not_mapsTo_semidisc_rhp_pow_three`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* `\label{jn}`: `Papers.arxiv_2208_02054.oddRealPoly`,
  `Papers.arxiv_2208_02054.IsNormalizedOddRealPoly`,
  `Papers.arxiv_2208_02054.IsOddSchlichtPoly`, `Papers.arxiv_2208_02054.imagEvalAtI`,
  `Papers.arxiv_2208_02054.schlichtMinValue`.
* `\label{01}` and `\label{extr2}`: `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly`,
  `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly`,
  `Papers.arxiv_2208_02054.semidiscMinValue`, `Papers.arxiv_2208_02054.extremalValue`,
  `Papers.arxiv_2208_02054.extCoeff`, `Papers.arxiv_2208_02054.extPolynomial`,
  `Papers.arxiv_2208_02054.extCoeff_eq_sin_div`,
  `Papers.arxiv_2208_02054.extCoeff_eq_egervarySzasz_add`,
  `Papers.arxiv_2208_02054.extCoeff_top`,
  `Papers.arxiv_2208_02054.imagEvalAtI_extPolynomial`,
  `Papers.arxiv_2208_02054.coeff_im_eq_zero_of_mapsTo_semidisc_rhp`,
  `Papers.arxiv_2208_02054.exists_real_poly_of_mapsTo_semidisc_rhp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02054

open Metric Set
open scoped Polynomial

/-! ### 1. Odd real polynomials and univalent / semidisc / typically real classes -/

/-- The odd real polynomial $\sum_{j=0}^{N-1} a_j X^{2j+1}$ with coefficients `a 0, ..., a (N - 1)`
supported on odd degrees `1, 3, ..., 2 * N - 1`. -/
noncomputable def oddRealPoly (N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, Polynomial.C (a j) * Polynomial.X ^ (2 * j + 1)

/-- Definitional formula for `Papers.arxiv_2208_02054.oddRealPoly`. -/
theorem oddRealPoly_def (N : ℕ) (a : ℕ → ℝ) :
    oddRealPoly N a = ∑ j ∈ Finset.range N, Polynomial.C (a j) * Polynomial.X ^ (2 * j + 1) := by
  rfl

@[simp]
theorem oddRealPoly_zero (a : ℕ → ℝ) : oddRealPoly 0 a = 0 := by
  simp [oddRealPoly_def]

/-- For `N = 1`, `oddRealPoly 1 a` is the linear monomial `C (a 0) * X`. -/
theorem oddRealPoly_one (a : ℕ → ℝ) :
    oddRealPoly 1 a = Polynomial.C (a 0) * Polynomial.X := by
  simp [oddRealPoly_def]

/-- Stepwise expansion of `oddRealPoly (N + 1) a`. -/
theorem oddRealPoly_succ (N : ℕ) (a : ℕ → ℝ) :
    oddRealPoly (N + 1) a =
      oddRealPoly N a + Polynomial.C (a N) * Polynomial.X ^ (2 * N + 1) := by
  rw [oddRealPoly_def, Finset.sum_range_succ, ← oddRealPoly_def]

/-- Coefficient formula for `oddRealPoly N a` at any degree `k : ℕ`. -/
theorem oddRealPoly_coeff (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (oddRealPoly N a).coeff k = if k % 2 = 1 ∧ k / 2 < N then a (k / 2) else 0 := by
  rw [oddRealPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rcases h with ⟨hmod, hlt⟩
    rw [Finset.sum_eq_single (k / 2)]
    · exact ite_eq_left (by omega)
    · intro j _ hj
      exact ite_eq_right (by omega)
    · intro hmem
      exact absurd (Finset.mem_range.mpr hlt) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    refine ite_eq_right fun hkj ↦ ?_
    exact h ⟨by omega, by omega⟩

@[simp]
theorem oddRealPoly_coeff_two_mul_add_one (N : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (oddRealPoly N a).coeff (2 * j + 1) = if j < N then a j else 0 := by
  rw [oddRealPoly_coeff]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [h1, h2]

@[simp]
theorem oddRealPoly_coeff_two_mul (N : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (oddRealPoly N a).coeff (2 * j) = 0 := by
  rw [oddRealPoly_coeff]
  have h1 : (2 * j) % 2 = 0 := by omega
  simp [h1]

/-- All even-degree coefficients of `oddRealPoly N a` vanish. -/
theorem oddRealPoly_coeff_even {N : ℕ} {a : ℕ → ℝ} {k : ℕ} (hk : Even k) :
    (oddRealPoly N a).coeff k = 0 := by
  rcases hk with ⟨j, rfl⟩
  simpa [two_mul] using oddRealPoly_coeff_two_mul N a j

/-- All coefficients of `oddRealPoly N a` in degree `k ≥ 2 * N` vanish. -/
theorem oddRealPoly_coeff_of_two_mul_le {N : ℕ} {a : ℕ → ℝ} {k : ℕ} (hk : 2 * N ≤ k) :
    (oddRealPoly N a).coeff k = 0 := by
  rw [oddRealPoly_coeff, ite_eq_right (by omega)]

/-- Two odd real polynomials of order `N` coincide if and only if their first `N` coefficients
coincide. -/
theorem oddRealPoly_eq_iff {N : ℕ} {a b : ℕ → ℝ} :
    oddRealPoly N a = oddRealPoly N b ↔ ∀ j < N, a j = b j := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun P : ℝ[X] ↦ P.coeff (2 * j + 1)) h
    simpa [hj] using hc
  · rw [oddRealPoly_def, oddRealPoly_def]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

/-- Real evaluation formula for `oddRealPoly N a`. -/
theorem oddRealPoly_eval (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (oddRealPoly N a).eval x = ∑ j ∈ Finset.range N, a j * x ^ (2 * j + 1) := by
  simp [oddRealPoly_def, Polynomial.eval_finsetSum]

/-- Complex evaluation formula for `oddRealPoly N a` mapped along `algebraMap ℝ ℂ`. -/
theorem oddRealPoly_complex_eval (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z =
      ∑ j ∈ Finset.range N, (a j : ℂ) * z ^ (2 * j + 1) := by
  rw [oddRealPoly_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Odd symmetry of `oddRealPoly N a` under real negation. -/
theorem oddRealPoly_eval_neg (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (oddRealPoly N a).eval (-x) = -(oddRealPoly N a).eval x := by
  rw [oddRealPoly_eval, oddRealPoly_eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Odd.neg_pow ⟨j, rfl⟩, mul_neg]

/-- Odd symmetry of `oddRealPoly N a` under complex negation. -/
theorem oddRealPoly_complex_eval_neg (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval (-z) =
      -((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z := by
  rw [oddRealPoly_complex_eval, oddRealPoly_complex_eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Odd.neg_pow ⟨j, rfl⟩, mul_neg]

/-- Conjugate symmetry of `oddRealPoly N a` on `ℂ`. -/
theorem oddRealPoly_complex_eval_conj (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z) := by
  rw [oddRealPoly_complex_eval, oddRealPoly_complex_eval, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Real part of `oddRealPoly N a` along the unit circle `exp (t * I)`. -/
theorem oddRealPoly_complex_eval_exp_re (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re =
      ∑ j ∈ Finset.range N, a j * Real.cos ((2 * (j : ℝ) + 1) * t) := by
  rw [oddRealPoly_complex_eval, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul,
    show ((2 * j + 1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) =
      (((2 * (j : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `oddRealPoly N a` along the unit circle `exp (t * I)`. -/
theorem oddRealPoly_complex_eval_exp_im (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).im =
      ∑ j ∈ Finset.range N, a j * Real.sin ((2 * (j : ℝ) + 1) * t) := by
  rw [oddRealPoly_complex_eval, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul,
    show ((2 * j + 1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) =
      (((2 * (j : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Polynomial oddness `P.comp (-X) = -P` for `oddRealPoly N a`. -/
theorem oddRealPoly_comp_neg_X (N : ℕ) (a : ℕ → ℝ) :
    (oddRealPoly N a).comp (-Polynomial.X) = -oddRealPoly N a := by
  ext k
  rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_neg]
  rcases Nat.even_or_odd k with heven | hodd
  · rw [oddRealPoly_coeff_even heven]
    simp
  · rw [hodd.neg_one_pow]
    ring

/-- Complex derivative at the origin of `oddRealPoly N a` for `1 ≤ N`. -/
theorem oddRealPoly_deriv_zero {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    deriv (fun z : ℂ ↦ ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval z) 0 = (a 0 : ℂ) := by
  rw [Polynomial.deriv, Polynomial.derivative_map,
    show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm, Polynomial.eval_map_apply,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  have h1 : (oddRealPoly N a).coeff 1 = a 0 := by
    simpa [show 0 < N by omega] using oddRealPoly_coeff_two_mul_add_one N a 0
  simp [h1]

/-- Predicate for normalized odd real polynomials $F(X) = \sum_{j=0}^{N-1} a_j X^{2j+1}$ with
linear coefficient $a_0 = 1$. -/
def IsNormalizedOddRealPoly (N : ℕ) (F : ℝ[X]) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = 1 ∧ F = oddRealPoly N a

/-- Definitional formula for `Papers.arxiv_2208_02054.IsNormalizedOddRealPoly`. -/
theorem isNormalizedOddRealPoly_def (N : ℕ) (F : ℝ[X]) :
    IsNormalizedOddRealPoly N F = (∃ a : ℕ → ℝ, a 0 = 1 ∧ F = oddRealPoly N a) := by
  rfl

@[simp, grind =]
theorem isNormalizedOddRealPoly_iff {N : ℕ} {F : ℝ[X]} :
    IsNormalizedOddRealPoly N F ↔ ∃ a : ℕ → ℝ, a 0 = 1 ∧ F = oddRealPoly N a := by
  rfl

/-- Coefficient characterization of `IsNormalizedOddRealPoly N F` when `1 ≤ N`: linear coefficient
`1`, vanishing even coefficients, and vanishing coefficients in degrees `≥ 2 * N`. -/
theorem isNormalizedOddRealPoly_coeff_iff {N : ℕ} {F : ℝ[X]} (hN : 1 ≤ N) :
    IsNormalizedOddRealPoly N F ↔
      F.coeff 1 = 1 ∧ (∀ k, Even k → F.coeff k = 0) ∧ ∀ k, 2 * N ≤ k → F.coeff k = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha0, rfl⟩
    refine ⟨?_, fun k hk ↦ oddRealPoly_coeff_even hk,
      fun k hk ↦ oddRealPoly_coeff_of_two_mul_le hk⟩
    simpa [show 0 < N by omega, ha0] using oddRealPoly_coeff_two_mul_add_one N a 0
  · rintro ⟨hc1, heven, hhigh⟩
    refine ⟨fun j ↦ F.coeff (2 * j + 1), by simpa using hc1, ?_⟩
    ext k
    rcases Nat.even_or_odd k with hk | ⟨j, rfl⟩
    · rw [heven k hk, oddRealPoly_coeff_even hk]
    · rw [oddRealPoly_coeff_two_mul_add_one]
      split_ifs with hj
      · rfl
      · exact hhigh (2 * j + 1) (by omega)

/-- Complex evaluation of a normalized odd real polynomial vanishes at `0`. -/
theorem IsNormalizedOddRealPoly.eval_zero {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) :
    (F.map (algebraMap ℝ ℂ)).eval 0 = 0 := by
  rcases hF with ⟨a, -, rfl⟩
  rw [oddRealPoly_complex_eval]
  simp

/-- Real evaluation of a normalized odd real polynomial vanishes at `0`. -/
theorem IsNormalizedOddRealPoly.real_eval_zero {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) :
    F.eval 0 = 0 := by
  rcases hF with ⟨a, -, rfl⟩
  rw [oddRealPoly_eval]
  simp

/-- Complex derivative at `0` of a normalized odd real polynomial equals `1` when `1 ≤ N`. -/
theorem IsNormalizedOddRealPoly.deriv_zero {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) (hN : 1 ≤ N) :
    deriv (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) 0 = 1 := by
  rcases hF with ⟨a, ha0, rfl⟩
  rw [oddRealPoly_deriv_zero hN a, ha0, Complex.ofReal_one]

/-- Polynomial oddness `F.comp (-X) = -F` for a normalized odd real polynomial. -/
theorem IsNormalizedOddRealPoly.comp_neg_X {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) :
    F.comp (-Polynomial.X) = -F := by
  rcases hF with ⟨a, -, rfl⟩
  exact oddRealPoly_comp_neg_X N a

/-- Complex oddness `F_ℂ(-z) = -F_ℂ(z)` for a normalized odd real polynomial. -/
theorem IsNormalizedOddRealPoly.eval_neg {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) (z : ℂ) :
    (F.map (algebraMap ℝ ℂ)).eval (-z) = -(F.map (algebraMap ℝ ℂ)).eval z := by
  rcases hF with ⟨a, -, rfl⟩
  exact oddRealPoly_complex_eval_neg N a z

/-- Real oddness `F(-x) = -F(x)` for a normalized odd real polynomial. -/
theorem IsNormalizedOddRealPoly.real_eval_neg {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) (x : ℝ) :
    F.eval (-x) = -F.eval x := by
  rcases hF with ⟨a, -, rfl⟩
  exact oddRealPoly_eval_neg N a x

/-- Complex conjugate symmetry `F_ℂ(conj z) = conj (F_ℂ(z))` for a normalized odd real
polynomial. -/
theorem IsNormalizedOddRealPoly.eval_conj {N : ℕ} {F : ℝ[X]}
    (hF : IsNormalizedOddRealPoly N F) (z : ℂ) :
    (F.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((F.map (algebraMap ℝ ℂ)).eval z) := by
  rcases hF with ⟨a, -, rfl⟩
  exact oddRealPoly_complex_eval_conj N a z

/-- Normalized odd real polynomials of order `N` that are univalent (*schlicht*) on the open unit
disc `Metric.ball (0 : ℂ) 1`. -/
def IsOddSchlichtPoly (N : ℕ) (F : ℝ[X]) : Prop :=
  IsNormalizedOddRealPoly N F ∧ Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)

/-- Definitional formula for `Papers.arxiv_2208_02054.IsOddSchlichtPoly`. -/
theorem isOddSchlichtPoly_def (N : ℕ) (F : ℝ[X]) :
    IsOddSchlichtPoly N F =
      (IsNormalizedOddRealPoly N F ∧
        Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)) := by
  rfl

@[simp, grind =]
theorem isOddSchlichtPoly_iff {N : ℕ} {F : ℝ[X]} :
    IsOddSchlichtPoly N F ↔
      IsNormalizedOddRealPoly N F ∧
        Complex.IsSchlicht (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) := by
  rfl

/-- Normalized odd real polynomials of order `N` mapping the open right unit semidisc
`{z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re}` into the open right half-plane `{w : ℂ | 0 < w.re}`. -/
def IsOddSemidiscRHPPoly (N : ℕ) (F : ℝ[X]) : Prop :=
  IsNormalizedOddRealPoly N F ∧
    Set.MapsTo (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re}

/-- Definitional formula for `Papers.arxiv_2208_02054.IsOddSemidiscRHPPoly`. -/
theorem isOddSemidiscRHPPoly_def (N : ℕ) (F : ℝ[X]) :
    IsOddSemidiscRHPPoly N F =
      (IsNormalizedOddRealPoly N F ∧
        Set.MapsTo (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)
          {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re}) := by
  rfl

@[simp, grind =]
theorem isOddSemidiscRHPPoly_iff {N : ℕ} {F : ℝ[X]} :
    IsOddSemidiscRHPPoly N F ↔
      IsNormalizedOddRealPoly N F ∧
        Set.MapsTo (fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z)
          {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} := by
  rfl

/-- Normalized odd real polynomials of order `N` whose rotated polynomial evaluation
`z ↦ i * F_ℂ(-i * z)` is typically real on `Metric.ball (0 : ℂ) 1`. -/
def IsOddTypicallyRealRotPoly (N : ℕ) (F : ℝ[X]) : Prop :=
  IsNormalizedOddRealPoly N F ∧
    Complex.IsTypicallyReal (fun z : ℂ ↦ Complex.I * (F.map (algebraMap ℝ ℂ)).eval (-Complex.I * z))

/-- Definitional formula for `Papers.arxiv_2208_02054.IsOddTypicallyRealRotPoly`. -/
theorem isOddTypicallyRealRotPoly_def (N : ℕ) (F : ℝ[X]) :
    IsOddTypicallyRealRotPoly N F =
      (IsNormalizedOddRealPoly N F ∧
        Complex.IsTypicallyReal
          (fun z : ℂ ↦ Complex.I * (F.map (algebraMap ℝ ℂ)).eval (-Complex.I * z))) := by
  rfl

@[simp, grind =]
theorem isOddTypicallyRealRotPoly_iff {N : ℕ} {F : ℝ[X]} :
    IsOddTypicallyRealRotPoly N F ↔
      IsNormalizedOddRealPoly N F ∧
        Complex.IsTypicallyReal
          (fun z : ℂ ↦ Complex.I * (F.map (algebraMap ℝ ℂ)).eval (-Complex.I * z)) := by
  rfl

/-- A normalized odd real polynomial maps the open right unit semidisc to the open right half-plane
if and only if `z ↦ i * F_ℂ(-i * z)` is typically real on `Metric.ball (0 : ℂ) 1`. -/
theorem isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly {N : ℕ} {F : ℝ[X]} :
    IsOddSemidiscRHPPoly N F ↔ IsOddTypicallyRealRotPoly N F := by
  rw [isOddSemidiscRHPPoly_iff, isOddTypicallyRealRotPoly_iff]
  refine and_congr_right fun hF ↦ ?_
  exact Complex.mapsTo_semidisc_rhp_iff_isTypicallyReal
    (F.map (algebraMap ℝ ℂ)).differentiableOn (fun z _ ↦ hF.eval_neg z)

/-- Every normalized odd schlicht polynomial has a typically real rotation `z ↦ i * F_ℂ(-i * z)`. -/
theorem IsOddSchlichtPoly.isOddTypicallyRealRotPoly {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) :
    IsOddTypicallyRealRotPoly N F := by
  rcases hF with ⟨hnorm, hs⟩
  refine ⟨hnorm, ?_⟩
  let f : ℂ → ℂ := fun z ↦ (F.map (algebraMap ℝ ℂ)).eval z
  let g : ℂ → ℂ := fun z ↦ Complex.I * f (-Complex.I * z)
  have hmem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → -Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul] using hz
  have hg_schlicht : Complex.IsSchlicht g := by
    rw [Complex.isSchlicht_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_const Complex.I).mul
        (hs.differentiableOn.comp ((differentiableOn_const (-Complex.I)).mul differentiableOn_id)
          fun _ hz ↦ hmem hz)
    · intro z₁ hz₁ z₂ hz₂ heq
      have hf_eq : f (-Complex.I * z₁) = f (-Complex.I * z₂) :=
        mul_left_cancel₀ Complex.I_ne_zero heq
      have hmul_eq : -Complex.I * z₁ = -Complex.I * z₂ :=
        hs.injOn (hmem hz₁) (hmem hz₂) hf_eq
      exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hmul_eq
    · dsimp [g, f]
      rw [mul_zero, hs.map_zero, mul_zero]
    · let P : ℂ[X] := F.map (algebraMap ℝ ℂ)
      let Q : ℂ[X] :=
        Polynomial.C Complex.I * P.comp (Polynomial.C (-Complex.I) * Polynomial.X)
      have hgQ : g = fun z ↦ Q.eval z := by
        funext z
        simp [g, f, Q, P]
      have hP1 : P.coeff 1 = 1 := by
        have hd := hs.deriv_zero
        rw [Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_derivative] at hd
        simpa [P] using hd
      have hQ1 : Q.coeff 1 = 1 := by
        simp only [Q, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, pow_one, hP1]
        simp [mul_neg, Complex.I_mul_I]
      rw [hgQ, Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_derivative]
      simpa using hQ1
  refine hg_schlicht.isTypicallyReal_of_conj fun z _ ↦ ?_
  have harg : -Complex.I * starRingEnd ℂ z = -starRingEnd ℂ (-Complex.I * z) := by
    simp [map_mul, map_neg, Complex.conj_I]
  dsimp [g, f]
  rw [harg, hnorm.eval_neg, hnorm.eval_conj, map_mul, Complex.conj_I]
  ring

/-- Every normalized odd schlicht polynomial maps the open right unit semidisc into the open right
half-plane. -/
theorem IsOddSchlichtPoly.isOddSemidiscRHPPoly {N : ℕ} {F : ℝ[X]}
    (hF : IsOddSchlichtPoly N F) :
    IsOddSemidiscRHPPoly N F :=
  isOddSemidiscRHPPoly_iff_isOddTypicallyRealRotPoly.mpr hF.isOddTypicallyRealRotPoly

/-- Any normalized odd schlicht polynomial has positive order `1 ≤ N`. -/
theorem IsOddSchlichtPoly.one_le {N : ℕ} {F : ℝ[X]} (hF : IsOddSchlichtPoly N F) :
    1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rcases hF.1 with ⟨a, -, rfl⟩
    have hd := hF.2.deriv_zero
    simp at hd
  · exact hpos

/-- Koebe one-quarter lower bound on the image disc of a normalized odd schlicht polynomial. -/
theorem IsOddSchlichtPoly.quarter_le_koebeRadius {N : ℕ} {F : ℝ[X]} (hF : IsOddSchlichtPoly N F) :
    (1 / 4 : ℝ) ≤ Complex.koebeRadius ((fun z : ℂ ↦ (F.map (algebraMap ℝ ℂ)).eval z) ''
      Metric.ball 0 1) :=
  Complex.quarter_le_koebeRadius_of_isSchlicht hF.2

/-! ### 2. Objective functional and extremal value -/

/-- The objective functional $\mathrm{Re}(-i F_{\mathbb{C}}(i)) = \mathrm{Im}(F_{\mathbb{C}}(i))$
for a real polynomial `F : ℝ[X]`. -/
noncomputable def imagEvalAtI (F : ℝ[X]) : ℝ :=
  (-Complex.I * (F.map (algebraMap ℝ ℂ)).eval Complex.I).re

/-- Definitional formula for `Papers.arxiv_2208_02054.imagEvalAtI`. -/
theorem imagEvalAtI_def (F : ℝ[X]) :
    imagEvalAtI F = (-Complex.I * (F.map (algebraMap ℝ ℂ)).eval Complex.I).re := by
  rfl

/-- `imagEvalAtI F` equals the imaginary part of `F_ℂ(i)`. -/
theorem imagEvalAtI_eq_im (F : ℝ[X]) :
    imagEvalAtI F = ((F.map (algebraMap ℝ ℂ)).eval Complex.I).im := by
  simp [imagEvalAtI_def]

private lemma oddRealPoly_complex_eval_I (N : ℕ) (a : ℕ → ℝ) :
    ((oddRealPoly N a).map (algebraMap ℝ ℂ)).eval Complex.I =
      Complex.I * ((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j : ℝ) : ℂ) := by
  rw [oddRealPoly_complex_eval]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : Complex.I ^ (2 * j + 1) = (-1 : ℂ) ^ j * Complex.I := by
    rw [pow_add, pow_mul, Complex.I_sq, pow_one]
  rw [hpow]
  ring

/-- Alternating-sum formula $\sum_{j=0}^{N-1} (-1)^j a_j$ for `imagEvalAtI (oddRealPoly N a)`. -/
theorem imagEvalAtI_oddRealPoly (N : ℕ) (a : ℕ → ℝ) :
    imagEvalAtI (oddRealPoly N a) = ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j := by
  rw [imagEvalAtI_def, oddRealPoly_complex_eval_I, ← mul_assoc, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, Complex.ofReal_re]

/-- Equivalence between `imagEvalAtI (oddRealPoly N a)` and `alternatingTailCoeff N a 0`. -/
theorem imagEvalAtI_oddRealPoly_eq_alternatingTailCoeff (N : ℕ) (a : ℕ → ℝ) :
    imagEvalAtI (oddRealPoly N a) = alternatingTailCoeff N a 0 := by
  rw [imagEvalAtI_oddRealPoly, alternatingTailCoeff_zero]

/-- For a normalized odd real polynomial `F`, `F_ℂ(i) = i * imagEvalAtI F`. -/
theorem eval_I_eq_I_mul_imagEvalAtI {N : ℕ} {F : ℝ[X]} (hF : IsNormalizedOddRealPoly N F) :
    (F.map (algebraMap ℝ ℂ)).eval Complex.I = Complex.I * (imagEvalAtI F : ℂ) := by
  rcases hF with ⟨a, -, rfl⟩
  rw [oddRealPoly_complex_eval_I, imagEvalAtI_oddRealPoly]

/-- For a normalized odd real polynomial `F`, `‖F_ℂ(i)‖ = |imagEvalAtI F|`. -/
theorem norm_eval_I_eq_abs_imagEvalAtI {N : ℕ} {F : ℝ[X]} (hF : IsNormalizedOddRealPoly N F) :
    ‖(F.map (algebraMap ℝ ℂ)).eval Complex.I‖ = |imagEvalAtI F| := by
  rw [eval_I_eq_I_mul_imagEvalAtI hF, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- The optimal value $J_N = \frac{1}{2 \cos^2(\pi / (2N + 2))}$ of the extremal problem for odd
univalent polynomials of order `N`. -/
noncomputable def extremalValue (N : ℕ) : ℝ :=
  1 / (2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)

/-- Definitional formula for `Papers.arxiv_2208_02054.extremalValue`. -/
theorem extremalValue_def (N : ℕ) :
    extremalValue N = 1 / (2 * Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
  rfl

/-- Double-angle cosine form `extremalValue N = 1 / (1 + cos (π / (N + 1)))`. -/
theorem extremalValue_eq_one_div_one_add_cos (N : ℕ) :
    extremalValue N = 1 / (1 + Real.cos (Real.pi / ((N : ℝ) + 1))) := by
  rw [extremalValue_def]
  have harg : Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  rw [harg, Real.cos_two_mul]
  ring_nf

/-- Strict positivity of `extremalValue N` for `1 ≤ N`. -/
theorem extremalValue_pos {N : ℕ} (hN : 1 ≤ N) : 0 < extremalValue N := by
  rw [extremalValue_def]
  have hcos : 0 < Real.cos (Real.pi / (2 * (N : ℝ) + 2)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hpos : 0 < Real.pi / (2 * (N : ℝ) + 2) := div_pos Real.pi_pos (by positivity)
      linarith [Real.pi_pos, hpos]
    · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
  positivity

/-- Exact value `extremalValue 1 = 1`. -/
theorem extremalValue_one : extremalValue 1 = 1 := by
  rw [extremalValue_eq_one_div_one_add_cos]
  norm_num [Real.cos_pi_div_two]

/-- Exact value `extremalValue 2 = 2 / 3`. -/
theorem extremalValue_two : extremalValue 2 = 2 / 3 := by
  rw [extremalValue_eq_one_div_one_add_cos, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    Real.cos_pi_div_three]
  norm_num

/-- Greatest lower bound of `imagEvalAtI` over normalized odd schlicht polynomials of order `N`. -/
noncomputable def schlichtMinValue (N : ℕ) : ℝ :=
  sInf (imagEvalAtI '' {F | IsOddSchlichtPoly N F})

/-- Definitional formula for `Papers.arxiv_2208_02054.schlichtMinValue`. -/
theorem schlichtMinValue_def (N : ℕ) :
    schlichtMinValue N = sInf (imagEvalAtI '' {F | IsOddSchlichtPoly N F}) := by
  rfl

/-- Greatest lower bound of `imagEvalAtI` over normalized odd real polynomials of order `N` mapping
the open right unit semidisc into the open right half-plane. -/
noncomputable def semidiscMinValue (N : ℕ) : ℝ :=
  sInf (imagEvalAtI '' {F | IsOddSemidiscRHPPoly N F})

/-- Definitional formula for `Papers.arxiv_2208_02054.semidiscMinValue`. -/
theorem semidiscMinValue_def (N : ℕ) :
    semidiscMinValue N = sInf (imagEvalAtI '' {F | IsOddSemidiscRHPPoly N F}) := by
  rfl

/-! ### 3. Extremal coefficients and extremal polynomial -/

/-- The `s`-th extremal coefficient
$a^{(0)}_s = U'_{2(N-s)}(\cos(\pi / (2N + 2))) / U'_{2N}(\cos(\pi / (2N + 2)))$
for `s < N`, and `0` for `N ≤ s`. -/
noncomputable def extCoeff (N s : ℕ) : ℝ :=
  if s < N then
    (Polynomial.Chebyshev.U ℝ (2 * (N - s) : ℤ)).derivative.eval
      (Real.cos (Real.pi / (2 * (N : ℝ) + 2))) /
    (Polynomial.Chebyshev.U ℝ (2 * (N : ℕ) : ℤ)).derivative.eval
      (Real.cos (Real.pi / (2 * (N : ℝ) + 2)))
  else 0

/-- Definitional formula for `Papers.arxiv_2208_02054.extCoeff`. -/
theorem extCoeff_def (N s : ℕ) :
    extCoeff N s =
      if s < N then
        (Polynomial.Chebyshev.U ℝ (2 * (N - s) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (N : ℝ) + 2))) /
        (Polynomial.Chebyshev.U ℝ (2 * (N : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (N : ℝ) + 2)))
      else 0 := by
  rfl

@[simp]
theorem extCoeff_of_le {N s : ℕ} (hs : N ≤ s) : extCoeff N s = 0 := by
  rw [extCoeff_def, ite_eq_right (by omega)]

private lemma sin_pi_div_two_mul_add_two_pos (N : ℕ) :
    0 < Real.sin (Real.pi / (2 * (N : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private lemma sin_pi_div_add_one_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.sin (Real.pi / ((N : ℝ) + 1)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

private lemma derivative_U_two_mul_sub_eval_cos {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.Chebyshev.U ℝ (2 * (N - s) : ℤ)).derivative.eval
      (Real.cos (Real.pi / (2 * (N : ℝ) + 2))) =
    ((((N : ℝ) - (s : ℝ) + 1) * Real.sin (((s : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) -
      ((N : ℝ) - (s : ℝ)) * Real.sin ((s : ℝ) * Real.pi / ((N : ℝ) + 1))) /
      Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 3) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hsinα : Real.sin α ≠ 0 := (sin_pi_div_two_mul_add_two_pos N).ne'
  have hint : (2 * ((N : ℤ) - (s : ℤ)) : ℤ) = ((2 * (N - s) : ℕ) : ℤ) := by omega
  have hcast : ((2 * (N - s) : ℕ) : ℝ) = 2 * ((N : ℝ) - (s : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hs]
  have hden1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hden2 : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
  have harg1 : 2 * ((N : ℝ) - (s : ℝ)) * α =
      Real.pi - ((s : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) := by
    dsimp [α]
    field_simp [hden1, hden2]
    ring
  have harg2 : (2 * ((N : ℝ) - (s : ℝ)) + 2) * α =
      Real.pi - (s : ℝ) * Real.pi / ((N : ℝ) + 1) := by
    dsimp [α]
    field_simp [hden1, hden2]
    ring
  rw [hint, Polynomial.Chebyshev.derivative_U_natCast_eval_cos hsinα (2 * (N - s)), hcast]
  change (((2 * ((N : ℝ) - (s : ℝ)) + 2) * Real.sin (2 * ((N : ℝ) - (s : ℝ)) * α) -
      2 * ((N : ℝ) - (s : ℝ)) * Real.sin ((2 * ((N : ℝ) - (s : ℝ)) + 2) * α)) /
    (2 * Real.sin α ^ 3)) = _
  rw [harg1, harg2, Real.sin_pi_sub, Real.sin_pi_sub]
  dsimp [α] at hsinα ⊢
  field_simp [hsinα]

/-- Strict positivity of `(U_{2N})'(cos (π / (2N + 2)))` for `1 ≤ N`. -/
theorem derivative_U_two_mul_eval_cos_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (Polynomial.Chebyshev.U ℝ (2 * (N : ℕ) : ℤ)).derivative.eval
      (Real.cos (Real.pi / (2 * (N : ℝ) + 2))) := by
  have h := derivative_U_two_mul_sub_eval_cos (N := N) (s := 0) (Nat.zero_le N)
  simp only [Nat.cast_zero, sub_zero, zero_add, one_mul, zero_mul, zero_div,
    Real.sin_zero, mul_zero] at h
  rw [h]
  have hsin1 := sin_pi_div_add_one_pos hN
  have hsin2 := sin_pi_div_two_mul_add_two_pos N
  positivity

@[simp]
theorem extCoeff_zero {N : ℕ} (hN : 1 ≤ N) : extCoeff N 0 = 1 := by
  rw [extCoeff_def, ite_eq_left (by omega), Nat.cast_zero, sub_zero]
  exact div_self (derivative_U_two_mul_eval_cos_pos hN).ne'

/-- Trigonometric sine-difference closed form for `extCoeff N s` when `s < N`. -/
theorem extCoeff_eq_sin_div {N s : ℕ} (hs : s < N) :
    extCoeff N s =
      (((N : ℝ) - (s : ℝ) + 1) * Real.sin (((s : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) -
        ((N : ℝ) - (s : ℝ)) * Real.sin ((s : ℝ) * Real.pi / ((N : ℝ) + 1))) /
      (((N : ℝ) + 1) * Real.sin (Real.pi / ((N : ℝ) + 1))) := by
  rw [extCoeff_def, ite_eq_left hs]
  have hnum := derivative_U_two_mul_sub_eval_cos hs.le
  have hden := derivative_U_two_mul_sub_eval_cos (N := N) (s := 0) (Nat.zero_le N)
  simp only [Nat.cast_zero, sub_zero, zero_add, one_mul, zero_mul, zero_div,
    Real.sin_zero, mul_zero] at hden
  rw [hnum, hden]
  have hsinα : Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (sin_pi_div_two_mul_add_two_pos N).ne'
  exact div_div_div_cancel_right₀ hsinα _ _

private lemma egervarySzaszCoeff_eq_sub_sin_of_le_succ {n k : ℕ} (hk : k ≤ n + 1) :
    Real.egervarySzaszCoeff n k =
      (((n : ℝ) - (k : ℝ) + 3) * Real.sin (((k : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) -
        ((n : ℝ) - (k : ℝ) + 1) * Real.sin (((k : ℝ) - 1) * Real.pi / (n + 2 : ℝ))) /
      (2 * (n + 2 : ℝ) * Real.sin (Real.pi / (n + 2 : ℝ))) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [Real.egervarySzaszCoeff_of_lt (by omega)]
    have hden : (n + 2 : ℝ) ≠ 0 := by positivity
    have harg : (((n + 1 : ℕ) : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = Real.pi := by
      push_cast
      field_simp [hden]
      ring
    have hcoef : (n : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = 0 := by push_cast; ring
    rw [harg, Real.sin_pi, hcoef]
    simp
  · exact Real.egervarySzaszCoeff_eq_sub_sin (by omega)

private lemma trig_num_identity (m s δ : ℝ) :
    (m + 2) * Real.sin ((s + 1) * δ) - m * Real.sin ((s - 1) * δ) +
      ((m + 1) * Real.sin ((s + 2) * δ) - (m - 1) * Real.sin (s * δ)) =
    2 * (1 + Real.cos δ) * ((m + 1) * Real.sin ((s + 1) * δ) - m * Real.sin (s * δ)) := by
  have h1 := Real.two_mul_sin_mul_cos ((s + 1) * δ) δ
  have h2 := Real.two_mul_sin_mul_cos (s * δ) δ
  rw [show (s + 1) * δ - δ = s * δ by ring, show (s + 1) * δ + δ = (s + 2) * δ by ring] at h1
  rw [show s * δ - δ = (s - 1) * δ by ring, show s * δ + δ = (s + 1) * δ by ring] at h2
  linear_combination -(m + 1) * h1 + m * h2

/-- Decomposition of `extCoeff N s` (`s < N`) as `extremalValue N` times the sum of adjacent
Egerváry--Szász coefficients of degree `N - 1`. -/
theorem extCoeff_eq_egervarySzasz_add {N s : ℕ} (hs : s < N) :
    extCoeff N s =
      extremalValue N *
        (Real.egervarySzaszCoeff (N - 1) s + Real.egervarySzaszCoeff (N - 1) (s + 1)) := by
  have hN : 1 ≤ N := Nat.one_le_of_lt hs
  rw [extCoeff_eq_sin_div hs, extremalValue_eq_one_div_one_add_cos,
    egervarySzaszCoeff_eq_sub_sin_of_le_succ (by omega : s ≤ (N - 1) + 1),
    egervarySzaszCoeff_eq_sub_sin_of_le_succ (by omega : s + 1 ≤ (N - 1) + 1)]
  have hn1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hn2 : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by linarith
  rw [hn2, hn1, ← add_div]
  let δ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsinδ_ne : Real.sin δ ≠ 0 := (sin_pi_div_add_one_pos hN).ne'
  have hcos_pos : 0 < 1 + Real.cos δ := by
    have harg : δ = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
      dsimp [δ]
      field_simp [hN1_ne]
    rw [harg, Real.cos_two_mul]
    have hcos_half : 0 < Real.cos (Real.pi / (2 * (N : ℝ) + 2)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have hp : 0 < Real.pi / (2 * (N : ℝ) + 2) := div_pos Real.pi_pos (by positivity)
        linarith [Real.pi_pos, hp]
      · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
        have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
    nlinarith [sq_pos_of_pos hcos_half]
  have ha0 : (s : ℝ) * Real.pi / ((N : ℝ) + 1) = (s : ℝ) * δ := by dsimp [δ]; ring
  have ha1 : ((s : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) = ((s : ℝ) + 1) * δ := by dsimp [δ]; ring
  have ham1 : ((s : ℝ) - 1) * Real.pi / ((N : ℝ) + 1) = ((s : ℝ) - 1) * δ := by dsimp [δ]; ring
  have ha2 : (((s + 1 : ℕ) : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) = ((s : ℝ) + 2) * δ := by
    dsimp [δ]; push_cast; ring
  have ha0' : (((s + 1 : ℕ) : ℝ) - 1) * Real.pi / ((N : ℝ) + 1) = (s : ℝ) * δ := by
    dsimp [δ]; push_cast; ring
  have hpiδ : Real.pi / ((N : ℝ) + 1) = δ := rfl
  rw [ha2, ha0', ha0, ha1, ham1, hpiδ]
  have hnum_eq :
      ((N : ℝ) - 1 - (s : ℝ) + 3) * Real.sin (((s : ℝ) + 1) * δ) -
          ((N : ℝ) - 1 - (s : ℝ) + 1) * Real.sin (((s : ℝ) - 1) * δ) +
        (((N : ℝ) - 1 - ((s + 1 : ℕ) : ℝ) + 3) * Real.sin (((s : ℝ) + 2) * δ) -
          ((N : ℝ) - 1 - ((s + 1 : ℕ) : ℝ) + 1) * Real.sin ((s : ℝ) * δ)) =
      2 * (1 + Real.cos δ) *
        (((N : ℝ) - (s : ℝ) + 1) * Real.sin (((s : ℝ) + 1) * δ) -
          ((N : ℝ) - (s : ℝ)) * Real.sin ((s : ℝ) * δ)) := by
    have hid := trig_num_identity ((N : ℝ) - (s : ℝ)) (s : ℝ) δ
    push_cast
    linarith [hid]
  rw [hnum_eq]
  have hcancel : ∀ A : ℝ,
      1 / (1 + Real.cos δ) * (2 * (1 + Real.cos δ) * A / (2 * ((N : ℝ) + 1) * Real.sin δ)) =
      A / (((N : ℝ) + 1) * Real.sin δ) := fun A ↦ by
    have hc : 1 + Real.cos δ ≠ 0 := hcos_pos.ne'
    field_simp [hc, hN1_ne, hsinδ_ne]
  exact (hcancel _).symm

/-- Strict positivity of every extremal coefficient `extCoeff N s` for `s < N`. -/
theorem extCoeff_pos {N s : ℕ} (hs : s < N) : 0 < extCoeff N s := by
  have hN : 1 ≤ N := Nat.one_le_of_lt hs
  rw [extCoeff_eq_egervarySzasz_add hs]
  have hs1 : 0 < Real.egervarySzaszCoeff (N - 1) s :=
    Real.egervarySzaszCoeff_pos (by omega)
  have hs2 : 0 ≤ Real.egervarySzaszCoeff (N - 1) (s + 1) := by
    rcases le_or_gt (s + 1) (N - 1) with hle | hgt
    · exact (Real.egervarySzaszCoeff_pos hle).le
    · rw [Real.egervarySzaszCoeff_of_lt hgt]
  exact mul_pos (extremalValue_pos hN) (add_pos_of_pos_of_nonneg hs1 hs2)

/-- Closed-form formula for the leading odd coefficient `extCoeff N (N - 1)` (`1 ≤ N`). -/
theorem extCoeff_top {N : ℕ} (hN : 1 ≤ N) :
    extCoeff N (N - 1) =
      (4 / ((N : ℝ) + 1)) * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
  rw [extCoeff_eq_sin_div (by omega)]
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let δ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsinδ_ne : Real.sin δ ≠ 0 := (sin_pi_div_add_one_pos hN).ne'
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have harg1 : (((N - 1 : ℕ) : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) = Real.pi - δ := by
    rw [hcast]
    dsimp [δ]
    field_simp [hN1_ne]
    ring
  have harg2 : ((N - 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) = Real.pi - 2 * δ := by
    rw [hcast]
    dsimp [δ]
    field_simp [hN1_ne]
    ring
  have hpiδ : Real.pi / ((N : ℝ) + 1) = δ := rfl
  rw [harg1, harg2, hcast, hpiδ, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul]
  have h2α : δ = 2 * α := by
    dsimp [δ, α]
    field_simp [hN1_ne]
  have h1cos : 1 - Real.cos δ = 2 * Real.sin α ^ 2 := by
    rw [h2α, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq α]
  have hnum :
      ((N : ℝ) - ((N : ℝ) - 1) + 1) * Real.sin δ -
        ((N : ℝ) - ((N : ℝ) - 1)) * (2 * Real.sin δ * Real.cos δ) =
      2 * Real.sin δ * (1 - Real.cos δ) := by ring
  rw [hnum, h1cos]
  dsimp [α]
  field_simp [hN1_ne, hsinδ_ne]
  ring

/-- Alternating tail coefficients of `extCoeff N` equal `extremalValue N` times the
Egerváry--Szász coefficients of degree `N - 1`. -/
theorem alternatingTailCoeff_extCoeff {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    alternatingTailCoeff N (extCoeff N) s =
      extremalValue N * Real.egervarySzaszCoeff (N - 1) s := by
  rcases le_or_gt N s with hs | hs
  · rw [alternatingTailCoeff_of_le _ hs,
      Real.egervarySzaszCoeff_of_lt (by omega), mul_zero]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, s + m = N := ⟨N - s, by omega⟩
    induction m generalizing s with
    | zero => omega
    | succ m ih =>
      have hrec := alternatingTailCoeff_add_succ (extCoeff N) (s := s) (by omega)
      have hext := extCoeff_eq_egervarySzasz_add (N := N) (s := s) (by omega)
      have hnext : alternatingTailCoeff N (extCoeff N) (s + 1) =
          extremalValue N * Real.egervarySzaszCoeff (N - 1) (s + 1) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hsN : s + 1 = N := by omega
          rw [hsN, alternatingTailCoeff_of_le _ le_rfl,
            Real.egervarySzaszCoeff_of_lt (by omega), mul_zero]
        · exact ih (s := s + 1) (by omega) (by omega)
      linarith

/-- The extremal odd real polynomial $F^{(0)}_N(X) = \sum_{s=0}^{N-1} a^{(0)}_s X^{2s+1}$. -/
noncomputable def extPolynomial (N : ℕ) : ℝ[X] :=
  oddRealPoly N (extCoeff N)

/-- Definitional formula for `Papers.arxiv_2208_02054.extPolynomial`. -/
theorem extPolynomial_def (N : ℕ) :
    extPolynomial N = oddRealPoly N (extCoeff N) := by
  rfl

/-- For `1 ≤ N`, `extPolynomial N` is a normalized odd real polynomial of order `N`. -/
theorem isNormalizedOddRealPoly_extPolynomial {N : ℕ} (hN : 1 ≤ N) :
    IsNormalizedOddRealPoly N (extPolynomial N) :=
  ⟨extCoeff N, extCoeff_zero hN, rfl⟩

/-- At `N = 1`, `extPolynomial 1 = X`. -/
theorem extPolynomial_one : extPolynomial 1 = Polynomial.X := by
  rw [extPolynomial_def, oddRealPoly_one, extCoeff_zero le_rfl, map_one, one_mul]

/-- At `N = 2`, `extPolynomial 2 = X + (1 / 3) X^3`. -/
theorem extPolynomial_two :
    extPolynomial 2 = Polynomial.X + Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3 := by
  have hc1 : extCoeff 2 1 = 1 / 3 := by
    have htop := extCoeff_top (N := 2) (by omega)
    have harg : Real.pi / (2 * ((2 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
    rw [show 2 - 1 = 1 from rfl, harg, Real.sin_pi_div_six] at htop
    norm_num at htop
    exact htop
  rw [extPolynomial_def, oddRealPoly_succ, oddRealPoly_one, extCoeff_zero (by omega), hc1,
    map_one, one_mul]

/-- The extremal polynomial `extPolynomial N` attains `imagEvalAtI (extPolynomial N) =
extremalValue N` for every `1 ≤ N`. -/
theorem imagEvalAtI_extPolynomial {N : ℕ} (hN : 1 ≤ N) :
    imagEvalAtI (extPolynomial N) = extremalValue N := by
  rw [extPolynomial_def, imagEvalAtI_oddRealPoly_eq_alternatingTailCoeff,
    alternatingTailCoeff_extCoeff hN 0, Real.egervarySzaszCoeff_zero, mul_one]

/-! ### 4. Non-degenerate intended-domain witnesses -/

/-- The identity polynomial `X` belongs to `IsOddSchlichtPoly N` for every `1 ≤ N`. -/
theorem isOddSchlichtPoly_X {N : ℕ} (hN : 1 ≤ N) :
    IsOddSchlichtPoly N Polynomial.X := by
  refine ⟨(isNormalizedOddRealPoly_coeff_iff hN).mpr ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [Polynomial.coeff_X, ite_eq_right (by rintro rfl; exact Nat.not_even_one hk)]
  · intro k hk
    rw [Polynomial.coeff_X, ite_eq_right (by omega)]
  · exact Complex.isSchlicht_id.congr fun z _ ↦ by simp

/-- The cubic odd polynomial $X - \frac{1}{3} X^3$ belongs to `IsOddSchlichtPoly N` for every
`2 ≤ N`, providing an explicit non-degenerate degree-`3` witness in the intended domain. -/
theorem isOddSchlichtPoly_X_sub_third_cube {N : ℕ} (hN : 2 ≤ N) :
    IsOddSchlichtPoly N (Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3) := by
  let P : ℝ[X] := Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3
  have hnorm : IsNormalizedOddRealPoly N P := by
    refine (isNormalizedOddRealPoly_coeff_iff (by omega)).mpr ⟨?_, ?_, ?_⟩
    · simp [P]
    · intro k hk
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_mul_X_pow]
      rw [ite_eq_right (by rintro rfl; exact Nat.not_even_one hk),
        ite_eq_right (by rintro rfl; exact absurd hk (by decide)), sub_zero]
    · intro k hk
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_mul_X_pow]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  refine ⟨hnorm, ?_⟩
  rw [Complex.isSchlicht_iff]
  refine ⟨(P.map (algebraMap ℝ ℂ)).differentiableOn, ?_, hnorm.eval_zero,
    hnorm.deriv_zero (by omega)⟩
  intro z hz w hw heq
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have heval : ∀ u : ℂ, (P.map (algebraMap ℝ ℂ)).eval u = u - (1 / 3 : ℂ) * u ^ 3 := fun u ↦ by
    simp [P]
  change (P.map (algebraMap ℝ ℂ)).eval z = (P.map (algebraMap ℝ ℂ)).eval w at heq
  rw [heval z, heval w] at heq
  have hfac : (z - w) * (1 - (1 / 3 : ℂ) * (z ^ 2 + z * w + w ^ 2)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with hzw | hquad
  · exact sub_eq_zero.mp hzw
  · exfalso
    have hsum_eq : z ^ 2 + z * w + w ^ 2 = 3 := by
      linear_combination -3 * hquad
    have hnorm3 : ‖z ^ 2 + z * w + w ^ 2‖ = 3 := by
      rw [hsum_eq]
      norm_num
    have htri : ‖z ^ 2 + z * w + w ^ 2‖ ≤ ‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2 := by
      calc
        ‖z ^ 2 + z * w + w ^ 2‖
          ≤ ‖z ^ 2 + z * w‖ + ‖w ^ 2‖ := norm_add_le _ _
        _ ≤ ‖z ^ 2‖ + ‖z * w‖ + ‖w ^ 2‖ := by linarith [norm_add_le (z ^ 2) (z * w)]
        _ = ‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
    have hlt3 : ‖z‖ ^ 2 + ‖z‖ * ‖w‖ + ‖w‖ ^ 2 < 3 := by
      nlinarith [norm_nonneg z, norm_nonneg w]
    linarith

private lemma even_coeff_eq_zero_of_ball_odd {P : ℂ[X]}
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.eval (-z) = -P.eval z) {n : ℕ} (hn : Even n) :
    P.coeff n = 0 := by
  have heq : P.comp (-Polynomial.X) = -P := by
    refine Polynomial.eq_of_infinite_eval_eq (P.comp (-Polynomial.X)) (-P) ?_
    have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Ioo (-1 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
    refine hinf.mono fun z hz ↦ ?_
    rcases hz with ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    refine hodd (x : ℂ) ?_
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  have hcoeff := congrArg (fun R : ℂ[X] ↦ R.coeff n) heq
  rw [show -Polynomial.X = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
    Polynomial.comp_C_mul_X_coeff, hn.neg_one_pow, mul_one, Polynomial.coeff_neg] at hcoeff
  have h2 : (2 : ℂ) * P.coeff n = 0 := by linear_combination hcoeff
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Any complex polynomial odd on `Metric.ball (0 : ℂ) 1` that maps the open right unit semidisc
into the open right half-plane has purely real coefficients. -/
theorem coeff_im_eq_zero_of_mapsTo_semidisc_rhp {P : ℂ[X]}
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.eval (-z) = -P.eval z)
    (hmaps : Set.MapsTo (fun z ↦ P.eval z)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re})
    (n : ℕ) : (P.coeff n).im = 0 := by
  rcases Nat.even_or_odd n with heven | hodd_n
  · rw [even_coeff_eq_zero_of_ball_odd hodd heven, Complex.zero_im]
  · have hf : Complex.IsTypicallyReal (fun z ↦ Complex.I * P.eval (-Complex.I * z)) :=
      (Complex.mapsTo_semidisc_rhp_iff_isTypicallyReal P.differentiableOn hodd).mp hmaps
    let Q : ℂ[X] := Polynomial.C Complex.I * P.comp (Polynomial.C (-Complex.I) * Polynomial.X)
    have hQ_real : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (Q.eval (x : ℂ)).im = 0 := fun x hx ↦ by
      simpa [Q] using hf.im_eq_zero_of_mem_Ioo hx
    have hQc := Complex.coeff_im_eq_zero_of_Ioo_eval_im_eq_zero hQ_real n
    rcases hodd_n with ⟨k, rfl⟩
    have hpow : Complex.I * (-Complex.I) ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hcoeff : Q.coeff (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * P.coeff (2 * k + 1) := by
      simp only [Q, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
      rw [mul_left_comm, hpow, mul_comm]
    rw [hcoeff, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re] at hQc
    exact (mul_eq_zero.mp hQc).resolve_left (pow_ne_zero k (by norm_num))

/-- Any complex polynomial odd on `Metric.ball (0 : ℂ) 1` that maps the open right unit semidisc
into the open right half-plane is the base change of a real polynomial. -/
theorem exists_real_poly_of_mapsTo_semidisc_rhp {P : ℂ[X]}
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.eval (-z) = -P.eval z)
    (hmaps : Set.MapsTo (fun z ↦ P.eval z)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re}) :
    ∃ Q : ℝ[X], P = Q.map (algebraMap ℝ ℂ) := by
  have him : ∀ n : ℕ, (P.coeff n).im = 0 := coeff_im_eq_zero_of_mapsTo_semidisc_rhp hodd hmaps
  refine ⟨∑ n ∈ P.support, Polynomial.C (P.coeff n).re * Polynomial.X ^ n, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Polynomial.mem_support_iff]
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
    exact Complex.ext rfl (by simp [him n])

/-- The non-univalent odd cubic `z ↦ z - z ^ 3` sends the open right unit semidisc into the open
right half-plane. -/
theorem mapsTo_semidisc_rhp_sub_cube :
    Set.MapsTo (fun z : ℂ ↦ z - z ^ 3)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} := by
  refine (Complex.mapsTo_semidisc_rhp_iff_isTypicallyReal
    (differentiableOn_id.sub (differentiableOn_id.pow 3))
    (fun z _ ↦ by dsimp; ring)).mpr ?_
  refine Complex.isTypicallyReal_add_cube.congr fun z _ ↦ ?_
  dsimp
  ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
  ring

/-- The non-univalent odd cubic `X - X ^ 3` belongs to `IsOddSemidiscRHPPoly N` for `2 ≤ N`. -/
theorem isOddSemidiscRHPPoly_X_sub_cube {N : ℕ} (hN : 2 ≤ N) :
    IsOddSemidiscRHPPoly N (Polynomial.X - Polynomial.X ^ 3) := by
  refine ⟨(isNormalizedOddRealPoly_coeff_iff (by omega)).mpr ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro k hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by rintro rfl; exact Nat.not_even_one hk),
      ite_eq_right (by rintro rfl; exact absurd hk (by decide)), sub_zero]
  · intro k hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  · simpa using mapsTo_semidisc_rhp_sub_cube

/-- Negative witness: the odd cubic `z ↦ z ^ 3` does not map the open right unit semidisc into
the open right half-plane. -/
theorem not_mapsTo_semidisc_rhp_pow_three :
    ¬ Set.MapsTo (fun z : ℂ ↦ z ^ 3)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} := by
  intro hmaps
  let z : ℂ := (1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I
  have hz : z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} := by
    refine ⟨?_, by simp [z]⟩
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm,
      Complex.normSq_apply]
    simp [z]
    norm_num
  have h := hmaps hz
  simp only [Set.mem_ofPred_eq, pow_three, z] at h
  norm_num [Complex.ext_iff] at h

end Papers.arxiv_2208_02054
