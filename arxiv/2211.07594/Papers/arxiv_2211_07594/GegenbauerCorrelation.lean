module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Solvable random matrix
   ensemble with a logarithmic weakly confining potential", arXiv:2211.07594 (v1),
   https://arxiv.org/abs/2211.07594, DOI: https://doi.org/10.1103/PhysRevE.107.034107. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Nonclassical Gegenbauer Polynomials and Determinantal Correlation Functions

Formalizes the orthogonal-polynomial spectral analysis of the logarithmic-potential random matrix
ensemble under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical Gegenbauer polynomials and normalization constants**: bridges
   `Polynomial.gegenbauerPoly` to `Polynomial.jacobiPoly`, proves the three-term recurrence,
   defines the normalization constant `gegenbauerNormConst lam n` matching
   `Polynomial.gegenbauerNormSq lam n` for `0 < lam`, and evaluates its specialization at
   `lam = -1 / 2` for `n ≥ 2`: `gegenbauerNormConst (-1 / 2) n = 1 / (n * (n - 1 / 2) * (n - 1))`.
2. **Nonclassical Gegenbauer polynomials `C_n^{(-1/2)}` (`n ≥ 2`)**: establishes explicit low-degree
   formulas (`n = 0, 1, 2, 3`), proves the structural factorisation
   `C_{n+2}^{(-1/2)}(X) = ((n + 1)(n + 2))⁻¹ (1 - X^2) C_n^{(3/2)}(X)`, constructs the orthonormal
   family `nonclassicalGegenbauerOrthonormal n` (`n ≥ 2`) on `[-1, 1]` with weight `(1 - y^2)⁻¹`,
   proves non-normalizability for `n ∈ {0, 1}`, and establishes `L²` completeness on `(-1, 1)`
   with weight `(1 - y^2)⁻¹`.
3. **Determinantal correlation kernel and correlation functions**: defines the finite-`N` kernel
   `gegenbauerKernel N y₁ y₂` summing over `n = 2, ..., N + 1`, the one-point density
   `gegenbauerDensityY`, the repaired two-point correlation function `gegenbauerTwoPointY` (with
   symmetry, diagonal vanishing, Cauchy–Schwarz nonnegativity, marginal integral, and total
   integral `1`), a concrete counterexample to the misprinted `(2, 1)` entry in the paper's
   determinantal formula, and the Wigner–Dyson sine-kernel limit formula `wignerDysonTwoPoint`.
4. **Diffeomorphic coordinate transformation `y ↔ x`**: proves that `y = x / √(1 + x^2)` and
   `x = y / √(1 - y^2)` are mutual diffeomorphisms between `ℝ` and `(-1, 1)`, transforms the
   finite-`N` density to `ℝ` with total integral `N`, and identifies the pushforward of the arcsine
   equilibrium density `(π √(1 - y^2))⁻¹` with the standard Cauchy density
   `ProbabilityTheory.cauchyPDFReal 0 1`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat Polynomial

namespace Papers.arxiv_2211_07594

/-! ### 1. Classical Gegenbauer Polynomials and Appendix Normalization -/

/-- The classical Gegenbauer normalization constant
`𝒩_n^{(λ)} = π * 2^(1 - 2λ) * Γ(n + 2λ) / (n! * (n + λ) * Γ(λ)^2)`. -/
def gegenbauerNormConst (lam : ℝ) (n : ℕ) : ℝ :=
  Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
    ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2)

/-- Definitional expansion of `gegenbauerNormConst`. -/
theorem gegenbauerNormConst_def (lam : ℝ) (n : ℕ) :
    gegenbauerNormConst lam n =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `gegenbauerNormConst`. -/
@[simp]
theorem gegenbauerNormConst_apply (lam : ℝ) (n : ℕ) :
    gegenbauerNormConst lam n =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) :=
  (rfl)

/-- Agreement of `gegenbauerNormConst lam n` with `Polynomial.gegenbauerNormSq lam n` for
`0 < lam`. -/
theorem gegenbauerNormConst_eq_gegenbauerNormSq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerNormConst lam n = Polynomial.gegenbauerNormSq lam n :=
  (Polynomial.gegenbauerNormSq_eq hlam n).symm

/-- Weighted `L²` norm identity on `[-1, 1]` for `Polynomial.gegenbauerPoly ℝ lam n` when
`0 < lam`. -/
theorem integral_gegenbauerPoly_sq_eq_normConst {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (1 - t ^ 2) ^ (lam - 1 / 2) * ((Polynomial.gegenbauerPoly ℝ lam n).eval t) ^ 2 =
      gegenbauerNormConst lam n := by
  rw [gegenbauerNormConst_eq_gegenbauerNormSq hlam n, Polynomial.gegenbauerNormSq_def]

/-- Three-term recurrence for `Polynomial.gegenbauerPoly` indexed at `n ≥ 1`:
`2 (n + λ) x C_n^{(λ)}(x) = (n + 1) C_{n+1}^{(λ)}(x) + (n + 2λ - 1) C_{n-1}^{(λ)}(x)`. -/
theorem eval_gegenbauerPoly_recurrence_of_one_le {K : Type*} [Field K] [CharZero K]
    (lam : K) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    2 * ((n : K) + lam) * x * (Polynomial.gegenbauerPoly K lam n).eval x =
      ((n : K) + 1) * (Polynomial.gegenbauerPoly K lam (n + 1)).eval x +
      ((n : K) + 2 * lam - 1) * (Polynomial.gegenbauerPoly K lam (n - 1)).eval x := by
  rcases n with _ | m
  · omega
  · have h := Polynomial.eval_gegenbauerPoly_recurrence K lam m x
    rw [Nat.add_sub_cancel]
    convert h using 3 <;> push_cast <;> ring

/-- Gamma-function bridge from `Polynomial.jacobiPoly` to `Polynomial.gegenbauerPoly` for
`0 < lam`. -/
theorem gegenbauerPoly_eq_gamma_mul_jacobiPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C ((Real.Gamma (lam + 1 / 2) / Real.Gamma (2 * lam)) *
        (Real.Gamma ((n : ℝ) + 2 * lam) / Real.Gamma ((n : ℝ) + lam + 1 / 2))) *
        Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
  rw [Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]
  congr 1
  have h1 : Ring.choose ((n : ℝ) + 2 * lam - 1) n =
      Real.Gamma ((n : ℝ) + 2 * lam) / ((n ! : ℝ) * Real.Gamma (2 * lam)) := by
    rw [← Polynomial.eval_one_gegenbauerPoly ℝ lam n,
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam n]
  have h2 : Ring.choose ((n : ℝ) + lam - 1 / 2) n =
      Real.Gamma ((n : ℝ) + lam + 1 / 2) / ((n ! : ℝ) * Real.Gamma (lam + 1 / 2)) := by
    have hμ : 0 < (lam + 1 / 2) / 2 := by linarith
    have hev := Polynomial.eval_one_gegenbauerPoly_eq_gamma hμ n
    rw [Polynomial.eval_one_gegenbauerPoly] at hev
    convert hev using 2 <;> ring
  rw [h1, h2]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma ((n : ℝ) + lam + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  field_simp [hnf, hG1, hG2, hG3]

private lemma gamma_neg_half_sq : (Real.Gamma (-1 / 2 : ℝ)) ^ 2 = 4 * Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  have hG : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by linarith
  rw [hG, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- Specialization of `gegenbauerNormConst` at `λ = -1 / 2` for `n ≥ 2`:
`𝒩_n^{(-1/2)} = 1 / (n * (n - 1 / 2) * (n - 1))`. -/
theorem gegenbauerNormConst_neg_half {n : ℕ} (hn : 2 ≤ n) :
    gegenbauerNormConst (-1 / 2) n = 1 / ((n : ℝ) * ((n : ℝ) - 1 / 2) * ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  have hpow : (2 : ℝ) ^ (1 - 2 * (-1 / 2 : ℝ)) = 4 := by
    rw [show (1 - 2 * (-1 / 2 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hgam : Real.Gamma (((m + 2 : ℕ) : ℝ) + 2 * (-1 / 2 : ℝ)) = (m ! : ℝ) := by
    rw [show ((m + 2 : ℕ) : ℝ) + 2 * (-1 / 2 : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac : (((m + 2 : ℕ) ! : ℝ)) =
      (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [gegenbauerNormConst_def, hpow, hgam, hfac, gamma_neg_half_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn0 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hn1 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnh : (((m + 2 : ℕ) : ℝ) - 1 / 2) ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (((m + 2 : ℕ) : ℝ) + (-1 / 2 : ℝ)) = (((m + 2 : ℕ) : ℝ) - 1 / 2) by ring]
  field_simp [hpi, hm_fac, hn0, hn1, hnh]

/-- Strict positivity of `gegenbauerNormConst (-1 / 2) n` for `n ≥ 2`. -/
theorem gegenbauerNormConst_neg_half_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < gegenbauerNormConst (-1 / 2) n := by
  rw [gegenbauerNormConst_neg_half hn]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos zero_lt_one (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-! ### 2. Nonclassical Gegenbauer Polynomials `C_n^{(-1/2)}` (`n ≥ 2`) -/

/-- Degree-zero nonclassical Gegenbauer polynomial `C_0^{(-1/2)}(X) = 1`. -/
theorem gegenbauerPoly_neg_half_zero :
    Polynomial.gegenbauerPoly ℝ (-1 / 2) 0 = 1 :=
  Polynomial.gegenbauerPoly_zero ℝ (-1 / 2)

/-- Degree-one nonclassical Gegenbauer polynomial `C_1^{(-1/2)}(X) = -X`. -/
theorem gegenbauerPoly_neg_half_one :
    Polynomial.gegenbauerPoly ℝ (-1 / 2) 1 = -Polynomial.X := by
  rw [Polynomial.gegenbauerPoly_one]
  norm_num

/-- Degree-two nonclassical Gegenbauer polynomial `C_2^{(-1/2)}(X) = (1 / 2) (1 - X^2)`. -/
theorem gegenbauerPoly_neg_half_two :
    Polynomial.gegenbauerPoly ℝ (-1 / 2) 2 = Polynomial.C (1 / 2) * (1 - Polynomial.X ^ 2) := by
  rw [Polynomial.gegenbauerPoly_add_two ℝ (-1 / 2) 0, gegenbauerPoly_neg_half_one,
    gegenbauerPoly_neg_half_zero]
  norm_num
  ring

/-- Degree-three nonclassical Gegenbauer polynomial `C_3^{(-1/2)}(X) = (1 / 2) X (1 - X^2)`. -/
theorem gegenbauerPoly_neg_half_three :
    Polynomial.gegenbauerPoly ℝ (-1 / 2) 3 =
      Polynomial.C (1 / 2) * Polynomial.X * (1 - Polynomial.X ^ 2) := by
  rw [Polynomial.gegenbauerPoly_add_two ℝ (-1 / 2) 1, gegenbauerPoly_neg_half_two,
    gegenbauerPoly_neg_half_one]
  norm_num
  ring

/-- **Key structural factorisation for nonclassical Gegenbauer polynomials**:
`C_{n+2}^{(-1/2)}(X) = ((n + 1)(n + 2))⁻¹ (1 - X^2) C_n^{(3/2)}(X)` for all `n : ℕ`. -/
theorem gegenbauerPoly_neg_half_add_two (n : ℕ) :
    Polynomial.gegenbauerPoly ℝ (-1 / 2) (n + 2) =
      Polynomial.C (((n + 1 : ℝ) * (n + 2))⁻¹) * (1 - Polynomial.X ^ 2) *
        Polynomial.gegenbauerPoly ℝ (3 / 2) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [gegenbauerPoly_neg_half_two, Polynomial.gegenbauerPoly_zero]
      norm_num
    | 1 =>
      rw [gegenbauerPoly_neg_half_three, Polynomial.gegenbauerPoly_one]
      simp only [Nat.cast_one]
      have hc : Polynomial.C (((1 + 1 : ℝ) * (1 + 2))⁻¹) * Polynomial.C (2 * (3 / 2 : ℝ)) =
          Polynomial.C (1 / 2 : ℝ) := by
        rw [← map_mul]; congr 1; norm_num
      calc Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (1 - Polynomial.X ^ 2)
          = (Polynomial.C (((1 + 1 : ℝ) * (1 + 2))⁻¹) * Polynomial.C (2 * (3 / 2 : ℝ))) *
              Polynomial.X * (1 - Polynomial.X ^ 2) := by rw [hc]
        _ = Polynomial.C (((1 + 1 : ℝ) * (1 + 2))⁻¹) * (1 - Polynomial.X ^ 2) *
              (Polynomial.C (2 * (3 / 2 : ℝ)) * Polynomial.X) := by ring
    | k + 2 =>
      rw [Polynomial.gegenbauerPoly_add_two ℝ (-1 / 2) (k + 2),
        ih (k + 1) (by omega), ih k (by omega),
        Polynomial.gegenbauerPoly_add_two ℝ (3 / 2) k]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
      have hc1 : Polynomial.C (2 * (((k + 2 : ℕ) : ℝ) + 1 + (-1 / 2 : ℝ)) /
          (((k + 2 : ℕ) : ℝ) + 2)) *
          Polynomial.C ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2))⁻¹ =
          Polynomial.C ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2))⁻¹ *
          Polynomial.C (2 * ((k : ℝ) + 1 + (3 / 2 : ℝ)) / ((k : ℝ) + 2)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        push_cast
        field_simp [hk2, hk3, hk4]
        ring
      have hc2 : Polynomial.C ((((k + 2 : ℕ) : ℝ) + 2 * (-1 / 2 : ℝ)) /
          (((k + 2 : ℕ) : ℝ) + 2)) *
          Polynomial.C (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
          Polynomial.C ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2))⁻¹ *
          Polynomial.C (((k : ℝ) + 2 * (3 / 2 : ℝ)) / ((k : ℝ) + 2)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        push_cast
        field_simp [hk1, hk2, hk3, hk4]
        ring
      set A := Polynomial.X * (1 - Polynomial.X ^ 2) * Polynomial.gegenbauerPoly ℝ (3 / 2) (k + 1)
      set B := (1 - Polynomial.X ^ 2) * Polynomial.gegenbauerPoly ℝ (3 / 2) k
      have hterm1 : Polynomial.C (2 * (((k + 2 : ℕ) : ℝ) + 1 + (-1 / 2 : ℝ)) /
          (((k + 2 : ℕ) : ℝ) + 2)) * Polynomial.X *
          (Polynomial.C ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2))⁻¹ *
            (1 - Polynomial.X ^ 2) * Polynomial.gegenbauerPoly ℝ (3 / 2) (k + 1)) =
          (Polynomial.C (2 * (((k + 2 : ℕ) : ℝ) + 1 + (-1 / 2 : ℝ)) /
            (((k + 2 : ℕ) : ℝ) + 2)) *
            Polynomial.C ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2))⁻¹) * A := by
        dsimp only [A]; ring
      have hterm2 : Polynomial.C ((((k + 2 : ℕ) : ℝ) + 2 * (-1 / 2 : ℝ)) /
          (((k + 2 : ℕ) : ℝ) + 2)) *
          (Polynomial.C (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ *
            (1 - Polynomial.X ^ 2) * Polynomial.gegenbauerPoly ℝ (3 / 2) k) =
          (Polynomial.C ((((k + 2 : ℕ) : ℝ) + 2 * (-1 / 2 : ℝ)) /
            (((k + 2 : ℕ) : ℝ) + 2)) *
            Polynomial.C (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) * B := by
        dsimp only [B]; ring
      rw [hterm1, hterm2, hc1, hc2]
      dsimp only [A, B]
      ring

/-- Every nonclassical Gegenbauer polynomial `C_n^{(-1/2)}` of degree `n ≥ 2` is divisible by
`1 - X ^ 2`. -/
theorem one_sub_X_sq_dvd_gegenbauerPoly_neg_half {n : ℕ} (hn : 2 ≤ n) :
    (1 - Polynomial.X ^ 2) ∣ Polynomial.gegenbauerPoly ℝ (-1 / 2) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, gegenbauerPoly_neg_half_add_two m]
  exact ⟨Polynomial.C (((m + 1 : ℝ) * (m + 2))⁻¹) * Polynomial.gegenbauerPoly ℝ (3 / 2) m,
    by ring⟩

/-- Orthonormal nonclassical Gegenbauer polynomial `p_n(X) = C_n^{(-1/2)}(X) / √(𝒩_n^{(-1/2)})`
for `n ≥ 2`. -/
def nonclassicalGegenbauerOrthonormal (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (gegenbauerNormConst (-1 / 2) n))⁻¹ *
    Polynomial.gegenbauerPoly ℝ (-1 / 2) n

/-- Definitional expansion of `nonclassicalGegenbauerOrthonormal`. -/
theorem nonclassicalGegenbauerOrthonormal_def (n : ℕ) :
    nonclassicalGegenbauerOrthonormal n =
      Polynomial.C (Real.sqrt (gegenbauerNormConst (-1 / 2) n))⁻¹ *
        Polynomial.gegenbauerPoly ℝ (-1 / 2) n :=
  (rfl)

/-- Pointwise evaluation of `nonclassicalGegenbauerOrthonormal`. -/
@[simp]
theorem nonclassicalGegenbauerOrthonormal_apply (n : ℕ) (y : ℝ) :
    (nonclassicalGegenbauerOrthonormal n).eval y =
      (Real.sqrt (gegenbauerNormConst (-1 / 2) n))⁻¹ *
        (Polynomial.gegenbauerPoly ℝ (-1 / 2) n).eval y := by
  rw [nonclassicalGegenbauerOrthonormal_def]; simp

private lemma gegenbauerNormConst_three_halves (j : ℕ) :
    gegenbauerNormConst (3 / 2) j = ((j + 1 : ℝ) * (j + 2)) / ((j : ℝ) + 3 / 2) := by
  have hpow : (2 : ℝ) ^ (1 - 2 * (3 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 - 2 * (3 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
      Real.rpow_natCast]
    norm_num
  have hgam1 : Real.Gamma ((j : ℝ) + 2 * (3 / 2 : ℝ)) = ((j + 2) ! : ℝ) := by
    rw [show (j : ℝ) + 2 * (3 / 2 : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hgam2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hfac : (((j + 2) ! : ℝ)) = ((j + 2 : ℝ) * (j + 1 : ℝ)) * (j ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [gegenbauerNormConst_def, hpow, hgam1, hgam2, hfac, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hjh : (j : ℝ) + 3 / 2 ≠ 0 := by positivity
  field_simp [hpi, hjf, hjh]
  ring

/-- Exact bridge relating the `(j + 2)`-nd orthonormal nonclassical Gegenbauer polynomial
`nonclassicalGegenbauerOrthonormal (j + 2)` to the `j`-th classical orthonormal Gegenbauer
polynomial at `λ = 3 / 2`. -/
theorem nonclassicalGegenbauerOrthonormal_add_two_eq (j : ℕ) :
    nonclassicalGegenbauerOrthonormal (j + 2) =
      (1 - Polynomial.X ^ 2) * Polynomial.orthonormalGegenbauerPoly (3 / 2) j := by
  have hnorm_rel : gegenbauerNormConst (-1 / 2) (j + 2) =
      (((j + 1 : ℝ) * (j + 2))⁻¹) ^ 2 * gegenbauerNormConst (3 / 2) j := by
    rw [gegenbauerNormConst_neg_half (by omega), gegenbauerNormConst_three_halves j]
    push_cast
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h1 : (j : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (j : ℝ) + 2 ≠ 0 := by linarith
    have h3 : (j : ℝ) + 2 - 1 / 2 ≠ 0 := by linarith
    have h4 : (j : ℝ) + 2 - 1 ≠ 0 := by linarith
    have h5 : (j : ℝ) + 3 / 2 ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4, h5]
    rw [div_eq_iff (by linarith : 2 * ((j : ℝ) + 2) - 1 ≠ 0)]
    ring
  have hpos_c : 0 < ((j + 1 : ℝ) * (j + 2))⁻¹ := by positivity
  have hsqrt : Real.sqrt (gegenbauerNormConst (-1 / 2) (j + 2)) =
      ((j + 1 : ℝ) * (j + 2))⁻¹ * Real.sqrt (Polynomial.gegenbauerNormSq (3 / 2) j) := by
    rw [hnorm_rel, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos_c.le,
      gegenbauerNormConst_eq_gegenbauerNormSq (by norm_num : (0 : ℝ) < 3 / 2) j]
  have hc : (((j + 1 : ℝ) * (j + 2))⁻¹ * Real.sqrt (Polynomial.gegenbauerNormSq (3 / 2) j))⁻¹ *
      ((j + 1 : ℝ) * (j + 2))⁻¹ = (Real.sqrt (Polynomial.gegenbauerNormSq (3 / 2) j))⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hpos_c.ne', one_mul]
  rw [nonclassicalGegenbauerOrthonormal_def, Polynomial.orthonormalGegenbauerPoly_def,
    gegenbauerPoly_neg_half_add_two j, hsqrt, ← mul_assoc, ← mul_assoc, ← map_mul, hc]
  ring

private lemma ae_mem_Ioo_of_mem_uIoc :
    ∀ᵐ y ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : ∀ᵐ y ∂volume, y ≠ (-1 : ℝ) := by rw [ae_iff]; simp
  have h2 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [h1, h2] with y hy_lo hy_hi hy_mem
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy_mem
  exact ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy_hi⟩

private lemma ae_one_sub_sq_pos_of_mem_uIoc :
    ∀ᵐ y ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 → 0 < 1 - y ^ 2 := by
  filter_upwards [ae_mem_Ioo_of_mem_uIoc] with y hy hy_mem
  have hy' := hy hy_mem
  nlinarith [hy'.1, hy'.2]

/-- Exact orthonormality of `{nonclassicalGegenbauerOrthonormal n}_{n ≥ 2}` on `[-1, 1]` with
respect to `(1 - y^2)⁻¹`. -/
theorem integral_nonclassicalGegenbauerOrthonormal_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∫ y in (-1 : ℝ)..1,
      (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal m).eval y *
        (nonclassicalGegenbauerOrthonormal n).eval y =
      if m = n then 1 else 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j, Nat.add_comm 2 k]
  have horth := Polynomial.integral_orthonormalGegenbauerPoly_mul_jacobiMeasure
    (by norm_num : (0 : ℝ) < 3 / 2) j k
  rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
    Polynomial.integral_jacobiMeasure_eq_intervalIntegral] at horth
  have hcongr : ∫ y in (-1 : ℝ)..1,
      (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
        (nonclassicalGegenbauerOrthonormal (k + 2)).eval y =
      ∫ y in (-1 : ℝ)..1,
        Polynomial.jacobiWeight 1 1 y *
          ((Polynomial.orthonormalGegenbauerPoly (3 / 2) j).eval y *
            (Polynomial.orthonormalGegenbauerPoly (3 / 2) k).eval y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_one_sub_sq_pos_of_mem_uIoc] with y hy_pos hy_mem
    have h1y2 : 1 - y ^ 2 ≠ 0 := (hy_pos hy_mem).ne'
    rw [nonclassicalGegenbauerOrthonormal_add_two_eq j,
      nonclassicalGegenbauerOrthonormal_add_two_eq k, Polynomial.jacobiWeight_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Real.rpow_one]
    have hfac : (1 - y) * (1 + y) = 1 - y ^ 2 := by ring
    calc (1 - y ^ 2)⁻¹ * ((1 - y ^ 2) * (Polynomial.orthonormalGegenbauerPoly (3 / 2) j).eval y) *
          ((1 - y ^ 2) * (Polynomial.orthonormalGegenbauerPoly (3 / 2) k).eval y)
        = ((1 - y ^ 2)⁻¹ * (1 - y ^ 2)) * (1 - y ^ 2) *
            ((Polynomial.orthonormalGegenbauerPoly (3 / 2) j).eval y *
              (Polynomial.orthonormalGegenbauerPoly (3 / 2) k).eval y) := by ring
      _ = (1 - y) * (1 + y) *
            ((Polynomial.orthonormalGegenbauerPoly (3 / 2) j).eval y *
              (Polynomial.orthonormalGegenbauerPoly (3 / 2) k).eval y) := by
          rw [inv_mul_cancel₀ h1y2, one_mul, hfac]
  rw [hcongr, horth]
  exact if_congr (by omega) rfl rfl

private lemma not_integrableOn_Ioo_inv {t : ℝ} (ht : 0 < t) :
    ¬ IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo 0 t) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) ht).not.mpr (by norm_num)
  refine fun hint ↦ h (hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo)
  rw [Real.rpow_neg_one]

/-- Non-normalizability of the degree-zero Gegenbauer polynomial `C_0^{(-1/2)}` against
`(1 - y^2)⁻¹` on `(-1, 1)`. -/
theorem not_integrableOn_nonclassical_zero :
    ¬ IntegrableOn
      (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ * ((Polynomial.gegenbauerPoly ℝ (-1 / 2) 0).eval y) ^ 2)
      (Set.Ioo (-1) 1) := by
  rw [gegenbauerPoly_neg_half_zero]
  simp only [Polynomial.eval_one, one_pow, mul_one]
  intro hint
  have hint_sub : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2)⁻¹) (Set.Ioo 0 1) :=
    hint.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
  have himg : (fun u : ℝ ↦ 1 - u) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hy ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hint_shift : IntegrableOn (fun u : ℝ ↦ (1 - (1 - u) ^ 2)⁻¹) (Set.Ioo 0 1) := by
    have hcov := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Ioo 0 1) measurableSet_Ioo
      (fun u _ ↦ ((hasDerivAt_id u).const_sub (1 : ℝ)).hasDerivWithinAt)
      (fun a _ b _ hab ↦ by dsimp at hab; linarith) (fun y : ℝ ↦ (1 - y ^ 2)⁻¹)
    simp only [id_eq] at hcov
    rw [himg] at hcov
    simpa using hcov.mp hint_sub
  have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo 0 1) := by
    refine hint_shift.const_mul 2 |>.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu.1)]
    have hpos : 0 < 1 - (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
    have hle : 1 - (1 - u) ^ 2 ≤ 2 * u := by nlinarith [hu.1, hu.2]
    calc u⁻¹ = 2 * (2 * u)⁻¹ := by field_simp [hu.1.ne']
      _ ≤ 2 * (1 - (1 - u) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith [hu.1]) hpos).mpr hle) (by norm_num)
  exact not_integrableOn_Ioo_inv zero_lt_one hinv

/-- Non-normalizability of the degree-one Gegenbauer polynomial `C_1^{(-1/2)}` against
`(1 - y^2)⁻¹` on `(-1, 1)`. -/
theorem not_integrableOn_nonclassical_one :
    ¬ IntegrableOn
      (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ * ((Polynomial.gegenbauerPoly ℝ (-1 / 2) 1).eval y) ^ 2)
      (Set.Ioo (-1) 1) := by
  rw [gegenbauerPoly_neg_half_one]
  simp only [Polynomial.eval_neg, Polynomial.eval_X, neg_sq]
  intro hint
  have hint_sub : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ * y ^ 2) (Set.Ioo (1 / 2) 1) :=
    hint.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
  have himg : (fun u : ℝ ↦ 1 - u) '' Set.Ioo 0 (1 / 2) = Set.Ioo (1 / 2) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hy ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hint_shift :
      IntegrableOn (fun u : ℝ ↦ (1 - (1 - u) ^ 2)⁻¹ * (1 - u) ^ 2) (Set.Ioo 0 (1 / 2)) := by
    have hcov := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Ioo 0 (1 / 2)) measurableSet_Ioo
      (fun u _ ↦ ((hasDerivAt_id u).const_sub (1 : ℝ)).hasDerivWithinAt)
      (fun a _ b _ hab ↦ by dsimp at hab; linarith) (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ * y ^ 2)
    simp only [id_eq] at hcov
    rw [himg] at hcov
    simpa using hcov.mp hint_sub
  have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo 0 (1 / 2)) := by
    refine hint_shift.const_mul 8 |>.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu.1)]
    have hpos : 0 < 1 - (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
    have hle : 1 - (1 - u) ^ 2 ≤ 2 * u := by nlinarith [hu.1, hu.2]
    have hy2 : (1 / 4 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
    calc u⁻¹ = 8 * ((2 * u)⁻¹ * (1 / 4)) := by field_simp [hu.1.ne']; ring
      _ ≤ 8 * ((1 - (1 - u) ^ 2)⁻¹ * (1 - u) ^ 2) := by
          gcongr
  exact not_integrableOn_Ioo_inv (by norm_num) hinv

/-- **`L²` completeness of `{C_n^{(-1/2)}}_{n ≥ 2}` on `(-1, 1)` with weight `(1 - y^2)⁻¹`**
(Bruder–Zimmermann 2014): if `(1 - y^2)⁻¹ f(y)` belongs to `L²(jacobiMeasure 1 1)` and `f` is
orthogonal to `C_n^{(-1/2)}` against `(1 - y^2)⁻¹` for all `n ≥ 2`, then `f = 0` almost
everywhere on `(-1, 1)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_gegenbauer_neg_half_eq_zero {f : ℝ → ℝ}
    (hf : MemLp (fun y ↦ (1 - y ^ 2)⁻¹ * f y) 2 (Polynomial.jacobiMeasure 1 1))
    (hzero : ∀ n ≥ 2, ∫ y in (-1 : ℝ)..1,
      (1 - y ^ 2)⁻¹ * f y * (Polynomial.gegenbauerPoly ℝ (-1 / 2) n).eval y = 0) :
    f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] 0 := by
  let g : ℝ → ℝ := fun y ↦ (1 - y ^ 2)⁻¹ * f y
  have hg_mem :
      MemLp g 2 (Polynomial.jacobiMeasure ((3 / 2 : ℝ) - 1 / 2) ((3 / 2 : ℝ) - 1 / 2)) := by
    convert hf using 2 <;> norm_num
  have hg_zero : ∀ k : ℕ, ∫ y in (-1 : ℝ)..1,
      g y * (Polynomial.gegenbauerPoly ℝ (3 / 2) k).eval y *
        (1 - y ^ 2) ^ ((3 / 2 : ℝ) - 1 / 2) = 0 := by
    intro k
    have hk := hzero (k + 2) (by omega)
    rw [gegenbauerPoly_neg_half_add_two k] at hk
    have hc_ne : (((k + 1 : ℝ) * (k + 2))⁻¹) ≠ 0 := by positivity
    have hcongr : ∫ y in (-1 : ℝ)..1,
        (1 - y ^ 2)⁻¹ * f y *
          (Polynomial.C (((k + 1 : ℝ) * (k + 2))⁻¹) * (1 - Polynomial.X ^ 2) *
            Polynomial.gegenbauerPoly ℝ (3 / 2) k).eval y =
        (((k + 1 : ℝ) * (k + 2))⁻¹) * ∫ y in (-1 : ℝ)..1,
          g y * (Polynomial.gegenbauerPoly ℝ (3 / 2) k).eval y *
            (1 - y ^ 2) ^ ((3 / 2 : ℝ) - 1 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [g]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
      ring
    rw [hcongr] at hk
    exact (mul_eq_zero.mp hk).resolve_left hc_ne
  have hg_ae := Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero
    (by norm_num : (0 : ℝ) < 3 / 2) hg_mem hg_zero
  filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioo] with y hgy hy
  have h1y2 : 1 - y ^ 2 ≠ 0 := by
    have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact this.ne'
  have hgy' : (1 - y ^ 2)⁻¹ * f y = 0 := hgy
  exact (mul_eq_zero.mp hgy').resolve_left (inv_ne_zero h1y2)

/-! ### 3. Determinantal Correlation Kernel and Correlation Functions -/

/-- The `N`-particle determinantal correlation kernel in the Jacobi coordinate `y ∈ (-1, 1)`,
summing over `n = j + 2 ∈ {2, ..., N + 1}`:
`K_N(y₁, y₂) = √((1 - y₁^2)⁻¹ (1 - y₂^2)⁻¹) ∑_{j=0}^{N-1} p_{j+2}(y₁) p_{j+2}(y₂)`. -/
def gegenbauerKernel (N : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  Real.sqrt ((1 - y₁ ^ 2)⁻¹ * (1 - y₂ ^ 2)⁻¹) *
    ∑ j ∈ Finset.range N,
      (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
        (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂

/-- Definitional expansion of `gegenbauerKernel`. -/
theorem gegenbauerKernel_def (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerKernel N y₁ y₂ =
      Real.sqrt ((1 - y₁ ^ 2)⁻¹ * (1 - y₂ ^ 2)⁻¹) *
        ∑ j ∈ Finset.range N,
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ :=
  (rfl)

/-- Pointwise evaluation of `gegenbauerKernel`. -/
@[simp]
theorem gegenbauerKernel_apply (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerKernel N y₁ y₂ =
      Real.sqrt ((1 - y₁ ^ 2)⁻¹ * (1 - y₂ ^ 2)⁻¹) *
        ∑ j ∈ Finset.range N,
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ :=
  (rfl)

/-- Symmetry of the correlation kernel: `K_N(y₁, y₂) = K_N(y₂, y₁)`. -/
theorem gegenbauerKernel_symm (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerKernel N y₁ y₂ = gegenbauerKernel N y₂ y₁ := by
  simp only [gegenbauerKernel_def, mul_comm ((1 - y₁ ^ 2)⁻¹)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma intervalIntegrable_weight_mul_orthonormal (j k : ℕ) :
    IntervalIntegrable
      (fun y : ℝ ↦ (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
        (nonclassicalGegenbauerOrthonormal (k + 2)).eval y)
      volume (-1) 1 := by
  have hint := Polynomial.intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1) j k
  set cj := Ring.choose ((j : ℝ) + 2 * (3 / 2 : ℝ) - 1) j /
    Ring.choose ((j : ℝ) + (3 / 2 : ℝ) - 1 / 2) j
  set ck := Ring.choose ((k : ℝ) + 2 * (3 / 2 : ℝ) - 1) k /
    Ring.choose ((k : ℝ) + (3 / 2 : ℝ) - 1 / 2) k
  set nj := (Real.sqrt (Polynomial.gegenbauerNormSq (3 / 2) j))⁻¹
  set nk := (Real.sqrt (Polynomial.gegenbauerNormSq (3 / 2) k))⁻¹
  have hsmul := hint.const_mul (nj * cj * (nk * ck))
  refine hsmul.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_one_sub_sq_pos_of_mem_uIoc] with y hy_pos hy_mem
  have h1y2 : 1 - y ^ 2 ≠ 0 := (hy_pos hy_mem).ne'
  rw [nonclassicalGegenbauerOrthonormal_add_two_eq j,
    nonclassicalGegenbauerOrthonormal_add_two_eq k, Polynomial.orthonormalGegenbauerPoly_def,
    Polynomial.orthonormalGegenbauerPoly_def,
    Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 3 / 2) j,
    Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 3 / 2) k]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Real.rpow_one]
  have hfac : (1 - y) * (1 + y) = 1 - y ^ 2 := by ring
  rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num]
  calc nj * cj * (nk * ck) * ((1 - y) * (1 + y) *
        (Polynomial.jacobiPoly ℝ 1 1 j).eval y *
        (Polynomial.jacobiPoly ℝ 1 1 k).eval y)
      = ((1 - y ^ 2)⁻¹ * (1 - y ^ 2)) * (1 - y ^ 2) *
          (nj * (cj * (Polynomial.jacobiPoly ℝ 1 1 j).eval y)) *
          (nk * (ck * (Polynomial.jacobiPoly ℝ 1 1 k).eval y)) := by
        rw [inv_mul_cancel₀ h1y2, one_mul, hfac]
        ring
    _ = (1 - y ^ 2)⁻¹ * ((1 - y ^ 2) *
          (nj * (cj * (Polynomial.jacobiPoly ℝ 1 1 j).eval y))) *
          ((1 - y ^ 2) * (nk * (ck * (Polynomial.jacobiPoly ℝ 1 1 k).eval y))) := by ring

/-- Reproducing-kernel property of `gegenbauerKernel`: for `y₁ ∈ (-1, 1)`,
`∫ y₂ in (-1 : ℝ)..1, (gegenbauerKernel N y₁ y₂)^2 = gegenbauerKernel N y₁ y₁`. -/
theorem integral_gegenbauerKernel_sq (N : ℕ) {y₁ : ℝ} (hy₁ : y₁ ∈ Set.Ioo (-1) 1) :
    ∫ y₂ in (-1 : ℝ)..1, (gegenbauerKernel N y₁ y₂) ^ 2 = gegenbauerKernel N y₁ y₁ := by
  have hy₁_pos : 0 < 1 - y₁ ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  have hy₁_inv : 0 < (1 - y₁ ^ 2)⁻¹ := inv_pos.mpr hy₁_pos
  have hcongr : ∫ y₂ in (-1 : ℝ)..1, (gegenbauerKernel N y₁ y₂) ^ 2 =
      ∫ y₂ in (-1 : ℝ)..1, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((1 - y₁ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁) *
        ((1 - y₂ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₂) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_one_sub_sq_pos_of_mem_uIoc] with y₂ hy₂_pos hy₂_mem
    rw [gegenbauerKernel_def, mul_pow,
      Real.sq_sqrt (mul_nonneg hy₁_inv.le (inv_nonneg.mpr (hy₂_pos hy₂_mem).le)),
      sq (∑ j ∈ Finset.range N,
        (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂),
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr]
  have hsum_j : ∀ j ∈ Finset.range N, IntervalIntegrable
      (fun y₂ : ℝ ↦ ∑ k ∈ Finset.range N,
        ((1 - y₁ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁) *
        ((1 - y₂ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₂))
      volume (-1) 1 := by
    intro j _
    convert IntervalIntegrable.sum (Finset.range N) (fun k _ ↦
      (intervalIntegrable_weight_mul_orthonormal j k).const_mul
        ((1 - y₁ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁)) using 1
    ext y₂; simp
  have hsum_step : ∀ (M : ℕ) (g : ℕ → ℝ → ℝ),
      (∀ k ∈ Finset.range M, IntervalIntegrable (g k) volume (-1) 1) →
      ∫ y₂ in (-1 : ℝ)..1, ∑ k ∈ Finset.range M, g k y₂ =
        ∑ k ∈ Finset.range M, ∫ y₂ in (-1 : ℝ)..1, g k y₂ := by
    intro M g hg
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      have hsub : IntervalIntegrable (fun y₂ ↦ ∑ k ∈ Finset.range M, g k y₂) volume (-1) 1 := by
        convert IntervalIntegrable.sum (Finset.range M) (fun k hk ↦
          hg k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))) using 1
        ext y₂; simp
      rw [intervalIntegral.integral_add hsub (hg M (Finset.mem_range.mpr (Nat.lt_succ_self M))),
        ih fun k hk ↦ hg k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))]
  have horth_jk : ∀ j k : ℕ,
      ∫ y in (-1 : ℝ)..1,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y =
        if j = k then 1 else 0 := by
    intro j k
    rw [integral_nonclassicalGegenbauerOrthonormal_mul (by omega) (by omega)]
    exact if_congr (by omega) rfl rfl
  rw [hsum_step N _ hsum_j]
  simp_rw [hsum_step N _ fun k _ ↦ (intervalIntegrable_weight_mul_orthonormal _ k).const_mul _,
    intervalIntegral.integral_const_mul, horth_jk]
  rw [gegenbauerKernel_def, Real.sqrt_mul_self hy₁_inv.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hj_mem, ↓reduceIte]
  ring

/-- Finite-`N` one-point eigenvalue density in the Jacobi coordinate: `ρ_N^Y(y) = K_N(y, y)`. -/
def gegenbauerDensityY (N : ℕ) (y : ℝ) : ℝ :=
  gegenbauerKernel N y y

/-- Definitional expansion of `gegenbauerDensityY`. -/
theorem gegenbauerDensityY_def (N : ℕ) (y : ℝ) :
    gegenbauerDensityY N y = gegenbauerKernel N y y :=
  (rfl)

/-- Pointwise evaluation of `gegenbauerDensityY`. -/
@[simp]
theorem gegenbauerDensityY_apply (N : ℕ) (y : ℝ) :
    gegenbauerDensityY N y = gegenbauerKernel N y y :=
  (rfl)

/-- Nonnegativity of `gegenbauerDensityY N y` on `(-1, 1)`. -/
theorem gegenbauerDensityY_nonneg (N : ℕ) {y : ℝ} (_hy : y ∈ Set.Ioo (-1) 1) :
    0 ≤ gegenbauerDensityY N y := by
  rw [gegenbauerDensityY_def, gegenbauerKernel_def]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)

private lemma gegenbauerDensityY_ae_eq_sum (N : ℕ) :
    ∀ᵐ y ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 →
      gegenbauerDensityY N y = ∑ j ∈ Finset.range N,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y := by
  filter_upwards [ae_one_sub_sq_pos_of_mem_uIoc] with y hy_pos hy_mem
  rw [gegenbauerDensityY_def, gegenbauerKernel_def,
    Real.sqrt_mul_self (inv_nonneg.mpr (hy_pos hy_mem).le), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Total mass of `gegenbauerDensityY N` on `[-1, 1]`: `∫_{-1}^1 ρ_N^Y(y) dy = N`. -/
theorem integral_gegenbauerDensityY (N : ℕ) :
    ∫ y in (-1 : ℝ)..1, gegenbauerDensityY N y = (N : ℝ) := by
  rw [intervalIntegral.integral_congr_ae (gegenbauerDensityY_ae_eq_sum N)]
  have hsum : ∀ M : ℕ,
      ∫ y in (-1 : ℝ)..1, ∑ j ∈ Finset.range M,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y =
      ∑ j ∈ Finset.range M, ∫ y in (-1 : ℝ)..1,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      have hsub : IntervalIntegrable
          (fun y ↦ ∑ j ∈ Finset.range M,
            (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
              (nonclassicalGegenbauerOrthonormal (j + 2)).eval y)
          volume (-1) 1 := by
        convert IntervalIntegrable.sum (Finset.range M) (fun j _ ↦
          intervalIntegrable_weight_mul_orthonormal j j) using 1
        ext y; simp
      rw [intervalIntegral.integral_add hsub (intervalIntegrable_weight_mul_orthonormal M M), ih]
  have horth_jj : ∀ j : ℕ,
      ∫ y in (-1 : ℝ)..1,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y = 1 := by
    intro j
    rw [integral_nonclassicalGegenbauerOrthonormal_mul (by omega) (by omega)]
    simp
  rw [hsum N]
  simp only [horth_jj, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Repaired two-point eigenvalue correlation function in the Jacobi coordinate for `N ≥ 2`:
`ρ_N^{(2)}(y₁, y₂) = (N (N - 1))⁻¹ det [[K_N(y₁, y₁), K_N(y₁, y₂)], [K_N(y₂, y₁), K_N(y₂, y₂)]]`.
-/
def gegenbauerTwoPointY (N : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  (((N : ℝ) * ((N : ℝ) - 1))⁻¹) *
    Matrix.det !![gegenbauerKernel N y₁ y₁, gegenbauerKernel N y₁ y₂;
                gegenbauerKernel N y₂ y₁, gegenbauerKernel N y₂ y₂]

/-- Definitional expansion of `gegenbauerTwoPointY`. -/
theorem gegenbauerTwoPointY_def (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerTwoPointY N y₁ y₂ =
      (((N : ℝ) * ((N : ℝ) - 1))⁻¹) *
        Matrix.det !![gegenbauerKernel N y₁ y₁, gegenbauerKernel N y₁ y₂;
                    gegenbauerKernel N y₂ y₁, gegenbauerKernel N y₂ y₂] :=
  (rfl)

/-- Pointwise evaluation of `gegenbauerTwoPointY`. -/
@[simp]
theorem gegenbauerTwoPointY_apply (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerTwoPointY N y₁ y₂ =
      (((N : ℝ) * ((N : ℝ) - 1))⁻¹) *
        (gegenbauerKernel N y₁ y₁ * gegenbauerKernel N y₂ y₂ -
          gegenbauerKernel N y₁ y₂ * gegenbauerKernel N y₂ y₁) := by
  rw [gegenbauerTwoPointY_def, Matrix.det_fin_two_of]

/-- Symmetry of the two-point correlation function: `ρ_N^{(2)}(y₁, y₂) = ρ_N^{(2)}(y₂, y₁)`. -/
theorem gegenbauerTwoPointY_symm (N : ℕ) (y₁ y₂ : ℝ) :
    gegenbauerTwoPointY N y₁ y₂ = gegenbauerTwoPointY N y₂ y₁ := by
  simp only [gegenbauerTwoPointY_apply, gegenbauerKernel_symm N y₂ y₁]
  ring

/-- Level repulsion on the diagonal: `ρ_N^{(2)}(y, y) = 0`. -/
theorem gegenbauerTwoPointY_self (N : ℕ) (y : ℝ) :
    gegenbauerTwoPointY N y y = 0 := by
  simp

/-- Nonnegativity of `gegenbauerTwoPointY N y₁ y₂` on `(-1, 1) × (-1, 1)` for `N ≥ 2`
(by Cauchy–Schwarz). -/
theorem gegenbauerTwoPointY_nonneg {N : ℕ} (hN : 2 ≤ N) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ioo (-1) 1) (hy₂ : y₂ ∈ Set.Ioo (-1) 1) :
    0 ≤ gegenbauerTwoPointY N y₁ y₂ := by
  rw [gegenbauerTwoPointY_apply, gegenbauerKernel_symm N y₂ y₁]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hc_pos : 0 < (((N : ℝ) * ((N : ℝ) - 1))⁻¹) :=
    inv_pos.mpr (mul_pos (by linarith) (by linarith))
  refine mul_nonneg hc_pos.le (sub_nonneg.mpr ?_)
  have hy₁_pos : 0 < 1 - y₁ ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  have hy₂_pos : 0 < 1 - y₂ ^ 2 := by nlinarith [hy₂.1, hy₂.2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j ↦ (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁)
    (fun j ↦ (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂)
  rw [gegenbauerKernel_def, gegenbauerKernel_def, gegenbauerKernel_def, ← sq, mul_pow,
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hy₁_pos.le) (inv_nonneg.mpr hy₂_pos.le)),
    Real.sqrt_mul_self (inv_nonneg.mpr hy₁_pos.le),
    Real.sqrt_mul_self (inv_nonneg.mpr hy₂_pos.le)]
  calc (1 - y₁ ^ 2)⁻¹ * (1 - y₂ ^ 2)⁻¹ *
        (∑ j ∈ Finset.range N,
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂) ^ 2
      ≤ (1 - y₁ ^ 2)⁻¹ * (1 - y₂ ^ 2)⁻¹ *
          ((∑ j ∈ Finset.range N, ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁) ^ 2) *
           (∑ j ∈ Finset.range N, ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂) ^ 2)) := by
        gcongr
    _ = ((1 - y₁ ^ 2)⁻¹ * ∑ j ∈ Finset.range N,
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁) *
        ((1 - y₂ ^ 2)⁻¹ * ∑ j ∈ Finset.range N,
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
            (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂) := by
        simp_rw [sq]; ring

private lemma intervalIntegrable_gegenbauerKernel_sq (N : ℕ) (y₁ : ℝ) :
    IntervalIntegrable (fun y₂ : ℝ ↦ (gegenbauerKernel N y₁ y₂) ^ 2) volume (-1) 1 := by
  let c : ℝ := (Real.sqrt ((1 - y₁ ^ 2)⁻¹)) ^ 2
  have hcongr : ∀ᵐ y₂ ∂volume, y₂ ∈ Set.uIoc (-1) 1 →
      (gegenbauerKernel N y₁ y₂) ^ 2 =
        c * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁) *
          ((1 - y₂ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
            (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₂) := by
    filter_upwards [ae_one_sub_sq_pos_of_mem_uIoc] with y₂ hy₂_pos hy₂_mem
    rw [gegenbauerKernel_def, Real.sqrt_mul' _ (inv_nonneg.mpr (hy₂_pos hy₂_mem).le),
      mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hy₂_pos hy₂_mem).le),
      sq (∑ j ∈ Finset.range N,
        (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂),
      Finset.sum_mul_sum]
    dsimp only [c]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint_sum : IntervalIntegrable
      (fun y₂ : ℝ ↦ c * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁) *
        ((1 - y₂ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
          (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₂))
      volume (-1) 1 := by
    have hinner : IntervalIntegrable
        (fun y₂ : ℝ ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
            (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁) *
          ((1 - y₂ ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y₂ *
            (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₂))
        volume (-1) 1 := by
      convert IntervalIntegrable.sum (Finset.range N) (fun j _ ↦
        IntervalIntegrable.sum (Finset.range N) (fun k _ ↦
          (intervalIntegrable_weight_mul_orthonormal j k).const_mul
            ((nonclassicalGegenbauerOrthonormal (j + 2)).eval y₁ *
              (nonclassicalGegenbauerOrthonormal (k + 2)).eval y₁))) using 1
      ext y₂; simp
    exact hinner.const_mul c
  exact hint_sum.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hcongr.mono fun y₂ hy₂ hmem ↦ (hy₂ hmem).symm))

private lemma intervalIntegrable_gegenbauerDensityY (N : ℕ) :
    IntervalIntegrable (gegenbauerDensityY N) volume (-1) 1 := by
  have hint_sum : IntervalIntegrable
      (fun y : ℝ ↦ ∑ j ∈ Finset.range N,
        (1 - y ^ 2)⁻¹ * (nonclassicalGegenbauerOrthonormal (j + 2)).eval y *
          (nonclassicalGegenbauerOrthonormal (j + 2)).eval y)
      volume (-1) 1 := by
    convert IntervalIntegrable.sum (Finset.range N) (fun j _ ↦
      intervalIntegrable_weight_mul_orthonormal j j) using 1
    ext y; simp
  exact hint_sum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    ((gegenbauerDensityY_ae_eq_sum N).mono fun y hy hmem ↦ (hy hmem).symm))

/-- Marginal integral identity for `gegenbauerTwoPointY`: for `N ≥ 2` and `y₁ ∈ (-1, 1)`,
`∫ y₂ in (-1 : ℝ)..1, ρ_N^{(2)}(y₁, y₂) = N⁻¹ ρ_N^Y(y₁)`. -/
theorem integral_gegenbauerTwoPointY_right {N : ℕ} (hN : 2 ≤ N) {y₁ : ℝ}
    (hy₁ : y₁ ∈ Set.Ioo (-1) 1) :
    ∫ y₂ in (-1 : ℝ)..1, gegenbauerTwoPointY N y₁ y₂ = (N : ℝ)⁻¹ * gegenbauerDensityY N y₁ := by
  have hfun : (fun y₂ : ℝ ↦ gegenbauerTwoPointY N y₁ y₂) =
      fun y₂ : ℝ ↦ (((N : ℝ) * ((N : ℝ) - 1))⁻¹) *
        (gegenbauerDensityY N y₁ * gegenbauerDensityY N y₂ - (gegenbauerKernel N y₁ y₂) ^ 2) := by
    ext y₂
    rw [gegenbauerTwoPointY_apply, gegenbauerKernel_symm N y₂ y₁, gegenbauerDensityY_def,
      gegenbauerDensityY_def, sq]
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegrable_gegenbauerDensityY N).const_mul _)
      (intervalIntegrable_gegenbauerKernel_sq N y₁),
    intervalIntegral.integral_const_mul, integral_gegenbauerDensityY N,
    integral_gegenbauerKernel_sq N hy₁, gegenbauerDensityY_def]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hN0, hN1]

/-- Total normalization of `gegenbauerTwoPointY` for `N ≥ 2`:
`∫ y₁ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..1, ρ_N^{(2)}(y₁, y₂) = 1`. -/
theorem integral_integral_gegenbauerTwoPointY {N : ℕ} (hN : 2 ≤ N) :
    ∫ y₁ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..1, gegenbauerTwoPointY N y₁ y₂ = 1 := by
  have hcongr : ∫ y₁ in (-1 : ℝ)..1, ∫ y₂ in (-1 : ℝ)..1, gegenbauerTwoPointY N y₁ y₂ =
      ∫ y₁ in (-1 : ℝ)..1, (N : ℝ)⁻¹ * gegenbauerDensityY N y₁ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with y₁ hy₁ hy_mem
    exact integral_gegenbauerTwoPointY_right hN (hy₁ hy_mem)
  rw [hcongr, intervalIntegral.integral_const_mul, integral_gegenbauerDensityY N]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  exact inv_mul_cancel₀ (by linarith : (N : ℝ) ≠ 0)

/-- The printed two-point formula from Eq. (`eq: rho2`) with `K_N(y₂, y₂)` in place of
`K_N(y₂, y₁)` in the `(2, 1)` entry. -/
def printedTwoPointY (N : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  (((N : ℝ) * ((N : ℝ) - 1))⁻¹) *
    Matrix.det !![gegenbauerKernel N y₁ y₁, gegenbauerKernel N y₁ y₂;
                gegenbauerKernel N y₂ y₂, gegenbauerKernel N y₂ y₂]

/-- **Erratum witness for Eq. (`eq: rho2`)**: at `N = 2`, `y₁ = 12 / 13`, `y₂ = 4 / 5`, the
printed formula fails symmetry
(`printedTwoPointY 2 (12 / 13) (4 / 5) ≠ printedTwoPointY 2 (4 / 5) (12 / 13)`) and takes a
strictly negative value (`printedTwoPointY 2 (12 / 13) (4 / 5) < 0`). -/
theorem printedTwoPointY_witness :
    printedTwoPointY 2 (12 / 13) (4 / 5) ≠ printedTwoPointY 2 (4 / 5) (12 / 13) ∧
      printedTwoPointY 2 (12 / 13) (4 / 5) < 0 := by
  have hnorm2 : gegenbauerNormConst (-1 / 2) 2 = 1 / 3 := by
    rw [gegenbauerNormConst_neg_half (le_refl 2)]; norm_num
  have hnorm3 : gegenbauerNormConst (-1 / 2) 3 = 1 / 15 := by
    rw [gegenbauerNormConst_neg_half (by norm_num)]; norm_num
  have hp2_a : (nonclassicalGegenbauerOrthonormal 2).eval (12 / 13) = 25 * Real.sqrt 3 / 338 := by
    rw [nonclassicalGegenbauerOrthonormal_apply, hnorm2, gegenbauerPoly_neg_half_two,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hp3_a :
      (nonclassicalGegenbauerOrthonormal 3).eval (12 / 13) = 150 * Real.sqrt 15 / 2197 := by
    rw [nonclassicalGegenbauerOrthonormal_apply, hnorm3, gegenbauerPoly_neg_half_three,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hp2_b : (nonclassicalGegenbauerOrthonormal 2).eval (4 / 5) = 9 * Real.sqrt 3 / 50 := by
    rw [nonclassicalGegenbauerOrthonormal_apply, hnorm2, gegenbauerPoly_neg_half_two,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hp3_b : (nonclassicalGegenbauerOrthonormal 3).eval (4 / 5) = 18 * Real.sqrt 15 / 125 := by
    rw [nonclassicalGegenbauerOrthonormal_apply, hnorm3, gegenbauerPoly_neg_half_three,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hKaa : gegenbauerKernel 2 (12 / 13) (12 / 13) = 66675 / 114244 := by
    rw [gegenbauerKernel_def, Finset.sum_range_succ, Finset.sum_range_one, hp2_a, hp3_a]
    have hsq :
        Real.sqrt ((1 - (12 / 13 : ℝ) ^ 2)⁻¹ * (1 - (12 / 13 : ℝ) ^ 2)⁻¹) = 169 / 25 := by
      rw [Real.sqrt_mul_self (by norm_num)]
      norm_num
    rw [hsq]
    calc (169 / 25 : ℝ) * (25 * Real.sqrt 3 / 338 * (25 * Real.sqrt 3 / 338) +
          150 * Real.sqrt 15 / 2197 * (150 * Real.sqrt 15 / 2197))
        = (169 / 25 : ℝ) * (625 * (Real.sqrt 3) ^ 2 / 114244 +
            22500 * (Real.sqrt 15) ^ 2 / 4826809) := by ring
      _ = 66675 / 114244 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
          norm_num
  have hKab : gegenbauerKernel 2 (12 / 13) (4 / 5) = 549 / 676 := by
    rw [gegenbauerKernel_def, Finset.sum_range_succ, Finset.sum_range_one, hp2_a, hp2_b,
      hp3_a, hp3_b]
    have hsq : Real.sqrt ((1 - (12 / 13 : ℝ) ^ 2)⁻¹ * (1 - (4 / 5 : ℝ) ^ 2)⁻¹) = 13 / 3 := by
      rw [show (1 - (12 / 13 : ℝ) ^ 2)⁻¹ * (1 - (4 / 5 : ℝ) ^ 2)⁻¹ = (13 / 3 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    calc (13 / 3 : ℝ) * (25 * Real.sqrt 3 / 338 * (9 * Real.sqrt 3 / 50) +
          150 * Real.sqrt 15 / 2197 * (18 * Real.sqrt 15 / 125))
        = (13 / 3 : ℝ) * (225 * (Real.sqrt 3) ^ 2 / 16900 +
            2700 * (Real.sqrt 15) ^ 2 / 274625) := by ring
      _ = 549 / 676 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
          norm_num
  have hKbb : gegenbauerKernel 2 (4 / 5) (4 / 5) = 567 / 500 := by
    rw [gegenbauerKernel_def, Finset.sum_range_succ, Finset.sum_range_one, hp2_b, hp3_b]
    have hsq : Real.sqrt ((1 - (4 / 5 : ℝ) ^ 2)⁻¹ * (1 - (4 / 5 : ℝ) ^ 2)⁻¹) = 25 / 9 := by
      rw [Real.sqrt_mul_self (by norm_num)]
      norm_num
    rw [hsq]
    calc (25 / 9 : ℝ) * (9 * Real.sqrt 3 / 50 * (9 * Real.sqrt 3 / 50) +
          18 * Real.sqrt 15 / 125 * (18 * Real.sqrt 15 / 125))
        = (25 / 9 : ℝ) * (81 * (Real.sqrt 3) ^ 2 / 2500 +
            324 * (Real.sqrt 15) ^ 2 / 15625) := by ring
      _ = 567 / 500 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
          norm_num
  have hab_neg : printedTwoPointY 2 (12 / 13) (4 / 5) < 0 := by
    rw [printedTwoPointY, Matrix.det_fin_two_of, hKaa, hKab, hKbb]
    norm_num
  have hba_pos : 0 < printedTwoPointY 2 (4 / 5) (12 / 13) := by
    rw [printedTwoPointY, Matrix.det_fin_two_of,
      gegenbauerKernel_symm 2 (4 / 5) (12 / 13), hKaa, hKab, hKbb]
    norm_num
  exact ⟨ne_of_lt (hab_neg.trans hba_pos), hab_neg⟩

/-- Unfolded Wigner–Dyson bulk two-point correlation function `ρ^{(2)}(0, x) = 1 - (sin(πx)/(πx))^2`
for `x ≠ 0` and `0` at `x = 0`. -/
def wignerDysonTwoPoint (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 - (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2

/-- Definitional expansion of `wignerDysonTwoPoint`. -/
theorem wignerDysonTwoPoint_def (x : ℝ) :
    wignerDysonTwoPoint x =
      if x = 0 then 0 else 1 - (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 :=
  (rfl)

/-- Diagonal vanishing of `wignerDysonTwoPoint`. -/
@[simp]
theorem wignerDysonTwoPoint_zero : wignerDysonTwoPoint 0 = 0 := by
  simp [wignerDysonTwoPoint_def]

/-- Off-diagonal evaluation of `wignerDysonTwoPoint`. -/
theorem wignerDysonTwoPoint_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    wignerDysonTwoPoint x = 1 - (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by
  simp [wignerDysonTwoPoint_def, hx]

/-- Nonnegativity of `wignerDysonTwoPoint` on `ℝ` (from `|sin u| ≤ |u|`). -/
theorem wignerDysonTwoPoint_nonneg (x : ℝ) : 0 ≤ wignerDysonTwoPoint x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [wignerDysonTwoPoint_of_ne_zero hx, sub_nonneg, sq_le_one_iff_abs_le_one, abs_div]
    have hpix : 0 < |Real.pi * x| := abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hx)
    exact (div_le_one hpix).mpr Real.abs_sin_le_abs

/-- Unit value of `wignerDysonTwoPoint` at nonzero integer spacings `k ∈ ℤ \ {0}`. -/
theorem wignerDysonTwoPoint_int {k : ℤ} (hk : k ≠ 0) :
    wignerDysonTwoPoint k = 1 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [wignerDysonTwoPoint_of_ne_zero hk', mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  simp

/-! ### 4. Diffeomorphic Coordinate Transformation `y ↔ x` -/

/-- Diffeomorphism `toJacobiCoord : ℝ → (-1, 1)` defined by `y = x / √(1 + x^2)`. -/
def toJacobiCoord (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2)

/-- Inverse diffeomorphism `fromJacobiCoord : (-1, 1) → ℝ` defined by `x = y / √(1 - y^2)`. -/
def fromJacobiCoord (y : ℝ) : ℝ :=
  y / Real.sqrt (1 - y ^ 2)

/-- Definitional expansion of `toJacobiCoord`. -/
theorem toJacobiCoord_def (x : ℝ) : toJacobiCoord x = x / Real.sqrt (1 + x ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `toJacobiCoord`. -/
@[simp]
theorem toJacobiCoord_apply (x : ℝ) : toJacobiCoord x = x / Real.sqrt (1 + x ^ 2) :=
  (rfl)

/-- Definitional expansion of `fromJacobiCoord`. -/
theorem fromJacobiCoord_def (y : ℝ) : fromJacobiCoord y = y / Real.sqrt (1 - y ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `fromJacobiCoord`. -/
@[simp]
theorem fromJacobiCoord_apply (y : ℝ) : fromJacobiCoord y = y / Real.sqrt (1 - y ^ 2) :=
  (rfl)

/-- `toJacobiCoord` maps `ℝ` into `(-1, 1)`. -/
theorem toJacobiCoord_mem_Ioo (x : ℝ) : toJacobiCoord x ∈ Set.Ioo (-1) 1 := by
  rw [Set.mem_Ioo, ← abs_lt, toJacobiCoord_def, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  refine (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- Algebraic identity `1 - (toJacobiCoord x)^2 = (1 + x^2)⁻¹`. -/
theorem one_sub_toJacobiCoord_sq (x : ℝ) :
    1 - (toJacobiCoord x) ^ 2 = (1 + x ^ 2)⁻¹ := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [toJacobiCoord_def, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- Algebraic identity `1 + (fromJacobiCoord y)^2 = (1 - y^2)⁻¹` for `y ∈ (-1, 1)`. -/
theorem one_add_fromJacobiCoord_sq {y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    1 + (fromJacobiCoord y) ^ 2 = (1 - y ^ 2)⁻¹ := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [fromJacobiCoord_def, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- Left inverse property `fromJacobiCoord (toJacobiCoord x) = x`. -/
theorem fromJacobiCoord_toJacobiCoord (x : ℝ) :
    fromJacobiCoord (toJacobiCoord x) = x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [fromJacobiCoord_def, one_sub_toJacobiCoord_sq, Real.sqrt_inv, toJacobiCoord_def]
  field_simp [hs]

/-- Right inverse property `toJacobiCoord (fromJacobiCoord y) = y` on `(-1, 1)`. -/
theorem toJacobiCoord_fromJacobiCoord {y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    toJacobiCoord (fromJacobiCoord y) = y := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [toJacobiCoord_def, one_add_fromJacobiCoord_sq hy, Real.sqrt_inv, fromJacobiCoord_def]
  field_simp [hs]

/-- Injectivity of `toJacobiCoord` on `ℝ`. -/
theorem toJacobiCoord_injective : Function.Injective toJacobiCoord :=
  Function.LeftInverse.injective fromJacobiCoord_toJacobiCoord

/-- Image of `ℝ` under `toJacobiCoord` is the open interval `(-1, 1)`. -/
theorem image_toJacobiCoord_univ : toJacobiCoord '' Set.univ = Set.Ioo (-1) 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ toJacobiCoord_mem_Ioo x,
    fun hy ↦ ⟨fromJacobiCoord y, toJacobiCoord_fromJacobiCoord hy⟩⟩

/-- Derivative of `toJacobiCoord`: `d/dx (x / √(1 + x^2)) = (1 + x^2)^(-3/2)`. -/
theorem hasDerivAt_toJacobiCoord (x : ℝ) :
    HasDerivAt toJacobiCoord ((1 + x ^ 2) ^ (-(3 / 2 : ℝ))) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  have hd_rpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (1 + x ^ 2) ^ (-(1 / 2 : ℝ) - 1)) (1 + x ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hd_pow := hd_rpow.comp x hd_inner
  have hfun : toJacobiCoord =
      fun t : ℝ ↦ t * ((fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) ∘ fun t : ℝ ↦ 1 + t ^ 2) t := by
    ext t
    have ht : 0 ≤ 1 + t ^ 2 := by positivity
    simp only [Function.comp_apply]
    rw [toJacobiCoord_def, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht]
  rw [hfun]
  refine ((hasDerivAt_id x).mul hd_pow).congr_deriv ?_
  simp only [id_eq, Function.comp_apply]
  have hpow1 : (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + x ^ 2) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    conv_lhs => rw [show -(1 / 2 : ℝ) = 1 + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hpos,
      Real.rpow_one]
  have hpow2 : (1 + x ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  rw [hpow1, hpow2]
  ring

/-- Derivative of `fromJacobiCoord` on `(-1, 1)`:
`d/dy (y / √(1 - y^2)) = (1 - y^2)^(-3/2)`. -/
theorem hasDerivAt_fromJacobiCoord {y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    HasDerivAt fromJacobiCoord ((1 - y ^ 2) ^ (-(3 / 2 : ℝ))) y := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_sub (1 : ℝ)
  have hd_rpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (1 - y ^ 2) ^ (-(1 / 2 : ℝ) - 1)) (1 - y ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hd_pow := hd_rpow.comp y hd_inner
  have heq : fromJacobiCoord =ᶠ[nhds y]
      fun t : ℝ ↦ t * ((fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) ∘ fun t : ℝ ↦ 1 - t ^ 2) t := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
    have ht_pos : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [Function.comp_apply]
    rw [fromJacobiCoord_def, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos]
  refine (((hasDerivAt_id y).mul hd_pow).congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [id_eq, Function.comp_apply]
  have hpow1 : (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) = (1 - y ^ 2) * (1 - y ^ 2) ^ (-(3 / 2 : ℝ)) := by
    conv_lhs => rw [show -(1 / 2 : ℝ) = 1 + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hpos,
      Real.rpow_one]
  have hpow2 : (1 - y ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (1 - y ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  rw [hpow1, hpow2]
  ring

/-- Finite-`N` one-point eigenvalue density in the original coordinate `x ∈ ℝ`:
`ρ_N(x) = ρ_N^Y(x / √(1 + x^2)) * (1 + x^2)^(-3/2)`. -/
def gegenbauerDensityX (N : ℕ) (x : ℝ) : ℝ :=
  gegenbauerDensityY N (toJacobiCoord x) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ))

/-- Definitional expansion of `gegenbauerDensityX`. -/
theorem gegenbauerDensityX_def (N : ℕ) (x : ℝ) :
    gegenbauerDensityX N x =
      gegenbauerDensityY N (toJacobiCoord x) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `gegenbauerDensityX`. -/
@[simp]
theorem gegenbauerDensityX_apply (N : ℕ) (x : ℝ) :
    gegenbauerDensityX N x =
      gegenbauerDensityY N (toJacobiCoord x) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
  (rfl)

/-- Nonnegativity of `gegenbauerDensityX N x` on `ℝ`. -/
theorem gegenbauerDensityX_nonneg (N : ℕ) (x : ℝ) :
    0 ≤ gegenbauerDensityX N x :=
  mul_nonneg (gegenbauerDensityY_nonneg N (toJacobiCoord_mem_Ioo x))
    (Real.rpow_nonneg (by positivity) _)

/-- Total normalization of `gegenbauerDensityX N` on `ℝ`: `∫ x : ℝ, ρ_N(x) = N`. -/
theorem integral_gegenbauerDensityX (N : ℕ) :
    ∫ x : ℝ, gegenbauerDensityX N x = (N : ℝ) := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (g := gegenbauerDensityY N) MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_toJacobiCoord x).hasDerivWithinAt)
    toJacobiCoord_injective.injOn
  rw [image_toJacobiCoord_univ, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_gegenbauerDensityY N, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [gegenbauerDensityX_def, smul_eq_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_comm]

/-- Pointwise pullback of the arcsine equilibrium density `(π √(1 - y^2))⁻¹` under
`y = toJacobiCoord x` yields the standard Cauchy probability density
`ProbabilityTheory.cauchyPDFReal 0 1 x = (π (1 + x^2))⁻¹`. -/
theorem arcsine_pullback_eq_cauchyPDFReal (x : ℝ) :
    (Real.pi * Real.sqrt (1 - (toJacobiCoord x) ^ 2))⁻¹ * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) =
      ProbabilityTheory.cauchyPDFReal 0 1 x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [one_sub_toJacobiCoord_sq, Real.sqrt_inv, Real.sqrt_eq_rpow, mul_inv, inv_inv, mul_assoc,
    ← Real.rpow_add hpos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, ProbabilityTheory.cauchyPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
  rw [add_comm (1 : ℝ) (x ^ 2)]

/-- Pushforward of the arcsine equilibrium density `(π √(1 - y^2))⁻¹` on `(-1, 1)` under
`x = fromJacobiCoord y` equals the standard Cauchy density `ProbabilityTheory.cauchyPDFReal 0 1`
against every test function `h : ℝ → ℝ`. -/
theorem integral_arcsine_comp_fromJacobiCoord (h : ℝ → ℝ) :
    ∫ y in Set.Ioo (-1) 1, (Real.pi * Real.sqrt (1 - y ^ 2))⁻¹ * h (fromJacobiCoord y) =
      ∫ x : ℝ, ProbabilityTheory.cauchyPDFReal 0 1 x * h x := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (g := fun y : ℝ ↦ (Real.pi * Real.sqrt (1 - y ^ 2))⁻¹ * h (fromJacobiCoord y))
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_toJacobiCoord x).hasDerivWithinAt)
    toJacobiCoord_injective.injOn
  rw [image_toJacobiCoord_univ, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    fromJacobiCoord_toJacobiCoord, ← mul_assoc, mul_comm ((1 + x ^ 2) ^ (-(3 / 2 : ℝ))),
    arcsine_pullback_eq_cauchyPDFReal]

end Papers.arxiv_2211_07594
