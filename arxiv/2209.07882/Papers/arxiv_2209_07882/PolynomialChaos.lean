module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQtk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Polynomial Chaos Expansions and Lognormal Stochastic Processes

This module formalizes Sections 2.2 and 2.3 of Ajit Desai, *Solving Stochastic PDEs using FEniCS
and UQTk* (`arXiv:2209.07882`), covering one-dimensional probabilists' Hermite polynomials,
multidimensional Hermite polynomial chaos expansions (PCE), product-moment factorization, and the
spectral representation of lognormal stochastic processes via Galerkin projection.

## Main declarations

1. **One-dimensional Hermite polynomials**:
   * `hermiteℝ_zero`, `hermiteℝ_one`, `hermiteℝ_two`, `hermiteℝ_three`, `hermiteℝ_add_two`,
     `hermiteℝ_succ`, `hermiteℝ_recurrence`, `eval_hermiteℝ_zero`, `eval_hermiteℝ_one`,
     `eval_hermiteℝ_two`, `eval_hermiteℝ_three`: explicit low-degree formulas, pointwise
     evaluations, and three-term recurrence for `TauCeti.hermiteℝ`.
   * `integrable_eval_gaussianReal`, `integrable_hermiteℝ_mul_gaussianReal`,
     `integral_hermiteℝ_mul_gaussianReal`: Gaussian integrability and orthogonality
     `∫ H_m(x) H_n(x) dγ(x) = δ_{mn} n!`.
2. **Multidimensional Hermite chaos**:
   * `stdGaussianPi`: product standard Gaussian measure on `Fin L → ℝ`.
   * `multiHermite`, `multiHermite_zero`, `multiHermite_single_one`, `multiHermite_pair`:
     tensor-product Hermite basis polynomials `Ψ_α(x) = ∏ i, H_{α i}(x_i)`.
   * `pceIndexFinset`, `pceTermCount`, `pceTermCount_eq_choose`, `pceBasisIndex`,
     `pceExpansion`, `pceIndexedExpansion`: total-degree index sets, exact term count
     `(L + p).choose p` (with `P_u = (L + p).choose p - 1`), and graded enumeration.
   * `integral_multiHermite_mul`, `integral_multiHermite_sq`, `integral_prod_multiHermite`:
     orthogonality, variance `∏ i, (α i)!`, and `r`-fold product-moment factorization.
   * `pceTermCount_three_two`, `pce32MultiIndex`, `multiHermite_pce32MultiIndex`,
     `integral_multiHermite_pce32MultiIndex_sq`, `sum_pce32_expansion`: explicit `L = 3, p = 2`
     verification (`10` terms, `P_u = 9`).
3. **Lognormal stochastic process PCE**:
   * `gaussianKLE`, `lognormalProcess`, `lognormalMean`: Karhunen–Loève Gaussian exponent
     `g₀ + ∑ g_j ξ_j`, lognormal process `exp (g₀ + ∑ g_j ξ_j)`, and mean
     `exp (g₀ + (1/2) ∑ g_j²)`.
   * `integral_mul_eval_gaussianReal`, `integral_hermiteℝ_eval_add_gaussianReal`,
     `integral_exp_mul_hermiteℝ_gaussianReal`, `integral_multiHermite_add_gaussianPi`:
     Stein-type Gaussian integration by parts and the exact exponential-Hermite expectation
     `∫ exp(c t) H_k(t) dγ(t) = exp(c² / 2) c^k`.
   * `integral_lognormalProcess_mul_multiHermite`, `lognormalPCE_coeff`: Galerkin projection
     formula for the lognormal PCE coefficients.
   * `lognormal_pce32_expectations`, `lognormal_pce32_coeffs`, `lognormal_pce32_expansion`:
     explicit `L = 3, p = 2` lognormal PCE verification.
   * `lognormal1DLp`, `coeFn_lognormal1DLp`, `hermiteℝLp`, `coeFn_hermiteℝLp`,
     `hasSum_lognormal1DLp_basis`, `hasSum_lognormal1DLp`, `lognormalProcessLp`,
     `coeFn_lognormalProcessLp`, `multiHermiteLp`, `coeFn_multiHermiteLp`,
     `hasSum_lognormalProcessLp_basis`, `hasSum_lognormalProcessLp`: `L²` convergence of the 1D
     and `L`-dimensional lognormal Hermite chaos expansions.

## Source correspondence

Corresponds to `myArxivTemplate.tex`, Sections 2.2 (`apn:pce`) and
2.3 (`apn:lnp`), lines 306–503:
* `eq:1dhermite`: `hermiteℝ_zero`, `hermiteℝ_one`, `hermiteℝ_two`, `hermiteℝ_three`,
  `hermiteℝ_succ`, `hermiteℝ_recurrence`, `eval_hermiteℝ_zero`, `eval_hermiteℝ_one`,
  `eval_hermiteℝ_two`, `eval_hermiteℝ_three`.
* `eq:polc`, `eq:pce_rewrite`, lines 328–341: `multiHermite_zero`, `multiHermite_single_one`,
  `multiHermite_pair`, `pceExpansion`, `pceIndexedExpansion`, `integral_multiHermite_mul`.
* `apn:nPCE`: `pceTermCount_eq_choose`, `pceTermCount_sub_one_eq_choose`,
  `pceTermCount_sub_one_eq_factorial_div`.
* `eq:2Dhpoly`, `table:hpoly`: `pceTermCount_three_two`, `pce32MultiIndex`,
  `multiHermite_pce32MultiIndex`, `integral_multiHermite_pce32MultiIndex_sq`,
  `sum_pce32_expansion`.
* `eq:mhermite`: `multiHermite`, `multiHermite_apply`.
* `eq:moment`: `integral_prod_multiHermite`.
* `eq:lxgx`, `eq:gKLE`, `eq:lxgx2`: `gaussianKLE`, `lognormalProcess`.
* `eq:lpce`–`eq:apn_logPCE`: `lognormalMean`, `integral_lognormalProcess_mul_multiHermite`,
  `integral_lognormalProcess_mul_multiHermite_volume`, `integral_multiHermite_add_gaussianPi`,
  `lognormalPCE_coeff`.
* `table:logNoraml`, `eq:logPCE3`: `lognormal_pce32_expectations`, `lognormal_pce32_coeffs`,
  `lognormal_pce32_expansion`.
* `eq:logPCE2`: `hasSum_lognormal1DLp_basis`, `hasSum_lognormal1DLp`.

## Formalization Notes

The following discrepancies in the compiled source text (`arXiv:2209.07882`) are documented and
accounted for in the formalization:
1. In `table:hpoly` (row `j = 2`), the basis polynomial is printed as `ξ₁` rather than `ξ₂`
   (matching `eq:2Dhpoly`).
2. In `eq:lpce_int`, the standard Gaussian normalization constant `(2π)^{-L/2}` is omitted in front
   of the Lebesgue integral over `ℝ^L` (formalized with the normalizing factor in
   `integral_lognormalProcess_mul_multiHermite_volume`).
3. In `eq:lpce_num` and `eq:lpce_num2`, the shifted expectation is written `⟨Ψ_j(η)⟩` with
   `η_j = ξ_j - g_j` (and mismatched index `j` vs `i`). Completing the square and substituting
   `η_j = ξ_j - g_j ~ N(0, 1)` gives `ξ_j = η_j + g_j`, so the expectation is
   `⟨Ψ_i(η + g)⟩ = ∏ k, (g k)^(α k)` (formalized in `integral_multiHermite_add_gaussianPi`),
   whereas `⟨Ψ_i(ξ - g)⟩` introduces `(-1)^(|α|)` on odd-degree terms; `table:logNoraml` and
   `eq:logPCE3` use the positive signs `+g_k`.
4. In `table:logNoraml`, row 2 prints `ξ₁` instead of `ξ₂`, row 3 prints `g_i(x)` instead of
   `g₃(x)`, and the order-0 row (`1`, variance `1`, expectation `1`) is omitted (included in
   `eq:logPCE3`).
5. In `eq:logPCE2`, the upper summation bound is written `L` (denoting truncation order rather than
   dimension `L`), while exact equality holds in `L²(γ)` for the infinite series
   (`hasSum_lognormal1DLp`).
-/

public section

namespace Papers.arxiv_2209_07882

open MeasureTheory ProbabilityTheory Polynomial
open scoped Nat

/-! ## Section 2.2 (Part 1): 1D Probabilist's Hermite Polynomials -/

section Hermite1D

private lemma hermiteℝ_eq_map (n : ℕ) :
    TauCeti.hermiteℝ n = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [TauCeti.eval_hermiteℝ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  congr 2

/-- Base case `H₀(ξ) = 1` of the probabilists' Hermite polynomials over `ℝ`. -/
@[simp]
theorem hermiteℝ_zero : TauCeti.hermiteℝ 0 = 1 := by
  refine Polynomial.funext fun x ↦ ?_
  simp [TauCeti.eval_hermiteℝ]

/-- First-order probabilists' Hermite polynomial `H₁(ξ) = ξ`. -/
@[simp]
theorem hermiteℝ_one : TauCeti.hermiteℝ 1 = Polynomial.X := by
  refine Polynomial.funext fun x ↦ ?_
  simp [TauCeti.eval_hermiteℝ]

/-- Second-order probabilists' Hermite polynomial `H₂(ξ) = ξ² - 1`. -/
theorem hermiteℝ_two : TauCeti.hermiteℝ 2 = Polynomial.X ^ 2 - 1 := by
  refine Polynomial.funext fun x ↦ ?_
  have h2 : (TauCeti.hermiteℝ 2).eval x = aeval x (Polynomial.hermite 2) :=
    TauCeti.eval_hermiteℝ 2 x
  rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ 1, Polynomial.hermite_one] at h2
  rw [h2]
  simp only [Polynomial.derivative_X, map_sub, map_mul, Polynomial.aeval_X, map_one,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- Third-order probabilists' Hermite polynomial `H₃(ξ) = ξ³ - 3ξ`. -/
theorem hermiteℝ_three : TauCeti.hermiteℝ 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  refine Polynomial.funext fun x ↦ ?_
  have h3 : (TauCeti.hermiteℝ 3).eval x = aeval x (Polynomial.hermite 3) :=
    TauCeti.eval_hermiteℝ 3 x
  rw [show (3 : ℕ) = 2 + 1 from rfl, Polynomial.hermite_succ 2,
    show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ 1, Polynomial.hermite_one] at h3
  rw [h3]
  simp
  ring

/-- Shifted three-term recurrence `H_{n+2}(ξ) = ξ H_{n+1}(ξ) - (n + 1) H_n(ξ)`. -/
theorem hermiteℝ_add_two (n : ℕ) :
    TauCeti.hermiteℝ (n + 2) =
      Polynomial.X * TauCeti.hermiteℝ (n + 1) - (n + 1 : ℝ) • TauCeti.hermiteℝ n := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two, map_sub, map_mul,
    Polynomial.aeval_X, nsmul_eq_mul, map_natCast, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul]
  push_cast
  rfl

/-- Three-term recurrence `H_{n+1}(ξ) = ξ H_n(ξ) - n H_{n-1}(ξ)` valid for all `n : ℕ`. -/
theorem hermiteℝ_succ (n : ℕ) :
    TauCeti.hermiteℝ (n + 1) =
      Polynomial.X * TauCeti.hermiteℝ n - (n : ℝ) • TauCeti.hermiteℝ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := hermiteℝ_add_two m
    simpa only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] using h

/-- Three-term recurrence `H_n(ξ) = ξ H_{n-1}(ξ) - (n - 1) H_{n-2}(ξ)` for `2 ≤ n`. -/
theorem hermiteℝ_recurrence {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.hermiteℝ n =
      Polynomial.X * TauCeti.hermiteℝ (n - 1) - (n - 1 : ℝ) • TauCeti.hermiteℝ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := hermiteℝ_add_two m
  have h1 : m + 2 - 1 = m + 1 := rfl
  have h2 : m + 2 - 2 = m := rfl
  have hcast : (↑(m + 2) - 1 : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [h1, h2, hcast]
  exact h

/-- Pointwise evaluation of `H₀` at `x` is `1`. -/
theorem eval_hermiteℝ_zero (x : ℝ) : (TauCeti.hermiteℝ 0).eval x = 1 := by
  simp

/-- Pointwise evaluation of `H₁` at `x` is `x`. -/
theorem eval_hermiteℝ_one (x : ℝ) : (TauCeti.hermiteℝ 1).eval x = x := by
  simp

/-- Pointwise evaluation of `H₂` at `x` is `x² - 1`. -/
theorem eval_hermiteℝ_two (x : ℝ) : (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := by
  simp [hermiteℝ_two]

/-- Pointwise evaluation of `H₃` at `x` is `x³ - 3x`. -/
theorem eval_hermiteℝ_three (x : ℝ) : (TauCeti.hermiteℝ 3).eval x = x ^ 3 - 3 * x := by
  simp [hermiteℝ_three]

/-- Derivative identity `H_n'(ξ) = n H_{n-1}(ξ)` over `ℝ`. -/
@[simp]
theorem derivative_hermiteℝ (n : ℕ) :
    Polynomial.derivative (TauCeti.hermiteℝ n) = (n : ℝ) • TauCeti.hermiteℝ (n - 1) := by
  rw [hermiteℝ_eq_map n, hermiteℝ_eq_map (n - 1), Polynomial.derivative_map,
    Polynomial.derivative_hermite]
  change (Polynomial.mapRingHom (Int.castRingHom ℝ)) (n • Polynomial.hermite (n - 1)) =
    (n : ℝ) • (Polynomial.hermite (n - 1)).map (Int.castRingHom ℝ)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  rfl

/-- Every real polynomial is integrable against the standard Gaussian measure `N(0, 1)`. -/
theorem integrable_eval_gaussianReal (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) (gaussianReal 0 1) :=
  (TauCeti.memLp_two_eval_gaussianReal 0 1 p).integrable one_le_two

private lemma integrable_eval_mul_gaussianReal (p q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * q.eval x) (gaussianReal 0 1) := by
  simpa only [Polynomial.eval_mul] using integrable_eval_gaussianReal (p * q)

/-- Every product of two 1D probabilists' Hermite polynomials is integrable against `N(0, 1)`. -/
theorem integrable_hermiteℝ_mul_gaussianReal (m n : ℕ) :
    Integrable (fun x : ℝ ↦ (TauCeti.hermiteℝ m).eval x * (TauCeti.hermiteℝ n).eval x)
      (gaussianReal 0 1) :=
  integrable_eval_mul_gaussianReal _ _

/-- Orthogonality of 1D probabilists' Hermite polynomials under `N(0, 1)`:
`∫ H_m(x) H_n(x) dγ(x) = δ_{mn} n!`. -/
theorem integral_hermiteℝ_mul_gaussianReal (m n : ℕ) :
    ∫ x : ℝ, (TauCeti.hermiteℝ m).eval x * (TauCeti.hermiteℝ n).eval x ∂(gaussianReal 0 1) =
      if m = n then (n ! : ℝ) else 0 := by
  simpa only [TauCeti.eval_hermiteℝ] using TauCeti.integral_hermite_mul_hermite_gaussianReal m n

/-- Gaussian expectation of `H_n`: `1` when `n = 0` and `0` for `n ≥ 1`. -/
theorem integral_hermiteℝ_gaussianReal (n : ℕ) :
    ∫ x : ℝ, (TauCeti.hermiteℝ n).eval x ∂(gaussianReal 0 1) =
      if n = 0 then 1 else 0 := by
  have h := integral_hermiteℝ_mul_gaussianReal 0 n
  simp only [eval_hermiteℝ_zero, one_mul] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, Ne.symm hn]

/-- Variance (second moment) of `H_n` under `N(0, 1)`: `∫ H_n(x)² dγ(x) = n!`. -/
theorem integral_hermiteℝ_sq_gaussianReal (n : ℕ) :
    ∫ x : ℝ, (TauCeti.hermiteℝ n).eval x ^ 2 ∂(gaussianReal 0 1) = (n ! : ℝ) := by
  rw [show (fun x : ℝ ↦ (TauCeti.hermiteℝ n).eval x ^ 2) =
      fun x : ℝ ↦ (TauCeti.hermiteℝ n).eval x * (TauCeti.hermiteℝ n).eval x from by
    ext x; exact sq _,
    integral_hermiteℝ_mul_gaussianReal]
  simp

end Hermite1D

/-! ## Section 2.2 (Part 2): Multidimensional Hermite Chaos -/

section MultiHermite

/-- The `L`-dimensional standard Gaussian product measure `γ^L = (N(0, 1))^L` on `Fin L → ℝ`. -/
noncomputable abbrev stdGaussianPi (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L ↦ (gaussianReal 0 1 : Measure ℝ)

/-- Definitional formula for `stdGaussianPi`. -/
theorem stdGaussianPi_def (L : ℕ) :
    stdGaussianPi L = Measure.pi fun _ : Fin L ↦ (gaussianReal 0 1 : Measure ℝ) :=
  rfl

/-- Multidimensional probabilists' Hermite polynomial chaos `Ψ_α(x) = ∏ i, H_{α i}(x_i)`
associated with multi-index `α : Fin L → ℕ`. -/
@[expose] noncomputable def multiHermite {L : ℕ} (α : Fin L → ℕ) (x : Fin L → ℝ) : ℝ :=
  ∏ i : Fin L, (TauCeti.hermiteℝ (α i)).eval (x i)

/-- Definitional formula for `multiHermite`. -/
theorem multiHermite_def {L : ℕ} (α : Fin L → ℕ) (x : Fin L → ℝ) :
    multiHermite α x = ∏ i : Fin L, (TauCeti.hermiteℝ (α i)).eval (x i) :=
  rfl

/-- Evaluation formula for `multiHermite`. -/
@[simp, grind =]
theorem multiHermite_apply {L : ℕ} (α : Fin L → ℕ) (x : Fin L → ℝ) :
    multiHermite α x = ∏ i : Fin L, (TauCeti.hermiteℝ (α i)).eval (x i) :=
  rfl

/-- The zeroth-order polynomial chaos `Ψ_0(x)` is identically `1`. -/
theorem multiHermite_zero {L : ℕ} (x : Fin L → ℝ) : multiHermite (0 : Fin L → ℕ) x = 1 := by
  simp

/-- First-order polynomial chaos `Ψ_{e_i}(x) = x_i`. -/
theorem multiHermite_single_one {L : ℕ} (i : Fin L) (x : Fin L → ℝ) :
    multiHermite (Pi.single i 1) x = x i := by
  rw [multiHermite_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Second-order polynomial chaos `Ψ_{e_i + e_j}(x) = x_i x_j - δ_{ij}`. -/
theorem multiHermite_pair {L : ℕ} (i j : Fin L) (x : Fin L → ℝ) :
    multiHermite (Pi.single i 1 + Pi.single j 1) x = x i * x j - if i = j then 1 else 0 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, multiHermite_def, Finset.prod_eq_single i]
    · simp [Pi.single_eq_same, show (1 : ℕ) + 1 = 2 from rfl]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hij, sub_zero, multiHermite_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hi0 : (Pi.single i (1 : ℕ) + Pi.single j 1 : Fin L → ℕ) i = 1 := by
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hij]
    have hj0 : (Pi.single i (1 : ℕ) + Pi.single j 1 : Fin L → ℕ) j = 1 := by
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (TauCeti.hermiteℝ
          ((Pi.single i (1 : ℕ) + Pi.single j 1 : Fin L → ℕ) k)).eval (x k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [Pi.single_eq_of_ne hk.2.1, Pi.single_eq_of_ne hk.1]
    rw [hi0, hj0, hrest]
    simp

/-- Finite set of `L`-dimensional multi-indices of total degree at most `p`. -/
@[expose] def pceIndexFinset (L p : ℕ) : Finset (Fin L →₀ ℕ) :=
  PaperLib.Finsupp.totalDegFinset (Fin L) p

/-- Definitional formula for `pceIndexFinset`. -/
theorem pceIndexFinset_def (L p : ℕ) :
    pceIndexFinset L p = PaperLib.Finsupp.totalDegFinset (Fin L) p :=
  rfl

/-- Membership characterization for `pceIndexFinset`. -/
@[simp, grind =]
theorem mem_pceIndexFinset_iff {L p : ℕ} {α : Fin L →₀ ℕ} :
    α ∈ pceIndexFinset L p ↔ α.degree ≤ p :=
  PaperLib.Finsupp.mem_totalDegFinset_iff

/-- Total number of terms in an `L`-dimensional, `p`-th order polynomial chaos expansion
(equals `P_u + 1` when indexed `0, …, P_u`). -/
@[expose] def pceTermCount (L p : ℕ) : ℕ :=
  (pceIndexFinset L p).card

/-- Definitional formula for `pceTermCount`. -/
theorem pceTermCount_def (L p : ℕ) : pceTermCount L p = (pceIndexFinset L p).card :=
  rfl

/-- Closed-form binomial count `pceTermCount L p = (L + p).choose p`. -/
theorem pceTermCount_eq_choose (L p : ℕ) : pceTermCount L p = (L + p).choose p := by
  rw [pceTermCount_def, pceIndexFinset_def, PaperLib.Finsupp.card_totalDegFinset_fin]

/-- A truncated PCE always has at least one term (the constant mode `0`). -/
theorem pceTermCount_pos (L p : ℕ) : 0 < pceTermCount L p := by
  rw [pceTermCount_eq_choose]
  exact Nat.choose_pos (Nat.le_add_left p L)

/-- Zero-based maximum index `P_u = (L + p).choose p - 1` for truncated PCEs indexed `0, …, P_u`.
-/
theorem pceTermCount_sub_one_eq_choose (L p : ℕ) :
    pceTermCount L p - 1 = (L + p).choose p - 1 := by
  rw [pceTermCount_eq_choose]

/-- Factorial form `P_u = (L + p)! / (L! p!) - 1` matching the standard PCE count formula. -/
theorem pceTermCount_sub_one_eq_factorial_div (L p : ℕ) :
    pceTermCount L p - 1 = (L + p)! / (L ! * p !) - 1 := by
  rw [pceTermCount_sub_one_eq_choose, Nat.choose_eq_factorial_div_factorial (Nat.le_add_left p L),
    Nat.add_sub_cancel, mul_comm (p !)]

/-- Canonical graded-lexicographic enumeration `Fin (pceTermCount L p) ≃ pceIndexFinset L p`. -/
@[expose] def pceBasisIndex (L p : ℕ) : Fin (pceTermCount L p) ≃ pceIndexFinset L p :=
  PaperLib.Finsupp.gradedEnum (pceIndexFinset L p)

/-- Definitional formula for `pceBasisIndex`. -/
theorem pceBasisIndex_def (L p : ℕ) :
    pceBasisIndex L p = PaperLib.Finsupp.gradedEnum (pceIndexFinset L p) :=
  rfl

/-- Index `0` in `pceBasisIndex L p` is the zero multi-index `0`. -/
@[simp]
theorem pceBasisIndex_zero (L p : ℕ) :
    (pceBasisIndex L p ⟨0, pceTermCount_pos L p⟩ : Fin L →₀ ℕ) = 0 :=
  PaperLib.Finsupp.gradedEnum_zero (PaperLib.Finsupp.zero_mem_totalDegFinset p)

/-- Total polynomial degree is monotone along `pceBasisIndex L p`. -/
theorem degree_pceBasisIndex_mono (L p : ℕ) :
    Monotone fun j : Fin (pceTermCount L p) ↦ ((pceBasisIndex L p j : Fin L →₀ ℕ)).degree :=
  PaperLib.Finsupp.degree_gradedEnum_mono (pceIndexFinset L p)

/-- Truncated `p`-th order PCE sum over `pceIndexFinset L p`. -/
@[expose] noncomputable def pceExpansion (L p : ℕ) (coeffs : pceIndexFinset L p → ℝ)
    (x : Fin L → ℝ) : ℝ :=
  ∑ α : pceIndexFinset L p, coeffs α * multiHermite (α : Fin L →₀ ℕ) x

/-- Definitional formula for `pceExpansion`. -/
theorem pceExpansion_def (L p : ℕ) (coeffs : pceIndexFinset L p → ℝ) (x : Fin L → ℝ) :
    pceExpansion L p coeffs x =
      ∑ α : pceIndexFinset L p, coeffs α * multiHermite (α : Fin L →₀ ℕ) x :=
  rfl

/-- Truncated `p`-th order PCE sum indexed by `j : Fin (pceTermCount L p)` (i.e., `0, …, P_u`). -/
@[expose] noncomputable def pceIndexedExpansion (L p : ℕ) (coeffs : Fin (pceTermCount L p) → ℝ)
    (x : Fin L → ℝ) : ℝ :=
  ∑ j : Fin (pceTermCount L p), coeffs j * multiHermite (pceBasisIndex L p j : Fin L →₀ ℕ) x

/-- Definitional formula for `pceIndexedExpansion`. -/
theorem pceIndexedExpansion_def (L p : ℕ) (coeffs : Fin (pceTermCount L p) → ℝ)
    (x : Fin L → ℝ) :
    pceIndexedExpansion L p coeffs x =
      ∑ j : Fin (pceTermCount L p),
        coeffs j * multiHermite (pceBasisIndex L p j : Fin L →₀ ℕ) x :=
  rfl

/-- The graded-indexed PCE sum coincides with the multi-index set PCE sum. -/
theorem pceIndexedExpansion_eq_pceExpansion (L p : ℕ) (coeffs : pceIndexFinset L p → ℝ)
    (x : Fin L → ℝ) :
    pceIndexedExpansion L p (fun j ↦ coeffs (pceBasisIndex L p j)) x =
      pceExpansion L p coeffs x := by
  rw [pceIndexedExpansion_def, pceExpansion_def]
  exact (pceBasisIndex L p).sum_comp fun α ↦ coeffs α * multiHermite (α : Fin L →₀ ℕ) x

/-- `multiHermite α` is continuous on `Fin L → ℝ`. -/
theorem continuous_multiHermite {L : ℕ} (α : Fin L → ℕ) : Continuous (multiHermite α) := by
  rw [funext (multiHermite_def α)]
  fun_prop

/-- `multiHermite α` is measurable on `Fin L → ℝ`. -/
theorem measurable_multiHermite {L : ℕ} (α : Fin L → ℕ) : Measurable (multiHermite α) :=
  (continuous_multiHermite α).measurable

/-- `multiHermite α` belongs to `L²(stdGaussianPi L)`. -/
theorem memLp_multiHermite {L : ℕ} (α : Fin L → ℕ) :
    MemLp (multiHermite α) 2 (stdGaussianPi L) := by
  rw [stdGaussianPi_def]
  exact (TauCeti.memLp_pi_prod (𝕜 := ℝ) (ι := Fin L)
    (μ := fun _ ↦ (gaussianReal 0 1 : Measure ℝ))
    (f := fun i t ↦ (TauCeti.hermiteℝ (α i)).eval t) fun i ↦
      TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ (α i))).ae_eq
    (Filter.Eventually.of_forall fun x ↦ (multiHermite_def α x).symm)

/-- Any finite product `∏ n : Fin r, multiHermite (α n)` is integrable under `stdGaussianPi L`. -/
theorem integrable_prod_multiHermite {L r : ℕ} (α : Fin r → Fin L → ℕ) :
    Integrable (fun x : Fin L → ℝ ↦ ∏ n : Fin r, multiHermite (α n) x) (stdGaussianPi L) := by
  have hrew : (fun x : Fin L → ℝ ↦ ∏ n : Fin r, multiHermite (α n) x) =
      fun x : Fin L → ℝ ↦ ∏ i : Fin L, (∏ n : Fin r, TauCeti.hermiteℝ (α n i)).eval (x i) := by
    ext x
    simp only [multiHermite_apply, Polynomial.eval_prod]
    exact Finset.prod_comm
  rw [hrew, stdGaussianPi_def]
  exact Integrable.fintype_prod fun i ↦
    integrable_eval_gaussianReal (∏ n : Fin r, TauCeti.hermiteℝ (α n i))

/-- Products of two multidimensional Hermite chaoses are integrable under `stdGaussianPi L`. -/
theorem integrable_multiHermite_mul {L : ℕ} (α β : Fin L → ℕ) :
    Integrable (fun x : Fin L → ℝ ↦ multiHermite α x * multiHermite β x) (stdGaussianPi L) :=
  (memLp_multiHermite α).integrable_mul (memLp_multiHermite β)

/-- **Product-moment factorization**: an `r`-fold product moment of `L`-dimensional Hermite
polynomials factors as the product of `L` one-dimensional Gaussian moments. -/
theorem integral_prod_multiHermite {L r : ℕ} (α : Fin r → Fin L → ℕ) :
    ∫ x : Fin L → ℝ, (∏ n : Fin r, multiHermite (α n) x) ∂(stdGaussianPi L) =
      ∏ i : Fin L,
        ∫ t : ℝ, (∏ n : Fin r, (TauCeti.hermiteℝ (α n i)).eval t) ∂(gaussianReal 0 1) := by
  have hrew : (fun x : Fin L → ℝ ↦ ∏ n : Fin r, multiHermite (α n) x) =
      fun x : Fin L → ℝ ↦ ∏ i : Fin L, (∏ n : Fin r, (TauCeti.hermiteℝ (α n i)).eval (x i)) := by
    ext x
    simp only [multiHermite_apply]
    exact Finset.prod_comm
  rw [hrew, stdGaussianPi_def]
  exact integral_fintype_prod_eq_prod
    (fun i t ↦ ∏ n : Fin r, (TauCeti.hermiteℝ (α n i)).eval t)

/-- **Multidimensional Hermite orthogonality**:
`∫ Ψ_α(x) Ψ_β(x) dγ^L(x) = δ_{αβ} ∏ i, (α i)!`. -/
theorem integral_multiHermite_mul {L : ℕ} (α β : Fin L → ℕ) :
    ∫ x : Fin L → ℝ, multiHermite α x * multiHermite β x ∂(stdGaussianPi L) =
      if α = β then ∏ i : Fin L, ((α i)! : ℝ) else 0 := by
  have hrew : (fun x : Fin L → ℝ ↦ multiHermite α x * multiHermite β x) =
      fun x : Fin L → ℝ ↦
        ∏ i : Fin L, (TauCeti.hermiteℝ (α i)).eval (x i) *
          (TauCeti.hermiteℝ (β i)).eval (x i) := by
    ext x
    simp only [multiHermite_apply, Finset.prod_mul_distrib]
  rw [hrew, stdGaussianPi_def,
    integral_fintype_prod_eq_prod
      (fun i t ↦ (TauCeti.hermiteℝ (α i)).eval t * (TauCeti.hermiteℝ (β i)).eval t)]
  simp_rw [integral_hermiteℝ_mul_gaussianReal]
  by_cases h : α = β
  · subst h
    simp
  · rw [ite_eq_right h]
    have hne : ∃ i : Fin L, α i ≠ β i := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Variance (second moment) of `multiHermite α` under `stdGaussianPi L`:
`∫ Ψ_α(x)² dγ^L(x) = ∏ i, (α i)!`. -/
theorem integral_multiHermite_sq {L : ℕ} (α : Fin L → ℕ) :
    ∫ x : Fin L → ℝ, multiHermite α x ^ 2 ∂(stdGaussianPi L) =
      ∏ i : Fin L, ((α i)! : ℝ) := by
  rw [show (fun x : Fin L → ℝ ↦ multiHermite α x ^ 2) =
      fun x : Fin L → ℝ ↦ multiHermite α x * multiHermite α x from by ext x; exact sq _,
    integral_multiHermite_mul]
  simp

/-- Gaussian expectation of `multiHermite α`: `1` if `α = 0`, else `0`. -/
theorem integral_multiHermite_gaussianPi {L : ℕ} (α : Fin L → ℕ) :
    ∫ x : Fin L → ℝ, multiHermite α x ∂(stdGaussianPi L) = if α = 0 then 1 else 0 := by
  have h := integral_multiHermite_mul (0 : Fin L → ℕ) α
  simp only [multiHermite_zero, one_mul] at h
  rw [h]
  by_cases h0 : α = 0
  · subst h0; simp
  · simp [h0, Ne.symm h0]

/-! ### Explicit `L = 3, p = 2` Basis and Variance Verification -/

/-- For `L = 3` and `p = 2`, the PCE has `10` terms (`P_u = 9`). -/
theorem pceTermCount_three_two : pceTermCount 3 2 = 10 := by
  rw [pceTermCount_eq_choose]
  decide

/-- For `L = 3` and `p = 2`, the maximum index is `P_u = 9`. -/
theorem pceTermCount_three_two_sub_one : pceTermCount 3 2 - 1 = 9 := by
  rw [pceTermCount_three_two]

private noncomputable def mk3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp]
private lemma mk3_apply_zero (a b c : ℕ) : mk3 a b c 0 = a := by
  simp [mk3]

@[simp]
private lemma mk3_apply_one (a b c : ℕ) : mk3 a b c 1 = b := by
  simp [mk3]

@[simp]
private lemma mk3_apply_two (a b c : ℕ) : mk3 a b c 2 = c := by
  simp [mk3]

private lemma degree_fin_three (α : Fin 3 →₀ ℕ) : α.degree = α 0 + α 1 + α 2 := by
  rw [Finsupp.degree_apply]
  have hsum : ∑ i ∈ α.support, α i = ∑ i : Fin 3, α i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi
  rw [hsum, Fin.sum_univ_three, add_assoc]

/-- Explicit ordering of the `10` multi-indices for `L = 3, p = 2` matching the `j = 0, …, 9`
second-order 3D Hermite chaos basis. -/
noncomputable def pce32MultiIndex : Fin 10 → (Fin 3 →₀ ℕ)
  | 0 => mk3 0 0 0
  | 1 => mk3 1 0 0
  | 2 => mk3 0 1 0
  | 3 => mk3 0 0 1
  | 4 => mk3 2 0 0
  | 5 => mk3 1 1 0
  | 6 => mk3 0 2 0
  | 7 => mk3 1 0 1
  | 8 => mk3 0 0 2
  | 9 => mk3 0 1 1

@[simp]
private lemma pce32_0 : pce32MultiIndex 0 = mk3 0 0 0 := rfl
@[simp]
private lemma pce32_1 : pce32MultiIndex 1 = mk3 1 0 0 := rfl
@[simp]
private lemma pce32_2 : pce32MultiIndex 2 = mk3 0 1 0 := rfl
@[simp]
private lemma pce32_3 : pce32MultiIndex 3 = mk3 0 0 1 := rfl
@[simp]
private lemma pce32_4 : pce32MultiIndex 4 = mk3 2 0 0 := rfl
@[simp]
private lemma pce32_5 : pce32MultiIndex 5 = mk3 1 1 0 := rfl
@[simp]
private lemma pce32_6 : pce32MultiIndex 6 = mk3 0 2 0 := rfl
@[simp]
private lemma pce32_7 : pce32MultiIndex 7 = mk3 1 0 1 := rfl
@[simp]
private lemma pce32_8 : pce32MultiIndex 8 = mk3 0 0 2 := rfl
@[simp]
private lemma pce32_9 : pce32MultiIndex 9 = mk3 0 1 1 := rfl

/-- Every `pce32MultiIndex j` has total degree at most `2` and lies in `pceIndexFinset 3 2`. -/
theorem pce32MultiIndex_mem (j : Fin 10) : pce32MultiIndex j ∈ pceIndexFinset 3 2 := by
  rw [mem_pceIndexFinset_iff, degree_fin_three]
  fin_cases j <;> simp

/-- The explicit `10` multi-indices in `pce32MultiIndex` are pairwise distinct. -/
theorem pce32MultiIndex_injective : Function.Injective pce32MultiIndex := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | exact absurd (congrArg (fun α : Fin 3 →₀ ℕ ↦ (α 0, α 1, α 2)) hjk) (by simp)

/-- `pce32MultiIndex` is a bijection from `Fin 10` onto `pceIndexFinset 3 2`. -/
theorem pce32MultiIndex_bijective :
    Function.Bijective
      (fun j : Fin 10 ↦ (⟨pce32MultiIndex j, pce32MultiIndex_mem j⟩ : pceIndexFinset 3 2)) := by
  refine ⟨fun j k h ↦ pce32MultiIndex_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨α, hα⟩
  rw [mem_pceIndexFinset_iff, degree_fin_three] at hα
  have h0 : α 0 ≤ 2 := by omega
  have h1 : α 1 ≤ 2 := by omega
  have h2 : α 2 ≤ 2 := by omega
  have hex : ∃ j : Fin 10, pce32MultiIndex j = α := by
    interval_cases ha : α 0 <;> interval_cases hb : α 1 <;> interval_cases hc : α 2
    · exact ⟨0, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · exact ⟨3, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · exact ⟨8, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · exact ⟨2, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · exact ⟨9, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · omega
    · exact ⟨6, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · omega
    · omega
    · exact ⟨1, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · exact ⟨7, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · omega
    · exact ⟨5, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨4, Finsupp.ext fun i ↦ by fin_cases i <;> simp [ha, hb, hc]⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, Subtype.ext hj⟩

/-- Explicit evaluations of the `10` basis functions for `L = 3, p = 2`:
`1, ξ₀, ξ₁, ξ₂, ξ₀² - 1, ξ₀ ξ₁, ξ₁² - 1, ξ₀ ξ₂, ξ₂² - 1, ξ₁ ξ₂`. -/
theorem multiHermite_pce32MultiIndex (ξ : Fin 3 → ℝ) :
    (multiHermite (pce32MultiIndex 0) ξ = 1) ∧
    (multiHermite (pce32MultiIndex 1) ξ = ξ 0) ∧
    (multiHermite (pce32MultiIndex 2) ξ = ξ 1) ∧
    (multiHermite (pce32MultiIndex 3) ξ = ξ 2) ∧
    (multiHermite (pce32MultiIndex 4) ξ = ξ 0 ^ 2 - 1) ∧
    (multiHermite (pce32MultiIndex 5) ξ = ξ 0 * ξ 1) ∧
    (multiHermite (pce32MultiIndex 6) ξ = ξ 1 ^ 2 - 1) ∧
    (multiHermite (pce32MultiIndex 7) ξ = ξ 0 * ξ 2) ∧
    (multiHermite (pce32MultiIndex 8) ξ = ξ 2 ^ 2 - 1) ∧
    (multiHermite (pce32MultiIndex 9) ξ = ξ 1 * ξ 2) := by
  simp [Fin.prod_univ_three, sq]

/-- Explicit variances `⟨Ψ_j²⟩` for `L = 3, p = 2`: `1, 1, 1, 1, 2, 1, 2, 1, 2, 1`. -/
theorem integral_multiHermite_pce32MultiIndex_sq :
    (∫ ξ, multiHermite (pce32MultiIndex 0) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 1) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 2) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 3) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 4) ξ ^ 2 ∂(stdGaussianPi 3) = 2) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 5) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 6) ξ ^ 2 ∂(stdGaussianPi 3) = 2) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 7) ξ ^ 2 ∂(stdGaussianPi 3) = 1) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 8) ξ ^ 2 ∂(stdGaussianPi 3) = 2) ∧
    (∫ ξ, multiHermite (pce32MultiIndex 9) ξ ^ 2 ∂(stdGaussianPi 3) = 1) := by
  simp_rw [integral_multiHermite_sq, Fin.prod_univ_three]
  simp

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ, add_assoc]

/-- Explicit second-order 3-variable PCE expansion in terms of `ξ₀, ξ₁, ξ₂`. -/
theorem sum_pce32_expansion (a : Fin 10 → ℝ) (ξ : Fin 3 → ℝ) :
    (∑ j : Fin 10, a j * multiHermite (pce32MultiIndex j) ξ) =
      a 0 + a 1 * ξ 0 + a 2 * ξ 1 + a 3 * ξ 2
        + a 4 * (ξ 0 ^ 2 - 1) + a 5 * (ξ 0 * ξ 1) + a 6 * (ξ 1 ^ 2 - 1)
        + a 7 * (ξ 0 * ξ 2) + a 8 * (ξ 2 ^ 2 - 1) + a 9 * (ξ 1 * ξ 2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := multiHermite_pce32MultiIndex ξ
  rw [sum_fin10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

end MultiHermite

/-! ## Section 2.3: Spectral Representation of Lognormal Stochastic Processes -/

section LognormalPCE

/-- Truncated Karhunen–Loève Gaussian exponent `g(ξ) = g₀ + ∑ j, g_j ξ_j`. -/
@[expose] def gaussianKLE (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) : ℝ :=
  g₀ + ∑ j : Fin L, g j * ξ j

/-- Definitional formula for `gaussianKLE`. -/
theorem gaussianKLE_def (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) :
    gaussianKLE g₀ g ξ = g₀ + ∑ j : Fin L, g j * ξ j :=
  rfl

/-- Evaluation formula for `gaussianKLE`. -/
@[simp, grind =]
theorem gaussianKLE_apply (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) :
    gaussianKLE g₀ g ξ = g₀ + ∑ j : Fin L, g j * ξ j :=
  rfl

/-- Lognormal stochastic process `l(ξ) = exp (g₀ + ∑ j, g_j ξ_j)`. -/
@[expose] noncomputable def lognormalProcess (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ)
    (ξ : Fin L → ℝ) : ℝ :=
  Real.exp (gaussianKLE g₀ g ξ)

/-- Definitional formula for `lognormalProcess`. -/
theorem lognormalProcess_def (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) :
    lognormalProcess g₀ g ξ = Real.exp (gaussianKLE g₀ g ξ) :=
  rfl

/-- Evaluation formula for `lognormalProcess`. -/
@[simp, grind =]
theorem lognormalProcess_apply (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) :
    lognormalProcess g₀ g ξ = Real.exp (gaussianKLE g₀ g ξ) :=
  rfl

/-- Every lognormal process sample is strictly positive. -/
theorem lognormalProcess_pos (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (ξ : Fin L → ℝ) :
    0 < lognormalProcess g₀ g ξ :=
  Real.exp_pos _

/-- Mean `l₀ = exp (g₀ + (1/2) ∑ j, g_j²)` of the truncated lognormal process. -/
@[expose] noncomputable def lognormalMean (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) : ℝ :=
  Real.exp (g₀ + (1 / 2 : ℝ) * ∑ j : Fin L, g j ^ 2)

/-- Definitional formula for `lognormalMean`. -/
theorem lognormalMean_def (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    lognormalMean g₀ g = Real.exp (g₀ + (1 / 2 : ℝ) * ∑ j : Fin L, g j ^ 2) :=
  rfl

/-- The lognormal mean `l₀` is strictly positive. -/
theorem lognormalMean_pos (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) : 0 < lognormalMean g₀ g :=
  Real.exp_pos _

/-- **Stein's identity for real polynomials**: `∫ u p(u) dγ(u) = ∫ p'(u) dγ(u)` under `N(0, 1)`. -/
theorem integral_mul_eval_gaussianReal (p : ℝ[X]) :
    ∫ u : ℝ, u * p.eval u ∂(gaussianReal 0 1) =
      ∫ u : ℝ, (Polynomial.derivative p).eval u ∂(gaussianReal 0 1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ p.eval u * Real.exp (-(u ^ 2 / 2)))
      ((Polynomial.derivative p).eval x * Real.exp (-(x ^ 2 / 2)) -
        x * p.eval x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hneg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-(2 * x / 2)) x := (hsq.div_const 2).neg
      rwa [show -(2 * x / 2) = -x from by ring] at h2
    have hmul := (p.hasDerivAt x).mul hneg.exp
    convert hmul using 1
    ring
  have hint_env : ∀ q : ℝ[X], Integrable (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 2))) :=
    fun q ↦ by
      simpa only [sub_zero, NNReal.coe_one, mul_one, neg_div] using
        TauCeti.integrable_eval_mul_gaussianEnvelope 0 q (w := 1) one_ne_zero
  have ht1 := hint_env (Polynomial.derivative p)
  have ht2 : Integrable (fun x : ℝ ↦ x * p.eval x * Real.exp (-(x ^ 2 / 2))) :=
    (hint_env (Polynomial.X * p)).congr (Filter.Eventually.of_forall fun x ↦ by simp)
  have hf := hint_env p
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (ht1.sub ht2) hf
  rw [integral_sub ht1 ht2] at hzero
  have heq : (∫ x : ℝ, x * p.eval x * Real.exp (-(x ^ 2 / 2))) =
      ∫ x : ℝ, (Polynomial.derivative p).eval x * Real.exp (-(x ^ 2 / 2)) :=
    (sub_eq_zero.mp hzero).symm
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  rw [show (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
      (x * p.eval x)) = fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (x * p.eval x * Real.exp (-(x ^ 2 / 2))) from by ext x; ring,
    show (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
      (Polynomial.derivative p).eval x) = fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      ((Polynomial.derivative p).eval x * Real.exp (-(x ^ 2 / 2))) from by ext x; ring,
    integral_const_mul, integral_const_mul, heq]

/-- **Shifted Hermite expectation**: `∫ H_k(u + c) dγ(u) = c^k` under `u ~ N(0, 1)`. -/
theorem integral_hermiteℝ_eval_add_gaussianReal (c : ℝ) (k : ℕ) :
    ∫ u : ℝ, (TauCeti.hermiteℝ k).eval (u + c) ∂(gaussianReal 0 1) = c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let p : ℝ[X] := (TauCeti.hermiteℝ k).comp (Polynomial.X + Polynomial.C c)
    have hp_eval : ∀ u : ℝ, p.eval u = (TauCeti.hermiteℝ k).eval (u + c) := fun u ↦ by
      simp [p]
    have hdp_eval : ∀ u : ℝ, (Polynomial.derivative p).eval u =
        (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c) := fun u ↦ by
      simp [p, Polynomial.derivative_comp]
    have hstein := integral_mul_eval_gaussianReal p
    simp_rw [hp_eval, hdp_eval] at hstein
    have hrec : ∀ u : ℝ, (TauCeti.hermiteℝ (k + 1)).eval (u + c) =
        c * (TauCeti.hermiteℝ k).eval (u + c) +
          (u * (TauCeti.hermiteℝ k).eval (u + c) -
            (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c)) := by
      intro u
      have hsucc : TauCeti.hermiteℝ (k + 1) =
          Polynomial.X * TauCeti.hermiteℝ k - Polynomial.derivative (TauCeti.hermiteℝ k) := by
        rw [hermiteℝ_succ k, derivative_hermiteℝ k]
      rw [hsucc, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    have hint_c : Integrable (fun u : ℝ ↦ c * (TauCeti.hermiteℝ k).eval (u + c))
        (gaussianReal 0 1) := by
      have hp' : Integrable (fun u : ℝ ↦ p.eval u) (gaussianReal 0 1) :=
        integrable_eval_gaussianReal p
      simpa only [hp_eval] using hp'.const_mul c
    have hint_u : Integrable (fun u : ℝ ↦ u * (TauCeti.hermiteℝ k).eval (u + c))
        (gaussianReal 0 1) := by
      have hxp : Integrable (fun u : ℝ ↦ (Polynomial.X * p).eval u) (gaussianReal 0 1) :=
        integrable_eval_gaussianReal _
      simpa only [Polynomial.eval_mul, Polynomial.eval_X, hp_eval] using hxp
    have hint_d : Integrable (fun u : ℝ ↦ (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c))
        (gaussianReal 0 1) := by
      have hdp' : Integrable (fun u : ℝ ↦ (Polynomial.derivative p).eval u) (gaussianReal 0 1) :=
        integrable_eval_gaussianReal _
      simpa only [hdp_eval] using hdp'
    have hsub : (∫ u : ℝ, u * (TauCeti.hermiteℝ k).eval (u + c) -
        (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c) ∂(gaussianReal 0 1)) =
        (∫ u : ℝ, u * (TauCeti.hermiteℝ k).eval (u + c) ∂(gaussianReal 0 1)) -
        ∫ u : ℝ, (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c) ∂(gaussianReal 0 1) :=
      integral_sub hint_u hint_d
    have hadd : (∫ u : ℝ, c * (TauCeti.hermiteℝ k).eval (u + c) +
        (u * (TauCeti.hermiteℝ k).eval (u + c) -
          (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c)) ∂(gaussianReal 0 1)) =
        (∫ u : ℝ, c * (TauCeti.hermiteℝ k).eval (u + c) ∂(gaussianReal 0 1)) +
        ∫ u : ℝ, u * (TauCeti.hermiteℝ k).eval (u + c) -
          (Polynomial.derivative (TauCeti.hermiteℝ k)).eval (u + c) ∂(gaussianReal 0 1) :=
      integral_add hint_c (hint_u.sub hint_d)
    simp_rw [hrec]
    rw [hadd, hsub, hstein, sub_self, add_zero, integral_const_mul, ih, pow_succ']

/-- `x ↦ exp(c x)` belongs to `L²(N(0, 1))` for every `c : ℝ`. -/
theorem memLp_exp_mul_gaussianReal (c : ℝ) :
    MemLp (fun x : ℝ ↦ Real.exp (c * x)) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have heq : (fun x : ℝ ↦ ‖Real.exp (c * x)‖ ^ 2) = fun x : ℝ ↦ Real.exp ((2 * c) * x) := by
    ext x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact integrable_exp_mul_gaussianReal (2 * c)

/-- Every `x ↦ exp(c x) * p(x)` is integrable against `N(0, 1)`. -/
theorem integrable_exp_mul_eval_gaussianReal (c : ℝ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x) * p.eval x) (gaussianReal 0 1) :=
  (memLp_exp_mul_gaussianReal c).integrable_mul (TauCeti.memLp_two_eval_gaussianReal 0 1 p)

/-- **Exact 1D Gaussian exponential-Hermite identity**:
`∫ exp(c t) H_k(t) dγ(t) = exp(c² / 2) c^k`. -/
theorem integral_exp_mul_hermiteℝ_gaussianReal (c : ℝ) (k : ℕ) :
    ∫ t : ℝ, Real.exp (c * t) * (TauCeti.hermiteℝ k).eval t ∂(gaussianReal 0 1) =
      Real.exp (c ^ 2 / 2) * c ^ k := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hrew : (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) *
      (Real.exp (c * t) * (TauCeti.hermiteℝ k).eval t)) =
      fun t : ℝ ↦ Real.exp (c ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t - c) ^ 2 / 2)) *
          (TauCeti.hermiteℝ k).eval ((t - c) + c)) := by
    ext t
    rw [sub_add_cancel]
    have hexp : Real.exp (-(t ^ 2 / 2)) * Real.exp (c * t) =
        Real.exp (c ^ 2 / 2) * Real.exp (-((t - c) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) *
          (Real.exp (c * t) * (TauCeti.hermiteℝ k).eval t)
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(t ^ 2 / 2)) * Real.exp (c * t)) *
              (TauCeti.hermiteℝ k).eval t := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (c ^ 2 / 2) * Real.exp (-((t - c) ^ 2 / 2))) *
              (TauCeti.hermiteℝ k).eval t := by rw [hexp]
      _ = Real.exp (c ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t - c) ^ 2 / 2)) *
              (TauCeti.hermiteℝ k).eval t) := by ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) *
        (TauCeti.hermiteℝ k).eval (u + c)) c]
  have hback : (∫ u : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) *
      (TauCeti.hermiteℝ k).eval (u + c)) =
      ∫ u : ℝ, (TauCeti.hermiteℝ k).eval (u + c) ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp [TauCeti.Probability.gaussianPDFReal_zero_one]
  rw [hback, integral_hermiteℝ_eval_add_gaussianReal]

/-- **Multivariate shifted chaos expectation**: `∫ Ψ_α(η + g) dγ^L(η) = ∏ i, (g i)^(α i)`. -/
theorem integral_multiHermite_add_gaussianPi {L : ℕ} (g : Fin L → ℝ) (α : Fin L → ℕ) :
    ∫ η : Fin L → ℝ, multiHermite α (η + g) ∂(stdGaussianPi L) = ∏ i : Fin L, g i ^ α i := by
  have hrew : (fun η : Fin L → ℝ ↦ multiHermite α (η + g)) =
      fun η : Fin L → ℝ ↦ ∏ i : Fin L, (TauCeti.hermiteℝ (α i)).eval (η i + g i) := by
    ext η
    simp [multiHermite_apply]
  rw [hrew, stdGaussianPi_def,
    integral_fintype_prod_eq_prod (fun i u ↦ (TauCeti.hermiteℝ (α i)).eval (u + g i))]
  simp_rw [integral_hermiteℝ_eval_add_gaussianReal]

/-- The product of a lognormal process with any Hermite chaos polynomial is integrable against
`stdGaussianPi L`. -/
theorem integrable_lognormalProcess_mul_multiHermite (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ)
    (α : Fin L → ℕ) :
    Integrable (fun ξ : Fin L → ℝ ↦ lognormalProcess g₀ g ξ * multiHermite α ξ)
      (stdGaussianPi L) := by
  have hrew : (fun ξ : Fin L → ℝ ↦ lognormalProcess g₀ g ξ * multiHermite α ξ) =
      fun ξ : Fin L → ℝ ↦
        Real.exp g₀ *
          ∏ i : Fin L, (Real.exp (g i * ξ i) * (TauCeti.hermiteℝ (α i)).eval (ξ i)) := by
    ext ξ
    simp only [lognormalProcess_apply, gaussianKLE_apply, Real.exp_add, Real.exp_sum,
      multiHermite_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [hrew, stdGaussianPi_def]
  exact (Integrable.fintype_prod fun i ↦
    integrable_exp_mul_eval_gaussianReal (g i) (TauCeti.hermiteℝ (α i))).const_mul _

/-- **Multivariate Lognormal Galerkin Numerator**:
`∫ l(ξ) Ψ_α(ξ) dγ^L(ξ) = l₀ ∏ i, (g i)^(α i)`. -/
theorem integral_lognormalProcess_mul_multiHermite (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ)
    (α : Fin L → ℕ) :
    ∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ * multiHermite α ξ ∂(stdGaussianPi L) =
      lognormalMean g₀ g * ∏ i : Fin L, g i ^ α i := by
  have hrew : (fun ξ : Fin L → ℝ ↦ lognormalProcess g₀ g ξ * multiHermite α ξ) =
      fun ξ : Fin L → ℝ ↦
        Real.exp g₀ *
          ∏ i : Fin L, (Real.exp (g i * ξ i) * (TauCeti.hermiteℝ (α i)).eval (ξ i)) := by
    ext ξ
    simp only [lognormalProcess_apply, gaussianKLE_apply, Real.exp_add, Real.exp_sum,
      multiHermite_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [hrew, integral_const_mul, stdGaussianPi_def,
    integral_fintype_prod_eq_prod
      (fun i t ↦ Real.exp (g i * t) * (TauCeti.hermiteℝ (α i)).eval t)]
  simp_rw [integral_exp_mul_hermiteℝ_gaussianReal]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add, lognormalMean_def]
  congr 2
  have hsum : ∑ i : Fin L, g i ^ 2 / 2 = (1 / 2 : ℝ) * ∑ i : Fin L, g i ^ 2 := by
    rw [← Finset.sum_div, one_div, mul_comm]
    rfl
  rw [hsum]

/-- Mean of the lognormal process: `∫ l(ξ) dγ^L(ξ) = l₀`. -/
theorem integral_lognormalProcess_eq_lognormalMean (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    ∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ ∂(stdGaussianPi L) = lognormalMean g₀ g := by
  have h := integral_lognormalProcess_mul_multiHermite g₀ g (0 : Fin L → ℕ)
  simpa only [multiHermite_zero, mul_one, Pi.zero_apply, pow_zero, Finset.prod_const_one] using h

/-- Normalized Lebesgue-integral form of the lognormal Galerkin numerator (supplying the
`(2π)^{-L/2}` Gaussian normalization constant). -/
theorem integral_lognormalProcess_mul_multiHermite_volume (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ)
    (α : Fin L → ℕ) :
    (Real.sqrt (2 * Real.pi))⁻¹ ^ L *
        ∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ * multiHermite α ξ *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin L, ξ j ^ 2)
          ∂(Measure.pi fun _ : Fin L ↦ (volume : Measure ℝ)) =
      lognormalMean g₀ g * ∫ η : Fin L → ℝ, multiHermite α (η + g) ∂(stdGaussianPi L) := by
  have hvol :
      ∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ * multiHermite α ξ ∂(stdGaussianPi L) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ L *
          ∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ * multiHermite α ξ *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin L, ξ j ^ 2)
            ∂(Measure.pi fun _ : Fin L ↦ (volume : Measure ℝ)) := by
    rw [stdGaussianPi_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity]
    have hint : Integrable
        (fun ξ : Fin L → ℝ ↦ lognormalProcess g₀ g ξ * multiHermite α ξ)
        ((Measure.pi fun _ : Fin L ↦ (volume : Measure ℝ)).withDensity
          fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
      rw [← TauCeti.Probability.pi_gaussianReal_eq_withDensity, ← stdGaussianPi_def]
      exact integrable_lognormalProcess_mul_multiHermite g₀ g α
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin L)).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun ξ : Fin L → ℝ ↦
        (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (ξ i))).toReal •
          (lognormalProcess g₀ g ξ * multiHermite α ξ)) =
        fun ξ : Fin L → ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ ^ L *
          (lognormalProcess g₀ g ξ * multiHermite α ξ *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin L, ξ j ^ 2)) := by
      ext ξ
      rw [smul_eq_mul, ENNReal.toReal_ofReal (TauCeti.Probability.prod_gaussianPDFReal_pos _ ξ).le]
      have hdens : ∏ i : Fin L, gaussianPDFReal 0 1 (ξ i) =
          (Real.sqrt (2 * Real.pi))⁻¹ ^ L * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin L, ξ j ^ 2) := by
        simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
        congr 2
        rw [Finset.sum_neg_distrib, ← Finset.sum_div]
        ring
      rw [hdens]
      ring
    rw [hpt, integral_const_mul]
  rw [← hvol, integral_lognormalProcess_mul_multiHermite, integral_multiHermite_add_gaussianPi]

/-- **Lognormal PCE Galerkin coefficient**:
`⟨l Ψ_α⟩ / ⟨Ψ_α²⟩ = l₀ ∏ i, (g i)^(α i) / (α i)!`. -/
theorem lognormalPCE_coeff (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) (α : Fin L → ℕ) :
    (∫ ξ : Fin L → ℝ, lognormalProcess g₀ g ξ * multiHermite α ξ ∂(stdGaussianPi L)) /
        (∫ ξ : Fin L → ℝ, multiHermite α ξ ^ 2 ∂(stdGaussianPi L)) =
      lognormalMean g₀ g * ∏ i : Fin L, (g i ^ α i / ((α i)! : ℝ)) := by
  rw [integral_lognormalProcess_mul_multiHermite, integral_multiHermite_sq, mul_div_assoc,
    Finset.prod_div_distrib]

/-! ### Explicit `L = 3, p = 2` Lognormal PCE Verification -/

/-- Explicit shifted chaos expectations `⟨Ψ_j(η + g)⟩` for `L = 3, p = 2`:
`1, g₀, g₁, g₂, g₀², g₀ g₁, g₁², g₀ g₂, g₂², g₁ g₂`. -/
theorem lognormal_pce32_expectations (g : Fin 3 → ℝ) :
    (∫ η, multiHermite (pce32MultiIndex 0) (η + g) ∂(stdGaussianPi 3) = 1) ∧
    (∫ η, multiHermite (pce32MultiIndex 1) (η + g) ∂(stdGaussianPi 3) = g 0) ∧
    (∫ η, multiHermite (pce32MultiIndex 2) (η + g) ∂(stdGaussianPi 3) = g 1) ∧
    (∫ η, multiHermite (pce32MultiIndex 3) (η + g) ∂(stdGaussianPi 3) = g 2) ∧
    (∫ η, multiHermite (pce32MultiIndex 4) (η + g) ∂(stdGaussianPi 3) = g 0 ^ 2) ∧
    (∫ η, multiHermite (pce32MultiIndex 5) (η + g) ∂(stdGaussianPi 3) = g 0 * g 1) ∧
    (∫ η, multiHermite (pce32MultiIndex 6) (η + g) ∂(stdGaussianPi 3) = g 1 ^ 2) ∧
    (∫ η, multiHermite (pce32MultiIndex 7) (η + g) ∂(stdGaussianPi 3) = g 0 * g 2) ∧
    (∫ η, multiHermite (pce32MultiIndex 8) (η + g) ∂(stdGaussianPi 3) = g 2 ^ 2) ∧
    (∫ η, multiHermite (pce32MultiIndex 9) (η + g) ∂(stdGaussianPi 3) = g 1 * g 2) := by
  simp_rw [integral_multiHermite_add_gaussianPi, Fin.prod_univ_three]
  simp

/-- Explicit normalized Galerkin coefficients `l_j / l₀` for `L = 3, p = 2`. -/
theorem lognormal_pce32_coeffs (g₀ : ℝ) (g : Fin 3 → ℝ) :
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 0) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 0) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 1) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 1) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * g 0) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 2) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 2) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * g 1) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 3) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 3) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * g 2) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 4) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 4) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 0 ^ 2 / 2)) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 5) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 5) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 0 * g 1)) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 6) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 6) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 1 ^ 2 / 2)) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 7) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 7) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 0 * g 2)) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 8) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 8) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 2 ^ 2 / 2)) ∧
    ((∫ ξ, lognormalProcess g₀ g ξ * multiHermite (pce32MultiIndex 9) ξ ∂(stdGaussianPi 3)) /
        (∫ ξ, multiHermite (pce32MultiIndex 9) ξ ^ 2 ∂(stdGaussianPi 3)) =
      lognormalMean g₀ g * (g 1 * g 2)) := by
  simp_rw [lognormalPCE_coeff, Fin.prod_univ_three]
  simp

/-- Explicit second-order 3-variable truncated PCE of the lognormal process. -/
theorem lognormal_pce32_expansion (g₀ : ℝ) (g ξ : Fin 3 → ℝ) :
    (∑ j : Fin 10,
      ((∫ η, lognormalProcess g₀ g η * multiHermite (pce32MultiIndex j) η ∂(stdGaussianPi 3)) /
        (∫ η, multiHermite (pce32MultiIndex j) η ^ 2 ∂(stdGaussianPi 3))) *
      multiHermite (pce32MultiIndex j) ξ) =
      lognormalMean g₀ g *
        (1 + ξ 0 * g 0 + ξ 1 * g 1 + ξ 2 * g 2
          + (ξ 0 ^ 2 - 1) * (g 0 ^ 2 / 2)
          + (ξ 0 * ξ 1) * (g 0 * g 1)
          + (ξ 1 ^ 2 - 1) * (g 1 ^ 2 / 2)
          + (ξ 0 * ξ 2) * (g 0 * g 2)
          + (ξ 2 ^ 2 - 1) * (g 2 ^ 2 / 2)
          + (ξ 1 * ξ 2) * (g 1 * g 2)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := lognormal_pce32_coeffs g₀ g
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := multiHermite_pce32MultiIndex ξ
  rw [sum_fin10, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-! ### `L²` Convergence of 1D and Multivariate Lognormal Chaos Expansions -/

/-- The 1D lognormal variable `ξ ↦ exp(μ_g + σ_g ξ)` belongs to `L²(N(0, 1))`. -/
theorem memLp_exp_add_mul_gaussianReal (μ_g σ_g : ℝ) :
    MemLp (fun ξ : ℝ ↦ Real.exp (μ_g + σ_g * ξ)) 2 (gaussianReal 0 1) := by
  have hfun : (fun ξ : ℝ ↦ Real.exp (μ_g + σ_g * ξ)) =
      fun ξ : ℝ ↦ Real.exp μ_g * Real.exp (σ_g * ξ) := by
    ext ξ; exact Real.exp_add μ_g (σ_g * ξ)
  rw [hfun]
  exact (memLp_exp_mul_gaussianReal σ_g).const_mul (Real.exp μ_g)

/-- `L²(N(0, 1))` element representing the 1D lognormal random variable `ξ ↦ exp(μ_g + σ_g ξ)`. -/
noncomputable def lognormal1DLp (μ_g σ_g : ℝ) : Lp ℝ 2 (gaussianReal 0 1) :=
  (memLp_exp_add_mul_gaussianReal μ_g σ_g).toLp _

/-- Representative equality for `lognormal1DLp`. -/
theorem coeFn_lognormal1DLp (μ_g σ_g : ℝ) :
    ⇑(lognormal1DLp μ_g σ_g) =ᵐ[gaussianReal 0 1] fun ξ : ℝ ↦ Real.exp (μ_g + σ_g * ξ) :=
  MemLp.coeFn_toLp _

/-- `L²(N(0, 1))` element representing the unnormalized 1D Hermite polynomial `H_k`. -/
noncomputable def hermiteℝLp (k : ℕ) : Lp ℝ 2 (gaussianReal 0 1) :=
  (TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ k)).toLp _

/-- Representative equality for `hermiteℝLp`. -/
theorem coeFn_hermiteℝLp (k : ℕ) :
    ⇑(hermiteℝLp k) =ᵐ[gaussianReal 0 1] fun ξ : ℝ ↦ (TauCeti.hermiteℝ k).eval ξ :=
  MemLp.coeFn_toLp _

/-- `hermiteℝLp k` equals `√(k!)` times the `k`-th orthonormal Hermite Hilbert basis vector. -/
theorem hermiteℝLp_eq_smul_basis (k : ℕ) :
    hermiteℝLp k = Real.sqrt (k ! : ℝ) • TauCeti.gaussianHermiteHilbertBasis ℝ k := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_hermiteℝLp k,
    Lp.coeFn_smul (Real.sqrt (k ! : ℝ)) (TauCeti.gaussianHermiteHilbertBasis ℝ k),
    TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ k] with x hx hsmul hbasis
  rw [hx, hsmul, Pi.smul_apply, hbasis, smul_eq_mul, TauCeti.eval_hermiteℝ,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hsqrt : Real.sqrt (k ! : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne'
  rw [mul_div_cancel₀ _ hsqrt]

/-- **1D lognormal PCE `L²(γ)` convergence (orthonormal basis form)**:
`exp(μ_g + σ_g ξ) = ∑' k, exp(μ_g + σ_g² / 2) * (σ_g^k / √(k!)) • b_k` in `L²(N(0, 1))`. -/
theorem hasSum_lognormal1DLp_basis (μ_g σ_g : ℝ) :
    HasSum (fun k : ℕ ↦
      (Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ k / Real.sqrt (k ! : ℝ))) •
        TauCeti.gaussianHermiteHilbertBasis ℝ k)
      (lognormal1DLp μ_g σ_g) := by
  have hexp := TauCeti.hasSum_gaussianHermite_expansion (𝕜 := ℝ) (lognormal1DLp μ_g σ_g)
  refine hexp.congr_fun fun k ↦ ?_
  congr 1
  have hint :
      (∫ x : ℝ, (aeval x (Polynomial.hermite k) / Real.sqrt (k ! : ℝ)) *
          (lognormal1DLp μ_g σ_g) x ∂(gaussianReal 0 1)) =
        ∫ x : ℝ, ((TauCeti.hermiteℝ k).eval x / Real.sqrt (k ! : ℝ)) *
          Real.exp (μ_g + σ_g * x) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lognormal1DLp μ_g σ_g] with x hx
    rw [hx, TauCeti.eval_hermiteℝ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hint ⊢
  rw [hint]
  have hrew :
      (fun x : ℝ ↦ ((TauCeti.hermiteℝ k).eval x / Real.sqrt (k ! : ℝ)) *
          Real.exp (μ_g + σ_g * x)) =
        fun x : ℝ ↦ (Real.exp μ_g / Real.sqrt (k ! : ℝ)) *
          (Real.exp (σ_g * x) * (TauCeti.hermiteℝ k).eval x) := by
    ext x
    rw [Real.exp_add]
    ring
  rw [hrew, integral_const_mul, integral_exp_mul_hermiteℝ_gaussianReal, Real.exp_add]
  ring

/-- **1D lognormal PCE `L²(γ)` convergence (unnormalized Hermite polynomial form)**:
`exp(μ_g + σ_g ξ) = ∑' k, exp(μ_g + σ_g² / 2) * (σ_g^k / k!) • H_k` in `L²(N(0, 1))`. -/
theorem hasSum_lognormal1DLp (μ_g σ_g : ℝ) :
    HasSum (fun k : ℕ ↦
      (Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ k / (k ! : ℝ))) • hermiteℝLp k)
      (lognormal1DLp μ_g σ_g) := by
  refine (hasSum_lognormal1DLp_basis μ_g σ_g).congr_fun fun k ↦ ?_
  rw [hermiteℝLp_eq_smul_basis k, smul_smul]
  congr 1
  have hkpos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hsq : Real.sqrt (k ! : ℝ) * Real.sqrt (k ! : ℝ) = (k ! : ℝ) :=
    Real.mul_self_sqrt hkpos.le
  have hne : Real.sqrt (k ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
  calc
    Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ k / (k ! : ℝ)) * Real.sqrt (k ! : ℝ)
        = Real.exp (μ_g + σ_g ^ 2 / 2) *
            ((σ_g ^ k / (Real.sqrt (k ! : ℝ) * Real.sqrt (k ! : ℝ))) * Real.sqrt (k ! : ℝ)) := by
          rw [hsq]
          ring
    _ = Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ k / Real.sqrt (k ! : ℝ)) := by
          field_simp [hne]

/-- The multivariate lognormal process `lognormalProcess g₀ g` belongs to `L²(stdGaussianPi L)`. -/
theorem memLp_lognormalProcess (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    MemLp (lognormalProcess g₀ g) 2 (stdGaussianPi L) := by
  have hrew : lognormalProcess g₀ g =
      fun ξ : Fin L → ℝ ↦ Real.exp g₀ * ∏ i : Fin L, Real.exp (g i * ξ i) := by
    ext ξ
    simp only [lognormalProcess_apply, gaussianKLE_apply, Real.exp_add, Real.exp_sum]
  rw [hrew, stdGaussianPi_def]
  exact (TauCeti.memLp_pi_prod (𝕜 := ℝ) (ι := Fin L)
    (μ := fun _ ↦ (gaussianReal 0 1 : Measure ℝ))
    (f := fun i t ↦ Real.exp (g i * t))
    fun i ↦ memLp_exp_mul_gaussianReal (g i)).const_mul (Real.exp g₀)

/-- `L²(stdGaussianPi L)` element representing `lognormalProcess g₀ g`. -/
noncomputable def lognormalProcessLp (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    Lp ℝ 2 (stdGaussianPi L) :=
  (memLp_lognormalProcess g₀ g).toLp _

/-- Representative equality for `lognormalProcessLp`. -/
theorem coeFn_lognormalProcessLp (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    ⇑(lognormalProcessLp g₀ g) =ᵐ[stdGaussianPi L] lognormalProcess g₀ g :=
  MemLp.coeFn_toLp _

/-- `L²(stdGaussianPi L)` element representing the unnormalized multidimensional Hermite chaos
`multiHermite α`. -/
noncomputable def multiHermiteLp {L : ℕ} (α : Fin L → ℕ) : Lp ℝ 2 (stdGaussianPi L) :=
  (memLp_multiHermite α).toLp _

/-- Representative equality for `multiHermiteLp`. -/
theorem coeFn_multiHermiteLp {L : ℕ} (α : Fin L → ℕ) :
    ⇑(multiHermiteLp α) =ᵐ[stdGaussianPi L] multiHermite α :=
  MemLp.coeFn_toLp _

/-- `multiHermiteLp α` equals `(∏ i, √((α i)!))` times `TauCeti.gaussianHermitePiBasis ℝ (Fin L) α`.
-/
theorem multiHermiteLp_eq_smul_basis {L : ℕ} (α : Fin L → ℕ) :
    multiHermiteLp α =
      (∏ i : Fin L, Real.sqrt ((α i)! : ℝ)) • TauCeti.gaussianHermitePiBasis ℝ (Fin L) α := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_multiHermiteLp α,
    Lp.coeFn_smul (∏ i : Fin L, Real.sqrt ((α i)! : ℝ))
      (TauCeti.gaussianHermitePiBasis ℝ (Fin L) α),
    TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin L) α] with x hx hsmul hbasis
  rw [hx, hsmul, Pi.smul_apply, hbasis, smul_eq_mul, multiHermite_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.eval_hermiteℝ, Algebra.algebraMap_self, RingHom.id_apply]
  have hne : Real.sqrt ((α i)! : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (α i).factorial_pos)).ne'
  rw [mul_div_cancel₀ _ hne]

/-- **Multivariate lognormal PCE `L²(γ^L)` convergence (orthonormal basis form)**. -/
theorem hasSum_lognormalProcessLp_basis (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    HasSum (fun α : Fin L → ℕ ↦
      (lognormalMean g₀ g * ∏ i : Fin L, (g i ^ α i / Real.sqrt ((α i)! : ℝ))) •
        TauCeti.gaussianHermitePiBasis ℝ (Fin L) α)
      (lognormalProcessLp g₀ g) := by
  have hexp := TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (ι := Fin L)
    (lognormalProcessLp g₀ g)
  refine hexp.congr_fun fun α ↦ ?_
  rw [TauCeti.gaussianHermitePiBasis_apply]
  congr 1
  have hint :
      (∫ x : Fin L → ℝ, (∏ i : Fin L,
          (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i)! : ℝ))) *
          (lognormalProcessLp g₀ g) x ∂(stdGaussianPi L)) =
        (∏ i : Fin L, (Real.sqrt ((α i)! : ℝ))⁻¹) *
          ∫ x : Fin L → ℝ, lognormalProcess g₀ g x * multiHermite α x ∂(stdGaussianPi L) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lognormalProcessLp g₀ g] with x hx
    rw [hx, multiHermite_apply]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, TauCeti.eval_hermiteℝ]
    ring
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hint ⊢
  rw [hint, integral_lognormalProcess_mul_multiHermite]
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
  ring

/-- **Multivariate lognormal PCE `L²(γ^L)` convergence (unnormalized Hermite chaos form)**:
`exp(g₀ + ∑ g_j ξ_j) = ∑' α, l₀ (∏ i, (g_i)^(α_i) / (α_i)!) • Ψ_α` in `L²(γ^L)`. -/
theorem hasSum_lognormalProcessLp (g₀ : ℝ) {L : ℕ} (g : Fin L → ℝ) :
    HasSum (fun α : Fin L → ℕ ↦
      (lognormalMean g₀ g * ∏ i : Fin L, (g i ^ α i / ((α i)! : ℝ))) •
        multiHermiteLp α)
      (lognormalProcessLp g₀ g) := by
  refine (hasSum_lognormalProcessLp_basis g₀ g).congr_fun fun α ↦ ?_
  rw [multiHermiteLp_eq_smul_basis α, smul_smul]
  congr 1
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hipos : (0 : ℝ) < ((α i)! : ℝ) := Nat.cast_pos.mpr (α i).factorial_pos
  have hsq : Real.sqrt ((α i)! : ℝ) * Real.sqrt ((α i)! : ℝ) = ((α i)! : ℝ) :=
    Real.mul_self_sqrt hipos.le
  have hne : Real.sqrt ((α i)! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hipos).ne'
  calc
    g i ^ α i / ((α i)! : ℝ) * Real.sqrt ((α i)! : ℝ)
        = g i ^ α i / (Real.sqrt ((α i)! : ℝ) * Real.sqrt ((α i)! : ℝ)) *
            Real.sqrt ((α i)! : ℝ) := by rw [hsq]
    _ = g i ^ α i / Real.sqrt ((α i)! : ℝ) := by field_simp [hne]

end LognormalPCE

end Papers.arxiv_2209_07882
