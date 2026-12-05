module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.HyperbolicSecant.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mixture Representations for Noncentral Hyperbolic Secant Distributions

This module formalizes the hyperbolic secant mixture representations from Sections 1, 2.2, and 3.2
of Ludwig Baringhaus and Rudolf Grübel, *Mixture representations of noncentral distributions*
(`arXiv:2206.10236v1`).

## Main declarations

* `Papers.«arxiv-2206.10236».hypSecTheta`: rescaled noncentrality parameter
  $\theta(\delta) = 2 / (e^{-\delta} + e^{\delta})^2$ (`hypSecTheta_neg`, `hypSecTheta_pos`,
  `hypSecTheta_zero`, `hypSecTheta_lt_half`).
* `Papers.«arxiv-2206.10236».hypSecWeight`,
  `Papers.«arxiv-2206.10236».hypSecCompDensityReal`: negative-binomial mixing weights
  $w_\theta(k)$ (`hypSecWeight_eq_negativeBinomialWeightReal`, `hasSum_hypSecWeight`) and
  component densities $g_k(x)$ (`hypSecCompDensityReal_eq_halfArsechBetaPDFReal`).
* `Papers.«arxiv-2206.10236».hypSecFoldedDensityReal`,
  `Papers.«arxiv-2206.10236».map_abs_add_hyperbolicSecantMeasure_eq_withDensity`,
  `Papers.«arxiv-2206.10236».hasSum_hypSecWeight_mul_compDensity`,
  `Papers.«arxiv-2206.10236».map_abs_add_hyperbolicSecantMeasure_eq_bind`: the density
  $f_\delta$ of $|X + \delta|$, its pointwise series expansion, the normalization identity for
  `hypSecIntegralCoeff` ($a_k = (-1)^k \binom{-1/2}{k} = 2^{-2k}\binom{2k}{k}$), and the
  measure-level `NegativeBinomial(1/2, \theta)` mixture of `halfArsech(Beta(1/2, k + 1/2))`.
* `Papers.«arxiv-2206.10236».identDistrib_abs_add_hypSec_halfArsech_gaussian`,
  `Papers.«arxiv-2206.10236».identDistrib_abs_add_hypSec_halfArsech_exp`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_hypSec_sq_halfArsech`: beta–gamma–
  Gaussian and exponential–Gaussian stochastic representations of $|X + \delta|$ and
  $(X + \delta)^2$.
* `Papers.«arxiv-2206.10236».hypSecSqCompDensityReal`,
  `Papers.«arxiv-2206.10236».hypSecSqFoldedDensityReal`,
  `Papers.«arxiv-2206.10236».map_sq_add_hyperbolicSecantMeasure_eq_withDensity`,
  `Papers.«arxiv-2206.10236».hasSum_hypSecWeight_mul_sqCompDensity`,
  `Papers.«arxiv-2206.10236».map_sq_add_hyperbolicSecantMeasure_eq_bind`: mixture
  representations for the squared noncentral hyperbolic secant variable $(X + \delta)^2$.
* `Papers.«arxiv-2206.10236».not_hypSecSqFoldedDensityReal_theta_eq_tsum`: counterexample
  witnessing the subscript discrepancy in Remark 3(b).

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`):
  - Section 1 (`\label{eq:hypsec0}`): `identDistrib_sq_add_hypSec_sq_halfArsech`.
  - Section 2.2 (`\label{subsec:hypsec}`, `\label{eq:densHypSec}`, `\label{eq:delta_to_theta2}`):
    `hypSecTheta`, `hypSecTheta_neg`, `hypSecTheta_pos`, `hypSecTheta_zero`, `hypSecTheta_lt_half`.
  - Section 2.2 (`\label{thm:hypsec}`, `\label{eq:reprHypSec}`, `\label{eq:reprHypSecDef1}`,
    `\label{eq:reprHypSecDef2}`): `hypSecWeight`, `hypSecCompDensityReal`,
    `hypSecFoldedDensityReal`, `hasSum_hypSecWeight_mul_compDensity`,
    `map_abs_add_hyperbolicSecantMeasure_eq_bind` (stated for all $\delta \in \mathbb{R}$,
    specializing to the noncentral regime $\delta \neq 0$).
  - Section 2.2 (`\label{remark:HypSec}`(a)): `hypSecWeight_eq_negativeBinomialWeightReal`,
    `hasSum_hypSecWeight`, `identDistrib_abs_add_hypSec_halfArsech_gaussian`,
    `identDistrib_abs_add_hypSec_halfArsech_exp`.
  - Section 2.2 (`\label{remark:HypSec}`(b)): `hypSecSqCompDensityReal`,
    `hypSecSqFoldedDensityReal`, `map_sq_add_hyperbolicSecantMeasure_eq_withDensity`,
    `hasSum_hypSecWeight_mul_sqCompDensity`, `map_sq_add_hyperbolicSecantMeasure_eq_bind`.
  - Section 3.2 (`\label{eq:repr_fdelta}`): `hypSecFoldedDensityReal_eq_exp`,
    `hypSecWeight_mul_compDensity_eq`, `hypSecIntegralCoeff`, `hypSecIntegralCoeff_eq_choose`,
    `hypSecIntegralCoeff_eq_neg_one_pow_choose`, `hasSum_hypSecIntegralCoeff_mul_pow`,
    `hasSum_hypSecIntegralCoeff_mul_weights`.

Note on `\label{remark:HypSec}`(c): the cited literature identity
$\frac{2}{\pi} X =_{\mathcal{D}} Z / \sup_{0 \le t \le 1} |W(t)|$ (attributed to L\'evy 1951
and Rogers--Williams 1994 without proof in the source) is not formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Rescaled parameter `θ(δ)` -/

/-- Rescaled noncentrality parameter $\theta(\delta) = 2 / (e^{-\delta} + e^{\delta})^2$. -/
def hypSecTheta (δ : ℝ) : ℝ :=
  2 / (Real.exp (-δ) + Real.exp δ) ^ 2

/-- Definitional unfolding of `hypSecTheta`. -/
theorem hypSecTheta_def (δ : ℝ) :
    hypSecTheta δ = 2 / (Real.exp (-δ) + Real.exp δ) ^ 2 := by
  rw [hypSecTheta]

/-- Symmetry of the rescaled parameter: $\theta(-\delta) = \theta(\delta)$. -/
@[simp, grind =]
theorem hypSecTheta_neg (δ : ℝ) : hypSecTheta (-δ) = hypSecTheta δ := by
  rw [hypSecTheta_def, hypSecTheta_def, neg_neg, add_comm]

/-- Strict positivity of the rescaled parameter: $0 < \theta(\delta)$ for all
$\delta \in \mathbb{R}$. -/
theorem hypSecTheta_pos (δ : ℝ) : 0 < hypSecTheta δ := by
  rw [hypSecTheta_def]
  positivity

/-- Value of the rescaled parameter at zero: $\theta(0) = 1 / 2$. -/
@[simp, grind =]
theorem hypSecTheta_zero : hypSecTheta 0 = 1 / 2 := by
  rw [hypSecTheta_def]
  norm_num

/-- Strict upper bound $\theta(\delta) < 1 / 2$ for every nonzero noncentrality parameter
$\delta \neq 0$. -/
theorem hypSecTheta_lt_half {δ : ℝ} (hδ : δ ≠ 0) : hypSecTheta δ < 1 / 2 := by
  rw [hypSecTheta_def]
  have hne : Real.exp δ ≠ Real.exp (-δ) := by
    intro heq
    have h1 : δ = -δ := Real.exp_injective heq
    exact hδ (by linarith)
  have hsq_pos : 0 < (Real.exp δ - Real.exp (-δ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsum_gt : 4 < (Real.exp (-δ) + Real.exp δ) ^ 2 := by
    have hid : (Real.exp (-δ) + Real.exp δ) ^ 2 =
        (Real.exp δ - Real.exp (-δ)) ^ 2 + 4 * (Real.exp δ * Real.exp (-δ)) := by
      ring
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Non-strict upper bound $\theta(\delta) \le 1 / 2$ for all $\delta \in \mathbb{R}$. -/
theorem hypSecTheta_le_half (δ : ℝ) : hypSecTheta δ ≤ 1 / 2 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · exact hypSecTheta_zero.le
  · exact (hypSecTheta_lt_half hδ).le

/-- Strict upper bound $\theta(\delta) < 1$ for all $\delta \in \mathbb{R}$. -/
theorem hypSecTheta_lt_one (δ : ℝ) : hypSecTheta δ < 1 :=
  (hypSecTheta_le_half δ).trans_lt (by norm_num)

/-- Algebraic complement identity
$1 - \theta(\delta) = \frac{e^{2\delta} + e^{-2\delta}}{(e^\delta + e^{-\delta})^2}$. -/
theorem one_sub_hypSecTheta_eq (δ : ℝ) :
    1 - hypSecTheta δ =
      (Real.exp (2 * δ) + Real.exp (-2 * δ)) / (Real.exp δ + Real.exp (-δ)) ^ 2 := by
  rw [hypSecTheta_def]
  have hden_pos : 0 < (Real.exp δ + Real.exp (-δ)) ^ 2 := by positivity
  have hden_eq : (Real.exp (-δ) + Real.exp δ) ^ 2 = (Real.exp δ + Real.exp (-δ)) ^ 2 := by ring
  have hexp2 : Real.exp (2 * δ) = Real.exp δ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hexpm2 : Real.exp (-2 * δ) = Real.exp (-δ) ^ 2 := by
    rw [show (-2 : ℝ) * δ = -δ + -δ by ring, Real.exp_add, sq]
  have hprod : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hden_eq, one_sub_div hden_pos.ne', hexp2, hexpm2]
  congr 1
  linear_combination 2 * hprod

/-! ### 2. Combinatorial identities, mixing weights, and component densities -/

/-- Rising-factorial multichoose coefficient at `1 / 2`:
`Ring.multichoose (1 / 2 : ℝ) k = (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k)`. -/
theorem multichoose_one_half_eq (k : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) k = (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (k + 1)
      have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) k
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, Nat.factorial_succ] at h1
      rw [nsmul_eq_mul] at h1 h2
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hstep : ((k + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) (k + 1) =
          (1 / 2 + (k : ℝ)) * Ring.multichoose (1 / 2 : ℝ) k := by
        apply mul_left_cancel₀ hfac_ne
        have h1' : (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) (k + 1)) =
            ((ascPochhammer ℕ k).smeval (1 / 2 : ℝ)) * (1 / 2 + (k : ℝ)) := by
          push_cast at h1 ⊢
          linear_combination h1
        have h2' : (k.factorial : ℝ) * ((1 / 2 + (k : ℝ)) * Ring.multichoose (1 / 2 : ℝ) k) =
            ((ascPochhammer ℕ k).smeval (1 / 2 : ℝ)) * (1 / 2 + (k : ℝ)) := by
          linear_combination (1 / 2 + (k : ℝ)) * h2
        exact h1'.trans h2'.symm
      have hnat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
          (4 * k + 2) * Nat.choose (2 * k) k := by
        have hch1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
        have hch0 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hch1
        rw [show 2 * k - k = k by omega] at hch0
        have h2k2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        have hmul : (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) * (k + 1) *
            (k.factorial * k.factorial) =
            ((4 * k + 2) * Nat.choose (2 * k) k) * (k + 1) * (k.factorial * k.factorial) := by
          calc
            (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) * (k + 1) *
                (k.factorial * k.factorial)
              = Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
                  rw [Nat.factorial_succ]; ring
            _ = (2 * (k + 1)).factorial := hch1
            _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h2k2
            _ = (2 * k + 2) * (2 * k + 1) *
                  (Nat.choose (2 * k) k * k.factorial * k.factorial) := by rw [← hch0]
            _ = ((4 * k + 2) * Nat.choose (2 * k) k) * (k + 1) * (k.factorial * k.factorial) := by
                  ring
        have hpos : 0 < (k + 1) * (k.factorial * k.factorial) := by positivity
        exact Nat.eq_of_mul_eq_mul_right hpos (by linear_combination hmul)
      have hreal : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast hnat
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hpow_eq : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        ring
      rw [ih] at hstep
      have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1_cast] at hstep
      apply mul_left_cancel₀ hk1_ne
      rw [hstep, hpow_eq]
      field_simp [hk1_ne]
      linarith [hreal]

/-- Alternating signed binomial identity $(-1)^k \binom{-1/2}{k} = 2^{-2k} \binom{2k}{k}$. -/
theorem neg_one_pow_mul_choose_neg_half (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (-1 / 2 : ℝ) k = (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k) := by
  have hneg : Ring.choose (-1 / 2 : ℝ) k =
      (-1 : ℝ) ^ (k : ℤ) * Ring.multichoose (1 / 2 : ℝ) k := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Ring.choose_neg', Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow]
  rw [hneg, ← mul_assoc, ← zpow_natCast (-1 : ℝ) k,
    ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num
  exact multichoose_one_half_eq k

/-- Mixing weights $w_\theta(k) = \frac{\binom{2k}{k}}{2^{2k}} (1 - \theta)^k \theta^{1/2}$. -/
def hypSecWeight (θ : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k) * (1 - θ) ^ k * Real.sqrt θ

/-- Definitional unfolding of `hypSecWeight`. -/
theorem hypSecWeight_def (θ : ℝ) (k : ℕ) :
    hypSecWeight θ k = (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k) * (1 - θ) ^ k * Real.sqrt θ := by
  rw [hypSecWeight]

/-- Nonnegativity of `hypSecWeight θ k` for $\theta \le 1$. -/
theorem hypSecWeight_nonneg {θ : ℝ} (hθ1 : θ ≤ 1) (k : ℕ) :
    0 ≤ hypSecWeight θ k := by
  rw [hypSecWeight_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (pow_nonneg (sub_nonneg.mpr hθ1) k)) (Real.sqrt_nonneg θ)

/-- Strict positivity of `hypSecWeight θ k` for $\theta \in (0, 1)$. -/
theorem hypSecWeight_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    0 < hypSecWeight θ k := by
  rw [hypSecWeight_def]
  have hchoose : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact mul_pos (mul_pos (div_pos hchoose (by positivity))
    (pow_pos (sub_pos.mpr hθ1) k)) (Real.sqrt_pos.mpr hθ0)

/-- Identification of `hypSecWeight θ k` with the `NegativeBinomial(1 / 2, θ)` weight. -/
theorem hypSecWeight_eq_negativeBinomialWeightReal (θ : ℝ) (k : ℕ) :
    hypSecWeight θ k = negativeBinomialWeightReal (1 / 2) θ k := by
  rw [hypSecWeight_def, negativeBinomialWeightReal_eq_coeff (by norm_num : (0 : ℝ) ≤ 1 / 2) k,
    multichoose_one_half_eq, Real.sqrt_eq_rpow]
  have hrpow : θ.rpow (1 / 2) = θ ^ (1 / 2 : ℝ) := rfl
  rw [hrpow]
  ring

/-- Normalization of the mixing weights: $\sum_{k=0}^\infty w_\theta(k) = 1$ for
$\theta \in (0, 1]$. -/
theorem hasSum_hypSecWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum (hypSecWeight θ) 1 := by
  have hlt : |1 - θ| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hθ1)]
    linarith
  have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 / 2) hlt).mul_right
    (Real.sqrt θ)
  have hsum_val : 1 / (1 - (1 - θ)) ^ (1 / 2 : ℝ) * Real.sqrt θ = 1 := by
    rw [show 1 - (1 - θ) = θ by ring, ← Real.sqrt_eq_rpow]
    have hs_ne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
    field_simp [hs_ne]
  rw [hsum_val] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [hypSecWeight_def, multichoose_one_half_eq]

/-- Component density $g_k(x)$ for $x > 0$ (and $0$ for $x \le 0$). -/
def hypSecCompDensityReal (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
      ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
      ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k
  else 0

/-- Definitional unfolding of `hypSecCompDensityReal`. -/
theorem hypSecCompDensityReal_def (k : ℕ) (x : ℝ) :
    hypSecCompDensityReal k x =
      if 0 < x then
        (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
          ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
          ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k
      else 0 := by
  rw [hypSecCompDensityReal]

/-- `hypSecCompDensityReal k` coincides identically with `halfArsechBetaPDFReal k`, the pushforward
density of `Beta(1 / 2, k + 1 / 2)` under `halfArsech`. -/
theorem hypSecCompDensityReal_eq_halfArsechBetaPDFReal (k : ℕ) (x : ℝ) :
    hypSecCompDensityReal k x = halfArsechBetaPDFReal k x := by
  by_cases hx : 0 < x
  · rw [hypSecCompDensityReal_def, ite_eq_left hx, halfArsechBetaPDFReal_of_pos k hx]
  · rw [hypSecCompDensityReal_def, ite_eq_right hx,
      halfArsechBetaPDFReal_of_nonpos k (not_lt.mp hx)]

/-- `hypSecCompDensityReal k x` vanishes for $x \le 0$. -/
@[simp, grind =]
theorem hypSecCompDensityReal_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    hypSecCompDensityReal k x = 0 := by
  rw [hypSecCompDensityReal_eq_halfArsechBetaPDFReal, halfArsechBetaPDFReal_of_nonpos k hx]

/-- Explicit formula for `hypSecCompDensityReal k x` when $x > 0$. -/
@[simp, grind =]
theorem hypSecCompDensityReal_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    hypSecCompDensityReal k x =
      (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
        ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
        ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k := by
  rw [hypSecCompDensityReal_def, ite_eq_left hx]

/-- Nonnegativity of `hypSecCompDensityReal k x` everywhere on $\mathbb{R}$. -/
theorem hypSecCompDensityReal_nonneg (k : ℕ) (x : ℝ) : 0 ≤ hypSecCompDensityReal k x := by
  rw [hypSecCompDensityReal_eq_halfArsechBetaPDFReal]
  exact halfArsechBetaPDFReal_nonneg k x

/-- Borel measurability of `hypSecCompDensityReal k`. -/
@[fun_prop]
theorem measurable_hypSecCompDensityReal (k : ℕ) : Measurable (hypSecCompDensityReal k) := by
  have hfun : hypSecCompDensityReal k = halfArsechBetaPDFReal k :=
    funext (hypSecCompDensityReal_eq_halfArsechBetaPDFReal k)
  rw [hfun]
  exact measurable_halfArsechBetaPDFReal k

/-- Each component density $g_k$ integrates to $1$ on $(0, \infty)$. -/
@[simp, grind =]
theorem integral_hypSecCompDensityReal (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), hypSecCompDensityReal k x = 1 := by
  have hfun : hypSecCompDensityReal k = halfArsechBetaPDFReal k :=
    funext (hypSecCompDensityReal_eq_halfArsechBetaPDFReal k)
  rw [hfun]
  exact integral_halfArsechBetaPDFReal k

/-! ### 3. Folded density and Theorem 2 -/

/-- Folded hyperbolic secant density $f_\delta(x) = f(x - \delta) + f(x + \delta)$ on $(0, \infty)$
and $0$ on $(-\infty, 0]$. -/
def hypSecFoldedDensityReal (δ x : ℝ) : ℝ :=
  if 0 < x then hyperbolicSecantPDFReal (x - δ) + hyperbolicSecantPDFReal (x + δ) else 0

/-- Definitional unfolding of `hypSecFoldedDensityReal`. -/
theorem hypSecFoldedDensityReal_def (δ x : ℝ) :
    hypSecFoldedDensityReal δ x =
      if 0 < x then hyperbolicSecantPDFReal (x - δ) + hyperbolicSecantPDFReal (x + δ) else 0 := by
  rw [hypSecFoldedDensityReal]

/-- `hypSecFoldedDensityReal δ x` vanishes for $x \le 0$. -/
@[simp, grind =]
theorem hypSecFoldedDensityReal_of_nonpos (δ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    hypSecFoldedDensityReal δ x = 0 := by
  rw [hypSecFoldedDensityReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Explicit formula for `hypSecFoldedDensityReal δ x` when $x > 0$. -/
@[simp, grind =]
theorem hypSecFoldedDensityReal_of_pos (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    hypSecFoldedDensityReal δ x =
      hyperbolicSecantPDFReal (x - δ) + hyperbolicSecantPDFReal (x + δ) := by
  rw [hypSecFoldedDensityReal_def, ite_eq_left hx]

/-- Nonnegativity of `hypSecFoldedDensityReal δ x` everywhere on $\mathbb{R}$. -/
theorem hypSecFoldedDensityReal_nonneg (δ x : ℝ) : 0 ≤ hypSecFoldedDensityReal δ x := by
  rw [hypSecFoldedDensityReal_def]
  split_ifs
  · exact add_nonneg (hyperbolicSecantPDFReal_nonneg _) (hyperbolicSecantPDFReal_nonneg _)
  · exact le_rfl

/-- Borel measurability of `hypSecFoldedDensityReal δ`. -/
@[fun_prop]
theorem measurable_hypSecFoldedDensityReal (δ : ℝ) : Measurable (hypSecFoldedDensityReal δ) := by
  unfold hypSecFoldedDensityReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_hyperbolicSecantPDFReal.comp (measurable_id.sub_const δ)).add
    (measurable_hyperbolicSecantPDFReal.comp (measurable_id.add_const δ))

/-- The law of $|X + \delta|$ for $X \sim \mathrm{Sech}$ is presented by the Lebesgue density
`hypSecFoldedDensityReal δ`. -/
theorem map_abs_add_hyperbolicSecantMeasure_eq_withDensity (δ : ℝ) :
    hyperbolicSecantMeasure.map (fun t ↦ |t + δ|) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecFoldedDensityReal δ x)) := by
  have hcomp : (fun t : ℝ ↦ |t + δ|) = abs ∘ (fun t : ℝ ↦ t + δ) := rfl
  have hshift : hyperbolicSecantMeasure.map (fun t : ℝ ↦ t + δ) =
      volume.withDensity (fun x ↦ hyperbolicSecantPDF (x - δ)) := by
    rw [hyperbolicSecantMeasure_eq_withDensity, Measure.map_add_right_withDensity]
  have hmeas : Measurable (fun x : ℝ ↦ hyperbolicSecantPDF (x - δ)) :=
    measurable_hyperbolicSecantPDF.comp (measurable_id.sub_const δ)
  rw [hcomp, ← Measure.map_map continuous_abs.measurable
      (by fun_prop : Measurable fun t : ℝ ↦ t + δ),
    hshift, TauCeti.Probability.map_abs_withDensity hmeas]
  congr 1
  funext x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), hypSecFoldedDensityReal_of_pos δ hx,
      show -x - δ = -(x + δ) by ring, hyperbolicSecantPDF_neg,
      hyperbolicSecantPDF_eq_ofReal, hyperbolicSecantPDF_eq_ofReal,
      ← ENNReal.ofReal_add (hyperbolicSecantPDFReal_nonneg _) (hyperbolicSecantPDFReal_nonneg _)]
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx),
      hypSecFoldedDensityReal_of_nonpos δ (not_lt.mp hx), ENNReal.ofReal_zero]

/-- For $X \sim \mathrm{Sech}$ and any $\delta \in \mathbb{R}$, $|X + \delta|$ admits a Lebesgue
probability density function. -/
theorem hasPDF_abs_add_hyperbolicSecant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X hyperbolicSecantMeasure P) (δ : ℝ) :
    HasPDF (fun ω ↦ |X ω + δ|) P volume := by
  have hlaw : HasLaw (fun ω ↦ |X ω + δ|)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecFoldedDensityReal δ x))) P := by
    rw [← map_abs_add_hyperbolicSecantMeasure_eq_withDensity δ]
    exact (hasLaw_map
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable.aemeasurable).comp hX
  exact hasPDF_of_hasLaw_withDensity
    (measurable_hypSecFoldedDensityReal δ).ennreal_ofReal.aemeasurable hlaw

/-- The Radon--Nikodym density of $|X + \delta|$ agrees almost everywhere with
`ENNReal.ofReal (hypSecFoldedDensityReal δ x)`. -/
theorem pdf_abs_add_hyperbolicSecant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X hyperbolicSecantMeasure P) (δ : ℝ) :
    pdf (fun ω ↦ |X ω + δ|) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (hypSecFoldedDensityReal δ x) := by
  have hlaw : HasLaw (fun ω ↦ |X ω + δ|)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecFoldedDensityReal δ x))) P := by
    rw [← map_abs_add_hyperbolicSecantMeasure_eq_withDensity δ]
    exact (hasLaw_map
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable.aemeasurable).comp hX
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_hypSecFoldedDensityReal δ).ennreal_ofReal.aemeasurable hlaw

/-- Exponential closed form of the folded density for $x > 0$:
$f_\delta(x) = \frac{2}{\pi} \frac{(e^x + e^{-x})(e^\delta + e^{-\delta})}{e^{2x} + e^{-2x} +
e^{2\delta} + e^{-2\delta}}$. -/
theorem hypSecFoldedDensityReal_eq_exp (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    hypSecFoldedDensityReal δ x =
      (2 / Real.pi) * ((Real.exp x + Real.exp (-x)) * (Real.exp δ + Real.exp (-δ))) /
        (Real.exp (2 * x) + Real.exp (-2 * x) + Real.exp (2 * δ) + Real.exp (-2 * δ)) := by
  rw [hypSecFoldedDensityReal_of_pos δ hx, hyperbolicSecantPDFReal_eq_exp,
    hyperbolicSecantPDFReal_eq_exp]
  set u := Real.exp x
  set v := Real.exp δ
  have hu_pos : 0 < u := Real.exp_pos x
  have hv_pos : 0 < v := Real.exp_pos δ
  have hxm : Real.exp (-x) = u⁻¹ := Real.exp_neg x
  have hdm : Real.exp (-δ) = v⁻¹ := Real.exp_neg δ
  have h1 : Real.exp (x - δ) = u * v⁻¹ := by rw [sub_eq_add_neg, Real.exp_add, hdm]
  have h2 : Real.exp (-(x - δ)) = u⁻¹ * v := by
    rw [show -(x - δ) = -x + δ by ring, Real.exp_add, hxm]
  have h3 : Real.exp (x + δ) = u * v := Real.exp_add x δ
  have h4 : Real.exp (-(x + δ)) = u⁻¹ * v⁻¹ := by
    rw [show -(x + δ) = -x + -δ by ring, Real.exp_add, hxm, hdm]
  have h5 : Real.exp (2 * x) = u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h6 : Real.exp (-2 * x) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg, h5]
  have h7 : Real.exp (2 * δ) = v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h8 : Real.exp (-2 * δ) = (v ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, Real.exp_neg, h7]
  rw [hxm, hdm, h1, h2, h3, h4, h5, h6, h7, h8]
  have hd1 : u * v⁻¹ + u⁻¹ * v ≠ 0 := by positivity
  have hd2 : u * v + u⁻¹ * v⁻¹ ≠ 0 := by positivity
  have hd3 : u ^ 2 + (u ^ 2)⁻¹ + v ^ 2 + (v ^ 2)⁻¹ ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hu_pos.ne', hv_pos.ne', hd1, hd2, hd3]
  ring

private lemma two_rpow_two_mul_add_three_halves (k : ℕ) :
    (2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) = 2 ^ (2 * k) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
  have h4k : (2 : ℝ) ^ (2 * (k : ℝ)) = 2 ^ (2 * k) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [Real.rpow_add zero_lt_two, h4k]

/-- Cancellation of $\binom{2k}{k}$ and $2^{2k}$ in each term $w_\theta(k) g_k(x)$ for $x > 0$. -/
theorem hypSecWeight_mul_compDensity_eq (δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    hypSecWeight (hypSecTheta δ) k * hypSecCompDensityReal k x =
      (2 ^ (3 / 2 : ℝ) / Real.pi) *
        ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
        ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k *
        (1 - hypSecTheta δ) ^ k * Real.sqrt (hypSecTheta δ) := by
  rw [hypSecWeight_def, hypSecCompDensityReal_of_pos k hx, two_rpow_two_mul_add_three_halves k]
  have hchoose_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [hchoose_ne, h2k_ne, Real.pi_ne_zero]

/-- **Pointwise hyperbolic secant mixture expansion**: for every $\delta \in \mathbb{R}$ and
$x > 0$,
$\sum_{k=0}^\infty w_{\theta(\delta)}(k) g_k(x) = f_\delta(x)$
(specializing in particular to the noncentral regime $\delta \neq 0$). -/
theorem hasSum_hypSecWeight_mul_compDensity {δ x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ hypSecWeight (hypSecTheta δ) k * hypSecCompDensityReal k x)
      (hypSecFoldedDensityReal δ x) := by
  set Sx := Real.exp x + Real.exp (-x)
  set Dx := Real.exp (2 * x) + Real.exp (-2 * x)
  set Mx := (Real.exp x - Real.exp (-x)) ^ 2
  set Sδ := Real.exp δ + Real.exp (-δ)
  set Dδ := Real.exp (2 * δ) + Real.exp (-2 * δ)
  set r := (Mx / Dx) * (1 - hypSecTheta δ)
  have hSx_pos : 0 < Sx := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hDx_pos : 0 < Dx := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hSδ_pos : 0 < Sδ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hDδ_pos : 0 < Dδ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hMx_eq : Mx = Dx - 2 := by
    dsimp only [Mx, Dx]
    have hx2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hxm2 : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
      rw [show (-2 : ℝ) * x = -x + -x by ring, Real.exp_add, sq]
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hx2, hxm2]
    linear_combination -2 * hprod
  have hMx_lt_Dx : Mx < Dx := by linarith
  have hr_nonneg : 0 ≤ r :=
    mul_nonneg (div_nonneg (sq_nonneg _) hDx_pos.le) (sub_nonneg.mpr (hypSecTheta_lt_one δ).le)
  have hr_lt_one : r < 1 := by
    have hq1 : Mx / Dx < 1 := (div_lt_one hDx_pos).mpr hMx_lt_Dx
    have hq2 : 1 - hypSecTheta δ < 1 := sub_lt_self 1 (hypSecTheta_pos δ)
    calc
      (Mx / Dx) * (1 - hypSecTheta δ) ≤ 1 * (1 - hypSecTheta δ) :=
        mul_le_mul_of_nonneg_right hq1.le (sub_nonneg.mpr (hypSecTheta_lt_one δ).le)
      _ < 1 := by linarith
  have hgeom := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left
    ((2 ^ (3 / 2 : ℝ) / Real.pi) * (Sx / Dx) * Real.sqrt (hypSecTheta δ))
  have hterm : ∀ k : ℕ,
      hypSecWeight (hypSecTheta δ) k * hypSecCompDensityReal k x =
        (2 ^ (3 / 2 : ℝ) / Real.pi) * (Sx / Dx) * Real.sqrt (hypSecTheta δ) * r ^ k := by
    intro k
    rw [hypSecWeight_mul_compDensity_eq δ k hx]
    dsimp only [r, Sx, Dx, Mx]
    rw [mul_pow]
    ring
  have hsum_eq : (2 ^ (3 / 2 : ℝ) / Real.pi) * (Sx / Dx) * Real.sqrt (hypSecTheta δ) *
      (1 - r)⁻¹ = hypSecFoldedDensityReal δ x := by
    rw [hypSecFoldedDensityReal_eq_exp δ hx]
    have hSδ_sq : Sδ ^ 2 = Dδ + 2 := by
      dsimp only [Sδ, Dδ]
      have hx2 : Real.exp (2 * δ) = Real.exp δ ^ 2 := by rw [two_mul, Real.exp_add, sq]
      have hxm2 : Real.exp (-2 * δ) = Real.exp (-δ) ^ 2 := by
        rw [show (-2 : ℝ) * δ = -δ + -δ by ring, Real.exp_add, sq]
      have hprod : Real.exp δ * Real.exp (-δ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hx2, hxm2]
      linear_combination 2 * hprod
    have h1r : 1 - r = 2 * (Dx + Dδ) / (Dx * Sδ ^ 2) := by
      dsimp only [r]
      rw [one_sub_hypSecTheta_eq δ, show Real.exp δ + Real.exp (-δ) = Sδ by rfl,
        show Real.exp (2 * δ) + Real.exp (-2 * δ) = Dδ by rfl, hMx_eq]
      field_simp [hDx_pos.ne', hSδ_pos.ne']
      rw [hSδ_sq]
      ring
    have hsqrt_theta : Real.sqrt (hypSecTheta δ) = Real.sqrt 2 / Sδ := by
      rw [hypSecTheta_def, show Real.exp (-δ) + Real.exp δ = Sδ by ring,
        Real.sqrt_div zero_le_two, Real.sqrt_sq hSδ_pos.le]
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hD_add_ne : Dx + Dδ ≠ 0 := (add_pos hDx_pos hDδ_pos).ne'
    have hDx_ne : Dx ≠ 0 := hDx_pos.ne'
    have hSδ_ne : Sδ ≠ 0 := hSδ_pos.ne'
    rw [h1r, hsqrt_theta, h2_32]
    dsimp only [Sx, Dx, Sδ, Dδ] at *
    calc
      (2 * Real.sqrt 2 / Real.pi) * ((Real.exp x + Real.exp (-x)) /
            (Real.exp (2 * x) + Real.exp (-2 * x))) *
          (Real.sqrt 2 / (Real.exp δ + Real.exp (-δ))) *
          (2 * (Real.exp (2 * x) + Real.exp (-2 * x) +
            (Real.exp (2 * δ) + Real.exp (-2 * δ))) /
            ((Real.exp (2 * x) + Real.exp (-2 * x)) * (Real.exp δ + Real.exp (-δ)) ^ 2))⁻¹
        = (2 * (Real.sqrt 2 ^ 2) * (Real.exp x + Real.exp (-x)) *
              ((Real.exp (2 * x) + Real.exp (-2 * x)) * (Real.exp δ + Real.exp (-δ)) ^ 2)) /
            (Real.pi * (Real.exp (2 * x) + Real.exp (-2 * x)) * (Real.exp δ + Real.exp (-δ)) *
              (2 * (Real.exp (2 * x) + Real.exp (-2 * x) +
                (Real.exp (2 * δ) + Real.exp (-2 * δ))))) := by
            field_simp [Real.pi_ne_zero, hDx_ne, hSδ_ne, hD_add_ne]
      _ = (4 * (Real.exp x + Real.exp (-x)) *
              ((Real.exp (2 * x) + Real.exp (-2 * x)) * (Real.exp δ + Real.exp (-δ)) ^ 2)) /
            (Real.pi * (Real.exp (2 * x) + Real.exp (-2 * x)) * (Real.exp δ + Real.exp (-δ)) *
              (2 * (Real.exp (2 * x) + Real.exp (-2 * x) +
                (Real.exp (2 * δ) + Real.exp (-2 * δ))))) := by
            rw [hsqrt2_sq]
            ring
      _ = (2 / Real.pi) * ((Real.exp x + Real.exp (-x)) * (Real.exp δ + Real.exp (-δ))) /
            (Real.exp (2 * x) + Real.exp (-2 * x) + Real.exp (2 * δ) + Real.exp (-2 * δ)) := by
            field_simp [Real.pi_ne_zero, hDx_ne, hSδ_ne, hD_add_ne]
            ring
  rw [hsum_eq] at hgeom
  exact hgeom.congr_fun hterm

/-- Unnormalized component integral $a_k$ from Section 3.2:
$a_k = \frac{2^{3/2}}{\pi} \int_0^\infty \frac{e^x + e^{-x}}{e^{2x} + e^{-2x}}
\left(\frac{(e^x - e^{-x})^2}{e^{2x} + e^{-2x}}\right)^k dx$. -/
def hypSecIntegralCoeff (k : ℕ) : ℝ :=
  (2 ^ (3 / 2 : ℝ) / Real.pi) *
    ∫ x in Set.Ioi (0 : ℝ),
      ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
        ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k

/-- Definitional unfolding of `hypSecIntegralCoeff`. -/
theorem hypSecIntegralCoeff_def (k : ℕ) :
    hypSecIntegralCoeff k =
      (2 ^ (3 / 2 : ℝ) / Real.pi) *
        ∫ x in Set.Ioi (0 : ℝ),
          ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
            ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k := by
  rw [hypSecIntegralCoeff]

/-- Exact evaluation $a_k = 2^{-2k} \binom{2k}{k}$ via the unit integral of
`hypSecCompDensityReal k`. -/
theorem hypSecIntegralCoeff_eq_choose (k : ℕ) :
    hypSecIntegralCoeff k = (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k) := by
  rw [hypSecIntegralCoeff_def]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦
        ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
          ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k)
      (fun x : ℝ ↦
        ((Real.pi * (Nat.choose (2 * k) k : ℝ)) / 2 ^ (2 * (k : ℝ) + 3 / 2)) *
          hypSecCompDensityReal k x)
      (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [hypSecCompDensityReal_of_pos k (Set.mem_Ioi.mp hx)]
    have hchoose_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hpow_ne : (2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos zero_lt_two _).ne'
    field_simp [Real.pi_ne_zero, hchoose_ne, hpow_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_hypSecCompDensityReal k, mul_one, two_rpow_two_mul_add_three_halves k]
  have h2_32_ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, h2_32_ne, h2k_ne]

/-- Binomial identification $a_k = (-1)^k \binom{-1/2}{k}$. -/
theorem hypSecIntegralCoeff_eq_neg_one_pow_choose (k : ℕ) :
    hypSecIntegralCoeff k = (-1 : ℝ) ^ k * Ring.choose (-1 / 2 : ℝ) k := by
  rw [hypSecIntegralCoeff_eq_choose, neg_one_pow_mul_choose_neg_half]

/-- Power-series identity $\sum_{k=0}^\infty a_k (1 - \theta)^k = \theta^{-1/2}$ for
$\theta \in (0, 1]$. -/
theorem hasSum_hypSecIntegralCoeff_mul_pow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum (fun k : ℕ ↦ hypSecIntegralCoeff k * (1 - θ) ^ k) (θ ^ (-(1 / 2 : ℝ))) := by
  have hlt : |1 - θ| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hθ1)]
    linarith
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 / 2) hlt
  have hval : 1 / (1 - (1 - θ)) ^ (1 / 2 : ℝ) = θ ^ (-(1 / 2 : ℝ)) := by
    rw [show 1 - (1 - θ) = θ by ring, Real.rpow_neg hθ0.le, one_div]
  rw [hval] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [hypSecIntegralCoeff_eq_choose, multichoose_one_half_eq]

/-- Normalization identity
$\sum_{k=0}^\infty a_k (1 - \theta(\delta))^k \theta(\delta)^{1/2} = 1$. -/
theorem hasSum_hypSecIntegralCoeff_mul_weights (δ : ℝ) :
    HasSum (fun k : ℕ ↦ hypSecIntegralCoeff k * (1 - hypSecTheta δ) ^ k *
      Real.sqrt (hypSecTheta δ)) 1 := by
  refine (hasSum_hypSecWeight (hypSecTheta_pos δ) (hypSecTheta_lt_one δ).le).congr_fun fun k ↦ ?_
  rw [hypSecWeight_def, hypSecIntegralCoeff_eq_choose]

/-- **Measure-level hyperbolic secant mixture representation**: for every $\delta \in \mathbb{R}$,
the law of $|X + \delta|$ ($X \sim \mathrm{Sech}$) is the $\mathrm{NegBin}(1 / 2, \theta(\delta))$
mixture of $\mathrm{halfArsech}(\mathrm{Beta}(1 / 2, k + 1 / 2))$. -/
theorem map_abs_add_hyperbolicSecantMeasure_eq_bind (δ : ℝ) :
    hyperbolicSecantMeasure.map (fun t ↦ |t + δ|) =
      (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)).bind
        (fun k ↦ (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map halfArsech) := by
  set θ := hypSecTheta δ
  have hθ0 : 0 < θ := hypSecTheta_pos δ
  have hθ1 : θ ≤ 1 := (hypSecTheta_lt_one δ).le
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (1 / 2) θ) :=
    isProbabilityMeasure_negativeBinomialMeasure (by norm_num) hθ0 hθ1
  have hcomp : (fun k : ℕ ↦ (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map halfArsech) =
      fun k : ℕ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecCompDensityReal k x)) := by
    funext k
    rw [map_halfArsech_betaMeasure k]
    simp_rw [hypSecCompDensityReal_eq_halfArsechBetaPDFReal]
  have hmeas_uncurry :
      Measurable (Function.uncurry fun k : ℕ ↦ fun x : ℝ ↦
        ENNReal.ofReal (hypSecCompDensityReal k x)) :=
    measurable_from_prod_countable_right fun k ↦ (measurable_hypSecCompDensityReal k).ennreal_ofReal
  rw [hcomp, Measure.bind_withDensity (negativeBinomialMeasure (1 / 2) θ) volume hmeas_uncurry,
    map_abs_add_hyperbolicSecantMeasure_eq_withDensity δ]
  congr 1
  funext x
  have hsum_dirac : negativeBinomialMeasure (1 / 2) θ =
      Measure.sum (fun k : ℕ ↦
        ENNReal.ofReal ((negativeBinomialMeasure (1 / 2) θ).real {k}) • Measure.dirac k) := by
    conv_lhs => rw [← Measure.sum_smul_dirac (negativeBinomialMeasure (1 / 2) θ)]
    congr 1
    funext k
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum_dirac, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    negativeBinomialMeasure_real_singleton (by norm_num : (0 : ℝ) ≤ 1 / 2) hθ0 hθ1,
    ← hypSecWeight_eq_negativeBinomialWeightReal θ]
  by_cases hx : 0 < x
  · have hsum := hasSum_hypSecWeight_mul_compDensity (δ := δ) hx
    have hnn : ∀ k : ℕ, 0 ≤ hypSecWeight θ k * hypSecCompDensityReal k x := fun k ↦
      mul_nonneg (hypSecWeight_nonneg hθ1 k) (hypSecCompDensityReal_nonneg k x)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
    refine tsum_congr fun k ↦ ?_
    exact ENNReal.ofReal_mul (hypSecWeight_nonneg hθ1 k)
  · have hxle : x ≤ 0 := not_lt.mp hx
    simp [hypSecCompDensityReal_of_nonpos _ hxle, hypSecFoldedDensityReal_of_nonpos δ hxle]

/-! ### 4. Stochastic representations (Remark 3(a) and Equation (eq:hypsec0)) -/

private lemma hasLaw_sq_stdGaussian_gamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Z ω ^ 2) (gammaMeasure (1 / 2) (1 / 2)) P := by
  have hsq : HasLaw (fun x : ℝ ↦ x ^ 2) (gammaMeasure (1 / 2) (1 / 2)) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.gaussianReal_map_sq, chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  exact hsq.comp hZ

private lemma map_halfArsech_gaussian_ratio (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1).map
        (fun y : ℕ → ℝ ↦
          halfArsech (y 0 ^ 2 / (y 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2))) =
      (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map halfArsech := by
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1
  have hcoord : ∀ j : ℕ, HasLaw (fun y : ℕ → ℝ ↦ y j) (gaussianReal 0 1) ν := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) j).hasLaw
  have hsq : ∀ j : ℕ, HasLaw (fun y : ℕ → ℝ ↦ y j ^ 2) (gammaMeasure (1 / 2) (1 / 2)) ν :=
    fun j ↦ hasLaw_sq_stdGaussian_gamma (hcoord j)
  have hind_sq : iIndepFun (fun j (y : ℕ → ℝ) ↦ y j ^ 2) ν :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hU : HasLaw (fun y : ℕ → ℝ ↦ y 0 ^ 2) (gammaMeasure (1 / 2) (1 / 2)) ν := hsq 0
  have hs_ne : (Finset.Icc 1 (2 * k + 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hV_raw := hind_sq.hasLaw_sum_gammaMeasure (s := Finset.Icc 1 (2 * k + 1))
    (a := fun _ ↦ 1 / 2) (r := 1 / 2) (by norm_num) hs_ne (fun _ _ ↦ by norm_num)
    (fun j _ ↦ hsq j)
  have hcard : (Finset.Icc 1 (2 * k + 1)).card = 2 * k + 1 := by simp
  have hsum_a : ∑ _ ∈ Finset.Icc 1 (2 * k + 1), (1 / 2 : ℝ) = (k : ℝ) + 1 / 2 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_a] at hV_raw
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 (2 * k + 1) := by simp
  have hUV : IndepFun (fun y : ℕ → ℝ ↦ y 0 ^ 2)
      (fun y : ℕ → ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2) ν := by
    have hsum_fn : (fun y : ℕ → ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2) =
        ∑ j ∈ Finset.Icc 1 (2 * k + 1), fun y : ℕ → ℝ ↦ y j ^ 2 := by
      funext y
      exact (Finset.sum_apply y (Finset.Icc 1 (2 * k + 1)) fun j y ↦ y j ^ 2).symm
    rw [hsum_fn]
    exact (hind_sq.indepFun_finsetSum_of_notMem (fun _ ↦ by fun_prop) hnot).symm
  have hbeta := hasLaw_div_add_gammaMeasure_of_indepFun
    (by norm_num) (by positivity) (by norm_num) hUV hU hV_raw
  have hmeas_ratio :
      Measurable (fun y : ℕ → ℝ ↦
        y 0 ^ 2 / (y 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2)) := by
    fun_prop
  rw [show (fun y : ℕ → ℝ ↦
      halfArsech (y 0 ^ 2 / (y 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2))) =
      halfArsech ∘ (fun y : ℕ → ℝ ↦
        y 0 ^ 2 / (y 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * k + 1), y j ^ 2)) by rfl,
    ← Measure.map_map measurable_halfArsech hmeas_ratio, hbeta.map_eq]

/-- **Beta--gamma--Gaussian representation**: if $X \sim \mathrm{Sech}$, $Y_0, Y_1, \dots$ are
i.i.d. standard normal, and $N \sim \mathrm{NegBin}(1 / 2, \theta(\delta))$ is independent of
$(Y_j)_{j \in \mathbb{N}}$, then
$|X + \delta| =_{\mathcal{D}} \mathrm{halfArsech}\!\left(\frac{Y_0^2}{Y_0^2 +
\sum_{j=1}^{2N+1} Y_j^2}\right)$. -/
theorem identDistrib_abs_add_hypSec_halfArsech_gaussian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'}
    {X : Ω → ℝ} {N : Ω' → ℕ} {Y : ℕ → Ω' → ℝ} (δ : ℝ)
    (hX : HasLaw X hyperbolicSecantMeasure P)
    (hN : HasLaw N (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)) Q)
    (hY_indep : iIndepFun Y Q)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal 0 1) Q)
    (hNY : IndepFun N (fun ω j ↦ Y j ω) Q) :
    IdentDistrib (fun ω ↦ |X ω + δ|)
      (fun ω ↦ halfArsech (Y 0 ω ^ 2 /
        (Y 0 ω ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * N ω + 1), Y j ω ^ 2))) P Q := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)) :=
    isProbabilityMeasure_negativeBinomialMeasure (by norm_num) (hypSecTheta_pos δ)
      (hypSecTheta_lt_one δ).le
  let _ : IsProbabilityMeasure Q := hN.isProbabilityMeasure
  set ρ := negativeBinomialMeasure (1 / 2) (hypSecTheta δ)
  set ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1
  have hLHS : HasLaw (fun ω ↦ |X ω + δ|) (hyperbolicSecantMeasure.map (fun t ↦ |t + δ|)) P :=
    (hasLaw_map
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable.aemeasurable).comp hX
  have hseq : AEMeasurable (fun ω j ↦ Y j ω) Q :=
    aemeasurable_pi_iff.2 fun j ↦ (hY j).aemeasurable
  have hpair : HasLaw (fun ω ↦ (N ω, fun j ↦ Y j ω)) (ρ.prod ν) Q :=
    hNY.hasLaw_prod hN (hY_indep.hasLaw_infinitePi hY hseq)
  let F : ℕ × (ℕ → ℝ) → ℝ := fun z ↦
    halfArsech (z.2 0 ^ 2 / (z.2 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (2 * z.1 + 1), z.2 j ^ 2))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun k ↦ by dsimp only [F]; fun_prop
  have hRHS_raw : HasLaw (fun ω ↦ F (N ω, fun j ↦ Y j ω)) ((ρ.prod ν).map F) Q :=
    (hasLaw_map hF.aemeasurable).comp hpair
  have hmap_eq : (ρ.prod ν).map F = hyperbolicSecantMeasure.map (fun t ↦ |t + δ|) := by
    rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.of_discrete.aemeasurable
        hF.aemeasurable,
      map_abs_add_hyperbolicSecantMeasure_eq_bind δ]
    congr 1
    funext k
    rw [Measure.map_map hF measurable_prodMk_left]
    exact map_halfArsech_gaussian_ratio k
  rw [hmap_eq] at hRHS_raw
  exact hLHS.identDistrib hRHS_raw

private lemma map_halfArsech_exp_ratio :
    let μW : ℕ → Measure ℝ := fun n ↦
      match n with | 0 => gaussianReal 0 1 | 1 => gaussianReal 0 1 | _ + 2 => expMeasure 1
    ∀ k : ℕ,
      (Measure.infinitePi μW).map
          (fun w : ℕ → ℝ ↦
            halfArsech (w 0 ^ 2 / (w 0 ^ 2 + w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)))) =
        (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map halfArsech := by
  intro μW k
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi μW
  let _ : ∀ n, IsProbabilityMeasure (μW n) := fun n ↦ by
    cases n with
    | zero => exact inferInstance
    | succ m =>
        cases m with
        | zero => exact inferInstance
        | succ j => exact isProbabilityMeasure_expMeasure one_pos
  have hcoord (n : ℕ) : HasLaw (fun w : ℕ → ℝ ↦ w n) (μW n) ν :=
    (measurePreserving_eval_infinitePi μW n).hasLaw
  have hU : HasLaw (fun w : ℕ → ℝ ↦ w 0 ^ 2) (gammaMeasure (1 / 2) (1 / 2)) ν :=
    hasLaw_sq_stdGaussian_gamma (hcoord 0)
  have hW1 : HasLaw (fun w : ℕ → ℝ ↦ w 1 ^ 2) (gammaMeasure (1 / 2) (1 / 2)) ν :=
    hasLaw_sq_stdGaussian_gamma (hcoord 1)
  have htwoE (j : ℕ) : HasLaw (fun w : ℕ → ℝ ↦ 2 * w (j + 2)) (gammaMeasure 1 (1 / 2)) ν := by
    have hE : HasLaw (fun w : ℕ → ℝ ↦ w (j + 2)) (expMeasure 1) ν := hcoord (j + 2)
    have hmul : HasLaw (fun x : ℝ ↦ 2 * x) (gammaMeasure 1 (1 / 2)) (expMeasure 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [expMeasure_map_const_mul two_pos, ← chiSquaredMeasure_two,
        chiSquaredMeasure_eq_gammaMeasure two_pos]
      norm_num
    exact hmul.comp hE
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n w ↦ w n
  have hind_eval : iIndepFun Z ν :=
    TauCeti.Probability.iIndepFun_eval_infinitePi μW
  have hV : HasLaw (fun w : ℕ → ℝ ↦ w 1 ^ 2 + ∑ j ∈ Finset.range k, 2 * w (j + 2))
      (gammaMeasure ((k : ℝ) + 1 / 2) (1 / 2)) ν := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hW1
    · have hind_E : iIndepFun (fun j (w : ℕ → ℝ) ↦ 2 * w (j + 2)) ν :=
        (hind_eval.precomp (fun (a b : ℕ) (h : a + 2 = b + 2) ↦ by omega)).comp
          (fun _ x ↦ 2 * x) (fun _ ↦ by fun_prop)
      have hs_ne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr hk_pos.ne'
      have hsumE := hind_E.hasLaw_sum_gammaMeasure (s := Finset.range k) (a := fun _ ↦ 1)
        (r := 1 / 2) (by norm_num) hs_ne (fun _ _ ↦ zero_lt_one) (fun j _ ↦ htwoE j)
      have hsum_a : ∑ _ ∈ Finset.range k, (1 : ℝ) = (k : ℝ) := by simp
      rw [hsum_a] at hsumE
      have hdisj1 : Disjoint ({1} : Set ℕ) (Set.Ici 2) := by
        rw [Set.disjoint_singleton_left]
        simp
      have h1_meas : Measurable[blockSigma Z {1}] (fun w : ℕ → ℝ ↦ w 1 ^ 2) :=
        (measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 1)).pow_const 2
      have h2_meas : Measurable[blockSigma Z (Set.Ici 2)]
          (fun w : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, 2 * w (j + 2)) :=
        Finset.measurable_sum _ fun j _ ↦
          (measurable_blockSigma_of_mem (Z := Z) (by simp : j + 2 ∈ Set.Ici 2)).const_mul 2
      have hind_W1_E : IndepFun (fun w : ℕ → ℝ ↦ w 1 ^ 2)
          (fun w : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, 2 * w (j + 2)) ν :=
        indepFun_of_measurable_blockSigma
          (hind_eval.precomp Subtype.val_injective) (fun i _ ↦ measurable_pi_apply i)
          hdisj1 h1_meas h2_meas
      have hconv := hind_W1_E.hasLaw_add hW1 hsumE
      rw [gammaMeasure_conv_gammaMeasure (by norm_num) (Nat.cast_pos.mpr hk_pos) (by norm_num),
        add_comm (1 / 2 : ℝ) (k : ℝ)] at hconv
      exact hconv
  have hV' : HasLaw (fun w : ℕ → ℝ ↦ w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2))
      (gammaMeasure ((k : ℝ) + 1 / 2) (1 / 2)) ν := by
    simpa only [Finset.mul_sum] using hV
  have hdisj0 : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hU_meas : Measurable[blockSigma Z {0}] (fun w : ℕ → ℝ ↦ w 0 ^ 2) :=
    (measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0)).pow_const 2
  have hV_meas : Measurable[blockSigma Z (Set.Ici 1)]
      (fun w : ℕ → ℝ ↦ w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)) :=
    ((measurable_blockSigma_of_mem (Z := Z) (by simp : (1 : ℕ) ∈ Set.Ici 1)).pow_const 2).add
      ((Finset.measurable_sum _ fun j _ ↦
        measurable_blockSigma_of_mem (Z := Z) (by simp : j + 2 ∈ Set.Ici 1)).const_mul 2)
  have hUV : IndepFun (fun w : ℕ → ℝ ↦ w 0 ^ 2)
      (fun w : ℕ → ℝ ↦ w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)) ν :=
    indepFun_of_measurable_blockSigma (hind_eval.precomp Subtype.val_injective)
      (fun i _ ↦ measurable_pi_apply i) hdisj0 hU_meas hV_meas
  have hbeta := hasLaw_div_add_gammaMeasure_of_indepFun
    (by norm_num) (by positivity) (by norm_num) hUV hU hV'
  have hratio_eq : (fun w : ℕ → ℝ ↦
      w 0 ^ 2 / (w 0 ^ 2 + (w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)))) =
      fun w : ℕ → ℝ ↦ w 0 ^ 2 / (w 0 ^ 2 + w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)) := by
    funext w
    rw [add_assoc]
  rw [hratio_eq] at hbeta
  have hmeas_ratio : Measurable (fun w : ℕ → ℝ ↦
      w 0 ^ 2 / (w 0 ^ 2 + w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2))) := by
    fun_prop
  rw [show (fun w : ℕ → ℝ ↦
      halfArsech (w 0 ^ 2 / (w 0 ^ 2 + w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2)))) =
      halfArsech ∘ (fun w : ℕ → ℝ ↦
        w 0 ^ 2 / (w 0 ^ 2 + w 1 ^ 2 + 2 * ∑ j ∈ Finset.range k, w (j + 2))) by rfl,
    ← Measure.map_map measurable_halfArsech hmeas_ratio, hbeta.map_eq]

/-- **Exponential--Gaussian stochastic representation for $|X + \delta|$**:
if $X \sim \mathrm{Sech}$, $X_0, X_1 \sim \mathcal{N}(0, 1)$,
$E_0, E_1, \dots \sim \mathrm{Exp}(1)$, and $N \sim \mathrm{NegBin}(1 / 2, \theta(\delta))$ are
mutually independent, then
$|X + \delta| =_{\mathcal{D}} \mathrm{halfArsech}\!\left(\frac{X_0^2}{X_0^2 + X_1^2 +
2 \sum_{j=0}^{N-1} E_j}\right)$. -/
theorem identDistrib_abs_add_hypSec_halfArsech_exp
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'}
    {X : Ω → ℝ} {X₀ X₁ : Ω' → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ} (δ : ℝ)
    (hX : HasLaw X hyperbolicSecantMeasure P)
    (hX₀ : HasLaw X₀ (gaussianReal 0 1) Q)
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) Q)
    (hN : HasLaw N (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)) Q)
    (hE : ∀ j, HasLaw (E j) (expMeasure 1) Q)
    (h_indep : iIndepFun (fun n : ℕ ↦
      (match n with | 0 => X₀ | 1 => X₁ | j + 2 => E j : Ω' → ℝ)) Q)
    (hN_indep : IndepFun N (fun ω ↦ (X₀ ω, X₁ ω, fun j ↦ E j ω)) Q) :
    IdentDistrib (fun ω ↦ |X ω + δ|)
      (fun ω ↦ halfArsech (X₀ ω ^ 2 /
        (X₀ ω ^ 2 + X₁ ω ^ 2 + 2 * ∑ j ∈ Finset.range (N ω), E j ω))) P Q := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)) :=
    isProbabilityMeasure_negativeBinomialMeasure (by norm_num) (hypSecTheta_pos δ)
      (hypSecTheta_lt_one δ).le
  let _ : IsProbabilityMeasure Q := hN.isProbabilityMeasure
  set ρ := negativeBinomialMeasure (1 / 2) (hypSecTheta δ)
  let W : ℕ → Ω' → ℝ := fun n ↦ match n with | 0 => X₀ | 1 => X₁ | j + 2 => E j
  let μW : ℕ → Measure ℝ := fun n ↦
    match n with | 0 => gaussianReal 0 1 | 1 => gaussianReal 0 1 | _ + 2 => expMeasure 1
  let _ : ∀ n, IsProbabilityMeasure (μW n) := fun n ↦ by
    cases n with
    | zero => exact inferInstance
    | succ m =>
        cases m with
        | zero => exact inferInstance
        | succ j => exact isProbabilityMeasure_expMeasure one_pos
  have hW : ∀ n, HasLaw (W n) (μW n) Q := fun n ↦ by
    cases n with
    | zero => exact hX₀
    | succ m =>
        cases m with
        | zero => exact hX₁
        | succ j => exact hE j
  have hW_ae : AEMeasurable (fun ω n ↦ W n ω) Q :=
    aemeasurable_pi_iff.2 fun n ↦ (hW n).aemeasurable
  have hW_law : HasLaw (fun ω n ↦ W n ω) (Measure.infinitePi μW) Q :=
    h_indep.hasLaw_infinitePi hW hW_ae
  let ψ : (ℕ → ℝ) → ℝ × ℝ × (ℕ → ℝ) := fun w ↦ (w 0, w 1, fun j ↦ w (j + 2))
  have hψ : Measurable ψ := by dsimp only [ψ]; fun_prop
  have htuple_law : HasLaw (fun ω ↦ (X₀ ω, X₁ ω, fun j ↦ E j ω))
      ((Measure.infinitePi μW).map ψ) Q :=
    (hasLaw_map hψ.aemeasurable).comp hW_law
  have hpair : HasLaw (fun ω ↦ (N ω, (X₀ ω, X₁ ω, fun j ↦ E j ω)))
      (ρ.prod ((Measure.infinitePi μW).map ψ)) Q :=
    hN_indep.hasLaw_prod hN htuple_law
  let F : ℕ × (ℝ × ℝ × (ℕ → ℝ)) → ℝ := fun z ↦
    halfArsech (z.2.1 ^ 2 / (z.2.1 ^ 2 + z.2.2.1 ^ 2 + 2 * ∑ j ∈ Finset.range z.1, z.2.2.2 j))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun k ↦ by dsimp only [F]; fun_prop
  have hRHS_raw : HasLaw (fun ω ↦ F (N ω, (X₀ ω, X₁ ω, fun j ↦ E j ω)))
      ((ρ.prod ((Measure.infinitePi μW).map ψ)).map F) Q :=
    (hasLaw_map hF.aemeasurable).comp hpair
  have hmap_eq : (ρ.prod ((Measure.infinitePi μW).map ψ)).map F =
      hyperbolicSecantMeasure.map (fun t ↦ |t + δ|) := by
    rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.of_discrete.aemeasurable
        hF.aemeasurable,
      map_abs_add_hyperbolicSecantMeasure_eq_bind δ]
    congr 1
    funext k
    rw [Measure.map_map hF measurable_prodMk_left,
      Measure.map_map (hF.comp measurable_prodMk_left) hψ]
    exact map_halfArsech_exp_ratio k
  rw [hmap_eq] at hRHS_raw
  have hLHS : HasLaw (fun ω ↦ |X ω + δ|) (hyperbolicSecantMeasure.map (fun t ↦ |t + δ|)) P :=
    (hasLaw_map
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable.aemeasurable).comp hX
  exact hLHS.identDistrib hRHS_raw

/-- **Squared exponential--Gaussian representation**: under the hypotheses of
`identDistrib_abs_add_hypSec_halfArsech_exp`,
$(X + \delta)^2 =_{\mathcal{D}} \mathrm{halfArsech}\!\left(\frac{X_0^2}{X_0^2 + X_1^2 +
2 \sum_{j=0}^{N-1} E_j}\right)^2$. -/
theorem identDistrib_sq_add_hypSec_sq_halfArsech
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'}
    {X : Ω → ℝ} {X₀ X₁ : Ω' → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ} (δ : ℝ)
    (hX : HasLaw X hyperbolicSecantMeasure P)
    (hX₀ : HasLaw X₀ (gaussianReal 0 1) Q)
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) Q)
    (hN : HasLaw N (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)) Q)
    (hE : ∀ j, HasLaw (E j) (expMeasure 1) Q)
    (h_indep : iIndepFun (fun n : ℕ ↦
      (match n with | 0 => X₀ | 1 => X₁ | j + 2 => E j : Ω' → ℝ)) Q)
    (hN_indep : IndepFun N (fun ω ↦ (X₀ ω, X₁ ω, fun j ↦ E j ω)) Q) :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω ↦ (halfArsech (X₀ ω ^ 2 /
        (X₀ ω ^ 2 + X₁ ω ^ 2 + 2 * ∑ j ∈ Finset.range (N ω), E j ω))) ^ 2) P Q := by
  have hsq := (identDistrib_abs_add_hypSec_halfArsech_exp δ hX hX₀ hX₁ hN hE h_indep hN_indep).comp
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
  simpa only [Function.comp_def, sq_abs] using hsq

/-! ### 5. Squared noncentral hyperbolic secant density and Remark 3(b) -/

/-- Squared component density $\tilde g_k(x) = g_k(\sqrt{x}) / (2 \sqrt{x})$ for $x > 0$
(and $0$ for $x \le 0$). -/
def hypSecSqCompDensityReal (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then hypSecCompDensityReal k (Real.sqrt x) / (2 * Real.sqrt x) else 0

/-- Definitional unfolding of `hypSecSqCompDensityReal`. -/
theorem hypSecSqCompDensityReal_def (k : ℕ) (x : ℝ) :
    hypSecSqCompDensityReal k x =
      if 0 < x then hypSecCompDensityReal k (Real.sqrt x) / (2 * Real.sqrt x) else 0 := by
  rw [hypSecSqCompDensityReal]

/-- `hypSecSqCompDensityReal k x` vanishes for $x \le 0$. -/
@[simp, grind =]
theorem hypSecSqCompDensityReal_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    hypSecSqCompDensityReal k x = 0 := by
  rw [hypSecSqCompDensityReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Explicit formula for `hypSecSqCompDensityReal k x` when $x > 0$. -/
@[simp, grind =]
theorem hypSecSqCompDensityReal_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    hypSecSqCompDensityReal k x = hypSecCompDensityReal k (Real.sqrt x) / (2 * Real.sqrt x) := by
  rw [hypSecSqCompDensityReal_def, ite_eq_left hx]

/-- Nonnegativity of `hypSecSqCompDensityReal k x` everywhere on $\mathbb{R}$. -/
theorem hypSecSqCompDensityReal_nonneg (k : ℕ) (x : ℝ) : 0 ≤ hypSecSqCompDensityReal k x := by
  rw [hypSecSqCompDensityReal_def]
  split_ifs
  · exact div_nonneg (hypSecCompDensityReal_nonneg k _) (by positivity)
  · exact le_rfl

/-- Borel measurability of `hypSecSqCompDensityReal k`. -/
@[fun_prop]
theorem measurable_hypSecSqCompDensityReal (k : ℕ) : Measurable (hypSecSqCompDensityReal k) := by
  unfold hypSecSqCompDensityReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_hypSecCompDensityReal k).comp Real.continuous_sqrt.measurable).div
    (Real.continuous_sqrt.measurable.const_mul 2)

/-- Density $\tilde f_\delta(x) = f_\delta(\sqrt{x}) / (2 \sqrt{x})$ of $(X + \delta)^2$ for
$x > 0$ (and $0$ for $x \le 0$). -/
def hypSecSqFoldedDensityReal (δ x : ℝ) : ℝ :=
  if 0 < x then hypSecFoldedDensityReal δ (Real.sqrt x) / (2 * Real.sqrt x) else 0

/-- Definitional unfolding of `hypSecSqFoldedDensityReal`. -/
theorem hypSecSqFoldedDensityReal_def (δ x : ℝ) :
    hypSecSqFoldedDensityReal δ x =
      if 0 < x then hypSecFoldedDensityReal δ (Real.sqrt x) / (2 * Real.sqrt x) else 0 := by
  rw [hypSecSqFoldedDensityReal]

/-- `hypSecSqFoldedDensityReal δ x` vanishes for $x \le 0$. -/
@[simp, grind =]
theorem hypSecSqFoldedDensityReal_of_nonpos (δ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    hypSecSqFoldedDensityReal δ x = 0 := by
  rw [hypSecSqFoldedDensityReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Explicit formula for `hypSecSqFoldedDensityReal δ x` when $x > 0$. -/
@[simp, grind =]
theorem hypSecSqFoldedDensityReal_of_pos (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    hypSecSqFoldedDensityReal δ x =
      hypSecFoldedDensityReal δ (Real.sqrt x) / (2 * Real.sqrt x) := by
  rw [hypSecSqFoldedDensityReal_def, ite_eq_left hx]

/-- Nonnegativity of `hypSecSqFoldedDensityReal δ x` everywhere on $\mathbb{R}$. -/
theorem hypSecSqFoldedDensityReal_nonneg (δ x : ℝ) : 0 ≤ hypSecSqFoldedDensityReal δ x := by
  rw [hypSecSqFoldedDensityReal_def]
  split_ifs
  · exact div_nonneg (hypSecFoldedDensityReal_nonneg δ _) (by positivity)
  · exact le_rfl

/-- Borel measurability of `hypSecSqFoldedDensityReal δ`. -/
@[fun_prop]
theorem measurable_hypSecSqFoldedDensityReal (δ : ℝ) :
    Measurable (hypSecSqFoldedDensityReal δ) := by
  unfold hypSecSqFoldedDensityReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_hypSecFoldedDensityReal δ).comp Real.continuous_sqrt.measurable).div
    (Real.continuous_sqrt.measurable.const_mul 2)

private lemma map_sq_withDensity_Ioi_of_nonpos {f : ℝ → ℝ} (hf_nonpos : ∀ t ≤ 0, f t = 0) :
    (volume.withDensity (fun t ↦ ENNReal.ofReal (f t))).map (fun t : ℝ ↦ t ^ 2) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (if 0 < x then f (Real.sqrt x) / (2 * Real.sqrt x) else 0)) := by
  have hpush := map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    (f := f) (g := fun t : ℝ ↦ t ^ 2) (h := Real.sqrt) (h' := fun x ↦ 1 / (2 * Real.sqrt x))
    (by fun_prop)
    (fun t ht ↦ ⟨pow_pos ht 2, Real.sqrt_sq ht.le⟩)
    (fun x hx ↦ ⟨Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩)
    (fun x hx ↦ Real.hasDerivAt_sqrt hx.ne')
    (fun x hx ↦ by positivity)
    (fun t ht ↦ hf_nonpos t ht.le)
  rw [hpush]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp [hx, div_eq_mul_inv]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The law of $(X + \delta)^2$ for $X \sim \mathrm{Sech}$ is presented by the Lebesgue density
`hypSecSqFoldedDensityReal δ`. -/
theorem map_sq_add_hyperbolicSecantMeasure_eq_withDensity (δ : ℝ) :
    hyperbolicSecantMeasure.map (fun t ↦ (t + δ) ^ 2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecSqFoldedDensityReal δ x)) := by
  have hcomp : (fun t : ℝ ↦ (t + δ) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ (fun t : ℝ ↦ |t + δ|) := by
    funext t
    exact (sq_abs (t + δ)).symm
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2)
      (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|),
    map_abs_add_hyperbolicSecantMeasure_eq_withDensity δ,
    map_sq_withDensity_Ioi_of_nonpos (fun t ht ↦ hypSecFoldedDensityReal_of_nonpos δ ht)]
  rfl

/-- For $X \sim \mathrm{Sech}$ and any $\delta \in \mathbb{R}$, $(X + \delta)^2$ admits a Lebesgue
probability density function. -/
theorem hasPDF_sq_add_hyperbolicSecant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X hyperbolicSecantMeasure P) (δ : ℝ) :
    HasPDF (fun ω ↦ (X ω + δ) ^ 2) P volume := by
  have hlaw : HasLaw (fun ω ↦ (X ω + δ) ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecSqFoldedDensityReal δ x))) P := by
    rw [← map_sq_add_hyperbolicSecantMeasure_eq_withDensity δ]
    exact (hasLaw_map ((measurable_id.add_const δ).pow_const 2).aemeasurable).comp hX
  exact hasPDF_of_hasLaw_withDensity
    (measurable_hypSecSqFoldedDensityReal δ).ennreal_ofReal.aemeasurable hlaw

/-- The Radon--Nikodym density of $(X + \delta)^2$ agrees almost everywhere with
`ENNReal.ofReal (hypSecSqFoldedDensityReal δ x)`. -/
theorem pdf_sq_add_hyperbolicSecant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X hyperbolicSecantMeasure P) (δ : ℝ) :
    pdf (fun ω ↦ (X ω + δ) ^ 2) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (hypSecSqFoldedDensityReal δ x) := by
  have hlaw : HasLaw (fun ω ↦ (X ω + δ) ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecSqFoldedDensityReal δ x))) P := by
    rw [← map_sq_add_hyperbolicSecantMeasure_eq_withDensity δ]
    exact (hasLaw_map ((measurable_id.add_const δ).pow_const 2).aemeasurable).comp hX
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_hypSecSqFoldedDensityReal δ).ennreal_ofReal.aemeasurable hlaw

/-- **Pointwise squared hyperbolic secant mixture expansion**: for every $\delta \in \mathbb{R}$ and
$x > 0$,
$\sum_{k=0}^\infty w_{\theta(\delta)}(k) \tilde g_k(x) = \tilde f_\delta(x)$. -/
theorem hasSum_hypSecWeight_mul_sqCompDensity {δ x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ hypSecWeight (hypSecTheta δ) k * hypSecSqCompDensityReal k x)
      (hypSecSqFoldedDensityReal δ x) := by
  have hs := (hasSum_hypSecWeight_mul_compDensity (δ := δ) (Real.sqrt_pos.mpr hx)).div_const
    (2 * Real.sqrt x)
  rw [← hypSecSqFoldedDensityReal_of_pos δ hx] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [hypSecSqCompDensityReal_of_pos k hx]
  ring

/-- Pushing `(betaMeasure (1 / 2) (k + 1 / 2))` forward along `z ↦ (halfArsech z) ^ 2` gives
the Lebesgue density `hypSecSqCompDensityReal k`. -/
theorem map_sq_halfArsech_betaMeasure (k : ℕ) :
    (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map (fun z ↦ (halfArsech z) ^ 2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecSqCompDensityReal k x)) := by
  rw [show (fun z : ℝ ↦ (halfArsech z) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ halfArsech by rfl,
    ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2) measurable_halfArsech,
    map_halfArsech_betaMeasure k]
  have hcomp : volume.withDensity (fun t ↦ ENNReal.ofReal (halfArsechBetaPDFReal k t)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (hypSecCompDensityReal k t)) := by
    congr 1
    funext t
    rw [hypSecCompDensityReal_eq_halfArsechBetaPDFReal]
  rw [hcomp, map_sq_withDensity_Ioi_of_nonpos (fun t ht ↦ hypSecCompDensityReal_of_nonpos k ht)]
  rfl

/-- Each squared component density $\tilde g_k$ integrates to $1$ on $(0, \infty)$. -/
@[simp, grind =]
theorem integral_hypSecSqCompDensityReal (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), hypSecSqCompDensityReal k x = 1 := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (hypSecSqCompDensityReal k x))
  have hprob : IsProbabilityMeasure μ := by
    rw [show μ = (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map (fun z ↦ (halfArsech z) ^ 2) from
      (map_sq_halfArsech_betaMeasure k).symm]
    let _ : IsProbabilityMeasure (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)) :=
      isProbabilityMeasureBeta (by norm_num) (by positivity)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmass : μ.real Set.univ = ∫ x in Set.univ, hypSecSqCompDensityReal k x :=
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (hypSecSqCompDensityReal_nonneg k)) MeasurableSet.univ
      (measurable_hypSecSqCompDensityReal k).aemeasurable
  rw [probReal_univ, Measure.restrict_univ] at hmass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ hypSecSqCompDensityReal_of_nonpos k (not_lt.mp hx))]
  exact hmass.symm

/-- **Measure-level squared hyperbolic secant mixture representation**: for every
$\delta \in \mathbb{R}$, the law of $(X + \delta)^2$ is the
$\mathrm{NegBin}(1 / 2, \theta(\delta))$ mixture of
$\mathrm{halfArsech}(\mathrm{Beta}(1 / 2, k + 1 / 2))^2$. -/
theorem map_sq_add_hyperbolicSecantMeasure_eq_bind (δ : ℝ) :
    hyperbolicSecantMeasure.map (fun t ↦ (t + δ) ^ 2) =
      (negativeBinomialMeasure (1 / 2) (hypSecTheta δ)).bind
        (fun k ↦ (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map (fun z ↦ (halfArsech z) ^ 2)) := by
  have hcomp : (fun t : ℝ ↦ (t + δ) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ (fun t : ℝ ↦ |t + δ|) := by
    funext t
    exact (sq_abs (t + δ)).symm
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2)
      (by fun_prop : Measurable fun t : ℝ ↦ |t + δ|),
    map_abs_add_hyperbolicSecantMeasure_eq_bind δ,
    Measure.map_bind (Measurable.of_discrete.aemeasurable) (by fun_prop)]
  congr 1
  funext k
  rw [Measure.map_map (by fun_prop) measurable_halfArsech]
  rfl

/-- **Counterexample to the subscript typo in Remark 3(b)**: at $\delta = 3 \neq 0$ and $x = 9 > 0$,
evaluating the folded squared density at $\theta = \theta(3)$ instead of $\delta = 3$ produces
`hypSecSqFoldedDensityReal (hypSecTheta 3) 9 < ∑' k, hypSecWeight (hypSecTheta 3) k *
hypSecSqCompDensityReal k 9`. -/
theorem not_hypSecSqFoldedDensityReal_theta_eq_tsum :
    ∃ δ x : ℝ, δ ≠ 0 ∧ 0 < x ∧
      hypSecSqFoldedDensityReal (hypSecTheta δ) x ≠
        ∑' k : ℕ, hypSecWeight (hypSecTheta δ) k * hypSecSqCompDensityReal k x := by
  refine ⟨3, 9, by norm_num, by norm_num, ?_⟩
  rw [(hasSum_hypSecWeight_mul_sqCompDensity (δ := 3) (by norm_num : (0 : ℝ) < 9)).tsum_eq]
  rw [hypSecSqFoldedDensityReal_of_pos _ (by norm_num : (0 : ℝ) < 9),
    hypSecSqFoldedDensityReal_of_pos 3 (by norm_num : (0 : ℝ) < 9)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt9, hypSecFoldedDensityReal_of_pos _ (by norm_num : (0 : ℝ) < 3),
    hypSecFoldedDensityReal_of_pos 3 (by norm_num : (0 : ℝ) < 3)]
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp3 : 8 < Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [sq_nonneg (Real.exp 1)]
  have htheta_lt : hypSecTheta 3 < 1 := by
    rw [hypSecTheta_def]
    have hden : 64 < (Real.exp (-3) + Real.exp 3) ^ 2 := by
      have hpos : 0 < Real.exp (-3) := Real.exp_pos (-3)
      nlinarith
    rw [div_lt_one (by positivity)]
    linarith
  have htheta_pos : 0 < hypSecTheta 3 := hypSecTheta_pos 3
  have hexp2 : 4 < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hcosh_gt_two : ∀ t : ℝ, 2 ≤ t → 2 < Real.cosh t := fun t ht ↦ by
    rw [Real.cosh_eq]
    have hexp_t : 4 < Real.exp t := hexp2.trans_le (Real.exp_le_exp.mpr ht)
    linarith [Real.exp_pos (-t)]
  have hcosh_sub : 2 < Real.cosh (3 - hypSecTheta 3) := hcosh_gt_two _ (by linarith)
  have hcosh_add : 2 < Real.cosh (3 + hypSecTheta 3) := hcosh_gt_two _ (by linarith)
  have hpdf_sub : hyperbolicSecantPDFReal (3 - hypSecTheta 3) < 1 / (2 * Real.pi) := by
    rw [hyperbolicSecantPDFReal_def, one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [Real.pi_pos])
  have hpdf_add : hyperbolicSecantPDFReal (3 + hypSecTheta 3) < 1 / (2 * Real.pi) := by
    rw [hyperbolicSecantPDFReal_def, one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [Real.pi_pos])
  have hLHS_lt : hyperbolicSecantPDFReal (3 - hypSecTheta 3) +
      hyperbolicSecantPDFReal (3 + hypSecTheta 3) < 1 / Real.pi := by
    have h2pi : 1 / (2 * Real.pi) + 1 / (2 * Real.pi) = 1 / Real.pi := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith
  have hRHS_gt :
      1 / Real.pi < hyperbolicSecantPDFReal (3 - 3) + hyperbolicSecantPDFReal (3 + 3) := by
    rw [sub_self, hyperbolicSecantPDFReal_zero, one_div]
    exact lt_add_of_pos_right _ (hyperbolicSecantPDFReal_pos (3 + 3))
  have hlt : (hyperbolicSecantPDFReal (3 - hypSecTheta 3) +
      hyperbolicSecantPDFReal (3 + hypSecTheta 3)) / (2 * 3) <
      (hyperbolicSecantPDFReal (3 - 3) + hyperbolicSecantPDFReal (3 + 3)) / (2 * 3) := by
    exact div_lt_div_of_pos_right (hLHS_lt.trans hRHS_gt) (by norm_num)
  exact hlt.ne

end Papers.arxiv_2206_10236
