module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v1, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2206_09901.EdgeConcentration

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.SoninBounds
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.WeightedL2Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-Regime Nesterov Rate Function and Core Jacobi Integral Estimates

Defines `Optimization.nesterovAverageRate`, proves its branch characterizations and Beta-Jacobi
integral reduction `Optimization.integral_betaSpectralDist_nesterovPoly_sq_mul_pow_eq`, and
establishes the sharp upper and lower asymptotic bounds for the core `(1, 1)` Jacobi integral used
by `Papers.«arxiv-2206.09901».NesterovRates`. All declarations live inside
`Papers.«arxiv-2206.09901»`.

## Main declarations

* `Optimization.nesterovAverageRate`, `Optimization.nesterovAverageRate_def`,
  `Optimization.nesterovAverageRate_of_lt`, `Optimization.nesterovAverageRate_of_eq`,
  `Optimization.nesterovAverageRate_of_gt`, `Optimization.nesterovAverageRate_pos`,
  `Optimization.nesterovAverageRate_one_of_lt`, `Optimization.nesterovAverageRate_one_of_eq`,
  `Optimization.nesterovAverageRate_one_of_gt`, `Optimization.nesterovAverageRate_two_of_gt`,
  `Optimization.nesterovAverageRate_succ_sandwich`.
* `Optimization.integral_betaSpectralDist_nesterovPoly_sq_mul_pow_eq`,
  `Optimization.nesCoreIntegrand`, `Optimization.nesSqIntegrand`,
  `Optimization.nesCoreIntegrand_gt_theta_bounds`,
  `Optimization.exists_betaSpectralDist_nesterovPoly_sandwich`.

## Source correspondence

* `main.tex` (Section 4, lines 577–598; Appendix C, lines
  974–1038): Theorem 4.4 (`\label{the: neste rates}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2206_09901

namespace Optimization

/-! ### 1. Three-Regime Nesterov Rate Function -/

/-- Three-regime average-case convergence rate of Nesterov's accelerated method under lower-edge
spectral exponent `ξ` and polynomial moment order `l`:
- `t ^ (-2 * (ξ + l + 1))` when `ξ + l < 1 / 2`,
- `t ^ (-3) * log t` when `ξ + l = 1 / 2`,
- `t ^ (-(ξ + l + 5 / 2))` when `1 / 2 < ξ + l`. -/
def nesterovAverageRate (ξ : ℝ) (l t : ℕ) : ℝ :=
  if ξ + (l : ℝ) < 1 / 2 then (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))
  else if ξ + (l : ℝ) = 1 / 2 then (t : ℝ) ^ (-3 : ℝ) * Real.log t
  else (t : ℝ) ^ (-(ξ + (l : ℝ) + 5 / 2))

theorem nesterovAverageRate_def (ξ : ℝ) (l t : ℕ) :
    nesterovAverageRate ξ l t =
      if ξ + (l : ℝ) < 1 / 2 then (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1))
      else if ξ + (l : ℝ) = 1 / 2 then (t : ℝ) ^ (-3 : ℝ) * Real.log t
      else (t : ℝ) ^ (-(ξ + (l : ℝ) + 5 / 2)) := by rfl

/-- High-concentration regime (`ξ + l < 1 / 2`) of `nesterovAverageRate`. -/
theorem nesterovAverageRate_of_lt {ξ : ℝ} {l : ℕ} (h : ξ + (l : ℝ) < 1 / 2) (t : ℕ) :
    nesterovAverageRate ξ l t = (t : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) := by
  rw [nesterovAverageRate_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Critical logarithmic regime (`ξ + l = 1 / 2`) of `nesterovAverageRate`. -/
theorem nesterovAverageRate_of_eq {ξ : ℝ} {l : ℕ} (h : ξ + (l : ℝ) = 1 / 2) (t : ℕ) :
    nesterovAverageRate ξ l t = (t : ℝ) ^ (-3 : ℝ) * Real.log t := by
  rw [nesterovAverageRate_def, ite_eq_right_iff.mpr fun hlt ↦ by linarith,
    ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Low-concentration regime (`1 / 2 < ξ + l`) of `nesterovAverageRate`. -/
theorem nesterovAverageRate_of_gt {ξ : ℝ} {l : ℕ} (h : 1 / 2 < ξ + (l : ℝ)) (t : ℕ) :
    nesterovAverageRate ξ l t = (t : ℝ) ^ (-(ξ + (l : ℝ) + 5 / 2)) := by
  rw [nesterovAverageRate_def, ite_eq_right_iff.mpr fun hlt ↦ by linarith,
    ite_eq_right_iff.mpr fun heq ↦ by linarith]

/-- Strict positivity of `nesterovAverageRate ξ l t` for `2 ≤ t`. -/
theorem nesterovAverageRate_pos (ξ : ℝ) (l : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    0 < nesterovAverageRate ξ l t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  rw [nesterovAverageRate_def]
  split_ifs <;> [exact Real.rpow_pos_of_pos ht_pos _;
    exact mul_pos (Real.rpow_pos_of_pos ht_pos _)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t)));
    exact Real.rpow_pos_of_pos ht_pos _]

/-- Objective-gap (`l = 1`) specialization of `nesterovAverageRate` when `ξ < -1 / 2`. -/
theorem nesterovAverageRate_one_of_lt {ξ : ℝ} (h : ξ < -1 / 2) (t : ℕ) :
    nesterovAverageRate ξ 1 t = (t : ℝ) ^ (-2 * (ξ + 2)) := by
  rw [nesterovAverageRate_of_lt (by push_cast; linarith)]; congr 1; push_cast; ring

/-- Objective-gap (`l = 1`) specialization of `nesterovAverageRate` at `ξ = -1 / 2`. -/
theorem nesterovAverageRate_one_of_eq {ξ : ℝ} (h : ξ = -1 / 2) (t : ℕ) :
    nesterovAverageRate ξ 1 t = (t : ℝ) ^ (-3 : ℝ) * Real.log t :=
  nesterovAverageRate_of_eq (by push_cast; linarith) t

/-- Objective-gap (`l = 1`) specialization of `nesterovAverageRate` when `-1 / 2 < ξ`. -/
theorem nesterovAverageRate_one_of_gt {ξ : ℝ} (h : -1 / 2 < ξ) (t : ℕ) :
    nesterovAverageRate ξ 1 t = (t : ℝ) ^ (-(ξ + 7 / 2)) := by
  rw [nesterovAverageRate_of_gt (by push_cast; linarith)]; congr 1; push_cast; ring

/-- Squared-gradient (`l = 2`) specialization of `nesterovAverageRate` for `-1 < ξ`. -/
theorem nesterovAverageRate_two_of_gt {ξ : ℝ} (hξ : -1 < ξ) (t : ℕ) :
    nesterovAverageRate ξ 2 t = (t : ℝ) ^ (-(ξ + 9 / 2)) := by
  rw [nesterovAverageRate_of_gt (by push_cast; linarith)]; congr 1; push_cast; ring

/-- Two-sided index-shift comparison between `nesterovAverageRate ξ l n` and
`nesterovAverageRate ξ l (n + 1)` for `n ≥ 2` and `-1 < ξ`. -/
theorem nesterovAverageRate_succ_sandwich {ξ : ℝ} (hξ : -1 < ξ) (l : ℕ) {n : ℕ}
    (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * nesterovAverageRate ξ l (n + 1) ≤ nesterovAverageRate ξ l n ∧
      nesterovAverageRate ξ l n ≤
        (2 : ℝ) ^ (max (2 * (ξ + (l : ℝ) + 1)) (max 3 (ξ + (l : ℝ) + 5 / 2))) *
          nesterovAverageRate ξ l (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have ht_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_le_t : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht_le_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
  have hpow : ∀ s ≤ (0 : ℝ), (((n + 1 : ℕ) : ℝ)) ^ s ≤ (n : ℝ) ^ s ∧
      (n : ℝ) ^ s ≤ (2 : ℝ) ^ (-s) * (((n + 1 : ℕ) : ℝ)) ^ s := fun s hs ↦
    ⟨Real.rpow_le_rpow_of_nonpos hn_pos hn_le_t hs,
      (by rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul] :
        (n : ℝ) ^ s = (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (n : ℝ) ^ s)).trans_le
        (mul_le_mul_of_nonneg_left ((Real.mul_rpow zero_le_two hn_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos ht_pos ht_le_2n hs)) (Real.rpow_nonneg zero_le_two _))⟩
  let M : ℝ := max (2 * (ξ + (l : ℝ) + 1)) (max 3 (ξ + (l : ℝ) + 5 / 2))
  have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases lt_trichotomy (ξ + (l : ℝ)) (1 / 2) with hlt | heq | hgt
  · rw [nesterovAverageRate_of_lt hlt, nesterovAverageRate_of_lt hlt]
    obtain ⟨hlo, hhi⟩ := hpow (-2 * (ξ + (l : ℝ) + 1)) (by linarith)
    exact ⟨by linarith [Real.rpow_pos_of_pos ht_pos (-2 * (ξ + (l : ℝ) + 1))],
      hhi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        ((by ring : -(-2 * (ξ + (l : ℝ) + 1)) = 2 * (ξ + (l : ℝ) + 1)).trans_le
          (le_max_left _ _))) (Real.rpow_nonneg ht_pos.le _))⟩
  · rw [nesterovAverageRate_of_eq heq, nesterovAverageRate_of_eq heq]
    obtain ⟨hlo, hhi⟩ := hpow (-3) (by norm_num)
    have hlog_hi : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      (Real.log_le_log ht_pos (by push_cast; nlinarith : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
        (by rw [Real.log_pow]; push_cast; rfl)
    have h2_le : (2 : ℝ) ^ (-(-3 : ℝ)) ≤
        (2 : ℝ) ^ max (2 * (ξ + (l : ℝ) + 1)) (max 3 (ξ + (l : ℝ) + 5 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        ((by norm_num : -(-3 : ℝ) = 3).trans_le ((le_max_left _ _).trans (le_max_right _ _)))
    exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul hlo hlog_hi
        (Real.log_nonneg (hn_gt1.le.trans hn_le_t)) (Real.rpow_nonneg hn_pos.le _))
        (by positivity)).trans_eq (by ring),
      (mul_le_mul (hhi.trans (mul_le_mul_of_nonneg_right h2_le
        (Real.rpow_nonneg ht_pos.le _)))
        (Real.log_le_log hn_pos hn_le_t) (Real.log_pos hn_gt1).le (by positivity)).trans_eq
        (mul_assoc _ _ _)⟩
  · rw [nesterovAverageRate_of_gt hgt, nesterovAverageRate_of_gt hgt]
    obtain ⟨hlo, hhi⟩ := hpow (-(ξ + (l : ℝ) + 5 / 2)) (by linarith)
    exact ⟨by linarith [Real.rpow_pos_of_pos ht_pos (-(ξ + (l : ℝ) + 5 / 2))],
      hhi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        ((neg_neg _).trans_le ((le_max_right _ _).trans (le_max_right _ _))))
        (Real.rpow_nonneg ht_pos.le _))⟩

/-! ### 2. Exact Beta-Jacobi Integral Reduction -/

/-- Exact change-of-variables reduction of the Nesterov polynomial moment under
`betaSpectralDist L τ ξ` (`0 < L`, `-1 < τ`, `-1 < ξ`, `1 ≤ t`) via `x = L * (1 - r ^ 2)` and
`Polynomial.nesterovPoly_eval_one_sub_sq`. -/
theorem integral_betaSpectralDist_nesterovPoly_sq_mul_pow_eq {L τ ξ : ℝ} (hL : 0 < L)
    (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
      2 * L ^ l / (_root_.ProbabilityTheory.beta (ξ + 1) (τ + 1) * (t : ℝ) ^ 2) *
        ∫ r in (0 : ℝ)..1,
          r ^ (2 * (t : ℝ) + 3 + 2 * τ) * (1 - r ^ 2) ^ (ξ + (l : ℝ)) *
            ((Polynomial.jacobiPoly ℝ 1 1 (t - 1)).eval r) ^ 2 := by
  rw [ProbabilityTheory.integral_betaSpectralDist_eq hL hτ hξ]; simp only [smul_eq_mul]
  let φ : ℝ → ℝ := fun r ↦ L * (1 - r ^ 2)
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo 0 L := by
    ext x; simp only [mem_image, mem_Ioo, φ]
    refine ⟨fun ⟨r, ⟨hr0, hr1⟩, hrx⟩ ↦ hrx ▸ ⟨mul_pos hL (by nlinarith),
      by nlinarith [sq_pos_of_pos hr0]⟩, fun ⟨hx0, hxL⟩ ↦ ?_⟩
    have h1x_pos : 0 < 1 - x / L := sub_pos.mpr ((div_lt_one hL).mpr hxL)
    refine ⟨Real.sqrt (1 - x / L), ⟨Real.sqrt_pos.mpr h1x_pos,
      (Real.sqrt_lt_sqrt h1x_pos.le (sub_lt_self 1 (div_pos hx0 hL))).trans_eq Real.sqrt_one⟩, ?_⟩
    rw [Real.sq_sqrt h1x_pos.le]; field_simp [hL.ne']; ring
  have hφ_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-2 * L * r) (Ioo 0 1) r := fun r _ ↦
    (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).const_mul
      L).hasDerivWithinAt.congr_deriv (by ring)
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ heq ↦
    (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp (by linarith [mul_left_cancel₀ hL.ne' heq])
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, |-2 * L * r| • ((φ r ^ ξ * (L - φ r) ^ τ) *
        (((Polynomial.nesterovPoly L t).eval (φ r)) ^ 2 * φ r ^ l)) =
      (2 * L ^ (ξ + τ + 1) * L ^ l / (t : ℝ) ^ 2) * ∫ r in (0 : ℝ)..1,
        r ^ (2 * (t : ℝ) + 3 + 2 * τ) * (1 - r ^ 2) ^ (ξ + (l : ℝ)) *
          ((Polynomial.jacobiPoly ℝ 1 1 (t - 1)).eval r) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hr_pos : 0 < r := hr.1
    have habs : |-2 * L * r| = 2 * L * r := by
      rw [show -2 * L * r = -(2 * L * r) by ring, abs_neg, abs_of_pos (by positivity)]
    have hLφτ : (L - φ r) ^ τ = L ^ τ * r ^ (2 * τ) := by
      rw [show L - φ r = L * r ^ 2 by dsimp [φ]; ring, Real.mul_rpow hL.le (sq_nonneg r),
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]; push_cast; rfl
    have hnes : ((Polynomial.nesterovPoly L t).eval (φ r)) ^ 2 =
        (r ^ (2 * (t : ℝ) + 2) / (t : ℝ) ^ 2) *
          ((Polynomial.jacobiPoly ℝ 1 1 (t - 1)).eval r) ^ 2 := by
      rw [Polynomial.nesterovPoly_eval_one_sub_sq hL.ne' ht r, mul_pow, div_pow, ← pow_mul,
        ← Real.rpow_natCast r ((t + 1) * 2)]; congr 3; push_cast; ring
    have hLcomb : L * L ^ ξ * L ^ τ = L ^ (ξ + τ + 1) := by
      rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]; ring
    have hrcomb : r * r ^ (2 * τ) * r ^ (2 * (t : ℝ) + 2) = r ^ (2 * (t : ℝ) + 3 + 2 * τ) := by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr.1, ← Real.rpow_add hr.1]; congr 1; ring
    rw [smul_eq_mul, habs, Real.mul_rpow hL.le h1r2_pos.le, hLφτ, hnes,
      show φ r ^ l = L ^ l * (1 - r ^ 2) ^ (l : ℝ) by dsimp [φ]; rw [mul_pow, Real.rpow_natCast]]
    exact (by field_simp [ht_pos.ne'] :
      2 * L * r * ((L ^ ξ * (1 - r ^ 2) ^ ξ * (L ^ τ * r ^ (2 * τ))) *
        (r ^ (2 * (t : ℝ) + 2) / (t : ℝ) ^ 2 *
          ((Polynomial.jacobiPoly ℝ 1 1 (t - 1)).eval r) ^ 2 *
          (L ^ l * (1 - r ^ 2) ^ (l : ℝ)))) =
      (2 * (L * L ^ ξ * L ^ τ) * L ^ l / (t : ℝ) ^ 2) *
        ((r * r ^ (2 * τ) * r ^ (2 * (t : ℝ) + 2)) * ((1 - r ^ 2) ^ ξ * (1 - r ^ 2) ^ (l : ℝ)) *
          ((Polynomial.jacobiPoly ℝ 1 1 (t - 1)).eval r) ^ 2)).trans
      (by rw [hLcomb, hrcomb, ← Real.rpow_add h1r2_pos])
  rw [hcongr]
  have hB_pos := _root_.ProbabilityTheory.beta_pos (by linarith : 0 < ξ + 1)
    (by linarith : 0 < τ + 1)
  field_simp [(Real.rpow_pos_of_pos hL (ξ + τ + 1)).ne', hB_pos.ne', ht_pos.ne']

/-! ### 3. Sharp Upper Bound in All Three Regimes -/

/-- Core `(1, 1)` Jacobi integrand `r ^ q * (1 - r) ^ p * (jacobiPoly ℝ 1 1 n).eval r ^ 2`. -/
@[expose] def nesCoreIntegrand (q p : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ q * (1 - r) ^ p * ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2

theorem nesCoreIntegrand_def (q p : ℝ) (n : ℕ) (r : ℝ) :
    nesCoreIntegrand q p n r =
      r ^ q * (1 - r) ^ p * ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2 := rfl

/-- Squared-factor `(1, 1)` Jacobi integrand
`r ^ q * (1 - r ^ 2) ^ p * (jacobiPoly ℝ 1 1 n).eval r ^ 2`. -/
@[expose] def nesSqIntegrand (q p : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ q * (1 - r ^ 2) ^ p * ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2

theorem nesSqIntegrand_def (q p : ℝ) (n : ℕ) (r : ℝ) :
    nesSqIntegrand q p n r =
      r ^ q * (1 - r ^ 2) ^ p * ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2 := rfl

/-- Pointwise nonnegativity of `nesCoreIntegrand q p n r` on `[0, 1]`. -/
theorem nesCoreIntegrand_nonneg {q p : ℝ} (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ nesCoreIntegrand q p n r := by
  rw [nesCoreIntegrand_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg (sub_nonneg.mpr hr1) _))
    (sq_nonneg _)

private lemma nesSqIntegrand_eq_mul {q p : ℝ} (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    nesSqIntegrand q p n r = (1 + r) ^ p * nesCoreIntegrand q p n r := by
  rw [nesCoreIntegrand_def, nesSqIntegrand_def]
  rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow (by linarith) (by linarith)]; ring

/-- Interval integrability of `nesCoreIntegrand q p n` on any subinterval `[a, b] ⊆ [0, 1]` for
`0 < q` and `-1 < p`. -/
theorem intervalIntegrable_nesCoreIntegrand {q p : ℝ} (hq : 0 < q) (hp : -1 < p) (n : ℕ)
    (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (nesCoreIntegrand q p n) volume a b := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1
  refine ((TauCeti.intervalIntegrable_sub_rpow hp 0 1).mono_set hsub |>.mul_continuousOn
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le).mul
      ((Polynomial.jacobiPoly ℝ 1 1 n).continuous.pow 2).continuousOn)).congr_ae
    (Filter.Eventually.of_forall fun r ↦ by
      change (1 - r) ^ p * (r ^ q * ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2) =
        nesCoreIntegrand q p n r
      rw [nesCoreIntegrand_def]; ring)

/-- Two-sided `(1 + r) ^ p` sandwich comparing `nesSqIntegrand` and `nesCoreIntegrand` on
`[a, b] ⊆ [0, 1]`. -/
theorem nesSqIntegrand_sandwich {q p : ℝ} (hq : 0 < q) (hp : -1 < p) (n : ℕ)
    (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    min 1 ((2 : ℝ) ^ p) * (∫ r in a..b, nesCoreIntegrand q p n r) ≤
        (∫ r in a..b, nesSqIntegrand q p n r) ∧
      (∫ r in a..b, nesSqIntegrand q p n r) ≤
        max 1 ((2 : ℝ) ^ p) * (∫ r in a..b, nesCoreIntegrand q p n r) := by
  have hcore := intervalIntegrable_nesCoreIntegrand hq hp n a b ha0 hab hb1
  have hplus : ContinuousOn (fun r : ℝ ↦ (1 + r) ^ p) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 + r)).rpow_const
      fun r hr ↦ Or.inl (by linarith [ha0, hr.1])
  have hsq : IntervalIntegrable (nesSqIntegrand q p n) volume a b :=
    (hcore.mul_continuousOn hplus).congr fun r hr ↦ by
      rw [uIoc_of_le hab] at hr
      exact (mul_comm _ _).trans (nesSqIntegrand_eq_mul n (ha0.trans hr.1.le) (hr.2.trans hb1)).symm
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_mono_on hab (hcore.const_mul _) hsq fun r hr ↦ ?_,
    intervalIntegral.integral_mono_on hab hsq (hcore.const_mul _) fun r hr ↦ ?_⟩
  · have hr0 := ha0.trans hr.1; have hr1 := hr.2.trans hb1
    have hlo : min 1 ((2 : ℝ) ^ p) ≤ (1 + r) ^ p := by
      rcases le_or_gt 0 p with hp0 | hp0
      · exact (min_le_left _ _).trans ((Real.one_rpow p).symm.trans_le
          (Real.rpow_le_rpow zero_le_one (by linarith) hp0))
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hp0.le)
    exact (mul_le_mul_of_nonneg_right hlo (nesCoreIntegrand_nonneg n hr0 hr1)).trans_eq
      (nesSqIntegrand_eq_mul n hr0 hr1).symm
  · have hr0 := ha0.trans hr.1; have hr1 := hr.2.trans hb1
    have hhi : (1 + r) ^ p ≤ max 1 ((2 : ℝ) ^ p) := by
      rcases le_or_gt 0 p with hp0 | hp0
      · exact (Real.rpow_le_rpow (by linarith) (by linarith) hp0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) hp0.le).trans
          ((Real.one_rpow p).trans_le (le_max_left _ _))
    exact (nesSqIntegrand_eq_mul n hr0 hr1).trans_le
      (mul_le_mul_of_nonneg_right hhi (nesCoreIntegrand_nonneg n hr0 hr1))

private lemma exp_neg_le_pow_div {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-y) ≤ (m : ℝ) ^ m * y ^ (-(m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : y / (m : ℝ) ≤ Real.exp (y / (m : ℝ)) := by linarith [Real.add_one_le_exp (y / (m : ℝ))]
  have h2 : (y / (m : ℝ)) ^ m ≤ Real.exp y := (pow_le_pow_left₀ (by positivity) h1 m).trans_eq <|
    (Real.exp_nat_mul (y / (m : ℝ)) m).symm.trans (by congr 1; field_simp [hm_pos.ne'])
  rw [Real.exp_neg, Real.rpow_neg hy.le, Real.rpow_natCast]
  have h3 := inv_anti₀ (pow_pos (div_pos hy hm_pos) m) h2
  rwa [div_pow, inv_div, div_eq_mul_inv] at h3

private lemma rpow_le_exp_neg_two_mul {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq : 2 * (n : ℝ) ≤ q)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r ^ q ≤ Real.exp (-(2 * (n : ℝ) * (1 - r))) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [Real.zero_rpow hq0.ne']; exact (Real.exp_pos _).le
  · have h2 : r ^ (2 * (n : ℝ)) = r ^ (2 * n) := by
      rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h3 : r ≤ Real.exp (-(1 - r)) := by linarith [Real.add_one_le_exp (-(1 - r))]
    exact (Real.rpow_le_rpow_of_exponent_ge hr_pos hr.2 hq).trans <| h2.trans_le <|
      (pow_le_pow_left₀ hr_pos.le h3 (2 * n)).trans_eq <|
        (Real.exp_nat_mul (-(1 - r)) (2 * n)).symm.trans (by congr 1; push_cast; ring)

private lemma nesterov_near_rate_le {ξ : ℝ} (l : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-2 * (ξ + (l : ℝ) + 1)) ≤
      max 1 ((Real.log 2)⁻¹) * nesterovAverageRate ξ l n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_trichotomy (ξ + (l : ℝ)) (1 / 2) with hlt | heq | hgt
  · rw [nesterovAverageRate_of_lt hlt]
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
  · rw [nesterovAverageRate_of_eq heq, show -2 * (ξ + (l : ℝ) + 1) = -3 by linarith]
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
    exact (by field_simp [hlog2.ne'] :
      (n : ℝ) ^ (-3 : ℝ) = (Real.log 2)⁻¹ * ((n : ℝ) ^ (-3 : ℝ) * Real.log 2)).trans_le
      (mul_le_mul (le_max_right _ _)
        (mul_le_mul_of_nonneg_left hlog_ge (Real.rpow_nonneg hn_pos.le _))
        (by positivity) (lt_max_of_lt_left zero_lt_one).le)
  · rw [nesterovAverageRate_of_gt hgt]
    exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (by linarith)).trans_eq (one_mul _).symm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))

private lemma div_sq_rpow {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x) (s : ℝ) :
    (δ / x ^ 2) ^ s = δ ^ s * x ^ (-2 * s) := by
  rw [show δ / x ^ 2 = δ * x ^ (-2 : ℝ) by
      rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_eq_mul_inv],
    Real.mul_rpow hδ (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    show (-2 : ℝ) * s = -2 * s by ring]

private lemma nesCoreIntegrand_near_and_pt_upper {τ p : ℝ} (hτ : -1 < τ) (hp : -1 < p) :
    ∃ δ K₀ K₃ : ℝ, 0 < δ ∧ 0 < K₀ ∧ 0 < K₃ ∧
      ∀ n : ℕ, max 2 (⌈2 * δ⌉₊ + 1) ≤ n →
        δ / (n : ℝ) ^ 2 < 1 ∧
        (n : ℝ) ^ (-2 : ℝ) * (∫ r in (1 - δ / (n : ℝ) ^ 2)..1,
            nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤ K₀ * (n : ℝ) ^ (-2 * (p + 1)) ∧
        ((n : ℝ) ^ (-2 : ℝ) * (∫ r in (0 : ℝ)..1,
            nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤
          K₀ * (n : ℝ) ^ (-2 * (p + 1)) + K₃ * (n : ℝ) ^ (-3 : ℝ) *
            ∫ r in (0 : ℝ)..(1 - δ / (n : ℝ) ^ 2), (1 - r) ^ (p - 3 / 2)) ∧
        ∀ r ∈ Icc (0 : ℝ) (1 - δ / (n : ℝ) ^ 2),
          nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r ≤
            K₃ * (n : ℝ)⁻¹ * ((1 - r) ^ (p - 3 / 2) * Real.exp (-(2 * (n : ℝ) * (1 - r)))) := by
  obtain ⟨C₁, hC₁, hP_near⟩ := Polynomial.abs_eval_jacobiPoly_le_of_ge_neg_half
    (α := 1) (β := 1) (by norm_num) (by norm_num)
  obtain ⟨c, C₃, _, hC₃, hP_ext⟩ := Polynomial.abs_eval_jacobiPoly_le_rpow_one_sub_of_ge_neg_half
    (α := 1) (β := 1) (by norm_num) (by norm_num)
  let δ : ℝ := c ^ 2 / 2; have hδ : 0 < δ := by dsimp [δ]; positivity
  let K₀ : ℝ := C₁ ^ 2 * δ ^ (p + 1) / (p + 1)
  have hK₀ : 0 < K₀ :=
    div_pos (mul_pos (sq_pos_of_pos hC₁) (Real.rpow_pos_of_pos hδ _)) (by linarith)
  refine ⟨δ, K₀, C₃ ^ 2, hδ, hK₀, sq_pos_of_pos hC₃, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < 2 * (n : ℝ) + 5 + 2 * τ := by linarith
  have h2δ_le : 2 * δ ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)
  have hh_pos : 0 < δ / (n : ℝ) ^ 2 := div_pos hδ (sq_pos_of_pos hn_pos)
  have hh_lt1 : δ / (n : ℝ) ^ 2 < 1 :=
    ((div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)).mpr
      (by nlinarith : δ * (2 * (n : ℝ)) ≤ 1 * (n : ℝ) ^ 2)).trans_lt
      ((div_lt_one (by positivity)).mpr (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]))
  have h0_1h : (0 : ℝ) ≤ 1 - δ / (n : ℝ) ^ 2 := sub_nonneg.mpr hh_lt1.le
  have h1h_1 : 1 - δ / (n : ℝ) ^ 2 ≤ 1 := sub_le_self 1 hh_pos.le
  have hpt : ∀ r ∈ Icc (0 : ℝ) (1 - δ / (n : ℝ) ^ 2),
      nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r ≤
        C₃ ^ 2 * (n : ℝ)⁻¹ * ((1 - r) ^ (p - 3 / 2) * Real.exp (-(2 * (n : ℝ) * (1 - r)))) := by
    intro r hr
    have h1r_ge : c ^ 2 / (2 * (n : ℝ) ^ 2) ≤ 1 - r :=
      (by dsimp [δ]; ring : c ^ 2 / (2 * (n : ℝ) ^ 2) = δ / (n : ℝ) ^ 2).trans_le
        (le_sub_comm.mp hr.2)
    have h1r_pos : 0 < 1 - r := (by positivity : 0 < c ^ 2 / (2 * (n : ℝ) ^ 2)).trans_le h1r_ge
    have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, (sub_pos.mp h1r_pos).le⟩
    have hP := hP_ext n (by omega) r hr_mem h1r_ge
    rw [show -((1 : ℝ) / 2 + 1 / 4) = -(3 / 4 : ℝ) by norm_num] at hP
    have hP2 : ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2 ≤
        C₃ ^ 2 * (1 - r) ^ (-(3 / 2 : ℝ)) * (n : ℝ)⁻¹ := by
      have h1 := sq_le_sq.mpr (hP.trans_eq (abs_of_pos (mul_pos
        (mul_pos hC₃ (Real.rpow_pos_of_pos h1r_pos _)) (Real.rpow_pos_of_pos hn_pos _))).symm)
      rwa [mul_pow, mul_pow, ← Real.rpow_natCast ((1 - r) ^ _) 2, ← Real.rpow_mul h1r_pos.le,
        ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
        show -(3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num,
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h1
    rw [nesCoreIntegrand_def]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (rpow_le_exp_neg_two_mul (n := n) hq_pos (by linarith) hr_mem)
      (Real.rpow_nonneg h1r_pos.le _)) hP2 (sq_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1r_pos.le _))).trans_eq ?_
    rw [show Real.exp (-(2 * (n : ℝ) * (1 - r))) * (1 - r) ^ p *
        (C₃ ^ 2 * (1 - r) ^ (-(3 / 2 : ℝ)) * (n : ℝ)⁻¹) =
      C₃ ^ 2 * (n : ℝ)⁻¹ * (((1 - r) ^ p * (1 - r) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-(2 * (n : ℝ) * (1 - r)))) by ring,
      ← Real.rpow_add h1r_pos, ← sub_eq_add_neg p (3 / 2)]
  have hint_near := intervalIntegrable_nesCoreIntegrand hq_pos hp n _ 1 h0_1h h1h_1 le_rfl
  have hnear : (n : ℝ) ^ (-2 : ℝ) * (∫ r in (1 - δ / (n : ℝ) ^ 2)..1,
      nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤ K₀ * (n : ℝ) ^ (-2 * (p + 1)) := by
    have hmono := intervalIntegral.integral_mono_on h1h_1 hint_near
      ((TauCeti.intervalIntegrable_sub_rpow hp _ 1).const_mul (C₁ ^ 2 * (n : ℝ) ^ 2))
      fun r hr ↦ by
        have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨h0_1h.trans hr.1, hr.2⟩
        have hP := hP_near n (by omega) r hr_mem; rw [Real.rpow_one] at hP
        have hP2 : ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2 ≤ C₁ ^ 2 * (n : ℝ) ^ 2 := by
          simpa only [mul_pow] using sq_le_sq.mpr (hP.trans_eq (abs_of_pos (by positivity)).symm)
        rw [nesCoreIntegrand_def]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right
          (Real.rpow_le_one hr_mem.1 hr_mem.2 hq_pos.le)
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)) hP2 (sq_nonneg _)
          (mul_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _))).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hp,
      show 1 - (1 - δ / (n : ℝ) ^ 2) = δ / (n : ℝ) ^ 2 by ring] at hmono
    have hn_cancel : (n : ℝ) ^ (-2 : ℝ) * (C₁ ^ 2 * (n : ℝ) ^ 2) = C₁ ^ 2 := by
      rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [← mul_assoc, hn_cancel, div_sq_rpow hδ.le hn_pos]; dsimp [K₀]; ring)
  refine ⟨hh_lt1, hnear, ?_, hpt⟩
  have hint_ext := intervalIntegrable_nesCoreIntegrand hq_pos hp n 0 _ le_rfl h0_1h h1h_1
  have hint_rpow : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (p - 3 / 2))
      volume 0 (1 - δ / (n : ℝ) ^ 2) := ContinuousOn.intervalIntegrable_of_Icc h0_1h
    ((Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 - r)).rpow_const
      fun r hr ↦ Or.inl (hh_pos.trans_le (le_sub_comm.mp hr.2)).ne')
  have hext := intervalIntegral.integral_mono_on h0_1h hint_ext
    (hint_rpow.const_mul _) fun r hr ↦ by
      have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr (hr.2.trans h1h_1)
      exact (hpt r hr).trans <| mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg h1r_nn _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hext
  have hn3 : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ext hint_near, mul_add, add_comm]
  exact add_le_add hnear ((mul_le_mul_of_nonneg_left hext (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by rw [show (n : ℝ) ^ (-2 : ℝ) * (C₃ ^ 2 * (n : ℝ)⁻¹ *
          ∫ (x : ℝ) in 0..1 - δ / (n : ℝ) ^ 2, (1 - x) ^ (p - 3 / 2)) =
        C₃ ^ 2 * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹) *
          ∫ (x : ℝ) in 0..1 - δ / (n : ℝ) ^ 2, (1 - x) ^ (p - 3 / 2) by ring, hn3]))

/-- Quantitative split tail bounds for `nesCoreIntegrand` on `[0, 1 - θ / n]` and
`[1 - θ / n, 1]` when `1 / 2 < p`. -/
theorem nesCoreIntegrand_gt_theta_bounds {τ p : ℝ} (hτ : -1 < τ) (hp : 1 / 2 < p) :
    ∃ δ K₀ K_mid K_far : ℝ, 0 < δ ∧ 0 < K₀ ∧ 0 < K_mid ∧ 0 < K_far ∧
      ∀ n : ℕ, max 2 (⌈2 * δ⌉₊ + 1) ≤ n →
        ∀ θ : ℝ, 0 < θ → δ ≤ θ * (n : ℝ) → θ < (n : ℝ) →
          ((n : ℝ) ^ (-2 : ℝ) * (∫ r in (1 - θ / (n : ℝ))..1,
              nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤
            K₀ * (n : ℝ) ^ (-2 * (p + 1)) +
              K_mid * θ ^ (p - 1 / 2) * (n : ℝ) ^ (-(p + 5 / 2))) ∧
          ((n : ℝ) ^ (-2 : ℝ) * (∫ r in (0 : ℝ)..(1 - θ / (n : ℝ)),
              nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤
            K_far * θ ^ (p - 1 / 2 - ((⌈p⌉₊ + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(p + 5 / 2))) := by
  have hp_gt : -1 < p := by linarith
  obtain ⟨δ, K₀, K₃, hδ, hK₀, hK₃, hbase⟩ := nesCoreIntegrand_near_and_pt_upper hτ hp_gt
  let m : ℕ := ⌈p⌉₊ + 1; have hm1 : 1 ≤ m := by omega
  have hpm : p - 3 / 2 - (m : ℝ) < -1 := by
    have : (m : ℝ) = (⌈p⌉₊ : ℝ) + 1 := by exact_mod_cast rfl
    linarith [Nat.le_ceil p]
  let K_mid : ℝ := K₃ / (p - 1 / 2)
  let K_far : ℝ := K₃ * (m : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) / -(p - 1 / 2 - (m : ℝ))
  refine ⟨δ, K₀, K_mid, K_far, hδ, hK₀, div_pos hK₃ (by linarith),
    div_pos (mul_pos (mul_pos hK₃ (pow_pos (Nat.cast_pos.mpr hm1) m))
      (Real.rpow_pos_of_pos two_pos _)) (by linarith), fun n hn θ hθ hδθ hθn ↦ ?_⟩
  obtain ⟨_, hnear, _, hext_pt⟩ := hbase n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by linarith [le_max_left 2 (⌈2 * δ⌉₊ + 1)])
  have hq_pos : 0 < 2 * (n : ℝ) + 5 + 2 * τ := by linarith
  have hh_pos : 0 < δ / (n : ℝ) ^ 2 := div_pos hδ (sq_pos_of_pos hn_pos)
  have hu_pos : 0 < θ / (n : ℝ) := div_pos hθ hn_pos
  have hδu : δ / (n : ℝ) ^ 2 ≤ θ / (n : ℝ) :=
    (div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos).mpr
      ((mul_le_mul_of_nonneg_right hδθ hn_pos.le).trans_eq (by ring))
  have h0_1u : (0 : ℝ) ≤ 1 - θ / (n : ℝ) := sub_nonneg.mpr ((div_lt_one hn_pos).mpr hθn).le
  have h1u_1h : 1 - θ / (n : ℝ) ≤ 1 - δ / (n : ℝ) ^ 2 := sub_le_sub_left hδu 1
  have h1h_1 : 1 - δ / (n : ℝ) ^ 2 ≤ 1 := sub_le_self 1 hh_pos.le
  have hn3_eq : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  have hθ_pow : ∀ s : ℝ, (θ / (n : ℝ)) ^ (p - 1 / 2 - s) * (n : ℝ) ^ (-3 - s) =
      θ ^ (p - 1 / 2 - s) * (n : ℝ) ^ (-(p + 5 / 2)) := fun s ↦ by
    rw [div_eq_mul_inv, Real.mul_rpow hθ.le (inv_nonneg.mpr hn_pos.le),
      ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]
    congr 2; ring
  refine ⟨?_, ?_⟩
  · have hint_mid := intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n _ _ h0_1u h1u_1h h1h_1
    have hint_near := intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n _ 1
      (h0_1u.trans h1u_1h) h1h_1 le_rfl
    have hmid_rpow := TauCeti.intervalIntegrable_sub_rpow
      (by linarith : -1 < p - 3 / 2) (1 - θ / (n : ℝ)) 1
    have hsub_set : uIcc (1 - θ / (n : ℝ)) (1 - δ / (n : ℝ) ^ 2) ⊆ uIcc (1 - θ / (n : ℝ)) 1 := by
      rw [uIcc_of_le h1u_1h, uIcc_of_le (sub_le_self 1 hu_pos.le)]; exact Icc_subset_Icc_right h1h_1
    have hmid_int := intervalIntegral.integral_mono_on h1u_1h hint_mid
      ((hmid_rpow.mono_set hsub_set).const_mul (K₃ * (n : ℝ)⁻¹)) fun r hr ↦
        (hext_pt r ⟨h0_1u.trans hr.1, hr.2⟩).trans <| mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.rpow_nonneg (hh_pos.trans_le (le_sub_comm.mp hr.2)).le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (by positivity) (hh_pos.trans_le (le_sub_comm.mp hr.2)).le))))
          (by positivity)
    rw [intervalIntegral.integral_const_mul] at hmid_int
    have hmid_ext := intervalIntegral.integral_mono_interval le_rfl h1u_1h h1h_1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr hr.2) _) hmid_rpow
    rw [TauCeti.integral_sub_rpow (by linarith), show 1 - (1 - θ / (n : ℝ)) = θ / (n : ℝ) by ring,
      show p - 3 / 2 + 1 = p - 1 / 2 by ring] at hmid_ext
    have h0 := hθ_pow 0; simp only [sub_zero] at h0
    have hmid_tot := (mul_le_mul_of_nonneg_left
      (hmid_int.trans (mul_le_mul_of_nonneg_left hmid_ext (by positivity)))
      (Real.rpow_nonneg hn_pos.le _)).trans_eq (by
        rw [show (n : ℝ) ^ (-2 : ℝ) *
              (K₃ * (n : ℝ)⁻¹ * ((θ / (n : ℝ)) ^ (p - 1 / 2) / (p - 1 / 2))) =
            K_mid * ((θ / (n : ℝ)) ^ (p - 1 / 2) * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹)) by
              dsimp [K_mid]; ring, hn3_eq, h0, ← mul_assoc])
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_mid hint_near, mul_add]
    exact (add_le_add hmid_tot hnear).trans_eq (add_comm _ _)
  · have hint_far := intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n 0 _
      le_rfl h0_1u (h1u_1h.trans h1h_1)
    have hint_rpow : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (p - 3 / 2 - (m : ℝ)))
        volume 0 (1 - θ / (n : ℝ)) := ContinuousOn.intervalIntegrable_of_Icc h0_1u
      ((Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 - r)).rpow_const
        fun r hr ↦ Or.inl (hu_pos.trans_le (le_sub_comm.mp hr.2)).ne')
    have hfar_int := intervalIntegral.integral_mono_on h0_1u hint_far
      (hint_rpow.const_mul (K₃ * (n : ℝ)⁻¹ * ((m : ℝ) ^ m * (2 * (n : ℝ)) ^ (-(m : ℝ)))))
      fun r hr ↦ by
        have h1r_pos : 0 < 1 - r := hu_pos.trans_le (le_sub_comm.mp hr.2)
        have hexp := exp_neg_le_pow_div (y := 2 * (n : ℝ) * (1 - r)) (by positivity) hm1
        rw [Real.mul_rpow (by positivity) h1r_pos.le] at hexp
        refine ((hext_pt r ⟨hr.1, hr.2.trans h1u_1h⟩).trans <| mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg h1r_pos.le _))
          (by positivity)).trans_eq ?_
        rw [show K₃ * (n : ℝ)⁻¹ * ((1 - r) ^ (p - 3 / 2) *
            ((m : ℝ) ^ m * ((2 * (n : ℝ)) ^ (-(m : ℝ)) * (1 - r) ^ (-(m : ℝ))))) =
          K₃ * (n : ℝ)⁻¹ * ((m : ℝ) ^ m * (2 * (n : ℝ)) ^ (-(m : ℝ))) *
            ((1 - r) ^ (p - 3 / 2) * (1 - r) ^ (-(m : ℝ))) by ring,
          ← Real.rpow_add h1r_pos, ← sub_eq_add_neg (p - 3 / 2) (m : ℝ)]
    rw [intervalIntegral.integral_const_mul] at hfar_int
    have hfar_sub := TauCeti.integral_sub_rpow_le_of_lt_neg_one (a := 0) (b := 1)
      (c := θ / (n : ℝ)) (r := p - 3 / 2 - (m : ℝ)) hpm hu_pos
    rw [show p - 3 / 2 - (m : ℝ) + 1 = p - 1 / 2 - (m : ℝ) by ring] at hfar_sub
    have hn_comb : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ * (2 * (n : ℝ)) ^ (-(m : ℝ)) =
        (2 : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ (-3 - (m : ℝ)) := by
      rw [hn3_eq, Real.mul_rpow zero_le_two hn_pos.le, ← mul_assoc,
        mul_comm ((n : ℝ) ^ (-3 : ℝ)) ((2 : ℝ) ^ (-(m : ℝ))), mul_assoc,
        ← Real.rpow_add hn_pos, ← sub_eq_add_neg (-3) (m : ℝ)]
    exact (mul_le_mul_of_nonneg_left
      (hfar_int.trans (mul_le_mul_of_nonneg_left hfar_sub (by positivity)))
      (Real.rpow_nonneg hn_pos.le _)).trans_eq (by
        change (n : ℝ) ^ (-2 : ℝ) *
            (K₃ * (n : ℝ)⁻¹ * ((m : ℝ) ^ m * (2 * (n : ℝ)) ^ (-(m : ℝ))) *
              ((θ / (n : ℝ)) ^ (p - 1 / 2 - (m : ℝ)) / -(p - 1 / 2 - (m : ℝ)))) =
          K_far * θ ^ (p - 1 / 2 - (m : ℝ)) * (n : ℝ) ^ (-(p + 5 / 2))
        rw [show (n : ℝ) ^ (-2 : ℝ) *
            (K₃ * (n : ℝ)⁻¹ * ((m : ℝ) ^ m * (2 * (n : ℝ)) ^ (-(m : ℝ))) *
              ((θ / (n : ℝ)) ^ (p - 1 / 2 - (m : ℝ)) / -(p - 1 / 2 - (m : ℝ)))) =
          (K₃ * (m : ℝ) ^ m / -(p - 1 / 2 - (m : ℝ))) *
            (θ / (n : ℝ)) ^ (p - 1 / 2 - (m : ℝ)) *
            ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ * (2 * (n : ℝ)) ^ (-(m : ℝ))) by ring,
          hn_comb, show (K₃ * (m : ℝ) ^ m / -(p - 1 / 2 - (m : ℝ))) *
              (θ / (n : ℝ)) ^ (p - 1 / 2 - (m : ℝ)) *
              ((2 : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ (-3 - (m : ℝ))) =
            K_far * ((θ / (n : ℝ)) ^ (p - 1 / 2 - (m : ℝ)) * (n : ℝ) ^ (-3 - (m : ℝ))) by
              dsimp [K_far]; ring, hθ_pow, mul_assoc])

private lemma integral_nesCoreIntegrand_upper {τ ξ : ℝ} (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-2 : ℝ) *
          (∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) (ξ + (l : ℝ)) n r) ≤
        C * nesterovAverageRate ξ l n := by
  let p : ℝ := ξ + (l : ℝ)
  have hp : -1 < p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases lt_trichotomy p (1 / 2) with hlt | heq | hgt
  · obtain ⟨δ, K₀, K₃, hδ, hK₀, hK₃, hbase⟩ := nesCoreIntegrand_near_and_pt_upper hτ hp
    let K_ext : ℝ := K₃ * δ ^ (p - 1 / 2) / -(p - 1 / 2)
    refine ⟨K₀ + K_ext, add_pos hK₀ (div_pos (mul_pos hK₃ (Real.rpow_pos_of_pos hδ _))
      (by linarith)), ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (⌈2 * δ⌉₊ + 1))] with n hn
    obtain ⟨_, _, hsplit_all, _⟩ := hbase n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by linarith [le_max_left 2 (⌈2 * δ⌉₊ + 1)])
    have hsub := TauCeti.integral_sub_rpow_le_of_lt_neg_one (a := 0) (b := 1)
      (c := δ / (n : ℝ) ^ 2) (r := p - 3 / 2) (by linarith) (div_pos hδ (sq_pos_of_pos hn_pos))
    rw [show p - 3 / 2 + 1 = p - 1 / 2 by ring, div_sq_rpow hδ.le hn_pos] at hsub
    have hn_comb : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (-2 * (p - 1 / 2)) =
        (n : ℝ) ^ (-2 * (p + 1)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hext_le : K₃ * (n : ℝ) ^ (-3 : ℝ) *
        (∫ r in (0 : ℝ)..(1 - δ / (n : ℝ) ^ 2), (1 - r) ^ (p - 3 / 2)) ≤
        K_ext * (n : ℝ) ^ (-2 * (p + 1)) :=
      (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
        (by rw [show K₃ * (n : ℝ) ^ (-3 : ℝ) *
              (δ ^ (p - 1 / 2) * (n : ℝ) ^ (-2 * (p - 1 / 2)) / -(p - 1 / 2)) =
            K_ext * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (-2 * (p - 1 / 2))) by dsimp [K_ext]; ring,
          hn_comb])
    rw [nesterovAverageRate_of_lt hlt, add_mul]
    exact hsplit_all.trans (add_le_add le_rfl hext_le)
  · obtain ⟨δ, K₀, K₃, hδ, hK₀, hK₃, hbase⟩ := nesCoreIntegrand_near_and_pt_upper hτ hp
    let K_near : ℝ := K₀ * max 1 ((Real.log 2)⁻¹)
    let K_ext : ℝ := K₃ * (|Real.log (δ⁻¹)| / Real.log 2 + 2)
    refine ⟨K_near + K_ext, add_pos (mul_pos hK₀ (lt_max_of_lt_left zero_lt_one))
      (mul_pos hK₃ (by have := Real.log_pos one_lt_two; positivity)), ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (⌈2 * δ⌉₊ + 1))] with n hn
    obtain ⟨hh_lt1, _, hsplit_all, _⟩ := hbase n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hh_pos : 0 < δ / (n : ℝ) ^ 2 := div_pos hδ (sq_pos_of_pos hn_pos)
    have h0_1h : (0 : ℝ) ≤ 1 - δ / (n : ℝ) ^ 2 := sub_nonneg.mpr hh_lt1.le
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ (1 - r)⁻¹) (Icc 0 (1 - δ / (n : ℝ) ^ 2)) :=
      (Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 - r)).inv₀
        fun r hr ↦ (hh_pos.trans_le (le_sub_comm.mp hr.2)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ -Real.log (1 - r)) (f' := fun r : ℝ ↦ (1 - r)⁻¹)
      (a := 0) (b := 1 - δ / (n : ℝ) ^ 2)
      (fun r hr ↦ by
        rw [uIcc_of_le h0_1h] at hr
        exact ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).log
          (hh_pos.trans_le (le_sub_comm.mp hr.2)).ne').neg).congr_deriv (by dsimp; ring))
      (hinv_cont.intervalIntegrable_of_Icc (μ := volume) h0_1h)
    simp only [show p - 3 / 2 = -1 by linarith, Real.rpow_neg_one] at hsplit_all
    rw [hftc, show 1 - (1 - δ / (n : ℝ) ^ 2) = δ / (n : ℝ) ^ 2 by ring,
      sub_zero, Real.log_one, neg_zero, sub_zero] at hsplit_all
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn2)
    have hlog_hn : -Real.log (δ / (n : ℝ) ^ 2) ≤
        (|Real.log (δ⁻¹)| / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have h1 : -Real.log (δ / (n : ℝ) ^ 2) = Real.log (δ⁻¹) + 2 * Real.log (n : ℝ) := by
        rw [← Real.log_inv, inv_div, div_eq_inv_mul, Real.log_mul (by positivity) (by positivity),
          Real.log_pow]; push_cast; ring
      have h2 := (le_abs_self (Real.log (δ⁻¹))).trans <|
        (by field_simp [hlog2.ne'] :
          |Real.log (δ⁻¹)| = (|Real.log (δ⁻¹)| / Real.log 2) * Real.log 2).trans_le
        (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
      linarith
    rw [add_mul]
    refine hsplit_all.trans (add_le_add
      ((mul_le_mul_of_nonneg_left (nesterov_near_rate_le l hn2) hK₀.le).trans_eq
        (by dsimp [K_near]; ring)) ?_)
    rw [nesterovAverageRate_of_eq heq]
    exact (mul_le_mul_of_nonneg_left hlog_hn (by positivity)).trans_eq (by dsimp [K_ext]; ring)
  · obtain ⟨δ, K₀, K_mid, K_far, _, hK₀, hK_mid, hK_far, hsplit⟩ :=
      nesCoreIntegrand_gt_theta_bounds hτ hgt
    let m : ℕ := ⌈p⌉₊ + 1
    let C_tot : ℝ := K₀ + K_mid * (1 / 2 : ℝ) ^ (p - 1 / 2) +
      K_far * (1 / 2 : ℝ) ^ (p - 1 / 2 - (m : ℝ))
    refine ⟨C_tot, add_pos (add_pos hK₀ (mul_pos hK_mid (Real.rpow_pos_of_pos (by positivity) _)))
      (mul_pos hK_far (Real.rpow_pos_of_pos (by positivity) _)), ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (⌈2 * δ⌉₊ + 1))] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < 2 * (n : ℝ) + 5 + 2 * τ := by linarith
    have h2δ_le : 2 * δ ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)
    have hθn : (1 / 2 : ℝ) < (n : ℝ) := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    obtain ⟨h1, h2⟩ := hsplit n hn (1 / 2) (by positivity) (by linarith) hθn
    have h0_1u : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_lt_one hn_pos).mpr hθn).le
    have h1u_1 : 1 - (1 / 2 : ℝ) / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    have hint1 := intervalIntegrable_nesCoreIntegrand hq_pos hp n 0 _ le_rfl h0_1u h1u_1
    have hint2 := intervalIntegrable_nesCoreIntegrand hq_pos hp n _ 1 h0_1u h1u_1 le_rfl
    have hnear_le : (n : ℝ) ^ (-2 * (p + 1)) ≤ (n : ℝ) ^ (-(p + 5 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    rw [nesterovAverageRate_of_gt hgt,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
    dsimp [C_tot]; nlinarith [mul_le_mul_of_nonneg_left hnear_le hK₀.le]

/-! ### 4. Sharp Lower Bound in All Three Regimes -/

private lemma bernoulli_one_sub {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu1)
    rw [pow_succ, Nat.cast_succ]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]

private lemma half_le_rpow_of_near_one {τ : ℝ} {n : ℕ} (hn : 5 + 2 * ⌈max 0 τ⌉₊ ≤ n)
    (hn1 : 1 ≤ n) {r : ℝ} (hr : r ∈ Icc (1 - 1 / (6 * (n : ℝ))) 1) :
    (1 / 2 : ℝ) ≤ r ^ (2 * (n : ℝ) + 5 + 2 * τ) := by
  let K : ℕ := 2 * n + 5 + 2 * ⌈max 0 τ⌉₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hu_le : 1 - r ≤ 1 / (6 * (n : ℝ)) := sub_le_comm.mp hr.1
  have hu_lt1 : 1 - r < 1 := hu_le.trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]))
  have hq_le_K : 2 * (n : ℝ) + 5 + 2 * τ ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [le_max_right (0 : ℝ) τ, Nat.le_ceil (max 0 τ)]
  have hK_le : (K : ℝ) ≤ 3 * (n : ℝ) := by
    dsimp [K]; exact_mod_cast (by omega : 2 * n + 5 + 2 * ⌈max 0 τ⌉₊ ≤ 3 * n)
  have hKu : (K : ℝ) * (1 - r) ≤ 1 / 2 :=
    (mul_le_mul hK_le hu_le (sub_nonneg.mpr hr.2) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; norm_num)
  have hbern := bernoulli_one_sub hu_lt1.le K; rw [sub_sub_cancel] at hbern
  exact (by linarith : (1 / 2 : ℝ) ≤ 1 - (K : ℝ) * (1 - r)).trans <|
    hbern.trans <| (Real.rpow_natCast r K).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by linarith) hr.2 hq_le_K)

private lemma log_succ_sub_log_le_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    continuousOn_inv₀.mono fun t ht ↦ (hm_pos.trans_le ht.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
    (f' := fun t : ℝ ↦ t⁻¹)
    (fun t ht ↦ by
      rw [uIcc_of_le hm_le] at ht; exact Real.hasDerivAt_log (hm_pos.trans_le ht.1).ne')
    (hcont.intervalIntegrable_of_Icc (μ := volume) hm_le)
  have hmono := intervalIntegral.integral_mono_on hm_le
    (hcont.intervalIntegrable_of_Icc (μ := volume) hm_le)
    (intervalIntegrable_const (μ := (volume : Measure ℝ))) fun t ht ↦ inv_anti₀ hm_pos ht.1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rwa [hftc, show (((m + 1 : ℕ) : ℝ) - (m : ℝ)) = 1 by push_cast; ring, one_mul] at hmono

private lemma exists_cos_block_nesCoreIntegrand_le {τ p : ℝ} (hτ : -1 < τ) (hp : 0 < p) :
    ∃ c₀ c_blk : ℝ, 0 < c₀ ∧ 0 < c_blk ∧ ∃ N_b : ℕ, 2 ≤ N_b ∧
      ∀ n : ℕ, N_b ≤ n → ∀ a b : ℝ,
        c₀ / (n : ℝ) ≤ a → b ≤ 1 / (2 * Real.sqrt (n : ℝ)) → b - a = 1 / (n : ℝ) →
          c_blk * (n : ℝ) ^ (-2 : ℝ) * a ^ (2 * p) * b ^ (-2 : ℝ) ≤
            ∫ r in Real.cos b..Real.cos a,
              nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r := by
  obtain ⟨c₀, c_b, hc₀, hc_b, N₀, _, hblock⟩ :=
    Polynomial.exists_block_le_integral_one_sub_rpow_mul_jacobiPoly_sq
      (α := 1) (β := 1) (τ := 0) (by norm_num) (by norm_num) zero_le_one
  let κ : ℝ := (1 / 2 : ℝ) * (2 / Real.pi ^ 2) ^ p
  have hκ : 0 < κ := mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c₀, κ * c_b, hc₀, mul_pos hκ hc_b,
    max 2 (max N₀ (5 + 2 * ⌈max 0 τ⌉₊)), le_max_left _ _, fun n hn a b ha hb hba ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_τ : 5 + 2 * ⌈max 0 τ⌉₊ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := (div_pos hc₀ hn_pos).trans_le ha
  have hab : a ≤ b := by linarith [one_div_pos.mpr hn_pos]
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hb_pi2 : b ≤ Real.pi / 2 := (hb.trans <| one_div_le_one_div_of_le two_pos
    (by linarith [Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)),
      Real.sqrt_one])).trans (by linarith [Real.two_le_pi])
  have h1cos_b : 1 - Real.cos b ≤ 1 / (6 * (n : ℝ)) := by
    have hcos2 := Real.cos_two_mul' (b / 2); rw [show 2 * (b / 2) = b by ring] at hcos2
    have hsin_le := pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi (half_pos hb_pos).le (by linarith [Real.two_le_pi]))
      (Real.sin_le (half_pos hb_pos).le) 2
    have hsq2 : b ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
      have := pow_le_pow_left₀ hb_pos.le hb 2
      rwa [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
        at this
    have hsq3 : b ^ 2 / 2 ≤ 1 / (8 * (n : ℝ)) :=
      (div_le_div_of_nonneg_right hsq2 zero_le_two).trans_eq (by ring)
    exact (by nlinarith [Real.sin_sq_add_cos_sq (b / 2)] : 1 - Real.cos b ≤ b ^ 2 / 2).trans <|
      hsq3.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hcos_b_nn : 0 ≤ Real.cos b :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], hb_pi2⟩
  have hcos_le : Real.cos b ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha_pos.le (hb_pi2.trans (by linarith [Real.pi_pos])) hab
  have hint_P2 : IntervalIntegrable
      (fun r : ℝ ↦ ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2) volume (Real.cos b) (Real.cos a) :=
    ((Polynomial.jacobiPoly ℝ 1 1 n).continuous.pow 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hcos_le
    (hint_P2.const_mul (κ * a ^ (2 * p)))
    (intervalIntegrable_nesCoreIntegrand (q := 2 * (n : ℝ) + 5 + 2 * τ) (p := p)
      (by linarith) (by linarith) n (Real.cos b) (Real.cos a) hcos_b_nn hcos_le (Real.cos_le_one a))
    fun r hr ↦ by
      have hrq := half_le_rpow_of_near_one hn_τ (by omega)
        ⟨(sub_le_comm.mp h1cos_b).trans hr.1, hr.2.trans (Real.cos_le_one a)⟩
      have hcos2 := Real.cos_two_mul' (a / 2); rw [show 2 * (a / 2) = a by ring] at hcos2
      have hsin_ge : a / Real.pi ≤ Real.sin (a / 2) :=
        (by ring : a / Real.pi = 2 / Real.pi * (a / 2)).trans_le
          (Real.mul_le_sin (half_pos ha_pos).le (by linarith [hb_pi2, hab]))
      have h1r_ge : (2 / Real.pi ^ 2) * a ^ 2 ≤ 1 - r := by
        have hsq := pow_le_pow_left₀ (div_pos ha_pos Real.pi_pos).le hsin_ge 2
        rw [div_pow] at hsq
        have : (2 / Real.pi ^ 2) * a ^ 2 = 2 * (a ^ 2 / Real.pi ^ 2) := by ring
        linarith [Real.sin_sq_add_cos_sq (a / 2), hr.2]
      have h1r_rpow : (2 / Real.pi ^ 2) ^ p * a ^ (2 * p) ≤ (1 - r) ^ p := by
        have h1 := Real.rpow_le_rpow (by positivity) h1r_ge hp.le
        rwa [Real.mul_rpow (by positivity) (sq_nonneg a), ← Real.rpow_natCast a 2,
          ← Real.rpow_mul ha_pos.le, show ((2 : ℕ) : ℝ) * p = 2 * p by push_cast; ring] at h1
      rw [nesCoreIntegrand_def]; dsimp [κ]
      exact (by ring : (1 / 2 * (2 / Real.pi ^ 2) ^ p * a ^ (2 * p)) *
          ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2 =
        ((1 / 2 : ℝ) * ((2 / Real.pi ^ 2) ^ p * a ^ (2 * p))) *
          ((Polynomial.jacobiPoly ℝ 1 1 n).eval r) ^ 2).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul hrq h1r_rpow (by positivity)
          (Real.rpow_nonneg (hcos_b_nn.trans hr.1) _)) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hblk := hblock n hn_N₀ a b ha hb_pi2 hba
  simp only [Real.rpow_zero, one_mul, zero_sub, mul_neg, mul_one] at hblk
  exact ((by ring : (κ * c_b) * (n : ℝ) ^ (-2 : ℝ) * a ^ (2 * p) * b ^ (-2 : ℝ) =
      (κ * a ^ (2 * p)) * (c_b * (n : ℝ) ^ (-2 : ℝ) * b ^ (-2 : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left hblk (mul_nonneg hκ.le (Real.rpow_nonneg ha_pos.le _)))).trans hmono

private lemma exists_sum_cos_blocks_le_nesCoreIntegrand {τ p : ℝ} (hτ : -1 < τ) (hp : 0 < p) :
    ∃ (m₀ : ℕ) (c_blk : ℝ) (N_b : ℕ), 1 ≤ m₀ ∧ 0 < c_blk ∧ 2 ≤ N_b ∧
      ∀ n : ℕ, N_b ≤ n → ∀ m_start : ℕ, m₀ ≤ m_start → m_start ≤ ⌊Real.sqrt (n : ℝ) / 2⌋₊ →
        c_blk * (n : ℝ) ^ (-2 * p) *
            (∑ k ∈ Finset.range (⌊Real.sqrt (n : ℝ) / 2⌋₊ - m_start),
              ((m_start + k + 1 : ℕ) : ℝ) ^ (2 * p - 2)) ≤
          ∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r := by
  obtain ⟨c₀, c_b, _, hc_b, N_b, hN_b, hblk⟩ := exists_cos_block_nesCoreIntegrand_le hτ hp
  let c_blk : ℝ := c_b * (1 / 2 : ℝ) ^ (2 * p)
  refine ⟨⌈c₀⌉₊ + 1, c_blk, N_b, by omega, mul_pos hc_b (Real.rpow_pos_of_pos (by positivity) _),
    hN_b, fun n hn m_start hm_lo hm_hi ↦ ?_⟩
  have hn2 : 2 ≤ n := hN_b.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < 2 * (n : ℝ) + 5 + 2 * τ := by linarith
  have hp_gt : -1 < p := by linarith
  let K : ℕ := ⌊Real.sqrt (n : ℝ) / 2⌋₊ - m_start
  let a_fn : ℕ → ℝ := fun k ↦ ((m_start + k : ℕ) : ℝ) / (n : ℝ)
  have htop_sqrt : a_fn K ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
    dsimp [a_fn]; rw [show m_start + K = ⌊Real.sqrt (n : ℝ) / 2⌋₊ by omega]
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    exact (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hn_pos.le).trans_eq <|
      (div_eq_div_iff hn_pos.ne' (by positivity)).mpr (by nlinarith [Real.sq_sqrt hn_pos.le])
  have htop_pi : a_fn K ≤ Real.pi / 2 := htop_sqrt.trans <|
    (one_div_le_one_div_of_le two_pos
      (by linarith [Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)),
        Real.sqrt_one])).trans (by linarith [Real.two_le_pi])
  have ha_pos : ∀ k, 0 < a_fn k := fun k ↦ div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have ha_pi2 : ∀ k ≤ K, a_fn k ≤ Real.pi / 2 := fun k hk ↦
    (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m_start + k ≤ m_start + K))
      hn_pos.le).trans htop_pi
  have hcos_mem : ∀ k ≤ K, Real.cos (a_fn k) ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha_pos k, Real.pi_pos], ha_pi2 k hk⟩,
      Real.cos_le_one _⟩
  have hcos_anti : ∀ j k, j ≤ k → k ≤ K → Real.cos (a_fn k) ≤ Real.cos (a_fn j) :=
    fun j k hjk hkK ↦ Real.cos_le_cos_of_nonneg_of_le_pi (ha_pos j).le
      ((ha_pi2 k hkK).trans (by linarith [Real.pi_pos]))
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m_start + j ≤ m_start + k))
        hn_pos.le)
  have htel : ∀ j ≤ K, ∑ k ∈ Finset.range j,
      (∫ r in Real.cos (a_fn (k + 1))..Real.cos (a_fn k),
        nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) =
      ∫ r in Real.cos (a_fn j)..Real.cos (a_fn 0),
        nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r := by
    intro j hjK; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega), add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n _ _ (hcos_mem (j + 1) hjK).1
            (hcos_anti j (j + 1) (Nat.le_succ j) hjK) (hcos_mem j (by omega)).2)
          (intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n _ _ (hcos_mem j (by omega)).1
            (hcos_anti 0 j (Nat.zero_le j) (by omega)) (hcos_mem 0 (Nat.zero_le K)).2)]
  have hsum_int : ∑ k ∈ Finset.range K,
      (∫ r in Real.cos (a_fn (k + 1))..Real.cos (a_fn k),
        nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤
      ∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r := by
    rw [htel K le_rfl]
    exact intervalIntegral.integral_mono_interval (hcos_mem K le_rfl).1
      (hcos_anti 0 K (Nat.zero_le K) le_rfl) (hcos_mem 0 (Nat.zero_le K)).2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦
        nesCoreIntegrand_nonneg n hr.1.le hr.2)
      (intervalIntegrable_nesCoreIntegrand hq_pos hp_gt n 0 1 le_rfl zero_le_one le_rfl)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hsum_int
  have hkK : k < K := Finset.mem_range.mp hk
  have ha_lo : c₀ / (n : ℝ) ≤ a_fn k := div_le_div_of_nonneg_right
    ((Nat.le_ceil c₀).trans (by exact_mod_cast (by omega : ⌈c₀⌉₊ ≤ m_start + k))) hn_pos.le
  have hb_hi : a_fn (k + 1) ≤ 1 / (2 * Real.sqrt (n : ℝ)) :=
    (div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : m_start + (k + 1) ≤ m_start + K)) hn_pos.le).trans htop_sqrt
  have hba : a_fn (k + 1) - a_fn k = 1 / (n : ℝ) := by dsimp [a_fn]; push_cast; ring
  have hy_pos : (0 : ℝ) < ((m_start + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_half : (1 / 2 : ℝ) * a_fn (k + 1) ≤ a_fn k := by
    dsimp [a_fn]
    have h2m : ((m_start + (k + 1) : ℕ) : ℝ) ≤ 2 * ((m_start + k : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : m_start + (k + 1) ≤ 2 * (m_start + k))
    exact (by ring : (1 / 2 : ℝ) * (((m_start + (k + 1) : ℕ) : ℝ) / (n : ℝ)) =
      ((1 / 2 : ℝ) * ((m_start + (k + 1) : ℕ) : ℝ)) / (n : ℝ)).trans_le
      (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  have ha_rpow : (1 / 2 : ℝ) ^ (2 * p) * (a_fn (k + 1)) ^ (2 * p) ≤ (a_fn k) ^ (2 * p) :=
    (Real.mul_rpow (by positivity) (ha_pos (k + 1)).le).symm.trans_le
      (Real.rpow_le_rpow (by positivity) hab_half (by positivity))
  have hb_eq : a_fn (k + 1) = ((m_start + k + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    dsimp [a_fn]; rw [show m_start + (k + 1) = m_start + k + 1 by omega, div_eq_mul_inv]
  have hb_comb : (n : ℝ) ^ (-2 : ℝ) * (a_fn (k + 1)) ^ (2 * p) * (a_fn (k + 1)) ^ (-2 : ℝ) =
      (n : ℝ) ^ (-2 * p) * ((m_start + k + 1 : ℕ) : ℝ) ^ (2 * p - 2) := by
    rw [mul_assoc ((n : ℝ) ^ (-2 : ℝ)), ← Real.rpow_add (ha_pos (k + 1)),
      ← sub_eq_add_neg (2 * p) 2, hb_eq, Real.mul_rpow hy_pos.le (inv_nonneg.mpr hn_pos.le),
      ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, ← mul_assoc,
      mul_comm ((n : ℝ) ^ (-2 : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]
    ring_nf
  exact ((by rw [show c_blk * (n : ℝ) ^ (-2 * p) * ((m_start + k + 1 : ℕ) : ℝ) ^ (2 * p - 2) =
        c_b * (1 / 2 : ℝ) ^ (2 * p) *
          ((n : ℝ) ^ (-2 * p) * ((m_start + k + 1 : ℕ) : ℝ) ^ (2 * p - 2)) by
          dsimp [c_blk]; ring, ← hb_comb]; ring :
      c_blk * (n : ℝ) ^ (-2 * p) * ((m_start + k + 1 : ℕ) : ℝ) ^ (2 * p - 2) =
        c_b * (n : ℝ) ^ (-2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * p) * (a_fn (k + 1)) ^ (2 * p)) *
          (a_fn (k + 1)) ^ (-2 : ℝ)).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_rpow (by positivity))
      (Real.rpow_nonneg (ha_pos (k + 1)).le _))).trans (hblk n hn _ _ ha_lo hb_hi hba)

private lemma integral_nesCoreIntegrand_lower {τ ξ : ℝ} (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * nesterovAverageRate ξ l n ≤
        (n : ℝ) ^ (-2 : ℝ) *
          (∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) (ξ + (l : ℝ)) n r) := by
  let p : ℝ := ξ + (l : ℝ)
  have hp : -1 < p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases lt_trichotomy p (1 / 2) with hlt | heq | hgt
  · obtain ⟨C', hC', hderiv⟩ := Polynomial.abs_eval_derivative_jacobiPoly_le
      (α := 1) (β := 1) (by norm_num) (by norm_num)
    let δ₀ : ℝ := min (1 / 6) (1 / (2 * C'))
    have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
    let c_lo : ℝ := δ₀ ^ (p + 1) / (8 * (p + 1))
    have hp1_pos : 0 < p + 1 := by linarith
    refine ⟨c_lo, div_pos (Real.rpow_pos_of_pos hδ₀ _) (by positivity), ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (5 + 2 * ⌈max 0 τ⌉₊))] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_τ : 5 + 2 * ⌈max 0 τ⌉₊ ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let d_n : ℝ := δ₀ / (n : ℝ) ^ 2
    have hd_pos : 0 < d_n := by dsimp [d_n]; positivity
    have hd_le_six : d_n ≤ 1 / (6 * (n : ℝ)) := by
      dsimp [d_n]
      have hδ6 : δ₀ ≤ 1 / 6 := min_le_left _ _
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    have hd_lt1 : d_n < 1 := hd_le_six.trans_lt
      ((div_lt_one (by positivity)).mpr (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]))
    have h0_1d : (0 : ℝ) ≤ 1 - d_n := sub_nonneg.mpr hd_lt1.le
    have h1d_1 : 1 - d_n ≤ 1 := sub_le_self 1 hd_pos.le
    have hq_pos : 0 < 2 * (n : ℝ) + 5 + 2 * τ := by linarith
    have hmono := intervalIntegral.integral_mono_on h1d_1
      ((TauCeti.intervalIntegrable_sub_rpow hp (1 - d_n) 1).const_mul ((n : ℝ) ^ 2 / 8))
      (intervalIntegrable_nesCoreIntegrand hq_pos hp n (1 - d_n) 1 h0_1d h1d_1 le_rfl)
      fun r hr ↦ by
        have hrq := half_le_rpow_of_near_one hn_τ (by omega)
          ⟨(sub_le_sub_left hd_le_six 1).trans hr.1, hr.2⟩
        let P : ℝ[X] := Polynomial.jacobiPoly ℝ 1 1 n
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ P.eval x) (f' := fun x : ℝ ↦ P.derivative.eval x) (a := r) (b := 1)
          (fun x _ ↦ P.hasDerivAt x) (P.derivative.continuous.intervalIntegrable r 1)
        have hd_bound : ∫ x in r..1, P.derivative.eval x ≤ ∫ _ in r..1, C' * (n : ℝ) ^ 3 :=
          intervalIntegral.integral_mono_on hr.2 (P.derivative.continuous.intervalIntegrable r 1)
            intervalIntegrable_const fun x hx ↦ by
              have hb := hderiv n (by omega) x ⟨(h0_1d.trans hr.1).trans hx.1, hx.2⟩
              rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
              exact (le_abs_self _).trans hb
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hd_bound
        rw [hftc, Polynomial.eval_one_jacobiPoly_one_one] at hd_bound
        have h1r_mul : (1 - r) * (C' * (n : ℝ) ^ 3) ≤ (n : ℝ) / 2 :=
          (mul_le_mul_of_nonneg_right ((sub_le_comm.mp hr.1).trans
            (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
            (by positivity)).trans_eq (by field_simp [hC'.ne', hn_pos.ne'])
        have hP2_ge : (n : ℝ) ^ 2 / 4 ≤ (P.eval r) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) / 2 ≤ P.eval r) 2
          linarith
        rw [nesCoreIntegrand_def]
        exact ((by ring : ((n : ℝ) ^ 2 / 8) * (1 - r) ^ p =
            ((1 / 2 : ℝ) * ((n : ℝ) ^ 2 / 4)) * (1 - r) ^ p).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul hrq hP2_ge (by positivity)
            (Real.rpow_nonneg (h0_1d.trans hr.1) _))
            (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _))).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hp,
      show 1 - (1 - d_n) = d_n by ring] at hmono
    have hext_all := intervalIntegral.integral_mono_interval h0_1d h1d_1 le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦
        nesCoreIntegrand_nonneg n hr.1.le hr.2)
      (intervalIntegrable_nesCoreIntegrand hq_pos hp n 0 1 le_rfl zero_le_one le_rfl)
    have hn_cancel : (n : ℝ) ^ (-2 : ℝ) * ((n : ℝ) ^ 2 / 8) = 1 / 8 := by
      rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hn_pos.ne']
    rw [nesterovAverageRate_of_lt hlt]
    exact (by
      rw [← mul_assoc, hn_cancel, show d_n = δ₀ / (n : ℝ) ^ 2 from rfl, div_sq_rpow hδ₀.le hn_pos]
      dsimp [c_lo]; field_simp [hp1_pos.ne'] :
      c_lo * (n : ℝ) ^ (-2 * (p + 1)) =
        (n : ℝ) ^ (-2 : ℝ) * (((n : ℝ) ^ 2 / 8) * (d_n ^ (p + 1) / (p + 1)))).trans_le
      (mul_le_mul_of_nonneg_left (hmono.trans hext_all) (Real.rpow_nonneg hn_pos.le _))
  · obtain ⟨m₀, c_blk, N_b, hm₀1, hc_blk, hN_b, hsum_blk⟩ :=
      exists_sum_cos_blocks_le_nesCoreIntegrand (p := p) hτ (by linarith)
    refine ⟨c_blk / 4, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max N_b ((2 * (m₀ + 2)) ^ 4))] with n hn
    have hn_b : N_b ≤ n := (le_max_left _ _).trans hn
    have hn_pow4 : (2 * (m₀ + 2)) ^ 4 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by linarith [hN_b])
    let M_n : ℕ := ⌊Real.sqrt (n : ℝ) / 2⌋₊
    have hm₀_le_M : m₀ + 2 ≤ M_n := Nat.le_floor <| by
      have hsq_le : ((2 * (m₀ + 2) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
          (by exact_mod_cast (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 4)).trans hn_pow4))
      have : ((2 * (m₀ + 2) : ℕ) : ℝ) = 2 * ((m₀ + 2 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hsum := hsum_blk n hn_b m₀ le_rfl (by omega : m₀ ≤ M_n)
    simp only [show -2 * p = -1 by linarith, show 2 * p - 2 = -1 by linarith,
      Real.rpow_neg_one] at hsum
    have hharm_ge : Real.log ((M_n + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (M_n - m₀), ((m₀ + k + 1 : ℕ) : ℝ)⁻¹ := by
      have htel : ∑ k ∈ Finset.range (M_n - m₀),
          (Real.log ((m₀ + (k + 1) + 1 : ℕ) : ℝ) - Real.log ((m₀ + k + 1 : ℕ) : ℝ)) =
          Real.log ((m₀ + (M_n - m₀) + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) := by
        simpa [Nat.add_zero] using Finset.sum_range_sub
          (fun k ↦ Real.log ((m₀ + k + 1 : ℕ) : ℝ)) (M_n - m₀)
      rw [show M_n + 1 = m₀ + (M_n - m₀) + 1 by omega, ← htel]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [show m₀ + (k + 1) + 1 = (m₀ + k + 1) + 1 by omega]
        exact log_succ_sub_log_le_inv (by omega)
    have hlog_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        Real.log ((M_n + 1 : ℕ) : ℝ) - Real.log ((m₀ + 1 : ℕ) : ℝ) := by
      have hM_log : (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 2 ≤ Real.log ((M_n + 1 : ℕ) : ℝ) :=
        (by rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' two_ne_zero, Real.log_sqrt hn_pos.le]
            ring : (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 2 =
          Real.log (Real.sqrt (n : ℝ) / 2)).trans_le
          (Real.log_le_log (div_pos (Real.sqrt_pos.mpr hn_pos) two_pos)
            (by simpa [M_n] using (Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / 2)).le))
      have hm_log : 4 * (Real.log 2 + Real.log ((m₀ + 1 : ℕ) : ℝ)) ≤ Real.log (n : ℝ) :=
        (by push_cast; rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity)]
            push_cast; ring :
          4 * (Real.log 2 + Real.log ((m₀ + 1 : ℕ) : ℝ)) =
            Real.log (((2 * (m₀ + 1)) ^ 4 : ℕ) : ℝ)).trans_le
          (Real.log_le_log (by positivity) (by
            exact_mod_cast (Nat.pow_le_pow_left (by omega) 4).trans hn_pow4))
      linarith
    have hn_comb : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
    rw [nesterovAverageRate_of_eq heq]
    exact ((by rw [← hn_comb]; ring :
      (c_blk / 4) * ((n : ℝ) ^ (-3 : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) ^ (-2 : ℝ) * (c_blk * (n : ℝ)⁻¹ * ((1 / 4 : ℝ) * Real.log (n : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog_ge.trans hharm_ge)
        (by positivity)) (Real.rpow_nonneg hn_pos.le _))).trans
      (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hn_pos.le _))
  · obtain ⟨m₀, c_blk, N_b, hm₀1, hc_blk, hN_b, hsum_blk⟩ :=
      exists_sum_cos_blocks_le_nesCoreIntegrand (p := p) hτ (by linarith)
    let s : ℝ := 2 * p - 2
    let μ_s : ℝ := min ((1 / 4 : ℝ) ^ s) ((1 / 2 : ℝ) ^ s)
    have hμ_s : 0 < μ_s := lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨c_blk * μ_s / 8, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max N_b (max 256 ((4 * m₀) ^ 2)))] with n hn
    have hn_b : N_b ≤ n := (le_max_left _ _).trans hn
    have hn_256 : 256 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn_4m : (4 * m₀) ^ 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_16 : (16 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
        (by rw [show (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) by norm_num]; exact_mod_cast hn_256))
    let L_n : ℕ := ⌈Real.sqrt (n : ℝ) / 4⌉₊; let M_n : ℕ := ⌊Real.sqrt (n : ℝ) / 2⌋₊
    have hm₀_le_L : m₀ ≤ L_n := by
      have h1 : ((4 * m₀ : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn_4m))
      have h2 : ((4 * m₀ : ℕ) : ℝ) = 4 * (m₀ : ℝ) := by push_cast; ring
      exact_mod_cast (by linarith : (m₀ : ℝ) ≤ Real.sqrt (n : ℝ) / 4).trans (Nat.le_ceil _)
    have hL_lt : (L_n : ℝ) < Real.sqrt (n : ℝ) / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM_gt : Real.sqrt (n : ℝ) / 2 < (M_n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hL_le_M : L_n ≤ M_n := by exact_mod_cast (show (L_n : ℝ) ≤ M_n by linarith)
    have hK'_ge : (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((M_n - L_n : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Nat.cast_sub hL_le_M]; linarith
    have hsum := hsum_blk n hn_b L_n hm₀_le_L hL_le_M
    have hterm : ∀ k ∈ Finset.range (M_n - L_n),
        μ_s * (n : ℝ) ^ (p - 1) ≤ ((L_n + k + 1 : ℕ) : ℝ) ^ s := fun k hk ↦ by
      have hkK : k < M_n - L_n := Finset.mem_range.mp hk
      have hy_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((L_n + k + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow,
          show (1 / 4 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / 4 by ring]
        exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right L_n (k + 1))
      have hy_hi : ((L_n + k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow,
          show (1 / 2 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / 2 by ring]
        exact (by exact_mod_cast (by omega : L_n + k + 1 ≤ M_n) :
          ((L_n + k + 1 : ℕ) : ℝ) ≤ M_n).trans (Nat.floor_le (by positivity))
      have hnp : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ s = (n : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; dsimp [s]; ring
      rcases le_or_gt 0 s with hs | hs
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)).trans
          (by rw [← hnp, ← Real.mul_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) hy_lo hs)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)).trans
          (by rw [← hnp, ← Real.mul_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hy_hi hs.le)
    have hn_comb : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 * p) * (n : ℝ) ^ (1 / 2 : ℝ) *
        (n : ℝ) ^ (p - 1) = (n : ℝ) ^ (-(p + 5 / 2)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [nesterovAverageRate_of_gt hgt]
    exact ((by rw [← hn_comb]; ring :
      (c_blk * μ_s / 8) * (n : ℝ) ^ (-(p + 5 / 2)) =
        (n : ℝ) ^ (-2 : ℝ) * (c_blk * (n : ℝ) ^ (-2 * p) *
          (((1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (μ_s * (n : ℝ) ^ (p - 1))))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hK'_ge (by positivity)).trans
          (by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm))
        (by positivity)) (Real.rpow_nonneg hn_pos.le _))).trans
      (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hn_pos.le _))

/-- Two-sided sandwich for the Nesterov polynomial moment against `betaSpectralDist L τ ξ`. -/
theorem exists_betaSpectralDist_nesterovPoly_sandwich {L τ ξ : ℝ} (hL : 0 < L)
    (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ t : ℕ in atTop,
      c₀ * nesterovAverageRate ξ l t ≤
        (∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ l
          ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) ∧
      (∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ l
          ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) ≤
        C₀ * nesterovAverageRate ξ l t := by
  let p : ℝ := ξ + (l : ℝ)
  have hp : -1 < p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨c_lo, hc_lo, h_lo⟩ := integral_nesCoreIntegrand_lower hτ hξ l
  obtain ⟨C_hi, hC_hi, h_hi⟩ := integral_nesCoreIntegrand_upper hτ hξ l
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_lo.and (h_hi.and (eventually_ge_atTop 2)))
  let κ : ℝ := 2 * L ^ l / _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)
  have hκ : 0 < κ := div_pos (mul_pos two_pos (pow_pos hL l))
    (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith))
  let m₂ : ℝ := min 1 ((2 : ℝ) ^ p); let M₂ : ℝ := max 1 ((2 : ℝ) ^ p)
  have hm₂ : 0 < m₂ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hM₂ : 0 < M₂ := lt_max_of_lt_left zero_lt_one
  let M_r : ℝ := (2 : ℝ) ^ (max (2 * (ξ + (l : ℝ) + 1)) (max 3 (ξ + (l : ℝ) + 5 / 2)))
  have hM_r : 0 < M_r := Real.rpow_pos_of_pos two_pos _
  refine ⟨κ * m₂ * c_lo / 8, κ * M₂ * C_hi * M_r, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with t ht
  let n : ℕ := t - 1
  have ht_eq : t = n + 1 := by omega
  obtain ⟨hlo_n, hhi_n, hn2⟩ := hN₀ (t - 1) (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hr_lo, hr_hi⟩ := nesterovAverageRate_succ_sandwich hξ l hn2
  obtain ⟨hsq_lo, hsq_hi⟩ := nesSqIntegrand_sandwich (q := 2 * (n : ℝ) + 5 + 2 * τ) (p := p)
    (by linarith) hp n 0 1 le_rfl zero_le_one le_rfl
  have hcore_nn : 0 ≤ ∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r :=
    intervalIntegral.integral_nonneg zero_le_one fun _ hr ↦ nesCoreIntegrand_nonneg n hr.1 hr.2
  have ht2_hi : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (sq_pos_of_pos hn_pos)
      (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_succ n) 2)
  have ht2_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (-2 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ = ((2 * (n : ℝ)) ^ 2)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (by push_cast; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]) 2)
  rw [ht_eq, integral_betaSpectralDist_nesterovPoly_sq_mul_pow_eq hL hτ hξ l (by omega),
    Nat.add_sub_cancel,
    show 2 * (((n + 1 : ℕ) : ℝ)) + 3 + 2 * τ = 2 * (n : ℝ) + 5 + 2 * τ by push_cast; ring,
    show 2 * L ^ l / (_root_.ProbabilityTheory.beta (ξ + 1) (τ + 1) * (((n + 1 : ℕ) : ℝ)) ^ 2) =
      κ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by dsimp [κ]; ring]
  change _ ≤ κ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (∫ r in (0 : ℝ)..1, nesSqIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ∧
    κ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (∫ r in (0 : ℝ)..1, nesSqIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤ _
  refine ⟨?_, ?_⟩
  · exact (((by ring : κ * m₂ * c_lo / 8 * nesterovAverageRate ξ l (n + 1) =
        (κ * m₂ / 4) * (c_lo * ((1 / 2 : ℝ) * nesterovAverageRate ξ l (n + 1)))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_lo hc_lo.le) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left hlo_n (by positivity)).trans_eq (by ring))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ht2_lo hκ.le) hsq_lo
        (mul_nonneg hm₂.le hcore_nn) (by positivity))
  · have h_step1 : κ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (∫ r in (0 : ℝ)..1, nesSqIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r) ≤
        κ * M₂ * ((n : ℝ) ^ (-2 : ℝ) *
          (∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r)) := by
      have h_mul := mul_le_mul (mul_le_mul_of_nonneg_left ht2_hi hκ.le) hsq_hi
        ((mul_nonneg hm₂.le hcore_nn).trans hsq_lo) (by positivity)
      exact h_mul.trans_eq (by ring)
    have h_step2 : κ * M₂ * ((n : ℝ) ^ (-2 : ℝ) *
        (∫ r in (0 : ℝ)..1, nesCoreIntegrand (2 * (n : ℝ) + 5 + 2 * τ) p n r)) ≤
        κ * M₂ * C_hi * nesterovAverageRate ξ l n :=
      (mul_le_mul_of_nonneg_left hhi_n (by positivity)).trans_eq (by ring)
    have h_step3 : κ * M₂ * C_hi * nesterovAverageRate ξ l n ≤
        κ * M₂ * C_hi * M_r * nesterovAverageRate ξ l (n + 1) :=
      (mul_le_mul_of_nonneg_left hr_hi (by positivity)).trans_eq (by dsimp [M_r]; ring)
    exact (h_step1.trans h_step2).trans h_step3

end Optimization

end Papers.arxiv_2206_09901

end
