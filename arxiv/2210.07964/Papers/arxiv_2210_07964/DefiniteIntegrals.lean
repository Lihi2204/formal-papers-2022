module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.TrigBeta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2210_07964.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Trigonometric–Beta, Quadratic Trigonometric, and Radial Definite Integrals

This module formalizes the trigonometric Beta integral (Eq. `D12.1000`), the full-period quadratic
trigonometric power integrals (Theorems 2.1 and 2.2), and the radial binomial-quotient power
integral (Theorem 2.3, together with its logarithmic boundary evaluation at the excluded simple
pole `s = -1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.trig_beta_integral_complex` and `trig_beta_integral_real`: Euler's
  trigonometric Beta integral on `[0, π / 2]` (Eq. `D12.1000`).
* `Papers.arxiv_2210_07964.theorem_2_1_complex`, `theorem_2_1_real`, `theorem_2_1_arg_bounds`:
  quadratic trigonometric power integral for `0 < lam ≤ σ` (Theorem 2.1).
* `Papers.arxiv_2210_07964.theorem_2_2_complex`, `theorem_2_2_real`, `theorem_2_2_arg_bounds`:
  quadratic trigonometric power integral for `0 < σ ≤ lam` (Theorem 2.2).
* `Papers.arxiv_2210_07964.theorem_2_3_complex`, `theorem_2_3_real`,
  `theorem_2_3_real_frustumDiff`, `theorem_2_3_at_neg_one`: radial binomial-quotient power
  integral on `[β, γ] ⊂ (0, 1)` for non-resonant `s + 1 + n ≠ 0` (Theorem 2.3) and logarithmic
  boundary evaluation at `s = -1`.

## Source correspondence

Formalizes material from `Frustum.tex` (`arXiv:2210.07964v1`):

* Section `\label{IP}`, Eq. (`D12.1000`, L243): `trig_beta_integral_complex`,
  `trig_beta_integral_real`.
* Section `\label{T20.2}`:
  - Theorem 2.1 (`\label{TH1}`, L255–263): `theorem_2_1_complex`,
    `theorem_2_1_real`, `theorem_2_1_arg_bounds`.
  - Theorem 2.2 (`\label{TH2}`, L264–272): `theorem_2_2_complex`,
    `theorem_2_2_real`, `theorem_2_2_arg_bounds`.
  - Theorem 2.3 (`\label{TH3}`, L318–349): `theorem_2_3_complex`,
    `theorem_2_3_real`, `theorem_2_3_real_frustumDiff`, `theorem_2_3_at_neg_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07964

open Filter Finset MeasureTheory Polynomial Set
open scoped Interval Nat Real Topology

/-! ### 1. Auxiliary Algebraic and Analytic Helpers -/

private lemma ofReal_sq_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ w = (r : ℂ) ^ (2 * w) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne'
  rw [Complex.cpow_def_of_ne_zero hsq_ne, Complex.cpow_def_of_ne_zero hr_ne,
    ← Complex.ofReal_log (sq_nonneg r), Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← Complex.ofReal_log hr.le]
  congr 1
  ring

private lemma map_ascPochhammer_ofReal (k : ℕ) (u : ℝ) :
    (((ascPochhammer ℝ k).eval u : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (u : ℂ) := by
  change Complex.ofRealHom ((ascPochhammer ℝ k).eval u) = (ascPochhammer ℂ k).eval (u : ℂ)
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  rfl

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul]
  push_cast
  rw [map_ascPochhammer_ofReal n a, map_ascPochhammer_ofReal n b, map_ascPochhammer_ofReal n c]

private lemma intervalIntegral_neg_pi_pi_comp_sub_pi_div_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hf_per : ∀ θ : ℝ, f (θ - 2 * Real.pi) = f θ) :
    (∫ θ in (-Real.pi)..Real.pi, f (θ - Real.pi / 2)) = ∫ θ in (-Real.pi)..Real.pi, f θ := by
  have hcomp : (∫ θ in (-Real.pi)..Real.pi, f (θ - Real.pi / 2)) =
      ∫ u in (-Real.pi - Real.pi / 2)..(Real.pi - Real.pi / 2), f u :=
    intervalIntegral.integral_comp_sub_right f (Real.pi / 2)
  have hshift : (∫ v in (Real.pi / 2)..Real.pi, f v) =
      ∫ u in (-Real.pi - Real.pi / 2)..(-Real.pi), f u := by
    have h : (∫ v in (Real.pi / 2)..Real.pi, f (v - 2 * Real.pi)) =
        ∫ u in (Real.pi / 2 - 2 * Real.pi)..(Real.pi - 2 * Real.pi), f u :=
      intervalIntegral.integral_comp_sub_right f (2 * Real.pi)
    have hcongr : (∫ v in (Real.pi / 2)..Real.pi, f (v - 2 * Real.pi)) =
        ∫ v in (Real.pi / 2)..Real.pi, f v :=
      intervalIntegral.integral_congr fun v _ ↦ hf_per v
    rw [hcongr] at h
    rw [h, show Real.pi / 2 - 2 * Real.pi = -Real.pi - Real.pi / 2 by ring,
      show Real.pi - 2 * Real.pi = -Real.pi by ring]
  have h1 := hf_int (-Real.pi - Real.pi / 2) (-Real.pi)
  have h2 := hf_int (-Real.pi) (Real.pi - Real.pi / 2)
  have h3 := hf_int (-Real.pi) (Real.pi / 2)
  have h4 := hf_int (Real.pi / 2) Real.pi
  rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hshift,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, add_comm,
    intervalIntegral.integral_add_adjacent_intervals h3 h4]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ * r ^ n) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a 1 1
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a 1 1).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hr_norm)
  refine ((ordinaryHypergeometricSeries ℂ a 1 1).summable_norm_apply hmem).congr fun n ↦ ?_
  simp only [ordinaryHypergeometricSeries_apply_eq, ascPochhammer_eval_one, smul_eq_mul,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_div, norm_inv]
  have hn_ne : ‖(n ! : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  field_simp [hn_ne]

private lemma hasSum_ordinaryHypergeometric_complex (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries ℂ a b c).hasSum hmem

/-! ### 2. Trigonometric Beta Integral (Eq. `D12.1000`) -/

/-- Complex Euler trigonometric Beta integral on `[0, π / 2]` for `-1 < α.re` and `-1 < β.re`
(Eq. `D12.1000`, `Frustum.tex:243`). -/
theorem trig_beta_integral_complex {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β =
      Complex.Gamma ((α + 1) / 2) * Complex.Gamma ((β + 1) / 2) /
        (2 * Complex.Gamma ((α + β + 2) / 2)) :=
  Complex.integral_sin_cpow_mul_cos_cpow hα hβ

/-- Real Euler trigonometric Beta integral on `[0, π / 2]` for `-1 < α` and `-1 < β`
(Eq. `D12.1000`, `Frustum.tex:243`). -/
theorem trig_beta_integral_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ α * Real.cos θ ^ β =
      Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2) /
        (2 * Real.Gamma ((α + β + 2) / 2)) :=
  Real.integral_sin_rpow_mul_cos_rpow hα hβ

/-! ### 3. Quadratic Trigonometric Power Integrals (Theorems 2.1 and 2.2) -/

private lemma integral_cos_sq_div_add_sin_sq_div_rpow_of_cpow (s : ℝ) {σ lam a b : ℝ}
    (hb : 0 < b)
    (hC : (∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ (s : ℂ)) =
      2 * (Real.pi : ℂ) * (a : ℂ) / (b : ℂ) ^ (1 + 2 * (s : ℂ)) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + (s : ℂ)) 1
          (1 - (a : ℂ) ^ 2 / (b : ℂ) ^ 2)) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ ^ 2 / σ ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s =
      2 * Real.pi * a / b ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - a ^ 2 / b ^ 2) := by
  have hint : (∫ θ in (-Real.pi)..Real.pi,
        (((Real.cos θ ^ 2 / σ ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s : ℝ) : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ (s : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [intervalIntegral.integral_ofReal] at hint
  rw [← hint] at hC
  have hrhs : 2 * (Real.pi : ℂ) * (a : ℂ) / (b : ℂ) ^ (1 + 2 * (s : ℂ)) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + (s : ℂ)) 1
          (1 - (a : ℂ) ^ 2 / (b : ℂ) ^ 2) =
      ((2 * Real.pi * a / b ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - a ^ 2 / b ^ 2) : ℝ) : ℂ) := by
    have h2f1 := ofReal_ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - a ^ 2 / b ^ 2)
    push_cast
    rw [Complex.ofReal_cpow hb.le]
    push_cast at h2f1 ⊢
    rw [← h2f1]
  rw [hrhs] at hC
  exact Complex.ofReal_injective hC

/-- Complex quadratic trigonometric power integral for `0 < lam ≤ σ`
(Theorem 2.1, Eq. `G12.10`, `Frustum.tex:255–263`). -/
theorem theorem_2_1_complex (s : ℂ) {σ lam : ℝ} (hlam : 0 < lam) (hlamσ : lam ≤ σ) :
    ∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s =
      2 * (Real.pi : ℂ) * (lam : ℂ) / (σ : ℂ) ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (1 - (lam : ℂ) ^ 2 / (σ : ℂ) ^ 2) := by
  have hσ : 0 < σ := hlam.trans_le hlamσ
  let x : ℝ := 1 - lam ^ 2 / σ ^ 2
  have hx_nonneg : 0 ≤ x :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hσ)).mpr (sq_le_sq' (by linarith) hlamσ))
  have hx_lt_one : x < 1 := sub_lt_self 1 (by positivity)
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
    exact hx_lt_one
  let c₀ : ℂ := ((lam ^ (-2 : ℝ) : ℝ) : ℂ) ^ s
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    c₀ * ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ) * (x : ℂ) ^ n) * (Real.cos θ : ℂ) ^ (2 * n)
  let B : ℕ → ℝ := fun n ↦
    ‖c₀‖ * (‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ‖F n θ‖ ≤ B n :=
    fun n ↦ Eventually.of_forall fun θ _ ↦ by
      dsimp only [F, B]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
      have hcos_le : |Real.cos θ| ^ (2 * n) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      calc ‖c₀‖ * (‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n) *
            |Real.cos θ| ^ (2 * n)
          ≤ ‖c₀‖ * (‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n) * 1 := by gcongr
        _ = ‖c₀‖ * (‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n) := by rw [mul_one]
  have h_summable_B : Summable B :=
    (summable_norm_ascPochhammer_div_factorial_mul_pow (-s) hx_nonneg hx_lt_one).mul_left ‖c₀‖
  have h_sum_B : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → Summable (fun n ↦ B n) :=
    Eventually.of_forall fun _ _ ↦ h_summable_B
  have h_int_B : IntervalIntegrable (fun _ ↦ ∑' n, B n) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi →
      HasSum (fun n ↦ F n θ)
        (((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s) :=
    Eventually.of_forall fun θ _ ↦ by
      have hquad : Real.cos θ ^ 2 / σ ^ 2 + Real.sin θ ^ 2 / lam ^ 2 =
          lam ^ (-2 : ℝ) * (1 - x * Real.cos θ ^ 2) := by
        have hlam2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
        have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
        rw [hlam2, hsin2]
        dsimp only [x]
        field_simp [hlam.ne', hσ.ne']
        ring
      have h1x_pos : 0 < 1 - x * Real.cos θ ^ 2 := by
        have hle : x * Real.cos θ ^ 2 ≤ x :=
          mul_le_of_le_one_right hx_nonneg (Real.cos_sq_le_one θ)
        linarith
      have hbase_eq : ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 +
            (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s =
          c₀ * (1 - ((x * Real.cos θ ^ 2 : ℝ) : ℂ)) ^ (-(-s)) := by
        have hcast : ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 +
              (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) =
            ((lam ^ (-2 : ℝ) : ℝ) : ℂ) * ((1 - x * Real.cos θ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← hquad]
          push_cast
          rfl
        rw [hcast, Complex.mul_cpow_ofReal_nonneg (by positivity) h1x_pos.le, neg_neg]
        dsimp only [c₀]
        push_cast
        rfl
      have hw_norm : ‖((x * Real.cos θ ^ 2 : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hx_nonneg (sq_nonneg _))]
        exact (mul_le_of_le_one_right hx_nonneg (Real.cos_sq_le_one θ)).trans_lt hx_lt_one
      rw [hbase_eq]
      refine ((Complex.hasSum_one_sub_cpow_neg (-s) hw_norm).mul_left c₀).congr_fun fun n ↦ ?_
      dsimp only [F]
      have hpow_eq : ((x * Real.cos θ ^ 2 : ℝ) : ℂ) ^ n =
          (x : ℂ) ^ n * (Real.cos θ : ℂ) ^ (2 * n) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, ← pow_mul]
      rw [hpow_eq]
      ring
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ B n) hF_meas h_bound h_sum_B h_int_B h_lim
  have hterm_int : ∀ n : ℕ, (∫ θ in (-Real.pi)..Real.pi, F n θ) =
      (2 * (Real.pi : ℂ) * c₀) *
        (ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (-s) 1 n * (x : ℂ) ^ n) := by
    intro n
    have hconst : (∫ θ in (-Real.pi)..Real.pi, F n θ) =
        c₀ * ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ) * (x : ℂ) ^ n) *
          ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) ^ (2 * n) := by
      simpa only [F] using intervalIntegral.integral_const_mul
        (c₀ * ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ) * (x : ℂ) ^ n))
        (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * n))
    have hcb : (Real.centralBinomHalf n : ℂ) =
        (ascPochhammer ℂ n).eval (1 / 2 : ℂ) / (n ! : ℂ) := by
      have hpoch := map_ascPochhammer_ofReal n (1 / 2 : ℝ)
      push_cast at hpoch
      rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial, Complex.ofReal_div,
        Complex.ofReal_natCast, hpoch]
    rw [hconst, Complex.integral_cos_pow_two_mul n, hcb]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn_ne]
  have h2f1 := (hasSum_ordinaryHypergeometric_complex (1 / 2 : ℂ) (-s) 1 hx_norm).mul_left
    (2 * (Real.pi : ℂ) * c₀)
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s) =
      2 * (Real.pi : ℂ) * c₀ * ordinaryHypergeometric (1 / 2 : ℂ) (-s) 1 (x : ℂ) :=
    hsum_int.unique (h2f1.congr_fun fun n ↦ hterm_int n)
  have heuler := Complex.ordinaryHypergeometric_euler_transform (1 / 2 : ℂ) (-s) (c := (1 : ℂ))
    (fun n ↦ by
      rw [add_comm]
      exact Nat.cast_add_one_ne_zero n) hx_norm
  rw [show (1 : ℂ) - 1 / 2 - -s = 1 / 2 + s by ring,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℂ) - -s = 1 + s by ring] at heuler
  rw [hint_eq, heuler]
  have hc₀_eq : c₀ = (lam : ℂ) ^ (-2 * s) := by
    dsimp only [c₀]
    rw [show lam ^ (-2 : ℝ) = (lam⁻¹) ^ 2 by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
          Real.rpow_natCast, inv_pow],
      ofReal_sq_cpow (inv_pos.mpr hlam) s, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hlam.le (2 * s), ← Complex.cpow_neg]
    congr 1
    ring
  have h1x_eq : (1 - (x : ℂ)) ^ (1 / 2 + s) =
      (lam : ℂ) ^ (1 + 2 * s) / (σ : ℂ) ^ (1 + 2 * s) := by
    have hsub : (1 - (x : ℂ)) = (((lam / σ) ^ 2 : ℝ) : ℂ) := by
      dsimp only [x]
      push_cast
      ring
    rw [hsub, ofReal_sq_cpow (div_pos hlam hσ) (1 / 2 + s),
      show 2 * (1 / 2 + s) = 1 + 2 * s by ring,
      show ((lam / σ : ℝ) : ℂ) = (lam : ℂ) * ((σ⁻¹ : ℝ) : ℂ) by
        rw [div_eq_mul_inv, Complex.ofReal_mul],
      Complex.mul_cpow_ofReal_nonneg hlam.le (inv_nonneg.mpr hσ.le), Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hσ.le (1 + 2 * s), div_eq_mul_inv]
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpow_mul : (lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s) = (lam : ℂ) := by
    rw [← Complex.cpow_add _ _ hlam_ne, show -2 * s + (1 + 2 * s) = 1 by ring, Complex.cpow_one]
  have hx_cast : (x : ℂ) = 1 - (lam : ℂ) ^ 2 / (σ : ℂ) ^ 2 := by
    dsimp only [x]
    push_cast
    rfl
  rw [hc₀_eq, h1x_eq, hx_cast]
  calc 2 * (Real.pi : ℂ) * (lam : ℂ) ^ (-2 * s) *
        ((lam : ℂ) ^ (1 + 2 * s) / (σ : ℂ) ^ (1 + 2 * s) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (1 - (lam : ℂ) ^ 2 / (σ : ℂ) ^ 2))
      = 2 * (Real.pi : ℂ) * ((lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s)) /
          (σ : ℂ) ^ (1 + 2 * s) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (1 - (lam : ℂ) ^ 2 / (σ : ℂ) ^ 2) := by
            ring
    _ = _ := by rw [hpow_mul]

/-- Real quadratic trigonometric power integral for `0 < lam ≤ σ`
(Theorem 2.1, Eq. `G12.10`, `Frustum.tex:255–263`). -/
theorem theorem_2_1_real (s : ℝ) {σ lam : ℝ} (hlam : 0 < lam) (hlamσ : lam ≤ σ) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ ^ 2 / σ ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s =
      2 * Real.pi * lam / σ ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - lam ^ 2 / σ ^ 2) :=
  integral_cos_sq_div_add_sin_sq_div_rpow_of_cpow s (hlam.trans_le hlamσ)
    (theorem_2_1_complex (s : ℂ) hlam hlamσ)

/-- Argument bounds `0 ≤ 1 - lam ^ 2 / σ ^ 2 < 1` when `0 < lam ≤ σ` (`Frustum.tex:262`). -/
theorem theorem_2_1_arg_bounds {σ lam : ℝ} (hlam : 0 < lam) (hlamσ : lam ≤ σ) :
    0 ≤ 1 - lam ^ 2 / σ ^ 2 ∧ 1 - lam ^ 2 / σ ^ 2 < 1 := by
  have hσ : 0 < σ := hlam.trans_le hlamσ
  refine ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hσ)).mpr ?_), sub_lt_self 1 (by positivity)⟩
  exact sq_le_sq' (by linarith) hlamσ

/-- Complex quadratic trigonometric power integral for `0 < σ ≤ lam`
(Theorem 2.2, Eq. `G12.10000`, `Frustum.tex:264–272`). -/
theorem theorem_2_2_complex (s : ℂ) {σ lam : ℝ} (hσ : 0 < σ) (hσlam : σ ≤ lam) :
    ∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s =
      2 * (Real.pi : ℂ) * (σ : ℂ) / (lam : ℂ) ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (1 - (σ : ℂ) ^ 2 / (lam : ℂ) ^ 2) := by
  have hlam : 0 < lam := hσ.trans_le hσlam
  let f : ℝ → ℂ := fun θ ↦
    ((Real.cos θ : ℂ) ^ 2 / (lam : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (σ : ℂ) ^ 2) ^ s
  have hf_cont : Continuous f := by
    refine Continuous.cpow (by fun_prop) continuous_const fun θ ↦ Or.inl ?_
    have hre : (((Real.cos θ : ℂ) ^ 2 / (lam : ℂ) ^ 2 +
        (Real.sin θ : ℂ) ^ 2 / (σ : ℂ) ^ 2)).re =
        Real.cos θ ^ 2 / lam ^ 2 + Real.sin θ ^ 2 / σ ^ 2 := by
      have hcast : ((Real.cos θ : ℂ) ^ 2 / (lam : ℂ) ^ 2 +
            (Real.sin θ : ℂ) ^ 2 / (σ : ℂ) ^ 2) =
          ((Real.cos θ ^ 2 / lam ^ 2 + Real.sin θ ^ 2 / σ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have h2 : Real.sin θ ^ 2 / lam ^ 2 ≤ Real.sin θ ^ 2 / σ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hσ) (sq_le_sq' (by linarith) hσlam)
    have h3 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) / lam ^ 2 ≤
        Real.cos θ ^ 2 / lam ^ 2 + Real.sin θ ^ 2 / σ ^ 2 := by
      rw [add_div]
      gcongr
    rw [Real.cos_sq_add_sin_sq] at h3
    exact lt_of_lt_of_le (by positivity) h3
  have hf_per : ∀ θ : ℝ, f (θ - 2 * Real.pi) = f θ := fun θ ↦ by
    dsimp only [f]
    rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hshift := intervalIntegral_neg_pi_pi_comp_sub_pi_div_two f
    (fun a b ↦ hf_cont.intervalIntegrable a b) hf_per
  have hswap : (fun θ : ℝ ↦ f (θ - Real.pi / 2)) = fun θ : ℝ ↦
      ((Real.cos θ : ℂ) ^ 2 / (σ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 / (lam : ℂ) ^ 2) ^ s := by
    ext θ
    dsimp only [f]
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    push_cast
    rw [neg_sq, add_comm]
  rw [← hswap, hshift]
  exact theorem_2_1_complex s hσ hσlam

/-- Real quadratic trigonometric power integral for `0 < σ ≤ lam`
(Theorem 2.2, Eq. `G12.10000`, `Frustum.tex:264–272`). -/
theorem theorem_2_2_real (s : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hσlam : σ ≤ lam) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ ^ 2 / σ ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s =
      2 * Real.pi * σ / lam ^ (1 + 2 * s) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - σ ^ 2 / lam ^ 2) :=
  integral_cos_sq_div_add_sin_sq_div_rpow_of_cpow s (hσ.trans_le hσlam)
    (theorem_2_2_complex (s : ℂ) hσ hσlam)

/-- Argument bounds `0 ≤ 1 - σ ^ 2 / lam ^ 2 < 1` when `0 < σ ≤ lam` (`Frustum.tex:271`). -/
theorem theorem_2_2_arg_bounds {σ lam : ℝ} (hσ : 0 < σ) (hσlam : σ ≤ lam) :
    0 ≤ 1 - σ ^ 2 / lam ^ 2 ∧ 1 - σ ^ 2 / lam ^ 2 < 1 :=
  theorem_2_1_arg_bounds hσ hσlam

/-! ### 4. Radial Binomial-Quotient Power Integral (Theorem 2.3) -/

private lemma ascPochhammer_one_add_div_two_add {K : Type*} [Field K] {s : K}
    (hs : ∀ n : ℕ, s + 1 + n ≠ 0) (p : ℕ) :
    (ascPochhammer K p).eval (1 + s) / (ascPochhammer K p).eval (2 + s) =
      (1 + s) / (s + 1 + p) := by
  induction p with
  | zero =>
    have hs0 : s + 1 ≠ 0 := by simpa using hs 0
    rw [ascPochhammer_zero, eval_one, eval_one, div_one, Nat.cast_zero, add_zero, add_comm,
      div_self hs0]
  | succ p ih =>
    have hsp : s + 1 + (p : K) ≠ 0 := hs p
    have hsp1 : s + 1 + ((p + 1 : ℕ) : K) ≠ 0 := hs (p + 1)
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← div_mul_div_comm, ih]
    have h1 : (1 + s + (p : K)) = s + 1 + (p : K) := by ring
    have h2 : (2 + s + (p : K)) = s + 1 + ((p + 1 : ℕ) : K) := by push_cast; ring
    rw [h1, h2]
    field_simp [hsp, hsp1]

/-- Complex radial binomial-quotient power integral on `β..γ` for `0 < β < γ < 1` and
non-resonant exponent `s + 1 + n ≠ 0` (Theorem 2.3, Eq. `p12.1000`, `Frustum.tex:318–349`). -/
theorem theorem_2_3_complex (s : ℂ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1)
    (hs : ∀ n : ℕ, s + 1 + n ≠ 0) :
    ∫ r in β..γ, (r : ℂ) ^ (2 * s + 1) / (1 - (r : ℂ) ^ 2) ^ s =
      (γ : ℂ) ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) ((γ : ℂ) ^ 2) -
        (β : ℂ) ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) ((β : ℂ) ^ 2) := by
  have hγ_pos : 0 < γ := hβ.trans hβγ
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt : γ ^ 2 < 1 := sq_lt_one_iff₀ hγ_pos.le |>.mpr hγ
  have hβ2_lt : β ^ 2 < 1 := sq_lt_one_iff₀ hβ.le |>.mpr (hβγ.trans hγ)
  have hγ2_norm : ‖((γ : ℂ) ^ 2)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos]
    exact hγ2_lt
  have hβ2_norm : ‖((β : ℂ) ^ 2)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
    exact hβ2_lt
  let M : ℝ := max (β ^ (2 * s.re + 1)) 1
  let F : ℕ → ℝ → ℂ := fun p r ↦
    (ascPochhammer ℂ p).eval s / (p ! : ℂ) * (r : ℂ) ^ (2 * s + 2 * (p : ℂ) + 1)
  let B : ℕ → ℝ := fun p ↦
    M * (‖(ascPochhammer ℂ p).eval s / (p ! : ℂ)‖ * (γ ^ 2) ^ p)
  have hF_meas : ∀ p : ℕ, AEStronglyMeasurable (F p) (volume.restrict (Ι β γ)) := fun p ↦ by
    have hcontOn : ContinuousOn (F p) (Icc β γ) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
        fun r hr ↦ Or.inl ?_
      rw [Complex.ofReal_re]
      exact lt_of_lt_of_le hβ hr.1
    rw [uIoc_of_le hβγ.le]
    exact (hcontOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ p : ℕ, ∀ᵐ r ∂volume, r ∈ Ι β γ → ‖F p r‖ ≤ B p := fun p ↦
    Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hβγ.le, Set.mem_Ioc] at hr
      have hr_pos : 0 < r := hβ.trans hr.1
      have hr_le1 : r ≤ 1 := hr.2.trans hγ.le
      have hr_pow_le : r ^ (2 * s.re + 1) ≤ M := by
        by_cases hexp : 0 ≤ 2 * s.re + 1
        · exact (Real.rpow_le_one hr_pos.le hr_le1 hexp).trans (le_max_right _ _)
        · push Not at hexp
          exact (Real.rpow_le_rpow_of_nonpos hβ hr.1.le hexp.le).trans (le_max_left _ _)
      have hr_norm : ‖(r : ℂ) ^ (2 * s + 2 * (p : ℂ) + 1)‖ =
          r ^ (2 * s.re + 1) * (r ^ 2) ^ p := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]
        have hre : (2 * s + 2 * (p : ℂ) + 1).re = (2 * s.re + 1) + ((2 * p : ℕ) : ℝ) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
            sub_zero, Complex.natCast_re, Complex.one_re]
          push_cast
          ring
        rw [hre, Real.rpow_add hr_pos, Real.rpow_natCast, pow_mul]
      have hr2_le : (r ^ 2) ^ p ≤ (γ ^ 2) ^ p :=
        pow_le_pow_left₀ (sq_nonneg r) (sq_le_sq' (by linarith) hr.2) p
      dsimp only [F, B]
      rw [norm_mul, hr_norm]
      calc ‖(ascPochhammer ℂ p).eval s / (p ! : ℂ)‖ * (r ^ (2 * s.re + 1) * (r ^ 2) ^ p)
          ≤ ‖(ascPochhammer ℂ p).eval s / (p ! : ℂ)‖ * (M * (γ ^ 2) ^ p) := by gcongr
        _ = M * (‖(ascPochhammer ℂ p).eval s / (p ! : ℂ)‖ * (γ ^ 2) ^ p) := by ring
  have h_summable_B : Summable B :=
    (summable_norm_ascPochhammer_div_factorial_mul_pow s hγ2_nn hγ2_lt).mul_left M
  have h_sum_B : ∀ᵐ r ∂volume, r ∈ Ι β γ → Summable (fun p ↦ B p) :=
    Eventually.of_forall fun _ _ ↦ h_summable_B
  have h_int_B : IntervalIntegrable (fun _ ↦ ∑' p, B p) volume β γ :=
    intervalIntegrable_const
  have h_lim : ∀ᵐ r ∂volume, r ∈ Ι β γ →
      HasSum (fun p ↦ F p r) ((r : ℂ) ^ (2 * s + 1) / (1 - (r : ℂ) ^ 2) ^ s) :=
    Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hβγ.le, Set.mem_Ioc] at hr
      have hr_pos : 0 < r := hβ.trans hr.1
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hr_lt1 : r < 1 := lt_of_le_of_lt hr.2 hγ
      have hr2_norm : ‖((r : ℂ) ^ 2)‖ < 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact sq_lt_one_iff₀ hr_pos.le |>.mpr hr_lt1
      rw [div_eq_mul_inv, ← Complex.cpow_neg]
      refine ((Complex.hasSum_one_sub_cpow_neg s hr2_norm).mul_left
        ((r : ℂ) ^ (2 * s + 1))).congr_fun fun p ↦ ?_
      dsimp only [F]
      have hpow_r : (r : ℂ) ^ (2 * s + 1) * ((r : ℂ) ^ 2) ^ p =
          (r : ℂ) ^ (2 * s + 2 * (p : ℂ) + 1) := by
        rw [← pow_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hr_ne]
        congr 1
        push_cast
        ring
      calc (ascPochhammer ℂ p).eval s / (p ! : ℂ) * (r : ℂ) ^ (2 * s + 2 * (p : ℂ) + 1)
          = (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
              ((r : ℂ) ^ (2 * s + 1) * ((r : ℂ) ^ 2) ^ p) := by rw [hpow_r]
        _ = (r : ℂ) ^ (2 * s + 1) *
              ((ascPochhammer ℂ p).eval s / (p ! : ℂ) * ((r : ℂ) ^ 2) ^ p) := by ring
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun p _ ↦ B p) hF_meas h_bound h_sum_B h_int_B h_lim
  have h0_not_mem : (0 : ℝ) ∉ [[β, γ]] := by
    rw [uIcc_of_le hβγ.le, Set.mem_Icc]
    rintro ⟨h0β, _⟩
    linarith
  have hs1_ne : (1 + s) ≠ 0 := by simpa [add_comm] using hs 0
  have hterm_int : ∀ p : ℕ, (∫ r in β..γ, F p r) =
      ((γ : ℂ) ^ (2 + 2 * s) / (2 * (1 + s))) *
          (ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p * ((γ : ℂ) ^ 2) ^ p) -
        ((β : ℂ) ^ (2 + 2 * s) / (2 * (1 + s))) *
          (ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p * ((β : ℂ) ^ 2) ^ p) := by
    intro p
    have hsp_ne : s + 1 + (p : ℂ) ≠ 0 := hs p
    have hexp_ne : (2 * s + 2 * (p : ℂ) + 1) ≠ -1 := by
      intro h
      have h0 : 2 * (s + 1 + (p : ℂ)) = 0 := by linear_combination h
      exact (mul_ne_zero two_ne_zero hsp_ne) h0
    have hint_p := integral_cpow (a := β) (b := γ) (r := 2 * s + 2 * (p : ℂ) + 1)
      (Or.inr ⟨hexp_ne, h0_not_mem⟩)
    have hpow_split : ∀ {u : ℝ}, 0 < u →
        (u : ℂ) ^ (2 * s + 2 * (p : ℂ) + 1 + 1) =
          (u : ℂ) ^ (2 + 2 * s) * ((u : ℂ) ^ 2) ^ p := fun {u} hu ↦ by
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      rw [← pow_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu_ne]
      congr 1
      push_cast
      ring
    have hpoch_ratio := ascPochhammer_one_add_div_two_add hs p
    have hcoeff_eq : (ascPochhammer ℂ p).eval s / (p ! : ℂ) / (2 * (s + 1 + (p : ℂ))) =
        ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p / (2 * (1 + s)) := by
      have h1 : (1 : ℂ) / (2 * (s + 1 + (p : ℂ))) =
          ((ascPochhammer ℂ p).eval (1 + s) / (ascPochhammer ℂ p).eval (2 + s)) /
            (2 * (1 + s)) := by
        rw [hpoch_ratio]
        field_simp [hs1_ne, hsp_ne]
      calc (ascPochhammer ℂ p).eval s / (p ! : ℂ) / (2 * (s + 1 + (p : ℂ)))
          = ((ascPochhammer ℂ p).eval s / (p ! : ℂ)) * (1 / (2 * (s + 1 + (p : ℂ)))) := by ring
        _ = ((ascPochhammer ℂ p).eval s / (p ! : ℂ)) *
              (((ascPochhammer ℂ p).eval (1 + s) / (ascPochhammer ℂ p).eval (2 + s)) /
                (2 * (1 + s))) := by rw [h1]
        _ = ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p / (2 * (1 + s)) := by
            simp only [ordinaryHypergeometricCoefficient]
            ring
    have hdenom_eq : (2 * s + 2 * (p : ℂ) + 1 + 1) = 2 * (s + 1 + (p : ℂ)) := by ring
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, hint_p, hpow_split hγ_pos, hpow_split hβ, hdenom_eq]
    calc (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
          (((γ : ℂ) ^ (2 + 2 * s) * ((γ : ℂ) ^ 2) ^ p -
            (β : ℂ) ^ (2 + 2 * s) * ((β : ℂ) ^ 2) ^ p) / (2 * (s + 1 + (p : ℂ))))
        = ((ascPochhammer ℂ p).eval s / (p ! : ℂ) / (2 * (s + 1 + (p : ℂ)))) *
            ((γ : ℂ) ^ (2 + 2 * s) * ((γ : ℂ) ^ 2) ^ p) -
          ((ascPochhammer ℂ p).eval s / (p ! : ℂ) / (2 * (s + 1 + (p : ℂ)))) *
            ((β : ℂ) ^ (2 + 2 * s) * ((β : ℂ) ^ 2) ^ p) := by ring
      _ = (ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p / (2 * (1 + s))) *
            ((γ : ℂ) ^ (2 + 2 * s) * ((γ : ℂ) ^ 2) ^ p) -
          (ordinaryHypergeometricCoefficient s (1 + s) (2 + s) p / (2 * (1 + s))) *
            ((β : ℂ) ^ (2 + 2 * s) * ((β : ℂ) ^ 2) ^ p) := by rw [hcoeff_eq]
      _ = _ := by ring
  have hsum_γ := (hasSum_ordinaryHypergeometric_complex s (1 + s) (2 + s) hγ2_norm).mul_left
    ((γ : ℂ) ^ (2 + 2 * s) / (2 * (1 + s)))
  have hsum_β := (hasSum_ordinaryHypergeometric_complex s (1 + s) (2 + s) hβ2_norm).mul_left
    ((β : ℂ) ^ (2 + 2 * s) / (2 * (1 + s)))
  have hsum_sub := hsum_γ.sub hsum_β
  exact hsum_int.unique (hsum_sub.congr_fun fun p ↦ hterm_int p)

/-- Real radial binomial-quotient power integral on `β..γ` for `0 < β < γ < 1` and
non-resonant exponent `s + 1 + n ≠ 0` (Theorem 2.3, Eq. `p12.1000`, `Frustum.tex:318–349`). -/
theorem theorem_2_3_real (s : ℝ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1)
    (hs : ∀ n : ℕ, s + 1 + n ≠ 0) :
    ∫ r in β..γ, r ^ (2 * s + 1) / (1 - r ^ 2) ^ s =
      γ ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) (γ ^ 2) -
        β ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) (β ^ 2) := by
  have hsC : ∀ n : ℕ, (s : ℂ) + 1 + n ≠ 0 := fun n ↦ by exact_mod_cast hs n
  have hC := theorem_2_3_complex (s : ℂ) hβ hβγ hγ hsC
  have hint : (∫ r in β..γ, ((r ^ (2 * s + 1) / (1 - r ^ 2) ^ s : ℝ) : ℂ)) =
      ∫ r in β..γ, (r : ℂ) ^ (2 * (s : ℂ) + 1) / (1 - (r : ℂ) ^ 2) ^ (s : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hβγ.le, Set.mem_Icc] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hβ hr.1
    have hr_lt1 : r < 1 := lt_of_le_of_lt hr.2 hγ
    have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [Complex.ofReal_div, Complex.ofReal_cpow hr_pos.le,
      show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow h1r2_nn]
    push_cast
    rfl
  rw [intervalIntegral.integral_ofReal] at hint
  rw [← hint] at hC
  have hγ_pos : 0 < γ := hβ.trans hβγ
  have hrhs : (γ : ℂ) ^ (2 + 2 * (s : ℂ)) / (2 * (1 + (s : ℂ))) *
          ordinaryHypergeometric (s : ℂ) (1 + (s : ℂ)) (2 + (s : ℂ)) ((γ : ℂ) ^ 2) -
        (β : ℂ) ^ (2 + 2 * (s : ℂ)) / (2 * (1 + (s : ℂ))) *
          ordinaryHypergeometric (s : ℂ) (1 + (s : ℂ)) (2 + (s : ℂ)) ((β : ℂ) ^ 2) =
      ((γ ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) (γ ^ 2) -
        β ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) (β ^ 2) : ℝ) : ℂ) := by
    have h2f1_γ := ofReal_ordinaryHypergeometric s (1 + s) (2 + s) (γ ^ 2)
    have h2f1_β := ofReal_ordinaryHypergeometric s (1 + s) (2 + s) (β ^ 2)
    push_cast
    rw [Complex.ofReal_cpow hγ_pos.le, Complex.ofReal_cpow hβ.le]
    push_cast at h2f1_γ h2f1_β ⊢
    rw [← h2f1_γ, ← h2f1_β]
  rw [hrhs] at hC
  exact Complex.ofReal_injective hC

/-- Real radial binomial-quotient power integral written using the frustum difference operator
`frustumDiff` (Theorem 2.3, Eq. `p12.1000`, `Frustum.tex:318–326`). -/
theorem theorem_2_3_real_frustumDiff (s : ℝ) {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ)
    (hγ : γ < 1) (hs : ∀ n : ℕ, s + 1 + n ≠ 0) :
    ∫ r in β..γ, r ^ (2 * s + 1) / (1 - r ^ 2) ^ s =
      frustumDiff
        (fun x : ℝ ↦ x ^ (2 + 2 * s) / (2 * (1 + s)) *
          ordinaryHypergeometric s (1 + s) (2 + s) (x ^ 2)) β γ := by
  rw [frustumDiff_apply, theorem_2_3_real s hβ hβγ hγ hs]

/-- Logarithmic evaluation of the radial integral of Theorem 2.3 at the excluded simple pole
`s = -1` for `0 < β < γ < 1`:
`∫ r in β..γ, r ^ (2 * (-1 : ℝ) + 1) / (1 - r ^ 2) ^ (-1 : ℝ) =`
`Real.log (γ / β) - (γ ^ 2 - β ^ 2) / 2`, which is strictly positive on `0 < β < γ < 1`. -/
theorem theorem_2_3_at_neg_one {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1) :
    (∫ r in β..γ, r ^ (2 * (-1 : ℝ) + 1) / (1 - r ^ 2) ^ (-1 : ℝ)) =
        Real.log (γ / β) - (γ ^ 2 - β ^ 2) / 2 ∧
      0 < Real.log (γ / β) - (γ ^ 2 - β ^ 2) / 2 := by
  have hγ_pos : 0 < γ := hβ.trans hβγ
  have h0_not_mem : (0 : ℝ) ∉ [[β, γ]] := by
    rw [uIcc_of_le hβγ.le, Set.mem_Icc]
    rintro ⟨h0β, _⟩
    linarith
  have hcongr : EqOn (fun r : ℝ ↦ r ^ (2 * (-1 : ℝ) + 1) / (1 - r ^ 2) ^ (-1 : ℝ))
      (fun r : ℝ ↦ r⁻¹ - r) [[β, γ]] := by
    intro r hr
    rw [uIcc_of_le hβγ.le, Set.mem_Icc] at hr
    have hr_pos : 0 < r := hβ.trans_le hr.1
    dsimp only
    rw [show 2 * (-1 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one, Real.rpow_neg_one, div_inv_eq_mul]
    field_simp [hr_pos.ne']
  have h_inv_int : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume β γ :=
    (continuousOn_inv₀.mono fun r hr ↦ fun h0 ↦ h0_not_mem (h0 ▸ hr)).intervalIntegrable
  have h_id_int : IntervalIntegrable (fun r : ℝ ↦ r) volume β γ :=
    continuous_id.intervalIntegrable β γ
  have heval : (∫ r in β..γ, r ^ (2 * (-1 : ℝ) + 1) / (1 - r ^ 2) ^ (-1 : ℝ)) =
      Real.log (γ / β) - (γ ^ 2 - β ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub h_inv_int h_id_int,
      integral_inv_of_pos hβ hγ_pos, integral_id]
  refine ⟨heval, ?_⟩
  rw [← heval, intervalIntegral.integral_congr hcongr]
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hc_pos : 0 < (1 - γ ^ 2) / γ := div_pos h1γ2 hγ_pos
  have hlb : ∀ r ∈ Icc β γ, (1 - γ ^ 2) / γ ≤ r⁻¹ - r := by
    intro r hr
    have hr_pos : 0 < r := hβ.trans_le hr.1
    have hinv : γ⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hr.2
    have h1 : γ⁻¹ - γ ≤ r⁻¹ - r := by linarith [hr.2]
    have h2 : (1 - γ ^ 2) / γ = γ⁻¹ - γ := by
      field_simp [hγ_pos.ne']
    linarith
  have hmono := intervalIntegral.integral_mono_on hβγ.le intervalIntegrable_const
    (h_inv_int.sub h_id_int) hlb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hpos_const : 0 < (γ - β) * ((1 - γ ^ 2) / γ) := mul_pos (sub_pos.mpr hβγ) hc_pos
  exact hpos_const.trans_le hmono

end Papers.arxiv_2210_07964

end
