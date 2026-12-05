module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density and distribution function of a strictly stable law in the vicinity of
   zero", arXiv:2210.06920 (v1), https://arxiv.org/abs/2210.06920, DOI:
   https://doi.org/10.3390/math10203861. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma
public import Papers.arxiv_2210_06920.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Gamma Integrals, Trigonometric Identities, and Stirling Ratio Asymptotics

Formalizes the analytic building blocks used throughout `arXiv:2210.06920v1`:

1. Bateman's oscillatory Gamma integral representation (`eq:Gamma_intRepr1`) for
   `∫_{0}^{∞} t^{γ - 1} exp(-c t e^{i β}) dt` when `γ > 0`, `c > 0`, and `|β| < π / 2`, together
   with its real-part specialization after multiplication by `i^n`.
2. The phase identity `Re(i^n exp(-i (π / 2) (n + 1) θ)) = sin((π / 2) (n + 1) (1 - θ))`.
3. The complex exponential Taylor remainder bound
   `‖exp(i y) - ∑_{n < N} (i y)^n / n!‖ ≤ |y|^N / N!`.
4. The Chebyshev sine polynomial expansion `eq:sin_na` (with corrected lower summation limit
   `k = 0`).
5. Stirling-based Gamma/factorial ratio limits (`eq:Stirling`) showing super-exponential decay
   for `α > 1` and super-exponential divergence for `0 < α < 1`, plus the uniform lower bound on
   consecutive sine phases `max |sin((π / 2)(n + 1)(1 - θ))| |sin((π / 2)(n + 2)(1 - θ))|`.

## Main declarations

* `Papers.arxiv_2210_06920.integral_rpow_mul_exp_neg_mul_exp_I_eq`,
  `Papers.arxiv_2210_06920.re_mul_I_pow_integral_rpow_mul_exp_neg_mul_exp_I_eq`:
  Bateman's oscillatory Gamma integral (`eq:Gamma_intRepr1`) and its real-part projection.
* `Papers.arxiv_2210_06920.re_I_pow_mul_exp_neg_I_mul_eq_sin`: phase identity reducing
  `Re(i^n exp(-i (π / 2) (n + 1) θ))` to `sin((π / 2) (n + 1) (1 - θ))`.
* `Papers.arxiv_2210_06920.norm_exp_I_mul_sub_sum_le`: uniform Taylor remainder bound for
  `exp(i y)`.
* `Papers.arxiv_2210_06920.sin_nat_mul_eq_sum`: Chebyshev polynomial representation of
  `sin((n + 1) φ)` (`eq:sin_na`).
* `Papers.arxiv_2210_06920.tendsto_gamma_div_factorial_mul_rpow_zero_of_one_lt_alpha`,
  `Papers.arxiv_2210_06920.tendsto_gamma_div_factorial_mul_pow_zero_of_one_lt_alpha`:
  convergence to `0` of the series remainder majorants for `1 < α`.
* `Papers.arxiv_2210_06920.tendsto_gamma_div_factorial_mul_rpow_atTop_of_lt_one`,
  `Papers.arxiv_2210_06920.tendsto_gamma_div_factorial_succ_mul_pow_atTop_of_lt_one`:
  divergence to `+∞` of the series coefficients for `0 < α < 1`.
* `Papers.arxiv_2210_06920.sin_pi_half_mul_one_sub_lower_bound`: positive uniform lower bound
  on consecutive sine factors for `-1 < θ < 1`.

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Eq. `\label{eq:Gamma_intRepr1}`: `integral_rpow_mul_exp_neg_mul_exp_I_eq`,
    `re_mul_I_pow_integral_rpow_mul_exp_neg_mul_exp_I_eq`.
  - Section 3 (p. 5): `re_I_pow_mul_exp_neg_I_mul_eq_sin`, `norm_exp_I_mul_sub_sum_le`.
  - Eq. `\label{eq:Stirling}`, Corollaries `\label{corol:gN0_a><1}` & `\label{corol:GN0_a><1}`:
    `tendsto_gamma_div_factorial_mul_rpow_zero_of_one_lt_alpha`,
    `tendsto_gamma_div_factorial_mul_pow_zero_of_one_lt_alpha`,
    `tendsto_gamma_div_factorial_mul_rpow_atTop_of_lt_one`,
    `tendsto_gamma_div_factorial_succ_mul_pow_atTop_of_lt_one`,
    `sin_pi_half_mul_one_sub_lower_bound`.
  - Eq. `\label{eq:sin_na}`: `sin_nat_mul_eq_sum`.

## Formalization Notes

* Eq. `\label{eq:sin_na}` in the source omits the `k = 0` term in the Chebyshev sine expansion;
  `sin_nat_mul_eq_sum` states the standard identity starting at `k = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2210_06920

/-! ### Bateman Oscillatory Gamma Integral (`eq:Gamma_intRepr1`) -/

/-- Bateman's oscillatory Gamma integral representation (`eq:Gamma_intRepr1`): for `0 < γ`,
`0 < c`, and `|β| < π / 2`,
`∫ t in Ioi 0, t^(γ - 1) * exp (-c * t * exp (i * β)) = Γ(γ) * c^(-γ) * exp (-i * γ * β)`. -/
theorem integral_rpow_mul_exp_neg_mul_exp_I_eq {γ c β : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hβ : |β| < π / 2) :
    (∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (-(c : ℂ) * (t : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) =
      (Real.Gamma γ : ℂ) * ((c ^ (-γ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((γ * β : ℝ) : ℂ)) := by
  let z : ℂ := (c : ℂ) * Complex.exp (Complex.I * (β : ℂ))
  have hz_eq : z = ((c * Real.cos β : ℝ) : ℂ) + ((c * Real.sin β : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    rw [mul_comm Complex.I (β : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hz_re : 0 < z.re := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
    exact mul_pos hc (Real.cos_pos_of_mem_Ioo (abs_lt.mp hβ))
  have hlog : Complex.log z = (Real.log c : ℂ) + Complex.I * (β : ℂ) := by
    have hexp : Complex.exp ((Real.log c : ℂ) + Complex.I * (β : ℂ)) = z := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]
    have hβ_bounds := abs_lt.mp hβ
    have him : ((Real.log c : ℂ) + Complex.I * (β : ℂ)).im = β := by simp
    rw [← hexp]
    exact Complex.log_exp (by rw [him]; linarith [pi_pos]) (by rw [him]; linarith [pi_pos])
  have hcongr :
      (∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) *
        Complex.exp (-(c : ℂ) * (t : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * ((t ^ (γ - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [z]
    rw [mul_comm ((t ^ (γ - 1) : ℝ) : ℂ)]
    congr 2
    ring
  rw [hcongr, Complex.integral_exp_neg_mul_rpow_eq hγ hz_re, hlog]
  have hpow : Complex.exp (-(γ : ℂ) * ((Real.log c : ℂ) + Complex.I * (β : ℂ))) =
      ((c ^ (-γ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((γ * β : ℝ) : ℂ)) := by
    have hsplit : -(γ : ℂ) * ((Real.log c : ℂ) + Complex.I * (β : ℂ)) =
        ((Real.log c * (-γ) : ℝ) : ℂ) + (-Complex.I * ((γ * β : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc]
  rw [hpow]
  ring

/-- Real-part specialization of Bateman's oscillatory Gamma integral after multiplication by `i^n`:
for `0 < γ`, `0 < c`, and `|β| < π / 2`,
`Re (i^n * ∫ t in Ioi 0, t^(γ - 1) * exp (-c * t * exp (i * β)))` equals
`Γ(γ) * c^(-γ) * Re (i^n * exp (-i * γ * β))`. -/
theorem re_mul_I_pow_integral_rpow_mul_exp_neg_mul_exp_I_eq {γ c β : ℝ} (n : ℕ)
    (hγ : 0 < γ) (hc : 0 < c) (hβ : |β| < π / 2) :
    (Complex.I ^ n * ∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (-(c : ℂ) * (t : ℂ) * Complex.exp (Complex.I * (β : ℂ)))).re =
      Real.Gamma γ * c ^ (-γ) *
        (Complex.I ^ n * Complex.exp (-Complex.I * ((γ * β : ℝ) : ℂ))).re := by
  rw [integral_rpow_mul_exp_neg_mul_exp_I_eq hγ hc hβ]
  have hrearr :
      Complex.I ^ n * ((Real.Gamma γ : ℂ) * ((c ^ (-γ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((γ * β : ℝ) : ℂ))) =
      ((Real.Gamma γ * c ^ (-γ) : ℝ) : ℂ) *
        (Complex.I ^ n * Complex.exp (-Complex.I * ((γ * β : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [hrearr]
  simp [Complex.mul_re]

/-! ### Phase Identity -/

/-- Phase identity for the series coefficients: for every `n : ℕ` and `θ : ℝ`,
`Re (i^n * exp (-i * (π / 2) * (n + 1) * θ)) = sin ((π / 2) * (n + 1) * (1 - θ))`. -/
theorem re_I_pow_mul_exp_neg_I_mul_eq_sin (n : ℕ) (θ : ℝ) :
    (Complex.I ^ n * Complex.exp (-Complex.I * ((π / 2 * (n + 1 : ℝ) * θ : ℝ) : ℂ))).re =
      Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
  have hI : Complex.I = Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hIn : Complex.I ^ n = Complex.exp ((n : ℂ) * (((π / 2 : ℝ) : ℂ) * Complex.I)) := by
    conv_lhs => rw [hI]
    rw [← Complex.exp_nat_mul]
  rw [hIn, ← Complex.exp_add]
  have hexp :
      (n : ℂ) * (((π / 2 : ℝ) : ℂ) * Complex.I) +
        (-Complex.I * ((π / 2 * (n + 1 : ℝ) * θ : ℝ) : ℂ)) =
      ((π / 2 * (n + 1 : ℝ) * (1 - θ) - π / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
  rw [← Real.cos_neg, show -(π / 2 * (n + 1 : ℝ) * (1 - θ) - π / 2) =
      π / 2 - π / 2 * (n + 1 : ℝ) * (1 - θ) by ring, Real.cos_pi_div_two_sub]

/-! ### Complex Exponential Taylor Remainder Bound -/

private noncomputable def expIRemainder (N : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (y : ℂ)) -
    ∑ n ∈ Finset.range N, (Complex.I * (y : ℂ)) ^ n / (n.factorial : ℂ)

private lemma expIRemainder_succ_zero (N : ℕ) : expIRemainder (N + 1) 0 = 0 := by
  simp [expIRemainder, Finset.sum_range_succ']

private lemma hasDerivAt_expIRemainder_succ (N : ℕ) (y : ℝ) :
    HasDerivAt (expIRemainder (N + 1)) (Complex.I * expIRemainder N y) y := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hsum_eq :
      (fun s : ℝ ↦ ∑ n ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ)) =
      fun s : ℝ ↦
        (∑ k ∈ Finset.range N,
          (Complex.I * (s : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ)) + 1 := by
    funext s
    rw [Finset.sum_range_succ']
    simp
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun s : ℝ ↦ (Complex.I * (s : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
        (Complex.I * ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))) y := by
    intro k _
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul Complex.I
    have hpow :
        HasDerivAt (fun s : ℝ ↦ (Complex.I * (s : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
          ((((k + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)) ^ k * Complex.I) /
            ((k + 1).factorial : ℂ)) y := by
      simpa [Nat.add_sub_cancel] using (h1.pow (k + 1)).div_const (((k + 1).factorial : ℂ))
    have hfac : (((k + 1).factorial : ℂ)) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    convert hpow using 1
    rw [hfac]
    field_simp [hk1, hfac_ne]
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ n ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.I * ∑ k ∈ Finset.range N, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) y := by
    rw [hsum_eq, Finset.mul_sum]
    simpa using (HasDerivAt.sum hterm).add_const (1 : ℂ)
  have hsub :
      HasDerivAt (expIRemainder (N + 1))
        (Complex.I * Complex.exp (Complex.I * (y : ℂ)) -
          Complex.I * ∑ k ∈ Finset.range N, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) y :=
    hexp.sub hsum
  simpa [expIRemainder, mul_sub] using hsub

private lemma continuous_expIRemainder (N : ℕ) : Continuous (expIRemainder N) := by
  unfold expIRemainder
  fun_prop

private lemma expIRemainder_succ_eq_integral (N : ℕ) (y : ℝ) :
    expIRemainder (N + 1) y = ∫ s in (0 : ℝ)..y, Complex.I * expIRemainder N s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_expIRemainder_succ N s)
    ((continuous_const.mul (continuous_expIRemainder N)).intervalIntegrable 0 y)
  rw [hftc, expIRemainder_succ_zero, sub_zero]

/-- Complex exponential Taylor remainder bound: for every `y : ℝ` and `N : ℕ`,
`‖exp (i * y) - ∑ n < N, (i * y)^n / n!‖ ≤ |y|^N / N!`. -/
theorem norm_exp_I_mul_sub_sum_le (y : ℝ) (N : ℕ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) -
      ∑ n ∈ Finset.range N, (Complex.I * (y : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤
      |y| ^ N / (N.factorial : ℝ) := by
  change ‖expIRemainder N y‖ ≤ |y| ^ N / (N.factorial : ℝ)
  induction N generalizing y with
  | zero =>
    have hnorm : ‖expIRemainder 0 y‖ = 1 := by
      simp only [expIRemainder, Finset.range_zero, Finset.sum_empty, sub_zero,
        mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I]
    simp [hnorm]
  | succ N ih =>
    rw [expIRemainder_succ_eq_integral]
    rcases le_total 0 y with hy | hy
    · have hle : ‖∫ s in (0 : ℝ)..y, Complex.I * expIRemainder N s‖ ≤
          ∫ s in (0 : ℝ)..y, s ^ N / (N.factorial : ℝ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hy ?_
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ N / (N.factorial : ℝ)).intervalIntegrable 0 y)
        filter_upwards with s hs
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (ih s).trans_eq (by rw [abs_of_nonneg hs.1.le])
      have hint : ∫ s in (0 : ℝ)..y, s ^ N / (N.factorial : ℝ) =
          y ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        have hder : ∀ s ∈ uIcc (0 : ℝ) y,
            HasDerivAt (fun t : ℝ ↦ t ^ (N + 1) / ((N + 1).factorial : ℝ))
              (s ^ N / (N.factorial : ℝ)) s := by
          intro s _
          have hpow :
              HasDerivAt (fun t : ℝ ↦ t ^ (N + 1) / ((N + 1).factorial : ℝ))
                (((N + 1 : ℕ) : ℝ) * s ^ N / ((N + 1).factorial : ℝ)) s := by
            simpa [Nat.add_sub_cancel] using
              (hasDerivAt_pow (N + 1) s).div_const (((N + 1).factorial : ℝ))
          have hfac : (((N + 1).factorial : ℝ)) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hN1 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
          have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
          convert hpow using 1
          rw [hfac]
          field_simp [hN1, hfac_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ N / (N.factorial : ℝ)).intervalIntegrable 0 y)]
        simp [zero_pow (Nat.succ_ne_zero N)]
      rw [abs_of_nonneg hy]
      exact hint ▸ hle
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hle : ‖∫ s in y..(0 : ℝ), Complex.I * expIRemainder N s‖ ≤
          ∫ s in y..(0 : ℝ), (-s) ^ N / (N.factorial : ℝ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hy ?_
          ((by fun_prop : Continuous fun s : ℝ ↦ (-s) ^ N / (N.factorial : ℝ)).intervalIntegrable
            y 0)
        filter_upwards with s hs
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (ih s).trans_eq (by rw [abs_of_nonpos hs.2])
      have hint : ∫ s in y..(0 : ℝ), (-s) ^ N / (N.factorial : ℝ) =
          (-y) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        have hder : ∀ s ∈ uIcc y (0 : ℝ),
            HasDerivAt (fun t : ℝ ↦ -((-t) ^ (N + 1) / ((N + 1).factorial : ℝ)))
              ((-s) ^ N / (N.factorial : ℝ)) s := by
          intro s _
          have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) s := (hasDerivAt_id s).neg
          have hpow :
              HasDerivAt (fun t : ℝ ↦ -((-t) ^ (N + 1) / ((N + 1).factorial : ℝ)))
                (-(((N + 1 : ℕ) : ℝ) * (-s) ^ N * (-1) / ((N + 1).factorial : ℝ))) s := by
            simpa [Nat.add_sub_cancel] using
              ((hneg.pow (N + 1)).div_const (((N + 1).factorial : ℝ))).fun_neg
          have hfac : (((N + 1).factorial : ℝ)) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hN1 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
          have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
          convert hpow using 1
          rw [hfac]
          field_simp [hN1, hfac_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous fun s : ℝ ↦ (-s) ^ N / (N.factorial : ℝ)).intervalIntegrable
            y 0)]
        simp [zero_pow (Nat.succ_ne_zero N)]
      rw [abs_of_nonpos hy]
      exact hint ▸ hle

/-! ### Chebyshev Sine Polynomial Identity (`eq:sin_na`) -/

private noncomputable def chebyshevUCoeff (n k : ℕ) : ℝ :=
  ((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))

private noncomputable def chebyshevUSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ k * chebyshevUCoeff n k * x ^ (n - 2 * k)

private lemma chebyshevUCoeff_zero (n : ℕ) : chebyshevUCoeff n 0 = 1 := by
  simp [chebyshevUCoeff, Nat.factorial_ne_zero]

private lemma chebyshevUCoeff_even_half (j : ℕ) :
    chebyshevUCoeff (2 * j) j = 1 := by
  have h1 : 2 * j - j = j := by omega
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp [chebyshevUCoeff, h1, hfac]

private lemma chebyshevUCoeff_pascal {m j : ℕ} (hj : 2 * j + 1 ≤ m) :
    chebyshevUCoeff (m + 2) (j + 1) =
      chebyshevUCoeff (m + 1) (j + 1) + chebyshevUCoeff m j := by
  have hsub1 : m + 2 - (j + 1) = (m - j) + 1 := by omega
  have hsub2 : m + 1 - (j + 1) = m - j := by omega
  have hsub3 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
  have hsub4 : m - 2 * j = (m + 1 - 2 * (j + 1)) + 1 := by omega
  dsimp only [chebyshevUCoeff]
  rw [hsub1, hsub2, hsub3]
  have hfac_mj : (((m - j) + 1).factorial : ℝ) =
      (((m - j) + 1 : ℕ) : ℝ) * ((m - j).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_j : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_2j : ((m - 2 * j).factorial : ℝ) =
      ((m - 2 * j : ℕ) : ℝ) * ((m + 1 - 2 * (j + 1)).factorial : ℝ) := by
    conv_lhs => rw [hsub4]
    rw [Nat.factorial_succ, Nat.cast_mul]
    congr 1
    exact congrArg Nat.cast hsub4.symm
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2j_ne : ((m - 2 * j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2j1_ne : ((m + 1 - 2 * (j + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_mj, hfac_j, hfac_2j]
  have hcast : (((m - j) + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + ((m - 2 * j : ℕ) : ℝ) := by
    exact_mod_cast (show (m - j) + 1 = (j + 1) + (m - 2 * j) by omega)
  rw [hcast]
  field_simp [hj1_ne, hj_ne, h2j_ne, h2j1_ne]
  ring

private lemma chebyshevUSum_recurrence (m : ℕ) (x : ℝ) :
    chebyshevUSum (m + 2) x = x * chebyshevUSum (m + 1) x - chebyshevUSum m x := by
  dsimp only [chebyshevUSum]
  have hdiv2 : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
  rw [hdiv2, Finset.sum_range_succ' _ (m / 2 + 1), Finset.sum_range_succ' _ ((m + 1) / 2),
    mul_add, Finset.mul_sum]
  simp only [pow_zero, one_mul, chebyshevUCoeff_zero, Nat.mul_zero, Nat.sub_zero]
  have hpow : x * x ^ (m + 1) = x ^ (m + 2) := (pow_succ' x (m + 1)).symm
  have hr : ∀ a b c : ℝ, a + b - c = b + (a - c) := fun _ _ _ ↦ by ring
  conv_lhs => rw [add_comm]
  rw [hpow, hr]
  congr 1
  have hpad :
      (∑ k ∈ Finset.range ((m + 1) / 2),
        x * ((-1 : ℝ) ^ (k + 1) * chebyshevUCoeff (m + 1) (k + 1) *
          x ^ (m + 1 - 2 * (k + 1)))) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        if k < (m + 1) / 2 then
          x * ((-1 : ℝ) ^ (k + 1) * chebyshevUCoeff (m + 1) (k + 1) *
            x ^ (m + 1 - 2 * (k + 1)))
        else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hpad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hpow_eq : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
  split_ifs with hlt
  · have hpow_eq' : (m + 1 - 2 * (j + 1)) + 1 = m - 2 * j := by omega
    have hxpow : x * ((-1 : ℝ) ^ (j + 1) * chebyshevUCoeff (m + 1) (j + 1) *
        x ^ (m + 1 - 2 * (j + 1))) =
        (-1 : ℝ) ^ (j + 1) * chebyshevUCoeff (m + 1) (j + 1) * x ^ (m - 2 * j) := by
      calc
        x * ((-1 : ℝ) ^ (j + 1) * chebyshevUCoeff (m + 1) (j + 1) *
            x ^ (m + 1 - 2 * (j + 1)))
            = (-1 : ℝ) ^ (j + 1) * chebyshevUCoeff (m + 1) (j + 1) *
                (x * x ^ (m + 1 - 2 * (j + 1))) := by ring
        _ = (-1 : ℝ) ^ (j + 1) * chebyshevUCoeff (m + 1) (j + 1) * x ^ (m - 2 * j) := by
              rw [← pow_succ', hpow_eq']
    rw [hpow_eq, hxpow, chebyshevUCoeff_pascal (by omega : 2 * j + 1 ≤ m), pow_succ']
    ring
  · have hm_eq : m = 2 * j := by omega
    subst hm_eq
    have hc1 : chebyshevUCoeff (2 * j + 2) (j + 1) = 1 := by
      simpa [Nat.mul_add] using chebyshevUCoeff_even_half (j + 1)
    have hc2 : chebyshevUCoeff (2 * j) j = 1 := chebyshevUCoeff_even_half j
    rw [hpow_eq, hc1, hc2, zero_sub, pow_succ']
    ring

private lemma sin_add_add_sin_sub (a b : ℝ) :
    Real.sin (a + b) + Real.sin (a - b) = 2 * Real.cos b * Real.sin a := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Chebyshev sine polynomial identity (`eq:sin_na`, starting at `k = 0`): for every `n : ℕ`
and `φ : ℝ`, `sin ((n + 1) * φ)` equals
`sin φ * ∑ k ≤ n / 2, (-1)^k * ((n - k)! / (k! * (n - 2k)!)) * (2 * cos φ)^(n - 2k)`. -/
theorem sin_nat_mul_eq_sum (n : ℕ) (φ : ℝ) :
    Real.sin ((n + 1 : ℝ) * φ) =
      Real.sin φ * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * (((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
          (2 * Real.cos φ) ^ (n - 2 * k) := by
  change Real.sin ((n + 1 : ℝ) * φ) = Real.sin φ * chebyshevUSum n (2 * Real.cos φ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [chebyshevUSum, chebyshevUCoeff_zero]
    · dsimp only [chebyshevUSum]
      have hdiv : (0 + 1 : ℕ) / 2 + 1 = 1 := rfl
      rw [hdiv, Finset.sum_range_one]
      simp only [pow_zero, one_mul, chebyshevUCoeff_zero, Nat.mul_zero, Nat.sub_zero, pow_one]
      have hlhs : (((0 + 1 : ℕ) : ℝ) + 1) * φ = 2 * φ := by norm_num
      rw [hlhs, Real.sin_two_mul]
      ring
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have htrig := sin_add_add_sin_sub (((m : ℝ) + 1 + 1) * φ) φ
      have harg1 : ((m : ℝ) + 1 + 1) * φ + φ = ((m : ℝ) + 1 + 1 + 1) * φ := by ring
      have harg0 : ((m : ℝ) + 1 + 1) * φ - φ = ((m : ℝ) + 1) * φ := by ring
      rw [harg1, harg0] at htrig
      have hsol : Real.sin (((m : ℝ) + 1 + 1 + 1) * φ) =
          2 * Real.cos φ * Real.sin (((m : ℝ) + 1 + 1) * φ) - Real.sin (((m : ℝ) + 1) * φ) :=
        eq_sub_of_add_eq htrig
      push_cast at ih1 ⊢
      rw [chebyshevUSum_recurrence, hsol, ih1, ih0]
      ring

/-! ### Stirling Gamma/Factorial Ratio Bounds & Limits (`eq:Stirling`) -/

private lemma factorial_eq_Gamma_succ (n : ℕ) :
    (n.factorial : ℝ) = Real.Gamma ((n : ℝ) + 1) := by
  rw [← Real.Gamma_nat_eq_factorial]

private lemma factorial_succ_eq_mul_Gamma_succ (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, factorial_eq_Gamma_succ]
  push_cast
  ring

private lemma gamma_div_factorial_le_of_one_lt_alpha {α : ℝ} (hα : 1 < α) (n : ℕ) :
    Real.Gamma (((n : ℝ) + 1) / α) / (n.factorial : ℝ) ≤
      Real.exp α * α ^ ((1 : ℝ) / 2) *
        (α ^ (-(1 : ℝ) / α) * Real.exp (1 - 1 / α) *
          ((n : ℝ) + 1) ^ (-(1 - 1 / α))) ^ (n + 1) := by
  set m : ℝ := (n : ℝ) + 1
  have hm_ge_one : 1 ≤ m := by simp [m]
  have hm_pos : 0 < m := by positivity
  have hα_pos : 0 < α := by positivity
  have hma_pos : 0 < m / α := div_pos hm_pos hα_pos
  have hup := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hma_pos).le
  have hlo := Real.sqrt_two_pi_mul_rpow_le_Gamma hm_pos
  rw [factorial_eq_Gamma_succ]
  have hlo_pos : 0 < Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m) := by positivity
  have hdiv : Real.Gamma (m / α) / Real.Gamma m ≤
      (Real.sqrt (2 * Real.pi) * (m / α) ^ (m / α - 1 / 2) * Real.exp (-(m / α)) *
        Real.exp (1 / (12 * (m / α)))) /
      (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m)) :=
    div_le_div₀ (by positivity) hup hlo_pos hlo
  have hexp_small : Real.exp (1 / (12 * (m / α))) ≤ Real.exp α := by
    apply Real.exp_le_exp.mpr
    have h1 : 1 / (12 * (m / α)) = α / (12 * m) := by
      field_simp [hα_pos.ne', hm_pos.ne']
    rw [h1]
    exact div_le_self hα_pos.le (by linarith)
  have hdiv2 :
      (Real.sqrt (2 * Real.pi) * (m / α) ^ (m / α - 1 / 2) * Real.exp (-(m / α)) *
        Real.exp (1 / (12 * (m / α)))) /
      (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m)) ≤
      (Real.sqrt (2 * Real.pi) * (m / α) ^ (m / α - 1 / 2) * Real.exp (-(m / α)) *
        Real.exp α) /
      (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m)) := by
    gcongr
  refine hdiv.trans (hdiv2.trans_eq ?_)
  have hma_rpow : (m / α) ^ (m / α - 1 / 2) =
      m ^ (m / α - 1 / 2) * α ^ (-(m / α - 1 / 2)) := by
    rw [Real.div_rpow hm_pos.le hα_pos.le, div_eq_mul_inv, ← Real.rpow_neg hα_pos.le]
  have hm_ratio : m ^ (m / α - 1 / 2) / m ^ (m - 1 / 2) =
      (m ^ (-(1 - 1 / α))) ^ (n + 1) := by
    rw [← Real.rpow_sub hm_pos, ← Real.rpow_natCast (m ^ (-(1 - 1 / α))) (n + 1),
      ← Real.rpow_mul hm_pos.le]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hα_ratio : α ^ (-(m / α - 1 / 2)) =
      α ^ ((1 : ℝ) / 2) * (α ^ (-(1 : ℝ) / α)) ^ (n + 1) := by
    rw [← Real.rpow_natCast (α ^ (-(1 : ℝ) / α)) (n + 1), ← Real.rpow_mul hα_pos.le,
      ← Real.rpow_add hα_pos]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hexp_ratio : Real.exp (-(m / α)) / Real.exp (-m) =
      (Real.exp (1 - 1 / α)) ^ (n + 1) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hm_ne : m ^ (m - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hexp_ne : Real.exp (-m) ≠ 0 := (Real.exp_pos _).ne'
  rw [hma_rpow]
  calc
    (Real.sqrt (2 * Real.pi) * (m ^ (m / α - 1 / 2) * α ^ (-(m / α - 1 / 2))) *
        Real.exp (-(m / α)) * Real.exp α) /
      (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m))
        = (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) * Real.exp α *
            α ^ (-(m / α - 1 / 2)) * (m ^ (m / α - 1 / 2) / m ^ (m - 1 / 2)) *
            (Real.exp (-(m / α)) / Real.exp (-m)) := by
          field_simp [hsqrt_ne, hm_ne, hexp_ne]
    _ = Real.exp α * α ^ ((1 : ℝ) / 2) *
          (α ^ (-(1 : ℝ) / α) * Real.exp (1 - 1 / α) *
            m ^ (-(1 - 1 / α))) ^ (n + 1) := by
          rw [div_self hsqrt_ne, one_mul, hα_ratio, hm_ratio, hexp_ratio, mul_pow, mul_pow]
          ring

/-- Convergence to `0` of `C^(N + 1) / (N + 1)! * Γ((N + 1) / α)` as `N → ∞` when `1 < α`
and `0 ≤ C` (`eq:Stirling`, Corollaries 1 & 2). -/
theorem tendsto_gamma_div_factorial_mul_rpow_zero_of_one_lt_alpha {α C : ℝ}
    (hα : 1 < α) (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ ↦ C ^ (N + 1) / ((N + 1).factorial : ℝ) *
      Real.Gamma ((N + 1 : ℝ) / α)) atTop (nhds 0) := by
  let B : ℝ := max C 1
  have hB_ge_one : 1 ≤ B := le_max_right C 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := 1 - 1 / α
  have hδ : 0 < δ := sub_pos.mpr (div_lt_one (by positivity) |>.mpr hα)
  let A : ℝ := B * α ^ (-(1 : ℝ) / α) * Real.exp δ
  have hA_pos : 0 < A := by positivity
  let K : ℝ := Real.exp α * α ^ ((1 : ℝ) / 2)
  have hK_nn : 0 ≤ K := by positivity
  have hm_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev_base : ∀ᶠ N : ℕ in atTop,
      A * ((N : ℝ) + 1) ^ (-δ) ≤ 1 / 2 := by
    filter_upwards [hm_tendsto.eventually (eventually_ge_atTop (2 * A))] with N hN
    have hm_pos : 0 < (N : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hm_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    linarith
  have hev_bound : ∀ᶠ N : ℕ in atTop,
      C ^ (N + 1) / ((N + 1).factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α) ≤
        K * ((1 / 2 : ℝ) ^ (N + 1)) := by
    filter_upwards [hev_base] with N hN
    have hGamma_nn : 0 ≤ Real.Gamma ((N + 1 : ℝ) / α) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hfac_le : (N.factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ N)
    have hfac_pos : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hC_le : C ^ (N + 1) ≤ B ^ (N + 1) := pow_le_pow_left₀ hC (le_max_left C 1) (N + 1)
    have h1 : C ^ (N + 1) / ((N + 1).factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α) ≤
        B ^ (N + 1) * (Real.Gamma (((N : ℝ) + 1) / α) / (N.factorial : ℝ)) := by
      rw [show (N + 1 : ℝ) = (N : ℝ) + 1 by ring]
      calc
        C ^ (N + 1) / ((N + 1).factorial : ℝ) * Real.Gamma (((N : ℝ) + 1) / α)
            ≤ B ^ (N + 1) / (N.factorial : ℝ) * Real.Gamma (((N : ℝ) + 1) / α) := by gcongr
        _ = B ^ (N + 1) * (Real.Gamma (((N : ℝ) + 1) / α) / (N.factorial : ℝ)) := by ring
    have h2 := mul_le_mul_of_nonneg_left (gamma_div_factorial_le_of_one_lt_alpha hα N)
      (pow_nonneg hB_pos.le (N + 1))
    have h3 : B ^ (N + 1) * (K * (α ^ (-(1 : ℝ) / α) * Real.exp δ *
        ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1)) =
        K * (A * ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1) := by
      dsimp only [A, K, δ]
      rw [mul_pow]
      ring
    have hbase_nn : 0 ≤ A * ((N : ℝ) + 1) ^ (-δ) := by positivity
    calc
      C ^ (N + 1) / ((N + 1).factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α)
          ≤ K * (A * ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1) := h1.trans (h2.trans_eq h3)
      _ ≤ K * ((1 / 2 : ℝ) ^ (N + 1)) := by gcongr
  have hlim : Tendsto (fun N : ℕ ↦ K * ((1 / 2 : ℝ) ^ (N + 1))) atTop (nhds 0) := by
    have hhalf : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using hhalf.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) hev_bound hlim
  have hGamma_nn : 0 ≤ Real.Gamma ((N + 1 : ℝ) / α) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  positivity

/-- Convergence to `0` of `C^N / N! * Γ((N + 1) / α)` as `N → ∞` when `1 < α` and `0 ≤ C`
(`eq:Stirling`, Corollary 1). -/
theorem tendsto_gamma_div_factorial_mul_pow_zero_of_one_lt_alpha {α C : ℝ}
    (hα : 1 < α) (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ ↦ C ^ N / (N.factorial : ℝ) *
      Real.Gamma ((N + 1 : ℝ) / α)) atTop (nhds 0) := by
  let B : ℝ := max C 1
  have hB_ge_one : 1 ≤ B := le_max_right C 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := 1 - 1 / α
  have hδ : 0 < δ := sub_pos.mpr (div_lt_one (by positivity) |>.mpr hα)
  let A : ℝ := B * α ^ (-(1 : ℝ) / α) * Real.exp δ
  have hA_pos : 0 < A := by positivity
  let K : ℝ := Real.exp α * α ^ ((1 : ℝ) / 2)
  have hK_nn : 0 ≤ K := by positivity
  have hm_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev_base : ∀ᶠ N : ℕ in atTop,
      A * ((N : ℝ) + 1) ^ (-δ) ≤ 1 / 2 := by
    filter_upwards [hm_tendsto.eventually (eventually_ge_atTop (2 * A))] with N hN
    have hm_pos : 0 < (N : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hm_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    linarith
  have hev_bound : ∀ᶠ N : ℕ in atTop,
      C ^ N / (N.factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α) ≤
        K * ((1 / 2 : ℝ) ^ (N + 1)) := by
    filter_upwards [hev_base] with N hN
    have hGamma_nn : 0 ≤ Real.Gamma ((N + 1 : ℝ) / α) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hC_le : C ^ N ≤ B ^ (N + 1) :=
      (pow_le_pow_left₀ hC (le_max_left C 1) N).trans (pow_le_pow_right₀ hB_ge_one (Nat.le_succ N))
    have h1 : C ^ N / (N.factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α) ≤
        B ^ (N + 1) * (Real.Gamma (((N : ℝ) + 1) / α) / (N.factorial : ℝ)) := by
      rw [show (N + 1 : ℝ) = (N : ℝ) + 1 by ring]
      calc
        C ^ N / (N.factorial : ℝ) * Real.Gamma (((N : ℝ) + 1) / α)
            ≤ B ^ (N + 1) / (N.factorial : ℝ) * Real.Gamma (((N : ℝ) + 1) / α) := by gcongr
        _ = B ^ (N + 1) * (Real.Gamma (((N : ℝ) + 1) / α) / (N.factorial : ℝ)) := by ring
    have h2 := mul_le_mul_of_nonneg_left (gamma_div_factorial_le_of_one_lt_alpha hα N)
      (pow_nonneg hB_pos.le (N + 1))
    have h3 : B ^ (N + 1) * (K * (α ^ (-(1 : ℝ) / α) * Real.exp δ *
        ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1)) =
        K * (A * ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1) := by
      dsimp only [A, K, δ]
      rw [mul_pow]
      ring
    have hbase_nn : 0 ≤ A * ((N : ℝ) + 1) ^ (-δ) := by positivity
    calc
      C ^ N / (N.factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α)
          ≤ K * (A * ((N : ℝ) + 1) ^ (-δ)) ^ (N + 1) := h1.trans (h2.trans_eq h3)
      _ ≤ K * ((1 / 2 : ℝ) ^ (N + 1)) := by gcongr
  have hlim : Tendsto (fun N : ℕ ↦ K * ((1 / 2 : ℝ) ^ (N + 1))) atTop (nhds 0) := by
    have hhalf : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using hhalf.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) hev_bound hlim
  have hGamma_nn : 0 ≤ Real.Gamma ((N + 1 : ℝ) / α) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  positivity

private lemma gamma_div_factorial_succ_ge_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    (α ^ ((1 : ℝ) / 2) / Real.exp 1) * ((n : ℝ) + 1)⁻¹ *
      (α ^ (-(1 : ℝ) / α) * Real.exp (-(1 / α - 1)) *
        ((n : ℝ) + 1) ^ (1 / α - 1)) ^ (n + 1) ≤
      Real.Gamma (((n : ℝ) + 1) / α) / ((n + 1).factorial : ℝ) := by
  set m : ℝ := (n : ℝ) + 1
  have hm_ge_one : 1 ≤ m := by simp [m]
  have hm_pos : 0 < m := by positivity
  have hma_pos : 0 < m / α := div_pos hm_pos hα0
  have hlo := Real.sqrt_two_pi_mul_rpow_le_Gamma hma_pos
  have hup := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hm_pos).le
  rw [factorial_succ_eq_mul_Gamma_succ]
  have hexp_one : Real.exp (1 / (12 * m)) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    have h12 : (1 : ℝ) ≤ 12 * m := by linarith
    exact div_le_one_of_le₀ h12 (by positivity)
  have hden_le : m * Real.Gamma m ≤
      m * (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m) * Real.exp 1) := by
    refine mul_le_mul_of_nonneg_left (hup.trans ?_) hm_pos.le
    gcongr
  have hden_pos : 0 < m * Real.Gamma m := mul_pos hm_pos (Real.Gamma_pos_of_pos hm_pos)
  have hdiv :
      (Real.sqrt (2 * Real.pi) * (m / α) ^ (m / α - 1 / 2) * Real.exp (-(m / α))) /
      (m * (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m) * Real.exp 1)) ≤
      Real.Gamma (m / α) / (m * Real.Gamma m) :=
    div_le_div₀ (by positivity) hlo hden_pos hden_le
  refine (le_of_eq ?_).trans hdiv
  have hma_rpow : (m / α) ^ (m / α - 1 / 2) =
      m ^ (m / α - 1 / 2) * α ^ (-(m / α - 1 / 2)) := by
    rw [Real.div_rpow hm_pos.le hα0.le, div_eq_mul_inv, ← Real.rpow_neg hα0.le]
  have hm_ratio : m ^ (m / α - 1 / 2) / m ^ (m - 1 / 2) =
      (m ^ (1 / α - 1)) ^ (n + 1) := by
    rw [← Real.rpow_sub hm_pos, ← Real.rpow_natCast (m ^ (1 / α - 1)) (n + 1),
      ← Real.rpow_mul hm_pos.le]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hα_ratio : α ^ (-(m / α - 1 / 2)) =
      α ^ ((1 : ℝ) / 2) * (α ^ (-(1 : ℝ) / α)) ^ (n + 1) := by
    rw [← Real.rpow_natCast (α ^ (-(1 : ℝ) / α)) (n + 1), ← Real.rpow_mul hα0.le,
      ← Real.rpow_add hα0]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hexp_ratio : Real.exp (-(m / α)) / Real.exp (-m) =
      (Real.exp (-(1 / α - 1))) ^ (n + 1) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1
    have hm_cast : ((n + 1 : ℕ) : ℝ) = m := by push_cast [m]; ring
    rw [hm_cast]
    ring
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hm_ne : m ^ (m - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hexp_ne : Real.exp (-m) ≠ 0 := (Real.exp_pos _).ne'
  have he1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  rw [hma_rpow]
  calc
    (α ^ ((1 : ℝ) / 2) / Real.exp 1) * m⁻¹ *
        (α ^ (-(1 : ℝ) / α) * Real.exp (-(1 / α - 1)) * m ^ (1 / α - 1)) ^ (n + 1)
        = (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (α ^ ((1 : ℝ) / 2) * (α ^ (-(1 : ℝ) / α)) ^ (n + 1)) *
            (m ^ (1 / α - 1)) ^ (n + 1) *
            (Real.exp (-(1 / α - 1))) ^ (n + 1) * m⁻¹ * (Real.exp 1)⁻¹ := by
          rw [div_self hsqrt_ne, mul_pow, mul_pow]
          ring
    _ = (Real.sqrt (2 * Real.pi) * (m ^ (m / α - 1 / 2) * α ^ (-(m / α - 1 / 2))) *
          Real.exp (-(m / α))) /
        (m * (Real.sqrt (2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m) * Real.exp 1)) := by
          rw [← hα_ratio, ← hm_ratio, ← hexp_ratio]
          field_simp [hsqrt_ne, hm_ne, hexp_ne, he1_ne, hm_pos.ne']

private lemma sq_le_two_pow_of_four_le : ∀ k : ℕ, (k + 4) ^ 2 ≤ 2 ^ (k + 4)
  | 0 => by norm_num
  | k + 1 => by
    have ih := sq_le_two_pow_of_four_le k
    have hsq : ((k + 1) + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
      ring_nf
      omega
    calc
      ((k + 1) + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := hsq
      _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((k + 1) + 4) := by ring

private lemma tendsto_two_pow_succ_div_succ_atTop :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ) + 1) ?_
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have hnat : ((k + 4 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 4) := by
    exact_mod_cast sq_le_two_pow_of_four_le k
  have hcast : (((k + 3 : ℕ) : ℝ) + 1) = ((k + 4 : ℕ) : ℝ) := by push_cast; ring
  have hpos : 0 < ((k + 4 : ℕ) : ℝ) := by positivity
  rw [show (k + 3) + 1 = k + 4 by omega, hcast, le_div_iff₀ hpos]
  nlinarith

/-- Divergence to `+∞` of `C^(n + 1) / (n + 1)! * Γ((n + 1) / α)` as `n → ∞` when `0 < α < 1`
and `0 < C` (`eq:Stirling`, Corollary 2). -/
theorem tendsto_gamma_div_factorial_succ_mul_pow_atTop_of_lt_one {α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C ^ (n + 1) / ((n + 1).factorial : ℝ) *
      Real.Gamma ((n + 1 : ℝ) / α)) atTop atTop := by
  let δ : ℝ := 1 / α - 1
  have hδ : 0 < δ := sub_pos.mpr (one_lt_div hα0 |>.mpr hα1)
  let A : ℝ := C * α ^ (-(1 : ℝ) / α) * Real.exp (-δ)
  have hA_pos : 0 < A := by positivity
  let K : ℝ := α ^ ((1 : ℝ) / 2) / Real.exp 1
  have hK_pos : 0 < K := by positivity
  have hm_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev_base : ∀ᶠ n : ℕ in atTop, 2 ≤ A * ((n : ℝ) + 1) ^ δ := by
    filter_upwards [hm_tendsto.eventually (eventually_ge_atTop (2 / A))] with n hn
    calc
      2 = A * (2 / A) := by field_simp [hA_pos.ne']
      _ ≤ A * ((n : ℝ) + 1) ^ δ := mul_le_mul_of_nonneg_left hn hA_pos.le
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      K * (((2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)) ≤
        C ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) := by
    filter_upwards [hev_base] with n hn
    have hlow := mul_le_mul_of_nonneg_left
      (gamma_div_factorial_succ_ge_of_lt_one hα0 hα1 n) (pow_nonneg hC.le (n + 1))
    have hrearr :
        C ^ (n + 1) * (K * ((n : ℝ) + 1)⁻¹ *
          (α ^ (-(1 : ℝ) / α) * Real.exp (-δ) * ((n : ℝ) + 1) ^ δ) ^ (n + 1)) =
        K * ((A * ((n : ℝ) + 1) ^ δ) ^ (n + 1) / ((n : ℝ) + 1)) := by
      dsimp only [A, K, δ]
      rw [mul_pow, div_eq_mul_inv]
      ring
    have hm_pos : 0 < (n : ℝ) + 1 := by positivity
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (A * ((n : ℝ) + 1) ^ δ) ^ (n + 1) :=
      pow_le_pow_left₀ zero_le_two hn (n + 1)
    rw [show (n + 1 : ℝ) = (n : ℝ) + 1 by ring]
    calc
      K * (((2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1))
          ≤ K * ((A * ((n : ℝ) + 1) ^ δ) ^ (n + 1) / ((n : ℝ) + 1)) := by gcongr
      _ = C ^ (n + 1) * (K * ((n : ℝ) + 1)⁻¹ *
            (α ^ (-(1 : ℝ) / α) * Real.exp (-δ) * ((n : ℝ) + 1) ^ δ) ^ (n + 1)) := hrearr.symm
      _ ≤ C ^ (n + 1) * (Real.Gamma (((n : ℝ) + 1) / α) / ((n + 1).factorial : ℝ)) := hlow
      _ = C ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma (((n : ℝ) + 1) / α) := by ring
  exact tendsto_atTop_mono' atTop hev_lb
    (tendsto_two_pow_succ_div_succ_atTop.const_mul_atTop hK_pos)

/-- Divergence to `+∞` of `C^n / n! * Γ((n + 1) / α)` as `n → ∞` when `0 < α < 1` and `0 < C`
(`eq:Stirling`, Corollary 1). -/
theorem tendsto_gamma_div_factorial_mul_rpow_atTop_of_lt_one {α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C ^ n / (n.factorial : ℝ) *
      Real.Gamma ((n + 1 : ℝ) / α)) atTop atTop := by
  have hmono : ∀ n : ℕ,
      C⁻¹ * (C ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α)) ≤
        C ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) := by
    intro n
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hGamma_nn : 0 ≤ Real.Gamma ((n + 1 : ℝ) / α) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hm_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
    have hm_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have heq : C ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) =
        (((n : ℝ) + 1) * C⁻¹) *
          (C ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α)) := by
      rw [hfac, pow_succ]
      field_simp [hC.ne', hfac_ne, hm_ne]
    rw [heq]
    have hterm_nn : 0 ≤ C ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) := by
      positivity
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (inv_nonneg.mpr hC.le) hm_ge) hterm_nn
  exact tendsto_atTop_mono hmono
    ((tendsto_gamma_div_factorial_succ_mul_pow_atTop_of_lt_one hα0 hα1 hC).const_mul_atTop
      (inv_pos.mpr hC))

/-- Uniform positive lower bound on consecutive sine factors: for `-1 < θ < 1`, there exists
`c > 0` such that `c ≤ max |sin ((π / 2) * (n + 1) * (1 - θ))| |sin ((π / 2) * (n + 2) * (1 - θ))|`
for every `n : ℕ`. -/
theorem sin_pi_half_mul_one_sub_lower_bound {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ max |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))|
        |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| := by
  let ψ : ℝ := π / 2 * (1 - θ)
  have hψ_pos : 0 < ψ := by
    dsimp only [ψ]
    have h1 : 0 < 1 - θ := by linarith
    positivity
  have hψ_lt_pi : ψ < π := by
    dsimp only [ψ]
    nlinarith [pi_pos]
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
  have hsin_le_one : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
  refine ⟨Real.sin ψ / 3, div_pos hsin_pos (by norm_num), fun n ↦ ?_⟩
  let a : ℝ := π / 2 * (n + 1 : ℝ) * (1 - θ)
  have hb : π / 2 * (n + 2 : ℝ) * (1 - θ) = a + ψ := by
    dsimp only [a, ψ]
    ring
  rw [hb]
  by_contra hlt
  push Not at hlt
  have hmax : max |Real.sin a| |Real.sin (a + ψ)| < Real.sin ψ / 3 := hlt
  have ha_lt : |Real.sin a| < Real.sin ψ / 3 := (max_lt_iff.mp hmax).1
  have hb_lt : |Real.sin (a + ψ)| < Real.sin ψ / 3 := (max_lt_iff.mp hmax).2
  have ha_lt_third : |Real.sin a| < 1 / 3 := by linarith
  have hcos_gt : 2 / 3 < |Real.cos a| := by
    have hsq_sin : Real.sin a ^ 2 < (1 / 3) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin a)]
    have hsq_cos : (2 / 3 : ℝ) ^ 2 < |Real.cos a| ^ 2 := by
      rw [sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq a]
    nlinarith [abs_nonneg (Real.cos a)]
  have hrel : Real.cos a * Real.sin ψ = Real.sin (a + ψ) - Real.sin a * Real.cos ψ := by
    rw [Real.sin_add]
    ring
  have habs_rel : |Real.cos a| * Real.sin ψ ≤ |Real.sin (a + ψ)| + |Real.sin a| := by
    calc
      |Real.cos a| * Real.sin ψ = |Real.cos a * Real.sin ψ| := by
        rw [abs_mul, abs_of_pos hsin_pos]
      _ = |Real.sin (a + ψ) - Real.sin a * Real.cos ψ| := by rw [hrel]
      _ ≤ |Real.sin (a + ψ)| + |Real.sin a * Real.cos ψ| := abs_sub _ _
      _ = |Real.sin (a + ψ)| + |Real.sin a| * |Real.cos ψ| := by rw [abs_mul]
      _ ≤ |Real.sin (a + ψ)| + |Real.sin a| * 1 := by
        gcongr
        exact Real.abs_cos_le_one ψ
      _ = |Real.sin (a + ψ)| + |Real.sin a| := by ring
  nlinarith

end Papers.arxiv_2210_06920
