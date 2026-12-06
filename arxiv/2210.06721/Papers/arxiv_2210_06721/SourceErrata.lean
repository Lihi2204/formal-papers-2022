module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721v1,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.BiEntireProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formalization Counterexamples and Non-Vacuity Witnesses (`arXiv:2210.06721v1`)

This module proves explicit, standard-Lean-axiom counterexamples witnessing every genuine
typographical discrepancy in the compiled source `21136FIN.tex` (`arXiv:2210.06721v1`), together
with non-vacuity witnesses for the domain objects of Theorems 1 and 2:

1. `erratum_stft_swap_counterexample` (`21136FIN.tex:1420-1424`): missing conjugation and
   phase-space negation in the STFT swap formula.
2. `erratum_weylHeisenbergKernel_sign_counterexample` (`21136FIN.tex:1384-1394`): exponent sign
   `-(‖z‖² - ‖z'‖²)/2` in place of `-(‖z‖² + ‖z'‖²)/2`.
3. `erratum_weylHeisenbergKernel_self_stft_counterexample` (`21136FIN.tex:1370, 1375-1377`):
   `1 / π` phase-space scaling in place of `1 / √π`.
4. `erratum_hermiteOne_scaling_counterexample` (`21136FIN.tex:1336, 1351-1352`):
   `conj z / π` scaling in place of `conj z / √π` for the first-Hermite spectrogram.
5. `erratum_biEntire_phase_counterexample` (`21136FIN.tex:1511-1513`):
   printed phase `exp(π i x ξ)` in place of `exp(i x ξ)` in the bi-entire STFT sum.
6. `nonvacuity_nuMeasure_ball_one`, `nonvacuity_closedBall_compact`, and
   `nonvacuity_whiteNoiseSpectrogram_point`: positive-measure discs, compact domains, and tempered
   nonvanishing spectrograms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti
open scoped ComplexConjugate

namespace Papers.arxiv_2210_06721

/-- Counterexample refuting the literal window–signal swap formula without conjugation and
phase-space negation: for `g = h₀`, `f = h₀ + h₁`, `x = 1 / √π`, `ξ = 0`, we have
`‖V_g f (x, ξ)‖ = 2 * exp(-1/2) ≠ 0 = ‖V_f g (x, ξ)‖`. -/
theorem erratum_stft_swap_counterexample :
    let g := hermiteFunLp 0
    let f := hermiteFunLp 0 + hermiteFunLp 1
    let x := 1 / Real.sqrt Real.pi
    let ξ : ℝ := 0
    ‖Gabor.stft g f x ξ‖ ≠ ‖Gabor.stft f g x ξ‖ := by
  dsimp only
  have hlhs : Gabor.stft (hermiteFunLp 0) (hermiteFunLp 0 + hermiteFunLp 1)
      (1 / Real.sqrt Real.pi) 0 = ((2 * Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Gabor.stft_add_right]
    have h0 := stft_hermiteFunZero_hermiteFunLp 0 (1 : ℂ)
    have h1 := stft_hermiteFunZero_hermiteFunLp 1 (1 : ℂ)
    simp only [Complex.one_re, Complex.one_im, neg_zero, zero_div, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, norm_one, one_pow, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one] at h0 h1
    rw [h0, h1, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_div]; ring
  have hrhs : ‖Gabor.stft (hermiteFunLp 0 + hermiteFunLp 1) (hermiteFunLp 0)
      (1 / Real.sqrt Real.pi) 0‖ = 0 := by
    rw [norm_stft_swap, neg_zero, Gabor.stft_add_right]
    have h0 := stft_hermiteFunZero_hermiteFunLp 0 (-1 : ℂ)
    have h1 := stft_hermiteFunZero_hermiteFunLp 1 (-1 : ℂ)
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, norm_neg, norm_one, one_pow,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, div_one, neg_div] at h0 h1
    rw [h0, h1, mul_one, mul_neg_one, add_neg_cancel, norm_zero]
  rw [hlhs, hrhs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (by positivity : (0 : ℝ) < 2 * Real.exp (-(1 / 2 : ℝ))).ne'

/-- Counterexample refuting the printed exponent sign `-(|z|² - |z'|²)/2` in the Hermite
Weyl–Heisenberg kernel display at `r = 0, z = 0, z' = 1`. -/
theorem erratum_weylHeisenbergKernel_sign_counterexample :
    weylHeisenbergKernel (hermiteFunLp 0) 0 1 ≠
      Complex.exp (Complex.I * ((1 * 0 - 0 * 0 : ℝ) : ℂ)) *
        ((Real.exp (-(‖(0 : ℂ)‖ ^ 2 - ‖(1 : ℂ)‖ ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp ((0 : ℂ) * conj (1 : ℂ)) := by
  rw [weylHeisenbergKernel_hermiteFunZero]
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, norm_zero,
    norm_one, zero_pow two_ne_zero, one_pow, zero_mul, mul_zero, sub_zero, zero_add, zero_sub,
    neg_neg, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one]
  intro h
  have harg := Real.exp_injective (Complex.ofReal_injective h)
  norm_num at harg

/-- Counterexample refuting the printed `1 / π` argument scaling in the self-STFT representation of
`weylHeisenbergKernel` at `g = h₀, z = 1, z' = 0`. -/
theorem erratum_weylHeisenbergKernel_self_stft_counterexample :
    weylHeisenbergKernel (hermiteFunLp 0) 1 0 ≠
      Gabor.stft (hermiteFunLp 0) (hermiteFunLp 0) (1 / Real.pi) 0 := by
  rw [weylHeisenbergKernel_hermiteFunZero]
  let w : ℂ := ((1 / Real.sqrt Real.pi : ℝ) : ℂ)
  have hw_re : w.re / Real.sqrt Real.pi = 1 / Real.pi := by
    simp only [w, Complex.ofReal_re, div_div, Real.mul_self_sqrt Real.pi_pos.le]
  have hw_im : -w.im / Real.sqrt Real.pi = 0 := by simp [w]
  have hstft := stft_hermiteFunZero_hermiteFunLp 0 w
  rw [hw_re, hw_im] at hstft; rw [hstft]
  simp only [Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, norm_one, norm_zero,
    one_pow, zero_pow two_ne_zero, mul_zero, map_zero, sub_zero, add_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, mul_one, w, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt Real.pi), div_pow,
    Real.sq_sqrt Real.pi_pos.le, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, div_one]
  intro h
  have harg := Real.exp_injective (Complex.ofReal_injective h)
  have h1 : (1 : ℝ) = 1 / Real.pi := by linarith
  have h2 : Real.pi = 1 := by field_simp [Real.pi_pos.ne'] at h1; linarith
  linarith [Real.pi_gt_three]

/-- Counterexample refuting the printed `conj z / π` scaling in the first-Hermite white-noise
spectrogram display, witnessed by the tempered sequence `a = δ₀` at `z = 1`. -/
theorem erratum_hermiteOne_scaling_counterexample :
    let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    IsTemperedSeq a ∧
      ‖whiteNoiseStft (hermiteFunLp 1) a (1 / Real.pi) 0‖ ^ 2 ≠
        ‖((Real.exp (-(‖(1 : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) 1‖ ^ 2 := by
  dsimp only
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨isTemperedSeq_iff.mpr ⟨1, 0, fun k ↦ by split_ifs <;> simp⟩, ?_⟩
  have hstft_a : whiteNoiseStft (hermiteFunLp 1) a (1 / Real.pi) 0 =
      Gabor.stft (hermiteFunLp 1) (hermiteFunLp 0) (1 / Real.pi) 0 := by
    rw [whiteNoiseStft_apply]
    have heq :
        (fun k : ℕ ↦ a k * Gabor.stft (hermiteFunLp 1) (hermiteFunLp k) (1 / Real.pi) 0) =
          fun k ↦ if k = 0 then Gabor.stft (hermiteFunLp 1) (hermiteFunLp 0) (1 / Real.pi) 0
            else 0 := funext fun k ↦ by dsimp only [a]; split_ifs with hk <;> simp [hk]
    rw [heq, tsum_ite_eq]
  let w : ℂ := ((1 / Real.sqrt Real.pi : ℝ) : ℂ)
  have hw_re : w.re / Real.sqrt Real.pi = 1 / Real.pi := by
    simp only [w, Complex.ofReal_re, div_div, Real.mul_self_sqrt Real.pi_pos.le]
  have hw_im : -w.im / Real.sqrt Real.pi = 0 := by simp [w]
  have h1 := stft_hermiteFunOne_hermiteFunLp 0 w
  rw [hw_re, hw_im] at h1
  have hlhs : ‖whiteNoiseStft (hermiteFunLp 1) a (1 / Real.pi) 0‖ ^ 2 =
      Real.exp (-1 / Real.pi) / Real.pi := by
    rw [hstft_a, h1]
    simp only [w, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Nat.cast_zero, zero_mul, zero_sub, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one,
      Complex.conj_ofReal, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt Real.pi), mul_pow, div_pow,
      one_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    congr 1
    · congr 1; push_cast; ring
    · ring
  have hgef_a : gef a = fun _ : ℂ ↦ (1 : ℂ) := funext fun ζ ↦ by
    rw [gef_apply]
    have heq : (fun k : ℕ ↦ a k * ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
        fun k ↦ if k = 0 then (1 : ℂ) else 0 := funext fun k ↦ by
      dsimp only [a]; split_ifs with hk
      · subst hk; simp
      · simp
    rw [heq, tsum_ite_eq]
  have hrhs : ‖((Real.exp (-(‖(1 : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) 1‖ ^ 2 =
      Real.exp (-1) := by
    rw [chernRaise_apply, hgef_a, Complex.planarWirtingerDeriv_const, zero_sub, map_one, mul_one,
      norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hlhs, hrhs]; intro h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hexp_eq : Real.exp (1 - 1 / Real.pi) = Real.pi := by
    have h1' : Real.exp (-1 / Real.pi) = Real.exp (-1) * Real.pi := (div_eq_iff hpi_pos.ne').mp h
    have h2 : Real.exp (1 - 1 / Real.pi) = Real.exp 1 * Real.exp (-1 / Real.pi) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, h1', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hlt1 : Real.exp (1 - 1 / Real.pi) < Real.exp 1 :=
    Real.exp_lt_exp.mpr (by linarith [div_pos one_pos hpi_pos])
  linarith [Real.exp_one_lt_d9, Real.pi_gt_three]

/-- Counterexample refuting the printed `exp(π i x ξ)` phase in the bi-entire STFT sum display
(`21136FIN.tex:1511-1513`), witnessed by `p = (δ₀, 0)` at `z = 1 + I`. -/
theorem erratum_biEntire_phase_counterexample :
    let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let p : (ℕ → ℂ) × (ℕ → ℂ) := (a, 0)
    let z : ℂ := 1 + Complex.I
    IsTemperedSeq p.1 ∧ IsTemperedSeq p.2 ∧
      whiteNoiseStft (hermiteFunLp 0) p.1
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) +
        whiteNoiseStft (hermiteFunLp 1) p.2
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) ≠
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
          ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * biEntireGef p z := by
  dsimp only
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let p : (ℕ → ℂ) × (ℕ → ℂ) := (a, 0)
  let z : ℂ := 1 + Complex.I
  have ha : IsTemperedSeq a := isTemperedSeq_iff.mpr ⟨1, 0, fun k ↦ by
    dsimp only [a]; split_ifs <;> simp⟩
  have h0 : IsTemperedSeq (0 : ℕ → ℂ) := isTemperedSeq_zero
  refine ⟨ha, h0, ?_⟩
  change whiteNoiseStft (hermiteFunLp 0) p.1
      (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) +
    whiteNoiseStft (hermiteFunLp 1) p.2
      (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) ≠
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
      ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * biEntireGef p z
  rw [biEntireGef_stft_sum ha h0 z]
  have hgef_a : gef a = fun _ : ℂ ↦ (1 : ℂ) := funext fun ζ ↦ by
    rw [gef_apply]
    have heq : (fun k : ℕ ↦ a k * ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
        fun k ↦ if k = 0 then (1 : ℂ) else 0 := funext fun k ↦ by
      dsimp only [a]; split_ifs with hk
      · subst hk; simp
      · simp
    rw [heq, tsum_ite_eq]
  have hgef_0 : gef (0 : ℕ → ℂ) = fun _ : ℂ ↦ (0 : ℂ) := funext fun _ ↦ by
    rw [gef_apply]; simp
  have hbi : biEntireGef p z = 1 := by
    rw [biEntireGef_apply]
    change gef a z + chernRaise (gef (0 : ℕ → ℂ)) z = 1
    rw [hgef_a, hgef_0, chernRaise_apply, Complex.planarWirtingerDeriv_const]
    ring
  rw [hbi, mul_one, mul_one]
  intro heq
  have hexp_ne : ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hphase := mul_right_cancel₀ hexp_ne heq
  have hzre : z.re = 1 := by simp [z]
  have hzim : z.im = 1 := by simp [z]
  rw [hzre, hzim, Complex.ofReal_one] at hphase
  simp only [mul_one] at hphase
  have hpi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [hpi] at hphase
  have hre := congrArg Complex.re hphase
  simp only [Complex.exp_re, Complex.I_re, Real.exp_zero, one_mul, Complex.I_im,
    Complex.neg_re, Complex.one_re] at hre
  have hcos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  linarith

/-- Non-vacuity witness showing the unit disc `Metric.ball (0 : ℂ) 1` has strictly positive,
finite `nuMeasure` measure. -/
theorem nonvacuity_nuMeasure_ball_one :
    0 < nuMeasure (Metric.ball (0 : ℂ) 1) ∧ nuMeasure (Metric.ball (0 : ℂ) 1) ≠ ⊤ := by
  rw [nuMeasure_ball 0 1 zero_le_one]; norm_num

/-- Non-vacuity witness showing the closed unit disc `Metric.closedBall (0 : ℂ) 1` is compact with
strictly positive, finite `nuMeasure` measure (witnessing joint hypotheses of Theorem 2). -/
theorem nonvacuity_closedBall_compact :
    IsCompact (Metric.closedBall (0 : ℂ) 1) ∧
      0 < nuMeasure (Metric.closedBall (0 : ℂ) 1) ∧
      nuMeasure (Metric.closedBall (0 : ℂ) 1) ≠ ⊤ := by
  refine ⟨isCompact_closedBall (0 : ℂ) 1, ?_, ?_⟩
  · exact lt_of_lt_of_le (nonvacuity_nuMeasure_ball_one.1)
      (measure_mono Metric.ball_subset_closedBall)
  · rw [nuMeasure_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ProperSpace.isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne

/-- Non-vacuity witness showing `whiteNoiseSpectrogram (hermiteFunLp 0)` is strictly positive for a
tempered sequence `a = δ₀` at the origin. -/
theorem nonvacuity_whiteNoiseSpectrogram_point :
    ∃ a : ℕ → ℂ, IsTemperedSeq a ∧ 0 < whiteNoiseSpectrogram (hermiteFunLp 0) a 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have ha : IsTemperedSeq a := isTemperedSeq_iff.mpr ⟨1, 0, fun k ↦ by
    dsimp only [a]; split_ifs <;> simp⟩
  refine ⟨a, ha, ?_⟩
  rw [whiteNoiseSpectrogram_hermiteFunZero_eq ha 0, weightedModSq_apply, gef_apply]
  have heq : (fun k : ℕ ↦ a k * (0 : ℂ) ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
      fun k ↦ if k = 0 then (1 : ℂ) else 0 := funext fun k ↦ by
    dsimp only [a]; split_ifs with hk
    · subst hk; simp
    · simp
  rw [heq, tsum_ite_eq]; norm_num

end Papers.arxiv_2210_06721
