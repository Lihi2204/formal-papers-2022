module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import PaperLib.Analysis.Asymptotics.StationaryPhase1D
public import PaperLib.Analysis.Fourier.DiracWalkFourier
public import Papers.arxiv_2210_07306.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2210_07306.NeighbourRelation

/-!
# Feynman Checkers: Oscillatory Integral Bridge and Non-Stationary Tail Estimate

Bridges `tildeA1` to the `[-π / 2, π / 2]` oscillatory integral and proves endpoint boundary
cancellations, phase-derivative monotonicity, and the uniform `O(1 / (μ T²))` non-stationary tail
bound for §2, Prop. 4 (`\label{asymptotic-a1-proposition}`, `arXiv:2210.07306v1`). Main theorems:
`tildeA1_eps1_eq_im_oscillatory_integral`, `im_oscillatory_boundary_pi_div_two`,
`im_oscillatory_boundary_neg_pi_div_two`, `oscillatory_phaseDeriv_monotoneOn`,
`norm_oscillatory_nonstationary_tail_le`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2210_07306

open MeasureTheory Set

/-! ### Part 1: Fourier Oscillatory Integral Bridge and Boundary Cancellation -/

private noncomputable def nonstatD (μ p : ℝ) : ℝ := Real.sqrt (μ ^ 2 + Real.sin p ^ 2)
private noncomputable def nonstatPhi (μ v p : ℝ) : ℝ := Fourier.diracWalkDispersion μ p - v * p
private noncomputable def nonstatPhi1 (μ v p : ℝ) : ℝ := Real.sin p / nonstatD μ p - v
private noncomputable def nonstatPhi2 (μ p : ℝ) : ℝ := μ ^ 2 * Real.cos p / nonstatD μ p ^ 3
private noncomputable def nonstatPhi3 (μ p : ℝ) : ℝ := -μ ^ 2 * Real.sin p / nonstatD μ p ^ 3 -
  3 * μ ^ 2 * Real.sin p * Real.cos p ^ 2 / nonstatD μ p ^ 5
private noncomputable def nonstatG0 (μ p : ℝ) : ℝ := μ / (Real.pi * nonstatD μ p)
private noncomputable def nonstatG1 (μ p : ℝ) : ℝ :=
  -μ * Real.sin p * Real.cos p / (Real.pi * nonstatD μ p ^ 3)
private noncomputable def nonstatG2 (μ p : ℝ) : ℝ := -μ * (Real.cos p ^ 2 - Real.sin p ^ 2) /
  (Real.pi * nonstatD μ p ^ 3) + 3 * μ * Real.sin p ^ 2 * Real.cos p ^ 2 /
  (Real.pi * nonstatD μ p ^ 5)

private lemma nonstatD_pos {μ : ℝ} (hμ : 0 < μ) (p : ℝ) : 0 < nonstatD μ p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hμ) (sq_nonneg _))

private lemma ge_mu_nonstatD {μ : ℝ} (hμ : 0 < μ) (p : ℝ) : μ ≤ nonstatD μ p :=
  (Real.sqrt_sq hμ.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private lemma abs_sin_le_nonstatD (μ p : ℝ) : |Real.sin p| ≤ nonstatD μ p :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg μ)))

private lemma continuous_nonstatD (μ : ℝ) : Continuous (nonstatD μ) :=
  (continuous_const.add (Real.continuous_sin.pow 2)).sqrt

private lemma continuous_nonstatG0 {μ : ℝ} (hμ : 0 < μ) : Continuous (nonstatG0 μ) :=
  continuous_const.div (continuous_const.mul (continuous_nonstatD μ)) fun p ↦
    mul_ne_zero Real.pi_ne_zero (nonstatD_pos hμ p).ne'

/-- Exact complex oscillatory integral representation of `tildeA1 (x : ℝ) (t : ℝ) μ 1` on
`[-π / 2, π / 2]` for `0 < μ`, `1 ≤ t`, and `Odd (x + t)`. -/
theorem tildeA1_eps1_eq_im_oscillatory_integral
    {μ : ℝ} (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t) {x : ℤ} (hodd : Odd (x + (t : ℤ))) :
    tildeA1 (x : ℝ) (t : ℝ) μ 1 =
      (∫ p in (-Real.pi / 2)..(Real.pi / 2),
        ((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((t : ℝ) * (Fourier.diracWalkDispersion μ p -
              ((x : ℝ) / (t : ℝ)) * p) : ℝ) : ℂ))).im := by
  have hs_ne : Real.sqrt (1 + μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg0 := continuous_nonstatG0 hμ; have hω := Fourier.continuous_diracWalkDispersion μ
  let h : ℝ → ℝ := fun p ↦
    nonstatG0 μ p * Real.sin ((t : ℝ) * Fourier.diracWalkDispersion μ p) * Real.cos ((x : ℝ) * p)
  let fSub : ℝ → ℝ := fun p ↦
    nonstatG0 μ p * Real.sin ((t : ℝ) * Fourier.diracWalkDispersion μ p - (x : ℝ) * p)
  let fAdd : ℝ → ℝ := fun p ↦
    nonstatG0 μ p * Real.sin ((t : ℝ) * Fourier.diracWalkDispersion μ p + (x : ℝ) * p)
  let F : ℝ → ℂ := fun p ↦ ((nonstatG0 μ p : ℝ) : ℂ) * Complex.exp (Complex.I *
    (((t : ℝ) * (Fourier.diracWalkDispersion μ p - ((x : ℝ) / (t : ℝ)) * p) : ℝ) : ℂ))
  rw [tildeA1_eps1_eq_diracWalkKernel x ht,
    Fourier.diracWalkKernel_eq_fourier_integral_zero_pi_div_two hμ ht hodd]
  trans 2 * ∫ p in (0 : ℝ)..(Real.pi / 2), h p
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    rw [Fourier.sin_diracWalkDispersion, Real.sqrt_div (by positivity)]
    dsimp only [h, nonstatG0, nonstatD]
    field_simp [hμ.ne', hs_ne, (nonstatD_pos hμ p).ne', Real.pi_ne_zero]
  trans ∫ p in (-Real.pi / 2)..(Real.pi / 2), h p
  · have hh : Continuous h := (hg0.mul (Real.continuous_sin.comp (continuous_const.mul hω))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hc := intervalIntegral.integral_comp_neg h (a := -Real.pi / 2) (b := (0 : ℝ))
    rw [neg_zero, show -(-Real.pi / 2) = Real.pi / 2 by ring] at hc
    have hneg : ∫ p in (-Real.pi / 2)..(0 : ℝ), h p = ∫ p in (0 : ℝ)..(Real.pi / 2), h p :=
      (intervalIntegral.integral_congr fun p _ ↦ by simp [h, nonstatG0, nonstatD, mul_neg]).trans hc
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (μ := volume) (-Real.pi / 2) 0)
      (hh.intervalIntegrable (μ := volume) 0 (Real.pi / 2))]
  trans ∫ p in (-Real.pi / 2)..(Real.pi / 2), fSub p
  · have hfSub : Continuous fSub := hg0.mul (Real.continuous_sin.comp
      ((continuous_const.mul hω).sub (continuous_const.mul continuous_id)))
    have hfAdd : Continuous fAdd := hg0.mul (Real.continuous_sin.comp
      ((continuous_const.mul hω).add (continuous_const.mul continuous_id)))
    have hc := intervalIntegral.integral_comp_neg fAdd (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [← neg_div, show -(-Real.pi / 2) = Real.pi / 2 by ring] at hc
    have hsymm : ∫ p in (-Real.pi / 2)..(Real.pi / 2), fAdd p =
        ∫ p in (-Real.pi / 2)..(Real.pi / 2), fSub p := hc.symm.trans
      (intervalIntegral.integral_congr fun p _ ↦ by
        simp [fAdd, fSub, nonstatG0, nonstatD, mul_neg, sub_eq_add_neg])
    rw [show ∫ p in (-Real.pi / 2)..(Real.pi / 2), h p =
        ∫ p in (-Real.pi / 2)..(Real.pi / 2), (1 / 2 : ℝ) * (fSub p + fAdd p) from
      intervalIntegral.integral_congr fun p _ ↦ by
        dsimp only [h, fSub, fAdd]; rw [Real.sin_sub, Real.sin_add]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hfSub.intervalIntegrable _ _) (hfAdd.intervalIntegrable _ _), hsymm]; ring
  · have hF : Continuous F := (Complex.continuous_ofReal.comp hg0).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hω.sub (continuous_const.mul continuous_id))))))
    change _ = Complex.imCLM (∫ p in (-Real.pi / 2)..(Real.pi / 2), F p)
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    rw [Complex.imCLM_apply]; dsimp only [F, fSub]
    rw [show (t : ℝ) * (Fourier.diracWalkDispersion μ p - ((x : ℝ) / (t : ℝ)) * p) =
        (t : ℝ) * Fourier.diracWalkDispersion μ p - (x : ℝ) * p by
      field_simp [(Nat.cast_pos.mpr ht).ne'], Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im]

private lemma im_oscillatory_boundary_of_odd_mul_pi_div_two {k : ℤ} (hk : Odd k) (r t d : ℝ) :
    (((r : ℂ) * Complex.exp (Complex.I * (((k : ℝ) * (Real.pi / 2) : ℝ) : ℂ))) /
      (Complex.I * (t : ℂ) * (d : ℂ))).im = 0 := by
  rcases hk with ⟨q, rfl⟩
  have hcos : Real.cos (((2 * q + 1 : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show (((2 * q + 1 : ℤ) : ℝ) * (Real.pi / 2)) = Real.pi / 2 + (q : ℝ) * Real.pi by
      push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, hcos, Complex.ofReal_zero, zero_add]
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rcases eq_or_ne d 0 with rfl | hd; · simp
  set s := Real.sin (((2 * q + 1 : ℤ) : ℝ) * (Real.pi / 2))
  rw [show ((r : ℂ) * ((s : ℂ) * Complex.I)) / (Complex.I * (t : ℂ) * (d : ℂ)) =
      ((r * s / (t * d) : ℝ) : ℂ) by
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht,
      Complex.ofReal_ne_zero.mpr hd]]; exact Complex.ofReal_im _

/-- Imaginary-part boundary cancellation at `p = π / 2` for `1 ≤ t` and `Odd (x + t)`. -/
theorem im_oscillatory_boundary_pi_div_two
    {μ : ℝ} {t : ℕ} (ht : 1 ≤ t) {x : ℤ} (hodd : Odd (x + (t : ℤ))) (d : ℝ) :
    ((((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((t : ℝ) * (Fourier.diracWalkDispersion μ (Real.pi / 2) -
          ((x : ℝ) / (t : ℝ)) * (Real.pi / 2)) : ℝ) : ℂ))) /
      (Complex.I * ((t : ℝ) : ℂ) * (d : ℂ))).im = 0 := by
  have hdisp : Fourier.diracWalkDispersion μ (Real.pi / 2) = Real.pi / 2 := by
    rw [Fourier.diracWalkDispersion_def, Real.cos_pi_div_two, zero_div, Real.arccos_zero]
  rw [show (t : ℝ) * (Fourier.diracWalkDispersion μ (Real.pi / 2) -
      ((x : ℝ) / (t : ℝ)) * (Real.pi / 2)) = (((t : ℤ) - x : ℤ) : ℝ) * (Real.pi / 2) by
    rw [hdisp]; push_cast; field_simp [(Nat.cast_pos.mpr ht).ne']]
  exact im_oscillatory_boundary_of_odd_mul_pi_div_two
    (by rcases hodd with ⟨q, hq⟩; exact ⟨q - x, by omega⟩) _ _ _

/-- Imaginary-part boundary cancellation at `p = -π / 2` for `1 ≤ t` and `Odd (x + t)`. -/
theorem im_oscillatory_boundary_neg_pi_div_two
    {μ : ℝ} {t : ℕ} (ht : 1 ≤ t) {x : ℤ} (hodd : Odd (x + (t : ℤ))) (d : ℝ) :
    ((((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin (-Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((t : ℝ) * (Fourier.diracWalkDispersion μ (-Real.pi / 2) -
          ((x : ℝ) / (t : ℝ)) * (-Real.pi / 2)) : ℝ) : ℂ))) /
      (Complex.I * ((t : ℝ) : ℂ) * (d : ℂ))).im = 0 := by
  have hdisp : Fourier.diracWalkDispersion μ (-Real.pi / 2) = Real.pi / 2 := by
    rw [Fourier.diracWalkDispersion_def, neg_div, Real.cos_neg, Real.cos_pi_div_two,
      zero_div, Real.arccos_zero]
  rw [show (t : ℝ) * (Fourier.diracWalkDispersion μ (-Real.pi / 2) -
      ((x : ℝ) / (t : ℝ)) * (-Real.pi / 2)) = (((t : ℤ) + x : ℤ) : ℝ) * (Real.pi / 2) by
    rw [hdisp]; push_cast; field_simp [(Nat.cast_pos.mpr ht).ne']; ring]
  exact im_oscillatory_boundary_of_odd_mul_pi_div_two (by simpa [add_comm] using hodd) _ _ _

/-! ### Part 2: Global Derivatives and Phase-Derivative Monotonicity -/

private lemma hasDerivAt_nonstatD {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    HasDerivAt (nonstatD μ) (Real.sin p * Real.cos p / nonstatD μ p) p := by
  have hpos : 0 < μ ^ 2 + Real.sin p ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp p
    (((Real.hasDerivAt_sin p).pow 2).const_add (μ ^ 2))).congr_deriv ?_
  dsimp only [nonstatD]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_nonstatPhi {μ : ℝ} (hμ : 0 < μ) (v p : ℝ) :
    HasDerivAt (nonstatPhi μ v) (nonstatPhi1 μ v p) p := by
  have hs_pos : 0 < Real.sqrt (1 + μ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |Real.cos p / Real.sqrt (1 + μ ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_lt_one hs_pos]
    exact (Real.abs_cos_le_one p).trans_lt (Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hμ]))
  have hsq : Real.sqrt (1 - (Real.cos p / Real.sqrt (1 + μ ^ 2)) ^ 2) =
      nonstatD μ p / Real.sqrt (1 + μ ^ 2) := by
    rw [nonstatD, ← Real.sqrt_div (by positivity)]
    congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : 0 < 1 + μ ^ 2).ne']; linarith [Real.sin_sq_add_cos_sq p]
  have harc : HasDerivAt (Fourier.diracWalkDispersion μ) (Real.sin p / nonstatD μ p) p := by
    rw [show Fourier.diracWalkDispersion μ = fun x ↦
        Real.arccos (Real.cos x / Real.sqrt (1 + μ ^ 2)) from
      funext (Fourier.diracWalkDispersion_def μ)]
    refine ((Real.hasDerivAt_arccos (ne_of_gt (abs_lt.mp habs).1)
      (ne_of_lt (abs_lt.mp habs).2)).comp p
      ((Real.hasDerivAt_cos p).div_const (Real.sqrt (1 + μ ^ 2)))).congr_deriv ?_
    rw [hsq]; field_simp [(nonstatD_pos hμ p).ne', hs_pos.ne']
  exact harc.sub (by simpa using (hasDerivAt_id p).const_mul v)

private lemma hasDerivAt_nonstatPhi1 {μ : ℝ} (hμ : 0 < μ) (v p : ℝ) :
    HasDerivAt (nonstatPhi1 μ v) (nonstatPhi2 μ p) p := by
  have hD_ne : nonstatD μ p ≠ 0 := (nonstatD_pos hμ p).ne'
  refine (((Real.hasDerivAt_sin p).div (hasDerivAt_nonstatD hμ p) hD_ne).sub
    (hasDerivAt_const p v)).congr_deriv ?_
  dsimp only [nonstatPhi2]; field_simp [hD_ne]
  rw [show nonstatD μ p ^ 2 = μ ^ 2 + Real.sin p ^ 2 from Real.sq_sqrt (by positivity)]; ring

/-- Monotonicity of the phase derivative `p ↦ sin p / √(μ² + sin² p) - v` on `[-π / 2, π / 2]`
for `0 < μ`. -/
theorem oscillatory_phaseDeriv_monotoneOn {μ : ℝ} (hμ : 0 < μ) (v : ℝ) :
    MonotoneOn (fun p : ℝ ↦ Real.sin p / Real.sqrt (μ ^ 2 + Real.sin p ^ 2) - v)
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  have hf : ∀ p : ℝ, DifferentiableAt ℝ (nonstatPhi1 μ v) p :=
    fun p ↦ (hasDerivAt_nonstatPhi1 hμ v p).differentiableAt
  change MonotoneOn (nonstatPhi1 μ v) (Set.Icc (-Real.pi / 2) (Real.pi / 2))
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-Real.pi / 2) (Real.pi / 2))
    (continuous_iff_continuousAt.mpr fun p ↦ (hf p).continuousAt).continuousOn
    (fun p _ ↦ (hf p).differentiableWithinAt) fun p hp ↦ ?_
  have hcos := Real.cos_nonneg_of_mem_Icc (by simpa [neg_div] using interior_subset hp)
  have hD := nonstatD_pos hμ p; rw [(hasDerivAt_nonstatPhi1 hμ v p).deriv]
  dsimp only [nonstatPhi2]; positivity

private lemma hasDerivAt_nonstatPhi2 {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    HasDerivAt (nonstatPhi2 μ) (nonstatPhi3 μ p) p := by
  have hD_ne : nonstatD μ p ≠ 0 := (nonstatD_pos hμ p).ne'
  refine (((Real.hasDerivAt_cos p).const_mul (μ ^ 2)).div ((hasDerivAt_nonstatD hμ p).pow 3)
    (pow_ne_zero 3 hD_ne)).congr_deriv ?_
  dsimp only [nonstatPhi3, Pi.pow_apply]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp [hD_ne]

private lemma hasDerivAt_nonstatG0 {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    HasDerivAt (nonstatG0 μ) (nonstatG1 μ p) p := by
  have hD_ne : nonstatD μ p ≠ 0 := (nonstatD_pos hμ p).ne'
  refine ((hasDerivAt_const p μ).div ((hasDerivAt_nonstatD hμ p).const_mul Real.pi)
    (mul_ne_zero Real.pi_ne_zero hD_ne)).congr_deriv ?_
  dsimp only [nonstatG1]; field_simp [Real.pi_ne_zero, hD_ne]; ring

private lemma hasDerivAt_nonstatG1 {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    HasDerivAt (nonstatG1 μ) (nonstatG2 μ p) p := by
  have hD_ne : nonstatD μ p ≠ 0 := (nonstatD_pos hμ p).ne'
  refine ((((Real.hasDerivAt_sin p).const_mul (-μ)).mul (Real.hasDerivAt_cos p)).div
    (((hasDerivAt_nonstatD hμ p).pow 3).const_mul Real.pi)
    (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 hD_ne))).congr_deriv ?_
  dsimp only [nonstatG2, Pi.pow_apply, Pi.mul_apply]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [Real.pi_ne_zero, hD_ne]; ring

/-! ### Part 3: Uniform `O(1 / (μ T²))` Non-Stationary Tail Estimate -/

private noncomputable def nonstatIBP1 (μ v p : ℝ) : ℂ :=
  Asymptotics.nonstationaryIBP1 (nonstatPhi1 μ v) (nonstatPhi2 μ)
    (fun x ↦ (nonstatG0 μ x : ℂ)) (fun x ↦ (nonstatG1 μ x : ℂ)) p

private noncomputable def nonstatIBP2 (μ v p : ℝ) : ℂ :=
  Asymptotics.nonstationaryIBP2 (nonstatPhi1 μ v) (nonstatPhi2 μ) (nonstatPhi3 μ)
    (fun x ↦ (nonstatG0 μ x : ℂ)) (fun x ↦ (nonstatG1 μ x : ℂ)) (fun x ↦ (nonstatG2 μ x : ℂ)) p

private lemma abs_nonstatG1_le {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    |nonstatG1 μ p| ≤ (1 / Real.pi) * (μ / nonstatD μ p ^ 2) := by
  have hD := nonstatD_pos hμ p
  have hsin := abs_sin_le_nonstatD μ p; have hcos := Real.abs_cos_le_one p
  dsimp only [nonstatG1]; rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hμ,
    abs_of_pos (mul_pos Real.pi_pos (pow_pos hD 3))]
  calc _ ≤ μ * nonstatD μ p * 1 / (Real.pi * nonstatD μ p ^ 3) := by gcongr
    _ = (1 / Real.pi) * (μ / nonstatD μ p ^ 2) := by field_simp [Real.pi_pos.ne', hD.ne']

private lemma abs_nonstatPhi2_le {μ : ℝ} (hμ : 0 < μ) (p : ℝ) :
    |nonstatPhi2 μ p| ≤ μ ^ 2 / nonstatD μ p ^ 3 := by
  have hD := nonstatD_pos hμ p; dsimp only [nonstatPhi2]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg μ), abs_of_pos (pow_pos hD 3)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg μ) (Real.abs_cos_le_one p)) (pow_pos hD 3).le

private lemma norm_ofReal_div_pow_le {c x B ϕ1 : ℝ} {k : ℕ} (hc : 0 < c) (hB : 0 ≤ B)
    (hx : |x| ≤ B) (hϕ : c ≤ |ϕ1|) : ‖(x : ℂ) / (ϕ1 : ℂ) ^ k‖ ≤ B / c ^ k := by
  rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact div_le_div₀ hB hx (pow_pos hc k) (pow_le_pow_left₀ hc.le hϕ k)

private lemma norm_ofReal_div_pow_div_le {c x B ϕ1 : ℝ} {k : ℕ} (hc : 0 < c) (hB : 0 ≤ B)
    (hx : |x| ≤ B) (hϕ : c ≤ |ϕ1|) : ‖(x : ℂ) / (ϕ1 : ℂ) ^ k‖ / |ϕ1| ≤ B / c ^ (k + 1) :=
  (div_le_div₀ (by positivity) (norm_ofReal_div_pow_le hc hB hx hϕ) hc hϕ).trans_eq
    (by rw [div_div, pow_succ])

private lemma norm_nonstatIBP1_div_le {c μ v p : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hp : c ≤ |nonstatPhi1 μ v p|) :
    ‖nonstatIBP1 μ v p‖ / |nonstatPhi1 μ v p| ≤
      (1 / (Real.pi * c ^ 2) + 1 / (Real.pi * c ^ 3)) / μ := by
  have hD := nonstatD_pos hμ p; have hμD := ge_mu_nonstatD hμ p
  have hg1 : |nonstatG1 μ p| ≤ 1 / (Real.pi * μ) := (abs_nonstatG1_le hμ p).trans
    ((by gcongr : (1 / Real.pi) * (μ / nonstatD μ p ^ 2) ≤ (1 / Real.pi) * (μ / μ ^ 2)).trans_eq
      (by field_simp [Real.pi_pos.ne', hμ.ne']))
  have hg0ϕ2 : |nonstatG0 μ p * nonstatPhi2 μ p| ≤ 1 / (Real.pi * μ) := by
    dsimp only [nonstatG0]; rw [abs_mul, abs_of_pos (div_pos hμ (mul_pos Real.pi_pos hD))]
    exact ((mul_le_mul_of_nonneg_left (abs_nonstatPhi2_le hμ p) (by positivity)).trans
      (by gcongr : (μ / (Real.pi * nonstatD μ p)) * (μ ^ 2 / nonstatD μ p ^ 3) ≤
        (μ / (Real.pi * μ)) * (μ ^ 2 / μ ^ 3))).trans_eq
      (by field_simp [Real.pi_pos.ne', hμ.ne'])
  rw [nonstatIBP1, Asymptotics.nonstationaryIBP1_def, show (nonstatG0 μ p : ℂ) *
    (nonstatPhi2 μ p : ℂ) = ((nonstatG0 μ p * nonstatPhi2 μ p : ℝ) : ℂ) by push_cast; rfl]
  refine ((div_le_div_of_nonneg_right (norm_sub_le _ _) (abs_nonneg _)).trans
    (by rw [add_div])).trans ((add_le_add
    (by simpa only [pow_one] using norm_ofReal_div_pow_div_le (k := 1) hc (by positivity) hg1 hp)
    (norm_ofReal_div_pow_div_le (k := 2) hc (by positivity) hg0ϕ2 hp)).trans_eq
    (by field_simp [Real.pi_pos.ne', hc.ne', hμ.ne']; ring))

private lemma norm_nonstatIBP2_le {c μ v p : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hp : c ≤ |nonstatPhi1 μ v p|) :
    ‖nonstatIBP2 μ v p‖ ≤
      ((4 / c ^ 2 + 7 / c ^ 3 + 3 / c ^ 4) / Real.pi) * (μ / nonstatD μ p ^ 3) := by
  have hD := nonstatD_pos hμ p; have hsin := abs_sin_le_nonstatD μ p
  have hμ_div_D : μ / nonstatD μ p ≤ 1 := (div_le_one hD).mpr (ge_mu_nonstatD hμ p)
  have hsin_sq : Real.sin p ^ 2 ≤ nonstatD μ p ^ 2 := by
    rw [nonstatD, Real.sq_sqrt (by positivity)]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hcos_sq : Real.cos p ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq p]
  have hg0 : |nonstatG0 μ p| = μ / (Real.pi * nonstatD μ p) :=
    abs_of_pos (div_pos hμ (mul_pos Real.pi_pos hD))
  have hg2 : |nonstatG2 μ p| ≤ (4 / Real.pi) * (μ / nonstatD μ p ^ 3) := by
    have hsub : |Real.cos p ^ 2 - Real.sin p ^ 2| ≤ 1 := abs_le.mpr
      ⟨by nlinarith [Real.sin_sq_add_cos_sq p, sq_nonneg (Real.cos p)],
       by nlinarith [Real.sin_sq_add_cos_sq p, sq_nonneg (Real.sin p)]⟩
    have ha : |-μ * (Real.cos p ^ 2 - Real.sin p ^ 2) / (Real.pi * nonstatD μ p ^ 3)| ≤
        (1 / Real.pi) * (μ / nonstatD μ p ^ 3) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos (mul_pos Real.pi_pos (pow_pos hD 3))]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hμ.le hsub)
        (by positivity)).trans_eq (by ring)
    have hb : |3 * μ * Real.sin p ^ 2 * Real.cos p ^ 2 / (Real.pi * nonstatD μ p ^ 5)| ≤
        (3 / Real.pi) * (μ / nonstatD μ p ^ 3) := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 3 * μ * nonstatD μ p ^ 2 * 1 / (Real.pi * nonstatD μ p ^ 5) := by gcongr
        _ = (3 / Real.pi) * (μ / nonstatD μ p ^ 3) := by field_simp [Real.pi_pos.ne', hD.ne']
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have hg1ϕ2 : |3 * nonstatG1 μ p * nonstatPhi2 μ p| ≤
      3 * ((1 / Real.pi) * (μ / nonstatD μ p ^ 3)) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
    calc _ ≤ 3 * ((1 / Real.pi * (μ / nonstatD μ p ^ 2)) * (μ ^ 2 / nonstatD μ p ^ 3)) := by
          gcongr <;> first | exact abs_nonstatG1_le hμ p | exact abs_nonstatPhi2_le hμ p
      _ = 3 * ((1 / Real.pi) * (μ / nonstatD μ p) ^ 2 * (μ / nonstatD μ p ^ 3)) := by ring
      _ ≤ 3 * ((1 / Real.pi) * 1 ^ 2 * (μ / nonstatD μ p ^ 3)) := by gcongr
      _ = _ := by ring
  have hg0ϕ3 : |nonstatG0 μ p * nonstatPhi3 μ p| ≤ (4 / Real.pi) * (μ / nonstatD μ p ^ 3) := by
    have ha : |-μ ^ 2 * Real.sin p / nonstatD μ p ^ 3| ≤ μ ^ 2 / nonstatD μ p ^ 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg μ), abs_of_pos (pow_pos hD 3)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (sq_nonneg μ))
        (by positivity)).trans_eq (by field_simp [hD.ne'])
    have hb : |3 * μ ^ 2 * Real.sin p * Real.cos p ^ 2 / nonstatD μ p ^ 5| ≤
        3 * μ ^ 2 / nonstatD μ p ^ 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * μ ^ 2),
        abs_of_nonneg (sq_nonneg (Real.cos p)), abs_of_pos (pow_pos hD 5)]
      calc _ ≤ 3 * μ ^ 2 * nonstatD μ p * 1 / nonstatD μ p ^ 5 := by gcongr
        _ = 3 * μ ^ 2 / nonstatD μ p ^ 4 := by field_simp [hD.ne']
    have hμsq : μ ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, hg0]
    refine ((mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha hb))
      (by positivity)).trans_eq (by ring)).trans ((by gcongr :
      (1 / Real.pi) * μ ^ 2 * (μ / nonstatD μ p ^ 3) +
        (3 / Real.pi) * (μ / nonstatD μ p) ^ 2 * (μ / nonstatD μ p ^ 3) ≤
      (1 / Real.pi) * 1 * (μ / nonstatD μ p ^ 3) +
        (3 / Real.pi) * 1 ^ 2 * (μ / nonstatD μ p ^ 3)).trans_eq (by ring))
  have hg0ϕ2sq : |3 * nonstatG0 μ p * nonstatPhi2 μ p ^ 2| ≤
      3 * ((1 / Real.pi) * (μ / nonstatD μ p ^ 3)) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow, hg0]
    calc _ ≤ 3 * ((μ / (Real.pi * nonstatD μ p)) * (μ ^ 2 / nonstatD μ p ^ 3) ^ 2) := by
          gcongr; exact abs_nonstatPhi2_le hμ p
      _ = 3 * ((1 / Real.pi) * (μ / nonstatD μ p) ^ 4 * (μ / nonstatD μ p ^ 3)) := by ring
      _ ≤ 3 * ((1 / Real.pi) * 1 ^ 4 * (μ / nonstatD μ p ^ 3)) := by gcongr
      _ = _ := by ring
  rw [nonstatIBP2, Asymptotics.nonstationaryIBP2_def]
  have h2 := norm_ofReal_div_pow_le (k := 2) hc (by positivity) hg2 hp
  have h3a := norm_ofReal_div_pow_le (k := 3) hc (by positivity) hg1ϕ2 hp
  have h3b := norm_ofReal_div_pow_le (k := 3) hc (by positivity) hg0ϕ3 hp
  have h4 := norm_ofReal_div_pow_le (k := 4) hc (by positivity) hg0ϕ2sq hp
  push_cast at h3a h3b h4
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans
    ((add_le_add (add_le_add (add_le_add h2 h3a) h3b) h4).trans_eq (by ring))

private lemma integral_mu_div_cube_le {μ a b : ℝ} (hμ : 0 < μ)
    (ha : -Real.pi / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    ∫ p in a..b, μ / nonstatD μ p ^ 3 ≤ Real.pi / μ := by
  let S : ℝ → ℝ := fun p ↦ Real.sqrt (μ ^ 2 + (2 * p / Real.pi) ^ 2)
  let F : ℝ → ℝ := fun p ↦ p / (μ * S p)
  have hS_pos : ∀ p, 0 < S p := fun p ↦ Real.sqrt_pos.mpr (by positivity)
  have hF_deriv : ∀ p : ℝ, HasDerivAt F (μ / S p ^ 3) p := fun p ↦ by
    have hpos : 0 < μ ^ 2 + (2 * p / Real.pi) ^ 2 := by positivity
    have hS_deriv := (Real.hasDerivAt_sqrt hpos.ne').comp p
      ((((hasDerivAt_id p).const_mul 2).div_const Real.pi |>.pow 2).const_add (μ ^ 2))
    refine ((hasDerivAt_id p).div (hS_deriv.const_mul μ)
      (mul_ne_zero hμ.ne' (hS_pos p).ne')).congr_deriv ?_
    dsimp only [S, Function.comp_def, Pi.pow_apply, id]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hμ.ne', (hS_pos p).ne', Real.pi_pos.ne']
    rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']; ring
  have hF'_cont : Continuous fun p : ℝ ↦ μ / S p ^ 3 := continuous_const.div
    (((continuous_const.add (((continuous_const.mul continuous_id).div_const Real.pi).pow
      2)).sqrt).pow 3) fun p ↦ pow_ne_zero 3 (hS_pos p).ne'
  have hD_cont : Continuous fun p : ℝ ↦ μ / nonstatD μ p ^ 3 := continuous_const.div
    ((continuous_nonstatD μ).pow 3) fun p ↦ pow_ne_zero 3 (nonstatD_pos hμ p).ne'
  have hlin : ∀ p ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), S p ≤ nonstatD μ p := fun p hp ↦ by
    have hsin_abs := Real.mul_le_sin (abs_nonneg p) (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩)
    have hsq : (2 * p / Real.pi) ^ 2 ≤ Real.sin p ^ 2 := by
      calc (2 * p / Real.pi) ^ 2 = (2 / Real.pi * |p|) ^ 2 := by
            simp only [div_pow, mul_pow, sq_abs]; ring
        _ ≤ Real.sin |p| ^ 2 := pow_le_pow_left₀ (by positivity) hsin_abs 2
        _ = Real.sin p ^ 2 := by rcases abs_choice p with h | h <;> simp [h]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmono1 := intervalIntegral.integral_mono_on hab
    (hD_cont.intervalIntegrable (μ := volume) a b) (hF'_cont.intervalIntegrable a b) fun p hp ↦
      div_le_div_of_nonneg_left hμ.le (pow_pos (hS_pos p) 3)
        (pow_le_pow_left₀ (hS_pos p).le (hlin p ⟨ha.trans hp.1, hp.2.trans hb⟩) 3)
  have hmono2 := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun p ↦ by positivity)
    (hF'_cont.intervalIntegrable (μ := volume) _ _)
  have heval : ∫ p in (-Real.pi / 2)..(Real.pi / 2), μ / S p ^ 3 =
      Real.pi / (μ * Real.sqrt (μ ^ 2 + 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hF_deriv p)
      (hF'_cont.intervalIntegrable _ _)]
    have hS1 : S (Real.pi / 2) = Real.sqrt (μ ^ 2 + 1) := by
      dsimp only [S]; congr 1; field_simp [Real.pi_ne_zero]
    have hS2 : S (-Real.pi / 2) = Real.sqrt (μ ^ 2 + 1) := by
      dsimp only [S]; congr 1; field_simp [Real.pi_ne_zero]
    dsimp only [F]; rw [hS1, hS2]
    field_simp [hμ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < μ ^ 2 + 1)).ne']; ring
  exact hmono1.trans (hmono2.trans (heval.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le hμ
    (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr (by nlinarith)) hμ.le))))

/-- Uniform `O(1 / (μ T²))` non-stationary tail bound on any subinterval `[a, b] ⊆ [-π / 2, π / 2]`
where `|ϕ' p| ≥ c > 0`, for all `0 < μ ≤ 1`, `v : ℝ`, and `0 < T`. -/
theorem norm_oscillatory_nonstationary_tail_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {μ v a b T : ℝ}, 0 < μ → μ ≤ 1 → -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
        (∀ p ∈ Set.Icc a b, c ≤ |Real.sin p / Real.sqrt (μ ^ 2 + Real.sin p ^ 2) - v|) →
        0 < T →
        let ϕ := fun p : ℝ ↦ Fourier.diracWalkDispersion μ p - v * p
        let ϕ' := fun p : ℝ ↦ Real.sin p / Real.sqrt (μ ^ 2 + Real.sin p ^ 2) - v
        let g := fun p : ℝ ↦ ((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ)
        ‖(∫ p in a..b, g p * Complex.exp (Complex.I * ((T * ϕ p : ℝ) : ℂ))) -
          (g b * Complex.exp (Complex.I * ((T * ϕ b : ℝ) : ℂ)) /
              (Complex.I * (T : ℂ) * (ϕ' b : ℂ)) -
            g a * Complex.exp (Complex.I * ((T * ϕ a : ℝ) : ℂ)) /
              (Complex.I * (T : ℂ) * (ϕ' a : ℂ)))‖ ≤
          K / (μ * T ^ 2) := by
  refine ⟨2 / (Real.pi * c ^ 2) + 2 / (Real.pi * c ^ 3) + (4 / c ^ 2 + 7 / c ^ 3 + 3 / c ^ 4),
    by have hpi := Real.pi_pos; positivity, ?_⟩
  intro μ v a b T hμ hμ1 ha hab hb hbd hT
  have hDp : ∀ k : ℕ, Continuous fun p ↦ nonstatD μ p ^ k := fun k ↦ (continuous_nonstatD μ).pow k
  have hDne : ∀ (k : ℕ) p, nonstatD μ p ^ k ≠ 0 := fun k p ↦ pow_ne_zero k (nonstatD_pos hμ p).ne'
  have hϕ3_cont : Continuous (nonstatPhi3 μ) :=
    ((continuous_const.mul Real.continuous_sin).div (hDp 3) (hDne 3)).sub
      (((continuous_const.mul Real.continuous_sin).mul (Real.continuous_cos.pow 2)).div
        (hDp 5) (hDne 5))
  have hg2_cont : Continuous (fun p ↦ (nonstatG2 μ p : ℂ)) := Complex.continuous_ofReal.comp
    ((((continuous_const.mul ((Real.continuous_cos.pow 2).sub (Real.continuous_sin.pow 2))).div
      (continuous_const.mul (hDp 3)) fun p ↦ mul_ne_zero Real.pi_ne_zero (hDne 3 p))).add
      (((continuous_const.mul (Real.continuous_sin.pow 2)).mul (Real.continuous_cos.pow 2)).div
        (continuous_const.mul (hDp 5)) fun p ↦ mul_ne_zero Real.pi_ne_zero (hDne 5 p)))
  have hϕ1_ne : ∀ p ∈ Set.Icc a b, nonstatPhi1 μ v p ≠ 0 :=
    fun p hp ↦ abs_pos.mp (lt_of_lt_of_le hc (hbd p hp))
  have hibp := Asymptotics.norm_oscillatory_nonstationary_ibp2_le (ϕ := nonstatPhi μ v)
    (ϕ' := nonstatPhi1 μ v) (ϕ'' := nonstatPhi2 μ) (ϕ''' := nonstatPhi3 μ)
    (g := fun x ↦ (nonstatG0 μ x : ℂ)) (g' := fun x ↦ (nonstatG1 μ x : ℂ))
    (g'' := fun x ↦ (nonstatG2 μ x : ℂ)) hab hT.ne'
    (fun p _ ↦ hasDerivAt_nonstatPhi hμ v p) (fun p _ ↦ hasDerivAt_nonstatPhi1 hμ v p)
    (fun p _ ↦ hasDerivAt_nonstatPhi2 hμ p) hϕ3_cont.continuousOn hϕ1_ne
    (fun p _ ↦ (hasDerivAt_nonstatG0 hμ p).ofReal_comp)
    (fun p _ ↦ (hasDerivAt_nonstatG1 hμ p).ofReal_comp) hg2_cont.continuousOn
  have hI2_fun : ContinuousOn (fun p ↦ nonstatIBP2 μ v p) (Set.Icc a b) := by
    have hcr : ∀ {f : ℝ → ℝ}, Continuous f → ContinuousOn (fun p ↦ (f p : ℂ)) (Set.Icc a b) :=
      fun hf ↦ (Complex.continuous_ofReal.comp hf).continuousOn
    have hcd : ∀ {f f' : ℝ → ℝ}, (∀ p, HasDerivAt f (f' p) p) →
        ContinuousOn (fun p ↦ (f p : ℂ)) (Set.Icc a b) :=
      fun hd ↦ hcr (continuous_iff_continuousAt.mpr fun p ↦ (hd p).continuousAt)
    have hc1 := hcd (hasDerivAt_nonstatPhi1 hμ v); have hc2 := hcd (hasDerivAt_nonstatPhi2 hμ)
    have hg1 := hcd (hasDerivAt_nonstatG1 hμ)
    have hcg0 := hcr (continuous_nonstatG0 hμ); have hc3 := hcr hϕ3_cont
    have hpow : ∀ (k : ℕ) {p}, p ∈ Set.Icc a b → (nonstatPhi1 μ v p : ℂ) ^ k ≠ 0 :=
      fun k p hp ↦ pow_ne_zero k (Complex.ofReal_ne_zero.mpr (hϕ1_ne p hp))
    simp_rw [nonstatIBP2, Asymptotics.nonstationaryIBP2_def]
    exact (((hg2_cont.continuousOn.div (hc1.pow 2) fun _ ↦ hpow 2).sub
      (((continuousOn_const.mul hg1).mul hc2).div (hc1.pow 3) fun _ ↦ hpow 3)).sub
      ((hcg0.mul hc3).div (hc1.pow 3) fun _ ↦ hpow 3)).add
      (((continuousOn_const.mul hcg0).mul (hc2.pow 2)).div (hc1.pow 4) fun _ ↦ hpow 4)
  let C2 : ℝ := (4 / c ^ 2 + 7 / c ^ 3 + 3 / c ^ 4) / Real.pi
  have hD_cont : Continuous fun p ↦ μ / nonstatD μ p ^ 3 := continuous_const.div (hDp 3) (hDne 3)
  have hint_le : ∫ p in a..b, ‖nonstatIBP2 μ v p‖ ≤ C2 * (Real.pi / μ) := by
    calc ∫ p in a..b, ‖nonstatIBP2 μ v p‖ ≤ ∫ p in a..b, C2 * (μ / nonstatD μ p ^ 3) :=
          intervalIntegral.integral_mono_on hab (hI2_fun.norm.intervalIntegrable_of_Icc hab)
            ((continuous_const.mul hD_cont).intervalIntegrable (μ := volume) a b) fun p hp ↦
              norm_nonstatIBP2_le hc hμ hμ1 (hbd p hp)
      _ = C2 * ∫ p in a..b, μ / nonstatD μ p ^ 3 := intervalIntegral.integral_const_mul _ _
      _ ≤ C2 * (Real.pi / μ) := mul_le_mul_of_nonneg_left
          (integral_mu_div_cube_le hμ ha hab hb) (by have hpi := Real.pi_pos; positivity)
  have hsum := add_le_add (add_le_add
    (norm_nonstatIBP1_div_le hc hμ (hbd b ⟨hab, le_rfl⟩))
    (norm_nonstatIBP1_div_le hc hμ (hbd a ⟨le_rfl, hab⟩))) hint_le
  refine hibp.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  dsimp only [C2]; field_simp [Real.pi_pos.ne', hc.ne', hμ.ne', hT.ne']; ring

end Papers.arxiv_2210_07306
