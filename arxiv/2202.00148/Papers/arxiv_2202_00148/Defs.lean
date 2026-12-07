module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi, "On the degree of
   approximation of continuous functions by a linear transformation of their Fourier series",
   arXiv:2202.00148, https://arxiv.org/abs/2202.00148, DOI: https://doi.org/10.46298/cm.9273.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi,
"On the degree of approximation of continuous functions by a linear transformation of their Fourier
series", arXiv:2202.00148 (v2), https://arxiv.org/abs/2202.00148 (Communications in Mathematics 30
(2022), no. 1, 37-53, DOI: 10.46298/cm.9273). Original paper copyright (c) 2022 Xhevat Z. Krasniqi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Kernels

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Matrix Transformations of Fourier Partial Sums and Integral Representations

This module develops the `2π`-periodic continuous function carrier `C(AddCircle (2 * Real.pi), ℝ)`,
Fourier partial sums `S_k(f; x)`, lower-triangular matrix means `T_{n,A}(f; x)`, second symmetric
differences `ψ_x(t)`, linear-combination Dirichlet kernels `K_n(t)`, kernel bounds, and the
integral representation of `T_{n,A}(f; x) - f(x)` on `[0, π]` for Xhevat Z. Krasniqi, *On the
degree of approximation of continuous functions by a linear transformation of their Fourier series*
(`arXiv:2202.00148v2`).

## Main declarations

* `Papers.arxiv_2202_00148.liftTwoPiPeriodic`, `Papers.arxiv_2202_00148.toComplexCircleMap`:
  lifting continuous `2π`-periodic functions `ℝ → ℝ` to `C(AddCircle (2 * π), ℝ)` and isometric
  complexification.
* `Papers.arxiv_2202_00148.fourierPartialSum`, `Papers.arxiv_2202_00148.matrixTransform`,
  `Papers.arxiv_2202_00148.symDiff`, `Papers.arxiv_2202_00148.matrixKernel`: symmetric real
  Fourier partial sums `S_k(f)`, matrix means `T_{n,A}(f)`, second symmetric differences `ψ_x(t)`,
  and matrix trigonometric kernels `K_n(t)`.
* `Papers.arxiv_2202_00148.abs_matrixKernel_le_pi_div_two_mul_inv`,
  `Papers.arxiv_2202_00148.abs_matrixKernel_le_pi_div_two_mul_succ`: Jordan and small-angle bounds
  for `K_n(t)` on `(0, π]`.
* `Papers.arxiv_2202_00148.fourierPartialSum_sub_apply`,
  `Papers.arxiv_2202_00148.matrixTransform_sub_apply`,
  `Papers.arxiv_2202_00148.abs_matrixTransform_sub_apply_le_split`: integral representation and
  split-interval error bound on `[0, π]`.

## Source correspondence

* `648-Krasniqi-1.tex` (Section 1, lines 27–36):
  * Standing `2π`-periodic continuous carrier, sup-norm `‖·‖`, Fourier partial sums `S_n(f; x)`,
    matrix transform `T_{n,A}(f; x)` — `liftTwoPiPeriodic`, `fourierPartialSum`,
    `matrixTransform`.
* Section 2–3 kernel and difference notation (lines 177–179, 260–274, 316–320):
  * `matrixKernel`, `symDiff`, `matrixTransform_sub_apply`,
    `abs_matrixTransform_sub_apply_le_split`, `abs_matrixKernel_le_pi_div_two_mul_inv`,
    `abs_matrixKernel_le_pi_div_two_mul_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_00148

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. `2π`-Periodic Continuous Functions and Complexification -/

/-- Positivity `0 < 2 * π` scoped to `Papers.arxiv_2202_00148` for `AddCircle (2 * Real.pi)`. -/
scoped instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Lift a continuous `2π`-periodic real function `g : ℝ → ℝ` to `C(AddCircle (2 * π), ℝ)`. -/
def liftTwoPiPeriodic (g : ℝ → ℝ) (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) : C(Circle2Pi, ℝ) :=
  ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩

theorem liftTwoPiPeriodic_def (g : ℝ → ℝ) (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) :
    liftTwoPiPeriodic g hper hcont = ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩ := by rfl

@[simp, grind =] theorem liftTwoPiPeriodic_coe (g : ℝ → ℝ)
    (hper : Function.Periodic g (2 * Real.pi)) (hcont : Continuous g) (x : ℝ) :
    liftTwoPiPeriodic g hper hcont (x : Circle2Pi) = g x := by rfl

/-- The sup-norm of `liftTwoPiPeriodic g hper hcont` equals `sSup (range (fun x ↦ |g x|))`. -/
theorem norm_liftTwoPiPeriodic_eq_sSup (g : ℝ → ℝ) (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) :
    ‖liftTwoPiPeriodic g hper hcont‖ = sSup (Set.range fun x : ℝ ↦ |g x|) := by
  refine le_antisymm ((ContinuousMap.norm_le _ (Real.sSup_nonneg ?_)).mpr fun u ↦ ?_)
    (Real.sSup_le ?_ (norm_nonneg _))
  · rintro _ ⟨x, rfl⟩; exact abs_nonneg _
  · induction u using QuotientAddGroup.induction_on with | H x =>
    have hbdd : BddAbove (Set.range fun y : ℝ ↦ |g y|) := ⟨‖liftTwoPiPeriodic g hper hcont‖, by
      rintro _ ⟨y, rfl⟩
      have hle := (liftTwoPiPeriodic g hper hcont).norm_coe_le_norm (y : Circle2Pi)
      rwa [Real.norm_eq_abs, liftTwoPiPeriodic_coe] at hle⟩
    rw [Real.norm_eq_abs, liftTwoPiPeriodic_coe]
    exact le_csSup hbdd ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hle := (liftTwoPiPeriodic g hper hcont).norm_coe_le_norm (x : Circle2Pi)
    rwa [Real.norm_eq_abs, liftTwoPiPeriodic_coe] at hle

/-- Canonical isometric complexification of `f : C(AddCircle (2 * π), ℝ)` into
`C(AddCircle (2 * π), ℂ)`. -/
def toComplexCircleMap (f : C(Circle2Pi, ℝ)) : C(Circle2Pi, ℂ) :=
  ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

theorem toComplexCircleMap_def (f : C(Circle2Pi, ℝ)) :
    toComplexCircleMap f = ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ := by
  rfl

@[simp, grind =] theorem toComplexCircleMap_apply (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    toComplexCircleMap f x = (f x : ℂ) := by rfl
@[simp, grind =] theorem toComplexCircleMap_zero : toComplexCircleMap 0 = 0 := by ext x; simp
theorem toComplexCircleMap_add (f g : C(Circle2Pi, ℝ)) :
    toComplexCircleMap (f + g) = toComplexCircleMap f + toComplexCircleMap g := by ext x; simp
theorem toComplexCircleMap_sub (f g : C(Circle2Pi, ℝ)) :
    toComplexCircleMap (f - g) = toComplexCircleMap f - toComplexCircleMap g := by ext x; simp

/-- `toComplexCircleMap` preserves the uniform sup-norm. -/
@[simp, grind =] theorem norm_toComplexCircleMap (f : C(Circle2Pi, ℝ)) :
    ‖toComplexCircleMap f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  · simpa only [toComplexCircleMap_apply, Complex.norm_real] using f.norm_coe_le_norm x
  · simpa only [toComplexCircleMap_apply, Complex.norm_real] using
      (toComplexCircleMap f).norm_coe_le_norm x

/-! ### 2. Fourier Partial Sums, Matrix Means, and Integral Representation -/

/-- The `n`-th symmetric Fourier partial sum `S_n(f)` of `f : C(AddCircle (2 * π), ℝ)`. -/
def fourierPartialSum (n : ℕ) (f : C(Circle2Pi, ℝ)) : C(Circle2Pi, ℝ) :=
  ⟨fun x ↦ (AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x).re, by
    rw [AddCircle.circlePartialSum_def]; fun_prop⟩

theorem coe_fourierPartialSum (n : ℕ) (f : C(Circle2Pi, ℝ)) :
    ⇑(fourierPartialSum n f) =
      fun x ↦ (AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x).re := by rfl

@[grind =] theorem fourierPartialSum_apply (n : ℕ) (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    fourierPartialSum n f x = (AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x).re := by
  rfl

@[simp, grind =] theorem fourierPartialSum_zero_right (n : ℕ) : fourierPartialSum n 0 = 0 := by
  ext x
  rw [fourierPartialSum_apply, toComplexCircleMap_zero, ContinuousMap.coe_zero,
    AddCircle.circlePartialSum_zero_fun, Complex.zero_re, ContinuousMap.zero_apply]

private lemma circlePartialSum_toComplexCircleMap_eq_ofReal_integral (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) :
    AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x =
      ((∫ y : Circle2Pi,
          (AddCircle.circleDirichletKernel n y).re * f (x - y) ∂AddCircle.haarAddCircle : ℝ) :
        ℂ) := by
  have hint_f : Integrable (⇑(toComplexCircleMap f)) AddCircle.haarAddCircle :=
    (toComplexCircleMap f).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc_real : Continuous fun y : Circle2Pi ↦
      (AddCircle.circleDirichletKernel n y).re * f (x - y) := by fun_prop
  have hcomm : ∫ y : Circle2Pi,
      (((AddCircle.circleDirichletKernel n y).re * f (x - y) : ℝ) : ℂ) ∂AddCircle.haarAddCircle =
        ((∫ y : Circle2Pi,
          (AddCircle.circleDirichletKernel n y).re * f (x - y) ∂AddCircle.haarAddCircle : ℝ) :
          ℂ) := by
    simpa using Complex.ofRealCLM.integral_comp_comm
      (hc_real.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [AddCircle.circlePartialSum_eq_circleConv n hint_f x, AddCircle.circleConv_apply, ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [toComplexCircleMap_apply, smul_eq_mul]
  conv_lhs => arg 1; rw [← AddCircle.ofReal_re_circleDirichletKernel]
  rw [Complex.ofReal_mul]

/-- The complex symmetric Fourier partial sum of `f : C(AddCircle (2 * π), ℝ)` has zero imaginary
part everywhere. -/
@[simp, grind =] theorem circlePartialSum_toComplexCircleMap_im (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) : (AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x).im = 0 := by
  rw [circlePartialSum_toComplexCircleMap_eq_ofReal_integral, Complex.ofReal_im]

/-- Coercing `fourierPartialSum n f x` to `ℂ` recovers `AddCircle.circlePartialSum` on the
complexification of `f`. -/
@[simp, grind =] theorem ofReal_fourierPartialSum_apply (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) :
    (fourierPartialSum n f x : ℂ) = AddCircle.circlePartialSum n (⇑(toComplexCircleMap f)) x := by
  rw [fourierPartialSum_apply, circlePartialSum_toComplexCircleMap_eq_ofReal_integral,
    Complex.ofReal_re]

/-- Haar convolution representation of `fourierPartialSum` on `AddCircle (2 * π)`. -/
theorem fourierPartialSum_eq_haarIntegral (n : ℕ) (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    fourierPartialSum n f x =
      ∫ y : Circle2Pi,
        (AddCircle.circleDirichletKernel n y).re * f (x - y) ∂AddCircle.haarAddCircle := by
  rw [fourierPartialSum_apply, circlePartialSum_toComplexCircleMap_eq_ofReal_integral,
    Complex.ofReal_re]

private lemma integral_re_circleDirichletKernel (n : ℕ) :
    ∫ y : Circle2Pi, (AddCircle.circleDirichletKernel n y).re ∂AddCircle.haarAddCircle = 1 := by
  have hint : Integrable (AddCircle.circleDirichletKernel (T := 2 * Real.pi) n)
      AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleDirichletKernel n).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hcomm : ∫ y : Circle2Pi, (AddCircle.circleDirichletKernel n y).re ∂AddCircle.haarAddCircle =
      (∫ y : Circle2Pi, AddCircle.circleDirichletKernel n y ∂AddCircle.haarAddCircle).re := by
    simpa using Complex.reCLM.integral_comp_comm hint
  rw [hcomm, AddCircle.integral_circleDirichletKernel, Complex.one_re]

/-- Every Fourier partial sum of a constant function reproduces that constant. -/
@[simp, grind =] theorem fourierPartialSum_const (n : ℕ) (c : ℝ) :
    fourierPartialSum n (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  ext x
  rw [fourierPartialSum_eq_haarIntegral]
  simp_rw [ContinuousMap.const_apply]
  rw [integral_mul_const, integral_re_circleDirichletKernel, one_mul]

/-- Matrix transformation `T_{n,A}(f)(x) = ∑_{k = 0}^n a_{n,k} S_k(f)(x)` in
`C(AddCircle (2 * π), ℝ)`. -/
def matrixTransform (a : ℕ → ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) : C(Circle2Pi, ℝ) :=
  ∑ k ∈ Finset.range (n + 1), a n k • fourierPartialSum k f

theorem matrixTransform_def (a : ℕ → ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) :
    matrixTransform a n f = ∑ k ∈ Finset.range (n + 1), a n k • fourierPartialSum k f := by rfl

@[simp, grind =] theorem matrixTransform_apply (a : ℕ → ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) :
    matrixTransform a n f x = ∑ k ∈ Finset.range (n + 1), a n k * fourierPartialSum k f x := by
  simp [matrixTransform]

@[simp, grind =] theorem matrixTransform_zero_right (a : ℕ → ℕ → ℝ) (n : ℕ) :
    matrixTransform a n 0 = 0 := by ext x; simp

/-- Second symmetric spatial difference `ψ_x(t) = (1 / 2) * (f (x + t) + f (x - t) - 2 * f x)`. -/
def symDiff (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f (x + (t : Circle2Pi)) + f (x - (t : Circle2Pi)) - 2 * f x)

theorem symDiff_def (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) (t : ℝ) :
    symDiff f x t =
      (1 / 2 : ℝ) * (f (x + (t : Circle2Pi)) + f (x - (t : Circle2Pi)) - 2 * f x) := by rfl

@[simp, grind =] theorem symDiff_zero_right (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    symDiff f x 0 = 0 := by simp only [symDiff, QuotientAddGroup.mk_zero, add_zero, sub_zero]; ring

@[simp, grind =] theorem symDiff_neg_right (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) (t : ℝ) :
    symDiff f x (-t) = symDiff f x t := by
  simp only [symDiff, QuotientAddGroup.mk_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Continuity of `t ↦ symDiff f x t` on `ℝ`. -/
@[fun_prop] theorem continuous_symDiff (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    Continuous (symDiff f x) := by
  rw [funext (symDiff_def f x)]
  have hmk : Continuous ((↑) : ℝ → Circle2Pi) := AddCircle.continuous_mk' (2 * Real.pi)
  exact continuous_const.mul
    (((f.continuous.comp (continuous_const.add hmk)).add
      (f.continuous.comp (continuous_const.sub hmk))).sub continuous_const)

/-- Matrix trigonometric kernel
`K_n(t) = ∑_{k = 0}^n a_{n,k} * (sin ((k + 1 / 2) * t) / (2 * sin (t / 2)))`. -/
def matrixKernel (a : ℕ → ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))

theorem matrixKernel_def (a : ℕ → ℕ → ℝ) (n : ℕ) (t : ℝ) :
    matrixKernel a n t =
      ∑ k ∈ Finset.range (n + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := by rfl

private lemma sin_half_pos_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 < Real.sin (t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])

private lemma inv_two_mul_sin_half_le {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    (2 * Real.sin (t / 2))⁻¹ ≤ (Real.pi / 2) * t⁻¹ := by
  have hj := Real.mul_le_sin (by linarith [ht.1] : 0 ≤ t / 2)
    (by linarith [ht.2] : t / 2 ≤ Real.pi / 2)
  have hpos : 0 < 2 * (2 / Real.pi * (t / 2)) := by
    have := ht.1; have := Real.pi_pos; positivity
  refine (inv_anti₀ hpos (mul_le_mul_of_nonneg_left hj zero_le_two)).trans_eq ?_
  field_simp [Real.pi_ne_zero, ht.1.ne']

private lemma dirichletHalf_eq_re_of_mem_Ioc (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)) =
      (AddCircle.circleDirichletKernel k (t : Circle2Pi)).re / 2 := by
  have harg₁ : Real.pi * t / (2 * Real.pi) = t / 2 := by field_simp [Real.pi_ne_zero]
  have harg₂ : (2 * (k : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((k : ℝ) + 1 / 2) * t := by
    field_simp [Real.pi_ne_zero]
  have hsin_ne : Real.sin (Real.pi * t / (2 * Real.pi)) ≠ 0 := by
    rw [harg₁]; exact (sin_half_pos_of_mem_Ioc ht).ne'
  rw [AddCircle.circleDirichletKernel_coe_of_sin_ne_zero k hsin_ne, Complex.ofReal_re, harg₁,
    harg₂, div_div]
  ring

/-- On `(0, π]`, `matrixKernel a n t` agrees with the linear combination of half real parts of
`AddCircle.circleDirichletKernel`. -/
theorem matrixKernel_eq_sum_circleDirichletKernel_of_mem_Ioc (a : ℕ → ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 Real.pi) :
    matrixKernel a n t =
      ∑ k ∈ Finset.range (n + 1),
        a n k * ((AddCircle.circleDirichletKernel k (t : Circle2Pi)).re / 2) := by
  rw [matrixKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dirichletHalf_eq_re_of_mem_Ioc k ht]

/-- Jordan bound `|K_n(t)| ≤ (π / 2) * t⁻¹` on `(0, π]` for nonnegative row-normalized weights. -/
theorem abs_matrixKernel_le_pi_div_two_mul_inv {a : ℕ → ℕ → ℝ} {n : ℕ}
    (ha_nn : ∀ k ≤ n, 0 ≤ a n k) (hrow : ∑ k ∈ Finset.range (n + 1), a n k = 1) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤ (Real.pi / 2) * t⁻¹ := by
  have hsin_pos : 0 < 2 * Real.sin (t / 2) := mul_pos zero_lt_two (sin_half_pos_of_mem_Ioc ht)
  rw [matrixKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ k ∈ Finset.range (n + 1),
      |a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
        ∑ k ∈ Finset.range (n + 1), a n k * ((Real.pi / 2) * t⁻¹) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_nn := ha_nn k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [abs_mul, abs_of_nonneg hk_nn, abs_div, abs_of_pos hsin_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (inv_nonneg.mpr hsin_pos.le) (Real.abs_sin_le_one _)).trans
        (inv_two_mul_sin_half_le ht)) hk_nn
  exact hle.trans_eq (by rw [← Finset.sum_mul, hrow, one_mul])

/-- Uniform small-angle bound `|K_n(t)| ≤ (π / 2) * (n + 1)` on `(0, π]` for nonnegative
row-normalized weights. -/
theorem abs_matrixKernel_le_pi_div_two_mul_succ {a : ℕ → ℕ → ℝ} {n : ℕ}
    (ha_nn : ∀ k ≤ n, 0 ≤ a n k) (hrow : ∑ k ∈ Finset.range (n + 1), a n k = 1) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤ (Real.pi / 2) * ((n : ℝ) + 1) := by
  have hsin_pos : 0 < 2 * Real.sin (t / 2) := mul_pos zero_lt_two (sin_half_pos_of_mem_Ioc ht)
  rw [matrixKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ k ∈ Finset.range (n + 1),
      |a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
        ∑ k ∈ Finset.range (n + 1), a n k * ((Real.pi / 2) * ((n : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk_nn := ha_nn k hkn
    have harg_le : |((k : ℝ) + 1 / 2) * t| ≤ ((n : ℝ) + 1) * t := by
      rw [abs_of_pos (mul_pos (by positivity) ht.1)]
      exact mul_le_mul_of_nonneg_right (by linarith [show (k : ℝ) ≤ n from Nat.cast_le.mpr hkn])
        ht.1.le
    have hquot : |Real.sin (((k : ℝ) + 1 / 2) * t)| * (2 * Real.sin (t / 2))⁻¹ ≤
        (Real.pi / 2) * ((n : ℝ) + 1) :=
      (mul_le_mul (Real.abs_sin_le_abs.trans harg_le) (inv_two_mul_sin_half_le ht)
        (inv_nonneg.mpr hsin_pos.le) (mul_nonneg (by positivity) ht.1.le)).trans_eq
        (by field_simp [ht.1.ne'])
    rw [abs_mul, abs_of_nonneg hk_nn, abs_div, abs_of_pos hsin_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hquot hk_nn
  exact hle.trans_eq (by rw [← Finset.sum_mul, hrow, one_mul])

private lemma uIoc_subset_Ioc_zero_pi {u v : ℝ} (hu : u ∈ Set.Icc 0 Real.pi)
    (hv : v ∈ Set.Icc 0 Real.pi) : Set.uIoc u v ⊆ Set.Ioc 0 Real.pi := fun _ ht ↦ by
  rcases Set.mem_uIoc.mp ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨lt_of_le_of_lt hu.1 h₁, h₂.trans hv.2⟩
  · exact ⟨lt_of_le_of_lt hv.1 h₁, h₂.trans hu.2⟩

private lemma continuous_smoothMatrixKernel (a : ℕ → ℕ → ℝ) (n : ℕ) :
    Continuous fun t : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        a n k * ((AddCircle.circleDirichletKernel k (t : Circle2Pi)).re / 2) := by
  have hmk : Continuous ((↑) : ℝ → Circle2Pi) := AddCircle.continuous_mk' (2 * Real.pi)
  fun_prop

/-- `matrixKernel a n` is interval-integrable on `u..v` for every `u, v ∈ [0, π]`. -/
theorem intervalIntegrable_matrixKernel (a : ℕ → ℕ → ℝ) (n : ℕ) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi) :
    IntervalIntegrable (matrixKernel a n) MeasureTheory.volume u v :=
  ((continuous_smoothMatrixKernel a n).intervalIntegrable u v).congr fun _ ht ↦
    (matrixKernel_eq_sum_circleDirichletKernel_of_mem_Ioc a n
      (uIoc_subset_Ioc_zero_pi hu hv ht)).symm

/-- `t ↦ symDiff f x t * matrixKernel a n t` is interval-integrable on `u..v` (`u, v ∈ [0, π]`). -/
theorem intervalIntegrable_symDiff_mul_matrixKernel (a : ℕ → ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) {u v : ℝ} (hu : u ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi) :
    IntervalIntegrable (fun t ↦ symDiff f x t * matrixKernel a n t) MeasureTheory.volume u v := by
  have hc := (continuous_symDiff f x).mul (continuous_smoothMatrixKernel a n)
  exact (hc.intervalIntegrable u v).congr fun t ht ↦ by
    change symDiff f x t * _ = _
    rw [matrixKernel_eq_sum_circleDirichletKernel_of_mem_Ioc a n
      (uIoc_subset_Ioc_zero_pi hu hv ht)]

/-- `t ↦ |symDiff f x t| * |matrixKernel a n t|` is interval-integrable on `u..v` for
`u, v ∈ [0, π]`. -/
theorem intervalIntegrable_abs_symDiff_mul_abs_matrixKernel (a : ℕ → ℕ → ℝ) (n : ℕ)
    (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) {u v : ℝ} (hu : u ∈ Set.Icc 0 Real.pi)
    (hv : v ∈ Set.Icc 0 Real.pi) :
    IntervalIntegrable (fun t ↦ |symDiff f x t| * |matrixKernel a n t|)
      MeasureTheory.volume u v :=
  (intervalIntegrable_symDiff_mul_matrixKernel a n f x hu hv).norm.congr fun _ _ ↦ by
    simp only [Real.norm_eq_abs, abs_mul]

private lemma haarIntegral_eq_intervalIntegral_zero_pi {g : Circle2Pi → ℝ} (hg : Continuous g) :
    ∫ y : Circle2Pi, g y ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..Real.pi, (g (t : Circle2Pi) + g (-(t : Circle2Pi))) := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul]; congr 1
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) g,
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set G : ℝ → ℝ := fun t ↦ g (t : Circle2Pi)
  have hG : Continuous G := hg.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hG_neg : Continuous fun t : ℝ ↦ G (-t) := hG.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (-Real.pi) 0) (hG.intervalIntegrable 0 Real.pi)]
  have hneg : ∫ t in (-Real.pi)..(0 : ℝ), G t = ∫ t in (0 : ℝ)..Real.pi, G (-t) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := G) (a := 0) (b := Real.pi)).symm
  rw [hneg, add_comm, ← intervalIntegral.integral_add (hG.intervalIntegrable 0 Real.pi)
    (hG_neg.intervalIntegrable 0 Real.pi)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [G]; rw [QuotientAddGroup.mk_neg]

/-- Integral representation of the Fourier partial sum error `S_k(f; x) - f(x)` on `[0, π]`. -/
theorem fourierPartialSum_sub_apply (k : ℕ) (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    fourierPartialSum k f x - f x =
      (2 / Real.pi) *
        ∫ t in (0 : ℝ)..Real.pi,
          symDiff f x t * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := by
  have hfx : f x =
      ∫ y : Circle2Pi, (AddCircle.circleDirichletKernel k y).re * f x ∂AddCircle.haarAddCircle := by
    rw [integral_mul_const, integral_re_circleDirichletKernel, one_mul]
  conv_lhs => rhs; rw [hfx]
  rw [fourierPartialSum_eq_haarIntegral]
  have hc₁ : Continuous fun y : Circle2Pi ↦ (AddCircle.circleDirichletKernel k y).re * f (x - y) :=
    by fun_prop
  have hc₂ : Continuous fun y : Circle2Pi ↦ (AddCircle.circleDirichletKernel k y).re * f x := by
    fun_prop
  have hc₃ : Continuous fun y : Circle2Pi ↦
      (AddCircle.circleDirichletKernel k y).re * (f (x - y) - f x) := by fun_prop
  rw [← integral_sub (hc₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc₂.integrable_of_hasCompactSupport (.of_compactSpace _)),
    show (fun y : Circle2Pi ↦ (AddCircle.circleDirichletKernel k y).re * f (x - y) -
        (AddCircle.circleDirichletKernel k y).re * f x) =
      fun y ↦ (AddCircle.circleDirichletKernel k y).re * (f (x - y) - f x) by ext y; ring,
    haarIntegral_eq_intervalIntegral_zero_pi hc₃]
  have hint_congr :
      (∫ t in (0 : ℝ)..Real.pi,
        ((AddCircle.circleDirichletKernel k (t : Circle2Pi)).re * (f (x - (t : Circle2Pi)) - f x) +
          (AddCircle.circleDirichletKernel k (-(t : Circle2Pi))).re *
            (f (x - -(t : Circle2Pi)) - f x))) =
      4 * ∫ t in (0 : ℝ)..Real.pi,
        symDiff f x t * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at ht
    rw [AddCircle.circleDirichletKernel_neg, sub_neg_eq_add, dirichletHalf_eq_re_of_mem_Ioc k ht,
      symDiff_def]
    ring
  rw [hint_congr]; field_simp [Real.pi_ne_zero]; ring

/-- **Integral representation of the matrix-mean approximation error**: when row `n` has unit sum
`∑_{k = 0}^n a_{n,k} = 1`, `T_{n,A}(f; x) - f(x) = (2 / π) * ∫_0^π ψ_x(t) * K_n(t) dt`. -/
theorem matrixTransform_sub_apply {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hrow : ∑ k ∈ Finset.range (n + 1), a n k = 1) (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) :
    matrixTransform a n f x - f x =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, symDiff f x t * matrixKernel a n t := by
  have hfx : f x = ∑ k ∈ Finset.range (n + 1), a n k * f x := by
    rw [← Finset.sum_mul, hrow, one_mul]
  calc
    matrixTransform a n f x - f x
        = ∑ k ∈ Finset.range (n + 1), a n k * (fourierPartialSum k f x - f x) := by
          rw [matrixTransform_apply]; conv_lhs => rhs; rw [hfx]
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 / Real.pi) * ∑ k ∈ Finset.range (n + 1),
          ∫ t in (0 : ℝ)..Real.pi,
            a n k * (symDiff f x t *
              (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))) := by
          simp_rw [fourierPartialSum_sub_apply, intervalIntegral.integral_const_mul]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, symDiff f x t * matrixKernel a n t := by
          congr 1
          have hmk : Continuous ((↑) : ℝ → Circle2Pi) := AddCircle.continuous_mk' (2 * Real.pi)
          have hint : ∀ k ∈ Finset.range (n + 1),
              IntervalIntegrable (fun t ↦ a n k * (symDiff f x t *
                (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))))
                MeasureTheory.volume 0 Real.pi := fun k _ ↦ by
            have hc : Continuous fun t : ℝ ↦ a n k * (symDiff f x t *
                ((AddCircle.circleDirichletKernel k (t : Circle2Pi)).re / 2)) := by fun_prop
            refine (hc.intervalIntegrable 0 Real.pi).congr fun t ht ↦ ?_
            rw [Set.uIoc_of_le Real.pi_pos.le] at ht; rw [dirichletHalf_eq_re_of_mem_Ioc k ht]
          rw [← intervalIntegral.integral_finsetSum hint]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [matrixKernel]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise split-integral upper bound on `|T_{n,A}(f; x) - f(x)|` at any cut point
`c ∈ [0, π]`. -/
theorem abs_matrixTransform_sub_apply_le_split {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hrow : ∑ k ∈ Finset.range (n + 1), a n k = 1) (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) {c : ℝ}
    (hc : c ∈ Set.Icc 0 Real.pi) :
    |matrixTransform a n f x - f x| ≤
      (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
        ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  rw [matrixTransform_sub_apply hrow f x, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
  gcongr
  calc
    |∫ t in (0 : ℝ)..Real.pi, symDiff f x t * matrixKernel a n t|
        ≤ ∫ t in (0 : ℝ)..Real.pi, |symDiff f x t * matrixKernel a n t| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ = ∫ t in (0 : ℝ)..Real.pi, |symDiff f x t| * |matrixKernel a n t| := by simp_rw [abs_mul]
    _ = (∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
          ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t| :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x h0 hc)
            (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x hc hpi)).symm

end Papers.arxiv_2202_00148
