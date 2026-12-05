module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.FourierTransform

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Exponentials and Regularized Fourier Inversion

This module defines the right- and left-supported exponential functions `piecewisePosExp` and
`piecewiseNegExp`, the left-supported step function `heavisideNeg` and its exponentially damped
regularization `heavisideNegReg`, establishes their $L^1$ integrability and closed-form physics
Fourier transforms, expresses `rescaledExpWinIntegral` both as an all-space integral of piecewise
factors and as an $(m + n + 1)$-fold convolution at zero, and derives the regularized inverse
Fourier integral formula.

All results are proved under standard Lean axioms.

## Main declarations

- **Piecewise exponentials and step regularizations**: `piecewisePosExp`, `piecewiseNegExp`,
  `heavisideNeg`, `heavisideNegReg`, together with `_def` and `@[simp]` evaluation lemmas.
- **Integrability and Fourier transforms**: `integrable_piecewisePosExp`,
  `integrable_piecewiseNegExp`, `integrable_heavisideNegReg`, `fourierTransform_piecewisePosExp`,
  `fourierTransform_piecewiseNegExp`, `fourierTransform_heavisideNegReg`.
- **Product integrals and iterated convolutions**: `integrable_fin_prod`,
  `iteratedConv_ab_eq_prod_integral`, `rescaledExpWinIntegral_eq_piecewiseIntegral`,
  `rescaledExpWinIntegral_eq_iteratedConv`.
- **Regularized Fourier transform and inversion**: `fourierTransform_regularizedConv_eq`,
  `integrable_inv_one_add_I_prod`, `regularizedConv_eq_realIntegral`.

## Source correspondence

- Section 4.1, Eqs. (4.5)–(4.7), (4.11): `piecewisePosExp`, `piecewiseNegExp`, `heavisideNeg`,
  `heavisideNegReg`.
- Section 4.1, Eq. (4.8): `rescaledExpWinIntegral_eq_piecewiseIntegral`.
- Section 4.1, Eq. (4.9): `rescaledExpWinIntegral_eq_iteratedConv`.
- Section 4.1, Eq. (4.12): `fourierTransform_heavisideNegReg`.
- Section 4.1, Eq. (4.13): `fourierTransform_regularizedConv_eq`.
- Section 4.1, Eq. (4.14): `regularizedConv_eq_realIntegral`.

## Formalization Notes

None in the formalized statements covered in this module.
-/

public section

namespace Papers.arxiv_2211_09709

open Complex ENNReal Filter MeasureTheory Metric Set Topology
open scoped Convolution FourierTransform Interval Real

noncomputable section

/-! ### Piecewise Exponentials and Step Regularization -/

/-- Right-supported exponential function equal to `exp(-x / a)` for `x > 0` and `0` for `x ≤ 0`. -/
def piecewisePosExp (a x : ℝ) : ℂ :=
  if 0 < x then (Real.exp (-x / a) : ℂ) else 0

/-- Definitional equation for `piecewisePosExp`. -/
theorem piecewisePosExp_def (a x : ℝ) :
    piecewisePosExp a x = if 0 < x then (Real.exp (-x / a) : ℂ) else 0 := by rfl

/-- Evaluation of `piecewisePosExp a x` on the positive half-line `x > 0`. -/
@[simp] theorem piecewisePosExp_of_pos {a x : ℝ} (hx : 0 < x) :
    piecewisePosExp a x = (Real.exp (-x / a) : ℂ) := by
  rw [piecewisePosExp_def]; exact ite_eq_left_iff.mpr fun h => absurd hx h

/-- Vanishing of `piecewisePosExp a x` on the nonpositive half-line `x ≤ 0`. -/
@[simp] theorem piecewisePosExp_of_nonpos {a x : ℝ} (hx : x ≤ 0) :
    piecewisePosExp a x = 0 := by
  rw [piecewisePosExp_def]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hx)

/-- Left-supported exponential function equal to `exp(x / b)` for `x < 0` and `0` for `x ≥ 0`. -/
def piecewiseNegExp (b x : ℝ) : ℂ :=
  if x < 0 then (Real.exp (x / b) : ℂ) else 0

/-- Definitional equation for `piecewiseNegExp`. -/
theorem piecewiseNegExp_def (b x : ℝ) :
    piecewiseNegExp b x = if x < 0 then (Real.exp (x / b) : ℂ) else 0 := by rfl

/-- Evaluation of `piecewiseNegExp b x` on the negative half-line `x < 0`. -/
@[simp] theorem piecewiseNegExp_of_neg {b x : ℝ} (hx : x < 0) :
    piecewiseNegExp b x = (Real.exp (x / b) : ℂ) := by
  rw [piecewiseNegExp_def]; exact ite_eq_left_iff.mpr fun h => absurd hx h

/-- Vanishing of `piecewiseNegExp b x` on the nonnegative half-line `x ≥ 0`. -/
@[simp] theorem piecewiseNegExp_of_nonneg {b x : ℝ} (hx : 0 ≤ x) :
    piecewiseNegExp b x = 0 := by
  rw [piecewiseNegExp_def]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hx)

/-- Left-supported indicator function equal to `1` for `x < 0` and `0` for `x ≥ 0`. -/
def heavisideNeg (x : ℝ) : ℂ := if x < 0 then 1 else 0

/-- Definitional equation for `heavisideNeg`. -/
theorem heavisideNeg_def (x : ℝ) : heavisideNeg x = if x < 0 then 1 else 0 := by rfl

/-- Evaluation of `heavisideNeg x` for `x < 0`. -/
@[simp] theorem heavisideNeg_of_neg {x : ℝ} (hx : x < 0) : heavisideNeg x = 1 := by
  rw [heavisideNeg_def]; exact ite_eq_left_iff.mpr fun h => absurd hx h

/-- Vanishing of `heavisideNeg x` for `x ≥ 0`. -/
@[simp] theorem heavisideNeg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideNeg x = 0 := by
  rw [heavisideNeg_def]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hx)

/-- Exponentially damped left-supported step function equal to `exp(ε x)` for `x < 0` and `0`
for `x ≥ 0`. -/
def heavisideNegReg (ε x : ℝ) : ℂ := if x < 0 then (Real.exp (ε * x) : ℂ) else 0

/-- Definitional equation for `heavisideNegReg`. -/
theorem heavisideNegReg_def (ε x : ℝ) :
    heavisideNegReg ε x = if x < 0 then (Real.exp (ε * x) : ℂ) else 0 := by rfl

/-- Evaluation of `heavisideNegReg ε x` for `x < 0`. -/
@[simp] theorem heavisideNegReg_of_neg {ε x : ℝ} (hx : x < 0) :
    heavisideNegReg ε x = (Real.exp (ε * x) : ℂ) := by
  rw [heavisideNegReg_def]; exact ite_eq_left_iff.mpr fun h => absurd hx h

/-- Vanishing of `heavisideNegReg ε x` for `x ≥ 0`. -/
@[simp] theorem heavisideNegReg_of_nonneg {ε x : ℝ} (hx : 0 ≤ x) :
    heavisideNegReg ε x = 0 := by
  rw [heavisideNegReg_def]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hx)

private lemma piecewisePosExp_eq_indicator (a : ℝ) :
    piecewisePosExp a = (Ioi (0 : ℝ)).indicator (fun x : ℝ => Complex.exp ((-(a⁻¹ : ℂ)) * x)) := by
  ext x; by_cases hx : 0 < x
  · rw [piecewisePosExp_of_pos hx, indicator_of_mem hx, Complex.ofReal_exp]
    congr 1; push_cast; ring
  · rw [piecewisePosExp_of_nonpos (not_lt.mp hx), indicator_of_notMem hx]

private lemma piecewiseNegExp_eq_comp_neg (b : ℝ) :
    piecewiseNegExp b = fun x => piecewisePosExp b (-x) := by
  ext x; by_cases hx : x < 0
  · rw [piecewiseNegExp_of_neg hx, piecewisePosExp_of_pos (neg_pos.mpr hx), neg_neg]
  · rw [piecewiseNegExp_of_nonneg (not_lt.mp hx),
      piecewisePosExp_of_nonpos (neg_nonpos.mpr (not_lt.mp hx))]

private lemma heavisideNegReg_eq_comp_neg (ε : ℝ) :
    heavisideNegReg ε = fun x => piecewisePosExp ε⁻¹ (-x) := by
  ext x; by_cases hx : x < 0
  · rw [heavisideNegReg_of_neg hx, piecewisePosExp_of_pos (neg_pos.mpr hx), neg_neg, div_inv_eq_mul,
      mul_comm]
  · rw [heavisideNegReg_of_nonneg (not_lt.mp hx),
      piecewisePosExp_of_nonpos (neg_nonpos.mpr (not_lt.mp hx))]

/-- Integrability of `piecewisePosExp a` on `ℝ` for `a > 0`. -/
theorem integrable_piecewisePosExp {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (piecewisePosExp a) := by
  rw [piecewisePosExp_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simpa using inv_pos.mpr ha) 0

/-- Integrability of `piecewiseNegExp b` on `ℝ` for `b > 0`. -/
theorem integrable_piecewiseNegExp {b : ℝ} (hb : 0 < b) :
    MeasureTheory.Integrable (piecewiseNegExp b) := by
  rw [piecewiseNegExp_eq_comp_neg]; exact (integrable_piecewisePosExp hb).comp_neg

/-- Integrability of `heavisideNegReg ε` on `ℝ` for `ε > 0`. -/
theorem integrable_heavisideNegReg {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (heavisideNegReg ε) := by
  rw [heavisideNegReg_eq_comp_neg]; exact (integrable_piecewisePosExp (inv_pos.mpr hε)).comp_neg

private lemma fourierTransform_comp_neg (f : ℝ → ℂ) (t : ℝ) :
    fourierTransform (fun x => f (-x)) t = fourierTransform f (-t) := by
  rw [fourierTransform_def, fourierTransform_def,
    ← integral_neg_eq_self (fun x : ℝ => f x * Complex.exp (-Complex.I * (-t : ℝ) * x))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  push_cast; ring_nf

/-- Fourier transform of `piecewisePosExp a` for `a > 0`. -/
theorem fourierTransform_piecewisePosExp {a : ℝ} (ha : 0 < a) (t : ℝ) :
    fourierTransform (piecewisePosExp a) t = (a : ℂ) / (1 + Complex.I * a * t) := by
  rw [fourierTransform_def, piecewisePosExp_eq_indicator]
  have hind : (fun x : ℝ =>
      (Ioi (0 : ℝ)).indicator (fun y : ℝ => Complex.exp ((-(a⁻¹ : ℂ)) * y)) x *
        Complex.exp (-Complex.I * t * x)) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ =>
        Complex.exp ((-(a⁻¹ : ℂ) - Complex.I * t) * x)) := by
    ext x; by_cases hx : 0 < x
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← Complex.exp_add]; congr 1; ring
    · simp [hx]
  rw [hind, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi]
  · have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hdenom : (1 : ℂ) + Complex.I * a * t ≠ 0 := fun h => by
      have hre := congrArg Complex.re h; simp at hre
    have hneg_denom : -(a⁻¹ : ℂ) - Complex.I * t ≠ 0 := fun h => by
      have h1 := congrArg ((a : ℂ) * ·) h
      rw [mul_sub, mul_neg, mul_inv_cancel₀ ha', mul_zero] at h1
      apply hdenom; linear_combination -h1
    have hinv : (-(a⁻¹ : ℂ) - Complex.I * t)⁻¹ = -(a : ℂ) / (1 + Complex.I * a * t) := by
      rw [inv_eq_one_div, div_eq_div_iff hneg_denom hdenom]; field_simp; ring
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div, one_div, hinv, ← neg_div, neg_neg]
  · simpa using inv_pos.mpr ha

/-- Fourier transform of `piecewiseNegExp b` for `b > 0`. -/
theorem fourierTransform_piecewiseNegExp {b : ℝ} (hb : 0 < b) (t : ℝ) :
    fourierTransform (piecewiseNegExp b) t = (b : ℂ) / (1 - Complex.I * b * t) := by
  rw [piecewiseNegExp_eq_comp_neg, fourierTransform_comp_neg,
    fourierTransform_piecewisePosExp hb (-t)]
  push_cast; ring

/-- Closed-form physics Fourier transform of `heavisideNegReg ε` for `ε > 0`. -/
theorem fourierTransform_heavisideNegReg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    fourierTransform (heavisideNegReg ε) t = 1 / ((ε : ℂ) - Complex.I * t) := by
  rw [heavisideNegReg_eq_comp_neg, fourierTransform_comp_neg,
    fourierTransform_piecewisePosExp (inv_pos.mpr hε) (-t)]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hdenom : (ε : ℂ) - Complex.I * t ≠ 0 := fun h => by
    have hre := congrArg Complex.re h; simp [hε.ne'] at hre
  push_cast; field_simp; rw [← sub_eq_add_neg, div_self hdenom]

/-- Product over `Fin k` of coordinatewise integrable functions is integrable on `Fin k → ℝ`. -/
theorem integrable_fin_prod {E : Type*} [NormedCommRing E] {k : ℕ} (f : Fin k → ℝ → E)
    (hf : ∀ i, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun w : Fin k → ℝ => ∏ i, f i (w i)) := by
  induction k with
  | zero => simp only [Fin.prod_univ_zero]; exact integrable_const 1
  | succ k ih =>
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
      have hfun : (fun z : ℝ × (Fin k → ℝ) =>
          ∏ i : Fin (k + 1),
            f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z i)) =
          fun z : ℝ × (Fin k → ℝ) => f 0 z.1 * ∏ i : Fin k, f i.succ (z.2 i) := by
        ext ⟨y, w⟩; rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      change MeasureTheory.Integrable (fun z : ℝ × (Fin k → ℝ) =>
        ∏ i : Fin (k + 1),
          f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z i)) volume
      rw [hfun]; exact (hf 0).mul_prod (ih (fun i => f i.succ) (fun i => hf i.succ))

private lemma iteratedConv_ofFn_append_singleton {k : ℕ} (f : Fin k → ℝ → ℂ)
    (hf : ∀ i, MeasureTheory.Integrable (f i)) (h : ℝ → ℂ) (hh_meas : Measurable h)
    {M : ℝ} (hh_bdd : ∀ z, ‖h z‖ ≤ M) (x : ℝ) :
    iteratedConv (List.ofFn f ++ [h]) x =
      ∫ v : Fin k → ℝ, (∏ i : Fin k, f i (v i)) * h (x - ∑ i : Fin k, v i) := by
  induction k generalizing x with
  | zero =>
      simp only [List.ofFn_zero, List.nil_append, iteratedConv_singleton, Fin.prod_univ_zero,
        Fin.sum_univ_zero, one_mul, sub_zero, integral_const]
      rw [Measure.real_def, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
  | succ k ih =>
      have hne : List.ofFn (fun i : Fin k => f i.succ) ++ [h] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil h [])
      rw [List.ofFn_succ, List.cons_append, iteratedConv_cons (f 0) hne, convolution_mul]
      simp_rw [ih (fun i => f i.succ) (fun i => hf i.succ) (x - _), ← integral_const_mul]
      have hM : 0 ≤ M := (norm_nonneg _).trans (hh_bdd 0)
      have hF_int : MeasureTheory.Integrable (fun z : ℝ × (Fin k → ℝ) =>
          (f 0 z.1 * ∏ i : Fin k, f i.succ (z.2 i)) * h (x - (z.1 + ∑ i : Fin k, z.2 i)))
          (volume.prod volume) := by
        have haesm : AEStronglyMeasurable (fun z : ℝ × (Fin k → ℝ) =>
            (f 0 z.1 * ∏ i : Fin k, f i.succ (z.2 i)) * h (x - (z.1 + ∑ i : Fin k, z.2 i)))
            (volume.prod volume) :=
          ((hf 0).1.comp_fst.mul (integrable_fin_prod (fun i => f i.succ)
            (fun i => hf i.succ)).1.comp_snd).mul
            (hh_meas.comp (measurable_const.sub (measurable_fst.add
              (Finset.measurable_sum Finset.univ fun i _ =>
                (measurable_pi_apply i).comp measurable_snd)))).aestronglyMeasurable
        refine ((hf 0).norm.mul_prod
          (integrable_fin_prod (fun i => fun y => ‖f i.succ y‖)
            (fun i => (hf i.succ).norm))).const_mul M |>.mono haesm
          (ae_of_all _ fun ⟨y, w⟩ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_prod, norm_mul, Real.norm_of_nonneg hM,
          Real.norm_of_nonneg (by positivity), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hh_bdd _) (by positivity)
      simp_rw [← mul_assoc, ← sub_add_eq_sub_sub]
      rw [← integral_prod _ hF_int]
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      rw [← hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun ⟨y, w⟩ => ?_)
      have hprod : (∏ i : Fin (k + 1),
          f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (y, w) i)) =
          f 0 y * ∏ i : Fin k, f i.succ (w i) := by
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hsum : (∑ i : Fin (k + 1),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (y, w) i) =
          y + ∑ i : Fin k, w i := by
        rw [Fin.sum_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      dsimp only
      rw [hprod, hsum]

/-- Integral representation at `0` of the iterated convolution of `m` right-supported
exponentials, `n` left-supported exponentials, and a bounded measurable function `h`. -/
theorem iteratedConv_ab_eq_prod_integral {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (h : ℝ → ℂ) (hh_meas : Measurable h) (M : ℝ) (hh_bdd : ∀ z, ‖h z‖ ≤ M) :
    iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
        List.ofFn (fun j => piecewiseNegExp (b j)) ++ [h]) 0 =
      ∫ p : (Fin m → ℝ) × (Fin n → ℝ),
        (∏ i, piecewisePosExp (a i) (p.1 i)) *
          (∏ j, piecewiseNegExp (b j) (p.2 j)) *
          h (-(∑ i, p.1 i + ∑ j, p.2 j)) := by
  let f : Fin (m + n) → ℝ → ℂ :=
    Sum.elim (fun i => piecewisePosExp (a i)) (fun j => piecewiseNegExp (b j)) ∘
      finSumFinEquiv.symm
  have hlist : List.ofFn f =
      List.ofFn (fun i => piecewisePosExp (a i)) ++
        List.ofFn (fun j => piecewiseNegExp (b j)) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have hi1' : i < m + n := by simpa using hi₁
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · have hsymm : finSumFinEquiv.symm ⟨i, hi1'⟩ = Sum.inl ⟨i, him⟩ := by
        rw [Equiv.symm_apply_eq]; simp [finSumFinEquiv]
      rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
      simp only [f, Function.comp_apply, hsymm, Sum.elim_inl]
    · have hge : m ≤ i := Nat.le_of_not_lt him
      have himn : i - m < n := by omega
      have hsymm : finSumFinEquiv.symm ⟨i, hi1'⟩ = Sum.inr ⟨i - m, himn⟩ := by
        rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]; ext; simp; omega
      rw [List.getElem_append_right (by simp [hge]), List.getElem_ofFn]
      simp only [f, Function.comp_apply, hsymm, Sum.elim_inr]
      congr 2; ext; simp
  have hf : ∀ k : Fin (m + n), MeasureTheory.Integrable (f k) := fun k => by
    rcases h : finSumFinEquiv.symm k with i | j
    · simp [f, h, integrable_piecewisePosExp (ha i)]
    · simp [f, h, integrable_piecewiseNegExp (hb j)]
  rw [← hlist, iteratedConv_ofFn_append_singleton f hf h hh_meas hh_bdd 0]
  let e : (Fin m → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (m + n) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
  rw [← hmp.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => ?_)
  have he_apply : ∀ k : Fin (m + n), e (x, y) k = Sum.elim x y (finSumFinEquiv.symm k) := by
    intro k
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm (x, y)) k = _
    rw [← finSumFinEquiv.apply_symm_apply k, MeasurableEquiv.piCongrLeft_apply_apply]
    rcases finSumFinEquiv.symm k with i | j <;>
      simp [MeasurableEquiv.sumPiEquivProdPi]
  have hprod : (∏ k : Fin (m + n), f k (e (x, y) k)) =
      (∏ i : Fin m, piecewisePosExp (a i) (x i)) * (∏ j : Fin n, piecewiseNegExp (b j) (y j)) := by
    rw [← Fintype.prod_equiv finSumFinEquiv
      (fun s => f (finSumFinEquiv s) (e (x, y) (finSumFinEquiv s))) (fun k => f k (e (x, y) k))
      (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [f, he_apply]
    · exact Finset.prod_congr rfl fun j _ => by simp [f, he_apply]
  have hsum : (∑ k : Fin (m + n), e (x, y) k) = ∑ i : Fin m, x i + ∑ j : Fin n, y j := by
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun s => e (x, y) (finSumFinEquiv s)) (fun k => e (x, y) k) (fun _ => rfl),
      Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [he_apply]
    · exact Finset.sum_congr rfl fun j _ => by simp [he_apply]
  change (∏ k : Fin (m + n), f k (e (x, y) k)) * h (0 - ∑ k : Fin (m + n), e (x, y) k) = _
  rw [hprod, hsum, zero_sub]

/-- All-space integral representation of `rescaledExpWinIntegral` in terms of `piecewisePosExp`,
`piecewiseNegExp`, and `heavisideNeg`. -/
theorem rescaledExpWinIntegral_eq_piecewiseIntegral {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    (rescaledExpWinIntegral a b : ℂ) =
      ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
        ∫ p : (Fin m → ℝ) × (Fin n → ℝ),
          (∏ i, piecewisePosExp (a i) (p.1 i)) *
            (∏ j, piecewiseNegExp (b j) (p.2 j)) *
            heavisideNeg (0 - ∑ i, p.1 i - ∑ j, p.2 j) := by
  rw [rescaledExpWinIntegral_def]
  push_cast; congr 1
  set S : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    {p | (∀ i, 0 < p.1 i) ∧ (∀ j, p.2 j < 0) ∧ 0 < ∑ i, p.1 i + ∑ j, p.2 j}
  have hS_eq : S =
      ((Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Iio (0 : ℝ))) ∩
      {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 < ∑ i, p.1 i + ∑ j, p.2 j} := by
    ext ⟨x, y⟩
    simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_ofPred_eq, and_assoc]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact ((MeasurableSet.univ_pi fun _ => measurableSet_Ioi).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Iio)).inter
      (measurableSet_lt measurable_const
        ((Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp measurable_fst).add
          (Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).comp measurable_snd)))
  have hind : (fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      (∏ i, piecewisePosExp (a i) (p.1 i)) * (∏ j, piecewiseNegExp (b j) (p.2 j)) *
        heavisideNeg (0 - ∑ i, p.1 i - ∑ j, p.2 j)) =
      S.indicator (fun p => (Real.exp (-∑ i, p.1 i / a i + ∑ j, p.2 j / b j) : ℂ)) := by
    ext ⟨x, y⟩
    have harg : 0 - ∑ i, x i - ∑ j, y j = -(∑ i, x i + ∑ j, y j) := by ring
    rw [harg]
    by_cases hp : (x, y) ∈ S
    · have hx : ∀ i, 0 < x i := hp.1
      have hy : ∀ j, y j < 0 := hp.2.1
      have hsum : 0 < ∑ i, x i + ∑ j, y j := hp.2.2
      rw [indicator_of_mem hp]
      have h1 : (∏ i, piecewisePosExp (a i) (x i)) = (Real.exp (-∑ i, x i / a i) : ℂ) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [piecewisePosExp_of_pos (hx i), neg_div]
      have h2 : (∏ j, piecewiseNegExp (b j) (y j)) = (Real.exp (∑ j, y j / b j) : ℂ) := by
        rw [Real.exp_sum, Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun j _ => piecewiseNegExp_of_neg (hy j)
      rw [h1, h2, heavisideNeg_of_neg (neg_lt_zero.mpr hsum), mul_one,
        ← Complex.ofReal_mul, ← Real.exp_add]
    · rw [indicator_of_notMem hp]
      simp only [S, mem_ofPred_eq, not_and, not_lt] at hp
      by_cases hx : ∀ i, 0 < x i
      · by_cases hy : ∀ j, y j < 0
        · rw [heavisideNeg_of_nonneg (neg_nonneg.mpr (hp hx hy)), mul_zero]
        · obtain ⟨j₀, hj₀⟩ := not_forall.mp hy
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
            (piecewiseNegExp_of_nonneg (not_lt.mp hj₀)), mul_zero, zero_mul]
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hx
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
          (piecewisePosExp_of_nonpos (not_lt.mp hi₀)), zero_mul, zero_mul]
  rw [hind, integral_indicator hS_meas, integral_complex_ofReal]

/-- Representation of `rescaledExpWinIntegral` via the `(m + n + 1)`-fold iterated convolution of
`piecewisePosExp (a i)`, `piecewiseNegExp (b j)`, and `heavisideNeg` evaluated at `0`. -/
theorem rescaledExpWinIntegral_eq_iteratedConv {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (rescaledExpWinIntegral a b : ℂ) =
      ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
        iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
          List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNeg]) 0 := by
  have hmeas : Measurable heavisideNeg := by
    rw [show heavisideNeg = fun x => if x < 0 then (1 : ℂ) else 0 from funext heavisideNeg_def]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [rescaledExpWinIntegral_eq_piecewiseIntegral a b,
    iteratedConv_ab_eq_prod_integral a b ha hb heavisideNeg
      hmeas 1 (fun z => by by_cases hz : z < 0 <;> simp [hz, not_lt.mp])]
  congr 1; refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; congr 2; ring

private lemma continuous_piecewisePosExp_convolution {a₀ : ℝ} (ha₀ : 0 < a₀)
    {g : ℝ → ℂ} (hg : MeasureTheory.Integrable g) :
    Continuous (piecewisePosExp a₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have hconv_swap : (piecewisePosExp a₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) =
      fun x => ∫ y, piecewisePosExp a₀ (x - y) * g y := by
    ext x; rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub_left_eq_self (fun y => piecewisePosExp a₀ y * g (x - y)) volume x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); simp
  rw [hconv_swap]
  refine continuousAt_of_dominated ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun x => ?_
    have hm : Measurable (fun y : ℝ => piecewisePosExp a₀ (x - y)) := by
      simp_rw [piecewisePosExp_def]
      exact (Measurable.ite measurableSet_Ioi
        (Complex.continuous_ofReal.measurable.comp
          (Real.measurable_exp.comp (measurable_neg.div_const a₀))) measurable_const).comp
        (measurable_const.sub measurable_id)
    exact hm.aestronglyMeasurable.mul hg.1
  · filter_upwards with x; filter_upwards with y
    rw [norm_mul]
    have hle : ‖piecewisePosExp a₀ (x - y)‖ ≤ 1 := by
      by_cases h : 0 < x - y
      · rw [piecewisePosExp_of_pos h, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) ha₀.le
      · rw [piecewisePosExp_of_nonpos (not_lt.mp h), norm_zero]; exact zero_le_one
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with y hy
    have hy' : y ≠ x₀ := by simpa using hy
    have hcont : ContinuousAt (fun z => piecewisePosExp a₀ z) (x₀ - y) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hy'.symm) with hlt | hgt
      · exact ContinuousAt.congr continuousAt_const
          (Eventually.mono (Iio_mem_nhds hlt) fun z hz => (piecewisePosExp_of_nonpos hz.le).symm)
      · exact ContinuousAt.congr
          (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const a₀)).ofReal
          (Eventually.mono (Ioi_mem_nhds hgt) fun z hz => (piecewisePosExp_of_pos hz).symm)
    have hsub : ContinuousAt (fun x : ℝ => x - y) x₀ :=
      continuousAt_id.sub continuousAt_const
    have hcont_sub : ContinuousAt (fun x : ℝ => piecewisePosExp a₀ (x - y)) x₀ :=
      ContinuousAt.comp (g := fun z : ℝ => piecewisePosExp a₀ z) (f := fun x : ℝ => x - y)
        hcont hsub
    exact hcont_sub.mul_const (g y)

/-- Closed-form physics Fourier transform of the `(m + n + 1)`-fold regularized convolution of
`piecewisePosExp (a i)`, `piecewiseNegExp (b j)`, and `heavisideNegReg ε`. -/
theorem fourierTransform_regularizedConv_eq {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    fourierTransform (iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
        List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε])) t =
      ((∏ i, a i : ℝ) : ℂ) * ((∏ j, b j : ℝ) : ℂ) *
        ((∏ i, 1 / (1 + Complex.I * a i * t)) *
          (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((ε : ℂ) - Complex.I * t))) := by
  set fs : List (ℝ → ℂ) :=
    List.ofFn (fun i => piecewisePosExp (a i)) ++
      List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]
  have hfs_ne : fs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hL1 : ∀ f ∈ fs, MeasureTheory.Integrable f := by
    intro f hf
    simp only [fs, List.mem_append, List.mem_ofFn, List.mem_singleton] at hf
    rcases hf with (⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl
    · exact integrable_piecewisePosExp (ha i)
    · exact integrable_piecewiseNegExp (hb j)
    · exact integrable_heavisideNegReg hε
  rw [fourierTransform_iteratedConv fs hfs_ne hL1 t]
  simp only [fs, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    List.map_singleton, List.prod_singleton, Function.comp_def,
    fourierTransform_piecewisePosExp (ha _), fourierTransform_piecewiseNegExp (hb _),
    fourierTransform_heavisideNegReg hε]
  have ha_prod : (∏ i, (a i : ℂ) / (1 + Complex.I * a i * t)) =
      ((∏ i, a i : ℝ) : ℂ) * ∏ i, 1 / (1 + Complex.I * a i * t) := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_one_div]
  have hb_prod : (∏ j, (b j : ℂ) / (1 - Complex.I * b j * t)) =
      ((∏ j, b j : ℝ) : ℂ) * ∏ j, 1 / (1 - Complex.I * b j * t) := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_one_div]
  rw [ha_prod, hb_prod]; ring

/-- Integrability on `ℝ` of the product of rational Fourier factors for `m ≥ 1`, `n ≥ 1`,
positive speeds `a` and `b`, and regularization parameter `ε > 0`. -/
theorem integrable_inv_one_add_I_prod {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (∏ i, 1 / (1 + Complex.I * a i * t)) *
        (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((ε : ℂ) - Complex.I * t))) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let c : ℝ := min (a 0) (b 0)
  have hc : 0 < c := lt_min (ha 0) (hb 0)
  refine (integrable_inv_one_add_sq.comp_mul_left' hc.ne').const_mul ε⁻¹ |>.mono ?_
    (ae_of_all _ fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_finsetProd Finset.univ fun i _ =>
      continuous_const.div (by fun_prop) (fun t h => by
        have hre := congrArg Complex.re h; simp at hre)).mul
      (continuous_finsetProd Finset.univ fun j _ =>
        continuous_const.div (by fun_prop) (fun t h => by
          have hre := congrArg Complex.re h; simp at hre))).mul
      (continuous_const.div (by fun_prop) (fun t h => by
        have hre := congrArg Complex.re h; simp [hε.ne'] at hre))
  · have ha_le : ∀ i, ‖1 / (1 + Complex.I * a i * t)‖ ≤ 1 := fun i => by
      rw [norm_div, norm_one, one_div]
      exact inv_le_one_of_one_le₀
        (by simpa using Complex.abs_re_le_norm (1 + Complex.I * a i * t))
    have hb_le : ∀ j, ‖1 / (1 - Complex.I * b j * t)‖ ≤ 1 := fun j => by
      rw [norm_div, norm_one, one_div]
      exact inv_le_one_of_one_le₀
        (by simpa using Complex.abs_re_le_norm (1 - Complex.I * b j * t))
    have ha0 : 1 + (c * t) ^ 2 ≤ ‖1 + Complex.I * a 0 * t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, mul_re, I_re, ofReal_re, mul_zero, I_im, ofReal_im, mul_one,
        sub_self, zero_mul, add_zero, add_im, one_im, mul_im, one_mul, zero_add]
      have hca : (c * t) ^ 2 ≤ (a 0 * t) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hc.le (min_le_left _ _) 2) (sq_nonneg t)
      nlinarith
    have hb0 : 1 + (c * t) ^ 2 ≤ ‖1 - Complex.I * b 0 * t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, one_re, mul_re, I_re, ofReal_re, mul_zero, I_im, ofReal_im, mul_one,
        sub_self, zero_mul, sub_zero, sub_im, one_im, mul_im, one_mul, zero_sub]
      have hcb : (c * t) ^ 2 ≤ (b 0 * t) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hc.le (min_le_right _ _) 2) (sq_nonneg t)
      nlinarith
    have hprod_a : ‖∏ i, 1 / (1 + Complex.I * a i * t)‖ ≤ ‖1 + Complex.I * a 0 * t‖⁻¹ := by
      rw [norm_prod, Fin.prod_univ_succ]
      have h0 : ‖1 / (1 + Complex.I * a 0 * t)‖ = ‖1 + Complex.I * a 0 * t‖⁻¹ := by
        rw [norm_div, norm_one, one_div]
      rw [h0]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun (i : Fin m') _ => ha_le i.succ))
    have hprod_b : ‖∏ j, 1 / (1 - Complex.I * b j * t)‖ ≤ ‖1 - Complex.I * b 0 * t‖⁻¹ := by
      rw [norm_prod, Fin.prod_univ_succ]
      have h0 : ‖1 / (1 - Complex.I * b 0 * t)‖ = ‖1 - Complex.I * b 0 * t‖⁻¹ := by
        rw [norm_div, norm_one, one_div]
      rw [h0]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun (j : Fin n') _ => hb_le j.succ))
    have h0_prod : 1 + (c * t) ^ 2 ≤ ‖1 + Complex.I * a 0 * t‖ * ‖1 - Complex.I * b 0 * t‖ := by
      have hsq : (1 + (c * t) ^ 2) * (1 + (c * t) ^ 2) ≤
          ‖1 + Complex.I * a 0 * t‖ ^ 2 * ‖1 - Complex.I * b 0 * t‖ ^ 2 :=
        mul_le_mul ha0 hb0 (by positivity) (by positivity)
      rw [← sq, ← mul_pow] at hsq
      have habs : |1 + (c * t) ^ 2| ≤ |‖1 + Complex.I * a 0 * t‖ * ‖1 - Complex.I * b 0 * t‖| :=
        sq_le_sq.mp hsq
      rwa [abs_of_pos (by positivity : 0 < 1 + (c * t) ^ 2),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at habs
    have heps : ‖(1 : ℂ) / ((ε : ℂ) - Complex.I * t)‖ ≤ ε⁻¹ := by
      rw [norm_div, norm_one, one_div]
      have hle : ε ≤ ‖(ε : ℂ) - Complex.I * t‖ := by
        simpa [abs_of_pos hε] using Complex.abs_re_le_norm ((ε : ℂ) - Complex.I * t)
      exact inv_anti₀ hε hle
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ‖∏ i, 1 / (1 + Complex.I * a i * t)‖ * ‖∏ j, 1 / (1 - Complex.I * b j * t)‖ *
          ‖(1 : ℂ) / ((ε : ℂ) - Complex.I * t)‖
        ≤ (‖1 + Complex.I * a 0 * t‖⁻¹ * ‖1 - Complex.I * b 0 * t‖⁻¹) * ε⁻¹ := by gcongr
      _ = ε⁻¹ * (‖1 + Complex.I * a 0 * t‖ * ‖1 - Complex.I * b 0 * t‖)⁻¹ := by
          rw [mul_inv, mul_comm]
      _ ≤ ε⁻¹ * (1 + (c * t) ^ 2)⁻¹ := by gcongr

/-- Regularized inverse Fourier integral formula for the `(m + n + 1)`-fold convolution at `0`. -/
theorem regularizedConv_eq_realIntegral {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) :
    ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
      iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
        List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0 =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
          (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set fs : List (ℝ → ℂ) :=
    List.ofFn (fun i => piecewisePosExp (a i)) ++
      List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]
  have hL1 : ∀ f ∈ fs, MeasureTheory.Integrable f := by
    intro f hf
    simp only [fs, List.mem_append, List.mem_ofFn, List.mem_singleton] at hf
    rcases hf with (⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl
    · exact integrable_piecewisePosExp (ha i)
    · exact integrable_piecewiseNegExp (hb j)
    · exact integrable_heavisideNegReg hε
  have hF_L1 : MeasureTheory.Integrable (iteratedConv fs) := integrable_iteratedConv fs hL1
  have hF_cont : ContinuousAt (iteratedConv fs) 0 := by
    set rest := List.ofFn (fun i : Fin m' => piecewisePosExp (a i.succ)) ++
      List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]
    have hsplit : fs = piecewisePosExp (a 0) :: rest := by simp [fs, rest, List.ofFn_succ]
    rw [hsplit, iteratedConv_cons _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
    have hrest_int : MeasureTheory.Integrable (iteratedConv rest) :=
      integrable_iteratedConv rest fun f hf => hL1 f (hsplit ▸ List.mem_cons_of_mem _ hf)
    exact (continuous_piecewisePosExp_convolution (ha 0) hrest_int).continuousAt
  have hFT_eq : ∀ t : ℝ, fourierTransform (iteratedConv fs) t =
      ((∏ i, a i : ℝ) : ℂ) * ((∏ j, b j : ℝ) : ℂ) *
        ((∏ i, 1 / (1 + Complex.I * a i * t)) *
          (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((ε : ℂ) - Complex.I * t))) :=
    fourierTransform_regularizedConv_eq a b ha hb hε
  have hg_L1 := integrable_inv_one_add_I_prod hm hn a b ha hb hε
  have hFT_L1 : MeasureTheory.Integrable (𝓕 (iteratedConv fs)) := by
    have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hfun : 𝓕 (iteratedConv fs) = fun w : ℝ =>
        ((∏ i, a i : ℝ) : ℂ) * ((∏ j, b j : ℝ) : ℂ) *
          ((∏ i, 1 / (1 + Complex.I * a i * ((2 * Real.pi * w : ℝ) : ℂ))) *
            (∏ j, 1 / (1 - Complex.I * b j * ((2 * Real.pi * w : ℝ) : ℂ))) *
            (1 / ((ε : ℂ) - Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)))) := by
      ext w
      have hw : w = (2 * Real.pi * w) / (2 * Real.pi) := by field_simp
      conv_lhs => rw [hw]
      rw [← fourierTransform_eq_realFourierIntegral, hFT_eq]
    rw [hfun]
    exact (hg_L1.comp_mul_left' hpi2).const_mul (((∏ i, a i : ℝ) : ℂ) * ((∏ j, b j : ℝ) : ℂ))
  have hinv := hF_L1.fourierInv_fourier_eq hFT_L1 hF_cont
  rw [Real.fourierInv_eq'] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at hinv
  have hpi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hscale : (∫ w : ℝ, 𝓕 (iteratedConv fs) w) =
      (2 * Real.pi)⁻¹ • ∫ t : ℝ, fourierTransform (iteratedConv fs) t := by
    have hsc := Measure.integral_comp_mul_left
      (fun t => fourierTransform (iteratedConv fs) t) (2 * Real.pi)
    rw [abs_inv, abs_of_pos hpi_pos] at hsc
    rw [← hsc]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only; rw [fourierTransform_eq_realFourierIntegral, mul_div_cancel_left₀ _ hpi_pos.ne']
  have hint_eq :
      (∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
        (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((ε : ℂ) - Complex.I * t))) =
      Complex.I * ∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
        (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hrel : (ε : ℂ) - Complex.I * t = -Complex.I * ((t : ℂ) + Complex.I * ε) := by
      calc (ε : ℂ) - Complex.I * t
          = -(Complex.I * Complex.I) * ε - Complex.I * t := by
              rw [Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * ((t : ℂ) + Complex.I * ε) := by ring
    rw [hrel, mul_one_div, mul_comm (-Complex.I), ← div_div, div_neg, Complex.div_I, neg_neg,
      mul_one_div, mul_comm]
  rw [← hinv, hscale]
  simp_rw [hFT_eq]
  rw [integral_const_mul, hint_eq, Complex.real_smul, Complex.ofReal_inv]
  push_cast
  have ha_ne : (∏ i : Fin m'.succ, (a i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (ha i).ne'
  have hb_ne : (∏ j : Fin n'.succ, (b j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (hb j).ne'
  calc (∏ i, (a i : ℂ))⁻¹ * (∏ j, (b j : ℂ))⁻¹ *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ((∏ i, (a i : ℂ)) * (∏ j, (b j : ℂ)) *
            (Complex.I * ∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
              (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε)))))
      = ((∏ i, (a i : ℂ))⁻¹ * (∏ i, (a i : ℂ))) *
          ((∏ j, (b j : ℂ))⁻¹ * (∏ j, (b j : ℂ))) *
          ((2 * (Real.pi : ℂ))⁻¹ * Complex.I *
            ∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
              (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε))) := by ring
    _ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
            (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε)) := by
        rw [inv_mul_cancel₀ ha_ne, inv_mul_cancel₀ hb_ne, one_mul, one_mul]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp
        rw [Complex.I_sq, neg_one_mul]

end

end Papers.arxiv_2211_09709
