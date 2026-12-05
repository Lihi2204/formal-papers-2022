module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Periodic Fourier Analysis and Distributional Sequence Spaces on the 2-Torus

Two-dimensional periodic Lebesgue measure, Fourier characters and coefficients on
`𝕋² = (ℝ / 2πℤ)²`, the Euclidean frequency norm with Peetre's inequality, and the rapidly
decreasing and slow-growth sequence spaces `𝒢(ℤ²)` and `𝒢'(ℤ²)` with their duality pairing under
standard Lean axioms, formalizing Section 2.1 of `arXiv:2210.09130`.

## Main declarations

* 2-torus measure & Fourier characters: `Papers.arxiv_2210_09130.Circle2Pi`,
  `Papers.arxiv_2210_09130.Torus2`, `Papers.arxiv_2210_09130.circleLebesgueMeasure`,
  `Papers.arxiv_2210_09130.torusLebesgueMeasure`, `Papers.arxiv_2210_09130.torusChar`,
  `Papers.arxiv_2210_09130.torusFourierCoeff`.
* Sequence spaces & duality pairing: `Papers.arxiv_2210_09130.freqNorm`,
  `Papers.arxiv_2210_09130.peetre_ineq`, `Papers.arxiv_2210_09130.IsRapidlyDecreasingSeq`,
  `Papers.arxiv_2210_09130.rapidSeminorm`, `Papers.arxiv_2210_09130.IsSlowGrowthSeq`,
  `Papers.arxiv_2210_09130.seqPairing`, `Papers.arxiv_2210_09130.eq_of_forall_seqPairing_eq`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 2.1
  (`\label{preliminares}`, `\eqref{rde}`, `\eqref{Ft}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2210_09130

/-! ### 1. Canonical 2-Torus Carrier, Lebesgue Measure, and Fourier Characters -/

/-- The `2π`-periodic circle `𝕋 := ℝ / (2πℤ)`. -/
abbrev Circle2Pi : Type := AddCircle (2 * Real.pi)

/-- Positivity of the period `2π` as a typeclass instance for `Circle2Pi`. -/
instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The two-dimensional torus `𝕋² := 𝕋 × 𝕋 = (ℝ / 2πℤ)²`. -/
abbrev Torus2 : Type := Circle2Pi × Circle2Pi

/-- Lebesgue measure on `Circle2Pi` normalized to total mass `2π`. -/
def circleLebesgueMeasure : Measure Circle2Pi :=
  ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle

theorem circleLebesgueMeasure_def :
    circleLebesgueMeasure = ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle := by rfl

theorem circleLebesgueMeasure_eq_volume :
    circleLebesgueMeasure = (volume : Measure Circle2Pi) := by rfl

/-- `circleLebesgueMeasure` is a finite measure on `Circle2Pi`. -/
instance instIsFiniteMeasureCircleLebesgue : IsFiniteMeasure circleLebesgueMeasure := by
  rw [circleLebesgueMeasure_eq_volume]; infer_instance

@[simp, grind =] theorem circleLebesgueMeasure_univ :
    circleLebesgueMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  simp [circleLebesgueMeasure_def]

@[simp, grind =] theorem circleLebesgueMeasure_real_univ :
    circleLebesgueMeasure.real Set.univ = 2 * Real.pi := by
  simp [Measure.real, circleLebesgueMeasure_univ, Real.pi_pos.le]

/-- Integration against `circleLebesgueMeasure` rescales Haar integration by `2π`. -/
theorem integral_circleLebesgueMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Circle2Pi → E) :
    ∫ x, f x ∂circleLebesgueMeasure = (2 * Real.pi) • ∫ x, f x ∂AddCircle.haarAddCircle := by
  rw [circleLebesgueMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Integration on `Circle2Pi` coincides with the interval integral over `[0, 2π]`. -/
theorem integral_circleLebesgueMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Circle2Pi → E) :
    ∫ x, f x ∂circleLebesgueMeasure = ∫ x in (0 : ℝ)..(2 * Real.pi), f (x : Circle2Pi) := by
  rw [circleLebesgueMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 f,
    zero_add]

/-- Product Lebesgue measure `dx dy` on `Torus2 = Circle2Pi × Circle2Pi`, of total mass `(2π)²`. -/
def torusLebesgueMeasure : Measure Torus2 := circleLebesgueMeasure.prod circleLebesgueMeasure

theorem torusLebesgueMeasure_def :
    torusLebesgueMeasure = circleLebesgueMeasure.prod circleLebesgueMeasure := by rfl

theorem torusLebesgueMeasure_eq_volume :
    torusLebesgueMeasure = (volume : Measure Torus2) := by rfl

/-- `torusLebesgueMeasure` is a finite measure on `Torus2`. -/
instance instIsFiniteMeasureTorusLebesgue : IsFiniteMeasure torusLebesgueMeasure := by
  rw [torusLebesgueMeasure_eq_volume]; infer_instance

/-- `torusLebesgueMeasure` equals `(2π)²` times the product Haar probability measure. -/
theorem torusLebesgueMeasure_eq_smul_haar_prod :
    torusLebesgueMeasure = ENNReal.ofReal ((2 * Real.pi) ^ 2) •
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
  rw [torusLebesgueMeasure_def, circleLebesgueMeasure_def, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul Real.two_pi_pos.le, sq]

@[simp, grind =] theorem torusLebesgueMeasure_univ :
    torusLebesgueMeasure Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
  rw [torusLebesgueMeasure_eq_smul_haar_prod]; simp

/-- On `Circle2Pi`, the `k`-th Fourier character evaluates on `x : ℝ` to `exp(i k x)`. -/
theorem fourier_coe_circle2Pi (k : ℤ) (x : ℝ) :
    fourier k (x : Circle2Pi) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  push_cast; field_simp

/-- The 1D Fourier coefficient on `Circle2Pi` written against `circleLebesgueMeasure`. -/
theorem fourierCoeff_circle2Pi_eq_integral (f : Circle2Pi → ℂ) (k : ℤ) :
    fourierCoeff f k = (1 / (2 * Real.pi) : ℂ) *
      ∫ z : Circle2Pi, fourier (-k) z * f z ∂circleLebesgueMeasure := by
  rw [integral_circleLebesgueMeasure, Complex.real_smul, ← mul_assoc]
  have hc : (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ)) = 1 :=
    one_div_mul_cancel (by exact_mod_cast Real.two_pi_pos.ne')
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, hc, one_mul]; rfl

/-- The 1D Fourier coefficient on `Circle2Pi` as an interval integral on `[0, 2π]`. -/
theorem fourierCoeff_circle2Pi_eq_intervalIntegral (f : Circle2Pi → ℂ) (k : ℤ) :
    fourierCoeff f k = (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f (x : Circle2Pi) := by
  rw [fourierCoeff_circle2Pi_eq_integral, integral_circleLebesgueMeasure_eq_intervalIntegral]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [fourier_coe_circle2Pi (-k) x]; simp [neg_mul]

/-- Conjugate symmetry of Fourier coefficients of real-valued functions on `Circle2Pi`. -/
theorem fourierCoeff_ofReal_neg (g : Circle2Pi → ℝ) (m : ℤ) :
    fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) (-m) =
      starRingEnd ℂ (fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) m) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  simp only [neg_neg, smul_eq_mul, map_mul, fourier_neg, RCLike.conj_conj, Complex.conj_ofReal]

/-- The 2D Fourier character `z ↦ e^{i (k₁ x + k₂ y)}` as a continuous map on `Torus2`. -/
def torusChar (k : ℤ × ℤ) : C(Torus2, ℂ) := ⟨fun z ↦ fourier k.1 z.1 * fourier k.2 z.2, by fun_prop⟩

theorem torusChar_def (k : ℤ × ℤ) :
    torusChar k = ⟨fun z ↦ fourier k.1 z.1 * fourier k.2 z.2, by fun_prop⟩ := by rfl

@[simp, grind =] theorem torusChar_apply (k : ℤ × ℤ) (z : Torus2) :
    torusChar k z = fourier k.1 z.1 * fourier k.2 z.2 := by rfl

/-- Explicit exponential formula for `torusChar k` on real representatives `(x, y)`. -/
theorem torusChar_coe (k : ℤ × ℤ) (x y : ℝ) :
    torusChar k ((x : Circle2Pi), (y : Circle2Pi)) =
      Complex.exp (Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) := by
  rw [torusChar_apply, fourier_coe_circle2Pi, fourier_coe_circle2Pi, ← Complex.exp_add]
  congr 1; ring

@[simp, grind =] theorem torusChar_zero : torusChar 0 = 1 := by ext z; simp [torusChar_apply]

theorem torusChar_add (j k : ℤ × ℤ) (z : Torus2) :
    torusChar (j + k) z = torusChar j z * torusChar k z := by
  rw [torusChar_apply, torusChar_apply, torusChar_apply, Prod.fst_add, Prod.snd_add,
    fourier_add, fourier_add]; ring

theorem torusChar_neg (k : ℤ × ℤ) (z : Torus2) : torusChar (-k) z = conj (torusChar k z) := by
  rw [torusChar_apply, torusChar_apply, Prod.fst_neg, Prod.snd_neg, fourier_neg, fourier_neg,
    map_mul]

theorem norm_torusChar_apply (k : ℤ × ℤ) (z : Torus2) : ‖torusChar k z‖ = 1 := by
  rw [torusChar_apply, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
    mul_one]

/-- The 2D periodic Fourier coefficient `(2π)⁻² ∫_{𝕋²} e^{-i k · z} u(z) dz` on `Torus2`. -/
def torusFourierCoeff (u : Torus2 → ℂ) (k : ℤ × ℤ) : ℂ :=
  (1 / (2 * Real.pi) ^ 2 : ℂ) * ∫ z : Torus2, conj (torusChar k z) * u z ∂torusLebesgueMeasure

theorem torusFourierCoeff_def (u : Torus2 → ℂ) (k : ℤ × ℤ) :
    torusFourierCoeff u k = (1 / (2 * Real.pi) ^ 2 : ℂ) *
      ∫ z : Torus2, conj (torusChar k z) * u z ∂torusLebesgueMeasure := by rfl

/-- Expression of `torusFourierCoeff` as an integral over the product Haar probability measure. -/
theorem torusFourierCoeff_eq_haar_prod (u : Torus2 → ℂ) (k : ℤ × ℤ) :
    torusFourierCoeff u k = ∫ z : Torus2, fourier (-k.1) z.1 * fourier (-k.2) z.2 * u z
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
  rw [torusFourierCoeff_def, torusLebesgueMeasure_eq_smul_haar_prod, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, ← mul_assoc]
  have hc : (1 / (2 * (Real.pi : ℂ)) ^ 2) * ((2 * Real.pi) ^ 2 : ℝ) = 1 := by
    push_cast; exact one_div_mul_cancel (pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne'))
  rw [hc, one_mul]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [← torusChar_neg, torusChar_apply, Prod.fst_neg, Prod.snd_neg])

/-- The 2D Fourier coefficient of a separable product `g₁(x) g₂(y)` factors as `ĝ₁(k₁) ĝ₂(k₂)`. -/
theorem torusFourierCoeff_tensor (g₁ g₂ : Circle2Pi → ℂ) (k : ℤ × ℤ) :
    torusFourierCoeff (fun z : Torus2 ↦ g₁ z.1 * g₂ z.2) k =
      fourierCoeff g₁ k.1 * fourierCoeff g₂ k.2 := by
  rw [torusFourierCoeff_eq_haar_prod,
    show (fun z : Torus2 ↦ fourier (-k.1) z.1 * fourier (-k.2) z.2 * (g₁ z.1 * g₂ z.2)) =
      fun z ↦ (fourier (-k.1) z.1 * g₁ z.1) * (fourier (-k.2) z.2 * g₂ z.2) from
        funext fun _ ↦ by ring,
    integral_prod_mul (fun x ↦ fourier (-k.1) x * g₁ x) (fun y ↦ fourier (-k.2) y * g₂ y)]; rfl

/-! ### 2. Frequency Norm, Peetre's Inequality, and Sequence Spaces `𝒢(ℤ²)`, `𝒢'(ℤ²)` -/

/-- Euclidean norm `|k| = √(k₁² + k₂²)` of a 2D integer frequency `k ∈ ℤ²`. -/
def freqNorm (k : ℤ × ℤ) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

theorem freqNorm_def (k : ℤ × ℤ) : freqNorm k = Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  rfl

theorem freqNorm_nonneg (k : ℤ × ℤ) : 0 ≤ freqNorm k := Real.sqrt_nonneg _

/-- Every mode `k ∈ ℤ²` satisfies `1 ≤ 1 + |k|`. -/
theorem one_le_one_add_freqNorm (k : ℤ × ℤ) : 1 ≤ 1 + freqNorm k :=
  le_add_of_nonneg_right (freqNorm_nonneg k)

@[simp, grind =] theorem freqNorm_zero : freqNorm 0 = 0 := by simp [freqNorm_def]
@[simp, grind =] theorem freqNorm_neg (k : ℤ × ℤ) : freqNorm (-k) = freqNorm k := by
  simp [freqNorm_def]
@[simp, grind =] theorem freqNorm_fst_neg (k₁ k₂ : ℤ) :
    freqNorm (-k₁, k₂) = freqNorm (k₁, k₂) := by simp [freqNorm_def]
@[simp, grind =] theorem freqNorm_snd_neg (k₁ k₂ : ℤ) :
    freqNorm (k₁, -k₂) = freqNorm (k₁, k₂) := by simp [freqNorm_def]
@[simp, grind =] theorem freqNorm_swap (k : ℤ × ℤ) : freqNorm k.swap = freqNorm k := by
  simp [freqNorm_def, add_comm]
@[simp, grind =] theorem freqNorm_fst_zero (m : ℤ) : freqNorm (0, m) = |(m : ℝ)| := by
  simp [freqNorm_def, Real.sqrt_sq_eq_abs]
@[simp, grind =] theorem freqNorm_snd_zero (m : ℤ) : freqNorm (m, 0) = |(m : ℝ)| := by
  simp [freqNorm_def, Real.sqrt_sq_eq_abs]

theorem freqNorm_sq (k : ℤ × ℤ) : freqNorm k ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Every nonzero integer lattice vector `k ≠ (0, 0)` satisfies `1 ≤ |k|`. -/
theorem one_le_freqNorm_of_ne_zero {k : ℤ × ℤ} (hk : k ≠ (0, 0)) : 1 ≤ freqNorm k := by
  have hsq : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · have hk1 : (1 : ℤ) ≤ k.1 ^ 2 := by nlinarith [Int.one_le_abs h1, sq_abs k.1]
      have hk1' : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by exact_mod_cast hk1
      linarith [sq_nonneg (k.2 : ℝ)]
    · have hk2 : (1 : ℤ) ≤ k.2 ^ 2 := by nlinarith [Int.one_le_abs h2, sq_abs k.2]
      have hk2' : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by exact_mod_cast hk2
      linarith [sq_nonneg (k.1 : ℝ)]
  simpa only [Real.sqrt_one, ← freqNorm_def] using Real.sqrt_le_sqrt hsq

theorem abs_fst_le_freqNorm (k : ℤ × ℤ) : |(k.1 : ℝ)| ≤ freqNorm k := by
  rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])

theorem abs_snd_le_freqNorm (k : ℤ × ℤ) : |(k.2 : ℝ)| ≤ freqNorm k := by
  rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])

theorem freqNorm_le_abs_add_abs (k : ℤ × ℤ) : freqNorm k ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)|), freqNorm_def]
  exact Real.sqrt_le_sqrt (by
    nlinarith [sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ), abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)])

/-- Triangle inequality `|k + m| ≤ |k| + |m|` for the 2D Euclidean frequency norm. -/
theorem freqNorm_add_le (k m : ℤ × ℤ) : freqNorm (k + m) ≤ freqNorm k + freqNorm m := by
  have hcs : (k.1 : ℝ) * m.1 + (k.2 : ℝ) * m.2 ≤ freqNorm k * freqNorm m := by
    rcases le_or_gt ((k.1 : ℝ) * m.1 + (k.2 : ℝ) * m.2) 0 with hle | hgt
    · exact hle.trans (mul_nonneg (freqNorm_nonneg k) (freqNorm_nonneg m))
    · refine (pow_le_pow_iff_left₀ hgt.le (by positivity [freqNorm_nonneg k, freqNorm_nonneg m])
        two_ne_zero).1 ?_
      rw [mul_pow, freqNorm_sq, freqNorm_sq]; nlinarith [sq_nonneg ((k.1 : ℝ) * m.2 - k.2 * m.1)]
  refine (pow_le_pow_iff_left₀ (freqNorm_nonneg _)
    (add_nonneg (freqNorm_nonneg k) (freqNorm_nonneg m)) two_ne_zero).1 ?_
  rw [freqNorm_sq, add_pow_two, freqNorm_sq, freqNorm_sq]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; nlinarith

theorem one_add_freqNorm_rpow_add_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (k m : ℤ × ℤ) :
    (1 + freqNorm (k + m)) ^ s ≤ (1 + freqNorm m) ^ s * (1 + freqNorm k) ^ s := by
  rw [← Real.mul_rpow (by positivity [freqNorm_nonneg m]) (by positivity [freqNorm_nonneg k])]
  exact Real.rpow_le_rpow (by positivity [freqNorm_nonneg (k + m)])
    (by nlinarith [freqNorm_add_le k m, freqNorm_nonneg k, freqNorm_nonneg m]) hs

/-- Peetre's inequality on `ℤ²`: `(1 + |k + m|)^s ≤ (1 + |m|)^{|s|} (1 + |k|)^s`. -/
theorem peetre_ineq (s : ℝ) (k m : ℤ × ℤ) :
    (1 + freqNorm (k + m)) ^ s ≤ (1 + freqNorm m) ^ |s| * (1 + freqNorm k) ^ s := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact one_add_freqNorm_rpow_add_le_of_nonneg hs k m
  · rw [abs_of_neg hs]
    have hk0 : 0 < 1 + freqNorm k := by linarith [freqNorm_nonneg k]
    have hkm0 : 0 < 1 + freqNorm (k + m) := by linarith [freqNorm_nonneg (k + m)]
    have h := one_add_freqNorm_rpow_add_le_of_nonneg (neg_nonneg.2 hs.le) (k + m) (-m)
    rw [add_neg_cancel_right, freqNorm_neg, Real.rpow_neg (x := 1 + freqNorm k) hk0.le,
      Real.rpow_neg (x := 1 + freqNorm (k + m)) hkm0.le] at h
    have hk_pos := Real.rpow_pos_of_pos hk0 s; have hkm_pos := Real.rpow_pos_of_pos hkm0 s
    exact (by field_simp [hk_pos.ne'] : (1 + freqNorm (k + m)) ^ s =
      ((1 + freqNorm k) ^ s)⁻¹ * ((1 + freqNorm k) ^ s * (1 + freqNorm (k + m)) ^ s)).trans_le
      ((mul_le_mul_of_nonneg_right h (mul_pos hk_pos hkm_pos).le).trans_eq
        (by field_simp [hkm_pos.ne']))

/-- Rapidly decreasing sequences `μ ∈ 𝒢(ℤ²)`: `∑_k |k₁|^{α₁} |k₂|^{α₂} ‖μ_k‖ < ∞` for all `α`. -/
def IsRapidlyDecreasingSeq (μ : ℤ × ℤ → ℂ) : Prop :=
  ∀ α : ℕ × ℕ, Summable fun k : ℤ × ℤ ↦ |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖

theorem isRapidlyDecreasingSeq_def (μ : ℤ × ℤ → ℂ) : IsRapidlyDecreasingSeq μ =
    ∀ α : ℕ × ℕ, Summable fun k : ℤ × ℤ ↦ |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖ := by rfl

@[simp, grind =] theorem isRapidlyDecreasingSeq_iff (μ : ℤ × ℤ → ℂ) : IsRapidlyDecreasingSeq μ ↔
    ∀ α : ℕ × ℕ, Summable fun k : ℤ × ℤ ↦ |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖ := by
  rfl

/-- Every finitely-supported single-mode sequence belongs to `𝒢(ℤ²)`. -/
theorem isRapidlyDecreasingSeq_single (k₀ : ℤ × ℤ) (c : ℂ) :
    IsRapidlyDecreasingSeq (Pi.single k₀ c) := fun _ ↦
  summable_of_ne_finset_zero (s := {k₀}) fun _ hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [Pi.single_eq_of_ne hk]

/-- Constant nonzero sequences do not belong to `𝒢(ℤ²)`. -/
theorem not_isRapidlyDecreasingSeq_const_one :
    ¬ IsRapidlyDecreasingSeq (fun _ : ℤ × ℤ ↦ (1 : ℂ)) := fun h ↦ by
  have h0 := (h (0, 0)).tendsto_cofinite_zero; simp only [pow_zero, one_mul, norm_one] at h0
  have hcof : (Filter.cofinite : Filter (ℤ × ℤ)).NeBot := Filter.cofinite_neBot
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h0)

/-- Supremum seminorm `‖μ‖_{∞, α} = sup_{k ∈ ℤ²} |k₁|^{α₁} |k₂|^{α₂} ‖μ_k‖` on `𝒢(ℤ²)`. -/
def rapidSeminorm (α : ℕ × ℕ) (μ : ℤ × ℤ → ℂ) : ℝ :=
  ⨆ k : ℤ × ℤ, |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖

theorem rapidSeminorm_def (α : ℕ × ℕ) (μ : ℤ × ℤ → ℂ) :
    rapidSeminorm α μ = ⨆ k : ℤ × ℤ, |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖ := by rfl

theorem rapidSeminorm_nonneg (α : ℕ × ℕ) (μ : ℤ × ℤ → ℂ) : 0 ≤ rapidSeminorm α μ :=
  Real.iSup_nonneg fun _ ↦ by positivity

/-- Every rapidly decreasing sequence has bounded weighted terms for each multi-index `α`. -/
theorem IsRapidlyDecreasingSeq.bddAbove_rapidSeminorm {μ : ℤ × ℤ → ℂ}
    (hμ : IsRapidlyDecreasingSeq μ) (α : ℕ × ℕ) :
    BddAbove (Set.range fun k : ℤ × ℤ ↦ |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖) :=
  ⟨∑' k : ℤ × ℤ, |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖, by
    rintro _ ⟨k, rfl⟩; exact (hμ α).le_tsum k fun _ _ ↦ by positivity⟩

/-- Pointwise bound by `rapidSeminorm α μ` for `μ ∈ 𝒢(ℤ²)`. -/
theorem IsRapidlyDecreasingSeq.le_rapidSeminorm {μ : ℤ × ℤ → ℂ}
    (hμ : IsRapidlyDecreasingSeq μ) (α : ℕ × ℕ) (k : ℤ × ℤ) :
    |(k.1 : ℝ)| ^ α.1 * |(k.2 : ℝ)| ^ α.2 * ‖μ k‖ ≤ rapidSeminorm α μ :=
  le_ciSup (hμ.bddAbove_rapidSeminorm α) k

/-- Slow-growth sequences `η ∈ 𝒢'(ℤ²)`: `‖η_k‖ ≤ C (1 + |k|)^N` for some `N : ℕ` and `C ≥ 0`. -/
def IsSlowGrowthSeq (η : ℤ × ℤ → ℂ) : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : ℤ × ℤ, ‖η k‖ ≤ C * (1 + freqNorm k) ^ N

theorem isSlowGrowthSeq_def (η : ℤ × ℤ → ℂ) : IsSlowGrowthSeq η =
    ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : ℤ × ℤ, ‖η k‖ ≤ C * (1 + freqNorm k) ^ N := by rfl

@[simp, grind =] theorem isSlowGrowthSeq_iff (η : ℤ × ℤ → ℂ) : IsSlowGrowthSeq η ↔
    ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : ℤ × ℤ, ‖η k‖ ≤ C * (1 + freqNorm k) ^ N := by rfl

/-- Constant sequences have slow growth on `ℤ²`. -/
theorem isSlowGrowthSeq_const (c : ℂ) : IsSlowGrowthSeq (fun _ : ℤ × ℤ ↦ c) :=
  ⟨0, ‖c‖, norm_nonneg c, fun _ ↦ by simp⟩

/-- Exponentially growing sequences `k ↦ exp(|k|)` do not belong to `𝒢'(ℤ²)`. -/
theorem not_isSlowGrowthSeq_exp :
    ¬ IsSlowGrowthSeq (fun k : ℤ × ℤ ↦ (Real.exp (freqNorm k) : ℂ)) := by
  rintro ⟨N, C, _, hbound⟩
  have h1 := ((summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul N one_pos)).tendsto_atTop_zero
  have h2 := (h1.const_mul (Real.exp 1)).const_mul (C + 1); rw [mul_zero, mul_zero] at h2
  have hrew : (fun n : ℕ ↦ (1 + (n : ℝ)) ^ N * Real.exp (-(n : ℝ))) = fun n : ℕ ↦
      Real.exp 1 * (((n + 1 : ℕ) : ℝ) ^ N * Real.exp (-(1 : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
    ext n; push_cast; rw [add_comm (1 : ℝ) (n : ℝ), mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hlim := h2.congr fun n ↦ congrArg ((C + 1) * ·) (congrFun hrew.symm n)
  have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine absurd (le_of_tendsto_of_tendsto' hc hlim fun n ↦ ?_) (by norm_num)
  have hb := hbound (n, 0); have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, freqNorm_snd_zero,
    Int.cast_natCast, abs_of_nonneg hn0] at hb
  exact (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
    (1 : ℝ) = Real.exp n * Real.exp (-n)).le.trans ((mul_le_mul_of_nonneg_right hb
      (Real.exp_pos _).le).trans (by
        nlinarith [show 0 ≤ (1 + (n : ℝ)) ^ N * Real.exp (-(n : ℝ)) by positivity]))

/-- Rapidly decreasing sequences belong to `𝒢'(ℤ²)`. -/
theorem IsRapidlyDecreasingSeq.isSlowGrowthSeq {μ : ℤ × ℤ → ℂ} (hμ : IsRapidlyDecreasingSeq μ) :
    IsSlowGrowthSeq μ := ⟨0, rapidSeminorm (0, 0) μ, rapidSeminorm_nonneg (0, 0) μ, fun k ↦ by
  simpa using hμ.le_rapidSeminorm (0, 0) k⟩

/-- Duality pairing `∑_{k ∈ ℤ²} η_k μ_k` between `η ∈ 𝒢'(ℤ²)` and `μ ∈ 𝒢(ℤ²)`. -/
def seqPairing (η μ : ℤ × ℤ → ℂ) : ℂ := ∑' k : ℤ × ℤ, η k * μ k

theorem seqPairing_def (η μ : ℤ × ℤ → ℂ) : seqPairing η μ = ∑' k : ℤ × ℤ, η k * μ k := by rfl

/-- Absolute convergence of the duality pairing `∑_k ‖η_k μ_k‖` for `η ∈ 𝒢'(ℤ²)` and `μ ∈ 𝒢(ℤ²)`. -/
theorem summable_norm_mul_of_slowGrowth_of_rapidlyDecreasing {η μ : ℤ × ℤ → ℂ}
    (hη : IsSlowGrowthSeq η) (hμ : IsRapidlyDecreasingSeq μ) :
    Summable fun k : ℤ × ℤ ↦ ‖η k * μ k‖ := by
  obtain ⟨N, C, hC, hbound⟩ := hη
  have hpow (k : ℤ × ℤ) :
      (1 + freqNorm k) ^ N ≤ 3 ^ N * (1 + |(k.1 : ℝ)| ^ N + |(k.2 : ℝ)| ^ N) := by
    let M : ℝ := max 1 (max |(k.1 : ℝ)| |(k.2 : ℝ)|)
    have hsum : 1 + freqNorm k ≤ 3 * M := by
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMk1 : |(k.1 : ℝ)| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hMk2 : |(k.2 : ℝ)| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      linarith [freqNorm_le_abs_add_abs k]
    have hMp : M ^ N ≤ 1 + |(k.1 : ℝ)| ^ N + |(k.2 : ℝ)| ^ N := by
      rcases le_max_iff.1 (le_rfl : M ≤ max 1 (max |(k.1 : ℝ)| |(k.2 : ℝ)|)) with h1 | h23
      · exact (pow_le_pow_left₀ (by positivity) h1 N).trans (by
          rw [one_pow]; linarith [pow_nonneg (abs_nonneg (k.1 : ℝ)) N,
            pow_nonneg (abs_nonneg (k.2 : ℝ)) N])
      · rcases le_max_iff.1 h23 with h2 | h3
        · exact (pow_le_pow_left₀ (by positivity) h2 N).trans
            (by linarith [pow_nonneg (abs_nonneg (k.2 : ℝ)) N])
        · exact (pow_le_pow_left₀ (by positivity) h3 N).trans
            (by linarith [pow_nonneg (abs_nonneg (k.1 : ℝ)) N])
    exact (pow_le_pow_left₀ (by positivity [freqNorm_nonneg k]) hsum N).trans
      ((mul_pow 3 M N).le.trans (mul_le_mul_of_nonneg_left hMp (by positivity)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((((hμ (0, 0)).add (hμ (N, 0))).add (hμ (0, N))).mul_left (C * 3 ^ N))
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow k) hC)
      (norm_nonneg _)).trans_eq (by simp only [pow_zero, one_mul, mul_one]; ring))

/-- Summability of `k ↦ η_k μ_k` for `η ∈ 𝒢'(ℤ²)` and `μ ∈ 𝒢(ℤ²)`. -/
theorem summable_mul_of_slowGrowth_of_rapidlyDecreasing {η μ : ℤ × ℤ → ℂ}
    (hη : IsSlowGrowthSeq η) (hμ : IsRapidlyDecreasingSeq μ) :
    Summable fun k : ℤ × ℤ ↦ η k * μ k :=
  (summable_norm_mul_of_slowGrowth_of_rapidlyDecreasing hη hμ).of_norm

/-- Additivity of `seqPairing` in the slow-growth argument. -/
theorem seqPairing_add_left {η₁ η₂ μ : ℤ × ℤ → ℂ} (hη₁ : IsSlowGrowthSeq η₁)
    (hη₂ : IsSlowGrowthSeq η₂) (hμ : IsRapidlyDecreasingSeq μ) :
    seqPairing (η₁ + η₂) μ = seqPairing η₁ μ + seqPairing η₂ μ := by
  rw [seqPairing_def, seqPairing_def, seqPairing_def,
    ← (summable_mul_of_slowGrowth_of_rapidlyDecreasing hη₁ hμ).tsum_add
      (summable_mul_of_slowGrowth_of_rapidlyDecreasing hη₂ hμ)]
  exact tsum_congr fun k ↦ add_mul (η₁ k) (η₂ k) (μ k)

@[simp, grind =] theorem seqPairing_single_right (η : ℤ × ℤ → ℂ) (k : ℤ × ℤ) (c : ℂ) :
    seqPairing η (Pi.single k c) = η k * c := by
  rw [seqPairing_def, tsum_eq_single k fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

/-- Nondegeneracy of the distributional Fourier pairing `seqPairing` against test sequences in
`𝒢(ℤ²)`: any two Fourier coefficient sequences agreeing on all `μ ∈ 𝒢(ℤ²)` are equal. -/
theorem eq_of_forall_seqPairing_eq {η₁ η₂ : ℤ × ℤ → ℂ}
    (h : ∀ μ, IsRapidlyDecreasingSeq μ → seqPairing η₁ μ = seqPairing η₂ μ) : η₁ = η₂ :=
  funext fun k ↦ by simpa using h (Pi.single k 1) (isRapidlyDecreasingSeq_single k 1)

end Papers.arxiv_2210_09130
