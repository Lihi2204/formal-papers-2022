module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# 2D Torus Geometry, Fourier Multipliers, and Quasi-Periodic Hilbert Transform

This module formalizes the two-dimensional torus framework, characteristic-line extraction,
Fourier multiplier calculus, mean-zero projections, directional derivatives, and the
quasi-periodic Hilbert transform from Section 2.1 of `arXiv:2208.05954v2` (`eq:quasi_eta`,
`eq:periodic:eta`, `eq:hilbert`, `eq:sgn:def`, `eq:da:H:fmult`, `eq:xi:def`), proven under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.Circle2Pi` and `Torus2`: the `2π`-periodic additive circle
  `AddCircle (2 * π)` and two-dimensional torus `Circle2Pi × Circle2Pi`, with normalized Haar
  measure `haarTorus2`, periodic lift `torusLift`, characteristic-line extraction `extract1D`,
  periodic embedding `liftPeriodic`, and horizontal coordinate reconstruction `reconstructXi`.
* `Papers.arxiv_2208_05954.torusFourier` and `torusFourierCoeff`: 2D Fourier characters and
  coefficients on `Torus2`, with orthogonality, linearity, and smooth Fourier series inversion.
* `Papers.arxiv_2208_05954.dirDerivMult`, `hilbertMult`, `projZeroMult`, and `projNonzeroMult`:
  Fourier multipliers for `∂_α`, `H`, `P₀`, and `P`, together with their algebraic identities.
* `Papers.arxiv_2208_05954.torusMean`, `projZero`, `projNonzero`, `partialAlpha1`,
  `partialAlpha2`, `dirDeriv`, `hilbertTransformC`, and `hilbertTransform`: torus-level operators,
  smoothness preservation on `IsSmoothTorus2` / `IsSmoothTorus2C`, characteristic-line
  differentiation `hasDerivAt_extract1D`, and vanishing mean of derivatives.

## Source correspondence

* `bifurcation.tex` `eq:quasi_eta`, `eq:periodic:eta`, `eq:xi:def`: `Circle2Pi`, `Torus2`,
  `haarTorus2`, `extract1D`, `liftPeriodic`, `reconstructXi`, `torusFourier`, `torusFourierCoeff`.
* `bifurcation.tex` `eq:hilbert`, `eq:sgn:def`, `eq:da:H:fmult`: `dirDerivMult`, `hilbertMult`,
  `projZeroMult`, `projNonzeroMult`, `torusMean`, `projZero`, `projNonzero`, `partialAlpha1`,
  `partialAlpha2`, `dirDeriv`, `hilbertTransformC`, `hilbertTransform`, `hasDerivAt_extract1D`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate Real

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: 2D Torus Geometry, Extraction, and Periodic Restriction -/

/-- The `2π`-periodic additive circle `ℝ / (2πℤ)`. -/
abbrev Circle2Pi := AddCircle (2 * π)

/-- The two-dimensional torus `𝕋² = (ℝ / (2πℤ)) × (ℝ / (2πℤ))`. -/
abbrev Torus2 := Circle2Pi × Circle2Pi

/-- Normalized Haar probability measure on `Torus2`. -/
def haarTorus2 : Measure Torus2 :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

theorem haarTorus2_def :
    haarTorus2 = AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by
  rfl

instance instIsProbabilityMeasureHaarTorus2 : IsProbabilityMeasure haarTorus2 := by
  rw [haarTorus2_def]
  exact Measure.prod.instIsProbabilityMeasure _ _

instance instIsAddRightInvariantHaarTorus2 : haarTorus2.IsAddRightInvariant := by
  rw [haarTorus2_def]
  exact Measure.prod.instIsAddRightInvariant

instance instIsNegInvariantHaarTorus2 : haarTorus2.IsNegInvariant := by
  rw [haarTorus2_def]
  refine ⟨?_⟩
  change Measure.map (fun x : Torus2 ↦ -x)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) =
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  have hneg : (fun x : Torus2 ↦ -x) = Prod.map Neg.neg Neg.neg := by
    ext x <;> rfl
  rw [hneg, ← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  change AddCircle.haarAddCircle.neg.prod AddCircle.haarAddCircle.neg = _
  rw [Measure.IsNegInvariant.neg_eq_self]

theorem haarTorus2_isOpenPosMeasure : haarTorus2.IsOpenPosMeasure := by
  rw [haarTorus2_def]
  exact Measure.prod.instIsOpenPosMeasure

instance instIsOpenPosMeasureHaarTorus2 : haarTorus2.IsOpenPosMeasure :=
  haarTorus2_isOpenPosMeasure

/-- Lift of a torus function on `Torus2` to a `(2π, 2π)`-periodic function on `ℝ × ℝ`. -/
def torusLift {β : Type*} (f : Torus2 → β) (p : ℝ × ℝ) : β :=
  f ((p.1 : Circle2Pi), (p.2 : Circle2Pi))

theorem torusLift_def {β : Type*} (f : Torus2 → β) :
    torusLift f = fun p : ℝ × ℝ ↦ f ((p.1 : Circle2Pi), (p.2 : Circle2Pi)) := by
  rfl

@[simp]
theorem torusLift_apply {β : Type*} (f : Torus2 → β) (p : ℝ × ℝ) :
    torusLift f p = f ((p.1 : Circle2Pi), (p.2 : Circle2Pi)) := by
  rfl

/-- Extraction of a 1D function along the characteristic line `(α, k * α)` on `Torus2`. -/
def extract1D {β : Type*} (k : ℝ) (f : Torus2 → β) (α : ℝ) : β :=
  f ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))

theorem extract1D_def {β : Type*} (k : ℝ) (f : Torus2 → β) :
    extract1D k f = fun α : ℝ ↦ f ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) := by
  rfl

@[simp]
theorem extract1D_apply {β : Type*} (k : ℝ) (f : Torus2 → β) (α : ℝ) :
    extract1D k f α = f ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) := by
  rfl

/-- Embedding of a `2π`-periodic function on `Circle2Pi` into `Torus2` independent of `α₂`. -/
def liftPeriodic {β : Type*} (g : Circle2Pi → β) : Torus2 → β :=
  fun x ↦ g x.1

theorem liftPeriodic_def {β : Type*} (g : Circle2Pi → β) :
    liftPeriodic g = fun x : Torus2 ↦ g x.1 := by
  rfl

@[simp]
theorem liftPeriodic_apply {β : Type*} (g : Circle2Pi → β) (x : Torus2) :
    liftPeriodic g x = g x.1 := by
  rfl

theorem extract1D_liftPeriodic {β : Type*} (k : ℝ) (g : Circle2Pi → β) (α : ℝ) :
    extract1D k (liftPeriodic g) α = g (α : Circle2Pi) := by
  rfl

/-- Predicate expressing that a torus function is independent of its second coordinate `α₂`. -/
def IsPeriodicTorus {β : Type*} (f : Torus2 → β) : Prop :=
  ∀ α₁ α₂ : Circle2Pi, f (α₁, α₂) = f (α₁, 0)

theorem isPeriodicTorus_def {β : Type*} (f : Torus2 → β) :
    IsPeriodicTorus f = ∀ α₁ α₂ : Circle2Pi, f (α₁, α₂) = f (α₁, 0) := by
  rfl

theorem isPeriodicTorus_iff {β : Type*} {f : Torus2 → β} :
    IsPeriodicTorus f ↔ ∀ α₁ α₂ : Circle2Pi, f (α₁, α₂) = f (α₁, 0) :=
  Iff.rfl

theorem isPeriodicTorus_liftPeriodic {β : Type*} (g : Circle2Pi → β) :
    IsPeriodicTorus (liftPeriodic g) :=
  fun _ _ ↦ rfl

theorem extract1D_eq_of_isPeriodicTorus {β : Type*} {f : Torus2 → β}
    (hf : IsPeriodicTorus f) (k α : ℝ) :
    extract1D k f α = f ((α : Circle2Pi), 0) :=
  hf (α : Circle2Pi) ((k * α : ℝ) : Circle2Pi)

/-- Physical horizontal surface coordinate `x̃(α) = α + ξ(α, k * α)`. -/
def reconstructXi (k : ℝ) (ξ : Torus2 → ℝ) (α : ℝ) : ℝ :=
  α + extract1D k ξ α

theorem reconstructXi_def (k : ℝ) (ξ : Torus2 → ℝ) :
    reconstructXi k ξ = fun α : ℝ ↦ α + extract1D k ξ α := by
  rfl

@[simp]
theorem reconstructXi_apply (k : ℝ) (ξ : Torus2 → ℝ) (α : ℝ) :
    reconstructXi k ξ α = α + extract1D k ξ α := by
  rfl

theorem reconstructXi_zero (k : ℝ) (α : ℝ) :
    reconstructXi k (fun _ ↦ 0) α = α := by
  simp

theorem integral_torus2_neg_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) :
    ∫ x : Torus2, f (-x) ∂haarTorus2 = ∫ x : Torus2, f x ∂haarTorus2 :=
  integral_neg_eq_self f haarTorus2

theorem integral_torus2_add_right_eq_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2 → E) (c : Torus2) :
    ∫ x : Torus2, f (x + c) ∂haarTorus2 = ∫ x : Torus2, f x ∂haarTorus2 :=
  integral_add_right_eq_self f c

theorem neg_pi_circle2Pi : -((π : ℝ) : Circle2Pi) = ((π : ℝ) : Circle2Pi) := by
  rw [← AddCircle.coe_neg, eq_comm, ← AddCircle.coe_add_period (2 * π) (-π)]
  congr 1
  ring

theorem fourier_pi_circle2Pi (n : ℤ) :
    fourier n ((π : ℝ) : Circle2Pi) = (-1 : ℂ) ^ n := by
  rw [fourier_coe_apply]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : 2 * (π : ℂ) * Complex.I * n * π / (2 * π) = n * ((π : ℂ) * Complex.I) := by
    field_simp
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem fourier_re_zero (j : ℤ) : (fourier j (0 : Circle2Pi)).re = 1 := by
  rw [fourier_eval_zero, Complex.one_re]

theorem fourier_re_pi (j : ℤ) :
    (fourier j ((π : ℝ) : Circle2Pi)).re = (-1 : ℝ) ^ j := by
  rw [fourier_pi_circle2Pi j]
  have h : ((-1 : ℂ) ^ j) = ((((-1 : ℝ) ^ j : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-! ### Section 2: 2D Fourier Analysis, Multipliers, Projections, and Directional Derivatives -/

/-- The `(j₁, j₂)`-th complex Fourier monomial `e^{i (j₁ α₁ + j₂ α₂)}` on `Torus2`. -/
def torusFourier (j : ℤ × ℤ) (x : Torus2) : ℂ :=
  fourier j.1 x.1 * fourier j.2 x.2

theorem torusFourier_def (j : ℤ × ℤ) :
    torusFourier j = fun x : Torus2 ↦ fourier j.1 x.1 * fourier j.2 x.2 := by
  rfl

@[simp]
theorem torusFourier_apply (j : ℤ × ℤ) (x : Torus2) :
    torusFourier j x = fourier j.1 x.1 * fourier j.2 x.2 := by
  rfl

theorem torusFourier_coe_apply (j : ℤ × ℤ) (α₁ α₂ : ℝ) :
    torusFourier j ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      Complex.exp (Complex.I * ((j.1 : ℂ) * α₁ + (j.2 : ℂ) * α₂)) := by
  rw [torusFourier_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1
  push_cast
  field_simp

theorem extract1D_torusFourier (k : ℝ) (j : ℤ × ℤ) (α : ℝ) :
    extract1D k (torusFourier j) α =
      Complex.exp (Complex.I * ((j.1 : ℂ) + (k : ℂ) * j.2) * α) := by
  rw [extract1D_apply, torusFourier_coe_apply]
  congr 1
  push_cast
  ring

theorem torusFourier_zero (x : Torus2) : torusFourier (0, 0) x = 1 := by
  simp [torusFourier_apply]

theorem torusFourier_neg (j : ℤ × ℤ) (x : Torus2) :
    torusFourier (-j) x = starRingEnd ℂ (torusFourier j x) := by
  simp [torusFourier_apply]

theorem torusFourier_add (j l : ℤ × ℤ) (x : Torus2) :
    torusFourier (j + l) x = torusFourier j x * torusFourier l x := by
  simp only [torusFourier_apply, Prod.fst_add, Prod.snd_add, fourier_add]
  ring

theorem torusFourier_add_point (j : ℤ × ℤ) (x y : Torus2) :
    torusFourier j (x + y) = torusFourier j x * torusFourier j y := by
  simp only [torusFourier_apply, Prod.fst_add, Prod.snd_add, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]
  ring

theorem torusFourier_neg_point (j : ℤ × ℤ) (x : Torus2) :
    torusFourier j (-x) = torusFourier (-j) x := by
  simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg, fourier_apply, smul_neg, neg_smul]

theorem norm_torusFourier (j : ℤ × ℤ) (x : Torus2) : ‖torusFourier j x‖ = 1 := by
  simp [torusFourier_apply, fourier_apply, Circle.norm_coe]

theorem continuous_torusFourier (j : ℤ × ℤ) : Continuous (torusFourier j) := by
  rw [torusFourier_def]
  fun_prop

/-- The `(j₁, j₂)`-th 2D Fourier coefficient `(4π²)⁻¹ ∬_{𝕋²} f(α) e^{-i(j₁ α₁ + j₂ α₂)} dα`. -/
def torusFourierCoeff (f : Torus2 → ℂ) (j : ℤ × ℤ) : ℂ :=
  ∫ x : Torus2, torusFourier (-j) x * f x ∂haarTorus2

theorem torusFourierCoeff_def (f : Torus2 → ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff f j = ∫ x : Torus2, torusFourier (-j) x * f x ∂haarTorus2 := by
  rfl

/-- Fourier multiplier of the directional derivative `∂_α = ∂_{α₁} + k ∂_{α₂}`. -/
def dirDerivMult (k : ℝ) (j : ℤ × ℤ) : ℂ :=
  Complex.I * ((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ))

theorem dirDerivMult_def (k : ℝ) :
    dirDerivMult k = fun j : ℤ × ℤ ↦ Complex.I * ((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) := by
  rfl

@[simp]
theorem dirDerivMult_apply (k : ℝ) (j : ℤ × ℤ) :
    dirDerivMult k j = Complex.I * ((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) := by
  rfl

/-- Fourier multiplier of the quasi-periodic Hilbert transform `H`. -/
def hilbertMult (k : ℝ) (j : ℤ × ℤ) : ℂ :=
  (-Complex.I) * (Real.sign ((j.1 : ℝ) + k * (j.2 : ℝ)) : ℂ)

theorem hilbertMult_def (k : ℝ) :
    hilbertMult k = fun j : ℤ × ℤ ↦
      (-Complex.I) * (Real.sign ((j.1 : ℝ) + k * (j.2 : ℝ)) : ℂ) := by
  rfl

@[simp]
theorem hilbertMult_apply (k : ℝ) (j : ℤ × ℤ) :
    hilbertMult k j = (-Complex.I) * (Real.sign ((j.1 : ℝ) + k * (j.2 : ℝ)) : ℂ) := by
  rfl

/-- Fourier multiplier of the zero-mode mean projection `P₀`. -/
def projZeroMult (j : ℤ × ℤ) : ℂ :=
  if j = (0, 0) then 1 else 0

theorem projZeroMult_def :
    projZeroMult = fun j : ℤ × ℤ ↦ if j = (0, 0) then (1 : ℂ) else 0 := by
  rfl

theorem projZeroMult_apply (j : ℤ × ℤ) :
    projZeroMult j = if j = (0, 0) then 1 else 0 := by
  rfl

/-- Fourier multiplier of the mean-zero projection `P = id - P₀`. -/
def projNonzeroMult (j : ℤ × ℤ) : ℂ :=
  if j = (0, 0) then 0 else 1

theorem projNonzeroMult_def :
    projNonzeroMult = fun j : ℤ × ℤ ↦ if j = (0, 0) then (0 : ℂ) else 1 := by
  rfl

theorem projNonzeroMult_apply (j : ℤ × ℤ) :
    projNonzeroMult j = if j = (0, 0) then 0 else 1 := by
  rfl

/-- Exact multiplier identity `Ĥ_{j₁, j₂} * ∂̂_{j₁, j₂} = |j₁ + k j₂|`. -/
theorem hilbertMult_mul_dirDerivMult (k : ℝ) (j : ℤ × ℤ) :
    hilbertMult k j * dirDerivMult k j = ((|(j.1 : ℝ) + k * (j.2 : ℝ)| : ℝ) : ℂ) := by
  set x : ℝ := (j.1 : ℝ) + k * (j.2 : ℝ)
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hsgn : Real.sign x * x = |x| := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx]
      ring
    · rw [hx, Real.sign_zero, abs_zero, zero_mul]
    · rw [Real.sign_of_pos hx, abs_of_pos hx]
      ring
  calc
    hilbertMult k j * dirDerivMult k j
        = ((-Complex.I) * Complex.I) * ((Real.sign x * x : ℝ) : ℂ) := by
          simp only [hilbertMult_apply, dirDerivMult_apply, x]
          push_cast
          ring
    _ = ((|x| : ℝ) : ℂ) := by
          rw [hI, one_mul, hsgn]

theorem dirDerivMult_sq (k : ℝ) (j : ℤ × ℤ) :
    dirDerivMult k j * dirDerivMult k j = -(((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) ^ 2) := by
  simp only [dirDerivMult_apply]
  calc
    Complex.I * ((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) *
        (Complex.I * ((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)))
        = (Complex.I * Complex.I) * (((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) ^ 2) := by ring
    _ = -(((j.1 : ℂ) + (k : ℂ) * (j.2 : ℂ)) ^ 2) := by rw [Complex.I_mul_I, neg_one_mul]

theorem hilbertMult_neg (k : ℝ) (j : ℤ × ℤ) :
    hilbertMult k (-j) = starRingEnd ℂ (hilbertMult k j) := by
  have hneg : ((-j).1 : ℝ) + k * ((-j).2 : ℝ) = -((j.1 : ℝ) + k * (j.2 : ℝ)) := by
    simp
    ring
  simp only [hilbertMult_apply, hneg, Real.sign_neg, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  ring

theorem hilbertMult_neg_eq (k : ℝ) (j : ℤ × ℤ) :
    hilbertMult k (-j) = -hilbertMult k j := by
  have hneg : ((-j).1 : ℝ) + k * ((-j).2 : ℝ) = -((j.1 : ℝ) + k * (j.2 : ℝ)) := by
    simp
    ring
  simp only [hilbertMult_apply, hneg, Real.sign_neg]
  push_cast
  ring

theorem dirDerivMult_neg (k : ℝ) (j : ℤ × ℤ) :
    dirDerivMult k (-j) = -dirDerivMult k j := by
  simp only [dirDerivMult_apply, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

theorem norm_hilbertMult_le (k : ℝ) (j : ℤ × ℤ) : ‖hilbertMult k j‖ ≤ 1 := by
  rw [hilbertMult_apply, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  set x : ℝ := (j.1 : ℝ) + k * (j.2 : ℝ)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Real.sign_of_neg hx, abs_neg, abs_one]
  · rw [hx, Real.sign_zero, abs_zero]
    exact zero_le_one
  · rw [Real.sign_of_pos hx, abs_one]

@[simp]
theorem projZeroMult_mul_self (j : ℤ × ℤ) :
    projZeroMult j * projZeroMult j = projZeroMult j := by
  by_cases hj : j = (0, 0) <;> simp [projZeroMult_apply, hj]

@[simp]
theorem projNonzeroMult_mul_self (j : ℤ × ℤ) :
    projNonzeroMult j * projNonzeroMult j = projNonzeroMult j := by
  by_cases hj : j = (0, 0) <;> simp [projNonzeroMult_apply, hj]

@[simp]
theorem projZeroMult_mul_projNonzeroMult (j : ℤ × ℤ) :
    projZeroMult j * projNonzeroMult j = 0 := by
  by_cases hj : j = (0, 0) <;> simp [projZeroMult_apply, projNonzeroMult_apply, hj]

@[simp]
theorem projNonzeroMult_mul_projZeroMult (j : ℤ × ℤ) :
    projNonzeroMult j * projZeroMult j = 0 := by
  by_cases hj : j = (0, 0) <;> simp [projZeroMult_apply, projNonzeroMult_apply, hj]

@[simp]
theorem projZeroMult_add_projNonzeroMult (j : ℤ × ℤ) :
    projZeroMult j + projNonzeroMult j = 1 := by
  by_cases hj : j = (0, 0) <;> simp [projZeroMult_apply, projNonzeroMult_apply, hj]

/-- Torus average `P₀[f] = (4π²)⁻¹ ∬_{𝕋²} f(α₁, α₂) dα₁ dα₂` for real functions. -/
def torusMean (f : Torus2 → ℝ) : ℝ :=
  ∫ x : Torus2, f x ∂haarTorus2

theorem torusMean_def (f : Torus2 → ℝ) :
    torusMean f = ∫ x : Torus2, f x ∂haarTorus2 := by
  rfl

/-- Torus average `P₀[f]` for complex-valued functions. -/
def torusMeanC (f : Torus2 → ℂ) : ℂ :=
  ∫ x : Torus2, f x ∂haarTorus2

theorem torusMeanC_def (f : Torus2 → ℂ) :
    torusMeanC f = ∫ x : Torus2, f x ∂haarTorus2 := by
  rfl

/-- Constant-mode projection `P₀` on real torus functions. -/
def projZero (f : Torus2 → ℝ) : Torus2 → ℝ :=
  fun _ ↦ torusMean f

theorem projZero_def (f : Torus2 → ℝ) :
    projZero f = fun _ : Torus2 ↦ torusMean f := by
  rfl

@[simp]
theorem projZero_apply (f : Torus2 → ℝ) (x : Torus2) :
    projZero f x = torusMean f := by
  rfl

/-- Mean-zero projection `P = id - P₀` on real torus functions. -/
def projNonzero (f : Torus2 → ℝ) : Torus2 → ℝ :=
  fun x ↦ f x - torusMean f

theorem projNonzero_def (f : Torus2 → ℝ) :
    projNonzero f = fun x : Torus2 ↦ f x - torusMean f := by
  rfl

@[simp]
theorem projNonzero_apply (f : Torus2 → ℝ) (x : Torus2) :
    projNonzero f x = f x - torusMean f := by
  rfl

/-- Constant-mode projection `P₀` on complex torus functions. -/
def projZeroC (f : Torus2 → ℂ) : Torus2 → ℂ :=
  fun _ ↦ torusMeanC f

theorem projZeroC_def (f : Torus2 → ℂ) :
    projZeroC f = fun _ : Torus2 ↦ torusMeanC f := by
  rfl

@[simp]
theorem projZeroC_apply (f : Torus2 → ℂ) (x : Torus2) :
    projZeroC f x = torusMeanC f := by
  rfl

/-- Mean-zero projection `P = id - P₀` on complex torus functions. -/
def projNonzeroC (f : Torus2 → ℂ) : Torus2 → ℂ :=
  fun x ↦ f x - torusMeanC f

theorem projNonzeroC_def (f : Torus2 → ℂ) :
    projNonzeroC f = fun x : Torus2 ↦ f x - torusMeanC f := by
  rfl

@[simp]
theorem projNonzeroC_apply (f : Torus2 → ℂ) (x : Torus2) :
    projNonzeroC f x = f x - torusMeanC f := by
  rfl

@[simp]
theorem torusMean_const (c : ℝ) : torusMean (fun _ ↦ c) = c := by
  simp [torusMean_def]

@[simp]
theorem torusMeanC_const (c : ℂ) : torusMeanC (fun _ ↦ c) = c := by
  simp [torusMeanC_def]

theorem torusMean_add {f g : Torus2 → ℝ} (hf : Integrable f haarTorus2)
    (hg : Integrable g haarTorus2) :
    torusMean (fun x ↦ f x + g x) = torusMean f + torusMean g :=
  integral_add hf hg

theorem torusMean_sub {f g : Torus2 → ℝ} (hf : Integrable f haarTorus2)
    (hg : Integrable g haarTorus2) :
    torusMean (fun x ↦ f x - g x) = torusMean f - torusMean g :=
  integral_sub hf hg

theorem torusMean_smul (c : ℝ) (f : Torus2 → ℝ) :
    torusMean (fun x ↦ c * f x) = c * torusMean f :=
  integral_const_mul c f

theorem torusMean_neg (f : Torus2 → ℝ) :
    torusMean (fun x ↦ -f x) = -torusMean f :=
  integral_neg f

theorem torusMeanC_add {f g : Torus2 → ℂ} (hf : Integrable f haarTorus2)
    (hg : Integrable g haarTorus2) :
    torusMeanC (fun x ↦ f x + g x) = torusMeanC f + torusMeanC g :=
  integral_add hf hg

theorem torusMeanC_sub {f g : Torus2 → ℂ} (hf : Integrable f haarTorus2)
    (hg : Integrable g haarTorus2) :
    torusMeanC (fun x ↦ f x - g x) = torusMeanC f - torusMeanC g :=
  integral_sub hf hg

theorem torusMeanC_smul (c : ℂ) (f : Torus2 → ℂ) :
    torusMeanC (fun x ↦ c * f x) = c * torusMeanC f :=
  integral_const_mul c f

theorem torusMeanC_neg (f : Torus2 → ℂ) :
    torusMeanC (fun x ↦ -f x) = -torusMeanC f :=
  integral_neg f

theorem torusMean_projNonzero {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) :
    torusMean (projNonzero f) = 0 := by
  rw [projNonzero_def, torusMean_sub hf (integrable_const _), torusMean_const, sub_self]

@[simp]
theorem projZero_projZero (f : Torus2 → ℝ) :
    projZero (projZero f) = projZero f := by
  ext x
  simp [projZero_def]

@[simp]
theorem projNonzero_projZero (f : Torus2 → ℝ) :
    projNonzero (projZero f) = 0 := by
  ext x
  simp [projZero_def]

theorem projZero_projNonzero {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) :
    projZero (projNonzero f) = 0 := by
  ext x
  simp [torusMean_projNonzero hf]

theorem projNonzero_idem {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) :
    projNonzero (projNonzero f) = projNonzero f := by
  ext x
  simp [torusMean_projNonzero hf]

theorem projNonzero_projNonzero {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) :
    projNonzero (projNonzero f) = projNonzero f :=
  projNonzero_idem hf

theorem projZero_add_projNonzero (f : Torus2 → ℝ) :
    projZero f + projNonzero f = f := by
  ext x
  simp

theorem projNonzero_add_const {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) (c : ℝ) :
    projNonzero (fun x ↦ f x + c) = projNonzero f := by
  ext x
  simp only [projNonzero_apply, torusMean_add hf (integrable_const c), torusMean_const]
  ring

theorem projNonzero_sub_const {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) (c : ℝ) :
    projNonzero (fun x ↦ f x - c) = projNonzero f := by
  simpa [sub_eq_add_neg] using projNonzero_add_const hf (-c)

theorem integral_projZero_mul_projNonzero {f : Torus2 → ℝ} (hf : Integrable f haarTorus2) :
    ∫ x : Torus2, projZero f x * projNonzero f x ∂haarTorus2 = 0 := by
  simp only [projZero_apply]
  rw [integral_const_mul, ← torusMean_def, torusMean_projNonzero hf, mul_zero]

/-- Partial derivative `∂_{α₁} f` on `Torus2`. -/
def partialAlpha1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (x : Torus2) : E :=
  deriv (fun t : ℝ ↦ f (x.1 + (t : Circle2Pi), x.2)) 0

theorem partialAlpha1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (x : Torus2) :
    partialAlpha1 f x = deriv (fun t : ℝ ↦ f (x.1 + (t : Circle2Pi), x.2)) 0 := by
  rfl

/-- Partial derivative `∂_{α₂} f` on `Torus2`. -/
def partialAlpha2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (x : Torus2) : E :=
  deriv (fun t : ℝ ↦ f (x.1, x.2 + (t : Circle2Pi))) 0

theorem partialAlpha2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (x : Torus2) :
    partialAlpha2 f x = deriv (fun t : ℝ ↦ f (x.1, x.2 + (t : Circle2Pi))) 0 := by
  rfl

/-- Directional derivative `∂_α f = (∂_{α₁} + k ∂_{α₂}) f` along `(1, k)`. -/
def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Torus2 → E) (x : Torus2) : E :=
  partialAlpha1 f x + k • partialAlpha2 f x

theorem dirDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Torus2 → E) :
    dirDeriv k f = fun x : Torus2 ↦ partialAlpha1 f x + k • partialAlpha2 f x := by
  rfl

@[simp]
theorem dirDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Torus2 → E) (x : Torus2) :
    dirDeriv k f x = partialAlpha1 f x + k • partialAlpha2 f x := by
  rfl

private lemma torusLift_line1 {E : Type*} (f : Torus2 → E) (α₁ α₂ t : ℝ) :
    f (((α₁ : Circle2Pi) + (t : Circle2Pi)), (α₂ : Circle2Pi)) =
      torusLift f (α₁ + t, α₂) := by
  simp [torusLift_apply]

private lemma torusLift_line2 {E : Type*} (f : Torus2 → E) (α₁ α₂ t : ℝ) :
    f ((α₁ : Circle2Pi), ((α₂ : Circle2Pi) + (t : Circle2Pi))) =
      torusLift f (α₁, α₂ + t) := by
  simp [torusLift_apply]

theorem partialAlpha1_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (α₁ α₂ : ℝ)
    (hf : DifferentiableAt ℝ (torusLift f) (α₁, α₂)) :
    partialAlpha1 f ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      fderiv ℝ (torusLift f) (α₁, α₂) (1, 0) := by
  rw [partialAlpha1_def]
  have hcomp : (fun t : ℝ ↦ f (((α₁ : Circle2Pi) + (t : Circle2Pi)), (α₂ : Circle2Pi))) =
      (torusLift f) ∘ (fun t : ℝ ↦ (α₁ + t, α₂)) := by
    ext t
    exact torusLift_line1 f α₁ α₂ t
  rw [hcomp]
  have hline : HasDerivAt (fun t : ℝ ↦ (α₁ + t, α₂)) (1, 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add α₁).prodMk (hasDerivAt_const (0 : ℝ) α₂)
  have hf' : HasFDerivAt (torusLift f) (fderiv ℝ (torusLift f) (α₁, α₂)) (α₁ + 0, α₂) := by
    rw [add_zero]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).deriv

theorem partialAlpha2_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (α₁ α₂ : ℝ)
    (hf : DifferentiableAt ℝ (torusLift f) (α₁, α₂)) :
    partialAlpha2 f ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      fderiv ℝ (torusLift f) (α₁, α₂) (0, 1) := by
  rw [partialAlpha2_def]
  have hcomp : (fun t : ℝ ↦ f ((α₁ : Circle2Pi), ((α₂ : Circle2Pi) + (t : Circle2Pi)))) =
      (torusLift f) ∘ (fun t : ℝ ↦ (α₁, α₂ + t)) := by
    ext t
    exact torusLift_line2 f α₁ α₂ t
  rw [hcomp]
  have hline : HasDerivAt (fun t : ℝ ↦ (α₁, α₂ + t)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) α₁).prodMk ((hasDerivAt_id (0 : ℝ)).const_add α₂)
  have hf' : HasFDerivAt (torusLift f) (fderiv ℝ (torusLift f) (α₁, α₂)) (α₁, α₂ + 0) := by
    rw [add_zero]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).deriv

/-- Characteristic-line directional derivative commutation:
`(∂_α f)(α, k α) = d/dα [f(α, k α)]`. -/
theorem hasDerivAt_extract1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Torus2 → E) (α : ℝ)
    (hf : DifferentiableAt ℝ (torusLift f) (α, k * α)) :
    HasDerivAt (extract1D k f)
      (partialAlpha1 f ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi)) +
        k • partialAlpha2 f ((α : Circle2Pi), ((k * α : ℝ) : Circle2Pi))) α := by
  rw [partialAlpha1_coe f α (k * α) hf, partialAlpha2_coe f α (k * α) hf]
  have hlin : fderiv ℝ (torusLift f) (α, k * α) (1, 0) +
      k • fderiv ℝ (torusLift f) (α, k * α) (0, 1) =
      fderiv ℝ (torusLift f) (α, k * α) (1, k) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin]
  have hγ : HasFDerivAt (fun t : ℝ ↦ (t, k * t))
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (k * 1))) α :=
    (hasDerivAt_id α).hasFDerivAt.prodMk ((hasDerivAt_id α).const_mul k).hasFDerivAt
  have hcomp := (hf.hasFDerivAt.comp α hγ).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp

theorem extract1D_dirDeriv_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Torus2 → E) (α : ℝ)
    (hf : DifferentiableAt ℝ (torusLift f) (α, k * α)) :
    extract1D k (dirDeriv k f) α = deriv (extract1D k f) α :=
  (hasDerivAt_extract1D k f α hf).deriv.symm

/-- Quasi-periodic Hilbert transform `H[f]` on complex torus functions. -/
def hilbertTransformC (k : ℝ) (f : Torus2 → ℂ) (x : Torus2) : ℂ :=
  ∑' j : ℤ × ℤ, hilbertMult k j * torusFourierCoeff f j * torusFourier j x

theorem hilbertTransformC_def (k : ℝ) (f : Torus2 → ℂ) (x : Torus2) :
    hilbertTransformC k f x =
      ∑' j : ℤ × ℤ, hilbertMult k j * torusFourierCoeff f j * torusFourier j x := by
  rfl

/-- Quasi-periodic Hilbert transform `H[η]` on real torus functions. -/
def hilbertTransform (k : ℝ) (f : Torus2 → ℝ) (x : Torus2) : ℝ :=
  (hilbertTransformC k (fun y ↦ (f y : ℂ)) x).re

theorem hilbertTransform_def (k : ℝ) (f : Torus2 → ℝ) :
    hilbertTransform k f = fun x : Torus2 ↦ (hilbertTransformC k (fun y ↦ (f y : ℂ)) x).re := by
  rfl

@[simp]
theorem hilbertTransform_apply (k : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    hilbertTransform k f x = (hilbertTransformC k (fun y ↦ (f y : ℂ)) x).re := by
  rfl

/-- Smoothness predicate for functions on `Torus2`: their lift to `ℝ × ℝ` is `C^∞`. -/
def IsSmoothTorus2 (f : Torus2 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (torusLift f)

theorem isSmoothTorus2_def (f : Torus2 → ℝ) :
    IsSmoothTorus2 f = ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := by
  rfl

theorem isSmoothTorus2_iff {f : Torus2 → ℝ} :
    IsSmoothTorus2 f ↔ ContDiff ℝ (⊤ : ℕ∞) (torusLift f) :=
  Iff.rfl

/-- Smoothness predicate for complex functions on `Torus2`: their lift to `ℝ × ℝ` is `C^∞`. -/
def IsSmoothTorus2C (f : Torus2 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (torusLift f)

theorem isSmoothTorus2C_def (f : Torus2 → ℂ) :
    IsSmoothTorus2C f = ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := by
  rfl

theorem isSmoothTorus2C_iff {f : Torus2 → ℂ} :
    IsSmoothTorus2C f ↔ ContDiff ℝ (⊤ : ℕ∞) (torusLift f) :=
  Iff.rfl

theorem IsSmoothTorus2.contDiff {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    ContDiff ℝ (⊤ : ℕ∞) (torusLift f) :=
  hf

theorem IsSmoothTorus2C.contDiff {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    ContDiff ℝ (⊤ : ℕ∞) (torusLift f) :=
  hf

theorem continuous_of_continuous_torusLift {β : Type*} [TopologicalSpace β]
    {f : Torus2 → β} (hf : Continuous (torusLift f)) : Continuous f := by
  have hq : IsOpenQuotientMap (fun p : ℝ × ℝ ↦ ((p.1 : Circle2Pi), (p.2 : Circle2Pi))) :=
    IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk
      QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.isQuotientMap.continuous_iff.mpr hf

theorem IsSmoothTorus2.continuous {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) : Continuous f :=
  continuous_of_continuous_torusLift hf.contDiff.continuous

theorem IsSmoothTorus2C.continuous {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) : Continuous f :=
  continuous_of_continuous_torusLift hf.contDiff.continuous

theorem IsSmoothTorus2.integrable {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    Integrable f haarTorus2 :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem IsSmoothTorus2C.integrable {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    Integrable f haarTorus2 :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem IsSmoothTorus2.ofReal {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2C (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf.contDiff

theorem IsSmoothTorus2C.ofReal {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2C (fun x ↦ (f x : ℂ)) :=
  hf.ofReal

theorem IsSmoothTorus2C.re {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsSmoothTorus2 (fun x ↦ (f x).re) :=
  Complex.reCLM.contDiff.comp hf.contDiff

theorem IsSmoothTorus2.add {f g : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hg : IsSmoothTorus2 g) : IsSmoothTorus2 (fun x ↦ f x + g x) :=
  ContDiff.add hf.contDiff hg.contDiff

theorem IsSmoothTorus2.sub {f g : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hg : IsSmoothTorus2 g) : IsSmoothTorus2 (fun x ↦ f x - g x) :=
  ContDiff.sub hf.contDiff hg.contDiff

theorem IsSmoothTorus2.neg {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2 (fun x ↦ -f x) :=
  ContDiff.neg hf.contDiff

theorem IsSmoothTorus2.smul (c : ℝ) {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2 (fun x ↦ c * f x) :=
  contDiff_const.mul hf.contDiff

theorem IsSmoothTorus2.mul {f g : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hg : IsSmoothTorus2 g) : IsSmoothTorus2 (fun x ↦ f x * g x) :=
  ContDiff.mul hf.contDiff hg.contDiff

theorem IsSmoothTorus2.const (c : ℝ) : IsSmoothTorus2 (fun _ : Torus2 ↦ c) :=
  contDiff_const

theorem IsSmoothTorus2C.add {f g : Torus2 → ℂ} (hf : IsSmoothTorus2C f)
    (hg : IsSmoothTorus2C g) : IsSmoothTorus2C (fun x ↦ f x + g x) :=
  ContDiff.add hf.contDiff hg.contDiff

theorem IsSmoothTorus2C.sub {f g : Torus2 → ℂ} (hf : IsSmoothTorus2C f)
    (hg : IsSmoothTorus2C g) : IsSmoothTorus2C (fun x ↦ f x - g x) :=
  ContDiff.sub hf.contDiff hg.contDiff

theorem IsSmoothTorus2C.neg {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsSmoothTorus2C (fun x ↦ -f x) :=
  ContDiff.neg hf.contDiff

theorem IsSmoothTorus2C.smul (c : ℂ) {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsSmoothTorus2C (fun x ↦ c * f x) :=
  contDiff_const.mul hf.contDiff

theorem IsSmoothTorus2C.mul {f g : Torus2 → ℂ} (hf : IsSmoothTorus2C f)
    (hg : IsSmoothTorus2C g) : IsSmoothTorus2C (fun x ↦ f x * g x) :=
  ContDiff.mul hf.contDiff hg.contDiff

theorem IsSmoothTorus2C.const (c : ℂ) : IsSmoothTorus2C (fun _ : Torus2 ↦ c) :=
  contDiff_const

private def finTwoEquivProd : (Fin 2 → ℤ) ≃ (ℤ × ℤ) where
  toFun n := (n 0, n 1)
  invFun j i := if i = 0 then j.1 else j.2
  left_inv n := by
    ext i
    fin_cases i <;> rfl
  right_inv j := by
    cases j
    rfl

private lemma finTwoEquivProd_apply (n : Fin 2 → ℤ) : finTwoEquivProd n = (n 0, n 1) := rfl

private def unitToCircle2Pi : UnitAddCircle →+ Circle2Pi :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * π))).comp
      (AddMonoidHom.mulLeft (2 * π)))
    (by
      intro x hx
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      rcases hx with ⟨n, rfl⟩
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        AddMonoidHom.coe_mulLeft, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨n, ?_⟩
      change (n : ℤ) • (2 * π) = (2 * π) * ((n : ℤ) • (1 : ℝ))
      simp only [zsmul_eq_mul, mul_one]
      ring)

private def unitTorusToTorus2 (z : UnitAddTorus (Fin 2)) : Torus2 :=
  (unitToCircle2Pi (z 0), unitToCircle2Pi (z 1))

private lemma continuous_unitToCircle2Pi : Continuous unitToCircle2Pi := by
  have hq : Topology.IsQuotientMap
      (QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
  rw [hq.continuous_iff]
  change Continuous (fun x : ℝ ↦ ((2 * π * x : ℝ) : Circle2Pi))
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

private lemma integral_circle2Pi_eq_unitCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Circle2Pi → E) :
    ∫ x : Circle2Pi, g x ∂AddCircle.haarAddCircle =
      ∫ u : UnitAddCircle, g (unitToCircle2Pi u) ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add, zero_add]
  have hmul := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * π)
    (fun α : ℝ ↦ g (α : Circle2Pi)) Real.two_pi_pos.ne'
  simp only [mul_zero, mul_one] at hmul
  rw [← hmul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rfl

private lemma integral_torus2_eq_unitTorus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Torus2 → E} (hf : Continuous f) :
    ∫ x : Torus2, f x ∂haarTorus2 =
      ∫ z : UnitAddTorus (Fin 2), f (unitTorusToTorus2 z) := by
  have hint1 : Integrable f haarTorus2 :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcont_prod : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
      f (unitToCircle2Pi p.1, unitToCircle2Pi p.2)) :=
    hf.comp ((continuous_unitToCircle2Pi.comp continuous_fst).prodMk
      (continuous_unitToCircle2Pi.comp continuous_snd))
  have hint_prod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
      f (unitToCircle2Pi p.1, unitToCircle2Pi p.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hcont_prod.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [haarTorus2_def, integral_prod _ hint1]
  simp_rw [integral_circle2Pi_eq_unitCircle]
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hmp := (MeasureTheory.measurePreserving_piFinTwo
    (fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))).symm
  rw [← hmp.integral_comp' (g := fun z : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 z))]
  change ∫ u₁ : UnitAddCircle,
      (∫ u₂ : UnitAddCircle, f (unitToCircle2Pi u₁, unitToCircle2Pi u₂)
        ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle =
    ∫ p : UnitAddCircle × UnitAddCircle, f (unitToCircle2Pi p.1, unitToCircle2Pi p.2)
      ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
  exact (MeasureTheory.integral_prod _ hint_prod).symm

private lemma torusFourier_unitTorusToTorus2 (j : ℤ × ℤ) (z : UnitAddTorus (Fin 2)) :
    torusFourier j (unitTorusToTorus2 z) =
      UnitAddTorus.mFourier (finTwoEquivProd.symm j) z := by
  obtain ⟨u₀, hu₀⟩ := QuotientAddGroup.mk_surjective (z 0)
  obtain ⟨u₁, hu₁⟩ := QuotientAddGroup.mk_surjective (z 1)
  have h0 : unitToCircle2Pi (z 0) = ((2 * π * u₀ : ℝ) : Circle2Pi) := by
    rw [← hu₀]
    rfl
  have h1 : unitToCircle2Pi (z 1) = ((2 * π * u₁ : ℝ) : Circle2Pi) := by
    rw [← hu₁]
    rfl
  rw [unitTorusToTorus2, h0, h1, torusFourier_coe_apply, UnitAddTorus.mFourier,
    ContinuousMap.coe_mk, Fin.prod_univ_two, ← hu₀, ← hu₁, fourier_coe_apply,
    fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [finTwoEquivProd, Equiv.coe_fn_symm_mk, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff]
  push_cast
  ring

private lemma torusFourierCoeff_eq_mFourierCoeff {f : Torus2 → ℂ} (hf : Continuous f)
    (j : ℤ × ℤ) :
    torusFourierCoeff f j =
      UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 z))
        (finTwoEquivProd.symm j) := by
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hcont : Continuous (fun x : Torus2 ↦ torusFourier (-j) x * f x) :=
    (continuous_torusFourier (-j)).mul hf
  rw [integral_torus2_eq_unitTorus hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hneg : -(finTwoEquivProd.symm j) = finTwoEquivProd.symm (-j) := by
    ext i
    fin_cases i <;> simp [finTwoEquivProd]
  rw [hneg, ← torusFourier_unitTorusToTorus2 (-j) z, smul_eq_mul]

private lemma toUnitTorus_mem_smoothFunctions {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    (fun z : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 z)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin 2) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have hcomp : (fun u : Fin 2 → ℝ ↦ f (unitTorusToTorus2 fun i ↦ (u i : UnitAddCircle))) =
      (torusLift f) ∘ (fun u : Fin 2 → ℝ ↦ (2 * π * u 0, 2 * π * u 1)) := by
    ext u
    rfl
  rw [hcomp]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 2 → ℝ ↦ (2 * π * u 0, 2 * π * u 1)) := by
    fun_prop
  exact hf.contDiff.comp hlin

private lemma norm_pair_eq_norm_piFinTwo (n : Fin 2 → ℤ) : ‖finTwoEquivProd n‖ = ‖n‖ := by
  simp [finTwoEquivProd, Prod.norm_mk, Pi.norm_def, Fin.univ_succ]

theorem IsSmoothTorus2C.summable_fourierCoeff_mul_pow {f : Torus2 → ℂ}
    (hf : IsSmoothTorus2C f) (N : ℕ) :
    Summable fun j : ℤ × ℤ ↦ ‖torusFourierCoeff f j‖ * (1 + ‖j‖) ^ N := by
  have hs := TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
    (toUnitTorus_mem_smoothFunctions hf) zero_le_one N
  rw [← finTwoEquivProd.summable_iff]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)) (fun n ↦ ?_) hs
  have hcoeff : torusFourierCoeff f (finTwoEquivProd n) =
      UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 z)) n := by
    simpa [finTwoEquivProd.symm_apply_apply] using
      torusFourierCoeff_eq_mFourierCoeff hf.continuous (finTwoEquivProd n)
  change ‖torusFourierCoeff f (finTwoEquivProd n)‖ * (1 + ‖finTwoEquivProd n‖) ^ N ≤
    ‖UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 z)) n‖ *
      (1 + 1 * ‖n‖) ^ N
  rw [hcoeff, norm_pair_eq_norm_piFinTwo n, one_mul]

theorem IsSmoothTorus2C.summable_fourierCoeff {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    Summable (torusFourierCoeff f) := by
  refine Summable.of_norm ?_
  simpa using hf.summable_fourierCoeff_mul_pow 0

theorem IsSmoothTorus2.summable_fourierCoeff {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    Summable (torusFourierCoeff fun x ↦ (f x : ℂ)) :=
  hf.ofReal.summable_fourierCoeff

theorem IsSmoothTorus2C.hasSum_fourier {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f)
    (x : Torus2) :
    HasSum (fun j : ℤ × ℤ ↦ torusFourierCoeff f j * torusFourier j x) (f x) := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  let z : UnitAddTorus (Fin 2) :=
    fun i : Fin 2 ↦ if i = 0 then ((α₁ / (2 * π) : ℝ) : UnitAddCircle)
      else ((α₂ / (2 * π) : ℝ) : UnitAddCircle)
  have hz : unitTorusToTorus2 z = ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) := by
    ext
    · change ((2 * π * (α₁ / (2 * π)) : ℝ) : Circle2Pi) = (α₁ : Circle2Pi)
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    · change ((2 * π * (α₂ / (2 * π)) : ℝ) : Circle2Pi) = (α₂ : Circle2Pi)
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hs := TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (toUnitTorus_mem_smoothFunctions hf)
  have hpt := (Pi.hasSum.1 hs) z
  rw [← finTwoEquivProd.hasSum_iff]
  convert hpt using 1
  · ext n
    have hcoeff : torusFourierCoeff f (finTwoEquivProd n) =
        UnitAddTorus.mFourierCoeff
          (fun w : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 w)) n := by
      simpa [finTwoEquivProd.symm_apply_apply] using
        torusFourierCoeff_eq_mFourierCoeff hf.continuous (finTwoEquivProd n)
    have hfourier : torusFourier (finTwoEquivProd n) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
        UnitAddTorus.mFourier n z := by
      rw [← hz]
      simpa [finTwoEquivProd.symm_apply_apply] using
        torusFourier_unitTorusToTorus2 (finTwoEquivProd n) z
    change torusFourierCoeff f (finTwoEquivProd n) *
        torusFourier (finTwoEquivProd n) ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      UnitAddTorus.mFourierCoeff
        (fun w : UnitAddTorus (Fin 2) ↦ f (unitTorusToTorus2 w)) n • UnitAddTorus.mFourier n z
    rw [hcoeff, hfourier, smul_eq_mul]
  · rw [hz]

theorem isSmoothTorus2C_tsum {c : ℤ × ℤ → ℂ}
    (hc : ∀ N : ℕ, Summable fun j : ℤ × ℤ ↦ ‖c j‖ * ‖j‖ ^ N) :
    IsSmoothTorus2C (fun x : Torus2 ↦ ∑' j : ℤ × ℤ, c j * torusFourier j x) := by
  have hc' : ∀ N : ℕ, Summable fun n : Fin 2 → ℤ ↦ ‖c (finTwoEquivProd n)‖ * ‖n‖ ^ N := by
    intro N
    have hnorm : ∀ n : Fin 2 → ℤ, ‖n‖ = ‖finTwoEquivProd n‖ :=
      fun n ↦ (norm_pair_eq_norm_piFinTwo n).symm
    simp_rw [hnorm]
    exact (finTwoEquivProd.summable_iff (f := fun j ↦ ‖c j‖ * ‖j‖ ^ N)).2 (hc N)
  have hsmooth := TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hc'
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions] at hsmooth
  rw [isSmoothTorus2C_def]
  let scale : (ℝ × ℝ) → (Fin 2 → ℝ) :=
    fun p i ↦ if i = 0 then p.1 / (2 * π) else p.2 / (2 * π)
  have hcomp : torusLift (fun x : Torus2 ↦ ∑' j : ℤ × ℤ, c j * torusFourier j x) =
      (fun u : Fin 2 → ℝ ↦ ∑' n : Fin 2 → ℤ, c (finTwoEquivProd n) •
        UnitAddTorus.mFourier n (fun i ↦ (u i : UnitAddCircle))) ∘ scale := by
    ext p
    simp only [torusLift_apply, Function.comp_apply, smul_eq_mul]
    rw [← finTwoEquivProd.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [torusFourier_coe_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    simp only [finTwoEquivProd_apply, scale, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
  rw [hcomp]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) scale := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 / (2 * π))
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.2 / (2 * π))
      fun_prop
  exact hsmooth.comp hlin

theorem IsSmoothTorus2.hilbertTransform {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (k : ℝ) :
    IsSmoothTorus2 (hilbertTransform k f) := by
  have hfC : IsSmoothTorus2C (fun y ↦ (f y : ℂ)) := hf.ofReal
  have hc : ∀ N : ℕ, Summable fun j : ℤ × ℤ ↦
      ‖hilbertMult k j * torusFourierCoeff (fun y ↦ (f y : ℂ)) j‖ * ‖j‖ ^ N := by
    intro N
    have hs := hfC.summable_fourierCoeff_mul_pow N
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hs
    rw [norm_mul]
    calc
      ‖hilbertMult k j‖ * ‖torusFourierCoeff (fun y ↦ (f y : ℂ)) j‖ * ‖j‖ ^ N
          ≤ 1 * ‖torusFourierCoeff (fun y ↦ (f y : ℂ)) j‖ * (1 + ‖j‖) ^ N := by
            gcongr
            · exact norm_hilbertMult_le k j
            · exact le_add_of_nonneg_left zero_le_one
      _ = ‖torusFourierCoeff (fun y ↦ (f y : ℂ)) j‖ * (1 + ‖j‖) ^ N := by ring
  exact (isSmoothTorus2C_tsum hc).re

theorem IsSmoothTorus2.partialAlpha1 {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2 (Papers.arxiv_2208_05954.partialAlpha1 f) := by
  have h1 : torusLift (Papers.arxiv_2208_05954.partialAlpha1 f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (torusLift f) p (1, 0) := by
    ext p
    exact partialAlpha1_coe f p.1 p.2 (hf.contDiff.differentiable (by simp) p)
  rw [isSmoothTorus2_def, h1]
  exact (contDiff_infty_iff_fderiv.1 hf.contDiff).2.clm_apply contDiff_const

theorem IsSmoothTorus2.partialAlpha2 {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2 (Papers.arxiv_2208_05954.partialAlpha2 f) := by
  have h2 : torusLift (Papers.arxiv_2208_05954.partialAlpha2 f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (torusLift f) p (0, 1) := by
    ext p
    exact partialAlpha2_coe f p.1 p.2 (hf.contDiff.differentiable (by simp) p)
  rw [isSmoothTorus2_def, h2]
  exact (contDiff_infty_iff_fderiv.1 hf.contDiff).2.clm_apply contDiff_const

theorem IsSmoothTorus2.dirDeriv {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (k : ℝ) :
    IsSmoothTorus2 (Papers.arxiv_2208_05954.dirDeriv k f) := by
  rw [dirDeriv_def]
  simpa only [smul_eq_mul] using hf.partialAlpha1.add (hf.partialAlpha2.smul k)

theorem torusFourierCoeff_torusFourier (j l : ℤ × ℤ) :
    torusFourierCoeff (torusFourier j) l = if l = j then 1 else 0 := by
  have hint : Integrable (fun x : Circle2Pi × Circle2Pi ↦ torusFourier (-l) x * torusFourier j x)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    have hcont : Continuous fun x : Circle2Pi × Circle2Pi ↦
        torusFourier (-l) x * torusFourier j x :=
      (continuous_torusFourier (-l)).mul (continuous_torusFourier j)
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [torusFourierCoeff_def, haarTorus2_def, integral_prod _ hint]
  have hsep : ∀ x₁ : Circle2Pi,
      (∫ x₂ : Circle2Pi, torusFourier (-l) (x₁, x₂) * torusFourier j (x₁, x₂)
        ∂AddCircle.haarAddCircle) =
      (fourier (-l.1) x₁ * fourier j.1 x₁) *
        ∫ x₂ : Circle2Pi, fourier (-l.2) x₂ * fourier j.2 x₂ ∂AddCircle.haarAddCircle := by
    intro x₁
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    simp only [torusFourier_apply, Prod.fst_neg, Prod.snd_neg]
    ring
  simp_rw [hsep, integral_mul_const]
  have h1 : (∫ x₁ : Circle2Pi, fourier (-l.1) x₁ * fourier j.1 x₁ ∂AddCircle.haarAddCircle) =
      if l.1 = j.1 then 1 else 0 := by
    have hc := congrFun (fourierCoeff_fourier (T := 2 * π) j.1) l.1
    simpa only [fourierCoeff, smul_eq_mul, ← fourier_neg, Pi.single_apply, eq_comm] using hc
  have h2 : (∫ x₂ : Circle2Pi, fourier (-l.2) x₂ * fourier j.2 x₂ ∂AddCircle.haarAddCircle) =
      if l.2 = j.2 then 1 else 0 := by
    have hc := congrFun (fourierCoeff_fourier (T := 2 * π) j.2) l.2
    simpa only [fourierCoeff, smul_eq_mul, ← fourier_neg, Pi.single_apply, eq_comm] using hc
  rw [h1, h2]
  rcases l with ⟨l₁, l₂⟩
  rcases j with ⟨j₁, j₂⟩
  by_cases h₁ : l₁ = j₁ <;> by_cases h₂ : l₂ = j₂ <;> simp [h₁, h₂]

theorem torusFourierCoeff_tsum {c : ℤ × ℤ → ℂ} (hc : Summable c) (l : ℤ × ℤ) :
    torusFourierCoeff (fun x ↦ ∑' j, c j * torusFourier j x) l = c l := by
  rw [torusFourierCoeff_def]
  have hmul : ∀ x : Torus2, torusFourier (-l) x * (∑' j, c j * torusFourier j x) =
      ∑' j, c j * (torusFourier (-l) x * torusFourier j x) := by
    intro x
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    ring
  simp_rw [hmul]
  have hint : ∀ j : ℤ × ℤ, Integrable
      (fun x : Torus2 ↦ c j * (torusFourier (-l) x * torusFourier j x)) haarTorus2 := fun j ↦
    (continuous_const.mul ((continuous_torusFourier (-l)).mul
      (continuous_torusFourier j))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm_sum : Summable fun j : ℤ × ℤ ↦
      ∫ x : Torus2, ‖c j * (torusFourier (-l) x * torusFourier j x)‖ ∂haarTorus2 := by
    refine hc.norm.congr fun j ↦ ?_
    have hnorm : ∀ x : Torus2, ‖c j * (torusFourier (-l) x * torusFourier j x)‖ = ‖c j‖ := by
      intro x
      rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
    simp_rw [hnorm, integral_const, probReal_univ, one_smul]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  simp_rw [integral_const_mul]
  have hcoeff : ∀ j : ℤ × ℤ,
      (∫ x : Torus2, torusFourier (-l) x * torusFourier j x ∂haarTorus2) =
        torusFourierCoeff (torusFourier j) l := fun _ ↦ rfl
  simp_rw [hcoeff, torusFourierCoeff_torusFourier, mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq']

theorem torusFourierCoeff_add {f g : Torus2 → ℂ} (hf : Integrable f haarTorus2)
    (hg : Integrable g haarTorus2) (j : ℤ × ℤ) :
    torusFourierCoeff (fun x ↦ f x + g x) j = torusFourierCoeff f j + torusFourierCoeff g j := by
  simp only [torusFourierCoeff_def, mul_add]
  refine integral_add ?_ ?_
  · exact hf.bdd_mul (continuous_torusFourier (-j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (norm_torusFourier (-j) x).le)
  · exact hg.bdd_mul (continuous_torusFourier (-j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (norm_torusFourier (-j) x).le)

theorem torusFourierCoeff_smul (c : ℂ) (f : Torus2 → ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff (fun x ↦ c * f x) j = c * torusFourierCoeff f j := by
  simp only [torusFourierCoeff_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

theorem torusFourierCoeff_const (c : ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff (fun _ ↦ c) j = if j = (0, 0) then c else 0 := by
  have h : (fun _ : Torus2 ↦ c) = fun x ↦ c * torusFourier (0, 0) x := by
    ext x
    simp
  rw [h, torusFourierCoeff_smul, torusFourierCoeff_torusFourier]
  by_cases hj : j = (0, 0) <;> simp [hj]

theorem torusFourierCoeff_projZeroC {f : Torus2 → ℂ} (j : ℤ × ℤ) :
    torusFourierCoeff (projZeroC f) j = projZeroMult j * torusFourierCoeff f j := by
  rw [projZeroC_def, torusFourierCoeff_const]
  by_cases hj : j = (0, 0)
  · subst hj
    simp [projZeroMult_apply, torusFourierCoeff_def, torusMeanC_def]
  · simp [projZeroMult_apply, hj]

theorem torusFourierCoeff_projNonzeroC {f : Torus2 → ℂ} (hf : Integrable f haarTorus2)
    (j : ℤ × ℤ) :
    torusFourierCoeff (projNonzeroC f) j = projNonzeroMult j * torusFourierCoeff f j := by
  have hsub : projNonzeroC f = fun x ↦ f x + (-torusMeanC f) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, torusFourierCoeff_add hf (integrable_const _), torusFourierCoeff_const]
  by_cases hj : j = (0, 0)
  · subst hj
    simp [projNonzeroMult_apply, torusFourierCoeff_def, torusMeanC_def]
  · simp [projNonzeroMult_apply, hj]

theorem torusFourierCoeff_hilbertTransformC {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f)
    (k : ℝ) (j : ℤ × ℤ) :
    torusFourierCoeff (hilbertTransformC k f) j = hilbertMult k j * torusFourierCoeff f j := by
  have hc : Summable fun l : ℤ × ℤ ↦ hilbertMult k l * torusFourierCoeff f l :=
    hf.summable_fourierCoeff.norm.of_norm_bounded fun l ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_hilbertMult_le k l)
  exact torusFourierCoeff_tsum hc j

theorem hilbertTransformC_real_eq (f : Torus2 → ℝ) (k : ℝ) (x : Torus2) :
    hilbertTransformC k (fun y ↦ (f y : ℂ)) x = (hilbertTransform k f x : ℂ) := by
  rw [hilbertTransform_apply]
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  set F : Torus2 → ℂ := fun y ↦ (f y : ℂ)
  have hconj_coeff : ∀ j : ℤ × ℤ, starRingEnd ℂ (torusFourierCoeff F j) =
      torusFourierCoeff F (-j) := by
    intro j
    rw [torusFourierCoeff_def, torusFourierCoeff_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [F]
  rw [hilbertTransformC_def, Complex.conj_tsum]
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [Equiv.neg_apply, map_mul, map_mul, hilbertMult_neg k j, Complex.conj_conj,
    hconj_coeff (-j), neg_neg, torusFourier_neg j x, Complex.conj_conj]

theorem hilbertTransform_const (k c : ℝ) :
    hilbertTransform k (fun _ : Torus2 ↦ c) = 0 := by
  ext x
  simp only [hilbertTransform_apply, hilbertTransformC_def, torusFourierCoeff_const,
    Pi.zero_apply]
  have hzero : ∀ j : ℤ × ℤ,
      hilbertMult k j * (if j = (0, 0) then (c : ℂ) else 0) * torusFourier j x = 0 := by
    intro j
    by_cases hj : j = (0, 0)
    · subst hj
      simp [hilbertMult_apply]
    · simp [hj]
  simp_rw [hzero, tsum_zero, Complex.zero_re]

theorem hilbertTransform_add {f g : Torus2 → ℝ} (hf : IsSmoothTorus2 f)
    (hg : IsSmoothTorus2 g) (k : ℝ) (x : Torus2) :
    hilbertTransform k (fun y ↦ f y + g y) x =
      hilbertTransform k f x + hilbertTransform k g x := by
  have hfC : IsSmoothTorus2C (fun y ↦ (f y : ℂ)) := hf.ofReal
  have hgC : IsSmoothTorus2C (fun y ↦ (g y : ℂ)) := hg.ofReal
  have hsf : Summable fun j ↦ hilbertMult k j * torusFourierCoeff (fun y ↦ (f y : ℂ)) j *
      torusFourier j x :=
    hfC.summable_fourierCoeff.norm.of_norm_bounded fun j ↦ by
      rw [norm_mul, norm_mul, norm_torusFourier, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_hilbertMult_le k j)
  have hsg : Summable fun j ↦ hilbertMult k j * torusFourierCoeff (fun y ↦ (g y : ℂ)) j *
      torusFourier j x :=
    hgC.summable_fourierCoeff.norm.of_norm_bounded fun j ↦ by
      rw [norm_mul, norm_mul, norm_torusFourier, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_hilbertMult_le k j)
  simp only [hilbertTransform_apply, hilbertTransformC_def, Complex.ofReal_add]
  have hterm : ∀ j : ℤ × ℤ,
      hilbertMult k j * torusFourierCoeff (fun y ↦ (f y : ℂ) + (g y : ℂ)) j *
        torusFourier j x =
      hilbertMult k j * torusFourierCoeff (fun y ↦ (f y : ℂ)) j * torusFourier j x +
      hilbertMult k j * torusFourierCoeff (fun y ↦ (g y : ℂ)) j * torusFourier j x := by
    intro j
    rw [torusFourierCoeff_add hfC.integrable hgC.integrable]
    ring
  simp_rw [hterm, hsf.tsum_add hsg, Complex.add_re]

theorem hilbertTransform_smul (c : ℝ) (f : Torus2 → ℝ) (k : ℝ) (x : Torus2) :
    hilbertTransform k (fun y ↦ c * f y) x = c * hilbertTransform k f x := by
  simp only [hilbertTransform_apply, hilbertTransformC_def, Complex.ofReal_mul]
  have hterm : ∀ j : ℤ × ℤ,
      hilbertMult k j * torusFourierCoeff (fun y ↦ (c : ℂ) * (f y : ℂ)) j * torusFourier j x =
      (c : ℂ) * (hilbertMult k j * torusFourierCoeff (fun y ↦ (f y : ℂ)) j *
        torusFourier j x) := by
    intro j
    rw [torusFourierCoeff_smul]
    ring
  simp_rw [hterm, tsum_mul_left, Complex.re_ofReal_mul]

theorem dirDeriv_const (k c : ℝ) : dirDeriv k (fun _ : Torus2 ↦ c) = 0 := by
  ext x
  simp [dirDeriv_apply, partialAlpha1_def, partialAlpha2_def]

theorem dirDeriv_add {f g : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (hg : IsSmoothTorus2 g)
    (k : ℝ) (x : Torus2) :
    dirDeriv k (fun y ↦ f y + g y) x = dirDeriv k f x + dirDeriv k g x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  have hf1 := hf.contDiff.differentiable (by simp) (α₁, α₂)
  have hg1 := hg.contDiff.differentiable (by simp) (α₁, α₂)
  have hfg1 : DifferentiableAt ℝ (torusLift fun y ↦ f y + g y) (α₁, α₂) := hf1.add hg1
  simp only [dirDeriv_apply, smul_eq_mul]
  rw [partialAlpha1_coe _ _ _ hfg1, partialAlpha1_coe _ _ _ hf1, partialAlpha1_coe _ _ _ hg1,
    partialAlpha2_coe _ _ _ hfg1, partialAlpha2_coe _ _ _ hf1, partialAlpha2_coe _ _ _ hg1]
  have hfd : fderiv ℝ (torusLift fun y ↦ f y + g y) (α₁, α₂) =
      fderiv ℝ (torusLift f) (α₁, α₂) + fderiv ℝ (torusLift g) (α₁, α₂) :=
    fderiv_add hf1 hg1
  rw [hfd]
  simp only [add_apply]
  ring

theorem dirDeriv_smul (c : ℝ) {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (k : ℝ) (x : Torus2) :
    dirDeriv k (fun y ↦ c * f y) x = c * dirDeriv k f x := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  have hf1 := hf.contDiff.differentiable (by simp) (α₁, α₂)
  have hcf1 : DifferentiableAt ℝ (torusLift fun y ↦ c * f y) (α₁, α₂) := hf1.const_mul c
  simp only [dirDeriv_apply, smul_eq_mul]
  rw [partialAlpha1_coe _ _ _ hcf1, partialAlpha1_coe _ _ _ hf1,
    partialAlpha2_coe _ _ _ hcf1, partialAlpha2_coe _ _ _ hf1]
  have hfd : fderiv ℝ (torusLift fun y ↦ c * f y) (α₁, α₂) =
      c • fderiv ℝ (torusLift f) (α₁, α₂) :=
    fderiv_const_mul hf1 c
  rw [hfd]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem torusMean_partialAlpha1_eq_zero {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    torusMean (partialAlpha1 f) = 0 := by
  have hs1 : IsSmoothTorus2 (partialAlpha1 f) := hf.partialAlpha1
  rw [torusMean_def, haarTorus2_def, integral_prod_symm _ hs1.integrable]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
  obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  simp only [Pi.zero_apply]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  have hftc : ∫ α₁ in (0 : ℝ)..2 * π, partialAlpha1 f ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      torusLift f (2 * π, α₂) - torusLift f (0, α₂) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun α₁ : ℝ ↦ torusLift f (α₁, α₂)) (fun α₁ _ ↦ ?_) ?_
    · rw [partialAlpha1_coe f α₁ α₂ (hf.contDiff.differentiable (by simp) (α₁, α₂))]
      have hline : HasDerivAt (fun u : ℝ ↦ (u, α₂)) (1, 0) α₁ :=
        (hasDerivAt_id α₁).prodMk (hasDerivAt_const α₁ α₂)
      exact (hf.contDiff.differentiable (by simp) (α₁, α₂)).hasFDerivAt.comp_hasDerivAt α₁ hline
    · exact (hs1.continuous.comp
        (QuotientAddGroup.continuous_mk.prodMk continuous_const)).intervalIntegrable 0 (2 * π)
  have hper : torusLift f (2 * π, α₂) = torusLift f (0, α₂) := by
    simp [torusLift_apply, AddCircle.coe_period]
  rw [hftc, hper, sub_self, smul_zero]

theorem torusMean_partialAlpha2_eq_zero {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    torusMean (partialAlpha2 f) = 0 := by
  have hs2 : IsSmoothTorus2 (partialAlpha2 f) := hf.partialAlpha2
  rw [torusMean_def, haarTorus2_def, integral_prod _ hs2.integrable]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  simp only [Pi.zero_apply]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  have hftc : ∫ α₂ in (0 : ℝ)..2 * π, partialAlpha2 f ((α₁ : Circle2Pi), (α₂ : Circle2Pi)) =
      torusLift f (α₁, 2 * π) - torusLift f (α₁, 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun α₂ : ℝ ↦ torusLift f (α₁, α₂)) (fun α₂ _ ↦ ?_) ?_
    · rw [partialAlpha2_coe f α₁ α₂ (hf.contDiff.differentiable (by simp) (α₁, α₂))]
      have hline : HasDerivAt (fun u : ℝ ↦ (α₁, u)) (0, 1) α₂ :=
        (hasDerivAt_const α₂ α₁).prodMk (hasDerivAt_id α₂)
      exact (hf.contDiff.differentiable (by simp) (α₁, α₂)).hasFDerivAt.comp_hasDerivAt α₂ hline
    · exact (hs2.continuous.comp
        (continuous_const.prodMk QuotientAddGroup.continuous_mk)).intervalIntegrable 0 (2 * π)
  have hper : torusLift f (α₁, 2 * π) = torusLift f (α₁, 0) := by
    simp [torusLift_apply, AddCircle.coe_period]
  rw [hftc, hper, sub_self, smul_zero]

theorem torusMean_dirDeriv_eq_zero {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (k : ℝ) :
    torusMean (dirDeriv k f) = 0 := by
  rw [dirDeriv_def]
  simp only [smul_eq_mul]
  rw [torusMean_add hf.partialAlpha1.integrable (hf.partialAlpha2.integrable.const_mul k),
    torusMean_smul, torusMean_partialAlpha1_eq_zero hf, torusMean_partialAlpha2_eq_zero hf]
  ring

end Papers.arxiv_2208_05954

end
