module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Michael Hopka, Devesh
   Upadhyay, Michiel Van Nieuwstadt, Gabor Orosz, "Virtual Rings on Highways: Traffic Control by
   Connected Automated Vehicles", arXiv:2204.11177 (v1), https://arxiv.org/abs/2204.11177, DOI:
   https://doi.org/10.1007/978-3-031-06780-8_16. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11177.TransferFunctions
public import Papers.arxiv_2204_11177.StabilityTheory
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Stability Boundaries, String Stability Polynomial, and Special Cases

This module formalizes the plant stability boundaries, string stability polynomial `P(ω)`,
zero-frequency asymptotic limits, positive-frequency string stability boundary curves, and
control/traffic special-case reductions from Molnar, Hopka, Upadhyay, Van Nieuwstadt, and Orosz,
*Virtual Rings on Highways: Traffic Control by Connected Automated Vehicles* (`arXiv:2204.11177v1`).

## Main declarations

* `atcLink_zero_root_iff`, `atcLink_imag_root_iff`, `atcLink_plant_boundary_iff`,
  `atcLink_plant_boundary_betaB_iff`: open-loop ATC link characteristic equation and plant
  stability boundaries at `s = 0` and `s = ± i Ω`.
* `gammaRe`, `gammaIm`, `atcRingDenom`, `atcRing_zero_root_iff`, `atcRing_imag_root_iff`,
  `atcRing_plant_boundary_iff`, `atcRing_plant_boundary_betaB_iff`: virtual-ring closed-loop
  characteristic equation and plant stability boundaries.
* `atcNumerAtI`, `atcDenomAtI`, `atcStringPoly`, `atcStringPoly_eq_normSq_diff`,
  `norm_atcHeadToTailTF_lt_one_iff_atcStringPoly_pos`: string stability polynomial `P(ω)` and its
  exact equivalence to `‖G(iω)‖ < 1`.
* `tendsto_hvChainTF_im_div`, `tendsto_hvChainTF_re_sub_one_div_sq`, `atcZeroFreqPoly`,
  `tendsto_atcStringPoly_zero`, `atcZeroFreqPoly_eq_zero_iff`, `atcZeroFreqPoly_eq_zero_betaB_iff`:
  `ω → 0` Taylor asymptotics and zero-frequency string stability boundaries.
* `atcStringDen1`, `atcStringDen2`, `atc_string_boundary_alpha_beta_iff`,
  `atc_string_boundary_betaB_beta_iff`: `ω > 0` string stability boundaries in `(α, β)` and
  `(β_B, β)` coordinates.
* Specializations to ACC + HVs (`β_B = 0`), ACC on a ring (`K = 0`), ACC without trailing
  traffic (`N = 0`), human-driven traffic on a straight road and a ring, and traffic control
  (`α = 0`), plus joint non-vacuity checks on non-degenerate parameters.

## Source correspondence

Formalizes Section 4.1 (`eq:string_stability_P`–`eq:string_stability_limit0`) and the Appendix
(`eq:ATC_plant_1`–`eq:ATC_plant_4`, `eq:ATC_string`, `eq:ACC_plant0`–`eq:ACC_string`,
`eq:HV_string`, and ring / TC reductions) in
`2021_IVSAMA_Molnar.tex`.

## Formalization Notes

None.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11177

/-! ### Private Complex, Trig, and Linear-System Helpers -/

private theorem exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + Complex.I * Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-Complex.I * x) = (Real.cos x : ℂ) - Complex.I * Real.sin x := by
  have h : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem ofReal_add_I_mul_ofReal_re_im (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).re = a ∧ ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp

private theorem ofReal_add_I_mul_ofReal_eq_zero_iff (a b : ℝ) :
    (a : ℂ) + Complex.I * (b : ℂ) = 0 ↔ a = 0 ∧ b = 0 := by
  rw [Complex.ext_iff]; simp

private theorem cos_orig_of_sub (u K : ℝ) :
    Real.cos u = Real.cos (u - K) * Real.cos K - Real.sin (u - K) * Real.sin K := by
  have h1 := Real.cos_sub u K
  have h2 := Real.sin_sub u K
  have h3 := Real.cos_sq_add_sin_sq K
  linear_combination -Real.cos K * h1 + Real.sin K * h2 - Real.cos u * h3

private theorem sin_orig_of_sub (u K : ℝ) :
    Real.sin u = Real.sin (u - K) * Real.cos K + Real.cos (u - K) * Real.sin K := by
  have h1 := Real.cos_sub u K
  have h2 := Real.sin_sub u K
  have h3 := Real.cos_sq_add_sin_sq K
  linear_combination -Real.sin K * h1 - Real.cos K * h2 - Real.sin u * h3

private theorem linear_system_2x2_iff
    {a11 a12 a21 a22 rhs1 rhs2 x y d x0 y0 : ℝ} (hd : d ≠ 0)
    (hDet : a11 * a22 - a12 * a21 = d)
    (hx0 : rhs1 * a22 - a12 * rhs2 = x0) (hy0 : a11 * rhs2 - rhs1 * a21 = y0) :
    (a11 * x + a12 * y = rhs1 ∧ a21 * x + a22 * y = rhs2) ↔ x = x0 / d ∧ y = y0 / d := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_⟩
    · linear_combination a22 * h1 - a12 * h2 - x * hDet + hx0
    · linear_combination -a21 * h1 + a11 * h2 - y * hDet + hy0
  · rintro ⟨hx, hy⟩
    have hx' := (eq_div_iff hd).1 hx
    have hy' := (eq_div_iff hd).1 hy
    constructor
    · have hMul : d * (a11 * x + a12 * y - rhs1) = 0 := by
        linear_combination a11 * hx' + a12 * hy' - a11 * hx0 - a12 * hy0 + rhs1 * hDet
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd)
    · have hMul : d * (a21 * x + a22 * y - rhs2) = 0 := by
        linear_combination a21 * hx' + a22 * hy' - a21 * hx0 - a22 * hy0 + rhs2 * hDet
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hd)

/-! ### ATC Plant Stability Boundaries -/

/-- Characterization of `s = 0` as a root of the ATC link characteristic equation when `κ ≠ 0`. -/
theorem atcLink_zero_root_iff (α β βB κ σ : ℝ) (hκ : κ ≠ 0) :
    atcLinkDenom α β βB κ σ 0 = 0 ↔ α = 0 := by
  simp only [atcLinkDenom_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, add_zero, zero_add]
  norm_cast; simp [mul_eq_zero, hκ]

/-- Separation of `atcLinkDenom (I * Ω) = 0` into real and imaginary parts. -/
theorem atcLink_imag_root_iff (α β βB κ σ Ω : ℝ) :
    atcLinkDenom α β βB κ σ (Complex.I * Ω) = 0 ↔
      α * κ = Ω ^ 2 * Real.cos (Ω * σ) ∧ (α + β + βB) * Ω = Ω ^ 2 * Real.sin (Ω * σ) := by
  have hExp : Complex.exp (Complex.I * Ω * σ) =
      (Real.cos (Ω * σ) : ℂ) + Complex.I * Real.sin (Ω * σ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_ofReal]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hEq : atcLinkDenom α β βB κ σ (Complex.I * Ω) =
      ((α * κ - Ω ^ 2 * Real.cos (Ω * σ) : ℝ) : ℂ) +
        Complex.I * (((α + β + βB) * Ω - Ω ^ 2 * Real.sin (Ω * σ) : ℝ) : ℂ) := by
    rw [atcLinkDenom_apply, hExp]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination ((Ω : ℂ) ^ 2 * (Real.cos (Ω * σ) + Complex.I * Real.sin (Ω * σ))) * hI2
  rw [hEq, ofReal_add_I_mul_ofReal_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- Conjugate root `s = - (I * Ω)` satisfies the same ATC link boundary condition as
`s = I * Ω`. -/
theorem atcLink_neg_imag_root_iff (α β βB κ σ Ω : ℝ) :
    atcLinkDenom α β βB κ σ (-(Complex.I * Ω)) = 0 ↔
      atcLinkDenom α β βB κ σ (Complex.I * Ω) = 0 := by
  have hStar : -(Complex.I * (Ω : ℂ)) = star (Complex.I * (Ω : ℂ)) := by simp
  rw [hStar, atcLinkDenom_conj, star_eq_zero]

/-- Explicit `(α, β)` parameterization of the `s = ± i Ω` ATC open-loop plant stability boundary
for `Ω ≠ 0` and `κ ≠ 0`. -/
theorem atcLink_plant_boundary_iff (α β βB κ σ Ω : ℝ) (hΩ : Ω ≠ 0) (hκ : κ ≠ 0) :
    atcLinkDenom α β βB κ σ (Complex.I * Ω) = 0 ↔
      α = Ω ^ 2 * Real.cos (Ω * σ) / κ ∧ β = Ω * Real.sin (Ω * σ) - α - βB := by
  rw [atcLink_imag_root_iff]
  constructor
  · rintro ⟨hRe, hIm⟩
    refine ⟨(eq_div_iff hκ).2 hRe, ?_⟩
    have h1 : α + β + βB = Ω * Real.sin (Ω * σ) :=
      mul_right_cancel₀ hΩ (by linarith [hIm])
    linarith
  · rintro ⟨hα, hβ⟩
    exact ⟨(eq_div_iff hκ).1 hα, by linear_combination Ω * hβ⟩

/-- Rearranged `β_B` form of the `s = ± i Ω` ATC open-loop plant stability boundary for `Ω ≠ 0`
and `κ ≠ 0`. -/
theorem atcLink_plant_boundary_betaB_iff (α β βB κ σ Ω : ℝ) (hΩ : Ω ≠ 0) (hκ : κ ≠ 0) :
    atcLinkDenom α β βB κ σ (Complex.I * Ω) = 0 ↔
      α = Ω ^ 2 * Real.cos (Ω * σ) / κ ∧ βB = Ω * Real.sin (Ω * σ) - α - β := by
  rw [atcLink_plant_boundary_iff α β βB κ σ Ω hΩ hκ]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Real part `Γ_R(ω) = Re(Γ(i ω))` of a chain transfer function along the imaginary axis. -/
@[expose] def gammaRe (Γ : ℂ → ℂ) (ω : ℝ) : ℝ :=
  (Γ (Complex.I * ω)).re

theorem gammaRe_def (Γ : ℂ → ℂ) : gammaRe Γ = fun ω : ℝ ↦ (Γ (Complex.I * ω)).re := rfl

@[simp]
theorem gammaRe_apply (Γ : ℂ → ℂ) (ω : ℝ) : gammaRe Γ ω = (Γ (Complex.I * ω)).re := rfl

/-- Imaginary part `Γ_I(ω) = Im(Γ(i ω))` of a chain transfer function along the imaginary
axis. -/
@[expose] def gammaIm (Γ : ℂ → ℂ) (ω : ℝ) : ℝ :=
  (Γ (Complex.I * ω)).im

theorem gammaIm_def (Γ : ℂ → ℂ) : gammaIm Γ = fun ω : ℝ ↦ (Γ (Complex.I * ω)).im := rfl

@[simp]
theorem gammaIm_apply (Γ : ℂ → ℂ) (ω : ℝ) : gammaIm Γ ω = (Γ (Complex.I * ω)).im := rfl

/-- Decomposition `Γ(i ω) = Γ_R(ω) + i Γ_I(ω)`. -/
theorem gammaRe_add_I_mul_gammaIm (Γ : ℂ → ℂ) (ω : ℝ) :
    (gammaRe Γ ω : ℂ) + Complex.I * gammaIm Γ ω = Γ (Complex.I * ω) := by
  rw [gammaRe_apply, gammaIm_apply, Complex.ext_iff]; simp

/-- Virtual-ring closed-loop characteristic polynomial
`s^2 e^{s σ} + (α + β + β_B) s + α κ - β_B s Γ(s)`. -/
@[expose] noncomputable def atcRingDenom (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ - βB * s * Γ s

theorem atcRingDenom_def (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) :
    atcRingDenom α β βB κ σ Γ = fun s : ℂ ↦
      s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ - βB * s * Γ s := rfl

@[simp]
theorem atcRingDenom_apply (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ) :
    atcRingDenom α β βB κ σ Γ s =
      s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ - βB * s * Γ s := rfl

/-- Exact fraction identity relating `1 - T_B(s) Γ(s)` to `atcRingDenom / atcLinkDenom`. -/
theorem one_sub_atcBwdLinkTF_mul_eq (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ)
    (hLink : atcLinkDenom α β βB κ σ s ≠ 0) :
    1 - atcBwdLinkTF α β βB κ σ s * Γ s =
      atcRingDenom α β βB κ σ Γ s / atcLinkDenom α β βB κ σ s := by
  rw [atcBwdLinkTF_apply, ← atcLinkDenom_apply, atcRingDenom_apply]
  rw [div_mul_eq_mul_div, one_sub_div hLink]
  congr 1; simp only [atcLinkDenom_apply]

/-- Vanishing of `1 - T_B(s) Γ(s)` is equivalent to `atcRingDenom = 0` when `atcLinkDenom ≠ 0`. -/
theorem one_sub_atcBwdLinkTF_mul_eq_zero_iff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ)
    (hLink : atcLinkDenom α β βB κ σ s ≠ 0) :
    1 - atcBwdLinkTF α β βB κ σ s * Γ s = 0 ↔ atcRingDenom α β βB κ σ Γ s = 0 := by
  rw [one_sub_atcBwdLinkTF_mul_eq α β βB κ σ Γ s hLink, div_eq_zero_iff]
  exact or_iff_left hLink

/-- Characterization of `s = 0` as a root of the ATC virtual-ring characteristic equation when
`κ ≠ 0`. -/
theorem atcRing_zero_root_iff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (hκ : κ ≠ 0) :
    atcRingDenom α β βB κ σ Γ 0 = 0 ↔ α = 0 := by
  simp only [atcRingDenom_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  norm_cast; simp [mul_eq_zero, hκ]

/-- Separation of `atcRingDenom Γ (I * Ω) = 0` into real and imaginary parts. -/
theorem atcRing_imag_root_iff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (Ω : ℝ) :
    atcRingDenom α β βB κ σ Γ (Complex.I * Ω) = 0 ↔
      α * κ + Ω * gammaIm Γ Ω * βB = Ω ^ 2 * Real.cos (Ω * σ) ∧
        (α + β + (1 - gammaRe Γ Ω) * βB) * Ω = Ω ^ 2 * Real.sin (Ω * σ) := by
  have hExp : Complex.exp (Complex.I * Ω * σ) =
      (Real.cos (Ω * σ) : ℂ) + Complex.I * Real.sin (Ω * σ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_ofReal]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hEq : atcRingDenom α β βB κ σ Γ (Complex.I * Ω) =
      ((α * κ + Ω * gammaIm Γ Ω * βB - Ω ^ 2 * Real.cos (Ω * σ) : ℝ) : ℂ) +
        Complex.I * (((α + β + (1 - gammaRe Γ Ω) * βB) * Ω -
          Ω ^ 2 * Real.sin (Ω * σ) : ℝ) : ℂ) := by
    rw [atcRingDenom_apply, hExp, ← gammaRe_add_I_mul_gammaIm Γ Ω]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one]
    linear_combination
      ((Ω : ℂ) ^ 2 * (Real.cos (Ω * σ) + Complex.I * Real.sin (Ω * σ)) -
        βB * Ω * gammaIm Γ Ω) * hI2
  rw [hEq, ofReal_add_I_mul_ofReal_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- Explicit `(α, β)` parameterization of the `s = ± i Ω` ATC virtual-ring plant stability
boundary for `Ω ≠ 0` and `κ ≠ 0`. -/
theorem atcRing_plant_boundary_iff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (Ω : ℝ)
    (hΩ : Ω ≠ 0) (hκ : κ ≠ 0) :
    atcRingDenom α β βB κ σ Γ (Complex.I * Ω) = 0 ↔
      α = (Ω ^ 2 * Real.cos (Ω * σ) - Ω * gammaIm Γ Ω * βB) / κ ∧
        β = Ω * Real.sin (Ω * σ) - α - (1 - gammaRe Γ Ω) * βB := by
  rw [atcRing_imag_root_iff]
  constructor
  · rintro ⟨hRe, hIm⟩
    refine ⟨(eq_div_iff hκ).2 (by linarith), ?_⟩
    have h1 := mul_right_cancel₀ hΩ (by linarith [hIm] :
      (α + β + (1 - gammaRe Γ Ω) * βB) * Ω = Ω * Real.sin (Ω * σ) * Ω)
    linarith
  · rintro ⟨hα, hβ⟩
    have hRe := (eq_div_iff hκ).1 hα
    exact ⟨by linarith, by linear_combination Ω * hβ⟩

/-- Equivalent `(β_B, β)` parameterization of the `s = ± i Ω` ATC virtual-ring plant stability
boundary for `Ω ≠ 0` and `gammaIm Γ Ω ≠ 0`. -/
theorem atcRing_plant_boundary_betaB_iff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (Ω : ℝ)
    (hΩ : Ω ≠ 0) (hΓI : gammaIm Γ Ω ≠ 0) :
    atcRingDenom α β βB κ σ Γ (Complex.I * Ω) = 0 ↔
      βB = (Ω ^ 2 * Real.cos (Ω * σ) - α * κ) / (Ω * gammaIm Γ Ω) ∧
        β = Ω * Real.sin (Ω * σ) - α - (1 - gammaRe Γ Ω) * βB := by
  rw [atcRing_imag_root_iff]
  have hDen : Ω * gammaIm Γ Ω ≠ 0 := mul_ne_zero hΩ hΓI
  constructor
  · rintro ⟨hRe, hIm⟩
    refine ⟨(eq_div_iff hDen).2 (by linarith), ?_⟩
    have h1 := mul_right_cancel₀ hΩ (by linarith [hIm] :
      (α + β + (1 - gammaRe Γ Ω) * βB) * Ω = Ω * Real.sin (Ω * σ) * Ω)
    linarith
  · rintro ⟨hβB, hβ⟩
    have hRe := (eq_div_iff hDen).1 hβB
    exact ⟨by linarith, by linear_combination Ω * hβ⟩

/-! ### String Stability Polynomial `P(ω)` -/

/-- Numerator `(β i ω + α κ) Γ(i ω)` of the ATC head-to-tail frequency response `G(i ω)`. -/
@[expose] noncomputable def atcNumerAtI (α β κ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) : ℂ :=
  (β * (Complex.I * ω) + α * κ) * Γ (Complex.I * ω)

theorem atcNumerAtI_def (α β κ : ℝ) (Γ : ℂ → ℂ) :
    atcNumerAtI α β κ Γ = fun ω : ℝ ↦ (β * (Complex.I * ω) + α * κ) * Γ (Complex.I * ω) := rfl

@[simp]
theorem atcNumerAtI_apply (α β κ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    atcNumerAtI α β κ Γ ω = (β * (Complex.I * ω) + α * κ) * Γ (Complex.I * ω) := rfl

/-- Denominator `-ω^2 e^{i ω σ} + (α + β + β_B) i ω + α κ - β_B i ω Γ(i ω)` of `G(i ω)`. -/
@[expose] noncomputable def atcDenomAtI (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) : ℂ :=
  -((ω : ℂ) ^ 2) * Complex.exp (Complex.I * ω * σ) + (α + β + βB : ℂ) * (Complex.I * ω) +
    α * κ - βB * (Complex.I * ω) * Γ (Complex.I * ω)

theorem atcDenomAtI_def (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) :
    atcDenomAtI α β βB κ σ Γ = fun ω : ℝ ↦
      -((ω : ℂ) ^ 2) * Complex.exp (Complex.I * ω * σ) + (α + β + βB : ℂ) * (Complex.I * ω) +
        α * κ - βB * (Complex.I * ω) * Γ (Complex.I * ω) := rfl

@[simp]
theorem atcDenomAtI_apply (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    atcDenomAtI α β βB κ σ Γ ω =
      -((ω : ℂ) ^ 2) * Complex.exp (Complex.I * ω * σ) + (α + β + βB : ℂ) * (Complex.I * ω) +
        α * κ - βB * (Complex.I * ω) * Γ (Complex.I * ω) := rfl

/-- Identification of `atcDenomAtI` with `atcRingDenom` evaluated at `s = i ω`. -/
theorem atcDenomAtI_eq_atcRingDenom (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    atcDenomAtI α β βB κ σ Γ ω = atcRingDenom α β βB κ σ Γ (Complex.I * ω) := by
  rw [atcDenomAtI_apply, atcRingDenom_apply]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((ω : ℂ) ^ 2 * Complex.exp (Complex.I * ω * σ)) * hI2

/-- Closed-form frequency response `G_ATC(i ω) = atcNumerAtI / atcDenomAtI` whenever the
link denominator `atcLinkDenom (i ω)` is nonzero. -/
theorem atcHeadToTailTF_at_I_mul (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ)
    (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ (Complex.I * ω) =
      atcNumerAtI α β κ Γ ω / atcDenomAtI α β βB κ σ Γ ω := by
  rw [atcHeadToTailTF_apply, one_sub_atcBwdLinkTF_mul_eq _ _ _ _ _ _ _ hLink]
  rw [atcFwdLinkTF_apply, ← atcLinkDenom_apply, ← atcDenomAtI_eq_atcRingDenom]
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hLink, atcNumerAtI_apply]

/-- Explicit string stability polynomial `P(ω) = (|D(i ω)|^2 - |N(i ω)|^2) / ω^2` for ATC. -/
@[expose] noncomputable def atcStringPoly (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) : ℝ :=
  ω ^ 2 - 2 * α * κ * Real.cos (ω * σ) - 2 * βB * ω * gammaIm Γ ω * Real.cos (ω * σ) +
    α ^ 2 * κ ^ 2 * ((1 - gammaRe Γ ω ^ 2 - gammaIm Γ ω ^ 2) / ω ^ 2) +
    2 * α * κ * βB * (gammaIm Γ ω / ω) + βB ^ 2 * gammaIm Γ ω ^ 2 -
    2 * (α + β + (1 - gammaRe Γ ω) * βB) * ω * Real.sin (ω * σ) +
    (α + β + (1 - gammaRe Γ ω) * βB) ^ 2 -
    β ^ 2 * (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2)

theorem atcStringPoly_def (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) :
    atcStringPoly α β βB κ σ Γ = fun ω : ℝ ↦
      ω ^ 2 - 2 * α * κ * Real.cos (ω * σ) - 2 * βB * ω * gammaIm Γ ω * Real.cos (ω * σ) +
        α ^ 2 * κ ^ 2 * ((1 - gammaRe Γ ω ^ 2 - gammaIm Γ ω ^ 2) / ω ^ 2) +
        2 * α * κ * βB * (gammaIm Γ ω / ω) + βB ^ 2 * gammaIm Γ ω ^ 2 -
        2 * (α + β + (1 - gammaRe Γ ω) * βB) * ω * Real.sin (ω * σ) +
        (α + β + (1 - gammaRe Γ ω) * βB) ^ 2 -
        β ^ 2 * (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) := rfl

@[simp]
theorem atcStringPoly_apply (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    atcStringPoly α β βB κ σ Γ ω =
      ω ^ 2 - 2 * α * κ * Real.cos (ω * σ) - 2 * βB * ω * gammaIm Γ ω * Real.cos (ω * σ) +
        α ^ 2 * κ ^ 2 * ((1 - gammaRe Γ ω ^ 2 - gammaIm Γ ω ^ 2) / ω ^ 2) +
        2 * α * κ * βB * (gammaIm Γ ω / ω) + βB ^ 2 * gammaIm Γ ω ^ 2 -
        2 * (α + β + (1 - gammaRe Γ ω) * βB) * ω * Real.sin (ω * σ) +
        (α + β + (1 - gammaRe Γ ω) * βB) ^ 2 -
        β ^ 2 * (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) := rfl

private theorem atcDenomAtI_re_im (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    (atcDenomAtI α β βB κ σ Γ ω).re =
      α * κ + βB * ω * gammaIm Γ ω - ω ^ 2 * Real.cos (ω * σ) ∧
      (atcDenomAtI α β βB κ σ Γ ω).im =
        (α + β + (1 - gammaRe Γ ω) * βB) * ω - ω ^ 2 * Real.sin (ω * σ) := by
  have hExp : Complex.exp (Complex.I * ω * σ) =
      (Real.cos (ω * σ) : ℂ) + Complex.I * Real.sin (ω * σ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_ofReal]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hEq : atcDenomAtI α β βB κ σ Γ ω =
      ((α * κ + βB * ω * gammaIm Γ ω - ω ^ 2 * Real.cos (ω * σ) : ℝ) : ℂ) +
        Complex.I * (((α + β + (1 - gammaRe Γ ω) * βB) * ω -
          ω ^ 2 * Real.sin (ω * σ) : ℝ) : ℂ) := by
    rw [atcDenomAtI_apply, hExp, ← gammaRe_add_I_mul_gammaIm Γ ω]; push_cast
    linear_combination -(βB * ω * gammaIm Γ ω) * hI2
  rw [hEq]; exact ofReal_add_I_mul_ofReal_re_im _ _

/-- Exact algebraic identity `P(ω) = (‖D(i ω)‖^2 - ‖N(i ω)‖^2) / ω^2` for `ω ≠ 0`. -/
theorem atcStringPoly_eq_normSq_diff (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) (hω : ω ≠ 0) :
    atcStringPoly α β βB κ σ Γ ω =
      (Complex.normSq (atcDenomAtI α β βB κ σ Γ ω) -
        Complex.normSq (atcNumerAtI α β κ Γ ω)) / ω ^ 2 := by
  obtain ⟨hDRe, hDIm⟩ := atcDenomAtI_re_im α β βB κ σ Γ ω
  have hDSq : Complex.normSq (atcDenomAtI α β βB κ σ Γ ω) =
      (α * κ + βB * ω * gammaIm Γ ω - ω ^ 2 * Real.cos (ω * σ)) ^ 2 +
        ((α + β + (1 - gammaRe Γ ω) * βB) * ω - ω ^ 2 * Real.sin (ω * σ)) ^ 2 := by
    rw [Complex.normSq_apply, hDRe, hDIm]; ring
  have hN1 : Complex.normSq ((β : ℂ) * (Complex.I * ω) + α * κ) =
      (α * κ) ^ 2 + (β * ω) ^ 2 := by
    have hEq : (β : ℂ) * (Complex.I * ω) + α * κ =
        ((α * κ : ℝ) : ℂ) + Complex.I * ((β * ω : ℝ) : ℂ) := by push_cast; ring
    obtain ⟨h1, h2⟩ := ofReal_add_I_mul_ofReal_re_im (α * κ) (β * ω)
    rw [hEq, Complex.normSq_apply, h1, h2]; ring
  have hN2 : Complex.normSq (Γ (Complex.I * ω)) = gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2 := by
    rw [Complex.normSq_apply, gammaRe_apply, gammaIm_apply]; ring
  have hNSq : Complex.normSq (atcNumerAtI α β κ Γ ω) =
      ((α * κ) ^ 2 + (β * ω) ^ 2) * (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) := by
    rw [atcNumerAtI_apply, Complex.normSq_mul, hN1, hN2]
  have hTrig := Real.cos_sq_add_sin_sq (ω * σ)
  rw [atcStringPoly_apply, hDSq, hNSq]
  field_simp [hω, pow_ne_zero 2 hω]
  linear_combination -(ω ^ 4 * hTrig)

/-- For `ω ≠ 0` with nonzero link and closed-loop denominators, the string stability condition
`‖G_ATC(i ω)‖ < 1` is equivalent to positivity of `atcStringPoly`. -/
theorem norm_atcHeadToTailTF_lt_one_iff_atcStringPoly_pos (α β βB κ σ : ℝ) (Γ : ℂ → ℂ)
    (ω : ℝ) (hω : ω ≠ 0) (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0)
    (hDenom : atcDenomAtI α β βB κ σ Γ ω ≠ 0) :
    ‖atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ
        (Complex.I * ω)‖ < 1 ↔
      0 < atcStringPoly α β βB κ σ Γ ω := by
  rw [atcHeadToTailTF_at_I_mul α β βB κ σ Γ ω hLink]
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hDenom)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  rw [atcStringPoly_eq_normSq_diff α β βB κ σ Γ ω hω]
  rw [lt_div_iff₀ (sq_pos_of_ne_zero hω), zero_mul, sub_pos]

/-- For `ω ≠ 0` with nonzero link and closed-loop denominators, the string stability boundary
`‖G_ATC(i ω)‖ = 1` is equivalent to `atcStringPoly = 0`. -/
theorem norm_atcHeadToTailTF_eq_one_iff_atcStringPoly_eq_zero (α β βB κ σ : ℝ) (Γ : ℂ → ℂ)
    (ω : ℝ) (hω : ω ≠ 0) (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0)
    (hDenom : atcDenomAtI α β βB κ σ Γ ω ≠ 0) :
    ‖atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ
        (Complex.I * ω)‖ = 1 ↔
      atcStringPoly α β βB κ σ Γ ω = 0 := by
  rw [atcHeadToTailTF_at_I_mul α β βB κ σ Γ ω hLink]
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hDenom)]
  have hEq : ‖atcNumerAtI α β κ Γ ω‖ = ‖atcDenomAtI α β βB κ σ Γ ω‖ ↔
      ‖atcNumerAtI α β κ Γ ω‖ ^ 2 = ‖atcDenomAtI α β βB κ σ Γ ω‖ ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h⟩
  rw [hEq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  rw [atcStringPoly_eq_normSq_diff α β βB κ σ Γ ω hω, div_eq_zero_iff]
  simp only [pow_ne_zero 2 hω, or_false]
  rw [eq_comm, sub_eq_zero]

/-! ### `ω → 0` Asymptotic Limits -/

private noncomputable def hvChainTaylorCoeff (αH βH κH : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (2 * κH - 2 * βH - (N + 1 : ℝ) * αH) / (2 * αH * κH ^ 2)

private theorem tendsto_hvLinkTF_taylor_rem (αH βH κH τ : ℝ) (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (fun ω : ℝ ↦
        (hvLinkTF αH βH κH τ (Complex.I * ω) -
          (1 + (-Complex.I / (κH : ℂ)) * (ω : ℂ) +
            (((κH - αH - βH : ℝ) / (αH * κH ^ 2) : ℝ) : ℂ) * (ω : ℂ) ^ 2)) / (ω : ℂ) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℂ, c1 = -Complex.I / (κH : ℂ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℂ, c2 = (((κH - αH - βH : ℝ) / (αH * κH ^ 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  simp only [← hc1, ← hc2]
  let denomFn : ℝ → ℂ := fun ω ↦
    (Complex.I * ω) ^ 2 * Complex.exp (Complex.I * ω * τ) +
      (αH + βH) * (Complex.I * ω) + αH * κH
  let remNum : ℝ → ℂ := fun ω ↦
    (Complex.exp (Complex.I * ω * τ) - 1) * (1 + c1 * ω + c2 * (ω : ℂ) ^ 2) -
      (Complex.I * (αH + βH) * c2 - c1) * ω + c2 * (ω : ℂ) ^ 2
  have hDenNe0 : denomFn 0 ≠ 0 := by
    have h0 : denomFn 0 = (αH * κH : ℂ) := by simp [denomFn]
    rw [h0]; norm_cast; exact mul_ne_zero hαH hκH
  have hDenCont : Continuous denomFn := by unfold denomFn; fun_prop
  have hRemCont : Continuous remNum := by unfold remNum; fun_prop
  have hTendstoRatio :
      Filter.Tendsto (fun ω : ℝ ↦ remNum ω / denomFn ω) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h1 := (hRemCont.tendsto 0).div (hDenCont.tendsto 0) hDenNe0
    have hRem0 : remNum 0 = 0 := by simp [remNum]
    rw [hRem0, zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hTendstoRatio.congr' ?_
  have hEvDen : ∀ᶠ ω in nhdsWithin (0 : ℝ) {0}ᶜ, denomFn ω ≠ 0 :=
    (hDenCont.continuousAt.eventually_ne hDenNe0).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hEvDen] with ω (hω : ω ≠ 0) hDen
  have hωC2 : (ω : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hαHC : (αH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαH
  have hκHC : (κH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκH
  have hC1 : c1 * (αH * κH : ℂ) + Complex.I * αH = 0 := by
    rw [hc1]; field_simp [hκHC]; ring
  have hC2 : c2 * (αH * κH : ℂ) + Complex.I * (αH + βH) * c1 - 1 = 0 := by
    rw [hc1, hc2]; push_cast; field_simp [hαHC, hκHC]
    linear_combination (-(αH + βH : ℂ)) * hI2
  have hNumEq :
      (βH * (Complex.I * ω) + αH * κH) -
          denomFn ω * (1 + c1 * ω + c2 * (ω : ℂ) ^ 2) = (ω : ℂ) ^ 2 * remNum ω := by
    dsimp only [denomFn, remNum]
    linear_combination
      -((ω : ℂ) ^ 2 * Complex.exp (Complex.I * ω * τ) *
        (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) * hI2 - (ω : ℂ) * hC1 - (ω : ℂ) ^ 2 * hC2
  rw [hvLinkTF_apply]
  change remNum ω / denomFn ω =
    ((βH * (Complex.I * ω) + αH * κH) / denomFn ω -
      (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) / (ω : ℂ) ^ 2
  have hSub :
      (βH * (Complex.I * ω) + αH * κH) / denomFn ω -
        (1 + c1 * ω + c2 * (ω : ℂ) ^ 2) =
      ((βH * (Complex.I * ω) + αH * κH) -
        denomFn ω * (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) / denomFn ω := by
    rw [div_sub' hDen]
  rw [hSub, hNumEq, div_div, mul_comm (denomFn ω) ((ω : ℂ) ^ 2), mul_div_mul_left _ _ hωC2]

private theorem tendsto_hvChainTF_taylor_rem (αH βH κH τ : ℝ) (N : ℕ)
    (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (fun ω : ℝ ↦
        (hvChainTF (hvLinkTF αH βH κH τ) N (Complex.I * ω) -
          (1 + (N : ℂ) * (-Complex.I / (κH : ℂ)) * (ω : ℂ) +
            (hvChainTaylorCoeff αH βH κH N : ℂ) * (ω : ℂ) ^ 2)) / (ω : ℂ) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℂ, c1 = -Complex.I / (κH : ℂ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℂ, c2 = (((κH - αH - βH : ℝ) / (αH * κH ^ 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hfRem : Filter.Tendsto
      (fun ω : ℝ ↦
        (hvLinkTF αH βH κH τ (Complex.I * ω) -
          (1 + c1 * (ω : ℂ) + c2 * (ω : ℂ) ^ 2)) / (ω : ℂ) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa only [← hc1, ← hc2] using tendsto_hvLinkTF_taylor_rem αH βH κH τ hαH hκH
  simp only [← hc1]
  have hωTend : Filter.Tendsto (fun ω : ℝ ↦ (ω : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hf1 : Filter.Tendsto (fun ω : ℝ ↦ hvLinkTF αH βH κH τ (Complex.I * ω))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h0 := (hfRem.mul (hωTend.pow 2)).add
      (((tendsto_const_nhds (x := (1 : ℂ))).add
          ((tendsto_const_nhds (x := c1)).mul hωTend)).add
        ((tendsto_const_nhds (x := c2)).mul (hωTend.pow 2)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω)), sub_add_cancel]
  induction N with
  | zero =>
    have hZero : (fun ω : ℝ ↦
        (hvChainTF (hvLinkTF αH βH κH τ) 0 (Complex.I * ω) -
          (1 + ((0 : ℕ) : ℂ) * c1 * (ω : ℂ) +
            (hvChainTaylorCoeff αH βH κH 0 : ℂ) * (ω : ℂ) ^ 2)) / (ω : ℂ) ^ 2) =
        fun _ ↦ 0 := by ext ω; simp [hvChainTaylorCoeff]
    rw [hZero]; exact tendsto_const_nhds
  | succ n ih =>
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hαHC : (αH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαH
    have hκHC : (κH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκH
    have hRec : (hvChainTaylorCoeff αH βH κH (n + 1) : ℂ) -
        (hvChainTaylorCoeff αH βH κH n : ℂ) - c2 - (n : ℂ) * c1 ^ 2 = 0 := by
      rw [hc1, hc2]; dsimp [hvChainTaylorCoeff]; push_cast; field_simp [hαHC, hκHC]
      linear_combination (-2 * (n : ℂ) * αH) * hI2
    let pn : ℝ → ℂ := fun ω ↦
      1 + (n : ℂ) * c1 * (ω : ℂ) + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2
    have hpn : Filter.Tendsto pn (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ))).add
          ((tendsto_const_nhds (x := (n : ℂ) * c1)).mul hωTend)).add
        ((tendsto_const_nhds (x := (hvChainTaylorCoeff αH βH κH n : ℂ))).mul (hωTend.pow 2))
      simpa [pn] using h
    have hMain := (((ih.mul hf1).add (hpn.mul hfRem)).add
      ((tendsto_const_nhds
        (x := (n : ℂ) * c1 * c2 + (hvChainTaylorCoeff αH βH κH n : ℂ) * c1)).mul
        hωTend)).add
      ((tendsto_const_nhds (x := (hvChainTaylorCoeff αH βH κH n : ℂ) * c2)).mul
        (hωTend.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero] at hMain
    refine hMain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
    have hωC2 : (ω : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω)
    have hStep :
        hvChainTF (hvLinkTF αH βH κH τ) (n + 1) (Complex.I * ω) =
          hvChainTF (hvLinkTF αH βH κH τ) n (Complex.I * ω) *
            hvLinkTF αH βH κH τ (Complex.I * ω) := by
      simp only [hvChainTF_apply, pow_succ]
    rw [hStep]
    dsimp only [pn]
    have hAlg :
        (hvChainTF (hvLinkTF αH βH κH τ) n (Complex.I * ω) -
            (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2)) *
          hvLinkTF αH βH κH τ (Complex.I * ω) +
        (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2) *
          (hvLinkTF αH βH κH τ (Complex.I * ω) - (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) +
        ((n : ℂ) * c1 * c2 + (hvChainTaylorCoeff αH βH κH n : ℂ) * c1) * (ω : ℂ) ^ 3 +
        ((hvChainTaylorCoeff αH βH κH n : ℂ) * c2) * (ω : ℂ) ^ 4 =
        hvChainTF (hvLinkTF αH βH κH τ) n (Complex.I * ω) *
            hvLinkTF αH βH κH τ (Complex.I * ω) -
          (1 + ((n + 1 : ℕ) : ℂ) * c1 * ω +
            (hvChainTaylorCoeff αH βH κH (n + 1) : ℂ) * (ω : ℂ) ^ 2) := by
      push_cast
      linear_combination (ω : ℂ) ^ 2 * hRec
    rw [eq_div_iff hωC2, ← hAlg]
    have h1 :
        (hvChainTF (hvLinkTF αH βH κH τ) n (Complex.I * ω) -
            (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2)) /
          (ω : ℂ) ^ 2 * hvLinkTF αH βH κH τ (Complex.I * ω) * (ω : ℂ) ^ 2 =
        (hvChainTF (hvLinkTF αH βH κH τ) n (Complex.I * ω) -
            (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2)) *
          hvLinkTF αH βH κH τ (Complex.I * ω) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hωC2]
    have h2 :
        (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2) *
          ((hvLinkTF αH βH κH τ (Complex.I * ω) - (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) /
            (ω : ℂ) ^ 2) * (ω : ℂ) ^ 2 =
        (1 + (n : ℂ) * c1 * ω + (hvChainTaylorCoeff αH βH κH n : ℂ) * (ω : ℂ) ^ 2) *
          (hvLinkTF αH βH κH τ (Complex.I * ω) - (1 + c1 * ω + c2 * (ω : ℂ) ^ 2)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hωC2]
    rw [add_mul, add_mul, add_mul, h1, h2]
    ring

/-- Zero-frequency limit `lim_{ω → 0} Γ_I(ω) / ω = -N / κ_H` for a homogeneous chain of `N`
human-driven vehicles. -/
theorem tendsto_hvChainTF_im_div (αH βH κH τ : ℝ) (N : ℕ) (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (fun ω : ℝ ↦ gammaIm (hvChainTF (hvLinkTF αH βH κH τ) N) ω / ω)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(N : ℝ) / κH)) := by
  let c1 : ℂ := -Complex.I / (κH : ℂ)
  have hRem := tendsto_hvChainTF_taylor_rem αH βH κH τ N hαH hκH
  have hωTend : Filter.Tendsto (fun ω : ℝ ↦ (ω : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC : Filter.Tendsto
      (fun ω : ℝ ↦ (hvChainTF (hvLinkTF αH βH κH τ) N (Complex.I * ω) - 1) / (ω : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((N : ℂ) * c1)) := by
    have hExpr :=
      ((hRem.mul hωTend).add (tendsto_const_nhds (x := (N : ℂ) * c1))).add
        ((tendsto_const_nhds (x := (hvChainTaylorCoeff αH βH κH N : ℂ))).mul hωTend)
    simp only [mul_zero, zero_add, add_zero] at hExpr
    refine hExpr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
    field_simp [Complex.ofReal_ne_zero.mpr hω]; ring
  have hIm := Complex.continuous_im.continuousAt.tendsto.comp hC
  have hLimVal : ((N : ℂ) * c1).im = -(N : ℝ) / κH := by
    have hEq : (N : ℂ) * c1 = ((0 : ℝ) : ℂ) + Complex.I * ((-(N : ℝ) / κH : ℝ) : ℂ) := by
      dsimp [c1]; push_cast; ring
    rw [hEq]; exact (ofReal_add_I_mul_ofReal_re_im 0 (-(N : ℝ) / κH)).2
  rw [hLimVal] at hIm
  refine hIm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (_ : ω ≠ 0)
  dsimp only [Function.comp_apply]
  rw [gammaIm_apply, Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, sub_zero]

/-- Zero-frequency limit
`lim_{ω → 0} (Γ_R(ω) - 1) / ω^2 = N (2 κ_H - 2 β_H - (N + 1) α_H) / (2 α_H κ_H^2)`
for a homogeneous chain of `N` human-driven vehicles. -/
theorem tendsto_hvChainTF_re_sub_one_div_sq (αH βH κH τ : ℝ) (N : ℕ)
    (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (fun ω : ℝ ↦ (gammaRe (hvChainTF (hvLinkTF αH βH κH τ) N) ω - 1) / ω ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((N : ℝ) * (2 * κH - 2 * βH - (N + 1 : ℝ) * αH) / (2 * αH * κH ^ 2))) := by
  let c1 : ℂ := -Complex.I / (κH : ℂ)
  have hRem := tendsto_hvChainTF_taylor_rem αH βH κH τ N hαH hκH
  have hC : Filter.Tendsto
      (fun ω : ℝ ↦
        (hvChainTF (hvLinkTF αH βH κH τ) N (Complex.I * ω) -
          (1 + (N : ℂ) * c1 * (ω : ℂ))) / (ω : ℂ) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (hvChainTaylorCoeff αH βH κH N : ℂ)) := by
    have hExpr := hRem.add (tendsto_const_nhds (x := (hvChainTaylorCoeff αH βH κH N : ℂ)))
    rw [zero_add] at hExpr
    refine hExpr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
    have hωC2 : (ω : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω)
    rw [div_add']
    · congr 1
      dsimp [c1]
      ring
    · exact hωC2
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hC
  rw [Complex.ofReal_re] at hRe
  refine hRe.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (_ : ω ≠ 0)
  have hC1Re : ((N : ℂ) * c1 * (ω : ℂ)).re = 0 := by
    have hEq : (N : ℂ) * c1 * (ω : ℂ) =
        ((0 : ℝ) : ℂ) + Complex.I * ((-(N : ℝ) * ω / κH : ℝ) : ℂ) := by
      dsimp [c1]; push_cast; ring
    rw [hEq]; exact (ofReal_add_I_mul_ofReal_re_im 0 (-(N : ℝ) * ω / κH)).1
  have hSqCast : ((ω : ℂ) ^ 2) = ((ω ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  dsimp only [Function.comp_apply]
  rw [hSqCast, Complex.div_ofReal_re, Complex.sub_re, Complex.add_re, Complex.one_re,
    hC1Re, add_zero, gammaRe_apply]

/-- Zero-frequency limit `P(0)` of the ATC string stability polynomial. -/
noncomputable def atcZeroFreqPoly (α β βB κ αH βH κH : ℝ) (N : ℕ) : ℝ :=
  α * (α + 2 * β - 2 * κ +
    (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH) -
    2 * (N : ℝ) * (κ / κH) * βB)

theorem atcZeroFreqPoly_def (α β βB κ αH βH κH : ℝ) (N : ℕ) :
    atcZeroFreqPoly α β βB κ αH βH κH N =
      α * (α + 2 * β - 2 * κ +
        (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH) -
        2 * (N : ℝ) * (κ / κH) * βB) := by rfl

@[simp]
theorem atcZeroFreqPoly_apply (α β βB κ αH βH κH : ℝ) (N : ℕ) :
    atcZeroFreqPoly α β βB κ αH βH κH N =
      α * (α + 2 * β - 2 * κ +
        (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH) -
        2 * (N : ℝ) * (κ / κH) * βB) := by rfl

/-- Limit of `atcStringPoly α β βB κ σ (hvChainTF (hvLinkTF αH βH κH τ) N)` as `ω → 0`
equals `atcZeroFreqPoly`. -/
theorem tendsto_atcStringPoly_zero (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ)
    (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (atcStringPoly α β βB κ σ (hvChainTF (hvLinkTF αH βH κH τ) N))
      (nhdsWithin 0 {0}ᶜ) (nhds (atcZeroFreqPoly α β βB κ αH βH κH N)) := by
  let Γ := hvChainTF (hvLinkTF αH βH κH τ) N
  let L1 : ℝ := -(N : ℝ) / κH
  let L2 : ℝ := (N : ℝ) * (2 * κH - 2 * βH - (N + 1 : ℝ) * αH) / (2 * αH * κH ^ 2)
  have hImDiv := tendsto_hvChainTF_im_div αH βH κH τ N hαH hκH
  have hReDiv := tendsto_hvChainTF_re_sub_one_div_sq αH βH κH τ N hαH hκH
  have hω : Filter.Tendsto (fun ω : ℝ ↦ ω) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hIm0 : Filter.Tendsto (fun ω : ℝ ↦ gammaIm Γ ω) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h := hImDiv.mul hω
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hωNe : ω ≠ 0)
    rw [div_mul_cancel₀ _ hωNe]
  have hRe1 : Filter.Tendsto (fun ω : ℝ ↦ gammaRe Γ ω) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (hReDiv.mul (hω.pow 2)).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_pow two_ne_zero, mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hωNe : ω ≠ 0)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hωNe), sub_add_cancel]
  have hNormDiff : Filter.Tendsto
      (fun ω : ℝ ↦ (1 - gammaRe Γ ω ^ 2 - gammaIm Γ ω ^ 2) / ω ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-L2 * (1 + 1) - L1 ^ 2)) := by
    have h := (hReDiv.neg.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hRe1)).sub
      (hImDiv.pow 2)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hωNe : ω ≠ 0)
    field_simp [pow_ne_zero 2 hωNe]; ring
  have hCos : Filter.Tendsto (fun ω : ℝ ↦ Real.cos (ω * σ)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.continuous_cos.comp
      (continuous_id.mul (continuous_const : Continuous fun _ : ℝ ↦ σ))).tendsto 0
    change Filter.Tendsto (fun ω : ℝ ↦ Real.cos (ω * σ)) (nhds 0) (nhds (Real.cos (0 * σ))) at h
    rw [zero_mul, Real.cos_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hSin : Filter.Tendsto (fun ω : ℝ ↦ Real.sin (ω * σ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h := (Real.continuous_sin.comp
      (continuous_id.mul (continuous_const : Continuous fun _ : ℝ ↦ σ))).tendsto 0
    change Filter.Tendsto (fun ω : ℝ ↦ Real.sin (ω * σ)) (nhds 0) (nhds (Real.sin (0 * σ))) at h
    rw [zero_mul, Real.sin_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hA : Filter.Tendsto (fun ω : ℝ ↦ α + β + (1 - gammaRe Γ ω) * βB)
      (nhdsWithin 0 {0}ᶜ) (nhds (α + β)) := by
    have h := (tendsto_const_nhds (x := α + β)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hRe1).mul (tendsto_const_nhds (x := βB)))
    simpa using h
  have ht1 := hω.pow 2
  have ht2 := (tendsto_const_nhds (x := 2 * α * κ)).mul hCos
  have ht3 := (((tendsto_const_nhds (x := 2 * βB)).mul hω).mul hIm0).mul hCos
  have ht4 := (tendsto_const_nhds (x := α ^ 2 * κ ^ 2)).mul hNormDiff
  have ht5 := (tendsto_const_nhds (x := 2 * α * κ * βB)).mul hImDiv
  have ht6 := (tendsto_const_nhds (x := βB ^ 2)).mul (hIm0.pow 2)
  have ht7 := ((tendsto_const_nhds (x := (2 : ℝ)).mul hA).mul hω).mul hSin
  have ht8 := hA.pow 2
  have ht9 := (tendsto_const_nhds (x := β ^ 2)).mul ((hRe1.pow 2).add (hIm0.pow 2))
  have hAll :=
    (((((((ht1.sub ht2).sub ht3).add ht4).add ht5).add ht6).sub ht7).add ht8).sub ht9
  have hEqLim :
      0 ^ 2 - 2 * α * κ * 1 - 2 * βB * 0 * 0 * 1 +
          α ^ 2 * κ ^ 2 * (-L2 * (1 + 1) - L1 ^ 2) + 2 * α * κ * βB * L1 + βB ^ 2 * 0 ^ 2 -
          2 * (α + β) * 0 * 0 + (α + β) ^ 2 - β ^ 2 * (1 ^ 2 + 0 ^ 2) =
        atcZeroFreqPoly α β βB κ αH βH κH N := by
    dsimp [L1, L2]; rw [atcZeroFreqPoly_apply]; field_simp [hαH, hκH]; ring
  rw [hEqLim] at hAll
  refine hAll.congr' ?_
  filter_upwards with ω
  rw [atcStringPoly_apply]

/-- Zero-frequency string stability boundaries `P(0) = 0` solved for `α`. -/
theorem atcZeroFreqPoly_eq_zero_iff (α β βB κ αH βH κH : ℝ) (N : ℕ)
    (hDen : 1 + (N : ℝ) * κ ^ 2 / (αH * κH ^ 2) * (αH + 2 * βH - 2 * κH) ≠ 0) :
    atcZeroFreqPoly α β βB κ αH βH κH N = 0 ↔
      α = 0 ∨
        α = 2 * (κ - β + (N : ℝ) * (κ / κH) * βB) /
          (1 + (N : ℝ) * κ ^ 2 / (αH * κH ^ 2) * (αH + 2 * βH - 2 * κH)) := by
  rw [atcZeroFreqPoly_apply, mul_eq_zero]
  refine or_congr_right ?_
  have hFac :
      α + 2 * β - 2 * κ + (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH) -
          2 * (N : ℝ) * (κ / κH) * βB =
        α * (1 + (N : ℝ) * κ ^ 2 / (αH * κH ^ 2) * (αH + 2 * βH - 2 * κH)) -
          2 * (κ - β + (N : ℝ) * (κ / κH) * βB) := by ring
  rw [hFac, sub_eq_zero, eq_div_iff hDen]

/-- Equivalent `β_B` parameterization of the `P(0) = 0` boundary for `α ≠ 0`, `N ≠ 0`, `κ ≠ 0`,
and `κ_H ≠ 0`. -/
theorem atcZeroFreqPoly_eq_zero_betaB_iff (α β βB κ αH βH κH : ℝ) (N : ℕ)
    (hα : α ≠ 0) (hN : N ≠ 0) (hκ : κ ≠ 0) (hκH : κH ≠ 0) :
    atcZeroFreqPoly α β βB κ αH βH κH N = 0 ↔
      βB = κH / (2 * (N : ℝ) * κ) *
        (α + 2 * β - 2 * κ +
          (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH)) := by
  rw [atcZeroFreqPoly_apply, mul_eq_zero, or_iff_right hα]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hCoef : 2 * (N : ℝ) * (κ / κH) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hNR) (div_ne_zero hκ hκH)
  constructor
  · intro h
    have h2 : βB = (α + 2 * β - 2 * κ +
          (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH)) /
        (2 * (N : ℝ) * (κ / κH)) := (eq_div_iff hCoef).2 (by linarith)
    rw [h2]; field_simp [hNR, hκ, hκH]
  · intro h
    have h1 : 2 * (N : ℝ) * (κ / κH) * βB =
        α + 2 * β - 2 * κ +
          (N : ℝ) * (α * κ ^ 2 / (αH * κH ^ 2)) * (αH + 2 * βH - 2 * κH) := by
      rw [h]; field_simp [hNR, hκ, hκH]
    linarith

/-! ### `ω > 0` String Stability Boundary Formulas -/

/-- First denominator `ω (Γ_R sin K + Γ_I cos K) - κ (1 + Γ_R^2 + Γ_I^2 - 2 Γ_R cos K +
2 Γ_I sin K)` appearing in the `(α, β)` string stability boundary equations. -/
noncomputable def atcStringDen1 (κ ω K ΓR ΓI : ℝ) : ℝ :=
  ω * (ΓR * Real.sin K + ΓI * Real.cos K) -
    κ * (1 + ΓR ^ 2 + ΓI ^ 2 - 2 * ΓR * Real.cos K + 2 * ΓI * Real.sin K)

theorem atcStringDen1_def (κ ω K ΓR ΓI : ℝ) :
    atcStringDen1 κ ω K ΓR ΓI =
      ω * (ΓR * Real.sin K + ΓI * Real.cos K) -
        κ * (1 + ΓR ^ 2 + ΓI ^ 2 - 2 * ΓR * Real.cos K + 2 * ΓI * Real.sin K) := by rfl

@[simp]
theorem atcStringDen1_apply (κ ω K ΓR ΓI : ℝ) :
    atcStringDen1 κ ω K ΓR ΓI =
      ω * (ΓR * Real.sin K + ΓI * Real.cos K) -
        κ * (1 + ΓR ^ 2 + ΓI ^ 2 - 2 * ΓR * Real.cos K + 2 * ΓI * Real.sin K) := by rfl

/-- Second denominator `ω (Γ_I (1 - cos K) - Γ_R sin K + (Γ_R^2 + Γ_I^2) sin K)` appearing in
the `(β_B, β)` string stability boundary equations. -/
noncomputable def atcStringDen2 (ω K ΓR ΓI : ℝ) : ℝ :=
  ω * (ΓI * (1 - Real.cos K) - ΓR * Real.sin K + (ΓR ^ 2 + ΓI ^ 2) * Real.sin K)

theorem atcStringDen2_def (ω K ΓR ΓI : ℝ) :
    atcStringDen2 ω K ΓR ΓI =
      ω * (ΓI * (1 - Real.cos K) - ΓR * Real.sin K + (ΓR ^ 2 + ΓI ^ 2) * Real.sin K) := by rfl

@[simp]
theorem atcStringDen2_apply (ω K ΓR ΓI : ℝ) :
    atcStringDen2 ω K ΓR ΓI =
      ω * (ΓI * (1 - Real.cos K) - ΓR * Real.sin K + (ΓR ^ 2 + ΓI ^ 2) * Real.sin K) := by rfl

private theorem atc_string_boundary_linear_iff
    (α β βB κ σ ω K : ℝ) (Γ : ℂ → ℂ)
    (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0)
    (hRing : 1 - atcBwdLinkTF α β βB κ σ (Complex.I * ω) * Γ (Complex.I * ω) ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ
        (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      ((κ * (gammaRe Γ ω - Real.cos K) - ω * Real.sin K) * α +
          (-ω * (gammaIm Γ ω + Real.sin K)) * β =
            ω * (gammaIm Γ ω * Real.cos K + (1 - gammaRe Γ ω) * Real.sin K) * βB -
              ω ^ 2 * Real.cos (ω * σ - K) ∧
        (κ * (gammaIm Γ ω + Real.sin K) - ω * Real.cos K) * α +
          (ω * (gammaRe Γ ω - Real.cos K)) * β =
            ω * (-gammaIm Γ ω * Real.sin K + (1 - gammaRe Γ ω) * Real.cos K) * βB -
              ω ^ 2 * Real.sin (ω * σ - K)) := by
  have hDenom : atcDenomAtI α β βB κ σ Γ ω ≠ 0 := by
    rw [atcDenomAtI_eq_atcRingDenom, ne_eq,
      ← one_sub_atcBwdLinkTF_mul_eq_zero_iff _ _ _ _ _ _ _ hLink]
    exact hRing
  rw [atcHeadToTailTF_at_I_mul α β βB κ σ Γ ω hLink, div_eq_iff hDenom, ← sub_eq_zero]
  have hExpSub : Complex.exp (-Complex.I * K) * Complex.exp (Complex.I * ω * σ) =
      (Real.cos (ω * σ - K) : ℂ) + Complex.I * Real.sin (ω * σ - K) := by
    rw [← Complex.exp_add]
    have hArg : -Complex.I * (K : ℂ) + Complex.I * ω * σ = Complex.I * ((ω * σ - K : ℝ) : ℂ) := by
      push_cast; ring
    rw [hArg, exp_I_mul_ofReal]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hDiff :
      atcNumerAtI α β κ Γ ω - Complex.exp (-Complex.I * K) * atcDenomAtI α β βB κ σ Γ ω =
        ((α * (κ * (gammaRe Γ ω - Real.cos K) - ω * Real.sin K) +
            β * (-ω * (gammaIm Γ ω + Real.sin K)) +
            βB * (-ω * (gammaIm Γ ω * Real.cos K + (1 - gammaRe Γ ω) * Real.sin K)) +
            ω ^ 2 * Real.cos (ω * σ - K) : ℝ) : ℂ) +
          Complex.I *
            ((α * (κ * (gammaIm Γ ω + Real.sin K) - ω * Real.cos K) +
              β * (ω * (gammaRe Γ ω - Real.cos K)) +
              βB * (-ω * (-gammaIm Γ ω * Real.sin K + (1 - gammaRe Γ ω) * Real.cos K)) +
              ω ^ 2 * Real.sin (ω * σ - K) : ℝ) : ℂ) := by
    rw [atcNumerAtI_apply, atcDenomAtI_apply, mul_add, mul_sub, mul_add, mul_add]
    have hTerm0 :
        Complex.exp (-Complex.I * K) * (-((ω : ℂ) ^ 2) * Complex.exp (Complex.I * ω * σ)) =
          -((ω : ℂ) ^ 2) * ((Real.cos (ω * σ - K) : ℂ) + Complex.I * Real.sin (ω * σ - K)) := by
      rw [← hExpSub]; ring
    rw [hTerm0, exp_neg_I_mul_ofReal K, ← gammaRe_add_I_mul_gammaIm Γ ω]
    push_cast
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination
      ((β : ℂ) * ω * (gammaIm Γ ω + Real.sin K) +
        βB * ω * (-gammaRe Γ ω * Real.sin K + gammaIm Γ ω * Real.cos K + Real.sin K) +
        (ω : ℂ) * α * Real.sin K - Complex.I * ω * gammaIm Γ ω * Real.sin K * βB) * hI2
  rw [hDiff, ofReal_add_I_mul_ofReal_eq_zero_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact `(α, β)` formulas for the `ω > 0` ATC string stability boundary
`G_ATC(i ω) = e^{-i K}`. -/
theorem atc_string_boundary_alpha_beta_iff
    (α β βB κ σ ω K : ℝ) (Γ : ℂ → ℂ) (hω : 0 < ω)
    (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0)
    (hRing : 1 - atcBwdLinkTF α β βB κ σ (Complex.I * ω) * Γ (Complex.I * ω) ≠ 0)
    (hDen1 : atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ
        (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      α = (ω ^ 2 * (gammaIm Γ ω * Real.sin (ω * σ - K) +
              gammaRe Γ ω * Real.cos (ω * σ - K) - Real.cos (ω * σ)) +
            βB * ω * ((gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) * Real.sin K -
              gammaRe Γ ω * Real.sin K + gammaIm Γ ω * (1 - Real.cos K))) /
          atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) ∧
        β = (ω ^ 2 * Real.cos (ω * σ) -
              κ * ω * (gammaIm Γ ω * Real.cos (ω * σ - K) -
                gammaRe Γ ω * Real.sin (ω * σ - K) + Real.sin (ω * σ)) +
              βB * (-ω * gammaIm Γ ω +
                κ * (1 + (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) * Real.cos K -
                  gammaRe Γ ω * (1 + Real.cos K) + gammaIm Γ ω * Real.sin K))) /
            atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) := by
  rw [atc_string_boundary_linear_iff α β βB κ σ ω K Γ hLink hRing]
  set ΓR := gammaRe Γ ω
  set ΓI := gammaIm Γ ω
  set den1 := atcStringDen1 κ ω K ΓR ΓI
  have hωNe : ω ≠ 0 := hω.ne'
  have hd : -ω * den1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hωNe) hDen1
  have hTrigK := Real.cos_sq_add_sin_sq K
  have hCosOrig := cos_orig_of_sub (ω * σ) K
  have hSinOrig := sin_orig_of_sub (ω * σ) K
  have hDet :
      (κ * (ΓR - Real.cos K) - ω * Real.sin K) * (ω * (ΓR - Real.cos K)) -
          (-ω * (ΓI + Real.sin K)) * (κ * (ΓI + Real.sin K) - ω * Real.cos K) = -ω * den1 := by
    dsimp only [den1]; rw [atcStringDen1_apply κ ω K ΓR ΓI]; linear_combination ω * κ * hTrigK
  have hx0 :
      (ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K) * βB - ω ^ 2 * Real.cos (ω * σ - K)) *
            (ω * (ΓR - Real.cos K)) -
          (-ω * (ΓI + Real.sin K)) *
            (ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K) * βB -
              ω ^ 2 * Real.sin (ω * σ - K)) =
        -ω *
          (ω ^ 2 * (ΓI * Real.sin (ω * σ - K) + ΓR * Real.cos (ω * σ - K) - Real.cos (ω * σ)) +
            βB * ω * ((ΓR ^ 2 + ΓI ^ 2) * Real.sin K - ΓR * Real.sin K +
              ΓI * (1 - Real.cos K))) := by
    linear_combination -ω ^ 3 * hCosOrig - βB * ω ^ 2 * ΓI * hTrigK
  have hy0 :
      (κ * (ΓR - Real.cos K) - ω * Real.sin K) *
            (ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K) * βB -
              ω ^ 2 * Real.sin (ω * σ - K)) -
          (ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K) * βB -
            ω ^ 2 * Real.cos (ω * σ - K)) *
            (κ * (ΓI + Real.sin K) - ω * Real.cos K) =
        -ω *
          (ω ^ 2 * Real.cos (ω * σ) -
            κ * ω * (ΓI * Real.cos (ω * σ - K) - ΓR * Real.sin (ω * σ - K) + Real.sin (ω * σ)) +
            βB * (-ω * ΓI +
              κ * (1 + (ΓR ^ 2 + ΓI ^ 2) * Real.cos K - ΓR * (1 + Real.cos K) +
                ΓI * Real.sin K))) := by
    linear_combination
      ω ^ 3 * hCosOrig - κ * ω ^ 2 * hSinOrig + ω ^ 2 * ΓI * βB * hTrigK -
        βB * κ * ω * (1 - ΓR) * hTrigK
  rw [linear_system_2x2_iff hd hDet hx0 hy0,
    mul_div_mul_left _ _ (neg_ne_zero.mpr hωNe),
    mul_div_mul_left _ _ (neg_ne_zero.mpr hωNe)]

/-- Equivalent `(β_B, β)` formulas for the `ω > 0` ATC string stability boundary
`G_ATC(i ω) = e^{-i K}`. -/
theorem atc_string_boundary_betaB_beta_iff
    (α β βB κ σ ω K : ℝ) (Γ : ℂ → ℂ) (hω : 0 < ω)
    (hLink : atcLinkDenom α β βB κ σ (Complex.I * ω) ≠ 0)
    (hRing : 1 - atcBwdLinkTF α β βB κ σ (Complex.I * ω) * Γ (Complex.I * ω) ≠ 0)
    (hDen2 : atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) Γ
        (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      βB = (ω ^ 2 * (-gammaIm Γ ω * Real.sin (ω * σ - K) -
              gammaRe Γ ω * Real.cos (ω * σ - K) + Real.cos (ω * σ)) +
            α * ω * (gammaRe Γ ω * Real.sin K + gammaIm Γ ω * Real.cos K) -
            α * κ * (1 + gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2 -
              2 * gammaRe Γ ω * Real.cos K + 2 * gammaIm Γ ω * Real.sin K)) /
          atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) ∧
        β = (ω ^ 2 * (gammaIm Γ ω * Real.sin (ω * σ) -
                (1 - gammaRe Γ ω) * Real.cos (ω * σ)) -
              α * ω * gammaIm Γ ω +
              α * κ * (1 + (gammaRe Γ ω ^ 2 + gammaIm Γ ω ^ 2) * Real.cos K -
                gammaRe Γ ω * (1 + Real.cos K) + gammaIm Γ ω * Real.sin K)) /
            atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) := by
  rw [atc_string_boundary_linear_iff α β βB κ σ ω K Γ hLink hRing]
  set ΓR := gammaRe Γ ω
  set ΓI := gammaIm Γ ω
  set den2 := atcStringDen2 ω K ΓR ΓI
  have hωNe : ω ≠ 0 := hω.ne'
  have hd : ω * den2 ≠ 0 := mul_ne_zero hωNe hDen2
  have hTrigK := Real.cos_sq_add_sin_sq K
  have hCosOrig := cos_orig_of_sub (ω * σ) K
  have hSinOrig := sin_orig_of_sub (ω * σ) K
  have hSys :
      ((κ * (ΓR - Real.cos K) - ω * Real.sin K) * α + (-ω * (ΓI + Real.sin K)) * β =
          ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K) * βB - ω ^ 2 * Real.cos (ω * σ - K) ∧
        (κ * (ΓI + Real.sin K) - ω * Real.cos K) * α + (ω * (ΓR - Real.cos K)) * β =
          ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K) * βB - ω ^ 2 * Real.sin (ω * σ - K)) ↔
      ((-ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K)) * βB + (-ω * (ΓI + Real.sin K)) * β =
          -(κ * (ΓR - Real.cos K) - ω * Real.sin K) * α - ω ^ 2 * Real.cos (ω * σ - K) ∧
        (-ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K)) * βB + (ω * (ΓR - Real.cos K)) * β =
          -(κ * (ΓI + Real.sin K) - ω * Real.cos K) * α - ω ^ 2 * Real.sin (ω * σ - K)) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hSys]
  have hDet :
      (-ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K)) * (ω * (ΓR - Real.cos K)) -
          (-ω * (ΓI + Real.sin K)) * (-ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K)) =
        ω * den2 := by
    dsimp only [den2]; rw [atcStringDen2_apply ω K ΓR ΓI]; linear_combination ω ^ 2 * ΓI * hTrigK
  have hx0 :
      (-(κ * (ΓR - Real.cos K) - ω * Real.sin K) * α - ω ^ 2 * Real.cos (ω * σ - K)) *
            (ω * (ΓR - Real.cos K)) -
          (-ω * (ΓI + Real.sin K)) *
            (-(κ * (ΓI + Real.sin K) - ω * Real.cos K) * α - ω ^ 2 * Real.sin (ω * σ - K)) =
        ω *
          (ω ^ 2 * (-ΓI * Real.sin (ω * σ - K) - ΓR * Real.cos (ω * σ - K) + Real.cos (ω * σ)) +
            α * ω * (ΓR * Real.sin K + ΓI * Real.cos K) -
            α * κ * (1 + ΓR ^ 2 + ΓI ^ 2 - 2 * ΓR * Real.cos K + 2 * ΓI * Real.sin K)) := by
    linear_combination -ω ^ 3 * hCosOrig - α * ω * κ * hTrigK
  have hy0 :
      (-ω * (ΓI * Real.cos K + (1 - ΓR) * Real.sin K)) *
            (-(κ * (ΓI + Real.sin K) - ω * Real.cos K) * α - ω ^ 2 * Real.sin (ω * σ - K)) -
          (-(κ * (ΓR - Real.cos K) - ω * Real.sin K) * α - ω ^ 2 * Real.cos (ω * σ - K)) *
            (-ω * (-ΓI * Real.sin K + (1 - ΓR) * Real.cos K)) =
        ω *
          (ω ^ 2 * (ΓI * Real.sin (ω * σ) - (1 - ΓR) * Real.cos (ω * σ)) -
            α * ω * ΓI +
            α * κ * (1 + (ΓR ^ 2 + ΓI ^ 2) * Real.cos K - ΓR * (1 + Real.cos K) +
              ΓI * Real.sin K)) := by
    linear_combination
      -ω ^ 3 * ΓI * hSinOrig + ω ^ 3 * (1 - ΓR) * hCosOrig - α * ω ^ 2 * ΓI * hTrigK +
        α * κ * ω * (1 - ΓR) * hTrigK
  rw [linear_system_2x2_iff hd hDet hx0 hy0,
    mul_div_mul_left _ _ hωNe, mul_div_mul_left _ _ hωNe]

/-! ### Specializations: ACC + HVs, ACC on Ring, ACC `N = 0`, HVs, and TC -/

/-- Characteristic denominator `s^2 e^{s σ} + (α + β) s + α κ` of the ACC link transfer function
`T(s)`. -/
noncomputable def accLinkDenom (α β κ σ : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ

theorem accLinkDenom_def (α β κ σ : ℝ) :
    accLinkDenom α β κ σ = fun s : ℂ ↦
      s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ := by rfl

@[simp]
theorem accLinkDenom_apply (α β κ σ : ℝ) (s : ℂ) :
    accLinkDenom α β κ σ s = s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ := by rfl

/-- Identification `accLinkDenom α β κ σ = atcLinkDenom α β 0 κ σ`. -/
theorem accLinkDenom_eq_atcLinkDenom (α β κ σ : ℝ) (s : ℂ) :
    accLinkDenom α β κ σ s = atcLinkDenom α β 0 κ σ s := by
  simp [accLinkDenom_apply, atcLinkDenom_apply]

/-- ACC `s = 0` plant stability boundary `α = 0` when `κ ≠ 0` (`β_B = 0` specialization). -/
theorem accLink_zero_root_iff (α β κ σ : ℝ) (hκ : κ ≠ 0) :
    accLinkDenom α β κ σ 0 = 0 ↔ α = 0 := by
  rw [accLinkDenom_eq_atcLinkDenom]; exact atcLink_zero_root_iff α β 0 κ σ hκ

/-- ACC `s = ± i Ω` plant stability boundary (`β_B = 0` specialization) for `Ω ≠ 0` and `κ ≠ 0`. -/
theorem accLink_plant_boundary_iff (α β κ σ Ω : ℝ) (hΩ : Ω ≠ 0) (hκ : κ ≠ 0) :
    accLinkDenom α β κ σ (Complex.I * Ω) = 0 ↔
      α = Ω ^ 2 * Real.cos (Ω * σ) / κ ∧ β = Ω * Real.sin (Ω * σ) - α := by
  rw [accLinkDenom_eq_atcLinkDenom, atcLink_plant_boundary_iff α β 0 κ σ Ω hΩ hκ, sub_zero]

/-- Zero-frequency limit of the ACC string stability polynomial (`β_B = 0` specialization). -/
theorem tendsto_accStringPoly_zero (α β κ σ αH βH κH τ : ℝ) (N : ℕ)
    (hαH : αH ≠ 0) (hκH : κH ≠ 0) :
    Filter.Tendsto
      (atcStringPoly α β 0 κ σ (hvChainTF (hvLinkTF αH βH κH τ) N))
      (nhdsWithin 0 {0}ᶜ) (nhds (atcZeroFreqPoly α β 0 κ αH βH κH N)) :=
  tendsto_atcStringPoly_zero α β 0 κ σ αH βH κH τ N hαH hκH

/-- ACC `ω = 0` string stability boundaries (`β_B = 0` specialization of `P(0) = 0`). -/
theorem accZeroFreqPoly_eq_zero_iff (α β κ αH βH κH : ℝ) (N : ℕ)
    (hDen : 1 + (N : ℝ) * κ ^ 2 / (αH * κH ^ 2) * (αH + 2 * βH - 2 * κH) ≠ 0) :
    atcZeroFreqPoly α β 0 κ αH βH κH N = 0 ↔
      α = 0 ∨
        α = 2 * (κ - β) /
          (1 + (N : ℝ) * κ ^ 2 / (αH * κH ^ 2) * (αH + 2 * βH - 2 * κH)) := by
  simpa using atcZeroFreqPoly_eq_zero_iff α β 0 κ αH βH κH N hDen

/-- ACC `ω > 0` string stability boundary formulas (`β_B = 0` specialization of `eq:ATC_string`). -/
theorem acc_string_boundary_iff
    (α β κ σ ω K : ℝ) (Γ : ℂ → ℂ) (hω : 0 < ω)
    (hLink : accLinkDenom α β κ σ (Complex.I * ω) ≠ 0)
    (hDen1 : atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) ≠ 0) :
    accHeadToTailTF (accLinkTF α β κ σ) Γ (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      α = ω ^ 2 * (gammaIm Γ ω * Real.sin (ω * σ - K) +
              gammaRe Γ ω * Real.cos (ω * σ - K) - Real.cos (ω * σ)) /
            atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) ∧
        β = (ω ^ 2 * Real.cos (ω * σ) -
              κ * ω * (gammaIm Γ ω * Real.cos (ω * σ - K) -
                gammaRe Γ ω * Real.sin (ω * σ - K) + Real.sin (ω * σ))) /
            atcStringDen1 κ ω K (gammaRe Γ ω) (gammaIm Γ ω) := by
  have hLink' : atcLinkDenom α β 0 κ σ (Complex.I * ω) ≠ 0 := by
    rwa [← accLinkDenom_eq_atcLinkDenom]
  have hRing : 1 - atcBwdLinkTF α β 0 κ σ (Complex.I * ω) * Γ (Complex.I * ω) ≠ 0 := by
    rw [(atcHeadToTailTF_betaB_zero α β κ σ Γ (Complex.I * ω)).1, zero_mul, sub_zero]
    exact one_ne_zero
  have hG := (atcHeadToTailTF_betaB_zero α β κ σ Γ (Complex.I * ω)).2.2.symm
  rw [hG, atc_string_boundary_alpha_beta_iff α β 0 κ σ ω K Γ hω hLink' hRing hDen1]
  simp

/-- ACC on a ring `s = 0` plant stability boundary `α = 0` when `κ ≠ 0`. -/
theorem accRing_zero_root_iff (α β κ σ : ℝ) (hκ : κ ≠ 0) :
    accLinkDenom α β κ σ 0 = 0 ↔ α = 0 :=
  accLink_zero_root_iff α β κ σ hκ

/-- ACC on a ring (`K = 0` specialization of `acc_string_boundary_iff`). -/
theorem acc_ring_boundary_iff
    (α β κ σ ω : ℝ) (Γ : ℂ → ℂ) (hω : 0 < ω)
    (hLink : accLinkDenom α β κ σ (Complex.I * ω) ≠ 0)
    (hDen : ω * gammaIm Γ ω - κ * ((1 - gammaRe Γ ω) ^ 2 + gammaIm Γ ω ^ 2) ≠ 0) :
    accHeadToTailTF (accLinkTF α β κ σ) Γ (Complex.I * ω) = 1 ↔
      α = ω ^ 2 * (gammaIm Γ ω * Real.sin (ω * σ) -
              (1 - gammaRe Γ ω) * Real.cos (ω * σ)) /
            (ω * gammaIm Γ ω - κ * ((1 - gammaRe Γ ω) ^ 2 + gammaIm Γ ω ^ 2)) ∧
        β = (ω ^ 2 * Real.cos (ω * σ) -
              κ * ω * (gammaIm Γ ω * Real.cos (ω * σ) +
                (1 - gammaRe Γ ω) * Real.sin (ω * σ))) /
            (ω * gammaIm Γ ω - κ * ((1 - gammaRe Γ ω) ^ 2 + gammaIm Γ ω ^ 2)) := by
  have hDen1Eq : atcStringDen1 κ ω 0 (gammaRe Γ ω) (gammaIm Γ ω) =
      ω * gammaIm Γ ω - κ * ((1 - gammaRe Γ ω) ^ 2 + gammaIm Γ ω ^ 2) := by
    rw [atcStringDen1_apply, Real.sin_zero, Real.cos_zero]; ring
  have hDen1 : atcStringDen1 κ ω 0 (gammaRe Γ ω) (gammaIm Γ ω) ≠ 0 := by rwa [hDen1Eq]
  have hSpec := acc_string_boundary_iff α β κ σ ω 0 Γ hω hLink hDen1
  simp only [sub_zero] at hSpec
  have hExp0 : Complex.exp (-Complex.I * (0 : ℝ)) = 1 := by simp
  rw [hExp0] at hSpec
  rw [hSpec, hDen1Eq]
  constructor <;> rintro ⟨hα, hβ⟩ <;> refine ⟨?_, ?_⟩ <;> [
    exact hα.trans (by congr 1; ring); exact hβ.trans (by congr 1; ring);
    exact hα.trans (by congr 1; ring); exact hβ.trans (by congr 1; ring)]

/-- Algebraic recovery of the open-loop ACC plant stability boundaries (`eq:ACC_plant`) from the
`K = 0` ring boundary equations upon setting `Γ_R = 0` and `Γ_I = 0`. -/
theorem acc_ring_boundary_gamma_zero (α β κ σ ω : ℝ) (hκ : κ ≠ 0) :
    (α = ω ^ 2 * ((0 : ℝ) * Real.sin (ω * σ) - (1 - (0 : ℝ)) * Real.cos (ω * σ)) /
          (ω * 0 - κ * ((1 - 0) ^ 2 + 0 ^ 2)) ∧
        β = (ω ^ 2 * Real.cos (ω * σ) -
              κ * ω * ((0 : ℝ) * Real.cos (ω * σ) + (1 - (0 : ℝ)) * Real.sin (ω * σ))) /
            (ω * 0 - κ * ((1 - 0) ^ 2 + 0 ^ 2))) ↔
      α = ω ^ 2 * Real.cos (ω * σ) / κ ∧ β = ω * Real.sin (ω * σ) - α := by
  have hDen : ω * (0 : ℝ) - κ * ((1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) = -κ := by ring
  rw [hDen]
  simp only [zero_mul, sub_zero, one_mul, zero_add]
  constructor
  · rintro ⟨hα, hβ⟩
    have hα' : α = ω ^ 2 * Real.cos (ω * σ) / κ := by
      rw [hα]; field_simp [hκ]; ring
    refine ⟨hα', ?_⟩
    rw [hβ, hα']; field_simp [hκ]; ring
  · rintro ⟨hα, hβ⟩
    refine ⟨?_, ?_⟩
    · rw [hα]; field_simp [hκ]; ring
    · rw [hβ, hα]; field_simp [hκ]; ring

/-- Real part of the zero-vehicle chain transfer function `Γ(i ω) = 1`. -/
theorem gammaRe_hvChainTF_zero (TH : ℂ → ℂ) (ω : ℝ) :
    gammaRe (hvChainTF TH 0) ω = 1 := by simp [gammaRe_apply, hvChainTF_apply]

/-- Imaginary part of the zero-vehicle chain transfer function `Γ(i ω) = 1`. -/
theorem gammaIm_hvChainTF_zero (TH : ℂ → ℂ) (ω : ℝ) :
    gammaIm (hvChainTF TH 0) ω = 0 := by simp [gammaIm_apply, hvChainTF_apply]

/-- ACC `ω = 0` string stability boundary without trailing traffic (`N = 0` specialization):
`α = 0 ∨ α = 2 (κ - β)`. -/
theorem acc_noTraffic_zero_freq_iff (α β κ αH βH κH : ℝ) :
    atcZeroFreqPoly α β 0 κ αH βH κH 0 = 0 ↔ α = 0 ∨ α = 2 * (κ - β) := by
  rw [atcZeroFreqPoly_apply]
  simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, sub_zero, mul_eq_zero]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- ACC `ω > 0` string stability boundary without trailing traffic (`N = 0` specialization). -/
theorem acc_noTraffic_string_boundary_iff
    (α β κ σ ω K : ℝ) (TH : ℂ → ℂ) (hω : 0 < ω)
    (hLink : accLinkDenom α β κ σ (Complex.I * ω) ≠ 0)
    (hDen : ω * Real.sin K - 2 * κ * (1 - Real.cos K) ≠ 0) :
    accHeadToTailTF (accLinkTF α β κ σ) (hvChainTF TH 0) (Complex.I * ω) =
        Complex.exp (-Complex.I * K) ↔
      α = ω ^ 2 * (Real.cos (ω * σ - K) - Real.cos (ω * σ)) /
            (ω * Real.sin K - 2 * κ * (1 - Real.cos K)) ∧
        β = (ω ^ 2 * Real.cos (ω * σ) + κ * ω * (Real.sin (ω * σ - K) - Real.sin (ω * σ))) /
            (ω * Real.sin K - 2 * κ * (1 - Real.cos K)) := by
  have hDen1Eq :
      atcStringDen1 κ ω K (gammaRe (hvChainTF TH 0) ω) (gammaIm (hvChainTF TH 0) ω) =
        ω * Real.sin K - 2 * κ * (1 - Real.cos K) := by
    simp only [gammaRe_hvChainTF_zero, gammaIm_hvChainTF_zero, atcStringDen1_apply]; ring
  have hDen1 : atcStringDen1 κ ω K (gammaRe (hvChainTF TH 0) ω)
      (gammaIm (hvChainTF TH 0) ω) ≠ 0 := by rwa [hDen1Eq]
  have hSpec := acc_string_boundary_iff α β κ σ ω K (hvChainTF TH 0) hω hLink hDen1
  rw [hSpec, hDen1Eq]
  simp only [gammaRe_hvChainTF_zero, gammaIm_hvChainTF_zero, zero_mul, one_mul, zero_add]
  constructor <;> rintro ⟨hα, hβ⟩ <;> refine ⟨hα, ?_⟩ <;> rw [hβ] <;> congr 1 <;> ring

/-- Characteristic denominator `s^2 e^{s τ} + (α_H + β_H) s + α_H κ_H` of the human-driven
vehicle link transfer function `T_H(s)`. -/
noncomputable def hvLinkDenom (αH βH κH τ : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH

theorem hvLinkDenom_def (αH βH κH τ : ℝ) :
    hvLinkDenom αH βH κH τ = fun s : ℂ ↦
      s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH := by rfl

@[simp]
theorem hvLinkDenom_apply (αH βH κH τ : ℝ) (s : ℂ) :
    hvLinkDenom αH βH κH τ s = s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH := by rfl

/-- Human-driven vehicle `s = 0` plant stability boundary `α_H = 0` when `κ_H ≠ 0`. -/
theorem hvLink_zero_root_iff (αH βH κH τ : ℝ) (hκH : κH ≠ 0) :
    hvLinkDenom αH βH κH τ 0 = 0 ↔ αH = 0 :=
  accLink_zero_root_iff αH βH κH τ hκH

/-- Human-driven vehicle `s = ± i Ω` plant stability boundary for `Ω ≠ 0` and `κ_H ≠ 0`. -/
theorem hvLink_plant_boundary_iff (αH βH κH τ Ω : ℝ) (hΩ : Ω ≠ 0) (hκH : κH ≠ 0) :
    hvLinkDenom αH βH κH τ (Complex.I * Ω) = 0 ↔
      αH = Ω ^ 2 * Real.cos (Ω * τ) / κH ∧ βH = Ω * Real.sin (Ω * τ) - αH :=
  accLink_plant_boundary_iff αH βH κH τ Ω hΩ hκH

/-- Human-driven vehicle `ω = 0` string stability boundary `α_H = 0 ∨ α_H = 2 (κ_H - β_H)`. -/
theorem hv_zero_freq_iff (αH βH κH αH' βH' κH' : ℝ) :
    atcZeroFreqPoly αH βH 0 κH αH' βH' κH' 0 = 0 ↔ αH = 0 ∨ αH = 2 * (κH - βH) :=
  acc_noTraffic_zero_freq_iff αH βH κH αH' βH' κH'

/-- Human-driven vehicle `ω > 0` string stability boundary `T_H(i ω) = e^{-i K}` on a straight
road (`eq:HV_string`). -/
theorem hv_string_boundary_iff
    (αH βH κH τ ω K : ℝ) (hω : 0 < ω)
    (hLink : hvLinkDenom αH βH κH τ (Complex.I * ω) ≠ 0)
    (hDen : ω * Real.sin K - 2 * κH * (1 - Real.cos K) ≠ 0) :
    hvLinkTF αH βH κH τ (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      αH = ω ^ 2 * (Real.cos (ω * τ - K) - Real.cos (ω * τ)) /
            (ω * Real.sin K - 2 * κH * (1 - Real.cos K)) ∧
        βH = (ω ^ 2 * Real.cos (ω * τ) + κH * ω * (Real.sin (ω * τ - K) - Real.sin (ω * τ))) /
            (ω * Real.sin K - 2 * κH * (1 - Real.cos K)) := by
  have hEq : hvLinkTF αH βH κH τ (Complex.I * ω) =
      accHeadToTailTF (accLinkTF αH βH κH τ) (hvChainTF (hvLinkTF αH βH κH τ) 0)
        (Complex.I * ω) := by
    rw [accHeadToTailTF_zero_vehicles, accLinkTF_apply, hvLinkTF_apply]
  rw [hEq]
  exact acc_noTraffic_string_boundary_iff αH βH κH τ ω K (hvLinkTF αH βH κH τ) hω hLink hDen

private theorem pow_succ_eq_one_iff_exists_exp_neg (z : ℂ) (N : ℕ) :
    z ^ (N + 1) = 1 ↔
      ∃ k ∈ Finset.range (N + 1),
        z = Complex.exp (-Complex.I * ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ))) := by
  have hNPos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hNNe : (N + 1 : ℝ) ≠ 0 := hNPos.ne'
  constructor
  · intro hz
    have hNorm : ‖z‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero N)).mp
        (by rw [← norm_pow, hz, norm_one])
    have hzExp : z = Complex.exp (z.arg * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hNorm, Complex.ofReal_one, one_mul] at h; exact h.symm
    have hPowExp : Complex.exp (((N + 1 : ℝ) * z.arg : ℝ) * Complex.I) = 1 := by
      calc Complex.exp (((N + 1 : ℝ) * z.arg : ℝ) * Complex.I)
        _ = Complex.exp (((N + 1 : ℕ) : ℂ) * (z.arg * Complex.I)) := by push_cast; ring_nf
        _ = (Complex.exp (z.arg * Complex.I)) ^ (N + 1) := Complex.exp_nat_mul _ _
        _ = 1 := by rw [← hzExp, hz]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hPowExp
    have hIm : (N + 1 : ℝ) * z.arg = (n : ℝ) * (2 * Real.pi) := by
      have hEq := congrArg Complex.im hn
      simp [Complex.mul_im] at hEq; linarith
    have hzArg : z.arg = (n : ℝ) * (2 * Real.pi) / (N + 1 : ℝ) := (eq_div_iff hNNe).2 (by linarith)
    let m : ℤ := N + 1
    have hmPos : (0 : ℤ) < m := Int.natCast_pos.mpr (Nat.succ_pos N)
    let r : ℤ := (-n) % m
    let k : ℕ := r.toNat
    have hrNonneg : 0 ≤ r := Int.emod_nonneg (-n) hmPos.ne'
    have hkLt : k < N + 1 := by
      have hrLt := Int.emod_lt_of_pos (-n) hmPos
      have hNat : k < m.toNat := (Int.toNat_lt hrNonneg).mpr hrLt
      dsimp [m] at hNat
      omega
    let q : ℤ := (-n) / m
    have hDivMod : m * q + r = -n := Int.mul_ediv_add_emod (-n) m
    refine ⟨k, Finset.mem_range.mpr hkLt, ?_⟩
    rw [hzExp, hzArg, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-q, ?_⟩
    have hnReal : (n : ℝ) = -(m : ℝ) * (q : ℝ) - (k : ℝ) := by
      have hkCast : (k : ℤ) = r := Int.toNat_of_nonneg hrNonneg
      have hInt : (n : ℤ) = -m * q - k := by linarith
      exact_mod_cast hInt
    have hmReal : (m : ℝ) = (N + 1 : ℝ) := by dsimp [m]; push_cast; rfl
    rw [hnReal, hmReal]; push_cast; field_simp [hNNe]; ring
  · rintro ⟨k, _, rfl⟩
    rw [← Complex.exp_nat_mul]
    have hMul : ((N + 1 : ℕ) : ℂ) *
        (-Complex.I * ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ))) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hNNeC : ((N + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNNe
      push_cast; field_simp [hNNeC]
    rw [hMul, Complex.exp_int_mul_two_pi_mul_I]

/-- Homogeneous ring characteristic equation `(T_H(i ω))^{N+1} = 1` holds if and only if
`T_H(i ω) = e^{-i 2 k π / (N + 1)}` for some mode `k ∈ {0, ..., N}`. -/
theorem hv_ring_charEq_iff (αH βH κH τ ω : ℝ) (N : ℕ) :
    hvChainTF (hvLinkTF αH βH κH τ) (N + 1) (Complex.I * ω) = 1 ↔
      ∃ k ∈ Finset.range (N + 1),
        hvLinkTF αH βH κH τ (Complex.I * ω) =
          Complex.exp (-Complex.I * ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ))) := by
  rw [hvChainTF_apply]; exact pow_succ_eq_one_iff_exists_exp_neg _ N

/-- Mode-`k` boundary equations for human-driven traffic on a ring of `N + 1` vehicles. -/
theorem hv_ring_mode_boundary_iff
    (αH βH κH τ ω : ℝ) (N k : ℕ) (hω : 0 < ω)
    (hLink : hvLinkDenom αH βH κH τ (Complex.I * ω) ≠ 0)
    (hDen : ω * Real.sin ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)) -
        2 * κH * (1 - Real.cos ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ))) ≠ 0) :
    hvLinkTF αH βH κH τ (Complex.I * ω) =
        Complex.exp (-Complex.I * (((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ) : ℝ) : ℂ)) ↔
      αH = ω ^ 2 * (Real.cos (ω * τ - (k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)) -
              Real.cos (ω * τ)) /
            (ω * Real.sin ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)) -
              2 * κH * (1 - Real.cos ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)))) ∧
        βH = (ω ^ 2 * Real.cos (ω * τ) +
              κH * ω * (Real.sin (ω * τ - (k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)) -
                Real.sin (ω * τ))) /
            (ω * Real.sin ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)) -
              2 * κH * (1 - Real.cos ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)))) := by
  convert hv_string_boundary_iff αH βH κH τ ω ((k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ))
    hω hLink hDen using 4

/-- Equivalence between substituting `Γ_R = cos θ`, `Γ_I = sin θ` into the `K = 0` ring
boundary formulas (corresponding to `Γ(i ω) = T_H(i ω)^N = e^{i θ}` for
`θ = 2 k π / (N + 1)`) and the homogeneous ring mode-`k` boundary equations. -/
theorem hv_ring_via_acc_ring_subst (αH βH κH τ ω : ℝ) (N k : ℕ) :
    let θ := (k : ℝ) * (2 * Real.pi) / (N + 1 : ℝ)
    (hvLinkTF αH βH κH τ (Complex.I * ω) = Complex.exp (-Complex.I * θ) →
        hvChainTF (hvLinkTF αH βH κH τ) N (Complex.I * ω) = Complex.exp (Complex.I * θ)) ∧
      (ω ^ 2 * (Real.sin θ * Real.sin (ω * τ) - (1 - Real.cos θ) * Real.cos (ω * τ)) /
          (ω * Real.sin θ - κH * ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2)) =
        ω ^ 2 * (Real.cos (ω * τ - θ) - Real.cos (ω * τ)) /
          (ω * Real.sin θ - 2 * κH * (1 - Real.cos θ))) ∧
      ((ω ^ 2 * Real.cos (ω * τ) -
            κH * ω * (Real.sin θ * Real.cos (ω * τ) + (1 - Real.cos θ) * Real.sin (ω * τ))) /
          (ω * Real.sin θ - κH * ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2)) =
        (ω ^ 2 * Real.cos (ω * τ) + κH * ω * (Real.sin (ω * τ - θ) - Real.sin (ω * τ))) /
          (ω * Real.sin θ - 2 * κH * (1 - Real.cos θ))) := by
  intro θ
  have hTrigθ := Real.cos_sq_add_sin_sq θ
  have hCosSub := Real.cos_sub (ω * τ) θ
  have hSinSub := Real.sin_sub (ω * τ) θ
  refine ⟨?_, ?_, ?_⟩
  · intro hLink
    rw [hvChainTF_apply, hLink, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    have hNNe : ((N : ℂ) + 1) ≠ 0 := by norm_cast
    have hθ : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) / ((N : ℂ) + 1) := by
      dsimp [θ]; push_cast; rfl
    rw [hθ]; simp only [Int.cast_neg, Int.cast_natCast]; field_simp [hNNe]; ring
  · have hDenEq : ω * Real.sin θ - κH * ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) =
        ω * Real.sin θ - 2 * κH * (1 - Real.cos θ) := by linear_combination -(κH * hTrigθ)
    have hNumEq : Real.sin θ * Real.sin (ω * τ) - (1 - Real.cos θ) * Real.cos (ω * τ) =
        Real.cos (ω * τ - θ) - Real.cos (ω * τ) := by linear_combination -hCosSub
    rw [hDenEq, hNumEq]
  · have hDenEq : ω * Real.sin θ - κH * ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) =
        ω * Real.sin θ - 2 * κH * (1 - Real.cos θ) := by linear_combination -(κH * hTrigθ)
    have hNumEq : -(Real.sin θ * Real.cos (ω * τ) + (1 - Real.cos θ) * Real.sin (ω * τ)) =
        Real.sin (ω * τ - θ) - Real.sin (ω * τ) := by linear_combination -hSinSub
    rw [hDenEq]; congr 1; linear_combination κH * ω * hNumEq

/-- At `α = 0` (traffic control, TC), the zero-frequency string stability polynomial
`atcZeroFreqPoly` vanishes identically for all `β, β_B, κ, α_H, β_H, κ_H, N`. -/
theorem atcZeroFreqPoly_alpha_zero (β βB κ αH βH κH : ℝ) (N : ℕ) :
    atcZeroFreqPoly 0 β βB κ αH βH κH N = 0 := by simp [atcZeroFreqPoly_apply]

/-- Traffic control (`α = 0` specialization of ATC) `ω > 0` string stability boundary formulas
for `(β_B, β)`, independent of `κ`. -/
theorem tc_string_boundary_betaB_beta_iff
    (β βB κ σ ω K : ℝ) (Γ : ℂ → ℂ) (hω : 0 < ω)
    (hLink : atcLinkDenom 0 β βB κ σ (Complex.I * ω) ≠ 0)
    (hRing : 1 - atcBwdLinkTF 0 β βB κ σ (Complex.I * ω) * Γ (Complex.I * ω) ≠ 0)
    (hDen2 : atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF 0 β βB κ σ) (atcBwdLinkTF 0 β βB κ σ) Γ
        (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      βB = ω ^ 2 * (-gammaIm Γ ω * Real.sin (ω * σ - K) -
              gammaRe Γ ω * Real.cos (ω * σ - K) + Real.cos (ω * σ)) /
            atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) ∧
        β = ω ^ 2 * (gammaIm Γ ω * Real.sin (ω * σ) -
                (1 - gammaRe Γ ω) * Real.cos (ω * σ)) /
            atcStringDen2 ω K (gammaRe Γ ω) (gammaIm Γ ω) := by
  simpa using atc_string_boundary_betaB_beta_iff 0 β βB κ σ ω K Γ hω hLink hRing hDen2

/-! ### Non-Degenerate Parameter Consistency Checks -/

/-- Non-vacuity check: at concrete non-degenerate parameters `α = 1`, `β = 1`, `β_B = 1`, `κ = 2`,
`σ = 0`, `ω = 1`, `K = π / 2`, and `Γ(s) = T_H(s)` (`N = 1`, `α_H = 1`, `β_H = 1`, `κ_H = 1`,
`τ = 0`), all link/ring/string-boundary denominators and string stability positivity hypotheses
hold simultaneously. -/
theorem stabilityCharts_hypotheses_jointly_satisfiable :
    let Γ := hvChainTF (hvLinkTF (1 : ℝ) 1 1 0) 1
    (0 : ℝ) < 1 ∧
      atcLinkDenom 1 1 1 2 0 (Complex.I * (1 : ℝ)) ≠ 0 ∧
      1 - atcBwdLinkTF 1 1 1 2 0 (Complex.I * (1 : ℝ)) * Γ (Complex.I * (1 : ℝ)) ≠ 0 ∧
      atcDenomAtI 1 1 1 2 0 Γ 1 ≠ 0 ∧
      atcStringDen1 2 1 (Real.pi / 2) (gammaRe Γ 1) (gammaIm Γ 1) ≠ 0 ∧
      atcStringDen2 1 (Real.pi / 2) (gammaRe Γ 1) (gammaIm Γ 1) ≠ 0 ∧
      0 < atcStringPoly 1 1 1 2 0 Γ 1 ∧
      ‖atcHeadToTailTF (atcFwdLinkTF 1 1 1 2 0) (atcBwdLinkTF 1 1 1 2 0) Γ
        (Complex.I * (1 : ℝ))‖ < 1 := by
  intro Γ
  have hGamma : Γ (Complex.I * (1 : ℝ)) = ((1 / 2 : ℝ) : ℂ) + Complex.I * ((-1 / 2 : ℝ) : ℂ) := by
    dsimp [Γ]
    rw [hvChainTF_apply, pow_one, hvLinkTF_apply]
    have hDenNe :
        ((Complex.I * 1) ^ 2 * Complex.exp (Complex.I * 1 * ↑(0 : ℝ)) +
          (↑(1 : ℝ) + ↑(1 : ℝ)) * (Complex.I * 1) + ↑(1 : ℝ) * ↑(1 : ℝ)) ≠ 0 := by
      intro h
      have hIm := congrArg Complex.im h
      simp [sq] at hIm
    rw [div_eq_iff hDenNe, Complex.ext_iff]
    simp [sq]
    constructor <;> norm_num
  have hGRe : gammaRe Γ 1 = 1 / 2 := by
    rw [gammaRe_apply, hGamma]; exact (ofReal_add_I_mul_ofReal_re_im _ _).1
  have hGIm : gammaIm Γ 1 = -1 / 2 := by
    rw [gammaIm_apply, hGamma]; exact (ofReal_add_I_mul_ofReal_re_im _ _).2
  have hLink : atcLinkDenom 1 1 1 2 0 (Complex.I * (1 : ℝ)) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp [atcLinkDenom_apply, sq] at hRe
    norm_num at hRe
  have hDenom : atcDenomAtI 1 1 1 2 0 Γ 1 ≠ 0 := by
    intro h
    rw [atcDenomAtI_apply, hGamma] at h
    have hRe := congrArg Complex.re h
    simp at hRe
    norm_num at hRe
  have hRing : 1 - atcBwdLinkTF 1 1 1 2 0 (Complex.I * (1 : ℝ)) * Γ (Complex.I * (1 : ℝ)) ≠ 0 := by
    rw [one_sub_atcBwdLinkTF_mul_eq _ _ _ _ _ _ _ hLink, ← atcDenomAtI_eq_atcRingDenom]
    exact div_ne_zero hDenom hLink
  have hPoly : (0 : ℝ) < atcStringPoly 1 1 1 2 0 Γ 1 := by
    rw [atcStringPoly_apply, hGRe, hGIm]; norm_num
  refine ⟨zero_lt_one, hLink, hRing, hDenom, ?_, ?_, hPoly, ?_⟩
  · rw [atcStringDen1_apply, hGRe, hGIm, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  · rw [atcStringDen2_apply, hGRe, hGIm, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  · exact (norm_atcHeadToTailTF_lt_one_iff_atcStringPoly_pos 1 1 1 2 0 Γ 1
      one_ne_zero hLink hDenom).2 hPoly

end Papers.arxiv_2204_11177
end
