module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_13859.AlternateXI
public import Papers.arxiv_2212_13859.HomogeneousYY
public import Papers.arxiv_2212_13859.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Limit Gaussian Wave Packets, First Moment, and Variance

Formalization of the continuous-limit Gaussian wave-packet dynamics, position moments, and
variance (Section 3, `main.tex:193, 288-301`, Eq. 290 and Eq. 295) of Nicolas Jolly and
Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac equation and Fermion doubling*
(`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.gaussianPos`, `gaussianMomentum`: initial position-space square-root
  Gaussian wave packet (line 193) and its exact unitary Fourier transform.
- `Papers.arxiv_2212_13859.eigenstateYPos`, `eigenstateYNeg`, `blochNorth`, `blochSouth`:
  canonical `σ_y` eigenstates `(1/√2)(1, ±i)ᵀ` and Bloch-sphere poles `(1, 0)ᵀ, (0, 1)ᵀ`.
- `Papers.arxiv_2212_13859.IsUnitSpinor`, `unitaryY`, `spinorCoordPos`, `spinorCoordNeg`:
  unit-norm spinor predicate and `σ_y`-eigenbasis diagonalization.
- `Papers.arxiv_2212_13859.evolvedStateYY`, `evolvedStateXI`: continuous-limit momentum-space
  wave functions evolved under `hamiltonianYY 0 α₁ θ k` and `hamiltonianXI 0 α₁ θ₁ k`.
- `Papers.arxiv_2212_13859.firstMomentYY`, `secondMomentYY`, `varianceYY`: position moments and
  variance computed via Bochner integrals in momentum space (`x ↦ i ∂_k`).

## Main results

- `fourierTransform_gaussianPos`, `integral_norm_sq_gaussianMomentum`: exact Fourier duality and
  `L²`-normalization of the Gaussian wave packet.
- `firstMomentYY_eq`, `varianceYY_eq`, `abs_im_spinor_le_half`, `varianceYY_eigenstateYPos`,
  `varianceYY_eigenstateYNeg`: exact proofs of Eq. 290 (`eq:m1`), Eq. 295 (`eq:var_homo`), and
  eigenstate extremality (line 300).
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Filter Matrix MeasureTheory Topology

/-! ### Elementary real Gaussian moment integrals -/

private theorem tendsto_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ -b * x ^ 2) atTop atBot := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) hsq
  exact Real.tendsto_exp_atBot.comp h1

private theorem tendsto_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_exp_neg_mul_sq_atTop hb).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h

private theorem tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
    ho.tendsto_zero_of_tendsto h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  simp

private theorem tendsto_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have h := ((tendsto_mul_exp_neg_mul_sq_atTop hb).comp tendsto_neg_atBot_atTop).neg
  simp only [Function.comp_def, neg_zero, neg_sq, neg_mul, neg_neg] at h
  simpa [neg_mul] using h

private theorem integral_mul_exp_neg_mul_sq_eq_zero {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ -(1 / (2 * b)) * Real.exp (-b * u ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    have h2 := (h1.exp).const_mul (-(1 / (2 * b)))
    convert h2 using 1
    field_simp [hb0]
  have htop : Tendsto (fun u : ℝ ↦ -(1 / (2 * b)) * Real.exp (-b * u ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_sq_atTop hb).const_mul (-(1 / (2 * b)))
  have hbot : Tendsto (fun u : ℝ ↦ -(1 / (2 * b)) * Real.exp (-b * u ^ 2)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_sq_atBot hb).const_mul (-(1 / (2 * b)))
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_mul_exp_neg_mul_sq hb) hbot htop
  simpa using h

private theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp

private theorem integral_sq_mul_exp_neg_mul_sq_eq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ -(1 / (2 * b)) * (u * Real.exp (-b * u ^ 2)))
      (-(1 / (2 * b)) * Real.exp (-b * x ^ 2) + x ^ 2 * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2))
        (1 * Real.exp (-b * x ^ 2) + x * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))) x :=
      (hasDerivAt_id x).mul h1.exp
    have h3 := h2.const_mul (-(1 / (2 * b)))
    convert h3 using 1
    field_simp [hb0]
    ring
  have hint : Integrable (fun x : ℝ ↦
      -(1 / (2 * b)) * Real.exp (-b * x ^ 2) + x ^ 2 * Real.exp (-b * x ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).const_mul _).add (integrable_sq_mul_exp_neg_mul_sq hb)
  have htop : Tendsto (fun u : ℝ ↦ -(1 / (2 * b)) * (u * Real.exp (-b * u ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-(1 / (2 * b)))
  have hbot : Tendsto (fun u : ℝ ↦ -(1 / (2 * b)) * (u * Real.exp (-b * u ^ 2))) atBot (𝓝 0) := by
    simpa using (tendsto_mul_exp_neg_mul_sq_atBot hb).const_mul (-(1 / (2 * b)))
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [MeasureTheory.integral_add ((integrable_exp_neg_mul_sq hb).const_mul _)
    (integrable_sq_mul_exp_neg_mul_sq hb), MeasureTheory.integral_const_mul,
    integral_gaussian, sub_self] at h
  linarith

/-! ### Gaussian wave packet and Fourier duality (Section 3, line 193) -/

/-- Position-space square-root Gaussian wave packet
`g_{μ,σ}(x) = (2 π σ²)^(-1/4) exp(-(x - μ)² / (4 σ²))` whose squared modulus is the Gaussian
probability density `ρ_0(x)` of Section 3 (`main.tex:193`). -/
noncomputable def gaussianPos (μ σ x : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-(x - μ) ^ 2 / (4 * σ ^ 2))

/-- Momentum-space Gaussian wave packet
`ĝ_{μ,σ}(k) = (2 σ² / π)^(1/4) exp(-σ² k² - i k μ)`, the exact unitary Fourier transform of
`gaussianPos μ σ`. -/
noncomputable def gaussianMomentum (μ σ k : ℝ) : ℂ :=
  (((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ))

/-- Equation lemma for `gaussianMomentum`. -/
theorem gaussianMomentum_eq (μ σ k : ℝ) :
    gaussianMomentum μ σ k =
      (((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ)) := by rfl

/-- `gaussianMomentum μ σ` is measurable. -/
@[fun_prop]
theorem measurable_gaussianMomentum (μ σ : ℝ) : Measurable (gaussianMomentum μ σ) := by
  unfold gaussianMomentum; fun_prop

/-- Exact unitary Fourier transform of `gaussianPos μ σ` equals `gaussianMomentum μ σ`. -/
theorem fourierTransform_gaussianPos {μ σ : ℝ} (hσ : 0 < σ) (k : ℝ) :
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ x : ℝ, (gaussianPos μ σ x : ℂ) * Complex.exp (-I * (k : ℂ) * (x : ℂ)) =
        gaussianMomentum μ σ k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h4σ2 : (4 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  have h4σ2c : ((4 * σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h4σ2
  set b : ℂ := -(((4 * σ ^ 2 : ℝ) : ℂ)⁻¹)
  set c : ℂ := (((2 * μ / (4 * σ ^ 2) : ℝ) : ℂ) - I * (k : ℂ))
  set d : ℂ := -(((μ ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ))
  have hb : b.re < 0 := by
    simp only [b, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re]
    have : 0 < (4 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hrew : (fun x : ℝ ↦ (gaussianPos μ σ x : ℂ) * Complex.exp (-I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ (((2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (b * (x : ℂ) ^ 2 + c * (x : ℂ) + d) := by
    ext x
    rw [gaussianPos, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    simp only [b, c, d]
    push_cast
    field_simp [h4σ2c]
    ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_cexp_quadratic hb c d]
  have hnegb : (Real.pi : ℂ) / -b = ((4 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
    simp only [b, neg_neg, div_inv_eq_mul]
    push_cast; ring
  have hpow : (((4 * Real.pi * σ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (((4 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow (by positivity)]
  have hexp_arg : d - c ^ 2 / (4 * b) =
      -((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ) := by
    simp only [b, c, d]
    have h4b : 4 * -(((4 * σ ^ 2 : ℝ) : ℂ)⁻¹) = -(((σ ^ 2 : ℝ) : ℂ)⁻¹) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)]
    rw [h4b]
    push_cast
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
    field_simp [hσc]
    ring_nf
    rw [I_sq]
    ring
  rw [hnegb, hpow, hexp_arg, gaussianMomentum, ← mul_assoc, ← mul_assoc]
  congr 1
  have hreal : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) *
      (4 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ) = (2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) := by
    have hposL : 0 < (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) *
        (4 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ) := by positivity
    have hposR : 0 < (2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) := by positivity
    have h4 : ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) *
        (4 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℕ) =
        ((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      have ha : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ (4 : ℕ) = ((2 * Real.pi) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hb' : ((2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (2 * Real.pi * σ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show -(1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hc' : ((4 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = (4 * Real.pi * σ ^ 2) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hd' : ((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 * σ ^ 2 / Real.pi := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [mul_pow, mul_pow, ha, hb', hc', hd']
      field_simp [ne_of_gt hpi, ne_of_gt hσ]
      ring
    exact (pow_left_inj₀ (le_of_lt hposL) (le_of_lt hposR) (by norm_num : 4 ≠ 0)).mp h4
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]

/-- Squared modulus of `gaussianMomentum μ σ k`:
`|ĝ_{μ,σ}(k)|² = √(2 σ² / π) exp(-2 σ² k²)`. -/
theorem norm_sq_gaussianMomentum {μ σ : ℝ} (hσ : 0 < σ) (k : ℝ) :
    ‖gaussianMomentum μ σ k‖ ^ 2 =
      Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.exp (-2 * σ ^ 2 * k ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [gaussianMomentum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Complex.norm_exp]
  have hre : (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ)).re = -(σ ^ 2 * k ^ 2) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
  congr 1
  · rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  · congr 1; push_cast; ring

/-- `gaussianMomentum μ σ` is `L²`-normalized for all `σ > 0`. -/
theorem integral_norm_sq_gaussianMomentum {μ σ : ℝ} (hσ : 0 < σ) :
    ∫ k : ℝ, ‖gaussianMomentum μ σ k‖ ^ 2 = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : (fun k : ℝ ↦ ‖gaussianMomentum μ σ k‖ ^ 2) =
      fun k : ℝ ↦ Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.exp (-(2 * σ ^ 2) * k ^ 2) := by
    ext k; rw [norm_sq_gaussianMomentum hσ]; ring_nf
  rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have h1 : (2 * σ ^ 2 / Real.pi) * (Real.pi / (2 * σ ^ 2)) = 1 := by
    field_simp [ne_of_gt hpi, ne_of_gt hσ]
  rw [h1, Real.sqrt_one]

/-! ### `σ_y`-eigenbasis, unit spinors, and continuous evolution -/

/-- Normalized `+1` eigenstate `(1/√2)(1, i)ᵀ` of `σ_y` (Section 3, line 300; Annex, line 882). -/
noncomputable def eigenstateYPos : Fin 2 → ℂ :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- Normalized `-1` eigenstate `(1/√2)(1, -i)ᵀ` of `σ_y` (Section 3, line 300; Annex, line 882). -/
noncomputable def eigenstateYNeg : Fin 2 → ℂ :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), -I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- Bloch-sphere north pole `(1, 0)ᵀ` (Annex, line 874, 882, 931). -/
def blochNorth : Fin 2 → ℂ := ![1, 0]

/-- Bloch-sphere south pole `(0, 1)ᵀ` (Annex, line 874, 882, 931). -/
def blochSouth : Fin 2 → ℂ := ![0, 1]

/-- Component `0` of `blochNorth`. -/
theorem blochNorth_zero : blochNorth 0 = 1 := by rfl

/-- Component `1` of `blochNorth`. -/
theorem blochNorth_one : blochNorth 1 = 0 := by rfl

/-- Component `0` of `blochSouth`. -/
theorem blochSouth_zero : blochSouth 0 = 0 := by rfl

/-- Component `1` of `blochSouth`. -/
theorem blochSouth_one : blochSouth 1 = 1 := by rfl

/-- Unit-norm condition `|ψ_+|² + |ψ_-|² = 1` for an initial spinor `ψ₀ : Fin 2 → ℂ`. -/
def IsUnitSpinor (ψ₀ : Fin 2 → ℂ) : Prop :=
  ‖ψ₀ 0‖ ^ 2 + ‖ψ₀ 1‖ ^ 2 = 1

/-- Characterization of `IsUnitSpinor` as `|ψ_+|² + |ψ_-|² = 1`. -/
theorem isUnitSpinor_iff (ψ₀ : Fin 2 → ℂ) :
    IsUnitSpinor ψ₀ ↔ ‖ψ₀ 0‖ ^ 2 + ‖ψ₀ 1‖ ^ 2 = 1 := by rfl

/-- Extraction lemma for `IsUnitSpinor`. -/
theorem IsUnitSpinor.norm_sq_add {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    ‖ψ₀ 0‖ ^ 2 + ‖ψ₀ 1‖ ^ 2 = 1 := by exact hψ

/-- Unitary change-of-basis matrix `U_Y` whose columns are `eigenstateYPos` and `eigenstateYNeg`. -/
noncomputable def unitaryY : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![I, -I]]

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; rfl

/-- `unitaryY ∈ U(2)`. -/
theorem unitaryY_mem_unitaryGroup : unitaryY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, unitaryY, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, RCLike.star_def, map_one, Complex.conj_I, map_neg, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true]
  · ring
  · ring
  · ring
  · linear_combination -I_sq

/-- `unitaryY` diagonalizes `σ_y`: `U_Yᴴ σ_y U_Y = σ_z`. -/
theorem unitaryY_conjTranspose_mul_sigmaY_mul_unitaryY :
    unitaryYᴴ * sigmaY * unitaryY = sigmaZ := by
  rw [unitaryY, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sigmaY_entries, sigmaZ_entries, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, RCLike.star_def, map_one, Complex.conj_I, map_neg,
      smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  · linear_combination -I_sq
  · ring
  · ring
  · linear_combination I_sq

/-- Exact diagonalization of `continuousEvolution (ω • σ_y) t` in the `σ_y`-eigenbasis:
`exp(-i t ω σ_y) = U_Y diag(e^{-i t ω}, e^{i t ω}) U_Yᴴ`. -/
theorem continuousEvolution_smul_sigmaY (ω t : ℝ) :
    continuousEvolution ((ω : ℂ) • sigmaY) t =
      unitaryY * Matrix.diagonal
        ![Complex.exp (-I * ((t * ω : ℝ) : ℂ)), Complex.exp (I * ((t * ω : ℝ) : ℂ))] *
        unitaryYᴴ := by
  rw [continuousEvolution_eq, smul_smul]
  have harg : -I * (t : ℂ) * (ω : ℂ) = I * (((-(t * ω) : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, exp_I_smul_involution sigmaY_mul_self (-(t * ω))]
  have hexp_pos : Complex.exp (I * ((t * ω : ℝ) : ℂ)) =
      (Real.cos (t * ω) : ℂ) + I * (Real.sin (t * ω) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ I]
  have hexp_neg : Complex.exp (-I * ((t * ω : ℝ) : ℂ)) =
      (Real.cos (t * ω) : ℂ) - I * (Real.sin (t * ω) : ℂ) := by
    rw [show -I * ((t * ω : ℝ) : ℂ) = (((-(t * ω) : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    rw [Complex.ofReal_neg]; ring
  rw [unitaryY, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sigmaY_entries, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, RCLike.star_def, map_one,
      Complex.conj_I, map_neg, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, ite_true, ite_false, mul_zero, add_zero,
      zero_add, mul_one, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hexp_pos, hexp_neg]
  · ring
  · ring
  · ring
  · linear_combination (Real.cos (t * ω) : ℂ) * I_sq

/-- `+1` `σ_y`-eigenbasis coordinate `c_+ = (1/√2)(ψ_+ - i ψ_-)`. -/
noncomputable def spinorCoordPos (ψ₀ : Fin 2 → ℂ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ₀ 0 - I * ψ₀ 1)

/-- `-1` `σ_y`-eigenbasis coordinate `c_- = (1/√2)(ψ_+ + i ψ_-)`. -/
noncomputable def spinorCoordNeg (ψ₀ : Fin 2 → ℂ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ₀ 0 + I * ψ₀ 1)

/-- Action of `unitaryYᴴ` on a spinor produces `![spinorCoordPos ψ₀, spinorCoordNeg ψ₀]`. -/
theorem unitaryY_conjTranspose_mulVec (ψ₀ : Fin 2 → ℂ) :
    unitaryYᴴ.mulVec ψ₀ = ![spinorCoordPos ψ₀, spinorCoordNeg ψ₀] := by
  rw [unitaryY, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, spinorCoordPos, spinorCoordNeg, Matrix.mulVec,
      dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, RCLike.star_def,
      map_one, Complex.conj_I, map_neg] <;> ring

private theorem norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Squared norms of the `σ_y`-eigenbasis coordinates sum to `|ψ_+|² + |ψ_-|²`. -/
theorem spinorCoord_norm_sq_add (ψ₀ : Fin 2 → ℂ) :
    ‖spinorCoordPos ψ₀‖ ^ 2 + ‖spinorCoordNeg ψ₀‖ ^ 2 = ‖ψ₀ 0‖ ^ 2 + ‖ψ₀ 1‖ ^ 2 := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [spinorCoordPos, spinorCoordNeg, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))),
    h2, norm_sq_eq_re_mul_conj]
  simp only [RCLike.star_def, map_sub, map_add, map_mul, Complex.conj_I, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- Difference of squared `σ_y`-eigenbasis coordinates equals `2 Im(ψ_+ conj(ψ_-))`. -/
theorem spinorCoord_norm_sq_sub (ψ₀ : Fin 2 → ℂ) :
    ‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2 = 2 * (ψ₀ 0 * star (ψ₀ 1)).im := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [spinorCoordPos, spinorCoordNeg, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))),
    h2, norm_sq_eq_re_mul_conj]
  simp only [RCLike.star_def, map_sub, map_add, map_mul, Complex.conj_I, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- For any unit spinor, `4 |c_+|² |c_-|² = 1 - 4 Im(ψ_+ conj(ψ_-))²`. -/
theorem four_mul_spinorCoord_norm_sq_mul {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    4 * ‖spinorCoordPos ψ₀‖ ^ 2 * ‖spinorCoordNeg ψ₀‖ ^ 2 =
      1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
  have hadd : ‖spinorCoordPos ψ₀‖ ^ 2 + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
    rw [spinorCoord_norm_sq_add, hψ]
  have hsub := spinorCoord_norm_sq_sub ψ₀
  nlinarith

/-- Extremal bound `|Im(ψ_+ conj(ψ_-))| ≤ 1/2` for any unit spinor (Section 3, line 300). -/
theorem abs_im_spinor_le_half {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    |(ψ₀ 0 * star (ψ₀ 1)).im| ≤ 1 / 2 := by
  have h4 := four_mul_spinorCoord_norm_sq_mul hψ
  have hnn : 0 ≤ 4 * ‖spinorCoordPos ψ₀‖ ^ 2 * ‖spinorCoordNeg ψ₀‖ ^ 2 := by positivity
  have hsq : (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
  have h1 : |(ψ₀ 0 * star (ψ₀ 1)).im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (ψ₀ 0 * star (ψ₀ 1)).im]

/-- `eigenstateYPos` is a unit spinor with `Im(ψ_+ conj(ψ_-)) = -1/2`. -/
theorem isUnitSpinor_eigenstateYPos : IsUnitSpinor eigenstateYPos := by
  simp only [IsUnitSpinor, eigenstateYPos, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `eigenstateYNeg` is a unit spinor with `Im(ψ_+ conj(ψ_-)) = +1/2`. -/
theorem isUnitSpinor_eigenstateYNeg : IsUnitSpinor eigenstateYNeg := by
  simp only [IsUnitSpinor, eigenstateYNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `blochNorth` is a unit spinor. -/
theorem isUnitSpinor_blochNorth : IsUnitSpinor blochNorth := by
  simp [IsUnitSpinor, blochNorth]

/-- `blochSouth` is a unit spinor. -/
theorem isUnitSpinor_blochSouth : IsUnitSpinor blochSouth := by
  simp [IsUnitSpinor, blochSouth]

/-- `Im(ψ_+ conj(ψ_-)) = -1/2` on `eigenstateYPos` (attaining the bound of line 300). -/
theorem im_spinor_eigenstateYPos :
    (eigenstateYPos 0 * star (eigenstateYPos 1)).im = -(1 / 2 : ℝ) := by
  simp only [eigenstateYPos, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  rw [neg_mul, mul_neg, neg_inj, one_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `Im(ψ_+ conj(ψ_-)) = +1/2` on `eigenstateYNeg` (attaining the bound of line 300). -/
theorem im_spinor_eigenstateYNeg :
    (eigenstateYNeg 0 * star (eigenstateYNeg 1)).im = 1 / 2 := by
  simp only [eigenstateYNeg, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
    map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero]
  rw [zero_add, one_mul, add_zero, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `Im(ψ_+ conj(ψ_-)) = 0` on `blochNorth`. -/
theorem im_spinor_blochNorth : (blochNorth 0 * star (blochNorth 1)).im = 0 := by
  simp [blochNorth]

/-- `Im(ψ_+ conj(ψ_-)) = 0` on `blochSouth`. -/
theorem im_spinor_blochSouth : (blochSouth 0 * star (blochSouth 1)).im = 0 := by
  simp [blochSouth]

/-! ### Continuous-limit evolved states, first moment (Eq. 290) and variance (Eq. 295) -/

/-- Continuous-limit evolved momentum-space state `Ψ_YY(t, k)` in the massless homogeneous
`Y-Y` walk (Section 3, Eq. 264, 269). -/
noncomputable def evolvedStateYY (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) : Fin 2 → ℂ :=
  (continuousEvolution (hamiltonianYY 0 α₁ θ k) t).mulVec (gaussianMomentum μ σ k • ψ₀)

/-- Continuous-limit evolved momentum-space state `Ψ_XI(t, k)` in the massless alternate
`X-I` walk (Section 4, Eq. 375, 380). -/
noncomputable def evolvedStateXI (μ σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) : Fin 2 → ℂ :=
  (continuousEvolution (hamiltonianXI 0 α₁ θ₁ k) t).mulVec (gaussianMomentum μ σ k • ψ₀)

/-- Shifting `μ` multiplies `evolvedStateYY` by the unit-modulus phase `exp(-i k μ)`. -/
theorem evolvedStateYY_shift_mu (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) :
    evolvedStateYY μ σ α₁ θ t ψ₀ k =
      Complex.exp (-I * (k : ℂ) * (μ : ℂ)) • evolvedStateYY 0 σ α₁ θ t ψ₀ k := by
  rw [evolvedStateYY, evolvedStateYY, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hg : gaussianMomentum μ σ k =
      Complex.exp (-I * (k : ℂ) * (μ : ℂ)) * gaussianMomentum 0 σ k := by
    simp only [gaussianMomentum, Complex.ofReal_zero, mul_zero, sub_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hg, smul_smul, mul_comm, ← smul_smul]

/-- Shifting `μ` multiplies `evolvedStateXI` by the unit-modulus phase `exp(-i k μ)`. -/
theorem evolvedStateXI_shift_mu (μ σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) :
    evolvedStateXI μ σ α₁ θ₁ t ψ₀ k =
      Complex.exp (-I * (k : ℂ) * (μ : ℂ)) • evolvedStateXI 0 σ α₁ θ₁ t ψ₀ k := by
  rw [evolvedStateXI, evolvedStateXI, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hg : gaussianMomentum μ σ k =
      Complex.exp (-I * (k : ℂ) * (μ : ℂ)) * gaussianMomentum 0 σ k := by
    simp only [gaussianMomentum, Complex.ofReal_zero, mul_zero, sub_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hg, smul_smul, mul_comm, ← smul_smul]

/-- Exact eigenbasis decomposition of `evolvedStateYY`. -/
theorem evolvedStateYY_eq (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) :
    evolvedStateYY μ σ α₁ θ t ψ₀ k =
      unitaryY.mulVec
        ![gaussianMomentum μ σ k *
            Complex.exp (-I * ((t * (k * (-2 * α₁ + k * Real.sin θ)) : ℝ) : ℂ)) *
            spinorCoordPos ψ₀,
          gaussianMomentum μ σ k *
            Complex.exp (I * ((t * (k * (-2 * α₁ + k * Real.sin θ)) : ℝ) : ℂ)) *
            spinorCoordNeg ψ₀] := by
  have hH : hamiltonianYY 0 α₁ θ k = ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) • sigmaY := by
    rw [hamiltonianYY_eq]; simp
  rw [evolvedStateYY, hH, continuousEvolution_smul_sigmaY, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitaryY_conjTranspose_mulVec,
    ← Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Exact eigenbasis decomposition of `evolvedStateXI`. -/
theorem evolvedStateXI_eq (μ σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) :
    evolvedStateXI μ σ α₁ θ₁ t ψ₀ k =
      unitaryY.mulVec
        ![gaussianMomentum μ σ k *
            Complex.exp (-I * ((t * (-(k * (2 * α₁ + θ₁ / 2))) : ℝ) : ℂ)) *
            spinorCoordPos ψ₀,
          gaussianMomentum μ σ k *
            Complex.exp (I * ((t * (-(k * (2 * α₁ + θ₁ / 2))) : ℝ) : ℂ)) *
            spinorCoordNeg ψ₀] := by
  have hH : hamiltonianXI 0 α₁ θ₁ k = ((-(k * (2 * α₁ + θ₁ / 2)) : ℝ) : ℂ) • sigmaY := by
    rw [hamiltonianXI_eq]; simp [neg_smul]
  rw [evolvedStateXI, hH, continuousEvolution_smul_sigmaY, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitaryY_conjTranspose_mulVec,
    ← Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- First position moment `m₁(t) = ⟨X⟩_t = Re ∫ ⟨Ψ(t,k), i ∂_k Ψ(t,k)⟩ dk` in the massless
homogeneous `Y-Y` continuous limit (Section 3, Eq. 290 `eq:m1`). -/
noncomputable def firstMomentYY (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  ∫ k : ℝ, (∑ j : Fin 2, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
    (I * deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k)).re

/-- Second position moment `m₂(t) = ⟨X²⟩_t = ∫ ‖∂_k Ψ(t,k)‖² dk` in the massless homogeneous
`Y-Y` continuous limit (Section 3, Eq. 295 `eq:var_homo`). -/
noncomputable def secondMomentYY (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  ∫ k : ℝ, ∑ j : Fin 2, ‖deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k‖ ^ 2

/-- Position variance `𝕍(t) = m₂(t) - m₁(t)²` in the massless homogeneous `Y-Y` continuous limit
(Section 3, Eq. 295 `eq:var_homo`). -/
noncomputable def varianceYY (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  secondMomentYY μ σ α₁ θ t ψ₀ - firstMomentYY μ σ α₁ θ t ψ₀ ^ 2

private theorem hasDerivAt_gaussianPhase (μ σ a b : ℝ) (c : ℂ) (k : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ gaussianMomentum μ σ u *
        Complex.exp (I * (((a * u + b * u ^ 2 : ℝ) : ℂ))) * c)
      ((-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
        I * ((a : ℂ) + 2 * (b : ℂ) * (k : ℂ))) *
        (gaussianMomentum μ σ k * Complex.exp (I * (((a * k + b * k ^ 2 : ℝ) : ℂ))) * c)) k := by
  set pref : ℂ := (((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * c
  have hrew : (fun u : ℝ ↦ gaussianMomentum μ σ u *
        Complex.exp (I * (((a * u + b * u ^ 2 : ℝ) : ℂ))) * c) =
      fun u : ℝ ↦ pref *
        Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 - I * (u : ℂ) * (μ : ℂ) +
          I * ((a : ℂ) * (u : ℂ) + (b : ℂ) * (u : ℂ) ^ 2)) := by
    ext u
    rw [gaussianMomentum, mul_assoc, mul_comm (Complex.exp _), ← mul_assoc,
      mul_assoc (((((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ))), mul_comm _ c, ← mul_assoc,
      mul_assoc _ (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew]
  have hu : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) k := Complex.ofRealCLM.hasDerivAt
  have hu2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (k : ℂ)) k := by
    have hmul : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (u : ℂ)) (1 * (k : ℂ) + (k : ℂ) * 1) k :=
      hu.mul hu
    convert hmul using 1
    · ext u; ring
    · ring
  have hexp_in : HasDerivAt
      (fun u : ℝ ↦ -((σ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 - I * (u : ℂ) * (μ : ℂ) +
        I * ((a : ℂ) * (u : ℂ) + (b : ℂ) * (u : ℂ) ^ 2))
      (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
        I * ((a : ℂ) + 2 * (b : ℂ) * (k : ℂ))) k := by
    have h1 := hu2.const_mul (-((σ ^ 2 : ℝ) : ℂ))
    have h2 := (hu.const_mul I).mul_const (μ : ℂ)
    have h3 := ((hu.const_mul (a : ℂ)).add (hu2.const_mul (b : ℂ))).const_mul I
    convert (h1.sub h2).add h3 using 1
    push_cast; ring
  have htot := (hexp_in.cexp).const_mul pref
  convert htot using 1
  simp only [pref, gaussianMomentum]
  have hexp :
      Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ)) *
        Complex.exp (I * ((a * k + b * k ^ 2 : ℝ) : ℂ)) =
      Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ) +
        I * ((a : ℂ) * (k : ℂ) + (b : ℂ) * (k : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
          I * ((a : ℂ) + 2 * (b : ℂ) * (k : ℂ))) *
        ((((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ)) *
          Complex.exp (I * ((a * k + b * k ^ 2 : ℝ) : ℂ)) * c)
      = ((((2 * σ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * c) *
        ((Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - I * (k : ℂ) * (μ : ℂ)) *
            Complex.exp (I * ((a * k + b * k ^ 2 : ℝ) : ℂ))) *
          (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
            I * ((a : ℂ) + 2 * (b : ℂ) * (k : ℂ)))) := by ring
    _ = _ := by rw [hexp]

private theorem deriv_evolvedStateYY_coords (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) (k : ℝ) :
    let φp : ℝ → ℂ := fun u ↦ gaussianMomentum μ σ u *
      Complex.exp (I * (((2 * t * α₁ * u + -(t * Real.sin θ) * u ^ 2 : ℝ) : ℂ))) *
        spinorCoordPos ψ₀
    let φm : ℝ → ℂ := fun u ↦ gaussianMomentum μ σ u *
      Complex.exp (I * (((-(2 * t * α₁) * u + (t * Real.sin θ) * u ^ 2 : ℝ) : ℂ))) *
        spinorCoordNeg ψ₀
    let dp : ℂ := (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
      I * (((2 * t * α₁ : ℝ) : ℂ) + 2 * ((-(t * Real.sin θ) : ℝ) : ℂ) * (k : ℂ))) * φp k
    let dm : ℂ := (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
      I * (((-(2 * t * α₁) : ℝ) : ℂ) + 2 * ((t * Real.sin θ : ℝ) : ℂ) * (k : ℂ))) * φm k
    (∀ j : Fin 2, evolvedStateYY μ σ α₁ θ t ψ₀ k j = (unitaryY.mulVec ![φp k, φm k]) j) ∧
    (∀ j : Fin 2, deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k =
      (unitaryY.mulVec ![dp, dm]) j) := by
  intro φp φm dp dm
  have hfun : ∀ u : ℝ, ∀ j : Fin 2,
      evolvedStateYY μ σ α₁ θ t ψ₀ u j = (unitaryY.mulVec ![φp u, φm u]) j := by
    intro u j
    rw [evolvedStateYY_eq]
    congr 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, φp]
      congr 1; congr 1; congr 1; push_cast; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, φm]
      congr 1; congr 1; congr 1; push_cast; ring
  refine ⟨hfun k, fun j ↦ ?_⟩
  have heq : (fun u : ℝ ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) =
      fun u : ℝ ↦ unitaryY j 0 * φp u + unitaryY j 1 * φm u := by
    ext u
    rw [hfun u j]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  have hp := hasDerivAt_gaussianPhase μ σ (2 * t * α₁) (-(t * Real.sin θ)) (spinorCoordPos ψ₀) k
  have hm := hasDerivAt_gaussianPhase μ σ (-(2 * t * α₁)) (t * Real.sin θ) (spinorCoordNeg ψ₀) k
  have hsum : HasDerivAt (fun u : ℝ ↦ unitaryY j 0 * φp u + unitaryY j 1 * φm u)
      (unitaryY j 0 * dp + unitaryY j 1 * dm) k :=
    (hp.const_mul (unitaryY j 0)).add (hm.const_mul (unitaryY j 1))
  rw [hsum.deriv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner_unitaryY_mulVec (v w : Fin 2 → ℂ) :
    ∑ j : Fin 2, star (unitaryY.mulVec v j) * (unitaryY.mulVec w j) =
      ∑ j : Fin 2, star (v j) * w j := by
  have hU : unitaryYᴴ * unitaryY = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp unitaryY_mem_unitaryGroup
  calc ∑ j : Fin 2, star (unitaryY.mulVec v j) * (unitaryY.mulVec w j)
      = dotProduct (star (unitaryY.mulVec v)) (unitaryY.mulVec w) := rfl
    _ = dotProduct (star v ᵥ* unitaryYᴴ) (unitaryY.mulVec w) := by rw [Matrix.star_mulVec]
    _ = dotProduct (star v) ((unitaryYᴴ * unitaryY).mulVec w) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = ∑ j : Fin 2, star (v j) * w j := by rw [hU, Matrix.one_mulVec]; rfl

private theorem re_I_mul_lin_mul_ofReal (a b c : ℝ) :
    (I * (((a : ℂ) + I * (b : ℂ)) * (c : ℂ))).re = -b * c := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Exact first position moment in the massless homogeneous `Y-Y` continuous limit
(Section 3, Eq. 290 `eq:m1`):
`m₁(t) = μ + 4 t α₁ Im(ψ_+⁰ conj(ψ_-⁰))`. -/
theorem firstMomentYY_eq {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    firstMomentYY μ σ α₁ θ t ψ₀ = μ + 4 * t * α₁ * (ψ₀ 0 * star (ψ₀ 1)).im := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < 2 * σ ^ 2 := by positivity
  have hcp_add : ‖spinorCoordPos ψ₀‖ ^ 2 + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
    rw [spinorCoord_norm_sq_add, hψ]
  have hcp_sub := spinorCoord_norm_sq_sub ψ₀
  have hint_rew : (fun k : ℝ ↦ (∑ j : Fin 2, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
        (I * deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k)).re) =
      fun k : ℝ ↦
        (Real.sqrt (2 * σ ^ 2 / Real.pi) *
          (μ + 2 * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2))) *
          Real.exp (-(2 * σ ^ 2) * k ^ 2) +
        (Real.sqrt (2 * σ ^ 2 / Real.pi) *
          (2 * t * Real.sin θ * (‖spinorCoordPos ψ₀‖ ^ 2 - ‖spinorCoordNeg ψ₀‖ ^ 2))) *
          (k * Real.exp (-(2 * σ ^ 2) * k ^ 2)) := by
    ext k
    obtain ⟨hval, hder⟩ := deriv_evolvedStateYY_coords μ σ α₁ θ t ψ₀ k
    have hmul : ∑ j : Fin 2, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
        (I * deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k) =
        I * ∑ j : Fin 2, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
          deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    have hsum_eq : ∑ j : Fin 2, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
        deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k =
        star (gaussianMomentum μ σ k *
            Complex.exp (I * (((2 * t * α₁ * k + -(t * Real.sin θ) * k ^ 2 : ℝ) : ℂ))) *
            spinorCoordPos ψ₀) *
          ((-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
            I * (((2 * t * α₁ : ℝ) : ℂ) + 2 * ((-(t * Real.sin θ) : ℝ) : ℂ) * (k : ℂ))) *
            (gaussianMomentum μ σ k *
              Complex.exp (I * (((2 * t * α₁ * k + -(t * Real.sin θ) * k ^ 2 : ℝ) : ℂ))) *
              spinorCoordPos ψ₀)) +
        star (gaussianMomentum μ σ k *
            Complex.exp (I * (((-(2 * t * α₁) * k + (t * Real.sin θ) * k ^ 2 : ℝ) : ℂ))) *
            spinorCoordNeg ψ₀) *
          ((-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
            I * (((-(2 * t * α₁) : ℝ) : ℂ) + 2 * ((t * Real.sin θ : ℝ) : ℂ) * (k : ℂ))) *
            (gaussianMomentum μ σ k *
              Complex.exp (I * (((-(2 * t * α₁) * k + (t * Real.sin θ) * k ^ 2 : ℝ) : ℂ))) *
              spinorCoordNeg ψ₀)) := by
      have h1 : ∀ j, star (evolvedStateYY μ σ α₁ θ t ψ₀ k j) *
          deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k =
          star (unitaryY.mulVec _ j) * unitaryY.mulVec _ j := fun j ↦ by rw [hval j, hder j]
      simp_rw [h1]
      rw [inner_unitaryY_mulVec, Fin.sum_univ_two]
      rfl
    rw [hsum_eq]
    have hstar_mul : ∀ (w z : ℂ), star z * (w * z) = w * ((‖z‖ ^ 2 : ℝ) : ℂ) := fun w z ↦ by
      have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star z * (w * z) = w * (star z * z) := by ring
        _ = w * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz]
    rw [hstar_mul, hstar_mul, mul_add, Complex.add_re]
    have hfp : (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
        I * (((2 * t * α₁ : ℝ) : ℂ) + 2 * ((-(t * Real.sin θ) : ℝ) : ℂ) * (k : ℂ))) =
        (((-2 * σ ^ 2 * k : ℝ) : ℂ) +
          I * (((2 * t * α₁ - 2 * t * Real.sin θ * k - μ : ℝ) : ℂ))) := by
      push_cast; ring
    have hfm : (-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
        I * (((-(2 * t * α₁) : ℝ) : ℂ) + 2 * ((t * Real.sin θ : ℝ) : ℂ) * (k : ℂ))) =
        (((-2 * σ ^ 2 * k : ℝ) : ℂ) +
          I * (((-2 * t * α₁ + 2 * t * Real.sin θ * k - μ : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hfp, hfm, re_I_mul_lin_mul_ofReal, re_I_mul_lin_mul_ofReal]
    have hnorm_phase : ∀ r : ℝ, ‖Complex.exp (I * (r : ℂ))‖ = 1 := fun r ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, mul_pow, hnorm_phase, mul_one, norm_sq_gaussianMomentum hσ k]
    have hexp_eq : Real.exp (-2 * σ ^ 2 * k ^ 2) = Real.exp (-(2 * σ ^ 2) * k ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    linear_combination
      Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.exp (-(2 * σ ^ 2) * k ^ 2) * μ * hcp_add
  rw [firstMomentYY, hint_rew,
    MeasureTheory.integral_add ((integrable_exp_neg_mul_sq hb).const_mul _)
      ((integrable_mul_exp_neg_mul_sq hb).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_gaussian, integral_mul_exp_neg_mul_sq_eq_zero hb, mul_zero, add_zero]
  have hprod : Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (2 * σ ^ 2 / Real.pi) * (Real.pi / (2 * σ ^ 2)) = 1 := by
      field_simp [ne_of_gt hpi, ne_of_gt hσ]
    rw [h1, Real.sqrt_one]
  calc Real.sqrt (2 * σ ^ 2 / Real.pi) *
          (μ + 2 * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2)) *
          Real.sqrt (Real.pi / (2 * σ ^ 2))
      = (Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2))) *
          (μ + 2 * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2)) := by ring
    _ = μ + 4 * t * α₁ * (ψ₀ 0 * star (ψ₀ 1)).im := by rw [hprod, one_mul, hcp_sub]; ring

/-- Exact position variance in the massless homogeneous `Y-Y` continuous limit
(Section 3, Eq. 295 `eq:var_homo`):
`𝕍(t) = σ² + (sin²θ / σ²) t² + 4 α₁² (1 - 4 Im(ψ_+⁰ conj(ψ_-⁰))²) t²`. -/
theorem varianceYY_eq {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    varianceYY μ σ α₁ θ t ψ₀ =
      σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 +
        4 * α₁ ^ 2 * (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) * t ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < 2 * σ ^ 2 := by positivity
  have hcp_add : ‖spinorCoordPos ψ₀‖ ^ 2 + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
    rw [spinorCoord_norm_sq_add, hψ]
  have hcp_sub := spinorCoord_norm_sq_sub ψ₀
  have hsec_rew : (fun k : ℝ ↦
        ∑ j : Fin 2, ‖deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k‖ ^ 2) =
      fun k : ℝ ↦
        (Real.sqrt (2 * σ ^ 2 / Real.pi) *
          (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
            4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2))) *
          Real.exp (-(2 * σ ^ 2) * k ^ 2) +
        (Real.sqrt (2 * σ ^ 2 / Real.pi) *
          (4 * μ * t * Real.sin θ * (‖spinorCoordPos ψ₀‖ ^ 2 - ‖spinorCoordNeg ψ₀‖ ^ 2) -
            8 * t ^ 2 * α₁ * Real.sin θ)) *
          (k * Real.exp (-(2 * σ ^ 2) * k ^ 2)) +
        (Real.sqrt (2 * σ ^ 2 / Real.pi) * (4 * σ ^ 4 + 4 * t ^ 2 * Real.sin θ ^ 2)) *
          (k ^ 2 * Real.exp (-(2 * σ ^ 2) * k ^ 2)) := by
    ext k
    obtain ⟨_, hder⟩ := deriv_evolvedStateYY_coords μ σ α₁ θ t ψ₀ k
    have hnorm_sum : ∑ j : Fin 2, ‖deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k‖ ^ 2 =
        (∑ j : Fin 2, star (deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k) *
          deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq_re_mul_conj, mul_comm]
    rw [hnorm_sum]
    have h1 : ∀ j, star (deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k) *
        deriv (fun u ↦ evolvedStateYY μ σ α₁ θ t ψ₀ u j) k =
        star (unitaryY.mulVec _ j) * unitaryY.mulVec _ j := fun j ↦ by rw [hder j]
    simp_rw [h1]
    rw [inner_unitaryY_mulVec, Fin.sum_univ_two, Complex.add_re]
    have hre_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [mul_comm, norm_sq_eq_re_mul_conj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hre_sq, norm_mul, mul_pow]
    have hnorm_phase : ∀ r : ℝ, ‖Complex.exp (I * (r : ℂ))‖ = 1 := fun r ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnorm_lin : ∀ (a b : ℝ),
        ‖(-2 * ((σ ^ 2 : ℝ) : ℂ) * (k : ℂ) - I * (μ : ℂ) +
          I * ((a : ℂ) + 2 * (b : ℂ) * (k : ℂ)))‖ ^ 2 =
          4 * σ ^ 4 * k ^ 2 + (a + 2 * b * k - μ) ^ 2 := by
      intro a b
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    simp only [hnorm_phase, norm_sq_gaussianMomentum hσ k, hnorm_lin]
    have hexp_eq : Real.exp (-2 * σ ^ 2 * k ^ 2) = Real.exp (-(2 * σ ^ 2) * k ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    linear_combination
      Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.exp (-(2 * σ ^ 2) * k ^ 2) *
        (4 * σ ^ 4 * k ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2 * k ^ 2 + μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 -
          8 * t ^ 2 * α₁ * Real.sin θ * k) * hcp_add
  have hint0 : Integrable (fun k : ℝ ↦
      (Real.sqrt (2 * σ ^ 2 / Real.pi) *
        (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
          4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2))) *
        Real.exp (-(2 * σ ^ 2) * k ^ 2)) := (integrable_exp_neg_mul_sq hb).const_mul _
  have hint1 : Integrable (fun k : ℝ ↦
      (Real.sqrt (2 * σ ^ 2 / Real.pi) *
        (4 * μ * t * Real.sin θ * (‖spinorCoordPos ψ₀‖ ^ 2 - ‖spinorCoordNeg ψ₀‖ ^ 2) -
          8 * t ^ 2 * α₁ * Real.sin θ)) *
        (k * Real.exp (-(2 * σ ^ 2) * k ^ 2))) := (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have hint01 : Integrable (fun k : ℝ ↦
      (Real.sqrt (2 * σ ^ 2 / Real.pi) *
        (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
          4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2))) *
        Real.exp (-(2 * σ ^ 2) * k ^ 2) +
      (Real.sqrt (2 * σ ^ 2 / Real.pi) *
        (4 * μ * t * Real.sin θ * (‖spinorCoordPos ψ₀‖ ^ 2 - ‖spinorCoordNeg ψ₀‖ ^ 2) -
          8 * t ^ 2 * α₁ * Real.sin θ)) *
        (k * Real.exp (-(2 * σ ^ 2) * k ^ 2))) := hint0.add hint1
  have hint2 : Integrable (fun k : ℝ ↦
      (Real.sqrt (2 * σ ^ 2 / Real.pi) * (4 * σ ^ 4 + 4 * t ^ 2 * Real.sin θ ^ 2)) *
        (k ^ 2 * Real.exp (-(2 * σ ^ 2) * k ^ 2))) :=
    (integrable_sq_mul_exp_neg_mul_sq hb).const_mul _
  have hprod : Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (2 * σ ^ 2 / Real.pi) * (Real.pi / (2 * σ ^ 2)) = 1 := by
      field_simp [ne_of_gt hpi, ne_of_gt hσ]
    rw [h1, Real.sqrt_one]
  have hm2 : secondMomentYY μ σ α₁ θ t ψ₀ =
      μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 + 8 * μ * t * α₁ * (ψ₀ 0 * star (ψ₀ 1)).im +
        σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 := by
    rw [secondMomentYY, hsec_rew, MeasureTheory.integral_add hint01 hint2,
      MeasureTheory.integral_add hint0 hint1, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_gaussian, integral_mul_exp_neg_mul_sq_eq_zero hb,
      integral_sq_mul_exp_neg_mul_sq_eq hb, mul_zero, add_zero]
    have ht0 : Real.sqrt (2 * σ ^ 2 / Real.pi) *
        (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
          4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2)) *
        Real.sqrt (Real.pi / (2 * σ ^ 2)) =
        μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 + 8 * μ * t * α₁ * (ψ₀ 0 * star (ψ₀ 1)).im := by
      calc Real.sqrt (2 * σ ^ 2 / Real.pi) *
              (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
                4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2)) *
              Real.sqrt (Real.pi / (2 * σ ^ 2))
          = (Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2))) *
              (μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 +
                4 * μ * t * α₁ * (‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2)) := by ring
        _ = μ ^ 2 + 4 * t ^ 2 * α₁ ^ 2 + 8 * μ * t * α₁ * (ψ₀ 0 * star (ψ₀ 1)).im := by
            rw [hprod, one_mul, hcp_sub]; ring
    have ht2 : Real.sqrt (2 * σ ^ 2 / Real.pi) * (4 * σ ^ 4 + 4 * t ^ 2 * Real.sin θ ^ 2) *
        (1 / (2 * (2 * σ ^ 2)) * Real.sqrt (Real.pi / (2 * σ ^ 2))) =
        σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 := by
      calc Real.sqrt (2 * σ ^ 2 / Real.pi) * (4 * σ ^ 4 + 4 * t ^ 2 * Real.sin θ ^ 2) *
              (1 / (2 * (2 * σ ^ 2)) * Real.sqrt (Real.pi / (2 * σ ^ 2)))
          = (Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.sqrt (Real.pi / (2 * σ ^ 2))) *
              ((4 * σ ^ 4 + 4 * t ^ 2 * Real.sin θ ^ 2) / (4 * σ ^ 2)) := by ring
        _ = σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 := by
            rw [hprod, one_mul]; field_simp [ne_of_gt hσ]
    rw [ht0, ht2]
    ring
  rw [varianceYY, hm2, firstMomentYY_eq hσ hψ]
  ring

/-- For an initial `σ_y` eigenstate `(1/√2)(1, i)ᵀ`, the `α₁`-dependent variance term vanishes
identically, leaving purely twist-induced spreading `σ² + (sin²θ / σ²) t²` (Section 3, line 300).
-/
theorem varianceYY_eigenstateYPos {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) :
    varianceYY μ σ α₁ θ t eigenstateYPos = σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 := by
  rw [varianceYY_eq hσ isUnitSpinor_eigenstateYPos, im_spinor_eigenstateYPos]
  ring

/-- For an initial `σ_y` eigenstate `(1/√2)(1, -i)ᵀ`, the `α₁`-dependent variance term vanishes
identically, leaving purely twist-induced spreading `σ² + (sin²θ / σ²) t²` (Section 3, line 300).
-/
theorem varianceYY_eigenstateYNeg {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) :
    varianceYY μ σ α₁ θ t eigenstateYNeg = σ ^ 2 + (Real.sin θ ^ 2 / σ ^ 2) * t ^ 2 := by
  rw [varianceYY_eq hσ isUnitSpinor_eigenstateYNeg, im_spinor_eigenstateYNeg]
  ring

end Papers.arxiv_2212_13859
