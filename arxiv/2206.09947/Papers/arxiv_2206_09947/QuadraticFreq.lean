module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Biquadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Characteristic Frequencies and Determinant for Real-Quadratic Volterra Polynomials

Formalization of the hyperbolic and trigonometric characteristic frequencies `\eqref{E:omegaq}`,
auxiliary quantities `\eqref{E:Omega}`, and $2 \times 2$ determinant `\eqref{E:bigeqn}` in
Section 3 of Thomas Ransford and Nathan Walsh, *Norms of polynomials of
the Volterra operator* (`arXiv:2206.09947v2`, `manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.volterraQuadHyperbolicFreq`,
  `Papers.arxiv_2206_09947.volterraQuadHyperbolicFreq_def`,
  `Papers.arxiv_2206_09947.volterraQuadHyperbolicFreq_apply`,
  `Papers.arxiv_2206_09947.volterraQuadHyperbolicFreq_pos`,
  `Papers.arxiv_2206_09947.volterraQuadHyperbolicFreq_eq_iff`,
  `Papers.arxiv_2206_09947.volterraQuadTrigFreq`,
  `Papers.arxiv_2206_09947.volterraQuadTrigFreq_def`,
  `Papers.arxiv_2206_09947.volterraQuadTrigFreq_apply`,
  `Papers.arxiv_2206_09947.volterraQuadTrigFreq_pos`,
  `Papers.arxiv_2206_09947.volterraQuadTrigFreq_eq_iff`.
- `Papers.arxiv_2206_09947.volterraQuadOmega0`,
  `Papers.arxiv_2206_09947.volterraQuadOmega1`,
  `Papers.arxiv_2206_09947.volterraQuadOmega2`,
  `Papers.arxiv_2206_09947.volterraQuadOmega3`.
- `Papers.arxiv_2206_09947.volterraQuadDet`,
  `Papers.arxiv_2206_09947.volterraQuadDet_def`,
  `Papers.arxiv_2206_09947.volterraQuadDet_apply`,
  `Papers.arxiv_2206_09947.volterraQuadDet_zero_zero`,
  `Papers.arxiv_2206_09947.volterraQuadDet_zero_zero_eq_zero_iff`.

## Source correspondence

- `manuscript2.tex`, Section 3:
  `\eqref{E:omegaq}`, `\eqref{E:Omega}`, `\eqref{E:bigeqn}`, and lines 524–536.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09947

section CharacteristicEquation

/-- Positive hyperbolic frequency $\omega_1 > 0$ solving
$\delta \omega_1^4 + (\sigma^2 - 2\tau) \omega_1^2 - 1 = 0$ for $\delta > 0$. -/
noncomputable def volterraQuadHyperbolicFreq (σ τ δ : ℝ) : ℝ :=
  ODE.biquadraticHyperbolicRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ)

/-- Defining formula for `volterraQuadHyperbolicFreq`. -/
theorem volterraQuadHyperbolicFreq_def : volterraQuadHyperbolicFreq = fun σ τ δ ↦
    ODE.biquadraticHyperbolicRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadHyperbolicFreq`. -/
@[grind =] theorem volterraQuadHyperbolicFreq_apply (σ τ δ : ℝ) :
    volterraQuadHyperbolicFreq σ τ δ =
      ODE.biquadraticHyperbolicRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) := by rfl

/-- Positive trigonometric frequency $\omega_2 > 0$ solving
$\delta \omega_2^4 - (\sigma^2 - 2\tau) \omega_2^2 - 1 = 0$ for $\delta > 0$. -/
noncomputable def volterraQuadTrigFreq (σ τ δ : ℝ) : ℝ :=
  ODE.biquadraticTrigRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ)

/-- Defining formula for `volterraQuadTrigFreq`. -/
theorem volterraQuadTrigFreq_def : volterraQuadTrigFreq = fun σ τ δ ↦
    ODE.biquadraticTrigRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadTrigFreq`. -/
@[grind =] theorem volterraQuadTrigFreq_apply (σ τ δ : ℝ) : volterraQuadTrigFreq σ τ δ =
    ODE.biquadraticTrigRate ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) := by rfl

private lemma neg_one_div_neg {δ : ℝ} (hδ : 0 < δ) : -1 / δ < 0 := by
  rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hδ)

/-- For $\delta > 0$, `volterraQuadHyperbolicFreq σ τ δ` is strictly positive. -/
theorem volterraQuadHyperbolicFreq_pos {σ τ δ : ℝ} (hδ : 0 < δ) :
    0 < volterraQuadHyperbolicFreq σ τ δ :=
  ODE.biquadraticHyperbolicRate_pos (neg_one_div_neg hδ)

/-- For $\delta > 0$, `volterraQuadTrigFreq σ τ δ` is strictly positive. -/
theorem volterraQuadTrigFreq_pos {σ τ δ : ℝ} (hδ : 0 < δ) :
    0 < volterraQuadTrigFreq σ τ δ :=
  ODE.biquadraticTrigRate_pos (neg_one_div_neg hδ)

/-- First Vieta identity for the quadratic characteristic frequencies when $\delta > 0$:
$\delta (\omega_2^2 - \omega_1^2) = \sigma^2 - 2\tau$. -/
theorem volterraQuadTrigFreq_sq_sub_hyperbolicFreq_sq {σ τ δ : ℝ} (hδ : 0 < δ) :
    δ * (volterraQuadTrigFreq σ τ δ ^ 2 - volterraQuadHyperbolicFreq σ τ δ ^ 2) =
      σ ^ 2 - 2 * τ := by
  rw [volterraQuadTrigFreq_apply, volterraQuadHyperbolicFreq_apply,
    ODE.biquadraticTrigRate_sq_sub_hyperbolicRate_sq (neg_one_div_neg hδ)]
  field_simp [hδ.ne']

/-- Second Vieta identity for the quadratic characteristic frequencies when $\delta > 0$:
$\delta \omega_1^2 \omega_2^2 = 1$. -/
theorem volterraQuadHyperbolicFreq_sq_mul_trigFreq_sq {σ τ δ : ℝ} (hδ : 0 < δ) :
    δ * (volterraQuadHyperbolicFreq σ τ δ ^ 2 * volterraQuadTrigFreq σ τ δ ^ 2) = 1 := by
  rw [volterraQuadHyperbolicFreq_apply, volterraQuadTrigFreq_apply,
    ODE.biquadraticHyperbolicRate_sq_mul_trigRate_sq (neg_one_div_neg hδ)]
  field_simp [hδ.ne']

/-- Uniqueness characterization of `volterraQuadHyperbolicFreq σ τ δ` among positive reals for
$\delta > 0$: $\omega = \omega_1$ iff $\delta \omega^4 + (\sigma^2 - 2\tau)\omega^2 - 1 = 0$. -/
theorem volterraQuadHyperbolicFreq_eq_iff {σ τ δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    ω = volterraQuadHyperbolicFreq σ τ δ ↔
      δ * ω ^ 4 + (σ ^ 2 - 2 * τ) * ω ^ 2 - 1 = 0 := by
  set ω₁ := volterraQuadHyperbolicFreq σ τ δ
  set ω₂ := volterraQuadTrigFreq σ τ δ
  have h1 := volterraQuadTrigFreq_sq_sub_hyperbolicFreq_sq (σ := σ) (τ := τ) hδ
  have h2 := volterraQuadHyperbolicFreq_sq_mul_trigFreq_sq (σ := σ) (τ := τ) hδ
  have hfac : δ * ω ^ 4 + (σ ^ 2 - 2 * τ) * ω ^ 2 - 1 =
      δ * ((ω ^ 2 - ω₁ ^ 2) * (ω ^ 2 + ω₂ ^ 2)) := by rw [← h1, ← h2]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  refine ⟨fun h ↦ h ▸ Or.inr (Or.inl (sub_self _)), fun h ↦ ?_⟩
  rcases h with h0 | hsq | hpos
  · exact absurd h0 hδ.ne'
  · have hω₁ := volterraQuadHyperbolicFreq_pos (σ := σ) (τ := τ) hδ
    have hsq' : ω ^ 2 = ω₁ ^ 2 := sub_eq_zero.mp hsq; nlinarith
  · exact absurd hpos (add_pos (sq_pos_of_pos hω)
      (sq_pos_of_pos (volterraQuadTrigFreq_pos hδ))).ne'

/-- Uniqueness characterization of `volterraQuadTrigFreq σ τ δ` among positive reals for
$\delta > 0$: $\omega = \omega_2$ iff $\delta \omega^4 - (\sigma^2 - 2\tau)\omega^2 - 1 = 0$. -/
theorem volterraQuadTrigFreq_eq_iff {σ τ δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    ω = volterraQuadTrigFreq σ τ δ ↔
      δ * ω ^ 4 - (σ ^ 2 - 2 * τ) * ω ^ 2 - 1 = 0 := by
  set ω₁ := volterraQuadHyperbolicFreq σ τ δ
  set ω₂ := volterraQuadTrigFreq σ τ δ
  have h1 := volterraQuadTrigFreq_sq_sub_hyperbolicFreq_sq (σ := σ) (τ := τ) hδ
  have h2 := volterraQuadHyperbolicFreq_sq_mul_trigFreq_sq (σ := σ) (τ := τ) hδ
  have hfac : δ * ω ^ 4 - (σ ^ 2 - 2 * τ) * ω ^ 2 - 1 =
      δ * ((ω ^ 2 - ω₂ ^ 2) * (ω ^ 2 + ω₁ ^ 2)) := by rw [← h1, ← h2]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  refine ⟨fun h ↦ h ▸ Or.inr (Or.inl (sub_self _)), fun h ↦ ?_⟩
  rcases h with h0 | hsq | hpos
  · exact absurd h0 hδ.ne'
  · have hω₂ := volterraQuadTrigFreq_pos (σ := σ) (τ := τ) hδ
    have hsq' : ω ^ 2 = ω₂ ^ 2 := sub_eq_zero.mp hsq; nlinarith
  · exact absurd hpos (add_pos (sq_pos_of_pos hω)
      (sq_pos_of_pos (volterraQuadHyperbolicFreq_pos hδ))).ne'

/-- At $\sigma = \tau = 0$ and $\delta > 0$, `volterraQuadHyperbolicFreq 0 0 δ = δ ^ (-1 / 4)`. -/
theorem volterraQuadHyperbolicFreq_zero_zero {δ : ℝ} (hδ : 0 < δ) :
    volterraQuadHyperbolicFreq 0 0 δ = δ ^ (-(1 / 4 : ℝ)) := by
  refine ((volterraQuadHyperbolicFreq_eq_iff hδ (Real.rpow_pos_of_pos hδ _)).2 ?_).symm
  have hpow : (δ ^ (-(1 / 4 : ℝ))) ^ 4 = δ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num [Real.rpow_neg_one]
  rw [hpow]; norm_num [mul_inv_cancel₀ hδ.ne']

/-- At $\sigma = \tau = 0$ and $\delta > 0$, `volterraQuadTrigFreq 0 0 δ = δ ^ (-1 / 4)`. -/
theorem volterraQuadTrigFreq_zero_zero {δ : ℝ} (hδ : 0 < δ) :
    volterraQuadTrigFreq 0 0 δ = δ ^ (-(1 / 4 : ℝ)) := by
  refine ((volterraQuadTrigFreq_eq_iff hδ (Real.rpow_pos_of_pos hδ _)).2 ?_).symm
  have hpow : (δ ^ (-(1 / 4 : ℝ))) ^ 4 = δ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num [Real.rpow_neg_one]
  rw [hpow]; norm_num [mul_inv_cancel₀ hδ.ne']

/-- Auxiliary quantity $\Omega_0(\sigma, \tau, \delta) = \cosh\omega_1 - \cos\omega_2$. -/
noncomputable def volterraQuadOmega0 (σ τ δ : ℝ) : ℝ :=
  Real.cosh (volterraQuadHyperbolicFreq σ τ δ) - Real.cos (volterraQuadTrigFreq σ τ δ)

/-- Defining formula for `volterraQuadOmega0`. -/
theorem volterraQuadOmega0_def : volterraQuadOmega0 = fun σ τ δ ↦
    Real.cosh (volterraQuadHyperbolicFreq σ τ δ) - Real.cos (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadOmega0`. -/
@[simp, grind =] theorem volterraQuadOmega0_apply (σ τ δ : ℝ) : volterraQuadOmega0 σ τ δ =
    Real.cosh (volterraQuadHyperbolicFreq σ τ δ) - Real.cos (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Auxiliary quantity
$\Omega_1(\sigma, \tau, \delta) = \omega_1 \sinh\omega_1 + \omega_2 \sin\omega_2$. -/
noncomputable def volterraQuadOmega1 (σ τ δ : ℝ) : ℝ :=
  volterraQuadHyperbolicFreq σ τ δ * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) +
    volterraQuadTrigFreq σ τ δ * Real.sin (volterraQuadTrigFreq σ τ δ)

/-- Defining formula for `volterraQuadOmega1`. -/
theorem volterraQuadOmega1_def : volterraQuadOmega1 = fun σ τ δ ↦
    volterraQuadHyperbolicFreq σ τ δ * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) +
      volterraQuadTrigFreq σ τ δ * Real.sin (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadOmega1`. -/
@[simp, grind =] theorem volterraQuadOmega1_apply (σ τ δ : ℝ) : volterraQuadOmega1 σ τ δ =
    volterraQuadHyperbolicFreq σ τ δ * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) +
      volterraQuadTrigFreq σ τ δ * Real.sin (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Auxiliary quantity
$\Omega_2(\sigma, \tau, \delta) = \omega_1^2 \cosh\omega_1 + \omega_2^2 \cos\omega_2$. -/
noncomputable def volterraQuadOmega2 (σ τ δ : ℝ) : ℝ :=
  volterraQuadHyperbolicFreq σ τ δ ^ 2 * Real.cosh (volterraQuadHyperbolicFreq σ τ δ) +
    volterraQuadTrigFreq σ τ δ ^ 2 * Real.cos (volterraQuadTrigFreq σ τ δ)

/-- Defining formula for `volterraQuadOmega2`. -/
theorem volterraQuadOmega2_def : volterraQuadOmega2 = fun σ τ δ ↦
    volterraQuadHyperbolicFreq σ τ δ ^ 2 * Real.cosh (volterraQuadHyperbolicFreq σ τ δ) +
      volterraQuadTrigFreq σ τ δ ^ 2 * Real.cos (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadOmega2`. -/
@[simp, grind =] theorem volterraQuadOmega2_apply (σ τ δ : ℝ) : volterraQuadOmega2 σ τ δ =
    volterraQuadHyperbolicFreq σ τ δ ^ 2 * Real.cosh (volterraQuadHyperbolicFreq σ τ δ) +
      volterraQuadTrigFreq σ τ δ ^ 2 * Real.cos (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Auxiliary quantity
$\Omega_3(\sigma, \tau, \delta) = \omega_1^3 \sinh\omega_1 - \omega_2^3 \sin\omega_2$. -/
noncomputable def volterraQuadOmega3 (σ τ δ : ℝ) : ℝ :=
  volterraQuadHyperbolicFreq σ τ δ ^ 3 * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) -
    volterraQuadTrigFreq σ τ δ ^ 3 * Real.sin (volterraQuadTrigFreq σ τ δ)

/-- Defining formula for `volterraQuadOmega3`. -/
theorem volterraQuadOmega3_def : volterraQuadOmega3 = fun σ τ δ ↦
    volterraQuadHyperbolicFreq σ τ δ ^ 3 * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) -
      volterraQuadTrigFreq σ τ δ ^ 3 * Real.sin (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadOmega3`. -/
@[simp, grind =] theorem volterraQuadOmega3_apply (σ τ δ : ℝ) : volterraQuadOmega3 σ τ δ =
    volterraQuadHyperbolicFreq σ τ δ ^ 3 * Real.sinh (volterraQuadHyperbolicFreq σ τ δ) -
      volterraQuadTrigFreq σ τ δ ^ 3 * Real.sin (volterraQuadTrigFreq σ τ δ) := by rfl

/-- Characteristic $2 \times 2$ determinant governing the eigenvalues $\tau^2 + \delta$
($\delta > 0$) of $(V^2 + \sigma V + \tau I)^*(V^2 + \sigma V + \tau I)$. -/
noncomputable def volterraQuadDet (σ τ δ : ℝ) : ℝ :=
  (τ * volterraQuadOmega0 σ τ δ + σ * τ * volterraQuadOmega1 σ τ δ -
      δ * volterraQuadOmega2 σ τ δ) *
    ((τ - σ ^ 2) * volterraQuadOmega0 σ τ δ - σ * (σ ^ 2 - 2 * τ) * volterraQuadOmega1 σ τ δ -
      δ * volterraQuadOmega2 σ τ δ - σ * δ * volterraQuadOmega3 σ τ δ) -
  (σ * τ * volterraQuadOmega0 σ τ δ + (σ ^ 2 * τ - 2 * τ ^ 2 - δ) * volterraQuadOmega1 σ τ δ +
      τ * δ * volterraQuadOmega3 σ τ δ) *
    (-σ * volterraQuadOmega0 σ τ δ + (τ - σ ^ 2) * volterraQuadOmega1 σ τ δ -
      δ * volterraQuadOmega3 σ τ δ)

/-- Defining formula for `volterraQuadDet`. -/
theorem volterraQuadDet_def :
    volterraQuadDet = fun σ τ δ ↦
      (τ * volterraQuadOmega0 σ τ δ + σ * τ * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega2 σ τ δ) *
        ((τ - σ ^ 2) * volterraQuadOmega0 σ τ δ - σ * (σ ^ 2 - 2 * τ) * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega2 σ τ δ - σ * δ * volterraQuadOmega3 σ τ δ) -
      (σ * τ * volterraQuadOmega0 σ τ δ + (σ ^ 2 * τ - 2 * τ ^ 2 - δ) * volterraQuadOmega1 σ τ δ +
          τ * δ * volterraQuadOmega3 σ τ δ) *
        (-σ * volterraQuadOmega0 σ τ δ + (τ - σ ^ 2) * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega3 σ τ δ) := by rfl

/-- Pointwise evaluation formula for `volterraQuadDet`. -/
@[simp, grind =]
theorem volterraQuadDet_apply (σ τ δ : ℝ) :
    volterraQuadDet σ τ δ =
      (τ * volterraQuadOmega0 σ τ δ + σ * τ * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega2 σ τ δ) *
        ((τ - σ ^ 2) * volterraQuadOmega0 σ τ δ - σ * (σ ^ 2 - 2 * τ) * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega2 σ τ δ - σ * δ * volterraQuadOmega3 σ τ δ) -
      (σ * τ * volterraQuadOmega0 σ τ δ + (σ ^ 2 * τ - 2 * τ ^ 2 - δ) * volterraQuadOmega1 σ τ δ +
          τ * δ * volterraQuadOmega3 σ τ δ) *
        (-σ * volterraQuadOmega0 σ τ δ + (τ - σ ^ 2) * volterraQuadOmega1 σ τ δ -
          δ * volterraQuadOmega3 σ τ δ) := by rfl

/-- Specialization of `volterraQuadDet` at $\sigma = \tau = 0$ for $\delta > 0$:
`volterraQuadDet 0 0 δ = 2 * δ * (1 + cosh (δ ^ (-1 / 4)) * cos (δ ^ (-1 / 4)))`. -/
theorem volterraQuadDet_zero_zero {δ : ℝ} (hδ : 0 < δ) :
    volterraQuadDet 0 0 δ =
      2 * δ * (1 + Real.cosh (δ ^ (-(1 / 4 : ℝ))) * Real.cos (δ ^ (-(1 / 4 : ℝ)))) := by
  set γ : ℝ := δ ^ (-(1 / 4 : ℝ))
  have h1 := volterraQuadHyperbolicFreq_zero_zero hδ
  have h2 := volterraQuadTrigFreq_zero_zero hδ
  have hγ4 : γ ^ 4 = δ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num [Real.rpow_neg_one]
  have hdet : volterraQuadDet 0 0 δ =
      δ ^ 2 * (volterraQuadOmega2 0 0 δ ^ 2 -
        volterraQuadOmega1 0 0 δ * volterraQuadOmega3 0 0 δ) := by rw [volterraQuadDet_apply]; ring
  rw [hdet, volterraQuadOmega1_apply, volterraQuadOmega2_apply, volterraQuadOmega3_apply, h1, h2]
  have halg : (γ ^ 2 * Real.cosh γ + γ ^ 2 * Real.cos γ) ^ 2 -
      (γ * Real.sinh γ + γ * Real.sin γ) * (γ ^ 3 * Real.sinh γ - γ ^ 3 * Real.sin γ) =
      γ ^ 4 * ((Real.cosh γ ^ 2 - Real.sinh γ ^ 2) + (Real.cos γ ^ 2 + Real.sin γ ^ 2) +
        2 * Real.cosh γ * Real.cos γ) := by ring
  rw [halg, Real.cosh_sq_sub_sinh_sq γ, Real.cos_sq_add_sin_sq γ, hγ4]
  field_simp [hδ.ne']; ring

/-- Equivalence `volterraQuadDet 0 0 δ = 0 ↔ cosh (δ ^ (-1 / 4)) * cos (δ ^ (-1 / 4)) = -1` for
$\delta > 0$. -/
theorem volterraQuadDet_zero_zero_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) :
    volterraQuadDet 0 0 δ = 0 ↔
      Real.cosh (δ ^ (-(1 / 4 : ℝ))) * Real.cos (δ ^ (-(1 / 4 : ℝ))) = -1 := by
  rw [volterraQuadDet_zero_zero hδ, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ by linarith) (fun h1 ↦ by linarith),
    fun h ↦ Or.inr (by linarith)⟩

end CharacteristicEquation

end Papers.arxiv_2206_09947

end
