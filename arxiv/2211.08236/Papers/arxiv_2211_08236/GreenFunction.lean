module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# N-Sphere Laplacian Green Function, Radial Force, and Gauss's Law Flux

Formalizes the polar-angle radial Laplacian, surface area Gamma formula, homogeneous and
inhomogeneous radial primitives, Laplacian Green function $G(\widehat{r}, \widehat{s}, N)$,
repulsive radial force $F(\theta, N)$, and Gauss's law field-line flux $\Phi(\theta, R, N)$
on an $N$-sphere of radius $R > 0$ from Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Section "N-Sphere Laplacian Green
Function").

## Main declarations

* `nsphereRadialLaplacian`, `smallAngleRadialLaplacian`: polar-angle radial Laplacian on an
  $N$-sphere of radius $R$ and its small-angle asymptotic operator.
* `unitSphereArea_succ_eq_gamma`: surface area $A_N = 2\pi^{(N+1)/2} / \Gamma((N+1)/2)$ of
  the unit $N$-sphere in $\mathbb{R}^{N+1}$, bridged to `Metric.unitSphereArea (N + 1)`.
* `greenHomIntegral`, `sinPowIntegral`, `greenInhomIntegral`: integral primitives $I(\theta, N)$,
  $K(\theta, N)$, and $J(\theta, N)$, together with their radial Laplacian equations on $(0, \pi)$
  and the half-sphere integral $K(\pi, N) = A_N / (2 A_{N-1})$.
* `nsphereGreenRadial`, `nsphereGreen`: radial and two-point Laplacian Green functions on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R`, satisfying
  $R^2 \nabla^2 G_{\mathrm{radial}}(\theta, N) = -1/A_N$ on $(0, \pi)$.
* `nsphereRepulsiveForce`, `nsphereFlux`: repulsive polar force $F(\theta, N)$ and field-line
  flux $\Phi(\theta, R, N)$, with Gauss's law cap-charge identity, strict monotonicity on
  $(0, \pi)$, north-pole unit flux limit, south-pole vanishing, and closed forms for $N = 2, 3$.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Eq. (1) & small-angle expansion (lines 80–93): `nsphereRadialLaplacian`,
    `smallAngleRadialLaplacian`, `smallAngleRadialLaplacian_eq`, `unitSphereArea_succ_eq_gamma`.
  - Eqs. (2)–(5) (lines 96–121): `greenHomIntegral`, `sinPowIntegral`, `greenInhomIntegral`,
    `nsphereRadialLaplacian_greenHomIntegral`, `nsphereRadialLaplacian_greenInhomIntegral`.
  - Eqs. `\eqref{GreenN}`–`\eqref{DiffEqn}` (lines 125–132): `nsphereGreenRadial`,
    `nsphereGreen`, `nsphereRadialLaplacian_nsphereGreenRadial`.
  - Eqs. (8)–(9) (lines 149–156): `nsphereGreenRadial_two`, `nsphereGreenRadial_three`.
  - Eq. (10), Figure 1 (`testfig1.pdf`), & Eqs. (11)–(12) (lines 173–206):
    `nsphereRepulsiveForce`, `nsphereRepulsiveForce_eq_gamma`, `nsphereRepulsiveForce_two`,
    `nsphereRepulsiveForce_three`, `nsphereFlux`, `nsphereFlux_eq_sub_integral`,
    `strictAntiOn_nsphereFlux`, `tendsto_nsphereFlux_zero`, `tendsto_nsphereFlux_pi`,
    `nsphereFlux_two_integral`, `nsphereFlux_three_integral`.

## Formalization Notes

None for this section.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Polar-Angle Radial Laplacian and Unit N-Sphere Surface Area -/

/-- Polar-angle radial Laplacian on an `N`-sphere of radius `R` acting on a function `f(θ)`
dependent only on the polar angle `θ`:
`∇² f(θ) = R⁻² (sin θ)⁻⁽ᴺ⁻¹⁾ ∂_θ ((sin θ)ᴺ⁻¹ ∂_θ f(θ))`. -/
def nsphereRadialLaplacian (R : ℝ) (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  R ^ (-2 : ℤ) * ((Real.sin θ) ^ (N - 1))⁻¹ *
    deriv (fun t ↦ (Real.sin t) ^ (N - 1) * deriv f t) θ

/-- Definitional unfolding of `nsphereRadialLaplacian`. -/
theorem nsphereRadialLaplacian_def (R : ℝ) (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) :
    nsphereRadialLaplacian R N f θ =
      R ^ (-2 : ℤ) * ((Real.sin θ) ^ (N - 1))⁻¹ *
        deriv (fun t ↦ (Real.sin t) ^ (N - 1) * deriv f t) θ := rfl

/-- Small-angle radial Laplacian operator `R⁻² θ⁻⁽ᴺ⁻¹⁾ ∂_θ (θᴺ⁻¹ ∂_θ f(θ))` on `(0, π)`. -/
def smallAngleRadialLaplacian (R : ℝ) (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  R ^ (-2 : ℤ) * (θ ^ (N - 1))⁻¹ * deriv (fun t ↦ t ^ (N - 1) * deriv f t) θ

/-- Definitional unfolding of `smallAngleRadialLaplacian`. -/
theorem smallAngleRadialLaplacian_def (R : ℝ) (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) :
    smallAngleRadialLaplacian R N f θ =
      R ^ (-2 : ℤ) * (θ ^ (N - 1))⁻¹ * deriv (fun t ↦ t ^ (N - 1) * deriv f t) θ := rfl

/-- Expansion of `smallAngleRadialLaplacian R N f θ` as
`R⁻² (f''(θ) + ((N - 1) / θ) f'(θ))` for `1 ≤ N`, `θ ≠ 0`, and `C²` radial `f`. -/
theorem smallAngleRadialLaplacian_eq {R θ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hθ : θ ≠ 0) {f : ℝ → ℝ}
    (hf2 : DifferentiableAt ℝ (deriv f) θ) :
    smallAngleRadialLaplacian R N f θ =
      R ^ (-2 : ℤ) * (deriv (deriv f) θ + (((N : ℝ) - 1) / θ) * deriv f θ) := by
  rw [smallAngleRadialLaplacian_def]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * θ ^ (N - 1 - 1)) θ := by
    simpa using (hasDerivAt_id θ).fun_pow (N - 1)
  have hprod : HasDerivAt (fun t : ℝ ↦ t ^ (N - 1) * deriv f t)
      (((N - 1 : ℕ) : ℝ) * θ ^ (N - 1 - 1) * deriv f θ + θ ^ (N - 1) * deriv (deriv f) θ) θ :=
    hpow.mul hf2.hasDerivAt
  rw [hprod.deriv]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  have hpow_ne : θ ^ (N - 1) ≠ 0 := pow_ne_zero _ hθ
  cases hNm : N - 1 with
  | zero =>
    have hN1 : N = 1 := by omega
    subst hN1
    simp
  | succ k =>
    rw [← hNm, hcast]
    have hk : N - 1 - 1 = k := by omega
    rw [hk]
    have hpow_succ : θ ^ (k + 1) = θ ^ k * θ := pow_succ θ k
    have hpow_ne' : θ ^ k * θ ≠ 0 := hpow_succ ▸ (hNm ▸ hpow_ne)
    field_simp [hpow_ne', hθ]
    rw [hNm, hpow_succ]
    ring

/-- Surface area `A_N = Metric.unitSphereArea (N + 1)` of the unit `N`-sphere `S_N ⊂ ℝ^{N+1}`
in terms of the Euler Gamma function: `A_N = 2 * π ^ ((N + 1) / 2) / Γ((N + 1) / 2)`. -/
theorem unitSphereArea_succ_eq_gamma (N : ℕ) :
    Metric.unitSphereArea (N + 1) =
      2 * Real.pi ^ (((N : ℝ) + 1) / 2) / Real.Gamma (((N : ℝ) + 1) / 2) := by
  rw [Metric.unitSphereArea_def, Metric.unitBallVolume_def, Nat.cast_add, Nat.cast_one]
  have hs : (((N : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hG : Real.Gamma (((N : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) + 1) / 2 by positivity)).ne'
  rw [Real.Gamma_add_one hs]
  field_simp [hs, hG]

/-- Recurrence `A_{N+2} = (2π / (N + 1)) A_N` for the surface area of the unit `N`-sphere. -/
theorem unitSphereArea_add_two (N : ℕ) :
    Metric.unitSphereArea (N + 3) =
      (2 * Real.pi / ((N : ℝ) + 1)) * Metric.unitSphereArea (N + 1) := by
  rw [unitSphereArea_succ_eq_gamma (N + 2), unitSphereArea_succ_eq_gamma N]
  have hs : (((N : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hG : Real.Gamma (((N : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) + 1) / 2 by positivity)).ne'
  have harg : (((N + 2 : ℕ) : ℝ) + 1) / 2 = (((N : ℝ) + 1) / 2) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_add_one hs, Real.rpow_add Real.pi_pos, Real.rpow_one]
  field_simp [hs, hG]

/-! ### Homogeneous and Inhomogeneous Radial Integral Primitives -/

/-- Homogeneous radial solution `I(θ, N) = ∫_{π/2}^θ (sin φ)⁻⁽ᴺ⁻¹⁾ dφ` of the polar-angle
Laplace equation on `S_N`. -/
def greenHomIntegral (θ : ℝ) (N : ℕ) : ℝ :=
  ∫ φ in (Real.pi / 2)..θ, ((Real.sin φ) ^ (N - 1))⁻¹

/-- Definitional unfolding of `greenHomIntegral`. -/
theorem greenHomIntegral_def (θ : ℝ) (N : ℕ) :
    greenHomIntegral θ N = ∫ φ in (Real.pi / 2)..θ, ((Real.sin φ) ^ (N - 1))⁻¹ := rfl

@[simp, grind =]
theorem greenHomIntegral_pi_div_two (N : ℕ) : greenHomIntegral (Real.pi / 2) N = 0 :=
  intervalIntegral.integral_same

/-- Auxiliary sine-power integral `K(θ, N) = ∫_{π/2}^θ (sin φ)ᴺ⁻¹ dφ`. -/
def sinPowIntegral (θ : ℝ) (N : ℕ) : ℝ :=
  ∫ φ in (Real.pi / 2)..θ, (Real.sin φ) ^ (N - 1)

/-- Definitional unfolding of `sinPowIntegral`. -/
theorem sinPowIntegral_def (θ : ℝ) (N : ℕ) :
    sinPowIntegral θ N = ∫ φ in (Real.pi / 2)..θ, (Real.sin φ) ^ (N - 1) := rfl

@[simp, grind =]
theorem sinPowIntegral_pi_div_two (N : ℕ) : sinPowIntegral (Real.pi / 2) N = 0 :=
  intervalIntegral.integral_same

/-- Inhomogeneous radial solution
`J(θ, N) = ∫_{π/2}^θ (sin ϑ)⁻⁽ᴺ⁻¹⁾ (∫_{π/2}^ϑ (sin φ)ᴺ⁻¹ dφ) dϑ` on `S_N`. -/
def greenInhomIntegral (θ : ℝ) (N : ℕ) : ℝ :=
  ∫ ϑ in (Real.pi / 2)..θ, ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral ϑ N

/-- Definitional unfolding of `greenInhomIntegral`. -/
theorem greenInhomIntegral_def (θ : ℝ) (N : ℕ) :
    greenInhomIntegral θ N =
      ∫ ϑ in (Real.pi / 2)..θ, ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral ϑ N := rfl

@[simp, grind =]
theorem greenInhomIntegral_pi_div_two (N : ℕ) : greenInhomIntegral (Real.pi / 2) N = 0 :=
  intervalIntegral.integral_same

private lemma sin_pow_ne_zero_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) (k : ℕ) :
    (Real.sin φ) ^ k ≠ 0 :=
  pow_ne_zero k (Real.sin_pos_of_mem_Ioo hφ).ne'

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : Real.cos θ < 1 := by
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  rwa [Real.cos_zero] at hlt

private lemma uIcc_pi_div_two_subset_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Set.uIcc (Real.pi / 2) θ ⊆ Ioo 0 Real.pi := by
  intro x hx
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [Real.pi_pos, hθ.1, hθ.2]

private lemma continuousOn_inv_sin_pow (k : ℕ) :
    ContinuousOn (fun φ : ℝ ↦ ((Real.sin φ) ^ k)⁻¹) (Ioo 0 Real.pi) :=
  (Real.continuous_sin.pow k).continuousOn.inv₀ fun _ hφ ↦ sin_pow_ne_zero_of_mem_Ioo hφ k

/-- Derivative of `greenHomIntegral · N` on `(0, π)`: `∂_θ I(θ, N) = (sin θ)⁻⁽ᴺ⁻¹⁾`. -/
theorem hasDerivAt_greenHomIntegral {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (N : ℕ) :
    HasDerivAt (fun t ↦ greenHomIntegral t N) (((Real.sin θ) ^ (N - 1))⁻¹) θ := by
  have hcont : ContinuousOn (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹) (Set.uIcc (Real.pi / 2) θ) :=
    (continuousOn_inv_sin_pow (N - 1)).mono (uIcc_pi_div_two_subset_Ioo hθ)
  refine intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable ?_ ?_
  · exact (continuousOn_inv_sin_pow (N - 1)).stronglyMeasurableAtFilter isOpen_Ioo θ hθ
  · exact (continuousOn_inv_sin_pow (N - 1)).continuousAt (Ioo_mem_nhds hθ.1 hθ.2)

/-- Derivative of `sinPowIntegral · N` everywhere on `ℝ`: `∂_θ K(θ, N) = (sin θ)ᴺ⁻¹`. -/
theorem hasDerivAt_sinPowIntegral (θ : ℝ) (N : ℕ) :
    HasDerivAt (fun t ↦ sinPowIntegral t N) ((Real.sin θ) ^ (N - 1)) θ := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Derivative of `greenInhomIntegral · N` on `(0, π)`:
`∂_θ J(θ, N) = (sin θ)⁻⁽ᴺ⁻¹⁾ K(θ, N)`. -/
theorem hasDerivAt_greenInhomIntegral {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (N : ℕ) :
    HasDerivAt (fun t ↦ greenInhomIntegral t N)
      (((Real.sin θ) ^ (N - 1))⁻¹ * sinPowIntegral θ N) θ := by
  have hK_cont : Continuous (fun ϑ : ℝ ↦ sinPowIntegral ϑ N) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_sinPowIntegral t N).continuousAt
  have hcont_Ioo : ContinuousOn (fun ϑ : ℝ ↦ ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral ϑ N)
      (Ioo 0 Real.pi) :=
    (continuousOn_inv_sin_pow (N - 1)).mul hK_cont.continuousOn
  have hcont : ContinuousOn (fun ϑ : ℝ ↦ ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral ϑ N)
      (Set.uIcc (Real.pi / 2) θ) := hcont_Ioo.mono (uIcc_pi_div_two_subset_Ioo hθ)
  have hcat := hcont_Ioo.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
  exact intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo θ hθ) hcat

/-- Homogeneous radial equation on `(0, π)`: `∇² I(θ, N) = 0`. -/
theorem nsphereRadialLaplacian_greenHomIntegral (R : ℝ) (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R N (fun t ↦ greenHomIntegral t N) θ = 0 := by
  rw [nsphereRadialLaplacian_def]
  have hev : (fun t ↦ (Real.sin t) ^ (N - 1) * deriv (fun s ↦ greenHomIntegral s N) t) =ᶠ[𝓝 θ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [(hasDerivAt_greenHomIntegral ht N).deriv,
      mul_inv_cancel₀ (sin_pow_ne_zero_of_mem_Ioo ht (N - 1))]
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Inhomogeneous radial equation on `(0, π)`: `R² ∇² J(θ, N) = 1`, i.e.
`∇² J(θ, N) = R⁻²`. -/
theorem nsphereRadialLaplacian_greenInhomIntegral (R : ℝ) (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R N (fun t ↦ greenInhomIntegral t N) θ = R ^ (-2 : ℤ) := by
  rw [nsphereRadialLaplacian_def]
  have hev : (fun t ↦ (Real.sin t) ^ (N - 1) * deriv (fun s ↦ greenInhomIntegral s N) t) =ᶠ[𝓝 θ]
      fun t ↦ sinPowIntegral t N := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [(hasDerivAt_greenInhomIntegral ht N).deriv, ← mul_assoc,
      mul_inv_cancel₀ (sin_pow_ne_zero_of_mem_Ioo ht (N - 1)), one_mul]
  rw [hev.deriv_eq, (hasDerivAt_sinPowIntegral θ N).deriv, mul_assoc,
    inv_mul_cancel₀ (sin_pow_ne_zero_of_mem_Ioo hθ (N - 1)), mul_one]

/-- Integration by parts reduction
`∫_{π/2}^π (sin φ)^{k+2} dφ = ((k+1)/(k+2)) ∫_{π/2}^π (sin φ)^k dφ`. -/
private lemma integral_sin_pow_pi_div_two_pi_add_two (k : ℕ) :
    (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2)) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) * ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ k := by
  have hu : ∀ φ ∈ Set.uIcc (Real.pi / 2) Real.pi,
      HasDerivAt (fun t ↦ (Real.sin t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (Real.sin φ) ^ k * Real.cos φ) φ := by
    intro φ _
    simpa [Nat.add_sub_cancel] using ((Real.hasDerivAt_sin φ).fun_pow (k + 1))
  have hv : ∀ φ ∈ Set.uIcc (Real.pi / 2) Real.pi,
      HasDerivAt (fun t ↦ -Real.cos t) (Real.sin φ) φ := by
    intro φ _
    simpa using (Real.hasDerivAt_cos φ).fun_neg
  have hu' : Continuous (fun φ : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (Real.sin φ) ^ k * Real.cos φ) := by
    fun_prop
  have hv' : Continuous (fun φ : ℝ ↦ Real.sin φ) := Real.continuous_sin
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  have h1 : (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 1) * Real.sin φ) =
      ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2) := by
    congr 1
  have h2 : (∫ φ in (Real.pi / 2)..Real.pi,
      ((k + 1 : ℕ) : ℝ) * (Real.sin φ) ^ k * Real.cos φ * (-Real.cos φ)) =
      -((k : ℝ) + 1) * (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ k) +
        ((k : ℝ) + 1) * (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2)) := by
    have hpt : ∀ φ : ℝ, ((k + 1 : ℕ) : ℝ) * (Real.sin φ) ^ k * Real.cos φ * (-Real.cos φ) =
        -((k : ℝ) + 1) * (Real.sin φ) ^ k + ((k : ℝ) + 1) * (Real.sin φ) ^ (k + 2) := by
      intro φ
      have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
      push_cast
      calc
        ((k : ℝ) + 1) * Real.sin φ ^ k * Real.cos φ * -Real.cos φ
            = -((k : ℝ) + 1) * Real.sin φ ^ k * (Real.cos φ ^ 2) := by ring
        _ = -((k : ℝ) + 1) * Real.sin φ ^ k * (1 - Real.sin φ ^ 2) := by rw [hcs]
        _ = -((k : ℝ) + 1) * Real.sin φ ^ k + ((k : ℝ) + 1) * (Real.sin φ) ^ (k + 2) := by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) _ _))
      ((Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [h1, h2] at hibp
  simp only [Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi, zero_pow (Nat.succ_ne_zero k),
    mul_zero, neg_zero, sub_zero] at hibp
  have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hlin : ((k : ℝ) + 2) * (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2)) =
      ((k : ℝ) + 1) * ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ k := by linarith
  calc
    (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2))
        = (((k : ℝ) + 2) * ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (k + 2)) /
            ((k : ℝ) + 2) := by field_simp [hne]
    _ = (((k : ℝ) + 1) * ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ k) /
          ((k : ℝ) + 2) := by rw [hlin]
    _ = (((k : ℝ) + 1) / ((k : ℝ) + 2)) *
          ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ k := by ring

/-- Half-sphere sine-power integral `K(π, N) = A_N / (2 A_{N-1})` for every `N ≥ 1`. -/
theorem sinPowIntegral_pi_eq {N : ℕ} (hN : 1 ≤ N) :
    sinPowIntegral Real.pi N =
      Metric.unitSphereArea (N + 1) / (2 * Metric.unitSphereArea N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [sinPowIntegral_def, Metric.unitSphereArea_def, Metric.unitBallVolume_one,
        Metric.unitBallVolume_two]
      ring
    · rw [sinPowIntegral_def]
      simp only [show 0 + 1 + 1 - 1 = 1 by omega, pow_one]
      rw [integral_sin (a := Real.pi / 2) (b := Real.pi)]
      simp only [Real.cos_pi_div_two, Real.cos_pi, sub_neg_eq_add, zero_add]
      have hA3 : Metric.unitSphereArea 3 = 4 * Real.pi := by
        rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
        norm_num; ring
      have hA2 : Metric.unitSphereArea 2 = 2 * Real.pi := by
        simp [Metric.unitSphereArea_def, Metric.unitBallVolume_two]
      rw [hA3, hA2]
      field_simp [Real.pi_ne_zero]
      ring
    · rw [sinPowIntegral_def, Nat.add_sub_cancel,
        show k + 1 + 1 = k + 2 by omega,
        integral_sin_pow_pi_div_two_pi_add_two k]
      have hprev := ih k (by omega) (by omega)
      rw [sinPowIntegral_def, Nat.add_sub_cancel] at hprev
      rw [hprev, unitSphereArea_add_two (k + 1), unitSphereArea_add_two k]
      have hApos1 : Metric.unitSphereArea (k + 1) ≠ 0 :=
        (Metric.unitSphereArea_pos (by omega)).ne'
      have hApos2 : Metric.unitSphereArea (k + 2) ≠ 0 :=
        (Metric.unitSphereArea_pos (by omega)).ne'
      push_cast
      field_simp [hApos1, hApos2, Real.pi_ne_zero]
      ring

/-! ### N-Sphere Laplacian Green Function and Repulsive Force -/

/-- Radial Laplacian Green function on the unit `N`-sphere as a function of polar angle `θ`:
`G_radial(θ, N) = (2 A_{N-1})⁻¹ I(θ, N) - A_N⁻¹ J(θ, N)`. -/
def nsphereGreenRadial (θ : ℝ) (N : ℕ) : ℝ :=
  (2 * Metric.unitSphereArea N)⁻¹ * greenHomIntegral θ N -
    (Metric.unitSphereArea (N + 1))⁻¹ * greenInhomIntegral θ N

/-- Definitional unfolding of `nsphereGreenRadial`. -/
theorem nsphereGreenRadial_def (θ : ℝ) (N : ℕ) :
    nsphereGreenRadial θ N =
      (2 * Metric.unitSphereArea N)⁻¹ * greenHomIntegral θ N -
        (Metric.unitSphereArea (N + 1))⁻¹ * greenInhomIntegral θ N := rfl

@[simp, grind =]
theorem nsphereGreenRadial_pi_div_two (N : ℕ) : nsphereGreenRadial (Real.pi / 2) N = 0 := by
  simp [nsphereGreenRadial_def]

/-- Two-point Laplacian Green function `G(r, s, N) = G_radial(arccos ⟨r̂, ŝ⟩, N)` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R` (`0 < R`). -/
def nsphereGreen (R : ℝ) (N : ℕ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) : ℝ :=
  nsphereGreenRadial (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin (N + 1))))
    ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1)))))) N

/-- Definitional unfolding of `nsphereGreen`. -/
theorem nsphereGreen_def (R : ℝ) (N : ℕ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    nsphereGreen R N r s =
      nsphereGreenRadial (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin (N + 1))))
        ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1)))))) N := rfl

/-- On the unit `N`-sphere (`R = 1`),
`nsphereGreen 1 N r s = nsphereGreenRadial (arccos ⟨r, s⟩) N`. -/
theorem nsphereGreen_one (N : ℕ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    nsphereGreen 1 N r s =
      nsphereGreenRadial (Real.arccos (inner ℝ (r : EuclideanSpace ℝ (Fin (N + 1)))
        (s : EuclideanSpace ℝ (Fin (N + 1))))) N := by
  simp [nsphereGreen_def]

/-- `nsphereGreen` is symmetric in `r` and `s`. -/
theorem nsphereGreen_symm (R : ℝ) (N : ℕ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    nsphereGreen R N r s = nsphereGreen R N s r := by
  simp only [nsphereGreen_def, real_inner_comm]

/-- On `Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R` (`0 < R`), the polar angle
`arccos ⟨r̂, ŝ⟩` equals `Metric.sphericalDist R r s / R`. -/
theorem arccos_unit_inner_eq_sphericalDist_div {R : ℝ} (hR : 0 < R) (N : ℕ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin (N + 1))))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1))))) =
      Metric.sphericalDist R r s / R := by
  have hr : ‖(r : EuclideanSpace ℝ (Fin (N + 1)))‖ = R := mem_sphere_zero_iff_norm.mp r.2
  have hs : ‖(s : EuclideanSpace ℝ (Fin (N + 1)))‖ = R := mem_sphere_zero_iff_norm.mp s.2
  have hcos : inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin (N + 1))))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1)))) =
      Real.cos (InnerProductGeometry.angle (r : EuclideanSpace ℝ (Fin (N + 1)))
        (s : EuclideanSpace ℝ (Fin (N + 1)))) := by
    rw [InnerProductGeometry.cos_angle, hr, hs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp [hR.ne']
  rw [hcos, Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _), Metric.sphericalDist_apply,
    mul_div_cancel_left₀ _ hR.ne']

/-- Away from the poles `θ = 0` and `θ = π`, `R² ∇² G_radial(θ, N) = -1 / A_N`. -/
theorem nsphereRadialLaplacian_nsphereGreenRadial (R : ℝ) (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R N (fun t ↦ nsphereGreenRadial t N) θ =
      -(R ^ (-2 : ℤ) * (Metric.unitSphereArea (N + 1))⁻¹) := by
  rw [nsphereRadialLaplacian_def]
  have hev : (fun t ↦ (Real.sin t) ^ (N - 1) * deriv (fun s ↦ nsphereGreenRadial s N) t) =ᶠ[𝓝 θ]
      fun t ↦ (2 * Metric.unitSphereArea N)⁻¹ -
        (Metric.unitSphereArea (N + 1))⁻¹ * sinPowIntegral t N := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    have hd : HasDerivAt (fun s ↦ nsphereGreenRadial s N)
        ((2 * Metric.unitSphereArea N)⁻¹ * ((Real.sin t) ^ (N - 1))⁻¹ -
          (Metric.unitSphereArea (N + 1))⁻¹ *
            (((Real.sin t) ^ (N - 1))⁻¹ * sinPowIntegral t N)) t :=
      ((hasDerivAt_greenHomIntegral ht N).const_mul _).sub
        ((hasDerivAt_greenInhomIntegral ht N).const_mul _)
    have hsin_t : (Real.sin t) ^ (N - 1) ≠ 0 := sin_pow_ne_zero_of_mem_Ioo ht (N - 1)
    rw [hd.deriv]
    field_simp [hsin_t]
  rw [hev.deriv_eq]
  have hd2 : HasDerivAt (fun t ↦ (2 * Metric.unitSphereArea N)⁻¹ -
      (Metric.unitSphereArea (N + 1))⁻¹ * sinPowIntegral t N)
      (-((Metric.unitSphereArea (N + 1))⁻¹ * (Real.sin θ) ^ (N - 1))) θ := by
    convert ((hasDerivAt_sinPowIntegral θ N).const_mul
      ((Metric.unitSphereArea (N + 1))⁻¹)).const_sub ((2 * Metric.unitSphereArea N)⁻¹) using 1
  rw [hd2.deriv]
  have hsin : (Real.sin θ) ^ (N - 1) ≠ 0 := sin_pow_ne_zero_of_mem_Ioo hθ (N - 1)
  field_simp [hsin]

/-- Repulsive polar force `F(θ, N) = ((2 A_{N-1})⁻¹ - A_N⁻¹ K(θ, N)) (sin θ)⁻⁽ᴺ⁻¹⁾` produced by a
unit source at the north pole of `S_N`. -/
def nsphereRepulsiveForce (θ : ℝ) (N : ℕ) : ℝ :=
  ((2 * Metric.unitSphereArea N)⁻¹ - (Metric.unitSphereArea (N + 1))⁻¹ * sinPowIntegral θ N) *
    ((Real.sin θ) ^ (N - 1))⁻¹

/-- Definitional unfolding of `nsphereRepulsiveForce`. -/
theorem nsphereRepulsiveForce_def (θ : ℝ) (N : ℕ) :
    nsphereRepulsiveForce θ N =
      ((2 * Metric.unitSphereArea N)⁻¹ - (Metric.unitSphereArea (N + 1))⁻¹ * sinPowIntegral θ N) *
        ((Real.sin θ) ^ (N - 1))⁻¹ := rfl

/-- `F(θ, N) = d/dθ G_radial(θ, N)` for `θ ∈ (0, π)`. -/
theorem hasDerivAt_nsphereGreenRadial {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (N : ℕ) :
    HasDerivAt (fun t ↦ nsphereGreenRadial t N) (nsphereRepulsiveForce θ N) θ := by
  have hd := ((hasDerivAt_greenHomIntegral hθ N).const_mul ((2 * Metric.unitSphereArea N)⁻¹)).sub
    ((hasDerivAt_greenInhomIntegral hθ N).const_mul ((Metric.unitSphereArea (N + 1))⁻¹))
  convert hd using 1
  · ext t
    simp [nsphereGreenRadial_def]
  · rw [nsphereRepulsiveForce_def]
    ring

/-- Gamma-function form of `F(θ, N)` for `1 ≤ N`:
`F(θ, N) = (1 / (4 π^{N/2})) (Γ(N/2) - (2 / √π) Γ((N + 1)/2) K(θ, N)) (sin θ)⁻⁽ᴺ⁻¹⁾`. -/
theorem nsphereRepulsiveForce_eq_gamma (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    nsphereRepulsiveForce θ N =
      (1 / (4 * Real.pi ^ ((N : ℝ) / 2))) *
        (Real.Gamma ((N : ℝ) / 2) -
          (2 / √Real.pi) * Real.Gamma (((N : ℝ) + 1) / 2) * sinPowIntegral θ N) *
        ((Real.sin θ) ^ (N - 1))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [nsphereRepulsiveForce_def, unitSphereArea_succ_eq_gamma m,
    unitSphereArea_succ_eq_gamma (m + 1)]
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hrp : Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) = Real.pi ^ ((m : ℝ) / 2) * √Real.pi := by
    rw [show (((m + 1 : ℕ) : ℝ) / 2) = ((m : ℝ) / 2) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  have hrp2 : Real.pi ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) =
      Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) * √Real.pi := by
    rw [show ((((m + 1 : ℕ) : ℝ) + 1) / 2) = (((m + 1 : ℕ) : ℝ) / 2) + (1 / 2 : ℝ) by ring,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  have hpi_pow : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hG1 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < ((m : ℝ) + 1) / 2 by positivity)).ne'
  have hG2 : Real.Gamma ((((m + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < (((m + 1 : ℕ) : ℝ) + 1) / 2 by positivity)).ne'
  congr 1
  push_cast at hrp hrp2 ⊢
  rw [hrp2, hrp]
  field_simp [hpi, hpi_pow, hG1, hG2]
  ring

/-! ### Gauss's Law Field-Line Flux on the N-Sphere -/

/-- Total field-line flux `Φ(θ, R, N) = F(θ, N) R^{N-1} A_{N-1} (sin θ)^{N-1}` through the
`S_{N-1}` latitude subsphere at polar angle `θ` on `S_N(R)`. -/
def nsphereFlux (θ R : ℝ) (N : ℕ) : ℝ :=
  nsphereRepulsiveForce θ N * R ^ (N - 1) * Metric.unitSphereArea N * (Real.sin θ) ^ (N - 1)

/-- Definitional unfolding of `nsphereFlux`. -/
theorem nsphereFlux_def (θ R : ℝ) (N : ℕ) :
    nsphereFlux θ R N =
      nsphereRepulsiveForce θ N * R ^ (N - 1) * Metric.unitSphereArea N * (Real.sin θ) ^ (N - 1) :=
  rfl

/-- Simplified flux formula on `(0, π)`:
`Φ(θ, R, N) = R^{N-1} (1 / 2 - (A_{N-1} / A_N) K(θ, N))`. -/
theorem nsphereFlux_eq {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (R : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    nsphereFlux θ R N =
      R ^ (N - 1) * (1 / 2 - (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
        sinPowIntegral θ N) := by
  rw [nsphereFlux_def, nsphereRepulsiveForce_def]
  have hsin : (Real.sin θ) ^ (N - 1) ≠ 0 := sin_pow_ne_zero_of_mem_Ioo hθ (N - 1)
  have hA : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  field_simp [hsin, hA]

/-- Gauss's law cap-charge identity for `θ ∈ (0, π)` and `1 ≤ N`:
`Φ(θ, R, N) = R^{N-1} (1 - (A_{N-1} / A_N) ∫_0^θ (sin φ)^{N-1} dφ)`. -/
theorem nsphereFlux_eq_sub_integral {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (R : ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    nsphereFlux θ R N =
      R ^ (N - 1) * (1 - (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
        ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)) := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hsplit : (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      (∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)) +
        ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 θ) (hcont.intervalIntegrable θ Real.pi)).symm
  have hhalf : (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      2 * sinPowIntegral Real.pi N := by
    have hsplit2 : (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) +
          ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.pi / 2))
        (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
    have hsym : (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) =
        ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) := by
      have hrefl := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
      have hadd := intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
      have hsin_eq : (fun x : ℝ ↦ (Real.sin (Real.pi / 2 - x)) ^ (N - 1)) =
          fun x : ℝ ↦ (Real.sin (x + Real.pi / 2)) ^ (N - 1) := by
        ext x; rw [Real.sin_pi_div_two_sub, Real.sin_add_pi_div_two]
      simp only [sub_zero, sub_self, zero_add] at hrefl hadd
      rw [hsin_eq] at hrefl
      have hpi2 : (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1)) =
          ∫ φ in (Real.pi / 2)..(Real.pi / 2 + Real.pi / 2), (Real.sin φ) ^ (N - 1) := by
        congr 1; ring
      rw [hpi2, ← hadd, hrefl]
    rw [hsplit2, hsym, sinPowIntegral_def]
    ring
  have hKsplit : sinPowIntegral Real.pi N =
      sinPowIntegral θ N + ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (Real.pi / 2) θ) (hcont.intervalIntegrable θ Real.pi)).symm
  have hAne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hAn : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  have hKpi := sinPowIntegral_pi_eq hN
  rw [nsphereFlux_eq hθ R hN]
  congr 1
  have hrel : (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
      (2 * sinPowIntegral Real.pi N) = 1 := by
    rw [hKpi]
    field_simp [hAne, hAn]
  have hKsub : (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) * sinPowIntegral θ N =
      (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
        (∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)) - 1 / 2 := by
    have hdiff_int : sinPowIntegral θ N =
        (∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)) - sinPowIntegral Real.pi N := by
      linarith
    rw [hdiff_int, mul_sub]
    linarith
  linarith

/-- Strict monotonicity of the field-line flux `θ ↦ Φ(θ, R, N)` on `(0, π)` for `0 < R` and
`1 ≤ N`. -/
theorem strictAntiOn_nsphereFlux {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (fun θ ↦ nsphereFlux θ R N) (Ioo 0 Real.pi) := by
  let g : ℝ → ℝ := fun θ ↦ R ^ (N - 1) *
    (1 / 2 - (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) * sinPowIntegral θ N)
  have hg_anti : StrictAntiOn g (Ioo 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
    · exact Continuous.continuousOn (by
        have hK : Continuous (fun θ ↦ sinPowIntegral θ N) :=
          continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_sinPowIntegral t N).continuousAt
        fun_prop)
    · intro θ hθ
      rw [interior_Ioo] at hθ
      have hd : HasDerivAt g
          (-(R ^ (N - 1) * (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
            (Real.sin θ) ^ (N - 1))) θ := by
        have hd0 := (((hasDerivAt_sinPowIntegral θ N).const_mul
          (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1))).const_sub (1 / 2)).const_mul
          (R ^ (N - 1))
        convert hd0 using 1
        ring
      rw [hd.deriv]
      have h1 : 0 < R ^ (N - 1) := pow_pos hR (N - 1)
      have h2 : 0 < Metric.unitSphereArea N := Metric.unitSphereArea_pos hN
      have h3 : 0 < Metric.unitSphereArea (N + 1) := Metric.unitSphereArea_pos (by omega)
      have h4 : 0 < (Real.sin θ) ^ (N - 1) := pow_pos (Real.sin_pos_of_mem_Ioo hθ) (N - 1)
      have hprod : 0 < R ^ (N - 1) * (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
          (Real.sin θ) ^ (N - 1) := mul_pos (mul_pos h1 (div_pos h2 h3)) h4
      linarith
  intro x hx y hy hxy
  dsimp only
  rw [nsphereFlux_eq hx R hN, nsphereFlux_eq hy R hN]
  exact hg_anti hx hy hxy

/-- As `θ → 0⁺`, the field-line flux `Φ(θ, R, N)` approaches `R^{N-1}` (the total charge of
the north-pole Dirac delta). -/
theorem tendsto_nsphereFlux_zero (R : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ nsphereFlux θ R N) (𝓝[>] 0) (𝓝 (R ^ (N - 1))) := by
  let g : ℝ → ℝ := fun θ ↦ R ^ (N - 1) *
    (1 - (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) *
      ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1))
  have hg_cont : Continuous g := by
    have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
    have hint_cont : Continuous (fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
          hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).continuousAt
    fun_prop
  have hg0 : g 0 = R ^ (N - 1) := by simp [g]
  have hev : (fun θ ↦ nsphereFlux θ R N) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact nsphereFlux_eq_sub_integral hθ R hN
  refine (Filter.tendsto_congr' hev).mpr ?_
  rw [← hg0]
  exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- As `θ → π⁻` (`1 ≤ N`), the field-line flux `Φ(θ, R, N)` approaches `0`, reflecting zero
total charge on the entire `N`-sphere (lines 196–197). -/
theorem tendsto_nsphereFlux_pi (R : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ nsphereFlux θ R N) (𝓝[<] Real.pi) (𝓝 0) := by
  let g : ℝ → ℝ := fun θ ↦ R ^ (N - 1) *
    (1 / 2 - (Metric.unitSphereArea N / Metric.unitSphereArea (N + 1)) * sinPowIntegral θ N)
  have hg_cont : Continuous g := by
    have hK : Continuous (fun θ ↦ sinPowIntegral θ N) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_sinPowIntegral t N).continuousAt
    fun_prop
  have hg_pi : g Real.pi = 0 := by
    dsimp only [g]
    rw [sinPowIntegral_pi_eq hN]
    have hAn : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
    have hAN : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
    field_simp [hAn, hAN]
    ring
  have hev : (fun θ ↦ nsphereFlux θ R N) =ᶠ[𝓝[<] Real.pi] g := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact nsphereFlux_eq hθ R hN
  refine (Filter.tendsto_congr' hev).mpr ?_
  rw [← hg_pi]
  exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Closed-Form Evaluations for N = 2 and N = 3 -/

/-- Closed-form Green function on the 2-sphere (`N = 2`, `θ ∈ (0, π)`):
`G_radial(θ, 2) = (1 / (4π)) ln(1 - cos θ)`. -/
theorem nsphereGreenRadial_two {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 2 = (1 / (4 * Real.pi)) * Real.log (1 - Real.cos θ) := by
  have h1mc : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one_of_mem_Ioo hθ)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s ↦ nsphereGreenRadial s 2 - (1 / (4 * Real.pi)) * Real.log (1 - Real.cos s))
        0 t := by
    intro t ht
    have h1mc_t : 0 < 1 - Real.cos t := sub_pos.mpr (cos_lt_one_of_mem_Ioo ht)
    have hsin_t : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
    have hK2 : sinPowIntegral t 2 = -Real.cos t := by
      rw [sinPowIntegral_def]
      simp only [show 2 - 1 = 1 by omega, pow_one]
      rw [integral_sin (a := Real.pi / 2) (b := t), Real.cos_pi_div_two, zero_sub]
    have hA2 : Metric.unitSphereArea 2 = 2 * Real.pi := by
      simp [Metric.unitSphereArea_def, Metric.unitBallVolume_two]
    have hA3 : Metric.unitSphereArea 3 = 4 * Real.pi := by
      rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
      norm_num; ring
    have hG' := hasDerivAt_nsphereGreenRadial ht 2
    rw [nsphereRepulsiveForce_def, hK2, hA2, hA3] at hG'
    simp only [show 2 - 1 = 1 by omega, pow_one] at hG'
    have hlog' : HasDerivAt (fun s ↦ (1 / (4 * Real.pi)) * Real.log (1 - Real.cos s))
        ((1 / (4 * Real.pi)) * (Real.sin t / (1 - Real.cos t))) t := by
      have hinner : HasDerivAt (fun s ↦ 1 - Real.cos s) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 1
      simpa [div_eq_mul_inv] using (hinner.log h1mc_t.ne').const_mul (1 / (4 * Real.pi))
    convert hG'.sub hlog' using 1
    field_simp [Real.pi_ne_zero, hsin_t.ne', h1mc_t.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hpi2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) Real.pi).isPreconnected
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hθ hpi2
  simp only [Real.cos_pi_div_two, sub_zero, Real.log_one, mul_zero,
    nsphereGreenRadial_pi_div_two] at hconst
  linarith

/-- Closed-form Green function on the 3-sphere (`N = 3`, `θ ∈ (0, π)`):
`G_radial(θ, 3) = (1 / (4π²)) (θ - π) cot θ`. -/
theorem nsphereGreenRadial_three {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 3 =
      (1 / (4 * Real.pi ^ 2)) * (θ - Real.pi) * (Real.cos θ / Real.sin θ) := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s ↦ nsphereGreenRadial s 3 -
        (1 / (4 * Real.pi ^ 2)) * (s - Real.pi) * (Real.cos s / Real.sin s)) 0 t := by
    intro t ht
    have hsin_t : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
    have hK3 : sinPowIntegral t 3 = (t - Real.pi / 2 - Real.sin t * Real.cos t) / 2 := by
      have hK_deriv : ∀ s : ℝ,
          HasDerivAt (fun u ↦ (u - Real.pi / 2 - Real.sin u * Real.cos u) / 2)
            ((Real.sin s) ^ 2) s := by
        intro s
        have hu : HasDerivAt (fun u ↦ u - Real.pi / 2 - Real.sin u * Real.cos u)
            (1 - (Real.cos s * Real.cos s + Real.sin s * (-Real.sin s))) s :=
          ((hasDerivAt_id s).sub_const (Real.pi / 2)).sub
            ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))
        convert hu.div_const 2 using 1
        nlinarith [Real.sin_sq_add_cos_sq s]
      have hdiff3 : Differentiable ℝ (fun s ↦ sinPowIntegral s 3 -
          (s - Real.pi / 2 - Real.sin s * Real.cos s) / 2) :=
        fun s ↦ ((hasDerivAt_sinPowIntegral s 3).fun_sub (hK_deriv s)).differentiableAt
      have hc := is_const_of_deriv_eq_zero hdiff3
        (fun s ↦ by
          rw [((hasDerivAt_sinPowIntegral s 3).fun_sub (hK_deriv s)).deriv]
          simp) t (Real.pi / 2)
      simp at hc
      linarith
    have hA3 : Metric.unitSphereArea 3 = 4 * Real.pi := by
      rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
      norm_num; ring
    have hA4 : Metric.unitSphereArea 4 = 2 * Real.pi ^ 2 := by
      rw [unitSphereArea_add_two 1, Metric.unitSphereArea_def, Metric.unitBallVolume_two]
      norm_num; ring
    have hG' := hasDerivAt_nsphereGreenRadial ht 3
    rw [nsphereRepulsiveForce_def, hK3, hA3, hA4] at hG'
    simp only [show 3 - 1 = 2 by omega] at hG'
    have hcot' : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
        ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / (Real.sin t) ^ 2) t :=
      (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin_t.ne'
    have hprod' : HasDerivAt
        (fun s ↦ (1 / (4 * Real.pi ^ 2)) * (s - Real.pi) * (Real.cos s / Real.sin s))
        (((1 / (4 * Real.pi ^ 2)) * 1) * (Real.cos t / Real.sin t) +
          ((1 / (4 * Real.pi ^ 2)) * (t - Real.pi)) *
            ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / (Real.sin t) ^ 2)) t :=
      (((hasDerivAt_id t).sub_const Real.pi).const_mul (1 / (4 * Real.pi ^ 2))).mul hcot'
    convert hG'.sub hprod' using 1
    have hsc : -Real.sin t * Real.sin t - Real.cos t * Real.cos t = -1 := by
      linarith [Real.sin_sq_add_cos_sq t]
    rw [hsc]
    field_simp [Real.pi_ne_zero, hsin_t.ne']
    ring
  have hpi2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) Real.pi).isPreconnected
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hθ hpi2
  simp only [Real.cos_pi_div_two, zero_div, mul_zero, sub_zero,
    nsphereGreenRadial_pi_div_two] at hconst
  linarith

/-- Closed-form 2-sphere repulsive force `F(θ, 2) = (1 + cos θ) / (4π sin θ)`
for `θ ∈ (0, π)`. -/
theorem nsphereRepulsiveForce_two {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRepulsiveForce θ 2 = (1 + Real.cos θ) / (4 * Real.pi * Real.sin θ) := by
  have h1mc : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one_of_mem_Ioo hθ)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hev : (fun t ↦ (1 / (4 * Real.pi)) * Real.log (1 - Real.cos t)) =ᶠ[𝓝 θ]
      fun t ↦ nsphereGreenRadial t 2 := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht using (nsphereGreenRadial_two ht).symm
  have hd : HasDerivAt (fun t ↦ (1 / (4 * Real.pi)) * Real.log (1 - Real.cos t))
      ((1 / (4 * Real.pi)) * (Real.sin θ / (1 - Real.cos θ))) θ := by
    simpa [div_eq_mul_inv] using
      (((Real.hasDerivAt_cos θ).const_sub 1).log h1mc.ne').const_mul (1 / (4 * Real.pi))
  have heq := ((hasDerivAt_nsphereGreenRadial hθ 2).congr_of_eventuallyEq hev).unique hd
  rw [heq]
  field_simp [Real.pi_ne_zero, hsin.ne', h1mc.ne']
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Closed-form 3-sphere repulsive force `F(θ, 3) = (π - θ + cos θ sin θ) / (4π² sin² θ)`
for `θ ∈ (0, π)`. -/
theorem nsphereRepulsiveForce_three {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRepulsiveForce θ 3 =
      (Real.pi - θ + Real.cos θ * Real.sin θ) / (4 * Real.pi ^ 2 * (Real.sin θ) ^ 2) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hev : (fun t ↦ (1 / (4 * Real.pi ^ 2)) * (t - Real.pi) * (Real.cos t / Real.sin t)) =ᶠ[𝓝 θ]
      fun t ↦ nsphereGreenRadial t 3 := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht using (nsphereGreenRadial_three ht).symm
  have hcot' : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
      ((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / (Real.sin θ) ^ 2) θ :=
    (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin.ne'
  have hd : HasDerivAt
      (fun s ↦ (1 / (4 * Real.pi ^ 2)) * (s - Real.pi) * (Real.cos s / Real.sin s))
      (((1 / (4 * Real.pi ^ 2)) * 1) * (Real.cos θ / Real.sin θ) +
        ((1 / (4 * Real.pi ^ 2)) * (θ - Real.pi)) *
          ((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / (Real.sin θ) ^ 2)) θ :=
    (((hasDerivAt_id θ).sub_const Real.pi).const_mul (1 / (4 * Real.pi ^ 2))).mul hcot'
  have heq := ((hasDerivAt_nsphereGreenRadial hθ 3).congr_of_eventuallyEq hev).unique hd
  rw [heq]
  have hsc : -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsc]
  field_simp [Real.pi_ne_zero, hsin.ne']
  ring

/-- 2-sphere Gauss's law flux identity (`θ ∈ (0, π)`):
`∫_0^{2π} F(θ, 2) sin θ dφ = (1 + cos θ) / 2 = 1 - ∫_0^θ (1 / (4π)) sin ϑ dϑ ∫_0^{2π} dφ`. -/
theorem nsphereFlux_two_integral {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (∫ _φ in (0 : ℝ)..(2 * Real.pi), nsphereRepulsiveForce θ 2 * Real.sin θ) =
      (1 + Real.cos θ) / 2 ∧
    (1 + Real.cos θ) / 2 =
      1 - (∫ ϑ in (0 : ℝ)..θ, (1 / (4 * Real.pi)) * Real.sin ϑ) *
        (∫ _φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_const, smul_eq_mul, nsphereRepulsiveForce_two hθ]
    field_simp [Real.pi_ne_zero, hsin.ne']
    ring
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_sin (a := 0) (b := θ), Real.cos_zero]
    simp only [sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
    ring

/-- 3-sphere Gauss's law flux identity (`θ ∈ (0, π)`):
`A_2 F(θ, 3) sin² θ = (π - θ + cos θ sin θ) / π = 1 - (∫_0^θ (1 / (2π²)) sin² ϑ dϑ) A_2`. -/
theorem nsphereFlux_three_integral {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Metric.unitSphereArea 3 * nsphereRepulsiveForce θ 3 * (Real.sin θ) ^ 2 =
      (Real.pi - θ + Real.cos θ * Real.sin θ) / Real.pi ∧
    (Real.pi - θ + Real.cos θ * Real.sin θ) / Real.pi =
      1 - (∫ ϑ in (0 : ℝ)..θ, (1 / (2 * Real.pi ^ 2)) * (Real.sin ϑ) ^ 2) *
        Metric.unitSphereArea 3 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hA3 : Metric.unitSphereArea 3 = 4 * Real.pi := by
    rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
    norm_num; ring
  refine ⟨?_, ?_⟩
  · rw [hA3, nsphereRepulsiveForce_three hθ]
    field_simp [Real.pi_ne_zero, hsin.ne']
  · have hK3 : sinPowIntegral θ 3 = (θ - Real.pi / 2 - Real.sin θ * Real.cos θ) / 2 := by
      have hK_deriv : ∀ s : ℝ,
          HasDerivAt (fun u ↦ (u - Real.pi / 2 - Real.sin u * Real.cos u) / 2)
            ((Real.sin s) ^ 2) s := by
        intro s
        have hu : HasDerivAt (fun u ↦ u - Real.pi / 2 - Real.sin u * Real.cos u)
            (1 - (Real.cos s * Real.cos s + Real.sin s * (-Real.sin s))) s :=
          ((hasDerivAt_id s).sub_const (Real.pi / 2)).sub
            ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))
        convert hu.div_const 2 using 1
        nlinarith [Real.sin_sq_add_cos_sq s]
      have hdiff3 : Differentiable ℝ (fun s ↦ sinPowIntegral s 3 -
          (s - Real.pi / 2 - Real.sin s * Real.cos s) / 2) :=
        fun s ↦ ((hasDerivAt_sinPowIntegral s 3).fun_sub (hK_deriv s)).differentiableAt
      have hc := is_const_of_deriv_eq_zero hdiff3
        (fun s ↦ by
          rw [((hasDerivAt_sinPowIntegral s 3).fun_sub (hK_deriv s)).deriv]
          simp) θ (Real.pi / 2)
      simp at hc
      linarith
    have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ 2) := Real.continuous_sin.pow 2
    have hcos_cont : Continuous (fun φ : ℝ ↦ (Real.cos φ) ^ 2) := Real.continuous_cos.pow 2
    have hadj : (∫ ϑ in (0 : ℝ)..(Real.pi / 2), (Real.sin ϑ) ^ 2) +
        (∫ ϑ in (Real.pi / 2)..θ, (Real.sin ϑ) ^ 2) =
        ∫ ϑ in (0 : ℝ)..θ, (Real.sin ϑ) ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.pi / 2))
        (hcont.intervalIntegrable (Real.pi / 2) θ)
    have hsplit : (∫ ϑ in (0 : ℝ)..θ, (Real.sin ϑ) ^ 2) =
        (∫ ϑ in (0 : ℝ)..(Real.pi / 2), (Real.sin ϑ) ^ 2) + sinPowIntegral θ 3 := by
      rw [sinPowIntegral_def, ← hadj]
    have h0pi2 : (∫ ϑ in (0 : ℝ)..(Real.pi / 2), (Real.sin ϑ) ^ 2) = Real.pi / 4 := by
      have hrefl := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ (Real.sin x) ^ 2) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
      simp only [Real.sin_pi_div_two_sub, sub_zero, sub_self] at hrefl
      have hsum : (∫ ϑ in (0 : ℝ)..(Real.pi / 2), (Real.sin ϑ) ^ 2) +
          (∫ ϑ in (0 : ℝ)..(Real.pi / 2), (Real.cos ϑ) ^ 2) = Real.pi / 2 := by
        rw [← intervalIntegral.integral_add (hcont.intervalIntegrable 0 (Real.pi / 2))
          (hcos_cont.intervalIntegrable 0 (Real.pi / 2))]
        simp_rw [Real.sin_sq_add_cos_sq]
        have h1 : (∫ _ϑ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ)) = Real.pi / 2 := by simp
        exact h1
      linarith
    rw [intervalIntegral.integral_const_mul, hsplit, h0pi2, hK3, hA3]
    field_simp [Real.pi_ne_zero]
    ring

end Papers.arxiv_2211_08236
