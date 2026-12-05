module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahnuma Islam and Akif Ibraguimov
   (Akif Ibragimov), "Einstein's Brownian motion model for chemotactic system and traveling band",
   arXiv:2201.12980, https://arxiv.org/abs/2201.12980. Original paper copyright (c) 2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Einstein's Brownian Motion Model and Jump-Moment Expansion

Formalization of Section 3 (`\label{Einstein}`) of Rahnuma Islam and Akif Ibraguimov,
*Einstein's Brownian motion model for chemotactic system and traveling band* (`arXiv:2201.12980`).

Einstein's conservation law models particle density `u(x, t)` over a collision time step `τ`
using a free-jump probability density `φ(Δ)` and a source/reaction rate `f(x, ξ)`:
`u(x, t + τ) = ∫ Δ, u(x + Δ, t) * φ(Δ) dΔ + ∫ ξ in t..(t + τ), f(x, ξ) dξ`.
Expanding `u` via second-order Taylor approximation around `x` (or around the shifted mean
position `x + Δ_e`) and passing to the diffusive scaling limit `τ → 0⁺` with drift `Δ_e = Δe₀ τ`
and variance `σ² = σ₀² τ` yields the drift-diffusion-reaction equation.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12980.Chemotaxis`:

* `jumpMean`, `jumpMean_def`, `jumpMean_smul`,
  `jumpMean_dilate`, `jumpMean_shift`,
  `integral_sub_jumpMean_mul_eq_zero`: expected free-jump length
  (`\label{axiom:Delta-e}`) with scaling, shift, and centered-moment cancellation identities.
* `jumpVariance`, `jumpVariance_def`, `jumpVariance_nonneg`,
  `jumpVariance_eq_secondMoment_sub_sq`: jump variance (`\label{sigma-b}`),
  nonnegativity, and second-moment decomposition.
* `einsteinConservationResidual`, `einsteinDiffusionResidual`: residual
  functionals for the jump-conservation law (`\label{Eins_b_sys}`) and its drift-diffusion
  approximation (`\label{final ein der}`).
* `hasDerivAt_iff_exists_caratheodory`: Carathéodory characterization of
  differentiability via slope continuity (`\label{Caratheodory}`).
* `abs_integral_jump_sub_taylor_uncentered_le`,
  `abs_integral_jump_sub_taylor_centered_le`: rigorous second-order jump integral
  Taylor remainder bounds (uncentered at `x` and centered at `x + jumpMean φ`).
* `scaledJumpKernel`, `integral_scaledJumpKernel`,
  `jumpMean_scaledJumpKernel`, `jumpVariance_scaledJumpKernel`,
  `tendsto_inv_mul_einsteinConservationResidual_sub_diffusion`,
  `tendsto_inv_mul_einsteinConservationResidual`: diffusive scaling kernel moments and
  rigorous `τ → 0⁺` derivation of `\eqref{final ein der}` from `\eqref{Eins_b_sys}`.
* `uniformJumpPDF`: normalized symmetric uniform density on `[-1, 1]` witnessing joint
  non-vacuity of all moment, regularity, and scaling hypotheses.

## Source correspondence

Formalizes `chemotaxis.tex`, Section 3 (`\label{Einstein}`):
* Eq. `\label{Eins_b_sys}`: `einsteinConservationResidual`.
* Definition `\label{axiom:Delta-e}`: `jumpMean`.
* Definition `\label{sigma-b}`: `jumpVariance`.
* Carathéodory theorem (`\label{Caratheodory}`): `hasDerivAt_iff_exists_caratheodory`.
* Jump-moment expansion (`\label{eins der}`):
  `abs_integral_jump_sub_taylor_uncentered_le` and
  `abs_integral_jump_sub_taylor_centered_le`.
* Eq. `\label{final ein der}` and diffusive limit: `einsteinDiffusionResidual`,
  `tendsto_inv_mul_einsteinConservationResidual_sub_diffusion`, and
  `tendsto_inv_mul_einsteinConservationResidual`.

Note: The informal derivation in lines 155–181 passes from `\eqref{Eins_b_sys}` to
`\eqref{final ein der}` via second-order expansion and `τ → 0⁺` diffusive scaling (`Δ_e = O(τ)`,
`σ² = O(τ)`, third moment `O(τ^{3/2})`) for normalized densities (`∫ φ = 1`), with local
right-hand measurability (`StronglyMeasurableAtFilter`) of `f(x, ·)` near `t` for the Bochner
interval integral.
-/

@[expose] public section

namespace Papers.arxiv_2201_12980.Chemotaxis

open Filter MeasureTheory Set
open scoped Topology Interval

section JumpMoments

/-- Expected value of the length of a free jump with respect to density `φ`. -/
noncomputable def jumpMean (φ : ℝ → ℝ) : ℝ :=
  ∫ Δ : ℝ, Δ * φ Δ

/-- Unfolding identity for `jumpMean`. -/
theorem jumpMean_def (φ : ℝ → ℝ) : jumpMean φ = ∫ Δ : ℝ, Δ * φ Δ :=
  rfl

/-- Scalar-multiplication homogeneity of `jumpMean`. -/
theorem jumpMean_smul (c : ℝ) (φ : ℝ → ℝ) :
    jumpMean (fun Δ ↦ c * φ Δ) = c * jumpMean φ := by
  simp only [jumpMean_def]
  have h : (fun Δ : ℝ ↦ Δ * (c * φ Δ)) = fun Δ : ℝ ↦ c • (Δ * φ Δ) := by
    ext Δ
    simp only [smul_eq_mul]
    ring
  rw [h, integral_smul, smul_eq_mul]

/-- Spatial dilation law for `jumpMean` under the mass-preserving rescaling `Δ ↦ s⁻¹ * φ (Δ / s)`
for `0 < s`. -/
theorem jumpMean_dilate {s : ℝ} (hs : 0 < s) (φ : ℝ → ℝ) :
    jumpMean (fun Δ ↦ s⁻¹ * φ (Δ / s)) = s * jumpMean φ := by
  simp only [jumpMean_def]
  have h : (fun Δ : ℝ ↦ Δ * (s⁻¹ * φ (Δ / s))) = fun Δ : ℝ ↦ (Δ / s) * φ (Δ / s) := by
    ext Δ
    ring
  rw [h, Measure.integral_comp_div (fun η : ℝ ↦ η * φ η) s, smul_eq_mul, abs_of_pos hs]

/-- Translation law for `jumpMean` when `φ` and `Δ ↦ Δ * φ Δ` are integrable. -/
theorem jumpMean_shift {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (a : ℝ) :
    jumpMean (fun Δ ↦ φ (Δ - a)) = jumpMean φ + a * ∫ Δ : ℝ, φ Δ := by
  simp only [jumpMean_def]
  have h_eq : (fun Δ : ℝ ↦ Δ * φ (Δ - a)) = fun Δ : ℝ ↦ ((Δ - a) + a) * φ (Δ - a) := by
    ext Δ
    ring
  rw [h_eq, integral_sub_right_eq_self (fun y : ℝ ↦ (y + a) * φ y) a]
  have h_split : (fun y : ℝ ↦ (y + a) * φ y) = fun y ↦ y * φ y + a * φ y := by
    ext y
    ring
  rw [h_split, integral_add hφ₁ (hφ.const_mul a), integral_const_mul]

/-- Shift law for `jumpMean` specialized to a normalized density (`∫ φ = 1`). -/
theorem jumpMean_shift_of_integral_eq_one {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hnorm : ∫ Δ : ℝ, φ Δ = 1) (a : ℝ) :
    jumpMean (fun Δ ↦ φ (Δ - a)) = jumpMean φ + a := by
  rw [jumpMean_shift hφ hφ₁ a, hnorm, mul_one]

/-- First centered moment of a normalized jump density vanishes:
`∫ Δ, (Δ - jumpMean φ) * φ Δ = 0`. -/
theorem integral_sub_jumpMean_mul_eq_zero {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hnorm : ∫ Δ : ℝ, φ Δ = 1) :
    ∫ Δ : ℝ, (Δ - jumpMean φ) * φ Δ = 0 := by
  have h_eq : (fun Δ : ℝ ↦ (Δ - jumpMean φ) * φ Δ) =
      fun Δ ↦ Δ * φ Δ - jumpMean φ * φ Δ := by
    ext Δ
    ring
  rw [h_eq, integral_sub hφ₁ (hφ.const_mul (jumpMean φ)), integral_const_mul, hnorm, mul_one,
    ← jumpMean_def, sub_self]

/-- Standard variance of a free jump with respect to density `φ`. -/
noncomputable def jumpVariance (φ : ℝ → ℝ) : ℝ :=
  ∫ Δ : ℝ, (Δ - jumpMean φ) ^ 2 * φ Δ

/-- Unfolding identity for `jumpVariance`. -/
theorem jumpVariance_def (φ : ℝ → ℝ) :
    jumpVariance φ = ∫ Δ : ℝ, (Δ - jumpMean φ) ^ 2 * φ Δ :=
  rfl

/-- Nonnegativity of `jumpVariance` for any nonnegative jump density `φ`. -/
theorem jumpVariance_nonneg {φ : ℝ → ℝ} (hφ : ∀ Δ, 0 ≤ φ Δ) : 0 ≤ jumpVariance φ :=
  integral_nonneg fun Δ ↦ mul_nonneg (sq_nonneg _) (hφ Δ)

/-- Second-moment identity: for a normalized density `φ` with integrable zero, first, and second
moments, `jumpVariance φ = (∫ Δ, Δ ^ 2 * φ Δ) - (jumpMean φ) ^ 2`. -/
theorem jumpVariance_eq_secondMoment_sub_sq {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hφ₂ : Integrable (fun Δ ↦ Δ ^ 2 * φ Δ))
    (hnorm : ∫ Δ : ℝ, φ Δ = 1) :
    jumpVariance φ = (∫ Δ : ℝ, Δ ^ 2 * φ Δ) - jumpMean φ ^ 2 := by
  simp only [jumpVariance_def]
  have h_eq : (fun Δ : ℝ ↦ (Δ - jumpMean φ) ^ 2 * φ Δ) =
      fun Δ ↦ (Δ ^ 2 * φ Δ - (2 * jumpMean φ) * (Δ * φ Δ)) + jumpMean φ ^ 2 * φ Δ := by
    ext Δ
    ring
  have h12 : Integrable (fun Δ : ℝ ↦ Δ ^ 2 * φ Δ - (2 * jumpMean φ) * (Δ * φ Δ)) :=
    hφ₂.sub (hφ₁.const_mul _)
  rw [h_eq, integral_add h12 (hφ.const_mul _),
    integral_sub hφ₂ (hφ₁.const_mul _), integral_const_mul, integral_const_mul,
    ← jumpMean_def, hnorm]
  ring

/-- Second uncentered moment expressed via variance and squared mean:
`∫ Δ, Δ ^ 2 * φ Δ = jumpVariance φ + (jumpMean φ) ^ 2`. -/
theorem integral_sq_mul_eq_jumpVariance_add_sq {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hφ₂ : Integrable (fun Δ ↦ Δ ^ 2 * φ Δ))
    (hnorm : ∫ Δ : ℝ, φ Δ = 1) :
    ∫ Δ : ℝ, Δ ^ 2 * φ Δ = jumpVariance φ + jumpMean φ ^ 2 := by
  linarith [jumpVariance_eq_secondMoment_sub_sq hφ hφ₁ hφ₂ hnorm]

end JumpMoments

section Residuals

/-- Residual of Einstein's jump-conservation law:
`u(x, t + τ) - (∫ Δ, u(x + Δ, t) * φ(Δ) dΔ + ∫ ξ in t..(t + τ), f(x, ξ) dξ)`. -/
noncomputable def einsteinConservationResidual (τ : ℝ) (φ : ℝ → ℝ) (u f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  u x (t + τ) - ((∫ Δ : ℝ, u (x + Δ) t * φ Δ) + ∫ ξ in t..(t + τ), f x ξ)

/-- Function-level unfolding identity for `einsteinConservationResidual`. -/
theorem einsteinConservationResidual_def :
    einsteinConservationResidual =
      fun (τ : ℝ) (φ : ℝ → ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) ↦
        u x (t + τ) - ((∫ Δ : ℝ, u (x + Δ) t * φ Δ) + ∫ ξ in t..(t + τ), f x ξ) :=
  rfl

/-- Evaluation lemma for `einsteinConservationResidual`. -/
@[simp, grind =]
theorem einsteinConservationResidual_apply (τ : ℝ) (φ : ℝ → ℝ) (u f : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    einsteinConservationResidual τ φ u f x t =
      u x (t + τ) - ((∫ Δ : ℝ, u (x + Δ) t * φ Δ) + ∫ ξ in t..(t + τ), f x ξ) :=
  rfl

/-- Residual of Einstein's drift-diffusion-reaction PDE step:
`τ * ∂_t u(x, t) - (Δe * ∂_x u(x, t) + ½ σSq * ∂_xx u(x, t) + ∫ ξ in t..(t + τ), f(x, ξ) dξ)`.
-/
noncomputable def einsteinDiffusionResidual (τ Δe σSq : ℝ) (u f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  τ * deriv (fun s ↦ u x s) t -
    (Δe * deriv (fun y ↦ u y t) x + (1 / 2) * σSq * deriv (deriv (fun y ↦ u y t)) x +
      ∫ ξ in t..(t + τ), f x ξ)

/-- Function-level unfolding identity for `einsteinDiffusionResidual`. -/
theorem einsteinDiffusionResidual_def :
    einsteinDiffusionResidual =
      fun (τ Δe σSq : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) ↦
        τ * deriv (fun s ↦ u x s) t -
          (Δe * deriv (fun y ↦ u y t) x + (1 / 2) * σSq * deriv (deriv (fun y ↦ u y t)) x +
            ∫ ξ in t..(t + τ), f x ξ) :=
  rfl

/-- Evaluation lemma for `einsteinDiffusionResidual`. -/
@[simp, grind =]
theorem einsteinDiffusionResidual_apply (τ Δe σSq : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) :
    einsteinDiffusionResidual τ Δe σSq u f x t =
      τ * deriv (fun s ↦ u x s) t -
        (Δe * deriv (fun y ↦ u y t) x + (1 / 2) * σSq * deriv (deriv (fun y ↦ u y t)) x +
          ∫ ξ in t..(t + τ), f x ξ) :=
  rfl

end Residuals

section CaratheodoryAndTaylorBounds

/-- **Carathéodory theorem on differentiability**: a function `g : ℝ → ℝ`
has derivative `g'` at `x` if and only if there exists a slope function `ψ : ℝ → ℝ` continuous at
`x` with `ψ x = g'` and `g y = g x + (y - x) * ψ y` for all `y : ℝ`. -/
theorem hasDerivAt_iff_exists_caratheodory {g : ℝ → ℝ} {g' x : ℝ} :
    HasDerivAt g g' x ↔
      ∃ ψ : ℝ → ℝ, ContinuousAt ψ x ∧ ψ x = g' ∧ ∀ y, g y = g x + (y - x) * ψ y := by
  constructor
  · intro hg
    refine ⟨dslope g x, continuousAt_dslope_same.mpr hg.differentiableAt, ?_, fun y ↦ ?_⟩
    · rw [dslope_same, hg.deriv]
    · have h_sub := sub_smul_dslope g x y
      rw [smul_eq_mul] at h_sub
      linarith
  · rintro ⟨ψ, hcont, hval, heq⟩
    rw [hasDerivAt_iff_tendsto_slope]
    have h_ev : slope g x =ᶠ[𝓝[≠] x] ψ := by
      refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
      rw [slope_def_field, heq y, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    refine Tendsto.congr' h_ev.symm ?_
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma abs_taylor_two_remainder_le {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 3 g)
    (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M) (x₀ y : ℝ) :
    |g y - (g x₀ + (y - x₀) * deriv g x₀ +
        (1 / 2) * (y - x₀) ^ 2 * deriv (deriv g) x₀)| ≤
      (M / 6) * |y - x₀| ^ 3 := by
  have h_bd := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 2) (M := M) (x₀ := x₀) (x := y)
    (fun t _ ↦ hg.contDiffAt) (fun t _ ↦ hM t)
  rw [TauCeti.taylorWithinEval_univ_two] at h_bd
  have h_fact : (Nat.factorial (2 + 1) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h_fact] at h_bd
  have h_eq : g y - (g x₀ + (y - x₀) * deriv g x₀ +
      (1 / 2) * (y - x₀) ^ 2 * deriv (deriv g) x₀) =
      g y - (g x₀ + deriv g x₀ * (y - x₀) + 1 / 2 * deriv (deriv g) x₀ * (y - x₀) ^ 2) := by
    ring
  rw [h_eq]
  linarith [h_bd]

private lemma abs_add_cube_le {u v : ℝ} : |u + v| ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
  have h1 : |u + v| ^ 3 ≤ (|u| + |v|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le u v) 3
  have h2 : (|u| + |v|) ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
    have hdiff : 4 * (|u| ^ 3 + |v| ^ 3) - (|u| + |v|) ^ 3 =
        3 * (|u| - |v|) ^ 2 * (|u| + |v|) := by ring
    have hnonneg : 0 ≤ 3 * (|u| - |v|) ^ 2 * (|u| + |v|) := by positivity
    linarith
  exact h1.trans h2

private lemma integrable_abs_sub_cube_mul {φ : ℝ → ℝ} (hφ_nonneg : ∀ Δ, 0 ≤ φ Δ)
    (hφ_int : Integrable φ) (hφ₃ : Integrable (fun Δ ↦ |Δ| ^ 3 * φ Δ)) (a : ℝ) :
    Integrable (fun Δ : ℝ ↦ |Δ - a| ^ 3 * φ Δ) := by
  have h_meas : AEStronglyMeasurable (fun Δ : ℝ ↦ |Δ - a| ^ 3 * φ Δ) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).aestronglyMeasurable.mul
      hφ_int.aestronglyMeasurable
  have h_dom : Integrable (fun Δ : ℝ ↦ 4 * (|Δ| ^ 3 * φ Δ + |a| ^ 3 * φ Δ)) :=
    (hφ₃.add (hφ_int.const_mul (|a| ^ 3))).const_mul 4
  refine h_dom.mono' h_meas (ae_of_all _ fun Δ ↦ ?_)
  have h0 : 0 ≤ |Δ - a| ^ 3 * φ Δ := mul_nonneg (pow_nonneg (abs_nonneg _) _) (hφ_nonneg Δ)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  have h_cube : |Δ - a| ^ 3 ≤ 4 * (|Δ| ^ 3 + |a| ^ 3) := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_cube_le (u := Δ) (v := -a)
  have h_mul := mul_le_mul_of_nonneg_right h_cube (hφ_nonneg Δ)
  linarith

/-- **Uncentered second-order jump-integral Taylor bound**: for a `C³` function `g` with
`|g'''| ≤ M` and a nonnegative normalized density `φ` having finite moments up to order `3`,
approximating `∫ g(x + Δ) φ(Δ) dΔ` by `g x + jumpMean φ · g' x + ½ (jumpVariance φ +`
`(jumpMean φ)²) · g'' x` incurs an error at most `(M / 6) ∫ |Δ|³ φ(Δ) dΔ`. -/
theorem abs_integral_jump_sub_taylor_uncentered_le {g φ : ℝ → ℝ} {x M : ℝ}
    (hg : ContDiff ℝ 3 g) (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M)
    (hφ_nonneg : ∀ Δ, 0 ≤ φ Δ) (hφ_int : Integrable φ) (hφ_norm : ∫ Δ : ℝ, φ Δ = 1)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hφ₂ : Integrable (fun Δ ↦ Δ ^ 2 * φ Δ))
    (hφ₃ : Integrable (fun Δ ↦ |Δ| ^ 3 * φ Δ))
    (hg_int : Integrable (fun Δ ↦ g (x + Δ) * φ Δ)) :
    |(∫ Δ : ℝ, g (x + Δ) * φ Δ) -
      (g x + jumpMean φ * deriv g x +
        (1 / 2) * (jumpVariance φ + jumpMean φ ^ 2) * deriv (deriv g) x)| ≤
      (M / 6) * ∫ Δ : ℝ, |Δ| ^ 3 * φ Δ := by
  let p : ℝ → ℝ := fun Δ ↦
    g x * φ Δ + deriv g x * (Δ * φ Δ) + (1 / 2 * deriv (deriv g) x) * (Δ ^ 2 * φ Δ)
  have hp_int : Integrable p :=
    ((hφ_int.const_mul _).add (hφ₁.const_mul _)).add (hφ₂.const_mul _)
  have hp_val : ∫ Δ : ℝ, p Δ =
      g x + jumpMean φ * deriv g x +
        (1 / 2) * (jumpVariance φ + jumpMean φ ^ 2) * deriv (deriv g) x := by
    have h12 : Integrable (fun Δ ↦ g x * φ Δ + deriv g x * (Δ * φ Δ)) :=
      (hφ_int.const_mul _).add (hφ₁.const_mul _)
    simp only [p]
    rw [integral_add h12 (hφ₂.const_mul _),
      integral_add (hφ_int.const_mul _) (hφ₁.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hφ_norm, ← jumpMean_def, integral_sq_mul_eq_jumpVariance_add_sq hφ_int hφ₁ hφ₂ hφ_norm]
    ring
  rw [← hp_val, ← integral_sub hg_int hp_int]
  have h_ptwise : ∀ Δ : ℝ, ‖g (x + Δ) * φ Δ - p Δ‖ ≤ (M / 6) * (|Δ| ^ 3 * φ Δ) := by
    intro Δ
    rw [Real.norm_eq_abs]
    have h_rem := abs_taylor_two_remainder_le hg hM x (x + Δ)
    have h_diff : x + Δ - x = Δ := by ring
    rw [h_diff] at h_rem
    have h_alg : g (x + Δ) * φ Δ - p Δ =
        (g (x + Δ) - (g x + Δ * deriv g x + 1 / 2 * Δ ^ 2 * deriv (deriv g) x)) * φ Δ := by
      simp only [p]
      ring
    rw [h_alg, abs_mul, abs_of_nonneg (hφ_nonneg Δ)]
    have h_mul := mul_le_mul_of_nonneg_right h_rem (hφ_nonneg Δ)
    linarith
  have h_bd := norm_integral_le_of_norm_le (hφ₃.const_mul (M / 6)) (ae_of_all _ h_ptwise)
  rwa [Real.norm_eq_abs, integral_const_mul] at h_bd

/-- **Centered second-order jump-integral Taylor bound**: expanding `u(x + Δ, t)` around the
expected landing position `x + jumpMean φ` cancels the linear term via
`integral_sub_jumpMean_mul_eq_zero`, yielding the centered variance approximation with error at most
`(M / 6) ∫ |Δ - jumpMean φ|³ φ(Δ) dΔ`. -/
theorem abs_integral_jump_sub_taylor_centered_le {g φ : ℝ → ℝ} {x M : ℝ}
    (hg : ContDiff ℝ 3 g) (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M)
    (hφ_nonneg : ∀ Δ, 0 ≤ φ Δ) (hφ_int : Integrable φ) (hφ_norm : ∫ Δ : ℝ, φ Δ = 1)
    (hφ₁ : Integrable (fun Δ ↦ Δ * φ Δ)) (hφ₂ : Integrable (fun Δ ↦ Δ ^ 2 * φ Δ))
    (hφ₃ : Integrable (fun Δ ↦ |Δ| ^ 3 * φ Δ))
    (hg_int : Integrable (fun Δ ↦ g (x + Δ) * φ Δ)) :
    |(∫ Δ : ℝ, g (x + Δ) * φ Δ) - g (x + jumpMean φ) -
      (1 / 2) * jumpVariance φ * deriv (deriv g) (x + jumpMean φ)| ≤
      (M / 6) * ∫ Δ : ℝ, |Δ - jumpMean φ| ^ 3 * φ Δ := by
  let a := jumpMean φ
  let x₀ := x + a
  let q : ℝ → ℝ := fun Δ ↦
    g x₀ * φ Δ + deriv g x₀ * ((Δ - a) * φ Δ) +
      (1 / 2 * deriv (deriv g) x₀) * ((Δ - a) ^ 2 * φ Δ)
  have h_lin_int : Integrable (fun Δ ↦ (Δ - a) * φ Δ) := by
    have h_eq : (fun Δ : ℝ ↦ (Δ - a) * φ Δ) = fun Δ ↦ Δ * φ Δ - a * φ Δ := by
      ext Δ; ring
    rw [h_eq]
    exact hφ₁.sub (hφ_int.const_mul a)
  have h_sq_int : Integrable (fun Δ ↦ (Δ - a) ^ 2 * φ Δ) := by
    have h_eq : (fun Δ : ℝ ↦ (Δ - a) ^ 2 * φ Δ) =
        fun Δ ↦ (Δ ^ 2 * φ Δ - (2 * a) * (Δ * φ Δ)) + a ^ 2 * φ Δ := by
      ext Δ; ring
    rw [h_eq]
    exact (hφ₂.sub (hφ₁.const_mul _)).add (hφ_int.const_mul _)
  have hq_int : Integrable q :=
    ((hφ_int.const_mul _).add (h_lin_int.const_mul _)).add (h_sq_int.const_mul _)
  have hq_val : ∫ Δ : ℝ, q Δ =
      g x₀ + (1 / 2) * jumpVariance φ * deriv (deriv g) x₀ := by
    have h12 : Integrable (fun Δ ↦ g x₀ * φ Δ + deriv g x₀ * ((Δ - a) * φ Δ)) :=
      (hφ_int.const_mul _).add (h_lin_int.const_mul _)
    simp only [q]
    rw [integral_add h12 (h_sq_int.const_mul _),
      integral_add (hφ_int.const_mul _) (h_lin_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hφ_norm,
      integral_sub_jumpMean_mul_eq_zero hφ_int hφ₁ hφ_norm, ← jumpVariance_def]
    ring
  have h_lhs : (∫ Δ : ℝ, g (x + Δ) * φ Δ) - g x₀ - (1 / 2) * jumpVariance φ * deriv (deriv g) x₀ =
      ∫ Δ : ℝ, (g (x + Δ) * φ Δ - q Δ) := by
    rw [integral_sub hg_int hq_int, hq_val]
    ring
  rw [h_lhs]
  have h_abs3_int : Integrable (fun Δ ↦ |Δ - a| ^ 3 * φ Δ) :=
    integrable_abs_sub_cube_mul hφ_nonneg hφ_int hφ₃ a
  have h_ptwise : ∀ Δ : ℝ, ‖g (x + Δ) * φ Δ - q Δ‖ ≤ (M / 6) * (|Δ - a| ^ 3 * φ Δ) := by
    intro Δ
    rw [Real.norm_eq_abs]
    have h_rem := abs_taylor_two_remainder_le hg hM x₀ (x + Δ)
    have h_diff : x + Δ - x₀ = Δ - a := by simp only [x₀]; ring
    rw [h_diff] at h_rem
    have h_alg : g (x + Δ) * φ Δ - q Δ =
        (g (x + Δ) - (g x₀ + (Δ - a) * deriv g x₀ +
          1 / 2 * (Δ - a) ^ 2 * deriv (deriv g) x₀)) * φ Δ := by
      simp only [q]
      ring
    rw [h_alg, abs_mul, abs_of_nonneg (hφ_nonneg Δ)]
    have h_mul := mul_le_mul_of_nonneg_right h_rem (hφ_nonneg Δ)
    linarith
  have h_bd := norm_integral_le_of_norm_le (h_abs3_int.const_mul (M / 6)) (ae_of_all _ h_ptwise)
  rwa [Real.norm_eq_abs, integral_const_mul] at h_bd

end CaratheodoryAndTaylorBounds

section DiffusiveScalingLimit

/-- Diffusively scaled jump probability density at collision interval `τ > 0` with drift rate `Δe₀`
and reference dimensionless profile `ψ`:
`scaledJumpKernel ψ Δe₀ τ Δ = (√τ)⁻¹ * ψ ((Δ - Δe₀ * τ) / √τ)`. -/
noncomputable def scaledJumpKernel (ψ : ℝ → ℝ) (Δe₀ τ Δ : ℝ) : ℝ :=
  (Real.sqrt τ)⁻¹ * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ)

/-- Function-level unfolding identity for `scaledJumpKernel`. -/
theorem scaledJumpKernel_def :
    scaledJumpKernel =
      fun (ψ : ℝ → ℝ) (Δe₀ τ Δ : ℝ) ↦ (Real.sqrt τ)⁻¹ * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ) :=
  rfl

/-- Evaluation lemma for `scaledJumpKernel`. -/
@[simp, grind =]
theorem scaledJumpKernel_apply (ψ : ℝ → ℝ) (Δe₀ τ Δ : ℝ) :
    scaledJumpKernel ψ Δe₀ τ Δ = (Real.sqrt τ)⁻¹ * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ) :=
  rfl

/-- Nonnegativity of `scaledJumpKernel` for any nonnegative profile `ψ`. -/
theorem scaledJumpKernel_nonneg {ψ : ℝ → ℝ} (hψ : ∀ η, 0 ≤ ψ η) (Δe₀ τ Δ : ℝ) :
    0 ≤ scaledJumpKernel ψ Δe₀ τ Δ := by
  rw [scaledJumpKernel_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg τ)) (hψ _)

private lemma integral_comp_sub_div {s : ℝ} (hs : 0 < s) (a : ℝ) (g : ℝ → ℝ) :
    ∫ Δ : ℝ, g ((Δ - a) / s) = s * ∫ η : ℝ, g η := by
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ g (y / s)) a,
    Measure.integral_comp_div g s, smul_eq_mul, abs_of_pos hs]

private lemma integrable_comp_sub_div {s : ℝ} (hs : 0 < s) (a : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g) :
    Integrable (fun Δ : ℝ ↦ g ((Δ - a) / s)) :=
  (hg.comp_div hs.ne').comp_sub_right a

/-- Normalization of `scaledJumpKernel` for `0 < τ` when `∫ η, ψ η = 1`. -/
theorem integral_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) :
    ∫ Δ : ℝ, scaledJumpKernel ψ Δe₀ τ Δ = 1 := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  simp only [scaledJumpKernel_apply]
  rw [integral_const_mul, integral_comp_sub_div hs (Δe₀ * τ) ψ, hψ_norm, mul_one,
    inv_mul_cancel₀ hs.ne']

/-- Integrability of `scaledJumpKernel ψ Δe₀ τ` for `0 < τ` when `ψ` is integrable. -/
theorem integrable_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_int : Integrable ψ) :
    Integrable (scaledJumpKernel ψ Δe₀ τ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [scaledJumpKernel_def]
  exact (integrable_comp_sub_div hs (Δe₀ * τ) hψ_int).const_mul (Real.sqrt τ)⁻¹

private lemma mul_scaledJumpKernel_eq (ψ : ℝ → ℝ) (Δe₀ : ℝ) {τ : ℝ} (hs : 0 < Real.sqrt τ) :
    (fun Δ : ℝ ↦ Δ * scaledJumpKernel ψ Δe₀ τ Δ) =
      fun Δ ↦ ((Δ - Δe₀ * τ) / Real.sqrt τ) * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ) +
        (Δe₀ * τ * (Real.sqrt τ)⁻¹) * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ) := by
  have hs_ne : Real.sqrt τ ≠ 0 := hs.ne'
  ext Δ
  simp only [scaledJumpKernel_apply]
  field_simp
  ring

/-- Integrability of `Δ ↦ Δ * scaledJumpKernel ψ Δe₀ τ Δ` for `0 < τ`. -/
theorem integrable_mul_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_int : Integrable ψ) (hψ₁ : Integrable (fun η ↦ η * ψ η)) :
    Integrable (fun Δ : ℝ ↦ Δ * scaledJumpKernel ψ Δe₀ τ Δ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [mul_scaledJumpKernel_eq ψ Δe₀ hs]
  exact (integrable_comp_sub_div hs (Δe₀ * τ) hψ₁).add
    ((integrable_comp_sub_div hs (Δe₀ * τ) hψ_int).const_mul _)

/-- Integrability of `Δ ↦ Δ ^ 2 * scaledJumpKernel ψ Δe₀ τ Δ` for `0 < τ`. -/
theorem integrable_sq_mul_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_int : Integrable ψ) (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ₂ : Integrable (fun η ↦ η ^ 2 * ψ η)) :
    Integrable (fun Δ : ℝ ↦ Δ ^ 2 * scaledJumpKernel ψ Δe₀ τ Δ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hs_ne : Real.sqrt τ ≠ 0 := hs.ne'
  have h_eq : (fun Δ : ℝ ↦ Δ ^ 2 * scaledJumpKernel ψ Δe₀ τ Δ) =
      fun Δ ↦ (Real.sqrt τ *
          (((Δ - Δe₀ * τ) / Real.sqrt τ) ^ 2 * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ)) +
        (2 * Δe₀ * τ) *
          (((Δ - Δe₀ * τ) / Real.sqrt τ) * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ))) +
      ((Δe₀ * τ) ^ 2 * (Real.sqrt τ)⁻¹) * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ) := by
    ext Δ
    simp only [scaledJumpKernel_apply]
    field_simp
    ring
  rw [h_eq]
  exact (((integrable_comp_sub_div hs (Δe₀ * τ) hψ₂).const_mul _).add
    ((integrable_comp_sub_div hs (Δe₀ * τ) hψ₁).const_mul _)).add
    ((integrable_comp_sub_div hs (Δe₀ * τ) hψ_int).const_mul _)

private lemma abs_sub_cube_mul_scaledJumpKernel_eq (ψ : ℝ → ℝ) (Δe₀ : ℝ) {τ : ℝ}
    (hs : 0 < Real.sqrt τ) :
    (fun Δ : ℝ ↦ |Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) =
      fun Δ ↦ Real.sqrt τ ^ 2 *
        (|(Δ - Δe₀ * τ) / Real.sqrt τ| ^ 3 * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ)) := by
  ext Δ
  simp only [scaledJumpKernel_apply, abs_div, abs_of_pos hs, div_pow]
  field_simp [hs.ne']

/-- Integrability of `Δ ↦ |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ` for `0 < τ`. -/
theorem integrable_abs_cube_mul_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η)) :
    Integrable (fun Δ : ℝ ↦ |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h_shift_int : Integrable (fun Δ : ℝ ↦ |Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) := by
    rw [abs_sub_cube_mul_scaledJumpKernel_eq ψ Δe₀ hs]
    exact (integrable_comp_sub_div hs (Δe₀ * τ) hψ₃).const_mul _
  have h_k_int : Integrable (scaledJumpKernel ψ Δe₀ τ) :=
    integrable_scaledJumpKernel Δe₀ hτ hψ_int
  have h_meas : AEStronglyMeasurable (fun Δ : ℝ ↦ |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) :=
    ((continuous_abs.pow 3).aestronglyMeasurable).mul h_k_int.aestronglyMeasurable
  have h_dom : Integrable
      (fun Δ : ℝ ↦ 4 * (|Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ +
        |Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ)) :=
    (h_shift_int.add (h_k_int.const_mul _)).const_mul 4
  refine h_dom.mono' h_meas (ae_of_all _ fun Δ ↦ ?_)
  have hk0 : 0 ≤ scaledJumpKernel ψ Δe₀ τ Δ := scaledJumpKernel_nonneg hψ_nonneg Δe₀ τ Δ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) hk0)]
  have h_cube : |Δ| ^ 3 ≤ 4 * (|Δ - Δe₀ * τ| ^ 3 + |Δe₀ * τ| ^ 3) := by
    simpa [sub_add_cancel] using abs_add_cube_le (u := Δ - Δe₀ * τ) (v := Δe₀ * τ)
  linarith [mul_le_mul_of_nonneg_right h_cube hk0]

/-- Mean jump of `scaledJumpKernel ψ Δe₀ τ` equals `Δe₀ * τ` for normalized zero-mean `ψ`. -/
theorem jumpMean_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_int : Integrable ψ) (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0) :
    jumpMean (scaledJumpKernel ψ Δe₀ τ) = Δe₀ * τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hs_ne : Real.sqrt τ ≠ 0 := hs.ne'
  rw [jumpMean_def, mul_scaledJumpKernel_eq ψ Δe₀ hs,
    integral_add (integrable_comp_sub_div hs (Δe₀ * τ) hψ₁)
      ((integrable_comp_sub_div hs (Δe₀ * τ) hψ_int).const_mul _),
    integral_comp_sub_div hs (Δe₀ * τ) (fun η : ℝ ↦ η * ψ η),
    integral_const_mul, integral_comp_sub_div hs (Δe₀ * τ) ψ,
    ← jumpMean_def, hψ_mean, hψ_norm]
  field_simp
  ring

/-- Variance of `scaledJumpKernel ψ Δe₀ τ` scales linearly as `jumpVariance ψ * τ` when `ψ` is
normalized with mean `0`. -/
theorem jumpVariance_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hψ_int : Integrable ψ) (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0) :
    jumpVariance (scaledJumpKernel ψ Δe₀ τ) = jumpVariance ψ * τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hmean := jumpMean_scaledJumpKernel Δe₀ hτ hψ_int hψ₁ hψ_norm hψ_mean
  conv_lhs => rw [jumpVariance_def, hmean]
  have h_eq : (fun Δ : ℝ ↦ (Δ - Δe₀ * τ) ^ 2 * scaledJumpKernel ψ Δe₀ τ Δ) =
      fun Δ ↦ Real.sqrt τ *
        (((Δ - Δe₀ * τ) / Real.sqrt τ) ^ 2 * ψ ((Δ - Δe₀ * τ) / Real.sqrt τ)) := by
    ext Δ
    simp only [scaledJumpKernel_apply]
    field_simp [hs.ne']
  rw [h_eq, integral_const_mul,
    integral_comp_sub_div hs (Δe₀ * τ) (fun η : ℝ ↦ η ^ 2 * ψ η)]
  have hvar : jumpVariance ψ = ∫ η : ℝ, η ^ 2 * ψ η := by
    simp [jumpVariance_def, hψ_mean]
  rw [← hvar, ← mul_assoc, ← sq, Real.sq_sqrt hτ.le, mul_comm]

/-- Third centered absolute moment of `scaledJumpKernel ψ Δe₀ τ` equals
`τ ^ (3 / 2 : ℝ) * ∫ η, |η| ^ 3 * ψ η`. -/
theorem integral_abs_sub_jumpMean_cube_mul_scaledJumpKernel {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hψ_int : Integrable ψ) (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0) :
    ∫ Δ : ℝ, |Δ - jumpMean (scaledJumpKernel ψ Δe₀ τ)| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ =
      τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hmean := jumpMean_scaledJumpKernel Δe₀ hτ hψ_int hψ₁ hψ_norm hψ_mean
  rw [hmean, abs_sub_cube_mul_scaledJumpKernel_eq ψ Δe₀ hs, integral_const_mul,
    integral_comp_sub_div hs (Δe₀ * τ) (fun η : ℝ ↦ |η| ^ 3 * ψ η), ← mul_assoc]
  have hrpow : Real.sqrt τ ^ 2 * Real.sqrt τ = τ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
    norm_num
  rw [hrpow]

private lemma integrable_bounded_contDiff_mul_scaledJumpKernel {ψ g : ℝ → ℝ} {x Δe₀ τ C : ℝ}
    (hτ : 0 < τ) (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hg_cont : Continuous g) (hg_bound : ∀ y, |g y| ≤ C) :
    Integrable (fun Δ : ℝ ↦ g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) := by
  have hk_int : Integrable (scaledJumpKernel ψ Δe₀ τ) :=
    integrable_scaledJumpKernel Δe₀ hτ hψ_int
  have h_meas : AEStronglyMeasurable (fun Δ : ℝ ↦ g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) :=
    (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.mul
      hk_int.aestronglyMeasurable
  refine (hk_int.const_mul C).mono' h_meas (ae_of_all _ fun Δ ↦ ?_)
  have hk0 : 0 ≤ scaledJumpKernel ψ Δe₀ τ Δ := scaledJumpKernel_nonneg hψ_nonneg Δe₀ τ Δ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
  exact mul_le_mul_of_nonneg_right (hg_bound (x + Δ)) hk0

private lemma tendsto_inv_mul_sub_deriv {w : ℝ → ℝ} {t : ℝ} (hw : DifferentiableAt ℝ w t) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * (w (t + τ) - w t - τ * deriv w t)) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (slope w t) (𝓝[≠] t) (𝓝 (deriv w t)) :=
    hw.hasDerivAt.tendsto_slope
  have hshift : Tendsto (fun τ : ℝ ↦ t + τ) (𝓝[>] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 0 t (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ne_of_gt (lt_add_of_pos_right t hτ)
  have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (w (t + τ) - w t)) (𝓝[>] 0) (𝓝 (deriv w t)) := by
    refine (hslope.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    simp [Function.comp_apply, slope_def_field, div_eq_inv_mul]
  have hsub := hlim.sub (tendsto_const_nhds (x := deriv w t))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp

private lemma abs_integral_scaledJumpKernel_cube_le {ψ : ℝ → ℝ} (Δe₀ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0)
    (hψ₁ : Integrable (fun η ↦ η * ψ η)) (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η)) :
    ∫ Δ : ℝ, |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ ≤
      4 * (τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η) + 4 * (|Δe₀| ^ 3 * τ ^ 3) := by
  have hk_int := integrable_scaledJumpKernel Δe₀ hτ hψ_int
  have hk_norm := integral_scaledJumpKernel Δe₀ hτ hψ_norm
  have hk₃ := integrable_abs_cube_mul_scaledJumpKernel Δe₀ hτ hψ_nonneg hψ_int hψ₃
  have hmean := jumpMean_scaledJumpKernel Δe₀ hτ hψ_int hψ₁ hψ_norm hψ_mean
  have h_cent := integral_abs_sub_jumpMean_cube_mul_scaledJumpKernel
    Δe₀ hτ hψ_int hψ₁ hψ_norm hψ_mean
  rw [hmean] at h_cent
  have h_shift_int : Integrable (fun Δ ↦ |Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) :=
    integrable_abs_sub_cube_mul (scaledJumpKernel_nonneg hψ_nonneg Δe₀ τ) hk_int hk₃ _
  have h_dom_int : Integrable
      (fun Δ : ℝ ↦ 4 * (|Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) +
        4 * (|Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ)) :=
    (h_shift_int.const_mul 4).add ((hk_int.const_mul _).const_mul 4)
  have h_le : ∫ Δ : ℝ, |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ ≤
      ∫ Δ : ℝ, (4 * (|Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) +
        4 * (|Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ)) := by
    refine integral_mono hk₃ h_dom_int fun Δ ↦ ?_
    have hk0 := scaledJumpKernel_nonneg hψ_nonneg Δe₀ τ Δ
    have h_cube : |Δ| ^ 3 ≤ 4 * (|Δ - Δe₀ * τ| ^ 3 + |Δe₀ * τ| ^ 3) := by
      simpa [sub_add_cancel] using abs_add_cube_le (u := Δ - Δe₀ * τ) (v := Δe₀ * τ)
    linarith [mul_le_mul_of_nonneg_right h_cube hk0]
  have h_eval : ∫ Δ : ℝ, (4 * (|Δ - Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ) +
      4 * (|Δe₀ * τ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ)) =
      4 * (τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η) + 4 * (|Δe₀| ^ 3 * τ ^ 3) := by
    rw [integral_add (h_shift_int.const_mul 4) ((hk_int.const_mul _).const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, h_cent, hk_norm, mul_one,
      abs_mul, abs_of_pos hτ, mul_pow]
  exact h_le.trans_eq h_eval

private lemma tendsto_inv_mul_jump_sub_expansion
    {ψ g : ℝ → ℝ} {x Δe₀ C M : ℝ}
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0)
    (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ₂ : Integrable (fun η ↦ η ^ 2 * ψ η))
    (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η))
    (hg_smooth : ContDiff ℝ 3 g) (hg_bound : ∀ y, |g y| ≤ C)
    (hg_deriv3 : ∀ y, |iteratedDeriv 3 g y| ≤ M) :
    Tendsto
      (fun τ : ℝ ↦ τ⁻¹ * ((∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
        (g x + (Δe₀ * τ) * deriv g x +
          (1 / 2) * (jumpVariance ψ * τ) * deriv (deriv g) x)))
      (𝓝[>] 0) (𝓝 0) := by
  let err : ℝ → ℝ := fun τ ↦
    (M / 6) * (4 * (τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η) +
      4 * (|Δe₀| ^ 3 * τ ^ 3)) + (1 / 2) * (Δe₀ * τ) ^ 2 * |deriv (deriv g) x|
  have h_bound_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |τ⁻¹ * ((∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
        (g x + (Δe₀ * τ) * deriv g x +
          (1 / 2) * (jumpVariance ψ * τ) * deriv (deriv g) x))| ≤
        τ⁻¹ * err τ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := hτ
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hg_deriv3 x)
    have hk_int := integrable_scaledJumpKernel Δe₀ hτ_pos hψ_int
    have hk_norm := integral_scaledJumpKernel Δe₀ hτ_pos hψ_norm
    have hk₁ := integrable_mul_scaledJumpKernel Δe₀ hτ_pos hψ_int hψ₁
    have hk₂ := integrable_sq_mul_scaledJumpKernel Δe₀ hτ_pos hψ_int hψ₁ hψ₂
    have hk₃ := integrable_abs_cube_mul_scaledJumpKernel Δe₀ hτ_pos hψ_nonneg hψ_int hψ₃
    have hkg_int := integrable_bounded_contDiff_mul_scaledJumpKernel (ψ := ψ) (g := g)
      (x := x) (Δe₀ := Δe₀) hτ_pos hψ_nonneg hψ_int hg_smooth.continuous hg_bound
    have htay := abs_integral_jump_sub_taylor_uncentered_le hg_smooth hg_deriv3
      (scaledJumpKernel_nonneg hψ_nonneg Δe₀ τ) hk_int hk_norm hk₁ hk₂ hk₃ hkg_int
    have hmean := jumpMean_scaledJumpKernel Δe₀ hτ_pos hψ_int hψ₁ hψ_norm hψ_mean
    have hvar := jumpVariance_scaledJumpKernel Δe₀ hτ_pos hψ_int hψ₁ hψ_norm hψ_mean
    rw [hmean, hvar] at htay
    have h3_bound := abs_integral_scaledJumpKernel_cube_le Δe₀ hτ_pos hψ_nonneg hψ_int
      hψ_norm hψ_mean hψ₁ hψ₃
    have h_tri : |(∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
        (g x + (Δe₀ * τ) * deriv g x +
          (1 / 2) * (jumpVariance ψ * τ) * deriv (deriv g) x)| ≤ err τ := by
      have h_split : (∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
          (g x + (Δe₀ * τ) * deriv g x +
            (1 / 2) * (jumpVariance ψ * τ) * deriv (deriv g) x) =
          ((∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
            (g x + (Δe₀ * τ) * deriv g x +
              (1 / 2) * (jumpVariance ψ * τ + (Δe₀ * τ) ^ 2) * deriv (deriv g) x)) +
          (1 / 2) * (Δe₀ * τ) ^ 2 * deriv (deriv g) x := by ring
      rw [h_split]
      refine (abs_add_le _ _).trans ?_
      have h_second : |(1 / 2) * (Δe₀ * τ) ^ 2 * deriv (deriv g) x| =
          (1 / 2) * (Δe₀ * τ) ^ 2 * |deriv (deriv g) x| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have h_first : (M / 6) * ∫ Δ : ℝ, |Δ| ^ 3 * scaledJumpKernel ψ Δe₀ τ Δ ≤
          (M / 6) * (4 * (τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η) +
            4 * (|Δe₀| ^ 3 * τ ^ 3)) :=
        mul_le_mul_of_nonneg_left h3_bound (by positivity)
      dsimp only [err]
      linarith [htay, h_first, h_second]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hτ_pos)]
    exact mul_le_mul_of_nonneg_left h_tri (inv_nonneg.mpr hτ_pos.le)
  have h_err_lim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * err τ) (𝓝[>] 0) (𝓝 0) := by
    have h_simp : (fun τ : ℝ ↦ τ⁻¹ * err τ) =ᶠ[𝓝[>] 0]
        fun τ : ℝ ↦ (M / 6) * (4 * (Real.sqrt τ * ∫ η : ℝ, |η| ^ 3 * ψ η) +
          4 * (|Δe₀| ^ 3 * τ ^ 2)) + (1 / 2) * Δe₀ ^ 2 * |deriv (deriv g) x| * τ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := hτ
      have hτ_ne : τ ≠ 0 := hτ_pos.ne'
      have hrpow : τ⁻¹ * τ ^ (3 / 2 : ℝ) = Real.sqrt τ := by
        have h32 : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
          rw [Real.sqrt_eq_rpow]
          conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
          rw [Real.rpow_add hτ_pos, Real.rpow_one]
        rw [h32, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
      simp only [err]
      calc
        τ⁻¹ * ((M / 6) * (4 * (τ ^ (3 / 2 : ℝ) * ∫ η : ℝ, |η| ^ 3 * ψ η) +
            4 * (|Δe₀| ^ 3 * τ ^ 3)) + (1 / 2) * (Δe₀ * τ) ^ 2 * |deriv (deriv g) x|)
          = (M / 6) * (4 * ((τ⁻¹ * τ ^ (3 / 2 : ℝ)) * ∫ η : ℝ, |η| ^ 3 * ψ η) +
              4 * (|Δe₀| ^ 3 * (τ⁻¹ * τ ^ 3))) +
            (1 / 2) * Δe₀ ^ 2 * |deriv (deriv g) x| * (τ⁻¹ * τ ^ 2) := by ring
        _ = (M / 6) * (4 * (Real.sqrt τ * ∫ η : ℝ, |η| ^ 3 * ψ η) + 4 * (|Δe₀| ^ 3 * τ ^ 2)) +
              (1 / 2) * Δe₀ ^ 2 * |deriv (deriv g) x| * τ := by
            rw [hrpow]
            have h3 : τ⁻¹ * τ ^ 3 = τ ^ 2 := by field_simp
            have h2 : τ⁻¹ * τ ^ 2 = τ := by field_simp
            rw [h3, h2]
    have h_cont_lim : Tendsto
        (fun τ : ℝ ↦ (M / 6) * (4 * (Real.sqrt τ * ∫ η : ℝ, |η| ^ 3 * ψ η) +
          4 * (|Δe₀| ^ 3 * τ ^ 2)) + (1 / 2) * Δe₀ ^ 2 * |deriv (deriv g) x| * τ)
        (𝓝[>] 0) (𝓝 0) := by
      have h_sqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
        (Real.continuous_sqrt.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have h_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have h_sq : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have h0 : (M / 6) * (4 * (0 * ∫ η : ℝ, |η| ^ 3 * ψ η) + 4 * (|Δe₀| ^ 3 * 0)) +
          (1 / 2) * Δe₀ ^ 2 * |deriv (deriv g) x| * 0 = 0 := by ring
      conv_rhs => rw [← h0]
      exact (((h_sqrt.mul tendsto_const_nhds).const_mul 4).add
        ((h_sq.const_mul (|Δe₀| ^ 3)).const_mul 4)).const_mul (M / 6) |>.add
        (h_id.const_mul _)
    exact h_cont_lim.congr' h_simp.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_err_lim.neg) h_err_lim ?_ ?_
  · filter_upwards [h_bound_ev] with τ hτ
    linarith [neg_abs_le (τ⁻¹ * ((∫ Δ : ℝ, g (x + Δ) * scaledJumpKernel ψ Δe₀ τ Δ) -
      (g x + (Δe₀ * τ) * deriv g x + (1 / 2) * (jumpVariance ψ * τ) * deriv (deriv g) x)))]
  · filter_upwards [h_bound_ev] with τ hτ
    exact (le_abs_self _).trans hτ

/-- **Diffusive scaling limit of the conservation-minus-diffusion residual (`τ → 0⁺`)**:
for a nonnegative normalized zero-mean profile `ψ` with finite third moment and a spatially `C³`
bounded density `u(·, t)` with bounded third derivative and time-differentiable `u(x, ·)` at `t`,
the scaled difference `(einsteinConservationResidual - einsteinDiffusionResidual) / τ` vanishes
as `τ → 0⁺` (the source integrals `∫ ξ in t..(t + τ), f(x, ξ) dξ` cancel identically). -/
theorem tendsto_inv_mul_einsteinConservationResidual_sub_diffusion
    {ψ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (f : ℝ → ℝ → ℝ) {x t : ℝ} (Δe₀ : ℝ) {C M : ℝ}
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0)
    (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ₂ : Integrable (fun η ↦ η ^ 2 * ψ η))
    (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η))
    (hu_smooth : ContDiff ℝ 3 (fun y ↦ u y t))
    (hu_bound : ∀ y, |u y t| ≤ C)
    (hu_deriv3 : ∀ y, |iteratedDeriv 3 (fun y ↦ u y t) y| ≤ M)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t) :
    Tendsto
      (fun τ : ℝ ↦ τ⁻¹ * (einsteinConservationResidual τ (scaledJumpKernel ψ Δe₀ τ) u f x t -
        einsteinDiffusionResidual τ (Δe₀ * τ) (jumpVariance ψ * τ) u f x t))
      (𝓝[>] 0) (𝓝 0) := by
  have h_time := tendsto_inv_mul_sub_deriv hu_time
  have h_space := tendsto_inv_mul_jump_sub_expansion (ψ := ψ) (g := fun y ↦ u y t)
    (x := x) (Δe₀ := Δe₀) (C := C) (M := M)
    hψ_nonneg hψ_int hψ_norm hψ_mean hψ₁ hψ₂ hψ₃ hu_smooth hu_bound hu_deriv3
  have h_diff := h_time.sub h_space
  rw [sub_self] at h_diff
  refine h_diff.congr fun τ ↦ ?_
  simp only [einsteinConservationResidual_apply, einsteinDiffusionResidual_apply]
  ring

private lemma tendsto_inv_mul_intervalIntegral_right {h : ℝ → ℝ} {t : ℝ}
    (hh_cont : ContinuousAt h t) (hh_meas : StronglyMeasurableAtFilter h (𝓝[>] t)) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * ∫ ξ in t..(t + τ), h ξ) (𝓝[>] 0) (𝓝 (h t)) := by
  have hu : Tendsto (fun _ : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝[≥] t) :=
    tendsto_const_pure.mono_right intervalIntegral.FTCFilter.pure_le
  have hv : Tendsto (fun τ : ℝ ↦ t + τ) (𝓝[>] (0 : ℝ)) (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 0 t (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (lt_add_of_pos_right t hτ).le
  have hh_lim : Tendsto h (𝓝[>] t ⊓ ae volume) (𝓝 (h t)) :=
    (hh_cont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)).mono_left inf_le_left
  have h_ftc := intervalIntegral.integral_sub_linear_isLittleO_of_tendsto_ae
    (a := t) (l := 𝓝[≥] t) (l' := 𝓝[>] t) hh_meas hh_lim hu hv
  have h_ratio := h_ftc.tendsto_div_nhds_zero
  have h_id_lim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (∫ ξ in t..(t + τ), h ξ) - h t) (𝓝[>] 0) (𝓝 0) := by
    refine h_ratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    simp only [Pi.sub_apply, add_sub_cancel_left, smul_eq_mul]
    field_simp
  simpa using h_id_lim.add (tendsto_const_nhds (x := h t))

/-- **Diffusive scaling limit deriving the drift-diffusion-reaction PDE from the jump-conservation
law (`τ → 0⁺`)**: under the same hypotheses as
`tendsto_inv_mul_einsteinConservationResidual_sub_diffusion`, together with continuity of `f(x, ·)`
at `t` and local right-hand measurability `StronglyMeasurableAtFilter (fun ξ ↦ f x ξ) (𝓝[>] t)`
(guarding the Bochner interval integral near `t`), the scaled conservation residual converges to
`∂_t u(x, t) - Δe₀ · ∂_x u(x, t) - (1 / 2) · jumpVariance ψ · ∂_xx u(x, t) - f(x, t)`. -/
theorem tendsto_inv_mul_einsteinConservationResidual
    {ψ : ℝ → ℝ} {u f : ℝ → ℝ → ℝ} {x t : ℝ} (Δe₀ : ℝ) {C M : ℝ}
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0)
    (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ₂ : Integrable (fun η ↦ η ^ 2 * ψ η))
    (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η))
    (hu_smooth : ContDiff ℝ 3 (fun y ↦ u y t))
    (hu_bound : ∀ y, |u y t| ≤ C)
    (hu_deriv3 : ∀ y, |iteratedDeriv 3 (fun y ↦ u y t) y| ≤ M)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hf_cont : ContinuousAt (fun ξ ↦ f x ξ) t)
    (hf_meas : StronglyMeasurableAtFilter (fun ξ ↦ f x ξ) (𝓝[>] t)) :
    Tendsto
      (fun τ : ℝ ↦ τ⁻¹ * einsteinConservationResidual τ (scaledJumpKernel ψ Δe₀ τ) u f x t)
      (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ u x s) t - Δe₀ * deriv (fun y ↦ u y t) x -
        (1 / 2) * jumpVariance ψ * deriv (deriv (fun y ↦ u y t)) x - f x t)) := by
  have h_sub := tendsto_inv_mul_einsteinConservationResidual_sub_diffusion
    f Δe₀ hψ_nonneg hψ_int hψ_norm hψ_mean hψ₁ hψ₂ hψ₃ hu_smooth hu_bound hu_deriv3 hu_time
  have h_src := tendsto_inv_mul_intervalIntegral_right hf_cont hf_meas
  have h_diff_lim :
      Tendsto
        (fun τ : ℝ ↦ τ⁻¹ * einsteinDiffusionResidual τ (Δe₀ * τ) (jumpVariance ψ * τ) u f x t)
        (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ u x s) t - Δe₀ * deriv (fun y ↦ u y t) x -
          (1 / 2) * jumpVariance ψ * deriv (deriv (fun y ↦ u y t)) x - f x t)) := by
    have h_const_lim : Tendsto
        (fun τ : ℝ ↦ deriv (fun s ↦ u x s) t - Δe₀ * deriv (fun y ↦ u y t) x -
          (1 / 2) * jumpVariance ψ * deriv (deriv (fun y ↦ u y t)) x -
          τ⁻¹ * ∫ ξ in t..(t + τ), f x ξ)
        (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ u x s) t - Δe₀ * deriv (fun y ↦ u y t) x -
          (1 / 2) * jumpVariance ψ * deriv (deriv (fun y ↦ u y t)) x - f x t)) :=
      tendsto_const_nhds.sub h_src
    refine h_const_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    simp only [einsteinDiffusionResidual_apply]
    field_simp
    ring
  have h_sum := h_sub.add h_diff_lim
  rw [zero_add] at h_sum
  refine h_sum.congr fun τ ↦ ?_
  ring

/-- Corollary of `tendsto_inv_mul_einsteinConservationResidual` when `f(x, ·)` is continuous on
all of `ℝ` (which automatically supplies local right-hand measurability). -/
theorem tendsto_inv_mul_einsteinConservationResidual_of_continuous
    {ψ : ℝ → ℝ} {u f : ℝ → ℝ → ℝ} {x t : ℝ} (Δe₀ : ℝ) {C M : ℝ}
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_int : Integrable ψ)
    (hψ_norm : ∫ η : ℝ, ψ η = 1) (hψ_mean : jumpMean ψ = 0)
    (hψ₁ : Integrable (fun η ↦ η * ψ η))
    (hψ₂ : Integrable (fun η ↦ η ^ 2 * ψ η))
    (hψ₃ : Integrable (fun η ↦ |η| ^ 3 * ψ η))
    (hu_smooth : ContDiff ℝ 3 (fun y ↦ u y t))
    (hu_bound : ∀ y, |u y t| ≤ C)
    (hu_deriv3 : ∀ y, |iteratedDeriv 3 (fun y ↦ u y t) y| ≤ M)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hf_cont : Continuous (fun ξ ↦ f x ξ)) :
    Tendsto
      (fun τ : ℝ ↦ τ⁻¹ * einsteinConservationResidual τ (scaledJumpKernel ψ Δe₀ τ) u f x t)
      (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ u x s) t - Δe₀ * deriv (fun y ↦ u y t) x -
        (1 / 2) * jumpVariance ψ * deriv (deriv (fun y ↦ u y t)) x - f x t)) :=
  tendsto_inv_mul_einsteinConservationResidual Δe₀ hψ_nonneg hψ_int hψ_norm hψ_mean hψ₁ hψ₂ hψ₃
    hu_smooth hu_bound hu_deriv3 hu_time hf_cont.continuousAt
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝[>] t))

end DiffusiveScalingLimit

section NonVacuityWitness

/-- Symmetric uniform jump probability density on `[-1, 1]`. -/
noncomputable def uniformJumpPDF : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))

/-- Unfolding identity for `uniformJumpPDF`. -/
theorem uniformJumpPDF_def :
    uniformJumpPDF = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) :=
  rfl

/-- Evaluation lemma for `uniformJumpPDF`. -/
@[simp, grind =]
theorem uniformJumpPDF_apply (Δ : ℝ) :
    uniformJumpPDF Δ = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) Δ :=
  rfl

/-- Nonnegativity of `uniformJumpPDF`. -/
theorem uniformJumpPDF_nonneg (Δ : ℝ) : 0 ≤ uniformJumpPDF Δ := by
  rw [uniformJumpPDF_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) Δ

private lemma integrable_indicator_Icc_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) g) :=
  (integrable_indicator_iff measurableSet_Icc).2 hg.continuousOn.integrableOn_Icc

private lemma integral_indicator_Icc_eq_intervalIntegral {g : ℝ → ℝ} :
    ∫ Δ : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1) g Δ = ∫ Δ in (-1 : ℝ)..1, g Δ := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- `uniformJumpPDF` is Lebesgue integrable on `ℝ`. -/
theorem integrable_uniformJumpPDF : Integrable uniformJumpPDF := by
  simpa only [uniformJumpPDF_def] using integrable_indicator_Icc_of_continuous continuous_const

/-- `uniformJumpPDF` integrates to `1` over `ℝ`. -/
theorem integral_uniformJumpPDF : ∫ Δ : ℝ, uniformJumpPDF Δ = 1 := by
  rw [uniformJumpPDF_def, integral_indicator_Icc_eq_intervalIntegral,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private lemma mul_uniformJumpPDF_eq (w : ℝ → ℝ) :
    (fun Δ : ℝ ↦ w Δ * uniformJumpPDF Δ) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun Δ ↦ w Δ * (1 / 2 : ℝ)) := by
  ext Δ
  simp [uniformJumpPDF_apply, Set.indicator_apply]

/-- First moment integrand of `uniformJumpPDF` is integrable. -/
theorem integrable_mul_uniformJumpPDF : Integrable (fun Δ : ℝ ↦ Δ * uniformJumpPDF Δ) := by
  rw [mul_uniformJumpPDF_eq]
  exact integrable_indicator_Icc_of_continuous (continuous_id.mul continuous_const)

/-- `uniformJumpPDF` has zero mean jump (`jumpMean uniformJumpPDF = 0`). -/
theorem jumpMean_uniformJumpPDF : jumpMean uniformJumpPDF = 0 := by
  rw [jumpMean_def, mul_uniformJumpPDF_eq, integral_indicator_Icc_eq_intervalIntegral,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num

/-- Second moment integrand of `uniformJumpPDF` is integrable. -/
theorem integrable_sq_mul_uniformJumpPDF :
    Integrable (fun Δ : ℝ ↦ Δ ^ 2 * uniformJumpPDF Δ) := by
  rw [mul_uniformJumpPDF_eq]
  exact integrable_indicator_Icc_of_continuous ((continuous_id.pow 2).mul continuous_const)

/-- `uniformJumpPDF` has variance `jumpVariance uniformJumpPDF = 1 / 3`. -/
theorem jumpVariance_uniformJumpPDF : jumpVariance uniformJumpPDF = 1 / 3 := by
  rw [jumpVariance_eq_secondMoment_sub_sq integrable_uniformJumpPDF
      integrable_mul_uniformJumpPDF integrable_sq_mul_uniformJumpPDF integral_uniformJumpPDF,
    jumpMean_uniformJumpPDF, mul_uniformJumpPDF_eq, integral_indicator_Icc_eq_intervalIntegral,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

/-- Third absolute moment integrand of `uniformJumpPDF` is integrable. -/
theorem integrable_abs_cube_mul_uniformJumpPDF :
    Integrable (fun Δ : ℝ ↦ |Δ| ^ 3 * uniformJumpPDF Δ) := by
  rw [mul_uniformJumpPDF_eq]
  exact integrable_indicator_Icc_of_continuous ((continuous_abs.pow 3).mul continuous_const)

/-- Joint non-vacuity check: the diffusive scaling limit theorem applies simultaneously to
`uniformJumpPDF`, a non-polynomial bounded smooth density `u(y, s) = sin y + cos s`, nonzero
drift `Δe₀ = 1`, and reaction rate `f(y, ξ) = ξ`. -/
theorem uniformJumpPDF_scaling_witness (x t : ℝ) :
    Tendsto
      (fun τ : ℝ ↦ τ⁻¹ * einsteinConservationResidual τ (scaledJumpKernel uniformJumpPDF 1 τ)
        (fun y s ↦ Real.sin y + Real.cos s) (fun _ ξ ↦ ξ) x t)
      (𝓝[>] 0)
      (𝓝 (-Real.sin t - Real.cos x - (1 / 2) * (1 / 3) * (-Real.sin x) - t)) := by
  have hu_smooth : ContDiff ℝ 3 (fun y : ℝ ↦ Real.sin y + Real.cos t) :=
    Real.contDiff_sin.add contDiff_const
  have hu_bound : ∀ y : ℝ, |Real.sin y + Real.cos t| ≤ 1 + |Real.cos t| := fun y ↦
    (abs_add_le _ _).trans (add_le_add (Real.abs_sin_le_one y) le_rfl)
  have hu_deriv3 : ∀ y : ℝ, |iteratedDeriv 3 (fun y : ℝ ↦ Real.sin y + Real.cos t) y| ≤ 1 := by
    intro y
    have hd1 : deriv (fun z : ℝ ↦ Real.sin z + Real.cos t) = Real.cos := by
      ext z
      simp [((Real.hasDerivAt_sin z).add_const (Real.cos t)).deriv]
    have hd2 : deriv Real.cos = fun z : ℝ ↦ -Real.sin z := by
      ext z
      exact (Real.hasDerivAt_cos z).deriv
    have hd3 : deriv (fun z : ℝ ↦ -Real.sin z) = fun z : ℝ ↦ -Real.cos z := by
      ext z
      exact (Real.hasDerivAt_sin z).neg.deriv
    have h_it3 : iteratedDeriv 3 (fun z : ℝ ↦ Real.sin z + Real.cos t) y = -Real.cos y := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
    rw [h_it3, abs_neg]
    exact Real.abs_cos_le_one y
  have hu_time : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sin x + Real.cos s) t :=
    (Real.hasDerivAt_cos t).const_add (Real.sin x) |>.differentiableAt
  have h_lim := tendsto_inv_mul_einsteinConservationResidual_of_continuous
    (u := fun y s ↦ Real.sin y + Real.cos s) (f := fun _ ξ ↦ ξ) (x := x) (t := t) 1
    uniformJumpPDF_nonneg integrable_uniformJumpPDF integral_uniformJumpPDF jumpMean_uniformJumpPDF
    integrable_mul_uniformJumpPDF integrable_sq_mul_uniformJumpPDF
    integrable_abs_cube_mul_uniformJumpPDF hu_smooth hu_bound hu_deriv3 hu_time continuous_id
  have hdt : deriv (fun s : ℝ ↦ Real.sin x + Real.cos s) t = -Real.sin t := by
    simp [((Real.hasDerivAt_cos t).const_add (Real.sin x)).deriv]
  have hdx : deriv (fun y : ℝ ↦ Real.sin y + Real.cos t) x = Real.cos x := by
    simp [((Real.hasDerivAt_sin x).add_const (Real.cos t)).deriv]
  have hdxx : deriv (deriv (fun y : ℝ ↦ Real.sin y + Real.cos t)) x = -Real.sin x := by
    have h1 : deriv (fun y : ℝ ↦ Real.sin y + Real.cos t) = Real.cos := by
      ext y
      simp [((Real.hasDerivAt_sin y).add_const (Real.cos t)).deriv]
    rw [h1]
    exact (Real.hasDerivAt_cos x).deriv
  simpa only [jumpVariance_uniformJumpPDF, hdt, hdx, hdxx, one_mul] using h_lim

end NonVacuityWitness

end Papers.arxiv_2201_12980.Chemotaxis
