module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Nauryz, "Nonlinear Stefan Problem for
   one-phase generalized heat equation with heat flux and convective boundary condition",
   arXiv:2207.09104 (2022-07-19), https://arxiv.org/abs/2207.09104. Original paper copyright (c)
   2022 T. A. Nauryz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Core Definitions and Kernels

Foundational definitions and analytic APIs for T. A. Nauryz, *Nonlinear Stefan Problem for
one-phase generalized heat equation with heat flux and convective boundary condition*
(`main.tex`, `arXiv:2207.09104`).

## Main declarations

- **Metallic vapour zone**: `Papers.arxiv_2207_09104.vapourBoundary`,
  `Papers.arxiv_2207_09104.vapourTemp`,
  `Papers.arxiv_2207_09104.vapourTemp_flux_balance_iff`,
  `Papers.arxiv_2207_09104.exists_pos_vapourParam`,
  `Papers.arxiv_2207_09104.exists_pos_vapourParam_lt`.
- **Similarity coordinates and dimensionless maps**: `Papers.arxiv_2207_09104.similarityVar`,
  `Papers.arxiv_2207_09104.dimlessHeatFluxTemp`,
  `Papers.arxiv_2207_09104.dimlessConvectiveTemp`,
  `Papers.arxiv_2207_09104.dimlessThermalCond`, `Papers.arxiv_2207_09104.dimlessHeatCap`.
- **PDE and ODE boundary value predicates**: `Papers.arxiv_2207_09104.IsHeatFluxStefanSol`,
  `Papers.arxiv_2207_09104.IsHeatFluxDimlessStefanSol`,
  `Papers.arxiv_2207_09104.IsConvectiveStefanSol`,
  `Papers.arxiv_2207_09104.IsConvectiveDimlessStefanSol`,
  `Papers.arxiv_2207_09104.IsHeatFluxODEBVP`,
  `Papers.arxiv_2207_09104.IsConvectiveODEBVP`.
- **Boundedness and Lipschitz coefficient hypotheses**:
  `Papers.arxiv_2207_09104.IsCoeffBoundedLipschitz`,
  `Papers.arxiv_2207_09104.isCoeffBoundedLipschitz_const`,
  `Papers.arxiv_2207_09104.isCoeffBoundedLipschitz_clampedLinear`.
- **Tirskii kernels and auxiliary functions**: `Papers.arxiv_2207_09104.tirskiiE`,
  `Papers.arxiv_2207_09104.tirskiiPhi`, `Papers.arxiv_2207_09104.phiTilde`,
  `Papers.arxiv_2207_09104.epsHeatFlux`,
  `Papers.arxiv_2207_09104.epsConvective`, `Papers.arxiv_2207_09104.phiLower`,
  `Papers.arxiv_2207_09104.phiUpper`.

## Source correspondence

- Section 1 (`\eqref{1}`–`\eqref{9}`): `vapourBoundary`, `vapourTemp`,
  `vapourTemp_flux_balance_iff`, `exists_pos_vapourParam`, `exists_pos_vapourParam_lt`.
- Section 1 & Section 2 (`\eqref{10}`–`\eqref{14}`, `\eqref{11a}`, `\eqref{15}`–`\eqref{26}`,
  `\eqref{NL}`, `\eqref{NL2}`, `\eqref{e1}`–`\eqref{e9}`): `similarityVar`,
  `dimlessHeatFluxTemp`, `dimlessConvectiveTemp`, `dimlessThermalCond`, `dimlessHeatCap`,
  `IsHeatFluxStefanSol`, `IsHeatFluxDimlessStefanSol`, `IsConvectiveStefanSol`,
  `IsConvectiveDimlessStefanSol`, `IsHeatFluxODEBVP`, `IsConvectiveODEBVP`.
- Section 3 (`\eqref{28}`–`\eqref{29}`, `\eqref{32}`–`\eqref{38}`, `\eqref{41}`, `\eqref{e14}`):
  `IsCoeffBoundedLipschitz`, `tirskiiE`, `tirskiiPhi`, `phiTilde`, `epsHeatFlux`,
  `epsConvective`, `phiLower`, `phiUpper`.
- Section 4 (`\eqref{e20}`, `\eqref{e29}`): `isCoeffBoundedLipschitz_const`,
  `isCoeffBoundedLipschitz_clampedLinear`.

## Formalization Notes

- `\eqref{9}` (`main.tex`): states `\alpha_0^2 + D\alpha_0 + E = 0`, whereas substituting
  `\eqref{6}` and `\eqref{8}` into the heat-flux balance `\eqref{5}` yields the repaired
  quadratic `\alpha_0^2 - D\alpha_0 - E = 0` (`vapourTemp_flux_balance_iff`).
- `\eqref{e7}` (`main.tex`): evaluates the right-hand side at `u_2(\alpha(t))` rather than
  `u_2(\alpha_0)` (`IsConvectiveODEBVP`).
- `\eqref{28}` (`main.tex`): mixes dummy integration variables `s` and `v` in the integrand
  (`tirskiiPhi`).
- `\eqref{38}` (`main.tex`): defines `\epsilon(\alpha_0, z) := 2 p^* \tilde{\Phi}(\alpha_0, z)`
  using `p^*` instead of `q^*` (`epsHeatFlux`).
- `\eqref{41}` (`main.tex`): writes linear exponents in `\xi - \alpha_0` and an extra
  `\xi^* - \alpha_0` shift in `\phi_2`, whereas `\eqref{36}` gives quadratic exponents in
  `\xi^2 - \alpha_0^2` (`phiLower`, `phiUpper`).
- `\eqref{e14}` (`main.tex`): omits `2 p^*` in the numerator, substitutes the upper-bound
  parameters `(L_m, N_m, L_M)` instead of the lower-bound parameters `(L_M, N_M, L_m)`, and
  places `a` inside the square root without the `(\nu - 1)/2` exponent (`epsConvective`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open MeasureTheory Set

/-! ### 1. Vapour Zone -/

section VapourZone

/-- Boiling free boundary `\alpha(t) = 2 \alpha_0 \sqrt{t}` separating the metallic vapour
and liquid zones (`\eqref{6}`, `\eqref{22}`). -/
def vapourBoundary (α₀ t : ℝ) : ℝ := 2 * α₀ * Real.sqrt t

/-- Definitional formula for `vapourBoundary`. -/
theorem vapourBoundary_def (α₀ t : ℝ) : vapourBoundary α₀ t = 2 * α₀ * Real.sqrt t := rfl

@[simp, grind =]
theorem vapourBoundary_zero (α₀ : ℝ) : vapourBoundary α₀ 0 = 0 := by simp [vapourBoundary]

/-- Positivity of `vapourBoundary α₀ t` for `0 < α₀` and `0 < t`. -/
theorem vapourBoundary_pos {α₀ t : ℝ} (hα₀ : 0 < α₀) (ht : 0 < t) : 0 < vapourBoundary α₀ t := by
  rw [vapourBoundary_def]
  exact mul_pos (mul_pos zero_lt_two hα₀) (Real.sqrt_pos.mpr ht)

/-- Nonnegativity of `vapourBoundary α₀ t` for `0 ≤ α₀`. -/
theorem vapourBoundary_nonneg {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (t : ℝ) : 0 ≤ vapourBoundary α₀ t := by
  rw [vapourBoundary_def]
  exact mul_nonneg (mul_nonneg zero_le_two hα₀) (Real.sqrt_nonneg t)

/-- Time derivative of `vapourBoundary α₀` at `t > 0`. -/
theorem hasDerivAt_vapourBoundary {α₀ t : ℝ} (ht : 0 < t) :
    HasDerivAt (vapourBoundary α₀) (α₀ / Real.sqrt t) t := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hmul : HasDerivAt (fun τ ↦ 2 * α₀ * Real.sqrt τ)
      (2 * α₀ * (1 / (2 * Real.sqrt t))) t := hsqrt.const_mul (2 * α₀)
  refine hmul.congr_deriv ?_
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsq]

/-- Differentiability of `vapourBoundary α₀` at `t > 0`. -/
theorem differentiableAt_vapourBoundary {α₀ t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (vapourBoundary α₀) t := (hasDerivAt_vapourBoundary ht).differentiableAt

/-- Explicit value of `deriv (vapourBoundary α₀) t` for `t > 0`. -/
theorem deriv_vapourBoundary {α₀ t : ℝ} (ht : 0 < t) :
    deriv (vapourBoundary α₀) t = α₀ / Real.sqrt t := (hasDerivAt_vapourBoundary ht).deriv

/-- Parabolic temperature profile in the metallic vapour zone (`\eqref{8}`). -/
def vapourTemp (θ_im θ_b α₀ z t : ℝ) : ℝ := z ^ 2 / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im

/-- Definitional formula for `vapourTemp`. -/
theorem vapourTemp_def (θ_im θ_b α₀ z t : ℝ) :
    vapourTemp θ_im θ_b α₀ z t = z ^ 2 / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im := rfl

@[simp, grind =]
theorem vapourTemp_zero_left (θ_im θ_b α₀ t : ℝ) :
    vapourTemp θ_im θ_b α₀ 0 t = θ_im := by simp [vapourTemp_def]

/-- Boundary condition `\theta_1(\alpha(t), t) = \theta_b` at the boiling front (`\eqref{4}`). -/
theorem vapourTemp_boundary {θ_im θ_b α₀ t : ℝ} (hα₀ : α₀ ≠ 0) (ht : 0 < t) :
    vapourTemp θ_im θ_b α₀ (vapourBoundary α₀ t) t = θ_b := by
  rw [vapourTemp_def, vapourBoundary_def]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  calc
    (2 * α₀ * Real.sqrt t) ^ 2 / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im
        = (4 * α₀ ^ 2 * Real.sqrt t ^ 2) / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im := by ring
    _ = (4 * α₀ ^ 2 * t) / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im := by rw [hsq]
    _ = 1 * (θ_b - θ_im) + θ_im := by
      have hden : 4 * α₀ ^ 2 * t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα₀)) ht.ne'
      rw [div_self hden]
    _ = θ_b := by ring

/-- Spatial derivative of `vapourTemp` in `z` when `α₀ ≠ 0` and `t ≠ 0`. -/
theorem hasDerivAt_vapourTemp_z {θ_im θ_b α₀ t : ℝ} (hα₀ : α₀ ≠ 0) (ht : t ≠ 0) (z : ℝ) :
    HasDerivAt (fun w ↦ vapourTemp θ_im θ_b α₀ w t)
      (z * (θ_b - θ_im) / (2 * α₀ ^ 2 * t)) z := by
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) ((2 : ℕ) * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
  have hlin : HasDerivAt (fun w ↦ w ^ 2 / (4 * α₀ ^ 2 * t) * (θ_b - θ_im) + θ_im)
      (((2 : ℕ) * z ^ (2 - 1)) / (4 * α₀ ^ 2 * t) * (θ_b - θ_im)) z :=
    ((hpow.div_const (4 * α₀ ^ 2 * t)).mul_const (θ_b - θ_im)).add_const θ_im
  refine hlin.congr_deriv ?_
  have hden1 : 4 * α₀ ^ 2 * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα₀)) ht
  have hden2 : 2 * α₀ ^ 2 * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα₀)) ht
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hden1, hden2]
  ring

/-- Explicit `deriv` formula in `z` for `vapourTemp` when `α₀ ≠ 0` and `t ≠ 0`. -/
theorem deriv_vapourTemp_z {θ_im θ_b α₀ t : ℝ} (hα₀ : α₀ ≠ 0) (ht : t ≠ 0) (z : ℝ) :
    deriv (fun w ↦ vapourTemp θ_im θ_b α₀ w t) z = z * (θ_b - θ_im) / (2 * α₀ ^ 2 * t) :=
  (hasDerivAt_vapourTemp_z hα₀ ht z).deriv

/-- Heat-flux balance `\eqref{5}` at the boiling interface `z = \alpha(t)` holds for all `t > 0`
if and only if `\alpha_0` satisfies the repaired quadratic `\alpha_0^2 - D\alpha_0 - E = 0`
(`\eqref{9}`). -/
theorem vapourTemp_flux_balance_iff {lam_vap θ_im θ_b α₀ l_b γ_b P₀ : ℝ}
    (hα₀ : 0 < α₀) (hl_b : 0 < l_b) (hγ_b : 0 < γ_b) :
    (∀ t > 0,
        -lam_vap * deriv (fun z ↦ vapourTemp θ_im θ_b α₀ z t) (vapourBoundary α₀ t) =
          P₀ / (2 * Real.sqrt (Real.pi * t)) - l_b * γ_b * deriv (vapourBoundary α₀) t) ↔
      α₀ ^ 2 - P₀ / (2 * l_b * γ_b * Real.sqrt Real.pi) * α₀ -
        lam_vap * (θ_b - θ_im) / (l_b * γ_b) = 0 := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlg : l_b * γ_b ≠ 0 := mul_ne_zero hl_b.ne' hγ_b.ne'
  constructor
  · intro hbal
    have h1 := hbal 1 zero_lt_one
    have hd_temp : deriv (fun z ↦ vapourTemp θ_im θ_b α₀ z 1) (vapourBoundary α₀ 1) =
        (θ_b - θ_im) / α₀ := by
      rw [deriv_vapourTemp_z hα₀.ne' one_ne_zero (vapourBoundary α₀ 1), vapourBoundary_def]
      simp only [Real.sqrt_one, mul_one]
      field_simp [hα₀.ne']
    have hd_bnd : deriv (vapourBoundary α₀) 1 = α₀ := by
      rw [deriv_vapourBoundary zero_lt_one, Real.sqrt_one, div_one]
    rw [hd_temp, hd_bnd, mul_one] at h1
    field_simp [hα₀.ne', hl_b.ne', hγ_b.ne', hpi.ne'] at h1 ⊢
    linarith
  · intro hquad t ht
    have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hd_temp : deriv (fun z ↦ vapourTemp θ_im θ_b α₀ z t) (vapourBoundary α₀ t) =
        (θ_b - θ_im) / (α₀ * Real.sqrt t) := by
      rw [deriv_vapourTemp_z hα₀.ne' ht.ne' (vapourBoundary α₀ t), vapourBoundary_def]
      nth_rw 2 [← Real.sq_sqrt ht.le]
      field_simp [hα₀.ne', hsqt.ne']
    have hd_bnd : deriv (vapourBoundary α₀) t = α₀ / Real.sqrt t :=
      deriv_vapourBoundary ht
    rw [hd_temp, hd_bnd, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hα₀.ne', hlg, hpi.ne', hsqt.ne'] at hquad ⊢
    linarith

/-- Existence of a positive root `\alpha_0 = (D + \sqrt{D^2 + 4E}) / 2` to the repaired
vapour-zone quadratic `\alpha_0^2 - D\alpha_0 - E = 0` when `0 < D` and `0 ≤ D^2 + 4E`. -/
theorem exists_pos_vapourParam {D E : ℝ} (hD : 0 < D) (hdisc : 0 ≤ D ^ 2 + 4 * E) :
    ∃ α₀ > 0, α₀ ^ 2 - D * α₀ - E = 0 := by
  refine ⟨(D + Real.sqrt (D ^ 2 + 4 * E)) / 2, ?_, ?_⟩
  · exact div_pos (add_pos_of_pos_of_nonneg hD (Real.sqrt_nonneg _)) zero_lt_two
  · have hsq : Real.sqrt (D ^ 2 + 4 * E) ^ 2 = D ^ 2 + 4 * E := Real.sq_sqrt hdisc
    linarith [show ((D + Real.sqrt (D ^ 2 + 4 * E)) / 2) ^ 2 -
        D * ((D + Real.sqrt (D ^ 2 + 4 * E)) / 2) - E =
        (Real.sqrt (D ^ 2 + 4 * E) ^ 2 - (D ^ 2 + 4 * E)) / 4 by ring]

/-- In the physical regime `E < 0`, the positive root `(D + \sqrt{D^2 + 4E}) / 2` also
satisfies `α₀ < D`. -/
theorem exists_pos_vapourParam_lt {D E : ℝ} (hD : 0 < D) (hE : E < 0)
    (hdisc : 0 ≤ D ^ 2 + 4 * E) :
    ∃ α₀, 0 < α₀ ∧ α₀ < D ∧ α₀ ^ 2 - D * α₀ - E = 0 := by
  refine ⟨(D + Real.sqrt (D ^ 2 + 4 * E)) / 2, ?_, ?_, ?_⟩
  · exact div_pos (add_pos_of_pos_of_nonneg hD (Real.sqrt_nonneg _)) zero_lt_two
  · have hlt : Real.sqrt (D ^ 2 + 4 * E) < D := by
      rw [Real.sqrt_lt' hD]
      linarith
    linarith
  · have hsq : Real.sqrt (D ^ 2 + 4 * E) ^ 2 = D ^ 2 + 4 * E := Real.sq_sqrt hdisc
    linarith [show ((D + Real.sqrt (D ^ 2 + 4 * E)) / 2) ^ 2 -
        D * ((D + Real.sqrt (D ^ 2 + 4 * E)) / 2) - E =
        (Real.sqrt (D ^ 2 + 4 * E) ^ 2 - (D ^ 2 + 4 * E)) / 4 by ring]

end VapourZone

/-! ### 2. Similarity Coordinates and Dimensionless Maps -/

section SimilarityAndDimless

/-- Similarity variable `\eta = z / (2\sqrt{t})` (`\eqref{21}`). -/
def similarityVar (z t : ℝ) : ℝ := z / (2 * Real.sqrt t)

/-- Definitional formula for `similarityVar`. -/
theorem similarityVar_def (z t : ℝ) : similarityVar z t = z / (2 * Real.sqrt t) := rfl

/-- Spatial derivative of `similarityVar · t` for any `t : ℝ` (in particular `t > 0`). -/
theorem hasDerivAt_similarityVar_z (z t : ℝ) :
    HasDerivAt (fun w ↦ similarityVar w t) (1 / (2 * Real.sqrt t)) z := by
  simpa [similarityVar_def] using (hasDerivAt_id z).div_const (2 * Real.sqrt t)

/-- Time derivative of `similarityVar z ·` for `t > 0`. -/
theorem hasDerivAt_similarityVar_t (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ similarityVar z τ) (-z / (4 * t * Real.sqrt t)) t := by
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hden : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hinv := hden.inv (mul_ne_zero two_ne_zero hsqt)
  have hmul : HasDerivAt (fun τ ↦ z * (2 * Real.sqrt τ)⁻¹)
      (z * (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2)) t := hinv.const_mul z
  have hdiv : HasDerivAt (fun τ ↦ similarityVar z τ)
      (z * (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2)) t := by
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards with τ
    simp [similarityVar_def, div_eq_mul_inv]
  refine hdiv.congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt ht.le]
  field_simp [hsqt, ht.ne']
  ring

@[simp, grind =]
theorem similarityVar_vapourBoundary (α₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityVar (vapourBoundary α₀ t) t = α₀ := by
  rw [similarityVar_def, vapourBoundary_def]
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsqt]

/-- Evaluation of the similarity variable on the melting front `\beta(t) = 2\xi\sqrt{t}`
(`\eqref{22}`). -/
@[simp, grind =]
theorem similarityVar_meltingBoundary (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityVar (2 * ξ * Real.sqrt t) t = ξ := by
  rw [similarityVar_def]
  have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsqt]

/-- Dimensionless liquid temperature `(\theta - \theta_m) / \theta_m` for the heat-flux
problem (`\eqref{15}`). -/
def dimlessHeatFluxTemp (θ_m : ℝ) (θ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ := (θ z t - θ_m) / θ_m

/-- Definitional formula for `dimlessHeatFluxTemp`. -/
theorem dimlessHeatFluxTemp_def (θ_m : ℝ) (θ : ℝ → ℝ → ℝ) (z t : ℝ) :
    dimlessHeatFluxTemp θ_m θ z t = (θ z t - θ_m) / θ_m := rfl

/-- Dimensionless liquid temperature `(\theta - \theta^*) / (\theta_m - \theta^*)` for the
convective problem (`\eqref{e1}`). -/
def dimlessConvectiveTemp (θ_star θ_m : ℝ) (θ : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  (θ z t - θ_star) / (θ_m - θ_star)

/-- Definitional formula for `dimlessConvectiveTemp`. -/
theorem dimlessConvectiveTemp_def (θ_star θ_m : ℝ) (θ : ℝ → ℝ → ℝ) (z t : ℝ) :
    dimlessConvectiveTemp θ_star θ_m θ z t = (θ z t - θ_star) / (θ_m - θ_star) := rfl

/-- Dimensionless thermal conductivity `\lambda(\theta_{\mathrm{ref}} + \Delta\theta \, u) /
\lambda_0` (`\eqref{NL}`, `\eqref{NL2}`). -/
def dimlessThermalCond (lam : ℝ → ℝ) (lam₀ θ_ref Δθ u : ℝ) : ℝ := lam (θ_ref + Δθ * u) / lam₀

/-- Definitional formula for `dimlessThermalCond`. -/
theorem dimlessThermalCond_def (lam : ℝ → ℝ) (lam₀ θ_ref Δθ u : ℝ) :
    dimlessThermalCond lam lam₀ θ_ref Δθ u = lam (θ_ref + Δθ * u) / lam₀ := rfl

/-- Dimensionless volumetric heat capacity `c(\theta_{\mathrm{ref}} + \Delta\theta \, u) \,
\rho(\theta_{\mathrm{ref}} + \Delta\theta \, u) / (c_0 \rho_0)` (`\eqref{NL}`, `\eqref{NL2}`). -/
def dimlessHeatCap (c ρ : ℝ → ℝ) (c₀ ρ₀ θ_ref Δθ u : ℝ) : ℝ :=
  c (θ_ref + Δθ * u) * ρ (θ_ref + Δθ * u) / (c₀ * ρ₀)

/-- Definitional formula for `dimlessHeatCap`. -/
theorem dimlessHeatCap_def (c ρ : ℝ → ℝ) (c₀ ρ₀ θ_ref Δθ u : ℝ) :
    dimlessHeatCap c ρ c₀ ρ₀ θ_ref Δθ u =
      c (θ_ref + Δθ * u) * ρ (θ_ref + Δθ * u) / (c₀ * ρ₀) := rfl

end SimilarityAndDimless

/-! ### 3. Stefan PDE and Reduced ODE Boundary Value Predicates -/

section ProblemPredicates

/-- Classical solution predicate for the nonlinear generalized one-phase Stefan problem with
prescribed heat flux on the boiling front `z = \alpha(t)` (`\eqref{10}`–`\eqref{14}`). -/
def IsHeatFluxStefanSol (c ρ lam : ℝ → ℝ) (ν α₀ θ_m l_m γ_m P₀ : ℝ)
    (θ₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
  (∀ t > 0, ContinuousOn (fun z ↦ θ₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
  (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
    DifferentiableWithinAt ℝ (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ θ₂ z τ) t) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
    HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
      (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z) ∧
  (∀ t > 0,
    -lam (θ₂ (vapourBoundary α₀ t) t) *
        derivWithin (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
      P₀ * Real.exp (-α₀ ^ 2) / (2 * Real.sqrt (Real.pi * t))) ∧
  (∀ t > 0, θ₂ (β t) t = θ_m) ∧
  (∀ t > 0,
    -lam (θ₂ (β t) t) * derivWithin (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
      l_m * γ_m * deriv β t)

@[simp, grind =]
theorem isHeatFluxStefanSol_iff (c ρ lam : ℝ → ℝ) (ν α₀ θ_m l_m γ_m P₀ : ℝ)
    (θ₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsHeatFluxStefanSol c ρ lam ν α₀ θ_m l_m γ_m P₀ θ₂ β ↔
      β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ θ₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ θ₂ z τ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
          (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z) ∧
      (∀ t > 0, -lam (θ₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ θ₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
        P₀ * Real.exp (-α₀ ^ 2) / (2 * Real.sqrt (Real.pi * t))) ∧
      (∀ t > 0, θ₂ (β t) t = θ_m) ∧
      (∀ t > 0, -lam (θ₂ (β t) t) *
          derivWithin (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
        l_m * γ_m * deriv β t) := Iff.rfl

/-- Dimensionless solution predicate for the generalized one-phase Stefan problem with
prescribed heat flux on `z = \alpha(t)` (`\eqref{16}`–`\eqref{20}`). -/
def IsHeatFluxDimlessStefanSol (L_bar N_bar : ℝ → ℝ) (a ν α₀ fluxConst stefanConst : ℝ)
    (T₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
  (∀ t > 0, ContinuousOn (fun z ↦ T₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
  (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
    DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ T₂ z τ) t) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
    HasDerivAt (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w))
      (N_bar (T₂ z t) * z ^ ν * deriv (fun τ ↦ T₂ z τ) t) z) ∧
  (∀ t > 0, L_bar (T₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ T₂ w t)
      (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) = -fluxConst / Real.sqrt t) ∧
  (∀ t > 0, T₂ (β t) t = 0) ∧
  (∀ t > 0, L_bar (T₂ (β t) t) *
      derivWithin (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
    -stefanConst * deriv β t)

@[simp, grind =]
theorem isHeatFluxDimlessStefanSol_iff (L_bar N_bar : ℝ → ℝ) (a ν α₀ fluxConst stefanConst : ℝ)
    (T₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsHeatFluxDimlessStefanSol L_bar N_bar a ν α₀ fluxConst stefanConst T₂ β ↔
      β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ T₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ T₂ z τ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w))
          (N_bar (T₂ z t) * z ^ ν * deriv (fun τ ↦ T₂ z τ) t) z) ∧
      (∀ t > 0, L_bar (T₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ T₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) = -fluxConst / Real.sqrt t) ∧
      (∀ t > 0, T₂ (β t) t = 0) ∧
      (∀ t > 0, L_bar (T₂ (β t) t) *
          derivWithin (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
        -stefanConst * deriv β t) := Iff.rfl

/-- Classical solution predicate for the nonlinear generalized one-phase Stefan problem with
convective boundary condition at `z = \alpha(t)` (`\eqref{10}`, `\eqref{11a}`,
`\eqref{12}`–`\eqref{14}`). -/
def IsConvectiveStefanSol (c ρ lam : ℝ → ℝ) (ν α₀ θ_m θ_star l_m γ_m q : ℝ)
    (θ₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
  (∀ t > 0, ContinuousOn (fun z ↦ θ₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
  (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
    DifferentiableWithinAt ℝ (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ θ₂ z τ) t) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
    HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
      (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z) ∧
  (∀ t > 0, lam (θ₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ θ₂ w t)
      (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
    q / (2 * Real.sqrt (Real.pi * t)) * (θ₂ (vapourBoundary α₀ t) t - θ_star)) ∧
  (∀ t > 0, θ₂ (β t) t = θ_m) ∧
  (∀ t > 0, -lam (θ₂ (β t) t) *
      derivWithin (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
    l_m * γ_m * deriv β t)

@[simp, grind =]
theorem isConvectiveStefanSol_iff (c ρ lam : ℝ → ℝ) (ν α₀ θ_m θ_star l_m γ_m q : ℝ)
    (θ₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsConvectiveStefanSol c ρ lam ν α₀ θ_m θ_star l_m γ_m q θ₂ β ↔
      β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ θ₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ θ₂ z τ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt (fun w ↦ lam (θ₂ w t) * w ^ ν * deriv (fun y ↦ θ₂ y t) w)
          (c (θ₂ z t) * ρ (θ₂ z t) * z ^ ν * deriv (fun τ ↦ θ₂ z τ) t) z) ∧
      (∀ t > 0, lam (θ₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ θ₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
        q / (2 * Real.sqrt (Real.pi * t)) * (θ₂ (vapourBoundary α₀ t) t - θ_star)) ∧
      (∀ t > 0, θ₂ (β t) t = θ_m) ∧
      (∀ t > 0, -lam (θ₂ (β t) t) *
          derivWithin (fun w ↦ θ₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
        l_m * γ_m * deriv β t) := Iff.rfl

/-- Dimensionless solution predicate for the generalized one-phase Stefan problem with
convective boundary condition at `z = \alpha(t)` (`\eqref{e2}`–`\eqref{e6}`). -/
def IsConvectiveDimlessStefanSol (L_bar N_bar : ℝ → ℝ) (a ν α₀ q_dim ste : ℝ)
    (T₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
  (∀ t > 0, ContinuousOn (fun z ↦ T₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
  (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
    DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ T₂ z τ) t) ∧
  (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
    HasDerivAt (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w))
      (N_bar (T₂ z t) * z ^ ν * deriv (fun τ ↦ T₂ z τ) t) z) ∧
  (∀ t > 0, L_bar (T₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ T₂ w t)
      (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
    q_dim / Real.sqrt t * T₂ (vapourBoundary α₀ t) t) ∧
  (∀ t > 0, T₂ (β t) t = 1) ∧
  (∀ t > 0, L_bar (T₂ (β t) t) *
      derivWithin (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
    deriv β t / (a * ste))

@[simp, grind =]
theorem isConvectiveDimlessStefanSol_iff (L_bar N_bar : ℝ → ℝ) (a ν α₀ q_dim ste : ℝ)
    (T₂ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsConvectiveDimlessStefanSol L_bar N_bar a ν α₀ q_dim ste T₂ β ↔
      β 0 = 0 ∧ (∀ t > 0, vapourBoundary α₀ t < β t) ∧ (∀ t > 0, DifferentiableAt ℝ β t) ∧
      (∀ t > 0, ContinuousOn (fun z ↦ T₂ z t) (Icc (vapourBoundary α₀ t) (β t))) ∧
      (∀ t > 0, ∀ z ∈ Icc (vapourBoundary α₀ t) (β t),
        DifferentiableWithinAt ℝ (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) z) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t), DifferentiableAt ℝ (fun τ ↦ T₂ z τ) t) ∧
      (∀ t > 0, ∀ z ∈ Ioo (vapourBoundary α₀ t) (β t),
        HasDerivAt (fun w ↦ a * (L_bar (T₂ w t) * w ^ ν * deriv (fun y ↦ T₂ y t) w))
          (N_bar (T₂ z t) * z ^ ν * deriv (fun τ ↦ T₂ z τ) t) z) ∧
      (∀ t > 0, L_bar (T₂ (vapourBoundary α₀ t) t) * derivWithin (fun w ↦ T₂ w t)
          (Icc (vapourBoundary α₀ t) (β t)) (vapourBoundary α₀ t) =
        q_dim / Real.sqrt t * T₂ (vapourBoundary α₀ t) t) ∧
      (∀ t > 0, T₂ (β t) t = 1) ∧
      (∀ t > 0, L_bar (T₂ (β t) t) *
          derivWithin (fun w ↦ T₂ w t) (Icc (vapourBoundary α₀ t) (β t)) (β t) =
        deriv β t / (a * ste)) := Iff.rfl

/-- Similarity ODE boundary value problem on `[\alpha_0, \xi]` for the heat-flux Stefan
problem (`\eqref{23}`–`\eqref{26}`). -/
def IsHeatFluxODEBVP (L_star N_star : ℝ → ℝ) (a ν α₀ q_star M ξ : ℝ) (u₂ : ℝ → ℝ) : Prop :=
  α₀ < ξ ∧ (∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η) ∧
  (∀ η ∈ Icc α₀ ξ,
    HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
      (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) ∧
  L_star (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ = -q_star ∧ u₂ ξ = 0 ∧
  derivWithin u₂ (Icc α₀ ξ) ξ = -M * ξ

@[simp, grind =]
theorem isHeatFluxODEBVP_iff (L_star N_star : ℝ → ℝ) (a ν α₀ q_star M ξ : ℝ) (u₂ : ℝ → ℝ) :
    IsHeatFluxODEBVP L_star N_star a ν α₀ q_star M ξ u₂ ↔
      α₀ < ξ ∧ (∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η) ∧
      (∀ η ∈ Icc α₀ ξ,
        HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
          (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η)
          (Icc α₀ ξ) η) ∧
      L_star (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ = -q_star ∧ u₂ ξ = 0 ∧
      derivWithin u₂ (Icc α₀ ξ) ξ = -M * ξ := Iff.rfl

/-- Similarity ODE boundary value problem on `[\alpha_0, \xi]` for the convective Stefan
problem (`\eqref{e6}`–`\eqref{e9}`, repaired to evaluate `\eqref{e7}` at `\alpha_0`). -/
def IsConvectiveODEBVP (L_star N_star : ℝ → ℝ) (a ν α₀ p_star ste ξ : ℝ)
    (u₂ : ℝ → ℝ) : Prop :=
  α₀ < ξ ∧ (∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η) ∧
  (∀ η ∈ Icc α₀ ξ,
    HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
      (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η) (Icc α₀ ξ) η) ∧
  L_star (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ = p_star * u₂ α₀ ∧ u₂ ξ = 1 ∧
  L_star (u₂ ξ) * derivWithin u₂ (Icc α₀ ξ) ξ = 2 * ξ / (a * ste)

@[simp, grind =]
theorem isConvectiveODEBVP_iff (L_star N_star : ℝ → ℝ) (a ν α₀ p_star ste ξ : ℝ)
    (u₂ : ℝ → ℝ) :
    IsConvectiveODEBVP L_star N_star a ν α₀ p_star ste ξ u₂ ↔
      α₀ < ξ ∧ (∀ η ∈ Icc α₀ ξ, DifferentiableWithinAt ℝ u₂ (Icc α₀ ξ) η) ∧
      (∀ η ∈ Icc α₀ ξ,
        HasDerivWithinAt (fun s ↦ L_star (u₂ s) * s ^ ν * derivWithin u₂ (Icc α₀ ξ) s)
          (-(2 / a) * η ^ (ν + 1) * N_star (u₂ η) * derivWithin u₂ (Icc α₀ ξ) η)
          (Icc α₀ ξ) η) ∧
      L_star (u₂ α₀) * derivWithin u₂ (Icc α₀ ξ) α₀ = p_star * u₂ α₀ ∧ u₂ ξ = 1 ∧
      L_star (u₂ ξ) * derivWithin u₂ (Icc α₀ ξ) ξ = 2 * ξ / (a * ste) := Iff.rfl

end ProblemPredicates

/-! ### 4. Coefficient Bounds and Lipschitz Hypotheses -/

section CoeffAssumptions

/-- Uniform positive lower/upper bounds and global Lipschitz continuity for dimensionless
thermal conductivity `L^*` and heat capacity `N^*` (`\eqref{32}`–`\eqref{35}`). -/
def IsCoeffBoundedLipschitz (L_star N_star : ℝ → ℝ)
    (L_m L_M L_bar N_m N_M N_bar : ℝ) : Prop :=
  0 < L_m ∧ L_m ≤ L_M ∧ 0 ≤ L_bar ∧
  0 < N_m ∧ N_m ≤ N_M ∧ 0 ≤ N_bar ∧
  (∀ y, L_m ≤ L_star y ∧ L_star y ≤ L_M) ∧
  (∀ y, N_m ≤ N_star y ∧ N_star y ≤ N_M) ∧
  (∀ y₁ y₂, |L_star y₁ - L_star y₂| ≤ L_bar * |y₁ - y₂|) ∧
  (∀ y₁ y₂, |N_star y₁ - N_star y₂| ≤ N_bar * |y₁ - y₂|)

@[simp, grind =]
theorem isCoeffBoundedLipschitz_iff (L_star N_star : ℝ → ℝ)
    (L_m L_M L_bar N_m N_M N_bar : ℝ) :
    IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar ↔
      0 < L_m ∧ L_m ≤ L_M ∧ 0 ≤ L_bar ∧
      0 < N_m ∧ N_m ≤ N_M ∧ 0 ≤ N_bar ∧
      (∀ y, L_m ≤ L_star y ∧ L_star y ≤ L_M) ∧
      (∀ y, N_m ≤ N_star y ∧ N_star y ≤ N_M) ∧
      (∀ y₁ y₂, |L_star y₁ - L_star y₂| ≤ L_bar * |y₁ - y₂|) ∧
      (∀ y₁ y₂, |N_star y₁ - N_star y₂| ≤ N_bar * |y₁ - y₂|) :=
  Iff.rfl

namespace IsCoeffBoundedLipschitz

variable {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar : ℝ}

theorem L_m_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 < L_m := h.1
theorem L_m_le_L_M (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    L_m ≤ L_M := h.2.1
theorem L_bar_nonneg (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 ≤ L_bar := h.2.2.1
theorem N_m_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 < N_m := h.2.2.2.1
theorem N_m_le_N_M (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    N_m ≤ N_M := h.2.2.2.2.1
theorem N_bar_nonneg (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 ≤ N_bar := h.2.2.2.2.2.1
theorem le_L (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    L_m ≤ L_star y := (h.2.2.2.2.2.2.1 y).1
theorem L_le (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    L_star y ≤ L_M := (h.2.2.2.2.2.2.1 y).2
theorem le_N (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    N_m ≤ N_star y := (h.2.2.2.2.2.2.2.1 y).1
theorem N_le (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    N_star y ≤ N_M := (h.2.2.2.2.2.2.2.1 y).2
theorem L_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    0 < L_star y := lt_of_lt_of_le h.L_m_pos (h.le_L y)
theorem N_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) (y : ℝ) :
    0 < N_star y := lt_of_lt_of_le h.N_m_pos (h.le_N y)
theorem L_M_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 < L_M := lt_of_lt_of_le h.L_m_pos h.L_m_le_L_M
theorem N_M_pos (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    0 < N_M := lt_of_lt_of_le h.N_m_pos h.N_m_le_N_M
theorem L_lipschitz (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (y₁ y₂ : ℝ) : |L_star y₁ - L_star y₂| ≤ L_bar * |y₁ - y₂| := h.2.2.2.2.2.2.2.2.1 y₁ y₂
theorem N_lipschitz (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (y₁ y₂ : ℝ) : |N_star y₁ - N_star y₂| ≤ N_bar * |y₁ - y₂| := h.2.2.2.2.2.2.2.2.2 y₁ y₂

theorem continuous_L (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    Continuous L_star := by
  have hLip : LipschitzWith ⟨L_bar, h.L_bar_nonneg⟩ L_star :=
    lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact h.L_lipschitz y₁ y₂
  exact hLip.continuous

theorem continuous_N (h : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar) :
    Continuous N_star := by
  have hLip : LipschitzWith ⟨N_bar, h.N_bar_nonneg⟩ N_star :=
    lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact h.N_lipschitz y₁ y₂
  exact hLip.continuous

end IsCoeffBoundedLipschitz

/-- Constant thermal coefficients satisfy `IsCoeffBoundedLipschitz` (`\eqref{e20}`). -/
theorem isCoeffBoundedLipschitz_const {L₀ N₀ : ℝ} (hL₀ : 0 < L₀) (hN₀ : 0 < N₀) :
    IsCoeffBoundedLipschitz (fun _ ↦ L₀) (fun _ ↦ N₀) L₀ L₀ 0 N₀ N₀ 0 := by
  refine ⟨hL₀, le_rfl, le_rfl, hN₀, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Clamped linear thermal coefficients `1 + \beta \min(\max(y, 0), 1)` and
`1 + \alpha \min(\max(y, 0), 1)` satisfy `IsCoeffBoundedLipschitz` for `0 ≤ \alpha, 0 ≤ \beta`
(`\eqref{e29}`). -/
theorem isCoeffBoundedLipschitz_clampedLinear {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsCoeffBoundedLipschitz
      (fun y ↦ 1 + β * min (max y 0) 1)
      (fun y ↦ 1 + α * min (max y 0) 1)
      1 (1 + β) β 1 (1 + α) α := by
  have hclamp_nonneg : ∀ y : ℝ, 0 ≤ min (max y 0) 1 := fun y ↦ le_min (le_max_right y 0) zero_le_one
  have hclamp_le_one : ∀ y : ℝ, min (max y 0) 1 ≤ 1 := fun y ↦ min_le_right _ 1
  have hclamp_lip : ∀ y₁ y₂ : ℝ, |min (max y₁ 0) 1 - min (max y₂ 0) 1| ≤ |y₁ - y₂| := by
    intro y₁ y₂
    calc
      |min (max y₁ 0) 1 - min (max y₂ 0) 1|
          ≤ max |max y₁ 0 - max y₂ 0| |1 - 1| := abs_min_sub_min_le_max (max y₁ 0) 1 (max y₂ 0) 1
      _ = |max y₁ 0 - max y₂ 0| := by
            simp only [sub_self, abs_zero]
            exact max_eq_left (abs_nonneg _)
      _ ≤ |y₁ - y₂| := abs_max_sub_max_le_abs y₁ y₂ 0
  refine ⟨zero_lt_one, by linarith, hβ, zero_lt_one, by linarith, hα, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨by nlinarith [hclamp_nonneg y], by nlinarith [hclamp_le_one y]⟩
  · intro y
    exact ⟨by nlinarith [hclamp_nonneg y], by nlinarith [hclamp_le_one y]⟩
  · intro y₁ y₂
    calc
      |(1 + β * min (max y₁ 0) 1) - (1 + β * min (max y₂ 0) 1)|
          = β * |min (max y₁ 0) 1 - min (max y₂ 0) 1| := by
            rw [show (1 + β * min (max y₁ 0) 1) - (1 + β * min (max y₂ 0) 1) =
              β * (min (max y₁ 0) 1 - min (max y₂ 0) 1) by ring, abs_mul, abs_of_nonneg hβ]
      _ ≤ β * |y₁ - y₂| := mul_le_mul_of_nonneg_left (hclamp_lip y₁ y₂) hβ
  · intro y₁ y₂
    calc
      |(1 + α * min (max y₁ 0) 1) - (1 + α * min (max y₂ 0) 1)|
          = α * |min (max y₁ 0) 1 - min (max y₂ 0) 1| := by
            rw [show (1 + α * min (max y₁ 0) 1) - (1 + α * min (max y₂ 0) 1) =
              α * (min (max y₁ 0) 1 - min (max y₂ 0) 1) by ring, abs_mul, abs_of_nonneg hα]
      _ ≤ α * |y₁ - y₂| := mul_le_mul_of_nonneg_left (hclamp_lip y₁ y₂) hα

end CoeffAssumptions

/-! ### 5. Tirskii Kernels and Auxiliary Functions -/

section TirskiiKernels

/-- Tirskii exponential integrating factor `E(\eta, u)` (`\eqref{29}`). -/
def tirskiiE (L_star N_star : ℝ → ℝ) (a α₀ η : ℝ) (u : ℝ → ℝ) : ℝ :=
  Real.exp (-(2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)))

/-- Definitional formula for `tirskiiE`. -/
theorem tirskiiE_def (L_star N_star : ℝ → ℝ) (a α₀ η : ℝ) (u : ℝ → ℝ) :
    tirskiiE L_star N_star a α₀ η u =
      Real.exp (-(2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s))) := rfl

/-- Tirskii integral kernel `\Phi(\eta, u)` (`\eqref{28}`). -/
def tirskiiPhi (L_star N_star : ℝ → ℝ) (a ν α₀ η : ℝ) (u : ℝ → ℝ) : ℝ :=
  α₀ ^ ν * ∫ s in α₀..η, tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))

/-- Definitional formula for `tirskiiPhi`. -/
theorem tirskiiPhi_def (L_star N_star : ℝ → ℝ) (a ν α₀ η : ℝ) (u : ℝ → ℝ) :
    tirskiiPhi L_star N_star a ν α₀ η u =
      α₀ ^ ν * ∫ s in α₀..η, tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) := rfl

/-- Auxiliary Lipschitz bound function `\tilde{\Phi}(\alpha_0, \eta)` (`\eqref{37}`). -/
def phiTilde (a ν L_m L_bar N_M N_bar α₀ η : ℝ) : ℝ :=
  α₀ ^ ν / L_m ^ 2 *
    ((1 / a) * (N_bar + N_M * L_bar / L_m) *
        (η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
          2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν))) +
      L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν)))

/-- Definitional formula for `phiTilde`. -/
theorem phiTilde_def (a ν L_m L_bar N_M N_bar α₀ η : ℝ) :
    phiTilde a ν L_m L_bar N_M N_bar α₀ η =
      α₀ ^ ν / L_m ^ 2 *
        ((1 / a) * (N_bar + N_M * L_bar / L_m) *
            (η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
              2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν))) +
          L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν))) := rfl

/-- Contraction factor `\epsilon(\alpha_0, z) = 2 q^* \tilde{\Phi}(\alpha_0, z)` for the
heat-flux integral operator (`\eqref{38}`, repaired `p^* \mapsto q^*`). -/
def epsHeatFlux (a ν L_m L_bar N_M N_bar q_star α₀ z : ℝ) : ℝ :=
  2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z

/-- Definitional formula for `epsHeatFlux`. -/
theorem epsHeatFlux_def (a ν L_m L_bar N_M N_bar q_star α₀ z : ℝ) :
    epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z =
      2 * q_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z := rfl

/-- Contraction factor `\widehat{\varepsilon}(\alpha_0, z)` for the convective integral operator
(`\eqref{e14}`, repaired with `2 p^*` numerator and lower-bound parameters `L_M, N_M, L_m`). -/
def epsConvective (a ν L_m L_M L_bar N_M N_bar p_star α₀ z : ℝ) : ℝ :=
  2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z /
    (1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
      (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))))

/-- Definitional formula for `epsConvective`. -/
theorem epsConvective_def (a ν L_m L_M L_bar N_M N_bar p_star α₀ z : ℝ) :
    epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z =
      2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z /
        (1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
          (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
          (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
            TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)))) := rfl

/-- Lower envelope `\phi_1(\xi)` for the melting-front fixed-point equation (`\eqref{41}`,
repaired with quadratic exponent `\xi^2 - \alpha_0^2`). -/
def phiLower (C₀ a N_M L_m α₀ ξ : ℝ) : ℝ :=
  C₀ * Real.exp (-(N_M / (a * L_m)) * (ξ ^ 2 - α₀ ^ 2))

/-- Definitional formula for `phiLower`. -/
theorem phiLower_def (C₀ a N_M L_m α₀ ξ : ℝ) :
    phiLower C₀ a N_M L_m α₀ ξ =
      C₀ * Real.exp (-(N_M / (a * L_m)) * (ξ ^ 2 - α₀ ^ 2)) := rfl

/-- Upper envelope `\phi_2(\xi)` for the melting-front fixed-point equation (`\eqref{41}`,
repaired with quadratic exponent `\xi^2 - \alpha_0^2`). -/
def phiUpper (C₀ a N_m L_M α₀ ξ : ℝ) : ℝ :=
  C₀ * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2))

/-- Definitional formula for `phiUpper`. -/
theorem phiUpper_def (C₀ a N_m L_M α₀ ξ : ℝ) :
    phiUpper C₀ a N_m L_M α₀ ξ =
      C₀ * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) := rfl

@[simp, grind =]
theorem tirskiiE_self (L_star N_star : ℝ → ℝ) (a α₀ : ℝ) (u : ℝ → ℝ) :
    tirskiiE L_star N_star a α₀ α₀ u = 1 := by simp [tirskiiE_def]

@[simp, grind =]
theorem tirskiiPhi_self (L_star N_star : ℝ → ℝ) (a ν α₀ : ℝ) (u : ℝ → ℝ) :
    tirskiiPhi L_star N_star a ν α₀ α₀ u = 0 := by simp [tirskiiPhi_def]

@[simp, grind =]
theorem phiTilde_self {a ν L_m L_bar N_M N_bar α₀ : ℝ} (hα₀ : 0 < α₀) (hν : ν < 1) :
    phiTilde a ν L_m L_bar N_M N_bar α₀ α₀ = 0 := by
  rw [phiTilde_def]
  have h1 : 1 - ν ≠ 0 := by linarith
  have h3 : 3 - ν ≠ 0 := by linarith
  have hpow : α₀ ^ 2 * α₀ ^ (1 - ν) = α₀ ^ (3 - ν) := by
    rw [← Real.rpow_natCast α₀ 2, ← Real.rpow_add hα₀]
    congr 1
    ring
  have hbr : α₀ ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (α₀ ^ (1 - ν) / (1 - ν)) +
      2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν)) = 0 := by
    rw [← mul_div_assoc, hpow]
    field_simp [h1, h3]
    ring
  rw [hbr, sub_self, zero_div, mul_zero, mul_zero, add_zero, mul_zero]

@[simp, grind =]
theorem epsHeatFlux_self {a ν L_m L_bar N_M N_bar q_star α₀ : ℝ} (hα₀ : 0 < α₀) (hν : ν < 1) :
    epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ α₀ = 0 := by
  rw [epsHeatFlux_def, phiTilde_self hα₀ hν, mul_zero]

@[simp, grind =]
theorem epsConvective_self {a ν L_m L_M L_bar N_M N_bar p_star α₀ : ℝ}
    (hα₀ : 0 < α₀) (hν : ν < 1) :
    epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ α₀ = 0 := by
  rw [epsConvective_def, phiTilde_self hα₀ hν, mul_zero, zero_div]

@[simp, grind =]
theorem phiLower_self (C₀ a N_M L_m α₀ : ℝ) :
    phiLower C₀ a N_M L_m α₀ α₀ = C₀ := by simp [phiLower_def]

@[simp, grind =]
theorem phiUpper_self (C₀ a N_m L_M α₀ : ℝ) :
    phiUpper C₀ a N_m L_M α₀ α₀ = C₀ := by simp [phiUpper_def]

/-- Strict positivity of the Tirskii integrating factor `tirskiiE`. -/
theorem tirskiiE_pos (L_star N_star : ℝ → ℝ) (a α₀ η : ℝ) (u : ℝ → ℝ) :
    0 < tirskiiE L_star N_star a α₀ η u := Real.exp_pos _

/-- Upper bound `tirskiiE ≤ 1` on `[α₀, ∞)` when `0 < a`, `0 ≤ α₀`, and coefficients satisfy
`IsCoeffBoundedLipschitz`. -/
theorem tirskiiE_le_one {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar a α₀ η : ℝ}
    {u : ℝ → ℝ} (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hη : α₀ ≤ η) :
    tirskiiE L_star N_star a α₀ η u ≤ 1 := by
  rw [tirskiiE_def, Real.exp_le_one_iff]
  have hint : 0 ≤ ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) := by
    refine intervalIntegral.integral_nonneg hη fun s hs ↦ ?_
    exact mul_nonneg (hα₀.trans hs.1)
      (div_nonneg (hcoeff.N_pos (u s)).le (hcoeff.L_pos (u s)).le)
  have hconst : -(2 / a) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_two ha.le)
  exact mul_nonpos_of_nonpos_of_nonneg hconst hint

/-- Nonnegativity of `tirskiiPhi` on `[α₀, ∞)` for `0 ≤ α₀`. -/
theorem tirskiiPhi_nonneg {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar a ν α₀ η : ℝ}
    {u : ℝ → ℝ} (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 ≤ α₀) (hη : α₀ ≤ η) :
    0 ≤ tirskiiPhi L_star N_star a ν α₀ η u := by
  rw [tirskiiPhi_def]
  refine mul_nonneg (Real.rpow_nonneg hα₀ ν) ?_
  refine intervalIntegral.integral_nonneg hη fun s hs ↦ ?_
  exact div_nonneg (tirskiiE_pos _ _ _ _ _ _).le
    (mul_nonneg (Real.rpow_nonneg (hα₀.trans hs.1) ν) (hcoeff.L_pos (u s)).le)

/-- `tirskiiE` depends on `u` only through its restriction to `[α₀, η]` when `α₀ ≤ η`. -/
theorem tirskiiE_congrOn {L_star N_star : ℝ → ℝ} {a α₀ η : ℝ} {u v : ℝ → ℝ}
    (hη : α₀ ≤ η) (huv : EqOn u v (Icc α₀ η)) :
    tirskiiE L_star N_star a α₀ η u = tirskiiE L_star N_star a α₀ η v := by
  rw [tirskiiE_def, tirskiiE_def]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hη] at hs
  rw [huv hs]

/-- `tirskiiPhi` depends on `u` only through its restriction to `[α₀, η]` when `α₀ ≤ η`. -/
theorem tirskiiPhi_congrOn {L_star N_star : ℝ → ℝ} {a ν α₀ η : ℝ} {u v : ℝ → ℝ}
    (hη : α₀ ≤ η) (huv : EqOn u v (Icc α₀ η)) :
    tirskiiPhi L_star N_star a ν α₀ η u = tirskiiPhi L_star N_star a ν α₀ η v := by
  rw [tirskiiPhi_def, tirskiiPhi_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hη] at hs
  have hE : tirskiiE L_star N_star a α₀ s u = tirskiiE L_star N_star a α₀ s v :=
    tirskiiE_congrOn hs.1 (huv.mono (Icc_subset_Icc le_rfl hs.2))
  rw [hE, huv hs]

private theorem continuousOn_tirskiiE_integrand {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun s ↦ s * (N_star (u s) / L_star (u s))) (Icc α₀ b) := by
  refine continuousOn_id.mul ?_
  exact (hcoeff.continuous_N.comp_continuousOn hu).div
    (hcoeff.continuous_L.comp_continuousOn hu) fun s _ ↦ (hcoeff.L_pos (u s)).ne'

/-- Continuity of `η ↦ tirskiiE ... η u` on `Icc α₀ b` for `u` continuous on `Icc α₀ b`. -/
theorem continuousOn_tirskiiE {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun η ↦ tirskiiE L_star N_star a α₀ η u) (Icc α₀ b) := by
  have hint : IntegrableOn (fun s ↦ s * (N_star (u s) / L_star (u s))) (uIcc α₀ b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_tirskiiE_integrand hcoeff hu).integrableOn_Icc
  have hprim : ContinuousOn
      (fun η ↦ ∫ s in α₀..η, s * (N_star (u s) / L_star (u s))) (Icc α₀ b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval hint
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)

private theorem continuousOn_tirskiiPhi_integrand {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar : ℝ} (a ν : ℝ) {α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)))
      (Icc α₀ b) := by
  have hE : ContinuousOn (fun s ↦ tirskiiE L_star N_star a α₀ s u) (Icc α₀ b) :=
    continuousOn_tirskiiE hcoeff hab hu
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
  refine hE.div (hrpow.mul (hcoeff.continuous_L.comp_continuousOn hu)) fun s hs ↦ ?_
  exact mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hcoeff.L_pos (u s)).ne'

/-- Monotonicity of `η ↦ tirskiiPhi ... η u` on `[α₀, ∞)` for `0 < α₀` and continuous `u`. -/
theorem tirskiiPhi_mono {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ η₁ η₂ : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₁₂ : η₁ ≤ η₂) (hu : ContinuousOn u (Icc α₀ η₂)) :
    tirskiiPhi L_star N_star a ν α₀ η₁ u ≤ tirskiiPhi L_star N_star a ν α₀ η₂ u := by
  rw [tirskiiPhi_def, tirskiiPhi_def]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα₀.le ν)
  have hint : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ η₂ :=
    (continuousOn_tirskiiPhi_integrand a ν hcoeff hα₀ (h₁.trans h₁₂) hu).intervalIntegrable_of_Icc
      (h₁.trans h₁₂)
  refine intervalIntegral.integral_mono_interval le_rfl h₁ h₁₂ ?_ hint
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact div_nonneg (tirskiiE_pos _ _ _ _ _ _).le
    (mul_nonneg (Real.rpow_nonneg (hα₀.le.trans hs.1.le) ν) (hcoeff.L_pos (u s)).le)

/-- Continuity of `η ↦ tirskiiPhi ... η u` on `Icc α₀ b` for `0 < α₀` and continuous `u`. -/
theorem continuousOn_tirskiiPhi {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun η ↦ tirskiiPhi L_star N_star a ν α₀ η u) (Icc α₀ b) := by
  have hint : IntegrableOn
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) (uIcc α₀ b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_tirskiiPhi_integrand a ν hcoeff hα₀ hab hu).integrableOn_Icc
  have hprim : ContinuousOn
      (fun η ↦ ∫ s in α₀..η, tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)))
      (Icc α₀ b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval hint
  exact continuousOn_const.mul hprim

/-- Derivative within `Icc α₀ b` of `η ↦ tirskiiE ... η u` at `η ∈ Icc α₀ b`. -/
theorem hasDerivWithinAt_tirskiiE {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a α₀ b η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) (hη : η ∈ Icc α₀ b) :
    HasDerivWithinAt (fun s ↦ tirskiiE L_star N_star a α₀ s u)
      (-(2 / a) * (η * (N_star (u η) / L_star (u η))) * tirskiiE L_star N_star a α₀ η u)
      (Icc α₀ b) η := by
  have hcont := continuousOn_tirskiiE_integrand hcoeff hu
  have hint_b : IntervalIntegrable (fun s ↦ s * (N_star (u s) / L_star (u s))) volume α₀ b :=
    hcont.intervalIntegrable_of_Icc hab
  have hint : IntervalIntegrable (fun s ↦ s * (N_star (u s) / L_star (u s))) volume α₀ η :=
    hint_b.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hη))
  have hfact : Fact (η ∈ Icc α₀ b) := ⟨hη⟩
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ s * (N_star (u s) / L_star (u s)))
      (nhdsWithin η (Icc α₀ b)) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc η
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc α₀ b)
    hint hmeas (hcont η hη)
  have hmul : HasDerivWithinAt
      (fun s ↦ -(2 / a) * ∫ t in α₀..s, t * (N_star (u t) / L_star (u t)))
      (-(2 / a) * (η * (N_star (u η) / L_star (u η)))) (Icc α₀ b) η :=
    hftc.const_mul (-(2 / a))
  have hexp := hmul.exp
  refine hexp.congr_deriv ?_
  rw [tirskiiE_def, mul_comm]

/-- Explicit `derivWithin` formula for `tirskiiE` on `Icc α₀ b` when `α₀ < b`. -/
theorem derivWithin_tirskiiE {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a α₀ b η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hab : α₀ < b) (hu : ContinuousOn u (Icc α₀ b)) (hη : η ∈ Icc α₀ b) :
    derivWithin (fun s ↦ tirskiiE L_star N_star a α₀ s u) (Icc α₀ b) η =
      -(2 / a) * (η * (N_star (u η) / L_star (u η))) * tirskiiE L_star N_star a α₀ η u :=
  (hasDerivWithinAt_tirskiiE hcoeff hab.le hu hη).derivWithin (uniqueDiffOn_Icc hab η hη)

/-- Derivative within `Icc α₀ b` of `η ↦ tirskiiPhi ... η u` at `η ∈ Icc α₀ b`. -/
theorem hasDerivWithinAt_tirskiiPhi {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ b η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) (hη : η ∈ Icc α₀ b) :
    HasDerivWithinAt (fun s ↦ tirskiiPhi L_star N_star a ν α₀ s u)
      (α₀ ^ ν * tirskiiE L_star N_star a α₀ η u / (η ^ ν * L_star (u η))) (Icc α₀ b) η := by
  have hcont := continuousOn_tirskiiPhi_integrand a ν hcoeff hα₀ hab hu
  have hint_b : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ b :=
    hcont.intervalIntegrable_of_Icc hab
  have hint : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ η :=
    hint_b.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hη))
  have hfact : Fact (η ∈ Icc α₀ b) := ⟨hη⟩
  have hmeas : StronglyMeasurableAtFilter
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)))
      (nhdsWithin η (Icc α₀ b)) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc η
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc α₀ b)
    hint hmeas (hcont η hη)
  have hmul : HasDerivWithinAt (fun s ↦ tirskiiPhi L_star N_star a ν α₀ s u)
      (α₀ ^ ν * (tirskiiE L_star N_star a α₀ η u / (η ^ ν * L_star (u η)))) (Icc α₀ b) η :=
    hftc.const_mul (α₀ ^ ν)
  refine hmul.congr_deriv ?_
  exact (mul_div_assoc _ _ _).symm

/-- Explicit `derivWithin` formula for `tirskiiPhi` on `Icc α₀ b` when `α₀ < b`. -/
theorem derivWithin_tirskiiPhi {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ b η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hab : α₀ < b) (hu : ContinuousOn u (Icc α₀ b)) (hη : η ∈ Icc α₀ b) :
    derivWithin (fun s ↦ tirskiiPhi L_star N_star a ν α₀ s u) (Icc α₀ b) η =
      α₀ ^ ν * tirskiiE L_star N_star a α₀ η u / (η ^ ν * L_star (u η)) :=
  (hasDerivWithinAt_tirskiiPhi hcoeff hα₀ hab.le hu hη).derivWithin
    (uniqueDiffOn_Icc hab η hη)

end TirskiiKernels

end Papers.arxiv_2207_09104

end
