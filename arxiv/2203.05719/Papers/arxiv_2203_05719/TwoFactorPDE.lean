module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05719.VasicekBond
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-Factor Structural PDE and Numeraire Reduction

This module formalizes the two-factor structural backward parabolic PDE operator `(2.8)` / `(3.1)`
and the zero-coupon-bond numeraire reduction `(2.12)`–`(2.15)` / `(3.4)` of Hyong-Chol O,
Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing of 2 Factor Structural PDE model for a
Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

Using the default-free Vasicek zero-coupon bond `Z(r, t; T)` as numeraire via
`C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`, the two-spatial-variable PDE
`C_t + (1/2) (s_r^2 C_rr + 2 ρ s_r s_V V C_rV + s_V^2 V^2 C_VV) + θ(μ - r) C_r + r V C_V - r C = 0`
reduces identically to the one-dimensional time-dependent Black-Scholes PDE
`u_t + (1/2) σ_x(t; T)^2 x^2 u_xx = 0` at `x = V / Z(r, t; T)`, where
`σ_x(t; T)^2 = s_r^2 B̄(t, T)^2 + s_V^2 + 2 ρ s_r B̄(t, T) s_V`.

## Main declarations

* `Papers.«arxiv-2203.05719».twoFactorBondPDE`: the two-factor structural PDE operator
  in `(r, V, t)`.
* `Papers.«arxiv-2203.05719».numeraireVolSq`: the instantaneous numeraire variance `σ_x(t; T)^2`.
* `Papers.«arxiv-2203.05719».paperUnadjustedNumeraireVolSq`: the unadjusted expression
  printed in equation `(2.13)` of the preprint.
* `Papers.«arxiv-2203.05719».integratedVar`: the integrated numeraire variance
  `∫_t^T σ_x(u; T)^2 du`.
* `Papers.«arxiv-2203.05719».structuralDomain`: the solvency domain `Σ` above the default barrier.
* `Papers.«arxiv-2203.05719».twoFactorBondPDE_numeraire_transform`: exact reduction of the
  two-factor PDE `(2.8)` / `(3.1)` to the one-dimensional time-dependent Black-Scholes PDE
  `(2.15)` / `(3.4)`.
* `Papers.«arxiv-2203.05719».twoFactorBondPDE_paperUnadjusted_residual`: exact PDE residual when
  using the unadjusted sign in equation `(2.13)`.

## Source correspondence

* Assumptions 2–7, equations `(2.5)`–`(2.16)` (`main.tex`, lines
  125–196) and equation `(3.1)` (`main.tex`, lines 244–246): `twoFactorBondPDE`,
  `numeraireVolSq`, `integratedVar`, `structuralDomain`, and
  `twoFactorBondPDE_numeraire_transform`.

## Formalization notes

* Equation `(2.13)` (`main.tex:183`) writes
  `σ_x^2(t; T) = s_r^2 B̄(t, T)^2 + s_V^2 - 2 ρ s_r B̄(t, T) s_V`. Because `Z_r / Z = -B̄(t, T)`
  in equation `(2.8)` (`+ 2 ρ s_r s_V V C_{rV}`), we have `C_{rV} = +x B̄(t, T) u_{xx}`, so the
  cross-variation term carries a plus sign `+ 2 ρ s_r B̄(t, T) s_V` (`numeraireVolSq`).
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open Real Filter Topology Set MeasureTheory intervalIntegral

/-- The two-factor structural backward parabolic PDE operator `(2.8)` / `(3.1)`:
`C_t + (1 / 2) (s_r^2 C_rr + 2 ρ s_r s_V V C_rV + s_V^2 V^2 C_VV)`
`+ θ (μ - r) C_r + r V C_V - r C`. -/
noncomputable def twoFactorBondPDE (θ μ s_r s_V ρ : ℝ) (C : ℝ → ℝ → ℝ → ℝ)
    (r V t : ℝ) : ℝ :=
  deriv (fun u ↦ C r V u) t +
    1 / 2 * (s_r ^ 2 * deriv (deriv (fun x ↦ C x V t)) r +
      2 * ρ * s_r * s_V * V * deriv (fun x ↦ deriv (fun y ↦ C x y t) V) r +
      s_V ^ 2 * V ^ 2 * deriv (deriv (fun y ↦ C r y t)) V) +
    θ * (μ - r) * deriv (fun x ↦ C x V t) r +
    r * V * deriv (fun y ↦ C r y t) V -
    r * C r V t

/-- Definitional equation for `twoFactorBondPDE`. -/
theorem twoFactorBondPDE_def (θ μ s_r s_V ρ : ℝ) (C : ℝ → ℝ → ℝ → ℝ) (r V t : ℝ) :
    twoFactorBondPDE θ μ s_r s_V ρ C r V t =
      deriv (fun u ↦ C r V u) t +
        1 / 2 * (s_r ^ 2 * deriv (deriv (fun x ↦ C x V t)) r +
          2 * ρ * s_r * s_V * V * deriv (fun x ↦ deriv (fun y ↦ C x y t) V) r +
          s_V ^ 2 * V ^ 2 * deriv (deriv (fun y ↦ C r y t)) V) +
        θ * (μ - r) * deriv (fun x ↦ C x V t) r +
        r * V * deriv (fun y ↦ C r y t) V -
        r * C r V t :=
  rfl

/-- Instantaneous variance `σ_x^2(t; T) = s_r^2 B̄(t, T)^2 + s_V^2 + 2 ρ s_r B̄(t, T) s_V` of the
numeraire-deflated firm value `x_t = V_t / Z(r_t, t; T)`. -/
noncomputable def numeraireVolSq (θ s_r s_V ρ t T : ℝ) : ℝ :=
  s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 + 2 * ρ * s_r * vasicekB θ t T * s_V

/-- Definitional equation for `numeraireVolSq`. -/
theorem numeraireVolSq_def (θ s_r s_V ρ t T : ℝ) :
    numeraireVolSq θ s_r s_V ρ t T =
      s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 + 2 * ρ * s_r * vasicekB θ t T * s_V :=
  rfl

/-- Unadjusted numeraire variance expression as printed in equation `(2.13)` of `arXiv:2203.05719v1`
with `- 2 ρ s_r B̄(t, T) s_V`. -/
noncomputable def paperUnadjustedNumeraireVolSq (θ s_r s_V ρ t T : ℝ) : ℝ :=
  s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 - 2 * ρ * s_r * vasicekB θ t T * s_V

/-- Definitional equation for `paperUnadjustedNumeraireVolSq`. -/
theorem paperUnadjustedNumeraireVolSq_def (θ s_r s_V ρ t T : ℝ) :
    paperUnadjustedNumeraireVolSq θ s_r s_V ρ t T =
      s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 - 2 * ρ * s_r * vasicekB θ t T * s_V :=
  rfl

/-- Difference between the corrected `numeraireVolSq` and `paperUnadjustedNumeraireVolSq`. -/
theorem numeraireVolSq_sub_paperUnadjusted (θ s_r s_V ρ t T : ℝ) :
    numeraireVolSq θ s_r s_V ρ t T - paperUnadjustedNumeraireVolSq θ s_r s_V ρ t T =
      4 * ρ * s_r * vasicekB θ t T * s_V := by
  rw [numeraireVolSq_def, paperUnadjustedNumeraireVolSq_def]
  ring

/-- Nonnegativity `σ_x^2(t; T) ≥ 0` for all correlation coefficients `|ρ| ≤ 1` (eq. `(2.13)`). -/
theorem numeraireVolSq_nonneg {θ s_r s_V ρ t T : ℝ} (hρ : |ρ| ≤ 1) :
    0 ≤ numeraireVolSq θ s_r s_V ρ t T := by
  rw [numeraireVolSq_def]
  have hρ2 : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hdecomp : s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 + 2 * ρ * s_r * vasicekB θ t T * s_V =
      (s_r * vasicekB θ t T + ρ * s_V) ^ 2 + (1 - ρ ^ 2) * s_V ^ 2 := by
    ring
  rw [hdecomp]
  nlinarith [sq_nonneg (s_r * vasicekB θ t T + ρ * s_V), sq_nonneg s_V]

/-- Strict positivity `σ_x^2(t; T) > 0` when `|ρ| < 1` and `(s_r B̄(t, T), s_V) ≠ (0, 0)`. -/
theorem numeraireVolSq_pos {θ s_r s_V ρ t T : ℝ} (hρ : |ρ| < 1)
    (hne : s_r * vasicekB θ t T ≠ 0 ∨ s_V ≠ 0) :
    0 < numeraireVolSq θ s_r s_V ρ t T := by
  rw [numeraireVolSq_def]
  have hρ2 : ρ ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hdecomp : s_r ^ 2 * vasicekB θ t T ^ 2 + s_V ^ 2 + 2 * ρ * s_r * vasicekB θ t T * s_V =
      (s_r * vasicekB θ t T + ρ * s_V) ^ 2 + (1 - ρ ^ 2) * s_V ^ 2 := by
    ring
  rw [hdecomp]
  rcases hne with h1 | h2
  · by_cases hsV : s_V = 0
    · simp only [hsV, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sq_pos_of_ne_zero h1
    · have hpos2 : 0 < (1 - ρ ^ 2) * s_V ^ 2 := mul_pos (sub_pos.mpr hρ2) (sq_pos_of_ne_zero hsV)
      linarith [sq_nonneg (s_r * vasicekB θ t T + ρ * s_V)]
  · have hpos2 : 0 < (1 - ρ ^ 2) * s_V ^ 2 := mul_pos (sub_pos.mpr hρ2) (sq_pos_of_ne_zero h2)
    linarith [sq_nonneg (s_r * vasicekB θ t T + ρ * s_V)]

/-- When `s_r = 0`, `numeraireVolSq` reduces to constant asset variance `s_V ^ 2`. -/
@[simp]
theorem numeraireVolSq_zero_rate_vol (θ s_V ρ t T : ℝ) :
    numeraireVolSq θ 0 s_V ρ t T = s_V ^ 2 := by
  simp [numeraireVolSq_def]

/-- Continuity of `t ↦ numeraireVolSq θ s_r s_V ρ t T`. -/
theorem continuous_numeraireVolSq (θ s_r s_V ρ T : ℝ) :
    Continuous (fun t ↦ numeraireVolSq θ s_r s_V ρ t T) := by
  unfold numeraireVolSq
  have hB : Continuous (fun t ↦ vasicekB θ t T) := (contDiff_vasicekB θ T (n := 0)).continuous
  fun_prop

/-- Integrated numeraire variance `∫_a^b σ_x^2(u; T) du` from equations `(2.18)` and `(3.13)`
of `arXiv:2203.05719v1`. -/
noncomputable def integratedVar (θ s_r s_V ρ a b T : ℝ) : ℝ :=
  ∫ u in a..b, numeraireVolSq θ s_r s_V ρ u T

/-- Definitional equation for `integratedVar`. -/
theorem integratedVar_def (θ s_r s_V ρ a b T : ℝ) :
    integratedVar θ s_r s_V ρ a b T = ∫ u in a..b, numeraireVolSq θ s_r s_V ρ u T :=
  rfl

/-- On a degenerate interval `[a, a]`, `integratedVar θ s_r s_V ρ a a T = 0`. -/
@[simp]
theorem integratedVar_self (θ s_r s_V ρ a T : ℝ) :
    integratedVar θ s_r s_V ρ a a T = 0 := by
  simp [integratedVar_def]

/-- Additivity of `integratedVar` over `[t, T₁]` and `[T₁, T₂]` for bond maturity `T`. -/
theorem integratedVar_add (θ s_r s_V ρ t T₁ T₂ T : ℝ) :
    integratedVar θ s_r s_V ρ t T₁ T + integratedVar θ s_r s_V ρ T₁ T₂ T =
      integratedVar θ s_r s_V ρ t T₂ T := by
  rw [integratedVar_def, integratedVar_def, integratedVar_def]
  have hcont := continuous_numeraireVolSq θ s_r s_V ρ T
  exact integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable t T₁) (hcont.intervalIntegrable T₁ T₂)

/-- Nonnegativity of `integratedVar` for `a ≤ b` and `|ρ| ≤ 1`. -/
theorem integratedVar_nonneg {θ s_r s_V ρ a b T : ℝ} (hab : a ≤ b) (hρ : |ρ| ≤ 1) :
    0 ≤ integratedVar θ s_r s_V ρ a b T :=
  integral_nonneg hab (fun _ _ ↦ numeraireVolSq_nonneg hρ)

/-- Strict positivity of `integratedVar` on `[a, b]` (`a < b`) when `|ρ| < 1` and `s_V ≠ 0`. -/
theorem integratedVar_pos_of_asset_vol_ne_zero {θ s_r s_V ρ a b T : ℝ} (hab : a < b)
    (hρ : |ρ| < 1) (hsV : s_V ≠ 0) :
    0 < integratedVar θ s_r s_V ρ a b T := by
  rw [integratedVar_def]
  exact integral_pos hab (continuous_numeraireVolSq θ s_r s_V ρ T).continuousOn
    (fun _ _ ↦ numeraireVolSq_nonneg hρ.le)
    ⟨a, left_mem_Icc.mpr hab.le, numeraireVolSq_pos hρ (Or.inr hsV)⟩

/-- Left-endpoint derivative `∂_t ∫_t^b σ_x^2(u; T) du = -σ_x^2(t; T)`. -/
theorem hasDerivAt_integratedVar_left (θ s_r s_V ρ t b T : ℝ) :
    HasDerivAt (fun u ↦ integratedVar θ s_r s_V ρ u b T)
      (-numeraireVolSq θ s_r s_V ρ t T) t :=
  integral_hasDerivAt_left
    ((continuous_numeraireVolSq θ s_r s_V ρ T).intervalIntegrable t b)
    ((continuous_numeraireVolSq θ s_r s_V ρ T).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_numeraireVolSq θ s_r s_V ρ T).continuousAt

/-- Solvency domain `Σ = {(r, V, t) : 0 < t < T, r > 0, V > B Z(r, t; T)}` from equations
`(2.8)`–`(2.11)` and `(3.1)`–`(3.2)` of `arXiv:2203.05719v1`. -/
def structuralDomain (θ μ s_r B T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.2 < T ∧ 0 < p.1 ∧
    B * vasicekBondPrice θ μ s_r p.1 p.2.2 T < p.2.1}

/-- Membership characterization for `structuralDomain`. -/
@[simp]
theorem mem_structuralDomain_iff {θ μ s_r B T r V t : ℝ} :
    (r, V, t) ∈ structuralDomain θ μ s_r B T ↔
      0 < t ∧ t < T ∧ 0 < r ∧ B * vasicekBondPrice θ μ s_r r t T < V :=
  Iff.rfl

/-- Chain rule along `s ↦ u (h s) s` when `Function.uncurry u` is jointly differentiable. -/
private theorem hasDerivAt_comp_uncurry {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {t h' : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (h t, t))
    (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ u (h s) s)
      (h' * deriv (fun x ↦ u x t) (h t) + deriv (fun s ↦ u (h t) s) t) t := by
  obtain ⟨L, hL⟩ := hu
  have hp1 : HasDerivAt (fun x ↦ (x, t)) (1, 0) (h t) :=
    (hasDerivAt_id (h t)).prodMk (hasDerivAt_const (h t) t)
  have h1c : HasDerivAt (Function.uncurry u ∘ fun x ↦ (x, t)) (L (1, 0)) (h t) :=
    hL.comp_hasDerivAt (h t) hp1
  have h1 : HasDerivAt (fun x ↦ u x t) (L (1, 0)) (h t) := h1c
  have hp2 : HasDerivAt (fun s ↦ (h t, s)) (0, 1) t :=
    (hasDerivAt_const t (h t)).prodMk (hasDerivAt_id t)
  have h2c : HasDerivAt (Function.uncurry u ∘ fun s ↦ (h t, s)) (L (0, 1)) t :=
    hL.comp_hasDerivAt t hp2
  have h2 : HasDerivAt (fun s ↦ u (h t) s) (L (0, 1)) t := h2c
  have hpath : HasDerivAt (fun s ↦ (h s, s)) (h', 1) t := hh.prodMk (hasDerivAt_id t)
  have hcompc : HasDerivAt (Function.uncurry u ∘ fun s ↦ (h s, s)) (L (h', 1)) t := by
    simpa using
      (hL.comp (g := Function.uncurry u) (f := fun s ↦ (h s, s)) t hpath.hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ u (h s) s) (L (h', 1)) t := hcompc
  have hlin : L (h', 1) = h' * L (1, 0) + L (0, 1) := by
    have hvec : (h', (1 : ℝ)) = h' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  rwa [hlin, ← h1.deriv, ← h2.deriv] at hcomp

/-- Helper: first and second `V`-derivatives of `C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`. -/
private theorem numeraire_V_derivs {θ μ s_r r V t T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) (V / vasicekBondPrice θ μ s_r r t T)) :
    let Z₀ := vasicekBondPrice θ μ s_r r t T
    let C := fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      u (V' / vasicekBondPrice θ μ s_r r' t' T) t'
    deriv (fun y ↦ C r y t) V = deriv (fun x ↦ u x t) (V / Z₀) ∧
      deriv (deriv (fun y ↦ C r y t)) V =
        deriv (deriv (fun x ↦ u x t)) (V / Z₀) / Z₀ := by
  intro Z₀ C
  have hZ₀ : Z₀ ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r t T
  have hcont : ContinuousAt (fun y ↦ y / Z₀) V := continuousAt_id.div_const Z₀
  have hev : ∀ᶠ y in 𝓝 V, DifferentiableAt ℝ (fun x ↦ u x t) (y / Z₀) := hcont.eventually hu_x
  have hd1 : (fun y ↦ deriv (fun z ↦ C r z t) y) =ᶠ[𝓝 V]
      fun y ↦ deriv (fun x ↦ u x t) (y / Z₀) := by
    filter_upwards [hev] with y hy
    have hdiv : HasDerivAt (fun z ↦ z / Z₀) Z₀⁻¹ y := by
      simpa using (hasDerivAt_id y).div_const Z₀
    have hcomp : HasDerivAt ((fun x ↦ u x t) ∘ fun z ↦ z / Z₀)
        (deriv (fun x ↦ u x t) (y / Z₀) * Z₀⁻¹) y :=
      hy.hasDerivAt.comp y hdiv
    have hc : HasDerivAt (fun z ↦ C r z t)
        (Z₀ * (deriv (fun x ↦ u x t) (y / Z₀) * Z₀⁻¹)) y :=
      hcomp.const_mul Z₀
    rw [hc.deriv]
    field_simp [hZ₀]
  refine ⟨hd1.self_of_nhds, ?_⟩
  rw [hd1.deriv_eq]
  have hdiv : HasDerivAt (fun y ↦ y / Z₀) Z₀⁻¹ V := by
    simpa using (hasDerivAt_id V).div_const Z₀
  have hc2 : HasDerivAt ((deriv (fun x ↦ u x t)) ∘ fun y ↦ y / Z₀)
      (deriv (deriv (fun x ↦ u x t)) (V / Z₀) * Z₀⁻¹) V :=
    hu_xx.hasDerivAt.comp V hdiv
  change deriv ((deriv (fun x ↦ u x t)) ∘ fun y ↦ y / Z₀) V = _
  rw [hc2.deriv]
  ring

/-- Helper: mixed `∂_r ∂_V C` derivative of `C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`. -/
private theorem numeraire_rV_deriv {θ μ s_r r V t T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) (V / vasicekBondPrice θ μ s_r r t T)) :
    let Z₀ := vasicekBondPrice θ μ s_r r t T
    let C := fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      u (V' / vasicekBondPrice θ μ s_r r' t' T) t'
    deriv (fun r' ↦ deriv (fun y ↦ C r' y t) V) r =
      (V / Z₀) * vasicekB θ t T * deriv (deriv (fun x ↦ u x t)) (V / Z₀) := by
  intro Z₀ C
  have hZ₀ : Z₀ ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r t T
  have hcontZ : Continuous (fun r' ↦ vasicekBondPrice θ μ s_r r' t T) :=
    (contDiff_vasicekBondPrice_rate θ μ s_r t T (n := 0)).continuous
  have hcontRatio : ContinuousAt (fun r' ↦ V / vasicekBondPrice θ μ s_r r' t T) r :=
    continuousAt_const.div hcontZ.continuousAt hZ₀
  have hev : (fun r' ↦ deriv (fun y ↦ C r' y t) V) =ᶠ[𝓝 r]
      fun r' ↦ deriv (fun x ↦ u x t) (V / vasicekBondPrice θ μ s_r r' t T) := by
    filter_upwards [hcontRatio.eventually hu_x] with r' hr'
    have hZr' : vasicekBondPrice θ μ s_r r' t T ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r' t T
    have hdiv : HasDerivAt (fun z ↦ z / vasicekBondPrice θ μ s_r r' t T)
        (vasicekBondPrice θ μ s_r r' t T)⁻¹ V := by
      simpa using (hasDerivAt_id V).div_const _
    have hcomp : HasDerivAt ((fun x ↦ u x t) ∘ fun z ↦ z / vasicekBondPrice θ μ s_r r' t T)
        (deriv (fun x ↦ u x t) (V / vasicekBondPrice θ μ s_r r' t T) *
          (vasicekBondPrice θ μ s_r r' t T)⁻¹) V :=
      hr'.hasDerivAt.comp V hdiv
    have hc : HasDerivAt (fun z ↦ C r' z t)
        (vasicekBondPrice θ μ s_r r' t T *
          (deriv (fun x ↦ u x t) (V / vasicekBondPrice θ μ s_r r' t T) *
            (vasicekBondPrice θ μ s_r r' t T)⁻¹)) V :=
      hcomp.const_mul _
    rw [hc.deriv]
    field_simp [hZr']
  rw [hev.deriv_eq]
  have hr_ratio : HasDerivAt (fun r' ↦ V / vasicekBondPrice θ μ s_r r' t T)
      ((V / Z₀) * vasicekB θ t T) r := by
    have h1 := (hasDerivAt_const r V).div (hasDerivAt_vasicekBondPrice_rate θ μ s_r r t T) hZ₀
    have hd : (0 * Z₀ - V * (-vasicekB θ t T * Z₀)) / Z₀ ^ 2 =
        (V / Z₀) * vasicekB θ t T := by
      field_simp [hZ₀]
      ring
    exact hd ▸ h1
  have hc2 : HasDerivAt ((deriv (fun x ↦ u x t)) ∘ fun r' ↦ V / vasicekBondPrice θ μ s_r r' t T)
      (deriv (deriv (fun x ↦ u x t)) (V / Z₀) * ((V / Z₀) * vasicekB θ t T)) r :=
    hu_xx.hasDerivAt.comp r hr_ratio
  change deriv ((deriv (fun x ↦ u x t)) ∘ fun r' ↦ V / vasicekBondPrice θ μ s_r r' t T) r = _
  rw [hc2.deriv]
  ring

/-- Helper: first and second `r`-derivatives of `C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`. -/
private theorem numeraire_r_derivs {θ μ s_r r V t T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) (V / vasicekBondPrice θ μ s_r r t T)) :
    let Z₀ := vasicekBondPrice θ μ s_r r t T
    let x₀ := V / Z₀
    let Bbar := vasicekB θ t T
    let C := fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      u (V' / vasicekBondPrice θ μ s_r r' t' T) t'
    deriv (fun r' ↦ C r' V t) r =
        -Bbar * Z₀ * (u x₀ t - x₀ * deriv (fun x ↦ u x t) x₀) ∧
      deriv (deriv (fun r' ↦ C r' V t)) r =
        Bbar ^ 2 * Z₀ * (u x₀ t - x₀ * deriv (fun x ↦ u x t) x₀) +
          Bbar ^ 2 * Z₀ * x₀ ^ 2 * deriv (deriv (fun x ↦ u x t)) x₀ := by
  intro Z₀ x₀ Bbar C
  have hZ₀ : Z₀ ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r t T
  have hcontZ : Continuous (fun r' ↦ vasicekBondPrice θ μ s_r r' t T) :=
    (contDiff_vasicekBondPrice_rate θ μ s_r t T (n := 0)).continuous
  let g : ℝ → ℝ := fun r' ↦ V / vasicekBondPrice θ μ s_r r' t T
  have hg_cont : ContinuousAt g r := continuousAt_const.div hcontZ.continuousAt hZ₀
  have hg_deriv : ∀ r', HasDerivAt g (g r' * Bbar) r' := fun r' ↦ by
    have hZr' : vasicekBondPrice θ μ s_r r' t T ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r' t T
    have h1 := (hasDerivAt_const r' V).div
      (hasDerivAt_vasicekBondPrice_rate θ μ s_r r' t T) hZr'
    have hd : (0 * vasicekBondPrice θ μ s_r r' t T -
        V * (-Bbar * vasicekBondPrice θ μ s_r r' t T)) /
        vasicekBondPrice θ μ s_r r' t T ^ 2 = g r' * Bbar := by
      dsimp [g, Bbar]
      field_simp [hZr']
      ring
    exact hd ▸ h1
  let φ : ℝ → ℝ := fun r' ↦ u (g r') t - g r' * deriv (fun x ↦ u x t) (g r')
  have hev : (fun r' ↦ deriv (fun z ↦ C z V t) r') =ᶠ[𝓝 r]
      fun r' ↦ -Bbar * vasicekBondPrice θ μ s_r r' t T * φ r' := by
    filter_upwards [hg_cont.eventually hu_x] with r' hr'
    have hZ := hasDerivAt_vasicekBondPrice_rate θ μ s_r r' t T
    have hu_comp : HasDerivAt ((fun y ↦ u y t) ∘ g)
        (deriv (fun y ↦ u y t) (g r') * (g r' * Bbar)) r' :=
      hr'.hasDerivAt.comp r' (hg_deriv r')
    have hc := hZ.fun_mul hu_comp
    change deriv (fun i ↦ vasicekBondPrice θ μ s_r i t T * ((fun y ↦ u y t) ∘ g) i) r' = _
    rw [hc.deriv]
    dsimp [φ, Bbar]
    ring
  refine ⟨by simpa [φ, g, x₀, Z₀, Bbar] using hev.self_of_nhds, ?_⟩
  rw [hev.deriv_eq]
  have hφ_deriv : HasDerivAt φ
      (-x₀ ^ 2 * Bbar * deriv (deriv (fun x ↦ u x t)) x₀) r := by
    have hu1 : HasDerivAt ((fun y ↦ u y t) ∘ g)
        (deriv (fun x ↦ u x t) x₀ * (x₀ * Bbar)) r :=
      hu_x.self_of_nhds.hasDerivAt.comp r (hg_deriv r)
    have hu2 : HasDerivAt ((deriv (fun x ↦ u x t)) ∘ g)
        (deriv (deriv (fun x ↦ u x t)) x₀ * (x₀ * Bbar)) r :=
      hu_xx.hasDerivAt.comp r (hg_deriv r)
    have hprod := (hg_deriv r).fun_mul hu2
    have hsub := hu1.fun_sub hprod
    have hd : deriv (fun x ↦ u x t) x₀ * (x₀ * Bbar) -
        ((g r * Bbar) * deriv (fun x ↦ u x t) (g r) +
          g r * (deriv (deriv (fun x ↦ u x t)) x₀ * (x₀ * Bbar))) =
        -x₀ ^ 2 * Bbar * deriv (deriv (fun x ↦ u x t)) x₀ := by
      dsimp [g, x₀, Z₀]
      ring
    exact hd ▸ hsub
  have hZ := (hasDerivAt_vasicekBondPrice_rate θ μ s_r r t T).const_mul (-Bbar)
  have htot := hZ.fun_mul hφ_deriv
  rw [htot.deriv]
  dsimp [φ, g, x₀, Z₀, Bbar]
  ring

/-- **Numeraire Change-of-Variables Theorem (`arXiv:2203.05719v1`, eqs. `(2.12)`–`(2.15)` and
`(3.4)`)**: for `C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`, the two-factor structural
PDE operator `(2.8)` / `(3.1)` transforms identically into the one-dimensional time-dependent
Black-Scholes PDE operator multiplied by `Z(r, t; T)`. -/
theorem twoFactorBondPDE_numeraire_transform {θ μ s_r s_V ρ r V t T : ℝ} (hθ : θ ≠ 0)
    {u : ℝ → ℝ → ℝ}
    (hu_joint : DifferentiableAt ℝ (Function.uncurry u)
      (V / vasicekBondPrice θ μ s_r r t T, t))
    (hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t))
      (V / vasicekBondPrice θ μ s_r r t T)) :
    let Z₀ := vasicekBondPrice θ μ s_r r t T
    let x₀ := V / Z₀
    let C := fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      u (V' / vasicekBondPrice θ μ s_r r' t' T) t'
    twoFactorBondPDE θ μ s_r s_V ρ C r V t =
      Z₀ * (deriv (fun s ↦ u x₀ s) t +
        1 / 2 * numeraireVolSq θ s_r s_V ρ t T * x₀ ^ 2 *
          deriv (deriv (fun x ↦ u x t)) x₀) := by
  dsimp only
  have hZ_ne : vasicekBondPrice θ μ s_r r t T ≠ 0 := vasicekBondPrice_ne_zero θ μ s_r r t T
  obtain ⟨hCV, hCVV⟩ := numeraire_V_derivs hu_x hu_xx
  have hCrV := numeraire_rV_deriv hu_x hu_xx
  obtain ⟨hCr, hCrr⟩ := numeraire_r_derivs hu_x hu_xx
  dsimp only at hCV hCVV hCrV hCr hCrr
  have hZt := hasDerivAt_vasicekBondPrice_time hθ μ s_r r t T
  have hh : HasDerivAt (fun s ↦ V / vasicekBondPrice θ μ s_r r s T)
      (-(V / vasicekBondPrice θ μ s_r r t T) *
        ((θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) -
          (θ * vasicekB θ t T - 1) * r)) t := by
    have h1 := (hasDerivAt_const t V).div hZt hZ_ne
    have hd : (0 * vasicekBondPrice θ μ s_r r t T -
        V * (((θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) -
          (θ * vasicekB θ t T - 1) * r) * vasicekBondPrice θ μ s_r r t T)) /
        vasicekBondPrice θ μ s_r r t T ^ 2 =
        -(V / vasicekBondPrice θ μ s_r r t T) *
          ((θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) -
            (θ * vasicekB θ t T - 1) * r) := by
      field_simp [hZ_ne]
      ring
    exact hd ▸ h1
  have hu_t := hasDerivAt_comp_uncurry hu_joint hh
  have hCt : deriv (fun s ↦ vasicekBondPrice θ μ s_r r s T *
      u (V / vasicekBondPrice θ μ s_r r s T) s) t =
      deriv (fun s ↦ vasicekBondPrice θ μ s_r r s T) t *
        (u (V / vasicekBondPrice θ μ s_r r t T) t -
          (V / vasicekBondPrice θ μ s_r r t T) *
            deriv (fun x ↦ u x t) (V / vasicekBondPrice θ μ s_r r t T)) +
        vasicekBondPrice θ μ s_r r t T *
          deriv (fun s ↦ u (V / vasicekBondPrice θ μ s_r r t T) s) t := by
    have hc := hZt.fun_mul hu_t
    rw [hc.deriv, hZt.deriv]
    ring
  have hZpde := vasicekBondPrice_solves_pde hθ μ s_r r t T
  rw [vasicekPDE_def, deriv_deriv_vasicekBondPrice_rate, deriv_vasicekBondPrice_rate] at hZpde
  rw [twoFactorBondPDE_def, hCt, hCrr, hCrV, hCVV, hCr, hCV, numeraireVolSq_def]
  generalize vasicekBondPrice θ μ s_r r t T = Z at hZ_ne hZpde ⊢
  generalize hx : V / Z = x at hZpde ⊢
  generalize vasicekB θ t T = B at hZpde ⊢
  generalize deriv (fun s ↦ vasicekBondPrice θ μ s_r r s T) t = dZt at hZpde ⊢
  generalize u x t = u₀
  generalize deriv (fun y ↦ u y t) x = ux
  generalize deriv (deriv (fun y ↦ u y t)) x = uxx
  generalize deriv (fun s ↦ u x s) t = ut
  have hV : V = x * Z := (div_eq_iff hZ_ne).mp hx
  rw [hV]
  have hZdiv : x ^ 2 * Z ^ 2 * (uxx / Z) = Z * x ^ 2 * uxx := by
    field_simp [hZ_ne]
  calc dZt * (u₀ - x * ux) + Z * ut +
        1 / 2 * (s_r ^ 2 * (B ^ 2 * Z * (u₀ - x * ux) + B ^ 2 * Z * x ^ 2 * uxx) +
          2 * ρ * s_r * s_V * (x * Z) * (x * B * uxx) +
          s_V ^ 2 * (x * Z) ^ 2 * (uxx / Z)) +
        θ * (μ - r) * (-B * Z * (u₀ - x * ux)) +
        r * (x * Z) * ux - r * (Z * u₀)
      = (dZt + 1 / 2 * s_r ^ 2 * (B ^ 2 * Z) + θ * (μ - r) * (-B * Z) - r * Z) * (u₀ - x * ux) +
        1 / 2 * s_V ^ 2 * (x ^ 2 * Z ^ 2 * (uxx / Z)) +
        Z * (ut + 1 / 2 * (s_r ^ 2 * B ^ 2 + 2 * ρ * s_r * B * s_V) * x ^ 2 * uxx) := by
          ring
    _ = 0 * (u₀ - x * ux) + 1 / 2 * s_V ^ 2 * (Z * x ^ 2 * uxx) +
        Z * (ut + 1 / 2 * (s_r ^ 2 * B ^ 2 + 2 * ρ * s_r * B * s_V) * x ^ 2 * uxx) := by
          rw [hZpde, hZdiv]
    _ = Z * (ut + 1 / 2 * (s_r ^ 2 * B ^ 2 + s_V ^ 2 + 2 * ρ * s_r * B * s_V) * x ^ 2 * uxx) := by
          ring

/-- Exact PDE residual when evaluating `twoFactorBondPDE` with a solution `u` to the unadjusted
equation `(2.13)` (`paperUnadjustedNumeraireVolSq`). -/
theorem twoFactorBondPDE_paperUnadjusted_residual {θ μ s_r s_V ρ r V t T : ℝ} (hθ : θ ≠ 0)
    {u : ℝ → ℝ → ℝ}
    (hu_joint : DifferentiableAt ℝ (Function.uncurry u)
      (V / vasicekBondPrice θ μ s_r r t T, t))
    (hu_x : ∀ᶠ x in 𝓝 (V / vasicekBondPrice θ μ s_r r t T),
      DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t))
      (V / vasicekBondPrice θ μ s_r r t T))
    (hu_pde : deriv (fun s ↦ u (V / vasicekBondPrice θ μ s_r r t T) s) t +
      1 / 2 * paperUnadjustedNumeraireVolSq θ s_r s_V ρ t T *
        (V / vasicekBondPrice θ μ s_r r t T) ^ 2 *
        deriv (deriv (fun x ↦ u x t)) (V / vasicekBondPrice θ μ s_r r t T) = 0) :
    let Z₀ := vasicekBondPrice θ μ s_r r t T
    let x₀ := V / Z₀
    let C := fun r' V' t' ↦ vasicekBondPrice θ μ s_r r' t' T *
      u (V' / vasicekBondPrice θ μ s_r r' t' T) t'
    twoFactorBondPDE θ μ s_r s_V ρ C r V t =
      2 * ρ * s_r * s_V * vasicekB θ t T * Z₀ * x₀ ^ 2 *
        deriv (deriv (fun x ↦ u x t)) x₀ := by
  dsimp only
  rw [twoFactorBondPDE_numeraire_transform hθ hu_joint hu_x hu_xx]
  have hdiff := numeraireVolSq_sub_paperUnadjusted θ s_r s_V ρ t T
  generalize vasicekBondPrice θ μ s_r r t T = Z at hu_pde ⊢
  generalize V / Z = x at hu_pde ⊢
  generalize vasicekB θ t T = B at hdiff ⊢
  generalize numeraireVolSq θ s_r s_V ρ t T = s1 at hdiff ⊢
  generalize paperUnadjustedNumeraireVolSq θ s_r s_V ρ t T = s0 at hdiff hu_pde
  generalize deriv (fun s ↦ u x s) t = ut at hu_pde ⊢
  generalize deriv (deriv (fun y ↦ u y t)) x = uxx at hu_pde ⊢
  linear_combination Z * hu_pde + 1 / 2 * Z * x ^ 2 * uxx * hdiff

end Papers.arxiv_2203_05719
