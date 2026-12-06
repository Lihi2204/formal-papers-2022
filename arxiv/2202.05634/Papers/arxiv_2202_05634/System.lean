module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relaxed Compressible Navier–Stokes System and Entropy Dissipation

This module formalizes Section 1 of Johannes Bärlin's paper *Blow-up of solutions to relaxed
compressible Navier–Stokes equations in divergence form* (`arXiv:2202.05634v1`), covering the
polytropic constitutive pressure law, the equivalence of the divergence-form and non-divergence-form
relaxed compressible Navier–Stokes systems on open spacetime domains, the intermediate
energy/entropy advection identities, the repaired entropy dissipation equality, and a concrete
counterexample disproving the sign error in the printed entropy flux.

## Main declarations

- Constitutive pressure law and convexity: `pressure`, `pressureDeriv`, `hasDerivAt_pressure`,
  `deriv_pressure`, `pressure_pos`, `strictConvexOn_pressure`, `pressure_sub_linear_pos_of_ne`,
  `pressure_sub_linear_nonneg`, `pressure_sub_linear_one_nonneg`
- Divergence-form and non-divergence-form systems: `IsDivFormSol`, `IsNonDivFormSol`,
  `isDivFormSol_iff`, `isNonDivFormSol_iff`, `isDivFormSol_iff_isNonDivFormSol`
- Intermediate entropy identities: `pressure_advection_identity`, `kinetic_energy_identity`,
  `stress_dissipation_identity`
- Corrected entropy dissipation law: `entropyDensity`, `entropyFlux`,
  `entropyDissipation_eq_zero`, `entropyDissipation_eq_zero_of_isDivFormSol`
- Disproof of the printed flux sign: `printedEntropyFlux`, `printedEntropyDissipation_eq`,
  `exists_printedEntropyDissipation_ne_zero`

## Source correspondence

- `main.tex` (Section 1, lines 94–146):
  - Equations `(1.1)` (lines 96–102): `IsDivFormSol`
  - Equation `(1.2)` (lines 104–106): `pressure`, `pressureDeriv`, `hasDerivAt_pressure`
  - Equations `(1.3)`–`(1.5)` (lines 108–112): `IsNonDivFormSol`,
    `isDivFormSol_iff_isNonDivFormSol`
  - Equations `(1.7)`–`(1.9)` (lines 132–145):
    `pressure_advection_identity`, `kinetic_energy_identity`, `stress_dissipation_identity`
  - Equation `(1.6)` (lines 121–126): `entropyDensity`, `entropyFlux`,
    `entropyDissipation_eq_zero`, `printedEntropyFlux`, `printedEntropyDissipation_eq`,
    `exists_printedEntropyDissipation_ne_zero`

## Formalization Notes

In `arXiv:2202.05634v1` (`main.tex`, lines 122–126), the printed
entropy dissipation equality `(1.6)` contains a sign error in its spatial flux: it writes
`+ \frac{\gamma}{\gamma - 1} \rho u` instead of `- \frac{\gamma}{\gamma - 1} \rho u`. Because the
time-derivative term contains `- \frac{\gamma}{\gamma - 1} \rho` (via `- \gamma (\rho -
\bar{\rho}) / (\gamma - 1)`), compensating via `\rho_t + (\rho u)_x = 0` requires `- \frac{\gamma}
{\gamma - 1} (\rho u)_x`. As formalized in `printedEntropyDissipation_eq` and
`exists_printedEntropyDissipation_ne_zero`, the printed left-hand side leaves the nonzero residual
`\frac{2 \gamma}{\gamma - 1} (\rho u)_x` and evaluates to `1 ≠ 0` at `(1, 0)` for the explicit
`C^1` solution on `(0, \infty) × \mathbb{R}` with `\gamma = 2, \tau = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open Set

section PressureLaw

/-- Polytropic constitutive pressure law $p(\rho) = \rho^\gamma$. -/
@[expose, nolint defsWithUnderscore] def pressure (γ ρ : ℝ) : ℝ := ρ ^ γ

/-- Definitional equality for `pressure`. -/
theorem pressure_def (γ : ℝ) : pressure γ = fun ρ ↦ ρ ^ γ := rfl

/-- Pointwise evaluation of `pressure`. -/
@[simp, grind =]
theorem pressure_apply (γ ρ : ℝ) : pressure γ ρ = ρ ^ γ := rfl

/-- Derivative $p'(\rho) = \gamma \rho^{\gamma - 1}$ of the polytropic pressure law. -/
@[expose, nolint defsWithUnderscore] def pressureDeriv (γ ρ : ℝ) : ℝ := γ * ρ ^ (γ - 1)

/-- Definitional equality for `pressureDeriv`. -/
theorem pressureDeriv_def (γ : ℝ) : pressureDeriv γ = fun ρ ↦ γ * ρ ^ (γ - 1) := rfl

/-- Pointwise evaluation of `pressureDeriv`. -/
@[simp, grind =]
theorem pressureDeriv_apply (γ ρ : ℝ) : pressureDeriv γ ρ = γ * ρ ^ (γ - 1) := rfl

/-- Strict positivity of polytropic pressure at positive density $\rho > 0$. -/
theorem pressure_pos (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < pressure γ ρ :=
  Real.rpow_pos_of_pos hρ γ

/-- Exact derivative $p'(\rho) = \gamma \rho^{\gamma - 1}$ of polytropic pressure for
$\rho > 0$. -/
theorem hasDerivAt_pressure (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (pressure γ) (pressureDeriv γ ρ) ρ := by
  simpa only [pressure_def, pressureDeriv_apply] using
    Real.hasDerivAt_rpow_const (p := γ) (Or.inl hρ.ne')

/-- Pointwise `deriv` formula for polytropic pressure at $\rho > 0$. -/
theorem deriv_pressure (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (pressure γ) ρ = pressureDeriv γ ρ :=
  (hasDerivAt_pressure γ hρ).deriv

/-- Strict convexity of polytropic pressure $p(\rho) = \rho^\gamma$ on $[0, \infty)$ for
$\gamma > 1$. -/
theorem strictConvexOn_pressure {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (Ici 0) (pressure γ) := by
  simpa only [pressure_def] using strictConvexOn_rpow hγ

/-- Strict convexity tangent lower bound
$p(\rho) - p(\bar{\rho}) - \gamma \bar{\rho}^{\gamma - 1}(\rho - \bar{\rho}) > 0$
for $\gamma > 1$, $\rho > 0$, $\bar{\rho} > 0$, and $\rho \neq \bar{\rho}$. -/
theorem pressure_sub_linear_pos_of_ne {γ ρ ρ_bar : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hρ_bar : 0 < ρ_bar) (hne : ρ ≠ ρ_bar) :
    0 < pressure γ ρ - pressure γ ρ_bar - γ * ρ_bar ^ (γ - 1) * (ρ - ρ_bar) := by
  have hsc := strictConvexOn_pressure hγ
  have hd := hasDerivAt_pressure γ hρ_bar
  rw [pressureDeriv_apply] at hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := hsc.slope_lt_of_hasDerivAt hρ.le hρ_bar.le hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · have hs := hsc.lt_slope_of_hasDerivAt hρ_bar.le hρ.le hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hs
    linarith

/-- Convexity inequality
$p(\rho) - p(\bar{\rho}) - \gamma \bar{\rho}^{\gamma - 1}(\rho - \bar{\rho}) \ge 0$
for $\gamma > 1$, $\rho > 0$, and $\bar{\rho} > 0$. -/
theorem pressure_sub_linear_nonneg {γ ρ ρ_bar : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hρ_bar : 0 < ρ_bar) :
    0 ≤ pressure γ ρ - pressure γ ρ_bar - γ * ρ_bar ^ (γ - 1) * (ρ - ρ_bar) := by
  rcases eq_or_ne ρ ρ_bar with rfl | hne
  · simp
  · exact (pressure_sub_linear_pos_of_ne hγ hρ hρ_bar hne).le

/-- Specialization of the pressure convexity inequality at reference density $\bar{\rho} = 1$:
$p(\rho) - 1 - \gamma (\rho - 1) \ge 0$ for $\gamma > 1$ and $\rho > 0$. -/
theorem pressure_sub_linear_one_nonneg {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    0 ≤ pressure γ ρ - 1 - γ * (ρ - 1) := by
  have h := pressure_sub_linear_nonneg hγ hρ one_pos
  simpa only [pressure_apply, Real.one_rpow, mul_one] using h

end PressureLaw

section SystemAndEquivalence

/-- Classical $C^1$ solution of the divergence-form relaxed compressible Navier–Stokes system on
an open spacetime domain $\Omega \subset \mathbb{R} \times \mathbb{R}$ (with coordinates
$(t, x) = (p.1, p.2)$), positive density $\rho > 0$, and balance laws
$\rho_t + (\rho u)_x = 0$, $(\rho u)_t + (\rho u^2 + p(\rho))_x = S_x$, and
$\tau((\rho S)_t + (\rho u S)_x) - u_x = -S$. -/
structure IsDivFormSol (γ τ : ℝ) (Ω : Set (ℝ × ℝ)) (ρ u S : ℝ → ℝ → ℝ) : Prop where
  contDiff_ρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω
  contDiff_u : ContDiffOn ℝ 1 (Function.uncurry u) Ω
  contDiff_S : ContDiffOn ℝ 1 (Function.uncurry S) Ω
  ρ_pos : ∀ p ∈ Ω, 0 < ρ p.1 p.2
  mass_eq : ∀ p ∈ Ω,
    deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 = 0
  momentum_eq : ∀ p ∈ Ω,
    deriv (fun s ↦ ρ s p.2 * u s p.2) p.1 +
      deriv (fun y ↦ ρ p.1 y * u p.1 y ^ 2 + pressure γ (ρ p.1 y)) p.2 =
        deriv (fun y ↦ S p.1 y) p.2
  stress_eq : ∀ p ∈ Ω,
    τ * (deriv (fun s ↦ ρ s p.2 * S s p.2) p.1 +
      deriv (fun y ↦ ρ p.1 y * u p.1 y * S p.1 y) p.2) -
        deriv (fun y ↦ u p.1 y) p.2 = -S p.1 p.2

/-- Logical equivalence unfolding `IsDivFormSol` into $C^1$ regularity, positivity of density,
and the three divergence-form PDEs. -/
@[grind =]
theorem isDivFormSol_iff (γ τ : ℝ) (Ω : Set (ℝ × ℝ)) (ρ u S : ℝ → ℝ → ℝ) :
    IsDivFormSol γ τ Ω ρ u S ↔
      ContDiffOn ℝ 1 (Function.uncurry ρ) Ω ∧ ContDiffOn ℝ 1 (Function.uncurry u) Ω ∧
        ContDiffOn ℝ 1 (Function.uncurry S) Ω ∧ (∀ p ∈ Ω, 0 < ρ p.1 p.2) ∧
        (∀ p ∈ Ω, deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 = 0) ∧
        (∀ p ∈ Ω, deriv (fun s ↦ ρ s p.2 * u s p.2) p.1 +
          deriv (fun y ↦ ρ p.1 y * u p.1 y ^ 2 + pressure γ (ρ p.1 y)) p.2 =
            deriv (fun y ↦ S p.1 y) p.2) ∧
        (∀ p ∈ Ω, τ * (deriv (fun s ↦ ρ s p.2 * S s p.2) p.1 +
          deriv (fun y ↦ ρ p.1 y * u p.1 y * S p.1 y) p.2) -
            deriv (fun y ↦ u p.1 y) p.2 = -S p.1 p.2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Classical $C^1$ solution of the non-divergence-form relaxed compressible Navier–Stokes system
on an open spacetime domain $\Omega \subset \mathbb{R} \times \mathbb{R}$, with positive density
$\rho > 0$ and equations $\rho_t + (\rho u)_x = 0$, $\rho u_t + \rho u u_x + p(\rho)_x = S_x$,
and $\tau \rho (S_t + u S_x) - u_x = -S$. -/
structure IsNonDivFormSol (γ τ : ℝ) (Ω : Set (ℝ × ℝ)) (ρ u S : ℝ → ℝ → ℝ) : Prop where
  contDiff_ρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω
  contDiff_u : ContDiffOn ℝ 1 (Function.uncurry u) Ω
  contDiff_S : ContDiffOn ℝ 1 (Function.uncurry S) Ω
  ρ_pos : ∀ p ∈ Ω, 0 < ρ p.1 p.2
  mass_eq : ∀ p ∈ Ω,
    deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 = 0
  momentum_eq : ∀ p ∈ Ω,
    ρ p.1 p.2 * deriv (fun s ↦ u s p.2) p.1 +
      ρ p.1 p.2 * u p.1 p.2 * deriv (fun y ↦ u p.1 y) p.2 +
        deriv (fun y ↦ pressure γ (ρ p.1 y)) p.2 = deriv (fun y ↦ S p.1 y) p.2
  stress_eq : ∀ p ∈ Ω,
    τ * ρ p.1 p.2 * (deriv (fun s ↦ S s p.2) p.1 + u p.1 p.2 * deriv (fun y ↦ S p.1 y) p.2) -
      deriv (fun y ↦ u p.1 y) p.2 = -S p.1 p.2

/-- Logical equivalence unfolding `IsNonDivFormSol` into $C^1$ regularity, positivity of density,
and the three non-divergence-form PDEs. -/
@[grind =]
theorem isNonDivFormSol_iff (γ τ : ℝ) (Ω : Set (ℝ × ℝ)) (ρ u S : ℝ → ℝ → ℝ) :
    IsNonDivFormSol γ τ Ω ρ u S ↔
      ContDiffOn ℝ 1 (Function.uncurry ρ) Ω ∧ ContDiffOn ℝ 1 (Function.uncurry u) Ω ∧
        ContDiffOn ℝ 1 (Function.uncurry S) Ω ∧ (∀ p ∈ Ω, 0 < ρ p.1 p.2) ∧
        (∀ p ∈ Ω, deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 = 0) ∧
        (∀ p ∈ Ω, ρ p.1 p.2 * deriv (fun s ↦ u s p.2) p.1 +
          ρ p.1 p.2 * u p.1 p.2 * deriv (fun y ↦ u p.1 y) p.2 +
            deriv (fun y ↦ pressure γ (ρ p.1 y)) p.2 = deriv (fun y ↦ S p.1 y) p.2) ∧
        (∀ p ∈ Ω, τ * ρ p.1 p.2 *
          (deriv (fun s ↦ S s p.2) p.1 + u p.1 p.2 * deriv (fun y ↦ S p.1 y) p.2) -
            deriv (fun y ↦ u p.1 y) p.2 = -S p.1 p.2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

private lemma hasDerivAt_fst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun s ↦ f s p.2) (deriv (fun s ↦ f s p.2) p.1) p.1 := by
  have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) p) p :=
    ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd.comp_hasDerivAt p.1 hsl).differentiableAt.hasDerivAt

private lemma hasDerivAt_snd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun y ↦ f p.1 y) (deriv (fun y ↦ f p.1 y) p.2) p.2 := by
  have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) p) p :=
    ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (hd.comp_hasDerivAt p.2 hsl).differentiableAt.hasDerivAt

private lemma hd_mul {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg

private lemma hd_add {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg

private lemma hd_sub {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg

private lemma hd_cmul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ c * f y) (c * f') x := hf.const_mul c

private lemma hd_divc {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y / c) (f' / c) x := hf.div_const c

private lemma hd_pow {f : ℝ → ℝ} {f' x : ℝ} (n : ℕ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ n) (↑n * f x ^ (n - 1) * f') x := hf.pow n

private lemma hasDerivAt_pressure_fst (γ : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ : ℝ → ℝ → ℝ} (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω)
    (hρ_pos : ∀ q ∈ Ω, 0 < ρ q.1 q.2) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun s ↦ pressure γ (ρ s p.2))
      (pressureDeriv γ (ρ p.1 p.2) * deriv (fun s ↦ ρ s p.2) p.1) p.1 := by
  simpa only [Function.comp_def] using
    (hasDerivAt_pressure γ (hρ_pos p hp)).comp p.1 (hasDerivAt_fst hΩ hρ hp)

private lemma hasDerivAt_pressure_snd (γ : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ : ℝ → ℝ → ℝ} (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω)
    (hρ_pos : ∀ q ∈ Ω, 0 < ρ q.1 q.2) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun y ↦ pressure γ (ρ p.1 y))
      (pressureDeriv γ (ρ p.1 p.2) * deriv (fun y ↦ ρ p.1 y) p.2) p.2 := by
  simpa only [Function.comp_def] using
    (hasDerivAt_pressure γ (hρ_pos p hp)).comp p.2 (hasDerivAt_snd hΩ hρ hp)

private lemma div_momentum_lhs_eq {γ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u : ℝ → ℝ → ℝ} (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) Ω)
    (hρ_pos : ∀ q ∈ Ω, 0 < ρ q.1 q.2) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    deriv (fun s ↦ ρ s p.2 * u s p.2) p.1 +
        deriv (fun y ↦ ρ p.1 y * u p.1 y ^ 2 + pressure γ (ρ p.1 y)) p.2 =
      u p.1 p.2 * (deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2) +
        (ρ p.1 p.2 * deriv (fun s ↦ u s p.2) p.1 +
          ρ p.1 p.2 * u p.1 p.2 * deriv (fun y ↦ u p.1 y) p.2 +
          deriv (fun y ↦ pressure γ (ρ p.1 y)) p.2) := by
  have dρt := hasDerivAt_fst hΩ hρ hp
  have dρx := hasDerivAt_snd hΩ hρ hp
  have dut := hasDerivAt_fst hΩ hu hp
  have dux := hasDerivAt_snd hΩ hu hp
  have hpx := hasDerivAt_pressure_snd γ hΩ hρ hρ_pos hp
  rw [(hd_mul dρt dut).deriv, (hd_add (hd_mul dρx (hd_pow 2 dux)) hpx).deriv,
    (hd_mul dρx dux).deriv, hpx.deriv]
  norm_num; ring

private lemma div_stress_lhs_eq {τ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) Ω)
    (hS : ContDiffOn ℝ 1 (Function.uncurry S) Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    τ * (deriv (fun s ↦ ρ s p.2 * S s p.2) p.1 +
        deriv (fun y ↦ ρ p.1 y * u p.1 y * S p.1 y) p.2) -
        deriv (fun y ↦ u p.1 y) p.2 =
      τ * S p.1 p.2 * (deriv (fun s ↦ ρ s p.2) p.1 + deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2) +
        (τ * ρ p.1 p.2 * (deriv (fun s ↦ S s p.2) p.1 +
          u p.1 p.2 * deriv (fun y ↦ S p.1 y) p.2) - deriv (fun y ↦ u p.1 y) p.2) := by
  have dρt := hasDerivAt_fst hΩ hρ hp
  have dρx := hasDerivAt_snd hΩ hρ hp
  have dux := hasDerivAt_snd hΩ hu hp
  have dSt := hasDerivAt_fst hΩ hS hp
  have dSx := hasDerivAt_snd hΩ hS hp
  rw [(hd_mul dρt dSt).deriv, (hd_mul (hd_mul dρx dux) dSx).deriv, (hd_mul dρx dux).deriv]
  ring

/-- Equivalence between classical $C^1$ solutions of the divergence-form relaxed compressible
Navier–Stokes system and the non-divergence-form system on any open spacetime domain $\Omega$. -/
theorem isDivFormSol_iff_isNonDivFormSol {γ τ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} :
    IsDivFormSol γ τ Ω ρ u S ↔ IsNonDivFormSol γ τ Ω ρ u S := by
  constructor
  · intro h
    refine ⟨h.contDiff_ρ, h.contDiff_u, h.contDiff_S, h.ρ_pos, h.mass_eq, fun p hp ↦ ?_,
      fun p hp ↦ ?_⟩
    · have hm := div_momentum_lhs_eq (γ := γ) hΩ h.contDiff_ρ h.contDiff_u h.ρ_pos hp
      linear_combination h.momentum_eq p hp - hm - u p.1 p.2 * h.mass_eq p hp
    · have hs := div_stress_lhs_eq (τ := τ) hΩ h.contDiff_ρ h.contDiff_u h.contDiff_S hp
      linear_combination h.stress_eq p hp - hs - τ * S p.1 p.2 * h.mass_eq p hp
  · intro h
    refine ⟨h.contDiff_ρ, h.contDiff_u, h.contDiff_S, h.ρ_pos, h.mass_eq, fun p hp ↦ ?_,
      fun p hp ↦ ?_⟩
    · have hm := div_momentum_lhs_eq (γ := γ) hΩ h.contDiff_ρ h.contDiff_u h.ρ_pos hp
      linear_combination hm + h.momentum_eq p hp + u p.1 p.2 * h.mass_eq p hp
    · have hs := div_stress_lhs_eq (τ := τ) hΩ h.contDiff_ρ h.contDiff_u h.contDiff_S hp
      linear_combination hs + h.stress_eq p hp + τ * S p.1 p.2 * h.mass_eq p hp

end SystemAndEquivalence

section IntermediateEntropyIdentities

/-- Pressure advection identity
$u p(\rho)_x = \left[\frac{1}{\gamma - 1} p(\rho)\right]_t +
\left[\frac{\gamma}{\gamma - 1} u p(\rho)\right]_x$
for $C^1$ solutions on an open set $\Omega$ with $\gamma > 1$. -/
theorem pressure_advection_identity {γ τ : ℝ} (hγ : 1 < γ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    u p.1 p.2 * deriv (fun y ↦ pressure γ (ρ p.1 y)) p.2 =
      deriv (fun s ↦ 1 / (γ - 1) * pressure γ (ρ s p.2)) p.1 +
        deriv (fun y ↦ γ / (γ - 1) * u p.1 y * pressure γ (ρ p.1 y)) p.2 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρ_pos_p : 0 < ρ p.1 p.2 := hsol.ρ_pos p hp
  have dρx := hasDerivAt_snd hΩ hsol.contDiff_ρ hp
  have dux := hasDerivAt_snd hΩ hsol.contDiff_u hp
  have hpt := hasDerivAt_pressure_fst γ hΩ hsol.contDiff_ρ hsol.ρ_pos hp
  have hpx := hasDerivAt_pressure_snd γ hΩ hsol.contDiff_ρ hsol.ρ_pos hp
  have hd_x :
      deriv (fun y ↦ γ / (γ - 1) * u p.1 y * pressure γ (ρ p.1 y)) p.2 =
        γ / (γ - 1) * deriv (fun y ↦ u p.1 y) p.2 * pressure γ (ρ p.1 p.2) +
          γ / (γ - 1) * u p.1 p.2 *
            (pressureDeriv γ (ρ p.1 p.2) * deriv (fun y ↦ ρ p.1 y) p.2) := by
    simpa only [mul_assoc] using (hd_mul (hd_cmul (γ / (γ - 1)) dux) hpx).deriv
  have h_mass : deriv (fun s ↦ ρ s p.2) p.1 +
      (deriv (fun y ↦ ρ p.1 y) p.2 * u p.1 p.2 + ρ p.1 p.2 * deriv (fun y ↦ u p.1 y) p.2) = 0 := by
    have hm := hsol.mass_eq p hp; rwa [(hd_mul dρx dux).deriv] at hm
  have hrpow : ρ p.1 p.2 * ρ p.1 p.2 ^ (γ - 1) = ρ p.1 p.2 ^ γ := by
    rw [mul_comm, ← Real.rpow_add_one hρ_pos_p.ne', sub_add_cancel]
  rw [hpx.deriv, (hd_cmul (1 / (γ - 1)) hpt).deriv, hd_x, pressure_apply, pressureDeriv_apply]
  have hzero : 1 / (γ - 1) * (γ * ρ p.1 p.2 ^ (γ - 1) * deriv (fun s ↦ ρ s p.2) p.1) +
      (γ / (γ - 1) * deriv (fun y ↦ u p.1 y) p.2 * ρ p.1 p.2 ^ γ +
        γ / (γ - 1) * (u p.1 p.2 * (γ * ρ p.1 p.2 ^ (γ - 1) * deriv (fun y ↦ ρ p.1 y) p.2))) -
      u p.1 p.2 * (γ * ρ p.1 p.2 ^ (γ - 1) * deriv (fun y ↦ ρ p.1 y) p.2) = 0 := by
    rw [← hrpow]; field_simp [hγ1]; linear_combination γ * ρ p.1 p.2 ^ (γ - 1) * h_mass
  linarith

/-- Kinetic energy identity
$-u p(\rho)_x + u S_x = \left[\frac{\rho u^2}{2}\right]_t + \left[\frac{\rho u^3}{2}\right]_x$
for $C^1$ solutions on an open set $\Omega$. -/
theorem kinetic_energy_identity {γ τ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    -u p.1 p.2 * deriv (fun y ↦ pressure γ (ρ p.1 y)) p.2 +
        u p.1 p.2 * deriv (fun y ↦ S p.1 y) p.2 =
      deriv (fun s ↦ ρ s p.2 * u s p.2 ^ 2 / 2) p.1 +
        deriv (fun y ↦ ρ p.1 y * u p.1 y ^ 3 / 2) p.2 := by
  have dρt := hasDerivAt_fst hΩ hsol.contDiff_ρ hp
  have dρx := hasDerivAt_snd hΩ hsol.contDiff_ρ hp
  have dut := hasDerivAt_fst hΩ hsol.contDiff_u hp
  have dux := hasDerivAt_snd hΩ hsol.contDiff_u hp
  have h_mass := hsol.mass_eq p hp; rw [(hd_mul dρx dux).deriv] at h_mass
  rw [(hd_divc 2 (hd_mul dρt (hd_pow 2 dut))).deriv,
    (hd_divc 2 (hd_mul dρx (hd_pow 3 dux))).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination -(u p.1 p.2 ^ 2 / 2) * h_mass - u p.1 p.2 * hsol.momentum_eq p hp

/-- Stress dissipation identity
$-S^2 + u_x S = \left[\frac{\tau \rho S^2}{2}\right]_t +
\left[\frac{\tau \rho u S^2}{2}\right]_x$
for $C^1$ solutions on an open set $\Omega$. -/
theorem stress_dissipation_identity {γ τ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    -(S p.1 p.2 ^ 2) + deriv (fun y ↦ u p.1 y) p.2 * S p.1 p.2 =
      deriv (fun s ↦ τ * ρ s p.2 * S s p.2 ^ 2 / 2) p.1 +
        deriv (fun y ↦ τ * ρ p.1 y * u p.1 y * S p.1 y ^ 2 / 2) p.2 := by
  have dρt := hasDerivAt_fst hΩ hsol.contDiff_ρ hp
  have dρx := hasDerivAt_snd hΩ hsol.contDiff_ρ hp
  have dux := hasDerivAt_snd hΩ hsol.contDiff_u hp
  have dSt := hasDerivAt_fst hΩ hsol.contDiff_S hp
  have dSx := hasDerivAt_snd hΩ hsol.contDiff_S hp
  have h_mass := hsol.mass_eq p hp; rw [(hd_mul dρx dux).deriv] at h_mass
  rw [(hd_divc 2 (hd_mul (hd_cmul τ dρt) (hd_pow 2 dSt))).deriv,
    (hd_divc 2 (hd_mul (hd_mul (hd_cmul τ dρx) dux) (hd_pow 2 dSx))).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination -(τ * S p.1 p.2 ^ 2 / 2) * h_mass - S p.1 p.2 * hsol.stress_eq p hp

end IntermediateEntropyIdentities

section EntropyDissipation

/-- Mathematical entropy density
$\frac{p(\rho) - p(\bar{\rho}) - \gamma(\rho - \bar{\rho})}{\gamma - 1} +
\frac{\tau \rho S^2}{2} + \frac{\rho u^2}{2}$. -/
@[expose, nolint defsWithUnderscore]
def entropyDensity (γ τ ρ_bar ρ u S : ℝ) : ℝ :=
  (pressure γ ρ - pressure γ ρ_bar - γ * (ρ - ρ_bar)) / (γ - 1) +
    τ * ρ * S ^ 2 / 2 + ρ * u ^ 2 / 2

/-- Definitional equality for `entropyDensity`. -/
theorem entropyDensity_def (γ τ ρ_bar : ℝ) :
    entropyDensity γ τ ρ_bar = fun ρ u S ↦
      (pressure γ ρ - pressure γ ρ_bar - γ * (ρ - ρ_bar)) / (γ - 1) +
        τ * ρ * S ^ 2 / 2 + ρ * u ^ 2 / 2 :=
  rfl

/-- Pointwise evaluation of `entropyDensity`. -/
@[simp, grind =]
theorem entropyDensity_apply (γ τ ρ_bar ρ u S : ℝ) :
    entropyDensity γ τ ρ_bar ρ u S =
      (pressure γ ρ - pressure γ ρ_bar - γ * (ρ - ρ_bar)) / (γ - 1) +
        τ * ρ * S ^ 2 / 2 + ρ * u ^ 2 / 2 :=
  rfl

/-- Repaired mathematical entropy flux
$\frac{\gamma}{\gamma - 1} u p(\rho) - \frac{\gamma}{\gamma - 1} \rho u +
\frac{\rho u^3}{2} + \frac{\tau \rho u S^2}{2} - u S$. -/
@[expose, nolint defsWithUnderscore]
def entropyFlux (γ τ ρ u S : ℝ) : ℝ :=
  γ / (γ - 1) * u * pressure γ ρ - γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
    τ * ρ * u * S ^ 2 / 2 - u * S

/-- Definitional equality for `entropyFlux`. -/
theorem entropyFlux_def (γ τ : ℝ) :
    entropyFlux γ τ = fun ρ u S ↦
      γ / (γ - 1) * u * pressure γ ρ - γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
        τ * ρ * u * S ^ 2 / 2 - u * S :=
  rfl

/-- Pointwise evaluation of `entropyFlux`. -/
@[simp, grind =]
theorem entropyFlux_apply (γ τ ρ u S : ℝ) :
    entropyFlux γ τ ρ u S =
      γ / (γ - 1) * u * pressure γ ρ - γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
        τ * ρ * u * S ^ 2 / 2 - u * S :=
  rfl

private lemma hasDerivAt_entropyFlux_snd (γ τ : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ρ u S : ℝ → ℝ → ℝ} (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun y ↦ entropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y))
      (deriv (fun y ↦ γ / (γ - 1) * u p.1 y * pressure γ (ρ p.1 y)) p.2 -
        γ / (γ - 1) * deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 +
        deriv (fun y ↦ ρ p.1 y * u p.1 y ^ 3 / 2) p.2 +
        deriv (fun y ↦ τ * ρ p.1 y * u p.1 y * S p.1 y ^ 2 / 2) p.2 -
        (deriv (fun y ↦ u p.1 y) p.2 * S p.1 p.2 + u p.1 p.2 * deriv (fun y ↦ S p.1 y) p.2))
      p.2 := by
  have dρx := hasDerivAt_snd hΩ hsol.contDiff_ρ hp
  have dux := hasDerivAt_snd hΩ hsol.contDiff_u hp
  have dSx := hasDerivAt_snd hΩ hsol.contDiff_S hp
  have hpx := hasDerivAt_pressure_snd γ hΩ hsol.contDiff_ρ hsol.ρ_pos hp
  have h1 : HasDerivAt (fun y ↦ γ / (γ - 1) * u p.1 y * pressure γ (ρ p.1 y))
      (γ / (γ - 1) * deriv (fun y ↦ u p.1 y) p.2 * pressure γ (ρ p.1 p.2) +
        γ / (γ - 1) * u p.1 p.2 *
          (pressureDeriv γ (ρ p.1 p.2) * deriv (fun y ↦ ρ p.1 y) p.2)) p.2 := by
    simpa only [mul_assoc] using hd_mul (hd_cmul (γ / (γ - 1)) dux) hpx
  have h2 := hd_cmul (γ / (γ - 1)) (hd_mul dρx dux)
  have h3 := hd_divc 2 (hd_mul dρx (hd_pow 3 dux))
  have h4 := hd_divc 2 (hd_mul (hd_mul (hd_cmul τ dρx) dux) (hd_pow 2 dSx))
  have h5 := hd_mul dux dSx
  have htot : HasDerivAt (fun y ↦ entropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y)) _ p.2 :=
    (hd_sub (hd_add (hd_add (hd_sub h1 h2) h3) h4) h5).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [entropyFlux_apply]; ring)
  exact htot.congr_deriv (by rw [h1.deriv, (hd_mul dρx dux).deriv, h3.deriv, h4.deriv])

/-- Repaired entropy dissipation equality: for $\gamma > 1$, any reference density
$\bar{\rho} \in \mathbb{R}$ (in particular $\bar{\rho} > 0$), and any $C^1$ solution $(\rho, u, S)$
on an open set $\Omega$, the spacetime divergence of the entropy pair plus $S^2$ vanishes
identically. -/
theorem entropyDissipation_eq_zero {γ τ ρ_bar : ℝ} (hγ : 1 < γ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ρ u S : ℝ → ℝ → ℝ}
    (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    deriv (fun s ↦ entropyDensity γ τ ρ_bar (ρ s p.2) (u s p.2) (S s p.2)) p.1 +
        deriv (fun y ↦ entropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y)) p.2 +
        S p.1 p.2 ^ 2 = 0 := by
  have dρt := hasDerivAt_fst hΩ hsol.contDiff_ρ hp
  have dut := hasDerivAt_fst hΩ hsol.contDiff_u hp
  have dSt := hasDerivAt_fst hΩ hsol.contDiff_S hp
  have hpt := hasDerivAt_pressure_fst γ hΩ hsol.contDiff_ρ hsol.ρ_pos hp
  have hdt_split :
      deriv (fun s ↦ entropyDensity γ τ ρ_bar (ρ s p.2) (u s p.2) (S s p.2)) p.1 =
        deriv (fun s ↦ 1 / (γ - 1) * pressure γ (ρ s p.2)) p.1 -
          γ / (γ - 1) * deriv (fun s ↦ ρ s p.2) p.1 +
          deriv (fun s ↦ τ * ρ s p.2 * S s p.2 ^ 2 / 2) p.1 +
          deriv (fun s ↦ ρ s p.2 * u s p.2 ^ 2 / 2) p.1 := by
    have h1 := (hd_sub (hd_cmul (1 / (γ - 1)) hpt) (hd_cmul (γ / (γ - 1)) dρt)).add_const
      ((γ * ρ_bar - pressure γ ρ_bar) / (γ - 1))
    have h2 := hd_divc 2 (hd_mul (hd_cmul τ dρt) (hd_pow 2 dSt))
    have h3 := hd_divc 2 (hd_mul dρt (hd_pow 2 dut))
    have htot : HasDerivAt (fun s ↦ entropyDensity γ τ ρ_bar (ρ s p.2) (u s p.2) (S s p.2))
        _ p.1 :=
      (hd_add (hd_add h1 h2) h3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [entropyDensity_apply]; ring)
    rw [htot.deriv, (hd_cmul (1 / (γ - 1)) hpt).deriv, h2.deriv, h3.deriv]
  have hdx_split := (hasDerivAt_entropyFlux_snd γ τ hΩ hsol hp).deriv
  have hp_adv := pressure_advection_identity hγ hΩ hsol hp
  have hk_id := kinetic_energy_identity hΩ hsol hp
  have hs_id := stress_dissipation_identity hΩ hsol hp
  have hm := hsol.mass_eq p hp
  rw [hdt_split, hdx_split]
  linear_combination -hp_adv - hk_id - hs_id - γ / (γ - 1) * hm

/-- Repaired entropy dissipation equality for divergence-form solutions. -/
theorem entropyDissipation_eq_zero_of_isDivFormSol {γ τ ρ_bar : ℝ} (hγ : 1 < γ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ρ u S : ℝ → ℝ → ℝ}
    (hsol : IsDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    deriv (fun s ↦ entropyDensity γ τ ρ_bar (ρ s p.2) (u s p.2) (S s p.2)) p.1 +
        deriv (fun y ↦ entropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y)) p.2 +
        S p.1 p.2 ^ 2 = 0 :=
  entropyDissipation_eq_zero hγ hΩ ((isDivFormSol_iff_isNonDivFormSol hΩ).mp hsol) hp

end EntropyDissipation

section PrintedFluxErratum

/-- Printed entropy flux with the erroneous `+ \frac{\gamma}{\gamma - 1} \rho u` term from
the source manuscript. -/
@[expose, nolint defsWithUnderscore]
def printedEntropyFlux (γ τ ρ u S : ℝ) : ℝ :=
  γ / (γ - 1) * u * pressure γ ρ + γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
    τ * ρ * u * S ^ 2 / 2 - u * S

/-- Definitional equality for `printedEntropyFlux`. -/
theorem printedEntropyFlux_def (γ τ : ℝ) :
    printedEntropyFlux γ τ = fun ρ u S ↦
      γ / (γ - 1) * u * pressure γ ρ + γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
        τ * ρ * u * S ^ 2 / 2 - u * S :=
  rfl

/-- Pointwise evaluation of `printedEntropyFlux`. -/
@[simp, grind =]
theorem printedEntropyFlux_apply (γ τ ρ u S : ℝ) :
    printedEntropyFlux γ τ ρ u S =
      γ / (γ - 1) * u * pressure γ ρ + γ / (γ - 1) * ρ * u + ρ * u ^ 3 / 2 +
        τ * ρ * u * S ^ 2 / 2 - u * S :=
  rfl

/-- Exact residual of the printed entropy dissipation expression for any $C^1$ solution:
replacing `- \frac{\gamma}{\gamma - 1} \rho u` by `+ \frac{\gamma}{\gamma - 1} \rho u` leaves
the residual $\frac{2 \gamma}{\gamma - 1} (\rho u)_x$. -/
theorem printedEntropyDissipation_eq {γ τ ρ_bar : ℝ} (hγ : 1 < γ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ρ u S : ℝ → ℝ → ℝ}
    (hsol : IsNonDivFormSol γ τ Ω ρ u S) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    deriv (fun s ↦ entropyDensity γ τ ρ_bar (ρ s p.2) (u s p.2) (S s p.2)) p.1 +
        deriv (fun y ↦ printedEntropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y)) p.2 +
        S p.1 p.2 ^ 2 =
      2 * γ / (γ - 1) * deriv (fun y ↦ ρ p.1 y * u p.1 y) p.2 := by
  have hflux_hd := hasDerivAt_entropyFlux_snd γ τ hΩ hsol hp
  have hprod_hd := hd_mul (hasDerivAt_snd hΩ hsol.contDiff_ρ hp)
    (hasDerivAt_snd hΩ hsol.contDiff_u hp)
  have hprinted_hd :
      HasDerivAt (fun y ↦ printedEntropyFlux γ τ (ρ p.1 y) (u p.1 y) (S p.1 y)) _ p.2 :=
    (hd_add hflux_hd (hd_cmul (2 * γ / (γ - 1)) hprod_hd)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [printedEntropyFlux_apply, entropyFlux_apply]; ring)
  rw [hprinted_hd.deriv, ← hflux_hd.deriv, ← hprod_hd.deriv]
  have h0 := entropyDissipation_eq_zero (ρ_bar := ρ_bar) hγ hΩ hsol hp
  linarith

private def ceRho (t _x : ℝ) : ℝ := (t + 1)⁻¹

private def ceU (t x : ℝ) : ℝ := x * (t + 1)⁻¹

private def ceS1D (t : ℝ) : ℝ :=
  Real.exp (-(t + 1) ^ 2 / 2) * (1 + ∫ s in (0 : ℝ)..t, Real.exp ((s + 1) ^ 2 / 2))

private def ceS (t _x : ℝ) : ℝ := ceS1D t

private lemma hasDerivAt_ceS1D (t : ℝ) :
    HasDerivAt ceS1D (-(t + 1) * ceS1D t + 1) t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp ((s + 1) ^ 2 / 2)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (((continuous_id.add continuous_const).pow 2).div_const 2)
  have hI1 := (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
    hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_add 1
  have hpow : HasDerivAt (fun r : ℝ ↦ -(r + 1) ^ 2 / 2) (-(t + 1)) t :=
    ((((hasDerivAt_id' t).add_const (1 : ℝ)).pow 2).neg.div_const 2).congr_deriv (by ring)
  refine (hpow.exp.mul hI1).congr_deriv ?_
  have hexp_cancel : Real.exp (-(t + 1) ^ 2 / 2) * f t = 1 := by
    dsimp only [f]
    rw [← Real.exp_add, show -(t + 1) ^ 2 / 2 + (t + 1) ^ 2 / 2 = 0 by ring, Real.exp_zero]
  change (Real.exp (-(t + 1) ^ 2 / 2) * -(t + 1)) * (1 + ∫ s in (0 : ℝ)..t, f s) +
      Real.exp (-(t + 1) ^ 2 / 2) * f t = -(t + 1) * ceS1D t + 1
  rw [hexp_cancel]; dsimp only [ceS1D, f]; ring

private lemma contDiff_ceS1D : ContDiff ℝ 1 ceS1D := by
  have hd : Differentiable ℝ ceS1D := fun t ↦ (hasDerivAt_ceS1D t).differentiableAt
  refine contDiff_one_iff_deriv.mpr ⟨hd, ?_⟩
  rw [show deriv ceS1D = fun t ↦ -(t + 1) * ceS1D t + 1 from
    funext fun t ↦ (hasDerivAt_ceS1D t).deriv]
  exact ((continuous_id.add continuous_const).neg.mul hd.continuous).add continuous_const

private lemma ce_isNonDivFormSol :
    IsNonDivFormSol 2 1 (Ioi (0 : ℝ) ×ˢ univ) ceRho ceU ceS := by
  let Ω : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hcd_ρ : ContDiffOn ℝ 1 (Function.uncurry ceRho) Ω :=
    (contDiff_fst.add contDiff_const).contDiffOn.inv fun p hp ↦
      by linarith [show (0 : ℝ) < p.1 from hp.1]
  refine ⟨hcd_ρ, contDiff_snd.contDiffOn.mul hcd_ρ,
    (contDiff_ceS1D.comp contDiff_fst).contDiffOn,
    fun p hp ↦ inv_pos.mpr (by linarith [show (0 : ℝ) < p.1 from hp.1]),
    fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hne : p.1 + 1 ≠ 0 := by linarith [show (0 : ℝ) < p.1 from hp.1]
    have h1 := ((hasDerivAt_id' p.1).add_const (1 : ℝ)).inv hne
    have h2 := ((hasDerivAt_id' p.2).mul_const (p.1 + 1)⁻¹).const_mul (p.1 + 1)⁻¹
    rw [show deriv (fun s ↦ ceRho s p.2) p.1 = -1 / (p.1 + 1) ^ 2 from h1.deriv,
      show deriv (fun y ↦ ceRho p.1 y * ceU p.1 y) p.2 = (p.1 + 1)⁻¹ * (1 * (p.1 + 1)⁻¹)
        from h2.deriv]
    field_simp [hne]; ring
  · have hne : p.1 + 1 ≠ 0 := by linarith [show (0 : ℝ) < p.1 from hp.1]
    have hut := (((hasDerivAt_id' p.1).add_const (1 : ℝ)).inv hne).const_mul p.2
    have hux := (hasDerivAt_id' p.2).mul_const (p.1 + 1)⁻¹
    have hpx : deriv (fun y ↦ pressure 2 (ceRho p.1 y)) p.2 = 0 := by
      change deriv (fun _ ↦ pressure 2 (p.1 + 1)⁻¹) p.2 = 0; exact deriv_const p.2 _
    have hSx : deriv (fun y ↦ ceS p.1 y) p.2 = 0 := by
      change deriv (fun _ ↦ ceS1D p.1) p.2 = 0; exact deriv_const p.2 _
    rw [show deriv (fun s ↦ ceU s p.2) p.1 = p.2 * (-1 / (p.1 + 1) ^ 2) from hut.deriv,
      show deriv (fun y ↦ ceU p.1 y) p.2 = 1 * (p.1 + 1)⁻¹ from hux.deriv, hpx, hSx]
    change (p.1 + 1)⁻¹ * (p.2 * (-1 / (p.1 + 1) ^ 2)) +
      (p.1 + 1)⁻¹ * (p.2 * (p.1 + 1)⁻¹) * (1 * (p.1 + 1)⁻¹) + 0 = 0
    field_simp [hne]; ring
  · have hne : p.1 + 1 ≠ 0 := by linarith [show (0 : ℝ) < p.1 from hp.1]
    have hux := (hasDerivAt_id' p.2).mul_const (p.1 + 1)⁻¹
    have hSx : deriv (fun y ↦ ceS p.1 y) p.2 = 0 := by
      change deriv (fun _ ↦ ceS1D p.1) p.2 = 0; exact deriv_const p.2 _
    rw [show deriv (fun s ↦ ceS s p.2) p.1 = -(p.1 + 1) * ceS1D p.1 + 1 from
        (hasDerivAt_ceS1D p.1).deriv,
      hSx, show deriv (fun y ↦ ceU p.1 y) p.2 = 1 * (p.1 + 1)⁻¹ from hux.deriv]
    change 1 * (p.1 + 1)⁻¹ * (-(p.1 + 1) * ceS1D p.1 + 1 + p.2 * (p.1 + 1)⁻¹ * 0) -
      1 * (p.1 + 1)⁻¹ = -ceS1D p.1
    field_simp [hne]; ring

/-- Explicit $C^1$ counterexample disproving the printed entropy dissipation equality:
on $\Omega = (0, \infty) \times \mathbb{R}$ with $\gamma = 2$ and $\tau = 1$, the smooth positive
divergence-form solution $\rho(t, x) = (t + 1)^{-1}$, $u(t, x) = x (t + 1)^{-1}$,
$S(t, x) = e^{-(t+1)^2/2}(1 + \int_0^t e^{(s+1)^2/2}\,ds)$ satisfies `IsDivFormSol` yet yields
printed entropy dissipation residual `1 ≠ 0` at `(1, 0)` for every reference density
$\bar{\rho} \in \mathbb{R}$ (in particular for every $\bar{\rho} > 0$). -/
theorem exists_printedEntropyDissipation_ne_zero :
    ∃ ρ u S : ℝ → ℝ → ℝ,
      IsDivFormSol 2 1 (Ioi (0 : ℝ) ×ˢ univ) ρ u S ∧
        ∀ ρ_bar : ℝ,
          deriv (fun s ↦ entropyDensity 2 1 ρ_bar (ρ s 0) (u s 0) (S s 0)) 1 +
              deriv (fun y ↦ printedEntropyFlux 2 1 (ρ 1 y) (u 1 y) (S 1 y)) 0 +
            S 1 0 ^ 2 = 1 ∧
          deriv (fun s ↦ entropyDensity 2 1 ρ_bar (ρ s 0) (u s 0) (S s 0)) 1 +
              deriv (fun y ↦ printedEntropyFlux 2 1 (ρ 1 y) (u 1 y) (S 1 y)) 0 +
            S 1 0 ^ 2 ≠ 0 := by
  have hΩ : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine ⟨ceRho, ceU, ceS, (isDivFormSol_iff_isNonDivFormSol hΩ).mpr ce_isNonDivFormSol,
    fun ρ_bar ↦ ?_⟩
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨by norm_num, mem_univ _⟩
  have hval := printedEntropyDissipation_eq (ρ_bar := ρ_bar) (by norm_num) hΩ ce_isNonDivFormSol hp1
  have hderiv1 : deriv (fun y ↦ ceRho 1 y * ceU 1 y) 0 = 1 / 4 := by
    have heq : (fun y : ℝ ↦ ceRho 1 y * ceU 1 y) = fun y ↦ (1 / 4 : ℝ) * y :=
      funext fun y ↦ by dsimp only [ceRho, ceU]; ring
    rw [heq]; simp
  have heq1 : deriv (fun s ↦ entropyDensity 2 1 ρ_bar (ceRho s 0) (ceU s 0) (ceS s 0)) 1 +
      deriv (fun y ↦ printedEntropyFlux 2 1 (ceRho 1 y) (ceU 1 y) (ceS 1 y)) 0 +
      ceS 1 0 ^ 2 = 1 := by
    rw [hval, hderiv1]; norm_num
  exact ⟨heq1, by rw [heq1]; norm_num⟩

end PrintedFluxErratum

end Papers.arxiv_2202_05634
