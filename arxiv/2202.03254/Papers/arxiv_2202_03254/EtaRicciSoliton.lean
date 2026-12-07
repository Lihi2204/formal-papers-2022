module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Young Jin Suh, and Uday Chand De,
"Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons", arXiv:2202.03254 (v2), https://arxiv.org/abs/2202.03254 (DOI:
10.1142/S0219887823501748). Original paper copyright (c) 2022 the author(s), licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2202_03254.Existence
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# $\eta$-Ricci Solitons on Perfect Fluid Spacetimes Obeying $f(\mathcal{R})$-Gravity

Formalization of Section 4 of Krishnendu De, Young Jin Suh, and Uday Chand De, *Characterizations
of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with different gradient
solitons* (`arXiv:2202.03254v2`), covering $\eta$-Ricci solitons with potential vector field equal
to the unit timelike fluid velocity $\rho$ and auxiliary $1$-form equal to $\mathcal{B}$, Killing
vector field equivalences, repaired pressure-threshold `↔` characterizations across both signs of
$f_{\mathcal{R}}(\mathcal{R}_0)$, four-dimensional Einstein static spacetime counterexamples
(including quadratic Starobinsky $f''(\mathcal{R}_0) \neq 0$ and critical $f'(\mathcal{R}_0) = 0$
models), the Poisson equation, cosmological equation-of-state `↔` specializations, and curved
four-dimensional de Sitter and Einstein static Starobinsky witnesses.

## Main declarations

- **Section 4 structural identities & Killing vector characterization**:
  `Papers.arxiv_2202_03254.ricciTensor_eq_of_isEtaRicciSoliton_velocity`,
  `Papers.arxiv_2202_03254.scalarCurvature_eq_of_isEtaRicciSoliton_velocity`,
  `Papers.arxiv_2202_03254.neg_frAlpha1_add_four_mul_frAlpha2_eq_etaRicciSoliton`,
  `Papers.arxiv_2202_03254.frAlpha1_sub_frAlpha2_eq_beta2_sub_beta1`,
  `Papers.arxiv_2202_03254.beta2_eq_neg_frAlpha2_sub_divVec_div_three`,
  `Papers.arxiv_2202_03254.beta2_eq_neg_frAlpha2_of_divVec_eq_zero`,
  `Papers.arxiv_2202_03254.beta2_and_beta1_eq_perfectFluid_frGravity`,
  `Papers.arxiv_2202_03254.lieDerivMetric_velocity_eq_perfectFluid_frGravity`,
  `Papers.arxiv_2202_03254.lieDerivMetric_velocity_eq_zero_iff`,
  `Papers.arxiv_2202_03254.pressure_and_density_eq_const_of_divVec_eq_zero`.
- **Repaired pressure-threshold regime `↔` classifications**:
  `Papers.arxiv_2202_03254.etaRicciSoliton_isSteady_iff_pressure`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isExpanding_iff_mul_neg`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isShrinking_iff_mul_pos`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isExpanding_iff_pressure_of_deriv_pos`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isShrinking_iff_pressure_of_deriv_pos`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isExpanding_iff_pressure_of_deriv_neg`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_isShrinking_iff_pressure_of_deriv_neg`.
- **Four-dimensional Einstein static spacetime $\mathbb{R} \times_1 S^3$ & counterexamples**:
  `Papers.arxiv_2202_03254.sphere3RoundMetric`,
  `Papers.arxiv_2202_03254.einsteinStaticMetric4`,
  `Papers.arxiv_2202_03254.einsteinStaticVelocity`,
  `Papers.arxiv_2202_03254.einsteinStaticNegTimePotential`,
  `Papers.arxiv_2202_03254.einsteinStaticBasepoint`,
  `Papers.arxiv_2202_03254.einsteinStaticMetric4_shrinking_of_printed_expanding_bound`,
  `Papers.arxiv_2202_03254.einsteinStaticMetric4_starobinsky_shrinking_of_printed_bound`,
  `Papers.arxiv_2202_03254.einsteinStaticMetric4_shrinking_of_neg_deriv_pressure_bound`,
  `Papers.arxiv_2202_03254.einsteinStaticMetric4_critical_starobinsky_not_steady`.
- **Poisson equation & cosmological era `↔` characterizations**:
  `Papers.arxiv_2202_03254.dalembertian_eq_of_etaRicciSoliton_lorentzGrad`,
  `Papers.arxiv_2202_03254.dalembertian_eq_zero_iff_state_of_etaRicciSoliton_lorentzGrad`,
  `Papers.arxiv_2202_03254.beta2_and_beta1_of_isDarkMatterEra`,
  `Papers.arxiv_2202_03254.isDarkMatterEra_iff_beta1_eq`,
  `Papers.arxiv_2202_03254.beta2_and_beta1_of_isStiffMatter`,
  `Papers.arxiv_2202_03254.isStiffMatter_iff_beta1_eq`,
  `Papers.arxiv_2202_03254.beta2_and_beta1_of_isRadiationEra`,
  `Papers.arxiv_2202_03254.isRadiationEra_iff_beta1_eq`,
  `Papers.arxiv_2202_03254.beta2_and_beta1_of_isDustMatter`,
  `Papers.arxiv_2202_03254.isDustMatter_iff_beta1_eq`.
- **Curved four-dimensional Starobinsky ($f''(\mathcal{R}_0) \neq 0$) witnesses**:
  `Papers.arxiv_2202_03254.etaRicciSoliton_poisson_starobinsky_witness_flatDeSitter`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_stiffMatter_starobinsky_witness_einsteinStatic`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_radiationEra_starobinsky_witness_einsteinStatic`,
  `Papers.arxiv_2202_03254.etaRicciSoliton_dustMatter_starobinsky_witness_einsteinStatic`.

## Source correspondence

- `arXiv:2202.03254v2` (`gradient_soliton_in_F_R_-gravity.tex`):
  - Section 4, Eqs. (4.1)–(4.7) (–):
    `ricciTensor_eq_of_isEtaRicciSoliton_velocity`,
    `scalarCurvature_eq_of_isEtaRicciSoliton_velocity`,
    `neg_frAlpha1_add_four_mul_frAlpha2_eq_etaRicciSoliton`,
    `frAlpha1_sub_frAlpha2_eq_beta2_sub_beta1`,
    `beta2_eq_neg_frAlpha2_sub_divVec_div_three`,
    `beta2_eq_neg_frAlpha2_of_divVec_eq_zero`.
  - Section 4, Theorem 4.1 (, lines 290–293):
    `etaRicciSoliton_isSteady_iff_pressure`, `etaRicciSoliton_isExpanding_iff_mul_neg`,
    `etaRicciSoliton_isShrinking_iff_mul_pos`,
    `etaRicciSoliton_isExpanding_iff_pressure_of_deriv_pos`,
    `etaRicciSoliton_isShrinking_iff_pressure_of_deriv_pos`,
    `etaRicciSoliton_isExpanding_iff_pressure_of_deriv_neg`,
    `etaRicciSoliton_isShrinking_iff_pressure_of_deriv_neg`.
  - Section 4, Eq. (4.8) and Theorem 4.2:
    `beta2_and_beta1_eq_perfectFluid_frGravity`,
    `dalembertian_eq_of_etaRicciSoliton_lorentzGrad`,
    `dalembertian_eq_zero_iff_state_of_etaRicciSoliton_lorentzGrad`.
  - Section 4, Examples 4.1–4.3 (lines 310–339): `beta2_and_beta1_of_isDarkMatterEra`,
    `isDarkMatterEra_iff_beta1_eq`, `beta2_and_beta1_of_isStiffMatter`,
    `isStiffMatter_iff_beta1_eq`, `beta2_and_beta1_of_isRadiationEra`,
    `isRadiationEra_iff_beta1_eq`.

## Formalization notes

- **Section 4, Theorem 4.1 (, lines 290–293)**: Eq. (4.7) gives $\beta_2 =
  -(2\kappa^2 p + f(\mathcal{R})) / (2 f_{\mathcal{R}}(\mathcal{R}))$ when $\mathrm{div}\,\rho = 0$.
  The printed expanding and shrinking clauses omit the minus sign before $f(\mathcal{R}) /
  (2\kappa^2)$, implicitly require $f_{\mathcal{R}}(\mathcal{R}_0) > 0$ (flipped when
  $f_{\mathcal{R}}(\mathcal{R}_0) < 0$), and fail at critical points $f_{\mathcal{R}}(\mathcal{R}_0)
  = 0$. All three points are demonstrated on the four-dimensional Einstein static universe
  $\mathbb{R} \times_1 S^3$ (`einsteinStaticMetric4_shrinking_of_printed_expanding_bound`,
  `einsteinStaticMetric4_starobinsky_shrinking_of_printed_bound`,
  `einsteinStaticMetric4_shrinking_of_neg_deriv_pressure_bound`, and
  `einsteinStaticMetric4_critical_starobinsky_not_steady`).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Structural Identities and Killing Vector Equivalence Along Fluid Velocity -/

section StructuralIdentities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ β₁ β₂ : ℝ}

/-- For an `η`-Ricci soliton whose potential vector field is `ρ` and whose `1`-form is the metric
dual `B_x(u) = g_x(u, ρ_x)`, expanding the Lie derivative of `g` expresses the Ricci tensor as
`Ric_x(u, v) = -(1 / 2) (g_x(∇_u ρ, v) + g_x(u, ∇_v ρ)) - β₂ g_x(u, v) - β₁ B_x(u) B_x(v)`. -/
theorem ricciTensor_eq_of_isEtaRicciSoliton_velocity
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      -(1 / 2) * (g x (g.leviCivitaConnection ρ x u) v + g x u (g.leviCivitaConnection ρ x v)) -
        β₂ * g x u v - β₁ * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v := by
  have h := hsol.soliton_eq x u v
  rw [g.lieDerivMetric_apply] at h
  linarith

/-- Contracting an `η`-Ricci soliton with potential field `ρ` and `1`-form `B` on a
four-dimensional perfect fluid spacetime yields `R(x) = -div_∇(ρ)(x) - 4 β₂ + β₁`. -/
theorem scalarCurvature_eq_of_isEtaRicciSoliton_velocity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      -divVec g.leviCivitaConnection ρ x - 4 * β₂ + β₁ := by
  have : Nonempty M := ⟨x⟩
  have htr := hsol.divVec_add_scalarCurvature (perfectFluidForm_apply g ρ) x
  rw [hpf.finrank_eq_four, hpf.unit_timelike x] at htr
  push_cast at htr
  linarith

/-- Equating the two scalar curvature trace expressions on a four-dimensional perfect fluid
spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity and admitting an `η`-Ricci
soliton along `ρ` yields `-α₁(x) + 4 α₂(x) = -div_∇(ρ)(x) - 4 β₂ + β₁`. -/
theorem neg_frAlpha1_add_four_mul_frAlpha2_eq_etaRicciSoliton
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    -frAlpha1 f κ R₀ p σ x + 4 * frAlpha2 f κ R₀ p x =
      -divVec g.leviCivitaConnection ρ x - 4 * β₂ + β₁ := by
  have h1 := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x
  have h2 := scalarCurvature_eq_of_isEtaRicciSoliton_velocity hpf hsol x
  rw [hR x] at h2
  linarith

/-- Evaluating both the `f(R)`-gravity Ricci decomposition and the `η`-Ricci soliton Ricci formula
on `(ρ_x, ρ_x)` and using `g_x(∇_{ρ_x} ρ, ρ_x) = 0` yields `α₁(x) - α₂(x) = β₂ - β₁`. -/
theorem frAlpha1_sub_frAlpha2_eq_beta2_sub_beta1
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    frAlpha1 f κ R₀ p σ x - frAlpha2 f κ R₀ p x = β₂ - β₁ := by
  have hric1 := ricciTensor_perfectFluid_frGravity hfR hR hf' x (ρ x) (ρ x)
  have hric2 := ricciTensor_eq_of_isEtaRicciSoliton_velocity hsol x (ρ x) (ρ x)
  rw [hpf.perfectFluidForm_self x, hpf.unit_timelike x] at hric1
  rw [hpf.apply_leviCivitaConnection_velocity_self x (ρ x),
    hpf.apply_velocity_leviCivitaConnection x (ρ x),
    hpf.perfectFluidForm_self x, hpf.unit_timelike x] at hric2
  linarith

/-- Eliminating `α₁(x)` and `β₁` between the trace and timelike-contraction equations gives
`β₂ = -α₂(x) - div_∇(ρ)(x) / 3`. -/
theorem beta2_eq_neg_frAlpha2_sub_divVec_div_three
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    β₂ = -frAlpha2 f κ R₀ p x - divVec g.leviCivitaConnection ρ x / 3 := by
  have h4 := neg_frAlpha1_add_four_mul_frAlpha2_eq_etaRicciSoliton hpf hfR hR hf' hsol x
  have h5 := frAlpha1_sub_frAlpha2_eq_beta2_sub_beta1 hpf hfR hR hf' hsol x
  linarith

/-- When the velocity vector field `ρ` has vanishing divergence at `x`, the soliton parameter `β₂`
reduces to `-(2 κ² p(x) + f(R₀)) / (2 f'(R₀))`. -/
theorem beta2_eq_neg_frAlpha2_of_divVec_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    {x : M} (hdiv : divVec g.leviCivitaConnection ρ x = 0) :
    β₂ = -(2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) := by
  rw [beta2_eq_neg_frAlpha2_sub_divVec_div_three hpf hfR hR hf' hsol x, hdiv, frAlpha2_apply]
  ring

/-- Explicit formulas for both soliton constants `(β₂, β₁)` in terms of `div_∇(ρ)(x)`, isotropic
pressure `p(x)`, energy density `σ(x)`, and `f(R₀)`, `f'(R₀)` on a constant-scalar-curvature
perfect fluid spacetime in `f(R)`-gravity. -/
theorem beta2_and_beta1_eq_perfectFluid_frGravity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    β₂ = -divVec g.leviCivitaConnection ρ x / 3 -
        (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) ∧
      β₁ = -divVec g.leviCivitaConnection ρ x / 3 -
        κ ^ 2 * (p x + σ x) / deriv f R₀ := by
  have h5 := frAlpha1_sub_frAlpha2_eq_beta2_sub_beta1 hpf hfR hR hf' hsol x
  have h6 := beta2_eq_neg_frAlpha2_sub_divVec_div_three hpf hfR hR hf' hsol x
  rw [frAlpha1_apply, frAlpha2_apply] at h5
  rw [frAlpha2_apply] at h6
  refine ⟨by linarith, by linarith⟩

/-- **Metric Lie-derivative decomposition along fluid velocity**: for an `η`-Ricci soliton along
`ρ` in constant-scalar-curvature `f(R)`-gravity,
`(𝓛_ρ g)_x = -2 (α₂(x) + β₂) g_x - 2 (α₁(x) + β₁) B_x ⊗ B_x`. -/
theorem lieDerivMetric_velocity_eq_perfectFluid_frGravity
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection ρ x u v =
      -2 * (frAlpha2 f κ R₀ p x + β₂) * g x u v -
        2 * (frAlpha1 f κ R₀ p σ x + β₁) *
          perfectFluidForm g ρ x u * perfectFluidForm g ρ x v := by
  have h1 := hsol.soliton_eq x u v
  have h2 := ricciTensor_perfectFluid_frGravity hfR hR hf' x u v
  linarith

/-- **Killing velocity characterization (`↔`)**: on a four-dimensional constant-scalar-curvature
perfect fluid spacetime in `f(R)`-gravity (`f'(R₀) ≠ 0`) admitting an `η`-Ricci soliton along `ρ`,
`ρ` is a Killing vector field (`𝓛_ρ g = 0` everywhere) if and only if `α₁(x) = -β₁` and
`α₂(x) = -β₂` everywhere. -/
theorem lieDerivMetric_velocity_eq_zero_iff
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) :
    (∀ x : M, g.lieDerivMetric g.leviCivitaConnection ρ x = 0) ↔
      ∀ x : M, frAlpha1 f κ R₀ p σ x = -β₁ ∧ frAlpha2 f κ R₀ p x = -β₂ := by
  refine ⟨fun hkill x ↦ ?_, fun hcoeff x ↦ ?_⟩
  · have hlin : ∀ u v : TangentSpace I x,
        (-2 * (frAlpha2 f κ R₀ p x + β₂)) * g x u v +
          (-2 * (frAlpha1 f κ R₀ p σ x + β₁)) *
            perfectFluidForm g ρ x u * perfectFluidForm g ρ x v = 0 := fun u v ↦ by
      have h0 : g.lieDerivMetric g.leviCivitaConnection ρ x u v = 0 :=
        DFunLike.congr_fun (DFunLike.congr_fun (hkill x) u) v
      have hdec := lieDerivMetric_velocity_eq_perfectFluid_frGravity hfR hR hf' hsol x u v
      linarith
    obtain ⟨ha, hb⟩ := hpf.eq_zero_of_metric_add_form_eq_zero hlin
    exact ⟨by linarith, by linarith⟩
  · ext u v
    obtain ⟨h1, h2⟩ := hcoeff x
    rw [lieDerivMetric_velocity_eq_perfectFluid_frGravity hfR hR hf' hsol x u v, h1, h2]
    simp only [LinearMap.zero_apply]
    ring

/-- **Constancy of isotropic pressure and energy density when `div_∇(ρ) = 0`**: when the fluid
velocity is divergence-free everywhere, `p` and `σ` are globally constant and determined by
`(β₁, β₂, f(R₀), f'(R₀), κ)`. -/
theorem pressure_and_density_eq_const_of_divVec_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    p x = -(2 * β₂ * deriv f R₀ + f R₀) / (2 * κ ^ 2) ∧
      σ x = (2 * (β₂ - β₁) * deriv f R₀ + f R₀) / (2 * κ ^ 2) := by
  obtain ⟨hβ₂, hβ₁⟩ := beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x
  rw [hdiv x, neg_zero, zero_div] at hβ₂ hβ₁
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  have h2κ2 : 2 * κ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hκ2
  have hd2 : 2 * deriv f R₀ ≠ 0 := mul_ne_zero two_ne_zero hf'
  field_simp [hf', hd2] at hβ₂ hβ₁
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff h2κ2]
    linarith
  · rw [eq_div_iff h2κ2]
    linarith

end StructuralIdentities

/-! ### 2. Repaired Pressure-Threshold Regime Classification for Divergence-Free Velocity -/

section RegimeClassification
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ β₁ β₂ : ℝ}

/-- **Steady regime characterization (`↔`)**: on a constant-scalar-curvature perfect fluid
spacetime obeying `f(R)`-gravity with `f'(R₀) ≠ 0` and divergence-free velocity `ρ`, an `η`-Ricci
soliton along `ρ` is steady (`β₂ = 0`) if and only if `p(x) = -f(R₀) / (2 κ²)`. -/
theorem etaRicciSoliton_isSteady_iff_pressure
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsSteadySoliton β₂ ↔ p x = -f R₀ / (2 * κ ^ 2) := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf' hsol (hdiv x)
  have hκ2 : (2 * κ ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hfR.kappa_ne_zero)
  have hd2 : (2 * deriv f R₀ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hf'
  rw [isSteadySoliton_iff, hβ₂, div_eq_zero_iff, eq_div_iff hκ2]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · rcases h with hnum | hden
    · linarith
    · exact absurd hden hd2
  · linarith

/-- **Unified sign-independent expanding regime characterization (`↔`)**: for any `f'(R₀) ≠ 0` and
divergence-free velocity `ρ`, the `η`-Ricci soliton is expanding (`0 < β₂`) if and only if
`(2 κ² p(x) + f(R₀)) * f'(R₀) < 0`. -/
theorem etaRicciSoliton_isExpanding_iff_mul_neg
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsExpandingSoliton β₂ ↔ (2 * κ ^ 2 * p x + f R₀) * deriv f R₀ < 0 := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf' hsol (hdiv x)
  have hsq : 0 < 2 * deriv f R₀ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hf')
  rw [isExpandingSoliton_iff, hβ₂]
  have hrewrite : -(2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) =
      -((2 * κ ^ 2 * p x + f R₀) * deriv f R₀) / (2 * deriv f R₀ ^ 2) := by
    field_simp [hf']
  rw [hrewrite, div_pos_iff_of_pos_right hsq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Unified sign-independent shrinking regime characterization (`↔`)**: for any `f'(R₀) ≠ 0` and
divergence-free velocity `ρ`, the `η`-Ricci soliton is shrinking (`β₂ < 0`) if and only if
`0 < (2 κ² p(x) + f(R₀)) * f'(R₀)`. -/
theorem etaRicciSoliton_isShrinking_iff_mul_pos
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsShrinkingSoliton β₂ ↔ 0 < (2 * κ ^ 2 * p x + f R₀) * deriv f R₀ := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf' hsol (hdiv x)
  have hsq : 0 < 2 * deriv f R₀ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hf')
  rw [isShrinkingSoliton_iff, hβ₂]
  have hrewrite : -(2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) =
      -((2 * κ ^ 2 * p x + f R₀) * deriv f R₀) / (2 * deriv f R₀ ^ 2) := by
    field_simp [hf']
  rw [hrewrite, div_lt_iff₀ hsq, zero_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Expanding regime characterization when `f'(R₀) > 0`**: under `0 < f'(R₀)` and vanishing
divergence of `ρ`, the `η`-Ricci soliton is expanding (`0 < β₂`) if and only if
`p(x) < -f(R₀) / (2 κ²)`. -/
theorem etaRicciSoliton_isExpanding_iff_pressure_of_deriv_pos
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf'_pos : 0 < deriv f R₀)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsExpandingSoliton β₂ ↔ p x < -f R₀ / (2 * κ ^ 2) := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf'_pos.ne' hsol (hdiv x)
  have hκ2 : 0 < 2 * κ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hfR.kappa_ne_zero)
  have hd2 : 0 < 2 * deriv f R₀ := mul_pos two_pos hf'_pos
  rw [isExpandingSoliton_iff, hβ₂, div_pos_iff_of_pos_right hd2, lt_div_iff₀' hκ2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Shrinking regime characterization when `f'(R₀) > 0`**: under `0 < f'(R₀)` and vanishing
divergence of `ρ`, the `η`-Ricci soliton is shrinking (`β₂ < 0`) if and only if
`-f(R₀) / (2 κ²) < p(x)`. -/
theorem etaRicciSoliton_isShrinking_iff_pressure_of_deriv_pos
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf'_pos : 0 < deriv f R₀)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsShrinkingSoliton β₂ ↔ -f R₀ / (2 * κ ^ 2) < p x := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf'_pos.ne' hsol (hdiv x)
  have hκ2 : 0 < 2 * κ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hfR.kappa_ne_zero)
  have hd2 : 0 < 2 * deriv f R₀ := mul_pos two_pos hf'_pos
  rw [isShrinkingSoliton_iff, hβ₂, div_lt_iff₀ hd2, div_lt_iff₀' hκ2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Expanding regime characterization when `f'(R₀) < 0`**: under `f'(R₀) < 0` and vanishing
divergence of `ρ`, the negative denominator reverses the strict inequality, so the `η`-Ricci
soliton is expanding (`0 < β₂`) if and only if `-f(R₀) / (2 κ²) < p(x)`. -/
theorem etaRicciSoliton_isExpanding_iff_pressure_of_deriv_neg
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf'_neg : deriv f R₀ < 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsExpandingSoliton β₂ ↔ -f R₀ / (2 * κ ^ 2) < p x := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf'_neg.ne hsol (hdiv x)
  have hκ2 : 0 < 2 * κ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hfR.kappa_ne_zero)
  have hd2 : 2 * deriv f R₀ < 0 := mul_neg_of_pos_of_neg two_pos hf'_neg
  rw [isExpandingSoliton_iff, hβ₂, lt_div_iff_of_neg hd2, div_lt_iff₀' hκ2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Shrinking regime characterization when `f'(R₀) < 0`**: under `f'(R₀) < 0` and vanishing
divergence of `ρ`, the `η`-Ricci soliton is shrinking (`β₂ < 0`) if and only if
`p(x) < -f(R₀) / (2 κ²)`. -/
theorem etaRicciSoliton_isShrinking_iff_pressure_of_deriv_neg
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf'_neg : deriv f R₀ < 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y = 0) (x : M) :
    IsShrinkingSoliton β₂ ↔ p x < -f R₀ / (2 * κ ^ 2) := by
  have hβ₂ := beta2_eq_neg_frAlpha2_of_divVec_eq_zero hpf hfR hR hf'_neg.ne hsol (hdiv x)
  have hκ2 : 0 < 2 * κ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hfR.kappa_ne_zero)
  have hd2 : 2 * deriv f R₀ < 0 := mul_neg_of_pos_of_neg two_pos hf'_neg
  rw [isShrinkingSoliton_iff, hβ₂, div_lt_iff_of_neg hd2, lt_div_iff₀' hκ2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end RegimeClassification

/-! ### 3. Four-Dimensional Einstein Static Spacetime $\mathbb{R} \times_1 S^3$ and Sign/Pole
Counterexamples -/

section EinsteinStaticSpacetime

/-- Ambient Euclidean four-space `ℝ⁴` has real dimension `3 + 1`, enabling unit `3`-sphere
Riemannian instances. -/
scoped instance instFactFinrankEuclideanSpaceFinFour :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Smooth round Riemannian metric on the unit three-sphere `S³ ⊂ ℝ⁴`. -/
def sphere3RoundMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
  (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top

theorem sphere3RoundMetric_def :
    sphere3RoundMetric =
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top := rfl

@[simp, grind =]
theorem sphere3RoundMetric_inner
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓡 3) y) :
    sphere3RoundMetric.inner y u v = inner ℝ u v := by
  rw [sphere3RoundMetric_def, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Four-dimensional **Einstein static spacetime metric** `-dt² + g_{S³}` on
`↥(⊤ : Opens ℝ) × S³`, realized as the static (`f = 1`) generalized Robertson--Walker product
over the round unit three-sphere `S³ ⊂ ℝ⁴`. -/
def einsteinStaticMetric4 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (M := ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const (fun _ ↦ zero_lt_one)
    sphere3RoundMetric

theorem einsteinStaticMetric4_def :
    einsteinStaticMetric4 =
      grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const (fun _ ↦ zero_lt_one)
        sphere3RoundMetric := rfl

@[simp, grind =]
theorem einsteinStaticMetric4_apply
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    einsteinStaticMetric4 q u v =
      -(NormedSpace.fromTangentSpace q.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (tangentSpaceProdEquiv q u).1) *
        NormedSpace.fromTangentSpace q.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (tangentSpaceProdEquiv q v).1)) +
        sphere3RoundMetric.inner q.2 (tangentSpaceProdEquiv q u).2
          (tangentSpaceProdEquiv q v).2 := by
  rw [einsteinStaticMetric4_def, grwWarpedMetric_apply]
  ring

/-- Unit timelike comoving velocity field `∂_t` on the four-dimensional Einstein static spacetime
`↥(⊤ : Opens ℝ) × S³`. -/
def einsteinStaticVelocity :
    Π q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q :=
  grwUnitTimeField (JF := 𝓡 3) (⊤ : Opens ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem einsteinStaticVelocity_def :
    einsteinStaticVelocity =
      grwUnitTimeField (JF := 𝓡 3) (⊤ : Opens ℝ)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := rfl

/-- Non-constant smooth negative cosmic time potential `ψ(t, y) = -t` on `↥(⊤ : Opens ℝ) × S³`. -/
def einsteinStaticNegTimePotential
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ := -q.1.1

theorem einsteinStaticNegTimePotential_def
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    einsteinStaticNegTimePotential q = -q.1.1 := rfl

@[simp, grind =]
theorem einsteinStaticNegTimePotential_apply
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    einsteinStaticNegTimePotential q = -q.1.1 := rfl

/-- `einsteinStaticNegTimePotential` is `C^∞` on `↥(⊤ : Opens ℝ) × S³`. -/
theorem contMDiff_einsteinStaticNegTimePotential :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ einsteinStaticNegTimePotential :=
  (contMDiff_subtype_val.comp contMDiff_fst).neg

/-- Explicit basepoint `(0, e₀)` inhabiting the four-dimensional Einstein static spacetime
`↥(⊤ : Opens ℝ) × S³`. -/
def einsteinStaticBasepoint :
    ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (⟨0, trivial⟩,
    ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0)⟩)

theorem einsteinStaticBasepoint_def :
    einsteinStaticBasepoint =
      (⟨0, trivial⟩,
        ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0,
          mem_sphere_zero_iff_norm.mpr
            ((EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0)⟩) := rfl

/-- `einsteinStaticNegTimePotential` is non-constant (`¬ IsTrivialGradientEinsteinSoliton`). -/
theorem not_isTrivialGradientEinsteinSoliton_einsteinStaticNegTimePotential :
    ¬ IsTrivialGradientEinsteinSoliton einsteinStaticNegTimePotential :=
  not_isTrivialGradientEinsteinSoliton_of_ne
    (x := einsteinStaticBasepoint)
    (y := (⟨1, trivial⟩, einsteinStaticBasepoint.2))
    (by simp [einsteinStaticBasepoint_def, einsteinStaticNegTimePotential_apply])

/-- `einsteinStaticMetric4` has four-dimensional Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_einsteinStaticMetric4 :
    IsLorentzianMetric 3 einsteinStaticMetric4 := by
  have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
    (fun _ ↦ zero_lt_one) sphere3RoundMetric
  rwa [finrank_euclideanSpace_fin, ← einsteinStaticMetric4_def] at h

/-- For any constants `p₀, σ₀ : ℝ`, the four-dimensional Einstein static spacetime equipped with
`einsteinStaticVelocity`, pressure `fun _ ↦ p₀`, and energy density `fun _ ↦ σ₀` is a smooth
four-dimensional perfect fluid spacetime. -/
theorem isPerfectFluidSpacetime_einsteinStaticMetric4 (p₀ σ₀ : ℝ) :
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity
      (fun _ ↦ p₀) (fun _ ↦ σ₀) := by
  rw [isPerfectFluidSpacetime_iff]
  refine ⟨isLorentzianMetric_einsteinStaticMetric4, ?_, ?_, contMDiff_const, contMDiff_const⟩
  · rw [einsteinStaticVelocity_def]
    exact contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
  · intro q
    rw [einsteinStaticMetric4_def, einsteinStaticVelocity_def]
    exact grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
      (fun _ ↦ zero_lt_one) sphere3RoundMetric q

private lemma perfectFluidForm_einsteinStaticVelocity
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity q u =
      -NormedSpace.fromTangentSpace q.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (tangentSpaceProdEquiv q u).1) := by
  rw [perfectFluidForm_apply, einsteinStaticMetric4_apply, einsteinStaticVelocity_def,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  simp [map_zero]

/-- **Ricci tensor of the four-dimensional Einstein static universe**:
`Ric_q(u, v) = 2 (g_q(u, v) + B_q(u) B_q(v))`, reflecting `Ric_{S³} = 2 g_{S³}` and flat time
direction. -/
theorem ricciTensor_einsteinStaticMetric4
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    einsteinStaticMetric4.leviCivitaConnection.ricciTensor q u v =
      2 * (einsteinStaticMetric4 q u v +
        perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity q u *
          perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity q v) := by
  have hricF : sphere3RoundMetric.toNondegenerateMetric.leviCivitaConnection.ricciTensor q.2 =
      (CovariantDerivative.leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor q.2 :=
    ricciTensor_toNondegenerateMetric_eq_of_inner_eq sphere3RoundMetric
      sphere3RoundMetric_inner q.2
  rw [perfectFluidForm_einsteinStaticVelocity, perfectFluidForm_einsteinStaticVelocity,
    einsteinStaticMetric4_apply, einsteinStaticMetric4_def,
    ricciTensor_grwWarpedMetric_const_one, hricF, TauCeti.ricciTensor_sphere,
    sphere3RoundMetric_inner]
  ring

/-- **Constant positive scalar curvature `R = 6` of the four-dimensional Einstein static
universe**. -/
@[simp, grind =]
theorem scalarCurvature_einsteinStaticMetric4
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q = 6 := by
  rw [einsteinStaticMetric4_def, scalarCurvature_grwWarpedMetric_const_one,
    scalarCurvature_toNondegenerateMetric, sphere3RoundMetric_def,
    TauCeti.scalarCurvature_sphereRoundMetric_ofLE]
  norm_num

/-- `einsteinStaticVelocity` equals the metric gradient of `einsteinStaticNegTimePotential`. -/
theorem lorentzGrad_einsteinStaticNegTimePotential :
    lorentzGrad einsteinStaticMetric4 einsteinStaticNegTimePotential = einsteinStaticVelocity := by
  funext q
  refine ((eq_lorentzGrad_iff einsteinStaticMetric4 einsteinStaticNegTimePotential q _).2
    fun v ↦ ?_).symm
  have hcomp : einsteinStaticNegTimePotential =
      (((Neg.neg : ℝ → ℝ) ∘ Subtype.val) ∘ Prod.fst) := rfl
  have hdiff_neg : DifferentiableAt ℝ (Neg.neg : ℝ → ℝ) q.1.1 :=
    differentiableAt_neg_iff.mpr differentiableAt_id
  have hderiv_neg : deriv (Neg.neg : ℝ → ℝ) q.1.1 = -1 := by simp
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
      (((Neg.neg : ℝ → ℝ) ∘ Subtype.val) ∘ Prod.fst) q v =
      mvfderiv 𝓘(ℝ, ℝ) ((Neg.neg : ℝ → ℝ) ∘ Subtype.val) q.1 (tangentSpaceProdEquiv q v).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  rw [einsteinStaticMetric4_apply, einsteinStaticVelocity_def,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField, hcomp, hfst,
    mvfderiv_openReal_eq_mul_timeDeriv, timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hdiff_neg,
    hderiv_neg, sphere3RoundMetric_inner]
  simp only [inner_zero_left, add_zero]
  ring

/-- `einsteinStaticVelocity` is divergence-free everywhere on `einsteinStaticMetric4`. -/
@[simp, grind =]
theorem divVec_einsteinStaticVelocity_eq_zero
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    divVec einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q = 0 := by
  rw [einsteinStaticMetric4_def, einsteinStaticVelocity_def]
  exact divVec_grwUnitTimeField_const_one (⊤ : Opens ℝ) contMDiff_const (fun _ ↦ zero_lt_one)
    sphere3RoundMetric q

/-- `einsteinStaticVelocity` is parallel (`∇ ∂_t = 0`) on `einsteinStaticMetric4`. -/
theorem leviCivitaConnection_einsteinStaticVelocity_eq_zero
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q u = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  rw [einsteinStaticMetric4_def, einsteinStaticVelocity_def,
    leviCivitaConnection_grwUnitTimeField, timeDeriv_def, mvfderiv_const]
  simp only [zero_apply, zero_div, zero_smul, map_zero]
  rfl

/-- `einsteinStaticVelocity` is a Killing vector field (`𝓛_{∂_t} g = 0`) on
`einsteinStaticMetric4`. -/
theorem lieDerivMetric_einsteinStaticVelocity_eq_zero
    (q : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    einsteinStaticMetric4.lieDerivMetric einsteinStaticMetric4.leviCivitaConnection
      einsteinStaticVelocity q = 0 := by
  ext u v
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    leviCivitaConnection_einsteinStaticVelocity_eq_zero,
    leviCivitaConnection_einsteinStaticVelocity_eq_zero]
  simp only [LinearMap.zero_apply, map_zero, zero_apply, add_zero]

/-- `einsteinStaticMetric4` admits a proper shrinking `η`-Ricci soliton along
`einsteinStaticVelocity` with `β₁ = -2` and `β₂ = -2`. -/
theorem isEtaRicciSoliton_einsteinStaticMetric4 :
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    IsShrinkingSoliton (-2) ∧
    ¬ IsExpandingSoliton (-2) := by
  refine ⟨⟨?_, fun q u v ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [einsteinStaticVelocity_def]
    exact contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
  · have hlie : einsteinStaticMetric4.lieDerivMetric einsteinStaticMetric4.leviCivitaConnection
        einsteinStaticVelocity q u v = 0 := by
      rw [lieDerivMetric_einsteinStaticVelocity_eq_zero]
      rfl
    rw [hlie, ricciTensor_einsteinStaticMetric4]
    ring
  · rw [isProperEtaRicciSoliton_iff]
    norm_num
  · rw [isShrinkingSoliton_iff]
    norm_num
  · rw [isExpandingSoliton_iff]
    norm_num

/-- General Starobinsky-$\Lambda$ perfect fluid solution on `einsteinStaticMetric4`: for any
`α, c : ℝ`, setting `f(R) = starobinskyFR α R + c`, `p = 6 α - 1 - c / 2`, and `σ = 3 + 18 α +
c / 2` satisfies `ObeysFRGravity` at `R₀ = 6` with `κ = 1`. -/
theorem obeysFRGravity_einsteinStaticMetric4_starobinsky_shift (α c : ℝ) :
    let f : ℝ → ℝ := fun R ↦ starobinskyFR α R + c
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
      fun _ ↦ 6 * α - 1 - c / 2
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
      fun _ ↦ 3 + 18 * α + c / 2
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    deriv f 6 = 1 + 12 * α ∧
    deriv (deriv f) 6 = 2 * α := by
  dsimp only
  let f : ℝ → ℝ := fun R ↦ starobinskyFR α R + c
  have hderiv : ∀ r : ℝ, deriv f r = 1 + 2 * α * r := fun r ↦
    ((hasDerivAt_starobinskyFR α r).add_const c).deriv
  have hd2 : deriv (deriv f) 6 = 2 * α := by
    have hfun : deriv f = fun r : ℝ ↦ 1 + 2 * α * r := funext hderiv
    have hd : HasDerivAt (fun r : ℝ ↦ 1 + 2 * α * r) (2 * α) 6 := by
      simpa using ((hasDerivAt_id' (6 : ℝ)).const_mul (2 * α)).const_add (1 : ℝ)
    rw [hfun, hd.deriv]
  refine ⟨?_, (hderiv 6).trans (by ring), hd2⟩
  rw [obeysFRGravity_const_scalarCurvature_iff ((contDiff_starobinskyFR α).add contDiff_const)
    one_ne_zero scalarCurvature_einsteinStaticMetric4]
  intro q u v
  rw [hderiv 6, ricciTensor_einsteinStaticMetric4, perfectFluidStressEnergy_apply]
  simp only [starobinskyFR_apply]
  ring

/-- **Counterexample to the unsigned expanding threshold on $\mathbb{R} \times_1 S^3$**: for
Einstein--Hilbert gravity `f = id` (`0 < f'(6) = 1`) with `κ = 1`, `p = -1`, `σ = 3 > 0`, and
proper `η`-Ricci soliton parameters `β₁ = -2`, `β₂ = -2` on `einsteinStaticMetric4`, every
hypothesis of Theorem 4.1 holds and `p < f(6) / (2 κ²)` (`-1 < 3`), yet the soliton is shrinking
(`β₂ = -2 < 0`) rather than expanding. -/
theorem einsteinStaticMetric4_shrinking_of_printed_expanding_bound :
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ -1
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 3
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity p σ ∧
    (∀ q, 0 < σ q) ∧
    ObeysFRGravity einsteinStaticMetric4 id 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    0 < deriv (id : ℝ → ℝ) 6 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    (∀ q, divVec einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q = 0) ∧
    p einsteinStaticBasepoint < (id : ℝ → ℝ) 6 / (2 * (1 : ℝ) ^ 2) ∧
    IsShrinkingSoliton (-2) ∧
    ¬ IsExpandingSoliton (-2) := by
  dsimp only
  obtain ⟨hsol, hprop, hshrink, hnexp⟩ := isEtaRicciSoliton_einsteinStaticMetric4
  refine ⟨isPerfectFluidSpacetime_einsteinStaticMetric4 (-1) 3, fun _ ↦ by norm_num, ?_,
    scalarCurvature_einsteinStaticMetric4, ?_, hsol, hprop,
    divVec_einsteinStaticVelocity_eq_zero, by norm_num, hshrink, hnexp⟩
  · rw [obeysFRGravity_id_iff_obeysEinsteinFieldEquation, obeysEinsteinFieldEquation_iff]
    refine ⟨one_ne_zero, fun q u v ↦ ?_⟩
    rw [ricciTensor_einsteinStaticMetric4, scalarCurvature_einsteinStaticMetric4,
      perfectFluidStressEnergy_apply]
    ring
  · rw [deriv_id]
    exact zero_lt_one

/-- **Higher-order Starobinsky counterexample (`f''(6) = 2 ≠ 0`, `p > 0`, `σ > 0`) to the unsigned
expanding threshold on $\mathbb{R} \times_1 S^3$**: for `f(R) = R + R²` (`starobinskyFR 1`),
`κ = 1`, `p = 5 > 0`, and `σ = 21 > 0`, every hypothesis of Theorem 4.1 and the printed expanding
bound `p = 5 < 21 = f(6) / (2 κ²)` hold with positive pressure, positive energy density, and
non-vanishing second derivative `f''(6) = 2`, yet the soliton is shrinking (`β₂ = -2 < 0`). -/
theorem einsteinStaticMetric4_starobinsky_shrinking_of_printed_bound :
    let f : ℝ → ℝ := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 5
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 21
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity p σ ∧
    (∀ q, 0 < p q ∧ 0 < σ q) ∧
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    0 < deriv f 6 ∧
    deriv (deriv f) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    (∀ q, divVec einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q = 0) ∧
    p einsteinStaticBasepoint < f 6 / (2 * (1 : ℝ) ^ 2) ∧
    IsShrinkingSoliton (-2) ∧
    ¬ IsExpandingSoliton (-2) := by
  dsimp only
  obtain ⟨hsol, hprop, hshrink, hnexp⟩ := isEtaRicciSoliton_einsteinStaticMetric4
  obtain ⟨hfR, _, _⟩ := obeysFRGravity_einsteinStaticMetric4_starobinsky_shift 1 0
  have hf_eq : (fun R : ℝ ↦ starobinskyFR 1 R + 0) = starobinskyFR 1 :=
    funext fun R ↦ add_zero _
  have hp_eq : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (6 : ℝ) * 1 - 1 - 0 / 2) = fun _ ↦ 5 := funext fun _ ↦ by norm_num
  have hσ_eq : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (3 : ℝ) + 18 * 1 + 0 / 2) = fun _ ↦ 21 := funext fun _ ↦ by norm_num
  rw [hf_eq, hp_eq, hσ_eq] at hfR
  refine ⟨isPerfectFluidSpacetime_einsteinStaticMetric4 5 21, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    hfR, scalarCurvature_einsteinStaticMetric4,
    by norm_num [deriv_starobinskyFR],
    by norm_num [deriv_deriv_starobinskyFR],
    hsol, hprop, divVec_einsteinStaticVelocity_eq_zero,
    by norm_num [starobinskyFR_apply], hshrink, hnexp⟩

/-- **Counterexample to unoriented strict inequalities when `f'(R₀) < 0` on
$\mathbb{R} \times_1 S^3$**: for `f(R) = -R` (`f'(6) = -1 < 0`) with `κ = 1`, `p = 1`, `σ = -3`,
and proper `η`-Ricci soliton parameters `β₁ = -2`, `β₂ = -2` on `einsteinStaticMetric4`, every
hypothesis holds and `p < -f(6) / (2 κ²)` (`1 < 3`), yet the soliton is shrinking (`β₂ = -2 < 0`)
rather than expanding because `f'(6) < 0` reverses the strict inequality. -/
theorem einsteinStaticMetric4_shrinking_of_neg_deriv_pressure_bound :
    let f : ℝ → ℝ := fun R ↦ -R
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 1
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ -3
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity p σ ∧
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv f 6 < 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    (∀ q, divVec einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q = 0) ∧
    p einsteinStaticBasepoint < -f 6 / (2 * (1 : ℝ) ^ 2) ∧
    IsShrinkingSoliton (-2) ∧
    ¬ IsExpandingSoliton (-2) := by
  dsimp only
  obtain ⟨hsol, hprop, hshrink, hnexp⟩ := isEtaRicciSoliton_einsteinStaticMetric4
  have hderiv : ∀ r : ℝ, deriv (fun R : ℝ ↦ -R) r = -1 := fun r ↦ by simp
  refine ⟨isPerfectFluidSpacetime_einsteinStaticMetric4 1 (-3), ?_,
    scalarCurvature_einsteinStaticMetric4, by norm_num [hderiv 6], hsol, hprop,
    divVec_einsteinStaticVelocity_eq_zero, by norm_num, hshrink, hnexp⟩
  rw [obeysFRGravity_const_scalarCurvature_iff (f := fun R ↦ -R) contDiff_id.neg one_ne_zero
    scalarCurvature_einsteinStaticMetric4]
  intro q u v
  rw [hderiv 6, ricciTensor_einsteinStaticMetric4, perfectFluidStressEnergy_apply]
  ring

/-- **Critical-point pole counterexample (`f'(R₀) = 0`) on $\mathbb{R} \times_1 S^3$**: for the
quadratic Starobinsky model `f(R) = R - R² / 12` (`starobinskyFR (-1 / 12)`) at `R₀ = 6`, we have
`f(6) = 3`, `f'(6) = 0`, and `f''(6) = -1 / 6 ≠ 0`; with `κ = 1`, `p = -3 / 2`, and `σ = 3 / 2 >
0`, `ObeysFRGravity` and the steady pressure relation `p = -f(6) / (2 κ²)` both hold, yet the
soliton is shrinking (`β₂ = -2 ≠ 0`, `¬ IsSteadySoliton (-2)`), proving that `deriv f R₀ ≠ 0` is
indispensable in Sections 3 and 4. -/
theorem einsteinStaticMetric4_critical_starobinsky_not_steady :
    let f : ℝ → ℝ := starobinskyFR (-1 / 12)
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ -3 / 2
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 3 / 2
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity p σ ∧
    (∀ q, 0 < σ q) ∧
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv f 6 = 0 ∧
    deriv (deriv f) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    (∀ q, divVec einsteinStaticMetric4.leviCivitaConnection einsteinStaticVelocity q = 0) ∧
    p einsteinStaticBasepoint = -f 6 / (2 * (1 : ℝ) ^ 2) ∧
    ¬ IsSteadySoliton (-2) := by
  dsimp only
  obtain ⟨hsol, hprop, _, _⟩ := isEtaRicciSoliton_einsteinStaticMetric4
  obtain ⟨hfR, _, _⟩ := obeysFRGravity_einsteinStaticMetric4_starobinsky_shift (-1 / 12) 0
  have hf_eq : (fun R : ℝ ↦ starobinskyFR (-1 / 12) R + 0) = starobinskyFR (-1 / 12) :=
    funext fun R ↦ add_zero _
  have hp_eq : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (6 : ℝ) * (-1 / 12) - 1 - 0 / 2) = fun _ ↦ -3 / 2 := funext fun _ ↦ by norm_num
  have hσ_eq : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (3 : ℝ) + 18 * (-1 / 12) + 0 / 2) = fun _ ↦ 3 / 2 := funext fun _ ↦ by norm_num
  rw [hf_eq, hp_eq, hσ_eq] at hfR
  refine ⟨isPerfectFluidSpacetime_einsteinStaticMetric4 (-3 / 2) (3 / 2), fun _ ↦ by norm_num,
    hfR, scalarCurvature_einsteinStaticMetric4,
    by norm_num [deriv_starobinskyFR],
    by norm_num [deriv_deriv_starobinskyFR],
    hsol, hprop, divVec_einsteinStaticVelocity_eq_zero,
    by norm_num [starobinskyFR_apply],
    by norm_num [isSteadySoliton_iff]⟩

end EinsteinStaticSpacetime

/-! ### 4. Poisson Equation for Gradient Velocity Fields and Cosmological Era `↔` Formulas -/

section PoissonAndEras
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ ψ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ β₁ β₂ : ℝ}

/-- **Poisson equation for an `η`-Ricci soliton with gradient fluid velocity (Theorem 4.2,
)**: if a four-dimensional perfect fluid spacetime with constant scalar curvature
`R₀` obeying `f(R)`-gravity (`f'(R₀) ≠ 0`) admits an `η`-Ricci soliton `(g, ρ, B, β₁, β₂)` whose
unit timelike velocity field satisfies `ρ = grad_g ψ`, then
`□_g ψ(x) = -3 (β₁ + κ² (p(x) + σ(x)) / f'(R₀))`. -/
theorem dalembertian_eq_of_etaRicciSoliton_lorentzGrad
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hgrad : ρ = lorentzGrad g ψ) (x : M) :
    g.dalembertian ψ x = -3 * (β₁ + κ ^ 2 * (p x + σ x) / deriv f R₀) := by
  have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
  rw [g.dalembertian_def, ← hgrad]
  linarith

/-- **Wave-harmonic characterization (`↔`) of `ψ` in Theorem 4.2**: `□_g ψ(x) = 0` iff
`p(x) + σ(x) = -β₁ f'(R₀) / κ²`. -/
theorem dalembertian_eq_zero_iff_state_of_etaRicciSoliton_lorentzGrad
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hgrad : ρ = lorentzGrad g ψ) (x : M) :
    g.dalembertian ψ x = 0 ↔ p x + σ x = -β₁ * deriv f R₀ / κ ^ 2 := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  rw [dalembertian_eq_of_etaRicciSoliton_lorentzGrad hpf hfR hR hf' hsol hgrad x, eq_div_iff hκ2]
  field_simp [hf']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Dark matter era specialization (`p + σ = 0`, Example 4.1)**: on a constant-scalar-curvature
perfect fluid spacetime in `f(R)`-gravity during the dark matter era, an `η`-Ricci soliton along
`ρ` has `β₂ = -div_∇(ρ)(x) / 3 - (2 κ² p(x) + f(R₀)) / (2 f'(R₀))` and `β₁ = -div_∇(ρ)(x) / 3`. -/
theorem beta2_and_beta1_of_isDarkMatterEra
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdm : IsDarkMatterEra p σ) (x : M) :
    β₂ = -divVec g.leviCivitaConnection ρ x / 3 -
        (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) ∧
      β₁ = -divVec g.leviCivitaConnection ρ x / 3 := by
  obtain ⟨hβ₂, hβ₁⟩ := beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x
  rw [isDarkMatterEra_iff] at hdm
  rw [hdm x, mul_zero, zero_div, sub_zero] at hβ₁
  exact ⟨hβ₂, hβ₁⟩

/-- **Biconditional dark-matter-era characterization (`↔`)**: under `f'(R₀) ≠ 0`, `(p, σ)` is in
the dark matter era iff `β₁ = -div_∇(ρ)(x) / 3` everywhere. -/
theorem isDarkMatterEra_iff_beta1_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) :
    IsDarkMatterEra p σ ↔ ∀ x : M, β₁ = -divVec g.leviCivitaConnection ρ x / 3 := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  rw [isDarkMatterEra_iff]
  refine forall_congr' fun x ↦ ?_
  have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
  refine ⟨fun h ↦ by rw [hβ₁, h, mul_zero, zero_div, sub_zero], fun h ↦ ?_⟩
  have h0 : κ ^ 2 * (p x + σ x) / deriv f R₀ = 0 := by linarith
  rw [div_eq_zero_iff, mul_eq_zero] at h0
  exact (h0.resolve_right hf').resolve_left hκ2

/-- **Stiff matter specialization (`p = σ`, Example 4.2)**: on a constant-scalar-curvature stiff
matter fluid spacetime in `f(R)`-gravity, an `η`-Ricci soliton along `ρ` satisfies
`β₂ = -div_∇(ρ)(x) / 3 - (2 κ² p(x) + f(R₀)) / (2 f'(R₀))` and
`β₁ = -div_∇(ρ)(x) / 3 - 2 κ² p(x) / f'(R₀)`. -/
theorem beta2_and_beta1_of_isStiffMatter
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hstiff : IsStiffMatter p σ) (x : M) :
    β₂ = -divVec g.leviCivitaConnection ρ x / 3 -
        (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) ∧
      β₁ = -divVec g.leviCivitaConnection ρ x / 3 -
        2 * κ ^ 2 * p x / deriv f R₀ := by
  obtain ⟨hβ₂, hβ₁⟩ := beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x
  rw [isStiffMatter_iff] at hstiff
  refine ⟨hβ₂, ?_⟩
  rw [hβ₁, ← hstiff x]
  ring

/-- **Biconditional stiff-matter characterization (`↔`)**: under `f'(R₀) ≠ 0`, `(p, σ)` is a stiff
matter fluid iff `β₁ = -div_∇(ρ)(x) / 3 - 2 κ² p(x) / f'(R₀)` everywhere. -/
theorem isStiffMatter_iff_beta1_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) :
    IsStiffMatter p σ ↔
      ∀ x : M, β₁ = -divVec g.leviCivitaConnection ρ x / 3 - 2 * κ ^ 2 * p x / deriv f R₀ := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  rw [isStiffMatter_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    rw [hβ₁, ← h]
    ring
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    have hdiff : κ ^ 2 * (p x - σ x) / deriv f R₀ = 0 := by
      field_simp [hf'] at h hβ₁ ⊢
      linarith
    rw [div_eq_zero_iff, mul_eq_zero] at hdiff
    linarith [(hdiff.resolve_right hf').resolve_left hκ2]

/-- **Radiation era specialization (`p = σ / 3`, Example 4.3)**: on a constant-scalar-curvature
radiation-era perfect fluid spacetime in `f(R)`-gravity, an `η`-Ricci soliton along `ρ` satisfies
`β₂ = -div_∇(ρ)(x) / 3 - (2 κ² p(x) + f(R₀)) / (2 f'(R₀))` and
`β₁ = -div_∇(ρ)(x) / 3 - 4 κ² p(x) / f'(R₀)`. -/
theorem beta2_and_beta1_of_isRadiationEra
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hrad : IsRadiationEra p σ) (x : M) :
    β₂ = -divVec g.leviCivitaConnection ρ x / 3 -
        (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) ∧
      β₁ = -divVec g.leviCivitaConnection ρ x / 3 -
        4 * κ ^ 2 * p x / deriv f R₀ := by
  obtain ⟨hβ₂, hβ₁⟩ := beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x
  rw [isRadiationEra_iff] at hrad
  have hσ : σ x = 3 * p x := by linarith [hrad x]
  refine ⟨hβ₂, ?_⟩
  rw [hβ₁, hσ]
  ring

/-- **Biconditional radiation-era characterization (`↔`)**: under `f'(R₀) ≠ 0`, `(p, σ)` is in the
radiation era iff `β₁ = -div_∇(ρ)(x) / 3 - 4 κ² p(x) / f'(R₀)` everywhere. -/
theorem isRadiationEra_iff_beta1_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) :
    IsRadiationEra p σ ↔
      ∀ x : M, β₁ = -divVec g.leviCivitaConnection ρ x / 3 - 4 * κ ^ 2 * p x / deriv f R₀ := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  rw [isRadiationEra_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    have hσ : σ x = 3 * p x := by linarith
    rw [hβ₁, hσ]
    ring
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    have hdiff : κ ^ 2 * (3 * p x - σ x) / deriv f R₀ = 0 := by
      field_simp [hf'] at h hβ₁ ⊢
      linarith
    rw [div_eq_zero_iff, mul_eq_zero] at hdiff
    linarith [(hdiff.resolve_right hf').resolve_left hκ2]

/-- **Dust matter specialization (`p = 0`)**: in a dust fluid spacetime obeying `f(R)`-gravity,
`β₂ = -div_∇(ρ)(x) / 3 - f(R₀) / (2 f'(R₀))` and `β₁ = -div_∇(ρ)(x) / 3 - κ² σ(x) / f'(R₀)`. -/
theorem beta2_and_beta1_of_isDustMatter
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂)
    (hdust : IsDustMatter p) (x : M) :
    β₂ = -divVec g.leviCivitaConnection ρ x / 3 - f R₀ / (2 * deriv f R₀) ∧
      β₁ = -divVec g.leviCivitaConnection ρ x / 3 - κ ^ 2 * σ x / deriv f R₀ := by
  obtain ⟨hβ₂, hβ₁⟩ := beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x
  rw [isDustMatter_iff] at hdust
  rw [hdust x] at hβ₂ hβ₁
  exact ⟨by simpa only [mul_zero, zero_add] using hβ₂,
    by simpa only [zero_add] using hβ₁⟩

/-- **Biconditional dust-matter characterization (`↔`)**: under `f'(R₀) ≠ 0`, `p` is dust matter
iff `β₁ = -div_∇(ρ)(x) / 3 - κ² σ(x) / f'(R₀)` everywhere. -/
theorem isDustMatter_iff_beta1_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) β₁ β₂) :
    IsDustMatter p ↔
      ∀ x : M, β₁ = -divVec g.leviCivitaConnection ρ x / 3 - κ ^ 2 * σ x / deriv f R₀ := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
  rw [isDustMatter_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    rw [hβ₁, h, zero_add]
  · have hβ₁ := (beta2_and_beta1_eq_perfectFluid_frGravity hpf hfR hR hf' hsol x).2
    have hdiff : κ ^ 2 * p x / deriv f R₀ = 0 := by
      field_simp [hf'] at h hβ₁ ⊢
      linarith
    rw [div_eq_zero_iff, mul_eq_zero] at hdiff
    exact (hdiff.resolve_right hf').resolve_left hκ2

end PoissonAndEras

/-! ### 5. Curved Four-Dimensional Starobinsky ($f''(\mathcal{R}_0) \neq 0$) Non-Vacuity Witnesses
-/

section NonVacuityWitnesses

/-- **Curved four-dimensional de Sitter Starobinsky joint witness for the gradient-velocity Poisson
equation and the dark matter era**: on `flatDeSitterMetric 3 1` (`R₀ = 12`, `div_∇(∂_t) = 3 ≠ 0`),
taking quadratic Starobinsky gravity `f(R) = R + R²` (`starobinskyFR 1`, with `f'(12) = 25 > 0` and
`f''(12) = 2 ≠ 0`), non-constant potential `ψ(t, y) = -t` (`deSitterNegTimePotential`), `ρ = ∂_t =
grad_g ψ`, `κ = 1`, `p = -3`, `σ = 3 > 0`, `β₁ = -1 ≠ 0`, and `β₂ = -4 < 0` simultaneously
inhabits Theorem 4.2 and Example 4.1 with non-zero d'Alembertian `□_g ψ = 3`. -/
theorem etaRicciSoliton_poisson_starobinsky_witness_flatDeSitter :
    let g := flatDeSitterMetric 3 1
    let ρ := deSitterTimeVelocity
    let ψ := deSitterNegTimePotential
    let f := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ q, 0 < σ q) ∧
    IsDarkMatterEra p σ ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ q, g.scalarCurvature g.leviCivitaConnection q = 12) ∧
    deriv f 12 ≠ 0 ∧
    deriv (deriv f) 12 ≠ 0 ∧
    g.IsEtaRicciSoliton ρ (perfectFluidForm g ρ) (-1) (-4) ∧
    IsProperEtaRicciSoliton (-1) ∧
    ¬ IsTrivialGradientEinsteinSoliton ψ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞ ψ ∧
    ρ = lorentzGrad g ψ ∧
    (∀ q, g.dalembertian ψ q = 3) := by
  dsimp only
  obtain ⟨hpf, hfR⟩ := obeysFRGravity_flatDeSitterMetric_three_one_starobinsky 1
  have hsol : (flatDeSitterMetric 3 1).IsEtaRicciSoliton deSitterTimeVelocity
      (perfectFluidForm (flatDeSitterMetric 3 1) deSitterTimeVelocity) (-1) (-4) := by
    rw [← deSitterTimeForm_def]
    exact (isEtaRicciSoliton_flatDeSitterMetric_three_one_iff (-1) (-4)).2 ⟨rfl, rfl⟩
  have hf' : deriv (starobinskyFR 1) 12 ≠ 0 := by
    rw [deriv_starobinskyFR]
    norm_num
  have hf'' : deriv (deriv (starobinskyFR 1)) 12 ≠ 0 := by
    rw [deriv_deriv_starobinskyFR]
    norm_num
  refine ⟨hpf, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hfR,
    scalarCurvature_flatDeSitterMetric_three_one, hf', hf'', hsol,
    by norm_num [isProperEtaRicciSoliton_iff],
    not_isTrivialGradientEinsteinSoliton_deSitterNegTimePotential,
    contMDiff_deSitterNegTimePotential,
    lorentzGrad_deSitterNegTimePotential.symm, fun q ↦ ?_⟩
  rw [dalembertian_eq_of_etaRicciSoliton_lorentzGrad hpf hfR
    scalarCurvature_flatDeSitterMetric_three_one hf' hsol
    lorentzGrad_deSitterNegTimePotential.symm q, deriv_starobinskyFR]
  norm_num

private lemma einsteinStatic_starobinsky_era_core
    (α c p₀ σ₀ : ℝ) (f : ℝ → ℝ)
    (hf : f = fun R ↦ starobinskyFR α R + c)
    (hp : 6 * α - 1 - c / 2 = p₀)
    (hσ : 3 + 18 * α + c / 2 = σ₀)
    (hd1_ne : 1 + 12 * α ≠ 0) (hd2_ne : 2 * α ≠ 0) :
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity
      (fun _ ↦ p₀) (fun _ ↦ σ₀) ∧
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity
        (fun _ ↦ p₀) (fun _ ↦ σ₀)) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv f 6 ≠ 0 ∧
    deriv (deriv f) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) := by
  obtain ⟨hsol, hprop, _, _⟩ := isEtaRicciSoliton_einsteinStaticMetric4
  obtain ⟨hfR, hd1, hd2⟩ := obeysFRGravity_einsteinStaticMetric4_starobinsky_shift α c
  have hp_fn : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      6 * α - 1 - c / 2) = fun _ ↦ p₀ := funext fun _ ↦ hp
  have hσ_fn : (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      3 + 18 * α + c / 2) = fun _ ↦ σ₀ := funext fun _ ↦ hσ
  rw [← hf, hp_fn, hσ_fn] at hfR
  rw [← hf] at hd1 hd2
  exact ⟨isPerfectFluidSpacetime_einsteinStaticMetric4 p₀ σ₀, hfR,
    scalarCurvature_einsteinStaticMetric4,
    hd1 ▸ hd1_ne, hd2 ▸ hd2_ne, hsol, hprop⟩

/-- **Curved four-dimensional stiff-matter Starobinsky witness on $\mathbb{R} \times_1 S^3$
(Example 4.2)**: on `einsteinStaticMetric4` (`R₀ = 6`), taking quadratic Starobinsky-$\Lambda$
gravity `f(R) = R + R² - 16` (`f'(6) = 13 > 0`, `f''(6) = 2 ≠ 0`), `κ = 1`, positive stiff matter
`p = σ = 13 > 0`, and proper soliton constants `β₁ = -2`, `β₂ = -2` inhabits all hypotheses of
Example 4.2. -/
theorem etaRicciSoliton_stiffMatter_starobinsky_witness_einsteinStatic :
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity
      (fun _ ↦ 13) (fun _ ↦ 13) ∧
    IsStiffMatter
      (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (13 : ℝ))
      (fun _ ↦ 13) ∧
    ObeysFRGravity einsteinStaticMetric4 (fun R ↦ starobinskyFR 1 R - 16) 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity
        (fun _ ↦ 13) (fun _ ↦ 13)) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv (fun R ↦ starobinskyFR 1 R - 16) 6 ≠ 0 ∧
    deriv (deriv (fun R ↦ starobinskyFR 1 R - 16)) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) := by
  obtain ⟨hpf, hfR, hR, hd1, hd2, hsol, hprop⟩ :=
    einsteinStatic_starobinsky_era_core 1 (-16) 13 13 (fun R ↦ starobinskyFR 1 R - 16)
      (funext fun R ↦ sub_eq_add_neg _ _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpf, fun _ ↦ rfl, hfR, hR, hd1, hd2, hsol, hprop⟩

/-- **Curved four-dimensional radiation-era Starobinsky witness on $\mathbb{R} \times_1 S^3$
(Example 4.3)**: on `einsteinStaticMetric4` (`R₀ = 6`), taking `f(R) = R + R² - 3` (`f'(6) = 13`,
`f''(6) = 2 ≠ 0`), `κ = 1`, positive radiation fluid `p = 13 / 2 > 0`, `σ = 39 / 2 > 0`
(`p = σ / 3`), and proper soliton constants `β₁ = -2`, `β₂ = -2` inhabits Example 4.3. -/
theorem etaRicciSoliton_radiationEra_starobinsky_witness_einsteinStatic :
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity
      (fun _ ↦ 13 / 2) (fun _ ↦ 39 / 2) ∧
    IsRadiationEra
      (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (13 / 2 : ℝ))
      (fun _ ↦ 39 / 2) ∧
    ObeysFRGravity einsteinStaticMetric4 (fun R ↦ starobinskyFR 1 R - 3) 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity
        (fun _ ↦ 13 / 2) (fun _ ↦ 39 / 2)) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv (fun R ↦ starobinskyFR 1 R - 3) 6 ≠ 0 ∧
    deriv (deriv (fun R ↦ starobinskyFR 1 R - 3)) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) := by
  obtain ⟨hpf, hfR, hR, hd1, hd2, hsol, hprop⟩ :=
    einsteinStatic_starobinsky_era_core 1 (-3) (13 / 2) (39 / 2)
      (fun R ↦ starobinskyFR 1 R - 3) (funext fun R ↦ sub_eq_add_neg _ _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpf, fun _ ↦ by norm_num, hfR, hR, hd1, hd2, hsol, hprop⟩

/-- **Curved four-dimensional pure Starobinsky dust-matter witness on $\mathbb{R} \times_1 S^3$**:
on `einsteinStaticMetric4` (`R₀ = 6`), pure Starobinsky gravity `f(R) = R + R² / 6`
(`starobinskyFR (1 / 6)`, `f'(6) = 3 > 0`, `f''(6) = 1 / 3 ≠ 0`, zero cosmological constant) admits
dust matter `p = 0`, `σ = 6 > 0` with proper `η`-Ricci soliton constants `β₁ = -2`, `β₂ = -2`. -/
theorem etaRicciSoliton_dustMatter_starobinsky_witness_einsteinStatic :
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity
      (fun _ ↦ 0) (fun _ ↦ 6) ∧
    IsDustMatter
      (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ)) ∧
    ObeysFRGravity einsteinStaticMetric4 (starobinskyFR (1 / 6)) 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity
        (fun _ ↦ 0) (fun _ ↦ 6)) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv (starobinskyFR (1 / 6)) 6 ≠ 0 ∧
    deriv (deriv (starobinskyFR (1 / 6))) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsEtaRicciSoliton einsteinStaticVelocity
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) := by
  obtain ⟨hpf, hfR, hR, hd1, hd2, hsol, hprop⟩ :=
    einsteinStatic_starobinsky_era_core (1 / 6) 0 0 6 (starobinskyFR (1 / 6))
      (funext fun R ↦ (add_zero _).symm) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpf, fun _ ↦ rfl, hfR, hR, hd1, hd2, hsol, hprop⟩

end NonVacuityWitnesses

end Papers.arxiv_2202_03254
