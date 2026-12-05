module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Young Jin Suh, and Uday Chand De,
"Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons", arXiv:2202.03254 (v1), https://arxiv.org/abs/2202.03254 (DOI:
10.1142/S0219887823501748). Original paper copyright (c) 2022 the author(s), licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import Papers.arxiv_2202_03254.EtaRicciSoliton

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gradient $\eta$-Ricci Solitons in $f(\mathcal{R})$-Gravity (Section 5)

Formalization of Section 5 of Krishnendu De, Young Jin Suh, and Uday Chand De,
*Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons* (`arXiv:2202.03254v1`), covering:

1. Covariant derivative of the Ricci operator $Q$ and the twice-contracted second Bianchi
   identities $3\,d\alpha_2(\rho) + \alpha_1\,\mathrm{div}\,\rho = 0$ and
   $d\alpha_2(v) + \alpha_1\,g(v, \nabla_\rho \rho) = 0$ (when $d\alpha_2(\rho) = 0$) on
   four-dimensional perfect fluid spacetimes with constant scalar curvature obeying
   $f(\mathcal{R})$-gravity.
2. **Section 5 (Gradient $\eta$-Ricci solitons)**: operator and curvature equations, vanishing
   velocity divergence for proper ($\beta_1 \neq 0$) solitons with $\rho(\psi) = 0$, contracted
   identities, biconditional product characterization for Eq. (5.11), global vanishing of
   $d\alpha_2$ from contracted Bianchi and gradient soliton curvature rigidity, and the full proof
   of **Theorem 5.1** (`gradientEtaRicciSoliton_const_state_or_hasVanishingVorticity`) on connected
   four-dimensional perfect fluid spacetimes, together with the Einstein-Static counterexample to
   the missing minus sign in Eq. (5.11) and non-constant-potential Starobinsky witnesses.

## Main declarations

- **Ricci operator derivative & contracted Bianchi relations**:
  `Papers.arxiv_2202_03254.hom_ricciOpCLM_perfectFluid_frGravity`,
  `Papers.arxiv_2202_03254.three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero`,
  `Papers.arxiv_2202_03254.mvfderiv_frAlpha2_add_frAlpha1_mul_acceleration_eq_zero`,
  `Papers.arxiv_2202_03254.frAlpha1_mul_divVec_eq_zero_iff`.
- **Section 5 (Gradient $\eta$-Ricci solitons & Theorem 5.1)**:
  `Papers.arxiv_2202_03254.leviCivitaConnection_lorentzGrad_perfectFluid_etaRicci`,
  `Papers.arxiv_2202_03254.curvatureTensor_lorentzGrad_perfectFluid_etaRicci`,
  `Papers.arxiv_2202_03254.ricciTensor_lorentzGrad_of_perfectFluid_isGradientEtaRicciSoliton`,
  `Papers.arxiv_2202_03254.divVec_eq_zero_of_isProper_gradientEtaRicciSoliton`,
  `Papers.arxiv_2202_03254.gradientEtaRicciSoliton_contracted_eq`,
  `Papers.arxiv_2202_03254.gradientEtaRicciSoliton_prod_eq_zero`,
  `Papers.arxiv_2202_03254.gradientEtaRicciSoliton_prod_eq_zero_iff`,
  `gradientEtaRicciSoliton_beta1_eq_zero_and_darkMatter_of_divVec_ne_zero`,
  `Papers.arxiv_2202_03254.mvfderiv_frAlpha2_eq_zero_of_isGradientEtaRicciSoliton`,
  `Papers.arxiv_2202_03254.exists_p_add_sigma_eq_const_of_isGradientEtaRicciSoliton`,
  `Papers.arxiv_2202_03254.gradientEtaRicciSoliton_const_state_or_hasVanishingVorticity`.
- **Counterexample to Eq. (5.11) & Starobinsky Section 5 witnesses**:
  `Papers.arxiv_2202_03254.einsteinStaticMetric4_starobinsky_not_printed_eq5_11`,
  `Papers.arxiv_2202_03254.einsteinStatic_starobinsky_nonconst_proper_gradientEtaRicci_witness`,
  `Papers.arxiv_2202_03254.minkowski_starobinsky_invariant_nonconst_proper_etaRicci_witness`.

## Source correspondence

- `arXiv:2202.03254v1` (`gradient_soliton_in_F_R_-gravity.tex`),
  Section 5, Eqs. (5.2), (5.4), (5.5), (5.9)–(5.11) (, , ,
  –) and Theorem 5.1 (, lines 412–415):
  `leviCivitaConnection_lorentzGrad_perfectFluid_etaRicci`,
  `curvatureTensor_lorentzGrad_perfectFluid_etaRicci`,
  `hom_ricciOpCLM_perfectFluid_frGravity`, `gradientEtaRicciSoliton_contracted_eq`,
  `gradientEtaRicciSoliton_prod_eq_zero`, `gradientEtaRicciSoliton_prod_eq_zero_iff`,
  `mvfderiv_frAlpha2_eq_zero_of_isGradientEtaRicciSoliton`,
  `exists_p_add_sigma_eq_const_of_isGradientEtaRicciSoliton`,
  `gradientEtaRicciSoliton_const_state_or_hasVanishingVorticity`.

## Formalization notes

- **Section 5, Eq. (5.11) and Theorem 5.1**: $\alpha_1 + \beta_1 = 0$ yields
  $\kappa^2(p + \sigma)/f_{\mathcal{R}}(\mathcal{R}) = -\beta_1$ rather than $+\beta_1$
  (`einsteinStaticMetric4_starobinsky_not_printed_eq5_11`). Combining the spatial twice-contracted
  second Bianchi identity $d\alpha_2(v) + \alpha_1\,g(v, \nabla_\rho \rho) = 0$ with the gradient
  $\eta$-Ricci curvature contraction forces $d\alpha_2 = 0$ everywhere, proving Theorem 5.1 in full
  on any connected four-dimensional perfect fluid spacetime
  (`gradientEtaRicciSoliton_const_state_or_hasVanishingVorticity`).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Covariant Derivative of $Q$ and Contracted Bianchi Relations -/

section BianchiPerfectFluid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ : ℝ}

/-- **Covariant derivative of the Ricci operator `Q` (Eq. (5.5))**: on a constant-scalar-curvature
perfect fluid spacetime in `f(R)`-gravity,
`(∇_u Q)(v) = dα₂(u) v + (dα₁(u) B(v)) ρ + α₁ (g(v, ∇_u ρ) ρ + B(v) ∇_u ρ)`. -/
theorem hom_ricciOpCLM_perfectFluid_frGravity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v =
      mvfderiv I (frAlpha2 f κ R₀ p) x u • v +
        (mvfderiv I (frAlpha1 f κ R₀ p σ) x u * perfectFluidForm g ρ x v) • ρ x +
        frAlpha1 f κ R₀ p σ x • (g x v (g.leviCivitaConnection ρ x u) • ρ x +
          perfectFluidForm g ρ x v • g.leviCivitaConnection ρ x u) := by
  have hQ : ∀ (y : M) (w : TangentSpace I y),
      g.ricciOpCLM y w =
        (frAlpha1 f κ R₀ p σ y * g y w (ρ y)) • ρ y + frAlpha2 f κ R₀ p y • w :=
    fun y w ↦ ricciOpCLM_perfectFluid_frGravity hfR hR hf' y w
  exact g.hom_eq_of_rankOne_add_smul (hpf.contMDiff_frAlpha1 f κ R₀)
    (hpf.contMDiff_frAlpha2 f κ R₀) hpf.contMDiff_velocity hQ x u v

/-- **Contracted Bianchi relation along the fluid velocity**: on a four-dimensional perfect fluid
spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity (`f'(R₀) ≠ 0`), the
twice-contracted second Bianchi identity `2 div_g Ric = dR = 0` yields
`3 dα₂_x(ρ_x) + α₁(x) div_∇(ρ)(x) = 0`. -/
theorem three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) :
    3 * mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) +
      frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x = 0 := by
  have : Nonempty M := ⟨x⟩
  have hQ : ∀ (y : M) (u : TangentSpace I y),
      g.ricciOpCLM y u =
        (frAlpha1 f κ R₀ p σ y * g y u (ρ y)) • ρ y + frAlpha2 f κ R₀ p y • u :=
    fun y u ↦ ricciOpCLM_perfectFluid_frGravity hfR hR hf' y u
  have htr0 := g.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature hR x (ρ x)
  have htr := g.trace_hom_sub_swap_of_rankOne_add_smul
    (hpf.contMDiff_frAlpha1 f κ R₀) (hpf.contMDiff_frAlpha2 f κ R₀)
    hpf.contMDiff_velocity hQ x (ρ x)
  rw [htr0, hpf.finrank_eq_four, hpf.unit_timelike x,
    hpf.apply_velocity_leviCivitaConnection x (ρ x)] at htr
  push_cast at htr
  linarith

/-- **Full directional contracted Bianchi relation when `dα₂_x(ρ_x) = 0`**: on a four-dimensional
perfect fluid spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity (`f'(R₀) ≠ 0`),
if `dα₂_x(ρ_x) = 0`, then `dα₂_x(v) + α₁(x) g_x(v, (∇_{ρ_x} ρ)) = 0` for every tangent vector
`v ∈ T_x M`. -/
theorem mvfderiv_frAlpha2_add_frAlpha1_mul_acceleration_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) {x : M}
    (hα₂ : mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) = 0)
    (v : TangentSpace I x) :
    mvfderiv I (frAlpha2 f κ R₀ p) x v +
      frAlpha1 f κ R₀ p σ x * g x v (g.leviCivitaConnection ρ x (ρ x)) = 0 := by
  have : Nonempty M := ⟨x⟩
  have hQ : ∀ (y : M) (u : TangentSpace I y),
      g.ricciOpCLM y u =
        (frAlpha1 f κ R₀ p σ y * g y u (ρ y)) • ρ y + frAlpha2 f κ R₀ p y • u :=
    fun y u ↦ ricciOpCLM_perfectFluid_frGravity hfR hR hf' y u
  have htr0 := g.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature hR x v
  have htr := g.trace_hom_sub_swap_of_rankOne_add_smul
    (hpf.contMDiff_frAlpha1 f κ R₀) (hpf.contMDiff_frAlpha2 f κ R₀)
    hpf.contMDiff_velocity hQ x v
  have hdα₁_v := mvfderiv_frAlpha1_eq_four_mul_mvfderiv_frAlpha2 hpf hfR hR hf' x v
  have hdα₁_ρ := mvfderiv_frAlpha1_eq_four_mul_mvfderiv_frAlpha2 hpf hfR hR hf' x (ρ x)
  have hdiv_prod : frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x = 0 := by
    have hb := three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero hpf hfR hR hf' x
    linarith
  have hmul : frAlpha1 f κ R₀ p σ x * (g x v (ρ x) * divVec g.leviCivitaConnection ρ x) = 0 := by
    calc frAlpha1 f κ R₀ p σ x * (g x v (ρ x) * divVec g.leviCivitaConnection ρ x)
        = g x v (ρ x) * (frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x) := by ring
      _ = 0 := by rw [hdiv_prod, mul_zero]
  rw [htr0, hpf.finrank_eq_four, hpf.unit_timelike x,
    hpf.apply_velocity_leviCivitaConnection x v, hdα₁_v, hdα₁_ρ, hα₂] at htr
  push_cast at htr
  linarith

omit [T2Space M] in
/-- **Biconditional product characterization (`↔`)**: when `κ ≠ 0` and `f'(R₀) ≠ 0`,
`α₁(x) div_∇(ρ)(x) = 0` iff `p(x) + σ(x) = 0 ∨ div_∇(ρ)(x) = 0`. -/
theorem frAlpha1_mul_divVec_eq_zero_iff
    (hκ : κ ≠ 0) (hf' : deriv f R₀ ≠ 0) (x : M) :
    frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x = 0 ↔
      p x + σ x = 0 ∨ divVec g.leviCivitaConnection ρ x = 0 := by
  rw [mul_eq_zero, frAlpha1_eq_zero_iff_p_add_sigma_eq_zero hκ hf' p σ x]

lemma ricciTensor_velocity_lorentzGrad_perfectFluid
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (hunit : ∀ y : M, g y (ρ y) (ρ y) = -1)
    (ψ : M → ℝ) (x : M) :
    g.leviCivitaConnection.ricciTensor x (ρ x) (lorentzGrad g ψ x) =
      (frAlpha2 f κ R₀ p x - frAlpha1 f κ R₀ p σ x) * mvfderiv I ψ x (ρ x) := by
  rw [ricciTensor_perfectFluid_frGravity hfR hR hf' x (ρ x) (lorentzGrad g ψ x),
    perfectFluidForm_self_of_unit (hunit x), perfectFluidForm_apply,
    g.apply_comm x (lorentzGrad g ψ x) (ρ x), apply_apply_lorentzGrad]
  ring

omit [T2Space M] in
lemma hessian_velocity_eq_neg_apply_acceleration
    {ψ : M → ℝ} (hψ_smooth : ContMDiff I 𝓘(ℝ) ∞ ψ) (hρ : CMDiff ∞ (T% ρ))
    (hψ_inv : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) (x : M) :
    g.hessian ψ x (ρ x) (ρ x) =
      -g x (lorentzGrad g ψ x) (g.leviCivitaConnection ρ x (ρ x)) := by
  have hgrad : MDiffAt (T% (lorentzGrad g ψ)) x :=
    (contMDiff_lorentzGrad g hψ_smooth x).mdifferentiableAt (by simp)
  have hρd : MDiffAt (T% ρ) x := (hρ x).mdifferentiableAt (by simp)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hgrad hρd (ρ x)
  have hfun : (fun y ↦ g y (lorentzGrad g ψ y) (ρ y)) = fun _ : M ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [apply_lorentzGrad_apply, hψ_inv y]
  rw [hfun, mvfderiv_const, zero_apply, ← g.hessian_apply] at hm
  linarith

omit [T2Space M] in
lemma hessian_eq_zero_of_lorentzGrad_eq_zero_on_open
    {ψ : M → ℝ} (hψ_smooth : ContMDiff I 𝓘(ℝ) ∞ ψ) {U : Set M} (hU : IsOpen U)
    (hzero : ∀ y ∈ U, lorentzGrad g ψ y = 0) {x : M} (hx : x ∈ U) :
    g.hessian ψ x = 0 := by
  have hev : lorentzGrad g ψ =ᶠ[𝓝 x] (0 : Π y : M, TangentSpace I y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hzero
  have hmd1 : MDiffAt (T% (lorentzGrad g ψ)) x :=
    (contMDiff_lorentzGrad g hψ_smooth x).mdifferentiableAt (by simp)
  have hmd0 : MDiffAt (T% (0 : Π y : M, TangentSpace I y)) x :=
    (contMDiff_zeroSection (n := ∞) ℝ (TangentSpace I)).mdifferentiable (by simp) x
  ext u v
  rw [LinearMap.zero_apply, LinearMap.zero_apply, g.hessian_apply]
  have hcov : g.leviCivitaConnection (lorentzGrad g ψ) x u = 0 := by
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hmd1 hmd0 Filter.univ_mem hev, g.leviCivitaConnection.zero, Pi.zero_apply, zero_apply]
  rw [hcov, map_zero, zero_apply]

end BianchiPerfectFluid

/-! ### 2. Section 5: Gradient $\eta$-Ricci Solitons and Proof of Theorem 5.1 -/

section GradientEtaRicciSection5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ ψ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ β₁ β₂ : ℝ}

/-- **Operator form of the gradient `η`-Ricci soliton equation (Eq. (5.2))**:
`∇_u(grad_g ψ)(x) = -Q_x(u) - β₂ • u - (β₁ * B_x(u)) • ρ_x`. -/
theorem leviCivitaConnection_lorentzGrad_perfectFluid_etaRicci
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u =
      -g.ricciOpCLM x u - β₂ • u - (β₁ * perfectFluidForm g ρ x u) • ρ x :=
  g.leviCivitaConnection_lorentzGrad_of_isGradientEtaRicciSoliton hsol
    (perfectFluidForm_apply g ρ) x u

/-- **Curvature tensor identity for gradient `η`-Ricci solitons (Eq. (5.4))**. -/
theorem curvatureTensor_lorentzGrad_perfectFluid_etaRicci
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u) +
        β₁ • (g x u (g.leviCivitaConnection ρ x v) • ρ x +
          perfectFluidForm g ρ x u • g.leviCivitaConnection ρ x v -
          g x v (g.leviCivitaConnection ρ x u) • ρ x -
          perfectFluidForm g ρ x v • g.leviCivitaConnection ρ x u) :=
  g.curvatureTensor_lorentzGrad_of_isGradientEtaRicciSoliton hsol
    (perfectFluidForm_apply g ρ) hpf.contMDiff_velocity x u v

/-- **Direct contracted gradient `η`-Ricci soliton identity along `ρ`**: on a
constant-scalar-curvature perfect fluid spacetime in `f(R)`-gravity admitting a gradient
`η`-Ricci soliton with `η = B`, `(α₂(x) - α₁(x)) dψ_x(ρ_x) = β₁ div_∇(ρ)(x)`. -/
theorem ricciTensor_lorentzGrad_of_perfectFluid_isGradientEtaRicciSoliton
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    (frAlpha2 f κ R₀ p x - frAlpha1 f κ R₀ p σ x) * mvfderiv I ψ x (ρ x) =
      β₁ * divVec g.leviCivitaConnection ρ x := by
  have h1 := ricciTensor_velocity_lorentzGrad_perfectFluid hfR hR hf' hpf.unit_timelike ψ x
  have h2 := g.ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton_const_scalarCurvature
    hsol (perfectFluidForm_apply g ρ) hpf.contMDiff_velocity hR x (ρ x)
  rw [hpf.apply_velocity_leviCivitaConnection x (ρ x), hpf.unit_timelike x] at h2
  linarith

/-- **Divergence-free velocity for proper gradient `η`-Ricci solitons with `ρ(ψ) = 0`**: if a
gradient `η`-Ricci soliton is proper (`β₁ ≠ 0`) and `dψ_x(ρ_x) = 0`, then `div_∇(ρ)(x) = 0`
(even without assuming `dα₂_x(ρ_x) = 0`). -/
theorem divVec_eq_zero_of_isProper_gradientEtaRicciSoliton
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (hprop : IsProperEtaRicciSoliton β₁)
    {x : M} (hψ : mvfderiv I ψ x (ρ x) = 0) :
    divVec g.leviCivitaConnection ρ x = 0 := by
  have h := ricciTensor_lorentzGrad_of_perfectFluid_isGradientEtaRicciSoliton hpf hfR hR hf' hsol x
  rw [hψ, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hprop

/-- **Contracted gradient `η`-Ricci soliton identity (Eq. (5.9))**:
`(α₂(x) - α₁(x)) dψ_x(ρ_x) = 3 dα₂_x(ρ_x) + α₁(x) div_∇(ρ)(x) + β₁ div_∇(ρ)(x)`. -/
theorem gradientEtaRicciSoliton_contracted_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂) (x : M) :
    (frAlpha2 f κ R₀ p x - frAlpha1 f κ R₀ p σ x) * mvfderiv I ψ x (ρ x) =
      3 * mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) +
        frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x +
        β₁ * divVec g.leviCivitaConnection ρ x := by
  have h1 := ricciTensor_lorentzGrad_of_perfectFluid_isGradientEtaRicciSoliton
    hpf hfR hR hf' hsol x
  have hb := three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero hpf hfR hR hf' x
  linarith

/-- **Invariant-potential product identity (Eq. (5.10))**: when `dα₂_x(ρ_x) = 0` and
`dψ_x(ρ_x) = 0`, `(α₁(x) + β₁) div_∇(ρ)(x) = 0`. -/
theorem gradientEtaRicciSoliton_prod_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    {x : M} (hα₂ : mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) = 0)
    (hψ : mvfderiv I ψ x (ρ x) = 0) :
    (frAlpha1 f κ R₀ p σ x + β₁) * divVec g.leviCivitaConnection ρ x = 0 := by
  have h := gradientEtaRicciSoliton_contracted_eq hpf hfR hR hf' hsol x
  rw [hα₂, hψ] at h
  linarith

omit [T2Space M] in
/-- **Biconditional equivalence for Eq. (5.10) and repaired Eq. (5.11) (`↔`)**: when `κ ≠ 0` and
`f'(R₀) ≠ 0`, `(α₁(x) + β₁) div_∇(ρ)(x) = 0` iff
`p(x) + σ(x) = -β₁ f'(R₀) / κ² ∨ div_∇(ρ)(x) = 0`. -/
theorem gradientEtaRicciSoliton_prod_eq_zero_iff
    (hκ : κ ≠ 0) (hf' : deriv f R₀ ≠ 0) (x : M) :
    (frAlpha1 f κ R₀ p σ x + β₁) * divVec g.leviCivitaConnection ρ x = 0 ↔
      p x + σ x = -β₁ * deriv f R₀ / κ ^ 2 ∨ divVec g.leviCivitaConnection ρ x = 0 := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  rw [mul_eq_zero]
  refine or_congr ?_ Iff.rfl
  rw [frAlpha1_apply, eq_div_iff hκ2]
  field_simp [hf']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Case I deduction under non-zero expansion**: on a nonempty spacetime under `dα₂(ρ) = 0`,
`dψ(ρ) = 0`, and nowhere-vanishing expansion `div_∇(ρ) ≠ 0`, the contracted Bianchi identity and
the gradient `η`-Ricci soliton identity jointly force `β₁ = 0` and `IsDarkMatterEra p σ`. -/
theorem gradientEtaRicciSoliton_beta1_eq_zero_and_darkMatter_of_divVec_ne_zero [Nonempty M]
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0)
    (hdiv : ∀ y : M, divVec g.leviCivitaConnection ρ y ≠ 0) :
    β₁ = 0 ∧ IsDarkMatterEra p σ := by
  obtain ⟨x0⟩ := ‹Nonempty M›
  have hβ₁ : β₁ = 0 := by
    by_contra hne
    exact hdiv x0 (divVec_eq_zero_of_isProper_gradientEtaRicciSoliton hpf hfR hR hf' hsol hne
      (hψ x0))
  refine ⟨hβ₁, fun x ↦ ?_⟩
  have hprod := (gradientEtaRicciSoliton_prod_eq_zero_iff hfR.kappa_ne_zero hf' x).mp
    (gradientEtaRicciSoliton_prod_eq_zero hpf hfR hR hf' hsol (hα₂ x) (hψ x))
  have h := hprod.resolve_right (hdiv x)
  simpa only [hβ₁, neg_zero, zero_mul, zero_div] using h

private lemma frAlpha2_mul_mvfderiv_psi_eq_neg_beta1_mul_acceleration
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    {x : M} (hψ : mvfderiv I ψ x (ρ x) = 0) (v : TangentSpace I x) :
    frAlpha2 f κ R₀ p x * mvfderiv I ψ x v =
      -β₁ * g x v (g.leviCivitaConnection ρ x (ρ x)) := by
  have hric1 := ricciTensor_perfectFluid_frGravity hfR hR hf' x v (lorentzGrad g ψ x)
  rw [perfectFluidForm_apply g ρ x (lorentzGrad g ψ x), apply_lorentzGrad_apply, hψ,
    mul_zero, zero_add, g.apply_comm x v (lorentzGrad g ψ x), apply_lorentzGrad_apply] at hric1
  have hric2 := g.ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton_const_scalarCurvature
    hsol (perfectFluidForm_apply g ρ) hpf.contMDiff_velocity hR x v
  rw [hpf.apply_velocity_leviCivitaConnection x v, mul_zero, zero_sub] at hric2
  have hβ₁_div : β₁ * divVec g.leviCivitaConnection ρ x = 0 := by
    have h := ricciTensor_lorentzGrad_of_perfectFluid_isGradientEtaRicciSoliton
      hpf hfR hR hf' hsol x
    rw [hψ, mul_zero] at h
    exact h.symm
  have hterm : β₁ * (g x v (ρ x) * divVec g.leviCivitaConnection ρ x) = 0 := by
    calc β₁ * (g x v (ρ x) * divVec g.leviCivitaConnection ρ x)
        = g x v (ρ x) * (β₁ * divVec g.leviCivitaConnection ρ x) := by ring
      _ = 0 := by rw [hβ₁_div, mul_zero]
  linarith

private lemma polynomial_cubic_finite_fiber (c₂ c₁ y₀ : ℝ) :
    Set.Finite {t : ℝ | -(2 / 3 : ℝ) * t ^ 3 + c₂ * t ^ 2 + c₁ * t = y₀} := by
  let P : Polynomial ℝ :=
    Polynomial.C (-(2 / 3 : ℝ)) * Polynomial.X ^ 3 +
      Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X - Polynomial.C y₀
  have hP_ne : P ≠ 0 := by
    intro hzero
    have hc3 : P.coeff 3 = 0 := by rw [hzero, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3
    norm_num at hc3
  refine P.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
  have ht' : -(2 / 3 : ℝ) * t ^ 3 + c₂ * t ^ 2 + c₁ * t = y₀ := ht
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  linarith [ht']

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma isLocallyConstant_of_cubic_comp_mfderiv_eq_zero
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) (c₂ c₁ : ℝ)
    (hderiv : ∀ (x : M) (v : TangentSpace I x),
      (-(2 : ℝ) * (α x) ^ 2 + 2 * c₂ * α x + c₁) * mvfderiv I α x v = 0) :
    IsLocallyConstant α := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Q : ℝ → ℝ := fun t ↦ -(2 / 3 : ℝ) * t ^ 3 + c₂ * t ^ 2 + c₁ * t
  have hQ_hasDeriv : ∀ t : ℝ, HasDerivAt Q (-(2 : ℝ) * t ^ 2 + 2 * c₂ * t + c₁) t := fun t ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ -(2 / 3 : ℝ) * s ^ 3) (-(2 : ℝ) * t ^ 2) t := by
      convert ((hasDerivAt_id' t).pow 3).const_mul (-(2 / 3 : ℝ)) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (2 * c₂ * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul c₂ using 1
      ring
    have h1 : HasDerivAt (fun s : ℝ ↦ c₁ * s) c₁ t := by
      simpa using (hasDerivAt_id' t).const_mul c₁
    exact (h3.add h2).add h1
  have hQ_smooth : ContDiff ℝ ∞ Q :=
    (((contDiff_const.mul (contDiff_id.pow 3)).add
      (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id))
  have hQα_mdiff : MDifferentiable I 𝓘(ℝ) (Q ∘ α) :=
    (hQ_smooth.contMDiff.comp hα).mdifferentiable (by simp)
  have hQα_zero : ∀ x : M, mfderiv I 𝓘(ℝ) (Q ∘ α) x = 0 := fun x ↦ by
    ext v
    have hchain := mfderiv_comp x (hQ_smooth.contMDiff.mdifferentiableAt (by simp))
      ((hα x).mdifferentiableAt (by simp))
    rw [zero_apply, hchain, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      (hQ_hasDeriv (α x)).hasFDerivAt.fderiv]
    refine (NormedSpace.fromTangentSpace (Q (α x))).symm.map_eq_zero_iff.mpr ?_
    change ContinuousLinearMap.toSpanSingleton ℝ (-(2 : ℝ) * α x ^ 2 + 2 * c₂ * α x + c₁)
      (mvfderiv I α x v) = 0
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    exact hderiv x v
  have hQα_loc : IsLocallyConstant (Q ∘ α) :=
    hQα_mdiff.isLocallyConstant_of_mfderiv_eq_zero hQα_zero
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hevQ : ∀ᶠ y in 𝓝 x, Q (α y) = Q (α x) := (IsLocallyConstant.iff_eventually_eq _).mp hQα_loc x
  let S : Set ℝ := {t : ℝ | Q t = Q (α x)} \ {α x}
  have hS_fin : S.Finite := (polynomial_cubic_finite_fiber c₂ c₁ (Q (α x))).sdiff
  have hx_mem : α x ∈ Sᶜ := fun hmem ↦ hmem.2 rfl
  have hnear : ∀ᶠ y in 𝓝 x, α y ∈ Sᶜ :=
    hα.continuous.continuousAt.preimage_mem_nhds (hS_fin.isClosed.isOpen_compl.mem_nhds hx_mem)
  filter_upwards [hevQ, hnear] with y hyQ hyS
  by_contra hne
  exact hyS ⟨hyQ, hne⟩

/-- **Global vanishing of `dα₂` for invariant gradient `η`-Ricci solitons**: on any four-dimensional
perfect fluid spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity (`f'(R₀) ≠ 0`)
and admitting a gradient `η`-Ricci soliton `(ψ, B, β₁, β₂)` with `dα₂(ρ) = 0` and `dψ(ρ) = 0`
everywhere, the differential `mvfderiv I (frAlpha2 f κ R₀ p) x` vanishes at every point `x : M`
and `frAlpha2 f κ R₀ p` is locally constant. -/
theorem mvfderiv_frAlpha2_eq_zero_of_isGradientEtaRicciSoliton
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) :
    IsLocallyConstant (frAlpha2 f κ R₀ p) ∧
      ∀ x : M, mvfderiv I (frAlpha2 f κ R₀ p) x = 0 := by
  let α₁ := frAlpha1 f κ R₀ p σ
  let α₂ := frAlpha2 f κ R₀ p
  let W := lorentzGrad g ψ
  have hα₂_smooth : ContMDiff I 𝓘(ℝ) ∞ α₂ := hpf.contMDiff_frAlpha2 f κ R₀
  have hloc : IsLocallyConstant α₂ := by
    by_cases hβ₁ : β₁ = 0
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hx0 : α₂ x = 0
      · -- Check whether α₂ vanishes on a neighborhood of x
        by_cases hev0 : ∀ᶠ y in 𝓝 x, α₂ y = 0
        · filter_upwards [hev0] with y hy
          rw [hy, hx0]
        · exfalso
          -- On the open set {y | α₂ y ≠ 0}, W = 0 hence hessian ψ = 0 hence α₂ = -β₂!
          have hconst_on_ne : ∀ y : M, α₂ y ≠ 0 → α₂ y = -β₂ := fun y hy_ne ↦ by
            let U : Set M := {z : M | α₂ z ≠ 0}
            have hU : IsOpen U := isOpen_ne_fun hα₂_smooth.continuous continuous_const
            have hW0 : ∀ z ∈ U, W z = 0 := fun z hz ↦ by
              refine (g.nondegenerate z).1 _ fun v ↦ ?_
              change g z (W z) v = 0
              rw [apply_lorentzGrad_apply]
              have hprod := frAlpha2_mul_mvfderiv_psi_eq_neg_beta1_mul_acceleration
                hpf hfR hR hf' hsol (hψ z) v
              rw [hβ₁, neg_zero, zero_mul] at hprod
              exact (mul_eq_zero.mp hprod).resolve_left hz
            have hhess0 :=
              hessian_eq_zero_of_lorentzGrad_eq_zero_on_open hsol.contMDiff hU hW0 hy_ne
            have hlin : ∀ u v : TangentSpace I y,
                (α₂ y + β₂) * g y u v +
                  (α₁ y + β₁) * perfectFluidForm g ρ y u * perfectFluidForm g ρ y v = 0 :=
              fun u v ↦ by
                have hs := hsol.soliton_eq y u v
                have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' y u v
                have hh : g.hessian ψ y u v = 0 := by rw [hhess0, LinearMap.zero_apply,
                  LinearMap.zero_apply]
                linarith
            linarith [(hpf.eq_zero_of_metric_add_form_eq_zero hlin).1]
          -- Since ¬ (∀ᶠ y in 𝓝 x, α₂ y = 0), x belongs to closure {y | α₂ y ≠ 0}, so α₂ x = -β₂
          have hβ₂_zero : -β₂ = 0 := by
            by_contra hβ₂_ne
            have hopen : IsOpen {y : M | α₂ y ≠ -β₂} :=
              isOpen_ne_fun hα₂_smooth.continuous continuous_const
            have hx_in : x ∈ {y : M | α₂ y ≠ -β₂} := by
              change α₂ x ≠ -β₂
              rw [hx0]
              exact Ne.symm hβ₂_ne
            have hnear : ∀ᶠ y in 𝓝 x, α₂ y ≠ -β₂ := hopen.mem_nhds hx_in
            exact hev0 (hnear.mono fun y hy ↦ by
              by_contra hy0
              exact hy (hconst_on_ne y hy0))
          exact hev0 (Filter.Eventually.of_forall fun y ↦ by
            by_cases hy0 : α₂ y = 0
            · exact hy0
            · exact (hconst_on_ne y hy0).trans hβ₂_zero)
      · let U : Set M := {z : M | α₂ z ≠ 0}
        have hU : IsOpen U := isOpen_ne_fun hα₂_smooth.continuous continuous_const
        have hW0 : ∀ z ∈ U, W z = 0 := fun z hz ↦ by
          refine (g.nondegenerate z).1 _ fun v ↦ ?_
          change g z (W z) v = 0
          rw [apply_lorentzGrad_apply]
          have hprod := frAlpha2_mul_mvfderiv_psi_eq_neg_beta1_mul_acceleration
            hpf hfR hR hf' hsol (hψ z) v
          rw [hβ₁, neg_zero, zero_mul] at hprod
          exact (mul_eq_zero.mp hprod).resolve_left hz
        have hconst_on_U : ∀ z ∈ U, α₂ z = -β₂ := fun z hz ↦ by
          have hhess0 := hessian_eq_zero_of_lorentzGrad_eq_zero_on_open hsol.contMDiff hU hW0 hz
          have hlin : ∀ u v : TangentSpace I z,
              (α₂ z + β₂) * g z u v +
                (α₁ z + β₁) * perfectFluidForm g ρ z u * perfectFluidForm g ρ z v = 0 :=
            fun u v ↦ by
              have hs := hsol.soliton_eq z u v
              have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' z u v
              have hh : g.hessian ψ z u v = 0 := by
                rw [hhess0, LinearMap.zero_apply, LinearMap.zero_apply]
              linarith
          linarith [(hpf.eq_zero_of_metric_add_form_eq_zero hlin).1]
        filter_upwards [hU.mem_nhds hx0] with y hy
        exact (hconst_on_U y hy).trans (hconst_on_U x hx0).symm
    · -- Proper case β₁ ≠ 0: apply the cubic polynomial constancy criterion!
      let N : M → ℝ := fun y ↦ g y (W y) (W y)
      have hW_smooth : CMDiff ∞ (T% W) := contMDiff_lorentzGrad g hsol.contMDiff
      have hN_mdiff : ∀ y : M, MDiffAt N y := fun y ↦
        g.mdifferentiableAt_apply ((hW_smooth y).mdifferentiableAt (by simp))
          ((hW_smooth y).mdifferentiableAt (by simp))
      have hdN : ∀ (y : M) (v : TangentSpace I y),
          mvfderiv I N y v = -2 * (α₂ y + β₂) * mvfderiv I ψ y v := fun y v ↦ by
        have hWd : MDiffAt (T% W) y := (hW_smooth y).mdifferentiableAt (by simp)
        have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
          hWd hWd v
        rw [g.apply_comm y (W y) (g.leviCivitaConnection W y v), ← g.hessian_apply] at hm
        have hs := hsol.soliton_eq y v (W y)
        have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' y v (W y)
        rw [perfectFluidForm_apply g ρ y (W y), apply_lorentzGrad_apply, hψ y,
          mul_zero, zero_add, g.apply_comm y v (W y), apply_lorentzGrad_apply] at hr
        rw [perfectFluidForm_apply g ρ y (W y), apply_lorentzGrad_apply, hψ y, mul_zero,
          g.apply_comm y v (W y), apply_lorentzGrad_apply] at hs
        dsimp only [α₂, W] at hm hr hs ⊢
        linarith
      have hrel_dα₂ : ∀ (y : M) (v : TangentSpace I y),
          β₁ * mvfderiv I α₂ y v = α₁ y * α₂ y * mvfderiv I ψ y v := fun y v ↦ by
        have hb := mvfderiv_frAlpha2_add_frAlpha1_mul_acceleration_eq_zero
          hpf hfR hR hf' (hα₂ y) v
        have hc := frAlpha2_mul_mvfderiv_psi_eq_neg_beta1_mul_acceleration
          hpf hfR hR hf' hsol (hψ y) v
        dsimp only [α₁, α₂] at hb hc ⊢
        linear_combination β₁ * hb - frAlpha1 f κ R₀ p σ y * hc
      have hα₂_N : ∀ y : M, α₂ y * N y = -β₁ * (3 * α₂ y - R₀ + β₁ - β₂) := fun y ↦ by
        have hc := frAlpha2_mul_mvfderiv_psi_eq_neg_beta1_mul_acceleration
          hpf hfR hR hf' hsol (hψ y) (W y)
        rw [← apply_lorentzGrad_apply g ψ y (W y)] at hc
        have hhess := hessian_velocity_eq_neg_apply_acceleration (g := g)
          hsol.contMDiff hpf.contMDiff_velocity hψ y
        have hs := hsol.soliton_eq y (ρ y) (ρ y)
        have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' y (ρ y) (ρ y)
        rw [hpf.perfectFluidForm_self y, hpf.unit_timelike y] at hs hr
        have hR₀ := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' y
        dsimp only [α₁, α₂, W, N] at hc hhess hs hr hR₀ ⊢
        linear_combination hc + β₁ * (-hhess + hs - hr + hR₀)
      refine isLocallyConstant_of_cubic_comp_mfderiv_eq_zero hα₂_smooth
        (2 * R₀ - 2 * β₁ + β₂) (-R₀ * (R₀ - β₁ + β₂)) fun x v ↦ ?_
      have hα₂d : MDiffAt α₂ x := (hα₂_smooth x).mdifferentiableAt (by simp)
      have hprod_lhs : mvfderiv I (fun y ↦ α₂ y * N y) x v =
          α₂ x * mvfderiv I N x v + N x * mvfderiv I α₂ x v := by
        have hm := congr($(mvfderiv_mul hα₂d (hN_mdiff x)) v)
        simp only [add_apply, smul_apply, smul_eq_mul] at hm
        exact hm
      have hprod_rhs : mvfderiv I (fun y ↦ -β₁ * (3 * α₂ y - R₀ + β₁ - β₂)) x v =
          -3 * β₁ * mvfderiv I α₂ x v := by
        have hfun : (fun y ↦ -β₁ * (3 * α₂ y - R₀ + β₁ - β₂)) =
            (fun _ : M ↦ (-3 * β₁)) * α₂ + fun _ ↦ -β₁ * (-R₀ + β₁ - β₂) :=
          funext fun y ↦ by
            dsimp only [Pi.add_apply, Pi.mul_apply]
            ring
        have hm_md : MDiffAt ((fun _ : M ↦ (-3 * β₁)) * α₂) x :=
          ((contMDiff_const.mul hα₂_smooth) x).mdifferentiableAt (by simp)
        have hc1 : MDiffAt (fun _ : M ↦ (-3 * β₁)) x := mdifferentiableAt_const
        have hc2 : MDiffAt (fun _ : M ↦ -β₁ * (-R₀ + β₁ - β₂)) x := mdifferentiableAt_const
        rw [hfun, mvfderiv_add hm_md hc2, mvfderiv_mul hc1 hα₂d, mvfderiv_const, mvfderiv_const,
          add_apply, add_apply, smul_apply, smul_apply, zero_apply, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, add_zero]
      have heq_deriv : α₂ x * mvfderiv I N x v + N x * mvfderiv I α₂ x v =
          -3 * β₁ * mvfderiv I α₂ x v := by
        rw [← hprod_lhs, ← hprod_rhs, funext hα₂_N]
      have hdNx := hdN x v
      have hrel := hrel_dα₂ x v
      have hNx := hα₂_N x
      have hR₀ := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x
      dsimp only [α₁, α₂] at heq_deriv hdNx hrel hNx hR₀ ⊢
      have hquad_dψ : β₁ * (-(2 : ℝ) * (frAlpha2 f κ R₀ p x) ^ 2 +
          2 * (2 * R₀ - 2 * β₁ + β₂) * frAlpha2 f κ R₀ p x + (-R₀ * (R₀ - β₁ + β₂))) *
          mvfderiv I ψ x v = 0 := by
        linear_combination
          β₁ * heq_deriv - β₁ * frAlpha2 f κ R₀ p x * hdNx - (N x + 3 * β₁) * hrel -
            (frAlpha1 f κ R₀ p σ x * mvfderiv I ψ x v) * hNx +
            β₁ * (R₀ - β₁ + β₂) * mvfderiv I ψ x v * hR₀
      have hβ₁_sq : β₁ ^ 2 ≠ 0 := pow_ne_zero 2 hβ₁
      have hmul_eq : β₁ ^ 2 * ((-(2 : ℝ) * (frAlpha2 f κ R₀ p x) ^ 2 +
          2 * (2 * R₀ - 2 * β₁ + β₂) * frAlpha2 f κ R₀ p x + (-R₀ * (R₀ - β₁ + β₂))) *
          mvfderiv I (frAlpha2 f κ R₀ p) x v) = 0 := by
        linear_combination
          (frAlpha1 f κ R₀ p σ x * frAlpha2 f κ R₀ p x) * hquad_dψ +
            (β₁ * (-(2 : ℝ) * (frAlpha2 f κ R₀ p x) ^ 2 +
              2 * (2 * R₀ - 2 * β₁ + β₂) * frAlpha2 f κ R₀ p x + (-R₀ * (R₀ - β₁ + β₂)))) * hrel
      exact (mul_eq_zero.mp hmul_eq).resolve_left hβ₁_sq
  refine ⟨hloc, fun x ↦ ?_⟩
  have hev : α₂ =ᶠ[𝓝 x] fun _ : M ↦ α₂ x := (IsLocallyConstant.iff_eventually_eq α₂).mp hloc x
  exact hev.mvfderiv_eq.trans (mvfderiv_const (α₂ x))

/-- **Global constancy of `p + σ` on a connected spacetime admitting an invariant gradient
`η`-Ricci soliton**: on a preconnected four-dimensional perfect fluid spacetime with constant scalar
curvature `R₀` obeying `f(R)`-gravity (`f'(R₀) ≠ 0`), if `α₂` and `ψ` are invariant along `ρ`,
then `p + σ` is globally constant (`∃ c : ℝ, ∀ x : M, p x + σ x = c`). -/
theorem exists_p_add_sigma_eq_const_of_isGradientEtaRicciSoliton [PreconnectedSpace M]
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) :
    ∃ c : ℝ, ∀ x : M, p x + σ x = c := by
  by_cases hne : Nonempty M
  · obtain ⟨x0⟩ := hne
    have hloc := (mvfderiv_frAlpha2_eq_zero_of_isGradientEtaRicciSoliton
      hpf hfR hR hf' hsol hα₂ hψ).1
    refine ⟨p x0 + σ x0, fun x ↦ ?_⟩
    have hα₂_eq : frAlpha2 f κ R₀ p x = frAlpha2 f κ R₀ p x0 :=
      hloc.apply_eq_of_preconnectedSpace x x0
    have hR_x := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x
    have hR_x0 := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x0
    have hα₁_eq : frAlpha1 f κ R₀ p σ x = frAlpha1 f κ R₀ p σ x0 := by linarith
    have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hfR.kappa_ne_zero
    rw [frAlpha1_apply, frAlpha1_apply, div_eq_div_iff hf' hf'] at hα₁_eq
    have hmul : κ ^ 2 * (p x + σ x - (p x0 + σ x0)) * deriv f R₀ = 0 := by linarith
    have hsub : p x + σ x - (p x0 + σ x0) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hf')).resolve_left hκ2
    linarith
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Theorem 5.1 (`arXiv:2202.03254v1`, , lines 412–415)**: on a connected
four-dimensional perfect fluid spacetime with constant scalar curvature `R₀` obeying `f(R)`-gravity
(`f'(R₀) ≠ 0`) that admits a gradient `η`-Ricci soliton with `η = B` such that `α₂` and `ψ` are
invariant under `ρ` (`dα₂(ρ) = 0` and `dψ(ρ) = 0`), either the spacetime satisfies the constant
state equation `p + σ = constant` or the perfect fluid has vanishing vorticity. -/
theorem gradientEtaRicciSoliton_const_state_or_hasVanishingVorticity [PreconnectedSpace M]
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) β₁ β₂)
    (hα₂ : ∀ y : M, mvfderiv I (frAlpha2 f κ R₀ p) y (ρ y) = 0)
    (hψ : ∀ y : M, mvfderiv I ψ y (ρ y) = 0) :
    (∃ c : ℝ, ∀ x : M, p x + σ x = c) ∨ HasVanishingVorticity g ρ :=
  Or.inl (exists_p_add_sigma_eq_const_of_isGradientEtaRicciSoliton hpf hfR hR hf' hsol hα₂ hψ)

end GradientEtaRicciSection5

/-! ### 3. Counterexample to Eq. (5.11) and Starobinsky Non-Constant-Potential Witnesses -/

section Section5Witnesses

/-- **Shared-carrier counterexample to the unsigned Eq. (5.11) on $\mathbb{R} \times_1 S^3$**: on
`einsteinStaticMetric4` (`R₀ = 6`) with quadratic Starobinsky gravity `f(R) = R + R²`
(`f'(6) = 13 > 0`, `f''(6) = 2 ≠ 0`), `p = 5 > 0`, `σ = 21 > 0`, and proper gradient `η`-Ricci
soliton parameters `β₁ = -2`, `β₂ = -2` (with `ψ = 0`), every hypothesis of Theorem 5.1 holds and
`α₁ + β₁ = 0`, yet `κ² (p + σ) / f'(6) = 2 ≠ -2 = β₁` (refuting the missing minus sign in Eq.
(5.11)) and `¬ IsDarkMatterEra p σ`. -/
theorem einsteinStaticMetric4_starobinsky_not_printed_eq5_11 :
    let f : ℝ → ℝ := starobinskyFR 1
    let ψ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 0
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 5
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 21
    IsPerfectFluidSpacetime einsteinStaticMetric4 einsteinStaticVelocity p σ ∧
    (∀ q, 0 < p q ∧ 0 < σ q) ∧
    ObeysFRGravity einsteinStaticMetric4 f 1
      (perfectFluidStressEnergy einsteinStaticMetric4 einsteinStaticVelocity p σ) ∧
    (∀ q, einsteinStaticMetric4.scalarCurvature einsteinStaticMetric4.leviCivitaConnection q =
      6) ∧
    deriv f 6 ≠ 0 ∧
    deriv (deriv f) 6 ≠ 0 ∧
    einsteinStaticMetric4.IsGradientEtaRicciSoliton ψ
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    (∀ q, mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (frAlpha2 f 1 6 p) q (einsteinStaticVelocity q) = 0) ∧
    (∀ q, mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ q (einsteinStaticVelocity q) = 0) ∧
    frAlpha1 f 1 6 p σ einsteinStaticBasepoint + (-2) = 0 ∧
    (1 : ℝ) ^ 2 * (p einsteinStaticBasepoint + σ einsteinStaticBasepoint) / deriv f 6 ≠ -2 ∧
    ¬ IsDarkMatterEra p σ := by
  dsimp only
  obtain ⟨hpf, hpos, hfR, hR, hf'_pos, hf'', _, hprop, _, _, _, _⟩ :=
    einsteinStaticMetric4_starobinsky_shrinking_of_printed_bound
  have hsol : einsteinStaticMetric4.IsGradientEtaRicciSoliton (fun _ ↦ 0)
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) := by
    rw [einsteinStaticMetric4.isGradientEtaRicciSoliton_iff]
    refine ⟨contMDiff_const, fun q u v ↦ ?_⟩
    rw [einsteinStaticMetric4.hessian_const 0 q, ricciTensor_einsteinStaticMetric4]
    simp only [LinearMap.zero_apply]
    ring
  have hα₂_const : frAlpha2 (starobinskyFR 1) 1 6
      (fun _ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (5 : ℝ)) =
      fun _ ↦ (2 : ℝ) := funext fun _ ↦ by
    rw [frAlpha2_apply, starobinskyFR_apply, deriv_starobinskyFR]
    norm_num
  refine ⟨hpf, hpos, hfR, hR, hf'_pos.ne', hf'', hsol, hprop,
    fun q ↦ by rw [hα₂_const, mvfderiv_const, zero_apply],
    fun q ↦ by rw [mvfderiv_const, zero_apply],
    by
      rw [frAlpha1_apply, deriv_starobinskyFR]
      norm_num,
    by
      rw [deriv_starobinskyFR]
      norm_num,
    fun hdm ↦ by
      have h0 := hdm einsteinStaticBasepoint
      norm_num at h0⟩

/-- **Curved four-dimensional Einstein static proper gradient `η`-Ricci soliton witness with
non-constant potential `ψ(t, y) = -t`, higher-order Starobinsky `f''(6) = 2 ≠ 0`, and `p, σ > 0`**:
on `einsteinStaticMetric4` (`ℝ ×_1 S³`, `R₀ = 6`), `ψ = einsteinStaticNegTimePotential`,
`f(R) = R + R²`, `p = 5 > 0`, `σ = 21 > 0`, `β₁ = -2 ≠ 0`, and `β₂ = -2 < 0` form a non-constant
proper shrinking gradient `η`-Ricci soliton. -/
theorem einsteinStatic_starobinsky_nonconst_proper_gradientEtaRicci_witness :
    let g := einsteinStaticMetric4
    let ρ := einsteinStaticVelocity
    let ψ := einsteinStaticNegTimePotential
    let f := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 5
    let σ : ↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun _ ↦ 21
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ q, 0 < p q ∧ 0 < σ q) ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ q, g.scalarCurvature g.leviCivitaConnection q = 6) ∧
    deriv f 6 ≠ 0 ∧
    deriv (deriv f) 6 ≠ 0 ∧
    ¬ IsTrivialGradientEinsteinSoliton ψ ∧
    g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) (-2) (-2) ∧
    IsProperEtaRicciSoliton (-2) ∧
    IsShrinkingSoliton (-2) := by
  dsimp only
  obtain ⟨hpf, hpos, hfR, hR, hf'_pos, hf'', hsol, hprop, _, _, hshrink, _⟩ :=
    einsteinStaticMetric4_starobinsky_shrinking_of_printed_bound
  have hgrad_sol : einsteinStaticMetric4.IsGradientEtaRicciSoliton einsteinStaticNegTimePotential
      (perfectFluidForm einsteinStaticMetric4 einsteinStaticVelocity) (-2) (-2) := by
    rw [einsteinStaticMetric4.isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad
      contMDiff_einsteinStaticNegTimePotential, lorentzGrad_einsteinStaticNegTimePotential]
    exact hsol
  exact ⟨hpf, hpos, hfR, hR, hf'_pos.ne', hf'',
    not_isTrivialGradientEinsteinSoliton_einsteinStaticNegTimePotential,
    hgrad_sol, hprop, hshrink⟩

/-- Spatial quadratic potential `ψ_sp(x) = -(x₁² + x₂² + x₃²) / 2` on four-dimensional Minkowski
space, simultaneously non-constant, `ρ`-invariant (`dψ(e₀) = 0`), and having non-vanishing Hessian
`Hess_g ψ_sp = -(g + B ⊗ B)` (`□_g ψ_sp = -3`). -/
def minkowskiSpatialQuadPotential (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(1 / 2 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

theorem minkowskiSpatialQuadPotential_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiSpatialQuadPotential x = -(1 / 2 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := rfl

@[simp, grind =]
theorem minkowskiSpatialQuadPotential_apply (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiSpatialQuadPotential x = -(1 / 2 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := rfl

private lemma contMDiff_minkowskiSpatialQuadPotential :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ minkowskiSpatialQuadPotential := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  exact (contDiff_const.mul ((p1.contDiff.pow 2).add (p2.contDiff.pow 2) |>.add
    (p3.contDiff.pow 2))).contMDiff

private def minkowskiSpatialGradVec (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  -(x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1 +
    x 2 • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    x 3 • EuclideanSpace.basisFun (Fin 4) ℝ 3)

private lemma hasFDerivAt_minkowskiSpatialQuadPotential (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt minkowskiSpatialQuadPotential
      (-(x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
        x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
        x 3 • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) x := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  have hsum := (((p1.hasFDerivAt (x := x)).pow 2).add ((p2.hasFDerivAt (x := x)).pow 2)).add
    ((p3.hasFDerivAt (x := x)).pow 2)
  refine (hsum.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp [p1, p2, p3, EuclideanSpace.proj, PiLp.proj_apply]
  ring

private lemma lorentzGrad_minkowskiSpatialQuadPotential (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzGrad minkowskiMetric4 minkowskiSpatialQuadPotential x =
      minkowskiSpatialGradVec x := by
  refine ((eq_lorentzGrad_iff minkowskiMetric4 minkowskiSpatialQuadPotential x
      ((NormedSpace.fromTangentSpace x).symm (minkowskiSpatialGradVec x))).2
    fun v ↦ ?_).symm
  rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_eq_fderiv, (hasFDerivAt_minkowskiSpatialQuadPotential x).fderiv]
  simp [minkowskiSpatialGradVec, EuclideanSpace.proj, PiLp.proj_apply]
  ring

private lemma hessian_minkowskiSpatialQuadPotential (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.hessian minkowskiSpatialQuadPotential x u v =
      -(minkowskiMetric4 x u v +
        perfectFluidForm minkowskiMetric4 minkowskiComovingVelocity x u *
          perfectFluidForm minkowskiMetric4 minkowskiComovingVelocity x v) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    -(p1.smulRight (b 1) + p2.smulRight (b 2) + p3.smulRight (b 3))
  have hL : HasFDerivAt minkowskiSpatialGradVec L x :=
    (((p1.hasFDerivAt.smul_const (b 1)).add (p2.hasFDerivAt.smul_const (b 2))).add
      (p3.hasFDerivAt.smul_const (b 3))).neg
  let W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    lorentzGrad minkowskiMetric4 minkowskiSpatialQuadPotential
  have hW_eq : (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      minkowskiSpatialGradVec := funext lorentzGrad_minkowskiSpatialQuadPotential
  have hLW : HasFDerivAt (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) L x := by
    rwa [hW_eq]
  have hmdiff : MDiffAt (T% W) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hLW.differentiableAt
  have hcov : NormedSpace.fromTangentSpace x (minkowskiMetric4.leviCivitaConnection W x u) =
      L (NormedSpace.fromTangentSpace x u) := by
    rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff u]
    have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hLW.differentiableAt
      (NormedSpace.fromTangentSpace x u)
    change NormedSpace.fromTangentSpace x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) W x u) = _
    rw [hLW.fderiv] at hf
    exact hf
  rw [ContMDiffNondegenerateMetric.hessian_apply, perfectFluidForm_apply, perfectFluidForm_apply,
    minkowskiMetric4_apply, minkowskiMetric4_apply, minkowskiMetric4_apply, minkowskiMetric4_apply]
  change minkowskiBilin4CLM (NormedSpace.fromTangentSpace x
      (minkowskiMetric4.leviCivitaConnection W x u)) (NormedSpace.fromTangentSpace x v) = _
  have he0 : NormedSpace.fromTangentSpace x (minkowskiComovingVelocity x) = b 0 := rfl
  rw [hcov, he0, minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply,
    minkowskiBilin4CLM_apply]
  simp [L, b, p1, p2, p3, EuclideanSpace.proj, PiLp.proj_apply]
  ring

/-- **Joint witness for Theorem 5.1 with `ρ(ψ) = 0`, non-constant potential `ψ`, non-vanishing
Hessian `Hess_g ψ ≠ 0`, higher-order Starobinsky `f''(0) = 2 ≠ 0`, and proper expanding parameters
`β₁ = 1 ≠ 0`, `β₂ = 1 > 0`**: on four-dimensional Minkowski space with `minkowskiComovingVelocity`
and `ψ(x) = -(x₁² + x₂² + x₃²) / 2`, every hypothesis of Theorem 5.1 holds simultaneously. -/
theorem minkowski_starobinsky_invariant_nonconst_proper_etaRicci_witness :
    let g := minkowskiMetric4
    let ρ := minkowskiComovingVelocity
    let ψ := minkowskiSpatialQuadPotential
    let f : ℝ → ℝ := fun R ↦ starobinskyFR 1 R + 2
    let p : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ -1
    let σ : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ 1
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ x, 0 < σ x) ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ x, g.scalarCurvature g.leviCivitaConnection x = 0) ∧
    deriv f 0 ≠ 0 ∧
    deriv (deriv f) 0 ≠ 0 ∧
    ¬ IsTrivialGradientEinsteinSoliton ψ ∧
    (∀ x, g.hessian ψ x ≠ 0) ∧
    g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) 1 1 ∧
    IsProperEtaRicciSoliton 1 ∧
    IsExpandingSoliton 1 ∧
    (∀ x, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (frAlpha2 f 1 0 p) x (ρ x) = 0) ∧
    (∀ x, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ x (ρ x) = 0) := by
  dsimp only
  obtain ⟨hfR, hsc, hd1, hd2⟩ := obeysFRGravity_minkowskiMetric4_starobinsky 1
    minkowskiComovingVelocity
  have hnt : ¬ IsTrivialGradientEinsteinSoliton minkowskiSpatialQuadPotential :=
    not_isTrivialGradientEinsteinSoliton_of_ne (x := 0)
      (y := EuclideanSpace.basisFun (Fin 4) ℝ 1)
      (by simp [minkowskiSpatialQuadPotential_apply])
  have hhess_ne : ∀ x, minkowskiMetric4.hessian minkowskiSpatialQuadPotential x ≠ 0 :=
    fun x h0 ↦ by
      let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := EuclideanSpace.basisFun (Fin 4) ℝ 1
      have hv : minkowskiMetric4.hessian minkowskiSpatialQuadPotential x e1 e1 = 0 :=
        DFunLike.congr_fun (DFunLike.congr_fun h0 e1) e1
      rw [hessian_minkowskiSpatialQuadPotential, perfectFluidForm_apply, minkowskiMetric4_apply,
        minkowskiMetric4_apply, minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply] at hv
      have he1 : NormedSpace.fromTangentSpace x e1 = EuclideanSpace.basisFun (Fin 4) ℝ 1 := rfl
      have he0 : NormedSpace.fromTangentSpace x (minkowskiComovingVelocity x) =
          EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
      rw [he1, he0] at hv
      simp at hv
  have hsol : minkowskiMetric4.IsGradientEtaRicciSoliton minkowskiSpatialQuadPotential
      (perfectFluidForm minkowskiMetric4 minkowskiComovingVelocity) 1 1 := by
    rw [minkowskiMetric4.isGradientEtaRicciSoliton_iff]
    refine ⟨contMDiff_minkowskiSpatialQuadPotential, fun x u v ↦ ?_⟩
    have hric : minkowskiMetric4.leviCivitaConnection.ricciTensor x u v = 0 := by
      rw [minkowskiMetric4_def, ricciTensor_constNondegenerateMetric]
      rfl
    rw [hessian_minkowskiSpatialQuadPotential, hric]
    ring
  have hα₂_const : frAlpha2 (fun R ↦ starobinskyFR 1 R + 2) 1 0
      (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (-1 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by
    rw [frAlpha2_apply, hd1, starobinskyFR_apply]
    norm_num
  have hdψ : ∀ x : EuclideanSpace ℝ (Fin 4),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) minkowskiSpatialQuadPotential x
        (minkowskiComovingVelocity x) = 0 := fun x ↦ by
    rw [mvfderiv_eq_fderiv, (hasFDerivAt_minkowskiSpatialQuadPotential x).fderiv]
    have he0 : NormedSpace.fromTangentSpace x (minkowskiComovingVelocity x) =
        EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
    change (-(x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
        x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
        x 3 • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))
        (NormedSpace.fromTangentSpace x (minkowskiComovingVelocity x)) = 0
    rw [he0]
    simp [EuclideanSpace.proj, PiLp.proj_apply]
  exact ⟨isPerfectFluidSpacetime_minkowskiMetric4_comoving.1, fun _ ↦ zero_lt_one, hfR, hsc,
    by
      rw [hd1]
      exact one_ne_zero,
    by
      rw [hd2]
      norm_num,
    hnt, hhess_ne, hsol,
    by
      rw [isProperEtaRicciSoliton_iff]
      norm_num,
    by
      rw [isExpandingSoliton_iff]
      norm_num,
    fun x ↦ by rw [hα₂_const, mvfderiv_const, zero_apply], hdψ⟩


end Section5Witnesses

end Papers.arxiv_2202_03254
