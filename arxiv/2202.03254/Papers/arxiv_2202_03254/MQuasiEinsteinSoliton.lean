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

public import PaperLib.Geometry.PseudoRiemannian.CoordinateMetric
public import Papers.arxiv_2202_03254.EinsteinSoliton

import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gradient $m$-Quasi-Einstein Solitons in $f(\mathcal{R})$-Gravity (Section 7)

Formalization of Section 7 of Krishnendu De, Young Jin Suh, and Uday Chand De,
*Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons* (`arXiv:2202.03254v2`), covering:

1. **Operator and curvature identities (Eq. (7.2), Lemma 7.1, Eq. (7.6), Eq. (7.9))**:
   `leviCivitaConnection_lorentzGrad_perfectFluid_mQuasiEinstein`,
   `lemma7_1_curvatureOperator`, `lemma7_1_curvatureTensor`,
   `curvatureTensor_perfectFluid_mQuasiEinstein_repaired`,
   `gradientMQuasiEinsteinSoliton_homogenous_eq`, and
   `gradientMQuasiEinsteinSoliton_contracted_eq` (fixing the transposed $\alpha_1$/$\alpha_2$
   coefficients in Eq. (7.6) and the printed $-3\alpha_1/m$ vs. $-3\alpha_2/m$ coefficient in
   Eq. (7.9)).
2. **Positive characterizations with essential soliton hypotheses**:
   - `gradientMQuasiEinsteinSoliton_darkMatter_of_isTrivial`: when $\psi$ is constant
     (`IsTrivialGradientEinsteinSoliton ψ`), any constant-scalar-curvature four-dimensional perfect
     fluid spacetime in $f(\mathcal{R})$-gravity ($f'(R_0) \neq 0$) admitting a gradient
     $m$-quasi-Einstein soliton represents the dark matter era (`IsDarkMatterEra p σ`).
   - `gradientMQuasiEinsteinSoliton_frAlpha1_eq_of_mvfderiv_ne_zero`: when $d\psi_x(\rho_x) \neq 0$,
     $\alpha_1(x) = (1 + 3/m)\,\alpha_2(x) - 3\beta/m$.
3. **Smooth four-dimensional counterexamples to Theorem 7.1**:
   On $U = \top \subseteq \mathbb{R}^4$ equipped with the smooth Lorentzian metric
   $$g = -e^{x_1}\,dx_0^2 + e^{2x_1}\,dx_1^2 + e^{-x_1/3}(dx_2^2 + dx_3^2), \qquad
     \rho(x) = e^{-x_1/2}\,\partial_0, \qquad \psi(x) = -\frac{5}{6}\,x_1,$$
   every hypothesis of Theorem 7.1 holds simultaneously ($\mathcal{R} \equiv 0$, $m = 1 > 0$,
   $\beta = 0$, $d\alpha_2(\rho) = 0$, $d\psi(\rho) = 0$) both for quadratic Starobinsky gravity
   $f(\mathcal{R}) = \mathcal{R} + \mathcal{R}^2$ (`not_theorem7_1_counterexample`, with
   $f'(0) = 1 > 0$, $f''(0) = 2 \neq 0$) and for $f(\mathcal{R}) = -\mathcal{R} + \mathcal{R}^2$
   (`not_theorem7_1_positive_matter_counterexample`, with $p(x) > 0$ and $\sigma(x) > 0$
   everywhere), while $p(x) + \sigma(x) \neq 0$ (`¬ IsDarkMatterEra p σ`).
4. **Curved four-dimensional de Sitter witnesses**:
   `isGradientMQuasiEinsteinSoliton_flatDeSitterMetric_three_one_neg_time`,
   `flatDeSitter_starobinsky_not_printed_eq7_9`,
   `curvedDeSitter_starobinsky_nonconst_gradientSolitons_witness`, and
   `curvedDeSitter_starobinsky_expandingFlow_theorems_witness`.

## Main declarations

- `Papers.arxiv_2202_03254.leviCivitaConnection_lorentzGrad_perfectFluid_mQuasiEinstein`,
  `Papers.arxiv_2202_03254.lemma7_1_curvatureOperator`,
  `Papers.arxiv_2202_03254.lemma7_1_curvatureTensor`,
  `Papers.arxiv_2202_03254.curvatureTensor_perfectFluid_mQuasiEinstein_repaired`,
  `Papers.arxiv_2202_03254.gradientMQuasiEinsteinSoliton_homogenous_eq`,
  `Papers.arxiv_2202_03254.gradientMQuasiEinsteinSoliton_contracted_eq`.
- `Papers.arxiv_2202_03254.gradientMQuasiEinsteinSoliton_darkMatter_of_isTrivial`,
  `Papers.arxiv_2202_03254.gradientMQuasiEinsteinSoliton_frAlpha1_eq_of_mvfderiv_ne_zero`.
- `Papers.arxiv_2202_03254.mQuasiEinsteinCounterexampleMetric`,
  `Papers.arxiv_2202_03254.mQuasiEinsteinCounterexampleVelocity`,
  `Papers.arxiv_2202_03254.mQuasiEinsteinCounterexamplePotential`,
  `Papers.arxiv_2202_03254.not_theorem7_1_counterexample`,
  `Papers.arxiv_2202_03254.not_theorem7_1_positive_matter_counterexample`.
- `Papers.arxiv_2202_03254.isGradientMQuasiEinsteinSoliton_flatDeSitterMetric_three_one_neg_time`,
  `Papers.arxiv_2202_03254.flatDeSitter_starobinsky_not_printed_eq7_9`,
  `Papers.arxiv_2202_03254.curvedDeSitter_starobinsky_nonconst_gradientSolitons_witness`,
  `Papers.arxiv_2202_03254.curvedDeSitter_starobinsky_expandingFlow_theorems_witness`.

## Source correspondence

- `arXiv:2202.03254v2` (`gradient_soliton_in_F_R_-gravity.tex`),
  Section 7:
  - Eq. (7.2): `leviCivitaConnection_lorentzGrad_perfectFluid_mQuasiEinstein`.
  - Lemma 7.1 (, lines 522–526): `lemma7_1_curvatureOperator`,
    `lemma7_1_curvatureTensor`.
  - Eqs. (7.6) and (7.9):
    `curvatureTensor_perfectFluid_mQuasiEinstein_repaired`,
    `gradientMQuasiEinsteinSoliton_homogenous_eq`,
    `gradientMQuasiEinsteinSoliton_contracted_eq`,
    `gradientMQuasiEinsteinSoliton_frAlpha1_eq_of_mvfderiv_ne_zero`,
    `flatDeSitter_starobinsky_not_printed_eq7_9`.
  - Theorem 7.1 (, lines 569–573): `not_theorem7_1_counterexample`,
    `not_theorem7_1_positive_matter_counterexample` (smooth 4D counterexamples for non-constant
    $\rho$-invariant potential $\psi$), and `gradientMQuasiEinsteinSoliton_darkMatter_of_isTrivial`
    (valid trivial-potential specialization).

## Formalization notes

- **Section 7, Eqs. (7.6) and (7.9)**: Substituting $Q(v) = \alpha_1 B(v)\rho + \alpha_2 v$ into
  Lemma 7.1 puts $\alpha_2$ on $v$ and $\alpha_1$ on $B(v)\rho$
  (`curvatureTensor_perfectFluid_mQuasiEinstein_repaired`), and contracting gives $-3\alpha_2/m$
  rather than $-3\alpha_1/m$ in Eq. (7.9) (`gradientMQuasiEinsteinSoliton_contracted_eq`,
  `flatDeSitter_starobinsky_not_printed_eq7_9`).
- **Section 7, Theorem 7.1**: Unlike gradient Einstein solitons (Theorem 6.1),
  the rank-one quadratic gradient term $-\frac{1}{m}\,d\psi \otimes d\psi$ in the gradient
  $m$-quasi-Einstein equation allows a non-constant $\rho$-invariant spatial potential $\psi(x_1)$
  to balance spatial anisotropy with non-constant $\alpha_2(x_1)$ and $\alpha_1(x_1) \neq 0$ while
  $\mathcal{R} \equiv 0$, $d\alpha_2(\rho) = 0$, and $d\psi(\rho) = 0$. Consequently, Theorem 7.1
  does not hold as stated (`not_theorem7_1_counterexample`,
  `not_theorem7_1_positive_matter_counterexample`), whereas it holds whenever $\psi$ is trivial
  (`gradientMQuasiEinsteinSoliton_darkMatter_of_isTrivial`).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Section 7: Curvature, Contracted Identities, and Positive Characterizations -/

section GradientMQuasiEinsteinSection7

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ ψ : M → ℝ}
  {f : ℝ → ℝ} {κ R₀ m β : ℝ}

/-- **Operator form of the gradient `m`-quasi-Einstein soliton equation (Eq. (7.2))**:
`∇_u(grad_g ψ)(x) + Q_x(u) = (1 / m * dψ_x(u)) • grad_g ψ(x) + β • u`. -/
theorem leviCivitaConnection_lorentzGrad_perfectFluid_mQuasiEinstein
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u + g.ricciOpCLM x u =
      (1 / m * mvfderiv I ψ x u) • lorentzGrad g ψ x + β • u :=
  g.leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x u

/-- **Curvature operator identity for gradient `m`-quasi-Einstein solitons (Lemma 7.1,
)**:
`R(X, Y)(grad_g ψ) = (∇_Y Q)(X) - (∇_X Q)(Y) + (β / m)(dψ(Y) X - dψ(X) Y) +
(1 / m)(dψ(X) Q(Y) - dψ(Y) Q(X))`. -/
theorem lemma7_1_curvatureOperator
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g ψ) x =
      g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (Y x) (X x) -
        g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (X x) (Y x) +
        (β / m) • (mvfderiv I ψ x (Y x) • X x - mvfderiv I ψ x (X x) • Y x) +
        (1 / m) • (mvfderiv I ψ x (X x) • g.ricciOpCLM x (Y x) -
          mvfderiv I ψ x (Y x) • g.ricciOpCLM x (X x)) :=
  g.curvatureOperator_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol hX hY x

/-- **Fibrewise `(1, 3)`-curvature tensor identity for gradient `m`-quasi-Einstein solitons
(Lemma 7.1, )**. -/
theorem lemma7_1_curvatureTensor
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u -
        g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v +
        (β / m) • (mvfderiv I ψ x v • u - mvfderiv I ψ x u • v) +
        (1 / m) • (mvfderiv I ψ x u • g.ricciOpCLM x v -
          mvfderiv I ψ x v • g.ricciOpCLM x u) :=
  g.curvatureTensor_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x u v

/-- **Substituted curvature identity (Eq. (7.6))**: substituting `Q(v) = α₁ B(v) ρ + α₂ v` into
Lemma 7.1 places `α₂` on `v` and `α₁` on `B(v) ρ`. -/
theorem curvatureTensor_perfectFluid_mQuasiEinstein_repaired
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u -
        g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v +
        (β / m) • (mvfderiv I ψ x v • u - mvfderiv I ψ x u • v) +
        (1 / m) • ((frAlpha2 f κ R₀ p x * mvfderiv I ψ x u) • v +
          (frAlpha1 f κ R₀ p σ x * mvfderiv I ψ x u * perfectFluidForm g ρ x v) • ρ x -
          (frAlpha2 f κ R₀ p x * mvfderiv I ψ x v) • u -
          (frAlpha1 f κ R₀ p σ x * mvfderiv I ψ x v * perfectFluidForm g ρ x u) • ρ x) := by
  rw [lemma7_1_curvatureTensor hsol x u v, ricciOpCLM_perfectFluid_frGravity hfR hR hf' x u,
    ricciOpCLM_perfectFluid_frGravity hfR hR hf' x v]
  module

/-- **Homogeneous contracted gradient `m`-quasi-Einstein soliton identity along `ρ`**:
`(α₁(x) - α₂(x) + 3 β / m - 3 α₂(x) / m) dψ_x(ρ_x) = 0`. -/
theorem gradientMQuasiEinsteinSoliton_homogenous_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) :
    (frAlpha1 f κ R₀ p σ x - frAlpha2 f κ R₀ p x +
      3 * β / m - 3 * frAlpha2 f κ R₀ p x / m) * mvfderiv I ψ x (ρ x) = 0 := by
  have : Nonempty M := ⟨x⟩
  have h1 := ricciTensor_velocity_lorentzGrad_perfectFluid hfR hR hf' hpf.unit_timelike ψ x
  have h2 := g.ricciTensor_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x (ρ x)
  have hRx := hR x
  have hR₀ := neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' x
  rw [g.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature hR x (ρ x),
    hpf.finrank_eq_four, hRx, h1] at h2
  push_cast at h2
  simp only [one_div] at h2
  linear_combination -h2 - (m⁻¹ * mvfderiv I ψ x (ρ x)) * hR₀

/-- **Contracted gradient `m`-quasi-Einstein soliton identity (Eq. (7.9))**:
`(α₁(x) - α₂(x) + 3 β / m - 3 α₂(x) / m) dψ_x(ρ_x) = 3 dα₂_x(ρ_x) + α₁(x) div_∇(ρ)(x)`. -/
theorem gradientMQuasiEinsteinSoliton_contracted_eq
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) :
    (frAlpha1 f κ R₀ p σ x - frAlpha2 f κ R₀ p x +
      3 * β / m - 3 * frAlpha2 f κ R₀ p x / m) * mvfderiv I ψ x (ρ x) =
      3 * mvfderiv I (frAlpha2 f κ R₀ p) x (ρ x) +
        frAlpha1 f κ R₀ p σ x * divVec g.leviCivitaConnection ρ x := by
  have h1 := gradientMQuasiEinsteinSoliton_homogenous_eq hpf hfR hR hf' hsol x
  have hb := three_mul_mvfderiv_frAlpha2_add_frAlpha1_mul_divVec_eq_zero hpf hfR hR hf' x
  linarith

/-- **Non-invariant-potential reduction of Eq. (7.9)**: at any point `x` where `dψ_x(ρ_x) ≠ 0`, a
gradient `m`-quasi-Einstein perfect fluid spacetime in `f(R)`-gravity satisfies
`α₁(x) = (1 + 3 / m) * α₂(x) - 3 * β / m`. -/
theorem gradientMQuasiEinsteinSoliton_frAlpha1_eq_of_mvfderiv_ne_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    {x : M} (hψ_ne : mvfderiv I ψ x (ρ x) ≠ 0) :
    frAlpha1 f κ R₀ p σ x = (1 + 3 / m) * frAlpha2 f κ R₀ p x - 3 * β / m := by
  have h := (mul_eq_zero.mp
    (gradientMQuasiEinsteinSoliton_homogenous_eq hpf hfR hR hf' hsol x)).resolve_right hψ_ne
  linear_combination h

/-- **Trivial-potential specialization of Theorem 7.1**: when the potential `ψ`
is constant (`IsTrivialGradientEinsteinSoliton ψ`), any constant-scalar-curvature four-dimensional
perfect fluid spacetime obeying `f(R)`-gravity (`f'(R₀) ≠ 0`) that admits a gradient
`m`-quasi-Einstein soliton `(ψ, m, β)` represents the dark matter era (`IsDarkMatterEra p σ`). -/
theorem gradientMQuasiEinsteinSoliton_darkMatter_of_isTrivial
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0)
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    (htriv : IsTrivialGradientEinsteinSoliton ψ) :
    IsDarkMatterEra p σ := by
  obtain ⟨c, hc⟩ := (isTrivialGradientEinsteinSoliton_iff ψ).mp htriv
  have hψ_eq : ψ = fun _ : M ↦ c := funext hc
  rw [isDarkMatterEra_iff]
  intro x
  have hlin : ∀ u v : TangentSpace I x,
      (frAlpha2 f κ R₀ p x - β) * g x u v +
        frAlpha1 f κ R₀ p σ x * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v = 0 :=
    fun u v ↦ by
      have hs := hsol.soliton_eq x u v
      rw [hψ_eq, g.hessian_const c x, mvfderiv_const, LinearMap.zero_apply, LinearMap.zero_apply,
        zero_apply, mul_zero, zero_mul, add_zero, zero_add] at hs
      have hr := ricciTensor_perfectFluid_frGravity hfR hR hf' x u v
      linarith
  have hα₁ := (hpf.eq_zero_of_metric_add_form_eq_zero hlin).2
  exact (frAlpha1_eq_zero_iff_p_add_sigma_eq_zero hfR.kappa_ne_zero hf' p σ x).mp hα₁

end GradientMQuasiEinsteinSection7

/-! ### 2. Smooth Four-Dimensional Counterexamples to Theorem 7.1 -/

section Theorem71Counterexample

/-- Open coordinate carrier `⊤ : Opens (Fin 4 → ℝ)` for the 4D counterexample to Theorem 7.1. -/
abbrev mqeOpen4 : Opens (Fin 4 → ℝ) := ⊤

instance : PreconnectedSpace mqeOpen4 :=
  Subtype.preconnectedSpace convex_univ.isPreconnected

/-- Diagonal metric entries `(-e^{x₁}, e^{2 x₁}, e^{-x₁ / 3}, e^{-x₁ / 3})` on `Fin 4 → ℝ`. -/
def mqeDiag (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-Real.exp (x 1), Real.exp (2 * x 1),
    Real.exp (-(1 / 3 : ℝ) * x 1), Real.exp (-(1 / 3 : ℝ) * x 1)]

/-- Exponential growth rates `(1, 2, -1/3, -1/3)` of `mqeDiag` with respect to `x₁`. -/
def mqeExpRate : Fin 4 → ℝ := ![1, 2, -(1 / 3 : ℝ), -(1 / 3 : ℝ)]

private lemma mqeDiag_ne_zero (x : Fin 4 → ℝ) (i : Fin 4) : mqeDiag x i ≠ 0 := by
  fin_cases i
  · exact neg_ne_zero.mpr (Real.exp_ne_zero _)
  · exact Real.exp_ne_zero _
  · exact Real.exp_ne_zero _
  · exact Real.exp_ne_zero _

/-- Smooth diagonal bilinear-form field `-e^{x₁} dx₀² + e^{2x₁} dx₁² + e^{-x₁/3}(dx₂² + dx₃²)`. -/
def mqeBilin (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  (-Real.exp (x 1)) • p0.smulRight p0 +
    Real.exp (2 * x 1) • p1.smulRight p1 +
    Real.exp (-(1 / 3 : ℝ) * x 1) • p2.smulRight p2 +
    Real.exp (-(1 / 3 : ℝ) * x 1) • p3.smulRight p3

@[simp]
lemma mqeBilin_apply (x u v : Fin 4 → ℝ) :
    mqeBilin x u v =
      -Real.exp (x 1) * (u 0 * v 0) + Real.exp (2 * x 1) * (u 1 * v 1) +
        Real.exp (-(1 / 3 : ℝ) * x 1) * (u 2 * v 2) +
        Real.exp (-(1 / 3 : ℝ) * x 1) * (u 3 * v 3) := by
  simp only [mqeBilin, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

lemma contDiff_mqeBilin : ContDiff ℝ ∞ mqeBilin := by
  let q1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff (n := ∞)
  have h0 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ -Real.exp (x 1)) := q1.exp.neg
  have h1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.exp (2 * x 1)) :=
    (contDiff_const.mul q1).exp
  have h2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.exp (-(1 / 3 : ℝ) * x 1)) :=
    (contDiff_const.mul q1).exp
  exact (((h0.smul contDiff_const).add (h1.smul contDiff_const)).add
    (h2.smul contDiff_const)).add (h2.smul contDiff_const)

lemma isSymm_mqeBilin (x : Fin 4 → ℝ) : (mqeBilin x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, mqeBilin_apply]
    ring⟩

private lemma mqeBilin_basis (x : Fin 4 → ℝ) (i j : Fin 4) :
    mqeBilin x (Pi.basisFun ℝ (Fin 4) i) (Pi.basisFun ℝ (Fin 4) j) =
      if i = j then mqeDiag x i else 0 := by
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp [mqeDiag]
    · simp [mqeDiag]
    · simp [mqeDiag]
    · simp [mqeDiag]
  · fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · simp
      · simp
      · simp
    · fin_cases j
      · simp
      · exact False.elim (hij rfl)
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
      · exact False.elim (hij rfl)
      · simp
    · fin_cases j
      · simp
      · simp
      · simp
      · exact False.elim (hij rfl)

private lemma toMatrix₂_mqeBilin (x : Fin 4 → ℝ) :
    LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (mqeBilin x).toBilinForm =
      Matrix.diagonal (mqeDiag x) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    mqeBilin_basis, Matrix.diagonal_apply]

private lemma inv_toMatrix₂_mqeBilin (x : Fin 4 → ℝ) :
    (LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (mqeBilin x).toBilinForm)⁻¹ =
      Matrix.diagonal (fun i ↦ (mqeDiag x i)⁻¹) := by
  rw [toMatrix₂_mqeBilin]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin 4 ↦ (mqeDiag x i)⁻¹ * mqeDiag x i) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ inv_mul_cancel₀ (mqeDiag_ne_zero x i)
  rw [h1, Matrix.diagonal_one]

lemma nondegenerate_mqeBilin (x : Fin 4 → ℝ) :
    (mqeBilin x).toBilinForm.Nondegenerate := by
  refine (LinearMap.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin 4))).2 ?_
  rw [toMatrix₂_mqeBilin, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ mqeDiag_ne_zero x i

/-- Standard coordinate basis of `TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x` at `x : mqeOpen4`. -/
def mqeBasis (x : mqeOpen4) : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Pi.basisFun ℝ (Fin 4)

@[simp]
private lemma mqeBasis_coord (x : mqeOpen4) (i k : Fin 4) :
    (mqeBasis x i : Fin 4 → ℝ) k = if i = k then 1 else 0 := by
  change Pi.basisFun ℝ (Fin 4) i k = if i = k then 1 else 0
  simp [Pi.single_apply, eq_comm]

@[simp]
private lemma mqeBilin_mqeBasis (x : mqeOpen4) (i j : Fin 4) :
    mqeBilin x.1 (mqeBasis x i) (mqeBasis x j) = if i = j then mqeDiag x.1 i else 0 :=
  mqeBilin_basis x.1 i j

private lemma mqeBilin_smul_mqeBasis_zero_left (x : mqeOpen4) (c : ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mqeBilin x.1 (c • mqeBasis x 0) v = -Real.exp (x.1 1) * c * (v : Fin 4 → ℝ) 0 := by
  let w : Fin 4 → ℝ := v
  change mqeBilin x.1 (c • Pi.basisFun ℝ (Fin 4) 0) w = -Real.exp (x.1 1) * c * w 0
  rw [mqeBilin_apply]
  simp only [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), smul_eq_mul, mul_zero, zero_mul, add_zero]
  ring

/-- Smooth 4D Lorentzian metric `-e^{x₁} dx₀² + e^{2x₁} dx₁² + e^{-x₁/3}(dx₂² + dx₃²)` on
`mqeOpen4 = (⊤ : Opens (Fin 4 → ℝ))`. -/
def mQuasiEinsteinCounterexampleMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := mqeOpen4) :=
  ContMDiffNondegenerateMetric.ofOpens mqeOpen4 mqeBilin contDiff_mqeBilin.contDiffOn
    (fun x _ ↦ isSymm_mqeBilin x) (fun x _ ↦ nondegenerate_mqeBilin x)

@[simp]
lemma mQuasiEinsteinCounterexampleMetric_apply (x : mqeOpen4)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mQuasiEinsteinCounterexampleMetric x u v = mqeBilin x.1 u v := by
  rw [mQuasiEinsteinCounterexampleMetric, ContMDiffNondegenerateMetric.ofOpens_apply]

lemma isLorentzianMetric_mQuasiEinsteinCounterexampleMetric :
    IsLorentzianMetric 3 mQuasiEinsteinCounterexampleMetric := by
  let x₀ : mqeOpen4 := ⟨0, trivial⟩
  refine mQuasiEinsteinCounterexampleMetric.isLorentzianMetric_of_lorentzianBasis x₀
    (mqeBasis x₀) ?_ ?_ ?_
  · intro i j hij
    rw [mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
    simp [hij]
  · rw [mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
    simp [mqeDiag, x₀]
  · intro i
    rw [mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
    fin_cases i
    · simp [mqeDiag, x₀]
    · simp [mqeDiag, Real.exp_pos]
    · simp [mqeDiag, Real.exp_pos]

private lemma mvfderiv_mqeOpen4_comp_val {φ : (Fin 4 → ℝ) → ℝ} {x : mqeOpen4}
    (_hφ : DifferentiableAt ℝ φ x.1) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : mqeOpen4 ↦ φ y.1) x v = fderiv ℝ φ x.1 v := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) (φ ∘ Subtype.val) x v = fderiv ℝ φ x.1 v
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
  rfl

/-- Time coordinate function `x ↦ x₀` on `mqeOpen4`. -/
def mqeTimeCoord (x : mqeOpen4) : ℝ := x.1 0

private lemma contMDiff_mqeTimeCoord : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ mqeTimeCoord :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contMDiff).comp
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := mqeOpen4))

private lemma lorentzGrad_mqeTimeCoord (x : mqeOpen4) :
    lorentzGrad mQuasiEinsteinCounterexampleMetric mqeTimeCoord x =
      (-Real.exp (-x.1 1)) • mqeBasis x 0 := by
  refine ((eq_lorentzGrad_iff mQuasiEinsteinCounterexampleMetric mqeTimeCoord x _).2
    fun v ↦ ?_).symm
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  have hd : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) mqeTimeCoord x v = (v : Fin 4 → ℝ) 0 := by
    have hcomp := mvfderiv_mqeOpen4_comp_val (p0.differentiableAt (x := x.1)) v
    exact hcomp.trans (congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L v) p0.hasFDerivAt.fderiv)
  rw [mQuasiEinsteinCounterexampleMetric_apply, hd, mqeBilin_smul_mqeBasis_zero_left]
  have hexp : Real.exp (x.1 1) * Real.exp (-x.1 1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (v : Fin 4 → ℝ) 0 * hexp

/-- Unit timelike four-velocity `ρ(x) = e^{-x₁ / 2} ∂₀` on `mqeOpen4`. -/
def mQuasiEinsteinCounterexampleVelocity (x : mqeOpen4) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (-Real.exp ((1 / 2 : ℝ) * x.1 1)) •
    lorentzGrad mQuasiEinsteinCounterexampleMetric mqeTimeCoord x

lemma mQuasiEinsteinCounterexampleVelocity_eq (x : mqeOpen4) :
    mQuasiEinsteinCounterexampleVelocity x =
      Real.exp (-(1 / 2 : ℝ) * x.1 1) • mqeBasis x 0 := by
  rw [mQuasiEinsteinCounterexampleVelocity, lorentzGrad_mqeTimeCoord, smul_smul]
  refine congrArg (· • mqeBasis x 0) ?_
  calc
    (-Real.exp ((1 / 2 : ℝ) * x.1 1)) * (-Real.exp (-x.1 1)) =
        Real.exp ((1 / 2 : ℝ) * x.1 1 + (-x.1 1)) := by
      rw [neg_mul_neg, ← Real.exp_add]
    _ = Real.exp (-(1 / 2 : ℝ) * x.1 1) := by ring_nf

private lemma contMDiff_mQuasiEinsteinCounterexampleVelocity :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
      (T% mQuasiEinsteinCounterexampleVelocity) := by
  have hf : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : mqeOpen4 ↦ -Real.exp ((1 / 2 : ℝ) * x.1 1)) := by
    have h1 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ ↦ -Real.exp ((1 / 2 : ℝ) * z 1)) :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff).exp.neg
    exact h1.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := mqeOpen4))
  exact hf.smul_section
    (contMDiff_lorentzGrad mQuasiEinsteinCounterexampleMetric contMDiff_mqeTimeCoord)

private lemma mQuasiEinsteinCounterexampleVelocity_unit_timelike (x : mqeOpen4) :
    mQuasiEinsteinCounterexampleMetric x
      (mQuasiEinsteinCounterexampleVelocity x) (mQuasiEinsteinCounterexampleVelocity x) = -1 := by
  rw [mQuasiEinsteinCounterexampleVelocity_eq, mQuasiEinsteinCounterexampleMetric_apply,
    mqeBilin_smul_mqeBasis_zero_left]
  have hv0 : (Real.exp (-(1 / 2 : ℝ) * x.1 1) • mqeBasis x 0 : Fin 4 → ℝ) 0 =
      Real.exp (-(1 / 2 : ℝ) * x.1 1) := by
    change (Real.exp (-(1 / 2 : ℝ) * x.1 1) • Pi.basisFun ℝ (Fin 4) 0) 0 = _
    simp
  rw [hv0]
  have hexp : Real.exp (x.1 1) *
      Real.exp (-(1 / 2 : ℝ) * x.1 1) * Real.exp (-(1 / 2 : ℝ) * x.1 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : x.1 1 + -(1 / 2 : ℝ) * x.1 1 + -(1 / 2 : ℝ) * x.1 1 = 0 := by ring
    rw [h0, Real.exp_zero]
  linarith

/-- Non-constant `ρ`-invariant spatial soliton potential `ψ(x) = -(5 / 6) x₁` on `mqeOpen4`. -/
def mQuasiEinsteinCounterexamplePotential (x : mqeOpen4) : ℝ := -(5 / 6 : ℝ) * x.1 1

private lemma contMDiff_mQuasiEinsteinCounterexamplePotential :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ mQuasiEinsteinCounterexamplePotential := by
  have h1 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ ↦ -(5 / 6 : ℝ) * z 1) :=
    contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  exact h1.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := mqeOpen4))

private lemma hasFDerivAt_const_mul_exp_coord1 (c a : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun z : Fin 4 → ℝ ↦ c * Real.exp (a * z 1))
      ((c * a * Real.exp (a * x 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) x := by
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  have h := ((p1.hasFDerivAt (x := x)).const_mul a).exp.const_mul c
  refine h.congr_fderiv ?_
  ext v
  dsimp only [p1]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma fderiv_mqeDiag (x : Fin 4 → ℝ) (p r : Fin 4) :
    fderiv ℝ (fun z : Fin 4 → ℝ ↦ mqeDiag z p) x (Pi.basisFun ℝ (Fin 4) r) =
      if r = 1 then mqeExpRate p * mqeDiag x p else 0 := by
  fin_cases p
  · dsimp only [Fin.zero_eta]
    have hfun : (fun z : Fin 4 → ℝ ↦ mqeDiag z 0) =
        fun z ↦ (-1 : ℝ) * Real.exp (1 * z 1) := funext fun z ↦ by simp [mqeDiag]
    rw [hfun, (hasFDerivAt_const_mul_exp_coord1 (-1) 1 x).fderiv]
    fin_cases r
    · simp
    · simp [mqeExpRate, mqeDiag]
    · simp
    · simp
  · dsimp only [Fin.mk_one]
    have hfun : (fun z : Fin 4 → ℝ ↦ mqeDiag z 1) =
        fun z ↦ (1 : ℝ) * Real.exp (2 * z 1) := funext fun z ↦ by simp [mqeDiag]
    rw [hfun, (hasFDerivAt_const_mul_exp_coord1 1 2 x).fderiv]
    fin_cases r
    · simp
    · simp [mqeExpRate, mqeDiag]
    · simp
    · simp
  · change fderiv ℝ (fun z : Fin 4 → ℝ ↦ mqeDiag z 2) x (Pi.basisFun ℝ (Fin 4) r) =
      if r = 1 then mqeExpRate 2 * mqeDiag x 2 else 0
    have hfun : (fun z : Fin 4 → ℝ ↦ mqeDiag z 2) =
        fun z ↦ (1 : ℝ) * Real.exp (-(1 / 3 : ℝ) * z 1) := funext fun z ↦ by simp [mqeDiag]
    rw [hfun, (hasFDerivAt_const_mul_exp_coord1 1 (-(1 / 3 : ℝ)) x).fderiv]
    fin_cases r
    · simp
    · simp [mqeExpRate, mqeDiag]
    · simp
    · simp
  · change fderiv ℝ (fun z : Fin 4 → ℝ ↦ mqeDiag z 3) x (Pi.basisFun ℝ (Fin 4) r) =
      if r = 1 then mqeExpRate 3 * mqeDiag x 3 else 0
    have hfun : (fun z : Fin 4 → ℝ ↦ mqeDiag z 3) =
        fun z ↦ (1 : ℝ) * Real.exp (-(1 / 3 : ℝ) * z 1) := funext fun z ↦ by simp [mqeDiag]
    rw [hfun, (hasFDerivAt_const_mul_exp_coord1 1 (-(1 / 3 : ℝ)) x).fderiv]
    fin_cases r
    · simp
    · simp [mqeExpRate, mqeDiag]
    · simp
    · simp

private lemma fderiv_mqeBilin_basis (x : Fin 4 → ℝ) (r p q : Fin 4) :
    fderiv ℝ (fun z : Fin 4 → ℝ ↦ mqeBilin z (Pi.basisFun ℝ (Fin 4) p)
        (Pi.basisFun ℝ (Fin 4) q)) x (Pi.basisFun ℝ (Fin 4) r) =
      if r = 1 ∧ p = q then mqeExpRate p * mqeDiag x p else 0 := by
  by_cases hpq : p = q
  · subst hpq
    have hfun : (fun z : Fin 4 → ℝ ↦ mqeBilin z (Pi.basisFun ℝ (Fin 4) p)
        (Pi.basisFun ℝ (Fin 4) p)) = fun z ↦ mqeDiag z p :=
      funext fun z ↦ by simpa using mqeBilin_basis z p p
    rw [hfun, fderiv_mqeDiag]
    simp
  · have hfun : (fun z : Fin 4 → ℝ ↦ mqeBilin z (Pi.basisFun ℝ (Fin 4) p)
        (Pi.basisFun ℝ (Fin 4) q)) = Function.const _ (0 : ℝ) :=
      funext fun z ↦ by simpa [hpq] using mqeBilin_basis z p q
    rw [hfun, fderiv_const]
    simp [hpq]

private lemma fderiv2_mqeBilin_basis (x : Fin 4 → ℝ) (s r p q : Fin 4) :
    fderiv ℝ (fun z : Fin 4 → ℝ ↦ fderiv ℝ (fun z' ↦ mqeBilin z'
        (Pi.basisFun ℝ (Fin 4) p) (Pi.basisFun ℝ (Fin 4) q)) z (Pi.basisFun ℝ (Fin 4) r))
        x (Pi.basisFun ℝ (Fin 4) s) =
      if s = 1 ∧ r = 1 ∧ p = q then (mqeExpRate p) ^ 2 * mqeDiag x p else 0 := by
  have hfun1 : (fun z : Fin 4 → ℝ ↦ fderiv ℝ (fun z' ↦ mqeBilin z'
      (Pi.basisFun ℝ (Fin 4) p) (Pi.basisFun ℝ (Fin 4) q)) z (Pi.basisFun ℝ (Fin 4) r)) =
      fun z ↦ if r = 1 ∧ p = q then mqeExpRate p * mqeDiag z p else 0 :=
    funext fun z ↦ fderiv_mqeBilin_basis z r p q
  rw [hfun1]
  by_cases hrpq : r = 1 ∧ p = q
  · have hfun2 : (fun z : Fin 4 → ℝ ↦
        if r = 1 ∧ p = q then mqeExpRate p * mqeDiag z p else 0) =
        fun z ↦ mqeExpRate p * mqeDiag z p := funext fun z ↦ by simp [hrpq]
    rw [hfun2, fderiv_const_mul (by
      fin_cases p
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
          (x := x)).exp.neg
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
          (x := x)).const_mul 2).exp
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
          (x := x)).const_mul (-(1 / 3 : ℝ))).exp
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
          (x := x)).const_mul (-(1 / 3 : ℝ))).exp)]
    rw [smul_apply, smul_eq_mul, fderiv_mqeDiag]
    by_cases hs : s = 1
    · simp only [hs, hrpq, and_self, ↓reduceIte]
      ring
    · simp [hs]
  · have hfun2 : (fun z : Fin 4 → ℝ ↦
        if r = 1 ∧ p = q then mqeExpRate p * mqeDiag z p else 0) = Function.const _ (0 : ℝ) :=
      funext fun z ↦ by simp [hrpq]
    rw [hfun2, fderiv_const]
    simp [hrpq]

private def mqeDG (x : Fin 4 → ℝ) (r p q : Fin 4) : ℝ :=
  if r = 1 ∧ p = q then mqeExpRate p * mqeDiag x p else 0

private def mqeDDG (x : Fin 4 → ℝ) (s r p q : Fin 4) : ℝ :=
  if s = 1 ∧ r = 1 ∧ p = q then (mqeExpRate p) ^ 2 * mqeDiag x p else 0

private lemma christoffelOfJet_mqe (x : Fin 4 → ℝ) (i j k : Fin 4) :
    christoffelOfJet (Matrix.diagonal (mqeDiag x)) (mqeDG x) i j k =
      2⁻¹ * (mqeDiag x k)⁻¹ * (mqeDG x i j k + mqeDG x j i k - mqeDG x k i j) := by
  have hinv : (Matrix.diagonal (mqeDiag x))⁻¹ = Matrix.diagonal (fun p ↦ (mqeDiag x p)⁻¹) := by
    rw [← toMatrix₂_mqeBilin, inv_toMatrix₂_mqeBilin]
  rw [christoffelOfJet_def, hinv, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq, mul_assoc]
  · intro l _ hlk
    rw [Matrix.diagonal_apply_ne _ hlk.symm, zero_mul]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma christoffelDerivOfJet_mqe (x : Fin 4 → ℝ) (m i j k : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal (mqeDiag x)) (mqeDG x) (mqeDDG x) m i j k =
      (mqeDiag x k)⁻¹ * (2⁻¹ * (mqeDDG x m i j k + mqeDDG x m j i k - mqeDDG x m k i j) -
        mqeDG x m k k * christoffelOfJet (Matrix.diagonal (mqeDiag x)) (mqeDG x) i j k) := by
  have hinv : (Matrix.diagonal (mqeDiag x))⁻¹ = Matrix.diagonal (fun p ↦ (mqeDiag x p)⁻¹) := by
    rw [← toMatrix₂_mqeBilin, inv_toMatrix₂_mqeBilin]
  have hsum : ∑ q : Fin 4, mqeDG x m q k *
      christoffelOfJet (Matrix.diagonal (mqeDiag x)) (mqeDG x) i j q =
      mqeDG x m k k * christoffelOfJet (Matrix.diagonal (mqeDiag x)) (mqeDG x) i j k := by
    rw [Finset.sum_eq_single k]
    · intro q _ hqk
      have h0 : mqeDG x m q k = 0 := by simp [mqeDG, hqk]
      rw [h0, zero_mul]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [christoffelDerivOfJet_def, hinv, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq, hsum]
  · intro l _ hlk
    rw [Matrix.diagonal_apply_ne _ hlk.symm, zero_mul]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma inv_mul_mqeDiag (x : Fin 4 → ℝ) (i : Fin 4) :
    (mqeDiag x i)⁻¹ * mqeDiag x i = 1 :=
  inv_mul_cancel₀ (mqeDiag_ne_zero x i)

private lemma mqeDiag_eq_pow_exp_third (x : Fin 4 → ℝ) (k : Fin 4) :
    mqeDiag x k =
      ![-Real.exp ((1 / 3 : ℝ) * x 1) ^ 3, Real.exp ((1 / 3 : ℝ) * x 1) ^ 6,
        (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹, (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹] k := by
  fin_cases k
  · simp only [mqeDiag, Fin.zero_eta, Matrix.cons_val_zero, ← Real.exp_nat_mul]
    ring_nf
  · simp only [mqeDiag, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ← Real.exp_nat_mul]
    ring_nf
  · change mqeDiag x 2 =
      ![-Real.exp ((1 / 3 : ℝ) * x 1) ^ 3, Real.exp ((1 / 3 : ℝ) * x 1) ^ 6,
        (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹, (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹] 2
    simp only [mqeDiag, Fin.isValue, Matrix.cons_val, ← Real.exp_neg]
    ring_nf
  · change mqeDiag x 3 =
      ![-Real.exp ((1 / 3 : ℝ) * x 1) ^ 3, Real.exp ((1 / 3 : ℝ) * x 1) ^ 6,
        (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹, (Real.exp ((1 / 3 : ℝ) * x 1))⁻¹] 3
    simp only [mqeDiag, Fin.isValue, Matrix.cons_val, ← Real.exp_neg]
    ring_nf

private lemma exp_neg_coord1_eq_pow_exp_third (x : Fin 4 → ℝ) :
    Real.exp (-x 1) = (Real.exp ((1 / 3 : ℝ) * x 1) ^ 3)⁻¹ := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  ring_nf

private lemma ricciTensor_mQuasiEinsteinCounterexampleMetric_basis (x : mqeOpen4) (i j : Fin 4) :
    mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x
        (mqeBasis x i) (mqeBasis x j) =
      if i = j then
        if i = 0 then -(5 / 12 : ℝ) * Real.exp (-x.1 1)
        else -(5 / 36 : ℝ) * mqeDiag x.1 i * (mqeDiag x.1 1)⁻¹
      else 0 := by
  let b := Pi.basisFun ℝ (Fin 4)
  have hjet := ContMDiffNondegenerateMetric.ofOpens_ricciTensor_apply_basis mqeOpen4 mqeBilin
    contDiff_mqeBilin.contDiffOn (fun z _ ↦ isSymm_mqeBilin z)
    (fun z _ ↦ nondegenerate_mqeBilin z) b x i j
  refine (show mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x
      (mqeBasis x i) (mqeBasis x j) = _ from hjet).trans ?_
  have hdg : (fun r p q ↦ fderiv ℝ (fun z ↦ mqeBilin z (b p) (b q)) x.1 (b r)) = mqeDG x.1 :=
    funext fun r ↦ funext fun p ↦ funext fun q ↦ fderiv_mqeBilin_basis x.1 r p q
  have hddg : (fun s r p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
      mqeBilin z' (b p) (b q)) z (b r)) x.1 (b s)) = mqeDDG x.1 :=
    funext fun s ↦ funext fun r ↦ funext fun p ↦ funext fun q ↦ fderiv2_mqeBilin_basis x.1 s r p q
  rw [toMatrix₂_mqeBilin, hdg, hddg]
  simp_rw [riemannOfJet_def, christoffelDerivOfJet_mqe, christoffelOfJet_mqe, Fin.sum_univ_four]
  have hu : Real.exp ((1 / 3 : ℝ) * x.1 1) ≠ 0 := Real.exp_ne_zero _
  fin_cases i
  · fin_cases j
    · simp [mqeDG, mqeDDG, mqeExpRate, mqeDiag_eq_pow_exp_third, exp_neg_coord1_eq_pow_exp_third]
      field_simp [hu]
      ring
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
  · fin_cases j
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
      field_simp [hu]
      ring
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
  · fin_cases j
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
      field_simp [hu]
      ring
    · simp [mqeDG, mqeDDG]
  · fin_cases j
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG]
    · simp [mqeDG, mqeDDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
      field_simp [hu]
      ring

private lemma scalarCurvature_mQuasiEinsteinCounterexampleMetric (x : mqeOpen4) :
    mQuasiEinsteinCounterexampleMetric.scalarCurvature
      mQuasiEinsteinCounterexampleMetric.leviCivitaConnection x = 0 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def]
  have hd : ∀ i j, mQuasiEinsteinCounterexampleMetric x (mqeBasis x i)
      ((mqeDiag x.1 j)⁻¹ • mqeBasis x j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [map_smul, smul_eq_mul, mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
    by_cases hij : i = j
    · subst hij
      simpa using inv_mul_mqeDiag x.1 i
    · simp [hij]
  rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual
    (mQuasiEinsteinCounterexampleMetric.symm x)
    (mQuasiEinsteinCounterexampleMetric.nondegenerate x) _ (mqeBasis x)
    (fun j ↦ (mqeDiag x.1 j)⁻¹ • mqeBasis x j) hd]
  have hterm : ∀ i : Fin 4,
      mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x (mqeBasis x i)
        ((mqeDiag x.1 i)⁻¹ • mqeBasis x i) =
        (mqeDiag x.1 i)⁻¹ *
          mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x
            (mqeBasis x i) (mqeBasis x i) :=
    fun i ↦ by rw [map_smul, smul_eq_mul]
  simp_rw [hterm, ricciTensor_mQuasiEinsteinCounterexampleMetric_basis]
  rw [Fin.sum_univ_four]
  have hu : Real.exp ((1 / 3 : ℝ) * x.1 1) ≠ 0 := Real.exp_ne_zero _
  simp only [mqeDiag_eq_pow_exp_third, exp_neg_coord1_eq_pow_exp_third,
    Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hu]
  ring

private lemma hessian_mQuasiEinsteinCounterexamplePotential_basis (x : mqeOpen4) (i j : Fin 4) :
    mQuasiEinsteinCounterexampleMetric.hessian mQuasiEinsteinCounterexamplePotential x
        (mqeBasis x i) (mqeBasis x j) =
      (5 / 6 : ℝ) * christoffelOfJet (Matrix.diagonal (mqeDiag x.1)) (mqeDG x.1) i j 1 := by
  let b := Pi.basisFun ℝ (Fin 4)
  obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
    (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) ∞ (mqeBasis x j)
  have hbridge : mQuasiEinsteinCounterexampleMetric.hessian mQuasiEinsteinCounterexamplePotential x
      (mqeBasis x i) (mqeBasis x j) =
      mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.hessianBilin
        mQuasiEinsteinCounterexamplePotential x (mqeBasis x i) (mqeBasis x j) := by
    rw [← hWx, mQuasiEinsteinCounterexampleMetric.hessian_apply_eq_mvfderiv_sub
        contMDiff_mQuasiEinsteinCounterexamplePotential
        (fun y ↦ mqeBasis y i) ((hW x).mdifferentiableAt (by simp)),
      ← mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.hessianBilin_apply_eq
        (contMDiff_mQuasiEinsteinCounterexamplePotential.of_le (by simp)) x (mqeBasis x i) hW]
  let φ : (Fin 4 → ℝ) → ℝ := fun z ↦ -(5 / 6 : ℝ) * z 1
  have hφ_c2 : ContDiff ℝ 2 φ :=
    contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  have hdf : ∀ z : Fin 4 → ℝ,
      fderiv ℝ φ z = (-(5 / 6 : ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 := fun z ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
      (x := z)).const_mul (-(5 / 6 : ℝ))).fderiv
  have hdd : fderiv ℝ (fun z ↦ fderiv ℝ φ z (b j)) x.1 (b i) = 0 := by
    have hconst : (fun z : Fin 4 → ℝ ↦ fderiv ℝ φ z (b j)) =
        Function.const _ ((-(5 / 6 : ℝ)) * (b j 1)) := by
      ext z
      simp [hdf z]
    rw [hconst, fderiv_const, Pi.zero_apply, zero_apply]
  have hdg : (fun r p q ↦ fderiv ℝ (fun z ↦ mqeBilin z (b p) (b q)) x.1 (b r)) = mqeDG x.1 :=
    funext fun r ↦ funext fun p ↦ funext fun q ↦ fderiv_mqeBilin_basis x.1 r p q
  have hjet := ContMDiffNondegenerateMetric.ofOpens_hessianBilin_apply_basis mqeOpen4 mqeBilin
    contDiff_mqeBilin.contDiffOn (fun z _ ↦ isSymm_mqeBilin z)
    (fun z _ ↦ nondegenerate_mqeBilin z) b x hφ_c2.contDiffOn i j
  refine hbridge.trans ((show mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.hessianBilin
      mQuasiEinsteinCounterexamplePotential x (mqeBasis x i) (mqeBasis x j) = _ from hjet).trans ?_)
  rw [toMatrix₂_mqeBilin, hdg, hdd, zero_sub, Finset.sum_eq_single 1]
  · rw [hdf x.1]
    simp only [b, smul_apply, ContinuousLinearMap.proj_apply, Pi.basisFun_apply,
      Pi.single_eq_same, smul_eq_mul]
    ring
  · intro k _ hk1
    rw [hdf x.1]
    simp [b, Pi.single_eq_of_ne hk1.symm]
  · intro h1
    exact False.elim (h1 (Finset.mem_univ 1))

private lemma mvfderiv_mQuasiEinsteinCounterexamplePotential (x : mqeOpen4)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) mQuasiEinsteinCounterexamplePotential x v = -(5 / 6 : ℝ) * v 1 := by
  let φ : (Fin 4 → ℝ) → ℝ := fun z ↦ -(5 / 6 : ℝ) * z 1
  have hdiff : DifferentiableAt ℝ φ x.1 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
      (x := x.1)).const_mul (-(5 / 6 : ℝ))
  have hf : fderiv ℝ φ x.1 =
      (-(5 / 6 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
      (x := x.1)).const_mul (-(5 / 6 : ℝ))).fderiv
  have hcomp := mvfderiv_mqeOpen4_comp_val hdiff v
  exact hcomp.trans ((congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L v) hf).trans rfl)

private lemma isGradientMQuasiEinsteinSoliton_counterexample :
    mQuasiEinsteinCounterexampleMetric.IsGradientMQuasiEinsteinSoliton
      mQuasiEinsteinCounterexamplePotential 1 0 := by
  rw [mQuasiEinsteinCounterexampleMetric.isGradientMQuasiEinsteinSoliton_iff]
  refine ⟨contMDiff_mQuasiEinsteinCounterexamplePotential, one_ne_zero, fun x u v ↦ ?_⟩
  let B_lhs : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
    LinearMap.mk₂ ℝ
      (fun w₁ w₂ ↦
        mQuasiEinsteinCounterexampleMetric.hessian mQuasiEinsteinCounterexamplePotential x w₁ w₂ +
          mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x w₁ w₂ -
          1 / (1 : ℝ) * mvfderiv 𝓘(ℝ, Fin 4 → ℝ) mQuasiEinsteinCounterexamplePotential x w₁ *
            mvfderiv 𝓘(ℝ, Fin 4 → ℝ) mQuasiEinsteinCounterexamplePotential x w₂)
      (fun w₁ w₂ w₃ ↦ by
        simp only [map_add, LinearMap.add_apply]
        ring)
      (fun c w₁ w₂ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring)
      (fun w₁ w₂ w₃ ↦ by
        simp only [map_add]
        ring)
      (fun c w₁ w₂ ↦ by
        simp only [map_smul, smul_eq_mul]
        ring)
  have hbasis : ∀ i j : Fin 4, B_lhs (mqeBasis x i) (mqeBasis x j) = 0 := fun i j ↦ by
    dsimp only [B_lhs, LinearMap.mk₂_apply]
    rw [hessian_mQuasiEinsteinCounterexamplePotential_basis,
      ricciTensor_mQuasiEinsteinCounterexampleMetric_basis,
      mvfderiv_mQuasiEinsteinCounterexamplePotential,
      mvfderiv_mQuasiEinsteinCounterexamplePotential,
      mqeBasis_coord, mqeBasis_coord, christoffelOfJet_mqe]
    have hu : Real.exp ((1 / 3 : ℝ) * x.1 1) ≠ 0 := Real.exp_ne_zero _
    fin_cases i
    · fin_cases j
      · simp [mqeDG, mqeExpRate, mqeDiag_eq_pow_exp_third, exp_neg_coord1_eq_pow_exp_third]
        field_simp [hu]
        ring
      · simp [mqeDG]
      · simp [mqeDG]
      · simp [mqeDG]
    · fin_cases j
      · simp [mqeDG]
      · simp [mqeDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
        field_simp [hu]
        ring
      · simp [mqeDG]
      · simp [mqeDG]
    · fin_cases j
      · simp [mqeDG]
      · simp [mqeDG]
      · simp [mqeDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
        field_simp [hu]
        ring
      · simp [mqeDG]
    · fin_cases j
      · simp [mqeDG]
      · simp [mqeDG]
      · simp [mqeDG]
      · simp [mqeDG, mqeExpRate, mqeDiag_eq_pow_exp_third]
        field_simp [hu]
        ring
  have hzero : B_lhs u v = 0 := by
    conv_lhs => rw [← (mqeBasis x).sum_repr u, ← (mqeBasis x).sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hbasis, smul_zero, Finset.sum_const_zero]
  dsimp only [B_lhs, LinearMap.mk₂_apply] at hzero
  linarith

private lemma perfectFluidForm_counterexample_basis (x : mqeOpen4) (i : Fin 4) :
    perfectFluidForm mQuasiEinsteinCounterexampleMetric mQuasiEinsteinCounterexampleVelocity x
        (mqeBasis x i) =
      if i = 0 then -Real.exp ((1 / 2 : ℝ) * x.1 1) else 0 := by
  rw [perfectFluidForm_apply, mQuasiEinsteinCounterexampleVelocity_eq,
    map_smul, smul_eq_mul, mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, mqeDiag, Matrix.cons_val_zero, mul_neg, ← Real.exp_add]
    refine congrArg Neg.neg (congrArg Real.exp ?_)
    ring
  · simp [hi]

/-- **Smooth four-dimensional counterexample to Theorem 7.1 in quadratic
Starobinsky `f(R) = R + R²` gravity**: on the preconnected four-dimensional spacetime `mqeOpen4`,
every hypothesis of Theorem 7.1 holds simultaneously (`IsPerfectFluidSpacetime`,
`ObeysFRGravity` with `f = starobinskyFR 1`, `R₀ = 0`, `f'(0) = 1 ≠ 0`, `f''(0) = 2 ≠ 0`,
`IsGradientMQuasiEinsteinSoliton ψ 1 0` with `m = 1 > 0`, `dα₂(ρ) = 0`, and `dψ(ρ) = 0`), yet
`p(x) + σ(x) = -(5 / 9) e^{-2 x₁} ≠ 0` everywhere (`¬ IsDarkMatterEra p σ`). -/
theorem not_theorem7_1_counterexample :
    let g := mQuasiEinsteinCounterexampleMetric
    let ρ := mQuasiEinsteinCounterexampleVelocity
    let ψ := mQuasiEinsteinCounterexamplePotential
    let f : ℝ → ℝ := starobinskyFR 1
    let p : mqeOpen4 → ℝ := fun x ↦ -(5 / 36 : ℝ) * Real.exp (-2 * x.1 1)
    let σ : mqeOpen4 → ℝ := fun x ↦ -(5 / 12 : ℝ) * Real.exp (-2 * x.1 1)
    IsPerfectFluidSpacetime g ρ p σ ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ x : mqeOpen4, g.scalarCurvature g.leviCivitaConnection x = 0) ∧
    0 < deriv f 0 ∧
    deriv f 0 ≠ 0 ∧
    deriv (deriv f) 0 ≠ 0 ∧
    0 < (1 : ℝ) ∧
    g.IsGradientMQuasiEinsteinSoliton ψ 1 0 ∧
    ¬ IsTrivialGradientEinsteinSoliton ψ ∧
    (∀ x : mqeOpen4, mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (frAlpha2 f 1 0 p) x (ρ x) = 0) ∧
    (∀ x : mqeOpen4, mvfderiv 𝓘(ℝ, Fin 4 → ℝ) ψ x (ρ x) = 0) ∧
    (∀ x : mqeOpen4, p x + σ x ≠ 0) ∧
    ¬ IsDarkMatterEra p σ := by
  dsimp only
  let g := mQuasiEinsteinCounterexampleMetric
  let ρ := mQuasiEinsteinCounterexampleVelocity
  let ψ := mQuasiEinsteinCounterexamplePotential
  let f : ℝ → ℝ := starobinskyFR 1
  let p : mqeOpen4 → ℝ := fun x ↦ -(5 / 36 : ℝ) * Real.exp (-2 * x.1 1)
  let σ : mqeOpen4 → ℝ := fun x ↦ -(5 / 12 : ℝ) * Real.exp (-2 * x.1 1)
  have hexp_smooth : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : mqeOpen4 ↦ Real.exp (-2 * x.1 1)) := by
    have h1 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ ↦ Real.exp (-2 * z 1)) :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff).exp
    exact h1.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := mqeOpen4))
  have hpf : IsPerfectFluidSpacetime g ρ p σ :=
    ⟨isLorentzianMetric_mQuasiEinsteinCounterexampleMetric,
      contMDiff_mQuasiEinsteinCounterexampleVelocity,
      mQuasiEinsteinCounterexampleVelocity_unit_timelike,
      contMDiff_const.mul hexp_smooth, contMDiff_const.mul hexp_smooth⟩
  have hf_R : (fun y : mqeOpen4 ↦
      deriv f (g.scalarCurvature g.leviCivitaConnection y)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by
      rw [scalarCurvature_mQuasiEinsteinCounterexampleMetric, deriv_starobinskyFR]
      norm_num
  have hfR : ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) := by
    rw [obeysFRGravity_iff]
    refine ⟨contDiff_starobinskyFR 1, one_ne_zero, fun x u v ↦ ?_⟩
    rw [hf_R]
    dsimp only [g, ρ, f]
    rw [scalarCurvature_mQuasiEinsteinCounterexampleMetric,
      mQuasiEinsteinCounterexampleMetric.dalembertian_const 1 x,
      mQuasiEinsteinCounterexampleMetric.hessian_const 1 x, starobinskyFR_apply]
    simp only [LinearMap.zero_apply]
    let D : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
      mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x -
        perfectFluidStressEnergy mQuasiEinsteinCounterexampleMetric
          mQuasiEinsteinCounterexampleVelocity p σ x
    have hD_basis : ∀ i j : Fin 4, D (mqeBasis x i) (mqeBasis x j) = 0 := fun i j ↦ by
      dsimp only [D, LinearMap.sub_apply]
      rw [ricciTensor_mQuasiEinsteinCounterexampleMetric_basis, perfectFluidStressEnergy_apply,
        perfectFluidForm_counterexample_basis, perfectFluidForm_counterexample_basis,
        mQuasiEinsteinCounterexampleMetric_apply, mqeBilin_mqeBasis]
      have hinv1 : (mqeDiag x.1 1)⁻¹ = Real.exp (-2 * x.1 1) := by
        simp [mqeDiag, ← Real.exp_neg]
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, p, σ, mqeDiag, Matrix.cons_val_zero]
          have hexp0 : Real.exp (-2 * x.1 1) * Real.exp (x.1 1) = Real.exp (-x.1 1) := by
            rw [← Real.exp_add]
            ring_nf
          have hexp_half : (-Real.exp ((1 / 2 : ℝ) * x.1 1)) *
              (-Real.exp ((1 / 2 : ℝ) * x.1 1)) = Real.exp (x.1 1) := by
            rw [neg_mul_neg, ← Real.exp_add]
            ring_nf
          rw [mul_assoc, hexp_half]
          linear_combination (5 / 12 : ℝ) * hexp0
        · simp only [↓reduceIte, hi0, p, σ, hinv1]
          ring
      · by_cases hi0 : i = 0
        · subst hi0
          simp [hij, Ne.symm hij]
        · simp [hij, hi0]
    have hD_uv : D u v = 0 := by
      conv_lhs => rw [← (mqeBasis x).sum_repr u, ← (mqeBasis x).sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        hD_basis, smul_zero, Finset.sum_const_zero]
    have hric_eq : mQuasiEinsteinCounterexampleMetric.leviCivitaConnection.ricciTensor x u v =
        perfectFluidStressEnergy mQuasiEinsteinCounterexampleMetric
          mQuasiEinsteinCounterexampleVelocity p σ x u v := sub_eq_zero.mp hD_uv
    rw [hric_eq, deriv_starobinskyFR]
    ring
  have hdψ : ∀ x : mqeOpen4, mvfderiv 𝓘(ℝ, Fin 4 → ℝ) ψ x (ρ x) = 0 := fun x ↦ by
    dsimp only [ψ, ρ]
    rw [mQuasiEinsteinCounterexampleVelocity_eq, map_smul,
      mvfderiv_mQuasiEinsteinCounterexamplePotential]
    simp
  have hdα₂ : ∀ x : mqeOpen4,
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (frAlpha2 f 1 0 p) x (ρ x) = 0 := fun x ↦ by
    let α₂_raw : (Fin 4 → ℝ) → ℝ := fun z ↦ -(5 / 36 : ℝ) * Real.exp (-2 * z 1)
    have hα₂_eq : frAlpha2 f 1 0 p = fun y : mqeOpen4 ↦ α₂_raw y.1 := funext fun y ↦ by
      dsimp only [f]
      rw [frAlpha2_apply, deriv_starobinskyFR, starobinskyFR_apply]
      dsimp only [p, α₂_raw]
      ring
    have hdiff : DifferentiableAt ℝ α₂_raw x.1 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
        (x := x.1)).const_mul (-2)).exp.const_mul (-(5 / 36 : ℝ))
    dsimp only [ρ]
    rw [hα₂_eq, mQuasiEinsteinCounterexampleVelocity_eq, map_smul, smul_eq_mul,
      mvfderiv_mqeOpen4_comp_val hdiff (mqeBasis x 0),
      (hasFDerivAt_const_mul_exp_coord1 (-(5 / 36 : ℝ)) (-2) x.1).fderiv]
    have hproj : ((-(5 / 36 : ℝ) * -2 * Real.exp (-2 * x.1 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) (mqeBasis x 0) = 0 := by
      change -(5 / 36 : ℝ) * -2 * Real.exp (-2 * x.1 1) * (mqeBasis x 0 : Fin 4 → ℝ) 1 = 0
      simp
    rw [hproj, mul_zero]
  have hnt : ¬ IsTrivialGradientEinsteinSoliton ψ :=
    not_isTrivialGradientEinsteinSoliton_of_ne (x := (⟨0, trivial⟩ : mqeOpen4))
      (y := ⟨Pi.single 1 1, trivial⟩) (by simp [ψ, mQuasiEinsteinCounterexamplePotential])
  have hne : ∀ x : mqeOpen4, p x + σ x ≠ 0 := fun x ↦ by
    dsimp only [p, σ]
    have hpos : 0 < Real.exp (-2 * x.1 1) := Real.exp_pos _
    linarith
  refine ⟨hpf, hfR, scalarCurvature_mQuasiEinsteinCounterexampleMetric,
    ?_, ?_, ?_, zero_lt_one,
    isGradientMQuasiEinsteinSoliton_counterexample, hnt, hdα₂, hdψ, hne,
    fun hdm ↦ hne ⟨0, trivial⟩ (hdm ⟨0, trivial⟩)⟩
  · rw [deriv_starobinskyFR]
    norm_num
  · rw [deriv_starobinskyFR]
    norm_num
  · rw [deriv_deriv_starobinskyFR]
    norm_num

/-- **Positive-pressure and positive-energy-density 4D counterexample to Theorem 7.1**: under
the quadratic `f(R) = -R + R²` model (`R₀ = 0`, `f'(0) = -1 ≠ 0`,
`f''(0) = 2 ≠ 0`), the same four-dimensional spacetime `(mqeOpen4, g, ρ, ψ)` satisfies `p(x) > 0`
and `σ(x) > 0` everywhere together with all hypotheses of Theorem 7.1, yet
`¬ IsDarkMatterEra p σ`. -/
theorem not_theorem7_1_positive_matter_counterexample :
    let g := mQuasiEinsteinCounterexampleMetric
    let ρ := mQuasiEinsteinCounterexampleVelocity
    let ψ := mQuasiEinsteinCounterexamplePotential
    let f : ℝ → ℝ := fun R ↦ -R + R ^ 2
    let p : mqeOpen4 → ℝ := fun x ↦ (5 / 36 : ℝ) * Real.exp (-2 * x.1 1)
    let σ : mqeOpen4 → ℝ := fun x ↦ (5 / 12 : ℝ) * Real.exp (-2 * x.1 1)
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ x : mqeOpen4, 0 < p x ∧ 0 < σ x) ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ x : mqeOpen4, g.scalarCurvature g.leviCivitaConnection x = 0) ∧
    deriv f 0 ≠ 0 ∧
    deriv (deriv f) 0 ≠ 0 ∧
    0 < (1 : ℝ) ∧
    g.IsGradientMQuasiEinsteinSoliton ψ 1 0 ∧
    (∀ x : mqeOpen4, mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (frAlpha2 f 1 0 p) x (ρ x) = 0) ∧
    (∀ x : mqeOpen4, mvfderiv 𝓘(ℝ, Fin 4 → ℝ) ψ x (ρ x) = 0) ∧
    ¬ IsDarkMatterEra p σ := by
  dsimp only
  obtain ⟨hpf0, hfR0, hR0, _, _, _, _, hsol, _, hdα₂0, hdψ, _, _⟩ :=
    not_theorem7_1_counterexample
  let g := mQuasiEinsteinCounterexampleMetric
  let ρ := mQuasiEinsteinCounterexampleVelocity
  let f : ℝ → ℝ := fun R ↦ -R + R ^ 2
  let p : mqeOpen4 → ℝ := fun x ↦ (5 / 36 : ℝ) * Real.exp (-2 * x.1 1)
  let σ : mqeOpen4 → ℝ := fun x ↦ (5 / 12 : ℝ) * Real.exp (-2 * x.1 1)
  have hdf : ∀ r : ℝ, deriv f r = -1 + 2 * r := fun r ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      convert (hasDerivAt_id' r).pow 2 using 1
      ring
    exact ((hasDerivAt_id' r).neg.add hpow).deriv
  have hddf0 : deriv (deriv f) 0 = 2 := by
    rw [funext hdf]
    have hd : HasDerivAt (fun r : ℝ ↦ -1 + 2 * r) 2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (-1 : ℝ)
    exact hd.deriv
  have hexp_smooth : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : mqeOpen4 ↦ Real.exp (-2 * x.1 1)) := by
    have h1 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ ↦ Real.exp (-2 * z 1)) :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff).exp
    exact h1.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := mqeOpen4))
  have hpf : IsPerfectFluidSpacetime g ρ p σ :=
    ⟨hpf0.isLorentzianMetric, hpf0.contMDiff_velocity, hpf0.unit_timelike,
      contMDiff_const.mul hexp_smooth, contMDiff_const.mul hexp_smooth⟩
  have hf_R : (fun y : mqeOpen4 ↦
      deriv f (g.scalarCurvature g.leviCivitaConnection y)) = fun _ ↦ (-1 : ℝ) :=
    funext fun y ↦ by
      rw [hR0 y, hdf 0]
      norm_num
  have hfR : ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) := by
    rw [obeysFRGravity_iff]
    refine ⟨contDiff_id.neg.add (contDiff_id.pow 2), one_ne_zero, fun x u v ↦ ?_⟩
    have h0 := hfR0.field_eq x u v
    have hR_star : (fun y : mqeOpen4 ↦
        deriv (starobinskyFR 1) (g.scalarCurvature g.leviCivitaConnection y)) =
        fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      rw [hR0 y, deriv_starobinskyFR]
      norm_num
    rw [hR_star, hR0 x, g.dalembertian_const 1 x, g.hessian_const 1 x,
      deriv_starobinskyFR, starobinskyFR_apply] at h0
    rw [hf_R, hR0 x, g.dalembertian_const (-1) x, g.hessian_const (-1) x, hdf 0]
    dsimp only [g, ρ, f, p, σ] at h0 ⊢
    simp only [LinearMap.zero_apply, perfectFluidStressEnergy_apply] at h0 ⊢
    linarith
  have hα₂_same : frAlpha2 f 1 0 p =
      frAlpha2 (starobinskyFR 1) 1 0 (fun x ↦ -(5 / 36 : ℝ) * Real.exp (-2 * x.1 1)) :=
    funext fun x ↦ by
      rw [frAlpha2_apply, frAlpha2_apply, hdf 0, deriv_starobinskyFR, starobinskyFR_apply]
      dsimp only [f, p]
      ring
  refine ⟨hpf, fun x ↦ ⟨by positivity, by positivity⟩, hfR, hR0, ?_, ?_, zero_lt_one,
    hsol, fun x ↦ ?_, hdψ, fun hdm ↦ ?_⟩
  · rw [hdf 0]
    norm_num
  · rw [hddf0]
    norm_num
  · rw [hα₂_same]
    exact hdα₂0 x
  · have h0 := hdm ⟨0, trivial⟩
    dsimp only [p, σ] at h0
    have hpos : 0 < Real.exp (-2 * ((0 : Fin 4 → ℝ) 1)) := Real.exp_pos _
    linarith

end Theorem71Counterexample

/-! ### 3. Curved Four-Dimensional de Sitter Section 7 Witnesses -/

section DeSitterSection7Witnesses

/-- `flatDeSitterMetric 3 1` admits a non-constant-potential gradient `1`-quasi-Einstein soliton
with `ψ = deSitterNegTimePotential` (`ψ(t, y) = -t`), `m = 1 > 0`, and `β = 4`. -/
theorem isGradientMQuasiEinsteinSoliton_flatDeSitterMetric_three_one_neg_time :
    (flatDeSitterMetric 3 1).IsGradientMQuasiEinsteinSoliton deSitterNegTimePotential 1 4 := by
  rw [(flatDeSitterMetric 3 1).isGradientMQuasiEinsteinSoliton_iff]
  refine ⟨contMDiff_deSitterNegTimePotential, one_ne_zero, fun q u v ↦ ?_⟩
  have hdu : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      deSitterNegTimePotential q u = deSitterTimeForm q u := by
    rw [← apply_lorentzGrad_apply (flatDeSitterMetric 3 1) deSitterNegTimePotential q u,
      lorentzGrad_deSitterNegTimePotential, (flatDeSitterMetric 3 1).apply_comm,
      ← deSitterTimeForm_apply]
  have hdv : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      deSitterNegTimePotential q v = deSitterTimeForm q v := by
    rw [← apply_lorentzGrad_apply (flatDeSitterMetric 3 1) deSitterNegTimePotential q v,
      lorentzGrad_deSitterNegTimePotential, (flatDeSitterMetric 3 1).apply_comm,
      ← deSitterTimeForm_apply]
  rw [ricciTensor_flatDeSitterMetric_three_one_apply, hessian_deSitterNegTimePotential, hdu, hdv]
  ring

/-- **Shared-carrier counterexample to the printed `-3 α₁ / m` coefficient in Eq. (7.9)**: on
four-dimensional flat-sliced de Sitter spacetime (`R₀ = 12`) obeying quadratic Starobinsky gravity
`f(R) = R + R²` (`f'(12) = 25`, `f''(12) = 2 ≠ 0`) with `p = -3`, `σ = 3 > 0`, and the
non-constant `1`-quasi-Einstein potential `ψ(t, y) = -t` (`m = 1`, `β = 4`), the printed Eq. (7.9)
left-hand side `(α₁ - α₂ + 3 β / m - 3 α₁ / m) dψ(ρ)` evaluates to `-9`, whereas the right-hand
side `3 dα₂(ρ) + α₁ div_∇(ρ)` evaluates to `0` (`-9 ≠ 0`). -/
theorem flatDeSitter_starobinsky_not_printed_eq7_9 :
    let g := flatDeSitterMetric 3 1
    let ρ := deSitterTimeVelocity
    let ψ := deSitterNegTimePotential
    let f := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    let q0 : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
    IsPerfectFluidSpacetime g ρ p σ ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ q, g.scalarCurvature g.leviCivitaConnection q = 12) ∧
    deriv f 12 ≠ 0 ∧
    deriv (deriv f) 12 ≠ 0 ∧
    g.IsGradientMQuasiEinsteinSoliton ψ 1 4 ∧
    (frAlpha1 f 1 12 p σ q0 - frAlpha2 f 1 12 p q0 +
        3 * (4 : ℝ) / 1 - 3 * frAlpha1 f 1 12 p σ q0 / 1) *
      mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ψ q0 (ρ q0) ≠
      3 * mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (frAlpha2 f 1 12 p) q0 (ρ q0) +
        frAlpha1 f 1 12 p σ q0 * divVec g.leviCivitaConnection ρ q0 := by
  dsimp only
  let q0 : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
  obtain ⟨hpf, hfR⟩ := obeysFRGravity_flatDeSitterMetric_three_one_starobinsky 1
  have hα₂_const : frAlpha2 (starobinskyFR 1) 1 12
      (fun _ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (-3 : ℝ)) =
      fun _ ↦ (3 : ℝ) := funext fun _ ↦ by
    rw [frAlpha2_apply, starobinskyFR_apply, deriv_starobinskyFR]
    norm_num
  have hdψ : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      deSitterNegTimePotential q0 (deSitterTimeVelocity q0) = -1 := by
    rw [← apply_lorentzGrad_apply (flatDeSitterMetric 3 1) deSitterNegTimePotential q0,
      lorentzGrad_deSitterNegTimePotential, flatDeSitterMetric_three_one_time_time]
  refine ⟨hpf, hfR, scalarCurvature_flatDeSitterMetric_three_one, ?_, ?_,
    isGradientMQuasiEinsteinSoliton_flatDeSitterMetric_three_one_neg_time, ?_⟩
  · rw [deriv_starobinskyFR]
    norm_num
  · rw [deriv_deriv_starobinskyFR]
    norm_num
  · have hα₁ : frAlpha1 (starobinskyFR 1) 1 12
        (fun _ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (-3 : ℝ))
        (fun _ ↦ 3) q0 = 0 := by
      rw [frAlpha1_apply]
      norm_num
    have hα₂_q0 : frAlpha2 (starobinskyFR 1) 1 12
        (fun _ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (-3 : ℝ)) q0 = 3 :=
      congrFun hα₂_const q0
    have hdα₂ : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (frAlpha2 (starobinskyFR 1) 1 12
          (fun _ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (-3 : ℝ))) q0
        (deSitterTimeVelocity q0) = 0 := by
      rw [hα₂_const, mvfderiv_const, zero_apply]
    rw [hα₁, hα₂_q0, hdψ, hdα₂]
    norm_num

/-- **Curved four-dimensional de Sitter joint witness with non-constant potential `ψ(t, y) = -t`,
non-vanishing Hessian `Hess_g ψ ≠ 0`, higher-order Starobinsky `f''(12) = 2 ≠ 0`, and proper
`β₁ = -1 ≠ 0`**: simultaneously inhabits a proper shrinking gradient `η`-Ricci soliton and a
non-trivial gradient `1`-quasi-Einstein soliton on `flatDeSitterMetric 3 1`. -/
theorem curvedDeSitter_starobinsky_nonconst_gradientSolitons_witness :
    let g := flatDeSitterMetric 3 1
    let ρ := deSitterTimeVelocity
    let ψ := deSitterNegTimePotential
    let f := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ q, 0 < σ q) ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ q, g.scalarCurvature g.leviCivitaConnection q = 12) ∧
    deriv f 12 ≠ 0 ∧
    deriv (deriv f) 12 ≠ 0 ∧
    ¬ IsTrivialGradientEinsteinSoliton ψ ∧
    (∀ q, g.hessian ψ q ≠ 0) ∧
    g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) (-1) (-4) ∧
    IsProperEtaRicciSoliton (-1) ∧
    IsShrinkingSoliton (-4) ∧
    g.IsGradientMQuasiEinsteinSoliton ψ 1 4 := by
  dsimp only
  obtain ⟨hpf, hfR⟩ := obeysFRGravity_flatDeSitterMetric_three_one_starobinsky 1
  have hsol_eta : (flatDeSitterMetric 3 1).IsGradientEtaRicciSoliton deSitterNegTimePotential
      (perfectFluidForm (flatDeSitterMetric 3 1) deSitterTimeVelocity) (-1) (-4) := by
    rw [← deSitterTimeForm_def]
    exact (isGradientEtaRicciSoliton_flatDeSitterMetric_three_one_neg_time_iff (-1) (-4)).2
      ⟨rfl, rfl⟩
  have hhess_ne : ∀ q, (flatDeSitterMetric 3 1).hessian deSitterNegTimePotential q ≠ 0 :=
    fun q h0 ↦ by
      have hv : (flatDeSitterMetric 3 1).hessian deSitterNegTimePotential q
          (deSitterSpatialFrame q 0) (deSitterSpatialFrame q 0) = 0 := by
        rw [h0]
        rfl
      rw [hessian_deSitterNegTimePotential, flatDeSitterMetric_three_one_spatial_spatial,
        deSitterTimeForm_spatial] at hv
      simp only [↓reduceIte, mul_zero, add_zero] at hv
      exact (Real.exp_pos _).ne' hv
  refine ⟨hpf, fun _ ↦ by norm_num, hfR, scalarCurvature_flatDeSitterMetric_three_one,
    ?_, ?_, not_isTrivialGradientEinsteinSoliton_deSitterNegTimePotential, hhess_ne, hsol_eta,
    ?_, ?_, isGradientMQuasiEinsteinSoliton_flatDeSitterMetric_three_one_neg_time⟩
  · rw [deriv_starobinskyFR]
    norm_num
  · rw [deriv_deriv_starobinskyFR]
    norm_num
  · rw [isProperEtaRicciSoliton_iff]
    norm_num
  · rw [isShrinkingSoliton_iff]
    norm_num

/-- **Curved four-dimensional de Sitter Starobinsky expanding-flow (`div_∇(∂_t) = 3 ≠ 0`) joint
witness for Theorems 5.1, 6.1, and trivial-potential Theorem 7.1**: on `flatDeSitterMetric 3 1`
(`R₀ = 12`) with quadratic Starobinsky gravity `f(R) = R + R²` (`f'(12) = 25 > 0`,
`f''(12) = 2 ≠ 0`), `p = -3`, and `σ = 3 > 0`, simultaneously inhabits the gradient `η`-Ricci,
gradient Einstein, and trivial-potential gradient `1`-quasi-Einstein soliton hypotheses in the dark
matter era (`p + σ = 0`). -/
theorem curvedDeSitter_starobinsky_expandingFlow_theorems_witness :
    let g := flatDeSitterMetric 3 1
    let ρ := deSitterTimeVelocity
    let ψ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let f := starobinskyFR 1
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    IsPerfectFluidSpacetime g ρ p σ ∧
    (∀ q, 0 < σ q) ∧
    ObeysFRGravity g f 1 (perfectFluidStressEnergy g ρ p σ) ∧
    (∀ q, g.scalarCurvature g.leviCivitaConnection q = 12) ∧
    deriv f 12 ≠ 0 ∧
    deriv (deriv f) 12 ≠ 0 ∧
    (∀ q, mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (frAlpha2 f 1 12 p) q (ρ q) = 0) ∧
    (∀ q, mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ψ q (ρ q) = 0) ∧
    (∀ q, divVec g.leviCivitaConnection ρ q ≠ 0) ∧
    g.IsGradientEtaRicciSoliton ψ (perfectFluidForm g ρ) 0 (-3) ∧
    g.IsGradientEinsteinSoliton ψ 3 ∧
    IsExpandingSoliton 3 ∧
    g.IsGradientMQuasiEinsteinSoliton ψ 1 3 ∧
    IsDarkMatterEra p σ := by
  dsimp only
  obtain ⟨hpf, hfR⟩ := obeysFRGravity_flatDeSitterMetric_three_one_starobinsky 1
  have hα₂_const : frAlpha2 (starobinskyFR 1) 1 12
      (fun _ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (-3 : ℝ)) =
      fun _ ↦ (3 : ℝ) := funext fun _ ↦ by
    rw [frAlpha2_apply, starobinskyFR_apply, deriv_starobinskyFR]
    norm_num
  have hdiv : ∀ q, divVec (flatDeSitterMetric 3 1).leviCivitaConnection
      deSitterTimeVelocity q ≠ 0 := fun q ↦ by
    rw [deSitterTimeVelocity_def, divVec_grwUnitTimeField_flatDeSitterMetric_three_one]
    norm_num
  have hsol_eta : (flatDeSitterMetric 3 1).IsGradientEtaRicciSoliton (fun _ ↦ 0)
      (perfectFluidForm (flatDeSitterMetric 3 1) deSitterTimeVelocity) 0 (-3) := by
    rw [(flatDeSitterMetric 3 1).isGradientEtaRicciSoliton_iff]
    refine ⟨contMDiff_const, fun q u v ↦ ?_⟩
    rw [(flatDeSitterMetric 3 1).hessian_const 0 q, ricciTensor_flatDeSitterMetric_three_one_apply]
    simp only [LinearMap.zero_apply]
    ring
  have hsol_ein : (flatDeSitterMetric 3 1).IsGradientEinsteinSoliton (fun _ ↦ 0) 3 := by
    rw [(flatDeSitterMetric 3 1).isGradientEinsteinSoliton_iff]
    refine ⟨contMDiff_const, fun q u v ↦ ?_⟩
    rw [(flatDeSitterMetric 3 1).hessian_const 0 q, ricciTensor_flatDeSitterMetric_three_one_apply,
      scalarCurvature_flatDeSitterMetric_three_one]
    simp only [LinearMap.zero_apply]
    ring
  have hsol_mqe : (flatDeSitterMetric 3 1).IsGradientMQuasiEinsteinSoliton (fun _ ↦ 0) 1 3 := by
    rw [(flatDeSitterMetric 3 1).isGradientMQuasiEinsteinSoliton_iff]
    refine ⟨contMDiff_const, one_ne_zero, fun q u v ↦ ?_⟩
    rw [(flatDeSitterMetric 3 1).hessian_const 0 q, ricciTensor_flatDeSitterMetric_three_one_apply,
      mvfderiv_const]
    simp only [LinearMap.zero_apply, zero_apply]
    ring
  refine ⟨hpf, fun _ ↦ by norm_num, hfR, scalarCurvature_flatDeSitterMetric_three_one,
    ?_, ?_, fun q ↦ by rw [hα₂_const, mvfderiv_const, zero_apply],
    fun q ↦ by rw [mvfderiv_const, zero_apply],
    hdiv, hsol_eta, hsol_ein, ?_, hsol_mqe, fun _ ↦ by norm_num⟩
  · rw [deriv_starobinskyFR]
    norm_num
  · rw [deriv_deriv_starobinskyFR]
    norm_num
  · rw [isExpandingSoliton_iff]
    norm_num

end DeSitterSection7Witnesses

end Papers.arxiv_2202_03254
