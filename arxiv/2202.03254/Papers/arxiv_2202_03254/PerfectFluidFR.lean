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

public import PaperLib.Geometry.PseudoRiemannian.Soliton

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Perfect Fluid Spacetimes Obeying $f(\mathcal{R})$-Gravity, Functional Models, and Vorticity

Foundational carriers, higher-order $f(\mathcal{R})$ functional models, field equations,
constant-scalar-curvature Ricci decompositions and biconditional characterizations, barotropic
equation-of-state eras ($\omega = p / \sigma$), kinematic vorticity $2$-forms, and four-dimensional
Minkowski comoving witnesses for Krishnendu De, Young Jin Suh, and Uday Chand De, *Characterizations
of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with different gradient
solitons* (`arXiv:2202.03254v2`, Sections 1 and 3, plus Eq. (4.3)).

## Main declarations

- `Papers.arxiv_2202_03254.finrank_eq_four_of_isLorentzianMetric`,
  `Papers.arxiv_2202_03254.IsProperEtaRicciSoliton`,
  `Papers.arxiv_2202_03254.IsTrivialGradientEinsteinSoliton`: four-dimensional spacetime dimension
  from Lorentzian signature `(3, 1)`, proper `η`-Ricci soliton parameter predicate, and trivial
  (constant-potential) gradient soliton predicate.
- `Papers.arxiv_2202_03254.starobinskyFR`, `Papers.arxiv_2202_03254.powerLawFR`,
  `Papers.arxiv_2202_03254.expFR`: Starobinsky quadratic $f(\mathcal{R}) = \mathcal{R} + \alpha
  \mathcal{R}^2$, polynomial perturbation $\mathcal{R} + c \mathcal{R}^n$, and exponential
  $\mathcal{R} + \alpha e^{\beta \mathcal{R}}$ models with smooth first and non-vanishing second
  derivatives $f''(\mathcal{R}) \neq 0$.
- `Papers.arxiv_2202_03254.perfectFluidForm`,
  `Papers.arxiv_2202_03254.perfectFluidStressEnergy`,
  `Papers.arxiv_2202_03254.metricTrace_perfectFluidStressEnergy`,
  `Papers.arxiv_2202_03254.IsPerfectFluidSpacetime`: velocity $1$-form `B_x(u) = g_x(u, ρ_x)`,
  stress-energy bilinear form `T = (σ + p) B ⊗ B + p g`, its 4D Lorentzian trace `3 p - σ`, and
  smooth four-dimensional perfect fluid spacetimes.
- `Papers.arxiv_2202_03254.ObeysEinsteinFieldEquation`,
  `Papers.arxiv_2202_03254.ObeysFRGravity`,
  `Papers.arxiv_2202_03254.obeysFRGravity_id_iff_obeysEinsteinFieldEquation`,
  `Papers.arxiv_2202_03254.frEffectiveStressEnergy`,
  `Papers.arxiv_2202_03254.frEffectivePressure`,
  `Papers.arxiv_2202_03254.frEffectiveDensity`,
  `Papers.arxiv_2202_03254.frAlpha1`, `Papers.arxiv_2202_03254.frAlpha2`,
  `Papers.arxiv_2202_03254.obeysFRGravity_const_scalarCurvature_iff_effectiveEinstein`,
  `Papers.arxiv_2202_03254.obeysFRGravity_const_scalarCurvature_iff_ricciTensor`: fourth-order
  metric $f(\mathcal{R})$-gravity field equations, General Relativity limit at $f = \mathrm{id}$,
  effective fluid pressure and density, and biconditional equivalence between constant-curvature
  $f(\mathcal{R})$-gravity and the Ricci tensor decomposition (Theorem 3.1).
- `Papers.arxiv_2202_03254.eosParameter`, `Papers.arxiv_2202_03254.IsIsentropic`,
  `Papers.arxiv_2202_03254.IsStiffMatter`, `Papers.arxiv_2202_03254.IsDustMatter`,
  `Papers.arxiv_2202_03254.IsDarkMatterEra`, `Papers.arxiv_2202_03254.IsRadiationEra`,
  `Papers.arxiv_2202_03254.IsAcceleratingEra`, `Papers.arxiv_2202_03254.IsPhantomEra`,
  `Papers.arxiv_2202_03254.spatialProj`, `Papers.arxiv_2202_03254.vorticityForm`,
  `Papers.arxiv_2202_03254.HasVanishingVorticity`: equation-of-state ratio $\omega = p / \sigma$
  with `↔` characterizations of cosmological eras ($\omega = 1, 0, -1, 1/3, < -1/3, < -1$) and the
  kinematic vorticity $2$-form on $\rho^\perp$.
- `Papers.arxiv_2202_03254.minkowskiComovingVelocity`,
  `Papers.arxiv_2202_03254.obeysFRGravity_minkowskiMetric4_starobinsky`: four-dimensional
  Minkowski perfect fluid $f(\mathcal{R})$-gravity witnesses (including quadratic Starobinsky
  models with $f''(0) \neq 0$).

## Source correspondence

- `arXiv:2202.03254v2` (`gradient_soliton_in_F_R_-gravity.tex`):
  - Section 1, lines 81–84 (4D Lorentzian signature and $f(\mathcal{R})$ functional models):
    `finrank_eq_four_of_isLorentzianMetric`, `starobinskyFR`, `powerLawFR`, `expFR`.
  - Section 1, Eqs. (1.1)–(1.2) and Section 3, Eq. (3.3): `ObeysEinsteinFieldEquation`,
    `perfectFluidForm`, `perfectFluidStressEnergy`,
    `metricTrace_perfectFluidStressEnergy`, `IsPerfectFluidSpacetime`.
  - Section 1, line 116 and line 130: `IsProperEtaRicciSoliton`,
    `IsTrivialGradientEinsteinSoliton`.
  - Section 3, Eqs. (3.4)–(3.12) (, , ,
    –, Theorem 3.1, , ): `ObeysFRGravity`,
    `obeysFRGravity_id_iff_obeysEinsteinFieldEquation`, `frEffectiveStressEnergy`,
    `frEffectivePressure`, `frEffectiveDensity`,
    `ricciTensor_sub_half_scalarCurvature_eq_frEffectiveStressEnergy`,
    `obeysFRGravity_const_scalarCurvature_iff_effectiveEinstein`,
    `scalarCurvature_eq_of_perfectFluid_frGravity`, `ricciTensor_perfectFluid_frGravity_explicit`,
    `ricciTensor_perfectFluid_frGravity`, `obeysFRGravity_const_scalarCurvature_iff_ricciTensor`,
    `ricciOpCLM_perfectFluid_frGravity`.
  - Section 3, line 245 (equations of state): `eosParameter`, `IsIsentropic`, `IsStiffMatter`,
    `IsDustMatter`, `IsDarkMatterEra`, `IsRadiationEra`, `IsAcceleratingEra`, `IsPhantomEra`.
  - Section 4, Eq. (4.3): `neg_frAlpha1_add_four_mul_frAlpha2`,
    `mvfderiv_frAlpha1_eq_four_mul_mvfderiv_frAlpha2`.
  - Sections 5–6, lines 410 and 483 (fluid vorticity): `spatialProj`, `vorticityForm`,
    `HasVanishingVorticity`, `hasVanishingVorticity_iff_ortho`,
    `hasVanishingVorticity_of_eq_lorentzGrad`.

## Formalization notes

- In Section 3 (Eqs. (3.5)–(3.11), lines 200–242), dividing the constant-scalar-curvature field
  equation by $f_{\mathcal{R}}(\mathcal{R})$ requires $f_{\mathcal{R}}(\mathcal{R}_0) \neq 0$
  (`deriv f R₀ ≠ 0`), which is made explicit here and shown to be sharp by a critical quadratic
  Starobinsky counterexample in `EtaRicciSoliton.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Four-Dimensional Lorentzian Dimension and Proper/Trivial Soliton Predicates -/

section LorentzianDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a nonempty smooth manifold, a Lorentzian metric of signature `(n, 1)` forces the model
space dimension to equal `n + 1`. -/
theorem finrank_eq_of_isLorentzianMetric [Nonempty M] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g) :
    Module.finrank ℝ E = n + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let Q := (g x).toBilinForm.toQuadraticMap
  have hndQ : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hsig : g.signature x = (n, 1) := (isLorentzianMetric_iff n g).mp hg x
  have hpos : sigPos Q = n := by rw [← g.signature_fst x, hsig]
  have hneg : sigNeg Q = 1 := by rw [← g.signature_snd x, hsig]
  rw [hpos, hneg, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at hsum
  exact hsum.symm

/-- On a nonempty smooth manifold, a Lorentzian metric of spatial dimension `3` (signature `(3, 1)`)
forces `Module.finrank ℝ E = 4`. -/
theorem finrank_eq_four_of_isLorentzianMetric [Nonempty M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g) :
    Module.finrank ℝ E = 4 :=
  finrank_eq_of_isLorentzianMetric hg
end LorentzianDim

section SolitonPredicates
/-- An `η`-Ricci soliton parameter `β₁` is **proper** if `β₁ ≠ 0`, so the rank-one `η ⊗ η` term
does not degenerate to an ordinary Ricci soliton. -/
def IsProperEtaRicciSoliton (β₁ : ℝ) : Prop := β₁ ≠ 0
theorem isProperEtaRicciSoliton_def (β₁ : ℝ) : IsProperEtaRicciSoliton β₁ ↔ β₁ ≠ 0 := Iff.rfl
@[simp, grind =] theorem isProperEtaRicciSoliton_iff (β₁ : ℝ) :
    IsProperEtaRicciSoliton β₁ ↔ β₁ ≠ 0 := Iff.rfl

/-- A gradient soliton potential `ψ : M → ℝ` is **trivial** if `ψ` is globally constant. -/
def IsTrivialGradientEinsteinSoliton {M : Type*} (ψ : M → ℝ) : Prop := ∃ c : ℝ, ∀ x : M, ψ x = c
theorem isTrivialGradientEinsteinSoliton_def {M : Type*} (ψ : M → ℝ) :
    IsTrivialGradientEinsteinSoliton ψ ↔ ∃ c : ℝ, ∀ x : M, ψ x = c := Iff.rfl
@[simp, grind =] theorem isTrivialGradientEinsteinSoliton_iff {M : Type*} (ψ : M → ℝ) :
    IsTrivialGradientEinsteinSoliton ψ ↔ ∃ c : ℝ, ∀ x : M, ψ x = c := Iff.rfl

/-- Any scalar potential taking distinct values at two points is non-trivial (non-constant). -/
theorem not_isTrivialGradientEinsteinSoliton_of_ne {M : Type*} {ψ : M → ℝ} {x y : M}
    (hne : ψ x ≠ ψ y) : ¬ IsTrivialGradientEinsteinSoliton ψ := by
  rintro ⟨c, hc⟩
  exact hne ((hc x).trans (hc y).symm)
end SolitonPredicates

section TrivialSolitonCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {ψ : M → ℝ}

/-- If `ψ` is a trivial (globally constant) soliton potential, its metric gradient vanishes. -/
theorem IsTrivialGradientEinsteinSoliton.lorentzGrad_eq_zero
    (hψ : IsTrivialGradientEinsteinSoliton ψ) : lorentzGrad g ψ = 0 := by
  obtain ⟨c, hc⟩ := hψ
  rw [show ψ = fun _ : M ↦ c from funext hc, lorentzGrad_const]

/-- If `ψ` is a trivial (globally constant) soliton potential, its Hessian bilinear form vanishes.
-/
theorem IsTrivialGradientEinsteinSoliton.hessian_eq_zero
    (hψ : IsTrivialGradientEinsteinSoliton ψ) (x : M) : g.hessian ψ x = 0 := by
  obtain ⟨c, hc⟩ := hψ
  rw [show ψ = fun _ : M ↦ c from funext hc, g.hessian_const]
end TrivialSolitonCalculus

/-! ### 2. Higher-Order $f(\mathcal{R})$ Functional Models (Starobinsky, Polynomial, Exponential) -/

section FRModels

/-- **Starobinsky quadratic $f(\mathcal{R})$ model** $f(\mathcal{R}) = \mathcal{R} + \alpha
\mathcal{R}^2$. -/
def starobinskyFR (α R : ℝ) : ℝ := R + α * R ^ 2
theorem starobinskyFR_def (α R : ℝ) : starobinskyFR α R = R + α * R ^ 2 := rfl
@[simp, grind =] theorem starobinskyFR_apply (α R : ℝ) : starobinskyFR α R = R + α * R ^ 2 := rfl

/-- At `α = 0`, `starobinskyFR 0` reduces to the Einstein--Hilbert identity `id`. -/
@[simp] theorem starobinskyFR_zero : starobinskyFR 0 = id :=
  funext fun R ↦ by simp [starobinskyFR_apply]

/-- `starobinskyFR α` is `C^∞` for every coupling constant `α : ℝ`. -/
theorem contDiff_starobinskyFR (α : ℝ) : ContDiff ℝ ∞ (starobinskyFR α) :=
  contDiff_id.add (contDiff_const.mul (contDiff_id.pow 2))

/-- Pointwise derivative `HasDerivAt` for the Starobinsky model. -/
theorem hasDerivAt_starobinskyFR (α R : ℝ) :
    HasDerivAt (starobinskyFR α) (1 + 2 * α * R) R := by
  have hpow : HasDerivAt (fun r : ℝ ↦ α * r ^ 2) (2 * α * R) R := by
    convert ((hasDerivAt_id' R).pow 2).const_mul α using 1
    ring
  exact (hasDerivAt_id' R).add hpow

/-- First derivative $f'(\mathcal{R}) = 1 + 2 \alpha \mathcal{R}$ of the Starobinsky model. -/
@[simp, grind =]
theorem deriv_starobinskyFR (α R : ℝ) : deriv (starobinskyFR α) R = 1 + 2 * α * R :=
  (hasDerivAt_starobinskyFR α R).deriv

/-- Second derivative $f''(\mathcal{R}) = 2 \alpha$ of the Starobinsky model. -/
@[simp, grind =]
theorem deriv_deriv_starobinskyFR (α R : ℝ) : deriv (deriv (starobinskyFR α)) R = 2 * α := by
  have h1 : deriv (starobinskyFR α) = fun r : ℝ ↦ 1 + 2 * α * r :=
    funext (deriv_starobinskyFR α)
  have hd : HasDerivAt (fun r : ℝ ↦ 1 + 2 * α * r) (2 * α) R := by
    simpa using ((hasDerivAt_id' R).const_mul (2 * α)).const_add (1 : ℝ)
  rw [h1, hd.deriv]

/-- The Starobinsky model is genuinely higher-order ($f''(\mathcal{R}) \neq 0$) iff $\alpha \neq 0$.
-/
theorem deriv_deriv_starobinskyFR_ne_zero_iff (α R : ℝ) :
    deriv (deriv (starobinskyFR α)) R ≠ 0 ↔ α ≠ 0 := by
  rw [deriv_deriv_starobinskyFR, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨two_ne_zero, h⟩⟩

/-- **Polynomial perturbation $f(\mathcal{R})$ model** $f(\mathcal{R}) = \mathcal{R} + c
\mathcal{R}^n$ (`n : ℕ`). -/
def powerLawFR (c : ℝ) (n : ℕ) (R : ℝ) : ℝ := R + c * R ^ n
theorem powerLawFR_def (c : ℝ) (n : ℕ) (R : ℝ) : powerLawFR c n R = R + c * R ^ n := rfl
@[simp, grind =]
theorem powerLawFR_apply (c : ℝ) (n : ℕ) (R : ℝ) : powerLawFR c n R = R + c * R ^ n := rfl

/-- `powerLawFR c n` is `C^∞` for all `c : ℝ` and `n : ℕ`. -/
theorem contDiff_powerLawFR (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (powerLawFR c n) :=
  contDiff_id.add (contDiff_const.mul (contDiff_id.pow n))

/-- First derivative $f'(\mathcal{R}) = 1 + c n \mathcal{R}^{n - 1}$ of `powerLawFR c n`. -/
theorem deriv_powerLawFR (c : ℝ) (n : ℕ) (R : ℝ) :
    deriv (powerLawFR c n) R = 1 + c * (n : ℝ) * R ^ (n - 1) := by
  have hpow : HasDerivAt (fun r : ℝ ↦ c * r ^ n) (c * (n : ℝ) * R ^ (n - 1)) R := by
    convert ((hasDerivAt_id' R).pow n).const_mul c using 1
    ring
  exact ((hasDerivAt_id' R).add hpow).deriv

/-- **Exponential $f(\mathcal{R})$ model** $f(\mathcal{R}) = \mathcal{R} + \alpha e^{\beta
\mathcal{R}}$. -/
def expFR (α β R : ℝ) : ℝ := R + α * Real.exp (β * R)
theorem expFR_def (α β R : ℝ) : expFR α β R = R + α * Real.exp (β * R) := rfl
@[simp, grind =]
theorem expFR_apply (α β R : ℝ) : expFR α β R = R + α * Real.exp (β * R) := rfl

/-- `expFR α β` is `C^∞` for all parameters `α, β : ℝ`. -/
theorem contDiff_expFR (α β : ℝ) : ContDiff ℝ ∞ (expFR α β) :=
  contDiff_id.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))

private lemma hasDerivAt_expFR (α β R : ℝ) :
    HasDerivAt (expFR α β) (1 + α * β * Real.exp (β * R)) R := by
  have hexp : HasDerivAt (fun r : ℝ ↦ α * Real.exp (β * r)) (α * β * Real.exp (β * R)) R := by
    convert (((hasDerivAt_id' R).const_mul β).exp).const_mul α using 1
    ring
  exact (hasDerivAt_id' R).add hexp

/-- First derivative $f'(\mathcal{R}) = 1 + \alpha \beta e^{\beta \mathcal{R}}$ of `expFR α β`. -/
@[simp, grind =]
theorem deriv_expFR (α β R : ℝ) : deriv (expFR α β) R = 1 + α * β * Real.exp (β * R) :=
  (hasDerivAt_expFR α β R).deriv

/-- Second derivative $f''(\mathcal{R}) = \alpha \beta^2 e^{\beta \mathcal{R}}$ of `expFR α β`. -/
@[simp, grind =]
theorem deriv_deriv_expFR (α β R : ℝ) :
    deriv (deriv (expFR α β)) R = α * β ^ 2 * Real.exp (β * R) := by
  have h1 : deriv (expFR α β) = fun r : ℝ ↦ 1 + α * β * Real.exp (β * r) :=
    funext (deriv_expFR α β)
  have hd : HasDerivAt (fun r : ℝ ↦ 1 + α * β * Real.exp (β * r))
      (α * β ^ 2 * Real.exp (β * R)) R := by
    have hexp : HasDerivAt (fun r : ℝ ↦ α * β * Real.exp (β * r))
        (α * β ^ 2 * Real.exp (β * R)) R := by
      convert (((hasDerivAt_id' R).const_mul β).exp).const_mul (α * β) using 1
      ring
    simpa using hexp.const_add (1 : ℝ)
  rw [h1, hd.deriv]

/-- `expFR α β` has non-vanishing second derivative at `R` iff `α ≠ 0` and `β ≠ 0`. -/
theorem deriv_deriv_expFR_ne_zero_iff (α β R : ℝ) :
    deriv (deriv (expFR α β)) R ≠ 0 ↔ α ≠ 0 ∧ β ≠ 0 := by
  rw [deriv_deriv_expFR, mul_ne_zero_iff, mul_ne_zero_iff]
  refine ⟨fun ⟨⟨hα, hβ2⟩, _⟩ ↦ ⟨hα, fun h0 ↦ by simp [h0] at hβ2⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨⟨hα, pow_ne_zero 2 hβ⟩, (Real.exp_pos _).ne'⟩⟩

end FRModels

/-! ### 3. Perfect Fluid Velocity 1-Form, Stress-Energy Tensor, and Spacetime Carrier -/

section PerfectFluidDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Explicit
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ρ : Π x : M, TangentSpace I x)

/-- The **velocity 1-form** `B_x(u) = g_x(u, ρ_x)` metric-dual to a velocity vector field `ρ`. -/
def perfectFluidForm (x : M) (u : TangentSpace I x) : ℝ := g x u (ρ x)
theorem perfectFluidForm_def : perfectFluidForm g ρ = fun x u ↦ g x u (ρ x) := rfl
@[simp, grind =] theorem perfectFluidForm_apply (x : M) (u : TangentSpace I x) :
    perfectFluidForm g ρ x u = g x u (ρ x) := rfl

/-- The **perfect fluid stress-energy tensor**
`T_x(u, v) = (σ(x) + p(x)) B_x(u) B_x(v) + p(x) g_x(u, v)` with isotropic pressure `p`, energy
density `σ`, and velocity vector field `ρ`. -/
def perfectFluidStressEnergy (p σ : M → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let β : Module.Dual ℝ (TangentSpace I x) := (g x).toBilinForm.flip (ρ x)
  (σ x + p x) • β.smulRight β + p x • (g x).toBilinForm
theorem perfectFluidStressEnergy_def (p σ : M → ℝ) (x : M) :
    perfectFluidStressEnergy g ρ p σ x =
      (σ x + p x) • ((g x).toBilinForm.flip (ρ x)).smulRight ((g x).toBilinForm.flip (ρ x)) +
        p x • (g x).toBilinForm := rfl
@[simp, grind =] theorem perfectFluidStressEnergy_apply (p σ : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ρ p σ x u v =
      (σ x + p x) * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v + p x * g x u v := by
  change (σ x + p x) * (g x u (ρ x) * g x v (ρ x)) + p x * g x u v = _
  rw [perfectFluidForm_apply, perfectFluidForm_apply, mul_assoc]

/-- Symmetry of the perfect fluid stress-energy tensor `T_x(u, v) = T_x(v, u)`. -/
theorem perfectFluidStressEnergy_comm (p σ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ρ p σ x u v = perfectFluidStressEnergy g ρ p σ x v u := by
  rw [perfectFluidStressEnergy_apply, perfectFluidStressEnergy_apply, g.apply_comm x u v]
  ring

/-- `perfectFluidStressEnergy g ρ p σ x` is a symmetric bilinear form on `T_x M`. -/
theorem perfectFluidStressEnergy_isSymm (p σ : M → ℝ) (x : M) :
    (perfectFluidStressEnergy g ρ p σ x).IsSymm := ⟨perfectFluidStressEnergy_comm g ρ p σ x⟩

/-- `(M, g, ρ, p, σ)` is a **four-dimensional perfect fluid spacetime** if `g` has Lorentzian
signature `(3, 1)`, the velocity vector field `ρ` is `C^∞` and everywhere unit timelike
(`g_x(ρ_x, ρ_x) = -1`), and the isotropic pressure `p` and energy density `σ` are `C^∞`. -/
def IsPerfectFluidSpacetime (p σ : M → ℝ) : Prop :=
  IsLorentzianMetric 3 g ∧ CMDiff ∞ (T% ρ) ∧ (∀ x : M, g x (ρ x) (ρ x) = -1) ∧
    ContMDiff I 𝓘(ℝ) ∞ p ∧ ContMDiff I 𝓘(ℝ) ∞ σ
theorem isPerfectFluidSpacetime_def (p σ : M → ℝ) :
    IsPerfectFluidSpacetime g ρ p σ ↔
      IsLorentzianMetric 3 g ∧ CMDiff ∞ (T% ρ) ∧ (∀ x : M, g x (ρ x) (ρ x) = -1) ∧
        ContMDiff I 𝓘(ℝ) ∞ p ∧ ContMDiff I 𝓘(ℝ) ∞ σ := Iff.rfl
@[simp, grind =] theorem isPerfectFluidSpacetime_iff (p σ : M → ℝ) :
    IsPerfectFluidSpacetime g ρ p σ ↔
      IsLorentzianMetric 3 g ∧ CMDiff ∞ (T% ρ) ∧ (∀ x : M, g x (ρ x) (ρ x) = -1) ∧
        ContMDiff I 𝓘(ℝ) ∞ p ∧ ContMDiff I 𝓘(ℝ) ∞ σ := Iff.rfl
end Explicit

section Implicit
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {ρ : Π x : M, TangentSpace I x}
  {p σ : M → ℝ}

/-- Evaluating `perfectFluidForm` along smooth vector fields `ρ` and `X` yields a `C^∞` scalar
function on `M`. -/
theorem contMDiff_perfectFluidForm {X : Π x : M, TangentSpace I x}
    (hρ : CMDiff ∞ (T% ρ)) (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ perfectFluidForm g ρ x (X x)) := fun x ↦
  (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hX x) (hρ x))).2

/-- When `ρ` is unit timelike at `x` (`g_x(ρ_x, ρ_x) = -1`), `B_x(ρ_x) = -1`. -/
theorem perfectFluidForm_self_of_unit {x : M} (hunit : g x (ρ x) (ρ x) = -1) :
    perfectFluidForm g ρ x (ρ x) = -1 := by rw [perfectFluidForm_apply, hunit]

/-- Lorentzian signature `(3, 1)` of a perfect fluid spacetime. -/
theorem IsPerfectFluidSpacetime.isLorentzianMetric (hpf : IsPerfectFluidSpacetime g ρ p σ) :
    IsLorentzianMetric 3 g := hpf.1

/-- `C^∞` smoothness of the fluid velocity vector field `ρ`. -/
theorem IsPerfectFluidSpacetime.contMDiff_velocity (hpf : IsPerfectFluidSpacetime g ρ p σ) :
    CMDiff ∞ (T% ρ) := hpf.2.1

/-- Unit timelike normalization `g_x(ρ_x, ρ_x) = -1` of the fluid velocity vector field. -/
theorem IsPerfectFluidSpacetime.unit_timelike (hpf : IsPerfectFluidSpacetime g ρ p σ) (x : M) :
    g x (ρ x) (ρ x) = -1 := hpf.2.2.1 x

/-- `C^∞` smoothness of the isotropic pressure `p`. -/
theorem IsPerfectFluidSpacetime.contMDiff_pressure (hpf : IsPerfectFluidSpacetime g ρ p σ) :
    ContMDiff I 𝓘(ℝ) ∞ p := hpf.2.2.2.1

/-- `C^∞` smoothness of the energy density `σ`. -/
theorem IsPerfectFluidSpacetime.contMDiff_energyDensity (hpf : IsPerfectFluidSpacetime g ρ p σ) :
    ContMDiff I 𝓘(ℝ) ∞ σ := hpf.2.2.2.2

/-- Evaluation `B_x(ρ_x) = -1` of the velocity 1-form on the fluid velocity. -/
theorem IsPerfectFluidSpacetime.perfectFluidForm_self (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (x : M) : perfectFluidForm g ρ x (ρ x) = -1 :=
  perfectFluidForm_self_of_unit (hpf.unit_timelike x)
end Implicit
end PerfectFluidDefs

section PerfectFluidFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ}

/-- In model dimension `4` with unit timelike velocity `g_x(ρ_x, ρ_x) = -1`, the metric trace of
the perfect fluid stress-energy tensor equals `3 p(x) - σ(x)`. -/
theorem metricTrace_perfectFluidStressEnergy {x : M}
    (hdim : Module.finrank ℝ E = 4) (hunit : g x (ρ x) (ρ x) = -1) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (perfectFluidStressEnergy g ρ p σ x) =
      3 * p x - σ x := by
  let α : Module.Dual ℝ (TangentSpace I x) := (g x).toBilinForm.toDual (g.nondegenerate x) (ρ x)
  have hT : perfectFluidStressEnergy g ρ p σ x =
      (σ x + p x) • α.smulRight α + p x • (g x).toBilinForm := by
    ext u v
    have hαu : α u = g x u (ρ x) := g.apply_comm x (ρ x) u
    have hαv : α v = g x v (ρ x) := g.apply_comm x (ρ x) v
    simp only [perfectFluidStressEnergy_apply, perfectFluidForm_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul, hαu, hαv, mul_assoc]
  rw [hT, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricSharp_toDual_apply,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  change (σ x + p x) * g x (ρ x) (ρ x) + p x * (4 : ℕ) = 3 * p x - σ x
  rw [hunit]
  push_cast
  ring

/-- A nonempty four-dimensional perfect fluid spacetime has model dimension `4`. -/
theorem IsPerfectFluidSpacetime.finrank_eq_four [Nonempty M]
    (hpf : IsPerfectFluidSpacetime g ρ p σ) : Module.finrank ℝ E = 4 :=
  finrank_eq_four_of_isLorentzianMetric hpf.isLorentzianMetric

/-- Linear independence of `g_x` and `B_x ⊗ B_x` on any four-dimensional perfect fluid spacetime:
`a g_x + b B_x ⊗ B_x = 0` for all tangent vectors iff `a = 0` and `b = 0`. -/
theorem IsPerfectFluidSpacetime.eq_zero_of_metric_add_form_eq_zero
    (hpf : IsPerfectFluidSpacetime g ρ p σ) {x : M} {a b : ℝ}
    (heq : ∀ u v : TangentSpace I x,
      a * g x u v + b * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v = 0) :
    a = 0 ∧ b = 0 := by
  have : Nonempty M := ⟨x⟩
  have hρ := heq (ρ x) (ρ x)
  rw [hpf.perfectFluidForm_self x, hpf.unit_timelike x] at hρ
  let α : Module.Dual ℝ (TangentSpace I x) := (g x).toBilinForm.toDual (g.nondegenerate x) (ρ x)
  have hbilin : a • (g x).toBilinForm + b • α.smulRight α = 0 := by
    ext u v
    have hαu : α u = perfectFluidForm g ρ x u := g.apply_comm x (ρ x) u
    have hαv : α v = perfectFluidForm g ρ x v := g.apply_comm x (ρ x) v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.zero_apply, smul_eq_mul, hαu, hαv,
      mul_assoc] using heq u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricSharp_toDual_apply,
    LinearMap.BilinForm.metricTrace_zero,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hpf.finrank_eq_four] at htr
  change a * (4 : ℕ) + b * g x (ρ x) (ρ x) = 0 at htr
  rw [hpf.unit_timelike x] at htr
  push_cast at htr
  exact ⟨by linarith, by linarith⟩

/-- Because `g_y(ρ_y, ρ_y) = -1` is constant, `∇_u ρ` is `g`-orthogonal to `ρ_x` for every `u`. -/
theorem IsPerfectFluidSpacetime.apply_leviCivitaConnection_velocity_self
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (x : M) (u : TangentSpace I x) :
    g x (g.leviCivitaConnection ρ x u) (ρ x) = 0 := by
  rw [g.apply_comm]
  exact g.apply_leviCivitaConnection_self_eq_zero_of_const_norm
    ((hpf.contMDiff_velocity x).mdifferentiableAt (by simp)) hpf.unit_timelike u

/-- Symmetric form `g_x(ρ_x, ∇_u ρ) = 0` of covariant orthogonality for the unit velocity `ρ`. -/
theorem IsPerfectFluidSpacetime.apply_velocity_leviCivitaConnection
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (x : M) (u : TangentSpace I x) :
    g x (ρ x) (g.leviCivitaConnection ρ x u) = 0 :=
  g.apply_leviCivitaConnection_self_eq_zero_of_const_norm
    ((hpf.contMDiff_velocity x).mdifferentiableAt (by simp)) hpf.unit_timelike u

/-- Metric trace `tr_g(T) = 3 p(x) - σ(x)` on a perfect fluid spacetime. -/
theorem IsPerfectFluidSpacetime.metricTrace_stressEnergy
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (perfectFluidStressEnergy g ρ p σ x) =
      3 * p x - σ x := by
  have : Nonempty M := ⟨x⟩
  exact metricTrace_perfectFluidStressEnergy hpf.finrank_eq_four (hpf.unit_timelike x)
end PerfectFluidFiniteDim

/-! ### 4. Einstein Field Equations and $f(\mathcal{R})$-Gravity Constant-$\mathcal{R}$ Reduction -/

section FRAlphaScalars
variable {M : Type*} (f : ℝ → ℝ) (κ R₀ : ℝ)

/-- The **rank-one Ricci coefficient** `α₁(x) = κ² (p(x) + σ(x)) / f'(R₀)` of a perfect fluid
spacetime with constant scalar curvature `R₀` in `f(R)`-gravity. -/
def frAlpha1 (p σ : M → ℝ) (x : M) : ℝ := κ ^ 2 * (p x + σ x) / deriv f R₀
theorem frAlpha1_def (p σ : M → ℝ) :
    frAlpha1 f κ R₀ p σ = fun x ↦ κ ^ 2 * (p x + σ x) / deriv f R₀ := rfl
@[simp, grind =] theorem frAlpha1_apply (p σ : M → ℝ) (x : M) :
    frAlpha1 f κ R₀ p σ x = κ ^ 2 * (p x + σ x) / deriv f R₀ := rfl

/-- The **metric Ricci coefficient** `α₂(x) = (2 κ² p(x) + f(R₀)) / (2 f'(R₀))` of a perfect fluid
spacetime with constant scalar curvature `R₀` in `f(R)`-gravity. -/
def frAlpha2 (p : M → ℝ) (x : M) : ℝ := (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀)
theorem frAlpha2_def (p : M → ℝ) :
    frAlpha2 f κ R₀ p = fun x ↦ (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) := rfl
@[simp, grind =] theorem frAlpha2_apply (p : M → ℝ) (x : M) :
    frAlpha2 f κ R₀ p x = (2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀) := rfl

/-- **Effective isotropic pressure**
`p^{eff}(x) = (2 κ² p(x) + f(R₀) - R₀ f'(R₀)) / (2 κ² f'(R₀))` in constant-scalar-curvature
`f(R)`-gravity. -/
def frEffectivePressure (p : M → ℝ) (x : M) : ℝ :=
  (2 * κ ^ 2 * p x + f R₀ - R₀ * deriv f R₀) / (2 * κ ^ 2 * deriv f R₀)
theorem frEffectivePressure_def (p : M → ℝ) :
    frEffectivePressure f κ R₀ p =
      fun x ↦ (2 * κ ^ 2 * p x + f R₀ - R₀ * deriv f R₀) / (2 * κ ^ 2 * deriv f R₀) := rfl
@[simp, grind =] theorem frEffectivePressure_apply (p : M → ℝ) (x : M) :
    frEffectivePressure f κ R₀ p x =
      (2 * κ ^ 2 * p x + f R₀ - R₀ * deriv f R₀) / (2 * κ ^ 2 * deriv f R₀) := rfl

/-- **Effective energy density**
`σ^{eff}(x) = (2 κ² σ(x) - (f(R₀) - R₀ f'(R₀))) / (2 κ² f'(R₀))` in constant-scalar-curvature
`f(R)`-gravity. -/
def frEffectiveDensity (σ : M → ℝ) (x : M) : ℝ :=
  (2 * κ ^ 2 * σ x - (f R₀ - R₀ * deriv f R₀)) / (2 * κ ^ 2 * deriv f R₀)
theorem frEffectiveDensity_def (σ : M → ℝ) :
    frEffectiveDensity f κ R₀ σ =
      fun x ↦ (2 * κ ^ 2 * σ x - (f R₀ - R₀ * deriv f R₀)) / (2 * κ ^ 2 * deriv f R₀) := rfl
@[simp, grind =] theorem frEffectiveDensity_apply (σ : M → ℝ) (x : M) :
    frEffectiveDensity f κ R₀ σ x =
      (2 * κ ^ 2 * σ x - (f R₀ - R₀ * deriv f R₀)) / (2 * κ ^ 2 * deriv f R₀) := rfl
end FRAlphaScalars

section FRAlphaContMDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `C^∞` smoothness of `frAlpha1` from `C^∞` smoothness of `p` and `σ`. -/
theorem contMDiff_frAlpha1 (f : ℝ → ℝ) (κ R₀ : ℝ) {p σ : M → ℝ}
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    ContMDiff I 𝓘(ℝ) ∞ (frAlpha1 f κ R₀ p σ) :=
  (((contMDiff_const (c := κ ^ 2)).mul (hp.add hσ)).mul
    (contMDiff_const (c := (deriv f R₀)⁻¹))).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- `C^∞` smoothness of `frAlpha2` from `C^∞` smoothness of `p`. -/
theorem contMDiff_frAlpha2 (f : ℝ → ℝ) (κ R₀ : ℝ) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiff I 𝓘(ℝ) ∞ (frAlpha2 f κ R₀ p) :=
  ((((contMDiff_const (c := 2 * κ ^ 2)).mul hp).add (contMDiff_const (c := f R₀))).mul
    (contMDiff_const (c := (2 * deriv f R₀)⁻¹))).congr fun _ ↦ (div_eq_mul_inv _ _).symm

section Manifold
variable [IsManifold I ∞ M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ}
/-- `C^∞` smoothness of `frAlpha1` on a perfect fluid spacetime. -/
theorem IsPerfectFluidSpacetime.contMDiff_frAlpha1
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (f : ℝ → ℝ) (κ R₀ : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (frAlpha1 f κ R₀ p σ) :=
  Papers.arxiv_2202_03254.contMDiff_frAlpha1 f κ R₀
    hpf.contMDiff_pressure hpf.contMDiff_energyDensity
/-- `C^∞` smoothness of `frAlpha2` on a perfect fluid spacetime. -/
theorem IsPerfectFluidSpacetime.contMDiff_frAlpha2
    (hpf : IsPerfectFluidSpacetime g ρ p σ) (f : ℝ → ℝ) (κ R₀ : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (frAlpha2 f κ R₀ p) :=
  Papers.arxiv_2202_03254.contMDiff_frAlpha2 f κ R₀ hpf.contMDiff_pressure
end Manifold
end FRAlphaContMDiff

section FRGravity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Explicit
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- `(M, g)` **obeys the Einstein field equations** with nonzero gravitational coupling `κ` and
stress-energy tensor `T` if `Ric - (R / 2) g = κ² T` everywhere. -/
def ObeysEinsteinFieldEquation (κ : ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    Prop :=
  κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x u v -
      (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ ^ 2 * T x u v
theorem obeysEinsteinFieldEquation_def (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ObeysEinsteinFieldEquation g κ T ↔
      κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v -
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ ^ 2 * T x u v := Iff.rfl
@[simp, grind =] theorem obeysEinsteinFieldEquation_iff (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ObeysEinsteinFieldEquation g κ T ↔
      κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v -
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ ^ 2 * T x u v := Iff.rfl

/-- `(M, g)` **obeys metric `f(R)`-gravity** with smooth Lagrangian density function `f : ℝ → ℝ`,
nonzero coupling `κ`, and stress-energy tensor `T` if
`f'(R) Ric - (1 / 2) f(R) g + (□_g(f'(R))) g - Hess_g(f'(R)) = κ² T` everywhere. -/
def ObeysFRGravity (f : ℝ → ℝ) (κ : ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    Prop :=
  ContDiff ℝ ∞ f ∧ κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
    deriv f (g.scalarCurvature g.leviCivitaConnection x) *
        g.leviCivitaConnection.ricciTensor x u v -
      (1 / 2) * f (g.scalarCurvature g.leviCivitaConnection x) * g x u v +
      g.dalembertian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x *
        g x u v -
      g.hessian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x u v =
    κ ^ 2 * T x u v
theorem obeysFRGravity_def (f : ℝ → ℝ) (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ObeysFRGravity g f κ T ↔
      ContDiff ℝ ∞ f ∧ κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        deriv f (g.scalarCurvature g.leviCivitaConnection x) *
            g.leviCivitaConnection.ricciTensor x u v -
          (1 / 2) * f (g.scalarCurvature g.leviCivitaConnection x) * g x u v +
          g.dalembertian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x *
            g x u v -
          g.hessian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x u v =
        κ ^ 2 * T x u v := Iff.rfl
@[simp, grind =] theorem obeysFRGravity_iff (f : ℝ → ℝ) (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ObeysFRGravity g f κ T ↔
      ContDiff ℝ ∞ f ∧ κ ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        deriv f (g.scalarCurvature g.leviCivitaConnection x) *
            g.leviCivitaConnection.ricciTensor x u v -
          (1 / 2) * f (g.scalarCurvature g.leviCivitaConnection x) * g x u v +
          g.dalembertian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x *
            g x u v -
          g.hessian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x u v =
        κ ^ 2 * T x u v := Iff.rfl

/-- **Einstein--Hilbert limit of `f(R)`-gravity**: setting `f = id` reduces the fourth-order
`f(R)`-gravity field equations identically to the Einstein field equations. -/
theorem obeysFRGravity_id_iff_obeysEinsteinFieldEquation (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ObeysFRGravity g id κ T ↔ ObeysEinsteinFieldEquation g κ T := by
  have hderiv : (fun y : M ↦ deriv (id : ℝ → ℝ) (g.scalarCurvature g.leviCivitaConnection y)) =
      fun _ : M ↦ (1 : ℝ) := funext fun _ ↦ deriv_id _
  rw [obeysFRGravity_iff, obeysEinsteinFieldEquation_iff]
  refine ⟨fun ⟨_, hκ, heq⟩ ↦ ⟨hκ, fun x u v ↦ ?_⟩,
    fun ⟨hκ, heq⟩ ↦ ⟨contDiff_id, hκ, fun x u v ↦ ?_⟩⟩
  · have hx := heq x u v
    rw [hderiv, deriv_id, g.dalembertian_const 1 x, g.hessian_const 1 x] at hx
    simp only [id_eq, LinearMap.zero_apply, zero_mul, add_zero, sub_zero, one_mul] at hx
    linarith
  · rw [hderiv, deriv_id, g.dalembertian_const 1 x, g.hessian_const 1 x]
    simp only [id_eq, LinearMap.zero_apply, zero_mul, add_zero, sub_zero, one_mul]
    linarith [heq x u v]

/-- The **effective stress-energy tensor**
`T^{eff}_x = T_x + ((f(R(x)) - R(x) f'(R(x))) / (2 κ²)) g_x` in constant-scalar-curvature
`f(R)`-gravity. -/
def frEffectiveStressEnergy (f : ℝ → ℝ) (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let R := g.scalarCurvature g.leviCivitaConnection x
  T x + ((f R - R * deriv f R) / (2 * κ ^ 2)) • (g x).toBilinForm
theorem frEffectiveStressEnergy_def (f : ℝ → ℝ) (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) :
    frEffectiveStressEnergy g f κ T x =
      T x +
        ((f (g.scalarCurvature g.leviCivitaConnection x) -
          g.scalarCurvature g.leviCivitaConnection x *
            deriv f (g.scalarCurvature g.leviCivitaConnection x)) / (2 * κ ^ 2)) •
          (g x).toBilinForm := rfl
@[simp, grind =] theorem frEffectiveStressEnergy_apply (f : ℝ → ℝ) (κ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) (u v : TangentSpace I x) :
    frEffectiveStressEnergy g f κ T x u v =
      T x u v +
        ((f (g.scalarCurvature g.leviCivitaConnection x) -
          g.scalarCurvature g.leviCivitaConnection x *
            deriv f (g.scalarCurvature g.leviCivitaConnection x)) / (2 * κ ^ 2)) * g x u v := by
  simp only [frEffectiveStressEnergy, LinearMap.add_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
end Explicit

section Projections
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : ℝ → ℝ} {κ : ℝ} {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}

/-- `C^∞` smoothness of the gravitational function `f`. -/
theorem ObeysFRGravity.contDiff (hfR : ObeysFRGravity g f κ T) : ContDiff ℝ ∞ f := hfR.1
/-- Nonvanishing of the gravitational coupling constant `κ`. -/
theorem ObeysFRGravity.kappa_ne_zero (hfR : ObeysFRGravity g f κ T) : κ ≠ 0 := hfR.2.1
/-- Pointwise fourth-order `f(R)`-gravity field equation. -/
theorem ObeysFRGravity.field_eq (hfR : ObeysFRGravity g f κ T) (x : M) (u v : TangentSpace I x) :
    deriv f (g.scalarCurvature g.leviCivitaConnection x) *
        g.leviCivitaConnection.ricciTensor x u v -
      (1 / 2) * f (g.scalarCurvature g.leviCivitaConnection x) * g x u v +
      g.dalembertian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x *
        g x u v -
      g.hessian (fun y ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) x u v =
    κ ^ 2 * T x u v := hfR.2.2 x u v
end Projections

section GeneralMatter
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : ℝ → ℝ} {κ R₀ : ℝ} {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}

/-- Under constant scalar curvature `R = R₀` with `f ∈ C^∞` and `κ ≠ 0`, `ObeysFRGravity` is
equivalent to the algebraic equation `f'(R₀) Ric - (1 / 2) f(R₀) g = κ² T`. -/
theorem obeysFRGravity_const_scalarCurvature_iff
    (hf : ContDiff ℝ ∞ f) (hκ : κ ≠ 0)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀) :
    ObeysFRGravity g f κ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        deriv f R₀ * g.leviCivitaConnection.ricciTensor x u v - (1 / 2) * f R₀ * g x u v =
          κ ^ 2 * T x u v := by
  have hfun : (fun y : M ↦ deriv f (g.scalarCurvature g.leviCivitaConnection y)) =
      fun _ : M ↦ deriv f R₀ := funext fun y ↦ congrArg (deriv f) (hR y)
  rw [obeysFRGravity_iff]
  refine ⟨fun ⟨_, _, heq⟩ x u v ↦ ?_, fun heq ↦ ⟨hf, hκ, fun x u v ↦ ?_⟩⟩
  · have hx := heq x u v
    rw [hfun, hR x, g.dalembertian_const, g.hessian_const] at hx
    simpa only [LinearMap.zero_apply, zero_mul, add_zero, sub_zero] using hx
  · rw [hfun, hR x, g.dalembertian_const, g.hessian_const]
    simpa only [LinearMap.zero_apply, zero_mul, add_zero, sub_zero] using heq x u v

private lemma const_scalarCurvature_frGravity_eq (hfR : ObeysFRGravity g f κ T)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (u v : TangentSpace I x) :
    deriv f R₀ * g.leviCivitaConnection.ricciTensor x u v - (1 / 2) * f R₀ * g x u v =
      κ ^ 2 * T x u v :=
  (obeysFRGravity_const_scalarCurvature_iff hfR.contDiff hfR.kappa_ne_zero hR).1 hfR x u v

/-- Under constant scalar curvature `R = R₀` with `f'(R₀) ≠ 0`, the `f(R)`-gravity field equation
takes the effective Einstein form `Ric - (R₀ / 2) g = (κ² / f'(R₀)) T^{eff}`. -/
theorem ricciTensor_sub_half_scalarCurvature_eq_frEffectiveStressEnergy
    (hfR : ObeysFRGravity g f κ T)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v - (R₀ / 2) * g x u v =
      (κ ^ 2 / deriv f R₀) * frEffectiveStressEnergy g f κ T x u v := by
  have heq := const_scalarCurvature_frGravity_eq hfR hR x u v
  have hκ := hfR.kappa_ne_zero
  rw [frEffectiveStressEnergy_apply, hR x, mul_add]
  field_simp [hf', hκ]
  linarith

/-- Under constant scalar curvature `R = R₀` with `f'(R₀) ≠ 0`, expanding the effective
stress-energy tensor yields
`Ric - (R₀ / 2) g = (κ² / f'(R₀)) T + ((f(R₀) - R₀ f'(R₀)) / (2 f'(R₀))) g`. -/
theorem ricciTensor_sub_half_scalarCurvature_of_const_scalarCurvature
    (hfR : ObeysFRGravity g f κ T)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v - (R₀ / 2) * g x u v =
      (κ ^ 2 / deriv f R₀) * T x u v +
        ((f R₀ - R₀ * deriv f R₀) / (2 * deriv f R₀)) * g x u v := by
  have heq := const_scalarCurvature_frGravity_eq hfR hR x u v
  field_simp [hf']
  linarith
end GeneralMatter

section PerfectFluidMatter
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ρ : Π x : M, TangentSpace I x} {p σ : M → ℝ} {f : ℝ → ℝ} {κ R₀ : ℝ}

/-- **Biconditional effective-fluid equivalence**: under constant scalar curvature `R₀`, `f ∈ C^∞`,
`κ ≠ 0`, and `f'(R₀) ≠ 0`, a perfect fluid `(p, σ)` obeys `f(R)`-gravity iff the effective perfect
fluid `(frEffectivePressure f κ R₀ p, frEffectiveDensity f κ R₀ σ)` obeys the Einstein field
equations with coupling `κ`. -/
theorem obeysFRGravity_const_scalarCurvature_iff_effectiveEinstein
    (hf : ContDiff ℝ ∞ f) (hκ : κ ≠ 0)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) :
    ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ) ↔
      ObeysEinsteinFieldEquation g κ
        (perfectFluidStressEnergy g ρ
          (frEffectivePressure f κ R₀ p) (frEffectiveDensity f κ R₀ σ)) := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  rw [obeysFRGravity_const_scalarCurvature_iff hf hκ hR, obeysEinsteinFieldEquation_iff]
  refine ⟨fun heq ↦ ⟨hκ, fun x u v ↦ ?_⟩, fun ⟨_, heq⟩ x u v ↦ ?_⟩
  · have hx := heq x u v
    rw [hR x, perfectFluidStressEnergy_apply, frEffectivePressure_apply, frEffectiveDensity_apply]
    rw [perfectFluidStressEnergy_apply] at hx
    field_simp [hf', hκ2] at hx ⊢
    linarith
  · have hx := heq x u v
    rw [hR x, perfectFluidStressEnergy_apply, frEffectivePressure_apply,
      frEffectiveDensity_apply] at hx
    rw [perfectFluidStressEnergy_apply]
    field_simp [hf', hκ2] at hx ⊢
    linarith

/-- Substituting the perfect fluid stress-energy tensor into the constant-scalar-curvature
`f(R)`-gravity equation expresses `Ric - (R₀ / 2) g` in terms of `p`, `σ`, `B`, and `g`. -/
theorem ricciTensor_sub_half_scalarCurvature_perfectFluid_frGravity
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v - (R₀ / 2) * g x u v =
      (κ ^ 2 / deriv f R₀) *
          ((p x + σ x) * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v + p x * g x u v) +
        ((f R₀ - R₀ * deriv f R₀) / (2 * deriv f R₀)) * g x u v := by
  rw [ricciTensor_sub_half_scalarCurvature_of_const_scalarCurvature hfR hR hf' x u v,
    perfectFluidStressEnergy_apply, add_comm (σ x) (p x)]

/-- Contracting the constant-scalar-curvature perfect fluid `f(R)`-gravity equation in four
spacetime dimensions yields
`R₀ - 2 R₀ = (κ² / f'(R₀)) (-(p + σ) + 4 p) + 2 ((f(R₀) - R₀ f'(R₀)) / f'(R₀))`. -/
theorem scalarCurvature_sub_two_mul_scalarCurvature_perfectFluid_frGravity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) :
    R₀ - 2 * R₀ =
      (κ ^ 2 / deriv f R₀) * (-(p x + σ x) + 4 * p x) +
        2 * ((f R₀ - R₀ * deriv f R₀) / deriv f R₀) := by
  have : Nonempty M := ⟨x⟩
  have hbilin : g.leviCivitaConnection.ricciTensor x - (R₀ / 2) • (g x).toBilinForm =
      (κ ^ 2 / deriv f R₀) • perfectFluidStressEnergy g ρ p σ x +
        ((f R₀ - R₀ * deriv f R₀) / (2 * deriv f R₀)) • (g x).toBilinForm := by
    ext u v
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using
      ricciTensor_sub_half_scalarCurvature_of_const_scalarCurvature hfR hR hf' x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    ← g.scalarCurvature_def, hR x, hpf.metricTrace_stressEnergy x,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hpf.finrank_eq_four] at htr
  change R₀ - R₀ / 2 * (4 : ℕ) =
    κ ^ 2 / deriv f R₀ * (3 * p x - σ x) +
      (f R₀ - R₀ * deriv f R₀) / (2 * deriv f R₀) * (4 : ℕ) at htr
  push_cast at htr
  field_simp [hf'] at htr ⊢
  linarith

/-- **Scalar curvature trace formula in perfect fluid `f(R)`-gravity**: on a four-dimensional
perfect fluid spacetime obeying `f(R)`-gravity with constant scalar curvature `R₀` and
`f'(R₀) ≠ 0`, `R₀ = (κ² (3 p(x) - σ(x)) + 2 f(R₀)) / f'(R₀)` at every point `x`. -/
theorem scalarCurvature_eq_of_perfectFluid_frGravity
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) :
    R₀ = (κ ^ 2 * (3 * p x - σ x) + 2 * f R₀) / deriv f R₀ := by
  have htr := scalarCurvature_sub_two_mul_scalarCurvature_perfectFluid_frGravity hpf hfR hR hf' x
  field_simp [hf'] at htr ⊢
  linarith

/-- **Explicit Ricci tensor decomposition in constant-scalar-curvature perfect fluid
`f(R)`-gravity (Theorem 3.1)**: `Ric_x(u, v) = ((2 κ² p(x) + f(R₀)) / (2 f'(R₀))) g_x(u, v) +
(κ² (p(x) + σ(x)) / f'(R₀)) B_x(u) B_x(v)`. -/
theorem ricciTensor_perfectFluid_frGravity_explicit
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      ((2 * κ ^ 2 * p x + f R₀) / (2 * deriv f R₀)) * g x u v +
        (κ ^ 2 * (p x + σ x) / deriv f R₀) *
          perfectFluidForm g ρ x u * perfectFluidForm g ρ x v := by
  have heq := const_scalarCurvature_frGravity_eq hfR hR x u v
  rw [perfectFluidStressEnergy_apply] at heq
  field_simp [hf']
  linarith

/-- **Index-free Ricci tensor decomposition in constant-scalar-curvature perfect fluid
`f(R)`-gravity**: `Ric_x(u, v) = α₁(x) B_x(u) B_x(v) + α₂(x) g_x(u, v)`. -/
theorem ricciTensor_perfectFluid_frGravity
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      frAlpha1 f κ R₀ p σ x * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v +
        frAlpha2 f κ R₀ p x * g x u v := by
  rw [ricciTensor_perfectFluid_frGravity_explicit hfR hR hf' x u v, frAlpha1_apply, frAlpha2_apply]
  ring

/-- **Biconditional characterization of constant-scalar-curvature perfect fluid `f(R)`-gravity
(sharp `↔` form of Theorem 3.1)**: on a four-dimensional perfect fluid spacetime with constant
scalar curvature `R₀`, `f ∈ C^∞`, `κ ≠ 0`, and `f'(R₀) ≠ 0`, `(M, g)` obeys `f(R)`-gravity if and
only if `Ric = α₁ B ⊗ B + α₂ g` everywhere. -/
theorem obeysFRGravity_const_scalarCurvature_iff_ricciTensor
    (_hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hf : ContDiff ℝ ∞ f) (hκ : κ ≠ 0)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) :
    ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ) ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v =
          frAlpha1 f κ R₀ p σ x * perfectFluidForm g ρ x u * perfectFluidForm g ρ x v +
            frAlpha2 f κ R₀ p x * g x u v := by
  refine ⟨fun hfR x u v ↦ ricciTensor_perfectFluid_frGravity hfR hR hf' x u v, fun hric ↦ ?_⟩
  rw [obeysFRGravity_const_scalarCurvature_iff hf hκ hR]
  intro x u v
  rw [hric x u v, frAlpha1_apply, frAlpha2_apply, perfectFluidStressEnergy_apply]
  field_simp [hf']
  ring

/-- **Scale invariance of quadratic Starobinsky $\alpha \mathcal{R}^2$ curvature terms on
four-dimensional Einstein spacetimes**: if `Ric = (R₀ / 4) g` and `R = R₀` everywhere, then
`(M, g)` obeys Starobinsky `f(R) = R + α R²` gravity with matter tensor `T` iff it obeys the
Einstein field equations (`α = 0`) with the same `T`. -/
theorem obeysFRGravity_starobinskyFR_iff_obeysEinsteinFieldEquation_of_einstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α κ R₀ : ℝ) {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (heinst : ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x u v = (R₀ / 4) * g x u v) :
    ObeysFRGravity g (starobinskyFR α) κ T ↔ ObeysEinsteinFieldEquation g κ T := by
  rw [obeysEinsteinFieldEquation_iff]
  refine ⟨fun hfR ↦ ⟨hfR.kappa_ne_zero, fun x u v ↦ ?_⟩,
    fun ⟨hκ, heq⟩ ↦ ?_⟩
  · have hx := const_scalarCurvature_frGravity_eq hfR hR x u v
    rw [deriv_starobinskyFR, starobinskyFR_apply, heinst x u v] at hx
    rw [hR x, heinst x u v]
    linarith
  · rw [obeysFRGravity_const_scalarCurvature_iff (contDiff_starobinskyFR α) hκ hR]
    intro x u v
    have hx := heq x u v
    rw [hR x, heinst x u v] at hx
    rw [deriv_starobinskyFR, starobinskyFR_apply, heinst x u v]
    linarith

/-- **Ricci operator decomposition in constant-scalar-curvature perfect fluid `f(R)`-gravity**:
`Q_x(u) = (α₁(x) B_x(u)) • ρ_x + α₂(x) • u`. -/
theorem ricciOpCLM_perfectFluid_frGravity
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u : TangentSpace I x) :
    g.ricciOpCLM x u =
      (frAlpha1 f κ R₀ p σ x * perfectFluidForm g ρ x u) • ρ x +
        frAlpha2 f κ R₀ p x • u := by
  refine ((g.eq_ricciOpCLM_iff x u _).2 fun v ↦ ?_).symm
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    g.apply_comm x (ρ x) v, ← perfectFluidForm_apply,
    ricciTensor_perfectFluid_frGravity hfR hR hf' x u v]

/-- **Linear trace relation `-α₁(x) + 4 α₂(x) = R₀`** on a four-dimensional perfect fluid spacetime
obeying `f(R)`-gravity with constant scalar curvature `R₀` and `f'(R₀) ≠ 0`. -/
theorem neg_frAlpha1_add_four_mul_frAlpha2
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) :
    -frAlpha1 f κ R₀ p σ x + 4 * frAlpha2 f κ R₀ p x = R₀ := by
  have hR₀ := scalarCurvature_eq_of_perfectFluid_frGravity hpf hfR hR hf' x
  rw [frAlpha1_apply, frAlpha2_apply]
  field_simp [hf'] at hR₀ ⊢
  linarith

/-- **Differential relation `dα₁_x(u) = 4 dα₂_x(u)`** on a four-dimensional perfect fluid spacetime
obeying `f(R)`-gravity with constant scalar curvature `R₀` and `f'(R₀) ≠ 0`. -/
theorem mvfderiv_frAlpha1_eq_four_mul_mvfderiv_frAlpha2
    (hpf : IsPerfectFluidSpacetime g ρ p σ)
    (hfR : ObeysFRGravity g f κ (perfectFluidStressEnergy g ρ p σ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hf' : deriv f R₀ ≠ 0) (x : M) (u : TangentSpace I x) :
    mvfderiv I (frAlpha1 f κ R₀ p σ) x u = 4 * mvfderiv I (frAlpha2 f κ R₀ p) x u := by
  have hfun : frAlpha1 f κ R₀ p σ = (fun y ↦ (4 : ℝ) * frAlpha2 f κ R₀ p y) - fun _ ↦ R₀ :=
    funext fun y ↦ by
      simp only [Pi.sub_apply]
      linarith [neg_frAlpha1_add_four_mul_frAlpha2 hpf hfR hR hf' y]
  have hα₂ : MDiffAt (frAlpha2 f κ R₀ p) x :=
    ((hpf.contMDiff_frAlpha2 f κ R₀) x).mdifferentiableAt (by simp)
  have h4α₂ : MDiffAt (fun y ↦ (4 : ℝ) * frAlpha2 f κ R₀ p y) x :=
    mdifferentiableAt_const.mul hα₂
  have hsub := congr($(mvfderiv_sub h4α₂ (mdifferentiableAt_const (c := R₀))) u)
  have h4 : (fun y ↦ (4 : ℝ) * frAlpha2 f κ R₀ p y) = (4 : ℝ) • frAlpha2 f κ R₀ p := rfl
  rw [hfun, hsub, sub_apply, mvfderiv_const, zero_apply, sub_zero, h4,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
end PerfectFluidMatter
end FRGravity

/-! ### 5. Barotropic Equations of State ($\omega = p / \sigma$) and Kinematic Vorticity 2-Form -/

section EquationsOfState
variable {M : Type*}

/-- **Barotropic equation-of-state parameter** `ω(x) = p(x) / σ(x)`. -/
def eosParameter (p σ : M → ℝ) (x : M) : ℝ := p x / σ x
theorem eosParameter_def (p σ : M → ℝ) : eosParameter p σ = fun x ↦ p x / σ x := rfl
@[simp, grind =] theorem eosParameter_apply (p σ : M → ℝ) (x : M) :
    eosParameter p σ x = p x / σ x := rfl

/-- Pressure `p` and energy density `σ` are **isentropic** (barotropic) if `p(x) = Φ(σ(x))`
everywhere for some state function `Φ : ℝ → ℝ`. -/
def IsIsentropic (p σ : M → ℝ) : Prop := ∃ Φ : ℝ → ℝ, ∀ x : M, p x = Φ (σ x)
theorem isIsentropic_def (p σ : M → ℝ) :
    IsIsentropic p σ ↔ ∃ Φ : ℝ → ℝ, ∀ x : M, p x = Φ (σ x) := Iff.rfl
@[simp, grind =] theorem isIsentropic_iff (p σ : M → ℝ) :
    IsIsentropic p σ ↔ ∃ Φ : ℝ → ℝ, ∀ x : M, p x = Φ (σ x) := Iff.rfl

/-- A perfect fluid is a **stiff matter fluid** if `p(x) = σ(x)` everywhere. -/
def IsStiffMatter (p σ : M → ℝ) : Prop := ∀ x : M, p x = σ x
theorem isStiffMatter_def (p σ : M → ℝ) : IsStiffMatter p σ ↔ ∀ x : M, p x = σ x := Iff.rfl
@[simp, grind =] theorem isStiffMatter_iff (p σ : M → ℝ) :
    IsStiffMatter p σ ↔ ∀ x : M, p x = σ x := Iff.rfl

/-- A perfect fluid is a **dust matter fluid** if `p(x) = 0` everywhere. -/
def IsDustMatter (p : M → ℝ) : Prop := ∀ x : M, p x = 0
theorem isDustMatter_def (p : M → ℝ) : IsDustMatter p ↔ ∀ x : M, p x = 0 := Iff.rfl
@[simp, grind =] theorem isDustMatter_iff (p : M → ℝ) :
    IsDustMatter p ↔ ∀ x : M, p x = 0 := Iff.rfl

/-- A perfect fluid represents the **dark matter era** (vacuum/cosmological-constant equation of
state `p + σ = 0` in the paper's terminology) if `p(x) + σ(x) = 0` everywhere. -/
def IsDarkMatterEra (p σ : M → ℝ) : Prop := ∀ x : M, p x + σ x = 0
theorem isDarkMatterEra_def (p σ : M → ℝ) :
    IsDarkMatterEra p σ ↔ ∀ x : M, p x + σ x = 0 := Iff.rfl
@[simp, grind =] theorem isDarkMatterEra_iff (p σ : M → ℝ) :
    IsDarkMatterEra p σ ↔ ∀ x : M, p x + σ x = 0 := Iff.rfl

/-- A perfect fluid represents the **radiation era** if `p(x) = σ(x) / 3` everywhere. -/
def IsRadiationEra (p σ : M → ℝ) : Prop := ∀ x : M, p x = σ x / 3
theorem isRadiationEra_def (p σ : M → ℝ) :
    IsRadiationEra p σ ↔ ∀ x : M, p x = σ x / 3 := Iff.rfl
@[simp, grind =] theorem isRadiationEra_iff (p σ : M → ℝ) :
    IsRadiationEra p σ ↔ ∀ x : M, p x = σ x / 3 := Iff.rfl

/-- A perfect fluid is in the **accelerating dark-energy regime** (strong energy condition
violation) if `σ(x) + 3 p(x) < 0` everywhere. -/
def IsAcceleratingEra (p σ : M → ℝ) : Prop := ∀ x : M, σ x + 3 * p x < 0
theorem isAcceleratingEra_def (p σ : M → ℝ) :
    IsAcceleratingEra p σ ↔ ∀ x : M, σ x + 3 * p x < 0 := Iff.rfl
@[simp, grind =] theorem isAcceleratingEra_iff (p σ : M → ℝ) :
    IsAcceleratingEra p σ ↔ ∀ x : M, σ x + 3 * p x < 0 := Iff.rfl

/-- A perfect fluid is in the **phantom dark-energy era** (null energy condition violation) if
`p(x) + σ(x) < 0` everywhere. -/
def IsPhantomEra (p σ : M → ℝ) : Prop := ∀ x : M, p x + σ x < 0
theorem isPhantomEra_def (p σ : M → ℝ) :
    IsPhantomEra p σ ↔ ∀ x : M, p x + σ x < 0 := Iff.rfl
@[simp, grind =] theorem isPhantomEra_iff (p σ : M → ℝ) :
    IsPhantomEra p σ ↔ ∀ x : M, p x + σ x < 0 := Iff.rfl

/-- Every stiff matter fluid is isentropic (`Φ = id`). -/
theorem IsStiffMatter.isIsentropic {p σ : M → ℝ} (h : IsStiffMatter p σ) : IsIsentropic p σ :=
  ⟨id, h⟩
/-- Every dust matter fluid is isentropic (`Φ = 0`). -/
theorem IsDustMatter.isIsentropic {p : M → ℝ} (h : IsDustMatter p) (σ : M → ℝ) :
    IsIsentropic p σ := ⟨fun _ ↦ 0, h⟩
/-- Every dark-matter-era fluid is isentropic (`Φ(s) = -s`). -/
theorem IsDarkMatterEra.isIsentropic {p σ : M → ℝ} (h : IsDarkMatterEra p σ) :
    IsIsentropic p σ := ⟨Neg.neg, fun x ↦ eq_neg_of_add_eq_zero_left (h x)⟩
/-- Every radiation-era fluid is isentropic (`Φ(s) = s / 3`). -/
theorem IsRadiationEra.isIsentropic {p σ : M → ℝ} (h : IsRadiationEra p σ) :
    IsIsentropic p σ := ⟨fun s ↦ s / 3, h⟩

/-- When `σ(x) ≠ 0` everywhere, `IsDarkMatterEra p σ` (`p + σ = 0`) holds iff `ω(x) = -1`
everywhere. -/
theorem isDarkMatterEra_iff_eosParameter_eq_neg_one {p σ : M → ℝ} (hσ : ∀ x : M, σ x ≠ 0) :
    IsDarkMatterEra p σ ↔ ∀ x : M, eosParameter p σ x = -1 := by
  rw [isDarkMatterEra_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_eq_iff (hσ x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `σ(x) ≠ 0` everywhere, `IsDustMatter p` (`p = 0`) holds iff `ω(x) = 0` everywhere. -/
theorem isDustMatter_iff_eosParameter_eq_zero {p σ : M → ℝ} (hσ : ∀ x : M, σ x ≠ 0) :
    IsDustMatter p ↔ ∀ x : M, eosParameter p σ x = 0 := by
  rw [isDustMatter_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (hσ x)⟩

/-- When `σ(x) ≠ 0` everywhere, `IsRadiationEra p σ` (`p = σ / 3`) holds iff `ω(x) = 1 / 3`
everywhere. -/
theorem isRadiationEra_iff_eosParameter_eq_one_third {p σ : M → ℝ} (hσ : ∀ x : M, σ x ≠ 0) :
    IsRadiationEra p σ ↔ ∀ x : M, eosParameter p σ x = 1 / 3 := by
  rw [isRadiationEra_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_eq_iff (hσ x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `σ(x) ≠ 0` everywhere, `IsStiffMatter p σ` (`p = σ`) holds iff `ω(x) = 1` everywhere. -/
theorem isStiffMatter_iff_eosParameter_eq_one {p σ : M → ℝ} (hσ : ∀ x : M, σ x ≠ 0) :
    IsStiffMatter p σ ↔ ∀ x : M, eosParameter p σ x = 1 := by
  rw [isStiffMatter_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_eq_iff (hσ x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < σ(x)` everywhere, `IsAcceleratingEra p σ` (`σ + 3 p < 0`) holds iff `ω(x) < -1 / 3`
everywhere. -/
theorem isAcceleratingEra_iff_eosParameter_lt_neg_one_third {p σ : M → ℝ}
    (hσ : ∀ x : M, 0 < σ x) :
    IsAcceleratingEra p σ ↔ ∀ x : M, eosParameter p σ x < -1 / 3 := by
  rw [isAcceleratingEra_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_lt_iff₀ (hσ x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `0 < σ(x)` everywhere, `IsPhantomEra p σ` (`p + σ < 0`) holds iff `ω(x) < -1`
everywhere. -/
theorem isPhantomEra_iff_eosParameter_lt_neg_one {p σ : M → ℝ} (hσ : ∀ x : M, 0 < σ x) :
    IsPhantomEra p σ ↔ ∀ x : M, eosParameter p σ x < -1 := by
  rw [isPhantomEra_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eosParameter_apply, div_lt_iff₀ (hσ x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every phantom-era fluid with positive energy density is also in the accelerating era. -/
theorem IsPhantomEra.isAcceleratingEra {p σ : M → ℝ} (hph : IsPhantomEra p σ)
    (hσ : ∀ x : M, 0 < σ x) : IsAcceleratingEra p σ := fun x ↦ by
  linarith [hph x, hσ x]

/-- When `κ ≠ 0` and `f'(R₀) ≠ 0`, `frAlpha1` vanishes at `x` iff `p(x) + σ(x) = 0`. -/
theorem frAlpha1_eq_zero_iff_p_add_sigma_eq_zero {f : ℝ → ℝ} {κ R₀ : ℝ}
    (hκ : κ ≠ 0) (hf' : deriv f R₀ ≠ 0) (p σ : M → ℝ) (x : M) :
    frAlpha1 f κ R₀ p σ x = 0 ↔ p x + σ x = 0 := by
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  rw [frAlpha1_apply, div_eq_zero_iff, mul_eq_zero]
  simp [hκ2, hf']

/-- When `κ ≠ 0` and `f'(R₀) ≠ 0`, `frAlpha1` vanishes identically iff `(p, σ)` is in the dark
matter era. -/
theorem forall_frAlpha1_eq_zero_iff_isDarkMatterEra {f : ℝ → ℝ} {κ R₀ : ℝ}
    (hκ : κ ≠ 0) (hf' : deriv f R₀ ≠ 0) (p σ : M → ℝ) :
    (∀ x : M, frAlpha1 f κ R₀ p σ x = 0) ↔ IsDarkMatterEra p σ := by
  rw [isDarkMatterEra_iff]
  exact forall_congr' (frAlpha1_eq_zero_iff_p_add_sigma_eq_zero hκ hf' p σ)

/-- When `κ ≠ 0` and `0 < f'(R₀)`, `frAlpha1` is negative everywhere iff `(p, σ)` is in the
phantom era (`p + σ < 0`). -/
theorem forall_frAlpha1_lt_zero_iff_isPhantomEra {f : ℝ → ℝ} {κ R₀ : ℝ}
    (hκ : κ ≠ 0) (hf'_pos : 0 < deriv f R₀) (p σ : M → ℝ) :
    (∀ x : M, frAlpha1 f κ R₀ p σ x < 0) ↔ IsPhantomEra p σ := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  rw [isPhantomEra_iff]
  refine forall_congr' fun x ↦ ?_
  rw [frAlpha1_apply, div_lt_iff₀ hf'_pos, zero_mul, mul_neg_iff]
  exact ⟨fun h ↦ (h.resolve_right fun h2 ↦ absurd h2.1 (not_lt_of_gt hκ2)).2,
    fun h ↦ Or.inl ⟨hκ2, h⟩⟩

/-- In the dark matter era (`p + σ = 0`), `frAlpha1` vanishes everywhere. -/
theorem IsDarkMatterEra.frAlpha1_eq_zero {p σ : M → ℝ} (h : IsDarkMatterEra p σ)
    (f : ℝ → ℝ) (κ R₀ : ℝ) (x : M) : frAlpha1 f κ R₀ p σ x = 0 := by
  rw [frAlpha1_apply, h x, mul_zero, zero_div]

/-- In a stiff matter fluid (`p = σ`), `frAlpha1` simplifies to `2 κ² p(x) / f'(R₀)`. -/
theorem IsStiffMatter.frAlpha1_eq {p σ : M → ℝ} (h : IsStiffMatter p σ)
    (f : ℝ → ℝ) (κ R₀ : ℝ) (x : M) :
    frAlpha1 f κ R₀ p σ x = 2 * κ ^ 2 * p x / deriv f R₀ := by
  rw [frAlpha1_apply, ← h x]
  ring

/-- In a dust matter fluid (`p = 0`), `frAlpha1` simplifies to `κ² σ(x) / f'(R₀)`. -/
theorem IsDustMatter.frAlpha1_eq {p : M → ℝ} (h : IsDustMatter p) (σ : M → ℝ)
    (f : ℝ → ℝ) (κ R₀ : ℝ) (x : M) :
    frAlpha1 f κ R₀ p σ x = κ ^ 2 * σ x / deriv f R₀ := by
  rw [frAlpha1_apply, h x, zero_add]

/-- In a radiation era (`p = σ / 3`), `frAlpha1` simplifies to `4 κ² p(x) / f'(R₀)`. -/
theorem IsRadiationEra.frAlpha1_eq {p σ : M → ℝ} (h : IsRadiationEra p σ)
    (f : ℝ → ℝ) (κ R₀ : ℝ) (x : M) :
    frAlpha1 f κ R₀ p σ x = 4 * κ ^ 2 * p x / deriv f R₀ := by
  have hσ : σ x = 3 * p x := by linarith [h x]
  rw [frAlpha1_apply, hσ]
  ring
end EquationsOfState

section SpatialProjection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Explicit
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ρ : Π x : M, TangentSpace I x)
/-- **Spatial screen projection** `h_x(u) = u + g_x(u, ρ_x) • ρ_x` projecting `T_x M` onto the
`g_x`-orthogonal complement `ρ_x^⊥` of a unit timelike velocity vector `ρ_x`. -/
def spatialProj (x : M) (u : TangentSpace I x) : TangentSpace I x := u + g x u (ρ x) • ρ x
theorem spatialProj_def (x : M) (u : TangentSpace I x) :
    spatialProj g ρ x u = u + g x u (ρ x) • ρ x := rfl
@[simp] theorem spatialProj_zero (x : M) : spatialProj g ρ x 0 = 0 := by simp [spatialProj_def]
/-- Additivity of `spatialProj` in the tangent vector argument. -/
theorem spatialProj_add (x : M) (u v : TangentSpace I x) :
    spatialProj g ρ x (u + v) = spatialProj g ρ x u + spatialProj g ρ x v := by
  simp only [spatialProj_def, map_add, add_apply, add_smul]
  abel
/-- Scalar linearity of `spatialProj` in the tangent vector argument. -/
theorem spatialProj_smul (x : M) (c : ℝ) (u : TangentSpace I x) :
    spatialProj g ρ x (c • u) = c • spatialProj g ρ x u := by
  simp only [spatialProj_def, map_smul, smul_apply, smul_eq_mul, smul_add, mul_smul]
end Explicit

section Implicit
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {ρ : Π x : M, TangentSpace I x}
/-- When `g_x(ρ_x, ρ_x) = -1`, `spatialProj g ρ x u` is `g_x`-orthogonal to `ρ_x` for all `u`. -/
theorem apply_spatialProj_velocity_eq_zero {x : M} (hunit : g x (ρ x) (ρ x) = -1)
    (u : TangentSpace I x) : g x (spatialProj g ρ x u) (ρ x) = 0 := by
  rw [spatialProj_def, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hunit]
  ring
/-- Vectors already `g_x`-orthogonal to `ρ_x` are fixed by `spatialProj`. -/
theorem spatialProj_eq_self_of_ortho {x : M} {u : TangentSpace I x} (hu : g x u (ρ x) = 0) :
    spatialProj g ρ x u = u := by rw [spatialProj_def, hu, zero_smul, add_zero]
/-- When `g_x(ρ_x, ρ_x) = -1`, `spatialProj` annihilates `ρ_x`. -/
theorem spatialProj_velocity_eq_zero {x : M} (hunit : g x (ρ x) (ρ x) = -1) :
    spatialProj g ρ x (ρ x) = 0 := by rw [spatialProj_def, hunit, neg_one_smul, add_neg_cancel]
end Implicit
end SpatialProjection

section Vorticity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Explicit
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ρ : Π x : M, TangentSpace I x)

/-- **Kinematic vorticity 2-form**
`ω_x(u, v) = (1 / 2) (g_x(∇_{h(u)} ρ, h(v)) - g_x(∇_{h(v)} ρ, h(u)))` of a velocity vector field
`ρ`, measuring the antisymmetric covariant derivative of `ρ` on `h = spatialProj`. -/
def vorticityForm (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) *
      (g x (g.leviCivitaConnection ρ x (spatialProj g ρ x u)) (spatialProj g ρ x v) -
        g x (g.leviCivitaConnection ρ x (spatialProj g ρ x v)) (spatialProj g ρ x u)))
    (fun u₁ u₂ v ↦ by
      simp only [spatialProj_add, map_add, add_apply]
      ring)
    (fun c u v ↦ by
      simp only [spatialProj_smul, map_smul, smul_apply, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [spatialProj_add, map_add, add_apply]
      ring)
    (fun c u v ↦ by
      simp only [spatialProj_smul, map_smul, smul_apply, smul_eq_mul]
      ring)
theorem vorticityForm_def (x : M) (u v : TangentSpace I x) :
    vorticityForm g ρ x u v =
      (1 / 2) *
        (g x (g.leviCivitaConnection ρ x (spatialProj g ρ x u)) (spatialProj g ρ x v) -
          g x (g.leviCivitaConnection ρ x (spatialProj g ρ x v)) (spatialProj g ρ x u)) := rfl
@[simp, grind =] theorem vorticityForm_apply (x : M) (u v : TangentSpace I x) :
    vorticityForm g ρ x u v =
      (1 / 2) *
        (g x (g.leviCivitaConnection ρ x (spatialProj g ρ x u)) (spatialProj g ρ x v) -
          g x (g.leviCivitaConnection ρ x (spatialProj g ρ x v)) (spatialProj g ρ x u)) := rfl

/-- Skew-symmetry `ω_x(u, v) = -ω_x(v, u)` of `vorticityForm`. -/
theorem vorticityForm_swap (x : M) (u v : TangentSpace I x) :
    vorticityForm g ρ x u v = -vorticityForm g ρ x v u := by
  simp only [vorticityForm_apply]
  ring

/-- A velocity vector field `ρ` **has vanishing vorticity** (is kinematically irrotational) if its
vorticity 2-form vanishes at every point of `M`. -/
def HasVanishingVorticity : Prop := ∀ x : M, vorticityForm g ρ x = 0
theorem hasVanishingVorticity_def :
    HasVanishingVorticity g ρ ↔ ∀ x : M, vorticityForm g ρ x = 0 := Iff.rfl
@[simp, grind =] theorem hasVanishingVorticity_iff :
    HasVanishingVorticity g ρ ↔ ∀ x : M, vorticityForm g ρ x = 0 := Iff.rfl
end Explicit

section Implicit
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {ρ : Π x : M, TangentSpace I x}

/-- On vectors `u, v ∈ ρ_x^⊥`, `vorticityForm` simplifies directly to
`(1 / 2) (g_x(∇_u ρ, v) - g_x(∇_v ρ, u))`. -/
theorem vorticityForm_apply_of_ortho {x : M} {u v : TangentSpace I x}
    (hu : g x u (ρ x) = 0) (hv : g x v (ρ x) = 0) :
    vorticityForm g ρ x u v =
      (1 / 2) *
        (g x (g.leviCivitaConnection ρ x u) v - g x (g.leviCivitaConnection ρ x v) u) := by
  rw [vorticityForm_apply, spatialProj_eq_self_of_ortho hu, spatialProj_eq_self_of_ortho hv]

/-- **Spatial screen characterization of vanishing vorticity**: when `g_x(ρ_x, ρ_x) = -1`
everywhere, `ρ` has vanishing vorticity iff `g_x(∇_u ρ, v) = g_x(∇_v ρ, u)` for all spatial vectors
`u, v ∈ ρ_x^⊥`. -/
theorem hasVanishingVorticity_iff_ortho (hunit : ∀ x : M, g x (ρ x) (ρ x) = -1) :
    HasVanishingVorticity g ρ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g x u (ρ x) = 0 → g x v (ρ x) = 0 →
          g x (g.leviCivitaConnection ρ x u) v = g x (g.leviCivitaConnection ρ x v) u := by
  rw [hasVanishingVorticity_iff]
  refine ⟨fun h x u v hu hv ↦ ?_, fun hortho x ↦ ?_⟩
  · have h0 : vorticityForm g ρ x u v = 0 := DFunLike.congr_fun (DFunLike.congr_fun (h x) u) v
    rw [vorticityForm_apply_of_ortho hu hv] at h0
    linarith
  · ext u v
    have hu' := apply_spatialProj_velocity_eq_zero (hunit x) u
    have hv' := apply_spatialProj_velocity_eq_zero (hunit x) v
    simp only [vorticityForm_apply, LinearMap.zero_apply,
      hortho x (spatialProj g ρ x u) (spatialProj g ρ x v) hu' hv', sub_self, mul_zero]

/-- Every metric gradient vector field `ρ = grad_g ψ` of a `C^∞` scalar potential `ψ` has
vanishing vorticity, by symmetry of the pseudo-Riemannian Hessian. -/
theorem hasVanishingVorticity_of_eq_lorentzGrad {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hρ : ∀ x : M, ρ x = lorentzGrad g ψ x) :
    HasVanishingVorticity g ρ := by
  have hfun : ρ = lorentzGrad g ψ := funext hρ
  intro x
  ext u v
  simp only [vorticityForm_apply, hfun, ← g.hessian_apply,
    g.hessian_comm hψ x (spatialProj g (lorentzGrad g ψ) x u)
      (spatialProj g (lorentzGrad g ψ) x v),
    LinearMap.zero_apply, sub_self, mul_zero]
end Implicit
end Vorticity

/-! ### 6. Four-Dimensional Minkowski Comoving Perfect Fluid $f(\mathcal{R})$-Gravity Witnesses -/

section MinkowskiComovingWitnesses

/-- The constant comoving unit timelike velocity field `e₀ = (1, 0, 0, 0)` on four-dimensional
Minkowski spacetime `EuclideanSpace ℝ (Fin 4)`. -/
def minkowskiComovingVelocity (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := EuclideanSpace.basisFun (Fin 4) ℝ 0
theorem minkowskiComovingVelocity_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiComovingVelocity x = EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl

/-- `minkowskiComovingVelocity` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contMDiff_minkowskiComovingVelocity : CMDiff ∞ (T% minkowskiComovingVelocity) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- `minkowskiComovingVelocity` is everywhere unit timelike under `minkowskiMetric4`. -/
theorem minkowskiMetric4_minkowskiComovingVelocity_self (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric4 x (minkowskiComovingVelocity x) (minkowskiComovingVelocity x) = -1 := by
  rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply]
  have he0 : NormedSpace.fromTangentSpace x (minkowskiComovingVelocity x) =
      EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
  rw [he0]
  simp

/-- Four-dimensional Minkowski space with `minkowskiComovingVelocity`, pressure `p = -1`, and
energy density `σ = 1` is a genuine perfect fluid spacetime in the dark matter era. -/
theorem isPerfectFluidSpacetime_minkowskiMetric4_comoving :
    IsPerfectFluidSpacetime minkowskiMetric4 minkowskiComovingVelocity
      (fun _ ↦ -1) (fun _ ↦ 1) ∧
    IsDarkMatterEra (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (-1 : ℝ)) (fun _ ↦ 1) :=
  ⟨⟨isLorentzianMetric_minkowskiMetric4, contMDiff_minkowskiComovingVelocity,
    minkowskiMetric4_minkowskiComovingVelocity_self, contMDiff_const, contMDiff_const⟩,
   fun _ ↦ by norm_num⟩

/-- For any quadratic Starobinsky coupling `α : ℝ`, four-dimensional Minkowski space with unit
timelike field `ρ`, `p = -1`, and `σ = 1` obeys `f(R) = starobinskyFR α R + 2` gravity with
`κ = 1`, `R₀ = 0`, `f'(0) = 1 ≠ 0`, and `f''(0) = 2 α`. -/
theorem obeysFRGravity_minkowskiMetric4_starobinsky (α : ℝ)
    (ρ : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    let f : ℝ → ℝ := fun R ↦ starobinskyFR α R + 2
    ObeysFRGravity minkowskiMetric4 f 1
      (perfectFluidStressEnergy minkowskiMetric4 ρ (fun _ ↦ -1) (fun _ ↦ 1)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4),
      minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0) ∧
    deriv f 0 = 1 ∧
    deriv (deriv f) 0 = 2 * α := by
  dsimp only
  let f : ℝ → ℝ := fun R ↦ starobinskyFR α R + 2
  have hderiv : ∀ r : ℝ, deriv f r = 1 + 2 * α * r := fun r ↦
    ((hasDerivAt_starobinskyFR α r).add_const (2 : ℝ)).deriv
  have hd2 : deriv (deriv f) 0 = 2 * α := by
    have hfun : deriv f = fun r : ℝ ↦ 1 + 2 * α * r := funext hderiv
    have hd : HasDerivAt (fun r : ℝ ↦ 1 + 2 * α * r) (2 * α) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * α)).const_add (1 : ℝ)
    rw [hfun, hd.deriv]
  have hsc : ∀ x : EuclideanSpace ℝ (Fin 4),
      minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0 := fun x ↦ by
    rw [minkowskiMetric4_def, scalarCurvature_constNondegenerateMetric]
  refine ⟨?_, hsc, (hderiv 0).trans (by ring), hd2⟩
  rw [obeysFRGravity_const_scalarCurvature_iff ((contDiff_starobinskyFR α).add contDiff_const)
    one_ne_zero hsc]
  intro x u v
  have hric : minkowskiMetric4.leviCivitaConnection.ricciTensor x u v = 0 := by
    rw [minkowskiMetric4_def, ricciTensor_constNondegenerateMetric]
    rfl
  rw [hderiv 0, hric, perfectFluidStressEnergy_apply]
  simp only [starobinskyFR_apply]
  ring

/-- Four-dimensional Minkowski space with `minkowskiComovingVelocity`, `p = -1`, and `σ = 1` obeys
cosmological `f(R) = R + 2` gravity with `κ = 1`, constant scalar curvature `R₀ = 0`, and
`f'(0) = 1 ≠ 0`. -/
theorem obeysFRGravity_minkowskiMetric4_comoving :
    ObeysFRGravity minkowskiMetric4 (fun R ↦ R + 2) 1
      (perfectFluidStressEnergy minkowskiMetric4 minkowskiComovingVelocity
        (fun _ ↦ -1) (fun _ ↦ 1)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4),
      minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0) ∧
    deriv (fun R : ℝ ↦ R + 2) 0 ≠ 0 := by
  obtain ⟨hfR, hsc, hd1, _⟩ :=
    obeysFRGravity_minkowskiMetric4_starobinsky 0 minkowskiComovingVelocity
  have hf_eq : (fun R : ℝ ↦ starobinskyFR 0 R + 2) = fun R : ℝ ↦ R + 2 := by
    funext R
    simp [starobinskyFR_apply]
  rw [hf_eq] at hfR hd1
  exact ⟨hfR, hsc, hd1 ▸ one_ne_zero⟩

/-- `minkowskiComovingVelocity` is parallel on `minkowskiMetric4`. -/
theorem leviCivitaConnection_minkowskiComovingVelocity_eq_zero
    (x : EuclideanSpace ℝ (Fin 4))
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.leviCivitaConnection minkowskiComovingVelocity x w = 0 := by
  let cVec : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun _ ↦ EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hc : HasFDerivAt cVec (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x :=
    hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 4) ℝ 0) x
  have hdiff : DifferentiableAt ℝ cVec x := hc.differentiableAt
  have hmdiff : MDiffAt (T% minkowskiComovingVelocity) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff
  refine (NormedSpace.fromTangentSpace x).injective ?_
  rw [map_zero, minkowskiMetric4_def,
    leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff w]
  have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff
    (NormedSpace.fromTangentSpace x w)
  change NormedSpace.fromTangentSpace x
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) minkowskiComovingVelocity x w) = _
  rw [hc.fderiv, zero_apply] at hf
  exact hf

/-- `minkowskiComovingVelocity` is divergence-free on `minkowskiMetric4`. -/
@[simp, grind =]
theorem divVec_minkowskiComovingVelocity_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    divVec minkowskiMetric4.leviCivitaConnection minkowskiComovingVelocity x = 0 := by
  have h0 : (minkowskiMetric4.leviCivitaConnection minkowskiComovingVelocity x).toLinearMap =
      0 := by
    ext w
    exact leviCivitaConnection_minkowskiComovingVelocity_eq_zero x w
  rw [divVec_def, h0, map_zero]

/-- `minkowskiComovingVelocity` is parallel and therefore has vanishing vorticity on
`minkowskiMetric4`. -/
theorem hasVanishingVorticity_minkowskiComovingVelocity :
    HasVanishingVorticity minkowskiMetric4 minkowskiComovingVelocity := by
  intro x
  ext u v
  simp [vorticityForm_apply, leviCivitaConnection_minkowskiComovingVelocity_eq_zero]

end MinkowskiComovingWitnesses

end Papers.arxiv_2202_03254
