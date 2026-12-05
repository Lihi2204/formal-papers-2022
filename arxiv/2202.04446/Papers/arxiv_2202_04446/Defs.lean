module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v1), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-!
# Core Definitions and Planar Operators for Thermal Wave-Current Coupling

Core definitions, canonical planar carriers on `EuclideanSpace ℝ (Fin 2)`, differential-form
helpers, elliptic `div (ρ ∇)` existence/uniqueness, and the governing equations from
Section 2 of Holm–Hu–Street (`arXiv:2202.04446v1`).

## Main declarations

* `Papers.arxiv_2202_04446.PlanarVec`: horizontal position space `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2202_04446.jacobian2D`: planar Jacobian determinant
  $J(f, g) = \partial_0 f \, \partial_1 g - \partial_1 f \, \partial_0 g$.
* `Papers.arxiv_2202_04446.divRhoGrad`: weighted elliptic divergence $\nabla \cdot (\rho \nabla
  \psi)$.
* `Papers.arxiv_2202_04446.existsUnique_dirichletWeak_divRhoGrad`: unique solvability of
  $-\nabla \cdot (\rho \nabla \psi) = Q_F$ in $H^1_0(\Omega)$ via
  `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`.
* `Papers.arxiv_2202_04446.sharpOneForm`, `Papers.arxiv_2202_04446.spatialDiff`,
  `Papers.arxiv_2202_04446.loopCirculation`: canonical `1`-form operators and line integrals
  via `TauCeti.pathIntegral`.
* `Papers.arxiv_2202_04446.materialDeriv`: Eulerian material derivative
  $\partial_t f + \hat{\mathbf{v}} \cdot \nabla f$.
* `Papers.arxiv_2202_04446.IsLagrangianFlow`,
  `Papers.arxiv_2202_04446.SatisfiesAdvectionLaws`,
  `Papers.arxiv_2202_04446.SatisfiesComVariations`,
  `Papers.arxiv_2202_04446.SatisfiesComEulerLagrange`,
  `Papers.arxiv_2202_04446.SatisfiesTpvSystem`: compiled variational, Euler–Lagrange, and TPV
  systems `\eqref{AdvecQuants}`, `\eqref{var-derivs}`, `\eqref{Q-PV-def}`, and
  `\eqref{PV-sys-Bdyn}`.

## Source correspondence

* Section 2.1, eqs. `\eqref{HP-WCI}`, `\eqref{var-derivs}`,
  `\eqref{AdvecQuants}`, and Section 2.3 eqs. `\eqref{Q-PV-def}`, `\eqref{psi-def}`,
  `\eqref{PV-sys-Bdyn}` of `main.tex` (`arXiv:2202.04446v1`).

## Formalization Notes

In equation `\eqref{var-derivs}` (`main.tex` line 375), the $\delta\zeta$ Euler–Lagrange variation
from `\eqref{HP-WCI}` is printed with $- D \zeta \rho_{\mathrm{ref}}/Fr^2 = 0$; direct variation
of the kinetic-minus-potential action `\eqref{HP-WCI}` yields $+ D \zeta \rho_{\mathrm{ref}}/Fr^2
= 0$, matching `\eqref{wave-eqns}` and `\eqref{PV-sys-Bdyn}`. `SatisfiesComVariations` captures the
literal printed `-` equation, while `SatisfiesComEulerLagrange` uses the corrected `+` sign.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace Manifold

/-! ### Section 1: Planar Carriers, Coordinate Derivatives, Jacobian, and `div (ρ ∇)` -/

/-- Horizontal position space $\mathbb{R}^2$, modeled on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlanarVec : Type := EuclideanSpace ℝ (Fin 2)

/-- Orthonormal basis vector $e_i$ in `PlanarVec`. -/
def planarBasis (i : Fin 2) : PlanarVec := EuclideanSpace.single i 1

lemma planarBasis_def (i : Fin 2) : planarBasis i = EuclideanSpace.single i 1 := (rfl)

@[simp, grind =] lemma planarBasis_apply_same (i : Fin 2) : planarBasis i i = 1 := by
  simp [planarBasis_def]

@[simp, grind =] lemma planarBasis_apply_ne {i j : Fin 2} (h : i ≠ j) : planarBasis i j = 0 := by
  simp [planarBasis_def, h.symm]

/-- Spatial partial derivative $\partial_i f(r) = Df(r)(e_i)$ of a scalar field. -/
def partialSpace (i : Fin 2) (f : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  fderiv ℝ f r (planarBasis i)

lemma partialSpace_def (i : Fin 2) (f : PlanarVec → ℝ) (r : PlanarVec) :
    partialSpace i f r = fderiv ℝ f r (planarBasis i) := (rfl)

@[simp, grind =] lemma partialSpace_apply (i : Fin 2) (f : PlanarVec → ℝ) (r : PlanarVec) :
    partialSpace i f r = fderiv ℝ f r (EuclideanSpace.single i 1) := by
  simp [partialSpace_def, planarBasis_def]

/-- Time partial derivative $\partial_t f(t, r)$ of a time-dependent scalar or vector field. -/
def partialTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → PlanarVec → F) (t : ℝ) (r : PlanarVec) : F :=
  deriv (fun s ↦ f s r) t

lemma partialTime_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → PlanarVec → F) (t : ℝ) (r : PlanarVec) :
    partialTime f t r = deriv (fun s ↦ f s r) t := (rfl)

@[simp, grind =] lemma partialTime_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → PlanarVec → F) (t : ℝ) (r : PlanarVec) :
    partialTime f t r = deriv (fun s ↦ f s r) t := (rfl)

/-- Coordinate expansion of the Euclidean gradient on `PlanarVec`. -/
lemma gradient_coord (f : PlanarVec → ℝ) (r : PlanarVec) (i : Fin 2) :
    gradient f r i = partialSpace i f r := by
  have h : ⟪gradient f r, planarBasis i⟫_ℝ = fderiv ℝ f r (planarBasis i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [partialSpace_def, ← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [planarBasis_def]

/-- Planar inner product in terms of coordinate components. -/
lemma inner_planarVec_eq (u v : PlanarVec) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Extensionality for `PlanarVec` by coordinates `0` and `1`. -/
lemma planarVec_ext {u v : PlanarVec} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Eulerian material derivative $(\partial_t + \hat{\mathbf{v}} \cdot \nabla) f$ at $(t, r)$. -/
def materialDeriv (v : ℝ → PlanarVec → PlanarVec) (f : ℝ → PlanarVec → ℝ)
    (t : ℝ) (r : PlanarVec) : ℝ :=
  partialTime f t r + ⟪v t r, gradient (f t) r⟫_ℝ

lemma materialDeriv_def (v : ℝ → PlanarVec → PlanarVec) (f : ℝ → PlanarVec → ℝ) :
    materialDeriv v f = fun t r ↦ partialTime f t r + ⟪v t r, gradient (f t) r⟫_ℝ := (rfl)

@[simp, grind =] lemma materialDeriv_apply (v : ℝ → PlanarVec → PlanarVec)
    (f : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    materialDeriv v f t r = partialTime f t r + ⟪v t r, gradient (f t) r⟫_ℝ := (rfl)

/-- The 2D Jacobian determinant $J(f, g) = \partial_0 f \, \partial_1 g - \partial_1 f \,
\partial_0 g = \langle \nabla^\perp f, \nabla g \rangle$. -/
def jacobian2D (f g : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  ⟪perpGrad2D f r, gradient g r⟫_ℝ

lemma jacobian2D_def (f g : PlanarVec → ℝ) :
    jacobian2D f g = fun r ↦ ⟪perpGrad2D f r, gradient g r⟫_ℝ := (rfl)

@[grind =] lemma jacobian2D_apply (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f g r = ⟪perpGrad2D f r, gradient g r⟫_ℝ := (rfl)

/-- Explicit partial-derivative formula $J(f, g) = \partial_x f \, \partial_y g - \partial_y f \,
\partial_x g$. -/
theorem jacobian2D_eq_partials (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f g r =
      partialSpace 0 f r * partialSpace 1 g r - partialSpace 1 f r * partialSpace 0 g r := by
  rw [jacobian2D_apply, inner_planarVec_eq, perpGrad2D_apply_zero, perpGrad2D_apply_one,
    gradient_coord f r 0, gradient_coord f r 1, gradient_coord g r 0, gradient_coord g r 1]
  ring

/-- Antisymmetry $J(f, g) = -J(g, f)$. -/
theorem jacobian2D_swap (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f g r = -jacobian2D g f r := by
  simp only [jacobian2D_eq_partials]; ring

/-- Self-vanishing $J(f, f) = 0$. -/
@[simp, grind =] theorem jacobian2D_self (f : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f f r = 0 := by
  simp only [jacobian2D_eq_partials]; ring

/-- Vanishing of $J(c, g)$ for a constant function $c$. -/
@[simp] theorem jacobian2D_const_left (c : ℝ) (g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D (fun _ ↦ c) g r = 0 := by
  simp [jacobian2D_apply]

/-- Vanishing of $J(f, c)$ for a constant function $c$. -/
@[simp] theorem jacobian2D_const_right (f : PlanarVec → ℝ) (c : ℝ) (r : PlanarVec) :
    jacobian2D f (fun _ ↦ c) r = 0 := by
  rw [jacobian2D_swap, jacobian2D_const_left, neg_zero]

/-- For a stream-function velocity $\hat{\mathbf{v}} = \nabla^\perp \psi$, directional advection
$\hat{\mathbf{v}} \cdot \nabla f$ equals $J(\psi, f)$. -/
theorem inner_perpGrad2D_gradient_eq_jacobian2D (ψ f : PlanarVec → ℝ) (r : PlanarVec) :
    ⟪perpGrad2D ψ r, gradient f r⟫_ℝ = jacobian2D ψ f r := by
  rw [jacobian2D_apply]

/-- Material derivative along a stream-function flow $\hat{\mathbf{v}} = \nabla^\perp \psi$ equals
$\partial_t f + J(\psi, f)$. -/
theorem materialDeriv_perpGrad2D_eq (ψ : ℝ → PlanarVec → ℝ) (f : ℝ → PlanarVec → ℝ)
    (t : ℝ) (r : PlanarVec) :
    materialDeriv (fun s ↦ perpGrad2D (ψ s)) f t r =
      partialTime f t r + jacobian2D (ψ t) (f t) r := by
  rw [materialDeriv_apply, jacobian2D_apply]

/-- Weighted elliptic divergence operator $\nabla \cdot (\rho \nabla \psi)$. -/
def divRhoGrad (ρ ψ : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  pointwiseDiv (fun y ↦ ρ y • gradient ψ y) r

lemma divRhoGrad_def (ρ ψ : PlanarVec → ℝ) :
    divRhoGrad ρ ψ = fun r ↦ pointwiseDiv (fun y ↦ ρ y • gradient ψ y) r := (rfl)

@[simp, grind =] lemma divRhoGrad_apply (ρ ψ : PlanarVec → ℝ) (r : PlanarVec) :
    divRhoGrad ρ ψ r = pointwiseDiv (fun y ↦ ρ y • gradient ψ y) r := (rfl)

/-- On $C^2$ fields, `divRhoGrad ρ ψ` matches `∇ · (ρ ∇ψ) = ρ Δψ + ⟨∇ρ, ∇ψ⟩` and equals the
scalar curl of `ρ ∇^⊥ ψ`. -/
theorem divRhoGrad_eq_scalarCurl2D_smul_perpGrad2D {ρ ψ : PlanarVec → ℝ} {r : PlanarVec}
    (hρ : DifferentiableAt ℝ ρ r) (hψ : ContDiffAt ℝ 2 ψ r) :
    divRhoGrad ρ ψ r = scalarCurl2D (fun y ↦ ρ y • perpGrad2D ψ y) r := by
  have hgrad_diff : DifferentiableAt ℝ (gradient ψ) r := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ ψ) r :=
      hψ.fderiv_right (m := 1) (by norm_num)
    exact ((InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.differentiableAt.comp
      r (hf.differentiableAt one_ne_zero))
  have heq : (fun y ↦ ρ y • perpGrad2D ψ y) =
      EuclideanSpace.rotQuarterFinTwoₗᵢ ∘ (fun y ↦ ρ y • gradient ψ y) := by
    ext y i
    simp [perpGrad2D_def]
  rw [heq, scalarCurl2D_def, divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq]
  have hG : DifferentiableAt ℝ (fun y ↦ ρ y • gradient ψ y) r := hρ.smul hgrad_diff
  have hcomp : ∀ i : Fin 2, fderiv ℝ (EuclideanSpace.rotQuarterFinTwoₗᵢ ∘
      (fun y ↦ ρ y • gradient ψ y)) r (EuclideanSpace.single i 1) =
      EuclideanSpace.rotQuarterFinTwoₗᵢ
        (fderiv ℝ (fun y ↦ ρ y • gradient ψ y) r (EuclideanSpace.single i 1)) := fun i ↦ by
    have hd :=
      (EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.hasFDerivAt.comp r
        hG.hasFDerivAt).fderiv
    change (fderiv ℝ (EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap ∘
      (fun y ↦ ρ y • gradient ψ y)) r) (EuclideanSpace.single i 1) = _
    rw [hd]
    rfl
  rw [hcomp 0, hcomp 1, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero]
  ring

/-- Existence and uniqueness of the weak Dirichlet solution $\psi \in H^1_0(\Omega)$ to
$-\nabla \cdot (\rho \nabla \psi) = f$ on a bounded open set $\Omega \subseteq B(z, R)$ for
uniformly positive bounded density $\lambda \le \rho \le \Lambda$ (`\eqref{psi-def}`). -/
theorem existsUnique_dirichletWeak_divRhoGrad
    {Ω : Opens PlanarVec} {ρ : PlanarVec → ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hρ_meas : AEStronglyMeasurable ρ (volume.restrict (Ω : Set PlanarVec)))
    (hρ_bnd : ∀ r ∈ (Ω : Set PlanarVec), lam ≤ ρ r ∧ ρ r ≤ Lam)
    {z : PlanarVec} {R : ℝ} (hball : (Ω : Set PlanarVec) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set PlanarVec))) :
    ∃! ψ : W1p0 volume Ω 2,
      IsWeakSolutionDirichlet (fun r ↦ ρ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f ψ := by
  have hell : UniformlyEllipticOn (Ω : Set PlanarVec)
      (fun r ↦ ρ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) lam Lam :=
    uniformlyEllipticOn_smul_one (Ω : Set PlanarVec) ρ hlam hlamLam (fun _ hx ↦ hρ_bnd _ hx)
  have ha : AEStronglyMeasurable (fun r ↦ ρ r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (volume.restrict (Ω : Set PlanarVec)) :=
    hρ_meas.smul aestronglyMeasurable_const
  have hb : AEStronglyMeasurable (fun _ : PlanarVec ↦ (0 : PlanarVec))
      (volume.restrict (Ω : Set PlanarVec)) := aestronglyMeasurable_const
  have hc : AEStronglyMeasurable (fun _ : PlanarVec ↦ (0 : ℝ))
      (volume.restrict (Ω : Set PlanarVec)) := aestronglyMeasurable_const
  have hsmall : (0 : ℝ) * (2 * R) < lam := by simpa using hlam
  exact hell.existsUnique_isWeakSolutionDirichlet_of_subset_ball (gamma := 0)
    ha hb hc (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball hsmall f

/-! ### Section 2: Differential Forms on `PlanarVec` and Line Integrals -/

/-- The flat differential `1`-form $v^\flat = v \cdot d\mathbf{r}$ associated to a planar vector
field $v : \mathbb{R}^2 \to \mathbb{R}^2$. -/
def sharpOneForm (v : PlanarVec → PlanarVec) :
    PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
  fun r ↦ ofSubsingletonLIE (0 : Fin 1) (innerSL ℝ (v r))

lemma sharpOneForm_def (v : PlanarVec → PlanarVec) :
    sharpOneForm v = fun r ↦ ofSubsingletonLIE (0 : Fin 1) (innerSL ℝ (v r)) := (rfl)

@[simp, grind =] lemma sharpOneForm_apply (v : PlanarVec → PlanarVec) (r : PlanarVec)
    (ξ : Fin 1 → PlanarVec) :
    sharpOneForm v r ξ = ⟪v r, ξ 0⟫_ℝ := by
  rw [sharpOneForm_def]
  simp [ofSubsingletonLIE]

lemma sharpOneForm_apply_const (v : PlanarVec → PlanarVec) (r ξ : PlanarVec) :
    sharpOneForm v r (fun _ ↦ ξ) = ⟪v r, ξ⟫_ℝ :=
  sharpOneForm_apply v r (fun _ ↦ ξ)

/-- The exterior differential $df$ of a scalar field $f : \mathbb{R}^2 \to \mathbb{R}$ as a flat
`1`-form, wrapping `TauCeti.differentialOneForm`. -/
def spatialDiff (f : PlanarVec → ℝ) :
    PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
  TauCeti.differentialOneForm ℝ f

lemma spatialDiff_def (f : PlanarVec → ℝ) :
    spatialDiff f = TauCeti.differentialOneForm ℝ f := (rfl)

@[simp, grind =] lemma spatialDiff_apply (f : PlanarVec → ℝ) (r : PlanarVec)
    (ξ : Fin 1 → PlanarVec) :
    spatialDiff f r ξ = fderiv ℝ f r (ξ 0) := by
  rw [spatialDiff_def]
  exact TauCeti.differentialOneForm_apply f r ξ

lemma spatialDiff_apply_const (f : PlanarVec → ℝ) (r ξ : PlanarVec) :
    spatialDiff f r (fun _ ↦ ξ) = fderiv ℝ f r ξ :=
  spatialDiff_apply f r (fun _ ↦ ξ)

/-- Gradient pairing form of `spatialDiff`: $(df)_r(\xi) = \langle \nabla f(r), \xi \rangle$. -/
theorem spatialDiff_eq_sharpOneForm_gradient (f : PlanarVec → ℝ) :
    spatialDiff f = sharpOneForm (gradient f) := by
  funext r
  ext ξ
  simp only [spatialDiff_apply, sharpOneForm_apply, inner_gradient_left]

/-- Exactness of `spatialDiff`: $d(df) = 0$ at every $C^2$ point. -/
theorem extDeriv_spatialDiff_eq_zero {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) :
    extDeriv (spatialDiff f) r = 0 := by
  rw [spatialDiff_def]
  exact extDeriv_differentialOneForm_apply_eq_zero (hf.isSymmSndFDerivAt (by norm_num))

/-- The planar area `2`-form coefficient $\alpha(e_0, e_1)$ on `PlanarVec`. -/
def areaFormCoeff (α : PlanarVec → PlanarVec [⋀^Fin 2]→L[ℝ] ℝ) (r : PlanarVec) : ℝ :=
  α r ![planarBasis 0, planarBasis 1]

lemma areaFormCoeff_def (α : PlanarVec → PlanarVec [⋀^Fin 2]→L[ℝ] ℝ) (r : PlanarVec) :
    areaFormCoeff α r = α r ![planarBasis 0, planarBasis 1] := (rfl)

@[simp, grind =] lemma areaFormCoeff_apply (α : PlanarVec → PlanarVec [⋀^Fin 2]→L[ℝ] ℝ)
    (r : PlanarVec) :
    areaFormCoeff α r = α r ![planarBasis 0, planarBasis 1] := (rfl)

/-- Area-form coefficient of the wedge $df \wedge dg$ equals the 2D Jacobian $J(f, g)$. -/
theorem areaFormCoeff_wedge_spatialDiff (f g : PlanarVec → ℝ) (r : PlanarVec) :
    areaFormCoeff (fun y ↦ wedge (spatialDiff f y) (spatialDiff g y)) r = jacobian2D f g r := by
  rw [areaFormCoeff_apply, wedge_apply_one_one, spatialDiff_apply, spatialDiff_apply,
    spatialDiff_apply, spatialDiff_apply, jacobian2D_eq_partials]
  rfl

/-- Area-form coefficient of $d(v^\flat)$ equals the 2D scalar curl $\mathrm{curl}_{2\mathrm{D}} v$.
-/
theorem areaFormCoeff_extDeriv_sharpOneForm {v : PlanarVec → PlanarVec} {r : PlanarVec}
    (hv : DifferentiableAt ℝ v r) :
    areaFormCoeff (extDeriv (sharpOneForm v)) r = scalarCurl2D v r := by
  have hsh : DifferentiableAt ℝ (sharpOneForm v) r := by
    rw [sharpOneForm_def]
    let L : (PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    exact (L.differentiableAt.comp r ((innerSL ℝ).differentiableAt.comp r hv))
  rw [areaFormCoeff_apply, extDeriv_apply_pair_of_differentiableAt hsh]
  simp only [sharpOneForm_apply]
  have hdot : ∀ (e : PlanarVec),
      fderiv ℝ (fun y ↦ ⟪v y, e⟫_ℝ) r = (innerSL ℝ e).comp (fderiv ℝ v r) := fun e ↦ by
    have hd := ((innerSL ℝ e).hasFDerivAt.comp r hv.hasFDerivAt).fderiv
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hd
  rw [hdot (planarBasis 1), hdot (planarBasis 0)]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, planarBasis_def]
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp [scalarCurl2D_def]

/-- Partial time derivative of a time-dependent flat `1`-form $\omega : \mathbb{R} \to
\mathbb{R}^2 \to \Lambda^1(\mathbb{R}^2)$ at $(t, r)$. -/
def partialTimeForm (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (t : ℝ) (r : PlanarVec) : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
  deriv (fun s ↦ ω s r) t

lemma partialTimeForm_def (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (t : ℝ) (r : PlanarVec) :
    partialTimeForm ω t r = deriv (fun s ↦ ω s r) t := (rfl)

theorem partialTimeForm_apply {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {t : ℝ} {r : PlanarVec} (hω : DifferentiableAt ℝ (fun s ↦ ω s r) t) (ξ : PlanarVec) :
    partialTimeForm ω t r (fun _ ↦ ξ) = deriv (fun s ↦ ω s r (fun _ ↦ ξ)) t := by
  let ev : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ PlanarVec ℝ (fun _ ↦ ξ)
  have hev : (fun s ↦ ω s r (fun _ ↦ ξ)) = ev ∘ (fun s ↦ ω s r) := rfl
  rw [partialTimeForm_def, hev, (ev.hasFDerivAt.comp_hasDerivAt t hω.hasDerivAt).deriv]
  rfl

/-- Convected (Eulerian) form derivative
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})\omega$ of a time-dependent flat `1`-form $\omega$.
-/
def eulerianFormDeriv (v : ℝ → PlanarVec → PlanarVec)
    (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (t : ℝ) (r : PlanarVec) : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
  partialTimeForm ω t r + lieDerivForm (v t) (ω t) r

lemma eulerianFormDeriv_def (v : ℝ → PlanarVec → PlanarVec)
    (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ) (r : PlanarVec) :
    eulerianFormDeriv v ω t r = partialTimeForm ω t r + lieDerivForm (v t) (ω t) r := (rfl)

@[simp, grind =] lemma eulerianFormDeriv_apply (v : ℝ → PlanarVec → PlanarVec)
    (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ) (r : PlanarVec)
    (ξ : Fin 1 → PlanarVec) :
    eulerianFormDeriv v ω t r ξ =
      partialTimeForm ω t r ξ + lieDerivForm (v t) (ω t) r ξ := by
  rw [eulerianFormDeriv_def]
  rfl

lemma eulerianFormDeriv_apply_const (v : ℝ → PlanarVec → PlanarVec)
    (ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ) (r ξ : PlanarVec) :
    eulerianFormDeriv v ω t r (fun _ ↦ ξ) =
      partialTimeForm ω t r (fun _ ↦ ξ) + lieDerivForm (v t) (ω t) r (fun _ ↦ ξ) :=
  eulerianFormDeriv_apply v ω t r (fun _ ↦ ξ)

/-- Line circulation $\oint_\gamma \omega$ of a flat `1`-form $\omega$ on `PlanarVec` along a curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ over $[a, b]$, implemented via `TauCeti.pathIntegral`. -/
def loopCirculation (ω : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (γ : ℝ → PlanarVec) (a b : ℝ) : ℝ :=
  pathIntegral (I := 𝓘(ℝ, PlanarVec)) ω γ a b

lemma loopCirculation_def (ω : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (γ : ℝ → PlanarVec) (a b : ℝ) :
    loopCirculation ω γ a b = pathIntegral (I := 𝓘(ℝ, PlanarVec)) ω γ a b := (rfl)

/-- Over the model space `𝓘(ℝ, PlanarVec)`, `loopCirculation` equals the interval integral of
$\omega(\gamma(s))(\gamma'(s))$. -/
theorem loopCirculation_eq_integral (ω : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)
    (γ : ℝ → PlanarVec) (a b : ℝ) :
    loopCirculation ω γ a b = ∫ s in a..b, ω (γ s) (fun _ ↦ deriv γ s) := by
  rw [loopCirculation_def]
  let ω' : RoughForm 𝓘(ℝ, PlanarVec) PlanarVec ℝ 1 := ω
  change pathIntegral (I := 𝓘(ℝ, PlanarVec)) ω' γ a b = _
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ω (γ s) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, PlanarVec) γ s) = _
  rw [Manifold.curveVelocity_eq_deriv]

/-- On closed $C^1$ loops ($\gamma(a) = \gamma(b)$), the circulation of an exact `1`-form $df$
vanishes. -/
theorem loopCirculation_spatialDiff_eq_zero {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → PlanarVec} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hclosed : γ a = γ b) :
    loopCirculation (spatialDiff f) γ a b = 0 := by
  rw [loopCirculation_def, spatialDiff_def, differentialOneForm_eq_extDeriv]
  have hf' : ContMDiff 𝓘(ℝ, PlanarVec) 𝓘(ℝ, ℝ) 1 f := hf.contMDiff
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, PlanarVec) 1 γ := hγ.contMDiff
  have hpi := pathIntegral_mextDeriv_ofFunction (I := 𝓘(ℝ, PlanarVec)) hf' hγ' a b
  have hform : (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, PlanarVec) f) :
      RoughForm 𝓘(ℝ, PlanarVec) PlanarVec ℝ 1) =
      (extDeriv (fun x ↦ constOfIsEmpty ℝ PlanarVec (Fin 0) (f x)) :
        RoughForm 𝓘(ℝ, PlanarVec) PlanarVec ℝ 1) := by
    funext x
    rw [extDeriv_constOfIsEmpty]
    ext v
    have h1 : (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, PlanarVec) f) x) v =
        (mfderiv 𝓘(ℝ, PlanarVec) 𝓘(ℝ, ℝ) f x) (v 0) := by
      have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hv]
      exact mextDeriv_ofFunction_apply f x (v 0)
    have h2 : ((ofSubsingleton ℝ PlanarVec ℝ (0 : Fin 1)) (fderiv ℝ f x))
        (fun i : Fin 1 ↦ (v i : PlanarVec)) =
        fderiv ℝ f x (v 0) := by
      have hv : (fun i : Fin 1 ↦ (v i : PlanarVec)) = fun _ ↦ (v 0 : PlanarVec) :=
        funext fun i ↦ by fin_cases i; rfl
      rw [hv]
      rfl
    change (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, PlanarVec) f) x) v =
      ((ofSubsingleton ℝ PlanarVec ℝ (0 : Fin 1)) (fderiv ℝ f x))
        (fun i : Fin 1 ↦ (v i : PlanarVec))
    rw [h1, h2]
    change (mfderiv 𝓘(ℝ, PlanarVec) 𝓘(ℝ, ℝ) f x) (v 0) = fderiv ℝ f x (v 0)
    rw [mfderiv_eq_fderiv]
    rfl
  change pathIntegral (I := 𝓘(ℝ, PlanarVec))
    ((extDeriv (fun x ↦ constOfIsEmpty ℝ PlanarVec (Fin 0) (f x)) :
      RoughForm 𝓘(ℝ, PlanarVec) PlanarVec ℝ 1)) γ a b = 0
  rw [← hform, hpi, hclosed, sub_self]

/-! ### Section 3: Composition-of-Maps Parameters, Flow, Advected Quantities, and PDE Systems -/

/-- Dimensionless physical parameters for the thermal wave-current C$\circ$M model:
vertical-to-horizontal aspect ratio $\sigma$, Froude number $Fr$, and positive reference density
$\rho_{\mathrm{ref}}$. -/
@[ext] structure ComParams where
  /-- Aspect ratio $\sigma = [H]/[L]$ (`\eqref{HP-WCI}`). -/
  sigma : ℝ
  /-- Froude number $Fr$ (`\eqref{FrBV-def}`). -/
  froude : ℝ
  /-- Constant positive reference buoyancy/density $\rho_{\mathrm{ref}}$ (`\eqref{rho-term}`). -/
  rhoRef : ℝ
  /-- Nonzero aspect ratio assumption $\sigma \ne 0$. -/
  hsigma : sigma ≠ 0
  /-- Nonzero Froude number assumption $Fr \ne 0$. -/
  hfroude : froude ≠ 0
  /-- Positivity of reference density $0 < \rho_{\mathrm{ref}}$. -/
  hrhoRef : 0 < rhoRef

/-- Horizontal flow map $\phi_t : \mathbb{R}^2 \to \mathbb{R}^2$ generated by the Eulerian
horizontal velocity $\hat{\mathbf{v}}_t$, satisfying $\partial_t \phi_t(r_0) =
\hat{\mathbf{v}}_t(\phi_t(r_0))$ (`\eqref{sec: CoM intro}`). -/
def IsLagrangianFlow (φ : ℝ → PlanarVec → PlanarVec) (v : ℝ → PlanarVec → PlanarVec)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r₀ : PlanarVec,
    HasDerivAt (fun s ↦ φ s r₀) (v t (φ t r₀)) t ∧
    HasDerivAt (fun s ↦ fderiv ℝ (φ s) r₀)
      (fderiv ℝ (v t) (φ t r₀) ∘L fderiv ℝ (φ t) r₀) t

theorem isLagrangianFlow_iff {φ : ℝ → PlanarVec → PlanarVec}
    {v : ℝ → PlanarVec → PlanarVec} {I : Set ℝ} :
    IsLagrangianFlow φ v I ↔
      ∀ t ∈ I, ∀ r₀ : PlanarVec,
        HasDerivAt (fun s ↦ φ s r₀) (v t (φ t r₀)) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (φ s) r₀)
          (fderiv ℝ (v t) (φ t r₀) ∘L fderiv ℝ (φ t) r₀) t := Iff.rfl

/-- Specific kinetic energy density $\widetilde{\varpi} = \frac{1}{2}(|\hat{\mathbf{v}}|^2 +
\sigma^2 \widehat{w}^2)$ (`\eqref{var-derivs}`). -/
def specificKineticEnergy (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (wHat : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : ℝ :=
  (1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * wHat t r ^ 2)

lemma specificKineticEnergy_def (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (wHat : ℝ → PlanarVec → ℝ) :
    specificKineticEnergy P v wHat =
      fun t r ↦ (1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * wHat t r ^ 2) := (rfl)

@[simp, grind =] lemma specificKineticEnergy_apply (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (wHat : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    specificKineticEnergy P v wHat t r =
      (1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * wHat t r ^ 2) := (rfl)

/-- Bernoulli modified pressure $\widetilde{p} = p + \frac{\rho_{\mathrm{ref}}\,\zeta^2}{2 Fr^2}$
(`\eqref{var-derivs}`). -/
def modifiedPressure (P : ComParams) (p ζ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : ℝ :=
  p t r + P.rhoRef * ζ t r ^ 2 / (2 * P.froude ^ 2)

lemma modifiedPressure_def (P : ComParams) (p ζ : ℝ → PlanarVec → ℝ) :
    modifiedPressure P p ζ =
      fun t r ↦ p t r + P.rhoRef * ζ t r ^ 2 / (2 * P.froude ^ 2) := (rfl)

@[simp, grind =] lemma modifiedPressure_apply (P : ComParams) (p ζ : ℝ → PlanarVec → ℝ)
    (t : ℝ) (r : PlanarVec) :
    modifiedPressure P p ζ t r = p t r + P.rhoRef * ζ t r ^ 2 / (2 * P.froude ^ 2) := (rfl)

/-- Specific kinetic energy written in TPV coordinates $(\psi, \widetilde{w}, \rho)$ with
$\hat{\mathbf{v}} = \nabla^\perp \psi$ and $\widetilde{w} = \rho \widehat{w}$
(`\eqref{FS-diag-brkt-tau-B}`). -/
def specificKineticEnergyTpv (P : ComParams) (ψ wTilde ρ : ℝ → PlanarVec → ℝ)
    (t : ℝ) (r : PlanarVec) : ℝ :=
  (1 / 2 : ℝ) * (‖gradient (ψ t) r‖ ^ 2 + P.sigma ^ 2 * wTilde t r ^ 2 / ρ t r ^ 2)

lemma specificKineticEnergyTpv_def (P : ComParams) (ψ wTilde ρ : ℝ → PlanarVec → ℝ) :
    specificKineticEnergyTpv P ψ wTilde ρ =
      fun t r ↦
        (1 / 2 : ℝ) * (‖gradient (ψ t) r‖ ^ 2 + P.sigma ^ 2 * wTilde t r ^ 2 / ρ t r ^ 2) := (rfl)

@[simp, grind =] lemma specificKineticEnergyTpv_apply (P : ComParams)
    (ψ wTilde ρ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    specificKineticEnergyTpv P ψ wTilde ρ t r =
      (1 / 2 : ℝ) * (‖gradient (ψ t) r‖ ^ 2 + P.sigma ^ 2 * wTilde t r ^ 2 / ρ t r ^ 2) := (rfl)

/-- On divergence-free stream velocity $\hat{\mathbf{v}} = \nabla^\perp \psi$ with $\widetilde{w} =
\rho \widehat{w}$ and $\rho(t, r) \ne 0$, `specificKineticEnergy` agrees with
`specificKineticEnergyTpv`. -/
theorem specificKineticEnergy_eq_tpv {P : ComParams} {ψ wHat wTilde ρ : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hρ : ρ t r ≠ 0) (hw : wTilde t r = ρ t r * wHat t r) :
    specificKineticEnergy P (fun s ↦ perpGrad2D (ψ s)) wHat t r =
      specificKineticEnergyTpv P ψ wTilde ρ t r := by
  simp only [specificKineticEnergy_apply, specificKineticEnergyTpv_apply, perpGrad2D_def,
    LinearIsometryEquiv.norm_map, hw]
  field_simp [hρ]

/-- Advection equations for areal Jacobian $D$ and buoyancy $\rho$ (`\eqref{AdvecQuants}`),
together with incompressibility $D = 1$ and $\nabla \cdot \hat{\mathbf{v}} = 0$. -/
def SatisfiesAdvectionLaws (v : ℝ → PlanarVec → PlanarVec) (D ρ : ℝ → PlanarVec → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r : PlanarVec,
    DifferentiableAt ℝ (v t) r ∧
    DifferentiableAt ℝ (D t) r ∧
    DifferentiableAt ℝ (ρ t) r ∧
    DifferentiableAt ℝ (fun s ↦ D s r) t ∧
    DifferentiableAt ℝ (fun s ↦ ρ s r) t ∧
    D t r = 1 ∧
    pointwiseDiv (v t) r = 0 ∧
    partialTime D t r + pointwiseDiv (fun y ↦ D t y • v t y) r = 0 ∧
    materialDeriv v ρ t r = 0

theorem satisfiesAdvectionLaws_iff {v : ℝ → PlanarVec → PlanarVec} {D ρ : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} :
    SatisfiesAdvectionLaws v D ρ I ↔
      ∀ t ∈ I, ∀ r : PlanarVec,
        DifferentiableAt ℝ (v t) r ∧
        DifferentiableAt ℝ (D t) r ∧
        DifferentiableAt ℝ (ρ t) r ∧
        DifferentiableAt ℝ (fun s ↦ D s r) t ∧
        DifferentiableAt ℝ (fun s ↦ ρ s r) t ∧
        D t r = 1 ∧
        pointwiseDiv (v t) r = 0 ∧
        partialTime D t r + pointwiseDiv (fun y ↦ D t y • v t y) r = 0 ∧
        materialDeriv v ρ t r = 0 := Iff.rfl

/-- Variational relations literally as printed in `\eqref{var-derivs}` (`main.tex` line 375, with
$- D \zeta \rho_{\mathrm{ref}} / Fr^2 = 0$ in the $\delta\zeta$ equation) together with the
Euler–Poincaré equation `\eqref{EPeqn}`--`\eqref{EPeqn-simp1}` for the C$\circ$M model. -/
def SatisfiesComVariations (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ wHat D ρ p : ℝ → PlanarVec → ℝ) (I : Set ℝ) : Prop :=
  SatisfiesAdvectionLaws v D ρ I ∧
  (∀ t ∈ I, ∀ r : PlanarVec,
    ρ t r ≠ 0 ∧
    ContDiffAt ℝ 2 (v t) r ∧
    ContDiffAt ℝ 2 (ζ t) r ∧
    ContDiffAt ℝ 2 (wHat t) r ∧
    DifferentiableAt ℝ (p t) r ∧
    DifferentiableAt ℝ (fun s ↦ v s r) t ∧
    DifferentiableAt ℝ (fun s ↦ ζ s r) t ∧
    DifferentiableAt ℝ (fun s ↦ wHat s r) t ∧
    materialDeriv v ζ t r = wHat t r ∧
    partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
      pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r -
      D t r * (ζ t r * P.rhoRef / P.froude ^ 2) = 0 ∧
    eulerianFormDeriv v (fun s y ↦
      sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
        modifiedPressure P p ζ t y) r -
      (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r)

theorem satisfiesComVariations_iff {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} :
    SatisfiesComVariations P v ζ wHat D ρ p I ↔
      SatisfiesAdvectionLaws v D ρ I ∧
      (∀ t ∈ I, ∀ r : PlanarVec,
        ρ t r ≠ 0 ∧
        ContDiffAt ℝ 2 (v t) r ∧
        ContDiffAt ℝ 2 (ζ t) r ∧
        ContDiffAt ℝ 2 (wHat t) r ∧
        DifferentiableAt ℝ (p t) r ∧
        DifferentiableAt ℝ (fun s ↦ v s r) t ∧
        DifferentiableAt ℝ (fun s ↦ ζ s r) t ∧
        DifferentiableAt ℝ (fun s ↦ wHat s r) t ∧
        materialDeriv v ζ t r = wHat t r ∧
        partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
          pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r -
          D t r * (ζ t r * P.rhoRef / P.froude ^ 2) = 0 ∧
        eulerianFormDeriv v (fun s y ↦
          sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
          (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
            modifiedPressure P p ζ t y) r -
          (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r) := Iff.rfl

/-- Corrected Euler–Lagrange variational relations for the C$\circ$M model from Hamilton's
principle `\eqref{HP-WCI}`: identical to `SatisfiesComVariations` except the $\delta\zeta$
Euler–Lagrange equation carries $+ D (\zeta \rho_{\mathrm{ref}} / Fr^2) = 0$, matching direct
variation of `\eqref{HP-WCI}` as well as `\eqref{wave-eqns}`, `\eqref{eq:momap-dyn wcifs}`, and
`\eqref{PV-sys-Bdyn}`. -/
def SatisfiesComEulerLagrange (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ wHat D ρ p : ℝ → PlanarVec → ℝ) (I : Set ℝ) : Prop :=
  SatisfiesAdvectionLaws v D ρ I ∧
  (∀ t ∈ I, ∀ r : PlanarVec,
    ρ t r ≠ 0 ∧
    ContDiffAt ℝ 2 (v t) r ∧
    ContDiffAt ℝ 2 (ζ t) r ∧
    ContDiffAt ℝ 2 (wHat t) r ∧
    DifferentiableAt ℝ (p t) r ∧
    DifferentiableAt ℝ (fun s ↦ v s r) t ∧
    DifferentiableAt ℝ (fun s ↦ ζ s r) t ∧
    DifferentiableAt ℝ (fun s ↦ wHat s r) t ∧
    materialDeriv v ζ t r = wHat t r ∧
    partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
      pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r +
      D t r * (ζ t r * P.rhoRef / P.froude ^ 2) = 0 ∧
    eulerianFormDeriv v (fun s y ↦
      sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
        modifiedPressure P p ζ t y) r -
      (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r)

theorem satisfiesComEulerLagrange_iff {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} :
    SatisfiesComEulerLagrange P v ζ wHat D ρ p I ↔
      SatisfiesAdvectionLaws v D ρ I ∧
      (∀ t ∈ I, ∀ r : PlanarVec,
        ρ t r ≠ 0 ∧
        ContDiffAt ℝ 2 (v t) r ∧
        ContDiffAt ℝ 2 (ζ t) r ∧
        ContDiffAt ℝ 2 (wHat t) r ∧
        DifferentiableAt ℝ (p t) r ∧
        DifferentiableAt ℝ (fun s ↦ v s r) t ∧
        DifferentiableAt ℝ (fun s ↦ ζ s r) t ∧
        DifferentiableAt ℝ (fun s ↦ wHat s r) t ∧
        materialDeriv v ζ t r = wHat t r ∧
        partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
          pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r +
          D t r * (ζ t r * P.rhoRef / P.froude ^ 2) = 0 ∧
        eulerianFormDeriv v (fun s y ↦
          sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
          (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
            modifiedPressure P p ζ t y) r -
          (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r) := Iff.rfl

/-- Fluid potential vorticity $Q_F = \nabla \cdot (\rho \nabla \psi)$ (`\eqref{Q-PV-def}`). -/
def fluidTpv (ρ ψ : PlanarVec → ℝ) (r : PlanarVec) : ℝ := divRhoGrad ρ ψ r

lemma fluidTpv_def (ρ ψ : PlanarVec → ℝ) (r : PlanarVec) :
    fluidTpv ρ ψ r = divRhoGrad ρ ψ r := (rfl)

@[simp, grind =] lemma fluidTpv_apply (ρ ψ : PlanarVec → ℝ) (r : PlanarVec) :
    fluidTpv ρ ψ r = divRhoGrad ρ ψ r := (rfl)

/-- Wave potential vorticity $Q_W = J(\sigma^2 \widetilde{w}, \zeta)$ (`\eqref{Q-PV-def}`). -/
def waveTpv (P : ComParams) (wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r

lemma waveTpv_def (P : ComParams) (wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) :
    waveTpv P wTilde ζ r = jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r := (rfl)

@[simp, grind =] lemma waveTpv_apply (P : ComParams) (wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) :
    waveTpv P wTilde ζ r = jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r := (rfl)

/-- Total mass-weighted thermal potential vorticity $Q = Q_F + Q_W$ (`\eqref{Q-PV-def}`). -/
def totalTpv (P : ComParams) (ρ ψ wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  fluidTpv ρ ψ r + waveTpv P wTilde ζ r

lemma totalTpv_def (P : ComParams) (ρ ψ wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) :
    totalTpv P ρ ψ wTilde ζ r = fluidTpv ρ ψ r + waveTpv P wTilde ζ r := (rfl)

@[simp, grind =] lemma totalTpv_apply (P : ComParams) (ρ ψ wTilde ζ : PlanarVec → ℝ)
    (r : PlanarVec) :
    totalTpv P ρ ψ wTilde ζ r = fluidTpv ρ ψ r + waveTpv P wTilde ζ r := (rfl)

/-- Full TPV PDE system `\eqref{PV-sys-Bdyn}` in variables $(Q_F, Q_W, \psi, \rho, \zeta,
\widetilde{w})$ at time $t$ and point $r$. -/
def SatisfiesTpvSystem (P : ComParams) (ψ ρ ζ wTilde qF qW : ℝ → PlanarVec → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r : PlanarVec,
    ρ t r ≠ 0 ∧
    qF t r = fluidTpv (ρ t) (ψ t) r ∧
    qW t r = waveTpv P (wTilde t) (ζ t) r ∧
    partialTime qF t r + jacobian2D (ψ t) (qF t) r =
      jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r ∧
    partialTime qW t r + jacobian2D (ψ t) (qW t) r =
      jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r ∧
    partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 ∧
    partialTime ζ t r + jacobian2D (ψ t) (ζ t) r = wTilde t r / ρ t r ∧
    partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r +
      jacobian2D (ψ t) (fun y ↦ P.sigma ^ 2 * wTilde t y) r =
      -(P.rhoRef * ζ t r / P.froude ^ 2)

theorem satisfiesTpvSystem_iff {P : ComParams} {ψ ρ ζ wTilde qF qW : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} :
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I ↔
      ∀ t ∈ I, ∀ r : PlanarVec,
        ρ t r ≠ 0 ∧
        qF t r = fluidTpv (ρ t) (ψ t) r ∧
        qW t r = waveTpv P (wTilde t) (ζ t) r ∧
        partialTime qF t r + jacobian2D (ψ t) (qF t) r =
          jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r ∧
        partialTime qW t r + jacobian2D (ψ t) (qW t) r =
          jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r ∧
        partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 ∧
        partialTime ζ t r + jacobian2D (ψ t) (ζ t) r = wTilde t r / ρ t r ∧
        partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r +
          jacobian2D (ψ t) (fun y ↦ P.sigma ^ 2 * wTilde t y) r =
          -(P.rhoRef * ζ t r / P.froude ^ 2) := Iff.rfl

end Papers.arxiv_2202_04446

