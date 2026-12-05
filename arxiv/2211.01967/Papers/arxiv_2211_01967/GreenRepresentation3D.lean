module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.NumericalAnalysis.BoundaryElement.Kernel3D
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2211_01967.HeadPotential

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# 3D Boundary Integral Operators and Green's Representation Formulae

This module defines the four concrete three-dimensional Laplace boundary integral operators
$\mathcal{S}_{ij}, \mathcal{D}_{ij}, \mathcal{D}^*_{ij}, \mathcal{N}_{ij}$ on nested head
interfaces using `BoundaryElement` surface potentials (following the consistent row-target /
column-source convention $(i, j) : \Gamma_j \to \Gamma_i$ used in Eqs. 261–267, 366–369, and
647–651, rather than the swapped subscript order printed in Eqs. 275–285) and establishes Green's
second and third identities in $\mathbb{R}^3$ from `MeasureTheory.IsGaussGreenBoundaryDomain`.

Head Gauss--Green compatibility (`IsGaussGreenHeadGeometry`), off-diagonal smoothness/limits, the
continuous symmetric formulation (`Eq. 260`), constant-function eigenrelations (`Eqs. 647–651`),
and the §3.1 continuous operator splitting (`Eq. 508`) live in
`Papers.arxiv_2211_01967.BoundaryIntegralSystem`.

## Main declarations

* `singleLayerBIO`, `doubleLayerBIO`, `adjointDoubleLayerBIO`, `hypersingularBIO`, and their
  `_def` / `_eq_integral` / linearity lemmas.
* `fderivDivergence_gradient`, `fderivDivergence_smul_gradient_sub`,
  `gaussGreen_second_identity`, `green_third_identity_poisson_interior`,
  `green_third_identity_interior`, `green_third_identity_compl_closure`,
  `volume_eq_zero_of_finite_hausdorff2`, `green_third_identity_exterior_newtonian`.

## Source correspondence

* Section 2.2 (`\label{sec:background}`, Eqs. 275–285, lines 238–290): concrete 3D BIOs and Green
  representation theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Section 1: Concrete 3D Laplace Boundary Integral Operators -/

/-- The 3D Laplace single-layer boundary integral operator $\mathcal{S}_{ij} : \Gamma_j \to
\Gamma_i$, defined as `∫ r' in G.interface j, laplaceGreen3D r r' * ψ r' ∂μHE[2]`. -/
def singleLayerBIO {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -BoundaryElement.singleLayerPotential3D (G.interface j) ψ r

theorem singleLayerBIO_def {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    singleLayerBIO G j ψ r =
      -BoundaryElement.singleLayerPotential3D (G.interface j) ψ r := by rfl

theorem singleLayerBIO_eq_integral {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    singleLayerBIO G j ψ r =
      ∫ r' in G.interface j, laplaceGreen3D r r' * ψ r' ∂μHE[2] := by
  rw [singleLayerBIO_def, BoundaryElement.singleLayerPotential3D_def, ← integral_neg]
  refine setIntegral_congr_fun (G.isClosed_interface j).measurableSet fun r' _ ↦ ?_
  rw [BoundaryElement.greenKernel3D_eq_neg_newtonianKernel_three, neg_mul, neg_neg,
    TauCeti.newtonianKernel_sub_comm, ← laplaceGreen3D_eq_newtonianKernel_three]

@[simp, grind =]
theorem singleLayerBIO_zero {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : singleLayerBIO G j 0 r = 0 := by
  simp [singleLayerBIO_eq_integral]

theorem singleLayerBIO_const_mul {N : ℕ} (G : NestedHeadGeometry N) (j : Fin N) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    singleLayerBIO G j (fun x ↦ c * ψ x) r = c * singleLayerBIO G j ψ r := by
  simp only [singleLayerBIO_eq_integral, ← integral_const_mul]
  congr 1; ext r'; ring

/-- The 3D Laplace double-layer boundary integral operator $\mathcal{D}_{ij} : \Gamma_j \to
\Gamma_i$, defined as
`∫ r' in G.interface j, normalDerivLaplaceGreen3D r r' (n j r') * φ r' ∂μHE[2]`. -/
def doubleLayerBIO {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -BoundaryElement.doubleLayerPotential3D (G.interface j) (n j) φ r

theorem doubleLayerBIO_def {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerBIO G n j φ r =
      -BoundaryElement.doubleLayerPotential3D (G.interface j) (n j) φ r := by rfl

theorem doubleLayerBIO_eq_integral {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerBIO G n j φ r =
      ∫ r' in G.interface j, normalDerivLaplaceGreen3D r r' (n j r') * φ r' ∂μHE[2] := by
  rw [doubleLayerBIO_def, BoundaryElement.doubleLayerPotential3D_def, ← integral_neg]
  refine setIntegral_congr_fun (G.isClosed_interface j).measurableSet fun r' _ ↦ ?_
  rw [BoundaryElement.doubleLayerKernel3D_def, normalDerivLaplaceGreen3D_def, norm_sub_rev r' r,
    ← neg_mul, ← neg_div, ← inner_neg_right, neg_sub, real_inner_comm]

@[simp, grind =]
theorem doubleLayerBIO_zero {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : doubleLayerBIO G n j 0 r = 0 := by
  simp [doubleLayerBIO_eq_integral]

theorem doubleLayerBIO_const_mul {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerBIO G n j (fun x ↦ c * φ x) r = c * doubleLayerBIO G n j φ r := by
  simp only [doubleLayerBIO_eq_integral, ← integral_const_mul]
  congr 1; ext r'; ring

/-- The 3D Laplace adjoint double-layer boundary integral operator
$\mathcal{D}^*_{ij} : \Gamma_j \to \Gamma_i$, defined as
`∫ r' in G.interface j, normalDerivLaplaceGreen3D r' r (n i r) * ψ r' ∂μHE[2]`. -/
def adjointDoubleLayerBIO {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -BoundaryElement.adjointDoubleLayerPotential3D (G.interface j) (n i) ψ r

theorem adjointDoubleLayerBIO_def {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    adjointDoubleLayerBIO G n i j ψ r =
      -BoundaryElement.adjointDoubleLayerPotential3D (G.interface j) (n i) ψ r := by rfl

theorem adjointDoubleLayerBIO_eq_integral {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    adjointDoubleLayerBIO G n i j ψ r =
      ∫ r' in G.interface j, normalDerivLaplaceGreen3D r' r (n i r) * ψ r' ∂μHE[2] := by
  rw [adjointDoubleLayerBIO_def, BoundaryElement.adjointDoubleLayerPotential3D_def, ← integral_neg]
  refine setIntegral_congr_fun (G.isClosed_interface j).measurableSet fun r' _ ↦ ?_
  rw [BoundaryElement.adjointDoubleLayerKernel3D_def, normalDerivLaplaceGreen3D_def, ← neg_mul,
    ← neg_div, ← inner_neg_right, neg_sub, real_inner_comm]

@[simp, grind =]
theorem adjointDoubleLayerBIO_zero {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : adjointDoubleLayerBIO G n i j 0 r = 0 := by
  simp [adjointDoubleLayerBIO_eq_integral]

theorem adjointDoubleLayerBIO_const_mul {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    adjointDoubleLayerBIO G n i j (fun x ↦ c * ψ x) r =
      c * adjointDoubleLayerBIO G n i j ψ r := by
  simp only [adjointDoubleLayerBIO_eq_integral, ← integral_const_mul]
  congr 1; ext r'; ring

/-- The 3D Laplace hypersingular boundary integral operator $\mathcal{N}_{ij} : \Gamma_j \to
\Gamma_i$, defined as the interior normal derivative limit of `doubleLayerBIO G n j φ` at `r`
from $\Omega_i$. -/
def hypersingularBIO {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Filter.limUnder (𝓝[G.compartment i] r) (fun y ↦ fderiv ℝ (doubleLayerBIO G n j φ) y (n i r))

theorem hypersingularBIO_def {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hypersingularBIO G n i j φ r =
      Filter.limUnder (𝓝[G.compartment i] r)
        (fun y ↦ fderiv ℝ (doubleLayerBIO G n j φ) y (n i r)) := by rfl

theorem hypersingularBIO_zero {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface i) :
    hypersingularBIO G n i j 0 r = 0 := by
  have := G.nhdsWithin_compartment_neBot_of_mem_interface hr
  simp only [hypersingularBIO_def]
  have hfn : (fun y ↦ fderiv ℝ (doubleLayerBIO G n j 0) y (n i r)) = fun _ ↦ (0 : ℝ) := by
    ext y; rw [show doubleLayerBIO G n j 0 = 0 from funext (doubleLayerBIO_zero G n j)]
    simp
  rw [hfn]
  exact tendsto_const_nhds.limUnder_eq

/-! ### Section 2: Green's Second and Third Identities in $\mathbb{R}^3$ -/

private lemma inner_single_one_right (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
  simp [PiLp.inner_apply, PiLp.single_apply]

private lemma contDiffAt_gradient_of_contDiffAt {n : ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ (n + 1 : ℕ∞) u x) :
    ContDiffAt ℝ n (gradient u) x := by
  have hf : ContDiffAt ℝ (n : ℕ∞ω) (fderiv ℝ u) x :=
    hu.fderiv_right (by exact_mod_cast le_rfl)
  change ContDiffAt ℝ n ((toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ∘ fderiv ℝ u) x
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.contDiffAt.comp x hf

private lemma contDiff_gradient_of_contDiff {n : ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ (n + 1 : ℕ∞) u) : ContDiff ℝ n (gradient u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_gradient_of_contDiffAt hu.contDiffAt

/-- Divergence of the gradient equals the Euclidean Laplacian for $C^2$ scalar functions on
$\mathbb{R}^3$. -/
theorem fderivDivergence_gradient {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (gradient u) x = Δ u x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff,
    fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  have hfn : (fun y ↦ gradient u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) :=
    funext fun y ↦ by rw [← inner_gradient_left, inner_single_one_right]
  rw [hfn]

private lemma fderivDivergence_add {F₁ F₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    fderivDivergence (fun y ↦ F₁ y + F₂ y) x = fderivDivergence F₁ x + fderivDivergence F₂ x := by
  simp only [fderivDivergence_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have h1j : DifferentiableAt ℝ (fun y ↦ F₁ y j) x := pj.differentiableAt.comp x h₁
  have h2j : DifferentiableAt ℝ (fun y ↦ F₂ y j) x := pj.differentiableAt.comp x h₂
  rw [fderiv_fun_add h1j h2j]; simp

private lemma fderivDivergence_sub {F₁ F₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    fderivDivergence (fun y ↦ F₁ y - F₂ y) x = fderivDivergence F₁ x - fderivDivergence F₂ x := by
  simp only [fderivDivergence_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have h1j : DifferentiableAt ℝ (fun y ↦ F₁ y j) x := pj.differentiableAt.comp x h₁
  have h2j : DifferentiableAt ℝ (fun y ↦ F₂ y j) x := pj.differentiableAt.comp x h₂
  rw [fderiv_fun_sub h1j h2j]; simp

private lemma fderivDivergence_smul {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ g y • F y) x =
      ⟪gradient g x, F x⟫_ℝ + g x * fderivDivergence F x := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ (g y • F y) j) x (EuclideanSpace.single j 1) =
        gradient g x j * F x j + g x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let pj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x := pj.differentiableAt.comp x hF
    change fderiv ℝ (fun y ↦ g y * F y j) x (EuclideanSpace.single j 1) = _
    rw [fderiv_fun_mul hg hFj, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← inner_gradient_left (f := g) (x := x) (y := EuclideanSpace.single j 1),
      inner_single_one_right]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← fderivDivergence_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Product-rule divergence identity
$\mathrm{div}(g \nabla h - h \nabla g) = g \Delta h - h \Delta g$ for $C^2$ scalar functions. -/
theorem fderivDivergence_smul_gradient_sub {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    fderivDivergence (fun y ↦ g y • gradient h y - h y • gradient g y) x =
      g x * Δ h x - h x * Δ g x := by
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hh1 : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hgradg : DifferentiableAt ℝ (gradient g) x :=
    (contDiffAt_gradient_of_contDiffAt (n := 1) hg).differentiableAt one_ne_zero
  have hgradh : DifferentiableAt ℝ (gradient h) x :=
    (contDiffAt_gradient_of_contDiffAt (n := 1) hh).differentiableAt one_ne_zero
  have hsub : fderivDivergence (fun y ↦ g y • gradient h y - h y • gradient g y) x =
      fderivDivergence (fun y ↦ g y • gradient h y) x -
        fderivDivergence (fun y ↦ h y • gradient g y) x :=
    fderivDivergence_sub (hg1.smul hgradh) (hh1.smul hgradg)
  have h1 : fderivDivergence (fun y ↦ g y • gradient h y) x =
      ⟪gradient g x, gradient h x⟫_ℝ + g x * fderivDivergence (gradient h) x :=
    fderivDivergence_smul hg1 hgradh
  have h2 : fderivDivergence (fun y ↦ h y • gradient g y) x =
      ⟪gradient h x, gradient g x⟫_ℝ + h x * fderivDivergence (gradient g) x :=
    fderivDivergence_smul hh1 hgradg
  rw [hsub, h1, h2, fderivDivergence_gradient hh, fderivDivergence_gradient hg,
    real_inner_comm (gradient h x) (gradient g x)]
  ring

/-- **Green's second identity in $\mathbb{R}^3$** on any `IsGaussGreenBoundaryDomain Ω D` for
$C^2$ scalar functions `g` and `h`. -/
theorem gaussGreen_second_identity {Ω : Set (EuclideanSpace ℝ (Fin 3))} {D : GaussGreenBundle 3}
    (hD : IsGaussGreenBoundaryDomain Ω D) {g h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    IntegrableOn (fun x ↦ g x * Δ h x - h x * Δ g x) Ω volume ∧
    IntegrableOn (fun x ↦ g x * fderiv ℝ h x (D.outwardNormal x) -
      h x * fderiv ℝ g x (D.outwardNormal x)) (frontier Ω) D.boundaryMeasure ∧
    ∫ x in Ω, (g x * Δ h x - h x * Δ g x) =
      ∫ x in frontier Ω, (g x * fderiv ℝ h x (D.outwardNormal x) -
        h x * fderiv ℝ g x (D.outwardNormal x)) ∂D.boundaryMeasure := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ g y • gradient h y - h y • gradient g y
  have hF : ContDiff ℝ 1 F :=
    ((hg.of_le (by norm_num)).smul (contDiff_gradient_of_contDiff (n := 1) hh)).sub
      ((hh.of_le (by norm_num)).smul (contDiff_gradient_of_contDiff (n := 1) hg))
  obtain ⟨hiΩ, hiBd, heq⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF
  have hdiv : ∀ x, fderivDivergence F x = g x * Δ h x - h x * Δ g x := fun x ↦
    fderivDivergence_smul_gradient_sub hg.contDiffAt hh.contDiffAt
  have hbd : ∀ x, ⟪F x, D.outwardNormal x⟫_ℝ =
      g x * fderiv ℝ h x (D.outwardNormal x) - h x * fderiv ℝ g x (D.outwardNormal x) := fun x ↦ by
    simp only [F, inner_sub_left, real_inner_smul_left, inner_gradient_left]
  have hdiv_fn : fderivDivergence F = fun x ↦ g x * Δ h x - h x * Δ g x := funext hdiv
  have hbd_fn : (fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ) =
      fun x ↦ g x * fderiv ℝ h x (D.outwardNormal x) - h x * fderiv ℝ g x (D.outwardNormal x) :=
    funext hbd
  rw [hdiv_fn] at hiΩ heq
  rw [hbd_fn] at hiBd heq
  exact ⟨hiΩ, hiBd, heq⟩

private lemma contDiffAt_laplaceGreen3D_right {x y : EuclideanSpace ℝ (Fin 3)} (h : y ≠ x) :
    ContDiffAt ℝ 2 (fun z ↦ laplaceGreen3D x z) y := by
  have heq : (fun z ↦ laplaceGreen3D x z) = fun z ↦ TauCeti.newtonianKernel 3 (z - x) :=
    funext fun z ↦ by
      rw [laplaceGreen3D_eq_newtonianKernel_three, TauCeti.newtonianKernel_sub_comm]
  rw [heq]
  exact (TauCeti.contDiffAt_newtonianKernel 3 (sub_ne_zero.mpr h)).comp y
    (contDiffAt_id.sub contDiffAt_const)

private lemma integrable_laplacian_mul_laplaceGreen3D_of_compact
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ Δ f y * laplaceGreen3D x y) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := tsupport f
  have hK : IsCompact K := hc
  have hG_int : IntegrableOn (fun y ↦ laplaceGreen3D x y) K volume := by
    rw [show (fun y ↦ laplaceGreen3D x y) = fun y ↦ TauCeti.newtonianKernel 3 (y - x) from
      funext fun y ↦ by
        rw [laplaceGreen3D_eq_newtonianKernel_three, TauCeti.newtonianKernel_sub_comm]]
    have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) x
    have hpre : (· - x) ⁻¹' ((· - x) '' K) = K :=
      (Equiv.subRight x).preimage_image K
    have hint : IntegrableOn (TauCeti.newtonianKernel 3) ((fun y ↦ y - x) '' K) volume :=
      (TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
        (hK.image (continuous_id.sub continuous_const))
    rwa [← hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight x).measurableEmbedding,
      hpre] at hint
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous_laplacian.continuousOn
  have hzero : ∀ y ∉ K, Δ f y * laplaceGreen3D x y = 0 := fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (TauCeti.tsupport_laplacian_subset f hm),
      zero_mul]
  have hint_K : IntegrableOn (fun y ↦ Δ f y * laplaceGreen3D x y) K volume := by
    refine (hG_int.norm.const_mul (max C 0)).mono'
      ((hf.continuous_laplacian.aestronglyMeasurable).mul hG_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul ((hC y hy).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  exact hint_K.integrable_of_forall_notMem_eq_zero hzero

/-- **Green's third identity (interior Poisson formula) in $\mathbb{R}^3$** on any open
`IsGaussGreenBoundaryDomain Ω D` for `ContDiff ℝ 2 u` and `x ∈ Ω`. -/
theorem green_third_identity_poisson_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    IntegrableOn (fun y ↦ Δ u y * laplaceGreen3D x y) Ω volume ∧
    IntegrableOn (fun y ↦ laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
      normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y)
      (frontier Ω) D.boundaryMeasure ∧
    u x + ∫ y in Ω, Δ u y * laplaceGreen3D x y =
      ∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y) ∂D.boundaryMeasure := by
  obtain ⟨R, hR0, hRball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let χ : ContDiffBump x :=
    { rIn := R / 4, rOut := R / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let u₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ χ y * u y
  let u₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (1 - χ y) * u y
  have hχ2 : ContDiff ℝ 2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) := χ.contDiff
  have hu₁ : ContDiff ℝ 2 u₁ := hχ2.mul hu
  have hu₂ : ContDiff ℝ 2 u₂ := (contDiff_const.sub hχ2).mul hu
  have hc₁ : HasCompactSupport u₁ := χ.hasCompactSupport.mul_right
  have htsupp₁ : tsupport u₁ ⊆ Ω := (tsupport_mul_subset_left (f := ⇑χ) (g := u)).trans
    (by
      rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (by change (R / 2 : ℝ) < R; linarith)).trans hRball)
  have hu₁_int : Integrable (fun y ↦ Δ u₁ y * laplaceGreen3D x y) :=
    integrable_laplacian_mul_laplaceGreen3D_of_compact hu₁ hc₁ x
  have hu₁_val : ∫ y in Ω, Δ u₁ y * laplaceGreen3D x y = -u x := by
    have hzero : ∀ y ∉ Ω, Δ u₁ y * laplaceGreen3D x y = 0 := fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport
          fun hm ↦ hy (htsupp₁ (TauCeti.tsupport_laplacian_subset _ hm)), zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have heq :=
      TauCeti.integral_laplacian_mul_newtonianKernel_sub (by decide) (by decide) hu₁ hc₁ x
    rw [show (fun y ↦ Δ u₁ y * laplaceGreen3D x y) =
      fun y ↦ Δ u₁ y * TauCeti.newtonianKernel 3 (y - x)
      from funext fun y ↦ by rw [laplaceGreen3D_eq_newtonianKernel_three,
        TauCeti.newtonianKernel_sub_comm]]
    simpa only [u₁, χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
      one_mul] using heq
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ if y = x then 0 else
      laplaceGreen3D x y • gradient u₂ y - u₂ y • gradient (laplaceGreen3D x) y
  have hu₂_zero_ball : ∀ y ∈ ball x (R / 4), u₂ y = 0 := fun y hy ↦ by
    simp [u₂, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ ball x (R / 4)
    · have hev : F =ᶠ[𝓝 y] 0 := Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        by_cases hzx : z = x
        · simp [F, hzx]
        · have hev_z : u₂ =ᶠ[𝓝 z] 0 :=
            Eventually.mono (isOpen_ball.mem_nhds hz) hu₂_zero_ball
          have hgz : gradient u₂ z = 0 := by
            rw [hev_z.gradient_eq]; exact gradient_const (c := (0 : ℝ)) (x := z)
          simp [F, hzx, hu₂_zero_ball z hz, hgz]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq hev
    · have hyx : y ≠ x := fun hxy ↦ hy (hxy ▸ mem_ball_self (by positivity))
      have hG : ContDiffAt ℝ 2 (fun z ↦ laplaceGreen3D x z) y := contDiffAt_laplaceGreen3D_right hyx
      have hev : F =ᶠ[𝓝 y] fun z ↦
          laplaceGreen3D x z • gradient u₂ z - u₂ z • gradient (laplaceGreen3D x) z :=
        Eventually.mono (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          dsimp [F]; rw [ite_eq_right]; intro h; exact (hz h).elim
      refine (((hG.of_le one_le_two).smul (contDiffAt_gradient_of_contDiffAt hu₂.contDiffAt)).sub
        ((hu₂.of_le one_le_two).contDiffAt.smul
          (contDiffAt_gradient_of_contDiffAt hG))).congr_of_eventuallyEq hev
  obtain ⟨hF_Ω, hF_bd, hF_eq⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd
  have hF_div : ∀ y, fderivDivergence F y = Δ u₂ y * laplaceGreen3D x y := fun y ↦ by
    by_cases hy : y ∈ ball x (R / 4)
    · have hevF : F =ᶠ[𝓝 y] 0 := Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        by_cases hzx : z = x
        · simp [F, hzx]
        · have hev_z : u₂ =ᶠ[𝓝 z] 0 :=
            Eventually.mono (isOpen_ball.mem_nhds hz) hu₂_zero_ball
          have hgz : gradient u₂ z = 0 := by
            rw [hev_z.gradient_eq]; exact gradient_const (c := (0 : ℝ)) (x := z)
          simp [F, hzx, hu₂_zero_ball z hz, hgz]
      have hevu : u₂ =ᶠ[𝓝 y] 0 := Eventually.mono (isOpen_ball.mem_nhds hy) hu₂_zero_ball
      have hdiv0 : fderivDivergence F y = 0 := by
        simp only [fderivDivergence_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hcomp0 : (fun z ↦ (F z).ofLp j) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hevF.fun_comp (·.ofLp j)
        rw [hcomp0.fderiv_eq, fderiv_const_apply]; simp
      have hΔ0 : Δ u₂ y = 0 := by
        rw [(InnerProductSpace.laplacian_congr_nhds hevu).eq_of_nhds]
        exact congrFun (InnerProductSpace.laplacian_const (c := (0 : ℝ))) y
      simp [hdiv0, hΔ0]
    · have hyx : y ≠ x := fun hxy ↦ hy (hxy ▸ mem_ball_self (by positivity))
      have hG : ContDiffAt ℝ 2 (fun z ↦ laplaceGreen3D x z) y := contDiffAt_laplaceGreen3D_right hyx
      have hev : F =ᶠ[𝓝 y] fun z ↦
          laplaceGreen3D x z • gradient u₂ z - u₂ z • gradient (laplaceGreen3D x) z :=
        Eventually.mono (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          dsimp [F]; rw [ite_eq_right]; intro h; exact (hz h).elim
      have hΔG : Δ (laplaceGreen3D x) y = 0 := by
        rw [show laplaceGreen3D x = fun z ↦ laplaceGreen3D z x from funext (laplaceGreen3D_symm x)]
        exact laplacian_laplaceGreen3D_eq_zero hyx
      rw [show fderivDivergence F y = fderivDivergence (fun z ↦
          laplaceGreen3D x z • gradient u₂ z - u₂ z • gradient (laplaceGreen3D x) z) y by
          simp only [fderivDivergence_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcomp : (fun z ↦ F z j) =ᶠ[𝓝 y] fun z ↦
              (laplaceGreen3D x z • gradient u₂ z - u₂ z • gradient (laplaceGreen3D x) z) j :=
            hev.fun_comp (fun v ↦ v j)
          rw [hcomp.fderiv_eq],
        fderivDivergence_smul_gradient_sub hG hu₂.contDiffAt, hΔG, mul_zero, sub_zero, mul_comm]
  have hbd_eq : ∀ y ∈ frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ =
      laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y := fun y hy ↦ by
    have hy_notΩ : y ∉ Ω := by
      intro hyΩ; exact hy.2 (hΩ.interior_eq.symm ▸ hyΩ)
    have hy_notχ : y ∉ closedBall x (R / 2) := fun hmem ↦ hy_notΩ (hRball (by
      rw [mem_closedBall] at hmem; rw [mem_ball]; linarith))
    have hyx : y ≠ x := fun hxy ↦ hy_notχ (hxy ▸ mem_closedBall_self (by positivity))
    have hevu : u₂ =ᶠ[𝓝 y] u :=
      Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hy_notχ) fun z hz ↦ by
        simp [u₂, image_eq_zero_of_notMem_tsupport (χ.tsupport_eq.symm ▸ hz)]
    have hu₂_y : u₂ y = u y := hevu.eq_of_nhds
    have hgrad_y : gradient u₂ y = gradient u y := hevu.gradient_eq
    have hFy : F y = laplaceGreen3D x y • gradient u₂ y - u₂ y • gradient (laplaceGreen3D x) y := by
      simp [F, hyx]
    rw [hFy, hu₂_y, hgrad_y, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_gradient_left, inner_gradient_left, fderiv_laplaceGreen3D_right_apply hyx.symm,
      mul_comm (u y)]
  have hu_split : ∀ y, Δ u y * laplaceGreen3D x y =
      Δ u₁ y * laplaceGreen3D x y + Δ u₂ y * laplaceGreen3D x y := fun y ↦ by
    have hsum : u = u₁ + u₂ := funext fun z ↦ by dsimp [u₁, u₂]; ring
    rw [hsum, hu₁.contDiffAt.laplacian_add hu₂.contDiffAt]
    change (Δ u₁ y + Δ u₂ y) * laplaceGreen3D x y = _
    ring
  have hF_Ω' : IntegrableOn (fun y ↦ Δ u₂ y * laplaceGreen3D x y) Ω volume :=
    hF_Ω.congr_fun (fun y _ ↦ hF_div y) hΩ.measurableSet
  have hu_Ω : IntegrableOn (fun y ↦ Δ u y * laplaceGreen3D x y) Ω volume := by
    simp_rw [hu_split]; exact hu₁_int.integrableOn.add hF_Ω'
  have hbd_int : IntegrableOn (fun y ↦ laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
      normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y) (frontier Ω) D.boundaryMeasure :=
    hF_bd.congr_fun (fun y hy ↦ hbd_eq y hy) isClosed_frontier.measurableSet
  refine ⟨hu_Ω, hbd_int, ?_⟩
  have hbd_int_eq : ∫ y in frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure =
      ∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y) ∂D.boundaryMeasure :=
    setIntegral_congr_fun isClosed_frontier.measurableSet hbd_eq
  have hΩ_eq : ∫ y in Ω, Δ u y * laplaceGreen3D x y =
      (∫ y in Ω, Δ u₁ y * laplaceGreen3D x y) + ∫ y in Ω, Δ u₂ y * laplaceGreen3D x y := by
    simp_rw [hu_split]; exact integral_add hu₁_int.integrableOn hF_Ω'
  rw [hΩ_eq, hu₁_val, show ∫ y in Ω, Δ u₂ y * laplaceGreen3D x y = ∫ y in Ω, fderivDivergence F y
    from setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ (hF_div y).symm, hF_eq, hbd_int_eq]
  ring

/-- **Green's third identity (interior harmonic representation)** for $C^2$ functions harmonic on
an open `IsGaussGreenBoundaryDomain Ω D`. -/
theorem green_third_identity_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u) (hΔ : ∀ y ∈ Ω, Δ u y = 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    u x = ∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
      normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y) ∂D.boundaryMeasure := by
  have ⟨_, _, h⟩ := green_third_identity_poisson_interior hΩ hD hu hx
  have hzero : ∫ y in Ω, Δ u y * laplaceGreen3D x y = 0 := by
    rw [setIntegral_congr_fun hΩ.measurableSet fun y hy ↦ by rw [hΔ y hy, zero_mul],
      integral_zero]
  linarith

/-- **Green's third identity (exterior-point Poisson formula)** for `x ∈ (closure Ω)ᶜ`. -/
theorem green_third_identity_compl_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (closure Ω)ᶜ) :
    IntegrableOn (fun y ↦ Δ u y * laplaceGreen3D x y) Ω volume ∧
    IntegrableOn (fun y ↦ laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
      normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y)
      (frontier Ω) D.boundaryMeasure ∧
    ∫ y in Ω, Δ u y * laplaceGreen3D x y =
      ∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y) ∂D.boundaryMeasure := by
  obtain ⟨R, hR0, hRball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  let χ : ContDiffBump x :=
    { rIn := R / 4, rOut := R / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ if y = x then 0 else (1 - χ y) * laplaceGreen3D x y
  have hχ2 : ContDiff ℝ 2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) := χ.contDiff
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ ball x (R / 4)
    · have hev : g =ᶠ[𝓝 y] 0 := Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        by_cases hzx : z = x <;> [simp [g, hzx];
          simp [g, hzx, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyx : y ≠ x := fun hxy ↦ hy (hxy ▸ mem_ball_self (by positivity))
      have hev : g =ᶠ[𝓝 y] fun z ↦ (1 - χ z) * laplaceGreen3D x z :=
        Eventually.mono (isOpen_compl_singleton.mem_nhds hyx) fun z hz ↦ by
          dsimp [g]; rw [ite_eq_right]; intro h; exact (hz h).elim
      exact (((contDiffAt_const.sub hχ2.contDiffAt).mul
        (contDiffAt_laplaceGreen3D_right hyx))).congr_of_eventuallyEq hev
  obtain ⟨hiΩ, hiBd, heq⟩ := gaussGreen_second_identity hD hg hu
  have hdisj : ∀ y ∈ closure Ω, y ∉ closedBall x (R / 2) := fun y hy hmem ↦
    (hRball (by rw [mem_closedBall] at hmem; rw [mem_ball]; linarith)) hy
  have hg_nhds : ∀ y ∈ closure Ω, g =ᶠ[𝓝 y] laplaceGreen3D x := fun y hy ↦ by
    have hnot : y ∉ closedBall x (R / 2) := hdisj y hy
    have hyx : y ≠ x := fun hxy ↦ hnot (hxy ▸ mem_closedBall_self (by positivity))
    refine Eventually.mono ((isClosed_closedBall.isOpen_compl.inter
      isOpen_compl_singleton).mem_nhds ⟨hnot, hyx⟩) fun z hz ↦ ?_
    have hxz : z ≠ x := hz.2
    simp [g, hxz, image_eq_zero_of_notMem_tsupport (χ.tsupport_eq.symm ▸ hz.1)]
  have hΩ_fun : ∀ y ∈ Ω, g y * Δ u y - u y * Δ g y = Δ u y * laplaceGreen3D x y := fun y hy ↦ by
    have hev := hg_nhds y (subset_closure hy)
    have hΔg : Δ g y = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
        show laplaceGreen3D x = fun z ↦ laplaceGreen3D z x from funext (laplaceGreen3D_symm x)]
      exact laplacian_laplaceGreen3D_eq_zero (fun hxy ↦ hx (hxy ▸ subset_closure hy))
    rw [hev.eq_of_nhds, hΔg, mul_zero, sub_zero, mul_comm]
  have hbd_fun : ∀ y ∈ frontier Ω,
      g y * fderiv ℝ u y (D.outwardNormal y) - u y * fderiv ℝ g y (D.outwardNormal y) =
      laplaceGreen3D x y * fderiv ℝ u y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * u y := fun y hy ↦ by
    have hev := hg_nhds y (frontier_subset_closure hy)
    have hyx : y ≠ x := fun hxy ↦ hx (hxy ▸ frontier_subset_closure hy)
    rw [hev.eq_of_nhds, hev.fderiv_eq, fderiv_laplaceGreen3D_right_apply hyx.symm, mul_comm (u y)]
  refine ⟨hiΩ.congr_fun hΩ_fun hΩ.measurableSet,
    hiBd.congr_fun hbd_fun isClosed_frontier.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hΩ.measurableSet hΩ_fun, heq,
    setIntegral_congr_fun isClosed_frontier.measurableSet hbd_fun]

/-- Any set of finite $2$-dimensional Euclidean Hausdorff measure in $\mathbb{R}^3$ has
Lebesgue volume zero. -/
theorem volume_eq_zero_of_finite_hausdorff2 {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : μHE[2] S < ⊤) : volume S = 0 := by
  have hH2 : μH[(2 : ℝ)] S < ⊤ :=
    (MeasureTheory.Measure.euclideanHausdorffMeasure_lt_top_iff (d := 2)).mp hS
  have hH3 : μH[(3 : ℝ)] S = 0 :=
    (MeasureTheory.Measure.hausdorffMeasure_zero_or_top (by norm_num : (2 : ℝ) < 3) S).resolve_right
      hH2.ne
  rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure 3, smul_apply, smul_eq_mul]
  change _ * μH[(3 : ℝ)] S = 0
  rw [hH3, mul_zero]

/-- **Green's third identity for scaled Newtonian volume potentials**
`w = c • newtonianPotential3D f` with `Function.support f ⊆ closure Ω` and
`volume (frontier Ω) = 0`. -/
theorem green_third_identity_exterior_newtonian {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {D : GaussGreenBundle 3} (hD : IsGaussGreenBoundaryDomain Ω D)
    (hfr : volume (frontier Ω) = 0) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hsupp : Function.support f ⊆ closure Ω) (c : ℝ) :
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := c • newtonianPotential3D f
    (∀ x ∈ (closure Ω)ᶜ,
      w x = -∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ w y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * w y) ∂D.boundaryMeasure) ∧
    (∀ x ∈ Ω,
      0 = ∫ y in frontier Ω, (laplaceGreen3D x y * fderiv ℝ w y (D.outwardNormal y) -
        normalDerivLaplaceGreen3D x y (D.outwardNormal y) * w y) ∂D.boundaryMeasure) := by
  intro w
  have hw : ContDiff ℝ 2 w := (contDiff_newtonianPotential3D hf hc).const_smul c
  have hΔw : Δ w = c • f := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul,
      laplacian_smul c (contDiff_newtonianPotential3D hf hc).contDiffAt,
      laplacian_newtonianPotential3D hf hc]
    rfl
  have hΩ_val : ∀ x, ∫ y in Ω, Δ w y * laplaceGreen3D x y = -w x := fun x ↦ by
    have hzero : ∀ y ∉ closure Ω, Δ w y * laplaceGreen3D x y = 0 := fun y hy ↦ by
      have hf0 : f y = 0 := Function.notMem_support.mp fun hm ↦ hy (hsupp hm)
      simp [hΔw, hf0]
    have hae : Ω =ᵐ[volume] closure Ω := by
      have hsub : closure Ω \ Ω ⊆ frontier Ω :=
        fun y hy ↦ ⟨hy.1, fun h ↦ hy.2 (hΩ.interior_eq ▸ h)⟩
      exact ae_eq_set.mpr
        ⟨measure_mono_null (sdiff_eq_empty.mpr subset_closure).subset (by simp),
          measure_mono_null hsub hfr⟩
    rw [setIntegral_congr_set hae, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp_rw [hΔw, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [show w x = c * (-∫ y, f y * laplaceGreen3D x y) by
      rw [show w x = c * newtonianPotential3D f x by rfl, newtonianPotential3D_def]]
    ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have ⟨_, _, heq⟩ := green_third_identity_compl_closure hΩ hD hw hx
    rw [hΩ_val x] at heq; linarith
  · have ⟨_, _, heq⟩ := green_third_identity_poisson_interior hΩ hD hw hx
    rw [hΩ_val x, add_neg_cancel] at heq; exact heq

end Papers.arxiv_2211_01967

end
