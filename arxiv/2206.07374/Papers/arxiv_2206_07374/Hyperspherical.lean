module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.Defs
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Three-Body Hamiltonian, 6D Laplacian Separation, and $L^2(S^5)$ Completeness

Formalization under standard Lean axioms of the Jacobi-coordinate three-body Hamiltonian,
six-dimensional Laplacian separation in hyperspherical coordinates, hypermomentum eigenvalues, and
complete $L^2(S^5)$-orthonormal hyperspherical harmonic bases:

1. **Three-body Hamiltonian and Jacobi-frame Laplacian decomposition**:
   - Partial three-dimensional Laplacians `laplacianX`, `laplacianY`, `laplacianXβ`,
     `laplacianYβ` and the decomposition `laplacian_eq_laplacianXβ_add_laplacianYβ`.
   - Frame invariance `laplacian_comp_jacobiFrame` and the Hamiltonian splitting
     `threeBodyHamiltonian_eq_jacobi`.
2. **Hyperspherical radial-angular separation and hypermomentum eigenvalues**:
   - Radial differential operator `radialLaplacian` ($R^{-5} \partial_R R^5 \partial_R$) and
     conjugation identity `radialLaplacian_mul_rpow_neg_five_halves`.
   - Six-dimensional radial-angular separation `laplacian_radial_harmonic_separation` and the
     hypermomentum eigenvalue theorem `hyperMomentumSq_sphericalHarmonic`
     ($\mathbf{K}^2 Y_K = \ell_k (\ell_k + 1) Y_K$).
3. **Complete $L^2(S^5; \mathbb{C})$ hyperspherical harmonic system**:
   - Realization of `completeHypersphericalHarmonics` from
     `MvPolynomial.sphericalHarmonicToSphereHilbertBasis`, $L^2$-orthogonality, completeness
     (`completeHypersphericalHarmonics_complete`), density, and
     `completeHypersphericalHilbertBasis`.

## Main declarations

* `laplacianX`, `laplacianY`, `laplacianXβ`, `laplacianYβ`, `threeBodyPotential`,
  `threeBodyHamiltonian`, `threeBodyHamiltonianβ`, `laplacian_eq_laplacianX_add_laplacianY`,
  `laplacian_comp_jacobiFrame`, `laplacian_eq_laplacianXβ_add_laplacianYβ`,
  `threeBodyHamiltonian_eq_jacobi`.
* `fifteen_fourths_add_spherical_eigenvalue_eq_hyperEll`, `radialLaplacian`,
  `radialLaplacian_mul_rpow_neg_five_halves`, `hyperMomentumSq`, `radialMode_laplacian`,
  `laplacian_radial_harmonic_separation`, `laplacian_radial_harmonic_separation_canonical`,
  `hyperMomentumSq_sphericalHarmonic`.
* `completeHypersphericalHarmonics`, `completeHypersphericalHarmonics_realValued`,
  `completeHypersphericalHarmonics_complete`, `completeHypersphericalHarmonics_dense`,
  `completeHypersphericalHilbertBasis`, `completeHypersphericalHilbertBasis_apply`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 2, lines 98–140):
  - Eq. (`H`, line 101): `threeBodyHamiltonian`, `threeBodyHamiltonian_eq_jacobi`,
    `laplacian_comp_jacobiFrame`.
  - Eq. (`DeltaHS`, line 117): `radialLaplacian_mul_rpow_neg_five_halves`,
    `laplacian_radial_harmonic_separation`.
  - Eq. (`K^2`, line 126): `hyperMomentumSq_sphericalHarmonic`,
    `fifteen_fourths_add_spherical_eigenvalue_eq_hyperEll`.
  - Orthogonality and completeness (lines 134–140): `completeHypersphericalHarmonics`,
    `completeHypersphericalHarmonics_complete`, `completeHypersphericalHarmonics_dense`,
    `completeHypersphericalHilbertBasis`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate Gradient Real Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. Three-body Hamiltonian and Jacobi-frame Laplacian decomposition -/

/-- Three-dimensional Laplacian with respect to the first Jacobi vector $\bm{x}$. -/
def laplacianX (f : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (jacobiPair x (jacobiY X)))
    (jacobiX X)

theorem laplacianX_def (f : ConfigSpace → ℂ) (X : ConfigSpace) : laplacianX f X =
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (jacobiPair x (jacobiY X)))
      (jacobiX X) := by rfl

/-- Three-dimensional Laplacian with respect to the second Jacobi vector $\bm{y}$. -/
def laplacianY (f : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (jacobiPair (jacobiX X) y))
    (jacobiY X)

theorem laplacianY_def (f : ConfigSpace → ℂ) (X : ConfigSpace) : laplacianY f X =
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (jacobiPair (jacobiX X) y))
      (jacobiY X) := by rfl

/-- Three-dimensional Laplacian $\Delta_{\bm{x}_\beta}$ with respect to channel-$\beta$ first
Jacobi vector $\bm{x}_\beta$. -/
def laplacianXβ (frame : JacobiFrame) (β : Fin 3) (f : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  laplacianX (f ∘ (frame.rot β).symm) (frame.rot β X)

theorem laplacianXβ_def (frame : JacobiFrame) (β : Fin 3) (f : ConfigSpace → ℂ)
    (X : ConfigSpace) : laplacianXβ frame β f X =
    laplacianX (f ∘ (frame.rot β).symm) (frame.rot β X) := by rfl

/-- Three-dimensional Laplacian $\Delta_{\bm{y}_\beta}$ with respect to channel-$\beta$ second
Jacobi vector $\bm{y}_\beta$. -/
def laplacianYβ (frame : JacobiFrame) (β : Fin 3) (f : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  laplacianY (f ∘ (frame.rot β).symm) (frame.rot β X)

theorem laplacianYβ_def (frame : JacobiFrame) (β : Fin 3) (f : ConfigSpace → ℂ)
    (X : ConfigSpace) : laplacianYβ frame β f X =
    laplacianY (f ∘ (frame.rot β).symm) (frame.rot β X) := by rfl

/-- Total three-body pair interaction $\sum_{\gamma=0}^{2} V_\gamma(\bm{x}_\gamma)$. -/
def threeBodyPotential (frame : JacobiFrame) (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (X : ConfigSpace) : ℂ :=
  ∑ γ : Fin 3, V γ (jacobiXβ frame γ X)

theorem threeBodyPotential_def (frame : JacobiFrame) (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (X : ConfigSpace) :
    threeBodyPotential frame V X = ∑ γ : Fin 3, V γ (jacobiXβ frame γ X) := by rfl

/-- Three-body Hamiltonian $H\psi = -\Delta \psi + \bigl(\sum_{\gamma} V_\gamma\bigr)\psi$
acting on configuration space $\mathbb{R}^6$. -/
def threeBodyHamiltonian (frame : JacobiFrame) (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    (ψ : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  -Laplacian.laplacian ψ X + threeBodyPotential frame V X * ψ X

theorem threeBodyHamiltonian_def (frame : JacobiFrame)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) (ψ : ConfigSpace → ℂ) (X : ConfigSpace) :
    threeBodyHamiltonian frame V ψ X =
      -Laplacian.laplacian ψ X + threeBodyPotential frame V X * ψ X := by rfl

/-- Channel-$\beta$ Jacobi form of the three-body Hamiltonian:
$H_\beta \psi = (-\Delta_{\bm{x}_\beta} - \Delta_{\bm{y}_\beta} +
\sum_\gamma V_\gamma(\bm{x}_\gamma)) \psi$. -/
def threeBodyHamiltonianβ (frame : JacobiFrame) (β : Fin 3)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) (ψ : ConfigSpace → ℂ) (X : ConfigSpace) : ℂ :=
  -(laplacianXβ frame β ψ X + laplacianYβ frame β ψ X) + threeBodyPotential frame V X * ψ X

theorem threeBodyHamiltonianβ_def (frame : JacobiFrame) (β : Fin 3)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) (ψ : ConfigSpace → ℂ) (X : ConfigSpace) :
    threeBodyHamiltonianβ frame β V ψ X =
      -(laplacianXβ frame β ψ X + laplacianYβ frame β ψ X) +
        threeBodyPotential frame V X * ψ X := by rfl

private def jacobiLeftCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ConfigSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ jacobiPair x 0
      map_add' := fun x₁ x₂ ↦ by simpa only [add_zero] using jacobiPair_add x₁ 0 x₂ 0
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]; simpa only [smul_zero] using jacobiPair_smul c x 0 }

private def jacobiRightCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ConfigSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ jacobiPair 0 y
      map_add' := fun y₁ y₂ ↦ by simpa only [zero_add] using jacobiPair_add 0 y₁ 0 y₂
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply]; simpa only [smul_zero] using jacobiPair_smul c 0 y }

private lemma jacobiLeftCLM_single (j : Fin 3) :
    jacobiLeftCLM (EuclideanSpace.single j 1) =
      EuclideanSpace.single (Fin.castAdd 3 j) (1 : ℝ) := by
  have hX : jacobiX (EuclideanSpace.single (Fin.castAdd 3 j) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
    ext r; fin_cases j <;> fin_cases r <;> simp
  have hY : jacobiY (EuclideanSpace.single (Fin.castAdd 3 j) (1 : ℝ)) = 0 := by
    ext r; fin_cases j <;> fin_cases r <;> simp
  change jacobiPair (EuclideanSpace.single j (1 : ℝ)) 0 = _
  rw [← hX, ← hY, jacobiPair_jacobiX_jacobiY]

private lemma jacobiRightCLM_single (j : Fin 3) :
    jacobiRightCLM (EuclideanSpace.single j 1) =
      EuclideanSpace.single (Fin.natAdd 3 j) (1 : ℝ) := by
  have hX : jacobiX (EuclideanSpace.single (Fin.natAdd 3 j) (1 : ℝ)) = 0 := by
    ext r; fin_cases j <;> fin_cases r <;> simp
  have hY : jacobiY (EuclideanSpace.single (Fin.natAdd 3 j) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
    ext r; fin_cases j <;> fin_cases r <;> simp
  change jacobiPair 0 (EuclideanSpace.single j (1 : ℝ)) = _
  rw [← hX, ← hY, jacobiPair_jacobiX_jacobiY]

private lemma laplacian_comp_affine_slice {f : ConfigSpace → ℂ} {c : ConfigSpace}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ConfigSpace} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f (c + L x₀)) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (c + L x)) x₀ =
      ∑ j : Fin 3, fderiv ℝ (fun Z ↦ fderiv ℝ f Z (L (EuclideanSpace.single j 1))) (c + L x₀)
        (L (EuclideanSpace.single j 1)) := by
  let φ : EuclideanSpace ℝ (Fin 3) → ConfigSpace := fun x ↦ c + L x
  have hφ_deriv : ∀ x : EuclideanSpace ℝ (Fin 3), HasFDerivAt φ L x := fun x ↦
    L.hasFDerivAt.const_add c
  have hφ_cd : ContDiffAt ℝ 2 φ x₀ := contDiffAt_const.add L.contDiff.contDiffAt
  have hcomp_cd : ContDiffAt ℝ 2 (f ∘ φ) x₀ := hf.comp x₀ hφ_cd
  have hf_nhds : ∀ᶠ Z in 𝓝 (c + L x₀), ContDiffAt ℝ 2 f Z := hf.eventually (by norm_num)
  have hφ_cont : ContinuousAt φ x₀ := (hφ_deriv x₀).continuousAt
  have hdiff_nhds : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f (φ x) :=
    (hφ_cont.eventually hf_nhds).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) (c + L x₀) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change Laplacian.laplacian (f ∘ φ) x₀ = _
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((hcomp_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ j
  have hv : v = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  have hev : (fun x ↦ fderiv ℝ (f ∘ φ) x v) =ᶠ[𝓝 x₀] (fun x ↦ fderiv ℝ f (φ x) (L v)) := by
    filter_upwards [hdiff_nhds] with x hx
    rw [(hx.hasFDerivAt.comp x (hφ_deriv x)).fderiv, ContinuousLinearMap.comp_apply]
  have happly : HasFDerivAt (fun Z ↦ fderiv ℝ f Z (L v))
      ((ContinuousLinearMap.apply ℝ ℂ (L v)).comp (fderiv ℝ (fderiv ℝ f) (c + L x₀)))
      (c + L x₀) :=
    (ContinuousLinearMap.apply ℝ ℂ (L v)).hasFDerivAt.comp (c + L x₀) hfd_f.hasFDerivAt
  have hchain : HasFDerivAt (fun x ↦ fderiv ℝ f (φ x) (L v))
      (((ContinuousLinearMap.apply ℝ ℂ (L v)).comp (fderiv ℝ (fderiv ℝ f) (c + L x₀))).comp L)
      x₀ := by
    change HasFDerivAt ((fun Z ↦ fderiv ℝ f Z (L v)) ∘ φ) _ x₀
    exact happly.comp x₀ (hφ_deriv x₀)
  rw [hv] at hev happly hchain ⊢
  rw [hev.fderiv_eq, hchain.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    happly.fderiv]
  rfl

/-- Splitting of the 6D Laplacian into the sum of the two 3D Jacobi Laplacians:
$\Delta \Psi = \Delta_{\bm{x}} \Psi + \Delta_{\bm{y}} \Psi$. -/
theorem laplacian_eq_laplacianX_add_laplacianY {f : ConfigSpace → ℂ} {X : ConfigSpace}
    (hf : ContDiffAt ℝ 2 f X) :
    Laplacian.laplacian f X = laplacianX f X + laplacianY f X := by
  have hX : jacobiPair 0 (jacobiY X) + jacobiLeftCLM (jacobiX X) = X := by
    change jacobiPair 0 (jacobiY X) + jacobiPair (jacobiX X) 0 = X
    rw [← jacobiPair_add, zero_add, add_zero, jacobiPair_jacobiX_jacobiY]
  have hY : jacobiPair (jacobiX X) 0 + jacobiRightCLM (jacobiY X) = X := by
    change jacobiPair (jacobiX X) 0 + jacobiPair 0 (jacobiY X) = X
    rw [← jacobiPair_add, add_zero, zero_add, jacobiPair_jacobiX_jacobiY]
  have hfunX : (fun x ↦ f (jacobiPair x (jacobiY X))) =
      fun x ↦ f (jacobiPair 0 (jacobiY X) + jacobiLeftCLM x) := by
    ext x; change _ = f (jacobiPair 0 (jacobiY X) + jacobiPair x 0)
    rw [← jacobiPair_add, zero_add, add_zero]
  have hfunY : (fun y ↦ f (jacobiPair (jacobiX X) y)) =
      fun y ↦ f (jacobiPair (jacobiX X) 0 + jacobiRightCLM y) := by
    ext y; change _ = f (jacobiPair (jacobiX X) 0 + jacobiPair 0 y)
    rw [← jacobiPair_add, add_zero, zero_add]
  have hLX := laplacian_comp_affine_slice (c := jacobiPair 0 (jacobiY X))
    (L := jacobiLeftCLM) (x₀ := jacobiX X) (hX.symm ▸ hf)
  have hLY := laplacian_comp_affine_slice (c := jacobiPair (jacobiX X) 0)
    (L := jacobiRightCLM) (x₀ := jacobiY X) (hY.symm ▸ hf)
  rw [hX] at hLX; rw [hY] at hLY
  rw [laplacianX_def, laplacianY_def, hfunX, hfunY, hLX, hLY]
  simp_rw [jacobiLeftCLM_single, jacobiRightCLM_single]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 6) ℝ) hfd]
  simp_rw [EuclideanSpace.basisFun_apply]
  exact Fin.sum_univ_add (a := 3) (b := 3)
    (fun i : Fin 6 ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) X
      (EuclideanSpace.single i 1))

/-- Orthogonal invariance of the six-dimensional Laplacian across all Jacobi frames. -/
theorem laplacian_comp_jacobiFrame (frame : JacobiFrame) (β : Fin 3) (f : ConfigSpace → ℂ) :
    Laplacian.laplacian (f ∘ frame.rot β) = (Laplacian.laplacian f) ∘ frame.rot β :=
  TauCeti.laplacian_comp_linearIsometryEquiv_right (frame.rot β) f

/-- Channel-$\beta$ Jacobi decomposition of the 6D Laplacian:
$\Delta f(X) = \Delta_{\bm{x}_\beta} f(X) + \Delta_{\bm{y}_\beta} f(X)$. -/
theorem laplacian_eq_laplacianXβ_add_laplacianYβ (frame : JacobiFrame) (β : Fin 3)
    {f : ConfigSpace → ℂ} {X : ConfigSpace} (hf : ContDiffAt ℝ 2 f X) :
    Laplacian.laplacian f X = laplacianXβ frame β f X + laplacianYβ frame β f X := by
  have hinv : Laplacian.laplacian f X =
      Laplacian.laplacian (f ∘ (frame.rot β).symm) (frame.rot β X) := by
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right ((frame.rot β).symm) f]
    simp
  have hcd : ContDiffAt ℝ 2 (f ∘ (frame.rot β).symm) (frame.rot β X) := by
    have heq : (frame.rot β).symm (frame.rot β X) = X := (frame.rot β).symm_apply_apply X
    exact (heq ▸ hf).comp (frame.rot β X) (frame.rot β).symm.contDiff.contDiffAt
  rw [hinv, laplacianXβ_def, laplacianYβ_def]
  exact laplacian_eq_laplacianX_add_laplacianY hcd

/-- Frame independence of the three-body Hamiltonian: for every Jacobi channel $\beta$,
$H \psi = H_\beta \psi$. -/
theorem threeBodyHamiltonian_eq_jacobi (frame : JacobiFrame) (β : Fin 3)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) {ψ : ConfigSpace → ℂ} {X : ConfigSpace}
    (hψ : ContDiffAt ℝ 2 ψ X) :
    threeBodyHamiltonian frame V ψ X = threeBodyHamiltonianβ frame β V ψ X := by
  rw [threeBodyHamiltonian_def, threeBodyHamiltonianβ_def,
    laplacian_eq_laplacianXβ_add_laplacianYβ frame β hψ]

/-! ### 2. Six-dimensional Laplacian separation and hypermomentum eigenvalues -/

/-- Algebraic eigenvalue identity $\frac{15}{4} + k(k + 4) = \ell_k(\ell_k + 1)$ for
$\ell_k = k + 3/2$. -/
theorem fifteen_fourths_add_spherical_eigenvalue_eq_hyperEll (k : ℕ) :
    (15 : ℝ) / 4 + (k : ℝ) * ((k : ℝ) + 4) = hyperEll k * (hyperEll k + 1) := by
  rw [hyperEll_def]; ring

/-- Radial differential operator $R^{-5} \partial_R R^5 \partial_R$ on functions
$R \mapsto \varphi(R)$. -/
def radialLaplacian (φ : ℝ → ℂ) (R : ℝ) : ℂ :=
  (R : ℂ) ^ (-5 : ℤ) * deriv (fun r : ℝ ↦ (r : ℂ) ^ 5 * deriv φ r) R

theorem radialLaplacian_def (φ : ℝ → ℂ) (R : ℝ) : radialLaplacian φ R =
    (R : ℂ) ^ (-5 : ℤ) * deriv (fun r : ℝ ↦ (r : ℂ) ^ 5 * deriv φ r) R := by rfl

private lemma contDiffAt_deriv_real {φ : ℝ → ℝ} {r : ℝ} (hφ : ContDiffAt ℝ 2 φ r) :
    ContDiffAt ℝ 1 (deriv φ) r :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)

private lemma contDiffAt_deriv_complex {ψ : ℝ → ℂ} {r : ℝ} (hψ : ContDiffAt ℝ 2 ψ r) :
    ContDiffAt ℝ 1 (deriv ψ) r :=
  ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)

/-- Radial conjugation identity
$R^{-5} \partial_R (R^5 \partial_R (R^{-5/2} \psi(R))) =
R^{-5/2} \left(\psi''(R) - \frac{15}{4 R^2} \psi(R)\right)$ for $R > 0$. -/
theorem radialLaplacian_mul_rpow_neg_five_halves {ψ : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : ContDiffAt ℝ 2 ψ R) :
    radialLaplacian (fun r : ℝ ↦ (r : ℂ) ^ (-(5 : ℂ) / 2) * ψ r) R =
      (R : ℂ) ^ (-(5 : ℂ) / 2) *
        (deriv (deriv ψ) R - ((15 : ℂ) / 4) / (R : ℂ) ^ 2 * ψ R) := by
  have hψ_nhds : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 ψ r := hψ.eventually (by norm_num)
  have hpow1 : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(5 : ℂ) / 2))
        ((-(5 : ℂ) / 2) * (r : ℂ) ^ (-(5 : ℂ) / 2 - 1)) r := fun r hr ↦
    hasDerivAt_ofReal_cpow_const hr.ne' (by norm_num)
  have hev_d1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(5 : ℂ) / 2) * ψ t) =ᶠ[𝓝 R]
      fun r : ℝ ↦ (-(5 : ℂ) / 2) * (r : ℂ) ^ (-(5 : ℂ) / 2 - 1) * ψ r +
        (r : ℂ) ^ (-(5 : ℂ) / 2) * deriv ψ r := by
    filter_upwards [Ioi_mem_nhds hR, hψ_nhds] with r hr hψr
    exact ((hpow1 r hr).mul (hψr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hev_r5 : (fun r : ℝ ↦ (r : ℂ) ^ 5 *
        deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(5 : ℂ) / 2) * ψ t) r) =ᶠ[𝓝 R]
      fun r : ℝ ↦ (-(5 : ℂ) / 2) * (r : ℂ) ^ ((3 : ℂ) / 2) * ψ r +
        (r : ℂ) ^ ((5 : ℂ) / 2) * deriv ψ r := by
    filter_upwards [Ioi_mem_nhds hR, hev_d1] with r hr hd1
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h5 : (r : ℂ) ^ 5 = (r : ℂ) ^ (5 : ℂ) := (Complex.cpow_natCast (r : ℂ) 5).symm
    have h32 : (r : ℂ) ^ (5 : ℂ) * (r : ℂ) ^ (-(5 : ℂ) / 2 - 1) = (r : ℂ) ^ ((3 : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ hr0]; ring_nf
    have h52 : (r : ℂ) ^ (5 : ℂ) * (r : ℂ) ^ (-(5 : ℂ) / 2) = (r : ℂ) ^ ((5 : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ hr0]; ring_nf
    rw [hd1, mul_add, h5]
    linear_combination (-(5 : ℂ) / 2) * ψ r * h32 + deriv ψ r * h52
  have hd_term1 : HasDerivAt (fun r : ℝ ↦ (-(5 : ℂ) / 2) * (r : ℂ) ^ ((3 : ℂ) / 2) * ψ r)
      ((-(5 : ℂ) / 2) * ((3 : ℂ) / 2 * (R : ℂ) ^ ((3 : ℂ) / 2 - 1)) * ψ R +
        (-(5 : ℂ) / 2) * (R : ℂ) ^ ((3 : ℂ) / 2) * deriv ψ R) R := by
    have hp := (hasDerivAt_ofReal_cpow_const hR.ne' (r := (3 : ℂ) / 2)
      (by norm_num)).const_mul (-(5 : ℂ) / 2)
    exact hp.mul (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hd_term2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ ((5 : ℂ) / 2) * deriv ψ r)
      (((5 : ℂ) / 2) * (R : ℂ) ^ ((5 : ℂ) / 2 - 1) * deriv ψ R +
        (R : ℂ) ^ ((5 : ℂ) / 2) * deriv (deriv ψ) R) R := by
    have hp := hasDerivAt_ofReal_cpow_const hR.ne' (r := (5 : ℂ) / 2) (by norm_num)
    exact hp.mul ((contDiffAt_deriv_complex hψ).differentiableAt one_ne_zero).hasDerivAt
  rw [radialLaplacian_def, hev_r5.deriv_eq]
  change (R : ℂ) ^ (-5 : ℤ) * deriv
      ((fun r : ℝ ↦ -(5 : ℂ) / 2 * (r : ℂ) ^ ((3 : ℂ) / 2) * ψ r) +
        fun r : ℝ ↦ (r : ℂ) ^ ((5 : ℂ) / 2) * deriv ψ r) R = _
  rw [(hd_term1.add hd_term2).deriv]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h52m1 : (R : ℂ) ^ ((5 : ℂ) / 2 - 1) = (R : ℂ) ^ ((3 : ℂ) / 2) := by ring_nf
  have hm5_32 : (R : ℂ) ^ (-5 : ℤ) * (R : ℂ) ^ ((3 : ℂ) / 2 - 1) =
      (R : ℂ) ^ (-(5 : ℂ) / 2) / (R : ℂ) ^ 2 := by
    rw [← Complex.cpow_intCast (R : ℂ) (-5), ← Complex.cpow_add _ _ hR0]
    have hdiv : (R : ℂ) ^ (-(5 : ℂ) / 2) / (R : ℂ) ^ 2 = (R : ℂ) ^ (-(5 : ℂ) / 2 - 2) := by
      rw [← Complex.cpow_natCast (R : ℂ) 2, ← Complex.cpow_sub _ _ hR0]; push_cast; rfl
    rw [hdiv]; ring_nf
  have hm5_52 : (R : ℂ) ^ (-5 : ℤ) * (R : ℂ) ^ ((5 : ℂ) / 2) = (R : ℂ) ^ (-(5 : ℂ) / 2) := by
    rw [← Complex.cpow_intCast (R : ℂ) (-5), ← Complex.cpow_add _ _ hR0]; ring_nf
  rw [h52m1]
  calc (R : ℂ) ^ (-5 : ℤ) * ((-(5 : ℂ) / 2 * (3 / 2 * (R : ℂ) ^ ((3 : ℂ) / 2 - 1)) * ψ R +
          -(5 : ℂ) / 2 * (R : ℂ) ^ ((3 : ℂ) / 2) * deriv ψ R) +
          (5 / 2 * (R : ℂ) ^ ((3 : ℂ) / 2) * deriv ψ R +
            (R : ℂ) ^ ((5 : ℂ) / 2) * deriv (deriv ψ) R))
      = (R : ℂ) ^ (-5 : ℤ) * (R : ℂ) ^ ((5 : ℂ) / 2) * deriv (deriv ψ) R -
          (15 : ℂ) / 4 * ((R : ℂ) ^ (-5 : ℤ) * (R : ℂ) ^ ((3 : ℂ) / 2 - 1)) * ψ R := by ring
    _ = (R : ℂ) ^ (-(5 : ℂ) / 2) * (deriv (deriv ψ) R - 15 / 4 / (R : ℂ) ^ 2 * ψ R) := by
        rw [hm5_52, hm5_32]; ring

/-- Squared hypermomentum operator $\mathbf{K}^2 Y(\hat X) = (-\Delta_{S^5} + \frac{15}{4})
Y(\hat X)$ on $S^5$, evaluated by pulling $Y$ back to $\mathbb{R}^6 \setminus \{0\}$ via
`unitSphereProj`. -/
def hyperMomentumSq (Y : HyperSphere → ℂ) (u : HyperSphere) : ℂ :=
  -Laplacian.laplacian (fun y : ConfigSpace ↦ Y (unitSphereProj y)) (u : ConfigSpace) +
    ((15 : ℂ) / 4) * Y u

theorem hyperMomentumSq_def (Y : HyperSphere → ℂ) (u : HyperSphere) : hyperMomentumSq Y u =
    -Laplacian.laplacian (fun y : ConfigSpace ↦ Y (unitSphereProj y)) (u : ConfigSpace) +
      ((15 : ℂ) / 4) * Y u := by rfl

private lemma deriv_rpow_mul_real {a r : ℝ} (hr : r ≠ 0) {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ r) :
    deriv (fun t : ℝ ↦ t ^ a * φ t) r = a * r ^ (a - 1) * φ r + r ^ a * deriv φ r ∧
    deriv (deriv (fun t : ℝ ↦ t ^ a * φ t)) r =
      a * (a - 1) * r ^ (a - 2) * φ r + 2 * a * r ^ (a - 1) * deriv φ r +
        r ^ a * deriv (deriv φ) r := by
  have hg : ∀ (b t : ℝ), t ≠ 0 → HasDerivAt (fun s : ℝ ↦ s ^ b) (b * t ^ (b - 1)) t :=
    fun b t ht ↦ Real.hasDerivAt_rpow_const (Or.inl ht)
  have hφd : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ φ t :=
    (hφ.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  refine ⟨((hg a r hr).mul (hφ.differentiableAt (by norm_num)).hasDerivAt).deriv, ?_⟩
  have hev : deriv (fun t : ℝ ↦ t ^ a * φ t) =ᶠ[𝓝 r]
      fun t : ℝ ↦ a * t ^ (a - 1) * φ t + t ^ a * deriv φ t := by
    filter_upwards [isOpen_ne.mem_nhds hr, hφd] with t ht htd
    exact ((hg a t ht).mul htd.hasDerivAt).deriv
  have h1 := ((hg (a - 1) r hr).const_mul a).mul (hφ.differentiableAt (by norm_num)).hasDerivAt
  have h2 := (hg a r hr).mul ((contDiffAt_deriv_real hφ).differentiableAt one_ne_zero).hasDerivAt
  rw [hev.deriv_eq]
  exact (h1.add h2).deriv.trans (by rw [sub_sub, one_add_one_eq_two]; ring)

private lemma laplacian_radial_harmonic_real {k : ℕ} {p : MvPolynomial (Fin 6) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ k) {φ : ℝ → ℝ}
    {X : ConfigSpace} (hX : X ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖X‖) : Laplacian.laplacian
      (fun y : ConfigSpace ↦
        ‖y‖ ^ (-(5 : ℝ) / 2 - k) * φ ‖y‖ * MvPolynomial.eval (fun i ↦ y i) p) X =
      ‖X‖ ^ (-(5 : ℝ) / 2 - k) *
        (deriv (deriv φ) ‖X‖ - hyperEll k * (hyperEll k + 1) / ‖X‖ ^ 2 * φ ‖X‖) *
        MvPolynomial.eval (fun i ↦ X i) p := by
  rcases MvPolynomial.mem_harmonicSubmodule_iff.mp hp with ⟨hp_hom, hp_lap⟩
  set a : ℝ := -(5 : ℝ) / 2 - k; set R : ℝ → ℝ := fun r ↦ r ^ a * φ r
  set f : ConfigSpace → ℝ := fun y ↦ R ‖y‖
  set H : ConfigSpace → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hR : ContDiffAt ℝ 2 R ‖X‖ := (contDiffAt_id.rpow_const_of_ne hX_pos.ne').mul hφ
  have hf : ContDiffAt ℝ 2 f X := hR.comp X (contDiffAt_norm ℝ hX)
  have hH : ContDiffAt ℝ 2 H X := (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap p).contDiff.contDiffAt
  have hΔH : Laplacian.laplacian H X = 0 := by
    have hle := congrFun (MvPolynomial.laplacian_eval_euclidean p) X
    change Laplacian.laplacian H X =
      MvPolynomial.eval (fun i ↦ X i) (MvPolynomial.laplacian p) at hle
    rw [hle, hp_lap, map_zero]
  have hΔf : Laplacian.laplacian f X = deriv (deriv R) ‖X‖ + 5 * deriv R ‖X‖ / ‖X‖ := by
    have hcomp := hR.laplacian_comp_norm hX
    have hdim : (Module.finrank ℝ ConfigSpace : ℝ) = 6 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hdim] at hcomp; convert hcomp using 2; ring
  have hf_fderiv : HasFDerivAt f ((deriv R ‖X‖ * ‖X‖⁻¹) • innerSL ℝ X) X := by
    have h1 := (hR.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt X
      (TauCeti.hasFDerivAt_norm_of_ne hX)
    rw [smul_smul] at h1; exact h1
  have hinner_grad : ⟪∇ f X, ∇ H X⟫_ℝ = deriv R ‖X‖ * ‖X‖⁻¹ * ((k : ℝ) * H X) := by
    rw [inner_gradient_left, hf_fderiv.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm, inner_gradient_left, MvPolynomial.fderiv_eval_euclidean_apply p X X]
    have hs := congrArg (MvPolynomial.eval fun j ↦ X j) hp_hom.sum_X_mul_pderiv
    simp only [map_sum, map_mul, MvPolynomial.eval_X, map_natCast, nsmul_eq_mul] at hs
    have heuler : ∑ i : Fin 6, MvPolynomial.eval (fun j ↦ X j) (MvPolynomial.pderiv i p) * X i =
        (k : ℝ) * H X := by rw [← hs]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [heuler]
  obtain ⟨hR1, hR2⟩ := deriv_rpow_mul_real hX_pos.ne' hφ
  have hpow_m1 : ‖X‖ ^ (a - 1) = ‖X‖ ^ a * ‖X‖⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hX_pos, sub_eq_add_neg]
  have hpow_m2 : ‖X‖ ^ (a - 2) = ‖X‖ ^ a * ‖X‖⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos, sub_eq_add_neg]
  have heig : a * (a - 1) + (2 * (k : ℝ) + 5) * a = -(hyperEll k * (hyperEll k + 1)) := by
    dsimp [a]; rw [hyperEll_def]; ring
  have hzero : 2 * a + 2 * (k : ℝ) + 5 = 0 := by dsimp [a]; ring
  change Laplacian.laplacian (fun y : ConfigSpace ↦ f y * H y) X = _
  rw [hf.laplacian_fun_mul hH, hΔH, mul_zero, zero_add, hinner_grad, hΔf, hR1, hR2,
    hpow_m1, hpow_m2, div_eq_mul_inv, div_eq_mul_inv]
  have hring : 2 * ((a * (‖X‖ ^ a * ‖X‖⁻¹) * φ ‖X‖ + ‖X‖ ^ a * deriv φ ‖X‖) * ‖X‖⁻¹ *
        ((k : ℝ) * H X)) + H X * (a * (a - 1) * (‖X‖ ^ a * ‖X‖⁻¹ ^ 2) * φ ‖X‖ +
        2 * a * (‖X‖ ^ a * ‖X‖⁻¹) * deriv φ ‖X‖ + ‖X‖ ^ a * deriv (deriv φ) ‖X‖ +
        5 * (a * (‖X‖ ^ a * ‖X‖⁻¹) * φ ‖X‖ + ‖X‖ ^ a * deriv φ ‖X‖) * ‖X‖⁻¹) =
      ((a * (a - 1) + (2 * (k : ℝ) + 5) * a) * (‖X‖ ^ a * ‖X‖⁻¹ ^ 2) * φ ‖X‖ +
        (2 * a + 2 * (k : ℝ) + 5) * (‖X‖ ^ a * ‖X‖⁻¹) * deriv φ ‖X‖ +
        ‖X‖ ^ a * deriv (deriv φ) ‖X‖) * H X := by ring
  rw [hring, heig, hzero]; ring

private lemma contDiffAt_radial_harmonic_real {k : ℕ} {p : MvPolynomial (Fin 6) ℝ}
    {φ : ℝ → ℝ} {X : ConfigSpace} (hX : X ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖X‖) : ContDiffAt ℝ 2
      (fun y : ConfigSpace ↦
        ‖y‖ ^ (-(5 : ℝ) / 2 - k) * φ ‖y‖ * MvPolynomial.eval (fun i ↦ y i) p) X :=
  (((contDiffAt_id.rpow_const_of_ne (norm_ne_zero_iff.mpr hX)).mul hφ).comp X
    (contDiffAt_norm ℝ hX)).mul
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap p).contDiff.contDiffAt

private lemma deriv_deriv_complex_ofReal_add_I {ψ : ℝ → ℂ} {r : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ r) : deriv (deriv ψ) r =
      ((deriv (deriv fun t : ℝ ↦ (ψ t).re) r : ℝ) : ℂ) +
        Complex.I * ((deriv (deriv fun t : ℝ ↦ (ψ t).im) r : ℝ) : ℂ) := by
  set u : ℝ → ℝ := fun t ↦ (ψ t).re; set v : ℝ → ℝ := fun t ↦ (ψ t).im
  have hu : ContDiffAt ℝ 2 u r := Complex.reCLM.contDiff.contDiffAt.comp r hψ
  have hv : ContDiffAt ℝ 2 v r := Complex.imCLM.contDiff.contDiffAt.comp r hψ
  have hψ_eq : ψ = fun t : ℝ ↦ (u t : ℂ) + Complex.I * (v t : ℂ) := by
    funext t; dsimp [u, v]; rw [mul_comm Complex.I _, Complex.re_add_im]
  have hderiv1 : deriv ψ =ᶠ[𝓝 r]
      fun t : ℝ ↦ ((deriv u t : ℝ) : ℂ) + Complex.I * ((deriv v t : ℝ) : ℂ) := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with t hut hvt
    rw [hψ_eq]
    exact ((hut.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.add
      ((hvt.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.const_mul Complex.I)).deriv
  rw [hderiv1.deriv_eq]
  exact (((contDiffAt_deriv_real hu).differentiableAt one_ne_zero).hasDerivAt.ofReal_comp.add
    (((contDiffAt_deriv_real hv).differentiableAt
      one_ne_zero).hasDerivAt.ofReal_comp.const_mul Complex.I)).deriv

private lemma ofReal_cpow_neg_five_div_two {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (-(5 : ℂ) / 2)) = ((r ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [show (-(5 : ℂ) / 2) = (((-(5 : ℝ) / 2 : ℝ)) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr]

/-- **Six-dimensional radial-angular Laplacian separation**: on $\mathbb{R}^6 \setminus \{0\}$,
for any $C^2$ radial profile $\psi : \mathbb{R} \to \mathbb{C}$ and any degree-$k$ harmonic
homogeneous polynomial $p \in \mathcal{H}_k(\mathbb{R}^6)$, setting
$Y(X) = \|X\|^{-k} p(X)$ and $\Psi(X) = \|X\|^{-5/2} \psi(\|X\|) Y(X)$, we have
$$\Delta \Psi(X) = \|X\|^{-5/2} \left(\psi''(\|X\|) - \frac{\ell_k(\ell_k + 1)}{\|X\|^2}
\psi(\|X\|)\right) Y(X).$$ -/
theorem laplacian_radial_harmonic_separation {k : ℕ} {p : MvPolynomial (Fin 6) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ k) {ψ : ℝ → ℂ}
    {X : ConfigSpace} (hX : X ≠ 0) (hψ : ContDiffAt ℝ 2 ψ ‖X‖) : Laplacian.laplacian
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) p : ℝ) : ℂ)) X =
      ((‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) * (deriv (deriv ψ) ‖X‖ -
          ((hyperEll k * (hyperEll k + 1) : ℝ) : ℂ) / ((‖X‖ : ℂ) ^ 2) * ψ ‖X‖) *
        ((‖X‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ X i) p : ℝ) : ℂ) := by
  set u : ℝ → ℝ := fun t ↦ (ψ t).re; set v : ℝ → ℝ := fun t ↦ (ψ t).im
  have hu : ContDiffAt ℝ 2 u ‖X‖ := Complex.reCLM.contDiff.contDiffAt.comp ‖X‖ hψ
  have hv : ContDiffAt ℝ 2 v ‖X‖ := Complex.imCLM.contDiff.contDiffAt.comp ‖X‖ hψ
  let F : (ℝ → ℝ) → ConfigSpace → ℝ := fun φ y ↦
    ‖y‖ ^ (-(5 : ℝ) / 2 - k) * φ ‖y‖ * MvPolynomial.eval (fun i ↦ y i) p
  have hdecomp : (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
        ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) p : ℝ) : ℂ)) =ᶠ[𝓝 X]
      (fun y : ConfigSpace ↦
        Complex.ofRealCLM (F u y) + Complex.I • Complex.ofRealCLM (F v y)) := by
    filter_upwards [isOpen_ne.mem_nhds hX] with y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinv : (‖y‖⁻¹ ^ k : ℝ) = ‖y‖ ^ (-(k : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hy_pos.le]
    have hmul_pow : (‖y‖ ^ (-(5 : ℝ) / 2) : ℝ) * ‖y‖ ^ (-(k : ℝ)) =
        ‖y‖ ^ (-(5 : ℝ) / 2 - k) := by rw [← Real.rpow_add hy_pos]; ring_nf
    have hψ_split : ψ ‖y‖ = (u ‖y‖ : ℂ) + Complex.I * (v ‖y‖ : ℂ) := by
      dsimp [u, v]; rw [mul_comm Complex.I _, Complex.re_add_im]
    rw [ofReal_cpow_neg_five_div_two hy_pos.le, hinv, hψ_split]
    simp only [F, Complex.ofRealCLM_apply, smul_eq_mul, ← hmul_pow]; push_cast; ring
  have hFu : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ F u) X :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp X (contDiffAt_radial_harmonic_real hX hu)
  have hFv : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ F v) X :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp X (contDiffAt_radial_harmonic_real hX hv)
  rw [(laplacian_congr_nhds hdecomp).eq_of_nhds]
  change Laplacian.laplacian ((Complex.ofRealCLM ∘ F u) +
    fun y ↦ Complex.I • (Complex.ofRealCLM ∘ F v) y) X = _
  have hsmul : Laplacian.laplacian (fun y ↦ Complex.I • (Complex.ofRealCLM ∘ F v) y) X =
      Complex.I • Laplacian.laplacian (Complex.ofRealCLM ∘ F v) X := laplacian_smul Complex.I hFv
  rw [hFu.laplacian_add (hFv.const_smul Complex.I), hsmul,
    (contDiffAt_radial_harmonic_real hX hu).laplacian_CLM_comp_left,
    (contDiffAt_radial_harmonic_real hX hv).laplacian_CLM_comp_left]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [laplacian_radial_harmonic_real hp hX hu, laplacian_radial_harmonic_real hp hX hv,
    deriv_deriv_complex_ofReal_add_I hψ]
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hinvX : (‖X‖⁻¹ ^ k : ℝ) = ‖X‖ ^ (-(k : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hX_pos.le]
  have hmulX : (‖X‖ ^ (-(5 : ℝ) / 2) : ℝ) * ‖X‖ ^ (-(k : ℝ)) =
      ‖X‖ ^ (-(5 : ℝ) / 2 - k) := by rw [← Real.rpow_add hX_pos]; ring_nf
  have hψX : ψ ‖X‖ = (u ‖X‖ : ℂ) + Complex.I * (v ‖X‖ : ℂ) := by
    dsimp [u, v]; rw [mul_comm Complex.I _, Complex.re_add_im]
  rw [ofReal_cpow_neg_five_div_two hX_pos.le, hinvX, hψX, ← hmulX]; push_cast; ring

/-- Instantiation of 6D Laplacian separation on the concrete degree-$k$ harmonic family
`canonicalHarmonicPoly6D k`. -/
theorem laplacian_radial_harmonic_separation_canonical (k : ℕ) {ψ : ℝ → ℂ}
    {X : ConfigSpace} (hX : X ≠ 0) (hψ : ContDiffAt ℝ 2 ψ ‖X‖) : Laplacian.laplacian
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (canonicalHarmonicPoly6D k) : ℝ) : ℂ))
      X = ((‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) * (deriv (deriv ψ) ‖X‖ -
          ((hyperEll k * (hyperEll k + 1) : ℝ) : ℂ) / ((‖X‖ : ℂ) ^ 2) * ψ ‖X‖) *
        ((‖X‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ X i) (canonicalHarmonicPoly6D k) : ℝ) : ℂ) :=
  laplacian_radial_harmonic_separation (canonicalHarmonicPoly6D_mem_harmonicSubmodule k) hX hψ

private lemma eval_smul_of_isHomogeneous {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℝ} {k : ℕ} (hp : p.IsHomogeneous k) (c : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (fun i ↦ c * x i) p = c ^ k * MvPolynomial.eval x p := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hdeg : ∑ i : σ, d i = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hd)
  have hprod : ∏ i : σ, c ^ d i = c ^ k := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
  calc p.coeff d * ∏ i : σ, (c * x i) ^ d i
      = (∏ i : σ, c ^ d i) * (p.coeff d * ∏ i : σ, x i ^ d i) := by
        simp only [mul_pow, Finset.prod_mul_distrib]; ring
    _ = c ^ k * (p.coeff d * ∏ i : σ, x i ^ d i) := by rw [hprod]

/-- Regularity and separated 6D Laplacian action on a single hyperspherical partial-wave mode
$\|X\|^{-5/2} \psi(\|X\|) Y_K(\hat X)$. -/
theorem radialMode_laplacian (B : HypersphericalHarmonicBasis) (K : ℕ)
    {ψ : ℝ → ℂ} {X : ConfigSpace} (hX : X ≠ 0) (hψ : ContDiffAt ℝ 2 ψ ‖X‖) : ContDiffAt ℝ 2
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ * B.Y K (unitSphereProj y)) X ∧
    Laplacian.laplacian
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ * B.Y K (unitSphereProj y)) X =
      ((‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) * (deriv (deriv ψ) ‖X‖ -
          ((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / ((‖X‖ : ℂ) ^ 2) * ψ ‖X‖) *
        B.Y K (unitSphereProj X) := by
  set k : ℕ := B.deg K
  have hre_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp (B.polyRe_mem K)).1
  have him_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp (B.polyIm_mem K)).1
  have hY : ∀ y : ConfigSpace, y ≠ 0 →
      B.Y K (unitSphereProj y) =
        ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyRe K) : ℝ) : ℂ) +
        Complex.I * ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyIm K) : ℝ) : ℂ) := by
    intro y hy; rw [unitSphereProj_def]; split_ifs with h
    · exact (hy h).elim
    · rw [B.Y_eq K]; simp only [PiLp.smul_apply, smul_eq_mul]
      rw [eval_smul_of_isHomogeneous hre_hom, eval_smul_of_isHomogeneous him_hom]
  have heq : (fun y : ConfigSpace ↦
      ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ * B.Y K (unitSphereProj y)) =ᶠ[𝓝 X]
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyRe K) : ℝ) : ℂ) +
        Complex.I * (((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyIm K) : ℝ) : ℂ))) := by
    filter_upwards [isOpen_ne.mem_nhds hX] with y hy; rw [hY y hy]; ring
  have hcd_base : ContDiffAt ℝ 2
      (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖) X := by
    have heq_pow : (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2))) =ᶠ[𝓝 X]
        (fun y : ConfigSpace ↦ Complex.ofRealCLM (‖y‖ ^ (-(5 : ℝ) / 2))) := by
      filter_upwards [isOpen_ne.mem_nhds hX] with y hy
      rw [Complex.ofRealCLM_apply, ofReal_cpow_neg_five_div_two (norm_pos_iff.mpr hy).le]
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp X
      ((contDiffAt_norm ℝ hX).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hX))).congr_of_eventuallyEq heq_pow).mul
      (hψ.comp X (contDiffAt_norm ℝ hX))
  have hcd_poly : ∀ q : MvPolynomial (Fin 6) ℝ, ContDiffAt ℝ 2 (fun y : ConfigSpace ↦
      ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
        ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) q : ℝ) : ℂ)) X := fun q ↦
    hcd_base.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp X
      (((contDiffAt_norm ℝ hX).inv (norm_ne_zero_iff.mpr hX)).pow k |>.mul
        (AnalyticOnNhd.eval_continuousLinearMap
          (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap q).contDiff.contDiffAt))
  have hcd1 := hcd_poly (B.polyRe K); have hcd2 := hcd_poly (B.polyIm K)
  refine ⟨(hcd1.add (contDiffAt_const.mul hcd2)).congr_of_eventuallyEq heq, ?_⟩
  rw [(laplacian_congr_nhds heq).eq_of_nhds]; change Laplacian.laplacian
    ((fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyRe K) : ℝ) : ℂ)) +
      fun y : ConfigSpace ↦ Complex.I •
        (((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyIm K) : ℝ) : ℂ))) X = _
  have hsmul : Laplacian.laplacian (fun y : ConfigSpace ↦ Complex.I •
      (((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
        ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyIm K) : ℝ) : ℂ))) X =
      Complex.I • Laplacian.laplacian (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ *
          ((‖y‖⁻¹ ^ k * MvPolynomial.eval (fun i ↦ y i) (B.polyIm K) : ℝ) : ℂ)) X :=
    laplacian_smul Complex.I hcd2
  rw [hcd1.laplacian_add (hcd2.const_smul Complex.I), hsmul,
    laplacian_radial_harmonic_separation (B.polyRe_mem K) hX hψ,
    laplacian_radial_harmonic_separation (B.polyIm_mem K) hX hψ, smul_eq_mul, hY X hX]
  dsimp only [k]; ring

/-- **Hypermomentum eigenvalue equation**: for every hyperspherical harmonic basis $B$ and mode $K$,
$\mathbf{K}^2 Y_K(\hat X) = \ell_k(\ell_k + 1) Y_K(\hat X)$ with $k = \mathrm{deg}(K)$ and
$\ell_k = k + 3/2$. -/
theorem hyperMomentumSq_sphericalHarmonic (B : HypersphericalHarmonicBasis) (K : ℕ)
    (u : HyperSphere) :
    hyperMomentumSq (B.Y K) u =
      ((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) * B.Y K u := by
  have hu_norm : ‖(u : ConfigSpace)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : ConfigSpace) ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; exact zero_lt_one)
  set ψ : ℝ → ℂ := fun r ↦ (r : ℂ) ^ ((5 : ℂ) / 2)
  have hψ_real : ψ =ᶠ[𝓝 (1 : ℝ)] fun r ↦ Complex.ofRealCLM (r ^ ((5 : ℝ) / 2)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    dsimp only [ψ]
    rw [Complex.ofRealCLM_apply, show ((5 : ℂ) / 2) = (((5 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le]
  have hψ_cd : ContDiffAt ℝ 2 ψ ‖(u : ConfigSpace)‖ := by
    rw [hu_norm]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 1
      (contDiffAt_id.rpow_const_of_ne one_ne_zero)).congr_of_eventuallyEq hψ_real
  have hd1 : deriv ψ =ᶠ[𝓝 (1 : ℝ)] fun r : ℝ ↦ ((5 : ℂ) / 2) * (r : ℂ) ^ ((3 : ℂ) / 2) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    have h := (hasDerivAt_ofReal_cpow_const hr.ne' (r := (5 : ℂ) / 2) (by norm_num)).deriv
    exact h.trans (by ring_nf)
  have hd2 : deriv (deriv ψ) 1 = (15 : ℂ) / 4 := by
    rw [hd1.deriv_eq]
    have h := ((hasDerivAt_ofReal_cpow_const one_ne_zero (r := (3 : ℂ) / 2)
      (by norm_num)).const_mul ((5 : ℂ) / 2)).deriv
    exact h.trans (by simp; norm_num)
  have heq : (fun y : ConfigSpace ↦ B.Y K (unitSphereProj y)) =ᶠ[𝓝 (u : ConfigSpace)]
      fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ * B.Y K (unitSphereProj y) := by
    filter_upwards [isOpen_ne.mem_nhds hu_ne] with y hy
    have hy0 : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    have h1 : ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ ‖y‖ = 1 := by
      dsimp [ψ]; rw [← Complex.cpow_add _ _ hy0]; ring_nf; simp
    rw [h1, one_mul]
  have hmode := (radialMode_laplacian B K hu_ne hψ_cd).2
  have hu_proj : unitSphereProj (u : ConfigSpace) = u := by
    simpa using unitSphereProj_smul zero_lt_one u
  rw [hyperMomentumSq_def, (laplacian_congr_nhds heq).eq_of_nhds, hmode, hu_norm, hd2, hu_proj]
  simp only [ψ, Complex.ofReal_one, Complex.one_cpow, one_pow, div_one, mul_one, one_mul]
  ring

/-! ### 3. Complete $L^2(S^5; \mathbb{C})$ hyperspherical harmonic basis -/

private lemma finrank_sphericalHarmonicToSphereLpSubmodule_pos (d : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 6) d) := by
  have heq_sub : Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 6) d) =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 6) d) := by
    rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def]
    exact (Submodule.equivMapOfInjective _
      (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
        (volume : Measure ConfigSpace).toSphere) _).symm.finrank_eq
  rw [heq_sub, MvPolynomial.finrank_sphericalHarmonicSubmodule]
  have hnt : Nontrivial (MvPolynomial.harmonicSubmodule (Fin 6) ℝ d) :=
    ⟨⟨⟨canonicalHarmonicPoly6D d, canonicalHarmonicPoly6D_mem_harmonicSubmodule d⟩, 0,
      fun h ↦ canonicalHarmonicPoly6D_ne_zero d (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

private abbrev HarmIdx : Type :=
  Σ d : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 6) d))

private instance instInfiniteHarmIdx : Infinite HarmIdx :=
  Infinite.of_injective
    (fun d : ℕ ↦ ⟨d, ⟨0, finrank_sphericalHarmonicToSphereLpSubmodule_pos d⟩⟩)
    fun _ _ h ↦ congrArg Sigma.fst h

private def canonicalHarmIdxEquiv : ℕ ≃ HarmIdx :=
  let _ : Encodable HarmIdx := Encodable.ofCountable HarmIdx
  let _ : Denumerable HarmIdx := Denumerable.ofEncodableOfInfinite HarmIdx
  (Denumerable.eqv HarmIdx).symm

private lemma exists_poly_eq_hilbertBasis (idx : HarmIdx) :
    ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ idx.1,
      ContinuousMap.toLp 2 (volume : Measure ConfigSpace).toSphere ℝ (MvPolynomial.sphereEval p) =
        MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6) idx := by
  obtain ⟨Y, hY, hYp⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 6) idx)
  obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  exact ⟨p, hp, hYp⟩

private def canonicalHarmPolyOfIdx (idx : HarmIdx) : MvPolynomial (Fin 6) ℝ :=
  Classical.choose (exists_poly_eq_hilbertBasis idx)

private lemma canonicalHarmPolyOfIdx_mem (idx : HarmIdx) :
    canonicalHarmPolyOfIdx idx ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ idx.1 :=
  (Classical.choose_spec (exists_poly_eq_hilbertBasis idx)).1

private lemma toLp_canonicalHarmPolyOfIdx (idx : HarmIdx) :
    ContinuousMap.toLp 2 (volume : Measure ConfigSpace).toSphere ℝ
        (MvPolynomial.sphereEval (canonicalHarmPolyOfIdx idx)) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6) idx :=
  (Classical.choose_spec (exists_poly_eq_hilbertBasis idx)).2

/-- Complete real-valued $L^2(S^5; \mathbb{C})$-orthonormal hyperspherical harmonic basis
constructed from `MvPolynomial.sphericalHarmonicToSphereHilbertBasis`. -/
def completeHypersphericalHarmonics : HypersphericalHarmonicBasis where
  deg K := (canonicalHarmIdxEquiv K).1
  polyRe K := canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K)
  polyIm _ := 0
  polyRe_mem K := canonicalHarmPolyOfIdx_mem (canonicalHarmIdxEquiv K)
  polyIm_mem K := Submodule.zero_mem _
  Y K u := ((MvPolynomial.sphereEval
    (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K)) u : ℝ) : ℂ)
  Y_eq K u := by
    rw [MvPolynomial.sphereEval_apply, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  orthonormal K K' := by
    let μ : Measure HyperSphere := (volume : Measure ConfigSpace).toSphere
    let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6)
    let fK := MvPolynomial.sphereEval (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K))
    let fK' := MvPolynomial.sphereEval (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K'))
    have hint_real : (∫ u : HyperSphere, fK u * fK' u ∂μ) =
        ⟪ContinuousMap.toLp 2 μ ℝ fK, ContinuousMap.toLp 2 μ ℝ fK'⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [fK.coeFn_toLp (p := 2) (𝕜 := ℝ) μ,
        fK'.coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with u hu1 hu2
      rw [hu1, hu2, RCLike.inner_apply', starRingEnd_apply, star_trivial, mul_comm]
    have hf_int : Integrable (fun u : HyperSphere ↦ fK u * fK' u) μ :=
      (fK.continuous.mul fK'.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomp : (∫ u : HyperSphere, star ((fK u : ℝ) : ℂ) * ((fK' u : ℝ) : ℂ) ∂μ) =
        ((∫ u : HyperSphere, fK u * fK' u ∂μ : ℝ) : ℂ) := by
      have hcongr : (fun u : HyperSphere ↦ star ((fK u : ℝ) : ℂ) * ((fK' u : ℝ) : ℂ)) =
          fun u : HyperSphere ↦ Complex.ofRealCLM (fK u * fK' u) :=
        funext fun u ↦ by
          rw [Complex.star_def, Complex.conj_ofReal, Complex.ofRealCLM_apply, Complex.ofReal_mul]
      rw [hcongr]
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf_int
    change ∫ u : HyperSphere, star ((fK u : ℝ) : ℂ) * ((fK' u : ℝ) : ℂ) ∂hyperSphereMeasure = _
    rw [hyperSphereMeasure_def]
    change ∫ u : HyperSphere, star ((fK u : ℝ) : ℂ) * ((fK' u : ℝ) : ℂ) ∂μ = _
    rw [hcomp, hint_real]
    change ((⟪ContinuousMap.toLp 2 (volume : Measure ConfigSpace).toSphere ℝ
        (MvPolynomial.sphereEval (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K))),
      ContinuousMap.toLp 2 (volume : Measure ConfigSpace).toSphere ℝ
        (MvPolynomial.sphereEval (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K')))⟫_ℝ : ℝ) : ℂ) =
      _
    rw [toLp_canonicalHarmPolyOfIdx, toLp_canonicalHarmPolyOfIdx]
    have hor := orthonormal_iff_ite.mp b.orthonormal (canonicalHarmIdxEquiv K)
      (canonicalHarmIdxEquiv K')
    rw [hor]
    by_cases hKK' : K = K' <;> simp [hKK']

theorem completeHypersphericalHarmonics_realValued (K : ℕ) (u : HyperSphere) :
    (completeHypersphericalHarmonics.Y K u).im = 0 := by
  change (((MvPolynomial.sphereEval
    (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K)) u : ℝ) : ℂ)).im = 0
  exact Complex.ofReal_im _

private lemma completeHypersphericalHarmonics_Y_eq_sphereEval (K : ℕ) :
    ∀ u : HyperSphere, completeHypersphericalHarmonics.Y K u =
      ((MvPolynomial.sphereEval
        (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K)) u : ℝ) : ℂ) := fun _ ↦ rfl

private lemma inner_completeHypersphericalHarmonics_re_im (μ : Measure HyperSphere)
    [IsFiniteMeasure μ] (g : Lp ℂ 2 μ) (K : ℕ) :
    let Yc : C(HyperSphere, ℂ) :=
      ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩
    let fR := MvPolynomial.sphereEval (canonicalHarmPolyOfIdx (canonicalHarmIdxEquiv K))
    (⟪ContinuousMap.toLp 2 μ ℂ Yc, g⟫_ℂ).re =
      ⟪ContinuousMap.toLp 2 μ ℝ fR, Complex.reCLM.compLp g⟫_ℝ ∧
    (⟪ContinuousMap.toLp 2 μ ℂ Yc, g⟫_ℂ).im =
      ⟪ContinuousMap.toLp 2 μ ℝ fR, Complex.imCLM.compLp g⟫_ℝ := by
  intro Yc fR
  set yC := ContinuousMap.toLp 2 μ ℂ Yc
  set yR := ContinuousMap.toLp 2 μ ℝ fR
  have hint_eq : ⟪yC, g⟫_ℂ = ∫ u : HyperSphere, ((fR u : ℝ) : ℂ) * g u ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Yc.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with u hu
    rw [hu, RCLike.inner_apply']
    dsimp [Yc]
    rw [completeHypersphericalHarmonics_Y_eq_sphereEval, Complex.conj_ofReal, mul_comm]
  have hint_prod : Integrable (fun u : HyperSphere ↦ ((fR u : ℝ) : ℂ) * g u) μ := by
    refine ((Lp.memLp yC).integrable_mul (Lp.memLp g)).congr ?_
    filter_upwards [Yc.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with u hu
    change (ContinuousMap.toLp 2 μ ℂ Yc) u * g u = _
    rw [hu]; dsimp [Yc, fR]; rw [completeHypersphericalHarmonics_Y_eq_sphereEval]
  have hre : (⟪yC, g⟫_ℂ).re = ⟪yR, Complex.reCLM.compLp g⟫_ℝ := by
    rw [hint_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fR.coeFn_toLp (p := 2) (𝕜 := ℝ) μ,
      Complex.reCLM.coeFn_compLp g] with u hu1 hu2
    rw [show yR = ContinuousMap.toLp 2 μ ℝ fR from rfl, hu1, hu2]
    simp [Complex.mul_re, mul_comm]
  have him : (⟪yC, g⟫_ℂ).im = ⟪yR, Complex.imCLM.compLp g⟫_ℝ := by
    rw [hint_eq, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_prod,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fR.coeFn_toLp (p := 2) (𝕜 := ℝ) μ,
      Complex.imCLM.coeFn_compLp g] with u hu1 hu2
    rw [show yR = ContinuousMap.toLp 2 μ ℝ fR from rfl, hu1, hu2]
    simp [Complex.mul_im, mul_comm]
  exact ⟨hre, him⟩

private lemma hilbertBasis_eq_zero_of_inner_eq_zero {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {v : H} (hv : ∀ i : ι, ⟪b i, v⟫_ℝ = 0) : v = 0 := by
  have hsum0 : (fun i : ι ↦ b.repr v i • b i) = 0 :=
    funext fun i ↦ by rw [Pi.zero_apply, b.repr_apply_apply, hv i, zero_smul]
  exact (b.hasSum_repr v).unique (hsum0 ▸ hasSum_zero)

/-- Completeness of `completeHypersphericalHarmonics` in $L^2(S^5; \mathbb{C})$: any
square-integrable function orthogonal to every hyperspherical harmonic mode vanishes in
$L^2(S^5; \mathbb{C})$. -/
theorem completeHypersphericalHarmonics_complete (g : Lp ℂ 2 hyperSphereMeasure)
    (hg : ∀ K : ℕ, ⟪ContinuousMap.toLp 2 hyperSphereMeasure ℂ
      ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩,
      g⟫_ℂ = 0) : g = 0 := by
  have hgen : ∀ (μ : Measure HyperSphere) [IsFiniteMeasure μ],
      μ = (volume : Measure ConfigSpace).toSphere →
      ∀ (g : Lp ℂ 2 μ), (∀ K : ℕ, ⟪ContinuousMap.toLp 2 μ ℂ
        ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩,
        g⟫_ℂ = 0) → g = 0 := by
    rintro μ _ rfl g hg
    have hre_coord : ∀ idx : HarmIdx,
        ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6) idx,
          Complex.reCLM.compLp g⟫_ℝ = 0 := fun idx ↦ by
      have hK := (inner_completeHypersphericalHarmonics_re_im
        (volume : Measure ConfigSpace).toSphere g (canonicalHarmIdxEquiv.symm idx)).1
      rw [hg (canonicalHarmIdxEquiv.symm idx), Complex.zero_re,
        canonicalHarmIdxEquiv.apply_symm_apply idx, toLp_canonicalHarmPolyOfIdx idx] at hK
      exact hK.symm
    have hre0 : Complex.reCLM.compLp g = 0 :=
      hilbertBasis_eq_zero_of_inner_eq_zero
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6)) hre_coord
    have him_coord : ∀ idx : HarmIdx,
        ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6) idx,
          Complex.imCLM.compLp g⟫_ℝ = 0 := fun idx ↦ by
      have hK := (inner_completeHypersphericalHarmonics_re_im
        (volume : Measure ConfigSpace).toSphere g (canonicalHarmIdxEquiv.symm idx)).2
      rw [hg (canonicalHarmIdxEquiv.symm idx), Complex.zero_im,
        canonicalHarmIdxEquiv.apply_symm_apply idx, toLp_canonicalHarmPolyOfIdx idx] at hK
      exact hK.symm
    have him0 : Complex.imCLM.compLp g = 0 :=
      hilbertBasis_eq_zero_of_inner_eq_zero
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 6)) him_coord
    have hae_re : (Complex.reCLM.compLp g : HyperSphere → ℝ) =ᵐ[
        (volume : Measure ConfigSpace).toSphere] 0 :=
      hre0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ConfigSpace).toSphere
    have hae_im : (Complex.imCLM.compLp g : HyperSphere → ℝ) =ᵐ[
        (volume : Measure ConfigSpace).toSphere] 0 :=
      him0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ConfigSpace).toSphere
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g,
      Lp.coeFn_zero ℂ 2 (volume : Measure ConfigSpace).toSphere, hae_re, hae_im]
      with u hu1 hu2 hu3 hu4 hu5
    rw [hu3]; apply Complex.ext
    · simp [← Complex.reCLM_apply, ← hu1, hu4]
    · simp [← Complex.imCLM_apply, ← hu2, hu5]
  exact hgen hyperSphereMeasure hyperSphereMeasure_def g hg

/-- Norm density of the linear span of `completeHypersphericalHarmonics` in
$L^2(S^5; \mathbb{C})$. -/
theorem completeHypersphericalHarmonics_dense :
    (Submodule.span ℂ (Set.range fun K : ℕ ↦ ContinuousMap.toLp 2 hyperSphereMeasure ℂ
      ⟨completeHypersphericalHarmonics.Y K,
        completeHypersphericalHarmonics.continuous K⟩)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff, eq_bot_iff]
  intro g hg
  change g ∈ (⊥ : Submodule ℂ (Lp ℂ 2 hyperSphereMeasure))
  rw [Submodule.mem_bot]
  refine completeHypersphericalHarmonics_complete g fun K ↦ ?_
  exact (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨K, rfl⟩)

/-- Complete orthonormal `HilbertBasis ℕ ℂ (Lp ℂ 2 hyperSphereMeasure)` realized by
`completeHypersphericalHarmonics`. -/
def completeHypersphericalHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 hyperSphereMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun K : ℕ ↦ ContinuousMap.toLp 2 hyperSphereMeasure ℂ
      ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩)
    (orthonormal_iff_ite.mpr fun K K' ↦ by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (∫ u : HyperSphere, ⟪(ContinuousMap.toLp 2 hyperSphereMeasure ℂ
            ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩) u,
          (ContinuousMap.toLp 2 hyperSphereMeasure ℂ
            ⟨completeHypersphericalHarmonics.Y K',
              completeHypersphericalHarmonics.continuous K'⟩) u⟫_ℂ ∂hyperSphereMeasure) =
          ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
            completeHypersphericalHarmonics.Y K' u ∂hyperSphereMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [(⟨completeHypersphericalHarmonics.Y K,
            completeHypersphericalHarmonics.continuous K⟩ : C(HyperSphere, ℂ)).coeFn_toLp
            (p := 2) (𝕜 := ℂ) hyperSphereMeasure,
          (⟨completeHypersphericalHarmonics.Y K',
            completeHypersphericalHarmonics.continuous K'⟩ : C(HyperSphere, ℂ)).coeFn_toLp
            (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu1 hu2
        rw [hu1, hu2, RCLike.inner_apply']
        simp [mul_comm]
      rw [hcongr, completeHypersphericalHarmonics.orthonormal K K'])
    (by
      rw [eq_bot_iff]
      intro g hg
      change g ∈ (⊥ : Submodule ℂ (Lp ℂ 2 hyperSphereMeasure))
      rw [Submodule.mem_bot]
      exact completeHypersphericalHarmonics_complete g fun K ↦
        (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨K, rfl⟩))

@[simp, grind =]
theorem completeHypersphericalHilbertBasis_apply (K : ℕ) :
    completeHypersphericalHilbertBasis K = ContinuousMap.toLp 2 hyperSphereMeasure ℂ
      ⟨completeHypersphericalHarmonics.Y K, completeHypersphericalHarmonics.continuous K⟩ := by
  rw [completeHypersphericalHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end Papers.arxiv_2206_07374
