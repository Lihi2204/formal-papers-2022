module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Polychrou, "Solutions of the
   Sinh-Gordon and Sine-Gordon equations and applications", arXiv:2212.09546,
   https://arxiv.org/abs/2212.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HarmonicSurface.ReichStrebel
public import PaperLib.Geometry.Riemannian.IsothermalEikonal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Planar Calculus, Elliptic Gordon PDEs, and Bäcklund Compatibility

This module establishes the shared planar calculus, elliptic sinh-Gordon and sine-Gordon PDE
predicates, and Bäcklund integrability theorems for Giannis Polychrou, *Solutions of the
Sinh-Gordon and sine-Gordon equations and applications* (`arXiv:2212.09546`), built over
`Mathlib`, `TauCeti`, and `PaperLib`:

1. **Planar Euclidean transport and Cartesian rectangles**: the linear isometry equivalence
   `complexToEuclid2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` transporting open sets, `C^n`
   regularity, and `TauCeti.Manifold.euclidLaplacian2D` to `Δ`; open Cartesian rectangles
   `openComplexRect`.
2. **Real directional partial derivatives and Wirtinger calculus**: `partialX` and `partialY`
   with slice `deriv` formulas, one-coordinate evaluations, Schwarz mixed-partial symmetry,
   `Δ = ∂_x² + ∂_y²`, and Wirtinger conjugation, real-cast, and `∂_{\bar z} ∂_z = Δ / 4`
   identities.
3. **Elliptic sinh-Gordon, elliptic sine-Gordon, and Bäcklund compatibility**: solution predicates
   `IsSinhGordonSolOn`, `IsSineGordonSolOn`, and the first-order Bäcklund system
   `IsSinhSineBacklundPairOn`, together with the `C²` integrability theorems proving that
   every `C²` Bäcklund pair solves both `Δ w = 2 sinh(2 w)` and `Δ θ = -2 sin(2 θ)`, plus constant
   and non-constant soliton witnesses.

## Main declarations

- **Planar calculus**: `complexToEuclid2`, `euclidLaplacian2D_comp_complexToEuclid2_symm`,
  `openComplexRect`, `partialX`, `partialY`, `partialX_eq_deriv`, `partialY_eq_deriv`,
  `partialX_partialY_comm`, `laplacian_eq_partialX_add_partialY`,
  `planarWirtingerDeriv_conj_comp`, `planarWirtingerDerivBar_conj_comp`,
  `planarWirtingerDeriv_ofReal_comp`, `planarWirtingerDerivBar_ofReal_comp`,
  `planarWirtingerDerivBar_planarWirtingerDeriv`, `planarWirtingerDeriv_planarWirtingerDerivBar`.
- **Elliptic Gordon PDEs and Bäcklund transformation**: `IsSinhGordonSolOn`,
  `IsSineGordonSolOn`, `IsSinhSineBacklundPairOn`,
  `IsSinhSineBacklundPairOn.isSinhGordonSolOn`, `IsSinhSineBacklundPairOn.isSineGordonSolOn`,
  `IsSinhSineBacklundPairOn.isSinhGordonSolOn_and_isSineGordonSolOn`,
  `isSinhSineBacklundPairOn_soliton_rightHalfPlane`.

## Source correspondence

- `arXiv:2212.09546`:
  - Section 1, Eq. `\label{sinh-Gordon eqn}`: `IsSinhGordonSolOn`.
  - Section 1, Eq. `\label{sine-Gordon eq}` and Section 4,
    Eq. `\label{sineGordoneq}`: `IsSineGordonSolOn`.
  - Section 1, Eqs. `\label{Back1intro}`–`\label{Back2intro}` and
    Section 4, Eqs. `\label{Back1}`–`\label{Back2}`: `IsSinhSineBacklundPairOn`,
    `IsSinhSineBacklundPairOn.isSinhGordonSolOn`, `IsSinhSineBacklundPairOn.isSineGordonSolOn`.
  - Section 2, Wirtinger operators and coordinate partials:
    `partialX`, `partialY`, `planarWirtingerDeriv_eq_partial`, `planarWirtingerDerivBar_eq_partial`.

## Formalization Notes

In Section 1 of `arXiv:2212.09546`, Eq. `\label{sine-Gordon eq}` writes `Δ θ = -l sin(2 θ)` and
the following sentence states `l = -2`, whereas Section 4 and the Bäcklund
system (`\label{Back1intro}`–`\label{Back2intro}`) use `Δ θ = -2 sin(2 θ)`, corresponding to `l = 2`
in `IsSineGordonSolOn l Ω θ`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Laplacian Manifold Topology

/-! ### 1. Planar Euclidean Transport and Open Cartesian Rectangles -/

section EuclidTransport

/-- Canonical real linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`z = x + i y` to `(x, y)` via the orthonormal basis `(1, i)`. -/
noncomputable def complexToEuclid2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  orthonormalBasisOneI.repr

lemma complexToEuclid2_def : complexToEuclid2 = orthonormalBasisOneI.repr := rfl

@[simp, grind =] lemma complexToEuclid2_apply_zero (z : ℂ) : complexToEuclid2 z 0 = z.re := by
  simp [complexToEuclid2_def]

@[simp, grind =] lemma complexToEuclid2_apply_one (z : ℂ) : complexToEuclid2 z 1 = z.im := by
  simp [complexToEuclid2_def]

@[simp, grind =] lemma complexToEuclid2_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclid2.symm p = (p 0 : ℂ) + (p 1 : ℂ) * I := by
  rw [complexToEuclid2_def, orthonormalBasisOneI_repr_symm_apply]

@[grind =] lemma complexToEuclid2_symm_re (p : EuclideanSpace ℝ (Fin 2)) :
    (complexToEuclid2.symm p).re = p 0 := by simp

@[grind =] lemma complexToEuclid2_symm_im (p : EuclideanSpace ℝ (Fin 2)) :
    (complexToEuclid2.symm p).im = p 1 := by simp

lemma complexToEuclid2_one : complexToEuclid2 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp

lemma complexToEuclid2_I : complexToEuclid2 I = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

lemma complexToEuclid2_symm_single_zero :
    complexToEuclid2.symm (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp

lemma complexToEuclid2_symm_single_one :
    complexToEuclid2.symm (EuclideanSpace.single 1 (1 : ℝ)) = I := by simp

lemma image_complexToEuclid2_eq_preimage_symm (U : Set ℂ) :
    complexToEuclid2 '' U = complexToEuclid2.symm ⁻¹' U :=
  complexToEuclid2.toEquiv.image_eq_preimage_symm U

/-- Openness transport along `complexToEuclid2.symm` preimages. -/
@[simp] theorem isOpen_preimage_complexToEuclid2_symm {U : Set ℂ} :
    IsOpen (complexToEuclid2.symm ⁻¹' U) ↔ IsOpen U :=
  complexToEuclid2.symm.toHomeomorph.isOpen_preimage

/-- Openness transport along `complexToEuclid2` preimages. -/
@[simp] theorem isOpen_preimage_complexToEuclid2 {V : Set (EuclideanSpace ℝ (Fin 2))} :
    IsOpen (complexToEuclid2 ⁻¹' V) ↔ IsOpen V :=
  complexToEuclid2.toHomeomorph.isOpen_preimage

/-- Openness transport along `complexToEuclid2` images. -/
@[simp] theorem isOpen_image_complexToEuclid2 {U : Set ℂ} :
    IsOpen (complexToEuclid2 '' U) ↔ IsOpen U :=
  complexToEuclid2.toHomeomorph.isOpen_image

/-- `ContDiffOn` transport from `ℂ` to `EuclideanSpace ℝ (Fin 2)` along `complexToEuclid2.symm`
preimages. -/
@[simp] theorem contDiffOn_comp_complexToEuclid2_symm_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : ℂ → E} {U : Set ℂ} :
    ContDiffOn ℝ n (f ∘ complexToEuclid2.symm) (complexToEuclid2.symm ⁻¹' U) ↔
      ContDiffOn ℝ n f U := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.comp complexToEuclid2.symm.contDiff.contDiffOn fun _ hp ↦ hp⟩
  have hf : f = (f ∘ complexToEuclid2.symm) ∘ complexToEuclid2 :=
    funext fun z ↦ congrArg f (complexToEuclid2.symm_apply_apply z).symm
  rw [hf]
  exact h.comp complexToEuclid2.contDiff.contDiffOn fun z hz ↦ by
    simpa only [mem_preimage, LinearIsometryEquiv.symm_apply_apply] using hz

/-- `ContDiffOn` transport from `ℂ` to `EuclideanSpace ℝ (Fin 2)` along `complexToEuclid2`
images. -/
theorem contDiffOn_comp_complexToEuclid2_symm_image_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : ℂ → E} {U : Set ℂ} :
    ContDiffOn ℝ n (f ∘ complexToEuclid2.symm) (complexToEuclid2 '' U) ↔ ContDiffOn ℝ n f U := by
  rw [image_complexToEuclid2_eq_preimage_symm, contDiffOn_comp_complexToEuclid2_symm_iff]

/-- `ContDiffOn` transport from `EuclideanSpace ℝ (Fin 2)` to `ℂ` along `complexToEuclid2`. -/
@[simp] theorem contDiffOn_comp_complexToEuclid2_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {g : EuclideanSpace ℝ (Fin 2) → E}
    {V : Set (EuclideanSpace ℝ (Fin 2))} :
    ContDiffOn ℝ n (g ∘ complexToEuclid2) (complexToEuclid2 ⁻¹' V) ↔ ContDiffOn ℝ n g V := by
  refine ⟨fun h ↦ ?_, fun hg ↦ hg.comp complexToEuclid2.contDiff.contDiffOn fun _ hz ↦ hz⟩
  have hg : g = (g ∘ complexToEuclid2) ∘ complexToEuclid2.symm :=
    funext fun p ↦ congrArg g (complexToEuclid2.apply_symm_apply p).symm
  rw [hg]
  exact h.comp complexToEuclid2.symm.contDiff.contDiffOn fun p hp ↦ by
    simpa only [mem_preimage, LinearIsometryEquiv.apply_symm_apply] using hp

/-- Exact Laplacian transport: `euclidLaplacian2D (f ∘ complexToEuclid2.symm) (complexToEuclid2 z)`
agrees unconditionally with Mathlib's coordinate-free Laplacian `Δ f z` on `ℂ`. -/
theorem euclidLaplacian2D_comp_complexToEuclid2_symm (f : ℂ → ℝ) (z : ℂ) :
    TauCeti.Manifold.euclidLaplacian2D (f ∘ complexToEuclid2.symm) (complexToEuclid2 z) =
      Δ f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := complexToEuclid2.symm.toContinuousLinearEquiv
  have hcomp : iteratedFDeriv ℝ 2 (f ∘ e) (complexToEuclid2 z) =
      (iteratedFDeriv ℝ 2 f (e (complexToEuclid2 z))).compContinuousLinearMap fun _ ↦
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
    simp only [← iteratedFDerivWithin_univ]
    exact e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ _) 2
  have he0 :
      (fun i ↦ (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
        (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] i)) = ![1, 1] := by
    ext i; fin_cases i <;> simp [e]
  have he1 :
      (fun i ↦ (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
        (![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] i)) = ![I, I] := by
    ext i; fin_cases i <;> simp [e]
  have hez : e (complexToEuclid2 z) = z := complexToEuclid2.symm_apply_apply z
  rw [TauCeti.Manifold.euclidLaplacian2D_def]
  change iteratedFDeriv ℝ 2 (f ∘ e) (complexToEuclid2 z)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] +
      iteratedFDeriv ℝ 2 (f ∘ e) (complexToEuclid2 z)
        ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] = Δ f z
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, he0, he1, hez,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z]

/-- Dual Laplacian transport: `Δ (g ∘ complexToEuclid2) z` agrees with
`euclidLaplacian2D g (complexToEuclid2 z)`. -/
theorem laplacian_comp_complexToEuclid2 (g : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℂ) :
    Δ (g ∘ complexToEuclid2) z = TauCeti.Manifold.euclidLaplacian2D g (complexToEuclid2 z) := by
  have hg : (g ∘ complexToEuclid2) ∘ complexToEuclid2.symm = g :=
    funext fun p ↦ congrArg g (complexToEuclid2.apply_symm_apply p)
  rw [← euclidLaplacian2D_comp_complexToEuclid2_symm (g ∘ complexToEuclid2) z, hg]

/-- Cartesian product rectangle `{z ∈ ℂ | z.re ∈ Ix ∧ z.im ∈ Iy}` in the complex plane. -/
def openComplexRect (Ix Iy : Set ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Ix ∧ z.im ∈ Iy}

lemma openComplexRect_def (Ix Iy : Set ℝ) :
    openComplexRect Ix Iy = {z : ℂ | z.re ∈ Ix ∧ z.im ∈ Iy} := rfl

@[simp, grind =] lemma mem_openComplexRect_iff {Ix Iy : Set ℝ} {z : ℂ} :
    z ∈ openComplexRect Ix Iy ↔ z.re ∈ Ix ∧ z.im ∈ Iy := Iff.rfl

lemma mk_mem_openComplexRect_iff {Ix Iy : Set ℝ} {x y : ℝ} :
    (x : ℂ) + (y : ℂ) * I ∈ openComplexRect Ix Iy ↔ x ∈ Ix ∧ y ∈ Iy := by simp

/-- If `Ix` and `Iy` are open subsets of `ℝ`, then `openComplexRect Ix Iy` is open in `ℂ`. -/
theorem isOpen_openComplexRect {Ix Iy : Set ℝ} (hx : IsOpen Ix) (hy : IsOpen Iy) :
    IsOpen (openComplexRect Ix Iy) :=
  (hx.preimage continuous_re).inter (hy.preimage continuous_im)

/-- Nonemptiness of `openComplexRect Ix Iy` from nonemptiness of `Ix` and `Iy`. -/
theorem openComplexRect_nonempty {Ix Iy : Set ℝ} (hx : Ix.Nonempty) (hy : Iy.Nonempty) :
    (openComplexRect Ix Iy).Nonempty := by
  rcases hx with ⟨x, hx⟩
  rcases hy with ⟨y, hy⟩
  exact ⟨(x : ℂ) + (y : ℂ) * I, by simp [hx, hy]⟩

end EuclidTransport

/-! ### 2. Real Directional Partial Derivatives `partialX` and `partialY` -/

section PartialDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real partial derivative `∂_x f(z) := Df(z)(1)` in the direction `1 : ℂ`. -/
noncomputable def partialX (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z 1

lemma partialX_def (f : ℂ → E) : partialX f = fun z ↦ fderiv ℝ f z 1 := rfl

@[grind =] lemma partialX_apply (f : ℂ → E) (z : ℂ) : partialX f z = fderiv ℝ f z 1 := rfl

/-- Real partial derivative `∂_y f(z) := Df(z)(I)` in the direction `I : ℂ`. -/
noncomputable def partialY (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z I

lemma partialY_def (f : ℂ → E) : partialY f = fun z ↦ fderiv ℝ f z I := rfl

@[grind =] lemma partialY_apply (f : ℂ → E) (z : ℂ) : partialY f z = fderiv ℝ f z I := rfl

/-- Germ invariance of `partialX`. -/
theorem eventuallyEq_partialX {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    partialX f₁ z = partialX f₂ z := by
  rw [partialX_apply, partialX_apply, h.fderiv_eq]

/-- Germ invariance of `partialY`. -/
theorem eventuallyEq_partialY {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    partialY f₁ z = partialY f₂ z := by
  rw [partialY_apply, partialY_apply, h.fderiv_eq]

/-- Decomposition of the real Fréchet derivative on `ℂ` into `partialX` and `partialY`:
`Df(z)(v) = v.re • ∂_x f(z) + v.im • ∂_y f(z)`. -/
theorem fderiv_apply_eq_partialX_add_partialY (f : ℂ → E) (z v : ℂ) :
    fderiv ℝ f z v = v.re • partialX f z + v.im • partialY f z := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    have h := (re_add_im v).symm
    simpa only [real_smul, mul_one] using h
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, ← partialX_apply, ← partialY_apply]

@[simp] lemma partialX_const (c : E) (z : ℂ) : partialX (fun _ : ℂ ↦ c) z = 0 := by
  simp [partialX_apply]

@[simp] lemma partialY_const (c : E) (z : ℂ) : partialY (fun _ : ℂ ↦ c) z = 0 := by
  simp [partialY_apply]

@[simp, grind =] lemma partialX_zero (z : ℂ) : partialX (0 : ℂ → E) z = 0 := partialX_const 0 z

@[simp, grind =] lemma partialY_zero (z : ℂ) : partialY (0 : ℂ → E) z = 0 := partialY_const 0 z

@[simp, grind =] lemma partialX_id (z : ℂ) : partialX (fun w : ℂ ↦ w) z = 1 := by
  simp [partialX_apply]

@[simp, grind =] lemma partialY_id (z : ℂ) : partialY (fun w : ℂ ↦ w) z = I := by
  simp [partialY_apply]

@[simp, grind =] lemma partialX_re (z : ℂ) : partialX re z = 1 := by
  change fderiv ℝ reCLM z 1 = 1
  rw [reCLM.fderiv]; simp

@[simp, grind =] lemma partialY_re (z : ℂ) : partialY re z = 0 := by
  change fderiv ℝ reCLM z I = 0
  rw [reCLM.fderiv]; simp

@[simp, grind =] lemma partialX_im (z : ℂ) : partialX im z = 0 := by
  change fderiv ℝ imCLM z 1 = 0
  rw [imCLM.fderiv]; simp

@[simp, grind =] lemma partialY_im (z : ℂ) : partialY im z = 1 := by
  change fderiv ℝ imCLM z I = 1
  rw [imCLM.fderiv]; simp

/-- `partialX` commutes with real constant scalar multiplication unconditionally. -/
theorem partialX_const_smul (c : ℝ) (f : ℂ → E) (z : ℂ) :
    partialX (fun w ↦ c • f w) z = c • partialX f z := by
  change fderiv ℝ (c • f) z 1 = _
  rw [fderiv_const_smul_field c, Pi.smul_apply, smul_apply, partialX_apply]

/-- `partialY` commutes with real constant scalar multiplication unconditionally. -/
theorem partialY_const_smul (c : ℝ) (f : ℂ → E) (z : ℂ) :
    partialY (fun w ↦ c • f w) z = c • partialY f z := by
  change fderiv ℝ (c • f) z I = _
  rw [fderiv_const_smul_field c, Pi.smul_apply, smul_apply, partialY_apply]

/-- `partialX` commutes with negation unconditionally. -/
@[simp] theorem partialX_neg (f : ℂ → E) (z : ℂ) : partialX (fun w ↦ -f w) z = -partialX f z := by
  simpa only [neg_one_smul] using partialX_const_smul (-1 : ℝ) f z

/-- `partialY` commutes with negation unconditionally. -/
@[simp] theorem partialY_neg (f : ℂ → E) (z : ℂ) : partialY (fun w ↦ -f w) z = -partialY f z := by
  simpa only [neg_one_smul] using partialY_const_smul (-1 : ℝ) f z

/-- Additivity of `partialX` for `ℝ`-differentiable maps. -/
theorem partialX_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    partialX (fun w ↦ f w + g w) z = partialX f z + partialX g z := by
  rw [partialX_apply, fderiv_fun_add hf hg, add_apply, ← partialX_apply, ← partialX_apply]

/-- Additivity of `partialY` for `ℝ`-differentiable maps. -/
theorem partialY_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    partialY (fun w ↦ f w + g w) z = partialY f z + partialY g z := by
  rw [partialY_apply, fderiv_fun_add hf hg, add_apply, ← partialY_apply, ← partialY_apply]

/-- Subtraction rule for `partialX` on `ℝ`-differentiable maps. -/
theorem partialX_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    partialX (fun w ↦ f w - g w) z = partialX f z - partialX g z := by
  rw [partialX_apply, fderiv_fun_sub hf hg, sub_apply, ← partialX_apply, ← partialX_apply]

/-- Subtraction rule for `partialY` on `ℝ`-differentiable maps. -/
theorem partialY_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    partialY (fun w ↦ f w - g w) z = partialY f z - partialY g z := by
  rw [partialY_apply, fderiv_fun_sub hf hg, sub_apply, ← partialY_apply, ← partialY_apply]

/-- Scalar-product rule for `partialX`. -/
theorem partialX_smul {c : ℂ → ℝ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    partialX (fun w ↦ c w • f w) z = partialX c z • f z + c z • partialX f z := by
  rw [partialX_apply, fderiv_fun_smul hc hf, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ← partialX_apply, ← partialX_apply, add_comm]

/-- Scalar-product rule for `partialY`. -/
theorem partialY_smul {c : ℂ → ℝ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    partialY (fun w ↦ c w • f w) z = partialY c z • f z + c z • partialY f z := by
  rw [partialY_apply, fderiv_fun_smul hc hf, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ← partialY_apply, ← partialY_apply, add_comm]

/-- Leibniz product rule for `partialX` in a normed `ℝ`-algebra. -/
theorem partialX_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℂ → A} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialX (fun w ↦ f w * g w) z = partialX f z * g z + f z * partialX g z := by
  rw [partialX_apply, fderiv_fun_mul' hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← partialX_apply, ← partialX_apply, add_comm]

/-- Leibniz product rule for `partialY` in a normed `ℝ`-algebra. -/
theorem partialY_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℂ → A} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialY (fun w ↦ f w * g w) z = partialY f z * g z + f z * partialY g z := by
  rw [partialY_apply, fderiv_fun_mul' hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← partialY_apply, ← partialY_apply, add_comm]

/-- Constant left-multiplication rule for `partialX` in a normed `ℝ`-algebra. -/
theorem partialX_const_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c : A) {f : ℂ → A}
    {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialX (fun w ↦ c * f w) z = c * partialX f z := by
  rw [partialX_mul (differentiableAt_const c) hf, partialX_const, zero_mul, zero_add]

/-- Constant left-multiplication rule for `partialY` in a normed `ℝ`-algebra. -/
theorem partialY_const_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c : A) {f : ℂ → A}
    {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialY (fun w ↦ c * f w) z = c * partialY f z := by
  rw [partialY_mul (differentiableAt_const c) hf, partialY_const, zero_mul, zero_add]

/-- Left composition of `partialX` with a continuous `ℝ`-linear map. -/
theorem partialX_clm_comp (L : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialX (fun w ↦ L (f w)) z = L (partialX f z) := by
  change fderiv ℝ (L ∘ f) z 1 = _
  rw [(L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ← partialX_apply]

/-- Left composition of `partialY` with a continuous `ℝ`-linear map. -/
theorem partialY_clm_comp (L : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialY (fun w ↦ L (f w)) z = L (partialY f z) := by
  change fderiv ℝ (L ∘ f) z I = _
  rw [(L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ← partialY_apply]

/-- Chain rule for `partialX` of `g ∘ f` with `f : ℂ → ℝ` and `g : ℝ → E`. -/
theorem partialX_comp_real {g : ℝ → E} {f : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    partialX (fun w ↦ g (f w)) z = partialX f z • deriv g (f z) := by
  change fderiv ℝ (g ∘ f) z 1 = _
  rw [(hg.hasDerivAt.hasFDerivAt.comp z hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ← partialX_apply]

/-- Chain rule for `partialY` of `g ∘ f` with `f : ℂ → ℝ` and `g : ℝ → E`. -/
theorem partialY_comp_real {g : ℝ → E} {f : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    partialY (fun w ↦ g (f w)) z = partialY f z • deriv g (f z) := by
  change fderiv ℝ (g ∘ f) z I = _
  rw [(hg.hasDerivAt.hasFDerivAt.comp z hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ← partialY_apply]

/-- Scalar chain rule for `partialX` of `g ∘ f` with `f : ℂ → ℝ` and `g : ℝ → ℝ`. -/
theorem partialX_comp_real_scalar {g : ℝ → ℝ} {f : ℂ → ℝ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    partialX (fun w ↦ g (f w)) z = deriv g (f z) * partialX f z := by
  rw [partialX_comp_real hg hf, smul_eq_mul, mul_comm]

/-- Scalar chain rule for `partialY` of `g ∘ f` with `f : ℂ → ℝ` and `g : ℝ → ℝ`. -/
theorem partialY_comp_real_scalar {g : ℝ → ℝ} {f : ℂ → ℝ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    partialY (fun w ↦ g (f w)) z = deriv g (f z) * partialY f z := by
  rw [partialY_comp_real hg hf, smul_eq_mul, mul_comm]

/-- Planar chain rule for `partialX` of `g ∘ f` with `f : ℂ → ℂ` and `g : ℂ → E`. -/
theorem partialX_comp {g : ℂ → E} {f : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    partialX (g ∘ f) z =
      (partialX f z).re • partialX g (f z) + (partialX f z).im • partialY g (f z) := by
  rw [partialX_apply, fderiv_comp z hg hf, ContinuousLinearMap.comp_apply, ← partialX_apply,
    fderiv_apply_eq_partialX_add_partialY]

/-- Planar chain rule for `partialY` of `g ∘ f` with `f : ℂ → ℂ` and `g : ℂ → E`. -/
theorem partialY_comp {g : ℂ → E} {f : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    partialY (g ∘ f) z =
      (partialY f z).re • partialX g (f z) + (partialY f z).im • partialY g (f z) := by
  rw [partialY_apply, fderiv_comp z hg hf, ContinuousLinearMap.comp_apply, ← partialY_apply,
    fderiv_apply_eq_partialX_add_partialY]

/-- Horizontal-slice `deriv` formula for `partialX` at a real-differentiable point `z`:
`∂_x f(z) = (d/dx f(x + z.im * I))|_{x = z.re}`. -/
theorem partialX_eq_deriv {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialX f z = deriv (fun x : ℝ ↦ f ((x : ℂ) + (z.im : ℂ) * I)) z.re := by
  have hγ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) 1 z.re := by
    simpa using (ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)
  have hf' : HasFDerivAt f (fderiv ℝ f z) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    rw [re_add_im]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt z.re hγ).deriv.symm

/-- Vertical-slice `deriv` formula for `partialY` at a real-differentiable point `z`:
`∂_y f(z) = (d/dy f(z.re + y * I))|_{y = z.im}`. -/
theorem partialY_eq_deriv {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialY f z = deriv (fun y : ℝ ↦ f ((z.re : ℂ) + (y : ℂ) * I)) z.im := by
  have hγ : HasDerivAt (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) I z.im := by
    have hy : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * I) ((1 : ℂ) * I) z.im :=
      (ofRealCLM.hasDerivAt (x := z.im)).mul_const I
    simpa using hy.const_add (z.re : ℂ)
  have hf' : HasFDerivAt f (fderiv ℝ f z) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    rw [re_add_im]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt z.im hγ).deriv.symm

private lemma not_differentiableAt_comp_re {g : ℝ → E} {z : ℂ}
    (hg : ¬ DifferentiableAt ℝ g z.re) : ¬ DifferentiableAt ℝ (fun w : ℂ ↦ g w.re) z := by
  intro h
  have hγ : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) z.re :=
    differentiable_ofReal.differentiableAt.add_const _
  have h' : DifferentiableAt ℝ (fun w : ℂ ↦ g w.re) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    rwa [re_add_im]
  have hcomp := DifferentiableAt.comp (g := fun w : ℂ ↦ g w.re) z.re h' hγ
  have heq : ((fun w : ℂ ↦ g w.re) ∘ fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) = g := by
    ext x; simp
  rw [heq] at hcomp
  exact hg hcomp

private lemma not_differentiableAt_comp_im {g : ℝ → E} {z : ℂ}
    (hg : ¬ DifferentiableAt ℝ g z.im) : ¬ DifferentiableAt ℝ (fun w : ℂ ↦ g w.im) z := by
  intro h
  have hγ : DifferentiableAt ℝ (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) z.im :=
    (differentiable_ofReal.differentiableAt.mul_const I).const_add _
  have h' : DifferentiableAt ℝ (fun w : ℂ ↦ g w.im) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    rwa [re_add_im]
  have hcomp := DifferentiableAt.comp (g := fun w : ℂ ↦ g w.im) z.im h' hγ
  have heq : ((fun w : ℂ ↦ g w.im) ∘ fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) = g := by
    ext y; simp
  rw [heq] at hcomp
  exact hg hcomp

/-- For a function `w ↦ g w.re` of the real part alone, `partialX` equals `deriv g z.re`
unconditionally. -/
@[simp] theorem partialX_comp_re (g : ℝ → E) (z : ℂ) :
    partialX (fun w : ℂ ↦ g w.re) z = deriv g z.re := by
  by_cases hg : DifferentiableAt ℝ g z.re
  · rw [partialX_comp_real hg differentiable_re.differentiableAt, partialX_re, one_smul]
  · rw [partialX_apply, fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_re hg),
      zero_apply, deriv_zero_of_not_differentiableAt hg]

/-- For a function `w ↦ g w.re` of the real part alone, `partialY` vanishes unconditionally. -/
@[simp] theorem partialY_comp_re (g : ℝ → E) (z : ℂ) :
    partialY (fun w : ℂ ↦ g w.re) z = 0 := by
  by_cases hg : DifferentiableAt ℝ g z.re
  · rw [partialY_comp_real hg differentiable_re.differentiableAt, partialY_re, zero_smul]
  · rw [partialY_apply, fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_re hg),
      zero_apply]

/-- For a function `w ↦ g w.im` of the imaginary part alone, `partialX` vanishes
unconditionally. -/
@[simp] theorem partialX_comp_im (g : ℝ → E) (z : ℂ) :
    partialX (fun w : ℂ ↦ g w.im) z = 0 := by
  by_cases hg : DifferentiableAt ℝ g z.im
  · rw [partialX_comp_real hg differentiable_im.differentiableAt, partialX_im, zero_smul]
  · rw [partialX_apply, fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_im hg),
      zero_apply]

/-- For a function `w ↦ g w.im` of the imaginary part alone, `partialY` equals `deriv g z.im`
unconditionally. -/
@[simp] theorem partialY_comp_im (g : ℝ → E) (z : ℂ) :
    partialY (fun w : ℂ ↦ g w.im) z = deriv g z.im := by
  by_cases hg : DifferentiableAt ℝ g z.im
  · rw [partialY_comp_real hg differentiable_im.differentiableAt, partialY_im, one_smul]
  · rw [partialY_apply, fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_im hg),
      zero_apply, deriv_zero_of_not_differentiableAt hg]

/-- Regularity of `partialX f` at a `C^n` point (`m + 1 ≤ n`). -/
theorem contDiffAt_partialX {f : ℂ → E} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialX f) z :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- Regularity of `partialY f` at a `C^n` point (`m + 1 ≤ n`). -/
theorem contDiffAt_partialY {f : ℂ → E} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialY f) z :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- Regularity of `partialX f` on an open `C^n` domain (`m + 1 ≤ n`). -/
theorem contDiffOn_partialX_of_isOpen {f : ℂ → E} {Ω : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialX f) Ω := fun _ hz ↦
  (contDiffAt_partialX (hf.contDiffAt (hΩ.mem_nhds hz)) hmn).contDiffWithinAt

/-- Regularity of `partialY f` on an open `C^n` domain (`m + 1 ≤ n`). -/
theorem contDiffOn_partialY_of_isOpen {f : ℂ → E} {Ω : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialY f) Ω := fun _ hz ↦
  (contDiffAt_partialY (hf.contDiffAt (hΩ.mem_nhds hz)) hmn).contDiffWithinAt

private theorem fderiv_fderiv_eval {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ f w v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hd.hasFDerivAt
  rw [hcomp.fderiv]; rfl

/-- Symmetry of mixed real partial derivatives on `ℂ` for `C²` maps:
`∂_x (∂_y f)(z) = ∂_y (∂_x f)(z)`. -/
theorem partialX_partialY_comm {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    partialX (partialY f) z = partialY (partialX f) z := by
  rw [partialX_apply, partialY_def, fderiv_fderiv_eval hf 1 I,
    partialY_apply, partialX_def, fderiv_fderiv_eval hf I 1]
  exact hf.isSymmSndFDerivAt (by simp) 1 I

/-- Expression of the planar Laplacian `Δ f z` as `∂_x (∂_x f)(z) + ∂_y (∂_y f)(z)` at any `C²`
point `z`. -/
theorem laplacian_eq_partialX_add_partialY {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = partialX (partialX f) z + partialY (partialY f) z := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, partialX_apply, partialX_def,
    fderiv_fderiv_eval hf 1 1, partialY_apply, partialY_def, fderiv_fderiv_eval hf I I]
  simp

/-- Planar Laplacian of a `C²` function depending only on `z.re`. -/
theorem laplacian_comp_re {g : ℝ → E} {z : ℂ} (hg : ContDiffAt ℝ 2 g z.re) :
    Δ (fun w : ℂ ↦ g w.re) z = deriv (deriv g) z.re := by
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ g w.re) z := hg.comp z reCLM.contDiff.contDiffAt
  rw [laplacian_eq_partialX_add_partialY hcd, funext (partialX_comp_re g),
    funext (partialY_comp_re g), partialX_comp_re, partialY_const, add_zero]

/-- Planar Laplacian of a `C²` function depending only on `z.im`. -/
theorem laplacian_comp_im {g : ℝ → E} {z : ℂ} (hg : ContDiffAt ℝ 2 g z.im) :
    Δ (fun w : ℂ ↦ g w.im) z = deriv (deriv g) z.im := by
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ g w.im) z := hg.comp z imCLM.contDiff.contDiffAt
  rw [laplacian_eq_partialX_add_partialY hcd, funext (partialX_comp_im g),
    funext (partialY_comp_im g), partialX_const, partialY_comp_im, zero_add]

end PartialDerivatives

/-! ### 3. Wirtinger Derivatives, Complex Conjugation, Real Casts, and `∂_{\bar z} ∂_z = Δ / 4` -/

section WirtingerIdentities

/-- Expression of `planarWirtingerDeriv` in terms of `partialX` and `partialY`:
`∂_z u(z) = 2⁻¹ * (∂_x u(z) - I * ∂_y u(z))`. -/
theorem planarWirtingerDeriv_eq_partial (u : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv u z = (2 : ℂ)⁻¹ * (partialX u z - I * partialY u z) :=
  planarWirtingerDeriv_eq_fderiv u z

/-- Expression of `planarWirtingerDerivBar` in terms of `partialX` and `partialY`:
`∂_{\bar z} u(z) = 2⁻¹ * (∂_x u(z) + I * ∂_y u(z))`. -/
theorem planarWirtingerDerivBar_eq_partial (u : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar u z = (2 : ℂ)⁻¹ * (partialX u z + I * partialY u z) :=
  planarWirtingerDerivBar_eq_fderiv u z

/-- Reconstruction of `partialX` from `planarWirtingerDeriv` and `planarWirtingerDerivBar`. -/
theorem partialX_eq_planarWirtingerDeriv_add (u : ℂ → ℂ) (z : ℂ) :
    partialX u z = planarWirtingerDeriv u z + planarWirtingerDerivBar u z := by
  rw [planarWirtingerDeriv_eq_partial, planarWirtingerDerivBar_eq_partial]; ring

/-- Reconstruction of `partialY` from `planarWirtingerDeriv` and `planarWirtingerDerivBar`. -/
theorem partialY_eq_I_mul_planarWirtingerDeriv_sub (u : ℂ → ℂ) (z : ℂ) :
    partialY u z = I * (planarWirtingerDeriv u z - planarWirtingerDerivBar u z) := by
  rw [planarWirtingerDeriv_eq_partial, planarWirtingerDerivBar_eq_partial]
  ring_nf; simp only [I_sq]; ring

/-- Holomorphic Wirtinger derivative of `conj ∘ u` at a real-differentiable point:
`∂_z (\bar u)(z) = conj (∂_{\bar z} u(z))`. -/
theorem planarWirtingerDeriv_conj_comp {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    planarWirtingerDeriv (fun w ↦ conj (u w)) z = conj (planarWirtingerDerivBar u z) := by
  change planarWirtingerDeriv (conj ∘ u) z = _
  rw [planarWirtingerDeriv_comp differentiable_conj.differentiableAt hu,
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj, zero_mul, one_mul, zero_add]

/-- Antiholomorphic Wirtinger derivative of `conj ∘ u` at a real-differentiable point:
`∂_{\bar z} (\bar u)(z) = conj (∂_z u(z))`. -/
theorem planarWirtingerDerivBar_conj_comp {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    planarWirtingerDerivBar (fun w ↦ conj (u w)) z = conj (planarWirtingerDeriv u z) := by
  change planarWirtingerDerivBar (conj ∘ u) z = _
  rw [planarWirtingerDerivBar_comp differentiable_conj.differentiableAt hu,
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj, zero_mul, one_mul, zero_add]

/-- `partialX` of a real-valued map cast to `ℂ`. -/
theorem partialX_ofReal_comp {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    partialX (fun w ↦ (F w : ℂ)) z = ↑(partialX F z) :=
  partialX_clm_comp ofRealCLM hF

/-- `partialY` of a real-valued map cast to `ℂ`. -/
theorem partialY_ofReal_comp {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    partialY (fun w ↦ (F w : ℂ)) z = ↑(partialY F z) :=
  partialY_clm_comp ofRealCLM hF

/-- Holomorphic Wirtinger derivative of a real-valued function `F : ℂ → ℝ` cast to `ℂ`:
`∂_z F(z) = 2⁻¹ * (∂_x F(z) - I * ∂_y F(z))`. -/
theorem planarWirtingerDeriv_ofReal_comp {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDeriv (fun w ↦ (F w : ℂ)) z =
      (2 : ℂ)⁻¹ * (↑(partialX F z) - I * ↑(partialY F z)) := by
  rw [planarWirtingerDeriv_eq_partial, partialX_ofReal_comp hF, partialY_ofReal_comp hF]

/-- Antiholomorphic Wirtinger derivative of a real-valued function `F : ℂ → ℝ` cast to `ℂ`:
`∂_{\bar z} F(z) = 2⁻¹ * (∂_x F(z) + I * ∂_y F(z))`. -/
theorem planarWirtingerDerivBar_ofReal_comp {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    planarWirtingerDerivBar (fun w ↦ (F w : ℂ)) z =
      (2 : ℂ)⁻¹ * (↑(partialX F z) + I * ↑(partialY F z)) := by
  rw [planarWirtingerDerivBar_eq_partial, partialX_ofReal_comp hF, partialY_ofReal_comp hF]

/-- Conjugate symmetry `∂_{\bar z} F(z) = conj (∂_z F(z))` for any real-valued `F : ℂ → ℝ`. -/
theorem planarWirtingerDerivBar_ofReal_eq_conj (F : ℂ → ℝ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ (F w : ℂ)) z =
      conj (planarWirtingerDeriv (fun w ↦ (F w : ℂ)) z) := by
  rw [planarWirtingerDerivBar_apply, planarWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply]

/-- Factorization `∂_{\bar z} (∂_z u)(z) = 4⁻¹ * Δ u(z)` at any `C²` point `z` of `u : ℂ → ℂ`. -/
theorem planarWirtingerDerivBar_planarWirtingerDeriv {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDerivBar (planarWirtingerDeriv u) z = (4 : ℂ)⁻¹ * Δ u z := by
  have hux : DifferentiableAt ℝ (partialX u) z :=
    (contDiffAt_partialX hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have huy : DifferentiableAt ℝ (partialY u) z :=
    (contDiffAt_partialY hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : planarWirtingerDeriv u = fun w ↦ (2 : ℂ)⁻¹ * (partialX u w - I * partialY u w) :=
    funext (planarWirtingerDeriv_eq_partial u)
  have hsub : DifferentiableAt ℝ (fun w ↦ partialX u w - I * partialY u w) z :=
    hux.sub (huy.const_mul I)
  rw [planarWirtingerDerivBar_eq_partial, hfun,
    partialX_const_mul (2 : ℂ)⁻¹ hsub, partialY_const_mul (2 : ℂ)⁻¹ hsub,
    partialX_sub hux (huy.const_mul I), partialY_sub hux (huy.const_mul I),
    partialX_const_mul I huy, partialY_const_mul I huy,
    partialX_partialY_comm hu, laplacian_eq_partialX_add_partialY hu]
  ring_nf; simp only [I_sq]; ring

/-- Factorization `∂_z (∂_{\bar z} u)(z) = 4⁻¹ * Δ u(z)` at any `C²` point `z` of `u : ℂ → ℂ`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDeriv (planarWirtingerDerivBar u) z = (4 : ℂ)⁻¹ * Δ u z := by
  have hux : DifferentiableAt ℝ (partialX u) z :=
    (contDiffAt_partialX hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have huy : DifferentiableAt ℝ (partialY u) z :=
    (contDiffAt_partialY hu (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : planarWirtingerDerivBar u = fun w ↦ (2 : ℂ)⁻¹ * (partialX u w + I * partialY u w) :=
    funext (planarWirtingerDerivBar_eq_partial u)
  have hadd : DifferentiableAt ℝ (fun w ↦ partialX u w + I * partialY u w) z :=
    hux.add (huy.const_mul I)
  rw [planarWirtingerDeriv_eq_partial, hfun,
    partialX_const_mul (2 : ℂ)⁻¹ hadd, partialY_const_mul (2 : ℂ)⁻¹ hadd,
    partialX_add hux (huy.const_mul I), partialY_add hux (huy.const_mul I),
    partialX_const_mul I huy, partialY_const_mul I huy,
    partialX_partialY_comm hu, laplacian_eq_partialX_add_partialY hu]
  ring_nf; simp only [I_sq]; ring

/-- Laplacian of a `C²` real-valued function cast to `ℂ`. -/
theorem laplacian_ofReal_comp {F : ℂ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    Δ (fun w ↦ (F w : ℂ)) z = ↑(Δ F z) :=
  hF.laplacian_CLM_comp_left (l := ofRealCLM)

end WirtingerIdentities

/-! ### 4. Elliptic Sinh-Gordon, Elliptic Sine-Gordon, and Bäcklund Compatibility -/

section GordonAndBacklund

/-- `w : ℂ → ℝ` is a classical `C²` solution of the elliptic sinh-Gordon equation
`Δ w = k * sinh(2 w)` on an open planar domain `Ω ⊆ ℂ`. -/
def IsSinhGordonSolOn (k : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 w Ω ∧ ∀ z ∈ Ω, Δ w z = k * Real.sinh (2 * w z)

lemma isSinhGordonSolOn_def (k : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ) :
    IsSinhGordonSolOn k Ω w ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 w Ω ∧ ∀ z ∈ Ω, Δ w z = k * Real.sinh (2 * w z) := Iff.rfl

@[simp, grind =] lemma isSinhGordonSolOn_iff {k : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ} :
    IsSinhGordonSolOn k Ω w ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 w Ω ∧ ∀ z ∈ Ω, Δ w z = k * Real.sinh (2 * w z) := Iff.rfl

theorem IsSinhGordonSolOn.isOpen {k : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ}
    (hw : IsSinhGordonSolOn k Ω w) : IsOpen Ω := hw.1

theorem IsSinhGordonSolOn.contDiffOn {k : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ}
    (hw : IsSinhGordonSolOn k Ω w) : ContDiffOn ℝ 2 w Ω := hw.2.1

theorem IsSinhGordonSolOn.laplacian_eq {k : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ}
    (hw : IsSinhGordonSolOn k Ω w) {z : ℂ} (hz : z ∈ Ω) :
    Δ w z = k * Real.sinh (2 * w z) := hw.2.2 z hz

/-- Restriction of an `IsSinhGordonSolOn` solution to an open subset. -/
theorem IsSinhGordonSolOn.mono {k : ℝ} {Ω' Ω : Set ℂ} {w : ℂ → ℝ}
    (hw : IsSinhGordonSolOn k Ω w) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSinhGordonSolOn k Ω' w :=
  ⟨hΩ', hw.2.1.mono hsub, fun z hz ↦ hw.2.2 z (hsub hz)⟩

/-- Sign-reversal symmetry `w ↦ -w` of the elliptic sinh-Gordon equation. -/
theorem IsSinhGordonSolOn.neg {k : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ}
    (hw : IsSinhGordonSolOn k Ω w) : IsSinhGordonSolOn k Ω (-w) := by
  refine ⟨hw.1, hw.2.1.neg, fun z hz ↦ ?_⟩
  rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, hw.2.2 z hz, Pi.neg_apply, mul_neg,
    Real.sinh_neg, mul_neg]

/-- `θ : ℂ → ℝ` is a classical `C²` solution of the elliptic sine-Gordon equation
`Δ θ = -l * sin(2 θ)` on an open planar domain `Ω ⊆ ℂ` (for `l = 2`, `Δ θ = -2 * sin(2 θ)`). -/
def IsSineGordonSolOn (l : ℝ) (Ω : Set ℂ) (θ : ℂ → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 θ Ω ∧ ∀ z ∈ Ω, Δ θ z = -l * Real.sin (2 * θ z)

lemma isSineGordonSolOn_def (l : ℝ) (Ω : Set ℂ) (θ : ℂ → ℝ) :
    IsSineGordonSolOn l Ω θ ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 θ Ω ∧ ∀ z ∈ Ω, Δ θ z = -l * Real.sin (2 * θ z) := Iff.rfl

@[simp, grind =] lemma isSineGordonSolOn_iff {l : ℝ} {Ω : Set ℂ} {θ : ℂ → ℝ} :
    IsSineGordonSolOn l Ω θ ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 θ Ω ∧ ∀ z ∈ Ω, Δ θ z = -l * Real.sin (2 * θ z) := Iff.rfl

theorem IsSineGordonSolOn.isOpen {l : ℝ} {Ω : Set ℂ} {θ : ℂ → ℝ}
    (hθ : IsSineGordonSolOn l Ω θ) : IsOpen Ω := hθ.1

theorem IsSineGordonSolOn.contDiffOn {l : ℝ} {Ω : Set ℂ} {θ : ℂ → ℝ}
    (hθ : IsSineGordonSolOn l Ω θ) : ContDiffOn ℝ 2 θ Ω := hθ.2.1

theorem IsSineGordonSolOn.laplacian_eq {l : ℝ} {Ω : Set ℂ} {θ : ℂ → ℝ}
    (hθ : IsSineGordonSolOn l Ω θ) {z : ℂ} (hz : z ∈ Ω) :
    Δ θ z = -l * Real.sin (2 * θ z) := hθ.2.2 z hz

/-- Restriction of an `IsSineGordonSolOn` solution to an open subset. -/
theorem IsSineGordonSolOn.mono {l : ℝ} {Ω' Ω : Set ℂ} {θ : ℂ → ℝ}
    (hθ : IsSineGordonSolOn l Ω θ) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSineGordonSolOn l Ω' θ :=
  ⟨hΩ', hθ.2.1.mono hsub, fun z hz ↦ hθ.2.2 z (hsub hz)⟩

/-- First-order Bäcklund transformation system connecting `w, θ : ℂ → ℝ` on an open planar domain
`Ω ⊆ ℂ`:
`∂_x w - ∂_y θ = -2 sinh(w) sin(θ)` and `∂_y w + ∂_x θ = -2 cosh(w) cos(θ)`. -/
def IsSinhSineBacklundPairOn (Ω : Set ℂ) (w θ : ℂ → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 w Ω ∧ ContDiffOn ℝ 1 θ Ω ∧
    ∀ z ∈ Ω,
      partialX w z - partialY θ z = -2 * Real.sinh (w z) * Real.sin (θ z) ∧
        partialY w z + partialX θ z = -2 * Real.cosh (w z) * Real.cos (θ z)

lemma isSinhSineBacklundPairOn_def (Ω : Set ℂ) (w θ : ℂ → ℝ) :
    IsSinhSineBacklundPairOn Ω w θ ↔
      IsOpen Ω ∧ ContDiffOn ℝ 1 w Ω ∧ ContDiffOn ℝ 1 θ Ω ∧
        ∀ z ∈ Ω,
          partialX w z - partialY θ z = -2 * Real.sinh (w z) * Real.sin (θ z) ∧
            partialY w z + partialX θ z = -2 * Real.cosh (w z) * Real.cos (θ z) := Iff.rfl

@[simp, grind =] lemma isSinhSineBacklundPairOn_iff {Ω : Set ℂ} {w θ : ℂ → ℝ} :
    IsSinhSineBacklundPairOn Ω w θ ↔
      IsOpen Ω ∧ ContDiffOn ℝ 1 w Ω ∧ ContDiffOn ℝ 1 θ Ω ∧
        ∀ z ∈ Ω,
          partialX w z - partialY θ z = -2 * Real.sinh (w z) * Real.sin (θ z) ∧
            partialY w z + partialX θ z = -2 * Real.cosh (w z) * Real.cos (θ z) := Iff.rfl

/-- Restriction of a Bäcklund pair `(w, θ)` to an open subset. -/
theorem IsSinhSineBacklundPairOn.mono {Ω' Ω : Set ℂ} {w θ : ℂ → ℝ}
    (h : IsSinhSineBacklundPairOn Ω w θ) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsSinhSineBacklundPairOn Ω' w θ :=
  ⟨hΩ', h.2.1.mono hsub, h.2.2.1.mono hsub, fun z hz ↦ h.2.2.2 z (hsub hz)⟩

/-- **Bäcklund integrability for the sinh-Gordon component**: if `(w, θ)` solves the first-order
Bäcklund system on `Ω` and both `w` and `θ` are `C²` on `Ω`, then `w` solves the elliptic
sinh-Gordon equation `Δ w = 2 sinh(2 w)` on `Ω`. -/
theorem IsSinhSineBacklundPairOn.isSinhGordonSolOn {Ω : Set ℂ} {w θ : ℂ → ℝ}
    (h : IsSinhSineBacklundPairOn Ω w θ) (hw : ContDiffOn ℝ 2 w Ω) (hθ : ContDiffOn ℝ 2 θ Ω) :
    IsSinhGordonSolOn 2 Ω w := by
  refine ⟨h.1, hw, fun z hz ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 z := h.1.mem_nhds hz
  have hw2 : ContDiffAt ℝ 2 w z := hw.contDiffAt hmem
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ.contDiffAt hmem
  have hwd : DifferentiableAt ℝ w z := hw2.differentiableAt (by simp)
  have hθd : DifferentiableAt ℝ θ z := hθ2.differentiableAt (by simp)
  have hwx : DifferentiableAt ℝ (partialX w) z :=
    (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hwy : DifferentiableAt ℝ (partialY w) z :=
    (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hθx : DifferentiableAt ℝ (partialX θ) z :=
    (contDiffAt_partialX hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hθy : DifferentiableAt ℝ (partialY θ) z :=
    (contDiffAt_partialY hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev1 : (fun ζ ↦ partialX w ζ - partialY θ ζ) =ᶠ[𝓝 z]
      (fun ζ ↦ (-2 : ℝ) • (Real.sinh (w ζ) * Real.sin (θ ζ))) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦ by
      simpa only [smul_eq_mul, mul_assoc] using (h.2.2.2 ζ hζ).1
  have hev2 : (fun ζ ↦ partialY w ζ + partialX θ ζ) =ᶠ[𝓝 z]
      (fun ζ ↦ (-2 : ℝ) • (Real.cosh (w ζ) * Real.cos (θ ζ))) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦ by
      simpa only [smul_eq_mul, mul_assoc] using (h.2.2.2 ζ hζ).2
  have hsh : DifferentiableAt ℝ (fun ζ ↦ Real.sinh (w ζ)) z :=
    Real.differentiable_sinh.differentiableAt.comp z hwd
  have hch : DifferentiableAt ℝ (fun ζ ↦ Real.cosh (w ζ)) z :=
    Real.differentiable_cosh.differentiableAt.comp z hwd
  have hsn : DifferentiableAt ℝ (fun ζ ↦ Real.sin (θ ζ)) z :=
    Real.differentiable_sin.differentiableAt.comp z hθd
  have hcs : DifferentiableAt ℝ (fun ζ ↦ Real.cos (θ ζ)) z :=
    Real.differentiable_cos.differentiableAt.comp z hθd
  have hd1 := eventuallyEq_partialX hev1
  rw [partialX_sub hwx hθy, partialX_const_smul, smul_eq_mul, partialX_mul hsh hsn,
    partialX_comp_real_scalar Real.differentiable_sinh.differentiableAt hwd,
    partialX_comp_real_scalar Real.differentiable_sin.differentiableAt hθd,
    Real.deriv_sinh, Real.deriv_sin] at hd1
  have hd2 := eventuallyEq_partialY hev2
  rw [partialY_add hwy hθx, partialY_const_smul, smul_eq_mul, partialY_mul hch hcs,
    partialY_comp_real_scalar Real.differentiable_cosh.differentiableAt hwd,
    partialY_comp_real_scalar Real.differentiable_cos.differentiableAt hθd,
    Real.deriv_cosh, Real.deriv_cos] at hd2
  have hb1 := (h.2.2.2 z hz).1
  have hb2 := (h.2.2.2 z hz).2
  have hcomm := partialX_partialY_comm hθ2
  have hlap := laplacian_eq_partialX_add_partialY hw2
  have hsum : partialX (partialX w) z + partialY (partialY w) z =
      4 * Real.sinh (w z) * Real.cosh (w z) * (Real.sin (θ z) ^ 2 + Real.cos (θ z) ^ 2) := by
    linear_combination hd1 + hd2 + hcomm -
      2 * Real.cosh (w z) * Real.sin (θ z) * hb1 -
      2 * Real.sinh (w z) * Real.cos (θ z) * hb2
  rw [hlap, hsum, Real.sin_sq_add_cos_sq, mul_one, Real.sinh_two_mul]; ring

/-- **Bäcklund integrability for the sine-Gordon component**: if `(w, θ)` solves the first-order
Bäcklund system on `Ω` and both `w` and `θ` are `C²` on `Ω`, then `θ` solves the elliptic
sine-Gordon equation `Δ θ = -2 sin(2 θ)` on `Ω`. -/
theorem IsSinhSineBacklundPairOn.isSineGordonSolOn {Ω : Set ℂ} {w θ : ℂ → ℝ}
    (h : IsSinhSineBacklundPairOn Ω w θ) (hw : ContDiffOn ℝ 2 w Ω) (hθ : ContDiffOn ℝ 2 θ Ω) :
    IsSineGordonSolOn 2 Ω θ := by
  refine ⟨h.1, hθ, fun z hz ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 z := h.1.mem_nhds hz
  have hw2 : ContDiffAt ℝ 2 w z := hw.contDiffAt hmem
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ.contDiffAt hmem
  have hwd : DifferentiableAt ℝ w z := hw2.differentiableAt (by simp)
  have hθd : DifferentiableAt ℝ θ z := hθ2.differentiableAt (by simp)
  have hwx : DifferentiableAt ℝ (partialX w) z :=
    (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hwy : DifferentiableAt ℝ (partialY w) z :=
    (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hθx : DifferentiableAt ℝ (partialX θ) z :=
    (contDiffAt_partialX hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hθy : DifferentiableAt ℝ (partialY θ) z :=
    (contDiffAt_partialY hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev1 : (fun ζ ↦ partialX w ζ - partialY θ ζ) =ᶠ[𝓝 z]
      (fun ζ ↦ (-2 : ℝ) • (Real.sinh (w ζ) * Real.sin (θ ζ))) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦ by
      simpa only [smul_eq_mul, mul_assoc] using (h.2.2.2 ζ hζ).1
  have hev2 : (fun ζ ↦ partialY w ζ + partialX θ ζ) =ᶠ[𝓝 z]
      (fun ζ ↦ (-2 : ℝ) • (Real.cosh (w ζ) * Real.cos (θ ζ))) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦ by
      simpa only [smul_eq_mul, mul_assoc] using (h.2.2.2 ζ hζ).2
  have hsh : DifferentiableAt ℝ (fun ζ ↦ Real.sinh (w ζ)) z :=
    Real.differentiable_sinh.differentiableAt.comp z hwd
  have hch : DifferentiableAt ℝ (fun ζ ↦ Real.cosh (w ζ)) z :=
    Real.differentiable_cosh.differentiableAt.comp z hwd
  have hsn : DifferentiableAt ℝ (fun ζ ↦ Real.sin (θ ζ)) z :=
    Real.differentiable_sin.differentiableAt.comp z hθd
  have hcs : DifferentiableAt ℝ (fun ζ ↦ Real.cos (θ ζ)) z :=
    Real.differentiable_cos.differentiableAt.comp z hθd
  have hd1 := eventuallyEq_partialY hev1
  rw [partialY_sub hwx hθy, partialY_const_smul, smul_eq_mul, partialY_mul hsh hsn,
    partialY_comp_real_scalar Real.differentiable_sinh.differentiableAt hwd,
    partialY_comp_real_scalar Real.differentiable_sin.differentiableAt hθd,
    Real.deriv_sinh, Real.deriv_sin] at hd1
  have hd2 := eventuallyEq_partialX hev2
  rw [partialX_add hwy hθx, partialX_const_smul, smul_eq_mul, partialX_mul hch hcs,
    partialX_comp_real_scalar Real.differentiable_cosh.differentiableAt hwd,
    partialX_comp_real_scalar Real.differentiable_cos.differentiableAt hθd,
    Real.deriv_cosh, Real.deriv_cos] at hd2
  have hb1 := (h.2.2.2 z hz).1
  have hb2 := (h.2.2.2 z hz).2
  have hcomm := partialX_partialY_comm hw2
  have hlap := laplacian_eq_partialX_add_partialY hθ2
  have hdiff : partialX (partialX θ) z + partialY (partialY θ) z =
      -4 * Real.sin (θ z) * Real.cos (θ z) * (Real.cosh (w z) ^ 2 - Real.sinh (w z) ^ 2) := by
    linear_combination hd2 - hd1 - hcomm -
      2 * Real.sinh (w z) * Real.cos (θ z) * hb1 +
      2 * Real.cosh (w z) * Real.sin (θ z) * hb2
  rw [hlap, hdiff, Real.cosh_sq_sub_sinh_sq, mul_one, Real.sin_two_mul]; ring

/-- Joint Bäcklund compatibility theorem: every `C²` Bäcklund pair `(w, θ)` on `Ω` simultaneously
satisfies `IsSinhGordonSolOn 2 Ω w` and `IsSineGordonSolOn 2 Ω θ`. -/
theorem IsSinhSineBacklundPairOn.isSinhGordonSolOn_and_isSineGordonSolOn {Ω : Set ℂ}
    {w θ : ℂ → ℝ} (h : IsSinhSineBacklundPairOn Ω w θ) (hw : ContDiffOn ℝ 2 w Ω)
    (hθ : ContDiffOn ℝ 2 θ Ω) :
    IsSinhGordonSolOn 2 Ω w ∧ IsSineGordonSolOn 2 Ω θ :=
  ⟨h.isSinhGordonSolOn hw hθ, h.isSineGordonSolOn hw hθ⟩

/-- Constant benchmark witness: `w = 0` solves `IsSinhGordonSolOn k Ω 0` on any open `Ω ⊆ ℂ`. -/
theorem isSinhGordonSolOn_zero (k : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsSinhGordonSolOn k Ω 0 := by
  refine ⟨hΩ, contDiffOn_const, fun z _ ↦ ?_⟩
  change Δ (fun _ : ℂ ↦ (0 : ℝ)) z = k * Real.sinh (2 * 0); simp

/-- Negative benchmark witness: the nonzero constant `w = 1` does not solve
`IsSinhGordonSolOn k Set.univ` for any `k ≠ 0`. -/
theorem not_isSinhGordonSolOn_const_one {k : ℝ} (hk : k ≠ 0) :
    ¬ IsSinhGordonSolOn k Set.univ (fun _ ↦ (1 : ℝ)) := by
  intro h
  have h0 := h.laplacian_eq (mem_univ (0 : ℂ))
  rw [congrFun InnerProductSpace.laplacian_const 0, Pi.zero_apply] at h0
  exact mul_ne_zero hk (Real.sinh_ne_zero.mpr (by norm_num)) h0.symm

/-- Constant benchmark witness: `θ = 0` solves `IsSineGordonSolOn l Ω 0` on any open `Ω ⊆ ℂ`. -/
theorem isSineGordonSolOn_zero (l : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsSineGordonSolOn l Ω 0 := by
  refine ⟨hΩ, contDiffOn_const, fun z _ ↦ ?_⟩
  change Δ (fun _ : ℂ ↦ (0 : ℝ)) z = -l * Real.sin (2 * 0); simp

/-- Constant benchmark witness: `θ = π / 2` solves `IsSineGordonSolOn l Ω (fun _ ↦ π / 2)` on any
open `Ω ⊆ ℂ`. -/
theorem isSineGordonSolOn_pi_div_two (l : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsSineGordonSolOn l Ω (fun _ ↦ Real.pi / 2) := by
  refine ⟨hΩ, contDiffOn_const, fun z _ ↦ ?_⟩
  rw [congrFun InnerProductSpace.laplacian_const z, Pi.zero_apply,
    mul_div_cancel₀ _ two_ne_zero, Real.sin_pi, mul_zero]

/-- Negative benchmark witness: `θ = π / 4` does not solve `IsSineGordonSolOn l Set.univ` for any
`l ≠ 0`. -/
theorem not_isSineGordonSolOn_pi_div_four {l : ℝ} (hl : l ≠ 0) :
    ¬ IsSineGordonSolOn l Set.univ (fun _ ↦ Real.pi / 4) := by
  intro h
  have h0 := h.laplacian_eq (mem_univ (0 : ℂ))
  rw [congrFun InnerProductSpace.laplacian_const 0, Pi.zero_apply,
    show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one] at h0
  exact neg_ne_zero.mpr hl h0.symm

/-- Non-constant 1-soliton Bäcklund witness on the right half-plane `{z ∈ ℂ | 0 < z.re}`:
`w(z) = log ((1 + exp(-2 z.re)) / (1 - exp(-2 z.re)))` and `θ(z) = π / 2` form a smooth
non-constant `IsSinhSineBacklundPairOn` pair and hence solve `IsSinhGordonSolOn 2` and
`IsSineGordonSolOn 2`. -/
theorem isSinhSineBacklundPairOn_soliton_rightHalfPlane :
    let Ω : Set ℂ := openComplexRect (Ioi 0) univ
    let w : ℂ → ℝ := fun z ↦ Real.log ((1 + Real.exp (-2 * z.re)) / (1 - Real.exp (-2 * z.re)))
    let θ : ℂ → ℝ := fun _ ↦ Real.pi / 2
    IsSinhSineBacklundPairOn Ω w θ ∧ IsSinhGordonSolOn 2 Ω w ∧ IsSineGordonSolOn 2 Ω θ ∧
      (∀ z ∈ Ω, 0 < w z) := by
  intro Ω w θ
  have hΩ : IsOpen Ω := isOpen_openComplexRect isOpen_Ioi isOpen_univ
  let g : ℝ → ℝ := fun x ↦ Real.log ((1 + Real.exp (-2 * x)) / (1 - Real.exp (-2 * x)))
  have hg_cd : ∀ {x : ℝ}, 0 < x → ContDiffAt ℝ ∞ g x := by
    intro x hx
    have hexp_lt : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    have hnum_pos : 0 < 1 + Real.exp (-2 * x) := by linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * x) := by linarith
    have he_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.exp (-2 * t)) x :=
      Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)
    exact (Real.contDiffAt_log.mpr (div_pos hnum_pos hden_pos).ne').comp x
      ((contDiffAt_const.add he_cd).div (contDiffAt_const.sub he_cd) hden_pos.ne')
  have hw_inf : ContDiffOn ℝ ∞ w Ω := fun z hz ↦
    ((hg_cd hz.1).comp z reCLM.contDiff.contDiffAt).contDiffWithinAt
  have hB : IsSinhSineBacklundPairOn Ω w θ := by
    refine ⟨hΩ, hw_inf.of_le (by simp), contDiffOn_const, fun z hz ↦ ?_⟩
    have hx : 0 < z.re := hz.1
    let t : ℝ := Real.exp (-2 * z.re)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnum_pos : 0 < 1 + t := by linarith
    have hden_pos : 0 < 1 - t := by linarith
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hq_pos : 0 < (1 + t) / (1 - t) := div_pos hnum_pos hden_pos
    have hd_lin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) z.re := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id z.re).const_mul (-2 : ℝ)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (t * (-2)) z.re :=
      (Real.hasDerivAt_exp (-2 * z.re)).comp z.re hd_lin
    have hd_div : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-2 * s)) / (1 - Real.exp (-2 * s)))
        ((t * (-2) * (1 - t) - (1 + t) * -(t * (-2))) / (1 - t) ^ 2) z.re :=
      (hd_exp.const_add 1).div (hd_exp.const_sub 1) hden_pos.ne'
    have hd_g : deriv g z.re = -4 * t / (1 - t ^ 2) := by
      rw [(hd_div.log hq_pos.ne').deriv]
      change ((t * (-2) * (1 - t) - (1 + t) * -(t * (-2))) / (1 - t) ^ 2) /
          ((1 + t) / (1 - t)) = -4 * t / (1 - t ^ 2)
      field_simp [hnum_pos.ne', hden_pos.ne', h1t2]; ring
    have hsinh_w : Real.sinh (w z) = 2 * t / (1 - t ^ 2) := by
      change Real.sinh (Real.log ((1 + t) / (1 - t))) = _
      rw [Real.sinh_eq, Real.exp_log hq_pos, Real.exp_neg, Real.exp_log hq_pos]
      field_simp [hnum_pos.ne', hden_pos.ne', h1t2]; ring
    have hwx : partialX w z = -4 * t / (1 - t ^ 2) := by
      change partialX (fun ζ : ℂ ↦ g ζ.re) z = _
      rw [partialX_comp_re, hd_g]
    have hwy : partialY w z = 0 := partialY_comp_re g z
    refine ⟨?_, ?_⟩
    · rw [hwx, partialY_const, sub_zero, hsinh_w]
      dsimp only [θ]; rw [Real.sin_pi_div_two, mul_one]; ring
    · rw [hwy, partialX_const, add_zero]
      dsimp only [θ]; rw [Real.cos_pi_div_two, mul_zero]
  refine ⟨hB, hB.isSinhGordonSolOn (hw_inf.of_le (by simp)) contDiffOn_const,
    hB.isSineGordonSolOn (hw_inf.of_le (by simp)) contDiffOn_const, fun z hz ↦ ?_⟩
  have hx : 0 < z.re := hz.1
  have ht_pos : 0 < Real.exp (-2 * z.re) := Real.exp_pos _
  have ht_lt : Real.exp (-2 * z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

end GordonAndBacklund

end Papers.arxiv_2212_09546
