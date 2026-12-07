module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse van Oostrum, Johannes Müller, Nihat
   Ay, "Invariance Properties of the Natural Gradient in Overparametrised Systems",
   arXiv:2206.15273 (v1), https://arxiv.org/abs/2206.15273, DOI:
   https://doi.org/10.1007/s41884-022-00067-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSVD
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Core Definitions for Overparametrised Natural Gradients

Shared definitions for van Oostrum, Müller, and Ay (`arXiv:2206.15273v1`), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Manifold.IsEmbeddedSubmanifold`,
`Manifold.submanifoldTangentSubspace`, `TauCeti.Manifold.mgradient`, `Matrix.IsInnerInverse`,
`Matrix.pinv`, and `Matrix.toEuclideanLin`).
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

section NonSingularAndNaturalGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- Non-singular locus `Smooth(M)` of `M ⊆ Z` (Section 2). -/
@[expose] def nonSingularPoints (M : Set Z) : Set Z :=
  {p ∈ M | ∃ (U : Set Z) (k : ℕ), IsOpen U ∧ p ∈ U ∧
    Manifold.IsEmbeddedSubmanifold I ∞ k (U ∩ M)}

/-- A point `p ∈ M` is singular if `p ∉ nonSingularPoints I M` (Section 2). -/
@[expose] def IsSingularPoint (M : Set Z) (p : Z) : Prop :=
  p ∈ M ∧ p ∉ nonSingularPoints I M

@[simp] theorem mem_nonSingularPoints_iff {M : Set Z} {p : Z} :
    p ∈ nonSingularPoints I M ↔
      p ∈ M ∧ ∃ (U : Set Z) (k : ℕ), IsOpen U ∧ p ∈ U ∧
        Manifold.IsEmbeddedSubmanifold I ∞ k (U ∩ M) :=
  Iff.rfl

@[simp] theorem isSingularPoint_iff {M : Set Z} {p : Z} :
    IsSingularPoint I M p ↔ p ∈ M ∧ p ∉ nonSingularPoints I M :=
  Iff.rfl

/-- **Definition 1 (Natural gradient)**: For `p ∈ Smooth(M)`, the Riemannian gradient of `L|_M`
on `M`, represented in `T_p Z` as the Riesz dual of `dL_p` restricted to `T_p M`. -/
@[expose] noncomputable def naturalGrad [FiniteDimensional ℝ E]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    (M : Set Z) (L : Z → ℝ) (p : Z) : TangentSpace I p :=
  (((InnerProductSpace.toDual ℝ (Manifold.submanifoldTangentSubspace I M p)).symm
    ((mvfderiv I L p).comp (Manifold.submanifoldTangentSubspace I M p).subtypeL) :
    Manifold.submanifoldTangentSubspace I M p) : TangentSpace I p)

/-- Pushforward coordinate vector `∂_i(ξ) = dφ_ξ(∂/∂ξ^i|_ξ) ∈ T_{φ(ξ)} Z`. -/
@[expose] noncomputable def pushforwardCoordVec {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (ξ : Fin d → ℝ) (i : Fin d) : TangentSpace I (φ ξ) :=
  mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ ((NormedSpace.fromTangentSpace ξ).symm (Pi.single i 1))

theorem pushforwardCoordVec_def {d : ℕ} (φ : (Fin d → ℝ) → Z) (ξ : Fin d → ℝ) (i : Fin d) :
    pushforwardCoordVec I φ ξ i =
      mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ ((NormedSpace.fromTangentSpace ξ).symm (Pi.single i 1)) :=
  rfl

/-- Coordinate gradient vector `∇_ξ L ∈ Fin d → ℝ`, with entries `∂_i(ξ) L = dL_{φ(ξ)}(∂_i(ξ))`. -/
@[expose] noncomputable def coordGrad {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ) (ξ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ mvfderiv I L (φ ξ) (pushforwardCoordVec I φ ξ i)

@[simp] theorem coordGrad_apply {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ) (ξ : Fin d → ℝ)
    (i : Fin d) : coordGrad I φ L ξ i = mvfderiv I L (φ ξ) (pushforwardCoordVec I φ ξ i) :=
  rfl

/-- Pointwise properness of `φ` at `ξ ∈ Ξ`: `φ(ξ) ∈ Smooth(φ '' Ξ)` and
`span {∂_i(ξ)}_i = T_{φ(ξ)} M`. -/
@[expose] def IsProperAt {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (Ξ : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) : Prop :=
  ξ ∈ Ξ ∧ φ ξ ∈ nonSingularPoints I (φ '' Ξ) ∧
    Submodule.span ℝ (Set.range (pushforwardCoordVec I φ ξ)) =
      Manifold.submanifoldTangentSubspace I (φ '' Ξ) (φ ξ)

/-- Gram matrix `G(ξ)` with entries `G_{ij}(ξ) = ⟪∂_i(ξ), ∂_j(ξ)⟫_ℝ`. -/
@[expose] noncomputable def gramMatrix [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {d : ℕ} (φ : (Fin d → ℝ) → Z) (ξ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ⟪pushforwardCoordVec I φ ξ i, pushforwardCoordVec I φ ξ j⟫_ℝ

@[simp] theorem gramMatrix_apply [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {d : ℕ} (φ : (Fin d → ℝ) → Z) (ξ : Fin d → ℝ) (i j : Fin d) :
    gramMatrix I φ ξ i j = ⟪pushforwardCoordVec I φ ξ i, pushforwardCoordVec I φ ξ j⟫_ℝ :=
  rfl

/-- **Definition 3 (Natural parameter gradient)**: `∇̃_ξ L = G_pinv ∇_ξ L ∈ T_ξ Ξ`. -/
@[expose] noncomputable def naturalParamGrad {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ)
    (G_pinv : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    TangentSpace 𝓘(ℝ, Fin d → ℝ) ξ :=
  (NormedSpace.fromTangentSpace ξ).symm (G_pinv *ᵥ coordGrad I φ L ξ)

theorem naturalParamGrad_def {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ)
    (G_pinv : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    naturalParamGrad I φ L G_pinv ξ =
      (NormedSpace.fromTangentSpace ξ).symm (G_pinv *ᵥ coordGrad I φ L ξ) :=
  rfl

/-- **Definition 3 (Natural parameter gradient on `M`)**:
`dφ_ξ(∇̃_ξ L) = ∑ i, (G_pinv ∇_ξ L)_i ∂_i(ξ) ∈ T_{φ(ξ)} Z`. -/
@[expose] noncomputable def naturalParamGradOnModel {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ)
    (G_pinv : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    TangentSpace I (φ ξ) :=
  ∑ i : Fin d, (G_pinv *ᵥ coordGrad I φ L ξ) i • pushforwardCoordVec I φ ξ i

theorem naturalParamGradOnModel_def {d : ℕ} (φ : (Fin d → ℝ) → Z) (L : Z → ℝ)
    (G_pinv : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    naturalParamGradOnModel I φ L G_pinv ξ =
      ∑ i : Fin d, (G_pinv *ᵥ coordGrad I φ L ξ) i • pushforwardCoordVec I φ ξ i :=
  rfl
end NonSingularAndNaturalGrad

section InvarianceDefs
/-- Smooth diffeomorphism `f : Θ → Ξ` between subsets of `Fin d → ℝ`. -/
@[expose] def IsSmoothDiffeomorphismOn {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (Θ Ξ : Set (Fin d → ℝ)) : Prop :=
  ∃ finv : (Fin d → ℝ) → (Fin d → ℝ),
    MapsTo f Θ Ξ ∧ MapsTo finv Ξ Θ ∧
    LeftInvOn finv f Θ ∧ RightInvOn finv f Ξ ∧
    ContDiffOn ℝ ∞ f Θ ∧ ContDiffOn ℝ ∞ finv Ξ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- Smooth `d`-dimensional parametrisation of a model `M ⊆ Z` (Section 2 & Section 3.1). -/
structure Parametrisation (M : Set Z) (d : ℕ) where
  /-- Open parameter domain `Ξ ⊆ Fin d → ℝ`. -/
  domain : Set (Fin d → ℝ)
  /-- Smooth parametrisation map `φ : (Fin d → ℝ) → Z`. -/
  map : (Fin d → ℝ) → Z
  /-- Openness of the parameter domain. -/
  isOpen_domain : IsOpen domain
  /-- Smoothness of `map` on `domain`. -/
  contMDiffOn_map : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ map domain
  /-- Surjectivity onto the model `M`. -/
  image_eq : map '' domain = M

/-- Representation `O` of tangent vectors on `M` (Section 3.1). -/
@[expose] def VectorRepresentation (M : Set Z) (d : ℕ) : Type _ :=
  (P : Parametrisation I M d) → (ξ : Fin d → ℝ) → ξ ∈ P.domain →
    TangentSpace 𝓘(ℝ, Fin d → ℝ) ξ

/-- Natural parameter gradient representation with a specified generalised-inverse selector. -/
@[expose] noncomputable def naturalParamGradRepWith
    (M : Set Z) (L : Z → ℝ) (d : ℕ)
    (G_pinv : Parametrisation I M d → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    VectorRepresentation I M d :=
  fun P ξ _ ↦ naturalParamGrad I P.map L (G_pinv P ξ) ξ

@[simp] theorem naturalParamGradRepWith_apply
    (M : Set Z) (L : Z → ℝ) (d : ℕ)
    (G_pinv : Parametrisation I M d → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (P : Parametrisation I M d) (ξ : Fin d → ℝ) (hξ : ξ ∈ P.domain) :
    naturalParamGradRepWith I M L d G_pinv P ξ hξ =
      naturalParamGrad I P.map L (G_pinv P ξ) ξ :=
  rfl

/-- Canonical Moore–Penrose natural parameter gradient representation `O(P, ξ) = G(ξ)⁺ ∇_ξ L`. -/
@[expose] noncomputable def naturalParamGradRep [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    (M : Set Z) (L : Z → ℝ) (d : ℕ) : VectorRepresentation I M d :=
  fun P ξ _ ↦ naturalParamGrad I P.map L (gramMatrix I P.map ξ).pinv ξ

@[simp] theorem naturalParamGradRep_apply [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    (M : Set Z) (L : Z → ℝ) (d : ℕ) (P : Parametrisation I M d)
    (ξ : Fin d → ℝ) (hξ : ξ ∈ P.domain) :
    naturalParamGradRep I M L d P ξ hξ =
      naturalParamGrad I P.map L (gramMatrix I P.map ξ).pinv ξ :=
  rfl

/-- **Definition 4 (Parametrisation independence)**:
`Q.map θ = P.map ξ → dQ_θ O(Q, θ) = dP_ξ O(P, ξ)`. -/
@[expose] def IsParametrisationIndependent {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) : Prop :=
  ∀ (P Q : Parametrisation I M d) (ξ : Fin d → ℝ) (hξ : ξ ∈ P.domain)
    (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain),
    Q.map θ = P.map ξ →
      mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
        mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ (O P ξ hξ)

/-- Cross-dimension **Definition 4 (Parametrisation independence)** across arbitrary `d₁, d₂`. -/
@[expose] def IsParametrisationIndependentAnyDim {M : Set Z}
    (O : ∀ d : ℕ, VectorRepresentation I M d) : Prop :=
  ∀ (d₁ d₂ : ℕ) (P : Parametrisation I M d₁) (Q : Parametrisation I M d₂)
    (ξ : Fin d₁ → ℝ) (hξ : ξ ∈ P.domain) (θ : Fin d₂ → ℝ) (hθ : θ ∈ Q.domain),
    Q.map θ = P.map ξ →
      mfderiv 𝓘(ℝ, Fin d₂ → ℝ) I Q.map θ (O d₂ Q θ hθ) =
        mfderiv 𝓘(ℝ, Fin d₁ → ℝ) I P.map ξ (O d₁ P ξ hξ)

/-- **Definition 5 (Reparametrisation invariance)**:
For a smooth diffeomorphism `f : Q.domain → P.domain` with `Q.map = P.map ∘ f`,
`dQ_θ O(Q, θ) = dP_{f θ} O(P, f θ)`. -/
@[expose] def IsReparametrisationInvariant {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) : Prop :=
  ∀ (P Q : Parametrisation I M d) (f : (Fin d → ℝ) → (Fin d → ℝ)),
    IsSmoothDiffeomorphismOn f Q.domain P.domain →
    EqOn Q.map (P.map ∘ f) Q.domain →
    ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
      mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
        mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) (O P (f θ) hξ)

/-- **Definition 6 (Reparametrisation invariance on the parameter space, Section 3.2)**:
For a smooth diffeomorphism `f : Q.domain → P.domain` with `Q.map = P.map ∘ f`,
`df_θ O(Q, θ) = O(P, f θ)`. -/
@[expose] def IsReparametrisationInvariantOnParamSpace {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) : Prop :=
  ∀ (P Q : Parametrisation I M d) (f : (Fin d → ℝ) → (Fin d → ℝ)),
    IsSmoothDiffeomorphismOn f Q.domain P.domain →
    EqOn Q.map (P.map ∘ f) Q.domain →
    ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
      mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (O Q θ hθ) = O P (f θ) hξ

/-- Jacobian matrix `F(θ)` of `f : (Fin d → ℝ) → (Fin d → ℝ)` with `F_{ij}(θ) = ∂f^j / ∂θ^i(θ)`. -/
@[expose] noncomputable def jacobianMatrix {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f θ (Pi.single i 1) j

@[simp] theorem jacobianMatrix_apply {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (θ : Fin d → ℝ)
    (i j : Fin d) : jacobianMatrix f θ i j = fderiv ℝ f θ (Pi.single i 1) j := rfl
end InvarianceDefs
end Papers.arxiv_2206_15273
