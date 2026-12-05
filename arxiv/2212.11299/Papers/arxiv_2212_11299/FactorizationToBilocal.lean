module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Papers.arxiv_2212_11299.Defs
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import PaperLib.Analysis.IntegralEquation.PartialIntegral.TensorSum
import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.Commutation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness

/-!
# Factorization-to-Bilocal Theorem (Theorem 10 and Lemmas 11–12)

This module formalizes Lemmas 11–12 and Theorem 10 (`thm:fact to biloc`) under standard Lean axioms,
constructing the GNS tensor-embedding isometry `V : H_{AB_A} ⊗ H_{B_C C} →ₗᵢ[ℂ] H_D`, proving the
intertwining relations and spatial von Neumann commutant-tensor inclusion
`V^* π_D(calB) V ⊆ B_A ⊗̄ B_C`, and building the completely positive unital map
`Λ : calB →CP (B_A ⊗̄ B_C)` reproducing `ρ(a b c)`. Model equivalences (Steps 1–3 and Corollaries
6–8) follow in `Papers.arxiv-2212.11299.ModelEquivalences`.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. III.E (lines 569–720):
  - Lemma 11 (`lem:tensor embedding`): `factorizationGNSIsometry`,
    `factorizationGNSIsometry_tmul_gnsVector`, `factorizationGNSIsometry_intertwines`.
  - Lemma 12: `conj_gns_mem_commutant_tensor`.
  - Theorem 10 (`thm:fact to biloc`): `factorizationToBilocal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra InnerProductSpace
open scoped ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Positive-Linear-Map Core for Lemmas 11–12 and Theorem 10 -/

section FactorizationCore

variable {D CA CB CC : Type*}
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
  [CStarAlgebra CB] [PartialOrder CB] [StarOrderedRing CB]
  [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]

private def tensorGNSMapOf {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {A₁ A₂ : Type*} [AddCommMonoid A₁]
    [Module ℂ A₁] [AddCommMonoid A₂] [Module ℂ A₂] (f₁ : A₁ →ₗ[ℂ] H₁) (f₂ : A₂ →ₗ[ℂ] H₂) :
    TensorProduct ℂ A₁ A₂ →ₗ[ℂ] HilbertTensor ℂ H₁ H₂ :=
  TensorProduct.lift
    { toFun a := (HilbertTensor.tmulRight ℂ (f₁ a)).toLinearMap.comp f₂
      map_add' a₁ a₂ := LinearMap.ext fun c ↦ by
        simp [HilbertTensor.tmulRight_apply, HilbertTensor.add_tmul]
      map_smul' r a := LinearMap.ext fun c ↦ by
        simp [HilbertTensor.tmulRight_apply] }

private lemma tensorGNSMapOf_tmul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {A₁ A₂ : Type*} [AddCommMonoid A₁]
    [Module ℂ A₁] [AddCommMonoid A₂] [Module ℂ A₂] (f₁ : A₁ →ₗ[ℂ] H₁) (f₂ : A₂ →ₗ[ℂ] H₂)
    (a : A₁) (c : A₂) :
    tensorGNSMapOf f₁ f₂ (a ⊗ₜ[ℂ] c) = HilbertTensor.tmul ℂ (f₁ a) (f₂ c) := by
  simp [tensorGNSMapOf, HilbertTensor.tmulRight_apply]

private def ambientGNSMapOf (ωD : D →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D) :
    TensorProduct ℂ CA CC →ₗ[ℂ] ωD.GNS :=
  TensorProduct.lift
    { toFun := fun a ↦ ωD.toGNS.toLinearMap.comp ((LinearMap.mul ℂ D (ιA a)).comp ιC.toLinearMap)
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun c ↦ by
        change ωD.toGNS (ιA (a₁ + a₂) * ιC c) = ωD.toGNS (ιA a₁ * ιC c) + ωD.toGNS (ιA a₂ * ιC c)
        rw [map_add, add_mul, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun c ↦ by
        change ωD.toGNS (ιA (r • a) * ιC c) = r • ωD.toGNS (ιA a * ιC c)
        rw [map_smul, smul_mul_assoc, map_smul] }

private lemma denseRange_tensorGNSMapOf {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A₁ A₂ : Type*} [AddCommMonoid A₁] [Module ℂ A₁] [AddCommMonoid A₂]
    [Module ℂ A₂] {f₁ : A₁ →ₗ[ℂ] H₁} {f₂ : A₂ →ₗ[ℂ] H₂}
    (hf₁ : DenseRange f₁) (hf₂ : DenseRange f₂) :
    DenseRange (tensorGNSMapOf f₁ f₂) := by
  let S0 := LinearMap.range (tensorGNSMapOf f₁ f₂)
  let S := S0.topologicalClosure
  have hS_closed : IsClosed (S : Set (HilbertTensor ℂ H₁ H₂)) :=
    Submodule.isClosed_topologicalClosure S0
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  change z ∈ S
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← HilbertTensor.topologicalClosure_span_tmul (𝕜 := ℂ)]
    refine Submodule.topologicalClosure_minimal _ ?_ hS_closed
    rw [Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hstep1 (a : A₁) (w : H₂) : HilbertTensor.tmul ℂ (f₁ a) w ∈ S := by
      let f : H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ := HilbertTensor.tmulRight ℂ (f₁ a)
      have hcl : IsClosed {b : H₂ | HilbertTensor.tmul ℂ (f₁ a) b ∈ S} := by
        convert hS_closed.preimage f.continuous using 1
        ext b; simp [f, HilbertTensor.tmulRight_apply]
      have hmem : ∀ c : A₂, HilbertTensor.tmul ℂ (f₁ a) (f₂ c) ∈ S := fun c ↦
        Submodule.le_topologicalClosure _ ⟨a ⊗ₜ[ℂ] c, tensorGNSMapOf_tmul f₁ f₂ a c⟩
      exact hf₂.induction_on w hcl hmem
    let g : H₁ →L[ℂ] HilbertTensor ℂ H₁ H₂ := HilbertTensor.tmulLeft ℂ v
    have hcl : IsClosed {b : H₁ | HilbertTensor.tmul ℂ b v ∈ S} := by
      convert hS_closed.preimage g.continuous using 1
      ext b; simp [g, HilbertTensor.tmulLeft_apply]
    have hmem : ∀ a : A₁, HilbertTensor.tmul ℂ (f₁ a) v ∈ S := fun a ↦ hstep1 a v
    exact hf₁.induction_on u hcl hmem
  rw [hS_top]; trivial

private lemma toGNS_inner_eq {S : Type*} [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (ω : S →ₚ[ℂ] ℂ) (u v : S) : ⟪ω.toGNS u, ω.toGNS v⟫_ℂ = ω (star u * v) := by
  rw [ω.toGNS_apply, ω.toGNS_apply]; simp [PositiveLinearMap.preGNS_inner_def]

private lemma inner_tensor_induction {A₁ A₂ : Type*} [AddCommMonoid A₁] [Module ℂ A₁]
    [AddCommMonoid A₂] [Module ℂ A₂] {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (f : TensorProduct ℂ A₁ A₂ →ₗ[ℂ] H₁) (g : TensorProduct ℂ A₁ A₂ →ₗ[ℂ] H₂)
    (hbase : ∀ (a₁ a₂ : A₁) (c₁ c₂ : A₂),
      ⟪f (a₁ ⊗ₜ[ℂ] c₁), f (a₂ ⊗ₜ[ℂ] c₂)⟫_ℂ = ⟪g (a₁ ⊗ₜ[ℂ] c₁), g (a₂ ⊗ₜ[ℂ] c₂)⟫_ℂ)
    (x y : TensorProduct ℂ A₁ A₂) : ⟪f x, f y⟫_ℂ = ⟪g x, g y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, inner_add_left, inner_add_left, ih₁, ih₂]
  | tmul a₁ c₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    | tmul a₂ c₂ => exact hbase a₁ a₂ c₁ c₂

private lemma norm_eq_of_inner_self_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {u : E} {v : F} (h : ⟪u, u⟫_ℂ = ⟪v, v⟫_ℂ) : ‖u‖ = ‖v‖ := by
  have h1 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := (@inner_self_eq_norm_sq ℂ E _ _ _ u).symm
  have h2 : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := (@inner_self_eq_norm_sq ℂ F _ _ _ v).symm
  have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := h1.trans ((congrArg Complex.re h).trans h2.symm)
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma norm_ambientGNSMapOf_eq (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ) (ωC : CC →ₚ[ℂ] ℂ)
    (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c)
    (x : TensorProduct ℂ CA CC) :
    ‖ambientGNSMapOf ωD ιA ιC x‖ =
      ‖tensorGNSMapOf ωA.toGNS.toLinearMap ωC.toGNS.toLinearMap x‖ := by
  refine norm_eq_of_inner_self_eq
    (inner_tensor_induction _ _ (fun a₁ a₂ c₁ c₂ ↦ ?_) x x)
  have hL :
      ⟪ambientGNSMapOf ωD ιA ιC (a₁ ⊗ₜ[ℂ] c₁), ambientGNSMapOf ωD ιA ιC (a₂ ⊗ₜ[ℂ] c₂)⟫_ℂ =
        ⟪ωD.toGNS (ιA a₁ * ιC c₁), ωD.toGNS (ιA a₂ * ιC c₂)⟫_ℂ := rfl
  have hR :
      ⟪tensorGNSMapOf ωA.toGNS.toLinearMap ωC.toGNS.toLinearMap (a₁ ⊗ₜ[ℂ] c₁),
        tensorGNSMapOf ωA.toGNS.toLinearMap ωC.toGNS.toLinearMap (a₂ ⊗ₜ[ℂ] c₂)⟫_ℂ =
        ⟪ωA.toGNS a₁, ωA.toGNS a₂⟫_ℂ * ⟪ωC.toGNS c₁, ωC.toGNS c₂⟫_ℂ := by
    rw [tensorGNSMapOf_tmul, tensorGNSMapOf_tmul, HilbertTensor.inner_tmul]; rfl
  have hcomm : Commute (star (ιC c₁)) (star (ιA a₁) * ιA a₂) := by
    rw [← map_star ιC, ← map_star ιA, ← map_mul ιA]
    exact (hAC (star a₁ * a₂) (star c₁)).symm
  have heq : star (ιA a₁ * ιC c₁) * (ιA a₂ * ιC c₂) =
      ιA (star a₁ * a₂) * ιC (star c₁ * c₂) := by
    rw [map_mul, map_star, map_mul, map_star]
    calc star (ιA a₁ * ιC c₁) * (ιA a₂ * ιC c₂)
      _ = (star (ιC c₁) * (star (ιA a₁) * ιA a₂)) * ιC c₂ := by
        rw [star_mul]; simp only [mul_assoc]
      _ = ((star (ιA a₁) * ιA a₂) * star (ιC c₁)) * ιC c₂ := by rw [hcomm.eq]
      _ = (star (ιA a₁) * ιA a₂) * (star (ιC c₁) * ιC c₂) := by simp only [mul_assoc]
  rw [hL, hR, toGNS_inner_eq, toGNS_inner_eq, toGNS_inner_eq, heq, hfact]

private def factorizationGNSIsometryOf (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ) (ωC : CC →ₚ[ℂ] ℂ)
    (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) :
    HilbertTensor ℂ ωA.GNS ωC.GNS →ₗᵢ[ℂ] ωD.GNS :=
  (ambientGNSMapOf ωD ιA ιC).extendOfIsometry
    (denseRange_tensorGNSMapOf ωA.denseRange_toGNS ωC.denseRange_toGNS)
    (norm_ambientGNSMapOf_eq ωD ωA ωC ιA ιC hAC hfact)

private lemma factorizationGNSIsometryOf_tmul_toGNS (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ)
    (ωC : CC →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) (a : CA) (c : CC) :
    factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact
        (HilbertTensor.tmul ℂ (ωA.toGNS a) (ωC.toGNS c)) =
      ωD.toGNS (ιA a * ιC c) := by
  have h := LinearMap.extendOfIsometry_eq (ambientGNSMapOf ωD ιA ιC)
    (denseRange_tensorGNSMapOf ωA.denseRange_toGNS ωC.denseRange_toGNS)
    (norm_ambientGNSMapOf_eq ωD ωA ωC ιA ιC hAC hfact) (a ⊗ₜ[ℂ] c)
  rw [tensorGNSMapOf_tmul] at h
  exact h

private lemma factorizationGNSIsometryOf_tmul_gnsVector (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ)
    (ωC : CC →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) :
    factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact
        (HilbertTensor.tmul ℂ ωA.gnsVector ωC.gnsVector) =
      ωD.gnsVector := by
  have h1 := factorizationGNSIsometryOf_tmul_toGNS ωD ωA ωC ιA ιC hAC hfact 1 1
  have hA : ωA.toGNS (1 : CA) = ωA.gnsVector := by
    rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsVector_def]
  have hC : ωC.toGNS (1 : CC) = ωC.gnsVector := by
    rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsVector_def]
  have hD : ωD.toGNS (ιA 1 * ιC 1) = ωD.gnsVector := by
    simp only [map_one, mul_one, PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsVector_def]
  rw [← hA, ← hC, h1, hD]

private lemma gnsStarAlgHom_toGNS {S : Type*} [CStarAlgebra S] [PartialOrder S]
    [StarOrderedRing S] (ω : S →ₚ[ℂ] ℂ) (x y : S) :
    ω.gnsStarAlgHom x (ω.toGNS y) = ω.toGNS (x * y) := by
  rw [ω.toGNS_apply, ω.toGNS_apply, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector y,
    ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector (x * y)]
  change ω.gnsStarAlgHom x (ω.gnsStarAlgHom y ω.gnsVector) = ω.gnsStarAlgHom (x * y) ω.gnsVector
  rw [map_mul]; rfl

private lemma intertwines_gen {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD]
    {A₁ A₂ : Type*} (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD)
    (f₁ : A₁ → H₁) (f₂ : A₂ → H₂) (hf₁ : DenseRange f₁) (hf₂ : DenseRange f₂)
    (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) (TD : HD →L[ℂ] HD)
    (h : ∀ (a : A₁) (c : A₂),
      V (HilbertTensor.tmul ℂ (T₁ (f₁ a)) (T₂ (f₂ c))) =
        TD (V (HilbertTensor.tmul ℂ (f₁ a) (f₂ c)))) :
    V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂ = TD ∘L V.toContinuousLinearMap := by
  refine HilbertTensor.hom_ext fun u v ↦ ?_
  have hstep1 (a : A₁) (w : H₂) :
      (V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂) (HilbertTensor.tmul ℂ (f₁ a) w) =
        (TD ∘L V.toContinuousLinearMap) (HilbertTensor.tmul ℂ (f₁ a) w) := by
    have hcl : IsClosed {b : H₂ |
        (V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂) (HilbertTensor.tmul ℂ (f₁ a) b) =
          (TD ∘L V.toContinuousLinearMap) (HilbertTensor.tmul ℂ (f₁ a) b)} := by
      have hc1 : Continuous fun b : H₂ ↦
          (V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂)
            (HilbertTensor.tmulRight ℂ (f₁ a) b) := by fun_prop
      have hc2 : Continuous fun b : H₂ ↦
          (TD ∘L V.toContinuousLinearMap) (HilbertTensor.tmulRight ℂ (f₁ a) b) := by fun_prop
      simpa only [HilbertTensor.tmulRight_apply] using isClosed_eq hc1 hc2
    refine hf₂.induction_on w hcl fun c ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      HilbertTensor.mapL_tmul]
    exact h a c
  have hcl2 : IsClosed {b : H₁ |
      (V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂) (HilbertTensor.tmul ℂ b v) =
        (TD ∘L V.toContinuousLinearMap) (HilbertTensor.tmul ℂ b v)} := by
    have hc1 : Continuous fun b : H₁ ↦
        (V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂)
          (HilbertTensor.tmulLeft ℂ v b) := by fun_prop
    have hc2 : Continuous fun b : H₁ ↦
        (TD ∘L V.toContinuousLinearMap) (HilbertTensor.tmulLeft ℂ v b) := by fun_prop
    simpa only [HilbertTensor.tmulLeft_apply] using isClosed_eq hc1 hc2
  exact hf₁.induction_on u hcl2 fun a ↦ hstep1 a v

private lemma factorizationGNSIsometryOf_intertwines (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ)
    (ωC : CC →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) (a : CA) (c : CC) :
    (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap ∘L
        HilbertTensor.mapL (ωA.gnsStarAlgHom a) (ωC.gnsStarAlgHom c) =
      ωD.gnsStarAlgHom (ιA a * ιC c) ∘L
        (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap := by
  refine intertwines_gen (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact)
    ωA.toGNS ωC.toGNS ωA.denseRange_toGNS ωC.denseRange_toGNS
    (ωA.gnsStarAlgHom a) (ωC.gnsStarAlgHom c) (ωD.gnsStarAlgHom (ιA a * ιC c)) fun a' c' ↦ ?_
  rw [gnsStarAlgHom_toGNS, gnsStarAlgHom_toGNS,
    factorizationGNSIsometryOf_tmul_toGNS, factorizationGNSIsometryOf_tmul_toGNS,
    gnsStarAlgHom_toGNS]
  congr 1
  rw [map_mul, map_mul]
  calc ιA a * ιA a' * (ιC c * ιC c')
    _ = ιA a * (ιA a' * ιC c) * ιC c' := by simp only [mul_assoc]
    _ = ιA a * (ιC c * ιA a') * ιC c' := by rw [(hAC a' c).eq]
    _ = ιA a * ιC c * (ιA a' * ιC c') := by simp only [mul_assoc]

private lemma adj_intertwines_gen {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD)
    (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) (TD : HD →L[ℂ] HD)
    (h : V.toContinuousLinearMap ∘L HilbertTensor.mapL (star T₁) (star T₂) =
      star TD ∘L V.toContinuousLinearMap) :
    HilbertTensor.mapL T₁ T₂ ∘L V.toContinuousLinearMap.adjoint =
      V.toContinuousLinearMap.adjoint ∘L TD := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    HilbertTensor.adjoint_mapL, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    star_star, star_star, star_star] at h'
  exact h'

private lemma factorizationGNSIsometryOf_adjoint_intertwines (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ)
    (ωC : CC →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) (a : CA) (c : CC) :
    HilbertTensor.mapL (ωA.gnsStarAlgHom a) (ωC.gnsStarAlgHom c) ∘L
        (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap.adjoint =
      (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap.adjoint ∘L
        ωD.gnsStarAlgHom (ιA a * ιC c) := by
  refine adj_intertwines_gen (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact) _ _ _ ?_
  have h := factorizationGNSIsometryOf_intertwines ωD ωA ωC ιA ιC hAC hfact (star a) (star c)
  have hst : ιA (star a) * ιC (star c) = star (ιA a * ιC c) := by
    rw [star_mul, ← map_star ιC, ← map_star ιA, (hAC (star a) (star c)).eq]
  rw [map_star, map_star, hst, map_star ωD.gnsStarAlgHom] at h
  exact h

private lemma adjoint_comp_self_of_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (V : E →ₗᵢ[ℂ] F) :
    V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact V.inner_map_map y x

private lemma comm_conj_of_intertwines {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD)
    (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) (TAC TB : HD →L[ℂ] HD)
    (h1 : V.toContinuousLinearMap ∘L HilbertTensor.mapL T₁ T₂ = TAC ∘L V.toContinuousLinearMap)
    (h2 : HilbertTensor.mapL T₁ T₂ ∘L V.toContinuousLinearMap.adjoint =
      V.toContinuousLinearMap.adjoint ∘L TAC)
    (hc : Commute TAC TB) :
    HilbertTensor.mapL T₁ T₂ *
        (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) =
      (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) *
        HilbertTensor.mapL T₁ T₂ := by
  change HilbertTensor.mapL T₁ T₂ ∘L
      (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) =
    (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) ∘L HilbertTensor.mapL T₁ T₂
  calc HilbertTensor.mapL T₁ T₂ ∘L
        (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap)
    _ = (HilbertTensor.mapL T₁ T₂ ∘L V.toContinuousLinearMap.adjoint) ∘L
          TB ∘L V.toContinuousLinearMap := by simp only [ContinuousLinearMap.comp_assoc]
    _ = V.toContinuousLinearMap.adjoint ∘L (TAC ∘L TB) ∘L V.toContinuousLinearMap := by
      rw [h2]; simp only [ContinuousLinearMap.comp_assoc]
    _ = V.toContinuousLinearMap.adjoint ∘L (TB ∘L TAC) ∘L V.toContinuousLinearMap := by
      rw [← ContinuousLinearMap.mul_def, hc.eq, ContinuousLinearMap.mul_def]
    _ = V.toContinuousLinearMap.adjoint ∘L TB ∘L (TAC ∘L V.toContinuousLinearMap) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) ∘L
          HilbertTensor.mapL T₁ T₂ := by
      rw [← h1]; simp only [ContinuousLinearMap.comp_assoc]

omit [PartialOrder CA] [StarOrderedRing CA] [PartialOrder CC] [StarOrderedRing CC] in
private lemma conj_mem_commutant_tensor_gen {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD)
    (πA : CA →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (πC : CC →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (TB : HD →L[ℂ] HD)
    (hcomm : ∀ (a : CA) (c : CC),
      HilbertTensor.mapL (πA a) (πC c) *
          (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) =
        (V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap) *
          HilbertTensor.mapL (πA a) (πC c)) :
    V.toContinuousLinearMap.adjoint ∘L TB ∘L V.toContinuousLinearMap ∈
      (VonNeumannAlgebra.adjoin
        ((πA.range : StarSubalgebra ℂ _) : Set (H₁ →L[ℂ] H₁))).commutant.tensor
      (VonNeumannAlgebra.adjoin
        ((πC.range : StarSubalgebra ℂ _) : Set (H₂ →L[ℂ] H₂))).commutant := by
  rw [← VonNeumannAlgebra.adjoin_commutant_tensor (one_mem _) (one_mem _)
    (StarMemClass.star_coe_eq _).subset (StarMemClass.star_coe_eq _).subset]
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
  rintro T (⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, hT⟩)
  · exact hcomm a c
  · have hs : star (HilbertTensor.mapL (πA a) (πC c)) =
        HilbertTensor.mapL (πA (star a)) (πC (star c)) := by
      rw [HilbertTensor.star_mapL, ← map_star πA, ← map_star πC]
    have hT' : T = HilbertTensor.mapL (πA (star a)) (πC (star c)) :=
      (star_star T).symm.trans ((congrArg star hT.symm).trans hs)
    rw [hT']
    exact hcomm (star a) (star c)

private lemma conj_gns_mem_commutant_tensor_of (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ)
    (ωC : CC →ₚ[ℂ] ℂ) (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c)
    (b : D) (hAb : ∀ a : CA, Commute (ιA a) b) (hCb : ∀ c : CC, Commute b (ιC c)) :
    (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap.adjoint ∘L
        ωD.gnsStarAlgHom b ∘L
        (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact).toContinuousLinearMap ∈
      (VonNeumannAlgebra.adjoin
        ((ωA.gnsStarAlgHom.range : StarSubalgebra ℂ _) :
          Set (ωA.GNS →L[ℂ] ωA.GNS))).commutant.tensor
      (VonNeumannAlgebra.adjoin
        ((ωC.gnsStarAlgHom.range : StarSubalgebra ℂ _) :
          Set (ωC.GNS →L[ℂ] ωC.GNS))).commutant :=
  conj_mem_commutant_tensor_gen (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact)
    ωA.gnsStarAlgHom ωC.gnsStarAlgHom (ωD.gnsStarAlgHom b) fun a c ↦
      comm_conj_of_intertwines (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact)
        (ωA.gnsStarAlgHom a) (ωC.gnsStarAlgHom c)
        (ωD.gnsStarAlgHom (ιA a * ιC c)) (ωD.gnsStarAlgHom b)
        (factorizationGNSIsometryOf_intertwines ωD ωA ωC ιA ιC hAC hfact a c)
        (factorizationGNSIsometryOf_adjoint_intertwines ωD ωA ωC ιA ιC hAC hfact a c)
        (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ((hAb a).mul_left (hCb c).symm).eq])

private lemma mapL_rankOne_rankOne {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (x : H₁) (y : H₂) :
    HilbertTensor.mapL (InnerProductSpace.rankOne ℂ x x) (InnerProductSpace.rankOne ℂ y y) =
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul ℂ x y) (HilbertTensor.tmul ℂ x y) := by
  refine HilbertTensor.hom_ext fun u v ↦ ?_
  rw [HilbertTensor.mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, HilbertTensor.inner_tmul, HilbertTensor.smul_tmul',
    HilbertTensor.tmul_smul, smul_smul, mul_comm]

private def cpLinearMapOfIsometry {B : Type*} [CStarAlgebra B]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →ₗᵢ[ℂ] F) (π : B →⋆ₐ[ℂ] (F →L[ℂ] F)) : B →ₗ[ℂ] (E →L[ℂ] E) where
  toFun b := V.toContinuousLinearMap.adjoint ∘L π b ∘L V.toContinuousLinearMap
  map_add' b₁ b₂ := by
    rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' r b := by
    rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]; rfl

private lemma cpLinearMapOfIsometry_apply {B : Type*} [CStarAlgebra B]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →ₗᵢ[ℂ] F) (π : B →⋆ₐ[ℂ] (F →L[ℂ] F)) (b : B) :
    cpLinearMapOfIsometry V π b =
      V.toContinuousLinearMap.adjoint ∘L π b ∘L V.toContinuousLinearMap := rfl

private def cpMapOfIsometry {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →ₗᵢ[ℂ] F) (π : B →⋆ₐ[ℂ] (F →L[ℂ] F)) :
    B →CP (E →L[ℂ] E) where
  toLinearMap := cpLinearMapOfIsometry V π
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    simp only [CStarMatrix.map_apply, cpLinearMapOfIsometry_apply]
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    let R' : Matrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix.symm R
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro ξ
    have hEntry (i j : Fin k) :
        M i j = ∑ l : Fin k, star (R' l i) * R' l j := by
      have hM' : CStarMatrix.ofMatrix.symm M = R'.conjTranspose * R' := by
        rw [hR, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      change (CStarMatrix.ofMatrix.symm M) i j = _
      rw [hM', Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    have hterm (i j : Fin k) :
        ⟪(star (y i) *
            (V.toContinuousLinearMap.adjoint ∘L π (M i j) ∘L V.toContinuousLinearMap) *
            y j) ξ, ξ⟫_ℂ =
          ∑ l : Fin k, ⟪π (R' l j) (V (y j ξ)), π (R' l i) (V (y i ξ))⟫_ℂ := by
      change ⟪((y i).adjoint (V.toContinuousLinearMap.adjoint
        (π (M i j) (V (y j ξ))))), ξ⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        hEntry i j, map_sum, sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_star, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rfl
    have hsum_eq :
        ⟪(∑ i : Fin k, ∑ j : Fin k,
          star (y i) *
            (V.toContinuousLinearMap.adjoint ∘L π (M i j) ∘L V.toContinuousLinearMap) *
            y j) ξ, ξ⟫_ℂ =
        ((∑ l : Fin k, ‖∑ i : Fin k, π (R' l i) (V (y i ξ))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [sum_apply, sum_inner, hterm]
      have hswap : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          ⟪π (R' l j) (V (y j ξ)), π (R' l i) (V (y i ξ))⟫_ℂ) =
          ∑ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
            ⟪π (R' l j) (V (y j ξ)), π (R' l i) (V (y i ξ))⟫_ℂ := by
        trans ∑ i : Fin k, ∑ l : Fin k, ∑ j : Fin k,
            ⟪π (R' l j) (V (y j ξ)), π (R' l i) (V (y i ξ))⟫_ℂ
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap]
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [← sum_inner]
      rw [← inner_sum, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hsum_eq, RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

private lemma expectation_conj_gns_eq {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD) (Ω₁ : H₁) (Ω₂ : H₂) (ΩD : HD)
    (hV : V (HilbertTensor.tmul ℂ Ω₁ Ω₂) = ΩD)
    (PA₁ : H₁ →L[ℂ] H₁) (PB : HD →L[ℂ] HD) (PC₁ : H₂ →L[ℂ] H₂) (PA_D PC_D : HD →L[ℂ] HD)
    (hA : V.toContinuousLinearMap ∘L HilbertTensor.mapL (star PA₁) (.id ℂ H₂) =
      star PA_D ∘L V.toContinuousLinearMap)
    (hC : V.toContinuousLinearMap ∘L HilbertTensor.mapL (.id ℂ H₁) PC₁ =
      PC_D ∘L V.toContinuousLinearMap) :
    ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ Ω₁ Ω₁)
        (InnerProductSpace.rankOne ℂ Ω₂ Ω₂)) *
      (HilbertTensor.mapL PA₁ 1 *
        (V.toContinuousLinearMap.adjoint ∘L PB ∘L V.toContinuousLinearMap) *
        HilbertTensor.mapL 1 PC₁)).operatorTrace =
    ⟪ΩD, (PA_D * PB * PC_D) ΩD⟫_ℂ := by
  rw [mapL_rankOne_rankOne, operatorTrace_rankOne_mul]
  have h1 := DFunLike.congr_fun hA (HilbertTensor.tmul ℂ Ω₁ Ω₂)
  have h2 := DFunLike.congr_fun hC (HilbertTensor.tmul ℂ Ω₁ Ω₂)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, hV] at h1 h2
  change ⟪HilbertTensor.tmul ℂ Ω₁ Ω₂,
    HilbertTensor.mapL PA₁ 1
      (V.toContinuousLinearMap.adjoint (PB (V.toContinuousLinearMap
        (HilbertTensor.mapL 1 PC₁ (HilbertTensor.tmul ℂ Ω₁ Ω₂)))))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, HilbertTensor.adjoint_mapL,
    ← ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_inner_right, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul]
  change ⟪V (HilbertTensor.tmul ℂ ((star PA₁) Ω₁) ((1 : H₂ →L[ℂ] H₂) Ω₂)),
    PB (V (HilbertTensor.tmul ℂ ((1 : H₁ →L[ℂ] H₁) Ω₁) (PC₁ Ω₂)))⟫_ℂ = _
  rw [one_apply_eq_self, one_apply_eq_self, h1, h2]
  change ⟪(star PA_D) ΩD, PB (PC_D ΩD)⟫_ℂ = ⟪ΩD, PA_D (PB (PC_D ΩD))⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [PartialOrder D] [StarOrderedRing D] [PartialOrder CA] [StarOrderedRing CA]
  [PartialOrder CC] [StarOrderedRing CC] in
private lemma factorizationToBilocal_gen {H₁ H₂ HD : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup HD] [InnerProductSpace ℂ HD] [CompleteSpace HD]
    (V : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HD) (Ω₁ : H₁) (Ω₂ : H₂) (ΩD : HD)
    (hV : V (HilbertTensor.tmul ℂ Ω₁ Ω₂) = ΩD)
    (πA : CA →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (πC : CC →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (πD : D →⋆ₐ[ℂ] (HD →L[ℂ] HD)) (ιA : CA →⋆ₐ[ℂ] D) (ιB : CB →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hinter : ∀ (a : CA) (c : CC),
      V.toContinuousLinearMap ∘L HilbertTensor.mapL (πA a) (πC c) =
        πD (ιA a * ιC c) ∘L V.toContinuousLinearMap)
    (hmem : ∀ b : CB,
      V.toContinuousLinearMap.adjoint ∘L πD (ιB b) ∘L V.toContinuousLinearMap ∈
        (VonNeumannAlgebra.adjoin
          ((πA.range : StarSubalgebra ℂ _) : Set (H₁ →L[ℂ] H₁))).commutant.tensor
        (VonNeumannAlgebra.adjoin
          ((πC.range : StarSubalgebra ℂ _) : Set (H₂ →L[ℂ] H₂))).commutant) :
    ∃ Λ : CB →CP (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂),
      Λ 1 = 1 ∧
      (∀ b : CB, Λ b ∈
        (VonNeumannAlgebra.adjoin
          ((πA.range : StarSubalgebra ℂ _) : Set (H₁ →L[ℂ] H₁))).commutant.tensor
        (VonNeumannAlgebra.adjoin
          ((πC.range : StarSubalgebra ℂ _) : Set (H₂ →L[ℂ] H₂))).commutant) ∧
      ∀ (a : CA) (b : CB) (c : CC),
        ⟪ΩD, πD (ιA a * ιB b * ιC c) ΩD⟫_ℂ =
          ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ Ω₁ Ω₁)
              (InnerProductSpace.rankOne ℂ Ω₂ Ω₂)) *
            (HilbertTensor.mapL (πA a) (1 : H₂ →L[ℂ] H₂) * Λ b *
              HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (πC c))).operatorTrace := by
  let Λ : CB →CP (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    cpMapOfIsometry V (πD.comp ιB)
  refine ⟨Λ, ?_, hmem, fun a b c ↦ ?_⟩
  · change V.toContinuousLinearMap.adjoint ∘L πD (ιB 1) ∘L V.toContinuousLinearMap = 1
    rw [map_one ιB, map_one πD, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact adjoint_comp_self_of_linearIsometry V
  · have hA : V.toContinuousLinearMap ∘L HilbertTensor.mapL (star (πA a)) (.id ℂ H₂) =
        star (πD (ιA a)) ∘L V.toContinuousLinearMap := by
      have h := hinter (star a) 1
      rw [map_star πA, map_one πC, map_star ιA, map_one ιC, mul_one, map_star πD] at h
      simpa [ContinuousLinearMap.one_def] using h
    have hC : V.toContinuousLinearMap ∘L HilbertTensor.mapL (.id ℂ H₁) (πC c) =
        πD (ιC c) ∘L V.toContinuousLinearMap := by
      have h := hinter 1 c
      rw [map_one πA, map_one ιA, one_mul] at h
      simpa [ContinuousLinearMap.one_def] using h
    have hexp := expectation_conj_gns_eq V Ω₁ Ω₂ ΩD hV (πA a) (πD (ιB b)) (πC c)
      (πD (ιA a)) (πD (ιC c)) hA hC
    have hΛb : Λ b = V.toContinuousLinearMap.adjoint ∘L πD (ιB b) ∘L V.toContinuousLinearMap := rfl
    rw [hΛb, hexp, ← map_mul πD, ← map_mul πD]

private lemma factorizationToBilocalOf (ωD : D →ₚ[ℂ] ℂ) (ωA : CA →ₚ[ℂ] ℂ) (ωC : CC →ₚ[ℂ] ℂ)
    (ιA : CA →⋆ₐ[ℂ] D) (ιB : CB →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAB : ∀ (a : CA) (b : CB), Commute (ιA a) (ιB b))
    (hBC : ∀ (b : CB) (c : CC), Commute (ιB b) (ιC c))
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ωD (ιA a * ιC c) = ωA a * ωC c) :
    ∃ Λ : CB →CP (HilbertTensor ℂ ωA.GNS ωC.GNS →L[ℂ] HilbertTensor ℂ ωA.GNS ωC.GNS),
      Λ 1 = 1 ∧
      (∀ b : CB, Λ b ∈
        (VonNeumannAlgebra.adjoin
          ((ωA.gnsStarAlgHom.range : StarSubalgebra ℂ _) :
            Set (ωA.GNS →L[ℂ] ωA.GNS))).commutant.tensor
        (VonNeumannAlgebra.adjoin
          ((ωC.gnsStarAlgHom.range : StarSubalgebra ℂ _) :
            Set (ωC.GNS →L[ℂ] ωC.GNS))).commutant) ∧
      ∀ (a : CA) (b : CB) (c : CC),
        ωD (ιA a * ιB b * ιC c) =
          ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ ωA.gnsVector ωA.gnsVector)
              (InnerProductSpace.rankOne ℂ ωC.gnsVector ωC.gnsVector)) *
            (HilbertTensor.mapL (ωA.gnsStarAlgHom a) (1 : ωC.GNS →L[ℂ] ωC.GNS) *
              Λ b *
              HilbertTensor.mapL (1 : ωA.GNS →L[ℂ] ωA.GNS)
                (ωC.gnsStarAlgHom c))).operatorTrace := by
  have hgen := factorizationToBilocal_gen
    (factorizationGNSIsometryOf ωD ωA ωC ιA ιC hAC hfact)
    ωA.gnsVector ωC.gnsVector ωD.gnsVector
    (factorizationGNSIsometryOf_tmul_gnsVector ωD ωA ωC ιA ιC hAC hfact)
    ωA.gnsStarAlgHom ωC.gnsStarAlgHom ωD.gnsStarAlgHom ιA ιB ιC
    (factorizationGNSIsometryOf_intertwines ωD ωA ωC ιA ιC hAC hfact)
    (fun b ↦ conj_gns_mem_commutant_tensor_of ωD ωA ωC ιA ιC hAC hfact (ιB b)
      (fun a ↦ hAB a b) (fun c ↦ hBC b c))
  rcases hgen with ⟨Λ, h1, hmem, hexp⟩
  refine ⟨Λ, h1, hmem, fun a b c ↦ ?_⟩
  rw [← hexp a b c]
  change ωD (ιA a * ιB b * ιC c) =
    ⟪ωD.gnsVector, ωD.gnsNonUnitalStarAlgHom (ιA a * ιB b * ιC c) ωD.gnsVector⟫_ℂ
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
    PositiveLinearMap.inner_gnsVector_coe]

end FactorizationCore

/-! ### 2. Public Statements of Lemmas 11–12 and Theorem 10 (`thm:fact to biloc`) -/

section FactorizationToBilocal

universe w

variable {D : Type w} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {ρ : WeakDual ℂ D} (hρ : ρ ∈ TauCeti.stateSpace D)

private lemma stateFactOf {CA CC : Type*} [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
    [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c)) (a : CA) (c : CC) :
    stateToPositiveLinearMap ρ hρ (ιA a * ιC c) =
      stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ) a *
        stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ) c := by
  simp only [stateToPositiveLinearMap_apply, TauCeti.pullbackFunctional_apply]
  exact hfact a c

/-- Lemma 11 (`lem:tensor embedding`): canonical GNS tensor-embedding isometry
`V : H_{A B_A} ⊗ H_{B_C C} →ₗᵢ[ℂ] H_D` induced by state factorization across `ιA : CA →⋆ₐ[ℂ] D`
and `ιC : CC →⋆ₐ[ℂ] D`. -/
def factorizationGNSIsometry {CA CC : Type*} [CStarAlgebra CA] [PartialOrder CA]
    [StarOrderedRing CA] [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c)) :
    HilbertTensor ℂ
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).GNS
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).GNS →ₗᵢ[ℂ]
      (stateToPositiveLinearMap ρ hρ).GNS :=
  factorizationGNSIsometryOf (stateToPositiveLinearMap ρ hρ)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
    ιA ιC hAC (stateFactOf hρ ιA ιC hfact)

/-- Action of `factorizationGNSIsometry` on pure tensors of GNS representatives. -/
theorem factorizationGNSIsometry_tmul_toGNS {CA CC : Type*} [CStarAlgebra CA]
    [PartialOrder CA] [StarOrderedRing CA] [CStarAlgebra CC] [PartialOrder CC]
    [StarOrderedRing CC] (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c))
    (a : CA) (c : CC) :
    factorizationGNSIsometry hρ ιA ιC hAC hfact
      (HilbertTensor.tmul ℂ
        ((stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).toGNS a)
        ((stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).toGNS c)) =
      (stateToPositiveLinearMap ρ hρ).toGNS (ιA a * ιC c) :=
  factorizationGNSIsometryOf_tmul_toGNS (stateToPositiveLinearMap ρ hρ)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
    ιA ιC hAC (stateFactOf hρ ιA ιC hfact) a c

/-- Lemma 11 (`eqn:isometric omegas`): `V (Ω_A ⊗ Ω_C) = Ω_D`. -/
theorem factorizationGNSIsometry_tmul_gnsVector {CA CC : Type*} [CStarAlgebra CA]
    [PartialOrder CA] [StarOrderedRing CA] [CStarAlgebra CC] [PartialOrder CC]
    [StarOrderedRing CC] (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c)) :
    factorizationGNSIsometry hρ ιA ιC hAC hfact
      (HilbertTensor.tmul ℂ
        (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).gnsVector
        (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).gnsVector) =
      (stateToPositiveLinearMap ρ hρ).gnsVector :=
  factorizationGNSIsometryOf_tmul_gnsVector (stateToPositiveLinearMap ρ hρ)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
    ιA ιC hAC (stateFactOf hρ ιA ιC hfact)

/-- Lemma 11 (`eqn:intertwiner`): `V ∘ (π_A(a) ⊗ π_C(c)) = π_D(ιA a * ιC c) ∘ V`. -/
theorem factorizationGNSIsometry_intertwines {CA CC : Type*} [CStarAlgebra CA]
    [PartialOrder CA] [StarOrderedRing CA] [CStarAlgebra CC] [PartialOrder CC]
    [StarOrderedRing CC] (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c)) (a : CA) (c : CC) :
    (factorizationGNSIsometry hρ ιA ιC hAC hfact).toContinuousLinearMap ∘L
      HilbertTensor.mapL
        ((stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).gnsStarAlgHom a)
        ((stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).gnsStarAlgHom c) =
      (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom (ιA a * ιC c) ∘L
        (factorizationGNSIsometry hρ ιA ιC hAC hfact).toContinuousLinearMap :=
  factorizationGNSIsometryOf_intertwines (stateToPositiveLinearMap ρ hρ)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
    ιA ιC hAC (stateFactOf hρ ιA ιC hfact) a c

/-- Lemma 12: for every `b : D` commuting with `ιA` and `ιC`, the compressed operator
`V^* π_D(b) V` lies in the spatial von Neumann tensor product `B_A ⊗̄ B_C` of the commutants of
`π_A(CA)` and `π_C(CC)`. -/
theorem conj_gns_mem_commutant_tensor {CA CC : Type*} [CStarAlgebra CA]
    [PartialOrder CA] [StarOrderedRing CA] [CStarAlgebra CC] [PartialOrder CC]
    [StarOrderedRing CC] (ιA : CA →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c))
    (b : D) (hAb : ∀ a : CA, Commute (ιA a) b) (hCb : ∀ c : CC, Commute b (ιC c)) :
    (factorizationGNSIsometry hρ ιA ιC hAC hfact).toContinuousLinearMap.adjoint ∘L
        (stateToPositiveLinearMap ρ hρ).gnsStarAlgHom b ∘L
        (factorizationGNSIsometry hρ ιA ιC hAC hfact).toContinuousLinearMap ∈
      (VonNeumannAlgebra.adjoin
        (((stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).gnsStarAlgHom.range :
          StarSubalgebra ℂ _) : Set ((stateToPositiveLinearMap
            (TauCeti.pullbackFunctional CA ιA ρ)
            (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).GNS →L[ℂ]
            (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
              (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)).GNS))).commutant.tensor
      (VonNeumannAlgebra.adjoin
        (((stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
          (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).gnsStarAlgHom.range :
          StarSubalgebra ℂ _) : Set ((stateToPositiveLinearMap
            (TauCeti.pullbackFunctional CC ιC ρ)
            (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).GNS →L[ℂ]
            (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
              (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)).GNS))).commutant :=
  conj_gns_mem_commutant_tensor_of (stateToPositiveLinearMap ρ hρ)
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
    (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
    ιA ιC hAC (stateFactOf hρ ιA ιC hfact) b hAb hCb

/-- Theorem 10 (`thm:fact to biloc`): given mutually commuting unital $C^*$-homomorphisms
`ιA : CA →⋆ₐ[ℂ] D`, `ιB : CB →⋆ₐ[ℂ] D`, `ιC : CC →⋆ₐ[ℂ] D` (in particular, closed
$C^*$-subalgebra inclusions) and a state `ρ` factorizing across `ιA` and `ιC`, there exists a
unital completely positive map `Λ : CB →CP B(H_{A B_A} ⊗ H_{B_C C})` with range in `B_A ⊗̄ B_C`
reproducing all expectations `ρ(ιA a * ιB b * ιC c)`. -/
theorem factorizationToBilocal {CA CB CC : Type*}
    [CStarAlgebra CA] [PartialOrder CA] [StarOrderedRing CA]
    [CStarAlgebra CB] [PartialOrder CB] [StarOrderedRing CB]
    [CStarAlgebra CC] [PartialOrder CC] [StarOrderedRing CC]
    (ιA : CA →⋆ₐ[ℂ] D) (ιB : CB →⋆ₐ[ℂ] D) (ιC : CC →⋆ₐ[ℂ] D)
    (hAB : ∀ (a : CA) (b : CB), Commute (ιA a) (ιB b))
    (hBC : ∀ (b : CB) (c : CC), Commute (ιB b) (ιC c))
    (hAC : ∀ (a : CA) (c : CC), Commute (ιA a) (ιC c))
    (hfact : ∀ (a : CA) (c : CC), ρ (ιA a * ιC c) = ρ (ιA a) * ρ (ιC c)) :
    let ωA := stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ)
    let ωC := stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
      (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ)
    let BA := (VonNeumannAlgebra.adjoin
      ((ωA.gnsStarAlgHom.range : StarSubalgebra ℂ _) : Set (ωA.GNS →L[ℂ] ωA.GNS))).commutant
    let BC := (VonNeumannAlgebra.adjoin
      ((ωC.gnsStarAlgHom.range : StarSubalgebra ℂ _) : Set (ωC.GNS →L[ℂ] ωC.GNS))).commutant
    ∃ Λ : CB →CP (HilbertTensor ℂ ωA.GNS ωC.GNS →L[ℂ] HilbertTensor ℂ ωA.GNS ωC.GNS),
      Λ 1 = 1 ∧ (∀ b : CB, Λ b ∈ BA.tensor BC) ∧
      ∀ (a : CA) (b : CB) (c : CC),
        ρ (ιA a * ιB b * ιC c) =
          ((HilbertTensor.mapL (InnerProductSpace.rankOne ℂ ωA.gnsVector ωA.gnsVector)
              (InnerProductSpace.rankOne ℂ ωC.gnsVector ωC.gnsVector)) *
            (HilbertTensor.mapL (ωA.gnsStarAlgHom a) (1 : ωC.GNS →L[ℂ] ωC.GNS) *
              Λ b *
              HilbertTensor.mapL (1 : ωA.GNS →L[ℂ] ωA.GNS)
                (ωC.gnsStarAlgHom c))).operatorTrace := by
  simpa only [stateToPositiveLinearMap_apply] using
    factorizationToBilocalOf (stateToPositiveLinearMap ρ hρ)
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional CA ιA ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace ιA hρ))
      (stateToPositiveLinearMap (TauCeti.pullbackFunctional CC ιC ρ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace ιC hρ))
      ιA ιB ιC hAB hBC hAC (stateFactOf hρ ιA ιC hfact)

end FactorizationToBilocal

end Papers.arxiv_2212_11299
