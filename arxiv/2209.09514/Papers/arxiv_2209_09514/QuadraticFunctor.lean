module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2209_09514.Basic

import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Whitehead's Universal Quadratic Superfunctor on Superspaces

This module constructs the canonical `ZMod 2`-grading on module tensor products of superspaces and
Whitehead's universal quadratic superfunctor `Γ(M)` over any commutative ring `R`, establishing its
universal property (`gammaLift`) and parity-preserving functoriality (`gammaMap`, `gammaMapEquiv`).
Direct-sum decompositions, ordered homogeneous free bases, finite-dimensional superdimension
formulas, and injectivity into `M ⊗_R M` are developed in
`Papers.arxiv_2209_09514.QuadraticFunctorBasis`.

## Main declarations

- `Papers.arxiv_2209_09514.tensorSuperGrading`,
  `Papers.arxiv_2209_09514.instDecompositionTensorSuperGrading`,
  `Papers.arxiv_2209_09514.tensorSuperGradingZeroEquiv`,
  `Papers.arxiv_2209_09514.tensorSuperGradingOneEquiv`: canonical superspace grading on
  `TensorProduct R M N` and linear equivalences of its even and odd pieces.
- `Papers.arxiv_2209_09514.finrank_tensorSuperGrading_zero`,
  `Papers.arxiv_2209_09514.finrank_tensorSuperGrading_one`,
  `Papers.arxiv_2209_09514.finrank_tensorProduct`: dimension formulas for module tensor products
  of finite-dimensional superspaces.
- `Papers.arxiv_2209_09514.gammaRelSubmodule`, `Papers.arxiv_2209_09514.Gamma`,
  `Papers.arxiv_2209_09514.gammaGrading`,
  `Papers.arxiv_2209_09514.instDecompositionGammaGrading`,
  `Papers.arxiv_2209_09514.gammaZero`, `Papers.arxiv_2209_09514.bGamma`: Whitehead's universal
  quadratic superfunctor `Γ(M)`, its `ZMod 2`-grading, and its canonical generators.
- `Papers.arxiv_2209_09514.IsQuadraticMap`,
  `Papers.arxiv_2209_09514.isQuadraticMap_gammaZero`,
  `Papers.arxiv_2209_09514.IsSuperQuadraticPair`,
  `Papers.arxiv_2209_09514.isSuperQuadraticPair_gamma`,
  `Papers.arxiv_2209_09514.gammaLift`, `Papers.arxiv_2209_09514.gammaMap`,
  `Papers.arxiv_2209_09514.gammaMapEquiv`: ordinary quadratic maps, Koszul-symmetric
  superquadratic pairs, universal lifting, and parity-preserving functoriality.

## Source correspondence

- `main.tex` (`arXiv:2209.09514v1`), Section 3, lines 335–426:
  - Definition 3.6 (lines 338–360, equations (3.1)–(3.4)): `Gamma`, `gammaRelSubmodule`,
    `gammaGrading`, `gammaZero`, `bGamma`.
  - Definition 3.9 (lines 409–416): `IsQuadraticMap`, `isQuadraticMap_gammaZero`.
  - Proposition 3.10 (lines 423–426): `IsSuperQuadraticPair`, `isSuperQuadraticPair_gamma`,
    `gammaLift`.

## Formalization Notes

- See `Papers/arxiv_2209_09514/QuadraticFunctorBasis.lean` and `README.md#formalization-notes`
  for the formalization counterexample on `A(0 | 2)` showing that `b_γ` cannot arise from a single
  ungraded quadratic map (`not_exists_ungraded_quadratic_bGamma_oddPlaneGrading`).
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

/-! ### Auxiliary superspace helpers -/

private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma map_units_smul {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Homogeneous projection `M →ₗ[R] ↥(ℳ i)` onto the `i`-th parity submodule. -/
def projCodRestrict {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] (i : ZMod 2) : M →ₗ[R] ↥(ℳ i) :=
  (Superalgebra.proj ℳ i).codRestrict (ℳ i) (Superalgebra.proj_mem ℳ i)

private lemma projCodRestrict_comp_subtype_same {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] (i : ZMod 2) :
    (projCodRestrict ℳ i).comp (ℳ i).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (Superalgebra.proj_of_mem_same ℳ x.2)

private lemma projCodRestrict_comp_subtype_ne {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {i j : ZMod 2}
    (hij : i ≠ j) : (projCodRestrict ℳ j).comp (ℳ i).subtype = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (Superalgebra.proj_of_mem_ne ℳ x.2 hij)

private lemma isGradedSubmodule_span_of_homogeneous {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] (G : Set A)
    (hG : ∀ g ∈ G, ∃ d : ZMod 2, g ∈ 𝒜 d) :
    Superalgebra.IsGradedSubmodule 𝒜 (Submodule.span R G) := by
  intro k
  change Submodule.span R G ≤ (Submodule.span R G).comap (Superalgebra.proj 𝒜 k)
  rw [Submodule.span_le]
  intro g hg
  obtain ⟨d, hd⟩ := hG g hg
  change Superalgebra.proj 𝒜 k g ∈ Submodule.span R G
  by_cases hdk : d = k
  · subst hdk; rw [Superalgebra.proj_of_mem_same 𝒜 hd]; exact Submodule.subset_span hg
  · rw [Superalgebra.proj_of_mem_ne 𝒜 hd hdk]; exact zero_mem _

/-! ### 1. Module Tensor Product Superspace Grading -/

section TensorSuperGrading
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Even projector `π₀ᴹ ⊗ π₀ᴺ + π₁ᴹ ⊗ π₁ᴺ` on `TensorProduct R M N`. -/
def tensorEvenProj : TensorProduct R M N →ₗ[R] TensorProduct R M N :=
  TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 0) +
    TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 1)

@[simp, grind =]
lemma tensorEvenProj_tmul (x : M) (y : N) :
    tensorEvenProj ℳ 𝒩 (x ⊗ₜ[R] y) =
      Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj 𝒩 0 y +
        Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj 𝒩 1 y := rfl

/-- Odd projector `π₀ᴹ ⊗ π₁ᴺ + π₁ᴹ ⊗ π₀ᴺ` on `TensorProduct R M N`. -/
def tensorOddProj : TensorProduct R M N →ₗ[R] TensorProduct R M N :=
  TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 1) +
    TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 0)

@[simp, grind =]
lemma tensorOddProj_tmul (x : M) (y : N) :
    tensorOddProj ℳ 𝒩 (x ⊗ₜ[R] y) =
      Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj 𝒩 1 y +
        Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj 𝒩 0 y := rfl

private lemma tensorEvenProj_add_tensorOddProj :
    tensorEvenProj ℳ 𝒩 + tensorOddProj ℳ 𝒩 = LinearMap.id :=
  TensorProduct.ext' fun x y ↦ by
    simp only [tensorEvenProj, tensorOddProj, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    calc
      (Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj 𝒩 0 y +
          Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj 𝒩 1 y) +
        (Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj 𝒩 1 y +
          Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj 𝒩 0 y)
        = Superalgebra.proj ℳ 0 x ⊗ₜ[R] (Superalgebra.proj 𝒩 0 y + Superalgebra.proj 𝒩 1 y) +
            Superalgebra.proj ℳ 1 x ⊗ₜ[R] (Superalgebra.proj 𝒩 0 y + Superalgebra.proj 𝒩 1 y) := by
          simp only [TensorProduct.tmul_add]; abel
      _ = (Superalgebra.proj ℳ 0 x + Superalgebra.proj ℳ 1 x) ⊗ₜ[R] y := by
          rw [Superalgebra.proj_zero_add_proj_one, ← TensorProduct.add_tmul]
      _ = x ⊗ₜ[R] y := by rw [Superalgebra.proj_zero_add_proj_one]

private lemma tensorEvenProj_idem :
    (tensorEvenProj ℳ 𝒩).comp (tensorEvenProj ℳ 𝒩) = tensorEvenProj ℳ 𝒩 :=
  TensorProduct.ext' fun x y ↦ by
    simp [tensorEvenProj, Superalgebra.proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0)]

private lemma tensorOddProj_idem :
    (tensorOddProj ℳ 𝒩).comp (tensorOddProj ℳ 𝒩) = tensorOddProj ℳ 𝒩 :=
  TensorProduct.ext' fun x y ↦ by
    simp [tensorOddProj, Superalgebra.proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0)]

private lemma tensorEvenProj_comp_tensorOddProj :
    (tensorEvenProj ℳ 𝒩).comp (tensorOddProj ℳ 𝒩) = 0 :=
  TensorProduct.ext' fun x y ↦ by
    simp [tensorEvenProj, tensorOddProj,
      Superalgebra.proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0),
      Superalgebra.proj_proj_of_ne 𝒩 (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne 𝒩 (by decide : (1 : ZMod 2) ≠ 0)]

private lemma tensorOddProj_comp_tensorEvenProj :
    (tensorOddProj ℳ 𝒩).comp (tensorEvenProj ℳ 𝒩) = 0 :=
  TensorProduct.ext' fun x y ↦ by
    simp [tensorEvenProj, tensorOddProj,
      Superalgebra.proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0),
      Superalgebra.proj_proj_of_ne 𝒩 (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_proj_of_ne 𝒩 (by decide : (1 : ZMod 2) ≠ 0)]

/-- Canonical `ZMod 2`-grading on the module tensor product `TensorProduct R M N` of two
`R`-superspaces `(M, ℳ)` and `(N, 𝒩)`, whose even submodule is the range of
`π₀ᴹ ⊗ π₀ᴺ + π₁ᴹ ⊗ π₁ᴺ` and whose odd submodule is the range of `π₀ᴹ ⊗ π₁ᴺ + π₁ᴹ ⊗ π₀ᴺ`. -/
def tensorSuperGrading (i : ZMod 2) : Submodule R (TensorProduct R M N) :=
  if i = 0 then LinearMap.range (tensorEvenProj ℳ 𝒩) else LinearMap.range (tensorOddProj ℳ 𝒩)

/-- Definitional unfolding of `tensorSuperGrading ℳ 𝒩`. -/
theorem tensorSuperGrading_def (i : ZMod 2) :
    tensorSuperGrading ℳ 𝒩 i =
      if i = 0 then
        LinearMap.range
          (TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 0) +
            TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 1))
      else
        LinearMap.range
          (TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 1) +
            TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 0)) := rfl

/-- The even submodule `tensorSuperGrading ℳ 𝒩 0` is the range of `π₀ᴹ ⊗ π₀ᴺ + π₁ᴹ ⊗ π₁ᴺ`. -/
@[simp, grind =]
theorem tensorSuperGrading_zero :
    tensorSuperGrading ℳ 𝒩 0 =
      LinearMap.range
        (TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 0) +
          TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 1)) := rfl

/-- The odd submodule `tensorSuperGrading ℳ 𝒩 1` is the range of `π₀ᴹ ⊗ π₁ᴺ + π₁ᴹ ⊗ π₀ᴺ`. -/
@[simp, grind =]
theorem tensorSuperGrading_one :
    tensorSuperGrading ℳ 𝒩 1 =
      LinearMap.range
        (TensorProduct.map (Superalgebra.proj ℳ 0) (Superalgebra.proj 𝒩 1) +
          TensorProduct.map (Superalgebra.proj ℳ 1) (Superalgebra.proj 𝒩 0)) := by
  simp [tensorSuperGrading_def]

/-- Computable internal `ZMod 2`-graded decomposition of `TensorProduct R M N` along
`tensorSuperGrading ℳ 𝒩`. -/
instance instDecompositionTensorSuperGrading :
    DirectSum.Decomposition (tensorSuperGrading ℳ 𝒩) :=
  let p₀ : TensorProduct R M N →ₗ[R] ↥(tensorSuperGrading ℳ 𝒩 0) :=
    (tensorEvenProj ℳ 𝒩).codRestrict (tensorSuperGrading ℳ 𝒩 0) fun t ↦ ⟨t, rfl⟩
  let p₁ : TensorProduct R M N →ₗ[R] ↥(tensorSuperGrading ℳ 𝒩 1) :=
    (tensorOddProj ℳ 𝒩).codRestrict (tensorSuperGrading ℳ 𝒩 1) fun t ↦ by
      rw [tensorSuperGrading_one]; exact ⟨t, rfl⟩
  DirectSum.Decomposition.ofLinearMap (tensorSuperGrading ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tensorSuperGrading ℳ 𝒩 i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tensorSuperGrading ℳ 𝒩 i)) 1).comp p₁)
    (LinearMap.ext fun t ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact DFunLike.congr_fun (tensorEvenProj_add_tensorOddProj ℳ 𝒩) t)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · obtain ⟨w, hw⟩ := y.2
        have hp₀ : p₀ (y : TensorProduct R M N) = y := Subtype.ext <| by
          change tensorEvenProj ℳ 𝒩 (y : TensorProduct R M N) = y
          rw [← hw]
          exact DFunLike.congr_fun (tensorEvenProj_idem ℳ 𝒩) w
        have hp₁ : p₁ (y : TensorProduct R M N) = 0 := Subtype.ext <| by
          change tensorOddProj ℳ 𝒩 (y : TensorProduct R M N) = 0
          rw [← hw]
          exact DFunLike.congr_fun (tensorOddProj_comp_tensorEvenProj ℳ 𝒩) w
        rw [hp₀, hp₁, map_zero, add_zero]
      · have hy : (y : TensorProduct R M N) ∈ LinearMap.range (tensorOddProj ℳ 𝒩) := by
          simpa [tensorSuperGrading_one, tensorOddProj] using y.2
        obtain ⟨w, hw⟩ := hy
        have hp₀ : p₀ (y : TensorProduct R M N) = 0 := Subtype.ext <| by
          change tensorEvenProj ℳ 𝒩 (y : TensorProduct R M N) = 0
          rw [← hw]
          exact DFunLike.congr_fun (tensorEvenProj_comp_tensorOddProj ℳ 𝒩) w
        have hp₁ : p₁ (y : TensorProduct R M N) = y := Subtype.ext <| by
          change tensorOddProj ℳ 𝒩 (y : TensorProduct R M N) = y
          rw [← hw]
          exact DFunLike.congr_fun (tensorOddProj_idem ℳ 𝒩) w
        rw [hp₀, hp₁, map_zero, zero_add])

private lemma proj_tensorSuperGrading_zero_eq :
    Superalgebra.proj (tensorSuperGrading ℳ 𝒩) 0 = tensorEvenProj ℳ 𝒩 := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have hsum : tensorEvenProj ℳ 𝒩 (x ⊗ₜ[R] y) + tensorOddProj ℳ 𝒩 (x ⊗ₜ[R] y) = x ⊗ₜ[R] y :=
    DFunLike.congr_fun (tensorEvenProj_add_tensorOddProj ℳ 𝒩) (x ⊗ₜ[R] y)
  have h0 : tensorEvenProj ℳ 𝒩 (x ⊗ₜ[R] y) ∈ tensorSuperGrading ℳ 𝒩 0 := ⟨x ⊗ₜ[R] y, rfl⟩
  have h1 : tensorOddProj ℳ 𝒩 (x ⊗ₜ[R] y) ∈ tensorSuperGrading ℳ 𝒩 1 := by
    rw [tensorSuperGrading_one]; exact ⟨x ⊗ₜ[R] y, rfl⟩
  conv_lhs => rw [← hsum]
  rw [map_add, Superalgebra.proj_of_mem_same _ h0,
    Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero]

private lemma proj_tensorSuperGrading_one_eq :
    Superalgebra.proj (tensorSuperGrading ℳ 𝒩) 1 = tensorOddProj ℳ 𝒩 := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have hsum : tensorEvenProj ℳ 𝒩 (x ⊗ₜ[R] y) + tensorOddProj ℳ 𝒩 (x ⊗ₜ[R] y) = x ⊗ₜ[R] y :=
    DFunLike.congr_fun (tensorEvenProj_add_tensorOddProj ℳ 𝒩) (x ⊗ₜ[R] y)
  have h0 : tensorEvenProj ℳ 𝒩 (x ⊗ₜ[R] y) ∈ tensorSuperGrading ℳ 𝒩 0 := ⟨x ⊗ₜ[R] y, rfl⟩
  have h1 : tensorOddProj ℳ 𝒩 (x ⊗ₜ[R] y) ∈ tensorSuperGrading ℳ 𝒩 1 := by
    rw [tensorSuperGrading_one]; exact ⟨x ⊗ₜ[R] y, rfl⟩
  conv_lhs => rw [← hsum]
  rw [map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
    Superalgebra.proj_of_mem_same _ h1, zero_add]

/-- Homogeneous projection of a pure tensor `x ⊗ₜ y` in `tensorSuperGrading ℳ 𝒩`. -/
@[simp, grind =]
theorem proj_tensorSuperGrading_tmul (k : ZMod 2) (x : M) (y : N) :
    Superalgebra.proj (tensorSuperGrading ℳ 𝒩) k (x ⊗ₜ[R] y) =
      Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj 𝒩 k y +
        Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj 𝒩 (k + 1) y := by
  rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
  · rw [proj_tensorSuperGrading_zero_eq, zero_add]; rfl
  · rw [proj_tensorSuperGrading_one_eq, show (1 : ZMod 2) + 1 = 0 by decide]; rfl

/-- Pure tensors of homogeneous elements `x ∈ ℳ i` and `y ∈ 𝒩 j` have parity `i + j` in
`tensorSuperGrading ℳ 𝒩`. -/
theorem tmul_mem_tensorSuperGrading {i j : ZMod 2} {x : M} {y : N}
    (hx : x ∈ ℳ i) (hy : y ∈ 𝒩 j) :
    x ⊗ₜ[R] y ∈ tensorSuperGrading ℳ 𝒩 (i + j) := by
  rw [Superalgebra.mem_iff_proj_eq_self, proj_tensorSuperGrading_tmul]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [zero_add, Superalgebra.proj_of_mem_same ℳ hx,
      Superalgebra.proj_of_mem_ne ℳ hx (by decide), Superalgebra.proj_of_mem_same 𝒩 hy,
      TensorProduct.zero_tmul, add_zero]
  · rw [zero_add, Superalgebra.proj_of_mem_same ℳ hx,
      Superalgebra.proj_of_mem_ne ℳ hx (by decide), Superalgebra.proj_of_mem_same 𝒩 hy,
      TensorProduct.zero_tmul, add_zero]
  · rw [add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
      Superalgebra.proj_of_mem_ne ℳ hx (by decide), Superalgebra.proj_of_mem_same ℳ hx,
      Superalgebra.proj_of_mem_same 𝒩 hy, TensorProduct.zero_tmul, zero_add]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_add,
      Superalgebra.proj_of_mem_ne ℳ hx (by decide), Superalgebra.proj_of_mem_same ℳ hx,
      Superalgebra.proj_of_mem_same 𝒩 hy, TensorProduct.zero_tmul, zero_add]

/-- Canonical `R`-linear equivalence identifying the even piece `tensorSuperGrading ℳ 𝒩 0` with
`(M₀ ⊗_R N₀) × (M₁ ⊗_R N₁)`. -/
def tensorSuperGradingZeroEquiv :
    ↥(tensorSuperGrading ℳ 𝒩 0) ≃ₗ[R]
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 0)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 1)) :=
  let fwd : TensorProduct R M N →ₗ[R]
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 0)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 1)) :=
    LinearMap.prod
      (TensorProduct.map (projCodRestrict ℳ 0) (projCodRestrict 𝒩 0))
      (TensorProduct.map (projCodRestrict ℳ 1) (projCodRestrict 𝒩 1))
  let invAmb :
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 0)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 1)) →ₗ[R]
        TensorProduct R M N :=
    (TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype).coprod
      (TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype)
  have hcomp : invAmb.comp fwd = tensorEvenProj ℳ 𝒩 := by
    ext x y; simp [fwd, invAmb, tensorEvenProj, projCodRestrict]
  have hrange : ∀ p, invAmb p ∈ tensorSuperGrading ℳ 𝒩 0 := fun ⟨u, v⟩ ↦ by
    have hu_eq : (tensorEvenProj ℳ 𝒩).comp (TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype) =
        TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype := by
      refine TensorProduct.ext' fun x₀ y₀ ↦ ?_
      simp [tensorEvenProj, Superalgebra.proj_of_mem_same ℳ x₀.2,
        Superalgebra.proj_of_mem_same 𝒩 y₀.2,
        Superalgebra.proj_of_mem_ne ℳ x₀.2 (by decide : (0 : ZMod 2) ≠ 1)]
    have hv_eq : (tensorEvenProj ℳ 𝒩).comp (TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype) =
        TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype := by
      refine TensorProduct.ext' fun x₁ y₁ ↦ ?_
      simp [tensorEvenProj, Superalgebra.proj_of_mem_same ℳ x₁.2,
        Superalgebra.proj_of_mem_same 𝒩 y₁.2,
        Superalgebra.proj_of_mem_ne ℳ x₁.2 (by decide : (1 : ZMod 2) ≠ 0)]
    have hu : tensorEvenProj ℳ 𝒩 (TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype u) =
        TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype u :=
      DFunLike.congr_fun hu_eq u
    have hv : tensorEvenProj ℳ 𝒩 (TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype v) =
        TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype v :=
      DFunLike.congr_fun hv_eq v
    exact ⟨invAmb (u, v), by simp only [invAmb, LinearMap.coprod_apply, map_add, hu, hv]⟩
  LinearEquiv.ofLinearMap
    (fwd.comp (tensorSuperGrading ℳ 𝒩 0).subtype)
    (invAmb.codRestrict (tensorSuperGrading ℳ 𝒩 0) hrange)
    (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (by
        change TensorProduct.map (projCodRestrict ℳ 0) (projCodRestrict 𝒩 0)
            (TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype u +
              TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype v) = u
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp,
          projCodRestrict_comp_subtype_same, projCodRestrict_comp_subtype_same,
          projCodRestrict_comp_subtype_ne ℳ (by decide : (1 : ZMod 2) ≠ 0),
          TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_zero_left,
          LinearMap.zero_apply, add_zero])
      (by
        change TensorProduct.map (projCodRestrict ℳ 1) (projCodRestrict 𝒩 1)
            (TensorProduct.map (ℳ 0).subtype (𝒩 0).subtype u +
              TensorProduct.map (ℳ 1).subtype (𝒩 1).subtype v) = v
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp,
          projCodRestrict_comp_subtype_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
          projCodRestrict_comp_subtype_same, projCodRestrict_comp_subtype_same,
          TensorProduct.map_zero_left, LinearMap.zero_apply, TensorProduct.map_id,
          LinearMap.id_apply, zero_add]))
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      obtain ⟨w, hw⟩ := z.2
      change (invAmb.comp fwd) (z : TensorProduct R M N) = z
      rw [hcomp, ← hw]
      exact DFunLike.congr_fun (tensorEvenProj_idem ℳ 𝒩) w)

/-- Canonical `R`-linear equivalence identifying the odd piece `tensorSuperGrading ℳ 𝒩 1` with
`(M₀ ⊗_R N₁) × (M₁ ⊗_R N₀)`. -/
def tensorSuperGradingOneEquiv :
    ↥(tensorSuperGrading ℳ 𝒩 1) ≃ₗ[R]
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 1)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 0)) :=
  let fwd : TensorProduct R M N →ₗ[R]
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 1)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 0)) :=
    LinearMap.prod
      (TensorProduct.map (projCodRestrict ℳ 0) (projCodRestrict 𝒩 1))
      (TensorProduct.map (projCodRestrict ℳ 1) (projCodRestrict 𝒩 0))
  let invAmb :
      (TensorProduct R ↥(ℳ 0) ↥(𝒩 1)) × (TensorProduct R ↥(ℳ 1) ↥(𝒩 0)) →ₗ[R]
        TensorProduct R M N :=
    (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype).coprod
      (TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype)
  have hcomp : invAmb.comp fwd = tensorOddProj ℳ 𝒩 := by
    ext x y; simp [fwd, invAmb, tensorOddProj, projCodRestrict]
  have hrange : ∀ p, invAmb p ∈ tensorSuperGrading ℳ 𝒩 1 := fun ⟨u, v⟩ ↦ by
    rw [tensorSuperGrading_one]
    have hu_eq : (tensorOddProj ℳ 𝒩).comp (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype) =
        TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype := by
      refine TensorProduct.ext' fun x₀ y₁ ↦ ?_
      simp [tensorOddProj, Superalgebra.proj_of_mem_same ℳ x₀.2,
        Superalgebra.proj_of_mem_same 𝒩 y₁.2,
        Superalgebra.proj_of_mem_ne ℳ x₀.2 (by decide : (0 : ZMod 2) ≠ 1)]
    have hv_eq : (tensorOddProj ℳ 𝒩).comp (TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype) =
        TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype := by
      refine TensorProduct.ext' fun x₁ y₀ ↦ ?_
      simp [tensorOddProj, Superalgebra.proj_of_mem_same ℳ x₁.2,
        Superalgebra.proj_of_mem_same 𝒩 y₀.2,
        Superalgebra.proj_of_mem_ne ℳ x₁.2 (by decide : (1 : ZMod 2) ≠ 0)]
    have hu : tensorOddProj ℳ 𝒩 (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype u) =
        TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype u :=
      DFunLike.congr_fun hu_eq u
    have hv : tensorOddProj ℳ 𝒩 (TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype v) =
        TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype v :=
      DFunLike.congr_fun hv_eq v
    exact ⟨invAmb (u, v), by
      rw [LinearMap.coprod_apply, map_add]
      change tensorOddProj ℳ 𝒩 (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype u) +
        tensorOddProj ℳ 𝒩 (TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype v) = _
      rw [hu, hv]⟩
  LinearEquiv.ofLinearMap
    (fwd.comp (tensorSuperGrading ℳ 𝒩 1).subtype)
    (invAmb.codRestrict (tensorSuperGrading ℳ 𝒩 1) hrange)
    (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (by
        change TensorProduct.map (projCodRestrict ℳ 0) (projCodRestrict 𝒩 1)
            (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype u +
              TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype v) = u
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp,
          projCodRestrict_comp_subtype_same, projCodRestrict_comp_subtype_same,
          projCodRestrict_comp_subtype_ne ℳ (by decide : (1 : ZMod 2) ≠ 0),
          TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_zero_left,
          LinearMap.zero_apply, add_zero])
      (by
        change TensorProduct.map (projCodRestrict ℳ 1) (projCodRestrict 𝒩 0)
            (TensorProduct.map (ℳ 0).subtype (𝒩 1).subtype u +
              TensorProduct.map (ℳ 1).subtype (𝒩 0).subtype v) = v
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, ← TensorProduct.map_comp,
          projCodRestrict_comp_subtype_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
          projCodRestrict_comp_subtype_same, projCodRestrict_comp_subtype_same,
          TensorProduct.map_zero_left, LinearMap.zero_apply, TensorProduct.map_id,
          LinearMap.id_apply, zero_add]))
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have hz : (z : TensorProduct R M N) ∈ LinearMap.range (tensorOddProj ℳ 𝒩) := by
        simpa [tensorSuperGrading_one, tensorOddProj] using z.2
      obtain ⟨w, hw⟩ := hz
      change (invAmb.comp fwd) (z : TensorProduct R M N) = z
      rw [hcomp, ← hw]
      exact DFunLike.congr_fun (tensorOddProj_idem ℳ 𝒩) w)

end TensorSuperGrading

section TensorSuperGradingFinrank
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
variable (ℳ : ZMod 2 → Submodule F M) (𝒩 : ZMod 2 → Submodule F N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Even dimension `m₁ * m₂ + n₁ * n₂` of the tensor product of two finite-dimensional
`F`-superspaces of superdimensions `(m₁ | n₁)` and `(m₂ | n₂)`. -/
theorem finrank_tensorSuperGrading_zero [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : Module.finrank F ↥(ℳ 0) = m₁) (hn₁ : Module.finrank F ↥(ℳ 1) = n₁)
    (hm₂ : Module.finrank F ↥(𝒩 0) = m₂) (hn₂ : Module.finrank F ↥(𝒩 1) = n₂) :
    Module.finrank F ↥(tensorSuperGrading ℳ 𝒩 0) = m₁ * m₂ + n₁ * n₂ := by
  have h00 : Module.finrank F (TensorProduct F ↥(ℳ 0) ↥(𝒩 0)) = m₁ * m₂ := by
    rw [Module.finrank_tensorProduct, hm₁, hm₂]
  have h11 : Module.finrank F (TensorProduct F ↥(ℳ 1) ↥(𝒩 1)) = n₁ * n₂ := by
    rw [Module.finrank_tensorProduct, hn₁, hn₂]
  rw [(tensorSuperGradingZeroEquiv ℳ 𝒩).finrank_eq, Module.finrank_prod, h00, h11]

/-- Odd dimension `m₁ * n₂ + n₁ * m₂` of the tensor product of two finite-dimensional
`F`-superspaces of superdimensions `(m₁ | n₁)` and `(m₂ | n₂)`. -/
theorem finrank_tensorSuperGrading_one [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : Module.finrank F ↥(ℳ 0) = m₁) (hn₁ : Module.finrank F ↥(ℳ 1) = n₁)
    (hm₂ : Module.finrank F ↥(𝒩 0) = m₂) (hn₂ : Module.finrank F ↥(𝒩 1) = n₂) :
    Module.finrank F ↥(tensorSuperGrading ℳ 𝒩 1) = m₁ * n₂ + n₁ * m₂ := by
  have h01 : Module.finrank F (TensorProduct F ↥(ℳ 0) ↥(𝒩 1)) = m₁ * n₂ := by
    rw [Module.finrank_tensorProduct, hm₁, hn₂]
  have h10 : Module.finrank F (TensorProduct F ↥(ℳ 1) ↥(𝒩 0)) = n₁ * m₂ := by
    rw [Module.finrank_tensorProduct, hn₁, hm₂]
  rw [(tensorSuperGradingOneEquiv ℳ 𝒩).finrank_eq, Module.finrank_prod, h01, h10]

/-- Total dimension `(m₁ + n₁) * (m₂ + n₂)` of `TensorProduct F M N` for finite-dimensional
`F`-superspaces of superdimensions `(m₁ | n₁)` and `(m₂ | n₂)`. -/
theorem finrank_tensorProduct [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : Module.finrank F ↥(ℳ 0) = m₁) (hn₁ : Module.finrank F ↥(ℳ 1) = n₁)
    (hm₂ : Module.finrank F ↥(𝒩 0) = m₂) (hn₂ : Module.finrank F ↥(𝒩 1) = n₂) :
    Module.finrank F (TensorProduct F M N) = (m₁ + n₁) * (m₂ + n₂) := by
  have hM : Module.finrank F M = m₁ + n₁ := by
    rw [(superspaceProdEquiv ℳ).finrank_eq, Module.finrank_prod, hm₁, hn₁]
  have hN : Module.finrank F N = m₂ + n₂ := by
    rw [(superspaceProdEquiv 𝒩).finrank_eq, Module.finrank_prod, hm₂, hn₂]
  rw [Module.finrank_tensorProduct, hM, hN]

end TensorSuperGradingFinrank

/-! ### 2. Whitehead's Universal Quadratic Superfunctor `Gamma` -/

section GammaConstruction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Generating relation set in `(M_0 →₀ R) × (M ⊗_R M)` for Whitehead's universal quadratic
superfunctor `Gamma ℳ`. -/
noncomputable def gammaRelSet : Set ((↥(ℳ 0) →₀ R) × TensorProduct R M M) :=
  {z | ∃ (r : R) (m₀ : ↥(ℳ 0)),
      z = (Finsupp.single (r • m₀) 1 - (r ^ 2) • Finsupp.single m₀ 1, 0)} ∪
  {z | ∃ m₀ m'₀ : ↥(ℳ 0),
      z = (Finsupp.single (m₀ + m'₀) 1 - Finsupp.single m₀ 1 - Finsupp.single m'₀ 1,
        -((m₀ : M) ⊗ₜ[R] (m'₀ : M)))} ∪
  {z | ∃ (i j : ZMod 2) (m m' : M), m ∈ ℳ i ∧ m' ∈ ℳ j ∧
      z = (0, m ⊗ₜ[R] m' - Superalgebra.koszulSign i j • (m' ⊗ₜ[R] m))} ∪
  {z | ∃ m₁ : M, m₁ ∈ ℳ 1 ∧ z = (0, m₁ ⊗ₜ[R] m₁)}

/-- The homogeneous relation submodule inside `(↥(ℳ 0) →₀ R) × (M ⊗_R M)` cutting out Whitehead's
universal quadratic superfunctor `Gamma ℳ`: quadratic scaling, polarization on `ℳ 0`, Koszul
symmetry on homogeneous pairs, and vanishing of odd squares. -/
noncomputable def gammaRelSubmodule : Submodule R ((↥(ℳ 0) →₀ R) × TensorProduct R M M) :=
  Submodule.span R (gammaRelSet ℳ)

/-- Definitional unfolding of `gammaRelSubmodule ℳ`. -/
theorem gammaRelSubmodule_def :
    gammaRelSubmodule ℳ =
      Submodule.span R
        ({z | ∃ (r : R) (m₀ : ↥(ℳ 0)),
            z = (Finsupp.single (r • m₀) 1 - (r ^ 2) • Finsupp.single m₀ 1, 0)} ∪
        {z | ∃ m₀ m'₀ : ↥(ℳ 0),
            z = (Finsupp.single (m₀ + m'₀) 1 - Finsupp.single m₀ 1 - Finsupp.single m'₀ 1,
              -((m₀ : M) ⊗ₜ[R] (m'₀ : M)))} ∪
        {z | ∃ (i j : ZMod 2) (m m' : M), m ∈ ℳ i ∧ m' ∈ ℳ j ∧
            z = (0, m ⊗ₜ[R] m' - Superalgebra.koszulSign i j • (m' ⊗ₜ[R] m))} ∪
        {z | ∃ m₁ : M, m₁ ∈ ℳ 1 ∧ z = (0, m₁ ⊗ₜ[R] m₁)}) := rfl

/-- Whitehead's universal quadratic superfunctor `Γ(M)` of an `R`-superspace `(M, ℳ)`, defined as
the quotient of `(↥(ℳ 0) →₀ R) × (M ⊗_R M)` by `gammaRelSubmodule ℳ`. -/
abbrev Gamma : Type _ :=
  ((↥(ℳ 0) →₀ R) × TensorProduct R M M) ⧸ gammaRelSubmodule ℳ

/-- The canonical even quadratic generator `γ₀(m₀) ∈ Gamma ℳ` for `m₀ : ↥(ℳ 0)`. -/
noncomputable def gammaZero (m₀ : ↥(ℳ 0)) : Gamma ℳ :=
  Submodule.mkQ (gammaRelSubmodule ℳ) (Finsupp.single m₀ 1, 0)

/-- Definitional unfolding of `gammaZero ℳ`. -/
theorem gammaZero_def (m₀ : ↥(ℳ 0)) :
    gammaZero ℳ m₀ = Submodule.mkQ (gammaRelSubmodule ℳ) (Finsupp.single m₀ 1, 0) := rfl

/-- The canonical `R`-bilinear pairing `b_γ : M →ₗ[R] M →ₗ[R] Gamma ℳ` sending `(m, m')` to the
class of `(0, m ⊗ₜ m')`. -/
noncomputable def bGamma : M →ₗ[R] M →ₗ[R] Gamma ℳ :=
  TensorProduct.curry
    ((Submodule.mkQ (gammaRelSubmodule ℳ)).comp
      (LinearMap.inr R (↥(ℳ 0) →₀ R) (TensorProduct R M M)))

/-- Definitional unfolding of `bGamma ℳ`. -/
theorem bGamma_def :
    bGamma ℳ =
      TensorProduct.curry
        ((Submodule.mkQ (gammaRelSubmodule ℳ)).comp
          (LinearMap.inr R (↥(ℳ 0) →₀ R) (TensorProduct R M M))) := rfl

/-- Pointwise evaluation of `bGamma ℳ m m'` as the quotient class of `(0, m ⊗ₜ m')`. -/
@[grind =]
theorem bGamma_apply (m m' : M) :
    bGamma ℳ m m' = Submodule.mkQ (gammaRelSubmodule ℳ) (0, m ⊗ₜ[R] m') := rfl

/-- Quadratic scaling relation `γ₀(r • m₀) = r² • γ₀(m₀)` in `Gamma ℳ`. -/
@[simp, grind =]
theorem gammaZero_smul (r : R) (m₀ : ↥(ℳ 0)) :
    gammaZero ℳ (r • m₀) = (r ^ 2) • gammaZero ℳ m₀ := by
  have hrel :
      (Finsupp.single (r • m₀) (1 : R) - (r ^ 2) • Finsupp.single m₀ 1,
        (0 : TensorProduct R M M)) ∈ gammaRelSubmodule ℳ :=
    Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨r, m₀, rfl⟩)))
  have hq : Submodule.mkQ (gammaRelSubmodule ℳ)
      ((Finsupp.single (r • m₀) 1, 0) - (r ^ 2) • (Finsupp.single m₀ 1, 0)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; simpa using hrel
  rw [map_sub, map_smul, sub_eq_zero] at hq
  exact hq

/-- Vanishing `γ₀(0) = 0` at zero in `Gamma ℳ`. -/
@[simp, grind =]
theorem gammaZero_zero : gammaZero ℳ 0 = 0 := by
  simpa using gammaZero_smul ℳ (0 : R) 0

/-- Evenness `γ₀(-m₀) = γ₀(m₀)` under negation in `Gamma ℳ`. -/
@[simp, grind =]
theorem gammaZero_neg (m₀ : ↥(ℳ 0)) : gammaZero ℳ (-m₀) = gammaZero ℳ m₀ := by
  rw [show -m₀ = (-1 : R) • m₀ by simp, gammaZero_smul, show (-1 : R) ^ 2 = 1 by ring, one_smul]

/-- Polarization identity `γ₀(m₀ + m'₀) = γ₀(m₀) + γ₀(m'₀) + b_γ(m₀, m'₀)` on `ℳ 0`. -/
theorem gammaZero_add (m₀ m'₀ : ↥(ℳ 0)) :
    gammaZero ℳ (m₀ + m'₀) =
      gammaZero ℳ m₀ + gammaZero ℳ m'₀ + bGamma ℳ (m₀ : M) (m'₀ : M) := by
  have hrel :
      (Finsupp.single (m₀ + m'₀) (1 : R) - Finsupp.single m₀ 1 - Finsupp.single m'₀ 1,
        -((m₀ : M) ⊗ₜ[R] (m'₀ : M))) ∈ gammaRelSubmodule ℳ :=
    Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨m₀, m'₀, rfl⟩)))
  have hq : Submodule.mkQ (gammaRelSubmodule ℳ)
      ((Finsupp.single (m₀ + m'₀) 1, 0) - (Finsupp.single m₀ 1, 0) -
        (Finsupp.single m'₀ 1, 0) - (0, (m₀ : M) ⊗ₜ[R] (m'₀ : M))) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    convert hrel using 1; ext <;> simp
  rw [map_sub, map_sub, map_sub] at hq
  exact eq_of_sub_eq_zero (by convert hq using 1; simp only [gammaZero_def, bGamma_apply]; abel)

/-- Diagonal identity `2 • γ₀(m₀) = b_γ(m₀, m₀)` in `Gamma ℳ` over any commutative ring `R`. -/
theorem two_smul_gammaZero (m₀ : ↥(ℳ 0)) :
    (2 : R) • gammaZero ℳ m₀ = bGamma ℳ (m₀ : M) (m₀ : M) := by
  have h := gammaZero_add ℳ m₀ (-m₀)
  rw [add_neg_cancel, gammaZero_zero, gammaZero_neg, Submodule.coe_neg, map_neg, ← two_smul R] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h.symm)

/-- Koszul graded-symmetry `b_γ(m, m') = (-1)^{ij} • b_γ(m', m)` for `m ∈ ℳ i` and `m' ∈ ℳ j`. -/
theorem bGamma_comm_of_mem {i j : ZMod 2} {m m' : M} (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ j) :
    bGamma ℳ m m' = Superalgebra.koszulSign i j • bGamma ℳ m' m := by
  have hrel :
      ((0 : ↥(ℳ 0) →₀ R),
        m ⊗ₜ[R] m' - Superalgebra.koszulSign i j • (m' ⊗ₜ[R] m)) ∈ gammaRelSubmodule ℳ :=
    Submodule.subset_span (Or.inl (Or.inr ⟨i, j, m, m', hm, hm', rfl⟩))
  have hq : Submodule.mkQ (gammaRelSubmodule ℳ)
      ((0, m ⊗ₜ[R] m') - Superalgebra.koszulSign i j • (0, m' ⊗ₜ[R] m)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    convert hrel using 1
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
  rw [map_sub, map_units_smul, sub_eq_zero] at hq
  exact hq

/-- Vanishing `b_γ(m₁, m₁) = 0` on odd elements `m₁ ∈ ℳ 1`. -/
@[simp, grind =]
theorem bGamma_self_of_mem_one {m₁ : M} (hm₁ : m₁ ∈ ℳ 1) : bGamma ℳ m₁ m₁ = 0 := by
  rw [bGamma_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨m₁, hm₁, rfl⟩)

/-- Two `R`-linear maps out of `Gamma ℳ` coincide if they agree on all `gammaZero ℳ m₀` and
`bGamma ℳ m m'`. -/
theorem gamma_hom_ext {P : Type*} [AddCommGroup P] [Module R P] {f g : Gamma ℳ →ₗ[R] P}
    (hγ : ∀ m₀ : ↥(ℳ 0), f (gammaZero ℳ m₀) = g (gammaZero ℳ m₀))
    (hb : ∀ m m' : M, f (bGamma ℳ m m') = g (bGamma ℳ m m')) : f = g := by
  apply Submodule.linearMap_qext
  have hinl :
      (f.comp (Submodule.mkQ (gammaRelSubmodule ℳ))).comp
          (LinearMap.inl R (↥(ℳ 0) →₀ R) (TensorProduct R M M)) =
        (g.comp (Submodule.mkQ (gammaRelSubmodule ℳ))).comp
          (LinearMap.inl R (↥(ℳ 0) →₀ R) (TensorProduct R M M)) :=
    Finsupp.lhom_ext' fun m₀ ↦ LinearMap.ext_ring (hγ m₀)
  have hinr :
      (f.comp (Submodule.mkQ (gammaRelSubmodule ℳ))).comp
          (LinearMap.inr R (↥(ℳ 0) →₀ R) (TensorProduct R M M)) =
        (g.comp (Submodule.mkQ (gammaRelSubmodule ℳ))).comp
          (LinearMap.inr R (↥(ℳ 0) →₀ R) (TensorProduct R M M)) :=
    TensorProduct.ext' hb
  refine LinearMap.ext fun p ↦ ?_
  rcases p with ⟨u, t⟩
  have hsplit : (u, t) = (u, 0) + (0, t) := by ext <;> simp
  rw [hsplit, map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hinl u) (DFunLike.congr_fun hinr t)

end GammaConstruction

section GammaGrading
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The relator submodule `gammaRelSubmodule ℳ` is a graded submodule of the ambient superspace
`(↥(ℳ 0) →₀ R) × (M ⊗_R M)`. -/
theorem isGradedSubmodule_gammaRelSubmodule :
    Superalgebra.IsGradedSubmodule
      (prodSuperGrading (Superalgebra.purelyEvenGrading R (↥(ℳ 0) →₀ R)) (tensorSuperGrading ℳ ℳ))
      (gammaRelSubmodule ℳ) := by
  refine isGradedSubmodule_span_of_homogeneous _ (gammaRelSet ℳ) ?_
  rintro z (((⟨r, m₀, rfl⟩ | ⟨m₀, m'₀, rfl⟩) | ⟨i, j, m, m', hm, hm', rfl⟩) | ⟨m₁, hm₁, rfl⟩)
  · exact ⟨0, Superalgebra.mem_purelyEvenGrading_zero _ _ _, zero_mem _⟩
  · refine ⟨0, Superalgebra.mem_purelyEvenGrading_zero _ _ _, neg_mem ?_⟩
    simpa using tmul_mem_tensorSuperGrading ℳ ℳ m₀.2 m'₀.2
  · refine ⟨i + j, zero_mem _, sub_mem (tmul_mem_tensorSuperGrading ℳ ℳ hm hm') ?_⟩
    rw [add_comm i j]
    exact units_smul_mem _ _ (tmul_mem_tensorSuperGrading ℳ ℳ hm' hm)
  · refine ⟨0, Superalgebra.mem_purelyEvenGrading_zero _ _ _, ?_⟩
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using tmul_mem_tensorSuperGrading ℳ ℳ hm₁ hm₁

/-- Canonical `ZMod 2`-grading on `Gamma ℳ` pushed forward from the ambient superspace
`(↥(ℳ 0) →₀ R) × (M ⊗_R M)` along the quotient map. -/
noncomputable def gammaGrading (i : ZMod 2) : Submodule R (Gamma ℳ) :=
  ((Superalgebra.purelyEvenGrading R (↥(ℳ 0) →₀ R) i).prod (tensorSuperGrading ℳ ℳ i)).map
    (Submodule.mkQ (gammaRelSubmodule ℳ))

/-- Definitional unfolding of `gammaGrading ℳ`. -/
theorem gammaGrading_def (i : ZMod 2) :
    gammaGrading ℳ i =
      ((Superalgebra.purelyEvenGrading R (↥(ℳ 0) →₀ R) i).prod (tensorSuperGrading ℳ ℳ i)).map
        (Submodule.mkQ (gammaRelSubmodule ℳ)) := rfl

/-- Computable internal `ZMod 2`-graded decomposition of `Gamma ℳ` along `gammaGrading ℳ`. -/
noncomputable instance instDecompositionGammaGrading : DirectSum.Decomposition (gammaGrading ℳ) :=
  let 𝒜 : ZMod 2 → Submodule R ((↥(ℳ 0) →₀ R) × TensorProduct R M M) :=
    prodSuperGrading (Superalgebra.purelyEvenGrading R (↥(ℳ 0) →₀ R)) (tensorSuperGrading ℳ ℳ)
  let _ : DirectSum.Decomposition 𝒜 := instDecompositionProdSuperGrading _ _
  let q (i : ZMod 2) : Gamma ℳ →ₗ[R] Gamma ℳ :=
    (gammaRelSubmodule ℳ).liftQ
      ((Submodule.mkQ (gammaRelSubmodule ℳ)).comp (Superalgebra.proj 𝒜 i))
      (fun z hz ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact isGradedSubmodule_gammaRelSubmodule ℳ i z hz)
  let p (i : ZMod 2) : Gamma ℳ →ₗ[R] ↥(gammaGrading ℳ i) :=
    (q i).codRestrict (gammaGrading ℳ i) fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨Superalgebra.proj 𝒜 i z, Superalgebra.proj_mem 𝒜 i z, rfl⟩
  DirectSum.Decomposition.ofLinearMap (gammaGrading ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(gammaGrading ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(gammaGrading ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [p, q, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      change Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 0 z) +
          Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 1 z) =
        Submodule.mkQ (gammaRelSubmodule ℳ) z
      rw [← map_add, Superalgebra.proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · obtain ⟨w, hw, hy⟩ := y.2
        have h0 : p 0 (y : Gamma ℳ) = y := Subtype.ext <| by
          change q 0 y = y; rw [← hy]
          change Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 0 w) =
            Submodule.mkQ (gammaRelSubmodule ℳ) w
          rw [Superalgebra.proj_of_mem_same 𝒜 hw]
        have h1 : p 1 (y : Gamma ℳ) = 0 := Subtype.ext <| by
          change q 1 y = 0; rw [← hy]
          change Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 1 w) = 0
          rw [Superalgebra.proj_of_mem_ne 𝒜 hw (by decide), map_zero]
        rw [h0, h1, map_zero, add_zero]
      · obtain ⟨w, hw, hy⟩ := y.2
        have h0 : p 0 (y : Gamma ℳ) = 0 := Subtype.ext <| by
          change q 0 y = 0; rw [← hy]
          change Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 0 w) = 0
          rw [Superalgebra.proj_of_mem_ne 𝒜 hw (by decide), map_zero]
        have h1 : p 1 (y : Gamma ℳ) = y := Subtype.ext <| by
          change q 1 y = y; rw [← hy]
          change Submodule.mkQ (gammaRelSubmodule ℳ) (Superalgebra.proj 𝒜 1 w) =
            Submodule.mkQ (gammaRelSubmodule ℳ) w
          rw [Superalgebra.proj_of_mem_same 𝒜 hw]
        rw [h0, h1, map_zero, zero_add])

/-- Every quadratic generator `gammaZero ℳ m₀` has even parity `0` in `gammaGrading ℳ`. -/
theorem gammaZero_mem_zero (m₀ : ↥(ℳ 0)) : gammaZero ℳ m₀ ∈ gammaGrading ℳ 0 :=
  ⟨(Finsupp.single m₀ 1, 0),
    ⟨Superalgebra.mem_purelyEvenGrading_zero _ _ _, zero_mem _⟩, rfl⟩

/-- Every bilinear generator `bGamma ℳ m m'` with `m ∈ ℳ i` and `m' ∈ ℳ j` has parity `i + j` in
`gammaGrading ℳ`. -/
theorem bGamma_mem_grading {i j : ZMod 2} {m m' : M} (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ j) :
    bGamma ℳ m m' ∈ gammaGrading ℳ (i + j) :=
  ⟨(0, m ⊗ₜ[R] m'), ⟨zero_mem _, tmul_mem_tensorSuperGrading ℳ ℳ hm hm'⟩, rfl⟩

/-- Homogeneous extensionality for `R`-linear maps out of `Gamma ℳ`: two linear maps coincide if
they agree on `gammaZero ℳ m₀` and on homogeneous pairs `bGamma ℳ m m'`. -/
theorem gamma_hom_ext_of_mem {P : Type*} [AddCommGroup P] [Module R P] {f g : Gamma ℳ →ₗ[R] P}
    (hγ : ∀ m₀ : ↥(ℳ 0), f (gammaZero ℳ m₀) = g (gammaZero ℳ m₀))
    (hb : ∀ (i j : ZMod 2), ∀ m ∈ ℳ i, ∀ m' ∈ ℳ j, f (bGamma ℳ m m') = g (bGamma ℳ m m')) :
    f = g := by
  refine gamma_hom_ext ℳ hγ fun m m' ↦ ?_
  have hbm : ∀ (i : ZMod 2), ∀ x ∈ ℳ i, f (bGamma ℳ x m') = g (bGamma ℳ x m') := fun i x hx ↦ by
    rw [← Superalgebra.proj_zero_add_proj_one ℳ m', map_add, map_add, map_add,
      hb i 0 x hx _ (Superalgebra.proj_mem ℳ 0 m'),
      hb i 1 x hx _ (Superalgebra.proj_mem ℳ 1 m')]
  rw [← Superalgebra.proj_zero_add_proj_one ℳ m, map_add, LinearMap.add_apply, map_add, map_add,
    hbm 0 _ (Superalgebra.proj_mem ℳ 0 m), hbm 1 _ (Superalgebra.proj_mem ℳ 1 m)]

end GammaGrading

/-! ### 3. Quadratic Maps, Superquadratic Pairs, Universal Property, and Functoriality -/

section QuadraticAndUniversal

/-- An ungraded quadratic map `φ : P → Q` between `R`-modules satisfies `φ(r • m) = r² • φ(m)` and
has an `R`-bilinear polarization `(m, m') ↦ φ(m + m') - φ(m) - φ(m')`. -/
def IsQuadraticMap (R : Type*) {P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (φ : P → Q) : Prop :=
  (∀ (r : R) (m : P), φ (r • m) = (r ^ 2) • φ m) ∧
    ∃ B : P →ₗ[R] P →ₗ[R] Q, ∀ m m' : P, φ (m + m') - φ m - φ m' = B m m'

/-- Definitional unfolding of `IsQuadraticMap`. -/
theorem isQuadraticMap_def (R : Type*) {P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (φ : P → Q) :
    IsQuadraticMap R φ =
      ((∀ (r : R) (m : P), φ (r • m) = (r ^ 2) • φ m) ∧
        ∃ B : P →ₗ[R] P →ₗ[R] Q, ∀ m m' : P, φ (m + m') - φ m - φ m' = B m m') := rfl

/-- Characterization of `IsQuadraticMap R φ`. -/
@[simp, grind =]
theorem isQuadraticMap_iff {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {φ : P → Q} :
    IsQuadraticMap R φ ↔
      (∀ (r : R) (m : P), φ (r • m) = (r ^ 2) • φ m) ∧
        ∃ B : P →ₗ[R] P →ₗ[R] Q, ∀ m m' : P, φ (m + m') - φ m - φ m' = B m m' := Iff.rfl

/-- On the even submodule `↥(ℳ 0)`, `gammaZero ℳ : ↥(ℳ 0) → Gamma ℳ` is an ungraded `R`-quadratic
map with polarization `(m₀, m'₀) ↦ bGamma ℳ m₀ m'₀`. -/
theorem isQuadraticMap_gammaZero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) : IsQuadraticMap R (gammaZero ℳ) :=
  ⟨gammaZero_smul ℳ,
    ⟨((bGamma ℳ).comp (ℳ 0).subtype).compl₂ (ℳ 0).subtype, fun m₀ m'₀ ↦ by
      rw [LinearMap.compl₂_apply, LinearMap.comp_apply, gammaZero_add]; abel⟩⟩

/-- A Koszul-symmetric superquadratic pair `(γ₀, b)` from `(M, ℳ)` to `(N, 𝒩)` consists of an even
map `γ₀ : ↥(ℳ 0) → N` and an even `R`-bilinear map `b : M →ₗ[R] M →ₗ[R] N` satisfying quadratic
scaling, polarization on `ℳ 0`, Koszul graded-symmetry, and vanishing on odd squares. -/
def IsSuperQuadraticPair {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (γ₀ : ↥(ℳ 0) → N) (b : M →ₗ[R] M →ₗ[R] N) : Prop :=
  (∀ m₀ : ↥(ℳ 0), γ₀ m₀ ∈ 𝒩 0) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → b x y ∈ 𝒩 (i + j)) ∧
    (∀ (r : R) (m₀ : ↥(ℳ 0)), γ₀ (r • m₀) = (r ^ 2) • γ₀ m₀) ∧
    (∀ m₀ m'₀ : ↥(ℳ 0), γ₀ (m₀ + m'₀) - γ₀ m₀ - γ₀ m'₀ = b (m₀ : M) (m'₀ : M)) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      b x y = Superalgebra.koszulSign i j • b y x) ∧
    (∀ ⦃y : M⦄, y ∈ ℳ 1 → b y y = 0)

/-- Definitional unfolding of `IsSuperQuadraticPair`. -/
theorem isSuperQuadraticPair_def {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (γ₀ : ↥(ℳ 0) → N) (b : M →ₗ[R] M →ₗ[R] N) :
    IsSuperQuadraticPair ℳ 𝒩 γ₀ b =
      ((∀ m₀ : ↥(ℳ 0), γ₀ m₀ ∈ 𝒩 0) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → b x y ∈ 𝒩 (i + j)) ∧
        (∀ (r : R) (m₀ : ↥(ℳ 0)), γ₀ (r • m₀) = (r ^ 2) • γ₀ m₀) ∧
        (∀ m₀ m'₀ : ↥(ℳ 0), γ₀ (m₀ + m'₀) - γ₀ m₀ - γ₀ m'₀ = b (m₀ : M) (m'₀ : M)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
          b x y = Superalgebra.koszulSign i j • b y x) ∧
        (∀ ⦃y : M⦄, y ∈ ℳ 1 → b y y = 0)) := rfl

/-- Characterization of `IsSuperQuadraticPair ℳ 𝒩 γ₀ b`. -/
@[simp, grind =]
theorem isSuperQuadraticPair_iff {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N} :
    IsSuperQuadraticPair ℳ 𝒩 γ₀ b ↔
      (∀ m₀ : ↥(ℳ 0), γ₀ m₀ ∈ 𝒩 0) ∧
        (∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → b x y ∈ 𝒩 (i + j)) ∧
        (∀ (r : R) (m₀ : ↥(ℳ 0)), γ₀ (r • m₀) = (r ^ 2) • γ₀ m₀) ∧
        (∀ m₀ m'₀ : ↥(ℳ 0), γ₀ (m₀ + m'₀) - γ₀ m₀ - γ₀ m'₀ = b (m₀ : M) (m'₀ : M)) ∧
        (∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j →
          b x y = Superalgebra.koszulSign i j • b y x) ∧
        (∀ y : M, y ∈ ℳ 1 → b y y = 0) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨h1, fun _ _ _ _ hx hy ↦ h2 hx hy, h3, h4, fun _ _ _ _ hx hy ↦ h5 hx hy, fun _ hy ↦ h6 hy⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨h1, fun _ _ _ _ hx hy ↦ h2 _ _ _ _ hx hy, h3, h4, fun _ _ _ _ hx hy ↦ h5 _ _ _ _ hx hy,
        fun _ hy ↦ h6 _ hy⟩⟩

/-- The canonical pair `(gammaZero ℳ, bGamma ℳ)` into `(Gamma ℳ, gammaGrading ℳ)` is a universal
Koszul-symmetric superquadratic pair. -/
theorem isSuperQuadraticPair_gamma {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] :
    IsSuperQuadraticPair ℳ (gammaGrading ℳ) (gammaZero ℳ) (bGamma ℳ) :=
  ⟨gammaZero_mem_zero ℳ,
   fun _ _ _ _ hm hm' ↦ bGamma_mem_grading ℳ hm hm',
   gammaZero_smul ℳ,
   fun m₀ m'₀ ↦ by rw [gammaZero_add]; abel,
   fun _ _ _ _ hm hm' ↦ bGamma_comm_of_mem ℳ hm hm',
   fun _ hm₁ ↦ bGamma_self_of_mem_one ℳ hm₁⟩

/-- Universal `R`-linear lift `Gamma ℳ →ₗ[R] N` induced by a superquadratic pair `(γ₀, b)`. -/
noncomputable def gammaLift {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N} (h : IsSuperQuadraticPair ℳ 𝒩 γ₀ b) :
    Gamma ℳ →ₗ[R] N :=
  let pre : ((↥(ℳ 0) →₀ R) × TensorProduct R M M) →ₗ[R] N :=
    (Finsupp.lsum R fun m₀ : ↥(ℳ 0) ↦ LinearMap.toSpanSingleton R N (γ₀ m₀)).coprod
      (TensorProduct.lift b)
  (gammaRelSubmodule ℳ).liftQ pre <| by
    rw [gammaRelSubmodule, gammaRelSet, Submodule.span_le]
    rintro z (((⟨r, m₀, rfl⟩ | ⟨m₀, m'₀, rfl⟩) | ⟨i, j, m, m', hm, hm', rfl⟩) | ⟨m₁, hm₁, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [pre, LinearMap.coprod_apply, map_zero, add_zero, map_sub, map_smul,
        Finsupp.lsum_apply, Finsupp.sum_single_index, LinearMap.toSpanSingleton_apply, one_smul]
      rw [h.2.2.1 r m₀, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hpre (x : ↥(ℳ 0) →₀ R) (y : TensorProduct R M M) :
          pre (x, y) =
            Finsupp.lsum R (fun m₀ ↦ LinearMap.toSpanSingleton R N (γ₀ m₀)) x +
              TensorProduct.lift b y := rfl
      have hlsum (m : ↥(ℳ 0)) :
          Finsupp.lsum R (fun m₀ ↦ LinearMap.toSpanSingleton R N (γ₀ m₀)) (Finsupp.single m 1) =
            γ₀ m := by
        simp [Finsupp.lsum_single]
      rw [hpre, map_sub, map_sub, hlsum, hlsum, hlsum, map_neg, TensorProduct.lift.tmul]
      have hp := h.2.2.2.1 m₀ m'₀
      rw [← hp]; abel
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [pre, LinearMap.coprod_apply, map_zero, zero_add, map_sub, map_units_smul,
        TensorProduct.lift.tmul]
      rw [h.2.2.2.2.1 hm hm', sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp [pre, h.2.2.2.2.2 hm₁]

/-- `gammaLift h` evaluates to `γ₀ m₀` on `gammaZero ℳ m₀`. -/
@[simp, grind =]
theorem gammaLift_gammaZero {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N} (h : IsSuperQuadraticPair ℳ 𝒩 γ₀ b)
    (m₀ : ↥(ℳ 0)) : gammaLift h (gammaZero ℳ m₀) = γ₀ m₀ := by
  simp [gammaLift, gammaZero_def]

/-- `gammaLift h` evaluates to `b m m'` on `bGamma ℳ m m'`. -/
@[simp, grind =]
theorem gammaLift_bGamma {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N} (h : IsSuperQuadraticPair ℳ 𝒩 γ₀ b)
    (m m' : M) : gammaLift h (bGamma ℳ m m') = b m m' := by
  simp [gammaLift, bGamma_apply]

/-- The universal lift `gammaLift h` is an even (degree-`0`) homogeneous `R`-linear map. -/
theorem isHomogeneous_gammaLift {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝒩 : ZMod 2 → Submodule R N} {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N}
    (h : IsSuperQuadraticPair ℳ 𝒩 γ₀ b) :
    TauCeti.LinearMap.IsHomogeneous (gammaLift h) (gammaGrading ℳ) 𝒩 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  rintro k _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
  rw [add_zero]
  have hsplit : Submodule.mkQ (gammaRelSubmodule ℳ) (u, t) =
      Submodule.mkQ (gammaRelSubmodule ℳ) (u, 0) +
        Submodule.mkQ (gammaRelSubmodule ℳ) (0, t) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hsplit, map_add]
  clear hsplit
  refine add_mem ?_ ?_
  · rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
    · clear hu ht
      induction u using Finsupp.induction_linear with
      | zero =>
        change gammaLift h (Submodule.mkQ (gammaRelSubmodule ℳ) 0) ∈ 𝒩 0
        rw [map_zero, map_zero]
        exact zero_mem _
      | add f₁ f₂ hf₁ hf₂ =>
        have h12 : Submodule.mkQ (gammaRelSubmodule ℳ) (f₁ + f₂, 0) =
            Submodule.mkQ (gammaRelSubmodule ℳ) (f₁, 0) +
              Submodule.mkQ (gammaRelSubmodule ℳ) (f₂, 0) := by
          rw [← map_add, Prod.mk_add_mk, add_zero]
        rw [h12, map_add]
        exact add_mem hf₁ hf₂
      | single m₀ r =>
        have hsm : Submodule.mkQ (gammaRelSubmodule ℳ) (Finsupp.single m₀ r, 0) =
            r • gammaZero ℳ m₀ := by
          rw [gammaZero_def, ← map_smul]; congr 1; ext <;> simp
        rw [hsm, map_smul, gammaLift_gammaZero]
        exact (𝒩 0).smul_mem r (h.1 m₀)
    · have hu1 : u = 0 := (Superalgebra.mem_purelyEvenGrading_one_iff R _).mp hu
      change gammaLift h (Submodule.mkQ (gammaRelSubmodule ℳ) (u, 0)) ∈ 𝒩 1
      rw [hu1]
      change gammaLift h (Submodule.mkQ (gammaRelSubmodule ℳ) 0) ∈ 𝒩 1
      rw [map_zero, map_zero]
      exact zero_mem _
  · rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
    · obtain ⟨w, rfl⟩ := ht
      have hmem : ∀ w : TensorProduct R M M,
          gammaLift h (Submodule.mkQ (gammaRelSubmodule ℳ) (0, tensorEvenProj ℳ ℳ w)) ∈ 𝒩 0 := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [tensorEvenProj, LinearMap.add_apply, TensorProduct.map_tmul]
          have hxy :
              Submodule.mkQ (gammaRelSubmodule ℳ)
                  (0, Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj ℳ 0 y +
                    Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj ℳ 1 y) =
                bGamma ℳ (Superalgebra.proj ℳ 0 x) (Superalgebra.proj ℳ 0 y) +
                  bGamma ℳ (Superalgebra.proj ℳ 1 x) (Superalgebra.proj ℳ 1 y) := by
            rw [bGamma_apply, bGamma_apply, ← map_add]
            congr 1; exact Prod.ext (zero_add _).symm rfl
          rw [hxy, map_add, gammaLift_bGamma, gammaLift_bGamma]
          exact add_mem
            (by simpa using h.2.1 (Superalgebra.proj_mem ℳ 0 x) (Superalgebra.proj_mem ℳ 0 y))
            (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
              h.2.1 (Superalgebra.proj_mem ℳ 1 x) (Superalgebra.proj_mem ℳ 1 y))
        | add w₁ w₂ hw₁ hw₂ =>
          have hmk :
              ((0 : ↥(ℳ 0) →₀ R), tensorEvenProj ℳ ℳ (w₁ + w₂)) =
                (0, tensorEvenProj ℳ ℳ w₁) + (0, tensorEvenProj ℳ ℳ w₂) := by
            rw [map_add, Prod.mk_add_mk, add_zero]
          rw [hmk, map_add, map_add]
          exact add_mem hw₁ hw₂
      exact hmem w
    · rw [tensorSuperGrading_one] at ht
      obtain ⟨w, rfl⟩ := ht
      have hmem : ∀ w : TensorProduct R M M,
          gammaLift h (Submodule.mkQ (gammaRelSubmodule ℳ) (0, tensorOddProj ℳ ℳ w)) ∈ 𝒩 1 := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [tensorOddProj, LinearMap.add_apply, TensorProduct.map_tmul]
          have hxy :
              Submodule.mkQ (gammaRelSubmodule ℳ)
                  (0, Superalgebra.proj ℳ 0 x ⊗ₜ[R] Superalgebra.proj ℳ 1 y +
                    Superalgebra.proj ℳ 1 x ⊗ₜ[R] Superalgebra.proj ℳ 0 y) =
                bGamma ℳ (Superalgebra.proj ℳ 0 x) (Superalgebra.proj ℳ 1 y) +
                  bGamma ℳ (Superalgebra.proj ℳ 1 x) (Superalgebra.proj ℳ 0 y) := by
            rw [bGamma_apply, bGamma_apply, ← map_add]
            congr 1; exact Prod.ext (zero_add _).symm rfl
          rw [hxy, map_add, gammaLift_bGamma, gammaLift_bGamma]
          exact add_mem
            (by simpa using h.2.1 (Superalgebra.proj_mem ℳ 0 x) (Superalgebra.proj_mem ℳ 1 y))
            (by simpa using h.2.1 (Superalgebra.proj_mem ℳ 1 x) (Superalgebra.proj_mem ℳ 0 y))
        | add w₁ w₂ hw₁ hw₂ =>
          have hmk :
              ((0 : ↥(ℳ 0) →₀ R), tensorOddProj ℳ ℳ (w₁ + w₂)) =
                (0, tensorOddProj ℳ ℳ w₁) + (0, tensorOddProj ℳ ℳ w₂) := by
            rw [map_add, Prod.mk_add_mk, add_zero]
          rw [hmk, map_add, map_add]
          exact add_mem hw₁ hw₂
      exact hmem w

/-- Uniqueness of the universal lift out of `Gamma ℳ`. -/
theorem gammaLift_unique {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {γ₀ : ↥(ℳ 0) → N} {b : M →ₗ[R] M →ₗ[R] N} (h : IsSuperQuadraticPair ℳ 𝒩 γ₀ b)
    (L : Gamma ℳ →ₗ[R] N) (hγ : ∀ m₀ : ↥(ℳ 0), L (gammaZero ℳ m₀) = γ₀ m₀)
    (hb : ∀ m m' : M, L (bGamma ℳ m m') = b m m') :
    L = gammaLift h :=
  gamma_hom_ext ℳ (fun m₀ ↦ by rw [hγ, gammaLift_gammaZero])
    (fun m m' ↦ by rw [hb, gammaLift_bGamma])

/-- Functorial pushforward `Gamma ℳ →ₗ[R] Gamma 𝒩` induced by an even homogeneous `R`-linear map
`f : M →ₗ[R] N`. -/
noncomputable def gammaMap {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0) : Gamma ℳ →ₗ[R] Gamma 𝒩 :=
  let f₀ : ↥(ℳ 0) →ₗ[R] ↥(𝒩 0) :=
    (f.comp (ℳ 0).subtype).codRestrict (𝒩 0) fun m₀ ↦ by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, add_zero] using hf.map_mem m₀.2
  gammaLift
    (ℳ := ℳ) (𝒩 := gammaGrading 𝒩)
    (γ₀ := fun m₀ ↦ gammaZero 𝒩 (f₀ m₀))
    (b := ((bGamma 𝒩).comp f).compl₂ f)
    ⟨fun m₀ ↦ gammaZero_mem_zero 𝒩 (f₀ m₀),
     fun _ _ _ _ hx hy ↦
       bGamma_mem_grading 𝒩 (by simpa using hf.map_mem hx) (by simpa using hf.map_mem hy),
     fun r m₀ ↦ by dsimp only; rw [map_smul, gammaZero_smul],
     fun m₀ m'₀ ↦ by
       dsimp only
       rw [map_add, gammaZero_add]
       change (gammaZero 𝒩 (f₀ m₀) + gammaZero 𝒩 (f₀ m'₀) + bGamma 𝒩 (f m₀) (f m'₀)) -
           gammaZero 𝒩 (f₀ m₀) - gammaZero 𝒩 (f₀ m'₀) = bGamma 𝒩 (f m₀) (f m'₀)
       abel,
     fun _ _ _ _ hx hy ↦ bGamma_comm_of_mem 𝒩
       (by simpa using hf.map_mem hx) (by simpa using hf.map_mem hy),
     fun _ hy ↦ bGamma_self_of_mem_one 𝒩 (by simpa using hf.map_mem hy)⟩

/-- `gammaMap hf` sends `gammaZero ℳ m₀` to `gammaZero 𝒩 ⟨f m₀, _⟩`. -/
@[simp, grind =]
theorem gammaMap_gammaZero {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0) (m₀ : ↥(ℳ 0)) :
    gammaMap hf (gammaZero ℳ m₀) =
      gammaZero 𝒩 ⟨f m₀, by simpa only [add_zero] using hf.map_mem m₀.2⟩ := by
  unfold gammaMap
  erw [gammaLift_gammaZero]
  rfl

/-- `gammaMap hf` sends `bGamma ℳ m m'` to `bGamma 𝒩 (f m) (f m')`. -/
@[simp, grind =]
theorem gammaMap_bGamma {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0) (m m' : M) :
    gammaMap hf (bGamma ℳ m m') = bGamma 𝒩 (f m) (f m') := by
  unfold gammaMap
  erw [gammaLift_bGamma]
  rfl

/-- `gammaMap hf` is an even homogeneous `R`-linear map from `gammaGrading ℳ` to
`gammaGrading 𝒩`. -/
theorem isHomogeneous_gammaMap {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0) :
    TauCeti.LinearMap.IsHomogeneous (gammaMap hf) (gammaGrading ℳ) (gammaGrading 𝒩) 0 := by
  unfold gammaMap
  exact isHomogeneous_gammaLift _

/-- Functoriality of `gammaMap` on the identity map. -/
@[simp, grind =]
theorem gammaMap_id {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] :
    gammaMap (TauCeti.LinearMap.isHomogeneous_id ℳ) = LinearMap.id :=
  gamma_hom_ext ℳ (fun _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Functoriality of `gammaMap` under composition of even homogeneous linear maps. -/
theorem gammaMap_comp {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N} {𝒫' : ZMod 2 → Submodule R P}
    [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition 𝒫']
    {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0)
    (hg : TauCeti.LinearMap.IsHomogeneous g 𝒩 𝒫' 0) :
    (gammaMap hg).comp (gammaMap hf) =
      gammaMap (show TauCeti.LinearMap.IsHomogeneous (g.comp f) ℳ 𝒫' 0 by
        simpa using hg.comp hf) :=
  gamma_hom_ext ℳ (fun _ ↦ by simp) (fun _ _ ↦ by simp)

/-- A surjective even homogeneous linear map induces a surjective map on `Gamma`. -/
theorem gammaMap_surjective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℳ 𝒩 0) (hsurj : Function.Surjective f) :
    Function.Surjective (gammaMap hf) := by
  intro y
  obtain ⟨⟨u, t⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hsplit : Submodule.Quotient.mk (p := gammaRelSubmodule 𝒩) (u, t) =
      Submodule.mkQ (gammaRelSubmodule 𝒩) (u, 0) +
        Submodule.mkQ (gammaRelSubmodule 𝒩) (0, t) := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_add]
    congr 1; ext <;> simp
  rw [hsplit]
  clear hsplit
  have hu : ∃ z₁ : Gamma ℳ, gammaMap hf z₁ = Submodule.mkQ (gammaRelSubmodule 𝒩) (u, 0) := by
    induction u using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      change gammaMap hf 0 = Submodule.mkQ (gammaRelSubmodule 𝒩) 0
      rw [map_zero, map_zero]
    | add f₁ f₂ hf₁ hf₂ =>
      obtain ⟨z₁, hz₁⟩ := hf₁; obtain ⟨z₂, hz₂⟩ := hf₂
      refine ⟨z₁ + z₂, ?_⟩
      rw [map_add, hz₁, hz₂, ← map_add, Prod.mk_add_mk, add_zero]
    | single n₀ r =>
      obtain ⟨m, hm⟩ := hsurj (n₀ : N)
      have hm₀ : f (Superalgebra.proj ℳ 0 m) = (n₀ : N) := by
        have hsum : f (Superalgebra.proj ℳ 0 m) + f (Superalgebra.proj ℳ 1 m) = (n₀ : N) := by
          rw [← map_add, Superalgebra.proj_zero_add_proj_one, hm]
        have hp := congrArg (Superalgebra.proj 𝒩 0) hsum
        rw [map_add,
          Superalgebra.proj_of_mem_same 𝒩
            (by simpa using hf.map_mem (Superalgebra.proj_mem ℳ 0 m)),
          Superalgebra.proj_of_mem_ne 𝒩
            (by simpa using hf.map_mem (Superalgebra.proj_mem ℳ 1 m)) (by decide),
          add_zero, Superalgebra.proj_of_mem_same 𝒩 n₀.2] at hp
        exact hp
      refine ⟨r • gammaZero ℳ ⟨Superalgebra.proj ℳ 0 m, Superalgebra.proj_mem ℳ 0 m⟩, ?_⟩
      rw [map_smul, gammaMap_gammaZero]
      have hsub :
          (⟨f (Superalgebra.proj ℳ 0 m),
            by simpa using hf.map_mem (Superalgebra.proj_mem ℳ 0 m)⟩ : ↥(𝒩 0)) = n₀ :=
        Subtype.ext hm₀
      rw [hsub, gammaZero_def, ← map_smul]; congr 1; ext <;> simp
  have ht : ∃ z₂ : Gamma ℳ, gammaMap hf z₂ = Submodule.mkQ (gammaRelSubmodule 𝒩) (0, t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x' y' =>
      obtain ⟨x, rfl⟩ := hsurj x'; obtain ⟨y, rfl⟩ := hsurj y'
      exact ⟨bGamma ℳ x y, gammaMap_bGamma hf x y⟩
    | add t₁ t₂ ht₁ ht₂ =>
      obtain ⟨z₁, hz₁⟩ := ht₁; obtain ⟨z₂, hz₂⟩ := ht₂
      have hmk : ((0 : ↥(𝒩 0) →₀ R), t₁ + t₂) = (0, t₁) + (0, t₂) := by
        rw [Prod.mk_add_mk, add_zero]
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, ← map_add, hmk]⟩
  obtain ⟨z₁, hz₁⟩ := hu; obtain ⟨z₂, hz₂⟩ := ht
  exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩

lemma isHomogeneous_symm_of_equiv {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (e : M ≃ₗ[R] N) (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) :
    TauCeti.LinearMap.IsHomogeneous e.symm.toLinearMap 𝒩 ℳ 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i y hy
  rw [add_zero]
  have hsum : e (Superalgebra.proj ℳ 0 (e.symm y)) + e (Superalgebra.proj ℳ 1 (e.symm y)) = y := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one, e.apply_symm_apply]
  have h0 : e (Superalgebra.proj ℳ 0 (e.symm y)) ∈ 𝒩 0 := by
    simpa using he.map_mem (Superalgebra.proj_mem ℳ 0 (e.symm y))
  have h1 : e (Superalgebra.proj ℳ 1 (e.symm y)) ∈ 𝒩 1 := by
    simpa using he.map_mem (Superalgebra.proj_mem ℳ 1 (e.symm y))
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hp := congrArg (Superalgebra.proj 𝒩 1) hsum
    rw [map_add, Superalgebra.proj_of_mem_ne 𝒩 h0 (by decide),
      Superalgebra.proj_of_mem_same 𝒩 h1, zero_add,
      Superalgebra.proj_of_mem_ne 𝒩 hy (by decide)] at hp
    have hvan : Superalgebra.proj ℳ 1 (e.symm y) = 0 := e.injective (by rw [hp, map_zero])
    change e.symm y ∈ ℳ 0
    rw [← Superalgebra.proj_zero_add_proj_one ℳ (e.symm y), hvan, add_zero]
    exact Superalgebra.proj_mem ℳ 0 _
  · have hp := congrArg (Superalgebra.proj 𝒩 0) hsum
    rw [map_add, Superalgebra.proj_of_mem_same 𝒩 h0,
      Superalgebra.proj_of_mem_ne 𝒩 h1 (by decide), add_zero,
      Superalgebra.proj_of_mem_ne 𝒩 hy (by decide)] at hp
    have hvan : Superalgebra.proj ℳ 0 (e.symm y) = 0 := e.injective (by rw [hp, map_zero])
    change e.symm y ∈ ℳ 1
    rw [← Superalgebra.proj_zero_add_proj_one ℳ (e.symm y), hvan, zero_add]
    exact Superalgebra.proj_mem ℳ 1 _

/-- Functorial `R`-linear equivalence `Gamma ℳ ≃ₗ[R] Gamma 𝒩` induced by an even homogeneous
`R`-linear equivalence `e : M ≃ₗ[R] N`. -/
noncomputable def gammaMapEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] (e : M ≃ₗ[R] N)
    (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) :
    Gamma ℳ ≃ₗ[R] Gamma 𝒩 :=
  LinearEquiv.ofLinearMap (gammaMap he) (gammaMap (isHomogeneous_symm_of_equiv e he))
    (gamma_hom_ext 𝒩
      (fun n₀ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, gammaMap_gammaZero]
        congr 1; exact Subtype.ext (e.apply_symm_apply _))
      (fun x y ↦ by simp))
    (gamma_hom_ext ℳ
      (fun m₀ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, gammaMap_gammaZero]
        congr 1; exact Subtype.ext (e.symm_apply_apply _))
      (fun x y ↦ by simp))

/-- Pointwise evaluation of `gammaMapEquiv e he` as `gammaMap he`. -/
@[simp, grind =]
theorem gammaMapEquiv_apply {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] (e : M ≃ₗ[R] N)
    (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) (z : Gamma ℳ) :
    gammaMapEquiv e he z = gammaMap he z := rfl

/-- Pointwise evaluation of `(gammaMapEquiv e he).symm`. -/
@[simp, grind =]
theorem gammaMapEquiv_symm_apply {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] (e : M ≃ₗ[R] N)
    (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) (w : Gamma 𝒩) :
    (gammaMapEquiv e he).symm w = gammaMap (isHomogeneous_symm_of_equiv e he) w := rfl

/-- `gammaMapEquiv e he` preserves the `ZMod 2`-gradings `gammaGrading ℳ` and `gammaGrading 𝒩`. -/
theorem mem_gammaGrading_gammaMapEquiv_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (e : M ≃ₗ[R] N) (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap ℳ 𝒩 0) (i : ZMod 2)
    (z : Gamma ℳ) :
    gammaMapEquiv e he z ∈ gammaGrading 𝒩 i ↔ z ∈ gammaGrading ℳ i :=
  ⟨fun hz ↦ by
      have hsymm := (isHomogeneous_gammaMap (isHomogeneous_symm_of_equiv e he)).map_mem hz
      rw [add_zero] at hsymm
      change gammaMap (isHomogeneous_symm_of_equiv e he) (gammaMapEquiv e he z) ∈ gammaGrading ℳ i
        at hsymm
      rwa [← gammaMapEquiv_symm_apply e he, (gammaMapEquiv e he).symm_apply_apply] at hsymm,
   fun hz ↦ by simpa [add_zero] using (isHomogeneous_gammaMap he).map_mem hz⟩

end QuadraticAndUniversal

end Papers.arxiv_2209_09514
