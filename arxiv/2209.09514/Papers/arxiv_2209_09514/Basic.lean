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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Foundational Theory of Lie Superalgebras, Quotients, Nilpotency, and Abelian Models

This module formalizes the foundational definitions, constructions, and auxiliary results on
superspaces and Lie superalgebras from Section 2 of Padhan, Hasan, and Pradhan, *On the dimension
of non-abelian tensor square of Lie superalgebras* (`arXiv:2209.09514v1`), in Lean with standard
axioms: product and quotient superspace gradings, superdimension `(m | n)` and graded rank-nullity,
even/odd Lie algebra and module structures when `2` is invertible, abelianity, Lie superalgebra
homomorphisms and equivalences, graded ideals, quotients, abelianizations, direct products, the
lower central series, nilpotent structure theorems, and the canonical abelian models `A(m | n)`.

## Main declarations

- `Papers.arxiv_2209_09514.prodSuperGrading`, `Papers.arxiv_2209_09514.quotGrading`,
  `Papers.arxiv_2209_09514.HasSuperdim`: product/quotient gradings and superdimension `(m | n)`.
- `Papers.arxiv_2209_09514.evenLieRing`, `Papers.arxiv_2209_09514.evenLieAlgebra`,
  `Papers.arxiv_2209_09514.oddLieRingModule`, `Papers.arxiv_2209_09514.oddLieModule`:
  even Lie algebra `L₀` and odd `L₀`-module `L₁` when `2` is invertible.
- `Papers.arxiv_2209_09514.IsAbelian`, `Papers.arxiv_2209_09514.Hom`,
  `Papers.arxiv_2209_09514.Equiv`: abelianity, homomorphisms, and isomorphisms.
- `Papers.arxiv_2209_09514.bracketSubmodule`, `Papers.arxiv_2209_09514.IsGradedIdeal`,
  `Papers.arxiv_2209_09514.quotLieSuperalgebra`, `Papers.arxiv_2209_09514.Abelianization`,
  `Papers.arxiv_2209_09514.instLieSuperalgebraProd`: graded ideals, quotients, abelianizations,
  and direct products.
- `Papers.arxiv_2209_09514.lowerCentralSeries`, `Papers.arxiv_2209_09514.IsNilpotent`,
  `Papers.arxiv_2209_09514.derived_inf_center_ne_bot_of_isNilpotent`,
  `Papers.arxiv_2209_09514.exists_one_dim_central_derived_ideal`,
  `Papers.arxiv_2209_09514.derivedSubmodule_le_center_of_finrank_eq_one`,
  `Papers.arxiv_2209_09514.derivedSubmodule_ne_top_of_isNilpotent`: nilpotent structure theory.
- `Papers.arxiv_2209_09514.AbelianModel`, `Papers.arxiv_2209_09514.abelianModelAddEquiv`,
  `Papers.arxiv_2209_09514.equivAbelianModelOfIsAbelian`: canonical `(m | n)`-dimensional
  abelian Lie superalgebras `A(m | n)` and classification by superdimension.

## Source correspondence

- Section 2 (`Preliminaries and Auxiliary Results`, lines 121–150) of
  `main.tex` (`arXiv:2209.09514v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma proj_map_eq {R₁ R₂ M N : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₂ N]
    (ℳ : ZMod 2 → Submodule R₁ M) (𝒩 : ZMod 2 → Submodule R₂ N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (g : M →+ N) (hg : ∀ i x, x ∈ ℳ i → g x ∈ 𝒩 i) (i : ZMod 2) (x : M) :
    Superalgebra.proj 𝒩 i (g x) = g (Superalgebra.proj ℳ i x) := by
  have hx : g (Superalgebra.proj ℳ 0 x) + g (Superalgebra.proj ℳ 1 x) = g x := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one]
  have h0 := hg 0 _ (Superalgebra.proj_mem ℳ 0 x)
  have h1 := hg 1 _ (Superalgebra.proj_mem ℳ 1 x)
  conv_lhs => rw [← hx]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add]

/-! ### Product and quotient superspace gradings -/

section ProdSuperGrading
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Componentwise `ZMod 2`-grading `i ↦ (ℳ i).prod (𝒩 i)` on `M × N`. -/
def prodSuperGrading (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (i : ZMod 2) : Submodule R (M × N) := (ℳ i).prod (𝒩 i)
theorem prodSuperGrading_def (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (i : ZMod 2) : prodSuperGrading ℳ 𝒩 i = (ℳ i).prod (𝒩 i) := rfl
@[simp, grind =] theorem mem_prodSuperGrading_iff {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {i : ZMod 2} {x : M × N} :
    x ∈ prodSuperGrading ℳ 𝒩 i ↔ x.1 ∈ ℳ i ∧ x.2 ∈ 𝒩 i := Submodule.mem_prod

/-- Computable internal `ZMod 2`-decomposition on `M × N` from decompositions of `ℳ` and `𝒩`. -/
instance instDecompositionProdSuperGrading (ℳ : ZMod 2 → Submodule R M)
    (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] :
    DirectSum.Decomposition (prodSuperGrading ℳ 𝒩) :=
  let p (i : ZMod 2) : (M × N) →ₗ[R] ↥(prodSuperGrading ℳ 𝒩 i) :=
    ((Superalgebra.proj ℳ i).prodMap (Superalgebra.proj 𝒩 i)).codRestrict
      (prodSuperGrading ℳ 𝒩 i) fun x ↦
        ⟨Superalgebra.proj_mem ℳ i x.1, Superalgebra.proj_mem 𝒩 i x.2⟩
  DirectSum.Decomposition.ofLinearMap (prodSuperGrading ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodSuperGrading ℳ 𝒩 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodSuperGrading ℳ 𝒩 i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact Prod.ext (Superalgebra.proj_zero_add_proj_one ℳ x.1)
        (Superalgebra.proj_zero_add_proj_one 𝒩 x.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases mem_prodSuperGrading_iff.mp y.2 with ⟨hy1, hy2⟩
      · rw [show p 0 y = y from Subtype.ext (Prod.ext (Superalgebra.proj_of_mem_same ℳ hy1)
            (Superalgebra.proj_of_mem_same 𝒩 hy2)),
          show p 1 y = 0 from Subtype.ext (Prod.ext
            (Superalgebra.proj_of_mem_ne ℳ hy1 (by decide))
            (Superalgebra.proj_of_mem_ne 𝒩 hy2 (by decide))), map_zero, add_zero]
      · rw [show p 0 y = 0 from Subtype.ext (Prod.ext
            (Superalgebra.proj_of_mem_ne ℳ hy1 (by decide))
            (Superalgebra.proj_of_mem_ne 𝒩 hy2 (by decide))),
          show p 1 y = y from Subtype.ext (Prod.ext (Superalgebra.proj_of_mem_same ℳ hy1)
            (Superalgebra.proj_of_mem_same 𝒩 hy2)), map_zero, zero_add])

@[simp, grind =] theorem proj_prodSuperGrading (ℳ : ZMod 2 → Submodule R M)
    (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (i : ZMod 2) (x : M × N) :
    Superalgebra.proj (prodSuperGrading ℳ 𝒩) i x =
      (Superalgebra.proj ℳ i x.1, Superalgebra.proj 𝒩 i x.2) := by
  have h1 := proj_map_eq ℳ (prodSuperGrading ℳ 𝒩) (AddMonoidHom.inl M N)
    (fun j a ha ↦ ⟨ha, zero_mem _⟩) i x.1
  have h2 := proj_map_eq 𝒩 (prodSuperGrading ℳ 𝒩) (AddMonoidHom.inr M N)
    (fun j b hb ↦ ⟨zero_mem _, hb⟩) i x.2
  have hx : (x.1, (0 : N)) + ((0 : M), x.2) = x := Prod.ext (add_zero x.1) (zero_add x.2)
  conv_lhs => rw [← hx, map_add]
  exact (congrArg₂ (· + ·) h1 h2).trans (Prod.ext (add_zero _) (zero_add _))

/-- Canonical `R`-linear equivalence `↥(prodSuperGrading ℳ 𝒩 i) ≃ₗ[R] ↥(ℳ i) × ↥(𝒩 i)`. -/
def prodSuperGradingPieceEquiv (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (i : ZMod 2) : ↥(prodSuperGrading ℳ 𝒩 i) ≃ₗ[R] ↥(ℳ i) × ↥(𝒩 i) :=
  { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩), map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem prodSuperGradingPieceEquiv_apply (ℳ : ZMod 2 → Submodule R M)
    (𝒩 : ZMod 2 → Submodule R N) (i : ZMod 2) (x : ↥(prodSuperGrading ℳ 𝒩 i)) :
    prodSuperGradingPieceEquiv ℳ 𝒩 i x = (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩) := rfl
@[simp, grind =] theorem prodSuperGradingPieceEquiv_symm_apply (ℳ : ZMod 2 → Submodule R M)
    (𝒩 : ZMod 2 → Submodule R N) (i : ZMod 2) (y : ↥(ℳ i) × ↥(𝒩 i)) :
    (prodSuperGradingPieceEquiv ℳ 𝒩 i).symm y = ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩ := rfl

end ProdSuperGrading

section QuotGrading
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Induced `ZMod 2`-grading `i ↦ (ℳ i).map I.mkQ` on a quotient module `M ⧸ I`. -/
def quotGrading (ℳ : ZMod 2 → Submodule R M) (I : Submodule R M)
    (i : ZMod 2) : Submodule R (M ⧸ I) := (ℳ i).map I.mkQ
theorem quotGrading_def (ℳ : ZMod 2 → Submodule R M) (I : Submodule R M) (i : ZMod 2) :
    quotGrading ℳ I i = (ℳ i).map I.mkQ := rfl
@[simp, grind =] theorem mem_quotGrading_iff {ℳ : ZMod 2 → Submodule R M} {I : Submodule R M}
    {i : ZMod 2} {q : M ⧸ I} : q ∈ quotGrading ℳ I i ↔ ∃ x ∈ ℳ i, I.mkQ x = q := Submodule.mem_map

/-- Quotient image of a homogeneous element of `ℳ i` belongs to `quotGrading ℳ I i`. -/
theorem mkQ_mem_quotGrading {ℳ : ZMod 2 → Submodule R M} (I : Submodule R M) {i : ZMod 2}
    {x : M} (hx : x ∈ ℳ i) : I.mkQ x ∈ quotGrading ℳ I i := Submodule.mem_map_of_mem hx

/-- Computable internal `ZMod 2`-decomposition on `M ⧸ I` for a graded submodule `I`. -/
@[instance_reducible] def decompositionQuotGrading (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] {I : Submodule R M} (hI : Superalgebra.IsGradedSubmodule ℳ I) :
    DirectSum.Decomposition (quotGrading ℳ I) :=
  let qProj (i : ZMod 2) : (M ⧸ I) →ₗ[R] M ⧸ I :=
    I.liftQ (I.mkQ.comp (Superalgebra.proj ℳ i)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact hI i x hx
  let p (i : ZMod 2) : (M ⧸ I) →ₗ[R] ↥(quotGrading ℳ I i) :=
    (qProj i).codRestrict (quotGrading ℳ I i) fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | _ x => exact ⟨Superalgebra.proj ℳ i x, Superalgebra.proj_mem ℳ i x, rfl⟩
  DirectSum.Decomposition.ofLinearMap (quotGrading ℳ I)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℳ I i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℳ I i)) 1).comp (p 1))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        simp only [p, qProj, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, Submodule.liftQ_apply,
          LinearMap.id_apply]
        rw [← map_add, Superalgebra.proj_zero_add_proj_one, Submodule.mkQ_apply])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases y.2 with ⟨x, hx, hxy⟩
      have hsame : p i y = y := Subtype.ext <| by
        change qProj i (y : M ⧸ I) = (y : M ⧸ I)
        rw [← hxy, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          Superalgebra.proj_of_mem_same ℳ hx, Submodule.mkQ_apply]
      have hne : ∀ j, i ≠ j → p j y = 0 := fun j hij ↦ Subtype.ext <| by
        change qProj j (y : M ⧸ I) = 0
        rw [← hxy, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          Superalgebra.proj_of_mem_ne ℳ hx hij, map_zero]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · rw [hsame, hne 1 (by decide), map_zero, add_zero]
      · rw [hne 0 (by decide), hsame, map_zero, zero_add])

@[grind =] theorem proj_quotGrading_mkQ (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] {I : Submodule R M} [DirectSum.Decomposition (quotGrading ℳ I)]
    (i : ZMod 2) (x : M) :
    Superalgebra.proj (quotGrading ℳ I) i (I.mkQ x) = I.mkQ (Superalgebra.proj ℳ i x) :=
  proj_map_eq ℳ (quotGrading ℳ I) I.mkQ.toAddMonoidHom
    (fun _ _ hx ↦ mkQ_mem_quotGrading I hx) i x

/-- Canonical `R`-linear equivalence `↥(quotGrading ℳ I i) ≃ₗ[R] ↥(ℳ i) ⧸ (I.comap (ℳ i).subtype)`
for a graded submodule `I`. -/
def quotGradingPieceEquiv (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    {I : Submodule R M} (hI : Superalgebra.IsGradedSubmodule ℳ I) (i : ZMod 2) :
    ↥(quotGrading ℳ I i) ≃ₗ[R] ↥(ℳ i) ⧸ (I.comap (ℳ i).subtype) :=
  let Ii : Submodule R ↥(ℳ i) := I.comap (ℳ i).subtype
  let fwdQuot : (M ⧸ I) →ₗ[R] ↥(ℳ i) ⧸ Ii :=
    I.liftQ (Ii.mkQ.comp ((Superalgebra.proj ℳ i).codRestrict (ℳ i) (Superalgebra.proj_mem ℳ i)))
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        change Ii.mkQ ⟨Superalgebra.proj ℳ i x, Superalgebra.proj_mem ℳ i x⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact hI i x hx
  let fwd : ↥(quotGrading ℳ I i) →ₗ[R] ↥(ℳ i) ⧸ Ii := fwdQuot.comp (quotGrading ℳ I i).subtype
  let bwdPre : ↥(ℳ i) →ₗ[R] ↥(quotGrading ℳ I i) :=
    (I.mkQ.comp (ℳ i).subtype).codRestrict (quotGrading ℳ I i) fun x ↦ mkQ_mem_quotGrading I x.2
  let bwd : (↥(ℳ i) ⧸ Ii) →ₗ[R] ↥(quotGrading ℳ I i) :=
    Ii.liftQ bwdPre fun x hx ↦ by
      rw [LinearMap.mem_ker]; apply Subtype.ext; change I.mkQ (x : M) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.mem_comap.mp hx
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change fwdQuot (Submodule.Quotient.mk (x : M)) = Submodule.Quotient.mk x
        rw [Submodule.liftQ_apply]
        change Ii.mkQ ⟨Superalgebra.proj ℳ i (x : M), Superalgebra.proj_mem ℳ i (x : M)⟩ =
          Submodule.Quotient.mk x
        rw [Submodule.mkQ_apply]; congr 1
        exact Subtype.ext (Superalgebra.proj_of_mem_same ℳ x.2))
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      rcases y.2 with ⟨x, hx, hxy⟩
      have hfy : fwd y = Submodule.Quotient.mk ⟨x, hx⟩ := by
        change fwdQuot (y : M ⧸ I) = Submodule.Quotient.mk ⟨x, hx⟩
        rw [← hxy, Submodule.mkQ_apply, Submodule.liftQ_apply]
        change Ii.mkQ ⟨Superalgebra.proj ℳ i x, Superalgebra.proj_mem ℳ i x⟩ =
          Submodule.Quotient.mk ⟨x, hx⟩
        rw [Submodule.mkQ_apply]; congr 1
        exact Subtype.ext (Superalgebra.proj_of_mem_same ℳ hx)
      change (bwd (fwd y) : M ⧸ I) = (y : M ⧸ I)
      rw [hfy, show bwd (Submodule.Quotient.mk ⟨x, hx⟩) = bwdPre ⟨x, hx⟩ from
        Submodule.liftQ_apply Ii bwdPre ⟨x, hx⟩]; exact hxy)

/-- Canonical `R`-linear equivalence identifying `Superalgebra.subGrading ℳ S i` with
`S.comap (ℳ i).subtype`. -/
def subGradingPieceEquiv (ℳ : ZMod 2 → Submodule R M) (S : Submodule R M) (i : ZMod 2) :
    ↥(Superalgebra.subGrading ℳ S i) ≃ₗ[R] ↥(S.comap (ℳ i).subtype) :=
  { toFun := fun x ↦ ⟨⟨(x.1 : M), x.2⟩, x.1.2⟩, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, invFun := fun y ↦ ⟨⟨(y.1 : M), y.2⟩, y.1.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end QuotGrading

/-! ### Superdimension and graded rank-nullity -/

section Superdim
variable (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- A finite-dimensional `F`-superspace `(M, ℳ)` has superdimension `(m | n)` if `finrank (ℳ 0) = m`
and `finrank (ℳ 1) = n`. -/
def HasSuperdim (ℳ : ZMod 2 → Submodule F M) (m n : ℕ) : Prop :=
  Module.finrank F ↥(ℳ 0) = m ∧ Module.finrank F ↥(ℳ 1) = n
theorem hasSuperdim_def (ℳ : ZMod 2 → Submodule F M) (m n : ℕ) :
    HasSuperdim F ℳ m n = (Module.finrank F ↥(ℳ 0) = m ∧ Module.finrank F ↥(ℳ 1) = n) := rfl
/-- Every finite-dimensional `F`-superspace has superdimension `(finrank (ℳ 0) | finrank (ℳ 1))`. -/
theorem hasSuperdim_finrank (ℳ : ZMod 2 → Submodule F M) :
    HasSuperdim F ℳ (Module.finrank F ↥(ℳ 0)) (Module.finrank F ↥(ℳ 1)) := ⟨rfl, rfl⟩

variable {F}

@[simp, grind =] theorem hasSuperdim_iff {ℳ : ZMod 2 → Submodule F M} {m n : ℕ} :
    HasSuperdim F ℳ m n ↔ Module.finrank F ↥(ℳ 0) = m ∧ Module.finrank F ↥(ℳ 1) = n := Iff.rfl

variable [FiniteDimensional F M]

/-- If `(M, ℳ)` has superdimension `(m | n)`, then `finrank F M = m + n`. -/
theorem HasSuperdim.finrank_eq {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ]
    {m n : ℕ} (h : HasSuperdim F ℳ m n) : Module.finrank F M = m + n := by
  rw [← (Submodule.prodEquivOfIsCompl (ℳ 0) (ℳ 1) (Superalgebra.isCompl ℳ)).finrank_eq,
    Module.finrank_prod, h.1, h.2]

/-- Superdimension is additive under `prodSuperGrading`. -/
theorem HasSuperdim.prod {N : Type*} [AddCommGroup N] [Module F N] [FiniteDimensional F N]
    {ℳ : ZMod 2 → Submodule F M} {𝒩 : ZMod 2 → Submodule F N} {m₁ n₁ m₂ n₂ : ℕ}
    (hM : HasSuperdim F ℳ m₁ n₁) (hN : HasSuperdim F 𝒩 m₂ n₂) :
    HasSuperdim F (prodSuperGrading ℳ 𝒩) (m₁ + m₂) (n₁ + n₂) :=
  ⟨by rw [(prodSuperGradingPieceEquiv ℳ 𝒩 0).finrank_eq, Module.finrank_prod, hM.1, hN.1],
   by rw [(prodSuperGradingPieceEquiv ℳ 𝒩 1).finrank_eq, Module.finrank_prod, hM.2, hN.2]⟩

/-- Homogeneous rank-nullity for a graded submodule `S` in parity `i : ZMod 2`. -/
theorem finrank_subGrading_add_finrank_quotGrading (ℳ : ZMod 2 → Submodule F M)
    [DirectSum.Decomposition ℳ] {S : Submodule F M} (hS : Superalgebra.IsGradedSubmodule ℳ S)
    (i : ZMod 2) : Module.finrank F ↥(Superalgebra.subGrading ℳ S i) +
      Module.finrank F ↥(quotGrading ℳ S i) = Module.finrank F ↥(ℳ i) := by
  rw [(subGradingPieceEquiv ℳ S i).finrank_eq, (quotGradingPieceEquiv ℳ hS i).finrank_eq, add_comm]
  exact Submodule.finrank_quotient_add_finrank (S.comap (ℳ i).subtype)

/-- Graded rank-nullity relating the superdimensions of `(M, ℳ)`, `S`, and `M ⧸ S`. -/
theorem HasSuperdim.rank_nullity {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ]
    {S : Submodule F M} (hS : Superalgebra.IsGradedSubmodule ℳ S) {m n m_I n_I m_Q n_Q : ℕ}
    (hM : HasSuperdim F ℳ m n) (hSub : HasSuperdim F (Superalgebra.subGrading ℳ S) m_I n_I)
    (hQuot : HasSuperdim F (quotGrading ℳ S) m_Q n_Q) : m = m_I + m_Q ∧ n = n_I + n_Q := by
  have h0 := finrank_subGrading_add_finrank_quotGrading ℳ hS 0
  have h1 := finrank_subGrading_add_finrank_quotGrading ℳ hS 1
  rw [hSub.1, hQuot.1, hM.1] at h0; rw [hSub.2, hQuot.2, hM.2] at h1; exact ⟨h0.symm, h1.symm⟩

/-- Superdimension of `M ⧸ S` for a graded submodule `S` of superdimension `(m_I | n_I)`. -/
theorem HasSuperdim.quot {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ]
    {S : Submodule F M} (hS : Superalgebra.IsGradedSubmodule ℳ S) {m n m_I n_I : ℕ}
    (hM : HasSuperdim F ℳ m n) (hSub : HasSuperdim F (Superalgebra.subGrading ℳ S) m_I n_I) :
    HasSuperdim F (quotGrading ℳ S) (m - m_I) (n - n_I) ∧ m_I ≤ m ∧ n_I ≤ n := by
  have h0 := finrank_subGrading_add_finrank_quotGrading ℳ hS 0
  have h1 := finrank_subGrading_add_finrank_quotGrading ℳ hS 1
  rw [hSub.1, hM.1] at h0; rw [hSub.2, hM.2] at h1
  refine ⟨⟨?_, ?_⟩, Nat.le.intro h0, Nat.le.intro h1⟩ <;> omega

end Superdim

/-! ### Even Lie algebra, odd Lie module, abelianity, homomorphisms, and equivalences -/

section EvenOddLieStructure
variable {R L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Canonical `LieRing` structure on `↥(ℒ 0)` when `2` is invertible in `R`. -/
@[instance_reducible] def evenLieRing : LieRing ↥(ℒ 0) where
  bracket x y := ⟨LieSuperalgebra.bracket ℒ x.1 y.1,
    by simpa using LieSuperalgebra.bracket_mem_grading x.2 y.2⟩
  add_lie _ _ _ := Subtype.ext <| by simp
  lie_add _ _ _ := Subtype.ext <| by simp
  lie_self x := Subtype.ext (LieSuperalgebra.bracket_self_eq_zero_of_mem_zero ℒ x.2)
  leibniz_lie x y z := Subtype.ext <| by
    simpa [Superalgebra.koszulSign_zero_left] using LieSuperalgebra.bracket_jacobi z.1 x.2 y.2

/-- Canonical `LieAlgebra R` structure on `↥(ℒ 0)` when `2` is invertible in `R`. -/
@[instance_reducible] def evenLieAlgebra : let _ := evenLieRing ℒ; LieAlgebra R ↥(ℒ 0) :=
  let _ := evenLieRing ℒ
  { lie_smul := fun t x y ↦ Subtype.ext (map_smul (LieSuperalgebra.bracket ℒ x.1) t y.1) }

/-- Canonical `LieRingModule` structure on `↥(ℒ 1)` over `↥(ℒ 0)` when `2` is invertible in `R`. -/
@[instance_reducible] def oddLieRingModule : let _ := evenLieRing ℒ; LieRingModule ↥(ℒ 0) ↥(ℒ 1) :=
  let _ := evenLieRing ℒ
  { bracket := fun x m ↦ ⟨LieSuperalgebra.bracket ℒ x.1 m.1,
      by simpa using LieSuperalgebra.bracket_mem_grading x.2 m.2⟩
    add_lie := fun _ _ _ ↦ Subtype.ext <| by simp
    lie_add := fun _ _ _ ↦ Subtype.ext <| by simp
    leibniz_lie := fun x y m ↦ Subtype.ext <| by
      change LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ y.1 m.1) =
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) m.1 +
          LieSuperalgebra.bracket ℒ y.1 (LieSuperalgebra.bracket ℒ x.1 m.1)
      simpa [Superalgebra.koszulSign_zero_left] using LieSuperalgebra.bracket_jacobi m.1 x.2 y.2 }

/-- Canonical `LieModule R` structure on `↥(ℒ 1)` over `↥(ℒ 0)` when `2` is invertible in `R`. -/
theorem oddLieModule :
    let _ := evenLieRing ℒ; let _ := evenLieAlgebra ℒ; let _ := oddLieRingModule ℒ
    LieModule R ↥(ℒ 0) ↥(ℒ 1) :=
  let _ := evenLieRing ℒ; let _ := evenLieAlgebra ℒ; let _ := oddLieRingModule ℒ
  { smul_lie := fun t x m ↦ Subtype.ext <| by
      change LieSuperalgebra.bracket ℒ (t • x.1) m.1 = t • LieSuperalgebra.bracket ℒ x.1 m.1
      rw [map_smul, LinearMap.smul_apply]
    lie_smul := fun t x m ↦ Subtype.ext (map_smul (LieSuperalgebra.bracket ℒ x.1) t m.1) }

end EvenOddLieStructure

section Abelian
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A Lie superalgebra `(L, ℒ)` is abelian if `[x, y] = 0` for all `x, y : L`. -/
def IsAbelian : Prop := ∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0
theorem isAbelian_def : IsAbelian ℒ = (∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0) := rfl
@[simp, grind =] theorem isAbelian_iff :
    IsAbelian ℒ ↔ ∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0 := Iff.rfl
/-- A Lie superalgebra is abelian if and only if `[L, L] = ⊥`. -/
theorem isAbelian_iff_derivedSubmodule_eq_bot :
    IsAbelian ℒ ↔ LieSuperalgebra.derivedSubmodule ℒ = ⊥ := by
  rw [← le_bot_iff, LieSuperalgebra.derivedSubmodule_le_iff, isAbelian_iff]; simp
/-- A Lie superalgebra is abelian if and only if `Z(L) = ⊤`. -/
theorem isAbelian_iff_centerSubmodule_eq_top :
    IsAbelian ℒ ↔ LieSuperalgebra.centerSubmodule ℒ = ⊤ := by
  rw [eq_top_iff, isAbelian_iff]
  exact ⟨fun h x _ ↦ (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mpr (h x),
    fun h x y ↦ (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (h trivial) y⟩
/-- Every Lie superalgebra with trivial even part (`ℒ 0 = ⊥`) is abelian. -/
theorem isAbelian_of_even_eq_bot (h0 : ℒ 0 = ⊥) : IsAbelian ℒ := fun x y ↦ by
  have hp0 : ∀ z, Superalgebra.proj ℒ 0 z = 0 := fun z ↦ by
    have hmem : Superalgebra.proj ℒ 0 z ∈ ℒ 0 := Superalgebra.proj_mem ℒ 0 z
    rwa [h0, Submodule.mem_bot] at hmem
  rw [← Superalgebra.proj_zero_add_proj_one ℒ x, ← Superalgebra.proj_zero_add_proj_one ℒ y,
    hp0 x, hp0 y, zero_add, zero_add]
  have hmem : LieSuperalgebra.bracket ℒ (Superalgebra.proj ℒ 1 x) (Superalgebra.proj ℒ 1 y) ∈
      ℒ 0 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using LieSuperalgebra.bracket_mem_grading
      (Superalgebra.proj_mem ℒ 1 x) (Superalgebra.proj_mem ℒ 1 y)
  rwa [h0, Submodule.mem_bot] at hmem
end Abelian

section HomAndEquiv
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

/-- An even (degree-`0`) `R`-linear map preserving the Lie superbracket. -/
@[ext] structure Hom (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ] where
  /-- Underlying `R`-linear map. -/
  toLinearMap : L →ₗ[R] M
  /-- Degree-`0` homogeneity. -/
  isHomogeneous_zero : TauCeti.LinearMap.IsHomogeneous toLinearMap ℒ ℳ 0
  /-- Superbracket preservation. -/
  map_bracket' : ∀ x y : L, toLinearMap (LieSuperalgebra.bracket ℒ x y) =
    LieSuperalgebra.bracket ℳ (toLinearMap x) (toLinearMap y)

section HomAPI
variable {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]
/-- Coercion of `Hom ℒ ℳ` to functions. -/
instance instFunLikeHom : FunLike (Hom ℒ ℳ) L M :=
  { coe := fun f ↦ f.toLinearMap
    coe_injective := fun _ _ h ↦ Hom.ext (LinearMap.ext (congrFun h)) }
/-- `R`-linearity class instance for `Hom ℒ ℳ`. -/
instance instLinearMapClassHom : LinearMapClass (Hom ℒ ℳ) R L M :=
  { map_add := fun f ↦ f.toLinearMap.map_add, map_smulₛₗ := fun f ↦ f.toLinearMap.map_smul }
@[simp, grind =] theorem Hom.toLinearMap_apply (f : Hom ℒ ℳ) (x : L) : f.toLinearMap x = f x := rfl
@[simp, grind =] theorem Hom.map_bracket (f : Hom ℒ ℳ) (x y : L) :
    f (LieSuperalgebra.bracket ℒ x y) = LieSuperalgebra.bracket ℳ (f x) (f y) := f.map_bracket' x y
/-- Every Lie superalgebra homomorphism preserves each homogeneous piece `ℒ i → ℳ i`. -/
theorem Hom.map_mem (f : Hom ℒ ℳ) {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : f x ∈ ℳ i := by
  change f.toLinearMap x ∈ ℳ i; simpa only [add_zero] using f.isHomogeneous_zero.map_mem hx
@[simp, grind =] theorem Hom.proj_apply (f : Hom ℒ ℳ) (i : ZMod 2) (x : L) :
    Superalgebra.proj ℳ i (f x) = f (Superalgebra.proj ℒ i x) :=
  proj_map_eq ℒ ℳ f.toLinearMap.toAddMonoidHom (fun _ _ hx ↦ f.map_mem hx) i x

/-- Composition of Lie superalgebra homomorphisms. -/
def Hom.comp {N : Type*} [AddCommGroup N] [Module R N] {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition 𝒩] [LieSuperalgebra R 𝒩] (g : Hom ℳ 𝒩) (f : Hom ℒ ℳ) : Hom ℒ 𝒩 :=
  ⟨g.toLinearMap.comp f.toLinearMap,
    by simpa only [add_zero] using g.isHomogeneous_zero.comp f.isHomogeneous_zero,
    fun _ _ ↦ by simp⟩
@[simp, grind =] theorem Hom.comp_apply {N : Type*} [AddCommGroup N] [Module R N]
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition 𝒩] [LieSuperalgebra R 𝒩]
    (g : Hom ℳ 𝒩) (f : Hom ℒ ℳ) (x : L) : g.comp f x = g (f x) := rfl
/-- Zero instance on `Hom ℒ ℳ`. -/
instance instZeroHom : Zero (Hom ℒ ℳ) :=
  ⟨⟨0, TauCeti.LinearMap.isHomogeneous_zero ℒ ℳ 0, fun _ _ ↦ by simp⟩⟩
@[simp, grind =] theorem Hom.zero_apply (x : L) : (0 : Hom ℒ ℳ) x = 0 := rfl

/-- Kernel submodule of a Lie superalgebra homomorphism. -/
def Hom.ker (f : Hom ℒ ℳ) : Submodule R L := LinearMap.ker f.toLinearMap
@[simp, grind =] theorem Hom.mem_ker {f : Hom ℒ ℳ} {x : L} : x ∈ f.ker ↔ f x = 0 :=
  LinearMap.mem_ker
/-- Range submodule of a Lie superalgebra homomorphism. -/
def Hom.range (f : Hom ℒ ℳ) : Submodule R M := LinearMap.range f.toLinearMap
@[simp, grind =] theorem Hom.mem_range {f : Hom ℒ ℳ} {y : M} : y ∈ f.range ↔ ∃ x : L, f x = y :=
  LinearMap.mem_range

/-- Image of `[L, L]` under a Lie superalgebra homomorphism lies in `[M, M]`. -/
theorem Hom.map_derivedSubmodule_le (f : Hom ℒ ℳ) :
    (LieSuperalgebra.derivedSubmodule ℒ).map f.toLinearMap ≤
      LieSuperalgebra.derivedSubmodule ℳ := by
  rw [Submodule.map_le_iff_le_comap, LieSuperalgebra.derivedSubmodule_le_iff]
  intro x y; rw [Submodule.mem_comap, f.toLinearMap_apply, f.map_bracket]
  exact LieSuperalgebra.bracket_mem_derivedSubmodule ℳ (f x) (f y)

/-- A surjective Lie superalgebra homomorphism maps `[L, L]` onto `[M, M]`. -/
theorem Hom.map_derivedSubmodule_of_surjective {f : Hom ℒ ℳ} (hf : Function.Surjective f) :
    (LieSuperalgebra.derivedSubmodule ℒ).map f.toLinearMap =
      LieSuperalgebra.derivedSubmodule ℳ := by
  refine le_antisymm f.map_derivedSubmodule_le ((LieSuperalgebra.derivedSubmodule_le_iff ℳ).mpr ?_)
  intro u v; rcases hf u with ⟨x, rfl⟩; rcases hf v with ⟨y, rfl⟩
  exact ⟨LieSuperalgebra.bracket ℒ x y, LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y,
    f.map_bracket x y⟩

end HomAPI

/-- Identity Lie superalgebra homomorphism on `(L, ℒ)`. -/
def Hom.id (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    Hom ℒ ℒ := ⟨LinearMap.id, TauCeti.LinearMap.isHomogeneous_id ℒ, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem Hom.id_apply {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (x : L) : Hom.id ℒ x = x := rfl
/-- Zero Lie superalgebra homomorphism between `(L, ℒ)` and `(M, ℳ)`. -/
def Hom.zero (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ] : Hom ℒ ℳ := 0

/-- An even (degree-`0`) `R`-linear equivalence preserving the Lie superbracket. -/
@[ext] structure Equiv (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ] where
  /-- Underlying `R`-linear equivalence. -/
  toLinearEquiv : L ≃ₗ[R] M
  /-- Degree-`0` homogeneity. -/
  isHomogeneous_zero : TauCeti.LinearMap.IsHomogeneous toLinearEquiv.toLinearMap ℒ ℳ 0
  /-- Superbracket preservation. -/
  map_bracket' : ∀ x y : L,
    toLinearEquiv (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℳ (toLinearEquiv x) (toLinearEquiv y)

section EquivAPI
variable {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]

/-- Equivalence-like coercion for `Equiv ℒ ℳ`. -/
instance instEquivLikeEquiv : EquivLike (Equiv ℒ ℳ) L M where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := Equiv.ext (LinearEquiv.ext (congrFun h))
/-- `R`-linear equivalence class instance for `Equiv ℒ ℳ`. -/
instance instLinearEquivClassEquiv : LinearEquivClass (Equiv ℒ ℳ) R L M :=
  { map_add := fun e ↦ e.toLinearEquiv.map_add, map_smulₛₗ := fun e ↦ e.toLinearEquiv.map_smul }

/-- View `Equiv ℒ ℳ` as `Hom ℒ ℳ`. -/
def Equiv.toHom (e : Equiv ℒ ℳ) : Hom ℒ ℳ :=
  ⟨e.toLinearEquiv.toLinearMap, e.isHomogeneous_zero, e.map_bracket'⟩
@[simp, grind =] theorem Equiv.toLinearEquiv_apply (e : Equiv ℒ ℳ) (x : L) :
    e.toLinearEquiv x = e x := rfl
@[simp, grind =] theorem Equiv.toHom_apply (e : Equiv ℒ ℳ) (x : L) : e.toHom x = e x := rfl
@[simp, grind =] theorem Equiv.map_bracket (e : Equiv ℒ ℳ) (x y : L) :
    e (LieSuperalgebra.bracket ℒ x y) = LieSuperalgebra.bracket ℳ (e x) (e y) := e.map_bracket' x y
/-- Every Lie superalgebra isomorphism maps `ℒ i` into `ℳ i`. -/
theorem Equiv.map_mem (e : Equiv ℒ ℳ) {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : e x ∈ ℳ i :=
  e.toHom.map_mem hx
@[simp, grind =] theorem Equiv.proj_apply (e : Equiv ℒ ℳ) (i : ZMod 2) (x : L) :
    Superalgebra.proj ℳ i (e x) = e (Superalgebra.proj ℒ i x) := e.toHom.proj_apply i x

/-- Inverse of a Lie superalgebra isomorphism. -/
def Equiv.symm (e : Equiv ℒ ℳ) : Equiv ℳ ℒ where
  toLinearEquiv := e.toLinearEquiv.symm
  isHomogeneous_zero := TauCeti.LinearMap.isHomogeneous_def.mpr fun i y hy ↦ by
    rw [add_zero, Superalgebra.mem_iff_proj_eq_self]; apply EquivLike.injective e
    rw [← e.proj_apply, LinearEquiv.coe_toLinearMap, ← e.toLinearEquiv_apply,
      e.toLinearEquiv.apply_symm_apply, Superalgebra.proj_of_mem_same ℳ hy]
  map_bracket' x y := EquivLike.injective e <| by
    change e.toLinearEquiv (e.toLinearEquiv.symm (LieSuperalgebra.bracket ℳ x y)) =
      e (LieSuperalgebra.bracket ℒ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_bracket, ← e.toLinearEquiv_apply,
      e.toLinearEquiv.apply_symm_apply, ← e.toLinearEquiv_apply,
      e.toLinearEquiv.apply_symm_apply]
@[simp, grind =] theorem Equiv.symm_apply_apply (e : Equiv ℒ ℳ) (x : L) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem Equiv.apply_symm_apply (e : Equiv ℒ ℳ) (y : M) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of two Lie superalgebra isomorphisms. -/
def Equiv.trans {N : Type*} [AddCommGroup N] [Module R N] {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition 𝒩] [LieSuperalgebra R 𝒩]
    (e₁ : Equiv ℒ ℳ) (e₂ : Equiv ℳ 𝒩) : Equiv ℒ 𝒩 :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    by rw [LinearEquiv.coe_trans]; simpa [add_zero] using
      e₂.isHomogeneous_zero.comp e₁.isHomogeneous_zero,
    fun x y ↦ by
      change e₂ (e₁ (LieSuperalgebra.bracket ℒ x y)) =
        LieSuperalgebra.bracket 𝒩 (e₂ (e₁ x)) (e₂ (e₁ y))
      rw [e₁.map_bracket, e₂.map_bracket]⟩
@[simp, grind =] theorem Equiv.trans_apply {N : Type*} [AddCommGroup N] [Module R N]
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition 𝒩] [LieSuperalgebra R 𝒩]
    (e₁ : Equiv ℒ ℳ) (e₂ : Equiv ℳ 𝒩) (x : L) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Any bijective Lie superalgebra homomorphism upgrades to a Lie superalgebra isomorphism. -/
noncomputable def Equiv.ofBijective (f : Hom ℒ ℳ) (hf : Function.Bijective f) : Equiv ℒ ℳ :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.isHomogeneous_zero, f.map_bracket⟩
@[simp, grind =] theorem Equiv.ofBijective_apply (f : Hom ℒ ℳ) (hf : Function.Bijective f)
    (x : L) : Equiv.ofBijective f hf x = f x := rfl

/-- Restricted `R`-linear equivalence `↥(ℒ i) ≃ₗ[R] ↥(ℳ i)` on degree-`i` pieces. -/
def Equiv.pieceLinearEquiv (e : Equiv ℒ ℳ) (i : ZMod 2) : ↥(ℒ i) ≃ₗ[R] ↥(ℳ i) :=
  { toFun := fun x ↦ ⟨e x.1, e.map_mem x.2⟩
    map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1)
    invFun := fun y ↦ ⟨e.symm y.1, e.symm.map_mem y.2⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
@[simp, grind =] theorem Equiv.coe_pieceLinearEquiv_apply (e : Equiv ℒ ℳ) (i : ZMod 2)
    (x : ↥(ℒ i)) : (e.pieceLinearEquiv i x : M) = e x.1 := rfl

/-- Isomorphic Lie superalgebras have identical abelianity status. -/
theorem Equiv.isAbelian_iff (e : Equiv ℒ ℳ) : IsAbelian ℒ ↔ IsAbelian ℳ :=
  ⟨fun h u v ↦ by rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, ← e.map_bracket, h, map_zero],
   fun h x y ↦ EquivLike.injective e (by rw [e.map_bracket, h, map_zero])⟩
/-- A Lie superalgebra isomorphism maps `[L, L]` onto `[M, M]`. -/
theorem Equiv.map_derivedSubmodule (e : Equiv ℒ ℳ) :
    (LieSuperalgebra.derivedSubmodule ℒ).map e.toLinearEquiv.toLinearMap =
      LieSuperalgebra.derivedSubmodule ℳ :=
  e.toHom.map_derivedSubmodule_of_surjective (EquivLike.surjective e)
/-- Restricted `R`-linear equivalence `↥[L, L] ≃ₗ[R] ↥[M, M]` induced by `Equiv ℒ ℳ`. -/
def Equiv.derivedSubmodulePieceEquiv (e : Equiv ℒ ℳ) :
    ↥(LieSuperalgebra.derivedSubmodule ℒ) ≃ₗ[R] ↥(LieSuperalgebra.derivedSubmodule ℳ) :=
  e.toLinearEquiv.submoduleMap (LieSuperalgebra.derivedSubmodule ℒ) ≪≫ₗ
    LinearEquiv.ofEq _ _ e.map_derivedSubmodule
/-- A Lie superalgebra isomorphism maps `Z(L)` onto `Z(M)`. -/
theorem Equiv.map_centerSubmodule (e : Equiv ℒ ℳ) :
    (LieSuperalgebra.centerSubmodule ℒ).map e.toLinearEquiv.toLinearMap =
      LieSuperalgebra.centerSubmodule ℳ := by
  ext y; rw [Submodule.mem_map, LieSuperalgebra.mem_centerSubmodule_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mpr fun z ↦ ?_,
    e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩ w
    rw [← e.apply_symm_apply w, LinearEquiv.coe_toLinearMap, e.toLinearEquiv_apply,
      ← e.map_bracket, (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hx, map_zero]
  · apply EquivLike.injective e; rw [e.map_bracket, e.apply_symm_apply, hy (e z), map_zero]

end EquivAPI

/-- Identity Lie superalgebra isomorphism on `(L, ℒ)`. -/
def Equiv.refl (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    Equiv ℒ ℒ := ⟨LinearEquiv.refl R L, TauCeti.LinearMap.isHomogeneous_id ℒ, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem Equiv.refl_apply {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] (x : L) : Equiv.refl ℒ x = x := rfl

end HomAndEquiv

/-- Lie superalgebra isomorphisms preserve superdimension `(m | n)`. -/
theorem Equiv.hasSuperdim_iff {F L M : Type*} [Field F]
    [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M]
    {ℒ : ZMod 2 → Submodule F L} {ℳ : ZMod 2 → Submodule F M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra F ℒ] [LieSuperalgebra F ℳ] (e : Equiv ℒ ℳ) {m n : ℕ} :
    HasSuperdim F ℒ m n ↔ HasSuperdim F ℳ m n := by
  rw [hasSuperdim_def, hasSuperdim_def, (e.pieceLinearEquiv 0).finrank_eq,
    (e.pieceLinearEquiv 1).finrank_eq]

/-! ### Graded ideals, quotients, abelianization, and direct products -/

section IdealsAndQuotients
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The commutator submodule `[I, J]` spanned by all superbrackets `[x, y]` with `x ∈ I` and
`y ∈ J`. -/
def bracketSubmodule (I J : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, LieSuperalgebra.bracket ℒ x y = z}
theorem bracketSubmodule_def (I J : Submodule R L) :
    bracketSubmodule ℒ I J =
      Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, LieSuperalgebra.bracket ℒ x y = z} := rfl
@[simp, grind =] theorem bracketSubmodule_le_iff {I J T : Submodule R L} :
    bracketSubmodule ℒ I J ≤ T ↔ ∀ x ∈ I, ∀ y ∈ J, LieSuperalgebra.bracket ℒ x y ∈ T := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩
/-- Every superbracket `[x, y]` with `x ∈ I` and `y ∈ J` lies in `bracketSubmodule ℒ I J`. -/
theorem bracket_mem_bracketSubmodule {I J : Submodule R L} {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    LieSuperalgebra.bracket ℒ x y ∈ bracketSubmodule ℒ I J :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
/-- Monotonicity of `bracketSubmodule ℒ` in both submodule arguments. -/
theorem bracketSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R L} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    bracketSubmodule ℒ I₁ J₁ ≤ bracketSubmodule ℒ I₂ J₂ :=
  (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦ bracket_mem_bracketSubmodule ℒ (hI hx) (hJ hy)
@[simp, grind =] theorem bracketSubmodule_top_top_eq_derivedSubmodule :
    bracketSubmodule ℒ ⊤ ⊤ = LieSuperalgebra.derivedSubmodule ℒ :=
  le_antisymm
    ((bracketSubmodule_le_iff ℒ).mpr fun x _ y _ ↦
      LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y)
    ((LieSuperalgebra.derivedSubmodule_le_iff ℒ).mpr fun _ _ ↦
      bracket_mem_bracketSubmodule ℒ trivial trivial)

private lemma units_smul_mem_submodule {M' : Type*} [AddCommGroup M'] [Module R M']
    (S : Submodule R M') (u : ℤˣ) {z : M'} (hz : z ∈ S) : u • z ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hz
  · simpa using neg_mem hz

private lemma map_bracket_mem_of_homogeneous {I J T : Submodule R L}
    (hI : Superalgebra.IsGradedSubmodule ℒ I) (hJ : Superalgebra.IsGradedSubmodule ℒ J)
    (f : L →ₗ[R] L)
    (hhom : ∀ {p q : ZMod 2} {a b : L}, a ∈ I → a ∈ ℒ p → b ∈ J → b ∈ ℒ q →
      f (LieSuperalgebra.bracket ℒ a b) ∈ T)
    {x y : L} (hx : x ∈ I) (hy : y ∈ J) : f (LieSuperalgebra.bracket ℒ x y) ∈ T := by
  rw [← Superalgebra.proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply, map_add]
  rw [← Superalgebra.proj_zero_add_proj_one ℒ y, map_add, map_add, map_add, map_add]
  exact add_mem
    (add_mem (hhom (hI 0 x hx) (Superalgebra.proj_mem ℒ 0 x)
        (hJ 0 y hy) (Superalgebra.proj_mem ℒ 0 y))
      (hhom (hI 0 x hx) (Superalgebra.proj_mem ℒ 0 x)
        (hJ 1 y hy) (Superalgebra.proj_mem ℒ 1 y)))
    (add_mem (hhom (hI 1 x hx) (Superalgebra.proj_mem ℒ 1 x)
        (hJ 0 y hy) (Superalgebra.proj_mem ℒ 0 y))
      (hhom (hI 1 x hx) (Superalgebra.proj_mem ℒ 1 x)
        (hJ 1 y hy) (Superalgebra.proj_mem ℒ 1 y)))

private lemma bracketSubmodule_le_swap {I J : Submodule R L}
    (hI : Superalgebra.IsGradedSubmodule ℒ I) (hJ : Superalgebra.IsGradedSubmodule ℒ J) :
    bracketSubmodule ℒ I J ≤ bracketSubmodule ℒ J I :=
  (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦
    map_bracket_mem_of_homogeneous ℒ hI hJ LinearMap.id
      (fun {_ _ a b} haI hap hbJ hbq ↦ by
        change LieSuperalgebra.bracket ℒ a b ∈ bracketSubmodule ℒ J I
        rw [LieSuperalgebra.bracket_skew hap hbq]
        exact neg_mem (units_smul_mem_submodule _ _ (bracket_mem_bracketSubmodule ℒ hbJ haI))) hx hy

/-- For graded submodules `I` and `J`, `[I, J] = [J, I]`. -/
theorem bracketSubmodule_comm {I J : Submodule R L}
    (hI : Superalgebra.IsGradedSubmodule ℒ I) (hJ : Superalgebra.IsGradedSubmodule ℒ J) :
    bracketSubmodule ℒ I J = bracketSubmodule ℒ J I :=
  le_antisymm (bracketSubmodule_le_swap ℒ hI hJ) (bracketSubmodule_le_swap ℒ hJ hI)

/-- The commutator submodule `[I, J]` of two graded submodules is a graded submodule. -/
theorem isGradedSubmodule_bracketSubmodule {I J : Submodule R L}
    (hI : Superalgebra.IsGradedSubmodule ℒ I) (hJ : Superalgebra.IsGradedSubmodule ℒ J) :
    Superalgebra.IsGradedSubmodule ℒ (bracketSubmodule ℒ I J) := fun i ↦ by
  change bracketSubmodule ℒ I J ≤ (bracketSubmodule ℒ I J).comap (Superalgebra.proj ℒ i)
  exact (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦
    map_bracket_mem_of_homogeneous ℒ hI hJ (Superalgebra.proj ℒ i)
      (fun {p q _ _} haI hap hbJ hbq ↦ by
        by_cases hpq : p + q = i
        · rw [Superalgebra.proj_of_mem_same ℒ (hpq ▸ LieSuperalgebra.bracket_mem_grading hap hbq)]
          exact bracket_mem_bracketSubmodule ℒ haI hbJ
        · rw [Superalgebra.proj_of_mem_ne ℒ (LieSuperalgebra.bracket_mem_grading hap hbq) hpq]
          exact zero_mem _) hx hy

/-- A submodule `I ≤ L` is a graded ideal of `(L, ℒ)` if `I` is graded and `[I, L] ⊆ I`. -/
def IsGradedIdeal (I : Submodule R L) : Prop :=
  Superalgebra.IsGradedSubmodule ℒ I ∧ ∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I
theorem isGradedIdeal_def (I : Submodule R L) :
    IsGradedIdeal ℒ I = (Superalgebra.IsGradedSubmodule ℒ I ∧
      ∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I) := rfl
@[simp, grind =] theorem isGradedIdeal_iff {I : Submodule R L} :
    IsGradedIdeal ℒ I ↔ Superalgebra.IsGradedSubmodule ℒ I ∧
      ∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I := Iff.rfl
/-- Every graded ideal is a graded submodule. -/
theorem IsGradedIdeal.isGradedSubmodule {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    Superalgebra.IsGradedSubmodule ℒ I := hI.1
/-- Left ideal absorption `[I, L] ⊆ I` for a graded ideal `I`. -/
theorem IsGradedIdeal.bracket_mem_left {I : Submodule R L} (hI : IsGradedIdeal ℒ I) {x : L}
    (hx : x ∈ I) (y : L) : LieSuperalgebra.bracket ℒ x y ∈ I := hI.2 x hx y
/-- Right ideal absorption `[L, I] ⊆ I` for a graded ideal `I`. -/
theorem IsGradedIdeal.bracket_mem_right {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x : L)
    {y : L} (hy : y ∈ I) : LieSuperalgebra.bracket ℒ x y ∈ I := by
  have hle : bracketSubmodule ℒ ⊤ I ≤ I := by
    rw [bracketSubmodule_comm ℒ (fun _ _ _ ↦ trivial) hI.1, bracketSubmodule_le_iff]
    exact fun a ha b _ ↦ hI.2 a ha b
  exact hle (bracket_mem_bracketSubmodule ℒ Submodule.mem_top hy)

/-- The bottom submodule `⊥` is a graded ideal. -/
theorem isGradedIdeal_bot : IsGradedIdeal ℒ ⊥ :=
  ⟨fun _ x hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero],
   fun x hx _ ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero, LinearMap.zero_apply]⟩
/-- The top submodule `⊤` is a graded ideal. -/
theorem isGradedIdeal_top : IsGradedIdeal ℒ ⊤ := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
/-- The derived submodule `[L, L]` is a graded ideal. -/
theorem isGradedIdeal_derivedSubmodule : IsGradedIdeal ℒ (LieSuperalgebra.derivedSubmodule ℒ) :=
  ⟨LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ,
    fun x _ y ↦ LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y⟩
/-- The center submodule `Z(L)` is a graded ideal. -/
theorem isGradedIdeal_centerSubmodule : IsGradedIdeal ℒ (LieSuperalgebra.centerSubmodule ℒ) :=
  ⟨LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ,
    fun x hx y ↦ by rw [(LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hx y]; exact zero_mem _⟩
/-- The intersection `I ⊓ J` of two graded ideals is a graded ideal. -/
theorem IsGradedIdeal.inf {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) : IsGradedIdeal ℒ (I ⊓ J) :=
  ⟨fun i x hx ↦ ⟨hI.1 i x hx.1, hJ.1 i x hx.2⟩, fun x hx y ↦ ⟨hI.2 x hx.1 y, hJ.2 x hx.2 y⟩⟩

/-- The commutator submodule `[I, J]` of two graded ideals is a graded ideal. -/
theorem IsGradedIdeal.bracketSubmodule {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) :
    IsGradedIdeal ℒ (Papers.arxiv_2209_09514.bracketSubmodule ℒ I J) := by
  let B := Papers.arxiv_2209_09514.bracketSubmodule ℒ I J
  refine ⟨isGradedSubmodule_bracketSubmodule ℒ hI.1 hJ.1, fun w hw z ↦ ?_⟩
  have hle : B ≤ B.comap ((LieSuperalgebra.bracket ℒ).flip z) :=
    (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦
      map_bracket_mem_of_homogeneous ℒ hI.1 hJ.1 ((LieSuperalgebra.bracket ℒ).flip z)
        (fun {_ _ a b} haI hap hbJ hbq ↦ by
          change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ a b) z ∈ B
          rw [LieSuperalgebra.bracket_bracket_left ℒ z hap hbq]
          have h1 : LieSuperalgebra.bracket ℒ a (LieSuperalgebra.bracket ℒ b z) ∈ B :=
            bracket_mem_bracketSubmodule ℒ haI (hJ.2 b hbJ z)
          have h2 : LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a z) ∈ B := by
            change _ ∈ Papers.arxiv_2209_09514.bracketSubmodule ℒ I J
            rw [bracketSubmodule_comm ℒ hI.1 hJ.1]
            exact bracket_mem_bracketSubmodule ℒ hbJ (hI.2 a haI z)
          exact sub_mem h1 (units_smul_mem_submodule _ _ h2)) hx hy
  exact hle hw

/-- The kernel of any Lie superalgebra homomorphism is a graded ideal. -/
theorem Hom.isGradedIdeal_ker {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    (f : Hom ℒ ℳ) : IsGradedIdeal ℒ f.ker :=
  ⟨fun i x hx ↦ by rw [Hom.mem_ker] at hx ⊢; rw [← f.proj_apply, hx, map_zero],
   fun x hx _ ↦ by rw [Hom.mem_ker] at hx ⊢; rw [f.map_bracket, hx, map_zero, LinearMap.zero_apply]⟩
/-- The range of any Lie superalgebra homomorphism is a graded submodule. -/
theorem Hom.isGradedSubmodule_range {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    (f : Hom ℒ ℳ) : Superalgebra.IsGradedSubmodule ℳ f.range := by
  rintro i _ ⟨x, rfl⟩; exact ⟨Superalgebra.proj ℒ i x, (f.proj_apply i x).symm⟩

/-- Induced `R`-bilinear superbracket on a quotient `L ⧸ I` by a graded ideal `I`. -/
def quotBracket {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    (L ⧸ I) →ₗ[R] (L ⧸ I) →ₗ[R] L ⧸ I :=
  let brRight (x : L) : (L ⧸ I) →ₗ[R] L ⧸ I :=
    I.liftQ (I.mkQ.comp (LieSuperalgebra.bracket ℒ x)) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact IsGradedIdeal.bracket_mem_right ℒ hI x hy
  I.liftQ
    { toFun := brRight
      map_add' := fun x₁ x₂ ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change I.mkQ (LieSuperalgebra.bracket ℒ (x₁ + x₂) y) =
          I.mkQ (LieSuperalgebra.bracket ℒ x₁ y) + I.mkQ (LieSuperalgebra.bracket ℒ x₂ y)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r x ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change I.mkQ (LieSuperalgebra.bracket ℒ (r • x) y) =
          r • I.mkQ (LieSuperalgebra.bracket ℒ x y)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext <| Quotient.ind fun y ↦ by
      change I.mkQ (LieSuperalgebra.bracket ℒ x y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI.2 x hx y
@[grind =] theorem quotBracket_mkQ {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x y : L) :
    quotBracket ℒ hI (I.mkQ x) (I.mkQ y) = I.mkQ (LieSuperalgebra.bracket ℒ x y) := rfl

/-- Canonical quotient Lie superalgebra structure on `(L ⧸ I, quotGrading ℒ I)` for a graded ideal
`I`. -/
@[instance_reducible] def quotLieSuperalgebra {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.1; LieSuperalgebra R (quotGrading ℒ I) :=
  let _ := decompositionQuotGrading ℒ hI.1
  { bracket := quotBracket ℒ hI
    bracket_mem_grading := by
      rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact mkQ_mem_quotGrading I (LieSuperalgebra.bracket_mem_grading hx hy)
    bracket_skew := by
      rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      rw [quotBracket_mkQ, quotBracket_mkQ, LieSuperalgebra.bracket_skew hx hy, map_neg,
        map_units_smul]
    bracket_jacobi := by
      rintro i j _ _ q ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      refine Submodule.Quotient.induction_on I q fun z ↦ ?_
      simp only [← Submodule.mkQ_apply, quotBracket_mkQ]
      rw [LieSuperalgebra.bracket_jacobi z hx hy, map_add, map_units_smul] }

/-- Canonical surjective Lie superalgebra quotient homomorphism `L → L ⧸ I`. -/
def mkQHom {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    Hom ℒ (quotGrading ℒ I) :=
  let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
  ⟨I.mkQ, TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact mkQ_mem_quotGrading I hx, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem mkQHom_apply {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x : L) :
    mkQHom ℒ hI x = I.mkQ x := rfl
/-- Surjectivity of `mkQHom ℒ hI`. -/
theorem mkQHom_surjective {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    Function.Surjective (mkQHom ℒ hI) := I.mkQ_surjective

/-- Universal quotient lift of `f : Hom ℒ ℳ` vanishing on a graded ideal `I ≤ f.ker`. -/
def liftQHom {I : Submodule R L} (hI : IsGradedIdeal ℒ I) {M : Type*} [AddCommGroup M]
    [Module R M] {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] (f : Hom ℒ ℳ) (hf : I ≤ f.ker) :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    Hom (quotGrading ℒ I) ℳ :=
  let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
  let hf' : I ≤ LinearMap.ker f.toLinearMap := hf
  ⟨I.liftQ f.toLinearMap hf',
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ ⟨_, hx, hxy⟩ ↦ by
      rw [add_zero, ← hxy, Submodule.mkQ_apply, Submodule.liftQ_apply, f.toLinearMap_apply]
      exact f.map_mem hx,
    Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
      change I.liftQ f.toLinearMap hf' (quotBracket ℒ hI (I.mkQ x) (I.mkQ y)) =
        LieSuperalgebra.bracket ℳ (I.liftQ f.toLinearMap hf' (Submodule.Quotient.mk x))
          (I.liftQ f.toLinearMap hf' (Submodule.Quotient.mk y))
      rw [quotBracket_mkQ, Submodule.mkQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
        Submodule.liftQ_apply, f.toLinearMap_apply, f.toLinearMap_apply, f.toLinearMap_apply,
        f.map_bracket]⟩
@[grind =] theorem liftQHom_mkQHom {I : Submodule R L} (hI : IsGradedIdeal ℒ I)
    {M : Type*} [AddCommGroup M] [Module R M] {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ] (f : Hom ℒ ℳ) (hf : I ≤ f.ker) (x : L) :
    liftQHom ℒ hI f hf (mkQHom ℒ hI x) = f x := Submodule.liftQ_apply I f.toLinearMap x

/-- Uniqueness of Lie superalgebra homomorphisms out of `quotGrading ℒ I`. -/
theorem hom_ext_mkQHom {I : Submodule R L} (hI : IsGradedIdeal ℒ I) {M : Type*}
    [AddCommGroup M] [Module R M] {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    ∀ {g₁ g₂ : Hom (quotGrading ℒ I) ℳ},
      (∀ x : L, g₁ (mkQHom ℒ hI x) = g₂ (mkQHom ℒ hI x)) → g₁ = g₂ := by
  intro _ _ g₁ g₂ h; exact DFunLike.ext g₁ g₂ (Quotient.ind h)
/-- Uniqueness characterization of `liftQHom ℒ hI f hf`. -/
theorem liftQHom_unique {I : Submodule R L} (hI : IsGradedIdeal ℒ I) {M : Type*}
    [AddCommGroup M] [Module R M] {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] (f : Hom ℒ ℳ) (hf : I ≤ f.ker) :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    ∀ (g : Hom (quotGrading ℒ I) ℳ), (∀ x : L, g (mkQHom ℒ hI x) = f x) →
      g = liftQHom ℒ hI f hf := by
  intro _ _ _ hg; exact hom_ext_mkQHom ℒ hI fun x ↦ (hg x).trans (liftQHom_mkQHom ℒ hI f hf x).symm
/-- The derived submodule of `L ⧸ I` equals the image of `[L, L]` under `I.mkQ`. -/
theorem derivedSubmodule_quot {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    LieSuperalgebra.derivedSubmodule (quotGrading ℒ I) =
      (LieSuperalgebra.derivedSubmodule ℒ).map I.mkQ := by
  let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
  exact ((mkQHom ℒ hI).map_derivedSubmodule_of_surjective (mkQHom_surjective ℒ hI)).symm

/-- The abelianization `L / [L, L]` of a Lie superalgebra `(L, ℒ)`. -/
abbrev Group.Abelianization : Type _ := L ⧸ LieSuperalgebra.derivedSubmodule ℒ
/-- Induced `ZMod 2`-grading on `Abelianization ℒ = L ⧸ [L, L]`. -/
def abelianizationGrading : ZMod 2 → Submodule R (Group.Abelianization ℒ) :=
  quotGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)
/-- Computable `ZMod 2`-decomposition on `Abelianization ℒ`. -/
instance instDecompositionAbelianizationGrading :
    DirectSum.Decomposition (abelianizationGrading ℒ) :=
  decompositionQuotGrading ℒ (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
/-- Quotient Lie superalgebra structure on `Abelianization ℒ`. -/
instance instLieSuperalgebraAbelianization : LieSuperalgebra R (abelianizationGrading ℒ) :=
  quotLieSuperalgebra ℒ (isGradedIdeal_derivedSubmodule ℒ)
/-- The abelianization `L / [L, L]` is an abelian Lie superalgebra. -/
theorem isAbelian_abelianization : IsAbelian (abelianizationGrading ℒ) :=
  (isAbelian_iff_derivedSubmodule_eq_bot _).mpr <|
    (derivedSubmodule_quot ℒ (isGradedIdeal_derivedSubmodule ℒ)).trans (Submodule.mkQ_map_self _)
/-- Canonical quotient homomorphism `L → L / [L, L]` onto the abelianization. -/
def mkAbelianization : Hom ℒ (abelianizationGrading ℒ) :=
  mkQHom ℒ (isGradedIdeal_derivedSubmodule ℒ)
@[simp, grind =] theorem mkAbelianization_apply (x : L) :
    mkAbelianization ℒ x = (LieSuperalgebra.derivedSubmodule ℒ).mkQ x := rfl

/-- For an abelian Lie superalgebra `(L, ℒ)`, `L / [L, L]` is canonically isomorphic to `L`. -/
def abelianizationEquivOfIsAbelian (h : IsAbelian ℒ) : Equiv (abelianizationGrading ℒ) ℒ :=
  have hker : LieSuperalgebra.derivedSubmodule ℒ ≤ (Hom.id ℒ).ker := by
    rw [(isAbelian_iff_derivedSubmodule_eq_bot ℒ).mp h]; exact bot_le
  let invHom : Hom (abelianizationGrading ℒ) ℒ :=
    liftQHom ℒ (isGradedIdeal_derivedSubmodule ℒ) (Hom.id ℒ) hker
  ⟨LinearEquiv.ofLinearMap invHom.toLinearMap (mkAbelianization ℒ).toLinearMap
    (LinearMap.ext fun x ↦ liftQHom_mkQHom ℒ (isGradedIdeal_derivedSubmodule ℒ) (Hom.id ℒ) hker x)
    (LinearMap.ext <| Quotient.ind fun x ↦ by
      change mkAbelianization ℒ (invHom (mkAbelianization ℒ x)) = mkAbelianization ℒ x
      rw [show invHom (mkAbelianization ℒ x) = x from
        liftQHom_mkQHom ℒ (isGradedIdeal_derivedSubmodule ℒ) (Hom.id ℒ) hker x]),
   invHom.isHomogeneous_zero, invHom.map_bracket⟩

end IdealsAndQuotients

section AbelianizationFunctor
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]

/-- Functorial action of a Lie superalgebra homomorphism on abelianizations. -/
def Hom.mapAbelianization (f : Hom ℒ ℳ) :
    Hom (abelianizationGrading ℒ) (abelianizationGrading ℳ) :=
  liftQHom ℒ (isGradedIdeal_derivedSubmodule ℒ) ((mkAbelianization ℳ).comp f) <| by
    rw [LieSuperalgebra.derivedSubmodule_le_iff]; intro x y
    rw [Hom.mem_ker, Hom.comp_apply, f.map_bracket, mkAbelianization_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule ℳ (f x) (f y)
@[grind =] theorem Hom.mapAbelianization_mkAbelianization (f : Hom ℒ ℳ) (x : L) :
    f.mapAbelianization (mkAbelianization ℒ x) = mkAbelianization ℳ (f x) :=
  liftQHom_mkQHom ℒ (isGradedIdeal_derivedSubmodule ℒ) ((mkAbelianization ℳ).comp f) _ x

/-- Functorial isomorphism `L / [L, L] ≃ M / [M, M]` induced by `Equiv ℒ ℳ`. -/
def Equiv.congrAbelianization (e : Equiv ℒ ℳ) :
    Equiv (abelianizationGrading ℒ) (abelianizationGrading ℳ) :=
  ⟨LinearEquiv.ofLinearMap
    e.toHom.mapAbelianization.toLinearMap e.symm.toHom.mapAbelianization.toLinearMap
    (LinearMap.ext <| Quotient.ind fun y ↦ by
      change e.toHom.mapAbelianization (e.symm.toHom.mapAbelianization (mkAbelianization ℳ y)) =
        mkAbelianization ℳ y
      rw [Hom.mapAbelianization_mkAbelianization, Hom.mapAbelianization_mkAbelianization,
        e.symm.toHom_apply, e.toHom_apply, e.apply_symm_apply])
    (LinearMap.ext <| Quotient.ind fun x ↦ by
      change e.symm.toHom.mapAbelianization (e.toHom.mapAbelianization (mkAbelianization ℒ x)) =
        mkAbelianization ℒ x
      rw [Hom.mapAbelianization_mkAbelianization, Hom.mapAbelianization_mkAbelianization,
        e.toHom_apply, e.symm.toHom_apply, e.symm_apply_apply]),
   e.toHom.mapAbelianization.isHomogeneous_zero, e.toHom.mapAbelianization.map_bracket⟩

end AbelianizationFunctor

section ProdLieSuperalgebra
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]

/-- Direct-product Lie superalgebra structure on `(L × M, prodSuperGrading ℒ ℳ)`. -/
instance instLieSuperalgebraProd : LieSuperalgebra R (prodSuperGrading ℒ ℳ) where
  bracket := LinearMap.mk₂ R
    (fun x y ↦ (LieSuperalgebra.bracket ℒ x.1 y.1, LieSuperalgebra.bracket ℳ x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    ⟨LieSuperalgebra.bracket_mem_grading hx.1 hy.1, LieSuperalgebra.bracket_mem_grading hx.2 hy.2⟩
  bracket_skew := fun {_ _ _ _} hx hy ↦ Prod.ext
    (LieSuperalgebra.bracket_skew hx.1 hy.1) (LieSuperalgebra.bracket_skew hx.2 hy.2)
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ Prod.ext
    (LieSuperalgebra.bracket_jacobi z.1 hx.1 hy.1) (LieSuperalgebra.bracket_jacobi z.2 hx.2 hy.2)
@[simp, grind =] theorem prod_bracket_apply (x y : L × M) :
    LieSuperalgebra.bracket (prodSuperGrading ℒ ℳ) x y =
      (LieSuperalgebra.bracket ℒ x.1 y.1, LieSuperalgebra.bracket ℳ x.2 y.2) := rfl

/-- Left factor inclusion homomorphism `L → L × M`. -/
def inlHom : Hom ℒ (prodSuperGrading ℒ ℳ) :=
  ⟨LinearMap.inl R L M, TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact ⟨hx, zero_mem (ℳ i)⟩, fun _ _ ↦ Prod.ext rfl (by simp)⟩
/-- Right factor inclusion homomorphism `M → L × M`. -/
def inrHom : Hom ℳ (prodSuperGrading ℒ ℳ) :=
  ⟨LinearMap.inr R L M, TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hy ↦ by
    rw [add_zero]; exact ⟨zero_mem (ℒ i), hy⟩, fun _ _ ↦ Prod.ext (by simp) rfl⟩
/-- Left projection homomorphism `L × M → L`. -/
def fstHom : Hom (prodSuperGrading ℒ ℳ) ℒ :=
  ⟨LinearMap.fst R L M, TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact hx.1, fun _ _ ↦ rfl⟩
/-- Right projection homomorphism `L × M → M`. -/
def sndHom : Hom (prodSuperGrading ℒ ℳ) ℳ :=
  ⟨LinearMap.snd R L M, TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact hx.2, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem inlHom_apply (x : L) : inlHom ℒ ℳ x = (x, 0) := rfl
@[simp, grind =] theorem inrHom_apply (y : M) : inrHom ℒ ℳ y = (0, y) := rfl
@[simp, grind =] theorem fstHom_apply (x : L × M) : fstHom ℒ ℳ x = x.1 := rfl
@[simp, grind =] theorem sndHom_apply (x : L × M) : sndHom ℒ ℳ x = x.2 := rfl

/-- The derived submodule of `L × M` is `[L, L] × [M, M]`. -/
theorem derivedSubmodule_prod :
    LieSuperalgebra.derivedSubmodule (prodSuperGrading ℒ ℳ) =
      (LieSuperalgebra.derivedSubmodule ℒ).prod (LieSuperalgebra.derivedSubmodule ℳ) := by
  refine le_antisymm ((LieSuperalgebra.derivedSubmodule_le_iff _).mpr fun x y ↦
    ⟨LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x.1 y.1,
      LieSuperalgebra.bracket_mem_derivedSubmodule ℳ x.2 y.2⟩) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  simpa using add_mem ((inlHom ℒ ℳ).map_derivedSubmodule_le ⟨u, hu, rfl⟩)
    ((inrHom ℒ ℳ).map_derivedSubmodule_le ⟨v, hv, rfl⟩)

/-- The center of `L × M` is `Z(L) × Z(M)`. -/
theorem centerSubmodule_prod :
    LieSuperalgebra.centerSubmodule (prodSuperGrading ℒ ℳ) =
      (LieSuperalgebra.centerSubmodule ℒ).prod (LieSuperalgebra.centerSubmodule ℳ) := by
  ext ⟨u, v⟩
  simp only [LieSuperalgebra.mem_centerSubmodule_iff, Submodule.mem_prod, prod_bracket_apply,
    Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun x ↦ (h (x, 0)).1, fun y ↦ (h (0, y)).2⟩,
    fun ⟨hu, hv⟩ ⟨x, y⟩ ↦ ⟨hu x, hv y⟩⟩

@[grind =] theorem isAbelian_prod_iff :
    IsAbelian (prodSuperGrading ℒ ℳ) ↔ IsAbelian ℒ ∧ IsAbelian ℳ := by
  simp only [isAbelian_iff, Prod.forall, prod_bracket_apply, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun x₁ x₂ ↦ (h x₁ 0 x₂ 0).1, fun y₁ y₂ ↦ (h 0 y₁ 0 y₂).2⟩,
    fun ⟨hL, hM⟩ x₁ y₁ x₂ y₂ ↦ ⟨hL x₁ x₂, hM y₁ y₂⟩⟩

end ProdLieSuperalgebra

/-! ### Lower central series, nilpotent Lie superalgebras, and canonical abelian models -/

section Nilpotent
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The lower central series `L⁰ = ⊤`, `Lⁿ⁺¹ = [⊤, Lⁿ]` of a Lie superalgebra `(L, ℒ)`. -/
def lowerCentralSeries : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => bracketSubmodule ℒ ⊤ (lowerCentralSeries n)
@[simp, grind =] theorem lowerCentralSeries_zero : lowerCentralSeries ℒ 0 = ⊤ := rfl
@[simp, grind =] theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries ℒ (n + 1) = bracketSubmodule ℒ ⊤ (lowerCentralSeries ℒ n) := rfl
@[grind =] theorem lowerCentralSeries_one :
    lowerCentralSeries ℒ 1 = LieSuperalgebra.derivedSubmodule ℒ :=
  bracketSubmodule_top_top_eq_derivedSubmodule ℒ

/-- Every term of the lower central series is a graded ideal. -/
theorem isGradedIdeal_lowerCentralSeries (n : ℕ) :
    IsGradedIdeal ℒ (lowerCentralSeries ℒ n) := by
  induction n with
  | zero => exact isGradedIdeal_top ℒ
  | succ _ ih => exact IsGradedIdeal.bracketSubmodule ℒ (isGradedIdeal_top ℒ) ih
/-- The lower central series is antitone (`m ≤ n → Lⁿ ≤ Lᵐ`). -/
theorem lowerCentralSeries_antitone : Antitone (lowerCentralSeries ℒ) :=
  antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero => exact le_top
    | succ _ ih => exact bracketSubmodule_mono ℒ le_rfl ih

end Nilpotent

section NilpotentFunctor
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]

/-- Any Lie superalgebra homomorphism maps `Lⁿ` into `Mⁿ`. -/
theorem Hom.map_lowerCentralSeries_le (f : Hom ℒ ℳ) (n : ℕ) :
    (lowerCentralSeries ℒ n).map f.toLinearMap ≤ lowerCentralSeries ℳ n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Submodule.map_le_iff_le_comap, lowerCentralSeries_succ, bracketSubmodule_le_iff]
    intro x _ y hy; rw [Submodule.mem_comap, f.toLinearMap_apply, f.map_bracket]
    exact bracket_mem_bracketSubmodule ℳ Submodule.mem_top (ih ⟨y, hy, rfl⟩)
/-- A surjective Lie superalgebra homomorphism maps `Lⁿ` onto `Mⁿ`. -/
theorem Hom.map_lowerCentralSeries_surjective {f : Hom ℒ ℳ} (hf : Function.Surjective f)
    (n : ℕ) : (lowerCentralSeries ℒ n).map f.toLinearMap = lowerCentralSeries ℳ n := by
  induction n with
  | zero =>
    ext u; simp only [lowerCentralSeries_zero, Submodule.mem_map, Submodule.mem_top, true_and,
      iff_true]; exact hf u
  | succ n ih =>
    refine le_antisymm (f.map_lowerCentralSeries_le (n + 1)) ?_
    rw [lowerCentralSeries_succ, bracketSubmodule_le_iff]
    intro u _ v hv; rcases hf u with ⟨x, rfl⟩
    rw [← ih, Submodule.mem_map] at hv; rcases hv with ⟨y, hy, rfl⟩
    exact ⟨LieSuperalgebra.bracket ℒ x y, bracket_mem_bracketSubmodule ℒ Submodule.mem_top hy,
      f.map_bracket x y⟩

end NilpotentFunctor

/-- The lower central series distributes componentwise over direct products. -/
theorem lowerCentralSeries_prod {R L M : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ] (n : ℕ) :
    lowerCentralSeries (prodSuperGrading ℒ ℳ) n =
      (lowerCentralSeries ℒ n).prod (lowerCentralSeries ℳ n) := by
  induction n with
  | zero => ext ⟨x, y⟩; simp
  | succ n ih =>
    refine le_antisymm ?_ fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ by
      simpa using add_mem ((inlHom ℒ ℳ).map_lowerCentralSeries_le (n + 1) ⟨u, hu, rfl⟩)
        ((inrHom ℒ ℳ).map_lowerCentralSeries_le (n + 1) ⟨v, hv, rfl⟩)
    rw [lowerCentralSeries_succ, bracketSubmodule_le_iff]; rintro x _ y hy
    rw [ih, Submodule.mem_prod] at hy
    exact ⟨bracket_mem_bracketSubmodule ℒ Submodule.mem_top hy.1,
      bracket_mem_bracketSubmodule ℳ Submodule.mem_top hy.2⟩

section NilpotentTheory
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A Lie superalgebra `(L, ℒ)` is nilpotent if its lower central series reaches `⊥`. -/
def IsNilpotent (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : Prop := ∃ n : ℕ, lowerCentralSeries ℒ n = ⊥
theorem isNilpotent_def (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : IsNilpotent ℒ = (∃ n : ℕ, lowerCentralSeries ℒ n = ⊥) := rfl

section NilpotentImplicit
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

@[simp, grind =] theorem isNilpotent_iff :
    IsNilpotent ℒ ↔ ∃ n : ℕ, lowerCentralSeries ℒ n = ⊥ := Iff.rfl
/-- Every abelian Lie superalgebra is nilpotent (of class at most `1`). -/
theorem isNilpotent_of_isAbelian (h : IsAbelian ℒ) : IsNilpotent ℒ :=
  ⟨1, by rw [lowerCentralSeries_one, (isAbelian_iff_derivedSubmodule_eq_bot ℒ).mp h]⟩
/-- Any quotient of a nilpotent Lie superalgebra by a graded ideal is nilpotent. -/
theorem IsNilpotent.quot {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (h : IsNilpotent ℒ) :
    let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
    IsNilpotent (quotGrading ℒ I) := by
  let _ := decompositionQuotGrading ℒ hI.1; let _ := quotLieSuperalgebra ℒ hI
  rcases h with ⟨n, hn⟩
  exact ⟨n, by rw [← (mkQHom ℒ hI).map_lowerCentralSeries_surjective (mkQHom_surjective ℒ hI) n,
    hn, Submodule.map_bot]⟩
/-- The direct product of two nilpotent Lie superalgebras is nilpotent. -/
theorem IsNilpotent.prod {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    (hL : IsNilpotent ℒ) (hM : IsNilpotent ℳ) : IsNilpotent (prodSuperGrading ℒ ℳ) := by
  rcases hL with ⟨n₁, hn₁⟩; rcases hM with ⟨n₂, hn₂⟩
  have h1 : lowerCentralSeries ℒ (max n₁ n₂) = ⊥ :=
    le_bot_iff.mp (hn₁ ▸ lowerCentralSeries_antitone ℒ (le_max_left n₁ n₂))
  have h2 : lowerCentralSeries ℳ (max n₁ n₂) = ⊥ :=
    le_bot_iff.mp (hn₂ ▸ lowerCentralSeries_antitone ℳ (le_max_right n₁ n₂))
  refine ⟨max n₁ n₂, ?_⟩; rw [lowerCentralSeries_prod, h1, h2]; ext ⟨x, y⟩; simp
/-- Nilpotency is preserved under Lie superalgebra isomorphism. -/
theorem Equiv.isNilpotent_iff {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ZMod 2 → Submodule R M} [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    (e : Equiv ℒ ℳ) : IsNilpotent ℒ ↔ IsNilpotent ℳ :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, by
      rw [← e.toHom.map_lowerCentralSeries_surjective (EquivLike.surjective e) n, hn,
        Submodule.map_bot]⟩,
   fun ⟨n, hn⟩ ↦ ⟨n, by
      rw [← e.symm.toHom.map_lowerCentralSeries_surjective (EquivLike.surjective e.symm) n, hn,
        Submodule.map_bot]⟩⟩

end NilpotentImplicit

variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- In any non-abelian nilpotent Lie superalgebra, `[L, L] ⊓ Z(L) ≠ ⊥`. -/
theorem derived_inf_center_ne_bot_of_isNilpotent (hNil : IsNilpotent ℒ)
    (hNonAb : ¬ IsAbelian ℒ) :
    LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ ≠ ⊥ := by
  classical
  have aux : ∀ n : ℕ, lowerCentralSeries ℒ n = ⊥ →
      LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ ≠ ⊥ := by
    intro n; induction n with
    | zero =>
      intro h0; refine False.elim (hNonAb fun x y ↦ ?_)
      have hmem : LieSuperalgebra.bracket ℒ x y ∈ (⊤ : Submodule R L) := trivial
      rwa [← lowerCentralSeries_zero ℒ, h0, Submodule.mem_bot] at hmem
    | succ k ih =>
      intro hk1; by_cases hk : lowerCentralSeries ℒ k = ⊥
      · exact ih hk
      · rcases k with _ | k'
        · rw [lowerCentralSeries_one] at hk1
          exact False.elim (hNonAb ((isAbelian_iff_derivedSubmodule_eq_bot ℒ).mpr hk1))
        · have hle_der : lowerCentralSeries ℒ (k' + 1) ≤ LieSuperalgebra.derivedSubmodule ℒ := by
            rw [← lowerCentralSeries_one ℒ]
            exact lowerCentralSeries_antitone ℒ (Nat.le_add_left 1 k')
          have hle_cen : lowerCentralSeries ℒ (k' + 1) ≤ LieSuperalgebra.centerSubmodule ℒ := by
            intro x hx; rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro y
            have hbr : bracketSubmodule ℒ (lowerCentralSeries ℒ (k' + 1)) ⊤ = ⊥ := by
              rw [bracketSubmodule_comm ℒ (isGradedIdeal_lowerCentralSeries ℒ (k' + 1)).1
                  (isGradedIdeal_top ℒ).1, ← lowerCentralSeries_succ, hk1]
            have hmem := bracket_mem_bracketSubmodule ℒ (J := ⊤) hx (Submodule.mem_top (x := y))
            rwa [hbr, Submodule.mem_bot] at hmem
          exact fun hbot ↦ hk (le_bot_iff.mp (hbot ▸ le_inf hle_der hle_cen))
  rcases hNil with ⟨n, hn⟩; exact aux n hn

/-- In any nontrivial nilpotent Lie superalgebra, `[L, L] ≠ ⊤`. -/
theorem derivedSubmodule_ne_top_of_isNilpotent [Nontrivial L] (hNil : IsNilpotent ℒ) :
    LieSuperalgebra.derivedSubmodule ℒ ≠ ⊤ := by
  intro htop
  have hall : ∀ n : ℕ, lowerCentralSeries ℒ n = ⊤ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ _ ih =>
      rw [lowerCentralSeries_succ, ih, bracketSubmodule_top_top_eq_derivedSubmodule, htop]
  rcases hNil with ⟨n, hn⟩; exact bot_ne_top (hn.symm.trans (hall n))

end NilpotentTheory

section NilpotentField

private lemma exists_mem_ne_zero_of_submodule_ne_bot {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} (hS : S ≠ ⊥) : ∃ x ∈ S, x ≠ 0 := by
  by_contra! h; exact hS (eq_bot_iff.mpr fun x hx ↦ h x hx)
private lemma subGrading_span_singleton_eq_top {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) {d : ZMod 2} {v : L} (hvd : v ∈ ℒ d) :
    Superalgebra.subGrading ℒ (Submodule.span F {v}) d = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact Submodule.smul_mem (ℒ d) c hvd
private lemma subGrading_span_singleton_eq_bot_of_ne {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] {d i : ZMod 2}
    {v : L} (hvd : v ∈ ℒ d) (hdi : d ≠ i) :
    Superalgebra.subGrading ℒ (Submodule.span F {v}) i = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨x, hx⟩ hxi; rw [Submodule.mem_bot]; apply Subtype.ext
  have hxd : x ∈ ℒ d := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact Submodule.smul_mem (ℒ d) c hvd
  change x = 0; rw [← Superalgebra.proj_of_mem_same ℒ hxd,
    Superalgebra.proj_of_mem_ne ℒ (Superalgebra.mem_subGrading_iff.mp hxi) hdi.symm]

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
variable (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

private lemma isGradedIdeal_span_singleton_of_mem_center {d : ZMod 2} {v : L}
    (hvd : v ∈ ℒ d) (hvZ : v ∈ LieSuperalgebra.centerSubmodule ℒ) :
    IsGradedIdeal ℒ (Submodule.span F {v}) := by
  refine ⟨fun i x hx ↦ ?_, fun x hx y ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    by_cases hdi : d = i
    · subst hdi; rw [Superalgebra.proj_of_mem_same ℒ (Submodule.smul_mem (ℒ d) c hvd)]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rw [Superalgebra.proj_of_mem_ne ℒ (Submodule.smul_mem (ℒ d) c hvd) hdi]; exact zero_mem _
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hvZ y,
      smul_zero]; exact zero_mem _

/-- Every finite-dimensional non-abelian nilpotent Lie superalgebra admits a `1`-dimensional
graded ideal `N ≤ [L, L] ⊓ Z(L)` of superdimension `(1 | 0)` or `(0 | 1)`. -/
theorem exists_one_dim_central_derived_ideal (hNil : IsNilpotent ℒ)
    (hNonAb : ¬ IsAbelian ℒ) :
    ∃ (N : Submodule F L) (hN : IsGradedIdeal ℒ N),
      N ≤ LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ ∧
      Module.finrank F ↥N = 1 ∧
      (let _ := Superalgebra.decompositionSubGrading ℒ hN.1
       HasSuperdim F (Superalgebra.subGrading ℒ N) 1 0 ∨
         HasSuperdim F (Superalgebra.subGrading ℒ N) 0 1) := by
  let K := LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ
  have hK := IsGradedIdeal.inf ℒ (isGradedIdeal_derivedSubmodule ℒ)
    (isGradedIdeal_centerSubmodule ℒ)
  obtain ⟨x, hxK, hx0⟩ := exists_mem_ne_zero_of_submodule_ne_bot
    (derived_inf_center_ne_bot_of_isNilpotent ℒ hNil hNonAb)
  by_cases h0 : Superalgebra.proj ℒ 0 x ≠ 0
  · have hvK : Superalgebra.proj ℒ 0 x ∈ K := hK.1 0 x hxK
    have hv0 := Superalgebra.proj_mem ℒ 0 x
    refine ⟨Submodule.span F {Superalgebra.proj ℒ 0 x},
      isGradedIdeal_span_singleton_of_mem_center ℒ hv0 hvK.2,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK), finrank_span_singleton h0,
      Or.inl ⟨by rw [subGrading_span_singleton_eq_top ℒ hv0, finrank_top,
          finrank_span_singleton h0],
        by rw [subGrading_span_singleton_eq_bot_of_ne ℒ hv0 (by decide), finrank_bot]⟩⟩
  · push Not at h0
    have h1 : Superalgebra.proj ℒ 1 x ≠ 0 := fun h1 ↦ hx0 <| by
      rw [← Superalgebra.proj_zero_add_proj_one ℒ x, h0, h1, add_zero]
    have hvK : Superalgebra.proj ℒ 1 x ∈ K := hK.1 1 x hxK
    have hv1 := Superalgebra.proj_mem ℒ 1 x
    refine ⟨Submodule.span F {Superalgebra.proj ℒ 1 x},
      isGradedIdeal_span_singleton_of_mem_center ℒ hv1 hvK.2,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK), finrank_span_singleton h1,
      Or.inr ⟨by rw [subGrading_span_singleton_eq_bot_of_ne ℒ hv1 (by decide), finrank_bot],
        by rw [subGrading_span_singleton_eq_top ℒ hv1, finrank_top,
            finrank_span_singleton h1]⟩⟩

/-- If `(L, ℒ)` is nilpotent over `F` and `finrank F ↥[L, L] = 1`, then `[L, L] ≤ Z(L)`. -/
theorem derivedSubmodule_le_center_of_finrank_eq_one (hNil : IsNilpotent ℒ)
    (hfin : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) = 1) :
    LieSuperalgebra.derivedSubmodule ℒ ≤ LieSuperalgebra.centerSubmodule ℒ := by
  have _ : FiniteDimensional F ↥(LieSuperalgebra.derivedSubmodule ℒ) :=
    Module.finite_of_finrank_pos (by omega)
  have hNonAb : ¬ IsAbelian ℒ := fun hAb ↦ zero_ne_one <| by
    rwa [(isAbelian_iff_derivedSubmodule_eq_bot ℒ).mp hAb, finrank_bot] at hfin
  obtain ⟨v, hvK, hv0⟩ := exists_mem_ne_zero_of_submodule_ne_bot
    (derived_inf_center_ne_bot_of_isNilpotent ℒ hNil hNonAb)
  let v' : ↥(LieSuperalgebra.derivedSubmodule ℒ) := ⟨v, hvK.1⟩
  have hv'0 : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hspan_top : Submodule.span F {v'} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv'0).trans hfin.symm)
  intro x hx
  have hx' : (⟨x, hx⟩ : ↥(LieSuperalgebra.derivedSubmodule ℒ)) ∈ Submodule.span F {v'} := by
    rw [hspan_top]; trivial
  rcases Submodule.mem_span_singleton.mp hx' with ⟨c, hc⟩
  have hxc : x = c • v := congrArg Subtype.val hc.symm
  rw [hxc]; exact Submodule.smul_mem _ c hvK.2

/-- In a finite-dimensional non-abelian Lie superalgebra, `1 ≤ finrank F ↥[L, L]`. -/
theorem one_le_finrank_derivedSubmodule_of_not_isAbelian [FiniteDimensional F L]
    (hNonAb : ¬ IsAbelian ℒ) :
    1 ≤ Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) :=
  Submodule.one_le_finrank_iff.mpr fun h ↦
    hNonAb ((isAbelian_iff_derivedSubmodule_eq_bot ℒ).mpr h)
/-- In a finite-dimensional non-abelian nilpotent Lie superalgebra,
`finrank F ↥[L, L] < finrank F L`. -/
theorem finrank_derivedSubmodule_lt_of_isNilpotent [FiniteDimensional F L]
    (hNil : IsNilpotent ℒ) (hNonAb : ¬ IsAbelian ℒ) :
    Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) < Module.finrank F L := by
  have _ : Nontrivial L := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hNonAb fun _ _ ↦ Subsingleton.elim _ _
  exact Submodule.finrank_lt (derivedSubmodule_ne_top_of_isNilpotent ℒ hNil)

end NilpotentField

section AbelianModel

/-- Canonical `(m | n)`-dimensional abelian Lie superalgebra carrier `A(m | n)`. -/
abbrev AbelianModel (R : Type*) (m n : ℕ) : Type _ := (Fin m → R) × (Fin n → R)
/-- Canonical `ZMod 2`-grading on `AbelianModel R m n`. -/
def abelianModelGrading (R : Type*) [Semiring R] (m n : ℕ) :
    ZMod 2 → Submodule R (AbelianModel R m n) := Superalgebra.prodGrading R (Fin m → R) (Fin n → R)
/-- Computable `ZMod 2`-decomposition on `AbelianModel R m n`. -/
instance instDecompositionAbelianModelGrading (R : Type*) [Semiring R] (m n : ℕ) :
    DirectSum.Decomposition (abelianModelGrading R m n) :=
  Superalgebra.instDecompositionProdGrading R (Fin m → R) (Fin n → R)
/-- Trivial-bracket `LieSuperalgebra` structure on `AbelianModel R m n`. -/
instance instLieSuperalgebraAbelianModel (R : Type*) [CommRing R] (m n : ℕ) :
    LieSuperalgebra R (abelianModelGrading R m n) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp
@[simp, grind =] theorem abelianModel_bracket_apply {R : Type*} [CommRing R] {m n : ℕ}
    (x y : AbelianModel R m n) :
    LieSuperalgebra.bracket (abelianModelGrading R m n) x y = 0 := rfl
/-- The canonical model `A(m | n)` is an abelian Lie superalgebra. -/
theorem isAbelian_abelianModel (R : Type*) [CommRing R] (m n : ℕ) :
    IsAbelian (abelianModelGrading R m n) := fun _ _ ↦ rfl

private def abelianModelEvenEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    ↥(abelianModelGrading R m n 0) ≃ₗ[R] (Fin m → R) :=
  { toFun := fun x ↦ x.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun u ↦ ⟨(u, 0), (Superalgebra.mem_prodGrading_zero_iff R _ _).mpr rfl⟩
    left_inv := fun x ↦ Subtype.ext <|
      Prod.ext rfl ((Superalgebra.mem_prodGrading_zero_iff R _ _).mp x.2).symm
    right_inv := fun _ ↦ rfl }
private def abelianModelOddEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    ↥(abelianModelGrading R m n 1) ≃ₗ[R] (Fin n → R) :=
  { toFun := fun x ↦ x.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun v ↦ ⟨(0, v), (Superalgebra.mem_prodGrading_one_iff R _ _).mpr rfl⟩
    left_inv := fun x ↦ Subtype.ext <|
      Prod.ext ((Superalgebra.mem_prodGrading_one_iff R _ _).mp x.2).symm rfl
    right_inv := fun _ ↦ rfl }
/-- Over any field `F`, `AbelianModel F m n` has superdimension `(m | n)`. -/
theorem hasSuperdim_abelianModel (F : Type*) [Field F] (m n : ℕ) :
    HasSuperdim F (abelianModelGrading F m n) m n :=
  ⟨(abelianModelEvenEquiv F m n).finrank_eq.trans (Module.finrank_fin_fun F),
   (abelianModelOddEquiv F m n).finrank_eq.trans (Module.finrank_fin_fun F)⟩

/-- Canonical `R`-linear equivalence `(Fin m₁ → R) × (Fin m₂ → R) ≃ₗ[R] (Fin (m₁ + m₂) → R)`. -/
def finAddArrowEquiv (R : Type*) [Semiring R] (m₁ m₂ : ℕ) :
    ((Fin m₁ → R) × (Fin m₂ → R)) ≃ₗ[R] (Fin (m₁ + m₂) → R) :=
  { toFun := fun p ↦ Fin.addCases p.1 p.2
    map_add' := fun _ _ ↦ funext fun k ↦ by induction k using Fin.addCases <;> simp
    map_smul' := fun _ _ ↦ funext fun k ↦ by induction k using Fin.addCases <;> simp
    invFun := fun w ↦ (fun i ↦ w (Fin.castAdd m₂ i), fun j ↦ w (Fin.natAdd m₁ j))
    left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    right_inv := fun _ ↦ funext fun k ↦ by induction k using Fin.addCases <;> simp }
/-- Canonical `R`-linear interchange `(A × B) × (C × D) ≃ₗ[R] (A × C) × (B × D)`. -/
def prodInterchangeLinearEquiv (R : Type*) {A B C D : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] :
    ((A × B) × (C × D)) ≃ₗ[R] ((A × C) × (B × D)) :=
  { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)), map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical Lie superalgebra isomorphism `A(m₁ | n₁) × A(m₂ | n₂) ≃ A(m₁ + m₂ | n₁ + n₂)`. -/
def abelianModelAddEquiv (R : Type*) [CommRing R] (m₁ n₁ m₂ n₂ : ℕ) :
    Equiv (prodSuperGrading (abelianModelGrading R m₁ n₁) (abelianModelGrading R m₂ n₂))
      (abelianModelGrading R (m₁ + m₂) (n₁ + n₂)) where
  toLinearEquiv := (prodInterchangeLinearEquiv R).trans
    ((finAddArrowEquiv R m₁ m₂).prodCongr (finAddArrowEquiv R n₁ n₂))
  isHomogeneous_zero := TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rw [add_zero]
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases mem_prodSuperGrading_iff.mp hx with ⟨hx1, hx2⟩
    · apply (Superalgebra.mem_prodGrading_zero_iff R _ _).mpr
      change finAddArrowEquiv R n₁ n₂ (x.1.2, x.2.2) = 0
      rw [(Superalgebra.mem_prodGrading_zero_iff R _ _).mp hx1,
        (Superalgebra.mem_prodGrading_zero_iff R _ _).mp hx2, Prod.mk_zero_zero, map_zero]
    · apply (Superalgebra.mem_prodGrading_one_iff R _ _).mpr
      change finAddArrowEquiv R m₁ m₂ (x.1.1, x.2.1) = 0
      rw [(Superalgebra.mem_prodGrading_one_iff R _ _).mp hx1,
        (Superalgebra.mem_prodGrading_one_iff R _ _).mp hx2, Prod.mk_zero_zero, map_zero]
  map_bracket' _ _ := by
    rw [prod_bracket_apply, abelianModel_bracket_apply, abelianModel_bracket_apply,
      abelianModel_bracket_apply, Prod.mk_zero_zero, map_zero]

/-- Canonical `R`-linear equivalence `M ≃ₗ[R] ↥(ℳ 0) × ↥(ℳ 1)`. -/
def superspaceProdEquiv {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] : M ≃ₗ[R] ↥(ℳ 0) × ↥(ℳ 1) :=
  { toFun := fun x ↦ (⟨Superalgebra.proj ℳ 0 x, Superalgebra.proj_mem ℳ 0 x⟩,
      ⟨Superalgebra.proj ℳ 1 x, Superalgebra.proj_mem ℳ 1 x⟩)
    map_add' := fun x y ↦ Prod.ext (Subtype.ext (map_add (Superalgebra.proj ℳ 0) x y))
      (Subtype.ext (map_add (Superalgebra.proj ℳ 1) x y))
    map_smul' := fun r x ↦ Prod.ext (Subtype.ext (map_smul (Superalgebra.proj ℳ 0) r x))
      (Subtype.ext (map_smul (Superalgebra.proj ℳ 1) r x))
    invFun := fun y ↦ y.1.1 + y.2.1
    left_inv := fun x ↦ Superalgebra.proj_zero_add_proj_one ℳ x
    right_inv := fun y ↦ Prod.ext
      (Subtype.ext <| by change Superalgebra.proj ℳ 0 (y.1.1 + y.2.1) = y.1.1; rw [map_add,
        Superalgebra.proj_of_mem_same ℳ y.1.2, Superalgebra.proj_of_mem_ne ℳ y.2.2 (by decide),
        add_zero])
      (Subtype.ext <| by change Superalgebra.proj ℳ 1 (y.1.1 + y.2.1) = y.2.1; rw [map_add,
        Superalgebra.proj_of_mem_ne ℳ y.1.2 (by decide), Superalgebra.proj_of_mem_same ℳ y.2.2,
        zero_add]) }

/-- Every finite-dimensional `(m | n)`-dimensional abelian Lie superalgebra over `F` is isomorphic
to `AbelianModel F m n`. -/
noncomputable def equivAbelianModelOfIsAbelian {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] (ℒ : ZMod 2 → Submodule F L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] {m n : ℕ}
    (hAb : IsAbelian ℒ) (hDim : HasSuperdim F ℒ m n) : Equiv ℒ (abelianModelGrading F m n) :=
  let e₀ := LinearEquiv.ofFinrankEq (↥(ℒ 0)) (Fin m → F)
    (hDim.1.trans (Module.finrank_fin_fun F).symm)
  let e₁ := LinearEquiv.ofFinrankEq (↥(ℒ 1)) (Fin n → F)
    (hDim.2.trans (Module.finrank_fin_fun F).symm)
  ⟨(superspaceProdEquiv ℒ).trans (e₀.prodCongr e₁),
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rw [add_zero]; rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · apply (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr
        change e₁ ⟨Superalgebra.proj ℒ 1 x, Superalgebra.proj_mem ℒ 1 x⟩ = 0
        rw [show (⟨Superalgebra.proj ℒ 1 x, Superalgebra.proj_mem ℒ 1 x⟩ : ↥(ℒ 1)) = 0 from
          Subtype.ext (Superalgebra.proj_of_mem_ne ℒ hx (by decide)), map_zero]
      · apply (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
        change e₀ ⟨Superalgebra.proj ℒ 0 x, Superalgebra.proj_mem ℒ 0 x⟩ = 0
        rw [show (⟨Superalgebra.proj ℒ 0 x, Superalgebra.proj_mem ℒ 0 x⟩ : ↥(ℒ 0)) = 0 from
          Subtype.ext (Superalgebra.proj_of_mem_ne ℒ hx (by decide)), map_zero],
    fun x y ↦ by rw [hAb x y, map_zero, abelianModel_bracket_apply]⟩
/-- Existence of an isomorphism `ℒ ≃ A(m | n)` for any `(m | n)`-dimensional abelian Lie
superalgebra over `F`. -/
theorem nonempty_equivAbelianModel_of_isAbelian {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] (ℒ : ZMod 2 → Submodule F L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] {m n : ℕ}
    (hAb : IsAbelian ℒ) (hDim : HasSuperdim F ℒ m n) :
    Nonempty (Equiv ℒ (abelianModelGrading F m n)) := ⟨equivAbelianModelOfIsAbelian ℒ hAb hDim⟩
end AbelianModel
end Papers.arxiv_2209_09514
