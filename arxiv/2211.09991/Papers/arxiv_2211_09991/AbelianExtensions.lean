module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2211_09991.Deformations

/-!
# Abelian Extensions of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 5 (Definitions 5.1–5.2 and Propositions 5.3–5.8) of Li and Wang
(`arXiv:2211.09991`), establishing the classification of isomorphism classes of abelian extensions
of a modified Rota–Baxter Leibniz algebra `(L, [·, ·]_L, K)` by `(V, [·, ·]_V, K_V)` (with trivial
bracket on `V`) in terms of the second cohomology group `H^2_MLeib(L, V)`.

## Main declarations

- `AbelianLeibniz`, `isModifiedRotaBaxterOp_abelianLeibniz`: equips an `R`-module `V` with the
  trivial left Leibniz bracket `⁅u, v⁆ = 0` and shows that any `R`-linear endomorphism `K_V` is a
  modified Rota–Baxter operator of weight `wt`.
- `AbelianExtension`: Definition 5.1 of an abelian extension
  `0 → (V, [·, ·]_V, K_V) →^i (E, [·, ·]_E, K_E) →^p (L, [·, ·]_L, K) → 0`.
- `AbelianExtensionIso`, `AreIsomorphicAbelianExtensions`,
  `areIsomorphicAbelianExtensions_equivalence`: Definition 5.2 of isomorphism of abelian extensions
  and its equivalence relation.
- `sectionRep`: Proposition 5.3 constructing the induced `ModifiedRotaBaxterRep R V wt K` from a
  linear section `s : L →ₗ[R] E`.
- `sectionCocycle`, `sectionCocycle_mem_mLeibCocycle`: Proposition 5.4 showing that
  `ψ(x, y) = ⁅s x, s y⁆ - s ⁅x, y⁆` and `χ(x) = K_E(s x) - s(K x)` form a `2`-cocycle in
  `MLeibCocycle hK (sectionRep E s hs) 2`.
- `sectionRep_eq_of_sections`, `sectionCohomologyClass_eq_of_sectionRep_eq`: Proposition 5.5
  showing independence of the induced representation and cohomology class from the section.
- `sectionRep_comp_iso`, `sectionCohomologyClass_eq_of_iso`: Proposition 5.6 showing that
  isomorphic abelian extensions induce the same representation and cohomology class.
- `cocycleOp`, `cocycleOp_isModifiedRotaBaxterOp`, `cocycleAbelianExtension`, `canonicalSection`:
  Proposition 5.7 constructing the split abelian extension on `L × V` from a `2`-cocycle.
- `cohomologous_cocycleAbelianExtension_iso`: Proposition 5.8 showing that cohomologous
  `2`-cocycles yield isomorphic abelian extensions via `LeibnizBimodule.shearCocycleEquiv`.
- `abelianExtensionEquivHMLeib2`: classification bijection `Equiv` over a field `R` between
  isomorphism classes of abelian extensions inducing `rep` and `HMLeib2 hK rep`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v w w₁ w₂ w₃

/-! ### Abelian modified Rota–Baxter Leibniz algebras `(V, 0, K_V)` -/

section AbelianLeibnizAlgebra

/-- Type synonym equipping an additive commutative group (or `R`-module) `V` with the trivial
left Leibniz bracket `⁅u, v⁆ = 0`. -/
def AbelianLeibniz (V : Type w) : Type w := V

namespace AbelianLeibniz

/-- Canonical equivalence from `V` to `AbelianLeibniz V`. -/
def ofAbelian (V : Type w) : V ≃ AbelianLeibniz V := Equiv.refl V

/-- Canonical equivalence from `AbelianLeibniz V` to `V`. -/
def toAbelian (V : Type w) : AbelianLeibniz V ≃ V := Equiv.refl V

@[simp] theorem ofAbelian_toAbelian (V : Type w) (u : AbelianLeibniz V) :
    ofAbelian V (toAbelian V u) = u := rfl

@[simp] theorem toAbelian_ofAbelian (V : Type w) (v : V) :
    toAbelian V (ofAbelian V v) = v := rfl

instance instAddCommGroup (V : Type w) [AddCommGroup V] : AddCommGroup (AbelianLeibniz V) :=
  inferInstanceAs (AddCommGroup V)

instance instModule (R : Type u) (V : Type w) [Semiring R] [AddCommGroup V] [Module R V] :
    Module R (AbelianLeibniz V) :=
  inferInstanceAs (Module R V)

@[simp] theorem ofAbelian_zero (V : Type w) [AddCommGroup V] :
    ofAbelian V 0 = (0 : AbelianLeibniz V) := rfl

@[simp] theorem toAbelian_zero (V : Type w) [AddCommGroup V] :
    toAbelian V (0 : AbelianLeibniz V) = 0 := rfl

@[simp] theorem ofAbelian_add (V : Type w) [AddCommGroup V] (v₁ v₂ : V) :
    ofAbelian V (v₁ + v₂) = ofAbelian V v₁ + ofAbelian V v₂ := rfl

@[simp] theorem toAbelian_add (V : Type w) [AddCommGroup V] (u₁ u₂ : AbelianLeibniz V) :
    toAbelian V (u₁ + u₂) = toAbelian V u₁ + toAbelian V u₂ := rfl

@[simp] theorem ofAbelian_smul (R : Type u) (V : Type w) [Semiring R] [AddCommGroup V]
    [Module R V] (r : R) (v : V) :
    ofAbelian V (r • v) = r • ofAbelian V v := rfl

@[simp] theorem toAbelian_smul (R : Type u) (V : Type w) [Semiring R] [AddCommGroup V]
    [Module R V] (r : R) (u : AbelianLeibniz V) :
    toAbelian V (r • u) = r • toAbelian V u := rfl

/-- Trivial bracket `⁅u, v⁆ = 0` on `AbelianLeibniz V`. -/
instance instBracket (V : Type w) [AddCommGroup V] :
    Bracket (AbelianLeibniz V) (AbelianLeibniz V) where
  bracket _ _ := 0

@[simp] theorem bracket_apply {V : Type w} [AddCommGroup V] (u v : AbelianLeibniz V) :
    ⁅u, v⁆ = 0 := rfl

instance instLeftLeibnizRing (V : Type w) [AddCommGroup V] :
    LeftLeibnizRing (AbelianLeibniz V) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

instance instLeftLeibnizAlgebra (R : Type u) (V : Type w) [CommRing R] [AddCommGroup V]
    [Module R V] : LeftLeibnizAlgebra R (AbelianLeibniz V) where
  toModule := inferInstanceAs (Module R (AbelianLeibniz V))
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

/-- View an `R`-linear endomorphism `K_V : V →ₗ[R] V` as an `R`-linear endomorphism of
`AbelianLeibniz V`. -/
def op (V : Type w) {R : Type u} [Semiring R] [AddCommGroup V] [Module R V]
    (K_V : V →ₗ[R] V) : AbelianLeibniz V →ₗ[R] AbelianLeibniz V where
  toFun u := ofAbelian V (K_V (toAbelian V u))
  map_add' u v := map_add K_V (toAbelian V u) (toAbelian V v)
  map_smul' r u := map_smul K_V r (toAbelian V u)

@[simp] theorem op_apply {R : Type u} {V : Type w} [Semiring R] [AddCommGroup V] [Module R V]
    (K_V : V →ₗ[R] V) (u : AbelianLeibniz V) :
    op V K_V u = ofAbelian V (K_V (toAbelian V u)) := rfl

end AbelianLeibniz

/-- Any `R`-linear endomorphism `K_V : V →ₗ[R] V` is a modified Rota–Baxter operator of arbitrary
weight `wt : R` on `AbelianLeibniz V`. -/
theorem isModifiedRotaBaxterOp_abelianLeibniz {R : Type u} {V : Type w} [CommRing R]
    [AddCommGroup V] [Module R V] (wt : R) (K_V : V →ₗ[R] V) :
    IsModifiedRotaBaxterOp wt (AbelianLeibniz.op V K_V) := by
  intro u v
  simp only [AbelianLeibniz.bracket_apply, map_zero, add_zero, smul_zero]

end AbelianLeibnizAlgebra

/-! ### Definition 5.1 & Definition 5.2: Abelian extensions and their isomorphisms -/

section Extensions

/-- Definition 5.1: An abelian extension of a modified Rota–Baxter Leibniz algebra `(L, K)` of
weight `wt` by `(V, K_V)` (with trivial bracket on `V`) is a short exact sequence
`0 → (AbelianLeibniz V, K_V) →^i (E, K_E) →^p (L, K) → 0` of modified Rota–Baxter Leibniz
algebras. -/
structure AbelianExtension (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (wt : R) (K : L →ₗ[R] L) (K_V : V →ₗ[R] V) where
  /-- Underlying carrier type `E` of the extension algebra. -/
  E : Type w₁
  /-- Left Leibniz ring structure on `E`. -/
  instLeftLeibnizRing : LeftLeibnizRing E
  /-- Left Leibniz `R`-algebra structure on `E`. -/
  instLeftLeibnizAlgebra : LeftLeibnizAlgebra R E
  /-- Modified Rota–Baxter operator `K_E : E →ₗ[R] E`. -/
  K_E : E →ₗ[R] E
  /-- `K_E` is a modified Rota–Baxter operator of weight `wt`. -/
  isModifiedRotaBaxterOp_K_E : IsModifiedRotaBaxterOp wt K_E
  /-- Inclusion morphism `i : (AbelianLeibniz V, K_V) → (E, K_E)`. -/
  i : ModifiedRotaBaxterHom R (AbelianLeibniz.op V K_V) K_E
  /-- Projection morphism `p : (E, K_E) → (L, K)`. -/
  p : ModifiedRotaBaxterHom R K_E K
  /-- Exactness at `V`: `i` is injective. -/
  i_injective : Function.Injective i
  /-- Exactness at `L`: `p` is surjective. -/
  p_surjective : Function.Surjective p
  /-- Exactness at `E`: `range(i) = ker(p)`. -/
  range_i_eq_ker_p : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap

attribute [instance] AbelianExtension.instLeftLeibnizRing AbelianExtension.instLeftLeibnizAlgebra

namespace AbelianExtension

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}

/-- Inclusion `V →ₗ[R] ext.E` obtained by composing `ext.i` with `AbelianLeibniz.ofAbelian V`. -/
def incl (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) : V →ₗ[R] ext.E where
  toFun v := ext.i (AbelianLeibniz.ofAbelian V v)
  map_add' _ _ := ext.i.toLeibnizHom.map_add _ _
  map_smul' r _ := ext.i.toLeibnizHom.map_smul r _

@[simp] theorem incl_apply (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (v : V) :
    ext.incl v = ext.i (AbelianLeibniz.ofAbelian V v) := rfl

theorem incl_injective (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) :
    Function.Injective ext.incl :=
  ext.i_injective.comp (AbelianLeibniz.ofAbelian V).injective

@[simp] theorem p_zero (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) :
    ext.p 0 = 0 :=
  ext.p.toLeibnizHom.map_zero

@[simp] theorem p_add (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (x y : ext.E) :
    ext.p (x + y) = ext.p x + ext.p y :=
  ext.p.toLeibnizHom.map_add x y

@[simp] theorem p_sub (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (x y : ext.E) :
    ext.p (x - y) = ext.p x - ext.p y :=
  ext.p.toLeibnizHom.map_sub x y

@[simp] theorem p_smul (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (r : R) (x : ext.E) :
    ext.p (r • x) = r • ext.p x :=
  ext.p.toLeibnizHom.map_smul r x

@[simp] theorem p_i (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (u : AbelianLeibniz V) : ext.p (ext.i u) = 0 := by
  have hmem : ext.i u ∈ LinearMap.range ext.i.toLinearMap := ⟨u, rfl⟩
  rw [ext.range_i_eq_ker_p, LinearMap.mem_ker] at hmem
  exact hmem

theorem p_incl (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (v : V) :
    ext.p (ext.incl v) = 0 :=
  ext.p_i (AbelianLeibniz.ofAbelian V v)

theorem lie_incl_incl (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (u v : V) : ⁅ext.incl u, ext.incl v⁆ = 0 := by
  rw [incl_apply, incl_apply, ← ext.i.map_lie, AbelianLeibniz.bracket_apply]
  exact ext.i.toLeibnizHom.map_zero

theorem K_E_incl (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (v : V) :
    ext.K_E (ext.incl v) = ext.incl (K_V v) := by
  rw [incl_apply, ← ext.i.map_op, AbelianLeibniz.op_apply, AbelianLeibniz.toAbelian_ofAbelian,
    incl_apply]

theorem exists_incl_eq_of_p_eq_zero (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    {e : ext.E} (he : ext.p e = 0) : ∃ v : V, ext.incl v = e := by
  have hmem : e ∈ LinearMap.ker ext.p.toLinearMap := he
  rw [← ext.range_i_eq_ker_p, LinearMap.mem_range] at hmem
  obtain ⟨u, rfl⟩ := hmem
  exact ⟨AbelianLeibniz.toAbelian V u, rfl⟩

theorem exists_incl_eq_sub_of_p_eq (ext : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    {e₁ e₂ : ext.E} (he : ext.p e₁ = ext.p e₂) : ∃ v : V, ext.incl v = e₁ - e₂ :=
  ext.exists_incl_eq_of_p_eq_zero (by rw [p_sub, sub_eq_zero]; exact he)

end AbelianExtension

/-- Definition 5.2: An isomorphism between two abelian extensions `E₁` and `E₂` of `(L, K)` by
`(V, K_V)` is an isomorphism `ζ : ModifiedRotaBaxterEquiv R E₁.K_E E₂.K_E` of modified
Rota–Baxter Leibniz algebras commuting with the inclusions (`ζ ∘ i₁ = i₂`) and projections
(`p₂ ∘ ζ = p₁`). -/
@[ext]
structure AbelianExtensionIso {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}
    (E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V) where
  /-- Underlying isomorphism of modified Rota–Baxter Leibniz algebras. -/
  toModifiedRotaBaxterEquiv : ModifiedRotaBaxterEquiv R E₁.K_E E₂.K_E
  /-- Commutation with the inclusion morphisms: `ζ (i₁ v) = i₂ v`. -/
  map_i' : ∀ v : AbelianLeibniz V, toModifiedRotaBaxterEquiv (E₁.i v) = E₂.i v
  /-- Commutation with the projection morphisms: `p₂ (ζ e) = p₁ e`. -/
  map_p' : ∀ e : E₁.E, E₂.p (toModifiedRotaBaxterEquiv e) = E₁.p e

namespace AbelianExtensionIso

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}
variable {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
variable {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
variable {E₃ : AbelianExtension.{u, v, w, w₃} R L V wt K K_V}

instance instEquivLike : EquivLike (AbelianExtensionIso E₁ E₂) E₁.E E₂.E where
  coe ζ := ζ.toModifiedRotaBaxterEquiv
  inv ζ := ζ.toModifiedRotaBaxterEquiv.symm
  left_inv ζ := ζ.toModifiedRotaBaxterEquiv.left_inv
  right_inv ζ := ζ.toModifiedRotaBaxterEquiv.right_inv
  coe_injective' ζ₁ ζ₂ h₁ _ := by
    cases ζ₁; cases ζ₂; congr
    exact DFunLike.ext _ _ (congrFun h₁)

@[simp] theorem toModifiedRotaBaxterEquiv_apply (ζ : AbelianExtensionIso E₁ E₂) (e : E₁.E) :
    ζ.toModifiedRotaBaxterEquiv e = ζ e := rfl

@[simp] theorem map_i (ζ : AbelianExtensionIso E₁ E₂) (u : AbelianLeibniz V) :
    ζ (E₁.i u) = E₂.i u :=
  ζ.map_i' u

theorem map_incl (ζ : AbelianExtensionIso E₁ E₂) (v : V) :
    ζ (E₁.incl v) = E₂.incl v :=
  ζ.map_i' (AbelianLeibniz.ofAbelian V v)

@[simp] theorem map_p (ζ : AbelianExtensionIso E₁ E₂) (e : E₁.E) :
    E₂.p (ζ e) = E₁.p e :=
  ζ.map_p' e

@[simp] theorem map_lie (ζ : AbelianExtensionIso E₁ E₂) (x y : E₁.E) :
    ζ ⁅x, y⁆ = ⁅ζ x, ζ y⁆ :=
  ζ.toModifiedRotaBaxterEquiv.map_lie x y

@[simp] theorem map_op (ζ : AbelianExtensionIso E₁ E₂) (e : E₁.E) :
    ζ (E₁.K_E e) = E₂.K_E (ζ e) :=
  ζ.toModifiedRotaBaxterEquiv.map_op e

@[simp] theorem map_add (ζ : AbelianExtensionIso E₁ E₂) (x y : E₁.E) :
    ζ (x + y) = ζ x + ζ y :=
  ζ.toModifiedRotaBaxterEquiv.toLeibnizEquiv.map_add x y

@[simp] theorem map_sub (ζ : AbelianExtensionIso E₁ E₂) (x y : E₁.E) :
    ζ (x - y) = ζ x - ζ y :=
  ζ.toModifiedRotaBaxterEquiv.toLeibnizEquiv.map_sub x y

/-- Identity isomorphism on an abelian extension `E₁`. -/
def refl (E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) :
    AbelianExtensionIso E₁ E₁ where
  toModifiedRotaBaxterEquiv := ModifiedRotaBaxterEquiv.refl E₁.K_E
  map_i' _ := rfl
  map_p' _ := rfl

@[simp] theorem refl_apply (E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (e : E₁.E) :
    refl E₁ e = e := rfl

/-- Inverse of an isomorphism of abelian extensions. -/
def symm (ζ : AbelianExtensionIso E₁ E₂) : AbelianExtensionIso E₂ E₁ where
  toModifiedRotaBaxterEquiv := ζ.toModifiedRotaBaxterEquiv.symm
  map_i' u := ζ.toModifiedRotaBaxterEquiv.injective <|
    (ζ.toModifiedRotaBaxterEquiv.apply_symm_apply (E₂.i u)).trans (ζ.map_i u).symm
  map_p' e₂ := by
    have h := ζ.map_p (ζ.toModifiedRotaBaxterEquiv.symm e₂)
    change E₂.p (ζ.toModifiedRotaBaxterEquiv (ζ.toModifiedRotaBaxterEquiv.symm e₂)) =
      E₁.p (ζ.toModifiedRotaBaxterEquiv.symm e₂) at h
    rw [ζ.toModifiedRotaBaxterEquiv.apply_symm_apply] at h
    exact h.symm

@[simp] theorem symm_apply_apply (ζ : AbelianExtensionIso E₁ E₂) (e : E₁.E) :
    ζ.symm (ζ e) = e := by
  exact ζ.toModifiedRotaBaxterEquiv.symm_apply_apply e

@[simp] theorem apply_symm_apply (ζ : AbelianExtensionIso E₁ E₂) (e : E₂.E) :
    ζ (ζ.symm e) = e := by
  exact ζ.toModifiedRotaBaxterEquiv.apply_symm_apply e

/-- Composition of isomorphisms of abelian extensions. -/
def trans (ζ₁ : AbelianExtensionIso E₁ E₂) (ζ₂ : AbelianExtensionIso E₂ E₃) :
    AbelianExtensionIso E₁ E₃ where
  toModifiedRotaBaxterEquiv :=
    { toLeibnizEquiv :=
        ζ₁.toModifiedRotaBaxterEquiv.toLeibnizEquiv.trans
          ζ₂.toModifiedRotaBaxterEquiv.toLeibnizEquiv
      map_op' := fun e ↦ by
        change ζ₂ (ζ₁ (E₁.K_E e)) = E₃.K_E (ζ₂ (ζ₁ e))
        rw [ζ₁.map_op, ζ₂.map_op] }
  map_i' u := by
    change ζ₂ (ζ₁ (E₁.i u)) = E₃.i u
    rw [ζ₁.map_i, ζ₂.map_i]
  map_p' e := by
    change E₃.p (ζ₂ (ζ₁ e)) = E₁.p e
    rw [ζ₂.map_p, ζ₁.map_p]

@[simp] theorem trans_apply (ζ₁ : AbelianExtensionIso E₁ E₂) (ζ₂ : AbelianExtensionIso E₂ E₃)
    (e : E₁.E) : (ζ₁.trans ζ₂) e = ζ₂ (ζ₁ e) := rfl

end AbelianExtensionIso

/-- Two abelian extensions of `(L, K)` by `(V, K_V)` are isomorphic if there exists an
`AbelianExtensionIso` between them. -/
def AreIsomorphicAbelianExtensions {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}
    (E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V) : Prop :=
  Nonempty (AbelianExtensionIso E₁ E₂)

/-- `AreIsomorphicAbelianExtensions` is an equivalence relation. -/
theorem areIsomorphicAbelianExtensions_equivalence {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (wt : R) (K : L →ₗ[R] L) (K_V : V →ₗ[R] V) :
    Equivalence (AreIsomorphicAbelianExtensions (R := R) (L := L) (V := V) (wt := wt)
      (K := K) (K_V := K_V)) where
  refl E := ⟨AbelianExtensionIso.refl E⟩
  symm := fun ⟨ζ⟩ ↦ ⟨ζ.symm⟩
  trans := fun ⟨ζ₁⟩ ⟨ζ₂⟩ ↦ ⟨ζ₁.trans ζ₂⟩

/-- Setoid of abelian extensions modulo `AreIsomorphicAbelianExtensions`. -/
def AbelianExtension.setoid (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (wt : R) (K : L →ₗ[R] L) (K_V : V →ₗ[R] V) :
    Setoid (AbelianExtension.{u, v, w, w₁} R L V wt K K_V) where
  r := AreIsomorphicAbelianExtensions
  iseqv := areIsomorphicAbelianExtensions_equivalence wt K K_V

end Extensions

/-! ### Proposition 5.3 & Proposition 5.4: Induced representation and `2`-cocycle from a section -/

section SectionsAndCocycles

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}

/-- Unique preimage in `V` of an element in `ker E.p`. -/
noncomputable def liftKerP (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (e : E.E) (he : E.p e = 0) : V :=
  Classical.choose (E.exists_incl_eq_of_p_eq_zero he)

theorem incl_liftKerP (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (e : E.E) (he : E.p e = 0) :
    E.incl (liftKerP E e he) = e :=
  Classical.choose_spec (E.exists_incl_eq_of_p_eq_zero he)

/-- Left action `ρ^L(x) v` determined by a linear section `s` via
`E.incl (sectionLact E s hs x v) = ⁅s x, E.incl v⁆`. -/
noncomputable def sectionLact (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) : L →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x v ↦ liftKerP E ⁅s x, E.incl v⁆ (by simp [hs]))
    (fun x₁ x₂ v ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.add_lie])
    (fun r x v ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.smul_lie])
    (fun x v₁ v₂ ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.lie_add])
    (fun r x v ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.lie_smul])

/-- Right action `ρ^R(v) x` determined by a linear section `s` via
`E.incl (sectionRact E s hs v x) = ⁅E.incl v, s x⁆`. -/
noncomputable def sectionRact (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) : V →ₗ[R] L →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun v x ↦ liftKerP E ⁅E.incl v, s x⁆ (by simp [hs]))
    (fun v₁ v₂ x ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.add_lie])
    (fun r v x ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.smul_lie])
    (fun v x₁ x₂ ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.lie_add])
    (fun r v x ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.lie_smul])

theorem incl_sectionLact (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x : L) (v : V) :
    E.incl (sectionLact E s hs x v) = ⁅s x, E.incl v⁆ := by
  dsimp only [sectionLact, LinearMap.mk₂_apply]
  exact incl_liftKerP E _ _

theorem incl_sectionRact (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (v : V) (x : L) :
    E.incl (sectionRact E s hs v x) = ⁅E.incl v, s x⁆ := by
  dsimp only [sectionRact, LinearMap.mk₂_apply]
  exact incl_liftKerP E _ _

/-- Bilinear `2`-cochain `ψ : L →ₗ[R] L →ₗ[R] V` determined by a linear section `s` via
`E.incl (sectionPsi E s hs x y) = ⁅s x, s y⁆ - s ⁅x, y⁆`. -/
noncomputable def sectionPsi (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) : L →ₗ[R] L →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x y ↦ liftKerP E (⁅s x, s y⁆ - s ⁅x, y⁆) (by simp [hs]))
    (fun x₁ x₂ y ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.add_lie]
      abel)
    (fun r x y ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.smul_lie, smul_sub])
    (fun x y₁ y₂ ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_add, LeftLeibnizRing.lie_add]
      abel)
    (fun r x y ↦ E.incl_injective <| by
      simp only [incl_liftKerP, map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub])

/-- Linear `1`-cochain `χ : L →ₗ[R] V` determined by a linear section `s` via
`E.incl (sectionChi E s hs x) = E.K_E (s x) - s (K x)`. -/
noncomputable def sectionChi (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) : L →ₗ[R] V where
  toFun x := liftKerP E (E.K_E (s x) - s (K x)) (by simp [hs])
  map_add' x y := E.incl_injective <| by
    simp only [incl_liftKerP, map_add]
    abel
  map_smul' r x := E.incl_injective <| by
    simp only [incl_liftKerP, map_smul, RingHom.id_apply, smul_sub]

theorem incl_sectionPsi (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x y : L) :
    E.incl (sectionPsi E s hs x y) = ⁅s x, s y⁆ - s ⁅x, y⁆ := by
  dsimp only [sectionPsi, LinearMap.mk₂_apply]
  exact incl_liftKerP E _ _

theorem incl_sectionChi (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x : L) :
    E.incl (sectionChi E s hs x) = E.K_E (s x) - s (K x) := by
  dsimp only [sectionChi, LinearMap.coe_mk, AddHom.coe_mk]
  exact incl_liftKerP E _ _

private theorem lie_s_bracket_incl (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x y : L) (v : V) :
    ⁅s ⁅x, y⁆, E.incl v⁆ = ⁅⁅s x, s y⁆, E.incl v⁆ := by
  have hsub : s ⁅x, y⁆ = ⁅s x, s y⁆ - E.incl (sectionPsi E s hs x y) := by
    rw [incl_sectionPsi]
    abel
  rw [hsub, LeftLeibnizRing.sub_lie, E.lie_incl_incl, sub_zero]

private theorem lie_incl_s_bracket (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (v : V) (x y : L) :
    ⁅E.incl v, s ⁅x, y⁆⁆ = ⁅E.incl v, ⁅s x, s y⁆⁆ := by
  have hsub : s ⁅x, y⁆ = ⁅s x, s y⁆ - E.incl (sectionPsi E s hs x y) := by
    rw [incl_sectionPsi]
    abel
  rw [hsub, LeftLeibnizRing.lie_sub, E.lie_incl_incl, sub_zero]

private theorem lie_s_K_incl (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x : L) (v : V) :
    ⁅s (K x), E.incl v⁆ = ⁅E.K_E (s x), E.incl v⁆ := by
  have hsub : s (K x) = E.K_E (s x) - E.incl (sectionChi E s hs x) := by
    rw [incl_sectionChi]
    abel
  rw [hsub, LeftLeibnizRing.sub_lie, E.lie_incl_incl, sub_zero]

private theorem lie_incl_s_K (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (v : V) (x : L) :
    ⁅E.incl v, s (K x)⁆ = ⁅E.incl v, E.K_E (s x)⁆ := by
  have hsub : s (K x) = E.K_E (s x) - E.incl (sectionChi E s hs x) := by
    rw [incl_sectionChi]
    abel
  rw [hsub, LeftLeibnizRing.lie_sub, E.lie_incl_incl, sub_zero]

/-- Proposition 5.3: A linear section `s : L →ₗ[R] E.E` of an abelian extension
`0 → (V, K_V) →^i (E, K_E) →^p (L, K) → 0` induces a representation `(V, ρ^L, ρ^R, K_V)` of
`(L, K)` of weight `wt`. -/
noncomputable def sectionRep (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    ModifiedRotaBaxterRep R V wt K where
  lact := sectionLact E s hs
  ract := sectionRact E s hs
  lact_lact x y v := E.incl_injective <| by
    simp only [map_add, incl_sectionLact]
    rw [lie_s_bracket_incl E s hs, leibniz_lie]
  lact_ract x y v := E.incl_injective <| by
    simp only [map_add, incl_sectionLact, incl_sectionRact]
    rw [lie_incl_s_bracket E s hs, leibniz_lie]
  ract_lie x y v := E.incl_injective <| by
    simp only [map_add, incl_sectionLact, incl_sectionRact]
    rw [lie_incl_s_bracket E s hs, leibniz_lie]
  opV := K_V
  lact_op x v := E.incl_injective <| by
    calc
      E.incl (sectionLact E s hs (K x) (K_V v))
        = ⁅s (K x), E.incl (K_V v)⁆ := incl_sectionLact E s hs (K x) (K_V v)
      _ = ⁅E.K_E (s x), E.K_E (E.incl v)⁆ := by
            rw [lie_s_K_incl E s hs, E.K_E_incl]
      _ = E.K_E (⁅E.K_E (s x), E.incl v⁆ + ⁅s x, E.K_E (E.incl v)⁆) +
            wt • ⁅s x, E.incl v⁆ :=
            E.isModifiedRotaBaxterOp_K_E (s x) (E.incl v)
      _ = E.K_E (⁅s (K x), E.incl v⁆ + ⁅s x, E.incl (K_V v)⁆) +
            wt • ⁅s x, E.incl v⁆ := by
            rw [← lie_s_K_incl E s hs, E.K_E_incl]
      _ = E.incl (K_V (sectionLact E s hs (K x) v + sectionLact E s hs x (K_V v)) +
            wt • sectionLact E s hs x v) := by
            rw [map_add E.incl,
              ← E.K_E_incl (sectionLact E s hs (K x) v + sectionLact E s hs x (K_V v)),
              map_add E.incl, incl_sectionLact, incl_sectionLact, map_smul E.incl,
              incl_sectionLact]
  ract_op x v := E.incl_injective <| by
    calc
      E.incl (sectionRact E s hs (K_V v) (K x))
        = ⁅E.incl (K_V v), s (K x)⁆ := incl_sectionRact E s hs (K_V v) (K x)
      _ = ⁅E.K_E (E.incl v), E.K_E (s x)⁆ := by
            rw [lie_incl_s_K E s hs, E.K_E_incl]
      _ = E.K_E (⁅E.K_E (E.incl v), s x⁆ + ⁅E.incl v, E.K_E (s x)⁆) +
            wt • ⁅E.incl v, s x⁆ :=
            E.isModifiedRotaBaxterOp_K_E (E.incl v) (s x)
      _ = E.K_E (⁅E.incl (K_V v), s x⁆ + ⁅E.incl v, s (K x)⁆) +
            wt • ⁅E.incl v, s x⁆ := by
            rw [← lie_incl_s_K E s hs, E.K_E_incl]
      _ = E.incl (K_V (sectionRact E s hs (K_V v) x + sectionRact E s hs v (K x)) +
            wt • sectionRact E s hs v x) := by
            rw [map_add E.incl,
              ← E.K_E_incl (sectionRact E s hs (K_V v) x + sectionRact E s hs v (K x)),
              map_add E.incl, incl_sectionRact, incl_sectionRact, map_smul E.incl,
              incl_sectionRact]

@[simp] theorem sectionRep_opV (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    (sectionRep E s hs).opV = K_V := rfl

theorem incl_sectionRep_lact (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (x : L) (v : V) :
    E.incl ((sectionRep E s hs).lact x v) = ⁅s x, E.incl v⁆ :=
  incl_sectionLact E s hs x v

theorem incl_sectionRep_ract (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (v : V) (x : L) :
    E.incl ((sectionRep E s hs).ract v x) = ⁅E.incl v, s x⁆ :=
  incl_sectionRact E s hs v x

/-- The `2`-cochain `(ψ, χ) ∈ C^2_MLeib(L, V)` determined by a linear section `s` of an abelian
extension. -/
noncomputable def sectionCocycle (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    MLeibCochain R L V 2 :=
  ((cochain2Equiv R L V).symm (sectionPsi E s hs),
    (cochain1Equiv R L V).symm (sectionChi E s hs))

/-- Proposition 5.4: The pair `(ψ, χ)` determined by a linear section `s` of an abelian extension
is a `2`-cocycle in `MLeibCocycle hK (sectionRep E s hs) 2`. -/
theorem sectionCocycle_mem_mLeibCocycle (hK : IsModifiedRotaBaxterOp wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    sectionCocycle E s hs ∈ MLeibCocycle hK (sectionRep E s hs) 2 := by
  rw [sectionCocycle, mem_mLeibCocycle_succ_iff]
  refine ⟨?_, ?_⟩
  · ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, FormalDeformation.leibnizCoboundary_two_apply_symm, zero_apply]
    apply E.incl_injective
    simp only [map_add, map_sub, map_zero, incl_sectionRep_lact, incl_sectionRep_ract,
      incl_sectionPsi, LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie]
    have hE := leibniz_lie (s (v 0)) (s (v 1)) (s (v 2))
    have hL := leibniz_lie (v 0) (v 1) (v 2)
    have hsL : s ⁅v 0, ⁅v 1, v 2⁆⁆ = s ⁅⁅v 0, v 1⁆, v 2⁆ + s ⁅v 1, ⁅v 0, v 2⁆⁆ := by
      rw [hL, map_add]
    calc
      ⁅s (v 0), ⁅s (v 1), s (v 2)⁆⁆ - ⁅s (v 0), s ⁅v 1, v 2⁆⁆ -
          (⁅s (v 1), ⁅s (v 0), s (v 2)⁆⁆ - ⁅s (v 1), s ⁅v 0, v 2⁆⁆) -
          (⁅⁅s (v 0), s (v 1)⁆, s (v 2)⁆ - ⁅s ⁅v 0, v 1⁆, s (v 2)⁆) -
          (⁅s ⁅v 0, v 1⁆, s (v 2)⁆ - s ⁅⁅v 0, v 1⁆, v 2⁆) -
          (⁅s (v 1), s ⁅v 0, v 2⁆⁆ - s ⁅v 1, ⁅v 0, v 2⁆⁆) +
          (⁅s (v 0), s ⁅v 1, v 2⁆⁆ - s ⁅v 0, ⁅v 1, v 2⁆⁆)
        = (⁅s (v 0), ⁅s (v 1), s (v 2)⁆⁆ -
            (⁅⁅s (v 0), s (v 1)⁆, s (v 2)⁆ + ⁅s (v 1), ⁅s (v 0), s (v 2)⁆⁆)) -
          (s ⁅v 0, ⁅v 1, v 2⁆⁆ - (s ⁅⁅v 0, v 1⁆, v 2⁆ + s ⁅v 1, ⁅v 0, v 2⁆⁆)) := by abel
      _ = 0 := by rw [hE, hsL, sub_self, sub_self, sub_zero]
  · apply (cochain2Equiv R L V).injective
    ext x y
    rw [FormalDeformation.opCoboundary_one_add_phiMap_two_apply_symm, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
    apply E.incl_injective
    simp only [map_add, map_sub, map_smul, map_zero, sectionRep_opV, ← E.K_E_incl,
      incl_sectionRep_lact, incl_sectionRep_ract, incl_sectionPsi, incl_sectionChi,
      LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie]
    have hE := E.isModifiedRotaBaxterOp_K_E (s x) (s y)
    have hsK : s ⁅K x, K y⁆ = s (K (⁅K x, y⁆ + ⁅x, K y⁆)) + wt • s ⁅x, y⁆ := by
      rw [hK x y, map_add, map_smul]
    have hχ : ⁅E.K_E (s x) - s (K x), E.K_E (s y) - s (K y)⁆ = 0 := by
      rw [← incl_sectionChi E s hs, ← incl_sectionChi E s hs, E.lie_incl_incl]
    calc
      ⁅s (K x), E.K_E (s y)⁆ - ⁅s (K x), s (K y)⁆ -
          (E.K_E ⁅s x, E.K_E (s y)⁆ - E.K_E ⁅s x, s (K y)⁆) +
          (⁅E.K_E (s x), s (K y)⁆ - ⁅s (K x), s (K y)⁆) -
        (E.K_E ⁅E.K_E (s x), s y⁆ - E.K_E ⁅s (K x), s y⁆) -
        (E.K_E (s ⁅K x, y⁆) - s (K ⁅K x, y⁆) + (E.K_E (s ⁅x, K y⁆) - s (K ⁅x, K y⁆))) +
        (⁅s (K x), s (K y)⁆ - s ⁅K x, K y⁆ -
          (E.K_E ⁅s (K x), s y⁆ - E.K_E (s ⁅K x, y⁆)) -
          (E.K_E ⁅s x, s (K y)⁆ - E.K_E (s ⁅x, K y⁆)) -
          wt • (⁅s x, s y⁆ - s ⁅x, y⁆))
        = (⁅E.K_E (s x), E.K_E (s y)⁆ -
            (E.K_E (⁅E.K_E (s x), s y⁆ + ⁅s x, E.K_E (s y)⁆) + wt • ⁅s x, s y⁆)) -
          (s ⁅K x, K y⁆ - (s (K (⁅K x, y⁆ + ⁅x, K y⁆)) + wt • s ⁅x, y⁆)) -
          ⁅E.K_E (s x) - s (K x), E.K_E (s y) - s (K y)⁆ := by
            simp only [map_add, smul_sub, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub]
            abel_nf
      _ = 0 := by simp only [hE, hsK, hχ, sub_self]

/-- The bundled `2`-cocycle in `MLeibCocycle hK (sectionRep E s hs) 2` induced by `s`. -/
noncomputable def sectionCocycleSub (hK : IsModifiedRotaBaxterOp wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    MLeibCocycle hK (sectionRep E s hs) 2 :=
  ⟨sectionCocycle E s hs, sectionCocycle_mem_mLeibCocycle hK E s hs⟩

/-- The cohomology class in `HMLeib2 hK (sectionRep E s hs)` induced by a linear section `s`. -/
noncomputable def sectionCohomologyClass (hK : IsModifiedRotaBaxterOp wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    HMLeib2 hK (sectionRep E s hs) :=
  mkMLeibCohomology hK (sectionRep E s hs) 1 (sectionCocycleSub hK E s hs)

end SectionsAndCocycles

/-! ### Proposition 5.5 & Proposition 5.6: Invariance under section change and isomorphism -/

section Invariance

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}

/-- Difference `γ : L →ₗ[R] V` of two linear sections `s₁, s₂` defined by
`E.incl (γ x) = s₁ x - s₂ x`. -/
noncomputable def sectionDiff (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) : L →ₗ[R] V where
  toFun x := liftKerP E (s₁ x - s₂ x) (by simp [hs₁, hs₂])
  map_add' x y := E.incl_injective <| by
    simp only [incl_liftKerP, map_add]
    abel
  map_smul' r x := E.incl_injective <| by
    simp only [incl_liftKerP, map_smul, RingHom.id_apply, smul_sub]

theorem incl_sectionDiff (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) (x : L) :
    E.incl (sectionDiff E s₁ hs₁ s₂ hs₂ x) = s₁ x - s₂ x := by
  dsimp only [sectionDiff, LinearMap.coe_mk, AddHom.coe_mk]
  exact incl_liftKerP E _ _

/-- Proposition 5.5 (i): Different choices of linear sections `s₁, s₂` of an abelian extension
induce the exact same `ModifiedRotaBaxterRep R V wt K`. -/
theorem sectionRep_eq_of_sections (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) :
    sectionRep E s₁ hs₁ = sectionRep E s₂ hs₂ := by
  ext x v
  · apply E.incl_injective
    have hs12 : s₁ x = s₂ x + E.incl (sectionDiff E s₁ hs₁ s₂ hs₂ x) := by
      rw [incl_sectionDiff]
      abel
    simp only [incl_sectionRep_lact]
    rw [hs12, LeftLeibnizRing.add_lie, E.lie_incl_incl, add_zero]
  · apply E.incl_injective
    have hs12 : s₁ v = s₂ v + E.incl (sectionDiff E s₁ hs₁ s₂ hs₂ v) := by
      rw [incl_sectionDiff]
      abel
    simp only [incl_sectionRep_ract]
    rw [hs12, LeftLeibnizRing.lie_add, E.lie_incl_incl, add_zero]
  · rfl

/-- Explicit coboundary formula for the difference of two section `2`-cocycles:
`sectionCocycle E s₁ hs₁ - sectionCocycle E s₂ hs₂ = d^1(γ, 0)` where
`E.incl (γ x) = s₁ x - s₂ x`. -/
theorem sectionCocycle_sub_eq_coboundary (hK : IsModifiedRotaBaxterOp wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) :
    sectionCocycle E s₁ hs₁ - sectionCocycle E s₂ hs₂ =
      mLeibCoboundary hK (sectionRep E s₁ hs₁) 1
        (((cochain1Equiv R L V).symm (sectionDiff E s₁ hs₁ s₂ hs₂), 0) :
          MLeibCochain R L V 1) := by
  let γ := sectionDiff E s₁ hs₁ s₂ hs₂
  rw [mLeibCoboundary_succ_apply]
  refine Prod.ext ?_ ?_
  · apply (cochain2Equiv R L V).injective
    ext x y
    rw [Prod.fst_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      cochain2Equiv_leibnizCoboundary_one, LinearEquiv.apply_symm_apply, LeibnizBimodule.d1_apply]
    simp only [sectionCocycle, LinearEquiv.apply_symm_apply]
    apply E.incl_injective
    have hs1 : ∀ a : L, s₁ a = s₂ a + E.incl (γ a) := fun a ↦ by
      rw [incl_sectionDiff]
      abel
    simp only [map_sub, map_add, incl_sectionPsi, incl_sectionRep_lact, incl_sectionRep_ract,
      incl_sectionDiff]
    rw [hs1 x, hs1 y]
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]
    abel_nf
    simp only [E.lie_incl_incl]
    abel_nf
  · apply (cochain1Equiv R L V).injective
    ext x
    simp only [Prod.snd_sub, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
      map_zero, neg_zero, zero_sub, LinearEquiv.apply_symm_apply, sectionCocycle]
    apply E.incl_injective
    have hs1 : ∀ a : L, s₁ a = s₂ a + E.incl (γ a) := fun a ↦ by
      rw [incl_sectionDiff]
      abel
    rw [map_sub, map_neg, incl_sectionChi, incl_sectionChi, cochain1Equiv_phiMap_one,
      LinearEquiv.apply_symm_apply, sectionRep_opV, map_sub, incl_sectionDiff]
    change E.K_E (s₁ x) - s₁ (K x) - (E.K_E (s₂ x) - s₂ (K x)) =
      -(s₁ (K x) - s₂ (K x) - E.incl (K_V (γ x)))
    rw [hs1 x, map_add, E.K_E_incl]
    abel_nf

/-- Proposition 5.5 (ii), coboundary form: `sectionCocycle E s₁ hs₁ - sectionCocycle E s₂ hs₂` lies
in `MLeibCoboundarySubmodule hK (sectionRep E s₁ hs₁) 1`. -/
theorem sectionCocycle_sub_mem_coboundary (hK : IsModifiedRotaBaxterOp wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) :
    sectionCocycle E s₁ hs₁ - sectionCocycle E s₂ hs₂ ∈
      MLeibCoboundarySubmodule hK (sectionRep E s₁ hs₁) 1 :=
  ⟨_, (sectionCocycle_sub_eq_coboundary hK E s₁ hs₁ s₂ hs₂).symm⟩

/-- Transport membership in `MLeibCocycle` across a propositional equality of representations. -/
theorem mem_mLeibCocycle_of_rep_eq {hK : IsModifiedRotaBaxterOp wt K}
    {rep₁ rep₂ : ModifiedRotaBaxterRep R V wt K}
    (hrep : rep₁ = rep₂) {n : ℕ} {c : MLeibCochain R L V n}
    (hc : c ∈ MLeibCocycle hK rep₁ n) :
    c ∈ MLeibCocycle hK rep₂ n := by
  subst hrep
  exact hc

/-- Proposition 5.5 (ii): Different linear sections `s₁, s₂` inducing the same representation
`rep` determine the same cohomology class in `HMLeib2 hK rep`. -/
theorem sectionCohomologyClass_eq_of_sectionRep_eq (hK : IsModifiedRotaBaxterOp wt K)
    {rep : ModifiedRotaBaxterRep R V wt K}
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s₁ : L →ₗ[R] E.E) (hs₁ : ∀ x : L, E.p (s₁ x) = x) (hrep₁ : sectionRep E s₁ hs₁ = rep)
    (s₂ : L →ₗ[R] E.E) (hs₂ : ∀ x : L, E.p (s₂ x) = x) (hrep₂ : sectionRep E s₂ hs₂ = rep) :
    mkMLeibCohomology hK rep 1
        ⟨sectionCocycle E s₁ hs₁,
          mem_mLeibCocycle_of_rep_eq hrep₁ (sectionCocycle_mem_mLeibCocycle hK E s₁ hs₁)⟩ =
      mkMLeibCohomology hK rep 1
        ⟨sectionCocycle E s₂ hs₂,
          mem_mLeibCocycle_of_rep_eq hrep₂ (sectionCocycle_mem_mLeibCocycle hK E s₂ hs₂)⟩ := by
  subst hrep₁
  rw [mkMLeibCohomology_eq_iff]
  refine ⟨(((cochain1Equiv R L V).symm (sectionDiff E s₁ hs₁ s₂ hs₂), 0) :
    MLeibCochain R L V 1), ?_⟩
  rw [← sectionCocycle_sub_eq_coboundary hK E s₁ hs₁ s₂ hs₂]

/-- Push a linear section `s₁` of `E₁` forward along an `AbelianExtensionIso ζ : E₁ ≃ E₂` to
obtain a linear section of `E₂`. -/
def pushSection {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂) (s₁ : L →ₗ[R] E₁.E) : L →ₗ[R] E₂.E :=
  ζ.toModifiedRotaBaxterEquiv.toLinearEquiv.toLinearMap.comp s₁

@[simp] theorem pushSection_apply {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂) (s₁ : L →ₗ[R] E₁.E) (x : L) :
    pushSection ζ s₁ x = ζ (s₁ x) := rfl

theorem pushSection_isSection {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂) (s₁ : L →ₗ[R] E₁.E) (hs₁ : ∀ x : L, E₁.p (s₁ x) = x)
    (x : L) : E₂.p (pushSection ζ s₁ x) = x := by
  rw [pushSection_apply, ζ.map_p, hs₁]

/-- Proposition 5.6 (representation part): An isomorphism `ζ : E₁ ≃ E₂` intertwines the
representations induced by `s₁` and `ζ ∘ s₁`. -/
theorem sectionRep_comp_iso {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂) (s₁ : L →ₗ[R] E₁.E) (hs₁ : ∀ x : L, E₁.p (s₁ x) = x) :
    sectionRep E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁) =
      sectionRep E₁ s₁ hs₁ := by
  ext x v
  · apply E₂.incl_injective
    calc
      E₂.incl ((sectionRep E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁)).lact x v)
        = ⁅ζ (s₁ x), ζ (E₁.incl v)⁆ := by
            rw [incl_sectionRep_lact, pushSection_apply, ζ.map_incl]
      _ = ζ ⁅s₁ x, E₁.incl v⁆ := (ζ.map_lie (s₁ x) (E₁.incl v)).symm
      _ = ζ (E₁.incl ((sectionRep E₁ s₁ hs₁).lact x v)) := by
            rw [incl_sectionRep_lact]
      _ = E₂.incl ((sectionRep E₁ s₁ hs₁).lact x v) := ζ.map_incl _
  · apply E₂.incl_injective
    calc
      E₂.incl ((sectionRep E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁)).ract x v)
        = ⁅ζ (E₁.incl x), ζ (s₁ v)⁆ := by
            rw [incl_sectionRep_ract, pushSection_apply, ζ.map_incl]
      _ = ζ ⁅E₁.incl x, s₁ v⁆ := (ζ.map_lie (E₁.incl x) (s₁ v)).symm
      _ = ζ (E₁.incl ((sectionRep E₁ s₁ hs₁).ract x v)) := by
            rw [incl_sectionRep_ract]
      _ = E₂.incl ((sectionRep E₁ s₁ hs₁).ract x v) := ζ.map_incl _
  · rfl

/-- Proposition 5.6 (cocycle part): An isomorphism `ζ : E₁ ≃ E₂` preserves the section `2`-cocycle
of `s₁` and `ζ ∘ s₁` on the nose. -/
theorem sectionCocycle_comp_iso {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂) (s₁ : L →ₗ[R] E₁.E) (hs₁ : ∀ x : L, E₁.p (s₁ x) = x) :
    sectionCocycle E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁) =
      sectionCocycle E₁ s₁ hs₁ := by
  refine Prod.ext ?_ ?_
  · apply (cochain2Equiv R L V).injective
    ext x y
    simp only [sectionCocycle, LinearEquiv.apply_symm_apply]
    apply E₂.incl_injective
    rw [incl_sectionPsi, pushSection_apply, pushSection_apply, pushSection_apply, ← ζ.map_lie,
      ← ζ.map_sub, ← incl_sectionPsi, ζ.map_incl]
  · apply (cochain1Equiv R L V).injective
    ext x
    simp only [sectionCocycle, LinearEquiv.apply_symm_apply]
    apply E₂.incl_injective
    rw [incl_sectionChi, pushSection_apply, pushSection_apply, ← ζ.map_op, ← ζ.map_sub,
      ← incl_sectionChi, ζ.map_incl]

/-- Proposition 5.6: Isomorphic abelian extensions inducing the same representation `rep` yield
the exact same cohomology class in `HMLeib2 hK rep`. -/
theorem sectionCohomologyClass_eq_of_iso (hK : IsModifiedRotaBaxterOp wt K)
    {rep : ModifiedRotaBaxterRep R V wt K}
    {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K K_V}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K K_V}
    (ζ : AbelianExtensionIso E₁ E₂)
    (s₁ : L →ₗ[R] E₁.E) (hs₁ : ∀ x : L, E₁.p (s₁ x) = x) (hrep₁ : sectionRep E₁ s₁ hs₁ = rep)
    (s₂ : L →ₗ[R] E₂.E) (hs₂ : ∀ x : L, E₂.p (s₂ x) = x) (hrep₂ : sectionRep E₂ s₂ hs₂ = rep) :
    mkMLeibCohomology hK rep 1
        ⟨sectionCocycle E₁ s₁ hs₁,
          mem_mLeibCocycle_of_rep_eq hrep₁ (sectionCocycle_mem_mLeibCocycle hK E₁ s₁ hs₁)⟩ =
      mkMLeibCohomology hK rep 1
        ⟨sectionCocycle E₂ s₂ hs₂,
          mem_mLeibCocycle_of_rep_eq hrep₂ (sectionCocycle_mem_mLeibCocycle hK E₂ s₂ hs₂)⟩ := by
  have hrep_push : sectionRep E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁) = rep :=
    (sectionRep_comp_iso ζ s₁ hs₁).trans hrep₁
  have hc_push :
      (⟨sectionCocycle E₁ s₁ hs₁,
          mem_mLeibCocycle_of_rep_eq hrep₁ (sectionCocycle_mem_mLeibCocycle hK E₁ s₁ hs₁)⟩ :
        MLeibCocycle hK rep 2) =
      ⟨sectionCocycle E₂ (pushSection ζ s₁) (pushSection_isSection ζ s₁ hs₁),
        mem_mLeibCocycle_of_rep_eq hrep_push
          (sectionCocycle_mem_mLeibCocycle hK E₂ (pushSection ζ s₁)
            (pushSection_isSection ζ s₁ hs₁))⟩ :=
    Subtype.ext (sectionCocycle_comp_iso ζ s₁ hs₁).symm
  rw [hc_push]
  exact sectionCohomologyClass_eq_of_sectionRep_eq hK E₂ _ _ hrep_push s₂ hs₂ hrep₂

end Invariance

/-! ### Proposition 5.7 & Proposition 5.8: Abelian extension from a `2`-cocycle -/

section CocycleExtensions

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L}

/-- Equivalence between `B.d2 (cochain2Equiv R L V f) = 0` and `leibnizCoboundary B 2 f = 0`. -/
theorem d2_cochain2Equiv_eq_zero_iff (B : LeibnizBimodule R L V) (f : LeibnizCochain R L V 2) :
    B.d2 (cochain2Equiv R L V f) = 0 ↔ leibnizCoboundary B 2 f = 0 := by
  have h : (cochain2Equiv R L V).symm (cochain2Equiv R L V f) = f :=
    (cochain2Equiv R L V).symm_apply_apply f
  constructor
  · intro hd2
    ext x
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx, ← h, FormalDeformation.leibnizCoboundary_two_apply_symm, zero_apply]
    have hxyz := DFunLike.congr_fun
      (DFunLike.congr_fun (DFunLike.congr_fun hd2 (x 0)) (x 1)) (x 2)
    rw [LeibnizBimodule.d2_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply] at hxyz
    rw [← hxyz]
    abel
  · intro hδ
    ext x y z
    rw [LeibnizBimodule.d2_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply]
    have hxyz : leibnizCoboundary B 2 ((cochain2Equiv R L V).symm (cochain2Equiv R L V f))
        ![x, y, z] = 0 := by
      rw [h, hδ, zero_apply]
    rw [FormalDeformation.leibnizCoboundary_two_apply_symm] at hxyz
    rw [← hxyz]
    abel

/-- Auxiliary `R`-linear operator `K_χ(x, u) = (K x, χ x + rep.opV u)` on
`rep.toLeibnizBimodule.AbelianExt ψ` determined by `χ : L →ₗ[R] V`. -/
def cocycleExtOp (rep : ModifiedRotaBaxterRep R V wt K)
    (ψ : L →ₗ[R] L →ₗ[R] V) (χ : L →ₗ[R] V) :
    rep.toLeibnizBimodule.AbelianExt ψ →ₗ[R] rep.toLeibnizBimodule.AbelianExt ψ where
  toFun u := (K u.1, χ u.1 + rep.opV u.2)
  map_add' u v := Prod.ext (map_add K u.1 v.1) (by
    change χ (u.1 + v.1) + rep.opV (u.2 + v.2) =
      (χ u.1 + rep.opV u.2) + (χ v.1 + rep.opV v.2)
    simp only [map_add]; abel)
  map_smul' r u := Prod.ext (map_smul K r u.1) (by
    change χ (r • u.1) + rep.opV (r • u.2) = r • (χ u.1 + rep.opV u.2)
    simp only [map_smul, smul_add])

private def mkAbelianExt (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (x : L) (u : V) : rep.toLeibnizBimodule.AbelianExt ψ := (x, u)
private theorem mkAbelianExt_fst (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (x : L) (u : V) : (mkAbelianExt rep ψ x u).1 = x := rfl
private theorem mkAbelianExt_snd (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (x : L) (u : V) : (mkAbelianExt rep ψ x u).2 = u := rfl
private theorem cocycleExtOp_fst (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (χ : L →ₗ[R] V) (u : rep.toLeibnizBimodule.AbelianExt ψ) :
    (cocycleExtOp rep ψ χ u).1 = K u.1 := rfl
private theorem cocycleExtOp_snd (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (χ : L →ₗ[R] V) (u : rep.toLeibnizBimodule.AbelianExt ψ) :
    (cocycleExtOp rep ψ χ u).2 = χ u.1 + rep.opV u.2 := rfl
private theorem abelianExt_add_snd (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (a b : rep.toLeibnizBimodule.AbelianExt ψ) : (a + b).2 = a.2 + b.2 := rfl
private theorem abelianExt_smul_snd (rep : ModifiedRotaBaxterRep R V wt K) (ψ : L →ₗ[R] L →ₗ[R] V)
    (r : R) (a : rep.toLeibnizBimodule.AbelianExt ψ) : (r • a).2 = r • a.2 := rfl

/-- Proposition 5.7 (equivalence criterion): `(ψ, χ)` is a `2`-cocycle in `MLeibCocycle hK rep 2`
iff `rep.toLeibnizBimodule.AbelianExt ψ` is a left Leibniz algebra and `cocycleExtOp rep ψ χ` is a
modified Rota–Baxter operator of weight `wt`. -/
theorem cocycleOp_isModifiedRotaBaxterOp_iff (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K)
    (ψ : L →ₗ[R] L →ₗ[R] V) (χ : L →ₗ[R] V) :
    (((cochain2Equiv R L V).symm ψ, (cochain1Equiv R L V).symm χ) : MLeibCochain R L V 2) ∈
        MLeibCocycle hK rep 2 ↔
      (∀ a b c : rep.toLeibnizBimodule.AbelianExt ψ,
        ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆) ∧
      (∀ a b : rep.toLeibnizBimodule.AbelianExt ψ,
        ⁅cocycleExtOp rep ψ χ a, cocycleExtOp rep ψ χ b⁆ =
          cocycleExtOp rep ψ χ (⁅cocycleExtOp rep ψ χ a, b⁆ + ⁅a, cocycleExtOp rep ψ χ b⁆) +
            wt • ⁅a, b⁆) := by
  rw [mem_mLeibCocycle_succ_iff, rep.toLeibnizBimodule.abelianExt_leibniz_iff ψ]
  have hleib : leibnizCoboundary rep.toLeibnizBimodule 2 ((cochain2Equiv R L V).symm ψ) = 0 ↔
      rep.toLeibnizBimodule.d2 ψ = 0 := by
    have h := d2_cochain2Equiv_eq_zero_iff rep.toLeibnizBimodule ((cochain2Equiv R L V).symm ψ)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hleib]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmrb a b
    refine Prod.ext (hK a.1 b.1) ?_
    have hxy := congrArg (fun g ↦ cochain2Equiv R L V g a.1 b.1) hmrb
    rw [FormalDeformation.opCoboundary_one_add_phiMap_two_apply_symm, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply] at hxy
    have hl := rep.lact_op a.1 b.2
    have hr := rep.ract_op b.1 a.2
    simp only [abelianExt_add_snd, abelianExt_smul_snd, cocycleExtOp_fst,
      cocycleExtOp_snd, LeibnizBimodule.abelianExt_fst_lie, LeibnizBimodule.abelianExt_snd_lie,
      map_add, LinearMap.add_apply, smul_add]
    rw [hl, hr]
    simp only [map_add] at hxy ⊢
    apply sub_eq_zero.mp
    rw [← hxy]
    abel_nf
  · intro hmrb
    apply (cochain2Equiv R L V).injective
    ext x y
    rw [FormalDeformation.opCoboundary_one_add_phiMap_two_apply_symm, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
    have hxy := congrArg Prod.snd (hmrb (mkAbelianExt rep ψ x 0) (mkAbelianExt rep ψ y 0))
    simp only [abelianExt_add_snd, abelianExt_smul_snd, cocycleExtOp_fst,
      cocycleExtOp_snd, LeibnizBimodule.abelianExt_fst_lie, LeibnizBimodule.abelianExt_snd_lie,
      mkAbelianExt_fst, mkAbelianExt_snd, map_zero, LinearMap.zero_apply, add_zero,
      zero_add, map_add] at hxy
    simp only [map_add]
    rw [← sub_eq_zero.mpr hxy]
    abel_nf

/-- Extract the bilinear `2`-cocycle `ψ ∈ ker(B.d2)` from `c : MLeibCocycle hK rep 2`. -/
def cocycleBil (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (c : MLeibCocycle hK rep 2) : LinearMap.ker rep.toLeibnizBimodule.d2 :=
  ⟨cochain2Equiv R L V c.1.1, by
    rw [LinearMap.mem_ker, d2_cochain2Equiv_eq_zero_iff]
    exact ((mem_mLeibCocycle_succ_iff hK rep 1 c.1.1 c.1.2).mp c.2).1⟩

/-- The `R`-linear modified Rota–Baxter operator `K_χ(x, u) = (K x, χ x + rep.opV u)` on
`rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)` determined by a `2`-cocycle `c`. -/
def cocycleOp (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K)
    (c : MLeibCocycle hK rep 2) :
    rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c) →ₗ[R]
      rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c) :=
  cocycleExtOp rep (cocycleBil hK rep c).1 (cochain1Equiv R L V c.1.2)

@[simp] theorem cocycleOp_apply (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2)
    (u : rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)) :
    cocycleOp hK rep c u = (K u.1, cochain1Equiv R L V c.1.2 u.1 + rep.opV u.2) := rfl

/-- Proposition 5.7: `cocycleOp hK rep c` is a modified Rota–Baxter operator of weight `wt` on
`rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)`. -/
theorem cocycleOp_isModifiedRotaBaxterOp (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) :
    IsModifiedRotaBaxterOp wt (cocycleOp hK rep c) := by
  have hc : (((cochain2Equiv R L V).symm (cochain2Equiv R L V c.1.1),
      (cochain1Equiv R L V).symm (cochain1Equiv R L V c.1.2)) : MLeibCochain R L V 2) ∈
      MLeibCocycle hK rep 2 := by
    simp only [LinearEquiv.symm_apply_apply]
    exact c.2
  exact ((cocycleOp_isModifiedRotaBaxterOp_iff hK rep _ _).mp hc).2

/-- Proposition 5.7: The split abelian extension `cocycleAbelianExtension hK rep c` on
`rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)` determined by a `2`-cocycle
`c : MLeibCocycle hK rep 2`. -/
def cocycleAbelianExtension (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) :
    AbelianExtension.{u, v, w, max v w} R L V wt K rep.opV where
  E := rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)
  instLeftLeibnizRing := inferInstance
  instLeftLeibnizAlgebra := inferInstance
  K_E := cocycleOp hK rep c
  isModifiedRotaBaxterOp_K_E := cocycleOp_isModifiedRotaBaxterOp hK rep c
  i :=
    { toFun := fun u ↦ ((0, AbelianLeibniz.toAbelian V u) :
        rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c))
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ Prod.ext (smul_zero r).symm rfl
      map_lie' := fun u₁ u₂ ↦ by
        refine Prod.ext (LeftLeibnizRing.zero_lie (0 : L)).symm ?_
        change (0 : V) = rep.lact 0 (AbelianLeibniz.toAbelian V u₂) +
          rep.ract (AbelianLeibniz.toAbelian V u₁) 0 + (cocycleBil hK rep c).1 0 0
        simp only [map_zero, LinearMap.zero_apply, add_zero]
      map_op' := fun u ↦ by
        refine Prod.ext (map_zero K).symm ?_
        change rep.opV (AbelianLeibniz.toAbelian V u) =
          cochain1Equiv R L V c.1.2 0 + rep.opV (AbelianLeibniz.toAbelian V u)
        rw [map_zero, zero_add] }
  p :=
    { toFun := fun a ↦ a.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun _ _ ↦ rfl
      map_op' := fun _ ↦ rfl }
  i_injective := fun _ _ h ↦ (AbelianLeibniz.toAbelian V).injective (congrArg Prod.snd h)
  p_surjective := fun x ↦ ⟨((x, 0) : rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)), rfl⟩
  range_i_eq_ker_p := by
    refine Submodule.ext fun (a : rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)) ↦ ?_
    rcases a with ⟨x, v⟩
    change (∃ u : AbelianLeibniz V, ((0, AbelianLeibniz.toAbelian V u) : L × V) = (x, v)) ↔
      x = 0
    constructor
    · rintro ⟨u, hu⟩
      exact (Prod.mk_inj.mp hu).1.symm
    · rintro rfl
      exact ⟨AbelianLeibniz.ofAbelian V v, rfl⟩

/-- View an element of `CocycleExt` inside `(cocycleAbelianExtension hK rep c).E`. -/
def toCocycleExt (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2)
    (u : rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c)) :
    (cocycleAbelianExtension hK rep c).E := u

/-- View an element of `(cocycleAbelianExtension hK rep c).E` inside `CocycleExt`. -/
def ofCocycleExt {hK : IsModifiedRotaBaxterOp wt K}
    {rep : ModifiedRotaBaxterRep R V wt K} {c : MLeibCocycle hK rep 2}
    (u : (cocycleAbelianExtension hK rep c).E) :
    rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c) := u

/-- Element constructor for `(cocycleAbelianExtension hK rep c).E`. -/
def cocycleExtMk (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2)
    (x : L) (v : V) : (cocycleAbelianExtension hK rep c).E :=
  toCocycleExt hK rep c ((x, v) : rep.toLeibnizBimodule.CocycleExt (cocycleBil hK rep c))

/-- First projection from `(cocycleAbelianExtension hK rep c).E` to `L`. -/
def cocycleExtFst {hK : IsModifiedRotaBaxterOp wt K}
    {rep : ModifiedRotaBaxterRep R V wt K} {c : MLeibCocycle hK rep 2}
    (e : (cocycleAbelianExtension hK rep c).E) : L := (ofCocycleExt e).1

/-- Second projection from `(cocycleAbelianExtension hK rep c).E` to `V`. -/
def cocycleExtSnd {hK : IsModifiedRotaBaxterOp wt K}
    {rep : ModifiedRotaBaxterRep R V wt K} {c : MLeibCocycle hK rep 2}
    (e : (cocycleAbelianExtension hK rep c).E) : V := (ofCocycleExt e).2

theorem cocycleExt_eq_iff {hK : IsModifiedRotaBaxterOp wt K}
    {rep : ModifiedRotaBaxterRep R V wt K} {c : MLeibCocycle hK rep 2}
    (e₁ e₂ : (cocycleAbelianExtension hK rep c).E) :
    e₁ = e₂ ↔ cocycleExtFst e₁ = cocycleExtFst e₂ ∧ cocycleExtSnd e₁ = cocycleExtSnd e₂ :=
  Prod.ext_iff

@[simp] theorem cocycleExtMk_fst_snd {hK : IsModifiedRotaBaxterOp wt K}
    {rep : ModifiedRotaBaxterRep R V wt K} {c : MLeibCocycle hK rep 2}
    (e : (cocycleAbelianExtension hK rep c).E) :
    cocycleExtMk hK rep c (cocycleExtFst e) (cocycleExtSnd e) = e := rfl

@[simp] theorem cocycleExtFst_mk (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) (x : L) (v : V) :
    cocycleExtFst (cocycleExtMk hK rep c x v) = x := rfl

@[simp] theorem cocycleExtSnd_mk (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) (x : L) (v : V) :
    cocycleExtSnd (cocycleExtMk hK rep c x v) = v := rfl

/-- Canonical linear section `x ↦ (x, 0)` of `cocycleAbelianExtension hK rep c`. -/
def canonicalSection (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) :
    L →ₗ[R] (cocycleAbelianExtension hK rep c).E where
  toFun x := cocycleExtMk hK rep c x 0
  map_add' _ _ := (cocycleExt_eq_iff _ _).mpr ⟨rfl, (add_zero 0).symm⟩
  map_smul' r _ := (cocycleExt_eq_iff _ _).mpr ⟨rfl, (smul_zero r).symm⟩

@[simp] theorem canonicalSection_apply (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) (x : L) :
    canonicalSection hK rep c x = cocycleExtMk hK rep c x 0 := rfl

theorem canonicalSection_isSection (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) (x : L) :
    (cocycleAbelianExtension hK rep c).p (canonicalSection hK rep c x) = x := rfl

/-- Proposition 5.7: The canonical section `x ↦ (x, 0)` of `cocycleAbelianExtension hK rep c`
induces the original representation `rep`. -/
theorem sectionRep_cocycleAbelianExtension_canonicalSection (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) :
    sectionRep (cocycleAbelianExtension hK rep c)
      (canonicalSection hK rep c) (canonicalSection_isSection hK rep c) = rep := by
  ext x v
  · apply (cocycleAbelianExtension hK rep c).incl_injective
    rw [incl_sectionRep_lact]
    refine (cocycleExt_eq_iff _ _).mpr ⟨LeftLeibnizRing.lie_zero x, ?_⟩
    change rep.lact x v + rep.ract 0 0 + (cocycleBil hK rep c).1 x 0 = rep.lact x v
    simp
  · apply (cocycleAbelianExtension hK rep c).incl_injective
    rw [incl_sectionRep_ract]
    refine (cocycleExt_eq_iff _ _).mpr ⟨LeftLeibnizRing.zero_lie v, ?_⟩
    change rep.lact 0 0 + rep.ract x v + (cocycleBil hK rep c).1 0 v = rep.ract x v
    simp
  · rfl

/-- Proposition 5.7: The canonical section `x ↦ (x, 0)` of `cocycleAbelianExtension hK rep c`
recovers the original `2`-cocycle `c.1` on the nose. -/
theorem sectionCocycle_cocycleAbelianExtension_canonicalSection (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (c : MLeibCocycle hK rep 2) :
    sectionCocycle (cocycleAbelianExtension hK rep c)
      (canonicalSection hK rep c) (canonicalSection_isSection hK rep c) = c.1 := by
  refine Prod.ext ?_ ?_
  · apply (cochain2Equiv R L V).injective
    ext x y
    simp only [sectionCocycle, LinearEquiv.apply_symm_apply]
    apply (cocycleAbelianExtension hK rep c).incl_injective
    rw [incl_sectionPsi]
    refine (cocycleExt_eq_iff _ _).mpr ⟨sub_self ⁅x, y⁆, ?_⟩
    change (rep.lact x 0 + rep.ract 0 y + cochain2Equiv R L V c.1.1 x y) - 0 =
      cochain2Equiv R L V c.1.1 x y
    simp
  · apply (cochain1Equiv R L V).injective
    ext x
    simp only [sectionCocycle, LinearEquiv.apply_symm_apply]
    apply (cocycleAbelianExtension hK rep c).incl_injective
    rw [incl_sectionChi]
    refine (cocycleExt_eq_iff _ _).mpr ⟨sub_self (K x), ?_⟩
    change (cochain1Equiv R L V c.1.2 x + rep.opV 0) - 0 = cochain1Equiv R L V c.1.2 x
    simp

/-- Every abelian extension `E` is isomorphic to the `cocycleAbelianExtension` constructed from
the representation and `2`-cocycle induced by any linear section `s` of `E`. -/
noncomputable def isoCocycleAbelianExtension (hK : IsModifiedRotaBaxterOp wt K)
    {K_V : V →ₗ[R] V} (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) :
    AbelianExtensionIso
      (cocycleAbelianExtension hK (sectionRep E s hs) (sectionCocycleSub hK E s hs)) E where
  toModifiedRotaBaxterEquiv :=
    { toFun := fun u ↦ s (cocycleExtFst u) + E.incl (cocycleExtSnd u)
      invFun := fun e ↦
        cocycleExtMk hK (sectionRep E s hs) (sectionCocycleSub hK E s hs)
          (E.p e) (liftKerP E (e - s (E.p e)) (by simp [hs]))
      left_inv := fun u ↦ by
        have hp : E.p (s (cocycleExtFst u) + E.incl (cocycleExtSnd u)) = cocycleExtFst u := by
          simp [hs]
        refine (cocycleExt_eq_iff _ _).mpr ⟨hp, ?_⟩
        rw [cocycleExtSnd_mk]
        apply E.incl_injective
        rw [incl_liftKerP, hp]
        exact add_sub_cancel_left (s (cocycleExtFst u)) (E.incl (cocycleExtSnd u))
      right_inv := fun e ↦ by
        dsimp only
        rw [cocycleExtFst_mk, cocycleExtSnd_mk, incl_liftKerP]
        abel
      map_add' := fun u₁ u₂ ↦ by
        change s (cocycleExtFst u₁ + cocycleExtFst u₂) +
            E.incl (cocycleExtSnd u₁ + cocycleExtSnd u₂) =
          (s (cocycleExtFst u₁) + E.incl (cocycleExtSnd u₁)) +
            (s (cocycleExtFst u₂) + E.incl (cocycleExtSnd u₂))
        simp only [map_add]
        abel
      map_smul' := fun r u ↦ by
        change s (r • cocycleExtFst u) + E.incl (r • cocycleExtSnd u) =
          r • (s (cocycleExtFst u) + E.incl (cocycleExtSnd u))
        simp only [map_smul, smul_add]
      map_lie' := fun u₁ u₂ ↦ by
        change s ⁅cocycleExtFst u₁, cocycleExtFst u₂⁆ +
            E.incl ((sectionRep E s hs).lact (cocycleExtFst u₁) (cocycleExtSnd u₂) +
              (sectionRep E s hs).ract (cocycleExtSnd u₁) (cocycleExtFst u₂) +
              cochain2Equiv R L V (sectionCocycleSub hK E s hs).1.1
                (cocycleExtFst u₁) (cocycleExtFst u₂)) =
          ⁅s (cocycleExtFst u₁) + E.incl (cocycleExtSnd u₁),
            s (cocycleExtFst u₂) + E.incl (cocycleExtSnd u₂)⁆
        simp only [sectionCocycleSub, sectionCocycle, LinearEquiv.apply_symm_apply, map_add,
          incl_sectionRep_lact, incl_sectionRep_ract, incl_sectionPsi, LeftLeibnizRing.add_lie,
          LeftLeibnizRing.lie_add, E.lie_incl_incl, add_zero]
        abel
      map_op' := fun u ↦ by
        change s (K (cocycleExtFst u)) +
            E.incl (cochain1Equiv R L V (sectionCocycleSub hK E s hs).1.2 (cocycleExtFst u) +
              (sectionRep E s hs).opV (cocycleExtSnd u)) =
          E.K_E (s (cocycleExtFst u) + E.incl (cocycleExtSnd u))
        simp only [sectionCocycleSub, sectionCocycle, LinearEquiv.apply_symm_apply, sectionRep_opV,
          map_add, incl_sectionChi, E.K_E_incl]
        abel }
  map_i' u := by
    change s 0 + E.incl (AbelianLeibniz.toAbelian V u) = E.i u
    simp
  map_p' u := by
    change E.p (s (cocycleExtFst u) + E.incl (cocycleExtSnd u)) = cocycleExtFst u
    simp [hs]

/-- Transport `AbelianExtensionIso` across a propositional equality of representations. -/
def abelianExtensionIsoTransport {rep₁ rep₂ : ModifiedRotaBaxterRep R V wt K}
    (hrep : rep₁ = rep₂) (hop : rep₁.opV = rep₂.opV)
    {E₁ : AbelianExtension.{u, v, w, w₁} R L V wt K rep₁.opV}
    {E₂ : AbelianExtension.{u, v, w, w₂} R L V wt K rep₂.opV}
    (ζ : AbelianExtensionIso E₁ (hop ▸ E₂)) :
    AbelianExtensionIso (hrep ▸ E₁) E₂ := by
  subst hrep
  exact ζ

/-- Transport `cocycleAbelianExtension` across equality of representations and cocycles. -/
theorem cocycleAbelianExtension_eq_of_rep_eq (hK : IsModifiedRotaBaxterOp wt K)
    {rep₁ rep₂ : ModifiedRotaBaxterRep R V wt K} (hrep : rep₁ = rep₂)
    (c₁ : MLeibCocycle hK rep₁ 2) (c₂ : MLeibCocycle hK rep₂ 2) (hc : c₁.1 = c₂.1) :
    AreIsomorphicAbelianExtensions
      (cocycleAbelianExtension hK rep₁ c₁)
      (hrep.symm ▸ cocycleAbelianExtension hK rep₂ c₂) := by
  subst hrep
  have hceq : c₁ = c₂ := Subtype.ext hc
  subst hceq
  exact ⟨AbelianExtensionIso.refl _⟩

/-- Transport `isoCocycleAbelianExtension` across `sectionRep E s hs = rep`. -/
theorem isoCocycleAbelianExtension_of_rep_eq (hK : IsModifiedRotaBaxterOp wt K)
    {rep : ModifiedRotaBaxterRep R V wt K}
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K rep.opV)
    (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x) (hrep : sectionRep E s hs = rep)
    (c : MLeibCocycle hK rep 2) (hc : c.1 = sectionCocycle E s hs) :
    AreIsomorphicAbelianExtensions (cocycleAbelianExtension hK rep c) E := by
  obtain ⟨ζ₁⟩ :=
    cocycleAbelianExtension_eq_of_rep_eq hK hrep.symm c (sectionCocycleSub hK E s hs) hc
  exact ⟨ζ₁.trans
    (abelianExtensionIsoTransport hrep rfl (isoCocycleAbelianExtension hK E s hs))⟩

/-- Proposition 5.8: Cohomologous `2`-cocycles in `MLeibCocycle hK rep 2` give rise to isomorphic
abelian extensions via `rep.toLeibnizBimodule.shearCocycleEquiv`. -/
theorem cohomologous_cocycleAbelianExtension_iso (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K)
    (c₁ c₂ : MLeibCocycle hK rep 2)
    (hcoh : mkMLeibCohomology hK rep 1 c₁ = mkMLeibCohomology hK rep 1 c₂) :
    AreIsomorphicAbelianExtensions
      (cocycleAbelianExtension hK rep c₁) (cocycleAbelianExtension hK rep c₂) := by
  rw [mkMLeibCohomology_eq_iff] at hcoh
  obtain ⟨⟨g₁, g₀⟩, hz⟩ := hcoh
  rw [mLeibCoboundary_succ_apply] at hz
  obtain ⟨hz1, hz2⟩ := Prod.mk_inj.mp hz
  let g : LeibnizCochain R L V 1 := g₁ + leibnizCoboundary rep.toLeibnizBimodule 0 g₀
  let γ : L →ₗ[R] V := cochain1Equiv R L V g
  have hg1 : leibnizCoboundary rep.toLeibnizBimodule 1 g = c₁.1.1 - c₂.1.1 := by
    simp only [g, map_add, leibnizCoboundary_leibnizCoboundary, add_zero, hz1]
  have h0 : opCoboundary hK rep 0 g₀ =
      phiMap hK rep 1 (leibnizCoboundary rep.toLeibnizBimodule 0 g₀) := by
    have h0' := opCoboundary_phiMap hK rep 0 g₀
    rw [phiMap_zero] at h0'
    exact h0'
  have hg2 : -phiMap hK rep 1 g = c₁.1.2 - c₂.1.2 := by
    rw [← hz2]
    simp only [g, map_add, ← h0]
    abel
  have hd1 : (cocycleBil hK rep c₁).1 - (cocycleBil hK rep c₂).1 =
      rep.toLeibnizBimodule.d1 γ := by
    change cochain2Equiv R L V c₁.1.1 - cochain2Equiv R L V c₂.1.1 =
      rep.toLeibnizBimodule.d1 (cochain1Equiv R L V g)
    rw [← map_sub, ← hg1, cochain2Equiv_leibnizCoboundary_one]
  let e_sheared :
      LeibnizEquiv R (cocycleAbelianExtension hK rep c₁).E (cocycleAbelianExtension hK rep c₂).E :=
    rep.toLeibnizBimodule.shearCocycleEquiv
      (cocycleBil hK rep c₁) (cocycleBil hK rep c₂) γ hd1
  refine ⟨{
    toModifiedRotaBaxterEquiv :=
      { toLeibnizEquiv := e_sheared
        map_op' := fun u ↦ by
          refine (cocycleExt_eq_iff _ _).mpr ⟨rfl, ?_⟩
          change (cochain1Equiv R L V c₁.1.2 (cocycleExtFst u) + rep.opV (cocycleExtSnd u)) +
              γ (K (cocycleExtFst u)) =
            cochain1Equiv R L V c₂.1.2 (cocycleExtFst u) +
              rep.opV (cocycleExtSnd u + γ (cocycleExtFst u))
          have hγ := congrArg (fun f ↦ cochain1Equiv R L V f (cocycleExtFst u)) hg2
          rw [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply,
            cochain1Equiv_phiMap_one] at hγ
          simp only [map_add]
          calc
            (cochain1Equiv R L V c₁.1.2 (cocycleExtFst u) + rep.opV (cocycleExtSnd u)) +
                γ (K (cocycleExtFst u))
              = (cochain1Equiv R L V c₁.1.2 (cocycleExtFst u) -
                    cochain1Equiv R L V c₂.1.2 (cocycleExtFst u)) +
                  (γ (K (cocycleExtFst u)) - rep.opV (γ (cocycleExtFst u))) +
                  (cochain1Equiv R L V c₂.1.2 (cocycleExtFst u) +
                    (rep.opV (cocycleExtSnd u) + rep.opV (γ (cocycleExtFst u)))) := by abel
            _ = cochain1Equiv R L V c₂.1.2 (cocycleExtFst u) +
                  (rep.opV (cocycleExtSnd u) + rep.opV (γ (cocycleExtFst u))) := by
                  rw [← hγ]
                  abel }
    map_i' := fun u ↦ by
      refine (cocycleExt_eq_iff _ _).mpr ⟨rfl, ?_⟩
      change AbelianLeibniz.toAbelian V u + γ 0 = AbelianLeibniz.toAbelian V u
      simp
    map_p' := fun u ↦ rfl }⟩

end CocycleExtensions

/-! ### Classification theorem: Isomorphism classes of abelian extensions vs `HMLeib2` -/

section Classification

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}

/-- Every abelian extension over a projective `R`-module `L` (in particular over any field `R`)
admits an `R`-linear section `s : L →ₗ[R] E.E`. -/
theorem exists_section [Module.Projective R L]
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) :
    ∃ s : L →ₗ[R] E.E, ∀ x : L, E.p (s x) = x := by
  obtain ⟨s, hs⟩ := E.p.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr E.p_surjective)
  exact ⟨s, fun x ↦ LinearMap.congr_fun hs x⟩

/-- Predicate stating that an abelian extension `E` of `(L, K)` by `(V, rep.opV)` induces the
representation `rep` via some linear section. -/
def AbelianExtension.InducesRep (rep : ModifiedRotaBaxterRep R V wt K)
    (E : AbelianExtension.{u, v, w, w₁} R L V wt K rep.opV) : Prop :=
  ∃ (s : L →ₗ[R] E.E) (hs : ∀ x : L, E.p (s x) = x), sectionRep E s hs = rep

/-- Type of isomorphism classes of abelian extensions of `(L, K)` by `(V, rep.opV)` inducing the
representation `rep`. -/
abbrev AbelianExtensionClass (rep : ModifiedRotaBaxterRep R V wt K) :=
  Quotient (Setoid.comap
    (Subtype.val :
      { E : AbelianExtension.{u, v, w, max v w} R L V wt K rep.opV // E.InducesRep rep } →
        AbelianExtension.{u, v, w, max v w} R L V wt K rep.opV)
    (AbelianExtension.setoid.{u, v, w, max v w} R L V wt K rep.opV))

/-- Inverse map from `HMLeib2 hK rep` to isomorphism classes of abelian extensions inducing `rep`.
-/
noncomputable def hmLeib2ToExtensionClass (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    HMLeib2 hK rep → AbelianExtensionClass rep :=
  Quotient.lift
    (fun c ↦ Quotient.mk _
      ⟨cocycleAbelianExtension hK rep c,
        ⟨canonicalSection hK rep c, canonicalSection_isSection hK rep c,
          sectionRep_cocycleAbelianExtension_canonicalSection hK rep c⟩⟩)
    (fun c₁ c₂ hcoh ↦ Quotient.sound
      (cohomologous_cocycleAbelianExtension_iso hK rep c₁ c₂ (Quotient.sound hcoh)))

end Classification

section ClassificationField

variable {R : Type u} {L : Type v} {V : Type w} [Field R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {wt : R} {K : L →ₗ[R] L} {K_V : V →ₗ[R] V}

/-- Chosen linear section of an abelian extension over a field `R`. -/
noncomputable def chosenSection (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) :
    L →ₗ[R] E.E :=
  Classical.choose (exists_section E)

theorem chosenSection_isSection (E : AbelianExtension.{u, v, w, w₁} R L V wt K K_V) (x : L) :
    E.p (chosenSection E x) = x :=
  Classical.choose_spec (exists_section E) x

theorem sectionRep_chosenSection {rep : ModifiedRotaBaxterRep R V wt K}
    {E : AbelianExtension.{u, v, w, w₁} R L V wt K rep.opV}
    (hE : E.InducesRep rep) :
    sectionRep E (chosenSection E) (chosenSection_isSection E) = rep := by
  obtain ⟨s₀, hs₀, hrep₀⟩ := hE
  exact (sectionRep_eq_of_sections E _ _ s₀ hs₀).trans hrep₀

/-- Forward map from isomorphism classes of abelian extensions inducing `rep` to `HMLeib2 hK rep`
over a field `R`. -/
noncomputable def extensionClassToHMLeib2 (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    AbelianExtensionClass rep → HMLeib2 hK rep :=
  Quotient.lift
    (fun E ↦
      let s := chosenSection E.1
      let hs := chosenSection_isSection E.1
      mkMLeibCohomology hK rep 1
        ⟨sectionCocycle E.1 s hs,
          mem_mLeibCocycle_of_rep_eq (sectionRep_chosenSection E.2)
            (sectionCocycle_mem_mLeibCocycle hK E.1 s hs)⟩)
    (fun E₁ E₂ ⟨ζ⟩ ↦ sectionCohomologyClass_eq_of_iso hK ζ
      (chosenSection E₁.1) (chosenSection_isSection E₁.1) (sectionRep_chosenSection E₁.2)
      (chosenSection E₂.1) (chosenSection_isSection E₂.1) (sectionRep_chosenSection E₂.2))

/-- Section 5 classification theorem: Over a field `R`, isomorphism classes of abelian extensions
of `(L, K)` by `(V, rep.opV)` inducing `rep` are in explicit bijection with `H^2_MLeib(L, V)`. -/
noncomputable def abelianExtensionEquivHMLeib2 (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    AbelianExtensionClass rep ≃ HMLeib2 hK rep where
  toFun := extensionClassToHMLeib2 hK rep
  invFun := hmLeib2ToExtensionClass hK rep
  left_inv q := by
    refine Quotient.inductionOn q fun ⟨E, hE⟩ ↦ Quotient.sound ?_
    exact isoCocycleAbelianExtension_of_rep_eq hK E
      (chosenSection E) (chosenSection_isSection E) (sectionRep_chosenSection hE) _ rfl
  right_inv q := by
    refine Quotient.inductionOn q fun c ↦ ?_
    let E := cocycleAbelianExtension hK rep c
    let hrep := sectionRep_cocycleAbelianExtension_canonicalSection hK rep c
    have h1 := sectionCohomologyClass_eq_of_sectionRep_eq hK E
      (chosenSection E) (chosenSection_isSection E)
      (sectionRep_chosenSection
        ⟨canonicalSection hK rep c, canonicalSection_isSection hK rep c, hrep⟩)
      (canonicalSection hK rep c) (canonicalSection_isSection hK rep c) hrep
    change mkMLeibCohomology hK rep 1 _ = mkMLeibCohomology hK rep 1 c
    rw [h1]
    exact congrArg (mkMLeibCohomology hK rep 1)
      (Subtype.ext (sectionCocycle_cocycleAbelianExtension_canonicalSection hK rep c))
end ClassificationField
end Papers.arxiv_2211_09991
