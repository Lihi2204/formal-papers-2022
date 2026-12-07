module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.Algebra.Lie.Nilradical

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Core Definitions for Maximal Extensions of Nilpotent Lie Algebras

This module defines the foundational notions for extensions of nilpotent Lie algebras,
maximal extensions, exact Lie algebras, split Lie algebras, and Malcev splittings,
formalizing the definitions in V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie
algebras* (`arXiv:2203.10271`).

## Main definitions

* `Papers.arxiv_2203_10271.IsToricSubalgebra`: an abelian Lie subalgebra whose elements act
  semisimply in the ambient adjoint representation.
* `Papers.arxiv_2203_10271.toricRank`: the supremum of dimensions of toric Lie subalgebras.
* `Papers.arxiv_2203_10271.IsNilradicalExtension`: a finite-dimensional Lie algebra `L` whose
  nilradical is isomorphic to `N`.
* `Papers.arxiv_2203_10271.IsSolvableExtension`: a solvable nilradical extension of `N`.
* `Papers.arxiv_2203_10271.IsCharacteristicallyNilpotent`: a Lie algebra whose derivation
  Lie algebra is nilpotent.
* `Papers.arxiv_2203_10271.IsDimensionMaximalExtension`,
  `Papers.arxiv_2203_10271.IsInclusionMaximalExtension`: dimension-maximal and
  inclusion-maximal nilradical extensions of `N`.
* `Papers.arxiv_2203_10271.IsDimensionMaximalSolvableExtension`,
  `Papers.arxiv_2203_10271.IsInclusionMaximalSolvableExtension`: dimension-maximal and
  inclusion-maximal solvable extensions of `N`.
* `Papers.arxiv_2203_10271.IsExactLieAlgebra`: a finite-dimensional Lie algebra `L` in which
  no nonzero element of any Levi complement centralizes the nilradical of `L`.
* `Papers.arxiv_2203_10271.IsSplitLieAlgebra`: a finite-dimensional Lie algebra admitting a
  splitting decomposition `S + T + U` into a semisimple subalgebra `S`, an abelian subalgebra
  `T` centralizing `S` with nontrivial semisimple adjoint operators on nonzero elements, and the
  nilradical `U`.
* `Papers.arxiv_2203_10271.IsMalcevSplitting`: an injective homomorphism `α : L →ₗ⁅K⁆ M` into
  a split Lie algebra `M` such that `α.range` is an ideal complemented by a toric subalgebra
  with nontrivial adjoint action on nonzero elements and `α.range ⊔ nilradical K M = ⊤`.
* `Papers.arxiv_2203_10271.IsMalcevTypeSplitting`: a minimal splitting `α : L →ₗ⁅K⁆ M` in
  which no proper split Lie subalgebra of `M` contains `α.range`.
* `Papers.arxiv_2203_10271.IsDimensionMaximalExactExtension`,
  `Papers.arxiv_2203_10271.IsInclusionMaximalExactExtension`: dimension-maximal and
  inclusion-maximal exact extensions of `N`.

## Source correspondence

* Toric subalgebras, toric rank, nilradical extensions, solvable extensions, and
  characteristically nilpotent Lie algebras: Gorbatsevich (`arXiv:2203.10271`), introduction.
* Inclusion-maximality, dimension-maximality, and exact Lie algebras: Gorbatsevich
  (`arXiv:2203.10271`), discussion preceding Definition 1.
* Split Lie algebras, Malcev splittings, and Malcev-type splittings: Gorbatsevich
  (`arXiv:2203.10271`), Definitions 1–2 and subsequent remarks.
* Dimension-maximal and inclusion-maximal exact extensions: Gorbatsevich (`arXiv:2203.10271`),
  final section on exact extensions.

## Formalization Notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2203_10271

universe u v v' w w'

/-! ### Private Lie-algebra transport and ideal helpers -/

private structure TransportedLie (M : Type v) where
  val : M

private lemma transportedLie_val_injective {M : Type v} :
    Function.Injective (TransportedLie.val : TransportedLie M → M) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg TransportedLie.mk h

private instance {M : Type v} [Zero M] : Zero (TransportedLie M) := ⟨⟨0⟩⟩
private instance {M : Type v} [Add M] : Add (TransportedLie M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance {M : Type v} [Neg M] : Neg (TransportedLie M) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance {M : Type v} [Sub M] : Sub (TransportedLie M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance {M : Type v} [SMul ℕ M] : SMul ℕ (TransportedLie M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance {M : Type v} [SMul ℤ M] : SMul ℤ (TransportedLie M) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
private instance {K : Type u} {M : Type v} [SMul K M] : SMul K (TransportedLie M) :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance {M : Type v} [AddCommGroup M] : AddCommGroup (TransportedLie M) :=
  transportedLie_val_injective.addCommGroup TransportedLie.val
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M] [Module K M] :
    Module K (TransportedLie M) :=
  transportedLie_val_injective.module K
    { toFun := TransportedLie.val, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    (fun _ _ ↦ rfl)

@[instance_reducible]
private def transportedLieRing {K M L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] L) : LieRing (TransportedLie M) where
  bracket x y := ⟨e.symm ⁅e x.val, e y.val⁆⟩
  add_lie x y z := congrArg TransportedLie.mk (by
    change e.symm ⁅e (x.val + y.val), e z.val⁆ =
      e.symm ⁅e x.val, e z.val⁆ + e.symm ⁅e y.val, e z.val⁆
    simp [add_lie])
  lie_add x y z := congrArg TransportedLie.mk (by
    change e.symm ⁅e x.val, e (y.val + z.val)⁆ =
      e.symm ⁅e x.val, e y.val⁆ + e.symm ⁅e x.val, e z.val⁆
    simp [lie_add])
  lie_self x := congrArg TransportedLie.mk (by simp)
  leibniz_lie x y z := congrArg TransportedLie.mk (by
    change e.symm ⁅e x.val, e (e.symm ⁅e y.val, e z.val⁆)⁆ =
      e.symm ⁅e (e.symm ⁅e x.val, e y.val⁆), e z.val⁆ +
        e.symm ⁅e y.val, e (e.symm ⁅e x.val, e z.val⁆)⁆
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, leibniz_lie, map_add])

@[instance_reducible]
private def transportedLieAlgebra {K M L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] L) :
    let _ := transportedLieRing e
    LieAlgebra K (TransportedLie M) :=
  let _ := transportedLieRing e
  { lie_smul := fun t x y ↦ congrArg TransportedLie.mk (by
      change e.symm ⁅e x.val, e (t • y.val)⁆ = t • e.symm ⁅e x.val, e y.val⁆
      rw [e.map_smul, lie_smul, e.symm.map_smul]) }

private def transportedLieEquiv {K M L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] L) :
    let _ := transportedLieRing e
    let _ := transportedLieAlgebra e
    TransportedLie M ≃ₗ⁅K⁆ L :=
  let _ := transportedLieRing e
  let _ := transportedLieAlgebra e
  { toFun := fun x ↦ e x.val
    invFun := fun y ↦ ⟨e.symm y⟩
    map_add' := fun x y ↦ e.map_add x.val y.val
    map_smul' := fun r x ↦ e.map_smul r x.val
    map_lie' := fun {x y} ↦ by
      change e (e.symm ⁅e x.val, e y.val⁆) = ⁅e x.val, e y.val⁆
      exact e.apply_symm_apply _
    left_inv := fun x ↦ congrArg TransportedLie.mk (e.symm_apply_apply x.val)
    right_inv := fun y ↦ e.apply_symm_apply y }

private theorem exists_lieEquiv_ulift (K : Type u) (L' : Type w')
    [Field K] [LieRing L'] [LieAlgebra K L'] (hfin : Module.Finite K L') :
    ∃ (M : Type max u v) (_ : LieRing M) (_ : LieAlgebra K M),
      Nonempty (M ≃ₗ⁅K⁆ L') := by
  let _ : FiniteDimensional K L' := hfin
  let eLin : ULift.{v} (Fin (Module.finrank K L') → K) ≃ₗ[K] L' :=
    ULift.moduleEquiv.trans (Module.finBasis K L').equivFun.symm
  exact ⟨TransportedLie (ULift.{v} (Fin (Module.finrank K L') → K)),
    transportedLieRing eLin, transportedLieAlgebra eLin, ⟨transportedLieEquiv eLin⟩⟩

private def mapIdealOfEquiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) : LieIdeal K L' where
  __ := I.toSubmodule.map e.toLinearMap
  lie_mem := by
    rintro y _ ⟨x, hx, rfl⟩
    refine ⟨⁅e.symm y, x⁆, I.lie_mem hx, ?_⟩
    simp

private theorem mapIdealOfEquiv_eq_map {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) :
    I.map e.toLieHom = mapIdealOfEquiv e I := by
  refine LieIdeal.map_of_image ?_
  ext y
  rfl

private def mapIdealOrderIsoOfEquiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') : LieIdeal K L ≃o LieIdeal K L' where
  toFun := mapIdealOfEquiv e
  invFun := mapIdealOfEquiv e.symm
  left_inv I := by ext x; simp [mapIdealOfEquiv]
  right_inv J := by ext y; simp [mapIdealOfEquiv]
  map_rel_iff' := by
    intro I J
    simp only [← SetLike.coe_subset_coe]
    exact Set.image_subset_image_iff e.injective

private def lieIdealEquivMapOfEquiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) : I ≃ₗ⁅K⁆ mapIdealOfEquiv e I where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    have hxy' : e x = y.1 := hxy
    rw [← hxy', e.symm_apply_apply]
    exact hx⟩
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' t x := Subtype.ext (e.map_smul t x.1)
  map_lie' {x y} := Subtype.ext (e.map_lie x.1 y.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private theorem isSemisimple_of_equiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.IsSemisimple K L' := by
  let ψ := mapIdealOrderIsoOfEquiv e
  have hatom : {J : LieIdeal K L' | IsAtom J} = ψ '' {I : LieIdeal K L | IsAtom I} := by
    ext J
    refine ⟨fun hJ ↦ ⟨ψ.symm J, (ψ.symm.isAtom_iff J).mpr hJ, ψ.apply_symm_apply J⟩, ?_⟩
    rintro ⟨I, hI, rfl⟩
    exact (ψ.isAtom_iff I).mpr hI
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    rw [← ψ.map_top, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
    rw [← ψ.le_symm_apply]
    refine sSup_le fun I hI ↦ ?_
    rw [ψ.le_symm_apply]
    exact le_sSup (hatom ▸ ⟨I, hI, rfl⟩)
  · rw [hatom]
    rintro _ ⟨I, hI, rfl⟩
    have hdisj : Disjoint I (sSup ({I : LieIdeal K L | IsAtom I} \ {I})) :=
      LieAlgebra.IsSemisimple.sSupIndep_isAtom hI
    refine disjoint_iff.mpr (le_bot_iff.mp ?_)
    rw [← ψ.map_bot, ← hdisj.eq_bot, ψ.map_inf]
    refine inf_le_inf_left _ (sSup_le ?_)
    rintro _ ⟨⟨J, hJ, rfl⟩, hne⟩
    have hJI : J ≠ I := fun h ↦ hne (congrArg ψ h)
    exact ψ.monotone (le_sSup ⟨hJ, hJI⟩)
  · intro J hJ hAb
    have hI : IsAtom (ψ.symm J) := (ψ.symm.isAtom_iff J).mpr hJ
    refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom (ψ.symm J) hI ?_
    have hEq : ψ (ψ.symm J) = J := ψ.apply_symm_apply J
    let φ : ψ.symm J ≃ₗ⁅K⁆ J :=
      (lieIdealEquivMapOfEquiv e (ψ.symm J)).trans
        (LieEquiv.ofEq (mapIdealOfEquiv e (ψ.symm J)).toLieSubalgebra
          J.toLieSubalgebra (congrArg (fun I : LieIdeal K L' ↦ (I : Set L')) hEq))
    exact (lie_abelian_iff_equiv_lie_abelian φ).mpr hAb

private theorem nilradical_toSubmodule_map_equiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    (TauCeti.LieAlgebra.nilradical K L).toSubmodule.map e.toLinearMap =
      (TauCeti.LieAlgebra.nilradical K L').toSubmodule := by
  have h := TauCeti.LieAlgebra.nilradical_map_equiv K L e
  rw [mapIdealOfEquiv_eq_map] at h
  exact congrArg LieSubmodule.toSubmodule h

private theorem radical_toSubmodule_map_equiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    (LieAlgebra.radical K L).toSubmodule.map e.toLinearMap =
      (LieAlgebra.radical K L').toSubmodule := by
  have hker_eq : e.toLieHom.ker = ⊥ := by
    ext x
    simp
  have hker : LieAlgebra.IsSolvable ↥(e.toLieHom.ker) := by
    rw [hker_eq]
    exact LieAlgebra.isSolvableBot K L
  have h := LieIdeal.radical_map_eq e.toLieHom e.surjective hker
  rw [mapIdealOfEquiv_eq_map] at h
  exact congrArg LieSubmodule.toSubmodule h

private theorem surjective_of_injective_of_finrank_le {K L L' : Type*} [Field K]
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    (hfinL : Module.Finite K L) (hfinL' : Module.Finite K L')
    (f : L →ₗ[K] L') (hf : Function.Injective f)
    (hle : Module.finrank K L' ≤ Module.finrank K L) :
    Function.Surjective f := by
  let _ : FiniteDimensional K L := hfinL
  let _ : FiniteDimensional K L' := hfinL'
  have hr : Module.finrank K (LinearMap.range f) = Module.finrank K L :=
    (LinearEquiv.ofInjective f hf).symm.finrank_eq
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_of_le_of_finrank_le le_top ?_
  rw [hr, (Submodule.topEquiv (R := K) (M := L')).finrank_eq]
  exact hle

/-! ### Toric subalgebras and toric rank -/

/-- A Lie subalgebra `T` of a Lie algebra `L` over a field `K` is *toric* if it is abelian and
every element of `T` acts semisimply in the adjoint representation of `L`. -/
@[expose] def IsToricSubalgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (T : LieSubalgebra K L) : Prop :=
  IsLieAbelian T ∧ ∀ x ∈ T, (LieAlgebra.ad K L x).IsSemisimple

/-- Definitional unfolding of `IsToricSubalgebra`. -/
theorem isToricSubalgebra_def {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (T : LieSubalgebra K L) :
    IsToricSubalgebra K L T ↔
      IsLieAbelian T ∧ ∀ x ∈ T, (LieAlgebra.ad K L x).IsSemisimple :=
  Iff.rfl

/-- Characterization of toric Lie subalgebras. -/
@[simp, grind =]
theorem isToricSubalgebra_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (T : LieSubalgebra K L) :
    IsToricSubalgebra K L T ↔
      IsLieAbelian T ∧ ∀ x ∈ T, (LieAlgebra.ad K L x).IsSemisimple :=
  Iff.rfl

/-- The trivial Lie subalgebra `⊥` is toric. -/
theorem isToricSubalgebra_bot (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsToricSubalgebra K L (⊥ : LieSubalgebra K L) := by
  let _ : Subsingleton (⊥ : LieSubalgebra K L) := LieSubalgebra.subsingleton_bot
  refine ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩, fun x hx ↦ ?_⟩
  rw [LieSubalgebra.mem_bot] at hx
  subst hx
  simp

/-- Any Lie subalgebra contained in a toric Lie subalgebra is toric. -/
theorem isToricSubalgebra_mono {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {T₁ T₂ : LieSubalgebra K L} (h : T₁ ≤ T₂) (hT₂ : IsToricSubalgebra K L T₂) :
    IsToricSubalgebra K L T₁ :=
  ⟨(LieSubalgebra.inclusion_injective h).isLieAbelian hT₂.1, fun x hx ↦ hT₂.2 x (h hx)⟩

/-- Adjoint semisimplicity is preserved under Lie algebra equivalences. -/
theorem isSemisimple_ad_map_equiv {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (x : L) :
    (LieAlgebra.ad K L' (e x)).IsSemisimple ↔ (LieAlgebra.ad K L x).IsSemisimple := by
  refine (LinearEquiv.isSemisimple_iff (LieAlgebra.ad K L x) (LieAlgebra.ad K L' (e x))
    e.toLinearEquiv ?_).symm
  ext y
  change e ⁅x, y⁆ = ⁅e x, e y⁆
  exact e.map_lie x y

/-- A Lie algebra equivalence preserves toric Lie subalgebras. -/
theorem isToricSubalgebra_map_equiv {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (T : LieSubalgebra K L) :
    IsToricSubalgebra K L' (T.map e.toLieHom) ↔ IsToricSubalgebra K L T := by
  rw [isToricSubalgebra_iff, isToricSubalgebra_iff,
    ← lie_abelian_iff_equiv_lie_abelian (e.lieSubalgebraMap T)]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    exact (isSemisimple_ad_map_equiv e x).mp
      (h (e x) ((LieSubalgebra.mem_map e.toLieHom T (e x)).mpr ⟨x, hx, rfl⟩))
  · rintro h y hy
    obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.mem_map e.toLieHom T y).mp hy
    exact (isSemisimple_ad_map_equiv e x).mpr (h x hx)

/-- The *toric rank* of a Lie algebra `L` over a field `K` is the supremum of the dimensions
of its toric Lie subalgebras. -/
noncomputable def toricRank (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : ℕ :=
  sSup { d : ℕ | ∃ T : LieSubalgebra K L, IsToricSubalgebra K L T ∧ Module.finrank K T = d }

/-- Definitional unfolding of `toricRank`. -/
theorem toricRank_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    toricRank K L =
      sSup { d : ℕ | ∃ T : LieSubalgebra K L, IsToricSubalgebra K L T ∧ Module.finrank K T = d } :=
  by rfl

private theorem bddAbove_toricRank (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    BddAbove
      { d : ℕ | ∃ T : LieSubalgebra K L, IsToricSubalgebra K L T ∧ Module.finrank K T = d } :=
  ⟨Module.finrank K L, by
    rintro d ⟨T, _, rfl⟩
    exact Submodule.finrank_le T.toSubmodule⟩

private theorem nonempty_toricRank (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    { d : ℕ | ∃ T : LieSubalgebra K L,
      IsToricSubalgebra K L T ∧ Module.finrank K T = d }.Nonempty :=
  ⟨0, ⊥, isToricSubalgebra_bot K L, by
    let _ : Subsingleton (⊥ : LieSubalgebra K L) := LieSubalgebra.subsingleton_bot
    exact Module.finrank_zero_of_subsingleton⟩

/-- In a finite-dimensional Lie algebra, the dimension of every toric subalgebra is bounded
above by the toric rank. -/
theorem finrank_le_toricRank {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {T : LieSubalgebra K L} (hT : IsToricSubalgebra K L T) :
    Module.finrank K T ≤ toricRank K L :=
  le_csSup (bddAbove_toricRank K L) ⟨T, hT, rfl⟩

/-- The toric rank of a finite-dimensional Lie algebra does not exceed its dimension. -/
theorem toricRank_le_finrank (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    toricRank K L ≤ Module.finrank K L :=
  csSup_le (nonempty_toricRank K L) fun _ ⟨T, _, hd⟩ ↦ hd ▸ Submodule.finrank_le T.toSubmodule

/-- Every finite-dimensional Lie algebra contains a toric Lie subalgebra whose dimension equals
its toric rank. -/
theorem exists_isToricSubalgebra_finrank_eq_toricRank (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ T : LieSubalgebra K L, IsToricSubalgebra K L T ∧ Module.finrank K T = toricRank K L :=
  Nat.sSup_mem (nonempty_toricRank K L) (bddAbove_toricRank K L)

/-- Isomorphic Lie algebras have equal toric rank. -/
theorem toricRank_congr {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    toricRank K L = toricRank K L' := by
  rw [toricRank, toricRank]
  congr 1
  ext d
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.toLieHom, (isToricSubalgebra_map_equiv e T).mpr hT, ?_⟩
    exact (e.lieSubalgebraMap T).toLinearEquiv.finrank_eq.symm
  · rintro ⟨T', hT', rfl⟩
    refine ⟨T'.map e.symm.toLieHom, (isToricSubalgebra_map_equiv e.symm T').mpr hT', ?_⟩
    exact (e.symm.lieSubalgebraMap T').toLinearEquiv.finrank_eq.symm

/-- For a finite-dimensional abelian Lie algebra whose elements all act semisimply in the
adjoint representation, the toric rank equals the dimension. -/
theorem toricRank_eq_finrank_of_isLieAbelian (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsLieAbelian L]
    (hss : ∀ x : L, (LieAlgebra.ad K L x).IsSemisimple) :
    toricRank K L = Module.finrank K L := by
  refine le_antisymm (toricRank_le_finrank K L) ?_
  have htop : IsToricSubalgebra K L (⊤ : LieSubalgebra K L) :=
    ⟨(lie_abelian_iff_equiv_lie_abelian LieSubalgebra.topEquiv).mpr inferInstance,
      fun x _ ↦ hss x⟩
  rw [← LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq]
  exact finrank_le_toricRank htop

/-! ### Nilradical extensions, solvable extensions, and characteristic nilpotency -/

/-- A Lie algebra `L` over `K` is a *nilradical extension* of `N` if `L` is finite-dimensional
and its nilradical is isomorphic to `N`. -/
@[expose] def IsNilradicalExtension (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  Module.Finite K L ∧ Nonempty (TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ N)

/-- Definitional unfolding of `IsNilradicalExtension`. -/
theorem isNilradicalExtension_def (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsNilradicalExtension K N L ↔
      Module.Finite K L ∧ Nonempty (TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ N) :=
  Iff.rfl

/-- Characterization of nilradical extensions. -/
@[simp, grind =]
theorem isNilradicalExtension_iff (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsNilradicalExtension K N L ↔
      Module.Finite K L ∧ Nonempty (TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ N) :=
  Iff.rfl

/-- A Lie algebra equivalence induces an equivalence between nilradicals. -/
def nilradicalEquivOfEquiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ TauCeti.LieAlgebra.nilradical K L' where
  toFun x := ⟨e x.1, TauCeti.LieAlgebra.nilradical_map_equiv K L e ▸ LieIdeal.mem_map x.2⟩
  invFun y := ⟨e.symm y.1,
    TauCeti.LieAlgebra.nilradical_map_equiv K L' e.symm ▸ LieIdeal.mem_map y.2⟩
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' t x := Subtype.ext (e.map_smul t x.1)
  map_lie' {x y} := Subtype.ext (e.map_lie x.1 y.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Being a nilradical extension of `N` is invariant under Lie algebra equivalence in `L`. -/
theorem isNilradicalExtension_congr_right {K N L L' : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    IsNilradicalExtension K N L ↔ IsNilradicalExtension K N L' := by
  rw [isNilradicalExtension_iff, isNilradicalExtension_iff]
  refine and_congr
    ⟨fun h ↦ by let _ := h; exact Module.Finite.equiv e.toLinearEquiv,
      fun h ↦ by let _ := h; exact Module.Finite.equiv e.symm.toLinearEquiv⟩
    ⟨fun ⟨φ⟩ ↦ ⟨(nilradicalEquivOfEquiv e).symm.trans φ⟩,
      fun ⟨φ⟩ ↦ ⟨(nilradicalEquivOfEquiv e).trans φ⟩⟩

/-- Being a nilradical extension of `N` is invariant under Lie algebra equivalence in `N`. -/
theorem isNilradicalExtension_congr_left {K N N' L : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N'] [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsNilradicalExtension K N L ↔ IsNilradicalExtension K N' L := by
  rw [isNilradicalExtension_iff, isNilradicalExtension_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨φ.trans e⟩, fun ⟨φ⟩ ↦ ⟨φ.trans e.symm⟩⟩

/-- Any finite-dimensional nilpotent Lie algebra is a nilradical extension of itself. -/
theorem isNilradicalExtension_self (K N : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [Module.Finite K N] [LieRing.IsNilpotent N] :
    IsNilradicalExtension K N N := by
  refine ⟨inferInstance, ⟨?_⟩⟩
  rw [TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent]
  exact LieIdeal.topEquiv

/-- A Lie algebra `L` over `K` is a *solvable extension* of `N` if it is a solvable nilradical
extension of `N`. -/
@[expose] def IsSolvableExtension (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsNilradicalExtension K N L ∧ LieAlgebra.IsSolvable L

/-- Definitional unfolding of `IsSolvableExtension`. -/
theorem isSolvableExtension_def (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsSolvableExtension K N L ↔ IsNilradicalExtension K N L ∧ LieAlgebra.IsSolvable L :=
  Iff.rfl

/-- Characterization of solvable extensions. -/
@[simp, grind =]
theorem isSolvableExtension_iff (K N L : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsSolvableExtension K N L ↔
      (Module.Finite K L ∧ Nonempty (TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ N)) ∧
        LieAlgebra.IsSolvable L :=
  Iff.rfl

/-- Being a solvable extension of `N` is invariant under Lie algebra equivalence in `L`. -/
theorem isSolvableExtension_congr_right {K N L L' : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    IsSolvableExtension K N L ↔ IsSolvableExtension K N L' := by
  rw [isSolvableExtension_def, isSolvableExtension_def]
  exact and_congr (isNilradicalExtension_congr_right e) (LieAlgebra.solvable_iff_equiv_solvable e)

/-- Being a solvable extension of `N` is invariant under Lie algebra equivalence in `N`. -/
theorem isSolvableExtension_congr_left {K N N' L : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N'] [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsSolvableExtension K N L ↔ IsSolvableExtension K N' L := by
  rw [isSolvableExtension_def, isSolvableExtension_def]
  exact and_congr_left fun _ ↦ isNilradicalExtension_congr_left e

/-- A Lie algebra `N` over `K` is *characteristically nilpotent* if its Lie algebra of
derivations `LieDerivation K N N` is nilpotent. -/
@[expose] def IsCharacteristicallyNilpotent (K N : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] : Prop :=
  LieRing.IsNilpotent (LieDerivation K N N)

/-- Definitional unfolding of `IsCharacteristicallyNilpotent`. -/
theorem isCharacteristicallyNilpotent_def (K N : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] :
    IsCharacteristicallyNilpotent K N ↔ LieRing.IsNilpotent (LieDerivation K N N) :=
  Iff.rfl

/-- Characterization of characteristically nilpotent Lie algebras. -/
@[simp, grind =]
theorem isCharacteristicallyNilpotent_iff (K N : Type*) [CommRing K]
    [LieRing N] [LieAlgebra K N] :
    IsCharacteristicallyNilpotent K N ↔ LieRing.IsNilpotent (LieDerivation K N N) :=
  Iff.rfl

private theorem lieEquiv_toLinearMap_apply {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (e : A ≃ₗ⁅K⁆ B) (x : A) :
    e.toLinearMap x = e x :=
  rfl

/-- A Lie algebra equivalence induces an equivalence between Lie derivation algebras by
conjugation. -/
@[expose] def lieDerivationCongr {K N N' : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    (e : N ≃ₗ⁅K⁆ N') : LieDerivation K N N ≃ₗ⁅K⁆ LieDerivation K N' N' where
  toFun D :=
    { toLinearMap := e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LieDerivation.coeFn_coe,
          lieEquiv_toLinearMap_apply]
        have hab : ⁅a, b⁆ = e ⁅e.symm a, e.symm b⁆ := by
          rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
        rw [hab]
        change e (D (e.symm (e ⁅e.symm a, e.symm b⁆))) =
          ⁅a, e (D (e.symm b))⁆ - ⁅b, e (D (e.symm a))⁆
        rw [e.symm_apply_apply, D.apply_lie_eq_sub, map_sub, e.map_lie, e.map_lie,
          e.apply_symm_apply, e.apply_symm_apply] }
  invFun D :=
    { toLinearMap := e.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toLinearMap
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LieDerivation.coeFn_coe,
          lieEquiv_toLinearMap_apply]
        have hab : ⁅a, b⁆ = e.symm ⁅e a, e b⁆ := by
          rw [e.symm.map_lie, e.symm_apply_apply, e.symm_apply_apply]
        rw [hab]
        change e.symm (D (e (e.symm ⁅e a, e b⁆))) =
          ⁅a, e.symm (D (e b))⁆ - ⁅b, e.symm (D (e a))⁆
        rw [e.apply_symm_apply, D.apply_lie_eq_sub, map_sub, e.symm.map_lie, e.symm.map_lie,
          e.symm_apply_apply, e.symm_apply_apply] }
  map_add' D₁ D₂ := by ext a; simp
  map_smul' t D := by ext a; simp
  map_lie' {D₁ D₂} := by
    ext a
    rw [LieDerivation.commutator_apply]
    change e (⁅D₁, D₂⁆ (e.symm a)) =
      e (D₁ (e.symm (e (D₂ (e.symm a))))) - e (D₂ (e.symm (e (D₁ (e.symm a)))))
    rw [LieDerivation.commutator_apply, map_sub, e.symm_apply_apply, e.symm_apply_apply]
  left_inv D := by
    ext a
    change e.symm (e (D (e.symm (e a)))) = D a
    simp
  right_inv D := by
    ext a
    change e (e.symm (D (e (e.symm a)))) = D a
    simp

/-- Characteristic nilpotency is invariant under Lie algebra equivalence. -/
theorem isCharacteristicallyNilpotent_congr {K N N' : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    (e : N ≃ₗ⁅K⁆ N') :
    IsCharacteristicallyNilpotent K N ↔ IsCharacteristicallyNilpotent K N' := by
  rw [isCharacteristicallyNilpotent_iff, isCharacteristicallyNilpotent_iff]
  exact ⟨fun _ ↦ (lieDerivationCongr e).symm.injective.lieAlgebra_isNilpotent,
    fun _ ↦ (lieDerivationCongr e).injective.lieAlgebra_isNilpotent⟩

/-! ### Dimension-maximal and inclusion-maximal extensions -/

/-- A nilradical extension `L` of `N` is *dimension-maximal* if no nilradical extension of `N`
has strictly larger dimension than `L`. -/
@[expose] def IsDimensionMaximalExtension (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsNilradicalExtension K N L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsNilradicalExtension K N L' → Module.finrank K L' ≤ Module.finrank K L

/-- Definitional unfolding of `IsDimensionMaximalExtension`. -/
theorem isDimensionMaximalExtension_def (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalExtension K N L ↔
      IsNilradicalExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Characterization of dimension-maximal nilradical extensions. -/
@[simp, grind =]
theorem isDimensionMaximalExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalExtension K N L ↔
      IsNilradicalExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Universe-polymorphic dimension bound for a dimension-maximal nilradical extension. -/
theorem finrank_le_of_isDimensionMaximalExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsDimensionMaximalExtension K N L) (hL' : IsNilradicalExtension K N L') :
    Module.finrank K L' ≤ Module.finrank K L := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hL'.1
  rw [← e.toLinearEquiv.finrank_eq]
  exact hL.2 M ((isNilradicalExtension_congr_right e).mpr hL')

/-- A nilradical extension `L` of `N` is *inclusion-maximal* if every injective Lie algebra
homomorphism from `L` into any nilradical extension of `N` is surjective. -/
@[expose] def IsInclusionMaximalExtension (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsNilradicalExtension K N L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsNilradicalExtension K N L' →
        ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f

/-- Definitional unfolding of `IsInclusionMaximalExtension`. -/
theorem isInclusionMaximalExtension_def (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalExtension K N L ↔
      IsNilradicalExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Characterization of inclusion-maximal nilradical extensions. -/
@[simp, grind =]
theorem isInclusionMaximalExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalExtension K N L ↔
      IsNilradicalExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Universe-polymorphic surjectivity elimination for an inclusion-maximal nilradical
extension. -/
theorem surjective_of_isInclusionMaximalExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsInclusionMaximalExtension K N L) (hL' : IsNilradicalExtension K N L')
    (f : L →ₗ⁅K⁆ L') (hf : Function.Injective f) :
    Function.Surjective f := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hL'.1
  have hM : IsNilradicalExtension K N M := (isNilradicalExtension_congr_right e).mpr hL'
  have hsurj := hL.2 M hM (e.symm.toLieHom.comp f) (e.symm.injective.comp hf)
  intro y
  obtain ⟨x, hx⟩ := hsurj (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

/-- Every dimension-maximal nilradical extension over a field is inclusion-maximal. -/
theorem IsDimensionMaximalExtension.isInclusionMaximalExtension
    {K : Type u} {N : Type v} {L : Type w}
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    (hL : IsDimensionMaximalExtension K N L) :
    IsInclusionMaximalExtension K N L :=
  ⟨hL.1, fun L' _ _ hL' f hf ↦
    surjective_of_injective_of_finrank_le hL.1.1 hL'.1 f.toLinearMap hf (hL.2 L' hL')⟩

/-- Dimension-maximality of nilradical extensions is invariant under equivalence in `L`. -/
theorem isDimensionMaximalExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [CommRing K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsDimensionMaximalExtension K N L ↔ IsDimensionMaximalExtension K N L₁ := by
  rw [isDimensionMaximalExtension_def, isDimensionMaximalExtension_def]
  refine and_congr (isNilradicalExtension_congr_right e) ?_
  simp only [e.toLinearEquiv.finrank_eq]

/-- Inclusion-maximality of nilradical extensions is invariant under equivalence in `L`. -/
theorem isInclusionMaximalExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [CommRing K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsInclusionMaximalExtension K N L ↔ IsInclusionMaximalExtension K N L₁ := by
  rw [isInclusionMaximalExtension_def, isInclusionMaximalExtension_def]
  refine and_congr (isNilradicalExtension_congr_right e) ?_
  constructor
  · intro h L' _ _ hL' f hf
    have hsurj := h L' hL' (f.comp e.toLieHom) (hf.comp e.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e x, hx⟩
  · intro h L' _ _ hL' f hf
    have hsurj := h L' hL' (f.comp e.symm.toLieHom) (hf.comp e.symm.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e.symm x, hx⟩

/-- Dimension-maximality of nilradical extensions is invariant under equivalence in `N`. -/
theorem isDimensionMaximalExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v} {L : Type w}
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsDimensionMaximalExtension K N L ↔ IsDimensionMaximalExtension K N' L := by
  rw [isDimensionMaximalExtension_def, isDimensionMaximalExtension_def]
  refine and_congr (isNilradicalExtension_congr_left e) ?_
  refine forall₃_congr fun L' _ _ ↦ ?_
  rw [isNilradicalExtension_congr_left e]

/-- Inclusion-maximality of nilradical extensions is invariant under equivalence in `N`. -/
theorem isInclusionMaximalExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v} {L : Type w}
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsInclusionMaximalExtension K N L ↔ IsInclusionMaximalExtension K N' L := by
  rw [isInclusionMaximalExtension_def, isInclusionMaximalExtension_def]
  refine and_congr (isNilradicalExtension_congr_left e) ?_
  refine forall₃_congr fun L' _ _ ↦ ?_
  rw [isNilradicalExtension_congr_left e]

/-- A solvable extension `L` of `N` is *dimension-maximal* if no solvable extension of `N` has
strictly larger dimension than `L`. -/
@[expose] def IsDimensionMaximalSolvableExtension (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsSolvableExtension K N L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsSolvableExtension K N L' → Module.finrank K L' ≤ Module.finrank K L

/-- Definitional unfolding of `IsDimensionMaximalSolvableExtension`. -/
theorem isDimensionMaximalSolvableExtension_def (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalSolvableExtension K N L ↔
      IsSolvableExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsSolvableExtension K N L' → Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Characterization of dimension-maximal solvable extensions. -/
@[simp, grind =]
theorem isDimensionMaximalSolvableExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalSolvableExtension K N L ↔
      IsSolvableExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsSolvableExtension K N L' → Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Universe-polymorphic dimension bound for a dimension-maximal solvable extension. -/
theorem finrank_le_of_isDimensionMaximalSolvableExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsDimensionMaximalSolvableExtension K N L) (hL' : IsSolvableExtension K N L') :
    Module.finrank K L' ≤ Module.finrank K L := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hL'.1.1
  rw [← e.toLinearEquiv.finrank_eq]
  exact hL.2 M ((isSolvableExtension_congr_right e).mpr hL')

/-- A solvable extension `L` of `N` is *inclusion-maximal* if every injective Lie algebra
homomorphism from `L` into any solvable extension of `N` is surjective. -/
@[expose] def IsInclusionMaximalSolvableExtension (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsSolvableExtension K N L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsSolvableExtension K N L' →
        ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f

/-- Definitional unfolding of `IsInclusionMaximalSolvableExtension`. -/
theorem isInclusionMaximalSolvableExtension_def (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalSolvableExtension K N L ↔
      IsSolvableExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsSolvableExtension K N L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Characterization of inclusion-maximal solvable extensions. -/
@[simp, grind =]
theorem isInclusionMaximalSolvableExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalSolvableExtension K N L ↔
      IsSolvableExtension K N L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsSolvableExtension K N L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Universe-polymorphic surjectivity elimination for an inclusion-maximal solvable
extension. -/
theorem surjective_of_isInclusionMaximalSolvableExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsInclusionMaximalSolvableExtension K N L) (hL' : IsSolvableExtension K N L')
    (f : L →ₗ⁅K⁆ L') (hf : Function.Injective f) :
    Function.Surjective f := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hL'.1.1
  have hM : IsSolvableExtension K N M := (isSolvableExtension_congr_right e).mpr hL'
  have hsurj := hL.2 M hM (e.symm.toLieHom.comp f) (e.symm.injective.comp hf)
  intro y
  obtain ⟨x, hx⟩ := hsurj (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

/-- Every dimension-maximal solvable extension over a field is inclusion-maximal. -/
theorem IsDimensionMaximalSolvableExtension.isInclusionMaximalSolvableExtension
    {K : Type u} {N : Type v} {L : Type w}
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    (hL : IsDimensionMaximalSolvableExtension K N L) :
    IsInclusionMaximalSolvableExtension K N L :=
  ⟨hL.1, fun L' _ _ hL' f hf ↦
    surjective_of_injective_of_finrank_le hL.1.1.1 hL'.1.1 f.toLinearMap hf (hL.2 L' hL')⟩

/-- Dimension-maximality of solvable extensions is invariant under equivalence in `L`. -/
theorem isDimensionMaximalSolvableExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [CommRing K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsDimensionMaximalSolvableExtension K N L ↔ IsDimensionMaximalSolvableExtension K N L₁ := by
  rw [isDimensionMaximalSolvableExtension_def, isDimensionMaximalSolvableExtension_def]
  refine and_congr (isSolvableExtension_congr_right e) ?_
  simp only [e.toLinearEquiv.finrank_eq]

/-- Inclusion-maximality of solvable extensions is invariant under equivalence in `L`. -/
theorem isInclusionMaximalSolvableExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [CommRing K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsInclusionMaximalSolvableExtension K N L ↔ IsInclusionMaximalSolvableExtension K N L₁ := by
  rw [isInclusionMaximalSolvableExtension_def, isInclusionMaximalSolvableExtension_def]
  refine and_congr (isSolvableExtension_congr_right e) ?_
  constructor
  · intro h L' _ _ hL' f hf
    have hsurj := h L' hL' (f.comp e.toLieHom) (hf.comp e.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e x, hx⟩
  · intro h L' _ _ hL' f hf
    have hsurj := h L' hL' (f.comp e.symm.toLieHom) (hf.comp e.symm.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e.symm x, hx⟩

/-- Dimension-maximality of solvable extensions is invariant under equivalence in `N`. -/
theorem isDimensionMaximalSolvableExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v} {L : Type w}
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsDimensionMaximalSolvableExtension K N L ↔ IsDimensionMaximalSolvableExtension K N' L := by
  rw [isDimensionMaximalSolvableExtension_def, isDimensionMaximalSolvableExtension_def]
  refine and_congr (isSolvableExtension_congr_left e) ?_
  refine forall₃_congr fun L' _ _ ↦ ?_
  rw [isSolvableExtension_congr_left e]

/-- Inclusion-maximality of solvable extensions is invariant under equivalence in `N`. -/
theorem isInclusionMaximalSolvableExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v} {L : Type w}
    [CommRing K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsInclusionMaximalSolvableExtension K N L ↔ IsInclusionMaximalSolvableExtension K N' L := by
  rw [isInclusionMaximalSolvableExtension_def, isInclusionMaximalSolvableExtension_def]
  refine and_congr (isSolvableExtension_congr_left e) ?_
  refine forall₃_congr fun L' _ _ ↦ ?_
  rw [isSolvableExtension_congr_left e]

/-! ### Exact Lie algebras, split Lie algebras, and Malcev splittings -/

/-- A finite-dimensional Lie algebra `L` over `K` is *exact* if for every Levi complement `S`
of the solvable radical of `L`, the kernel of the adjoint action of `S` on the nilradical of `L`
is trivial. -/
@[expose] def IsExactLieAlgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  FiniteDimensional K L ∧
    ∀ S : LieSubalgebra K L,
      IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule →
        ∀ s ∈ S, (∀ n ∈ TauCeti.LieAlgebra.nilradical K L, ⁅s, n⁆ = 0) → s = 0

/-- Definitional unfolding of `IsExactLieAlgebra`. -/
theorem isExactLieAlgebra_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsExactLieAlgebra K L ↔
      FiniteDimensional K L ∧
        ∀ S : LieSubalgebra K L,
          IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule →
            ∀ s ∈ S, (∀ n ∈ TauCeti.LieAlgebra.nilradical K L, ⁅s, n⁆ = 0) → s = 0 :=
  Iff.rfl

/-- Characterization of exact Lie algebras. -/
@[simp, grind =]
theorem isExactLieAlgebra_iff (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsExactLieAlgebra K L ↔
      FiniteDimensional K L ∧
        ∀ S : LieSubalgebra K L,
          IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule →
            ∀ s ∈ S, (∀ n ∈ TauCeti.LieAlgebra.nilradical K L, ⁅s, n⁆ = 0) → s = 0 :=
  Iff.rfl

/-- Exactness of a Lie algebra is invariant under Lie algebra equivalence. -/
theorem isExactLieAlgebra_congr {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    IsExactLieAlgebra K L ↔ IsExactLieAlgebra K L' := by
  rw [isExactLieAlgebra_def, isExactLieAlgebra_def]
  refine and_congr
    ⟨fun h ↦ by let _ := h; exact Module.Finite.equiv e.toLinearEquiv,
      fun h ↦ by let _ := h; exact Module.Finite.equiv e.symm.toLinearEquiv⟩
    ?_
  let φ := Submodule.orderIsoMapComap e.toLinearEquiv
  constructor
  · intro h S' hS' s' hs' hcent
    let S := S'.map e.symm.toLieHom
    have hcomp : IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule := by
      refine (φ.isCompl_iff (x := (LieAlgebra.radical K L).toSubmodule)
        (y := S.toSubmodule)).mpr ?_
      have h1 : φ (LieAlgebra.radical K L).toSubmodule = (LieAlgebra.radical K L').toSubmodule :=
        radical_toSubmodule_map_equiv e
      have h2 : φ S.toSubmodule = S'.toSubmodule := by
        change (S'.toSubmodule.map e.symm.toLinearMap).map e.toLinearMap = S'.toSubmodule
        ext x
        simp
      rw [h1, h2]
      exact hS'
    have hzero : e.symm s' = 0 := by
      refine h S hcomp (e.symm s') ((LieSubalgebra.mem_map e.symm.toLieHom S' (e.symm s')).mpr
        ⟨s', hs', rfl⟩) fun n hn ↦ ?_
      have hn' : e n ∈ TauCeti.LieAlgebra.nilradical K L' :=
        TauCeti.LieAlgebra.nilradical_map_equiv K L e ▸ LieIdeal.mem_map hn
      have hbr : ⁅s', e n⁆ = 0 := hcent (e n) hn'
      apply e.injective
      simpa using hbr
    simpa using congrArg e hzero
  · intro h S hS s hs hcent
    let S' := S.map e.toLieHom
    have hcomp : IsCompl (LieAlgebra.radical K L').toSubmodule S'.toSubmodule := by
      rw [← radical_toSubmodule_map_equiv e]
      exact (φ.isCompl_iff (x := (LieAlgebra.radical K L).toSubmodule) (y := S.toSubmodule)).mp hS
    have hzero : e s = 0 := by
      refine h S' hcomp (e s) ((LieSubalgebra.mem_map e.toLieHom S (e s)).mpr ⟨s, hs, rfl⟩)
        fun n' hn' ↦ ?_
      have hn : e.symm n' ∈ TauCeti.LieAlgebra.nilradical K L :=
        TauCeti.LieAlgebra.nilradical_map_equiv K L' e.symm ▸ LieIdeal.mem_map hn'
      have hbr : ⁅s, e.symm n'⁆ = 0 := hcent (e.symm n') hn
      apply e.symm.injective
      simpa using hbr
    exact e.injective (by simpa using hzero)

/-- A finite-dimensional Lie algebra `L` over `K` is *split* if it decomposes as a sum
`S ⊔ T ⊔ nilradical K L` where `S` is a semisimple Lie subalgebra, `T` is an abelian Lie
subalgebra centralizing `S`, and every nonzero element of `T` has nontrivial semisimple adjoint
action on `L`. -/
@[expose] def IsSplitLieAlgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  FiniteDimensional K L ∧
    ∃ (S T : LieSubalgebra K L),
      LieAlgebra.IsSemisimple K S ∧
        IsLieAbelian T ∧
        (S.toSubmodule ⊔ T.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤) ∧
        (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
        (∀ t ∈ T, (LieAlgebra.ad K L t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K L t ≠ 0))

/-- Definitional unfolding of `IsSplitLieAlgebra`. -/
theorem isSplitLieAlgebra_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsSplitLieAlgebra K L ↔
      FiniteDimensional K L ∧
        ∃ (S T : LieSubalgebra K L),
          LieAlgebra.IsSemisimple K S ∧
            IsLieAbelian T ∧
            (S.toSubmodule ⊔ T.toSubmodule ⊔
              (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤) ∧
            (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
            (∀ t ∈ T, (LieAlgebra.ad K L t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K L t ≠ 0)) :=
  Iff.rfl

/-- Characterization of split Lie algebras. -/
@[simp, grind =]
theorem isSplitLieAlgebra_iff (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    IsSplitLieAlgebra K L ↔
      FiniteDimensional K L ∧
        ∃ (S T : LieSubalgebra K L),
          LieAlgebra.IsSemisimple K S ∧
            IsLieAbelian T ∧
            (S.toSubmodule ⊔ T.toSubmodule ⊔
              (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤) ∧
            (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
            (∀ t ∈ T, (LieAlgebra.ad K L t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K L t ≠ 0)) :=
  Iff.rfl

/-- Splitness of a Lie algebra transfers forward along a Lie algebra equivalence. -/
theorem isSplitLieAlgebra_of_equiv {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (hL : IsSplitLieAlgebra K L) :
    IsSplitLieAlgebra K L' := by
  rcases hL with ⟨_, S, T, hS, hT, hsup, hcomm, had⟩
  refine ⟨e.toLinearEquiv.finiteDimensional, S.map e.toLieHom, T.map e.toLieHom, ?_, ?_, ?_, ?_, ?_⟩
  · have := hS
    exact isSemisimple_of_equiv (e.lieSubalgebraMap S)
  · have := hT
    exact (lie_abelian_iff_equiv_lie_abelian (e.lieSubalgebraMap T)).mp this
  · rw [← nilradical_toSubmodule_map_equiv e]
    change S.toSubmodule.map e.toLinearMap ⊔ T.toSubmodule.map e.toLinearMap ⊔
      (TauCeti.LieAlgebra.nilradical K L).toSubmodule.map e.toLinearMap = ⊤
    rw [← Submodule.map_sup, ← Submodule.map_sup, hsup, Submodule.map_top]
    exact e.toLinearEquiv.range
  · rintro t' ht' s' hs'
    obtain ⟨t, ht, rfl⟩ := (LieSubalgebra.mem_map e.toLieHom T t').mp ht'
    obtain ⟨s, hs, rfl⟩ := (LieSubalgebra.mem_map e.toLieHom S s').mp hs'
    simp only [LieEquiv.coe_toLieHom]
    rw [← e.map_lie, hcomm t ht s hs, map_zero]
  · rintro t' ht'
    obtain ⟨t, ht, rfl⟩ := (LieSubalgebra.mem_map e.toLieHom T t').mp ht'
    refine ⟨(isSemisimple_ad_map_equiv e t).mpr (had t ht).1, fun het had0 ↦ ?_⟩
    have ht0 : t ≠ 0 := fun h ↦ het (by simp [h])
    apply (had t ht).2 ht0
    ext y
    apply e.injective
    have h1 := LinearMap.congr_fun had0 (e y)
    simpa using h1

/-- Splitness of a Lie algebra is invariant under Lie algebra equivalence. -/
theorem isSplitLieAlgebra_congr {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') :
    IsSplitLieAlgebra K L ↔ IsSplitLieAlgebra K L' :=
  ⟨isSplitLieAlgebra_of_equiv e, isSplitLieAlgebra_of_equiv e.symm⟩

/-- An injective Lie algebra homomorphism `α : L →ₗ⁅K⁆ M` into a split Lie algebra
`M = S + T + U` is a *Malcev splitting* of `L` if `α.range` is an ideal of `M` such that
`α.range ⊔ nilradical K M = ⊤` and `M` is the semidirect sum of the toric subalgebra `T`
(from the split decomposition `M = S + T + U`) and `α.range`. -/
@[expose] def IsMalcevSplitting (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) : Prop :=
  Function.Injective α ∧
    FiniteDimensional K M ∧
    (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
    (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
    ∃ (S T : LieSubalgebra K M),
      LieAlgebra.IsSemisimple K S ∧
        IsLieAbelian T ∧
        (S.toSubmodule ⊔ T.toSubmodule ⊔
          (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
        (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
        (∀ t ∈ T, (LieAlgebra.ad K M t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K M t ≠ 0)) ∧
        IsCompl α.range.toSubmodule T.toSubmodule

/-- Definitional unfolding of `IsMalcevSplitting`. -/
theorem isMalcevSplitting_def (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) :
    IsMalcevSplitting K L M α ↔
      Function.Injective α ∧
        FiniteDimensional K M ∧
        (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
        (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
        ∃ (S T : LieSubalgebra K M),
          LieAlgebra.IsSemisimple K S ∧
            IsLieAbelian T ∧
            (S.toSubmodule ⊔ T.toSubmodule ⊔
              (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
            (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
            (∀ t ∈ T, (LieAlgebra.ad K M t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K M t ≠ 0)) ∧
            IsCompl α.range.toSubmodule T.toSubmodule :=
  Iff.rfl

/-- Characterization of Malcev splittings. -/
@[simp, grind =]
theorem isMalcevSplitting_iff (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) :
    IsMalcevSplitting K L M α ↔
      Function.Injective α ∧
        FiniteDimensional K M ∧
        (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
        (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
        ∃ (S T : LieSubalgebra K M),
          LieAlgebra.IsSemisimple K S ∧
            IsLieAbelian T ∧
            (S.toSubmodule ⊔ T.toSubmodule ⊔
              (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
            (∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) ∧
            (∀ t ∈ T, (LieAlgebra.ad K M t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K M t ≠ 0)) ∧
            IsCompl α.range.toSubmodule T.toSubmodule :=
  Iff.rfl

/-- The target Lie algebra of a Malcev splitting is split. -/
theorem isSplitLieAlgebra_of_isMalcevSplitting {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    {α : L →ₗ⁅K⁆ M} (hα : IsMalcevSplitting K L M α) :
    IsSplitLieAlgebra K M := by
  rcases hα with ⟨_, hfin, _, _, S, T, hS, hT, hsup, hcomm, had, _⟩
  exact ⟨hfin, S, T, hS, hT, hsup, hcomm, had⟩

private theorem range_comp_equiv {K L' L M : Type*} [CommRing K]
    [LieRing L'] [LieAlgebra K L'] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (eL : L' ≃ₗ⁅K⁆ L) (α : L →ₗ⁅K⁆ M) :
    (α.comp eL.toLieHom).range = α.range := by
  ext y
  refine ⟨fun ⟨x', hx'⟩ ↦ ⟨eL x', hx'⟩, fun ⟨x, hx⟩ ↦ ⟨eL.symm x, ?_⟩⟩
  simpa using hx

private theorem range_equiv_comp {K L M M' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M] [LieRing M'] [LieAlgebra K M']
    (eM : M ≃ₗ⁅K⁆ M') (α : L →ₗ⁅K⁆ M) :
    (eM.toLieHom.comp α).range = α.range.map eM.toLieHom := by
  ext y
  simp

/-- Precomposing a homomorphism with a Lie algebra equivalence preserves `IsMalcevSplitting`. -/
theorem isMalcevSplitting_comp_equiv_left {K L' L M : Type*} [Field K]
    [LieRing L'] [LieAlgebra K L'] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (eL : L' ≃ₗ⁅K⁆ L) (α : L →ₗ⁅K⁆ M) :
    IsMalcevSplitting K L' M (α.comp eL.toLieHom) ↔ IsMalcevSplitting K L M α := by
  rw [isMalcevSplitting_def, isMalcevSplitting_def, range_comp_equiv eL α]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by simpa using h.comp eL.symm.injective, fun h ↦ h.comp eL.injective⟩

private theorem isMalcevSplitting_comp_equiv_right_aux {K L A B : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (φ : A ≃ₗ⁅K⁆ B) (β : L →ₗ⁅K⁆ A)
    (h : IsMalcevSplitting K L A β) :
    IsMalcevSplitting K L B (φ.toLieHom.comp β) := by
  rcases h with ⟨hinj, hfin, ⟨I, hI⟩, hsup, S, T, hS, hT, hsupST, hcomm, hadT, hcomp⟩
  refine ⟨φ.injective.comp hinj, φ.toLinearEquiv.finiteDimensional,
    ⟨mapIdealOfEquiv φ I, ?_⟩, ?_, S.map φ.toLieHom, T.map φ.toLieHom,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [range_equiv_comp]
    ext y
    simp [mapIdealOfEquiv, ← hI]
  · rw [range_equiv_comp, ← nilradical_toSubmodule_map_equiv φ]
    change β.range.toSubmodule.map φ.toLinearMap ⊔
      (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map φ.toLinearMap = ⊤
    rw [← Submodule.map_sup, hsup, Submodule.map_top]
    exact φ.toLinearEquiv.range
  · have := hS
    exact isSemisimple_of_equiv (φ.lieSubalgebraMap S)
  · have := hT
    exact (lie_abelian_iff_equiv_lie_abelian (φ.lieSubalgebraMap T)).mp this
  · rw [← nilradical_toSubmodule_map_equiv φ]
    change S.toSubmodule.map φ.toLinearMap ⊔ T.toSubmodule.map φ.toLinearMap ⊔
      (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map φ.toLinearMap = ⊤
    rw [← Submodule.map_sup, ← Submodule.map_sup, hsupST, Submodule.map_top]
    exact φ.toLinearEquiv.range
  · rintro t' ht' s' hs'
    obtain ⟨t, ht, rfl⟩ := (LieSubalgebra.mem_map φ.toLieHom T t').mp ht'
    obtain ⟨s, hs, rfl⟩ := (LieSubalgebra.mem_map φ.toLieHom S s').mp hs'
    simp only [LieEquiv.coe_toLieHom]
    rw [← φ.map_lie, hcomm t ht s hs, map_zero]
  · rintro t' ht'
    obtain ⟨t, ht, rfl⟩ := (LieSubalgebra.mem_map φ.toLieHom T t').mp ht'
    refine ⟨(isSemisimple_ad_map_equiv φ t).mpr (hadT t ht).1, fun hφt had0 ↦ ?_⟩
    have ht0 : t ≠ 0 := fun h ↦ hφt (by simp [h])
    apply (hadT t ht).2 ht0
    ext y
    apply φ.injective
    have h1 := LinearMap.congr_fun had0 (φ y)
    simpa using h1
  · rw [range_equiv_comp]
    exact ((Submodule.orderIsoMapComap φ.toLinearEquiv).isCompl_iff
      (x := β.range.toSubmodule) (y := T.toSubmodule)).mp hcomp

/-- Postcomposing a homomorphism with a Lie algebra equivalence preserves `IsMalcevSplitting`. -/
theorem isMalcevSplitting_comp_equiv_right {K L M M' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M] [LieRing M'] [LieAlgebra K M']
    (eM : M ≃ₗ⁅K⁆ M') (α : L →ₗ⁅K⁆ M) :
    IsMalcevSplitting K L M' (eM.toLieHom.comp α) ↔ IsMalcevSplitting K L M α :=
  ⟨fun h ↦ by
    have h' := isMalcevSplitting_comp_equiv_right_aux eM.symm (eM.toLieHom.comp α) h
    have heq : eM.symm.toLieHom.comp (eM.toLieHom.comp α) = α := by ext x; simp
    rwa [heq] at h',
    isMalcevSplitting_comp_equiv_right_aux eM α⟩

/-- Equivalence transfer for `IsMalcevSplitting`. -/
theorem isMalcevSplitting_congr {K L' L M M' : Type*} [Field K]
    [LieRing L'] [LieAlgebra K L'] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing M'] [LieAlgebra K M']
    (eL : L' ≃ₗ⁅K⁆ L) (eM : M ≃ₗ⁅K⁆ M') (α : L →ₗ⁅K⁆ M) :
    IsMalcevSplitting K L' M' (eM.toLieHom.comp (α.comp eL.toLieHom)) ↔
      IsMalcevSplitting K L M α :=
  (isMalcevSplitting_comp_equiv_right eM (α.comp eL.toLieHom)).trans
    (isMalcevSplitting_comp_equiv_left eL α)

/-- An injective Lie algebra homomorphism `α : L →ₗ⁅K⁆ M` into a split Lie algebra `M` is a
*Malcev-type splitting* of `L` if `α.range` is an ideal of `M` with
`α.range ⊔ nilradical K M = ⊤` and `M` has no proper split Lie subalgebra containing `α.range`. -/
@[expose] def IsMalcevTypeSplitting (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) : Prop :=
  Function.Injective α ∧
    IsSplitLieAlgebra K M ∧
    (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
    (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
    ∀ M' : LieSubalgebra K M, α.range ≤ M' → IsSplitLieAlgebra K M' → M' = ⊤

/-- Definitional unfolding of `IsMalcevTypeSplitting`. -/
theorem isMalcevTypeSplitting_def (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) :
    IsMalcevTypeSplitting K L M α ↔
      Function.Injective α ∧
        IsSplitLieAlgebra K M ∧
        (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
        (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
        ∀ M' : LieSubalgebra K M, α.range ≤ M' → IsSplitLieAlgebra K M' → M' = ⊤ :=
  Iff.rfl

/-- Characterization of Malcev-type splittings. -/
@[simp, grind =]
theorem isMalcevTypeSplitting_iff (K L M : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (α : L →ₗ⁅K⁆ M) :
    IsMalcevTypeSplitting K L M α ↔
      Function.Injective α ∧
        IsSplitLieAlgebra K M ∧
        (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) ∧
        (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) ∧
        ∀ M' : LieSubalgebra K M, α.range ≤ M' → IsSplitLieAlgebra K M' → M' = ⊤ :=
  Iff.rfl

/-- Precomposing a homomorphism with a Lie algebra equivalence preserves
`IsMalcevTypeSplitting`. -/
theorem isMalcevTypeSplitting_comp_equiv_left {K L' L M : Type*} [Field K]
    [LieRing L'] [LieAlgebra K L'] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (eL : L' ≃ₗ⁅K⁆ L) (α : L →ₗ⁅K⁆ M) :
    IsMalcevTypeSplitting K L' M (α.comp eL.toLieHom) ↔ IsMalcevTypeSplitting K L M α := by
  rw [isMalcevTypeSplitting_def, isMalcevTypeSplitting_def, range_comp_equiv eL α]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ by simpa using h.comp eL.symm.injective, fun h ↦ h.comp eL.injective⟩

private theorem isMalcevTypeSplitting_comp_equiv_right_aux {K L A B : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (φ : A ≃ₗ⁅K⁆ B) (β : L →ₗ⁅K⁆ A)
    (h : IsMalcevTypeSplitting K L A β) :
    IsMalcevTypeSplitting K L B (φ.toLieHom.comp β) := by
  rcases h with ⟨hinj, hsplit, ⟨I, hI⟩, hsup, hmin⟩
  refine ⟨φ.injective.comp hinj, isSplitLieAlgebra_of_equiv φ hsplit,
    ⟨mapIdealOfEquiv φ I, ?_⟩, ?_, fun M₁ hle hM₁ ↦ ?_⟩
  · rw [range_equiv_comp]
    ext y
    simp [mapIdealOfEquiv, ← hI]
  · rw [range_equiv_comp, ← nilradical_toSubmodule_map_equiv φ]
    change β.range.toSubmodule.map φ.toLinearMap ⊔
      (TauCeti.LieAlgebra.nilradical K A).toSubmodule.map φ.toLinearMap = ⊤
    rw [← Submodule.map_sup, hsup, Submodule.map_top]
    exact φ.toLinearEquiv.range
  · let M₀ := M₁.map φ.symm.toLieHom
    have hle₀ : β.range ≤ M₀ := by
      intro a ha
      obtain ⟨y, rfl⟩ := ha
      exact (LieSubalgebra.mem_map φ.symm.toLieHom M₁ (β y)).mpr
        ⟨φ (β y), hle ⟨y, rfl⟩, φ.symm_apply_apply (β y)⟩
    have hM₀ : IsSplitLieAlgebra K M₀ := isSplitLieAlgebra_of_equiv (φ.symm.lieSubalgebraMap M₁) hM₁
    have htop₀ : M₀ = ⊤ := hmin M₀ hle₀ hM₀
    rw [eq_top_iff]
    intro b _
    have hb : φ.symm b ∈ M₀ := htop₀ ▸ LieSubalgebra.mem_top _
    obtain ⟨b', hb', hbb'⟩ := (LieSubalgebra.mem_map φ.symm.toLieHom M₁ (φ.symm b)).mp hb
    have heq : b' = b := φ.symm.injective hbb'
    rwa [← heq]

/-- Postcomposing a homomorphism with a Lie algebra equivalence preserves
`IsMalcevTypeSplitting`. -/
theorem isMalcevTypeSplitting_comp_equiv_right {K L M M' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M] [LieRing M'] [LieAlgebra K M']
    (eM : M ≃ₗ⁅K⁆ M') (α : L →ₗ⁅K⁆ M) :
    IsMalcevTypeSplitting K L M' (eM.toLieHom.comp α) ↔ IsMalcevTypeSplitting K L M α :=
  ⟨fun h ↦ by
    have h' := isMalcevTypeSplitting_comp_equiv_right_aux eM.symm (eM.toLieHom.comp α) h
    have heq : eM.symm.toLieHom.comp (eM.toLieHom.comp α) = α := by ext x; simp
    rwa [heq] at h',
    isMalcevTypeSplitting_comp_equiv_right_aux eM α⟩

/-- Equivalence transfer for `IsMalcevTypeSplitting`. -/
theorem isMalcevTypeSplitting_congr {K L' L M M' : Type*} [Field K]
    [LieRing L'] [LieAlgebra K L'] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing M'] [LieAlgebra K M']
    (eL : L' ≃ₗ⁅K⁆ L) (eM : M ≃ₗ⁅K⁆ M') (α : L →ₗ⁅K⁆ M) :
    IsMalcevTypeSplitting K L' M' (eM.toLieHom.comp (α.comp eL.toLieHom)) ↔
      IsMalcevTypeSplitting K L M α :=
  (isMalcevTypeSplitting_comp_equiv_right eM (α.comp eL.toLieHom)).trans
    (isMalcevTypeSplitting_comp_equiv_left eL α)

/-! ### Dimension-maximal and inclusion-maximal exact extensions -/

/-- An exact nilradical extension `L` of `N` is *dimension-maximal* if no exact nilradical
extension of `N` has strictly larger dimension than `L`. -/
@[expose] def IsDimensionMaximalExactExtension (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
        Module.finrank K L' ≤ Module.finrank K L

/-- Definitional unfolding of `IsDimensionMaximalExactExtension`. -/
theorem isDimensionMaximalExactExtension_def (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalExactExtension K N L ↔
      IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
            Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Characterization of dimension-maximal exact extensions. -/
@[simp, grind =]
theorem isDimensionMaximalExactExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsDimensionMaximalExactExtension K N L ↔
      IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
            Module.finrank K L' ≤ Module.finrank K L :=
  Iff.rfl

/-- Universe-polymorphic dimension bound for a dimension-maximal exact extension. -/
theorem finrank_le_of_isDimensionMaximalExactExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsDimensionMaximalExactExtension K N L)
    (hExt' : IsNilradicalExtension K N L') (hExact' : IsExactLieAlgebra K L') :
    Module.finrank K L' ≤ Module.finrank K L := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hExt'.1
  have hM₁ : IsNilradicalExtension K N M := (isNilradicalExtension_congr_right e).mpr hExt'
  have hM₂ : IsExactLieAlgebra K M := (isExactLieAlgebra_congr e).mpr hExact'
  rw [← e.toLinearEquiv.finrank_eq]
  exact hL.2.2 M hM₁ hM₂

/-- An exact nilradical extension `L` of `N` is *inclusion-maximal* if every injective Lie algebra
homomorphism from `L` into any exact nilradical extension of `N` is surjective. -/
@[expose] def IsInclusionMaximalExactExtension (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] : Prop :=
  IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
    ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
      IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
        ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f

/-- Definitional unfolding of `IsInclusionMaximalExactExtension`. -/
theorem isInclusionMaximalExactExtension_def (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalExactExtension K N L ↔
      IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Characterization of inclusion-maximal exact extensions. -/
@[simp, grind =]
theorem isInclusionMaximalExactExtension_iff (K : Type u) (N : Type v) (L : Type w)
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L] :
    IsInclusionMaximalExactExtension K N L ↔
      IsNilradicalExtension K N L ∧ IsExactLieAlgebra K L ∧
        ∀ (L' : Type max u v) [LieRing L'] [LieAlgebra K L'],
          IsNilradicalExtension K N L' → IsExactLieAlgebra K L' →
            ∀ f : L →ₗ⁅K⁆ L', Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- Universe-polymorphic surjectivity elimination for an inclusion-maximal exact extension. -/
theorem surjective_of_isInclusionMaximalExactExtension
    {K : Type u} {N : Type v} {L : Type w} {L' : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (hL : IsInclusionMaximalExactExtension K N L)
    (hExt' : IsNilradicalExtension K N L') (hExact' : IsExactLieAlgebra K L')
    (f : L →ₗ⁅K⁆ L') (hf : Function.Injective f) :
    Function.Surjective f := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := exists_lieEquiv_ulift.{u, v, w'} K L' hExt'.1
  have hM₁ : IsNilradicalExtension K N M := (isNilradicalExtension_congr_right e).mpr hExt'
  have hM₂ : IsExactLieAlgebra K M := (isExactLieAlgebra_congr e).mpr hExact'
  have hsurj := hL.2.2 M hM₁ hM₂ (e.symm.toLieHom.comp f) (e.symm.injective.comp hf)
  intro y
  obtain ⟨x, hx⟩ := hsurj (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

/-- Every dimension-maximal exact extension is inclusion-maximal. -/
theorem IsDimensionMaximalExactExtension.isInclusionMaximalExactExtension
    {K : Type u} {N : Type v} {L : Type w}
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    (hL : IsDimensionMaximalExactExtension K N L) :
    IsInclusionMaximalExactExtension K N L :=
  ⟨hL.1, hL.2.1, fun L' _ _ hExt' hExact' f hf ↦
    surjective_of_injective_of_finrank_le hL.1.1 hExt'.1 f.toLinearMap hf
      (hL.2.2 L' hExt' hExact')⟩

/-- Dimension-maximality of exact extensions is invariant under equivalence in `L`. -/
theorem isDimensionMaximalExactExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsDimensionMaximalExactExtension K N L ↔ IsDimensionMaximalExactExtension K N L₁ := by
  rw [isDimensionMaximalExactExtension_def, isDimensionMaximalExactExtension_def]
  refine and_congr (isNilradicalExtension_congr_right e)
    (and_congr (isExactLieAlgebra_congr e) ?_)
  simp only [e.toLinearEquiv.finrank_eq]

/-- Inclusion-maximality of exact extensions is invariant under equivalence in `L`. -/
theorem isInclusionMaximalExactExtension_congr_right
    {K : Type u} {N : Type v} {L : Type w} {L₁ : Type w'}
    [Field K] [LieRing N] [LieAlgebra K N]
    [LieRing L] [LieAlgebra K L] [LieRing L₁] [LieAlgebra K L₁]
    (e : L ≃ₗ⁅K⁆ L₁) :
    IsInclusionMaximalExactExtension K N L ↔ IsInclusionMaximalExactExtension K N L₁ := by
  rw [isInclusionMaximalExactExtension_def, isInclusionMaximalExactExtension_def]
  refine and_congr (isNilradicalExtension_congr_right e)
    (and_congr (isExactLieAlgebra_congr e) ?_)
  constructor
  · intro h L' _ _ hExt' hExact' f hf
    have hsurj := h L' hExt' hExact' (f.comp e.toLieHom) (hf.comp e.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e x, hx⟩
  · intro h L' _ _ hExt' hExact' f hf
    have hsurj := h L' hExt' hExact' (f.comp e.symm.toLieHom) (hf.comp e.symm.injective)
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e.symm x, hx⟩

/-- Dimension-maximality of exact extensions is invariant under equivalence in `N`. -/
theorem isDimensionMaximalExactExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v'} {L : Type w}
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsDimensionMaximalExactExtension K N L ↔ IsDimensionMaximalExactExtension K N' L := by
  refine ⟨fun h ↦ ⟨(isNilradicalExtension_congr_left e).mp h.1, h.2.1,
    fun L' _ _ hExt' hExact' ↦ finrank_le_of_isDimensionMaximalExactExtension h
      ((isNilradicalExtension_congr_left e).mpr hExt') hExact'⟩,
    fun h ↦ ⟨(isNilradicalExtension_congr_left e).mpr h.1, h.2.1,
    fun L' _ _ hExt' hExact' ↦ finrank_le_of_isDimensionMaximalExactExtension h
      ((isNilradicalExtension_congr_left e).mp hExt') hExact'⟩⟩

/-- Inclusion-maximality of exact extensions is invariant under equivalence in `N`. -/
theorem isInclusionMaximalExactExtension_congr_left
    {K : Type u} {N : Type v} {N' : Type v'} {L : Type w}
    [Field K] [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [LieRing L] [LieAlgebra K L]
    (e : N ≃ₗ⁅K⁆ N') :
    IsInclusionMaximalExactExtension K N L ↔ IsInclusionMaximalExactExtension K N' L := by
  refine ⟨fun h ↦ ⟨(isNilradicalExtension_congr_left e).mp h.1, h.2.1,
    fun L' _ _ hExt' hExact' f hf ↦ surjective_of_isInclusionMaximalExactExtension h
      ((isNilradicalExtension_congr_left e).mpr hExt') hExact' f hf⟩,
    fun h ↦ ⟨(isNilradicalExtension_congr_left e).mpr h.1, h.2.1,
    fun L' _ _ hExt' hExact' f hf ↦ surjective_of_isInclusionMaximalExactExtension h
      ((isNilradicalExtension_congr_left e).mp hExt') hExact' f hf⟩⟩

end Papers.arxiv_2203_10271
