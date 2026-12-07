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

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Module.ULift
public import Papers.arxiv_2203_10271.Defs
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Prod

/-!
# Split Lie Algebras and Existence of Malcev Splittings

This module establishes the structural properties of split Lie algebras, the characterization of
split Lie algebras via Malcev-type splittings, and the existence of Malcev and Malcev-type
splittings over algebraically closed fields of characteristic zero, following V. V. Gorbatsevich,
*On maximal extensions of nilpotent Lie algebras* (`arXiv:2203.10271`).

## Main results

* `Papers.arxiv_2203_10271.disjoint_toric_nilradical_of_isSplit`: in a split Lie algebra
  `L = S + T + U` with nilradical `U`, `T` and `U` intersect trivially.
* `Papers.arxiv_2203_10271.ad_nilradical_injective_of_isSplit`: in a split Lie algebra
  `L = S + T + U`, the restriction `T →ₗ⁅K⁆ LieDerivation K U U` of the adjoint action to the
  nilradical is injective.
* `Papers.arxiv_2203_10271.isSplitLieAlgebra_of_isSemisimple`,
  `Papers.arxiv_2203_10271.isSplitLieAlgebra_of_isNilpotent`, and
  `Papers.arxiv_2203_10271.isSplitLieAlgebra_prod`: finite-dimensional semisimple Lie algebras,
  finite-dimensional nilpotent Lie algebras, and direct products of split Lie algebras are split.
* `Papers.arxiv_2203_10271.isMalcevSplitting_id_of_isSplit`,
  `Papers.arxiv_2203_10271.isMalcevTypeSplitting_id_of_isSplit`,
  `Papers.arxiv_2203_10271.surjective_of_isMalcevTypeSplitting_of_isSplit`,
  `Papers.arxiv_2203_10271.lt_finrank_of_isMalcevTypeSplitting_of_not_isSplit`, and
  `Papers.arxiv_2203_10271.isMalcevTypeSplitting_of_isMalcevSplitting_of_finrank_eq_succ`:
  minimal splitting properties distinguishing split and non-split Lie algebras.
* `Papers.arxiv_2203_10271.exists_isMalcevSplitting` and
  `Papers.arxiv_2203_10271.exists_isMalcevTypeSplitting`: existence of Malcev splittings and
  Malcev-type splittings for every finite-dimensional Lie algebra over an algebraically closed
  field of characteristic zero.

## Source correspondence

* Split Lie algebra properties: Gorbatsevich (`arXiv:2203.10271`), Definition 1 and following
  remarks.
* Malcev splitting and Malcev-type splitting properties and existence: Gorbatsevich
  (`arXiv:2203.10271`), Definition 2, subsequent construction, and Section 3 comparison of
  `R₁` and `R₂`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module
open scoped DirectSum

universe u v w

/-! ### Private equivalence, product, and universe-lifting helpers -/

@[instance_reducible]
private def uliftLieRing {M : Type v} [LieRing M] : LieRing (ULift.{u} M) where
  bracket x y := ⟨⁅x.down, y.down⁆⟩
  add_lie x y z := congrArg ULift.up (add_lie x.down y.down z.down)
  lie_add x y z := congrArg ULift.up (lie_add x.down y.down z.down)
  lie_self x := congrArg ULift.up (lie_self x.down)
  leibniz_lie x y z := congrArg ULift.up (leibniz_lie x.down y.down z.down)

@[instance_reducible]
private def uliftLieAlgebra {K : Type u} {M : Type v} [CommRing K] [LieRing M] [LieAlgebra K M] :
    let _ := uliftLieRing.{u} (M := M)
    LieAlgebra K (ULift.{u} M) :=
  let _ := uliftLieRing.{u} (M := M)
  { lie_smul := fun t x y ↦ congrArg ULift.up (lie_smul t x.down y.down) }

private def uliftLieEquiv {K : Type u} {M : Type v} [CommRing K] [LieRing M] [LieAlgebra K M] :
    let _ := uliftLieRing.{u} (M := M)
    let _ := uliftLieAlgebra.{u} (K := K) (M := M)
    ULift.{u} M ≃ₗ⁅K⁆ M :=
  let _ := uliftLieRing.{u} (M := M)
  let _ := uliftLieAlgebra.{u} (K := K) (M := M)
  { toFun := ULift.down, invFun := ULift.up, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, map_lie' := rfl, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl }

private noncomputable def lieSubalgebraMapEquiv {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (f : A →ₗ⁅K⁆ B) (hf : Function.Injective f) (S : LieSubalgebra K A) :
    S ≃ₗ⁅K⁆ S.map f where
  toFun s := ⟨f s.1, ⟨s.1, s.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  map_lie' {_ _} := Subtype.ext (LieHom.map_lie f _ _)
  left_inv s := Subtype.ext (hf (⟨s.1, s.2, rfl⟩ : ∃ x ∈ S, f x = f s.1).choose_spec.2)
  right_inv y := Subtype.ext y.2.choose_spec.2

private theorem isSemisimple_of_lieEquiv_aux {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (e : A ≃ₗ⁅K⁆ B) [LieAlgebra.IsSemisimple K A] :
    LieAlgebra.IsSemisimple K B := by
  let φ : LieIdeal K A ≃o LieIdeal K B :=
    { toFun := fun J ↦ J.map e.toLieHom
      invFun := fun J ↦ J.comap e.toLieHom
      left_inv := fun J ↦ LieSubmodule.ext _ _ fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
        exact e.injective hy ▸ y.2, fun hx ↦ LieIdeal.mem_map hx⟩
      right_inv := fun J ↦ LieSubmodule.ext _ _ fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
        exact hy ▸ y.2, fun hx ↦ by
        have h : e (e.symm x) ∈ J := by rwa [e.apply_symm_apply]
        exact (e.apply_symm_apply x) ▸ LieIdeal.mem_map (f := e.toLieHom) h⟩
      map_rel_iff' := fun {J₁ J₂} ↦ ⟨fun h x hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective (h (LieIdeal.mem_map hx))
        exact e.injective hy ▸ y.2, fun h ↦ LieIdeal.map_mono h⟩ }
  have hatom : {J : LieIdeal K B | IsAtom J} = φ '' {J : LieIdeal K A | IsAtom J} := by
    ext J
    exact ⟨fun hJ ↦ ⟨φ.symm J, (φ.symm.isAtom_iff J).mpr hJ, φ.apply_symm_apply J⟩,
      by rintro ⟨J₀, hJ₀, rfl⟩; exact (φ.isAtom_iff J₀).mpr hJ₀⟩
  refine ⟨le_antisymm le_top ?_, ?_, fun J hJ hAb ↦ ?_⟩
  · rw [← φ.map_top, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := A),
      ← φ.le_symm_apply]
    exact sSup_le fun J₀ hJ₀ ↦ (φ.le_symm_apply).mpr (le_sSup (hatom ▸ ⟨J₀, hJ₀, rfl⟩))
  · rw [hatom]; rintro _ ⟨J₀, hJ₀, rfl⟩
    refine disjoint_iff.mpr (le_bot_iff.mp ?_)
    rw [← φ.map_bot, ← (LieAlgebra.IsSemisimple.sSupIndep_isAtom hJ₀).eq_bot, φ.map_inf]
    refine inf_le_inf_left _ (sSup_le ?_)
    rintro _ ⟨⟨J₁, hJ₁, rfl⟩, hne⟩
    exact φ.monotone (le_sSup ⟨hJ₁, fun h ↦ hne (congrArg φ h)⟩)
  · have hJ₀ : IsAtom (φ.symm J) := (φ.symm.isAtom_iff J).mpr hJ
    refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom (φ.symm J) hJ₀ ?_
    let ψ₀ : φ.symm J ≃ₗ⁅K⁆ J :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by
          change e (e.symm y.1) ∈ J; rw [e.apply_symm_apply]; exact y.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _)
        map_lie' := fun {_ _} ↦ Subtype.ext (e.map_lie _ _)
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    exact (lie_abelian_iff_equiv_lie_abelian ψ₀).mpr hAb

private theorem lieRing_isNilpotent_of_lieEquiv {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (e : A ≃ₗ⁅K⁆ B) (hA : LieRing.IsNilpotent A) :
    LieRing.IsNilpotent B := by
  let _ := hA
  exact Function.Injective.lieAlgebra_isNilpotent (f := e.symm.toLieHom) e.symm.injective

private theorem isSemisimple_bot_subalgebra (K L : Type*) [CommRing K]
    [LieRing L] [LieAlgebra K L] :
    LieAlgebra.IsSemisimple K (⊥ : LieSubalgebra K L) := by
  let _ : Subsingleton (⊥ : LieSubalgebra K L) := LieSubalgebra.subsingleton_bot
  exact ⟨Subsingleton.elim _ _, fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥)),
    fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥))⟩

private theorem mem_ideal_map_inl_iff {K S₁ S₂ : Type*} [CommRing K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    (I₁ : LieIdeal K S₁) (p : S₁ × S₂) :
    p ∈ I₁.map (LieHom.inl K S₁ S₂) ↔ p.1 ∈ I₁ ∧ p.2 = 0 := by
  let J : LieIdeal K (S₁ × S₂) :=
    { carrier := { q : S₁ × S₂ | q.1 ∈ I₁ ∧ q.2 = 0 }
      zero_mem' := ⟨I₁.zero_mem, rfl⟩
      add_mem' := fun ha hb ↦ ⟨I₁.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
      smul_mem' := fun r {_} ha ↦ ⟨I₁.smul_mem r ha.1, by simp [ha.2]⟩
      lie_mem := fun {_ _} hb ↦ ⟨I₁.lie_mem hb.1, by simp [hb.2]⟩ }
  refine ⟨fun hp ↦ (LieIdeal.map_le_iff_le_comap (J := J).mpr fun x hx ↦
      show (LieHom.inl K S₁ S₂ x).1 ∈ I₁ ∧ (LieHom.inl K S₁ S₂ x).2 = 0 from ⟨hx, rfl⟩) hp,
    fun ⟨h1, h2⟩ ↦ (Prod.ext rfl h2 : p = (p.1, 0)) ▸ LieIdeal.mem_map h1⟩

private theorem mem_ideal_map_inr_iff {K S₁ S₂ : Type*} [CommRing K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    (I₂ : LieIdeal K S₂) (p : S₁ × S₂) :
    p ∈ I₂.map (LieHom.inr K S₁ S₂) ↔ p.1 = 0 ∧ p.2 ∈ I₂ := by
  let J : LieIdeal K (S₁ × S₂) :=
    { carrier := { q : S₁ × S₂ | q.1 = 0 ∧ q.2 ∈ I₂ }
      zero_mem' := ⟨rfl, I₂.zero_mem⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], I₂.add_mem ha.2 hb.2⟩
      smul_mem' := fun r {_} ha ↦ ⟨by simp [ha.1], I₂.smul_mem r ha.2⟩
      lie_mem := fun {_ _} hb ↦ ⟨by simp [hb.1], I₂.lie_mem hb.2⟩ }
  refine ⟨fun hp ↦ (LieIdeal.map_le_iff_le_comap (J := J).mpr fun y hy ↦
      show (LieHom.inr K S₁ S₂ y).1 = 0 ∧ (LieHom.inr K S₁ S₂ y).2 ∈ I₂ from ⟨rfl, hy⟩) hp,
    fun ⟨h1, h2⟩ ↦ (Prod.ext h1 rfl : p = (0, p.2)) ▸ LieIdeal.mem_map h2⟩

private theorem isAtom_map_inl {K S₁ S₂ : Type*} [CommRing K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    {I₁ : LieIdeal K S₁} (hI₁ : IsAtom I₁) :
    IsAtom (I₁.map (LieHom.inl K S₁ S₂)) := by
  refine ⟨fun hbot ↦ hI₁.1 (le_bot_iff.mp fun x hx ↦ (LieSubmodule.mem_bot x).mpr
    (Prod.ext_iff.mp ((LieSubmodule.mem_bot (x, (0 : S₂))).mp (hbot ▸ LieIdeal.mem_map hx))).1),
    fun J hJ ↦ le_bot_iff.mp fun p hp ↦ (LieSubmodule.mem_bot p).mpr ?_⟩
  obtain ⟨hp1, hp2⟩ := (mem_ideal_map_inl_iff I₁ p).mp (hJ.le hp)
  let J₁ : LieIdeal K S₁ := J.comap (LieHom.inl K S₁ S₂)
  have hJ₁le : J₁ ≤ I₁ := fun x hx ↦ ((mem_ideal_map_inl_iff I₁ (x, 0)).mp (hJ.le hx)).1
  have hJ₁ne : J₁ ≠ I₁ := fun heq ↦ hJ.not_ge fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := (mem_ideal_map_inl_iff I₁ z).mp hz
    exact (Prod.ext rfl hz2 : z = (z.1, 0)) ▸ (show z.1 ∈ J₁ from heq.symm ▸ hz1)
  have hpJ : p.1 ∈ J₁ :=
    show (p.1, (0 : S₂)) ∈ J from (Prod.ext rfl hp2.symm : (p.1, (0 : S₂)) = p) ▸ hp
  exact Prod.ext ((LieSubmodule.mem_bot p.1).mp ((hI₁.2 J₁ (lt_of_le_of_ne hJ₁le hJ₁ne)) ▸ hpJ)) hp2

private theorem isAtom_map_inr {K S₁ S₂ : Type*} [CommRing K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    {I₂ : LieIdeal K S₂} (hI₂ : IsAtom I₂) :
    IsAtom (I₂.map (LieHom.inr K S₁ S₂)) := by
  refine ⟨fun hbot ↦ hI₂.1 (le_bot_iff.mp fun y hy ↦ (LieSubmodule.mem_bot y).mpr
    (Prod.ext_iff.mp ((LieSubmodule.mem_bot ((0 : S₁), y)).mp (hbot ▸ LieIdeal.mem_map hy))).2),
    fun J hJ ↦ le_bot_iff.mp fun p hp ↦ (LieSubmodule.mem_bot p).mpr ?_⟩
  obtain ⟨hp1, hp2⟩ := (mem_ideal_map_inr_iff I₂ p).mp (hJ.le hp)
  let J₂ : LieIdeal K S₂ := J.comap (LieHom.inr K S₁ S₂)
  have hJ₂le : J₂ ≤ I₂ := fun y hy ↦ ((mem_ideal_map_inr_iff I₂ (0, y)).mp (hJ.le hy)).2
  have hJ₂ne : J₂ ≠ I₂ := fun heq ↦ hJ.not_ge fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := (mem_ideal_map_inr_iff I₂ z).mp hz
    exact (Prod.ext hz1 rfl : z = (0, z.2)) ▸ (show z.2 ∈ J₂ from heq.symm ▸ hz2)
  have hpJ : p.2 ∈ J₂ :=
    show ((0 : S₁), p.2) ∈ J from (Prod.ext hp1.symm rfl : ((0 : S₁), p.2) = p) ▸ hp
  exact Prod.ext hp1 ((LieSubmodule.mem_bot p.2).mp ((hI₂.2 J₂ (lt_of_le_of_ne hJ₂le hJ₂ne)) ▸ hpJ))

private theorem isSemisimple_prod {K S₁ S₂ : Type*} [CommRing K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    [LieAlgebra.IsSemisimple K S₁] [LieAlgebra.IsSemisimple K S₂] :
    LieAlgebra.IsSemisimple K (S₁ × S₂) := by
  let inlH := LieHom.inl K S₁ S₂
  let inrH := LieHom.inr K S₁ S₂
  have hatom_cases : ∀ J : LieIdeal K (S₁ × S₂), IsAtom J →
      (∃ I₁ : LieIdeal K S₁, IsAtom I₁ ∧ J = I₁.map inlH) ∨
        (∃ I₂ : LieIdeal K S₂, IsAtom I₂ ∧ J = I₂.map inrH) := by
    intro J hJ
    let J₁ := J.comap inlH
    let J₂ := J.comap inrH
    have hJ₁le : J₁.map inlH ≤ J := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := (mem_ideal_map_inl_iff J₁ p).mp hp
      exact (Prod.ext rfl h2 : p = (p.1, 0)) ▸ h1
    have hJ₂le : J₂.map inrH ≤ J := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := (mem_ideal_map_inr_iff J₂ p).mp hp
      exact (Prod.ext h1 rfl : p = (0, p.2)) ▸ h2
    by_cases h1bot : J₁ = ⊥
    · by_cases h2bot : J₂ = ⊥
      · exfalso; apply hJ.1; refine le_bot_iff.mp fun p hp ↦ ?_
        have hp1 : p.1 ∈ LieAlgebra.center K S₁ :=
          (LieModule.mem_maxTrivSubmodule K S₁ S₁ p.1).2 fun x₁ ↦ by
            have hbr1 : ⁅x₁, p.1⁆ ∈ J₁ := by
              have hmem := J.lie_mem (x := (x₁, (0 : S₂))) hp
              simpa [J₁, inlH] using hmem
            rwa [h1bot, LieSubmodule.mem_bot] at hbr1
        have hp2 : p.2 ∈ LieAlgebra.center K S₂ :=
          (LieModule.mem_maxTrivSubmodule K S₂ S₂ p.2).2 fun x₂ ↦ by
            have hbr2 : ⁅x₂, p.2⁆ ∈ J₂ := by
              have hmem := J.lie_mem (x := ((0 : S₁), x₂)) hp
              simpa [J₂, inrH] using hmem
            rwa [h2bot, LieSubmodule.mem_bot] at hbr2
        rw [LieAlgebra.center_eq_bot K S₁, LieSubmodule.mem_bot] at hp1
        rw [LieAlgebra.center_eq_bot K S₂, LieSubmodule.mem_bot] at hp2
        exact Prod.ext hp1 hp2
      · right
        have hne : J₂.map inrH ≠ ⊥ := fun hb ↦ h2bot (le_bot_iff.mp fun y hy ↦
          (LieSubmodule.mem_bot y).mpr (Prod.ext_iff.mp
            ((LieSubmodule.mem_bot ((0 : S₁), y)).mp (hb ▸ LieIdeal.mem_map hy))).2)
        have hEq : J₂.map inrH = J := by
          by_contra hneJ; exact hne (hJ.2 (J₂.map inrH) (lt_of_le_of_ne hJ₂le hneJ))
        refine ⟨J₂, ⟨h2bot, fun K₂ hK₂ ↦ le_bot_iff.mp fun y hy ↦ ?_⟩, hEq.symm⟩
        have hKmap : K₂.map inrH < J := by
          rw [← hEq]
          exact lt_of_le_of_ne (LieIdeal.map_mono hK₂.le) fun heq ↦ hK₂.not_ge fun z hz ↦ by
            have hz' : ((0 : S₁), z) ∈ K₂.map inrH := heq.symm ▸ LieIdeal.mem_map hz
            exact ((mem_ideal_map_inr_iff K₂ (0, z)).mp hz').2
        have hKbot : K₂.map inrH = ⊥ := hJ.2 (K₂.map inrH) hKmap
        have h0 : ((0 : S₁), y) = 0 := (LieSubmodule.mem_bot ((0 : S₁), y)).mp
          (hKbot ▸ LieIdeal.mem_map hy)
        exact (LieSubmodule.mem_bot y).mpr (Prod.ext_iff.mp h0).2
    · left
      have hne : J₁.map inlH ≠ ⊥ := fun hb ↦ h1bot (le_bot_iff.mp fun x hx ↦
        (LieSubmodule.mem_bot x).mpr
          (Prod.ext_iff.mp ((LieSubmodule.mem_bot (x, (0 : S₂))).mp (hb ▸ LieIdeal.mem_map hx))).1)
      have hEq : J₁.map inlH = J := by
        by_contra hneJ; exact hne (hJ.2 (J₁.map inlH) (lt_of_le_of_ne hJ₁le hneJ))
      refine ⟨J₁, ⟨h1bot, fun K₁ hK₁ ↦ le_bot_iff.mp fun x hx ↦ ?_⟩, hEq.symm⟩
      have hKmap : K₁.map inlH < J := by
        rw [← hEq]
        exact lt_of_le_of_ne (LieIdeal.map_mono hK₁.le) fun heq ↦ hK₁.not_ge fun z hz ↦ by
          have hz' : (z, (0 : S₂)) ∈ K₁.map inlH := heq.symm ▸ LieIdeal.mem_map hz
          exact ((mem_ideal_map_inl_iff K₁ (z, 0)).mp hz').1
      have hKbot : K₁.map inlH = ⊥ := hJ.2 (K₁.map inlH) hKmap
      have h0 : (x, (0 : S₂)) = 0 := (LieSubmodule.mem_bot (x, (0 : S₂))).mp
        (hKbot ▸ LieIdeal.mem_map hx)
      exact (LieSubmodule.mem_bot x).mpr (Prod.ext_iff.mp h0).1
  refine ⟨le_antisymm le_top fun p _ ↦ ?_, fun J hJ ↦ ?_, fun J hJ hAb ↦ ?_⟩
  · have hp1 : p.1 ∈ sSup {I₁ : LieIdeal K S₁ | IsAtom I₁} :=
      (LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := S₁)).symm ▸ LieSubmodule.mem_top _
    have hp2 : p.2 ∈ sSup {I₂ : LieIdeal K S₂ | IsAtom I₂} :=
      (LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := S₂)).symm ▸ LieSubmodule.mem_top _
    have hle1 : (sSup {I₁ : LieIdeal K S₁ | IsAtom I₁}).map inlH ≤
        sSup {J : LieIdeal K (S₁ × S₂) | IsAtom J} :=
      LieIdeal.map_le_iff_le_comap.mpr (sSup_le fun I₁ hI₁ ↦
        LieIdeal.map_le_iff_le_comap.mp (le_sSup (isAtom_map_inl hI₁)))
    have hle2 : (sSup {I₂ : LieIdeal K S₂ | IsAtom I₂}).map inrH ≤
        sSup {J : LieIdeal K (S₁ × S₂) | IsAtom J} :=
      LieIdeal.map_le_iff_le_comap.mpr (sSup_le fun I₂ hI₂ ↦
        LieIdeal.map_le_iff_le_comap.mp (le_sSup (isAtom_map_inr hI₂)))
    rw [← (Prod.ext (add_zero _) (zero_add _) : (p.1, (0 : S₂)) + ((0 : S₁), p.2) = p)]
    exact Submodule.add_mem _ (hle1 (LieIdeal.mem_map hp1)) (hle2 (LieIdeal.mem_map hp2))
  · rcases hatom_cases J hJ with ⟨I₁, hI₁, rfl⟩ | ⟨I₂, hI₂, rfl⟩
    · refine disjoint_iff.mpr (le_bot_iff.mp fun p ⟨hpL, hpR⟩ ↦ ?_)
      obtain ⟨hp1, hp2⟩ := (mem_ideal_map_inl_iff I₁ p).mp hpL
      have hleR : sSup ({K₀ : LieIdeal K (S₁ × S₂) | IsAtom K₀} \ {I₁.map inlH}) ≤
          (sSup ({I : LieIdeal K S₁ | IsAtom I} \ {I₁})).map inlH ⊔
            (⊤ : LieIdeal K S₂).map inrH := by
        refine sSup_le fun K₀ ⟨hK₀, hKne⟩ ↦ ?_
        rcases hatom_cases K₀ hK₀ with ⟨I₁', hI₁', rfl⟩ | ⟨I₂', _, rfl⟩
        · exact le_sup_of_le_left (LieIdeal.map_mono (le_sSup ⟨hI₁', fun h ↦
            hKne (congrArg (fun I : LieIdeal K S₁ ↦ I.map inlH) h)⟩))
        · exact le_sup_of_le_right (LieIdeal.map_mono le_top)
      have hpR' := hleR hpR
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hpR'
      obtain ⟨a, ha, b, hb, rfl⟩ := hpR'
      obtain ⟨ha1, _⟩ := (mem_ideal_map_inl_iff _ a).mp ha
      obtain ⟨hb1, _⟩ := (mem_ideal_map_inr_iff _ b).mp hb
      rw [Prod.fst_add, hb1, add_zero] at hp1
      have h0 : a.1 = 0 := (LieSubmodule.mem_bot _).mp
        ((LieAlgebra.IsSemisimple.sSupIndep_isAtom hI₁).le_bot ⟨hp1, ha1⟩)
      exact Prod.ext (by simp [h0, hb1]) hp2
    · refine disjoint_iff.mpr (le_bot_iff.mp fun p ⟨hpL, hpR⟩ ↦ ?_)
      obtain ⟨hp1, hp2⟩ := (mem_ideal_map_inr_iff I₂ p).mp hpL
      have hleR : sSup ({K₀ : LieIdeal K (S₁ × S₂) | IsAtom K₀} \ {I₂.map inrH}) ≤
          (⊤ : LieIdeal K S₁).map inlH ⊔
            (sSup ({I : LieIdeal K S₂ | IsAtom I} \ {I₂})).map inrH := by
        refine sSup_le fun K₀ ⟨hK₀, hKne⟩ ↦ ?_
        rcases hatom_cases K₀ hK₀ with ⟨I₁', _, rfl⟩ | ⟨I₂', hI₂', rfl⟩
        · exact le_sup_of_le_left (LieIdeal.map_mono le_top)
        · exact le_sup_of_le_right (LieIdeal.map_mono (le_sSup ⟨hI₂', fun h ↦
            hKne (congrArg (fun I : LieIdeal K S₂ ↦ I.map inrH) h)⟩))
      have hpR' := hleR hpR
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hpR'
      obtain ⟨a, ha, b, hb, rfl⟩ := hpR'
      obtain ⟨_, ha2⟩ := (mem_ideal_map_inl_iff _ a).mp ha
      obtain ⟨_, hb2⟩ := (mem_ideal_map_inr_iff _ b).mp hb
      rw [Prod.snd_add, ha2, zero_add] at hp2
      have h0 : b.2 = 0 := (LieSubmodule.mem_bot _).mp
        ((LieAlgebra.IsSemisimple.sSupIndep_isAtom hI₂).le_bot ⟨hp2, hb2⟩)
      exact Prod.ext hp1 (by simp [ha2, h0])
  · rcases hatom_cases J hJ with ⟨I₁, hI₁, rfl⟩ | ⟨I₂, hI₂, rfl⟩
    · refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom I₁ hI₁ ?_
      let e₁ : I₁ ≃ₗ⁅K⁆ I₁.map inlH :=
        { toFun := fun x ↦ ⟨(x.1, 0), LieIdeal.mem_map x.2⟩
          invFun := fun p ↦ ⟨p.1.1, ((mem_ideal_map_inl_iff I₁ p.1).mp p.2).1⟩
          map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
          map_lie' := fun {_ _} ↦ Subtype.ext (Prod.ext rfl (lie_zero (0 : S₂)).symm)
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext
            (Prod.ext rfl ((mem_ideal_map_inl_iff I₁ p).mp hp).2.symm) }
      exact (lie_abelian_iff_equiv_lie_abelian e₁).mpr hAb
    · refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom I₂ hI₂ ?_
      let e₂ : I₂ ≃ₗ⁅K⁆ I₂.map inrH :=
        { toFun := fun y ↦ ⟨(0, y.1), LieIdeal.mem_map y.2⟩
          invFun := fun p ↦ ⟨p.1.2, ((mem_ideal_map_inr_iff I₂ p.1).mp p.2).2⟩
          map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl)
          map_lie' := fun {_ _} ↦ Subtype.ext (Prod.ext (lie_zero (0 : S₁)).symm rfl)
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext
            (Prod.ext ((mem_ideal_map_inr_iff I₂ p).mp hp).1.symm rfl) }
      exact (lie_abelian_iff_equiv_lie_abelian e₂).mpr hAb

/-! ### 1. Split Lie algebra structural properties -/

section SplitProperties

/-- In a split Lie algebra `L = S + T + U` with nilradical `U`, the toric subalgebra `T` and
the nilradical `U` intersect trivially. -/
theorem disjoint_toric_nilradical_of_isSplit {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] {T : LieSubalgebra K L}
    (had : ∀ t ∈ T, (LieAlgebra.ad K L t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K L t ≠ 0)) :
    Disjoint T.toSubmodule (TauCeti.LieAlgebra.nilradical K L).toSubmodule := by
  classical
  refine disjoint_iff.mpr (le_bot_iff.mp fun t ⟨htT, htU⟩ ↦ ?_)
  rw [Submodule.mem_bot]
  by_contra ht0
  have hadne : LieAlgebra.ad K L t ≠ 0 := (had t htT).2 ht0
  obtain ⟨n, hn⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical htU
  let f : Module.End K L := LieAlgebra.ad K L t
  have hker_ne : LinearMap.ker f ≠ ⊤ := fun htop ↦ hadne (LinearMap.ker_eq_top.mp htop)
  obtain ⟨W', hW'_inv, hW'_compl⟩ := Module.End.isSemisimple_iff.mp (had t htT).1 (LinearMap.ker f)
    (fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      rw [LinearMap.mem_ker] at hx; rw [hx, map_zero])
  have hW'_ne : W' ≠ ⊥ := fun hbot ↦ hker_ne (by
    have h := hW'_compl.codisjoint.eq_top
    rwa [hbot, sup_bot_eq] at h)
  obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  have hpow_mem : ∀ m : ℕ, (f ^ m) w ∈ W' := by
    intro m; induction m with
    | zero => exact hwW'
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hW'_inv ih
  have hex : ∃ m : ℕ, (f ^ m) w = 0 := ⟨n, by simp [f, hn]⟩
  let m₀ := Nat.find hex
  have hm₀ : (f ^ m₀) w = 0 := Nat.find_spec hex
  cases hm₀_eq : m₀ with
  | zero => rw [hm₀_eq, pow_zero, one_apply_eq_self] at hm₀; exact hw0 hm₀
  | succ k =>
    have hk_ne : (f ^ k) w ≠ 0 := Nat.find_min hex (show k < m₀ by omega)
    have hk_ker : (f ^ k) w ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', ← hm₀_eq]
      exact hm₀
    exact hk_ne ((Submodule.mem_bot _).mp (hW'_compl.disjoint.le_bot ⟨hk_ker, hpow_mem k⟩))

/-- In a split Lie algebra `L = S + T + U` with nilradical `U`, the restriction of the adjoint
action of `T` to `U` is an injective Lie algebra homomorphism `T →ₗ⁅K⁆ LieDerivation K U U`. -/
theorem ad_nilradical_injective_of_isSplit {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] {S T : LieSubalgebra K L}
    (hT : IsLieAbelian T)
    (hsup : S.toSubmodule ⊔ T.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤)
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0)
    (had : ∀ t ∈ T, (LieAlgebra.ad K L t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K L t ≠ 0)) :
    Function.Injective
      ((LieIdeal.ad (TauCeti.LieAlgebra.nilradical K L)).comp T.incl) := by
  rw [← LieHom.ker_eq_bot, eq_bot_iff]
  rintro t ht
  rw [LieSubmodule.mem_bot]
  rw [LieHom.mem_ker, LieHom.comp_apply, LieSubalgebra.coe_incl] at ht
  have had0 : LieAlgebra.ad K L (t : L) = 0 := by
    ext x
    rw [LieAlgebra.ad_apply, LinearMap.zero_apply]
    obtain ⟨st, hst, u, hu, rfl⟩ := Submodule.mem_sup.mp
      (hsup ▸ Submodule.mem_top : x ∈ S.toSubmodule ⊔ T.toSubmodule ⊔
        (TauCeti.LieAlgebra.nilradical K L).toSubmodule)
    obtain ⟨s, hs, t', ht', rfl⟩ := Submodule.mem_sup.mp hst
    have htt' : ⁅(t : L), t'⁆ = 0 := congrArg Subtype.val (hT.trivial t ⟨t', ht'⟩)
    have htu : ⁅(t : L), u⁆ = 0 := by
      have h0 := congrArg Subtype.val (DFunLike.congr_fun ht ⟨u, hu⟩)
      rwa [LieIdeal.ad_apply_apply] at h0
    rw [lie_add, lie_add, hcomm t.1 t.2 s hs, zero_add, htt', htu, add_zero]
  by_contra ht0
  exact (had t.1 t.2).2 (fun h ↦ ht0 (Subtype.ext h)) had0

/-- Every finite-dimensional semisimple Lie algebra over a field is split. -/
theorem isSplitLieAlgebra_of_isSemisimple (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSemisimple K L] :
    IsSplitLieAlgebra K L := by
  refine ⟨inferInstance, (⊤ : LieSubalgebra K L), (⊥ : LieSubalgebra K L),
    isSemisimple_of_lieEquiv_aux LieSubalgebra.topEquiv.symm,
    (isToricSubalgebra_bot K L).1, by simp [LieSubalgebra.top_toSubmodule], ?_, ?_⟩
  · intro t ht _ _; rw [LieSubalgebra.mem_bot] at ht; subst ht; simp
  · intro t ht; rw [LieSubalgebra.mem_bot] at ht; subst ht; simp

/-- Every finite-dimensional nilpotent Lie algebra over a field is split. -/
theorem isSplitLieAlgebra_of_isNilpotent (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing.IsNilpotent L] :
    IsSplitLieAlgebra K L := by
  refine ⟨inferInstance, (⊥ : LieSubalgebra K L), (⊥ : LieSubalgebra K L),
    isSemisimple_bot_subalgebra K L, (isToricSubalgebra_bot K L).1, ?_, ?_, ?_⟩
  · rw [TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent K L, LieSubmodule.top_toSubmodule,
      sup_top_eq]
  · intro t ht _ _; rw [LieSubalgebra.mem_bot] at ht; subst ht; simp
  · intro t ht; rw [LieSubalgebra.mem_bot] at ht; subst ht; simp

/-- The direct product of two split Lie algebras over a field `K` is split. -/
theorem isSplitLieAlgebra_prod {K L₁ L₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (h₁ : IsSplitLieAlgebra K L₁) (h₂ : IsSplitLieAlgebra K L₂) :
    IsSplitLieAlgebra K (L₁ × L₂) := by
  rcases h₁ with ⟨hfin₁, S₁, T₁, hS₁, hT₁, hsup₁, hcomm₁, had₁⟩
  rcases h₂ with ⟨hfin₂, S₂, T₂, hS₂, hT₂, hsup₂, hcomm₂, had₂⟩
  let _ : FiniteDimensional K L₁ := hfin₁
  let _ : FiniteDimensional K L₂ := hfin₂
  let S : LieSubalgebra K (L₁ × L₂) :=
    { carrier := { p : L₁ × L₂ | p.1 ∈ S₁ ∧ p.2 ∈ S₂ }, zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
      add_mem' := fun ha hb ↦ ⟨S₁.add_mem ha.1 hb.1, S₂.add_mem ha.2 hb.2⟩
      smul_mem' := fun r {_} ha ↦ ⟨S₁.smul_mem r ha.1, S₂.smul_mem r ha.2⟩
      lie_mem' := fun ha hb ↦ ⟨S₁.lie_mem ha.1 hb.1, S₂.lie_mem ha.2 hb.2⟩ }
  let T : LieSubalgebra K (L₁ × L₂) :=
    { carrier := { p : L₁ × L₂ | p.1 ∈ T₁ ∧ p.2 ∈ T₂ }, zero_mem' := ⟨T₁.zero_mem, T₂.zero_mem⟩
      add_mem' := fun ha hb ↦ ⟨T₁.add_mem ha.1 hb.1, T₂.add_mem ha.2 hb.2⟩
      smul_mem' := fun r {_} ha ↦ ⟨T₁.smul_mem r ha.1, T₂.smul_mem r ha.2⟩
      lie_mem' := fun ha hb ↦ ⟨T₁.lie_mem ha.1 hb.1, T₂.lie_mem ha.2 hb.2⟩ }
  let eS : (S₁ × S₂) ≃ₗ⁅K⁆ S :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hS : LieAlgebra.IsSemisimple K S := by
    let _ := hS₁; let _ := hS₂
    let _ : LieAlgebra.IsSemisimple K (S₁ × S₂) := isSemisimple_prod
    exact isSemisimple_of_lieEquiv_aux eS
  have hT : IsLieAbelian T := ⟨fun a b ↦ Subtype.ext (Prod.ext
    (congrArg Subtype.val (hT₁.trivial ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩))
    (congrArg Subtype.val (hT₂.trivial ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩)))⟩
  have hinl_nil : ∀ u₁ ∈ TauCeti.LieAlgebra.nilradical K L₁,
      (u₁, (0 : L₂)) ∈ TauCeti.LieAlgebra.nilradical K (L₁ × L₂) := by
    let N₁ : LieIdeal K (L₁ × L₂) :=
      { toSubmodule :=
          (TauCeti.LieAlgebra.nilradical K L₁).toSubmodule.map (LieHom.inl K L₁ L₂).toLinearMap
        lie_mem := fun {z y} hy ↦ by
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
          exact Submodule.mem_map.mpr ⟨⁅z.1, u⁆,
            (TauCeti.LieAlgebra.nilradical K L₁).lie_mem hu, Prod.ext rfl (lie_zero _).symm⟩ }
    have hN₁_nil : LieRing.IsNilpotent N₁ := lieRing_isNilpotent_of_lieEquiv
      (lieSubalgebraMapEquiv (LieHom.inl K L₁ L₂) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
        (TauCeti.LieAlgebra.nilradical K L₁).toLieSubalgebra)
      (TauCeti.LieAlgebra.nilradicalIsNilpotent K L₁)
    exact fun u₁ hu₁ ↦ LieIdeal.le_nilradical K (L₁ × L₂) N₁ hN₁_nil
      (Submodule.mem_map_of_mem hu₁ : (u₁, (0 : L₂)) ∈ N₁)
  have hinr_nil : ∀ u₂ ∈ TauCeti.LieAlgebra.nilradical K L₂,
      ((0 : L₁), u₂) ∈ TauCeti.LieAlgebra.nilradical K (L₁ × L₂) := by
    let N₂ : LieIdeal K (L₁ × L₂) :=
      { toSubmodule :=
          (TauCeti.LieAlgebra.nilradical K L₂).toSubmodule.map (LieHom.inr K L₁ L₂).toLinearMap
        lie_mem := fun {z y} hy ↦ by
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
          exact Submodule.mem_map.mpr ⟨⁅z.2, u⁆,
            (TauCeti.LieAlgebra.nilradical K L₂).lie_mem hu, Prod.ext (lie_zero _).symm rfl⟩ }
    have hN₂_nil : LieRing.IsNilpotent N₂ := lieRing_isNilpotent_of_lieEquiv
      (lieSubalgebraMapEquiv (LieHom.inr K L₁ L₂) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
        (TauCeti.LieAlgebra.nilradical K L₂).toLieSubalgebra)
      (TauCeti.LieAlgebra.nilradicalIsNilpotent K L₂)
    exact fun u₂ hu₂ ↦ LieIdeal.le_nilradical K (L₁ × L₂) N₂ hN₂_nil
      (Submodule.mem_map_of_mem hu₂ : ((0 : L₁), u₂) ∈ N₂)
  refine ⟨inferInstance, S, T, hS, hT, ?_, ?_, ?_⟩
  · refine le_antisymm le_top fun ⟨x₁, x₂⟩ _ ↦ ?_
    obtain ⟨st₁, hst₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp
      (hsup₁ ▸ Submodule.mem_top : x₁ ∈ S₁.toSubmodule ⊔ T₁.toSubmodule ⊔
        (TauCeti.LieAlgebra.nilradical K L₁).toSubmodule)
    obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := Submodule.mem_sup.mp hst₁
    obtain ⟨st₂, hst₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp
      (hsup₂ ▸ Submodule.mem_top : x₂ ∈ S₂.toSubmodule ⊔ T₂.toSubmodule ⊔
        (TauCeti.LieAlgebra.nilradical K L₂).toSubmodule)
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hst₂
    have heq : (s₁ + t₁ + u₁, s₂ + t₂ + u₂) =
        (s₁, s₂) + (t₁, t₂) + ((u₁, (0 : L₂)) + ((0 : L₁), u₂)) := by
      ext <;> simp [add_assoc]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left
          (show (s₁, s₂) ∈ S.toSubmodule from ⟨hs₁, hs₂⟩)))
        (Submodule.mem_sup_left (Submodule.mem_sup_right
          (show (t₁, t₂) ∈ T.toSubmodule from ⟨ht₁, ht₂⟩))))
      (Submodule.mem_sup_right ((TauCeti.LieAlgebra.nilradical K (L₁ × L₂)).add_mem
        (hinl_nil u₁ hu₁) (hinr_nil u₂ hu₂)))
  · rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂⟩ ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩
    exact Prod.ext (hcomm₁ t₁ ht₁ s₁ hs₁) (hcomm₂ t₂ ht₂ s₂ hs₂)
  · rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂⟩
    have hprod_eq : LieAlgebra.ad K (L₁ × L₂) (t₁, t₂) =
        (LieAlgebra.ad K L₁ t₁).prodMap (LieAlgebra.ad K L₂ t₂) := by ext <;> rfl
    refine ⟨hprod_eq ▸ (had₁ t₁ ht₁).1.prodMap (had₂ t₂ ht₂).1, fun hne had0 ↦ ?_⟩
    by_cases ht1_0 : t₁ = 0
    · apply (had₂ t₂ ht₂).2 (fun h ↦ hne (Prod.ext ht1_0 h))
      ext y₂; simpa using congrArg Prod.snd (LinearMap.congr_fun had0 (0, y₂))
    · apply (had₁ t₁ ht₁).2 ht1_0
      ext y₁; simpa using congrArg Prod.fst (LinearMap.congr_fun had0 (y₁, 0))

end SplitProperties

/-! ### 2. Malcev-type splitting characterization for split vs. non-split Lie algebras -/

section MalcevTypeProperties

/-- The identity homomorphism `L →ₗ⁅K⁆ L` is a Malcev splitting (under the literal coupled
Definition 2 of `IsMalcevSplitting`) if and only if `L` is finite-dimensional and splits with
trivial torus `T = ⊥`, i.e. `S ⊔ nilradical K L = ⊤` for a semisimple subalgebra `S`. -/
theorem isMalcevSplitting_id_iff {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] :
    IsMalcevSplitting K L L (LieHom.id) ↔
      FiniteDimensional K L ∧
        ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
          S.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤ := by
  have hrange : (LieHom.id : L →ₗ⁅K⁆ L).range = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  constructor
  · rintro ⟨_, hfin, _, _, S, T, hS, _, hsup, _, _, hcompl⟩
    rw [hrange, LieSubalgebra.top_toSubmodule] at hcompl
    have hTbot : T.toSubmodule = ⊥ :=
      le_bot_iff.mp fun x hx ↦ hcompl.disjoint.le_bot ⟨Submodule.mem_top, hx⟩
    refine ⟨hfin, S, hS, ?_⟩
    rwa [hTbot, sup_bot_eq] at hsup
  · rintro ⟨hfin, S, hS, hsup⟩
    refine ⟨Function.injective_id, hfin, ⟨⊤, hrange.symm⟩, ?_, S, (⊥ : LieSubalgebra K L),
      hS, (isToricSubalgebra_bot K L).1, ?_, ?_, ?_, ?_⟩
    · rw [hrange, LieSubalgebra.top_toSubmodule, top_sup_eq]
    · rwa [LieSubalgebra.bot_toSubmodule, sup_bot_eq]
    · intro t ht _ _; rw [LieSubalgebra.mem_bot] at ht; subst ht; exact zero_lie _
    · intro t ht; rw [LieSubalgebra.mem_bot] at ht; subst ht; simp
    · rw [hrange, LieSubalgebra.top_toSubmodule, LieSubalgebra.bot_toSubmodule]
      exact isCompl_top_bot

/-- The identity homomorphism `L →ₗ⁅K⁆ L` on a split Lie algebra `L` with trivial torus
(`S ⊔ nilradical K L = ⊤`) is a Malcev splitting. -/
theorem isMalcevSplitting_id_of_isSplit {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (hL : IsSplitLieAlgebra K L)
    (hT0 : ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      S.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤) :
    IsMalcevSplitting K L L (LieHom.id) :=
  isMalcevSplitting_id_iff.mpr ⟨hL.1, hT0⟩

/-- A solvable Lie algebra with proper nilradical does not have `LieHom.id` as a literal
Definition-2 Malcev splitting (though if split it coincides with its own Malcev-type splitting
via `isMalcevTypeSplitting_id_of_isSplit`). -/
theorem not_isMalcevSplitting_id_of_isSolvable_of_nilradical_ne_top {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSolvable L]
    (hNe : TauCeti.LieAlgebra.nilradical K L ≠ ⊤) :
    ¬ IsMalcevSplitting K L L (LieHom.id) := by
  intro hM
  obtain ⟨_, S, hS, hsup⟩ := isMalcevSplitting_id_iff.mp hM
  have hSbot : S = ⊥ := by
    have hS_sol : LieAlgebra.IsSolvable S :=
      (show Function.Injective S.incl from Subtype.val_injective).lieAlgebra_isSolvable
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K S) :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := S))).mpr hS_sol
    have hrad_top : LieAlgebra.radical K S = ⊤ :=
      eq_top_iff.mpr fun s _ ↦
        (le_sSup htop_sol : (⊤ : LieIdeal K S) ≤ LieAlgebra.radical K S) (LieSubmodule.mem_top s)
    have hrad_bot : LieAlgebra.radical K S = ⊥ := by
      have _ : LieAlgebra.IsSemisimple K S := hS
      exact LieAlgebra.HasTrivialRadical.radical_eq_bot
    rw [eq_bot_iff]; intro s hs
    have hs_mem : (⟨s, hs⟩ : S) ∈ (⊥ : LieIdeal K S) := by rw [← hrad_bot, hrad_top]; trivial
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hs_mem)
  rw [hSbot, LieSubalgebra.bot_toSubmodule, bot_sup_eq] at hsup
  exact hNe (LieSubmodule.toSubmodule_injective
    (hsup.trans LieSubmodule.top_toSubmodule.symm))

/-- The identity homomorphism `L →ₗ⁅K⁆ L` on a split Lie algebra `L` is a Malcev-type
splitting. -/
theorem isMalcevTypeSplitting_id_of_isSplit {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (hL : IsSplitLieAlgebra K L) :
    IsMalcevTypeSplitting K L L (LieHom.id) := by
  have hrange : (LieHom.id : L →ₗ⁅K⁆ L).range = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  refine ⟨Function.injective_id, hL, ⟨⊤, hrange.symm⟩, ?_, fun M' hle _ ↦ ?_⟩
  · rw [hrange, LieSubalgebra.top_toSubmodule, top_sup_eq]
  · rw [hrange] at hle; exact top_le_iff.mp hle

/-- Every Malcev-type splitting `α : L →ₗ⁅K⁆ M` of a split Lie algebra `L` is surjective (hence an
isomorphism `L ≃ₗ⁅K⁆ M`). -/
theorem surjective_of_isMalcevTypeSplitting_of_isSplit {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (hL : IsSplitLieAlgebra K L) {α : L →ₗ⁅K⁆ M}
    (hα : IsMalcevTypeSplitting K L M α) :
    Function.Surjective α := by
  have htop : α.range = ⊤ := hα.2.2.2.2 α.range le_rfl
    (isSplitLieAlgebra_of_equiv (LieEquiv.ofInjective α hα.1) hL)
  exact fun y ↦ by rw [← LieHom.mem_range, htop]; exact LieSubalgebra.mem_top y

/-- Every Malcev-type splitting `α : L →ₗ⁅K⁆ M` of a non-split finite-dimensional Lie algebra `L`
has strictly larger dimension than `L`. -/
theorem lt_finrank_of_isMalcevTypeSplitting_of_not_isSplit {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing M] [LieAlgebra K M]
    (hnot : ¬ IsSplitLieAlgebra K L) {α : L →ₗ⁅K⁆ M}
    (hα : IsMalcevTypeSplitting K L M α) :
    Module.finrank K L < Module.finrank K M := by
  let _ : FiniteDimensional K M := hα.2.1.1
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hα.1) fun heq ↦ hnot ?_
  have hsurj : Function.Surjective α :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hα.1
  exact isSplitLieAlgebra_of_equiv (LieEquiv.ofBijective α ⟨hα.1, hsurj⟩).symm hα.2.1

/-- Any Malcev splitting `α : L →ₗ⁅K⁆ M` of a non-split finite-dimensional Lie algebra `L` with
`finrank K M = finrank K L + 1` is automatically a Malcev-type splitting. -/
theorem isMalcevTypeSplitting_of_isMalcevSplitting_of_finrank_eq_succ {K L M : Type*}
    [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (hnot : ¬ IsSplitLieAlgebra K L) {α : L →ₗ⁅K⁆ M}
    (hα : IsMalcevSplitting K L M α)
    (hdim : Module.finrank K M = Module.finrank K L + 1) :
    IsMalcevTypeSplitting K L M α := by
  let _ : FiniteDimensional K M := hα.2.1
  refine ⟨hα.1, isSplitLieAlgebra_of_isMalcevSplitting hα, hα.2.2.1, hα.2.2.2.1,
    fun M' hle hM' ↦ ?_⟩
  let _ : FiniteDimensional K M' := hM'.1
  have hrange_eq : Module.finrank K α.range = Module.finrank K L :=
    (LieEquiv.ofInjective α hα.1).toLinearEquiv.finrank_eq.symm
  have hle_dim : Module.finrank K L ≤ Module.finrank K M' := hrange_eq ▸ Submodule.finrank_mono hle
  have hne_dim : Module.finrank K L ≠ Module.finrank K M' := fun heq ↦ by
    have hle_sub : Module.finrank K M'.toSubmodule ≤ Module.finrank K α.range.toSubmodule := by
      change Module.finrank K M' ≤ Module.finrank K α.range; omega
    have heq_sub : α.range = M' :=
      LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle hle_sub)
    exact hnot (isSplitLieAlgebra_of_equiv (LieEquiv.ofInjective α hα.1).symm (heq_sub ▸ hM'))
  have hge_M : Module.finrank K (⊤ : Submodule K M) ≤ Module.finrank K M'.toSubmodule := by
    rw [finrank_top]; change Module.finrank K M ≤ Module.finrank K M'; omega
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le le_top hge_M)

end MalcevTypeProperties

/-! ### 3. Existence of Malcev splittings and Malcev-type splittings in characteristic zero -/

section Existence

/-- Over an algebraically closed field of characteristic zero, every finite-dimensional Lie
algebra admits a decomposition `S + H + nilradical K L` with `S` semisimple, `H` a nilpotent
subalgebra of `radical K L` centralizing `S`. -/
theorem exists_nilpotent_centralizer_compl {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ (S H : LieSubalgebra K L),
      LieAlgebra.IsSemisimple K S ∧
      LieRing.IsNilpotent H ∧
      H ≤ (LieAlgebra.radical K L).toLieSubalgebra ∧
      (∀ h ∈ H, ∀ s ∈ S, ⁅h, s⁆ = 0) ∧
      S.toSubmodule ⊔ H.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule = ⊤ := by
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement K L
  let R := LieAlgebra.radical K L
  have hSss : LieAlgebra.IsSemisimple K S :=
    isSemisimple_of_lieEquiv_aux (R.quotientEquivOfIsCompl S hS)
  have _ : LieAlgebra.IsSemisimple K S := hSss
  let M₁ : LieSubmodule K S R := ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S R)⁆
  obtain ⟨W, hW⟩ := TauCeti.exists_isCompl_of_isKilling M₁
  let RS : LieSubalgebra K L :=
    { carrier := { r : L | r ∈ R ∧ ∀ s ∈ S, ⁅s, r⁆ = 0 }
      zero_mem' := ⟨R.zero_mem, fun _ _ ↦ lie_zero _⟩
      add_mem' := fun ha hb ↦ ⟨R.add_mem ha.1 hb.1, fun s hs ↦ by
        rw [lie_add, ha.2 s hs, hb.2 s hs, add_zero]⟩
      smul_mem' := fun t {_} ha ↦ ⟨R.smul_mem t ha.1, fun s hs ↦ by
        rw [lie_smul, ha.2 s hs, smul_zero]⟩
      lie_mem' := fun {_ _} ha hb ↦ ⟨R.lie_mem hb.1, fun s hs ↦ by
        rw [leibniz_lie, ha.2 s hs, hb.2 s hs, zero_lie, lie_zero, add_zero]⟩ }
  have hR_le : R.toSubmodule ≤
      RS.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule := by
    intro r hrR
    obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp
      (hW.codisjoint.eq_top ▸ Submodule.mem_top : (⟨r, hrR⟩ : R) ∈ M₁ ⊔ W)
    have hm_nil : (m.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L := by
      have hm' : m ∈ M₁ := hm
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm'
      refine Submodule.span_induction
        (p := fun (z : R) _ ↦ (z.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L)
        (fun _ h ↦ ?_) (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun t _ _ ha ↦ Submodule.smul_mem _ t ha) hm'
      obtain ⟨s, -, u, -, rfl⟩ := h
      exact lie_radical_le_nilradical K L
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (s : L)) u.2)
    have hw_RS : (w.1 : L) ∈ RS := ⟨w.2, fun s hs ↦ congrArg Subtype.val
      ((LieSubmodule.mem_bot _).mp (hW.disjoint.le_bot ⟨LieSubmodule.lie_mem_lie
        (LieSubmodule.mem_top (⟨s, hs⟩ : S)) (LieSubmodule.mem_top w), W.lie_mem hw⟩))⟩
    rw [show r = w.1 + m.1 by rw [add_comm]; exact (congrArg Subtype.val hmw).symm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hw_RS) (Submodule.mem_sup_right hm_nil)
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K RS
  have _ : (LieSubalgebra.engel K x₀).IsCartanSubalgebra := hx₀
  let H₀ : LieSubalgebra K RS := LieSubalgebra.engel K x₀
  have hH₀_sup : H₀.toSubmodule ⊔ (derivedSeries K RS 1).toSubmodule = ⊤ := by
    refine le_antisymm le_top fun y _ ↦ ?_
    let f : Module.End K RS := LieAlgebra.ad K RS x₀
    refine Submodule.iSup_induction (motive := fun z : RS ↦
      z ∈ H₀.toSubmodule ⊔ (derivedSeries K RS 1).toSubmodule) _
      ((Module.End.iSup_maxGenEigenspace_eq_top f).symm ▸ Submodule.mem_top)
      (fun μ z hz ↦ ?_) (zero_mem _) (fun _ _ ha hb ↦ add_mem ha hb)
    rcases eq_or_ne μ 0 with rfl | hμ0
    · refine Submodule.mem_sup_left ?_
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f 0 z).mp hz
      simp only [zero_smul, sub_zero] at hk
      rw [LieSubalgebra.mem_toSubmodule]
      exact (LieSubalgebra.mem_engel_iff K x₀ z).mpr ⟨k, hk⟩
    · refine Submodule.mem_sup_right ?_
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ z).mp hz
      have hcop0 : IsCoprime (Polynomial.X - Polynomial.C μ) (Polynomial.X : Polynomial K) := by
        simpa using (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hμ0)))).symm
      obtain ⟨a, b, hab⟩ := hcop0.pow_left (m := k)
      have h1 := congrArg (fun p : Polynomial K ↦ Polynomial.aeval f p z) hab
      simp only [map_add, map_mul, Polynomial.aeval_X, map_pow, map_sub, Polynomial.aeval_C,
        map_one, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] at h1
      change (Polynomial.aeval f a) (((f - μ • 1) ^ k) z) + (Polynomial.aeval f b) (f z) = z at h1
      rw [hk, map_zero, zero_add] at h1
      have hcomm_f : Commute (Polynomial.aeval f b) f := by
        clear hab h1
        induction b using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact hp.add_left hq
        | monomial n c =>
          rw [Polynomial.aeval_monomial]
          exact (Algebra.commute_algebraMap_left c f).mul_left ((Commute.refl f).pow_left n)
      rw [← h1, ← mul_apply_eq_comp, hcomm_f.eq, mul_apply_eq_comp]
      change ⁅x₀, Polynomial.aeval f b z⁆ ∈ (derivedSeries K RS 1).toSubmodule
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) (LieSubmodule.mem_top _)
  let H : LieSubalgebra K L := H₀.map RS.incl
  have hH_nil : LieRing.IsNilpotent H :=
    (lieSubalgebraMapEquiv RS.incl Subtype.val_injective H₀).symm.injective.lieAlgebra_isNilpotent
  have hRS_le : RS.toSubmodule ≤
      H.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K L).toSubmodule := by
    intro y hy
    obtain ⟨h, hh, d, hd, hhd⟩ := Submodule.mem_sup.mp
      (hH₀_sup ▸ Submodule.mem_top : (⟨y, hy⟩ : RS) ∈
        H₀.toSubmodule ⊔ (derivedSeries K RS 1).toSubmodule)
    have hd_nil : (d.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L := by
      have hd' : d ∈ ⁅(⊤ : LieIdeal K RS), (⊤ : LieIdeal K RS)⁆ := hd
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd'
      refine Submodule.span_induction
        (p := fun (z : RS) _ ↦ (z.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L)
        (fun _ h ↦ ?_) (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun t _ _ ha ↦ Submodule.smul_mem _ t ha) hd'
      obtain ⟨u, -, v, -, rfl⟩ := h
      exact lie_radical_le_nilradical K L
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (u : L)) v.2.1)
    have hy_eq : y = h.1 + d.1 := (congrArg Subtype.val hhd).symm
    rw [hy_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨h, hh, rfl⟩) (Submodule.mem_sup_right hd_nil)
  refine ⟨S, H, hSss, hH_nil, fun _ ⟨h, _, hEq⟩ ↦ hEq ▸ h.2.1,
    fun _ ⟨h, _, hEq⟩ s hs ↦ by
      rw [← hEq]; change ⁅(h : L), s⁆ = 0; rw [← lie_skew (h : L) s, h.2.2 s hs, neg_zero],
    le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp
    (hS.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ R.toSubmodule ⊔ S.toSubmodule)
  obtain ⟨y, hy, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp (hR_le hr)
  obtain ⟨h, hh, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hRS_le hy)
  rw [show h + u₂ + u₁ + s = s + h + (u₂ + u₁) by abel]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hs))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hh)))
    (Submodule.mem_sup_right ((TauCeti.LieAlgebra.nilradical K L).add_mem hu₂ hu₁))

private theorem isSemisimple_conj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {f : Module.End K V} (hf : f.IsSemisimple) :
    (e.conj f).IsSemisimple := by
  have hpow : ∀ (n : ℕ) (w : W), ((e.conj f) ^ n) w = e ((f ^ n) (e.symm w)) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      change e (f (e.symm (e ((f ^ n) (e.symm w))))) = e (f ((f ^ n) (e.symm w)))
      rw [e.symm_apply_apply]
  have haeval : ∀ p : Polynomial K,
      Polynomial.aeval (e.conj f) p = e.conj (Polynomial.aeval f p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      ext w
      simp only [Polynomial.aeval_monomial, LinearEquiv.conj_apply]
      change ((algebraMap K (Module.End K W) c) * ((e.conj f) ^ n)) w =
        e (((algebraMap K (Module.End K V) c) * (f ^ n)) (e.symm w))
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow n w, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  rw [haeval, minpoly.aeval, map_zero]

/-- Over an algebraically closed field of characteristic zero, any nilpotent subalgebra `H` of `L`
admits a commuting family of semisimple derivations matching the semisimple parts of `ad H`. -/
theorem exists_semisimpleAdMap {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [LieRing.IsNilpotent H] :
    ∃ δ : H →ₗ⁅K⁆ LieDerivation K L L,
      (∀ h : H, (δ h : Module.End K L) ∈
        Algebra.adjoin K {(LieAlgebra.ad K L (h : L) : Module.End K L)}) ∧
      (∀ h : H, Module.End.IsSemisimple (δ h : Module.End K L)) ∧
      (∀ h : H, IsNilpotent ((LieAlgebra.ad K L (h : L) : Module.End K L) -
        (δ h : Module.End K L))) ∧
      (∀ h₁ h₂ : H, ⁅δ h₁, δ h₂⁆ = 0) := by
  classical
  let ι := LieModule.Weight K H L
  let V : ι → Submodule K L := fun χ ↦ (LieModule.genWeightSpace L χ).toSubmodule
  have hVindep : iSupIndep V := by
    have h0 := LieModule.iSupIndep_genWeightSpace' (R := K) (L := H) (M := L)
    rw [iSupIndep_def] at h0 ⊢
    intro χ
    have h1 := disjoint_iff.mp (h0 χ)
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.inf_toSubmodule,
      LieSubmodule.iSup_toSubmodule, LieSubmodule.bot_toSubmodule] at h1
    rw [disjoint_iff]; simpa [V] using h1
  have hVtop : ⨆ χ : ι, V χ = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' K H L,
      LieSubmodule.top_toSubmodule]
  have hV_ind : ∀ (P : L → Prop), (∀ χ v, v ∈ V χ → P v) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → ∀ x : L, P x := fun P hχ h0 hadd x ↦
    Submodule.iSup_induction (motive := P) _ (hVtop ▸ Submodule.mem_top) hχ h0 hadd
  let e : (⨁ χ : ι, V χ) ≃ₗ[K] L := LinearEquiv.ofBijective (DirectSum.coeLinearMap V)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hVindep hVtop)
  let diagDS : H →ₗ[K] Module.End K (⨁ χ : ι, V χ) :=
    { toFun := fun h ↦ DirectSum.lmap fun χ : ι ↦ χ h • LinearMap.id
      map_add' := fun h₁ h₂ ↦ by ext χ v; simp [map_add, add_smul]
      map_smul' := fun c h ↦ by ext χ v; simp [map_smul, smul_smul] }
  let sEnd : H →ₗ[K] Module.End K L :=
    { toFun := fun h ↦ e.conj (diagDS h)
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hsEnd_apply : ∀ (h : H) (χ : ι) (v : L) (hv : v ∈ V χ), sEnd h v = χ h • v := by
    intro h χ v hv
    have he_of : e (DirectSum.of (fun i : ι ↦ V i) χ ⟨v, hv⟩) = v :=
      DirectSum.coeLinearMap_of V χ ⟨v, hv⟩
    have hesymm : e.symm v = DirectSum.of (fun i : ι ↦ V i) χ ⟨v, hv⟩ :=
      e.injective (by simp [he_of])
    change e (diagDS h (e.symm v)) = χ h • v; rw [hesymm]
    have hdiag : diagDS h (DirectSum.of (fun i : ι ↦ V i) χ ⟨v, hv⟩) =
        DirectSum.of (fun i : ι ↦ V i) χ ⟨χ h • v, (V χ).smul_mem (χ h) hv⟩ := by
      simp [diagDS]
    rw [hdiag]
    exact DirectSum.coeLinearMap_of V χ ⟨χ h • v, (V χ).smul_mem (χ h) hv⟩
  have hsEnd_ss : ∀ h : H, Module.End.IsSemisimple (sEnd h) := fun h ↦
    TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (le_antisymm le_top (hVtop ▸
      iSup_le fun χ v hv ↦ Submodule.mem_iSup_of_mem (χ h)
        ((Module.End.mem_eigenspace_iff).mpr (hsEnd_apply h χ v hv))))
  have hsEnd_comm : ∀ h : H,
      Commute (LieAlgebra.ad K L (h : L) : Module.End K L) (sEnd h) := fun h ↦
    LinearMap.ext (hV_ind (fun z ↦
      ((LieAlgebra.ad K L (h : L) : Module.End K L) * sEnd h) z =
        (sEnd h * (LieAlgebra.ad K L (h : L) : Module.End K L)) z)
      (fun χ v hv ↦ by
        have hhv : ⁅(h : L), v⁆ ∈ V χ := (LieModule.genWeightSpace L χ).lie_mem hv
        simp only [mul_apply_eq_comp, hsEnd_apply h χ v hv,
          hsEnd_apply h χ ⁅(h : L), v⁆ hhv, LieAlgebra.ad_apply, lie_smul])
      (by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]))
  have hsEnd_nil : ∀ h : H,
      IsNilpotent ((LieAlgebra.ad K L (h : L) : Module.End K L) - sEnd h) := by
    intro h
    choose k hk using fun χ : ι ↦
      LieModule.exists_genWeightSpace_le_ker_of_isNoetherian (R := K) (L := H) (M := L) χ h
    refine ⟨Finset.univ.sup k, LinearMap.ext (hV_ind
      (fun z ↦ (((LieAlgebra.ad K L (h : L) : Module.End K L) - sEnd h) ^ Finset.univ.sup k) z = 0)
      (fun χ v hv ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]))⟩
    have hiter : ∀ (m : ℕ) (w : L) (hw : w ∈ V χ),
        (((LieAlgebra.ad K L (h : L) : Module.End K L) - sEnd h) ^ m) w =
          (((LieModule.toEnd K H L h - algebraMap K (Module.End K L) (χ h)) ^ m) w) := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro w hw
        have hstep : ((LieAlgebra.ad K L (h : L) : Module.End K L) - sEnd h) w ∈ V χ := by
          rw [LinearMap.sub_apply, LieAlgebra.ad_apply, hsEnd_apply h χ w hw]
          exact (V χ).sub_mem ((LieModule.genWeightSpace L χ).lie_mem hw) ((V χ).smul_mem _ hw)
        rw [pow_succ, mul_apply_eq_comp, ih _ hstep, pow_succ, mul_apply_eq_comp]
        congr 1; rw [LinearMap.sub_apply, LinearMap.sub_apply, hsEnd_apply h χ w hw]; rfl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ χ))
    rw [hd, add_comm, pow_add, mul_apply_eq_comp, hiter (k χ) v hv, hk χ hv, map_zero]
  have hsEnd_eq_jc : ∀ h : H, ∃ S_h : LieDerivation K L L,
      (S_h : Module.End K L) ∈ Algebra.adjoin K {(LieAlgebra.ad K L (h : L) : Module.End K L)} ∧
      (S_h : Module.End K L) = sEnd h := by
    intro h
    let adD : LieDerivation K L L :=
      ⟨LieAlgebra.ad K L (h : L), fun x y ↦ by
        rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
          leibniz_lie, add_comm, sub_eq_add_neg]
        congr 1; exact (lie_skew ⁅(h : L), x⁆ y).symm⟩
    obtain ⟨N_h, S_h, hN_mem, _, hN_nil, hS_ss, hNS_eq⟩ :=
      LieDerivation.exists_isNilpotent_isSemisimple adD
    have hN_eq : (N_h : Module.End K L) =
        (LieAlgebra.ad K L (h : L) : Module.End K L) - (S_h : Module.End K L) := by
      have h := congrArg (fun D : LieDerivation K L L ↦ (D : Module.End K L)) hNS_eq
      rw [LieDerivation.coe_add_linearMap] at h; exact eq_sub_of_add_eq h.symm
    have hS_eq : (S_h : Module.End K L) =
        (LieAlgebra.ad K L (h : L) : Module.End K L) - (N_h : Module.End K L) := by
      rw [hN_eq, sub_sub_cancel]
    have hS_mem' : (S_h : Module.End K L) ∈
        Algebra.adjoin K {(LieAlgebra.ad K L (h : L) : Module.End K L)} := by
      rw [hS_eq]
      exact sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) hN_mem
    have hcomm_NS : Commute (N_h : Module.End K L) (S_h : Module.End K L) := by
      rw [hS_eq]; exact (Algebra.commute_of_mem_adjoin_self hN_mem).symm.sub_right (Commute.refl _)
    have hsum_eq : (N_h : Module.End K L) + (S_h : Module.End K L) =
        ((LieAlgebra.ad K L (h : L) : Module.End K L) - sEnd h) + sEnd h := by
      rw [hN_eq, sub_add_cancel, sub_add_cancel]
    exact ⟨S_h, hS_mem', (Module.End.isNilpotent_isSemisimple_unique hN_nil hS_ss (hsEnd_nil h)
      (hsEnd_ss h) hcomm_NS ((hsEnd_comm h).sub_left (Commute.refl _)) hsum_eq).2⟩
  have hcomm_sEnd : ∀ (h₁ h₂ : H) (x : L),
      sEnd h₁ (sEnd h₂ x) - sEnd h₂ (sEnd h₁ x) = 0 := fun h₁ h₂ ↦
    hV_ind (fun z ↦ sEnd h₁ (sEnd h₂ z) - sEnd h₂ (sEnd h₁ z) = 0) (fun χ v hv ↦ by
      have h2v : sEnd h₂ v ∈ V χ := by rw [hsEnd_apply h₂ χ v hv]; exact (V χ).smul_mem _ hv
      have h1v : sEnd h₁ v ∈ V χ := by rw [hsEnd_apply h₁ χ v hv]; exact (V χ).smul_mem _ hv
      rw [hsEnd_apply h₁ χ (sEnd h₂ v) h2v, hsEnd_apply h₂ χ v hv,
        hsEnd_apply h₂ χ (sEnd h₁ v) h1v, hsEnd_apply h₁ χ v hv,
        smul_smul, smul_smul, mul_comm, sub_self])
      (by simp) (fun a b ha hb ↦ by
        simp only [map_add]
        calc sEnd h₁ (sEnd h₂ a) + sEnd h₁ (sEnd h₂ b) -
              (sEnd h₂ (sEnd h₁ a) + sEnd h₂ (sEnd h₁ b))
            = (sEnd h₁ (sEnd h₂ a) - sEnd h₂ (sEnd h₁ a)) +
              (sEnd h₁ (sEnd h₂ b) - sEnd h₂ (sEnd h₁ b)) := by abel
          _ = 0 := by rw [ha, hb, add_zero])
  let δ : H →ₗ⁅K⁆ LieDerivation K L L :=
    { toFun := fun h ↦ (hsEnd_eq_jc h).choose
      map_add' := fun h₁ h₂ ↦ LieDerivation.ext fun x ↦ by
        change ((hsEnd_eq_jc (h₁ + h₂)).choose : Module.End K L) x =
          ((hsEnd_eq_jc h₁).choose : Module.End K L) x +
            ((hsEnd_eq_jc h₂).choose : Module.End K L) x
        rw [(hsEnd_eq_jc (h₁ + h₂)).choose_spec.2, (hsEnd_eq_jc h₁).choose_spec.2,
          (hsEnd_eq_jc h₂).choose_spec.2, map_add, LinearMap.add_apply]
      map_smul' := fun c h ↦ LieDerivation.ext fun x ↦ by
        change ((hsEnd_eq_jc (c • h)).choose : Module.End K L) x =
          c • ((hsEnd_eq_jc h).choose : Module.End K L) x
        rw [(hsEnd_eq_jc (c • h)).choose_spec.2, (hsEnd_eq_jc h).choose_spec.2,
          map_smul, LinearMap.smul_apply]
      map_lie' := fun {h₁ h₂} ↦ LieDerivation.ext fun x ↦ by
        rw [LieDerivation.commutator_apply]
        change ((hsEnd_eq_jc ⁅h₁, h₂⁆).choose : Module.End K L) x =
          ((hsEnd_eq_jc h₁).choose : Module.End K L)
            (((hsEnd_eq_jc h₂).choose : Module.End K L) x) -
          ((hsEnd_eq_jc h₂).choose : Module.End K L)
            (((hsEnd_eq_jc h₁).choose : Module.End K L) x)
        rw [(hsEnd_eq_jc ⁅h₁, h₂⁆).choose_spec.2, (hsEnd_eq_jc h₁).choose_spec.2,
          (hsEnd_eq_jc h₂).choose_spec.2]
        have hzero : sEnd ⁅h₁, h₂⁆ x = 0 :=
          hV_ind (fun z ↦ sEnd ⁅h₁, h₂⁆ z = 0) (fun χ v hv ↦ by
            rw [hsEnd_apply ⁅h₁, h₂⁆ χ v hv, LieModule.Weight.apply_lie, zero_smul])
            (by simp) (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) x
        rw [hzero, (hcomm_sEnd h₁ h₂ x).symm] }
  refine ⟨δ, fun h ↦ (hsEnd_eq_jc h).choose_spec.1,
    fun h ↦ (hsEnd_eq_jc h).choose_spec.2 ▸ hsEnd_ss h,
    fun h ↦ (hsEnd_eq_jc h).choose_spec.2 ▸ hsEnd_nil h, fun h₁ h₂ ↦ LieDerivation.ext fun x ↦ ?_⟩
  rw [LieDerivation.commutator_apply, LieDerivation.coe_zero, Pi.zero_apply]
  change ((hsEnd_eq_jc h₁).choose : Module.End K L) (((hsEnd_eq_jc h₂).choose : Module.End K L) x) -
    ((hsEnd_eq_jc h₂).choose : Module.End K L) (((hsEnd_eq_jc h₁).choose : Module.End K L) x) = 0
  rw [(hsEnd_eq_jc h₁).choose_spec.2, (hsEnd_eq_jc h₂).choose_spec.2]
  exact hcomm_sEnd h₁ h₂ x

/-- Over an algebraically closed field of characteristic zero, every finite-dimensional Lie
algebra admits a Malcev splitting. -/
theorem exists_isMalcevSplitting (K : Type u) (L : Type v)
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ (M : Type max u v) (_ : LieRing M) (_ : LieAlgebra K M)
      (α : L →ₗ⁅K⁆ M), IsMalcevSplitting K L M α := by
  obtain ⟨S, H, hSss, hHnil, hHrad, hcommSH, hsupL⟩ :=
    exists_nilpotent_centralizer_compl (K := K) (L := L)
  have _ : LieAlgebra.IsSemisimple K S := hSss
  have _ : LieRing.IsNilpotent H := hHnil
  obtain ⟨δ, hδ_adj, hδ_ss, hδ_nil, hδ_comm⟩ := exists_semisimpleAdMap H
  have hδ_vanish_S : ∀ (h : H) (s : L), s ∈ S → δ h s = 0 := by
    intro h s hs
    have hcomm_s : ∀ s₁ ∈ S,
        Commute (LieAlgebra.ad K L s₁ : Module.End K L) (δ h : Module.End K L) := fun s₁ hs₁ ↦
      Algebra.commute_of_mem_adjoin_singleton_of_commute (hδ_adj h) (LinearMap.ext fun y ↦ by
        simp only [mul_apply_eq_comp, LieAlgebra.ad_apply]
        rw [leibniz_lie, ← lie_skew s₁ (h : L), hcommSH h.1 h.2 s₁ hs₁,
          neg_zero, zero_lie, zero_add])
    have hbr_zero : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ⁅δ h s₁, s₂⁆ = 0 := fun s₁ hs₁ s₂ hs₂ ↦ by
      have h1 : (δ h) ⁅s₁, s₂⁆ = ⁅s₁, δ h s₂⁆ := by
        have hc := LinearMap.congr_fun (hcomm_s s₁ hs₁) s₂
        simp only [mul_apply_eq_comp, LieAlgebra.ad_apply] at hc
        exact hc.symm
      have h2 := (δ h).apply_lie_eq_add s₁ s₂
      rw [h1] at h2
      calc ⁅δ h s₁, s₂⁆ = (⁅s₁, δ h s₂⁆ + ⁅δ h s₁, s₂⁆) - ⁅s₁, δ h s₂⁆ :=
            (add_sub_cancel_left _ _).symm
        _ = ⁅s₁, δ h s₂⁆ - ⁅s₁, δ h s₂⁆ := by rw [← h2]
        _ = 0 := sub_self _
    have htopS : (⊤ : LieIdeal K S) ≤ ⁅(⊤ : LieIdeal K S), (⊤ : LieIdeal K S)⁆ := by
      calc (⊤ : LieIdeal K S) = sSup {J : LieIdeal K S | IsAtom J} :=
            (LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := S)).symm
        _ ≤ ⁅(⊤ : LieIdeal K S), (⊤ : LieIdeal K S)⁆ := by
            refine sSup_le fun J hJ ↦ ?_
            have hnonab : ¬ IsLieAbelian J := LieAlgebra.IsSemisimple.non_abelian_of_isAtom J hJ
            have hJJ : ⁅J, J⁆ = J := of_not_not fun hne ↦ hnonab ⟨fun x y ↦ Subtype.ext
              ((LieSubmodule.mem_bot _).mp ((hJ.2 ⁅J, J⁆ (lt_of_le_of_ne
                (LieSubmodule.lie_le_right J J) hne)) ▸ LieSubmodule.lie_mem_lie x.2 y.2))⟩
            exact hJJ ▸ (LieSubmodule.mono_lie_left J (le_top : J ≤ ⊤)).trans
              (LieSubmodule.mono_lie_right ⊤ (le_top : J ≤ ⊤))
    have hd' : (⟨s, hs⟩ : S) ∈ ⁅(⊤ : LieIdeal K S), (⊤ : LieIdeal K S)⁆ :=
      htopS (LieSubmodule.mem_top _)
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd'
    change (δ h) ((⟨s, hs⟩ : S) : L) = 0
    refine Submodule.span_induction (p := fun (z : S) _ ↦ (δ h) (z : L) = 0)
      (fun _ hmem ↦ ?_) (map_zero _) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun t _ _ ha ↦ by simp [ha]) hd'
    obtain ⟨u, -, v, -, rfl⟩ := hmem
    have h1 : (δ h) ⁅(u : L), (v : L)⁆ = ⁅(u : L), δ h (v : L)⁆ := by
      have hc := LinearMap.congr_fun (hcomm_s u.1 u.2) v.1
      simp only [mul_apply_eq_comp, LieAlgebra.ad_apply] at hc
      exact hc.symm
    change (δ h) ⁅(u : L), (v : L)⁆ = 0
    rw [h1, ← lie_skew (u : L) (δ h (v : L)), hbr_zero v.1 v.2 u.1 u.2, neg_zero]
  have hδ_pres_rad : ∀ (h : H) (r : L), r ∈ LieAlgebra.radical K L →
      δ h r ∈ LieAlgebra.radical K L := fun h r hr ↦
    Algebra.adjoin_induction
      (p := fun g _ ↦ ∀ u ∈ (LieAlgebra.radical K L).toSubmodule,
        g u ∈ (LieAlgebra.radical K L).toSubmodule)
      (fun g hg u hu ↦ by
        rw [Set.mem_singleton_iff] at hg; subst hg; exact (LieAlgebra.radical K L).lie_mem hu)
      (fun t u hu ↦ (LieAlgebra.radical K L).toSubmodule.smul_mem _ hu)
      (fun _ _ _ _ ha hb u hu ↦ (LieAlgebra.radical K L).toSubmodule.add_mem (ha u hu) (hb u hu))
      (fun _ _ _ _ ha hb u hu ↦ ha _ (hb u hu)) (hδ_adj h) r hr
  have hδ_maps_rad : ∀ (h : H) (x : L), δ h x ∈ LieAlgebra.radical K L := by
    intro h x
    obtain ⟨sh, hsh, u, hu, rfl⟩ := Submodule.mem_sup.mp
      (hsupL ▸ Submodule.mem_top : x ∈ S.toSubmodule ⊔ H.toSubmodule ⊔
        (TauCeti.LieAlgebra.nilradical K L).toSubmodule)
    obtain ⟨s, hs, h', hh', rfl⟩ := Submodule.mem_sup.mp hsh
    rw [map_add, map_add, hδ_vanish_S h s hs, zero_add]
    exact (LieAlgebra.radical K L).add_mem (hδ_pres_rad h h' (hHrad hh'))
      (hδ_pres_rad h u (TauCeti.LieAlgebra.nilradical_le_radical K L hu))
  let T₀ : LieSubalgebra K (LieDerivation K L L) := δ.range
  have hT₀_ab : IsLieAbelian T₀ := ⟨fun D₁ D₂ ↦ Subtype.ext (by
    obtain ⟨h₁, hh₁⟩ := D₁.2; obtain ⟨h₂, hh₂⟩ := D₂.2
    change ⁅D₁.1, D₂.1⁆ = 0; rw [← hh₁, ← hh₂]; exact hδ_comm h₁ h₂)⟩
  have hT₀_fin : FiniteDimensional K T₀ := FiniteDimensional.of_injective
    { toFun := fun D : T₀ ↦ (D.1 : L →ₗ[K] L)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun D₁ D₂ h ↦ Subtype.ext (LieDerivation.ext fun x ↦ LinearMap.congr_fun h x))
  let ψ : T₀ →ₗ⁅K⁆ LieDerivation K L L := T₀.incl
  let M₀ := L ⋊⁅ψ⁆ T₀
  let α₀ : L →ₗ⁅K⁆ M₀ := LieAlgebra.SemiDirectSum.inl ψ
  have hα₀_inj : Function.Injective α₀ := fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.left h
  let I₀ : LieIdeal K M₀ := (LieAlgebra.SemiDirectSum.projr ψ).ker
  have hI₀_range : I₀.toLieSubalgebra = α₀.range := by
    ext ⟨l, r⟩
    exact ⟨fun hz ↦ by
      have hzr : r = 0 := hz; subst hzr; exact ⟨l, rfl⟩,
      by rintro ⟨x, hx⟩
         have hzr : r = 0 := (congrArg LieAlgebra.SemiDirectSum.right hx).symm
         subst hzr; rfl⟩
  let TM₀ : LieSubalgebra K M₀ := (LieAlgebra.SemiDirectSum.inr ψ).range
  have hTM₀_ab : IsLieAbelian TM₀ := ⟨fun a b ↦ by
    obtain ⟨D₁, hD₁⟩ := a.2; obtain ⟨D₂, hD₂⟩ := b.2
    have ha : (a : M₀) = LieAlgebra.SemiDirectSum.inr ψ D₁ := hD₁.symm
    have hb : (b : M₀) = LieAlgebra.SemiDirectSum.inr ψ D₂ := hD₂.symm
    exact Subtype.ext (show (⁅a, b⁆ : M₀) = 0 by
      change ⁅(a : M₀), (b : M₀)⁆ = 0
      rw [ha, hb, ← LieHom.map_lie, hT₀_ab.trivial D₁ D₂, map_zero])⟩
  have hTM₀_ad : ∀ t ∈ TM₀,
      Module.End.IsSemisimple (LieAlgebra.ad K M₀ t) ∧ (t ≠ 0 → LieAlgebra.ad K M₀ t ≠ 0) := by
    rintro _ ⟨D, rfl⟩
    obtain ⟨h, hh⟩ := D.2
    have hD_ss : Module.End.IsSemisimple (D.1 : Module.End K L) := by
      rw [← hh]; exact hδ_ss h
    have h0_ss : Module.End.IsSemisimple (0 : Module.End K T₀) :=
      TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
        (eq_top_iff.mpr fun x _ ↦ Submodule.mem_iSup_of_mem 0 (by simp))
    let eProd := LieAlgebra.SemiDirectSum.toProdl ψ
    have had_conj : LieAlgebra.ad K M₀ (LieAlgebra.SemiDirectSum.inr ψ D) =
        eProd.symm.conj ((D.1 : Module.End K L).prodMap (0 : Module.End K T₀)) := by
      ext ⟨l, r⟩ : 2
      · change ⁅(0 : L), l⁆ + ψ D l - ψ r 0 = D.1 l; simp [ψ]
      · change ⁅D, r⁆ = 0; exact hT₀_ab.trivial D r
    refine ⟨had_conj ▸ isSemisimple_conj eProd.symm (hD_ss.prodMap h0_ss),
      fun hne had0 ↦ hne ?_⟩
    have hD0 : D = 0 := Subtype.ext (LieDerivation.ext fun x ↦ by
      have h0 := congrArg LieAlgebra.SemiDirectSum.left
        (LinearMap.congr_fun had0 (LieAlgebra.SemiDirectSum.inl ψ x))
      change ⁅(0 : L), x⁆ + ψ D x - ψ 0 0 = 0 at h0
      simpa [ψ] using h0)
    rw [hD0, map_zero]
  have hw_nilrad : ∀ h : H,
      (⟨-(h : L), ⟨δ h, ⟨h, rfl⟩⟩⟩ : M₀) ∈ TauCeti.LieAlgebra.nilradical K M₀ := by
    intro h
    let D : T₀ := ⟨δ h, ⟨h, rfl⟩⟩
    let w : M₀ := ⟨-(h : L), D⟩
    rw [mem_nilradical_iff_mem_radical_and_isNilpotent_ad]
    refine ⟨?_, ?_⟩
    · let J : LieIdeal K M₀ :=
        { carrier := { z : M₀ | z.left ∈ LieAlgebra.radical K L }
          zero_mem' := (LieAlgebra.radical K L).zero_mem
          add_mem' := fun ha hb ↦ (LieAlgebra.radical K L).add_mem ha hb
          smul_mem' := fun t {_} ha ↦ (LieAlgebra.radical K L).smul_mem t ha
          lie_mem := fun {z₁ z₂} hz₂ ↦ by
            change ⁅z₁.left, z₂.left⁆ + ψ z₁.right z₂.left - ψ z₂.right z₁.left ∈
              LieAlgebra.radical K L
            obtain ⟨h₁, hh₁⟩ := z₁.right.2; obtain ⟨h₂, hh₂⟩ := z₂.right.2
            have h2 : ψ z₁.right z₂.left ∈ LieAlgebra.radical K L := by
              change z₁.right.1 z₂.left ∈ LieAlgebra.radical K L
              rw [← hh₁]; exact hδ_pres_rad h₁ z₂.left hz₂
            have h3 : ψ z₂.right z₁.left ∈ LieAlgebra.radical K L := by
              change z₂.right.1 z₁.left ∈ LieAlgebra.radical K L
              rw [← hh₂]; exact hδ_maps_rad h₂ z₁.left
            exact (LieAlgebra.radical K L).sub_mem ((LieAlgebra.radical K L).add_mem
              ((LieAlgebra.radical K L).lie_mem hz₂) h2) h3 }
      let pJ : J →ₗ⁅K⁆ T₀ := (LieAlgebra.SemiDirectSum.projr ψ).comp J.incl
      have hker_sol : LieAlgebra.IsSolvable pJ.ker := by
        let eKer : pJ.ker ≃ₗ⁅K⁆ LieAlgebra.radical K L :=
          { toFun := fun z ↦ ⟨z.1.1.left, z.1.2⟩
            invFun := fun r ↦ ⟨⟨LieAlgebra.SemiDirectSum.inl ψ r.1, r.2⟩, rfl⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            map_lie' := fun {z₁ z₂} ↦ Subtype.ext (by
              have hr₁ : z₁.1.1.right = 0 := z₁.2; have hr₂ : z₂.1.1.right = 0 := z₂.2
              change ⁅z₁.1.1.left, z₂.1.1.left⁆ + ψ z₁.1.1.right z₂.1.1.left -
                ψ z₂.1.1.right z₁.1.1.left = ⁅z₁.1.1.left, z₂.1.1.left⁆
              simp [hr₁, hr₂])
            left_inv := fun ⟨⟨⟨l, r⟩, hJ⟩, hr⟩ ↦ by
              have hr0 : r = 0 := hr; subst hr0; rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        have _ : LieAlgebra.IsSolvable (LieAlgebra.radical K L) := LieAlgebra.radicalIsSolvable K L
        exact (LieAlgebra.solvable_iff_equiv_solvable eKer).mpr inferInstance
      have _ : LieAlgebra.IsSolvable T₀ := LieAlgebra.ofAbelianIsSolvable T₀
      have hJ_sol : LieAlgebra.IsSolvable J :=
        LieAlgebra.isSolvable_of_isSolvable_ker hker_sol inferInstance
      exact (le_sSup hJ_sol : J ≤ LieAlgebra.radical K M₀)
        ((LieAlgebra.radical K L).neg_mem (hHrad h.2))
    · obtain ⟨k, hk⟩ := hδ_nil h
      let Nop : Module.End K L :=
        -((LieAlgebra.ad K L (h : L) : Module.End K L) - (δ h : Module.End K L))
      have hNop_apply : ∀ x : L, Nop x = -⁅(h : L), x⁆ + δ h x := fun x ↦ by
        simp [Nop, sub_eq_add_neg, add_comm]
      have hNop_pow : Nop ^ k = 0 := by rw [neg_pow, hk, mul_zero]
      refine ⟨k + 1, LinearMap.ext fun z ↦ ?_⟩
      have hstep0 : (LieAlgebra.ad K M₀ w) z =
          LieAlgebra.SemiDirectSum.inl ψ (Nop z.left + ψ z.right (h : L)) := by
        rcases z with ⟨l, r⟩
        ext : 1
        · change ⁅-(h : L), l⁆ + ψ D l - ψ r (-(h : L)) = Nop l + ψ r (h : L)
          rw [hNop_apply]
          simp [D, ψ, neg_lie, map_neg, sub_neg_eq_add]
        · change ⁅D, r⁆ = 0; exact hT₀_ab.trivial D r
      have hiter : ∀ (m : ℕ) (u : L),
          (((LieAlgebra.ad K M₀ w : Module.End K M₀) ^ m) (LieAlgebra.SemiDirectSum.inl ψ u)) =
            LieAlgebra.SemiDirectSum.inl ψ ((Nop ^ m) u) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro u
          rw [pow_succ', mul_apply_eq_comp, ih u, LieAlgebra.ad_apply]
          ext : 1
          · change ⁅-(h : L), (Nop ^ m) u⁆ + ψ D ((Nop ^ m) u) - ψ 0 (-(h : L)) =
              (Nop ^ (m + 1)) u
            rw [pow_succ', mul_apply_eq_comp, hNop_apply]
            simp [D, ψ, neg_lie]
          · change ⁅D, (0 : T₀)⁆ = 0; rw [lie_zero]
      change ((LieAlgebra.ad K M₀ w : Module.End K M₀) ^ (k + 1)) z = 0
      rw [pow_succ, mul_apply_eq_comp, hstep0, hiter k, hNop_pow, LinearMap.zero_apply, map_zero]
  have hsup_M₀ : α₀.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M₀).toSubmodule = ⊤ := by
    refine le_antisymm le_top fun z _ ↦ ?_
    obtain ⟨h, hh⟩ := z.right.2
    have hsplit_z : z = α₀ (z.left + (h : L)) + (⟨-(h : L), ⟨δ h, ⟨h, rfl⟩⟩⟩ : M₀) := by
      rcases z with ⟨l, r⟩
      ext : 1
      · change l = l + (h : L) + -(h : L); abel
      · change r = 0 + ⟨δ h, ⟨h, rfl⟩⟩; rw [zero_add]; exact Subtype.ext hh.symm
    rw [hsplit_z]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨z.left + (h : L), rfl⟩)
      (Submodule.mem_sup_right (hw_nilrad h))
  have hinl_nil_M₀ : ∀ u ∈ TauCeti.LieAlgebra.nilradical K L,
      α₀ u ∈ TauCeti.LieAlgebra.nilradical K M₀ := by
    let eI : L ≃ₗ⁅K⁆ I₀ :=
      { toFun := fun x ↦ ⟨α₀ x, rfl⟩, invFun := fun z ↦ z.1.left
        map_add' := fun _ _ ↦ Subtype.ext (map_add α₀ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul α₀ _ _)
        map_lie' := fun {_ _} ↦ Subtype.ext (LieHom.map_lie α₀ _ _), left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨l, r⟩, hz⟩ ↦ by
          have hr : r = 0 := hz; subst hr; rfl }
    let N_I : Submodule K M₀ :=
      (TauCeti.LieAlgebra.nilradical K I₀).toSubmodule.map I₀.incl.toLinearMap
    let J_N : LieIdeal K M₀ :=
      { toSubmodule := N_I
        lie_mem := fun {z y} (hy : y ∈ N_I) ↦ by
          obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.mp hy
          let adZ : LieDerivation K I₀ I₀ :=
            { toFun := fun w ↦ ⟨⁅z, (w : M₀)⁆, I₀.lie_mem w.2⟩
              map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _)
              leibniz' := fun a b ↦ Subtype.ext (by
                change ⁅z, ⁅(a : M₀), (b : M₀)⁆⁆ =
                  ⁅(a : M₀), ⁅z, (b : M₀)⁆⁆ - ⁅(b : M₀), ⁅z, (a : M₀)⁆⁆
                rw [leibniz_lie, add_comm, sub_eq_add_neg]; congr 1
                exact (lie_skew ⁅z, (a : M₀)⁆ (b : M₀)).symm) }
          exact Submodule.mem_map_of_mem (derivation_mem_nilradical_of_mem adZ hn) }
    let _ : FiniteDimensional K M₀ := inferInstance
    let _ : FiniteDimensional K I₀ :=
      FiniteDimensional.of_injective I₀.incl.toLinearMap Subtype.val_injective
    have hJ_N_nil : LieRing.IsNilpotent J_N :=
      lieRing_isNilpotent_of_lieEquiv
        (lieSubalgebraMapEquiv I₀.incl Subtype.val_injective
          (TauCeti.LieAlgebra.nilradical K I₀).toLieSubalgebra)
        (TauCeti.LieAlgebra.nilradicalIsNilpotent K ↥I₀)
    intro u hu
    have huI : eI u ∈ TauCeti.LieAlgebra.nilradical K I₀ := by
      rw [← TauCeti.LieAlgebra.nilradical_map_equiv K L eI]; exact LieIdeal.mem_map hu
    exact LieIdeal.le_nilradical K M₀ J_N hJ_N_nil
      (Submodule.mem_map_of_mem huI : (eI u : M₀) ∈ J_N)
  let SM₀ : LieSubalgebra K M₀ := S.map α₀
  have hSM₀_ss : LieAlgebra.IsSemisimple K SM₀ :=
    isSemisimple_of_lieEquiv_aux (lieSubalgebraMapEquiv α₀ hα₀_inj S)
  have hsup_SM₀_TM₀ : SM₀.toSubmodule ⊔ TM₀.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K M₀).toSubmodule = ⊤ := by
    refine le_antisymm le_top fun z _ ↦ ?_
    obtain ⟨y, hy, uM, huM, rfl⟩ := Submodule.mem_sup.mp
      (hsup_M₀ ▸ Submodule.mem_top : z ∈
        α₀.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M₀).toSubmodule)
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨sh, hsh, uL, huL, rfl⟩ := Submodule.mem_sup.mp
      (hsupL ▸ Submodule.mem_top : x ∈ S.toSubmodule ⊔ H.toSubmodule ⊔
        (TauCeti.LieAlgebra.nilradical K L).toSubmodule)
    obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.mp hsh
    let hH : H := ⟨h, hh⟩
    have hh_decomp : α₀ h =
        LieAlgebra.SemiDirectSum.inr ψ ⟨δ hH, ⟨hH, rfl⟩⟩ -
          (⟨-(h : L), ⟨δ hH, ⟨hH, rfl⟩⟩⟩ : M₀) := by
      ext : 1
      · change h = 0 - -(h : L); simp
      · change (0 : T₀) = ⟨δ hH, ⟨hH, rfl⟩⟩ - ⟨δ hH, ⟨hH, rfl⟩⟩; simp
    have heq : (α₀ (s + h + uL) : M₀) + uM =
        α₀ s + LieAlgebra.SemiDirectSum.inr ψ ⟨δ hH, ⟨hH, rfl⟩⟩ +
          (-(⟨-(h : L), ⟨δ hH, ⟨hH, rfl⟩⟩⟩ : M₀) + α₀ uL + uM) := by
      rw [map_add, map_add, hh_decomp]; abel
    change (α₀ (s + h + uL) : M₀) + uM ∈ _
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left
          (show α₀ s ∈ SM₀.toSubmodule from ⟨s, hs, rfl⟩)))
        (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨δ hH, ⟨hH, rfl⟩⟩, rfl⟩)))
      (Submodule.mem_sup_right ((TauCeti.LieAlgebra.nilradical K M₀).add_mem
        ((TauCeti.LieAlgebra.nilradical K M₀).add_mem
          ((TauCeti.LieAlgebra.nilradical K M₀).neg_mem (hw_nilrad hH))
          (hinl_nil_M₀ uL huL))
        huM))
  have hcomm_TM₀_SM₀ : ∀ t ∈ TM₀, ∀ s ∈ SM₀, ⁅t, s⁆ = 0 := by
    rintro _ ⟨D, rfl⟩ _ ⟨s, hs, rfl⟩
    obtain ⟨h, hh⟩ := D.2
    ext : 1
    · change ⁅(0 : L), s⁆ + ψ D s - ψ 0 0 = 0
      simp only [zero_lie, zero_add, map_zero, sub_zero]
      change D.1 s = 0; rw [← hh]; exact hδ_vanish_S h s hs
    · change ⁅D, (0 : T₀)⁆ = 0; rw [lie_zero]
  have hMalcev₀ : IsMalcevSplitting K L M₀ α₀ :=
    ⟨hα₀_inj, inferInstance, ⟨I₀, hI₀_range⟩, hsup_M₀, SM₀, TM₀, hSM₀_ss, hTM₀_ab,
      hsup_SM₀_TM₀, hcomm_TM₀_SM₀, hTM₀_ad,
      hI₀_range ▸ LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr (ψ := ψ)⟩
  let _ := uliftLieRing.{u} (M := M₀)
  let _ := uliftLieAlgebra.{u} (K := K) (M := M₀)
  let eM : ULift.{u} M₀ ≃ₗ⁅K⁆ M₀ := uliftLieEquiv.{u} (K := K) (M := M₀)
  exact ⟨ULift.{u} M₀, inferInstance, inferInstance, eM.symm.toLieHom.comp α₀,
    (isMalcevSplitting_comp_equiv_right eM.symm α₀).mpr hMalcev₀⟩

private theorem exists_isMalcevTypeSplitting_aux (K : Type u) (L : Type v)
    [Field K] [LieRing L] [LieAlgebra K L] (d : ℕ) :
    ∀ (M : Type max u v) [LieRing M] [LieAlgebra K M] (α : L →ₗ⁅K⁆ M),
      Function.Injective α →
      IsSplitLieAlgebra K M →
      (∃ I : LieIdeal K M, I.toLieSubalgebra = α.range) →
      (α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤) →
      Module.finrank K M ≤ d →
      ∃ (M' : Type max u v) (_ : LieRing M') (_ : LieAlgebra K M')
        (α' : L →ₗ⁅K⁆ M'), IsMalcevTypeSplitting K L M' α' := by
  induction d with
  | zero =>
    intro M _ _ α hinj hsplit hideal hsup hdim
    refine ⟨M, inferInstance, inferInstance, α, hinj, hsplit, hideal, hsup, fun M' _ _ ↦ ?_⟩
    let _ : FiniteDimensional K M := hsplit.1
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.le_zero.mp hdim)
    exact eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x (0 : M') ▸ M'.zero_mem
  | succ d ih =>
    intro M _ _ α hinj hsplit hideal hsup hdim
    by_cases hmin : ∀ M' : LieSubalgebra K M, α.range ≤ M' → IsSplitLieAlgebra K M' → M' = ⊤
    · exact ⟨M, inferInstance, inferInstance, α, hinj, hsplit, hideal, hsup, hmin⟩
    · push Not at hmin
      obtain ⟨M', hle, hM'split, hne⟩ := hmin
      let _ : FiniteDimensional K M := hsplit.1
      let _ : FiniteDimensional K M' := hM'split.1
      have hfin_lt : Module.finrank K M' < Module.finrank K M :=
        Submodule.finrank_lt fun h ↦ hne (LieSubalgebra.toSubmodule_injective h)
      let α' : L →ₗ⁅K⁆ M' :=
        { toFun := fun x ↦ ⟨α x, hle ⟨x, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add α _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul α _ _)
          map_lie' := fun {_ _} ↦ Subtype.ext (LieHom.map_lie α _ _) }
      obtain ⟨I, hI⟩ := hideal
      have hideal' : ∃ J : LieIdeal K M', J.toLieSubalgebra = α'.range := by
        refine ⟨I.comap M'.incl, ?_⟩
        ext x
        exact ⟨fun hx ↦ by
            have hxI : (x : M) ∈ I.toLieSubalgebra := hx
            rw [hI] at hxI
            obtain ⟨y, hy⟩ := hxI
            exact ⟨y, Subtype.ext hy⟩,
          by rintro ⟨y, rfl⟩
             have hyM : (α y : M) ∈ I.toLieSubalgebra := hI ▸ ⟨y, rfl⟩
             exact hyM⟩
      have hsup' : α'.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M').toSubmodule = ⊤ := by
        refine le_antisymm le_top fun x _ ↦ ?_
        obtain ⟨y, hy, u, hu, hyu⟩ := Submodule.mem_sup.mp
          (hsup ▸ Submodule.mem_top : (x : M) ∈
            α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule)
        obtain ⟨l, rfl⟩ := hy
        have huM' : u ∈ M' := by
          rw [eq_sub_of_add_eq' hyu]
          exact M'.sub_mem x.2 (hle ⟨l, rfl⟩)
        let N_comap : LieIdeal K M' := (TauCeti.LieAlgebra.nilradical K M).comap M'.incl
        have hN_nil : LieRing.IsNilpotent N_comap :=
          LieIdeal.isNilpotent_comap_of_injective _ M'.incl Subtype.val_injective
        have hu'_mem : (⟨u, huM'⟩ : M') ∈ TauCeti.LieAlgebra.nilradical K M' :=
          LieIdeal.le_nilradical K M' N_comap hN_nil hu
        rw [(Subtype.ext hyu.symm : x = α' l + ⟨u, huM'⟩)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨l, rfl⟩)
          (Submodule.mem_sup_right hu'_mem)
      exact ih M' α' (fun _ _ h ↦ hinj (congrArg Subtype.val h)) hM'split hideal' hsup' (by omega)

/-- Over an algebraically closed field of characteristic zero, every finite-dimensional Lie
algebra admits a Malcev-type splitting. -/
theorem exists_isMalcevTypeSplitting (K : Type u) (L : Type v)
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ (M : Type max u v) (_ : LieRing M) (_ : LieAlgebra K M)
      (α : L →ₗ⁅K⁆ M), IsMalcevTypeSplitting K L M α := by
  obtain ⟨M, _, _, α, hM⟩ := exists_isMalcevSplitting K L
  let _ : FiniteDimensional K M := hM.2.1
  exact exists_isMalcevTypeSplitting_aux K L (Module.finrank K M) M α
    hM.1 (isSplitLieAlgebra_of_isMalcevSplitting hM) hM.2.2.1 hM.2.2.2.1 le_rfl

end Existence

end Papers.arxiv_2203_10271

end
