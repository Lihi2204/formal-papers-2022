module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Alanka Thomas, "Group lattices
   over division rings A tribute to the renowned Indian Mathematician K.S.S.Nambooripad",
   arXiv:2201.08764 (v1), https://arxiv.org/abs/2201.08764. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Papers.arxiv_2201_08764.GroupLattices
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Group Lattices over a Division Ring

This module formalizes Section 2 ("G-lattices over a division ring", lines 111–145) of
P. G. Romeo and Alanka Thomas, *Group lattices over division rings* (`arXiv:2201.08764v1`),
under standard Lean axioms.

Working over an arbitrary (not necessarily commutative) division ring `K` and left `K`-module `V`
of arbitrary dimension, we formalize arguesian geomodular lattices, a coordinate-free Artin–Faure
proof of the Fundamental Theorem of Projective Geometry on `Submodule K V` (`3 ≤ Module.rank K V`),
scalar rigidity (`2 ≤ Module.rank K V`), and the bijection between equivalence classes of
projective semilinear representations and $G$-lattice actions on `Submodule K V`.

## Main declarations

- `IsArguesianGeomodularLattice`, `isArguesianGeomodularLattice_submodule`: lattices order
  isomorphic to `Submodule K V` for a left `K`-module `V` with `3 ≤ Module.rank K V`.
- `SemilinearTrans.imageSubmodule`, `IsCoordinatizable`, `IsAutCoordinatizable`: direct-image
  submodules under semilinear transformations and coordinatizability predicates.
- `exists_semilinearAut_of_submoduleOrderIso`, `isAutCoordinatizable_of_rank_ge_three`,
  `isCoordinatizable_of_rank_ge_three`: Fundamental Theorem of Projective Geometry on
  `Submodule K V` over an arbitrary division ring `K` (`3 ≤ Module.rank K V`).
- `nontrivial_of_rank_ge_two`, `nontrivial_of_rank_ge_three`,
  `eq_units_smul_of_mapSubmodule_eq`, `mapSubmodule_eq_iff`: scalar rigidity of
  `SemilinearAut.mapSubmodule` when `2 ≤ Module.rank K V`.
- `exists_semilinearProjectiveRep_of_rank_ge_three`,
  `isSemilinearProjectiveGLattice_of_rank_ge_three`,
  `exists_normalized_semilinearProjectiveRep_of_rank_ge_three`,
  `exists_semilinearProjectiveRep_of_orderIso`,
  `exists_semilinearProjectiveRep_of_isArguesianGeomodularLattice`: correspondence from $G$-lattices
  over `K` to projective semilinear representations.
- `SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv`,
  `SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three`,
  `SemilinearProjectiveRep.equivSetoid`, `repQuotientEquivGroupLatticeAction`: equivalence
  characterization and canonical bijection on `Submodule K V`.

## Source correspondence

- Arguesian geomodular lattices & coordinatizability (lines 112–114):
  `IsArguesianGeomodularLattice`, `SemilinearTrans.imageSubmodule`, `IsCoordinatizable`,
  `IsAutCoordinatizable`, `exists_semilinearAut_of_submoduleOrderIso`,
  `isAutCoordinatizable_of_rank_ge_three`, `isCoordinatizable_of_rank_ge_three`.
- Theorem 2 (lines 116–134): `eq_units_smul_of_mapSubmodule_eq`,
  `exists_semilinearProjectiveRep_of_rank_ge_three`,
  `isSemilinearProjectiveGLattice_of_rank_ge_three`,
  `exists_normalized_semilinearProjectiveRep_of_rank_ge_three`,
  `exists_semilinearProjectiveRep_of_orderIso`,
  `exists_semilinearProjectiveRep_of_isArguesianGeomodularLattice`.
- Theorem 3 & one-to-one correspondence (lines 115, 135–144):
  `SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv`,
  `SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three`,
  `SemilinearProjectiveRep.equivSetoid`, `repQuotientEquivGroupLatticeAction`.

## Formalization Notes

None in Section 2. Two formalization clarifications are worth noting:
1. Line 113 assumes coordinatizability for morphisms between arguesian geomodular lattices; in the
   proof of Theorem 2 (line 121) this is applied to lattice automorphisms of `Submodule K V`
   with `3 ≤ Module.rank K V`, which we prove unconditionally via
   `exists_semilinearAut_of_submoduleOrderIso` without any extra coordinatizability hypothesis.
2. The converse proof of Theorem 3 (lines 141–143) invokes the linear-independence argument of
   Theorem 2 (line 125), which requires `2 ≤ Module.rank K V` (automatic under Section 2's
   standing `3 ≤ Module.rank K V` assumption); `submoduleLatticeAction_eq_iff_equiv` states the
   sharp `2 ≤ Module.rank K V` bound explicitly.
-/

public section

namespace Papers.arxiv_2201_08764

/-! ### Arguesian geomodular lattices and coordinatizability -/

/-- A lattice `L` is an arguesian geomodular lattice coordinatized by a left module `V` over a
division ring `K` when `3 ≤ Module.rank K V` and `L` is order-isomorphic to `Submodule K V`. -/
def IsArguesianGeomodularLattice (K V L : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Lattice L] : Prop :=
  3 ≤ Module.rank K V ∧ Nonempty (L ≃o Submodule K V)

/-- Definitional unfolding of `IsArguesianGeomodularLattice`. -/
theorem isArguesianGeomodularLattice_def (K V L : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] [Lattice L] :
    IsArguesianGeomodularLattice K V L =
      (3 ≤ Module.rank K V ∧ Nonempty (L ≃o Submodule K V)) :=
  by rfl

@[simp, grind =] theorem isArguesianGeomodularLattice_iff {K V L : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] :
    IsArguesianGeomodularLattice K V L ↔
      3 ≤ Module.rank K V ∧ Nonempty (L ≃o Submodule K V) := (Iff.rfl)

/-- Whenever `3 ≤ Module.rank K V`, the submodule lattice `Submodule K V` is an arguesian
geomodular lattice coordinatized by `V`. -/
theorem isArguesianGeomodularLattice_submodule {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) :
    IsArguesianGeomodularLattice K V (Submodule K V) :=
  ⟨hV, ⟨OrderIso.refl (Submodule K V)⟩⟩

namespace SemilinearTrans

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Direct-image submodule `{y : V | ∃ w ∈ W, f w = y}` of `W : Submodule K V` under a semilinear
transformation `f : SemilinearTrans K V`. -/
def imageSubmodule (f : SemilinearTrans K V) (W : Submodule K V) : Submodule K V where
  carrier := {y : V | ∃ w ∈ W, f w = y}
  zero_mem' := by exact ⟨0, W.zero_mem, map_zero f⟩
  add_mem' := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩; exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, map_add f w₁ w₂⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, rfl⟩; rcases f.exists_ringAut with ⟨θ, hθ⟩
    refine ⟨θ.symm c • w, W.smul_mem _ hw, ?_⟩
    have hsmul := hθ (θ.symm c) w
    rwa [coe_toAddMonoidHom, RingEquiv.apply_symm_apply] at hsmul

@[simp, grind =] theorem mem_imageSubmodule_iff (f : SemilinearTrans K V) (W : Submodule K V)
    (y : V) : y ∈ f.imageSubmodule W ↔ ∃ w ∈ W, f w = y := (Iff.rfl)

@[simp, grind =] theorem imageSubmodule_span_singleton (f : SemilinearTrans K V) (v : V) :
    f.imageSubmodule (K ∙ v) = K ∙ f v := by
  rcases f.exists_ringAut with ⟨θ, hθ⟩
  ext y; simp only [mem_imageSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    have hsmul := hθ a v; rw [coe_toAddMonoidHom] at hsmul; exact ⟨θ a, hsmul.symm⟩
  · rintro ⟨b, rfl⟩
    have hsmul := hθ (θ.symm b) v; rw [coe_toAddMonoidHom, RingEquiv.apply_symm_apply] at hsmul
    exact ⟨θ.symm b • v, ⟨θ.symm b, rfl⟩, hsmul⟩

end SemilinearTrans

/-- Compatibility between `SemilinearTrans.imageSubmodule` and `SemilinearAut.mapSubmodule`. -/
@[simp, grind =] theorem SemilinearAut.toSemilinearTrans_imageSubmodule {K V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] (f : SemilinearAut K V) (W : Submodule K V) :
    f.toSemilinearTrans.imageSubmodule W = f.mapSubmodule W := by
  ext y
  simp only [SemilinearTrans.mem_imageSubmodule_iff, SemilinearAut.mem_mapSubmodule_iff,
    SemilinearAut.toSemilinearTrans_apply]

/-- Predicate asserting that a map `g : Submodule K V → Submodule K V` is coordinatized by a
semilinear transformation `f : SemilinearTrans K V` via `W ↦ f.imageSubmodule W`. -/
def IsCoordinatizable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (g : Submodule K V → Submodule K V) : Prop :=
  ∃ f : SemilinearTrans K V, ∀ W : Submodule K V, g W = f.imageSubmodule W

/-- Definitional unfolding of `IsCoordinatizable`. -/
theorem isCoordinatizable_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (g : Submodule K V → Submodule K V) :
    IsCoordinatizable g =
      ∃ f : SemilinearTrans K V, ∀ W : Submodule K V, g W = f.imageSubmodule W := by rfl

@[simp, grind =] theorem isCoordinatizable_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {g : Submodule K V → Submodule K V} :
    IsCoordinatizable g ↔
      ∃ f : SemilinearTrans K V, ∀ W : Submodule K V, g W = f.imageSubmodule W := (Iff.rfl)

/-- Predicate asserting that a lattice automorphism `e : Submodule K V ≃o Submodule K V` is induced
by a semilinear automorphism `f : SemilinearAut K V` (`e = f.mapSubmodule`). -/
def IsAutCoordinatizable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (e : Submodule K V ≃o Submodule K V) : Prop :=
  ∃ f : SemilinearAut K V, e = f.mapSubmodule

/-- Definitional unfolding of `IsAutCoordinatizable`. -/
theorem isAutCoordinatizable_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (e : Submodule K V ≃o Submodule K V) :
    IsAutCoordinatizable e = ∃ f : SemilinearAut K V, e = f.mapSubmodule := by rfl

@[simp, grind =] theorem isAutCoordinatizable_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {e : Submodule K V ≃o Submodule K V} :
    IsAutCoordinatizable e ↔ ∃ f : SemilinearAut K V, e = f.mapSubmodule := (Iff.rfl)

/-- Every automorphism-coordinatizable `e : Submodule K V ≃o Submodule K V` is coordinatizable as a
map on submodules. -/
theorem IsAutCoordinatizable.isCoordinatizable {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {e : Submodule K V ≃o Submodule K V} (h : IsAutCoordinatizable e) :
    IsCoordinatizable e :=
  let ⟨f, hf⟩ := h; ⟨f.toSemilinearTrans, fun W ↦ hf ▸ (f.toSemilinearTrans_imageSubmodule W).symm⟩

/-! ### Rank lower bounds and scalar rigidity -/

/-- Any left module `V` over a division ring `K` with `2 ≤ Module.rank K V` is nontrivial. -/
theorem nontrivial_of_rank_ge_two {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (hV : 2 ≤ Module.rank K V) : Nontrivial V := by
  change ((2 : ℕ) : Cardinal) ≤ Module.rank K V at hV
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hV
  exact ⟨⟨v 0, 0, hv.ne_zero 0⟩⟩

/-- Any left module `V` over a division ring `K` with `3 ≤ Module.rank K V` is nontrivial. -/
theorem nontrivial_of_rank_ge_three {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (hV : 3 ≤ Module.rank K V) : Nontrivial V :=
  nontrivial_of_rank_ge_two (le_trans (by exact_mod_cast (by decide : 2 ≤ 3)) hV)

section RankAndSpanHelpers

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma span_le_iff {x : V} {W : Submodule K V} : K ∙ x ≤ W ↔ x ∈ W :=
  Submodule.span_singleton_le_iff_mem x W

private lemma span_singleton_eq_of_mem {x y : V} (hx : x ≠ 0) (hxy : x ∈ K ∙ y) :
    K ∙ x = K ∙ y := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxy
  have ha : a ≠ 0 := by rintro rfl; exact hx (zero_smul K y)
  refine le_antisymm (span_le_iff.mpr hxy) (span_le_iff.mpr ?_)
  have hmem : a⁻¹ • (a • y) ∈ K ∙ (a • y) :=
    Submodule.smul_mem _ a⁻¹ (Submodule.mem_span_singleton_self _)
  rwa [inv_smul_smul₀ ha] at hmem

private lemma exists_notMem_span_singleton (hV : 2 ≤ Module.rank K V) (x : V) :
    ∃ y : V, y ∉ K ∙ x := by
  by_contra! hall
  have hsp : (K ∙ x) = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  have hle : Module.rank K V ≤ 1 := by
    rw [← rank_top, ← hsp]; exact (rank_span_le _).trans (Cardinal.mk_singleton x).le
  exact absurd (hV.trans hle) (by exact_mod_cast (by decide : ¬ (2 ≤ 1)))

private lemma exists_notMem_span_two (hV : 3 ≤ Module.rank K V) (x y : V) :
    ∃ z : V, z ∉ (K ∙ x) ⊔ (K ∙ y) := by
  by_contra! hall
  have hsp : Submodule.span K ({x, y} : Set V) = ⊤ := by
    rw [← Set.singleton_union, Submodule.span_union, eq_top_iff]; exact fun z _ ↦ hall z
  have hle : Module.rank K V ≤ 2 := by
    rw [← rank_top, ← hsp]; refine (rank_span_le _).trans (Cardinal.mk_insert_le.trans ?_)
    rw [Cardinal.mk_singleton y]; exact one_add_one_eq_two.le
  exact absurd (hV.trans hle) (by exact_mod_cast (by decide : ¬ (3 ≤ 2)))

private lemma linearIndependent_pair_of_notMem {v u : V} (hv : v ≠ 0) (hu : u ∉ K ∙ v) :
    LinearIndependent K ![v, u] := by
  rw [linearIndependent_fin2]
  refine ⟨fun h ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact hu (h ▸ Submodule.zero_mem _)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha; exact hv ha.symm
    · have hu_eq : u = a⁻¹ • v := by rw [← ha, inv_smul_smul₀ ha0]
      exact hu (hu_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

private lemma linearIndependent_two_of_span_ne {y₀ y₁ : V} (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0)
    (hne : K ∙ y₀ ≠ K ∙ y₁) : LinearIndependent K ![y₀, y₁] :=
  linearIndependent_pair_of_notMem hy₀ fun h ↦ hne (span_singleton_eq_of_mem hy₁ h).symm

end RankAndSpanHelpers

/-- Over any division ring `K` with `2 ≤ Module.rank K V`, if two semilinear automorphisms
`f₁ f₂ : SemilinearAut K V` induce the same lattice automorphism on `Submodule K V`, then `f₂` is a
left `Kˣ`-scalar multiple of `f₁`. -/
theorem eq_units_smul_of_mapSubmodule_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 2 ≤ Module.rank K V) {f₁ f₂ : SemilinearAut K V}
    (h : f₁.mapSubmodule = f₂.mapSubmodule) :
    ∃ c : Kˣ, f₂ = c • f₁ := by
  let g : SemilinearAut K V := f₂ * f₁⁻¹
  have hg_map : g.mapSubmodule = OrderIso.refl (Submodule K V) := by
    have hmul : (f₂ * f₁⁻¹).mapSubmodule = f₂.mapSubmodule * (f₁.mapSubmodule)⁻¹ := by
      rw [← SemilinearAut.mapSubmoduleHom_apply, ← SemilinearAut.mapSubmoduleHom_apply f₂,
        ← SemilinearAut.mapSubmoduleHom_apply f₁, map_mul, map_inv]
    rw [hmul, h, mul_inv_cancel]; rfl
  have hg_span : ∀ x : V, K ∙ g x = K ∙ x := fun x ↦ by
    rw [← g.mapSubmodule_span_singleton, hg_map]; rfl
  have hex_unit : ∀ {x : V}, x ≠ 0 → ∃ u : Kˣ, g x = (u : K) • x := fun {x} hx ↦ by
    have hmem : g x ∈ K ∙ x := hg_span x ▸ Submodule.mem_span_singleton_self (g x)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_smul] at ha; exact (g.eq_zero_iff.not.mpr hx) ha.symm
    exact ⟨Units.mk0 a ha0, ha.symm⟩
  have hindep_eq : ∀ {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) (uₓ uᵧ : Kˣ),
      g x = (uₓ : K) • x → g y = (uᵧ : K) • y → uₓ = uᵧ := by
    intro x y hx hy uₓ uᵧ hgx hgy
    have hxy0 : x + y ≠ 0 := fun h0 ↦ hy <| by
      have hy_eq : y = (-1 : K) • x := by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0
      exact hy_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    obtain ⟨uₓᵧ, hgxy⟩ := hex_unit hxy0
    have hsum : (uₓᵧ : K) • x + (uₓᵧ : K) • y = (uₓ : K) • x + (uᵧ : K) • y := by
      rw [← smul_add, ← hgxy, g.map_add, hgx, hgy]
    have hcomb : ((uₓᵧ : K) - (uₓ : K)) • x + ((uₓᵧ : K) - (uᵧ : K)) • y = 0 := by
      calc ((uₓᵧ : K) - (uₓ : K)) • x + ((uₓᵧ : K) - (uᵧ : K)) • y
          = ((uₓᵧ : K) • x + (uₓᵧ : K) • y) - ((uₓ : K) • x + (uᵧ : K) • y) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hsum
    have h0 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_notMem hx hy)
      ![(uₓᵧ : K) - (uₓ : K), (uₓᵧ : K) - (uᵧ : K)] (by rw [Fin.sum_univ_two]; exact hcomb)
    exact Units.ext ((sub_eq_zero.mp (h0 0)).symm.trans (sub_eq_zero.mp (h0 1)))
  have _ : Nontrivial V := nontrivial_of_rank_ge_two hV
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨c, hcv₀⟩ := hex_unit hv₀
  obtain ⟨w, hw⟩ := exists_notMem_span_singleton hV v₀
  have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Submodule.zero_mem _)
  obtain ⟨cw, hcw⟩ := hex_unit hw0
  rw [(hindep_eq hv₀ hw c cw hcv₀ hcw).symm] at hcw
  have hg_eq : g = c • 1 := by
    ext v; simp only [SemilinearAut.units_smul_apply, SemilinearAut.one_apply]
    by_cases hv : v = 0
    · rw [hv, g.map_zero, smul_zero]
    · obtain ⟨cv, hcv⟩ := hex_unit hv
      by_cases hv_mem : v ∈ K ∙ v₀
      · have hw_not_v : w ∉ K ∙ v := by rwa [span_singleton_eq_of_mem hv hv_mem]
        rw [hcv, hindep_eq hv hw_not_v cv c hcv hcw]
      · rw [hcv, (hindep_eq hv₀ hv_mem c cv hcv₀ hcv).symm]
  refine ⟨c, ?_⟩
  calc f₂ = g * f₁ := by simp [g]
    _ = (c • 1) * f₁ := by rw [hg_eq]
    _ = c • f₁ := by rw [SemilinearAut.smul_mul_assoc, one_mul]

/-- Over a division ring `K` with `2 ≤ Module.rank K V`, two semilinear automorphisms induce the
same submodule lattice automorphism if and only if they differ by a unit scalar in `Kˣ`. -/
theorem mapSubmodule_eq_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (hV : 2 ≤ Module.rank K V) {f₁ f₂ : SemilinearAut K V} :
    f₁.mapSubmodule = f₂.mapSubmodule ↔ ∃ c : Kˣ, f₂ = c • f₁ :=
  ⟨eq_units_smul_of_mapSubmodule_eq hV,
    fun ⟨c, hc⟩ ↦ by rw [hc, SemilinearAut.mapSubmodule_units_smul]⟩

/-! ### Fundamental Theorem of Projective Geometry over division rings -/

section ArtinFaureDivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma decomp_mem_sup_span {x y z : V} (h : z ∈ (K ∙ x) ⊔ (K ∙ y)) :
    ∃ a b : K, a • x + b • y = z := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hvz⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  exact ⟨a, b, hvz⟩

private lemma smul_add_smul_mem_sup_span (x y : V) (a b : K) :
    a • x + b • y ∈ (K ∙ x) ⊔ (K ∙ y) :=
  Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self x)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self y)))

private lemma add_mem_sup_span (x y : V) : x + y ∈ (K ∙ x) ⊔ (K ∙ y) := by
  simpa only [one_smul] using smul_add_smul_mem_sup_span x y (1 : K) (1 : K)

private lemma exists_ne_zero_span_eq (e : Submodule K V ≃o Submodule K V) {v : V} (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ e (K ∙ v) = K ∙ w := by
  have hbot : K ∙ v ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr hv
  have hebot : e (K ∙ v) ≠ ⊥ := fun h ↦ hbot (e.injective (h.trans (map_bot e).symm))
  obtain ⟨w, hw_mem, hw0⟩ := (Submodule.ne_bot_iff _).mp hebot
  refine ⟨w, hw0, le_antisymm ?_ (span_le_iff.mpr hw_mem)⟩
  have hle_symm : e.symm (K ∙ w) ≤ K ∙ v := e.symm_apply_le.mpr (span_le_iff.mpr hw_mem)
  have hw_bot : K ∙ w ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr hw0
  have hsymm_bot : e.symm (K ∙ w) ≠ ⊥ :=
    fun h ↦ hw_bot (e.symm.injective (h.trans (map_bot e.symm).symm))
  obtain ⟨u, hu_mem, hu0⟩ := (Submodule.ne_bot_iff _).mp hsymm_bot
  exact e.le_symm_apply.mp ((span_singleton_eq_of_mem hu0 (hle_symm hu_mem)).symm ▸
    span_le_iff.mpr hu_mem)

private lemma span_eq_orderIso_of_mem (e : Submodule K V ≃o Submodule K V) {v x : V}
    (hv : v ≠ 0) (hx : x ≠ 0) (hmem : x ∈ e (K ∙ v)) : K ∙ x = e (K ∙ v) := by
  obtain ⟨w, _, hw⟩ := exists_ne_zero_span_eq e hv; rw [hw] at hmem ⊢
  exact span_singleton_eq_of_mem hx hmem

private lemma existsUnique_add_mem_of_le_sup {w z u : V} (hu : u ≠ 0)
    (hle : K ∙ u ≤ (K ∙ w) ⊔ (K ∙ z)) (hne : K ∙ u ≠ K ∙ z) :
    ∃! y : V, y ∈ K ∙ z ∧ w + y ∈ K ∙ u := by
  obtain ⟨a, b, huv⟩ := decomp_mem_sup_span (hle (Submodule.mem_span_singleton_self u))
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at huv
    exact hne (span_singleton_eq_of_mem hu
      (huv ▸ Submodule.smul_mem _ b (Submodule.mem_span_singleton_self z)))
  have hy_eq : w + (a⁻¹ * b) • z = a⁻¹ • u := by
    rw [← huv, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hyr : w + (a⁻¹ * b) • z ∈ K ∙ u :=
    hy_eq ▸ Submodule.smul_mem _ a⁻¹ (Submodule.mem_span_singleton_self u)
  have hyq : (a⁻¹ * b) • z ∈ K ∙ z := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  refine ⟨(a⁻¹ * b) • z, ⟨hyq, hyr⟩, fun y' ⟨hy'q, hy'r⟩ ↦ ?_⟩
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hyr
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hy'r
  by_cases hc : c₁ = c₂
  · exact (add_left_cancel (hc₁.symm.trans (hc ▸ hc₂))).symm
  · have hsub : y' - (a⁻¹ * b) • z = (c₂ - c₁) • u := by
      rw [sub_smul, hc₂, hc₁, add_sub_add_left_eq_sub]
    have hu_eq : u = (c₂ - c₁)⁻¹ • (y' - (a⁻¹ * b) • z) := by
      rw [hsub, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hc))]
    exact absurd (span_singleton_eq_of_mem hu
      (hu_eq ▸ (K ∙ z).smul_mem _ ((K ∙ z).sub_mem hy'q hyq))) hne

private lemma linearIndependent_fin3_eq_zero {x₀ x₁ x₂ : V}
    (hli : LinearIndependent K ![x₀, x₁, x₂]) {a b c : K}
    (hsum : a • x₀ + b • x₁ + c • x₂ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![a, b, c] (by rw [Fin.sum_univ_three]; exact hsum)
  exact ⟨h 0, h 1, h 2⟩

private lemma linearIndependent_three_of_notMem {v u z : V} (hv : v ≠ 0) (hu : u ∉ K ∙ v)
    (hz : z ∉ (K ∙ v) ⊔ (K ∙ u)) : LinearIndependent K ![v, u, z] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  change c 0 • v + c 1 • u + c 2 • z = 0 at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    have hzeq : z = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
      calc z = (c 2)⁻¹ • (c 2 • z) := (inv_smul_smul₀ hc20 z).symm
        _ = (c 2)⁻¹ • (-(c 0 • v + c 1 • u)) := by rw [eq_neg_of_add_eq_zero_right hc]
        _ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
          simp only [smul_neg, smul_add, smul_smul, neg_mul, neg_smul]; rw [neg_add_rev, add_comm]
    exact hz (hzeq ▸ smul_add_smul_mem_sup_span v u _ _)
  rw [hc2, zero_smul, add_zero] at hc
  have h01 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_notMem hv hu)
    ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc)
  intro i; fin_cases i <;> [exact h01 0; exact h01 1; exact hc2]

private lemma linearIndependent_three_of_span_orderIso (e : Submodule K V ≃o Submodule K V)
    {x₀ x₁ x₂ y₀ y₁ y₂ : V} (hli : LinearIndependent K ![x₀, x₁, x₂])
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h0 : K ∙ y₀ = e (K ∙ x₀)) (h1 : K ∙ y₁ = e (K ∙ x₁)) (h2 : K ∙ y₂ = e (K ∙ x₂)) :
    LinearIndependent K ![y₀, y₁, y₂] := by
  have hdisj0 : (K ∙ x₀) ⊓ ((K ∙ x₁) ⊔ (K ∙ x₂)) = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hz0, hz12⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz0
    obtain ⟨b, c, hbc⟩ := decomp_mem_sup_span hz12
    have hsum : a • x₀ + (-b) • x₁ + (-c) • x₂ = 0 := by rw [neg_smul, neg_smul, ← hbc]; abel
    rw [(linearIndependent_fin3_eq_zero hli hsum).1, zero_smul]; exact Submodule.zero_mem ⊥
  have hdisj12 : (K ∙ x₁) ⊓ (K ∙ x₂) = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hz1, hz2⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz2
    have hsum : (0 : K) • x₀ + b • x₁ + (-c) • x₂ = 0 := by
      rw [zero_smul, zero_add, neg_smul, hc, add_neg_cancel]
    rw [(linearIndependent_fin3_eq_zero hli hsum).2.1, zero_smul]; exact Submodule.zero_mem ⊥
  have hed0 : (K ∙ y₀) ⊓ ((K ∙ y₁) ⊔ (K ∙ y₂)) = ⊥ := by
    rw [h0, h1, h2, ← map_sup e, ← map_inf e, hdisj0, map_bot e]
  have hed12 : (K ∙ y₁) ⊓ (K ∙ y₂) = ⊥ := by rw [h1, h2, ← map_inf e, hdisj12, map_bot e]
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  change c 0 • y₀ + c 1 • y₁ + c 2 • y₂ = 0 at hc
  have hc0_mem : c 0 • y₀ ∈ (K ∙ y₀) ⊓ ((K ∙ y₁) ⊔ (K ∙ y₂)) := by
    refine ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₀), ?_⟩
    have heq : c 0 • y₀ = (-c 1) • y₁ + (-c 2) • y₂ := by
      calc c 0 • y₀ = (c 0 • y₀ + c 1 • y₁ + c 2 • y₂) - (c 1 • y₁ + c 2 • y₂) := by abel
        _ = (-c 1) • y₁ + (-c 2) • y₂ := by rw [hc, zero_sub, neg_smul, neg_smul]; abel
    exact heq ▸ smul_add_smul_mem_sup_span y₁ y₂ _ _
  rw [hed0, Submodule.mem_bot] at hc0_mem
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_mem).resolve_right hy₀
  rw [hc0, zero_smul, zero_add] at hc
  have hc1_mem : c 1 • y₁ ∈ (K ∙ y₁) ⊓ (K ∙ y₂) := by
    refine ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₁), ?_⟩
    have heq : c 1 • y₁ = (-c 2) • y₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
    exact heq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₂)
  rw [hed12, Submodule.mem_bot] at hc1_mem
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1_mem).resolve_right hy₁
  rw [hc1, zero_smul, zero_add] at hc
  intro i; fin_cases i <;> [exact hc0; exact hc1; exact (smul_eq_zero.mp hc).resolve_right hy₂]

private lemma add_smul_ne_zero_of_notMem {v u : V} (hu : u ∉ K ∙ v) (a : K) :
    a • v + u ≠ 0 := fun h ↦ hu <| by
  have hu_eq : u = (-a) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
  exact hu_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private lemma add_smul_notMem_of_notMem {v u : V} (hu : u ∉ K ∙ v) (a : K) :
    a • v + u ∉ K ∙ v := fun h ↦ hu <| by
  have hu_eq : u = (a • v + u) - a • v := (add_sub_cancel_left _ _).symm
  exact hu_eq ▸ Submodule.sub_mem _ h (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))

private noncomputable def faureW₀ (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0) :
    V := (exists_ne_zero_span_eq e he₀).choose

private lemma faureW₀_ne_zero (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0) :
    faureW₀ e he₀ ≠ 0 := (exists_ne_zero_span_eq e he₀).choose_spec.1

private lemma span_faureW₀ (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0) :
    K ∙ faureW₀ e he₀ = e (K ∙ e₀) := (exists_ne_zero_span_eq e he₀).choose_spec.2.symm

private lemma faureAux_existsUnique (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) :
    ∃! y : V, y ∈ e (K ∙ v) ∧ faureW₀ e he₀ + y ∈ e (K ∙ (e₀ + v)) := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  obtain ⟨z, _, hspan_z⟩ := exists_ne_zero_span_eq e hv0
  obtain ⟨u, hu0, hspan_u⟩ := exists_ne_zero_span_eq e hev0
  have hle : K ∙ u ≤ (K ∙ faureW₀ e he₀) ⊔ (K ∙ z) := by
    rw [span_faureW₀ e he₀, ← hspan_z, ← hspan_u, ← map_sup e]
    exact e.monotone (span_le_iff.mpr (add_mem_sup_span e₀ v))
  have hne : K ∙ u ≠ K ∙ z := by
    rw [← hspan_u, ← hspan_z]; intro heq
    have hmem : e₀ + v ∈ K ∙ v := e.injective heq ▸ Submodule.mem_span_singleton_self _
    have heq₀ : e₀ = (e₀ + v) - v := (add_sub_cancel_right e₀ v).symm
    have he₀_mem : e₀ ∈ K ∙ v := heq₀ ▸ (K ∙ v).sub_mem hmem (Submodule.mem_span_singleton_self v)
    exact hv (span_singleton_eq_of_mem he₀ he₀_mem ▸ Submodule.mem_span_singleton_self v)
  rw [hspan_z, hspan_u]; exact existsUnique_add_mem_of_le_sup hu0 hle hne

private noncomputable def faureAux (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    (v : V) : V := by
  classical exact if hv : v ∈ K ∙ e₀ then 0 else (faureAux_existsUnique e he₀ hv).exists.choose

private lemma faureAux_spec (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) :
    faureAux e he₀ v ∈ e (K ∙ v) ∧ faureW₀ e he₀ + faureAux e he₀ v ∈ e (K ∙ (e₀ + v)) := by
  classical
  simpa only [faureAux, hv, ↓reduceDIte] using (faureAux_existsUnique e he₀ hv).exists.choose_spec

private lemma faureAux_ne_zero (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) : faureAux e he₀ v ≠ 0 := by
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  have hsp := (faureAux_spec e he₀ hv).2; intro hz; rw [hz, add_zero] at hsp
  have heq : e (K ∙ e₀) = e (K ∙ (e₀ + v)) :=
    (span_faureW₀ e he₀).symm.trans (span_eq_orderIso_of_mem e hev0 (faureW₀_ne_zero e he₀) hsp)
  have hmem : e₀ + v ∈ K ∙ e₀ := e.injective heq ▸ Submodule.mem_span_singleton_self _
  have hv_eq : v = (e₀ + v) - e₀ := (add_sub_cancel_left e₀ v).symm
  exact hv (hv_eq ▸ (K ∙ e₀).sub_mem hmem (Submodule.mem_span_singleton_self e₀))

private lemma span_faureAux (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) : K ∙ faureAux e he₀ v = e (K ∙ v) :=
  span_eq_orderIso_of_mem e (fun h ↦ hv (h ▸ Submodule.zero_mem _))
    (faureAux_ne_zero e he₀ hv) (faureAux_spec e he₀ hv).1

private lemma add_faureAux_ne_zero (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) : faureW₀ e he₀ + faureAux e he₀ v ≠ 0 := by
  intro hz
  have hmem : faureAux e he₀ v ∈ e (K ∙ e₀) := by
    rw [← span_faureW₀ e he₀, eq_neg_of_add_eq_zero_right hz]
    exact (K ∙ faureW₀ e he₀).neg_mem (Submodule.mem_span_singleton_self _)
  have heq : e (K ∙ v) = e (K ∙ e₀) := (span_faureAux e he₀ hv).symm.trans
    (span_eq_orderIso_of_mem e he₀ (faureAux_ne_zero e he₀ hv) hmem)
  exact hv (e.injective heq ▸ Submodule.mem_span_singleton_self v)

private lemma span_add_faureAux (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) : K ∙ (faureW₀ e he₀ + faureAux e he₀ v) = e (K ∙ (e₀ + v)) :=
  span_eq_orderIso_of_mem e (by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1)
    (add_faureAux_ne_zero e he₀ hv) (faureAux_spec e he₀ hv).2

private lemma eq_faureAux (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) {y : V} (hy1 : y ∈ e (K ∙ v))
    (hy2 : faureW₀ e he₀ + y ∈ e (K ∙ (e₀ + v))) : y = faureAux e he₀ v :=
  (faureAux_existsUnique e he₀ hv).unique ⟨hy1, hy2⟩ (faureAux_spec e he₀ hv)

private lemma notMem_of_linearIndependent_fin3 {e₀ u v : V}
    (hli : LinearIndependent K ![e₀, u, v]) (a b c : K) (hb : b ≠ 0 ∨ c ≠ 0) :
    a • e₀ + b • u + c • v ∉ K ∙ e₀ := by
  intro h; obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
  have hsum : (a - k) • e₀ + b • u + c • v = 0 := by rw [sub_smul, hk]; abel
  have hz := linearIndependent_fin3_eq_zero hli hsum
  exact hb.elim (fun h ↦ h hz.2.1) (fun h ↦ h hz.2.2)

private lemma linearIndependent_faureAux_three (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {u v : V} (hli : LinearIndependent K ![e₀, u, v]) :
    LinearIndependent K ![faureW₀ e he₀, faureAux e he₀ u, faureAux e he₀ v] := by
  have hu : u ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (.inl one_ne_zero)
  have hv : v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (.inr one_ne_zero)
  exact linearIndependent_three_of_span_orderIso e hli (faureW₀_ne_zero e he₀)
    (faureAux_ne_zero e he₀ hu) (faureAux_ne_zero e he₀ hv) (span_faureW₀ e he₀)
    (span_faureAux e he₀ hu) (span_faureAux e he₀ hv)

private lemma faureAux_add_of_indep (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {u v : V} (hli : LinearIndependent K ![e₀, u, v]) :
    faureAux e he₀ (u + v) = faureAux e he₀ u + faureAux e he₀ v := by
  let f₀ := faureAux e he₀; let w₀ := faureW₀ e he₀
  have hu : u ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (.inl one_ne_zero)
  have hv : v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (.inr one_ne_zero)
  have huv : u + v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 1 (.inl one_ne_zero)
  have huv0 : u + v ≠ 0 := fun h ↦ huv (h ▸ Submodule.zero_mem _)
  have heuv0 : e₀ + (u + v) ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem huv 1
  have hWli := linearIndependent_faureAux_three e he₀ hli
  have hstep1 : w₀ + (f₀ u + f₀ v) ∈ e (K ∙ (e₀ + (u + v))) := by
    obtain ⟨z, hz, hspan_z⟩ := exists_ne_zero_span_eq e heuv0
    have hz1 : z ∈ (K ∙ (w₀ + f₀ u)) ⊔ (K ∙ f₀ v) := by
      have hpre : K ∙ (e₀ + (u + v)) ≤ (K ∙ (e₀ + u)) ⊔ (K ∙ v) := by
        rw [← add_assoc]; exact span_le_iff.mpr (add_mem_sup_span (e₀ + u) v)
      have him := e.monotone hpre
      rw [hspan_z, map_sup e, ← span_add_faureAux e he₀ hu, ← span_faureAux e he₀ hv] at him
      exact him (Submodule.mem_span_singleton_self z)
    have hz2 : z ∈ (K ∙ (w₀ + f₀ v)) ⊔ (K ∙ f₀ u) := by
      have heq : (e₀ + v) + u = e₀ + (u + v) := by abel
      have hpre : K ∙ (e₀ + (u + v)) ≤ (K ∙ (e₀ + v)) ⊔ (K ∙ u) := by
        rw [← heq]; exact span_le_iff.mpr (add_mem_sup_span (e₀ + v) u)
      have him := e.monotone hpre
      rw [hspan_z, map_sup e, ← span_add_faureAux e he₀ hv, ← span_faureAux e he₀ hu] at him
      exact him (Submodule.mem_span_singleton_self z)
    obtain ⟨a₁, b₁, hz_eq1⟩ := decomp_mem_sup_span hz1
    obtain ⟨a₂, b₂, hz_eq2⟩ := decomp_mem_sup_span hz2
    have hdiff : (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v = 0 := by
      calc (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v
          = (a₁ • (w₀ + f₀ u) + b₁ • f₀ v) - (a₂ • (w₀ + f₀ v) + b₂ • f₀ u) := by
            simp only [sub_smul, smul_add]; abel
        _ = 0 := by rw [hz_eq1, hz_eq2, sub_self]
    obtain ⟨ha12, _, hb1a2⟩ := linearIndependent_fin3_eq_zero hWli hdiff
    have ha1_eq_b1 : a₁ = b₁ := (sub_eq_zero.mp ha12).trans (sub_eq_zero.mp hb1a2).symm
    have ha1_ne : a₁ ≠ 0 := by
      rintro rfl; rw [← ha1_eq_b1, zero_smul, zero_smul, add_zero] at hz_eq1; exact hz hz_eq1.symm
    have h_eq : w₀ + (f₀ u + f₀ v) = a₁⁻¹ • z := by
      rw [← hz_eq1, ← ha1_eq_b1, ← smul_add, ← add_assoc, inv_smul_smul₀ ha1_ne]
    rw [hspan_z, h_eq]; exact Submodule.smul_mem _ a₁⁻¹ (Submodule.mem_span_singleton_self z)
  have hstep2 : f₀ u + f₀ v ∈ e (K ∙ (u + v)) := by
    obtain ⟨y, hy, hspan_y⟩ := exists_ne_zero_span_eq e huv0
    have hy1 : y ∈ (K ∙ f₀ u) ⊔ (K ∙ f₀ v) := by
      have him := e.monotone (span_le_iff.mpr (add_mem_sup_span u v))
      rw [hspan_y, map_sup e, ← span_faureAux e he₀ hu, ← span_faureAux e he₀ hv] at him
      exact him (Submodule.mem_span_singleton_self y)
    have hy2 : y ∈ (K ∙ w₀) ⊔ (K ∙ (w₀ + (f₀ u + f₀ v))) := by
      have hmem : (-1 : K) • e₀ + (1 : K) • (e₀ + (u + v)) ∈ (K ∙ e₀) ⊔ (K ∙ (e₀ + (u + v))) :=
        smul_add_smul_mem_sup_span e₀ (e₀ + (u + v)) (-1 : K) (1 : K)
      rw [neg_one_smul, one_smul, neg_add_cancel_left] at hmem
      have hw0uv : w₀ + (f₀ u + f₀ v) ≠ 0 := fun h0 ↦ one_ne_zero
        (linearIndependent_fin3_eq_zero hWli (by
          rw [one_smul, one_smul, one_smul, add_assoc]; exact h0)).1
      have hsub_euv : e (K ∙ (e₀ + (u + v))) = K ∙ (w₀ + (f₀ u + f₀ v)) :=
        (span_eq_orderIso_of_mem e heuv0 hw0uv hstep1).symm
      have him := e.monotone (span_le_iff.mpr hmem)
      rw [hspan_y, map_sup e, ← span_faureW₀ e he₀, hsub_euv] at him
      exact him (Submodule.mem_span_singleton_self y)
    obtain ⟨d₁, d₂, hy_eq1⟩ := decomp_mem_sup_span hy1
    obtain ⟨c₁, c₂, hy_eq2⟩ := decomp_mem_sup_span hy2
    have hdiff : (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v = 0 := by
      calc (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v
          = (c₁ • w₀ + c₂ • (w₀ + (f₀ u + f₀ v))) - (d₁ • f₀ u + d₂ • f₀ v) := by
            simp only [add_smul, sub_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr (hy_eq2.trans hy_eq1.symm)
    obtain ⟨_, hc2d1, hc2d2⟩ := linearIndependent_fin3_eq_zero hWli hdiff
    have hd1 : d₁ = c₂ := (sub_eq_zero.mp hc2d1).symm
    have hd2 : d₂ = c₂ := (sub_eq_zero.mp hc2d2).symm
    have hc2_ne : c₂ ≠ 0 := by
      rintro rfl; rw [hd1, hd2, zero_smul, zero_smul, add_zero] at hy_eq1; exact hy hy_eq1.symm
    have h_eq : f₀ u + f₀ v = c₂⁻¹ • y := by
      rw [← hy_eq1, hd1, hd2, ← smul_add, inv_smul_smul₀ hc2_ne]
    rw [hspan_y, h_eq]; exact Submodule.smul_mem _ c₂⁻¹ (Submodule.mem_span_singleton_self y)
  exact (eq_faureAux e he₀ huv hstep2 hstep1).symm

private lemma faureAux_neg (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {z : V} (hz : z ∉ K ∙ e₀) :
    faureAux e he₀ (-z) = -faureAux e he₀ z := by
  obtain ⟨x, hx⟩ := exists_notMem_span_two hV e₀ z
  have hli1 : LinearIndependent K ![e₀, x, z] := by
    refine linearIndependent_three_of_notMem he₀ (fun h ↦ hx (Submodule.mem_sup_left h))
      fun hmem ↦ ?_
    obtain ⟨v₁, hv₁, v₂, hv₂, hxv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hc : c ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hxv; exact hz (hxv ▸ hv₁)
    have hxz : x = (-c⁻¹) • v₁ + c⁻¹ • z := by
      calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc x).symm
        _ = c⁻¹ • (z - v₁) := by rw [← hxv, add_sub_cancel_left]
        _ = (-c⁻¹) • v₁ + c⁻¹ • z := by rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    exact hx (hxz ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hv₁))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))))
  have hli2 : LinearIndependent K ![e₀, x + z, -z] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    have hc' : c 0 • e₀ + c 1 • x + (c 1 - c 2) • z = 0 := by
      calc c 0 • e₀ + c 1 • x + (c 1 - c 2) • z
          = c 0 • e₀ + c 1 • (x + z) + c 2 • (-z) := by
            simp only [smul_add, sub_smul, smul_neg]; abel
        _ = 0 := hc
    obtain ⟨h0, h1, h12⟩ := linearIndependent_fin3_eq_zero hli1 hc'
    intro i
    fin_cases i <;> [exact h0; exact h1; exact neg_eq_zero.mp (by rwa [h1, zero_sub] at h12)]
  have hadd2 := faureAux_add_of_indep e he₀ hli2
  rw [add_neg_cancel_right, faureAux_add_of_indep e he₀ hli1] at hadd2
  exact eq_neg_of_add_eq_zero_right (add_left_cancel (by
    simpa only [add_zero, add_assoc] using hadd2.symm))

private lemma faureAux_add_of_notMem (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {u v : V} (hu : u ∉ K ∙ e₀) (hv : v ∉ K ∙ e₀) (huv : u + v ∉ K ∙ e₀) :
    faureAux e he₀ (u + v) = faureAux e he₀ u + faureAux e he₀ v := by
  by_cases hvu : v ∈ (K ∙ e₀) ⊔ (K ∙ u)
  · obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ u
    have hli1 : LinearIndependent K ![e₀, u, z] := linearIndependent_three_of_notMem he₀ hu hz
    have hli2 : LinearIndependent K ![e₀, v, -z] :=
      linearIndependent_three_of_notMem he₀ hv fun hmem ↦ hz <|
        (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvu)))
          (by simpa only [neg_neg] using Submodule.neg_mem _ hmem)
    have hli3 : LinearIndependent K ![e₀, u + z, v - z] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
      have hc12 : c 1 = c 2 := by
        by_contra hne
        have hz_mem : (c 1 - c 2) • z = -(c 0 • e₀ + c 1 • u + c 2 • v) := by
          change c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) = 0 at hc
          calc (c 1 - c 2) • z
              = c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) - (c 0 • e₀ + c 1 • u + c 2 • v) := by
                simp only [sub_smul, smul_add, smul_sub]; abel
            _ = -(c 0 • e₀ + c 1 • u + c 2 • v) := by rw [hc, zero_sub]
        have hz_eq : z = (c 1 - c 2)⁻¹ • (-(c 0 • e₀ + c 1 • u + c 2 • v)) := by
          rw [← hz_mem, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
        exact hz (hz_eq ▸ Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
          (smul_add_smul_mem_sup_span e₀ u _ _) ((K ∙ e₀ ⊔ K ∙ u).smul_mem _ hvu))))
      rw [hc12] at hc
      have h02 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_notMem he₀ huv)
        ![c 0, c 2] (by
          rw [Fin.sum_univ_two]
          calc c 0 • e₀ + c 2 • (u + v)
              = c 0 • e₀ + c 2 • (u + z) + c 2 • (v - z) := by simp only [smul_add, smul_sub]; abel
            _ = 0 := hc)
      intro i; fin_cases i <;> [exact h02 0; exact hc12.trans (h02 1); exact h02 1]
    have hadd3 := faureAux_add_of_indep e he₀ hli3
    have huv_eq : (u + z) + (v - z) = u + v := by abel
    rw [huv_eq, faureAux_add_of_indep e he₀ hli1, sub_eq_add_neg v z,
      faureAux_add_of_indep e he₀ hli2,
      faureAux_neg hV e he₀ (fun h ↦ hz (Submodule.mem_sup_left h))] at hadd3
    calc faureAux e he₀ (u + v)
        = faureAux e he₀ u + faureAux e he₀ z +
            (faureAux e he₀ v + -faureAux e he₀ z) := hadd3
      _ = faureAux e he₀ u + faureAux e he₀ v := by abel
  · exact faureAux_add_of_indep e he₀ (linearIndependent_three_of_notMem he₀ hu hvu)

private lemma faureAux_add_e₀ (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) :
    faureAux e he₀ (e₀ + v) - faureAux e he₀ v = faureW₀ e he₀ := by
  let f₀ := faureAux e he₀; let w₀ := faureW₀ e he₀
  obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ v
  have hz_not : z ∉ K ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
  have hev_not : e₀ + v ∉ K ∙ e₀ := by simpa only [one_smul] using add_smul_notMem_of_notMem hv 1
  have hez_not : e₀ + z ∉ K ∙ e₀ := by
    simpa only [one_smul] using add_smul_notMem_of_notMem hz_not 1
  have hevz_not : (e₀ + v) + z ∉ K ∙ e₀ := fun h ↦ hz <| by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hz_eq : z = (c - 1) • e₀ + (-1 : K) • v := by
      rw [sub_smul, one_smul, neg_one_smul, hc]; abel
    exact hz_eq ▸ smul_add_smul_mem_sup_span e₀ v _ _
  have hsub_eq : f₀ (e₀ + v) - f₀ v = f₀ (e₀ + z) - f₀ z := by
    have h1 := faureAux_add_of_notMem hV e he₀ hev_not hz_not hevz_not
    have h2 := faureAux_add_of_notMem hV e he₀ hez_not hv
      (by simpa only [add_right_comm] using hevz_not)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_right_comm])
  have hWli := linearIndependent_faureAux_three e he₀ (linearIndependent_three_of_notMem he₀ hv hz)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (span_add_faureAux e he₀ hv ▸ (faureAux_spec e he₀ hev_not).1)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (span_add_faureAux e he₀ hz_not ▸ (faureAux_spec e he₀ hez_not).1)
  have hdiff : (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z = 0 := by
    calc (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z
        = (s • (w₀ + f₀ v) - f₀ v) - (t • (w₀ + f₀ z) - f₀ z) := by
          simp only [sub_smul, smul_add, neg_smul, one_smul]; abel
      _ = (f₀ (e₀ + v) - f₀ v) - (f₀ (e₀ + z) - f₀ z) := by rw [hs, ht]
      _ = 0 := sub_eq_zero.mpr hsub_eq
  rw [← hs, sub_eq_zero.mp (linearIndependent_fin3_eq_zero hWli hdiff).2.1, one_smul,
    add_sub_cancel_right]

private lemma faureAux_add_smul_e₀_sub_eq (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    (a : K) {u v : V} (hu : u ∉ K ∙ e₀) (hv : v ∉ K ∙ e₀) :
    faureAux e he₀ (a • e₀ + u) - faureAux e he₀ u =
      faureAux e he₀ (a • e₀ + v) - faureAux e he₀ v := by
  let f₀ := faureAux e he₀
  have hstep : ∀ (x y : V), x ∉ K ∙ e₀ → y ∉ K ∙ e₀ → x + y ∉ K ∙ e₀ →
      f₀ (a • e₀ + x) - f₀ x = f₀ (a • e₀ + y) - f₀ y := fun x y hx hy hxy ↦ by
    have haxy : a • e₀ + (x + y) ∉ K ∙ e₀ := add_smul_notMem_of_notMem hxy a
    have h1 := faureAux_add_of_notMem hV e he₀ (add_smul_notMem_of_notMem hx a) hy
      (by simpa only [add_assoc] using haxy)
    have h2 := faureAux_add_of_notMem hV e he₀ (add_smul_notMem_of_notMem hy a) hx
      (by simpa only [add_assoc, add_comm y x] using haxy)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_assoc, add_assoc, add_comm y x])
  by_cases huv : u + v ∉ K ∙ e₀
  · exact hstep u v hu hv huv
  · push Not at huv
    obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ u
    have hz_not : z ∉ K ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
    have huz_not : u + z ∉ K ∙ e₀ := fun h ↦ hz <| by
      have hz_eq : z = (u + z) - u := (add_sub_cancel_left u z).symm
      exact hz_eq ▸ Submodule.sub_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    have hzv_not : z + v ∉ K ∙ e₀ := fun h ↦ hz <| by
      have hz_eq : z = ((z + v) - (u + v)) + u := by abel
      exact hz_eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ h huv))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    exact (hstep u z hu hz_not huz_not).trans (hstep z v hz_not hv hzv_not)

private noncomputable def faureMap (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    (e₁ : V) (x : V) : V := by
  classical exact
    if hx : x ∈ K ∙ e₀ then
      faureAux e he₀ ((Submodule.mem_span_singleton.mp hx).choose • e₀ + e₁) - faureAux e he₀ e₁
    else faureAux e he₀ x

private lemma faureMap_of_notMem (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    (e₁ : V) {x : V} (hx : x ∉ K ∙ e₀) : faureMap e he₀ e₁ x = faureAux e he₀ x := by
  classical simp only [faureMap, hx, ↓reduceDIte]

private lemma faureMap_smul_e₀ (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    (e₁ : V) (a : K) :
    faureMap e he₀ e₁ (a • e₀) = faureAux e he₀ (a • e₀ + e₁) - faureAux e he₀ e₁ := by
  classical
  have hx : a • e₀ ∈ K ∙ e₀ := Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀)
  have ha : (Submodule.mem_span_singleton.mp hx).choose = a :=
    smul_left_injective K he₀ (Submodule.mem_span_singleton.mp hx).choose_spec
  simp only [faureMap, dite_eq_left hx, ha]

private lemma faureMap_e₀ (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) :
    faureMap e he₀ e₁ e₀ = faureW₀ e he₀ := by
  have h1 := faureMap_smul_e₀ e he₀ e₁ 1; rw [one_smul] at h1
  exact h1.trans (faureAux_add_e₀ hV e he₀ he₁)

private lemma faureMap_add_smul_e₀_notMem (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) (a : K) {v : V} (hv : v ∉ K ∙ e₀) :
    faureMap e he₀ e₁ (a • e₀ + v) = faureMap e he₀ e₁ (a • e₀) + faureMap e he₀ e₁ v := by
  rw [faureMap_of_notMem e he₀ e₁ (add_smul_notMem_of_notMem hv a),
    faureMap_of_notMem e he₀ e₁ hv, faureMap_smul_e₀,
    faureAux_add_smul_e₀_sub_eq hV e he₀ a he₁ hv]; abel

private lemma faureMap_add (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) (x y : V) :
    faureMap e he₀ e₁ (x + y) = faureMap e he₀ e₁ x + faureMap e he₀ e₁ y := by
  by_cases hx : x ∈ K ∙ e₀ <;> by_cases hy : y ∈ K ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← add_smul, faureMap_smul_e₀, faureMap_smul_e₀, faureMap_smul_e₀]
    have hbe1 : b • e₀ + e₁ ∉ K ∙ e₀ := add_smul_notMem_of_notMem he₁ b
    have h1 := faureMap_add_smul_e₀_notMem hV e he₀ he₁ a hbe1
    rw [faureMap_of_notMem e he₀ e₁ (add_smul_notMem_of_notMem hbe1 a),
      faureMap_of_notMem e he₀ e₁ hbe1, faureMap_smul_e₀] at h1
    have hab : (a + b) • e₀ + e₁ = a • e₀ + (b • e₀ + e₁) := by rw [add_smul, add_assoc]
    rw [hab, h1]; abel
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact faureMap_add_smul_e₀_notMem hV e he₀ he₁ a hy
  · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [add_comm, faureMap_add_smul_e₀_notMem hV e he₀ he₁ b hx, add_comm]
  · by_cases hxy : x + y ∈ K ∙ e₀
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
      have hnegx : -x ∉ K ∙ e₀ := fun h ↦ hx (by simpa using Submodule.neg_mem _ h)
      have h1 := faureMap_add_smul_e₀_notMem hV e he₀ he₁ a hnegx
      have ha_eq : a • e₀ + -x = y := by rw [ha]; abel
      rw [ha_eq, ha, faureMap_of_notMem e he₀ e₁ hnegx, faureAux_neg hV e he₀ hx,
        ← faureMap_of_notMem e he₀ e₁ hx] at h1
      calc faureMap e he₀ e₁ (x + y)
          = faureMap e he₀ e₁ (x + y) + -faureMap e he₀ e₁ x + faureMap e he₀ e₁ x := by abel
        _ = faureMap e he₀ e₁ x + faureMap e he₀ e₁ y := by rw [← h1, add_comm]
    · rw [faureMap_of_notMem e he₀ e₁ hxy, faureMap_of_notMem e he₀ e₁ hx,
        faureMap_of_notMem e he₀ e₁ hy]
      exact faureAux_add_of_notMem hV e he₀ hx hy hxy

private lemma faureMap_zero (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V)
    {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) : faureMap e he₀ e₁ 0 = 0 := by
  have h0 := faureMap_add hV e he₀ he₁ 0 0; rw [add_zero] at h0
  exact add_right_cancel (by simpa only [zero_add] using h0.symm)

private lemma faureMap_ne_zero_and_span (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) {v : V} (hv : v ≠ 0) :
    faureMap e he₀ e₁ v ≠ 0 ∧ K ∙ faureMap e he₀ e₁ v = e (K ∙ v) := by
  by_cases hv_mem : v ∈ K ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
    let f₀ := faureAux e he₀; let w₀ := faureW₀ e he₀
    obtain ⟨e₂, he₂⟩ := exists_notMem_span_two hV e₀ e₁
    have he₂_not : e₂ ∉ K ∙ e₀ := fun h ↦ he₂ (Submodule.mem_sup_left h)
    have hWli := linearIndependent_faureAux_three e he₀
      (linearIndependent_three_of_notMem he₀ he₁ he₂)
    have hfe_mem : ∀ {z : V} (hz : z ∉ K ∙ e₀),
        faureMap e he₀ e₁ (a • e₀) ∈ (K ∙ w₀) ⊔ (K ∙ f₀ z) := fun {z} hz ↦ by
      have hpre : K ∙ (a • e₀ + z) ≤ (K ∙ e₀) ⊔ (K ∙ z) := by
        simpa only [one_smul] using span_le_iff.mpr (smul_add_smul_mem_sup_span e₀ z a 1)
      have him := e.monotone hpre
      rw [← span_faureAux e he₀ (add_smul_notMem_of_notMem hz a), map_sup e,
        ← span_faureW₀ e he₀, ← span_faureAux e he₀ hz] at him
      rw [faureMap_smul_e₀, faureAux_add_smul_e₀_sub_eq hV e he₀ a he₁ hz]
      exact Submodule.sub_mem _ (him (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨c₁, d₁, h1eq⟩ := decomp_mem_sup_span (hfe_mem he₁)
    obtain ⟨c₂, d₂, h2eq⟩ := decomp_mem_sup_span (hfe_mem he₂_not)
    have hdiff : (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂ = 0 := by
      calc (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂
          = (c₁ • w₀ + d₁ • f₀ e₁) - (c₂ • w₀ + d₂ • f₀ e₂) := by
            simp only [sub_smul, neg_smul]; abel
        _ = 0 := sub_eq_zero.mpr (h1eq.trans h2eq.symm)
    have hfa_eq : faureMap e he₀ e₁ (a • e₀) = c₁ • w₀ := by
      rw [← h1eq, (linearIndependent_fin3_eq_zero hWli hdiff).2.1, zero_smul, add_zero]
    have hc1 : c₁ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hfa_eq
      have heq_f : f₀ (a • e₀ + e₁) = f₀ e₁ :=
        sub_eq_zero.mp (by simpa only [faureMap_smul_e₀] using hfa_eq)
      have hspan_eq : e (K ∙ (a • e₀ + e₁)) = e (K ∙ e₁) := by
        rw [← span_faureAux e he₀ (add_smul_notMem_of_notMem he₁ a), ← span_faureAux e he₀ he₁]
        simp only [f₀, heq_f]
      have hmem_e1 : a • e₀ + e₁ ∈ K ∙ e₁ :=
        e.injective hspan_eq ▸ Submodule.mem_span_singleton_self _
      have heq_ae : a • e₀ = (a • e₀ + e₁) - e₁ := (add_sub_cancel_right _ _).symm
      have hae0_mem : a • e₀ ∈ K ∙ e₁ :=
        heq_ae ▸ (K ∙ e₁).sub_mem hmem_e1 (Submodule.mem_span_singleton_self e₁)
      have hspan_e0 : K ∙ e₀ = K ∙ e₁ := (span_singleton_eq_of_mem hv
        (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀))).symm.trans
        (span_singleton_eq_of_mem hv hae0_mem)
      exact he₁ (hspan_e0 ▸ Submodule.mem_span_singleton_self e₁)
    refine ⟨hfa_eq ▸ smul_ne_zero hc1 (faureW₀_ne_zero e he₀), ?_⟩
    rw [hfa_eq,
      span_singleton_eq_of_mem (smul_ne_zero hc1 (faureW₀_ne_zero e he₀))
        (Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self w₀)),
      span_faureW₀ e he₀,
      span_singleton_eq_of_mem hv (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀))]
  · rw [faureMap_of_notMem e he₀ e₁ hv_mem]
    exact ⟨faureAux_ne_zero e he₀ hv_mem, span_faureAux e he₀ hv_mem⟩

private lemma exists_smul_eq_faureMap_smul (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) {v : V} (hv : v ≠ 0) (c : K) :
    ∃ r : K, faureMap e he₀ e₁ (c • v) = r • faureMap e he₀ e₁ v := by
  by_cases hc : c = 0
  · subst hc; exact ⟨0, by rw [zero_smul, zero_smul, faureMap_zero hV e he₀ he₁]⟩
  · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have hf1 := faureMap_ne_zero_and_span hV e he₀ he₁ hv
    have hf2 := faureMap_ne_zero_and_span hV e he₀ he₁ hcv
    have hspan_eq : K ∙ faureMap e he₀ e₁ (c • v) = K ∙ faureMap e he₀ e₁ v := by
      rw [hf2.2, hf1.2, span_singleton_eq_of_mem hcv
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v))]
    exact (Submodule.mem_span_singleton.mp
      (hspan_eq ▸ Submodule.mem_span_singleton_self _)).imp fun _ hr ↦ hr.symm

private noncomputable def faureScalar (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀)
    (c : K) : K := (exists_smul_eq_faureMap_smul hV e he₀ he₁ he₀ c).choose

private lemma faureMap_smul_eq (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀)
    (c : K) (v : V) :
    faureMap e he₀ e₁ (c • v) = faureScalar hV e he₀ he₁ c • faureMap e he₀ e₁ v := by
  let r₀ := faureScalar hV e he₀ he₁ c; let f := faureMap e he₀ e₁
  have hr₀ : f (c • e₀) = r₀ • f e₀ := (exists_smul_eq_faureMap_smul hV e he₀ he₁ he₀ c).choose_spec
  have hindep_eq : ∀ {u w : V} (hu : u ≠ 0) (hw : w ≠ 0), K ∙ u ≠ K ∙ w →
      ∀ (ru rw : K), f (c • u) = ru • f u → f (c • w) = rw • f w → ru = rw := by
    intro u w hu hw huw ru rw hru hrw
    have huw0 : u + w ≠ 0 := fun h ↦ huw (span_singleton_eq_of_mem hu <| by
      have hu_eq : u = (-1 : K) • w := by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h
      exact hu_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
    obtain ⟨ruw, hruw⟩ := exists_smul_eq_faureMap_smul hV e he₀ he₁ huw0 c
    have hfu := faureMap_ne_zero_and_span hV e he₀ he₁ hu
    have hfw := faureMap_ne_zero_and_span hV e he₀ he₁ hw
    have hli : LinearIndependent K ![f u, f w] := linearIndependent_two_of_span_ne hfu.1 hfw.1
      fun h ↦ huw (e.injective (hfu.2.symm.trans (h.trans hfw.2)))
    have hsum : ruw • (f u + f w) = ru • f u + rw • f w := by
      rw [← faureMap_add hV e he₀ he₁ u w, ← hruw, smul_add,
        faureMap_add hV e he₀ he₁ (c • u) (c • w)]
      exact congrArg₂ (· + ·) hru hrw
    have hcomb : (ruw - ru) • f u + (ruw - rw) • f w = 0 := by
      calc (ruw - ru) • f u + (ruw - rw) • f w
          = ruw • (f u + f w) - (ru • f u + rw • f w) := by simp only [sub_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hsum
    have h0 := Fintype.linearIndependent_iff.mp hli ![ruw - ru, ruw - rw]
      (by rw [Fin.sum_univ_two]; exact hcomb)
    exact (sub_eq_zero.mp (h0 0)).symm.trans (sub_eq_zero.mp (h0 1))
  by_cases hv : v = 0
  · subst hv; rw [smul_zero, faureMap_zero hV e he₀ he₁, smul_zero]
  · obtain ⟨r, hr⟩ := exists_smul_eq_faureMap_smul hV e he₀ he₁ hv c
    by_cases hv_mem : v ∈ K ∙ e₀
    · have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
      obtain ⟨r₁, hr₁⟩ := exists_smul_eq_faureMap_smul hV e he₀ he₁ he10 c
      have hne01 : K ∙ e₀ ≠ K ∙ e₁ := fun h ↦ he₁ (h ▸ Submodule.mem_span_singleton_self e₁)
      have hne1v : K ∙ e₁ ≠ K ∙ v := fun h ↦ he₁ <| by
        rw [← span_singleton_eq_of_mem hv hv_mem, ← h]; exact Submodule.mem_span_singleton_self e₁
      rw [hr, (hindep_eq he10 hv hne1v r₁ r hr₁ hr).symm.trans
        (hindep_eq he₀ he10 hne01 r₀ r₁ hr₀ hr₁).symm]
    · have hne0v : K ∙ e₀ ≠ K ∙ v := fun h ↦ hv_mem (h ▸ Submodule.mem_span_singleton_self v)
      rw [hr, (hindep_eq he₀ hv hne0v r₀ r hr₀ hr).symm]

private noncomputable def faureRingHom (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) : K →+* K where
  toFun := faureScalar hV e he₀ he₁
  map_one' := by
    have hsm := faureMap_smul_eq hV e he₀ he₁ 1 e₀; rw [one_smul, faureMap_e₀ hV e he₀ he₁] at hsm
    exact smul_left_injective K (faureW₀_ne_zero e he₀) (hsm.symm.trans (one_smul K _).symm)
  map_mul' a b := by
    have h1 := faureMap_smul_eq hV e he₀ he₁ (a * b) e₀
    rw [mul_smul, faureMap_smul_eq hV e he₀ he₁ a (b • e₀),
      faureMap_smul_eq hV e he₀ he₁ b e₀, smul_smul, faureMap_e₀ hV e he₀ he₁] at h1
    exact smul_left_injective K (faureW₀_ne_zero e he₀) h1.symm
  map_zero' := by
    have hsm := faureMap_smul_eq hV e he₀ he₁ 0 e₀
    rw [zero_smul, faureMap_zero hV e he₀ he₁, faureMap_e₀ hV e he₀ he₁] at hsm
    exact smul_left_injective K (faureW₀_ne_zero e he₀) (hsm.symm.trans (zero_smul K _).symm)
  map_add' a b := by
    have h1 := faureMap_smul_eq hV e he₀ he₁ (a + b) e₀
    rw [add_smul, faureMap_add hV e he₀ he₁ (a • e₀) (b • e₀),
      faureMap_smul_eq hV e he₀ he₁ a e₀, faureMap_smul_eq hV e he₀ he₁ b e₀,
      ← add_smul, faureMap_e₀ hV e he₀ he₁] at h1
    exact smul_left_injective K (faureW₀_ne_zero e he₀) h1.symm

private lemma faureRingHom_surjective (hV : 3 ≤ Module.rank K V)
    (e : Submodule K V ≃o Submodule K V) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) : Function.Surjective (faureRingHom hV e he₀ he₁) := by
  let σ := faureRingHom hV e he₀ he₁; let f := faureMap e he₀ e₁
  intro d; by_cases hd : d = 0
  · exact ⟨0, hd ▸ σ.map_zero⟩
  · have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
    have hfe₀ := faureMap_ne_zero_and_span hV e he₀ he₁ he₀
    have hfe₁ := faureMap_ne_zero_and_span hV e he₀ he₁ he10
    have hliW : LinearIndependent K ![f e₀, f e₁] :=
      linearIndependent_two_of_span_ne hfe₀.1 hfe₁.1 fun h ↦ he₁
        (e.injective (hfe₀.2.symm.trans (h.trans hfe₁.2)) ▸ Submodule.mem_span_singleton_self e₁)
    have hw_ne : f e₀ + d • f e₁ ≠ 0 := fun h ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp hliW ![1, d] (by
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
        exact h) 0
    obtain ⟨u, hu0, hspan_u⟩ := exists_ne_zero_span_eq e.symm hw_ne
    have he_u : e (K ∙ u) = K ∙ (f e₀ + d • f e₁) := by simpa using congrArg e hspan_u.symm
    have hw_le : K ∙ (f e₀ + d • f e₁) ≤ e ((K ∙ e₀) ⊔ (K ∙ e₁)) := by
      rw [map_sup e, ← hfe₀.2, ← hfe₁.2]
      exact span_le_iff.mpr (by simpa only [one_smul] using
        smul_add_smul_mem_sup_span (f e₀) (f e₁) 1 d)
    obtain ⟨a, b, hu_eq⟩ := decomp_mem_sup_span
      ((e.le_iff_le.mp (he_u.symm ▸ hw_le)) (Submodule.mem_span_singleton_self u))
    have hfu : f u = σ a • f e₀ + σ b • f e₁ := by
      change faureMap e he₀ e₁ u = _; rw [← hu_eq, faureMap_add hV e he₀ he₁]
      exact congrArg₂ (· + ·) (faureMap_smul_eq hV e he₀ he₁ a e₀)
        (faureMap_smul_eq hV e he₀ he₁ b e₁)
    have hfu_prop := faureMap_ne_zero_and_span hV e he₀ he₁ hu0
    have hfu_mem : f u ∈ K ∙ (f e₀ + d • f e₁) := by
      rw [← he_u, ← hfu_prop.2]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfu_mem
    have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hfu_prop.1 hc.symm
    have hcomb : (σ a - c) • f e₀ + (σ b - c * d) • f e₁ = 0 := by
      have heq : σ a • f e₀ + σ b • f e₁ = c • (f e₀ + d • f e₁) := by rw [← hfu, hc.symm]
      rw [smul_add, smul_smul] at heq
      calc (σ a - c) • f e₀ + (σ b - c * d) • f e₁
          = (σ a • f e₀ + σ b • f e₁) - (c • f e₀ + (c * d) • f e₁) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have hc_coeff := Fintype.linearIndependent_iff.mp hliW ![σ a - c, σ b - c * d]
      (by rw [Fin.sum_univ_two]; exact hcomb)
    have hca : σ a = c := sub_eq_zero.mp (hc_coeff 0)
    have hcb : σ b = c * d := sub_eq_zero.mp (hc_coeff 1)
    have ha_ne : a ≠ 0 := by rintro rfl; rw [σ.map_zero] at hca; exact hc_ne hca.symm
    exact ⟨a⁻¹ * b, by rw [σ.map_mul, map_inv₀, hca, hcb, inv_mul_cancel_left₀ hc_ne]⟩

end ArtinFaureDivisionRing

/-- **Fundamental Theorem of Projective Geometry over Division Rings**: for any division ring `K`
and left `K`-module `V` with `3 ≤ Module.rank K V`, every lattice automorphism
`e : Submodule K V ≃o Submodule K V` is induced by a semilinear automorphism `f : SemilinearAut K V`
(`e = f.mapSubmodule`). -/
theorem exists_semilinearAut_of_submoduleOrderIso {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V) :
    ∃ f : SemilinearAut K V, e = f.mapSubmodule := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_three hV
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
  obtain ⟨e₁, he₁⟩ := exists_notMem_span_two hV e₀ 0
  have he₁' : e₁ ∉ K ∙ e₀ := fun h ↦ he₁ (Submodule.mem_sup_left h)
  let σ₀ := faureRingHom hV e he₀ he₁'
  have hσ_inj : Function.Injective σ₀ := fun x y hxy ↦ by
    by_contra hne; have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
    have h0 : σ₀ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact one_ne_zero (calc (1 : K) = σ₀ 1 := σ₀.map_one.symm
      _ = σ₀ ((x - y) * (x - y)⁻¹) := by rw [mul_inv_cancel₀ hd]
      _ = σ₀ (x - y) * σ₀ (x - y)⁻¹ := σ₀.map_mul _ _
      _ = 0 := by rw [h0, zero_mul])
  let σ : K ≃+* K := RingEquiv.ofBijective σ₀ ⟨hσ_inj, faureRingHom_surjective hV e he₀ he₁'⟩
  let fFun := faureMap e he₀ e₁
  have hf_add : ∀ x y : V, fFun (x + y) = fFun x + fFun y := faureMap_add hV e he₀ he₁'
  have hf_zero : fFun 0 = 0 := faureMap_zero hV e he₀ he₁'
  have hf_smul : ∀ (c : K) (x : V), fFun (c • x) = σ c • fFun x := fun c x ↦
    faureMap_smul_eq hV e he₀ he₁' c x
  let fTrans : SemilinearTrans K V := SemilinearTrans.mk' ⟨⟨fFun, hf_zero⟩, hf_add⟩ σ hf_smul
  have hf_inj : Function.Injective fTrans := fun x y hxy ↦ by
    simp only [fTrans, SemilinearTrans.mk'_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hxy
    have hneg : fFun (-y) = -fFun y := by
      have ha := hf_add y (-y); rw [add_neg_cancel, hf_zero] at ha
      exact eq_neg_of_add_eq_zero_right ha.symm
    have hsub : fFun (x - y) = 0 := by rw [sub_eq_add_neg, hf_add, hneg, hxy, add_neg_cancel]
    by_contra hne
    exact (faureMap_ne_zero_and_span hV e he₀ he₁' (sub_ne_zero.mpr hne)).1 hsub
  have hf_surj : Function.Surjective fTrans := fun w ↦ by
    by_cases hw : w = 0
    · refine ⟨0, ?_⟩
      simp only [fTrans, SemilinearTrans.mk'_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact hw.symm ▸ hf_zero
    · obtain ⟨u, hu0, hspan_u⟩ := exists_ne_zero_span_eq e.symm hw
      have he_u : e (K ∙ u) = K ∙ w := by simpa using congrArg e hspan_u.symm
      have hfu_prop := faureMap_ne_zero_and_span hV e he₀ he₁' hu0
      have hw_mem : w ∈ K ∙ fFun u := by
        rw [hfu_prop.2, he_u]; exact Submodule.mem_span_singleton_self w
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hw_mem
      obtain ⟨c, hc⟩ := σ.surjective d
      refine ⟨c • u, ?_⟩
      simp only [fTrans, SemilinearTrans.mk'_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hf_smul, hc, hd]
  have hbij : Function.Bijective fTrans := ⟨hf_inj, hf_surj⟩
  let f : SemilinearAut K V := SemilinearAut.ofBijective fTrans hbij
  have hf_eq : ∀ x : V, f x = fFun x := fun x ↦ by
    dsimp only [f]
    rw [SemilinearAut.ofBijective_apply fTrans hbij x]
    simp only [fTrans, SemilinearTrans.mk'_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hspan_all : ∀ x : V, e (K ∙ x) = K ∙ f x := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, f.map_zero, Submodule.span_zero_singleton, map_bot e]
    · rw [hf_eq x]
      exact (faureMap_ne_zero_and_span hV e he₀ he₁' hx).2.symm
  refine ⟨f, OrderIso.ext ?_⟩; ext W y
  calc y ∈ e W ↔ K ∙ y ≤ e W := span_le_iff.symm
    _ ↔ K ∙ f (f.symm y) ≤ e W := by rw [f.apply_symm_self]
    _ ↔ e (K ∙ f.symm y) ≤ e W := by rw [hspan_all]
    _ ↔ K ∙ f.symm y ≤ W := e.le_iff_le
    _ ↔ f.symm y ∈ W := span_le_iff
    _ ↔ f (f.symm y) ∈ f.mapSubmodule W := (f.apply_mem_mapSubmodule_iff W (f.symm y)).symm
    _ ↔ y ∈ f.mapSubmodule W := by rw [f.apply_symm_self]

/-- Every lattice automorphism of `Submodule K V` (`3 ≤ Module.rank K V`) is coordinatizable by a
semilinear automorphism. -/
theorem isAutCoordinatizable_of_rank_ge_three {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V) :
    IsAutCoordinatizable e :=
  exists_semilinearAut_of_submoduleOrderIso hV e

/-- Every lattice automorphism of `Submodule K V` (`3 ≤ Module.rank K V`) is coordinatizable by a
semilinear transformation. -/
theorem isCoordinatizable_of_rank_ge_three {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) (e : Submodule K V ≃o Submodule K V) :
    IsCoordinatizable e :=
  (isAutCoordinatizable_of_rank_ge_three hV e).isCoordinatizable

/-! ### Correspondence between $G$-lattices over $K$ and projective semilinear representations -/

/-- When `3 ≤ Module.rank K V`, every $G$-lattice action on `Submodule K V` is induced by a
semilinear projective representation of `G` on `V`. -/
theorem exists_semilinearProjectiveRep_of_rank_ge_three {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    ∃ ρ : SemilinearProjectiveRep G K V, ρ.submoduleLatticeAction = A := by
  have hV2 : 2 ≤ Module.rank K V := le_trans (by exact_mod_cast (by decide : 2 ≤ 3)) hV
  let ρFun : G → SemilinearAut K V := fun g ↦
    (exists_semilinearAut_of_submoduleOrderIso hV (A.toAutHom g)).choose
  have hρ : ∀ g : G, (ρFun g).mapSubmodule = A.toAutHom g := fun g ↦
    (exists_semilinearAut_of_submoduleOrderIso hV (A.toAutHom g)).choose_spec.symm
  have hfac : ∀ g h : G, ∃ α : Kˣ, ρFun g * ρFun h = α • ρFun (g * h) := fun g h ↦
    eq_units_smul_of_mapSubmodule_eq hV2 <| by
      rw [hρ (g * h), map_mul, SemilinearAut.mapSubmodule_mul, hρ g, hρ h]
  refine ⟨⟨ρFun, hfac⟩, GroupLatticeAction.ext fun g W ↦ ?_⟩
  rw [SemilinearProjectiveRep.submoduleLatticeAction_smul]
  change (ρFun g).mapSubmodule W = A.smul g W
  rw [hρ g, GroupLatticeAction.toAutHom_apply_apply]

/-- When `3 ≤ Module.rank K V`, every `GroupLatticeAction G (Submodule K V)` satisfies
`IsSemilinearProjectiveGLattice`. -/
theorem isSemilinearProjectiveGLattice_of_rank_ge_three {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    IsSemilinearProjectiveGLattice A := by
  rw [isSemilinearProjectiveGLattice_iff]
  exact exists_semilinearProjectiveRep_of_rank_ge_three hV A

/-- Normalized refinement: when `3 ≤ Module.rank K V`, every $G$-lattice action on `Submodule K V`
is induced by a normalized (`ρ 1 = 1`) semilinear projective representation. -/
theorem exists_normalized_semilinearProjectiveRep_of_rank_ge_three {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsNormalized ∧ ρ.submoduleLatticeAction = A := by
  obtain ⟨ρ₀, rfl⟩ := exists_semilinearProjectiveRep_of_rank_ge_three hV A
  exact ⟨ρ₀.normalize, ρ₀.normalize_isNormalized, ρ₀.submoduleLatticeAction_normalize⟩

/-- Coordinatized $G$-lattice lifting: given a $G$-lattice `(L, A)` order-isomorphic via
`e : L ≃o Submodule K V` to the submodule lattice of `V` (`3 ≤ Module.rank K V`), there exists a
normalized semilinear projective representation `ρ` whose submodule $G$-lattice action equals
`A.transfer e` and is $G$-lattice equivalent to `A`. -/
theorem exists_semilinearProjectiveRep_of_orderIso {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G L) (e : L ≃o Submodule K V) :
    ∃ ρ : SemilinearProjectiveRep G K V,
      ρ.IsNormalized ∧ ρ.submoduleLatticeAction = A.transfer e ∧
        Nonempty (GroupLatticeEquiv A ρ.submoduleLatticeAction) := by
  obtain ⟨ρ, hnorm, hact⟩ :=
    exists_normalized_semilinearProjectiveRep_of_rank_ge_three hV (A.transfer e)
  exact ⟨ρ, hnorm, hact, ⟨hact.symm ▸ A.transferEquiv e⟩⟩

/-- Abstract arguesian geomodular $G$-lattice lifting: every $G$-lattice `(L, A)` satisfying
`IsArguesianGeomodularLattice K V L` is $G$-lattice equivalent to `ρ.submoduleLatticeAction` for a
normalized semilinear projective representation `ρ : SemilinearProjectiveRep G K V`. -/
theorem exists_semilinearProjectiveRep_of_isArguesianGeomodularLattice {G K V L : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] [Lattice L]
    (hL : IsArguesianGeomodularLattice K V L) (A : GroupLatticeAction G L) :
    ∃ ρ : SemilinearProjectiveRep G K V,
      ρ.IsNormalized ∧ Nonempty (GroupLatticeEquiv A ρ.submoduleLatticeAction) := by
  rcases hL with ⟨hV, ⟨e⟩⟩
  obtain ⟨ρ, hnorm, _, heq⟩ := exists_semilinearProjectiveRep_of_orderIso hV A e
  exact ⟨ρ, hnorm, heq⟩

namespace SemilinearProjectiveRep

/-- When `2 ≤ Module.rank K V`, two semilinear projective representations induce the same
`GroupLatticeAction` on `Submodule K V` if and only if they are scalar-equivalent. -/
theorem submoduleLatticeAction_eq_iff_equiv {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 2 ≤ Module.rank K V)
    {ρ₁ ρ₂ : SemilinearProjectiveRep G K V} :
    ρ₁.submoduleLatticeAction = ρ₂.submoduleLatticeAction ↔ ρ₁.Equiv ρ₂ := by
  refine ⟨fun h ↦ ?_, submoduleLatticeAction_eq_of_equiv⟩
  have hmap : ∀ g : G, ∃ c : Kˣ, ρ₂ g = c • ρ₁ g := fun g ↦
    eq_units_smul_of_mapSubmodule_eq hV <| OrderIso.ext <| by
      ext W y
      have hW : ρ₁.submoduleLatticeAction.smul g W = ρ₂.submoduleLatticeAction.smul g W := by rw [h]
      simp only [SemilinearProjectiveRep.submoduleLatticeAction_smul] at hW
      exact SetLike.ext_iff.mp hW y
  rw [SemilinearProjectiveRep.equiv_iff]
  choose η hη using hmap; exact ⟨η, hη⟩

/-- Specialization of `submoduleLatticeAction_eq_iff_equiv` to `3 ≤ Module.rank K V`. -/
theorem submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {ρ₁ ρ₂ : SemilinearProjectiveRep G K V} :
    ρ₁.submoduleLatticeAction = ρ₂.submoduleLatticeAction ↔ ρ₁.Equiv ρ₂ :=
  submoduleLatticeAction_eq_iff_equiv (le_trans (by exact_mod_cast (by decide : 2 ≤ 3)) hV)

/-- Setoid of scalar equivalence (`SemilinearProjectiveRep.Equiv`) on projective semilinear
representations. -/
@[instance_reducible]
def equivSetoid (G K V : Type*) [Group G] [DivisionRing K] [AddCommGroup V] [Module K V] :
    Setoid (SemilinearProjectiveRep G K V) where
  r := SemilinearProjectiveRep.Equiv
  iseqv := ⟨SemilinearProjectiveRep.Equiv.refl, SemilinearProjectiveRep.Equiv.symm,
    SemilinearProjectiveRep.Equiv.trans⟩

@[simp, grind =] theorem equivSetoid_r_iff {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] {ρ₁ ρ₂ : SemilinearProjectiveRep G K V} :
    (equivSetoid G K V).r ρ₁ ρ₂ ↔ ρ₁.Equiv ρ₂ := (Iff.rfl)

end SemilinearProjectiveRep

/-- Canonical bijection between scalar-equivalence classes of semilinear projective representations
of `G` on `V` and $G$-lattice actions on `Submodule K V` when `3 ≤ Module.rank K V`. -/
noncomputable def repQuotientEquivGroupLatticeAction {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V) :
    Quotient (SemilinearProjectiveRep.equivSetoid G K V) ≃
      GroupLatticeAction G (Submodule K V) where
  toFun := Quotient.lift SemilinearProjectiveRep.submoduleLatticeAction
    fun _ _ ↦ SemilinearProjectiveRep.submoduleLatticeAction_eq_of_equiv
  invFun A := Quotient.mk (SemilinearProjectiveRep.equivSetoid G K V)
    (exists_semilinearProjectiveRep_of_rank_ge_three hV A).choose
  left_inv := by
    refine Quotient.ind fun ρ ↦ Quotient.sound ?_
    exact (SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three hV).mp
      (exists_semilinearProjectiveRep_of_rank_ge_three hV ρ.submoduleLatticeAction).choose_spec
  right_inv A := by exact (exists_semilinearProjectiveRep_of_rank_ge_three hV A).choose_spec

@[simp, grind =] theorem repQuotientEquivGroupLatticeAction_mk {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (ρ : SemilinearProjectiveRep G K V) :
    repQuotientEquivGroupLatticeAction hV
      (Quotient.mk (SemilinearProjectiveRep.equivSetoid G K V) ρ) =
      ρ.submoduleLatticeAction := by rfl

@[simp, grind =] theorem repQuotientEquivGroupLatticeAction_symm_submoduleLatticeAction
    {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]
    (hV : 3 ≤ Module.rank K V) (ρ : SemilinearProjectiveRep G K V) :
    (repQuotientEquivGroupLatticeAction hV).symm ρ.submoduleLatticeAction =
      Quotient.mk (SemilinearProjectiveRep.equivSetoid G K V) ρ := by
  exact (repQuotientEquivGroupLatticeAction hV).symm_apply_eq.mpr rfl

/-! ### Canonical coordinate-space benchmark -/

/-- For every division ring `K`, the left coordinate module `Fin 3 → K` satisfies
`3 ≤ Module.rank K (Fin 3 → K)`. -/
theorem three_le_rank_fin_three (K : Type*) [DivisionRing K] :
    3 ≤ Module.rank K (Fin 3 → K) := by
  change ((3 : ℕ) : Cardinal) ≤ Module.rank K (Fin 3 → K)
  exact Module.le_rank_iff.mpr ⟨Pi.basisFun K (Fin 3), (Pi.basisFun K (Fin 3)).linearIndependent⟩

/-- For every division ring `K`, `Submodule K (Fin 3 → K)` is an arguesian geomodular lattice. -/
theorem isArguesianGeomodularLattice_fin_three (K : Type*) [DivisionRing K] :
    IsArguesianGeomodularLattice K (Fin 3 → K) (Submodule K (Fin 3 → K)) :=
  isArguesianGeomodularLattice_submodule (three_le_rank_fin_three K)

end Papers.arxiv_2201_08764
