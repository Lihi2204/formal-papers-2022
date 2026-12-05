module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Seyed Fakhari, "Lower bounds for the
   depth of second power of edge ideals", arXiv:2202.12661v1, https://arxiv.org/abs/2202.12661.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.RingTheory.GradedResolution.MonomialDepth
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.Data.Set.Card

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import TauCeti.RingTheory.Depth.Basic

/-!
# Edge-Ideal Colons, Common-Neighbor Intersection Ideals, and Polarization Depth

This module formalizes the commutative-algebraic and monomial colon-ideal machinery underlying
S. A. Seyed Fakhari, *Lower bounds for the depth of second power of edge ideals*
(`arXiv:2202.12661v1`), in Lean with standard axioms over arbitrary universes `K : Type u`,
`W : Type v`:

1. **Variable renaming, multi-variable extension, and coordinate elimination of depth**:
   bijection invariance of `MvPolynomial.idealOfVars`-depth for quotients, ideals, and isomorphic
   graph edge ideals (`depth_quotient_map_rename_equiv`, `depth_ideal_map_rename_equiv`,
   `depth_quotient_edgeIdeal_of_iso`, `depth_edgeIdeal_of_iso`), multi-variable unused-variable
   extension (`depth_quotient_map_rename_compl`), multi-variable coordinate elimination
   (`depth_quotient_map_rename_compl_sup_coordVarIdeal`), and their combined subset form
   (`depth_quotient_map_rename_compl_sup_coordVarIdeal_of_subset`).
2. **Edge-ideal homogeneity, variable deletion, single-vertex colons, and colon sums**:
   squarefree/monomial/homogeneous properties of `G.edgeIdeal R` and its powers, variable-set and
   single-vertex addition (`edgeIdeal_sup_coordVarIdeal`, `edgeIdeal_sup_span_X`), single-vertex
   colon (`colon_edgeIdeal_X`), two-vertex colon sum (`colon_edgeIdeal_X_sup_colon_edgeIdeal_X`),
   and the resulting quotient-depth identities (`depth_quotient_colon_edgeIdeal_X`,
   `depth_quotient_colon_edgeIdeal_X_sup_of_adj`).
3. **Intersection of single-vertex colons**:
   the auxiliary graph `commonNeighborGraph G xi xj` on `(G.neighborSet xi ∩ G.neighborSet xj)ᶜ`
   and the colon-intersection decomposition `colon_edgeIdeal_X_inf_colon_edgeIdeal_X`, together
   with properness, nontriviality, and quotient/ideal depth reductions.
4. **Banerjee's quadratic colon formula for `I(H)^2 : (X u * X v)`**:
   the exact generator decomposition `colon_edgeIdeal_sq_mul_X`, square separation along common
   neighbors `colon_edgeIdeal_sq_mul_X_eq_sup_sq`, reduction to `commonNeighborGraph H u v` when
   `H.neighborSet u ∩ H.neighborSet v = ∅`, and properness/nonzero/homogeneity properties.
5. **Monomial polarization depth shift and the polarized colon graph**:
   one-step peeling depth shift (`depth_quotient_peelIdeal`), general polarization depth shift for
   quotients and nonzero proper monomial ideals (`depth_quotient_polarizeIdeal`,
   `depth_ideal_polarizeIdeal`), the quadratic colon bound `colonPolarBound`, the polarized graph
   `polarizedColonGraph`, the identification `polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal`, and
   the exact depth shift `+ ((G₀.neighborSet u ∩ G₀.neighborSet v).ncard : ℕ∞)`.

## Main declarations

* `Papers.arxiv_2202_12661.depth_quotient_map_rename_equiv`,
  `Papers.arxiv_2202_12661.depth_ideal_map_rename_equiv`,
  `Papers.arxiv_2202_12661.depth_quotient_edgeIdeal_of_iso`,
  `Papers.arxiv_2202_12661.depth_edgeIdeal_of_iso`,
  `Papers.arxiv_2202_12661.depth_quotient_map_rename_compl`,
  `Papers.arxiv_2202_12661.depth_quotient_map_rename_compl_sup_coordVarIdeal`,
  `Papers.arxiv_2202_12661.depth_quotient_map_rename_compl_sup_coordVarIdeal_of_subset`
* `Papers.arxiv_2202_12661.edgeIdeal_sup_coordVarIdeal`,
  `Papers.arxiv_2202_12661.edgeIdeal_sup_span_X`,
  `Papers.arxiv_2202_12661.colon_edgeIdeal_X`,
  `Papers.arxiv_2202_12661.colon_edgeIdeal_X_sup_colon_edgeIdeal_X`,
  `Papers.arxiv_2202_12661.depth_quotient_colon_edgeIdeal_X`,
  `Papers.arxiv_2202_12661.depth_quotient_colon_edgeIdeal_X_sup_of_adj`
* `Papers.arxiv_2202_12661.commonNeighborGraph`,
  `Papers.arxiv_2202_12661.colon_edgeIdeal_X_inf_colon_edgeIdeal_X`
* `Papers.arxiv_2202_12661.colon_edgeIdeal_sq_mul_X`,
  `Papers.arxiv_2202_12661.colon_edgeIdeal_sq_mul_X_of_neighborSet_inter_eq_empty`

## Source correspondence

Cites `main.tex` (`arXiv:2202.12661v1`):
*  (Lemma 3.2, lines 156–164):
  `commonNeighborGraph`, `colon_edgeIdeal_X_inf_colon_edgeIdeal_X`.
*  colon/sum decompositions and depth reductions (, ,
  lines 182–215): `colon_edgeIdeal_X`, `colon_edgeIdeal_X_sup_colon_edgeIdeal_X`,
  `depth_quotient_colon_edgeIdeal_X`, `depth_quotient_colon_edgeIdeal_X_sup_of_adj`.
*  quadratic colon formula (lines 250–259 and 286–295): `colon_edgeIdeal_sq_mul_X`,
  `colon_edgeIdeal_sq_mul_X_of_neighborSet_inter_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators DirectSum Pointwise

universe u v v₁ v₂ u₁ u₂

namespace Papers.arxiv_2202_12661

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Equivalence Transport, Multi-Variable Extension, and Coordinate Elimination -/

section DepthTransportAndElimination

/-- Transporting `Ideal.depth` across a ring isomorphism `e : A ≃+* B` and an `e`-semilinear
additive equivalence `φ : M ≃+ N`. -/
lemma depth_map_ringEquiv {A : Type u₁} {B : Type u₂} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (e : A ≃+* B) (I : Ideal A)
    {M : Type u₁} {N : Type u₂} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    [Module.Finite B N] (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = e a • φ m) :
    Ideal.depth I (ModuleCat.of A M) =
      Ideal.depth (I.map e.toRingHom) (ModuleCat.of B N) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  let _ : Module A N := Module.compHom N e.toRingHom
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Small.{u₂} A := small_of_injective e.injective
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  exact (Ideal.depth_eq_of_linearEquiv I φL).trans (Ideal.depth_restrictScalars_eq_map I)

private lemma map_idealOfVars_rename_equiv {R : Type*} {V₁ : Type*} {V₂ : Type*}
    [CommSemiring R] (e : V₁ ≃ V₂) :
    (MvPolynomial.idealOfVars V₁ R).map (MvPolynomial.rename e).toRingHom =
      MvPolynomial.idealOfVars V₂ R := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, MvPolynomial.idealOfVars]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨MvPolynomial.X (e.symm w), ⟨e.symm w, rfl⟩, by simp⟩

/-- Renaming variables along any map `f : V₁ → V₂` preserves homogeneity of ideals in
`MvPolynomial`. -/
theorem isHomogeneous_map_rename {R : Type*} {V₁ : Type*} {V₂ : Type*} [CommSemiring R]
    (f : V₁ → V₂) {I : Ideal (MvPolynomial V₁ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule V₁ R)) :
    (I.map (MvPolynomial.rename f).toRingHom).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule V₂ R) := by
  obtain ⟨S, rfl⟩ :=
    (Ideal.IsHomogeneous.iff_exists (MvPolynomial.homogeneousSubmodule V₁ R) I).mp hI
  rw [Ideal.map_span]
  refine Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule V₂ R) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := a.2
  refine ⟨d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr ?_⟩
  have hg : a.1.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d a.1).mp hd
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.homogeneousComponent_eq_self hg,
    MvPolynomial.rename_homogeneousComponent]
  exact MvPolynomial.homogeneousComponent_isHomogeneous d _

/-- Transporting a quotient module `MvPolynomial V₁ K ⧸ I` along any bijection `e : V₁ ≃ V₂`
preserves its `idealOfVars`-depth. -/
theorem depth_quotient_map_rename_equiv {K : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Field K] [Finite V₁] (e : V₁ ≃ V₂) (I : Ideal (MvPolynomial V₁ K)) :
    (MvPolynomial.idealOfVars V₂ K).depth
        (ModuleCat.of (MvPolynomial V₂ K)
          (MvPolynomial V₂ K ⧸ I.map (MvPolynomial.rename e).toRingHom)) =
      (MvPolynomial.idealOfVars V₁ K).depth
        (ModuleCat.of (MvPolynomial V₁ K) (MvPolynomial V₁ K ⧸ I)) := by
  have : Finite V₂ := Finite.of_equiv V₁ e
  let eR : MvPolynomial V₁ K ≃+* MvPolynomial V₂ K := (MvPolynomial.renameEquiv K e).toRingEquiv
  have heR : eR.toRingHom = (MvPolynomial.rename e).toRingHom := rfl
  let qEquiv := Ideal.quotientEquiv I (I.map eR.toRingHom) eR rfl
  rw [← map_idealOfVars_rename_equiv e, ← heR]
  symm
  refine depth_map_ringEquiv eR (MvPolynomial.idealOfVars V₁ K) qEquiv.toAddEquiv fun a m ↦ ?_
  change qEquiv (Ideal.Quotient.mk I a * m) = eR a • qEquiv m
  exact map_mul qEquiv (Ideal.Quotient.mk I a) m

/-- Transporting an ideal `I` as a module along any bijection `e : V₁ ≃ V₂` preserves its
`idealOfVars`-depth. -/
theorem depth_ideal_map_rename_equiv {K : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Field K] [Finite V₁] (e : V₁ ≃ V₂) (I : Ideal (MvPolynomial V₁ K)) :
    (MvPolynomial.idealOfVars V₂ K).depth
        (ModuleCat.of (MvPolynomial V₂ K) ↥(I.map (MvPolynomial.rename e).toRingHom)) =
      (MvPolynomial.idealOfVars V₁ K).depth
        (ModuleCat.of (MvPolynomial V₁ K) ↥I) := by
  have : Finite V₂ := Finite.of_equiv V₁ e
  let eR : MvPolynomial V₁ K ≃+* MvPolynomial V₂ K := (MvPolynomial.renameEquiv K e).toRingEquiv
  have heR : eR.toRingHom = (MvPolynomial.rename e).toRingHom := rfl
  let J : Ideal (MvPolynomial V₂ K) := I.map eR.toRingHom
  have hmem : ∀ x : MvPolynomial V₁ K, eR x ∈ J ↔ x ∈ I := fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨y, hyI, hyx⟩ := (Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective).mp hx
      exact eR.injective hyx ▸ hyI,
     fun hx ↦ Ideal.mem_map_of_mem eR.toRingHom hx⟩
  let φ : ↥I ≃+ ↥J :=
    { toFun := fun x ↦ ⟨eR x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨eR.symm y.1, (hmem (eR.symm y.1)).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (eR.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eR.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (eR.map_add x₁.1 x₂.1) }
  have : Module.Finite (MvPolynomial V₂ K) ↥J := Module.IsNoetherian.finite _ _
  rw [← map_idealOfVars_rename_equiv e, ← heR]
  symm
  refine depth_map_ringEquiv eR (MvPolynomial.idealOfVars V₁ K) φ fun a m ↦ ?_
  exact Subtype.ext (eR.map_mul a m.1)

/-- Isomorphic graphs on finite vertex types have edge rings of equal `idealOfVars`-depth. -/
theorem depth_quotient_edgeIdeal_of_iso {K : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Field K] [Finite V₁] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    (MvPolynomial.idealOfVars V₁ K).depth
        (ModuleCat.of (MvPolynomial V₁ K) (MvPolynomial V₁ K ⧸ G₁.edgeIdeal K)) =
      (MvPolynomial.idealOfVars V₂ K).depth
        (ModuleCat.of (MvPolynomial V₂ K) (MvPolynomial V₂ K ⧸ G₂.edgeIdeal K)) := by
  rw [← SimpleGraph.map_rename_edgeIdeal_of_iso K e]
  exact (depth_quotient_map_rename_equiv e.toEquiv (G₁.edgeIdeal K)).symm

/-- Isomorphic graphs on finite vertex types have edge ideals of equal `idealOfVars`-depth. -/
theorem depth_edgeIdeal_of_iso {K : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Field K] [Finite V₁] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    (MvPolynomial.idealOfVars V₁ K).depth
        (ModuleCat.of (MvPolynomial V₁ K) ↥(G₁.edgeIdeal K)) =
      (MvPolynomial.idealOfVars V₂ K).depth
        (ModuleCat.of (MvPolynomial V₂ K) ↥(G₂.edgeIdeal K)) := by
  rw [← SimpleGraph.map_rename_edgeIdeal_of_iso K e]
  exact (depth_ideal_map_rename_equiv e.toEquiv (G₁.edgeIdeal K)).symm

private def complPeelEquiv {W : Type*} {B : Set W} {w : W} (hw : w ∈ B) :
    ↥Bᶜ ≃ ↥(Subtype.val ⁻¹' B : Set {u : W // u ≠ w})ᶜ where
  toFun x := ⟨⟨x.1, fun hxw ↦ x.2 (hxw ▸ hw)⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma ncard_preimage_subtype_ne {W : Type*} {B : Set W} {w : W} (hw : w ∈ B) :
    (Subtype.val ⁻¹' B : Set {u : W // u ≠ w}).ncard = B.ncard - 1 := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' B : Set {u : W // u ≠ w}) = B \ {w} := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨u, huw⟩, huB, hux⟩ ↦ ⟨hux ▸ huB, hux ▸ huw⟩,
      fun ⟨hxB, hxw⟩ ↦ ⟨⟨x, hxw⟩, hxB, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_sdiff_singleton_of_mem hw]

private lemma map_coordVarIdeal_subtype_ne_sup_X {R W : Type*} [CommSemiring R]
    {B : Set W} {w : W} (hw : w ∈ B) :
    (MvPolynomial.coordVarIdeal R (Subtype.val ⁻¹' B : Set {u : W // u ≠ w})).map
        (MvPolynomial.rename (Subtype.val : {u : W // u ≠ w} → W)).toRingHom ⊔
      Ideal.span {MvPolynomial.X w} =
    MvPolynomial.coordVarIdeal R B := by
  have hmap : (MvPolynomial.coordVarIdeal R (Subtype.val ⁻¹' B : Set {u : W // u ≠ w})).map
      (MvPolynomial.rename (Subtype.val : {u : W // u ≠ w} → W)).toRingHom =
      MvPolynomial.coordVarIdeal R (B \ {w}) := by
    rw [MvPolynomial.coordVarIdeal_def, Ideal.map_span, MvPolynomial.coordVarIdeal_def]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨u, huw⟩, huB, rfl⟩, rfl⟩
      exact ⟨u, ⟨huB, huw⟩, by simp⟩
    · rintro ⟨u, ⟨huB, huw⟩, rfl⟩
      exact ⟨MvPolynomial.X ⟨u, huw⟩, ⟨⟨u, huw⟩, huB, rfl⟩, by simp⟩
  have hspan : Ideal.span ({MvPolynomial.X w} : Set (MvPolynomial W R)) =
      MvPolynomial.coordVarIdeal R {w} := by
    rw [MvPolynomial.coordVarIdeal_def, Set.image_singleton]
  rw [hmap, hspan, ← MvPolynomial.coordVarIdeal_union, Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hw)]

/-- **Multi-variable unused-variable depth extension.** Over a field `K` and finite variable type
`W`, extending a homogeneous ideal `I'` from `MvPolynomial ↥Bᶜ K` to `MvPolynomial W K` increases
the `idealOfVars`-depth of its quotient by `(B.ncard : ℕ∞)`. -/
theorem depth_quotient_map_rename_compl {K : Type u} {W : Type v} [Field K] [Finite W]
    (B : Set W) {I' : Ideal (MvPolynomial ↥Bᶜ K)}
    (hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K)) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸
            I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom)) =
      (MvPolynomial.idealOfVars ↥Bᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Bᶜ K) (MvPolynomial ↥Bᶜ K ⧸ I')) + (B.ncard : ℕ∞) := by
  suffices key : ∀ (n : ℕ) (W : Type v) [Finite W] (B : Set W)
      (I' : Ideal (MvPolynomial ↥Bᶜ K)),
      B.ncard = n → I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K) →
      (MvPolynomial.idealOfVars W K).depth
          (ModuleCat.of (MvPolynomial W K)
            (MvPolynomial W K ⧸
              I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom)) =
        (MvPolynomial.idealOfVars ↥Bᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Bᶜ K) (MvPolynomial ↥Bᶜ K ⧸ I')) + (n : ℕ∞) from
    key B.ncard W B I' rfl hI'
  intro n
  induction n with
  | zero =>
    intro W _ B I' hn _
    have hB : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hn
    subst hB
    let eUniv : ↥(∅ : Set W)ᶜ ≃ W :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Set.notMem_empty x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.cast_zero, add_zero]
    exact depth_quotient_map_rename_equiv eUniv I'
  | succ m ih =>
    intro W _ B I' hn hI'
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
    let W' := {u : W // u ≠ w}
    let B' : Set W' := Subtype.val ⁻¹' B
    let eB : ↥Bᶜ ≃ ↥B'ᶜ := complPeelEquiv hw
    let I'' : Ideal (MvPolynomial ↥B'ᶜ K) := I'.map (MvPolynomial.rename eB).toRingHom
    have hI'' : I''.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥B'ᶜ K) :=
      isHomogeneous_map_rename eB hI'
    let J' : Ideal (MvPolynomial W' K) :=
      I''.map (MvPolynomial.rename (Subtype.val : ↥B'ᶜ → W')).toRingHom
    have hJ' : J'.IsHomogeneous (MvPolynomial.homogeneousSubmodule W' K) :=
      isHomogeneous_map_rename Subtype.val hI''
    have hmap : J'.map (MvPolynomial.rename (Subtype.val : W' → W)).toRingHom =
        I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom := by
      dsimp [J', I'']
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun c ↦ by simp) fun x ↦ by simp [eB, complPeelEquiv]
    have hB'card : B'.ncard = m := by
      have h : B'.ncard = B.ncard - 1 := ncard_preimage_subtype_ne hw
      omega
    rw [← hmap, MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val w hJ',
      ih W' B' I'' hB'card hI'', depth_quotient_map_rename_equiv eB I', Nat.cast_succ, add_assoc]

/-- **Multi-variable coordinate elimination for depth.** Over a field `K` and finite variable type
`W`, extending a homogeneous ideal `I'` from `MvPolynomial ↥Bᶜ K` to `MvPolynomial W K` and
adjoining `MvPolynomial.coordVarIdeal K B` leaves the `idealOfVars`-depth of the quotient
unchanged. -/
theorem depth_quotient_map_rename_compl_sup_coordVarIdeal {K : Type u} {W : Type v}
    [Field K] [Finite W] (B : Set W) {I' : Ideal (MvPolynomial ↥Bᶜ K)}
    (hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K)) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸
            (I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom ⊔
              MvPolynomial.coordVarIdeal K B))) =
      (MvPolynomial.idealOfVars ↥Bᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Bᶜ K) (MvPolynomial ↥Bᶜ K ⧸ I')) := by
  suffices key : ∀ (n : ℕ) (W : Type v) [Finite W] (B : Set W)
      (I' : Ideal (MvPolynomial ↥Bᶜ K)),
      B.ncard = n → I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K) →
      (MvPolynomial.idealOfVars W K).depth
          (ModuleCat.of (MvPolynomial W K)
            (MvPolynomial W K ⧸
              (I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom ⊔
                MvPolynomial.coordVarIdeal K B))) =
        (MvPolynomial.idealOfVars ↥Bᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Bᶜ K) (MvPolynomial ↥Bᶜ K ⧸ I')) from
    key B.ncard W B I' rfl hI'
  intro n
  induction n with
  | zero =>
    intro W _ B I' hn _
    have hB : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hn
    subst hB
    let eUniv : ↥(∅ : Set W)ᶜ ≃ W :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Set.notMem_empty x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [MvPolynomial.coordVarIdeal_empty, sup_bot_eq]
    exact depth_quotient_map_rename_equiv eUniv I'
  | succ m ih =>
    intro W _ B I' hn hI'
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
    let W' := {u : W // u ≠ w}
    let B' : Set W' := Subtype.val ⁻¹' B
    let eB : ↥Bᶜ ≃ ↥B'ᶜ := complPeelEquiv hw
    let I'' : Ideal (MvPolynomial ↥B'ᶜ K) := I'.map (MvPolynomial.rename eB).toRingHom
    have hI'' : I''.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥B'ᶜ K) :=
      isHomogeneous_map_rename eB hI'
    let J' : Ideal (MvPolynomial W' K) :=
      I''.map (MvPolynomial.rename (Subtype.val : ↥B'ᶜ → W')).toRingHom
    have hJ' : J'.IsHomogeneous (MvPolynomial.homogeneousSubmodule W' K) :=
      isHomogeneous_map_rename Subtype.val hI''
    have hJ'sup : (J' ⊔ MvPolynomial.coordVarIdeal K B').IsHomogeneous
        (MvPolynomial.homogeneousSubmodule W' K) :=
      hJ'.sup (MvPolynomial.isSquarefreeMonomialIdeal_coordVarIdeal K B').isHomogeneous
    have hmapI : J'.map (MvPolynomial.rename (Subtype.val : W' → W)).toRingHom =
        I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom := by
      dsimp [J', I'']
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun c ↦ by simp) fun x ↦ by simp [eB, complPeelEquiv]
    have hmapSup :
        (J' ⊔ MvPolynomial.coordVarIdeal K B').map
            (MvPolynomial.rename (Subtype.val : W' → W)).toRingHom ⊔
          Ideal.span {MvPolynomial.X w} =
        I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom ⊔
          MvPolynomial.coordVarIdeal K B := by
      rw [Ideal.map_sup, sup_assoc, map_coordVarIdeal_subtype_ne_sup_X hw, hmapI]
    have hB'card : B'.ncard = m := by
      have h : B'.ncard = B.ncard - 1 := ncard_preimage_subtype_ne hw
      omega
    rw [← hmapSup, MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val_sup_X w hJ'sup,
      ih W' B' I'' hB'card hI'', depth_quotient_map_rename_equiv eB I']

/-- **Combined coordinate elimination and unused-variable extension.** Over `[Field K] [Finite W]`,
if `B ⊆ C` are subsets of `W` and `I'` is a homogeneous ideal of `MvPolynomial ↥Cᶜ K`, then
eliminating `B` while leaving `C \ B` unused shifts quotient depth by `((C \ B).ncard : ℕ∞)`. -/
theorem depth_quotient_map_rename_compl_sup_coordVarIdeal_of_subset {K : Type u} {W : Type v}
    [Field K] [Finite W] {B C : Set W} (hBC : B ⊆ C) {I' : Ideal (MvPolynomial ↥Cᶜ K)}
    (hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Cᶜ K)) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸
            (I'.map (MvPolynomial.rename (Subtype.val : ↥Cᶜ → W)).toRingHom ⊔
              MvPolynomial.coordVarIdeal K B))) =
      (MvPolynomial.idealOfVars ↥Cᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Cᶜ K) (MvPolynomial ↥Cᶜ K ⧸ I')) +
        ((C \ B).ncard : ℕ∞) := by
  let D : Set ↥Bᶜ := Subtype.val ⁻¹' C
  let eDC : ↥Cᶜ ≃ ↥Dᶜ :=
    { toFun := fun x ↦ ⟨⟨x.1, fun hxB ↦ x.2 (hBC hxB)⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let I'' : Ideal (MvPolynomial ↥Dᶜ K) := I'.map (MvPolynomial.rename eDC).toRingHom
  have hI'' : I''.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Dᶜ K) :=
    isHomogeneous_map_rename eDC hI'
  let J' : Ideal (MvPolynomial ↥Bᶜ K) :=
    I''.map (MvPolynomial.rename (Subtype.val : ↥Dᶜ → ↥Bᶜ)).toRingHom
  have hJ' : J'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K) :=
    isHomogeneous_map_rename Subtype.val hI''
  have hmap : J'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom =
      I'.map (MvPolynomial.rename (Subtype.val : ↥Cᶜ → W)).toRingHom := by
    dsimp [J', I'']
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun c ↦ by simp) fun x ↦ by simp [eDC]
  have hDcard : D.ncard = (C \ B).ncard := by
    have himg : (Subtype.val : ↥Bᶜ → W) '' D = C \ B := by
      ext w
      simp only [D, Set.mem_image, Set.mem_preimage, Set.mem_sdiff]
      exact ⟨fun ⟨⟨u, huB⟩, huC, huw⟩ ↦ ⟨huw ▸ huC, huw ▸ huB⟩,
        fun ⟨hwC, hwB⟩ ↦ ⟨⟨w, hwB⟩, hwC, rfl⟩⟩
    rw [← Set.ncard_image_of_injective D Subtype.val_injective, himg]
  rw [← hmap, depth_quotient_map_rename_compl_sup_coordVarIdeal B hJ',
    depth_quotient_map_rename_compl D hI'', depth_quotient_map_rename_equiv eDC I', hDcard]

end DepthTransportAndElimination

/-! ### 2. Edge-Ideal Homogeneity, Single-Vertex Colon, and Variable-Deletion Identities -/

section EdgeIdealColonAndDeletion

/-- Every graph edge ideal `G.edgeIdeal R` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) := by
  rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- Every graph edge ideal `G.edgeIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) :=
  (isSquarefreeMonomialIdeal_edgeIdeal R G).isMonomialIdeal

/-- Every graph edge ideal `G.edgeIdeal R` is homogeneous. -/
theorem isHomogeneous_edgeIdeal (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) :
    (G.edgeIdeal R).IsHomogeneous (MvPolynomial.homogeneousSubmodule W R) :=
  (isMonomialIdeal_edgeIdeal R G).isHomogeneous

/-- Every power `G.edgeIdeal R ^ n` of a graph edge ideal is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal_pow (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (n : ℕ) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R ^ n) :=
  (isMonomialIdeal_edgeIdeal R G).pow n

/-- Every power `G.edgeIdeal R ^ n` of a graph edge ideal is homogeneous. -/
theorem isHomogeneous_edgeIdeal_pow (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (n : ℕ) :
    (G.edgeIdeal R ^ n).IsHomogeneous (MvPolynomial.homogeneousSubmodule W R) :=
  (isMonomialIdeal_edgeIdeal_pow R G n).isHomogeneous

/-- Every graph edge ideal `G.edgeIdeal R` is contained in `MvPolynomial.idealOfVars W R`. -/
theorem edgeIdeal_le_idealOfVars (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) :
    G.edgeIdeal R ≤ MvPolynomial.idealOfVars W R := by
  rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
  rintro _ ⟨u, v, _, rfl⟩
  exact Ideal.mul_mem_right (MvPolynomial.X v) _ (Ideal.subset_span ⟨u, rfl⟩)

/-- Adjoining `coordVarIdeal R A` to `G.edgeIdeal R` replaces `G` by the induced subgraph on `Aᶜ`.
-/
theorem edgeIdeal_sup_coordVarIdeal (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (A : Set W) :
    G.edgeIdeal R ⊔ MvPolynomial.coordVarIdeal R A =
      Ideal.map (MvPolynomial.rename (Subtype.val : ↥Aᶜ → W)).toRingHom
          ((G.induce Aᶜ).edgeIdeal R) ⊔
        MvPolynomial.coordVarIdeal R A := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hadj, rfl⟩
    by_cases ha : a ∈ A
    · refine Ideal.mem_sup_right ?_
      rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
    · by_cases hb : b ∈ A
      · refine Ideal.mem_sup_right ?_
        rw [MvPolynomial.coordVarIdeal_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, hb, rfl⟩)
      · refine Ideal.mem_sup_left ?_
        have hmem : MvPolynomial.X (⟨a, ha⟩ : ↥Aᶜ) * MvPolynomial.X ⟨b, hb⟩ ∈
            (G.induce Aᶜ).edgeIdeal R :=
          (G.induce Aᶜ).mul_X_mem_edgeIdeal_of_adj R hadj
        simpa using Ideal.mem_map_of_mem
          (MvPolynomial.rename (Subtype.val : ↥Aᶜ → W)).toRingHom hmem
  · exact (SimpleGraph.map_rename_edgeIdeal_le R
      (SimpleGraph.Embedding.induce Aᶜ).toHom).trans le_sup_left

/-- **Single-vertex addition identity.** For any graph `G` and vertex `v : W`, adjoining `(X v)` to
`G.edgeIdeal R` equals extending `(G.induce {v}ᶜ).edgeIdeal R` and adjoining `coordVarIdeal R {v}`.
-/
theorem edgeIdeal_sup_span_X (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (v : W) :
    G.edgeIdeal R ⊔ Ideal.span {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (Subtype.val : ↥({v} : Set W)ᶜ → W)).toRingHom
          ((G.induce ({v} : Set W)ᶜ).edgeIdeal R) ⊔
        MvPolynomial.coordVarIdeal R {v} := by
  have hspan : Ideal.span ({MvPolynomial.X v} : Set (MvPolynomial W R)) =
      MvPolynomial.coordVarIdeal R {v} := by
    rw [MvPolynomial.coordVarIdeal_def, Set.image_singleton]
  rw [hspan]
  exact edgeIdeal_sup_coordVarIdeal R G {v}

private lemma isMonomialIdeal_map_rename {R V₁ V₂ : Type*} [CommSemiring R]
    (f : V₁ → V₂) {I : Ideal (MvPolynomial V₁ R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (I.map (MvPolynomial.rename f).toRingHom) := by
  rw [hI.eq_span_monomial, Ideal.map_span]
  have himg : ⇑(MvPolynomial.rename f).toRingHom ''
      ((fun m : V₁ →₀ ℕ ↦ MvPolynomial.monomial m (1 : R)) ''
        {m : V₁ →₀ ℕ | MvPolynomial.monomial m (1 : R) ∈ I}) =
      (fun n : V₂ →₀ ℕ ↦ MvPolynomial.monomial n (1 : R)) ''
        (Finsupp.mapDomain f '' {m : V₁ →₀ ℕ | MvPolynomial.monomial m (1 : R) ∈ I}) := by
    ext p
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m.mapDomain f, ⟨m, hm, rfl⟩, (MvPolynomial.rename_monomial f m (1 : R)).symm⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨MvPolynomial.monomial m 1, ⟨m, hm, rfl⟩, MvPolynomial.rename_monomial f m (1 : R)⟩
  rw [himg]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma mul_X_dvd_monomial_of_mem_support {R W : Type*} [CommSemiring R]
    {α : W →₀ ℕ} {a b : W} (hab : a ≠ b) (ha : a ∈ α.support) (hb : b ∈ α.support)
    {I : Ideal (MvPolynomial W R)} (hmem : MvPolynomial.X a * MvPolynomial.X b ∈ I) :
    MvPolynomial.monomial α (1 : R) ∈ I := by
  have hle : Finsupp.single a 1 + Finsupp.single b 1 ≤ α := fun w ↦ by
    rw [Finsupp.add_apply]
    by_cases hwa : w = a
    · subst hwa
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
    · rw [Finsupp.single_eq_of_ne hwa, zero_add]
      by_cases hwb : w = b
      · subst hwb; rw [Finsupp.single_eq_same]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
      · rw [Finsupp.single_eq_of_ne hwb]; exact Nat.zero_le _
  have hX : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : R) =
      MvPolynomial.X a * MvPolynomial.X b := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact MvPolynomial.monomial_one_mem_of_le hle (hX.symm ▸ hmem)

/-- **Single-vertex edge-ideal colon identity.** For any simple graph `G` and vertex `v : W`,
`(G.edgeIdeal R).colon {X v}` equals the sum of the extended edge ideal of
`G.induce (G.closedNeighborSet v)ᶜ` and `MvPolynomial.coordVarIdeal R (G.neighborSet v)`. -/
theorem colon_edgeIdeal_X (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (v : W) :
    (G.edgeIdeal R).colon {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (Subtype.val : ↥(G.closedNeighborSet v)ᶜ → W)).toRingHom
          ((G.induce (G.closedNeighborSet v)ᶜ).edgeIdeal R) ⊔
        MvPolynomial.coordVarIdeal R (G.neighborSet v) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hL_mon : MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R).colon {MvPolynomial.X v}) := by
    rw [show (MvPolynomial.X v : MvPolynomial W R) =
      MvPolynomial.monomial (Finsupp.single v 1) 1 from rfl]
    exact (isMonomialIdeal_edgeIdeal R G).isMonomialIdeal_colon_singleton_monomial _
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [hL_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul] at hα
    by_cases hN : ∃ w ∈ G.neighborSet v, α w ≠ 0
    · obtain ⟨w, hw, hαw⟩ := hN
      refine Ideal.mem_sup_right ?_
      rw [MvPolynomial.mem_coordVarIdeal_iff]
      intro m hm
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
      exact ⟨w, hw, hαw⟩
    · push Not at hN
      have hsupp : α + Finsupp.single v 1 ∈
          (MvPolynomial.monomial (α + Finsupp.single v 1) (1 : R)).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self _
      have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hα) _ hsupp
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot
      push Not at hnot
      obtain ⟨a, ha, b, hb, hab_ne, hadj⟩ := hnot
      have hmem_or : ∀ z : W, z ∈ ((α + Finsupp.single v 1).support : Set W) →
          z = v ∨ z ∈ α.support := fun z hz ↦ by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · right; rw [Finsupp.single_eq_of_ne hzv, add_zero] at hz
          exact Finsupp.mem_support_iff.mpr hz
      have ha_ne_v : a ≠ v := fun hav ↦ by
        subst hav
        rcases hmem_or b hb with rfl | hb'
        · exact hab_ne rfl
        · exact Finsupp.mem_support_iff.mp hb' (hN b hadj)
      have hb_ne_v : b ≠ v := fun hbv ↦ by
        subst hbv
        rcases hmem_or a ha with rfl | ha'
        · exact hab_ne rfl
        · exact Finsupp.mem_support_iff.mp ha' (hN a hadj.symm)
      have ha_supp : a ∈ α.support := (hmem_or a ha).resolve_left ha_ne_v
      have hb_supp : b ∈ α.support := (hmem_or b hb).resolve_left hb_ne_v
      have ha_compl : a ∈ (G.closedNeighborSet v)ᶜ := by
        rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet]
        rintro (rfl | hadj_va)
        · exact ha_ne_v rfl
        · exact Finsupp.mem_support_iff.mp ha_supp (hN a hadj_va)
      have hb_compl : b ∈ (G.closedNeighborSet v)ᶜ := by
        rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet]
        rintro (rfl | hadj_vb)
        · exact hb_ne_v rfl
        · exact Finsupp.mem_support_iff.mp hb_supp (hN b hadj_vb)
      refine Ideal.mem_sup_left (mul_X_dvd_monomial_of_mem_support hab_ne ha_supp hb_supp ?_)
      have hedg : MvPolynomial.X (⟨a, ha_compl⟩ : ↥(G.closedNeighborSet v)ᶜ) *
          MvPolynomial.X ⟨b, hb_compl⟩ ∈ (G.induce (G.closedNeighborSet v)ᶜ).edgeIdeal R :=
        (G.induce (G.closedNeighborSet v)ᶜ).mul_X_mem_edgeIdeal_of_adj R hadj
      simpa using Ideal.mem_map_of_mem
        (MvPolynomial.rename (Subtype.val : ↥(G.closedNeighborSet v)ᶜ → W)).toRingHom hedg
  · exact (SimpleGraph.map_rename_edgeIdeal_le R
      (SimpleGraph.Embedding.induce _).toHom).trans Ideal.le_colon
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact G.mul_X_mem_edgeIdeal_of_adj R hw

/-- Any edge of `G` disjoint from `G.neighborSet u ∪ G.neighborSet v` is automatically disjoint
from `G.closedNeighborSet u ∪ G.closedNeighborSet v`. -/
theorem map_rename_edgeIdeal_closedNeighborSet_union_compl (R : Type*) [CommSemiring R]
    {W : Type*} (G : SimpleGraph W) (u v : W) :
    Ideal.map
        (MvPolynomial.rename
          (Subtype.val : ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ → W)).toRingHom
        ((G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ).edgeIdeal R) =
      Ideal.map
        (MvPolynomial.rename
          (Subtype.val : ↥(G.neighborSet u ∪ G.neighborSet v)ᶜ → W)).toRingHom
        ((G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).edgeIdeal R) := by
  have hsub : G.neighborSet u ∪ G.neighborSet v ⊆
      G.closedNeighborSet u ∪ G.closedNeighborSet v :=
    Set.union_subset_union (G.neighborSet_subset_closedNeighborSet u)
      (G.neighborSet_subset_closedNeighborSet v)
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, b, hadj, rfl⟩, rfl⟩
    have ha' : a.1 ∈ (G.neighborSet u ∪ G.neighborSet v)ᶜ := fun h ↦ a.2 (hsub h)
    have hb' : b.1 ∈ (G.neighborSet u ∪ G.neighborSet v)ᶜ := fun h ↦ b.2 (hsub h)
    have hedg : MvPolynomial.X (⟨a.1, ha'⟩ : ↥(G.neighborSet u ∪ G.neighborSet v)ᶜ) *
        MvPolynomial.X ⟨b.1, hb'⟩ ∈
        (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).edgeIdeal R :=
      (G.induce _).mul_X_mem_edgeIdeal_of_adj R hadj
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename (Subtype.val : ↥(G.neighborSet u ∪ G.neighborSet v)ᶜ → W)).toRingHom
      hedg
  · rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj, rfl⟩, rfl⟩
    have hadjG : G.Adj a b := hadj
    have ha' : a ∈ (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ := by
      rintro ((rfl | hau') | (rfl | hav'))
      · exact hb (Or.inl hadjG)
      · exact ha (Or.inl hau')
      · exact hb (Or.inr hadjG)
      · exact ha (Or.inr hav')
    have hb' : b ∈ (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ := by
      rintro ((rfl | hbu') | (rfl | hbv'))
      · exact ha (Or.inl hadjG.symm)
      · exact hb (Or.inl hbu')
      · exact ha (Or.inr hadjG.symm)
      · exact hb (Or.inr hbv')
    have hedg : MvPolynomial.X (⟨a, ha'⟩ : ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ) *
        MvPolynomial.X ⟨b, hb'⟩ ∈
        (G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ).edgeIdeal R :=
      (G.induce _).mul_X_mem_edgeIdeal_of_adj R hadjG
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename
        (Subtype.val : ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ → W)).toRingHom hedg

/-- **Two-vertex colon sum identity.** For any graph `G` and vertices `u, v : W`,
`(G.edgeIdeal R).colon {X u} ⊔ (G.edgeIdeal R).colon {X v}` equals the extended edge ideal of
`G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ` plus
`MvPolynomial.coordVarIdeal R (G.neighborSet u ∪ G.neighborSet v)`. -/
theorem colon_edgeIdeal_X_sup_colon_edgeIdeal_X (R : Type*) [CommSemiring R] {W : Type*}
    (G : SimpleGraph W) (u v : W) :
    (G.edgeIdeal R).colon {MvPolynomial.X u} ⊔ (G.edgeIdeal R).colon {MvPolynomial.X v} =
      Ideal.map
          (MvPolynomial.rename
            (Subtype.val : ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ → W)).toRingHom
          ((G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ).edgeIdeal R) ⊔
        MvPolynomial.coordVarIdeal R (G.neighborSet u ∪ G.neighborSet v) := by
  rw [colon_edgeIdeal_X R G u, colon_edgeIdeal_X R G v]
  have hsub_one : ∀ x y : W,
      Ideal.map (MvPolynomial.rename (Subtype.val : ↥(G.closedNeighborSet x)ᶜ → W)).toRingHom
          ((G.induce (G.closedNeighborSet x)ᶜ).edgeIdeal R) ≤
        Ideal.map
            (MvPolynomial.rename
              (Subtype.val : ↥(G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ → W)).toRingHom
            ((G.induce (G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ).edgeIdeal R) ⊔
          MvPolynomial.coordVarIdeal R (G.neighborSet x ∪ G.neighborSet y) := fun x y ↦ by
    rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj, rfl⟩, rfl⟩
    have hadjG : G.Adj a b := hadj
    simp only [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      MvPolynomial.rename_X]
    by_cases hay : a ∈ G.neighborSet y
    · refine Ideal.mem_sup_right ?_
      rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span ⟨a, (Or.inr hay : a ∈ G.neighborSet x ∪ G.neighborSet y), rfl⟩)
    · by_cases hby : b ∈ G.neighborSet y
      · refine Ideal.mem_sup_right ?_
        rw [MvPolynomial.coordVarIdeal_def]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨b, (Or.inr hby : b ∈ G.neighborSet x ∪ G.neighborSet y), rfl⟩)
      · have ha' : a ∈ (G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ := by
          rintro (hax | (rfl | hay'))
          · exact ha hax
          · exact hby hadjG
          · exact hay hay'
        have hb' : b ∈ (G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ := by
          rintro (hbx | (rfl | hby'))
          · exact hb hbx
          · exact hay hadjG.symm
          · exact hby hby'
        refine Ideal.mem_sup_left ?_
        have hedg :
            MvPolynomial.X (⟨a, ha'⟩ : ↥(G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ) *
              MvPolynomial.X ⟨b, hb'⟩ ∈
              (G.induce (G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ).edgeIdeal R :=
          (G.induce _).mul_X_mem_edgeIdeal_of_adj R hadjG
        simpa using Ideal.mem_map_of_mem
          (MvPolynomial.rename
            (Subtype.val : ↥(G.closedNeighborSet x ∪ G.closedNeighborSet y)ᶜ → W)).toRingHom hedg
  refine le_antisymm (sup_le (sup_le (hsub_one u v) ?_) (sup_le ?_ ?_)) (sup_le ?_ ?_)
  · exact (MvPolynomial.coordVarIdeal_mono R Set.subset_union_left).trans le_sup_right
  · rw [Set.union_comm (G.closedNeighborSet u), Set.union_comm (G.neighborSet u)]
    exact hsub_one v u
  · exact (MvPolynomial.coordVarIdeal_mono R Set.subset_union_right).trans le_sup_right
  · refine le_trans ?_ (le_sup_left.trans le_sup_left)
    rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, b, hadj, rfl⟩, rfl⟩
    have ha' : a.1 ∈ (G.closedNeighborSet u)ᶜ := fun h ↦ a.2 (Or.inl h)
    have hb' : b.1 ∈ (G.closedNeighborSet u)ᶜ := fun h ↦ b.2 (Or.inl h)
    have hedg : MvPolynomial.X (⟨a.1, ha'⟩ : ↥(G.closedNeighborSet u)ᶜ) *
        MvPolynomial.X ⟨b.1, hb'⟩ ∈ (G.induce (G.closedNeighborSet u)ᶜ).edgeIdeal R :=
      (G.induce _).mul_X_mem_edgeIdeal_of_adj R hadj
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename (Subtype.val : ↥(G.closedNeighborSet u)ᶜ → W)).toRingHom hedg
  · rw [MvPolynomial.coordVarIdeal_union]
    exact sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)

/-- When `G.Adj u v`, `G.neighborSet u ∪ G.neighborSet v` equals
`G.closedNeighborSet u ∪ G.closedNeighborSet v`. -/
theorem neighborSet_union_eq_closedNeighborSet_union_of_adj {W : Type*} {G : SimpleGraph W}
    {u v : W} (hadj : G.Adj u v) :
    G.neighborSet u ∪ G.neighborSet v = G.closedNeighborSet u ∪ G.closedNeighborSet v := by
  refine Set.Subset.antisymm (Set.union_subset_union
    (G.neighborSet_subset_closedNeighborSet u) (G.neighborSet_subset_closedNeighborSet v)) ?_
  rintro w ((rfl | hwu) | (rfl | hwv))
  · exact Or.inr hadj.symm
  · exact Or.inl hwu
  · exact Or.inl hadj
  · exact Or.inr hwv

/-- **Quotient depth of single-vertex addition.** Over `[Field K] [Finite W]`, the quotient depth
of `G.edgeIdeal K ⊔ Ideal.span {X v}` equals that of `(G.induce ({v} : Set W)ᶜ).edgeIdeal K`. -/
theorem depth_quotient_edgeIdeal_sup_span_X {K : Type u} {W : Type v} [Field K] [Finite W]
    (G : SimpleGraph W) (v : W) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸ (G.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X v}))) =
      (MvPolynomial.idealOfVars ↥({v} : Set W)ᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥({v} : Set W)ᶜ K)
          (MvPolynomial ↥({v} : Set W)ᶜ K ⧸ (G.induce ({v} : Set W)ᶜ).edgeIdeal K)) := by
  rw [edgeIdeal_sup_span_X K G v]
  exact depth_quotient_map_rename_compl_sup_coordVarIdeal {v}
    (isHomogeneous_edgeIdeal K (G.induce ({v} : Set W)ᶜ))

/-- **Quotient depth of a single-vertex edge-ideal colon.** Over `[Field K] [Finite W]`, the
quotient depth of `(G.edgeIdeal K).colon {X u}` equals the quotient depth of
`(G.induce (G.closedNeighborSet u)ᶜ).edgeIdeal K` plus `1` (accounting for the isolated variable
`X u`). -/
theorem depth_quotient_colon_edgeIdeal_X {K : Type u} {W : Type v} [Field K] [Finite W]
    (G : SimpleGraph W) (u : W) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸ (G.edgeIdeal K).colon {MvPolynomial.X u})) =
      (MvPolynomial.idealOfVars ↥(G.closedNeighborSet u)ᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥(G.closedNeighborSet u)ᶜ K)
          (MvPolynomial ↥(G.closedNeighborSet u)ᶜ K ⧸
            (G.induce (G.closedNeighborSet u)ᶜ).edgeIdeal K)) + 1 := by
  have hdiff : G.closedNeighborSet u \ G.neighborSet u = {u} := by
    ext w
    simp only [Set.mem_sdiff, SimpleGraph.mem_closedNeighborSet, SimpleGraph.mem_neighborSet,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨Or.inl h, h ▸ G.loopless.irrefl u⟩⟩
  rw [colon_edgeIdeal_X K G u,
    depth_quotient_map_rename_compl_sup_coordVarIdeal_of_subset
      (G.neighborSet_subset_closedNeighborSet u)
      (isHomogeneous_edgeIdeal K (G.induce (G.closedNeighborSet u)ᶜ)),
    hdiff, Set.ncard_singleton, Nat.cast_one]

/-- **Quotient depth of a two-vertex colon sum along an edge.** Over `[Field K] [Finite W]`, when
`G.Adj u v`, the quotient depth of `(G.edgeIdeal K).colon {X u} ⊔ (G.edgeIdeal K).colon {X v}`
equals that of `(G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ).edgeIdeal K`. -/
theorem depth_quotient_colon_edgeIdeal_X_sup_of_adj {K : Type u} {W : Type v}
    [Field K] [Finite W] {G : SimpleGraph W} {u v : W} (hadj : G.Adj u v) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          (MvPolynomial W K ⧸
            ((G.edgeIdeal K).colon {MvPolynomial.X u} ⊔
              (G.edgeIdeal K).colon {MvPolynomial.X v}))) =
      (MvPolynomial.idealOfVars ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ K)
          (MvPolynomial ↥(G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ K ⧸
            (G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ).edgeIdeal K)) := by
  rw [colon_edgeIdeal_X_sup_colon_edgeIdeal_X K G u v,
    neighborSet_union_eq_closedNeighborSet_union_of_adj hadj]
  exact depth_quotient_map_rename_compl_sup_coordVarIdeal
    (G.closedNeighborSet u ∪ G.closedNeighborSet v)
    (isHomogeneous_edgeIdeal K (G.induce (G.closedNeighborSet u ∪ G.closedNeighborSet v)ᶜ))

end EdgeIdealColonAndDeletion

/-! ### 3. Common-Neighbor Graph and Intersection of Single-Vertex Colons -/

section CommonNeighborGraph

/-- The auxiliary graph `G'` on `↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ` obtained from
`G.induce (G.neighborSet xi ∩ G.neighborSet xj)ᶜ` by adding every complete-bipartite edge between
neighbors of `xi` outside `N_G(xi) ∩ N_G(xj)` and neighbors of `xj` outside `N_G(xi) ∩ N_G(xj)`. -/
def commonNeighborGraph {V : Type*} (G : SimpleGraph V) (xi xj : V) :
    SimpleGraph ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ where
  Adj u w :=
    (G.induce (G.neighborSet xi ∩ G.neighborSet xj)ᶜ).Adj u w ∨
      (u.1 ∈ G.neighborSet xi ∧ w.1 ∈ G.neighborSet xj) ∨
      (w.1 ∈ G.neighborSet xi ∧ u.1 ∈ G.neighborSet xj)
  symm := ⟨fun _ _ h ↦ by
    rcases h with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl hadj.symm
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl u.1 hadj
    · exact u.2 ⟨h1, h2⟩
    · exact u.2 ⟨h1, h2⟩⟩

/-- Definitional unfolding of `commonNeighborGraph`. -/
lemma commonNeighborGraph_def {V : Type*} (G : SimpleGraph V) (xi xj : V) :
    commonNeighborGraph G xi xj =
      { Adj := fun u w ↦
          (G.induce (G.neighborSet xi ∩ G.neighborSet xj)ᶜ).Adj u w ∨
            (u.1 ∈ G.neighborSet xi ∧ w.1 ∈ G.neighborSet xj) ∨
            (w.1 ∈ G.neighborSet xi ∧ u.1 ∈ G.neighborSet xj)
        symm := ⟨fun _ _ h ↦ by
          rcases h with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl hadj.symm
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.loopless.irrefl u.1 hadj
          · exact u.2 ⟨h1, h2⟩
          · exact u.2 ⟨h1, h2⟩⟩ } := rfl

/-- Adjacency characterization for `commonNeighborGraph G xi xj`. -/
@[simp, grind =]
lemma commonNeighborGraph_adj {V : Type*} (G : SimpleGraph V) (xi xj : V)
    (u w : ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ) :
    (commonNeighborGraph G xi xj).Adj u w ↔
      (G.induce (G.neighborSet xi ∩ G.neighborSet xj)ᶜ).Adj u w ∨
        (u.1 ∈ G.neighborSet xi ∧ w.1 ∈ G.neighborSet xj) ∨
        (w.1 ∈ G.neighborSet xi ∧ u.1 ∈ G.neighborSet xj) := Iff.rfl

/-- **Intersection of single-vertex edge-ideal colons.** For any simple graph `G` and vertices
`xi, xj`, the intersection `(G.edgeIdeal R).colon {X xi} ⊓ (G.edgeIdeal R).colon {X xj}` equals
the extended edge ideal of `commonNeighborGraph G xi xj` plus
`coordVarIdeal R (G.neighborSet xi ∩ G.neighborSet xj)`. -/
theorem colon_edgeIdeal_X_inf_colon_edgeIdeal_X (R : Type*) [CommSemiring R] {V : Type*}
    (G : SimpleGraph V) (xi xj : V) :
    (G.edgeIdeal R).colon {MvPolynomial.X xi} ⊓ (G.edgeIdeal R).colon {MvPolynomial.X xj} =
      Ideal.map
          (MvPolynomial.rename
            (Subtype.val : ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ → V)).toRingHom
          ((commonNeighborGraph G xi xj).edgeIdeal R) ⊔
        MvPolynomial.coordVarIdeal R (G.neighborSet xi ∩ G.neighborSet xj) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hcol_mon (x : V) : MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R).colon {MvPolynomial.X x}) :=
    by
      rw [show (MvPolynomial.X x : MvPolynomial V R) =
        MvPolynomial.monomial (Finsupp.single x 1) 1 from rfl]
      exact (isMonomialIdeal_edgeIdeal R G).isMonomialIdeal_colon_singleton_monomial _
  have hL_mon : MvPolynomial.IsMonomialIdeal
      ((G.edgeIdeal R).colon {MvPolynomial.X xi} ⊓ (G.edgeIdeal R).colon {MvPolynomial.X xj}) :=
    (hcol_mon xi).inf (hcol_mon xj)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [hL_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, ⟨hαi, hαj⟩, rfl⟩
    let L : Set V := G.neighborSet xi ∩ G.neighborSet xj
    by_cases hL : ∃ r ∈ L, α r ≠ 0
    · obtain ⟨r, hr, hαr⟩ := hL
      refine Ideal.mem_sup_right ?_
      rw [MvPolynomial.mem_coordVarIdeal_iff]
      intro m hm
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
      exact ⟨r, hr, hαr⟩
    · push Not at hL
      by_cases hI : MvPolynomial.monomial α (1 : R) ∈ G.edgeIdeal R
      · have hsupp : α ∈ (MvPolynomial.monomial α (1 : R)).support := by
          rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _
        have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hI) α hsupp
        rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot
        push Not at hnot
        obtain ⟨a, ha, b, hb, hab_ne, hadj_ab⟩ := hnot
        have haL : a ∈ Lᶜ := fun haL ↦ Finsupp.mem_support_iff.mp ha (hL a haL)
        have hbL : b ∈ Lᶜ := fun hbL ↦ Finsupp.mem_support_iff.mp hb (hL b hbL)
        refine Ideal.mem_sup_left (mul_X_dvd_monomial_of_mem_support hab_ne ha hb ?_)
        have hadj_c : (commonNeighborGraph G xi xj).Adj ⟨a, haL⟩ ⟨b, hbL⟩ := Or.inl hadj_ab
        have hedg : MvPolynomial.X (⟨a, haL⟩ : ↥Lᶜ) * MvPolynomial.X ⟨b, hbL⟩ ∈
            (commonNeighborGraph G xi xj).edgeIdeal R :=
          (commonNeighborGraph G xi xj).mul_X_mem_edgeIdeal_of_adj R hadj_c
        simpa using Ideal.mem_map_of_mem
          (MvPolynomial.rename (Subtype.val : ↥Lᶜ → V)).toRingHom hedg
      · have hdiv_of_colon (x : V) (hαx : MvPolynomial.monomial α (1 : R) ∈
            (G.edgeIdeal R).colon {MvPolynomial.X x}) :
            ∃ t ∈ G.neighborSet x, t ∈ α.support := by
          rw [colon_edgeIdeal_X R G x] at hαx
          have hex : MvPolynomial.monomial α (1 : R) ∈
              Ideal.map (MvPolynomial.rename
                (Subtype.val : ↥(G.closedNeighborSet x)ᶜ → V)).toRingHom
                ((G.induce (G.closedNeighborSet x)ᶜ).edgeIdeal R) ∨
              MvPolynomial.monomial α (1 : R) ∈
                MvPolynomial.coordVarIdeal R (G.neighborSet x) :=
            ((isMonomialIdeal_map_rename Subtype.val
              (isMonomialIdeal_edgeIdeal R _)).monomial_mem_sup_iff
              (MvPolynomial.isMonomialIdeal_coordVarIdeal R _)).mp hαx
          rcases hex with hleft | hright
          · exact False.elim (hI (SimpleGraph.map_rename_edgeIdeal_le R
              (SimpleGraph.Embedding.induce _).toHom hleft))
          · have hsupp : α ∈ (MvPolynomial.monomial α (1 : R)).support := by
              rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
              exact Finset.mem_singleton_self _
            obtain ⟨t, ht, hαt⟩ := (MvPolynomial.mem_coordVarIdeal_iff R).mp hright α hsupp
            exact ⟨t, ht, Finsupp.mem_support_iff.mpr hαt⟩
        obtain ⟨t, hti, ht_supp⟩ := hdiv_of_colon xi hαi
        obtain ⟨s, hsj, hs_supp⟩ := hdiv_of_colon xj hαj
        have htL : t ∈ Lᶜ := fun htL ↦ Finsupp.mem_support_iff.mp ht_supp (hL t htL)
        have hsL : s ∈ Lᶜ := fun hsL ↦ Finsupp.mem_support_iff.mp hs_supp (hL s hsL)
        have hts_ne : t ≠ s := fun hts ↦ htL ⟨hti, hts ▸ hsj⟩
        refine Ideal.mem_sup_left (mul_X_dvd_monomial_of_mem_support hts_ne ht_supp hs_supp ?_)
        have hadj_c : (commonNeighborGraph G xi xj).Adj ⟨t, htL⟩ ⟨s, hsL⟩ :=
          Or.inr (Or.inl ⟨hti, hsj⟩)
        have hedg : MvPolynomial.X (⟨t, htL⟩ : ↥Lᶜ) * MvPolynomial.X ⟨s, hsL⟩ ∈
            (commonNeighborGraph G xi xj).edgeIdeal R :=
          (commonNeighborGraph G xi xj).mul_X_mem_edgeIdeal_of_adj R hadj_c
        simpa using Ideal.mem_map_of_mem
          (MvPolynomial.rename (Subtype.val : ↥Lᶜ → V)).toRingHom hedg
  · rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨u, w, hadj', rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      MvPolynomial.rename_X, Submodule.mem_inf, Submodule.mem_colon_singleton, smul_eq_mul]
    rcases hadj' with hadj_ind | ⟨hu, hw⟩ | ⟨hw, hu⟩
    · have hmem : MvPolynomial.X u.1 * MvPolynomial.X w.1 ∈ G.edgeIdeal R :=
        G.mul_X_mem_edgeIdeal_of_adj R hadj_ind
      exact ⟨(G.edgeIdeal R).mul_mem_right _ hmem, (G.edgeIdeal R).mul_mem_right _ hmem⟩
    · refine ⟨?_, ?_⟩
      · have h1 : MvPolynomial.X u.1 * MvPolynomial.X xi ∈ G.edgeIdeal R :=
          G.mul_X_mem_edgeIdeal_of_adj R hu.symm
        have hr1 : (MvPolynomial.X u.1 : MvPolynomial V R) * MvPolynomial.X w.1 *
            MvPolynomial.X xi =
            MvPolynomial.X w.1 * (MvPolynomial.X u.1 * MvPolynomial.X xi) := by ring
        exact hr1 ▸ (G.edgeIdeal R).mul_mem_left _ h1
      · have h2 : MvPolynomial.X w.1 * MvPolynomial.X xj ∈ G.edgeIdeal R :=
          G.mul_X_mem_edgeIdeal_of_adj R hw.symm
        have hr2 : (MvPolynomial.X u.1 : MvPolynomial V R) * MvPolynomial.X w.1 *
            MvPolynomial.X xj =
            MvPolynomial.X u.1 * (MvPolynomial.X w.1 * MvPolynomial.X xj) := by ring
        exact hr2 ▸ (G.edgeIdeal R).mul_mem_left _ h2
    · refine ⟨?_, ?_⟩
      · have h1 : MvPolynomial.X w.1 * MvPolynomial.X xi ∈ G.edgeIdeal R :=
          G.mul_X_mem_edgeIdeal_of_adj R hw.symm
        have hr1 : (MvPolynomial.X u.1 : MvPolynomial V R) * MvPolynomial.X w.1 *
            MvPolynomial.X xi =
            MvPolynomial.X u.1 * (MvPolynomial.X w.1 * MvPolynomial.X xi) := by ring
        exact hr1 ▸ (G.edgeIdeal R).mul_mem_left _ h1
      · have h2 : MvPolynomial.X u.1 * MvPolynomial.X xj ∈ G.edgeIdeal R :=
          G.mul_X_mem_edgeIdeal_of_adj R hu.symm
        have hr2 : (MvPolynomial.X u.1 : MvPolynomial V R) * MvPolynomial.X w.1 *
            MvPolynomial.X xj =
            MvPolynomial.X w.1 * (MvPolynomial.X u.1 * MvPolynomial.X xj) := by ring
        exact hr2 ▸ (G.edgeIdeal R).mul_mem_left _ h2
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨r, ⟨hri, hrj⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_colon_singleton,
      Submodule.mem_colon_singleton, smul_eq_mul, smul_eq_mul]
    exact ⟨G.mul_X_mem_edgeIdeal_of_adj R hri.symm, G.mul_X_mem_edgeIdeal_of_adj R hrj.symm⟩

/-- **Quotient depth of the intersection of single-vertex colons.** Over `[Field K] [Finite V]`,
for any simple graph `G` and vertices `xi, xj`, the quotient depth of
`(G.edgeIdeal K).colon {X xi} ⊓ (G.edgeIdeal K).colon {X xj}` equals the quotient depth of
`(commonNeighborGraph G xi xj).edgeIdeal K`. -/
theorem depth_quotient_colon_edgeIdeal_X_inf {K : Type u} {V : Type v} [Field K] [Finite V]
    (G : SimpleGraph V) (xi xj : V) :
    (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          (MvPolynomial V K ⧸
            ((G.edgeIdeal K).colon {MvPolynomial.X xi} ⊓
              (G.edgeIdeal K).colon {MvPolynomial.X xj}))) =
      (MvPolynomial.idealOfVars ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ K)
          (MvPolynomial ↥(G.neighborSet xi ∩ G.neighborSet xj)ᶜ K ⧸
            (commonNeighborGraph G xi xj).edgeIdeal K)) := by
  rw [colon_edgeIdeal_X_inf_colon_edgeIdeal_X K G xi xj]
  exact depth_quotient_map_rename_compl_sup_coordVarIdeal
    (G.neighborSet xi ∩ G.neighborSet xj)
    (isHomogeneous_edgeIdeal K (commonNeighborGraph G xi xj))

end CommonNeighborGraph

/-! ### 4. Banerjee's Quadratic Colon Formula for `I(H)^2 : (X u * X v)` -/

section BanerjeeQuadraticColon

/-- **Banerjee's quadratic colon formula** for an edge `u v` of a simple graph `H`:
`(H.edgeIdeal R ^ 2).colon {X u * X v}` equals `H.edgeIdeal R` plus the ideal generated by all
products `X w₁ * X w₂` with `w₁ ∈ H.neighborSet u` and `w₂ ∈ H.neighborSet v`. -/
theorem colon_edgeIdeal_sq_mul_X (R : Type*) [CommSemiring R] {W : Type*}
    {H : SimpleGraph W} {u v : W} (hadj : H.Adj u v) :
    (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} =
      H.edgeIdeal R ⊔
        Ideal.span {p : MvPolynomial W R |
          ∃ w₁ ∈ H.neighborSet u, ∃ w₂ ∈ H.neighborSet v,
            p = MvPolynomial.X w₁ * MvPolynomial.X w₂} := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hsq : H.edgeIdeal R ^ 2 = H.edgeIdeal R * H.edgeIdeal R := sq (H.edgeIdeal R)
  have hmon_I : MvPolynomial.IsMonomialIdeal (H.edgeIdeal R) := isMonomialIdeal_edgeIdeal R H
  have hXuv : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial W R) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hcol_mon : MvPolynomial.IsMonomialIdeal
      ((H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v}) := by
    rw [hXuv]
    exact (isMonomialIdeal_edgeIdeal_pow R H 2).isMonomialIdeal_colon_singleton_monomial _
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [hcol_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul, hXuv,
      MvPolynomial.monomial_mul_monomial, one_mul, hsq,
      ← MvPolynomial.mem_monomialUpperSet_iff,
      hmon_I.mem_monomialUpperSet_mul_iff hmon_I] at hα
    obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ_le⟩ := hα
    have hex_edge : ∀ β ∈ MvPolynomial.monomialUpperSet (H.edgeIdeal R),
        ∃ a b : W, H.Adj a b ∧ Finsupp.single a 1 + Finsupp.single b 1 ≤ β := fun β hβ ↦ by
      rw [MvPolynomial.mem_monomialUpperSet_iff] at hβ
      have hsupp : β ∈ (MvPolynomial.monomial β (1 : R)).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self _
      have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hβ) β hsupp
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot; push Not at hnot
      obtain ⟨a, ha, b, hb, hab_ne, hadj_ab⟩ := hnot
      refine ⟨a, b, hadj_ab, fun w ↦ ?_⟩
      rw [Finsupp.add_apply]
      by_cases hwa : w = a
      · subst hwa; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab_ne, add_zero]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      · rw [Finsupp.single_eq_of_ne hwa, zero_add]
        by_cases hwb : w = b
        · subst hwb; rw [Finsupp.single_eq_same]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
        · rw [Finsupp.single_eq_of_ne hwb]; exact Nat.zero_le _
    obtain ⟨a₁, b₁, hadj₁, hle₁⟩ := hex_edge β₁ hβ₁
    obtain ⟨a₂, b₂, hadj₂, hle₂⟩ := hex_edge β₂ hβ₂
    let γ₁ : W →₀ ℕ := Finsupp.single a₁ 1 + Finsupp.single b₁ 1
    let γ₂ : W →₀ ℕ := Finsupp.single a₂ 1 + Finsupp.single b₂ 1
    let δuv : W →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    have hγ_le : γ₁ + γ₂ ≤ α + δuv := (add_le_add hle₁ hle₂).trans hβ_le
    by_cases hγ₁_le : γ₁ ≤ α
    · refine Ideal.mem_sup_left ?_
      have hm₁ : MvPolynomial.monomial γ₁ (1 : R) = MvPolynomial.X a₁ * MvPolynomial.X b₁ := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      exact MvPolynomial.monomial_one_mem_of_le hγ₁_le
        (hm₁.symm ▸ H.mul_X_mem_edgeIdeal_of_adj R hadj₁)
    · by_cases hγ₂_le : γ₂ ≤ α
      · refine Ideal.mem_sup_left ?_
        have hm₂ : MvPolynomial.monomial γ₂ (1 : R) = MvPolynomial.X a₂ * MvPolynomial.X b₂ := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        exact MvPolynomial.monomial_one_mem_of_le hγ₂_le
          (hm₂.symm ▸ H.mul_X_mem_edgeIdeal_of_adj R hadj₂)
      · have hnot_le_iff : ∀ {a b : W}, a ≠ b →
            ¬ (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 ≤ α) →
            Finsupp.single a (1 : ℕ) + Finsupp.single b 1 ≤ α + δuv →
            ((a = u ∨ a = v) ∧ α a = 0) ∨ ((b = u ∨ b = v) ∧ α b = 0) :=
          fun {a b} hab hnot_le hle_uv ↦ by
            let γab : W →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
            have hex_z : ∃ z : W, ¬ γab z ≤ α z := by
              by_contra hall; push Not at hall; exact hnot_le hall
            obtain ⟨z, hz⟩ := hex_z
            have hz_le : γab z ≤ (α + δuv) z := hle_uv z
            by_cases hza : z = a
            · subst hza
              have hval : γab z = 1 := by
                change Finsupp.single z 1 z + Finsupp.single b 1 z = 1
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero]
              rw [hval] at hz hz_le; have hαz : α z = 0 := by omega
              rw [Finsupp.add_apply, hαz, zero_add] at hz_le
              left; refine ⟨?_, hαz⟩; by_contra huv; push Not at huv
              change 1 ≤ Finsupp.single u 1 z + Finsupp.single v 1 z at hz_le
              rw [Finsupp.single_eq_of_ne huv.1, Finsupp.single_eq_of_ne huv.2, add_zero] at hz_le
              omega
            · by_cases hzb : z = b
              · subst hzb
                have hval : γab z = 1 := by
                  change Finsupp.single a 1 z + Finsupp.single z 1 z = 1
                  rw [Finsupp.single_eq_of_ne (Ne.symm hab), Finsupp.single_eq_same, zero_add]
                rw [hval] at hz hz_le; have hαz : α z = 0 := by omega
                rw [Finsupp.add_apply, hαz, zero_add] at hz_le
                right; refine ⟨?_, hαz⟩; by_contra huv; push Not at huv
                change 1 ≤ Finsupp.single u 1 z + Finsupp.single v 1 z at hz_le
                rw [Finsupp.single_eq_of_ne huv.1, Finsupp.single_eq_of_ne huv.2, add_zero] at hz_le
                omega
              · change ¬ (Finsupp.single a 1 z + Finsupp.single b 1 z ≤ α z) at hz
                rw [Finsupp.single_eq_of_ne hza, Finsupp.single_eq_of_ne hzb, add_zero] at hz; omega
        obtain ⟨x₁, w₁, hx₁w₁, hx₁_uv, hαx₁, hγ₁_eq⟩ :
            ∃ x₁ w₁ : W, H.Adj x₁ w₁ ∧ (x₁ = u ∨ x₁ = v) ∧ α x₁ = 0 ∧
              γ₁ = Finsupp.single x₁ 1 + Finsupp.single w₁ 1 := by
          rcases hnot_le_iff hadj₁.ne hγ₁_le (le_self_add.trans hγ_le) with ⟨huv, h0⟩ | ⟨huv, h0⟩
          · exact ⟨a₁, b₁, hadj₁, huv, h0, rfl⟩
          · exact ⟨b₁, a₁, hadj₁.symm, huv, h0, add_comm _ _⟩
        obtain ⟨x₂, w₂, hx₂w₂, hx₂_uv, _, hγ₂_eq⟩ :
            ∃ x₂ w₂ : W, H.Adj x₂ w₂ ∧ (x₂ = u ∨ x₂ = v) ∧ α x₂ = 0 ∧
              γ₂ = Finsupp.single x₂ 1 + Finsupp.single w₂ 1 := by
          rcases hnot_le_iff hadj₂.ne hγ₂_le (le_add_self.trans hγ_le) with ⟨huv, h0⟩ | ⟨huv, h0⟩
          · exact ⟨a₂, b₂, hadj₂, huv, h0, rfl⟩
          · exact ⟨b₂, a₂, hadj₂.symm, huv, h0, add_comm _ _⟩
        have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq ↦ by
          subst heq
          have hval : (γ₁ + γ₂) x₁ ≤ (α + δuv) x₁ := hγ_le x₁
          have hs1 : γ₁ x₁ = 1 := by
            rw [hγ₁_eq, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hx₁w₁.ne, add_zero]
          have hs2 : γ₂ x₁ = 1 := by
            rw [hγ₂_eq, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hx₂w₂.ne, add_zero]
          have huv_val : δuv x₁ = 1 := by
            change Finsupp.single u 1 x₁ + Finsupp.single v 1 x₁ = 1
            rcases hx₁_uv with rfl | rfl
            · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hadj.ne, add_zero]
            · rw [Finsupp.single_eq_of_ne hadj.ne.symm, Finsupp.single_eq_same, zero_add]
          rw [Finsupp.add_apply, hs1, hs2, Finsupp.add_apply, hαx₁, huv_val] at hval; omega
        have hw_le : Finsupp.single w₁ (1 : ℕ) + Finsupp.single w₂ 1 ≤ α := fun z ↦ by
          let γw : W →₀ ℕ := Finsupp.single w₁ 1 + Finsupp.single w₂ 1
          change γw z ≤ α z
          have hz : (γ₁ + γ₂) z ≤ (α + δuv) z := hγ_le z
          have hδ_eq : Finsupp.single x₁ (1 : ℕ) + Finsupp.single x₂ 1 = δuv := by
            dsimp [δuv]
            rcases hx₁_uv with rfl | rfl <;> rcases hx₂_uv with rfl | rfl
            · exact (hx₁_ne_x₂ rfl).elim
            · rfl
            · exact add_comm _ _
            · exact (hx₁_ne_x₂ rfl).elim
          have hγ_sum : γ₁ + γ₂ = γw + δuv := by
            dsimp [γw]; rw [hγ₁_eq, hγ₂_eq, ← hδ_eq]; ext t; simp only [Finsupp.add_apply]; omega
          rw [hγ_sum] at hz; simp only [Finsupp.add_apply, γw] at hz ⊢; omega
        refine Ideal.mem_sup_right ?_
        have hm_w : MvPolynomial.monomial (Finsupp.single w₁ 1 + Finsupp.single w₂ 1) (1 : R) =
            MvPolynomial.X w₁ * MvPolynomial.X w₂ := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rcases hx₁_uv with rfl | rfl <;> rcases hx₂_uv with rfl | rfl
        · exact (hx₁_ne_x₂ rfl).elim
        · exact MvPolynomial.monomial_one_mem_of_le hw_le
            (hm_w.symm ▸ Ideal.subset_span ⟨w₁, hx₁w₁, w₂, hx₂w₂, rfl⟩)
        · have hm_swap : (MvPolynomial.X w₁ : MvPolynomial W R) * MvPolynomial.X w₂ =
              MvPolynomial.X w₂ * MvPolynomial.X w₁ := mul_comm _ _
          exact MvPolynomial.monomial_one_mem_of_le hw_le
            (hm_w.symm ▸ hm_swap ▸ Ideal.subset_span ⟨w₂, hx₂w₂, w₁, hx₁w₁, rfl⟩)
        · exact (hx₁_ne_x₂ rfl).elim
  · intro f hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul, sq]
    exact Ideal.mul_mem_mul hf (H.mul_X_mem_edgeIdeal_of_adj R hadj)
  · rw [Ideal.span_le]
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, sq]
    have he1 : MvPolynomial.X u * MvPolynomial.X w₁ ∈ H.edgeIdeal R :=
      H.mul_X_mem_edgeIdeal_of_adj R hw₁
    have he2 : MvPolynomial.X v * MvPolynomial.X w₂ ∈ H.edgeIdeal R :=
      H.mul_X_mem_edgeIdeal_of_adj R hw₂
    have hrew : ((MvPolynomial.X w₁ : MvPolynomial W R) * MvPolynomial.X w₂) *
        (MvPolynomial.X u * MvPolynomial.X v) =
        (MvPolynomial.X u * MvPolynomial.X w₁) * (MvPolynomial.X v * MvPolynomial.X w₂) := by ring
    exact hrew ▸ Ideal.mul_mem_mul he1 he2

/-- Separation of distinct-neighbor quadratic terms and common-neighbor squares in Banerjee's
quadratic colon formula. -/
theorem colon_edgeIdeal_sq_mul_X_eq_sup_sq (R : Type*) [CommSemiring R] {W : Type*}
    {H : SimpleGraph W} {u v : W} (hadj : H.Adj u v) :
    (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} =
      H.edgeIdeal R ⊔
        Ideal.span {p : MvPolynomial W R |
          ∃ w₁ ∈ H.neighborSet u, ∃ w₂ ∈ H.neighborSet v, w₁ ≠ w₂ ∧
            p = MvPolynomial.X w₁ * MvPolynomial.X w₂} ⊔
        Ideal.span ((fun k : W ↦ (MvPolynomial.X k : MvPolynomial W R) ^ 2) ''
          (H.neighborSet u ∩ H.neighborSet v)) := by
  rw [colon_edgeIdeal_sq_mul_X R hadj, sup_assoc]; congr 1; rw [← Ideal.span_union]
  congr 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    by_cases hne : w₁ = w₂
    · subst hne; exact Or.inr ⟨w₁, ⟨hw₁, hw₂⟩, by ring⟩
    · exact Or.inl ⟨w₁, hw₁, w₂, hw₂, hne, rfl⟩
  · rintro (⟨w₁, hw₁, w₂, hw₂, _, rfl⟩ | ⟨k, ⟨hku, hkv⟩, rfl⟩)
    · exact ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    · exact ⟨k, hku, k, hkv, by ring⟩

/-- When `H.neighborSet u ∩ H.neighborSet v = ∅` and `H.Adj u v`, Banerjee's quadratic colon ideal
coincides with the extended edge ideal of `commonNeighborGraph H u v` (and is squarefree). -/
theorem colon_edgeIdeal_sq_mul_X_of_neighborSet_inter_eq_empty (R : Type*) [CommSemiring R]
    {W : Type*} {H : SimpleGraph W} {u v : W} (hadj : H.Adj u v)
    (hempty : H.neighborSet u ∩ H.neighborSet v = ∅) :
    (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} =
      Ideal.map
        (MvPolynomial.rename
          (Subtype.val : ↥(H.neighborSet u ∩ H.neighborSet v)ᶜ → W)).toRingHom
        ((commonNeighborGraph H u v).edgeIdeal R) := by
  have hmem_compl : ∀ w : W, w ∈ (H.neighborSet u ∩ H.neighborSet v)ᶜ := fun w hw ↦ by
    rw [hempty] at hw; exact hw
  rw [colon_edgeIdeal_sq_mul_X_eq_sup_sq R hadj]
  have hsq_bot : Ideal.span ((fun k : W ↦ (MvPolynomial.X k : MvPolynomial W R) ^ 2) ''
      (H.neighborSet u ∩ H.neighborSet v)) = ⊥ := by rw [hempty, Set.image_empty, Ideal.span_empty]
  rw [hsq_bot, sup_bot_eq]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]; rintro _ ⟨a, b, hadj_ab, rfl⟩
    have hadj_c : (commonNeighborGraph H u v).Adj ⟨a, hmem_compl a⟩ ⟨b, hmem_compl b⟩ :=
      Or.inl hadj_ab
    have hedg := (commonNeighborGraph H u v).mul_X_mem_edgeIdeal_of_adj R hadj_c
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename
        (Subtype.val : ↥(H.neighborSet u ∩ H.neighborSet v)ᶜ → W)).toRingHom hedg
  · rw [Ideal.span_le]; rintro _ ⟨w₁, hw₁, w₂, hw₂, _, rfl⟩
    have hadj_c : (commonNeighborGraph H u v).Adj ⟨w₁, hmem_compl w₁⟩ ⟨w₂, hmem_compl w₂⟩ :=
      Or.inr (Or.inl ⟨hw₁, hw₂⟩)
    have hedg := (commonNeighborGraph H u v).mul_X_mem_edgeIdeal_of_adj R hadj_c
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename
        (Subtype.val : ↥(H.neighborSet u ∩ H.neighborSet v)ᶜ → W)).toRingHom hedg
  · rw [SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, b, hadj', rfl⟩, rfl⟩
    rw [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      MvPolynomial.rename_X, MvPolynomial.rename_X]
    rcases hadj' with hadj_ind | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Ideal.mem_sup_left (H.mul_X_mem_edgeIdeal_of_adj R hadj_ind)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a.1, ha, b.1, hb,
        fun heq ↦ a.2 ⟨ha, heq ▸ hb⟩, rfl⟩)
    · have hcomm : (MvPolynomial.X a.1 : MvPolynomial W R) * MvPolynomial.X b.1 =
          MvPolynomial.X b.1 * MvPolynomial.X a.1 := mul_comm _ _
      rw [hcomm]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨b.1, hb, a.1, ha,
        fun heq ↦ b.2 ⟨hb, heq ▸ ha⟩, rfl⟩)

/-- For any graph `H` and vertices `u, v`, `(H.edgeIdeal R ^ 2).colon {X u * X v}` is a monomial
ideal. -/
theorem isMonomialIdeal_colon_edgeIdeal_sq_mul_X (R : Type*) [CommSemiring R] {W : Type*}
    (H : SimpleGraph W) (u v : W) :
    MvPolynomial.IsMonomialIdeal
      ((H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v}) := by
  have hXuv : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial W R) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hXuv]
  exact (isMonomialIdeal_edgeIdeal_pow R H 2).isMonomialIdeal_colon_singleton_monomial _

/-- For any graph `H` and vertices `u, v`, `(H.edgeIdeal R ^ 2).colon {X u * X v}` is homogeneous.
-/
theorem isHomogeneous_colon_edgeIdeal_sq_mul_X (R : Type*) [CommSemiring R] {W : Type*}
    (H : SimpleGraph W) (u v : W) :
    ((H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v}).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule W R) :=
  (isMonomialIdeal_colon_edgeIdeal_sq_mul_X R H u v).isHomogeneous

/-- Over `[CommSemiring R] [Nontrivial R]`, when `H.Adj u v`, the quadratic colon ideal
`(H.edgeIdeal R ^ 2).colon {X u * X v}` is nonzero (`≠ ⊥`) and proper (`≠ ⊤`). -/
theorem colon_edgeIdeal_sq_mul_X_ne_bot_and_ne_top (R : Type*) [CommSemiring R] [Nontrivial R]
    {W : Type*} {H : SimpleGraph W} {u v : W} (hadj : H.Adj u v) :
    (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} ≠ ⊥ ∧
      (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : MvPolynomial.X u * MvPolynomial.X v ∈
        (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} := by
      rw [colon_edgeIdeal_sq_mul_X R hadj]
      exact Ideal.mem_sup_left (H.mul_X_mem_edgeIdeal_of_adj R hadj)
    rw [hbot, Ideal.mem_bot] at hmem
    have hcoeff : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial W R).coeff
        (Finsupp.single u 1 + Finsupp.single v 1) = 1 := by
      classical
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    rw [hmem, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact zero_ne_one hcoeff
  · have hle : (H.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} ≤
        MvPolynomial.coordVarIdeal R (Set.univ : Set W) := by
      rw [MvPolynomial.coordVarIdeal_univ, colon_edgeIdeal_sq_mul_X R hadj]
      refine sup_le (edgeIdeal_le_idealOfVars R H) (Ideal.span_le.mpr ?_)
      rintro _ ⟨w₁, _, w₂, _, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨w₁, rfl⟩)
    have h1 : (1 : MvPolynomial W R) ∈ MvPolynomial.coordVarIdeal R (Set.univ : Set W) :=
      hle (htop.symm ▸ Submodule.mem_top)
    rw [MvPolynomial.mem_coordVarIdeal_iff] at h1
    classical
    have h0 : (0 : W →₀ ℕ) ∈ (1 : MvPolynomial W R).support := by
      rw [MvPolynomial.one_def, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self 0
    obtain ⟨i, _, hi⟩ := h1 0 h0
    exact hi rfl

end BanerjeeQuadraticColon

end Papers.arxiv_2202_12661

