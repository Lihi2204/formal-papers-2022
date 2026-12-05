module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.Modal.Defs
public import Papers.arxiv_2206_05509.Algebras
public import Papers.arxiv_2206_05509.CanonicalExtension

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Object-Level Stone Duality and Canonical Extensions of Modal Subordination Algebras

This module formalizes Stone spaces with two relations, object-level Stone duality for modal
subordination algebras, and the algebraic and relational canonical extensions of modal
subordination algebras (`arXiv:2206.05509v1`, Sections 2.2 and 2.3.3):

- **Closed relations, clopen modal relations, and birelational Stone spaces**:
  - `Rel.IsClosedRel` ($R[F]$ and $R^{-1}[F]$ closed for every closed $F \subseteq X$) and its
    equivalence on compact Hausdorff spaces with closedness of $R \subseteq X \times X$ in the
    product topology (`Rel.isClosedRel_iff_isClosed`).
  - `Rel.IsClopenModalRel` ($R'[x]$ closed for all $x \in X$ and $R'^{-1}[U]$ clopen for all
    clopen $U \subseteq X$), together with closedness of $R'$ in $X \times X$, closed-relation
    inheritance (`Rel.isClosedRel_of_isClopenModalRel`), openness of $R'^{-1}[G]$ for open $G$
    (`Rel.isOpen_preimage_of_isOpen`), and preservation of both closedness and openness by the
    universal box operator $\{w \mid R'[w] \subseteq S\}$ (`Rel.isClosed_box_of_isClosed`,
    `Rel.isOpen_box_of_isOpen`) on Stone spaces.
  - `IsBirelationalStoneSpace`: Stone spaces equipped with a closed relation $R$ and a clopen
    modal relation $R'$.
- **Object-level duality between modal subordination algebras and birelational Stone spaces**:
  - Dual Stone space `(StoneSpectrum B, subordRel B, modalRel B)` of a modal subordination algebra
    `B`, basic-set representation of subordination and modalities
    (`DualSpace.subord_iff_image_basicSet_subset`, `DualSpace.basicSet_dia`,
    `DualSpace.basicSet_box`), and the `IsBirelationalStoneSpace` instance.
  - Dual modal subordination algebra `(Clopens X, clopenSubord R, clopenDia R' _)` of a
    birelational Stone space `(X, R, R')` (`SubordinationAlgebra.isSubordination_clopenSubord`,
    `SubordinationAlgebra.isModalSubordinationAlgebra_clopens`).
  - Algebraic and spatial object-level round-trip equivalences along
    `StoneSpectrum.clopensOrderIso B` and `StoneSpectrum.evalHomeomorph X`.
- **Algebraic and relational canonical extensions of modal subordination algebras**:
  - `SubordinationAlgebra.squigPiExt`, `SubordinationAlgebra.piSubord`,
    `SubordinationAlgebra.sigmaDia`, and `SubordinationAlgebra.piDia` on any canonical extension
    `emb : BoundedLatticeHom B Bδ`, smoothness `sigmaDia emb = piDia emb`, complete join
    preservation of `sigmaDia` / `piDia`, complete join-reversing / meet-preserving properties of
    `squigPiExt` and `piSubord`, and faithful modal subordination extension along `emb`.
  - Relational canonical extension `(Set (StoneSpectrum B), circSubord B, circDia B)` on the
    underlying birelational Kripke frame of the dual Stone space, literal equality
    `piSubord (StoneSpectrum.setEmbedding B) = circSubord B` and
    `piDia (StoneSpectrum.setEmbedding B) = circDia B`, and the intertwining order isomorphism
    `CanExt.stoneSetOrderIso emb` completing the commuting duality-and-extension square.

## Main declarations

- `Rel.IsClosedRel`, `Rel.isClosedRel_iff_isClosed`, `Rel.IsClopenModalRel`,
  `Rel.isClosed_of_isClopenModalRel`, `Rel.isClosedRel_of_isClopenModalRel`,
  `Rel.isOpen_preimage_of_isOpen`, `Rel.isClosed_box_of_isClosed`,
  `Rel.isOpen_box_of_isOpen`, `IsBirelationalStoneSpace`
- `DualSpace.subordRel`, `DualSpace.modalRel`,
  `DualSpace.subord_iff_image_basicSet_subset`, `DualSpace.basicSet_dia`,
  `DualSpace.basicSet_box`, `DualSpace.instIsBirelationalStoneSpace`
- `SubordinationAlgebra.clopenSubord`, `SubordinationAlgebra.clopenDia`,
  `SubordinationAlgebra.isSubordination_clopenSubord`,
  `SubordinationAlgebra.isModalSubordinationAlgebra_clopens`
- `SubordinationAlgebra.subord_iff_clopenSubord`, `SubordinationAlgebra.clopensOrderIso_dia`,
  `DualSpace.evalPoint_mem_subordRel_iff`, `DualSpace.evalPoint_mem_modalRel_iff`,
  `DualSpace.evalHomeomorph_mem_subordRel_iff`,
  `DualSpace.evalHomeomorph_mem_modalRel_iff`
- `SubordinationAlgebra.squigPiExt`, `SubordinationAlgebra.piSubord`,
  `SubordinationAlgebra.sigmaDia`, `SubordinationAlgebra.piDia`,
  `SubordinationAlgebra.sigmaDia_eq_piDia`, `SubordinationAlgebra.sigmaDia_sSup`,
  `SubordinationAlgebra.squigPiExt_sSup_left`, `SubordinationAlgebra.squigPiExt_sInf_right`,
  `SubordinationAlgebra.isSubordination_piSubord`,
  `SubordinationAlgebra.isModalSubordinationAlgebra_canonicalExtension`
- `SubordinationAlgebra.circSubord`, `SubordinationAlgebra.circDia`,
  `SubordinationAlgebra.piSubord_setEmbedding_eq_circSubord`,
  `SubordinationAlgebra.piDia_setEmbedding_eq_circDia`,
  `SubordinationAlgebra.piSubord_stoneSetOrderIso_iff`,
  `SubordinationAlgebra.stoneSetOrderIso_circDia`,
  `SubordinationAlgebra.stoneSetOrderIso_coe_clopensOrderIso`

## Source correspondence

Corresponds to `arXiv:2206.05509v1` (`Modal_Subord_Algebra.tex`), Section 2.2 (lines 293–315) and
Section 2.3.3 (, lines 343–387):

- Definition 13 (, lines 293–300): `Rel.IsClosedRel`,
  `Rel.isClosedRel_iff_isClosed`, `Rel.IsClopenModalRel`,
  `Rel.isClosed_of_isClopenModalRel`, `Rel.isClosedRel_of_isClopenModalRel`,
  `Rel.isOpen_preimage_of_isOpen`, `Rel.isClosed_box_of_isClosed`,
  `Rel.isOpen_box_of_isOpen`, `IsBirelationalStoneSpace`.
- Dual spaces, dual algebras, and object-level duality (lines 301–315):
  `DualSpace.subordRel`, `DualSpace.modalRel`,
  `DualSpace.subord_iff_image_basicSet_subset`, `DualSpace.basicSet_dia`,
  `DualSpace.basicSet_box`, `DualSpace.instIsBirelationalStoneSpace`,
  `SubordinationAlgebra.clopenSubord`, `SubordinationAlgebra.clopenDia`,
  `SubordinationAlgebra.isSubordination_clopenSubord`,
  `SubordinationAlgebra.isModalSubordinationAlgebra_clopens`,
  `SubordinationAlgebra.subord_iff_clopenSubord`, `SubordinationAlgebra.clopensOrderIso_dia`,
  `DualSpace.evalPoint_mem_subordRel_iff`, `DualSpace.evalPoint_mem_modalRel_iff`,
  `DualSpace.evalHomeomorph_mem_subordRel_iff`,
  `DualSpace.evalHomeomorph_mem_modalRel_iff`.
- Smoothness and Proposition 16 (lines 345–358): `SubordinationAlgebra.squigPiExt`,
  `SubordinationAlgebra.piSubord`, `SubordinationAlgebra.sigmaDia`,
  `SubordinationAlgebra.piDia`, `SubordinationAlgebra.sigmaDia_eq_piDia`,
  `SubordinationAlgebra.sigmaDia_sSup`, `SubordinationAlgebra.sigmaDia_iSup`,
  `SubordinationAlgebra.squigPiExt_sSup_left`, `SubordinationAlgebra.squigPiExt_iSup_left`,
  `SubordinationAlgebra.squigPiExt_sInf_right`, `SubordinationAlgebra.squigPiExt_iInf_right`,
  `SubordinationAlgebra.isSubordination_piSubord`,
  `SubordinationAlgebra.isModalSubordinationAlgebra_canonicalExtension`,
  `SubordinationAlgebra.piSubord_emb_iff`, `SubordinationAlgebra.piDia_emb`.
- Relational canonical extension, Proposition 17, and commuting diagram
  (, lines 360–386): `SubordinationAlgebra.circSubord`,
  `SubordinationAlgebra.circDia`, `SubordinationAlgebra.piSubord_setEmbedding_eq_circSubord`,
  `SubordinationAlgebra.piDia_setEmbedding_eq_circDia`,
  `SubordinationAlgebra.piSubord_stoneSetOrderIso_iff`,
  `SubordinationAlgebra.stoneSetOrderIso_circDia`,
  `SubordinationAlgebra.stoneSetOrderIso_coe_clopensOrderIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509

/-! ### Closed relations, clopen modal relations, and birelational Stone spaces -/

namespace Rel

open SetRel

/-- Relational core `R.core S` equals the complement of `R.preimage Sᶜ`. -/
lemma core_eq_compl_preimage_compl {X : Type*} (R : SetRel X X) (S : Set X) :
    R.core S = (R.preimage Sᶜ)ᶜ := by
  ext w
  simp only [SetRel.mem_core, Set.mem_compl_iff, SetRel.mem_preimage]
  push Not
  exact ⟨fun h b hb hwb ↦ hb (h hwb),
    fun h b hwb ↦ Classical.byContradiction fun hb ↦ h b hb hwb⟩

/-- Set comprehension `{w | R.succ w ⊆ S}` coincides definitionally with `R.core S`. -/
lemma setOf_succ_subset_eq_core {X : Type*} (R : SetRel X X) (S : Set X) :
    {w : X | R.succ w ⊆ S} = R.core S := rfl

section TopologicalRelations

variable {X : Type*} [TopologicalSpace X]

/-- A homogeneous relation `R : SetRel X X` on a topological space `X` is a closed relation if
for every closed subset `F ⊆ X`, both `R.image F` ($R[F]$) and `R.preimage F` ($R^{-1}[F]$) are
closed in `X`. -/
def IsClosedRel (R : SetRel X X) : Prop :=
  ∀ F : Set X, IsClosed F → IsClosed (R.image F) ∧ IsClosed (R.preimage F)

lemma isClosedRel_def (R : SetRel X X) :
    IsClosedRel R = ∀ F : Set X, IsClosed F → IsClosed (R.image F) ∧ IsClosed (R.preimage F) :=
  rfl

@[simp, grind =] lemma isClosedRel_iff {R : SetRel X X} :
    IsClosedRel R ↔ ∀ F : Set X, IsClosed F → IsClosed (R.image F) ∧ IsClosed (R.preimage F) :=
  Iff.rfl

/-- Forward closed-image projection of `IsClosedRel`. -/
theorem IsClosedRel.isClosed_image {R : SetRel X X} (hR : IsClosedRel R) {F : Set X}
    (hF : IsClosed F) : IsClosed (R.image F) := (hR F hF).1

/-- Backward closed-preimage projection of `IsClosedRel`. -/
theorem IsClosedRel.isClosed_preimage {R : SetRel X X} (hR : IsClosedRel R) {F : Set X}
    (hF : IsClosed F) : IsClosed (R.preimage F) := (hR F hF).2

/-- Relational converse preserves `IsClosedRel`. -/
theorem IsClosedRel.inv {R : SetRel X X} (hR : IsClosedRel R) : IsClosedRel R.inv :=
  fun F hF ↦ ⟨by simpa using (hR F hF).2, by simpa using (hR F hF).1⟩

/-- In a $T_1$ space, every point successor set `R.succ x` of a closed relation `R` is closed. -/
theorem IsClosedRel.isClosed_succ [T1Space X] {R : SetRel X X} (hR : IsClosedRel R) (x : X) :
    IsClosed (R.succ x) := by
  rw [succ_eq_image_singleton]; exact hR.isClosed_image isClosed_singleton

/-- For any closed relation `R`, `R.core G` is open whenever `G` is open. -/
theorem IsClosedRel.isOpen_core_of_isOpen {R : SetRel X X} (hR : IsClosedRel R) {G : Set X}
    (hG : IsOpen G) : IsOpen (R.core G) := by
  rw [core_eq_compl_preimage_compl, isOpen_compl_iff]
  exact hR.isClosed_preimage hG.isClosed_compl

/-- For any closed relation `R`, `R.inv.core G` is open whenever `G` is open. -/
theorem IsClosedRel.isOpen_inv_core_of_isOpen {R : SetRel X X} (hR : IsClosedRel R) {G : Set X}
    (hG : IsOpen G) : IsOpen (R.inv.core G) := hR.inv.isOpen_core_of_isOpen hG

/-- On any compact topological space `X`, a subset `R ⊆ X × X` that is closed in the product
topology satisfies `IsClosedRel` because both coordinate projections are closed maps. -/
theorem isClosedRel_of_isClosed [CompactSpace X] {R : SetRel X X}
    (hR : IsClosed (R : Set (X × X))) : IsClosedRel R := by
  intro F hF
  have himg : R.image F = Prod.snd '' ((R : Set (X × X)) ∩ F ×ˢ Set.univ) := by
    ext y; simp [SetRel.mem_image, and_comm]
  have hpre : R.preimage F = Prod.fst '' ((R : Set (X × X)) ∩ Set.univ ×ˢ F) := by
    ext x; simp [SetRel.mem_preimage, and_comm]
  exact ⟨himg ▸ isClosedMap_snd_of_compactSpace _ (hR.inter (hF.prod isClosed_univ)),
    hpre ▸ isClosedMap_fst_of_compactSpace _ (hR.inter (isClosed_univ.prod hF))⟩

/-- On any compact Hausdorff space `X`, every relation satisfying `IsClosedRel` is closed
as a subset of `X × X`. -/
theorem IsClosedRel.isClosed [CompactSpace X] [T2Space X] {R : SetRel X X}
    (hR : IsClosedRel R) : IsClosed (R : Set (X × X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  have hRx : IsClosed (R.image {x}) := hR.isClosed_image isClosed_singleton
  have hy : y ∈ (R.image {x})ᶜ := by simpa [SetRel.mem_image] using hxy
  obtain ⟨K, hKnhds, hKclosed, hKsub⟩ :=
    exists_mem_nhds_isClosed_subset (hRx.isOpen_compl.mem_nhds hy)
  refine ⟨(R.preimage K)ᶜ ×ˢ interior K, ?_,
    (hR.isClosed_preimage hKclosed).isOpen_compl.prod isOpen_interior,
    fun ⟨z, hzK, hxz⟩ ↦ hKsub hzK ⟨x, rfl, hxz⟩, mem_interior_iff_mem_nhds.mpr hKnhds⟩
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hmem
  exact hx' ⟨y', interior_subset hy', hmem⟩

/-- On a compact Hausdorff space `X` (and in particular on any Stone space), `IsClosedRel R`
holds if and only if `R` is a closed subset of `X × X`. -/
theorem isClosedRel_iff_isClosed [CompactSpace X] [T2Space X] {R : SetRel X X} :
    IsClosedRel R ↔ IsClosed (R : Set (X × X)) :=
  ⟨IsClosedRel.isClosed, isClosedRel_of_isClosed⟩

/-- A homogeneous relation `R' : SetRel X X` on a topological space `X` is a clopen modal
relation (descriptive modal space relation) if every point successor set `R'.succ x` is closed
and `R'.preimage U` is clopen for every clopen subset `U ⊆ X`. -/
def IsClopenModalRel (R' : SetRel X X) : Prop :=
  (∀ x : X, IsClosed (R'.succ x)) ∧ (∀ U : Set X, IsClopen U → IsClopen (R'.preimage U))

lemma isClopenModalRel_def (R' : SetRel X X) :
    IsClopenModalRel R' = ((∀ x : X, IsClosed (R'.succ x)) ∧
      (∀ U : Set X, IsClopen U → IsClopen (R'.preimage U))) := rfl

@[simp, grind =] lemma isClopenModalRel_iff {R' : SetRel X X} :
    IsClopenModalRel R' ↔ (∀ x : X, IsClosed (R'.succ x)) ∧
      (∀ U : Set X, IsClopen U → IsClopen (R'.preimage U)) := Iff.rfl

/-- Point-successor closedness projection of `IsClopenModalRel`. -/
theorem IsClopenModalRel.isClosed_succ {R' : SetRel X X} (hR' : IsClopenModalRel R') (x : X) :
    IsClosed (R'.succ x) := hR'.1 x

/-- Clopen-preimage preservation projection of `IsClopenModalRel`. -/
theorem IsClopenModalRel.isClopen_preimage {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {U : Set X} (hU : IsClopen U) : IsClopen (R'.preimage U) := hR'.2 U hU

/-- For any clopen modal relation `R'`, the relational core `R'.core U` of a clopen set `U` is
clopen. -/
theorem IsClopenModalRel.isClopen_core {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {U : Set X} (hU : IsClopen U) : IsClopen (R'.core U) := by
  rw [core_eq_compl_preimage_compl]; exact (hR'.isClopen_preimage hU.compl).compl

section StoneSpace

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- On any Stone space `X`, every clopen modal relation `R'` is a closed subset of `X × X`. -/
theorem isClosed_of_isClopenModalRel {R' : SetRel X X} (hR' : IsClopenModalRel R') :
    IsClosed (R' : Set (X × X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  obtain ⟨V, hVcl, hyV, hVsub⟩ :=
    exists_isClopen_mem_of_isOpen (hR'.isClosed_succ x).isOpen_compl hxy
  refine ⟨(R'.preimage V)ᶜ ×ˢ V, fun ⟨x', y'⟩ ⟨hx', hy'⟩ hmem ↦ hx' ⟨y', hy', hmem⟩,
    (hR'.isClopen_preimage hVcl).compl.isOpen.prod hVcl.isOpen,
    fun ⟨z, hzV, hxz⟩ ↦ hVsub hzV hxz, hyV⟩

/-- On any Stone space `X`, every clopen modal relation `R'` is also a closed relation
(`IsClosedRel R'`), so `R'.image F` and `R'.preimage F` are closed for every closed `F ⊆ X`. -/
theorem isClosedRel_of_isClopenModalRel {R' : SetRel X X} (hR' : IsClopenModalRel R') :
    IsClosedRel R' := isClosedRel_of_isClosed (isClosed_of_isClopenModalRel hR')

/-- On any Stone space `X`, a clopen modal relation `R'` preserves openness under `R'.preimage`:
every open subset `G ⊆ X` is a union of clopen subsets, and `R'.preimage` commutes with unions. -/
theorem isOpen_preimage_of_isOpen {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {G : Set X} (hG : IsOpen G) : IsOpen (R'.preimage G) := by
  let ι := {U : Set X // IsClopen U ∧ U ⊆ G}
  have hGeq : G = ⋃ U : ι, (U : Set X) := by
    ext y
    simp only [Set.mem_iUnion]
    refine ⟨fun hyG ↦ ?_, fun ⟨U, hyU⟩ ↦ U.2.2 hyU⟩
    obtain ⟨U, hUcl, hyU, hUG⟩ := exists_isClopen_mem_of_isOpen hG hyG
    exact ⟨⟨U, hUcl, hUG⟩, hyU⟩
  rw [hGeq, preimage_iUnion]
  exact isOpen_iUnion fun U ↦ (hR'.isClopen_preimage U.2.1).isOpen

/-- On any Stone space `X`, if `R'` is a clopen modal relation and `S ⊆ X` is closed, then the
box set `{w : X | R'.succ w ⊆ S}` is closed. -/
theorem isClosed_box_of_isClosed {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {S : Set X} (hS : IsClosed S) : IsClosed {w : X | R'.succ w ⊆ S} := by
  rw [setOf_succ_subset_eq_core, core_eq_compl_preimage_compl, isClosed_compl_iff]
  exact isOpen_preimage_of_isOpen hR' hS.isOpen_compl

/-- Core-form companion to `Rel.isClosed_box_of_isClosed`. -/
theorem isClosed_core_of_isClosed {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {S : Set X} (hS : IsClosed S) : IsClosed (R'.core S) := isClosed_box_of_isClosed hR' hS

/-- On any Stone space `X`, if `R'` is a clopen modal relation and `S ⊆ X` is open, then the
box set `{w : X | R'.succ w ⊆ S}` is open. -/
theorem isOpen_box_of_isOpen {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {S : Set X} (hS : IsOpen S) : IsOpen {w : X | R'.succ w ⊆ S} :=
  (isClosedRel_of_isClopenModalRel hR').isOpen_core_of_isOpen hS

/-- Core-form companion to `Rel.isOpen_box_of_isOpen`. -/
theorem isOpen_core_of_isOpen {R' : SetRel X X} (hR' : IsClopenModalRel R')
    {S : Set X} (hS : IsOpen S) : IsOpen (R'.core S) := isOpen_box_of_isOpen hR' hS

end StoneSpace

end TopologicalRelations

end Rel

/-- A Stone space with two relations `(X, R, R')` consists of a compact Hausdorff totally
disconnected space `X` equipped with a closed relation `R : SetRel X X` and a clopen modal
relation `R' : SetRel X X`. -/
class IsBirelationalStoneSpace (X : Type*) [TopologicalSpace X] (R R' : SetRel X X) : Prop where
  /-- Compactness of the underlying topological space `X`. -/
  compactSpace : CompactSpace X
  /-- Hausdorff separation of the underlying topological space `X`. -/
  t2Space : T2Space X
  /-- Total disconnectedness of the underlying topological space `X`. -/
  totallyDisconnectedSpace : TotallyDisconnectedSpace X
  /-- Closedness of the subordination accessibility relation `R`. -/
  isClosedRel : Rel.IsClosedRel R
  /-- Descriptive clopen-modal conditions on the modal accessibility relation `R'`. -/
  isClopenModalRel : Rel.IsClopenModalRel R'

/-- Characterization of `IsBirelationalStoneSpace X R R'` via its five defining properties. -/
@[grind =] theorem isBirelationalStoneSpace_iff {X : Type*} [TopologicalSpace X]
    {R R' : SetRel X X} :
    IsBirelationalStoneSpace X R R' ↔
      CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X ∧
        Rel.IsClosedRel R ∧ Rel.IsClopenModalRel R' :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsBirelationalStoneSpace

section Projections

variable {X : Type*} [TopologicalSpace X] {R R' : SetRel X X}

/-- In a birelational Stone space, the subordination relation `R` is closed in `X × X`. -/
theorem isClosed_left (h : IsBirelationalStoneSpace X R R') : IsClosed (R : Set (X × X)) :=
  @Rel.IsClosedRel.isClosed X _ h.compactSpace h.t2Space R h.isClosedRel

/-- In a birelational Stone space, the modal relation `R'` is closed in `X × X`. -/
theorem isClosed_right (h : IsBirelationalStoneSpace X R R') : IsClosed (R' : Set (X × X)) :=
  @Rel.isClosed_of_isClopenModalRel X _ h.compactSpace h.t2Space
    h.totallyDisconnectedSpace R' h.isClopenModalRel

/-- In a birelational Stone space, the modal relation `R'` also satisfies `Rel.IsClosedRel`. -/
theorem isClosedRel_right (h : IsBirelationalStoneSpace X R R') : Rel.IsClosedRel R' :=
  @Rel.isClosedRel_of_isClopenModalRel X _ h.compactSpace h.t2Space
    h.totallyDisconnectedSpace R' h.isClopenModalRel

end Projections

end IsBirelationalStoneSpace

/-! ### Dual Stone space and dual clopen modal subordination algebra -/

namespace DualSpace

open StoneSpectrum

section DualRelations

/-- Dual subordination relation $R$ on `StoneSpectrum B` defined by
$(x, y) \in R \iff \twoheaduparrow x \subseteq y$. -/
def subordRel (B : Type*) [BooleanAlgebra B] [Subordination B] :
    SetRel (StoneSpectrum B) (StoneSpectrum B) :=
  {p | SubordinationAlgebra.subordUpset (p.1 : Set B) ⊆ (p.2 : Set B)}

lemma subordRel_def (B : Type*) [BooleanAlgebra B] [Subordination B] :
    subordRel B = {p : StoneSpectrum B × StoneSpectrum B |
      SubordinationAlgebra.subordUpset (p.1 : Set B) ⊆ (p.2 : Set B)} := rfl

@[simp, grind =] lemma mem_subordRel_iff {B : Type*} [BooleanAlgebra B] [Subordination B]
    {x y : StoneSpectrum B} :
    (x, y) ∈ subordRel B ↔ SubordinationAlgebra.subordUpset (x : Set B) ⊆ (y : Set B) := Iff.rfl

/-- Elementwise characterization of `(x, y) ∈ DualSpace.subordRel B`: whenever `a ∈ x` and
`Subordination.subord a b`, we have `b ∈ y`. -/
theorem mem_subordRel_iff_forall {B : Type*} [BooleanAlgebra B] [Subordination B]
    {x y : StoneSpectrum B} :
    (x, y) ∈ subordRel B ↔ ∀ a ∈ x, ∀ b : B, Subordination.subord a b → b ∈ y := by
  rw [mem_subordRel_iff]
  refine ⟨fun h a hax b hab ↦ h (SubordinationAlgebra.mem_subordUpset_iff.mpr ⟨a, hax, hab⟩),
    fun h b hb ↦ ?_⟩
  obtain ⟨a, hax, hab⟩ := SubordinationAlgebra.mem_subordUpset_iff.mp hb
  exact h a hax b hab

/-- Order-filter characterization of `DualSpace.subordRel B` via `subordPFilter`. -/
theorem mem_subordRel_iff_subordPFilter_le {B : Type*} [BooleanAlgebra B] [Subordination B]
    [IsSubordinationAlgebra B] {x y : StoneSpectrum B} :
    (x, y) ∈ subordRel B ↔ SubordinationAlgebra.subordPFilter x.toPFilter ≤ y.toPFilter := Iff.rfl

/-- Representation of subordination on `StoneSpectrum B`: `Subordination.subord a b` holds if and
only if `(subordRel B).image (basicSet a) ⊆ basicSet b`. -/
theorem subord_iff_image_basicSet_subset {B : Type*} [BooleanAlgebra B] [Subordination B]
    [IsSubordinationAlgebra B] {a b : B} :
    Subordination.subord a b ↔ (subordRel B).image (basicSet a) ⊆ basicSet b := by
  refine ⟨fun hab y ⟨x, hxa, hxy⟩ ↦ mem_subordRel_iff_forall.mp hxy a hxa b hab, fun hsub ↦ ?_⟩
  by_contra hnot
  let J : Order.Ideal B :=
    { carrier := {s : B | Subordination.subord s b}
      lower' := fun _ _ hle hsb ↦ SubordinationAlgebra.subord_anti_left hle hsb
      nonempty' := ⟨⊥, SubordinationAlgebra.bot_subord b⟩
      directed' := fun s₁ hs₁ s₂ hs₂ ↦
        ⟨s₁ ⊔ s₂, IsSubordinationAlgebra.sup_subord hs₁ hs₂, le_sup_left, le_sup_right⟩ }
  have hdisj₁ : Disjoint (Order.PFilter.principal a : Set B) (J : Set B) :=
    Set.disjoint_left.mpr fun _ hsa hsb ↦
      hnot (SubordinationAlgebra.subord_anti_left (Order.PFilter.mem_principal.mp hsa) hsb)
  obtain ⟨P, hP, haP, hPJ⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₁
  let x : StoneSpectrum B := ⟨P, hP⟩
  have hdisj₂ : Disjoint (SubordinationAlgebra.subordPFilter x.toPFilter : Set B)
      (Order.Ideal.principal b : Set B) := by
    rw [Set.disjoint_left]
    intro c hc hcb
    obtain ⟨s, hsx, hsc⟩ := SubordinationAlgebra.mem_subordPFilter_iff.mp hc
    exact Set.disjoint_left.mp hPJ hsx
      (SubordinationAlgebra.subord_mono_right hsc (Order.Ideal.mem_principal.mp hcb))
  obtain ⟨Q, hQ, hPQ, hQb⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₂
  let y : StoneSpectrum B := ⟨Q, hQ⟩
  exact Set.disjoint_right.mp hQb Order.Ideal.mem_principal_self
    (hsub ⟨x, haP (Order.PFilter.mem_principal.mpr le_rfl), show (x, y) ∈ subordRel B from hPQ⟩)

/-- For any Boolean algebra `B` with `Subordination`, `subordRel B` is a closed subset of
`StoneSpectrum B × StoneSpectrum B`. -/
theorem isClosed_subordRel (B : Type*) [BooleanAlgebra B] [Subordination B] :
    IsClosed (subordRel B : Set (StoneSpectrum B × StoneSpectrum B)) := by
  have heq : (subordRel B : Set (StoneSpectrum B × StoneSpectrum B)) =
      ⋂ (a : B) (b : B) (_ : Subordination.subord a b),
        ((basicSet a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ basicSet b) := by
    ext ⟨x, y⟩
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ,
      and_true, true_and, mem_basicSet]
    rw [mem_subordRel_iff_forall]
    exact ⟨fun h a b hab ↦ Classical.or_iff_not_imp_left.mpr
        fun hax ↦ h a (Classical.not_not.mp hax) b hab,
      fun h a hax b hab ↦ (h a b hab).elim (fun hn ↦ (hn hax).elim) id⟩
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
    ((isOpen_basicSet a).isClosed_compl.prod isClosed_univ).union
      (isClosed_univ.prod (isClosed_basicSet b))

/-- For any Boolean algebra `B` with `Subordination`, `subordRel B` is a closed relation on
`StoneSpectrum B`. -/
theorem isClosedRel_subordRel (B : Type*) [BooleanAlgebra B] [Subordination B] :
    Rel.IsClosedRel (subordRel B) := Rel.isClosedRel_of_isClosed (isClosed_subordRel B)

/-- Dual modal relation $R'$ on `StoneSpectrum B` defined by
$(x, y) \in R' \iff \forall a \in y,\, \Diamond a \in x$. -/
def modalRel (B : Type*) [BooleanAlgebra B] [ModalOp B] :
    SetRel (StoneSpectrum B) (StoneSpectrum B) :=
  {p | ∀ a ∈ p.2, ModalOp.dia a ∈ p.1}

lemma modalRel_def (B : Type*) [BooleanAlgebra B] [ModalOp B] :
    modalRel B = {p : StoneSpectrum B × StoneSpectrum B | ∀ a ∈ p.2, ModalOp.dia a ∈ p.1} := rfl

@[simp, grind =] lemma mem_modalRel_iff {B : Type*} [BooleanAlgebra B] [ModalOp B]
    {x y : StoneSpectrum B} :
    (x, y) ∈ modalRel B ↔ ∀ a ∈ y, ModalOp.dia a ∈ x := Iff.rfl

/-- Equivalent necessity characterization of `DualSpace.modalRel B`:
`(x, y) ∈ modalRel B ↔ ∀ a : B, ModalOp.box a ∈ x → a ∈ y`. -/
theorem mem_modalRel_iff_box {B : Type*} [BooleanAlgebra B] [ModalOp B]
    {x y : StoneSpectrum B} :
    (x, y) ∈ modalRel B ↔ ∀ a : B, ModalOp.box a ∈ x → a ∈ y := by
  refine ⟨fun h a hbox ↦ ?_, fun h a hay ↦ ?_⟩
  · by_contra hay
    have hdia : ModalOp.dia aᶜ ∈ x := h aᶜ (y.compl_mem_iff.mpr hay)
    rw [← ModalOp.compl_box, compl_mem_iff] at hdia
    exact hdia hbox
  · by_contra hdia
    have hbox : ModalOp.box aᶜ ∈ x := by rwa [← ModalOp.compl_dia, compl_mem_iff]
    exact (y.compl_mem_iff.mp (h aᶜ hbox)) hay

/-- Every point successor set `(modalRel B).succ x` is closed in `StoneSpectrum B`. -/
theorem isClosed_succ_modalRel (B : Type*) [BooleanAlgebra B] [ModalOp B] (x : StoneSpectrum B) :
    IsClosed ((modalRel B).succ x) := by
  have heq : (modalRel B).succ x = ⋂ (a : B) (_ : ModalOp.box a ∈ x), basicSet a := by
    ext y; simp only [SetRel.mem_succ_iff, mem_modalRel_iff_box, Set.mem_iInter, mem_basicSet]
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_basicSet a

section ModalSubordinationSpectrum

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [ModalOp B]
  [IsModalSubordinationAlgebra B]

/-- Ultrafilter necessity representation on `StoneSpectrum B`: `ModalOp.box a ∈ x` iff `a ∈ y`
for every `y` with `(x, y) ∈ modalRel B`. -/
theorem box_mem_iff_forall_modalRel {x : StoneSpectrum B} {a : B} :
    ModalOp.box a ∈ x ↔ ∀ y : StoneSpectrum B, (x, y) ∈ modalRel B → a ∈ y := by
  let _ : ModalAlgebra B := SubordinationAlgebra.toModalAlgebra B
  have hjt := @ModalAlgebra.box_mem_iff_forall_ultrafilterRel B _ ⟨x.toPFilter, x.isPrime⟩ a
  rw [SubordinationAlgebra.toModalAlgebra_box] at hjt
  exact hjt.trans ⟨fun h y hxy ↦ h ⟨y.toPFilter, y.isPrime⟩ (mem_modalRel_iff_box.mp hxy),
    fun h Q hQ ↦ h ⟨Q.1, Q.2⟩ (mem_modalRel_iff_box.mpr hQ)⟩

/-- Ultrafilter possibility representation on `StoneSpectrum B`: `ModalOp.dia a ∈ x` iff there
exists `y` with `(x, y) ∈ modalRel B` and `a ∈ y`. -/
theorem dia_mem_iff_exists_modalRel {x : StoneSpectrum B} {a : B} :
    ModalOp.dia a ∈ x ↔ ∃ y : StoneSpectrum B, (x, y) ∈ modalRel B ∧ a ∈ y := by
  rw [← ModalOp.compl_box_compl, compl_mem_iff, box_mem_iff_forall_modalRel]
  push Not; simp only [compl_mem_iff, not_not]

/-- Basic-set representation of `ModalOp.dia`: $\widehat{\Diamond a} = R'^{-1}[\widehat{a}]$. -/
@[simp, grind =] theorem basicSet_dia (a : B) :
    basicSet (ModalOp.dia a) = (modalRel B).preimage (basicSet a) := by
  ext x; simp only [mem_basicSet, SetRel.mem_preimage, dia_mem_iff_exists_modalRel, and_comm]

/-- Basic-set representation of `ModalOp.box`:
$\widehat{\Box a} = \{x \mid R'[x] \subseteq \widehat{a}\}$. -/
@[simp, grind =] theorem basicSet_box (a : B) :
    basicSet (ModalOp.box a) = (modalRel B).core (basicSet a) := by
  ext x; exact box_mem_iff_forall_modalRel

/-- Successor-inclusion formulation of `DualSpace.basicSet_box`. -/
theorem basicSet_box_eq_setOf_succ_subset (a : B) :
    basicSet (ModalOp.box a) = {x : StoneSpectrum B | (modalRel B).succ x ⊆ basicSet a} :=
  basicSet_box a

variable (B) in
/-- On the Stone spectrum of a modal subordination algebra `B`, `modalRel B` is a clopen modal
relation. -/
theorem isClopenModalRel_modalRel : Rel.IsClopenModalRel (modalRel B) := by
  refine ⟨isClosed_succ_modalRel B, fun U hU ↦ ?_⟩
  obtain ⟨a, ha⟩ := basicClopen_surjective ⟨U, hU⟩
  have hUeq : U = basicSet a := (congrArg SetLike.coe ha).symm
  rw [hUeq, ← basicSet_dia]
  exact isClopen_basicSet (ModalOp.dia a)

variable (B) in
/-- The Stone spectrum of any modal subordination algebra `B` equipped with `subordRel B` and
`modalRel B` is a Stone space with two relations (`IsBirelationalStoneSpace`). -/
instance instIsBirelationalStoneSpace :
    IsBirelationalStoneSpace (StoneSpectrum B) (subordRel B) (modalRel B) where
  compactSpace := inferInstance
  t2Space := inferInstance
  totallyDisconnectedSpace := inferInstance
  isClosedRel := isClosedRel_subordRel B
  isClopenModalRel := isClopenModalRel_modalRel B

end ModalSubordinationSpectrum

end DualRelations

end DualSpace

namespace SubordinationAlgebra

section DualClopenAlgebra

variable {X : Type*} [TopologicalSpace X]

/-- Dual subordination relation on `TopologicalSpace.Clopens X` induced by `R : SetRel X X`:
$U \prec_R V \iff R[U] \subseteq V$. -/
def clopenSubord (R : SetRel X X) (U V : TopologicalSpace.Clopens X) : Prop :=
  R.image (U : Set X) ⊆ (V : Set X)

lemma clopenSubord_def (R : SetRel X X) (U V : TopologicalSpace.Clopens X) :
    clopenSubord R U V = (R.image (U : Set X) ⊆ (V : Set X)) := rfl

@[simp, grind =] lemma clopenSubord_iff {R : SetRel X X} {U V : TopologicalSpace.Clopens X} :
    clopenSubord R U V ↔ R.image (U : Set X) ⊆ (V : Set X) := Iff.rfl

/-- For every relation `R : SetRel X X`, `clopenSubord R` satisfies `IsSubordination` on
`TopologicalSpace.Clopens X`. -/
theorem isSubordination_clopenSubord (R : SetRel X X) : IsSubordination (clopenSubord R) where
  bot_subord_bot := by simp [clopenSubord]
  top_subord_top := by simp [clopenSubord]
  subord_inf hUV hUW := Set.subset_inter hUV hUW
  sup_subord hUW hVW := by
    rw [clopenSubord_iff, TopologicalSpace.Clopens.coe_sup, SetRel.image_union]
    exact Set.union_subset hUW hVW
  subord_of_le hU₁₂ hU₂V₁ hV₁₂ := (SetRel.image_subset_image hU₁₂).trans (hU₂V₁.trans hV₁₂)

/-- `Subordination` structure on `TopologicalSpace.Clopens X` induced by `R : SetRel X X`. -/
@[instance_reducible]
def clopenSubordination (R : SetRel X X) : Subordination (TopologicalSpace.Clopens X) where
  subord := clopenSubord R

/-- `(Clopens X, clopenSubord R)` is a subordination algebra for any `R : SetRel X X`. -/
theorem isSubordinationAlgebra_clopens (R : SetRel X X) :
    @IsSubordinationAlgebra (TopologicalSpace.Clopens X) _ (clopenSubordination R) :=
  @isSubordination_subord_iff (TopologicalSpace.Clopens X) _ (clopenSubordination R) |>.mp
    (isSubordination_clopenSubord R)

/-- Dual possibility operator $\Diamond_{R'} U = R'^{-1}[U]$ on `TopologicalSpace.Clopens X`
associated with a clopen modal relation `R' : SetRel X X`. -/
def clopenDia (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R')
    (U : TopologicalSpace.Clopens X) : TopologicalSpace.Clopens X :=
  ⟨R'.preimage (U : Set X), hR'.isClopen_preimage U.isClopen⟩

lemma clopenDia_def (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R')
    (U : TopologicalSpace.Clopens X) :
    clopenDia R' hR' U = ⟨R'.preimage (U : Set X), hR'.isClopen_preimage U.isClopen⟩ := rfl

@[simp, grind =] lemma coe_clopenDia (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R')
    (U : TopologicalSpace.Clopens X) :
    (clopenDia R' hR' U : Set X) = R'.preimage (U : Set X) := rfl

@[simp, grind =] lemma mem_clopenDia {R' : SetRel X X} {hR' : Rel.IsClopenModalRel R'}
    {U : TopologicalSpace.Clopens X} {x : X} :
    x ∈ clopenDia R' hR' U ↔ ∃ y ∈ U, (x, y) ∈ R' := Iff.rfl

/-- `clopenDia R' hR'` preserves `⊥`. -/
@[simp, grind =] theorem clopenDia_bot (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R') :
    clopenDia R' hR' ⊥ = ⊥ := by ext x; simp

/-- `clopenDia R' hR'` distributes over binary joins `⊔`. -/
@[simp, grind =] theorem clopenDia_sup (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R')
    (U V : TopologicalSpace.Clopens X) :
    clopenDia R' hR' (U ⊔ V) = clopenDia R' hR' U ⊔ clopenDia R' hR' V :=
  TopologicalSpace.Clopens.ext (SetRel.preimage_union R' U V)

/-- `ModalOp` structure on `TopologicalSpace.Clopens X` from a clopen modal relation `R'`. -/
@[instance_reducible]
def clopenModalOp (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R') :
    ModalOp (TopologicalSpace.Clopens X) where
  dia := clopenDia R' hR'

/-- Underlying set of the dual necessity operator on `TopologicalSpace.Clopens X` equals
`R'.core (U : Set X)`. -/
theorem coe_clopenBox (R' : SetRel X X) (hR' : Rel.IsClopenModalRel R')
    (U : TopologicalSpace.Clopens X) :
    ((@ModalOp.box (TopologicalSpace.Clopens X) _ (clopenModalOp R' hR') U :
      TopologicalSpace.Clopens X) : Set X) = R'.core (U : Set X) :=
  (Rel.core_eq_compl_preimage_compl R' (U : Set X)).symm

/-- For any relation `R` and clopen modal relation `R'` on `X`, `(Clopens X, clopenSubord R,
clopenDia R' hR')` is a modal subordination algebra. -/
theorem isModalSubordinationAlgebra_clopens_of_isClopenModalRel
    (R R' : SetRel X X) (hR' : Rel.IsClopenModalRel R') :
    @IsModalSubordinationAlgebra (TopologicalSpace.Clopens X) _
      (clopenSubordination R) (clopenModalOp R' hR') :=
  @isModalSubordinationAlgebra_iff (TopologicalSpace.Clopens X) _
    (clopenSubordination R) (clopenModalOp R' hR') |>.mpr
    ⟨isSubordinationAlgebra_clopens R, clopenDia_bot R' hR', clopenDia_sup R' hR'⟩

/-- For any Stone space with two relations `(X, R, R')`, `(Clopens X, clopenSubord R,
clopenDia R' _)` is a modal subordination algebra. -/
theorem isModalSubordinationAlgebra_clopens (R R' : SetRel X X)
    [h : IsBirelationalStoneSpace X R R'] :
    @IsModalSubordinationAlgebra (TopologicalSpace.Clopens X) _
      (clopenSubordination R) (clopenModalOp R' h.isClopenModalRel) :=
  isModalSubordinationAlgebra_clopens_of_isClopenModalRel R R' h.isClopenModalRel

end DualClopenAlgebra

/-! ### Object-level Stone duality round-trip theorems -/

section AlgebraicRoundTrip

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [ModalOp B]
  [IsModalSubordinationAlgebra B]

/-- Algebraic object-level duality (subordination): `StoneSpectrum.clopensOrderIso B` preserves
and reflects subordination between `(B, ≺)` and `(Clopens (StoneSpectrum B), clopenSubord _)`. -/
theorem subord_iff_clopenSubord {a b : B} :
    subord a b ↔
      clopenSubord (DualSpace.subordRel B)
        (StoneSpectrum.clopensOrderIso B a) (StoneSpectrum.clopensOrderIso B b) :=
  DualSpace.subord_iff_image_basicSet_subset

@[grind =] theorem clopenSubord_clopensOrderIso_iff {a b : B} :
    clopenSubord (DualSpace.subordRel B)
        (StoneSpectrum.clopensOrderIso B a) (StoneSpectrum.clopensOrderIso B b) ↔
      subord a b :=
  DualSpace.subord_iff_image_basicSet_subset.symm

/-- Algebraic object-level duality (possibility): `StoneSpectrum.clopensOrderIso B` intertwines
`ModalOp.dia` with `clopenDia (DualSpace.modalRel B) _`. -/
@[grind =] theorem clopensOrderIso_dia (a : B) :
    StoneSpectrum.clopensOrderIso B (dia a) =
      clopenDia (DualSpace.modalRel B) (DualSpace.isClopenModalRel_modalRel B)
        (StoneSpectrum.clopensOrderIso B a) :=
  TopologicalSpace.Clopens.ext (DualSpace.basicSet_dia a)

/-- Algebraic object-level duality (necessity): `StoneSpectrum.clopensOrderIso B` intertwines
`ModalOp.box` with the dual `ModalOp.box` on `Clopens (StoneSpectrum B)`. -/
theorem clopensOrderIso_box (a : B) :
    StoneSpectrum.clopensOrderIso B (box a) =
      @ModalOp.box (TopologicalSpace.Clopens (StoneSpectrum B)) _
        (clopenModalOp (DualSpace.modalRel B) (DualSpace.isClopenModalRel_modalRel B))
        (StoneSpectrum.clopensOrderIso B a) := by
  apply TopologicalSpace.Clopens.ext
  rw [StoneSpectrum.coe_clopensOrderIso_apply, DualSpace.basicSet_box, coe_clopenBox,
    StoneSpectrum.coe_clopensOrderIso_apply]

/-- Inverse algebraic round-trip for subordination along `(StoneSpectrum.clopensOrderIso B).symm`.
-/
@[simp, grind =] theorem clopensOrderIso_symm_subord_iff
    {U V : TopologicalSpace.Clopens (StoneSpectrum B)} :
    subord ((StoneSpectrum.clopensOrderIso B).symm U)
        ((StoneSpectrum.clopensOrderIso B).symm V) ↔
      clopenSubord (DualSpace.subordRel B) U V := by
  rw [subord_iff_clopenSubord, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

/-- Inverse algebraic round-trip for `dia` along `(StoneSpectrum.clopensOrderIso B).symm`. -/
@[simp, grind =] theorem clopensOrderIso_symm_clopenDia
    (U : TopologicalSpace.Clopens (StoneSpectrum B)) :
    (StoneSpectrum.clopensOrderIso B).symm
        (clopenDia (DualSpace.modalRel B) (DualSpace.isClopenModalRel_modalRel B) U) =
      dia ((StoneSpectrum.clopensOrderIso B).symm U) := by
  apply (StoneSpectrum.clopensOrderIso B).injective
  rw [OrderIso.apply_symm_apply, clopensOrderIso_dia, OrderIso.apply_symm_apply]

end AlgebraicRoundTrip

end SubordinationAlgebra

namespace DualSpace

open StoneSpectrum

section SpatialRoundTrip

/-- Spatial object-level duality (subordination relation): on any Stone space `X`,
`StoneSpectrum.evalPoint X` intertwines a closed relation `R` with
`DualSpace.subordRel (Clopens X)` equipped with `clopenSubordination R`. -/
theorem evalPoint_mem_subordRel_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] {R : SetRel X X} (hR : Rel.IsClosedRel R) {x y : X} :
    (evalPoint X x, evalPoint X y) ∈
        @subordRel (TopologicalSpace.Clopens X) _ (SubordinationAlgebra.clopenSubordination R) ↔
      (x, y) ∈ R := by
  refine ⟨fun hrel ↦ ?_, fun hxy V hV ↦ ?_⟩
  · by_contra hnot
    have hRx : IsClosed (R.image {x}) := hR.isClosed_image isClosed_singleton
    have hy : y ∈ (R.image {x})ᶜ := by simpa [SetRel.mem_image] using hnot
    obtain ⟨W, hWcl, hyW, hWsub⟩ := exists_isClopen_mem_of_isOpen hRx.isOpen_compl hy
    have hxpre : x ∈ (R.preimage W)ᶜ := fun ⟨z, hzW, hxz⟩ ↦ hWsub hzW ⟨x, rfl, hxz⟩
    obtain ⟨U₀, hU₀cl, hxU₀, hU₀sub⟩ :=
      exists_isClopen_mem_of_isOpen (hR.isClosed_preimage hWcl.isClosed).isOpen_compl hxpre
    let U : TopologicalSpace.Clopens X := ⟨U₀, hU₀cl⟩
    let V : TopologicalSpace.Clopens X := ⟨Wᶜ, hWcl.compl⟩
    have hUV : SubordinationAlgebra.clopenSubord R U V :=
      fun z ⟨x', hx'U, hx'z⟩ hzW ↦ hU₀sub hx'U ⟨z, hzW, hx'z⟩
    have hVy : y ∈ V :=
      mem_evalPoint.mp
        (hrel (@SubordinationAlgebra.mem_subordUpset_iff (TopologicalSpace.Clopens X)
          (SubordinationAlgebra.clopenSubordination R) _ V |>.mpr ⟨U, hxU₀, hUV⟩))
    exact hVy hyW
  · obtain ⟨U, hxU, hUV⟩ :=
      @SubordinationAlgebra.mem_subordUpset_iff (TopologicalSpace.Clopens X)
        (SubordinationAlgebra.clopenSubordination R) _ V |>.mp hV
    exact hUV ⟨x, hxU, hxy⟩

/-- Spatial object-level duality (modal relation): on any Stone space `X`,
`StoneSpectrum.evalPoint X` intertwines a clopen modal relation `R'` with
`DualSpace.modalRel (Clopens X)` equipped with `clopenModalOp R' hR'`. -/
theorem evalPoint_mem_modalRel_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] {R' : SetRel X X} (hR' : Rel.IsClopenModalRel R')
    {x y : X} :
    (evalPoint X x, evalPoint X y) ∈
        @modalRel (TopologicalSpace.Clopens X) _ (SubordinationAlgebra.clopenModalOp R' hR') ↔
      (x, y) ∈ R' := by
  refine ⟨fun hrel ↦ ?_, fun hxy U hyU ↦ ⟨y, hyU, hxy⟩⟩
  by_contra hnot
  obtain ⟨V₀, hV₀cl, hyV₀, hV₀sub⟩ :=
    exists_isClopen_mem_of_isOpen (hR'.isClosed_succ x).isOpen_compl hnot
  obtain ⟨z, hzV₀, hxz⟩ := hrel ⟨V₀, hV₀cl⟩ hyV₀
  exact hV₀sub hzV₀ hxz

/-- Homeomorphism form of spatial object-level duality for the subordination relation `R` along
`StoneSpectrum.evalHomeomorph X` on a birelational Stone space `(X, R, R')`. -/
theorem evalHomeomorph_mem_subordRel_iff {X : Type*} [TopologicalSpace X] (R R' : SetRel X X)
    [h : IsBirelationalStoneSpace X R R'] {x y : X} :
    (@evalHomeomorph X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace x,
      @evalHomeomorph X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace y) ∈
        @subordRel (TopologicalSpace.Clopens X) _ (SubordinationAlgebra.clopenSubordination R) ↔
      (x, y) ∈ R :=
  @evalPoint_mem_subordRel_iff X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace R
    h.isClosedRel x y

/-- Homeomorphism form of spatial object-level duality for the modal relation `R'` along
`StoneSpectrum.evalHomeomorph X` on a birelational Stone space `(X, R, R')`. -/
theorem evalHomeomorph_mem_modalRel_iff {X : Type*} [TopologicalSpace X] (R R' : SetRel X X)
    [h : IsBirelationalStoneSpace X R R'] {x y : X} :
    (@evalHomeomorph X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace x,
      @evalHomeomorph X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace y) ∈
        @modalRel (TopologicalSpace.Clopens X) _
          (SubordinationAlgebra.clopenModalOp R' h.isClopenModalRel) ↔
      (x, y) ∈ R' :=
  @evalPoint_mem_modalRel_iff X _ h.compactSpace h.t2Space h.totallyDisconnectedSpace R'
    h.isClopenModalRel x y

end SpatialRoundTrip

end DualSpace

/-! ### Canonical extensions of modal subordination algebras and relational equivalence -/

namespace SubordinationAlgebra

section AlgebraicCanonicalExtension

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]

/-- The $\pi$-extension $\rightsquigarrow_\prec^\pi : B^\delta \to B^\delta \to B^\delta$ of the
strict-implication operation `(toSquigArrow B).squig` associated with a subordination algebra `B`
along `emb : BoundedLatticeHom B Bδ`. -/
noncomputable def squigPiExt [Subordination B] [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) : Bδ → Bδ → Bδ :=
  CanExt.piExtBinaryOp emb (toSquigArrow B).squig

lemma squigPiExt_def [Subordination B] [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) :
    squigPiExt emb = CanExt.piExtBinaryOp emb (toSquigArrow B).squig := rfl

/-- The canonical-extension subordination relation $\prec^\pi$ on `Bδ` defined by
$u \prec^\pi v \iff (u \rightsquigarrow_\prec^\pi v) = \top$. -/
def piSubord [Subordination B] [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) (u v : Bδ) : Prop :=
  squigPiExt emb u v = ⊤

lemma piSubord_def [Subordination B] [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) (u v : Bδ) : piSubord emb u v = (squigPiExt emb u v = ⊤) := rfl

@[simp, grind =] lemma piSubord_iff [Subordination B] [IsSubordinationAlgebra B]
    {emb : BoundedLatticeHom B Bδ} {u v : Bδ} :
    piSubord emb u v ↔ squigPiExt emb u v = ⊤ := Iff.rfl

/-- The $\sigma$-extension $\Diamond^\sigma : B^\delta \to B^\delta$ of `ModalOp.dia` along
`emb : BoundedLatticeHom B Bδ`. -/
def sigmaDia [ModalOp B] (emb : BoundedLatticeHom B Bδ) : Bδ → Bδ :=
  CanExt.sigmaExt emb emb dia

lemma sigmaDia_def [ModalOp B] (emb : BoundedLatticeHom B Bδ) :
    sigmaDia emb = CanExt.sigmaExt emb emb dia := rfl

/-- The $\pi$-extension $\Diamond^\pi : B^\delta \to B^\delta$ of `ModalOp.dia` along
`emb : BoundedLatticeHom B Bδ`. -/
def piDia [ModalOp B] (emb : BoundedLatticeHom B Bδ) : Bδ → Bδ :=
  CanExt.piExt emb emb dia

lemma piDia_def [ModalOp B] (emb : BoundedLatticeHom B Bδ) :
    piDia emb = CanExt.piExt emb emb dia := rfl

/-- `ModalOp` structure on `Bδ` given by `piDia emb`. -/
@[instance_reducible]
def piModalOp [ModalOp B] (emb : BoundedLatticeHom B Bδ) : ModalOp Bδ where
  dia := piDia emb

/-- `squigPiExt emb` is two-valued in `{⊥, ⊤}`. -/
theorem squigPiExt_eq_bot_or_eq_top [Subordination B] [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) (u v : Bδ) :
    squigPiExt emb u v = ⊥ ∨ squigPiExt emb u v = ⊤ :=
  CanExt.piExtBinaryOp_eq_bot_or_eq_top emb (toSquigArrow B).mem_bot_top u v

section SubordinationPiProperties

variable [Subordination B] [IsSubordinationAlgebra B]
  (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb]

/-- `squigPiExt emb` extends `(toSquigArrow B).squig` along `emb`. -/
@[simp, grind =] theorem squigPiExt_emb (a b : B) :
    squigPiExt emb (emb a) (emb b) = emb ((toSquigArrow B).squig a b) :=
  CanExt.piExtBinaryOp_emb emb
    (toSquigArrow B).squig_anti_left (toSquigArrow B).squig_mono_right a b

/-- `piSubord emb` faithfully extends `Subordination.subord` along `emb`. -/
@[grind =] theorem piSubord_emb_iff {a b : B} :
    piSubord emb (emb a) (emb b) ↔ subord a b := by
  rw [piSubord_iff, squigPiExt_emb, ← map_top emb,
    (CanExt.IsCanonicalExtension.injective (emb := emb)).eq_iff,
    toSquigArrow_squig_eq_top_iff]

/-- Complete join-reversing in the first coordinate of `squigPiExt emb` on arbitrary subsets
`S : Set Bδ` (including `S = ∅`). -/
theorem squigPiExt_sSup_left (S : Set Bδ) (v : Bδ) :
    squigPiExt emb (sSup S) v = ⨅ u ∈ S, squigPiExt emb u v :=
  CanExt.piExtBinaryOp_sSup_left emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top S v

/-- Indexed complete join-reversing in the first coordinate of `squigPiExt emb` (including empty
index types). -/
theorem squigPiExt_iSup_left {ι : Sort*} (u : ι → Bδ) (v : Bδ) :
    squigPiExt emb (⨆ i, u i) v = ⨅ i, squigPiExt emb (u i) v :=
  CanExt.piExtBinaryOp_iSup_left emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u v

/-- `squigPiExt emb ⊥ v = ⊤` for all `v : Bδ`. -/
@[simp, grind =] theorem squigPiExt_bot_left (v : Bδ) : squigPiExt emb ⊥ v = ⊤ :=
  CanExt.piExtBinaryOp_bot_left emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top v

/-- Binary join-reversing in the first coordinate of `squigPiExt emb`. -/
@[simp, grind =] theorem squigPiExt_sup_left (u₁ u₂ v : Bδ) :
    squigPiExt emb (u₁ ⊔ u₂) v = squigPiExt emb u₁ v ⊓ squigPiExt emb u₂ v :=
  CanExt.piExtBinaryOp_sup_left emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u₁ u₂ v

/-- Complete meet-preserving in the second coordinate of `squigPiExt emb` on arbitrary subsets
`T : Set Bδ` (including `T = ∅`). -/
theorem squigPiExt_sInf_right (u : Bδ) (T : Set Bδ) :
    squigPiExt emb u (sInf T) = ⨅ v ∈ T, squigPiExt emb u v :=
  CanExt.piExtBinaryOp_sInf_right emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u T

/-- Indexed complete meet-preserving in the second coordinate of `squigPiExt emb` (including empty
index types). -/
theorem squigPiExt_iInf_right {ι : Sort*} (u : Bδ) (v : ι → Bδ) :
    squigPiExt emb u (⨅ i, v i) = ⨅ i, squigPiExt emb u (v i) :=
  CanExt.piExtBinaryOp_iInf_right emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u v

/-- `squigPiExt emb u ⊤ = ⊤` for all `u : Bδ`. -/
@[simp, grind =] theorem squigPiExt_top_right (u : Bδ) : squigPiExt emb u ⊤ = ⊤ :=
  CanExt.piExtBinaryOp_top_right emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u

/-- Binary meet-preserving in the second coordinate of `squigPiExt emb`. -/
@[simp, grind =] theorem squigPiExt_inf_right (u v₁ v₂ : Bδ) :
    squigPiExt emb u (v₁ ⊓ v₂) = squigPiExt emb u v₁ ⊓ squigPiExt emb u v₂ :=
  CanExt.piExtBinaryOp_inf_right emb
    (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
    (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top u v₁ v₂

/-- Complete left-join distribution for `piSubord emb`. -/
theorem piSubord_sSup_left_iff {S : Set Bδ} {v : Bδ} :
    piSubord emb (sSup S) v ↔ ∀ u ∈ S, piSubord emb u v := by
  simp [piSubord_iff, squigPiExt_sSup_left]

/-- Indexed complete left-join distribution for `piSubord emb`. -/
theorem piSubord_iSup_left_iff {ι : Sort*} {u : ι → Bδ} {v : Bδ} :
    piSubord emb (⨆ i, u i) v ↔ ∀ i, piSubord emb (u i) v := by
  simp [piSubord_iff, squigPiExt_iSup_left]

/-- Complete right-meet distribution for `piSubord emb`. -/
theorem piSubord_sInf_right_iff {u : Bδ} {T : Set Bδ} :
    piSubord emb u (sInf T) ↔ ∀ v ∈ T, piSubord emb u v := by
  simp [piSubord_iff, squigPiExt_sInf_right]

/-- Indexed complete right-meet distribution for `piSubord emb`. -/
theorem piSubord_iInf_right_iff {ι : Sort*} {u : Bδ} {v : ι → Bδ} :
    piSubord emb u (⨅ i, v i) ↔ ∀ i, piSubord emb u (v i) := by
  simp [piSubord_iff, squigPiExt_iInf_right]

/-- `piSubord emb` satisfies all subordination axioms (`IsSubordination`) on `Bδ`. -/
theorem isSubordination_piSubord : IsSubordination (piSubord emb) where
  bot_subord_bot := squigPiExt_bot_left emb ⊥
  top_subord_top := squigPiExt_top_right emb ⊤
  subord_inf hv hw := by
    rw [piSubord_iff] at hv hw ⊢; rw [squigPiExt_inf_right, hv, hw, top_inf_eq]
  sup_subord hu hv := by
    rw [piSubord_iff] at hu hv ⊢; rw [squigPiExt_sup_left, hu, hv, top_inf_eq]
  subord_of_le {u₁ u₂ v₁ v₂} hu hsub hv := by
    rw [piSubord_iff] at hsub ⊢
    exact eq_top_iff.mpr (hsub.ge.trans
      ((CanExt.piExtBinaryOp_anti_left emb (toSquigArrow B).squig v₁ hu).trans
        (CanExt.piExtBinaryOp_mono_right emb (toSquigArrow B).squig u₁ hv)))

/-- `Subordination` structure on `Bδ` given by `piSubord emb`. -/
@[instance_reducible]
def piSubordination (emb : BoundedLatticeHom B Bδ) : Subordination Bδ where
  subord := piSubord emb

/-- Ultrafilter atom characterization of `piSubord emb u v`: $u \prec^\pi v$ holds iff for all
ultrafilters $U, V \in \mathrm{Spec}_{\mathrm{B}}(B)$, `atomOf emb U ≤ u` and
`(U, V) ∈ DualSpace.subordRel B` imply `atomOf emb V ≤ v`. -/
theorem piSubord_iff_forall_atomOf {u v : Bδ} :
    piSubord emb u v ↔
      ∀ U V : StoneSpectrum B, CanExt.atomOf emb U ≤ u →
        (U, V) ∈ DualSpace.subordRel B → CanExt.atomOf emb V ≤ v := by
  rw [piSubord_iff, squigPiExt_def,
    CanExt.piExtBinaryOp_eq_top_iff emb (toSquigArrow B).mem_bot_top
      (toSquigArrow B).sup_squig_eq (toSquigArrow B).bot_squig_bot
      (toSquigArrow B).squig_inf_eq (toSquigArrow B).top_squig_top]
  simp_rw [toSquigArrow_squig_eq_top_iff, ← DualSpace.mem_subordRel_iff_forall]

end SubordinationPiProperties

section ModalCanonicalExtension

variable [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
  (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb]

/-- Smoothness of `ModalOp.dia` in a modal subordination algebra: its $\sigma$- and
$\pi$-extensions on any canonical extension `Bδ` coincide (`sigmaDia emb = piDia emb`). -/
theorem sigmaDia_eq_piDia : sigmaDia emb = piDia emb :=
  CanExt.sigmaExt_eq_piExt emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup

/-- Pointwise evaluation of smoothness `sigmaDia emb u = piDia emb u`. -/
theorem sigmaDia_apply_eq_piDia_apply (u : Bδ) : sigmaDia emb u = piDia emb u :=
  congrFun (sigmaDia_eq_piDia emb) u

/-- `sigmaDia emb` extends `ModalOp.dia` along `emb`. -/
@[simp, grind =] theorem sigmaDia_emb (a : B) : sigmaDia emb (emb a) = emb (dia a) :=
  CanExt.sigmaExt_emb emb emb dia_mono a

/-- `piDia emb` extends `ModalOp.dia` along `emb`. -/
@[simp, grind =] theorem piDia_emb (a : B) : piDia emb (emb a) = emb (dia a) :=
  CanExt.piExt_emb emb emb dia_mono a

/-- Complete join preservation of `sigmaDia emb` over arbitrary subsets `S : Set Bδ` (including
`S = ∅`). -/
theorem sigmaDia_sSup (S : Set Bδ) :
    sigmaDia emb (sSup S) = ⨆ u ∈ S, sigmaDia emb u :=
  CanExt.sigmaExt_sSup emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup S

/-- Image-supremum form of complete join preservation for `sigmaDia emb`. -/
theorem sigmaDia_sSup_eq_sSup_image (S : Set Bδ) :
    sigmaDia emb (sSup S) = sSup (sigmaDia emb '' S) :=
  CanExt.sigmaExt_sSup_eq_sSup_image emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup S

/-- Indexed complete join preservation of `sigmaDia emb` (including empty index types). -/
theorem sigmaDia_iSup {ι : Sort*} (u : ι → Bδ) :
    sigmaDia emb (⨆ i, u i) = ⨆ i, sigmaDia emb (u i) :=
  CanExt.sigmaExt_iSup emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup u

/-- `sigmaDia emb` preserves `⊥`. -/
@[simp, grind =] theorem sigmaDia_bot : sigmaDia emb ⊥ = ⊥ :=
  CanExt.sigmaExt_bot emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup

/-- `sigmaDia emb` distributes over binary joins `⊔`. -/
@[simp, grind =] theorem sigmaDia_sup (u v : Bδ) :
    sigmaDia emb (u ⊔ v) = sigmaDia emb u ⊔ sigmaDia emb v :=
  CanExt.sigmaExt_sup emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup u v

/-- Complete join preservation of `piDia emb` over arbitrary subsets `S : Set Bδ` (by smoothness).
-/
theorem piDia_sSup (S : Set Bδ) :
    piDia emb (sSup S) = ⨆ u ∈ S, piDia emb u := by
  simp_rw [← sigmaDia_apply_eq_piDia_apply emb]; exact sigmaDia_sSup emb S

/-- Image-supremum form of complete join preservation for `piDia emb`. -/
theorem piDia_sSup_eq_sSup_image (S : Set Bδ) :
    piDia emb (sSup S) = sSup (piDia emb '' S) := by
  rw [← sigmaDia_eq_piDia emb]; exact sigmaDia_sSup_eq_sSup_image emb S

/-- Indexed complete join preservation of `piDia emb` (including empty index types). -/
theorem piDia_iSup {ι : Sort*} (u : ι → Bδ) :
    piDia emb (⨆ i, u i) = ⨆ i, piDia emb (u i) := by
  simp_rw [← sigmaDia_apply_eq_piDia_apply emb]; exact sigmaDia_iSup emb u

/-- `piDia emb` preserves `⊥`. -/
@[simp, grind =] theorem piDia_bot : piDia emb ⊥ = ⊥ := by
  rw [← sigmaDia_apply_eq_piDia_apply emb, sigmaDia_bot]

/-- `piDia emb` distributes over binary joins `⊔`. -/
@[simp, grind =] theorem piDia_sup (u v : Bδ) :
    piDia emb (u ⊔ v) = piDia emb u ⊔ piDia emb v := by
  simp_rw [← sigmaDia_apply_eq_piDia_apply emb]; exact sigmaDia_sup emb u v

/-- Every canonical extension `(Bδ, piSubord emb, piDia emb)` of a modal subordination algebra `B`
is itself a modal subordination algebra. -/
theorem isModalSubordinationAlgebra_canonicalExtension :
    @IsModalSubordinationAlgebra Bδ _ (piSubordination emb) (piModalOp emb) :=
  @isModalSubordinationAlgebra_iff Bδ _ (piSubordination emb) (piModalOp emb) |>.mpr
    ⟨@isSubordination_subord_iff Bδ _ (piSubordination emb) |>.mp
      (isSubordination_piSubord emb), piDia_bot emb, piDia_sup emb⟩

/-- Ultrafilter atom characterization of `sigmaDia emb`: `atomOf emb V ≤ sigmaDia emb u` holds iff
there exists `U : StoneSpectrum B` with `atomOf emb U ≤ u` and `(V, U)` in `modalRel B`. -/
theorem atomOf_le_sigmaDia_iff {V : StoneSpectrum B} {u : Bδ} :
    CanExt.atomOf emb V ≤ sigmaDia emb u ↔
      ∃ U : StoneSpectrum B, CanExt.atomOf emb U ≤ u ∧
        (V, U) ∈ DualSpace.modalRel B :=
  CanExt.atomOf_le_sigmaExt_iff emb emb
    IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup

/-- Ultrafilter atom characterization of `piDia emb`. -/
theorem atomOf_le_piDia_iff {V : StoneSpectrum B} {u : Bδ} :
    CanExt.atomOf emb V ≤ piDia emb u ↔
      ∃ U : StoneSpectrum B, CanExt.atomOf emb U ≤ u ∧
        (V, U) ∈ DualSpace.modalRel B := by
  rw [← sigmaDia_apply_eq_piDia_apply emb]; exact atomOf_le_sigmaDia_iff emb

end ModalCanonicalExtension

end AlgebraicCanonicalExtension

/-! ### Relational canonical extension on `Set (StoneSpectrum B)` and equivalence -/

section RelationalCanonicalExtension

/-- Relational subordination $\prec^\circ$ on the power-set algebra $B^\circ =
\mathcal{P}(\mathrm{Spec}_{\mathrm{B}}(B))$ defined by $U \prec^\circ V \iff R[U] \subseteq V$. -/
def circSubord (B : Type*) [BooleanAlgebra B] [Subordination B]
    (U V : Set (StoneSpectrum B)) : Prop :=
  (DualSpace.subordRel B).image U ⊆ V

lemma circSubord_def (B : Type*) [BooleanAlgebra B] [Subordination B]
    (U V : Set (StoneSpectrum B)) :
    circSubord B U V = ((DualSpace.subordRel B).image U ⊆ V) := rfl

@[simp, grind =] lemma circSubord_iff {B : Type*} [BooleanAlgebra B] [Subordination B]
    {U V : Set (StoneSpectrum B)} :
    circSubord B U V ↔ (DualSpace.subordRel B).image U ⊆ V := Iff.rfl

/-- Relational possibility $\Diamond^\circ$ on $B^\circ =
\mathcal{P}(\mathrm{Spec}_{\mathrm{B}}(B))$ defined by $\Diamond^\circ U = R'^{-1}[U]$. -/
def circDia (B : Type*) [BooleanAlgebra B] [ModalOp B]
    (U : Set (StoneSpectrum B)) : Set (StoneSpectrum B) :=
  (DualSpace.modalRel B).preimage U

lemma circDia_def (B : Type*) [BooleanAlgebra B] [ModalOp B]
    (U : Set (StoneSpectrum B)) : circDia B U = (DualSpace.modalRel B).preimage U := rfl

@[simp, grind =] lemma mem_circDia_iff {B : Type*} [BooleanAlgebra B] [ModalOp B]
    {U : Set (StoneSpectrum B)} {x : StoneSpectrum B} :
    x ∈ circDia B U ↔ ∃ y ∈ U, (x, y) ∈ DualSpace.modalRel B := Iff.rfl

/-- `circSubord B` satisfies `IsSubordination` on `Set (StoneSpectrum B)`. -/
theorem isSubordination_circSubord (B : Type*) [BooleanAlgebra B] [Subordination B] :
    IsSubordination (circSubord B) where
  bot_subord_bot := by simp [circSubord]
  top_subord_top := by simp [circSubord]
  subord_inf hUV hUW := Set.subset_inter hUV hUW
  sup_subord hUW hVW := by
    rw [circSubord_iff, SetRel.image_union]; exact Set.union_subset hUW hVW
  subord_of_le hU₁₂ hU₂V₁ hV₁₂ := (SetRel.image_subset_image hU₁₂).trans (hU₂V₁.trans hV₁₂)

/-- `circDia B` maps `∅` to `∅`. -/
@[simp, grind =] theorem circDia_empty (B : Type*) [BooleanAlgebra B] [ModalOp B] :
    circDia B ∅ = ∅ := by ext x; simp

/-- `circDia B` distributes over binary unions. -/
@[simp, grind =] theorem circDia_union (B : Type*) [BooleanAlgebra B] [ModalOp B]
    (U V : Set (StoneSpectrum B)) :
    circDia B (U ∪ V) = circDia B U ∪ circDia B V :=
  SetRel.preimage_union (DualSpace.modalRel B) U V

/-- `circDia B` distributes over arbitrary set unions. -/
theorem circDia_sUnion (B : Type*) [BooleanAlgebra B] [ModalOp B]
    (S : Set (Set (StoneSpectrum B))) :
    circDia B (⋃₀ S) = ⋃ U ∈ S, circDia B U :=
  SetRel.preimage_sUnion (DualSpace.modalRel B) S

/-- `circDia B` distributes over indexed unions. -/
theorem circDia_iUnion {ι : Sort*} (B : Type*) [BooleanAlgebra B] [ModalOp B]
    (U : ι → Set (StoneSpectrum B)) :
    circDia B (⋃ i, U i) = ⋃ i, circDia B (U i) :=
  SetRel.preimage_iUnion (DualSpace.modalRel B) U

/-- `Subordination` structure on `Set (StoneSpectrum B)` given by `circSubord B`. -/
@[instance_reducible]
def circSubordination (B : Type*) [BooleanAlgebra B] [Subordination B] :
    Subordination (Set (StoneSpectrum B)) where
  subord := circSubord B

/-- `ModalOp` structure on `Set (StoneSpectrum B)` given by `circDia B`. -/
@[instance_reducible]
def circModalOp (B : Type*) [BooleanAlgebra B] [ModalOp B] :
    ModalOp (Set (StoneSpectrum B)) where
  dia := circDia B

/-- `(Set (StoneSpectrum B), circSubord B, circDia B)` is a modal subordination algebra. -/
theorem isModalSubordinationAlgebra_set_stoneSpectrum (B : Type*) [BooleanAlgebra B]
    [Subordination B] [ModalOp B] :
    @IsModalSubordinationAlgebra (Set (StoneSpectrum B)) _
      (circSubordination B) (circModalOp B) :=
  @isModalSubordinationAlgebra_iff (Set (StoneSpectrum B)) _
    (circSubordination B) (circModalOp B) |>.mpr
    ⟨@isSubordination_subord_iff (Set (StoneSpectrum B)) _ (circSubordination B) |>.mp
      (isSubordination_circSubord B), circDia_empty B, circDia_union B⟩

/-- Forgetful-functor compatibility for subordination: restricting `circSubord B` to clopen
subsets recovers `clopenSubord (DualSpace.subordRel B)`. -/
theorem circSubord_coe_clopen_iff {B : Type*} [BooleanAlgebra B] [Subordination B]
    (K₁ K₂ : TopologicalSpace.Clopens (StoneSpectrum B)) :
    circSubord B (K₁ : Set (StoneSpectrum B)) (K₂ : Set (StoneSpectrum B)) ↔
      clopenSubord (DualSpace.subordRel B) K₁ K₂ := Iff.rfl

/-- Forgetful-functor compatibility for possibility: applying `circDia B` to the underlying set of
a clopen subset agrees with `clopenDia (DualSpace.modalRel B) _`. -/
theorem circDia_coe_clopen {B : Type*} [BooleanAlgebra B] [Subordination B] [ModalOp B]
    [IsModalSubordinationAlgebra B] (K : TopologicalSpace.Clopens (StoneSpectrum B)) :
    circDia B (K : Set (StoneSpectrum B)) =
      (clopenDia (DualSpace.modalRel B) (DualSpace.isClopenModalRel_modalRel B) K :
        Set (StoneSpectrum B)) := rfl

/-- For the Stone power-set canonical extension `StoneSpectrum.setEmbedding B`, each ultrafilter
atom `CanExt.atomOf (StoneSpectrum.setEmbedding B) U` equals the singleton `{U}`. -/
@[simp, grind =]
theorem atomOf_setEmbedding {B : Type*} [BooleanAlgebra B] (U : StoneSpectrum B) :
    CanExt.atomOf (StoneSpectrum.setEmbedding B) U = {U} :=
  (CanExt.singleton_eq_biInf_setEmbedding U).symm

/-- For `emb = StoneSpectrum.setEmbedding B`, `CanExt.stoneSetOrderIso` is the identity
order isomorphism on `Set (StoneSpectrum B)`. -/
@[simp, grind =] theorem stoneSetOrderIso_setEmbedding_eq_refl (B : Type*) [BooleanAlgebra B] :
    CanExt.stoneSetOrderIso (StoneSpectrum.setEmbedding B) =
      OrderIso.refl (Set (StoneSpectrum B)) := by
  ext S U; simp [CanExt.stoneSetOrderIso_apply]

/-- Commutativity of the canonical-extension and Stone-duality diagram: composing Stone's clopen
representation `StoneSpectrum.clopensOrderIso B`, the forgetful clopen-to-subset coercion into
`Set (StoneSpectrum B)`, and `CanExt.stoneSetOrderIso emb` recovers `emb`. -/
@[grind =] theorem stoneSetOrderIso_coe_clopensOrderIso {B Bδ : Type*} [BooleanAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (a : B) :
    CanExt.stoneSetOrderIso emb
        ((StoneSpectrum.clopensOrderIso B a : TopologicalSpace.Clopens (StoneSpectrum B)) :
          Set (StoneSpectrum B)) =
      emb a :=
  CanExt.stoneSetOrderIso_setEmbedding emb a

section EquivalenceTheorem

variable {B Bδ : Type*} [BooleanAlgebra B] [Subordination B] [CompleteBooleanAlgebra Bδ]

/-- For any canonical extension `emb : BoundedLatticeHom B Bδ` of a subordination algebra `B`,
`(CanExt.stoneSetOrderIso emb).symm` intertwines `piSubord emb` with `circSubord B`. -/
theorem piSubord_iff_circSubord_stoneSetOrderIso_symm [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb] {u v : Bδ} :
    piSubord emb u v ↔
      circSubord B ((CanExt.stoneSetOrderIso emb).symm u)
        ((CanExt.stoneSetOrderIso emb).symm v) := by
  rw [piSubord_iff_forall_atomOf emb, circSubord_iff]
  refine ⟨fun h V ⟨U, hUu, hUV⟩ ↦ CanExt.mem_stoneSetOrderIso_symm_iff.mpr
      (h U V (CanExt.mem_stoneSetOrderIso_symm_iff.mp hUu) hUV),
    fun h U V hUu hUV ↦ CanExt.mem_stoneSetOrderIso_symm_iff.mp <|
      h ⟨U, CanExt.mem_stoneSetOrderIso_symm_iff.mpr hUu, hUV⟩⟩

/-- Forward intertwining of `circSubord B` and `piSubord emb` along
`CanExt.stoneSetOrderIso emb : Set (StoneSpectrum B) ≃o Bδ`. -/
@[grind =] theorem piSubord_stoneSetOrderIso_iff [IsSubordinationAlgebra B]
    (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb]
    {U V : Set (StoneSpectrum B)} :
    piSubord emb (CanExt.stoneSetOrderIso emb U)
        (CanExt.stoneSetOrderIso emb V) ↔
      circSubord B U V := by
  rw [piSubord_iff_circSubord_stoneSetOrderIso_symm emb, OrderIso.symm_apply_apply,
    OrderIso.symm_apply_apply]

variable (B) in
/-- Literal equality `piSubord (StoneSpectrum.setEmbedding B) = circSubord B` on the Stone
power-set canonical extension `Set (StoneSpectrum B)`. -/
theorem piSubord_setEmbedding_eq_circSubord [IsSubordinationAlgebra B] :
    piSubord (StoneSpectrum.setEmbedding B) = circSubord B := by
  ext U V
  have h := piSubord_stoneSetOrderIso_iff (StoneSpectrum.setEmbedding B) (U := U) (V := V)
  rwa [stoneSetOrderIso_setEmbedding_eq_refl, OrderIso.refl_apply, OrderIso.refl_apply] at h

section ModalEquivalence

variable [ModalOp B] [IsModalSubordinationAlgebra B]

/-- For any canonical extension `emb : BoundedLatticeHom B Bδ` of a modal subordination algebra
`B`, `(CanExt.stoneSetOrderIso emb).symm` intertwines `sigmaDia emb` with `circDia B`. -/
theorem stoneSetOrderIso_symm_sigmaDia (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (u : Bδ) :
    (CanExt.stoneSetOrderIso emb).symm (sigmaDia emb u) =
      circDia B ((CanExt.stoneSetOrderIso emb).symm u) := by
  ext V
  rw [CanExt.mem_stoneSetOrderIso_symm_iff, atomOf_le_sigmaDia_iff emb, mem_circDia_iff]
  exact exists_congr fun U ↦ and_congr_left fun _ ↦
    CanExt.mem_stoneSetOrderIso_symm_iff.symm

/-- For any canonical extension `emb : BoundedLatticeHom B Bδ` of a modal subordination algebra
`B`, `(CanExt.stoneSetOrderIso emb).symm` intertwines `piDia emb` with `circDia B`. -/
@[simp, grind =] theorem stoneSetOrderIso_symm_piDia (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (u : Bδ) :
    (CanExt.stoneSetOrderIso emb).symm (piDia emb u) =
      circDia B ((CanExt.stoneSetOrderIso emb).symm u) := by
  rw [← sigmaDia_apply_eq_piDia_apply emb, stoneSetOrderIso_symm_sigmaDia]

/-- Forward intertwining of `circDia B` and `piDia emb` along
`CanExt.stoneSetOrderIso emb : Set (StoneSpectrum B) ≃o Bδ`. -/
@[grind =] theorem stoneSetOrderIso_circDia (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (U : Set (StoneSpectrum B)) :
    CanExt.stoneSetOrderIso emb (circDia B U) =
      piDia emb (CanExt.stoneSetOrderIso emb U) := by
  apply (CanExt.stoneSetOrderIso emb).symm.injective
  rw [OrderIso.symm_apply_apply, stoneSetOrderIso_symm_piDia, OrderIso.symm_apply_apply]

/-- Forward intertwining of `circDia B` and `sigmaDia emb` along
`CanExt.stoneSetOrderIso emb : Set (StoneSpectrum B) ≃o Bδ`. -/
theorem stoneSetOrderIso_circDia_eq_sigmaDia (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (U : Set (StoneSpectrum B)) :
    CanExt.stoneSetOrderIso emb (circDia B U) =
      sigmaDia emb (CanExt.stoneSetOrderIso emb U) := by
  rw [stoneSetOrderIso_circDia, sigmaDia_apply_eq_piDia_apply]

variable (B) in
/-- Literal equality `piDia (StoneSpectrum.setEmbedding B) = circDia B` on the Stone power-set
canonical extension `Set (StoneSpectrum B)`. -/
theorem piDia_setEmbedding_eq_circDia :
    piDia (StoneSpectrum.setEmbedding B) = circDia B := by
  funext U
  have h := (stoneSetOrderIso_circDia (StoneSpectrum.setEmbedding B) U).symm
  rwa [stoneSetOrderIso_setEmbedding_eq_refl, OrderIso.refl_apply, OrderIso.refl_apply] at h

variable (B) in
/-- Literal equality `sigmaDia (StoneSpectrum.setEmbedding B) = circDia B` on the Stone power-set
canonical extension `Set (StoneSpectrum B)`. -/
theorem sigmaDia_setEmbedding_eq_circDia :
    sigmaDia (StoneSpectrum.setEmbedding B) = circDia B :=
  (sigmaDia_eq_piDia (StoneSpectrum.setEmbedding B)).trans (piDia_setEmbedding_eq_circDia B)

end ModalEquivalence

end EquivalenceTheorem

end RelationalCanonicalExtension

/-! ### Non-degenerate witnesses and topological sharpness checks -/

section Witnesses

open scoped Examples.ShiftSubord Examples.UpperModal in
/-- Concrete non-degenerate `IsBirelationalStoneSpace` witness on `StoneSpectrum (Bool × Bool)`
induced by `Bool × Bool` with shift subordination and upper-triangular modality, where the
spectrum is nontrivial and `subordRel`, `modalRel`, and `SetRel.id` are pairwise distinct. -/
theorem exists_nontrivial_birelationalStoneSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (R R' : SetRel X X),
      IsBirelationalStoneSpace X R R' ∧ R ≠ SetRel.id ∧ R' ≠ SetRel.id ∧ R ≠ R' := by
  have _ : IsModalSubordinationAlgebra (Bool × Bool) :=
    boolProd_shiftSubord_upperModal_witness.1
  let P₁ : Order.PFilter (Bool × Bool) := Order.PFilter.principal (true, false)
  let P₂ : Order.PFilter (Bool × Bool) := Order.PFilter.principal (false, true)
  have hP₁ : P₁.IsPrime := StoneSpectrum.isUltrafilter_principal_bool_prod.isPrime
  have hP₂ : P₂.IsPrime := Order.PFilter.IsUltrafilter.isPrime
    ⟨Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp [P₂]), fun ⟨b₁, b₂⟩ ↦ by
      cases b₂
      · exact Or.inr (Order.PFilter.mem_principal.mpr ⟨bot_le, le_rfl⟩)
      · exact Or.inl (Order.PFilter.mem_principal.mpr ⟨bot_le, le_rfl⟩)⟩
  let u₁ : StoneSpectrum (Bool × Bool) := ⟨P₁, hP₁⟩
  let u₂ : StoneSpectrum (Bool × Bool) := ⟨P₂, hP₂⟩
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have hmem : (true, false) ∈ u₁ := Order.PFilter.mem_principal.mpr le_rfl
    rw [heq] at hmem
    exact absurd (Order.PFilter.mem_principal.mp hmem) (by decide)
  have hnot_u11 : (u₁, u₁) ∉ DualSpace.subordRel (Bool × Bool) := by
    rw [DualSpace.mem_subordRel_iff_forall]; push Not
    refine ⟨(true, false), Order.PFilter.mem_principal.mpr le_rfl, (false, true),
      fun _ ↦ rfl, fun hmem ↦ absurd (Order.PFilter.mem_principal.mp hmem) (by decide)⟩
  refine ⟨StoneSpectrum (Bool × Bool), inferInstance, ⟨⟨u₁, u₂, hu_ne⟩⟩,
    DualSpace.subordRel (Bool × Bool), DualSpace.modalRel (Bool × Bool),
    inferInstance, fun hR ↦ hnot_u11 (hR ▸ rfl), fun hR' ↦ ?_, fun hRR' ↦ ?_⟩
  · have h12 : (u₁, u₂) ∈ DualSpace.modalRel (Bool × Bool) := fun a ha ↦ by
      have ha2 : a.2 = true := eq_top_iff.mpr (Order.PFilter.mem_principal.mp ha).2
      exact Order.PFilter.mem_principal.mpr ⟨by simp [ha2], bot_le⟩
    rw [hR'] at h12
    exact hu_ne h12
  · have h11 : (u₁, u₁) ∈ DualSpace.modalRel (Bool × Bool) := fun a ha ↦ by
      have ha1 : a.1 = true := eq_top_iff.mpr (Order.PFilter.mem_principal.mp ha).1
      exact Order.PFilter.mem_principal.mpr ⟨by simp [ha1], bot_le⟩
    exact hnot_u11 (hRR' ▸ h11)

/-- Separation witness on the Cantor Stone space `ℕ → Bool`: there exists a relation `R'` that
satisfies `Rel.IsClosedRel` yet fails `Rel.IsClopenModalRel` (confirming that the clopen
modal condition is strictly stronger than closedness on infinite Stone spaces). -/
theorem exists_stoneSpace_isClosedRel_not_isClopenModalRel :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TotallyDisconnectedSpace X) (R' : SetRel X X),
      Rel.IsClosedRel R' ∧ ¬ Rel.IsClopenModalRel R' := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  let R' : SetRel (ℕ → Bool) (ℕ → Bool) := {x₀} ×ˢ Set.univ
  have hR'closed : IsClosed (R' : Set ((ℕ → Bool) × (ℕ → Bool))) :=
    isClosed_singleton.prod isClosed_univ
  refine ⟨ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance, R',
    Rel.isClosedRel_of_isClosed hR'closed, fun hmodal ↦ ?_⟩
  have hUcl : IsClopen ({f : ℕ → Bool | f 0 = true} : Set (ℕ → Bool)) :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)
  have hpre : R'.preimage {f : ℕ → Bool | f 0 = true} = {x₀} := by
    ext f
    simp only [R', SetRel.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ⟨fun _ ↦ true, rfl, hf⟩⟩
  have hopen : IsOpen ({x₀} : Set (ℕ → Bool)) :=
    hpre ▸ (hmodal.isClopen_preimage hUcl).isOpen
  have hnhds := hopen.mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hnhds
  let n : ℕ := hIfin.toFinset.sup id + 1
  have hnI : n ∉ I := fun hn ↦ Nat.lt_irrefl _ <|
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hn))
  let y : ℕ → Bool := Function.update x₀ n true
  have hy_mem : y ∈ (I : Set ℕ).pi t := fun i hi ↦ by
    have hne : i ≠ n := fun h ↦ hnI (h ▸ hi)
    simpa [y, hne] using mem_of_mem_nhds (ht i)
  have htrue : y n = x₀ n := congrFun (Set.mem_singleton_iff.mp (hsub hy_mem)) n
  simp [y, x₀] at htrue

end Witnesses

end SubordinationAlgebra

end Papers.arxiv_2206_05509
