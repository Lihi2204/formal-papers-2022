module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglong Song, Jinbo Yang, "Strongly
   Continuous Domains", arXiv:2211.07163, https://arxiv.org/abs/2211.07163, DOI:
   https://doi.org/10.46298/entics.10312. Original paper copyright (c) 2022 Y. Song, J. Yang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.CompleteSemilattice
public import Mathlib.Order.PFilter

/-!
# Core Definitions for Strongly Continuous Domains

This module defines the topological and order-theoretic structures studied in Yinglong Song and
Jinbo Yang, *Strongly Continuous Domains* (`arXiv:2211.07163`):

1. **Strongly Scott open sets and the strong Scott topology**: `IsStronglyScottOpen`,
   `strongScott`, the mixin `IsStrongScott`, and the canonical type synonym `WithStrongScott`.
2. **Strongly continuous preorders and domains**: `IsStronglyContinuous` defined via the $C$-space
   property of `WithStrongScott`.
3. **Xu--Mao local way-below and strong way-below relations**: `LocalWayBelow`,
   `IsLocalStronglyContinuous`, `StrongWayBelow`, and the lower and upper cones
   `strongWayBelowIic` ($\Downarrow_s x$) and `strongWayBelowIoi` ($\Uparrow_s x$).
4. **Strong Scott open filters, strong Lawson topology, and strongly Scott-continuous maps**:
   `strongScottOpenFilters` ($\mathrm{SOFilt}(L)$), `strongLawson` ($\lambda_s(L)$),
   `IsStrongLawson`, `WithStrongLawson`, and `StronglyScottContinuous`.

## Main declarations

- `Papers.arxiv_2211_07163.IsStronglyScottOpen`, `Papers.arxiv_2211_07163.strongScott`,
  `Papers.arxiv_2211_07163.IsStrongScott`, `Papers.arxiv_2211_07163.WithStrongScott`.
- `Papers.arxiv_2211_07163.IsStronglyContinuous`,
  `Papers.arxiv_2211_07163.LocalWayBelow`, `Papers.arxiv_2211_07163.IsLocalStronglyContinuous`,
  `Papers.arxiv_2211_07163.StrongWayBelow`, `Papers.arxiv_2211_07163.strongWayBelowIic`,
  `Papers.arxiv_2211_07163.strongWayBelowIoi`.
- `Papers.arxiv_2211_07163.strongScottOpenFilters`, `Papers.arxiv_2211_07163.strongLawson`,
  `Papers.arxiv_2211_07163.IsStrongLawson`, `Papers.arxiv_2211_07163.WithStrongLawson`,
  `Papers.arxiv_2211_07163.StronglyScottContinuous`.

## Source correspondence

Formalized from `Strongly_continuous_domains.tex`
(`arXiv:2211.07163`):

- Section 2, Definition 4 ($\sigma^s(L)$ and $\sigma_s(L)$, lines 123--128):
  `biInter_Ici_eq_Ici_of_isLUB`, `IsStronglyScottOpen`, `isStronglyScottOpen_iff_directedSup`,
  `IsStronglyScottOpen.inter`, `strongScott`, `isTopologicalBasis_isStronglyScottOpen`,
  `IsStrongScott`, `WithStrongScott`.
- Section 3, Definition 5 (lines 145--146): `IsStronglyContinuous`,
  `isStronglyContinuous_iff`, `isStronglyContinuous_iff_isCSpace`.
- Section 3, Definition 6 (Xu--Mao local way-below, lines 150--151): `LocalWayBelow`,
  `IsLocalStronglyContinuous`.
- Section 3, Definition 7 ($\ll_s$, $\Downarrow_s x$, and $\Uparrow_s x$, lines 153--165):
  `StrongWayBelow`, `strongWayBelow_iff_directedSup`, `strongWayBelowIic`, `strongWayBelowIoi`.
- Section 4, Definition 8 ($\mathrm{SOFilt}(L)$, lines 347--349): `strongScottOpenFilters`,
  `mem_strongScottOpenFilters_iff_exists_pfilter`.
- Section 4, Definition 9 ($\lambda_s(L)$, lines 413--415) and strongly Scott-continuous functions
  (line 441): `strongLawson`, `IsStrongLawson`, `WithStrongLawson`, `StronglyScottContinuous`.
-/

public section

namespace Papers.arxiv_2211_07163

open Order Topology Set Filter TopologicalSpace
open scoped Topology

/-! ### 1. Strongly Scott Open Sets and the Strong Scott Topology -/

/-- If `u` is a least upper bound of `D` in a preorder `L`, then the intersection of the principal
upper cones `Set.Ici d` over `d ∈ D` equals `Set.Ici u`. -/
theorem biInter_Ici_eq_Ici_of_isLUB {L : Type*} [Preorder L] {D : Set L} {u : L}
    (h : IsLUB D u) : (⋂ d ∈ D, Ici d) = Ici u := by
  ext y
  simp only [mem_iInter, mem_Ici]
  exact ⟨fun hy ↦ h.2 hy, fun huy d hd ↦ (h.1 hd).trans huy⟩

section StronglyScottOpen

variable {L : Type*} [Preorder L]

/-- A subset `U` of a preorder `L` is *strongly Scott open* (`U ∈ σ^s(L)`) if `U` is an upper set
and for every nonempty upward-directed set `D ⊆ L` and `x : L`, `(⋂ d ∈ D, Ici d) ∩ Ici x ⊆ U`
implies `Ici d ∩ Ici x ⊆ U` for some `d ∈ D`. -/
def IsStronglyScottOpen (U : Set L) : Prop :=
  IsUpperSet U ∧
    ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : L,
      (⋂ d ∈ D, Ici d) ∩ Ici x ⊆ U → ∃ d ∈ D, Ici d ∩ Ici x ⊆ U

/-- Unfolding equation for `IsStronglyScottOpen`. -/
theorem isStronglyScottOpen_def (U : Set L) :
    IsStronglyScottOpen U =
      (IsUpperSet U ∧
        ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : L,
          (⋂ d ∈ D, Ici d) ∩ Ici x ⊆ U → ∃ d ∈ D, Ici d ∩ Ici x ⊆ U) := by
  rfl

/-- Characterization of `IsStronglyScottOpen`. -/
@[grind =]
theorem isStronglyScottOpen_iff {U : Set L} :
    IsStronglyScottOpen U ↔
      IsUpperSet U ∧
        ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : L,
          (⋂ d ∈ D, Ici d) ∩ Ici x ⊆ U → ∃ d ∈ D, Ici d ∩ Ici x ⊆ U := by
  rfl

/-- Every strongly Scott open set is an upper set. -/
theorem IsStronglyScottOpen.isUpperSet {U : Set L} (hU : IsStronglyScottOpen U) :
    IsUpperSet U :=
  hU.1

/-- In a directed-complete preorder `L`, `IsStronglyScottOpen U` is equivalent to requiring
`Ici (Order.directedSup D hne hdir) ∩ Ici x ⊆ U → ∃ d ∈ D, Ici d ∩ Ici x ⊆ U` for all nonempty
directed `D` and `x : L`. -/
theorem isStronglyScottOpen_iff_directedSup [IsDirectedComplete L] {U : Set L} :
    IsStronglyScottOpen U ↔
      IsUpperSet U ∧
        ∀ ⦃D : Set L⦄ (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (x : L),
          Ici (directedSup D hne hdir) ∩ Ici x ⊆ U → ∃ d ∈ D, Ici d ∩ Ici x ⊆ U := by
  rw [isStronglyScottOpen_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h D hne hdir x hsub
    rw [← biInter_Ici_eq_Ici_of_isLUB (isLUB_directedSup hne hdir)] at hsub
    exact h hne hdir x hsub
  · intro h D hne hdir x hsub
    rw [biInter_Ici_eq_Ici_of_isLUB (isLUB_directedSup hne hdir)] at hsub
    exact h hne hdir x hsub

/-- The whole space `Set.univ` is strongly Scott open in every preorder. -/
theorem isStronglyScottOpen_univ : IsStronglyScottOpen (univ : Set L) :=
  ⟨isUpperSet_univ, fun _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, subset_univ _⟩⟩

/-- The intersection of two strongly Scott open sets is strongly Scott open. -/
theorem IsStronglyScottOpen.inter {U V : Set L} (hU : IsStronglyScottOpen U)
    (hV : IsStronglyScottOpen V) : IsStronglyScottOpen (U ∩ V) := by
  refine ⟨hU.1.inter hV.1, fun D hDne hDdir x hsub ↦ ?_⟩
  obtain ⟨d₁, hd₁D, hd₁U⟩ := hU.2 hDne hDdir x (hsub.trans inter_subset_left)
  obtain ⟨d₂, hd₂D, hd₂V⟩ := hV.2 hDne hDdir x (hsub.trans inter_subset_right)
  obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
  refine ⟨d, hdD, fun y ⟨hdy, hxy⟩ ↦ ?_⟩
  exact ⟨hd₁U ⟨hd₁d.trans hdy, hxy⟩, hd₂V ⟨hd₂d.trans hdy, hxy⟩⟩

end StronglyScottOpen

/-- The *strong Scott topology* `strongScott L` ($\sigma_s(L)$) on a preorder `L`, generated by
the basis `{U : Set L | IsStronglyScottOpen U}`. -/
@[expose, instance_reducible]
def strongScott (L : Type*) [Preorder L] : TopologicalSpace L :=
  generateFrom {U : Set L | IsStronglyScottOpen U}

/-- Unfolding equation for `strongScott`. -/
theorem strongScott_def (L : Type*) [Preorder L] :
    strongScott L = generateFrom {U : Set L | IsStronglyScottOpen U} :=
  rfl

/-- The family `{U : Set L | IsStronglyScottOpen U}` forms a topological basis for
`strongScott L`. -/
theorem isTopologicalBasis_isStronglyScottOpen {L : Type*} [Preorder L] :
    IsTopologicalBasis (t := strongScott L) {U : Set L | IsStronglyScottOpen U} :=
  @IsTopologicalBasis.mk L (strongScott L) {U : Set L | IsStronglyScottOpen U}
    (fun t₁ ht₁ t₂ ht₂ _ hx ↦ ⟨t₁ ∩ t₂, ht₁.inter ht₂, hx, Subset.rfl⟩)
    (univ_subset_iff.mp fun _ hx ↦ mem_sUnion.mpr ⟨univ, isStronglyScottOpen_univ, hx⟩)
    rfl

/-- Every strongly Scott open set is open in `strongScott L`. -/
theorem isOpen_strongScott_of_isStronglyScottOpen {L : Type*} [Preorder L] {U : Set L}
    (hU : IsStronglyScottOpen U) : IsOpen[strongScott L] U :=
  GenerateOpen.basic U hU

/-- Predicate asserting that an ordered topological space `L` carries its strong Scott topology
`strongScott L`. -/
class IsStrongScott (L : Type*) [Preorder L] [TopologicalSpace L] : Prop where
  /-- The topology coincides with `strongScott L`. -/
  topology_eq_strongScott : ‹TopologicalSpace L› = strongScott L

/-- Type synonym equipping a preorder `L` with its strong Scott topology `strongScott L`. -/
@[expose]
def WithStrongScott (L : Type*) := L

namespace WithStrongScott

variable {L : Type*}

/-- Identity equivalence from `L` to `WithStrongScott L`. -/
@[expose, match_pattern]
def toStrongScott : L ≃ WithStrongScott L := Equiv.refl _

/-- Identity equivalence from `WithStrongScott L` to `L`. -/
@[expose, match_pattern]
def ofStrongScott : WithStrongScott L ≃ L := Equiv.refl _

@[simp]
theorem toStrongScott_symm_eq : (@toStrongScott L).symm = ofStrongScott := rfl

@[simp]
theorem ofStrongScott_symm_eq : (@ofStrongScott L).symm = toStrongScott := rfl

@[simp]
theorem toStrongScott_ofStrongScott (a : WithStrongScott L) :
    toStrongScott (ofStrongScott a) = a := rfl

@[simp]
theorem ofStrongScott_toStrongScott (a : L) : ofStrongScott (toStrongScott a) = a := rfl

/-- Injectivity of `WithStrongScott.toStrongScott`. -/
theorem toStrongScott_inj {a b : L} : toStrongScott a = toStrongScott b ↔ a = b := Iff.rfl

/-- Injectivity of `WithStrongScott.ofStrongScott`. -/
theorem ofStrongScott_inj {a b : WithStrongScott L} :
    ofStrongScott a = ofStrongScott b ↔ a = b := Iff.rfl

/-- Recursor for `WithStrongScott`. -/
@[expose, cases_eliminator, induction_eliminator]
protected def rec {motive : WithStrongScott L → Sort*}
    (h : ∀ a, motive (toStrongScott a)) : ∀ a, motive a :=
  fun a ↦ h (ofStrongScott a)

/-- `WithStrongScott L` inherits `Nonempty` from `L`. -/
instance instNonempty [Nonempty L] : Nonempty (WithStrongScott L) := ‹Nonempty L›

/-- `WithStrongScott L` inherits `Inhabited` from `L`. -/
instance instInhabited [Inhabited L] : Inhabited (WithStrongScott L) := ‹Inhabited L›

/-- `WithStrongScott L` inherits `Nontrivial` from `L`. -/
instance instNontrivial [Nontrivial L] : Nontrivial (WithStrongScott L) := ‹Nontrivial L›

/-- Preorder instance on `WithStrongScott L` inherited from `L`. -/
instance instPreorder [Preorder L] : Preorder (WithStrongScott L) := ‹Preorder L›

/-- Partial-order instance on `WithStrongScott L` inherited from `L`. -/
instance instPartialOrder [PartialOrder L] : PartialOrder (WithStrongScott L) :=
  ‹PartialOrder L›

/-- Bottom-element instance on `WithStrongScott L` inherited from `L`. -/
instance instOrderBot [Preorder L] [OrderBot L] : OrderBot (WithStrongScott L) :=
  ‹OrderBot L›

/-- Join-semilattice instance on `WithStrongScott L` inherited from `L`. -/
instance instSemilatticeSup [SemilatticeSup L] : SemilatticeSup (WithStrongScott L) :=
  ‹SemilatticeSup L›

/-- The strong Scott topological space instance on `WithStrongScott L`. -/
instance instTopologicalSpace [Preorder L] : TopologicalSpace (WithStrongScott L) :=
  strongScott (WithStrongScott L)

/-- `WithStrongScott L` carries the strong Scott topology. -/
instance instIsStrongScott [Preorder L] : IsStrongScott (WithStrongScott L) := ⟨rfl⟩

/-- Directed-completeness on `WithStrongScott L` inherited from `L`. -/
instance instIsDirectedComplete [Preorder L] [IsDirectedComplete L] :
    IsDirectedComplete (WithStrongScott L) :=
  ‹IsDirectedComplete L›

/-- Complete-semilattice structure on `WithStrongScott L` inherited from `L`. -/
instance instIsCompleteSemilattice [Preorder L] [IsCompleteSemilattice L] :
    IsCompleteSemilattice (WithStrongScott L) :=
  ‹IsCompleteSemilattice L›

/-- Continuous-preorder structure on `WithStrongScott L` inherited from `L`. -/
instance instIsContinuousPreorder [Preorder L] [IsContinuousPreorder L] :
    IsContinuousPreorder (WithStrongScott L) :=
  ‹IsContinuousPreorder L›

section Preorder

variable [Preorder L]

@[simp]
theorem toStrongScott_le_toStrongScott {x y : L} :
    toStrongScott x ≤ toStrongScott y ↔ x ≤ y := Iff.rfl

@[simp]
theorem toStrongScott_lt_toStrongScott {x y : L} :
    toStrongScott x < toStrongScott y ↔ x < y := Iff.rfl

@[simp]
theorem ofStrongScott_le_ofStrongScott {x y : WithStrongScott L} :
    ofStrongScott x ≤ ofStrongScott y ↔ x ≤ y := Iff.rfl

@[simp]
theorem ofStrongScott_lt_ofStrongScott {x y : WithStrongScott L} :
    ofStrongScott x < ofStrongScott y ↔ x < y := Iff.rfl

/-- Preimages under `ofStrongScott` of open sets correspond to `strongScott L`-open sets. -/
theorem isOpen_preimage_ofStrongScott {s : Set L} :
    IsOpen (ofStrongScott ⁻¹' s) ↔ IsOpen[strongScott L] s := Iff.rfl

/-- Preimages under `ofStrongScott` of closed sets correspond to `strongScott L`-closed sets. -/
theorem isClosed_preimage_ofStrongScott {s : Set L} :
    IsClosed (ofStrongScott ⁻¹' s) ↔ IsClosed[strongScott L] s := Iff.rfl

/-- Characterization of open sets in `WithStrongScott L`. -/
theorem isOpen_def {s : Set (WithStrongScott L)} :
    IsOpen s ↔ IsOpen[strongScott L] (toStrongScott ⁻¹' s) := Iff.rfl

end Preorder

end WithStrongScott

namespace IsStrongScott

/-- The topology of an `IsStrongScott L` space equals `strongScott L`. -/
theorem topology_eq (L : Type*) [Preorder L] [TopologicalSpace L] [IsStrongScott L] :
    ‹TopologicalSpace L› = strongScott L :=
  topology_eq_strongScott

section Preorder

variable {L : Type*} [Preorder L] [TopologicalSpace L] [IsStrongScott L]

/-- Canonical homeomorphism between `WithStrongScott L` and any `IsStrongScott L` space. -/
def withStrongScottHomeomorph : WithStrongScott L ≃ₜ L :=
  WithStrongScott.ofStrongScott.toHomeomorphOfIsInducing
    ⟨topology_eq L ▸ induced_id.symm⟩

/-- The strongly Scott open sets form a topological basis for any `IsStrongScott L` space. -/
theorem isTopologicalBasis :
    IsTopologicalBasis {U : Set L | IsStronglyScottOpen U} := by
  rw [topology_eq L]
  exact isTopologicalBasis_isStronglyScottOpen

/-- Every strongly Scott open set is open in an `IsStrongScott L` space. -/
theorem isOpen_of_isStronglyScottOpen {U : Set L} (hU : IsStronglyScottOpen U) : IsOpen U := by
  rw [topology_eq L]
  exact isOpen_strongScott_of_isStronglyScottOpen hU

/-- A set is open in an `IsStrongScott L` space if and only if it is a union of strongly Scott
open sets. -/
theorem isOpen_iff_sUnion_isStronglyScottOpen {U : Set L} :
    IsOpen U ↔ ∃ S : Set (Set L), (∀ V ∈ S, IsStronglyScottOpen V) ∧ U = ⋃₀ S := by
  rw [(isTopologicalBasis (L := L)).open_iff_eq_sUnion]
  exact ⟨fun ⟨S, hS, heq⟩ ↦ ⟨S, fun V hV ↦ hS hV, heq⟩,
    fun ⟨S, hS, heq⟩ ↦ ⟨S, fun V hV ↦ hS V hV, heq⟩⟩

/-- Every open set in an `IsStrongScott L` space is an upper set. -/
theorem isUpperSet_of_isOpen {U : Set L} (hU : IsOpen U) : IsUpperSet U := by
  obtain ⟨S, hS, rfl⟩ := isOpen_iff_sUnion_isStronglyScottOpen.mp hU
  exact isUpperSet_sUnion fun V hV ↦ (hS V hV).isUpperSet

/-- Every closed set in an `IsStrongScott L` space is a lower set. -/
theorem isLowerSet_of_isClosed {F : Set L} (hF : IsClosed F) : IsLowerSet F :=
  isUpperSet_compl.mp (isUpperSet_of_isOpen hF.isOpen_compl)

end Preorder

end IsStrongScott

/-! ### 2. Strongly Continuous Preorders, Local Way-Below, and Strong Way-Below -/

/-- A preorder `L` is *strongly continuous* (a *strongly continuous domain* when `L` is a dcpo) if
its strong Scott space `WithStrongScott L` is a $C$-space. -/
class IsStronglyContinuous (L : Type*) [Preorder L] : Prop where
  /-- The strong Scott space `WithStrongScott L` is a $C$-space. -/
  isCSpace_withStrongScott : IsCSpace (WithStrongScott L)

/-- Unfolding characterization of `IsStronglyContinuous`. -/
@[simp, grind =]
theorem isStronglyContinuous_iff {L : Type*} [Preorder L] :
    IsStronglyContinuous L ↔ IsCSpace (WithStrongScott L) :=
  ⟨fun h ↦ h.isCSpace_withStrongScott, fun h ↦ ⟨h⟩⟩

/-- In any preordered space carrying the strong Scott topology, `IsStronglyContinuous L` holds if
and only if `L` is a $C$-space. -/
theorem isStronglyContinuous_iff_isCSpace {L : Type*} [Preorder L] [TopologicalSpace L]
    [IsStrongScott L] :
    IsStronglyContinuous L ↔ IsCSpace L := by
  rw [isStronglyContinuous_iff]
  exact isCSpace_iff_of_homeomorph IsStrongScott.withStrongScottHomeomorph

/-- An `IsStrongScott L` space is a $C$-space if and only if `L` is strongly continuous. -/
theorem IsStrongScott.isCSpace_iff_isStronglyContinuous {L : Type*} [Preorder L]
    [TopologicalSpace L] [IsStrongScott L] :
    IsCSpace L ↔ IsStronglyContinuous L :=
  isStronglyContinuous_iff_isCSpace.symm

/-- `WithStrongScott L` is a $C$-space if and only if `L` is strongly continuous. -/
theorem WithStrongScott.isCSpace_iff_isStronglyContinuous {L : Type*} [Preorder L] :
    IsCSpace (WithStrongScott L) ↔ IsStronglyContinuous L :=
  isStronglyContinuous_iff.symm

/-- Strong continuity on `WithStrongScott L` inherited from `L`. -/
instance WithStrongScott.instIsStronglyContinuous {L : Type*} [Preorder L]
    [IsStronglyContinuous L] : IsStronglyContinuous (WithStrongScott L) :=
  ‹IsStronglyContinuous L›

section LocalWayBelow

variable {P : Type*} [Preorder P]

/-- The *local way-below relation* $x \ll_l y$ of Xu and Mao on a preorder `P`: for every nonempty
directed subset `D ⊆ P`, every upper bound `z` of `D`, and every least upper bound `s` of `D` in
the principal ideal `Set.Iic z`, if `y ≤ s` then `x ≤ d` for some `d ∈ D`. -/
def LocalWayBelow (x y : P) : Prop :=
  ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ z : P, (∀ d ∈ D, d ≤ z) →
    ∀ s : Iic z, IsLUB (Subtype.val ⁻¹' D : Set (Iic z)) s → y ≤ s.1 → ∃ d ∈ D, x ≤ d

/-- Unfolding equation for `LocalWayBelow`. -/
theorem localWayBelow_def (x y : P) :
    LocalWayBelow x y =
      (∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ z : P, (∀ d ∈ D, d ≤ z) →
        ∀ s : Iic z, IsLUB (Subtype.val ⁻¹' D : Set (Iic z)) s → y ≤ s.1 → ∃ d ∈ D, x ≤ d) := by
  rfl

/-- Characterization of `LocalWayBelow`. -/
@[grind =]
theorem localWayBelow_iff {x y : P} :
    LocalWayBelow x y ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ z : P, (∀ d ∈ D, d ≤ z) →
        ∀ s : Iic z, IsLUB (Subtype.val ⁻¹' D : Set (Iic z)) s → y ≤ s.1 → ∃ d ∈ D, x ≤ d := by
  rfl

/-- Every local way-below relation `LocalWayBelow x y` implies `Order.WayBelow x y`. -/
theorem LocalWayBelow.wayBelow {x y : P} (h : LocalWayBelow x y) : WayBelow x y := by
  intro D u hDne hDdir hDlub hyu
  refine h hDne hDdir u (fun d hd ↦ hDlub.1 hd) ⟨u, le_rfl⟩ ?_ hyu
  refine ⟨fun t ht ↦ hDlub.1 ht, fun b hb ↦ ?_⟩
  exact hDlub.2 fun d hd ↦ hb (a := ⟨d, hDlub.1 hd⟩) hd

end LocalWayBelow

/-- Xu--Mao *local strong continuity* of a preorder `P`: for every `x : P`, the local way-below set
`{y : P | LocalWayBelow y x}` is nonempty, upward-directed, and has `x` as a least upper bound. -/
def IsLocalStronglyContinuous (P : Type*) [Preorder P] : Prop :=
  ∀ x : P, {y : P | LocalWayBelow y x}.Nonempty ∧
    DirectedOn (· ≤ ·) {y : P | LocalWayBelow y x} ∧
    IsLUB {y : P | LocalWayBelow y x} x

/-- Unfolding equation for `IsLocalStronglyContinuous`. -/
theorem isLocalStronglyContinuous_def (P : Type*) [Preorder P] :
    IsLocalStronglyContinuous P =
      (∀ x : P, {y : P | LocalWayBelow y x}.Nonempty ∧
        DirectedOn (· ≤ ·) {y : P | LocalWayBelow y x} ∧
        IsLUB {y : P | LocalWayBelow y x} x) := by
  rfl

/-- Characterization of `IsLocalStronglyContinuous`. -/
@[grind =]
theorem isLocalStronglyContinuous_iff (P : Type*) [Preorder P] :
    IsLocalStronglyContinuous P ↔
      ∀ x : P, {y : P | LocalWayBelow y x}.Nonempty ∧
        DirectedOn (· ≤ ·) {y : P | LocalWayBelow y x} ∧
        IsLUB {y : P | LocalWayBelow y x} x := by
  rfl

section StrongWayBelow

variable {L : Type*} [Preorder L]

/-- The *strong way-below relation* $x \ll_s y$ on a preorder `L`: for every nonempty directed set
`D ⊆ L` and `a : L`, `(⋂ d ∈ D, Ici d) ∩ Ici a ⊆ Ici y` implies `Ici d ∩ Ici a ⊆ Ici x` for some
`d ∈ D`. -/
def StrongWayBelow (x y : L) : Prop :=
  ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ a : L,
    (⋂ d ∈ D, Ici d) ∩ Ici a ⊆ Ici y → ∃ d ∈ D, Ici d ∩ Ici a ⊆ Ici x

/-- Unfolding equation for `StrongWayBelow`. -/
theorem strongWayBelow_def (x y : L) :
    StrongWayBelow x y =
      (∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ a : L,
        (⋂ d ∈ D, Ici d) ∩ Ici a ⊆ Ici y → ∃ d ∈ D, Ici d ∩ Ici a ⊆ Ici x) := by
  rfl

/-- Characterization of `StrongWayBelow`. -/
@[grind =]
theorem strongWayBelow_iff {x y : L} :
    StrongWayBelow x y ↔
      ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ a : L,
        (⋂ d ∈ D, Ici d) ∩ Ici a ⊆ Ici y → ∃ d ∈ D, Ici d ∩ Ici a ⊆ Ici x := by
  rfl

/-- In a directed-complete preorder `L`, `StrongWayBelow x y` can be expressed using
`Order.directedSup`. -/
theorem strongWayBelow_iff_directedSup [IsDirectedComplete L] {x y : L} :
    StrongWayBelow x y ↔
      ∀ ⦃D : Set L⦄ (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (a : L),
        Ici (directedSup D hne hdir) ∩ Ici a ⊆ Ici y → ∃ d ∈ D, Ici d ∩ Ici a ⊆ Ici x := by
  rw [strongWayBelow_iff]
  constructor
  · intro h D hne hdir a hsub
    rw [← biInter_Ici_eq_Ici_of_isLUB (isLUB_directedSup hne hdir)] at hsub
    exact h hne hdir a hsub
  · intro h D hne hdir a hsub
    rw [biInter_Ici_eq_Ici_of_isLUB (isLUB_directedSup hne hdir)] at hsub
    exact h hne hdir a hsub

/-- The strong way-below lower cone $\Downarrow_s x = \{y \in L : y \ll_s x\}$. -/
def strongWayBelowIic (x : L) : Set L :=
  {y : L | StrongWayBelow y x}

/-- Unfolding equation for `strongWayBelowIic`. -/
theorem strongWayBelowIic_def (x : L) :
    strongWayBelowIic x = {y : L | StrongWayBelow y x} := by
  rfl

/-- Membership in `strongWayBelowIic x` is equivalent to `StrongWayBelow y x`. -/
@[simp, grind =]
theorem mem_strongWayBelowIic_iff {x y : L} : y ∈ strongWayBelowIic x ↔ StrongWayBelow y x := by
  rfl

/-- The strong way-below upper cone $\Uparrow_s x = \{y \in L : x \ll_s y\}$. -/
def strongWayBelowIoi (x : L) : Set L :=
  {y : L | StrongWayBelow x y}

/-- Unfolding equation for `strongWayBelowIoi`. -/
theorem strongWayBelowIoi_def (x : L) :
    strongWayBelowIoi x = {y : L | StrongWayBelow x y} := by
  rfl

/-- Membership in `strongWayBelowIoi x` is equivalent to `StrongWayBelow x y`. -/
@[simp, grind =]
theorem mem_strongWayBelowIoi_iff {x y : L} : y ∈ strongWayBelowIoi x ↔ StrongWayBelow x y := by
  rfl

end StrongWayBelow

/-! ### 3. Strong Scott Open Filters, Strong Lawson Topology, and Strongly Scott-Continuous Maps -/

/-- The family `strongScottOpenFilters L` ($\mathrm{SOFilt}(L)$) of all strong-Scott open filters
on a preorder `L`. -/
def strongScottOpenFilters (L : Type*) [Preorder L] : Set (Set L) :=
  {U : Set L | IsOpen[strongScott L] U ∧ U.Nonempty ∧ IsUpperSet U ∧ DirectedOn (· ≥ ·) U}

/-- Unfolding equation for `strongScottOpenFilters`. -/
theorem strongScottOpenFilters_def (L : Type*) [Preorder L] :
    strongScottOpenFilters L =
      {U : Set L | IsOpen[strongScott L] U ∧ U.Nonempty ∧ IsUpperSet U ∧ DirectedOn (· ≥ ·) U} := by
  rfl

/-- Membership characterization of `strongScottOpenFilters`. -/
@[simp, grind =]
theorem mem_strongScottOpenFilters_iff {L : Type*} [Preorder L] {U : Set L} :
    U ∈ strongScottOpenFilters L ↔
      IsOpen[strongScott L] U ∧ U.Nonempty ∧ IsUpperSet U ∧ DirectedOn (· ≥ ·) U := by
  rfl

/-- A subset `U : Set L` belongs to `strongScottOpenFilters L` if and only if it is the underlying
set of a bundled `Order.PFilter L` and is open in `strongScott L`. -/
theorem mem_strongScottOpenFilters_iff_exists_pfilter {L : Type*} [Preorder L] {U : Set L} :
    U ∈ strongScottOpenFilters L ↔
      ∃ F : PFilter L, (F : Set L) = U ∧ IsOpen[strongScott L] U := by
  rw [mem_strongScottOpenFilters_iff]
  constructor
  · rintro ⟨hopen, hne, hup, hdir⟩
    exact ⟨(IsPFilter.of_def hne hdir fun hab hx ↦ hup hab hx).toPFilter, rfl, hopen⟩
  · rintro ⟨F, rfl, hopen⟩
    exact ⟨hopen, F.nonempty, fun _ _ hab hx ↦ F.mem_of_le hab hx, F.directed⟩

/-- The *strong Lawson topology* `strongLawson L` ($\lambda_s(L)$) on a preorder `L`, defined as
the common refinement `Topology.lower L ⊓ strongScott L` of the lower and strong Scott
topologies. -/
@[expose, instance_reducible]
def strongLawson (L : Type*) [Preorder L] : TopologicalSpace L :=
  lower L ⊓ strongScott L

/-- Unfolding equation for `strongLawson`. -/
theorem strongLawson_def (L : Type*) [Preorder L] :
    strongLawson L = lower L ⊓ strongScott L :=
  rfl

/-- The strong Lawson topology is finer than the lower topology. -/
theorem strongLawson_le_lower (L : Type*) [Preorder L] : strongLawson L ≤ lower L :=
  inf_le_left

/-- The strong Lawson topology is finer than the strong Scott topology. -/
theorem strongLawson_le_strongScott (L : Type*) [Preorder L] : strongLawson L ≤ strongScott L :=
  inf_le_right

/-- Predicate asserting that an ordered topological space `L` carries its strong Lawson topology
`strongLawson L`. -/
class IsStrongLawson (L : Type*) [Preorder L] [TopologicalSpace L] : Prop where
  /-- The topology coincides with `strongLawson L`. -/
  topology_eq_strongLawson : ‹TopologicalSpace L› = strongLawson L

/-- Type synonym equipping a preorder `L` with its strong Lawson topology `strongLawson L`. -/
@[expose]
def WithStrongLawson (L : Type*) := L

namespace WithStrongLawson

variable {L : Type*}

/-- Identity equivalence from `L` to `WithStrongLawson L`. -/
@[expose, match_pattern] def toStrongLawson : L ≃ WithStrongLawson L := Equiv.refl _

/-- Identity equivalence from `WithStrongLawson L` to `L`. -/
@[expose, match_pattern] def ofStrongLawson : WithStrongLawson L ≃ L := Equiv.refl _

@[simp] theorem toStrongLawson_symm_eq : (@toStrongLawson L).symm = ofStrongLawson := rfl
@[simp] theorem ofStrongLawson_symm_eq : (@ofStrongLawson L).symm = toStrongLawson := rfl
@[simp] theorem toStrongLawson_ofStrongLawson (a : WithStrongLawson L) :
    toStrongLawson (ofStrongLawson a) = a := rfl
@[simp] theorem ofStrongLawson_toStrongLawson (a : L) :
    ofStrongLawson (toStrongLawson a) = a := rfl

/-- Injectivity of `WithStrongLawson.toStrongLawson`. -/
theorem toStrongLawson_inj {a b : L} : toStrongLawson a = toStrongLawson b ↔ a = b := Iff.rfl

/-- Injectivity of `WithStrongLawson.ofStrongLawson`. -/
theorem ofStrongLawson_inj {a b : WithStrongLawson L} :
    ofStrongLawson a = ofStrongLawson b ↔ a = b := Iff.rfl

/-- Recursor for `WithStrongLawson`. -/
@[expose, cases_eliminator, induction_eliminator]
protected def rec {motive : WithStrongLawson L → Sort*}
    (h : ∀ a, motive (toStrongLawson a)) : ∀ a, motive a :=
  fun a ↦ h (ofStrongLawson a)

/-- `WithStrongLawson L` inherits `Nonempty`. -/
instance instNonempty [Nonempty L] : Nonempty (WithStrongLawson L) := ‹Nonempty L›
/-- `WithStrongLawson L` inherits `Inhabited`. -/
instance instInhabited [Inhabited L] : Inhabited (WithStrongLawson L) := ‹Inhabited L›
/-- `WithStrongLawson L` inherits `Nontrivial`. -/
instance instNontrivial [Nontrivial L] : Nontrivial (WithStrongLawson L) := ‹Nontrivial L›
/-- Preorder on `WithStrongLawson L`. -/
instance instPreorder [Preorder L] : Preorder (WithStrongLawson L) := ‹Preorder L›
/-- Partial order on `WithStrongLawson L`. -/
instance instPartialOrder [PartialOrder L] : PartialOrder (WithStrongLawson L) :=
  ‹PartialOrder L›
/-- Bottom element on `WithStrongLawson L`. -/
instance instOrderBot [Preorder L] [OrderBot L] : OrderBot (WithStrongLawson L) :=
  ‹OrderBot L›
/-- Join-semilattice on `WithStrongLawson L`. -/
instance instSemilatticeSup [SemilatticeSup L] : SemilatticeSup (WithStrongLawson L) :=
  ‹SemilatticeSup L›
/-- Strong Lawson topology on `WithStrongLawson L`. -/
instance instTopologicalSpace [Preorder L] : TopologicalSpace (WithStrongLawson L) :=
  strongLawson (WithStrongLawson L)
/-- `WithStrongLawson L` carries the strong Lawson topology. -/
instance instIsStrongLawson [Preorder L] : IsStrongLawson (WithStrongLawson L) := ⟨rfl⟩
/-- Directed-completeness on `WithStrongLawson L`. -/
instance instIsDirectedComplete [Preorder L] [IsDirectedComplete L] :
    IsDirectedComplete (WithStrongLawson L) := ‹IsDirectedComplete L›
/-- Complete-semilattice structure on `WithStrongLawson L`. -/
instance instIsCompleteSemilattice [Preorder L] [IsCompleteSemilattice L] :
    IsCompleteSemilattice (WithStrongLawson L) := ‹IsCompleteSemilattice L›
/-- Continuous-preorder structure on `WithStrongLawson L`. -/
instance instIsContinuousPreorder [Preorder L] [IsContinuousPreorder L] :
    IsContinuousPreorder (WithStrongLawson L) := ‹IsContinuousPreorder L›
/-- Strong continuity on `WithStrongLawson L`. -/
instance instIsStronglyContinuous [Preorder L] [IsStronglyContinuous L] :
    IsStronglyContinuous (WithStrongLawson L) := ‹IsStronglyContinuous L›

section Preorder

variable [Preorder L]

@[simp] theorem toStrongLawson_le_toStrongLawson {x y : L} :
    toStrongLawson x ≤ toStrongLawson y ↔ x ≤ y := Iff.rfl
@[simp] theorem toStrongLawson_lt_toStrongLawson {x y : L} :
    toStrongLawson x < toStrongLawson y ↔ x < y := Iff.rfl
@[simp] theorem ofStrongLawson_le_ofStrongLawson {x y : WithStrongLawson L} :
    ofStrongLawson x ≤ ofStrongLawson y ↔ x ≤ y := Iff.rfl
@[simp] theorem ofStrongLawson_lt_ofStrongLawson {x y : WithStrongLawson L} :
    ofStrongLawson x < ofStrongLawson y ↔ x < y := Iff.rfl

/-- Preimages under `ofStrongLawson` of open sets correspond to `strongLawson L`-open sets. -/
theorem isOpen_preimage_ofStrongLawson {s : Set L} :
    IsOpen (ofStrongLawson ⁻¹' s) ↔ IsOpen[strongLawson L] s := Iff.rfl

/-- Preimages under `ofStrongLawson` of closed sets correspond to `strongLawson L`-closed sets. -/
theorem isClosed_preimage_ofStrongLawson {s : Set L} :
    IsClosed (ofStrongLawson ⁻¹' s) ↔ IsClosed[strongLawson L] s := Iff.rfl

/-- Characterization of open sets in `WithStrongLawson L`. -/
theorem isOpen_def {s : Set (WithStrongLawson L)} :
    IsOpen s ↔ IsOpen[strongLawson L] (toStrongLawson ⁻¹' s) := Iff.rfl

end Preorder

end WithStrongLawson

/-- A function `f : P → Q` between preorders is *strongly Scott-continuous* if it is continuous
with respect to the strong Scott topologies (`WithStrongScott P → WithStrongScott Q`). -/
def StronglyScottContinuous {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) : Prop :=
  Continuous (fun x : WithStrongScott P ↦
    WithStrongScott.toStrongScott (f (WithStrongScott.ofStrongScott x)))

/-- Unfolding equation for `StronglyScottContinuous`. -/
theorem stronglyScottContinuous_def {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) :
    StronglyScottContinuous f =
      Continuous (fun x : WithStrongScott P ↦
        WithStrongScott.toStrongScott (f (WithStrongScott.ofStrongScott x))) := by
  rfl

/-- Equivalence between `StronglyScottContinuous f` and continuity between `WithStrongScott P` and
`WithStrongScott Q`. -/
@[simp, grind =]
theorem stronglyScottContinuous_iff {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q} :
    StronglyScottContinuous f ↔
      Continuous (fun x : WithStrongScott P ↦
        WithStrongScott.toStrongScott (f (WithStrongScott.ofStrongScott x))) := by
  rfl

end Papers.arxiv_2211_07163
