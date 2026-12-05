module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.Quasicontinuous
public import PaperLib.Order.Domain.WeakWayBelow
public import PaperLib.Topology.DomainTopology.ScottProduct

/-!
# Core Definitions (`arXiv:2211.14707v2`)

Core paper definitions for Zhaorong He, Zhongqiang Yang, and Dongsheng Zhao,
*Quasiexact posets and the moderate meet-continuity* (ENTICS, 2023).
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order

section QuasiexactCore

/-- For subsets `G, H : Set P` of a preorder `P`, `G` is *weakly way below* `H`
(`WeakWayBelowSet G H`, written $G \ll_w H$) if every nonempty upward-directed subset `D : Set P`
with a least upper bound `u ∈ H` meets the upward closure `↑G`. -/
@[expose]
def WeakWayBelowSet {P : Type*} [Preorder P] (G H : Set P) : Prop :=
  ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u ∈ H, IsLUB D u →
    ∃ d ∈ D, d ∈ (upperClosure G : Set P)

/-- Characterization of `WeakWayBelowSet`. -/
@[simp, grind =]
theorem weakWayBelowSet_iff {P : Type*} [Preorder P] {G H : Set P} :
    WeakWayBelowSet G H ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u ∈ H, IsLUB D u →
        ∃ d ∈ D, d ∈ (upperClosure G : Set P) :=
  Iff.rfl

/-- Unfolding equation for `WeakWayBelowSet`. -/
theorem weakWayBelowSet_def {P : Type*} [Preorder P] (G H : Set P) :
    WeakWayBelowSet G H =
      (∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u ∈ H, IsLUB D u →
        ∃ d ∈ D, d ∈ (upperClosure G : Set P)) :=
  rfl

/-- The family $\mathrm{fin}_w(x)$ of all finite subsets `F : Set P` weakly way below `{x}`. -/
@[expose]
def finWeakWayBelow {P : Type*} [Preorder P] (x : P) : Set (Set P) :=
  {F : Set P | F.Finite ∧ WeakWayBelowSet F {x}}

/-- Unfolding equation for `finWeakWayBelow`. -/
theorem finWeakWayBelow_def {P : Type*} [Preorder P] (x : P) :
    finWeakWayBelow x = {F : Set P | F.Finite ∧ WeakWayBelowSet F {x}} :=
  rfl

/-- Membership in `finWeakWayBelow x` means being finite and weakly way below `{x}`. -/
@[simp, grind =]
theorem mem_finWeakWayBelow_iff {P : Type*} [Preorder P] {F : Set P} {x : P} :
    F ∈ finWeakWayBelow x ↔ F.Finite ∧ WeakWayBelowSet F {x} :=
  Iff.rfl

/-- A preorder `P` is *quasiexact* if for every `x : P`, the family `finWeakWayBelow x` is
nonempty, filtered with respect to upward closures, and satisfies
`⋂ F ∈ finWeakWayBelow x, ↑F = Set.Ici x`. -/
@[expose]
def IsQuasiexact (P : Type*) [Preorder P] : Prop :=
  ∀ x : P, (finWeakWayBelow x).Nonempty ∧
    (∀ F₁ ∈ finWeakWayBelow x, ∀ F₂ ∈ finWeakWayBelow x,
      ∃ F₃ ∈ finWeakWayBelow x, F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
    (⋂ F ∈ finWeakWayBelow x, (upperClosure F : Set P)) = Set.Ici x

/-- Unfolding equation for `IsQuasiexact`. -/
theorem isQuasiexact_def (P : Type*) [Preorder P] :
    IsQuasiexact P =
      (∀ x : P, (finWeakWayBelow x).Nonempty ∧
        (∀ F₁ ∈ finWeakWayBelow x, ∀ F₂ ∈ finWeakWayBelow x,
          ∃ F₃ ∈ finWeakWayBelow x, F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ finWeakWayBelow x, (upperClosure F : Set P)) = Set.Ici x) :=
  rfl

/-- Characterization of `IsQuasiexact`. -/
@[simp, grind =]
theorem isQuasiexact_iff {P : Type*} [Preorder P] :
    IsQuasiexact P ↔
      ∀ x : P, (finWeakWayBelow x).Nonempty ∧
        (∀ F₁ ∈ finWeakWayBelow x, ∀ F₂ ∈ finWeakWayBelow x,
          ∃ F₃ ∈ finWeakWayBelow x, F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ finWeakWayBelow x, (upperClosure F : Set P)) = Set.Ici x :=
  Iff.rfl

/-- The family $\mathrm{fin}_{(bl)w}(x)$ of finite subsets weakly way below `{x}` and
contained in `Set.Iic x`. -/
@[expose]
def finBelowWeakWayBelow {P : Type*} [Preorder P] (x : P) : Set (Set P) :=
  {F : Set P | F ∈ finWeakWayBelow x ∧ F ⊆ Set.Iic x}

/-- Unfolding equation for `finBelowWeakWayBelow`. -/
theorem finBelowWeakWayBelow_def {P : Type*} [Preorder P] (x : P) :
    finBelowWeakWayBelow x = {F : Set P | F ∈ finWeakWayBelow x ∧ F ⊆ Set.Iic x} :=
  rfl

/-- Membership in `finBelowWeakWayBelow x` means lying in `finWeakWayBelow x` and being a
subset of `Set.Iic x`. -/
@[simp, grind =]
theorem mem_finBelowWeakWayBelow_iff {P : Type*} [Preorder P] {F : Set P} {x : P} :
    F ∈ finBelowWeakWayBelow x ↔ F ∈ finWeakWayBelow x ∧ F ⊆ Set.Iic x :=
  Iff.rfl

end QuasiexactCore

section WfTopologyCore

/-- For a subset `F : Set P` of a preorder `P`, `weakWayBelowSetIoi F` ($\twoheaduparrow_w F$) is
the set of elements `a : P` such that `WeakWayBelowSet F {a}`. -/
@[expose]
def weakWayBelowSetIoi {P : Type*} [Preorder P] (F : Set P) : Set P :=
  {a : P | WeakWayBelowSet F {a}}

/-- Unfolding equation for `weakWayBelowSetIoi`. -/
theorem weakWayBelowSetIoi_def {P : Type*} [Preorder P] (F : Set P) :
    weakWayBelowSetIoi F = {a : P | WeakWayBelowSet F {a}} :=
  rfl

/-- Membership in `weakWayBelowSetIoi F` means `WeakWayBelowSet F {a}`. -/
@[simp, grind =]
theorem mem_weakWayBelowSetIoi_iff {P : Type*} [Preorder P] {F : Set P} {a : P} :
    a ∈ weakWayBelowSetIoi F ↔ WeakWayBelowSet F {a} :=
  Iff.rfl

/-- The family `{weakWayBelowSetIoi F | F.Finite}` generating the wf topology on a preorder `P`. -/
@[expose]
def wfBasis (P : Type*) [Preorder P] : Set (Set P) :=
  {U : Set P | ∃ F : Set P, F.Finite ∧ U = weakWayBelowSetIoi F}

/-- Unfolding equation for `wfBasis`. -/
theorem wfBasis_def (P : Type*) [Preorder P] :
    wfBasis P = {U : Set P | ∃ F : Set P, F.Finite ∧ U = weakWayBelowSetIoi F} :=
  rfl

/-- Membership in `wfBasis P` means being `weakWayBelowSetIoi F` for some finite `F : Set P`. -/
@[simp, grind =]
theorem mem_wfBasis_iff {P : Type*} [Preorder P] {U : Set P} :
    U ∈ wfBasis P ↔ ∃ F : Set P, F.Finite ∧ U = weakWayBelowSetIoi F :=
  Iff.rfl

/-- **Weak Way-Below Finitely Determined (wf) Topology**: the topology `wf P` ($\tau_{wf}(P)$) on
a preorder `P` generated by all sets `weakWayBelowSetIoi F` with `F.Finite`. -/
@[expose, instance_reducible]
def wf (P : Type*) [Preorder P] : TopologicalSpace P :=
  TopologicalSpace.generateFrom (wfBasis P)

/-- Unfolding equation for `wf`. -/
theorem wf_def (P : Type*) [Preorder P] :
    wf P = TopologicalSpace.generateFrom (wfBasis P) :=
  rfl

/-- Predicate stating that `wfBasis P` is a topological basis for `wf P`. -/
@[expose]
def HasWfTopology (P : Type*) [Preorder P] : Prop :=
  @TopologicalSpace.IsTopologicalBasis P (wf P) (wfBasis P)

/-- Unfolding equation for `HasWfTopology`. -/
theorem hasWfTopology_def (P : Type*) [Preorder P] :
    HasWfTopology P = @TopologicalSpace.IsTopologicalBasis P (wf P) (wfBasis P) :=
  rfl

/-- Characterization of `HasWfTopology`. -/
@[simp, grind =]
theorem hasWfTopology_iff {P : Type*} [Preorder P] :
    HasWfTopology P ↔ @TopologicalSpace.IsTopologicalBasis P (wf P) (wfBasis P) :=
  Iff.rfl

/-- A preorder `P` is *moderately meet continuous* if `wfBasis P` is a topological basis for
`wf P` and for every nonempty upward-directed `D : Set P` with supremum `u` and every `x ≤ u`,
`x` lies in the `wf`-closure of `Set.Iic x ∩ lowerClosure D`. -/
@[expose]
def IsModeratelyMeetContinuous (P : Type*) [Preorder P] : Prop :=
  HasWfTopology P ∧
    ∀ ⦃x u : P⦄ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
      x ∈ @closure P (wf P) (Set.Iic x ∩ (lowerClosure D : Set P))

/-- Unfolding equation for `IsModeratelyMeetContinuous`. -/
theorem isModeratelyMeetContinuous_def (P : Type*) [Preorder P] :
    IsModeratelyMeetContinuous P =
      (HasWfTopology P ∧
        ∀ ⦃x u : P⦄ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
          x ∈ @closure P (wf P) (Set.Iic x ∩ (lowerClosure D : Set P))) :=
  rfl

/-- Characterization of `IsModeratelyMeetContinuous`. -/
@[simp, grind =]
theorem isModeratelyMeetContinuous_iff {P : Type*} [Preorder P] :
    IsModeratelyMeetContinuous P ↔
      HasWfTopology P ∧
        ∀ ⦃x u : P⦄ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
          x ∈ @closure P (wf P) (Set.Iic x ∩ (lowerClosure D : Set P)) :=
  Iff.rfl

end WfTopologyCore

/-- Johnstone's dcpo $\mathbb{J} = \mathbb{N} \times (\mathbb{N} \cup \{\omega\})$ (re-exported
from `Topology.JohnstoneDcpo`). -/
public abbrev JohnstonePoset := Topology.JohnstoneDcpo

end Papers.arxiv_2211_14707
