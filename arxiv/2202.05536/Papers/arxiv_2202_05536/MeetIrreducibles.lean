module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Antichain
public import Papers.arxiv_2202_05536.AcyclicSplits

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Meet-Irreducible Elements under Acyclic Splits and Discussion Counterexamples

This module formalizes the recursive characterization and cardinality formula for the
meet-irreducible elements of a closure system admitting an acyclic split, the meet-irreducible
characterization of acyclic splits, the meet-irreducible decomposition of the six-element running
example, and all discussion examples and counterexamples of Section 4 of Lhouari Nourine and Simon
Vilmin, *"Hierarchical decompositions of implicational bases for the enumeration of
meet-irreducible elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer
Science*, 2023, staged in `arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Maximal extensions**: `ClosureSystem.maxExt`, `ClosureSystem.mem_maxExt_iff`,
  `ClosureSystem.maxExt_subset_extensions`, `ClosureSystem.isAntichain_maxExt`,
  `ClosureSystem.exists_mem_maxExt_of_mem_extensions`,
  `ClosureSystem.maxExt_nonempty_of_mem_ideal`, `ClosureSystem.one_le_card_maxExt_of_mem_ideal`,
  `ClosureSystem.disjoint_maxExt_of_ne`, `ClosureSystem.maxExt_prod_eq`, and
  `ClosureSystem.meetIrreds_prod_eq_maxExt`.
- **Meet-irreducible characterization under acyclic splits**:
  `ClosureSystem.IsAcyclicSplit.covers_union_of_covers_left`,
  `ClosureSystem.IsAcyclicSplit.union_notMem_meetIrreds_of_notMem_maxExt`,
  `ClosureSystem.IsAcyclicSplit.notMem_meetIrreds_of_mem_extensions_of_notMem_meetIrreds`,
  `ClosureSystem.IsAcyclicSplit.union_right_mem_meetIrreds_iff`,
  `ClosureSystem.IsAcyclicSplit.maxExt_subset_meetIrreds`,
  `ClosureSystem.IsAcyclicSplit.meetIrreds_eq`,
  `ClosureSystem.IsAcyclicSplit.disjoint_meetIrreds_parts`,
  `ClosureSystem.IsAcyclicSplit.card_meetIrreds`, and
  `ClosureSystem.IsAcyclicSplit.add_card_meetIrreds_le`.
- **Running example and meet-irreducible characterization of acyclic splits**:
  `runningBase_restrict_left_meetIrreds`, `runningBase_restrict_right_meetIrreds`,
  `runningBase_closureSystem_meetIrreds`,
  `ClosureSystem.IsAcyclicSplit.eq_fold_inter_union_meetIrredsAbove`, and
  `ClosureSystem.isAcyclicSplit_iff_extTrace_mono_meetIrredsAbove`.
- **Duquenne–Guigues base and Section 4 discussion examples**:
  `ClosureSystem.pseudoClosedsUpTo`, `ClosureSystem.pseudoCloseds`,
  `ClosureSystem.duquenneGuiguesBase`, `ClosureSystem.closureSystem_duquenneGuiguesBase`,
  `ClosureSystem.ofIntersections`, `ClosureSystem.ofIntersections_closed_eq_image`,
  `exampleDGHideBase`, `exampleDGHideAltBase`, `failMonoV₁`, `failMonoV₁_def`, `failMonoV₂`,
  `failMonoV₂_def`, `failMonoClosureSystem`, `almostAcyclicBase`, and `almostAcyclicRemovedBase`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- `subsec:trad:acyc-split-meet` maximal extensions and direct-product view (lines 2274–2307):
  `ClosureSystem.maxExt`, `ClosureSystem.maxExt_nonempty_of_mem_ideal`,
  `ClosureSystem.maxExt_prod_eq`, and `ClosureSystem.meetIrreds_prod_eq_maxExt`.
- `lem:trad:meet-1`, `lem:trad:meet-2`, and `thm:trad:split-meet` (lines 2309–2424):
  `ClosureSystem.IsAcyclicSplit.union_notMem_meetIrreds_of_notMem_maxExt`,
  `ClosureSystem.IsAcyclicSplit.notMem_meetIrreds_of_mem_extensions_of_notMem_meetIrreds`,
  `ClosureSystem.IsAcyclicSplit.meetIrreds_eq`, `ClosureSystem.IsAcyclicSplit.card_meetIrreds`,
  and `ClosureSystem.IsAcyclicSplit.add_card_meetIrreds_le`.
- Running example meet-irreducibles (lines 2427–2451): `runningBase_restrict_left_meetIrreds`,
  `runningBase_restrict_right_meetIrreds`, `runningBase_type_one_two_three_four_five_six`,
  `runningBase_type_two_three_five_six`, and `runningBase_closureSystem_meetIrreds`.
- `cor:trad:charac-acyclic-from-meet` (lines 2454–2514):
  `ClosureSystem.IsAcyclicSplit.eq_fold_inter_union_meetIrredsAbove` and
  `ClosureSystem.isAcyclicSplit_iff_extTrace_mono_meetIrredsAbove`.
- `sec:trad:conc` discussion examples (lines 2778–2887): `exampleDGHideBase`,
  `exampleDGHideAltBase`, `exampleDGHideBase_equiv`, `exampleDGHideBase_eq_duquenneGuiguesBase`,
  `exampleDGHideBase_isSplit_iff`, `not_hasAcyclicSplit_exampleDGHideBase`,
  `exampleDGHideAltBase_isAcyclicSplit`, `failMonoV₁`, `failMonoV₂`, `failMonoClosureSystem`,
  `failMonoClosureSystem_extTrace_mono_on_meetIrreds`, `not_isAcyclicSplit_failMonoClosureSystem`,
  `almostAcyclicBase`, `not_isAcyclic_almostAcyclicBase`, `not_hasAcyclicSplit_almostAcyclicBase`,
  `almostAcyclicBase_isSplit`, `almostAcyclicRemovedBase_isAcyclic`, and
  `almostAcyclicRemovedBase_isAcyclicSplit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

namespace ClosureSystem

section MaximalExtensions

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- The family `max(Ext(C₂))` of inclusion-maximal extensions of `C₂` with respect to `V₂` in a
closure system `C`. -/
def maxExt (C : ClosureSystem V) (V₂ C₂ : Finset α) : Finset (Finset α) :=
  (C.extensions V₂ C₂).filter fun X ↦ ∀ Y ∈ C.extensions V₂ C₂, X ⊆ Y → X = Y

theorem maxExt_def (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    C.maxExt V₂ C₂ =
      (C.extensions V₂ C₂).filter fun X ↦ ∀ Y ∈ C.extensions V₂ C₂, X ⊆ Y → X = Y := rfl

@[simp, grind =] theorem mem_maxExt_iff {C : ClosureSystem V} {V₂ C₂ X : Finset α} :
    X ∈ C.maxExt V₂ C₂ ↔
      X ∈ C.extensions V₂ C₂ ∧ ∀ Y ∈ C.extensions V₂ C₂, X ⊆ Y → X = Y :=
  Finset.mem_filter

theorem maxExt_subset_extensions (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    C.maxExt V₂ C₂ ⊆ C.extensions V₂ C₂ := Finset.filter_subset _ _

theorem maxExt_subset_closed (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    C.maxExt V₂ C₂ ⊆ C.closed :=
  (C.maxExt_subset_extensions V₂ C₂).trans (C.extensions_subset_closed V₂ C₂)

/-- The maximal extensions `C.maxExt V₂ C₂` form an antichain under set inclusion. -/
theorem isAntichain_maxExt (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    IsAntichain (· ⊆ ·) (C.maxExt V₂ C₂ : Set (Finset α)) :=
  fun _ hX _ hY hne hsub ↦ hne ((C.mem_maxExt_iff.mp hX).2 _ (C.mem_maxExt_iff.mp hY).1 hsub)

/-- Distinct subsets `C₂ ≠ C₂'` have disjoint maximal-extension families. -/
theorem disjoint_maxExt_of_ne (C : ClosureSystem V) (V₂ : Finset α) {C₂ C₂' : Finset α}
    (hne : C₂ ≠ C₂') : Disjoint (C.maxExt V₂ C₂) (C.maxExt V₂ C₂') :=
  Disjoint.mono (C.maxExt_subset_extensions V₂ C₂) (C.maxExt_subset_extensions V₂ C₂')
    (C.disjoint_extensions_of_ne V₂ hne)

theorem pairwiseDisjoint_maxExt (C : ClosureSystem V) (V₂ : Finset α) (S : Set (Finset α)) :
    S.PairwiseDisjoint (C.maxExt V₂) :=
  fun _ _ _ _ hne ↦ C.disjoint_maxExt_of_ne V₂ hne

omit [DecidableEq α] in
private lemma exists_maximal_mem_finset {S : Finset (Finset α)} :
    ∀ {X : Finset α}, X ∈ S → ∃ Y ∈ S, X ⊆ Y ∧ ∀ Z ∈ S, Y ⊆ Z → Y = Z := by
  classical
  intro X hX
  induction hcard : (S.filter (X ⊆ ·)).card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hmax : ∀ Z ∈ S, X ⊆ Z → X = Z
    · exact ⟨X, hX, Finset.Subset.rfl, hmax⟩
    · push Not at hmax; rcases hmax with ⟨Z, hZS, hXZ, hne⟩
      have hssub : S.filter (Z ⊆ ·) ⊂ S.filter (X ⊆ ·) := by
        refine ssubset_of_subset_of_ne (fun W hW ↦ ?_) fun hEq ↦ ?_
        · rcases Finset.mem_filter.mp hW with ⟨hWS, hZW⟩
          exact Finset.mem_filter.mpr ⟨hWS, hXZ.trans hZW⟩
        · have hXin : X ∈ S.filter (Z ⊆ ·) :=
            hEq ▸ Finset.mem_filter.mpr ⟨hX, Finset.Subset.rfl⟩
          exact hne (Finset.Subset.antisymm hXZ (Finset.mem_filter.mp hXin).2)
      have hlt : (S.filter (Z ⊆ ·)).card < n := hcard ▸ Finset.card_lt_card hssub
      rcases ih (S.filter (Z ⊆ ·)).card hlt hZS rfl with ⟨Y, hYS, hZY, hYmax⟩
      exact ⟨Y, hYS, hXZ.trans hZY, hYmax⟩

/-- Every extension `X ∈ C.extensions V₂ C₂` is contained in a maximal extension
`Y ∈ C.maxExt V₂ C₂`. -/
theorem exists_mem_maxExt_of_mem_extensions {C : ClosureSystem V} {V₂ C₂ X : Finset α}
    (hX : X ∈ C.extensions V₂ C₂) : ∃ Y ∈ C.maxExt V₂ C₂, X ⊆ Y := by
  rcases exists_maximal_mem_finset hX with ⟨Y, hYS, hXY, hYmax⟩
  exact ⟨Y, C.mem_maxExt_iff.mpr ⟨hYS, hYmax⟩, hXY⟩

/-- Whenever `C₂ ∈ C.ideal V₂`, `C.maxExt V₂ C₂` is non-empty. -/
theorem maxExt_nonempty_of_mem_ideal {C : ClosureSystem V} {V₂ C₂ : Finset α}
    (hC₂ : C₂ ∈ C.ideal V₂) : (C.maxExt V₂ C₂).Nonempty := by
  rcases C.exists_mem_maxExt_of_mem_extensions (C.self_mem_extensions_of_mem_ideal hC₂) with
    ⟨Y, hY, _⟩
  exact ⟨Y, hY⟩

/-- Whenever `C₂ ∈ C.ideal V₂`, `C.maxExt V₂ C₂` has cardinality at least `1`. -/
theorem one_le_card_maxExt_of_mem_ideal {C : ClosureSystem V} {V₂ C₂ : Finset α}
    (hC₂ : C₂ ∈ C.ideal V₂) : 1 ≤ (C.maxExt V₂ C₂).card :=
  Finset.card_pos.mpr (C.maxExt_nonempty_of_mem_ideal hC₂)

/-- In a direct product `C₁.prod hdisj C₂`, every `X₂ ∈ C₂` has `X₂ ∪ V₁` as its unique maximal
extension with respect to `V₂`. -/
theorem maxExt_prod_eq {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) {X₂ : Finset α} (hX₂ : X₂ ∈ C₂) :
    (C₁.prod hdisj C₂).maxExt V₂ X₂ = {X₂ ∪ V₁} := by
  have hX₂V₂ := C₂.subset_ground_of_mem hX₂
  have htop : X₂ ∪ V₁ ∈ (C₁.prod hdisj C₂).extensions V₂ X₂ := by
    rw [Finset.union_comm X₂ V₁,
      (C₁.prod hdisj C₂).union_mem_extensions_iff_mem hdisj Finset.Subset.rfl hX₂V₂]
    exact (union_mem_prod_iff Finset.Subset.rfl hX₂V₂).mpr ⟨C₁.ground_mem_self, hX₂⟩
  have hle_top : ∀ Y ∈ (C₁.prod hdisj C₂).extensions V₂ X₂, Y ⊆ X₂ ∪ V₁ := fun Y hY y hy ↦ by
    rcases mem_extensions_iff.mp hY with ⟨hYC, hYV₂⟩
    rcases Finset.mem_union.mp ((C₁.prod hdisj C₂).subset_ground_of_mem hYC hy) with hy₁ | hy₂
    · exact Finset.mem_union_right _ hy₁
    · exact Finset.mem_union_left _ (hYV₂ ▸ Finset.mem_inter.mpr ⟨hy, hy₂⟩)
  ext Y; rw [mem_maxExt_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hY, hmax⟩ ↦ hmax (X₂ ∪ V₁) htop (hle_top Y hY),
    fun hEq ↦ hEq ▸ ⟨htop, fun Z hZ hsub ↦ Finset.Subset.antisymm hsub (hle_top Z hZ)⟩⟩

/-- Direct-product meet-irreducibles expressed via `maxExt` over `C₂.meetIrreds`. -/
theorem meetIrreds_prod_eq_maxExt {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) :
    (C₁.prod hdisj C₂).meetIrreds =
      C₁.meetIrreds.image (· ∪ V₂) ∪
        C₂.meetIrreds.biUnion ((C₁.prod hdisj C₂).maxExt V₂) := by
  rw [meetIrreds_prod hdisj C₁ C₂]; congr 1
  ext X; simp only [Finset.mem_image, Finset.mem_biUnion]
  refine ⟨fun ⟨M₂, hM₂, hEq⟩ ↦ ⟨M₂, hM₂, ?_⟩, fun ⟨M₂, hM₂, hX⟩ ↦ ⟨M₂, hM₂, ?_⟩⟩
  · rw [maxExt_prod_eq hdisj C₁ C₂ (C₂.mem_meetIrreds_iff.mp hM₂).mem]
    exact Finset.mem_singleton.mpr hEq.symm
  · rw [maxExt_prod_eq hdisj C₁ C₂ (C₂.mem_meetIrreds_iff.mp hM₂).mem] at hX
    exact (Finset.mem_singleton.mp hX).symm

end MaximalExtensions

section MeetIrreduciblesUnderAcyclicSplit

variable {α : Type*} [DecidableEq α] {V : Finset α}

private lemma union_inter_left_disj {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₁ = A₁ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_right fun hx₂ ↦
    Finset.disjoint_left.mp hdisj hx₁ (hA₂ hx₂), fun hx ↦ ⟨Or.inl hx, hA₁ hx⟩⟩

private lemma union_inter_right_disj {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₂ = A₂ := by
  rw [Finset.union_comm]; exact union_inter_left_disj hdisj.symm hA₂ hA₁

/-- Downward preservation of left-factor covering relations across fixed `C₂ ∈ ↓V₂`: if
`C₁ ≺ C₁'` in `↑V₂ : V₁` and `C₁' ∪ C₂ ∈ C`, then `C₁ ∪ C₂ ∈ C` and `C₁ ∪ C₂ ≺ C₁' ∪ C₂` in `C`. -/
theorem IsAcyclicSplit.covers_union_of_covers_left {C : ClosureSystem V}
    {V₁ V₂ C₁ C₁' C₂ : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hCov : (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).Covers C₁ C₁')
    (hC₂ : C₂ ∈ C.idealClosureSystem h.right_mem) (hUC' : C₁' ∪ C₂ ∈ C) :
    C₁ ∪ C₂ ∈ C ∧ C.Covers (C₁ ∪ C₂) (C₁' ∪ C₂) := by
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  let sys₁ := C.traceFilterClosureSystem hU.subset
  have hC₁V₁ : C₁ ⊆ V₁ := sys₁.subset_ground_of_mem hCov.left_mem
  have hC₁'V₁ : C₁' ⊆ V₁ := sys₁.subset_ground_of_mem hCov.right_mem
  have hC₂V₂ : C₂ ⊆ V₂ := (C.mem_idealClosureSystem_iff h.right_mem).mp hC₂ |>.2
  have hC₁'ext : C₁' ∈ C.extTrace V₁ V₂ C₂ :=
    (C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂V₂).mpr ⟨hC₁'V₁, hUC'⟩
  have hUC : C₁ ∪ C₂ ∈ C := ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂V₂).mp
    (C.mem_extTrace_of_subset hU hdisj hC₂V₂ hC₁'ext hCov.left_mem hCov.subset)).2
  refine ⟨hUC, hUC, hUC', ?_, fun Z hZC hlt₁ hlt₂ ↦ ?_⟩
  · refine ssubset_of_subset_of_ne (Finset.union_subset_union hCov.subset Finset.Subset.rfl)
      fun hEq ↦ hCov.ne ?_
    have hcap := congrArg (· ∩ V₁) hEq
    rwa [union_inter_left_disj hdisj hC₁V₁ hC₂V₂, union_inter_left_disj hdisj hC₁'V₁ hC₂V₂] at hcap
  · have hZV₂ : Z ∩ V₂ = C₂ := Finset.Subset.antisymm
      ((Finset.inter_subset_inter_right hlt₂.subset).trans
        (union_inter_right_disj hdisj hC₁'V₁ hC₂V₂).subset)
      (Finset.subset_inter (Finset.subset_union_right.trans hlt₁.subset) hC₂V₂)
    have hZeq : Z = (Z ∩ V₁) ∪ C₂ := by
      rw [← hZV₂, ← Finset.inter_union_distrib_left, hU,
        Finset.inter_eq_left.mpr (C.subset_ground_of_mem hZC)]
    have hC₁sub : C₁ ⊆ Z ∩ V₁ := (union_inter_left_disj hdisj hC₁V₁ hC₂V₂).symm.subset.trans
      (Finset.inter_subset_inter_right hlt₁.subset)
    have hZsubC₁' : Z ∩ V₁ ⊆ C₁' := (Finset.inter_subset_inter_right hlt₂.subset).trans
      (union_inter_left_disj hdisj hC₁'V₁ hC₂V₂).subset
    exact hCov.2.2.2 (Z ∩ V₁) (h.inter_mem_subsystems hZC).1
      (ssubset_of_subset_of_ne hC₁sub fun hEq ↦ hlt₁.ne (by rw [hZeq, ← hEq]))
      (ssubset_of_subset_of_ne hZsubC₁' fun hEq ↦ hlt₂.ne (by rw [hZeq, hEq]))

/-- A non-maximal extension `X₁ ∪ X₂` of a proper closed set `X₂ ∈ ↓V₂` (`X₂ ≠ V₂`) cannot be
meet-irreducible in `C`. -/
theorem IsAcyclicSplit.union_notMem_meetIrreds_of_notMem_maxExt {C : ClosureSystem V}
    {V₁ V₂ X₁ X₂ : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hX₂ : X₂ ∈ C.idealClosureSystem h.right_mem) (hX₂ne : X₂ ≠ V₂)
    (hX₁ : X₁ ∈ C.traceFilterClosureSystem h.isBipartition.union_eq.subset)
    (hext : X₁ ∪ X₂ ∈ C.extensions V₂ X₂) (hnotMax : X₁ ∪ X₂ ∉ C.maxExt V₂ X₂) :
    X₁ ∪ X₂ ∉ C.meetIrreds := by
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  let sys₁ := C.traceFilterClosureSystem hU.subset
  let sys₂ := C.idealClosureSystem h.right_mem
  have hX₁V₁ : X₁ ⊆ V₁ := sys₁.subset_ground_of_mem hX₁
  have hX₂V₂ : X₂ ⊆ V₂ := sys₂.subset_ground_of_mem hX₂
  obtain ⟨X₂', hCov₂⟩ := sys₂.exists_covers_of_ne_ground hX₂ hX₂ne
  have hCovR : C.Covers (X₁ ∪ X₂) (X₁ ∪ X₂') :=
    (h.covers_union_of_covers_right hCov₂ hX₁ (C.mem_extensions_iff.mp hext).1).2
  have hex : ∃ Y ∈ C.extensions V₂ X₂, X₁ ∪ X₂ ⊆ Y ∧ X₁ ∪ X₂ ≠ Y := by
    by_contra hall; push Not at hall
    exact hnotMax (C.mem_maxExt_iff.mpr ⟨hext, hall⟩)
  rcases hex with ⟨Y, hYext, hYsub, hYne⟩
  have hYC : Y ∈ C := (C.mem_extensions_iff.mp hYext).1
  have hYeq : Y = (Y ∩ V₁) ∪ X₂ := C.eq_inter_union_of_mem_extensions hU hYext
  have hYV₁_mem : Y ∩ V₁ ∈ sys₁ := (h.inter_mem_subsystems hYC).1
  have hX₁ssub : X₁ ⊂ Y ∩ V₁ := ssubset_of_subset_of_ne
    ((union_inter_left_disj hdisj hX₁V₁ hX₂V₂).symm.subset.trans
      (Finset.inter_subset_inter_right hYsub))
    fun hEq ↦ hYne (by rw [hYeq, ← hEq])
  obtain ⟨X₁', hCov₁, hX₁'sub⟩ := sys₁.exists_covers_le_of_ssubset hX₁ hYV₁_mem hX₁ssub
  have hYV₁_ext : Y ∩ V₁ ∈ C.extTrace V₁ V₂ X₂ :=
    C.mem_extTrace_iff.mpr ⟨Y, hYext, rfl⟩
  have hX₁'UC : X₁' ∪ X₂ ∈ C := ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj hX₂V₂).mp
    (C.mem_extTrace_of_subset hU hdisj hX₂V₂ hYV₁_ext hCov₁.right_mem hX₁'sub)).2
  have hCovL : C.Covers (X₁ ∪ X₂) (X₁' ∪ X₂) :=
    (h.covers_union_of_covers_left hCov₁ hX₂ hX₁'UC).2
  intro hM
  rcases (C.isMeetIrred_iff_existsUnique_covers.mp (C.mem_meetIrreds_iff.mp hM)).2 with
    ⟨W, _, hWuniq⟩
  have hEqCovers : X₁ ∪ X₂' = X₁' ∪ X₂ :=
    (hWuniq (X₁ ∪ X₂') hCovR).trans (hWuniq (X₁' ∪ X₂) hCovL).symm
  have hcap := congrArg (· ∩ V₂) hEqCovers
  rw [union_inter_right_disj hdisj hX₁V₁ (sys₂.subset_ground_of_mem hCov₂.right_mem),
    union_inter_right_disj hdisj (sys₁.subset_ground_of_mem hCov₁.right_mem) hX₂V₂] at hcap
  exact hCov₂.ne hcap.symm

/-- If `X₂ ∈ ↓V₂` is neither `V₂` nor meet-irreducible in `↓V₂`, then no extension of `X₂` is
meet-irreducible in `C`. -/
theorem IsAcyclicSplit.notMem_meetIrreds_of_mem_extensions_of_notMem_meetIrreds
    {C : ClosureSystem V} {V₁ V₂ X₂ X : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hX₂ : X₂ ∈ C.idealClosureSystem h.right_mem) (hX₂ne : X₂ ≠ V₂)
    (hnotM₂ : X₂ ∉ (C.idealClosureSystem h.right_mem).meetIrreds)
    (hX : X ∈ C.extensions V₂ X₂) : X ∉ C.meetIrreds := by
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  let sys₁ := C.traceFilterClosureSystem hU.subset
  let sys₂ := C.idealClosureSystem h.right_mem
  have hXC : X ∈ C := (C.mem_extensions_iff.mp hX).1
  have hXeq : X = (X ∩ V₁) ∪ X₂ := C.eq_inter_union_of_mem_extensions hU hX
  have hX₁ : X ∩ V₁ ∈ sys₁ := (h.inter_mem_subsystems hXC).1
  obtain ⟨X₂', hCov₂'⟩ := sys₂.exists_covers_of_ne_ground hX₂ hX₂ne
  have hex₂ : ∃ X₂'', sys₂.Covers X₂ X₂'' ∧ X₂'' ≠ X₂' := by
    by_contra hall; push Not at hall
    exact hnotM₂ (sys₂.mem_meetIrreds_iff.mpr
      (sys₂.isMeetIrred_iff_existsUnique_covers.mpr ⟨hX₂, X₂', hCov₂', hall⟩))
  rcases hex₂ with ⟨X₂'', hCov₂'', hne₂⟩
  have hUC : (X ∩ V₁) ∪ X₂ ∈ C := by rwa [← hXeq]
  have hCovR' : C.Covers ((X ∩ V₁) ∪ X₂) ((X ∩ V₁) ∪ X₂') :=
    (h.covers_union_of_covers_right hCov₂' hX₁ hUC).2
  rw [← hXeq] at hCovR'
  have hCovR'' : C.Covers ((X ∩ V₁) ∪ X₂) ((X ∩ V₁) ∪ X₂'') :=
    (h.covers_union_of_covers_right hCov₂'' hX₁ hUC).2
  rw [← hXeq] at hCovR''
  intro hM
  rcases (C.isMeetIrred_iff_existsUnique_covers.mp (C.mem_meetIrreds_iff.mp hM)).2 with
    ⟨W, _, hWuniq⟩
  have hEqCovers : (X ∩ V₁) ∪ X₂'' = (X ∩ V₁) ∪ X₂' :=
    (hWuniq _ hCovR'').trans (hWuniq _ hCovR').symm
  have hcap := congrArg (· ∩ V₂) hEqCovers
  rw [union_inter_right_disj hdisj Finset.inter_subset_right
      (sys₂.subset_ground_of_mem hCov₂''.right_mem),
    union_inter_right_disj hdisj Finset.inter_subset_right
      (sys₂.subset_ground_of_mem hCov₂'.right_mem)] at hcap
  exact hne₂ hcap

/-- Under an acyclic split `(V₁, V₂)` of `C`, for `M₁ ∈ ↑V₂ : V₁`, `M₁ ∪ V₂` is meet-irreducible
in `C` if and only if `M₁` is meet-irreducible in `↑V₂ : V₁`. -/
theorem IsAcyclicSplit.union_right_mem_meetIrreds_iff {C : ClosureSystem V}
    {V₁ V₂ M₁ : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hM₁ : M₁ ∈ C.traceFilterClosureSystem h.isBipartition.union_eq.subset) :
    M₁ ∪ V₂ ∈ C.meetIrreds ↔
      M₁ ∈ (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).meetIrreds := by
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  let sys₁ := C.traceFilterClosureSystem hU.subset
  rcases (C.mem_traceFilterClosureSystem_iff_subset_and_union_mem hU hdisj).mp hM₁ with
    ⟨hM₁V₁, hM₁UC⟩
  rw [C.mem_meetIrreds_iff, sys₁.mem_meetIrreds_iff]
  refine ⟨fun hM ↦ ⟨hM₁, fun hEq ↦ hM.ne_ground (by rw [hEq, hU]), fun A₁ hA₁ B₁ hB₁ hAB ↦ ?_⟩,
    fun hM ↦ ⟨hM₁UC, fun hEq ↦ hM.ne_ground ?_, fun A hA B hB hAB ↦ ?_⟩⟩
  · rcases (C.mem_traceFilterClosureSystem_iff_subset_and_union_mem hU hdisj).mp hA₁ with
      ⟨hA₁V₁, hA₁UC⟩
    rcases (C.mem_traceFilterClosureSystem_iff_subset_and_union_mem hU hdisj).mp hB₁ with
      ⟨hB₁V₁, hB₁UC⟩
    have hEqU : M₁ ∪ V₂ = (A₁ ∪ V₂) ∩ (B₁ ∪ V₂) := by
      rw [← Finset.inter_union_distrib_right, hAB]
    refine (hM.eq_or_eq hA₁UC hB₁UC hEqU).imp (fun hL ↦ ?_) (fun hR ↦ ?_)
    · have hc := congrArg (· ∩ V₁) hL
      rwa [union_inter_left_disj hdisj hM₁V₁ Finset.Subset.rfl,
        union_inter_left_disj hdisj hA₁V₁ Finset.Subset.rfl] at hc
    · have hc := congrArg (· ∩ V₁) hR
      rwa [union_inter_left_disj hdisj hM₁V₁ Finset.Subset.rfl,
        union_inter_left_disj hdisj hB₁V₁ Finset.Subset.rfl] at hc
  · have hc := congrArg (· ∩ V₁) hEq
    rw [union_inter_left_disj hdisj hM₁V₁ Finset.Subset.rfl, ← hU,
      union_inter_left_disj hdisj Finset.Subset.rfl Finset.Subset.rfl] at hc
    exact hc
  · have hV₂sub : V₂ ⊆ A ∩ B := Finset.subset_union_right.trans hAB.subset
    have hAV₂ : A ∩ V₂ = V₂ := Finset.Subset.antisymm Finset.inter_subset_right
      (Finset.subset_inter (hV₂sub.trans Finset.inter_subset_left) Finset.Subset.rfl)
    have hBV₂ : B ∩ V₂ = V₂ := Finset.Subset.antisymm Finset.inter_subset_right
      (Finset.subset_inter (hV₂sub.trans Finset.inter_subset_right) Finset.Subset.rfl)
    have hAeq : A = (A ∩ V₁) ∪ V₂ := C.eq_inter_union_of_mem_extensions hU
      (C.mem_extensions_iff.mpr ⟨hA, hAV₂⟩)
    have hBeq : B = (B ∩ V₁) ∪ V₂ := C.eq_inter_union_of_mem_extensions hU
      (C.mem_extensions_iff.mpr ⟨hB, hBV₂⟩)
    have hM₁eq : M₁ = (A ∩ V₁) ∩ (B ∩ V₁) := by
      have hc := congrArg (· ∩ V₁) hAB
      rw [union_inter_left_disj hdisj hM₁V₁ Finset.Subset.rfl] at hc
      rw [hc]; ext x; simp only [Finset.mem_inter]; tauto
    exact (hM.eq_or_eq (h.inter_mem_subsystems hA).1 (h.inter_mem_subsystems hB).1 hM₁eq).imp
      (fun hL ↦ by rw [hAeq, ← hL]) (fun hR ↦ by rw [hBeq, ← hR])

/-- Every maximal extension of a meet-irreducible element `M₂ ∈ M(↓V₂)` under an acyclic split is
meet-irreducible in `C`. -/
theorem IsAcyclicSplit.maxExt_subset_meetIrreds {C : ClosureSystem V}
    {V₁ V₂ M₂ : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hM₂ : M₂ ∈ (C.idealClosureSystem h.right_mem).meetIrreds) :
    C.maxExt V₂ M₂ ⊆ C.meetIrreds := by
  have hU := h.isBipartition.union_eq
  let sys₁ := C.traceFilterClosureSystem hU.subset
  let sys₂ := C.idealClosureSystem h.right_mem
  rcases (sys₂.isMeetIrred_iff_existsUnique_covers.mp (sys₂.mem_meetIrreds_iff.mp hM₂)) with
    ⟨_, M₂', hCov₂, hM₂'uniq⟩
  intro X hXmax
  rcases C.mem_maxExt_iff.mp hXmax with ⟨hXext, hmax⟩
  have hXC : X ∈ C := (C.mem_extensions_iff.mp hXext).1
  let X₁ := X ∩ V₁
  have hXeq : X = X₁ ∪ M₂ := C.eq_inter_union_of_mem_extensions hU hXext
  have hX₁ : X₁ ∈ sys₁ := (h.inter_mem_subsystems hXC).1
  have hUC : X₁ ∪ M₂ ∈ C := by rwa [← hXeq]
  have hCovX : C.Covers (X₁ ∪ M₂) (X₁ ∪ M₂') :=
    (h.covers_union_of_covers_right hCov₂ hX₁ hUC).2
  rw [← hXeq] at hCovX
  refine C.mem_meetIrreds_iff.mpr
    (C.isMeetIrred_iff_existsUnique_covers.mpr ⟨hXC, X₁ ∪ M₂', hCovX, fun Y hCovY ↦ ?_⟩)
  have hYC : Y ∈ C := hCovY.right_mem
  have hYV₂_mem : Y ∩ V₂ ∈ sys₂ := (h.inter_mem_subsystems hYC).2
  have hM₂sub : M₂ ⊆ Y ∩ V₂ := (C.mem_extensions_iff.mp hXext).2 ▸
    Finset.inter_subset_inter_right hCovY.subset
  have hM₂ssub : M₂ ⊂ Y ∩ V₂ := ssubset_of_subset_of_ne hM₂sub fun hEq ↦
    hCovY.ne (hmax Y (C.mem_extensions_iff.mpr ⟨hYC, hEq.symm⟩) hCovY.subset)
  obtain ⟨W₂, hCovW₂, hW₂sub⟩ :=
    sys₂.exists_covers_le_of_ssubset hCov₂.left_mem hYV₂_mem hM₂ssub
  have hM₂'sub : M₂' ⊆ Y ∩ V₂ := (hM₂'uniq W₂ hCovW₂) ▸ hW₂sub
  have hX₁sub : X₁ ⊆ Y ∩ V₁ := Finset.inter_subset_inter_right hCovY.subset
  have hsubY : X₁ ∪ M₂' ⊆ Y := (Finset.union_subset_union hX₁sub hM₂'sub).trans <| by
    rw [← Finset.inter_union_distrib_left, hU,
      Finset.inter_eq_left.mpr (C.subset_ground_of_mem hYC)]
  exact (eq_of_le_of_not_lt hsubY fun hssub ↦
    hCovY.2.2.2 (X₁ ∪ M₂') hCovX.right_mem hCovX.ssubset hssub).symm

/-- Decomposition of the meet-irreducible elements of a closure system `C` admitting an acyclic
split `(V₁, V₂)` into `M(↑V₂ : V₁)` extended by `V₂` and maximal extensions of `M(↓V₂)`. -/
theorem IsAcyclicSplit.meetIrreds_eq {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    C.meetIrreds =
      (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).meetIrreds.image (· ∪ V₂) ∪
        (C.idealClosureSystem h.right_mem).meetIrreds.biUnion (C.maxExt V₂) := by
  let C₁ := C.traceFilterClosureSystem h.isBipartition.union_eq.subset
  let C₂ := C.idealClosureSystem h.right_mem
  have hU := h.isBipartition.union_eq
  ext M; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hMC : M ∈ C := (C.mem_meetIrreds_iff.mp hM).mem
    have hM₁ : M ∩ V₁ ∈ C₁ := (h.inter_mem_subsystems hMC).1
    have hM₂ : M ∩ V₂ ∈ C₂ := (h.inter_mem_subsystems hMC).2
    have hMext : M ∈ C.extensions V₂ (M ∩ V₂) := C.mem_extensions_iff.mpr ⟨hMC, rfl⟩
    have hMeq : M = (M ∩ V₁) ∪ (M ∩ V₂) := C.eq_inter_union_of_mem_extensions hU hMext
    by_cases hMV₂ : M ∩ V₂ = V₂
    · have hMU : (M ∩ V₁) ∪ V₂ = M := by rw [← hMV₂, ← hMeq]
      have hMin : (M ∩ V₁) ∪ V₂ ∈ C.meetIrreds := by rwa [hMU]
      exact Or.inl ⟨M ∩ V₁, (h.union_right_mem_meetIrreds_iff hM₁).mp hMin, hMU⟩
    · have hmax : M ∈ C.maxExt V₂ (M ∩ V₂) := by
        by_contra hnotMax
        have hextU : (M ∩ V₁) ∪ (M ∩ V₂) ∈ C.extensions V₂ (M ∩ V₂) := by rwa [← hMeq]
        have hnotMaxU : (M ∩ V₁) ∪ (M ∩ V₂) ∉ C.maxExt V₂ (M ∩ V₂) := by rwa [← hMeq]
        have hMU : (M ∩ V₁) ∪ (M ∩ V₂) ∈ C.meetIrreds := by rwa [← hMeq]
        exact h.union_notMem_meetIrreds_of_notMem_maxExt hM₂ hMV₂ hM₁ hextU hnotMaxU hMU
      have hM₂irr : M ∩ V₂ ∈ C₂.meetIrreds := by
        by_contra hnotM₂
        exact h.notMem_meetIrreds_of_mem_extensions_of_notMem_meetIrreds hM₂ hMV₂ hnotM₂ hMext hM
      exact Or.inr ⟨M ∩ V₂, hM₂irr, hmax⟩
  · rintro (⟨M₁, hM₁, rfl⟩ | ⟨M₂, hM₂, hMmax⟩)
    · exact (h.union_right_mem_meetIrreds_iff (C₁.meetIrreds_subset_closed hM₁)).mpr hM₁
    · exact h.maxExt_subset_meetIrreds hM₂ hMmax

/-- The two classes `{M₁ ∪ V₂ | M₁ ∈ M(C₁)}` and `⋃_{M₂ ∈ M(C₂)} max(Ext(M₂))` of meet-irreducible
elements under an acyclic split are disjoint. -/
theorem IsAcyclicSplit.disjoint_meetIrreds_parts {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    Disjoint
      ((C.traceFilterClosureSystem h.isBipartition.union_eq.subset).meetIrreds.image (· ∪ V₂))
      ((C.idealClosureSystem h.right_mem).meetIrreds.biUnion (C.maxExt V₂)) := by
  let C₁ := C.traceFilterClosureSystem h.isBipartition.union_eq.subset
  let C₂ := C.idealClosureSystem h.right_mem
  rw [Finset.disjoint_left]; intro X hL hR
  rcases Finset.mem_image.mp hL with ⟨M₁, hM₁, rfl⟩
  rcases Finset.mem_biUnion.mp hR with ⟨M₂, hM₂, hXmax⟩
  have hM₁V₁ : M₁ ⊆ V₁ := C₁.subset_ground_of_mem (C₁.mem_meetIrreds_iff.mp hM₁).mem
  have hcap₁ : (M₁ ∪ V₂) ∩ V₂ = V₂ :=
    union_inter_right_disj h.isBipartition.disjoint hM₁V₁ Finset.Subset.rfl
  have hcap₂ : (M₁ ∪ V₂) ∩ V₂ = M₂ := (C.mem_extensions_iff.mp (C.mem_maxExt_iff.mp hXmax).1).2
  exact (C₂.mem_meetIrreds_iff.mp hM₂).ne_ground (hcap₂.symm.trans hcap₁)

/-- Exact cardinality formula for `C.meetIrreds` under an acyclic split `(V₁, V₂)`. -/
theorem IsAcyclicSplit.card_meetIrreds {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    C.meetIrreds.card =
      (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).meetIrreds.card +
        ∑ M₂ ∈ (C.idealClosureSystem h.right_mem).meetIrreds, (C.maxExt V₂ M₂).card := by
  let C₁ := C.traceFilterClosureSystem h.isBipartition.union_eq.subset
  let C₂ := C.idealClosureSystem h.right_mem
  rw [h.meetIrreds_eq, Finset.card_union_of_disjoint h.disjoint_meetIrreds_parts]
  have hinj : Set.InjOn (· ∪ V₂) (C₁.meetIrreds : Set (Finset α)) := fun A hA B hB hAB ↦ by
    have hc := congrArg (· ∩ V₁) (show A ∪ V₂ = B ∪ V₂ from hAB)
    rwa [union_inter_left_disj h.isBipartition.disjoint
        (C₁.subset_ground_of_mem (C₁.mem_meetIrreds_iff.mp hA).mem) Finset.Subset.rfl,
      union_inter_left_disj h.isBipartition.disjoint
        (C₁.subset_ground_of_mem (C₁.mem_meetIrreds_iff.mp hB).mem) Finset.Subset.rfl] at hc
  rw [Finset.card_image_of_injOn hinj,
    Finset.card_biUnion (C.pairwiseDisjoint_maxExt V₂ (C₂.meetIrreds : Set (Finset α)))]

/-- Lower bound `|M(C₁)| + |M(C₂)| ≤ |M(C)|` on the number of meet-irreducible elements of a
closure system `C` admitting an acyclic split `(V₁, V₂)`. -/
theorem IsAcyclicSplit.add_card_meetIrreds_le {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).meetIrreds.card +
      (C.idealClosureSystem h.right_mem).meetIrreds.card ≤ C.meetIrreds.card := by
  let C₂ := C.idealClosureSystem h.right_mem
  rw [h.card_meetIrreds]
  refine Nat.add_le_add_left ?_ _
  have hsum : C₂.meetIrreds.card = ∑ _ ∈ C₂.meetIrreds, 1 := by simp
  rw [hsum]
  exact Finset.sum_le_sum fun M₂ hM₂ ↦
    C.one_le_card_maxExt_of_mem_ideal (C₂.meetIrreds_subset_closed hM₂)

private lemma fold_inter_union_eq {X₁ U : Finset α} (S : Finset (Finset α)) :
    X₁ ∪ S.fold (· ∩ ·) U id = S.fold (· ∩ ·) (X₁ ∪ U) (fun M ↦ X₁ ∪ M) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert M S hMS ih =>
    rw [Finset.fold_insert hMS, Finset.fold_insert hMS, id_eq, Finset.union_inter_distrib_left, ih]

private lemma fold_inter_union_mem {C : ClosureSystem V} {X₁ U : Finset α} (hU : X₁ ∪ U ∈ C)
    {S : Finset (Finset α)} (hS : ∀ M ∈ S, X₁ ∪ M ∈ C) :
    X₁ ∪ S.fold (· ∩ ·) U id ∈ C := by
  rw [fold_inter_union_eq]
  induction S using Finset.induction_on with
  | empty => exact hU
  | insert M S hMS ih =>
    rw [Finset.fold_insert hMS]
    exact C.inter_mem_of_mem (hS M (Finset.mem_insert_self M S))
      (ih fun N hN ↦ hS N (Finset.mem_insert_of_mem hN))

/-- Under an acyclic split `(V₁, V₂)`, every extension `X₁ ∪ X₂` of `X₂ ∈ ↓V₂` with `X₁ ⊆ V₁`
extends every `M₂ ∈ M₂(X₂)` and equals the intersection over `X₁ ∪ V₂` of `{X₁ ∪ M₂ | M₂ ∈ M₂(X₂)}`.
-/
theorem IsAcyclicSplit.eq_fold_inter_union_meetIrredsAbove {C : ClosureSystem V}
    {V₁ V₂ X₁ X₂ : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hX₂ : X₂ ∈ C.idealClosureSystem h.right_mem)
    (hX₁ : X₁ ∈ C.extTrace V₁ V₂ X₂) :
    (∀ M₂ ∈ (C.idealClosureSystem h.right_mem).meetIrredsAbove X₂,
        X₁ ∪ M₂ ∈ C.extensions V₂ M₂) ∧
      X₁ ∪ X₂ = ((C.idealClosureSystem h.right_mem).meetIrredsAbove X₂).fold
        (· ∩ ·) (X₁ ∪ V₂) (fun M₂ ↦ X₁ ∪ M₂) := by
  let C₂ := C.idealClosureSystem h.right_mem
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  have hX₁V₁ : X₁ ⊆ V₁ := C.subset_left_of_mem_extTrace hX₁
  refine ⟨fun M₂ hM₂ ↦ ?_, ?_⟩
  · rcases C₂.mem_meetIrredsAbove_iff.mp hM₂ with ⟨hM₂irr, hsub⟩
    have hM₂V₂ : M₂ ⊆ V₂ := C₂.subset_ground_of_mem hM₂irr.mem
    have hext := h.extTrace_mono hX₂ hM₂irr.mem hsub hX₁
    exact (C.union_mem_extensions_iff_mem hdisj hX₁V₁ hM₂V₂).mpr
      ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj hM₂V₂).mp hext).2
  · rw [← fold_inter_union_eq, ← C₂.eq_fold_inter_meetIrredsAbove hX₂]

/-- Characterization of acyclic splits from meet-irreducible elements of `↓V₂`: for a non-trivial
bipartition `(V₁, V₂)` of `V` with `V₂ ∈ C`, `(V₁, V₂)` is an acyclic split of `C` if and only if
`C.extTrace V₁ V₂ X₂ ⊆ C.extTrace V₁ V₂ X₂'` for every `X₂ ∈ ↓V₂` and every
`X₂' ∈ M₂(X₂) ∪ {V₂}`. -/
theorem isAcyclicSplit_iff_extTrace_mono_meetIrredsAbove {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) :
    C.IsAcyclicSplit V₁ V₂ ↔
      ∀ X₂ ∈ C.idealClosureSystem hV₂,
        ∀ X₂' ∈ insert V₂ ((C.idealClosureSystem hV₂).meetIrredsAbove X₂),
          C.extTrace V₁ V₂ X₂ ⊆ C.extTrace V₁ V₂ X₂' := by
  let C₂ := C.idealClosureSystem hV₂
  rw [C.isAcyclicSplit_iff_extTrace_mono hbip hV₂]
  refine ⟨fun hmono X₂ hX₂ X₂' hX₂' ↦ ?_, fun hmeet X₂ hX₂ X₂' hX₂' hsub X₁ hX₁ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hX₂' with hEq | hM₂
    · rw [hEq]; exact hmono X₂ hX₂ V₂ C₂.ground_mem_self (C₂.subset_ground_of_mem hX₂)
    · rcases C₂.mem_meetIrredsAbove_iff.mp hM₂ with ⟨hM₂irr, hsub⟩
      exact hmono X₂ hX₂ X₂' hM₂irr.mem hsub
  · have hU := hbip.union_eq; have hdisj := hbip.disjoint
    have hX₁V₁ : X₁ ⊆ V₁ := C.subset_left_of_mem_extTrace hX₁
    have hUV₂ : X₁ ∪ V₂ ∈ C :=
      ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj Finset.Subset.rfl).mp
        (hmeet X₂ hX₂ V₂ (Finset.mem_insert_self _ _) hX₁)).2
    have hUM : ∀ M₂ ∈ C₂.meetIrredsAbove X₂', X₁ ∪ M₂ ∈ C := fun M₂ hM₂ ↦ by
      rcases C₂.mem_meetIrredsAbove_iff.mp hM₂ with ⟨hM₂irr, hsub'⟩
      have hM₂in : M₂ ∈ insert V₂ (C₂.meetIrredsAbove X₂) :=
        Finset.mem_insert_of_mem (C₂.mem_meetIrredsAbove_iff.mpr ⟨hM₂irr, hsub.trans hsub'⟩)
      exact ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj
        (C₂.subset_ground_of_mem hM₂irr.mem)).mp (hmeet X₂ hX₂ M₂ hM₂in hX₁)).2
    have hUX₂' : X₁ ∪ X₂' ∈ C := by
      rw [C₂.eq_fold_inter_meetIrredsAbove hX₂']
      exact fold_inter_union_mem hUV₂ hUM
    exact (C.mem_extTrace_iff_subset_and_union_mem hU hdisj (C₂.subset_ground_of_mem hX₂')).mpr
      ⟨hX₁V₁, hUX₂'⟩

end MeetIrreduciblesUnderAcyclicSplit

section DuquenneGuiguesAndIntersections

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Pseudo-closed subsets of `V` with respect to `C` of cardinality at most `k`. -/
def pseudoClosedsUpTo (C : ClosureSystem V) : ℕ → Finset (Finset α)
  | 0 => V.powerset.filter fun P ↦ P.card = 0 ∧ P ∉ C
  | k + 1 =>
    let prev := C.pseudoClosedsUpTo k
    prev ∪ V.powerset.filter fun P ↦
      P.card = k + 1 ∧ P ∉ C ∧ ∀ Q ∈ prev, Q ⊂ P → C.closure Q ⊆ P

theorem pseudoClosedsUpTo_zero (C : ClosureSystem V) :
    C.pseudoClosedsUpTo 0 = V.powerset.filter fun P ↦ P.card = 0 ∧ P ∉ C := rfl

theorem pseudoClosedsUpTo_succ (C : ClosureSystem V) (k : ℕ) :
    C.pseudoClosedsUpTo (k + 1) =
      C.pseudoClosedsUpTo k ∪ V.powerset.filter fun P ↦
        P.card = k + 1 ∧ P ∉ C ∧ ∀ Q ∈ C.pseudoClosedsUpTo k, Q ⊂ P → C.closure Q ⊆ P := rfl

private lemma mem_pseudoClosedsUpTo_basic {C : ClosureSystem V} :
    ∀ {k : ℕ} {P : Finset α}, P ∈ C.pseudoClosedsUpTo k → P ⊆ V ∧ P.card ≤ k ∧ P ∉ C
  | 0, _, hP => by
    rcases Finset.mem_filter.mp hP with ⟨hPV, hc, hnotC⟩
    exact ⟨Finset.mem_powerset.mp hPV, hc.le, hnotC⟩
  | k + 1, _, hP => by
    rcases Finset.mem_union.mp hP with hprev | hnew
    · rcases mem_pseudoClosedsUpTo_basic hprev with ⟨hPV, hle, hnotC⟩
      exact ⟨hPV, Nat.le_succ_of_le hle, hnotC⟩
    · rcases Finset.mem_filter.mp hnew with ⟨hPV, hc, hnotC, _⟩
      exact ⟨Finset.mem_powerset.mp hPV, hc.le, hnotC⟩

private lemma mem_pseudoClosedsUpTo_stable {C : ClosureSystem V} {P : Finset α} {m : ℕ}
    (hcard : P.card ≤ m) :
    ∀ {k : ℕ}, m ≤ k → (P ∈ C.pseudoClosedsUpTo k ↔ P ∈ C.pseudoClosedsUpTo m)
  | 0, hm => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; rfl
  | k + 1, hm => by
    rcases Nat.of_le_succ hm with hle | rfl
    · simp only [pseudoClosedsUpTo, Finset.mem_union, Finset.mem_filter]
      rw [mem_pseudoClosedsUpTo_stable hcard hle]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hc, _⟩ ↦ by omega, Or.inl⟩
    · rfl

/-- The finite family of pseudo-closed subsets of `V` with respect to a closure system `C`. -/
def pseudoCloseds (C : ClosureSystem V) : Finset (Finset α) :=
  C.pseudoClosedsUpTo V.card

theorem pseudoCloseds_def (C : ClosureSystem V) :
    C.pseudoCloseds = C.pseudoClosedsUpTo V.card := rfl

/-- Recursive characterization of pseudo-closed sets: `P ∈ C.pseudoCloseds` iff `P ⊆ V`, `P ∉ C`,
and `C.closure Q ⊆ P` for every pseudo-closed `Q ⊂ P`. -/
theorem mem_pseudoCloseds_iff {C : ClosureSystem V} {P : Finset α} :
    P ∈ C.pseudoCloseds ↔
      P ⊆ V ∧ P ∉ C ∧ ∀ Q ∈ C.pseudoCloseds, Q ⊂ P → C.closure Q ⊆ P := by
  rw [pseudoCloseds_def]
  refine ⟨fun hP ↦ ?_, fun ⟨hPV, hnotC, hsub⟩ ↦ ?_⟩
  · rcases mem_pseudoClosedsUpTo_basic hP with ⟨hPV, hleV, hnotC⟩
    have hPc : P ∈ C.pseudoClosedsUpTo P.card :=
      (mem_pseudoClosedsUpTo_stable le_rfl hleV).mp hP
    refine ⟨hPV, hnotC, fun Q hQ hQP ↦ ?_⟩
    cases hcardP : P.card with
    | zero =>
      rw [Finset.card_eq_zero.mp hcardP] at hQP
      exact False.elim (Finset.not_ssubset_empty Q hQP)
    | succ k =>
      rw [hcardP, pseudoClosedsUpTo, Finset.mem_union] at hPc
      rcases hPc with hprev | hnew
      · have hle := (mem_pseudoClosedsUpTo_basic hprev).2.1; omega
      · have hQlt : Q.card ≤ k := by have := Finset.card_lt_card hQP; omega
        have hQk : Q ∈ C.pseudoClosedsUpTo k :=
          (mem_pseudoClosedsUpTo_stable hQlt (by omega)).mp hQ
        exact (Finset.mem_filter.mp hnew).2.2.2 Q hQk hQP
  · have hleV : P.card ≤ V.card := Finset.card_le_card hPV
    rw [mem_pseudoClosedsUpTo_stable le_rfl hleV]
    cases hcardP : P.card with
    | zero =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPV, hcardP, hnotC⟩
    | succ k =>
      rw [pseudoClosedsUpTo, Finset.mem_union]
      refine Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hPV, hcardP, hnotC, fun Q hQk hQP ↦ ?_⟩)
      have hQV : Q ∈ C.pseudoClosedsUpTo V.card :=
        (mem_pseudoClosedsUpTo_stable (mem_pseudoClosedsUpTo_basic hQk).2.1 (by omega)).mpr hQk
      exact hsub Q hQV hQP

/-- The unit-expanded Duquenne–Guigues (canonical minimum) implicational base
`{P → b | P ∈ C.pseudoCloseds, b ∈ C.closure P \ P}` of a closure system `C`. -/
def duquenneGuiguesBase (C : ClosureSystem V) : ImplicationalBase V where
  rules := C.pseudoCloseds.biUnion fun P ↦ (C.closure P \ P).image (Implication.mk P)
  subset_ground r hr := by
    rcases Finset.mem_biUnion.mp hr with ⟨P, hP, hrP⟩
    rcases Finset.mem_image.mp hrP with ⟨b, hb, rfl⟩
    exact ⟨(mem_pseudoCloseds_iff.mp hP).1, C.closure_subset_ground P (Finset.mem_sdiff.mp hb).1⟩

theorem duquenneGuiguesBase_def (C : ClosureSystem V) :
    C.duquenneGuiguesBase.rules =
      C.pseudoCloseds.biUnion fun P ↦ (C.closure P \ P).image (Implication.mk P) := rfl

@[simp, grind =] theorem mem_duquenneGuiguesBase_rules_iff {C : ClosureSystem V}
    {r : Implication α} :
    r ∈ C.duquenneGuiguesBase.rules ↔
      r.premise ∈ C.pseudoCloseds ∧ r.conclusion ∈ C.closure r.premise \ r.premise := by
  rw [duquenneGuiguesBase_def, Finset.mem_biUnion]
  refine ⟨fun ⟨P, hP, hr⟩ ↦ ?_, fun ⟨hP, hc⟩ ↦
    ⟨r.premise, hP, Finset.mem_image.mpr ⟨r.conclusion, hc, by ext <;> rfl⟩⟩⟩
  rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩; exact ⟨hP, hb⟩

/-- The Duquenne–Guigues base of any finite closure system `C` represents `C`. -/
@[simp, grind =] theorem closureSystem_duquenneGuiguesBase (C : ClosureSystem V) :
    C.duquenneGuiguesBase.closureSystem = C := by
  apply ext_mem; intro X; rw [ImplicationalBase.mem_closureSystem_iff]
  refine ⟨fun ⟨hXV, hSat⟩ ↦ ?_, fun hXC ↦ ⟨C.subset_ground_of_mem hXC, fun r hr hp ↦
    C.closure_subset_of_mem hXC hp
      (Finset.mem_sdiff.mp (mem_duquenneGuiguesBase_rules_iff.mp hr).2).1⟩⟩
  by_contra hnotC
  have hcl_sub : ∀ Q ∈ C.pseudoCloseds, Q ⊆ X → C.closure Q ⊆ X := fun Q hQ hQX b hb ↦ by
    by_cases hbQ : b ∈ Q
    · exact hQX hbQ
    · exact hSat ⟨Q, b⟩
        (mem_duquenneGuiguesBase_rules_iff.mpr ⟨hQ, Finset.mem_sdiff.mpr ⟨hb, hbQ⟩⟩) hQX
  have hXpseudo : X ∈ C.pseudoCloseds :=
    mem_pseudoCloseds_iff.mpr ⟨hXV, hnotC, fun Q hQ hQX ↦ hcl_sub Q hQ hQX.subset⟩
  have hne : C.closure X ≠ X := fun hEq ↦ hnotC (C.closure_eq_self_iff.mp hEq)
  obtain ⟨b, hbCl, hbnotX⟩ := Finset.not_subset.mp
    fun hsub ↦ hne (Finset.Subset.antisymm hsub (C.subset_closure hXV))
  exact hbnotX (hcl_sub X hXpseudo Finset.Subset.rfl hbCl)

private lemma mem_fold_inter_iff_local {S : Finset (Finset α)} {U : Finset α} {x : α} :
    x ∈ S.fold (· ∩ ·) U id ↔ x ∈ U ∧ ∀ Y ∈ S, x ∈ Y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert Y S hYS ih =>
    rw [Finset.fold_insert hYS, Finset.mem_inter, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]; tauto

/-- Closure system over `V` generated by closing a finite family `G` under intersections over
`V`. -/
def ofIntersections (V : Finset α) (G : Finset (Finset α)) : ClosureSystem V where
  closed := V.powerset.filter fun X ↦ (G.filter (X ⊆ ·)).fold (· ∩ ·) V id = X
  subset_ground _ hX := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  ground_mem := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by
    ext x; rw [mem_fold_inter_iff_local]
    simp only [Finset.mem_filter, and_imp]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ _ hVY ↦ hVY hx⟩⟩⟩
  inter_mem A₁ h₁ A₂ h₂ := by
    rcases Finset.mem_filter.mp h₁ with ⟨h₁V, h₁eq⟩
    rcases Finset.mem_filter.mp h₂ with ⟨_, h₂eq⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp h₁V)), ?_⟩
    ext x; rw [mem_fold_inter_iff_local, Finset.mem_inter]
    simp only [Finset.mem_filter, and_imp]
    refine ⟨fun ⟨hxV, hall⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx₁, hx₂⟩ ↦
      ⟨(Finset.mem_powerset.mp h₁V) hx₁, fun _ _ hsub ↦ hsub (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)⟩⟩
    · rw [← h₁eq, mem_fold_inter_iff_local]
      exact ⟨hxV, fun Y hYG ↦ hall Y (Finset.mem_filter.mp hYG).1
        (Finset.inter_subset_left.trans (Finset.mem_filter.mp hYG).2)⟩
    · rw [← h₂eq, mem_fold_inter_iff_local]
      exact ⟨hxV, fun Y hYG ↦ hall Y (Finset.mem_filter.mp hYG).1
        (Finset.inter_subset_right.trans (Finset.mem_filter.mp hYG).2)⟩

theorem ofIntersections_def (V : Finset α) (G : Finset (Finset α)) :
    (ofIntersections V G).closed =
      V.powerset.filter fun X ↦ (G.filter (X ⊆ ·)).fold (· ∩ ·) V id = X := rfl

/-- The closed sets of `ofIntersections V G` are precisely the intersections over `V` of subsets of
`G`. -/
theorem ofIntersections_closed_eq_image (V : Finset α) (G : Finset (Finset α)) :
    (ofIntersections V G).closed = G.powerset.image fun S ↦ S.fold (· ∩ ·) V id := by
  ext X; simp only [ofIntersections_def, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  refine ⟨fun ⟨_, hEq⟩ ↦ ⟨G.filter (X ⊆ ·), Finset.filter_subset _ _, hEq⟩, ?_⟩
  rintro ⟨S, hSG, rfl⟩
  refine ⟨fun _ hx ↦ (mem_fold_inter_iff_local.mp hx).1, ?_⟩
  ext x; simp only [mem_fold_inter_iff_local, Finset.mem_filter, and_imp]
  exact ⟨fun ⟨hxV, hall⟩ ↦ ⟨hxV, fun Y hYS ↦
    hall Y (hSG hYS) fun _ hz ↦ (mem_fold_inter_iff_local.mp hz).2 Y hYS⟩,
    fun ⟨hxV, hS⟩ ↦ ⟨hxV, fun Y _ hsub ↦ hsub (mem_fold_inter_iff_local.mpr ⟨hxV, hS⟩)⟩⟩

end DuquenneGuiguesAndIntersections

end ClosureSystem

section RunningExampleMeetIrreds

/-- In the running example, the meet-irreducible elements of `(runningBase.restrict runningV₁)` are
`{{1}, {1, 3}, {2}, {2, 3}}`. -/
theorem runningBase_restrict_left_meetIrreds :
    (runningBase.restrict runningV₁).closureSystem.meetIrreds =
      {{1}, {1, 3}, {2}, {2, 3}} := by decide

/-- In the running example, the meet-irreducible elements of `↑V₂ : V₁` are
`{{1}, {1, 3}, {2}, {2, 3}}`. -/
theorem runningBase_traceFilter_meetIrreds :
    (runningBase.closureSystem.traceFilterClosureSystem
      runningBase_closureSystem_isAcyclicSplit.isBipartition.union_eq.subset).meetIrreds =
      {{1}, {1, 3}, {2}, {2, 3}} := by
  rw [← runningBase_isAcyclicSplit.restrict_left_closureSystem_eq]
  exact runningBase_restrict_left_meetIrreds

/-- In the running example, the meet-irreducible elements of `(runningBase.restrict runningV₂)` are
`{∅, {4, 6}, {5, 6}}`. -/
theorem runningBase_restrict_right_meetIrreds :
    (runningBase.restrict runningV₂).closureSystem.meetIrreds =
      {∅, {4, 6}, {5, 6}} := by decide

/-- In the running example, the meet-irreducible elements of `↓V₂` are `{∅, {4, 6}, {5, 6}}`. -/
theorem runningBase_ideal_meetIrreds :
    (runningBase.closureSystem.idealClosureSystem
      runningBase_closureSystem_isAcyclicSplit.right_mem).meetIrreds =
      {∅, {4, 6}, {5, 6}} := by
  rw [← runningBase_isAcyclicSplit.restrict_right_closureSystem_eq runningBase_isStandardBase]
  exact runningBase_restrict_right_meetIrreds

/-- Maximal extensions of `∅`, `{4, 6}`, and `{5, 6}` in the running example. -/
theorem runningBase_maxExt_meetIrreds_right :
    runningBase.closureSystem.maxExt runningV₂ ∅ = {{3}} ∧
      runningBase.closureSystem.maxExt runningV₂ {4, 6} = {{2, 4, 6}, {3, 4, 6}} ∧
      runningBase.closureSystem.maxExt runningV₂ {5, 6} = {{1, 5, 6}, {3, 5, 6}} := by decide

/-- `{2, 3, 4, 5, 6}` belongs to the Type-(1) meet-irreducible class `{M₁ ∪ V₂ | M₁ ∈ M₁}`,
obtained from `{2, 3} ∈ M₁` and `runningV₂`. -/
theorem runningBase_type_one_two_three_four_five_six :
    ({2, 3} : Finset ℕ) ∈ (runningBase.restrict runningV₁).closureSystem.meetIrreds ∧
      ({2, 3} : Finset ℕ) ∪ runningV₂ = {2, 3, 4, 5, 6} ∧
      ({2, 3, 4, 5, 6} : Finset ℕ) ∈
        (runningBase.restrict runningV₁).closureSystem.meetIrreds.image (· ∪ runningV₂) := by
  decide

/-- `{3, 5, 6}` belongs to the Type-(2) meet-irreducible class as a maximal extension of
`{5, 6} ∈ M₂`. -/
theorem runningBase_type_two_three_five_six :
    ({5, 6} : Finset ℕ) ∈ (runningBase.restrict runningV₂).closureSystem.meetIrreds ∧
      ({3, 5, 6} : Finset ℕ) ∈ runningBase.closureSystem.maxExt runningV₂ {5, 6} ∧
      ({3, 5, 6} : Finset ℕ) ∈
        (runningBase.restrict runningV₂).closureSystem.meetIrreds.biUnion
          (runningBase.closureSystem.maxExt runningV₂) := by decide

/-- Exact nine-element family of meet-irreducible elements of `runningBase.closureSystem`. -/
theorem runningBase_closureSystem_meetIrreds :
    runningBase.closureSystem.meetIrreds =
      {{3}, {2, 4, 6}, {3, 4, 6}, {1, 5, 6}, {3, 5, 6},
        {1, 4, 5, 6}, {1, 3, 4, 5, 6}, {2, 4, 5, 6}, {2, 3, 4, 5, 6}} := by decide

end RunningExampleMeetIrreds

section Section4Examples

/-! ### Example 1: Duquenne–Guigues base hiding an acyclic split -/

/-- Ground set `{1, 2, 3, 4}` for the Duquenne–Guigues split-hiding example. -/
def exampleDGHideGround : Finset ℕ := {1, 2, 3, 4}
theorem exampleDGHideGround_def : exampleDGHideGround = ({1, 2, 3, 4} : Finset ℕ) := rfl

/-- Implicational base `Σ = {1 → 4, 124 → 3, 3 → 4}` over `{1, 2, 3, 4}`. -/
def exampleDGHideBase : ImplicationalBase exampleDGHideGround where
  rules := {⟨{1}, 4⟩, ⟨{1, 2, 4}, 3⟩, ⟨{3}, 4⟩}
  subset_ground := by decide

theorem exampleDGHideBase_def :
    exampleDGHideBase.rules = ({⟨{1}, 4⟩, ⟨{1, 2, 4}, 3⟩, ⟨{3}, 4⟩} : Finset (Implication ℕ)) :=
  rfl

/-- Equivalent implicational base `Σ' = {1 → 4, 12 → 3, 3 → 4}` over `{1, 2, 3, 4}`. -/
def exampleDGHideAltBase : ImplicationalBase exampleDGHideGround where
  rules := {⟨{1}, 4⟩, ⟨{1, 2}, 3⟩, ⟨{3}, 4⟩}
  subset_ground := by decide

theorem exampleDGHideAltBase_def :
    exampleDGHideAltBase.rules = ({⟨{1}, 4⟩, ⟨{1, 2}, 3⟩, ⟨{3}, 4⟩} : Finset (Implication ℕ)) :=
  rfl

/-- `exampleDGHideBase` and `exampleDGHideAltBase` are equivalent implicational bases. -/
theorem exampleDGHideBase_equiv : exampleDGHideBase.Equiv exampleDGHideAltBase := by
  rw [ImplicationalBase.equiv_iff]; decide

/-- `exampleDGHideBase` is the Duquenne–Guigues base of its closure system. -/
theorem exampleDGHideBase_eq_duquenneGuiguesBase :
    exampleDGHideBase.closureSystem.duquenneGuiguesBase = exampleDGHideBase :=
  ImplicationalBase.ext (by decide)

/-- `({1, 2, 4}, {3})` is a split of `exampleDGHideBase`. -/
theorem exampleDGHideBase_isSplit : exampleDGHideBase.IsSplit {1, 2, 4} {3} := by decide

/-- Up to symmetry, `({1, 2, 4}, {3})` is the unique split of `exampleDGHideBase`. -/
theorem exampleDGHideBase_isSplit_iff (V₁ V₂ : Finset ℕ) :
    exampleDGHideBase.IsSplit V₁ V₂ ↔
      (V₁ = {1, 2, 4} ∧ V₂ = {3}) ∨ (V₁ = {3} ∧ V₂ = {1, 2, 4}) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hV₁ : V₁ ∈ exampleDGHideGround.powerset :=
      Finset.mem_powerset.mpr h.isBipartition.subset_left
    have hV₂ : V₂ = exampleDGHideGround \ V₁ := by
      ext x; simp only [Finset.mem_sdiff]
      rw [← h.isBipartition.union_eq, Finset.mem_union]
      exact ⟨fun hx₂ ↦ ⟨Or.inr hx₂, Finset.disjoint_right.mp h.isBipartition.disjoint hx₂⟩,
        fun ⟨hx, hx₁⟩ ↦ hx.resolve_left hx₁⟩
    subst hV₂
    have hall : ∀ A ∈ exampleDGHideGround.powerset,
        exampleDGHideBase.IsSplit A (exampleDGHideGround \ A) →
        (A = {1, 2, 4} ∧ exampleDGHideGround \ A = {3}) ∨
          (A = {3} ∧ exampleDGHideGround \ A = {1, 2, 4}) := by decide
    exact hall V₁ hV₁ h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact exampleDGHideBase_isSplit
    · exact exampleDGHideBase_isSplit.symm

/-- `exampleDGHideBase` has no acyclic split. -/
theorem not_hasAcyclicSplit_exampleDGHideBase : ¬ exampleDGHideBase.HasAcyclicSplit := by decide

/-- `exampleDGHideAltBase` admits the acyclic split `({1, 2}, {3, 4})`. -/
theorem exampleDGHideAltBase_isAcyclicSplit :
    exampleDGHideAltBase.IsAcyclicSplit {1, 2} {3, 4} := by decide

/-- Consequently, `exampleDGHideBase.closureSystem` admits the acyclic split `({1, 2}, {3, 4})`
even though its Duquenne–Guigues base `exampleDGHideBase` has no acyclic split. -/
theorem exampleDGHideBase_closureSystem_isAcyclicSplit :
    exampleDGHideBase.closureSystem.IsAcyclicSplit {1, 2} {3, 4} := by
  rw [show exampleDGHideBase.closureSystem = exampleDGHideAltBase.closureSystem from
    exampleDGHideBase_equiv]
  exact exampleDGHideAltBase_isAcyclicSplit.closureSystem_isAcyclicSplit (by decide)

/-! ### Example 2: Monotonicity of extension traces on `M₂` alone is insufficient -/

/-- Ground set `V = {1, 2, 3, 4, 5}` of the `M₂`-monotonicity counterexample. -/
def failMonoGround : Finset ℕ := {1, 2, 3, 4, 5}
theorem failMonoGround_def : failMonoGround = ({1, 2, 3, 4, 5} : Finset ℕ) := rfl

/-- Left factor `V₁ = {4, 5}` of the `M₂`-monotonicity counterexample. -/
def failMonoV₁ : Finset ℕ := {4, 5}
theorem failMonoV₁_def : failMonoV₁ = ({4, 5} : Finset ℕ) := rfl

/-- Right factor `V₂ = {1, 2, 3}` of the `M₂`-monotonicity counterexample. -/
def failMonoV₂ : Finset ℕ := {1, 2, 3}
theorem failMonoV₂_def : failMonoV₂ = ({1, 2, 3} : Finset ℕ) := rfl

/-- Generating family `{{1,2,3,4}, {1,2,3,5}, {1,4}, {2,4}, {2,5}, {3,4}, {3,5}}` of
meet-irreducible closed sets for the `M₂`-monotonicity counterexample. -/
def failMonoMeetSet : Finset (Finset ℕ) :=
  {{1, 2, 3, 4}, {1, 2, 3, 5}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}}

theorem failMonoMeetSet_def :
    failMonoMeetSet =
      ({{1, 2, 3, 4}, {1, 2, 3, 5}, {1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}} :
        Finset (Finset ℕ)) := rfl

/-- Closure system over `{1, 2, 3, 4, 5}` generated by intersections of `failMonoMeetSet`. -/
def failMonoClosureSystem : ClosureSystem failMonoGround :=
  ClosureSystem.ofIntersections failMonoGround failMonoMeetSet

theorem failMonoClosureSystem_def :
    failMonoClosureSystem = ClosureSystem.ofIntersections failMonoGround failMonoMeetSet := rfl

theorem failMono_isBipartition :
    ClosureSystem.IsBipartition failMonoGround failMonoV₁ failMonoV₂ := by decide

theorem failMonoClosureSystem_isStandard : failMonoClosureSystem.IsStandard := by decide

theorem failMonoV₂_mem_failMonoClosureSystem : failMonoV₂ ∈ failMonoClosureSystem := by decide

/-- The meet-irreducible elements of `failMonoClosureSystem` are `failMonoMeetSet`. -/
theorem failMonoClosureSystem_meetIrreds :
    failMonoClosureSystem.meetIrreds = failMonoMeetSet := by decide

/-- In `failMonoClosureSystem`, `↑V₂ : V₁` is the Boolean closure system over `{4, 5}` (represented
by `Σ₁ = ∅`) with meet-irreducibles `{{4}, {5}}`. -/
theorem failMonoClosureSystem_traceFilter_meetIrreds :
    (failMonoClosureSystem.traceFilterClosureSystem
      failMono_isBipartition.union_eq.subset).IsBoolean ∧
    (failMonoClosureSystem.traceFilterClosureSystem
      failMono_isBipartition.union_eq.subset).meetIrreds = {{4}, {5}} := by
  rw [ClosureSystem.isBoolean_iff]; decide

/-- Implicational base `Σ₂ = {12 → 3, 13 → 2, 23 → 1}` for `↓V₂` in the counterexample. -/
def failMonoRightBase : ImplicationalBase failMonoV₂ where
  rules := {⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩}
  subset_ground := by decide

theorem failMonoRightBase_def :
    failMonoRightBase.rules =
      ({⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩} : Finset (Implication ℕ)) := rfl

/-- `failMonoRightBase` represents `↓V₂`, whose meet-irreducibles are `{{1}, {2}, {3}}`. -/
theorem failMonoClosureSystem_ideal_meetIrreds :
    failMonoRightBase.closureSystem =
      failMonoClosureSystem.idealClosureSystem failMonoV₂_mem_failMonoClosureSystem ∧
    (failMonoClosureSystem.idealClosureSystem failMonoV₂_mem_failMonoClosureSystem).meetIrreds =
      {{1}, {2}, {3}} := by decide

/-- Monotonicity of extension traces holds between all comparable pairs in `M₂ = {{1}, {2}, {3}}`
(which forms an antichain). -/
theorem failMonoClosureSystem_extTrace_mono_on_meetIrreds :
    let M₂ :=
      (failMonoClosureSystem.idealClosureSystem failMonoV₂_mem_failMonoClosureSystem).meetIrreds
    IsAntichain (· ⊆ ·) (M₂ : Set (Finset ℕ)) ∧
      ∀ Ma ∈ M₂, ∀ Mb ∈ M₂, Ma ⊆ Mb →
        failMonoClosureSystem.extTrace failMonoV₁ failMonoV₂ Ma ⊆
          failMonoClosureSystem.extTrace failMonoV₁ failMonoV₂ Mb := by
  refine ⟨?_, by decide⟩
  have hanti : ∀ A ∈ ({{1}, {2}, {3}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{1}, {2}, {3}} : Finset (Finset ℕ)), A ≠ B → ¬ A ⊆ B := by decide
  intro A hA B hB hne hsub
  change A ∈ (failMonoClosureSystem.idealClosureSystem
    failMonoV₂_mem_failMonoClosureSystem).meetIrreds at hA
  change B ∈ (failMonoClosureSystem.idealClosureSystem
    failMonoV₂_mem_failMonoClosureSystem).meetIrreds at hB
  rw [failMonoClosureSystem_ideal_meetIrreds.2] at hA hB
  exact hanti A hA B hB hne hsub

/-- `{5}` belongs to `Ext(∅) : V₁` (and is maximal therein) yet `{5} ∉ Ext({1}) : V₁`. -/
theorem failMonoClosureSystem_five_extTrace_witness :
    ({5} : Finset ℕ) ∈ failMonoClosureSystem.extTrace failMonoV₁ failMonoV₂ ∅ ∧
      (∀ Y ∈ failMonoClosureSystem.extTrace failMonoV₁ failMonoV₂ ∅, ({5} : Finset ℕ) ⊆ Y →
        ({5} : Finset ℕ) = Y) ∧
      ({5} : Finset ℕ) ∉ failMonoClosureSystem.extTrace failMonoV₁ failMonoV₂ {1} := by decide

/-- `(failMonoV₁, failMonoV₂)` is not an acyclic split of `failMonoClosureSystem`. -/
theorem not_isAcyclicSplit_failMonoClosureSystem :
    ¬ failMonoClosureSystem.IsAcyclicSplit failMonoV₁ failMonoV₂ := by decide

/-! ### Example 3: Almost-acyclic split on a lower-bounded closure system -/

/-- Ground set `{1, 2, 3}` of the almost-acyclic split example. -/
def almostAcyclicGround : Finset ℕ := {1, 2, 3}
theorem almostAcyclicGround_def : almostAcyclicGround = ({1, 2, 3} : Finset ℕ) := rfl

/-- Implicational base `Σ = {12 → 3, 3 → 1}` over `{1, 2, 3}`. -/
def almostAcyclicBase : ImplicationalBase almostAcyclicGround where
  rules := {⟨{1, 2}, 3⟩, ⟨{3}, 1⟩}
  subset_ground := by decide

theorem almostAcyclicBase_def :
    almostAcyclicBase.rules = ({⟨{1, 2}, 3⟩, ⟨{3}, 1⟩} : Finset (Implication ℕ)) := rfl

/-- Sub-base `Σ_acyc = {12 → 3}` obtained by removing the unitary implication `3 → 1`. -/
def almostAcyclicRemovedBase : ImplicationalBase almostAcyclicGround where
  rules := {⟨{1, 2}, 3⟩}
  subset_ground := by decide

theorem almostAcyclicRemovedBase_def :
    almostAcyclicRemovedBase.rules = ({⟨{1, 2}, 3⟩} : Finset (Implication ℕ)) := rfl

theorem almostAcyclicRemovedBase_rules_eq_erase :
    almostAcyclicRemovedBase.rules = almostAcyclicBase.rules.erase ⟨{3}, 1⟩ := by decide

theorem almostAcyclicBase_eq_duquenneGuiguesBase :
    almostAcyclicBase.closureSystem.duquenneGuiguesBase = almostAcyclicBase :=
  ImplicationalBase.ext (by decide)

/-- `almostAcyclicBase` contains the directed cycle `1 → 3 → 1` and is therefore not acyclic. -/
theorem not_isAcyclic_almostAcyclicBase : ¬ almostAcyclicBase.IsAcyclic := fun h ↦
  h 1 (by decide) <| Relation.TransGen.tail
    (Relation.TransGen.single ⟨⟨{1, 2}, 3⟩, by decide, by decide, rfl⟩)
    ⟨⟨{3}, 1⟩, by decide, by decide, rfl⟩

/-- `almostAcyclicBase` has no acyclic split. -/
theorem not_hasAcyclicSplit_almostAcyclicBase : ¬ almostAcyclicBase.HasAcyclicSplit := by decide

/-- `almostAcyclicBase` admits the split `({1, 2}, {3})`. -/
theorem almostAcyclicBase_isSplit : almostAcyclicBase.IsSplit {1, 2} {3} := by decide

private lemma almostAcyclicRemovedBase_lt_of_step {u v : ℕ}
    (h : almostAcyclicRemovedBase.IsImpStep u v) : u < v := by
  have hall : ∀ r ∈ almostAcyclicRemovedBase.rules, ∀ x ∈ r.premise, x < r.conclusion := by decide
  rcases h with ⟨r, hr, hu, rfl⟩; exact hall r hr u hu

private lemma almostAcyclicRemovedBase_lt_of_transGen {u : ℕ} :
    ∀ {v : ℕ}, Relation.TransGen almostAcyclicRemovedBase.IsImpStep u v → u < v
  | _, .single h => almostAcyclicRemovedBase_lt_of_step h
  | _, .tail hp hs =>
    (almostAcyclicRemovedBase_lt_of_transGen hp).trans (almostAcyclicRemovedBase_lt_of_step hs)

/-- `almostAcyclicRemovedBase` (`{12 → 3}`) is acyclic. -/
theorem almostAcyclicRemovedBase_isAcyclic : almostAcyclicRemovedBase.IsAcyclic :=
  fun _ _ hcyc ↦ Nat.lt_irrefl _ (almostAcyclicRemovedBase_lt_of_transGen hcyc)

/-- Removing `3 → 1` makes `({1, 2}, {3})` an acyclic split of `almostAcyclicRemovedBase`. -/
theorem almostAcyclicRemovedBase_isAcyclicSplit :
    almostAcyclicRemovedBase.IsAcyclicSplit {1, 2} {3} := by decide

end Section4Examples

end Papers.arxiv_2202_05536
