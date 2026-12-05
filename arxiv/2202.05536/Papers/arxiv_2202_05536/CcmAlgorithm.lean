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

public import PaperLib.Combinatorics.Hypergraph.Dualization
public import Papers.arxiv_2202_05536.AcyclicRecognition
public import Papers.arxiv_2202_05536.DecompositionTree
public import Papers.arxiv_2202_05536.MeetIrreducibles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic-Split `CCM`, Hypergraph Dualization Reduction, and Layered Bases

This module formalizes Section 3.3 of Lhouari Nourine and Simon Vilmin, *"Hierarchical
decompositions of implicational bases for the enumeration of meet-irreducible elements"*,
`arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged in
`arxiv.tex`), under standard Lean axioms.

## Main declarations
- **Boolean `MaxExt` reduction**: `ClosureSystem.meetIrreds_powerset`,
  `ImplicationalBase.booleanForbiddenHypergraph`, `ImplicationalBase.booleanMaxExt`,
  `ImplicationalBase.booleanMaxExt_fst`, and `ImplicationalBase.booleanMaxExt_calls_le`.
- **Acyclic-split `CCM`, `BuildTree`, and running example**:
  `ImplicationalBase.IsAcyclicSigmaTree`, `ImplicationalBase.buildAcyclicTree`,
  `ImplicationalBase.sigmaTreeCcm`, `runningAcyclicTree`, and `runningBase_sigmaTreeCcm`.
- **Layered bases and specializations**: `ImplicationalBase.IsLayeredPartition`,
  `ImplicationalBase.layeredCcm`, `ImplicationalBase.layeredCcm_fst`,
  `ImplicationalBase.layeredCcm_calls_le`, `ImplicationalBase.IsRankedPartition`,
  `ClosureSystem.unaryBase`, `ClosureSystem.distributiveLayeredParts`, and
  `ClosureSystem.exists_layered_standardBase_of_isStandard_isDistributive`.

## Source correspondence
Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):
- Boolean `MaxExt` reduction (lines 2654–2657, 2750–2753): `ImplicationalBase.booleanMaxExt`.
- Acyclic `BuildTree` and running example (`fig:trad:over-ex-tree`,
  `fig:trad:over-ex-decomposition`, lines 2658–2726): `ImplicationalBase.buildAcyclicTree`,
  `ImplicationalBase.sigmaTreeCcm`, and `runningAcyclicTree`.
- Layered-base `CCM` theorem and specializations (lines 2730–2763):
  `ImplicationalBase.layeredCcm_fst`, `ImplicationalBase.layeredCcm_calls_le`, and
  `ClosureSystem.exists_layered_standardBase_of_isStandard_isDistributive`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2202_05536

namespace ClosureSystem
section BooleanMeetIrreds
variable {α : Type*} [DecidableEq α] {V : Finset α}
@[simp, grind =] theorem meetIrreds_of_ground_empty (C : ClosureSystem (∅ : Finset α)) :
    C.meetIrreds = ∅ := by
  ext M; rw [C.mem_meetIrreds_iff]; simp only [Finset.notMem_empty, iff_false]
  exact fun hM ↦ hM.ne_ground (Finset.subset_empty.mp (C.subset_ground_of_mem hM.mem))
/-- The meet-irreducible elements of `ClosureSystem.powerset V` are `{V.erase u | u ∈ V}`. -/
@[simp, grind =] theorem meetIrreds_powerset (V : Finset α) : (ClosureSystem.powerset
    V).meetIrreds = V.image fun u ↦ V.erase u := by
  ext M; rw [(ClosureSystem.powerset V).mem_meetIrreds_iff, Finset.mem_image]; constructor
  · intro hM; have hMV : M ⊆ V := (ClosureSystem.powerset V).subset_ground_of_mem hM.mem
    obtain ⟨u, huV, huM⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hMV hM.ne_ground)
    have h1 := mem_powerset_iff.mpr (Finset.insert_subset huV hMV)
    have h2 := mem_powerset_iff.mpr (Finset.erase_subset u V)
    have hcap : M = insert u M ∩ V.erase u := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun hxM ↦ ⟨Or.inr hxM, fun hxu ↦ huM (hxu ▸ hxM), hMV hxM⟩, ?_⟩
      rintro ⟨rfl | hxM, hne, _⟩
      · exact False.elim (hne rfl)
      · exact hxM
    exact ⟨u, huV, (hM.eq_or_eq h1 h2 hcap).elim
      (fun hEq ↦ False.elim (huM (hEq.symm ▸ Finset.mem_insert_self u M))) Eq.symm⟩
  · rintro ⟨u, huV, rfl⟩; refine ⟨mem_powerset_iff.mpr (Finset.erase_subset u V),
      fun hEq ↦ Finset.notMem_erase u V (hEq.symm ▸ huV), fun C₁ h₁ C₂ h₂ hEq ↦ ?_⟩
    have h₁V := mem_powerset_iff.mp h₁; have h₂V := mem_powerset_iff.mp h₂
    by_cases hu₁ : u ∈ C₁
    · have hC₁eq : C₁ = V := Finset.Subset.antisymm h₁V fun x hxV ↦
        if hxu : x = u then hxu ▸ hu₁
        else Finset.inter_subset_left (hEq ▸ Finset.mem_erase.mpr ⟨hxu, hxV⟩)
      exact Or.inr (by rw [hEq, hC₁eq, Finset.inter_eq_right.mpr h₂V])
    · exact Or.inl (Finset.Subset.antisymm (hEq ▸ Finset.inter_subset_left) fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxu ↦ hu₁ (hxu ▸ hx), h₁V hx⟩)
theorem IsBoolean.eq_powerset {C : ClosureSystem V} (hC : C.IsBoolean) :
    C = ClosureSystem.powerset V := ext_mem fun X ↦ by rw [hC.mem_iff, mem_powerset_iff]
theorem IsBoolean.meetIrreds_eq {C : ClosureSystem V} (hC : C.IsBoolean) :
    C.meetIrreds = V.image fun u ↦ V.erase u := by rw [hC.eq_powerset, meetIrreds_powerset]
end BooleanMeetIrreds
end ClosureSystem

namespace ImplicationalBase
section BooleanMaxExtReduction
variable {α : Type*} [DecidableEq α] {V : Finset α}
theorem closureSystem_eq_powerset_of_rules_eq_empty {B : ImplicationalBase V} (h : B.rules = ∅) :
    B.closureSystem = ClosureSystem.powerset V := ClosureSystem.ext_mem fun X ↦ by
  rw [B.mem_closureSystem_iff, ClosureSystem.mem_powerset_iff, satisfies_iff, h]; simp
theorem meetIrreds_eq_of_rules_eq_empty {B : ImplicationalBase V} (h : B.rules = ∅) :
    B.closureSystem.meetIrreds = V.image fun u ↦ V.erase u := by
  rw [closureSystem_eq_powerset_of_rules_eq_empty h, ClosureSystem.meetIrreds_powerset]
theorem meetIrreds_eq_singleton_empty_of_ground_singleton {v : α} {B : ImplicationalBase ({v} :
    Finset α)} (hstd : B.IsStandardBase) (hlf : B.IsLoopFree) : B.closureSystem.meetIrreds = {∅}
    := by
  rw [meetIrreds_eq_of_rules_eq_empty (B.empty_rules_of_card_le_one hstd hlf (by simp))]; simp
theorem restrict_closureSystem_eq_powerset {B : ImplicationalBase V} {V₁ : Finset α}
    (hemp : (B.restrict V₁).rules = ∅) :
    (B.restrict V₁).closureSystem = ClosureSystem.powerset V₁ :=
  closureSystem_eq_powerset_of_rules_eq_empty hemp
theorem restrict_meetIrreds_eq_image_erase {B : ImplicationalBase V} {V₁ : Finset α}
    (hemp : (B.restrict V₁).rules = ∅) :
    (B.restrict V₁).closureSystem.meetIrreds = V₁.image fun u ↦ V₁.erase u :=
  meetIrreds_eq_of_rules_eq_empty hemp
omit [DecidableEq α] in
private def liftPremiseToSubtype {V₁ : Finset α} (P : Finset α) (hP : P ⊆ V₁) : Finset ↥V₁ :=
  P.attach.map ⟨fun x ↦ ⟨x.1, hP x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
omit [DecidableEq α] in
private lemma map_val_liftPremiseToSubtype {V₁ : Finset α} (P : Finset α) (hP : P ⊆ V₁) :
    (liftPremiseToSubtype P hP).map ⟨Subtype.val, Subtype.val_injective⟩ = P := by
  rw [liftPremiseToSubtype, Finset.map_map]; exact Finset.attach_map_val
/-- Forbidden-premise hypergraph on `↥V₁` for an acyclic split `(V₁, V₂)` of `B` and `C₂`. -/
def booleanForbiddenHypergraph (B : ImplicationalBase V) (V₁ V₂ : Finset α)
    (hsplit : B.IsAcyclicSplit V₁ V₂) (C₂ : Finset α) : Finset (Finset ↥V₁) :=
  ((B.bipartite V₁ V₂).filter fun r ↦ r.conclusion ∉ C₂).attach.image fun r ↦
    liftPremiseToSubtype r.1.premise (hsplit.premise_subset_left (Finset.mem_filter.mp r.2).1)
theorem booleanForbiddenHypergraph_def (B : ImplicationalBase V) (V₁ V₂ : Finset α)
    (hsplit : B.IsAcyclicSplit V₁ V₂) (C₂ : Finset α) :
    B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂ =
      ((B.bipartite V₁ V₂).filter fun r ↦ r.conclusion ∉ C₂).attach.image fun r ↦
        r.1.premise.attach.map ⟨fun x ↦ ⟨x.1, hsplit.premise_subset_left
          (Finset.mem_filter.mp r.2).1 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ := by rfl
@[simp, grind =] theorem mem_booleanForbiddenHypergraph_iff {B : ImplicationalBase V} {V₁ V₂ :
    Finset α} {hsplit : B.IsAcyclicSplit V₁ V₂} {C₂ : Finset α} {E : Finset ↥V₁} : E ∈
    B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂ ↔ ∃ r ∈ B.bipartite V₁ V₂, r.conclusion ∉ C₂ ∧
    E.map ⟨Subtype.val, Subtype.val_injective⟩ = r.premise := by
  rw [booleanForbiddenHypergraph, Finset.mem_image]; constructor
  · rintro ⟨⟨r, hr⟩, -, rfl⟩; rcases Finset.mem_filter.mp hr with ⟨hrb, hnot⟩
    exact ⟨r, hrb, hnot, map_val_liftPremiseToSubtype r.premise (hsplit.premise_subset_left hrb)⟩
  · rintro ⟨r, hrb, hnot, hmap⟩; refine ⟨⟨r, Finset.mem_filter.mpr ⟨hrb, hnot⟩⟩,
      Finset.mem_attach _ _, Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ ?_⟩
    rw [map_val_liftPremiseToSubtype, hmap]
theorem card_booleanForbiddenHypergraph_le (B : ImplicationalBase V) (V₁ V₂ : Finset α)
    (hsplit : B.IsAcyclicSplit V₁ V₂) (C₂ : Finset α) :
    (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂).card ≤ B.rules.card :=
  Finset.card_image_le.trans <| Finset.card_attach.le.trans <|
    (Finset.card_filter_le _ _).trans (Finset.card_le_card (B.bipartite_subset_rules V₁ V₂))
/-- Quasi-polynomial `MaxExt` computation under `(B.restrict V₁).rules = ∅` via `fkMaxIndep`. -/
noncomputable def booleanMaxExt (B : ImplicationalBase V) (V₁ V₂ : Finset α)
    (hsplit : B.IsAcyclicSplit V₁ V₂) (C₂ : Finset α) : Finset (Finset α) × ℕ :=
  let res := Finset.fkMaxIndep (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂)
  (res.1.image fun I ↦ I.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ C₂, res.2)
theorem booleanMaxExt_def (B : ImplicationalBase V) (V₁ V₂ : Finset α) (hsplit : B.IsAcyclicSplit
    V₁ V₂) (C₂ : Finset α) : B.booleanMaxExt V₁ V₂ hsplit C₂ = ((Finset.fkMaxIndep
    (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂)).1.image (fun I ↦ I.map ⟨Subtype.val,
    Subtype.val_injective⟩ ∪ C₂), (Finset.fkMaxIndep (B.booleanForbiddenHypergraph V₁ V₂ hsplit
    C₂)).2) := by rfl
@[simp] theorem booleanMaxExt_snd (B : ImplicationalBase V) (V₁ V₂ : Finset α) (hsplit :
    B.IsAcyclicSplit V₁ V₂) (C₂ : Finset α) : (B.booleanMaxExt V₁ V₂ hsplit C₂).2 =
    (Finset.fkMaxIndep (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂)).2 := by rfl
omit [DecidableEq α] in
private lemma map_val_subset_left {V₁ : Finset α} (I : Finset ↥V₁) :
    I.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ V₁ := fun _ hx ↦ by
  rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩; exact y.2
private lemma map_val_union_inter_left {V₁ V₂ C₂ : Finset α} (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ⊆
    V₂) (I : Finset ↥V₁) : (I.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ C₂) ∩ V₁ = I.map
    ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_right fun hx₂ ↦ Finset.disjoint_left.mp hdisj hx₁ (hC₂ hx₂),
    fun hx ↦ ⟨Or.inl hx, map_val_subset_left I hx⟩⟩
private lemma map_val_union_injective {V₁ V₂ C₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (hC₂ : C₂ ⊆ V₂) : Function.Injective (fun I : Finset ↥V₁ ↦
      I.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ C₂) := fun _ _ hEq ↦ by
  have hcap := congrArg (· ∩ V₁) hEq
  rw [map_val_union_inter_left hdisj hC₂, map_val_union_inter_left hdisj hC₂] at hcap
  exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hcap
private lemma map_val_union_subset_iff {V₁ V₂ C₂ : Finset α} (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ⊆
    V₂) {I₁ I₂ : Finset ↥V₁} : I₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ C₂ ⊆ I₂.map
    ⟨Subtype.val, Subtype.val_injective⟩ ∪ C₂ ↔ I₁ ⊆ I₂ := by
  let emb : ↥V₁ ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨fun hsub ↦ (Finset.map_subset_map (f := emb)).mp ?_,
    fun hsub ↦ Finset.union_subset_union (Finset.map_subset_map.mpr hsub) Finset.Subset.rfl⟩
  rw [← map_val_union_inter_left hdisj hC₂ I₁, ← map_val_union_inter_left hdisj hC₂ I₂]
  exact Finset.inter_subset_inter_right hsub
private lemma isIndepFamily_booleanForbiddenHypergraph_iff {B : ImplicationalBase V} {V₁ V₂ C₂ :
    Finset α} (hstd : B.IsStandardBase) (hsplit : B.IsAcyclicSplit V₁ V₂) (hemp : (B.restrict
    V₁).rules = ∅) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) (I : Finset ↥V₁) :
    (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂).IsIndepFamily I ↔ I.map ⟨Subtype.val,
    Subtype.val_injective⟩ ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂ := by
  let emb : ↥V₁ ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hX₁V₁ : I.map emb ⊆ V₁ := map_val_subset_left I
  have hX₁C₁ : I.map emb ∈ (B.restrict V₁).closureSystem := by
    rwa [restrict_closureSystem_eq_powerset hemp, ClosureSystem.mem_powerset_iff]
  rw [Finset.isIndepFamily_iff, hsplit.union_mem_extensions_iff hstd hC₂ hX₁V₁,
    and_iff_right hX₁C₁]
  refine ⟨fun hind r hrb hp ↦ ?_, fun hsat E hE hEI ↦ ?_⟩
  · by_contra hnotC₂; apply hind _ ((mem_booleanForbiddenHypergraph_iff (hsplit := hsplit)).mpr
      ⟨r, hrb, hnotC₂, map_val_liftPremiseToSubtype r.premise (hsplit.premise_subset_left hrb)⟩)
    rwa [← Finset.map_subset_map (f := emb),
      map_val_liftPremiseToSubtype r.premise (hsplit.premise_subset_left hrb)]
  · rcases mem_booleanForbiddenHypergraph_iff.mp hE with ⟨r, hrb, hnotC₂, hmap⟩
    exact hnotC₂ (hsat r hrb (hmap ▸ Finset.map_subset_map.mpr hEI))
private lemma isMaxIndepFamily_booleanForbiddenHypergraph_iff {B : ImplicationalBase V} {V₁ V₂ C₂
    : Finset α} (hstd : B.IsStandardBase) (hsplit : B.IsAcyclicSplit V₁ V₂) (hemp : (B.restrict
    V₁).rules = ∅) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) (I : Finset ↥V₁) :
    (B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂).IsMaxIndepFamily I ↔ I.map ⟨Subtype.val,
    Subtype.val_injective⟩ ∪ C₂ ∈ B.closureSystem.maxExt V₂ C₂ := by
  let emb : ↥V₁ ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj := hsplit.isBipartition.disjoint; have hC₂V₂ := (mem_closureSystem_iff.mp hC₂).1
  rw [Finset.isMaxIndepFamily_iff, ClosureSystem.mem_maxExt_iff,
    isIndepFamily_booleanForbiddenHypergraph_iff hstd hsplit hemp hC₂]
  refine and_congr_right fun _ ↦ ⟨fun hmax Y hY hsub ↦ ?_, fun hmax I' hssub hind' ↦ ?_⟩
  · have hYeq := B.closureSystem.eq_inter_union_of_mem_extensions hsplit.isBipartition.union_eq hY
    let J : Finset ↥V₁ := liftPremiseToSubtype (Y ∩ V₁) Finset.inter_subset_right
    have hJY : J.map emb ∪ C₂ = Y := by rw [map_val_liftPremiseToSubtype, ← hYeq]
    have hIJ : I ⊆ J := (map_val_union_subset_iff hdisj hC₂V₂).mp (hJY.symm ▸ hsub)
    have hJind :=
      (isIndepFamily_booleanForbiddenHypergraph_iff hstd hsplit hemp hC₂ J).mpr (hJY.symm ▸ hY)
    have hEqIJ : I = J := by by_contra hne; exact hmax J (ssubset_of_subset_of_ne hIJ hne) hJind
    rw [← hJY, hEqIJ]
  · have hY' := (isIndepFamily_booleanForbiddenHypergraph_iff hstd hsplit hemp hC₂ I').mp hind'
    have hsub := (map_val_union_subset_iff hdisj hC₂V₂).mpr hssub.subset
    exact hssub.ne (map_val_union_injective hdisj hC₂V₂ (hmax _ hY' hsub))
/-- Exactness of `booleanMaxExt` under a Boolean left factor. -/
theorem booleanMaxExt_fst {B : ImplicationalBase V} {V₁ V₂ C₂ : Finset α} (hstd :
    B.IsStandardBase) (hsplit : B.IsAcyclicSplit V₁ V₂) (hemp : (B.restrict V₁).rules = ∅) (hC₂ :
    C₂ ∈ (B.restrict V₂).closureSystem) : (B.booleanMaxExt V₁ V₂ hsplit C₂).1 =
    B.closureSystem.maxExt V₂ C₂ := by
  let emb : ↥V₁ ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  rw [booleanMaxExt_def, Finset.fkMaxIndep_fst]; ext X; rw [Finset.mem_image]; constructor
  · rintro ⟨I, hI, rfl⟩; rw [Finset.mem_maxIndepFamily_iff] at hI
    exact (isMaxIndepFamily_booleanForbiddenHypergraph_iff hstd hsplit hemp hC₂ I).mp hI
  · intro hX; have hXeq := B.closureSystem.eq_inter_union_of_mem_extensions
      hsplit.isBipartition.union_eq (B.closureSystem.mem_maxExt_iff.mp hX).1
    let I : Finset ↥V₁ := liftPremiseToSubtype (X ∩ V₁) Finset.inter_subset_right
    have hIX : I.map emb ∪ C₂ = X := by rw [map_val_liftPremiseToSubtype, ← hXeq]
    have hImax :=
      (isMaxIndepFamily_booleanForbiddenHypergraph_iff hstd hsplit hemp hC₂ I).mpr (hIX.symm ▸ hX)
    exact ⟨I, Finset.mem_maxIndepFamily_iff.mpr hImax, hIX⟩
/-- Quasi-polynomial call-count bound for `booleanMaxExt` under a Boolean left factor. -/
theorem booleanMaxExt_calls_le {B : ImplicationalBase V} {V₁ V₂ C₂ : Finset α} (hstd :
    B.IsStandardBase) (hsplit : B.IsAcyclicSplit V₁ V₂) (hemp : (B.restrict V₁).rules = ∅) (hC₂ :
    C₂ ∈ (B.restrict V₂).closureSystem) : (B.booleanMaxExt V₁ V₂ hsplit C₂).2 ≤
    ((B.closureSystem.maxExt V₂ C₂).card + 1) * Finset.fkBound (B.rules.card *
    (B.closureSystem.maxExt V₂ C₂).card) := by
  set H := B.booleanForbiddenHypergraph V₁ V₂ hsplit C₂
  have hinj :=
    map_val_union_injective hsplit.isBipartition.disjoint (mem_closureSystem_iff.mp hC₂).1
  have hcard_eq : H.maxIndepFamily.card = (B.closureSystem.maxExt V₂ C₂).card := by
    rw [← booleanMaxExt_fst hstd hsplit hemp hC₂, booleanMaxExt_def, Finset.fkMaxIndep_fst]
    exact (Finset.card_image_of_injective _ hinj).symm
  refine (Finset.fkMaxIndep_calls_le H).trans ?_; rw [hcard_eq]
  exact Nat.mul_le_mul_left _ (Finset.fkBound_mono
    (Nat.mul_le_mul_right _ (B.card_booleanForbiddenHypergraph_le V₁ V₂ hsplit C₂)))
end BooleanMaxExtReduction
end ImplicationalBase

namespace FullBinTree
section AcyclicSigmaTreePredicate
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- Predicate requiring every interior node `.node S l r` to induce an acyclic split. -/
@[expose] def InteriorAcyclicSplits (B : ImplicationalBase V) :
    FullBinTree α (Finset (Implication α)) → Prop
  | .leaf _ => True
  | .node _ l r => (B.restrict (l.leaves ∪ r.leaves)).IsAcyclicSplit l.leaves r.leaves ∧
      l.InteriorAcyclicSplits B ∧ r.InteriorAcyclicSplits B
@[simp] theorem interiorAcyclicSplits_leaf (B : ImplicationalBase V) (v : α) :
    (leaf v : FullBinTree α (Finset (Implication α))).InteriorAcyclicSplits B := trivial
@[simp, grind =] theorem interiorAcyclicSplits_node (B : ImplicationalBase V) (S : Finset
    (Implication α)) (l r : FullBinTree α (Finset (Implication α))) : (node S l
    r).InteriorAcyclicSplits B ↔ (B.restrict (l.leaves ∪ r.leaves)).IsAcyclicSplit l.leaves
    r.leaves ∧ l.InteriorAcyclicSplits B ∧ r.InteriorAcyclicSplits B := Iff.rfl
/-- Decidability of `FullBinTree.InteriorAcyclicSplits`. -/
instance instDecidableInteriorAcyclicSplits (B : ImplicationalBase V) :
    (t : FullBinTree α (Finset (Implication α))) → Decidable (t.InteriorAcyclicSplits B)
  | .leaf _ => isTrue trivial
  | .node _ l r =>
    let _ := instDecidableInteriorAcyclicSplits B l
    let _ := instDecidableInteriorAcyclicSplits B r
    inferInstanceAs (Decidable
      ((B.restrict (l.leaves ∪ r.leaves)).IsAcyclicSplit l.leaves r.leaves ∧
        l.InteriorAcyclicSplits B ∧ r.InteriorAcyclicSplits B))
theorem interiorAcyclicSplits_restrict_iff (B : ImplicationalBase V) {X : Finset α} :
    ∀ {t : FullBinTree α (Finset (Implication α))}, t.leaves ⊆ X →
      (t.InteriorAcyclicSplits (B.restrict X) ↔ t.InteriorAcyclicSplits B)
  | .leaf _, _ => Iff.rfl
  | .node _ l r, hsub => by
    rw [leaves_node] at hsub; rw [interiorAcyclicSplits_node, interiorAcyclicSplits_node,
      B.restrict_restrict hsub,
      interiorAcyclicSplits_restrict_iff B (Finset.subset_union_left.trans hsub),
      interiorAcyclicSplits_restrict_iff B (Finset.subset_union_right.trans hsub)]
end AcyclicSigmaTreePredicate
end FullBinTree

namespace ImplicationalBase
section AcyclicSigmaTreesAndCcm
variable {α : Type*} [DecidableEq α] {V : Finset α}
private lemma isImpStep_split_preserve {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h :
    B.IsAcyclicSplit V₁ V₂) {u v : α} (hs : B.IsImpStep u v) : (u ∈ V₂ → v ∈ V₂ ∧ (B.restrict
    V₂).IsImpStep u v) ∧ (v ∈ V₁ → u ∈ V₁ ∧ (B.restrict V₁).IsImpStep u v) := by
  rcases hs with ⟨r, hr, hu, rfl⟩; have hd := Finset.disjoint_left.mp h.isBipartition.disjoint
  rw [h.isSplit.rules_eq_union, Finset.mem_union, Finset.mem_union] at hr
  rcases hr with (hr₁ | hr₂) | hrb
  · rcases mem_restrict_rules_iff.mp hr₁ with ⟨_, hp₁, _⟩
    exact ⟨fun hu₂ ↦ False.elim (hd (hp₁ hu) hu₂), fun _ ↦ ⟨hp₁ hu, r, hr₁, hu, rfl⟩⟩
  · rcases mem_restrict_rules_iff.mp hr₂ with ⟨_, _, hc₂⟩
    exact ⟨fun _ ↦ ⟨hc₂, r, hr₂, hu, rfl⟩, fun hv₁ ↦ False.elim (hd hv₁ hc₂)⟩
  · have hu₁ : u ∈ V₁ := h.premise_subset_left hrb hu
    rcases (mem_bipartite_iff.mp hrb).2 with ⟨_, hc₂⟩ | ⟨hp₂, _⟩
    · exact ⟨fun hu₂ ↦ False.elim (hd hu₁ hu₂), fun hv₁ ↦ False.elim (hd hv₁ hc₂)⟩
    · exact False.elim (hd hu₁ (hp₂ hu))
private lemma transGen_split_preserve {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h :
    B.IsAcyclicSplit V₁ V₂) {u v : α} (ht : Relation.TransGen B.IsImpStep u v) : (u ∈ V₂ → v ∈ V₂
    ∧ Relation.TransGen (B.restrict V₂).IsImpStep u v) ∧ (v ∈ V₁ → u ∈ V₁ ∧ Relation.TransGen
    (B.restrict V₁).IsImpStep u v) := by
  induction ht with
  | single hs =>
    have h0 := isImpStep_split_preserve h hs
    exact ⟨fun hu₂ ↦ ⟨(h0.1 hu₂).1, .single (h0.1 hu₂).2⟩,
      fun hv₁ ↦ ⟨(h0.2 hv₁).1, .single (h0.2 hv₁).2⟩⟩
  | tail _ hs ih =>
    have h0 := isImpStep_split_preserve h hs
    exact ⟨fun hu₂ ↦ ⟨(h0.1 (ih.1 hu₂).1).1, (ih.1 hu₂).2.tail (h0.1 (ih.1 hu₂).1).2⟩,
      fun hv₁ ↦ ⟨(ih.2 (h0.2 hv₁).1).1, (ih.2 (h0.2 hv₁).1).2.tail (h0.2 hv₁).2⟩⟩
theorem IsAcyclicSplit.isAcyclic_iff {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h :
    B.IsAcyclicSplit V₁ V₂) : B.IsAcyclic ↔ (B.restrict V₁).IsAcyclic ∧ (B.restrict V₂).IsAcyclic
    := by
  refine ⟨fun hB ↦ ⟨hB.restrict V₁, hB.restrict V₂⟩, fun ⟨h₁, h₂⟩ u huV hcyc ↦ ?_⟩
  rcases Finset.mem_union.mp (h.isBipartition.union_eq ▸ huV) with hu₁ | hu₂
  · exact h₁ u hu₁ ((transGen_split_preserve h hcyc).2 hu₁).2
  · exact h₂ u hu₂ ((transGen_split_preserve h hcyc).1 hu₂).2
/-- `T : SigmaTree α` is an acyclic $\Sigma$-tree of `B` if `T` is a $\Sigma$-tree of `B` whose
interior nodes all induce acyclic splits. -/
@[expose] def IsAcyclicSigmaTree (B : ImplicationalBase V) : SigmaTree α → Prop
  | none => V = ∅
  | some t => B.IsSigmaTree (some t) ∧ t.InteriorAcyclicSplits B
theorem isAcyclicSigmaTree_def (B : ImplicationalBase V) (T : SigmaTree α) :
    B.IsAcyclicSigmaTree T = match T with
      | none => V = ∅
      | some t => B.IsSigmaTree (some t) ∧ t.InteriorAcyclicSplits B := by cases T <;> rfl
@[simp, grind =] theorem isAcyclicSigmaTree_none_iff (B : ImplicationalBase V) :
    B.IsAcyclicSigmaTree none ↔ V = ∅ := Iff.rfl
@[simp, grind =] theorem isAcyclicSigmaTree_some_iff (B : ImplicationalBase V) (t : FullBinTree α
    (Finset (Implication α))) : B.IsAcyclicSigmaTree (some t) ↔ B.IsSigmaTree (some t) ∧
    t.InteriorAcyclicSplits B := Iff.rfl
/-- Decidability of `B.IsAcyclicSigmaTree T`. -/
instance instDecidableIsAcyclicSigmaTree (B : ImplicationalBase V) :
    (T : SigmaTree α) → Decidable (B.IsAcyclicSigmaTree T)
  | none => inferInstanceAs (Decidable (V = ∅))
  | some t => inferInstanceAs (Decidable (B.IsSigmaTree (some t) ∧ t.InteriorAcyclicSplits B))
theorem IsAcyclicSigmaTree.isSigmaTree {B : ImplicationalBase V} {T : SigmaTree α} (h :
    B.IsAcyclicSigmaTree T) : B.IsSigmaTree T := by
  cases T with | none => exact h | some _ => exact h.1
theorem isAcyclicSigmaTree_leaf_iff (B : ImplicationalBase V) (v : α) : B.IsAcyclicSigmaTree (some
    (.leaf v)) ↔ V = {v} ∧ B.rules = ∅ := by
  simp [isAcyclicSigmaTree_some_iff, eq_comm]
theorem isAcyclicSigmaTree_node_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase) (S :
    Finset (Implication α)) (l r : FullBinTree α (Finset (Implication α))) : B.IsAcyclicSigmaTree
    (some (.node S l r)) ↔ B.IsAcyclicSplit l.leaves r.leaves ∧ S = B.rules \ ((B.restrict
    l.leaves).rules ∪ (B.restrict r.leaves).rules) ∧ (B.restrict l.leaves).IsAcyclicSigmaTree
    (some l) ∧ (B.restrict r.leaves).IsAcyclicSigmaTree (some r) := by
  rw [isAcyclicSigmaTree_some_iff, isSigmaTree_node_iff hstd,
    FullBinTree.interiorAcyclicSplits_node, isAcyclicSigmaTree_some_iff,
    isAcyclicSigmaTree_some_iff,
    FullBinTree.interiorAcyclicSplits_restrict_iff B Finset.Subset.rfl,
    FullBinTree.interiorAcyclicSplits_restrict_iff B Finset.Subset.rfl]
  refine ⟨fun ⟨⟨hsplit, hS, hTL, hTR⟩, hacyc, haL, haR⟩ ↦ ?_,
    fun ⟨hacyc, hS, ⟨hTL, haL⟩, ⟨hTR, haR⟩⟩ ↦ ?_⟩
  · rw [hsplit.isBipartition.union_eq, B.restrict_self] at hacyc
    exact ⟨hacyc, hS, ⟨hTL, haL⟩, ⟨hTR, haR⟩⟩
  · have hroot : (B.restrict (l.leaves ∪ r.leaves)).IsAcyclicSplit l.leaves r.leaves := by
      rw [hacyc.isBipartition.union_eq, B.restrict_self]; exact hacyc
    exact ⟨⟨hacyc.isSplit, hS, hTL, hTR⟩, hroot, haL, haR⟩
private lemma isAcyclic_restrict_leaves_of_interiorAcyclicSplits {B : ImplicationalBase V}
    (hlf : B.IsLoopFree) : ∀ t : FullBinTree α (Finset (Implication α)),
      t.InteriorAcyclicSplits B → (B.restrict t.leaves).IsAcyclic
  | .leaf v, _ => by
    rw [FullBinTree.leaves_leaf]; intro u _ hcyc
    have hstep : ∀ {x y : α}, ¬ (B.restrict {v}).IsImpStep x y := by
      rintro x y ⟨r, hr, hx, rfl⟩; rcases mem_restrict_rules_iff.mp hr with ⟨hrB, hp, hc⟩
      exact hlf r hrB ((Finset.mem_singleton.mp hc) ▸ (Finset.mem_singleton.mp (hp hx)) ▸ hx)
    cases hcyc with | single hs => exact hstep hs | tail _ hs => exact hstep hs
  | .node _ l r, ⟨hsplit, haL, haR⟩ => by
    rw [FullBinTree.leaves_node, hsplit.isAcyclic_iff,
      B.restrict_restrict Finset.subset_union_left, B.restrict_restrict Finset.subset_union_right]
    exact ⟨isAcyclic_restrict_leaves_of_interiorAcyclicSplits hlf l haL,
      isAcyclic_restrict_leaves_of_interiorAcyclicSplits hlf r haR⟩
/-- Every implicational base admitting an acyclic $\Sigma$-tree is acyclic. -/
theorem IsAcyclicSigmaTree.isAcyclic {B : ImplicationalBase V} {T : SigmaTree α} (h :
    B.IsAcyclicSigmaTree T) : B.IsAcyclic := by
  cases T with
  | none => exact fun _ hu ↦ False.elim (Finset.notMem_empty _ (h ▸ hu))
  | some t =>
    have hact := isAcyclic_restrict_leaves_of_interiorAcyclicSplits h.isSigmaTree.isLoopFree t h.2
    rwa [h.1.2.1, B.restrict_self] at hact
theorem isAcyclic_of_exists_isAcyclicSigmaTree {B : ImplicationalBase V}
    (h : ∃ T, B.IsAcyclicSigmaTree T) : B.IsAcyclic := let ⟨_, hT⟩ := h; hT.isAcyclic
private lemma prune_eq_none_iff_disjoint (t : FullBinTree α (Finset (Implication α))) (X : Finset
    α) (R : Finset (Implication α)) : t.prune X R = none ↔ Disjoint t.leaves X := by
  induction t with
  | leaf v =>
    rw [FullBinTree.prune_leaf, FullBinTree.leaves_leaf, Finset.disjoint_singleton_left]
    split_ifs with hv <;> simp [hv]
  | node _ l r ihl ihr =>
    rw [FullBinTree.prune_node, FullBinTree.leaves_node, Finset.disjoint_union_left, ← ihl, ← ihr]
    cases l.prune X R <;> cases r.prune X R <;> simp
private lemma prune_leaves_and_interiorAcyclicSplits {B : ImplicationalBase V} {X : Finset α}
    (R : Finset (Implication α)) : ∀ {t t' : FullBinTree α (Finset (Implication α))},
      t.InteriorAcyclicSplits B → t.prune X R = some t' →
      t'.leaves = t.leaves ∩ X ∧ t'.InteriorAcyclicSplits (B.restrict X)
  | .leaf v, t', _, hp => by
    rw [FullBinTree.prune_leaf] at hp; split_ifs at hp with hv
    rw [Option.some.injEq] at hp; subst hp
    exact ⟨by rw [FullBinTree.leaves_leaf, Finset.singleton_inter_of_mem hv], trivial⟩
  | .node S l r, t', ⟨hroot, haL, haR⟩, hp => by
    rw [FullBinTree.prune_node] at hp
    cases hpl : l.prune X R with
    | none =>
      cases hpr : r.prune X R with
      | none => simp [hpl, hpr] at hp
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases prune_leaves_and_interiorAcyclicSplits R haR hpr with ⟨hrv, har'⟩
        have hdL :=
          Finset.disjoint_iff_inter_eq_empty.mp ((prune_eq_none_iff_disjoint l X R).mp hpl)
        exact ⟨by rw [FullBinTree.leaves_node, Finset.union_inter_distrib_right, hdL,
          Finset.empty_union, hrv], har'⟩
    | some l' =>
      cases hpr : r.prune X R with
      | none =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases prune_leaves_and_interiorAcyclicSplits R haL hpl with ⟨hlv, hal'⟩
        have hdR :=
          Finset.disjoint_iff_inter_eq_empty.mp ((prune_eq_none_iff_disjoint r X R).mp hpr)
        exact ⟨by rw [FullBinTree.leaves_node, Finset.union_inter_distrib_right, hdR,
          Finset.union_empty, hlv], hal'⟩
      | some r' =>
        simp only [hpl, hpr, Option.some.injEq] at hp; subst hp
        rcases prune_leaves_and_interiorAcyclicSplits R haL hpl with ⟨hlv, hal'⟩
        rcases prune_leaves_and_interiorAcyclicSplits R haR hpr with ⟨hrv, har'⟩
        have hnl : l'.leaves ∪ r'.leaves = (l.leaves ∪ r.leaves) ∩ X := by
          rw [hlv, hrv, Finset.union_inter_distrib_right]
        refine ⟨by rw [FullBinTree.leaves_node, FullBinTree.leaves_node, hnl], ?_, hal', har'⟩
        let Y := l'.leaves ∪ r'.leaves
        have hYU : Y ⊆ l.leaves ∪ r.leaves := by
          change l'.leaves ∪ r'.leaves ⊆ _; rw [hnl]; exact Finset.inter_subset_left
        have hYX : Y ⊆ X := by
          change l'.leaves ∪ r'.leaves ⊆ _; rw [hnl]; exact Finset.inter_subset_right
        have hYL : Y ∩ l.leaves = l'.leaves := by
          ext z; simp only [Y, hlv, hrv, Finset.mem_inter, Finset.mem_union]; tauto
        have hYR : Y ∩ r.leaves = r'.leaves := by
          ext z; simp only [Y, hlv, hrv, Finset.mem_inter, Finset.mem_union]; tauto
        have hres := hroot.restrict hYU (hYL ▸ l'.leaves_nonempty) (hYR ▸ r'.leaves_nonempty)
        rwa [B.restrict_restrict hYU, hYL, hYR, ← B.restrict_restrict hYX] at hres
/-- Hereditary preservation of acyclic $\Sigma$-trees under ground-set restriction. -/
theorem IsAcyclicSigmaTree.prune {B : ImplicationalBase V} (hstd : B.IsStandardBase) {T :
    SigmaTree α} (hT : B.IsAcyclicSigmaTree T) {X : Finset α} (hX : X ⊆ V) : (B.restrict
    X).IsAcyclicSigmaTree (SigmaTree.prune T X (B.restrict X).rules) := by
  have hsig := hT.isSigmaTree.prune hstd hX; cases T with
  | none => rw [isAcyclicSigmaTree_none_iff] at hT; subst hT; rw [Finset.subset_empty.mp hX]; rfl
  | some t =>
    cases hpt : t.prune X (B.restrict X).rules with
    | none => rw [SigmaTree.prune_some, hpt] at hsig ⊢; exact hsig
    | some t' =>
      rw [SigmaTree.prune_some, hpt] at hsig ⊢
      exact ⟨hsig, (prune_leaves_and_interiorAcyclicSplits _ hT.2 hpt).2⟩
private lemma card_parts_lt_of_findAcyclicSplit {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h :
    B.findAcyclicSplit = some (V₁, V₂)) : V₁.card < V.card ∧ V₂.card < V.card := by
  have hbip := (B.isAcyclicSplit_of_findAcyclicSplit_eq_some h).isBipartition
  have hsum : V₁.card + V₂.card = V.card := by
    rw [← Finset.card_union_of_disjoint hbip.disjoint, hbip.union_eq]
  have := Finset.card_pos.mpr hbip.left_nonempty; have := Finset.card_pos.mpr hbip.right_nonempty
  omega
/-- Recursive acyclic $\Sigma$-tree builder adapting `BuildTree` via `findAcyclicSplit`. -/
noncomputable def buildAcyclicTree {V : Finset α} (B : ImplicationalBase V) :
    Option (SigmaTree α) :=
  if V = ∅ then some none
  else if h1 : V.card = 1 then some (some (.leaf ((groundEquivFin V).symm ⟨0, by omega⟩).1))
  else match hsplit : B.findAcyclicSplit with
    | none => none
    | some (V₁, V₂) =>
      let S := B.rules \ ((B.restrict V₁).rules ∪ (B.restrict V₂).rules)
      match (B.restrict V₁).buildAcyclicTree, (B.restrict V₂).buildAcyclicTree with
      | some (some l), some (some r) => some (some (.node S l r))
      | _, _ => none
termination_by V.card
decreasing_by
  · exact (card_parts_lt_of_findAcyclicSplit hsplit).1
  · exact (card_parts_lt_of_findAcyclicSplit hsplit).2
private lemma buildAcyclicTree_spec {B : ImplicationalBase V} (hstd : B.IsStandardBase) (hlf :
    B.IsLoopFree) : (∀ {T : SigmaTree α}, B.buildAcyclicTree = some T → B.IsAcyclicSigmaTree T) ∧
    ((∃ T, B.IsAcyclicSigmaTree T) → B.buildAcyclicTree.isSome) := by
  suffices ∀ n (U : Finset α) (B' : ImplicationalBase U), U.card = n → B'.IsStandardBase →
      B'.IsLoopFree →
        (∀ {T' : SigmaTree α}, B'.buildAcyclicTree = some T' → B'.IsAcyclicSigmaTree T') ∧
        ((∃ T', B'.IsAcyclicSigmaTree T') → B'.buildAcyclicTree.isSome) from
    this V.card V B rfl hstd hlf
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U B' hn hstd' hlf'; rw [buildAcyclicTree]; split_ifs with h0 h1
    · exact ⟨fun hres ↦ by simp only [Option.some.injEq] at hres; subst hres; exact h0,
        fun _ ↦ by simp⟩
    · refine ⟨fun hres ↦ ?_, fun _ ↦ by simp⟩; simp only [Option.some.injEq] at hres; subst hres
      set v := (groundEquivFin U).symm ⟨0, by omega⟩
      exact (B'.isAcyclicSigmaTree_leaf_iff v.1).mpr ⟨Finset.eq_singleton_iff_unique_mem.mpr
        ⟨v.2, fun x hx ↦ Finset.card_le_one.mp (le_of_eq h1) x hx v.1 v.2⟩,
        B'.empty_rules_of_card_le_one hstd' hlf' (le_of_eq h1)⟩
    · cases hfind : B'.findAcyclicSplit with
      | none =>
        refine ⟨fun hres ↦ by simp at hres, fun ⟨T, hT⟩ ↦ ?_⟩
        have h2 : 2 ≤ U.card := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
        cases T with
        | none => exact False.elim (h0 hT)
        | some t =>
          cases t with
          | leaf v => rcases (B'.isAcyclicSigmaTree_leaf_iff v).mp hT with ⟨rfl, _⟩; simp at h2
          | node S l r =>
            have hsome := (B'.findAcyclicSplit_isSome_iff_hasAcyclicSplit hstd').mpr
              ⟨l.leaves, r.leaves, ((B'.isAcyclicSigmaTree_node_iff hstd' S l r).mp hT).1⟩
            rw [hfind] at hsome; simp at hsome
      | some p =>
        rcases p with ⟨V₁, V₂⟩; dsimp only
        have hs := B'.isAcyclicSplit_of_findAcyclicSplit_eq_some hfind
        have hlt := card_parts_lt_of_findAcyclicSplit hfind
        rcases ih V₁.card (hn ▸ hlt.1) V₁ (B'.restrict V₁) rfl (hstd'.restrict V₁)
          (hlf'.restrict V₁) with ⟨ihLs, ihLc⟩
        rcases ih V₂.card (hn ▸ hlt.2) V₂ (B'.restrict V₂) rfl (hstd'.restrict V₂)
          (hlf'.restrict V₂) with ⟨ihRs, ihRc⟩
        refine ⟨fun hres ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
        · rcases hL : (B'.restrict V₁).buildAcyclicTree with _ | _ | l <;>
            rcases hR : (B'.restrict V₂).buildAcyclicTree with _ | _ | r <;>
              simp only [hL, hR, Option.some.injEq, reduceCtorEq] at hres
          subst hres; have hTL := ihLs hL; have hTR := ihRs hR
          have hlV₁ : l.leaves = V₁ := hTL.1.2.1; have hrV₂ : r.leaves = V₂ := hTR.1.2.1
          refine (isAcyclicSigmaTree_node_iff hstd' _ l r).mpr
            ⟨hlV₁.symm ▸ hrV₂.symm ▸ hs, ?_, hlV₁.symm ▸ hTL, hrV₂.symm ▸ hTR⟩
          rw [hlV₁, hrV₂]
        · obtain ⟨_ | l, hL⟩ := Option.isSome_iff_exists.mp
            (ihLc ⟨_, hT.prune hstd' hs.isBipartition.subset_left⟩)
          · exact False.elim (hs.isBipartition.left_nonempty.ne_empty (ihLs hL))
          · obtain ⟨_ | r, hR⟩ := Option.isSome_iff_exists.mp
              (ihRc ⟨_, hT.prune hstd' hs.isBipartition.subset_right⟩)
            · exact False.elim (hs.isBipartition.right_nonempty.ne_empty (ihRs hR))
            · simp [hL, hR]
theorem buildAcyclicTree_sound {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) {T : SigmaTree α} (h : B.buildAcyclicTree = some T) :
    B.IsAcyclicSigmaTree T := (B.buildAcyclicTree_spec hstd hlf).1 h
theorem buildAcyclicTree_isSome_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    (hlf : B.IsLoopFree) : B.buildAcyclicTree.isSome ↔ ∃ T, B.IsAcyclicSigmaTree T :=
  ⟨fun h ↦ let ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
    ⟨T, B.buildAcyclicTree_sound hstd hlf hT⟩, (B.buildAcyclicTree_spec hstd hlf).2⟩
theorem buildAcyclicTree_eq_none_iff {B : ImplicationalBase V} (hstd : B.IsStandardBase) (hlf :
    B.IsLoopFree) : B.buildAcyclicTree = none ↔ ¬ ∃ T, B.IsAcyclicSigmaTree T := by
  rw [← B.buildAcyclicTree_isSome_iff hstd hlf]; cases B.buildAcyclicTree <;> simp
/-- Bottom-up evaluation of meet-irreducibles along a non-empty binary decomposition tree. -/
def treeNodeCcm (B : ImplicationalBase V) :
    FullBinTree α (Finset (Implication α)) → Finset (Finset α)
  | .leaf _ => {∅}
  | .node _ l r => (B.treeNodeCcm l).image (· ∪ r.leaves) ∪
      (B.treeNodeCcm r).biUnion ((B.restrict (l.leaves ∪ r.leaves)).closureSystem.maxExt r.leaves)
@[simp] theorem treeNodeCcm_leaf (B : ImplicationalBase V) (v : α) : B.treeNodeCcm (.leaf v) = {∅}
    := by rfl
@[simp] theorem treeNodeCcm_node (B : ImplicationalBase V) (S : Finset (Implication α)) (l r :
    FullBinTree α (Finset (Implication α))) : B.treeNodeCcm (.node S l r) = (B.treeNodeCcm
    l).image (· ∪ r.leaves) ∪ (B.treeNodeCcm r).biUnion ((B.restrict (l.leaves ∪
    r.leaves)).closureSystem.maxExt r.leaves) := by rfl
private lemma treeNodeCcm_restrict_eq (B : ImplicationalBase V) {X : Finset α} :
    ∀ {t : FullBinTree α (Finset (Implication α))}, t.leaves ⊆ X →
      (B.restrict X).treeNodeCcm t = B.treeNodeCcm t
  | .leaf _, _ => by simp
  | .node S l r, hsub => by
    rw [FullBinTree.leaves_node] at hsub; rw [treeNodeCcm_node, treeNodeCcm_node,
      B.restrict_restrict hsub, treeNodeCcm_restrict_eq B (Finset.subset_union_left.trans hsub),
      treeNodeCcm_restrict_eq B (Finset.subset_union_right.trans hsub)]
/-- Bottom-up `CCM` evaluation along a `SigmaTree α`. -/
def sigmaTreeCcm (B : ImplicationalBase V) : SigmaTree α → Finset (Finset α)
  | none => ∅
  | some t => B.treeNodeCcm t
theorem sigmaTreeCcm_def (B : ImplicationalBase V) (T : SigmaTree α) :
    B.sigmaTreeCcm T = match T with | none => ∅ | some t => B.treeNodeCcm t := by cases T <;> rfl
@[simp] theorem sigmaTreeCcm_none (B : ImplicationalBase V) : B.sigmaTreeCcm none = ∅ := by rfl
@[simp] theorem sigmaTreeCcm_some (B : ImplicationalBase V) (t : FullBinTree α (Finset
    (Implication α))) : B.sigmaTreeCcm (some t) = B.treeNodeCcm t := by rfl
private lemma treeNodeCcm_eq_meetIrreds_aux :
    ∀ (t : FullBinTree α (Finset (Implication α))) {U : Finset α} (B' : ImplicationalBase U),
      B'.IsStandardBase → B'.IsAcyclicSigmaTree (some t) →
      B'.treeNodeCcm t = B'.closureSystem.meetIrreds
  | .leaf v, _, B', _, hT => by
    rcases (B'.isAcyclicSigmaTree_leaf_iff v).mp hT with ⟨rfl, hemp⟩
    rw [treeNodeCcm_leaf, meetIrreds_eq_of_rules_eq_empty hemp]; simp
  | .node S l r, _, B', hstd', hT => by
    rcases (B'.isAcyclicSigmaTree_node_iff hstd' S l r).mp hT with ⟨hsplit, -, hTL, hTR⟩
    have ihL := treeNodeCcm_eq_meetIrreds_aux l (B'.restrict l.leaves) (hstd'.restrict _) hTL
    have ihR := treeNodeCcm_eq_meetIrreds_aux r (B'.restrict r.leaves) (hstd'.restrict _) hTR
    rw [treeNodeCcm_restrict_eq B' Finset.Subset.rfl] at ihL ihR
    have hcs := hsplit.closureSystem_isAcyclicSplit hstd'
    rw [treeNodeCcm_node, ihL, ihR, hsplit.isBipartition.union_eq, B'.restrict_self,
      hcs.meetIrreds_eq, ← hsplit.restrict_left_closureSystem_eq,
      ← hsplit.restrict_right_closureSystem_eq hstd']
theorem IsAcyclicSigmaTree.sigmaTreeCcm_eq_meetIrreds {B : ImplicationalBase V} (hstd :
    B.IsStandardBase) {T : SigmaTree α} (hT : B.IsAcyclicSigmaTree T) : B.sigmaTreeCcm T =
    B.closureSystem.meetIrreds := by
  cases T with
  | none =>
    rw [isAcyclicSigmaTree_none_iff] at hT; subst hT
    rw [sigmaTreeCcm_none, ClosureSystem.meetIrreds_of_ground_empty]
  | some t => rw [sigmaTreeCcm_some]; exact treeNodeCcm_eq_meetIrreds_aux t B hstd hT
end AcyclicSigmaTreesAndCcm
end ImplicationalBase

section RunningExampleAcyclicTree
/-- Left subtree `node {12 → 3} (node ∅ (leaf 1) (leaf 2)) (leaf 3)` on `{1, 2, 3}`. -/
@[expose] def runningLeftSubtree : FullBinTree ℕ (Finset (Implication ℕ)) :=
  .node {⟨{1, 2}, 3⟩} (.node ∅ (.leaf 1) (.leaf 2)) (.leaf 3)
theorem runningLeftSubtree_def : runningLeftSubtree = .node {⟨{1, 2}, 3⟩} (.node ∅ (.leaf 1)
    (.leaf 2)) (.leaf 3) := by rfl
/-- Right subtree `node {5 → 6} (leaf 5) (node {4 → 6} (leaf 4) (leaf 6))` on `{4, 5, 6}`. -/
@[expose] def runningRightSubtree : FullBinTree ℕ (Finset (Implication ℕ)) :=
  .node {⟨{5}, 6⟩} (.leaf 5) (.node {⟨{4}, 6⟩} (.leaf 4) (.leaf 6))
theorem runningRightSubtree_def : runningRightSubtree = .node {⟨{5}, 6⟩} (.leaf 5) (.node {⟨{4},
    6⟩} (.leaf 4) (.leaf 6)) := by rfl
/-- Six-leaf acyclic $\Sigma$-tree for `runningBase` over `{1, 2, 3, 4, 5, 6}`. -/
@[expose] def runningAcyclicTree : SigmaTree ℕ :=
  some (.node {⟨{1, 3}, 4⟩, ⟨{2}, 4⟩, ⟨{2, 3}, 5⟩, ⟨{1}, 5⟩}
    runningLeftSubtree runningRightSubtree)
theorem runningAcyclicTree_def : runningAcyclicTree = some (.node {⟨{1, 3}, 4⟩, ⟨{2}, 4⟩, ⟨{2, 3},
    5⟩, ⟨{1}, 5⟩} runningLeftSubtree runningRightSubtree) := by rfl
theorem runningBase_isAcyclicSigmaTree : runningBase.IsAcyclicSigmaTree runningAcyclicTree := by
  decide
theorem runningBase_buildAcyclicTree_isSome : runningBase.buildAcyclicTree.isSome :=
  (runningBase.buildAcyclicTree_isSome_iff runningBase_isStandardBase runningBase_isLoopFree).mpr
    ⟨runningAcyclicTree, runningBase_isAcyclicSigmaTree⟩
theorem runningBase_subtrees_meetIrreds :
    runningBase.treeNodeCcm (.node ∅ (.leaf 1) (.leaf 2)) = {{1}, {2}} ∧
      runningBase.treeNodeCcm runningLeftSubtree = {{1}, {2}, {1, 3}, {2, 3}} ∧
      runningBase.treeNodeCcm (.node {⟨{4}, 6⟩} (.leaf 4) (.leaf 6)) = {∅, {6}} ∧
      runningBase.treeNodeCcm runningRightSubtree = {∅, {4, 6}, {5, 6}} := by decide
theorem runningBase_sigmaTreeCcm :
    runningBase.sigmaTreeCcm runningAcyclicTree =
      {{3}, {2, 4, 6}, {3, 4, 6}, {1, 5, 6}, {3, 5, 6},
        {1, 4, 5, 6}, {1, 3, 4, 5, 6}, {2, 4, 5, 6}, {2, 3, 4, 5, 6}} ∧
      runningBase.sigmaTreeCcm runningAcyclicTree = runningBase.closureSystem.meetIrreds :=
  ⟨by decide,
   runningBase_isAcyclicSigmaTree.sigmaTreeCcm_eq_meetIrreds runningBase_isStandardBase⟩
end RunningExampleAcyclicTree

private lemma mem_foldr_union_list_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ P ∈ L, x ∈ P := by induction L <;> simp [*]
private lemma eq_fin_of_pairwise_disjoint {α : Type*} {parts : List (Finset α)} (hpw :
    parts.Pairwise Disjoint) {i j : Fin parts.length} {x : α} (hi : x ∈ parts.get i) (hj : x ∈
    parts.get j) : i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hpw i j hlt) hi hj
  · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hpw j i hgt) hj hi

namespace ImplicationalBase
section LayeredImplicationalBases
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- `parts` is a layered partition of `V` for `B` if every `r ∈ B.rules` maps `parts[i]` into
`parts[j]` for some `i < j`. -/
def IsLayeredPartition (B : ImplicationalBase V) (parts : List (Finset α)) : Prop :=
  (∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧ parts.foldr (· ∪ ·) ∅ = V ∧
    ∀ r ∈ B.rules, ∃ i j : Fin parts.length,
      i < j ∧ r.premise ⊆ parts.get i ∧ r.conclusion ∈ parts.get j
theorem isLayeredPartition_def (B : ImplicationalBase V) (parts : List (Finset α)) :
    B.IsLayeredPartition parts = ((∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧
      parts.foldr (· ∪ ·) ∅ = V ∧ ∀ r ∈ B.rules, ∃ i j : Fin parts.length,
        i < j ∧ r.premise ⊆ parts.get i ∧ r.conclusion ∈ parts.get j) := by rfl
theorem isLayeredPartition_iff (B : ImplicationalBase V) (parts : List (Finset α)) :
    B.IsLayeredPartition parts ↔ (∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧ parts.foldr
    (· ∪ ·) ∅ = V ∧ ∀ r ∈ B.rules, ∃ i j : Fin parts.length, i < j ∧ r.premise ⊆ parts.get i ∧
    r.conclusion ∈ parts.get j := by rfl
private lemma disjoint_foldr_union_list_right {A : Finset α} {L : List (Finset α)} : Disjoint A
    (L.foldr (· ∪ ·) (∅ : Finset α)) ↔ ∀ P ∈ L, Disjoint A P := by
  induction L <;> simp [*]
private lemma length_le_card_foldr_of_nonempty_pairwise_disjoint :
    ∀ {L : List (Finset α)}, (∀ P ∈ L, P.Nonempty) → L.Pairwise Disjoint →
      L.length ≤ (L.foldr (· ∪ ·) (∅ : Finset α)).card
  | [], _, _ => by simp
  | P :: rest, hne, hpw => by
    rw [List.pairwise_cons] at hpw; have hdisj := disjoint_foldr_union_list_right.mpr hpw.1
    have := Finset.card_pos.mpr (hne P List.mem_cons_self)
    have := length_le_card_foldr_of_nonempty_pairwise_disjoint
      (fun Q hQ ↦ hne Q (List.mem_cons_of_mem P hQ)) hpw.2
    rw [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj]; omega
theorem IsLayeredPartition.length_le_card {B : ImplicationalBase V} {parts : List (Finset α)} (h :
    B.IsLayeredPartition parts) : parts.length ≤ V.card := by
  rw [← h.2.2.1]; exact length_le_card_foldr_of_nonempty_pairwise_disjoint h.1 h.2.1
private lemma transGen_lt_layer_of_isLayeredPartition {B : ImplicationalBase V} {parts : List
    (Finset α)} (h : B.IsLayeredPartition parts) {u v : α} (ht : Relation.TransGen B.IsImpStep u
    v) : ∃ i j : Fin parts.length, i < j ∧ u ∈ parts.get i ∧ v ∈ parts.get j := by
  induction ht with
  | single hs =>
    rcases hs with ⟨r, hr, hu, rfl⟩; rcases h.2.2.2 r hr with ⟨i, j, hij, hp, hc⟩
    exact ⟨i, j, hij, hp hu, hc⟩
  | tail _ hs ih =>
    rcases ih with ⟨i₁, j₁, hij₁, hu₁, hw₁⟩; rcases hs with ⟨r, hr, hw₂, rfl⟩
    rcases h.2.2.2 r hr with ⟨i₂, j₂, hij₂, hp₂, hc₂⟩
    have heq := eq_fin_of_pairwise_disjoint h.2.1 hw₁ (hp₂ hw₂)
    exact ⟨i₁, j₂, hij₁.trans (heq ▸ hij₂), hu₁, hc₂⟩
theorem IsLayeredPartition.isAcyclic {B : ImplicationalBase V} {parts : List (Finset α)}
    (h : B.IsLayeredPartition parts) : B.IsAcyclic := fun u _ hcyc ↦ by
  rcases transGen_lt_layer_of_isLayeredPartition h hcyc with ⟨i, j, hij, hui, huj⟩
  exact (ne_of_lt hij) (eq_fin_of_pairwise_disjoint h.2.1 hui huj)
theorem IsLayeredPartition.isAcyclicConvexGeometry {B : ImplicationalBase V}
    {parts : List (Finset α)} (h : B.IsLayeredPartition parts) :
    B.closureSystem.IsAcyclicConvexGeometry := ⟨B, rfl, h.isAcyclic⟩
theorem IsLayeredPartition.cons_decomp {B : ImplicationalBase V} (hstd : B.IsStandardBase)
    {U₁ : Finset α} {rest : List (Finset α)} (hrest : rest ≠ [])
    (h : B.IsLayeredPartition (U₁ :: rest)) :
    let U_rest := rest.foldr (· ∪ ·) ∅
    B.IsAcyclicSplit U₁ U_rest ∧ (B.restrict U₁).rules = ∅ ∧
      (B.restrict U_rest).IsLayeredPartition rest := by
  intro U_rest; rcases h with ⟨hne, hpw, hfold, hrules⟩
  rw [List.pairwise_cons] at hpw; rcases hpw with ⟨hdisj_cons, hpw_rest⟩
  have hdisj : Disjoint U₁ U_rest := disjoint_foldr_union_list_right.mpr hdisj_cons
  have hUrest_ne : U_rest.Nonempty := by
    cases rest with
    | nil => exact False.elim (hrest rfl)
    | cons U₂ _ =>
      exact Finset.Nonempty.mono Finset.subset_union_left
        (hne U₂ (List.mem_cons_of_mem U₁ List.mem_cons_self))
  have hbip : ClosureSystem.IsBipartition V U₁ U_rest :=
    ⟨by simpa [U_rest] using hfold, hdisj, hne U₁ List.mem_cons_self, hUrest_ne⟩
  have hnot_conc_U₁ : ∀ r ∈ B.rules, r.conclusion ∉ U₁ := fun r hr hc₁ ↦ by
    rcases hrules r hr with ⟨i, j, hij, -, hcj⟩
    cases j using Fin.cases with
    | zero => exact Nat.not_lt_zero i.val hij
    | succ j' => exact Finset.disjoint_left.mp (hdisj_cons _ (List.get_mem rest j')) hc₁ hcj
  have hsplit : B.IsSplit U₁ U_rest := ⟨hbip, fun r hr ↦ by
    rcases hrules r hr with ⟨i, -, -, hpi, -⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hpi
    | succ i' => exact Or.inr (hpi.trans fun x hx ↦
        mem_foldr_union_list_iff.mpr ⟨rest.get i', List.get_mem rest i', hx⟩)⟩
  have hacyc : B.IsAcyclicSplit U₁ U_rest := ⟨hsplit, fun r hrb ↦
    (mem_bipartite_iff.mp hrb).2.elim And.left fun h ↦
      False.elim (hnot_conc_U₁ r (mem_bipartite_iff.mp hrb).1 h.2)⟩
  have hemp₁ : (B.restrict U₁).rules = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦
    hnot_conc_U₁ r (mem_restrict_rules_iff.mp hr).1 (mem_restrict_rules_iff.mp hr).2.2
  refine ⟨hacyc, hemp₁, ⟨fun P hP ↦ hne P (List.mem_cons_of_mem U₁ hP), hpw_rest, rfl, ?_⟩⟩
  intro r hr; rcases mem_restrict_rules_iff.mp hr with ⟨hrB, hp_rest, _⟩
  obtain ⟨u, huP⟩ := hstd r hrB; rcases hrules r hrB with ⟨i, j, hij, hpi, hcj⟩
  cases i using Fin.cases with
  | zero => exact False.elim (Finset.disjoint_left.mp hdisj (hpi huP) (hp_rest huP))
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ hij)
    | succ j' => exact ⟨i', j', Fin.succ_lt_succ_iff.mp hij, hpi, hcj⟩
/-- Recursive output-quasipolynomial `CCM` algorithm for layered implicational bases. -/
noncomputable def layeredCcm {V : Finset α} (B : ImplicationalBase V) :
    List (Finset α) → Finset (Finset α) × ℕ
  | [] => (∅, 0)
  | [U₁] => (U₁.image fun u ↦ U₁.erase u, 0)
  | U₁ :: U₂ :: tail =>
      let rest := U₂ :: tail; let U_rest := rest.foldr (· ∪ ·) ∅
      if hsplit : B.IsAcyclicSplit U₁ U_rest then
        let recRes := (B.restrict U_rest).layeredCcm rest
        (U₁.image (fun u ↦ U₁.erase u ∪ U_rest) ∪
            recRes.1.biUnion (fun m₂ ↦ (B.booleanMaxExt U₁ U_rest hsplit m₂).1),
          recRes.2 + ∑ m₂ ∈ recRes.1, (B.booleanMaxExt U₁ U_rest hsplit m₂).2)
      else (∅, 0)
@[simp] theorem layeredCcm_nil (B : ImplicationalBase V) : B.layeredCcm [] = (∅, 0) := by rfl
@[simp] theorem layeredCcm_singleton (B : ImplicationalBase V) (U₁ : Finset α) : B.layeredCcm [U₁]
    = (U₁.image fun u ↦ U₁.erase u, 0) := by rfl
theorem layeredCcm_cons_cons (B : ImplicationalBase V) (U₁ U₂ : Finset α)
    (tail : List (Finset α)) : B.layeredCcm (U₁ :: U₂ :: tail) =
      let rest := U₂ :: tail; let U_rest := rest.foldr (· ∪ ·) ∅
      if hsplit : B.IsAcyclicSplit U₁ U_rest then
        let recRes := (B.restrict U_rest).layeredCcm rest
        (U₁.image (fun u ↦ U₁.erase u ∪ U_rest) ∪
            recRes.1.biUnion (fun m₂ ↦ (B.booleanMaxExt U₁ U_rest hsplit m₂).1),
          recRes.2 + ∑ m₂ ∈ recRes.1, (B.booleanMaxExt U₁ U_rest hsplit m₂).2)
      else (∅, 0) := by rfl
/-- Exact enumeration of meet-irreducible elements by `layeredCcm`. -/
theorem layeredCcm_fst {B : ImplicationalBase V} (hstd : B.IsStandardBase) {parts : List (Finset
    α)} (hlay : B.IsLayeredPartition parts) : (B.layeredCcm parts).1 = B.closureSystem.meetIrreds
    := by
  induction parts generalizing V with
  | nil =>
    have hV : V = ∅ := hlay.2.2.1.symm; subst hV
    rw [layeredCcm_nil, ClosureSystem.meetIrreds_of_ground_empty]
  | cons U₁ rest ih =>
    cases rest with
    | nil =>
      have hU₁ : U₁ = V := by simpa using hlay.2.2.1
      subst hU₁; have hemp : B.rules = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
        rcases hlay.2.2.2 r hr with ⟨i, j, hij, -, -⟩
        have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt
        change i.val < j.val at hij; omega
      rw [layeredCcm_singleton, meetIrreds_eq_of_rules_eq_empty hemp]
    | cons U₂ tail =>
      rcases hlay.cons_decomp hstd (List.cons_ne_nil U₂ tail) with ⟨hsplit, hemp₁, hlay₂⟩
      rw [layeredCcm_cons_cons]; dsimp only; split_ifs; dsimp only
      rw [ih (hstd.restrict _) hlay₂]
      set U_rest := (U₂ :: tail).foldr (· ∪ ·) (∅ : Finset α)
      have hcs := hsplit.closureSystem_isAcyclicSplit hstd
      have hleft_img : U₁.image (fun u ↦ U₁.erase u ∪ U_rest) =
          (B.closureSystem.traceFilterClosureSystem
            hcs.isBipartition.union_eq.subset).meetIrreds.image (· ∪ U_rest) := by
        rw [← hsplit.restrict_left_closureSystem_eq, restrict_meetIrreds_eq_image_erase hemp₁,
          Finset.image_image]; rfl
      have hright_bi :
          ((B.restrict U_rest).closureSystem.meetIrreds.biUnion fun m₂ ↦
              (B.booleanMaxExt U₁ U_rest hsplit m₂).1) =
            (B.closureSystem.idealClosureSystem hcs.right_mem).meetIrreds.biUnion
              (B.closureSystem.maxExt U_rest) := by
        rw [← hsplit.restrict_right_closureSystem_eq hstd]
        exact Finset.biUnion_congr rfl fun m₂ hm₂ ↦ B.booleanMaxExt_fst hstd hsplit hemp₁
          ((B.restrict U_rest).closureSystem.meetIrreds_subset_closed hm₂)
      rw [hleft_img, hright_bi, ← hcs.meetIrreds_eq]
private lemma layeredCcm_calls_le_aux (R₀ M₀ : ℕ) :
    ∀ (parts : List (Finset α)) {U : Finset α} (B' : ImplicationalBase U),
      B'.IsStandardBase → B'.IsLayeredPartition parts →
      B'.rules.card ≤ R₀ → B'.closureSystem.meetIrreds.card ≤ M₀ →
      (B'.layeredCcm parts).2 ≤ (parts.length - 1) * (2 * M₀ * Finset.fkBound (R₀ * M₀))
  | [], _, _, _, _, _, _ => by simp
  | [_], _, _, _, _, _, _ => by simp
  | U₁ :: U₂ :: tail, _, B', hstd', hlay', hR, hM => by
    rcases hlay'.cons_decomp hstd' (List.cons_ne_nil U₂ tail) with ⟨hsplit, hemp₁, hlay₂⟩
    rw [layeredCcm_cons_cons]; dsimp only; split_ifs; dsimp only
    set rest := U₂ :: tail; set U_rest := rest.foldr (· ∪ ·) (∅ : Finset α)
    set K := Finset.fkBound (R₀ * M₀); have hcs := hsplit.closureSystem_isAcyclicSplit hstd'
    have hM₂_eq := layeredCcm_fst (hstd'.restrict U_rest) hlay₂
    let M₂ := (B'.restrict U_rest).closureSystem.meetIrreds
    have hM₂_ideal : M₂ = (B'.closureSystem.idealClosureSystem hcs.right_mem).meetIrreds := by
      dsimp only [M₂]; rw [hsplit.restrict_right_closureSystem_eq hstd']
    have hM₂_le : M₂.card ≤ B'.closureSystem.meetIrreds.card := by
      have hadd := hcs.add_card_meetIrreds_le; rw [← hM₂_ideal] at hadd; omega
    have hsum_maxExt_le : (∑ m₂ ∈ M₂, (B'.closureSystem.maxExt U_rest m₂).card) ≤
        B'.closureSystem.meetIrreds.card := by
      have hcard := hcs.card_meetIrreds; rw [← hM₂_ideal] at hcard; omega
    have ih₂ := layeredCcm_calls_le_aux R₀ M₀ rest (B'.restrict U_rest) (hstd'.restrict U_rest)
      hlay₂ ((Finset.card_le_card (B'.restrict_rules_subset U_rest)).trans hR) (hM₂_le.trans hM)
    have hstep_sum : (∑ m₂ ∈ M₂, (B'.booleanMaxExt U₁ U_rest hsplit m₂).2) ≤ 2 * M₀ * K := by
      have hterm : ∀ m₂ ∈ M₂, (B'.booleanMaxExt U₁ U_rest hsplit m₂).2 ≤
          ((B'.closureSystem.maxExt U_rest m₂).card + 1) * K := fun m₂ hm₂ ↦ by
        have hm₂_closed := (B'.restrict U_rest).closureSystem.meetIrreds_subset_closed hm₂
        have hmax_le : (B'.closureSystem.maxExt U_rest m₂).card ≤ M₀ :=
          (Finset.card_le_card (hcs.maxExt_subset_meetIrreds (hM₂_ideal ▸ hm₂))).trans hM
        exact (B'.booleanMaxExt_calls_le hstd' hsplit hemp₁ hm₂_closed).trans
          (Nat.mul_le_mul_left _ (Finset.fkBound_mono (Nat.mul_le_mul hR hmax_le)))
      calc
        ∑ m₂ ∈ M₂, (B'.booleanMaxExt U₁ U_rest hsplit m₂).2
            ≤ ∑ m₂ ∈ M₂, ((B'.closureSystem.maxExt U_rest m₂).card + 1) * K :=
          Finset.sum_le_sum hterm
        _ = ((∑ m₂ ∈ M₂, (B'.closureSystem.maxExt U_rest m₂).card) + M₂.card) * K := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ (M₀ + M₀) * K :=
          Nat.mul_le_mul_right K (Nat.add_le_add (hsum_maxExt_le.trans hM) (hM₂_le.trans hM))
        _ = 2 * M₀ * K := by ring
    rw [hM₂_eq, show (U₁ :: rest).length - 1 = (rest.length - 1) + 1 by simp [rest],
      Nat.add_mul, one_mul]
    exact Nat.add_le_add ih₂ hstep_sum
theorem layeredCcm_calls_le_sharp {B : ImplicationalBase V} (hstd : B.IsStandardBase) {parts :
    List (Finset α)} (hlay : B.IsLayeredPartition parts) : (B.layeredCcm parts).2 ≤ 2 *
    (parts.length - 1) * B.closureSystem.meetIrreds.card * Finset.fkBound (B.rules.card *
    B.closureSystem.meetIrreds.card) := by
  refine (layeredCcm_calls_le_aux _ _ parts B hstd hlay le_rfl le_rfl).trans (le_of_eq ?_); ring
/-- Output-quasipolynomial complexity bound for `layeredCcm` on a layered standard base `B`. -/
theorem layeredCcm_calls_le {B : ImplicationalBase V} (hstd : B.IsStandardBase) {parts : List
    (Finset α)} (hlay : B.IsLayeredPartition parts) : (B.layeredCcm parts).2 ≤ V.card *
    (B.closureSystem.meetIrreds.card + 1) ^ 2 * Finset.fkBound (B.rules.card *
    B.closureSystem.meetIrreds.card) := by
  set M := B.closureSystem.meetIrreds.card
  have hlen : parts.length - 1 ≤ V.card := (Nat.sub_le _ 1).trans hlay.length_le_card
  have hcoef : 2 * (parts.length - 1) * M ≤ V.card * (M + 1) ^ 2 := by
    calc
      2 * (parts.length - 1) * M = (parts.length - 1) * (2 * M) := by ring
      _ ≤ V.card * (M + 1) ^ 2 := Nat.mul_le_mul hlen (by nlinarith)
  exact (B.layeredCcm_calls_le_sharp hstd hlay).trans (Nat.mul_le_mul_right _ hcoef)
end LayeredImplicationalBases

section RankedSpecialization
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- `parts` is a ranked partition of `V` for `B` if every `r ∈ B.rules` maps `parts[i]` into
`parts[i + 1]`. -/
def IsRankedPartition (B : ImplicationalBase V) (parts : List (Finset α)) : Prop :=
  (∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧ parts.foldr (· ∪ ·) ∅ = V ∧
    ∀ r ∈ B.rules, ∃ (i : Fin parts.length) (hi : i.val + 1 < parts.length),
      r.premise ⊆ parts.get i ∧ r.conclusion ∈ parts.get ⟨i.val + 1, hi⟩
theorem isRankedPartition_def (B : ImplicationalBase V) (parts : List (Finset α)) :
    B.IsRankedPartition parts = ((∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧
      parts.foldr (· ∪ ·) ∅ = V ∧ ∀ r ∈ B.rules, ∃ (i : Fin parts.length)
        (hi : i.val + 1 < parts.length),
        r.premise ⊆ parts.get i ∧ r.conclusion ∈ parts.get ⟨i.val + 1, hi⟩) := by rfl
theorem isRankedPartition_iff (B : ImplicationalBase V) (parts : List (Finset α)) :
    B.IsRankedPartition parts ↔ (∀ P ∈ parts, P.Nonempty) ∧ parts.Pairwise Disjoint ∧ parts.foldr
    (· ∪ ·) ∅ = V ∧ ∀ r ∈ B.rules, ∃ (i : Fin parts.length) (hi : i.val + 1 < parts.length),
    r.premise ⊆ parts.get i ∧ r.conclusion ∈ parts.get ⟨i.val + 1, hi⟩ := by rfl
theorem IsRankedPartition.isLayeredPartition {B : ImplicationalBase V} {parts : List (Finset α)}
    (h : B.IsRankedPartition parts) : B.IsLayeredPartition parts := by
  rcases h with ⟨hne, hpw, hfold, hrules⟩; refine ⟨hne, hpw, hfold, fun r hr ↦ ?_⟩
  rcases hrules r hr with ⟨i, hi, hp, hc⟩
  exact ⟨i, ⟨i.val + 1, hi⟩, Nat.lt_succ_self i.val, hp, hc⟩
theorem IsRankedPartition.isAcyclicConvexGeometry {B : ImplicationalBase V}
    {parts : List (Finset α)} (h : B.IsRankedPartition parts) :
    B.IsAcyclic ∧ B.closureSystem.IsAcyclicConvexGeometry :=
  ⟨h.isLayeredPartition.isAcyclic, h.isLayeredPartition.isAcyclicConvexGeometry⟩
end RankedSpecialization
end ImplicationalBase

namespace ClosureSystem
section DistributiveSpecialization
variable {α : Type*} [DecidableEq α] {V : Finset α}
/-- Decidability of `ClosureSystem.IsDistributive`. -/
instance instDecidableIsDistributive (C : ClosureSystem V) : Decidable C.IsDistributive :=
  inferInstanceAs (Decidable (∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ∪ C₂ ∈ C))
/-- Canonical unary implicational base `{{u} → v | u ∈ V, v ∈ C.closure {u} \ {u}}` of `C`. -/
def unaryBase (C : ClosureSystem V) : ImplicationalBase V where
  rules := V.biUnion fun u ↦ (C.closure {u} \ {u}).image fun v ↦ ⟨{u}, v⟩
  subset_ground r hr := by
    rcases Finset.mem_biUnion.mp hr with ⟨u, huV, hr'⟩
    rcases Finset.mem_image.mp hr' with ⟨v, hv, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr huV,
      C.closure_subset_ground {u} (Finset.mem_sdiff.mp hv).1⟩
theorem unaryBase_def (C : ClosureSystem V) : C.unaryBase.rules = V.biUnion fun u ↦ (C.closure {u}
    \ {u}).image fun v ↦ ⟨{u}, v⟩ := by rfl
@[simp, grind =] theorem mem_unaryBase_rules_iff {C : ClosureSystem V} {r : Implication α} : r ∈
    C.unaryBase.rules ↔ ∃ u ∈ V, r.premise = {u} ∧ r.conclusion ∈ C.closure {u} \ {u} := by
  rw [unaryBase_def, Finset.mem_biUnion]; constructor
  · rintro ⟨u, huV, hr⟩; rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩; exact ⟨u, huV, rfl, hv⟩
  · rintro ⟨u, huV, hprem, hconc⟩
    exact ⟨u, huV, Finset.mem_image.mpr ⟨r.conclusion, hconc, by ext <;> simp [hprem]⟩⟩
theorem isStandardBase_unaryBase (C : ClosureSystem V) : C.unaryBase.IsStandardBase := by
  intro r hr; rcases mem_unaryBase_rules_iff.mp hr with ⟨u, -, hprem, -⟩
  exact hprem ▸ Finset.singleton_nonempty u
theorem isLoopFree_unaryBase (C : ClosureSystem V) : C.unaryBase.IsLoopFree := by
  intro r hr hmem; rcases mem_unaryBase_rules_iff.mp hr with ⟨_, -, hprem, hconc⟩
  exact (Finset.mem_sdiff.mp hconc).2 (hprem ▸ hmem)
private lemma biUnion_mem_of_isDistributive {C : ClosureSystem V} (hemp : ∅ ∈ C) (hdist :
    C.IsDistributive) {S : Finset α} {f : α → Finset α} (hf : ∀ u ∈ S, f u ∈ C) : S.biUnion f ∈ C
    := by
  induction S using Finset.induction_on with
  | empty => simpa using hemp
  | insert a S _ ih =>
    rw [Finset.biUnion_insert]
    exact hdist (f a) (hf a (Finset.mem_insert_self a S)) (S.biUnion f)
      (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))
theorem closureSystem_unaryBase_of_empty_mem_isDistributive {C : ClosureSystem V} (hemp : ∅ ∈ C)
    (hdist : C.IsDistributive) : C.unaryBase.closureSystem = C := by
  apply ext_mem; intro X; rw [ImplicationalBase.mem_closureSystem_iff]
  refine ⟨fun ⟨hXV, hsat⟩ ↦ ?_, fun hXC ↦ ⟨C.subset_ground_of_mem hXC, fun r hr hp ↦ ?_⟩⟩
  · have hcl_sub : ∀ u ∈ X, C.closure {u} ⊆ X := fun u huX v hv ↦ by
      by_cases hvu : v = u
      · exact hvu ▸ huX
      · exact hsat ⟨{u}, v⟩ (mem_unaryBase_rules_iff.mpr
          ⟨u, hXV huX, rfl, Finset.mem_sdiff.mpr ⟨hv, Finset.notMem_singleton.mpr hvu⟩⟩)
          (Finset.singleton_subset_iff.mpr huX)
    have hXeq : X = X.biUnion fun u ↦ C.closure {u} := Finset.Subset.antisymm
      (fun u huX ↦ Finset.mem_biUnion.mpr ⟨u, huX, C.subset_closure
        (Finset.singleton_subset_iff.mpr (hXV huX)) (Finset.mem_singleton_self u)⟩)
      fun v hv ↦ let ⟨u, huX, hvcl⟩ := Finset.mem_biUnion.mp hv; hcl_sub u huX hvcl
    rw [hXeq]; exact biUnion_mem_of_isDistributive hemp hdist fun u _ ↦ C.closure_mem {u}
  · rcases mem_unaryBase_rules_iff.mp hr with ⟨_, -, hprem, hconc⟩
    exact C.closure_subset_of_mem hXC (hprem ▸ hp) (Finset.mem_sdiff.mp hconc).1
theorem IsStandard.card_closure_singleton_lt {C : ClosureSystem V} (hstd : C.IsStandard) {u v : α}
    (hu : u ∈ V) (hv : v ∈ C.closure {u} \ {u}) : (C.closure {v}).card < (C.closure {u}).card := by
  rcases Finset.mem_sdiff.mp hv with ⟨hvcl, _⟩
  have hsub : C.closure {v} ⊆ C.closure {u} :=
    C.closure_subset_of_mem (C.closure_mem {u}) (Finset.singleton_subset_iff.mpr hvcl)
  have hu_in : u ∈ C.closure {u} :=
    C.subset_closure (Finset.singleton_subset_iff.mpr hu) (Finset.mem_singleton_self u)
  have hu_out : u ∉ C.closure {v} := fun hu_clv ↦
    (Finset.mem_sdiff.mp (C.closure_subset_of_mem (hstd u hu)
      (Finset.singleton_subset_iff.mpr hv) hu_clv)).2 (Finset.mem_singleton_self u)
  exact Finset.card_lt_card (ssubset_of_subset_of_ne hsub fun hEq ↦ hu_out (hEq ▸ hu_in))
/-- Non-empty level sets `{u ∈ V | (C.closure {u}).card = m}` ordered from `n` down to `1`. -/
def closureCardLayersDownFrom (C : ClosureSystem V) : ℕ → List (Finset α)
  | 0 => []
  | k + 1 =>
      let P := V.filter fun u ↦ (C.closure {u}).card = k + 1
      if P.Nonempty then P :: C.closureCardLayersDownFrom k else C.closureCardLayersDownFrom k
@[simp] theorem closureCardLayersDownFrom_zero (C : ClosureSystem V) : C.closureCardLayersDownFrom
    0 = [] := by rfl
@[simp] theorem closureCardLayersDownFrom_succ (C : ClosureSystem V) (k : ℕ) :
    C.closureCardLayersDownFrom (k + 1) = let P := V.filter fun u ↦ (C.closure {u}).card = k + 1
      if P.Nonempty then P :: C.closureCardLayersDownFrom k
      else C.closureCardLayersDownFrom k := by rfl
private lemma closureCardLayers_props (C : ClosureSystem V) :
    ∀ n : ℕ, (∀ P ∈ C.closureCardLayersDownFrom n, P.Nonempty ∧
        ∀ x ∈ P, ∀ y ∈ P, (C.closure {x}).card = (C.closure {y}).card) ∧
      (∀ x, x ∈ (C.closureCardLayersDownFrom n).foldr (· ∪ ·) (∅ : Finset α) ↔
        x ∈ V ∧ (C.closure {x}).card ≤ n) ∧
      (C.closureCardLayersDownFrom n).Pairwise
        (fun P Q ↦ ∀ x ∈ P, ∀ y ∈ Q, (C.closure {y}).card < (C.closure {x}).card)
  | 0 => by
    rw [closureCardLayersDownFrom_zero]
    refine ⟨by simp, fun x ↦ ⟨by simp, fun ⟨hxV, hle⟩ ↦ ?_⟩, by simp⟩
    have hpos : 0 < (C.closure {x}).card := Finset.card_pos.mpr
      ⟨x, C.subset_closure (Finset.singleton_subset_iff.mpr hxV) (Finset.mem_singleton_self x)⟩
    omega
  | k + 1 => by
    rcases closureCardLayers_props C k with ⟨hmem, hfold, hpw⟩
    rw [closureCardLayersDownFrom_succ]; dsimp only; split_ifs with hk
    · refine ⟨?_, ?_, ?_⟩
      · intro P hP; rcases List.mem_cons.mp hP with rfl | htl
        · exact ⟨hk, fun x hx y hy ↦
            (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩
        · exact hmem P htl
      · intro x; rw [List.foldr_cons, Finset.mem_union, Finset.mem_filter, hfold x]
        refine ⟨fun h ↦ h.elim (fun ⟨hxV, hc⟩ ↦ ⟨hxV, by omega⟩)
          (fun ⟨hxV, hc⟩ ↦ ⟨hxV, by omega⟩), fun ⟨hxV, hc⟩ ↦ ?_⟩
        rcases Nat.of_le_succ hc with hle | heq
        · exact Or.inr ⟨hxV, hle⟩
        · exact Or.inl ⟨hxV, heq⟩
      · rw [List.pairwise_cons]; refine ⟨fun Q hQ x hx y hy ↦ ?_, hpw⟩
        have hx_eq := (Finset.mem_filter.mp hx).2
        have hy_le := ((hfold y).mp (mem_foldr_union_list_iff.mpr ⟨Q, hQ, hy⟩)).2; omega
    · refine ⟨hmem, fun x ↦ ?_, hpw⟩; rw [hfold x]
      refine ⟨fun ⟨hxV, hc⟩ ↦ ⟨hxV, Nat.le_succ_of_le hc⟩, fun ⟨hxV, hc⟩ ↦ ?_⟩
      rcases Nat.of_le_succ hc with hle | heq
      · exact ⟨hxV, hle⟩
      · exact False.elim (hk ⟨x, Finset.mem_filter.mpr ⟨hxV, heq⟩⟩)
/-- Canonical decreasing singleton-closure-size partition of `V` associated with `C`. -/
def distributiveLayeredParts (C : ClosureSystem V) : List (Finset α) :=
  C.closureCardLayersDownFrom V.card
theorem distributiveLayeredParts_def (C : ClosureSystem V) :
    C.distributiveLayeredParts = C.closureCardLayersDownFrom V.card := by rfl
theorem isLayeredPartition_unaryBase_distributiveLayeredParts {C : ClosureSystem V} (hstd :
    C.IsStandard) : C.unaryBase.IsLayeredPartition C.distributiveLayeredParts := by
  rw [ImplicationalBase.isLayeredPartition_iff, distributiveLayeredParts_def]
  rcases closureCardLayers_props C V.card with ⟨hmem, hfold, hpw⟩
  have hdisj : (C.closureCardLayersDownFrom V.card).Pairwise Disjoint :=
    hpw.imp fun h ↦ Finset.disjoint_left.mpr fun x hxP hxQ ↦ Nat.lt_irrefl _ (h x hxP x hxQ)
  have hunion : (C.closureCardLayersDownFrom V.card).foldr (· ∪ ·) ∅ = V := by
    ext u; rw [hfold u]
    exact ⟨And.left, fun huV ↦ ⟨huV, Finset.card_le_card (C.closure_subset_ground {u})⟩⟩
  refine ⟨fun P hP ↦ (hmem P hP).1, hdisj, hunion, fun r hr ↦ ?_⟩
  rcases mem_unaryBase_rules_iff.mp hr with ⟨u, huV, hprem, hconc⟩
  have hvV : r.conclusion ∈ V := C.closure_subset_ground {u} (Finset.mem_sdiff.mp hconc).1
  have hlt := hstd.card_closure_singleton_lt huV hconc
  obtain ⟨P, hP, huP⟩ := mem_foldr_union_list_iff.mp (hunion.symm ▸ huV)
  obtain ⟨Q, hQ, hvQ⟩ := mem_foldr_union_list_iff.mp (hunion.symm ▸ hvV)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hQ
  refine ⟨i, j, ?_, hprem ▸ Finset.singleton_subset_iff.mpr huP, hvQ⟩
  by_contra hnot; rcases lt_or_eq_of_le (Fin.not_lt.mp hnot) with hji | rfl
  · exact Nat.lt_asymm hlt (List.pairwise_iff_get.mp hpw j i hji _ hvQ _ huP)
  · exact (ne_of_lt hlt) ((hmem _ (List.get_mem _ j)).2 _ hvQ _ huP)
/-- Every standard distributive closure system `C` admits a standard layered implicational base
enumerating `C.meetIrreds` in output-quasipolynomial time via `layeredCcm`. -/
theorem exists_layered_standardBase_of_isStandard_isDistributive {C : ClosureSystem V} (hstd :
    C.IsStandard) (hdist : C.IsDistributive) : ∃ (B : ImplicationalBase V) (parts : List (Finset
    α)), B.closureSystem = C ∧ B.IsStandardBase ∧ B.IsLayeredPartition parts ∧ (B.layeredCcm
    parts).1 = C.meetIrreds ∧ (B.layeredCcm parts).2 ≤ V.card * (C.meetIrreds.card + 1) ^ 2 *
    Finset.fkBound (B.rules.card * C.meetIrreds.card) := by
  have hBC := closureSystem_unaryBase_of_empty_mem_isDistributive hstd.empty_mem hdist
  have hBstd := C.isStandardBase_unaryBase
  have hlay := isLayeredPartition_unaryBase_distributiveLayeredParts hstd
  refine ⟨C.unaryBase, C.distributiveLayeredParts, hBC, hBstd, hlay, ?_, ?_⟩
  · rw [C.unaryBase.layeredCcm_fst hBstd hlay, hBC]
  · have hbound := C.unaryBase.layeredCcm_calls_le hBstd hlay; rwa [hBC] at hbound
theorem IsStandard.isAcyclicConvexGeometry_of_isDistributive {C : ClosureSystem V} (hstd :
    C.IsStandard) (hdist : C.IsDistributive) : C.IsAcyclicConvexGeometry := by
  rcases exists_layered_standardBase_of_isStandard_isDistributive hstd hdist with
    ⟨B, _, hBC, -, hlay, -, -⟩
  exact ⟨B, hBC, hlay.isAcyclic⟩
end DistributiveSpecialization
end ClosureSystem

section ConcreteLayeredAndRankedWitnesses
theorem sccCounterexampleBase_isRanked_and_distributive :
    ImplicationalBase.sccCounterexampleBase.IsRankedPartition [{1}, {2}, {3}] ∧
    ImplicationalBase.sccCounterexampleBase.IsLayeredPartition [{1}, {2}, {3}] ∧
    ImplicationalBase.sccCounterexampleBase.closureSystem.IsStandard ∧
    ImplicationalBase.sccCounterexampleBase.closureSystem.IsDistributive ∧
    (ImplicationalBase.sccCounterexampleBase.layeredCcm [{1}, {2}, {3}]).1 = {∅, {3}, {2, 3}} :=
    by
  have hrank : ImplicationalBase.sccCounterexampleBase.IsRankedPartition [{1}, {2}, {3}] := by
    refine ⟨by decide, by decide, by decide, fun r hr ↦ ?_⟩
    simp only [ImplicationalBase.sccCounterexampleBase_def,
      ImplicationalBase.sccCounterexampleRules_def, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide, by decide, by decide⟩
  have hlay := hrank.isLayeredPartition; refine ⟨hrank, hlay, by decide, by decide, ?_⟩
  rw [ImplicationalBase.sccCounterexampleBase.layeredCcm_fst
    ImplicationalBase.sccCounterexampleBase_isStandardBase hlay]; decide
theorem not_exists_isLayeredPartition_runningBase : ¬ ∃ parts, runningBase.IsLayeredPartition
    parts := by
  rintro ⟨parts, -, hpw, -, hrules⟩
  rcases hrules ⟨{1, 2}, 3⟩ (by decide) with ⟨i₁, j₁, hij₁, hp₁, hc₁⟩
  rcases hrules ⟨{1, 3}, 4⟩ (by decide) with ⟨i₂, _, _, hp₂, _⟩
  exact (ne_of_lt hij₁) ((eq_fin_of_pairwise_disjoint hpw (@hp₁ 1 (by decide))
    (@hp₂ 1 (by decide))).trans (eq_fin_of_pairwise_disjoint hpw hc₁ (@hp₂ 3 (by decide))).symm)
end ConcreteLayeredAndRankedWitnesses

end Papers.arxiv_2202_05536
