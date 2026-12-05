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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2202_05536.ImplicationalBase

/-!
# Splits, Premise-Connectivity, and Closure System Decomposition

This module formalizes the split operation on implicational bases, premise-paths,
premise-connectivity, premise-connected components, the premise-connectivity characterization of
splittable bases, the concrete examples of Section 2.1, the closure-system decomposition theorem
for splits, and the parametric exponential-blowup family of Lhouari Nourine and Simon Vilmin,
*"Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged
in `arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Splits and three-way rule partitions**:
  `ImplicationalBase.IsSplit`, `ImplicationalBase.HasSplit`,
  `ImplicationalBase.IsSplit.rules_eq_union`, `ImplicationalBase.IsSplit.bipartite_eq_sdiff`,
  `ImplicationalBase.isSplit_of_card_premise_le_one`, `ImplicationalBase.isSplit_of_rules_eq_empty`,
  and `ImplicationalBase.IsSplit.restrict`.
- **Premise-connectivity and premise-connected components**:
  `ImplicationalBase.IsPremiseStep`, `ImplicationalBase.premiseSimpleGraph`,
  `ImplicationalBase.PremiseConnected`, `ImplicationalBase.premiseConnected_iff_reachable`,
  `ImplicationalBase.premiseConnected_iff_exists_isPath`, `ImplicationalBase.IsPremiseConnected`,
  `ImplicationalBase.premiseComponentOf`, `ImplicationalBase.IsPremiseComponent`,
  `ImplicationalBase.IsTrivialPremiseComponent`,
  `ImplicationalBase.isPremiseComponent_iff_exists_premiseComponentOf`,
  `ImplicationalBase.premiseComponents`, `ImplicationalBase.isSplit_of_isPremiseComponent_ne`, and
  `ImplicationalBase.hasSplit_iff_not_isPremiseConnected`.
- **Concrete examples and closure-system split decomposition**:
  `ImplicationalBase.exampleSplitBase`, `ImplicationalBase.exampleFailSplitBase`,
  `ImplicationalBase.IsSplit.closed_subset_prod`,
  `ImplicationalBase.IsSplit.closed_eq_prod_of_bipartite_eq_empty`,
  `ImplicationalBase.IsSplit.closure_inter_left_eq_of_bipartite_premise_subset_left`,
  `ImplicationalBase.IsSplit.trace_closed_eq_of_bipartite_premise_subset_left`,
  `ImplicationalBase.IsSplit.trace_closed_eq_of_bipartite_premise_subset_right`,
  `ImplicationalBase.expBlowupBase`, `ImplicationalBase.expBlowupBase_isSplit_iff`,
  `ImplicationalBase.expBlowupBase_restrict_uSet_closed_card`,
  `ImplicationalBase.expBlowupBase_closed_eq`, and `ImplicationalBase.expBlowupBase_closed_card`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- `sec:trad:split`, `def:trad:split`, `ex:trad:split`, `ex:trad:fail-split`, and
  `prop:trad:premise-connectivity` (lines 835–1024): `ImplicationalBase.IsSplit`,
  `ImplicationalBase.HasSplit`, `ImplicationalBase.IsPremiseStep`,
  `ImplicationalBase.premiseSimpleGraph`, `ImplicationalBase.PremiseConnected`,
  `ImplicationalBase.IsPremiseConnected`, `ImplicationalBase.IsPremiseComponent`,
  `ImplicationalBase.premiseComponents`, `ImplicationalBase.hasSplit_iff_not_isPremiseConnected`,
  `ImplicationalBase.exampleSplitBase`, and `ImplicationalBase.exampleFailSplitBase`.
- `thm:trad:H-decomposition-cs` and exponential-blowup example (lines 1561–1700):
  `ImplicationalBase.IsSplit.inter_mem_restrict_closureSystem`,
  `ImplicationalBase.IsSplit.closed_subset_prod`,
  `ImplicationalBase.IsSplit.closed_eq_prod_of_bipartite_eq_empty`,
  `ImplicationalBase.IsSplit.trace_closed_eq_of_bipartite_premise_subset_left`,
  `ImplicationalBase.IsSplit.trace_closed_eq_of_bipartite_premise_subset_right`,
  `ImplicationalBase.expBlowupBase`, `ImplicationalBase.expBlowupBase_restrict_uSet_closed_card`,
  and `ImplicationalBase.expBlowupBase_closed_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

namespace ImplicationalBase

section SplitOperation

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A split of an implicational base `B` over `V` is a non-trivial bipartition `(V₁, V₂)` of `V`
such that every implication in `B` has its premise entirely contained in `V₁` or in `V₂`. -/
def IsSplit (B : ImplicationalBase V) (V₁ V₂ : Finset α) : Prop :=
  ClosureSystem.IsBipartition V V₁ V₂ ∧ ∀ r ∈ B.rules, r.premise ⊆ V₁ ∨ r.premise ⊆ V₂

theorem isSplit_def (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.IsSplit V₁ V₂ =
      (ClosureSystem.IsBipartition V V₁ V₂ ∧ ∀ r ∈ B.rules, r.premise ⊆ V₁ ∨ r.premise ⊆ V₂) := rfl
theorem isSplit_iff (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.IsSplit V₁ V₂ ↔
      ClosureSystem.IsBipartition V V₁ V₂ ∧ ∀ r ∈ B.rules, r.premise ⊆ V₁ ∨ r.premise ⊆ V₂ :=
  Iff.rfl

/-- Decidability of `B.IsSplit V₁ V₂`. -/
instance instDecidableIsSplit (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    Decidable (B.IsSplit V₁ V₂) :=
  inferInstanceAs (Decidable (ClosureSystem.IsBipartition V V₁ V₂ ∧
    ∀ r ∈ B.rules, r.premise ⊆ V₁ ∨ r.premise ⊆ V₂))

lemma IsSplit.isBipartition {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) : ClosureSystem.IsBipartition V V₁ V₂ := h.1
lemma IsSplit.premise_subset_or {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) {r : Implication α} (hr : r ∈ B.rules) :
    r.premise ⊆ V₁ ∨ r.premise ⊆ V₂ := h.2 r hr
@[symm] lemma IsSplit.symm {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) : B.IsSplit V₂ V₁ :=
  ⟨h.isBipartition.symm, fun _ hr ↦ (h.premise_subset_or hr).symm⟩

lemma IsSplit.two_le_card_ground {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) : 2 ≤ V.card := by
  have hcard : V.card = V₁.card + V₂.card := by
    rw [← h.isBipartition.union_eq, Finset.card_union_of_disjoint h.isBipartition.disjoint]
  have := Finset.card_pos.mpr h.isBipartition.left_nonempty
  have := Finset.card_pos.mpr h.isBipartition.right_nonempty; omega

/-- An implicational base `B` has a split if it admits some split `(V₁, V₂)`. -/
def HasSplit (B : ImplicationalBase V) : Prop := ∃ V₁ V₂, B.IsSplit V₁ V₂

theorem hasSplit_def (B : ImplicationalBase V) : B.HasSplit = ∃ V₁ V₂, B.IsSplit V₁ V₂ := rfl
theorem hasSplit_iff (B : ImplicationalBase V) : B.HasSplit ↔ ∃ V₁ V₂, B.IsSplit V₁ V₂ := Iff.rfl

/-- Equivalent finite-powerset characterization of `B.HasSplit`. -/
theorem hasSplit_iff_exists_powerset (B : ImplicationalBase V) :
    B.HasSplit ↔ ∃ V₁ ∈ V.powerset, B.IsSplit V₁ (V \ V₁) := by
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ⟨V₁, Finset.mem_powerset.mpr h.isBipartition.subset_left, ?_⟩,
    fun ⟨V₁, _, h⟩ ↦ ⟨V₁, V \ V₁, h⟩⟩
  have hdiff : V \ V₁ = V₂ := by
    rw [← h.isBipartition.union_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_left hx₁,
      fun hx₂ ↦ ⟨Or.inr hx₂, Finset.disjoint_right.mp h.isBipartition.disjoint hx₂⟩⟩
  rwa [hdiff]

/-- Decidability of `B.HasSplit`. -/
instance instDecidableHasSplit (B : ImplicationalBase V) : Decidable B.HasSplit :=
  decidable_of_iff (∃ V₁ ∈ V.powerset, B.IsSplit V₁ (V \ V₁)) B.hasSplit_iff_exists_powerset.symm

theorem not_hasSplit_of_card_le_one {B : ImplicationalBase V} (hV : V.card ≤ 1) :
    ¬ B.HasSplit := fun ⟨_, _, h⟩ ↦ by have := h.two_le_card_ground; omega

/-- A split `(V₁, V₂)` decomposes `B.rules` into `(B.restrict V₁).rules`, `(B.restrict V₂).rules`,
and `B.bipartite V₁ V₂`. -/
theorem IsSplit.rules_eq_union {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) :
    B.rules = (B.restrict V₁).rules ∪ (B.restrict V₂).rules ∪ B.bipartite V₁ V₂ := by
  refine Finset.Subset.antisymm (fun r hr ↦ ?_)
    (Finset.union_subset (Finset.union_subset (B.restrict_rules_subset V₁)
      (B.restrict_rules_subset V₂)) (B.bipartite_subset_rules V₁ V₂))
  have hc : r.conclusion ∈ V₁ ∨ r.conclusion ∈ V₂ :=
    Finset.mem_union.mp (h.isBipartition.union_eq ▸ (B.subset_ground r hr).2)
  simp only [Finset.mem_union, mem_restrict_rules_iff, mem_bipartite_iff]
  rcases h.premise_subset_or hr with hp₁ | hp₂ <;> rcases hc with hc₁ | hc₂
  · exact Or.inl (Or.inl ⟨hr, hp₁, hc₁⟩)
  · exact Or.inr ⟨hr, Or.inl ⟨hp₁, hc₂⟩⟩
  · exact Or.inr ⟨hr, Or.inr ⟨hp₂, hc₁⟩⟩
  · exact Or.inl (Or.inr ⟨hr, hp₂, hc₂⟩)

theorem disjoint_restrict_rules (B : ImplicationalBase V) {V₁ V₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) : Disjoint (B.restrict V₁).rules (B.restrict V₂).rules :=
  Finset.disjoint_left.mpr fun _ hr₁ hr₂ ↦ Finset.disjoint_left.mp hdisj
    (mem_restrict_rules_iff.mp hr₁).2.2 (mem_restrict_rules_iff.mp hr₂).2.2

theorem IsStandardBase.disjoint_restrict_left_bipartite {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂) :
    Disjoint (B.restrict V₁).rules (B.bipartite V₁ V₂) := by
  rw [Finset.disjoint_left]; intro r hr₁ hrb
  rcases mem_restrict_rules_iff.mp hr₁ with ⟨hr, hp₁, hc₁⟩
  rcases (mem_bipartite_iff.mp hrb).2 with ⟨_, hc₂⟩ | ⟨hp₂, _⟩
  · exact Finset.disjoint_left.mp hdisj hc₁ hc₂
  · obtain ⟨x, hx⟩ := hstd r hr; exact Finset.disjoint_left.mp hdisj (hp₁ hx) (hp₂ hx)

theorem IsStandardBase.disjoint_restrict_right_bipartite {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂) :
    Disjoint (B.restrict V₂).rules (B.bipartite V₁ V₂) :=
  bipartite_comm B V₁ V₂ ▸ hstd.disjoint_restrict_left_bipartite hdisj.symm

lemma IsSplit.disjoint_restrict_rules {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) : Disjoint (B.restrict V₁).rules (B.restrict V₂).rules :=
  B.disjoint_restrict_rules h.isBipartition.disjoint
lemma IsSplit.disjoint_restrict_left_bipartite {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase) :
    Disjoint (B.restrict V₁).rules (B.bipartite V₁ V₂) :=
  hstd.disjoint_restrict_left_bipartite h.isBipartition.disjoint
lemma IsSplit.disjoint_restrict_right_bipartite {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase) :
    Disjoint (B.restrict V₂).rules (B.bipartite V₁ V₂) :=
  hstd.disjoint_restrict_right_bipartite h.isBipartition.disjoint

/-- For a split `(V₁, V₂)` of a standard base `B`, `B.bipartite V₁ V₂` equals the complement of
`(B.restrict V₁).rules ∪ (B.restrict V₂).rules` in `B.rules`. -/
theorem IsSplit.bipartite_eq_sdiff {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase) :
    B.bipartite V₁ V₂ = B.rules \ ((B.restrict V₁).rules ∪ (B.restrict V₂).rules) := by
  have hdisj : Disjoint ((B.restrict V₁).rules ∪ (B.restrict V₂).rules) (B.bipartite V₁ V₂) :=
    Finset.disjoint_union_left.mpr
      ⟨h.disjoint_restrict_left_bipartite hstd, h.disjoint_restrict_right_bipartite hstd⟩
  ext r; simp only [Finset.mem_sdiff]
  refine ⟨fun hrb ↦ ⟨B.bipartite_subset_rules V₁ V₂ hrb, Finset.disjoint_right.mp hdisj hrb⟩,
    fun ⟨hr, hnot⟩ ↦ ?_⟩
  rw [h.rules_eq_union, Finset.mem_union] at hr; exact hr.resolve_left hnot

/-- If every implication in `B` has premise of cardinality at most `1`, then every non-trivial
bipartition of `V` is a split of `B`. -/
theorem isSplit_of_card_premise_le_one {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (hbip : ClosureSystem.IsBipartition V V₁ V₂) (hcard : ∀ r ∈ B.rules, r.premise.card ≤ 1) :
    B.IsSplit V₁ V₂ := by
  refine ⟨hbip, fun r hr ↦ ?_⟩
  rcases r.premise.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · exact Or.inl (hemp ▸ Finset.empty_subset V₁)
  · have hsub : r.premise ⊆ {x} := fun y hy ↦
      Finset.mem_singleton.mpr (Finset.card_le_one.mp (hcard r hr) y hy x hx)
    exact (Finset.mem_union.mp (hbip.union_eq ▸ (B.subset_ground r hr).1 hx)).imp
      (fun hx₁ ↦ hsub.trans (Finset.singleton_subset_iff.mpr hx₁))
      (fun hx₂ ↦ hsub.trans (Finset.singleton_subset_iff.mpr hx₂))

theorem isSplit_of_rules_eq_empty {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (hbip : ClosureSystem.IsBipartition V V₁ V₂) (hemp : B.rules = ∅) : B.IsSplit V₁ V₂ :=
  isSplit_of_card_premise_le_one hbip fun _ hr ↦ False.elim (Finset.notMem_empty _ (hemp ▸ hr))

/-- Inheritance of splits under restriction: if `(V₁, V₂)` is a split of `B` and `X ⊆ V` meets
both `V₁` and `V₂`, then `(X ∩ V₁, X ∩ V₂)` is a split of `B.restrict X`. -/
theorem IsSplit.restrict {B : ImplicationalBase V} {V₁ V₂ X : Finset α}
    (h : B.IsSplit V₁ V₂) (hX : X ⊆ V)
    (h₁ : (X ∩ V₁).Nonempty) (h₂ : (X ∩ V₂).Nonempty) :
    (B.restrict X).IsSplit (X ∩ V₁) (X ∩ V₂) :=
  ⟨⟨by rw [← Finset.inter_union_distrib_left, h.isBipartition.union_eq,
      Finset.inter_eq_left.mpr hX],
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h.isBipartition.disjoint,
    h₁, h₂⟩,
    fun _ hr ↦ let ⟨hrB, hpX, _⟩ := mem_restrict_rules_iff.mp hr
      (h.premise_subset_or hrB).imp (Finset.subset_inter hpX) (Finset.subset_inter hpX)⟩

end SplitOperation

section PremiseConnectivity

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Single premise-adjacency step in `B`: distinct vertices `u, v ∈ V` co-occurring in the
premise of at least one implication in `B`. -/
def IsPremiseStep (B : ImplicationalBase V) (u v : α) : Prop :=
  u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ ∃ r ∈ B.rules, u ∈ r.premise ∧ v ∈ r.premise

theorem isPremiseStep_def (B : ImplicationalBase V) (u v : α) :
    B.IsPremiseStep u v =
      (u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ ∃ r ∈ B.rules, u ∈ r.premise ∧ v ∈ r.premise) := rfl
theorem isPremiseStep_iff (B : ImplicationalBase V) (u v : α) :
    B.IsPremiseStep u v ↔
      u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ ∃ r ∈ B.rules, u ∈ r.premise ∧ v ∈ r.premise := Iff.rfl

theorem isPremiseStep_iff_ne_and_exists (B : ImplicationalBase V) (u v : α) :
    B.IsPremiseStep u v ↔ u ≠ v ∧ ∃ r ∈ B.rules, u ∈ r.premise ∧ v ∈ r.premise :=
  ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨hne, r, hr, hu, hv⟩ ↦
    ⟨(B.subset_ground r hr).1 hu, (B.subset_ground r hr).1 hv, hne, r, hr, hu, hv⟩⟩

/-- Decidability of `B.IsPremiseStep u v`. -/
instance instDecidableIsPremiseStep (B : ImplicationalBase V) (u v : α) :
    Decidable (B.IsPremiseStep u v) :=
  inferInstanceAs (Decidable (u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ ∃ r ∈ B.rules, u ∈ r.premise ∧ v ∈ r.premise))

lemma IsPremiseStep.left_mem_ground {B : ImplicationalBase V} {u v : α}
    (h : B.IsPremiseStep u v) : u ∈ V := h.1
lemma IsPremiseStep.right_mem_ground {B : ImplicationalBase V} {u v : α}
    (h : B.IsPremiseStep u v) : v ∈ V := h.2.1
lemma IsPremiseStep.ne {B : ImplicationalBase V} {u v : α}
    (h : B.IsPremiseStep u v) : u ≠ v := h.2.2.1
@[symm] lemma IsPremiseStep.symm {B : ImplicationalBase V} {u v : α}
    (h : B.IsPremiseStep u v) : B.IsPremiseStep v u :=
  let ⟨hu, hv, hne, r, hr, hur, hvr⟩ := h; ⟨hv, hu, hne.symm, r, hr, hvr, hur⟩
@[simp] lemma not_isPremiseStep_self (B : ImplicationalBase V) (u : α) :
    ¬ B.IsPremiseStep u u := fun h ↦ h.ne rfl

/-- The premise co-occurrence `SimpleGraph` on `↥V` induced by `B`. -/
def premiseSimpleGraph (B : ImplicationalBase V) : SimpleGraph ↥V where
  Adj u v := B.IsPremiseStep u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

theorem premiseSimpleGraph_def (B : ImplicationalBase V) (u v : ↥V) :
    B.premiseSimpleGraph.Adj u v = B.IsPremiseStep u.1 v.1 := rfl
@[simp, grind =] lemma premiseSimpleGraph_adj_iff (B : ImplicationalBase V) (u v : ↥V) :
    B.premiseSimpleGraph.Adj u v ↔ B.IsPremiseStep u.1 v.1 := Iff.rfl

/-- Decidable adjacency on `B.premiseSimpleGraph`. -/
instance instDecidableRelPremiseSimpleGraphAdj (B : ImplicationalBase V) :
    DecidableRel B.premiseSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (B.IsPremiseStep u.1 v.1))

/-- Two vertices `u, v ∈ V` are premise-connected in `B` if there is a finite sequence of
premise-steps joining `u` to `v`. -/
def PremiseConnected (B : ImplicationalBase V) (u v : α) : Prop :=
  u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen B.IsPremiseStep u v

theorem premiseConnected_def (B : ImplicationalBase V) (u v : α) :
    B.PremiseConnected u v = (u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen B.IsPremiseStep u v) := rfl
theorem premiseConnected_iff (B : ImplicationalBase V) (u v : α) :
    B.PremiseConnected u v ↔ u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen B.IsPremiseStep u v := Iff.rfl

lemma PremiseConnected.left_mem_ground {B : ImplicationalBase V} {u v : α}
    (h : B.PremiseConnected u v) : u ∈ V := h.1
lemma PremiseConnected.right_mem_ground {B : ImplicationalBase V} {u v : α}
    (h : B.PremiseConnected u v) : v ∈ V := h.2.1
lemma PremiseConnected.refl {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    B.PremiseConnected u u := ⟨hu, hu, Relation.ReflTransGen.refl⟩
lemma PremiseConnected.of_step {B : ImplicationalBase V} {u v : α} (h : B.IsPremiseStep u v) :
    B.PremiseConnected u v :=
  ⟨h.left_mem_ground, h.right_mem_ground, Relation.ReflTransGen.single h⟩
private lemma reflTransGen_isPremiseStep_symm {B : ImplicationalBase V} {x : α} :
    ∀ {y : α}, Relation.ReflTransGen B.IsPremiseStep x y →
      Relation.ReflTransGen B.IsPremiseStep y x
  | _, .refl => .refl
  | _, .tail hprev hstep =>
    (Relation.ReflTransGen.single hstep.symm).trans (reflTransGen_isPremiseStep_symm hprev)

@[symm] lemma PremiseConnected.symm {B : ImplicationalBase V} {u v : α}
    (h : B.PremiseConnected u v) : B.PremiseConnected v u :=
  ⟨h.2.1, h.1, reflTransGen_isPremiseStep_symm h.2.2⟩
@[trans] lemma PremiseConnected.trans {B : ImplicationalBase V} {u v w : α}
    (huv : B.PremiseConnected u v) (hvw : B.PremiseConnected v w) : B.PremiseConnected u w :=
  ⟨huv.1, hvw.2.1, huv.2.2.trans hvw.2.2⟩

/-- One-step premise-neighborhood expansion on subsets of `V`. -/
def premiseReachStep (B : ImplicationalBase V) (S : Finset α) : Finset α :=
  S ∪ V.filter fun w ↦ ∃ z ∈ S, B.IsPremiseStep z w

theorem premiseReachStep_def (B : ImplicationalBase V) (S : Finset α) :
    B.premiseReachStep S = S ∪ V.filter fun w ↦ ∃ z ∈ S, B.IsPremiseStep z w := rfl

@[simp, grind =] lemma mem_premiseReachStep_iff {B : ImplicationalBase V} {S : Finset α} {w : α} :
    w ∈ B.premiseReachStep S ↔ w ∈ S ∨ ∃ z ∈ S, B.IsPremiseStep z w := by
  simp only [premiseReachStep_def, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.imp_right And.right,
    fun h ↦ h.imp_right fun ⟨z, hz, hzw⟩ ↦ ⟨hzw.right_mem_ground, z, hz, hzw⟩⟩

private lemma iterate_premiseReachStep_subset_ground {B : ImplicationalBase V} {S : Finset α}
    (hS : S ⊆ V) : ∀ k : ℕ, (B.premiseReachStep)^[k] S ⊆ V
  | 0 => hS
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset (iterate_premiseReachStep_subset_ground hS k)
      (Finset.filter_subset _ _)

private lemma mem_iterate_premiseReachStep_self (B : ImplicationalBase V) (u : α) :
    ∀ k : ℕ, u ∈ (B.premiseReachStep)^[k] {u}
  | 0 => Finset.mem_singleton_self u
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Finset.subset_union_left (mem_iterate_premiseReachStep_self B u k)

private lemma reflTransGen_of_mem_iterate_premiseReachStep {B : ImplicationalBase V} {u : α} :
    ∀ {v : α} (k : ℕ), v ∈ (B.premiseReachStep)^[k] {u} → Relation.ReflTransGen B.IsPremiseStep u v
  | _, 0, hv => Finset.mem_singleton.mp hv ▸ Relation.ReflTransGen.refl
  | _, k + 1, hv => by
    rw [Function.iterate_succ_apply', mem_premiseReachStep_iff] at hv
    exact hv.elim (reflTransGen_of_mem_iterate_premiseReachStep k) fun ⟨_, hz, hzv⟩ ↦
      (reflTransGen_of_mem_iterate_premiseReachStep k hz).tail hzv

private lemma premiseReachStep_iterate_card_eq (B : ImplicationalBase V) {u : α} (hu : u ∈ V) :
    B.premiseReachStep ((B.premiseReachStep)^[V.card] {u}) = (B.premiseReachStep)^[V.card] {u} := by
  have hu_sub : ({u} : Finset α) ⊆ V := Finset.singleton_subset_iff.mpr hu
  by_contra hne
  have hstep_ne : ∀ i ≤ V.card,
      B.premiseReachStep ((B.premiseReachStep)^[i] {u}) ≠ (B.premiseReachStep)^[i] {u} :=
    fun i hi hfix ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
      exact hne (by rw [hd, Nat.add_comm, Function.iterate_add_apply,
        Function.iterate_fixed hfix d, hfix])
  have hcard_lb : ∀ k ≤ V.card + 1, k ≤ ((B.premiseReachStep)^[k] {u}).card := by
    intro k hk; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hssub : (B.premiseReachStep)^[k] {u} ⊂ (B.premiseReachStep)^[k + 1] {u} := by
        rw [Function.iterate_succ_apply']
        exact ssubset_of_subset_of_ne Finset.subset_union_left
          (hstep_ne k (Nat.le_of_succ_le_succ hk)).symm
      have := Finset.card_lt_card hssub; have := ih (Nat.le_of_succ_le hk); omega
  have := hcard_lb (V.card + 1) le_rfl
  have := Finset.card_le_card (iterate_premiseReachStep_subset_ground (B := B) hu_sub (V.card + 1))
  omega

private lemma mem_iterate_of_reflTransGen {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    ∀ {w : α}, Relation.ReflTransGen B.IsPremiseStep u w → w ∈ (B.premiseReachStep)^[V.card] {u}
  | _, .refl => mem_iterate_premiseReachStep_self B u V.card
  | _, .tail hprev hstep => by
    rw [← premiseReachStep_iterate_card_eq B hu, mem_premiseReachStep_iff]
    exact Or.inr ⟨_, mem_iterate_of_reflTransGen hu hprev, hstep⟩

/-- Iterative characterization of `B.PremiseConnected u v` in at most `V.card` steps. -/
theorem premiseConnected_iff_mem_iterate {B : ImplicationalBase V} {u v : α} :
    B.PremiseConnected u v ↔ u ∈ V ∧ v ∈ (B.premiseReachStep)^[V.card] {u} :=
  ⟨fun ⟨hu, _, hrt⟩ ↦ ⟨hu, mem_iterate_of_reflTransGen hu hrt⟩, fun ⟨hu, hv⟩ ↦
    ⟨hu, iterate_premiseReachStep_subset_ground (Finset.singleton_subset_iff.mpr hu) V.card hv,
      reflTransGen_of_mem_iterate_premiseReachStep V.card hv⟩⟩

/-- Decidability of `B.PremiseConnected u v` via bounded reachability iteration on `V`. -/
instance instDecidablePremiseConnected (B : ImplicationalBase V) (u v : α) :
    Decidable (B.PremiseConnected u v) :=
  decidable_of_iff (u ∈ V ∧ v ∈ (B.premiseReachStep)^[V.card] {u})
    premiseConnected_iff_mem_iterate.symm

private lemma reflTransGen_adj_of_isPremiseStep {B : ImplicationalBase V} {x : α} (hx : x ∈ V) :
    ∀ {y : α} (hy : y ∈ V), Relation.ReflTransGen B.IsPremiseStep x y →
      Relation.ReflTransGen B.premiseSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .refl => .refl
  | _, _, .tail hprev hstep =>
    (reflTransGen_adj_of_isPremiseStep hx hstep.left_mem_ground hprev).tail hstep

private lemma reflTransGen_isPremiseStep_of_adj {B : ImplicationalBase V} {x : ↥V} :
    ∀ {y : ↥V}, Relation.ReflTransGen B.premiseSimpleGraph.Adj x y →
      Relation.ReflTransGen B.IsPremiseStep x.1 y.1
  | _, .refl => .refl
  | _, .tail hprev hstep => (reflTransGen_isPremiseStep_of_adj hprev).tail hstep

/-- Bridge between `B.PremiseConnected` and `SimpleGraph.Reachable` on `B.premiseSimpleGraph`. -/
theorem premiseConnected_iff_reachable (B : ImplicationalBase V) (u v : ↥V) :
    B.PremiseConnected u.1 v.1 ↔ B.premiseSimpleGraph.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen, premiseConnected_iff]
  exact ⟨fun ⟨_, _, hrt⟩ ↦ reflTransGen_adj_of_isPremiseStep u.2 v.2 hrt,
    fun hrt ↦ ⟨u.2, v.2, reflTransGen_isPremiseStep_of_adj hrt⟩⟩

/-- Two vertices `u, v : ↥V` are premise-connected in `B` iff they are joined by a simple path
(distinct vertices) in `B.premiseSimpleGraph`. -/
theorem premiseConnected_iff_exists_isPath (B : ImplicationalBase V) (u v : ↥V) :
    B.PremiseConnected u.1 v.1 ↔ ∃ p : B.premiseSimpleGraph.Walk u v, p.IsPath := by
  rw [premiseConnected_iff_reachable]
  exact ⟨SimpleGraph.Reachable.exists_isPath, fun ⟨p, _⟩ ↦ p.reachable⟩

/-- An implicational base `B` over `V` is premise-connected if every pair of vertices in `V` is
premise-connected in `B`. -/
def IsPremiseConnected (B : ImplicationalBase V) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, B.PremiseConnected u v

theorem isPremiseConnected_def (B : ImplicationalBase V) :
    B.IsPremiseConnected = (∀ u ∈ V, ∀ v ∈ V, B.PremiseConnected u v) := rfl
theorem isPremiseConnected_iff (B : ImplicationalBase V) :
    B.IsPremiseConnected ↔ ∀ u ∈ V, ∀ v ∈ V, B.PremiseConnected u v := Iff.rfl

/-- Decidability of `B.IsPremiseConnected`. -/
instance instDecidableIsPremiseConnected (B : ImplicationalBase V) :
    Decidable B.IsPremiseConnected :=
  inferInstanceAs (Decidable (∀ u ∈ V, ∀ v ∈ V, B.PremiseConnected u v))

theorem isPremiseConnected_of_card_le_one {B : ImplicationalBase V} (hV : V.card ≤ 1) :
    B.IsPremiseConnected := fun u hu v hv ↦
  Finset.card_le_one.mp hV u hu v hv ▸ PremiseConnected.refl hu

theorem isPremiseConnected_iff_preconnected (B : ImplicationalBase V) :
    B.IsPremiseConnected ↔ B.premiseSimpleGraph.Preconnected := by
  rw [isPremiseConnected_iff, SimpleGraph.Preconnected]
  exact ⟨fun h u v ↦ (B.premiseConnected_iff_reachable u v).mp (h u.1 u.2 v.1 v.2),
    fun h u hu v hv ↦ (B.premiseConnected_iff_reachable ⟨u, hu⟩ ⟨v, hv⟩).mpr (h ⟨u, hu⟩ ⟨v, hv⟩)⟩

theorem isPremiseConnected_iff_connected (B : ImplicationalBase V) (hV : V.Nonempty) :
    B.IsPremiseConnected ↔ B.premiseSimpleGraph.Connected := by
  have hne : Nonempty ↥V := let ⟨u, hu⟩ := hV; ⟨⟨u, hu⟩⟩
  rw [isPremiseConnected_iff_preconnected, SimpleGraph.connected_iff]
  exact ⟨fun h ↦ ⟨h, hne⟩, fun h ↦ h.1⟩

/-- The premise-connected reachability class `{v ∈ V | B.PremiseConnected u v}` of `u` in `B`. -/
def premiseComponentOf (B : ImplicationalBase V) (u : α) : Finset α :=
  V.filter (B.PremiseConnected u)

theorem premiseComponentOf_def (B : ImplicationalBase V) (u : α) :
    B.premiseComponentOf u = V.filter (B.PremiseConnected u) := rfl

@[simp, grind =] theorem mem_premiseComponentOf_iff {B : ImplicationalBase V} {u v : α} :
    v ∈ B.premiseComponentOf u ↔ B.PremiseConnected u v := by
  rw [premiseComponentOf_def, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.right_mem_ground, h⟩⟩

lemma premiseComponentOf_subset_ground (B : ImplicationalBase V) (u : α) :
    B.premiseComponentOf u ⊆ V := Finset.filter_subset _ _
lemma mem_premiseComponentOf_self {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    u ∈ B.premiseComponentOf u := mem_premiseComponentOf_iff.mpr (PremiseConnected.refl hu)
lemma premiseComponentOf_nonempty {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    (B.premiseComponentOf u).Nonempty := ⟨u, B.mem_premiseComponentOf_self hu⟩

theorem premiseComponentOf_eq_iff {B : ImplicationalBase V} {u v : α} (hu : u ∈ V) :
    B.premiseComponentOf u = B.premiseComponentOf v ↔ B.PremiseConnected u v := by
  refine ⟨fun hEq ↦ (mem_premiseComponentOf_iff.mp (hEq ▸ B.mem_premiseComponentOf_self hu)).symm,
    fun huv ↦ ?_⟩
  ext w; simp only [mem_premiseComponentOf_iff]
  exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

theorem disjoint_premiseComponentOf_of_not_premiseConnected {B : ImplicationalBase V} {u v : α}
    (h : ¬ B.PremiseConnected u v) :
    Disjoint (B.premiseComponentOf u) (B.premiseComponentOf v) :=
  Finset.disjoint_left.mpr fun _ hwu hwv ↦ h
    ((mem_premiseComponentOf_iff.mp hwu).trans (mem_premiseComponentOf_iff.mp hwv).symm)

/-- A subset `C ⊆ V` is a premise-connected component of `B` if `C` is non-empty, pairwise
premise-connected, and inclusion-wise maximal in `V` for pairwise premise-connectivity. -/
def IsPremiseComponent (B : ImplicationalBase V) (C : Finset α) : Prop :=
  C.Nonempty ∧ C ⊆ V ∧ (∀ u ∈ C, ∀ v ∈ C, B.PremiseConnected u v) ∧
    ∀ C', C ⊂ C' → C' ⊆ V → ¬ (∀ u ∈ C', ∀ v ∈ C', B.PremiseConnected u v)

theorem isPremiseComponent_def (B : ImplicationalBase V) (C : Finset α) :
    B.IsPremiseComponent C = (C.Nonempty ∧ C ⊆ V ∧ (∀ u ∈ C, ∀ v ∈ C, B.PremiseConnected u v) ∧
      ∀ C', C ⊂ C' → C' ⊆ V → ¬ (∀ u ∈ C', ∀ v ∈ C', B.PremiseConnected u v)) := rfl
theorem isPremiseComponent_iff (B : ImplicationalBase V) (C : Finset α) :
    B.IsPremiseComponent C ↔ C.Nonempty ∧ C ⊆ V ∧ (∀ u ∈ C, ∀ v ∈ C, B.PremiseConnected u v) ∧
      ∀ C', C ⊂ C' → C' ⊆ V → ¬ (∀ u ∈ C', ∀ v ∈ C', B.PremiseConnected u v) := Iff.rfl

theorem isPremiseComponent_premiseComponentOf {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    B.IsPremiseComponent (B.premiseComponentOf u) := by
  refine ⟨B.premiseComponentOf_nonempty hu, B.premiseComponentOf_subset_ground u,
    fun _ hx _ hy ↦ (mem_premiseComponentOf_iff.mp hx).symm.trans
      (mem_premiseComponentOf_iff.mp hy), fun _ hss _ hconn ↦ ?_⟩
  obtain ⟨w, hwC', hwnot⟩ := Finset.exists_of_ssubset hss
  exact hwnot (mem_premiseComponentOf_iff.mpr
    (hconn u (hss.subset (B.mem_premiseComponentOf_self hu)) w hwC'))

/-- Equivalence between premise-connected components of `B` and reachability classes
`B.premiseComponentOf u` (`u ∈ V`). -/
theorem isPremiseComponent_iff_exists_premiseComponentOf {B : ImplicationalBase V}
    {C : Finset α} : B.IsPremiseComponent C ↔ ∃ u ∈ V, C = B.premiseComponentOf u := by
  refine ⟨fun ⟨⟨u, huC⟩, hCV, hconn, hmax⟩ ↦ ⟨u, hCV huC, ?_⟩,
    fun ⟨u, hu, hEq⟩ ↦ hEq ▸ B.isPremiseComponent_premiseComponentOf hu⟩
  have hsub : C ⊆ B.premiseComponentOf u :=
    fun v hvC ↦ mem_premiseComponentOf_iff.mpr (hconn u huC v hvC)
  by_contra hne
  exact hmax (B.premiseComponentOf u) (ssubset_of_subset_of_ne hsub hne)
    (B.premiseComponentOf_subset_ground u)
    (B.isPremiseComponent_premiseComponentOf (hCV huC)).2.2.1

/-- Decidability of `B.IsPremiseComponent C` via reachability classes in `V`. -/
instance instDecidableIsPremiseComponent (B : ImplicationalBase V) (C : Finset α) :
    Decidable (B.IsPremiseComponent C) :=
  decidable_of_iff (∃ u ∈ V, C = B.premiseComponentOf u)
    isPremiseComponent_iff_exists_premiseComponentOf.symm

/-- A singleton premise-connected component of `B` is trivial. -/
def IsTrivialPremiseComponent (B : ImplicationalBase V) (C : Finset α) : Prop :=
  B.IsPremiseComponent C ∧ C.card = 1

theorem isTrivialPremiseComponent_def (B : ImplicationalBase V) (C : Finset α) :
    B.IsTrivialPremiseComponent C = (B.IsPremiseComponent C ∧ C.card = 1) := rfl
theorem isTrivialPremiseComponent_iff (B : ImplicationalBase V) (C : Finset α) :
    B.IsTrivialPremiseComponent C ↔ B.IsPremiseComponent C ∧ C.card = 1 := Iff.rfl

/-- Decidability of `B.IsTrivialPremiseComponent C`. -/
instance instDecidableIsTrivialPremiseComponent (B : ImplicationalBase V) (C : Finset α) :
    Decidable (B.IsTrivialPremiseComponent C) :=
  inferInstanceAs (Decidable (B.IsPremiseComponent C ∧ C.card = 1))

theorem disjoint_of_isPremiseComponent {B : ImplicationalBase V} {C₁ C₂ : Finset α}
    (h₁ : B.IsPremiseComponent C₁) (h₂ : B.IsPremiseComponent C₂) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rcases isPremiseComponent_iff_exists_premiseComponentOf.mp h₁ with ⟨u, hu, rfl⟩
  rcases isPremiseComponent_iff_exists_premiseComponentOf.mp h₂ with ⟨v, _, rfl⟩
  exact disjoint_premiseComponentOf_of_not_premiseConnected fun huv ↦
    hne ((B.premiseComponentOf_eq_iff hu).mpr huv)

/-- The finite family of all premise-connected components of `B`. -/
def premiseComponents (B : ImplicationalBase V) : Finset (Finset α) :=
  V.image B.premiseComponentOf

theorem premiseComponents_def (B : ImplicationalBase V) :
    B.premiseComponents = V.image B.premiseComponentOf := rfl

@[simp, grind =] theorem mem_premiseComponents_iff {B : ImplicationalBase V} {C : Finset α} :
    C ∈ B.premiseComponents ↔ B.IsPremiseComponent C := by
  rw [premiseComponents_def, Finset.mem_image, isPremiseComponent_iff_exists_premiseComponentOf]
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, hEq.symm⟩, fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, hEq.symm⟩⟩

theorem biUnion_premiseComponents (B : ImplicationalBase V) :
    B.premiseComponents.biUnion id = V :=
  Finset.Subset.antisymm
    (fun _ hx ↦ let ⟨_, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      (mem_premiseComponents_iff.mp hC).2.1 hxC)
    (fun x hx ↦ Finset.mem_biUnion.mpr
      ⟨B.premiseComponentOf x, Finset.mem_image_of_mem _ hx, B.mem_premiseComponentOf_self hx⟩)

theorem pairwiseDisjoint_premiseComponents (B : ImplicationalBase V) :
    (B.premiseComponents : Set (Finset α)).PairwiseDisjoint id :=
  fun _ h₁ _ h₂ hne ↦ B.disjoint_of_isPremiseComponent
    (mem_premiseComponents_iff.mp h₁) (mem_premiseComponents_iff.mp h₂) hne

theorem premiseComponentOf_eq_ground_iff {B : ImplicationalBase V} {u : α} (hu : u ∈ V) :
    B.premiseComponentOf u = V ↔ B.IsPremiseConnected :=
  ⟨fun hEq _ hx _ hy ↦ (mem_premiseComponentOf_iff.mp (hEq.symm ▸ hx)).symm.trans
      (mem_premiseComponentOf_iff.mp (hEq.symm ▸ hy)),
    fun hconn ↦ Finset.Subset.antisymm (B.premiseComponentOf_subset_ground u)
      fun v hv ↦ mem_premiseComponentOf_iff.mpr (hconn u hu v hv)⟩

theorem isPremiseConnected_iff_premiseComponents (B : ImplicationalBase V) :
    B.IsPremiseConnected ↔ V = ∅ ∨ B.premiseComponents = {V} := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [isPremiseConnected_iff]
  · refine ⟨fun hconn ↦ Or.inr ?_, fun h ↦ h.elim
      (fun hV ↦ False.elim (Finset.notMem_empty u (hV ▸ hu))) fun hEq ↦ ?_⟩
    · ext C; simp only [Finset.mem_singleton, premiseComponents_def, Finset.mem_image]
      exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq.symm.trans ((B.premiseComponentOf_eq_ground_iff hv).mpr hconn),
        fun hCV ↦ ⟨u, hu, ((B.premiseComponentOf_eq_ground_iff hu).mpr hconn).trans hCV.symm⟩⟩
    · have hu_mem : B.premiseComponentOf u ∈ B.premiseComponents := Finset.mem_image_of_mem _ hu
      rw [hEq, Finset.mem_singleton] at hu_mem
      exact (B.premiseComponentOf_eq_ground_iff hu).mp hu_mem

/-- Every premise-connected component `C ≠ V` of `B` induces a split `(C, V \ C)` of `B`. -/
theorem isSplit_of_isPremiseComponent_ne {B : ImplicationalBase V} {C : Finset α}
    (hC : B.IsPremiseComponent C) (hne : C ≠ V) : B.IsSplit C (V \ C) := by
  rcases isPremiseComponent_iff_exists_premiseComponentOf.mp hC with ⟨u₀, hu₀, rfl⟩
  have hsub : B.premiseComponentOf u₀ ⊆ V := B.premiseComponentOf_subset_ground u₀
  have hdiff_ne : (V \ B.premiseComponentOf u₀).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hVsub ↦ hne (Finset.Subset.antisymm hsub hVsub)
  refine ⟨⟨Finset.union_sdiff_of_subset hsub, Finset.disjoint_sdiff,
    B.premiseComponentOf_nonempty hu₀, hdiff_ne⟩, fun r hr ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnotC, hnotDiff⟩
  obtain ⟨b, hbP, hbNotC⟩ := Finset.not_subset.mp hnotC
  obtain ⟨a, haP, haNotDiff⟩ := Finset.not_subset.mp hnotDiff
  have haV : a ∈ V := (B.subset_ground r hr).1 haP
  have hbV : b ∈ V := (B.subset_ground r hr).1 hbP
  have haC : a ∈ B.premiseComponentOf u₀ := by
    by_contra haNotC; exact haNotDiff (Finset.mem_sdiff.mpr ⟨haV, haNotC⟩)
  have hstep : B.IsPremiseStep a b := ⟨haV, hbV, fun hEq ↦ hbNotC (hEq ▸ haC), r, hr, haP, hbP⟩
  exact hbNotC (mem_premiseComponentOf_iff.mpr
    ((mem_premiseComponentOf_iff.mp haC).trans (PremiseConnected.of_step hstep)))

private lemma isSplit_mem_left_of_reflTransGen {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) {a : α} (ha : a ∈ V₁) :
    ∀ {b : α}, Relation.ReflTransGen B.IsPremiseStep a b → b ∈ V₁
  | _, .refl => ha
  | _, .tail hprev ⟨_, _, _, _, hr, h₁, h₂⟩ =>
    (h.premise_subset_or hr).elim (fun hp₁ ↦ hp₁ h₂) fun hp₂ ↦
      False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
        (isSplit_mem_left_of_reflTransGen h ha hprev) (hp₂ h₁))

theorem IsSplit.not_premiseConnected {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    {x y : α} (h : B.IsSplit V₁ V₂) (hx : x ∈ V₁) (hy : y ∈ V₂) :
    ¬ B.PremiseConnected x y := fun ⟨_, _, hrt⟩ ↦
  Finset.disjoint_left.mp h.isBipartition.disjoint (isSplit_mem_left_of_reflTransGen h hx hrt) hy

theorem HasSplit.not_isPremiseConnected {B : ImplicationalBase V} (h : B.HasSplit) :
    ¬ B.IsPremiseConnected := by
  rcases h with ⟨V₁, V₂, hsplit⟩
  obtain ⟨x, hx⟩ := hsplit.isBipartition.left_nonempty
  obtain ⟨y, hy⟩ := hsplit.isBipartition.right_nonempty
  exact fun hconn ↦ hsplit.not_premiseConnected hx hy
    (hconn x (hsplit.isBipartition.subset_left hx) y (hsplit.isBipartition.subset_right hy))

/-- Premise-connectivity characterization of splits: an implicational base `B` over `V` has a split
if and only if `B` is not premise-connected. -/
theorem hasSplit_iff_not_isPremiseConnected (B : ImplicationalBase V) :
    B.HasSplit ↔ ¬ B.IsPremiseConnected := by
  refine ⟨HasSplit.not_isPremiseConnected, fun hnot ↦ ?_⟩
  rw [isPremiseConnected_iff] at hnot; push Not at hnot
  rcases hnot with ⟨u, hu, v, hv, huv⟩
  refine ⟨B.premiseComponentOf u, V \ B.premiseComponentOf u,
    B.isSplit_of_isPremiseComponent_ne (B.isPremiseComponent_premiseComponentOf hu) fun hEq ↦ ?_⟩
  exact huv (mem_premiseComponentOf_iff.mp (hEq.symm ▸ hv))

theorem not_hasSplit_iff_isPremiseConnected (B : ImplicationalBase V) :
    ¬ B.HasSplit ↔ B.IsPremiseConnected := by
  rw [hasSplit_iff_not_isPremiseConnected, Classical.not_not]

end PremiseConnectivity

section ExamplesSection2_1

/-- Ground set `V = {1, 2, 3, 4, 5, 6, 7} ⊂ ℕ` of the split and premise-connectivity example. -/
def exampleSplitGround : Finset ℕ := {1, 2, 3, 4, 5, 6, 7}
theorem exampleSplitGround_def : exampleSplitGround = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := rfl

/-- Rule set `{12 → 3, 3 → 1, 56 → 2, 23 → 7, 45 → 6, 5 → 7}`. -/
def exampleSplitRules : Finset (Implication ℕ) :=
  {⟨{1, 2}, 3⟩, ⟨{3}, 1⟩, ⟨{5, 6}, 2⟩, ⟨{2, 3}, 7⟩, ⟨{4, 5}, 6⟩, ⟨{5}, 7⟩}
theorem exampleSplitRules_def :
    exampleSplitRules =
      ({⟨{1, 2}, 3⟩, ⟨{3}, 1⟩, ⟨{5, 6}, 2⟩, ⟨{2, 3}, 7⟩, ⟨{4, 5}, 6⟩, ⟨{5}, 7⟩} :
        Finset (Implication ℕ)) := rfl

/-- Implicational base `Σ = {12 → 3, 3 → 1, 56 → 2, 23 → 7, 45 → 6, 5 → 7}` over `{1..7}`. -/
def exampleSplitBase : ImplicationalBase exampleSplitGround where
  rules := exampleSplitRules
  subset_ground := by decide
theorem exampleSplitBase_def : exampleSplitBase.rules = exampleSplitRules := rfl

theorem not_isSplit_exampleSplitBase_left :
    ¬ exampleSplitBase.IsSplit {1, 3} {2, 4, 5, 6, 7} := by decide
theorem isSplit_exampleSplitBase_right :
    exampleSplitBase.IsSplit {1, 2, 3} {4, 5, 6, 7} := by decide
theorem exampleSplitBase_restrict_left_rules :
    (exampleSplitBase.restrict {1, 2, 3}).rules = {⟨{1, 2}, 3⟩, ⟨{3}, 1⟩} := by decide
theorem exampleSplitBase_restrict_right_rules :
    (exampleSplitBase.restrict {4, 5, 6, 7}).rules = {⟨{4, 5}, 6⟩, ⟨{5}, 7⟩} := by decide
theorem exampleSplitBase_bipartite_rules :
    exampleSplitBase.bipartite {1, 2, 3} {4, 5, 6, 7} = {⟨{5, 6}, 2⟩, ⟨{2, 3}, 7⟩} := by decide
theorem exampleSplitBase_premiseConnected_four_six :
    exampleSplitBase.IsPremiseStep 6 5 ∧ exampleSplitBase.IsPremiseStep 5 4 ∧
      exampleSplitBase.PremiseConnected 4 6 := by decide
theorem not_premiseConnected_exampleSplitBase_two_six :
    ¬ exampleSplitBase.PremiseConnected 2 6 := by decide
theorem exampleSplitBase_premiseComponents :
    exampleSplitBase.premiseComponents = {{1, 2, 3}, {4, 5, 6}, {7}} := by decide
theorem exampleSplitBase_isTrivialPremiseComponent_seven :
    exampleSplitBase.IsTrivialPremiseComponent {7} := by decide
theorem not_premiseConnected_restrict_exampleSplitBase :
    exampleSplitBase.PremiseConnected 5 6 ∧
      ¬ (exampleSplitBase.restrict {4, 5, 6, 7}).PremiseConnected 5 6 := by decide

/-- Ground set `V = {1, 2, 3} ⊂ ℕ` of the unsplittable implicational base example. -/
def exampleFailSplitGround : Finset ℕ := {1, 2, 3}
theorem exampleFailSplitGround_def : exampleFailSplitGround = ({1, 2, 3} : Finset ℕ) := rfl

/-- Rule set `{12 → 3, 13 → 2}` of the unsplittable implicational base example. -/
def exampleFailSplitRules : Finset (Implication ℕ) := {⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩}
theorem exampleFailSplitRules_def :
    exampleFailSplitRules = ({⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩} : Finset (Implication ℕ)) := rfl

/-- Implicational base `Σ = {12 → 3, 13 → 2}` over `V = {1, 2, 3}`. -/
def exampleFailSplitBase : ImplicationalBase exampleFailSplitGround where
  rules := exampleFailSplitRules
  subset_ground := by decide
theorem exampleFailSplitBase_def : exampleFailSplitBase.rules = exampleFailSplitRules := rfl

theorem not_isSplit_exampleFailSplitBase_three_cases :
    ¬ exampleFailSplitBase.IsSplit {1, 2} {3} ∧
      ¬ exampleFailSplitBase.IsSplit {1, 3} {2} ∧
      ¬ exampleFailSplitBase.IsSplit {2, 3} {1} := by decide
theorem isPremiseConnected_exampleFailSplitBase :
    exampleFailSplitBase.IsPremiseConnected := by decide
theorem not_hasSplit_exampleFailSplitBase : ¬ exampleFailSplitBase.HasSplit := by decide

end ExamplesSection2_1

section ClosureDecomposition

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Intersecting any closed set `X ∈ B.closureSystem` with `V'` yields a closed set of
`(B.restrict V').closureSystem`. -/
theorem inter_mem_restrict_closureSystem {B : ImplicationalBase V} {X : Finset α}
    (hX : X ∈ B.closureSystem) (V' : Finset α) :
    X ∩ V' ∈ (B.restrict V').closureSystem := by
  rw [mem_closureSystem_iff] at hX ⊢
  refine ⟨Finset.inter_subset_right, fun r hr hp ↦ ?_⟩
  rcases mem_restrict_rules_iff.mp hr with ⟨hrB, _, hcV'⟩
  exact Finset.mem_inter.mpr ⟨hX.2 r hrB (hp.trans Finset.inter_subset_left), hcV'⟩

/-- For a split `(V₁, V₂)` of `B`, every closed set `X ∈ B.closureSystem` projects to closed sets
`X ∩ V₁ ∈ (B.restrict V₁).closureSystem` and `X ∩ V₂ ∈ (B.restrict V₂).closureSystem`. -/
theorem IsSplit.inter_mem_restrict_closureSystem {B : ImplicationalBase V} {V₁ V₂ X : Finset α}
    (_ : B.IsSplit V₁ V₂) (hX : X ∈ B.closureSystem) :
    X ∩ V₁ ∈ (B.restrict V₁).closureSystem ∧ X ∩ V₂ ∈ (B.restrict V₂).closureSystem :=
  ⟨B.inter_mem_restrict_closureSystem hX V₁, B.inter_mem_restrict_closureSystem hX V₂⟩

/-- Every closure system of a base `B` with split `(V₁, V₂)` is contained in the direct product
`(B.restrict V₁).closureSystem × (B.restrict V₂).closureSystem`. -/
theorem IsSplit.closed_subset_prod {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) :
    B.closureSystem.closed ⊆
      ((B.restrict V₁).closureSystem.prod h.isBipartition.disjoint
        (B.restrict V₂).closureSystem).closed := by
  intro X hX; rw [ClosureSystem.mem_closed_iff] at hX ⊢
  rw [ClosureSystem.mem_prod_iff, h.isBipartition.union_eq]
  exact ⟨(mem_closureSystem_iff.mp hX).1, h.inter_mem_restrict_closureSystem hX⟩

/-- When a split `(V₁, V₂)` of `B` has `B.bipartite V₁ V₂ = ∅`, `B.closureSystem` equals the direct
product `(B.restrict V₁).closureSystem × (B.restrict V₂).closureSystem`. -/
theorem IsSplit.closed_eq_prod_of_bipartite_eq_empty {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hbip : B.bipartite V₁ V₂ = ∅) :
    B.closureSystem.closed =
      ((B.restrict V₁).closureSystem.prod h.isBipartition.disjoint
        (B.restrict V₂).closureSystem).closed := by
  refine Finset.Subset.antisymm h.closed_subset_prod fun X hX ↦ ?_
  rw [ClosureSystem.mem_closed_iff, ClosureSystem.mem_prod_iff] at hX
  rcases hX with ⟨hXsub, hX₁, hX₂⟩
  rw [ClosureSystem.mem_closed_iff, mem_closureSystem_iff]
  refine ⟨h.isBipartition.union_eq ▸ hXsub, fun r hr hp ↦ ?_⟩
  rw [h.rules_eq_union, hbip, Finset.union_empty, Finset.mem_union] at hr
  rcases hr with hr₁ | hr₂
  · exact Finset.inter_subset_left ((mem_closureSystem_iff.mp hX₁).2 r hr₁
      (Finset.subset_inter hp (mem_restrict_rules_iff.mp hr₁).2.1))
  · exact Finset.inter_subset_left ((mem_closureSystem_iff.mp hX₂).2 r hr₂
      (Finset.subset_inter hp (mem_restrict_rules_iff.mp hr₂).2.1))

private lemma bipartite_conclusion_mem_right_of_premise_subset_left {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁)
    {r : Implication α} (hr : r ∈ B.bipartite V₁ V₂) : r.conclusion ∈ V₂ := by
  rcases mem_bipartite_iff.mp hr with ⟨hrB, ⟨_, hc₂⟩ | ⟨hp₂, _⟩⟩
  · exact hc₂
  · obtain ⟨x, hx⟩ := hstd r hrB
    exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint (hbip r hr hx) (hp₂ hx))

/-- If `(V₁, V₂)` is a split of a standard base `B` and every rule in `B.bipartite V₁ V₂` has
premise in `V₁`, then for every `X₁ ∈ (B.restrict V₁).closureSystem`, forward chaining on `X₁` in
`B` adds only elements of `V₂`, so `B.closureSystem.closure X₁ ∩ V₁ = X₁`. -/
theorem IsSplit.closure_inter_left_eq_of_bipartite_premise_subset_left {B : ImplicationalBase V}
    {V₁ V₂ X₁ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁)
    (hX₁ : X₁ ∈ (B.restrict V₁).closureSystem) :
    B.closureSystem.closure X₁ ∩ V₁ = X₁ := by
  rcases mem_closureSystem_iff.mp hX₁ with ⟨hX₁V₁, hSat₁⟩
  rw [← B.forwardChain_eq_closure (hX₁V₁.trans h.isBipartition.subset_left), forwardChain_def]
  suffices hind : ∀ i : ℕ, (B.forwardStep)^[i] X₁ ∩ V₁ = X₁ from hind V.card
  intro i; induction i with
  | zero => exact Finset.inter_eq_left.mpr hX₁V₁
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine Finset.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ Finset.mem_inter.mpr
      ⟨B.subset_forwardStep _ (Finset.inter_subset_left (ih ▸ hb)), hX₁V₁ hb⟩)
    rcases Finset.mem_inter.mp hb with ⟨hbStep, hbV₁⟩
    rcases mem_forwardStep_iff.mp hbStep with hbX | ⟨r, hr, hp, rfl⟩
    · exact ih ▸ Finset.mem_inter.mpr ⟨hbX, hbV₁⟩
    · rw [h.rules_eq_union, Finset.mem_union, Finset.mem_union] at hr
      rcases hr with (hr₁ | hr₂) | hrb
      · exact hSat₁ r hr₁ (ih ▸ Finset.subset_inter hp (mem_restrict_rules_iff.mp hr₁).2.1)
      · exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint hbV₁
          (mem_restrict_rules_iff.mp hr₂).2.2)
      · exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint hbV₁
          (bipartite_conclusion_mem_right_of_premise_subset_left h hstd hbip hrb))

/-- If `(V₁, V₂)` is a split of a standard base `B` and every rule in `B.bipartite V₁ V₂` has
premise in `V₁`, then `(B.restrict V₂).closureSystem.closed ⊆ B.closureSystem.closed`. -/
theorem IsSplit.restrict_right_closed_subset_of_bipartite_premise_subset_left
    {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁) :
    (B.restrict V₂).closureSystem.closed ⊆ B.closureSystem.closed := by
  intro X₂ hX₂; rw [ClosureSystem.mem_closed_iff, mem_closureSystem_iff] at hX₂ ⊢
  rcases hX₂ with ⟨hX₂V₂, hSat₂⟩
  refine ⟨hX₂V₂.trans h.isBipartition.subset_right, fun r hr hp ↦ ?_⟩
  rw [h.rules_eq_union, Finset.mem_union, Finset.mem_union] at hr
  rcases hr with (hr₁ | hr₂) | hrb
  · obtain ⟨x, hx⟩ := hstd r (B.restrict_rules_subset V₁ hr₁)
    exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
      ((mem_restrict_rules_iff.mp hr₁).2.1 hx) (hX₂V₂ (hp hx)))
  · exact hSat₂ r hr₂ hp
  · obtain ⟨x, hx⟩ := hstd r (B.bipartite_subset_rules V₁ V₂ hrb)
    exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
      (hbip r hrb hx) (hX₂V₂ (hp hx)))

theorem IsSplit.right_mem_closureSystem_of_bipartite_premise_subset_left
    {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁) : V₂ ∈ B.closureSystem :=
  ClosureSystem.mem_closed_iff.mp <|
    h.restrict_right_closed_subset_of_bipartite_premise_subset_left hstd hbip
      (B.restrict V₂).closureSystem.ground_mem

/-- Trace decomposition for one-way bipartite rules (`V₁` to `V₂`): the traces of `B.closureSystem`
on `V₁` and `V₂` coincide with `(B.restrict V₁).closureSystem` and
`(B.restrict V₂).closureSystem`. -/
theorem IsSplit.trace_closed_eq_of_bipartite_premise_subset_left {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁) :
    ClosureSystem.trace B.closureSystem.closed V₁ = (B.restrict V₁).closureSystem.closed ∧
      ClosureSystem.trace B.closureSystem.closed V₂ = (B.restrict V₂).closureSystem.closed :=
  ⟨Finset.Subset.antisymm
      (fun _ hX ↦ let ⟨_, hY, hEq⟩ := ClosureSystem.mem_trace_iff.mp hX
        hEq ▸ (h.inter_mem_restrict_closureSystem hY).1)
      (fun X₁ hX₁ ↦ ClosureSystem.mem_trace_iff.mpr ⟨B.closureSystem.closure X₁,
        B.closureSystem.closure_mem X₁,
        h.closure_inter_left_eq_of_bipartite_premise_subset_left hstd hbip hX₁⟩),
    Finset.Subset.antisymm
      (fun _ hX ↦ let ⟨_, hY, hEq⟩ := ClosureSystem.mem_trace_iff.mp hX
        hEq ▸ (h.inter_mem_restrict_closureSystem hY).2)
      (fun X₂ hX₂ ↦ ClosureSystem.mem_trace_iff.mpr ⟨X₂,
        h.restrict_right_closed_subset_of_bipartite_premise_subset_left hstd hbip hX₂,
        Finset.inter_eq_left.mpr ((B.restrict V₂).closureSystem.subset_ground_of_mem hX₂)⟩)⟩

theorem IsSplit.closure_inter_right_eq_of_bipartite_premise_subset_right {B : ImplicationalBase V}
    {V₁ V₂ X₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₂)
    (hX₂ : X₂ ∈ (B.restrict V₂).closureSystem) :
    B.closureSystem.closure X₂ ∩ V₂ = X₂ :=
  h.symm.closure_inter_left_eq_of_bipartite_premise_subset_left hstd
    (fun r hr ↦ hbip r (B.bipartite_comm V₁ V₂ ▸ hr)) hX₂

theorem IsSplit.restrict_left_closed_subset_of_bipartite_premise_subset_right
    {B : ImplicationalBase V} {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₂) :
    (B.restrict V₁).closureSystem.closed ⊆ B.closureSystem.closed :=
  h.symm.restrict_right_closed_subset_of_bipartite_premise_subset_left hstd
    fun r hr ↦ hbip r (B.bipartite_comm V₁ V₂ ▸ hr)

/-- Dual trace decomposition (`V₂` to `V₁`): when every rule in `B.bipartite V₁ V₂` has premise in
`V₂`, the traces of `B.closureSystem` on `V₁` and `V₂` coincide with `(B.restrict V₁).closureSystem`
and `(B.restrict V₂).closureSystem`. -/
theorem IsSplit.trace_closed_eq_of_bipartite_premise_subset_right {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hbip : ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₂) :
    ClosureSystem.trace B.closureSystem.closed V₁ = (B.restrict V₁).closureSystem.closed ∧
      ClosureSystem.trace B.closureSystem.closed V₂ = (B.restrict V₂).closureSystem.closed :=
  (h.symm.trace_closed_eq_of_bipartite_premise_subset_left hstd
    fun r hr ↦ hbip r (B.bipartite_comm V₁ V₂ ▸ hr)).symm

end ClosureDecomposition

section ExponentialBlowupExample

/-- Ground set `V = Finset.univ` on `Fin (k + 2)` of the parametric exponential-blowup family. -/
def expBlowupGround (k : ℕ) : Finset (Fin (k + 2)) := Finset.univ
theorem expBlowupGround_def (k : ℕ) : expBlowupGround k = Finset.univ := rfl

/-- Indexed element `u_i` (`i : Fin k`) in `Fin (k + 2)`. -/
def expBlowupU (k : ℕ) (i : Fin k) : Fin (k + 2) := Fin.castAdd 2 i
theorem expBlowupU_def (k : ℕ) (i : Fin k) : expBlowupU k i = Fin.castAdd 2 i := rfl

/-- Distinguished element `x` in `Fin (k + 2)`. -/
def expBlowupX (k : ℕ) : Fin (k + 2) := Fin.natAdd k 0
theorem expBlowupX_def (k : ℕ) : expBlowupX k = Fin.natAdd k 0 := rfl

/-- Distinguished element `y` in `Fin (k + 2)`. -/
def expBlowupY (k : ℕ) : Fin (k + 2) := Fin.natAdd k 1
theorem expBlowupY_def (k : ℕ) : expBlowupY k = Fin.natAdd k 1 := rfl

/-- Subset `U_k = {u_0, …, u_{k-1}}` of `Fin (k + 2)`. -/
def expBlowupUSet (k : ℕ) : Finset (Fin (k + 2)) := Finset.univ.image (expBlowupU k)
theorem expBlowupUSet_def (k : ℕ) : expBlowupUSet k = Finset.univ.image (expBlowupU k) := rfl

/-- Subset `{x, y}` of `Fin (k + 2)`. -/
def expBlowupXYSet (k : ℕ) : Finset (Fin (k + 2)) := {expBlowupX k, expBlowupY k}
theorem expBlowupXYSet_def (k : ℕ) : expBlowupXYSet k = {expBlowupX k, expBlowupY k} := rfl

private lemma expBlowupU_val (k : ℕ) (i : Fin k) : (expBlowupU k i).val = i.val := rfl
private lemma expBlowupX_val (k : ℕ) : (expBlowupX k).val = k := Nat.add_zero k
private lemma expBlowupY_val (k : ℕ) : (expBlowupY k).val = k + 1 := rfl
private lemma expBlowupU_injective (k : ℕ) : Function.Injective (expBlowupU k) :=
  fun _ _ h ↦ Fin.ext (by simpa [expBlowupU_val] using congrArg Fin.val h)

private lemma expBlowupX_ne_Y (k : ℕ) : expBlowupX k ≠ expBlowupY k := by
  intro h; have := congrArg Fin.val h; rw [expBlowupX_val, expBlowupY_val] at this; omega

private lemma mem_expBlowupUSet_iff {k : ℕ} {z : Fin (k + 2)} :
    z ∈ expBlowupUSet k ↔ z.val < k := by
  simp only [expBlowupUSet, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hz ↦ ⟨⟨z.val, hz⟩, Fin.ext rfl⟩⟩

private lemma mem_expBlowupXYSet_iff {k : ℕ} {z : Fin (k + 2)} :
    z ∈ expBlowupXYSet k ↔ z.val = k ∨ z.val = k + 1 := by
  simp only [expBlowupXYSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    expBlowupX_val, expBlowupY_val]

private lemma disjoint_expBlowupUSet_XYSet (k : ℕ) :
    Disjoint (expBlowupUSet k) (expBlowupXYSet k) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  rw [mem_expBlowupUSet_iff] at hz₁; rw [mem_expBlowupXYSet_iff] at hz₂; omega

private lemma union_expBlowupUSet_XYSet (k : ℕ) :
    expBlowupUSet k ∪ expBlowupXYSet k = expBlowupGround k := by
  ext z; simp only [Finset.mem_union, mem_expBlowupUSet_iff, mem_expBlowupXYSet_iff,
    expBlowupGround, Finset.mem_univ, iff_true]
  have := z.isLt; omega

theorem expBlowupUSet_eq_sdiff (k : ℕ) :
    expBlowupUSet k = expBlowupGround k \ expBlowupXYSet k := by
  ext z; simp only [Finset.mem_sdiff, expBlowupGround, Finset.mem_univ, true_and,
    mem_expBlowupUSet_iff, mem_expBlowupXYSet_iff]
  have := z.isLt; omega

/-- Rule family `{u_i u_j → x, u_i u_j → y | i ≠ j} ∪ {x y → u_i | i : Fin k}`. -/
def expBlowupRules (k : ℕ) : Finset (Implication (Fin (k + 2))) :=
  (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).biUnion fun p ↦
    {⟨{expBlowupU k p.1, expBlowupU k p.2}, expBlowupX k⟩,
      ⟨{expBlowupU k p.1, expBlowupU k p.2}, expBlowupY k⟩}) ∪
    Finset.univ.image fun i : Fin k ↦ ⟨expBlowupXYSet k, expBlowupU k i⟩

theorem expBlowupRules_def (k : ℕ) :
    expBlowupRules k =
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).biUnion fun p ↦
        {⟨{expBlowupU k p.1, expBlowupU k p.2}, expBlowupX k⟩,
          ⟨{expBlowupU k p.1, expBlowupU k p.2}, expBlowupY k⟩}) ∪
        Finset.univ.image fun i : Fin k ↦ ⟨expBlowupXYSet k, expBlowupU k i⟩ := rfl

/-- Parametric implicational base over `Fin (k + 2)` exhibiting exponential blowup between a
restricted factor closure system (`2 ^ k` closed sets) and the full closure system (`3 * k + 4`
closed sets). -/
def expBlowupBase (k : ℕ) : ImplicationalBase (expBlowupGround k) where
  rules := expBlowupRules k
  subset_ground _ _ := ⟨Finset.subset_univ _, Finset.mem_univ _⟩

theorem expBlowupBase_def (k : ℕ) : (expBlowupBase k).rules = expBlowupRules k := rfl

private lemma mem_expBlowupRules_iff {k : ℕ} {r : Implication (Fin (k + 2))} :
    r ∈ (expBlowupBase k).rules ↔
      (∃ i j : Fin k, i ≠ j ∧ r.premise = {expBlowupU k i, expBlowupU k j} ∧
        (r.conclusion = expBlowupX k ∨ r.conclusion = expBlowupY k)) ∨
      (∃ i : Fin k, r.premise = expBlowupXYSet k ∧ r.conclusion = expBlowupU k i) := by
  simp only [expBlowupBase_def, expBlowupRules, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Prod.exists, Implication.ext_iff]
  exact ⟨fun h ↦ h.elim
      (fun ⟨i, j, hne, hp⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨i, j, hne, h.1, Or.inl h.2⟩)
        fun h ↦ Or.inl ⟨i, j, hne, h.1, Or.inr h.2⟩)
      (fun ⟨i, hp, hc⟩ ↦ Or.inr ⟨i, hp.symm, hc.symm⟩),
    fun h ↦ h.elim
      (fun ⟨i, j, hne, hp, hc⟩ ↦ Or.inl ⟨i, j, hne,
        hc.elim (fun hx ↦ Or.inl ⟨hp, hx⟩) fun hy ↦ Or.inr ⟨hp, hy⟩⟩)
      (fun ⟨i, hp, hc⟩ ↦ Or.inr ⟨i, hp.symm, hc.symm⟩)⟩

theorem expBlowupBase_isStandardBase (k : ℕ) : (expBlowupBase k).IsStandardBase := fun r hr ↦ by
  rcases mem_expBlowupRules_iff.mp hr with ⟨i, _, _, hp, _⟩ | ⟨_, hp, _⟩
  · exact hp ▸ ⟨expBlowupU k i, by simp⟩
  · exact hp ▸ ⟨expBlowupX k, by simp [expBlowupXYSet]⟩

theorem expBlowupBase_isLoopFree (k : ℕ) : (expBlowupBase k).IsLoopFree := fun r hr hmem ↦ by
  rcases mem_expBlowupRules_iff.mp hr with ⟨_, _, _, hp, hc | hc⟩ | ⟨i, hp, hc⟩
  · rw [hp, hc, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;>
      { have := congrArg Fin.val h; simp [expBlowupU_val, expBlowupX_val] at this; omega }
  · rw [hp, hc, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;>
      { have := congrArg Fin.val h; simp [expBlowupU_val, expBlowupY_val] at this; omega }
  · rw [hp, hc, mem_expBlowupXYSet_iff, expBlowupU_val] at hmem; have := i.isLt; omega

/-- For every `1 ≤ k`, `(U_k, {x, y})` is a split of `expBlowupBase k`. -/
theorem expBlowupBase_isSplit {k : ℕ} (hk : 1 ≤ k) :
    (expBlowupBase k).IsSplit (expBlowupUSet k) (expBlowupXYSet k) := by
  refine ⟨⟨union_expBlowupUSet_XYSet k, disjoint_expBlowupUSet_XYSet k,
    ⟨expBlowupU k ⟨0, hk⟩, mem_expBlowupUSet_iff.mpr hk⟩,
    ⟨expBlowupX k, by simp [expBlowupXYSet]⟩⟩, fun r hr ↦ ?_⟩
  rcases mem_expBlowupRules_iff.mp hr with ⟨i, j, _, hp, _⟩ | ⟨_, hp, _⟩
  · exact Or.inl (hp ▸ Finset.insert_subset_iff.mpr
      ⟨mem_expBlowupUSet_iff.mpr i.isLt,
        Finset.singleton_subset_iff.mpr (mem_expBlowupUSet_iff.mpr j.isLt)⟩)
  · exact Or.inr (hp ▸ Finset.Subset.rfl)

/-- Uniqueness of the split of `expBlowupBase k` (`1 ≤ k`): `(V₁, V₂)` is a split if and only if
`{V₁, V₂} = {U_k, {x, y}}`. -/
theorem expBlowupBase_isSplit_iff {k : ℕ} (hk : 1 ≤ k) (V₁ V₂ : Finset (Fin (k + 2))) :
    (expBlowupBase k).IsSplit V₁ V₂ ↔
      (V₁ = expBlowupUSet k ∧ V₂ = expBlowupXYSet k) ∨
        (V₁ = expBlowupXYSet k ∧ V₂ = expBlowupUSet k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ expBlowupBase_isSplit hk)
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ (expBlowupBase_isSplit hk).symm⟩
  have hrXY : (⟨expBlowupXYSet k, expBlowupU k ⟨0, hk⟩⟩ : Implication (Fin (k + 2))) ∈
      (expBlowupBase k).rules := mem_expBlowupRules_iff.mpr (Or.inr ⟨⟨0, hk⟩, rfl, rfl⟩)
  have hXY : expBlowupXYSet k ⊆ V₁ ∨ expBlowupXYSet k ⊆ V₂ := h.premise_subset_or hrXY
  have hmemU : ∀ z : Fin (k + 2), z ∈ expBlowupUSet k ∨ z ∈ expBlowupXYSet k := fun z ↦
    Finset.mem_union.mp (by rw [union_expBlowupUSet_XYSet]; exact Finset.mem_univ z)
  have hmemV : ∀ z : Fin (k + 2), z ∈ V₁ ∨ z ∈ V₂ := fun z ↦
    Finset.mem_union.mp (by rw [h.isBipartition.union_eq]; exact Finset.mem_univ z)
  have hU : expBlowupUSet k ⊆ V₁ ∨ expBlowupUSet k ⊆ V₂ := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hn₁, hn₂⟩
    obtain ⟨a, haU, ha₁⟩ := Finset.not_subset.mp hn₁
    obtain ⟨b, hbU, hb₂⟩ := Finset.not_subset.mp hn₂
    have ha₂ : a ∈ V₂ := (hmemV a).resolve_left ha₁
    have hb₁ : b ∈ V₁ := (hmemV b).resolve_right hb₂
    let i : Fin k := ⟨a.val, mem_expBlowupUSet_iff.mp haU⟩
    let j : Fin k := ⟨b.val, mem_expBlowupUSet_iff.mp hbU⟩
    have hij : i ≠ j := fun hEq ↦ by
      have hval := congrArg Fin.val hEq
      have hab : a = b := Fin.ext hval
      exact Finset.disjoint_left.mp h.isBipartition.disjoint hb₁ (hab ▸ ha₂)
    have hr : (⟨{expBlowupU k i, expBlowupU k j}, expBlowupX k⟩ : Implication (Fin (k + 2))) ∈
        (expBlowupBase k).rules := mem_expBlowupRules_iff.mpr (Or.inl ⟨i, j, hij, rfl, Or.inl rfl⟩)
    rcases h.premise_subset_or hr with hp₁ | hp₂
    · exact ha₁ ((show expBlowupU k i = a from Fin.ext rfl) ▸ hp₁ (Finset.mem_insert_self _ _))
    · exact hb₂ ((show expBlowupU k j = b from Fin.ext rfl) ▸
        hp₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rcases hU with hU₁ | hU₂ <;> rcases hXY with hXY₁ | hXY₂
  · obtain ⟨w, hw⟩ := h.isBipartition.right_nonempty
    exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
      ((hmemU w).elim (fun hz ↦ hU₁ hz) (fun hz ↦ hXY₁ hz)) hw)
  · refine Or.inl ⟨Finset.Subset.antisymm (fun z hz ↦ (hmemU z).resolve_right fun hz₂ ↦
      Finset.disjoint_left.mp h.isBipartition.disjoint hz (hXY₂ hz₂)) hU₁,
      Finset.Subset.antisymm (fun z hz ↦ (hmemU z).resolve_left fun hz₁ ↦
        Finset.disjoint_right.mp h.isBipartition.disjoint hz (hU₁ hz₁)) hXY₂⟩
  · refine Or.inr ⟨Finset.Subset.antisymm (fun z hz ↦ (hmemU z).resolve_left fun hz₂ ↦
      Finset.disjoint_left.mp h.isBipartition.disjoint hz (hU₂ hz₂)) hXY₁,
      Finset.Subset.antisymm (fun z hz ↦ (hmemU z).resolve_right fun hz₁ ↦
        Finset.disjoint_right.mp h.isBipartition.disjoint hz (hXY₁ hz₁)) hU₂⟩
  · obtain ⟨w, hw⟩ := h.isBipartition.left_nonempty
    exact False.elim (Finset.disjoint_right.mp h.isBipartition.disjoint
      ((hmemU w).elim (fun hz ↦ hU₂ hz) (fun hz ↦ hXY₂ hz)) hw)

theorem expBlowupBase_restrict_uSet_rules_eq_empty (k : ℕ) :
    ((expBlowupBase k).restrict (expBlowupUSet k)).rules = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  rcases mem_restrict_rules_iff.mp hr with ⟨hrB, hpU, hcU⟩
  rcases mem_expBlowupRules_iff.mp hrB with ⟨_, _, _, _, hc | hc⟩ | ⟨_, hp, _⟩
  · have hlt := mem_expBlowupUSet_iff.mp (hc ▸ hcU); rw [expBlowupX_val] at hlt; omega
  · have hlt := mem_expBlowupUSet_iff.mp (hc ▸ hcU); rw [expBlowupY_val] at hlt; omega
  · have hxP : expBlowupX k ∈ r.premise := by simp [hp, expBlowupXYSet]
    have hlt := mem_expBlowupUSet_iff.mp (hpU hxP); rw [expBlowupX_val] at hlt; omega

theorem expBlowupBase_restrict_uSet_isBoolean (k : ℕ) :
    ((expBlowupBase k).restrict (expBlowupUSet k)).closureSystem.IsBoolean := by
  rw [ClosureSystem.isBoolean_iff]
  ext S; rw [ClosureSystem.mem_closed_iff, mem_closureSystem_iff, Finset.mem_powerset]
  refine ⟨And.left, fun hS ↦ ⟨hS, fun r hr ↦ ?_⟩⟩
  rw [expBlowupBase_restrict_uSet_rules_eq_empty] at hr
  exact False.elim (Finset.notMem_empty r hr)

/-- The factor closure system `((expBlowupBase k).restrict (expBlowupUSet k)).closureSystem` has
`2 ^ k` closed sets. -/
theorem expBlowupBase_restrict_uSet_closed_card (k : ℕ) :
    ((expBlowupBase k).restrict (expBlowupUSet k)).closureSystem.closed.card = 2 ^ k := by
  rw [expBlowupBase_restrict_uSet_isBoolean k, Finset.card_powerset, expBlowupUSet,
    Finset.card_image_of_injective _ (expBlowupU_injective k), Finset.card_fin]

private lemma satisfies_expBlowupBase_iff {k : ℕ} {S : Finset (Fin (k + 2))} :
    (expBlowupBase k).Satisfies S ↔
      S = expBlowupGround k ∨
        ((S ∩ expBlowupUSet k).card ≤ 1 ∧ (S ∩ expBlowupXYSet k).card ≤ 1) := by
  constructor
  · intro hSat
    by_cases hlt : (S ∩ expBlowupUSet k).card ≤ 1 ∧ (S ∩ expBlowupXYSet k).card ≤ 1
    · exact Or.inr hlt
    · refine Or.inl (Finset.eq_univ_iff_forall.mpr ?_)
      have hXYsub : expBlowupXYSet k ⊆ S := by
        by_cases hU2 : 2 ≤ (S ∩ expBlowupUSet k).card
        · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hU2
          rcases Finset.mem_inter.mp ha with ⟨haS, haU⟩
          rcases Finset.mem_inter.mp hb with ⟨hbS, hbU⟩
          let i : Fin k := ⟨a.val, mem_expBlowupUSet_iff.mp haU⟩
          let j : Fin k := ⟨b.val, mem_expBlowupUSet_iff.mp hbU⟩
          have hij : i ≠ j := fun hEq ↦ by
            have hval := congrArg Fin.val hEq
            exact hab (Fin.ext hval)
          have hp : {expBlowupU k i, expBlowupU k j} ⊆ S := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (show expBlowupU k i = a from Fin.ext rfl) ▸ haS
            · exact (Finset.mem_singleton.mp hz').symm ▸
                (show expBlowupU k j = b from Fin.ext rfl) ▸ hbS
          have hx : expBlowupX k ∈ S :=
            hSat ⟨{expBlowupU k i, expBlowupU k j}, expBlowupX k⟩
              (mem_expBlowupRules_iff.mpr (Or.inl ⟨i, j, hij, rfl, Or.inl rfl⟩)) hp
          have hy : expBlowupY k ∈ S :=
            hSat ⟨{expBlowupU k i, expBlowupU k j}, expBlowupY k⟩
              (mem_expBlowupRules_iff.mpr (Or.inl ⟨i, j, hij, rfl, Or.inr rfl⟩)) hp
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · exact Finset.mem_singleton.mp hz' ▸ hy
        · have hXY2 : 2 ≤ (S ∩ expBlowupXYSet k).card := by omega
          have hcardXY : (expBlowupXYSet k).card = 2 := Finset.card_pair (expBlowupX_ne_Y k)
          have hEq : S ∩ expBlowupXYSet k = expBlowupXYSet k :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hEq ▸ Finset.inter_subset_left
      intro z
      have hz_u : z ∈ expBlowupUSet k ∪ expBlowupXYSet k := by
        rw [union_expBlowupUSet_XYSet]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hz_u with hzU | hzXY
      · let i : Fin k := ⟨z.val, mem_expBlowupUSet_iff.mp hzU⟩
        have hzi : expBlowupU k i = z := Fin.ext rfl
        exact hzi ▸ hSat ⟨expBlowupXYSet k, expBlowupU k i⟩
          (mem_expBlowupRules_iff.mpr (Or.inr ⟨i, rfl, rfl⟩)) hXYsub
      · exact hXYsub hzXY
  · rintro (rfl | ⟨hU1, hXY1⟩) r hr hp
    · exact Finset.mem_univ _
    · rcases mem_expBlowupRules_iff.mp hr with ⟨i, j, hij, hprem, _⟩ | ⟨_, hprem, _⟩
      · have hsub : {expBlowupU k i, expBlowupU k j} ⊆ S ∩ expBlowupUSet k :=
          Finset.subset_inter (hprem ▸ hp) (Finset.insert_subset_iff.mpr
            ⟨mem_expBlowupUSet_iff.mpr i.isLt,
              Finset.singleton_subset_iff.mpr (mem_expBlowupUSet_iff.mpr j.isLt)⟩)
        have hne : expBlowupU k i ≠ expBlowupU k j :=
          fun hEq ↦ hij (expBlowupU_injective k hEq)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hle; omega
      · have hsub : expBlowupXYSet k ⊆ S ∩ expBlowupXYSet k :=
          Finset.subset_inter (hprem ▸ hp) Finset.Subset.rfl
        have hle := Finset.card_le_card hsub
        have hpair : (expBlowupXYSet k).card = 2 := Finset.card_pair (expBlowupX_ne_Y k)
        omega

private abbrev smallSetFamily {β : Type*} [DecidableEq β] (T : Finset β) : Finset (Finset β) :=
  insert ∅ (T.image ({·}))

private lemma mem_smallSetFamily_iff {β : Type*} [DecidableEq β] {D T : Finset β} :
    D ∈ smallSetFamily T ↔ D ⊆ T ∧ D.card ≤ 1 := by
  simp only [smallSetFamily, Finset.mem_insert, Finset.mem_image]
  refine ⟨?_, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨Finset.empty_subset T, by simp⟩
    · exact ⟨Finset.singleton_subset_iff.mpr ha, by simp⟩
  · rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨a, hsub ha, Finset.Subset.antisymm (Finset.singleton_subset_iff.mpr ha) ?_⟩
      exact fun b hb ↦ Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard b hb a ha)

private lemma expBlowup_inter_left {k : ℕ} {A B : Finset (Fin (k + 2))}
    (hA : A ⊆ expBlowupUSet k) (hB : B ⊆ expBlowupXYSet k) :
    (A ∪ B) ∩ expBlowupUSet k = A := by
  ext z; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hz, hzU⟩ ↦ hz.resolve_right fun hzB ↦
    Finset.disjoint_left.mp (disjoint_expBlowupUSet_XYSet k) hzU (hB hzB),
    fun hzA ↦ ⟨Or.inl hzA, hA hzA⟩⟩

private lemma expBlowup_inter_right {k : ℕ} {A B : Finset (Fin (k + 2))}
    (hA : A ⊆ expBlowupUSet k) (hB : B ⊆ expBlowupXYSet k) :
    (A ∪ B) ∩ expBlowupXYSet k = B := by
  ext z; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hz, hzXY⟩ ↦ hz.resolve_left fun hzA ↦
    Finset.disjoint_left.mp (disjoint_expBlowupUSet_XYSet k) (hA hzA) hzXY,
    fun hzB ↦ ⟨Or.inr hzB, hB hzB⟩⟩

private lemma expBlowupBase_closed_eq_insert_product (k : ℕ) :
    (expBlowupBase k).closureSystem.closed =
      insert (expBlowupGround k)
        (((smallSetFamily (expBlowupUSet k)) ×ˢ
          (smallSetFamily (expBlowupXYSet k))).image fun p ↦ p.1 ∪ p.2) := by
  ext S
  rw [ClosureSystem.mem_closed_iff, mem_closureSystem_iff, satisfies_expBlowupBase_iff,
    Finset.mem_insert]
  simp only [expBlowupGround_def, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, mem_smallSetFamily_iff]
  refine or_congr_right ⟨fun ⟨h₁, h₂⟩ ↦ ⟨S ∩ expBlowupUSet k, S ∩ expBlowupXYSet k,
    ⟨⟨Finset.inter_subset_right, h₁⟩, ⟨Finset.inter_subset_right, h₂⟩⟩, ?_⟩, ?_⟩
  · rw [← Finset.inter_union_distrib_left, union_expBlowupUSet_XYSet, expBlowupGround_def,
      Finset.inter_univ]
  · rintro ⟨A, B, ⟨⟨hA, hAc⟩, ⟨hB, hBc⟩⟩, rfl⟩
    rw [expBlowup_inter_left hA hB, expBlowup_inter_right hA hB]
    exact ⟨hAc, hBc⟩

/-- Explicit closed-set family of `(expBlowupBase k).closureSystem`: `∅`, `V`, all singletons `{v}`
(`v ∈ V`), and all mixed pairs `{u, v}` with `u ∈ U_k` and `v ∈ {x, y}`. -/
theorem expBlowupBase_closed_eq (k : ℕ) :
    (expBlowupBase k).closureSystem.closed =
      {∅, expBlowupGround k} ∪ (expBlowupGround k).image ({·}) ∪
        ((expBlowupUSet k ×ˢ expBlowupXYSet k).image fun p ↦ {p.1, p.2}) := by
  rw [expBlowupBase_closed_eq_insert_product]
  ext S; simp only [smallSetFamily, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro (rfl | ⟨A, B, ⟨rfl | ⟨u, hu, rfl⟩, rfl | ⟨w, hw, rfl⟩⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr rfl))
    · simp
    · rw [Finset.empty_union]; exact Or.inl (Or.inr ⟨w, Finset.mem_univ w, rfl⟩)
    · rw [Finset.union_empty]; exact Or.inl (Or.inr ⟨u, Finset.mem_univ u, rfl⟩)
    · refine Or.inr ⟨u, w, ⟨hu, hw⟩, ?_⟩; ext z; simp
  · rintro (((rfl | rfl) | ⟨v, -, rfl⟩) | ⟨u, w, ⟨hu, hw⟩, rfl⟩)
    · exact Or.inr ⟨∅, ∅, ⟨Or.inl rfl, Or.inl rfl⟩, Finset.empty_union ∅⟩
    · exact Or.inl rfl
    · have hv : v ∈ expBlowupUSet k ∪ expBlowupXYSet k := by
        rw [union_expBlowupUSet_XYSet]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvU | hvXY
      · exact Or.inr ⟨{v}, ∅, ⟨Or.inr ⟨v, hvU, rfl⟩, Or.inl rfl⟩, Finset.union_empty _⟩
      · exact Or.inr ⟨∅, {v}, ⟨Or.inl rfl, Or.inr ⟨v, hvXY, rfl⟩⟩, Finset.empty_union _⟩
    · refine Or.inr ⟨{u}, {w}, ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr ⟨w, hw, rfl⟩⟩, ?_⟩; ext z; simp

/-- For every `k : ℕ`, `(expBlowupBase k).closureSystem` has `3 * k + 4` closed sets. -/
theorem expBlowupBase_closed_card (k : ℕ) :
    (expBlowupBase k).closureSystem.closed.card = 3 * k + 4 := by
  let smallU := smallSetFamily (expBlowupUSet k)
  let smallXY := smallSetFamily (expBlowupXYSet k)
  rw [expBlowupBase_closed_eq_insert_product]
  have hnotMem : expBlowupGround k ∉ (smallU ×ˢ smallXY).image fun p ↦ p.1 ∪ p.2 := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨A, B⟩, hp, hEq⟩
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    rcases mem_smallSetFamily_iff.mp hA with ⟨hAsub, -⟩
    rcases mem_smallSetFamily_iff.mp hB with ⟨hBsub, hBcard⟩
    have hcap : B = expBlowupXYSet k := by
      have hc := congrArg (· ∩ expBlowupXYSet k) (show A ∪ B = expBlowupGround k from hEq)
      rwa [expBlowup_inter_right hAsub hBsub, expBlowupGround_def, Finset.univ_inter] at hc
    rw [hcap, expBlowupXYSet, Finset.card_pair (expBlowupX_ne_Y k)] at hBcard
    omega
  have hinj : Set.InjOn (fun p : Finset (Fin (k + 2)) × Finset (Fin (k + 2)) ↦ p.1 ∪ p.2)
      ((smallU ×ˢ smallXY : Finset _) : Set _) := by
    rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hA₁, hB₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hA₂, hB₂⟩
    have h₁A := (mem_smallSetFamily_iff.mp hA₁).1
    have h₁B := (mem_smallSetFamily_iff.mp hB₁).1
    have h₂A := (mem_smallSetFamily_iff.mp hA₂).1
    have h₂B := (mem_smallSetFamily_iff.mp hB₂).1
    have hc₁ := congrArg (· ∩ expBlowupUSet k) (show A₁ ∪ B₁ = A₂ ∪ B₂ from hEq)
    have hc₂ := congrArg (· ∩ expBlowupXYSet k) (show A₁ ∪ B₁ = A₂ ∪ B₂ from hEq)
    rw [expBlowup_inter_left h₁A h₁B, expBlowup_inter_left h₂A h₂B] at hc₁
    rw [expBlowup_inter_right h₁A h₁B, expBlowup_inter_right h₂A h₂B] at hc₂
    exact Prod.ext hc₁ hc₂
  have hcardU : smallU.card = k + 1 := by
    have hemp : (∅ : Finset (Fin (k + 2))) ∉ (expBlowupUSet k).image ({·}) := by simp
    rw [Finset.card_insert_of_notMem hemp,
      Finset.card_image_of_injective _ Finset.singleton_injective, expBlowupUSet,
      Finset.card_image_of_injective _ (expBlowupU_injective k), Finset.card_fin, Nat.add_comm]
  have hcardXY : smallXY.card = 3 := by
    have hemp : (∅ : Finset (Fin (k + 2))) ∉ (expBlowupXYSet k).image ({·}) := by simp
    rw [Finset.card_insert_of_notMem hemp,
      Finset.card_image_of_injective _ Finset.singleton_injective, expBlowupXYSet,
      Finset.card_pair (expBlowupX_ne_Y k)]
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj, Finset.card_product,
    hcardU, hcardXY]
  omega

end ExponentialBlowupExample

end ImplicationalBase

end Papers.arxiv_2202_05536
