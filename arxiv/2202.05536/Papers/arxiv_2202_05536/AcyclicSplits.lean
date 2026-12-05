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

public import Papers.arxiv_2202_05536.Splits

/-!
# Closure Systems with Acyclic Splits and Increasing Extensions

This module formalizes acyclic splits of implicational bases and closure systems, extensions of
closed sets with respect to a closed right factor, the bipartite-rule and order-ideal
characterizations of extensions, monotonicity of extension traces, hereditary preservation of
covering relations, the increasing-extension characterization theorem for closure systems with
acyclic splits, and the running example of Section 3.1 of Lhouari Nourine and Simon Vilmin,
*"Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged
in `arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Acyclic splits of implicational bases and closure systems**: `ImplicationalBase.IsAcyclicSplit`,
  `ImplicationalBase.HasAcyclicSplit`, `ImplicationalBase.IsAcyclicSplit.mem_bipartite_iff`,
  `ImplicationalBase.IsAcyclicSplit.right_mem_closureSystem`,
  `ImplicationalBase.IsAcyclicSplit.restrict_left_closureSystem_eq`,
  `ImplicationalBase.IsAcyclicSplit.restrict_right_closureSystem_eq`,
  `ClosureSystem.IsAcyclicSplit`, and `ClosureSystem.HasAcyclicSplit`.
- **Extensions and extension traces**: `ClosureSystem.extensions`, `ClosureSystem.extTrace`,
  `ClosureSystem.disjoint_extensions_of_ne`, `ClosureSystem.closed_eq_biUnion_extensions`,
  `ClosureSystem.self_mem_extensions_of_mem_ideal`, `ClosureSystem.empty_mem_extTrace_of_mem_ideal`,
  and `ClosureSystem.extTrace_self_eq_traceFilterClosureSystem`.
- **Characterization of extensions and acyclic splits**:
  `ImplicationalBase.IsAcyclicSplit.union_mem_extensions_iff`,
  `ImplicationalBase.IsAcyclicSplit.mem_extTrace_iff`,
  `ImplicationalBase.IsAcyclicSplit.extTrace_right_eq`,
  `ImplicationalBase.IsAcyclicSplit.union_mem_extensions_of_subset`,
  `ImplicationalBase.IsAcyclicSplit.extTrace_mono`,
  `ImplicationalBase.IsAcyclicSplit.covers_union_of_covers_right`,
  `ClosureSystem.IsAcyclicSplit.extTrace_mono`, `ClosureSystem.IsAcyclicSplit.closed_subset_prod`,
  `ClosureSystem.IsAcyclicSplit.covers_union_of_covers_right`,
  `ClosureSystem.acyclicSplitWitnessBase`, and `ClosureSystem.isAcyclicSplit_iff_extTrace_mono`.
- **Running example**: `runningGround`, `runningV₁`, `runningV₁_def`, `runningV₂`,
  `runningV₂_def`, `runningBase`, `runningBase_isAcyclic`, `runningBase_isAcyclicSplit`,
  `empty_notMem_runningBase_extensions_six`, `runningBase_extensions_six_ne`,
  `runningBase_extensions_six`, and `runningBase_extTrace_six`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- `sec:trad:acyclic` and `subsec:trad:acyc-split-cs` (lines 1763–1900):
  `ImplicationalBase.IsAcyclicSplit`, `ImplicationalBase.HasAcyclicSplit`,
  `ClosureSystem.IsAcyclicSplit`, `ClosureSystem.extensions`, `ClosureSystem.extTrace`,
  `ClosureSystem.closed_eq_biUnion_extensions`, and `ClosureSystem.extTrace_prod_eq`.
- `prop:trad:charac-ext`, `prop:trad:ideals`, `lem:trad:hereditary`, `cor:trad:prec-hered`, and
  `thm:trad:charac-acyclic-split` (lines 1902–2195):
  `ImplicationalBase.IsAcyclicSplit.union_mem_extensions_iff`,
  `ImplicationalBase.IsAcyclicSplit.extTrace_right_eq`,
  `ImplicationalBase.IsAcyclicSplit.union_mem_extensions_of_subset`,
  `ImplicationalBase.IsAcyclicSplit.extTrace_mono`,
  `ImplicationalBase.IsAcyclicSplit.covers_union_of_covers_right`,
  `ClosureSystem.IsAcyclicSplit.covers_union_of_covers_right`, and
  `ClosureSystem.isAcyclicSplit_iff_extTrace_mono`.
- Running example (lines 1773–1795 and 2197–2232): `runningGround`, `runningV₁`, `runningV₂`,
  `runningBase`, `runningBase_extensions_six`, `runningBase_extTrace_six`, and
  `runningBase_extensions_four_six`.

## Formalization Notes

- **Typo in the extensions of $\{6\}$ in the running example** (`arXiv:2202.05536v2`,
  `arxiv.tex`, line 2217): For $\mathcal{U} = \{1, 2, 3, 4, 5, 6\}$,
  $\mathcal{U}_1 = \{1, 2, 3\}$, $\mathcal{U}_2 = \{4, 5, 6\}$, and
  $\Sigma = \{12 \to 3, 13 \to 4, 23 \to 5, 2 \to 4, 1 \to 5, 5 \to 6, 4 \to 6\}$, line 2217
  writes *"For instance, the extensions of $6$ are $\emptyset$ and $36$."* Since any
  $C \in \mathrm{Ext}(C_2)$ satisfies $C \cap \mathcal{U}_2 = C_2$ while
  $\emptyset \cap \{4, 5, 6\} = \emptyset \neq \{6\}$, $\emptyset \notin \mathrm{Ext}(\{6\})$
  (whereas $\emptyset \in \mathrm{Ext}(\{6\}) : \mathcal{U}_1 = \{\emptyset, \{3\}\}$, and page 4 of
  `Figures/coeur.pdf` depicts $6$ and $36$ in the extension box of
  $6$). We prove `empty_notMem_runningBase_extensions_six`, `runningBase_extensions_six_ne`,
  `runningBase_extensions_six` (`Ext({6}) = {{6}, {3, 6}}`), and `runningBase_extTrace_six`
  (`Ext({6}) : V₁ = {∅, {3}}`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

namespace ImplicationalBase

section AcyclicSplitBase

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A split `(V₁, V₂)` of an implicational base `B` over `V` is acyclic if every bipartite
implication in `B.bipartite V₁ V₂` has its premise contained in `V₁`. -/
def IsAcyclicSplit (B : ImplicationalBase V) (V₁ V₂ : Finset α) : Prop :=
  B.IsSplit V₁ V₂ ∧ ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁

theorem isAcyclicSplit_def (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.IsAcyclicSplit V₁ V₂ =
      (B.IsSplit V₁ V₂ ∧ ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁) := rfl
theorem isAcyclicSplit_iff (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.IsAcyclicSplit V₁ V₂ ↔
      B.IsSplit V₁ V₂ ∧ ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁ := Iff.rfl

/-- Decidability of `B.IsAcyclicSplit V₁ V₂`. -/
instance instDecidableIsAcyclicSplit (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    Decidable (B.IsAcyclicSplit V₁ V₂) :=
  inferInstanceAs (Decidable (B.IsSplit V₁ V₂ ∧ ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ V₁))

lemma IsAcyclicSplit.isSplit {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) : B.IsSplit V₁ V₂ := h.1
lemma IsAcyclicSplit.isBipartition {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) : ClosureSystem.IsBipartition V V₁ V₂ := h.1.isBipartition
lemma IsAcyclicSplit.premise_subset_left {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) {r : Implication α} (hr : r ∈ B.bipartite V₁ V₂) :
    r.premise ⊆ V₁ := h.2 r hr

/-- An implicational base `B` has an acyclic split if it admits some acyclic split `(V₁, V₂)`. -/
def HasAcyclicSplit (B : ImplicationalBase V) : Prop := ∃ V₁ V₂, B.IsAcyclicSplit V₁ V₂

theorem hasAcyclicSplit_def (B : ImplicationalBase V) :
    B.HasAcyclicSplit = ∃ V₁ V₂, B.IsAcyclicSplit V₁ V₂ := rfl
theorem hasAcyclicSplit_iff (B : ImplicationalBase V) :
    B.HasAcyclicSplit ↔ ∃ V₁ V₂, B.IsAcyclicSplit V₁ V₂ := Iff.rfl
lemma HasAcyclicSplit.hasSplit {B : ImplicationalBase V} (h : B.HasAcyclicSplit) : B.HasSplit :=
  let ⟨V₁, V₂, hsplit⟩ := h; ⟨V₁, V₂, hsplit.isSplit⟩

/-- Finite-powerset characterization of `B.HasAcyclicSplit`. -/
theorem hasAcyclicSplit_iff_exists_powerset (B : ImplicationalBase V) :
    B.HasAcyclicSplit ↔ ∃ V₁ ∈ V.powerset, B.IsAcyclicSplit V₁ (V \ V₁) := by
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ⟨V₁, Finset.mem_powerset.mpr h.isBipartition.subset_left, ?_⟩,
    fun ⟨V₁, _, h⟩ ↦ ⟨V₁, V \ V₁, h⟩⟩
  have hdiff : V \ V₁ = V₂ := by
    rw [← h.isBipartition.union_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_left hx₁,
      fun hx₂ ↦ ⟨Or.inr hx₂, Finset.disjoint_right.mp h.isBipartition.disjoint hx₂⟩⟩
  rwa [hdiff]

/-- Decidability of `B.HasAcyclicSplit`. -/
instance instDecidableHasAcyclicSplit (B : ImplicationalBase V) : Decidable B.HasAcyclicSplit :=
  decidable_of_iff (∃ V₁ ∈ V.powerset, B.IsAcyclicSplit V₁ (V \ V₁))
    B.hasAcyclicSplit_iff_exists_powerset.symm

theorem IsSplit.isAcyclicSplit_of_bipartite_eq_empty {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hbip : B.bipartite V₁ V₂ = ∅) : B.IsAcyclicSplit V₁ V₂ :=
  ⟨h, fun _ hr ↦ False.elim (Finset.notMem_empty _ (hbip ▸ hr))⟩

theorem isAcyclicSplit_of_rules_eq_empty {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (hbip : ClosureSystem.IsBipartition V V₁ V₂) (hemp : B.rules = ∅) :
    B.IsAcyclicSplit V₁ V₂ :=
  (isSplit_of_rules_eq_empty hbip hemp).isAcyclicSplit_of_bipartite_eq_empty <|
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hr ↦
      Finset.notMem_empty _ (hemp ▸ B.bipartite_subset_rules V₁ V₂ hr)

/-- Inheritance of acyclic splits under restriction to any subset `X ⊆ V` meeting both `V₁` and
`V₂`. -/
theorem IsAcyclicSplit.restrict {B : ImplicationalBase V} {V₁ V₂ X : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hX : X ⊆ V)
    (h₁ : (X ∩ V₁).Nonempty) (h₂ : (X ∩ V₂).Nonempty) :
    (B.restrict X).IsAcyclicSplit (X ∩ V₁) (X ∩ V₂) := by
  refine ⟨h.isSplit.restrict hX h₁ h₂, fun r hr ↦ ?_⟩
  rcases mem_bipartite_iff.mp hr with ⟨hrX, hdir⟩
  rcases mem_restrict_rules_iff.mp hrX with ⟨hrB, hpX, -⟩
  have hrb : r ∈ B.bipartite V₁ V₂ := mem_bipartite_iff.mpr ⟨hrB, hdir.imp
    (fun ⟨hp, hc⟩ ↦ ⟨hp.trans Finset.inter_subset_right, Finset.inter_subset_right hc⟩)
    (fun ⟨hp, hc⟩ ↦ ⟨hp.trans Finset.inter_subset_right, Finset.inter_subset_right hc⟩)⟩
  exact Finset.subset_inter hpX (h.premise_subset_left hrb)

/-- In a standard base `B` with acyclic split `(V₁, V₂)`, every rule in `B.bipartite V₁ V₂` has
conclusion in `V₂`. -/
theorem IsAcyclicSplit.conclusion_mem_right {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) {r : Implication α}
    (hr : r ∈ B.bipartite V₁ V₂) : r.conclusion ∈ V₂ := by
  rcases mem_bipartite_iff.mp hr with ⟨hrB, ⟨_, hc₂⟩ | ⟨hp₂, _⟩⟩
  · exact hc₂
  · obtain ⟨x, hx⟩ := hstd r hrB
    exact False.elim (Finset.disjoint_left.mp h.isBipartition.disjoint
      (h.premise_subset_left hr hx) (hp₂ hx))

/-- In a standard base `B` with acyclic split `(V₁, V₂)`, the bipartite sub-family
`B.bipartite V₁ V₂` consists precisely of rules in `B` with premise in `V₁` and conclusion in
`V₂`. -/
theorem IsAcyclicSplit.mem_bipartite_iff {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) {r : Implication α} :
    r ∈ B.bipartite V₁ V₂ ↔ r ∈ B.rules ∧ r.premise ⊆ V₁ ∧ r.conclusion ∈ V₂ :=
  ⟨fun hr ↦ ⟨B.bipartite_subset_rules V₁ V₂ hr, h.premise_subset_left hr,
    h.conclusion_mem_right hstd hr⟩,
    fun ⟨hr, hp₁, hc₂⟩ ↦ ImplicationalBase.mem_bipartite_iff.mpr ⟨hr, Or.inl ⟨hp₁, hc₂⟩⟩⟩

theorem IsAcyclicSplit.restrict_right_closed_subset {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    (B.restrict V₂).closureSystem.closed ⊆ B.closureSystem.closed :=
  h.isSplit.restrict_right_closed_subset_of_bipartite_premise_subset_left hstd h.2

/-- For a standard base `B` with acyclic split `(V₁, V₂)`, `V₂ ∈ B.closureSystem`. -/
theorem IsAcyclicSplit.right_mem_closureSystem {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) : V₂ ∈ B.closureSystem :=
  h.isSplit.right_mem_closureSystem_of_bipartite_premise_subset_left hstd h.2

theorem IsAcyclicSplit.closure_inter_left_eq {B : ImplicationalBase V} {V₁ V₂ X₁ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hX₁ : X₁ ∈ (B.restrict V₁).closureSystem) : B.closureSystem.closure X₁ ∩ V₁ = X₁ :=
  h.isSplit.closure_inter_left_eq_of_bipartite_premise_subset_left hstd h.2 hX₁

theorem IsAcyclicSplit.trace_closed_eq {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    ClosureSystem.trace B.closureSystem.closed V₁ = (B.restrict V₁).closureSystem.closed ∧
      ClosureSystem.trace B.closureSystem.closed V₂ = (B.restrict V₂).closureSystem.closed :=
  h.isSplit.trace_closed_eq_of_bipartite_premise_subset_left hstd h.2

theorem IsAcyclicSplit.union_right_mem_closureSystem {B : ImplicationalBase V}
    {V₁ V₂ X₁ : Finset α} (h : B.IsAcyclicSplit V₁ V₂)
    (hX₁ : X₁ ∈ (B.restrict V₁).closureSystem) : X₁ ∪ V₂ ∈ B.closureSystem := by
  rcases mem_closureSystem_iff.mp hX₁ with ⟨hX₁V₁, hSat₁⟩; rw [mem_closureSystem_iff]
  refine ⟨h.isBipartition.union_eq ▸ Finset.union_subset_union hX₁V₁ Finset.Subset.rfl,
    fun r hr hp ↦ ?_⟩
  rcases Finset.mem_union.mp (h.isBipartition.union_eq ▸ (B.subset_ground r hr).2) with hc₁ | hc₂
  · have hp₁ : r.premise ⊆ V₁ := (h.isSplit.premise_subset_or hr).elim id fun hp₂ ↦
      h.premise_subset_left (ImplicationalBase.mem_bipartite_iff.mpr ⟨hr, Or.inr ⟨hp₂, hc₁⟩⟩)
    have hpX₁ : r.premise ⊆ X₁ := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_right
      fun ha₂ ↦ Finset.disjoint_left.mp h.isBipartition.disjoint (hp₁ ha) ha₂
    exact Finset.subset_union_left (hSat₁ r (mem_restrict_rules_iff.mpr ⟨hr, hp₁, hc₁⟩) hpX₁)
  · exact Finset.subset_union_right hc₂

/-- Identification of `(B.restrict V₁).closureSystem` with `↑V₂ : V₁` of `B.closureSystem`. -/
theorem IsAcyclicSplit.restrict_left_closureSystem_eq {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) :
    (B.restrict V₁).closureSystem =
      B.closureSystem.traceFilterClosureSystem h.isBipartition.union_eq.subset := by
  apply ClosureSystem.ext_mem; intro X₁; rw [ClosureSystem.mem_traceFilterClosureSystem_iff]
  refine ⟨fun hX₁ ↦ ⟨X₁ ∪ V₂, h.union_right_mem_closureSystem hX₁, Finset.subset_union_right, ?_⟩,
    fun ⟨Z, hZ, _, hEq⟩ ↦ hEq ▸ B.inter_mem_restrict_closureSystem hZ V₁⟩
  have hX₁V₁ := (mem_closureSystem_iff.mp hX₁).1
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_right fun hx₂ ↦
    Finset.disjoint_left.mp h.isBipartition.disjoint hx₁ hx₂, fun hx ↦ ⟨Or.inl hx, hX₁V₁ hx⟩⟩

/-- Identification of `(B.restrict V₂).closureSystem` with `↓V₂` of `B.closureSystem` for standard
`B`. -/
theorem IsAcyclicSplit.restrict_right_closureSystem_eq {B : ImplicationalBase V}
    {V₁ V₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    (B.restrict V₂).closureSystem =
      B.closureSystem.idealClosureSystem (h.right_mem_closureSystem hstd) := by
  apply ClosureSystem.ext_mem; intro X₂; rw [ClosureSystem.mem_idealClosureSystem_iff]
  exact ⟨fun hX₂ ↦ ⟨ClosureSystem.mem_closed_iff.mp (h.restrict_right_closed_subset hstd hX₂),
      (mem_closureSystem_iff.mp hX₂).1⟩, fun ⟨hX₂C, hX₂V₂⟩ ↦
      (Finset.inter_eq_left.mpr hX₂V₂) ▸ B.inter_mem_restrict_closureSystem hX₂C V₂⟩

end AcyclicSplitBase
end ImplicationalBase

namespace ClosureSystem

section ExtensionsAndAcyclicSplits

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A non-trivial bipartition `(V₁, V₂)` of `V` is an acyclic split of a closure system `C` over
`V` if `V₂ ∈ C` and `C` admits an implicational base with acyclic split `(V₁, V₂)`. -/
def IsAcyclicSplit (C : ClosureSystem V) (V₁ V₂ : Finset α) : Prop :=
  IsBipartition V V₁ V₂ ∧ V₂ ∈ C ∧
    ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclicSplit V₁ V₂

theorem isAcyclicSplit_def (C : ClosureSystem V) (V₁ V₂ : Finset α) :
    C.IsAcyclicSplit V₁ V₂ = (IsBipartition V V₁ V₂ ∧ V₂ ∈ C ∧
      ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclicSplit V₁ V₂) := rfl
theorem isAcyclicSplit_iff (C : ClosureSystem V) (V₁ V₂ : Finset α) :
    C.IsAcyclicSplit V₁ V₂ ↔ IsBipartition V V₁ V₂ ∧ V₂ ∈ C ∧
      ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclicSplit V₁ V₂ := Iff.rfl

lemma IsAcyclicSplit.isBipartition {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) : IsBipartition V V₁ V₂ := h.1
lemma IsAcyclicSplit.right_mem {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) : V₂ ∈ C := h.2.1
lemma IsAcyclicSplit.exists_base {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclicSplit V₁ V₂ := h.2.2

/-- A closure system `C` over `V` has an acyclic split if it admits some acyclic split
`(V₁, V₂)`. -/
def HasAcyclicSplit (C : ClosureSystem V) : Prop := ∃ V₁ V₂, C.IsAcyclicSplit V₁ V₂

theorem hasAcyclicSplit_def (C : ClosureSystem V) :
    C.HasAcyclicSplit = ∃ V₁ V₂, C.IsAcyclicSplit V₁ V₂ := rfl
theorem hasAcyclicSplit_iff (C : ClosureSystem V) :
    C.HasAcyclicSplit ↔ ∃ V₁ V₂, C.IsAcyclicSplit V₁ V₂ := Iff.rfl

/-- Finite-powerset characterization of `C.HasAcyclicSplit`. -/
theorem hasAcyclicSplit_iff_exists_powerset (C : ClosureSystem V) :
    C.HasAcyclicSplit ↔ ∃ V₁ ∈ V.powerset, C.IsAcyclicSplit V₁ (V \ V₁) := by
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ⟨V₁, Finset.mem_powerset.mpr h.isBipartition.subset_left, ?_⟩,
    fun ⟨V₁, _, h⟩ ↦ ⟨V₁, V \ V₁, h⟩⟩
  have hdiff : V \ V₁ = V₂ := by
    rw [← h.isBipartition.union_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_left hx₁,
      fun hx₂ ↦ ⟨Or.inr hx₂, Finset.disjoint_right.mp h.isBipartition.disjoint hx₂⟩⟩
  rwa [hdiff]

/-- Any implicational base `B` representing a closure system `C` with `∅ ∈ C` satisfies
`B.IsStandardBase`. -/
theorem isStandardBase_of_closureSystem_eq_of_empty_mem {C : ClosureSystem V}
    {B : ImplicationalBase V} (hBC : B.closureSystem = C) (hemp : ∅ ∈ C) :
    B.IsStandardBase :=
  ImplicationalBase.isStandardBase_iff_empty_mem_closureSystem.mpr (hBC.symm ▸ hemp)

/-- Any implicational base `B` representing a standard closure system `C` satisfies
`B.IsStandardBase`. -/
theorem IsStandard.isStandardBase_of_closureSystem_eq {C : ClosureSystem V} (hC : C.IsStandard)
    {B : ImplicationalBase V} (hBC : B.closureSystem = C) : B.IsStandardBase :=
  isStandardBase_of_closureSystem_eq_of_empty_mem hBC hC.empty_mem

/-- When `∅ ∈ C`, any acyclic split `(V₁, V₂)` of `C` is witnessed by a standard implicational
base. -/
theorem IsAcyclicSplit.exists_standardBase_of_empty_mem {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) (hemp : ∅ ∈ C) :
    ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsStandardBase ∧ B.IsAcyclicSplit V₁ V₂ :=
  let ⟨B, hBC, hsplit⟩ := h.exists_base
  ⟨B, hBC, isStandardBase_of_closureSystem_eq_of_empty_mem hBC hemp, hsplit⟩

/-- When `C` is standard, any acyclic split `(V₁, V₂)` of `C` is witnessed by a standard
implicational base. -/
theorem IsAcyclicSplit.exists_standardBase {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) (hC : C.IsStandard) :
    ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsStandardBase ∧ B.IsAcyclicSplit V₁ V₂ :=
  h.exists_standardBase_of_empty_mem hC.empty_mem

/-- The family `Ext(C₂)` of extensions of `C₂` with respect to `V₂` in `C`: all closed sets
`X ∈ C` satisfying `X ∩ V₂ = C₂`. -/
def extensions (C : ClosureSystem V) (V₂ C₂ : Finset α) : Finset (Finset α) :=
  C.closed.filter fun X ↦ X ∩ V₂ = C₂

theorem extensions_def (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    C.extensions V₂ C₂ = C.closed.filter fun X ↦ X ∩ V₂ = C₂ := rfl
@[simp, grind =] theorem mem_extensions_iff {C : ClosureSystem V} {V₂ C₂ X : Finset α} :
    X ∈ C.extensions V₂ C₂ ↔ X ∈ C ∧ X ∩ V₂ = C₂ := by
  rw [extensions_def, Finset.mem_filter, mem_closed_iff]
lemma extensions_subset_closed (C : ClosureSystem V) (V₂ C₂ : Finset α) :
    C.extensions V₂ C₂ ⊆ C.closed := Finset.filter_subset _ _
lemma subset_of_mem_extensions {C : ClosureSystem V} {V₂ C₂ X : Finset α}
    (hX : X ∈ C.extensions V₂ C₂) : C₂ ⊆ X :=
  (mem_extensions_iff.mp hX).2 ▸ Finset.inter_subset_left
lemma right_subset_of_mem_extensions {C : ClosureSystem V} {V₂ C₂ X : Finset α}
    (hX : X ∈ C.extensions V₂ C₂) : C₂ ⊆ V₂ :=
  (mem_extensions_iff.mp hX).2 ▸ Finset.inter_subset_right

/-- The trace `Ext(C₂) : V₁` of the extension family `C.extensions V₂ C₂` on `V₁`. -/
def extTrace (C : ClosureSystem V) (V₁ V₂ C₂ : Finset α) : Finset (Finset α) :=
  trace (C.extensions V₂ C₂) V₁

theorem extTrace_def (C : ClosureSystem V) (V₁ V₂ C₂ : Finset α) :
    C.extTrace V₁ V₂ C₂ = trace (C.extensions V₂ C₂) V₁ := rfl
@[simp, grind =] theorem mem_extTrace_iff {C : ClosureSystem V} {V₁ V₂ C₂ X₁ : Finset α} :
    X₁ ∈ C.extTrace V₁ V₂ C₂ ↔ ∃ X ∈ C.extensions V₂ C₂, X ∩ V₁ = X₁ := mem_trace_iff
lemma subset_left_of_mem_extTrace {C : ClosureSystem V} {V₁ V₂ C₂ X₁ : Finset α}
    (hX₁ : X₁ ∈ C.extTrace V₁ V₂ C₂) : X₁ ⊆ V₁ := by
  rcases mem_extTrace_iff.mp hX₁ with ⟨_, -, rfl⟩; exact Finset.inter_subset_right

/-- When `V₂ ∈ C`, intersecting any closed set `X ∈ C` with `V₂` yields an element of
`C.ideal V₂`. -/
theorem inter_mem_ideal_of_mem {C : ClosureSystem V} {V₂ X : Finset α}
    (hV₂ : V₂ ∈ C) (hX : X ∈ C) : X ∩ V₂ ∈ C.ideal V₂ :=
  C.mem_ideal_iff.mpr ⟨C.inter_mem_of_mem hX hV₂, Finset.inter_subset_right⟩

/-- Distinct subsets `C₂ ≠ C₂'` have disjoint extension families `C.extensions V₂ C₂` and
`C.extensions V₂ C₂'`. -/
theorem disjoint_extensions_of_ne (C : ClosureSystem V) (V₂ : Finset α) {C₂ C₂' : Finset α}
    (hne : C₂ ≠ C₂') : Disjoint (C.extensions V₂ C₂) (C.extensions V₂ C₂') :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_extensions_iff.mp h₁).2.symm.trans (mem_extensions_iff.mp h₂).2)

theorem pairwiseDisjoint_extensions (C : ClosureSystem V) (V₂ : Finset α)
    (S : Set (Finset α)) : S.PairwiseDisjoint (C.extensions V₂) :=
  fun _ _ _ _ hne ↦ C.disjoint_extensions_of_ne V₂ hne

/-- When `V₂ ∈ C`, `C.closed` partitions into the disjoint union of `C.extensions V₂ C₂` over
`C₂ ∈ C.ideal V₂`. -/
theorem closed_eq_biUnion_extensions {C : ClosureSystem V} {V₂ : Finset α} (hV₂ : V₂ ∈ C) :
    C.closed = (C.ideal V₂).biUnion (C.extensions V₂) := by
  ext X; rw [Finset.mem_biUnion, mem_closed_iff]
  exact ⟨fun hX ↦ ⟨X ∩ V₂, C.inter_mem_ideal_of_mem hV₂ hX, mem_extensions_iff.mpr ⟨hX, rfl⟩⟩,
    fun ⟨_, _, hX⟩ ↦ (mem_extensions_iff.mp hX).1⟩

/-- Every `C₂ ∈ C.ideal V₂` belongs to its own extension family `C.extensions V₂ C₂`. -/
theorem self_mem_extensions_of_mem_ideal {C : ClosureSystem V} {V₂ C₂ : Finset α}
    (hC₂ : C₂ ∈ C.ideal V₂) : C₂ ∈ C.extensions V₂ C₂ := by
  rcases C.mem_ideal_iff.mp hC₂ with ⟨hC₂C, hC₂V₂⟩
  exact mem_extensions_iff.mpr ⟨hC₂C, Finset.inter_eq_left.mpr hC₂V₂⟩

/-- For every `C₂ ∈ C.ideal V₂`, `C.extensions V₂ C₂` is non-empty. -/
theorem extensions_nonempty_of_mem_ideal {C : ClosureSystem V} {V₂ C₂ : Finset α}
    (hC₂ : C₂ ∈ C.ideal V₂) : (C.extensions V₂ C₂).Nonempty :=
  ⟨C₂, C.self_mem_extensions_of_mem_ideal hC₂⟩

/-- When `Disjoint V₁ V₂` and `C₂ ∈ C.ideal V₂`, the empty set belongs to `C.extTrace V₁ V₂ C₂`. -/
theorem empty_mem_extTrace_of_mem_ideal {C : ClosureSystem V} {V₁ V₂ C₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ∈ C.ideal V₂) : ∅ ∈ C.extTrace V₁ V₂ C₂ :=
  mem_extTrace_iff.mpr ⟨C₂, C.self_mem_extensions_of_mem_ideal hC₂,
    Finset.disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left (C.mem_ideal_iff.mp hC₂).2 hdisj.symm)⟩

theorem extTrace_nonempty_of_mem_ideal {C : ClosureSystem V} {V₁ V₂ C₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ∈ C.ideal V₂) : (C.extTrace V₁ V₂ C₂).Nonempty :=
  ⟨∅, C.empty_mem_extTrace_of_mem_ideal hdisj hC₂⟩

/-- The extensions of `V₂` itself with respect to `V₂` coincide with the principal filter
`C.filter V₂`. -/
@[simp, grind =] theorem extensions_self_eq_filter (C : ClosureSystem V) (V₂ : Finset α) :
    C.extensions V₂ V₂ = C.filter V₂ := by
  ext X; rw [mem_extensions_iff, mem_filter_iff, Finset.inter_eq_right]

/-- The trace `Ext(V₂) : V₁` equals `(C.traceFilterClosureSystem hsub).closed` (`↑V₂ : V₁`). -/
theorem extTrace_self_eq_traceFilterClosureSystem (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hsub : V₁ ∪ V₂ ⊆ V) :
    C.extTrace V₁ V₂ V₂ = (C.traceFilterClosureSystem hsub).closed := by
  rw [extTrace_def, extensions_self_eq_filter, traceFilterClosureSystem_def]

private lemma union_inter_left {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₁ = A₁ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_right fun hx₂ ↦
    Finset.disjoint_left.mp hdisj hx₁ (hA₂ hx₂), fun hx ↦ ⟨Or.inl hx, hA₁ hx⟩⟩

private lemma union_inter_right {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₂ = A₂ := by
  rw [Finset.union_comm]; exact union_inter_left hdisj.symm hA₂ hA₁

/-- For disjoint `V₁, V₂` with `X₁ ⊆ V₁` and `C₂ ⊆ V₂`, `X₁ ∪ C₂ ∈ C.extensions V₂ C₂` iff
`X₁ ∪ C₂ ∈ C`. -/
theorem union_mem_extensions_iff_mem {C : ClosureSystem V} {V₁ V₂ X₁ C₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hX₁ : X₁ ⊆ V₁) (hC₂ : C₂ ⊆ V₂) :
    X₁ ∪ C₂ ∈ C.extensions V₂ C₂ ↔ X₁ ∪ C₂ ∈ C := by
  rw [mem_extensions_iff, union_inter_right hdisj hX₁ hC₂, and_iff_left rfl]

/-- When `V₁ ∪ V₂ = V`, every `X ∈ C.extensions V₂ C₂` decomposes as `(X ∩ V₁) ∪ C₂`. -/
theorem eq_inter_union_of_mem_extensions {C : ClosureSystem V} {V₁ V₂ C₂ X : Finset α}
    (hU : V₁ ∪ V₂ = V) (hX : X ∈ C.extensions V₂ C₂) : X = (X ∩ V₁) ∪ C₂ := by
  rcases mem_extensions_iff.mp hX with ⟨hXC, hXV₂⟩
  rw [← hXV₂, ← Finset.inter_union_distrib_left, hU,
    Finset.inter_eq_left.mpr (C.subset_ground_of_mem hXC)]

/-- When `V₁ ∪ V₂ = V`, `Disjoint V₁ V₂`, and `C₂ ⊆ V₂`, `X₁ ∈ C.extTrace V₁ V₂ C₂` iff
`X₁ ⊆ V₁` and `X₁ ∪ C₂ ∈ C`. -/
theorem mem_extTrace_iff_subset_and_union_mem {C : ClosureSystem V} {V₁ V₂ C₂ X₁ : Finset α}
    (hU : V₁ ∪ V₂ = V) (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ⊆ V₂) :
    X₁ ∈ C.extTrace V₁ V₂ C₂ ↔ X₁ ⊆ V₁ ∧ X₁ ∪ C₂ ∈ C := by
  rw [mem_extTrace_iff]
  refine ⟨fun ⟨X, hX, hEq⟩ ↦ ⟨hEq ▸ Finset.inter_subset_right, ?_⟩, fun ⟨hX₁, hUC⟩ ↦
    ⟨X₁ ∪ C₂, (C.union_mem_extensions_iff_mem hdisj hX₁ hC₂).mpr hUC,
      union_inter_left hdisj hX₁ hC₂⟩⟩
  have hdecomp := C.eq_inter_union_of_mem_extensions hU hX
  rw [hEq] at hdecomp; exact hdecomp ▸ (mem_extensions_iff.mp hX).1

/-- When `V₁ ∪ V₂ = V` and `Disjoint V₁ V₂`, membership in `C.traceFilterClosureSystem` is
equivalent to `X₁ ⊆ V₁ ∧ X₁ ∪ V₂ ∈ C`. -/
theorem mem_traceFilterClosureSystem_iff_subset_and_union_mem {C : ClosureSystem V}
    {V₁ V₂ X₁ : Finset α} (hU : V₁ ∪ V₂ = V) (hdisj : Disjoint V₁ V₂) :
    X₁ ∈ C.traceFilterClosureSystem hU.subset ↔ X₁ ⊆ V₁ ∧ X₁ ∪ V₂ ∈ C := by
  rw [← mem_closed_iff, ← C.extTrace_self_eq_traceFilterClosureSystem hU.subset,
    C.mem_extTrace_iff_subset_and_union_mem hU hdisj Finset.Subset.rfl]

/-- In a direct product `C₁.prod hdisj C₂`, the extension trace of every `X₂ ∈ C₂` on `V₁` equals
`C₁.closed`. -/
theorem extTrace_prod_eq {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) {X₂ : Finset α} (hX₂ : X₂ ∈ C₂) :
    (C₁.prod hdisj C₂).extTrace V₁ V₂ X₂ = C₁.closed := by
  have hX₂V₂ := C₂.subset_ground_of_mem hX₂
  ext X₁; rw [mem_extTrace_iff_subset_and_union_mem rfl hdisj hX₂V₂, mem_closed_iff]
  exact ⟨fun ⟨hX₁, hmem⟩ ↦ ((union_mem_prod_iff hX₁ hX₂V₂).mp hmem).1,
    fun hX₁ ↦ ⟨C₁.subset_ground_of_mem hX₁,
      (union_mem_prod_iff (C₁.subset_ground_of_mem hX₁) hX₂V₂).mpr ⟨hX₁, hX₂⟩⟩⟩

end ExtensionsAndAcyclicSplits

end ClosureSystem

namespace ImplicationalBase

section ExtensionCharacterization

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Every standard implicational base `B` with acyclic split `(V₁, V₂)` induces an acyclic split
of `B.closureSystem`. -/
theorem IsAcyclicSplit.closureSystem_isAcyclicSplit {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    B.closureSystem.IsAcyclicSplit V₁ V₂ :=
  ⟨h.isBipartition, h.right_mem_closureSystem hstd, B, rfl, h⟩

/-- When a split `(V₁, V₂)` of `B` has `B.bipartite V₁ V₂ = ∅`, every `C₂` in
`(B.restrict V₂).closureSystem` has extension trace `(B.restrict V₁).closureSystem.closed`. -/
theorem IsSplit.extTrace_eq_of_bipartite_eq_empty {B : ImplicationalBase V} {V₁ V₂ C₂ : Finset α}
    (h : B.IsSplit V₁ V₂) (hbip : B.bipartite V₁ V₂ = ∅)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    B.closureSystem.extTrace V₁ V₂ C₂ = (B.restrict V₁).closureSystem.closed := by
  have hprod := ClosureSystem.extTrace_prod_eq h.isBipartition.disjoint
    (B.restrict V₁).closureSystem (B.restrict V₂).closureSystem hC₂
  simp only [ClosureSystem.extTrace_def, ClosureSystem.extensions_def] at hprod ⊢
  rwa [h.closed_eq_prod_of_bipartite_eq_empty hbip]

/-- For a standard base `B` with acyclic split `(V₁, V₂)`, `B.closureSystem.closed` is the union of
`B.closureSystem.extensions V₂ C₂` over `C₂ ∈ (B.restrict V₂).closureSystem`. -/
theorem IsAcyclicSplit.closed_eq_biUnion_extensions {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase) :
    B.closureSystem.closed =
      (B.restrict V₂).closureSystem.closed.biUnion (B.closureSystem.extensions V₂) := by
  rw [h.restrict_right_closureSystem_eq hstd, ClosureSystem.idealClosureSystem_def,
    B.closureSystem.closed_eq_biUnion_extensions (h.right_mem_closureSystem hstd)]

/-- Characterization of extensions under an acyclic split of a standard implicational base `B`: for
`C₂ ∈ (B.restrict V₂).closureSystem` and `C₁ ⊆ V₁`, `C₁ ∪ C₂` is an extension of `C₂` if and only
if `C₁ ∈ (B.restrict V₁).closureSystem` and every `r ∈ B.bipartite V₁ V₂` with `r.premise ⊆ C₁`
has `r.conclusion ∈ C₂`. -/
theorem IsAcyclicSplit.union_mem_extensions_iff {B : ImplicationalBase V}
    {V₁ V₂ C₁ C₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) (hC₁ : C₁ ⊆ V₁) :
    C₁ ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂ ↔
      C₁ ∈ (B.restrict V₁).closureSystem ∧
        ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ C₁ → r.conclusion ∈ C₂ := by
  have hdisj := h.isBipartition.disjoint
  have hC₂V₂ := (mem_closureSystem_iff.mp hC₂).1
  rw [B.closureSystem.union_mem_extensions_iff_mem hdisj hC₁ hC₂V₂]
  have hL : (C₁ ∪ C₂) ∩ V₁ = C₁ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hx₁⟩ ↦ hx.resolve_right fun hx₂ ↦
      Finset.disjoint_left.mp hdisj hx₁ (hC₂V₂ hx₂), fun hx ↦ ⟨Or.inl hx, hC₁ hx⟩⟩
  refine ⟨fun hUC ↦ ⟨hL ▸ B.inter_mem_restrict_closureSystem hUC V₁, fun r hr hp ↦ ?_⟩,
    fun ⟨hC₁M, hbip⟩ ↦ ?_⟩
  · have hc : r.conclusion ∈ C₁ ∪ C₂ := (mem_closureSystem_iff.mp hUC).2 r
      (B.bipartite_subset_rules V₁ V₂ hr) (hp.trans Finset.subset_union_left)
    exact (Finset.mem_union.mp hc).resolve_left fun hc₁ ↦
      Finset.disjoint_left.mp hdisj (hC₁ hc₁) (h.conclusion_mem_right hstd hr)
  · rw [mem_closureSystem_iff]
    refine ⟨h.isBipartition.union_eq ▸ Finset.union_subset_union hC₁ hC₂V₂, fun r hr hp ↦ ?_⟩
    rw [h.isSplit.rules_eq_union, Finset.mem_union, Finset.mem_union] at hr
    rcases hr with (hr₁ | hr₂) | hrb
    · have hp₁ : r.premise ⊆ C₁ := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_right
        fun ha₂ ↦ Finset.disjoint_left.mp hdisj ((mem_restrict_rules_iff.mp hr₁).2.1 ha) (hC₂V₂ ha₂)
      exact Finset.subset_union_left ((mem_closureSystem_iff.mp hC₁M).2 r hr₁ hp₁)
    · have hp₂ : r.premise ⊆ C₂ := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_left
        fun ha₁ ↦ Finset.disjoint_left.mp hdisj (hC₁ ha₁) ((mem_restrict_rules_iff.mp hr₂).2.1 ha)
      exact Finset.subset_union_right ((mem_closureSystem_iff.mp hC₂).2 r hr₂ hp₂)
    · have hp₁ : r.premise ⊆ C₁ := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_right
        fun ha₂ ↦ Finset.disjoint_left.mp hdisj (h.premise_subset_left hrb ha) (hC₂V₂ ha₂)
      exact Finset.subset_union_right (hbip r hrb hp₁)

/-- Trace form of the extension characterization: for `C₂ ∈ (B.restrict V₂).closureSystem`,
`C₁ ∈ B.closureSystem.extTrace V₁ V₂ C₂` iff `C₁ ∈ (B.restrict V₁).closureSystem` and every
`r ∈ B.bipartite V₁ V₂` with `r.premise ⊆ C₁` has `r.conclusion ∈ C₂`. -/
theorem IsAcyclicSplit.mem_extTrace_iff {B : ImplicationalBase V} {V₁ V₂ C₁ C₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) :
    C₁ ∈ B.closureSystem.extTrace V₁ V₂ C₂ ↔
      C₁ ∈ (B.restrict V₁).closureSystem ∧
        ∀ r ∈ B.bipartite V₁ V₂, r.premise ⊆ C₁ → r.conclusion ∈ C₂ := by
  have hC₂V₂ := (mem_closureSystem_iff.mp hC₂).1
  rw [B.closureSystem.mem_extTrace_iff_subset_and_union_mem h.isBipartition.union_eq
    h.isBipartition.disjoint hC₂V₂]
  refine ⟨fun ⟨hC₁, hUC⟩ ↦ (h.union_mem_extensions_iff hstd hC₂ hC₁).mp
    ((B.closureSystem.union_mem_extensions_iff_mem h.isBipartition.disjoint hC₁ hC₂V₂).mpr hUC),
    fun ⟨hC₁M, hbip⟩ ↦ ?_⟩
  have hC₁ := (mem_closureSystem_iff.mp hC₁M).1
  exact ⟨hC₁, (B.closureSystem.union_mem_extensions_iff_mem h.isBipartition.disjoint hC₁ hC₂V₂).mp
    ((h.union_mem_extensions_iff hstd hC₂ hC₁).mpr ⟨hC₁M, hbip⟩)⟩

/-- For any acyclic split `(V₁, V₂)` of `B`, the extension trace `Ext(V₂) : V₁` coincides with
`(B.restrict V₁).closureSystem.closed`. -/
theorem IsAcyclicSplit.extTrace_right_eq {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) :
    B.closureSystem.extTrace V₁ V₂ V₂ = (B.restrict V₁).closureSystem.closed := by
  rw [B.closureSystem.extTrace_self_eq_traceFilterClosureSystem h.isBipartition.union_eq.subset,
    h.restrict_left_closureSystem_eq]

/-- Order-ideal property of extensions for an implicational base with acyclic split: if
`C₁ ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂` and `C₁' ∈ (B.restrict V₁).closureSystem` satisfies
`C₁' ⊆ C₁`, then `C₁' ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂`. -/
theorem IsAcyclicSplit.union_mem_extensions_of_subset {B : ImplicationalBase V}
    {V₁ V₂ C₁ C₁' C₂ : Finset α} (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₁ : C₁ ∈ (B.restrict V₁).closureSystem) (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem)
    (hext : C₁ ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂)
    (hC₁' : C₁' ∈ (B.restrict V₁).closureSystem) (hsub : C₁' ⊆ C₁) :
    C₁' ∪ C₂ ∈ B.closureSystem.extensions V₂ C₂ := by
  have hbip := ((h.union_mem_extensions_iff hstd hC₂ (mem_closureSystem_iff.mp hC₁).1).mp hext).2
  exact (h.union_mem_extensions_iff hstd hC₂ (mem_closureSystem_iff.mp hC₁').1).mpr
    ⟨hC₁', fun r hr hp ↦ hbip r hr (hp.trans hsub)⟩

/-- Monotonicity of extension traces (`Ext(C₂) : V₁ ⊆ Ext(C₂') : V₁` for `C₂ ⊆ C₂'`) for a
standard implicational base `B` with acyclic split `(V₁, V₂)`. -/
theorem IsAcyclicSplit.extTrace_mono {B : ImplicationalBase V} {V₁ V₂ C₂ C₂' : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hC₂ : C₂ ∈ (B.restrict V₂).closureSystem) (hC₂' : C₂' ∈ (B.restrict V₂).closureSystem)
    (hsub : C₂ ⊆ C₂') :
    B.closureSystem.extTrace V₁ V₂ C₂ ⊆ B.closureSystem.extTrace V₁ V₂ C₂' := fun _ hX₁ ↦ by
  rcases (h.mem_extTrace_iff hstd hC₂).mp hX₁ with ⟨hX₁M, hbip⟩
  exact (h.mem_extTrace_iff hstd hC₂').mpr ⟨hX₁M, fun r hr hp ↦ hsub (hbip r hr hp)⟩

end ExtensionCharacterization

end ImplicationalBase

namespace ClosureSystem

section ClosureSystemPropertiesAndCharacterization

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Downward-closure (ideal property) of `C.extTrace V₁ V₂ C₂` in `C.traceFilterClosureSystem`:
whenever `V₁ ∪ V₂ = V`, `Disjoint V₁ V₂`, and `C₂ ⊆ V₂`, if `X₁ ∈ C.extTrace V₁ V₂ C₂` and
`X₁' ∈ C.traceFilterClosureSystem hU.subset` satisfies `X₁' ⊆ X₁`, then
`X₁' ∈ C.extTrace V₁ V₂ C₂`. -/
theorem mem_extTrace_of_subset {C : ClosureSystem V} {V₁ V₂ C₂ X₁ X₁' : Finset α}
    (hU : V₁ ∪ V₂ = V) (hdisj : Disjoint V₁ V₂) (hC₂ : C₂ ⊆ V₂)
    (hX₁ : X₁ ∈ C.extTrace V₁ V₂ C₂)
    (hX₁' : X₁' ∈ C.traceFilterClosureSystem hU.subset) (hsub : X₁' ⊆ X₁) :
    X₁' ∈ C.extTrace V₁ V₂ C₂ := by
  rcases (C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂).mp hX₁ with ⟨hX₁V₁, hUC⟩
  rcases (C.mem_traceFilterClosureSystem_iff_subset_and_union_mem hU hdisj).mp hX₁' with
    ⟨hX₁'V₁, hU'C⟩
  refine (C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂).mpr ⟨hX₁'V₁, ?_⟩
  have hinter : (X₁' ∪ V₂) ∩ (X₁ ∪ C₂) = X₁' ∪ C₂ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, Or.inl (hsub hx)⟩)
      fun hx ↦ ⟨Or.inr (hC₂ hx), Or.inr hx⟩⟩
    rintro ⟨hx₁' | hxV₂, hx₁ | hxC₂⟩
    · exact Or.inl hx₁'
    · exact False.elim (Finset.disjoint_left.mp hdisj (hX₁'V₁ hx₁') (hC₂ hxC₂))
    · exact False.elim (Finset.disjoint_left.mp hdisj (hX₁V₁ hx₁) hxV₂)
    · exact Or.inr hxC₂
  exact hinter ▸ C.inter_mem_of_mem hU'C hUC

/-- Monotonicity of extension traces for any closure system `C` with acyclic split `(V₁, V₂)`: for
`C₂, C₂' ∈ C.ideal V₂` with `C₂ ⊆ C₂'`, `C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂'`. -/
theorem IsAcyclicSplit.extTrace_mono {C : ClosureSystem V} {V₁ V₂ C₂ C₂' : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) (hC₂ : C₂ ∈ C.ideal V₂) (hC₂' : C₂' ∈ C.ideal V₂)
    (hsub : C₂ ⊆ C₂') : C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂' := by
  rcases h.exists_base with ⟨B, rfl, hB⟩
  have hU := hB.isBipartition.union_eq
  have hdisj := hB.isBipartition.disjoint
  rcases B.closureSystem.mem_ideal_iff.mp hC₂ with ⟨_, hC₂V₂⟩
  rcases B.closureSystem.mem_ideal_iff.mp hC₂' with ⟨hC₂'C, hC₂'V₂⟩
  intro X₁ hX₁
  rcases (B.closureSystem.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂V₂).mp hX₁ with
    ⟨hX₁V₁, hUC⟩
  refine (B.closureSystem.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂'V₂).mpr ⟨hX₁V₁, ?_⟩
  rw [ImplicationalBase.mem_closureSystem_iff]
  refine ⟨hU ▸ Finset.union_subset_union hX₁V₁ hC₂'V₂, fun r hr hp ↦ ?_⟩
  have hp_left : r.premise ⊆ V₁ → r.conclusion ∈ X₁ ∪ C₂' := fun hp₁ ↦ by
    have hpX₁ : r.premise ⊆ X₁ := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_right
      fun ha₂ ↦ Finset.disjoint_left.mp hdisj (hp₁ ha) (hC₂'V₂ ha₂)
    exact Finset.union_subset_union Finset.Subset.rfl hsub
      ((ImplicationalBase.mem_closureSystem_iff.mp hUC).2 r hr
        (hpX₁.trans Finset.subset_union_left))
  rcases hB.isSplit.premise_subset_or hr with hp₁ | hp₂
  · exact hp_left hp₁
  · rcases Finset.mem_union.mp (hU ▸ (B.subset_ground r hr).2) with hc₁ | hc₂
    · exact hp_left (hB.premise_subset_left
        (ImplicationalBase.mem_bipartite_iff.mpr ⟨hr, Or.inr ⟨hp₂, hc₁⟩⟩))
    · have hpC₂' : r.premise ⊆ C₂' := fun a ha ↦ (Finset.mem_union.mp (hp ha)).resolve_left
        fun ha₁ ↦ Finset.disjoint_left.mp hdisj (hX₁V₁ ha₁) (hp₂ ha)
      exact Finset.subset_union_right
        ((ImplicationalBase.mem_closureSystem_iff.mp hC₂'C).2 r hr hpC₂')

/-- Every extension trace of `C₂ ∈ C.ideal V₂` under an acyclic split `(V₁, V₂)` is contained in
`(C.traceFilterClosureSystem h.isBipartition.union_eq.subset).closed`. -/
theorem IsAcyclicSplit.extTrace_subset_traceFilterClosureSystem {C : ClosureSystem V}
    {V₁ V₂ C₂ : Finset α} (h : C.IsAcyclicSplit V₁ V₂) (hC₂ : C₂ ∈ C.ideal V₂) :
    C.extTrace V₁ V₂ C₂ ⊆
      (C.traceFilterClosureSystem h.isBipartition.union_eq.subset).closed := by
  rw [← C.extTrace_self_eq_traceFilterClosureSystem h.isBipartition.union_eq.subset]
  exact h.extTrace_mono hC₂ (C.mem_ideal_iff.mpr ⟨h.right_mem, Finset.Subset.rfl⟩)
    (C.mem_ideal_iff.mp hC₂).2

private lemma closed_subset_prod_of_extTrace_mono {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C)
    (hmono : ∀ C₂ ∈ C.ideal V₂, ∀ C₂' ∈ C.ideal V₂, C₂ ⊆ C₂' →
      C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂') :
    C.closed ⊆
      ((C.traceFilterClosureSystem hbip.union_eq.subset).prod hbip.disjoint
        (C.idealClosureSystem hV₂)).closed := by
  intro X hX; rw [mem_closed_iff] at hX ⊢
  rw [mem_prod_iff]
  have hXV₂ : X ∩ V₂ ∈ C.ideal V₂ := C.inter_mem_ideal_of_mem hV₂ hX
  have hXV₁ : X ∩ V₁ ∈ C.extTrace V₁ V₂ (X ∩ V₂) :=
    mem_extTrace_iff.mpr ⟨X, mem_extensions_iff.mpr ⟨hX, rfl⟩, rfl⟩
  have hsub := hmono (X ∩ V₂) hXV₂ V₂ (C.mem_ideal_iff.mpr ⟨hV₂, Finset.Subset.rfl⟩)
    Finset.inter_subset_right hXV₁
  rw [C.extTrace_self_eq_traceFilterClosureSystem hbip.union_eq.subset, mem_closed_iff] at hsub
  exact ⟨hbip.union_eq ▸ C.subset_ground_of_mem hX, hsub, (C.mem_idealClosureSystem_iff hV₂).mpr
    (C.mem_ideal_iff.mp hXV₂)⟩

/-- Any closure system `C` with acyclic split `(V₁, V₂)` embeds into the direct product of
`C.traceFilterClosureSystem` (`↑V₂ : V₁`) and `C.idealClosureSystem` (`↓V₂`). -/
theorem IsAcyclicSplit.closed_subset_prod {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) :
    C.closed ⊆
      ((C.traceFilterClosureSystem h.isBipartition.union_eq.subset).prod h.isBipartition.disjoint
        (C.idealClosureSystem h.right_mem)).closed :=
  closed_subset_prod_of_extTrace_mono h.isBipartition h.right_mem
    fun _ h₁ _ h₂ hsub ↦ h.extTrace_mono h₁ h₂ hsub

/-- Projections of any `X ∈ C` into `↑V₂ : V₁` and `↓V₂` under an acyclic split `(V₁, V₂)`. -/
theorem IsAcyclicSplit.inter_mem_subsystems {C : ClosureSystem V} {V₁ V₂ X : Finset α}
    (h : C.IsAcyclicSplit V₁ V₂) (hX : X ∈ C) :
    X ∩ V₁ ∈ C.traceFilterClosureSystem h.isBipartition.union_eq.subset ∧
      X ∩ V₂ ∈ C.idealClosureSystem h.right_mem :=
  (mem_prod_iff.mp (mem_closed_iff.mp (h.closed_subset_prod hX))).2

/-- Hereditary preservation of covering relations under acyclic splits of closure systems: if
`C₂ ≺ C₂'` in `C.idealClosureSystem h.right_mem` and `C₁ ∈ C.traceFilterClosureSystem` satisfies
`C₁ ∪ C₂ ∈ C`, then `C₁ ∪ C₂' ∈ C` and `C₁ ∪ C₂ ≺ C₁ ∪ C₂'` in `C`. -/
theorem IsAcyclicSplit.covers_union_of_covers_right {C : ClosureSystem V}
    {V₁ V₂ C₁ C₂ C₂' : Finset α} (h : C.IsAcyclicSplit V₁ V₂)
    (hCov : (C.idealClosureSystem h.right_mem).Covers C₂ C₂')
    (hC₁ : C₁ ∈ C.traceFilterClosureSystem h.isBipartition.union_eq.subset)
    (hUC : C₁ ∪ C₂ ∈ C) :
    C₁ ∪ C₂' ∈ C ∧ C.Covers (C₁ ∪ C₂) (C₁ ∪ C₂') := by
  have hU := h.isBipartition.union_eq; have hdisj := h.isBipartition.disjoint
  have hC₁V₁ : C₁ ⊆ V₁ := (C.traceFilterClosureSystem hU.subset).subset_ground_of_mem hC₁
  have hC₂I : C₂ ∈ C.ideal V₂ := hCov.left_mem; have hC₂'I : C₂' ∈ C.ideal V₂ := hCov.right_mem
  have hC₂V₂ : C₂ ⊆ V₂ := (C.mem_ideal_iff.mp hC₂I).2
  have hC₂'V₂ : C₂' ⊆ V₂ := (C.mem_ideal_iff.mp hC₂'I).2
  have hC₁ext : C₁ ∈ C.extTrace V₁ V₂ C₂ :=
    (C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂V₂).mpr ⟨hC₁V₁, hUC⟩
  have hUC' : C₁ ∪ C₂' ∈ C := ((C.mem_extTrace_iff_subset_and_union_mem hU hdisj hC₂'V₂).mp
    (h.extTrace_mono hC₂I hC₂'I hCov.subset hC₁ext)).2
  refine ⟨hUC', hUC, hUC', ?_, fun Z hZC hlt₁ hlt₂ ↦ ?_⟩
  · refine ssubset_of_subset_of_ne (Finset.union_subset_union Finset.Subset.rfl hCov.subset)
      fun hEq ↦ hCov.ne ?_
    have hcap := congrArg (· ∩ V₂) hEq
    rwa [union_inter_right hdisj hC₁V₁ hC₂V₂, union_inter_right hdisj hC₁V₁ hC₂'V₂] at hcap
  · have hZV₁ : Z ∩ V₁ = C₁ := Finset.Subset.antisymm
      ((Finset.inter_subset_inter_right hlt₂.subset).trans
        (union_inter_left hdisj hC₁V₁ hC₂'V₂).subset)
      (Finset.subset_inter (Finset.subset_union_left.trans hlt₁.subset) hC₁V₁)
    have hZeq : Z = C₁ ∪ (Z ∩ V₂) := by
      rw [← hZV₁, ← Finset.inter_union_distrib_left, hU,
        Finset.inter_eq_left.mpr (C.subset_ground_of_mem hZC)]
    have hC₂sub : C₂ ⊆ Z ∩ V₂ := (union_inter_right hdisj hC₁V₁ hC₂V₂).symm.subset.trans
      (Finset.inter_subset_inter_right hlt₁.subset)
    have hZsubC₂' : Z ∩ V₂ ⊆ C₂' := (Finset.inter_subset_inter_right hlt₂.subset).trans
      (union_inter_right hdisj hC₁V₁ hC₂'V₂).subset
    exact hCov.2.2.2 (Z ∩ V₂) (h.inter_mem_subsystems hZC).2
      (ssubset_of_subset_of_ne hC₂sub fun hEq ↦ hlt₁.ne (by rw [hZeq, ← hEq]))
      (ssubset_of_subset_of_ne hZsubC₂' fun hEq ↦ hlt₂.ne (by rw [hZeq, hEq]))

omit [DecidableEq α] in
private lemma exists_minimal_mem_finset {S : Finset (Finset α)} :
    ∀ {X : Finset α}, X ∈ S → ∃ Y ∈ S, Y ⊆ X ∧ ∀ Z ∈ S, Z ⊆ Y → Y ⊆ Z := by
  classical
  intro X hX
  induction hcard : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hmin : ∀ Z ∈ S, Z ⊆ X → X ⊆ Z
    · exact ⟨X, hX, Finset.Subset.rfl, hmin⟩
    · push Not at hmin; rcases hmin with ⟨Z, hZS, hZX, hnot⟩
      have hlt : Z.card < n := hcard ▸ Finset.card_lt_card
        (ssubset_of_subset_of_ne hZX fun hEq ↦ hnot hEq.symm.subset)
      rcases ih Z.card hlt hZS rfl with ⟨Y, hYS, hYZ, hYmin⟩
      exact ⟨Y, hYS, hYZ.trans hZX, hYmin⟩

private lemma closure_inter_left_of_mem_traceFilter {C : ClosureSystem V} {V₁ V₂ X₁ : Finset α}
    (hsub : V₁ ∪ V₂ ⊆ V) (hX₁ : X₁ ∈ C.traceFilterClosureSystem hsub) :
    C.closure X₁ ∩ V₁ = X₁ := by
  rcases (C.mem_traceFilterClosureSystem_iff hsub).mp hX₁ with ⟨W, hWC, _, rfl⟩
  exact Finset.Subset.antisymm
    (Finset.inter_subset_inter_right (C.closure_subset_of_mem hWC Finset.inter_subset_left))
    (Finset.subset_inter
      (C.subset_closure (Finset.inter_subset_right.trans (Finset.subset_union_left.trans hsub)))
      Finset.inter_subset_right)

/-- General bipartite implications `{X₁ → cl(X₁) ∩ V₂ | X₁ ∈ min(C₁ \ (Ext(C₂) : V₁)), C₂ ∈ ↓V₂}`
constructed in the sufficiency proof of the acyclic-split characterization theorem. -/
def acyclicSplitWitnessGenBipartite (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) : Finset (GenImplication α) :=
  let C₁ := C.traceFilterClosureSystem hbip.union_eq.subset
  (C.ideal V₂).biUnion fun D₂ ↦
    let diff := C₁.closed \ C.extTrace V₁ V₂ D₂
    (diff.filter fun X₁ ↦ ∀ Y₁ ∈ diff, Y₁ ⊆ X₁ → X₁ ⊆ Y₁).image fun X₁ ↦ ⟨X₁, C.closure X₁ ∩ V₂⟩

theorem acyclicSplitWitnessGenBipartite_def (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) :
    C.acyclicSplitWitnessGenBipartite hbip = (C.ideal V₂).biUnion fun D₂ ↦
      let diff := (C.traceFilterClosureSystem hbip.union_eq.subset).closed \ C.extTrace V₁ V₂ D₂
      (diff.filter fun X₁ ↦ ∀ Y₁ ∈ diff, Y₁ ⊆ X₁ → X₁ ⊆ Y₁).image fun X₁ ↦
        ⟨X₁, C.closure X₁ ∩ V₂⟩ := rfl

/-- Implicational base `Σ = Σ[V₁, V₂] ∪ Σ[V₁] ∪ Σ[V₂]` constructed from `↑V₂ : V₁`, `↓V₂`, and
minimal non-extending sets to witness an acyclic split `(V₁, V₂)` of `C`. -/
def acyclicSplitWitnessBase (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) : ImplicationalBase V where
  rules := GenImplication.unitExpand (C.acyclicSplitWitnessGenBipartite hbip) ∪
    (C.traceFilterClosureSystem hbip.union_eq.subset).canonicalBase.rules ∪
    (C.idealClosureSystem hV₂).canonicalBase.rules
  subset_ground r hr := by
    rcases Finset.mem_union.mp hr with (hrL | hr₂)
    · rcases Finset.mem_union.mp hrL with (hrBip | hr₁)
      · rcases GenImplication.mem_unitExpand_iff.mp hrBip with ⟨g, hg, hgp, hgc⟩
        simp only [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_sdiff] at hg
        rcases hg with ⟨_, _, ⟨X₁, ⟨⟨hX₁, _⟩, _⟩, rfl⟩⟩
        exact ⟨hgp ▸ ((C.traceFilterClosureSystem hbip.union_eq.subset).subset_ground_of_mem hX₁
          |>.trans hbip.subset_left), hbip.subset_right (Finset.inter_subset_right hgc)⟩
      · have hb :=
          (C.traceFilterClosureSystem hbip.union_eq.subset).canonicalBase.subset_ground r hr₁
        exact ⟨hb.1.trans hbip.subset_left, hbip.subset_left hb.2⟩
    · have hb := (C.idealClosureSystem hV₂).canonicalBase.subset_ground r hr₂
      exact ⟨hb.1.trans hbip.subset_right, hbip.subset_right hb.2⟩

theorem acyclicSplitWitnessBase_def (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) :
    (C.acyclicSplitWitnessBase hbip hV₂).rules =
      GenImplication.unitExpand (C.acyclicSplitWitnessGenBipartite hbip) ∪
        (C.traceFilterClosureSystem hbip.union_eq.subset).canonicalBase.rules ∪
        (C.idealClosureSystem hV₂).canonicalBase.rules := rfl

private lemma empty_mem_traceFilter_of_mem {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) :
    ∅ ∈ C.traceFilterClosureSystem hbip.union_eq.subset := by
  rw [← mem_closed_iff, ← C.extTrace_self_eq_traceFilterClosureSystem hbip.union_eq.subset]
  exact C.empty_mem_extTrace_of_mem_ideal hbip.disjoint
    (C.mem_ideal_iff.mpr ⟨hV₂, Finset.Subset.rfl⟩)

/-- `(V₁, V₂)` is always an acyclic split of `C.acyclicSplitWitnessBase hbip hV₂`. -/
theorem isAcyclicSplit_acyclicSplitWitnessBase (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) :
    (C.acyclicSplitWitnessBase hbip hV₂).IsAcyclicSplit V₁ V₂ := by
  have hstd₁ := isStandardBase_canonicalBase (empty_mem_traceFilter_of_mem hbip hV₂)
  refine ⟨⟨hbip, fun r hr ↦ ?_⟩, fun r hr ↦ ?_⟩
  · rw [acyclicSplitWitnessBase_def, Finset.mem_union, Finset.mem_union] at hr
    rcases hr with (hrBip | hr₁) | hr₂
    · rcases GenImplication.mem_unitExpand_iff.mp hrBip with ⟨g, hg, hgp, -⟩
      simp only [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_sdiff] at hg
      rcases hg with ⟨_, _, ⟨X₁, ⟨⟨hX₁, _⟩, _⟩, rfl⟩⟩
      exact Or.inl
        (hgp ▸ (C.traceFilterClosureSystem hbip.union_eq.subset).subset_ground_of_mem hX₁)
    · exact Or.inl
        (((C.traceFilterClosureSystem hbip.union_eq.subset).canonicalBase.subset_ground r hr₁).1)
    · exact Or.inr (((C.idealClosureSystem hV₂).canonicalBase.subset_ground r hr₂).1)
  · rcases ImplicationalBase.mem_bipartite_iff.mp hr with ⟨hrB, ⟨hp₁, _⟩ | ⟨hp₂, hc₁⟩⟩
    · exact hp₁
    · rw [acyclicSplitWitnessBase_def, Finset.mem_union, Finset.mem_union] at hrB
      rcases hrB with (hrBip | hr₁) | hr₂
      · rcases GenImplication.mem_unitExpand_iff.mp hrBip with ⟨_, hg, -, hgc⟩
        simp only [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion, Finset.mem_image] at hg
        rcases hg with ⟨_, _, ⟨_, _, rfl⟩⟩
        exact False.elim
          (Finset.disjoint_left.mp hbip.disjoint hc₁ (Finset.inter_subset_right hgc))
      · obtain ⟨x, hx⟩ := hstd₁ r hr₁
        exact False.elim (Finset.disjoint_left.mp hbip.disjoint
          (((C.traceFilterClosureSystem hbip.union_eq.subset).canonicalBase.subset_ground r
            hr₁).1 hx) (hp₂ hx))
      · exact False.elim (Finset.disjoint_left.mp hbip.disjoint hc₁
          (((C.idealClosureSystem hV₂).canonicalBase.subset_ground r hr₂).2))

/-- When `∅ ∈ C`, `C.acyclicSplitWitnessBase hbip hV₂` is a standard implicational base. -/
theorem isStandardBase_acyclicSplitWitnessBase (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) (hemp : ∅ ∈ C) :
    (C.acyclicSplitWitnessBase hbip hV₂).IsStandardBase := fun r hr ↦ by
  rw [acyclicSplitWitnessBase_def, Finset.mem_union, Finset.mem_union] at hr
  rcases hr with (hrBip | hr₁) | hr₂
  · rcases GenImplication.mem_unitExpand_iff.mp hrBip with ⟨g, hg, hgp, -⟩
    simp only [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_sdiff] at hg
    rcases hg with ⟨D₂, hD₂, ⟨X₁, ⟨⟨_, hnotExt⟩, _⟩, rfl⟩⟩
    dsimp only at hgp; rw [← hgp, Finset.nonempty_iff_ne_empty]
    exact fun hEq ↦ hnotExt (hEq ▸ C.empty_mem_extTrace_of_mem_ideal hbip.disjoint hD₂)
  · exact isStandardBase_canonicalBase (empty_mem_traceFilter_of_mem hbip hV₂) r hr₁
  · exact isStandardBase_canonicalBase
      ((C.mem_idealClosureSystem_iff hV₂).mpr ⟨hemp, Finset.empty_subset V₂⟩) r hr₂

/-- Under monotone extension traces, `C.acyclicSplitWitnessBase hbip hV₂` represents `C`. -/
theorem closureSystem_acyclicSplitWitnessBase_eq {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C)
    (hmono : ∀ C₂ ∈ C.ideal V₂, ∀ C₂' ∈ C.ideal V₂, C₂ ⊆ C₂' →
      C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂') :
    (C.acyclicSplitWitnessBase hbip hV₂).closureSystem = C := by
  let C₁ := C.traceFilterClosureSystem hbip.union_eq.subset
  let C₂ := C.idealClosureSystem hV₂
  apply ext_mem; intro X; rw [ImplicationalBase.mem_closureSystem_iff]
  refine ⟨fun ⟨hXV, hSat⟩ ↦ ?_, fun hXC ↦ ⟨C.subset_ground_of_mem hXC, fun r hr hp ↦ ?_⟩⟩
  · have hX₁ : X ∩ V₁ ∈ C₁ := by
      rw [← C₁.closureSystem_canonicalBase, ImplicationalBase.mem_closureSystem_iff]
      refine ⟨Finset.inter_subset_right, fun r hr hp ↦ ?_⟩
      have hrW : r ∈ (C.acyclicSplitWitnessBase hbip hV₂).rules := by
        rw [acyclicSplitWitnessBase_def]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hr)))
      exact Finset.mem_inter.mpr ⟨hSat r hrW (hp.trans Finset.inter_subset_left),
        (C₁.canonicalBase.subset_ground r hr).2⟩
    have hX₂ : X ∩ V₂ ∈ C₂ := by
      rw [← C₂.closureSystem_canonicalBase, ImplicationalBase.mem_closureSystem_iff]
      refine ⟨Finset.inter_subset_right, fun r hr hp ↦ ?_⟩
      have hrW : r ∈ (C.acyclicSplitWitnessBase hbip hV₂).rules := by
        rw [acyclicSplitWitnessBase_def]; exact Finset.mem_union.mpr (Or.inr hr)
      exact Finset.mem_inter.mpr ⟨hSat r hrW (hp.trans Finset.inter_subset_left),
        (C₂.canonicalBase.subset_ground r hr).2⟩
    have hX₂I : X ∩ V₂ ∈ C.ideal V₂ := hX₂
    have hXeq : X = (X ∩ V₁) ∪ (X ∩ V₂) := by
      rw [← Finset.inter_union_distrib_left, hbip.union_eq, Finset.inter_eq_left.mpr hXV]
    by_contra hXnotC
    have hnotExt : X ∩ V₁ ∉ C.extTrace V₁ V₂ (X ∩ V₂) := fun hext ↦
      hXnotC (hXeq ▸ ((C.mem_extTrace_iff_subset_and_union_mem hbip.union_eq hbip.disjoint
        Finset.inter_subset_right).mp hext).2)
    obtain ⟨X₁', hX₁'D, hX₁'sub, hX₁'min⟩ :=
      exists_minimal_mem_finset (Finset.mem_sdiff.mpr ⟨hX₁, hnotExt⟩)
    rcases Finset.mem_sdiff.mp hX₁'D with ⟨hX₁'C₁, hX₁'notExt⟩
    have hclI : C.closure X₁' ∩ V₂ ∈ C.ideal V₂ :=
      C.inter_mem_ideal_of_mem hV₂ (C.closure_mem X₁')
    have hX₁'inCl : X₁' ∈ C.extTrace V₁ V₂ (C.closure X₁' ∩ V₂) := mem_extTrace_iff.mpr
      ⟨C.closure X₁', mem_extensions_iff.mpr ⟨C.closure_mem X₁', rfl⟩,
        closure_inter_left_of_mem_traceFilter hbip.union_eq.subset hX₁'C₁⟩
    obtain ⟨b, hbCl, hbNotX₂⟩ := Finset.not_subset.mp fun hsub ↦
      hX₁'notExt (hmono _ hclI _ hX₂I hsub hX₁'inCl)
    have hg : (⟨X₁', C.closure X₁' ∩ V₂⟩ : GenImplication α) ∈
        C.acyclicSplitWitnessGenBipartite hbip := by
      rw [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion]
      exact ⟨X ∩ V₂, hX₂I, Finset.mem_image.mpr ⟨X₁', Finset.mem_filter.mpr ⟨hX₁'D, hX₁'min⟩, rfl⟩⟩
    have hr : (⟨X₁', b⟩ : Implication α) ∈ (C.acyclicSplitWitnessBase hbip hV₂).rules := by
      rw [acyclicSplitWitnessBase_def]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (GenImplication.mem_unitExpand_iff.mpr ⟨_, hg, rfl, hbCl⟩))))
    exact hbNotX₂ (Finset.mem_inter.mpr
      ⟨hSat ⟨X₁', b⟩ hr (hX₁'sub.trans Finset.inter_subset_left), Finset.inter_subset_right hbCl⟩)
  · have hprod := mem_prod_iff.mp
      (mem_closed_iff.mp (closed_subset_prod_of_extTrace_mono hbip hV₂ hmono hXC))
    rw [acyclicSplitWitnessBase_def, Finset.mem_union, Finset.mem_union] at hr
    rcases hr with (hrBip | hr₁) | hr₂
    · rcases GenImplication.mem_unitExpand_iff.mp hrBip with ⟨g, hg, hgp, hgc⟩
      simp only [acyclicSplitWitnessGenBipartite_def, Finset.mem_biUnion, Finset.mem_image] at hg
      rcases hg with ⟨_, _, ⟨X₁', _, rfl⟩⟩; dsimp only at hgp
      exact C.closure_subset_of_mem hXC (hgp.symm ▸ hp) (Finset.inter_subset_left hgc)
    · have hX₁ : X ∩ V₁ ∈ C₁.canonicalBase.closureSystem := by
        rw [C₁.closureSystem_canonicalBase]; exact hprod.2.1
      exact Finset.inter_subset_left ((ImplicationalBase.mem_closureSystem_iff.mp hX₁).2 r hr₁
        (Finset.subset_inter hp (C₁.canonicalBase.subset_ground r hr₁).1))
    · have hX₂ : X ∩ V₂ ∈ C₂.canonicalBase.closureSystem := by
        rw [C₂.closureSystem_canonicalBase]; exact hprod.2.2
      exact Finset.inter_subset_left ((ImplicationalBase.mem_closureSystem_iff.mp hX₂).2 r hr₂
        (Finset.subset_inter hp (C₂.canonicalBase.subset_ground r hr₂).1))

/-- Increasing-extension characterization of acyclic splits of closure systems: for a non-trivial
bipartition `(V₁, V₂)` of `V` with `V₂ ∈ C`, `(V₁, V₂)` is an acyclic split of `C` if and only if
`C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂'` for all `C₂, C₂' ∈ C.idealClosureSystem hV₂` with
`C₂ ⊆ C₂'`. -/
theorem isAcyclicSplit_iff_extTrace_mono {C : ClosureSystem V} {V₁ V₂ : Finset α}
    (hbip : IsBipartition V V₁ V₂) (hV₂ : V₂ ∈ C) :
    C.IsAcyclicSplit V₁ V₂ ↔
      ∀ C₂ ∈ C.idealClosureSystem hV₂, ∀ C₂' ∈ C.idealClosureSystem hV₂, C₂ ⊆ C₂' →
        C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂' :=
  ⟨fun h _ h₁ _ h₂ hsub ↦ h.extTrace_mono h₁ h₂ hsub,
    fun hmono ↦ ⟨hbip, hV₂, C.acyclicSplitWitnessBase hbip hV₂,
      C.closureSystem_acyclicSplitWitnessBase_eq hbip hV₂ hmono,
      C.isAcyclicSplit_acyclicSplitWitnessBase hbip hV₂⟩⟩

/-- Ambient-free characterization of `C.IsAcyclicSplit V₁ V₂` in terms of `IsBipartition`,
`V₂ ∈ C`, and monotonicity of `C.extTrace V₁ V₂` on `C.ideal V₂`. -/
theorem isAcyclicSplit_iff_bipartition_and_extTrace_mono (C : ClosureSystem V)
    (V₁ V₂ : Finset α) :
    C.IsAcyclicSplit V₁ V₂ ↔
      IsBipartition V V₁ V₂ ∧ V₂ ∈ C ∧
        ∀ C₂ ∈ C.ideal V₂, ∀ C₂' ∈ C.ideal V₂, C₂ ⊆ C₂' →
          C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂' :=
  ⟨fun h ↦ ⟨h.isBipartition, h.right_mem, fun _ h₁ _ h₂ hsub ↦ h.extTrace_mono h₁ h₂ hsub⟩,
    fun ⟨hbip, hV₂, hmono⟩ ↦ (C.isAcyclicSplit_iff_extTrace_mono hbip hV₂).mpr hmono⟩

/-- Decidability of `C.IsAcyclicSplit V₁ V₂` via the increasing-extension characterization. -/
instance instDecidableIsAcyclicSplit (C : ClosureSystem V) (V₁ V₂ : Finset α) :
    Decidable (C.IsAcyclicSplit V₁ V₂) :=
  decidable_of_iff (IsBipartition V V₁ V₂ ∧ V₂ ∈ C ∧
    ∀ C₂ ∈ C.ideal V₂, ∀ C₂' ∈ C.ideal V₂, C₂ ⊆ C₂' →
      C.extTrace V₁ V₂ C₂ ⊆ C.extTrace V₁ V₂ C₂')
    (C.isAcyclicSplit_iff_bipartition_and_extTrace_mono V₁ V₂).symm

/-- Decidability of `C.HasAcyclicSplit`. -/
instance instDecidableHasAcyclicSplit (C : ClosureSystem V) : Decidable C.HasAcyclicSplit :=
  decidable_of_iff (∃ V₁ ∈ V.powerset, C.IsAcyclicSplit V₁ (V \ V₁))
    C.hasAcyclicSplit_iff_exists_powerset.symm

end ClosureSystemPropertiesAndCharacterization

end ClosureSystem

namespace ImplicationalBase

/-- Hereditary preservation of covering relations for a standard implicational base `B` with
acyclic split `(V₁, V₂)`. -/
theorem IsAcyclicSplit.covers_union_of_covers_right {α : Type*} [DecidableEq α] {V : Finset α}
    {B : ImplicationalBase V} {V₁ V₂ C₁ C₂ C₂' : Finset α}
    (h : B.IsAcyclicSplit V₁ V₂) (hstd : B.IsStandardBase)
    (hCov : (B.restrict V₂).closureSystem.Covers C₂ C₂')
    (hC₁ : C₁ ∈ (B.restrict V₁).closureSystem) (hUC : C₁ ∪ C₂ ∈ B.closureSystem) :
    C₁ ∪ C₂' ∈ B.closureSystem ∧ B.closureSystem.Covers (C₁ ∪ C₂) (C₁ ∪ C₂') := by
  have hcs : B.closureSystem.IsAcyclicSplit V₁ V₂ := h.closureSystem_isAcyclicSplit hstd
  rw [h.restrict_right_closureSystem_eq hstd] at hCov; rw [h.restrict_left_closureSystem_eq] at hC₁
  exact hcs.covers_union_of_covers_right hCov hC₁ hUC

end ImplicationalBase

section RunningExample

/-- Ground set `V = {1, 2, 3, 4, 5, 6} ⊂ ℕ` of the six-element running example. -/
def runningGround : Finset ℕ := {1, 2, 3, 4, 5, 6}
theorem runningGround_def : runningGround = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := rfl

/-- Left part `V₁ = {1, 2, 3}` of the six-element running example. -/
def runningV₁ : Finset ℕ := {1, 2, 3}
theorem runningV₁_def : runningV₁ = ({1, 2, 3} : Finset ℕ) := rfl

/-- Right part `V₂ = {4, 5, 6}` of the six-element running example. -/
def runningV₂ : Finset ℕ := {4, 5, 6}
theorem runningV₂_def : runningV₂ = ({4, 5, 6} : Finset ℕ) := rfl

/-- Rule set `{12 → 3, 13 → 4, 23 → 5, 2 → 4, 1 → 5, 5 → 6, 4 → 6}` of the running example. -/
def runningRules : Finset (Implication ℕ) :=
  {⟨{1, 2}, 3⟩, ⟨{1, 3}, 4⟩, ⟨{2, 3}, 5⟩, ⟨{2}, 4⟩, ⟨{1}, 5⟩, ⟨{5}, 6⟩, ⟨{4}, 6⟩}
theorem runningRules_def : runningRules =
    ({⟨{1, 2}, 3⟩, ⟨{1, 3}, 4⟩, ⟨{2, 3}, 5⟩, ⟨{2}, 4⟩, ⟨{1}, 5⟩, ⟨{5}, 6⟩, ⟨{4}, 6⟩} :
      Finset (Implication ℕ)) := rfl

/-- Implicational base `Σ = {12 → 3, 13 → 4, 23 → 5, 2 → 4, 1 → 5, 5 → 6, 4 → 6}` over
`{1, 2, 3, 4, 5, 6}`. -/
def runningBase : ImplicationalBase runningGround where
  rules := runningRules
  subset_ground := by decide
theorem runningBase_def : runningBase.rules = runningRules := rfl

theorem runningBase_isStandardBase : runningBase.IsStandardBase := by decide
theorem runningBase_isLoopFree : runningBase.IsLoopFree := by decide

private lemma runningBase_lt_of_isImpStep {u v : ℕ} (h : runningBase.IsImpStep u v) : u < v := by
  have hall : ∀ r ∈ runningBase.rules, ∀ x ∈ r.premise, x < r.conclusion := by decide
  rcases h with ⟨r, hr, hu, rfl⟩; exact hall r hr u hu

private lemma runningBase_lt_of_transGen {u : ℕ} :
    ∀ {v : ℕ}, Relation.TransGen runningBase.IsImpStep u v → u < v
  | _, .single h => runningBase_lt_of_isImpStep h
  | _, .tail hprev hstep =>
    (runningBase_lt_of_transGen hprev).trans (runningBase_lt_of_isImpStep hstep)

theorem runningBase_isAcyclic : runningBase.IsAcyclic :=
  fun _ _ hcyc ↦ Nat.lt_irrefl _ (runningBase_lt_of_transGen hcyc)
theorem runningBase_closureSystem_isAcyclicConvexGeometry :
    runningBase.closureSystem.IsAcyclicConvexGeometry :=
  ⟨runningBase, rfl, runningBase_isAcyclic⟩
theorem runningBase_closureSystem_isStandard : runningBase.closureSystem.IsStandard := by decide
theorem runningBase_isAcyclicSplit : runningBase.IsAcyclicSplit runningV₁ runningV₂ := by decide
theorem runningBase_closureSystem_isAcyclicSplit :
    runningBase.closureSystem.IsAcyclicSplit runningV₁ runningV₂ :=
  runningBase_isAcyclicSplit.closureSystem_isAcyclicSplit runningBase_isStandardBase

theorem runningBase_restrict_left_rules :
    (runningBase.restrict runningV₁).rules = {⟨{1, 2}, 3⟩} := by decide
theorem runningBase_restrict_right_rules :
    (runningBase.restrict runningV₂).rules = {⟨{4}, 6⟩, ⟨{5}, 6⟩} := by decide
theorem runningBase_bipartite_rules :
    runningBase.bipartite runningV₁ runningV₂ =
      {⟨{1, 3}, 4⟩, ⟨{2}, 4⟩, ⟨{2, 3}, 5⟩, ⟨{1}, 5⟩} := by decide
theorem runningBase_restrict_left_closed :
    (runningBase.restrict runningV₁).closureSystem.closed =
      {∅, {1}, {2}, {3}, {1, 3}, {2, 3}, {1, 2, 3}} := by decide
theorem runningBase_restrict_right_closed :
    (runningBase.restrict runningV₂).closureSystem.closed =
      {∅, {6}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide

/-- Counterexample to the prose claim that `∅` is an extension of `{6}` in
`runningBase.closureSystem`. -/
theorem empty_notMem_runningBase_extensions_six :
    (∅ : Finset ℕ) ∉ runningBase.closureSystem.extensions runningV₂ {6} := by decide
theorem runningBase_extensions_six_ne :
    runningBase.closureSystem.extensions runningV₂ {6} ≠ {∅, {3, 6}} := by decide
theorem runningBase_extensions_six :
    runningBase.closureSystem.extensions runningV₂ {6} = {{6}, {3, 6}} := by decide
theorem runningBase_extTrace_six :
    runningBase.closureSystem.extTrace runningV₁ runningV₂ {6} = {∅, {3}} := by decide
theorem runningBase_extensions_four_six :
    runningBase.closureSystem.extensions runningV₂ {4, 6} =
      {{4, 6}, {2, 4, 6}, {3, 4, 6}} := by decide

theorem runningBase_extensions_four_six_maximal :
    let ext46 := runningBase.closureSystem.extensions runningV₂ {4, 6}
    ext46.filter (fun X ↦ ∀ Y ∈ ext46, X ⊆ Y → X = Y) = {{2, 4, 6}, {3, 4, 6}} := by decide

theorem runningBase_extTrace_right_eq :
    runningBase.closureSystem.extTrace runningV₁ runningV₂ runningV₂ =
      (runningBase.restrict runningV₁).closureSystem.closed :=
  runningBase_isAcyclicSplit.extTrace_right_eq

end RunningExample

end Papers.arxiv_2202_05536
