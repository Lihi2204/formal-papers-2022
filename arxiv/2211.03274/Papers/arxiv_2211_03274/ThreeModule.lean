module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v1), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.TwoModuleSeparation

/-!
# Three-Module Partition, Separation, Ordering Classification, and Cut Distributions

Formalizes Sections 2.5.1–2.5.3 and Appendix A.6 of Yang Liu and Robert J. B. Goudie, *"A General
Framework for Cutting Feedback within Modularised Bayesian Inference"* (`arXiv:2211.03274v1`), under
standard Lean axioms: three-module Rule 1 additivity and Venn decompositions, outgoing arcs from
$\Psi_{\underline{BC}}$ and conditional $d$-separation $\Psi_{\underline{B}} \perp\!\!\!\perp
\Psi_{\underline{C}} \mid \Psi_A$, the 17-case three-module ordering classification and
exhaustiveness on finite DAGs, parent-set inclusions, and three-module cut densities on
`DAGMarkovModel` with chain marginal preservation and normalization.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2211_03274`:
- **Three-module partition**: `ruleOneModule_split`, `threeModOnly`, `threeModPair`,
  `threeModTriple`, `threeModCompl`, `threeModShared`, `threeMod_seven_part_union`,
  `threeMod_eight_part_univ`.
- **Separation & ordering**: `exists_adj_of_threeModPair_nonempty`,
  `isDSeparated_threeModOnly_of_threeModPair_eq_empty`, `ThreeModEdgeBC`, `LiteralRuleFive2ai`,
  `literalRuleFive2ai_iff_modulePrecedes_swap`, `exists_fin_six_literalRuleFive2ai_swapped`,
  `ThreeModuleOrdering`, `IsRuleFiveOrdering`, `exists_isRuleFiveOrdering`.
- **Parent inclusions & cuts**: `dagParents_threeParamOnly_B_subset`,
  `dagParents_threeObsTriple_inter_C_subset`, `threeParam_chain_partition`,
  `DAGMarkovModel.threeModCutChain`, `DAGMarkovModel.threeModCutFork`,
  `DAGMarkovModel.threeModCutJoin`, `DAGMarkovModel.threeModCutPartial`,
  `DAGMarkovModel.threeModCutUnordered`,
  `DAGMarkovModel.marginalize_threeModCutChain_BC_eq_modulePosterior`,
  `DAGMarkovModel.marginalize_threeModCutChain_eq_one`.

## Source correspondence

- `\label{SE2.5}` (Sections 2.5.1–2.5.2, Figure 4): `ruleOneModule_split`, `ruleOneObs_split`,
  `ruleOneParams_split`, `threeModOnly`, `threeModPair`, `threeModTriple`, `threeModCompl`,
  `threeModShared`, `threeMod_seven_part_union`, `threeMod_eight_part_univ`.
- `\label{l4}` (Section 2.5.2, Lemma 4 & Appendix A.6): `exists_adj_of_threeModPair_nonempty`,
  `isDSeparated_threeModOnly_of_threeModPair_eq_empty`.
- `\label{Ar5}` (Section 2.5.2, Rule 5 & Figure 5): `ThreeModEdgeBC`, `LiteralRuleFive2ai`,
  `literalRuleFive2ai_iff_modulePrecedes_swap`, `exists_fin_six_literalRuleFive2ai_swapped`,
  `ThreeModuleOrdering`, `IsRuleFiveOrdering`, `nonempty_moduleInter_or_of_modulePrecedes_union`,
  `exists_isRuleFiveOrdering`.
- `\label{DE3}` (Section 2.5.3, Definition 6 & lines 868–885):
  `dagParents_threeParamOnly_B_subset`–`dagParents_threeObsTriple_inter_C_subset`,
  `threeParam_chain_partition`, `DAGMarkovModel.threeModCutChain`, `DAGMarkovModel.threeModCutFork`,
  `DAGMarkovModel.threeModCutJoin`, `DAGMarkovModel.threeModCutPartial`,
  `DAGMarkovModel.threeModCutUnordered`,
  `DAGMarkovModel.marginalize_threeModCutChain_BC_eq_modulePosterior`,
  `DAGMarkovModel.marginalize_threeModCutChain_eq_one`.

## Formalization Notes

See **Item 3** of `README.md#formalization-notes`: in Rule 5.2(a)(i) (`\label{Ar5}`, Section
2.5.2, line 783 of `arXiv:2211.03274v1`), the printed target $c \in \Psi_{B \setminus C}$ for
$b \in \Psi_{B \cap C}$ characterizes $C \rightharpoonup B$ under Rule 2 rather than
$B \rightharpoonup C \rightharpoonup A$ (`literalRuleFive2ai_iff_modulePrecedes_swap`).
`exists_fin_six_literalRuleFive2ai_swapped` exhibits a 6-vertex DAG in Rule 5.2(a) with
$B \rightharpoonup C \rightharpoonup A$ and $\neg(C \rightharpoonup B)$ refuting
`LiteralRuleFive2ai G X B C`; `IsRuleFiveOrdering` uses the repaired `ModulePrecedes` condition.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open MeasureTheory Relation
open scoped ENNReal

-- Sections 2.5.1–2.5.2 (\label{SE2.5}, Figure 4): three-module splitting and Venn partition
section ThreeModulePartition
variable {V : Type*} (G : Digraph V) (X A B C : Set V)
/-- Additivity of `ruleOneModule` across a union $B \cup C \subseteq X$. -/
theorem ruleOneModule_split {G : Digraph V} {X B C : Set V} (hB : B ⊆ X) (hC : C ⊆ X) :
    ruleOneModule G X (B ∪ C) = ruleOneModule G X B ∪ ruleOneModule G X C :=
  ruleOneModule_union hB hC
/-- Additivity of `ruleOneObs` across a union $B \cup C \subseteq X$. -/
theorem ruleOneObs_split {G : Digraph V} {X B C : Set V} (hB : B ⊆ X) (hC : C ⊆ X) :
    ruleOneObs G X (B ∪ C) = ruleOneObs G X B ∪ ruleOneObs G X C := ruleOneObs_union hB hC
/-- Additivity of `ruleOneParams` across a union $B \cup C \subseteq X$. -/
theorem ruleOneParams_split {G : Digraph V} {X B C : Set V} (hB : B ⊆ X) (hC : C ⊆ X) :
    ruleOneParams G X (B ∪ C) = ruleOneParams G X B ∪ ruleOneParams G X C :=
  ruleOneParams_union hB hC
/-- Exclusive module variables $\Psi_{\underline{A}} = \Psi_A \setminus (\Psi_B \cup \Psi_C)$. -/
def threeModOnly : Set V := ruleOneModule G X A \ (ruleOneModule G X B ∪ ruleOneModule G X C)
/-- Pairwise-shared variables $\Psi_{\underline{AB}} = (\Psi_A \cap \Psi_B) \setminus \Psi_C$. -/
def threeModPair : Set V := (ruleOneModule G X A ∩ ruleOneModule G X B) \ ruleOneModule G X C
/-- Triple-intersection variables $\Psi_{\underline{ABC}} = \Psi_A \cap \Psi_B \cap \Psi_C$. -/
def threeModTriple : Set V := ruleOneModule G X A ∩ ruleOneModule G X B ∩ ruleOneModule G X C
/-- External complement $\Psi_S = (\Psi_A \cup \Psi_B \cup \Psi_C)^\mathsf{c}$. -/
def threeModCompl : Set V := (ruleOneModule G X A ∪ ruleOneModule G X B ∪ ruleOneModule G X C)ᶜ
/-- Shared variables $\Psi_{\underline{\underline{A}}} = \Psi_A \setminus \Psi_{\underline{A}}$. -/
def threeModShared : Set V := ruleOneModule G X A \ threeModOnly G X A B C
/-- Exclusive observable slice $X_{\underline{A}} = \Psi_{\underline{A}} \cap X$. -/
def threeObsOnly : Set V := threeModOnly G X A B C ∩ X
/-- Pairwise-shared observable slice $X_{\underline{AB}} = \Psi_{\underline{AB}} \cap X$. -/
def threeObsPair : Set V := threeModPair G X A B C ∩ X
/-- Triple-intersection observable slice $X_{\underline{ABC}} = \Psi_{\underline{ABC}} \cap X$. -/
def threeObsTriple : Set V := threeModTriple G X A B C ∩ X
/-- Shared observable slice
$X_{\underline{\underline{A}}} = \Psi_{\underline{\underline{A}}} \cap X$. -/
def threeObsShared : Set V := threeModShared G X A B C ∩ X
/-- Exclusive parameter slice $\Theta_{\underline{A}} = \Psi_{\underline{A}} \cap X^\mathsf{c}$. -/
def threeParamOnly : Set V := threeModOnly G X A B C ∩ Xᶜ
/-- Pairwise-shared parameter slice $\Theta_{\underline{AB}}$. -/
def threeParamPair : Set V := threeModPair G X A B C ∩ Xᶜ
/-- Triple-intersection parameter slice $\Theta_{\underline{ABC}}$. -/
def threeParamTriple : Set V := threeModTriple G X A B C ∩ Xᶜ
/-- External complement parameter slice $\Theta_S = \Psi_S \cap X^\mathsf{c}$. -/
def threeParamCompl : Set V := threeModCompl G X A B C ∩ Xᶜ
/-- Shared parameter slice $\Theta_{\underline{\underline{A}}}$. -/
def threeParamShared : Set V := threeModShared G X A B C ∩ Xᶜ
lemma threeModOnly_def : threeModOnly G X A B C =
    ruleOneModule G X A \ (ruleOneModule G X B ∪ ruleOneModule G X C) := rfl
lemma threeModPair_def : threeModPair G X A B C =
    (ruleOneModule G X A ∩ ruleOneModule G X B) \ ruleOneModule G X C := rfl
lemma threeModTriple_def : threeModTriple G X A B C =
    ruleOneModule G X A ∩ ruleOneModule G X B ∩ ruleOneModule G X C := rfl
lemma threeModCompl_def : threeModCompl G X A B C =
    (ruleOneModule G X A ∪ ruleOneModule G X B ∪ ruleOneModule G X C)ᶜ := rfl
lemma threeModShared_def :
    threeModShared G X A B C = ruleOneModule G X A \ threeModOnly G X A B C := rfl
lemma threeObsOnly_def : threeObsOnly G X A B C = threeModOnly G X A B C ∩ X := rfl
lemma threeObsPair_def : threeObsPair G X A B C = threeModPair G X A B C ∩ X := rfl
lemma threeObsTriple_def : threeObsTriple G X A B C = threeModTriple G X A B C ∩ X := rfl
lemma threeObsShared_def : threeObsShared G X A B C = threeModShared G X A B C ∩ X := rfl
lemma threeParamOnly_def : threeParamOnly G X A B C = threeModOnly G X A B C ∩ Xᶜ := rfl
lemma threeParamPair_def : threeParamPair G X A B C = threeModPair G X A B C ∩ Xᶜ := rfl
lemma threeParamTriple_def : threeParamTriple G X A B C = threeModTriple G X A B C ∩ Xᶜ := rfl
lemma threeParamCompl_def : threeParamCompl G X A B C = threeModCompl G X A B C ∩ Xᶜ := rfl
lemma threeParamShared_def : threeParamShared G X A B C = threeModShared G X A B C ∩ Xᶜ := rfl
section Mem
variable {G X A B C} {u : V}
@[simp, grind =] lemma mem_threeModOnly_iff : u ∈ threeModOnly G X A B C ↔
    u ∈ ruleOneModule G X A ∧ ¬ (u ∈ ruleOneModule G X B ∨ u ∈ ruleOneModule G X C) := .rfl
@[simp, grind =] lemma mem_threeModPair_iff : u ∈ threeModPair G X A B C ↔
    (u ∈ ruleOneModule G X A ∧ u ∈ ruleOneModule G X B) ∧ u ∉ ruleOneModule G X C := .rfl
@[simp, grind =] lemma mem_threeModTriple_iff : u ∈ threeModTriple G X A B C ↔
    (u ∈ ruleOneModule G X A ∧ u ∈ ruleOneModule G X B) ∧ u ∈ ruleOneModule G X C := .rfl
@[simp, grind =] lemma mem_threeModCompl_iff : u ∈ threeModCompl G X A B C ↔
    ¬ ((u ∈ ruleOneModule G X A ∨ u ∈ ruleOneModule G X B) ∨ u ∈ ruleOneModule G X C) := .rfl
@[simp, grind =] lemma mem_threeModShared_iff :
    u ∈ threeModShared G X A B C ↔ u ∈ ruleOneModule G X A ∧ u ∉ threeModOnly G X A B C := .rfl
@[simp, grind =] lemma mem_threeObsOnly_iff :
    u ∈ threeObsOnly G X A B C ↔ u ∈ threeModOnly G X A B C ∧ u ∈ X := .rfl
@[simp, grind =] lemma mem_threeObsPair_iff :
    u ∈ threeObsPair G X A B C ↔ u ∈ threeModPair G X A B C ∧ u ∈ X := .rfl
@[simp, grind =] lemma mem_threeObsTriple_iff :
    u ∈ threeObsTriple G X A B C ↔ u ∈ threeModTriple G X A B C ∧ u ∈ X := .rfl
@[simp, grind =] lemma mem_threeObsShared_iff :
    u ∈ threeObsShared G X A B C ↔ u ∈ threeModShared G X A B C ∧ u ∈ X := .rfl
@[simp, grind =] lemma mem_threeParamOnly_iff :
    u ∈ threeParamOnly G X A B C ↔ u ∈ threeModOnly G X A B C ∧ u ∉ X := .rfl
@[simp, grind =] lemma mem_threeParamPair_iff :
    u ∈ threeParamPair G X A B C ↔ u ∈ threeModPair G X A B C ∧ u ∉ X := .rfl
@[simp, grind =] lemma mem_threeParamTriple_iff :
    u ∈ threeParamTriple G X A B C ↔ u ∈ threeModTriple G X A B C ∧ u ∉ X := .rfl
@[simp, grind =] lemma mem_threeParamCompl_iff :
    u ∈ threeParamCompl G X A B C ↔ u ∈ threeModCompl G X A B C ∧ u ∉ X := .rfl
@[simp, grind =] lemma mem_threeParamShared_iff :
    u ∈ threeParamShared G X A B C ↔ u ∈ threeModShared G X A B C ∧ u ∉ X := .rfl
end Mem
/-- Symmetry of `threeModOnly G X A B C` in the excluded modules $B$ and $C$. -/
theorem threeModOnly_comm : threeModOnly G X A B C = threeModOnly G X A C B :=
  Set.ext fun _ ↦ by simp only [mem_threeModOnly_iff]; tauto
/-- Symmetry of `threeModPair G X A B C` in the intersected modules $A$ and $B$. -/
theorem threeModPair_comm : threeModPair G X A B C = threeModPair G X B A C :=
  Set.ext fun _ ↦ by simp only [mem_threeModPair_iff]; tauto
/-- Symmetry of `threeObsPair G X A B C` in the intersected modules $A$ and $B$. -/
theorem threeObsPair_comm : threeObsPair G X A B C = threeObsPair G X B A C :=
  congrArg (· ∩ X) (threeModPair_comm G X A B C)
/-- Symmetry of `threeParamPair G X A B C` in the intersected modules $A$ and $B$. -/
theorem threeParamPair_comm : threeParamPair G X A B C = threeParamPair G X B A C :=
  congrArg (· ∩ Xᶜ) (threeModPair_comm G X A B C)
/-- Identity $\Psi_{\underline{\underline{A}}} = \Psi_A \cap (\Psi_B \cup \Psi_C)$. -/
theorem threeModShared_eq_inter_union : threeModShared G X A B C =
    ruleOneModule G X A ∩ (ruleOneModule G X B ∪ ruleOneModule G X C) := Set.ext fun _ ↦ by
  simp only [Set.mem_inter_iff, Set.mem_union, mem_threeModShared_iff, mem_threeModOnly_iff]; tauto
/-- Shared slice $\Psi_{\underline{\underline{A}}}$ as union of pairwise and triple overlaps. -/
theorem threeModShared_eq_pair_union_triple : threeModShared G X A B C =
    threeModPair G X A B C ∪ threeModPair G X A C B ∪ threeModTriple G X A B C := Set.ext fun _ ↦ by
  simp only [Set.mem_union, mem_threeModShared_iff, mem_threeModOnly_iff, mem_threeModPair_iff,
    mem_threeModTriple_iff]; tauto
/-- Decomposition $\Psi_A = \Psi_{\underline{A}} \cup \Psi_{\underline{\underline{A}}}$. -/
theorem ruleOneModule_eq_threeModOnly_union_shared :
    ruleOneModule G X A = threeModOnly G X A B C ∪ threeModShared G X A B C :=
  Set.ext fun _ ↦ by simp only [Set.mem_union, mem_threeModShared_iff, mem_threeModOnly_iff]; tauto
/-- Disjointness of $\Psi_{\underline{A}}$ and $\Psi_{\underline{\underline{A}}}$. -/
theorem disjoint_threeModOnly_threeModShared :
    Disjoint (threeModOnly G X A B C) (threeModShared G X A B C) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁
/-- Decomposition $\Theta_{B \setminus A} = \Theta_{\underline{B}} \cup \Theta_{\underline{BC}}$. -/
theorem paramDiff_eq_threeParamOnly_union_pair :
    paramDiff G X B A = threeParamOnly G X B A C ∪ threeParamPair G X B C A := Set.ext fun _ ↦ by
  simp only [Set.mem_union, mem_paramDiff_iff, mem_moduleDiff_iff, mem_threeParamOnly_iff,
    mem_threeModOnly_iff, mem_threeParamPair_iff, mem_threeModPair_iff]; tauto
/-- Disjointness of $\Theta_{\underline{B}}$ and $\Theta_{\underline{BC}}$. -/
theorem disjoint_threeParamOnly_threeParamPair :
    Disjoint (threeParamOnly G X B A C) (threeParamPair G X B C A) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.1.2 (.inr h₂.1.1.2)
/-- Seven-part Venn decomposition of $\Psi_A \cup \Psi_B \cup \Psi_C$. -/
theorem threeMod_seven_part_union : threeModOnly G X A B C ∪ threeModOnly G X B A C ∪
    threeModOnly G X C A B ∪ threeModPair G X A B C ∪ threeModPair G X A C B ∪
    threeModPair G X B C A ∪ threeModTriple G X A B C =
    ruleOneModule G X A ∪ ruleOneModule G X B ∪ ruleOneModule G X C := Set.ext fun _ ↦ by
  simp only [Set.mem_union, mem_threeModOnly_iff, mem_threeModPair_iff, mem_threeModTriple_iff]
  tauto
/-- Eight-part Venn exhaustion of the full vertex set by the seven module regions and $\Psi_S$. -/
theorem threeMod_eight_part_univ : threeModOnly G X A B C ∪ threeModOnly G X B A C ∪
    threeModOnly G X C A B ∪ threeModPair G X A B C ∪ threeModPair G X A C B ∪
    threeModPair G X B C A ∪ threeModTriple G X A B C ∪ threeModCompl G X A B C = Set.univ := by
  rw [threeMod_seven_part_union, threeModCompl_def, Set.union_compl_self]
/-- Identification of $\Psi_S$ with `moduleCompl G X A (B ∪ C)` when $B, C \subseteq X$. -/
theorem threeModCompl_eq_moduleCompl_union {G : Digraph V} {X A B C : Set V}
    (hB : B ⊆ X) (hC : C ⊆ X) : threeModCompl G X A B C = moduleCompl G X A (B ∪ C) :=
  congrArg (·ᶜ) ((Set.union_assoc ..).trans (congrArg _ (ruleOneModule_union hB hC).symm))
/-- Identification of $\Theta_S$ with `paramCompl G X A (B ∪ C)` when $B, C \subseteq X$. -/
theorem threeParamCompl_eq_paramCompl_union {G : Digraph V} {X A B C : Set V}
    (hB : B ⊆ X) (hC : C ⊆ X) : threeParamCompl G X A B C = paramCompl G X A (B ∪ C) :=
  congrArg (· ∩ Xᶜ) (threeModCompl_eq_moduleCompl_union hB hC)
end ThreeModulePartition

-- Lemma 4 (\label{l4}, Section 2.5.2 & Appendix A.6): outgoing arc from Ψ_{BC} and d-separation
section ThreeModuleSeparation
variable {V : Type*}
private lemma exists_adj_threeModOnly_or_obs_of_isSink {G : Digraph V} {X A B C : Set V}
    (hBX : B ⊆ X) {a : V} (ha : a ∈ threeModPair G X B C A) (haB : a ∉ B)
    (hsink : ∀ b ∈ threeModPair G X B C A, ¬ G.Adj a b) :
    ∃ b ∈ threeModOnly G X B A C ∪ B, G.Adj a b := by
  obtain ⟨b, hb_core, hab⟩ : ∃ b ∈ ruleOneCore G X B, G.Adj a b := by
    rcases (ruleOneModule_eq_core_union_parents hBX ▸ ha.1.1) with ⟨v, hv, hav⟩ | ha_pa
    · cases hav using ReflTransGen.head_induction_on with
      | refl => exact (haB hv).elim
      | @head _ b hab hbv _ => exact ⟨b, ⟨v, hv, hbv⟩, ((Digraph.deleteOutEdges_adj ..).mp hab).2⟩
    · exact ha_pa.2
  rw [ruleOneCore_eq_params_union hBX] at hb_core; rcases hb_core with hb_p | hb_o
  · have hbA : b ∉ ruleOneModule G X A := fun ⟨v, hv, hbv⟩ ↦
      ha.2 ⟨v, hv, .head ((Digraph.deleteInEdges_adj ..).mpr ⟨fun h ↦ hb_p.2 h.1, hab⟩) hbv⟩
    exact ⟨b, .inl ⟨hb_p.1, fun h ↦ h.elim hbA fun hbC ↦ hsink b ⟨⟨hb_p.1, hbC⟩, hbA⟩ hab⟩, hab⟩
  · exact ⟨b, .inr hb_o, hab⟩
/-- In a finite acyclic digraph `G` with disjoint observable sets $B, C \subseteq X$, if
$\Psi_{\underline{BC}}$ is nonempty then some directed edge leaves $\Psi_{\underline{BC}}$ into
$(\Psi_{\underline{B}} \cup B) \cup (\Psi_{\underline{C}} \cup C)$. -/
theorem exists_adj_of_threeModPair_nonempty [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {X A B C : Set V} (hBX : B ⊆ X) (hCX : C ⊆ X) (hdisjBC : Disjoint B C)
    (hne : (threeModPair G X B C A).Nonempty) : ∃ a ∈ threeModPair G X B C A,
      ∃ b ∈ (threeModOnly G X B A C ∪ B) ∪ (threeModOnly G X C A B ∪ C), G.Adj a b := by
  have : Nonempty (threeModPair G X B C A) := hne.to_subtype
  obtain ⟨⟨a, ha⟩, hsink⟩ := (hG.induce (threeModPair G X B C A)).exists_isSink
  have hsink' : ∀ b ∈ threeModPair G X B C A, ¬ G.Adj a b := fun b hb hab ↦
    hsink.not_adj ⟨b, hb⟩ (Digraph.induce_adj.mpr hab)
  by_cases haB : a ∈ B
  · obtain ⟨b, hb, hab⟩ := exists_adj_threeModOnly_or_obs_of_isSink hCX
      (threeModPair_comm G X B C A ▸ ha) (Set.disjoint_left.mp hdisjBC haB)
      (fun b hb ↦ hsink' b (threeModPair_comm G X C B A ▸ hb))
    exact ⟨a, ha, b, .inr hb, hab⟩
  · obtain ⟨b, hb, hab⟩ := exists_adj_threeModOnly_or_obs_of_isSink hBX ha haB hsink'
    exact ⟨a, ha, b, .inl hb, hab⟩
/-- For $A, B, C \subseteq X$ with $A \cup B \cup C = X$ and $\Psi_{\underline{BC}} = \emptyset$,
$\Psi_{\underline{B}}$ and $\Psi_{\underline{C}}$ are $d$-separated given $\Psi_A$ in `G`. -/
theorem isDSeparated_threeModOnly_of_threeModPair_eq_empty {G : Digraph V} {X A B C : Set V}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X) (hpart : A ∪ B ∪ C = X)
    (hempty : threeModPair G X B C A = ∅) :
    G.IsDSeparated (threeModOnly G X B A C) (threeModOnly G X C A B) (ruleOneModule G X A) := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated, Digraph.isMoralSeparated_iff]
  set B₀ := threeModOnly G X B A C; set C₀ := threeModOnly G X C A B; set A₀ := ruleOneModule G X A
  have hU : B₀ ∪ C₀ ∪ A₀ = moduleUnion G X A (B ∪ C) := by
    rw [moduleUnion_def, ruleOneModule_union hBX hCX]; ext u
    have hnp := Set.eq_empty_iff_forall_notMem.mp hempty u; rw [mem_threeModPair_iff] at hnp
    simp only [B₀, C₀, A₀, Set.mem_union, mem_threeModOnly_iff]; tauto
  have hW : G.ancestorSet (B₀ ∪ C₀ ∪ A₀) ⊆ B₀ ∪ C₀ ∪ A₀ :=
    (Digraph.isAncestralSet_iff_ancestorSet_eq.mp (hU.symm ▸ isAncestralSet_moduleUnion hAX
      (Set.union_subset hBX hCX) (by rw [← Set.union_assoc, hpart]))).subset
  have hBAC : B ∪ (A ∪ C) = X := by rw [← hpart]; ext; simp only [Set.mem_union]; tauto
  have hCAB : C ∪ (A ∪ B) = X := by rw [← hpart]; ext; simp only [Set.mem_union]; tauto
  have hnot_adj : ∀ {u v : G.ancestorSet (B₀ ∪ C₀ ∪ A₀)}, (u : V) ∈ B₀ → (v : V) ∈ C₀ →
      ¬ (G.induce (G.ancestorSet (B₀ ∪ C₀ ∪ A₀))).moralGraph.Adj u v := fun {u v} hu hv ↦ by
    have hu_d : u.1 ∈ moduleDiff G X B (A ∪ C) := ⟨hu.1, ruleOneModule_union hAX hCX ▸ hu.2⟩
    have hv_dC : v.1 ∈ moduleDiff G X C (A ∪ B) := ⟨hv.1, ruleOneModule_union hAX hBX ▸ hv.2⟩
    have hv_d : v.1 ∈ moduleDiff G X (A ∪ C) B :=
      ⟨ruleOneModule_union hAX hCX ▸ .inr hv.1, fun h ↦ hv.2 (.inr h)⟩
    rw [Digraph.moralGraph_adj]; rintro ⟨_, hab | hba | ⟨c, huc, hvc⟩⟩
    · exact hu.2 (.inr (mem_ruleOneModule_of_adj_mem_ruleOneCore hCX (Digraph.induce_adj.mp hab)
        (moduleDiff_subset_ruleOneCore hCX hCAB hv_dC)))
    · exact hv.2 (.inr (mem_ruleOneModule_of_adj_mem_ruleOneCore hBX (Digraph.induce_adj.mp hba)
        (moduleDiff_subset_ruleOneCore hBX hBAC hu_d)))
    · have hcU : c.1 ∈ moduleUnion G X A (B ∪ C) := hU ▸ hW c.2
      by_cases hc_AC : c.1 ∈ ruleOneModule G X (A ∪ C)
      · by_cases hcB : c.1 ∈ ruleOneModule G X B
        · exact not_vStructure_moduleInter hBX (Set.union_subset hAX hCX) hBAC hu_d ⟨hcB, hc_AC⟩
            hv_d ⟨Digraph.induce_adj.mp huc, Digraph.induce_adj.mp hvc⟩
        · exact hu_d.2 (mem_ruleOneModule_of_adj_mem_ruleOneCore (Set.union_subset hAX hCX)
            (Digraph.induce_adj.mp huc) (moduleDiff_subset_ruleOneCore (Set.union_subset hAX hCX)
              (Set.union_comm _ _ ▸ hBAC) ⟨hc_AC, hcB⟩))
      · have hcB : c.1 ∈ ruleOneModule G X B := by
          rw [mem_moduleUnion_iff, ruleOneModule_union hBX hCX, Set.mem_union] at hcU
          rw [ruleOneModule_union hAX hCX, Set.mem_union] at hc_AC; tauto
        exact hv_d.2 (mem_ruleOneModule_of_adj_mem_ruleOneCore hBX (Digraph.induce_adj.mp hvc)
          (moduleDiff_subset_ruleOneCore hBX hBAC ⟨hcB, hc_AC⟩))
  intro x hx y hy _ _ p; by_contra hnoA; push Not at hnoA
  have hwalk : ∀ {u v} (q : (G.induce (G.ancestorSet (B₀ ∪ C₀ ∪ A₀))).moralGraph.Walk u v),
      (u : V) ∈ B₀ → (v : V) ∈ C₀ → (∀ w ∈ q.support, (w : V) ∉ A₀) → False := fun q ↦ by
    induction q with
    | nil => exact fun huB huC _ ↦ huC.2 (.inr huB.1)
    | @cons a b _ hadj rest ih =>
      intro haB hvC hrestA; rcases hW b.2 with (hbB | hbC) | hbA
      · exact ih hbB hvC fun w hw ↦ hrestA w (List.mem_cons_of_mem a hw)
      · exact hnot_adj haB hbC hadj
      · exact hrestA b (List.mem_cons_of_mem a rest.start_mem_support) hbA
  exact hwalk p hx hy hnoA
end ThreeModuleSeparation

-- Rule 5 (\label{Ar5}, Section 2.5.2, Figure 5) and Item 3 of README.md#formalization-notes
section ThreeModuleOrderingSection
variable {V : Type*}
/-- Existence of an edge in `G` from $\Psi_{\underline{BC}}$ to $\Psi_{\underline{C}} \cup C$. -/
def ThreeModEdgeBC (G : Digraph V) (X A B C : Set V) : Prop :=
  ∃ b ∈ threeModPair G X B C A, ∃ c ∈ threeModOnly G X C A B ∪ C, G.Adj b c
@[simp, grind =] lemma threeModEdgeBC_iff {G : Digraph V} {X A B C : Set V} :
    ThreeModEdgeBC G X A B C ↔
      ∃ b ∈ threeModPair G X B C A, ∃ c ∈ threeModOnly G X C A B ∪ C, G.Adj b c := .rfl
-- Item 3 of README.md#formalization-notes: literal printed condition in Rule 5.2(a)(i)
-- (\label{Ar5}, line 783)
/-- Existence of a directed edge in `G` from $\Psi_{B \cap C}$ into $\Psi_{B \setminus C}$. -/
def LiteralRuleFive2ai (G : Digraph V) (X B C : Set V) : Prop :=
  ∃ b ∈ moduleInter G X B C, ∃ c ∈ moduleDiff G X B C, G.Adj b c
@[simp, grind =] lemma literalRuleFive2ai_iff {G : Digraph V} {X B C : Set V} :
    LiteralRuleFive2ai G X B C ↔
      ∃ b ∈ moduleInter G X B C, ∃ c ∈ moduleDiff G X B C, G.Adj b c := .rfl
/-- Equivalence of `LiteralRuleFive2ai G X B C` with `ModulePrecedes G X C B`. -/
theorem literalRuleFive2ai_iff_modulePrecedes_swap {G : Digraph V} {X B C : Set V} :
    LiteralRuleFive2ai G X B C ↔ ModulePrecedes G X C B := by
  rw [literalRuleFive2ai_iff, modulePrecedes_iff, moduleInter_comm]
/-- Six-vertex acyclic digraph and observable three-partition with $(B \cup C) \rightharpoonup A$,
$\neg(A \rightharpoonup (B \cup C))$, nonempty $\Psi_{A \cap B}$ and $\Psi_{A \cap C}$,
$B \rightharpoonup C$, and $\neg(C \rightharpoonup B)$ refuting `LiteralRuleFive2ai G X B C`. -/
theorem exists_fin_six_literalRuleFive2ai_swapped :
    ∃ (G : Digraph (Fin 6)) (X A B C : Set (Fin 6)),
      G.IsAcyclic ∧ A ⊆ X ∧ B ⊆ X ∧ C ⊆ X ∧ A ∪ B ∪ C = X ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        ModulePrecedes G X (B ∪ C) A ∧ ¬ ModulePrecedes G X A (B ∪ C) ∧
        (moduleInter G X A B).Nonempty ∧ (moduleInter G X A C).Nonempty ∧
        ModulePrecedes G X B C ∧ ¬ ModulePrecedes G X C B ∧
        ¬ LiteralRuleFive2ai G X B C ∧ LiteralRuleFive2ai G X C B := by
  let G : Digraph (Fin 6) := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
    (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 3) ∨ (u = 4 ∧ v = 5)⟩
  let X : Set (Fin 6) := {3, 4, 5}; let A : Set (Fin 6) := {3}
  let B : Set (Fin 6) := {4}; let C : Set (Fin 6) := {5}
  have hacyc : G.IsAcyclic := by
    let rk : Fin 6 → ℕ := fun | 0 | 1 | 2 => 0 | 4 => 1 | 5 => 2 | 3 => 3
    have hstep : ∀ {a b : Fin 6}, G.Adj a b → rk a < rk b := by decide
    have hlt : ∀ {a b : Fin 6}, TransGen G.Adj a b → rk a < rk b := fun hab ↦ by
      induction hab with | single h => exact hstep h | tail _ h ih => exact ih.trans (hstep h)
    exact fun v hv ↦ (hlt hv).ne rfl
  have hmod : ∀ x ∈ X, ∀ u : Fin 6, u ∈ ruleOneModule G X {x} ↔ u = x ∨ G.Adj u x := fun x hx u ↦
    ⟨fun ⟨v, hv, huv⟩ ↦ by
      cases Set.mem_singleton_iff.mp hv; induction huv using ReflTransGen.head_induction_on with
      | refl => exact .inl rfl
      | @head c d hcd hdx ih =>
        obtain ⟨hd, hGcd⟩ := (Digraph.deleteInEdges_adj ..).mp hcd
        refine (ih ⟨x, rfl, hdx⟩).elim (fun h ↦ .inr (h ▸ hGcd)) fun hGdx ↦ (hd ⟨?_, ?_⟩).elim <;>
          (fin_cases c <;> fin_cases d <;> fin_cases x <;> revert hGcd hGdx hx <;> decide),
    fun h ↦ h.elim (fun h ↦ ⟨x, rfl, h ▸ .refl⟩) fun hux ↦
      ⟨x, rfl, .single ((Digraph.deleteInEdges_adj ..).mpr ⟨fun h ↦ h.2 rfl, hux⟩)⟩⟩
  have hmodA : ruleOneModule G X A = {0, 3, 4, 5} :=
    Set.ext fun u ↦ by rw [hmod 3 (by decide) u]; fin_cases u <;> decide
  have hmodB : ruleOneModule G X B = {1, 4} :=
    Set.ext fun u ↦ by rw [hmod 4 (by decide) u]; fin_cases u <;> decide
  have hmodC : ruleOneModule G X C = {2, 4, 5} :=
    Set.ext fun u ↦ by rw [hmod 5 (by decide) u]; fin_cases u <;> decide
  have ⟨hAX, hBX, hCX⟩ : A ⊆ X ∧ B ⊆ X ∧ C ⊆ X := by simp [A, B, C, X]
  have hmodBC : ruleOneModule G X (B ∪ C) = {1, 2, 4, 5} := by
    rw [ruleOneModule_union hBX hCX, hmodB, hmodC]; ext u; fin_cases u <;> decide
  have hnot_A_BC : ¬ ModulePrecedes G X A (B ∪ C) := fun ⟨u, hu, v, hv, huv⟩ ↦ by
    simp only [mem_moduleInter_iff, mem_moduleDiff_iff, hmodA, hmodBC, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv; fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide
  have hnot_CB : ¬ ModulePrecedes G X C B := fun ⟨u, hu, v, hv, huv⟩ ↦ by
    simp only [mem_moduleInter_iff, mem_moduleDiff_iff, hmodB, hmodC, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv; fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide
  have hBC : ModulePrecedes G X B C := ⟨4, by rw [mem_moduleInter_iff, hmodB, hmodC]; decide,
    5, by rw [mem_moduleDiff_iff, hmodC, hmodB]; decide, by decide⟩
  exact ⟨G, X, A, B, C, hacyc, hAX, hBX, hCX, by ext v; fin_cases v <;> decide,
    by simp [A, B], by simp [A, C], by simp [B, C],
    ⟨4, by rw [mem_moduleInter_iff, hmodBC, hmodA]; decide,
      3, by rw [mem_moduleDiff_iff, hmodA, hmodBC]; decide, by decide⟩,
    hnot_A_BC, ⟨4, by rw [mem_moduleInter_iff, hmodA, hmodB]; decide⟩,
    ⟨4, by rw [mem_moduleInter_iff, hmodA, hmodC]; decide⟩, hBC, hnot_CB,
    mt literalRuleFive2ai_iff_modulePrecedes_swap.mp hnot_CB,
    literalRuleFive2ai_iff_modulePrecedes_swap.mpr hBC⟩
/-- Qualitative directed ordering configurations among three modules $A$, $B$, and $C$. -/
inductive ThreeModuleOrdering : Type
  | /-- $A \rightharpoonup B \rightharpoonup C$. -/ chainABC
  | /-- $A \rightharpoonup C \rightharpoonup B$. -/ chainACB
  | /-- $A \rightharpoonup (B, C)$. -/ forkA_BC
  | /-- $(A, C) \rightharpoonup B$. -/ joinAC_B
  | /-- $(A, B) \rightharpoonup C$. -/ joinAB_C
  | /-- $(C, (A \rightharpoonup B))$. -/ disjointC_AB
  | /-- $(B, (A \rightharpoonup C))$. -/ disjointB_AC
  | /-- $B \rightharpoonup C \rightharpoonup A$. -/ chainBCA
  | /-- $C \rightharpoonup B \rightharpoonup A$. -/ chainCBA
  | /-- $(B, C) \rightharpoonup A$. -/ joinBC_A
  | /-- $B \rightharpoonup (A, C)$. -/ forkB_AC
  | /-- $C \rightharpoonup (A, B)$. -/ forkC_AB
  | /-- $(C, (B \rightharpoonup A))$. -/ disjointC_BA
  | /-- $(B, (C \rightharpoonup A))$. -/ disjointB_CA
  | /-- $(A, (B \rightharpoonup C))$. -/ disjointA_BC
  | /-- $(A, (C \rightharpoonup B))$. -/ disjointA_CB
  | /-- $(A, B, C)$ mutually unordered. -/ unorderedABC
  deriving DecidableEq
/-- Three-module ordering predicate on `G` when splitting $B \cup C$ relative to $A$, using
`ModulePrecedes` when both $\Psi_{A \cap B}$ and $\Psi_{A \cap C}$ are nonempty. -/
def IsRuleFiveOrdering (G : Digraph V) (X A B C : Set V) : ThreeModuleOrdering → Prop :=
  let pA := ModulePrecedes G X A (B ∪ C); let pBC := ModulePrecedes G X (B ∪ C) A
  let uA := ModulesUnordered G X A (B ∪ C); let eBC := threeModPair G X B C A = ∅
  let nAB := (moduleInter G X A B).Nonempty; let nAC := (moduleInter G X A C).Nonempty
  let eAB := moduleInter G X A B = ∅; let eAC := moduleInter G X A C = ∅
  let rBC := ThreeModEdgeBC G X A B C; let rCB := ThreeModEdgeBC G X A C B
  fun
  | .chainABC => pA ∧ nAB ∧ rBC
  | .chainACB => pA ∧ nAC ∧ rCB
  | .forkA_BC => pA ∧ nAB ∧ nAC ∧ eBC
  | .joinAC_B => pA ∧ nAB ∧ eAC ∧ rCB
  | .joinAB_C => pA ∧ nAC ∧ eAB ∧ rBC
  | .disjointC_AB => pA ∧ nAB ∧ eAC ∧ eBC
  | .disjointB_AC => pA ∧ nAC ∧ eAB ∧ eBC
  | .chainBCA => pBC ∧ nAC ∧ ((nAB ∧ ModulePrecedes G X B C) ∨ (eAB ∧ rBC))
  | .chainCBA => pBC ∧ nAB ∧ ((nAC ∧ ModulePrecedes G X C B) ∨ (eAC ∧ rCB))
  | .joinBC_A => pBC ∧ nAB ∧ nAC ∧ moduleInter G X B C = ∅
  | .forkB_AC => pBC ∧ nAB ∧ eAC ∧ rBC
  | .forkC_AB => pBC ∧ nAC ∧ eAB ∧ rCB
  | .disjointC_BA => pBC ∧ nAB ∧ eAC ∧ eBC
  | .disjointB_CA => pBC ∧ nAC ∧ eAB ∧ eBC
  | .disjointA_BC => uA ∧ eAB ∧ eAC ∧ rBC
  | .disjointA_CB => uA ∧ eAB ∧ eAC ∧ rCB
  | .unorderedABC => uA ∧ eAB ∧ eAC ∧ eBC
/-- If $A \rightharpoonup (B \cup C)$ with $B, C \subseteq X$, then $\Psi_{A \cap B}$ or
$\Psi_{A \cap C}$ is nonempty. -/
theorem nonempty_moduleInter_or_of_modulePrecedes_union {G : Digraph V} {X A B C : Set V}
    (hB : B ⊆ X) (hC : C ⊆ X) (hprec : ModulePrecedes G X A (B ∪ C)) :
    (moduleInter G X A B).Nonempty ∨ (moduleInter G X A C).Nonempty := by
  obtain ⟨u, hu, _, _, _⟩ := hprec; rw [mem_moduleInter_iff, ruleOneModule_union hB hC] at hu
  exact hu.2.elim (fun h ↦ .inl ⟨u, hu.1, h⟩) (fun h ↦ .inr ⟨u, hu.1, h⟩)
/-- Every finite acyclic digraph with pairwise-disjoint observable subsets $A, B, C \subseteq X$
admits at least one `ThreeModuleOrdering` satisfying `IsRuleFiveOrdering G X A B C`. -/
theorem exists_isRuleFiveOrdering [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ ord : ThreeModuleOrdering, IsRuleFiveOrdering G X A B C ord := by
  have hP : threeModPair G X B C A = ∅ ∨ ThreeModEdgeBC G X A B C ∨ ThreeModEdgeBC G X A C B :=
    (Set.eq_empty_or_nonempty _).imp_right fun hne ↦ by
      obtain ⟨a, ha, b, hb | hb, hab⟩ := exists_adj_of_threeModPair_nonempty hG hBX hCX hBC hne
      exacts [.inr ⟨a, threeModPair_comm G X B C A ▸ ha, b, hb, hab⟩, .inl ⟨a, ha, b, hb, hab⟩]
  by_cases hA : ModulePrecedes G X A (B ∪ C)
  · rcases Set.eq_empty_or_nonempty (moduleInter G X A B) with hAB_e | hAB_n <;>
    rcases Set.eq_empty_or_nonempty (moduleInter G X A C) with hAC_e | hAC_n
    · exact ((nonempty_moduleInter_or_of_modulePrecedes_union hBX hCX hA).elim
        (·.ne_empty hAB_e) (·.ne_empty hAC_e)).elim
    · rcases hP with h | h | h; exacts [⟨.disjointB_AC, hA, hAC_n, hAB_e, h⟩,
        ⟨.joinAB_C, hA, hAC_n, hAB_e, h⟩, ⟨.chainACB, hA, hAC_n, h⟩]
    · rcases hP with h | h | h; exacts [⟨.disjointC_AB, hA, hAB_n, hAC_e, h⟩,
        ⟨.chainABC, hA, hAB_n, h⟩, ⟨.joinAC_B, hA, hAB_n, hAC_e, h⟩]
    · rcases hP with h | h | h; exacts [⟨.forkA_BC, hA, hAB_n, hAC_n, h⟩,
        ⟨.chainABC, hA, hAB_n, h⟩, ⟨.chainACB, hA, hAC_n, h⟩]
  · by_cases hBC_A : ModulePrecedes G X (B ∪ C) A
    · rcases Set.eq_empty_or_nonempty (moduleInter G X A B) with hAB_e | hAB_n <;>
      rcases Set.eq_empty_or_nonempty (moduleInter G X A C) with hAC_e | hAC_n
      · obtain ⟨u, hu, _, _, _⟩ := hBC_A
        rw [mem_moduleInter_iff, ruleOneModule_union hBX hCX] at hu
        exact hu.1.elim (fun h ↦ (Set.eq_empty_iff_forall_notMem.mp hAB_e u ⟨hu.2, h⟩).elim)
          (fun h ↦ (Set.eq_empty_iff_forall_notMem.mp hAC_e u ⟨hu.2, h⟩).elim)
      · rcases hP with h | h | h; exacts [⟨.disjointB_CA, hBC_A, hAC_n, hAB_e, h⟩,
          ⟨.chainBCA, hBC_A, hAC_n, .inr ⟨hAB_e, h⟩⟩, ⟨.forkC_AB, hBC_A, hAC_n, hAB_e, h⟩]
      · rcases hP with h | h | h; exacts [⟨.disjointC_BA, hBC_A, hAB_n, hAC_e, h⟩,
          ⟨.forkB_AC, hBC_A, hAB_n, hAC_e, h⟩, ⟨.chainCBA, hBC_A, hAB_n, .inr ⟨hAC_e, h⟩⟩]
      · by_cases hB_C : ModulePrecedes G X B C
        · exact ⟨.chainBCA, hBC_A, hAC_n, .inl ⟨hAB_n, hB_C⟩⟩
        · by_cases hC_B : ModulePrecedes G X C B
          · exact ⟨.chainCBA, hBC_A, hAB_n, .inl ⟨hAC_n, hC_B⟩⟩
          · exact ⟨.joinBC_A, hBC_A, hAB_n, hAC_n,
              moduleInter_eq_empty_of_modulesUnordered hG hBX hCX hBC ⟨hB_C, hC_B⟩⟩
    · have hU_e := Set.eq_empty_iff_forall_notMem.mp <| moduleInter_eq_empty_of_modulesUnordered
        hG hAX (Set.union_subset hBX hCX) (Disjoint.union_right hAB hAC) ⟨hA, hBC_A⟩
      have hAB_e : moduleInter G X A B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hU_e u ⟨hu.1, ruleOneModule_union hBX hCX ▸ .inl hu.2⟩
      have hAC_e : moduleInter G X A C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hU_e u ⟨hu.1, ruleOneModule_union hBX hCX ▸ .inr hu.2⟩
      rcases hP with h | h | h; exacts [⟨.unorderedABC, ⟨hA, hBC_A⟩, hAB_e, hAC_e, h⟩,
        ⟨.disjointA_BC, ⟨hA, hBC_A⟩, hAB_e, hAC_e, h⟩,
        ⟨.disjointA_CB, ⟨hA, hBC_A⟩, hAB_e, hAC_e, h⟩]
end ThreeModuleOrderingSection

-- Section 2.5.3 (lines 868–885): parent-set inclusions and chain parameter partition
section ThreeModuleParentInclusions
variable {V : Type*} {G : Digraph V} {X A B C : Set V}
private lemma mem_ruleOneModule_of_adj_obs {S : Set V} (hX : S ⊆ X) {u v : V}
    (huv : G.Adj u v) (hv : v ∈ S) : u ∈ ruleOneModule G X S :=
  mem_ruleOneModule_of_adj_mem_ruleOneCore hX huv ((G.deleteOutEdges X).subset_ancestorSet _ hv)
private lemma mem_ruleOneModule_of_adj_param {S : Set V} (hX : S ⊆ X) {u v : V}
    (huv : G.Adj u v) (hv : v ∈ ruleOneModule G X S) (hvX : v ∉ X) : u ∈ ruleOneModule G X S := by
  have hp : v ∈ ruleOneParams G X S := ⟨hv, hvX⟩; rw [ruleOneParams_eq_ruleOneCore_diff hX] at hp
  exact mem_ruleOneModule_of_adj_mem_ruleOneCore hX huv hp.1
/-- Parent-set bound for $\Theta_{\underline{B}}$ when $B \subseteq X$. -/
theorem dagParents_threeParamOnly_B_subset (hBX : B ⊆ X) :
    dagParents G (threeParamOnly G X B A C) ⊆ threeParamShared G X B A C ∪ ruleOneObs G X B := by
  rintro u ⟨hu_not, v, hv, huv⟩; have huB := mem_ruleOneModule_of_adj_param hBX huv hv.1.1 hv.2
  by_cases huX : u ∈ X; exacts [.inr ⟨huB, huX⟩, .inl ⟨⟨huB, fun h ↦ hu_not ⟨h, huX⟩⟩, huX⟩]
/-- Parent-set bound for $\Theta_{\underline{BC}}$ when $B, C \subseteq X$. -/
theorem dagParents_threeParamPair_BC_subset (hBX : B ⊆ X) (hCX : C ⊆ X) :
    dagParents G (threeParamPair G X B C A) ⊆ threeParamTriple G X A B C ∪ obsInter G X B C := by
  rintro u ⟨hu_not, v, hv, huv⟩; have huB := mem_ruleOneModule_of_adj_param hBX huv hv.1.1.1 hv.2
  have huC := mem_ruleOneModule_of_adj_param hCX huv hv.1.1.2 hv.2
  by_cases huX : u ∈ X; exacts [.inr ⟨⟨huB, huC⟩, huX⟩,
    .inl ⟨⟨⟨by_contra fun hA ↦ hu_not ⟨⟨⟨huB, huC⟩, hA⟩, huX⟩, huB⟩, huC⟩, huX⟩]
/-- Parent-set bound for $X_{\underline{B}}$ when $B \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsOnly_B_subset (hBX : B ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsOnly G X B A C) ⊆ ruleOneParams G X B ∪ threeObsShared G X B A C := by
  rintro u ⟨hu_not, v, hv, huv⟩
  have hv_XB : v ∈ B := by
    rcases (hpart.symm ▸ hv.2 : v ∈ A ∪ B ∪ C) with (hA | hB) | hC
    exacts [(hv.1.2 (.inl (subset_ruleOneModule G X A hA))).elim, hB,
      (hv.1.2 (.inr (subset_ruleOneModule G X C hC))).elim]
  have huB := mem_ruleOneModule_of_adj_obs hBX huv hv_XB
  by_cases huX : u ∈ X; exacts [.inr ⟨⟨huB, fun h ↦ hu_not ⟨h, huX⟩⟩, huX⟩, .inl ⟨huB, huX⟩]
/-- Parent-set bound for $X_{\underline{AB}} \cap B$ when $B \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsPair_AB_inter_subset (hBX : B ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsPair G X A B C ∩ B) ⊆ ruleOneParams G X B ∪
      (ruleOneObs G X B \ threeObsPair G X A B C) ∪ (threeObsPair G X A B C ∩ A) := by
  rintro u ⟨hu_not, v, ⟨_, hv_XB⟩, huv⟩
  have huB := mem_ruleOneModule_of_adj_obs hBX huv hv_XB; by_cases huX : u ∈ X
  · by_cases hu_AB : u ∈ threeObsPair G X A B C
    · refine .inr ⟨hu_AB, ?_⟩; rcases (hpart.symm ▸ huX : u ∈ A ∪ B ∪ C) with (hA | hB) | hC
      exacts [hA, (hu_not ⟨hu_AB, hB⟩).elim, (hu_AB.1.2 (subset_ruleOneModule G X C hC)).elim]
    · exact .inl (.inr ⟨⟨huB, huX⟩, hu_AB⟩)
  · exact .inl (.inl ⟨huB, huX⟩)
private lemma union_perm_eq {S₁ S₂ S₃ T₁ T₂ T₃ : Set V}
    (h : ∀ u, (u ∈ S₁ ∨ u ∈ S₂ ∨ u ∈ S₃) ↔ (u ∈ T₁ ∨ u ∈ T₂ ∨ u ∈ T₃))
    (hX : S₁ ∪ S₂ ∪ S₃ = X) : T₁ ∪ T₂ ∪ T₃ = X := by
  rw [← hX]; ext u; simp only [Set.mem_union]; have := h u; tauto
/-- Parent-set bound for $X_{\underline{BC}} \cap B$ when $B \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsPair_BC_inter_subset (hBX : B ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsPair G X B C A ∩ B) ⊆ ruleOneParams G X B ∪
      (ruleOneObs G X B \ threeObsPair G X B C A) ∪ (threeObsPair G X B C A ∩ C) :=
  threeObsPair_comm G X B C A ▸ dagParents_threeObsPair_AB_inter_subset hBX
    (union_perm_eq (fun _ ↦ by tauto) hpart)
/-- Parent-set bound for $X_{\underline{ABC}} \cap B$ when $B \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsTriple_inter_subset (hBX : B ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsTriple G X A B C ∩ B) ⊆ ruleOneParams G X B ∪
      (ruleOneObs G X B \ threeObsTriple G X A B C) ∪ (threeObsTriple G X A B C ∩ (A ∪ C)) := by
  rintro u ⟨hu_not, v, ⟨_, hv_XB⟩, huv⟩
  have huB := mem_ruleOneModule_of_adj_obs hBX huv hv_XB; by_cases huX : u ∈ X
  · by_cases hu_ABC : u ∈ threeObsTriple G X A B C
    · refine .inr ⟨hu_ABC, ?_⟩; rcases (hpart.symm ▸ huX : u ∈ A ∪ B ∪ C) with (hA | hB) | hC
      exacts [.inl hA, (hu_not ⟨hu_ABC, hB⟩).elim, .inr hC]
    · exact .inl (.inr ⟨⟨huB, huX⟩, hu_ABC⟩)
  · exact .inl (.inl ⟨huB, huX⟩)
/-- Parent-set bound for $\Theta_{\underline{C}}$ when $C \subseteq X$. -/
theorem dagParents_threeParamOnly_C_subset (hCX : C ⊆ X) :
    dagParents G (threeParamOnly G X C A B) ⊆ threeParamShared G X C A B ∪ ruleOneObs G X C :=
  dagParents_threeParamOnly_B_subset hCX
/-- Parent-set bound for $X_{\underline{C}}$ when $C \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsOnly_C_subset (hCX : C ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsOnly G X C A B) ⊆ ruleOneParams G X C ∪ threeObsShared G X C A B :=
  dagParents_threeObsOnly_B_subset hCX (union_perm_eq (fun _ ↦ by tauto) hpart)
/-- Parent-set bound for $X_{\underline{BC}} \cap C$ when $C \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsPair_BC_inter_C_subset (hCX : C ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsPair G X B C A ∩ C) ⊆ ruleOneParams G X C ∪
      (ruleOneObs G X C \ threeObsPair G X B C A) ∪ (threeObsPair G X B C A ∩ B) :=
  dagParents_threeObsPair_AB_inter_subset hCX (union_perm_eq (fun _ ↦ by tauto) hpart)
/-- Parent-set bound for $X_{\underline{AC}} \cap C$ when $C \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsPair_AC_inter_C_subset (hCX : C ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsPair G X A C B ∩ C) ⊆ ruleOneParams G X C ∪
      (ruleOneObs G X C \ threeObsPair G X A C B) ∪ (threeObsPair G X A C B ∩ A) :=
  dagParents_threeObsPair_AB_inter_subset hCX (union_perm_eq (fun _ ↦ by tauto) hpart)
/-- Parent-set bound for $X_{\underline{ABC}} \cap C$ when $C \subseteq X = A \cup B \cup C$. -/
theorem dagParents_threeObsTriple_inter_C_subset (hCX : C ⊆ X) (hpart : A ∪ B ∪ C = X) :
    dagParents G (threeObsTriple G X A B C ∩ C) ⊆ ruleOneParams G X C ∪
      (ruleOneObs G X C \ threeObsTriple G X A B C) ∪ (threeObsTriple G X A B C ∩ (A ∪ B)) := by
  rw [show threeObsTriple G X A B C = threeObsTriple G X A C B by
    ext; simp only [mem_threeObsTriple_iff, mem_threeModTriple_iff]; tauto]
  exact dagParents_threeObsTriple_inter_subset hCX (union_perm_eq (fun _ ↦ by tauto) hpart)
/-- Pairwise-disjoint partition of $X^\mathsf{c}$ into $\Theta_S$, $\Theta_{\underline{C}}$,
$\Theta_{B \setminus A}$, and $\Theta_A$. -/
theorem threeParam_chain_partition (G : Digraph V) (X A B C : Set V) :
    Disjoint (threeParamCompl G X A B C) (threeParamOnly G X C A B) ∧
      Disjoint (threeParamCompl G X A B C) (paramDiff G X B A) ∧
      Disjoint (threeParamCompl G X A B C) (ruleOneParams G X A) ∧
      Disjoint (threeParamOnly G X C A B) (paramDiff G X B A) ∧
      Disjoint (threeParamOnly G X C A B) (ruleOneParams G X A) ∧
      Disjoint (paramDiff G X B A) (ruleOneParams G X A) ∧
      threeParamCompl G X A B C ∪ threeParamOnly G X C A B ∪
        paramDiff G X B A ∪ ruleOneParams G X A = Xᶜ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Set.ext fun _ ↦ ?_⟩ <;> try refine Set.disjoint_left.mpr ?_
  exacts [fun _ h₁ h₂ ↦ h₁.1 (.inr h₂.1.1), fun _ h₁ h₂ ↦ h₁.1 (.inl (.inr h₂.1.1)),
    fun _ h₁ h₂ ↦ h₁.1 (.inl (.inl h₂.1)), fun _ h₁ h₂ ↦ h₁.1.2 (.inr h₂.1.1),
    fun _ h₁ h₂ ↦ h₁.1.2 (.inl h₂.1), fun _ h₁ h₂ ↦ h₁.1.2 h₂.1, by
      simp only [Set.mem_union, Set.mem_compl_iff, mem_threeParamCompl_iff, mem_threeModCompl_iff,
        mem_threeParamOnly_iff, mem_threeModOnly_iff, mem_paramDiff_iff, mem_moduleDiff_iff,
        mem_ruleOneParams_iff]; tauto]
end ThreeModuleParentInclusions

namespace DAGMarkovModel
private lemma measurable_updateSlice_prod {V : Type*} {Ω : V → Type*}
    [∀ v, MeasurableSpace (Ω v)] {S : Set V} :
    Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ updateSlice S p.1 p.2) := by
  rw [measurable_pi_iff]; intro v; by_cases hv : v ∈ S
  · simpa [hv] using (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.2 ⟨v, hv⟩ from
      (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_snd)
  · simpa [hv] using (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.1 v from
      (measurable_pi_apply v).comp measurable_fst)
section ThreeModCutParts
variable {V : Type*} {G : Digraph V}
private structure ThreeModCutPart (G : Digraph V)
    (X A B C Θ_B Θ_C P_C P_B : Set V) : Prop where
  hPC_eq : P_C = ruleOneParams G X C \ Θ_C
  hPB_eq : P_B = ruleOneParams G X B \ Θ_B
  hdisj_SC : Disjoint (threeParamCompl G X A B C) P_C
  hdisj_SB : Disjoint (threeParamCompl G X A B C) P_B
  hdisj_SA : Disjoint (threeParamCompl G X A B C) (ruleOneParams G X A)
  hdisj_CB : Disjoint P_C P_B
  hdisj_CA : Disjoint P_C (ruleOneParams G X A)
  hdisj_BA : Disjoint P_B (ruleOneParams G X A)
  hpart : threeParamCompl G X A B C ∪ P_C ∪ P_B ∪ ruleOneParams G X A = Xᶜ
  hmodA_C : Disjoint (ruleOneModule G X A) P_C
  hmodB_C : Disjoint (ruleOneModule G X B) P_C
  hmodA_B : Disjoint (ruleOneModule G X A) P_B

private lemma threeModCutFork_part {X A B C : Set V} (hBC : threeParamPair G X B C A = ∅) :
    ThreeModCutPart G X A B C (paramInter G X A B) (paramInter G X A C)
      (threeParamOnly G X C A B) (threeParamOnly G X B A C) := by
  have hnotBC : ∀ u, u ∉ threeParamPair G X B C A := fun u h ↦ by simp [hBC] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; have := hnotBC u; simp only [Set.mem_sdiff, mem_threeParamOnly_iff,
      mem_threeModOnly_iff, mem_ruleOneParams_iff, mem_paramInter_iff, mem_moduleInter_iff,
      mem_threeParamPair_iff, mem_threeModPair_iff] at *; tauto
  · ext u; have := hnotBC u; simp only [Set.mem_sdiff, mem_threeParamOnly_iff,
      mem_threeModOnly_iff, mem_ruleOneParams_iff, mem_paramInter_iff, mem_moduleInter_iff,
      mem_threeParamPair_iff, mem_threeModPair_iff] at *; tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inr h2.1.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inr h2.1.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inl h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inr h2.1.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inl h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inl h2.1)
  · ext u; have := hnotBC u; simp only [Set.mem_union, Set.mem_compl_iff,
      mem_threeParamCompl_iff, mem_threeModCompl_iff, mem_threeParamOnly_iff, mem_threeModOnly_iff,
      mem_ruleOneParams_iff, mem_threeParamPair_iff, mem_threeModPair_iff] at *; tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inl h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inr h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inl h1)

private lemma threeModCutJoin_part {X A B C : Set V} (hAB : paramInter G X A B = ∅) :
    ThreeModCutPart G X A B C ∅ (threeParamShared G X C A B)
      (threeParamOnly G X C A B) (ruleOneParams G X B) := by
  have hnotAB : ∀ u, u ∉ paramInter G X A B := fun u h ↦ by simp [hAB] at h
  refine ⟨?_, Set.sdiff_empty.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_sdiff, mem_threeParamOnly_iff, mem_threeModOnly_iff,
      mem_ruleOneParams_iff, mem_threeParamShared_iff, mem_threeModShared_iff]; tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inr h2.1.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inr h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inl h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inr h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inl h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h2.1, h1.1⟩, h2.2⟩
  · ext u; simp only [Set.mem_union, Set.mem_compl_iff, mem_threeParamCompl_iff,
      mem_threeModCompl_iff, mem_threeParamOnly_iff, mem_threeModOnly_iff, mem_ruleOneParams_iff]
    tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inl h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inr h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h1, h2.1⟩, h2.2⟩

private lemma threeModCutPartial_part {X A B C : Set V}
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅) :
    ThreeModCutPart G X A B C ∅ (paramInter G X B C)
      (threeParamOnly G X C A B) (ruleOneParams G X B) := by
  have hnotAB : ∀ u, u ∉ paramInter G X A B := fun u h ↦ by simp [hAB] at h
  have hnotAC : ∀ u, u ∉ paramInter G X A C := fun u h ↦ by simp [hAC] at h
  refine ⟨?_, Set.sdiff_empty.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; have := hnotAC u; simp only [Set.mem_sdiff, mem_threeParamOnly_iff,
      mem_threeModOnly_iff, mem_ruleOneParams_iff, mem_paramInter_iff, mem_moduleInter_iff] at *
    tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inr h2.1.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inr h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inl h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inr h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 (.inl h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h2.1, h1.1⟩, h2.2⟩
  · ext u; have := hnotAC u; simp only [Set.mem_union, Set.mem_compl_iff,
      mem_threeParamCompl_iff, mem_threeModCompl_iff, mem_threeParamOnly_iff, mem_threeModOnly_iff,
      mem_ruleOneParams_iff, mem_paramInter_iff, mem_moduleInter_iff] at *; tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inl h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 (.inr h1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h1, h2.1⟩, h2.2⟩

private lemma threeModCutUnordered_part {X A B C : Set V}
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅)
    (hBC : paramInter G X B C = ∅) :
    ThreeModCutPart G X A B C ∅ ∅ (ruleOneParams G X C) (ruleOneParams G X B) := by
  have hnotAB : ∀ u, u ∉ paramInter G X A B := fun u h ↦ by simp [hAB] at h
  have hnotAC : ∀ u, u ∉ paramInter G X A C := fun u h ↦ by simp [hAC] at h
  have hnotBC : ∀ u, u ∉ paramInter G X B C := fun u h ↦ by simp [hBC] at h
  refine ⟨Set.sdiff_empty.symm, Set.sdiff_empty.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inr h2.1)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inr h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (.inl (.inl h2.1))
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotBC _ ⟨⟨h2.1, h1.1⟩, h2.2⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAC _ ⟨⟨h2.1, h1.1⟩, h2.2⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h2.1, h1.1⟩, h2.2⟩
  · ext u; simp only [Set.mem_union, Set.mem_compl_iff, mem_threeParamCompl_iff,
      mem_threeModCompl_iff, mem_ruleOneParams_iff]; tauto
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAC _ ⟨⟨h1, h2.1⟩, h2.2⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotBC _ ⟨⟨h1, h2.1⟩, h2.2⟩
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotAB _ ⟨⟨h1, h2.1⟩, h2.2⟩
end ThreeModCutParts

-- Definition 6 (\label{DE3}, Section 2.5.3): three-module cut distributions and normalization
section ThreeModuleCutDistributions
variable {V : Type*} {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)] [Fintype V]
/-- Three-module chain cut density $p_{A \rightharpoonup B \rightharpoonup C}(\Theta \mid X)$. -/
noncomputable def threeModCutChain (M : DAGMarkovModel G Ω) (X A B C : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (threeParamCompl G X A B C) x *
    M.moduleCondPosterior X C (threeParamShared G X C A B) x *
    M.moduleCondPosterior X B (paramInter G X A B) x * M.modulePosterior X A x
/-- Three-module fork cut density $p_{A \rightharpoonup (B, C)}(\Theta \mid X)$. -/
noncomputable def threeModCutFork (M : DAGMarkovModel G Ω) (X A B C : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (threeParamCompl G X A B C) x *
    M.moduleCondPosterior X C (paramInter G X A C) x *
    M.moduleCondPosterior X B (paramInter G X A B) x * M.modulePosterior X A x
/-- Three-module join cut density $p_{(A, B) \rightharpoonup C}(\Theta \mid X)$. -/
noncomputable def threeModCutJoin (M : DAGMarkovModel G Ω) (X A B C : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (threeParamCompl G X A B C) x *
    M.moduleCondPosterior X C (threeParamShared G X C A B) x *
    M.modulePosterior X B x * M.modulePosterior X A x
/-- Three-module partial-order cut density $p_{(A, (B \rightharpoonup C))}(\Theta \mid X)$. -/
noncomputable def threeModCutPartial (M : DAGMarkovModel G Ω) (X A B C : Set V) (x : ∀ v, Ω v) :
    ℝ :=
  M.subFactorProd (threeParamCompl G X A B C) x * M.moduleCondPosterior X C (paramInter G X B C) x *
    M.modulePosterior X B x * M.modulePosterior X A x
/-- Three-module unordered cut density $p_{(A, B, C)}(\Theta \mid X)$. -/
noncomputable def threeModCutUnordered (M : DAGMarkovModel G Ω) (X A B C : Set V) (x : ∀ v, Ω v) :
    ℝ :=
  M.subFactorProd (threeParamCompl G X A B C) x * M.modulePosterior X C x *
    M.modulePosterior X B x * M.modulePosterior X A x
private lemma moduleCondPosterior_measurable (M : DAGMarkovModel G Ω) (X S Θ : Set V) :
    Measurable (M.moduleCondPosterior X S Θ) := by
  refine (M.subFactorProd_measurable _).div ?_
  rw [show M.moduleCondNorm X S Θ = fun x ↦ (∫⁻ y : (∀ v : ↥(ruleOneParams G X S \ Θ), Ω v.1),
      ENNReal.ofReal (M.subFactorProd (ruleOneCore G X S \ Θ)
        (updateSlice (ruleOneParams G X S \ Θ) x y))
      ∂(M.sliceMeasure (ruleOneParams G X S \ Θ))).toReal from funext fun x ↦ by
    rw [moduleCondNorm_def, marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ M.subFactorProd_nonneg _ _)
      ((M.subFactorProd_measurable _).comp (measurable_updateSlice _ x)).aestronglyMeasurable]]
  exact (Measurable.lintegral_prod_right (((M.subFactorProd_measurable _).comp
    measurable_updateSlice_prod).ennreal_ofReal)).ennreal_toReal
private lemma moduleCondPosterior_nonneg (M : DAGMarkovModel G Ω) (X S Θ : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.moduleCondPosterior X S Θ x :=
  div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)
private lemma modulePosterior_measurable (M : DAGMarkovModel G Ω) (X S : Set V) :
    Measurable (M.modulePosterior X S) :=
  (show M.modulePosterior X S = M.moduleCondPosterior X S ∅ from funext fun x ↦
    (M.moduleCondPosterior_empty X S x).symm) ▸ M.moduleCondPosterior_measurable X S ∅
private lemma modulePosterior_nonneg (M : DAGMarkovModel G Ω) (X S : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.modulePosterior X S x :=
  div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)
private lemma lintegral_moduleCondPosterior_eq_one (M : DAGMarkovModel G Ω) {X S Θ : Set V}
    {x : ∀ v, Ω v} (hZ : M.moduleCondNorm X S Θ x ≠ 0) :
    (∫⁻ y : (∀ v : ↥(ruleOneParams G X S \ Θ), Ω v.1),
      ENNReal.ofReal (M.moduleCondPosterior X S Θ (updateSlice (ruleOneParams G X S \ Θ) x y))
      ∂(M.sliceMeasure (ruleOneParams G X S \ Θ))) = 1 :=
  (ENNReal.toReal_eq_one_iff _).mp <| by
    have h1 := M.marginalize_moduleCondPosterior_eq_one hZ
    rwa [marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ M.moduleCondPosterior_nonneg _ _ _ _) ((M.moduleCondPosterior_measurable
        _ _ _).comp (measurable_updateSlice _ x)).aestronglyMeasurable] at h1
private lemma lintegral_updateSlice_mul_eq_of_indep (M : DAGMarkovModel G Ω) {S T : Set V}
    (hST : Disjoint S T) {f g : (∀ v, Ω v) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_indep : ∀ {z₁ z₂}, (∀ v ∉ T, z₁ v = z₂ v) → f z₁ = f z₂)
    (hg_one : ∀ z, (∫⁻ u : (∀ v : T, Ω v.1),
      ENNReal.ofReal (g (updateSlice T z u)) ∂(M.sliceMeasure T)) = 1) (x : ∀ v, Ω v) :
    (∫⁻ w : (∀ v : ↥(S ∪ T), Ω v.1), ENNReal.ofReal
      (f (updateSlice (S ∪ T) x w) * g (updateSlice (S ∪ T) x w)) ∂(M.sliceMeasure (S ∪ T))) =
      ∫⁻ y : (∀ v : S, Ω v.1), ENNReal.ofReal (f (updateSlice S x y)) ∂(M.sliceMeasure S) := by
  have hfg : Measurable (fun z ↦ ENNReal.ofReal (f z * g z)) := (hf_m.mul hg_m).ennreal_ofReal
  rw [M.lintegral_updateSlice_union hST hfg]
  refine lintegral_congr fun y ↦ ?_
  have hcongr : ∀ z : (∀ v : T, Ω v.1),
      ENNReal.ofReal (f (updateSlice T (updateSlice S x y) z) *
        g (updateSlice T (updateSlice S x y) z)) =
        ENNReal.ofReal (f (updateSlice S x y)) *
          ENNReal.ofReal (g (updateSlice T (updateSlice S x y) z)) := fun z ↦ by
    rw [ENNReal.ofReal_mul (hf_nn _), hf_indep fun v hv ↦ updateSlice_of_notMem hv]
  simp_rw [hcongr]
  have hm : Measurable (fun z : (∀ v : T, Ω v.1) ↦
      ENNReal.ofReal (g (updateSlice T (updateSlice S x y) z))) :=
    (hg_m.comp (measurable_updateSlice T _)).ennreal_ofReal
  rw [lintegral_const_mul _ hm, hg_one _, mul_one]
private lemma threeModCutChain_measurable_nonneg (M : DAGMarkovModel G Ω) (X A B C : Set V) :
    Measurable (M.threeModCutChain X A B C) ∧ ∀ z, 0 ≤ M.threeModCutChain X A B C z :=
  ⟨(((M.subFactorProd_measurable _).mul (M.moduleCondPosterior_measurable _ _ _)).mul
      (M.moduleCondPosterior_measurable _ _ _)).mul (M.modulePosterior_measurable _ _),
    fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg (M.subFactorProd_nonneg _ z)
      (M.moduleCondPosterior_nonneg _ _ _ z)) (M.moduleCondPosterior_nonneg _ _ _ z))
      (M.modulePosterior_nonneg _ _ z)⟩
private lemma lintegral_threeModCutChain_BC (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hZC : ∀ z, M.moduleCondNorm X C (threeParamShared G X C A B) z ≠ 0)
    (hZB : ∀ z, M.moduleCondNorm X B (paramInter G X A B) z ≠ 0) (x : ∀ v, Ω v) :
    (∫⁻ w : (∀ v : ↥(Xᶜ \ ruleOneParams G X A), Ω v.1),
      ENNReal.ofReal (M.threeModCutChain X A B C (updateSlice (Xᶜ \ ruleOneParams G X A) x w))
      ∂(M.sliceMeasure (Xᶜ \ ruleOneParams G X A))) = ENNReal.ofReal (M.modulePosterior X A x) := by
  set S_c := threeParamCompl G X A B C; set P_C := threeParamOnly G X C A B
  set P_B := paramDiff G X B A; set P_A := ruleOneParams G X A
  obtain ⟨hS_C, hS_B, hS_A, hC_B, hC_A, hB_A, hunion⟩ := threeParam_chain_partition G X A B C
  have hP_C_eq : P_C = ruleOneParams G X C \ threeParamShared G X C A B := Set.ext fun _ ↦ by
    simp only [P_C, Set.mem_sdiff, mem_threeParamOnly_iff, mem_threeModOnly_iff,
      mem_ruleOneParams_iff, mem_threeParamShared_iff, mem_threeModShared_iff]; tauto
  have hP_B_eq : P_B = ruleOneParams G X B \ paramInter G X A B := Set.ext fun _ ↦ by
    simp only [P_B, Set.mem_sdiff, mem_paramDiff_iff, mem_moduleDiff_iff, mem_ruleOneParams_iff,
      mem_paramInter_iff, mem_moduleInter_iff]; tauto
  have hBC_eq : (P_B ∪ P_C) ∪ S_c = Xᶜ \ P_A := by
    rw [← hunion]; ext u; simp only [Set.mem_union, Set.mem_sdiff]
    have h1 : u ∈ S_c → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hS_A h
    have h2 : u ∈ P_C → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hC_A h
    have h3 : u ∈ P_B → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hB_A h
    tauto
  let f2 z := M.modulePosterior X A z * M.moduleCondPosterior X B (paramInter G X A B) z
  let f3 z := f2 z * M.moduleCondPosterior X C (threeParamShared G X C A B) z
  have hf2_m : Measurable f2 :=
    (M.modulePosterior_measurable X A).mul (M.moduleCondPosterior_measurable X B _)
  have hf2_nn (z : ∀ v, Ω v) : 0 ≤ f2 z :=
    mul_nonneg (M.modulePosterior_nonneg X A z) (M.moduleCondPosterior_nonneg X B _ z)
  have hC1 : ∀ z, (∫⁻ u : (∀ v : P_C, Ω v.1), ENNReal.ofReal (M.moduleCondPosterior X C
      (threeParamShared G X C A B) (updateSlice P_C z u)) ∂(M.sliceMeasure P_C)) = 1 :=
    fun z ↦ by rw [hP_C_eq]; exact M.lintegral_moduleCondPosterior_eq_one (hZC z)
  have hB1 : (∫⁻ y : (∀ v : P_B, Ω v.1), ENNReal.ofReal (M.moduleCondPosterior X B
      (paramInter G X A B) (updateSlice P_B x y)) ∂(M.sliceMeasure P_B)) = 1 := by
    rw [hP_B_eq]; exact M.lintegral_moduleCondPosterior_eq_one (hZB x)
  let hf3_m : Measurable f3 := hf2_m.mul (M.moduleCondPosterior_measurable _ _ _)
  calc
    (∫⁻ w : (∀ v : ↥(Xᶜ \ P_A), Ω v.1), ENNReal.ofReal (M.threeModCutChain X A B C
        (updateSlice (Xᶜ \ P_A) x w)) ∂(M.sliceMeasure (Xᶜ \ P_A)))
      = ∫⁻ w : (∀ v : ↥((P_B ∪ P_C) ∪ S_c), Ω v.1), ENNReal.ofReal
          (f3 (updateSlice ((P_B ∪ P_C) ∪ S_c) x w) * M.subFactorProd S_c
            (updateSlice ((P_B ∪ P_C) ∪ S_c) x w)) ∂(M.sliceMeasure ((P_B ∪ P_C) ∪ S_c)) := by
        rw [hBC_eq]
        exact lintegral_congr fun _ ↦ congrArg _ (by dsimp only [threeModCutChain, f3, f2]; ring)
    _ = ∫⁻ y : (∀ v : ↥(P_B ∪ P_C), Ω v.1),
          ENNReal.ofReal (f3 (updateSlice (P_B ∪ P_C) x y)) ∂(M.sliceMeasure (P_B ∪ P_C)) :=
      M.lintegral_updateSlice_mul_eq_of_indep (Disjoint.union_left hS_B.symm hS_C.symm)
        hf3_m (M.subFactorProd_measurable S_c)
        (fun z ↦ mul_nonneg (hf2_nn z) (M.moduleCondPosterior_nonneg _ _ _ z))
        (fun h ↦ by dsimp only [f3, f2]; rw [
          M.modulePosterior_congr hAX fun v hv ↦ h v fun hS ↦ hS.1 (.inl (.inl hv)),
          M.moduleCondPosterior_congr hBX fun v hv ↦ h v fun hS ↦ hS.1 (.inl (.inr hv)),
          M.moduleCondPosterior_congr hCX fun v hv ↦ h v fun hS ↦ hS.1 (.inr hv)])
        (fun z ↦ M.lintegral_subFactorProd_eq_one hG S_c z) x
    _ = ∫⁻ y : (∀ v : P_B, Ω v.1),
          ENNReal.ofReal (f2 (updateSlice P_B x y)) ∂(M.sliceMeasure P_B) :=
      M.lintegral_updateSlice_mul_eq_of_indep hC_B.symm hf2_m
        (M.moduleCondPosterior_measurable _ _ _) hf2_nn (fun h ↦ by dsimp only [f2]; rw [
          M.modulePosterior_congr hAX fun v hv ↦ h v fun hC ↦ hC.1.2 (.inl hv),
          M.moduleCondPosterior_congr hBX fun v hv ↦ h v fun hC ↦ hC.1.2 (.inr hv)]) hC1 x
    _ = ENNReal.ofReal (M.modulePosterior X A x) := by
      have hmB : Measurable (fun y : (∀ v : P_B, Ω v.1) ↦ ENNReal.ofReal (M.moduleCondPosterior X B
          (paramInter G X A B) (updateSlice P_B x y))) :=
        ((M.moduleCondPosterior_measurable _ _ _).comp (measurable_updateSlice _ x)).ennreal_ofReal
      have hcongr (y : ∀ v : P_B, Ω v.1) : ENNReal.ofReal (f2 (updateSlice P_B x y)) =
          ENNReal.ofReal (M.modulePosterior X A x) * ENNReal.ofReal (M.moduleCondPosterior X B
            (paramInter G X A B) (updateSlice P_B x y)) := by
        dsimp only [f2]; rw [ENNReal.ofReal_mul (M.modulePosterior_nonneg _ _ _),
          M.modulePosterior_congr hAX fun v hv ↦
            updateSlice_of_notMem fun (hB : v ∈ P_B) ↦ hB.1.2 hv]
      rw [lintegral_congr hcongr, lintegral_const_mul _ hmB, hB1, mul_one]
/-- Marginalizing `threeModCutChain` over $X^\mathsf{c} \setminus \Theta_A$ on a finite acyclic
digraph with nonvanishing conditional normalizers recovers `M.modulePosterior X A`. -/
theorem marginalize_threeModCutChain_BC_eq_modulePosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hZC : ∀ z, M.moduleCondNorm X C (threeParamShared G X C A B) z ≠ 0)
    (hZB : ∀ z, M.moduleCondNorm X B (paramInter G X A B) z ≠ 0) (x : ∀ v, Ω v) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (M.threeModCutChain X A B C) x =
      M.modulePosterior X A x := by
  obtain ⟨hm, hnn⟩ := M.threeModCutChain_measurable_nonneg X A B C
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
    (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    M.lintegral_threeModCutChain_BC hG hAX hBX hCX hZC hZB x,
    ENNReal.toReal_ofReal (M.modulePosterior_nonneg _ _ x)]
/-- On a finite acyclic digraph with nonvanishing module normalizers, `threeModCutChain` integrates
to `1` over the full parameter space $X^\mathsf{c}$. -/
theorem marginalize_threeModCutChain_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hZC : ∀ z, M.moduleCondNorm X C (threeParamShared G X C A B) z ≠ 0)
    (hZB : ∀ z, M.moduleCondNorm X B (paramInter G X A B) z ≠ 0) {x : ∀ v, Ω v}
    (hZA : M.moduleNorm X A x ≠ 0) : M.marginalize Xᶜ (M.threeModCutChain X A B C) x = 1 := by
  obtain ⟨hm, hnn⟩ := M.threeModCutChain_measurable_nonneg X A B C
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
    (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    ← Set.union_sdiff_cancel (show ruleOneParams G X A ⊆ Xᶜ from fun _ hu ↦ hu.2),
    M.lintegral_updateSlice_union disjoint_sdiff_self_right hm.ennreal_ofReal]
  simp_rw [M.lintegral_threeModCutChain_BC hG hAX hBX hCX hZC hZB]
  have h1 := M.marginalize_modulePosterior_eq_one hZA
  rwa [marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ M.modulePosterior_nonneg _ _ _) ((M.modulePosterior_measurable _ _).comp
      (measurable_updateSlice _ x)).aestronglyMeasurable] at h1

private lemma lintegral_threeModCutGen_compl (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C Θ_B Θ_C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    {P_C P_B : Set V} (hp : ThreeModCutPart G X A B C Θ_B Θ_C P_C P_B) (x : ∀ v, Ω v)
    (hZC : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X C Θ_C z ≠ 0)
    (hZB : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X B Θ_B z ≠ 0) :
    (∫⁻ w : (∀ v : ↥(Xᶜ \ ruleOneParams G X A), Ω v.1),
      ENNReal.ofReal ((M.subFactorProd (threeParamCompl G X A B C)
          (updateSlice (Xᶜ \ ruleOneParams G X A) x w) *
        M.moduleCondPosterior X C Θ_C (updateSlice (Xᶜ \ ruleOneParams G X A) x w)) *
        M.moduleCondPosterior X B Θ_B (updateSlice (Xᶜ \ ruleOneParams G X A) x w) *
        M.modulePosterior X A (updateSlice (Xᶜ \ ruleOneParams G X A) x w))
      ∂(M.sliceMeasure (Xᶜ \ ruleOneParams G X A))) = ENNReal.ofReal (M.modulePosterior X A x) := by
  set S_c := threeParamCompl G X A B C; set P_A := ruleOneParams G X A
  have hBC_eq : (P_B ∪ P_C) ∪ S_c = Xᶜ \ P_A := by
    rw [← hp.hpart]; ext u; simp only [Set.mem_union, Set.mem_sdiff]
    have h1 : u ∈ S_c → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hp.hdisj_SA h
    have h2 : u ∈ P_C → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hp.hdisj_CA h
    have h3 : u ∈ P_B → u ∉ P_A := fun h ↦ Set.disjoint_left.mp hp.hdisj_BA h
    tauto
  let f2 z := M.modulePosterior X A z * M.moduleCondPosterior X B Θ_B z
  let f3 z := f2 z * M.moduleCondPosterior X C Θ_C z
  have hf2_m : Measurable f2 :=
    (M.modulePosterior_measurable X A).mul (M.moduleCondPosterior_measurable X B Θ_B)
  have hf2_nn (z : ∀ v, Ω v) : 0 ≤ f2 z :=
    mul_nonneg (M.modulePosterior_nonneg X A z) (M.moduleCondPosterior_nonneg X B Θ_B z)
  have hf3_m : Measurable f3 := hf2_m.mul (M.moduleCondPosterior_measurable X C Θ_C)
  have hPB_X : ∀ v ∈ P_B, v ∉ X := fun v hv ↦ (hp.hPB_eq ▸ hv).1.2
  have hC1 : ∀ (y : ∀ v : P_B, Ω v.1),
      (∫⁻ u : (∀ v : P_C, Ω v.1), ENNReal.ofReal (M.moduleCondPosterior X C Θ_C
        (updateSlice P_C (updateSlice P_B x y) u)) ∂(M.sliceMeasure P_C)) = 1 := fun y ↦ by
    rw [hp.hPC_eq]; refine M.lintegral_moduleCondPosterior_eq_one (hZC _ fun v hv ↦ ?_)
    exact updateSlice_of_notMem fun hvB ↦ hPB_X v hvB hv
  have hB1 : (∫⁻ y : (∀ v : P_B, Ω v.1), ENNReal.ofReal (M.moduleCondPosterior X B Θ_B
      (updateSlice P_B x y)) ∂(M.sliceMeasure P_B)) = 1 := by
    rw [hp.hPB_eq]; exact M.lintegral_moduleCondPosterior_eq_one (hZB x fun _ _ ↦ rfl)
  have hfg' : Measurable fun z ↦ ENNReal.ofReal (f2 z * M.moduleCondPosterior X C Θ_C z) :=
    (hf2_m.mul (M.moduleCondPosterior_measurable X C Θ_C)).ennreal_ofReal
  calc
    (∫⁻ w : (∀ v : ↥(Xᶜ \ P_A), Ω v.1),
      ENNReal.ofReal ((M.subFactorProd (threeParamCompl G X A B C)
          (updateSlice (Xᶜ \ P_A) x w) *
        M.moduleCondPosterior X C Θ_C (updateSlice (Xᶜ \ P_A) x w)) *
        M.moduleCondPosterior X B Θ_B (updateSlice (Xᶜ \ P_A) x w) *
        M.modulePosterior X A (updateSlice (Xᶜ \ P_A) x w)) ∂(M.sliceMeasure (Xᶜ \ P_A)))
      = ∫⁻ w : (∀ v : ↥((P_B ∪ P_C) ∪ S_c), Ω v.1), ENNReal.ofReal
          (f3 (updateSlice ((P_B ∪ P_C) ∪ S_c) x w) * M.subFactorProd S_c
            (updateSlice ((P_B ∪ P_C) ∪ S_c) x w)) ∂(M.sliceMeasure ((P_B ∪ P_C) ∪ S_c)) := by
        rw [hBC_eq]; refine lintegral_congr fun _ ↦ congrArg _ ?_
        dsimp only [f3, f2, S_c]; ring
    _ = ∫⁻ y : (∀ v : ↥(P_B ∪ P_C), Ω v.1),
          ENNReal.ofReal (f3 (updateSlice (P_B ∪ P_C) x y)) ∂(M.sliceMeasure (P_B ∪ P_C)) := by
        refine M.lintegral_updateSlice_mul_eq_of_indep (Disjoint.union_left hp.hdisj_SB.symm
          hp.hdisj_SC.symm) hf3_m (M.subFactorProd_measurable S_c)
          (fun z ↦ mul_nonneg (hf2_nn z) (M.moduleCondPosterior_nonneg X C Θ_C z))
          (fun {z₁ z₂} hz ↦ by
            have hzS : ∀ {S : Set V}, S ⊆ ruleOneModule G X A ∪ ruleOneModule G X B ∪
                ruleOneModule G X C → ∀ v ∈ S, z₁ v = z₂ v := fun hsub v hv ↦
              hz v fun hSc ↦ hSc.1 (hsub hv)
            dsimp only [f3, f2]
            rw [M.modulePosterior_congr hAX (hzS (fun _ h ↦ .inl (.inl h))),
              M.moduleCondPosterior_congr hBX (hzS (fun _ h ↦ .inl (.inr h))),
              M.moduleCondPosterior_congr hCX (hzS (fun _ h ↦ .inr h))])
          (fun z ↦ M.lintegral_subFactorProd_eq_one hG S_c z) x
    _ = ∫⁻ y : (∀ v : P_B, Ω v.1),
          ENNReal.ofReal (f2 (updateSlice P_B x y)) ∂(M.sliceMeasure P_B) := by
        rw [M.lintegral_updateSlice_union hp.hdisj_CB.symm hfg']
        refine lintegral_congr fun y ↦ ?_
        have hcongr : ∀ z : (∀ v : P_C, Ω v.1),
            ENNReal.ofReal (f2 (updateSlice P_C (updateSlice P_B x y) z) *
              M.moduleCondPosterior X C Θ_C (updateSlice P_C (updateSlice P_B x y) z)) =
            ENNReal.ofReal (f2 (updateSlice P_B x y)) * ENNReal.ofReal (M.moduleCondPosterior
              X C Θ_C (updateSlice P_C (updateSlice P_B x y) z)) := fun z ↦ by
          rw [ENNReal.ofReal_mul (hf2_nn _)]
          refine congrArg (· * _) (congrArg ENNReal.ofReal ?_)
          dsimp only [f2]
          rw [M.modulePosterior_congr hAX fun v hv ↦ updateSlice_of_notMem
                (Set.disjoint_left.mp hp.hmodA_C hv),
              M.moduleCondPosterior_congr hBX fun v hv ↦ updateSlice_of_notMem
                (Set.disjoint_left.mp hp.hmodB_C hv)]
        simp_rw [hcongr]
        have hmC : Measurable fun z : (∀ v : P_C, Ω v.1) ↦
            ENNReal.ofReal (M.moduleCondPosterior X C Θ_C
              (updateSlice P_C (updateSlice P_B x y) z)) :=
          ((M.moduleCondPosterior_measurable X C Θ_C).comp (measurable_updateSlice P_C _))
            |>.ennreal_ofReal
        rw [lintegral_const_mul _ hmC, hC1 y, mul_one]
    _ = ENNReal.ofReal (M.modulePosterior X A x) := by
        have hmB : Measurable (fun y : (∀ v : P_B, Ω v.1) ↦ ENNReal.ofReal
            (M.moduleCondPosterior X B Θ_B (updateSlice P_B x y))) :=
          ((M.moduleCondPosterior_measurable X B Θ_B).comp (measurable_updateSlice _ x))
            |>.ennreal_ofReal
        have hcongr (y : ∀ v : P_B, Ω v.1) : ENNReal.ofReal (f2 (updateSlice P_B x y)) =
            ENNReal.ofReal (M.modulePosterior X A x) * ENNReal.ofReal (M.moduleCondPosterior X B
              Θ_B (updateSlice P_B x y)) := by
          dsimp only [f2]; rw [ENNReal.ofReal_mul (M.modulePosterior_nonneg _ _ _),
            M.modulePosterior_congr hAX fun v hv ↦
              updateSlice_of_notMem (Set.disjoint_left.mp hp.hmodA_B hv)]
        rw [lintegral_congr hcongr, lintegral_const_mul _ hmB, hB1, mul_one]

private lemma marginalize_threeModCutGen_compl (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C Θ_B Θ_C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    {P_C P_B : Set V} (hp : ThreeModCutPart G X A B C Θ_B Θ_C P_C P_B) (x : ∀ v, Ω v)
    (hZC : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X C Θ_C z ≠ 0)
    (hZB : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X B Θ_B z ≠ 0) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z
      * M.moduleCondPosterior X C Θ_C z * M.moduleCondPosterior X B Θ_B z *
      M.modulePosterior X A z) x = M.modulePosterior X A x := by
  let F := fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
    M.moduleCondPosterior X C Θ_C z * M.moduleCondPosterior X B Θ_B z * M.modulePosterior X A z
  have hm : Measurable F :=
    (((M.subFactorProd_measurable _).mul (M.moduleCondPosterior_measurable _ _ _)).mul
      (M.moduleCondPosterior_measurable _ _ _)).mul (M.modulePosterior_measurable _ _)
  have hnn : ∀ z, 0 ≤ F z := fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (M.subFactorProd_nonneg _ z) (M.moduleCondPosterior_nonneg _ _ _ z))
    (M.moduleCondPosterior_nonneg _ _ _ z)) (M.modulePosterior_nonneg _ _ z)
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
    (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    M.lintegral_threeModCutGen_compl hG hAX hBX hCX hp x hZC hZB,
    ENNReal.toReal_ofReal (M.modulePosterior_nonneg _ _ x)]

private lemma marginalize_threeModCutGen_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C Θ_B Θ_C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    {P_C P_B : Set V} (hp : ThreeModCutPart G X A B C Θ_B Θ_C P_C P_B) {x : ∀ v, Ω v}
    (hZC : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X C Θ_C z ≠ 0)
    (hZB : ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X B Θ_B z ≠ 0)
    (hZA : M.moduleNorm X A x ≠ 0) :
    M.marginalize Xᶜ (fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
      M.moduleCondPosterior X C Θ_C z * M.moduleCondPosterior X B Θ_B z *
      M.modulePosterior X A z) x = 1 := by
  let F := fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
    M.moduleCondPosterior X C Θ_C z * M.moduleCondPosterior X B Θ_B z * M.modulePosterior X A z
  have hm : Measurable F :=
    (((M.subFactorProd_measurable _).mul (M.moduleCondPosterior_measurable _ _ _)).mul
      (M.moduleCondPosterior_measurable _ _ _)).mul (M.modulePosterior_measurable _ _)
  have hnn : ∀ z, 0 ≤ F z := fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (M.subFactorProd_nonneg _ z) (M.moduleCondPosterior_nonneg _ _ _ z))
    (M.moduleCondPosterior_nonneg _ _ _ z)) (M.modulePosterior_nonneg _ _ z)
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
      (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    ← Set.union_sdiff_cancel (show ruleOneParams G X A ⊆ Xᶜ from fun _ hu ↦ hu.2),
    M.lintegral_updateSlice_union disjoint_sdiff_self_right hm.ennreal_ofReal]
  have hinner : ∀ y : (∀ v : ruleOneParams G X A, Ω v.1),
      (∫⁻ w : (∀ v : ↥(Xᶜ \ ruleOneParams G X A), Ω v.1),
        ENNReal.ofReal (F (updateSlice (Xᶜ \ ruleOneParams G X A)
          (updateSlice (ruleOneParams G X A) x y) w)) ∂(M.sliceMeasure (Xᶜ \ ruleOneParams G X A)))
      = ENNReal.ofReal (M.modulePosterior X A (updateSlice (ruleOneParams G X A) x y)) :=
    fun y ↦ M.lintegral_threeModCutGen_compl hG hAX hBX hCX hp _
      (fun z hz ↦ hZC z fun v hv ↦
        (hz v hv).trans (updateSlice_of_notMem fun (h : v ∈ ruleOneParams G X A) ↦ h.2 hv))
      (fun z hz ↦ hZB z fun v hv ↦
        (hz v hv).trans (updateSlice_of_notMem fun (h : v ∈ ruleOneParams G X A) ↦ h.2 hv))
  simp_rw [hinner]
  have h1 := M.marginalize_modulePosterior_eq_one hZA
  rwa [marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ M.modulePosterior_nonneg _ _ _)
    ((M.modulePosterior_measurable _ _).comp (measurable_updateSlice _ x)).aestronglyMeasurable]
    at h1

/-- Marginalizing `threeModCutFork` over $X^\mathsf{c} \setminus \Theta_A$ when
$\Theta_{\underline{BC}} = \emptyset$ recovers `M.modulePosterior X A`. -/
theorem marginalize_threeModCutFork_BC_eq_modulePosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hBC : threeParamPair G X B C A = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (paramInter G X A C) z ≠ 0)
    (hZB : ∀ z, M.moduleCondNorm X B (paramInter G X A B) z ≠ 0) (x : ∀ v, Ω v) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (M.threeModCutFork X A B C) x =
      M.modulePosterior X A x :=
  M.marginalize_threeModCutGen_compl hG hAX hBX hCX (threeModCutFork_part hBC) x
    (fun z _ ↦ hZC z) (fun z _ ↦ hZB z)

/-- On a finite acyclic digraph with $\Theta_{\underline{BC}} = \emptyset$ and nonvanishing
normalizers, `threeModCutFork` integrates to `1` over $X^\mathsf{c}$. -/
theorem marginalize_threeModCutFork_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hBC : threeParamPair G X B C A = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (paramInter G X A C) z ≠ 0)
    (hZB : ∀ z, M.moduleCondNorm X B (paramInter G X A B) z ≠ 0) {x : ∀ v, Ω v}
    (hZA : M.moduleNorm X A x ≠ 0) : M.marginalize Xᶜ (M.threeModCutFork X A B C) x = 1 :=
  M.marginalize_threeModCutGen_eq_one hG hAX hBX hCX (threeModCutFork_part hBC)
    (fun z _ ↦ hZC z) (fun z _ ↦ hZB z) hZA

private lemma moduleCondNorm_empty_ne_zero (M : DAGMarkovModel G Ω) {X B : Set V} (hBX : B ⊆ X)
    {x : ∀ v, Ω v} (hZB : M.moduleNorm X B x ≠ 0) :
    ∀ z, (∀ v ∈ X, z v = x v) → M.moduleCondNorm X B ∅ z ≠ 0 := fun _ hz ↦ by
  simp only [moduleCondNorm_def, Set.sdiff_empty, ← moduleNorm_def]
  rw [M.moduleNorm_congr_obs hBX fun v hv ↦ hz v hv.2]; exact hZB

private lemma threeModCutJoin_eq_gen (M : DAGMarkovModel G Ω) (X A B C : Set V) :
    M.threeModCutJoin X A B C = fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
      M.moduleCondPosterior X C (threeParamShared G X C A B) z *
      M.moduleCondPosterior X B ∅ z * M.modulePosterior X A z :=
  funext fun _ ↦ by simp only [threeModCutJoin, M.moduleCondPosterior_empty]

private lemma threeModCutPartial_eq_gen (M : DAGMarkovModel G Ω) (X A B C : Set V) :
    M.threeModCutPartial X A B C = fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
      M.moduleCondPosterior X C (paramInter G X B C) z *
      M.moduleCondPosterior X B ∅ z * M.modulePosterior X A z :=
  funext fun _ ↦ by simp only [threeModCutPartial, M.moduleCondPosterior_empty]

private lemma threeModCutUnordered_eq_gen (M : DAGMarkovModel G Ω) (X A B C : Set V) :
    M.threeModCutUnordered X A B C = fun z ↦ M.subFactorProd (threeParamCompl G X A B C) z *
      M.moduleCondPosterior X C ∅ z *
      M.moduleCondPosterior X B ∅ z * M.modulePosterior X A z :=
  funext fun _ ↦ by simp only [threeModCutUnordered, M.moduleCondPosterior_empty]

/-- Marginalizing `threeModCutJoin` over $X^\mathsf{c} \setminus \Theta_A$ when
$\Theta_{A \cap B} = \emptyset$ recovers `M.modulePosterior X A`. -/
theorem marginalize_threeModCutJoin_BC_eq_modulePosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (threeParamShared G X C A B) z ≠ 0)
    {x : ∀ v, Ω v} (hZB : M.moduleNorm X B x ≠ 0) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (M.threeModCutJoin X A B C) x =
      M.modulePosterior X A x := by
  rw [M.threeModCutJoin_eq_gen]
  exact M.marginalize_threeModCutGen_compl hG hAX hBX hCX (threeModCutJoin_part hAB) x
    (fun z _ ↦ hZC z) (M.moduleCondNorm_empty_ne_zero hBX hZB)

/-- On a finite acyclic digraph with $\Theta_{A \cap B} = \emptyset$ and nonvanishing normalizers,
`threeModCutJoin` integrates to `1` over $X^\mathsf{c}$. -/
theorem marginalize_threeModCutJoin_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (threeParamShared G X C A B) z ≠ 0)
    {x : ∀ v, Ω v} (hZB : M.moduleNorm X B x ≠ 0) (hZA : M.moduleNorm X A x ≠ 0) :
    M.marginalize Xᶜ (M.threeModCutJoin X A B C) x = 1 := by
  rw [M.threeModCutJoin_eq_gen]
  exact M.marginalize_threeModCutGen_eq_one hG hAX hBX hCX (threeModCutJoin_part hAB)
    (fun z _ ↦ hZC z) (M.moduleCondNorm_empty_ne_zero hBX hZB) hZA

/-- Marginalizing `threeModCutPartial` over $X^\mathsf{c} \setminus \Theta_A$ when
$\Theta_{A \cap B} = \Theta_{A \cap C} = \emptyset$ recovers `M.modulePosterior X A`. -/
theorem marginalize_threeModCutPartial_BC_eq_modulePosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (paramInter G X B C) z ≠ 0)
    {x : ∀ v, Ω v} (hZB : M.moduleNorm X B x ≠ 0) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (M.threeModCutPartial X A B C) x =
      M.modulePosterior X A x := by
  rw [M.threeModCutPartial_eq_gen]
  exact M.marginalize_threeModCutGen_compl hG hAX hBX hCX (threeModCutPartial_part hAB hAC) x
    (fun z _ ↦ hZC z) (M.moduleCondNorm_empty_ne_zero hBX hZB)

/-- On a finite acyclic digraph with $\Theta_{A \cap B} = \Theta_{A \cap C} = \emptyset$ and
nonvanishing normalizers, `threeModCutPartial` integrates to `1` over $X^\mathsf{c}$. -/
theorem marginalize_threeModCutPartial_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅)
    (hZC : ∀ z, M.moduleCondNorm X C (paramInter G X B C) z ≠ 0)
    {x : ∀ v, Ω v} (hZB : M.moduleNorm X B x ≠ 0) (hZA : M.moduleNorm X A x ≠ 0) :
    M.marginalize Xᶜ (M.threeModCutPartial X A B C) x = 1 := by
  rw [M.threeModCutPartial_eq_gen]
  exact M.marginalize_threeModCutGen_eq_one hG hAX hBX hCX (threeModCutPartial_part hAB hAC)
    (fun z _ ↦ hZC z) (M.moduleCondNorm_empty_ne_zero hBX hZB) hZA

/-- Marginalizing `threeModCutUnordered` over $X^\mathsf{c} \setminus \Theta_A$ when
$\Theta_{A \cap B} = \Theta_{A \cap C} = \Theta_{B \cap C} = \emptyset$ recovers
`M.modulePosterior X A`. -/
theorem marginalize_threeModCutUnordered_BC_eq_modulePosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅) (hBC : paramInter G X B C = ∅)
    {x : ∀ v, Ω v} (hZC : M.moduleNorm X C x ≠ 0) (hZB : M.moduleNorm X B x ≠ 0) :
    M.marginalize (Xᶜ \ ruleOneParams G X A) (M.threeModCutUnordered X A B C) x =
      M.modulePosterior X A x := by
  rw [M.threeModCutUnordered_eq_gen]
  exact M.marginalize_threeModCutGen_compl hG hAX hBX hCX (threeModCutUnordered_part hAB hAC hBC) x
    (M.moduleCondNorm_empty_ne_zero hCX hZC) (M.moduleCondNorm_empty_ne_zero hBX hZB)

/-- On a finite acyclic digraph with mutually disjoint parameter sets
$\Theta_{A \cap B} = \Theta_{A \cap C} = \Theta_{B \cap C} = \emptyset$ and nonvanishing
normalizers, `threeModCutUnordered` integrates to `1` over $X^\mathsf{c}$. -/
theorem marginalize_threeModCutUnordered_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : paramInter G X A B = ∅) (hAC : paramInter G X A C = ∅) (hBC : paramInter G X B C = ∅)
    {x : ∀ v, Ω v} (hZC : M.moduleNorm X C x ≠ 0) (hZB : M.moduleNorm X B x ≠ 0)
    (hZA : M.moduleNorm X A x ≠ 0) :
    M.marginalize Xᶜ (M.threeModCutUnordered X A B C) x = 1 := by
  rw [M.threeModCutUnordered_eq_gen]
  exact M.marginalize_threeModCutGen_eq_one hG hAX hBX hCX (threeModCutUnordered_part hAB hAC hBC)
    (M.moduleCondNorm_empty_ne_zero hCX hZC) (M.moduleCondNorm_empty_ne_zero hBX hZB) hZA
end ThreeModuleCutDistributions
end DAGMarkovModel
end Papers.arxiv_2211_03274

