module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v3), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.Defs

/-!
# Two-Module DAG Partition, Lemma 1, Ordering Rules, and Cut-Sub-Graphs

This module formalizes the two-module variable partition, Lemma 1, Rule 2 module ordering, and
Definition 3 cut-sub-graphs of Sections 2.3.1–2.3.3 (Appendix A.1) of Yang Liu and
Robert J. B. Goudie, *"A General Framework for Cutting Feedback within Modularised Bayesian
Inference"* (`arXiv:2211.03274v3`), under standard Lean axioms:

1. **Two-module four-way Venn partition & Lemma 1 (`\label{l1}`, Section 2.3.1, Appendix A.1)**:
   `moduleDiff`, `moduleInter`, `moduleUnion`, `moduleCompl` and their observable/parameter slices,
   together with all five parts of Lemma 1 (`obsCompl_eq_empty`, `moduleCompl_eq_paramCompl`,
   `isAncestralSet_moduleUnion`, `dagChildren_moduleCompl_eq_empty`, `dagParents_moduleDiff_subset`,
   `dagChildren_moduleDiff_subset`, `not_vStructure_moduleInter`, `dagParents_paramInter_subset`,
   `dagParents_obsInter_subset`, and `moduleInter_eq_empty_iff_cutSubgraph_disconnected`).
2. **Rule 2 module ordering and Definition 3 cut-sub-graphs (`cutSubgraph`)**:
   `ModulePrecedes`, `ModulesUnordered`, `cutSubgraph`, `cutSubgraph_le`, and
   `IsAcyclic.cutSubgraph`.

## Main declarations

- `Papers.arxiv_2211_03274.moduleDiff`, `Papers.arxiv_2211_03274.moduleInter`,
  `Papers.arxiv_2211_03274.moduleUnion`, `Papers.arxiv_2211_03274.moduleCompl`
- `Papers.arxiv_2211_03274.obsCompl_eq_empty`,
  `Papers.arxiv_2211_03274.moduleCompl_eq_paramCompl`,
  `Papers.arxiv_2211_03274.isAncestralSet_moduleUnion`,
  `Papers.arxiv_2211_03274.dagChildren_moduleCompl_eq_empty`,
  `Papers.arxiv_2211_03274.dagParents_moduleDiff_subset`,
  `Papers.arxiv_2211_03274.dagChildren_moduleDiff_subset`,
  `Papers.arxiv_2211_03274.not_vStructure_moduleInter`,
  `Papers.arxiv_2211_03274.dagParents_paramInter_subset`,
  `Papers.arxiv_2211_03274.dagParents_obsInter_subset`,
  `Papers.arxiv_2211_03274.moduleInter_eq_empty_iff_cutSubgraph_disconnected`
- `Papers.arxiv_2211_03274.ModulePrecedes`, `Papers.arxiv_2211_03274.ModulesUnordered`,
  `Papers.arxiv_2211_03274.cutSubgraph`

## Source correspondence

- Section 2.3.1 (two-module four-way partition): `moduleDiff`, `moduleInter`, `moduleUnion`,
  `moduleCompl`, `obsDiff`, `obsInter`, `obsUnion`, `obsCompl`, `paramDiff`, `paramInter`,
  `paramUnion`, `paramCompl`, `moduleDiff_union_inter_union_compl`.
- `\label{l1}` (Lemma 1 & Appendix A.1): `obsCompl_eq_empty`, `moduleCompl_eq_paramCompl`,
  `isAncestralSet_moduleUnion`, `dagChildren_moduleCompl_eq_empty`, `dagParents_moduleDiff_subset`,
  `dagChildren_moduleDiff_subset`, `not_vStructure_moduleInter`, `dagParents_paramInter_subset`,
  `dagParents_obsInter_subset`, `moduleInter_eq_empty_iff_cutSubgraph_disconnected`.
- `\label{Ar2}` (Rule 2) & Definition 3: `ModulePrecedes`, `ModulesUnordered`, `cutSubgraph`,
  `cutSubgraph_le`, `IsAcyclic.cutSubgraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Relation

-- Section 2.3.1: four-way two-module variable partition
section TwoModulePartitionAndLemmaOne
variable {V : Type*}

/-- Variables belonging exclusively to module $A$ and not module $B$:
$\Psi_{A \setminus B} = \Psi_A \setminus \Psi_B$. -/
def moduleDiff (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  ruleOneModule G X X_A \ ruleOneModule G X X_B

lemma moduleDiff_def (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_A X_B = ruleOneModule G X X_A \ ruleOneModule G X X_B := rfl

@[simp, grind =] lemma mem_moduleDiff_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ moduleDiff G X X_A X_B ↔
      u ∈ ruleOneModule G X X_A ∧ u ∉ ruleOneModule G X X_B := .rfl

/-- Variables shared by modules $A$ and $B$: $\Psi_{A \cap B} = \Psi_A \cap \Psi_B$. -/
def moduleInter (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  ruleOneModule G X X_A ∩ ruleOneModule G X X_B

lemma moduleInter_def (G : Digraph V) (X X_A X_B : Set V) :
    moduleInter G X X_A X_B = ruleOneModule G X X_A ∩ ruleOneModule G X X_B := rfl

@[simp, grind =] lemma mem_moduleInter_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ moduleInter G X X_A X_B ↔
      u ∈ ruleOneModule G X X_A ∧ u ∈ ruleOneModule G X X_B := .rfl

/-- Variables belonging to either module $A$ or module $B$:
$\Psi_{A \cup B} = \Psi_A \cup \Psi_B$. -/
def moduleUnion (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  ruleOneModule G X X_A ∪ ruleOneModule G X X_B

lemma moduleUnion_def (G : Digraph V) (X X_A X_B : Set V) :
    moduleUnion G X X_A X_B = ruleOneModule G X X_A ∪ ruleOneModule G X X_B := rfl

@[simp, grind =] lemma mem_moduleUnion_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ moduleUnion G X X_A X_B ↔
      u ∈ ruleOneModule G X X_A ∨ u ∈ ruleOneModule G X X_B := .rfl

/-- Variables outside both modules $A$ and $B$:
$\Psi_{(A \cup B)^\mathsf{c}} = (\Psi_A \cup \Psi_B)^\mathsf{c}$. -/
def moduleCompl (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  (moduleUnion G X X_A X_B)ᶜ

lemma moduleCompl_def (G : Digraph V) (X X_A X_B : Set V) :
    moduleCompl G X X_A X_B = (moduleUnion G X X_A X_B)ᶜ := rfl

@[simp, grind =] lemma mem_moduleCompl_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ moduleCompl G X X_A X_B ↔
      ¬ (u ∈ ruleOneModule G X X_A ∨ u ∈ ruleOneModule G X X_B) := .rfl

/-- Observable slice $X_{A \setminus B} = \Psi_{A \setminus B} \cap X$. -/
def obsDiff (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleDiff G X X_A X_B ∩ X

lemma obsDiff_def (G : Digraph V) (X X_A X_B : Set V) :
    obsDiff G X X_A X_B = moduleDiff G X X_A X_B ∩ X := rfl

@[simp, grind =] lemma mem_obsDiff_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ obsDiff G X X_A X_B ↔ u ∈ moduleDiff G X X_A X_B ∧ u ∈ X := .rfl

/-- Observable slice $X_{A \cap B} = \Psi_{A \cap B} \cap X$. -/
def obsInter (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleInter G X X_A X_B ∩ X

lemma obsInter_def (G : Digraph V) (X X_A X_B : Set V) :
    obsInter G X X_A X_B = moduleInter G X X_A X_B ∩ X := rfl

@[simp, grind =] lemma mem_obsInter_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ obsInter G X X_A X_B ↔ u ∈ moduleInter G X X_A X_B ∧ u ∈ X := .rfl

/-- Observable slice $X_{A \cup B} = \Psi_{A \cup B} \cap X$. -/
def obsUnion (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleUnion G X X_A X_B ∩ X

lemma obsUnion_def (G : Digraph V) (X X_A X_B : Set V) :
    obsUnion G X X_A X_B = moduleUnion G X X_A X_B ∩ X := rfl

@[simp, grind =] lemma mem_obsUnion_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ obsUnion G X X_A X_B ↔ u ∈ moduleUnion G X X_A X_B ∧ u ∈ X := .rfl

/-- Observable slice $X_{(A \cup B)^\mathsf{c}} = \Psi_{(A \cup B)^\mathsf{c}} \cap X$. -/
def obsCompl (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleCompl G X X_A X_B ∩ X

lemma obsCompl_def (G : Digraph V) (X X_A X_B : Set V) :
    obsCompl G X X_A X_B = moduleCompl G X X_A X_B ∩ X := rfl

@[simp, grind =] lemma mem_obsCompl_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ obsCompl G X X_A X_B ↔ u ∈ moduleCompl G X X_A X_B ∧ u ∈ X := .rfl

/-- Parameter slice $\Theta_{A \setminus B} = \Psi_{A \setminus B} \cap X^\mathsf{c}$. -/
def paramDiff (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleDiff G X X_A X_B ∩ Xᶜ

lemma paramDiff_def (G : Digraph V) (X X_A X_B : Set V) :
    paramDiff G X X_A X_B = moduleDiff G X X_A X_B ∩ Xᶜ := rfl

@[simp, grind =] lemma mem_paramDiff_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ paramDiff G X X_A X_B ↔ u ∈ moduleDiff G X X_A X_B ∧ u ∉ X := .rfl

/-- Parameter slice $\Theta_{A \cap B} = \Psi_{A \cap B} \cap X^\mathsf{c}$. -/
def paramInter (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleInter G X X_A X_B ∩ Xᶜ

lemma paramInter_def (G : Digraph V) (X X_A X_B : Set V) :
    paramInter G X X_A X_B = moduleInter G X X_A X_B ∩ Xᶜ := rfl

@[simp, grind =] lemma mem_paramInter_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ paramInter G X X_A X_B ↔ u ∈ moduleInter G X X_A X_B ∧ u ∉ X := .rfl

/-- Parameter slice $\Theta_{A \cup B} = \Psi_{A \cup B} \cap X^\mathsf{c}$. -/
def paramUnion (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleUnion G X X_A X_B ∩ Xᶜ

lemma paramUnion_def (G : Digraph V) (X X_A X_B : Set V) :
    paramUnion G X X_A X_B = moduleUnion G X X_A X_B ∩ Xᶜ := rfl

@[simp, grind =] lemma mem_paramUnion_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ paramUnion G X X_A X_B ↔ u ∈ moduleUnion G X X_A X_B ∧ u ∉ X := .rfl

/-- Parameter slice
$\Theta_{(A \cup B)^\mathsf{c}} = \Psi_{(A \cup B)^\mathsf{c}} \cap X^\mathsf{c}$. -/
def paramCompl (G : Digraph V) (X X_A X_B : Set V) : Set V :=
  moduleCompl G X X_A X_B ∩ Xᶜ

lemma paramCompl_def (G : Digraph V) (X X_A X_B : Set V) :
    paramCompl G X X_A X_B = moduleCompl G X X_A X_B ∩ Xᶜ := rfl

@[simp, grind =] lemma mem_paramCompl_iff {G : Digraph V} {X X_A X_B : Set V} {u : V} :
    u ∈ paramCompl G X X_A X_B ↔ u ∈ moduleCompl G X X_A X_B ∧ u ∉ X := .rfl

lemma moduleInter_comm (G : Digraph V) (X X_A X_B : Set V) :
    moduleInter G X X_A X_B = moduleInter G X X_B X_A :=
  Set.inter_comm _ _

lemma moduleUnion_comm (G : Digraph V) (X X_A X_B : Set V) :
    moduleUnion G X X_A X_B = moduleUnion G X X_B X_A :=
  Set.union_comm _ _

lemma moduleCompl_comm (G : Digraph V) (X X_A X_B : Set V) :
    moduleCompl G X X_A X_B = moduleCompl G X X_B X_A := by
  rw [moduleCompl_def, moduleUnion_comm, ← moduleCompl_def]

lemma obsInter_comm (G : Digraph V) (X X_A X_B : Set V) :
    obsInter G X X_A X_B = obsInter G X X_B X_A := by
  rw [obsInter_def, moduleInter_comm, ← obsInter_def]

lemma paramInter_comm (G : Digraph V) (X X_A X_B : Set V) :
    paramInter G X X_A X_B = paramInter G X X_B X_A := by
  rw [paramInter_def, moduleInter_comm, ← paramInter_def]

lemma paramCompl_comm (G : Digraph V) (X X_A X_B : Set V) :
    paramCompl G X X_A X_B = paramCompl G X X_B X_A := by
  rw [paramCompl_def, moduleCompl_comm, ← paramCompl_def]

/-- Four-way Venn partition of the full variable set $\Psi = \Psi_{A \setminus B} \cup
\Psi_{B \setminus A} \cup \Psi_{A \cap B} \cup \Psi_{(A \cup B)^\mathsf{c}}$. -/
theorem moduleDiff_union_inter_union_compl (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪
      moduleInter G X X_A X_B ∪ moduleCompl G X X_A X_B = Set.univ := by
  ext u
  simp only [Set.mem_union, mem_moduleDiff_iff, mem_moduleInter_iff, mem_moduleCompl_iff,
    Set.mem_univ, iff_true]
  tauto

/-- `moduleDiff G X X_A X_B` and `moduleDiff G X X_B X_A` are disjoint. -/
theorem disjoint_moduleDiff_moduleDiff (G : Digraph V) (X X_A X_B : Set V) :
    Disjoint (moduleDiff G X X_A X_B) (moduleDiff G X X_B X_A) :=
  Set.disjoint_left.mpr fun _ hA hB ↦ hA.2 hB.1

/-- `moduleDiff G X X_A X_B` and `moduleInter G X X_A X_B` are disjoint. -/
theorem disjoint_moduleDiff_moduleInter (G : Digraph V) (X X_A X_B : Set V) :
    Disjoint (moduleDiff G X X_A X_B) (moduleInter G X X_A X_B) :=
  Set.disjoint_left.mpr fun _ hD hI ↦ hD.2 hI.2

/-- `moduleDiff G X X_A X_B` and `moduleCompl G X X_A X_B` are disjoint. -/
theorem disjoint_moduleDiff_moduleCompl (G : Digraph V) (X X_A X_B : Set V) :
    Disjoint (moduleDiff G X X_A X_B) (moduleCompl G X X_A X_B) :=
  Set.disjoint_left.mpr fun _ hD hC ↦ hC (.inl hD.1)

/-- `moduleInter G X X_A X_B` and `moduleCompl G X X_A X_B` are disjoint. -/
theorem disjoint_moduleInter_moduleCompl (G : Digraph V) (X X_A X_B : Set V) :
    Disjoint (moduleInter G X X_A X_B) (moduleCompl G X X_A X_B) :=
  Set.disjoint_left.mpr fun _ hI hC ↦ hC (.inl hI.1)

/-- `moduleDiff G X X_A X_B` and `moduleInter G X X_A X_B` partition `ruleOneModule G X X_A`. -/
theorem moduleDiff_union_moduleInter (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_A X_B ∪ moduleInter G X X_A X_B = ruleOneModule G X X_A :=
  Set.sdiff_union_inter _ _

/-- `obsDiff G X X_A X_B` and `obsInter G X X_A X_B` partition `ruleOneObs G X X_A`. -/
theorem obsDiff_union_obsInter (G : Digraph V) (X X_A X_B : Set V) :
    obsDiff G X X_A X_B ∪ obsInter G X X_A X_B = ruleOneObs G X X_A := by
  rw [obsDiff_def, obsInter_def, ← Set.union_inter_distrib_right,
    moduleDiff_union_moduleInter, ruleOneObs_def]

/-- `paramDiff G X X_A X_B` and `paramInter G X X_A X_B` partition `ruleOneParams G X X_A`. -/
theorem paramDiff_union_paramInter (G : Digraph V) (X X_A X_B : Set V) :
    paramDiff G X X_A X_B ∪ paramInter G X X_A X_B = ruleOneParams G X X_A := by
  rw [paramDiff_def, paramInter_def, ← Set.union_inter_distrib_right,
    moduleDiff_union_moduleInter, ruleOneParams_def]

/-- `moduleDiff G X X_A X_B` decomposes into `paramDiff G X X_A X_B ∪ obsDiff G X X_A X_B`. -/
theorem moduleDiff_eq_paramDiff_union_obsDiff (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_A X_B = paramDiff G X X_A X_B ∪ obsDiff G X X_A X_B := by
  rw [paramDiff_def, obsDiff_def, Set.union_comm, Set.inter_union_compl]

/-- `moduleInter G X X_A X_B` decomposes into `paramInter G X X_A X_B ∪ obsInter G X X_A X_B`. -/
theorem moduleInter_eq_paramInter_union_obsInter (G : Digraph V) (X X_A X_B : Set V) :
    moduleInter G X X_A X_B = paramInter G X X_A X_B ∪ obsInter G X X_A X_B := by
  rw [paramInter_def, obsInter_def, Set.union_comm, Set.inter_union_compl]

/-- Three-way partition of `moduleUnion G X X_A X_B` into exclusive and shared module pieces. -/
theorem moduleDiff_union_moduleDiff_union_moduleInter (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪ moduleInter G X X_A X_B =
      moduleUnion G X X_A X_B := by
  ext u; simp only [Set.mem_union, mem_moduleDiff_iff, mem_moduleInter_iff, mem_moduleUnion_iff]
  tauto

/-- When `X_A ∪ X_B = X`, every observable in `obsDiff G X X_A X_B` lies in `X_A`. -/
theorem obsDiff_subset {G : Digraph V} {X X_A X_B : Set V} (hpart : X_A ∪ X_B = X) :
    obsDiff G X X_A X_B ⊆ X_A := by
  rintro u ⟨⟨_, hu_notB⟩, huX⟩
  rw [← hpart] at huX
  rcases huX with huA | huB
  · exact huA
  · exact (hu_notB (subset_ruleOneModule G X X_B huB)).elim

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, `X_A` decomposes as
`obsDiff G X X_A X_B ∪ (obsInter G X X_A X_B ∩ X_A)`. -/
theorem obs_eq_obsDiff_union_inter {G : Digraph V} {X X_A X_B : Set V}
    (hX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) :
    X_A = obsDiff G X X_A X_B ∪ (obsInter G X X_A X_B ∩ X_A) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (obsDiff_subset hpart) Set.inter_subset_right)
  intro u huA
  have hu_modA : u ∈ ruleOneModule G X X_A := subset_ruleOneModule G X X_A huA
  by_cases hu_modB : u ∈ ruleOneModule G X X_B
  · exact .inr ⟨⟨⟨hu_modA, hu_modB⟩, hX huA⟩, huA⟩
  · exact .inl ⟨⟨hu_modA, hu_modB⟩, hX huA⟩

/-- When `X_A` and `X_B` partition `X`, the non-primary observables of `ruleOneObs G X X_A` are
precisely `obsInter G X X_A X_B ∩ X_B`. -/
theorem ruleOneObs_diff_eq {G : Digraph V} {X X_A X_B : Set V}
    (hX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) :
    ruleOneObs G X X_A \ X_A = obsInter G X X_A X_B ∩ X_B := by
  ext u
  simp only [Set.mem_sdiff, mem_ruleOneObs_iff, Set.mem_inter_iff, mem_obsInter_iff,
    mem_moduleInter_iff]
  constructor
  · rintro ⟨⟨huA, huX⟩, hu_not_XA⟩
    have hu_union : u ∈ X_A ∪ X_B := hpart.symm ▸ (Set.union_eq_right.mpr hX ▸ huX)
    rcases hu_union with hu_XA | hu_XB
    · exact (hu_not_XA hu_XA).elim
    · exact ⟨⟨⟨huA, subset_ruleOneModule G X X_B hu_XB⟩, huX⟩, hu_XB⟩
  · rintro ⟨⟨⟨huA, _⟩, huX⟩, hu_XB⟩
    exact ⟨⟨huA, huX⟩, Set.disjoint_right.mp hdisj hu_XB⟩

/-- Every variable in `moduleDiff G X X_A X_B` belongs to `ruleOneCore G X X_A`. -/
theorem moduleDiff_subset_ruleOneCore {G : Digraph V} {X X_A X_B : Set V}
    (hX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) :
    moduleDiff G X X_A X_B ⊆ ruleOneCore G X X_A := by
  rintro u ⟨huA, hu_notB⟩
  rw [ruleOneModule_eq_core_union_parents hX] at huA
  rcases huA with hu_core | hu_pa
  · exact hu_core
  · rw [dagParents_ruleOneCore_eq hX] at hu_pa
    rcases hu_pa with ⟨⟨_, huX⟩, hu_notA⟩
    rw [← hpart] at huX
    rcases huX with hu_XA | hu_XB
    · exact (hu_notA hu_XA).elim
    · exact (hu_notB (subset_ruleOneModule G X X_B hu_XB)).elim

-- Section 2.3.1 & Appendix A.1: Lemma 1

/-- When `X_A ∪ X_B = X`, there are no observables outside $\Psi_{A \cup B}$, i.e.,
$X_{(A \cup B)^\mathsf{c}} = \emptyset$. -/
theorem obsCompl_eq_empty {G : Digraph V} {X X_A X_B : Set V} (hpart : X_A ∪ X_B = X) :
    obsCompl G X X_A X_B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro u ⟨hu_compl, huX⟩
  rw [← hpart] at huX
  rcases huX with huA | huB
  · exact hu_compl (.inl (subset_ruleOneModule G X X_A huA))
  · exact hu_compl (.inr (subset_ruleOneModule G X X_B huB))

/-- When `X_A ∪ X_B = X`, $\Psi_{(A \cup B)^\mathsf{c}}$ contains only parameters, so
$\Psi_{(A \cup B)^\mathsf{c}} = \Theta_{(A \cup B)^\mathsf{c}}$. -/
theorem moduleCompl_eq_paramCompl {G : Digraph V} {X X_A X_B : Set V} (hpart : X_A ∪ X_B = X) :
    moduleCompl G X X_A X_B = paramCompl G X X_A X_B := by
  rw [← Set.inter_union_compl (moduleCompl G X X_A X_B) X, ← obsCompl_def, ← paramCompl_def,
    obsCompl_eq_empty hpart, Set.empty_union]

private lemma ruleOneModule_self (G : Digraph V) (X : Set V) :
    ruleOneModule G X X = G.ancestorSet X := by
  rw [ruleOneModule_def, Set.sdiff_self, Digraph.deleteInEdges_empty]

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, the union $\Psi_{A \cup B}$ of
`ruleOneModule G X X_A` and `ruleOneModule G X X_B` is `G`-ancestral. -/
theorem isAncestralSet_moduleUnion {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    G.IsAncestralSet (moduleUnion G X X_A X_B) := by
  rw [moduleUnion_def, ← ruleOneModule_union hAX hBX, hpart, ruleOneModule_self]
  exact G.isAncestralSet_ancestorSet X

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, the complement
$\Psi_{(A \cup B)^\mathsf{c}}$ has no external children:
$\mathrm{ch}(\Psi_{(A \cup B)^\mathsf{c}}) = \emptyset$. -/
theorem dagChildren_moduleCompl_eq_empty {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagChildren G (moduleCompl G X X_A X_B) = ∅ := by
  rw [← isAncestralSet_compl_iff_dagChildren_eq_empty, moduleCompl_def, compl_compl]
  exact isAncestralSet_moduleUnion hAX hBX hpart

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, the external parents of $\Psi_{A \setminus B}$ lie in
$\Psi_{A \cap B}$ ($\mathrm{pa}(\Psi_{A \setminus B}) \subseteq \Psi_{A \cap B}$). -/
theorem dagParents_moduleDiff_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagParents G (moduleDiff G X X_A X_B) ⊆ moduleInter G X X_A X_B := by
  rintro u ⟨hu_not_diff, v, hv_diff, huv⟩
  have huA : u ∈ ruleOneModule G X X_A :=
    mem_ruleOneModule_of_adj_mem_ruleOneCore hAX huv
      (moduleDiff_subset_ruleOneCore hAX hpart hv_diff)
  exact ⟨huA, by_contra fun hu_notB ↦ hu_not_diff ⟨huA, hu_notB⟩⟩

/-- When `X_B ⊆ X` and `X_A ∪ X_B = X`, the external children of $\Psi_{A \setminus B}$ lie in
$\Psi_{A \cap B} \cup \Psi_{(A \cup B)^\mathsf{c}}$
($\mathrm{ch}(\Psi_{A \setminus B}) \subseteq \Psi_{A \cap B} \cup \Psi_{(A \cup B)^\mathsf{c}}$).
-/
theorem dagChildren_moduleDiff_subset {G : Digraph V} {X X_A X_B : Set V}
    (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagChildren G (moduleDiff G X X_A X_B) ⊆
      moduleInter G X X_A X_B ∪ moduleCompl G X X_A X_B := by
  rintro v ⟨hv_not_diffA, u, hu_diffA, huv⟩
  have hv_not_diffB : v ∉ moduleDiff G X X_B X_A := fun hv_diffB ↦
    hu_diffA.2 (mem_ruleOneModule_of_adj_mem_ruleOneCore hBX huv
      (moduleDiff_subset_ruleOneCore hBX (Set.union_comm X_A X_B ▸ hpart) hv_diffB))
  by_cases hvA : v ∈ ruleOneModule G X X_A
  · exact .inl ⟨hvA, by_contra fun hvB ↦ hv_not_diffA ⟨hvA, hvB⟩⟩
  · exact .inr fun h ↦ h.elim hvA fun hvB ↦ hv_not_diffB ⟨hvB, hvA⟩

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, no v-structure $u \to c \leftarrow v$ exists in
`G` with $u \in \Psi_{A \setminus B}$, $c \in \Psi_{A \cap B}$, and $v \in \Psi_{B \setminus A}$. -/
theorem not_vStructure_moduleInter {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X)
    {u c v : V} (hu : u ∈ moduleDiff G X X_A X_B) (hc : c ∈ moduleInter G X X_A X_B)
    (hv : v ∈ moduleDiff G X X_B X_A) :
    ¬ (G.Adj u c ∧ G.Adj v c) := by
  rintro ⟨huc, hvc⟩
  have hcA := hc.1
  rw [ruleOneModule_eq_core_union_parents hAX] at hcA
  rcases hcA with hc_coreA | hc_paA
  · exact hv.2 (mem_ruleOneModule_of_adj_mem_ruleOneCore hAX hvc hc_coreA)
  · rw [dagParents_ruleOneCore_eq hAX] at hc_paA
    rcases hc_paA with ⟨⟨_, hcX⟩, hc_not_XA⟩
    rw [← hpart] at hcX
    rcases hcX with hc_XA | hc_XB
    · exact hc_not_XA hc_XA
    · have hc_coreB : c ∈ ruleOneCore G X X_B :=
        (G.deleteOutEdges X).subset_ancestorSet X_B hc_XB
      exact hu.2 (mem_ruleOneModule_of_adj_mem_ruleOneCore hBX huc hc_coreB)

/-- When `X_A ⊆ X` and `X_B ⊆ X`, the external parents of $\Theta_{A \cap B}$ lie in $X_{A \cap B}$
($\mathrm{pa}(\Theta_{A \cap B}) \subseteq X_{A \cap B}$). -/
theorem dagParents_paramInter_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) :
    dagParents G (paramInter G X X_A X_B) ⊆ obsInter G X X_A X_B := by
  rintro u ⟨hu_not_pI, v, ⟨⟨hvA, hvB⟩, hv_notX⟩, huv⟩
  have hv_coreA : v ∈ ruleOneCore G X X_A := by
    have hv_pA : v ∈ ruleOneParams G X X_A := ⟨hvA, hv_notX⟩
    rw [ruleOneParams_eq_ruleOneCore_diff hAX] at hv_pA
    exact hv_pA.1
  have hv_coreB : v ∈ ruleOneCore G X X_B := by
    have hv_pB : v ∈ ruleOneParams G X X_B := ⟨hvB, hv_notX⟩
    rw [ruleOneParams_eq_ruleOneCore_diff hBX] at hv_pB
    exact hv_pB.1
  have huI : u ∈ moduleInter G X X_A X_B :=
    ⟨mem_ruleOneModule_of_adj_mem_ruleOneCore hAX huv hv_coreA,
      mem_ruleOneModule_of_adj_mem_ruleOneCore hBX huv hv_coreB⟩
  exact ⟨huI, by_contra fun hu_notX ↦ hu_not_pI ⟨huI, hu_notX⟩⟩

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, the external parents of $X_{A \cap B}$ lie in
$\Theta_{A \setminus B} \cup \Theta_{A \cap B} \cup \Theta_{B \setminus A} \cup
X_{A \setminus B} \cup X_{B \setminus A}$. -/
theorem dagParents_obsInter_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagParents G (obsInter G X X_A X_B) ⊆
      paramDiff G X X_A X_B ∪ paramInter G X X_A X_B ∪ paramDiff G X X_B X_A ∪
        obsDiff G X X_A X_B ∪ obsDiff G X X_B X_A := by
  rintro u ⟨hu_not_oI, v, ⟨⟨hvA, _⟩, _⟩, huv⟩
  have hu_union : u ∈ moduleUnion G X X_A X_B :=
    isAncestralSet_moduleUnion hAX hBX hpart huv (.inl hvA)
  simp only [Set.mem_union, mem_paramDiff_iff, mem_paramInter_iff, mem_obsDiff_iff,
    mem_moduleDiff_iff, mem_moduleInter_iff]
  simp only [mem_obsInter_iff, mem_moduleInter_iff] at hu_not_oI
  simp only [mem_moduleUnion_iff] at hu_union
  by_cases huX : u ∈ X <;> by_cases huA : u ∈ ruleOneModule G X X_A <;>
    by_cases huB : u ∈ ruleOneModule G X X_B <;> tauto

-- Section 2.3.2–2.3.3: Rule 2 and Definition 3 cut-sub-graphs

/-- Module precedence $A \rightharpoonup B$: there exists a directed arc $u \to v$ in `G` from a
shared node $u \in \Psi_{A \cap B}$ to an exclusive node $v \in \Psi_{B \setminus A}$. -/
def ModulePrecedes (G : Digraph V) (X X_A X_B : Set V) : Prop :=
  ∃ u ∈ moduleInter G X X_A X_B, ∃ v ∈ moduleDiff G X X_B X_A, G.Adj u v

lemma modulePrecedes_def (G : Digraph V) (X X_A X_B : Set V) :
    ModulePrecedes G X X_A X_B =
      (∃ u ∈ moduleInter G X X_A X_B, ∃ v ∈ moduleDiff G X X_B X_A, G.Adj u v) := rfl

@[simp, grind =] lemma modulePrecedes_iff {G : Digraph V} {X X_A X_B : Set V} :
    ModulePrecedes G X X_A X_B ↔
      ∃ u ∈ moduleInter G X X_A X_B, ∃ v ∈ moduleDiff G X X_B X_A, G.Adj u v := .rfl

/-- Unordered modules $(A, B)$: neither $A \rightharpoonup B$ nor $B \rightharpoonup A$ holds. -/
def ModulesUnordered (G : Digraph V) (X X_A X_B : Set V) : Prop :=
  ¬ ModulePrecedes G X X_A X_B ∧ ¬ ModulePrecedes G X X_B X_A

lemma modulesUnordered_def (G : Digraph V) (X X_A X_B : Set V) :
    ModulesUnordered G X X_A X_B =
      (¬ ModulePrecedes G X X_A X_B ∧ ¬ ModulePrecedes G X X_B X_A) := rfl

@[simp, grind =] lemma modulesUnordered_iff {G : Digraph V} {X X_A X_B : Set V} :
    ModulesUnordered G X X_A X_B ↔
      ¬ ModulePrecedes G X X_A X_B ∧ ¬ ModulePrecedes G X X_B X_A := .rfl

lemma ModulesUnordered.symm {G : Digraph V} {X X_A X_B : Set V}
    (h : ModulesUnordered G X X_A X_B) : ModulesUnordered G X X_B X_A :=
  ⟨h.2, h.1⟩

lemma modulesUnordered_comm {G : Digraph V} {X X_A X_B : Set V} :
    ModulesUnordered G X X_A X_B ↔ ModulesUnordered G X X_B X_A :=
  ⟨ModulesUnordered.symm, ModulesUnordered.symm⟩

/-- The $\Psi_0$-cut-sub-graph $G_{\mathrm{cut}(\Psi_0)} = (\Psi, \mathcal{E}_0)$ of a digraph `G`,
obtained by removing all edges from $\Psi \setminus \Psi_0$ into $\Psi_0$:
$\mathcal{E}_0 = \{a \to b \in \mathcal{E} \mid b \notin \Psi_0 \lor (b \in \Psi_0 \land
a \in \Psi_0)\}$. -/
def cutSubgraph (G : Digraph V) (Ψ₀ : Set V) : Digraph V where
  Adj a b := G.Adj a b ∧ (b ∉ Ψ₀ ∨ (b ∈ Ψ₀ ∧ a ∈ Ψ₀))

lemma cutSubgraph_def (G : Digraph V) (Ψ₀ : Set V) :
    cutSubgraph G Ψ₀ = ⟨fun a b ↦ G.Adj a b ∧ (b ∉ Ψ₀ ∨ (b ∈ Ψ₀ ∧ a ∈ Ψ₀))⟩ := rfl

@[simp, grind =] lemma cutSubgraph_adj (G : Digraph V) (Ψ₀ : Set V) (a b : V) :
    (cutSubgraph G Ψ₀).Adj a b ↔ G.Adj a b ∧ (b ∉ Ψ₀ ∨ (b ∈ Ψ₀ ∧ a ∈ Ψ₀)) := .rfl

/-- The cut-sub-graph `cutSubgraph G Ψ₀` is a spanning subdigraph of `G`. -/
theorem cutSubgraph_le (G : Digraph V) (Ψ₀ : Set V) : cutSubgraph G Ψ₀ ≤ G :=
  fun _ _ h ↦ h.1

/-- Pruning a DAG `G` to `cutSubgraph G Ψ₀` preserves directed acyclicity. -/
theorem IsAcyclic.cutSubgraph {G : Digraph V} (hG : G.IsAcyclic) (Ψ₀ : Set V) :
    (cutSubgraph G Ψ₀).IsAcyclic :=
  hG.anti (cutSubgraph_le G Ψ₀)

private lemma mem_ruleOneModule_of_cutSubgraph_step {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X)
    (hinter : moduleInter G X X_A X_B = ∅) {a b : V} (ha : a ∈ ruleOneModule G X X_A)
    (hstep : (cutSubgraph G (moduleCompl G X X_A X_B)).Adj a b ∨
      (cutSubgraph G (moduleCompl G X X_A X_B)).Adj b a) :
    b ∈ ruleOneModule G X X_A := by
  have hnot_inter : ∀ x, x ∈ ruleOneModule G X X_A → x ∈ ruleOneModule G X X_B → False := by
    intro x hxA hxB
    have hxI : x ∈ moduleInter G X X_A X_B := ⟨hxA, hxB⟩
    rw [hinter] at hxI
    exact hxI
  rcases hstep with ⟨hab, hcut⟩ | ⟨hba, _⟩
  · have ha_notC : a ∉ moduleCompl G X X_A X_B := fun hC ↦ hC (.inl ha)
    have hb_union : b ∈ ruleOneModule G X X_A ∪ ruleOneModule G X X_B := by
      rcases hcut with hb_notC | ⟨_, haC⟩
      · exact by_contra fun hb_notU ↦ hb_notC hb_notU
      · exact (ha_notC haC).elim
    rcases hb_union with hbA | hbB
    · exact hbA
    · have hb_diffB : b ∈ moduleDiff G X X_B X_A := ⟨hbB, fun hbA ↦ hnot_inter b hbA hbB⟩
      have ha_not_diffB : a ∉ moduleDiff G X X_B X_A := fun ha_diffB ↦ ha_diffB.2 ha
      have haI : a ∈ moduleInter G X X_B X_A :=
        dagParents_moduleDiff_subset hBX (Set.union_comm X_A X_B ▸ hpart)
          ⟨ha_not_diffB, b, hb_diffB, hab⟩
      exact (hnot_inter a haI.2 haI.1).elim
  · have hb_union : b ∈ moduleUnion G X X_A X_B :=
      isAncestralSet_moduleUnion hAX hBX hpart hba (.inl ha)
    rcases hb_union with hbA | hbB
    · exact hbA
    · have ha_diffA : a ∈ moduleDiff G X X_A X_B := ⟨ha, fun haB ↦ hnot_inter a ha haB⟩
      have hb_not_diffA : b ∉ moduleDiff G X X_A X_B :=
        fun hb_diffA ↦ hnot_inter b hb_diffA.1 hbB
      have hbI : b ∈ moduleInter G X X_A X_B :=
        dagParents_moduleDiff_subset hAX hpart ⟨hb_not_diffA, a, ha_diffA, hba⟩
      exact (hnot_inter b hbI.1 hbI.2).elim

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, the module overlap $\Psi_{A \cap B}$ is empty
if and only if `ruleOneModule G X X_A` and `ruleOneModule G X X_B` are disconnected in the
$\Psi_{(A \cup B)^\mathsf{c}}$-cut-sub-graph $G_{\mathrm{cut}(\Psi_{(A \cup B)^\mathsf{c}})}$. -/
theorem moduleInter_eq_empty_iff_cutSubgraph_disconnected
    {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    moduleInter G X X_A X_B = ∅ ↔
      ¬ ∃ u ∈ ruleOneModule G X X_A, ∃ v ∈ ruleOneModule G X X_B,
        Nonempty ((cutSubgraph G (moduleCompl G X X_A X_B)).SignedWalk u v) := by
  constructor
  · rintro hinter ⟨u, huA, v, hvB, ⟨w⟩⟩
    have hwalk : ∀ {x y : V},
        (cutSubgraph G (moduleCompl G X X_A X_B)).SignedWalk x y →
        x ∈ ruleOneModule G X X_A → y ∈ ruleOneModule G X X_A := by
      intro x y p
      induction p with
      | nil => exact id
      | consFwd h _ ih =>
        exact fun hx ↦ ih (mem_ruleOneModule_of_cutSubgraph_step hAX hBX hpart hinter hx (.inl h))
      | consBwd h _ ih =>
        exact fun hx ↦ ih (mem_ruleOneModule_of_cutSubgraph_step hAX hBX hpart hinter hx (.inr h))
    have hvI : v ∈ moduleInter G X X_A X_B := ⟨hwalk w huA, hvB⟩
    rw [hinter] at hvI
    exact hvI
  · intro hdisconn
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨huA, huB⟩
    exact hdisconn ⟨u, huA, u, huB, ⟨.nil⟩⟩

end TwoModulePartitionAndLemmaOne

end Papers.arxiv_2211_03274
