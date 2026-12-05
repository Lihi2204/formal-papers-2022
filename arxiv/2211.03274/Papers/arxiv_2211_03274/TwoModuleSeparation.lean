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

public import Papers.arxiv_2211_03274.TwoModulePartition

/-!
# Two-Module $d$-Separation, Minimal Self-Containment, and Rule 3 Pruning

This module formalizes the graphical $d$-separation, parent-set inclusion, minimal
self-containment, and cut-sub-graph invariance theorems of Sections 2.3.2–2.3.3 (Appendices A.2–A.4)
of Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback within Modularised
Bayesian Inference"* (`arXiv:2211.03274v1`), under standard Lean axioms:

1. **Lemma 3 (`\label{Th1}`, Section 2.3.3, Appendix A.4)**:
   `isDSeparated_moduleDiff_moduleInter`, `moduleInter_eq_empty_of_modulesUnordered` (proved for any
   disjoint observable subsets `X_A, X_B ⊆ X`), and
   `isDSeparated_moduleDiff_empty_of_modulesUnordered`.
2. **Lemma 2 graphical $d$-separation & parent inclusions (`\label{l2}`, Section 2.3.2,
   Appendix A.2)**: `isDSeparated_paramDiff_moduleDiff`, `dagParents_paramDiff_subset`,
   `dagParents_obsDiff_subset`, `dagParents_obsInter_inter_subset`,
   `ruleOneCore_diff_paramInter_eq`, and `dagParents_condModuleB_subset`.
3. **Theorem 1 graphical minimal self-containment, Rule 3 cut-sub-graph invariance, and
Definition 1 vs Rule 1 comparison (Appendix A.3)**.

## Main declarations

- `Papers.arxiv_2211_03274.isDSeparated_moduleDiff_moduleInter`,
  `Papers.arxiv_2211_03274.moduleInter_eq_empty_of_modulesUnordered`,
  `Papers.arxiv_2211_03274.isDSeparated_moduleDiff_empty_of_modulesUnordered`
- `Papers.arxiv_2211_03274.isDSeparated_paramDiff_moduleDiff`,
  `Papers.arxiv_2211_03274.dagParents_paramDiff_subset`,
  `Papers.arxiv_2211_03274.dagParents_obsDiff_subset`,
  `Papers.arxiv_2211_03274.dagParents_obsInter_inter_subset`,
  `Papers.arxiv_2211_03274.ruleOneCore_diff_paramInter_eq`,
  `Papers.arxiv_2211_03274.dagParents_condModuleB_subset`
- `Papers.arxiv_2211_03274.isSelfContainedDAGModule_ruleOneModule`,
  `Papers.arxiv_2211_03274.isMinimallySelfContainedDAGModule_ruleOneModule`,
  `Papers.arxiv_2211_03274.isMinimallySelfContainedDAGModule_iff_eq_ruleOneModule`,
  `Papers.arxiv_2211_03274.cutSubgraph_compl_eq`,
  `Papers.arxiv_2211_03274.inNeighborSet_cutSubgraph_eq_of_mem_core`,
  `Papers.arxiv_2211_03274.ruleOneCore_cutSubgraph_eq`,
  `Papers.arxiv_2211_03274.ruleOneModule_cutSubgraph_eq`
- `Papers.arxiv_2211_03274.ruleOneParams_subset_assocParams`,
  `Papers.arxiv_2211_03274.ruleOneObs_diff_subset_assocObs`,
  `Papers.arxiv_2211_03274.exists_fin_four_ruleOneParams_ssubset_assocParams`,
  `Papers.arxiv_2211_03274.assocParams_deleteInEdges_eq_ruleOneParams`,
  `Papers.arxiv_2211_03274.assocObs_deleteInEdges_eq_ruleOneObs_diff`

## Source correspondence

- `\label{Th1}` (Lemma 3 & Appendix A.4): `isDSeparated_moduleDiff_moduleInter`,
  `moduleInter_eq_empty_of_modulesUnordered`, `isDSeparated_moduleDiff_empty_of_modulesUnordered`.
- `\label{l2}` (Lemma 2 graphical part & Appendices A.2, A.3, A.5):
  `isDSeparated_paramDiff_moduleDiff`, `isDSeparated_paramDiff_moduleDiff_symm`,
  `dagParents_paramDiff_subset`, `dagParents_obsDiff_subset`, `dagParents_obsInter_inter_subset`,
  `ruleOneCore_diff_paramInter_eq`, `dagParents_condModuleB_subset`.
- `\label{l3}` (Theorem 1 graphical part & Appendix A.3) and `\label{Ar3}` (Rule 3 graphical part):
  `isSelfContainedDAGModule_ruleOneModule`, `isMinimallySelfContainedDAGModule_ruleOneModule`,
  `isMinimallySelfContainedDAGModule_iff_eq_ruleOneModule`, `cutSubgraph_compl_eq`,
  `inNeighborSet_cutSubgraph_eq_of_mem_core`, `ruleOneCore_cutSubgraph_eq`,
  `ruleOneModule_cutSubgraph_eq`, `ruleOneParams_subset_assocParams`,
  `ruleOneObs_diff_subset_assocObs`, `exists_fin_four_ruleOneParams_ssubset_assocParams`,
  `assocParams_deleteInEdges_eq_ruleOneParams`, `assocObs_deleteInEdges_eq_ruleOneObs_diff`.

## Formalization Notes

- **Item 1** (`README.md#formalization-notes`): in the proof of Theorem 1 (`\label{l3}`,
  Appendix A.3, p. 33, line 1511 of `arXiv:2211.03274v1`), the text writes
  $X_{X_A^\ast} = X_A \setminus X_A^\ast$ and $\Theta_{X_A^\ast} = \Theta_A$ for $X_A^\ast \subseteq
  X$, where $X_{X_A^\ast}$ and $\Theta_{X_A^\ast}$ are defined in Definition 1 via $d$-separation in
  $G$ given $\mathrm{an}^X(X_A^\ast)$. In the unpruned DAG $G$,
  $\Theta_A \subseteq \Theta_{X_A^\ast}$ (`ruleOneParams_subset_assocParams`) and
  $X_A \setminus X_A^\ast \subseteq X_{X_A^\ast}$ (`ruleOneObs_diff_subset_assocObs`), while
  conditioning on $\mathrm{an}^X(X_A^\ast)$ can activate a collider path from an upstream parameter
  outside $\Theta_A$ (`exists_fin_four_ruleOneParams_ssubset_assocParams`); on the incoming-pruned
  surgical graph `G.deleteInEdges (X \ X_A)` corresponding to Rule 1, $\Theta_{X_A^\ast} = \Theta_A$
  (`assocParams_deleteInEdges_eq_ruleOneParams`) and $X_{X_A^\ast} = X_A \setminus X_A^\ast$
  (`assocObs_deleteInEdges_eq_ruleOneObs_diff`) hold identically.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Relation

-- Section 2.3.3 & Appendix A.4: Lemma 3
section LemmaThreeAndDSeparation
variable {V : Type*}

private lemma not_adj_moduleDiff_moduleDiff {G : Digraph V} {X X_A X_B : Set V}
    (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) {u v : V}
    (hu : u ∈ moduleDiff G X X_A X_B) (hv : v ∈ moduleDiff G X X_B X_A) : ¬ G.Adj u v := by
  intro huv
  have hu_not_diffB : u ∉ moduleDiff G X X_B X_A :=
    Set.disjoint_left.mp (disjoint_moduleDiff_moduleDiff G X X_A X_B) hu
  have hu_inter : u ∈ moduleInter G X X_B X_A :=
    dagParents_moduleDiff_subset hBX (Set.union_comm X_A X_B ▸ hpart)
      (mem_dagParents_iff.mpr ⟨hu_not_diffB, v, hv, huv⟩)
  rw [moduleInter_comm] at hu_inter
  exact Set.disjoint_left.mp (disjoint_moduleDiff_moduleInter G X X_A X_B) hu hu_inter

private lemma not_moralGraph_adj_induce_moduleDiff {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) {A : Set V}
    (hA : A ⊆ moduleUnion G X X_A X_B) {u v : A}
    (hu : (u : V) ∈ moduleDiff G X X_A X_B) (hv : (v : V) ∈ moduleDiff G X X_B X_A) :
    ¬ (G.induce A).moralGraph.Adj u v := by
  rw [Digraph.moralGraph_adj]; rintro ⟨_, huv | hvu | ⟨c, huc, hvc⟩⟩
  · exact not_adj_moduleDiff_moduleDiff hBX hpart hu hv (Digraph.induce_adj.mp huv)
  · exact not_adj_moduleDiff_moduleDiff hAX (Set.union_comm X_A X_B ▸ hpart) hv hu
      (Digraph.induce_adj.mp hvu)
  · have huc' : G.Adj u.1 c.1 := Digraph.induce_adj.mp huc
    have hvc' : G.Adj v.1 c.1 := Digraph.induce_adj.mp hvc
    have hcU : c.1 ∈ moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪
        moduleInter G X X_A X_B := by
      rw [moduleDiff_union_moduleDiff_union_moduleInter]; exact hA c.2
    rcases hcU with (hc_diffA | hc_diffB) | hc_inter
    · exact not_adj_moduleDiff_moduleDiff hAX (Set.union_comm X_A X_B ▸ hpart) hv hc_diffA hvc'
    · exact not_adj_moduleDiff_moduleDiff hBX hpart hu hc_diffB huc'
    · exact not_vStructure_moduleInter hAX hBX hpart hu hc_inter hv ⟨huc', hvc'⟩

private lemma mem_moduleDiff_of_moralWalk_avoiding_moduleInter {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) {A : Set V}
    (hA : A ⊆ moduleUnion G X X_A X_B) :
    ∀ {u v : A} (p : (G.induce A).moralGraph.Walk u v), (v : V) ∈ moduleDiff G X X_B X_A →
      (∀ w ∈ p.support, (w : V) ∉ moduleInter G X X_A X_B) →
      (u : V) ∈ moduleDiff G X X_B X_A := by
  intro u v p hv hp; induction p with
  | nil => exact hv
  | @cons a b _ hadj q ih =>
    have hb : (b : V) ∈ moduleDiff G X X_B X_A :=
      ih hv fun w hw ↦ hp w (List.mem_cons_of_mem a hw)
    have ha_not_inter : (a : V) ∉ moduleInter G X X_A X_B :=
      hp a (SimpleGraph.Walk.start_mem_support _)
    have haU : (a : V) ∈ moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪
        moduleInter G X X_A X_B := by
      rw [moduleDiff_union_moduleDiff_union_moduleInter]; exact hA a.2
    rcases haU with (ha_diffA | ha_diffB) | ha_inter
    exacts [(not_moralGraph_adj_induce_moduleDiff hAX hBX hpart hA ha_diffA hb hadj).elim,
      ha_diffB, (ha_not_inter ha_inter).elim]

/-- For any digraph `G` and `X_A ⊆ X`, `X_B ⊆ X` with `X_A ∪ X_B = X`, $\Psi_{A \setminus B}$ and
$\Psi_{B \setminus A}$ are $d$-separated by $\Psi_{A \cap B}$ in `G`. -/
theorem isDSeparated_moduleDiff_moduleInter {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    G.IsDSeparated (moduleDiff G X X_A X_B) (moduleDiff G X X_B X_A)
      (moduleInter G X X_A X_B) := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated, Digraph.isMoralSeparated_iff]
  intro x hx y hy hxA hyA p; by_contra! hp
  have hA : G.ancestorSet (moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪
      moduleInter G X X_A X_B) ⊆ moduleUnion G X X_A X_B := by
    rw [moduleDiff_union_moduleDiff_union_moduleInter,
      Digraph.isAncestralSet_iff_ancestorSet_eq.mp (isAncestralSet_moduleUnion hAX hBX hpart)]
  have hx_diffB : x ∈ moduleDiff G X X_B X_A :=
    mem_moduleDiff_of_moralWalk_avoiding_moduleInter hAX hBX hpart hA p hy hp
  exact Set.disjoint_left.mp (disjoint_moduleDiff_moduleDiff G X X_A X_B) hx hx_diffB

private lemma mem_of_mem_ruleOneModule_of_forall_not_adj_core {G : Digraph V} {X X_star : Set V}
    (hX : X_star ⊆ X) {u : V} (hu : u ∈ ruleOneModule G X X_star)
    (hno : ∀ v ∈ ruleOneCore G X X_star, ¬ G.Adj u v) : u ∈ X_star := by
  rw [ruleOneModule_eq_core_union_parents hX] at hu
  rcases hu with hu_core | hu_pa
  · obtain ⟨a, ha, hua⟩ := mem_ruleOneCore_iff.mp hu_core
    cases hua using ReflTransGen.head_induction_on with
    | refl => exact ha
    | @head _ y hxy hya =>
      have hy_core : y ∈ ruleOneCore G X X_star := mem_ruleOneCore_iff.mpr ⟨a, ha, hya⟩
      exact (hno y hy_core (Digraph.deleteOutEdges_adj _ _ _ _ |>.mp hxy).2).elim
  · obtain ⟨_, v, hv, huv⟩ := mem_dagParents_iff.mp hu_pa; exact (hno v hv huv).elim

/-- On a finite acyclic digraph `G`, for any disjoint observable subsets `X_A ⊆ X` and `X_B ⊆ X`
satisfying `ModulesUnordered G X X_A X_B`, the module overlap $\Psi_{A \cap B}$ is empty. -/
theorem moduleInter_eq_empty_of_modulesUnordered [Finite V] {G : Digraph V} {X X_A X_B : Set V}
    (hG : G.IsAcyclic) (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hdisj : Disjoint X_A X_B)
    (hunord : ModulesUnordered G X X_A X_B) :
    moduleInter G X X_A X_B = ∅ := by
  by_contra hne
  have : Nonempty (moduleInter G X X_A X_B) := (Set.nonempty_iff_ne_empty.mpr hne).to_subtype
  obtain ⟨⟨s, hs⟩, hsink⟩ := (hG.induce (moduleInter G X X_A X_B)).exists_isSink
  have hno_union : ∀ w ∈ moduleUnion G X X_A X_B, ¬ G.Adj s w := by
    intro w hw hsw
    have hw_tri : w ∈ moduleDiff G X X_A X_B ∪ moduleDiff G X X_B X_A ∪
        moduleInter G X X_A X_B := by
      rw [moduleDiff_union_moduleDiff_union_moduleInter]; exact hw
    rcases hw_tri with (hw_diffA | hw_diffB) | hw_inter
    · apply hunord.2; rw [modulePrecedes_iff, moduleInter_comm]; exact ⟨s, hs, w, hw_diffA, hsw⟩
    · apply hunord.1; rw [modulePrecedes_iff]; exact ⟨s, hs, w, hw_diffB, hsw⟩
    · exact hsink.not_adj ⟨w, hw_inter⟩ (Digraph.induce_adj.mpr hsw)
  have hsA : s ∈ X_A :=
    mem_of_mem_ruleOneModule_of_forall_not_adj_core hAX (mem_moduleInter_iff.mp hs).1 fun v hv ↦
      hno_union v (mem_moduleUnion_iff.mpr (.inl (ruleOneCore_subset_ruleOneModule hAX hv)))
  have hsB : s ∈ X_B :=
    mem_of_mem_ruleOneModule_of_forall_not_adj_core hBX (mem_moduleInter_iff.mp hs).2 fun v hv ↦
      hno_union v (mem_moduleUnion_iff.mpr (.inr (ruleOneCore_subset_ruleOneModule hBX hv)))
  exact Set.disjoint_left.mp hdisj hsA hsB

/-- On a finite acyclic digraph `G`, when `X_A` and `X_B` partition `X` and satisfy
`ModulesUnordered G X X_A X_B`, $\Psi_{A \setminus B}$ and $\Psi_{B \setminus A}$ are
unconditionally $d$-separated (by $\emptyset$) in `G`. -/
theorem isDSeparated_moduleDiff_empty_of_modulesUnordered [Finite V] {G : Digraph V}
    {X X_A X_B : Set V} (hG : G.IsAcyclic) (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
    (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B)
    (hunord : ModulesUnordered G X X_A X_B) :
    G.IsDSeparated (moduleDiff G X X_A X_B) (moduleDiff G X X_B X_A) ∅ := by
  have hsep := isDSeparated_moduleDiff_moduleInter (G := G) hAX hBX hpart
  rwa [moduleInter_eq_empty_of_modulesUnordered hG hAX hBX hdisj hunord] at hsep

end LemmaThreeAndDSeparation

-- Section 2.3.2 & Appendices A.2, A.3, A.5: Lemma 2 and parent inclusions
section LemmaTwoAndParentInclusions
variable {V : Type*}

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, $\Theta_{B \setminus A}$ is $d$-separated from
$\Psi_{A \setminus B}$ by $\Theta_{A \cap B} \cup X_{A \cap B} \cup X_{B \setminus A}$ in `G`. -/
theorem isDSeparated_paramDiff_moduleDiff {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    G.IsDSeparated (paramDiff G X X_B X_A) (moduleDiff G X X_A X_B)
      (paramInter G X X_A X_B ∪ obsInter G X X_A X_B ∪ obsDiff G X X_B X_A) := by
  have hsep := isDSeparated_moduleDiff_moduleInter (G := G) hAX hBX hpart
  rw [moduleDiff_eq_paramDiff_union_obsDiff G X X_B X_A,
    moduleInter_eq_paramInter_union_obsInter G X X_A X_B] at hsep
  exact hsep.weak_union.symm

/-- When `X_A ⊆ X`, `X_B ⊆ X`, and `X_A ∪ X_B = X`, $\Theta_{A \setminus B}$ is $d$-separated from
$\Psi_{B \setminus A}$ by $\Theta_{A \cap B} \cup X_{A \cap B} \cup X_{A \setminus B}$ in `G`. -/
theorem isDSeparated_paramDiff_moduleDiff_symm {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    G.IsDSeparated (paramDiff G X X_A X_B) (moduleDiff G X X_B X_A)
      (paramInter G X X_A X_B ∪ obsInter G X X_A X_B ∪ obsDiff G X X_A X_B) := by
  rw [paramInter_comm, obsInter_comm]
  exact isDSeparated_paramDiff_moduleDiff hBX hAX (Set.union_comm X_A X_B ▸ hpart)

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, the external parents of $\Theta_{A \setminus B}$ lie in
$\Theta_{A \cap B} \cup X_{A \setminus B} \cup X_{A \cap B}$. -/
theorem dagParents_paramDiff_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagParents G (paramDiff G X X_A X_B) ⊆
      paramInter G X X_A X_B ∪ obsDiff G X X_A X_B ∪ obsInter G X X_A X_B := by
  intro u hu; obtain ⟨hu_not_pD, v, hv_pD, huv⟩ := mem_dagParents_iff.mp hu
  by_cases hu_diff : u ∈ moduleDiff G X X_A X_B
  · have huX : u ∈ X :=
      by_contra fun hu_notX ↦ hu_not_pD (mem_paramDiff_iff.mpr ⟨hu_diff, hu_notX⟩)
    exact .inl (.inr (mem_obsDiff_iff.mpr ⟨hu_diff, huX⟩))
  · have hv_diff : v ∈ moduleDiff G X X_A X_B := (mem_paramDiff_iff.mp hv_pD).1
    have hu_inter : u ∈ moduleInter G X X_A X_B :=
      dagParents_moduleDiff_subset hAX hpart (mem_dagParents_iff.mpr ⟨hu_diff, v, hv_diff, huv⟩)
    rw [moduleInter_eq_paramInter_union_obsInter] at hu_inter
    exact hu_inter.elim (fun h ↦ .inl (.inl h)) .inr

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, the external parents of $X_{A \setminus B}$ lie in
$\Theta_{A \setminus B} \cup \Theta_{A \cap B} \cup X_{A \cap B}$. -/
theorem dagParents_obsDiff_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) :
    dagParents G (obsDiff G X X_A X_B) ⊆
      paramDiff G X X_A X_B ∪ paramInter G X X_A X_B ∪ obsInter G X X_A X_B := by
  intro u hu; obtain ⟨hu_not_oD, v, hv_oD, huv⟩ := mem_dagParents_iff.mp hu
  by_cases hu_diff : u ∈ moduleDiff G X X_A X_B
  · have hu_notX : u ∉ X := fun huX ↦ hu_not_oD (mem_obsDiff_iff.mpr ⟨hu_diff, huX⟩)
    exact .inl (.inl (mem_paramDiff_iff.mpr ⟨hu_diff, hu_notX⟩))
  · have hv_diff : v ∈ moduleDiff G X X_A X_B := (mem_obsDiff_iff.mp hv_oD).1
    have hu_inter : u ∈ moduleInter G X X_A X_B :=
      dagParents_moduleDiff_subset hAX hpart (mem_dagParents_iff.mpr ⟨hu_diff, v, hv_diff, huv⟩)
    rw [moduleInter_eq_paramInter_union_obsInter] at hu_inter
    exact hu_inter.elim (fun h ↦ .inl (.inr h)) .inr

/-- When `X_A ⊆ X` and `X_A, X_B` partition `X`, the external parents of $X_{A \cap B} \cap X_A$
lie in $\Theta_{A \cap B} \cup \Theta_{A \setminus B} \cup X_{A \setminus B} \cup
(X_{A \cap B} \cap X_B)$. -/
theorem dagParents_obsInter_inter_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) :
    dagParents G (obsInter G X X_A X_B ∩ X_A) ⊆
      paramInter G X X_A X_B ∪ paramDiff G X X_A X_B ∪
        obsDiff G X X_A X_B ∪ (obsInter G X X_A X_B ∩ X_B) := by
  intro u hu; obtain ⟨hu_not, v, ⟨_, hv_XA⟩, huv⟩ := mem_dagParents_iff.mp hu
  have hv_core : v ∈ ruleOneCore G X X_A := by
    rw [ruleOneCore_eq_params_union hAX]; exact .inr hv_XA
  have hu_modA : u ∈ ruleOneModule G X X_A :=
    mem_ruleOneModule_of_adj_mem_ruleOneCore hAX huv hv_core
  rw [← ruleOneObs_union_ruleOneParams] at hu_modA
  rcases hu_modA with hu_obsA | hu_paramA
  · by_cases hu_XA : u ∈ X_A
    · have hu_split : u ∈ obsDiff G X X_A X_B ∪ (obsInter G X X_A X_B ∩ X_A) := by
        rw [← obs_eq_obsDiff_union_inter hAX hpart]; exact hu_XA
      exact hu_split.elim (fun h ↦ .inl (.inr h)) fun h ↦ (hu_not h).elim
    · have hu_diff : u ∈ ruleOneObs G X X_A \ X_A := ⟨hu_obsA, hu_XA⟩
      rw [ruleOneObs_diff_eq hAX hpart hdisj] at hu_diff; exact .inr hu_diff
  · rw [← paramDiff_union_paramInter G X X_A X_B] at hu_paramA
    exact hu_paramA.elim (fun h ↦ .inl (.inl (.inr h))) fun h ↦ .inl (.inl (.inl h))

/-- When `X_B ⊆ X` and `X_A ∪ X_B = X`, `ruleOneCore G X X_B \ paramInter G X X_A X_B` decomposes
into `paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B)`. -/
theorem ruleOneCore_diff_paramInter_eq {G : Digraph V} {X X_A X_B : Set V}
    (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    ruleOneCore G X X_B \ paramInter G X X_A X_B =
      paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B) := by
  ext u; rw [ruleOneCore_eq_params_union hBX, ← paramDiff_union_paramInter G X X_B X_A,
    paramInter_comm G X X_B X_A]
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, mem_paramDiff_iff,
    mem_paramInter_iff, mem_obsDiff_iff, mem_obsInter_iff, mem_moduleDiff_iff, mem_moduleInter_iff]
  constructor
  · rintro ⟨(hu_pD | hu_pI) | huXB, hu_not_pI⟩
    · exact .inl (.inl hu_pD)
    · exact (hu_not_pI hu_pI).elim
    · by_cases huA : u ∈ ruleOneModule G X X_A
      · exact .inr ⟨⟨⟨huA, subset_ruleOneModule G X X_B huXB⟩, hBX huXB⟩, huXB⟩
      · exact .inl (.inr ⟨⟨subset_ruleOneModule G X X_B huXB, huA⟩, hBX huXB⟩)
  · rintro ((⟨⟨huB, huA⟩, huX⟩ | ⟨⟨huB, huA⟩, huX⟩) | ⟨⟨⟨_, huB⟩, _⟩, huXB⟩)
    · exact ⟨.inl (.inl ⟨⟨huB, huA⟩, huX⟩), fun h ↦ huA h.1.1⟩
    · have huXB : u ∈ X_B :=
        (hpart ▸ huX).elim (fun h ↦ (huA (subset_ruleOneModule G X X_A h)).elim) id
      exact ⟨.inr huXB, fun h ↦ h.2 huX⟩
    · exact ⟨.inr huXB, fun h ↦ h.2 (hBX huXB)⟩

/-- When `X_A, X_B ⊆ X` partition `X`, the external parents of
$\Theta_{B \setminus A} \cup X_{B \setminus A} \cup (X_{A \cap B} \cap X_B)$ lie in
$\Theta_{A \cap B} \cup (X_{A \cap B} \cap X_A)$. -/
theorem dagParents_condModuleB_subset {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) :
    dagParents G
        (paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B)) ⊆
      paramInter G X X_A X_B ∪ (obsInter G X X_A X_B ∩ X_A) := by
  intro u hu; rw [← ruleOneCore_diff_paramInter_eq hBX hpart] at hu
  obtain ⟨hu_not, v, ⟨hv_coreB, _⟩, huv⟩ := mem_dagParents_iff.mp hu
  have hu_modB : u ∈ ruleOneModule G X X_B :=
    mem_ruleOneModule_of_adj_mem_ruleOneCore hBX huv hv_coreB
  rw [ruleOneModule_eq_core_union_parents hBX] at hu_modB
  rcases hu_modB with hu_coreB | hu_paB
  · exact .inl (by_contra fun hu_not_pI ↦ hu_not ⟨hu_coreB, hu_not_pI⟩)
  · rw [dagParents_ruleOneCore_eq hBX,
      ruleOneObs_diff_eq hBX (Set.union_comm X_A X_B ▸ hpart) hdisj.symm,
      obsInter_comm] at hu_paB
    have hu_XA : u ∈ X_A := by
      rw [obs_eq_obsDiff_union_inter (G := G) hAX hpart]; exact .inr hu_paB
    exact .inr ⟨hu_paB.1, hu_XA⟩

end LemmaTwoAndParentInclusions

-- Section 2.3.3 & Appendix A.3: Theorem 1, Rule 3, and Definition 1
section TheoremOneRuleThreeAndDefOneComparison
variable {V : Type*}

/-- For any `X_A ⊆ X`, `ruleOneModule G X X_A` forms a self-contained DAG module for `X_A`. -/
theorem isSelfContainedDAGModule_ruleOneModule {G : Digraph V} {X X_A : Set V}
    (hX : X_A ⊆ X) : IsSelfContainedDAGModule G X X_A (ruleOneModule G X X_A) := by
  rw [isSelfContainedDAGModule_iff]
  refine ⟨hX, X_A, Set.Subset.rfl, Set.subset_inter (subset_ruleOneModule G X X_A) hX, ?_⟩
  rw [← ruleOneParams_def, ← ruleOneObs_def]
  exact dagParents_params_union_obs_eq hX

/-- For any `X_A ⊆ X`, `ruleOneModule G X X_A` forms a minimally self-contained DAG module for
`X_A`. -/
theorem isMinimallySelfContainedDAGModule_ruleOneModule {G : Digraph V} {X X_A : Set V}
    (hX : X_A ⊆ X) : IsMinimallySelfContainedDAGModule G X X_A (ruleOneModule G X X_A) :=
  isMinimallySelfContainedDAGModule_iff.mpr
    ⟨isSelfContainedDAGModule_ruleOneModule hX,
      fun _ hΨ' ↦ ruleOneModule_subset_of_isSelfContainedDAGModule hΨ'⟩

/-- For any `X_A ⊆ X`, a variable subset `Ψ_mod` is a minimally self-contained DAG module for `X_A`
if and only if `Ψ_mod = ruleOneModule G X X_A`. -/
theorem isMinimallySelfContainedDAGModule_iff_eq_ruleOneModule
    {G : Digraph V} {X X_A Ψ_mod : Set V} (hX : X_A ⊆ X) :
    IsMinimallySelfContainedDAGModule G X X_A Ψ_mod ↔ Ψ_mod = ruleOneModule G X X_A := by
  rw [isMinimallySelfContainedDAGModule_iff]
  refine ⟨fun ⟨hself, hmin⟩ ↦ Set.Subset.antisymm
    (hmin _ (isSelfContainedDAGModule_ruleOneModule hX))
    (ruleOneModule_subset_of_isSelfContainedDAGModule hself), ?_⟩
  rintro rfl
  exact isMinimallySelfContainedDAGModule_iff.mp
    (isMinimallySelfContainedDAGModule_ruleOneModule hX)

/-- The union of $\Psi_{B \setminus A}$ and $\Psi_{(A \cup B)^\mathsf{c}}$ equals
$(\Psi_A)^\mathsf{c}$. -/
theorem moduleDiff_union_moduleCompl (G : Digraph V) (X X_A X_B : Set V) :
    moduleDiff G X X_B X_A ∪ moduleCompl G X X_A X_B = (ruleOneModule G X X_A)ᶜ := by
  ext u; simp only [Set.mem_union, mem_moduleDiff_iff, mem_moduleCompl_iff, Set.mem_compl_iff]
  tauto

-- Rule 3: cut-sub-graph invariance of module cores and parents

/-- Pruning `G` with respect to $\Psi_{B \setminus A} \cup \Psi_{(A \cup B)^\mathsf{c}}$ coincides
with pruning `G` with respect to $(\Psi_A)^\mathsf{c}$. -/
theorem cutSubgraph_compl_eq (G : Digraph V) (X X_A X_B : Set V) :
    cutSubgraph G (moduleDiff G X X_B X_A ∪ moduleCompl G X X_A X_B) =
      cutSubgraph G (ruleOneModule G X X_A)ᶜ := by
  rw [moduleDiff_union_moduleCompl]

/-- When `X_A ⊆ X`, every core vertex `v ∈ ruleOneCore G X X_A` has the same incoming neighbors in
`cutSubgraph G (ruleOneModule G X X_A)ᶜ` as in `G`. -/
theorem inNeighborSet_cutSubgraph_eq_of_mem_core {G : Digraph V} {X X_A : Set V}
    (hX : X_A ⊆ X) {v : V} (hv : v ∈ ruleOneCore G X X_A) :
    (cutSubgraph G (ruleOneModule G X X_A)ᶜ).inNeighborSet v = G.inNeighborSet v := by
  have hv_mod : v ∈ ruleOneModule G X X_A := ruleOneCore_subset_ruleOneModule hX hv
  ext u; simp only [Digraph.mem_inNeighborSet_iff, cutSubgraph_adj, Set.mem_compl_iff, not_not]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, .inl hv_mod⟩⟩

/-- When `X_A ⊆ X`, `ruleOneCore` for `X_A` in `cutSubgraph G (ruleOneModule G X X_A)ᶜ` coincides
with `ruleOneCore G X X_A`. -/
theorem ruleOneCore_cutSubgraph_eq {G : Digraph V} {X X_A : Set V} (hX : X_A ⊆ X) :
    ruleOneCore (cutSubgraph G (ruleOneModule G X X_A)ᶜ) X X_A = ruleOneCore G X X_A := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro u ⟨a, ha, hua⟩
    exact ⟨a, ha, ReflTransGen.mono
      (fun _ _ h ↦ ⟨(Digraph.deleteOutEdges_adj _ _ _ _ |>.mp h).1,
        (cutSubgraph_le G _) (Digraph.deleteOutEdges_adj _ _ _ _ |>.mp h).2⟩) u a hua⟩
  · intro u hu; obtain ⟨a, ha, hua⟩ := mem_ruleOneCore_iff.mp hu; clear hu
    refine mem_ruleOneCore_iff.mpr ⟨a, ha, ?_⟩
    induction hua using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head x y hxy hya ih =>
      obtain ⟨hx_notX, hxy_adj⟩ := (Digraph.deleteOutEdges_adj G X x y).mp hxy
      have hy_mod : y ∈ ruleOneModule G X X_A :=
        ruleOneCore_subset_ruleOneModule hX (mem_ruleOneCore_iff.mpr ⟨a, ha, hya⟩)
      refine .head ?_ ih
      rw [Digraph.deleteOutEdges_adj, cutSubgraph_adj, Set.mem_compl_iff, not_not]
      exact ⟨hx_notX, hxy_adj, .inl hy_mod⟩

/-- When `X_A ⊆ X`, `ruleOneModule` for `X_A` in `cutSubgraph G (ruleOneModule G X X_A)ᶜ` coincides
with `ruleOneModule G X X_A`. -/
theorem ruleOneModule_cutSubgraph_eq {G : Digraph V} {X X_A : Set V} (hX : X_A ⊆ X) :
    ruleOneModule (cutSubgraph G (ruleOneModule G X X_A)ᶜ) X X_A = ruleOneModule G X X_A := by
  conv_lhs => rw [ruleOneModule_eq_core_union_parents hX]
  conv_rhs => rw [ruleOneModule_eq_core_union_parents hX]
  rw [ruleOneCore_cutSubgraph_eq hX]
  congr 1; ext u; simp only [mem_dagParents_iff]
  refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  have hv_in := inNeighborSet_cutSubgraph_eq_of_mem_core hX hv
  simpa [Digraph.mem_inNeighborSet_iff] using Set.ext_iff.mp hv_in u

private lemma exists_fwd_isActive_of_reflTransGen_deleteOutEdges {G : Digraph V} {X Z : Set V}
    (hZX : Z ⊆ X) {u v : V} (huv : ReflTransGen (G.deleteOutEdges X).Adj u v) (hvZ : v ∉ Z) :
    ∃ w : Digraph.SignedWalk G u v, w.IsActive Z ∧
      ∀ {m : V} (h : G.Adj m u) (r : Digraph.SignedWalk G m v), w ≠ .consBwd h r := by
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, Digraph.SignedWalk.isActive_nil.mpr hvZ, by rintro _ _ _ ⟨⟩⟩
  | @head a c hac _ ih =>
    obtain ⟨ha_notX, hac_adj⟩ := (Digraph.deleteOutEdges_adj G X a c).mp hac
    have haZ : a ∉ Z := fun hz ↦ ha_notX (hZX hz)
    obtain ⟨f, hf, hnobwd⟩ := ih
    refine ⟨.consFwd hac_adj f, ?_, by rintro _ _ _ ⟨⟩⟩
    cases f with
    | nil =>
      exact Digraph.SignedWalk.isActive_consFwd_nil hac_adj |>.mpr
        ⟨haZ, Digraph.SignedWalk.isActive_nil.mp hf⟩
    | consFwd h₂ rest =>
      exact Digraph.SignedWalk.isActive_consFwd_consFwd hac_adj h₂ rest |>.mpr ⟨haZ, hf⟩
    | consBwd h₂ rest => exact (hnobwd h₂ rest rfl).elim

-- Appendix A.3 (line 1511): inclusion, strict-inclusion witness, and surgical-digraph equality

/-- When `X_A ⊆ X`, every parameter in `ruleOneParams G X X_A` is an $X_A$-associated parameter in
`assocParams G X X_A`. -/
theorem ruleOneParams_subset_assocParams {G : Digraph V} {X X_A : Set V} (hX : X_A ⊆ X) :
    ruleOneParams G X X_A ⊆ assocParams G X X_A := by
  intro θ hθ
  have hθ_core_diff : θ ∈ ruleOneCore G X X_A \ X := by
    rw [← ruleOneParams_eq_ruleOneCore_diff hX]; exact hθ
  rcases hθ_core_diff with ⟨hθ_core, hθ_notX⟩
  obtain ⟨a, ha, hθa⟩ := mem_ruleOneCore_iff.mp hθ_core
  have hθa_G : ReflTransGen G.Adj θ a :=
    ReflTransGen.mono (fun _ _ h ↦ G.deleteOutEdges_le X h) θ a hθa
  have hθ_anc : θ ∈ dagAncestors G X_A := by
    rw [dagAncestors_eq_ancestorSet_diff]
    exact ⟨Digraph.mem_ancestorSet_iff.mpr ⟨a, ha, hθa_G⟩, fun h ↦ hθ_notX (hX h)⟩
  rw [mem_assocParams_iff]; refine ⟨⟨hθ_anc, hθ_notX⟩, ?_⟩; rw [Digraph.isDSeparated_iff, not_not]
  have hZX : obsAncestors G X X_A ⊆ X := fun _ hx ↦ (obsAncestors_subset_diff G X X_A hx).1
  have haZ : a ∉ obsAncestors G X X_A := fun hx ↦ (obsAncestors_subset_diff G X X_A hx).2 ha
  obtain ⟨w, hw, _⟩ := exists_fwd_isActive_of_reflTransGen_deleteOutEdges hZX hθa haZ
  exact ⟨θ, rfl, a, ha, w, hw⟩

/-- When `X_A ⊆ X`, every non-primary observable in `ruleOneObs G X X_A \ X_A` is an
$X_A$-associated observable in `assocObs G X X_A`. -/
theorem ruleOneObs_diff_subset_assocObs {G : Digraph V} {X X_A : Set V} (hX : X_A ⊆ X) :
    ruleOneObs G X X_A \ X_A ⊆ assocObs G X X_A := by
  intro x hx
  have hx_pa : x ∈ dagParents G (ruleOneCore G X X_A) := by
    rw [dagParents_ruleOneCore_eq hX]; exact hx
  obtain ⟨_, v, hv_core, hxv⟩ := mem_dagParents_iff.mp hx_pa
  obtain ⟨a, ha, hva⟩ := mem_ruleOneCore_iff.mp hv_core
  have hva_G : ReflTransGen G.Adj v a :=
    ReflTransGen.mono (fun _ _ h ↦ G.deleteOutEdges_le X h) v a hva
  have hx_obsAnc : x ∈ obsAncestors G X X_A := by
    rw [mem_obsAncestors_iff, dagAncestors_eq_ancestorSet_diff]
    exact ⟨⟨Digraph.mem_ancestorSet_iff.mpr ⟨a, ha, .head hxv hva_G⟩, hx.2⟩,
      (mem_ruleOneObs_iff.mp hx.1).2⟩
  rw [mem_assocObs_iff]; refine ⟨hx_obsAnc, ?_⟩; rw [Digraph.isDSeparated_iff, not_not]
  let Z := obsAncestors G X X_A \ {x}
  have hZX : Z ⊆ X := fun _ hz ↦ (obsAncestors_subset_diff G X X_A hz.1).1
  have haZ : a ∉ Z := fun hz ↦ (obsAncestors_subset_diff G X X_A hz.1).2 ha
  have hxZ : x ∉ Z := fun hz ↦ hz.2 rfl
  obtain ⟨f, hf, hnobwd⟩ := exists_fwd_isActive_of_reflTransGen_deleteOutEdges hZX hva haZ
  refine ⟨x, rfl, a, ha, .consFwd hxv f, ?_⟩
  cases f with
  | nil =>
    exact Digraph.SignedWalk.isActive_consFwd_nil hxv |>.mpr
      ⟨hxZ, Digraph.SignedWalk.isActive_nil.mp hf⟩
  | consFwd h₂ rest =>
    exact Digraph.SignedWalk.isActive_consFwd_consFwd hxv h₂ rest |>.mpr ⟨hxZ, hf⟩
  | consBwd h₂ rest => exact (hnobwd h₂ rest rfl).elim

/-- Concrete 4-vertex acyclic digraph (`Fin 4`, edges `0 → 1`, `2 → 1`, `2 → 3`, `1 → 3`,
`X = {1, 3}`, `X_A = {3}`) in which conditioning on `1 ∈ obsAncestors G X X_A` activates the
collider trail `0 → 1 ← 2 → 3` from `0 ∉ ruleOneParams G X X_A`, yielding the strict inclusion
`ruleOneParams G X X_A ⊂ assocParams G X X_A`. -/
theorem exists_fin_four_ruleOneParams_ssubset_assocParams :
    ∃ (G : Digraph (Fin 4)) (X X_A : Set (Fin 4)),
      G.IsAcyclic ∧ X_A ⊆ X ∧ ruleOneParams G X X_A = {2} ∧
        (0 : Fin 4) ∈ assocParams G X X_A \ ruleOneParams G X X_A ∧
        ruleOneParams G X X_A ⊂ assocParams G X X_A := by
  let G : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3)⟩
  let X : Set (Fin 4) := {1, 3}
  let X_A : Set (Fin 4) := {3}
  have hAX : X_A ⊆ X := fun _ hu ↦ .inr (Set.mem_singleton_iff.mp hu)
  have hacyc : G.IsAcyclic := by
    let f : Fin 4 → ℕ := fun | 0 => 0 | 2 => 1 | 1 => 2 | 3 => 3
    have hstep : ∀ {a b : Fin 4}, G.Adj a b → f a < f b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have hlt : ∀ {a b : Fin 4}, TransGen G.Adj a b → f a < f b := by
      intro a b ht; induction ht with
      | single h => exact hstep h
      | tail _ h ih => exact ih.trans (hstep h)
    exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)
  have h0_not_core : (0 : Fin 4) ∉ ruleOneCore G X X_A := by
    rw [mem_ruleOneCore_iff]; rintro ⟨v, hv, h0v⟩; rw [Set.mem_singleton_iff] at hv; subst hv
    have hpreserve : ∀ {a b : Fin 4},
        ReflTransGen (G.deleteOutEdges X).Adj a b → a = 0 → b = 0 ∨ b = 1 := by
      intro a b hab; induction hab with
      | refl => exact fun h ↦ .inl h
      | @tail c d _ hcd ih =>
        intro ha; obtain ⟨hc_notX, hcd_adj⟩ := (Digraph.deleteOutEdges_adj G X c d).mp hcd
        rcases ih ha with rfl | rfl
        · rcases hcd_adj with ⟨_, rfl⟩ | ⟨h02, _⟩ | ⟨h02, _⟩ | ⟨h01, _⟩
          exacts [.inr rfl, absurd h02 (by decide), absurd h02 (by decide), absurd h01 (by decide)]
        · exact (hc_notX (.inl rfl)).elim
    rcases hpreserve h0v rfl with h | h <;> revert h <;> decide
  have hparams : ruleOneParams G X X_A = {2} := by
    ext u; rw [ruleOneParams_eq_ruleOneCore_diff hAX, Set.mem_sdiff, Set.mem_singleton_iff]
    fin_cases u
    · simp [h0_not_core]
    · simp [X]
    · refine iff_of_true ⟨?_, by simp [X]⟩ rfl; rw [mem_ruleOneCore_iff]
      exact ⟨3, rfl, .single ((Digraph.deleteOutEdges_adj G X 2 3).mpr
        ⟨by simp [X], .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)⟩
    · simp [X]
  have h0_assoc : (0 : Fin 4) ∈ assocParams G X X_A := by
    rw [mem_assocParams_iff]
    have h01 : G.Adj 0 1 := .inl ⟨rfl, rfl⟩
    have h21 : G.Adj 2 1 := .inr (.inl ⟨rfl, rfl⟩)
    have h23 : G.Adj 2 3 := .inr (.inr (.inl ⟨rfl, rfl⟩))
    have h13 : G.Adj 1 3 := .inr (.inr (.inr ⟨rfl, rfl⟩))
    have h0_anc : (0 : Fin 4) ∈ dagAncestors G X_A :=
      mem_dagAncestors_iff.mpr ⟨by simp [X_A], 3, rfl, (TransGen.single h01).tail h13⟩
    have h1_obsAnc : (1 : Fin 4) ∈ obsAncestors G X X_A :=
      mem_obsAncestors_iff.mpr
        ⟨mem_dagAncestors_iff.mpr ⟨by simp [X_A], 3, rfl, .single h13⟩, .inl rfl⟩
    have h0_not_obsAnc : (0 : Fin 4) ∉ obsAncestors G X X_A :=
      fun h ↦ by have h0X := (mem_obsAncestors_iff.mp h).2; simp [X] at h0X
    have h2_not_obsAnc : (2 : Fin 4) ∉ obsAncestors G X X_A :=
      fun h ↦ by have h2X := (mem_obsAncestors_iff.mp h).2; simp [X] at h2X
    have h3_not_obsAnc : (3 : Fin 4) ∉ obsAncestors G X X_A :=
      fun h ↦ (obsAncestors_subset_diff G X X_A h).2 rfl
    refine ⟨⟨h0_anc, by simp [X]⟩, ?_⟩; rw [Digraph.isDSeparated_iff, not_not]
    refine ⟨0, rfl, 3, rfl, .consFwd h01 (.consBwd h21 (.consFwd h23 .nil)), ?_⟩
    rw [Digraph.SignedWalk.isActive_consFwd_consBwd, Digraph.SignedWalk.isActive_consFwd_nil]
    exact ⟨h0_not_obsAnc, G.subset_ancestorSet _ h1_obsAnc, h2_not_obsAnc, h3_not_obsAnc⟩
  have h0_diff : (0 : Fin 4) ∈ assocParams G X X_A \ ruleOneParams G X X_A :=
    ⟨h0_assoc, by simp [hparams]⟩
  exact ⟨G, X, X_A, hacyc, hAX, hparams, h0_diff,
    ruleOneParams_subset_assocParams hAX, fun hsub ↦ h0_diff.2 (hsub h0_diff.1)⟩

@[simp] lemma ruleOneModule_deleteInEdges_diff (G : Digraph V) (X X_A : Set V) :
    ruleOneModule (G.deleteInEdges (X \ X_A)) X X_A = ruleOneModule G X X_A := by
  rw [ruleOneModule_def, ruleOneModule_def, Digraph.deleteInEdges_deleteInEdges, Set.union_self]

@[simp] lemma ruleOneParams_deleteInEdges_diff (G : Digraph V) (X X_A : Set V) :
    ruleOneParams (G.deleteInEdges (X \ X_A)) X X_A = ruleOneParams G X X_A := by
  rw [ruleOneParams_def, ruleOneParams_def, ruleOneModule_deleteInEdges_diff]

@[simp] lemma ruleOneObs_deleteInEdges_diff (G : Digraph V) (X X_A : Set V) :
    ruleOneObs (G.deleteInEdges (X \ X_A)) X X_A = ruleOneObs G X X_A := by
  rw [ruleOneObs_def, ruleOneObs_def, ruleOneModule_deleteInEdges_diff]

/-- When `X_A ⊆ X`, the $X_A$-associated parameter set on the incoming-pruned digraph
`G.deleteInEdges (X \ X_A)` equals `ruleOneParams G X X_A`. -/
theorem assocParams_deleteInEdges_eq_ruleOneParams {G : Digraph V} {X X_A : Set V}
    (hX : X_A ⊆ X) :
    assocParams (G.deleteInEdges (X \ X_A)) X X_A = ruleOneParams G X X_A := by
  refine Set.Subset.antisymm ?_ ?_
  · intro θ hθ; obtain ⟨⟨hθ_anc, hθ_notX⟩, _⟩ := mem_assocParams_iff.mp hθ
    rw [dagAncestors_eq_ancestorSet_diff, ← ruleOneModule_def] at hθ_anc
    exact mem_ruleOneParams_iff.mpr ⟨hθ_anc.1, hθ_notX⟩
  · rw [← ruleOneParams_deleteInEdges_diff G X X_A]; exact ruleOneParams_subset_assocParams hX

/-- When `X_A ⊆ X`, the $X_A$-associated observable set on the incoming-pruned digraph
`G.deleteInEdges (X \ X_A)` equals `ruleOneObs G X X_A \ X_A`. -/
theorem assocObs_deleteInEdges_eq_ruleOneObs_diff {G : Digraph V} {X X_A : Set V}
    (hX : X_A ⊆ X) :
    assocObs (G.deleteInEdges (X \ X_A)) X X_A = ruleOneObs G X X_A \ X_A := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx; obtain ⟨hx_obsAnc, _⟩ := mem_assocObs_iff.mp hx
    obtain ⟨hx_anc, hxX⟩ := mem_obsAncestors_iff.mp hx_obsAnc
    rw [dagAncestors_eq_ancestorSet_diff, ← ruleOneModule_def] at hx_anc
    exact ⟨mem_ruleOneObs_iff.mpr ⟨hx_anc.1, hxX⟩, hx_anc.2⟩
  · rw [← ruleOneObs_deleteInEdges_diff G X X_A]; exact ruleOneObs_diff_subset_assocObs hX

end TheoremOneRuleThreeAndDefOneComparison

end Papers.arxiv_2211_03274
