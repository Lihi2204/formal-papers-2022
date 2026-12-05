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

public import PaperLib.Statistics.Causal.DSeparation

/-!
# Set-Level DAG Operators, Associated Variables, and Rule 1 Module Construction

This module formalizes the foundational graph-theoretic definitions and identities of Sections 2.1,
2.2, and 2.3.1 of Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback
within Modularised Bayesian Inference"* (`arXiv:2211.03274v1`), under standard Lean axioms:

1. **Set-level DAG operators (Section 2.1)**: external parent sets `dagParents` ($\mathrm{pa}(B)$),
   external child sets `dagChildren` ($\mathrm{ch}(B)$), and external ancestor sets `dagAncestors`
   ($\mathrm{an}(B)$), with disjointness and ancestral-closure characterizations.
2. **$X^\ast$-associated parameters and observables (Section 2.2, Definition 1)**: observable
   ancestors `obsAncestors` ($\mathrm{an}^X(X^\ast)$), $X^\ast$-associated parameters `assocParams`
   ($\Theta_{X^\ast}$), $X^\ast$-associated observables `assocObs` ($X_{X^\ast}$), and all
   $X^\ast$-associated variables `assocVars` ($\Psi_{X^\ast}$) via Pearl $d$-separation
   (Appendix D), together with the graphical self-containment predicates
   `IsSelfContainedDAGModule` and `IsMinimallySelfContainedDAGModule` of Definition 2.
3. **Rule 1 module construction (Section 2.3.1)**: the Rule 1 module `ruleOneModule`
   ($\Psi_A$), observable slice `ruleOneObs` ($X_A$), parameter slice `ruleOneParams` ($\Theta_A$),
   and parameter-path core `ruleOneCore`, together with the explicit two-case directed-path
   equivalence `mem_ruleOneModule_iff_ruleOne_cases`, core decomposition
   $\Psi_A = (\Theta_A \cup X_A^\ast) \cup \mathrm{pa}(\Theta_A \cup X_A^\ast)$ with
   $\mathrm{pa}(\Theta_A \cup X_A^\ast) = X_A \setminus X_A^\ast$, and binary/indexed union
   additivity.

## Main declarations

- `Papers.arxiv_2211_03274.dagParents`, `Papers.arxiv_2211_03274.dagChildren`,
  `Papers.arxiv_2211_03274.dagAncestors`
- `Papers.arxiv_2211_03274.obsAncestors`, `Papers.arxiv_2211_03274.assocParams`,
  `Papers.arxiv_2211_03274.assocObs`, `Papers.arxiv_2211_03274.assocVars`
- `Papers.arxiv_2211_03274.IsSelfContainedDAGModule`,
  `Papers.arxiv_2211_03274.IsMinimallySelfContainedDAGModule`
- `Papers.arxiv_2211_03274.ruleOneModule`, `Papers.arxiv_2211_03274.ruleOneObs`,
  `Papers.arxiv_2211_03274.ruleOneParams`, `Papers.arxiv_2211_03274.ruleOneCore`,
  `Papers.arxiv_2211_03274.mem_ruleOneModule_iff_ruleOne_cases`,
  `Papers.arxiv_2211_03274.ruleOneModule_eq_core_union_parents`,
  `Papers.arxiv_2211_03274.dagParents_params_union_obs_eq`,
  `Papers.arxiv_2211_03274.ruleOneCore_subset_of_isSelfContainedDAGModule`,
  `Papers.arxiv_2211_03274.ruleOneModule_subset_of_isSelfContainedDAGModule`,
  `Papers.arxiv_2211_03274.ruleOneModule_union`,
  `Papers.arxiv_2211_03274.ruleOneModule_iUnion`

## Source correspondence

- `\label{E8}` (Section 2.1): `dagParents`, `dagChildren`, `dagAncestors`.
- Section 2.2, Definition 1 & Appendix D: `obsAncestors`, `assocParams`,
  `assocObs`, `assocVars`.
- `\label{DE1}` (Section 2.2, Definition 2, graphical self-containment & minimality):
  `IsSelfContainedDAGModule`, `IsMinimallySelfContainedDAGModule`,
  `ruleOneCore_subset_of_isSelfContainedDAGModule`,
  `ruleOneModule_subset_of_isSelfContainedDAGModule`.
- `\label{Ar1}` (Section 2.3.1, Rule 1): `ruleOneModule`, `ruleOneObs`, `ruleOneParams`,
  `ruleOneCore`, `mem_ruleOneModule_iff_ruleOne_cases`, `ruleOneModule_eq_core_union_parents`,
  `dagParents_ruleOneCore_eq`, `dagParents_params_union_obs_eq`, `ruleOneCore_union`,
  `ruleOneParams_union`, `ruleOneModule_union`, `ruleOneObs_union`, `ruleOneModule_iUnion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Relation

-- Section 2.1: set-level DAG operators
section DagSetOperators
variable {V : Type*}

/-- The external parent set $\mathrm{pa}(B) = \{a \in \Psi \setminus B \mid \exists b \in B,
a \to b\}$ of a vertex subset `B` in a digraph `G`. -/
def dagParents (G : Digraph V) (B : Set V) : Set V :=
  {a | a ∉ B ∧ ∃ b ∈ B, G.Adj a b}

lemma dagParents_def (G : Digraph V) (B : Set V) :
    dagParents G B = {a | a ∉ B ∧ ∃ b ∈ B, G.Adj a b} := rfl

@[simp, grind =] lemma mem_dagParents_iff {G : Digraph V} {B : Set V} {a : V} :
    a ∈ dagParents G B ↔ a ∉ B ∧ ∃ b ∈ B, G.Adj a b := .rfl

/-- Any vertex set `B` is disjoint from its external parent set `dagParents G B`. -/
theorem disjoint_dagParents (G : Digraph V) (B : Set V) :
    Disjoint B (dagParents G B) :=
  Set.disjoint_left.mpr fun _ ha hpa ↦ hpa.1 ha

/-- No element of `B` belongs to `dagParents G B`. -/
theorem notMem_dagParents_of_mem {G : Digraph V} {B : Set V} {a : V} (ha : a ∈ B) :
    a ∉ dagParents G B :=
  fun hpa ↦ hpa.1 ha

@[simp] lemma dagParents_empty (G : Digraph V) : dagParents G ∅ = ∅ := by
  ext; simp

/-- In a loopless digraph `G`, `dagParents G {v}` equals `G.inNeighborSet v`. -/
theorem dagParents_singleton {G : Digraph V} (hloop : G.IsLoopless) (v : V) :
    dagParents G {v} = G.inNeighborSet v := by
  ext a
  simp only [mem_dagParents_iff, Set.mem_singleton_iff, exists_eq_left,
    Digraph.mem_inNeighborSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hloop.ne_of_adj h, h⟩⟩

/-- Subadditivity of `dagParents` over binary unions up to exclusion of `B₁ ∪ B₂`. -/
theorem dagParents_union_subset (G : Digraph V) (B₁ B₂ : Set V) :
    dagParents G (B₁ ∪ B₂) ⊆ (dagParents G B₁ ∪ dagParents G B₂) \ (B₁ ∪ B₂) := by
  rintro a ⟨ha_not, b, hb | hb, hab⟩
  · exact ⟨.inl ⟨fun ha₁ ↦ ha_not (.inl ha₁), b, hb, hab⟩, ha_not⟩
  · exact ⟨.inr ⟨fun ha₂ ↦ ha_not (.inr ha₂), b, hb, hab⟩, ha_not⟩

/-- The external child set $\mathrm{ch}(B) = \{a \in \Psi \setminus B \mid \exists b \in B,
b \to a\}$ of a vertex subset `B` in a digraph `G`. -/
def dagChildren (G : Digraph V) (B : Set V) : Set V :=
  {a | a ∉ B ∧ ∃ b ∈ B, G.Adj b a}

lemma dagChildren_def (G : Digraph V) (B : Set V) :
    dagChildren G B = {a | a ∉ B ∧ ∃ b ∈ B, G.Adj b a} := rfl

@[simp, grind =] lemma mem_dagChildren_iff {G : Digraph V} {B : Set V} {a : V} :
    a ∈ dagChildren G B ↔ a ∉ B ∧ ∃ b ∈ B, G.Adj b a := .rfl

/-- Any vertex set `B` is disjoint from its external child set `dagChildren G B`. -/
theorem disjoint_dagChildren (G : Digraph V) (B : Set V) :
    Disjoint B (dagChildren G B) :=
  Set.disjoint_left.mpr fun _ ha hch ↦ hch.1 ha

/-- No element of `B` belongs to `dagChildren G B`. -/
theorem notMem_dagChildren_of_mem {G : Digraph V} {B : Set V} {a : V} (ha : a ∈ B) :
    a ∉ dagChildren G B :=
  fun hch ↦ hch.1 ha

@[simp] lemma dagChildren_empty (G : Digraph V) : dagChildren G ∅ = ∅ := by
  ext; simp

/-- `dagChildren G B = ∅` if and only if `B` is forward closed under `G.Adj`. -/
theorem dagChildren_eq_empty_iff {G : Digraph V} {B : Set V} :
    dagChildren G B = ∅ ↔ ∀ ⦃u v : V⦄, u ∈ B → G.Adj u v → v ∈ B := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h u v hu huv ↦ by_contra fun hv ↦ h v ⟨hv, u, hu, huv⟩,
    fun h v ⟨hv, u, hu, huv⟩ ↦ hv (h hu huv)⟩

/-- The complement `Bᶜ` is `G`-ancestral if and only if `dagChildren G B = ∅`. -/
theorem isAncestralSet_compl_iff_dagChildren_eq_empty {G : Digraph V} {B : Set V} :
    G.IsAncestralSet Bᶜ ↔ dagChildren G B = ∅ := by
  rw [Digraph.isAncestralSet_iff, dagChildren_eq_empty_iff]
  refine ⟨fun h u v hu huv ↦ by_contra fun hv ↦ h huv hv hu,
    fun h u v huv hv hu ↦ hv (h hu huv)⟩

/-- The external ancestor set $\mathrm{an}(B) = \{a \in \Psi \setminus B \mid \exists b \in B,
a \rightsquigarrow b\}$ of a vertex subset `B` in a digraph `G`. -/
def dagAncestors (G : Digraph V) (B : Set V) : Set V :=
  {a | a ∉ B ∧ ∃ b ∈ B, TransGen G.Adj a b}

lemma dagAncestors_def (G : Digraph V) (B : Set V) :
    dagAncestors G B = {a | a ∉ B ∧ ∃ b ∈ B, TransGen G.Adj a b} := rfl

@[simp, grind =] lemma mem_dagAncestors_iff {G : Digraph V} {B : Set V} {a : V} :
    a ∈ dagAncestors G B ↔ a ∉ B ∧ ∃ b ∈ B, TransGen G.Adj a b := .rfl

/-- Any vertex set `B` is disjoint from its external ancestor set `dagAncestors G B`. -/
theorem disjoint_dagAncestors (G : Digraph V) (B : Set V) :
    Disjoint B (dagAncestors G B) :=
  Set.disjoint_left.mpr fun _ ha han ↦ han.1 ha

/-- `dagAncestors G B` equals `G.ancestorSet B \ B`. -/
theorem dagAncestors_eq_ancestorSet_diff (G : Digraph V) (B : Set V) :
    dagAncestors G B = G.ancestorSet B \ B := by
  ext a
  simp only [mem_dagAncestors_iff, Set.mem_sdiff, Digraph.mem_ancestorSet_iff, and_comm]
  refine and_congr_right fun ha_not ↦ ⟨fun ⟨b, hb, hab⟩ ↦ ⟨b, hb, hab.to_reflTransGen⟩, ?_⟩
  rintro ⟨b, hb, hab⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
  · exact (ha_not hb).elim
  · exact ⟨b, hb, hab'⟩

/-- Every external parent of `B` is an external ancestor of `B`. -/
theorem dagParents_subset_dagAncestors (G : Digraph V) (B : Set V) :
    dagParents G B ⊆ dagAncestors G B :=
  fun _ ⟨ha, b, hb, hab⟩ ↦ ⟨ha, b, hb, .single hab⟩

end DagSetOperators

-- Section 2.2, Definitions 1 & 2 and Appendix D
section AssociatedVariables
variable {V : Type*}

/-- Observable ancestors $\mathrm{an}^X(X^\ast) = \mathrm{an}(X^\ast) \cap X$ of a vertex subset
`X_star` with respect to an observable set `X`. -/
def obsAncestors (G : Digraph V) (X X_star : Set V) : Set V :=
  dagAncestors G X_star ∩ X

lemma obsAncestors_def (G : Digraph V) (X X_star : Set V) :
    obsAncestors G X X_star = dagAncestors G X_star ∩ X := rfl

@[simp, grind =] lemma mem_obsAncestors_iff {G : Digraph V} {X X_star : Set V} {x : V} :
    x ∈ obsAncestors G X X_star ↔ x ∈ dagAncestors G X_star ∧ x ∈ X := .rfl

/-- $X^\ast$-associated parameters
$\Theta_{X^\ast} = \{\theta \in \mathrm{an}(X^\ast) \cap X^\mathsf{c} \mid
\theta \not\perp\!\!\!\perp X^\ast \mid \mathrm{an}^X(X^\ast)\}$. -/
def assocParams (G : Digraph V) (X X_star : Set V) : Set V :=
  {θ | θ ∈ dagAncestors G X_star ∩ Xᶜ ∧ ¬ G.IsDSeparated {θ} X_star (obsAncestors G X X_star)}

lemma assocParams_def (G : Digraph V) (X X_star : Set V) :
    assocParams G X X_star =
      {θ | θ ∈ dagAncestors G X_star ∩ Xᶜ ∧
        ¬ G.IsDSeparated {θ} X_star (obsAncestors G X X_star)} := rfl

@[simp, grind =] lemma mem_assocParams_iff {G : Digraph V} {X X_star : Set V} {θ : V} :
    θ ∈ assocParams G X X_star ↔
      (θ ∈ dagAncestors G X_star ∧ θ ∉ X) ∧
        ¬ G.IsDSeparated {θ} X_star (obsAncestors G X X_star) := .rfl

/-- $X^\ast$-associated observables $X_{X^\ast} = \{x \in \mathrm{an}^X(X^\ast) \mid
x \not\perp\!\!\!\perp X^\ast \mid \mathrm{an}^X(X^\ast) \setminus \{x\}\}$. -/
def assocObs (G : Digraph V) (X X_star : Set V) : Set V :=
  {x | x ∈ obsAncestors G X X_star ∧ ¬ G.IsDSeparated {x} X_star (obsAncestors G X X_star \ {x})}

lemma assocObs_def (G : Digraph V) (X X_star : Set V) :
    assocObs G X X_star =
      {x | x ∈ obsAncestors G X X_star ∧
        ¬ G.IsDSeparated {x} X_star (obsAncestors G X X_star \ {x})} := rfl

@[simp, grind =] lemma mem_assocObs_iff {G : Digraph V} {X X_star : Set V} {x : V} :
    x ∈ assocObs G X X_star ↔
      x ∈ obsAncestors G X X_star ∧
        ¬ G.IsDSeparated {x} X_star (obsAncestors G X X_star \ {x}) := .rfl

/-- All $X^\ast$-associated variables $\Psi_{X^\ast} = X_{X^\ast} \cup \Theta_{X^\ast}$. -/
def assocVars (G : Digraph V) (X X_star : Set V) : Set V :=
  assocObs G X X_star ∪ assocParams G X X_star

lemma assocVars_def (G : Digraph V) (X X_star : Set V) :
    assocVars G X X_star = assocObs G X X_star ∪ assocParams G X X_star := rfl

@[simp, grind =] lemma mem_assocVars_iff {G : Digraph V} {X X_star : Set V} {v : V} :
    v ∈ assocVars G X X_star ↔ v ∈ assocObs G X X_star ∨ v ∈ assocParams G X X_star := .rfl

/-- Observable ancestors of `X_star` belong to `X \ X_star`. -/
theorem obsAncestors_subset_diff (G : Digraph V) (X X_star : Set V) :
    obsAncestors G X X_star ⊆ X \ X_star :=
  fun _ ⟨⟨hnot, _⟩, hxX⟩ ↦ ⟨hxX, hnot⟩

/-- $X^\ast$-associated parameters lie in the parameter set `Xᶜ`. -/
theorem assocParams_subset_compl (G : Digraph V) (X X_star : Set V) :
    assocParams G X X_star ⊆ Xᶜ :=
  fun _ h ↦ h.1.2

/-- $X^\ast$-associated observables form a subset of `obsAncestors G X X_star`. -/
theorem assocObs_subset_obsAncestors (G : Digraph V) (X X_star : Set V) :
    assocObs G X X_star ⊆ obsAncestors G X X_star :=
  fun _ h ↦ h.1

/-- `assocObs` and `assocParams` are disjoint. -/
theorem disjoint_assocObs_assocParams (G : Digraph V) (X X_star : Set V) :
    Disjoint (assocObs G X X_star) (assocParams G X X_star) :=
  Set.disjoint_left.mpr fun _ hx hθ ↦ hθ.1.2 hx.1.2

/-- A variable subset `Ψ_mod` forms a self-contained Bayesian module for primary observables
`X_star` in a digraph `G` with observable set `X` if `X_star ⊆ X` and there exists a generative
observable subset `X_gen` with `X_star ⊆ X_gen ⊆ Ψ_mod ∩ X` such that the external parents of
`(Ψ_mod ∩ Xᶜ) ∪ X_gen` equal the remaining module observables `(Ψ_mod ∩ X) \ X_gen`. -/
def IsSelfContainedDAGModule (G : Digraph V) (X X_star Ψ_mod : Set V) : Prop :=
  X_star ⊆ X ∧ ∃ X_gen, X_star ⊆ X_gen ∧ X_gen ⊆ Ψ_mod ∩ X ∧
    dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) = (Ψ_mod ∩ X) \ X_gen

lemma isSelfContainedDAGModule_def (G : Digraph V) (X X_star Ψ_mod : Set V) :
    IsSelfContainedDAGModule G X X_star Ψ_mod =
      (X_star ⊆ X ∧ ∃ X_gen, X_star ⊆ X_gen ∧ X_gen ⊆ Ψ_mod ∩ X ∧
        dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) = (Ψ_mod ∩ X) \ X_gen) := rfl

@[simp, grind =] lemma isSelfContainedDAGModule_iff
    {G : Digraph V} {X X_star Ψ_mod : Set V} :
    IsSelfContainedDAGModule G X X_star Ψ_mod ↔
      X_star ⊆ X ∧ ∃ X_gen, X_star ⊆ X_gen ∧ X_gen ⊆ Ψ_mod ∩ X ∧
        dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) = (Ψ_mod ∩ X) \ X_gen := .rfl

/-- A variable subset `Ψ_mod` forms a minimally self-contained Bayesian module for primary
observables `X_star` in a digraph `G` with observable set `X` if it is self-contained for `X_star`
and contained in every self-contained module for `X_star`. -/
def IsMinimallySelfContainedDAGModule (G : Digraph V) (X X_star Ψ_mod : Set V) : Prop :=
  IsSelfContainedDAGModule G X X_star Ψ_mod ∧
    ∀ Ψ', IsSelfContainedDAGModule G X X_star Ψ' → Ψ_mod ⊆ Ψ'

lemma isMinimallySelfContainedDAGModule_def (G : Digraph V) (X X_star Ψ_mod : Set V) :
    IsMinimallySelfContainedDAGModule G X X_star Ψ_mod =
      (IsSelfContainedDAGModule G X X_star Ψ_mod ∧
        ∀ Ψ', IsSelfContainedDAGModule G X X_star Ψ' → Ψ_mod ⊆ Ψ') := rfl

@[simp, grind =] lemma isMinimallySelfContainedDAGModule_iff
    {G : Digraph V} {X X_star Ψ_mod : Set V} :
    IsMinimallySelfContainedDAGModule G X X_star Ψ_mod ↔
      IsSelfContainedDAGModule G X X_star Ψ_mod ∧
        ∀ Ψ', IsSelfContainedDAGModule G X X_star Ψ' → Ψ_mod ⊆ Ψ' := .rfl

/-- Every minimally self-contained DAG module is a self-contained DAG module. -/
theorem IsMinimallySelfContainedDAGModule.isSelfContainedDAGModule
    {G : Digraph V} {X X_star Ψ_mod : Set V}
    (h : IsMinimallySelfContainedDAGModule G X X_star Ψ_mod) :
    IsSelfContainedDAGModule G X X_star Ψ_mod :=
  h.1

end AssociatedVariables

-- Section 2.3.1, Rule 1: incoming-pruned module construction
section RuleOneConstruction
variable {V : Type*}

/-- The module $\Psi_A$ of an observable target subset `X_star` in a digraph `G` with observable
set `X`, consisting of all vertices reaching `X_star` via directed paths that never enter
`X \ X_star` after their starting vertex: `(G.deleteInEdges (X \ X_star)).ancestorSet X_star`. -/
def ruleOneModule (G : Digraph V) (X X_star : Set V) : Set V :=
  (G.deleteInEdges (X \ X_star)).ancestorSet X_star

lemma ruleOneModule_def (G : Digraph V) (X X_star : Set V) :
    ruleOneModule G X X_star = (G.deleteInEdges (X \ X_star)).ancestorSet X_star := rfl

@[simp, grind =] lemma mem_ruleOneModule_iff {G : Digraph V} {X X_star : Set V} {u : V} :
    u ∈ ruleOneModule G X X_star ↔
      ∃ v ∈ X_star, ReflTransGen (G.deleteInEdges (X \ X_star)).Adj u v := .rfl

/-- The observable component $X_A = \Psi_A \cap X$ of `ruleOneModule G X X_star`. -/
def ruleOneObs (G : Digraph V) (X X_star : Set V) : Set V :=
  ruleOneModule G X X_star ∩ X

lemma ruleOneObs_def (G : Digraph V) (X X_star : Set V) :
    ruleOneObs G X X_star = ruleOneModule G X X_star ∩ X := rfl

@[simp, grind =] lemma mem_ruleOneObs_iff {G : Digraph V} {X X_star : Set V} {u : V} :
    u ∈ ruleOneObs G X X_star ↔ u ∈ ruleOneModule G X X_star ∧ u ∈ X := .rfl

/-- The parameter component $\Theta_A = \Psi_A \cap X^\mathsf{c}$ of `ruleOneModule G X X_star`. -/
def ruleOneParams (G : Digraph V) (X X_star : Set V) : Set V :=
  ruleOneModule G X X_star ∩ Xᶜ

lemma ruleOneParams_def (G : Digraph V) (X X_star : Set V) :
    ruleOneParams G X X_star = ruleOneModule G X X_star ∩ Xᶜ := rfl

@[simp, grind =] lemma mem_ruleOneParams_iff {G : Digraph V} {X X_star : Set V} {u : V} :
    u ∈ ruleOneParams G X X_star ↔ u ∈ ruleOneModule G X X_star ∧ u ∉ X := .rfl

/-- The parameter-path core `(G.deleteOutEdges X).ancestorSet X_star` of
`ruleOneModule G X X_star`, consisting of `X_star` together with all vertices reaching `X_star` via
directed paths whose non-leaf vertices lie strictly in the parameter set `Xᶜ`. -/
def ruleOneCore (G : Digraph V) (X X_star : Set V) : Set V :=
  (G.deleteOutEdges X).ancestorSet X_star

lemma ruleOneCore_def (G : Digraph V) (X X_star : Set V) :
    ruleOneCore G X X_star = (G.deleteOutEdges X).ancestorSet X_star := rfl

@[simp, grind =] lemma mem_ruleOneCore_iff {G : Digraph V} {X X_star : Set V} {u : V} :
    u ∈ ruleOneCore G X X_star ↔
      ∃ v ∈ X_star, ReflTransGen (G.deleteOutEdges X).Adj u v := .rfl

/-- The primary observable set `X_star` is contained in `ruleOneModule G X X_star`. -/
theorem subset_ruleOneModule (G : Digraph V) (X X_star : Set V) :
    X_star ⊆ ruleOneModule G X X_star :=
  (G.deleteInEdges (X \ X_star)).subset_ancestorSet X_star

/-- When `X_star ⊆ X`, `X_star` is contained in `ruleOneObs G X X_star`. -/
theorem subset_ruleOneObs {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    X_star ⊆ ruleOneObs G X X_star :=
  Set.subset_inter (subset_ruleOneModule G X X_star) hX

/-- The observable and parameter slices partition `ruleOneModule G X X_star`. -/
theorem ruleOneObs_union_ruleOneParams (G : Digraph V) (X X_star : Set V) :
    ruleOneObs G X X_star ∪ ruleOneParams G X X_star = ruleOneModule G X X_star :=
  Set.inter_union_compl (ruleOneModule G X X_star) X

/-- `ruleOneObs` and `ruleOneParams` are disjoint. -/
theorem disjoint_ruleOneObs_ruleOneParams (G : Digraph V) (X X_star : Set V) :
    Disjoint (ruleOneObs G X X_star) (ruleOneParams G X X_star) :=
  Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right

/-- **Two-case directed-path characterization of `ruleOneModule`**: a vertex `u` belongs to
`ruleOneModule G X X_star` if and only if either `u` reaches `X_star` along a directed path
involving no vertex of `X \ X_star` (`u ∈ (G.deleteOutEdges (X \ X_star)).ancestorSet X_star`, with
leaf in `X_star`), or `u ∈ X \ X_star` is the first observable outside `X_star` encountered
backward along a directed path to `X_star` (`∃ w ∉ X \ X_star, G.Adj u w ∧ w` reaches `X_star`
avoiding `X \ X_star`). -/
theorem mem_ruleOneModule_iff_ruleOne_cases {G : Digraph V} {X X_star : Set V} {u : V} :
    u ∈ ruleOneModule G X X_star ↔
      (u ∉ X \ X_star ∧ ∃ a ∈ X_star, ReflTransGen (G.deleteOutEdges (X \ X_star)).Adj u a) ∨
      (u ∈ X \ X_star ∧ ∃ w, w ∉ X \ X_star ∧ G.Adj u w ∧
        ∃ a ∈ X_star, ReflTransGen (G.deleteOutEdges (X \ X_star)).Adj w a) := by
  classical
  constructor
  · rintro ⟨a, ha, hua⟩
    have ha_not : a ∉ X \ X_star := fun h ↦ h.2 ha
    have hconv : ∀ {x : V}, ReflTransGen (G.deleteInEdges (X \ X_star)).Adj x a →
        (x ∉ X \ X_star → ReflTransGen (G.deleteOutEdges (X \ X_star)).Adj x a) ∧
        (x ∈ X \ X_star → ∃ w, w ∉ X \ X_star ∧ G.Adj x w ∧
          ReflTransGen (G.deleteOutEdges (X \ X_star)).Adj w a) := by
      intro x hxa
      induction hxa using ReflTransGen.head_induction_on with
      | refl => exact ⟨fun _ ↦ .refl, fun h ↦ (ha_not h).elim⟩
      | @head x y hxy _ ih =>
        exact ⟨fun hx ↦ .head ⟨hx, hxy.2⟩ (ih.1 hxy.1),
          fun _ ↦ ⟨y, hxy.1, hxy.2, ih.1 hxy.1⟩⟩
    by_cases hu : u ∈ X \ X_star
    · obtain ⟨w, hw, huw, hwa⟩ := (hconv hua).2 hu
      exact .inr ⟨hu, w, hw, huw, a, ha, hwa⟩
    · exact .inl ⟨hu, a, ha, (hconv hua).1 hu⟩
  · have hback : ∀ {x a : V}, a ∈ X_star →
        ReflTransGen (G.deleteOutEdges (X \ X_star)).Adj x a →
        ReflTransGen (G.deleteInEdges (X \ X_star)).Adj x a := by
      intro x a ha hxa
      induction hxa using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head x y hxy hya ih =>
        have hy_not : y ∉ X \ X_star := by
          cases hya using ReflTransGen.head_induction_on with
          | refl => exact fun h ↦ h.2 ha
          | head hstep _ => exact hstep.1
        exact .head ⟨hy_not, hxy.2⟩ ih
    rintro (⟨_, a, ha, hua⟩ | ⟨_, w, hw, huw, a, ha, hwa⟩)
    · exact ⟨a, ha, hback ha hua⟩
    · exact ⟨a, ha, .head ⟨hw, huw⟩ (hback ha hwa)⟩

/-- When `X_star ⊆ X`, `ruleOneCore G X X_star ∩ X = X_star`. -/
theorem ruleOneCore_inter_eq {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    ruleOneCore G X X_star ∩ X = X_star := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter ((G.deleteOutEdges X).subset_ancestorSet _) hX)
  rintro u ⟨⟨v, hv, huv⟩, huX⟩
  cases huv using ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ => exact (hstep.1 huX).elim

private lemma notMem_diff_of_mem_ruleOneCore {G : Digraph V} {X X_star : Set V}
    (hX : X_star ⊆ X) {v : V} (hv : v ∈ ruleOneCore G X X_star) : v ∉ X \ X_star := by
  rintro ⟨hvX, hv_not⟩
  have hv_inter : v ∈ ruleOneCore G X X_star ∩ X := ⟨hv, hvX⟩
  rw [ruleOneCore_inter_eq hX] at hv_inter
  exact hv_not hv_inter

/-- When `X_star ⊆ X`, `ruleOneCore G X X_star ⊆ ruleOneModule G X X_star`. -/
theorem ruleOneCore_subset_ruleOneModule {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    ruleOneCore G X X_star ⊆ ruleOneModule G X X_star := by
  rintro u ⟨a, ha, hua⟩
  refine ⟨a, ha, ?_⟩
  induction hua using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hya ih =>
    exact .head ⟨notMem_diff_of_mem_ruleOneCore hX ⟨a, ha, hya⟩, hxy.2⟩ ih

/-- Backward closure of `ruleOneCore G X X_star` along arcs from parameter nodes `u ∉ X`. -/
theorem mem_ruleOneCore_of_adj_mem_ruleOneCore {G : Digraph V} {X X_star : Set V}
    {u v : V} (hu : u ∉ X) (huv : G.Adj u v) (hv : v ∈ ruleOneCore G X X_star) :
    u ∈ ruleOneCore G X X_star := by
  obtain ⟨a, ha, hva⟩ := hv
  exact ⟨a, ha, .head ⟨hu, huv⟩ hva⟩

/-- Any in-neighbor `u` of `v ∈ ruleOneCore G X X_star` belongs to `ruleOneModule G X X_star`. -/
theorem mem_ruleOneModule_of_adj_mem_ruleOneCore {G : Digraph V} {X X_star : Set V}
    (hX : X_star ⊆ X) {u v : V} (huv : G.Adj u v) (hv : v ∈ ruleOneCore G X X_star) :
    u ∈ ruleOneModule G X X_star := by
  obtain ⟨a, ha, hva⟩ := ruleOneCore_subset_ruleOneModule hX hv
  exact ⟨a, ha, .head ⟨notMem_diff_of_mem_ruleOneCore hX hv, huv⟩ hva⟩

private lemma mem_ruleOneCore_or_exists_adj_of_mem_ruleOneModule {G : Digraph V} {X X_star : Set V}
    {u : V} (hu : u ∈ ruleOneModule G X X_star) :
    u ∈ ruleOneCore G X X_star ∨
      (u ∈ X \ X_star ∧ ∃ v ∈ ruleOneCore G X X_star, G.Adj u v) := by
  classical
  obtain ⟨a, ha, hua⟩ := hu
  induction hua using ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨a, ha, .refl⟩
  | @head x y hxy _ ih =>
    rcases ih with hy_core | ⟨hy_diff, _⟩
    · by_cases hxX : x ∈ X
      · by_cases hx_star : x ∈ X_star
        · exact .inl ⟨x, hx_star, .refl⟩
        · exact .inr ⟨⟨hxX, hx_star⟩, y, hy_core, hxy.2⟩
      · exact .inl (mem_ruleOneCore_of_adj_mem_ruleOneCore hxX hxy.2 hy_core)
    · exact (hxy.1 hy_diff).elim

/-- `ruleOneParams G X X_star` coincides with `ruleOneCore G X X_star \ X`. -/
theorem ruleOneParams_eq_ruleOneCore_diff {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    ruleOneParams G X X_star = ruleOneCore G X X_star \ X := by
  ext u
  simp only [mem_ruleOneParams_iff, Set.mem_sdiff]
  refine ⟨fun ⟨hu_mod, hu_notX⟩ ↦ ⟨?_, hu_notX⟩,
    fun ⟨hu_core, hu_notX⟩ ↦ ⟨ruleOneCore_subset_ruleOneModule hX hu_core, hu_notX⟩⟩
  rcases mem_ruleOneCore_or_exists_adj_of_mem_ruleOneModule hu_mod with hu_core | ⟨⟨huX, _⟩, _⟩
  · exact hu_core
  · exact (hu_notX huX).elim

/-- When `X_star ⊆ X`, `ruleOneCore G X X_star = ruleOneParams G X X_star ∪ X_star`. -/
theorem ruleOneCore_eq_params_union {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    ruleOneCore G X X_star = ruleOneParams G X X_star ∪ X_star := by
  calc ruleOneCore G X X_star
      = ruleOneCore G X X_star \ X ∪ ruleOneCore G X X_star ∩ X :=
        (Set.sdiff_union_inter _ _).symm
    _ = ruleOneParams G X X_star ∪ X_star := by
        rw [ruleOneParams_eq_ruleOneCore_diff hX, ruleOneCore_inter_eq hX]

/-- **Core decomposition of `ruleOneModule`**: when `X_star ⊆ X`, `ruleOneModule G X X_star` is the
union of `ruleOneCore G X X_star` and `dagParents G (ruleOneCore G X X_star)`. -/
theorem ruleOneModule_eq_core_union_parents {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    ruleOneModule G X X_star =
      ruleOneCore G X X_star ∪ dagParents G (ruleOneCore G X X_star) := by
  ext u
  simp only [Set.mem_union, mem_dagParents_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rcases mem_ruleOneCore_or_exists_adj_of_mem_ruleOneModule hu with hu_core | ⟨hu_diff, v, hv, h⟩
    · exact .inl hu_core
    · exact .inr ⟨fun hu_core ↦ notMem_diff_of_mem_ruleOneCore hX hu_core hu_diff, v, hv, h⟩
  · rintro (hu_core | ⟨_, v, hv, huv⟩)
    · exact ruleOneCore_subset_ruleOneModule hX hu_core
    · exact mem_ruleOneModule_of_adj_mem_ruleOneCore hX huv hv

/-- The external parents of `ruleOneCore G X X_star` equal `ruleOneObs G X X_star \ X_star`. -/
theorem dagParents_ruleOneCore_eq {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    dagParents G (ruleOneCore G X X_star) = ruleOneObs G X X_star \ X_star := by
  ext u
  simp only [mem_dagParents_iff, Set.mem_sdiff, mem_ruleOneObs_iff]
  constructor
  · rintro ⟨hu_not_core, v, hv, huv⟩
    have hu_mod : u ∈ ruleOneModule G X X_star :=
      mem_ruleOneModule_of_adj_mem_ruleOneCore hX huv hv
    have huX : u ∈ X := by_contra fun hu_notX ↦
      hu_not_core (mem_ruleOneCore_of_adj_mem_ruleOneCore hu_notX huv hv)
    have hu_not_star : u ∉ X_star := fun hu_star ↦
      hu_not_core ((G.deleteOutEdges X).subset_ancestorSet X_star hu_star)
    exact ⟨⟨hu_mod, huX⟩, hu_not_star⟩
  · rintro ⟨⟨hu_mod, huX⟩, hu_not_star⟩
    have hu_not_core : u ∉ ruleOneCore G X X_star :=
      fun hu_core ↦ notMem_diff_of_mem_ruleOneCore hX hu_core ⟨huX, hu_not_star⟩
    have hu_union : u ∈ ruleOneCore G X X_star ∪ dagParents G (ruleOneCore G X X_star) := by
      rw [← ruleOneModule_eq_core_union_parents hX]; exact hu_mod
    rcases hu_union with hu_core | hu_pa
    · exact (hu_not_core hu_core).elim
    · exact hu_pa

/-- When `X_star ⊆ X`, the external parents of `ruleOneParams G X X_star ∪ X_star` equal
`ruleOneObs G X X_star \ X_star`. -/
theorem dagParents_params_union_obs_eq {G : Digraph V} {X X_star : Set V} (hX : X_star ⊆ X) :
    dagParents G (ruleOneParams G X X_star ∪ X_star) = ruleOneObs G X X_star \ X_star := by
  rw [← ruleOneCore_eq_params_union hX, dagParents_ruleOneCore_eq hX]

/-- For any generative observable subset `X_gen` with `X_star ⊆ X_gen ⊆ Ψ_mod ∩ X` satisfying
`dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) = (Ψ_mod ∩ X) \ X_gen`, the parameter-path core
`ruleOneCore G X X_star` lies in `(Ψ_mod ∩ Xᶜ) ∪ X_gen` and `ruleOneParams G X X_star` lies in
`Ψ_mod ∩ Xᶜ`. -/
theorem ruleOneCore_subset_of_isSelfContainedDAGModule {G : Digraph V}
    {X X_star X_gen Ψ_mod : Set V} (hstar : X_star ⊆ X_gen) (hgen : X_gen ⊆ Ψ_mod ∩ X)
    (hpa : dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) = (Ψ_mod ∩ X) \ X_gen) :
    ruleOneCore G X X_star ⊆ (Ψ_mod ∩ Xᶜ) ∪ X_gen ∧
      ruleOneParams G X X_star ⊆ Ψ_mod ∩ Xᶜ := by
  have hcore : ruleOneCore G X X_star ⊆ (Ψ_mod ∩ Xᶜ) ∪ X_gen := by
    rintro u ⟨a, ha, hua⟩
    induction hua using ReflTransGen.head_induction_on with
    | refl => exact .inr (hstar ha)
    | @head x y hxy _ ih =>
      by_contra hx
      have hx_pa : x ∈ (Ψ_mod ∩ X) \ X_gen := hpa ▸ ⟨hx, y, ih, hxy.2⟩
      exact hxy.1 hx_pa.1.2
  refine ⟨hcore, ?_⟩
  have hX : X_star ⊆ X := fun _ hu ↦ (hgen (hstar hu)).2
  rw [ruleOneParams_eq_ruleOneCore_diff hX]
  rintro u ⟨hu_core, hu_notX⟩
  exact (hcore hu_core).elim id fun hu_gen ↦ (hu_notX (hgen hu_gen).2).elim

/-- Every self-contained DAG module `Ψ_mod` for `X_star` contains `ruleOneModule G X X_star`. -/
theorem ruleOneModule_subset_of_isSelfContainedDAGModule {G : Digraph V}
    {X X_star Ψ_mod : Set V} (h : IsSelfContainedDAGModule G X X_star Ψ_mod) :
    ruleOneModule G X X_star ⊆ Ψ_mod := by
  rcases h with ⟨hX, X_gen, hstar, hgen, hpa⟩
  have hcore := (ruleOneCore_subset_of_isSelfContainedDAGModule hstar hgen hpa).1
  have hC : (Ψ_mod ∩ Xᶜ) ∪ X_gen ⊆ Ψ_mod :=
    Set.union_subset Set.inter_subset_left (hgen.trans Set.inter_subset_left)
  rw [ruleOneModule_eq_core_union_parents hX]
  rintro u (hu_core | ⟨_, v, hv_core, huv⟩)
  · exact hC (hcore hu_core)
  · by_cases huC : u ∈ (Ψ_mod ∩ Xᶜ) ∪ X_gen
    · exact hC huC
    · have hu_pa : u ∈ (Ψ_mod ∩ X) \ X_gen := hpa ▸ ⟨huC, v, hcore hv_core, huv⟩
      exact hu_pa.1.1

/-- **Union additivity of `ruleOneCore`**. -/
theorem ruleOneCore_union (G : Digraph V) (X X_B X_C : Set V) :
    ruleOneCore G X (X_B ∪ X_C) = ruleOneCore G X X_B ∪ ruleOneCore G X X_C :=
  (G.deleteOutEdges X).ancestorSet_union X_B X_C

/-- **Union additivity of `ruleOneParams`**. -/
theorem ruleOneParams_union {G : Digraph V} {X X_B X_C : Set V}
    (hB : X_B ⊆ X) (hC : X_C ⊆ X) :
    ruleOneParams G X (X_B ∪ X_C) = ruleOneParams G X X_B ∪ ruleOneParams G X X_C := by
  rw [ruleOneParams_eq_ruleOneCore_diff (Set.union_subset hB hC),
    ruleOneParams_eq_ruleOneCore_diff hB, ruleOneParams_eq_ruleOneCore_diff hC,
    ruleOneCore_union, Set.union_sdiff_distrib]

private lemma mem_ruleOneModule_iff_core_or_adj {G : Digraph V} {X X_star : Set V}
    (hX : X_star ⊆ X) {u : V} :
    u ∈ ruleOneModule G X X_star ↔
      u ∈ ruleOneCore G X X_star ∨ ∃ v ∈ ruleOneCore G X X_star, G.Adj u v := by
  rw [ruleOneModule_eq_core_union_parents hX, Set.mem_union, mem_dagParents_iff]
  tauto

/-- **Union additivity of `ruleOneModule`**. -/
theorem ruleOneModule_union {G : Digraph V} {X X_B X_C : Set V}
    (hB : X_B ⊆ X) (hC : X_C ⊆ X) :
    ruleOneModule G X (X_B ∪ X_C) = ruleOneModule G X X_B ∪ ruleOneModule G X X_C := by
  ext u
  simp only [Set.mem_union, mem_ruleOneModule_iff_core_or_adj (Set.union_subset hB hC),
    mem_ruleOneModule_iff_core_or_adj hB, mem_ruleOneModule_iff_core_or_adj hC, ruleOneCore_union]
  grind

/-- **Union additivity of `ruleOneObs`**. -/
theorem ruleOneObs_union {G : Digraph V} {X X_B X_C : Set V}
    (hB : X_B ⊆ X) (hC : X_C ⊆ X) :
    ruleOneObs G X (X_B ∪ X_C) = ruleOneObs G X X_B ∪ ruleOneObs G X X_C := by
  rw [ruleOneObs_def, ruleOneObs_def, ruleOneObs_def, ruleOneModule_union hB hC,
    Set.union_inter_distrib_right]

/-- **Indexed union additivity of `ruleOneModule`**: for any family `Y : κ → Set V` of observable
subsets `Y k ⊆ X`, `ruleOneModule G X (⋃ k, Y k) = ⋃ k, ruleOneModule G X (Y k)`. -/
theorem ruleOneModule_iUnion {κ : Type*} {G : Digraph V} {X : Set V} {Y : κ → Set V}
    (hY : ∀ k, Y k ⊆ X) :
    ruleOneModule G X (⋃ k, Y k) = ⋃ k, ruleOneModule G X (Y k) := by
  have hU : (⋃ k, Y k) ⊆ X := Set.iUnion_subset hY
  have hcore : ∀ v, v ∈ ruleOneCore G X (⋃ k, Y k) ↔ ∃ k, v ∈ ruleOneCore G X (Y k) := fun v ↦ by
    simp only [mem_ruleOneCore_iff, Set.mem_iUnion]
    exact ⟨fun ⟨w, ⟨k, hwk⟩, hvw⟩ ↦ ⟨k, w, hwk, hvw⟩, fun ⟨k, w, hwk, hvw⟩ ↦ ⟨w, ⟨k, hwk⟩, hvw⟩⟩
  ext u
  rw [mem_ruleOneModule_iff_core_or_adj hU, Set.mem_iUnion]
  simp only [mem_ruleOneModule_iff_core_or_adj (hY _), hcore]
  grind

end RuleOneConstruction

end Papers.arxiv_2211_03274
