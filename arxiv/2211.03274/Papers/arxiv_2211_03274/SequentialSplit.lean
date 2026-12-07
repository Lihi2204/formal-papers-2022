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

public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.TwoModuleSeparation

/-!
# Multiple-Module Ordering Graphs, Sequential Splitting, and Definition 10 Normalization

This module formalizes Sections 2.6.1–2.6.3 of Yang Liu and Robert J. B. Goudie, *"A General
Framework for Cutting Feedback within Modularised Bayesian Inference"* (`arXiv:2211.03274v3`), under
standard Lean axioms: module and grouped module ordering graphs (`\label{DEmoduleorder}`,
Definition 8, Figure 7(a)), Rule 6 in both
literal and ancestor/descendant-repaired forms with `IsModuleOrderingGraph` preservation, the
pre-split grouped cut and Definition 9 (`\label{DEsequentialcut}`, Cases 1–8), and Definition 10
in both literal and external-factor-completed normalized forms.

## Main declarations

- `Papers.arxiv_2211_03274.IsModuleOrderingGraph`,
  `Papers.arxiv_2211_03274.groupedModuleOrderGraph`,
  `Papers.arxiv_2211_03274.ancestorModules`, `Papers.arxiv_2211_03274.descendantModules`,
  `Papers.arxiv_2211_03274.unrelatedModules`, `Papers.arxiv_2211_03274.ATDEGroup`,
  `Papers.arxiv_2211_03274.atdeGroupMap`,
  `Papers.arxiv_2211_03274.groupedModuleOrderGraph_atde_adj_cases`,
  `Papers.arxiv_2211_03274.isAcyclic_groupedModuleOrderGraph_atde`
- `Papers.arxiv_2211_03274.SplitModuleOrder`, `Papers.arxiv_2211_03274.splitModuleMap`,
  `Papers.arxiv_2211_03274.RuleSixAncestorEdge`,
  `Papers.arxiv_2211_03274.RuleSixDescendantEdge`,
  `Papers.arxiv_2211_03274.ruleSixUpdateGraph`,
  `Papers.arxiv_2211_03274.IsAcyclic.ruleSixUpdateGraph`,
  `Papers.arxiv_2211_03274.exists_fin_seven_ruleSixUpdateGraph_not_isModuleOrderingGraph`
- `Papers.arxiv_2211_03274.RepairedRuleSixAncestorEdge`,
  `Papers.arxiv_2211_03274.RepairedRuleSixDescendantEdge`,
  `Papers.arxiv_2211_03274.repairedRuleSixUpdateGraph`,
  `Papers.arxiv_2211_03274.IsAcyclic.repairedRuleSixUpdateGraph`,
  `Papers.arxiv_2211_03274.IsModuleOrderingGraph.repairedRuleSixUpdateGraph`
- `Papers.arxiv_2211_03274.DAGMarkovModel.preSplitGroupedCut`,
  `Papers.arxiv_2211_03274.SequentialSplitCase`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.sequentialSplitCut`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.sequentialSplitCut_def`,
  `Papers.arxiv_2211_03274.paramDiff_D_eq_of_paramInter_B_D_eq_empty`
- `Papers.arxiv_2211_03274.iUnion_orderingGraphParamDiff_union_compl_eq`,
  `Papers.arxiv_2211_03274.pairwise_disjoint_orderingGraphParamDiff`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.orderingGraphCutFactor`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.orderingGraphCutProd`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.literalOrderingGraphCutProd`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalize_orderingGraphCutProd_eq_one`,
  `Papers.arxiv_2211_03274.exists_fin_three_literalOrderingGraphCutProd_integral_ne_one`

## Source correspondence

- `\label{DEmoduleorder}` (Section 2.5.3, Definition 5): `IsModuleOrderingGraph`.
- `\label{DEgroupmoduleordergraph}` (Section 2.6.1, Definitions 7–8 & `\label{F7}`, Figure 7(a)):
  `groupedModuleOrderGraph`, `ancestorModules`, `descendantModules`, `unrelatedModules`,
  `ancestor_descendant_unrelated_partition`, `disjoint_ancestorModules_descendantModules`,
  `ATDEGroup`, `atdeGroupMap`, `groupedModuleOrderGraph_atde_adj_cases`,
  `isAcyclic_groupedModuleOrderGraph_atde`.
- `\label{Ar6}` (Section 2.6.2, Rule 6): `SplitModuleOrder`, `splitModuleMap`,
  `RuleSixAncestorEdge`, `RuleSixDescendantEdge`, `ruleSixUpdateGraph`,
  `not_ruleSixUpdateGraph_adj_of_mem_unrelatedModules`, `IsAcyclic.ruleSixUpdateGraph`,
  `exists_fin_seven_ruleSixUpdateGraph_not_isModuleOrderingGraph`, `RepairedRuleSixAncestorEdge`,
  `RepairedRuleSixDescendantEdge`, `repairedRuleSixUpdateGraph`,
  `IsAcyclic.repairedRuleSixUpdateGraph`, `IsModuleOrderingGraph.repairedRuleSixUpdateGraph`.
- Section 2.6.1 (lines 956–958) & `\label{DEsequentialcut}` (Section 2.6.3, Definition 9, items
  1–8): `DAGMarkovModel.preSplitGroupedCut`, `SequentialSplitCase`,
  `DAGMarkovModel.sequentialSplitCut`, `DAGMarkovModel.sequentialSplitCut_def`,
  `paramDiff_D_eq_of_paramInter_B_D_eq_empty`.
- `\label{DEcutorderinggraph}` (Section 2.6.3, Definition 10): `ancestorModuleVars`,
  `orderingGraphParamDiff`, `orderingGraphParamInter`, `orderingGraphComplParams`,
  `iUnion_orderingGraphParamDiff_union_compl_eq`, `pairwise_disjoint_orderingGraphParamDiff`,
  `DAGMarkovModel.orderingGraphCutFactor`, `DAGMarkovModel.orderingGraphCutProd`,
  `DAGMarkovModel.literalOrderingGraphCutProd`,
  `DAGMarkovModel.orderingGraphCutFactor_of_ancestorModules_eq_empty`,
  `DAGMarkovModel.marginalize_orderingGraphCutProd_eq_one`,
  `exists_fin_three_literalOrderingGraphCutProd_integral_ne_one`.

## Formalization Notes

- **Item 4** (`README.md#formalization-notes`):
  1. In Rule 6.1(a) and 6.2(a) (`\label{Ar6}`, Section 2.6.2, lines 971–1006 of
     `arXiv:2211.03274v3`), arrows to or from $\{B, C\}$ are added only for direct parents or
     direct children of $T$ in $J$ (`ruleSixUpdateGraph`), and edges through $T$ are removed
     without bypasses. When a non-parent ancestor module $A' \in \mathrm{an}_J(T)$ shares a
     parameter with $C$ via a transitive path $A' \to M \to T$ whose intermediate module $M$
     overlaps only $B$ (with $(B, C)$ unordered), $C$ loses reachability from $A'$
     (`exists_fin_seven_ruleSixUpdateGraph_not_isModuleOrderingGraph`). Testing all ancestors
     $A' \in \mathrm{an}_J(T)$ and descendants $D' \in \mathrm{de}_J(T)$ and retaining two-step
     $A' \to T \to D'$ bypasses (`repairedRuleSixUpdateGraph`) preserves both acyclicity
     (`IsAcyclic.repairedRuleSixUpdateGraph`) and `IsModuleOrderingGraph`
     (`IsModuleOrderingGraph.repairedRuleSixUpdateGraph`).
  2. In Definition 10 (`\label{DEcutorderinggraph}`, Section 2.6.3, lines 1091–1095 of
     `arXiv:2211.03274v3`), the displayed product omits the external parameter factor
     $p(\Theta_S \mid \mathrm{pa}(\Theta_S))$ for $\Theta_S = (\bigcup_M \Psi_M)^\mathsf{c} \cap
     X^\mathsf{c}$ (`DAGMarkovModel.literalOrderingGraphCutProd`), which fails to integrate to `1`
     over $X^\mathsf{c}$ whenever $\Theta_S \neq \emptyset$
     (`exists_fin_three_literalOrderingGraphCutProd_integral_ne_one`); multiplying by
     `M.subFactorProd (orderingGraphComplParams G X X_star)` (`DAGMarkovModel.orderingGraphCutProd`)
     restores normalization to `1` (`DAGMarkovModel.marginalize_orderingGraphCutProd_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Finset MeasureTheory Relation
open scoped ENNReal

section ModuleOrderingGraphs
variable {V ι κ : Type*}

/-- An acyclic digraph `J` on module indices `ι` in which every pair of distinct modules sharing at
least one parameter in `paramInter G X (X_star i) (X_star j)` is connected by a directed path in
`J` in at least one direction. -/
def IsModuleOrderingGraph (G : Digraph V) (X : Set V) (X_star : ι → Set V) (J : Digraph ι) :
    Prop :=
  J.IsAcyclic ∧ ∀ ⦃i j : ι⦄, i ≠ j →
    (paramInter G X (X_star i) (X_star j)).Nonempty → TransGen J.Adj i j ∨ TransGen J.Adj j i
lemma isModuleOrderingGraph_def (G : Digraph V) (X : Set V) (X_star : ι → Set V) (J : Digraph ι) :
    IsModuleOrderingGraph G X X_star J = (J.IsAcyclic ∧ ∀ ⦃i j : ι⦄, i ≠ j →
      (paramInter G X (X_star i) (X_star j)).Nonempty → TransGen J.Adj i j ∨ TransGen J.Adj j i) :=
  rfl
/-- Grouped module ordering digraph on group indices `κ`, with a directed edge `g₁ → g₂` between
distinct groups whenever some module in `groups g₁` reaches some module in `groups g₂` in `J`. -/
def groupedModuleOrderGraph (J : Digraph ι) (groups : κ → Set ι) : Digraph κ where
  Adj g₁ g₂ := g₁ ≠ g₂ ∧ ∃ m₁ ∈ groups g₁, ∃ m₂ ∈ groups g₂, TransGen J.Adj m₁ m₂
lemma groupedModuleOrderGraph_def (J : Digraph ι) (groups : κ → Set ι) :
    groupedModuleOrderGraph J groups =
      ⟨fun g₁ g₂ ↦ g₁ ≠ g₂ ∧ ∃ m₁ ∈ groups g₁, ∃ m₂ ∈ groups g₂, TransGen J.Adj m₁ m₂⟩ := rfl
@[simp, grind =] theorem groupedModuleOrderGraph_adj
    (J : Digraph ι) (groups : κ → Set ι) (g₁ g₂ : κ) :
    (groupedModuleOrderGraph J groups).Adj g₁ g₂ ↔
      g₁ ≠ g₂ ∧ ∃ m₁ ∈ groups g₁, ∃ m₂ ∈ groups g₂, TransGen J.Adj m₁ m₂ := .rfl
/-- Ancestor modules `dagAncestors J {t}` of a target module `t` in `J`. -/
def ancestorModules (J : Digraph ι) (t : ι) : Set ι := dagAncestors J {t}
lemma ancestorModules_def (J : Digraph ι) (t : ι) : ancestorModules J t = dagAncestors J {t} := rfl
@[simp, grind =] theorem mem_ancestorModules_iff {J : Digraph ι} {t m : ι} :
    m ∈ ancestorModules J t ↔ m ≠ t ∧ TransGen J.Adj m t := by
  simp only [ancestorModules_def, mem_dagAncestors_iff, Set.mem_singleton_iff, exists_eq_left]
/-- Descendant modules `dagAncestors J.reverse {t}` of a target module `t` in `J`. -/
def descendantModules (J : Digraph ι) (t : ι) : Set ι := dagAncestors J.reverse {t}
lemma descendantModules_def (J : Digraph ι) (t : ι) :
    descendantModules J t = dagAncestors J.reverse {t} := rfl
@[simp, grind =] theorem mem_descendantModules_iff {J : Digraph ι} {t m : ι} :
    m ∈ descendantModules J t ↔ m ≠ t ∧ TransGen J.Adj t m := by
  simp only [descendantModules_def, mem_dagAncestors_iff, Set.mem_singleton_iff, exists_eq_left,
    Digraph.transGen_reverse_iff]
/-- Modules in `J` equal to neither `t` nor any ancestor or descendant module of `t`. -/
def unrelatedModules (J : Digraph ι) (t : ι) : Set ι :=
  ({t} ∪ ancestorModules J t ∪ descendantModules J t)ᶜ
lemma unrelatedModules_def (J : Digraph ι) (t : ι) :
    unrelatedModules J t = ({t} ∪ ancestorModules J t ∪ descendantModules J t)ᶜ := rfl
@[simp, grind =] theorem mem_unrelatedModules_iff {J : Digraph ι} {t m : ι} :
    m ∈ unrelatedModules J t ↔
      ¬ ((m = t ∨ m ∈ ancestorModules J t) ∨ m ∈ descendantModules J t) := .rfl
/-- Every module index in `ι` belongs to `{t}`, `ancestorModules J t`, `descendantModules J t`, or
`unrelatedModules J t`. -/
theorem ancestor_descendant_unrelated_partition (J : Digraph ι) (t : ι) :
    {t} ∪ ancestorModules J t ∪ descendantModules J t ∪ unrelatedModules J t = Set.univ :=
  Set.union_compl_self _
/-- In an acyclic digraph `J`, `ancestorModules J t` and `descendantModules J t` are disjoint. -/
theorem disjoint_ancestorModules_descendantModules {J : Digraph ι} (hJ : J.IsAcyclic) (t : ι) :
    Disjoint (ancestorModules J t) (descendantModules J t) :=
  Set.disjoint_left.mpr fun m hA hD ↦
    hJ m ((mem_ancestorModules_iff.mp hA).2.trans (mem_descendantModules_iff.mp hD).2)

/-- Four-element index type partitioning modules around a target module into ancestors, the target
singleton, descendants, and unrelated modules. -/
inductive ATDEGroup : Type
  | /-- Ancestor module group $A = \mathrm{an}_J(T)$. -/ ancA
  | /-- Target module singleton $\{T\}$. -/ targetT
  | /-- Descendant module group $D$. -/ descD
  | /-- Unrelated module group $E$. -/ unrelE
  deriving DecidableEq

/-- Assignment mapping each `ATDEGroup` constructor to its module subset around `t` in `J`. -/
def atdeGroupMap (J : Digraph ι) (t : ι) : ATDEGroup → Set ι
  | .ancA => ancestorModules J t
  | .targetT => {t}
  | .descD => descendantModules J t
  | .unrelE => unrelatedModules J t

/-- In any acyclic digraph `J`, every edge of `groupedModuleOrderGraph J (atdeGroupMap J t)` is one
of `(ancA, targetT)`, `(ancA, descD)`, `(ancA, unrelE)`, `(targetT, descD)`, or `(unrelE, descD)`.
-/
theorem groupedModuleOrderGraph_atde_adj_cases {J : Digraph ι} (hJ : J.IsAcyclic) (t : ι)
    {g₁ g₂ : ATDEGroup} (hadj : (groupedModuleOrderGraph J (atdeGroupMap J t)).Adj g₁ g₂) :
    (g₁ = .ancA ∧ g₂ = .targetT) ∨ (g₁ = .ancA ∧ g₂ = .descD) ∨
      (g₁ = .ancA ∧ g₂ = .unrelE) ∨ (g₁ = .targetT ∧ g₂ = .descD) ∨
      (g₁ = .unrelE ∧ g₂ = .descD) := by
  obtain ⟨hne, m₁, hm₁, m₂, hm₂, hpath⟩ := hadj
  cases g₁ <;> cases g₂ <;> simp only [atdeGroupMap] at hm₁ hm₂
  · exact (hne rfl).elim
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · rw [Set.mem_singleton_iff] at hm₁; subst hm₁
    exact (hJ m₂ ((mem_ancestorModules_iff.mp hm₂).2.trans hpath)).elim
  · exact (hne rfl).elim
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · rw [Set.mem_singleton_iff] at hm₁; subst hm₁
    have hne₂ : m₂ ≠ m₁ := fun h ↦ (mem_unrelatedModules_iff.mp hm₂) (.inl (.inl h))
    exact ((mem_unrelatedModules_iff.mp hm₂)
      (.inr (mem_descendantModules_iff.mpr ⟨hne₂, hpath⟩))).elim
  · exact (hJ t ((mem_descendantModules_iff.mp hm₁).2.trans
      (hpath.trans (mem_ancestorModules_iff.mp hm₂).2))).elim
  · rw [Set.mem_singleton_iff] at hm₂; subst hm₂
    exact (hJ m₂ ((mem_descendantModules_iff.mp hm₁).2.trans hpath)).elim
  · exact (hne rfl).elim
  · have hne₂ : m₂ ≠ t := fun h ↦ (mem_unrelatedModules_iff.mp hm₂) (.inl (.inl h))
    exact ((mem_unrelatedModules_iff.mp hm₂) (.inr (mem_descendantModules_iff.mpr
      ⟨hne₂, (mem_descendantModules_iff.mp hm₁).2.trans hpath⟩))).elim
  · have hne₁ : m₁ ≠ t := fun h ↦ (mem_unrelatedModules_iff.mp hm₁) (.inl (.inl h))
    exact ((mem_unrelatedModules_iff.mp hm₁) (.inl (.inr (mem_ancestorModules_iff.mpr
      ⟨hne₁, hpath.trans (mem_ancestorModules_iff.mp hm₂).2⟩)))).elim
  · rw [Set.mem_singleton_iff] at hm₂; subst hm₂
    have hne₁ : m₁ ≠ m₂ := fun h ↦ (mem_unrelatedModules_iff.mp hm₁) (.inl (.inl h))
    exact ((mem_unrelatedModules_iff.mp hm₁)
      (.inl (.inr (mem_ancestorModules_iff.mpr ⟨hne₁, hpath⟩)))).elim
  · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  · exact (hne rfl).elim

/-- Whenever `J` is acyclic, `groupedModuleOrderGraph J (atdeGroupMap J t)` is acyclic. -/
theorem isAcyclic_groupedModuleOrderGraph_atde {J : Digraph ι} (hJ : J.IsAcyclic) (t : ι) :
    (groupedModuleOrderGraph J (atdeGroupMap J t)).IsAcyclic := by
  let rk : ATDEGroup → ℕ := fun | .ancA => 0 | .targetT => 1 | .unrelE => 1 | .descD => 2
  have hstep : ∀ {a b : ATDEGroup},
      (groupedModuleOrderGraph J (atdeGroupMap J t)).Adj a b → rk a < rk b := fun hab ↦ by
    rcases groupedModuleOrderGraph_atde_adj_cases hJ t hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlt : ∀ {a b : ATDEGroup},
      TransGen (groupedModuleOrderGraph J (atdeGroupMap J t)).Adj a b → rk a < rk b := fun ht ↦ by
    induction ht with | single h => exact hstep h | tail _ h ih => exact ih.trans (hstep h)
  exact fun g hg ↦ Nat.lt_irrefl (rk g) (hlt hg)

end ModuleOrderingGraphs

section RuleSix
variable {V ι : Type*}

/-- Internal ordering relation between the two post-split modules $B$ (`false`) and $C$ (`true`).
-/
inductive SplitModuleOrder : Type
  | /-- Directed precedence $B \rightharpoonup C$. -/ leftToRight
  | /-- Directed precedence $C \rightharpoonup B$. -/ rightToLeft
  | /-- Unordered pair $(B, C)$. -/ unordered
  deriving DecidableEq

/-- Post-split module family on `Bool ⊕ {i : ι // i ≠ t}` mapping `.inl false` to `X_B`,
`.inl true` to `X_C`, and `.inr i` to `X_star i.1`. -/
def splitModuleMap (t : ι) (X_star : ι → Set V) (X_B X_C : Set V) :
    Bool ⊕ {i : ι // i ≠ t} → Set V
  | .inl false => X_B
  | .inl true => X_C
  | .inr i => X_star i.1

/-- Evaluation of `splitModuleMap` on `.inl false` (`B`). -/
@[simp] theorem splitModuleMap_inl_false (t : ι) (X_star : ι → Set V) (X_B X_C : Set V) :
    splitModuleMap t X_star X_B X_C (.inl false) = X_B := rfl

/-- Evaluation of `splitModuleMap` on `.inl true` (`C`). -/
@[simp] theorem splitModuleMap_inl_true (t : ι) (X_star : ι → Set V) (X_B X_C : Set V) :
    splitModuleMap t X_star X_B X_C (.inl true) = X_C := rfl

/-- Evaluation of `splitModuleMap` on an unsplit module `.inr i`. -/
@[simp] theorem splitModuleMap_inr (t : ι) (X_star : ι → Set V) (X_B X_C : Set V)
    (i : {i : ι // i ≠ t}) : splitModuleMap t X_star X_B X_C (.inr i) = X_star i.1 := rfl

/-- Literal parent-only ancestor edge predicate from module `a` into a split component `b` (`false`
for $B$, `true` for $C$), testing direct adjacency `J.Adj a t` and module overlap with `X_B` and
`X_C` under `ordBC`. -/
def RuleSixAncestorEdge (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι) (X_star : ι → Set V)
    (X_B X_C : Set V) (ordBC : SplitModuleOrder) (a : ι) (b : Bool) : Prop :=
  J.Adj a t ∧ match ordBC, b with
    | .leftToRight, false | .unordered, false => (moduleInter G X (X_star a) X_B).Nonempty
    | .rightToLeft, true | .unordered, true => (moduleInter G X (X_star a) X_C).Nonempty
    | .leftToRight, true =>
        moduleInter G X (X_star a) X_B = ∅ ∧ (moduleInter G X (X_star a) X_C).Nonempty
    | .rightToLeft, false =>
        moduleInter G X (X_star a) X_C = ∅ ∧ (moduleInter G X (X_star a) X_B).Nonempty

/-- Literal child-only descendant edge predicate from a split component `b` (`false` for $B$,
`true` for $C$) into module `d`, testing direct adjacency `J.Adj t d` and module overlap with `X_B`
and `X_C` under `ordBC`. -/
def RuleSixDescendantEdge (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι) (X_star : ι → Set V)
    (X_B X_C : Set V) (ordBC : SplitModuleOrder) (b : Bool) (d : ι) : Prop :=
  J.Adj t d ∧ match ordBC, b with
    | .rightToLeft, false | .unordered, false => (moduleInter G X (X_star d) X_B).Nonempty
    | .leftToRight, true | .unordered, true => (moduleInter G X (X_star d) X_C).Nonempty
    | .rightToLeft, true =>
        moduleInter G X (X_star d) X_B = ∅ ∧ (moduleInter G X (X_star d) X_C).Nonempty
    | .leftToRight, false =>
        moduleInter G X (X_star d) X_C = ∅ ∧ (moduleInter G X (X_star d) X_B).Nonempty

/-- Literal updated module ordering digraph on `Bool ⊕ {i : ι // i ≠ t}` after splitting `t` into
`X_B` and `X_C`, retaining edges among `{i : ι // i ≠ t}` and linking only direct parents and
direct children of `t` in `J` to `B` and `C`. -/
def ruleSixUpdateGraph (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι) (X_star : ι → Set V)
    (X_B X_C : Set V) (ordBC : SplitModuleOrder) : Digraph (Bool ⊕ {i : ι // i ≠ t}) where
  Adj u v := match u, v with
    | .inr i, .inr j => J.Adj i.1 j.1
    | .inl false, .inl true => ordBC = .leftToRight
    | .inl true, .inl false => ordBC = .rightToLeft
    | .inl false, .inl false | .inl true, .inl true => False
    | .inr a, .inl b => RuleSixAncestorEdge G X J t X_star X_B X_C ordBC a.1 b
    | .inl b, .inr d => RuleSixDescendantEdge G X J t X_star X_B X_C ordBC b d.1

/-- No edge in `ruleSixUpdateGraph` connects a module `e` with `e.1 ∈ unrelatedModules J t` to or
from either split component `.inl b`. -/
theorem not_ruleSixUpdateGraph_adj_of_mem_unrelatedModules {G : Digraph V} {X : Set V}
    {J : Digraph ι} {t : ι} {X_star : ι → Set V} {X_B X_C : Set V} {ordBC : SplitModuleOrder}
    {e : {i : ι // i ≠ t}} (he : e.1 ∈ unrelatedModules J t) (b : Bool) :
    ¬ (ruleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr e) (.inl b) ∧
      ¬ (ruleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inl b) (.inr e) := by
  rw [mem_unrelatedModules_iff] at he; cases b <;>
    exact ⟨fun h ↦ he (.inl (.inr (mem_ancestorModules_iff.mpr ⟨e.2, .single h.1⟩))),
      fun h ↦ he (.inr (mem_descendantModules_iff.mpr ⟨e.2, .single h.1⟩))⟩

private lemma isAcyclic_of_proj_split {J : Digraph ι} (hJ : J.IsAcyclic) (t : ι)
    (ordBC : SplitModuleOrder) {J' : Digraph (Bool ⊕ {i : ι // i ≠ t})}
    (h_inl : ∀ b₁ b₂ : Bool, J'.Adj (.inl b₁) (.inl b₂) →
      (b₁ = false ∧ b₂ = true ∧ ordBC = .leftToRight) ∨
        (b₁ = true ∧ b₂ = false ∧ ordBC = .rightToLeft))
    (h_out : ∀ b d, J'.Adj (.inl b) (.inr d) → TransGen J.Adj t d.1)
    (h_in : ∀ a b, J'.Adj (.inr a) (.inl b) → TransGen J.Adj a.1 t)
    (h_inr : ∀ i j, J'.Adj (.inr i) (.inr j) → TransGen J.Adj i.1 j.1) : J'.IsAcyclic := by
  let π : Bool ⊕ {i : ι // i ≠ t} → ι := fun | .inl _ => t | .inr i => i.1
  let rk : Bool → ℕ := fun b ↦ match ordBC, b with
    | .leftToRight, false => 0 | .leftToRight, true => 1
    | .rightToLeft, true => 0 | .rightToLeft, false => 1 | .unordered, _ => 0
  have hstep : ∀ {u v : Bool ⊕ {i : ι // i ≠ t}}, J'.Adj u v → TransGen J.Adj (π u) (π v) ∨
      (∃ b₁ b₂ : Bool, u = .inl b₁ ∧ v = .inl b₂ ∧ rk b₁ < rk b₂) := fun {u v} huv ↦ by
    rcases u with b₁ | i <;> rcases v with b₂ | j
    · rcases h_inl b₁ b₂ huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨false, true, rfl, rfl, Nat.zero_lt_one⟩
      · exact .inr ⟨true, false, rfl, rfl, Nat.zero_lt_one⟩
    · exact .inl (h_out b₁ j huv)
    · exact .inl (h_in i b₂ huv)
    · exact .inl (h_inr i j huv)
  have hpath : ∀ {u v : Bool ⊕ {i : ι // i ≠ t}}, TransGen J'.Adj u v →
      TransGen J.Adj (π u) (π v) ∨
        (∃ b₁ b₂ : Bool, u = .inl b₁ ∧ v = .inl b₂ ∧ rk b₁ < rk b₂) := fun ht ↦ by
    induction ht with
    | single h => exact hstep h
    | @tail w z _ hwz ih =>
      rcases ih with hJuw | ⟨b₁, b₂, hu, hw, hlt⟩
      · rcases hstep hwz with hJwz | ⟨_, _, hw, hz, _⟩
        · exact .inl (hJuw.trans hJwz)
        · subst hw; subst hz; exact .inl hJuw
      · subst hu; subst hw
        rcases hstep hwz with hJwz | ⟨_, b₃, heq, hz, hlt'⟩
        · exact .inl hJwz
        · cases heq; subst hz; exact .inr ⟨b₁, b₃, rfl, rfl, hlt.trans hlt'⟩
  intro u hu; rcases hpath hu with hcyc | ⟨_, _, h1, h2, hlt⟩
  · exact hJ (π u) hcyc
  · cases h1.symm.trans h2; exact Nat.lt_irrefl _ hlt

/-- Whenever `J` is acyclic, `ruleSixUpdateGraph G X J t X_star X_B X_C ordBC` is acyclic. -/
theorem IsAcyclic.ruleSixUpdateGraph {G : Digraph V} {X : Set V} {J : Digraph ι}
    (hJ : J.IsAcyclic) (t : ι) (X_star : ι → Set V) (X_B X_C : Set V)
    (ordBC : SplitModuleOrder) :
    (Papers.arxiv_2211_03274.ruleSixUpdateGraph G X J t X_star X_B X_C ordBC).IsAcyclic :=
  isAcyclic_of_proj_split hJ t ordBC
    (fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂; exacts [h.elim, .inl ⟨rfl, rfl, h⟩, .inr ⟨rfl, rfl, h⟩, h.elim])
    (fun b _ h ↦ by cases b <;> exact .single h.1)
    (fun _ b h ↦ by cases b <;> exact .single h.1) (fun _ _ h ↦ .single h)

/-- Concrete 7-vertex acyclic digraph (`Fin 7`, parameters `{0, 1, 2}`, observables
`X = {3, 4, 5, 6}`) and 3-module chain ordering digraph `0 → 1 → 2` in which splitting
`X_star 2 = {5, 6}` into unordered modules `X_B = {5}` and `X_C = {6}` leaves `.inl true` isolated
in `ruleSixUpdateGraph` despite `0 ∈ paramInter G X (X_star 0) X_C`, refuting
`IsModuleOrderingGraph`. -/
theorem exists_fin_seven_ruleSixUpdateGraph_not_isModuleOrderingGraph :
    ∃ (G : Digraph (Fin 7)) (X X_B X_C : Set (Fin 7)) (X_star : Fin 3 → Set (Fin 7))
      (J : Digraph (Fin 3)),
      G.IsAcyclic ∧ (∀ i, X_star i ⊆ X) ∧ (⋃ i, X_star i) = X ∧
        Pairwise (Function.onFun Disjoint X_star) ∧ (∀ i, (X_star i).Nonempty) ∧
        X_B ⊆ X ∧ X_C ⊆ X ∧ Disjoint X_B X_C ∧ X_B.Nonempty ∧ X_C.Nonempty ∧
        X_star 2 = X_B ∪ X_C ∧ IsModuleOrderingGraph G X X_star J ∧
        moduleInter G X X_B X_C = ∅ ∧ ModulesUnordered G X X_B X_C ∧
        ¬ IsModuleOrderingGraph G X (splitModuleMap 2 X_star X_B X_C)
          (ruleSixUpdateGraph G X J 2 X_star X_B X_C .unordered) := by
  let G : Digraph (Fin 7) :=
    ⟨fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 6) ∨
      (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 5)⟩
  let X : Set (Fin 7) := {3, 4, 5, 6}
  let X_B : Set (Fin 7) := {5}
  let X_C : Set (Fin 7) := {6}
  let X_star : Fin 3 → Set (Fin 7) := fun | 0 => {3} | 1 => {4} | 2 => {5, 6}
  let J : Digraph (Fin 3) := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩
  have hbipart : ∀ {u v : Fin 7}, G.Adj u v → u ∉ X ∧ v ∈ X := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [X]
  have hG : G.IsAcyclic := by
    have htr : ∀ {u v : Fin 7}, TransGen G.Adj u v → u ∉ X ∧ v ∈ X := fun ht ↦ by
      induction ht with
      | single h => exact hbipart h
      | tail _ h ih => exact ⟨ih.1, (hbipart h).2⟩
    exact fun v hv ↦ (htr hv).1 (htr hv).2
  have hmod : ∀ (S : Set (Fin 7)) (u : Fin 7),
      u ∈ ruleOneModule G X S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj u v := fun S u ↦ by
    rw [mem_ruleOneModule_iff]; constructor
    · rintro ⟨v, hvS, huv⟩
      cases huv using ReflTransGen.head_induction_on with
      | refl => exact .inl hvS
      | @head _ b hab hbv =>
        obtain ⟨_, hab'⟩ := (Digraph.deleteInEdges_adj G (X \ S) u b).mp hab
        cases hbv using ReflTransGen.head_induction_on with
        | refl => exact .inr ⟨v, hvS, hab'⟩
        | head hbc _ =>
          exact ((hbipart ((Digraph.deleteInEdges_adj G (X \ S) b _).mp hbc).2).1
            (hbipart hab').2).elim
    · rintro (huS | ⟨v, hvS, huv⟩)
      · exact ⟨u, huS, .refl⟩
      · exact ⟨v, hvS, .single ((Digraph.deleteInEdges_adj G (X \ S) u v).mpr
          ⟨fun h ↦ h.2 hvS, huv⟩)⟩
  have hJ_acyc : J.IsAcyclic := by
    have hlt : ∀ {i j : Fin 3}, TransGen J.Adj i j → i.1 < j.1 := fun ht ↦ by
      induction ht with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | @tail b c _ hbc ih => rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact fun i hi ↦ Nat.lt_irrefl i.1 (hlt hi)
  have hJ : IsModuleOrderingGraph G X X_star J := ⟨hJ_acyc, fun i j hij _ ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    exacts [.inl (.single (.inl ⟨rfl, rfl⟩)),
      .inl ((TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)),
      .inr (.single (.inl ⟨rfl, rfl⟩)), .inl (.single (.inr ⟨rfl, rfl⟩)),
      .inr ((TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)),
      .inr (.single (.inr ⟨rfl, rfl⟩))]⟩
  have hinterBC : moduleInter G X X_B X_C = ∅ := by
    ext u; simp only [mem_moduleInter_iff, hmod, X_B, X_C, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_empty_iff_false, iff_false]
    fin_cases u <;> simp [G]
  have hunordBC : ModulesUnordered G X X_B X_C :=
    ⟨by simp [modulePrecedes_iff, hinterBC],
      by simp [modulePrecedes_iff, moduleInter_comm, hinterBC]⟩
  refine ⟨G, X, X_B, X_C, X_star, J, hG,
    fun i ↦ by fin_cases i <;> intro x hx <;> simp [X] at hx ⊢ <;> tauto,
    by
      ext x; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [X_star, X], ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, .inl rfl⟩, ⟨2, .inr rfl⟩],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, X_star],
    fun i ↦ by fin_cases i <;> simp [X_star],
    by simp [X_B, X], by simp [X_C, X], by simp [X_B, X_C], ⟨5, rfl⟩, ⟨6, rfl⟩,
    by ext x; simp [X_star, X_B, X_C, or_comm], hJ, hinterBC, hunordBC, ?_⟩
  intro hJ'
  let u0 : Bool ⊕ {i : Fin 3 // i ≠ 2} := .inr ⟨0, by decide⟩
  have h0_inter : (0 : Fin 7) ∈ paramInter G X (X_star 0) X_C := by
    rw [mem_paramInter_iff, mem_moduleInter_iff, hmod, hmod]
    exact ⟨⟨.inr ⟨3, rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩,
      .inr ⟨6, rfl, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩⟩, by simp [X]⟩
  have hno_in :
      ∀ w, ¬ (ruleSixUpdateGraph G X J 2 X_star X_B X_C .unordered).Adj w (.inl true) := by
    rintro (b | ⟨a, _⟩)
    · cases b <;> simp [ruleSixUpdateGraph]
    · rintro ⟨hadj, w, hw⟩
      have ha1 : a = 1 := by
        rcases hadj with ⟨_, h⟩ | ⟨rfl, _⟩; exacts [(by decide : (2 : Fin 3) ≠ 1) h |>.elim, rfl]
      subst ha1; rw [mem_moduleInter_iff, hmod, hmod] at hw
      simp only [X_star, X_C, Set.mem_singleton_iff, exists_eq_left] at hw
      fin_cases w <;> simp [G] at hw
  have hno_out :
      ∀ w, ¬ (ruleSixUpdateGraph G X J 2 X_star X_B X_C .unordered).Adj (.inl true) w := by
    rintro (b | ⟨d, _⟩)
    · cases b <;> simp [ruleSixUpdateGraph]
    · rintro ⟨hadj, _⟩; rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
  rcases hJ'.2 (by decide : u0 ≠ .inl true) ⟨0, h0_inter⟩ with hp | hp
  · cases hp with | single h => exact hno_in _ h | tail _ h => exact hno_in _ h
  · cases hp using TransGen.head_induction_on with
    | single h => exact hno_out _ h
    | head h _ => exact hno_out _ h

/-- Repaired ancestor edge predicate from `a : {i : ι // i ≠ t}` into a split component `b` (`false`
for $B$, `true` for $C$), testing `a.1 ∈ ancestorModules J t` and module overlap with `X_B` and
`X_C` under `ordBC`. -/
def RepairedRuleSixAncestorEdge (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι)
    (X_star : ι → Set V) (X_B X_C : Set V) (ordBC : SplitModuleOrder)
    (a : {i : ι // i ≠ t}) (b : Bool) : Prop :=
  a.1 ∈ ancestorModules J t ∧ match ordBC, b with
    | .leftToRight, false | .unordered, false => (moduleInter G X (X_star a.1) X_B).Nonempty
    | .rightToLeft, true | .unordered, true => (moduleInter G X (X_star a.1) X_C).Nonempty
    | .leftToRight, true =>
        moduleInter G X (X_star a.1) X_B = ∅ ∧ (moduleInter G X (X_star a.1) X_C).Nonempty
    | .rightToLeft, false =>
        moduleInter G X (X_star a.1) X_C = ∅ ∧ (moduleInter G X (X_star a.1) X_B).Nonempty

/-- Repaired descendant edge predicate from a split component `b` (`false` for $B$, `true` for $C$)
into `d : {i : ι // i ≠ t}`, testing `d.1 ∈ descendantModules J t` and module overlap with `X_B`
and `X_C` under `ordBC`. -/
def RepairedRuleSixDescendantEdge (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι)
    (X_star : ι → Set V) (X_B X_C : Set V) (ordBC : SplitModuleOrder)
    (b : Bool) (d : {i : ι // i ≠ t}) : Prop :=
  d.1 ∈ descendantModules J t ∧ match ordBC, b with
    | .rightToLeft, false | .unordered, false => (moduleInter G X (X_star d.1) X_B).Nonempty
    | .leftToRight, true | .unordered, true => (moduleInter G X (X_star d.1) X_C).Nonempty
    | .rightToLeft, true =>
        moduleInter G X (X_star d.1) X_B = ∅ ∧ (moduleInter G X (X_star d.1) X_C).Nonempty
    | .leftToRight, false =>
        moduleInter G X (X_star d.1) X_C = ∅ ∧ (moduleInter G X (X_star d.1) X_B).Nonempty

/-- Repaired updated module ordering digraph on `Bool ⊕ {i : ι // i ≠ t}` after splitting `t` into
`X_B` and `X_C`, testing all ancestor and descendant modules of `t` in `J` and preserving two-step
`i.1 → t → j.1` bypasses across `t`. -/
def repairedRuleSixUpdateGraph (G : Digraph V) (X : Set V) (J : Digraph ι) (t : ι)
    (X_star : ι → Set V) (X_B X_C : Set V) (ordBC : SplitModuleOrder) :
    Digraph (Bool ⊕ {i : ι // i ≠ t}) where
  Adj u v := match u, v with
    | .inr i, .inr j => i ≠ j ∧ (J.Adj i.1 j.1 ∨ (J.Adj i.1 t ∧ J.Adj t j.1))
    | .inl false, .inl true => ordBC = .leftToRight
    | .inl true, .inl false => ordBC = .rightToLeft
    | .inl false, .inl false | .inl true, .inl true => False
    | .inr a, .inl b => RepairedRuleSixAncestorEdge G X J t X_star X_B X_C ordBC a b
    | .inl b, .inr d => RepairedRuleSixDescendantEdge G X J t X_star X_B X_C ordBC b d

/-- Whenever `J` is acyclic, `repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC` is acyclic.
-/
theorem IsAcyclic.repairedRuleSixUpdateGraph {G : Digraph V} {X : Set V} {J : Digraph ι}
    (hJ : J.IsAcyclic) (t : ι) (X_star : ι → Set V) (X_B X_C : Set V)
    (ordBC : SplitModuleOrder) :
    (Papers.arxiv_2211_03274.repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).IsAcyclic :=
  isAcyclic_of_proj_split hJ t ordBC
    (fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂; exacts [h.elim, .inl ⟨rfl, rfl, h⟩, .inr ⟨rfl, rfl, h⟩, h.elim])
    (fun b _ h ↦ by cases b <;> exact (mem_descendantModules_iff.mp h.1).2)
    (fun _ b h ↦ by cases b <;> exact (mem_ancestorModules_iff.mp h.1).2)
    (fun _ _ h ↦ h.2.elim .single fun ⟨h1, h2⟩ ↦ (TransGen.single h1).tail h2)

private lemma transGen_inr_repairedRuleSixUpdateGraph {G : Digraph V} {X : Set V} {J : Digraph ι}
    (hJ : J.IsAcyclic) {t : ι} {X_star : ι → Set V} {X_B X_C : Set V} {ordBC : SplitModuleOrder}
    (a : {i : ι // i ≠ t}) {b : ι} (hab : TransGen J.Adj a.1 b) :
    (∀ hb : b ≠ t, TransGen
      (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr a) (.inr ⟨b, hb⟩)) ∧
    (b = t → ∃ w : {i : ι // i ≠ t}, ReflTransGen
      (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr a) (.inr w) ∧
      J.Adj w.1 t) := by
  let J' := repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC
  induction hab with
  | @single c hac =>
    exact ⟨fun hc ↦ .single ⟨fun h ↦ hJ a.1 (.single (congrArg Subtype.val h ▸ hac)), .inl hac⟩,
      fun hct ↦ ⟨a, .refl, hct ▸ hac⟩⟩
  | @tail c d _ hcd ih =>
    by_cases hct : c = t
    · have htd : J.Adj t d := hct ▸ hcd
      have hdt : d ≠ t := fun hdt ↦ hJ t (.single (hdt ▸ htd))
      obtain ⟨w, haw, hwt⟩ := ih.2 hct
      have hwd : J'.Adj (.inr w) (.inr ⟨d, hdt⟩) :=
        ⟨fun h ↦ by
            have hwd_eq : w.1 = d := congrArg Subtype.val h
            exact hJ w.1 ((TransGen.single hwt).tail (hwd_eq ▸ htd)),
          .inr ⟨hwt, htd⟩⟩
      have had : TransGen J'.Adj (.inr a) (.inr ⟨d, hdt⟩) :=
        (reflTransGen_iff_eq_or_transGen.mp haw).elim (fun h ↦ h ▸ .single hwd) (·.tail hwd)
      exact ⟨fun _ ↦ had, fun h ↦ (hdt h).elim⟩
    · have hac' := ih.1 hct
      exact ⟨fun hdt ↦ hac'.tail
          ⟨fun h ↦ by
              have hcd_eq : c = d := congrArg Subtype.val h
              exact hJ c (.single (hcd_eq ▸ hcd)),
            .inl hcd⟩,
        fun hdt ↦ ⟨⟨c, hct⟩, hac'.to_reflTransGen, hdt ▸ hcd⟩⟩

private lemma transGen_inr_inl_repairedRuleSixUpdateGraph {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} (hJ : IsModuleOrderingGraph G X X_star J) {t : ι}
    {X_B X_C : Set V} (hBX : X_B ⊆ X) (hCX : X_C ⊆ X) (ht : X_star t = X_B ∪ X_C)
    (ordBC : SplitModuleOrder) (m : {i : ι // i ≠ t}) (b : Bool)
    (hne : (paramInter G X (X_star m.1) (splitModuleMap t X_star X_B X_C (.inl b))).Nonempty) :
    TransGen (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr m) (.inl b) ∨
      TransGen (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inl b) (.inr m) := by
  classical
  obtain ⟨θ, hθ⟩ := hne
  have hθ_mod :
      (moduleInter G X (X_star m.1) (splitModuleMap t X_star X_B X_C (.inl b))).Nonempty :=
    ⟨θ, hθ.1⟩
  have hθ_t : (paramInter G X (X_star m.1) (X_star t)).Nonempty := ⟨θ, ⟨hθ.1.1, by
    rw [ht, ruleOneModule_union hBX hCX]
    cases b <;> [exact .inl hθ.1.2; exact .inr hθ.1.2]⟩, hθ.2⟩
  let g := repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC
  rcases hJ.2 m.2 hθ_t with hpath | hpath
  · left; have hmA : m.1 ∈ ancestorModules J t := mem_ancestorModules_iff.mpr ⟨m.2, hpath⟩
    cases ordBC <;> cases b <;> try exact .single ⟨hmA, hθ_mod⟩
    · by_cases hMB : (moduleInter G X (X_star m.1) X_B).Nonempty
      · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
            (.inr m) (.inl false) := ⟨hmA, hMB⟩
        have h2 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
            (.inl false) (.inl true) := rfl
        exact (TransGen.single h1).tail h2
      · exact .single ⟨hmA, Set.not_nonempty_iff_eq_empty.mp hMB, hθ_mod⟩
    · by_cases hMC : (moduleInter G X (X_star m.1) X_C).Nonempty
      · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
            (.inr m) (.inl true) := ⟨hmA, hMC⟩
        have h2 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
            (.inl true) (.inl false) := rfl
        exact (TransGen.single h1).tail h2
      · exact .single ⟨hmA, Set.not_nonempty_iff_eq_empty.mp hMC, hθ_mod⟩
  · right; have hmD : m.1 ∈ descendantModules J t := mem_descendantModules_iff.mpr ⟨m.2, hpath⟩
    cases ordBC <;> cases b <;> try exact .single ⟨hmD, hθ_mod⟩
    · by_cases hMC : (moduleInter G X (X_star m.1) X_C).Nonempty
      · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
            (.inl false) (.inl true) := rfl
        have h2 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
            (.inl true) (.inr m) := ⟨hmD, hMC⟩
        exact (TransGen.single h1).tail h2
      · exact .single ⟨hmD, Set.not_nonempty_iff_eq_empty.mp hMC, hθ_mod⟩
    · by_cases hMB : (moduleInter G X (X_star m.1) X_B).Nonempty
      · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
            (.inl true) (.inl false) := rfl
        have h2 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
            (.inl false) (.inr m) := ⟨hmD, hMB⟩
        exact (TransGen.single h1).tail h2
      · exact .single ⟨hmD, Set.not_nonempty_iff_eq_empty.mp hMB, hθ_mod⟩

/-- Splitting `X_star t = X_B ∪ X_C` (`X_B ⊆ X`, `X_C ⊆ X`) under `repairedRuleSixUpdateGraph`
preserves `IsModuleOrderingGraph` whenever shared parameters between `X_B` and `X_C` imply a
directed internal order `ordBC = .leftToRight ∨ ordBC = .rightToLeft`. -/
theorem IsModuleOrderingGraph.repairedRuleSixUpdateGraph {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} (hJ : IsModuleOrderingGraph G X X_star J) (t : ι)
    {X_B X_C : Set V} (hBX : X_B ⊆ X) (hCX : X_C ⊆ X) (ht : X_star t = X_B ∪ X_C)
    {ordBC : SplitModuleOrder}
    (hBC : (paramInter G X X_B X_C).Nonempty → ordBC = .leftToRight ∨ ordBC = .rightToLeft) :
    IsModuleOrderingGraph G X (splitModuleMap t X_star X_B X_C)
      (Papers.arxiv_2211_03274.repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC) := by
  refine ⟨IsAcyclic.repairedRuleSixUpdateGraph hJ.1 t X_star X_B X_C ordBC, fun u v huv hne ↦ ?_⟩
  rcases u with b₁ | i <;> rcases v with b₂ | j
  · cases b₁ <;> cases b₂
    · exact (huv rfl).elim
    · exact (hBC hne).elim (fun h ↦ .inl (.single h)) (fun h ↦ .inr (.single h))
    · rw [splitModuleMap, splitModuleMap, paramInter_comm] at hne
      exact (hBC hne).elim (fun h ↦ .inr (.single h)) (fun h ↦ .inl (.single h))
    · exact (huv rfl).elim
  · rw [paramInter_comm] at hne
    exact (transGen_inr_inl_repairedRuleSixUpdateGraph hJ hBX hCX ht ordBC j b₁ hne).symm
  · exact transGen_inr_inl_repairedRuleSixUpdateGraph hJ hBX hCX ht ordBC i b₂ hne
  · have hij : i.1 ≠ j.1 := fun h ↦ huv (congrArg Sum.inr (Subtype.ext h))
    exact (hJ.2 hij hne).elim
      (fun hp ↦ .inl ((transGen_inr_repairedRuleSixUpdateGraph hJ.1 i hp).1 j.2))
      (fun hp ↦ .inr ((transGen_inr_repairedRuleSixUpdateGraph hJ.1 j hp).1 i.2))

end RuleSix

section OrderingGraphSets
variable {V ι : Type*}

/-- When `X_A, X_B, X_C, X_E ⊆ X` and `paramInter G X X_B X_D = ∅`, removing `X_B` from the
conditioning union leaves `paramDiff G X X_D` unchanged:
$\Theta_{D \setminus (A \cup C \cup E)} = \Theta_{D \setminus (A \cup (B \cup C) \cup E)}$. -/
theorem paramDiff_D_eq_of_paramInter_B_D_eq_empty {G : Digraph V}
    {X X_A X_B X_C X_D X_E : Set V} (hA : X_A ⊆ X) (hB : X_B ⊆ X) (hC : X_C ⊆ X) (hE : X_E ⊆ X)
    (hBD : paramInter G X X_B X_D = ∅) :
    paramDiff G X X_D (X_A ∪ X_C ∪ X_E) = paramDiff G X X_D (X_A ∪ (X_B ∪ X_C) ∪ X_E) := by
  ext u; have hnotBD : u ∉ paramInter G X X_B X_D := by simp [hBD]
  simp only [mem_paramDiff_iff, mem_moduleDiff_iff,
    ruleOneModule_union (Set.union_subset hA hC) hE, ruleOneModule_union hA hC,
    ruleOneModule_union (Set.union_subset hA (Set.union_subset hB hC)) hE,
    ruleOneModule_union hA (Set.union_subset hB hC), ruleOneModule_union hB hC, Set.mem_union]
  simp only [mem_paramInter_iff, mem_moduleInter_iff] at hnotBD; tauto

/-- Union $\bigcup_{j \in \mathrm{an}_J(i)} \Psi_j$ of all module variables belonging to ancestor
modules of `i` in `J`. -/
def ancestorModuleVars (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V) (i : ι) :
    Set V := ⋃ j ∈ ancestorModules J i, ruleOneModule G X (X_star j)
lemma ancestorModuleVars_def (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V)
    (i : ι) : ancestorModuleVars G X J X_star i =
      ⋃ j ∈ ancestorModules J i, ruleOneModule G X (X_star j) := rfl
@[simp, grind =] theorem mem_ancestorModuleVars_iff {G : Digraph V} {X : Set V} {J : Digraph ι}
    {X_star : ι → Set V} {i : ι} {u : V} : u ∈ ancestorModuleVars G X J X_star i ↔
      ∃ j ∈ ancestorModules J i, u ∈ ruleOneModule G X (X_star j) := by
  simp [ancestorModuleVars_def]
/-- Exclusive parameter increment $\Theta_{i \setminus \mathrm{an}_J(i)}$ of module `i` relative to
its ancestor modules in `J`. -/
def orderingGraphParamDiff (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V)
    (i : ι) : Set V := ruleOneParams G X (X_star i) \ ancestorModuleVars G X J X_star i
lemma orderingGraphParamDiff_def (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V)
    (i : ι) : orderingGraphParamDiff G X J X_star i =
      ruleOneParams G X (X_star i) \ ancestorModuleVars G X J X_star i := rfl
@[simp, grind =] theorem mem_orderingGraphParamDiff_iff {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} {i : ι} {u : V} :
    u ∈ orderingGraphParamDiff G X J X_star i ↔
      u ∈ ruleOneParams G X (X_star i) ∧ u ∉ ancestorModuleVars G X J X_star i := .rfl
/-- Shared ancestor parameter set $\Theta_{i \cap \mathrm{an}_J(i)}$ of module `i` with its
ancestor modules in `J`. -/
def orderingGraphParamInter (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V)
    (i : ι) : Set V := ruleOneParams G X (X_star i) ∩ ancestorModuleVars G X J X_star i
lemma orderingGraphParamInter_def (G : Digraph V) (X : Set V) (J : Digraph ι) (X_star : ι → Set V)
    (i : ι) : orderingGraphParamInter G X J X_star i =
      ruleOneParams G X (X_star i) ∩ ancestorModuleVars G X J X_star i := rfl
@[simp, grind =] theorem mem_orderingGraphParamInter_iff {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} {i : ι} {u : V} :
    u ∈ orderingGraphParamInter G X J X_star i ↔
      u ∈ ruleOneParams G X (X_star i) ∧ u ∈ ancestorModuleVars G X J X_star i := .rfl
/-- External parameter set $\Theta_S = (\bigcup_i \Psi_i)^\mathsf{c} \cap X^\mathsf{c}$ outside all
modules in `X_star`. -/
def orderingGraphComplParams (G : Digraph V) (X : Set V) (X_star : ι → Set V) : Set V :=
  (⋃ i : ι, ruleOneModule G X (X_star i))ᶜ ∩ Xᶜ
lemma orderingGraphComplParams_def (G : Digraph V) (X : Set V) (X_star : ι → Set V) :
    orderingGraphComplParams G X X_star = (⋃ i : ι, ruleOneModule G X (X_star i))ᶜ ∩ Xᶜ := rfl
@[simp, grind =] theorem mem_orderingGraphComplParams_iff {G : Digraph V} {X : Set V}
    {X_star : ι → Set V} {u : V} : u ∈ orderingGraphComplParams G X X_star ↔
      u ∉ ⋃ i : ι, ruleOneModule G X (X_star i) ∧ u ∉ X := .rfl

/-- On any finite acyclic digraph `J`, the module parameter increments
`orderingGraphParamDiff G X J X_star i` together with `orderingGraphComplParams G X X_star` cover
`Xᶜ`. -/
theorem iUnion_orderingGraphParamDiff_union_compl_eq [Finite ι] {G : Digraph V} {X : Set V}
    {J : Digraph ι} (hJ : J.IsAcyclic) (X_star : ι → Set V) :
    (⋃ i : ι, orderingGraphParamDiff G X J X_star i) ∪
      orderingGraphComplParams G X X_star = Xᶜ := by
  ext u
  simp only [Set.mem_union, Set.mem_iUnion, mem_orderingGraphParamDiff_iff,
    mem_orderingGraphComplParams_iff, Set.mem_compl_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hi, _⟩ ↦ hi.2) (fun h ↦ h.2), fun huX ↦ ?_⟩
  by_cases hmem : ∃ i : ι, u ∈ ruleOneModule G X (X_star i)
  · left
    let Jtc : Digraph ι := ⟨fun a b ↦ TransGen J.Adj b a⟩
    have hJtc : Jtc.IsAcyclic := by
      have htrans : ∀ {a b : ι}, TransGen Jtc.Adj a b → TransGen J.Adj b a := fun ht ↦ by
        induction ht with | single h => exact h | tail _ h ih => exact h.trans ih
      exact fun a ha ↦ hJ a (htrans ha)
    set S : Set ι := {i : ι | u ∈ ruleOneParams G X (X_star i)}
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hmem; exact ⟨i, mem_ruleOneParams_iff.mpr ⟨hi, huX⟩⟩
    have : Nonempty S := hSne.to_subtype
    obtain ⟨⟨i₀, hi₀⟩, hsink⟩ := (hJtc.induce S).exists_isSink
    refine ⟨i₀, hi₀, ?_⟩; rw [mem_ancestorModuleVars_iff]; rintro ⟨j, hj_anc, hj_mod⟩
    exact hsink.not_adj ⟨j, mem_ruleOneParams_iff.mpr ⟨hj_mod, huX⟩⟩
      (Digraph.induce_adj.mpr (mem_ancestorModules_iff.mp hj_anc).2)
  · exact .inr ⟨by simpa using hmem, huX⟩

/-- Whenever `J` satisfies `IsModuleOrderingGraph G X X_star J`, the parameter increments
`orderingGraphParamDiff G X J X_star` are pairwise disjoint. -/
theorem pairwise_disjoint_orderingGraphParamDiff {G : Digraph V} {X : Set V} {J : Digraph ι}
    {X_star : ι → Set V} (hJ : IsModuleOrderingGraph G X X_star J) :
    Pairwise (Function.onFun Disjoint (orderingGraphParamDiff G X J X_star)) := by
  intro i j hij; refine Set.disjoint_left.mpr fun u hui huj ↦ ?_
  have hne : (paramInter G X (X_star i) (X_star j)).Nonempty :=
    ⟨u, mem_paramInter_iff.mpr ⟨mem_moduleInter_iff.mpr ⟨hui.1.1, huj.1.1⟩, hui.1.2⟩⟩
  rcases hJ.2 hij hne with hpath | hpath
  · exact huj.2 (mem_ancestorModuleVars_iff.mpr ⟨i, mem_ancestorModules_iff.mpr ⟨hij, hpath⟩,
      hui.1.1⟩)
  · exact hui.2 (mem_ancestorModuleVars_iff.mpr ⟨j, mem_ancestorModules_iff.mpr ⟨hij.symm, hpath⟩,
      huj.1.1⟩)

end OrderingGraphSets

/-- Enumeration of the eight grouped post-split configurations of $(A, B, C, D, E)$ after splitting
target module $T$ into $B$ and $C$. -/
inductive SequentialSplitCase : Type
  | /-- $B$ and $C$ unordered conditional on $A$, with $D$ a child of both $B$ and $C$. -/
    case1_unorderedBC_bothToD
  | /-- $B$ and $C \cup D$ unordered conditional on $A$. -/ case2_unorderedBC_CtoD
  | /-- $A \cup B$ and $C$ unordered, with $D$ a child of both $B$ and $C$. -/
    case3_unorderedAB_C_bothToD
  | /-- $A \cup B$ and $C \cup D$ unordered. -/ case4_unorderedAB_CD
  | /-- $A \cup B \cup D$ and $C$ unordered. -/ case5_unorderedABD_C
  | /-- $A$ and $B$ unordered, both parents of $C$. -/ case6_unorderedAB_toC
  | /-- $C$ a child of $B$, with $D$ a child of both $B$ and $C$. -/ case7_chainBC_bothToD
  | /-- $C$ a child of $B$, with $C$ and $D$ unordered conditional on $B$. -/
    case8_chainBC_unorderedCD
  deriving DecidableEq

namespace DAGMarkovModel

private lemma measurable_updateSlice_prod {V : Type*} {Ω : V → Type*}
    [∀ v, MeasurableSpace (Ω v)] {S : Set V} :
    Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ updateSlice S p.1 p.2) := by
  rw [measurable_pi_iff]; intro v; by_cases hv : v ∈ S
  · simpa [hv] using
      (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.2 ⟨v, hv⟩ from
        (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_snd)
  · simpa [hv] using
      (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.1 v from
        (measurable_pi_apply v).comp measurable_fst)

section SequentialCutModels
variable {V ι : Type*} {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)] [Fintype V]

/-- Grouped cut posterior density over `(A, T, D, E)` prior to splitting module $T$, multiplying
the external parameter factor by conditional module posteriors for $D$, $E$, $T$, and $A$. -/
noncomputable def preSplitGroupedCut (M : DAGMarkovModel G Ω) (X X_A X_T X_D X_E : Set V)
    (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd ((ruleOneModule G X (X_A ∪ X_T ∪ X_D ∪ X_E))ᶜ ∩ Xᶜ) x *
    M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_T ∪ X_E) X_D) x *
    M.moduleCondPosterior X X_E (paramInter G X X_A X_E) x *
    M.moduleCondPosterior X X_T (paramInter G X X_A X_T) x * M.modulePosterior X X_A x

lemma preSplitGroupedCut_def (M : DAGMarkovModel G Ω) (X X_A X_T X_D X_E : Set V)
    (x : ∀ v, Ω v) :
    M.preSplitGroupedCut X X_A X_T X_D X_E x =
      M.subFactorProd ((ruleOneModule G X (X_A ∪ X_T ∪ X_D ∪ X_E))ᶜ ∩ Xᶜ) x *
        M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_T ∪ X_E) X_D) x *
        M.moduleCondPosterior X X_E (paramInter G X X_A X_E) x *
        M.moduleCondPosterior X X_T (paramInter G X X_A X_T) x * M.modulePosterior X X_A x := rfl

/-- Grouped cut posterior density over `(A, B, C, D, E)` after splitting module $T$ into $B$ and
$C$ across each `SequentialSplitCase`. -/
noncomputable def sequentialSplitCut (M : DAGMarkovModel G Ω) (X X_A X_B X_C X_D X_E : Set V)
    (c : SequentialSplitCase) (x : ∀ v, Ω v) : ℝ :=
  let fS := M.subFactorProd ((ruleOneModule G X (X_A ∪ X_B ∪ X_C ∪ X_D ∪ X_E))ᶜ ∩ Xᶜ) x
  let fE := M.moduleCondPosterior X X_E (paramInter G X X_A X_E) x
  let fA := M.modulePosterior X X_A x
  let fD_ABC := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_B ∪ X_C ∪ X_E) X_D) x
  let fD_AC := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_C ∪ X_E) X_D) x
  let fD_AB := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_B ∪ X_E) X_D) x
  let fB_A := M.moduleCondPosterior X X_B (paramInter G X X_A X_B) x
  let fB := M.modulePosterior X X_B x
  let fC_A := M.moduleCondPosterior X X_C (paramInter G X X_A X_C) x
  let fC_AB := M.moduleCondPosterior X X_C (paramInter G X (X_A ∪ X_B) X_C) x
  let fC := M.modulePosterior X X_C x
  match c with
  | .case1_unorderedBC_bothToD => fS * fD_ABC * fE * fC_A * fB_A * fA
  | .case2_unorderedBC_CtoD => fS * fD_AC * fE * fC_A * fB_A * fA
  | .case3_unorderedAB_C_bothToD => fS * fD_ABC * fE * fC * fB_A * fA
  | .case4_unorderedAB_CD => fS * fD_AC * fE * fC * fB_A * fA
  | .case5_unorderedABD_C => fS * fD_AB * fE * fC * fB_A * fA
  | .case6_unorderedAB_toC => fS * fD_ABC * fE * fC_AB * fB * fA
  | .case7_chainBC_bothToD => fS * fD_ABC * fE * fC_AB * fB_A * fA
  | .case8_chainBC_unorderedCD => fS * fD_AB * fE * fC_AB * fB_A * fA

lemma sequentialSplitCut_def (M : DAGMarkovModel G Ω) (X X_A X_B X_C X_D X_E : Set V)
    (c : SequentialSplitCase) (x : ∀ v, Ω v) :
    M.sequentialSplitCut X X_A X_B X_C X_D X_E c x =
      let fS := M.subFactorProd ((ruleOneModule G X (X_A ∪ X_B ∪ X_C ∪ X_D ∪ X_E))ᶜ ∩ Xᶜ) x
      let fE := M.moduleCondPosterior X X_E (paramInter G X X_A X_E) x
      let fA := M.modulePosterior X X_A x
      let fD_ABC := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_B ∪ X_C ∪ X_E) X_D) x
      let fD_AC := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_C ∪ X_E) X_D) x
      let fD_AB := M.moduleCondPosterior X X_D (paramInter G X (X_A ∪ X_B ∪ X_E) X_D) x
      let fB_A := M.moduleCondPosterior X X_B (paramInter G X X_A X_B) x
      let fB := M.modulePosterior X X_B x
      let fC_A := M.moduleCondPosterior X X_C (paramInter G X X_A X_C) x
      let fC_AB := M.moduleCondPosterior X X_C (paramInter G X (X_A ∪ X_B) X_C) x
      let fC := M.modulePosterior X X_C x
      match c with
      | .case1_unorderedBC_bothToD => fS * fD_ABC * fE * fC_A * fB_A * fA
      | .case2_unorderedBC_CtoD => fS * fD_AC * fE * fC_A * fB_A * fA
      | .case3_unorderedAB_C_bothToD => fS * fD_ABC * fE * fC * fB_A * fA
      | .case4_unorderedAB_CD => fS * fD_AC * fE * fC * fB_A * fA
      | .case5_unorderedABD_C => fS * fD_AB * fE * fC * fB_A * fA
      | .case6_unorderedAB_toC => fS * fD_ABC * fE * fC_AB * fB * fA
      | .case7_chainBC_bothToD => fS * fD_ABC * fE * fC_AB * fB_A * fA
      | .case8_chainBC_unorderedCD => fS * fD_AB * fE * fC_AB * fB_A * fA := rfl

/-- Per-module conditional posterior density factor
$p(\Theta_{i \setminus \mathrm{an}_J(i)} \mid \Theta_{i \cap \mathrm{an}_J(i)}, X_i)$ associated
with module `i` in `J`. -/
noncomputable def orderingGraphCutFactor (M : DAGMarkovModel G Ω) (X : Set V) (J : Digraph ι)
    (X_star : ι → Set V) (i : ι) (x : ∀ v, Ω v) : ℝ :=
  M.moduleCondPosterior X (X_star i) (orderingGraphParamInter G X J X_star i) x
lemma orderingGraphCutFactor_def (M : DAGMarkovModel G Ω) (X : Set V) (J : Digraph ι)
    (X_star : ι → Set V) (i : ι) (x : ∀ v, Ω v) :
    M.orderingGraphCutFactor X J X_star i x =
      M.moduleCondPosterior X (X_star i) (orderingGraphParamInter G X J X_star i) x := rfl

/-- Ungrouped ordering-graph cut posterior density $p_J(\Theta \mid X)$, multiplying the external
parameter factor `M.subFactorProd (orderingGraphComplParams G X X_star) x` by the product of
`M.orderingGraphCutFactor X J X_star i x` over `i : ι`. -/
noncomputable def orderingGraphCutProd [Fintype ι] (M : DAGMarkovModel G Ω) (X : Set V)
    (J : Digraph ι) (X_star : ι → Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (orderingGraphComplParams G X X_star) x *
    ∏ i : ι, M.orderingGraphCutFactor X J X_star i x
lemma orderingGraphCutProd_def [Fintype ι] (M : DAGMarkovModel G Ω) (X : Set V) (J : Digraph ι)
    (X_star : ι → Set V) (x : ∀ v, Ω v) :
    M.orderingGraphCutProd X J X_star x =
      M.subFactorProd (orderingGraphComplParams G X X_star) x *
        ∏ i : ι, M.orderingGraphCutFactor X J X_star i x := rfl

/-- Literal product $\prod_i p(\Theta_{i \setminus \mathrm{an}_J(i)} \mid \Theta_{i \cap
\mathrm{an}_J(i)}, X_i)$ of per-module cut factors omitting the external parameter factor on
`orderingGraphComplParams G X X_star`. -/
noncomputable def literalOrderingGraphCutProd [Fintype ι] (M : DAGMarkovModel G Ω) (X : Set V)
    (J : Digraph ι) (X_star : ι → Set V) (x : ∀ v, Ω v) : ℝ :=
  ∏ i : ι, M.orderingGraphCutFactor X J X_star i x
lemma literalOrderingGraphCutProd_def [Fintype ι] (M : DAGMarkovModel G Ω) (X : Set V)
    (J : Digraph ι) (X_star : ι → Set V) (x : ∀ v, Ω v) :
    M.literalOrderingGraphCutProd X J X_star x =
      ∏ i : ι, M.orderingGraphCutFactor X J X_star i x := rfl

/-- When `ancestorModules J i = ∅`, `M.orderingGraphCutFactor X J X_star i x` reduces to the
unconditional module posterior `M.modulePosterior X (X_star i) x`. -/
theorem orderingGraphCutFactor_of_ancestorModules_eq_empty (M : DAGMarkovModel G Ω) {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} {i : ι} (h : ancestorModules J i = ∅) (x : ∀ v, Ω v) :
    M.orderingGraphCutFactor X J X_star i x = M.modulePosterior X (X_star i) x := by
  have hanc : ancestorModuleVars G X J X_star i = ∅ := by simp [ancestorModuleVars_def, h]
  have hinter : orderingGraphParamInter G X J X_star i = ∅ := by
    simp [orderingGraphParamInter_def, hanc]
  rw [orderingGraphCutFactor_def, hinter, M.moduleCondPosterior_empty]

private lemma measurable_marginalize_of_nonneg (M : DAGMarkovModel G Ω) (S : Set V)
    {g : (∀ v, Ω v) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) :
    Measurable (M.marginalize S g) := by
  have heq : M.marginalize S g = fun x ↦ (∫⁻ y : (∀ v : S, Ω v.1),
      ENNReal.ofReal (g (updateSlice S x y)) ∂(M.sliceMeasure S)).toReal := funext fun x ↦ by
    rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ hg_nn _) (hg_m.comp (measurable_updateSlice S x)).aestronglyMeasurable]
  rw [heq]; exact (Measurable.lintegral_prod_right
    ((hg_m.comp measurable_updateSlice_prod).ennreal_ofReal)).ennreal_toReal
private lemma moduleCondPosterior_measurable (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V) :
    Measurable (M.moduleCondPosterior X X_star Θ_fix) :=
  (M.subFactorProd_measurable _).div
    (M.measurable_marginalize_of_nonneg _ (M.subFactorProd_measurable _) (M.subFactorProd_nonneg _))
private lemma moduleCondPosterior_nonneg (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V)
    (x : ∀ v, Ω v) : 0 ≤ M.moduleCondPosterior X X_star Θ_fix x :=
  div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)
private lemma lintegral_moduleCondPosterior_eq_one (M : DAGMarkovModel G Ω)
    {X X_star Θ_fix : Set V} {x : ∀ v, Ω v} (hZ : M.moduleCondNorm X X_star Θ_fix x ≠ 0) :
    (∫⁻ y : (∀ v : ↥(ruleOneParams G X X_star \ Θ_fix), Ω v.1),
      ENNReal.ofReal (M.moduleCondPosterior X X_star Θ_fix
        (updateSlice (ruleOneParams G X X_star \ Θ_fix) x y))
      ∂(M.sliceMeasure (ruleOneParams G X X_star \ Θ_fix))) = 1 := by
  have h1 := M.marginalize_moduleCondPosterior_eq_one hZ
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y ↦ M.moduleCondPosterior_nonneg X X_star Θ_fix _)
    ((M.moduleCondPosterior_measurable X X_star Θ_fix).comp
      (measurable_updateSlice _ x)).aestronglyMeasurable] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1
private lemma lintegral_updateSlice_mul_eq_of_indep (M : DAGMarkovModel G Ω) {S T : Set V}
    (hST : Disjoint S T) {f g : (∀ v, Ω v) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_indep : ∀ {z₁ z₂}, (∀ v ∉ T, z₁ v = z₂ v) → f z₁ = f z₂)
    (hg_one : ∀ z, (∫⁻ u : (∀ v : T, Ω v.1),
      ENNReal.ofReal (g (updateSlice T z u)) ∂(M.sliceMeasure T)) = 1) (x : ∀ v, Ω v) :
    (∫⁻ w : (∀ v : ↥(S ∪ T), Ω v.1),
      ENNReal.ofReal (f (updateSlice (S ∪ T) x w) * g (updateSlice (S ∪ T) x w))
      ∂(M.sliceMeasure (S ∪ T))) =
      ∫⁻ y : (∀ v : S, Ω v.1), ENNReal.ofReal (f (updateSlice S x y)) ∂(M.sliceMeasure S) := by
  have hfg : Measurable (fun z ↦ ENNReal.ofReal (f z * g z)) := (hf_m.mul hg_m).ennreal_ofReal
  rw [M.lintegral_updateSlice_union hST hfg]; refine lintegral_congr fun y ↦ ?_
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

private lemma lintegral_orderingGraphCutProd_finset (M : DAGMarkovModel G Ω)
    {X : Set V} {J : Digraph ι} {X_star : ι → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hJ : IsModuleOrderingGraph G X X_star J)
    (hZ : ∀ i z, M.moduleCondNorm X (X_star i) (orderingGraphParamInter G X J X_star i) z ≠ 0) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → (∀ i ∈ S, ∀ j, J.Adj j i → j ∈ S) → ∀ x : ∀ v, Ω v,
      (∫⁻ u : (∀ v : ↥(⋃ i ∈ S, orderingGraphParamDiff G X J X_star i), Ω v.1),
        ENNReal.ofReal (∏ i ∈ S, M.orderingGraphCutFactor X J X_star i
          (updateSlice (⋃ i ∈ S, orderingGraphParamDiff G X J X_star i) x u))
        ∂(M.sliceMeasure (⋃ i ∈ S, orderingGraphParamDiff G X J X_star i))) = 1 := by
  classical
  intro n; induction n with
  | zero =>
    intro S hcard _ x; have hS := Finset.card_eq_zero.mp hcard; subst hS
    rw [show (⋃ i ∈ (∅ : Finset ι), orderingGraphParamDiff G X J X_star i) = ∅ by simp]
    have h1 := M.marginalize_empty (fun _ ↦ (1 : ℝ)) x
    rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ zero_le_one)
      aestronglyMeasurable_const] at h1
    simpa using (ENNReal.toReal_eq_one_iff _).mp h1
  | succ k ih =>
    intro S hcard hclosed x
    have : Nonempty (↑S : Set ι) :=
      (Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))).to_subtype
    obtain ⟨⟨s, hsS⟩, hsink⟩ := (hJ.1.induce (↑S : Set ι)).exists_isSink
    have hsS' : s ∈ S := Finset.mem_coe.mp hsS
    set S' : Finset ι := S.erase s
    have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hsS', hcard, Nat.succ_sub_one]
    have hclosed' : ∀ i ∈ S', ∀ j, J.Adj j i → j ∈ S' := fun i hi j hji ↦
      Finset.mem_erase.mpr ⟨fun hjs ↦ hsink.not_adj ⟨i, Finset.mem_of_mem_erase hi⟩
        (Digraph.induce_adj.mpr (hjs ▸ hji)), hclosed i (Finset.mem_of_mem_erase hi) j hji⟩
    have hclosed_trans : ∀ {a b : ι}, TransGen J.Adj a b → b ∈ S → a ∈ S := fun hab ↦ by
      induction hab with
      | single h => exact fun hb ↦ hclosed _ hb _ h
      | tail _ h ih_t => exact fun hc ↦ ih_t (hclosed _ hc _ h)
    have hU_split : (⋃ i ∈ S', orderingGraphParamDiff G X J X_star i) ∪
        orderingGraphParamDiff G X J X_star s =
        ⋃ i ∈ S, orderingGraphParamDiff G X J X_star i := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, S', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun ⟨i, ⟨_, hi⟩, hu⟩ ↦ ⟨i, hi, hu⟩) (fun hu ↦ ⟨s, hsS', hu⟩),
        fun ⟨i, hi, hu⟩ ↦ if his : i = s then .inr (his ▸ hu) else .inl ⟨i, ⟨his, hi⟩, hu⟩⟩
    have hdisj : Disjoint (⋃ i ∈ S', orderingGraphParamDiff G X J X_star i)
        (orderingGraphParamDiff G X J X_star s) :=
      Set.disjoint_left.mpr fun u huS' hus ↦ by
        simp only [Set.mem_iUnion] at huS'; obtain ⟨i, hiS', hui⟩ := huS'
        exact Set.disjoint_left.mp
          (pairwise_disjoint_orderingGraphParamDiff hJ (Finset.ne_of_mem_erase hiS')) hui hus
    have hprod_eq : ∀ z, (∏ i ∈ S, M.orderingGraphCutFactor X J X_star i z) =
        (∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z) *
          M.orderingGraphCutFactor X J X_star s z := fun z ↦ by
      rw [← Finset.mul_prod_erase S _ hsS', mul_comm]
    simp_rw [hprod_eq]; rw [← hU_split]
    have hf_m : Measurable (fun z ↦ ∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z) :=
      Finset.measurable_prod S' fun i _ ↦ M.moduleCondPosterior_measurable _ _ _
    have hf_nn : ∀ z, 0 ≤ ∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z := fun z ↦
      Finset.prod_nonneg fun i _ ↦ M.moduleCondPosterior_nonneg _ _ _ z
    have hf_indep : ∀ {z₁ z₂},
        (∀ v ∉ orderingGraphParamDiff G X J X_star s, z₁ v = z₂ v) →
        (∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z₁) =
          ∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z₂ := fun hz ↦
      Finset.prod_congr rfl fun i hiS' ↦ M.moduleCondPosterior_congr (hX i) fun v hv_mod ↦
        hz v fun hvs ↦ by
          have his : i ≠ s := Finset.ne_of_mem_erase hiS'
          have hiS : i ∈ S := Finset.mem_of_mem_erase hiS'
          have hne : (paramInter G X (X_star i) (X_star s)).Nonempty :=
            ⟨v, mem_paramInter_iff.mpr ⟨mem_moduleInter_iff.mpr ⟨hv_mod, hvs.1.1⟩, hvs.1.2⟩⟩
          rcases hJ.2 his hne with hpath | hpath
          · exact hvs.2 (mem_ancestorModuleVars_iff.mpr
              ⟨i, mem_ancestorModules_iff.mpr ⟨his, hpath⟩, hv_mod⟩)
          · cases hpath using TransGen.head_induction_on with
            | single hsi => exact hsink.not_adj ⟨i, hiS⟩ (Digraph.induce_adj.mpr hsi)
            | @head _ k hsk hki =>
              exact hsink.not_adj ⟨k, hclosed_trans hki hiS⟩ (Digraph.induce_adj.mpr hsk)
    have hs_eq : orderingGraphParamDiff G X J X_star s =
        ruleOneParams G X (X_star s) \ orderingGraphParamInter G X J X_star s := by
      ext u; simp only [Set.mem_sdiff, mem_orderingGraphParamInter_iff,
        mem_orderingGraphParamDiff_iff]; tauto
    have hg_one : ∀ z, (∫⁻ u : (∀ v : ↥(orderingGraphParamDiff G X J X_star s), Ω v.1),
        ENNReal.ofReal (M.orderingGraphCutFactor X J X_star s
          (updateSlice (orderingGraphParamDiff G X J X_star s) z u))
        ∂(M.sliceMeasure (orderingGraphParamDiff G X J X_star s))) = 1 := fun z ↦ by
      rw [hs_eq]; exact M.lintegral_moduleCondPosterior_eq_one (hZ s z)
    have hg_m : Measurable (M.orderingGraphCutFactor X J X_star s) :=
      M.moduleCondPosterior_measurable _ _ _
    rw [M.lintegral_updateSlice_mul_eq_of_indep hdisj hf_m hg_m hf_nn hf_indep hg_one]
    exact ih S' hcard' hclosed' x

/-- On any finite acyclic digraph `G` and finite module ordering digraph `J` satisfying
`IsModuleOrderingGraph G X X_star J` with `∀ i, X_star i ⊆ X` and nonvanishing conditional module
normalizers, `M.orderingGraphCutProd X J X_star` integrates to `1` over `Xᶜ`. -/
theorem marginalize_orderingGraphCutProd_eq_one [Fintype ι] (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X : Set V} {J : Digraph ι} {X_star : ι → Set V}
    (hX : ∀ i, X_star i ⊆ X) (hJ : IsModuleOrderingGraph G X X_star J)
    (hZ : ∀ i z, M.moduleCondNorm X (X_star i) (orderingGraphParamInter G X J X_star i) z ≠ 0)
    (x : ∀ v, Ω v) :
    M.marginalize Xᶜ (M.orderingGraphCutProd X J X_star) x = 1 := by
  have hm : Measurable (M.orderingGraphCutProd X J X_star) :=
    (M.subFactorProd_measurable _).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ M.moduleCondPosterior_measurable _ _ _)
  have hnn : ∀ z, 0 ≤ M.orderingGraphCutProd X J X_star z := fun z ↦
    mul_nonneg (M.subFactorProd_nonneg _ z)
      (Finset.prod_nonneg fun i _ ↦ M.moduleCondPosterior_nonneg _ _ _ z)
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
    (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable]
  have hunion : (⋃ i : ι, orderingGraphParamDiff G X J X_star i) ∪
      orderingGraphComplParams G X X_star = Xᶜ :=
    iUnion_orderingGraphParamDiff_union_compl_eq hJ.1 X_star
  have hdisj : Disjoint (⋃ i : ι, orderingGraphParamDiff G X J X_star i)
      (orderingGraphComplParams G X X_star) :=
    Set.disjoint_left.mpr fun u huU huC ↦ by
      simp only [Set.mem_iUnion] at huU; obtain ⟨i, hui⟩ := huU
      exact huC.1 (Set.mem_iUnion.mpr ⟨i, hui.1.1⟩)
  have hcomm : ∀ z, M.orderingGraphCutProd X J X_star z =
      (∏ i : ι, M.orderingGraphCutFactor X J X_star i z) *
        M.subFactorProd (orderingGraphComplParams G X X_star) z := fun z ↦ by
    rw [orderingGraphCutProd_def, mul_comm]
  simp_rw [hcomm]; rw [← hunion]
  have hf_m : Measurable (fun z ↦ ∏ i : ι, M.orderingGraphCutFactor X J X_star i z) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ M.moduleCondPosterior_measurable _ _ _
  have hf_nn : ∀ z, 0 ≤ ∏ i : ι, M.orderingGraphCutFactor X J X_star i z := fun z ↦
    Finset.prod_nonneg fun i _ ↦ M.moduleCondPosterior_nonneg _ _ _ z
  have hf_indep : ∀ {z₁ z₂},
      (∀ v ∉ orderingGraphComplParams G X X_star, z₁ v = z₂ v) →
      (∏ i : ι, M.orderingGraphCutFactor X J X_star i z₁) =
        ∏ i : ι, M.orderingGraphCutFactor X J X_star i z₂ := fun hz ↦
    Finset.prod_congr rfl fun i _ ↦ M.moduleCondPosterior_congr (hX i) fun v hv ↦
      hz v fun hC ↦ hC.1 (Set.mem_iUnion.mpr ⟨i, hv⟩)
  rw [M.lintegral_updateSlice_mul_eq_of_indep hdisj hf_m (M.subFactorProd_measurable _)
    hf_nn hf_indep (fun z ↦ M.lintegral_subFactorProd_eq_one hG _ z)]
  have hU_univ : (⋃ i : ι, orderingGraphParamDiff G X J X_star i) =
      ⋃ i ∈ (Finset.univ : Finset ι), orderingGraphParamDiff G X J X_star i := by simp
  rw [hU_univ, M.lintegral_orderingGraphCutProd_finset hX hJ hZ (Fintype.card ι) Finset.univ
    Finset.card_univ (fun _ _ j _ ↦ Finset.mem_univ j) x, ENNReal.toReal_one]

end SequentialCutModels
end DAGMarkovModel

/-- Concrete 3-vertex discrete uniform `DAGMarkovModel` (`Fin 3`, empty digraph `G`, observable
`X = {1, 2}`, external parameter `0 ∉ X`, two disjoint nonempty modules `X_star 0 = {1}` and
`X_star 1 = {2}`) in which `M.orderingGraphCutProd` integrates to `1` over `Xᶜ` whereas
`M.literalOrderingGraphCutProd` integrates to `2` (`≠ 1`). -/
theorem exists_fin_three_literalOrderingGraphCutProd_integral_ne_one :
    ∃ (G : Digraph (Fin 3)) (X : Set (Fin 3)) (X_star : Fin 2 → Set (Fin 3))
      (J : Digraph (Fin 2)) (M : DAGMarkovModel G (fun _ ↦ Bool)),
      G.IsAcyclic ∧ (∀ i, X_star i ⊆ X) ∧ (⋃ i, X_star i) = X ∧
        Pairwise (Function.onFun Disjoint X_star) ∧ (∀ i, (X_star i).Nonempty) ∧
        IsModuleOrderingGraph G X X_star J ∧ (orderingGraphComplParams G X X_star).Nonempty ∧
        M.marginalize Xᶜ (M.orderingGraphCutProd X J X_star) (fun _ ↦ true) = 1 ∧
        M.marginalize Xᶜ (M.literalOrderingGraphCutProd X J X_star) (fun _ ↦ true) = 2 ∧
        M.marginalize Xᶜ (M.literalOrderingGraphCutProd X J X_star) (fun _ ↦ true) ≠ 1 := by
  let G : Digraph (Fin 3) := ⟨fun _ _ ↦ False⟩
  let X : Set (Fin 3) := {1, 2}
  let X_star : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {1} else {2}
  let J : Digraph (Fin 2) := ⟨fun _ _ ↦ False⟩
  let M : DAGMarkovModel G (fun _ ↦ Bool) :=
    { μ := fun _ ↦ Measure.count
      sigmaFinite := fun _ ↦ inferInstance
      factor := fun _ _ ↦ 1 / 2
      factor_measurable := fun _ ↦ measurable_const
      factor_nonneg := fun _ _ ↦ by norm_num
      factor_congr := fun _ _ _ _ _ ↦ rfl
      factor_lintegral_eq_one := fun _ _ ↦ by
        rw [lintegral_fintype, Fintype.sum_bool]
        simp only [Measure.count_singleton, mul_one,
          ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num }
  have hG : G.IsAcyclic := fun _ hv ↦ by cases hv with | single h => exact h | tail _ h => exact h
  have hcore : ∀ S : Set (Fin 3), ruleOneCore G X S = S := fun S ↦ by
    ext u; simp only [mem_ruleOneCore_iff]
    refine ⟨fun ⟨v, hv, huv⟩ ↦ ?_, fun hu ↦ ⟨u, hu, .refl⟩⟩
    cases huv with
    | refl => exact hv
    | tail _ h => exact ((Digraph.deleteOutEdges_adj _ _ _ _).mp h).2.elim
  have hmod : ∀ S : Set (Fin 3), ruleOneModule G X S = S := fun S ↦ by
    ext u; simp only [mem_ruleOneModule_iff]
    refine ⟨fun ⟨v, hv, huv⟩ ↦ ?_, fun hu ↦ ⟨u, hu, .refl⟩⟩
    cases huv with
    | refl => exact hv
    | tail _ h => exact ((Digraph.deleteInEdges_adj _ _ _ _).mp h).2.elim
  have hsub : ∀ i, X_star i ⊆ X := fun i ↦ by fin_cases i <;> simp [X_star, X]
  have hparams : ∀ i, ruleOneParams G X (X_star i) = ∅ := fun i ↦ by
    ext u; simp only [mem_ruleOneParams_iff, hmod, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun hu ↦ hsub i hu
  have hJ : IsModuleOrderingGraph G X X_star J :=
    ⟨fun _ hu ↦ by cases hu with | single h => exact h | tail _ h => exact h,
      fun i _ _ ⟨u, hu⟩ ↦ by
        have hmem : u ∈ ruleOneParams G X (X_star i) :=
          mem_ruleOneParams_iff.mpr ⟨(mem_paramInter_iff.mp hu).1.1, (mem_paramInter_iff.mp hu).2⟩
        simp [hparams] at hmem⟩
  have hinter : ∀ i, orderingGraphParamInter G X J X_star i = ∅ := fun i ↦ by
    rw [orderingGraphParamInter_def, hparams, Set.empty_inter]
  have hnorm : ∀ i z,
      M.moduleCondNorm X (X_star i) (orderingGraphParamInter G X J X_star i) z = 1 / 2 :=
    fun i z ↦ by
      rw [DAGMarkovModel.moduleCondNorm_def, hparams, hinter, hcore, Set.sdiff_empty,
        Set.sdiff_empty, M.marginalize_empty]
      fin_cases i <;> simp [X_star, M]
  have hfac : ∀ i z, M.orderingGraphCutFactor X J X_star i z = 1 := fun i z ↦ by
    rw [DAGMarkovModel.orderingGraphCutFactor_def, DAGMarkovModel.moduleCondPosterior_def,
      hnorm, hinter, hcore, Set.sdiff_empty]
    have hsub1 : M.subFactorProd (X_star i) z = 1 / 2 := by
      fin_cases i <;> simp [X_star, M]
    rw [hsub1]; change (1 / 2 : ℝ) / (1 / 2) = 1; norm_num
  have hlit : ∀ z, M.literalOrderingGraphCutProd X J X_star z = 1 := fun z ↦ by
    simp [DAGMarkovModel.literalOrderingGraphCutProd_def, hfac]
  have hcompl : Xᶜ = ({0} : Set (Fin 3)) := by ext v; fin_cases v <;> simp [X]
  have h0_compl : (0 : Fin 3) ∈ orderingGraphComplParams G X X_star := by
    simp [mem_orderingGraphComplParams_iff, X_star, hmod, X]
  have hint_lit : M.marginalize Xᶜ (M.literalOrderingGraphCutProd X J X_star) (fun _ ↦ true) =
      2 := by
    rw [hcompl, M.marginalize_congr_fun (g := fun z ↦ 2 * M.subFactorProd {0} z) fun _ ↦ by
        rw [hlit, M.subFactorProd_singleton]; change (1 : ℝ) = 2 * (1 / 2); norm_num,
      M.marginalize_mul_left (fun _ ↦ rfl), M.marginalize_subFactorProd_eq_one hG {0}]
    norm_num
  exact ⟨G, X, X_star, J, M, hG, hsub,
    by ext v; fin_cases v <;> simp [X_star, X, Fin.exists_fin_two],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, X_star],
    fun i ↦ by fin_cases i <;> simp [X_star], hJ, ⟨0, h0_compl⟩,
    M.marginalize_orderingGraphCutProd_eq_one hG hsub hJ (fun _ z ↦ by rw [hnorm]; norm_num) _,
    hint_lit, by rw [hint_lit]; norm_num⟩

end Papers.arxiv_2211_03274
