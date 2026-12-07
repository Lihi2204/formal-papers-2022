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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.ThreeModule
public import Papers.arxiv_2211_03274.SequentialSplit
public import Papers.arxiv_2211_03274.LongitudinalModel

import Mathlib.Tactic.FinCases

/-!
# Sequential Cut Formation Algorithm and Longitudinal Chain Specialization

Formalizes Section 2.6.4 (Algorithm 1) and Section 3.2.1 (`\label{SE3.3}`,
lines 1263–1271) of Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback
within Modularised Bayesian Inference"* (`arXiv:2211.03274v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03274.tailObs`, `Papers.arxiv_2211_03274.tailModule_eq_union_succ`
- `Papers.arxiv_2211_03274.IsCompatibleModuleOrderingGraph`,
  `Papers.arxiv_2211_03274.IsCompatibleModuleOrderingGraph.repairedRuleSixUpdateGraph`,
  `Papers.arxiv_2211_03274.pairwise_disjoint_orderingGraphParamDiff_of_compatible`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalize_orderingGraphCutProd_eq_one_of_compatible`
- `Papers.arxiv_2211_03274.algModuleObs`, `Papers.arxiv_2211_03274.splitFinEquiv`,
  `Papers.arxiv_2211_03274.ruleTwoOrder`,
  `Papers.arxiv_2211_03274.ThreeModuleOrdering.toSplitOrder`,
  `Papers.arxiv_2211_03274.ruleFiveSplitOrder`, `Papers.arxiv_2211_03274.algStepOrder`,
  `Papers.arxiv_2211_03274.initialAlgGraph`, `Papers.arxiv_2211_03274.stepAlgGraphWith`,
  `Papers.arxiv_2211_03274.stepAlgGraph`, `Papers.arxiv_2211_03274.algGraphUpTo`,
  `Papers.arxiv_2211_03274.algFinalGraph`,
  `Papers.arxiv_2211_03274.exists_isRuleFiveOrdering_eq_ruleFiveSplitOrder`,
  `Papers.arxiv_2211_03274.stepAlgGraph_isRuleFiveOrdering`,
  `Papers.arxiv_2211_03274.isCompatibleModuleOrderingGraph_algFinalGraph`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalize_algFinalGraph_orderingGraphCutProd_eq_one`,
  `Papers.arxiv_2211_03274.exists_fin_four_algFinalGraph_fork`,
  `Papers.arxiv_2211_03274.exists_fin_five_algFinalGraph_ruleFive_reversed`
- `Papers.arxiv_2211_03274.longitudinalChainGraph`,
  `Papers.arxiv_2211_03274.isModuleOrderingGraph_longitudinalChainGraph`,
  `Papers.arxiv_2211_03274.orderingGraphCutProd_longitudinalGaussianModel_eq`,
  `Papers.arxiv_2211_03274.marginalize_longitudinalChainGraph_cutProd_eq_one`

## Source correspondence

- `\label{alg1}` (lines 1108–1136): `tailObs`, `tailModule_eq_union_succ`, `algModuleObs`,
  `splitFinEquiv`, `ruleTwoOrder`, `ThreeModuleOrdering.toSplitOrder`, `ruleFiveSplitOrder`,
  `algStepOrder`, `initialAlgGraph`, `stepAlgGraphWith`, `stepAlgGraph`, `algGraphUpTo`,
  `algFinalGraph`, `exists_isRuleFiveOrdering_eq_ruleFiveSplitOrder`,
  `stepAlgGraph_isRuleFiveOrdering`, `isCompatibleModuleOrderingGraph_algFinalGraph`,
  `marginalize_algFinalGraph_orderingGraphCutProd_eq_one`,
  `exists_fin_four_algFinalGraph_fork`, `exists_fin_five_algFinalGraph_ruleFive_reversed`.
- Rule 5.1(a)(ii) fork compatibility & Definition 10 normalization:
  `IsCompatibleModuleOrderingGraph`, `IsCompatibleModuleOrderingGraph.repairedRuleSixUpdateGraph`,
  `pairwise_disjoint_orderingGraphParamDiff_of_compatible`,
  `marginalize_orderingGraphCutProd_eq_one_of_compatible`.
- Section 3.2.1 (`\label{SE3.3}`, lines 1263–1271): `longitudinalChainGraph`,
  `ancestorModules_longitudinalChainGraph`, `isModuleOrderingGraph_longitudinalChainGraph`,
  `orderingGraphParamInter_longitudinal_zero`/`_pos`, `orderingGraphParamDiff_longitudinal`,
  `orderingGraphComplParams_longitudinal`, `orderingGraphCutProd_longitudinalGaussianModel_eq`,
  `marginalize_longitudinalChainGraph_cutProd_eq_one`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2211_03274
open Finset MeasureTheory Relation
open scoped ENNReal

-- 1. Tail observables and tail module splitting
section TailObservables
variable {V : Type*}

/-- Suffix union $X^\ast_{(k+1,\dots,s)} = \bigcup_{i \ge k} X^\ast_i$ of tail observables. -/
def tailObs {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) : Set V :=
  ⋃ (i : Fin s) (_ : k ≤ i.val), X_star i
theorem tailObs_def {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) :
    tailObs X_star k = ⋃ (i : Fin s) (_ : k ≤ i.val), X_star i := (rfl)
@[simp, grind =] theorem mem_tailObs_iff {s : ℕ} {X_star : Fin s → Set V} {k : ℕ} {v : V} :
    v ∈ tailObs X_star k ↔ ∃ i : Fin s, k ≤ i.val ∧ v ∈ X_star i := by simp [tailObs_def]
/-- Every tail slice `tailObs X_star k` lies in `X` when all `X_star i ⊆ X`. -/
theorem tailObs_subset {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (k : ℕ) : tailObs X_star k ⊆ X := fun _ hv ↦
  let ⟨i, _, hvi⟩ := mem_tailObs_iff.mp hv; hX i hvi
/-- Tail splitting $X^\ast_{(k,\dots,s)} = X^\ast_k \cup X^\ast_{(k+1,\dots,s)}$ for `k < s`. -/
theorem tailObs_eq_union_succ {s : ℕ} (X_star : Fin s → Set V) {k : ℕ} (hk : k < s) :
    tailObs X_star k = X_star ⟨k, hk⟩ ∪ tailObs X_star (k + 1) := by
  ext v; simp only [mem_tailObs_iff, Set.mem_union]
  exact ⟨fun ⟨i, hi, hv⟩ ↦ (lt_or_eq_of_le hi).elim (fun h ↦ .inr ⟨i, h, hv⟩)
      (fun h ↦ .inl ((Fin.ext h.symm : i = ⟨k, hk⟩) ▸ hv)),
    fun h ↦ h.elim (fun hv ↦ ⟨⟨k, hk⟩, le_rfl, hv⟩)
      fun ⟨i, hi, hv⟩ ↦ ⟨i, Nat.le_of_succ_le hi, hv⟩⟩
/-- Pairwise disjointness of `X_star` separates `X_star ⟨k, hk⟩` from `tailObs X_star (k + 1)`. -/
theorem disjoint_X_star_tailObs {s : ℕ} {X_star : Fin s → Set V}
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) {k : ℕ} (hk : k < s) :
    Disjoint (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) :=
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    let ⟨_, _, hvi⟩ := mem_tailObs_iff.mp hv₂
    Set.disjoint_left.mp (hdisj (fun h ↦ by simp [Fin.ext_iff] at h; omega)) hv₁ hvi
/-- At `k = 0`, `tailObs X_star 0` covers `X` whenever `⋃ i, X_star i = X`. -/
theorem tailObs_zero {s : ℕ} {X : Set V} {X_star : Fin s → Set V}
    (hpart : (⋃ i, X_star i) = X) : tailObs X_star 0 = X := by
  rw [← hpart]; ext v; simp [mem_tailObs_iff]
/-- At `k + 1 = s`, `tailObs X_star k` collapses to `X_star ⟨k, hk⟩`. -/
theorem tailObs_eq_singleton_last {s : ℕ} (X_star : Fin s → Set V) {k : ℕ} (hk : k < s)
    (hlast : k + 1 = s) : tailObs X_star k = X_star ⟨k, hk⟩ := by
  ext v; simp only [mem_tailObs_iff]
  exact ⟨fun ⟨i, hi, hv⟩ ↦ (show i = ⟨k, hk⟩ from Fin.ext (by have := i.isLt; dsimp; omega)) ▸ hv,
    fun hv ↦ ⟨⟨k, hk⟩, le_rfl, hv⟩⟩
/-- Rule 1 tail module decomposition $\Psi_{(k,\dots,s)} = \Psi_k \cup \Psi_{(k+1,\dots,s)}$. -/
theorem tailModule_eq_union_succ (G : Digraph V) {X : Set V} {s : ℕ} {X_star : Fin s → Set V}
    (hX : ∀ i, X_star i ⊆ X) {k : ℕ} (hk : k < s) :
    ruleOneModule G X (tailObs X_star k) =
      ruleOneModule G X (X_star ⟨k, hk⟩) ∪ ruleOneModule G X (tailObs X_star (k + 1)) := by
  rw [tailObs_eq_union_succ X_star hk, ruleOneModule_union (hX _) (tailObs_subset hX _)]
end TailObservables

-- 2. Compatible module ordering graphs, equiv transport, fork preservation, and normalization
section CompatibleOrderingGraphs
variable {V ι κ : Type*}

/-- Relaxed compatibility predicate on an acyclic module ordering digraph `J`: every shared
parameter `u ∈ paramInter G X (X_star i) (X_star j)` (`i ≠ j`) connects `i` and `j` by a directed
path in `J` or lies in `ruleOneModule G X (X_star k)` for a common ancestor `k`. -/
def IsCompatibleModuleOrderingGraph (G : Digraph V) (X : Set V) (X_star : ι → Set V)
    (J : Digraph ι) : Prop :=
  J.IsAcyclic ∧ ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ paramInter G X (X_star i) (X_star j) →
    TransGen J.Adj i j ∨ TransGen J.Adj j i ∨
      ∃ k : ι, TransGen J.Adj k i ∧ TransGen J.Adj k j ∧ u ∈ ruleOneModule G X (X_star k)
theorem isCompatibleModuleOrderingGraph_def (G : Digraph V) (X : Set V) (X_star : ι → Set V)
    (J : Digraph ι) : IsCompatibleModuleOrderingGraph G X X_star J =
      (J.IsAcyclic ∧ ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ paramInter G X (X_star i) (X_star j) →
        TransGen J.Adj i j ∨ TransGen J.Adj j i ∨
          ∃ k : ι, TransGen J.Adj k i ∧ TransGen J.Adj k j ∧ u ∈ ruleOneModule G X (X_star k)) :=
  (rfl)
/-- Every `IsModuleOrderingGraph` satisfies `IsCompatibleModuleOrderingGraph`. -/
theorem IsModuleOrderingGraph.isCompatibleModuleOrderingGraph {G : Digraph V} {X : Set V}
    {X_star : ι → Set V} {J : Digraph ι} (hJ : IsModuleOrderingGraph G X X_star J) :
    IsCompatibleModuleOrderingGraph G X X_star J := by
  rw [isModuleOrderingGraph_def] at hJ
  exact ⟨hJ.1, fun _ _ hij u hu ↦ (hJ.2 hij ⟨u, hu⟩).elim .inl (fun h ↦ .inr (.inl h))⟩

private lemma transGen_mapEquiv_iff {D : Digraph ι} {e : ι ≃ κ} {u v : κ} :
    TransGen (D.mapEquiv e).Adj u v ↔ TransGen D.Adj (e.symm u) (e.symm v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hadj => exact .single ((D.mapEquiv_adj e _ _).mp hadj)
    | tail _ hadj ih => exact ih.tail ((D.mapEquiv_adj e _ _).mp hadj)
  · suffices ∀ a b : ι, TransGen D.Adj a b → TransGen (D.mapEquiv e).Adj (e a) (e b) by
      simpa using this (e.symm u) (e.symm v) h
    intro a b hab; induction hab with
    | single hadj => exact .single ((D.mapEquiv_adj e _ _).mpr (by simpa using hadj))
    | tail _ hadj ih => exact ih.tail ((D.mapEquiv_adj e _ _).mpr (by simpa using hadj))
/-- Transport of `IsModuleOrderingGraph` along an equivalence `e : ι ≃ κ`. -/
theorem isModuleOrderingGraph_mapEquiv {G : Digraph V} {X : Set V} {X_star : ι → Set V}
    {J : Digraph ι} (hJ : IsModuleOrderingGraph G X X_star J) (e : ι ≃ κ) :
    IsModuleOrderingGraph G X (X_star ∘ e.symm) (J.mapEquiv e) := by
  rw [isModuleOrderingGraph_def] at hJ ⊢
  exact ⟨(J.isoMapEquiv e).isAcyclic_iff.mp hJ.1, fun _ _ huv hne ↦
    (hJ.2 (e.symm.injective.ne huv) hne).elim
      (fun h ↦ .inl (transGen_mapEquiv_iff.mpr h)) (fun h ↦ .inr (transGen_mapEquiv_iff.mpr h))⟩
/-- Transport of `IsCompatibleModuleOrderingGraph` along an equivalence `e : ι ≃ κ`. -/
theorem isCompatibleModuleOrderingGraph_mapEquiv {G : Digraph V} {X : Set V} {X_star : ι → Set V}
    {J : Digraph ι} (hJ : IsCompatibleModuleOrderingGraph G X X_star J) (e : ι ≃ κ) :
    IsCompatibleModuleOrderingGraph G X (X_star ∘ e.symm) (J.mapEquiv e) := by
  refine ⟨(J.isoMapEquiv e).isAcyclic_iff.mp hJ.1, fun _ _ huv _ hw ↦ ?_⟩
  rcases hJ.2 (e.symm.injective.ne huv) hw with hp | hp | ⟨k, hku, hkv, hwk⟩
  exacts [.inl (transGen_mapEquiv_iff.mpr hp), .inr (.inl (transGen_mapEquiv_iff.mpr hp)),
    .inr (.inr ⟨e k, transGen_mapEquiv_iff.mpr (by simpa using hku),
      transGen_mapEquiv_iff.mpr (by simpa using hkv), by simpa using hwk⟩)]

private lemma transGen_inr_repaired {G : Digraph V} {X : Set V} {J : Digraph ι} (hJ : J.IsAcyclic)
    {t : ι} {X_star : ι → Set V} {X_B X_C : Set V} {ordBC : SplitModuleOrder}
    (a : {i : ι // i ≠ t}) {b : ι} (hab : TransGen J.Adj a.1 b) :
    (∀ hb : b ≠ t, TransGen
      (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr a) (.inr ⟨b, hb⟩)) ∧
    (b = t → ∃ w : {i : ι // i ≠ t}, ReflTransGen
      (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr a) (.inr w) ∧
      J.Adj w.1 t) := by
  let J' := repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC
  induction hab with
  | @single c hac =>
    exact ⟨fun _ ↦ .single ⟨fun h ↦ hJ a.1 (.single (congrArg Subtype.val h ▸ hac)), .inl hac⟩,
      fun hct ↦ ⟨a, .refl, hct ▸ hac⟩⟩
  | @tail c d _ hcd ih =>
    by_cases hct : c = t
    · have htd : J.Adj t d := hct ▸ hcd
      have hdt : d ≠ t := fun hdt ↦ hJ t (.single (hdt ▸ htd))
      obtain ⟨w, haw, hwt⟩ := ih.2 hct
      have hwd : J'.Adj (.inr w) (.inr ⟨d, hdt⟩) := ⟨fun h ↦
        have hw : w.1 = d := congrArg Subtype.val h
        hJ w.1 ((TransGen.single hwt).tail (hw ▸ htd)), .inr ⟨hwt, htd⟩⟩
      exact ⟨fun _ ↦ (reflTransGen_iff_eq_or_transGen.mp haw).elim
        (fun h ↦ h ▸ .single hwd) (·.tail hwd), fun h ↦ (hdt h).elim⟩
    · have hac' := ih.1 hct
      exact ⟨fun _ ↦ hac'.tail ⟨fun h ↦
          have hc : c = d := congrArg Subtype.val h; hJ c (.single (hc ▸ hcd)), .inl hcd⟩,
        fun hdt ↦ ⟨⟨c, hct⟩, hac'.to_reflTransGen, hdt ▸ hcd⟩⟩

private lemma transGen_inr_inl_of_anc {G : Digraph V} {X : Set V} {J : Digraph ι} {t : ι}
    {X_star : ι → Set V} {X_B X_C : Set V} (ordBC : SplitModuleOrder) (a : {i : ι // i ≠ t})
    (b : Bool) (ha : a.1 ∈ ancestorModules J t)
    (hne : (moduleInter G X (X_star a.1) (splitModuleMap t X_star X_B X_C (.inl b))).Nonempty) :
    TransGen (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inr a) (.inl b) := by
  classical
  cases ordBC <;> cases b <;> try exact .single ⟨ha, hne⟩
  · by_cases hB : (moduleInter G X (X_star a.1) X_B).Nonempty
    · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
          (.inr a) (.inl false) := ⟨ha, hB⟩
      exact (TransGen.single h1).tail (rfl : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C
        .leftToRight).Adj (.inl false) (.inl true))
    · exact .single ⟨ha, Set.not_nonempty_iff_eq_empty.mp hB, hne⟩
  · by_cases hC : (moduleInter G X (X_star a.1) X_C).Nonempty
    · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
          (.inr a) (.inl true) := ⟨ha, hC⟩
      exact (TransGen.single h1).tail (rfl : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C
        .rightToLeft).Adj (.inl true) (.inl false))
    · exact .single ⟨ha, Set.not_nonempty_iff_eq_empty.mp hC, hne⟩

private lemma transGen_inl_inr_of_desc {G : Digraph V} {X : Set V} {J : Digraph ι} {t : ι}
    {X_star : ι → Set V} {X_B X_C : Set V} (ordBC : SplitModuleOrder) (b : Bool)
    (d : {i : ι // i ≠ t}) (hd : d.1 ∈ descendantModules J t)
    (hne : (moduleInter G X (X_star d.1) (splitModuleMap t X_star X_B X_C (.inl b))).Nonempty) :
    TransGen (repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC).Adj (.inl b) (.inr d) := by
  classical
  cases ordBC <;> cases b <;> try exact .single ⟨hd, hne⟩
  · by_cases hC : (moduleInter G X (X_star d.1) X_C).Nonempty
    · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj
          (.inl false) (.inl true) := rfl
      exact (TransGen.single h1).tail (⟨hd, hC⟩ :
        (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .leftToRight).Adj (.inl true) (.inr d))
    · exact .single ⟨hd, Set.not_nonempty_iff_eq_empty.mp hC, hne⟩
  · by_cases hB : (moduleInter G X (X_star d.1) X_B).Nonempty
    · have h1 : (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj
          (.inl true) (.inl false) := rfl
      exact (TransGen.single h1).tail (⟨hd, hB⟩ :
        (repairedRuleSixUpdateGraph G X J t X_star X_B X_C .rightToLeft).Adj (.inl false) (.inr d))
    · exact .single ⟨hd, Set.not_nonempty_iff_eq_empty.mp hB, hne⟩

/-- Splitting `X_star t = X_B ∪ X_C` under `repairedRuleSixUpdateGraph` preserves
`IsCompatibleModuleOrderingGraph`, including Rule 5.1(a)(ii) fork splits where `ordBC =
.unordered` and `threeModPair G X X_B X_C (⋃ i ∈ ancestorModules J t, X_star i) = ∅`. -/
theorem IsCompatibleModuleOrderingGraph.repairedRuleSixUpdateGraph {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} (hJ : IsCompatibleModuleOrderingGraph G X X_star J)
    (t : ι) (hX : ∀ i ∈ ancestorModules J t, X_star i ⊆ X) {X_B X_C : Set V} (hBX : X_B ⊆ X)
    (hCX : X_C ⊆ X) (ht : X_star t = X_B ∪ X_C) {ordBC : SplitModuleOrder}
    (hBC : (paramInter G X X_B X_C).Nonempty →
      ordBC = .leftToRight ∨ ordBC = .rightToLeft ∨ (ordBC = .unordered ∧
        threeModPair G X X_B X_C (⋃ i ∈ ancestorModules J t, X_star i) = ∅)) :
    IsCompatibleModuleOrderingGraph G X (splitModuleMap t X_star X_B X_C)
      (Papers.arxiv_2211_03274.repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC) := by
  let J' := Papers.arxiv_2211_03274.repairedRuleSixUpdateGraph G X J t X_star X_B X_C ordBC
  have hrm : ∀ (m : {i : ι // i ≠ t}) (b : Bool) ⦃u : V⦄,
      u ∈ paramInter G X (X_star m.1) (splitModuleMap t X_star X_B X_C (.inl b)) →
      TransGen J'.Adj (.inr m) (.inl b) ∨ TransGen J'.Adj (.inl b) (.inr m) ∨
        ∃ k, TransGen J'.Adj k (.inr m) ∧ TransGen J'.Adj k (.inl b) ∧
          u ∈ ruleOneModule G X (splitModuleMap t X_star X_B X_C k) := fun m b u hu ↦ by
    have hm := (mem_paramInter_iff.mp hu).1.2
    have hu_t : u ∈ paramInter G X (X_star m.1) (X_star t) :=
      mem_paramInter_iff.mpr ⟨mem_moduleInter_iff.mpr ⟨(mem_paramInter_iff.mp hu).1.1, by
        rw [ht, ruleOneModule_union hBX hCX]; cases b <;> [exact .inl hm; exact .inr hm]⟩,
        (mem_paramInter_iff.mp hu).2⟩
    rcases hJ.2 m.2 hu_t with hm' | hm' | ⟨k, hkm, hkt, huk⟩
    · exact .inl (transGen_inr_inl_of_anc ordBC m b (mem_ancestorModules_iff.mpr ⟨m.2, hm'⟩)
        ⟨u, (mem_paramInter_iff.mp hu).1⟩)
    · exact .inr (.inl (transGen_inl_inr_of_desc ordBC b m
        (mem_descendantModules_iff.mpr ⟨m.2, hm'⟩) ⟨u, (mem_paramInter_iff.mp hu).1⟩))
    · have hk : k ≠ t := hJ.1.ne_of_transGen hkt
      exact .inr (.inr ⟨.inr ⟨k, hk⟩, (transGen_inr_repaired hJ.1 ⟨k, hk⟩ hkm).1 m.2,
        transGen_inr_inl_of_anc ordBC ⟨k, hk⟩ b (mem_ancestorModules_iff.mpr ⟨hk, hkt⟩)
          ⟨u, huk, hm⟩, huk⟩)
  refine ⟨IsAcyclic.repairedRuleSixUpdateGraph hJ.1 t X_star X_B X_C ordBC,
    fun u₁ u₂ hu₁₂ w hw ↦ ?_⟩
  rcases u₁ with b₁ | i <;> rcases u₂ with b₂ | j
  · have hb : b₁ ≠ b₂ := fun h ↦ hu₁₂ (congrArg Sum.inl h)
    have hwBC : w ∈ paramInter G X X_B X_C := by
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · exact hw
      · rwa [splitModuleMap_inl_true, splitModuleMap_inl_false, paramInter_comm] at hw
      · exact (hb rfl).elim
    rcases hBC ⟨w, hwBC⟩ with rfl | rfl | ⟨rfl, h3⟩
    · cases b₁ <;> cases b₂
      exacts [(hb rfl).elim, .inl (.single rfl), .inr (.inl (.single rfl)), (hb rfl).elim]
    · cases b₁ <;> cases b₂
      exacts [(hb rfl).elim, .inr (.inl (.single rfl)), .inl (.single rfl), (hb rfl).elim]
    · have hnot := Set.eq_empty_iff_forall_notMem.mp h3 w
      rw [mem_paramInter_iff, mem_moduleInter_iff] at hwBC
      rw [mem_threeModPair_iff, not_and, not_not] at hnot
      have hEq : (⋃ i ∈ ancestorModules J t, X_star i) = ⋃ p : ancestorModules J t, X_star p.1 :=
        by ext v; simp
      obtain ⟨⟨a, ha⟩, hwa⟩ := Set.mem_iUnion.mp <|
        (ruleOneModule_iUnion (G := G) (X := X) (fun p : ancestorModules J t ↦ hX p.1 p.2)) ▸
          (hEq ▸ hnot hwBC.1)
      let a' : {i : ι // i ≠ t} := ⟨a, (mem_ancestorModules_iff.mp ha).1⟩
      exact .inr (.inr ⟨.inr a',
        transGen_inr_inl_of_anc .unordered a' b₁ ha
          ⟨w, mem_moduleInter_iff.mpr ⟨hwa, by cases b₁ <;> [exact hwBC.1.1; exact hwBC.1.2]⟩⟩,
        transGen_inr_inl_of_anc .unordered a' b₂ ha
          ⟨w, mem_moduleInter_iff.mpr ⟨hwa, by cases b₂ <;> [exact hwBC.1.1; exact hwBC.1.2]⟩⟩,
        hwa⟩)
  · rw [splitModuleMap_inr, paramInter_comm] at hw
    rcases hrm j b₁ hw with hp | hp | ⟨k, hkj, hkb, hwk⟩
    exacts [.inr (.inl hp), .inl hp, .inr (.inr ⟨k, hkb, hkj, hwk⟩)]
  · exact hrm i b₂ hw
  · have hij : i.1 ≠ j.1 := fun h ↦ hu₁₂ (congrArg Sum.inr (Subtype.ext h))
    rcases hJ.2 hij hw with hp | hp | ⟨k, hki, hkj, hwk⟩
    · exact .inl ((transGen_inr_repaired hJ.1 i hp).1 j.2)
    · exact .inr (.inl ((transGen_inr_repaired hJ.1 j hp).1 i.2))
    · by_cases hkt : k = t
      · subst hkt; rw [ht, ruleOneModule_union hBX hCX] at hwk
        rcases hwk with hwB | hwC
        · exact .inr (.inr ⟨.inl false,
            transGen_inl_inr_of_desc ordBC false i (mem_descendantModules_iff.mpr ⟨i.2, hki⟩)
              ⟨w, (mem_paramInter_iff.mp hw).1.1, hwB⟩,
            transGen_inl_inr_of_desc ordBC false j (mem_descendantModules_iff.mpr ⟨j.2, hkj⟩)
              ⟨w, (mem_paramInter_iff.mp hw).1.2, hwB⟩, hwB⟩)
        · exact .inr (.inr ⟨.inl true,
            transGen_inl_inr_of_desc ordBC true i (mem_descendantModules_iff.mpr ⟨i.2, hki⟩)
              ⟨w, (mem_paramInter_iff.mp hw).1.1, hwC⟩,
            transGen_inl_inr_of_desc ordBC true j (mem_descendantModules_iff.mpr ⟨j.2, hkj⟩)
              ⟨w, (mem_paramInter_iff.mp hw).1.2, hwC⟩, hwC⟩)
      · exact .inr (.inr ⟨.inr ⟨k, hkt⟩, (transGen_inr_repaired hJ.1 ⟨k, hkt⟩ hki).1 i.2,
          (transGen_inr_repaired hJ.1 ⟨k, hkt⟩ hkj).1 j.2, hwk⟩)

/-- Whenever `J` satisfies `IsCompatibleModuleOrderingGraph G X X_star J`, the parameter
increments `orderingGraphParamDiff G X J X_star` are pairwise disjoint. -/
theorem pairwise_disjoint_orderingGraphParamDiff_of_compatible {G : Digraph V} {X : Set V}
    {J : Digraph ι} {X_star : ι → Set V} (hJ : IsCompatibleModuleOrderingGraph G X X_star J) :
    Pairwise (Function.onFun Disjoint (orderingGraphParamDiff G X J X_star)) := by
  intro i j hij; refine Set.disjoint_left.mpr fun u hui huj ↦ ?_
  have hu : u ∈ paramInter G X (X_star i) (X_star j) :=
    mem_paramInter_iff.mpr ⟨mem_moduleInter_iff.mpr ⟨hui.1.1, huj.1.1⟩, hui.1.2⟩
  rcases hJ.2 hij hu with hp | hp | ⟨k, _, hkj, huk⟩
  exacts [huj.2 (mem_ancestorModuleVars_iff.mpr
      ⟨i, mem_ancestorModules_iff.mpr ⟨hij, hp⟩, hui.1.1⟩),
    hui.2 (mem_ancestorModuleVars_iff.mpr ⟨j, mem_ancestorModules_iff.mpr ⟨hij.symm, hp⟩, huj.1.1⟩),
    huj.2 (mem_ancestorModuleVars_iff.mpr
      ⟨k, mem_ancestorModules_iff.mpr ⟨hJ.1.ne_of_transGen hkj, hkj⟩, huk⟩)]

namespace DAGMarkovModel
section CompatibleNormalization
variable {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]

private lemma measurable_updateSlice_prod {S : Set V} :
    Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ updateSlice S p.1 p.2) := by
  rw [measurable_pi_iff]; intro v; by_cases hv : v ∈ S
  · simpa [hv] using (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.2 ⟨v, hv⟩ from
      (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_snd)
  · simpa [hv] using (show Measurable fun p : (∀ w, Ω w) × (∀ w : S, Ω w.1) ↦ p.1 v from
      (measurable_pi_apply v).comp measurable_fst)

variable [Fintype V]

private lemma measurable_marginalize_of_nonneg (M : DAGMarkovModel G Ω) (S : Set V)
    {g : (∀ v, Ω v) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) :
    Measurable (M.marginalize S g) := by
  have heq : M.marginalize S g = fun x ↦ (∫⁻ y : (∀ v : S, Ω v.1),
      ENNReal.ofReal (g (updateSlice S x y)) ∂(M.sliceMeasure S)).toReal := funext fun x ↦ by
    rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ hg_nn _) (hg_m.comp (measurable_updateSlice S x)).aestronglyMeasurable]
  rw [heq]; exact (Measurable.lintegral_prod_right
    ((hg_m.comp measurable_updateSlice_prod).ennreal_ofReal)).ennreal_toReal

private lemma moduleCondPosterior_m (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V) :
    Measurable (M.moduleCondPosterior X X_star Θ_fix) := by
  have heq : M.moduleCondPosterior X X_star Θ_fix = fun x ↦
      M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) x /
        M.marginalize (ruleOneParams G X X_star \ Θ_fix)
          (M.subFactorProd (ruleOneCore G X X_star \ Θ_fix)) x := funext fun x ↦ by
    rw [M.moduleCondPosterior_def, M.moduleCondNorm_def]
  rw [heq]; exact (M.subFactorProd_measurable _).div
    (M.measurable_marginalize_of_nonneg _ (M.subFactorProd_measurable _) (M.subFactorProd_nonneg _))

private lemma moduleCondPosterior_nn (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V)
    (z : ∀ v, Ω v) : 0 ≤ M.moduleCondPosterior X X_star Θ_fix z := by
  rw [M.moduleCondPosterior_def, M.moduleCondNorm_def]
  exact div_nonneg (M.subFactorProd_nonneg _ z)
    (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) z)

private lemma cutFactor_m (M : DAGMarkovModel G Ω) (X : Set V) (J : Digraph ι)
    (X_star : ι → Set V) (i : ι) : Measurable (M.orderingGraphCutFactor X J X_star i) := by
  rw [show M.orderingGraphCutFactor X J X_star i =
      M.moduleCondPosterior X (X_star i) (orderingGraphParamInter G X J X_star i) from
    funext (M.orderingGraphCutFactor_def X J X_star i)]
  exact M.moduleCondPosterior_m _ _ _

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
  have hcongr : ∀ z : (∀ v : T, Ω v.1), ENNReal.ofReal (f (updateSlice T (updateSlice S x y) z) *
        g (updateSlice T (updateSlice S x y) z)) = ENNReal.ofReal (f (updateSlice S x y)) *
      ENNReal.ofReal (g (updateSlice T (updateSlice S x y) z)) := fun z ↦ by
    rw [ENNReal.ofReal_mul (hf_nn _), hf_indep fun v hv ↦ updateSlice_of_notMem hv]
  simp_rw [hcongr]
  have hm : Measurable (fun z : (∀ v : T, Ω v.1) ↦
      ENNReal.ofReal (g (updateSlice T (updateSlice S x y) z))) :=
    (hg_m.comp (measurable_updateSlice T _)).ennreal_ofReal
  rw [lintegral_const_mul _ hm, hg_one _, mul_one]

private lemma lintegral_orderingGraphCutProd_finset_of_compatible (M : DAGMarkovModel G Ω)
    {X : Set V} {J : Digraph ι} {X_star : ι → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hJ : IsCompatibleModuleOrderingGraph G X X_star J)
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
    have hclosed_tr : ∀ {a b : ι}, TransGen J.Adj a b → b ∈ S → a ∈ S := fun hab ↦ by
      induction hab with
      | single h => exact fun hb ↦ hclosed _ hb _ h
      | tail _ h ih_t => exact fun hc ↦ ih_t (hclosed _ hc _ h)
    have hU : (⋃ i ∈ S', orderingGraphParamDiff G X J X_star i) ∪
        orderingGraphParamDiff G X J X_star s = ⋃ i ∈ S, orderingGraphParamDiff G X J X_star i := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, S', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun ⟨i, ⟨_, hi⟩, hu⟩ ↦ ⟨i, hi, hu⟩) (fun hu ↦ ⟨s, hsS', hu⟩),
        fun ⟨i, hi, hu⟩ ↦ if his : i = s then .inr (his ▸ hu) else .inl ⟨i, ⟨his, hi⟩, hu⟩⟩
    have hdisj : Disjoint (⋃ i ∈ S', orderingGraphParamDiff G X J X_star i)
        (orderingGraphParamDiff G X J X_star s) := Set.disjoint_left.mpr fun u huS' hus ↦ by
      simp only [Set.mem_iUnion] at huS'; obtain ⟨i, hiS', hui⟩ := huS'
      exact Set.disjoint_left.mp (pairwise_disjoint_orderingGraphParamDiff_of_compatible hJ
        (Finset.ne_of_mem_erase hiS')) hui hus
    simp_rw [fun z ↦ (by rw [← Finset.mul_prod_erase S _ hsS', mul_comm] :
      (∏ i ∈ S, M.orderingGraphCutFactor X J X_star i z) =
        (∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z) *
          M.orderingGraphCutFactor X J X_star s z)]
    rw [← hU]
    have hf_indep : ∀ {z₁ z₂}, (∀ v ∉ orderingGraphParamDiff G X J X_star s, z₁ v = z₂ v) →
        (∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z₁) =
          ∏ i ∈ S', M.orderingGraphCutFactor X J X_star i z₂ := fun hz ↦
      Finset.prod_congr rfl fun i hiS' ↦ by
        rw [M.orderingGraphCutFactor_def, M.orderingGraphCutFactor_def]
        refine M.moduleCondPosterior_congr (hX i) fun v hvm ↦ hz v fun hvs ↦ ?_
        have his : i ≠ s := Finset.ne_of_mem_erase hiS'
        have hiS : i ∈ S := Finset.mem_of_mem_erase hiS'
        have hv : v ∈ paramInter G X (X_star i) (X_star s) :=
          mem_paramInter_iff.mpr ⟨mem_moduleInter_iff.mpr ⟨hvm, hvs.1.1⟩, hvs.1.2⟩
        rcases hJ.2 his hv with hp | hp | ⟨m, _, hms, hvm'⟩
        · exact hvs.2 (mem_ancestorModuleVars_iff.mpr
            ⟨i, mem_ancestorModules_iff.mpr ⟨his, hp⟩, hvm⟩)
        · cases hp using TransGen.head_induction_on with
          | single hsi => exact hsink.not_adj ⟨i, hiS⟩ (Digraph.induce_adj.mpr hsi)
          | @head _ m hsm hmi =>
            exact hsink.not_adj ⟨m, hclosed_tr hmi hiS⟩ (Digraph.induce_adj.mpr hsm)
        · exact hvs.2 (mem_ancestorModuleVars_iff.mpr
            ⟨m, mem_ancestorModules_iff.mpr ⟨hJ.1.ne_of_transGen hms, hms⟩, hvm'⟩)
    have hs_eq : orderingGraphParamDiff G X J X_star s =
        ruleOneParams G X (X_star s) \ orderingGraphParamInter G X J X_star s := by
      ext u; simp only [Set.mem_sdiff, mem_orderingGraphParamInter_iff,
        mem_orderingGraphParamDiff_iff]; tauto
    have hg_one : ∀ z, (∫⁻ u : (∀ v : ↥(orderingGraphParamDiff G X J X_star s), Ω v.1),
        ENNReal.ofReal (M.orderingGraphCutFactor X J X_star s
          (updateSlice (orderingGraphParamDiff G X J X_star s) z u))
        ∂(M.sliceMeasure (orderingGraphParamDiff G X J X_star s))) = 1 := fun z ↦ by
      simp_rw [M.orderingGraphCutFactor_def]; rw [hs_eq]
      have h1 := M.marginalize_moduleCondPosterior_eq_one (hZ s z)
      rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ M.moduleCondPosterior_nn _ _ _ _)
        ((M.moduleCondPosterior_m _ _ _).comp (measurable_updateSlice _ z)).aestronglyMeasurable]
        at h1
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    rw [M.lintegral_updateSlice_mul_eq_of_indep hdisj
      (Finset.measurable_prod S' fun i _ ↦ M.cutFactor_m X J X_star i) (M.cutFactor_m X J X_star s)
      (fun z ↦ Finset.prod_nonneg fun i _ ↦ by
        rw [M.orderingGraphCutFactor_def]; exact M.moduleCondPosterior_nn _ _ _ z) hf_indep hg_one]
    exact ih S' hcard' hclosed' x

/-- On any finite acyclic digraph `G` and finite `J` satisfying `IsCompatibleModuleOrderingGraph`,
with `∀ i, X_star i ⊆ X` and nonvanishing `moduleCondNorm`, `M.orderingGraphCutProd` integrates to
`1` over `Xᶜ`. -/
theorem marginalize_orderingGraphCutProd_eq_one_of_compatible [Fintype ι] (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X : Set V} {J : Digraph ι} {X_star : ι → Set V}
    (hX : ∀ i, X_star i ⊆ X) (hJ : IsCompatibleModuleOrderingGraph G X X_star J)
    (hZ : ∀ i z, M.moduleCondNorm X (X_star i) (orderingGraphParamInter G X J X_star i) z ≠ 0)
    (x : ∀ v, Ω v) : M.marginalize Xᶜ (M.orderingGraphCutProd X J X_star) x = 1 := by
  have hm : Measurable (M.orderingGraphCutProd X J X_star) := by
    rw [show M.orderingGraphCutProd X J X_star = fun z ↦
        M.subFactorProd (orderingGraphComplParams G X X_star) z *
          ∏ i : ι, M.orderingGraphCutFactor X J X_star i z from
      funext (M.orderingGraphCutProd_def X J X_star)]
    exact (M.subFactorProd_measurable _).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ M.cutFactor_m X J X_star i)
  have hnn : ∀ z, 0 ≤ M.orderingGraphCutProd X J X_star z := fun z ↦ by
    rw [M.orderingGraphCutProd_def]
    exact mul_nonneg (M.subFactorProd_nonneg _ z) (Finset.prod_nonneg fun i _ ↦ by
      rw [M.orderingGraphCutFactor_def]; exact M.moduleCondPosterior_nn _ _ _ z)
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hnn _)
    (hm.comp (measurable_updateSlice _ x)).aestronglyMeasurable]
  have hunion := iUnion_orderingGraphParamDiff_union_compl_eq (G := G) (X := X) hJ.1 X_star
  have hdisj : Disjoint (⋃ i : ι, orderingGraphParamDiff G X J X_star i)
      (orderingGraphComplParams G X X_star) := Set.disjoint_left.mpr fun u huU huC ↦ by
    simp only [Set.mem_iUnion] at huU; obtain ⟨i, hui⟩ := huU
    exact huC.1 (Set.mem_iUnion.mpr ⟨i, hui.1.1⟩)
  simp_rw [fun z ↦ (by rw [orderingGraphCutProd_def, mul_comm] :
    M.orderingGraphCutProd X J X_star z =
      (∏ i : ι, M.orderingGraphCutFactor X J X_star i z) *
        M.subFactorProd (orderingGraphComplParams G X X_star) z)]
  rw [← hunion]
  have hf_indep : ∀ {z₁ z₂}, (∀ v ∉ orderingGraphComplParams G X X_star, z₁ v = z₂ v) →
      (∏ i : ι, M.orderingGraphCutFactor X J X_star i z₁) =
        ∏ i : ι, M.orderingGraphCutFactor X J X_star i z₂ := fun hz ↦
    Finset.prod_congr rfl fun i _ ↦ by
      rw [M.orderingGraphCutFactor_def, M.orderingGraphCutFactor_def]
      exact M.moduleCondPosterior_congr (hX i) fun v hv ↦
        hz v fun hC ↦ hC.1 (Set.mem_iUnion.mpr ⟨i, hv⟩)
  rw [M.lintegral_updateSlice_mul_eq_of_indep hdisj
    (Finset.measurable_prod Finset.univ fun i _ ↦ M.cutFactor_m X J X_star i)
    (M.subFactorProd_measurable _) (fun z ↦ Finset.prod_nonneg fun i _ ↦ by
      rw [M.orderingGraphCutFactor_def]; exact M.moduleCondPosterior_nn _ _ _ z)
    hf_indep (fun z ↦ M.lintegral_subFactorProd_eq_one hG _ z)]
  rw [show (⋃ i : ι, orderingGraphParamDiff G X J X_star i) =
      ⋃ i ∈ (Finset.univ : Finset ι), orderingGraphParamDiff G X J X_star i by simp,
    M.lintegral_orderingGraphCutProd_finset_of_compatible hX hJ hZ (Fintype.card ι) Finset.univ
      Finset.card_univ (fun _ _ j _ ↦ Finset.mem_univ j) x, ENNReal.toReal_one]

end CompatibleNormalization
end DAGMarkovModel
end CompatibleOrderingGraphs

-- 3. Algorithm 1 execution and ordering-graph invariant
section SequentialAlgorithm
variable {V : Type*}

/-- Module observable family at stage `k < s` of Algorithm 1: the first `k` singleton slices
followed by `tailObs X_star k` at `Fin.last k`. -/
def algModuleObs {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) (hk : k < s) : Fin (k + 1) → Set V :=
  fun j ↦ if hj : j.val < k then X_star ⟨j.val, Nat.lt_trans hj hk⟩ else tailObs X_star k
theorem algModuleObs_def {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) (hk : k < s) :
    algModuleObs X_star k hk =
      fun j ↦ if hj : j.val < k then X_star ⟨j.val, Nat.lt_trans hj hk⟩ else tailObs X_star k :=
  (rfl)
@[simp] theorem algModuleObs_lt {s : ℕ} (X_star : Fin s → Set V) {k : ℕ} (hk : k < s)
    {j : Fin (k + 1)} (hj : j.val < k) :
    algModuleObs X_star k hk j = X_star ⟨j.val, Nat.lt_trans hj hk⟩ := by
  simp [algModuleObs_def, hj]
@[simp] theorem algModuleObs_last {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) (hk : k < s) :
    algModuleObs X_star k hk (Fin.last k) = tailObs X_star k := by simp [algModuleObs_def]
theorem algModuleObs_castSucc {s : ℕ} (X_star : Fin s → Set V) (k : ℕ) (hk : k < s)
    (j : Fin k) : algModuleObs X_star k hk j.castSucc = X_star ⟨j.val, Nat.lt_trans j.isLt hk⟩ :=
  algModuleObs_lt X_star hk j.isLt
/-- Every slice in `algModuleObs X_star k hk` lies in `X` when all `X_star i ⊆ X`. -/
theorem algModuleObs_subset {s : ℕ} {X : Set V} {X_star : Fin s → Set V}
    (hX : ∀ i, X_star i ⊆ X) (k : ℕ) (hk : k < s) (j : Fin (k + 1)) :
    algModuleObs X_star k hk j ⊆ X := by
  by_cases hj : j.val < k
  · rw [algModuleObs_lt X_star hk hj]; exact hX _
  · rw [show j = Fin.last k from Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega),
      algModuleObs_last]; exact tailObs_subset hX k
/-- Pairwise disjointness of `algModuleObs X_star k hk` from pairwise disjointness of `X_star`. -/
theorem pairwise_disjoint_algModuleObs {s : ℕ} {X_star : Fin s → Set V}
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) (k : ℕ) (hk : k < s) :
    Pairwise (Function.onFun Disjoint (algModuleObs X_star k hk)) := by
  have hlt_last : ∀ {a b : Fin (k + 1)} (ha : a.val < k), ¬ b.val < k →
      Disjoint (algModuleObs X_star k hk a) (algModuleObs X_star k hk b) := fun {a b} ha hb ↦ by
    rw [algModuleObs_lt _ hk ha,
      show b = Fin.last k from Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega),
      algModuleObs_last]
    exact Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      let ⟨_, hm, hvm⟩ := mem_tailObs_iff.mp hv₂
      Set.disjoint_left.mp (hdisj (Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le ha hm) :
        (⟨a.val, Nat.lt_trans ha hk⟩ : Fin s) < _))) hv₁ hvm
  intro i j hij; dsimp only [Function.onFun]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [algModuleObs_lt _ hk hi, algModuleObs_lt _ hk hj]
    exact hdisj (fun h ↦ hij (Fin.ext (by simpa [Fin.ext_iff] using h)))
  · exact hlt_last hi hj
  · exact (hlt_last hj hi).symm
  · exact (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
/-- At `k = s - 1`, `algModuleObs` agrees pointwise with `X_star`. -/
theorem algModuleObs_final_eq {s : ℕ} (X_star : Fin s → Set V) (hs : 1 ≤ s) :
    algModuleObs X_star (s - 1) (Nat.sub_lt hs zero_lt_one) =
      fun j : Fin ((s - 1) + 1) ↦ X_star ⟨j.val, by have := j.isLt; omega⟩ := by
  ext j v; by_cases hj : j.val < s - 1
  · simp [algModuleObs_lt _ _ hj]
  · rw [show j = Fin.last (s - 1) from
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega),
      algModuleObs_last, tailObs_eq_singleton_last X_star _ (by omega)]; rfl

/-- Equivalence identifying `Bool ⊕ {i : Fin (k + 1) // i ≠ Fin.last k}` with `Fin (k + 2)`. -/
def splitFinEquiv (k : ℕ) : (Bool ⊕ {i : Fin (k + 1) // i ≠ Fin.last k}) ≃ Fin (k + 2) where
  toFun | .inl false => ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
        | .inl true => Fin.last (k + 1) | .inr i => i.1.castSucc
  invFun j := if hj : j.val < k then .inr ⟨⟨j.val, Nat.lt_succ_of_lt hj⟩, Fin.ne_of_lt hj⟩
    else if j.val = k then .inl false else .inl true
  left_inv | .inl false => by simp | .inl true => by simp
           | .inr ⟨i, hi⟩ => by simp [Fin.val_lt_last hi]
  right_inv j := by
    by_cases hj : j.val < k
    · simp [hj]
    · by_cases hjk : j.val = k
      · simp [hjk, Fin.ext_iff]
      · simp only [hj, ↓reduceDIte, hjk, ↓reduceIte]
        exact Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
@[simp] theorem splitFinEquiv_inl_false (k : ℕ) :
    splitFinEquiv k (.inl false) = ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := (rfl)
@[simp] theorem splitFinEquiv_inl_true (k : ℕ) :
    splitFinEquiv k (.inl true) = Fin.last (k + 1) := (rfl)
@[simp] theorem splitFinEquiv_inr (k : ℕ) (i : {i : Fin (k + 1) // i ≠ Fin.last k}) :
    splitFinEquiv k (.inr i) = i.1.castSucc := (rfl)

/-- Transporting `splitModuleMap` at `Fin.last k` along `(splitFinEquiv k).symm` recovers
`algModuleObs X_star (k + 1) hk'`. -/
theorem splitModuleMap_comp_splitFinEquiv_symm {s : ℕ} (X_star : Fin s → Set V) {k : ℕ}
    (hk : k < s) (hk' : k + 1 < s) :
    (splitModuleMap (Fin.last k) (algModuleObs X_star k hk) (X_star ⟨k, hk⟩)
      (tailObs X_star (k + 1))) ∘ (splitFinEquiv k).symm = algModuleObs X_star (k + 1) hk' := by
  ext j v; dsimp only [Function.comp_apply]
  have hsymm : ∀ b, (splitFinEquiv k).symm j = b ↔ j = splitFinEquiv k b := fun _ ↦
    (splitFinEquiv k).symm_apply_eq
  by_cases hj : j.val < k
  · rw [(hsymm (.inr ⟨⟨j.val, Nat.lt_succ_of_lt hj⟩, Fin.ne_of_lt hj⟩)).mpr (Fin.ext rfl),
      splitModuleMap_inr, algModuleObs_lt _ hk hj, algModuleObs_lt _ hk' (Nat.lt_succ_of_lt hj)]
  · by_cases hjk : j.val = k
    · rw [(hsymm (.inl false)).mpr (Fin.ext hjk), splitModuleMap_inl_false,
        algModuleObs_lt _ hk' (by omega),
        show (⟨k, hk⟩ : Fin s) = ⟨j.val, Nat.lt_trans (by omega) hk'⟩ from Fin.ext hjk.symm]
    · have hlast : j = Fin.last (k + 1) :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [(hsymm (.inl true)).mpr hlast, splitModuleMap_inl_true, hlast, algModuleObs_last]

/-- Rule 2 binary ordering between `X_B` and `X_C` with tie-breaking `preferForward : Bool`. -/
noncomputable def ruleTwoOrder (G : Digraph V) (X X_B X_C : Set V)
    (preferForward : Bool := true) : SplitModuleOrder := by
  classical
  exact if ModulePrecedes G X X_B X_C then
    (if ModulePrecedes G X X_C X_B then
      (if preferForward then .leftToRight else .rightToLeft) else .leftToRight)
  else if ModulePrecedes G X X_C X_B then .rightToLeft else .unordered

theorem ruleTwoOrder_eq_leftOrRight_of_paramInter_nonempty [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {X X_B X_C : Set V} (hBX : X_B ⊆ X) (hCX : X_C ⊆ X)
    (hBC : Disjoint X_B X_C) (preferForward : Bool) (hne : (paramInter G X X_B X_C).Nonempty) :
    ruleTwoOrder G X X_B X_C preferForward = .leftToRight ∨
      ruleTwoOrder G X X_B X_C preferForward = .rightToLeft := by
  dsimp only [ruleTwoOrder]; split_ifs with h1 h2 hpf h2
  exacts [.inl rfl, .inr rfl, .inl rfl, .inr rfl,
    let ⟨u, hu⟩ := hne; ((Set.eq_empty_iff_forall_notMem.mp
      (moduleInter_eq_empty_of_modulesUnordered hG hBX hCX hBC ⟨h1, h2⟩))
      u (mem_paramInter_iff.mp hu).1).elim]

/-- Lines 1115–1116 of Algorithm 1: initial ordering graph on `Fin 2` via Rule 2. -/
noncomputable def initialAlgGraph (G : Digraph V) (X : Set V) {s : ℕ}
    (X_star : Fin s → Set V) (hs2 : 2 ≤ s) (preferForward : Bool := true) : Digraph (Fin 2) where
  Adj i j := match ruleTwoOrder G X (X_star ⟨0, by omega⟩) (tailObs X_star 1) preferForward with
    | .leftToRight => i = 0 ∧ j = 1 | .rightToLeft => i = 1 ∧ j = 0 | .unordered => False
theorem initialAlgGraph_def (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (hs2 : 2 ≤ s) (preferForward : Bool) :
    initialAlgGraph G X X_star hs2 preferForward =
      ⟨fun i j ↦ match ruleTwoOrder G X (X_star ⟨0, by omega⟩) (tailObs X_star 1) preferForward with
        | .leftToRight => i = 0 ∧ j = 1 | .rightToLeft => i = 1 ∧ j = 0 | .unordered => False⟩ :=
  (rfl)

/-- `initialAlgGraph` satisfies `IsModuleOrderingGraph` for `algModuleObs X_star 1`. -/
theorem isModuleOrderingGraph_initialAlgGraph [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) (hs2 : 2 ≤ s)
    (preferForward : Bool := true) :
    IsModuleOrderingGraph G X (algModuleObs X_star 1 hs2)
      (initialAlgGraph G X X_star hs2 preferForward) := by
  let ord := ruleTwoOrder G X (X_star ⟨0, by omega⟩) (tailObs X_star 1) preferForward
  have hadj : ∀ i j, (initialAlgGraph G X X_star hs2 preferForward).Adj i j ↔
      (ord = .leftToRight ∧ i = 0 ∧ j = 1) ∨ (ord = .rightToLeft ∧ i = 1 ∧ j = 0) := fun i j ↦ by
    rw [initialAlgGraph_def]; dsimp only
    change (match ord with
      | .leftToRight => i = 0 ∧ j = 1 | .rightToLeft => i = 1 ∧ j = 0 | .unordered => False) ↔ _
    cases ord <;> simp
  have hacyc : (initialAlgGraph G X X_star hs2 preferForward).IsAcyclic := fun v hv ↦ by
    have hlt : ∀ {a b : Fin 2}, TransGen (initialAlgGraph G X X_star hs2 preferForward).Adj a b →
        (ord = .leftToRight ∧ a = 0 ∧ b = 1) ∨ (ord = .rightToLeft ∧ a = 1 ∧ b = 0) := fun h ↦ by
      induction h with
      | single h => exact (hadj _ _).mp h
      | tail _ h ih =>
        rcases ih with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
        rcases (hadj _ _).mp h with ⟨h2, h2a, h2b⟩ | ⟨h2, h2a, h2b⟩ <;> simp_all
    rcases hlt hv with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> exact absurd (h0.symm.trans h1) (by decide)
  refine ⟨hacyc, fun i j hij hne ↦ ?_⟩
  have h0 : algModuleObs X_star 1 hs2 0 = X_star ⟨0, by omega⟩ := algModuleObs_lt _ hs2 (by decide)
  have h1 : algModuleObs X_star 1 hs2 1 = tailObs X_star 1 := algModuleObs_last _ 1 hs2
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by
    fin_cases i <;> fin_cases j <;> simp_all) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h0, h1] at hne
    rcases ruleTwoOrder_eq_leftOrRight_of_paramInter_nonempty hG (hX _) (tailObs_subset hX 1)
        (disjoint_X_star_tailObs hdisj (by omega : 0 < s)) preferForward hne with hL | hR
    exacts [.inl (.single ((hadj 0 1).mpr (.inl ⟨hL, rfl, rfl⟩))),
      .inr (.single ((hadj 1 0).mpr (.inr ⟨hR, rfl, rfl⟩)))]
  · rw [h0, h1, paramInter_comm] at hne
    rcases ruleTwoOrder_eq_leftOrRight_of_paramInter_nonempty hG (hX _) (tailObs_subset hX 1)
        (disjoint_X_star_tailObs hdisj (by omega : 0 < s)) preferForward hne with hL | hR
    exacts [.inr (.single ((hadj 0 1).mpr (.inl ⟨hL, rfl, rfl⟩))),
      .inl (.single ((hadj 1 0).mpr (.inr ⟨hR, rfl, rfl⟩)))]

/-- Relative `SplitModuleOrder` between split modules $B$ and $C$ induced by a
`ThreeModuleOrdering` of $(A, B, C)$. -/
def ThreeModuleOrdering.toSplitOrder : ThreeModuleOrdering → SplitModuleOrder
  | .chainABC | .joinAB_C | .chainBCA | .forkB_AC | .disjointA_BC => .leftToRight
  | .chainACB | .joinAC_B | .chainCBA | .forkC_AB | .disjointA_CB => .rightToLeft
  | .forkA_BC | .disjointC_AB | .disjointB_AC | .joinBC_A
  | .disjointC_BA | .disjointB_CA | .unorderedABC => .unordered

/-- Rule 5 relative ordering between split modules `X_B` and `X_C` given ancestor
group observables `A`, with tie-breaking `preferForward : Bool`: `.unordered` when
$\Psi_{\underline{BC}} = \emptyset$, else directed by `ThreeModEdgeBC G X A X_B X_C` vs
`ThreeModEdgeBC G X A X_C X_B`. -/
noncomputable def ruleFiveSplitOrder (G : Digraph V) (X A X_B X_C : Set V)
    (preferForward : Bool := true) : SplitModuleOrder := by
  classical
  exact if threeModPair G X X_B X_C A = ∅ then .unordered
  else if ThreeModEdgeBC G X A X_B X_C then
    if ThreeModEdgeBC G X A X_C X_B then
      if preferForward then .leftToRight else .rightToLeft
    else .leftToRight
  else if ThreeModEdgeBC G X A X_C X_B then .rightToLeft
  else .unordered

theorem ruleFiveSplitOrder_compatible [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {X A X_B X_C : Set V} (hBX : X_B ⊆ X) (hCX : X_C ⊆ X) (hBC : Disjoint X_B X_C)
    (preferForward : Bool := true) :
    ruleFiveSplitOrder G X A X_B X_C preferForward = .leftToRight ∨
      ruleFiveSplitOrder G X A X_B X_C preferForward = .rightToLeft ∨
      (ruleFiveSplitOrder G X A X_B X_C preferForward = .unordered ∧
        threeModPair G X X_B X_C A = ∅) := by
  dsimp only [ruleFiveSplitOrder]
  split_ifs with h0 h1 h2 hpf h2
  · exact .inr (.inr ⟨rfl, h0⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · obtain ⟨a, ha, b, hb | hb, hab⟩ := exists_adj_of_threeModPair_nonempty hG hBX hCX hBC
      (Set.nonempty_iff_ne_empty.mpr h0)
    · exact (h2 ⟨a, threeModPair_comm G X X_B X_C A ▸ ha, b, hb, hab⟩).elim
    · exact (h1 ⟨a, ha, b, hb, hab⟩).elim

/-- Whenever $A \rightharpoonup (B \cup C)$ or $A$ and $B \cup C$ are unordered (Rule 5.1 / 5.3),
`ruleFiveSplitOrder G X A B C preferForward` is realized by a `ThreeModuleOrdering` satisfying
`IsRuleFiveOrdering G X A B C`. -/
theorem exists_isRuleFiveOrdering_eq_ruleFiveSplitOrder [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {X A B C : Set V} (hAX : A ⊆ X) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA_ord : ModulePrecedes G X A (B ∪ C) ∨ ModulesUnordered G X A (B ∪ C))
    (preferForward : Bool := true) :
    ∃ ord5 : ThreeModuleOrdering,
      IsRuleFiveOrdering G X A B C ord5 ∧
        ord5.toSplitOrder = ruleFiveSplitOrder G X A B C preferForward := by
  have hP : threeModPair G X B C A = ∅ ∨ ThreeModEdgeBC G X A B C ∨ ThreeModEdgeBC G X A C B :=
    (Set.eq_empty_or_nonempty _).imp_right fun hne ↦ by
      obtain ⟨a, ha, b, hb | hb, hab⟩ := exists_adj_of_threeModPair_nonempty hG hBX hCX hBC hne
      exacts [.inr ⟨a, threeModPair_comm G X B C A ▸ ha, b, hb, hab⟩, .inl ⟨a, ha, b, hb, hab⟩]
  rcases hA_ord with hA | hU
  · rcases Set.eq_empty_or_nonempty (moduleInter G X A B) with hAB_e | hAB_n <;>
    rcases Set.eq_empty_or_nonempty (moduleInter G X A C) with hAC_e | hAC_n
    · exact ((nonempty_moduleInter_or_of_modulePrecedes_union hBX hCX hA).elim
        (·.ne_empty hAB_e) (·.ne_empty hAC_e)).elim
    · dsimp only [ruleFiveSplitOrder]; split_ifs with h0 h1 h2 hpf h2
      · exact ⟨.disjointB_AC, ⟨hA, hAC_n, hAB_e, h0⟩, rfl⟩
      · exact ⟨.joinAB_C, ⟨hA, hAC_n, hAB_e, h1⟩, rfl⟩
      · exact ⟨.chainACB, ⟨hA, hAC_n, h2⟩, rfl⟩
      · exact ⟨.joinAB_C, ⟨hA, hAC_n, hAB_e, h1⟩, rfl⟩
      · exact ⟨.chainACB, ⟨hA, hAC_n, h2⟩, rfl⟩
      · rcases hP with h | h | h; exacts [(h0 h).elim, (h1 h).elim, (h2 h).elim]
    · dsimp only [ruleFiveSplitOrder]; split_ifs with h0 h1 h2 hpf h2
      · exact ⟨.disjointC_AB, ⟨hA, hAB_n, hAC_e, h0⟩, rfl⟩
      · exact ⟨.chainABC, ⟨hA, hAB_n, h1⟩, rfl⟩
      · exact ⟨.joinAC_B, ⟨hA, hAB_n, hAC_e, h2⟩, rfl⟩
      · exact ⟨.chainABC, ⟨hA, hAB_n, h1⟩, rfl⟩
      · exact ⟨.joinAC_B, ⟨hA, hAB_n, hAC_e, h2⟩, rfl⟩
      · rcases hP with h | h | h; exacts [(h0 h).elim, (h1 h).elim, (h2 h).elim]
    · dsimp only [ruleFiveSplitOrder]; split_ifs with h0 h1 h2 hpf h2
      · exact ⟨.forkA_BC, ⟨hA, hAB_n, hAC_n, h0⟩, rfl⟩
      · exact ⟨.chainABC, ⟨hA, hAB_n, h1⟩, rfl⟩
      · exact ⟨.chainACB, ⟨hA, hAC_n, h2⟩, rfl⟩
      · exact ⟨.chainABC, ⟨hA, hAB_n, h1⟩, rfl⟩
      · exact ⟨.chainACB, ⟨hA, hAC_n, h2⟩, rfl⟩
      · rcases hP with h | h | h; exacts [(h0 h).elim, (h1 h).elim, (h2 h).elim]
  · have hU_e := Set.eq_empty_iff_forall_notMem.mp <| moduleInter_eq_empty_of_modulesUnordered
      hG hAX (Set.union_subset hBX hCX) (Disjoint.union_right hAB hAC) hU
    have hAB_e : moduleInter G X A B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      hU_e u ⟨hu.1, ruleOneModule_union hBX hCX ▸ .inl hu.2⟩
    have hAC_e : moduleInter G X A C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      hU_e u ⟨hu.1, ruleOneModule_union hBX hCX ▸ .inr hu.2⟩
    dsimp only [ruleFiveSplitOrder]; split_ifs with h0 h1 h2 hpf h2
    · exact ⟨.unorderedABC, ⟨hU, hAB_e, hAC_e, h0⟩, rfl⟩
    · exact ⟨.disjointA_BC, ⟨hU, hAB_e, hAC_e, h1⟩, rfl⟩
    · exact ⟨.disjointA_CB, ⟨hU, hAB_e, hAC_e, h2⟩, rfl⟩
    · exact ⟨.disjointA_BC, ⟨hU, hAB_e, hAC_e, h1⟩, rfl⟩
    · exact ⟨.disjointA_CB, ⟨hU, hAB_e, hAC_e, h2⟩, rfl⟩
    · rcases hP with h | h | h; exacts [(h0 h).elim, (h1 h).elim, (h2 h).elim]

/-- Inductive step of Algorithm 1 on `J : Digraph (Fin (k + 1))` with supplied split ordering
`ordBC : SplitModuleOrder`, applying `repairedRuleSixUpdateGraph` at `Fin.last k`. -/
def stepAlgGraphWith (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V) (k : ℕ)
    (hk : k < s) (J : Digraph (Fin (k + 1))) (ordBC : SplitModuleOrder) : Digraph (Fin (k + 2)) :=
  (repairedRuleSixUpdateGraph G X J (Fin.last k) (algModuleObs X_star k hk) (X_star ⟨k, hk⟩)
    (tailObs X_star (k + 1)) ordBC).mapEquiv (splitFinEquiv k)
theorem stepAlgGraphWith_def (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V) (k : ℕ)
    (hk : k < s) (J : Digraph (Fin (k + 1))) (ordBC : SplitModuleOrder) :
    stepAlgGraphWith G X X_star k hk J ordBC =
      (repairedRuleSixUpdateGraph G X J (Fin.last k) (algModuleObs X_star k hk) (X_star ⟨k, hk⟩)
        (tailObs X_star (k + 1)) ordBC).mapEquiv (splitFinEquiv k) := (rfl)

/-- Rule 5 split order selected at step `k` of Algorithm 1: applies `ruleFiveSplitOrder` relative
to ancestor group `A = ⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i` when
`ancestorModules J (Fin.last k)` is nonempty, and falls back to `ruleTwoOrder` when `Fin.last k`
has no ancestors in `J` (Rule 5.2(a) / 5.3). -/
noncomputable def algStepOrder (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (k : ℕ) (hk : k < s) (J : Digraph (Fin (k + 1))) (preferForward : Bool := true) :
    SplitModuleOrder := by
  classical
  exact if ancestorModules J (Fin.last k) = ∅ then
    ruleTwoOrder G X (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) preferForward
  else
    ruleFiveSplitOrder G X
      (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i)
      (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) preferForward
theorem algStepOrder_def (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V) (k : ℕ)
    (hk : k < s) (J : Digraph (Fin (k + 1))) (preferForward : Bool) :
    algStepOrder G X X_star k hk J preferForward = by
      classical
      exact if ancestorModules J (Fin.last k) = ∅ then
        ruleTwoOrder G X (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) preferForward
      else
        ruleFiveSplitOrder G X
          (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i)
          (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) preferForward := (rfl)

/-- Rule 5 inductive step of Algorithm 1 (`\label{alg1}`, lines 4 and 9–10). -/
noncomputable def stepAlgGraph (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (k : ℕ) (hk : k < s) (J : Digraph (Fin (k + 1))) (preferForward : Bool := true) :
    Digraph (Fin (k + 2)) :=
  stepAlgGraphWith G X X_star k hk J (algStepOrder G X X_star k hk J preferForward)
theorem stepAlgGraph_def (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V) (k : ℕ)
    (hk : k < s) (J : Digraph (Fin (k + 1))) (preferForward : Bool) :
    stepAlgGraph G X X_star k hk J preferForward =
      stepAlgGraphWith G X X_star k hk J (algStepOrder G X X_star k hk J preferForward) := (rfl)

/-- `stepAlgGraph` preserves `IsCompatibleModuleOrderingGraph` across all Rule 5 split cases,
including Rule 5.1(a)(ii) forks. -/
theorem isCompatibleModuleOrderingGraph_stepAlgGraph [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) {k : ℕ} (hk : k < s) (hk' : k + 1 < s)
    {J : Digraph (Fin (k + 1))}
    (hJ : IsCompatibleModuleOrderingGraph G X (algModuleObs X_star k hk) J)
    (preferForward : Bool := true) :
    IsCompatibleModuleOrderingGraph G X (algModuleObs X_star (k + 1) hk')
      (stepAlgGraph G X X_star k hk J preferForward) := by
  have hcompat : (paramInter G X (X_star ⟨k, hk⟩) (tailObs X_star (k + 1))).Nonempty →
      algStepOrder G X X_star k hk J preferForward = .leftToRight ∨
        algStepOrder G X X_star k hk J preferForward = .rightToLeft ∨
        (algStepOrder G X X_star k hk J preferForward = .unordered ∧
          threeModPair G X (X_star ⟨k, hk⟩) (tailObs X_star (k + 1))
            (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i) = ∅) := by
    intro hne; dsimp only [algStepOrder]; split_ifs with hanc
    · exact (ruleTwoOrder_eq_leftOrRight_of_paramInter_nonempty hG (hX _) (tailObs_subset hX _)
        (disjoint_X_star_tailObs hdisj hk) preferForward hne).elim .inl (fun h ↦ .inr (.inl h))
    · exact ruleFiveSplitOrder_compatible hG (hX _) (tailObs_subset hX _)
        (disjoint_X_star_tailObs hdisj hk) preferForward
  have htr := isCompatibleModuleOrderingGraph_mapEquiv
    (IsCompatibleModuleOrderingGraph.repairedRuleSixUpdateGraph hJ (Fin.last k)
      (fun i _ ↦ algModuleObs_subset hX k hk i) (hX _) (tailObs_subset hX _)
      (by rw [algModuleObs_last, tailObs_eq_union_succ X_star hk]) hcompat) (splitFinEquiv k)
  rwa [splitModuleMap_comp_splitFinEquiv_symm X_star hk hk'] at htr

/-- Rule 5.1(a)(ii) fork step preservation for `stepAlgGraphWith` with `ordBC = .unordered`. -/
theorem isCompatibleModuleOrderingGraph_stepAlgGraphWith_fork {G : Digraph V} {s : ℕ} {X : Set V}
    {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X) {k : ℕ} (hk : k < s) (hk' : k + 1 < s)
    {J : Digraph (Fin (k + 1))}
    (hJ : IsCompatibleModuleOrderingGraph G X (algModuleObs X_star k hk) J)
    (h3 : threeModPair G X (X_star ⟨k, hk⟩) (tailObs X_star (k + 1))
      (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i) = ∅) :
    IsCompatibleModuleOrderingGraph G X (algModuleObs X_star (k + 1) hk')
      (stepAlgGraphWith G X X_star k hk J .unordered) := by
  have htr := isCompatibleModuleOrderingGraph_mapEquiv
    (IsCompatibleModuleOrderingGraph.repairedRuleSixUpdateGraph hJ (Fin.last k)
      (fun i _ ↦ algModuleObs_subset hX k hk i) (hX _) (tailObs_subset hX _)
      (by rw [algModuleObs_last, tailObs_eq_union_succ X_star hk])
      (fun _ ↦ .inr (.inr ⟨rfl, h3⟩))) (splitFinEquiv k)
  rwa [splitModuleMap_comp_splitFinEquiv_symm X_star hk hk'] at htr

/-- Direct Rule 5 correspondence for `stepAlgGraph`: whenever the ancestor group `A` of
`Fin.last k` is empty or satisfies $A \rightharpoonup T$ / $(A, T)$ unordered, `stepAlgGraph`
agrees with `stepAlgGraphWith ... ord5.toSplitOrder` for a `ThreeModuleOrdering` satisfying
`IsRuleFiveOrdering G X A (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) ord5`. -/
theorem stepAlgGraph_isRuleFiveOrdering [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) {k : ℕ} (hk : k < s)
    (J : Digraph (Fin (k + 1))) (preferForward : Bool := true)
    (hA_ord : ancestorModules J (Fin.last k) = ∅ ∨
      ModulePrecedes G X (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i)
        (tailObs X_star k) ∨
      ModulesUnordered G X (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i)
        (tailObs X_star k)) :
    ∃ ord5 : ThreeModuleOrdering,
      IsRuleFiveOrdering G X (⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i)
        (X_star ⟨k, hk⟩) (tailObs X_star (k + 1)) ord5 ∧
        stepAlgGraph G X X_star k hk J preferForward =
          stepAlgGraphWith G X X_star k hk J ord5.toSplitOrder := by
  set A := ⋃ i ∈ ancestorModules J (Fin.last k), algModuleObs X_star k hk i
  set B := X_star ⟨k, hk⟩; set C := tailObs X_star (k + 1)
  have hsplit : tailObs X_star k = B ∪ C := tailObs_eq_union_succ X_star hk
  by_cases hanc : ancestorModules J (Fin.last k) = ∅
  · have hA0 : A = ∅ := by simp [A, hanc]
    have hR0 : ruleOneModule G X A = ∅ := by
      rw [hA0, ruleOneModule_def, Digraph.ancestorSet_empty]
    have hU : ModulesUnordered G X A (B ∪ C) :=
      ⟨fun ⟨_, hu, _, _, _⟩ ↦ by simp [mem_moduleInter_iff, hR0] at hu,
       fun ⟨_, hu, _, _, _⟩ ↦ by simp [mem_moduleInter_iff, hR0] at hu⟩
    have hAB_e : moduleInter G X A B = ∅ := by ext u; simp [mem_moduleInter_iff, hR0]
    have hAC_e : moduleInter G X A C = ∅ := by ext u; simp [mem_moduleInter_iff, hR0]
    have hmp_to_3 : ∀ {S T : Set V}, ModulePrecedes G X S T → ThreeModEdgeBC G X A S T :=
      fun {S T} ⟨u, hu, v, hv, huv⟩ ↦
        ⟨u, ⟨hu, by simp [hR0]⟩, v, .inl ⟨hv.1, fun h ↦ h.elim (by simp [hR0]) hv.2⟩, huv⟩
    rw [stepAlgGraph_def, algStepOrder_def]; simp only [hanc, ↓reduceIte]
    dsimp only [ruleTwoOrder]; split_ifs with h1 h2 hpf h2
    · exact ⟨.disjointA_BC, ⟨hU, hAB_e, hAC_e, hmp_to_3 h1⟩, rfl⟩
    · exact ⟨.disjointA_CB, ⟨hU, hAB_e, hAC_e, hmp_to_3 h2⟩, rfl⟩
    · exact ⟨.disjointA_BC, ⟨hU, hAB_e, hAC_e, hmp_to_3 h1⟩, rfl⟩
    · exact ⟨.disjointA_CB, ⟨hU, hAB_e, hAC_e, hmp_to_3 h2⟩, rfl⟩
    · have hmi := moduleInter_eq_empty_of_modulesUnordered hG (hX _) (tailObs_subset hX _)
        (disjoint_X_star_tailObs hdisj hk) ⟨h1, h2⟩
      exact ⟨.unorderedABC, ⟨hU, hAB_e, hAC_e, Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        Set.eq_empty_iff_forall_notMem.mp hmi u hu.1⟩, rfl⟩
  · have hA_disj : Disjoint A (tailObs X_star k) := Set.disjoint_left.mpr fun v hvA hvT ↦ by
      simp only [A, Set.mem_iUnion] at hvA; obtain ⟨i, hi, hvi⟩ := hvA
      rw [← algModuleObs_last X_star k hk] at hvT
      exact Set.disjoint_left.mp
        (pairwise_disjoint_algModuleObs hdisj k hk (mem_ancestorModules_iff.mp hi).1) hvi hvT
    have hA_ord' : ModulePrecedes G X A (B ∪ C) ∨ ModulesUnordered G X A (B ∪ C) :=
      hsplit ▸ hA_ord.resolve_left hanc
    obtain ⟨ord5, hord5, heq⟩ := exists_isRuleFiveOrdering_eq_ruleFiveSplitOrder hG
      (Set.iUnion₂_subset fun i _ ↦ algModuleObs_subset hX k hk i) (hX _) (tailObs_subset hX _)
      (hA_disj.mono_right (hsplit ▸ Set.subset_union_left))
      (hA_disj.mono_right (hsplit ▸ Set.subset_union_right))
      (disjoint_X_star_tailObs hdisj hk) hA_ord' preferForward
    refine ⟨ord5, hord5, ?_⟩
    rw [stepAlgGraph_def, algStepOrder_def]; simp only [hanc, ↓reduceIte, ← heq]

/-- Intermediate ordering graph built by Algorithm 1 up to stage `k < s` on `Fin (k + 1)`. -/
noncomputable def algGraphUpTo (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (preferForward : Bool := true) : ∀ (k : ℕ), k < s → Digraph (Fin (k + 1))
  | 0, _ => ⊥
  | 1, hk => initialAlgGraph G X X_star (Nat.succ_le_of_lt hk) preferForward
  | k + 1, hk => stepAlgGraph G X X_star k (Nat.lt_of_succ_lt hk)
      (algGraphUpTo G X X_star preferForward k (Nat.lt_of_succ_lt hk)) preferForward

theorem isCompatibleModuleOrderingGraph_algGraphUpTo [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) (preferForward : Bool := true) :
    ∀ (k : ℕ) (hk : k < s),
      IsCompatibleModuleOrderingGraph G X (algModuleObs X_star k hk)
        (algGraphUpTo G X X_star preferForward k hk)
  | 0, _ => ⟨Digraph.isAcyclic_bot, fun i j hij _ ↦
      (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim⟩
  | 1, hk => (isModuleOrderingGraph_initialAlgGraph hG hX hdisj (Nat.succ_le_of_lt hk)
      preferForward).isCompatibleModuleOrderingGraph
  | k + 1, hk => by
    cases k with
    | zero =>
      exact (isModuleOrderingGraph_initialAlgGraph hG hX hdisj (Nat.succ_le_of_lt hk)
        preferForward).isCompatibleModuleOrderingGraph
    | succ m =>
      exact isCompatibleModuleOrderingGraph_stepAlgGraph hG hX hdisj (Nat.lt_of_succ_lt hk) hk
        (isCompatibleModuleOrderingGraph_algGraphUpTo hG hX hdisj preferForward (m + 1)
          (Nat.lt_of_succ_lt hk))
        preferForward

/-- Final module ordering graph on `Fin s` produced by Algorithm 1. -/
noncomputable def algFinalGraph (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (hs : 1 ≤ s) (preferForward : Bool := true) : Digraph (Fin s) :=
  (algGraphUpTo G X X_star preferForward (s - 1) (Nat.sub_lt hs zero_lt_one)).mapEquiv
    (finCongr (Nat.sub_add_cancel hs))
theorem algFinalGraph_def (G : Digraph V) (X : Set V) {s : ℕ} (X_star : Fin s → Set V)
    (hs : 1 ≤ s) (preferForward : Bool) :
    algFinalGraph G X X_star hs preferForward =
      (algGraphUpTo G X X_star preferForward (s - 1) (Nat.sub_lt hs zero_lt_one)).mapEquiv
        (finCongr (Nat.sub_add_cancel hs)) := (rfl)

/-- Algorithm 1's output `algFinalGraph` satisfies `IsCompatibleModuleOrderingGraph G X X_star`. -/
theorem isCompatibleModuleOrderingGraph_algFinalGraph [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) (hs : 1 ≤ s)
    (preferForward : Bool := true) :
    IsCompatibleModuleOrderingGraph G X X_star (algFinalGraph G X X_star hs preferForward) := by
  have htr := isCompatibleModuleOrderingGraph_mapEquiv
    (isCompatibleModuleOrderingGraph_algGraphUpTo hG hX hdisj
      preferForward (s - 1) (Nat.sub_lt hs zero_lt_one)) (finCongr (Nat.sub_add_cancel hs))
  have hfun : algModuleObs X_star (s - 1) (Nat.sub_lt hs zero_lt_one) ∘
      (finCongr (Nat.sub_add_cancel hs)).symm = X_star := by
    ext i v; rw [Function.comp_apply, algModuleObs_final_eq X_star hs]; rfl
  rwa [hfun] at htr

/-- The Definition 10 cut density `M.orderingGraphCutProd` for Algorithm 1's `algFinalGraph`
integrates to `1` over `Xᶜ`. -/
theorem DAGMarkovModel.marginalize_algFinalGraph_orderingGraphCutProd_eq_one [Fintype V]
    {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {s : ℕ} {X : Set V} {X_star : Fin s → Set V} (hX : ∀ i, X_star i ⊆ X)
    (hdisj : Pairwise (Function.onFun Disjoint X_star)) (hs : 1 ≤ s)
    (preferForward : Bool := true)
    (hZ : ∀ i z, M.moduleCondNorm X (X_star i)
      (orderingGraphParamInter G X (algFinalGraph G X X_star hs preferForward) X_star i) z ≠ 0)
    (x : ∀ v, Ω v) :
    M.marginalize Xᶜ (M.orderingGraphCutProd X (algFinalGraph G X X_star hs preferForward) X_star)
      x = 1 :=
  M.marginalize_orderingGraphCutProd_eq_one_of_compatible hG hX
    (isCompatibleModuleOrderingGraph_algFinalGraph hG hX hdisj hs preferForward) hZ x

private lemma splitFinEquiv_one_symm_eq :
    (splitFinEquiv 1).symm 0 = .inr ⟨0, by decide⟩ ∧
    (splitFinEquiv 1).symm 1 = .inl false ∧ (splitFinEquiv 1).symm 2 = .inl true :=
  ⟨(splitFinEquiv 1).symm_apply_eq.mpr rfl, (splitFinEquiv 1).symm_apply_eq.mpr rfl,
    (splitFinEquiv 1).symm_apply_eq.mpr rfl⟩

/-- On the 4-vertex fork DAG $0 \to 1, 0 \to 2, 0 \to 3$ with observables $X = \{1, 2, 3\}$
partitioned into $\{1\}, \{2\}, \{3\}$, Algorithm 1 (`algFinalGraph`) outputs the exact Rule
5.1(a)(ii) fork $0 \to 1$, $0 \to 2$ with modules $1$ and $2$ unordered. -/
theorem exists_fin_four_algFinalGraph_fork :
    ∃ (G : Digraph (Fin 4)) (X : Set (Fin 4)) (X_star : Fin 3 → Set (Fin 4)),
      G.IsAcyclic ∧ (∀ i, X_star i ⊆ X) ∧ Pairwise (Function.onFun Disjoint X_star) ∧
      (algFinalGraph G X X_star (by omega) true).Adj 0 1 ∧
      (algFinalGraph G X X_star (by omega) true).Adj 0 2 ∧
      ¬ (algFinalGraph G X X_star (by omega) true).Adj 1 2 ∧
      ¬ (algFinalGraph G X X_star (by omega) true).Adj 2 1 := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)⟩
  let X : Set (Fin 4) := {1, 2, 3}
  let X_star : Fin 3 → Set (Fin 4) := fun | 0 => {1} | 1 => {2} | 2 => {3}
  have hacyc : G.IsAcyclic := by
    have hlt : ∀ {a b : Fin 4}, TransGen G.Adj a b → a.val < b.val := fun h ↦ by
      induction h with
      | single h => rcases h with ⟨rfl, rfl | rfl | rfl⟩ <;> decide
      | tail _ h ih => exact ih.trans (by rcases h with ⟨rfl, rfl | rfl | rfl⟩ <;> decide)
    exact fun v hv ↦ Nat.lt_irrefl v.val (hlt hv)
  have hX : ∀ i, X_star i ⊆ X := fun i ↦ by fin_cases i <;> simp [X_star, X]
  have hdisj : Pairwise (Function.onFun Disjoint X_star) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, X_star]
  have hmod : ∀ S : Set (Fin 4), S ⊆ X → S.Nonempty → ruleOneModule G X S = {0} ∪ S :=
    fun S hSX ⟨s, hs⟩ ↦ Set.ext fun u ↦ ⟨fun ⟨v, hv, huv⟩ ↦ by
      cases huv using ReflTransGen.head_induction_on with
      | refl => exact .inr hv
      | @head _ _ hab _ => exact .inl ((Digraph.deleteInEdges_adj ..).mp hab).2.1,
    fun hu ↦ hu.elim (fun h ↦ ⟨s, hs, .single ((Digraph.deleteInEdges_adj ..).mpr
      ⟨fun h' ↦ h'.2 hs, h, by have := hSX hs; fin_cases s <;> simp_all [X]⟩)⟩)
      (fun huS ↦ ⟨u, huS, .refl⟩)⟩
  have htail2 : tailObs X_star 2 = X_star 2 := tailObs_eq_singleton_last X_star (by omega) rfl
  have hm0 : ruleOneModule G X (X_star 0) = {0, 1} := hmod _ (hX 0) ⟨1, rfl⟩
  have hm1 : ruleOneModule G X (X_star 1) = {0, 2} := hmod _ (hX 1) ⟨2, rfl⟩
  have hm2 : ruleOneModule G X (X_star 2) = {0, 3} := hmod _ (hX 2) ⟨3, rfl⟩
  have hmT1 : ruleOneModule G X (tailObs X_star 1) = {0, 2, 3} := by
    rw [tailObs_eq_union_succ X_star (by omega : 1 < 3), htail2,
      ruleOneModule_union (hX 1) (hX 2), hm1, hm2]; ext u; fin_cases u <;> decide
  have hr2 : ruleTwoOrder G X (X_star 0) (tailObs X_star 1) true = .leftToRight := by
    have h01 : ModulePrecedes G X (X_star 0) (tailObs X_star 1) :=
      ⟨0, by rw [mem_moduleInter_iff, hm0, hmT1]; decide,
       2, by rw [mem_moduleDiff_iff, hmT1, hm0]; decide, ⟨rfl, .inr (.inl rfl)⟩⟩
    dsimp only [ruleTwoOrder]; split_ifs <;> simp_all
  have hinit01 : (initialAlgGraph G X X_star (by omega) true).Adj 0 1 := by
    rw [initialAlgGraph_def]; dsimp only; rw [hr2]; exact ⟨rfl, rfl⟩
  have hanc : ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1) = {0} := by
    ext i; rw [mem_ancestorModules_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hne, _⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ h ▸ ⟨by decide, .single hinit01⟩⟩
  have hA : (⋃ i ∈ ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1),
      algModuleObs X_star 1 (by omega) i) = X_star 0 := by rw [hanc]; ext v; simp
  have h3e : threeModPair G X (X_star 1) (tailObs X_star 2) (X_star 0) = ∅ := by
    ext u; simp only [mem_threeModPair_iff, htail2, hm0, hm1, hm2, Set.mem_empty_iff_false,
      iff_false]; fin_cases u <;> decide
  have hstepOrd : algStepOrder G X X_star 1 (by omega)
      (initialAlgGraph G X X_star (by omega) true) true = .unordered := by
    have hne : ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1) ≠ ∅ := by
      rw [hanc]; exact Set.singleton_ne_empty 0
    rw [algStepOrder_def]; simp only [hne, ↓reduceIte, hA]
    change ruleFiveSplitOrder G X (X_star 0) (X_star 1) (tailObs X_star 2) true = .unordered
    dsimp only [ruleFiveSplitOrder]; simp only [h3e, ↓reduceIte]
  have hfin : ∀ a b : Fin 3, (algFinalGraph G X X_star (by omega) true).Adj a b ↔
      (repairedRuleSixUpdateGraph G X (initialAlgGraph G X X_star (by omega) true) (Fin.last 1)
        (algModuleObs X_star 1 (by omega)) (X_star 1) (tailObs X_star 2) .unordered).Adj
        ((splitFinEquiv 1).symm a) ((splitFinEquiv 1).symm b) := fun a b ↦ by
    rw [algFinalGraph_def, Digraph.mapEquiv_adj]; change (stepAlgGraph G X X_star 1 (by omega)
      (initialAlgGraph G X X_star (by omega) true) true).Adj a b ↔ _
    rw [stepAlgGraph_def, hstepOrd, stepAlgGraphWith_def, Digraph.mapEquiv_adj]
  obtain ⟨hsy0, hsy1, hsy2⟩ := splitFinEquiv_one_symm_eq
  refine ⟨G, X, X_star, hacyc, hX, hdisj, ?_, ?_, ?_, ?_⟩
  · rw [hfin 0 1, hsy0, hsy1]; refine ⟨by rw [hanc]; rfl, ⟨0, ?_⟩⟩
    rw [algModuleObs_lt _ (by omega : 1 < 3) (by decide : (0 : Fin 2).val < 1),
      mem_moduleInter_iff, hm0, hm1]; decide
  · rw [hfin 0 2, hsy0, hsy2]; refine ⟨by rw [hanc]; rfl, ⟨0, ?_⟩⟩
    rw [algModuleObs_lt _ (by omega : 1 < 3) (by decide : (0 : Fin 2).val < 1), htail2,
      mem_moduleInter_iff, hm0, hm2]; decide
  · rw [hfin 1 2, hsy1, hsy2]; rintro h; cases h
  · rw [hfin 2 1, hsy1, hsy2]; rintro h; cases h

/-- On the 5-vertex acyclic DAG ($\theta_1 \to x_A, \theta_1 \to x_B, \theta_1 \to \theta_2,
\theta_2 \to x_C, x_C \to x_B$) where Rule 2 gives $B \rightharpoonup C$ while Rule 5.1(a)(i)
uniquely mandates $A \rightharpoonup C \rightharpoonup B$, Algorithm 1 (`algFinalGraph`) outputs
$0 \to 2 \to 1$ (`Adj 0 2`, `Adj 2 1`, `¬ Adj 1 2`). -/
theorem exists_fin_five_algFinalGraph_ruleFive_reversed :
    ∃ (G : Digraph (Fin 5)) (X : Set (Fin 5)) (X_star : Fin 3 → Set (Fin 5)),
      G.IsAcyclic ∧ (∀ i, X_star i ⊆ X) ∧ Pairwise (Function.onFun Disjoint X_star) ∧
      (algFinalGraph G X X_star (by omega) true).Adj 0 2 ∧
      (algFinalGraph G X X_star (by omega) true).Adj 2 1 ∧
      ¬ (algFinalGraph G X X_star (by omega) true).Adj 1 2 := by
  let G : Digraph (Fin 5) := ⟨fun u v ↦
    (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 3)⟩
  let X : Set (Fin 5) := {2, 3, 4}
  let X_star : Fin 3 → Set (Fin 5) := fun | 0 => {2} | 1 => {3} | 2 => {4}
  have hacyc : G.IsAcyclic := by
    let rk : Fin 5 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 2 | 4 => 2 | 3 => 3
    have hstep : ∀ {a b : Fin 5}, G.Adj a b → rk a < rk b := by decide
    have hlt : ∀ {a b : Fin 5}, TransGen G.Adj a b → rk a < rk b := fun h ↦ by
      induction h with | single h => exact hstep h | tail _ h ih => exact ih.trans (hstep h)
    exact fun v hv ↦ (hlt hv).ne rfl
  have hX : ∀ i, X_star i ⊆ X := fun i ↦ by fin_cases i <;> simp [X_star, X]
  have hdisj : Pairwise (Function.onFun Disjoint X_star) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, X_star]
  have hinv : ∀ (S T : Set (Fin 5)), S ⊆ T → (∀ u v, (G.deleteInEdges (X \ S)).Adj u v →
      v ∈ T → u ∈ T) → ruleOneModule G X S ⊆ T := fun S T hST hcl _ ⟨_, hv, huv⟩ ↦
    huv.head_induction_on (hST hv) fun hab _ ih ↦ hcl _ _ hab ih
  have hm0 : ruleOneModule G X (X_star 0) = {0, 2} := Set.Subset.antisymm
    (hinv _ _ (by simp [X_star]) fun u v huv hv ↦ by
      have hG := ((Digraph.deleteInEdges_adj ..).mp huv).2
      revert hG hv; fin_cases u <;> fin_cases v <;> decide)
    (fun u hu ↦ by rcases hu with rfl | rfl
                   · exact ⟨2, rfl, .single ((Digraph.deleteInEdges_adj ..).mpr
                       ⟨fun h ↦ h.2 rfl, .inl ⟨rfl, rfl⟩⟩)⟩
                   · exact ⟨2, rfl, .refl⟩)
  have hm1 : ruleOneModule G X (X_star 1) = {0, 3, 4} := Set.Subset.antisymm
    (hinv _ _ (by simp [X_star]) fun u v huv hv ↦ by
      obtain ⟨hnot, hG⟩ := (Digraph.deleteInEdges_adj ..).mp huv
      revert hnot hG hv; fin_cases u <;> fin_cases v <;> simp [X, X_star, G])
    (fun u hu ↦ by rcases hu with rfl | rfl | rfl
                   · exact ⟨3, rfl, .single ((Digraph.deleteInEdges_adj ..).mpr
                       ⟨fun h ↦ h.2 rfl, .inr (.inl ⟨rfl, rfl⟩)⟩)⟩
                   · exact ⟨3, rfl, .refl⟩
                   · exact ⟨3, rfl, .single ((Digraph.deleteInEdges_adj ..).mpr
                       ⟨fun h ↦ h.2 rfl, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩)⟩)
  have hm2 : ruleOneModule G X (X_star 2) = {0, 1, 4} := Set.Subset.antisymm
    (hinv _ _ (by simp [X_star]) fun u v huv hv ↦ by
      have hG := ((Digraph.deleteInEdges_adj ..).mp huv).2
      revert hG hv; fin_cases u <;> fin_cases v <;> decide)
    (fun u hu ↦ by rcases hu with rfl | rfl | rfl
                   · exact ⟨4, rfl, .head ((Digraph.deleteInEdges_adj ..).mpr
                         ⟨fun h ↦ by simp [X] at h, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)
                       (.single ((Digraph.deleteInEdges_adj ..).mpr
                         ⟨fun h ↦ h.2 rfl, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩))⟩
                   · exact ⟨4, rfl, .single ((Digraph.deleteInEdges_adj ..).mpr
                       ⟨fun h ↦ h.2 rfl, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩)⟩
                   · exact ⟨4, rfl, .refl⟩)
  have htail2 : tailObs X_star 2 = X_star 2 := tailObs_eq_singleton_last X_star (by omega) rfl
  have hmT1 : ruleOneModule G X (tailObs X_star 1) = {0, 1, 3, 4} := by
    rw [tailObs_eq_union_succ X_star (by omega : 1 < 3), htail2,
      ruleOneModule_union (hX 1) (hX 2), hm1, hm2]; ext u; fin_cases u <;> decide
  have hr2 : ruleTwoOrder G X (X_star 0) (tailObs X_star 1) true = .leftToRight := by
    have h01 : ModulePrecedes G X (X_star 0) (tailObs X_star 1) :=
      ⟨0, by rw [mem_moduleInter_iff, hm0, hmT1]; decide,
       3, by rw [mem_moduleDiff_iff, hmT1, hm0]; decide, .inr (.inl ⟨rfl, rfl⟩)⟩
    dsimp only [ruleTwoOrder]; split_ifs <;> simp_all
  have hinit01 : (initialAlgGraph G X X_star (by omega) true).Adj 0 1 := by
    rw [initialAlgGraph_def]; dsimp only; rw [hr2]; exact ⟨rfl, rfl⟩
  have hanc : ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1) = {0} := by
    ext i; rw [mem_ancestorModules_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hne, _⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ h ▸ ⟨by decide, .single hinit01⟩⟩
  have hA : (⋃ i ∈ ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1),
      algModuleObs X_star 1 (by omega) i) = X_star 0 := by rw [hanc]; ext v; simp
  have h3pair : threeModPair G X (X_star 1) (tailObs X_star 2) (X_star 0) = {4} := by
    ext u; simp only [mem_threeModPair_iff, htail2, hm0, hm1, hm2, Set.mem_singleton_iff]
    fin_cases u <;> decide
  have hnotBC : ¬ ThreeModEdgeBC G X (X_star 0) (X_star 1) (tailObs X_star 2) := by
    rintro ⟨b, hb, c, hc, hbc⟩; rw [h3pair] at hb; cases Set.mem_singleton_iff.mp hb
    simp only [Set.mem_union, mem_threeModOnly_iff, htail2, hm0, hm1, hm2, X_star] at hc
    fin_cases c <;> revert hc hbc <;> decide
  have hCB : ThreeModEdgeBC G X (X_star 0) (tailObs X_star 2) (X_star 1) :=
    ⟨4, by rw [threeModPair_comm, h3pair]; rfl, 3, .inr rfl, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩
  have hstepOrd : algStepOrder G X X_star 1 (by omega)
      (initialAlgGraph G X X_star (by omega) true) true = .rightToLeft := by
    have hne : ancestorModules (initialAlgGraph G X X_star (by omega) true) (Fin.last 1) ≠ ∅ := by
      rw [hanc]; exact Set.singleton_ne_empty 0
    rw [algStepOrder_def]; simp only [hne, ↓reduceIte, hA]
    change ruleFiveSplitOrder G X (X_star 0) (X_star 1) (tailObs X_star 2) true = .rightToLeft
    dsimp only [ruleFiveSplitOrder]
    simp only [h3pair, Set.singleton_ne_empty, ↓reduceIte, hnotBC, hCB]
  have hfin : ∀ a b : Fin 3, (algFinalGraph G X X_star (by omega) true).Adj a b ↔
      (repairedRuleSixUpdateGraph G X (initialAlgGraph G X X_star (by omega) true) (Fin.last 1)
        (algModuleObs X_star 1 (by omega)) (X_star 1) (tailObs X_star 2) .rightToLeft).Adj
        ((splitFinEquiv 1).symm a) ((splitFinEquiv 1).symm b) := fun a b ↦ by
    rw [algFinalGraph_def, Digraph.mapEquiv_adj]; change (stepAlgGraph G X X_star 1 (by omega)
      (initialAlgGraph G X X_star (by omega) true) true).Adj a b ↔ _
    rw [stepAlgGraph_def, hstepOrd, stepAlgGraphWith_def, Digraph.mapEquiv_adj]
  obtain ⟨hsy0, hsy1, hsy2⟩ := splitFinEquiv_one_symm_eq
  refine ⟨G, X, X_star, hacyc, hX, hdisj, ?_, ?_, ?_⟩
  · rw [hfin 0 2, hsy0, hsy2]; refine ⟨by rw [hanc]; rfl, ⟨0, ?_⟩⟩
    rw [algModuleObs_lt _ (by omega : 1 < 3) (by decide : (0 : Fin 2).val < 1), htail2,
      mem_moduleInter_iff, hm0, hm2]; decide
  · rw [hfin 2 1, hsy1, hsy2]; rfl
  · rw [hfin 1 2, hsy1, hsy2]; rintro h; cases h

end SequentialAlgorithm

-- 4. Section 3.2.1 Longitudinal Chain Specialization
section LongitudinalChain

/-- The $T$-module chain ordering digraph $0 \to 1 \to \dots \to T - 1$ on `Fin T`. -/
def longitudinalChainGraph (T : ℕ) : Digraph (Fin T) where Adj i j := i.val + 1 = j.val
theorem longitudinalChainGraph_def (T : ℕ) :
    longitudinalChainGraph T = ⟨fun i j ↦ i.val + 1 = j.val⟩ := (rfl)
@[simp, grind =] theorem longitudinalChainGraph_adj (T : ℕ) (i j : Fin T) :
    (longitudinalChainGraph T).Adj i j ↔ i.val + 1 = j.val := .rfl

/-- `longitudinalChainGraph T` is acyclic for every `T`. -/
theorem isAcyclic_longitudinalChainGraph (T : ℕ) : (longitudinalChainGraph T).IsAcyclic := by
  have hlt : ∀ {a b : Fin T}, TransGen (longitudinalChainGraph T).Adj a b → a.val < b.val := by
    intro a b hab; induction hab with
    | single h => rw [longitudinalChainGraph_adj] at h; omega
    | tail _ h ih => rw [longitudinalChainGraph_adj] at h; omega
  exact fun i hi ↦ Nat.lt_irrefl i.val (hlt hi)

/-- Directed reachability in `longitudinalChainGraph T` coincides with `<` on `Fin T`. -/
theorem transGen_longitudinalChainGraph_iff {T : ℕ} {i j : Fin T} :
    TransGen (longitudinalChainGraph T).Adj i j ↔ i.val < j.val := by
  refine ⟨fun h ↦ ?_, fun hij ↦ ?_⟩
  · induction h with
    | single h => rw [longitudinalChainGraph_adj] at h; omega
    | tail _ h ih => rw [longitudinalChainGraph_adj] at h; omega
  · have hgo : ∀ k : ℕ, i.val + 1 ≤ k → ∀ hk : k < T,
        TransGen (longitudinalChainGraph T).Adj i ⟨k, hk⟩ := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => intro _; exact .single ((longitudinalChainGraph_adj T _ _).mpr rfl)
      | succ _ _ ih =>
        intro hm1
        exact (ih (Nat.lt_of_succ_lt hm1)).tail ((longitudinalChainGraph_adj T _ _).mpr rfl)
    exact hgo j.val hij j.isLt

@[grind =] theorem mem_ancestorModules_longitudinalChainGraph_iff {T : ℕ} {i t : Fin T} :
    i ∈ ancestorModules (longitudinalChainGraph T) t ↔ i.val < t.val := by
  rw [mem_ancestorModules_iff, transGen_longitudinalChainGraph_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.ne_of_lt h, h⟩⟩

/-- Ancestor modules of `t` in `longitudinalChainGraph T` are `{i : Fin T | i.val < t.val}`. -/
theorem ancestorModules_longitudinalChainGraph (T : ℕ) (t : Fin T) :
    ancestorModules (longitudinalChainGraph T) t = {i : Fin T | i.val < t.val} :=
  Set.ext fun _ ↦ mem_ancestorModules_longitudinalChainGraph_iff

/-- `longitudinalChainGraph T` satisfies `IsModuleOrderingGraph` for `(longitudinalDAG T)`,
`(longitudinalObs T)`, and `fun t ↦ {.obsX t}`. -/
theorem isModuleOrderingGraph_longitudinalChainGraph (T : ℕ) :
    IsModuleOrderingGraph (longitudinalDAG T) (longitudinalObs T) (fun t ↦ {.obsX t})
      (longitudinalChainGraph T) :=
  ⟨isAcyclic_longitudinalChainGraph T, fun _ _ hij _ ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
    (fun h ↦ .inl (transGen_longitudinalChainGraph_iff.mpr h))
    fun h ↦ .inr (transGen_longitudinalChainGraph_iff.mpr h)⟩

private lemma longitudinalObs_singleton_subset {T : ℕ} (t : Fin T) :
    ({.obsX t} : Set (LongitudinalNode T)) ⊆ longitudinalObs T := fun _ hv ↦
  ⟨t, Set.mem_singleton_iff.mp hv⟩
private lemma theta_notMem_longitudinalObs {T : ℕ} (t : Fin T) :
    .theta t ∉ longitudinalObs T := fun ⟨_, h⟩ ↦ by cases h
private lemma intercept_notMem_longitudinalObs {T : ℕ} (t : Fin T) :
    .intercept t ∉ longitudinalObs T := fun ⟨_, h⟩ ↦ by cases h

/-- At $t = 0$, `orderingGraphParamInter` for `longitudinalChainGraph T` is empty. -/
theorem orderingGraphParamInter_longitudinal_zero {T : ℕ} {t : Fin T} (ht : t.val = 0) :
    orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T) (longitudinalChainGraph T)
      (fun r ↦ {.obsX r}) t = ∅ := by
  ext u; simp only [mem_orderingGraphParamInter_iff, mem_ancestorModuleVars_iff,
    mem_ancestorModules_longitudinalChainGraph_iff, ht, Nat.not_lt_zero, false_and,
    exists_false, and_false, Set.mem_empty_iff_false]

/-- For $0 < t$, `orderingGraphParamInter` for `longitudinalChainGraph T` equals
`{.theta ⟨t.val - 1, _⟩}`. -/
theorem orderingGraphParamInter_longitudinal_pos {T : ℕ} {t : Fin T} (ht : 0 < t.val) :
    orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T) (longitudinalChainGraph T)
      (fun r ↦ {.obsX r}) t = {.theta ⟨t.val - 1, Nat.sub_lt_of_lt t.isLt⟩} := by
  let tPrev : Fin T := ⟨t.val - 1, Nat.sub_lt_of_lt t.isLt⟩
  have hsucc : tPrev.val + 1 < T := by dsimp [tPrev]; omega
  have hinter := moduleInter_longitudinal_succ hsucc
  rw [show (⟨tPrev.val + 1, hsucc⟩ : Fin T) = t from Fin.ext (by dsimp [tPrev]; omega)] at hinter
  ext u; simp only [mem_orderingGraphParamInter_iff, mem_ruleOneParams_iff,
    mem_ancestorModuleVars_iff, mem_ancestorModules_longitudinalChainGraph_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hut, _⟩, i, hit, hui⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hit) with hlt | heq
    · exact ((Set.eq_empty_iff_forall_notMem.mp
        (moduleInter_longitudinal_eq_empty_of_lt hlt t.isLt)) u
        (mem_moduleInter_iff.mpr ⟨by simpa using hui, hut⟩)).elim
    · have hu_mem : u ∈ moduleInter (longitudinalDAG T) (longitudinalObs T)
          {.obsX tPrev} {.obsX t} :=
        mem_moduleInter_iff.mpr ⟨(Fin.ext (by dsimp [tPrev]; omega) : i = tPrev) ▸ hui, hut⟩
      rwa [hinter, Set.mem_singleton_iff] at hu_mem
  · rintro rfl
    have hmem : LongitudinalNode.theta tPrev ∈ moduleInter (longitudinalDAG T) (longitudinalObs T)
        {.obsX tPrev} {.obsX t} := by rw [hinter]; rfl
    obtain ⟨hm1, hm2⟩ := mem_moduleInter_iff.mp hmem
    exact ⟨⟨hm2, theta_notMem_longitudinalObs tPrev⟩, tPrev, by dsimp [tPrev]; omega, hm1⟩

/-- For every period `t : Fin T`, `orderingGraphParamDiff` for `longitudinalChainGraph T` equals
`{.theta t, .intercept t}`. -/
theorem orderingGraphParamDiff_longitudinal {T : ℕ} (t : Fin T) :
    orderingGraphParamDiff (longitudinalDAG T) (longitudinalObs T) (longitudinalChainGraph T)
      (fun r ↦ {.obsX r}) t = {.theta t, .intercept t} := by
  ext u
  have hiff : u ∈ orderingGraphParamDiff (longitudinalDAG T) (longitudinalObs T)
      (longitudinalChainGraph T) (fun r ↦ {.obsX r}) t ↔
      u ∈ ruleOneModule (longitudinalDAG T) (longitudinalObs T) {.obsX t} ∧ u ∉ longitudinalObs T ∧
        u ∉ orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T)
          (longitudinalChainGraph T) (fun r ↦ {.obsX r}) t := by
    simp only [mem_orderingGraphParamDiff_iff, mem_ruleOneParams_iff,
      mem_orderingGraphParamInter_iff]; tauto
  rw [hiff]; by_cases ht : 0 < t.val
  · rw [orderingGraphParamInter_longitudinal_pos ht, ruleOneModule_longitudinal_pos ht t.isLt]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, huX, hnot⟩ ↦ ?_, ?_⟩
    · rcases h1 with rfl | rfl | rfl | rfl
      exacts [(hnot rfl).elim, .inl rfl, .inr rfl,
        (huX (longitudinalObs_singleton_subset t rfl)).elim]
    · rintro (rfl | rfl)
      · refine ⟨.inr (.inl rfl), theta_notMem_longitudinalObs t, fun h ↦ ?_⟩
        have := LongitudinalNode.theta.inj h; simp [Fin.ext_iff] at this; omega
      · exact ⟨.inr (.inr (.inl rfl)), intercept_notMem_longitudinalObs t, fun h ↦ by cases h⟩
  · have ht0 : t.val = 0 := Nat.eq_zero_of_not_pos ht
    have ht_eq : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext ht0
    rw [orderingGraphParamInter_longitudinal_zero ht0, ht_eq,
      ruleOneModule_longitudinal_zero (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      not_false_eq_true, and_true]
    refine ⟨fun ⟨h1, huX⟩ ↦ ?_, ?_⟩
    · rcases h1 with rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, (huX (longitudinalObs_singleton_subset _ rfl)).elim]
    · rintro (rfl | rfl)
      exacts [⟨.inl rfl, theta_notMem_longitudinalObs _⟩,
        ⟨.inr (.inl rfl), intercept_notMem_longitudinalObs _⟩]

/-- `orderingGraphComplParams` of the longitudinal single-period partition is empty. -/
theorem orderingGraphComplParams_longitudinal (T : ℕ) :
    orderingGraphComplParams (longitudinalDAG T) (longitudinalObs T) (fun t : Fin T ↦ {.obsX t}) =
      ∅ := by
  ext u; simp only [mem_orderingGraphComplParams_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  intro hnot; cases u with
  | obsX t => exact (hnot ⟨t, subset_ruleOneModule _ _ _ rfl⟩).elim
  | theta t =>
    by_cases ht : 0 < t.val
    · exact (hnot ⟨t, ruleOneModule_longitudinal_pos ht t.isLt ▸ .inr (.inl rfl)⟩).elim
    · have ht_eq : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ :=
        Fin.ext (Nat.eq_zero_of_not_pos ht)
      exact (hnot ⟨t, ht_eq ▸ ruleOneModule_longitudinal_zero
        (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt) ▸ .inl rfl⟩).elim
  | intercept t =>
    by_cases ht : 0 < t.val
    · exact (hnot ⟨t, ruleOneModule_longitudinal_pos ht t.isLt ▸ .inr (.inr (.inl rfl))⟩).elim
    · have ht_eq : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ :=
        Fin.ext (Nat.eq_zero_of_not_pos ht)
      exact (hnot ⟨t, ht_eq ▸ ruleOneModule_longitudinal_zero
        (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt) ▸ .inr (.inl rfl)⟩).elim

/-- For any `DAGMarkovModel` on `longitudinalDAG T`, `orderingGraphCutProd` along
`longitudinalChainGraph T` equals the sequential product of unconditional period-0 and conditional
period-`t` (`0 < t.val`) module posteriors. -/
theorem orderingGraphCutProd_longitudinal_eq {T : ℕ} {Ω : LongitudinalNode T → Type*}
    [∀ v, MeasurableSpace (Ω v)] (M : DAGMarkovModel (longitudinalDAG T) Ω) (x : ∀ v, Ω v) :
    M.orderingGraphCutProd (longitudinalObs T) (longitudinalChainGraph T) (fun t ↦ {.obsX t}) x =
      ∏ t : Fin T, if 0 < t.val then
        M.moduleCondPosterior (longitudinalObs T) {.obsX t}
          {.theta ⟨t.val - 1, Nat.sub_lt_of_lt t.isLt⟩} x
      else M.modulePosterior (longitudinalObs T)
        {.obsX ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩} x := by
  rw [DAGMarkovModel.orderingGraphCutProd_def, orderingGraphComplParams_longitudinal,
    M.subFactorProd_empty, one_mul]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [M.orderingGraphCutFactor_def]; split_ifs with ht
  · rw [orderingGraphParamInter_longitudinal_pos ht]
  · have ht0 : t.val = 0 := Nat.eq_zero_of_not_pos ht
    rw [orderingGraphParamInter_longitudinal_zero ht0, M.moduleCondPosterior_empty,
      show t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ from Fin.ext ht0]

/-- Exact bivariate Gaussian product formula for `orderingGraphCutProd` on
`longitudinalGaussianModel T n p q f hf`. -/
theorem orderingGraphCutProd_longitudinalGaussianModel_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q f hf).orderingGraphCutProd (longitudinalObs T)
        (longitudinalChainGraph T) (fun t ↦ {.obsX t}) x =
      ∏ t : Fin T, TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (longitudinalCutPostMean n (p t) (q t) (WithLp.ofLp (x (.obsX t)))
          (if 0 < t.val then f (x (.theta ⟨t.val - 1, Nat.sub_lt_of_lt t.isLt⟩)) else 0)))
        (longitudinalPrecisionInv n (p t))
        (WithLp.toLp 2 ![x (.intercept t), x (.theta t)]) := by
  rw [orderingGraphCutProd_longitudinal_eq]
  refine Finset.prod_congr rfl fun t _ ↦ ?_; split_ifs with ht
  · exact longitudinalGaussianModel_moduleCondPosterior_eq p q hf t ht x
  · have ht_eq : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ :=
      Fin.ext (Nat.eq_zero_of_not_pos ht)
    rw [longitudinalGaussianModel_modulePosterior_zero_eq
      (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt) p q hf x, ← ht_eq]

/-- Every conditional module normalizer along `longitudinalChainGraph T` in
`longitudinalGaussianModel T n p q f hf` is nonzero. -/
theorem longitudinalGaussianModel_moduleCondNorm_ne_zero {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (t : Fin T) (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q f hf).moduleCondNorm (longitudinalObs T) {.obsX t}
        (orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T)
          (longitudinalChainGraph T) (fun r ↦ {.obsX r}) t) x ≠ 0 := by
  set M := longitudinalGaussianModel T n p q f hf
  intro h0
  have hzero : M.moduleCondPosterior (longitudinalObs T) {.obsX t}
      (orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T)
        (longitudinalChainGraph T) (fun r ↦ {.obsX r}) t) x = 0 := by
    rw [M.moduleCondPosterior_def, h0, div_zero]
  have hpos : 0 < M.moduleCondPosterior (longitudinalObs T) {.obsX t}
      (orderingGraphParamInter (longitudinalDAG T) (longitudinalObs T)
        (longitudinalChainGraph T) (fun r ↦ {.obsX r}) t) x := by
    by_cases ht : 0 < t.val
    · rw [orderingGraphParamInter_longitudinal_pos ht,
        longitudinalGaussianModel_moduleCondPosterior_eq p q hf t ht x]
      exact TauCeti.Probability.multivariateGaussianPDFReal_pos
        (longitudinalPrecisionInv_posDef n (p t)).det_pos _ _
    · have ht0 : t.val = 0 := Nat.eq_zero_of_not_pos ht
      have ht_eq : t = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext ht0
      rw [orderingGraphParamInter_longitudinal_zero ht0, M.moduleCondPosterior_empty, ht_eq,
        longitudinalGaussianModel_modulePosterior_zero_eq
          (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt) p q hf x]
      exact TauCeti.Probability.multivariateGaussianPDFReal_pos
        (longitudinalPrecisionInv_posDef n (p _)).det_pos _ _
  exact hpos.ne' hzero

/-- Unconditional normalization to `1` of the longitudinal ordering-graph cut posterior density
for `longitudinalGaussianModel T n p q f hf` over `(longitudinalObs T)ᶜ`. -/
theorem marginalize_longitudinalChainGraph_cutProd_eq_one {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q f hf).marginalize (longitudinalObs T)ᶜ
      ((longitudinalGaussianModel T n p q f hf).orderingGraphCutProd (longitudinalObs T)
        (longitudinalChainGraph T) (fun t ↦ {.obsX t})) x = 1 :=
  (longitudinalGaussianModel T n p q f hf).marginalize_orderingGraphCutProd_eq_one
    (isAcyclic_longitudinalDAG T) longitudinalObs_singleton_subset
    (isModuleOrderingGraph_longitudinalChainGraph T)
    (longitudinalGaussianModel_moduleCondNorm_ne_zero p q hf) x

end LongitudinalChain

end Papers.arxiv_2211_03274
