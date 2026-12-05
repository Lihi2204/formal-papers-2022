module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2211_07000.Defs

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# Vertex Addition and Deletion in $O(1)$ Time and Space

This module formalizes Section 3.3 and Theorem `thm:result:vertex:add:del:complexity`
(`main.tex:504-510`) of Ali Shakiba, "Online Correlation Clustering for Dynamic Complete
Signed Graphs" (`arXiv:2211.07000`):

- Adding a new vertex $v$ with all negatively signed incident edges (`addIsolatedVertex`)
  leaves all existing neighborhoods, non-agreements, $\varepsilon$-agreements, agreement counts,
  and $\varepsilon$-lightness statuses unchanged, and updates the offline clustering by adding
  the singleton cluster $\{v\}$: $\mathcal{C}_t = \mathcal{C}_{t-1} \cup \{\{v\}\}$.
- Deleting an existing vertex $v$ with all negatively signed incident edges
  (`deleteIsolatedVertex`) leaves all remaining neighborhoods, non-agreements,
  $\varepsilon$-agreements, agreement counts, and $\varepsilon$-lightness statuses unchanged,
  and updates the offline clustering by removing the singleton cluster $\{v\}$:
  $\mathcal{C}_t = \mathcal{C}_{t-1} \setminus \{\{v\}\}$.
- Both operations are realized as explicit `Cslib.DataStructure.Memory.Prog` RAM procedures
  (`addIsolatedVertexProg`, `deleteIsolatedVertexProg`) running in $O(1)$ memory operations
  (`memoryCost = 10` and `memoryCost = 5`, respectively) and $O(1)$ extra working memory
  (`0` newly allocated cells beyond the maintained graph/clustering tables).

## Main definitions

- `addIsolatedVertex`, `deleteIsolatedVertex`: graph-level vertex insertion and deletion for
  all-negative incident edges.
- `DynamicVertexLayout`, `DynamicVertexInvariant`, `addIsolatedVertexProg`,
  `deleteIsolatedVertexProg`: RAM representation and $O(1)$ update procedures.

## Main results

- `offlineClustering_addIsolatedVertex`: exact clustering update
  $\mathcal{C}_t = \mathcal{C}_{t-1} \cup \{\{v\}\}$.
- `offlineClustering_deleteIsolatedVertex`: exact clustering update
  $\mathcal{C}_t = \mathcal{C}_{t-1} \setminus \{\{v\}\}$.
- `thm_result_vertex_add_complexity`, `thm_result_vertex_del_complexity`:
  Theorem `thm:result:vertex:add:del:complexity` (`main.tex:506-509`).

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3.3.
-/

public section

namespace Papers.arxiv_2211_07000

section GraphOperations

variable {V : Type*}

/-- Adding a new vertex `none` to $G^+$ with all incident edges negatively signed (i.e., no
positive edges incident to `none`). -/
@[expose]
public def addIsolatedVertex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some x, some y => G.Adj x y
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

public instance instDecidableRelAddIsolatedVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (addIsolatedVertex G).Adj := by
  intro a b
  cases a <;> cases b
  · exact isFalse id
  · exact isFalse id
  · exact isFalse id
  · change Decidable (G.Adj _ _); infer_instance

/-- Deleting an existing vertex `v` from $G^+$ yields the induced subgraph on `{w // w ≠ v}`. -/
@[expose]
public def deleteIsolatedVertex (G : SimpleGraph V) (v : V) :
    SimpleGraph {w : V // w ≠ v} :=
  G.induce {w : V | w ≠ v}

public instance instDecidableRelDeleteIsolatedVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : DecidableRel (deleteIsolatedVertex G v).Adj := by
  intro a b
  change Decidable (G.Adj a.1 b.1)
  infer_instance

section AddVertexBasic

variable [Fintype V]

public theorem addIsolatedVertex_neighborFinset_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) :
    (addIsolatedVertex G).neighborFinset (some a) =
      (G.neighborFinset a).map ⟨Option.some, Option.some_injective V⟩ := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
  cases x with
  | none =>
    simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
    exact id
  | some b =>
    simp only [Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
      SimpleGraph.mem_neighborFinset]
    rfl

public theorem addIsolatedVertex_neighborFinset_none (G : SimpleGraph V) [DecidableRel G.Adj] :
    (addIsolatedVertex G).neighborFinset none = ∅ := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  cases x <;> simp [addIsolatedVertex]

public theorem addIsolatedVertex_degree_some (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (addIsolatedVertex G).degree (some a) = G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addIsolatedVertex_neighborFinset_some,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

public theorem addIsolatedVertex_degree_none (G : SimpleGraph V) [DecidableRel G.Adj] :
    (addIsolatedVertex G).degree none = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addIsolatedVertex_neighborFinset_none]
  rfl

end AddVertexBasic

variable [Fintype V] [DecidableEq V]

private theorem card_symmDiff_map_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (s t : Finset α) :
    (symmDiff (s.map f) (t.map f)).card = (symmDiff s t).card := by
  have h : symmDiff (s.map f) (t.map f) = (symmDiff s t).map f := by
    ext b
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
      · exact ⟨a, Or.inl ⟨ha, fun h => hnot ⟨a, h, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨ha, fun h => hnot ⟨a, h, rfl⟩⟩, rfl⟩
    · rintro ⟨a, (⟨has, hat⟩ | ⟨hat, has⟩), rfl⟩
      · refine Or.inl ⟨⟨a, has, rfl⟩, ?_⟩
        rintro ⟨a', ha', heq⟩
        exact hat (f.injective heq ▸ ha')
      · refine Or.inr ⟨⟨a, hat, rfl⟩, ?_⟩
        rintro ⟨a', ha', heq⟩
        exact has (f.injective heq ▸ ha')
  rw [h, Finset.card_map]

public theorem addIsolatedVertex_nonAgreement_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    nonAgreement (addIsolatedVertex G) (some a) (some b) = nonAgreement G a b := by
  rw [nonAgreement_eq, nonAgreement_eq, addIsolatedVertex_neighborFinset_some,
    addIsolatedVertex_neighborFinset_some, addIsolatedVertex_degree_some,
    addIsolatedVertex_degree_some, card_symmDiff_map_emb]

public theorem addIsolatedVertex_isEpsAgreement_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (a b : V) :
    IsEpsAgreement (addIsolatedVertex G) ε (some a) (some b) ↔ IsEpsAgreement G ε a b := by
  rw [isEpsAgreement_iff, isEpsAgreement_iff, addIsolatedVertex_nonAgreement_some]
  rfl

public theorem addIsolatedVertex_not_isEpsAgreement_none (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (x : Option V) :
    ¬ IsEpsAgreement (addIsolatedVertex G) ε none x := by
  intro h
  exact isEpsAgreement_adj h

public theorem addIsolatedVertex_agreeCount_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (a : V) :
    agreeCount (addIsolatedVertex G) ε (some a) = agreeCount G ε a := by
  rw [agreeCount_eq_card, agreeCount_eq_card]
  have h : agreeFinset (addIsolatedVertex G) ε (some a) =
      (agreeFinset G ε a).map ⟨Option.some, Option.some_injective V⟩ := by
    ext x
    cases x with
    | none =>
      simp only [mem_agreeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
        and_false, exists_false, iff_false]
      intro h
      exact isEpsAgreement_adj h
    | some b =>
      simp only [mem_agreeFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
        exists_eq_right, addIsolatedVertex_isEpsAgreement_some]
  rw [h, Finset.card_map]

public theorem addIsolatedVertex_isEpsLight_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (a : V) :
    IsEpsLight (addIsolatedVertex G) ε (some a) ↔ IsEpsLight G ε a := by
  rw [isEpsLight_iff, isEpsLight_iff, addIsolatedVertex_agreeCount_some,
    addIsolatedVertex_degree_some]

public theorem addIsolatedVertex_sparsifiedGraph_adj_some (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (a b : V) :
    (sparsifiedGraph (addIsolatedVertex G) ε).Adj (some a) (some b) ↔
      (sparsifiedGraph G ε).Adj a b := by
  rw [sparsifiedGraph_adj, sparsifiedGraph_adj, addIsolatedVertex_isEpsAgreement_some,
    addIsolatedVertex_isEpsLight_some, addIsolatedVertex_isEpsLight_some]

public theorem addIsolatedVertex_sparsifiedGraph_not_adj_none (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (x : Option V) :
    ¬ (sparsifiedGraph (addIsolatedVertex G) ε).Adj none x := by
  intro h
  exact addIsolatedVertex_not_isEpsAgreement_none G ε x ((sparsifiedGraph_adj ..).mp h).1

private theorem addIsolatedVertex_reachable_some_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (a b : V) :
    (sparsifiedGraph (addIsolatedVertex G) ε).Reachable (some a) (some b) ↔
      (sparsifiedGraph G ε).Reachable a b := by
  constructor
  · rintro ⟨p⟩
    suffices ∀ {x y : Option V}, (sparsifiedGraph (addIsolatedVertex G) ε).Walk x y →
        ∀ a b : V, x = some a → y = some b → (sparsifiedGraph G ε).Reachable a b from
      this p a b rfl rfl
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb
      have hab : a = b := Option.some.inj (ha.symm.trans hb)
      subst hab
      exact SimpleGraph.Reachable.refl a
    | @cons u v w huv pvw ih =>
      intro a b hu hw
      subst hu
      cases v with
      | none =>
        exact absurd huv.symm (addIsolatedVertex_sparsifiedGraph_not_adj_none G ε (some a))
      | some c =>
        have hac : (sparsifiedGraph G ε).Adj a c :=
          (addIsolatedVertex_sparsifiedGraph_adj_some G ε a c).mp huv
        exact (SimpleGraph.Adj.reachable hac).trans (ih c b rfl hw)
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy pyz ih =>
      have hxy' : (sparsifiedGraph (addIsolatedVertex G) ε).Adj (some x) (some y) :=
        (addIsolatedVertex_sparsifiedGraph_adj_some G ε x y).mpr hxy
      exact (SimpleGraph.Adj.reachable hxy').trans ih

/-- Exact clustering update for `AddVertex` (`main.tex:505, 510`):
$\mathcal{C}_t = \mathcal{C}_{t-1} \cup \{\{v\}\}$. -/
public theorem offlineClustering_addIsolatedVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) :
    offlineClustering (addIsolatedVertex G) ε =
      (fun C : Set V => Option.some '' C) '' offlineClustering G ε ∪
        {({none} : Set (Option V))} := by
  ext C
  simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff, mem_offlineClustering_iff]
  constructor
  · rintro ⟨v₀, rfl⟩
    cases v₀ with
    | none =>
      right
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ =>
          exact absurd hadj (addIsolatedVertex_sparsifiedGraph_not_adj_none G ε _)
      · rintro rfl; exact SimpleGraph.Reachable.refl none
    | some a =>
      left
      refine ⟨{w : V | (sparsifiedGraph G ε).Reachable a w}, ⟨a, rfl⟩, ?_⟩
      ext x
      cases x with
      | none =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
          false_iff]
        rintro ⟨p⟩
        have h' := (SimpleGraph.Reachable.symm ⟨p⟩)
        rcases h' with ⟨q⟩
        cases q with
        | cons hadj _ =>
          exact addIsolatedVertex_sparsifiedGraph_not_adj_none G ε _ hadj
      | some b =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_right]
        exact (addIsolatedVertex_reachable_some_iff G ε a b).symm
  · rintro (⟨C₀, ⟨a, rfl⟩, rfl⟩ | rfl)
    · refine ⟨some a, ?_⟩
      ext x
      cases x with
      | none =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
          false_iff]
        intro hr
        rcases hr.symm with ⟨q⟩
        cases q with
        | cons hadj _ =>
          exact addIsolatedVertex_sparsifiedGraph_not_adj_none G ε _ hadj
      | some b =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_right]
        exact (addIsolatedVertex_reachable_some_iff G ε a b).symm
    · refine ⟨none, ?_⟩
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact SimpleGraph.Reachable.refl none
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ =>
          exact absurd hadj (addIsolatedVertex_sparsifiedGraph_not_adj_none G ε _)

/-- Deleting an isolated vertex `v` preserves all neighborhoods of remaining vertices. -/
public theorem deleteIsolatedVertex_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (a : {w : V // w ≠ v}) :
    ((deleteIsolatedVertex G v).neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset a.1 := by
  ext x
  rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨b, hab, rfl⟩
    exact (SimpleGraph.mem_neighborFinset (deleteIsolatedVertex G v) a b).mp hab
  · intro hax
    have hxv : x ≠ v := fun h => hiso a.1 (h ▸ hax.symm)
    exact ⟨⟨x, hxv⟩,
      (SimpleGraph.mem_neighborFinset (deleteIsolatedVertex G v) a ⟨x, hxv⟩).mpr hax, rfl⟩

public theorem deleteIsolatedVertex_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (a : {w : V // w ≠ v}) :
    (deleteIsolatedVertex G v).degree a = G.degree a.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← deleteIsolatedVertex_neighborFinset G hiso a, Finset.card_map]

public theorem deleteIsolatedVertex_nonAgreement (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (a b : {w : V // w ≠ v}) :
    nonAgreement (deleteIsolatedVertex G v) a b = nonAgreement G a.1 b.1 := by
  rw [nonAgreement_eq, nonAgreement_eq, deleteIsolatedVertex_degree G hiso a,
    deleteIsolatedVertex_degree G hiso b, ← deleteIsolatedVertex_neighborFinset G hiso a,
    ← deleteIsolatedVertex_neighborFinset G hiso b, card_symmDiff_map_emb]

public theorem deleteIsolatedVertex_isEpsAgreement (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) (a b : {w : V // w ≠ v}) :
    IsEpsAgreement (deleteIsolatedVertex G v) ε a b ↔ IsEpsAgreement G ε a.1 b.1 := by
  rw [isEpsAgreement_iff, isEpsAgreement_iff, deleteIsolatedVertex_nonAgreement G hiso]
  rfl

public theorem deleteIsolatedVertex_agreeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) (a : {w : V // w ≠ v}) :
    agreeCount (deleteIsolatedVertex G v) ε a = agreeCount G ε a.1 := by
  rw [agreeCount_eq_card, agreeCount_eq_card]
  have h : (agreeFinset (deleteIsolatedVertex G v) ε a).map
      ⟨Subtype.val, Subtype.val_injective⟩ = agreeFinset G ε a.1 := by
    ext x
    simp only [Finset.mem_map, mem_agreeFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (deleteIsolatedVertex_isEpsAgreement G hiso ε a b).mp hb
    · intro hax
      have hxv : x ≠ v := fun h => hiso a.1 (h ▸ (isEpsAgreement_adj hax).symm)
      exact ⟨⟨x, hxv⟩, (deleteIsolatedVertex_isEpsAgreement G hiso ε a ⟨x, hxv⟩).mpr hax, rfl⟩
  rw [← h, Finset.card_map]

public theorem deleteIsolatedVertex_isEpsLight (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) (a : {w : V // w ≠ v}) :
    IsEpsLight (deleteIsolatedVertex G v) ε a ↔ IsEpsLight G ε a.1 := by
  rw [isEpsLight_iff, isEpsLight_iff, deleteIsolatedVertex_agreeCount G hiso,
    deleteIsolatedVertex_degree G hiso]

public theorem deleteIsolatedVertex_sparsifiedGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) (a b : {w : V // w ≠ v}) :
    (sparsifiedGraph (deleteIsolatedVertex G v) ε).Adj a b ↔
      (sparsifiedGraph G ε).Adj a.1 b.1 := by
  rw [sparsifiedGraph_adj, sparsifiedGraph_adj, deleteIsolatedVertex_isEpsAgreement G hiso,
    deleteIsolatedVertex_isEpsLight G hiso, deleteIsolatedVertex_isEpsLight G hiso]

private theorem deleteIsolatedVertex_reachable_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) (a b : {w : V // w ≠ v}) :
    (sparsifiedGraph (deleteIsolatedVertex G v) ε).Reachable a b ↔
      (sparsifiedGraph G ε).Reachable a.1 b.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy pyz ih =>
      exact (SimpleGraph.Adj.reachable
        ((deleteIsolatedVertex_sparsifiedGraph_adj G hiso ε x y).mp hxy)).trans ih
  · rintro ⟨p⟩
    suffices ∀ {x y : V}, (sparsifiedGraph G ε).Walk x y →
        ∀ (hx : x ≠ v) (hy : y ≠ v),
          (sparsifiedGraph (deleteIsolatedVertex G v) ε).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
      this p a.2 b.2
    intro x y p
    induction p with
    | nil =>
      intro hx hy
      exact SimpleGraph.Reachable.refl _
    | @cons r s t hrs pst ih =>
      intro hr ht
      have hs : s ≠ v := fun h => hiso r (h ▸ (sparsifiedGraph_le G ε hrs).symm)
      have hrs' : (sparsifiedGraph (deleteIsolatedVertex G v) ε).Adj ⟨r, hr⟩ ⟨s, hs⟩ :=
        (deleteIsolatedVertex_sparsifiedGraph_adj G hiso ε ⟨r, hr⟩ ⟨s, hs⟩).mpr hrs
      exact (SimpleGraph.Adj.reachable hrs').trans (ih hs ht)

omit [Fintype V] [DecidableEq V] in
private theorem eq_of_reachable_of_isolated {G : SimpleGraph V} {v y : V}
    (hiso : ∀ w : V, ¬ G.Adj v w) (h : G.Reachable v y) : y = v := by
  rcases h with ⟨p⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

/-- Exact clustering update for `DeleteVertex` (`main.tex:505, 510`):
$\mathcal{C}_t = \mathcal{C}_{t-1} \setminus \{\{v\}\}$. -/
public theorem offlineClustering_deleteIsolatedVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hiso : ∀ w : V, ¬ G.Adj v w) (ε : ℝ) :
    (fun C : Set {w : V // w ≠ v} => Subtype.val '' C) ''
        offlineClustering (deleteIsolatedVertex G v) ε =
      offlineClustering G ε \ {({v} : Set V)} := by
  have hiso' : ∀ w : V, ¬ (sparsifiedGraph G ε).Adj v w :=
    fun w h => hiso w (sparsifiedGraph_le G ε h)
  ext C
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, mem_offlineClustering_iff]
  constructor
  · rintro ⟨C', ⟨a, rfl⟩, rfl⟩
    refine ⟨⟨a.1, ?_⟩, ?_⟩
    · ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, hab, rfl⟩
        exact (deleteIsolatedVertex_reachable_iff G hiso ε a b).mp hab
      · intro hax
        have hxv : x ≠ v := fun h => a.2 (eq_of_reachable_of_isolated hiso' (h ▸ hax.symm))
        exact ⟨⟨x, hxv⟩, (deleteIsolatedVertex_reachable_iff G hiso ε a ⟨x, hxv⟩).mpr hax, rfl⟩
    · intro hsing
      have ha_in : a.1 ∈ ({v} : Set V) := by
        rw [← hsing]
        exact ⟨a, SimpleGraph.Reachable.refl a, rfl⟩
      exact a.2 (Set.mem_singleton_iff.mp ha_in)
  · rintro ⟨⟨x, rfl⟩, hne⟩
    have hxv : x ≠ v := by
      intro h
      subst h
      apply hne
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨eq_of_reachable_of_isolated hiso', fun hy => hy ▸ SimpleGraph.Reachable.refl y⟩
    refine ⟨{b : {w : V // w ≠ v} |
        (sparsifiedGraph (deleteIsolatedVertex G v) ε).Reachable ⟨x, hxv⟩ b},
      ⟨⟨x, hxv⟩, rfl⟩, ?_⟩
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hxb, rfl⟩
      exact (deleteIsolatedVertex_reachable_iff G hiso ε ⟨x, hxv⟩ b).mp hxb
    · intro hxy
      have hyv : y ≠ v := fun h => hxv (eq_of_reachable_of_isolated hiso' (h ▸ hxy.symm))
      exact ⟨⟨y, hyv⟩, (deleteIsolatedVertex_reachable_iff G hiso ε ⟨x, hxv⟩ ⟨y, hyv⟩).mpr hxy, rfl⟩

end GraphOperations

section MemoryComplexity

open Cslib.DataStructure
open Cslib.WordRAM.Realization

/-- RAM table layout for maintaining dynamic vertex metadata and cluster assignments in
constant time and constant extra working memory (`thm:result:vertex:add:del:complexity`). -/
@[ext]
public structure DynamicVertexLayout where
  /-- Capacity (upper bound on vertex and cluster-ID indices). -/
  cap : ℕ
  /-- Base address of active-vertex indicator array (`0` = absent, `1` = active). -/
  activeBase : ℕ
  /-- Base address of positive-degree array. -/
  degBase : ℕ
  /-- Base address of $\agreecnt$ array. -/
  agreeCntBase : ℕ
  /-- Base address of $\varepsilon$-lightness indicator array (`0` = heavy, `1` = light). -/
  isLightBase : ℕ
  /-- Base address of per-vertex cluster ID array. -/
  clusterIdBase : ℕ
  /-- Base address of per-cluster size array (`0` = deleted/empty). -/
  clusterSizeBase : ℕ
  /-- Address storing the next fresh cluster ID. -/
  nextCidAddr : ℕ
  /-- Address storing the number of currently active vertices. -/
  numActiveAddr : ℕ

/-- Disjointness of the six parallel arrays and two scalar metadata cells in a
`DynamicVertexLayout`. -/
public def DynamicVertexLayout.Disjoint (L : DynamicVertexLayout) : Prop :=
  L.activeBase + L.cap ≤ L.degBase ∧
  L.degBase + L.cap ≤ L.agreeCntBase ∧
  L.agreeCntBase + L.cap ≤ L.isLightBase ∧
  L.isLightBase + L.cap ≤ L.clusterIdBase ∧
  L.clusterIdBase + L.cap ≤ L.clusterSizeBase ∧
  L.clusterSizeBase + L.cap ≤ L.nextCidAddr ∧
  L.nextCidAddr + 1 ≤ L.numActiveAddr

/-- Invariant tying a `Memory.State` under layout `L` to an active vertex subset
`active ⊆ Fin L.cap`, a positive graph `G` on `Fin L.cap` supported on `active`, and cluster
IDs matching the connected components of the sparsified graph on `active`. -/
public def DynamicVertexInvariant (L : DynamicVertexLayout) (s : Memory.State)
    (active : Finset (Fin L.cap)) (G : SimpleGraph (Fin L.cap)) [DecidableRel G.Adj]
    (ε : ℝ) : Prop :=
  s.mem L.numActiveAddr = active.card ∧
  s.mem L.nextCidAddr ≤ L.cap ∧
  (∀ u : Fin L.cap, s.mem (L.activeBase + u.val) = if u ∈ active then 1 else 0) ∧
  (∀ u ∈ active,
    s.mem (L.degBase + u.val) = G.degree u ∧
    s.mem (L.agreeCntBase + u.val) = agreeCount G ε u ∧
    (s.mem (L.isLightBase + u.val) = 1 ↔ IsEpsLight G ε u) ∧
    s.mem (L.clusterIdBase + u.val) < s.mem L.nextCidAddr) ∧
  (∀ u ∈ active, ∀ w ∈ active,
    s.mem (L.clusterIdBase + u.val) = s.mem (L.clusterIdBase + w.val) ↔
      (sparsifiedGraph G ε).Reachable u w)

/-- Explicit `Memory.Prog` implementation of `AddVertex(v)` (`main.tex:505-509`):
marks `vIdx` active with degree `0`, `agreeCnt = 0`, `isLight = 0`, assigns a fresh singleton
cluster ID `cid`, and increments `nextCid` and `numActive`. -/
public def addIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ) : Memory.Prog Unit :=
  Memory.read L.nextCidAddr >>= fun cid =>
  Memory.write L.nextCidAddr (cid + 1) >>= fun _ =>
  Memory.read L.numActiveAddr >>= fun cnt =>
  Memory.write L.numActiveAddr (cnt + 1) >>= fun _ =>
  Memory.write (L.activeBase + vIdx) 1 >>= fun _ =>
  Memory.write (L.degBase + vIdx) 0 >>= fun _ =>
  Memory.write (L.agreeCntBase + vIdx) 0 >>= fun _ =>
  Memory.write (L.isLightBase + vIdx) 0 >>= fun _ =>
  Memory.write (L.clusterIdBase + vIdx) cid >>= fun _ =>
  Memory.write (L.clusterSizeBase + cid) 1

/-- Explicit `Memory.Prog` implementation of `DeleteVertex(v)` (`main.tex:505-509`):
reads `vIdx`'s cluster ID, marks `vIdx` inactive, clears its singleton cluster size, and
decrements `numActive`. -/
public def deleteIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ) : Memory.Prog Unit :=
  Memory.read (L.clusterIdBase + vIdx) >>= fun cid =>
  Memory.write (L.activeBase + vIdx) 0 >>= fun _ =>
  Memory.write (L.clusterSizeBase + cid) 0 >>= fun _ =>
  Memory.read L.numActiveAddr >>= fun cnt =>
  Memory.write L.numActiveAddr (cnt - 1)

public theorem memoryCost_addIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ)
    (s : Memory.State) :
    memoryCost (addIsolatedVertexProg L vIdx) s = 10 := by
  unfold addIsolatedVertexProg
  simp [memoryCost_bind', memoryCost_read, memoryCost_write]

public theorem frontier_addIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (addIsolatedVertexProg L vIdx)).frontier = s.frontier := by
  rfl

public theorem memoryCost_deleteIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ)
    (s : Memory.State) :
    memoryCost (deleteIsolatedVertexProg L vIdx) s = 5 := by
  unfold deleteIsolatedVertexProg
  simp [memoryCost_bind', memoryCost_read, memoryCost_write]

public theorem frontier_deleteIsolatedVertexProg (L : DynamicVertexLayout) (vIdx : ℕ)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (deleteIsolatedVertexProg L vIdx)).frontier = s.frontier := by
  rfl

/-- Theorem `thm:result:vertex:add:del:complexity` (`AddVertex` part, `main.tex:506-509`):
adding an isolated vertex `v` preserves `DynamicVertexInvariant` (placing `v` in its own
fresh singleton cluster) in constant time (`memoryCost = 10`) and constant working memory
(`0` newly allocated cells). -/
public theorem thm_result_vertex_add_complexity (L : DynamicVertexLayout)
    (hdisj : L.Disjoint) (s : Memory.State)
    (active : Finset (Fin L.cap)) (G : SimpleGraph (Fin L.cap)) [DecidableRel G.Adj]
    (ε : ℝ) (v : Fin L.cap)
    (hinv : DynamicVertexInvariant L s active G ε)
    (hv_new : v ∉ active)
    (hcid_cap : s.mem L.nextCidAddr < L.cap)
    (hiso : ∀ w : Fin L.cap, ¬ G.Adj v w) :
    let s' := (Memory.spec 0).clientState s (addIsolatedVertexProg L v.val)
    DynamicVertexInvariant L s' (insert v active) G ε ∧
    memoryCost (addIsolatedVertexProg L v.val) s = 10 ∧
    s'.frontier = s.frontier := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  obtain ⟨hcnt, _, hact, hmeta, hcomp⟩ := hinv
  have hmem_s' : ∀ a,
      ((Memory.spec 0).clientState s (addIsolatedVertexProg L v.val)).mem a =
        Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (Function.update s.mem L.nextCidAddr (s.mem L.nextCidAddr + 1))
                      L.numActiveAddr (s.mem L.numActiveAddr + 1))
                    (L.activeBase + v.val) 1)
                  (L.degBase + v.val) 0)
                (L.agreeCntBase + v.val) 0)
              (L.isLightBase + v.val) 0)
            (L.clusterIdBase + v.val) (s.mem L.nextCidAddr))
          (L.clusterSizeBase + s.mem L.nextCidAddr) 1 a := by
    intro a
    have hnum_ne : L.numActiveAddr ≠ L.nextCidAddr := by omega
    change Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update s.mem L.nextCidAddr (s.mem L.nextCidAddr + 1))
                  L.numActiveAddr
                  (Function.update s.mem L.nextCidAddr (s.mem L.nextCidAddr + 1) L.numActiveAddr +
                    1))
                (L.activeBase + v.val) 1)
              (L.degBase + v.val) 0)
            (L.agreeCntBase + v.val) 0)
          (L.isLightBase + v.val) 0)
        (L.clusterIdBase + v.val) (s.mem L.nextCidAddr))
      (L.clusterSizeBase + s.mem L.nextCidAddr) 1 a = _
    rw [Function.update_of_ne hnum_ne]
  have hv_deg : G.degree v = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hne : G.neighborFinset v = ∅ := by
      ext w; simp [SimpleGraph.mem_neighborFinset, hiso]
    simp [hne]
  have hv_agree : agreeCount G ε v = 0 :=
    Nat.eq_zero_of_le_zero (hv_deg ▸ agreeCount_le_degree G ε v)
  have hv_nlight : ¬ IsEpsLight G ε v := not_isEpsLight_of_degree_zero hv_deg
  have hnext : ((Memory.spec 0).clientState s (addIsolatedVertexProg L v.val)).mem
      L.nextCidAddr = s.mem L.nextCidAddr + 1 := by
    rw [hmem_s']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    memoryCost_addIsolatedVertexProg L v.val s,
    frontier_addIsolatedVertexProg L v.val s⟩
  · rw [hmem_s']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self, hcnt, Finset.card_insert_of_notMem hv_new]
  · rw [hnext]; omega
  · intro u
    rw [hmem_s']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      simp
    · have hne_act : L.activeBase + u.val ≠ L.activeBase + v.val := by
        intro h; exact huv (Fin.ext (by omega))
      rw [Function.update_of_ne hne_act, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      simp [huv, hact u]
  · intro u hu
    rw [hnext]
    rcases Finset.mem_insert.mp hu with rfl | hu_old
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, hv_deg]
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self, hv_agree]
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
        simp [hv_nlight]
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_self]
        omega
    · have huv : u ≠ v := fun h => hv_new (h ▸ hu_old)
      have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      obtain ⟨hd, ha, hl, hcid⟩ := hmeta u hu_old
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hd]
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), ha]
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hl
      · rw [hmem_s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        omega
  · intro u hu w hw
    have hcid_eq : ∀ x : Fin L.cap,
        ((Memory.spec 0).clientState s (addIsolatedVertexProg L v.val)).mem
            (L.clusterIdBase + x.val) =
          if x = v then s.mem L.nextCidAddr else s.mem (L.clusterIdBase + x.val) := by
      intro x
      rw [hmem_s', Function.update_of_ne (by omega)]
      by_cases hxv : x = v
      · subst hxv
        simp [Function.update_self]
      · have hne2 : L.clusterIdBase + x.val ≠ L.clusterIdBase + v.val := by
          intro h; exact hxv (Fin.ext (by omega))
        rw [Function.update_of_ne hne2, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        simp [hxv]
    rw [hcid_eq u, hcid_eq w]
    rcases Finset.mem_insert.mp hu with rfl | hu_old <;>
    rcases Finset.mem_insert.mp hw with rfl | hw_old
    · simp
    · have hne_wv : w ≠ u := fun h => hv_new (h ▸ hw_old)
      have hcid_lt : s.mem (L.clusterIdBase + w.val) < s.mem L.nextCidAddr :=
        (hmeta w hw_old).2.2.2
      simp only [↓reduceIte, hne_wv]
      constructor
      · intro h; omega
      · rintro ⟨p⟩
        cases p with
        | nil => exact absurd rfl hne_wv
        | cons hadj _ => exact absurd (sparsifiedGraph_le G ε hadj) (hiso _)
    · have hne_uv : u ≠ w := fun h => hv_new (h ▸ hu_old)
      have hcid_lt : s.mem (L.clusterIdBase + u.val) < s.mem L.nextCidAddr :=
        (hmeta u hu_old).2.2.2
      simp only [hne_uv, ↓reduceIte]
      constructor
      · intro h; omega
      · intro hr
        rcases hr.symm with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hne_uv
        | cons hadj _ => exact absurd (sparsifiedGraph_le G ε hadj) (hiso _)
    · have hne_uv : u ≠ v := fun h => hv_new (h ▸ hu_old)
      have hne_wv : w ≠ v := fun h => hv_new (h ▸ hw_old)
      simp only [hne_uv, hne_wv, ↓reduceIte]
      exact hcomp u hu_old w hw_old

/-- Theorem `thm:result:vertex:add:del:complexity` (`DeleteVertex` part, `main.tex:506-509`):
deleting an active isolated vertex `v` preserves `DynamicVertexInvariant` on `active.erase v`,
keeps cluster IDs in exact correspondence with the connected components of the deleted graph
`deleteIsolatedVertex G v`, and runs in constant time (`memoryCost = 5`) and constant working
memory (`0` newly allocated cells). -/
public theorem thm_result_vertex_del_complexity (L : DynamicVertexLayout)
    (hdisj : L.Disjoint) (s : Memory.State)
    (active : Finset (Fin L.cap)) (G : SimpleGraph (Fin L.cap)) [DecidableRel G.Adj]
    (ε : ℝ) (v : Fin L.cap)
    (hinv : DynamicVertexInvariant L s active G ε)
    (hv_act : v ∈ active)
    (hiso : ∀ w : Fin L.cap, ¬ G.Adj v w) :
    let s' := (Memory.spec 0).clientState s (deleteIsolatedVertexProg L v.val)
    DynamicVertexInvariant L s' (active.erase v) G ε ∧
    (∀ (u : Fin L.cap) (hu : u ∈ active.erase v) (w : Fin L.cap) (hw : w ∈ active.erase v),
      s'.mem (L.clusterIdBase + u.val) = s'.mem (L.clusterIdBase + w.val) ↔
        (sparsifiedGraph (deleteIsolatedVertex G v) ε).Reachable
          ⟨u, (Finset.mem_erase.mp hu).1⟩ ⟨w, (Finset.mem_erase.mp hw).1⟩) ∧
    memoryCost (deleteIsolatedVertexProg L v.val) s = 5 ∧
    s'.frontier = s.frontier := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  obtain ⟨hcnt, hnext_le, hact, hmeta, hcomp⟩ := hinv
  have hvcid_lt : s.mem (L.clusterIdBase + v.val) < L.cap :=
    lt_of_lt_of_le (hmeta v hv_act).2.2.2 hnext_le
  have hmem_s' : ∀ a,
      ((Memory.spec 0).clientState s (deleteIsolatedVertexProg L v.val)).mem a =
        Function.update
          (Function.update
            (Function.update s.mem (L.activeBase + v.val) 0)
            (L.clusterSizeBase + s.mem (L.clusterIdBase + v.val)) 0)
          L.numActiveAddr (s.mem L.numActiveAddr - 1) a := by
    intro a
    have hne1 : L.numActiveAddr ≠ L.clusterSizeBase + s.mem (L.clusterIdBase + v.val) := by omega
    have hne2 : L.numActiveAddr ≠ L.activeBase + v.val := by omega
    change Function.update
      (Function.update
        (Function.update s.mem (L.activeBase + v.val) 0)
        (L.clusterSizeBase + s.mem (L.clusterIdBase + v.val)) 0)
      L.numActiveAddr
      (Function.update
        (Function.update s.mem (L.activeBase + v.val) 0)
        (L.clusterSizeBase + s.mem (L.clusterIdBase + v.val)) 0 L.numActiveAddr - 1) a = _
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hnext_eq : ((Memory.spec 0).clientState s (deleteIsolatedVertexProg L v.val)).mem
      L.nextCidAddr = s.mem L.nextCidAddr := by
    rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hcid_eq : ∀ x : Fin L.cap,
      ((Memory.spec 0).clientState s (deleteIsolatedVertexProg L v.val)).mem
          (L.clusterIdBase + x.val) = s.mem (L.clusterIdBase + x.val) := by
    intro x
    rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    memoryCost_deleteIsolatedVertexProg L v.val s,
    frontier_deleteIsolatedVertexProg L v.val s⟩
  · rw [hmem_s', Function.update_self, hcnt, Finset.card_erase_of_mem hv_act]
  · rw [hnext_eq]; exact hnext_le
  · intro u
    rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      simp
    · have hne3 : L.activeBase + u.val ≠ L.activeBase + v.val := by
        intro h; exact huv (Fin.ext (by omega))
      rw [Function.update_of_ne hne3, hact u]
      simp [huv]
  · intro u hu
    have hu_old : u ∈ active := (Finset.mem_erase.mp hu).2
    obtain ⟨hd, ha, hl, hcid⟩ := hmeta u hu_old
    rw [hnext_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hd]
    · rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), ha]
    · rw [hmem_s', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hl
    · rw [hcid_eq u]; exact hcid
  · intro u hu w hw
    have hu_old : u ∈ active := (Finset.mem_erase.mp hu).2
    have hw_old : w ∈ active := (Finset.mem_erase.mp hw).2
    rw [hcid_eq u, hcid_eq w]
    exact hcomp u hu_old w hw_old
  · intro u hu w hw
    have hu_old : u ∈ active := (Finset.mem_erase.mp hu).2
    have hw_old : w ∈ active := (Finset.mem_erase.mp hw).2
    rw [hcid_eq u, hcid_eq w, hcomp u hu_old w hw_old]
    exact (deleteIsolatedVertex_reachable_iff G hiso ε
      ⟨u, (Finset.mem_erase.mp hu).1⟩ ⟨w, (Finset.mem_erase.mp hw).1⟩).symm

/-- Canonical disjoint `DynamicVertexLayout` of capacity `cap`. -/
public abbrev canonicalDynamicVertexLayout (cap : ℕ) : DynamicVertexLayout where
  cap := cap
  activeBase := 0
  degBase := cap
  agreeCntBase := 2 * cap
  isLightBase := 3 * cap
  clusterIdBase := 4 * cap
  clusterSizeBase := 5 * cap
  nextCidAddr := 6 * cap
  numActiveAddr := 6 * cap + 1

/-- Joint non-vacuity witness for `thm_result_vertex_add_complexity` and
`thm_result_vertex_del_complexity`: any finite graph `G : SimpleGraph (Fin (n + 1))` whose spare
slot `v = ⟨n, _⟩` is isolated admits a `Memory.State` and active set `active = {i | i.val < n}`
under `canonicalDynamicVertexLayout (n + 1)` satisfying every hypothesis of
`thm_result_vertex_add_complexity` (and after running `addIsolatedVertexProg`, every hypothesis of
`thm_result_vertex_del_complexity`). -/
public theorem exists_dynamicVertexState {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (ε : ℝ) :
    ∃ (s : Memory.State) (active : Finset (Fin (n + 1))),
      (canonicalDynamicVertexLayout (n + 1)).Disjoint ∧
      DynamicVertexInvariant (canonicalDynamicVertexLayout (n + 1)) s active G ε ∧
      (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉ active ∧
      s.mem (canonicalDynamicVertexLayout (n + 1)).nextCidAddr < n + 1 := by
  classical
  let L := canonicalDynamicVertexLayout (n + 1)
  let v : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  change ∃ (s : Memory.State) (active : Finset (Fin (n + 1))),
    L.Disjoint ∧ DynamicVertexInvariant L s active G ε ∧ v ∉ active ∧
      s.mem L.nextCidAddr < n + 1
  let cap := n + 1
  let active : Finset (Fin cap) := Finset.univ.filter (fun i : Fin cap => i.val < n)
  have hcomp_ne : ∀ u : Fin cap, u ∈ active →
      (active.filter (fun w => (sparsifiedGraph G ε).Reachable u w)).Nonempty :=
    fun u hu => ⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩⟩
  let cidFun : Fin cap → ℕ := fun u =>
    if hu : u ∈ active then
      ((active.filter (fun w => (sparsifiedGraph G ε).Reachable u w)).min' (hcomp_ne u hu)).val
    else 0
  have hcid_lt : ∀ u ∈ active, cidFun u < n := by
    intro u hu
    dsimp only [cidFun]
    simp only [hu, ↓reduceDIte]
    have hmem := Finset.min'_mem _ (hcomp_ne u hu)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
  have hcid_eq : ∀ u ∈ active, ∀ w ∈ active,
      cidFun u = cidFun w ↔ (sparsifiedGraph G ε).Reachable u w := by
    intro u hu w hw
    dsimp only [cidFun]
    simp only [hu, hw, ↓reduceDIte]
    constructor
    · intro hval
      have hm_eq :
          (active.filter (fun x => (sparsifiedGraph G ε).Reachable u x)).min' (hcomp_ne u hu) =
          (active.filter (fun x => (sparsifiedGraph G ε).Reachable w x)).min' (hcomp_ne w hw) :=
        Fin.ext hval
      have hu_m := (Finset.mem_filter.mp (Finset.min'_mem _ (hcomp_ne u hu))).2
      have hw_m := (Finset.mem_filter.mp (Finset.min'_mem _ (hcomp_ne w hw))).2
      rw [← hm_eq] at hw_m
      exact hu_m.trans hw_m.symm
    · intro hreach
      have hset : active.filter (fun x => (sparsifiedGraph G ε).Reachable u x) =
          active.filter (fun x => (sparsifiedGraph G ε).Reachable w x) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, hux⟩ => ⟨hx, hreach.symm.trans hux⟩,
          fun ⟨hx, hwx⟩ => ⟨hx, hreach.trans hwx⟩⟩
      simp only [hset]
  let mem : ℕ → ℕ := fun a =>
    if h1 : a < cap then if (⟨a, h1⟩ : Fin cap) ∈ active then 1 else 0
    else if h2 : a < 2 * cap then G.degree ⟨a - cap, by omega⟩
    else if h3 : a < 3 * cap then agreeCount G ε ⟨a - 2 * cap, by omega⟩
    else if h4 : a < 4 * cap then if IsEpsLight G ε ⟨a - 3 * cap, by omega⟩ then 1 else 0
    else if h5 : a < 5 * cap then cidFun ⟨a - 4 * cap, by omega⟩
    else if a < 6 * cap then 0
    else if a = 6 * cap then n
    else if a = 6 * cap + 1 then active.card
    else 0
  refine ⟨⟨mem, 6 * cap + 2⟩, active,
    ⟨by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega,
     by dsimp only [L, canonicalDynamicVertexLayout]; omega⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
    simp only [
      show ¬ (6 * (n + 1) + 1 < n + 1) by omega,
      show ¬ (6 * (n + 1) + 1 < 2 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) + 1 < 3 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) + 1 < 4 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) + 1 < 5 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) + 1 < 6 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) + 1 = 6 * (n + 1)) by omega,
      ↓reduceDIte, ↓reduceIte]
  · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
    simp only [
      show ¬ (6 * (n + 1) < n + 1) by omega,
      show ¬ (6 * (n + 1) < 2 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 3 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 4 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 5 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 6 * (n + 1)) by omega,
      ↓reduceDIte, ↓reduceIte]
    omega
  · intro u
    have hu_lt : u.val < n + 1 := u.isLt
    dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
    rw [Nat.zero_add]
    simp only [hu_lt, ↓reduceDIte, Fin.eta]
  · intro u hu
    have hu_lt : u.val < n + 1 := u.isLt
    have hnext : mem L.nextCidAddr = n := by
      dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (6 * (n + 1) < n + 1) by omega,
        show ¬ (6 * (n + 1) < 2 * (n + 1)) by omega,
        show ¬ (6 * (n + 1) < 3 * (n + 1)) by omega,
        show ¬ (6 * (n + 1) < 4 * (n + 1)) by omega,
        show ¬ (6 * (n + 1) < 5 * (n + 1)) by omega,
        show ¬ (6 * (n + 1) < 6 * (n + 1)) by omega,
        ↓reduceDIte, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (n + 1 + u.val < n + 1) by omega,
        show n + 1 + u.val < 2 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨n + 1 + u.val - (n + 1), by omega⟩ : Fin (n + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (2 * (n + 1) + u.val < n + 1) by omega,
        show ¬ (2 * (n + 1) + u.val < 2 * (n + 1)) by omega,
        show 2 * (n + 1) + u.val < 3 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨2 * (n + 1) + u.val - 2 * (n + 1), by omega⟩ : Fin (n + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (3 * (n + 1) + u.val < n + 1) by omega,
        show ¬ (3 * (n + 1) + u.val < 2 * (n + 1)) by omega,
        show ¬ (3 * (n + 1) + u.val < 3 * (n + 1)) by omega,
        show 3 * (n + 1) + u.val < 4 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨3 * (n + 1) + u.val - 3 * (n + 1), by omega⟩ : Fin (n + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      split_ifs with h <;> simp [h]
    · dsimp only
      rw [hnext]
      dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (4 * (n + 1) + u.val < n + 1) by omega,
        show ¬ (4 * (n + 1) + u.val < 2 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + u.val < 3 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + u.val < 4 * (n + 1)) by omega,
        show 4 * (n + 1) + u.val < 5 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨4 * (n + 1) + u.val - 4 * (n + 1), by omega⟩ : Fin (n + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hcid_lt u hu
  · intro u hu w hw
    have hu_lt : u.val < n + 1 := u.isLt
    have hw_lt : w.val < n + 1 := w.isLt
    have hcu : mem (L.clusterIdBase + u.val) = cidFun u := by
      dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (4 * (n + 1) + u.val < n + 1) by omega,
        show ¬ (4 * (n + 1) + u.val < 2 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + u.val < 3 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + u.val < 4 * (n + 1)) by omega,
        show 4 * (n + 1) + u.val < 5 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨4 * (n + 1) + u.val - 4 * (n + 1), by omega⟩ : Fin (n + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    have hcw : mem (L.clusterIdBase + w.val) = cidFun w := by
      dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
      simp only [
        show ¬ (4 * (n + 1) + w.val < n + 1) by omega,
        show ¬ (4 * (n + 1) + w.val < 2 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + w.val < 3 * (n + 1)) by omega,
        show ¬ (4 * (n + 1) + w.val < 4 * (n + 1)) by omega,
        show 4 * (n + 1) + w.val < 5 * (n + 1) by omega, ↓reduceDIte]
      have hidx : (⟨4 * (n + 1) + w.val - 4 * (n + 1), by omega⟩ : Fin (n + 1)) = w :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    dsimp only
    rw [hcu, hcw]
    exact hcid_eq u hu w hw
  · simp [active, v]
  · dsimp only [mem, L, canonicalDynamicVertexLayout, cap]
    simp only [
      show ¬ (6 * (n + 1) < n + 1) by omega,
      show ¬ (6 * (n + 1) < 2 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 3 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 4 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 5 * (n + 1)) by omega,
      show ¬ (6 * (n + 1) < 6 * (n + 1)) by omega,
      ↓reduceDIte, ↓reduceIte]
    omega

end MemoryComplexity

end Papers.arxiv_2211_07000
