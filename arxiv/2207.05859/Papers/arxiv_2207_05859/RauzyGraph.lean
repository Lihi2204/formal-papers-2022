module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2207_05859.LieComplexities

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset

/-!
# Rauzy Graphs, Elementary Circuits, and Quasi-Small Circuit Bounds

Rauzy graphs, weak connectivity, simple closed paths, elementary circuits, quasi-small circuits,
and complexity bounds for Shuo Li, *A note on the Lie complexity and beyond* (`arXiv:2207.05859`),
proved under standard Lean axioms strictly inside `namespace Papers.arxiv_2207_05859`.

## Main declarations

* `Papers.arxiv_2207_05859.rauzyGraph`, `Papers.arxiv_2207_05859.rauzyDigraph`,
  `Papers.arxiv_2207_05859.rauzyGraph_connected`
* `Papers.arxiv_2207_05859.IsSimpleClosedPath`, `Papers.arxiv_2207_05859.IsElementaryCircuit`,
  `Papers.arxiv_2207_05859.RauzyCircuit`, `Papers.arxiv_2207_05859.circuitOfPrim`
* `Papers.arxiv_2207_05859.exists_elementaryCircuit_of_mem_lieClassSet`,
  `Papers.arxiv_2207_05859.lieComplexity_le_complexity_sub_add_one`
* `Papers.arxiv_2207_05859.rauzyCircuit_exists_primitive_and_unique`,
  `Papers.arxiv_2207_05859.circuitOfPrim_eq_iff`,
  `Papers.arxiv_2207_05859.rauzyGraphFinite`,
  `Papers.arxiv_2207_05859.rauzyGraphFinite_connected`,
  `Papers.arxiv_2207_05859.RauzyCircuitFinite`,
  `Papers.arxiv_2207_05859.rauzyCircuitFinite_exists_primitive_and_unique`
* `Papers.arxiv_2207_05859.IsSmallCircuit`, `Papers.arxiv_2207_05859.IsPrimitiveCircuit`,
  `Papers.arxiv_2207_05859.IsQuasiSmallCircuit`, `Papers.arxiv_2207_05859.quasiSmallCircuitSet`,
  `Papers.arxiv_2207_05859.quasiSmallComplexity`,
  `Papers.arxiv_2207_05859.quasiSmallComplexity_le_complexity_sub_add_one`

## Source correspondence

* `Introduction.tex`: Theorems `Lie:1` and `bound`.
* `Rauzy.tex`: Rauzy graphs (for infinite and
  finite words), weak connectivity, simple closed paths, elementary circuits, Remark, Lemma `cycles`
  (both infinite-word and finite-word cases), quasi-small circuits, and proofs of Theorems `Lie:1`
  and `bound` (Example `\Gamma_4((abaaabaaaaba)^\omega)` is in `ExtendedPrefixLie.lean`).

## Formalization Notes

None in this module (see `ExtendedPrefixLie.lean` for Example `\Gamma_4((abaaabaaaaba)^\omega)`).
-/

public section

namespace Papers.arxiv_2207_05859

open Graph InfiniteWord List

/-! ### 1. Rauzy Graphs and Weak Connectivity -/

section RauzyGraphDef

variable {α : Type*}

private lemma take_mem_oneSidedLanguageOfLength {w : ℕ → α} {n : ℕ} {e : List α}
    (he : e ∈ oneSidedLanguageOfLength w (n + 1)) :
    e.take n ∈ oneSidedLanguageOfLength w n := by
  rw [mem_oneSidedLanguageOfLength_iff] at he ⊢
  obtain ⟨i, rfl⟩ := he
  exact ⟨i, by rw [infSlice_take, min_eq_left (Nat.le_succ n)]⟩

private lemma drop_one_mem_oneSidedLanguageOfLength {w : ℕ → α} {n : ℕ} {e : List α}
    (he : e ∈ oneSidedLanguageOfLength w (n + 1)) :
    e.drop 1 ∈ oneSidedLanguageOfLength w n := by
  rw [mem_oneSidedLanguageOfLength_iff] at he ⊢
  obtain ⟨i, rfl⟩ := he
  exact ⟨i + 1, by rw [infSlice_drop, Nat.add_sub_cancel]⟩

/-- The underlying undirected multigraph of the `n`-th Rauzy graph `\Gamma_n(w)`: vertices are
length-`n` factors of `w`, edges are length-`(n + 1)` factors `e`, linking `e.take n` to
`e.drop 1`. -/
def rauzyGraph (w : ℕ → α) (n : ℕ) : Graph (List α) (List α) where
  vertexSet := oneSidedLanguageOfLength w n
  edgeSet := oneSidedLanguageOfLength w (n + 1)
  IsLink e u v :=
    e ∈ oneSidedLanguageOfLength w (n + 1) ∧
      ((u = e.take n ∧ v = e.drop 1) ∨ (u = e.drop 1 ∧ v = e.take n))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.take n, e.drop 1, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ h := by
    rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact take_mem_oneSidedLanguageOfLength h.1
    · exact drop_one_mem_oneSidedLanguageOfLength h.1

/-- The oriented Rauzy digraph on `List α`: an arc `u → v` exists iff there is a length-`(n + 1)`
factor `e` of `w` with prefix `u` and suffix `v`. -/
def rauzyDigraph (w : ℕ → α) (n : ℕ) : Digraph (List α) where
  Adj u v := ∃ e ∈ oneSidedLanguageOfLength w (n + 1), e.take n = u ∧ e.drop 1 = v

@[simp, grind =] theorem vertexSet_rauzyGraph (w : ℕ → α) (n : ℕ) :
    V(rauzyGraph w n) = oneSidedLanguageOfLength w n := by rfl

@[simp, grind =] theorem edgeSet_rauzyGraph (w : ℕ → α) (n : ℕ) :
    E(rauzyGraph w n) = oneSidedLanguageOfLength w (n + 1) := by rfl

@[simp, grind =] theorem rauzyGraph_isLink_iff (w : ℕ → α) (n : ℕ) (e u v : List α) :
    (rauzyGraph w n).IsLink e u v ↔
      e ∈ oneSidedLanguageOfLength w (n + 1) ∧
        ((u = e.take n ∧ v = e.drop 1) ∨ (u = e.drop 1 ∧ v = e.take n)) := by rfl

@[simp, grind =] theorem rauzyDigraph_adj_iff (w : ℕ → α) (n : ℕ) (u v : List α) :
    (rauzyDigraph w n).Adj u v ↔
      ∃ e ∈ oneSidedLanguageOfLength w (n + 1), e.take n = u ∧ e.drop 1 = v := by rfl

theorem rauzyGraph_isLink_directed {w : ℕ → α} {n : ℕ} {e : List α}
    (he : e ∈ oneSidedLanguageOfLength w (n + 1)) :
    (rauzyGraph w n).IsLink e (e.take n) (e.drop 1) :=
  (rauzyGraph_isLink_iff w n e (e.take n) (e.drop 1)).2 ⟨he, Or.inl ⟨rfl, rfl⟩⟩

theorem finite_vertexSet_rauzyGraph [Finite α] (w : ℕ → α) (n : ℕ) :
    Finite V(rauzyGraph w n) :=
  (oneSidedLanguageOfLength_finite w n).to_subtype

theorem finite_edgeSet_rauzyGraph [Finite α] (w : ℕ → α) (n : ℕ) :
    Finite E(rauzyGraph w n) :=
  (oneSidedLanguageOfLength_finite w (n + 1)).to_subtype

theorem ncard_vertexSet_rauzyGraph (w : ℕ → α) (n : ℕ) :
    V(rauzyGraph w n).ncard = oneSidedComplexity w n := by
  rw [vertexSet_rauzyGraph, oneSidedComplexity_def]

theorem ncard_edgeSet_rauzyGraph (w : ℕ → α) (n : ℕ) :
    E(rauzyGraph w n).ncard = oneSidedComplexity w (n + 1) := by
  rw [edgeSet_rauzyGraph, oneSidedComplexity_def]

private lemma rauzyGraph_reachable_prefix (w : ℕ → α) (n : ℕ) :
    ∀ i : ℕ, (rauzyGraph w n).Reachable (infSlice w 0 n) (infSlice w i n) := by
  intro i
  induction i with
  | zero =>
    exact Graph.Reachable.refl
      (vertexSet_rauzyGraph w n ▸ mem_oneSidedLanguageOfLength_iff.2 ⟨0, rfl⟩)
  | succ i ih =>
    have he : infSlice w i (n + 1) ∈ oneSidedLanguageOfLength w (n + 1) :=
      mem_oneSidedLanguageOfLength_iff.2 ⟨i, rfl⟩
    have hlink : (rauzyGraph w n).IsLink (infSlice w i (n + 1))
        (infSlice w i n) (infSlice w (i + 1) n) := by
      rw [rauzyGraph_isLink_iff]
      refine ⟨he, Or.inl ⟨?_, ?_⟩⟩
      · rw [infSlice_take, min_eq_left (Nat.le_succ n)]
      · rw [infSlice_drop, Nat.add_sub_cancel]
    exact ih.trans hlink.reachable

/-- Every Rauzy graph `\Gamma_n(w)` is weakly connected. -/
theorem rauzyGraph_connected (w : ℕ → α) (n : ℕ) : (rauzyGraph w n).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨infSlice w 0 n, vertexSet_rauzyGraph w n ▸
      mem_oneSidedLanguageOfLength_iff.2 ⟨0, rfl⟩⟩, fun u v hu hv ↦ ?_⟩
  rw [vertexSet_rauzyGraph] at hu hv
  obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hu
  obtain ⟨j, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hv
  exact (rauzyGraph_reachable_prefix w n i).symm.trans (rauzyGraph_reachable_prefix w n j)

end RauzyGraphDef

/-! ### 2. Simple Closed Paths and Elementary Circuits -/

section Circuits

variable {α : Type*}

/-- A simple closed path in `\Gamma_l(w)`: a nonempty list of `j` vertices `vs` and `j` distinct
edges `es` such that `es[t]` is a directed edge from `vs[t]` to `vs[(t + 1) % j]`. -/
def IsSimpleClosedPath (w : ℕ → α) (l : ℕ) (vs es : List (List α)) : Prop :=
  vs ≠ [] ∧
    es.length = vs.length ∧
    es.Nodup ∧
    (∀ v ∈ vs, v ∈ oneSidedLanguageOfLength w l) ∧
    (∀ e ∈ es, e ∈ oneSidedLanguageOfLength w (l + 1)) ∧
    ∀ (t : ℕ) (ht : t < vs.length) (hte : t < es.length),
      es[t].take l = vs[t] ∧
        es[t].drop 1 = vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))

theorem isSimpleClosedPath_def (w : ℕ → α) (l : ℕ) (vs es : List (List α)) :
    IsSimpleClosedPath w l vs es =
      (vs ≠ [] ∧ es.length = vs.length ∧ es.Nodup ∧
        (∀ v ∈ vs, v ∈ oneSidedLanguageOfLength w l) ∧
        (∀ e ∈ es, e ∈ oneSidedLanguageOfLength w (l + 1)) ∧
        ∀ (t : ℕ) (ht : t < vs.length) (hte : t < es.length),
          es[t].take l = vs[t] ∧
            es[t].drop 1 = vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by rfl

theorem isSimpleClosedPath_iff {w : ℕ → α} {l : ℕ} {vs es : List (List α)} :
    IsSimpleClosedPath w l vs es ↔
      vs ≠ [] ∧ es.length = vs.length ∧ es.Nodup ∧
        (∀ v ∈ vs, v ∈ oneSidedLanguageOfLength w l) ∧
        (∀ e ∈ es, e ∈ oneSidedLanguageOfLength w (l + 1)) ∧
        ∀ (t : ℕ) (ht : t < vs.length) (hte : t < es.length),
          es[t].take l = vs[t] ∧
            es[t].drop 1 = vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega)) := by rfl

/-- An elementary circuit in `\Gamma_l(w)` is a simple closed path with pairwise distinct
vertices. -/
def IsElementaryCircuit (w : ℕ → α) (l : ℕ) (vs es : List (List α)) : Prop :=
  IsSimpleClosedPath w l vs es ∧ vs.Nodup

theorem isElementaryCircuit_def (w : ℕ → α) (l : ℕ) (vs es : List (List α)) :
    IsElementaryCircuit w l vs es = (IsSimpleClosedPath w l vs es ∧ vs.Nodup) := by rfl

@[simp, grind =] theorem isElementaryCircuit_iff {w : ℕ → α} {l : ℕ} {vs es : List (List α)} :
    IsElementaryCircuit w l vs es ↔ IsSimpleClosedPath w l vs es ∧ vs.Nodup := by rfl

/-- An elementary circuit in `\Gamma_l(w)` viewed as a subgraph determined by its vertex set and
edge set. -/
@[ext]
structure RauzyCircuit (w : ℕ → α) (l : ℕ) where
  /-- The vertex set of the elementary circuit. -/
  vertexSet : Set (List α)
  /-- The edge set of the elementary circuit. -/
  edgeSet : Set (List α)
  /-- Realization by a vertex-disjoint simple closed path `(vs, es)`. -/
  exists_circuit : ∃ vs es : List (List α),
    IsElementaryCircuit w l vs es ∧ vertexSet = { v | v ∈ vs } ∧ edgeSet = { e | e ∈ es }

/-- The size of an elementary circuit `C`, equal to the number of its vertices (and edges). -/
noncomputable def RauzyCircuit.size {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) : ℕ :=
  C.vertexSet.ncard

theorem RauzyCircuit.size_def {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.size = C.vertexSet.ncard := by rfl

private lemma ncard_setOf_mem_of_nodup {β : Type*} {L : List β} (hL : L.Nodup) :
    ({ x | x ∈ L } : Set β).ncard = L.length := by
  classical
  have hcoe : ({ x | x ∈ L } : Set β) = (L.toFinset : Set β) := by ext x; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]

theorem RauzyCircuit.vertexSet_finite {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.vertexSet.Finite := by
  obtain ⟨vs, _, _, hv, _⟩ := C.exists_circuit
  rw [hv]; exact vs.finite_toSet

theorem RauzyCircuit.edgeSet_finite {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.edgeSet.Finite := by
  obtain ⟨_, es, _, _, he⟩ := C.exists_circuit
  rw [he]; exact es.finite_toSet

theorem RauzyCircuit.vertexSet_subset {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.vertexSet ⊆ oneSidedLanguageOfLength w l := by
  obtain ⟨vs, _, ⟨⟨_, _, _, hvs, _, _⟩, _⟩, hv, _⟩ := C.exists_circuit
  rw [hv]; exact hvs

theorem RauzyCircuit.edgeSet_subset {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.edgeSet ⊆ oneSidedLanguageOfLength w (l + 1) := by
  obtain ⟨_, es, ⟨⟨_, _, _, _, hes, _⟩, _⟩, _, he⟩ := C.exists_circuit
  rw [he]; exact hes

theorem RauzyCircuit.size_eq_length {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l}
    {vs es : List (List α)} (hC : IsElementaryCircuit w l vs es)
    (hv : C.vertexSet = { v | v ∈ vs }) : C.size = vs.length := by
  rw [RauzyCircuit.size_def, hv, ncard_setOf_mem_of_nodup hC.2]

theorem RauzyCircuit.ncard_edgeSet_eq_size {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    C.edgeSet.ncard = C.size := by
  obtain ⟨vs, es, hC, hv, he⟩ := C.exists_circuit
  rw [RauzyCircuit.size_eq_length hC hv, he, ncard_setOf_mem_of_nodup hC.1.2.2.1, hC.1.2.1]

theorem RauzyCircuit.size_pos {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) : 1 ≤ C.size := by
  obtain ⟨vs, _, hC, hv, _⟩ := C.exists_circuit
  rw [RauzyCircuit.size_eq_length hC hv]
  exact List.length_pos_of_ne_nil hC.1.1

theorem finite_rauzyCircuit [Finite α] (w : ℕ → α) (l : ℕ) : Finite (RauzyCircuit w l) := by
  have hfin : ((oneSidedLanguageOfLength w l).powerset ×ˢ
      (oneSidedLanguageOfLength w (l + 1)).powerset).Finite :=
    (oneSidedLanguageOfLength_finite w l).powerset.prod
      (oneSidedLanguageOfLength_finite w (l + 1)).powerset
  have : Finite ↥((oneSidedLanguageOfLength w l).powerset ×ˢ
      (oneSidedLanguageOfLength w (l + 1)).powerset) := hfin.to_subtype
  refine Finite.of_injective
    (fun C : RauzyCircuit w l ↦
      (⟨(C.vertexSet, C.edgeSet), C.vertexSet_subset, C.edgeSet_subset⟩ :
        ↥((oneSidedLanguageOfLength w l).powerset ×ˢ
          (oneSidedLanguageOfLength w (l + 1)).powerset))) ?_
  intro C₁ C₂ h
  have hpair := congrArg Subtype.val h
  exact RauzyCircuit.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

end Circuits

/-! ### 3. Edge Deletion Connectivity and Circuit Construction from Primitive Words -/

section DeletionAndPrim

variable {α : Type*}

private lemma connected_deleteEdges_singleton_of_simpleClosedPath {w : ℕ → α} {l : ℕ}
    {D : Set (List α)} {vs es : List (List α)} {e₀ : List α}
    (hconn : ((rauzyGraph w l).deleteEdges D).Connected)
    (hpath : IsSimpleClosedPath w l vs es)
    (hdisj : ∀ e ∈ es, e ∉ D)
    (he₀ : e₀ ∈ es) :
    ((rauzyGraph w l).deleteEdges (insert e₀ D)).Connected := by
  set G := (rauzyGraph w l).deleteEdges D
  have hdel : (rauzyGraph w l).deleteEdges (insert e₀ D) = G.deleteEdges {e₀} := by
    rw [Graph.deleteEdges_deleteEdges, Set.union_singleton]
  rw [hdel]
  obtain ⟨hvs_ne, hlen, hnodup, hvs_mem, hes_mem, hstep⟩ := hpath
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem he₀
  have hi_v : i < vs.length := by omega
  have hlink₀ : G.IsLink e₀ (vs[i]'hi_v) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ hk_pos)) := by
    have hs := hstep i hi_v hi_lt
    rw [hi_eq] at hs
    refine ⟨?_, hdisj e₀ he₀⟩
    rw [← hs.1, ← hs.2]
    exact rauzyGraph_isLink_directed (hes_mem e₀ he₀)
  have hnot_bridge : ¬ G.IsBridge e₀ := by
    rw [hlink₀.isBridge_iff_not_reachable_deleteEdges, not_not]
    suffices hwalk : ∀ m ≤ vs.length - 1,
        (G.deleteEdges {e₀}).Reachable (vs[(i + 1) % vs.length]'(Nat.mod_lt _ hk_pos))
          (vs[(i + 1 + m) % vs.length]'(Nat.mod_lt _ hk_pos)) by
      have hfin := hwalk (vs.length - 1) le_rfl
      have hmod : (i + 1 + (vs.length - 1)) % vs.length = i := by
        rw [show i + 1 + (vs.length - 1) = i + vs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi_v]
      have hvu : (G.deleteEdges {e₀}).Reachable
          (vs[(i + 1) % vs.length]'(Nat.mod_lt _ hk_pos)) (vs[i]'hi_v) := by
        convert hfin using 2; exact hmod.symm
      exact hvu.symm
    intro m hm
    induction m with
    | zero =>
      exact Graph.Reachable.refl (hvs_mem _ (List.getElem_mem _))
    | succ m ih =>
      have hprev := ih (by omega)
      set idx := (i + 1 + m) % vs.length
      have hidx_lt : idx < vs.length := Nat.mod_lt _ hk_pos
      have hidx_e : idx < es.length := by omega
      have hidx_ne : idx ≠ i := by
        intro heq
        have h3 : (i + (1 + m)) % vs.length = i % vs.length := by
          simpa [idx, Nat.add_assoc, Nat.mod_eq_of_lt hi_v] using heq
        by_cases hsum : i + (1 + m) < vs.length
        · rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hi_v] at h3; omega
        · have hsub : i + (1 + m) - vs.length < vs.length := by omega
          rw [show i + (1 + m) = (i + (1 + m) - vs.length) + vs.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hi_v] at h3
          omega
      have he_ne : es[idx]'hidx_e ≠ e₀ := by
        rw [← hi_eq]
        exact fun h ↦ hidx_ne ((List.Nodup.getElem_inj_iff hnodup).1 h)
      have hs := hstep idx hidx_lt hidx_e
      have hlink_step : (G.deleteEdges {e₀}).IsLink (es[idx]'hidx_e)
          (vs[idx]'hidx_lt) (vs[(idx + 1) % vs.length]'(Nat.mod_lt _ hk_pos)) := by
        refine ⟨⟨?_, hdisj _ (List.getElem_mem _)⟩, ?_⟩
        · rw [← hs.1, ← hs.2]
          exact rauzyGraph_isLink_directed (hes_mem _ (List.getElem_mem _))
        · simp only [Set.mem_singleton_iff]; exact he_ne
      have hmod_next : (idx + 1) % vs.length = (i + 1 + (m + 1)) % vs.length := by
        simp only [idx, Nat.mod_add_mod, Nat.add_assoc]
      have hstep_reach : (G.deleteEdges {e₀}).Reachable
          (vs[(i + 1 + m) % vs.length]'(Nat.mod_lt _ hk_pos))
          (vs[(i + 1 + (m + 1)) % vs.length]'(Nat.mod_lt _ hk_pos)) := by
        convert hlink_step.reachable using 2; exact hmod_next.symm
      exact hprev.trans hstep_reach
  exact not_not.1 ((hconn.isBridge_iff_not_connected_deleteEdges).not.1 hnot_bridge)

private lemma ncard_le_complexity_sub_add_one_of_connected_deleteEdges [Finite α]
    (w : ℕ → α) (l : ℕ) {D : Set (List α)}
    (hDsub : D ⊆ oneSidedLanguageOfLength w (l + 1))
    (hconn : ((rauzyGraph w l).deleteEdges D).Connected) :
    D.ncard ≤ oneSidedComplexity w (l + 1) - oneSidedComplexity w l + 1 := by
  set G' := (rauzyGraph w l).deleteEdges D
  have hfinV : Finite V(G') := finite_vertexSet_rauzyGraph w l
  have hfinE : Finite E(G') := ((oneSidedLanguageOfLength_finite w (l + 1)).sdiff).to_subtype
  have hle := @Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _ G' hfinV hfinE
  have hcc : G'.componentCount = 1 := Graph.componentCount_eq_one_iff.2 hconn
  have hV : V(G').ncard = oneSidedComplexity w l := ncard_vertexSet_rauzyGraph w l
  have hE : E(G') = oneSidedLanguageOfLength w (l + 1) \ D := by
    change E(rauzyGraph w l) \ D = _; rw [edgeSet_rauzyGraph]
  have hdiff : (oneSidedLanguageOfLength w (l + 1) \ D).ncard + D.ncard =
      oneSidedComplexity w (l + 1) := by
    rw [oneSidedComplexity_def]
    exact Set.ncard_sdiff_add_ncard_of_subset hDsub (oneSidedLanguageOfLength_finite w (l + 1))
  rw [hV, hcc, hE] at hle
  omega

private lemma ofFn_fracPow_mem_and_nodup {q : List α} (hq : IsPrimitive q) {m : ℕ}
    (hm : q.length - 1 ≤ m) :
    let L : List (List α) := List.ofFn fun t : Fin q.length ↦ fracPow (q.rotate t.val) m
    { v | v ∈ L } = fracPowClass q m ∧ L.Nodup := by
  classical
  have hq_pos : 0 < q.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hq).1
  intro L
  have hset : { v | v ∈ L } = fracPowClass q m := by
    ext v
    simp only [Set.mem_ofPred_eq, L, List.mem_ofFn, mem_fracPowClass_iff,
      isConjugate_iff_exists_rotate]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨q.rotate t.val, ⟨t.val, rfl⟩, ht⟩,
      fun ⟨_, ⟨r, rfl⟩, hv⟩ ↦ ⟨⟨r % q.length, Nat.mod_lt r hq_pos⟩, by rw [List.rotate_mod, hv]⟩⟩
  refine ⟨hset, List.nodup_ofFn.2 ?_⟩
  let f : Fin q.length → List α := fun t ↦ fracPow (q.rotate t.val) m
  have himg : ((Finset.univ.image f : Finset (List α)) : Set (List α)) = fracPowClass q m := by
    rw [← hset]; ext v; simp [L, f]
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin q.length)).card := by
    rw [← Set.ncard_coe_finset, himg, ncard_fracPowClass hq hm, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  exact (Finset.card_image_iff.1 hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- Construct the elementary circuit `C(q, l)` in `\Gamma_l(w)` from a primitive word `q`
with `q.length - 1 ≤ l` and `[q]_{l+1} ⊆ oneSidedWordFactors w`. -/
def circuitOfPrim (w : ℕ → α) (l : ℕ) (q : List α)
    (hq : IsPrimitive q) (hlen : q.length - 1 ≤ l)
    (hsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) : RauzyCircuit w l where
  vertexSet := fracPowClass q l
  edgeSet := fracPowClass q (l + 1)
  exists_circuit := by
    have hq_ne : q ≠ [] := (isPrimitive_iff.1 hq).1
    have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
    let vs : List (List α) := List.ofFn fun t : Fin q.length ↦ fracPow (q.rotate t.val) l
    let es : List (List α) := List.ofFn fun t : Fin q.length ↦ fracPow (q.rotate t.val) (l + 1)
    obtain ⟨hvs_set, hvs_nodup⟩ := ofFn_fracPow_mem_and_nodup hq hlen
    obtain ⟨hes_set, hes_nodup⟩ := ofFn_fracPow_mem_and_nodup hq (by omega : q.length - 1 ≤ l + 1)
    have hsub_v : fracPowClass q l ⊆ oneSidedWordFactors w :=
      fracPowClass_subset_of_le (Nat.le_succ l) hsub fun _ hu _ htu ↦
        isInfix_mem_oneSidedWordFactors hu htu
    refine ⟨vs, es, ⟨⟨?_, by simp [vs, es], hes_nodup, ?_, ?_, ?_⟩, hvs_nodup⟩,
      hvs_set.symm, hes_set.symm⟩
    · intro h0; have h := congrArg List.length h0; simp only [vs, List.length_ofFn,
        List.length_nil] at h; omega
    · intro v hv
      have hv' : v ∈ fracPowClass q l := hvs_set ▸ hv
      exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
        ⟨hsub_v hv', length_eq_of_mem_fracPowClass hq_ne hv'⟩
    · intro e he
      have he' : e ∈ fracPowClass q (l + 1) := hes_set ▸ he
      exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
        ⟨hsub he', length_eq_of_mem_fracPowClass hq_ne he'⟩
    · intro t ht hte
      have hrot_ne : q.rotate t ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq_ne
      simp only [vs, es, List.getElem_ofFn, List.length_ofFn]
      constructor
      · exact take_fracPow (q.rotate t) (Nat.le_succ l)
      · rw [drop_one_fracPow hrot_ne (Nat.succ_pos l), Nat.succ_sub_one,
          List.rotate_rotate, ← List.rotate_mod q (t + 1)]

@[simp, grind =] theorem vertexSet_circuitOfPrim {w : ℕ → α} {l : ℕ} {q : List α}
    (hq : IsPrimitive q) (hlen : q.length - 1 ≤ l)
    (hsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) :
    (circuitOfPrim w l q hq hlen hsub).vertexSet = fracPowClass q l := by rfl

@[simp, grind =] theorem edgeSet_circuitOfPrim {w : ℕ → α} {l : ℕ} {q : List α}
    (hq : IsPrimitive q) (hlen : q.length - 1 ≤ l)
    (hsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) :
    (circuitOfPrim w l q hq hlen hsub).edgeSet = fracPowClass q (l + 1) := by rfl

@[simp] theorem size_circuitOfPrim {w : ℕ → α} {l : ℕ} {q : List α}
    (hq : IsPrimitive q) (hlen : q.length - 1 ≤ l)
    (hsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) :
    (circuitOfPrim w l q hq hlen hsub).size = q.length := by
  rw [RauzyCircuit.size_def, vertexSet_circuitOfPrim, ncard_fracPowClass hq hlen]

/-- **Remark (`Rauzy.tex:20-22`)**: for `n ≥ 2` and any conjugacy class `C ∈ lieClassSet w n`,
there is an elementary circuit (hence also a simple closed path) in `\Gamma_{n-1}(w)` whose edge
set equals `C`. -/
theorem exists_elementaryCircuit_of_mem_lieClassSet {w : ℕ → α} {n : ℕ} (hn : 2 ≤ n)
    {C : Set (List α)} (hC : C ∈ lieClassSet w n) :
    ∃ Γ : RauzyCircuit w (n - 1), Γ.edgeSet = C := by
  obtain ⟨p, hp_len, rfl, hsub⟩ := (mem_lieClassSet_iff).1 hC
  have hp_ne : p ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hp_len; omega
  obtain ⟨r, ⟨hr_prim, k, hk1, hp_eq⟩, _⟩ := exists_unique_primitive_root hp_ne
  have hkn : k * r.length = n := by
    rw [← hp_len, hp_eq, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hr_le : r.length ≤ n := by
    calc r.length = 1 * r.length := (Nat.one_mul _).symm
      _ ≤ k * r.length := Nat.mul_le_mul_right _ hk1
      _ = n := hkn
  have hclass : fracPowClass r ((n - 1) + 1) = conjClass p := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ← hkn, ← conjClass_replicate_flatten, ← hp_eq]
  refine ⟨circuitOfPrim w (n - 1) r hr_prim (by omega) (hclass.symm ▸ hsub), ?_⟩
  rw [edgeSet_circuitOfPrim, hclass]

/-- **Theorem `Lie:1` (`Introduction.tex:9-12`, `Rauzy.tex:12-18`)**: for every infinite word `w`
over a finite alphabet and every `n ≥ 1`, `L_w(n) ≤ C_w(n) - C_w(n - 1) + 1`. -/
theorem lieComplexity_le_complexity_sub_add_one [Finite α] (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieComplexity w n ≤ oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [lieComplexity_one, alphabetCard_eq_oneSidedComplexity_one, Nat.sub_self,
      oneSidedComplexity_zero]
    have := oneSidedComplexity_pos w 1; omega
  · classical
    have hfin := lieClassSet_finite w n
    let S : Finset (Set (List α)) := hfin.toFinset
    have hdisj_classes : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁ C₂ := fun C₁ h₁ C₂ h₂ hne ↦ by
      obtain ⟨p₁, _, rfl, _⟩ := (mem_lieClassSet_iff).1 (hfin.mem_toFinset.1 h₁)
      obtain ⟨p₂, _, rfl, _⟩ := (mem_lieClassSet_iff).1 (hfin.mem_toFinset.1 h₂)
      exact Set.disjoint_left.2 fun _ hu₁ hu₂ ↦
        hne (conjClass_eq_iff.2 (isConjugate_trans hu₁ (isConjugate_symm hu₂)))
    have hne_class : ∀ C ∈ S, C.Nonempty := fun C hC ↦ by
      obtain ⟨p, _, rfl, _⟩ := (mem_lieClassSet_iff).1 (hfin.mem_toFinset.1 hC)
      exact ⟨p, self_mem_conjClass p⟩
    let pick : Set (List α) → List α := fun C ↦ if h : C.Nonempty then h.choose else []
    have hpick_mem : ∀ C ∈ S, pick C ∈ C := fun C hC ↦ by
      simp only [pick, hne_class C hC, ↓reduceDIte]; exact (hne_class C hC).choose_spec
    have hpick_inj : Set.InjOn pick (S : Set (Set (List α))) := fun C₁ h₁ C₂ h₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj_classes C₁ h₁ C₂ h₂ hne)
        (hpick_mem C₁ h₁) (heq ▸ hpick_mem C₂ h₂)
    have hconn_del : ∀ T : Finset (Set (List α)), T ⊆ S →
        ((rauzyGraph w (n - 1)).deleteEdges (T.image pick : Set (List α))).Connected := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro _
        simpa only [Finset.image_empty, Finset.coe_empty, Graph.deleteEdges_empty] using
          rauzyGraph_connected w (n - 1)
      | @insert C T hCT ih =>
        intro hsubT
        have hC_S : C ∈ S := hsubT (Finset.mem_insert_self C T)
        have hT_S : T ⊆ S := fun x hx ↦ hsubT (Finset.mem_insert_of_mem hx)
        obtain ⟨Γ, hΓ_edge⟩ :=
          exists_elementaryCircuit_of_mem_lieClassSet (by omega) (hfin.mem_toFinset.1 hC_S)
        obtain ⟨vs, es, hcirc, _, hes⟩ := Γ.exists_circuit
        have hes_eq : { e | e ∈ es } = C := hes.symm.trans hΓ_edge
        have hdisj_e : ∀ e ∈ es, e ∉ (T.image pick : Set (List α)) := fun e he hmem ↦ by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hmem
          obtain ⟨C', hC'T, rfl⟩ := hmem
          exact Set.disjoint_left.1 (hdisj_classes C hC_S C' (hT_S hC'T) (fun h ↦ hCT (h ▸ hC'T)))
            (hes_eq ▸ he) (hpick_mem C' (hT_S hC'T))
        have hpick_es : pick C ∈ es := by
          have : pick C ∈ ({ e | e ∈ es } : Set (List α)) := hes_eq.symm ▸ hpick_mem C hC_S
          exact this
        rw [Finset.image_insert, Finset.coe_insert]
        exact connected_deleteEdges_singleton_of_simpleClosedPath (ih hT_S) hcirc.1 hdisj_e hpick_es
    have hDsub : (S.image pick : Set (List α)) ⊆ oneSidedLanguageOfLength w ((n - 1) + 1) := by
      intro e he; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at he
      obtain ⟨C, hCS, rfl⟩ := he
      obtain ⟨p, hp_len, rfl, hsub⟩ := (mem_lieClassSet_iff).1 (hfin.mem_toFinset.1 hCS)
      have hp_mem := hpick_mem _ hCS
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
        ⟨hsub hp_mem, (length_eq_of_mem_conjClass hp_mem).trans hp_len⟩
    have hbound := ncard_le_complexity_sub_add_one_of_connected_deleteEdges w (n - 1) hDsub
      (hconn_del S Finset.Subset.rfl)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hbound
    have hcard : (S.image pick : Set (List α)).ncard = lieComplexity w n := by
      rw [Finset.coe_image, hpick_inj.ncard_image, Set.ncard_coe_finset,
        lieComplexity_def, Set.ncard_eq_toFinset_card _ hfin]
    rwa [hcard] at hbound

end DeletionAndPrim

/-! ### 4. Lemma `cycles` (`Rauzy.tex:26-36`) -/

section LemmaCycles

variable {α : Type*}

private lemma elementaryCircuit_getElem_vs {w : ℕ → α} {l : ℕ} {vs es : List (List α)}
    (hC : IsElementaryCircuit w l vs es)
    (hlen_v : ∀ (t : ℕ) (ht : t < vs.length), (vs[t]'ht).length = l)
    (hlen_e : ∀ (t : ℕ) (ht : t < es.length), (es[t]'ht).length = l + 1) :
    let q : List α := List.ofFn fun t : Fin vs.length ↦
      (es[t.val]'(by have := hC.1.2.1; omega))[0]'(by rw [hlen_e]; omega)
    ∀ (m : ℕ) (hm : m < l) (t : ℕ) (ht : t < vs.length),
      (vs[t]'ht)[m]'(by rw [hlen_v]; exact hm) =
        q[(t + m) % vs.length]'(by
          simp only [q, List.length_ofFn]; exact Nat.mod_lt _ (by omega)) := by
  intro q m
  induction m with
  | zero =>
    intro hm t ht
    have ht_e : t < es.length := by have := hC.1.2.1; omega
    have htake := (hC.1.2.2.2.2.2 t ht ht_e).1
    have h0 : (vs[t]'ht)[0]'(by rw [hlen_v]; exact hm) =
        (es[t]'ht_e)[0]'(by rw [hlen_e]; omega) := by
      have : ((es[t]'ht_e).take l)[0]'(by simp [hlen_e]; omega) =
          (vs[t]'ht)[0]'(by rw [hlen_v]; exact hm) := by congr 1
      rw [← this, List.getElem_take]
    rw [h0]; simp only [q, List.getElem_ofFn, Nat.add_zero, Nat.mod_eq_of_lt ht]
  | succ m ih =>
    intro hm t ht
    have ht_e : t < es.length := by have := hC.1.2.1; omega
    have hstep := hC.1.2.2.2.2.2 t ht ht_e
    have hnext_lt : (t + 1) % vs.length < vs.length := Nat.mod_lt _ (by omega)
    have h1 : (vs[t]'ht)[m + 1]'(by rw [hlen_v]; exact hm) =
        (es[t]'ht_e)[m + 1]'(by rw [hlen_e]; omega) := by
      have : ((es[t]'ht_e).take l)[m + 1]'(by simp [hlen_e]; omega) =
          (vs[t]'ht)[m + 1]'(by rw [hlen_v]; exact hm) := by congr 1; exact hstep.1
      rw [← this, List.getElem_take]
    have h2 : (es[t]'ht_e)[m + 1]'(by rw [hlen_e]; omega) =
        (vs[(t + 1) % vs.length]'hnext_lt)[m]'(by rw [hlen_v]; omega) := by
      have : ((es[t]'ht_e).drop 1)[m]'(by simp [hlen_e]; omega) =
          (vs[(t + 1) % vs.length]'hnext_lt)[m]'(by rw [hlen_v]; omega) := by
        congr 1; exact hstep.2
      rw [← this, List.getElem_drop]; congr 1; omega
    rw [h1, h2, ih (by omega) ((t + 1) % vs.length) hnext_lt]
    congr 1; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]

private lemma elementaryCircuit_exists_primitive {w : ℕ → α} {l : ℕ} {vs es : List (List α)}
    (hC : IsElementaryCircuit w l vs es) :
    ∃ q : List α, IsPrimitive q ∧ q.length = vs.length ∧
      (∀ t (ht : t < vs.length), vs[t]'ht = fracPow (q.rotate t) l) ∧
      (∀ t (ht : t < es.length), es[t]'ht = fracPow (q.rotate t) (l + 1)) := by
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hC.1.1
  have hlen_v : ∀ (t : ℕ) (ht : t < vs.length), (vs[t]'ht).length = l := fun t ht ↦
    length_eq_of_mem_oneSidedLanguageOfLength (hC.1.2.2.2.1 _ (List.getElem_mem ht))
  have hlen_e : ∀ (t : ℕ) (ht : t < es.length), (es[t]'ht).length = l + 1 := fun t ht ↦
    length_eq_of_mem_oneSidedLanguageOfLength (hC.1.2.2.2.2.1 _ (List.getElem_mem ht))
  let q : List α := List.ofFn fun t : Fin vs.length ↦
    (es[t.val]'(by have := hC.1.2.1; omega))[0]'(by rw [hlen_e]; omega)
  have hq_len : q.length = vs.length := List.length_ofFn
  have hq_ne : q ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hq_len; omega
  have hvs_eq : ∀ t (ht : t < vs.length), vs[t]'ht = fracPow (q.rotate t) l := by
    intro t ht
    have hrot_ne : q.rotate t ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq_ne
    refine List.ext_getElem (by rw [hlen_v, length_fracPow hrot_ne]) fun m hm _ ↦ ?_
    have hm_l : m < l := by rw [hlen_v] at hm; exact hm
    rw [elementaryCircuit_getElem_vs hC hlen_v hlen_e m hm_l t ht,
      getElem_fracPow hrot_ne hm_l, List.getElem_rotate]
    congr 1; simp only [List.length_rotate, hq_len, Nat.add_comm, Nat.add_mod_mod]
  have hes_eq : ∀ t (ht : t < es.length), es[t]'ht = fracPow (q.rotate t) (l + 1) := by
    intro t ht
    have ht_v : t < vs.length := by have := hC.1.2.1; omega
    have hrot_ne : q.rotate t ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq_ne
    refine List.ext_getElem (by rw [hlen_e, length_fracPow hrot_ne]) fun m hm _ ↦ ?_
    have hm_l : m < l + 1 := by rw [hlen_e] at hm; exact hm
    rw [getElem_fracPow hrot_ne hm_l, List.getElem_rotate]
    cases m with
    | zero =>
      simp only [List.length_rotate, hq_len, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt ht_v,
        q, List.getElem_ofFn]
    | succ j =>
      have hj_l : j < l := by omega
      have hnext_lt : (t + 1) % vs.length < vs.length := Nat.mod_lt _ hk_pos
      have hdrop : (es[t]'ht)[j + 1]'hm =
          (vs[(t + 1) % vs.length]'hnext_lt)[j]'(by rw [hlen_v]; exact hj_l) := by
        have : ((es[t]'ht).drop 1)[j]'(by simp [hlen_e]; omega) =
            (vs[(t + 1) % vs.length]'hnext_lt)[j]'(by rw [hlen_v]; exact hj_l) := by
          congr 1; exact (hC.1.2.2.2.2.2 t ht_v ht).2
        rw [← this, List.getElem_drop]; congr 1; omega
      rw [hdrop, elementaryCircuit_getElem_vs hC hlen_v hlen_e j hj_l
        ((t + 1) % vs.length) hnext_lt]
      congr 1; simp only [List.length_rotate, hq_len, Nat.mod_add_mod]
      rw [Nat.add_comm (j + 1) t, Nat.add_assoc, Nat.add_comm 1 j]
  have hq_prim : IsPrimitive q := by
    rw [isPrimitive_iff]
    refine ⟨hq_ne, fun d hd hlt hrot ↦ ?_⟩
    rw [hq_len] at hlt
    have hv0 : vs[0]'hk_pos = vs[d]'hlt := by
      rw [hvs_eq 0 hk_pos, hvs_eq d hlt, List.rotate_zero, hrot]
    have h0d := (List.Nodup.getElem_inj_iff hC.2).1 hv0
    omega
  exact ⟨q, hq_prim, hq_len, hvs_eq, hes_eq⟩

/-- **Lemma `cycles` (`Rauzy.tex:26-36`)**: for every elementary circuit `C` in `\Gamma_l(w)`,
there exists a primitive word `q` of length `C.size`, unique up to conjugacy, such that
`C.vertexSet = fracPowClass q l` and `C.edgeSet = fracPowClass q (l + 1)`. -/
theorem rauzyCircuit_exists_primitive_and_unique {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    ∃ q : List α, IsPrimitive q ∧ q.length = C.size ∧
      C.vertexSet = fracPowClass q l ∧ C.edgeSet = fracPowClass q (l + 1) ∧
      ∀ q' : List α, IsPrimitive q' →
        C.vertexSet = fracPowClass q' l → C.edgeSet = fracPowClass q' (l + 1) →
        IsConjugate q q' := by
  obtain ⟨vs, es, hC, hv_set, he_set⟩ := C.exists_circuit
  obtain ⟨q, hq_prim, hq_len, hvs_eq, hes_eq⟩ := elementaryCircuit_exists_primitive hC
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hC.1.1
  have hlen_es : es.length = vs.length := hC.1.2.1
  have hq_ne : q ≠ [] := (isPrimitive_iff.1 hq_prim).1
  have hlist_eq : ∀ {L : List (List α)} {m : ℕ}, L.length = q.length →
      (∀ t (ht : t < L.length), L[t]'ht = fracPow (q.rotate t) m) →
      { x | x ∈ L } = fracPowClass q m := by
    intro L m hL hget
    ext x; simp only [Set.mem_ofPred_eq, mem_fracPowClass_iff, isConjugate_iff_exists_rotate]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨r, rfl⟩, hx⟩ ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      exact ⟨q.rotate t, ⟨t, rfl⟩, (hget t ht).symm⟩
    · have hmod : r % L.length < L.length := Nat.mod_lt r (by omega)
      rw [← hx, ← List.rotate_mod q r, ← hL, ← hget (r % L.length) hmod]
      exact List.getElem_mem _
  have hV : C.vertexSet = fracPowClass q l := hv_set.trans (hlist_eq hq_len.symm hvs_eq)
  have hE : C.edgeSet = fracPowClass q (l + 1) :=
    he_set.trans (hlist_eq (hlen_es.trans hq_len.symm) hes_eq)
  refine ⟨q, hq_prim, hq_len.trans (C.size_eq_length hC hv_set).symm, hV, hE, ?_⟩
  intro q' hq'_prim _ hE'
  have hq'_ne : q' ≠ [] := (isPrimitive_iff.1 hq'_prim).1
  have hm_pos : 0 < q'.length := List.length_pos_of_ne_nil hq'_ne
  have hf0_mem : fracPow q' (l + 1) ∈ es := by
    have hmem : fracPow q' (l + 1) ∈ C.edgeSet :=
      hE'.symm ▸ (mem_fracPowClass_iff).2 ⟨q', isConjugate_refl q', rfl⟩
    rwa [he_set] at hmem
  obtain ⟨i₀, hi₀_e, hi₀_eq⟩ := List.getElem_of_mem hf0_mem
  have hi₀_v : i₀ < vs.length := by omega
  have hwalk : ∀ r : ℕ,
      es[(i₀ + r) % vs.length]'(hlen_es.symm ▸ Nat.mod_lt _ hk_pos) =
        fracPow (q'.rotate r) (l + 1) ∧
      vs[(i₀ + r) % vs.length]'(Nat.mod_lt _ hk_pos) = fracPow (q'.rotate r) l := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hi₀_v, List.rotate_zero]
      exact ⟨hi₀_eq, by
        rw [← (hC.1.2.2.2.2.2 i₀ hi₀_v hi₀_e).1, hi₀_eq, take_fracPow q' (Nat.le_succ l)]⟩
    | succ r ih =>
      have hidx_v : (i₀ + r) % vs.length < vs.length := Nat.mod_lt _ hk_pos
      have hidx_e : (i₀ + r) % vs.length < es.length := hlen_es.symm ▸ hidx_v
      have hrot_ne : q'.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq'_ne
      have hnext_eq : ((i₀ + r) % vs.length + 1) % vs.length = (i₀ + (r + 1)) % vs.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hv_next : vs[(i₀ + (r + 1)) % vs.length]'(Nat.mod_lt _ hk_pos) =
          fracPow (q'.rotate (r + 1)) l := by
        have hdrop := (hC.1.2.2.2.2.2 ((i₀ + r) % vs.length) hidx_v hidx_e).2
        rw [ih.1, drop_one_fracPow hrot_ne (Nat.succ_pos l), Nat.succ_sub_one,
          List.rotate_rotate] at hdrop
        convert hdrop.symm using 2; exact hnext_eq.symm
      have hf_mem : fracPow (q'.rotate (r + 1)) (l + 1) ∈ es := by
        have hmem : fracPow (q'.rotate (r + 1)) (l + 1) ∈ C.edgeSet := hE'.symm ▸
          (mem_fracPowClass_iff).2
            ⟨q'.rotate (r + 1), isConjugate_iff_exists_rotate.2 ⟨r + 1, rfl⟩, rfl⟩
        rwa [he_set] at hmem
      obtain ⟨j, hj_e, hj_eq⟩ := List.getElem_of_mem hf_mem
      have hj_v : j < vs.length := by omega
      have hv_j : vs[j]'hj_v = vs[(i₀ + (r + 1)) % vs.length]'(Nat.mod_lt _ hk_pos) := by
        rw [← (hC.1.2.2.2.2.2 j hj_v hj_e).1, hj_eq, take_fracPow _ (Nat.le_succ l), hv_next]
      have hj_idx : j = (i₀ + (r + 1)) % vs.length := (List.Nodup.getElem_inj_iff hC.2).1 hv_j
      exact ⟨by simpa [hj_idx] using hj_eq, hv_next⟩
  have hmod_dvd : vs.length ∣ q'.length := by
    have h0 := (hwalk 0).2; rw [List.rotate_zero] at h0
    have hm := (hwalk q'.length).2; rw [List.rotate_length] at hm
    have heq : (i₀ + q'.length) % vs.length = i₀ := by
      simpa [Nat.add_zero, Nat.mod_eq_of_lt hi₀_v] using
        (List.Nodup.getElem_inj_iff hC.2).1 (hm.trans h0.symm)
    have h2 := Nat.modEq_iff_dvd.1 (show (i₀ + q'.length) ≡ (i₀ + 0) [MOD vs.length] from
      show (i₀ + q'.length) % vs.length = (i₀ + 0) % vs.length by
        rw [heq, Nat.add_zero, Nat.mod_eq_of_lt hi₀_v])
    have h3 : ((i₀ + 0 : ℕ) : ℤ) - ((i₀ + q'.length : ℕ) : ℤ) = -(q'.length : ℤ) := by
      push_cast; ring
    rw [h3, dvd_neg] at h2
    exact Int.natCast_dvd_natCast.1 h2
  obtain ⟨d, hd_eq⟩ := hmod_dvd
  have hd_pos : 1 ≤ d :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hd_eq; omega
  have hq'_pow : q' = (List.replicate d (q.rotate i₀)).flatten := by
    have hrot_len : (q.rotate i₀).length = vs.length := by rw [List.length_rotate, hq_len]
    have hrot_ne : q.rotate i₀ ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq_ne
    have hpow_len : (List.replicate d (q.rotate i₀)).flatten.length = q'.length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hrot_len,
        Nat.mul_comm, hd_eq]
    refine List.ext_getElem hpow_len.symm fun r hr _ ↦ ?_
    have heq_f : fracPow (q'.rotate r) (l + 1) =
        fracPow (q.rotate ((i₀ + r) % vs.length)) (l + 1) :=
      (hwalk r).1.symm.trans (hes_eq _ (hlen_es.symm ▸ Nat.mod_lt _ hk_pos))
    have hq'_rot_ne : q'.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using hq'_ne
    have hq_rot_ne : q.rotate ((i₀ + r) % vs.length) ≠ [] := by
      simpa [List.rotate_eq_nil_iff] using hq_ne
    have h0 : (fracPow (q'.rotate r) (l + 1))[0]'(by rw [length_fracPow hq'_rot_ne]; omega) =
        (fracPow (q.rotate ((i₀ + r) % vs.length)) (l + 1))[0]'(by
          rw [length_fracPow hq_rot_ne]; omega) := by congr 1
    rw [getElem_fracPow hq'_rot_ne (Nat.succ_pos l), getElem_fracPow hq_rot_ne (Nat.succ_pos l),
      List.getElem_rotate, List.getElem_rotate] at h0
    simp only [Nat.zero_mod, Nat.zero_add, List.length_rotate, Nat.mod_eq_of_lt hr, hq_len,
      Nat.mod_mod] at h0
    have hfrac_pow := (fracPow_mul (q.rotate i₀) d).symm
    have hr_pow : r < d * (q.rotate i₀).length := by rw [hrot_len, Nat.mul_comm, ← hd_eq]; exact hr
    conv_rhs =>
      rw [show ((List.replicate d (q.rotate i₀)).flatten)[r]'(by rw [hpow_len]; exact hr) =
        (fracPow (q.rotate i₀) (d * (q.rotate i₀).length))[r]'(by
          rw [length_fracPow hrot_ne]; exact hr_pow) by congr 1]
    rw [getElem_fracPow hrot_ne hr_pow, List.getElem_rotate]
    simp only [hrot_len, hq_len, Nat.mod_add_mod]; simpa [Nat.add_comm] using h0
  have hd_eq_one : d = 1 := by
    by_contra hne
    exact (isPrimitive_iff_not_pow.1 hq'_prim).2 (q.rotate i₀) d (by omega) hq'_pow
  subst hd_eq_one
  simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil] at hq'_pow
  exact isConjugate_iff_exists_rotate.2 ⟨i₀, hq'_pow.symm⟩

/-- Two elementary circuits `C(p, l)` and `C(q, l)` coincide iff `p` and `q` are conjugate. -/
theorem circuitOfPrim_eq_iff {w : ℕ → α} {l : ℕ} {p q : List α}
    (hp : IsPrimitive p) (hq : IsPrimitive q)
    (hplen : p.length - 1 ≤ l) (hqlen : q.length - 1 ≤ l)
    (hpsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w)
    (hqsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) :
    circuitOfPrim w l p hp hplen hpsub = circuitOfPrim w l q hq hqlen hqsub ↔
      IsConjugate p q := by
  constructor
  · intro heq
    obtain ⟨r, _, _, _, _, huniq⟩ :=
      rauzyCircuit_exists_primitive_and_unique (circuitOfPrim w l p hp hplen hpsub)
    have hrp : IsConjugate r p := huniq p hp rfl rfl
    have hrq : IsConjugate r q := huniq q hq (by rw [heq]; rfl) (by rw [heq]; rfl)
    exact isConjugate_trans (isConjugate_symm hrp) hrq
  · intro hconj
    exact RauzyCircuit.ext (fracPowClass_eq_of_isConjugate hconj l)
      (fracPowClass_eq_of_isConjugate hconj (l + 1))

end LemmaCycles

/-! ### 5. Small, Primitive, and Quasi-Small Circuits and Theorem `bound` -/

section QuasiSmallAndBound

variable {α : Type*}

/-- An elementary circuit `C` in `\Gamma_l(w)` is *small* if its size is at most `l`. -/
def IsSmallCircuit {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) : Prop :=
  C.size ≤ l

theorem isSmallCircuit_def {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    IsSmallCircuit C = (C.size ≤ l) := by rfl

@[simp, grind =] theorem isSmallCircuit_iff {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l} :
    IsSmallCircuit C ↔ C.size ≤ l := by rfl

/-- An elementary circuit `C` in `\Gamma_l(w)` is *primitive* if there exists a primitive factor
`u` of length `l + 1` with `V(C) = [u]_l` and `E(C) = [u]_{l+1}`. -/
def IsPrimitiveCircuit {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) : Prop :=
  ∃ u : List α, u ∈ oneSidedLanguageOfLength w (l + 1) ∧ IsPrimitive u ∧
    C.vertexSet = fracPowClass u l ∧ C.edgeSet = fracPowClass u (l + 1)

theorem isPrimitiveCircuit_def {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    IsPrimitiveCircuit C =
      (∃ u : List α, u ∈ oneSidedLanguageOfLength w (l + 1) ∧ IsPrimitive u ∧
        C.vertexSet = fracPowClass u l ∧ C.edgeSet = fracPowClass u (l + 1)) := by rfl

@[simp, grind =] theorem isPrimitiveCircuit_iff {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l} :
    IsPrimitiveCircuit C ↔
      ∃ u : List α, u ∈ oneSidedLanguageOfLength w (l + 1) ∧ IsPrimitive u ∧
        C.vertexSet = fracPowClass u l ∧ C.edgeSet = fracPowClass u (l + 1) := by rfl

/-- An elementary circuit in `\Gamma_l(w)` is *quasi-small* if it is either small or primitive. -/
def IsQuasiSmallCircuit {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) : Prop :=
  IsSmallCircuit C ∨ IsPrimitiveCircuit C

theorem isQuasiSmallCircuit_def {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    IsQuasiSmallCircuit C = (IsSmallCircuit C ∨ IsPrimitiveCircuit C) := by rfl

@[simp, grind =] theorem isQuasiSmallCircuit_iff {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l} :
    IsQuasiSmallCircuit C ↔ IsSmallCircuit C ∨ IsPrimitiveCircuit C := by rfl

/-- An elementary circuit in `\Gamma_l(w)` is quasi-small iff its size is at most `l + 1`. -/
theorem isQuasiSmallCircuit_iff_size_le_succ {w : ℕ → α} {l : ℕ} (C : RauzyCircuit w l) :
    IsQuasiSmallCircuit C ↔ C.size ≤ l + 1 := by
  obtain ⟨q, hq_prim, hq_len, hV, hE, huniq⟩ := rauzyCircuit_exists_primitive_and_unique C
  constructor
  · rintro (hsmall | ⟨u, hu_mem, hu_prim, hVu, hEu⟩)
    · rw [isSmallCircuit_iff] at hsmall; exact le_trans hsmall (Nat.le_succ l)
    · have hqu := huniq u hu_prim hVu hEu
      have hu_len := length_eq_of_mem_oneSidedLanguageOfLength hu_mem
      have := isConjugate_length_eq hqu
      omega
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (isSmallCircuit_iff.2 (by omega))
    · right
      have hq_mem : q ∈ C.edgeSet := by
        rw [hE, mem_fracPowClass_iff]
        refine ⟨q, isConjugate_refl q, ?_⟩
        rw [← heq, ← hq_len, fracPow_length]
      exact ⟨q, C.edgeSet_subset hq_mem, hq_prim, hV, hE⟩

/-- If `C` is a quasi-small circuit in `\Gamma_l(w)` with associated primitive word `q`, then
`q.length - 1 ≤ l`. -/
theorem length_sub_one_le_of_isQuasiSmallCircuit {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l}
    (hqs : IsQuasiSmallCircuit C) {q : List α} (hq : IsPrimitive q)
    (hV : C.vertexSet = fracPowClass q l) (hE : C.edgeSet = fracPowClass q (l + 1)) :
    q.length - 1 ≤ l := by
  obtain ⟨r, _, hr_len, _, _, huniq⟩ := rauzyCircuit_exists_primitive_and_unique C
  have hrq := huniq q hq hV hE
  have hle := (isQuasiSmallCircuit_iff_size_le_succ C).1 hqs
  have := isConjugate_length_eq hrq
  omega

/-- Every circuit `circuitOfPrim w l q` with `q.length - 1 ≤ l` is quasi-small. -/
theorem isQuasiSmallCircuit_circuitOfPrim {w : ℕ → α} {l : ℕ} {q : List α}
    (hq : IsPrimitive q) (hlen : q.length - 1 ≤ l)
    (hsub : fracPowClass q (l + 1) ⊆ oneSidedWordFactors w) :
    IsQuasiSmallCircuit (circuitOfPrim w l q hq hlen hsub) := by
  rw [isQuasiSmallCircuit_iff_size_le_succ, size_circuitOfPrim]
  omega

/-- The set of all quasi-small circuits in `\Gamma_l(w)`. -/
def quasiSmallCircuitSet (w : ℕ → α) (l : ℕ) : Set (RauzyCircuit w l) :=
  { C | IsQuasiSmallCircuit C }

theorem quasiSmallCircuitSet_def (w : ℕ → α) (l : ℕ) :
    quasiSmallCircuitSet w l = { C | IsQuasiSmallCircuit C } := by rfl

@[simp, grind =] theorem mem_quasiSmallCircuitSet_iff {w : ℕ → α} {l : ℕ} {C : RauzyCircuit w l} :
    C ∈ quasiSmallCircuitSet w l ↔ IsQuasiSmallCircuit C := by rfl

/-- The quasi-small circuit complexity `Qs_w(l)` counting quasi-small circuits in `\Gamma_l(w)`. -/
noncomputable def quasiSmallComplexity (w : ℕ → α) (l : ℕ) : ℕ :=
  (quasiSmallCircuitSet w l).ncard

theorem quasiSmallComplexity_def (w : ℕ → α) (l : ℕ) :
    quasiSmallComplexity w l = (quasiSmallCircuitSet w l).ncard := by rfl

private lemma list_lex_append_left_cancel {β : Type*} [LinearOrder β] :
    ∀ {u x y : List β}, List.Lex (· < ·) (u ++ x) (u ++ y) → List.Lex (· < ·) x y
  | [], _, _, h => h
  | a :: u, x, y, h => by
    cases h with
    | rel hlt => exact absurd hlt (lt_irrefl a)
    | cons h' => exact list_lex_append_left_cancel h'

private lemma list_lex_append_right_of_eq_length {β : Type*} [LinearOrder β] :
    ∀ {x y : List β} (u : List β), x.length = y.length →
      List.Lex (· < ·) x y → List.Lex (· < ·) (x ++ u) (y ++ u)
  | [], [], _, _, h => nomatch h
  | a :: x, b :: y, u, hlen, h => by
    cases h with
    | rel hlt => exact List.Lex.rel hlt
    | cons h' => exact List.Lex.cons (list_lex_append_right_of_eq_length u (by simpa using hlen) h')

private lemma exists_unbordered_conjugate [LinearOrder α] {p : List α} (hp : IsPrimitive p) :
    ∃ L : List α, IsConjugate p L ∧ IsPrimitive L ∧ L.length = p.length ∧
      ∀ d : ℕ, 0 < d → d < L.length →
        ¬ (∀ (i : ℕ) (hi : i + d < L.length), L[i]'(by omega) = L[i + d]'hi) := by
  have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  let S : Finset (List α) := (Finset.range p.length).image p.rotate
  have hS_ne : S.Nonempty := ⟨p.rotate 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp_pos, rfl⟩⟩
  let L : List α := S.min' hS_ne
  have hL_mem : L ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.1 hL_mem
  have hpL : IsConjugate p L := isConjugate_iff_exists_rotate.2 ⟨k₀, hk₀⟩
  have hL_prim : IsPrimitive L := isPrimitive_of_isConjugate hpL hp
  have hL_len : L.length = p.length := (isConjugate_length_eq hpL).symm
  refine ⟨L, hpL, hL_prim, hL_len, fun d hd hlt hper ↦ ?_⟩
  have hL_min : ∀ r : ℕ, ¬ List.Lex (· < ·) (L.rotate r) L := by
    intro r
    have hmem : L.rotate r ∈ S := by
      rw [← hk₀, List.rotate_rotate, ← List.rotate_mod]
      exact Finset.mem_image.2 ⟨(k₀ + r) % p.length,
        Finset.mem_range.2 (Nat.mod_lt _ hp_pos), rfl⟩
    have hle : L ≤ L.rotate r := Finset.min'_le S (L.rotate r) hmem
    exact not_lt_of_ge hle
  set m := L.length - d
  have hm_lt : m < L.length := by omega
  set u := L.take m
  set x := L.drop m
  set y := L.take d
  have hu_len : u.length = m := by simp [u, hm_lt.le]
  have hx_len : x.length = d := by simp [x]; omega
  have hy_len : y.length = d := by simp [y, hlt.le]
  have hL_ux : L = u ++ x := (List.take_append_drop m L).symm
  have hdrop_d : L.drop d = u := by
    refine List.ext_getElem (by simp [u, hm_lt.le]; omega) fun i hi _ ↦ ?_
    have hi_m : i < m := by simp at hi; omega
    rw [List.getElem_drop, List.getElem_take]
    have h := (hper i (by omega)).symm
    simpa [Nat.add_comm] using h
  have hL_yu : L = y ++ u := by
    conv_lhs => rw [← List.take_append_drop d L, hdrop_d]
  have hrot_d : L.rotate d = u ++ y := by
    conv_lhs => rw [hL_yu, ← hy_len, List.rotate_append_length_eq]
  have hrot_m : L.rotate m = x ++ u := by
    conv_lhs => rw [hL_ux, ← hu_len, List.rotate_append_length_eq]
  have hne : L ≠ L.rotate d := ((isPrimitive_iff.1 hL_prim).2 d hd hlt).symm
  have hlt_d : List.Lex (· < ·) L (L.rotate d) :=
    lt_of_le_of_ne (not_lt.1 (hL_min d)) hne
  have hxy : List.Lex (· < ·) x y := by
    rw [hrot_d] at hlt_d
    conv at hlt_d => lhs; rw [hL_ux]
    exact list_lex_append_left_cancel hlt_d
  have hxu_yu : List.Lex (· < ·) (x ++ u) (y ++ u) :=
    list_lex_append_right_of_eq_length u (hx_len.trans hy_len.symm) hxy
  rw [← hrot_m, ← hL_yu] at hxu_yu
  exact hL_min m hxu_yu

/-- **Theorem `bound` (`Introduction.tex:16-21`, `Rauzy.tex:42-44`)**: for every infinite word `w`
over a finite alphabet and every `n : ℕ`, `Qs_w(n) ≤ C_w(n + 1) - C_w(n) + 1`. -/
theorem quasiSmallComplexity_le_complexity_sub_add_one [Finite α] (w : ℕ → α) (n : ℕ) :
    quasiSmallComplexity w n ≤ oneSidedComplexity w (n + 1) - oneSidedComplexity w n + 1 := by
  classical
  obtain ⟨N, ⟨eα⟩⟩ := Finite.exists_equiv_fin α
  let _ : LinearOrder α := LinearOrder.lift' eα eα.injective
  have hchoice : ∀ C : RauzyCircuit w n, IsQuasiSmallCircuit C →
      ∃ L : List α, IsPrimitive L ∧ L.length = C.size ∧ L.length ≤ n + 1 ∧
        C.vertexSet = fracPowClass L n ∧ C.edgeSet = fracPowClass L (n + 1) ∧
        ∀ d : ℕ, 0 < d → d < L.length →
          ¬ (∀ (i : ℕ) (hi : i + d < L.length), L[i]'(by omega) = L[i + d]'hi) := by
    intro C hqs
    obtain ⟨p, hp_prim, hp_len, hV, hE, _⟩ := rauzyCircuit_exists_primitive_and_unique C
    obtain ⟨L, hpL, hL_prim, hL_len, hunb⟩ := exists_unbordered_conjugate hp_prim
    have hsize : C.size ≤ n + 1 := (isQuasiSmallCircuit_iff_size_le_succ C).1 hqs
    exact ⟨L, hL_prim, hL_len.trans hp_len, by omega,
      hV.trans (fracPowClass_eq_of_isConjugate hpL n),
      hE.trans (fracPowClass_eq_of_isConjugate hpL (n + 1)), hunb⟩
  let pickL : RauzyCircuit w n → List α := fun C ↦
    if h : IsQuasiSmallCircuit C then (hchoice C h).choose else []
  let pickE : RauzyCircuit w n → List α := fun C ↦ fracPow (pickL C) (n + 1)
  have hpickL_spec : ∀ {C : RauzyCircuit w n} (h : IsQuasiSmallCircuit C),
      IsPrimitive (pickL C) ∧ (pickL C).length = C.size ∧ (pickL C).length ≤ n + 1 ∧
        C.vertexSet = fracPowClass (pickL C) n ∧
        C.edgeSet = fracPowClass (pickL C) (n + 1) ∧
        ∀ d : ℕ, 0 < d → d < (pickL C).length →
          ¬ (∀ (i : ℕ) (hi : i + d < (pickL C).length),
              (pickL C)[i]'(by omega) = (pickL C)[i + d]'hi) := by
    intro C h
    simp only [pickL, h, ↓reduceDIte]
    exact (hchoice C h).choose_spec
  have hpickE_mem : ∀ {C : RauzyCircuit w n}, IsQuasiSmallCircuit C → pickE C ∈ C.edgeSet := by
    intro C h
    rw [(hpickL_spec h).2.2.2.2.1, mem_fracPowClass_iff]
    exact ⟨pickL C, isConjugate_refl _, rfl⟩
  have hkey : ∀ {C₁ C₂ : RauzyCircuit w n},
      IsQuasiSmallCircuit C₁ → IsQuasiSmallCircuit C₂ →
      C₂.size ≤ C₁.size → pickE C₁ ∈ C₂.edgeSet → C₁ = C₂ := by
    intro C₁ C₂ h₁ h₂ hle hmem
    obtain ⟨hL1_prim, hL1_size, hL1_le, hV1, hE1, hL1_unb⟩ := hpickL_spec h₁
    obtain ⟨_, hL2_size, _, hV2, hE2, _⟩ := hpickL_spec h₂
    rw [hE2, mem_fracPowClass_iff] at hmem
    obtain ⟨q₂, hq₂_conj, hq₂_eq⟩ := hmem
    have hq₂_len : q₂.length = C₂.size := (isConjugate_length_eq hq₂_conj).symm.trans hL2_size
    have hq₂_ne : q₂ ≠ [] := fun h0 ↦ by
      have hpos := C₂.size_pos; rw [h0, List.length_nil] at hq₂_len; omega
    have hL1_ne : pickL C₁ ≠ [] := (isPrimitive_iff.1 hL1_prim).1
    have hE1_len : (pickE C₁).length = n + 1 := length_fracPow hL1_ne (n + 1)
    have hq₂_pos : 0 < q₂.length := List.length_pos_of_ne_nil hq₂_ne
    have hL1_per : ∀ (i : ℕ) (hi : i + q₂.length < (pickL C₁).length),
        (pickL C₁)[i]'(by omega) = (pickL C₁)[i + q₂.length]'hi := by
      intro i hi
      have htake : (pickE C₁).take (pickL C₁).length = pickL C₁ := by
        simpa [pickE] using (take_fracPow (pickL C₁) hL1_le).trans (fracPow_length (pickL C₁))
      have hget : ∀ j (hj : j < (pickL C₁).length),
          (pickL C₁)[j]'hj = q₂[j % q₂.length]'(Nat.mod_lt j hq₂_pos) := fun j hj ↦ by
        have h1 : ((pickE C₁).take (pickL C₁).length)[j]'(by simp [hE1_len]; omega) =
            (pickL C₁)[j]'hj := by congr 1
        rw [← h1, List.getElem_take]
        have h2 : (pickE C₁)[j]'(by omega) =
            (fracPow q₂ (n + 1))[j]'(by rw [length_fracPow hq₂_ne]; omega) := by
          congr 1; exact hq₂_eq.symm
        rw [h2, getElem_fracPow hq₂_ne (by omega)]
      rw [hget i (by omega), hget (i + q₂.length) hi]
      congr 1; exact (Nat.add_mod_right i q₂.length).symm
    have hlen_eq : q₂.length = (pickL C₁).length := by
      by_contra hne; exact hL1_unb q₂.length hq₂_pos (by omega) hL1_per
    have hL1_eq_q₂ : pickL C₁ = q₂ := by
      have h := congrArg (List.take (pickL C₁).length) hq₂_eq
      rw [show pickE C₁ = fracPow (pickL C₁) (n + 1) from rfl, take_fracPow (pickL C₁) hL1_le,
        fracPow_length, ← hlen_eq, take_fracPow q₂ (by omega), fracPow_length] at h
      exact h.symm
    have hconj : IsConjugate (pickL C₁) (pickL C₂) := isConjugate_symm (hL1_eq_q₂ ▸ hq₂_conj)
    exact RauzyCircuit.ext
      (hV1.trans ((fracPowClass_eq_of_isConjugate hconj n).trans hV2.symm))
      (hE1.trans ((fracPowClass_eq_of_isConjugate hconj (n + 1)).trans hE2.symm))
  have _ : Finite (RauzyCircuit w n) := finite_rauzyCircuit w n
  have hfin_qs : (quasiSmallCircuitSet w n).Finite := Set.toFinite _
  let S : Finset (RauzyCircuit w n) := hfin_qs.toFinset
  have hinj : Set.InjOn pickE (S : Set (RauzyCircuit w n)) := fun C₁ h₁ C₂ h₂ heq ↦ by
    have hqs₁ := hfin_qs.mem_toFinset.1 h₁; have hqs₂ := hfin_qs.mem_toFinset.1 h₂
    rcases le_total C₂.size C₁.size with hle | hle
    · exact hkey hqs₁ hqs₂ hle (heq ▸ hpickE_mem hqs₂)
    · exact (hkey hqs₂ hqs₁ hle (heq.symm ▸ hpickE_mem hqs₁)).symm
  have hconn_del : ∀ m : ℕ, ∀ T : Finset (RauzyCircuit w n), T.card ≤ m → T ⊆ S →
      ((rauzyGraph w n).deleteEdges (T.image pickE : Set (List α))).Connected := by
    intro m; induction m with
    | zero =>
      intro T hcard _
      rw [Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)]
      simpa only [Finset.image_empty, Finset.coe_empty, Graph.deleteEdges_empty] using
        rauzyGraph_connected w n
    | succ m ih =>
      intro T hcard hsubT
      by_cases hT : T.Nonempty
      · obtain ⟨C₀, hC₀T, hC₀_min⟩ := Finset.exists_min_image T (fun C ↦ C.size) hT
        let T' := T.erase C₀
        have hconn' := ih T' (by dsimp only [T']; rw [Finset.card_erase_of_mem hC₀T]; omega)
          (fun x hx ↦ hsubT (Finset.mem_of_mem_erase hx))
        have hqs₀ : IsQuasiSmallCircuit C₀ := hfin_qs.mem_toFinset.1 (hsubT hC₀T)
        obtain ⟨vs, es, hcirc, _, hes⟩ := C₀.exists_circuit
        have hdisj : ∀ e ∈ es, e ∉ (T'.image pickE : Set (List α)) := fun e he hmem ↦ by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hmem
          obtain ⟨C₁, hC₁T', rfl⟩ := hmem
          have hC₁T := Finset.mem_of_mem_erase hC₁T'
          exact Finset.ne_of_mem_erase hC₁T'
            (hkey (hfin_qs.mem_toFinset.1 (hsubT hC₁T)) hqs₀ (hC₀_min C₁ hC₁T) (hes.symm ▸ he))
        have hpick_es : pickE C₀ ∈ es := by
          have : pickE C₀ ∈ ({ e | e ∈ es } : Set (List α)) := hes ▸ hpickE_mem hqs₀; exact this
        rw [← Finset.insert_erase hC₀T, Finset.image_insert, Finset.coe_insert]
        exact connected_deleteEdges_singleton_of_simpleClosedPath hconn' hcirc.1 hdisj hpick_es
      · rw [Finset.not_nonempty_iff_eq_empty.1 hT]
        simpa only [Finset.image_empty, Finset.coe_empty, Graph.deleteEdges_empty] using
          rauzyGraph_connected w n
  have hDsub : (S.image pickE : Set (List α)) ⊆ oneSidedLanguageOfLength w (n + 1) := by
    intro e he; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at he
    obtain ⟨C, hCS, rfl⟩ := he
    exact C.edgeSet_subset (hpickE_mem (hfin_qs.mem_toFinset.1 hCS))
  have hbound := ncard_le_complexity_sub_add_one_of_connected_deleteEdges w n hDsub
    (hconn_del S.card S le_rfl Finset.Subset.rfl)
  have hcard : (S.image pickE : Set (List α)).ncard = quasiSmallComplexity w n := by
    rw [Finset.coe_image, hinj.ncard_image, Set.ncard_coe_finset,
      quasiSmallComplexity_def, Set.ncard_eq_toFinset_card _ hfin_qs]
  rwa [hcard] at hbound

end QuasiSmallAndBound

/-! ### 6. Finite-Word Rauzy Graphs, Connectivity, and Finite-Word Lemma `cycles` -/

section FiniteRauzy

variable {α : Type*}

/-- The set `F_u(n)` of length-`n` contiguous factors of a finite word `u : List α`. -/
def finiteFactorsOfLength (u : List α) (n : ℕ) : Set (List α) :=
  { v | v ∈ finiteFactors u ∧ v.length = n }

theorem finiteFactorsOfLength_def (u : List α) (n : ℕ) :
    finiteFactorsOfLength u n = { v | v ∈ finiteFactors u ∧ v.length = n } := by rfl

@[simp, grind =] theorem mem_finiteFactorsOfLength_iff {u : List α} {n : ℕ} {v : List α} :
    v ∈ finiteFactorsOfLength u n ↔ v ∈ finiteFactors u ∧ v.length = n := by rfl

private lemma take_mem_finiteFactorsOfLength {u : List α} {n : ℕ} {e : List α}
    (he : e ∈ finiteFactorsOfLength u (n + 1)) :
    e.take n ∈ finiteFactorsOfLength u n :=
  ⟨(List.take_prefix n e).isInfix.trans he.1, by simp [he.2]⟩

private lemma drop_one_mem_finiteFactorsOfLength {u : List α} {n : ℕ} {e : List α}
    (he : e ∈ finiteFactorsOfLength u (n + 1)) :
    e.drop 1 ∈ finiteFactorsOfLength u n :=
  ⟨(List.drop_suffix 1 e).isInfix.trans he.1, by simp [he.2]⟩

/-- The underlying undirected multigraph of the `n`-th Rauzy graph `\Gamma_n(u)` of a finite word
`u : List α`. -/
def rauzyGraphFinite (u : List α) (n : ℕ) : Graph (List α) (List α) where
  vertexSet := finiteFactorsOfLength u n
  edgeSet := finiteFactorsOfLength u (n + 1)
  IsLink e x y :=
    e ∈ finiteFactorsOfLength u (n + 1) ∧
      ((x = e.take n ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take n))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.take n, e.drop 1, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ h := by
    rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact take_mem_finiteFactorsOfLength h.1
    · exact drop_one_mem_finiteFactorsOfLength h.1

/-- The oriented Rauzy digraph `\Gamma_n(u)` of a finite word `u : List α`. -/
def rauzyDigraphFinite (u : List α) (n : ℕ) : Digraph (List α) where
  Adj x y := ∃ e ∈ finiteFactorsOfLength u (n + 1), e.take n = x ∧ e.drop 1 = y

@[simp, grind =] theorem vertexSet_rauzyGraphFinite (u : List α) (n : ℕ) :
    V(rauzyGraphFinite u n) = finiteFactorsOfLength u n := by rfl

@[simp, grind =] theorem rauzyGraphFinite_isLink_iff (u : List α) (n : ℕ) (e x y : List α) :
    (rauzyGraphFinite u n).IsLink e x y ↔
      e ∈ finiteFactorsOfLength u (n + 1) ∧
        ((x = e.take n ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take n)) := by rfl

/-- Every finite-word Rauzy graph `\Gamma_n(u)` with `n ≤ u.length` is weakly connected
(`Rauzy.tex:8-9`). -/
theorem rauzyGraphFinite_connected {u : List α} {n : ℕ} (hn : n ≤ u.length) :
    (rauzyGraphFinite u n).Connected := by
  have hreach : ∀ i : ℕ, i + n ≤ u.length →
      (rauzyGraphFinite u n).Reachable (u.take n) ((u.drop i).take n) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Graph.Reachable.refl ?_
      rw [vertexSet_rauzyGraphFinite, mem_finiteFactorsOfLength_iff]
      exact ⟨(List.take_prefix n u).isInfix, by simp [hn]⟩
    | succ i ih =>
      intro hi
      let e := (u.drop i).take (n + 1)
      have he_mem : e ∈ finiteFactorsOfLength u (n + 1) :=
        ⟨(List.take_prefix (n + 1) (u.drop i)).isInfix.trans (List.drop_suffix i u).isInfix,
          by simp [e]; omega⟩
      have he_take : e.take n = (u.drop i).take n := by
        simp [e, List.take_take]
      have he_drop : e.drop 1 = (u.drop (i + 1)).take n := by
        refine List.ext_getElem (by simp [e]; omega) fun j hj _ ↦ ?_
        simp only [e, List.getElem_drop, List.getElem_take]
        congr 1
        omega
      have hlink : (rauzyGraphFinite u n).IsLink e ((u.drop i).take n) ((u.drop (i + 1)).take n) :=
        (rauzyGraphFinite_isLink_iff u n e _ _).2 ⟨he_mem, Or.inl ⟨he_take.symm, he_drop.symm⟩⟩
      exact (ih (by omega)).trans hlink.reachable
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨u.take n, by
      rw [vertexSet_rauzyGraphFinite, mem_finiteFactorsOfLength_iff]
      exact ⟨(List.take_prefix n u).isInfix, by simp [hn]⟩⟩, fun x y hx hy ↦ ?_⟩
  rw [vertexSet_rauzyGraphFinite, mem_finiteFactorsOfLength_iff] at hx hy
  obtain ⟨⟨sx, tx, hsx⟩, hxlen⟩ := hx
  obtain ⟨⟨sy, ty, hsy⟩, hylen⟩ := hy
  have hix : sx.length + n ≤ u.length := by
    have := congrArg List.length hsx; simp only [List.length_append, hxlen] at this; omega
  have hiy : sy.length + n ≤ u.length := by
    have := congrArg List.length hsy; simp only [List.length_append, hylen] at this; omega
  have hdx : (u.drop sx.length).take n = x := by
    rw [← hsx, List.append_assoc, List.drop_left, ← hxlen, List.take_left]
  have hdy : (u.drop sy.length).take n = y := by
    rw [← hsy, List.append_assoc, List.drop_left, ← hylen, List.take_left]
  exact (hdx ▸ hreach sx.length hix).symm.trans (hdy ▸ hreach sy.length hiy)

/-- A simple closed path in the finite-word Rauzy graph `\Gamma_l(u)`. -/
def IsSimpleClosedPathFinite (u : List α) (l : ℕ) (vs es : List (List α)) : Prop :=
  vs ≠ [] ∧
    es.length = vs.length ∧
    es.Nodup ∧
    (∀ v ∈ vs, v ∈ finiteFactorsOfLength u l) ∧
    (∀ e ∈ es, e ∈ finiteFactorsOfLength u (l + 1)) ∧
    ∀ (t : ℕ) (ht : t < vs.length) (hte : t < es.length),
      es[t].take l = vs[t] ∧
        es[t].drop 1 = vs[(t + 1) % vs.length]'(Nat.mod_lt _ (by omega))

/-- An elementary circuit in the finite-word Rauzy graph `\Gamma_l(u)`. -/
def IsElementaryCircuitFinite (u : List α) (l : ℕ) (vs es : List (List α)) : Prop :=
  IsSimpleClosedPathFinite u l vs es ∧ vs.Nodup

/-- An elementary circuit subgraph in the finite-word Rauzy graph `\Gamma_l(u)`. -/
@[ext]
structure RauzyCircuitFinite (u : List α) (l : ℕ) where
  /-- The vertex set of the circuit. -/
  vertexSet : Set (List α)
  /-- The edge set of the circuit. -/
  edgeSet : Set (List α)
  /-- Realization by a vertex-disjoint simple closed path `(vs, es)`. -/
  exists_circuit : ∃ vs es : List (List α),
    IsElementaryCircuitFinite u l vs es ∧ vertexSet = { v | v ∈ vs } ∧ edgeSet = { e | e ∈ es }

/-- The size of an elementary circuit in `\Gamma_l(u)`. -/
noncomputable def RauzyCircuitFinite.size {u : List α} {l : ℕ} (C : RauzyCircuitFinite u l) : ℕ :=
  C.vertexSet.ncard

/-- **Lemma `cycles` for finite words (`Rauzy.tex:26-29`)**: for any finite word `u`, any `l`, and
any elementary circuit `C` in `\Gamma_l(u)`, there exists a primitive word `q` of length `C.size`,
unique up to conjugacy, with `C.vertexSet = fracPowClass q l` and
`C.edgeSet = fracPowClass q (l + 1)`. -/
theorem rauzyCircuitFinite_exists_primitive_and_unique {u : List α} {l : ℕ}
    (C : RauzyCircuitFinite u l) :
    ∃ q : List α, IsPrimitive q ∧ q.length = C.size ∧
      C.vertexSet = fracPowClass q l ∧ C.edgeSet = fracPowClass q (l + 1) ∧
      ∀ q' : List α, IsPrimitive q' →
        C.vertexSet = fracPowClass q' l → C.edgeSet = fracPowClass q' (l + 1) →
        IsConjugate q q' := by
  obtain ⟨vs, es, hC, hv, he⟩ := C.exists_circuit
  have hvs_pos : 0 < vs.length := List.length_pos_of_ne_nil hC.1.1
  have hes_pos : 0 < es.length := by rw [hC.1.2.1]; exact hvs_pos
  have he0 := hC.1.2.2.2.2.1 _ (List.getElem_mem hes_pos)
  have hu_pos : 0 < u.length := by
    have := he0.1.length_le; rw [he0.2] at this; omega
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos hu_pos
  let w : ℕ → α := List.periodicWord u hu_ne
  have hu_fac : u ∈ oneSidedWordFactors w := by
    refine mem_oneSidedWordFactors_iff.2 ⟨0, ?_⟩
    refine List.ext_getElem (by simp) fun j _ hj ↦ ?_
    simp [getElem_infSlice, w, List.periodicWord_def, Nat.mod_eq_of_lt hj]
  have hsub_len : ∀ m : ℕ, finiteFactorsOfLength u m ⊆ oneSidedLanguageOfLength w m :=
    fun m x ⟨hx, hlen⟩ ↦
      mem_oneSidedLanguageOfLength_iff_factors_and_length.2
        ⟨isInfix_mem_oneSidedWordFactors hu_fac hx, hlen⟩
  let C' : RauzyCircuit w l :=
    { vertexSet := C.vertexSet
      edgeSet := C.edgeSet
      exists_circuit := ⟨vs, es, ⟨⟨hC.1.1, hC.1.2.1, hC.1.2.2.1,
        fun v hv_mem ↦ hsub_len l (hC.1.2.2.2.1 v hv_mem),
        fun e he_mem ↦ hsub_len (l + 1) (hC.1.2.2.2.2.1 e he_mem),
        hC.1.2.2.2.2.2⟩, hC.2⟩, hv, he⟩ }
  exact rauzyCircuit_exists_primitive_and_unique C'

end FiniteRauzy

end Papers.arxiv_2207_05859
