module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.GreedyCutCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Greedy Cut Extension, Theorem 1, Lemma 2, and Lemma 3

This module implements and verifies the linear-time reverse-order cut-extension algorithm of
Section 4 of `arXiv:2202.13727`:

## Main definitions

* `extendFromSuffixCut`: given a tree-bipartite decomposition `H_0, ..., H_{t-1}`, an index
  `i ≤ t`, and an initial cut `initCol` on the suffix `H_{≥ i}`, extends `initCol` greedily in
  reverse order across `H_{i-1}, ..., H_0` in `O(n + m)` time.
* `maxCutThm1`: computes a tree-bipartite decomposition via `buildTBD` and applies
  `extendFromSuffixCut` from the empty suffix (`i = t`), running in `O(m)` time for `m ≥ 1`.

## Main results

* `extendFromSuffixCut_spec`: exact cut lower bound and `O(n + m)` time bound for
  `extendFromSuffixCut`.
* `maxCutThm1_cut_bound`: sharp integer inequality `m + n ≤ 2 * cut + x + 1` and `O(n + m)` time
  bound for `maxCutThm1`.
* `theorem_1_approx`: **Theorem 1** (`thm1`) of `arXiv:2202.13727` (`O(m)`-time combinatorial
  `(1/2 + (n - 1) / (2m))`-approximation algorithm).
* `lemma_2_even_cycle_suffix`: **Lemma 2** (`lem2`) of `arXiv:2202.13727` (`O(m)`-time
  `(1/2 + n / (2m))`-approximation given a maximum cut of an even-cycle suffix `G[H_{≥ i}]`).
* `lemma_3_strict_suffix_bound` and `lemma_3_strict_suffix_bound_of_tbd`: **Lemma 3** (`lem3`)
  of `arXiv:2202.13727` (`O(m)`-time `(1/2 + n / (2m))`-approximation when
  `mc(G[H_{≥ i}]) < |E(G[H_{≥ i}])| - y`).
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

/-- Linear-time reverse-order greedy cut extension from an initial coloring `initCol` on the
suffix `H_{≥ i}` across components `H_{i-1}, ..., H_0` (Theorem 1 & Lemma 2). -/
def extendFromSuffixCut {n : ℕ} (adj : Vector (List (Fin n)) n) (comps : List (TBDComp n))
    (i : ℕ) (initCol : Vector Bool n) : TimeM ℕ (Vector Bool n) := do
  let compId ← buildCompId comps
  let vis0 ← vinit n false
  let indexed := (comps.take i).zipIdx
  let res ← listFoldM indexed.reverse (vis0, initCol) fun st pair =>
    extendOneComp adj compId pair.2 pair.1.verts st.1 st.2
  pure res.2

/-- Linear-time `(1/2 + (n - 1) / (2m))`-approximation algorithm for MAX CUT (Theorem 1 of
`arXiv:2202.13727`). -/
def maxCutThm1 {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (Vector Bool n) := do
  let comps ← buildTBD adj
  let initCol ← vinit n false
  extendFromSuffixCut adj comps comps.length initCol

section CutAccounting

private theorem card_induce_edges_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
  classical
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    change s(a.1, b.1) ∈ G.edgeFinset.filter _
    have hab' : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hab
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hab', fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    exact hv.elim (fun h => h ▸ Finset.mem_coe.mp a.2) (fun h => h ▸ Finset.mem_coe.mp b.2)
  · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hab
    refine ⟨s(⟨a, Finset.mem_coe.mpr (hab.2 a (Sym2.mem_mk_left a b))⟩,
      ⟨b, Finset.mem_coe.mpr (hab.2 b (Sym2.mem_mk_right a b))⟩),
      SimpleGraph.mem_edgeFinset.mpr hab.1, rfl⟩

private theorem cutSizeBool_induce_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : V → Bool) :
    cutSizeBool (G.induce (S : Set V)) (fun z => c z.1) =
      ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).filter fun e =>
        e.lift ⟨fun a b => decide (c a ≠ c b), by intro a b; simp [ne_comm]⟩ = true).card := by
  classical
  rw [cutSizeBool_eq_card_filter]
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    change s(a.1, b.1) ∈ _
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
      at hab ⊢
    refine ⟨⟨hab.1, fun v hv => ?_⟩, hab.2⟩
    rw [Sym2.mem_iff] at hv
    exact hv.elim (fun h => h ▸ Finset.mem_coe.mp a.2) (fun h => h ▸ Finset.mem_coe.mp b.2)
  · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq] at hab
    refine ⟨s(⟨a, Finset.mem_coe.mpr (hab.1.2 a (Sym2.mem_mk_left a b))⟩,
      ⟨b, Finset.mem_coe.mpr (hab.1.2 b (Sym2.mem_mk_right a b))⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq]
    exact ⟨hab.1.1, hab.2⟩

private theorem induce_edges_union_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card +
        (G.induce (B : Set V)).edgeFinset.card + (edgesBetween G A B).card ∧
    ∀ c : V → Bool,
      cutSizeBool (G.induce ((A ∪ B : Finset V) : Set V)) (fun z => c z.1) =
        cutSizeBool (G.induce (A : Set V)) (fun z => c z.1) +
          cutSizeBool (G.induce (B : Set V)) (fun z => c z.1) +
          ((edgesBetween G A B).filter fun e =>
            e.lift ⟨fun a b => decide (c a ≠ c b), by intro a b; simp [ne_comm]⟩ = true).card := by
  classical
  let eIn (X : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X
  have heU : eIn (A ∪ B) = eIn A ∪ eIn B ∪ edgesBetween G A B := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [eIn, Finset.mem_union, Finset.mem_filter, mem_edgesBetween,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨hab, hm⟩
      rcases hm a (Sym2.mem_mk_left a b) with ha | ha <;>
        rcases hm b (Sym2.mem_mk_right a b) with hb | hb
      · left; left; refine ⟨hab, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv; exact hv.elim (· ▸ ha) (· ▸ hb)
      · right; exact ⟨hab, a, ha, b, hb, rfl⟩
      · right; exact ⟨hab, b, hb, a, ha, Sym2.eq_swap⟩
      · left; right; refine ⟨hab, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv; exact hv.elim (· ▸ ha) (· ▸ hb)
    · rintro ((⟨hab, h1⟩ | ⟨hab, h2⟩) | ⟨hab, x, hx, y, hy, heq⟩)
      · exact ⟨hab, fun v hv => Or.inl (h1 v hv)⟩
      · exact ⟨hab, fun v hv => Or.inr (h2 v hv)⟩
      · refine ⟨hab, fun v hv => ?_⟩
        rw [heq, Sym2.mem_iff] at hv
        exact hv.elim (fun h => Or.inl (h ▸ hx)) (fun h => Or.inr (h ▸ hy))
  have hd12 : Disjoint (eIn A) (eIn B) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    refine Sym2.ind (fun a b h1' h2' => ?_) e h1 h2
    exact Finset.disjoint_left.mp hdisj
      ((Finset.mem_filter.mp h1').2 a (Sym2.mem_mk_left a b))
      ((Finset.mem_filter.mp h2').2 a (Sym2.mem_mk_left a b))
  have hd12_3 : Disjoint (eIn A ∪ eIn B) (edgesBetween G A B) := by
    rw [Finset.disjoint_left]
    intro e h12 h3
    rw [mem_edgesBetween] at h3
    obtain ⟨_, x, hx, y, hy, rfl⟩ := h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_filter.mp h1).2 y (Sym2.mem_mk_right x y)) hy
    · exact Finset.disjoint_left.mp hdisj hx
        ((Finset.mem_filter.mp h2).2 x (Sym2.mem_mk_left x y))
  constructor
  · rw [card_induce_edges_eq_filter, card_induce_edges_eq_filter, card_induce_edges_eq_filter]
    change (eIn (A ∪ B)).card = (eIn A).card + (eIn B).card + (edgesBetween G A B).card
    rw [heU, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  · intro c
    let p : Sym2 V → Bool := fun e =>
      e.lift ⟨fun a b => decide (c a ≠ c b), by intro a b; simp [ne_comm]⟩
    rw [cutSizeBool_induce_eq_filter, cutSizeBool_induce_eq_filter, cutSizeBool_induce_eq_filter]
    change ((eIn (A ∪ B)).filter fun e => p e = true).card =
      ((eIn A).filter fun e => p e = true).card +
        ((eIn B).filter fun e => p e = true).card +
        ((edgesBetween G A B).filter fun e => p e = true).card
    rw [heU, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (by
        rw [← Finset.filter_union]
        exact Finset.disjoint_filter_filter hd12_3),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd12)]

private theorem cutSizeBool_induce_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    cutSizeBool (G.induce ((Finset.univ : Finset V) : Set V)) (fun z => c z.1) =
      cutSizeBool G c := by
  classical
  rw [cutSizeBool_induce_eq_filter, cutSizeBool_eq_card_filter]
  congr 1
  have : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) = G.edgeFinset := by
    ext e; simp
  rw [this]

private theorem card_induce_univ_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  classical
  rw [card_induce_edges_eq_filter]
  have : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) = G.edgeFinset := by
    ext e; simp
  rw [this]

private theorem cutSizeBool_induce_congr {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {c₁ c₂ : V → Bool}
    (h : ∀ v ∈ S, c₁ v = c₂ v) :
    cutSizeBool (G.induce (S : Set V)) (fun z => c₁ z.1) =
      cutSizeBool (G.induce (S : Set V)) (fun z => c₂ z.1) := by
  congr 1
  funext z
  exact h z.1 (Finset.mem_coe.mp z.2)

private theorem cutSizeBool_induce_eq_of_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : S₁ = S₂) (c : V → Bool) :
    cutSizeBool (G.induce (S₁ : Set V)) (fun z => c z.1) =
      cutSizeBool (G.induce (S₂ : Set V)) (fun z => c z.1) := by
  subst h; rfl

private theorem cutSizeBool_eq_edges_of_proper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → Bool}
    (hprop : ∀ a b : V, G.Adj a b → c a ≠ c b) :
    cutSizeBool G c = G.edgeFinset.card := by
  classical
  rw [cutSizeBool_eq_card_filter]
  have : (G.edgeFinset.filter fun e =>
      e.lift ⟨fun a b => decide (c a ≠ c b), by intro a b; simp [ne_comm]⟩ = true) =
      G.edgeFinset := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq,
      and_iff_left_iff_imp]
    exact hprop a b
  rw [this]

private theorem list_map_sum_eq_range_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ j ∈ Finset.range L.length, (L[j]?.elim 0 f) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [Nat.add_comm]

/-- Full specification of `extendFromSuffixCut`: preserves `initCol` on `H_{≥ i}`, achieves the
sharp greedy cut-size lower bound (both for `i < H.length` and `i = H.length`), and runs in
`O(n + m)` ticks. -/
theorem extendFromSuffixCut_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (comps : List (TBDComp n)) (i : ℕ) (hi : i ≤ comps.length)
    (initCol : Vector Bool n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ []) :
    let H := tbdFinsets comps
    let col := (extendFromSuffixCut A.adj comps i initCol).ret
    (∀ v ∈ suffixVerts H i, col[v] = initCol[v]) ∧
    (i < H.length →
      G.edgeFinset.card + n +
        2 * cutSizeBool (G.induce (suffixVerts H i : Set (Fin n))) (fun z => initCol[z.1]) ≤
      2 * cutSizeBool G (fun v => col[v]) + (suffixVerts H i).card +
        iocCountBefore G H i + (G.induce (suffixVerts H i : Set (Fin n))).edgeFinset.card) ∧
    (i = H.length →
      G.edgeFinset.card + n ≤ 2 * cutSizeBool G (fun v => col[v]) + iocCount G H + 1) ∧
    (extendFromSuffixCut A.adj comps i initCol).time ≤ 8 * adjListSize A.adj + 29 * n + 6 := by
  classical
  set H := tbdFinsets comps
  have hlen_H : H.length = comps.length := tbdFinsets_length comps
  have hget_H : ∀ (k : ℕ) (hk : k < H.length),
      H[k]'hk = (comps[k]'(by omega)).verts.toFinset := fun k hk => tbdFinsets_getElem comps k hk
  have hcomps_disj : comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have := List.pairwise_iff_getElem.mp htbd.pairwise_disjoint a b (by omega) (by omega) hab
    simpa [hget_H] using this
  have hcompId_spec := buildCompId_spec comps hcomps_disj
  set compId := (buildCompId comps).ret
  have hcid_iff : ∀ (k : ℕ) (hk : k < comps.length) (v : Fin n),
      compId[v] = k ↔ v ∈ (comps[k]'hk).verts.toFinset := by
    intro k hk v
    constructor
    · intro hcv
      obtain ⟨S, hS, hvS⟩ := htbd.cover v
      rw [List.mem_iff_getElem] at hS
      obtain ⟨j, hj, rfl⟩ := hS
      rw [hget_H j hj, List.mem_toFinset] at hvS
      have hcj := hcompId_spec j (by omega) v hvS
      have hjk : j = k := hcj.symm.trans hcv
      subst hjk
      exact List.mem_toFinset.mpr hvS
    · intro hv; exact hcompId_spec k hk v (List.mem_toFinset.mp hv)
  have hT_iff : ∀ (k : ℕ) (hk : k < comps.length) (w : Fin n),
      k < compId[w] ↔ w ∈ strictSuffixVerts H k := by
    intro k hk w
    rw [mem_strictSuffixVerts]
    constructor
    · intro hlt
      obtain ⟨S, hS, hwS⟩ := htbd.cover w
      rw [List.mem_iff_getElem] at hS
      obtain ⟨j, hj, rfl⟩ := hS
      have hcw := hcompId_spec j (by omega) w (by rwa [hget_H j hj, List.mem_toFinset] at hwS)
      exact ⟨j, by omega, hj, hwS⟩
    · rintro ⟨j, hkj, hj, hwj⟩
      rw [hget_H j hj, List.mem_toFinset] at hwj
      have hcw := hcompId_spec j (by omega) w hwj
      omega
  have hcomp_conn_bip : ∀ (k : ℕ) (hk : k < H.length),
      (G.induce (H[k]'hk : Set (Fin n))).Connected ∧
      (G.induce (H[k]'hk : Set (Fin n))).IsBipartite ∧
      (k + 1 < H.length →
        (H[k]'hk).card ≤ (G.induce (H[k]'hk : Set (Fin n))).edgeFinset.card +
          if IsIOCTree G H k hk then 1 else 0) ∧
      (H[k]'hk).card ≤ (G.induce (H[k]'hk : Set (Fin n))).edgeFinset.card + 1 := by
    intro k hk
    by_cases hlt : k + 1 < H.length
    · rcases htbd.init_ioc_or_cb k hlt with hioc | hcb
      · have hT := (isIOCTree_iff.mp hioc).2.1
        have hce : (G.induce (H[k]'hk : Set (Fin n))).edgeFinset.card + 1 = (H[k]'hk).card := by
          simpa using hT.card_edgeFinset
        exact ⟨hT.1, hT.isBipartite, fun _ => by simp [hioc]; omega, by omega⟩
      · obtain ⟨hc, hb, hcyc⟩ := isCBGraph_iff.mp hcb
        have hce : (H[k]'hk).card ≤ (G.induce (H[k]'hk : Set (Fin n))).edgeFinset.card := by
          simpa using card_le_card_edgeFinset_of_connected_hasCycle hc hcyc
        exact ⟨hc, hb, fun _ => by omega, by omega⟩
    · have hk_last : k = H.length - 1 := by omega
      have hlast_lt : H.length - 1 < H.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil htbd.ne_nil) Nat.one_pos
      have hHk_eq : H[k]'hk = H[H.length - 1]'hlast_lt := by congr 1
      rw [hHk_eq]
      rcases htbd.last_cb_or_tree with hcb | hT
      · obtain ⟨hc, hb, hcyc⟩ := isCBGraph_iff.mp hcb
        have hce : (H[H.length - 1]'hlast_lt).card ≤
            (G.induce (H[H.length - 1]'hlast_lt : Set (Fin n))).edgeFinset.card := by
          simpa using card_le_card_edgeFinset_of_connected_hasCycle hc hcyc
        exact ⟨hc, hb, fun h => absurd h hlt, by omega⟩
      · have hce : (G.induce (H[H.length - 1]'hlast_lt : Set (Fin n))).edgeFinset.card + 1 =
            (H[H.length - 1]'hlast_lt).card := by
          simpa using hT.card_edgeFinset
        exact ⟨hT.1, hT.isBipartite, fun h => absurd h hlt, by omega⟩
  let foldStep : (Vector Bool n × Vector Bool n) → (TBDComp n × ℕ) →
      TimeM ℕ (Vector Bool n × Vector Bool n) := fun st pair =>
    extendOneComp A.adj compId pair.2 pair.1.verts st.1 st.2
  have hloop : ∀ (m : ℕ) (hm : m ≤ comps.length),
      ∀ (vis col : Vector Bool n),
      (∀ (k : ℕ) (hk : k < m) (v : Fin n),
        v ∈ (comps[k]'(Nat.lt_of_lt_of_le hk hm)).verts → vis[v] = false) →
      let step := listFoldM ((comps.take m).zipIdx).reverse (vis, col) foldStep
      (∀ v ∈ suffixVerts H m, step.ret.2[v] = col[v]) ∧
      (m < H.length →
        G.edgeFinset.card + n +
          2 * cutSizeBool (G.induce (suffixVerts H m : Set (Fin n))) (fun z => col[z.1]) ≤
        2 * cutSizeBool G (fun v => step.ret.2[v]) + (suffixVerts H m).card +
          iocCountBefore G H m + (G.induce (suffixVerts H m : Set (Fin n))).edgeFinset.card) ∧
      (m = H.length →
        G.edgeFinset.card + n ≤
          2 * cutSizeBool G (fun v => step.ret.2[v]) + iocCount G H + 1) ∧
      step.time ≤
        8 * (∑ j ∈ Finset.range m, ∑ u ∈ (comps.take m)[j]?.elim ∅ (·.verts.toFinset),
              (A.adj[u]).length) +
        11 * (∑ j ∈ Finset.range m, ((comps.take m)[j]?.elim 0 (·.verts.length))) +
        11 * m + 1 := by
    intro m
    induction m with
    | zero =>
      intro _ vis col _
      have hs0 : suffixVerts H 0 = Finset.univ := htbd.suffixVerts_zero
      have hpos : 0 < H.length := List.length_pos_of_ne_nil htbd.ne_nil
      dsimp only
      simp only [List.take_zero, List.zipIdx_nil, List.reverse_nil, Finset.range_zero,
        Finset.sum_empty, mul_zero, add_zero]
      simp only [listFoldM_nil_ret, listFoldM_nil_time]
      refine ⟨fun _ _ => trivial, fun _ => ?_, fun h => by omega, by omega⟩
      have hcut0 : cutSizeBool (G.induce (suffixVerts H 0 : Set (Fin n))) (fun z => col[z.1]) =
          cutSizeBool G (fun v => col[v]) :=
        (cutSizeBool_induce_eq_of_eq G hs0 (fun v => col[v])).trans
          (cutSizeBool_induce_univ G (fun v => col[v]))
      have hedge0 : (G.induce (suffixVerts H 0 : Set (Fin n))).edgeFinset.card =
          G.edgeFinset.card := by
        rw [hs0]; exact card_induce_univ_edges G
      have hcard0 : (suffixVerts H 0).card = n := by rw [hs0, Finset.card_univ, Fintype.card_fin]
      omega
    | succ m ih =>
      intro hm vis col hvis
      have hm_lt : m < comps.length := by omega
      have hm_H : m < H.length := by omega
      have htake_succ : comps.take (m + 1) = comps.take m ++ [comps[m]'hm_lt] :=
        List.take_succ_eq_append_getElem hm_lt
      have hzip_rev : ((comps.take (m + 1)).zipIdx).reverse =
          (comps[m]'hm_lt, m) :: ((comps.take m).zipIdx).reverse := by
        rw [htake_succ, List.zipIdx_append, List.length_take_of_le (by omega), Nat.zero_add,
          List.zipIdx_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
      obtain ⟨hnd_m, hne_m⟩ := hnd (comps[m]'hm_lt) (List.getElem_mem hm_lt)
      obtain ⟨hconn_m, hbip_m, hedge_init_m, hedge_all_m⟩ := hcomp_conn_bip m hm_H
      have hHm : H[m]'hm_H = (comps[m]'hm_lt).verts.toFinset := hget_H m hm_H
      have hdisj_m : Disjoint (comps[m]'hm_lt).verts.toFinset (strictSuffixVerts H m) := by
        rw [← hHm]; exact htbd.disjoint_strictSuffixVerts hm_H
      have hone := extendOneComp_spec A compId m (comps[m]'hm_lt).verts vis col hnd_m hne_m
        (hcid_iff m hm_lt)
        (fun v hv => hvis m (Nat.lt_succ_self m) v (List.mem_toFinset.mp hv))
        (by rwa [← hHm]) (by rwa [← hHm]) (strictSuffixVerts H m) hdisj_m (hT_iff m hm_lt)
      set r1 := (extendOneComp A.adj compId m (comps[m]'hm_lt).verts vis col).ret
      obtain ⟨h1_out, h1_prop, h1_cross, h1_time⟩ := hone
      have hvis1 : ∀ (k : ℕ) (hk : k < m) (v : Fin n),
          v ∈ (comps[k]'(Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hm))).verts →
          r1.1[v] = false := by
        intro k hk v hv
        have hv_not : v ∉ (comps[m]'hm_lt).verts.toFinset := by
          have hd := List.pairwise_iff_getElem.mp hcomps_disj k m (by omega) hm_lt hk
          exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hv)
        rw [(h1_out v hv_not).1]
        exact hvis k (Nat.lt_succ_of_lt hk) v hv
      obtain ⟨ih_pres, ih_lt, _, ih_time⟩ := ih (Nat.le_of_succ_le hm) r1.1 r1.2 hvis1
      have hfold_ret : (listFoldM ((comps.take (m + 1)).zipIdx).reverse (vis, col) foldStep).ret =
          (listFoldM ((comps.take m).zipIdx).reverse (r1.1, r1.2) foldStep).ret := by
        rw [hzip_rev]; simp [foldStep, r1]
      have hfold_time :
          (listFoldM ((comps.take (m + 1)).zipIdx).reverse (vis, col) foldStep).time =
          1 + (extendOneComp A.adj compId m (comps[m]'hm_lt).verts vis col).time +
          (listFoldM ((comps.take m).zipIdx).reverse (r1.1, r1.2) foldStep).time := by
        rw [hzip_rev]
        have hr1_eta : (r1.1, r1.2) = r1 := Prod.mk.eta
        rw [hr1_eta]
        simp only [listFoldM_cons_time, foldStep, r1]; omega
      have hsuff_u : suffixVerts H m = H[m]'hm_H ∪ suffixVerts H (m + 1) := by
        rw [suffixVerts_eq_union hm_H, strictSuffixVerts_eq]
      have hdisj_u : Disjoint (H[m]'hm_H) (suffixVerts H (m + 1)) := by
        simpa [strictSuffixVerts_eq] using htbd.disjoint_strictSuffixVerts hm_H
      obtain ⟨he_part, hc_part⟩ := induce_edges_union_partition G hdisj_u
      have hcard_u : (suffixVerts H m).card = (H[m]'hm_H).card + (suffixVerts H (m + 1)).card := by
        rw [hsuff_u, Finset.card_union_of_disjoint hdisj_u]
      have hcut_m_in : cutSizeBool (G.induce (H[m]'hm_H : Set (Fin n))) (fun z => r1.2[z.1]) =
          (G.induce (H[m]'hm_H : Set (Fin n))).edgeFinset.card :=
        cutSizeBool_eq_edges_of_proper _ fun a b hab =>
          h1_prop a.1 b.1 (by rw [← hHm]; exact Finset.mem_coe.mp a.2)
            (by rw [← hHm]; exact Finset.mem_coe.mp b.2) hab
      have hcut_tail_eq :
          cutSizeBool (G.induce (suffixVerts H (m + 1) : Set (Fin n))) (fun z => r1.2[z.1]) =
          cutSizeBool (G.induce (suffixVerts H (m + 1) : Set (Fin n))) (fun z => col[z.1]) :=
        cutSizeBool_induce_congr G (suffixVerts H (m + 1)) fun v hv =>
          (h1_out v (by rw [← hHm]; exact Finset.disjoint_right.mp hdisj_u hv)).2
      have hcut_u_eq :
          cutSizeBool (G.induce (suffixVerts H m : Set (Fin n))) (fun z => r1.2[z.1]) =
          (G.induce (H[m]'hm_H : Set (Fin n))).edgeFinset.card +
            cutSizeBool (G.induce (suffixVerts H (m + 1) : Set (Fin n))) (fun z => col[z.1]) +
            ((edgesBetween G (H[m]'hm_H) (suffixVerts H (m + 1))).filter fun e =>
              e.lift ⟨fun a b => decide (r1.2[a] ≠ r1.2[b]),
                by intro a b; simp [ne_comm]⟩ = true).card := by
        rw [cutSizeBool_induce_eq_of_eq G hsuff_u (fun v => r1.2[v]),
          hc_part (fun v => r1.2[v]), hcut_m_in, hcut_tail_eq]
      have hedge_u_eq :
          (G.induce (suffixVerts H m : Set (Fin n))).edgeFinset.card =
          (G.induce (H[m]'hm_H : Set (Fin n))).edgeFinset.card +
            (G.induce (suffixVerts H (m + 1) : Set (Fin n))).edgeFinset.card +
            (edgesBetween G (H[m]'hm_H) (suffixVerts H (m + 1))).card := by
        rw [hsuff_u]; exact he_part
      have h1_cross' : (edgesBetween G (H[m]'hm_H) (suffixVerts H (m + 1))).card ≤
          2 * ((edgesBetween G (H[m]'hm_H) (suffixVerts H (m + 1))).filter fun e =>
            e.lift ⟨fun a b => decide (r1.2[a] ≠ r1.2[b]),
              by intro a b; simp [ne_comm]⟩ = true).card := by
        simpa [hHm, strictSuffixVerts_eq] using h1_cross
      have hioc_step : iocCountBefore G H (m + 1) =
          iocCountBefore G H m + if IsIOCTree G H m hm_H then 1 else 0 := by
        rw [iocCountBefore_eq_card_filter, iocCountBefore_eq_card_filter]
        let mFin : Fin H.length := ⟨m, hm_H⟩
        have hnotm : mFin ∉ Finset.univ.filter fun k : Fin H.length =>
            k.val < m ∧ IsIOCTree G H k.val k.isLt := by simp [mFin]
        by_cases hioc_m : IsIOCTree G H m hm_H
        · have hf : (Finset.univ.filter fun k : Fin H.length =>
              k.val < m + 1 ∧ IsIOCTree G H k.val k.isLt) =
            insert mFin (Finset.univ.filter fun k : Fin H.length =>
              k.val < m ∧ IsIOCTree G H k.val k.isLt) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mFin,
              Fin.ext_iff]
            constructor
            · rintro ⟨hk1, hki⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk1 with hlt | heq
              · exact Or.inr ⟨hlt, hki⟩
              · exact Or.inl heq
            · rintro (hk_eq | ⟨hlt, hki⟩)
              · exact ⟨by omega, by simpa [hk_eq] using hioc_m⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hki⟩
          rw [hf, Finset.card_insert_of_notMem hnotm]
          simp [hioc_m]
        · have hf : (Finset.univ.filter fun k : Fin H.length =>
              k.val < m + 1 ∧ IsIOCTree G H k.val k.isLt) =
            (Finset.univ.filter fun k : Fin H.length =>
              k.val < m ∧ IsIOCTree G H k.val k.isLt) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hk1, hki⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk1 with hlt | hEq
              · exact ⟨hlt, hki⟩
              · exfalso; exact hioc_m (by simpa [hEq] using hki)
            · rintro ⟨hlt, hki⟩; exact ⟨Nat.lt_succ_of_lt hlt, hki⟩
          rw [hf]
          simp [hioc_m]
      have hih_m := ih_lt hm_H
      dsimp only
      rw [hfold_ret, hfold_time]
      refine ⟨fun v hv => ?_, fun hm1_lt => ?_, fun hm1_eq => ?_, ?_⟩
      · have hv_m : v ∈ suffixVerts H m := by
          rw [hsuff_u]; exact Finset.mem_union_right _ hv
        have hv_not : v ∉ (comps[m]'hm_lt).verts.toFinset := by
          rw [← hHm]; exact Finset.disjoint_right.mp hdisj_u hv
        exact (ih_pres v hv_m).trans (h1_out v hv_not).2
      · have he_m := hedge_init_m hm1_lt
        omega
      · have he_m := hedge_all_m
        have hsemp : suffixVerts H (m + 1) = ∅ := suffixVerts_of_length_le (by omega)
        have hcard_emp : (suffixVerts H (m + 1)).card = 0 := by rw [hsemp]; simp
        have hedge_emp : (G.induce (suffixVerts H (m + 1) : Set (Fin n))).edgeFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e _
          refine Sym2.ind (fun a _ => ?_) e
          exact Finset.notMem_empty a.1 (hsemp ▸ Finset.mem_coe.mp a.2)
        have hcut_emp : cutSizeBool (G.induce (suffixVerts H (m + 1) : Set (Fin n)))
            (fun z => col[z.1]) = 0 := by
          have h1 := cutSizeBool_le_maxCut (G.induce (suffixVerts H (m + 1) : Set (Fin n)))
            (fun z => col[z.1])
          have h2 := maxCut_le_card_edgeFinset (G.induce (suffixVerts H (m + 1) : Set (Fin n)))
          omega
        have hioc_eq : iocCountBefore G H m = iocCount G H := by
          have hioc_last : ¬ IsIOCTree G H m hm_H := fun h => by
            have := (isIOCTree_iff.mp h).1; omega
          have h1 := iocCountBefore_eq_iocCount_of_length_le G H (i := m + 1) (by omega)
          simp only [hioc_step, hioc_last, ↓reduceIte, add_zero] at h1
          exact h1
        omega
      · have hsum_deg :
            (∑ j ∈ Finset.range (m + 1),
              ∑ u ∈ (comps.take (m + 1))[j]?.elim ∅ (·.verts.toFinset), (A.adj[u]).length) =
            (∑ j ∈ Finset.range m,
              ∑ u ∈ (comps.take m)[j]?.elim ∅ (·.verts.toFinset), (A.adj[u]).length) +
            (∑ u ∈ (comps[m]'hm_lt).verts.toFinset, (A.adj[u]).length) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j < m := Finset.mem_range.mp hj
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hjm]
          · rw [List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem hm_lt]
            rfl
        have hsum_len :
            (∑ j ∈ Finset.range (m + 1),
              ((comps.take (m + 1))[j]?.elim 0 (·.verts.length))) =
            (∑ j ∈ Finset.range m,
              ((comps.take m)[j]?.elim 0 (·.verts.length))) +
            (comps[m]'hm_lt).verts.length := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j < m := Finset.mem_range.mp hj
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hjm]
          · rw [List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem hm_lt]
            rfl
        rw [hsum_deg, hsum_len]
        omega
  have hsum_all_verts : (comps.map fun c => c.verts.length).sum = n := by
    have hcard_bi : (Finset.univ.biUnion fun j : Fin H.length => H[j]).card = n := by
      have huniv : (Finset.univ.biUnion fun j : Fin H.length => H[j]) = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        obtain ⟨S, hS, hvS⟩ := htbd.cover v
        rw [List.mem_iff_getElem] at hS
        obtain ⟨j, hj, rfl⟩ := hS
        exact ⟨⟨j, hj⟩, hvS⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin H.length)) : Set (Fin H.length))
        fun j => H[j] :=
      fun a _ b _ hab => htbd.disjoint_getElem a.isLt b.isLt (fun h => hab (Fin.ext h))
    rw [Finset.card_biUnion hpw] at hcard_bi
    have hmap : (comps.map fun c => c.verts.length).sum = ∑ j : Fin H.length, (H[j]).card := by
      rw [list_map_sum_eq_range_sum]
      refine Finset.sum_bij (fun (j : ℕ) hj => (⟨j, by
          have := Finset.mem_range.mp hj; omega⟩ : Fin H.length))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.mk.inj h)
        (fun j _ => ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩) (fun j hj => ?_)
      have hjlt : j < comps.length := Finset.mem_range.mp hj
      rw [List.getElem?_eq_getElem hjlt]
      dsimp only [Option.elim]
      change (comps[j]'hjlt).verts.length = (H[j]'(by omega)).card
      rw [hget_H j (by omega), List.toFinset_card_of_nodup (hnd _ (List.getElem_mem hjlt)).1]
    omega
  have hcomps_len_le : comps.length ≤ n := by
    have h1 : comps.length ≤ (comps.map fun c => c.verts.length).sum := by
      have : ∀ L : List (TBDComp n), (∀ c ∈ L, c.verts ≠ []) →
          L.length ≤ (L.map fun c => c.verts.length).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons c cs ih =>
          intro hne
          have hpos : 1 ≤ c.verts.length :=
            List.length_pos_of_ne_nil (hne c List.mem_cons_self)
          have hih := ih (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      exact this comps fun c hc => (hnd c hc).2
    omega
  have hsum_deg_le :
      (∑ j ∈ Finset.range i, ∑ u ∈ (comps.take i)[j]?.elim ∅ (·.verts.toFinset),
        (A.adj[u]).length) ≤ adjListSize A.adj := by
    have hdisj_r : Set.PairwiseDisjoint (Finset.range i : Set ℕ)
        fun j => (comps.take i)[j]?.elim ∅ (·.verts.toFinset) := by
      intro a ha b hb hab
      have hai : a < i := Finset.mem_range.mp ha
      have hbi : b < i := Finset.mem_range.mp hb
      change Disjoint ((comps.take i)[a]?.elim ∅ (·.verts.toFinset))
        ((comps.take i)[b]?.elim ∅ (·.verts.toFinset))
      rw [List.getElem?_take_of_lt hai, List.getElem?_eq_getElem (by omega),
        List.getElem?_take_of_lt hbi, List.getElem?_eq_getElem (by omega)]
      dsimp only [Option.elim]
      have hd := htbd.disjoint_getElem (i := a) (j := b) (by omega) (by omega) hab
      simpa [hget_H] using hd
    rw [← Finset.sum_biUnion hdisj_r]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum_len_le :
      (∑ j ∈ Finset.range i, ((comps.take i)[j]?.elim 0 (·.verts.length))) ≤ n := by
    have hle : (∑ j ∈ Finset.range i, ((comps.take i)[j]?.elim 0 (·.verts.length))) ≤
        (∑ j ∈ Finset.range comps.length, ((comps[j]?).elim 0 (·.verts.length))) := by
      calc (∑ j ∈ Finset.range i, ((comps.take i)[j]?.elim 0 (·.verts.length)))
          = ∑ j ∈ Finset.range i, ((comps[j]?).elim 0 (·.verts.length)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [List.getElem?_take_of_lt (Finset.mem_range.mp hj)]
        _ ≤ ∑ j ∈ Finset.range comps.length, ((comps[j]?).elim 0 (·.verts.length)) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    have heq := (list_map_sum_eq_range_sum comps (fun c => c.verts.length)).symm
    omega
  obtain ⟨hpres, hlt_bd, heq_bd, hloop_t⟩ := hloop i hi (vinit n false).ret initCol
    (fun _ _ v _ => by change (Vector.replicate n false)[v.val] = false; simp)
  have hret_ext : (extendFromSuffixCut A.adj comps i initCol).ret =
      (listFoldM ((comps.take i).zipIdx).reverse
        ((vinit n false).ret, initCol) foldStep).ret.2 := by
    simp [extendFromSuffixCut, compId, foldStep]
  have htime_ext : (extendFromSuffixCut A.adj comps i initCol).time ≤
      8 * adjListSize A.adj + 29 * n + 6 := by
    have ht_eq : (extendFromSuffixCut A.adj comps i initCol).time =
        (buildCompId comps).time + (vinit n false).time +
        (listFoldM ((comps.take i).zipIdx).reverse
          ((vinit n false).ret, initCol) foldStep).time := by
      simp only [extendFromSuffixCut, foldStep, compId, TimeM.time_bind, TimeM.time_pure]; omega
    have hcid_t := buildCompId_time_le comps
    have hvis0_t : (vinit n false).time = n + 1 := rfl
    omega
  dsimp only
  rw [hret_ext]
  exact ⟨hpres, hlt_bd, heq_bd, htime_ext⟩

end CutAccounting

section MainResults

/-- Sharp integer cut lower bound and `O(n + m)` time complexity for `maxCutThm1`. -/
theorem maxCutThm1_cut_bound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) :
    let comps := (buildTBD A.adj).ret
    let H := tbdFinsets comps
    let col := (maxCutThm1 A.adj).ret
    G.edgeFinset.card + n ≤ 2 * cutSizeBool G (fun v => col[v]) + iocCount G H + 1 ∧
    maxCut G + iocCount G H ≤ G.edgeFinset.card ∧
    (maxCutThm1 A.adj).time ≤ 25 * adjListSize A.adj + 115 * n + 42 := by
  obtain ⟨htbd, hnd, _, _, htbd_t⟩ := buildTBD_spec A hconn
  set comps := (buildTBD A.adj).ret
  set H := tbdFinsets comps
  obtain ⟨_, _, heq_bd, hext_t⟩ := extendFromSuffixCut_spec A comps comps.length le_rfl
    (vinit n false).ret htbd hnd
  have hret : (maxCutThm1 A.adj).ret =
      (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).ret := by
    simp [maxCutThm1, comps]
  have htime : (maxCutThm1 A.adj).time ≤ 25 * adjListSize A.adj + 115 * n + 42 := by
    have ht_eq : (maxCutThm1 A.adj).time =
        (buildTBD A.adj).time + (vinit n false).time +
        (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).time := by
      simp only [maxCutThm1, comps, TimeM.time_bind]; omega
    have hinit_t : (vinit n false).time = n + 1 := rfl
    omega
  dsimp only
  rw [hret]
  exact ⟨heq_bd (tbdFinsets_length comps).symm, htbd.maxCut_add_iocCount_le, htime⟩

/-- **Theorem 1** (`thm1`, Section 4 of `arXiv:2202.13727`): for any connected graph `G` on `Fin n`
with `m ≥ 1` edges given as an adjacency list `A`, `maxCutThm1` runs in `O(m)` time (explicitly at
most `322 * m` unit-cost ticks) and returns a cut of size at least
`(1/2 + (n - 1) / (2m)) * mc(G)`. -/
theorem theorem_1_approx {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card) :
    let col := (maxCutThm1 A.adj).ret
    ((1 : ℝ) / 2 + ((n : ℝ) - 1) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm1 A.adj).time ≤ 322 * G.edgeFinset.card := by
  obtain ⟨hcut_nat, hmc_nat, htime⟩ := maxCutThm1_cut_bound A hconn
  set col := (maxCutThm1 A.adj).ret
  set x := iocCount G (tbdFinsets (buildTBD A.adj).ret)
  have hn_pos : 1 ≤ n := by
    obtain ⟨v⟩ := hconn.nonempty
    exact Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 v
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card := A.adjListSize_eq_two_mul_card_edgeFinset
  have htime_m : (maxCutThm1 A.adj).time ≤ 322 * G.edgeFinset.card := by omega
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast (by omega : 0 < _)
  have hcut_r : (G.edgeFinset.card : ℝ) + (n : ℝ) ≤
      2 * (cutSizeBool G (fun v => col[v]) : ℝ) + (x : ℝ) + 1 := by exact_mod_cast hcut_nat
  have hmc_r : (maxCut G : ℝ) + (x : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hmc_nat
  have hn1_r : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  have hx_r : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hcross : ((G.edgeFinset.card : ℝ) + (n : ℝ) - 1) * (maxCut G : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) * (cutSizeBool G (fun v => col[v]) : ℝ) := by
    nlinarith
  have happrox : ((1 : ℝ) / 2 + ((n : ℝ) - 1) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) := by
    have hne : (G.edgeFinset.card : ℝ) ≠ 0 := ne_of_gt hm_pos
    rw [show ((1 : ℝ) / 2 + ((n : ℝ) - 1) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) =
        ((G.edgeFinset.card : ℝ) + (n : ℝ) - 1) * (maxCut G : ℝ) /
          (2 * (G.edgeFinset.card : ℝ)) by field_simp; ring]
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨happrox, htime_m⟩

private theorem approx_ratio_of_cut_and_mc_le {n m cut mc L : ℕ} (hm : 1 ≤ m)
    (hcut_L : m + n ≤ 2 * cut + L) (hmc_L : mc + L ≤ m) :
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcut_r : (m : ℝ) + (n : ℝ) ≤ 2 * (cut : ℝ) + (L : ℝ) := by exact_mod_cast hcut_L
  have hmc_r : (mc : ℝ) + (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmc_L
  have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL_r : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hcross : ((m : ℝ) + (n : ℝ)) * (mc : ℝ) ≤ 2 * (m : ℝ) * (cut : ℝ) := by nlinarith
  have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  rw [show ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) =
      ((m : ℝ) + (n : ℝ)) * (mc : ℝ) / (2 * (m : ℝ)) by field_simp]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Lemma 2** (`lem2`, Section 4 of `arXiv:2202.13727`): given a tree-bipartite decomposition
`comps` of a connected graph `G` with `m ≥ 1` edges, a suffix index `i < comps.length` such that
`H' = G[H_{≥ i}]` contains an even cycle, and a maximum cut `initCol` of `H'`, `extendFromSuffixCut`
runs in `O(m)` time (at most `80 * m` ticks) and returns a cut of size at least
`(1/2 + n / (2m)) * mc(G)`. -/
theorem lemma_2_even_cycle_suffix {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (i : ℕ) (hi : i < comps.length)
    (heven : HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) i : Set (Fin n))))
    (initCol : Vector Bool n)
    (hinit_max : cutSizeBool (G.induce (suffixVerts (tbdFinsets comps) i : Set (Fin n)))
      (fun z => initCol[z.1]) =
      maxCut (G.induce (suffixVerts (tbdFinsets comps) i : Set (Fin n)))) :
    let col := (extendFromSuffixCut A.adj comps i initCol).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (extendFromSuffixCut A.adj comps i initCol).time ≤ 80 * G.edgeFinset.card := by
  set H := tbdFinsets comps
  have hi_H : i < H.length := by rw [tbdFinsets_length]; exact hi
  obtain ⟨_, hlt_bd, _, htime⟩ :=
    extendFromSuffixCut_spec A comps i (Nat.le_of_lt hi) initCol htbd hnd
  have hcut_nat := hlt_bd hi_H
  rw [hinit_max] at hcut_nat
  have hsuff_conn := htbd.connected_suffix i hi_H
  have hn'_le_mc : (suffixVerts H i).card ≤
      maxCut (G.induce (suffixVerts H i : Set (Fin n))) := by
    simpa using card_le_maxCut_of_connected_hasEvenCycle hsuff_conn heven
  have hmc_le_m' : maxCut (G.induce (suffixVerts H i : Set (Fin n))) ≤
      (G.induce (suffixVerts H i : Set (Fin n))).edgeFinset.card :=
    maxCut_le_card_edgeFinset _
  have hmc_G := htbd.maxCut_add_iocCountBefore_add_suffix_uncut_le i
  set col := (extendFromSuffixCut A.adj comps i initCol).ret
  set L := iocCountBefore G H i +
    ((G.induce (suffixVerts H i : Set (Fin n))).edgeFinset.card -
      maxCut (G.induce (suffixVerts H i : Set (Fin n))))
  have hcut_L : G.edgeFinset.card + n ≤ 2 * cutSizeBool G (fun v => col[v]) + L := by
    dsimp only [H, col, L] at hcut_nat hn'_le_mc hmc_le_m' ⊢
    omega
  have hmc_L : maxCut G + L ≤ G.edgeFinset.card := by
    dsimp only [H, L] at hmc_G ⊢
    omega
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card := A.adjListSize_eq_two_mul_card_edgeFinset
  exact ⟨approx_ratio_of_cut_and_mc_le hm hcut_L hmc_L, by omega⟩

/-- **Lemma 3** (`lem3`, Section 4 of `arXiv:2202.13727`): given a connected graph `G` with `m ≥ 1`
edges and a tree-bipartite decomposition `H` (specifically `H = tbdFinsets (buildTBD A.adj).ret`)
having a suffix `H_{≥ i}` with `mc(G[H_{≥ i}]) < |E(G[H_{≥ i}])| - y` (where `y` is the number of
IOC trees in `H_i, ..., H_{t-1}`), `maxCutThm1` runs in `O(m)` time (at most `322 * m` ticks) and
returns a cut of size at least `(1/2 + n / (2m)) * mc(G)`. -/
theorem lemma_3_strict_suffix_bound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (i : ℕ)
    (hstrict : maxCut (G.induce (suffixVerts (tbdFinsets (buildTBD A.adj).ret) i : Set (Fin n))) +
        iocCountFrom G (tbdFinsets (buildTBD A.adj).ret) i <
      (G.induce (suffixVerts (tbdFinsets (buildTBD A.adj).ret) i : Set (Fin n))).edgeFinset.card) :
    let col := (maxCutThm1 A.adj).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm1 A.adj).time ≤ 322 * G.edgeFinset.card := by
  obtain ⟨htbd, _, _, _, _⟩ := buildTBD_spec A hconn
  obtain ⟨hcut_nat, _, htime⟩ := maxCutThm1_cut_bound A hconn
  set comps := (buildTBD A.adj).ret
  set H := tbdFinsets comps
  set col := (maxCutThm1 A.adj).ret
  set L := iocCount G H + 1
  have hmc_L : maxCut G + L ≤ G.edgeFinset.card :=
    htbd.maxCut_add_iocCount_add_one_le i hstrict
  have hcut_L : G.edgeFinset.card + n ≤ 2 * cutSizeBool G (fun v => col[v]) + L := by omega
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card := A.adjListSize_eq_two_mul_card_edgeFinset
  exact ⟨approx_ratio_of_cut_and_mc_le hm hcut_L hmc_L, by omega⟩

/-- General version of **Lemma 3** (`lem3`) parameterized by an arbitrary tree-bipartite
decomposition `comps`: running `extendFromSuffixCut` on `comps` from `i = comps.length` runs in
`O(m)` time (at most `83 * m` ticks) and achieves ratio `1/2 + n / (2m)` whenever
`mc(G[H_{≥ i}]) < |E(G[H_{≥ i}])| - y`. -/
theorem lemma_3_strict_suffix_bound_of_tbd {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (i : ℕ)
    (hstrict : maxCut (G.induce (suffixVerts (tbdFinsets comps) i : Set (Fin n))) +
        iocCountFrom G (tbdFinsets comps) i <
      (G.induce (suffixVerts (tbdFinsets comps) i : Set (Fin n))).edgeFinset.card) :
    let run := do
      let initCol ← vinit n false
      extendFromSuffixCut A.adj comps comps.length initCol
    let col := run.ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    run.time ≤ 83 * G.edgeFinset.card := by
  set H := tbdFinsets comps
  obtain ⟨_, _, heq_bd, htime⟩ :=
    extendFromSuffixCut_spec A comps comps.length le_rfl (vinit n false).ret htbd hnd
  set L := iocCount G H + 1
  have hmc_L : maxCut G + L ≤ G.edgeFinset.card :=
    htbd.maxCut_add_iocCount_add_one_le i hstrict
  have hcut_L : G.edgeFinset.card + n ≤
      2 * cutSizeBool G (fun v =>
        (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).ret[v]) + L := by
    have := heq_bd (tbdFinsets_length comps).symm
    omega
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card := A.adjListSize_eq_two_mul_card_edgeFinset
  have htime_m : (do
      let initCol ← vinit n false
      extendFromSuffixCut A.adj comps comps.length initCol).time ≤ 83 * G.edgeFinset.card := by
    have ht_eq : (do
        let initCol ← vinit n false
        extendFromSuffixCut A.adj comps comps.length initCol).time =
        (vinit n false).time +
          (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).time := rfl
    have hinit_t : (vinit n false).time = n + 1 := rfl
    omega
  have happrox := approx_ratio_of_cut_and_mc_le hm hcut_L hmc_L
  exact ⟨by simpa using happrox, htime_m⟩

end MainResults

end Papers.arxiv_2202_13727
