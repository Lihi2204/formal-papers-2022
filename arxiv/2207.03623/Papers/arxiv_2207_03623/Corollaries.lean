module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.MultipartiteTrails
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Closed $H$-Trail Partitions, Complete Multipartite Transitions, and Kotzig's Theorem

This module formalizes under standard Lean axioms the equivalence between dynamic `H`-trails and
ordinary `H`-trails on simple graphs, Corollary 1 characterizing partitions of `E(G)` into closed
`H`-trails via perfect matchings in every vertex transition graph `G_x`, the Galeana-Sánchez et al.
criterion for closed Euler `H`-trails under complete `k_u`-partite vertex transition graphs, and
Kotzig's theorem characterizing properly colored closed Eulerian trails via monochromatic incident
edge degrees.

## Main declarations

* `DynamicHWalk.ofHTrail`, `DynamicHWalk.blocks_length_one_of_noParallel`,
  `DynamicHWalk.blocks_length_one_of_simple`, `DynamicHWalk.toHTrail_of_simple`,
  `DynamicHWalk.closed_conditionA_of_simple`, `hasClosedEulerDynamicHTrail_iff_of_simple`:
  correspondence between dynamic `H`-trails and `H`-trails when `G` has no parallel edges.
* `forall_transitionGraph_perfectMatching_iff_partition_closedHTrails`: every `G_x` (`x ∈ V(G)`)
  admits a perfect matching if and only if `E(G)` partitions into closed `H`-trails.
* `exists_closedEulerHTrail_iff_of_completeKPartite`,
  `exists_closedEulerHTrail_iff_of_isSpanningEulerian`: degree-balance characterization of closed
  Euler `H`-trails when every vertex transition graph `G_u` is complete `k_u`-partite.
* `colorDegree`, `kotzig_transitionGraph_perfectMatching_iff`,
  `kotzig_closedProperlyColoredEulerTrail_iff`,
  `kotzig_closedProperlyColoredEulerTrail_iff_of_isSpanningEulerian`,
  `kotzig_closedProperlyColoredEulerTrail_iff_fintype`: Kotzig's characterization of properly
  colored closed Eulerian trails.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`):

* Section 1 (line 91): `DynamicHWalk.ofHTrail`, `DynamicHWalk.blocks_length_one_of_noParallel`,
  `DynamicHWalk.blocks_length_one_of_simple`, `DynamicHWalk.toHTrail_of_simple`,
  `DynamicHWalk.closed_conditionA_of_simple`, `hasClosedEulerDynamicHTrail_iff_of_simple`.
* Section 3,  (lines 890–907):
  `forall_transitionGraph_perfectMatching_iff_partition_closedHTrails`.
* Section 1,  (lines 83–85) and Section 3 Corollary (lines 944–946):
  `exists_closedEulerHTrail_iff_of_completeKPartite`,
  `exists_closedEulerHTrail_iff_of_isSpanningEulerian`.
* Section 1,  (lines 69–71) and Section 3 Corollary (lines 911–942):
  `colorDegree`, `kotzig_transitionGraph_perfectMatching_iff`,
  `kotzig_closedProperlyColoredEulerTrail_iff`,
  `kotzig_closedProperlyColoredEulerTrail_iff_of_isSpanningEulerian`,
  `kotzig_closedProperlyColoredEulerTrail_iff_fintype`.

## Formalization Notes

In Section 1 ( lines 69--71,  lines 83--85) and
Section 3 (`main.tex` lines 911--946, `arXiv:2207.03623v2`), both statements omit `E(G).Nonempty`
(and  writes `k_u ∈ ℕ`, permitting `k_u = 0` when `0 ∈ ℕ`). On `K₁`
(`k1Graph` in `Counterexamples.lean`, `k1Graph_completeZeroPartite_without_closedEulerHTrail` and
`k1Graph_colorDegree_le_without_closedProperlyColoredEulerTrail`), `K₁` is Eulerian via the nil
walk and satisfies the part-size / color-degree inequalities vacuously (`0 ≤ 0`), yet has no
nonempty closed `H`-trail or nonempty properly colored closed trail. Adding `(hE : E(G).Nonempty)`
restores both characterizations.
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph Sym2

variable {α β γ δ : Type*}

/-! ### 1. Dynamic `H`-Trails and `H`-Trails on Simple Graphs -/

section SimpleGraphs

namespace DynamicHWalk

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Converting a nonempty `H`-walk `p` via `ofWalk` yields a dynamic `H`-trail iff `p` is a
trail. -/
theorem ofWalk_isTrail_iff {u v : α} (p : G.Walk u v) (hne : p.edges ≠ []) (hp : IsHWalk G H c p) :
    (DynamicHWalk.ofWalk p hne hp).IsTrail ↔ p.IsTrail := by
  rw [DynamicHWalk.isTrail_def, Walk.isTrail_def, DynamicHWalk.ofWalk_edges]

/-- Every nonempty `H`-trail in `G` converts directly into a dynamic `H`-walk in `G`. -/
def ofHTrail {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    DynamicHWalk G H c :=
  DynamicHWalk.ofWalk p (mt Walk.edges_eq_nil.mp hne) hp.2

/-- Unfolding characterization of `DynamicHWalk.ofHTrail`. -/
theorem ofHTrail_def {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    DynamicHWalk.ofHTrail p hne hp = DynamicHWalk.ofWalk p (mt Walk.edges_eq_nil.mp hne) hp.2 := by
  rfl

/-- Edge list of `DynamicHWalk.ofHTrail`. -/
@[simp] theorem ofHTrail_edges {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    (DynamicHWalk.ofHTrail p hne hp).edges = p.edges := by
  exact DynamicHWalk.ofWalk_edges p (mt Walk.edges_eq_nil.mp hne) hp.2

/-- Initial vertex of `DynamicHWalk.ofHTrail`. -/
@[simp] theorem ofHTrail_fst {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    (DynamicHWalk.ofHTrail p hne hp).fst = u := by
  exact DynamicHWalk.ofWalk_fst p (mt Walk.edges_eq_nil.mp hne) hp.2

/-- Terminal vertex of `DynamicHWalk.ofHTrail`. -/
@[simp] theorem ofHTrail_snd {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    (DynamicHWalk.ofHTrail p hne hp).snd = v := by
  exact DynamicHWalk.ofWalk_snd p (mt Walk.edges_eq_nil.mp hne) hp.2

/-- Every nonempty `H`-trail in `G` yields a dynamic `H`-trail in `G`. -/
theorem ofHTrail_isTrail {u v : α} (p : G.Walk u v) (hne : ¬ p.Nil) (hp : IsHTrail G H c p) :
    (DynamicHWalk.ofHTrail p hne hp).IsTrail := by
  exact (DynamicHWalk.ofWalk_isTrail_iff p (mt Walk.edges_eq_nil.mp hne) hp.2).mpr hp.1

private theorem nodup_sublist_of_mem_blocks (W : DynamicHWalk G H c) (hW : W.IsTrail)
    {b : ParallelBlock G} (hb : b ∈ W.blocks) : b.edges.Nodup := by
  obtain ⟨l₁, l₂, hbl⟩ := List.append_of_mem hb
  have hed : W.edges = l₁.flatMap (·.edges) ++ b.edges ++ l₂.flatMap (·.edges) := by
    simp [DynamicHWalk.edges_def, hbl, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hnd : (l₁.flatMap (·.edges) ++ b.edges ++ l₂.flatMap (·.edges)).Nodup :=
    hed ▸ (DynamicHWalk.isTrail_def W).mp hW
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- If `G` has no distinct parallel edges, every block of a dynamic `H`-trail has length `1`. -/
theorem blocks_length_one_of_noParallel (hnoPar : ∀ ⦃e f : β⦄, Parallel G e f → e = f)
    (W : DynamicHWalk G H c) (hW : W.IsTrail) :
    ∀ b ∈ W.blocks, b.edges.length = 1 := by
  intro b hb
  have hnd := nodup_sublist_of_mem_blocks W hW hb
  rcases hbed : b.edges with _ | ⟨e, _ | ⟨f, _⟩⟩
  · exact (b.edges_ne_nil hbed).elim
  · rfl
  · have hef : e = f := hnoPar (b.parallel_of_mem (by simp [hbed]) (by simp [hbed]))
    rw [hbed, List.nodup_cons] at hnd
    exact (hnd.1 (hef ▸ List.mem_cons_self)).elim

/-- In a simple graph `G`, every parallel block of a dynamic `H`-trail has length `1`. -/
theorem blocks_length_one_of_simple [G.Simple] (W : DynamicHWalk G H c) (hW : W.IsTrail) :
    ∀ b ∈ W.blocks, b.edges.length = 1 := by
  exact W.blocks_length_one_of_noParallel (fun _ _ ⟨_, _, he, hf⟩ ↦ he.eq hf) hW

/-- In a simple graph `G`, every dynamic `H`-trail converts via `toWalk` into an `H`-trail. -/
theorem toHTrail_of_simple [G.Simple] (W : DynamicHWalk G H c) (hW : W.IsTrail) :
    IsHTrail G H c (W.toWalk (W.blocks_length_one_of_simple hW)) := by
  rw [isHTrail_def, Walk.isTrail_def, W.toWalk_edges]
  exact ⟨(DynamicHWalk.isTrail_def W).mp hW, W.toWalk_isHWalk _⟩

/-- In a simple graph `G`, every closed dynamic `H`-trail closes via condition (a) (`W.fst = W.snd`
with `H`-adjacent boundary edge colors). -/
theorem closed_conditionA_of_simple [G.Simple] (W : DynamicHWalk G H c) (hW : W.IsTrail)
    (hcl : W.IsClosed) :
    W.fst = W.snd ∧ ∀ (h₁ : W.lastEdge ∈ E(G)) (h₂ : W.firstEdge ∈ E(G)),
      H.Adj (c ⟨W.lastEdge, h₁⟩).1 (c ⟨W.firstEdge, h₂⟩).1 := by
  obtain ⟨h2, hcond | ⟨_, _, _, hl, hf⟩⟩ := (DynamicHWalk.isClosed_def W).mp hcl
  · exact hcond
  · exfalso
    have heq : W.lastEdge = W.firstEdge := hl.eq hf
    rw [W.firstEdge_eq_head_edges, W.lastEdge_eq_getLast_edges,
      List.head_eq_getElem_zero, List.getLast_eq_getElem] at heq
    have hinj := List.nodup_iff_injective_getElem.mp ((DynamicHWalk.isTrail_def W).mp hW)
    have hidx := congrArg Fin.val (hinj (a₁ := ⟨W.edges.length - 1, by omega⟩)
      (a₂ := ⟨0, by omega⟩) heq)
    dsimp at hidx; omega

end DynamicHWalk

/-- On a simple graph `G`, admitting a closed Euler dynamic `H`-trail is equivalent to admitting a
closed Euler `H`-trail. -/
theorem hasClosedEulerDynamicHTrail_iff_of_simple
    {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)} [G.Simple] :
    HasClosedEulerDynamicHTrail G H c ↔
      ∃ u ∈ V(G), ∃ p : G.Walk u u, IsClosedEulerHTrail G H c p := by
  rw [hasClosedEulerDynamicHTrail_def, DynamicHWalk.exists_isClosedEulerHTrail_iff]
  refine ⟨fun ⟨W, heu, hcl⟩ ↦ ?_, fun ⟨W, heu, hcl, _⟩ ↦ ⟨W, heu, hcl⟩⟩
  have htr : W.IsTrail := ((DynamicHWalk.isEuler_def W).mp heu).1
  obtain ⟨hfst, hadj⟩ := W.closed_conditionA_of_simple htr hcl
  exact ⟨W, heu, hcl, hfst, hadj, W.blocks_length_one_of_simple htr⟩

end SimpleGraphs

/-! ### 2. Corollary 1: Vertex Transition Perfect Matchings and Closed `H`-Trail Partitions -/

section Corollary1

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

private theorem list_getLast_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private theorem list_head_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private theorem list_getElem_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) : l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

private theorem consec_darts_adj_of_nonMJ [G.Loopless] (U : DynamicHWalk G H c)
    (htr : U.IsTrail) (hcl : U.IsClosed) {M : (L2H G H c).Subgraph}
    (hnonMJ : ∀ e, e ∈ (trailToCycle U htr hcl).edgeSet →
      e ∉ (jointMatching G H c).edgeSet → e ∈ M.edgeSet)
    {t : ℕ} (ht : t < U.darts.length) {d₁ d₂ : α × α × β}
    (hd₁ : U.darts[t]'ht = d₁)
    (hd₂ : U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = d₂)
    (h1 : G.Inc d₁.2.2 d₁.2.1) (h2 : G.Inc d₂.2.2 d₂.1) :
    M.Adj ⟨d₁.2.1, d₁.2.2, h1⟩ ⟨d₂.1, d₂.2.2, h2⟩ := by
  let D := toDartSeq U htr hcl
  have hD : D.darts = U.darts := toDartSeq_darts U htr hcl
  have htD : t < D.darts.length := hD.symm ▸ ht
  have hmD : (t + 1) % D.darts.length < D.darts.length := Nat.mod_lt _ (Nat.zero_lt_of_lt htD)
  obtain ⟨hed_eq, hnotMJ⟩ := dartSeqToCycle_edges_odd D htD
  have htr_edges : (trailToCycle U htr hcl).edges = (dartSeqToCycle D).edges := by
    rw [trailToCycle_eq_copy, SimpleGraph.Walk.edges_copy]
  have hmem_edge : (dartSeqToCycle D).edges[2 * t + 1]'(by simp [dartSeqToCycle_length]; omega) ∈
      (trailToCycle U htr hcl).edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet, htr_edges]; exact List.getElem_mem _
  rw [hed_eq] at hmem_edge hnotMJ
  have hdt1 : D.darts[t]'htD = d₁ := (list_getElem_congr hD rfl htD ht).trans hd₁
  have hdt2 : D.darts[(t + 1) % D.darts.length]'hmD = d₂ :=
    (list_getElem_congr hD (by rw [hD]) hmD (Nat.mod_lt _ (Nat.zero_lt_of_lt ht))).trans hd₂
  have hu : (⟨D.darts[t].2.1, D.darts[t].2.2,
      (D.valid.2.2.1 _ (List.getElem_mem htD)).inc_right⟩ : L2Vert G) = ⟨d₁.2.1, d₁.2.2, h1⟩ :=
    L2Vert.ext (congrArg (fun d ↦ d.2.1) hdt1) (congrArg (fun d ↦ d.2.2) hdt1)
  have hv : (⟨(D.darts[(t + 1) % D.darts.length]'hmD).1,
      (D.darts[(t + 1) % D.darts.length]'hmD).2.2,
      (D.valid.2.2.1 _ (List.getElem_mem hmD)).inc_left⟩ : L2Vert G) = ⟨d₂.1, d₂.2.2, h2⟩ :=
    L2Vert.ext (congrArg Prod.fst hdt2) (congrArg (fun d ↦ d.2.2) hdt2)
  rw [← hu, ← hv]; exact hnonMJ _ hmem_edge hnotMJ

private theorem internal_pair_darts (U : DynamicHWalk G H c) {r : ℕ}
    (hr : r < U.blocks.length) (hgt : 1 < U.blocks[r].edges.length) :
    ∃ (t : ℕ) (ht : t < U.darts.length),
      U.darts[t]'ht = (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].edges[0]'(by omega)) ∧
      U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].edges[1]'hgt) := by
  let A := (U.blocks.take r).flatMap ParallelBlock.darts
  let B := U.blocks[r].darts
  let C := (U.blocks.drop (r + 1)).flatMap ParallelBlock.darts
  have hsplit : U.blocks = U.blocks.take r ++ U.blocks[r] :: U.blocks.drop (r + 1) := by
    conv_lhs => rw [← List.take_append_drop r U.blocks]
    rw [List.drop_eq_getElem_cons hr]
  have hU : U.darts = A ++ B ++ C := by
    rw [DynamicHWalk.darts_eq_flatMap_darts]; conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, A, B, C]
  have hBlen : 1 < B.length := by simpa [B, ParallelBlock.length_darts] using hgt
  have ht : A.length < U.darts.length := by rw [hU]; simp; omega
  have ht1 : A.length + 1 < U.darts.length := by rw [hU]; simp; omega
  refine ⟨A.length, ht, ?_, ?_⟩
  · have h1 : (A ++ B ++ C)[A.length]'(hU ▸ ht) = B[0]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (le_refl _)]; simp
    exact (list_getElem_congr hU rfl ht (hU ▸ ht)).trans
      (h1.trans (by simp [B, ParallelBlock.darts_def]))
  · have hmod : (A.length + 1) % U.darts.length = A.length + 1 := Nat.mod_eq_of_lt ht1
    have h2 : (A ++ B ++ C)[A.length + 1]'(hU ▸ ht1) = B[1]'hBlen := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]; simp
    exact (list_getElem_congr hU hmod (Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) (hU ▸ ht1)).trans
      (h2.trans (by simp [B, ParallelBlock.darts_def]))

private theorem wraparound_pair_darts (U : DynamicHWalk G H c) :
    ∃ (t : ℕ) (ht : t < U.darts.length),
      U.darts[t]'ht = (U.lastBlock.fst, U.snd, U.lastEdge) ∧
      U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.fst, U.headBlock.snd, U.firstEdge) := by
  have hpos : 0 < U.darts.length := List.length_pos_of_ne_nil U.darts_ne_nil
  have ht : U.darts.length - 1 < U.darts.length := Nat.sub_lt hpos zero_lt_one
  have hfm_ne : U.blocks.flatMap ParallelBlock.darts ≠ [] :=
    U.darts_eq_flatMap_darts ▸ U.darts_ne_nil
  refine ⟨U.darts.length - 1, ht, ?_, ?_⟩
  · rw [← List.getLast_eq_getElem U.darts_ne_nil]
    refine (list_getLast_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
    rw [DynamicHWalk.getLast_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
      fun b _ ↦ b.darts_ne_nil]
    simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map,
      DynamicHWalk.lastBlock_def, DynamicHWalk.snd_def, DynamicHWalk.lastEdge_def]
  · have hmod : (U.darts.length - 1 + 1) % U.darts.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hmod]; rw [← List.head_eq_getElem_zero U.darts_ne_nil]
    refine (list_head_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
    rw [DynamicHWalk.head_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
      fun b _ ↦ b.darts_ne_nil]
    simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map,
      DynamicHWalk.headBlock_def, DynamicHWalk.fst_def, DynamicHWalk.firstEdge_def]

private theorem darts_eq_map_blocks_of_length_one (U : DynamicHWalk G H c)
    (hlen : ∀ b ∈ U.blocks, b.edges.length = 1) :
    U.darts = U.blocks.map fun b ↦ (b.fst, b.snd, b.headEdge) := by
  rw [DynamicHWalk.darts_eq_flatMap_darts]; revert hlen
  induction U.blocks with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro hlen; obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (hlen b List.mem_cons_self)
    rw [List.flatMap_cons, List.map_cons, ih fun b' hb' ↦ hlen b' (List.mem_cons_of_mem _ hb')]
    simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, he]

private theorem consec_darts_fst_eq_of_length_one (U : DynamicHWalk G H c)
    (hlen : ∀ b ∈ U.blocks, b.edges.length = 1) (hfst : U.fst = U.snd)
    {t : ℕ} (ht : t < U.darts.length) :
    (U.darts[t]'ht).2.1 =
      (U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht))).1 := by
  have hd := darts_eq_map_blocks_of_length_one U hlen
  have hblen : U.darts.length = U.blocks.length := by rw [hd, List.length_map]
  have htb : t < U.blocks.length := hblen ▸ ht
  have hd1 : U.darts[t]'ht = (U.blocks[t].fst, U.blocks[t].snd, U.blocks[t].headEdge) := by
    rw [list_getElem_congr hd rfl ht (by rw [List.length_map]; exact htb), List.getElem_map]
  by_cases hlt : t + 1 < U.blocks.length
  · have hmod : (t + 1) % U.darts.length = t + 1 := by rw [hblen]; exact Nat.mod_eq_of_lt hlt
    have hd2 : U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.blocks[t + 1].fst, U.blocks[t + 1].snd, U.blocks[t + 1].headEdge) := by
      rw [list_getElem_congr hd hmod _ (by rw [List.length_map]; exact hlt), List.getElem_map]
    rw [hd1, hd2]; exact (List.isChain_iff_getElem.mp U.chain_adj t hlt).1
  · have hteq : t + 1 = U.blocks.length := by omega
    have hmod : (t + 1) % U.darts.length = 0 := by rw [hblen, hteq, Nat.mod_self]
    have h0 : 0 < U.blocks.length := by omega
    have hd2 : U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.blocks[0].fst, U.blocks[0].snd, U.blocks[0].headEdge) := by
      rw [list_getElem_congr hd hmod _ (by rw [List.length_map]; exact h0), List.getElem_map]
    have hlast : U.blocks[t] = U.lastBlock := by
      rw [DynamicHWalk.lastBlock_def, List.getLast_eq_getElem]; congr 1; omega
    have hhead : U.blocks[0] = U.headBlock := by
      rw [DynamicHWalk.headBlock_def, List.head_eq_getElem_zero]
    rw [hd1, hd2, hlast, hhead, ← DynamicHWalk.snd_def, ← DynamicHWalk.fst_def, hfst]

/-- **Corollary 1**: let `G` be a loopless `H`-colored multigraph with finitely
many edges. Then the vertex transition graph `G_x` admits a perfect matching for every `x ∈ V(G)`
if and only if `E(G)` can be partitioned into closed `H`-trails. -/
theorem forall_transitionGraph_perfectMatching_iff_partition_closedHTrails
    [Finite E(G)] [G.Loopless] :
    (∀ x ∈ V(G), ∃ M : (transitionGraph G H c x).Subgraph, M.IsPerfectMatching) ↔
      ∃ (k : ℕ) (u : Fin k → α) (p : ∀ i, G.Walk (u i) (u i)),
        (∀ i, u i ∈ V(G) ∧ IsClosedHTrail G H c (p i)) ∧
        Pairwise (fun i j ↦ List.Disjoint (p i).edges (p j).edges) ∧
        (∀ e ∈ E(G), ∃ i, e ∈ (p i).edges) := by
  classical
  constructor
  · intro hMx
    let Mx : ∀ x ∈ V(G), (transitionGraph G H c x).Subgraph := fun x hx ↦ (hMx x hx).choose
    have hMx_pm : ∀ x (hx : x ∈ V(G)), (Mx x hx).IsPerfectMatching :=
      fun x hx ↦ (hMx x hx).choose_spec
    let M : (L2H G H c).Subgraph :=
      { verts := Set.univ
        Adj := fun v w ↦ ∃ (x : α) (hx : x ∈ V(G)) (ev ew : G.incidenceSet x),
          transitionGraphEmb G H c x ev = v ∧ transitionGraphEmb G H c x ew = w ∧
          (Mx x hx).Adj ev ew
        adj_sub := fun ⟨x, hx, _, _, hev, hew, hadj⟩ ↦
          hev ▸ hew ▸ (transitionGraphEmb G H c x).map_rel_iff.mpr ((Mx x hx).adj_sub hadj)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ ⟨x, hx, ev, ew, hev, hew, hadj⟩ ↦
          ⟨x, hx, ew, ev, hew, hev, hadj.symm⟩⟩ }
    have hM_fst : ∀ {v w : L2Vert G}, M.Adj v w → v.fst = w.fst := by
      rintro v w ⟨x, _, ev, ew, hev, hew, _⟩
      exact (by simpa using (congrArg L2Vert.fst hev).symm : v.fst = x).trans
        (by simpa using congrArg L2Vert.fst hew : x = w.fst)
    have hM_hadj : ∀ {v w : L2Vert G}, M.Adj v w →
        ∀ (h₁ : v.edge ∈ E(G)) (h₂ : w.edge ∈ E(G)),
          H.Adj (c ⟨v.edge, h₁⟩).1 (c ⟨w.edge, h₂⟩).1 := fun hadj _ _ ↦
      ((l2H_adj G H c _ _).mp (M.adj_sub hadj)).elim (fun h ↦ h.2.2)
        fun ⟨hne, _⟩ ↦ (hne (hM_fst hadj)).elim
    have hM_pm : M.IsPerfectMatching := by
      rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; intro v
      obtain ⟨ew, hew, huniq⟩ :=
        SimpleGraph.Subgraph.isPerfectMatching_iff.mp (hMx_pm v.fst v.fst_mem) ⟨v.edge, v.inc⟩
      refine ⟨transitionGraphEmb G H c v.fst ew,
        ⟨v.fst, v.fst_mem, ⟨v.edge, v.inc⟩, ew, L2Vert.ext rfl rfl, rfl, hew⟩, ?_⟩
      rintro w' ⟨x, hx, ev', ew', hev', rfl, hadj'⟩
      have hx_eq : x = v.fst := by simpa using congrArg L2Vert.fst hev'
      subst hx_eq
      have hev_eq : ev' = ⟨v.edge, v.inc⟩ :=
        (transitionGraphEmb G H c v.fst).injective (hev'.trans (L2Vert.ext rfl rfl))
      subst hev_eq; rw [huniq ew' hadj']
    have hdisj_MJ : Disjoint M.edgeSet (jointMatching G H c).edgeSet :=
      Set.disjoint_left.mpr fun e heM heJ ↦ Sym2.ind
        (fun v w heM heJ ↦ ((jointMatching_mem_edgeSet_iff G H c v w).mp heJ).1 (hM_fst heM))
        e heM heJ
    obtain ⟨k, W, hdisj_W, hcov_E, _, hnonMJ, _⟩ :=
      partition_of_perfectMatching_disjoint hM_pm hdisj_MJ
    have hlen1 : ∀ i, ∀ b ∈ (W i).1.blocks, b.edges.length = 1 := by
      intro i b hb; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
      have hpos : 0 < (W i).1.blocks[r].edges.length :=
        List.length_pos_of_ne_nil (W i).1.blocks[r].edges_ne_nil
      by_contra hne1
      have hgt : 1 < (W i).1.blocks[r].edges.length := by omega
      obtain ⟨t, ht, hd1, hd2⟩ := internal_pair_darts (W i).1 hr hgt
      have hl0 := (W i).1.blocks[r].isLink_mem _ (List.getElem_mem (by omega : 0 < _))
      have hl1 := (W i).1.blocks[r].isLink_mem _ (List.getElem_mem hgt)
      have hadj := consec_darts_adj_of_nonMJ (W i).1 (W i).2.1 (W i).2.2 (hnonMJ i)
        ht hd1 hd2 hl0.inc_right hl1.inc_left
      have hfst_eq : (W i).1.blocks[r].snd = (W i).1.blocks[r].fst := hM_fst hadj
      exact G.not_isLoopAt _ _ (hfst_eq ▸ (W i).1.blocks[r].headEdge_isLink)
    have hcondA : ∀ i, (W i).1.fst = (W i).1.snd ∧
        ∀ (h₁ : (W i).1.lastEdge ∈ E(G)) (h₂ : (W i).1.firstEdge ∈ E(G)),
          H.Adj (c ⟨(W i).1.lastEdge, h₁⟩).1 (c ⟨(W i).1.firstEdge, h₂⟩).1 := by
      intro i; obtain ⟨t, ht, hd1, hd2⟩ := wraparound_pair_darts (W i).1
      have hl_last : G.Inc (W i).1.lastEdge (W i).1.snd := by
        rw [DynamicHWalk.snd_def, DynamicHWalk.lastEdge_def]
        exact (W i).1.lastBlock.lastEdge_isLink.inc_right
      have hl_first : G.Inc (W i).1.firstEdge (W i).1.fst := by
        rw [DynamicHWalk.fst_def, DynamicHWalk.firstEdge_def]
        exact (W i).1.headBlock.headEdge_isLink.inc_left
      have hadj := consec_darts_adj_of_nonMJ (W i).1 (W i).2.1 (W i).2.2 (hnonMJ i)
        ht hd1 hd2 hl_last hl_first
      exact ⟨(hM_fst hadj).symm, hM_hadj hadj⟩
    refine ⟨k, fun i ↦ (W i).1.fst, fun i ↦ (W i).1.toClosedHWalk (hlen1 i) (hcondA i).1,
      fun i ↦ ⟨(W i).1.headBlock.fst_mem,
        ((W i).1.toClosedHWalk_isTrail_iff (hlen1 i) (hcondA i).1).mpr (W i).2.1,
        (W i).1.toClosedHWalk_isClosedHWalk (hlen1 i) (hcondA i).1 (hcondA i).2⟩,
      fun i j hij ↦ by
        dsimp only; rw [DynamicHWalk.toClosedHWalk_edges, DynamicHWalk.toClosedHWalk_edges]
        exact hdisj_W hij,
      fun e he ↦ let ⟨i, hi⟩ := hcov_E e he
        ⟨i, ((W i).1.toClosedHWalk_edges (hlen1 i) (hcondA i).1).symm ▸ hi⟩⟩
  · rintro ⟨k, u, p, hp, hdisj, hcov⟩
    let W : Fin k → DynamicHWalk G H c := fun i ↦ DynamicHWalk.ofClosedHWalk (p i) (hp i).2.2
    have hW : ∀ i, (W i).IsTrail ∧ (W i).IsClosed := fun i ↦
      ⟨(DynamicHWalk.ofClosedHWalk_isTrail_iff (p i) (hp i).2.2).mpr (hp i).2.1,
       DynamicHWalk.ofClosedHWalk_isClosed (p i) (hp i).2.2⟩
    have hdisjW : Pairwise fun i j ↦ List.Disjoint (W i).edges (W j).edges := fun i j hij ↦ by
      dsimp only [W]; rw [DynamicHWalk.ofClosedHWalk_edges, DynamicHWalk.ofClosedHWalk_edges]
      exact hdisj hij
    have hcovW : ∀ e ∈ E(G), ∃ i, e ∈ (W i).edges := fun e he ↦
      let ⟨i, hi⟩ := hcov e he; ⟨i, (DynamicHWalk.ofClosedHWalk_edges (p i) (hp i).2.2).symm ▸ hi⟩
    obtain ⟨M, hM, _, hMadj⟩ := perfectMatching_of_partition k W hW hdisjW hcovW
    have hfst_eq : ∀ v w : L2Vert G, M.Adj v w → v.fst = w.fst := by
      intro v w hvw; obtain ⟨i, hmem, hnotMJ⟩ := (hMadj v w).mp hvw
      let D := toDartSeq (W i) (hW i).1 (hW i).2
      have htr_edges : (trailToCycle (W i) (hW i).1 (hW i).2).edges = (dartSeqToCycle D).edges := by
        rw [trailToCycle_eq_copy, SimpleGraph.Walk.edges_copy]
      rw [SimpleGraph.Walk.mem_edgeSet, htr_edges, List.mem_iff_getElem] at hmem
      obtain ⟨m, hm, hm_eq⟩ := hmem
      have hm' : m < 2 * D.darts.length := by
        simpa [SimpleGraph.Walk.length_edges, dartSeqToCycle_length] using hm
      rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
      · exact (hnotMJ (hm_eq ▸ (dartSeqToCycle_edges_even D (by omega)).2)).elim
      · have ht : t < D.darts.length := by omega
        have htW : t < (W i).darts.length := by simpa [D, toDartSeq_darts] using ht
        have hodd_eq := (dartSeqToCycle_edges_odd D ht).1
        rw [hm_eq, Sym2.eq_iff] at hodd_eq
        have hconsec := consec_darts_fst_eq_of_length_one (W i)
          (DynamicHWalk.ofClosedHWalk_blocks_length_one (p i) (hp i).2.2)
          (by dsimp [W]; rw [DynamicHWalk.ofClosedHWalk_fst, DynamicHWalk.ofClosedHWalk_snd]) htW
        have hD1 : D.darts[t].2.1 = ((W i).darts[t]'htW).2.1 :=
          congrArg (fun d ↦ d.2.1) (list_getElem_congr (toDartSeq_darts _ _ _) rfl ht htW)
        have hD2 : (D.darts[(t + 1) % D.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht))).1 =
            ((W i).darts[(t + 1) % (W i).darts.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt htW))).1 :=
          congrArg Prod.fst (list_getElem_congr (toDartSeq_darts _ _ _)
            (by rw [toDartSeq_darts]) _ _)
        have heq_ends := hD1.trans (hconsec.trans hD2.symm)
        rcases hodd_eq with ⟨hv, hw⟩ | ⟨hv, hw⟩
        · exact (congrArg L2Vert.fst hv).trans (heq_ends.trans (congrArg L2Vert.fst hw).symm)
        · exact (congrArg L2Vert.fst hv).trans (heq_ends.symm.trans (congrArg L2Vert.fst hw).symm)
    intro x _; refine ⟨matchingAt G H c M x, IsMatching.matchingAt hM.1 x, fun e ↦ ?_⟩
    rw [← matchingAt_support_eq_verts, mem_matchingAt_support_iff_of_fst_eq hfst_eq,
      hM.1.support_eq_verts]
    exact hM.2 _

end Corollary1

/-! ### 3. Galeana-Sánchez et al.: Complete `k`-Partite Vertex Transition Graphs -/

section CompleteKPartiteEuler

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

private theorem even_ncard_incidenceSet_of_hasEulerianCircuit [G.Loopless]
    (hEul : G.HasEulerianCircuit) (u : α) : Even (Nat.card (G.incidenceSet u)) := by
  obtain ⟨u₀, _, p₀, hp₀⟩ := G.hasEulerianCircuit_def.mp hEul
  obtain ⟨hp₀_tr, hpE⟩ := (Walk.isEulerianTrail_iff_setOf_mem_edges_eq p₀).mp hp₀
  have hcut : G.edgeCut {u} = G.incidenceSet u := by
    ext e; simp only [Graph.mem_edgeCut_iff, mem_singleton_iff, mem_incidenceSet]
    exact ⟨fun ⟨x, y, hxy, hx, _⟩ ↦ hx ▸ ⟨y, hxy⟩, fun ⟨y, huy⟩ ↦ ⟨u, y, huy, rfl, huy.ne.symm⟩⟩
  have hinter : {e | e ∈ p₀.edges} ∩ G.edgeCut {u} = G.incidenceSet u := by
    rw [hpE, inter_eq_right.mpr G.edgeCut_subset_edgeSet, hcut]
  rw [Nat.card_coe_set_eq, ← hinter]
  exact hp₀_tr.even_ncard_setOf_mem_edges_inter_edgeCut {u}

private theorem induce_activeVertexSet_isLink (G : Graph α β) (e : β) (x y : α) :
    (G.induce G.activeVertexSet).IsLink e x y ↔ G.IsLink e x y := by
  rw [Graph.induce_isLink]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, G.mem_activeVertexSet_iff.mpr ⟨e, y, h⟩, G.mem_activeVertexSet_iff.mpr ⟨e, x, h.symm⟩⟩⟩

private theorem induce_activeVertexSet_edgeSet (G : Graph α β) :
    E(G.induce G.activeVertexSet) = E(G) := by
  ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := (G.induce G.activeVertexSet).exists_isLink_of_mem_edgeSet he
    exact ((induce_activeVertexSet_isLink G e x y).mp hxy).edge_mem
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ((induce_activeVertexSet_isLink G e x y).mpr hxy).edge_mem

private theorem induce_activeVertexSet_incidenceSet (G : Graph α β) (u : α) :
    (G.induce G.activeVertexSet).incidenceSet u = G.incidenceSet u := by
  ext e; simp only [mem_incidenceSet, Graph.Inc, induce_activeVertexSet_isLink]

private theorem induce_activeVertexSet_connected_of_hasEulerianCircuit
    (hEul : G.HasEulerianCircuit) (hE : E(G).Nonempty) :
    (G.induce G.activeVertexSet).Connected := by
  classical
  let G' := G.induce G.activeVertexSet
  have hle : G' ≤ G := G.induce_le G.activeVertexSet_subset_vertexSet
  obtain ⟨e₀, he₀⟩ := hE; obtain ⟨x₀, y₀, hx₀⟩ := G.exists_isLink_of_mem_edgeSet he₀
  have hx₀' : x₀ ∈ V(G') := G.mem_activeVertexSet_iff.mpr ⟨e₀, y₀, hx₀⟩
  obtain ⟨u₀, _, p₀, hp₀⟩ := G.hasEulerianCircuit_def.mp hEul
  obtain ⟨_, hp₀_cov⟩ := (Walk.isEulerianTrail_def p₀).mp hp₀
  have hp₀_ne : ¬ p₀.Nil := fun hnil ↦
    List.not_mem_nil (Walk.edges_eq_nil.mpr hnil ▸ hp₀_cov he₀)
  have hu₀' : u₀ ∈ V(G') := by
    cases p₀ with
    | nil => exact (hp₀_ne Walk.nil_nil).elim
    | cons e h _ => exact G.mem_activeVertexSet_iff.mpr ⟨e, _, h⟩
  let p₀' : G'.Walk u₀ u₀ := p₀.transfer hle fun e he ↦
    (induce_activeVertexSet_edgeSet G).symm ▸ p₀.edges_subset_edgeSet he
  have hreach : ∀ ⦃x : α⦄, x ∈ V(G') → G'.Reachable u₀ x := fun x hx ↦ by
    obtain ⟨e, w, hlink⟩ := G.mem_activeVertexSet_iff.mp hx
    have hlink' : G'.IsLink e x w := (induce_activeVertexSet_isLink G e x w).mpr hlink
    have he_p' : e ∈ p₀'.edges := by
      dsimp only [p₀']; rw [Walk.edges_transfer]; exact hp₀_cov hlink.edge_mem
    exact (p₀'.takeUntil x (p₀'.mem_support_of_isLink_of_mem_edges hlink' he_p')).reachable hu₀'
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨x₀, hx₀'⟩, fun _ _ hx hy ↦ (hreach hx).symm.trans (hreach hy)⟩

private def transitionGraphInduceIso (u : α) :
    transitionGraph (G.induce G.activeVertexSet) H
      (fun e ↦ c ⟨e.1, (induce_activeVertexSet_edgeSet G) ▸ e.2⟩) u ≃g
      transitionGraph G H c u where
  toFun e := ⟨e.1, (induce_activeVertexSet_incidenceSet G u) ▸ e.2⟩
  invFun e := ⟨e.1, (induce_activeVertexSet_incidenceSet G u).symm ▸ e.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by simp [transitionGraph_adj, Subtype.ext_iff]

private theorem isPerfectMatching_comap_iso {V₁ V₂ : Type*} {S₁ : SimpleGraph V₁}
    {S₂ : SimpleGraph V₂} (φ : S₁ ≃g S₂) {M : S₂.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ M' : S₁.Subgraph, M'.IsPerfectMatching := by
  let M' : S₁.Subgraph :=
    { verts := Set.univ, Adj := fun x y ↦ M.Adj (φ x) (φ y)
      adj_sub := fun h ↦ φ.map_rel_iff.mp (M.adj_sub h)
      edge_vert := fun _ ↦ Set.mem_univ _, symm := ⟨fun _ _ h ↦ h.symm⟩ }
  refine ⟨M', SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun x ↦ ?_⟩
  obtain ⟨y₂, hy₂, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (φ x)
  exact ⟨φ.symm y₂, by simpa [M'] using hy₂, fun x' hx' ↦
    φ.injective ((huniq (φ x') hx').trans (φ.apply_symm_apply y₂).symm)⟩

private theorem isCompleteKPartitePartition_comap_iso {V₁ V₂ : Type*} {S₁ : SimpleGraph V₁}
    {S₂ : SimpleGraph V₂} (φ : S₁ ≃g S₂) {k : ℕ} {part : Fin k → Set V₂}
    (hpart : IsCompleteKPartitePartition S₂ part) :
    IsCompleteKPartitePartition S₁ (fun i ↦ φ ⁻¹' part i) :=
  ⟨fun i ↦ let ⟨v, hv⟩ := hpart.1 i; ⟨φ.symm v, by simpa using hv⟩,
   fun _ _ hij ↦ (hpart.2.1 hij).preimage φ,
   Set.ext fun x ↦ by simp [hpart.exists_mem (φ x)],
   fun x y ↦ by rw [← φ.map_rel_iff, hpart.2.2.2 (φ x) (φ y)]; rfl⟩

private theorem edgesAttach_mapLe {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) {x y : α}
    (q : G₁.Walk x y) :
    (q.mapLe hle).edgesAttach = q.edgesAttach.map (fun e ↦ ⟨e.1, hle.edgeSet_mono e.2⟩) := by
  induction q with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

private theorem isClosedEulerHTrail_mapLe_induce {u : α}
    (p' : (G.induce G.activeVertexSet).Walk u u)
    (hp' : IsClosedEulerHTrail (G.induce G.activeVertexSet) H
      (fun e ↦ c ⟨e.1, (induce_activeVertexSet_edgeSet G) ▸ e.2⟩) p') :
    IsClosedEulerHTrail G H c
      (p'.mapLe (G.induce_le G.activeVertexSet_subset_vertexSet)) := by
  let hle := G.induce_le G.activeVertexSet_subset_vertexSet
  obtain ⟨hp'_tr, hp'_cov⟩ := (Walk.isEulerianTrail_def p').mp hp'.1
  rw [isClosedEulerHTrail_def, Walk.isEulerianTrail_def, isClosedHWalk_def]
  refine ⟨⟨(Walk.isTrail_mapLe hle p').mpr hp'_tr, fun e he ↦ ?_⟩, ?_, ?_, fun hne ↦ ?_⟩
  · rw [Walk.edges_mapLe_eq_edges]; exact hp'_cov ((induce_activeVertexSet_edgeSet G).symm ▸ he)
  · exact fun hnil ↦ hp'.2.1 (Walk.eq_nil_iff_nil.mpr
      ((Walk.mapLe_nil_iff hle p').mp (Walk.eq_nil_iff_nil.mp hnil)))
  · rw [isHWalk_def, edgesAttach_mapLe, List.isChain_map]; exact hp'.2.2.1
  · have hne' : p'.edgesAttach ≠ [] := fun h0 ↦ hne (by simp [edgesAttach_mapLe, h0])
    have hlast : (p'.mapLe hle).edgesAttach.getLast hne =
        ⟨(p'.edgesAttach.getLast hne').1, hle.edgeSet_mono (p'.edgesAttach.getLast hne').2⟩ := by
      rw [list_getLast_congr (edgesAttach_mapLe hle p') hne (by simp [hne']), List.getLast_map]
    have hhead : (p'.mapLe hle).edgesAttach.head hne =
        ⟨(p'.edgesAttach.head hne').1, hle.edgeSet_mono (p'.edgesAttach.head hne').2⟩ := by
      rw [list_head_congr (edgesAttach_mapLe hle p') hne (by simp [hne']), List.head_map]
    rw [hlast, hhead]; exact hp'.2.2.2 hne'

/-- **Galeana-Sánchez et al. Characterization ( and Section 3
Corollary)**: let `G` be a loopless `H`-colored multigraph with finitely many edges, at least one
edge, and an Eulerian circuit, such that every vertex transition graph `G_u` (`u ∈ V(G)`) admits a
complete `k_u`-partite partition `part u hu`. Then `G` has a closed Euler `H`-trail if and only if
every part at every vertex has size at most the sum of the sizes of the remaining parts. -/
theorem exists_closedEulerHTrail_iff_of_completeKPartite
    [Finite E(G)] [G.Loopless] (hEul : G.HasEulerianCircuit) (hE : E(G).Nonempty)
    {k : ∀ u ∈ V(G), ℕ}
    {part : ∀ u (hu : u ∈ V(G)), Fin (k u hu) → Set (G.incidenceSet u)}
    (hpart : ∀ u (hu : u ∈ V(G)),
      IsCompleteKPartitePartition (transitionGraph G H c u) (part u hu)) :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, IsClosedEulerHTrail G H c p) ↔
      ∀ u (hu : u ∈ V(G)) (i : Fin (k u hu)),
        (part u hu i).ncard ≤ ∑ j ∈ Finset.univ.erase i, (part u hu j).ncard := by
  constructor
  · rintro ⟨u₀, hu₀, p, hp⟩ u hu i
    have : Finite (G.incidenceSet u) := (G.finite_incidenceSet u).to_subtype
    obtain ⟨hp_tr, hp_cov⟩ := (Walk.isEulerianTrail_def p).mp hp.1
    have hpm_all := forall_transitionGraph_perfectMatching_iff_partition_closedHTrails.mpr
      ⟨1, fun _ ↦ u₀, fun _ ↦ p, fun _ ↦ ⟨hu₀, hp_tr, hp.2⟩,
        fun a b hab ↦ absurd (Subsingleton.elim a b) hab, fun e he ↦ ⟨0, hp_cov he⟩⟩
    exact ((completeKPartite_perfectMatching_iff (hpart u hu)).mp (hpm_all u hu)).2 i
  · intro hineq
    let G' := G.induce G.activeVertexSet
    let c' : E(G') → V(H) := fun e ↦ c ⟨e.1, (induce_activeVertexSet_edgeSet G) ▸ e.2⟩
    have hle : G' ≤ G := G.induce_le G.activeVertexSet_subset_vertexSet
    have : Finite E(G') := (induce_activeVertexSet_edgeSet G) ▸ ‹Finite E(G)›
    have : G'.Loopless := Graph.Loopless.anti hle
    have hE' : E(G').Nonempty := (induce_activeVertexSet_edgeSet G).symm ▸ hE
    have hconn' : G'.Connected := induce_activeVertexSet_connected_of_hasEulerianCircuit hEul hE
    have hpm_G : ∀ u (hu : u ∈ V(G)),
        ∃ M : (transitionGraph G H c u).Subgraph, M.IsPerfectMatching := fun u hu ↦ by
      have : Finite (G.incidenceSet u) := (G.finite_incidenceSet u).to_subtype
      exact (completeKPartite_perfectMatching_iff (hpart u hu)).mpr
        ⟨even_ncard_incidenceSet_of_hasEulerianCircuit hEul u, hineq u hu⟩
    have hpm_G' : ∀ u ∈ V(G'),
        ∃ M : (transitionGraph G' H c' u).Subgraph, M.IsPerfectMatching := fun u hu' ↦
      let ⟨_, hM⟩ := hpm_G u (G.activeVertexSet_subset_vertexSet hu')
      isPerfectMatching_comap_iso (transitionGraphInduceIso u) hM
    have hkp' : ∀ u ∈ V(G'),
        ∃ ku : ℕ, 2 ≤ ku ∧ IsCompleteKPartite (transitionGraph G' H c' u) ku := by
      intro u hu'
      have huG : u ∈ V(G) := G.activeVertexSet_subset_vertexSet hu'
      obtain ⟨e₀, he₀⟩ := G.mem_activeVertexSet_iff.mp hu'
      have hk2 : 2 ≤ k u huG := by
        rcases Nat.lt_trichotomy (k u huG) 1 with hk0 | hk1 | hk2
        · obtain ⟨idx, _⟩ := (hpart u huG).exists_mem ⟨e₀, he₀⟩
          exact Fin.elim0 (Nat.lt_one_iff.mp hk0 ▸ idx)
        · have hi0 : Fin (k u huG) := ⟨0, by omega⟩
          have hle0 := hineq u huG hi0
          have herase : Finset.univ.erase hi0 = ∅ := by
            ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
              iff_false, not_not]; ext; omega
          rw [herase, Finset.sum_empty] at hle0
          have : Finite (G.incidenceSet u) := (G.finite_incidenceSet u).to_subtype
          have hpos : 0 < (part u huG hi0).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ((hpart u huG).nonempty_part hi0)
          omega
        · exact hk2
      exact ⟨k u huG, hk2, fun i ↦ transitionGraphInduceIso u ⁻¹' part u huG i,
        isCompleteKPartitePartition_comap_iso (transitionGraphInduceIso u) (hpart u huG)⟩
    obtain ⟨m, v, q, hq, hdisj_q, hcov_q⟩ :=
      forall_transitionGraph_perfectMatching_iff_partition_closedHTrails.mp hpm_G'
    let W : Fin m → DynamicHWalk G' H c' :=
      fun r ↦ DynamicHWalk.ofClosedHWalk (q r) (hq r).2.2
    have hW_len1 : ∀ r, ∀ b ∈ (W r).blocks, b.edges.length = 1 :=
      fun r ↦ DynamicHWalk.ofClosedHWalk_blocks_length_one (q r) (hq r).2.2
    have hW : ∀ r, (W r).IsTrail ∧ (W r).IsClosed ∧ ¬ (W r).IsSingleBlock := fun r ↦ by
      have htr := (DynamicHWalk.ofClosedHWalk_isTrail_iff (q r) (hq r).2.2).mpr (hq r).2.1
      have hcl := DynamicHWalk.ofClosedHWalk_isClosed (q r) (hq r).2.2
      refine ⟨htr, hcl, fun hsb ↦ ?_⟩
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ((DynamicHWalk.isSingleBlock_def (W r)).mp hsb)
      have hb1 : b.edges.length = 1 := hW_len1 r b (by simp [hb])
      have h2 : 2 ≤ (W r).edges.length := ((DynamicHWalk.isClosed_def (W r)).mp hcl).1
      have hed : (W r).edges.length = 1 := by simp [DynamicHWalk.edges_def, hb, hb1]
      omega
    have hdisj_W : Pairwise fun r s ↦ List.Disjoint (W r).edges (W s).edges := fun r s hrs ↦ by
      dsimp only [W]; rw [DynamicHWalk.ofClosedHWalk_edges, DynamicHWalk.ofClosedHWalk_edges]
      exact hdisj_q hrs
    have hcov_W : ∀ e ∈ E(G'), ∃ r, e ∈ (W r).edges := fun e he ↦
      let ⟨r, hr⟩ := hcov_q e he
      ⟨r, (DynamicHWalk.ofClosedHWalk_edges (q r) (hq r).2.2).symm ▸ hr⟩
    obtain ⟨U, hU_eu, hU_cl, hU_fst, hU_adj, hU_len1_imp⟩ :=
      merge_closedDynamicHTrails_of_completeKPartite hconn' hE' hkp' m W hW hdisj_W hcov_W
    have hU_len1 : ∀ b ∈ U.blocks, b.edges.length = 1 := hU_len1_imp fun r ↦
      ⟨by dsimp [W]; rw [DynamicHWalk.ofClosedHWalk_fst, DynamicHWalk.ofClosedHWalk_snd],
       DynamicHWalk.ofClosedHWalk_hadj (q r) (hq r).2.2, hW_len1 r⟩
    obtain ⟨u', hu', p', hp'⟩ :=
      DynamicHWalk.exists_isClosedEulerHTrail_iff.mpr ⟨U, hU_eu, hU_cl, hU_fst, hU_adj, hU_len1⟩
    exact ⟨u', G.activeVertexSet_subset_vertexSet hu', p'.mapLe hle,
      isClosedEulerHTrail_mapLe_induce p' hp'⟩

/-- Spanning-Eulerian variant of `exists_closedEulerHTrail_iff_of_completeKPartite`. -/
theorem exists_closedEulerHTrail_iff_of_isSpanningEulerian
    [Finite E(G)] [G.Loopless] (hEul : IsSpanningEulerian G) (hE : E(G).Nonempty)
    {k : ∀ u ∈ V(G), ℕ}
    {part : ∀ u (hu : u ∈ V(G)), Fin (k u hu) → Set (G.incidenceSet u)}
    (hpart : ∀ u (hu : u ∈ V(G)),
      IsCompleteKPartitePartition (transitionGraph G H c u) (part u hu)) :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, IsClosedEulerHTrail G H c p) ↔
      ∀ u (hu : u ∈ V(G)) (i : Fin (k u hu)),
        (part u hu i).ncard ≤ ∑ j ∈ Finset.univ.erase i, (part u hu j).ncard := by
  obtain ⟨u₀, hu₀, p₀, hp₀, _⟩ := (isSpanningEulerian_def G).mp hEul
  exact exists_closedEulerHTrail_iff_of_completeKPartite
    (G.hasEulerianCircuit_def.mpr ⟨u₀, hu₀, p₀, hp₀⟩) hE hpart

end CompleteKPartiteEuler

/-! ### 4. Kotzig's Theorem on Properly Colored Closed Eulerian Trails -/

section Kotzig

/-- Monochromatic incident degree `δ_i(x)`: the number of edges incident with `x` in `G` having
color `i`. -/
noncomputable def colorDegree {α β C : Type*} (G : Graph α β) (c : E(G) → C) (x : α) (i : C) : ℕ :=
  {e : G.incidenceSet x | c ⟨e.1, e.2.edge_mem⟩ = i}.ncard

/-- Unfolding characterization of `colorDegree`. -/
theorem colorDegree_def {α β C : Type*} (G : Graph α β) (c : E(G) → C) (x : α) (i : C) :
    colorDegree G c x i = {e : G.incidenceSet x | c ⟨e.1, e.2.edge_mem⟩ = i}.ncard := by rfl

private theorem setOf_colorDegree_pos_eq_range {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) :
    {i : C | 0 < colorDegree G c x i} =
      Set.range (fun e : G.incidenceSet x ↦ c ⟨e.1, e.2.edge_mem⟩) := by
  have : Finite (G.incidenceSet x) := (G.finite_incidenceSet x).to_subtype
  ext i; simp only [mem_ofPred_eq, colorDegree_def, mem_range]
  exact ⟨fun h ↦ (Set.ncard_pos (Set.toFinite _)).mp h,
    fun h ↦ (Set.ncard_pos (Set.toFinite _)).mpr h⟩

private theorem finite_setOf_colorDegree_pos {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) : {i : C | 0 < colorDegree G c x i}.Finite := by
  have : Finite (G.incidenceSet x) := (G.finite_incidenceSet x).to_subtype
  rw [setOf_colorDegree_pos_eq_range]; exact Set.finite_range _

private noncomputable def kotzigColorEquiv {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) :
    Fin {i : C | 0 < colorDegree G c x i}.ncard ≃ {i : C | 0 < colorDegree G c x i} := by
  have : Finite {i : C | 0 < colorDegree G c x i} :=
    (finite_setOf_colorDegree_pos G c x).to_subtype
  exact (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm

private noncomputable def kotzigPart {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) :
    Fin {i : C | 0 < colorDegree G c x i}.ncard → Set (G.incidenceSet x) :=
  fun r ↦ {e : G.incidenceSet x | c ⟨e.1, e.2.edge_mem⟩ = (kotzigColorEquiv G c x r).1}

private theorem kotzigPart_isCompleteKPartitePartition {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) :
    IsCompleteKPartitePartition
      (transitionGraph G (Graph.ofSimpleGraph (⊤ : SimpleGraph C)) (fun e ↦ ⟨c e, trivial⟩) x)
      (kotzigPart G c x) := by
  have : Finite (G.incidenceSet x) := (G.finite_incidenceSet x).to_subtype
  let eqv := kotzigColorEquiv G c x
  refine ⟨fun r ↦ (Set.ncard_pos (Set.toFinite _)).mp (eqv r).2,
    fun r s hrs ↦ Set.disjoint_left.mpr fun e her hes ↦
      hrs (eqv.injective (Subtype.ext (her.symm.trans hes))), ?_, fun u v ↦ ?_⟩
  · ext e; simp only [mem_iUnion, mem_univ, iff_true, kotzigPart, mem_ofPred_eq]
    have hpos : 0 < colorDegree G c x (c ⟨e.1, e.2.edge_mem⟩) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, rfl⟩
    exact ⟨eqv.symm ⟨c ⟨e.1, e.2.edge_mem⟩, hpos⟩,
      congrArg Subtype.val (eqv.apply_symm_apply ⟨c ⟨e.1, e.2.edge_mem⟩, hpos⟩).symm⟩
  · simp only [transitionGraph_adj, Graph.ofSimpleGraph_adj_iff, SimpleGraph.top_adj,
      kotzigPart, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hne_col⟩
      have hu_pos : 0 < colorDegree G c x (c ⟨u.1, u.2.edge_mem⟩) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, rfl⟩
      have hv_pos : 0 < colorDegree G c x (c ⟨v.1, v.2.edge_mem⟩) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, rfl⟩
      let r := eqv.symm ⟨c ⟨u.1, u.2.edge_mem⟩, hu_pos⟩
      let s := eqv.symm ⟨c ⟨v.1, v.2.edge_mem⟩, hv_pos⟩
      have hr : (eqv r).1 = c ⟨u.1, u.2.edge_mem⟩ := congrArg Subtype.val (eqv.apply_symm_apply _)
      have hs : (eqv s).1 = c ⟨v.1, v.2.edge_mem⟩ := congrArg Subtype.val (eqv.apply_symm_apply _)
      exact ⟨r, s, fun hrs ↦ hne_col (by rw [← hr, hrs, hs]), hr.symm, hs.symm⟩
    · rintro ⟨r, s, hrs, hru, hsv⟩
      have hne_col : c ⟨u.1, u.2.edge_mem⟩ ≠ c ⟨v.1, v.2.edge_mem⟩ := by
        rw [hru, hsv]; exact fun h ↦ hrs (eqv.injective (Subtype.ext h))
      exact ⟨fun huv ↦ hne_col (by subst huv; rfl), hne_col⟩

private theorem kotzigPart_ineq_iff {C : Type*} (G : Graph α β) [Finite E(G)]
    (c : E(G) → C) (x : α) :
    (∀ r : Fin {i : C | 0 < colorDegree G c x i}.ncard,
        (kotzigPart G c x r).ncard ≤ ∑ s ∈ Finset.univ.erase r, (kotzigPart G c x s).ncard) ↔
      (∀ i : C, colorDegree G c x i ≤ ∑ᶠ j ∈ {j : C | j ≠ i}, colorDegree G c x j) := by
  classical
  let eqv := kotzigColorEquiv G c x
  have hpart_ncard : ∀ s, (kotzigPart G c x s).ncard = colorDegree G c x (eqv s).1 := fun _ ↦ rfl
  have hsum_eq : ∀ r : Fin {i : C | 0 < colorDegree G c x i}.ncard,
      ∑ s ∈ Finset.univ.erase r, (kotzigPart G c x s).ncard =
        ∑ᶠ j ∈ {j : C | j ≠ (eqv r).1}, colorDegree G c x j := fun r ↦ by
    let g : Fin {i : C | 0 < colorDegree G c x i}.ncard → C := fun s ↦ (eqv s).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp eqv.injective
    have himg : g '' (Finset.univ.erase r : Set _) =
        {j : C | j ≠ (eqv r).1} ∩ Function.support (colorDegree G c x) := by
      ext j
      simp only [mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_inter_iff, mem_ofPred_eq, Function.mem_support, ne_eq]
      refine ⟨fun ⟨s, hsr, hsj⟩ ↦ ⟨hsj ▸ fun h ↦ hsr (hg_inj h), hsj ▸ ((eqv s).2).ne'⟩,
        fun ⟨hjne, hjpos⟩ ↦ ?_⟩
      let s := eqv.symm ⟨j, Nat.pos_of_ne_zero hjpos⟩
      have hs : g s = j := congrArg Subtype.val (eqv.apply_symm_apply _)
      exact ⟨s, fun hsr ↦ hjne (hs.symm.trans (congrArg g hsr)), hs⟩
    rw [← finsum_mem_inter_support (colorDegree G c x) {j : C | j ≠ (eqv r).1}, ← himg,
      finsum_mem_image hg_inj.injOn, finsum_mem_coe_finset]
    rfl
  refine ⟨fun h i ↦ ?_, fun h r ↦ by rw [hpart_ncard, hsum_eq]; exact h (eqv r).1⟩
  by_cases hpos : 0 < colorDegree G c x i
  · let r := eqv.symm ⟨i, hpos⟩
    have hr : (eqv r).1 = i := congrArg Subtype.val (eqv.apply_symm_apply _)
    have hi := h r; rwa [hpart_ncard, hsum_eq, hr] at hi
  · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _

/-- **Kotzig Transition-Graph Perfect Matching Criterion (Claim 1)**: in a loopless edge-colored
multigraph `G` with finitely many edges, the vertex transition graph at `x` for proper edge
colorings admits a perfect matching if and only if `G.degree x` is even and no color appears on
more than half of the incident edges at `x`. -/
theorem kotzig_transitionGraph_perfectMatching_iff {C : Type*} {G : Graph α β} {c : E(G) → C}
    [Finite E(G)] [G.Loopless] (x : α) :
    (∃ M : (transitionGraph G (Graph.ofSimpleGraph (⊤ : SimpleGraph C))
        (fun e ↦ ⟨c e, trivial⟩) x).Subgraph, M.IsPerfectMatching) ↔
      Even (G.degree x) ∧
        ∀ i : C, colorDegree G c x i ≤ ∑ᶠ j ∈ {j : C | j ≠ i}, colorDegree G c x j := by
  have : Finite (G.incidenceSet x) := (G.finite_incidenceSet x).to_subtype
  have hdeg : Nat.card (G.incidenceSet x) = G.degree x := by
    rw [Nat.card_coe_set_eq, G.degree_eq_ncard_add_ncard_of_finite x, G.loopSet_eq_empty x,
      Set.ncard_empty, add_zero]
  rw [completeKPartite_perfectMatching_iff (kotzigPart_isCompleteKPartitePartition G c x),
    hdeg, kotzigPart_ineq_iff]

/-- **Kotzig's Theorem ( and Section 3 Corollary)**: let `G` be a loopless
edge-colored multigraph with finitely many edges, at least one edge, and an Eulerian circuit. Then
`G` admits a properly colored closed Eulerian trail if and only if at every vertex `x ∈ V(G)` and
for every color `i`, `colorDegree G c x i ≤ ∑ᶠ j ∈ {j | j ≠ i}, colorDegree G c x j`. -/
theorem kotzig_closedProperlyColoredEulerTrail_iff {C : Type*} {G : Graph α β} {c : E(G) → C}
    [Finite E(G)] [G.Loopless] (hEul : G.HasEulerianCircuit) (hE : E(G).Nonempty) :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail ∧ IsClosedProperlyColoredWalk G c p) ↔
      ∀ x ∈ V(G), ∀ i : C, colorDegree G c x i ≤ ∑ᶠ j ∈ {j : C | j ≠ i}, colorDegree G c x j := by
  have hlhs : (∃ u ∈ V(G), ∃ p : G.Walk u u,
        p.IsEulerianTrail ∧ IsClosedProperlyColoredWalk G c p) ↔
      (∃ u ∈ V(G), ∃ p : G.Walk u u,
        IsClosedEulerHTrail G (Graph.ofSimpleGraph (⊤ : SimpleGraph C))
          (fun e ↦ ⟨c e, trivial⟩) p) := by
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun p ↦ ?_
    rw [isClosedEulerHTrail_def, isClosedProperlyColoredWalk_iff_isClosedHWalk]
  rw [hlhs, exists_closedEulerHTrail_iff_of_completeKPartite hEul hE
    (fun u _ ↦ kotzigPart_isCompleteKPartitePartition G c u)]
  exact forall₂_congr fun x _ ↦ kotzigPart_ineq_iff G c x

/-- Spanning-Eulerian variant of `kotzig_closedProperlyColoredEulerTrail_iff`. -/
theorem kotzig_closedProperlyColoredEulerTrail_iff_of_isSpanningEulerian
    {C : Type*} {G : Graph α β} {c : E(G) → C}
    [Finite E(G)] [G.Loopless] (hEul : IsSpanningEulerian G) (hE : E(G).Nonempty) :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail ∧ IsClosedProperlyColoredWalk G c p) ↔
      ∀ x ∈ V(G), ∀ i : C, colorDegree G c x i ≤ ∑ᶠ j ∈ {j : C | j ≠ i}, colorDegree G c x j := by
  obtain ⟨u₀, hu₀, p₀, hp₀, _⟩ := (isSpanningEulerian_def G).mp hEul
  exact kotzig_closedProperlyColoredEulerTrail_iff
    (G.hasEulerianCircuit_def.mpr ⟨u₀, hu₀, p₀, hp₀⟩) hE

/-- Finite-color-set (`Finset.univ.erase`) specialization of Kotzig's theorem. -/
theorem kotzig_closedProperlyColoredEulerTrail_iff_fintype
    {C : Type*} [Fintype C] [DecidableEq C] {G : Graph α β} {c : E(G) → C}
    [Finite E(G)] [G.Loopless] (hEul : G.HasEulerianCircuit) (hE : E(G).Nonempty) :
    (∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail ∧ IsClosedProperlyColoredWalk G c p) ↔
      ∀ x ∈ V(G), ∀ i : C,
        colorDegree G c x i ≤ ∑ j ∈ Finset.univ.erase i, colorDegree G c x j := by
  rw [kotzig_closedProperlyColoredEulerTrail_iff hEul hE]
  refine forall₂_congr fun x _ ↦ forall_congr' fun i ↦ ?_
  have hset : ({j : C | j ≠ i} : Set C) = (Finset.univ.erase i : Finset C) := by ext j; simp
  rw [hset, finsum_mem_coe_finset]

end Kotzig

end Papers.arxiv_2207_03623
