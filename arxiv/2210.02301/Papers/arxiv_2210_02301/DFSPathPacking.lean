module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2210_02301.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Depth-First Search Path Packing in Binomial Random Graphs

This module formalizes the depth-first search (DFS) deterministic cut-or-path theorem, the binomial
law and uniform lower-tail concentration of edge counts across balanced cuts in $G(n, p)$, and
Proposition 3.1 of the paper: for $p \ge C / n$, $G(n, p)$ asymptotically almost surely contains
$\Omega(np)$ edge-disjoint paths each of length $\Omega(n)$.

## Main declarations

- `Papers.arxiv_2210_02301.pathSubgraph`, `Papers.arxiv_2210_02301.pathSubgraph_le_iff`,
  `Papers.arxiv_2210_02301.ncard_edgeSet_pathGraph`,
  `Papers.arxiv_2210_02301.ncard_edgeSet_pathSubgraph`,
  `Papers.arxiv_2210_02301.nonempty_iso_pathGraph_induce_range`: path subgraphs along injective
  vertex sequences, edge counts, and isomorphism with `SimpleGraph.pathGraph (L + 1)`.
- `Papers.arxiv_2210_02301.exists_empty_cut_of_no_path`: deterministic DFS lemma yielding two
  disjoint vertex sets of cardinality `(n - L) / 2` with no edges between them whenever a graph on
  `Fin n` contains no path of length `L`.
- `Papers.arxiv_2210_02301.cutEdges`, `Papers.arxiv_2210_02301.ncard_cutEdges`,
  `Papers.arxiv_2210_02301.hasLaw_ncard_edgeSet_inter_binomialRandom`,
  `Papers.arxiv_2210_02301.hasLaw_ncard_cutEdges_binomialRandom`: binomial distribution of cut
  edge counts in `SimpleGraph.binomialRandom`.
- `Papers.arxiv_2210_02301.exists_edgeDisjoint_paths_of_cut_lower_bound`: greedy peeling of `m`
  edge-disjoint paths of length `L` from a uniform cut-edge lower bound.
- `Papers.arxiv_2210_02301.tendsto_cut_lower_bound_binomialRandom`,
  `Papers.arxiv_2210_02301.tendsto_edgeDisjoint_paths_binomialRandom`,
  `Papers.arxiv_2210_02301.prop_edgeDisjoint_paths`: uniform cut concentration and
  Proposition 3.1 (edge-disjoint linear-length path packing in $G(n, p)$ for $p \ge C / n$).

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 3.2, Proposition 3.1
  (lines 652–685).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Function ProbabilityTheory

/-! ### Path Subgraphs Along Injective Vertex Sequences -/

section PathSubgraph

/-- The path subgraph of length `L` on `V` traced by an injective vertex sequence
`f : Fin (L + 1) ↪ V`, defined as `(SimpleGraph.pathGraph (L + 1)).map f`. -/
def pathSubgraph {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) : SimpleGraph V :=
  (SimpleGraph.pathGraph (L + 1)).map f

/-- Definitional unfolding of `pathSubgraph`. -/
theorem pathSubgraph_def {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) :
    pathSubgraph f = (SimpleGraph.pathGraph (L + 1)).map f := by
  rw [pathSubgraph]

/-- A path subgraph `pathSubgraph f` is contained in `G` if and only if consecutive vertices along
`f` are adjacent in `G`. -/
theorem pathSubgraph_le_iff {V : Type*} {L : ℕ} {G : SimpleGraph V} {f : Fin (L + 1) ↪ V} :
    pathSubgraph f ≤ G ↔ ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  rw [pathSubgraph_def]
  constructor
  · intro hle i
    apply hle
    rw [SimpleGraph.map_adj]
    refine ⟨i.castSucc, i.succ, ?_, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  · intro hadj u v huv
    rw [SimpleGraph.map_adj] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at hab
    rcases hab with h | h
    · let i : Fin L := ⟨a.val, by omega⟩
      have ha : i.castSucc = a := Fin.ext rfl
      have hb : i.succ = b := Fin.ext h
      simpa only [ha, hb] using hadj i
    · let i : Fin L := ⟨b.val, by omega⟩
      have hb : i.castSucc = b := Fin.ext rfl
      have ha : i.succ = a := Fin.ext h
      exact (hadj i).symm |> fun h' ↦ by simpa only [ha, hb] using h'

/-- The path graph `SimpleGraph.pathGraph (L + 1)` has exactly `L` edges. -/
theorem ncard_edgeSet_pathGraph (L : ℕ) :
    (SimpleGraph.pathGraph (L + 1)).edgeSet.ncard = L := by
  let g : Fin L → Sym2 (Fin (L + 1)) := fun i ↦ s(i.castSucc, i.succ)
  have hrange : (SimpleGraph.pathGraph (L + 1)).edgeSet = Set.range g := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj, Set.mem_range, g]
      constructor
      · rintro (h | h)
        · refine ⟨⟨a.val, by omega⟩, ?_⟩
          congr 1
          exact Fin.ext h
        · refine ⟨⟨b.val, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]
          congr 1
          exact Fin.ext h
      · rintro ⟨i, hi⟩
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [← ha, ← hb]; rfl
        · right; rw [← ha, ← hb]; rfl
  have hinj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective L h1
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
      omega
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Every path subgraph `pathSubgraph f` of length `L` has exactly `L` edges. -/
theorem ncard_edgeSet_pathSubgraph {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) :
    (pathSubgraph f).edgeSet.ncard = L := by
  rw [pathSubgraph_def, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ f.sym2Map.injective, ncard_edgeSet_pathGraph]

/-- The induced subgraph of `pathSubgraph f` on `Set.range f` is isomorphic to
`SimpleGraph.pathGraph (L + 1)`. -/
theorem nonempty_iso_pathGraph_induce_range {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) :
    Nonempty (SimpleGraph.pathGraph (L + 1) ≃g (pathSubgraph f).induce (Set.range f)) := by
  let e : Fin (L + 1) ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨{
    toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      change (pathSubgraph f).Adj (f a) (f b) ↔ (SimpleGraph.pathGraph (L + 1)).Adj a b
      rw [pathSubgraph_def, SimpleGraph.map_adj_apply]
  }⟩

end PathSubgraph

/-! ### Deterministic Depth-First Search Cut-or-Path Lemma -/

section DFSLemma

private lemma dfs_step_induction {n L : ℕ} {H : SimpleGraph (Fin n)}
    (hno : ¬ ∃ f : Fin (L + 1) ↪ Fin n, pathSubgraph f ≤ H) :
    ∀ k : ℕ, ∀ (U W : Finset (Fin n)) (P : List (Fin n)),
      2 * U.card + P.length = k →
      P.Nodup →
      P.IsChain H.Adj →
      Disjoint U W →
      Disjoint U P.toFinset →
      Disjoint W P.toFinset →
      U ∪ P.toFinset ∪ W = Finset.univ →
      (∀ u ∈ U, ∀ w ∈ W, ¬ H.Adj u w) →
      W.card ≤ (n - L) / 2 →
      ∃ U' W' : Finset (Fin n),
        Disjoint U' W' ∧ U'.card = (n - L) / 2 ∧ W'.card = (n - L) / 2 ∧
        ∀ u ∈ U', ∀ w ∈ W', ¬ H.Adj u w := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U W P hk hP_nodup hP_chain hUW hUP hWP hcover hnoedge hW_le
    set s : ℕ := (n - L) / 2
    have hP_len : P.length ≤ L := by
      by_contra! hgt
      let f : Fin (L + 1) ↪ Fin n :=
        ⟨fun i ↦ P[i.val]'(lt_of_lt_of_le i.isLt hgt), fun i j hij ↦ by
          have hidx := (List.Nodup.getElem_inj_iff hP_nodup).mp hij
          exact Fin.ext hidx⟩
      refine hno ⟨f, pathSubgraph_le_iff.mpr fun i ↦ ?_⟩
      exact List.isChain_iff_getElem.mp hP_chain i.val (by omega)
    have hcard_sum : U.card + P.length + W.card = n := by
      have h1 : (U ∪ P.toFinset ∪ W).card = n := by
        rw [hcover, Finset.card_univ, Fintype.card_fin]
      have hUP_W : Disjoint (U ∪ P.toFinset) W := Finset.disjoint_union_left.mpr ⟨hUW, hWP.symm⟩
      rw [Finset.card_union_of_disjoint hUP_W, Finset.card_union_of_disjoint hUP,
        List.toFinset_card_of_nodup hP_nodup] at h1
      exact h1
    rcases hW_le.eq_or_lt with hW_eq | hW_lt
    · have hU_ge : s ≤ U.card := by omega
      obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU_ge
      exact ⟨U', W, Disjoint.mono_left hU'sub hUW, hU'card, hW_eq,
        fun u hu w hw ↦ hnoedge u (hU'sub hu) w hw⟩
    · cases P with
      | nil =>
        have hU_pos : 0 < U.card := by omega
        obtain ⟨u, huU⟩ := Finset.card_pos.mp hU_pos
        refine ih (2 * (U.erase u).card + [u].length) ?_ (U.erase u) W [u] rfl
          (List.nodup_singleton u) (List.isChain_singleton u) ?_ ?_ ?_ ?_ ?_ hW_le
        · have hcu : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
          simp only [List.length_singleton]
          omega
        · exact Disjoint.mono_left (Finset.erase_subset u U) hUW
        · simp [Finset.disjoint_singleton_right]
        · simp [Finset.disjoint_singleton_right, Finset.disjoint_left.mp hUW huU]
        · ext x
          simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_univ, iff_true]
          have hx : x ∈ U ∪ ([] : List (Fin n)).toFinset ∪ W := by
            rw [hcover]; exact Finset.mem_univ x
          simp only [Finset.mem_union, List.toFinset_nil, Finset.notMem_empty, or_false] at hx
          by_cases hxu : x = u
          · exact Or.inl (Or.inr hxu)
          · rcases hx with hxU | hxW
            · exact Or.inl (Or.inl ⟨hxu, hxU⟩)
            · exact Or.inr hxW
        · intro x hx w hw
          exact hnoedge x (Finset.mem_of_mem_erase hx) w hw
      | cons v rest =>
        by_cases hex : ∃ u ∈ U, H.Adj v u
        · obtain ⟨u, huU, hvu⟩ := hex
          have hu_not_P : u ∉ v :: rest := by
            intro hmem
            exact Finset.disjoint_left.mp hUP huU (List.mem_toFinset.mpr hmem)
          have hnodup' : (u :: v :: rest).Nodup := List.nodup_cons.mpr ⟨hu_not_P, hP_nodup⟩
          have hchain' : (u :: v :: rest).IsChain H.Adj :=
            List.isChain_cons_cons.mpr ⟨hvu.symm, hP_chain⟩
          refine ih (2 * (U.erase u).card + (u :: v :: rest).length) ?_
            (U.erase u) W (u :: v :: rest) rfl hnodup' hchain' ?_ ?_ ?_ ?_ ?_ hW_le
          · have hcu : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
            have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
            simp only [List.length_cons] at hk ⊢
            omega
          · exact Disjoint.mono_left (Finset.erase_subset u U) hUW
          · rw [Finset.disjoint_left]
            intro x hx hxP
            rw [List.mem_toFinset, List.mem_cons] at hxP
            rcases hxP with rfl | hx_old
            · exact (Finset.notMem_erase x U) hx
            · exact Finset.disjoint_left.mp hUP (Finset.mem_of_mem_erase hx)
                (List.mem_toFinset.mpr hx_old)
          · rw [Finset.disjoint_left]
            intro x hx hxP
            rw [List.mem_toFinset, List.mem_cons] at hxP
            rcases hxP with rfl | hx_old
            · exact Finset.disjoint_left.mp hUW huU hx
            · exact Finset.disjoint_left.mp hWP hx (List.mem_toFinset.mpr hx_old)
          · ext x
            simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_cons,
              Finset.mem_univ, iff_true]
            have hx : x ∈ U ∪ (v :: rest).toFinset ∪ W := by rw [hcover]; exact Finset.mem_univ x
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx
            by_cases hxu : x = u
            · exact Or.inl (Or.inr (Or.inl hxu))
            · rcases hx with (hxU | hxP) | hxW
              · exact Or.inl (Or.inl ⟨hxu, hxU⟩)
              · exact Or.inl (Or.inr (Or.inr hxP))
              · exact Or.inr hxW
          · intro x hx w hw
            exact hnoedge x (Finset.mem_of_mem_erase hx) w hw
        · push Not at hex
          have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hP_nodup).1
          have hnodup' : rest.Nodup := (List.nodup_cons.mp hP_nodup).2
          have hchain' : rest.IsChain H.Adj := hP_chain.tail
          have hv_not_U : v ∉ U := fun hvU ↦
            Finset.disjoint_left.mp hUP hvU (List.mem_toFinset.mpr (List.mem_cons_self ..))
          have hv_not_W : v ∉ W := fun hvW ↦
            Finset.disjoint_left.mp hWP hvW (List.mem_toFinset.mpr (List.mem_cons_self ..))
          refine ih (2 * U.card + rest.length) ?_ U (insert v W) rest rfl hnodup' hchain'
            ?_ ?_ ?_ ?_ ?_ ?_
          · simp only [List.length_cons] at hk
            omega
          · exact Finset.disjoint_insert_right.mpr ⟨hv_not_U, hUW⟩
          · rw [Finset.disjoint_left]
            intro x hx hxrest
            exact Finset.disjoint_left.mp hUP hx
              (List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hxrest)))
          · rw [Finset.disjoint_left]
            intro x hx hxrest
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hxW
            · exact hv_not_rest (List.mem_toFinset.mp hxrest)
            · exact Finset.disjoint_left.mp hWP hxW
                (List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hxrest)))
          · ext x
            simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
              Finset.mem_univ, iff_true]
            have hx : x ∈ U ∪ (v :: rest).toFinset ∪ W := by rw [hcover]; exact Finset.mem_univ x
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx
            rcases hx with (hxU | (rfl | hxrest)) | hxW
            · exact Or.inl (Or.inl hxU)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr hxrest)
            · exact Or.inr (Or.inr hxW)
          · intro u hu w hw
            rw [Finset.mem_insert] at hw
            rcases hw with rfl | hwW
            · exact fun huv ↦ hex u hu huv.symm
            · exact hnoedge u hu w hwW
          · rw [Finset.card_insert_of_notMem hv_not_W]
            omega

/-- **DFS deterministic cut-or-path lemma**: if a graph `H : SimpleGraph (Fin n)` contains no path
of length `L`, then there exist disjoint vertex sets `U, W : Finset (Fin n)` each of size
`(n - L) / 2` with no `H`-edges between `U` and `W`. -/
theorem exists_empty_cut_of_no_path {n L : ℕ} {H : SimpleGraph (Fin n)}
    (hno : ¬ ∃ f : Fin (L + 1) ↪ Fin n, pathSubgraph f ≤ H) :
    ∃ U W : Finset (Fin n),
      Disjoint U W ∧ U.card = (n - L) / 2 ∧ W.card = (n - L) / 2 ∧
      ∀ u ∈ U, ∀ w ∈ W, ¬ H.Adj u w :=
  dfs_step_induction hno (2 * (Finset.univ : Finset (Fin n)).card + ([] : List (Fin n)).length)
    Finset.univ ∅ [] rfl List.nodup_nil List.isChain_nil
    (Finset.disjoint_empty_right _)
    (by simp) (by simp) (by simp) (by simp) (Nat.zero_le _)

end DFSLemma

/-! ### Cut Edge Sets and Binomial Law in `G(n, p)` -/

section CutBinomial

/-- The set of unordered pairs `s(u, w)` with `u ∈ U` and `w ∈ W`. -/
def cutEdges {V : Type*} (U W : Finset V) : Set (Sym2 V) :=
  {e | ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)}

/-- Definitional unfolding of `cutEdges`. -/
theorem cutEdges_def {V : Type*} (U W : Finset V) :
    cutEdges U W = {e | ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)} := by
  rw [cutEdges]

@[simp]
theorem mem_cutEdges_iff {V : Type*} {U W : Finset V} {e : Sym2 V} :
    e ∈ cutEdges U W ↔ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w) :=
  Iff.rfl

/-- For disjoint vertex sets `U` and `W`, every pair in `cutEdges U W` is non-diagonal. -/
theorem cutEdges_subset_compl_diagSet {V : Type*} {U W : Finset V} (hUW : Disjoint U W) :
    cutEdges U W ⊆ Sym2.diagSetᶜ := by
  intro e he hdiag
  rcases he with ⟨u, hu, w, hw, rfl⟩
  have heq : u = w := by simpa using hdiag
  exact Finset.disjoint_left.mp hUW hu (heq ▸ hw)

/-- For disjoint vertex sets `U` and `W`, `cutEdges U W` has cardinality `U.card * W.card`. -/
theorem ncard_cutEdges {V : Type*} {U W : Finset V} (hUW : Disjoint U W) :
    (cutEdges U W).ncard = U.card * W.card := by
  let g : (U ×ˢ W : Finset (V × V)) → Sym2 V := fun x ↦ s(x.1.1, x.1.2)
  have hrange : cutEdges U W = Set.range g := by
    ext e
    simp only [mem_cutEdges_iff, Set.mem_range, Subtype.exists, Finset.mem_product, Prod.exists, g]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩; exact ⟨u, w, ⟨hu, hw⟩, rfl⟩
    · rintro ⟨u, w, ⟨hu, hw⟩, rfl⟩; exact ⟨u, hu, w, hw, rfl⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨u₁, w₁⟩, h1⟩ ⟨⟨u₂, w₂⟩, h2⟩ heq
    rw [Finset.mem_product] at h1 h2
    dsimp only [g] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp hUW h1.1 h2.2).elim
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_product]

/-- Under `SimpleGraph.binomialRandom V p`, the number of edges falling in any non-diagonal set
`E ⊆ Sym2.diagSetᶜ` follows the binomial distribution `Bin(E.ncard, p)`. -/
theorem hasLaw_ncard_edgeSet_inter_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    {E : Set (Sym2 V)} (hE : E ⊆ Sym2.diagSetᶜ) :
    ProbabilityTheory.HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ E).ncard)
      (ProbabilityTheory.binomial E.ncard p) (SimpleGraph.binomialRandom V p) := by
  have _ : Countable (SimpleGraph V) := by classical exact Finite.to_countable
  have hmeas : Measurable (fun G : SimpleGraph V ↦ (G.edgeSet ∩ E).ncard) :=
    measurable_of_countable _
  have hmeas_from : Measurable (SimpleGraph.fromEdgeSet (V := V)) := by
    classical
    have _ : Countable (Set (Sym2 V)) := Finite.to_countable
    exact measurable_of_countable _
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hcomp :
      (fun G : SimpleGraph V ↦ (G.edgeSet ∩ E).ncard) ∘ SimpleGraph.fromEdgeSet =
        Set.ncard ∘ (fun S : Set (Sym2 V) ↦ S ∩ E) := by
    funext S
    simp only [Function.comp_apply, SimpleGraph.edgeSet_fromEdgeSet]
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨heS, _⟩, heE⟩ ↦ ⟨heS, heE⟩, fun ⟨heS, heE⟩ ↦ ⟨⟨heS, hE heE⟩, heE⟩⟩
  have hmap :
      (SimpleGraph.binomialRandom V p).map (fun G : SimpleGraph V ↦ (G.edgeSet ∩ E).ncard) =
        (ProbabilityTheory.setBernoulli E p).map Set.ncard := by
    rw [SimpleGraph.binomialRandom_eq_map, Measure.map_map hmeas hmeas_from, hcomp]
    have hmeas_ncard : Measurable (Set.ncard (α := Sym2 V)) := by
      classical
      have _ : Countable (Set (Sym2 V)) := Finite.to_countable
      exact measurable_of_countable _
    rw [← Measure.map_map hmeas_ncard (ProbabilityTheory.measurable_inter_const E),
      ProbabilityTheory.map_inter_setBernoulli, Set.inter_eq_right.mpr hE]
  rw [hmap]
  have hfin : E.Finite := Set.toFinite E
  have hmeas_ncard : Measurable (Set.ncard (α := Sym2 V)) := by
    classical
    have _ : Countable (Set (Sym2 V)) := Finite.to_countable
    exact measurable_of_countable _
  have _ : IsProbabilityMeasure ((ProbabilityTheory.setBernoulli E p).map Set.ncard) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_ncard.aemeasurable).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [ProbabilityTheory.map_ncard_setBernoulli_real_singleton hfin p k,
    ProbabilityTheory.binomial_real_singleton]

/-- Under `SimpleGraph.binomialRandom V p`, for disjoint vertex sets `U, W : Finset V`, the number
of edges between `U` and `W` follows `Bin(U.card * W.card, p)`. -/
theorem hasLaw_ncard_cutEdges_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    {U W : Finset V} (hUW : Disjoint U W) :
    ProbabilityTheory.HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ cutEdges U W).ncard)
      (ProbabilityTheory.binomial (U.card * W.card) p) (SimpleGraph.binomialRandom V p) := by
  simpa only [ncard_cutEdges hUW] using
    hasLaw_ncard_edgeSet_inter_binomialRandom p (cutEdges_subset_compl_diagSet hUW)

end CutBinomial

/-! ### Greedy Path Peeling and Proposition 3.1 -/

section PathPacking

/-- **Deterministic greedy path peeling**: if every disjoint pair `U, W : Finset (Fin n)` of size
`(n - L) / 2` has strictly more than `m * L` edges of `G` between them, then `G` contains `m`
edge-disjoint paths each of length `L`. -/
theorem exists_edgeDisjoint_paths_of_cut_lower_bound {n m L : ℕ} {G : SimpleGraph (Fin n)}
    (hcut : ∀ U W : Finset (Fin n),
      Disjoint U W → U.card = (n - L) / 2 → W.card = (n - L) / 2 →
      m * L < (G.edgeSet ∩ cutEdges U W).ncard) :
    ∃ f : Fin m → (Fin (L + 1) ↪ Fin n),
      (∀ j, pathSubgraph (f j) ≤ G) ∧
      Pairwise (Disjoint on fun j ↦ pathSubgraph (f j)) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    have hcut_prev : ∀ U W : Finset (Fin n),
        Disjoint U W → U.card = (n - L) / 2 → W.card = (n - L) / 2 →
        m * L < (G.edgeSet ∩ cutEdges U W).ncard := by
      intro U W hUW hU hW
      exact lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.le_succ m)) (hcut U W hUW hU hW)
    obtain ⟨f, hfle, hfdisj⟩ := ih hcut_prev
    set H : SimpleGraph (Fin n) := G \ ⨆ j : Fin m, pathSubgraph (f j)
    have hex_next : ∃ g : Fin (L + 1) ↪ Fin n, pathSubgraph g ≤ H := by
      by_contra hno
      obtain ⟨U, W, hUW, hU, hW, hno_H⟩ := exists_empty_cut_of_no_path hno
      have hsub : G.edgeSet ∩ cutEdges U W ⊆ ⋃ j : Fin m, (pathSubgraph (f j)).edgeSet := by
        intro e ⟨heG, heCut⟩
        by_contra hnot
        rw [Set.mem_iUnion] at hnot
        push Not at hnot
        rcases heCut with ⟨u, hu, w, hw, rfl⟩
        have hHuw : H.Adj u w := by
          rw [SimpleGraph.sdiff_adj, SimpleGraph.iSup_adj]
          exact ⟨heG, fun ⟨j, hj⟩ ↦ hnot j hj⟩
        exact hno_H u hu w hw hHuw
      have hcard_le : (G.edgeSet ∩ cutEdges U W).ncard ≤ m * L := by
        calc
          (G.edgeSet ∩ cutEdges U W).ncard
              ≤ (⋃ j : Fin m, (pathSubgraph (f j)).edgeSet).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.ncard := by
                classical
                have hfin : ∀ j : Fin m, (pathSubgraph (f j)).edgeSet.Finite :=
                  fun _ ↦ Set.toFinite _
                rw [Set.ncard_eq_toFinset_card' _, Set.toFinset_iUnion]
                calc
                  (Finset.univ.biUnion fun j : Fin m ↦ (pathSubgraph (f j)).edgeSet.toFinset).card
                      ≤ ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.toFinset.card :=
                        Finset.card_biUnion_le
                  _ = ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.ncard := by
                        simp_rw [← Set.ncard_eq_toFinset_card']
          _ = ∑ _j : Fin m, L := by simp_rw [ncard_edgeSet_pathSubgraph]
          _ = m * L := by simp
      have hlt := hcut U W hUW hU hW
      have hm_le : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
      omega
    obtain ⟨g, hgle⟩ := hex_next
    have hgG : pathSubgraph g ≤ G := hgle.trans sdiff_le
    have hg_disj : ∀ j : Fin m, Disjoint (pathSubgraph g) (pathSubgraph (f j)) := by
      intro j
      rw [SimpleGraph.disjoint_left]
      intro u v huv hfj
      have hH := hgle huv
      rw [SimpleGraph.sdiff_adj, SimpleGraph.iSup_adj] at hH
      exact hH.2 ⟨j, hfj⟩
    let f' : Fin (m + 1) → (Fin (L + 1) ↪ Fin n) := Fin.snoc f g
    refine ⟨f', ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa only [f', Fin.snoc_last] using hgG
      · simpa only [f', Fin.snoc_castSucc] using hfle j
    · intro k l hkl
      change Disjoint (pathSubgraph (f' k)) (pathSubgraph (f' l))
      refine Fin.lastCases ?_ (fun i ↦ ?_) k hkl
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) l
        simpa only [f', Fin.snoc_last, Fin.snoc_castSucc] using hg_disj j
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_) l
        · simpa only [f', Fin.snoc_castSucc, Fin.snoc_last] using (hg_disj i).symm
        · have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.castSucc h)
          simpa only [f', Fin.snoc_castSucc] using hfdisj hij'

/-- **Uniform balanced-cut concentration in `G(n, p)`**: whenever `1000 / n ≤ p n` eventually,
asymptotically almost surely every pair of disjoint vertex subsets `U, W ⊆ Fin n` of size
`s = (n - n / 16) / 2` has strictly more than `(1 / 2) * s ^ 2 * p n` edges between them. -/
theorem tendsto_cut_lower_bound_binomialRandom {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (1000 : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∀ U W : Finset (Fin n),
              Disjoint U W → U.card = (n - n / 16) / 2 → W.card = (n - n / 16) / 2 →
              (1 / 2 : ℝ) * (((n - n / 16) / 2 : ℕ) : ℝ) ^ 2 * (p n : ℝ) <
                ((G.edgeSet ∩ cutEdges U W).ncard : ℝ)})
      Filter.atTop (nhds 1) := by
  have hN32 : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ n :=
    Filter.eventually_atTop.mpr ⟨32, fun _ h ↦ h⟩
  have hlog4_le : Real.log (4 : ℝ) ≤ 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
      have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc
      Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4_le
      _ = 2 := Real.log_exp 2
  have hlower_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.exp (-(18 : ℝ) * (n : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ U W : Finset (Fin n),
                Disjoint U W → U.card = (n - n / 16) / 2 → W.card = (n - n / 16) / 2 →
                (1 / 2 : ℝ) * (((n - n / 16) / 2 : ℕ) : ℝ) ^ 2 * (p n : ℝ) <
                  ((G.edgeSet ∩ cutEdges U W).ncard : ℝ)} := by
    filter_upwards [hp, hN32] with n hpn hn32
    set s : ℕ := (n - n / 16) / 2
    set E : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) |
        ∀ U W : Finset (Fin n),
          Disjoint U W → U.card = s → W.card = s →
          (1 / 2 : ℝ) * (s : ℝ) ^ 2 * (p n : ℝ) < ((G.edgeSet ∩ cutEdges U W).ncard : ℝ)}
    have hcount : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
    have hcompl_prob :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real E =
          1 - (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ := by
      rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas]; ring
    let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun q ↦ Disjoint q.1 q.2 ∧ q.1.card = s ∧ q.2.card = s
    let bad : Finset (Fin n) × Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun q ↦
      {G : SimpleGraph (Fin n) |
        ((G.edgeSet ∩ cutEdges q.1 q.2).ncard : ℝ) ≤ (1 / 2 : ℝ) * (s : ℝ) ^ 2 * (p n : ℝ)}
    have hsub : Eᶜ ⊆ ⋃ q ∈ pairs, bad q := by
      intro G hG
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, E] at hG
      rcases hG with ⟨U, W, hUW, hU, hW, hle⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (U, W), hUW, hU, hW⟩) hle
    have hbad_le : ∀ q ∈ pairs,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real (bad q) ≤
          Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hUW, hU, hW⟩
      have hlaw := hasLaw_ncard_cutEdges_binomialRandom (V := Fin n) (p n) hUW
      have hchern := (chernoff_binomial_bounds hlaw).1 (1 / 2) (by norm_num) (by norm_num)
      have hprod : ((q.1.card * q.2.card : ℕ) : ℝ) * (p n : ℝ) = (s : ℝ) ^ 2 * (p n : ℝ) := by
        rw [hU, hW, Nat.cast_mul]; ring
      have h1 : (1 - (1 / 2 : ℝ)) * (((q.1.card * q.2.card : ℕ) : ℝ) * (p n : ℝ)) =
          (1 / 2 : ℝ) * (s : ℝ) ^ 2 * (p n : ℝ) := by
        rw [hprod]; ring
      have h2 : -(((q.1.card * q.2.card : ℕ) : ℝ) * (p n : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 =
          -(s : ℝ) ^ 2 * (p n : ℝ) / 8 := by
        rw [hprod]; ring
      simpa only [bad, h1, h2] using hchern.2
    have hcard_pairs : (pairs.card : ℝ) ≤ (4 : ℝ) ^ n := by
      have hle : pairs.card ≤ Fintype.card (Finset (Fin n) × Finset (Fin n)) :=
        Finset.card_le_univ pairs
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at hle
      have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by
        rw [← mul_pow]; norm_num
      rw [h4] at hle
      exact_mod_cast hle
    have hunion :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ ≤
          (4 : ℝ) ^ n * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) := by
      calc
        (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ
            ≤ (SimpleGraph.binomialRandom (Fin n) (p n)).real (⋃ q ∈ pairs, bad q) :=
              MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
        _ ≤ ∑ q ∈ pairs, (SimpleGraph.binomialRandom (Fin n) (p n)).real (bad q) :=
              MeasureTheory.measureReal_biUnion_finset_le pairs bad
        _ ≤ ∑ _q ∈ pairs, Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) :=
              Finset.sum_le_sum hbad_le
        _ = (pairs.card : ℝ) * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ n * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right hcard_pairs (Real.exp_pos _).le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hs_ge : (7 / 16 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
      have hdiv16 : ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
        have hnat : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
        have hreal : (16 : ℝ) * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hsub_ge : (15 / 16 : ℝ) * (n : ℝ) ≤ ((n - n / 16 : ℕ) : ℝ) := by
        have hle_n : n / 16 ≤ n := Nat.div_le_self n 16
        rw [Nat.cast_sub hle_n]
        linarith
      have hs_nat : n - n / 16 ≤ 2 * s + 1 := by omega
      have hs_real : ((n - n / 16 : ℕ) : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast hs_nat
      have hn32_r : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
      linarith
    have hexp_arg : (20 : ℝ) * (n : ℝ) ≤ (s : ℝ) ^ 2 * (p n : ℝ) / 8 := by
      have hs2 : (49 / 256 : ℝ) * (n : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hs_ge 2
        nlinarith
      have hprod : (49 / 256 : ℝ) * 1000 * (n : ℝ) ≤ (s : ℝ) ^ 2 * (p n : ℝ) := by
        calc
          (49 / 256 : ℝ) * 1000 * (n : ℝ)
              = ((49 / 256 : ℝ) * (n : ℝ) ^ 2) * ((1000 : ℝ) / (n : ℝ)) := by
                field_simp [hn_pos.ne']
          _ ≤ (s : ℝ) ^ 2 * (p n : ℝ) :=
                mul_le_mul hs2 hpn (by positivity) (by positivity)
      linarith
    have h4_exp : (4 : ℝ) ^ n ≤ Real.exp ((2 : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hprod_exp :
        (4 : ℝ) ^ n * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) ≤
          Real.exp (-(18 : ℝ) * (n : ℝ)) := by
      calc
        (4 : ℝ) ^ n * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8)
            ≤ Real.exp ((2 : ℝ) * (n : ℝ)) * Real.exp (-(s : ℝ) ^ 2 * (p n : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right h4_exp (Real.exp_pos _).le
        _ = Real.exp ((2 : ℝ) * (n : ℝ) + -(s : ℝ) ^ 2 * (p n : ℝ) / 8) :=
              (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(18 : ℝ) * (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
    rw [hcompl_prob]
    linarith [hunion.trans hprod_exp]
  have hupper_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∀ U W : Finset (Fin n),
              Disjoint U W → U.card = (n - n / 16) / 2 → W.card = (n - n / 16) / 2 →
              (1 / 2 : ℝ) * (((n - n / 16) / 2 : ℕ) : ℝ) ^ 2 * (p n : ℝ) <
                ((G.edgeSet ∩ cutEdges U W).ncard : ℝ)} ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one
  have htend_exp :
      Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(18 : ℝ) * (n : ℝ))) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(18 : ℝ) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_exp tendsto_const_nhds
    hlower_ev hupper_ev

/-- **Explicit-constant edge-disjoint path packing in `G(n, p)`**: whenever `1000 / n ≤ p n`
eventually, asymptotically almost surely `G(n, p)` contains `⌊n * p n⌋₊` edge-disjoint paths each
of length `n / 16`. -/
theorem tendsto_edgeDisjoint_paths_binomialRandom {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (1000 : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∃ f : Fin ⌊(n : ℝ) * (p n : ℝ)⌋₊ → (Fin (n / 16 + 1) ↪ Fin n),
              (∀ j, pathSubgraph (f j) ≤ G) ∧
              Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))})
      Filter.atTop (nhds 1) := by
  have hN32 : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ n :=
    Filter.eventually_atTop.mpr ⟨32, fun _ h ↦ h⟩
  have hlower_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∀ U W : Finset (Fin n),
              Disjoint U W → U.card = (n - n / 16) / 2 → W.card = (n - n / 16) / 2 →
              (1 / 2 : ℝ) * (((n - n / 16) / 2 : ℕ) : ℝ) ^ 2 * (p n : ℝ) <
                ((G.edgeSet ∩ cutEdges U W).ncard : ℝ)} ≤
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∃ f : Fin ⌊(n : ℝ) * (p n : ℝ)⌋₊ → (Fin (n / 16 + 1) ↪ Fin n),
              (∀ j, pathSubgraph (f j) ≤ G) ∧
              Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))} := by
    filter_upwards [hp, hN32] with n hpn hn32
    refine MeasureTheory.measureReal_mono fun G hG ↦ ?_
    refine exists_edgeDisjoint_paths_of_cut_lower_bound fun U W hUW hU hW ↦ ?_
    have hlt := hG U W hUW hU hW
    set m : ℕ := ⌊(n : ℝ) * (p n : ℝ)⌋₊
    set L : ℕ := n / 16
    set s : ℕ := (n - L) / 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_nonneg : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
    have hm_le : (m : ℝ) ≤ (n : ℝ) * (p n : ℝ) := Nat.floor_le (by positivity)
    have hL_le : (L : ℝ) ≤ (n : ℝ) / 16 := by
      have hnat : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
      have hreal : (16 : ℝ) * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hs_ge : (7 / 16 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
      have hle_n : n / 16 ≤ n := Nat.div_le_self n 16
      have hsub_ge : (15 / 16 : ℝ) * (n : ℝ) ≤ ((n - L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle_n]
        linarith
      have hs_nat : n - L ≤ 2 * s + 1 := by omega
      have hs_real : ((n - L : ℕ) : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast hs_nat
      have hn32_r : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
      linarith
    have hml_le : ((m * L : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (s : ℝ) ^ 2 * (p n : ℝ) := by
      rw [Nat.cast_mul]
      have h1 : (m : ℝ) * (L : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by
        calc
          (m : ℝ) * (L : ℝ) ≤ ((n : ℝ) * (p n : ℝ)) * ((n : ℝ) / 16) :=
            mul_le_mul hm_le hL_le (Nat.cast_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by ring
      have h2 : (49 / 256 : ℝ) * (n : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hs_ge 2
        nlinarith
      have h3 : (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) ≤
          (1 / 2 : ℝ) * (s : ℝ) ^ 2 * (p n : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      exact h1.trans h3
    have hlt_real : ((m * L : ℕ) : ℝ) < ((G.edgeSet ∩ cutEdges U W).ncard : ℝ) :=
      lt_of_le_of_lt hml_le hlt
    exact_mod_cast hlt_real
  have hupper_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∃ f : Fin ⌊(n : ℝ) * (p n : ℝ)⌋₊ → (Fin (n / 16 + 1) ↪ Fin n),
              (∀ j, pathSubgraph (f j) ≤ G) ∧
              Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))} ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_cut_lower_bound_binomialRandom hp) tendsto_const_nhds hlower_ev hupper_ev

/-- **Proposition 3.1 (edge-disjoint linear-length path packing)**: there exist absolute constants
`C > 0`, `c₁ > 0`, and `c₂ > 0` such that if `p : ℕ → unitInterval` satisfies `C / n ≤ p n`
eventually, then asymptotically almost surely `G(n, p)` contains `⌊c₁ * n * p n⌋₊` edge-disjoint
paths each of length `⌊c₂ * n⌋₊`. -/
theorem prop_edgeDisjoint_paths :
    ∃ C : ℝ, 0 < C ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n : ℕ ↦
            (SimpleGraph.binomialRandom (Fin n) (p n)).real
              {G : SimpleGraph (Fin n) |
                ∃ f : Fin ⌊c₁ * (n : ℝ) * (p n : ℝ)⌋₊ →
                  (Fin (⌊c₂ * (n : ℝ)⌋₊ + 1) ↪ Fin n),
                  (∀ j, pathSubgraph (f j) ≤ G) ∧
                  Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))})
          Filter.atTop (nhds 1) := by
  refine ⟨1000, by norm_num, 1, by norm_num, 1 / 16, by norm_num, fun p hp ↦ ?_⟩
  have heq : ∀ n : ℕ, ⌊(1 / 16 : ℝ) * (n : ℝ)⌋₊ = n / 16 := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    have hdiv : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
    have hlt : n < 16 * (n / 16 + 1) := by omega
    have h1 : (16 : ℝ) * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
    have h2 : (n : ℝ) < (16 : ℝ) * (((n / 16 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    constructor <;> linarith
  have hfun :
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∃ f : Fin ⌊(1 : ℝ) * (n : ℝ) * (p n : ℝ)⌋₊ →
              (Fin (⌊(1 / 16 : ℝ) * (n : ℝ)⌋₊ + 1) ↪ Fin n),
              (∀ j, pathSubgraph (f j) ≤ G) ∧
              Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))}) =
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∃ f : Fin ⌊(n : ℝ) * (p n : ℝ)⌋₊ → (Fin (n / 16 + 1) ↪ Fin n),
              (∀ j, pathSubgraph (f j) ≤ G) ∧
              Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))}) := by
    funext n
    have h1 : ⌊(1 : ℝ) * (n : ℝ) * (p n : ℝ)⌋₊ = ⌊(n : ℝ) * (p n : ℝ)⌋₊ := by rw [one_mul]
    rw [h1, heq n]
  rw [hfun]
  exact tendsto_edgeDisjoint_paths_binomialRandom hp

end PathPacking

end Papers.arxiv_2210_02301
