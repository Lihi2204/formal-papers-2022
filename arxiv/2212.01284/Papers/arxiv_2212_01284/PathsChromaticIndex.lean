module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_01284.ChromaticIndexMixed
public import Papers.arxiv_2212_01284.PathsChromaticNumber

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Chromatic Index Vulnerability of Path Graphs

Exact formulas for the chromatic index edge, vertex, and mixed removal parameters on path graphs
`SimpleGraph.pathGraph n`, together with line-graph coloring preliminaries, following Grace Mulry,
Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`, §§3.1–3.3).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- `chromaticNumber_lineGraph_le_one_iff`,
  `two_mul_card_edgeFinset_le_card_of_lineGraph_le_one`,
  `chromaticNumber_lineGraph_pathGraph_le_two`.
- `chromaticIndexEdgeRemoval_pathGraph` (§3.1, `\label{ciekpaths}`).
- `chromaticIndexVertexRemoval_pathGraph` (§3.2, `\label{civk paths}`).
- `chromaticIndexMixedRemoval_pathGraph`, `chromaticIndexMixedRemoval_pathGraph_int`,
  `chromaticIndexMixedRemoval_pathGraph_six_counterexample` (§3.3, `\label{cimkpaths}`).

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §3.1 (`\label{ciekpaths}`): `chromaticIndexEdgeRemoval_pathGraph`.
- §3.2 (`\label{civk paths}`): `chromaticIndexVertexRemoval_pathGraph`.
- §3.3 (`\label{cimkpaths}`): `chromaticIndexMixedRemoval_pathGraph` and
  `chromaticIndexMixedRemoval_pathGraph_int`.

## Formalization notes

- **Overlapping piecewise conditions in `\label{cimkpaths}` (`arXiv:2212.01284v1`, §3.3)**: The
  displayed cases `k = 1` and `k ≥ 2 ∨ n ≤ 3j + 2` overlap when `k = 1` and `n ≤ 3j + 2`, where
  the proof establishes that the parameter equals `0` (while integer `⌊(n - 3j - 1) / 2⌋` can be
  negative, e.g. `-1` at `n = 3j`). Both `chromaticIndexMixedRemoval_pathGraph` and
  `chromaticIndexMixedRemoval_pathGraph_int` make the case conditions disjoint.
-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-! ### Line-graph preliminaries -/

section Preliminaries

private lemma exists_adj_of_mem_edge {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {v : V}
    (he : e ∈ G.edgeSet) (hv : v ∈ e) : ∃ w, e = s(v, w) ∧ G.Adj v w := by
  induction e with
  | h a b =>
    rw [mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, rfl, he⟩
    · exact ⟨a, Sym2.eq_swap, he.symm⟩

/-- A graph `G` has line-graph chromatic number (chromatic index) at most `1` if and only if
every vertex of `G` has at most one neighbor. -/
theorem chromaticNumber_lineGraph_le_one_iff {V : Type*} (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ 1 ↔ ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, chromaticNumber_le_iff_colorable, colorable_one_iff]
  constructor
  · intro hbot v w₁ w₂ hw₁ hw₂
    by_contra hne
    let e₁ : G.edgeSet := ⟨s(v, w₁), hw₁⟩
    let e₂ : G.edgeSet := ⟨s(v, w₂), hw₂⟩
    have he : e₁ ≠ e₂ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
    have hadj : G.lineGraph.Adj e₁ e₂ :=
      lineGraph_adj_iff_exists.mpr ⟨he, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩
    rw [hbot] at hadj; exact hadj
  · intro h
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [bot_adj, iff_false]
    intro hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    obtain ⟨w₁, h₁eq, hw₁⟩ := exists_adj_of_mem_edge he₁ hv₁
    obtain ⟨w₂, h₂eq, hw₂⟩ := exists_adj_of_mem_edge he₂ hv₂
    exact hne (Subtype.ext (by dsimp only; rw [h₁eq, h₂eq, h v w₁ w₂ hw₁ hw₂]))

/-- If `G.lineGraph.chromaticNumber ≤ 1`, then `2 * G.edgeFinset.card ≤ Fintype.card V`. -/
theorem two_mul_card_edgeFinset_le_card_of_lineGraph_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.lineGraph.chromaticNumber ≤ 1) :
    2 * G.edgeFinset.card ≤ Fintype.card V := by
  have huniq := (chromaticNumber_lineGraph_le_one_iff G).mp h
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, 1 := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      exact huniq v w₁ w₂ ((G.mem_neighborFinset v w₁).mp hw₁) ((G.mem_neighborFinset v w₂).mp hw₂)
    _ = Fintype.card V := by simp

private def sym2MinVal {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦ min u.val v.val, fun u v ↦ Nat.min_comm u.val v.val⟩

@[simp]
private lemma sym2MinVal_mk {n : ℕ} (u v : Fin n) :
    sym2MinVal s(u, v) = min u.val v.val := rfl

private def pathGraphLineColoringTwo (n : ℕ) : (pathGraph n).lineGraph.Coloring (Fin 2) :=
  Coloring.mk (fun e ↦ ⟨sym2MinVal e.val % 2, Nat.mod_lt _ (by omega)⟩) fun {e₁ e₂} hadj heq ↦ by
    obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
    have hmod : sym2MinVal e₁.val % 2 = sym2MinVal e₂.val % 2 := congrArg Fin.val heq
    obtain ⟨u₁, h₁eq, hu₁⟩ := exists_adj_of_mem_edge e₁.2 hw₁
    obtain ⟨u₂, h₂eq, hu₂⟩ := exists_adj_of_mem_edge e₂.2 hw₂
    have hu12v : u₁.val ≠ u₂.val := fun hv ↦
      hne (Subtype.ext (by rw [h₁eq, h₂eq, Fin.ext hv]))
    rw [h₁eq, h₂eq, sym2MinVal_mk, sym2MinVal_mk] at hmod
    rw [pathGraph_adj] at hu₁ hu₂
    omega

@[simp]
private lemma pathGraphLineColoringTwo_val (n : ℕ) (e : (pathGraph n).edgeSet) :
    (pathGraphLineColoringTwo n e).val = sym2MinVal e.val % 2 := rfl

/-- Every path graph `pathGraph n` has line-graph chromatic number (chromatic index) at most `2`. -/
theorem chromaticNumber_lineGraph_pathGraph_le_two (n : ℕ) :
    (pathGraph n).lineGraph.chromaticNumber ≤ 2 := by
  have hcol : (pathGraph n).lineGraph.Colorable 2 := ⟨pathGraphLineColoringTwo n⟩
  simpa using hcol.chromaticNumber_le

private lemma ncard_odd_fin_ci (m : ℕ) :
    ({u : Fin m | u.val % 2 = 1} : Set (Fin m)).ncard = m / 2 := by
  let f : Fin (m / 2) → Fin m := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  have hf : Function.Injective f := fun i j hij ↦ by
    have hval : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val hij; ext; omega
  have hrange : Set.range f = {u : Fin m | u.val % 2 = 1} := by
    ext u; simp only [Set.mem_range, f]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨i, rfl⟩; change (2 * i.val + 1) % 2 = 1; omega
    · have hu' : u.val % 2 = 1 := hu
      exact ⟨⟨u.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective hf, Nat.card_fin]

private lemma ncard_mod_three_two_fin (m : ℕ) :
    ({u : Fin m | u.val % 3 = 2} : Set (Fin m)).ncard = m / 3 := by
  let f : Fin (m / 3) → Fin m := fun i ↦ ⟨3 * i.val + 2, by omega⟩
  have hf : Function.Injective f := fun i j hij ↦ by
    have hval : 3 * i.val + 2 = 3 * j.val + 2 := congrArg Fin.val hij; ext; omega
  have hrange : Set.range f = {u : Fin m | u.val % 3 = 2} := by
    ext u; simp only [Set.mem_range, f]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨i, rfl⟩; change (3 * i.val + 2) % 3 = 2; omega
    · have hu' : u.val % 3 = 2 := hu
      exact ⟨⟨u.val / 3, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective hf, Nat.card_fin]

end Preliminaries

/-! ### §§3.1–3.3 Chromatic index vulnerability of `pathGraph n` -/

section ChromaticIndex

/-- For `1 ≤ k`, `chromaticIndexEdgeRemoval (pathGraph n) k` equals `0` if `1 < k` and
`(n - 1) / 2` if `k = 1`. -/
theorem chromaticIndexEdgeRemoval_pathGraph {n k : ℕ} (hk : 1 ≤ k) :
    chromaticIndexEdgeRemoval (pathGraph n) k = if 1 < k then 0 else (n - 1) / 2 := by
  split_ifs with h
  · rw [chromaticIndexEdgeRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_pathGraph_le_two n).trans (by exact_mod_cast h)
  · obtain rfl : k = 1 := by omega
    apply le_antisymm
    · have hle := chromaticIndexEdgeRemoval_le_ncard_compl_colorSet (k := 1)
        (pathGraphLineColoringTwo n) {(0 : Fin 2)} (Set.finite_singleton _) (by simp)
      have himg : (Subtype.val '' (pathGraphLineColoringTwo n ⁻¹' {(0 : Fin 2)}ᶜ) :
          Set (Sym2 (Fin n))) = pathGraphEdgeEmb n '' {i : Fin (n - 1) | i.val % 2 = 1} := by
        ext e
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
          Subtype.exists, Fin.ext_iff, pathGraphLineColoringTwo_val, Fin.val_zero]
        constructor
        · rintro ⟨e', he', hmod, rfl⟩
          have hefin : e' ∈ (pathGraph n).edgeFinset := mem_edgeFinset.mpr he'
          rw [edgeFinset_pathGraph, Finset.mem_map] at hefin
          obtain ⟨i, _, rfl⟩ := hefin
          refine ⟨i, ?_, rfl⟩
          rw [pathGraphEdgeEmb_apply, sym2MinVal_mk] at hmod
          dsimp only at hmod
          change i.val % 2 = 1
          omega
        · rintro ⟨i, hi, rfl⟩
          have he' : pathGraphEdgeEmb n i ∈ (pathGraph n).edgeSet := by
            rw [← mem_edgeFinset, edgeFinset_pathGraph, Finset.mem_map]
            exact ⟨i, Finset.mem_univ i, rfl⟩
          refine ⟨pathGraphEdgeEmb n i, he', ?_, rfl⟩
          have hi' : i.val % 2 = 1 := hi
          rw [pathGraphEdgeEmb_apply, sym2MinVal_mk]
          dsimp only
          omega
      rw [himg, Set.ncard_image_of_injective _ (pathGraphEdgeEmb n).injective,
        ncard_odd_fin_ci] at hle
      exact hle
    · refine le_chromaticIndexEdgeRemoval_of_forall fun E' hE' ↦ ?_
      classical
      rw [isChromaticIndexEdgeRemovalSet_iff, Nat.cast_one] at hE'
      let S₀ : Set (Fin n) := ∅
      have hlg : (((pathGraph n).deleteEdges E').induce S₀ᶜ).lineGraph.chromaticNumber ≤ 1 := by
        have hiso := (induceUnivIso ((pathGraph n).deleteEdges E')).lineGraph
        rw [show S₀ᶜ = Set.univ from Set.compl_empty, chromaticNumber_congr hiso]
        exact hE'.2
      have hcard := two_mul_card_edgeFinset_le_card_of_lineGraph_le_one hlg
      have hdrop := sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges S₀ E'
      have hfintype : Fintype.card ↑S₀ᶜ = n := by simp [S₀]
      rw [hfintype] at hcard
      rw [Set.ncard_empty] at hdrop
      omega

/-- For `1 ≤ k`, `chromaticIndexVertexRemoval (pathGraph n) k` equals `0` if `1 < k` and `n / 3`
if `k = 1`. -/
theorem chromaticIndexVertexRemoval_pathGraph {n k : ℕ} (hk : 1 ≤ k) :
    chromaticIndexVertexRemoval (pathGraph n) k = if 1 < k then 0 else n / 3 := by
  split_ifs with h
  · rw [chromaticIndexVertexRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_pathGraph_le_two n).trans (by exact_mod_cast h)
  · obtain rfl : k = 1 := by omega
    apply le_antisymm
    · let V' : Set (Fin n) := {u : Fin n | u.val % 3 = 2}
      have hV' : IsChromaticIndexVertexRemovalSet (pathGraph n) 1 V' := by
        rw [isChromaticIndexVertexRemovalSet_iff, Nat.cast_one,
          chromaticNumber_lineGraph_le_one_iff]
        rintro ⟨v, hv⟩ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h₁ h₂
        change (pathGraph n).Adj v w₁ at h₁
        change (pathGraph n).Adj v w₂ at h₂
        rw [pathGraph_adj] at h₁ h₂
        have hv' : v.val % 3 ≠ 2 := hv
        have hw₁' : w₁.val % 3 ≠ 2 := hw₁
        have hw₂' : w₂.val % 3 ≠ 2 := hw₂
        exact Subtype.ext (Fin.ext (by dsimp only; omega))
      exact (chromaticIndexVertexRemoval_le_ncard hV').trans_eq (ncard_mod_three_two_fin n)
    · refine le_chromaticIndexVertexRemoval_of_forall fun V' hV' ↦ ?_
      classical
      rw [isChromaticIndexVertexRemovalSet_iff, Nat.cast_one] at hV'
      have hlg : (((pathGraph n).deleteEdges ∅).induce V'ᶜ).lineGraph.chromaticNumber ≤ 1 := by
        rwa [deleteEdges_empty]
      have hcard := two_mul_card_edgeFinset_le_card_of_lineGraph_le_one hlg
      have hdrop := sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges V' ∅
      have hfintype : Fintype.card ↑V'ᶜ = n - V'.ncard := by
        rw [Set.fintypeCard_eq_ncard, Set.ncard_compl V' (Set.toFinite V'), Nat.card_fin]
      rw [hfintype] at hcard
      rw [Set.ncard_empty] at hdrop
      omega

/-- For `1 ≤ k` and `j ≤ n / 2`, `chromaticIndexMixedRemoval (pathGraph n) k j` equals `0` when
`2 ≤ k ∨ n ≤ 3 * j + 2`, and `(n - 3 * j - 1) / 2` otherwise. -/
theorem chromaticIndexMixedRemoval_pathGraph {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n / 2) :
    chromaticIndexMixedRemoval (pathGraph n) k j =
      if 2 ≤ k ∨ n ≤ 3 * j + 2 then 0 else (n - 3 * j - 1) / 2 := by
  have hjcard : j ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  split_ifs with h
  · refine chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le ?_ hjcard
    rw [chromaticIndexVertexRemoval_pathGraph hk]
    split_ifs <;> omega
  · push Not at h
    obtain ⟨hk2, hjn⟩ := h
    obtain rfl : k = 1 := by omega
    apply le_antisymm
    · let fV : Fin j → Fin n := fun i ↦ ⟨3 * i.val + 2, by omega⟩
      have hfV : Function.Injective fV := by
        intro a b hab; ext
        have hval : 3 * a.val + 2 = 3 * b.val + 2 := congrArg Fin.val hab
        omega
      let V' : Set (Fin n) := Set.range fV
      have hV'mem : ∀ u : Fin n, u ∈ V' ↔ u.val % 3 = 2 ∧ u.val < 3 * j := by
        intro u
        simp only [V', Set.mem_range, fV]
        constructor
        · rintro ⟨i, rfl⟩
          dsimp only
          exact ⟨by omega, by omega⟩
        · rintro ⟨hmod, hlt⟩
          exact ⟨⟨u.val / 3, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      have hV'card : V'.ncard = j := by rw [Set.ncard_range_of_injective hfV, Nat.card_fin]
      let fE : Fin ((n - 3 * j - 1) / 2) → Sym2 (Fin n) :=
        fun s ↦ pathGraphEdgeEmb n ⟨3 * j + 2 * s.val + 1, by omega⟩
      have hfE : Function.Injective fE := by
        intro a b hab
        have hval : 3 * j + 2 * a.val + 1 = 3 * j + 2 * b.val + 1 :=
          congrArg Fin.val ((pathGraphEdgeEmb n).injective hab)
        ext; omega
      let E' : Set (Sym2 (Fin n)) := Set.range fE
      have hE'sub : E' ⊆ (pathGraph n).edgeSet := by
        rintro e ⟨s, rfl⟩
        rw [← mem_edgeFinset, edgeFinset_pathGraph, Finset.mem_map]
        exact ⟨⟨3 * j + 2 * s.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hE'card : E'.ncard = (n - 3 * j - 1) / 2 := by
        rw [Set.ncard_range_of_injective hfE, Nat.card_fin]
      have hmix : IsChromaticIndexMixedRemovalSet (pathGraph n) 1 j E' := by
        rw [isChromaticIndexMixedRemovalSet_iff, Nat.cast_one]
        refine ⟨hE'sub, V', Set.toFinite V', hV'card, ?_⟩
        rw [chromaticNumber_lineGraph_le_one_iff]
        rintro ⟨v, hv⟩ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h₁ h₂
        by_contra hne
        have hw12 : w₁.val ≠ w₂.val := fun hv12 ↦ hne (Subtype.ext (Fin.ext hv12))
        change ((pathGraph n).deleteEdges E').Adj v w₁ at h₁
        change ((pathGraph n).deleteEdges E').Adj v w₂ at h₂
        rw [deleteEdges_adj, pathGraph_adj] at h₁ h₂
        obtain ⟨hadj₁, hnotE₁⟩ := h₁
        obtain ⟨hadj₂, hnotE₂⟩ := h₂
        have hvV : ¬ (v.val % 3 = 2 ∧ v.val < 3 * j) := fun hc ↦ hv ((hV'mem v).mpr hc)
        have hw₁V : ¬ (w₁.val % 3 = 2 ∧ w₁.val < 3 * j) := fun hc ↦ hw₁ ((hV'mem w₁).mpr hc)
        have hw₂V : ¬ (w₂.val % 3 = 2 ∧ w₂.val < 3 * j) := fun hc ↦ hw₂ ((hV'mem w₂).mpr hc)
        have hvpos : 1 ≤ v.val ∧ v.val + 1 < n := by omega
        by_cases hlt : v.val ≤ 3 * j
        · omega
        · have hleftE : s((⟨v.val - 1, by omega⟩ : Fin n), v) ∉ E' := by
            rcases hadj₁ with h1 | h1
            · have hw₂eq : w₂ = ⟨v.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [← hw₂eq, Sym2.eq_swap]
            · have hw₁eq : w₁ = ⟨v.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [← hw₁eq, Sym2.eq_swap]
          have hrightE : s(v, (⟨v.val + 1, by omega⟩ : Fin n)) ∉ E' := by
            rcases hadj₁ with h1 | h1
            · have hw₁eq : w₁ = ⟨v.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [← hw₁eq]
            · have hw₂eq : w₂ = ⟨v.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [← hw₂eq]
          let r := v.val - 1 - 3 * j
          by_cases hr : r % 2 = 1
          · apply hleftE
            refine ⟨⟨r / 2, by omega⟩, ?_⟩
            dsimp only [fE, pathGraphEdgeEmb_apply]
            have hidx1 : 3 * j + 2 * (r / 2) + 1 = v.val - 1 := by omega
            have hidx2 : 3 * j + 2 * (r / 2) + 1 + 1 = v.val := by omega
            congr 1 <;> exact Fin.ext (by assumption)
          · apply hrightE
            refine ⟨⟨(r + 1) / 2, by omega⟩, ?_⟩
            dsimp only [fE, pathGraphEdgeEmb_apply]
            have hidx1 : 3 * j + 2 * ((r + 1) / 2) + 1 = v.val := by omega
            have hidx2 : 3 * j + 2 * ((r + 1) / 2) + 1 + 1 = v.val + 1 := by omega
            congr 1 <;> exact Fin.ext (by assumption)
      exact (chromaticIndexMixedRemoval_le_ncard hmix).trans_eq hE'card
    · refine le_chromaticIndexMixedRemoval_of_forall hjcard fun E' hE' ↦ ?_
      classical
      rw [isChromaticIndexMixedRemovalSet_iff, Nat.cast_one] at hE'
      obtain ⟨_, V', _, hV'card, hchr⟩ := hE'
      have hcard := two_mul_card_edgeFinset_le_card_of_lineGraph_le_one hchr
      have hdrop := sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges V' E'
      have hfintype : Fintype.card ↑V'ᶜ = n - j := by
        rw [Set.fintypeCard_eq_ncard, Set.ncard_compl V' (Set.toFinite V'), Nat.card_fin, hV'card]
      rw [hfintype] at hcard
      rw [hV'card] at hdrop
      omega

/-- Integer-valued formulation of `chromaticIndexMixedRemoval_pathGraph`, resolving the case
overlap at `k = 1 ∧ n ≤ 3 * j + 2`. -/
theorem chromaticIndexMixedRemoval_pathGraph_int {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n / 2) :
    (chromaticIndexMixedRemoval (pathGraph n) k j : ℤ) =
      if k = 1 ∧ 3 * j + 2 < n then ((n : ℤ) - 3 * j - 1) / 2 else 0 := by
  rw [chromaticIndexMixedRemoval_pathGraph hk hj]
  split_ifs <;> omega

/-- Overlap counterexample on `pathGraph 6`: for `n = 6`, `k = 1`, and `j = 2 ≤ 6 / 2`
(satisfying `6 ≤ 3 * 2 + 2`), `chromaticIndexMixedRemoval (pathGraph 6) 1 2 = 0`, whereas the
`k = 1` branch formula `((6 : ℤ) - 3 * 2 - 1) / 2` evaluates to `-1`. -/
theorem chromaticIndexMixedRemoval_pathGraph_six_counterexample :
    (2 : ℕ) ≤ 6 / 2 ∧
      (6 : ℕ) ≤ 3 * 2 + 2 ∧
      (chromaticIndexMixedRemoval (pathGraph 6) 1 2 : ℤ) = 0 ∧
      (chromaticIndexMixedRemoval (pathGraph 6) 1 2 : ℤ) ≠ ((6 : ℤ) - 3 * 2 - 1) / 2 := by
  rw [chromaticIndexMixedRemoval_pathGraph_int (n := 6) (k := 1) (j := 2) (by decide) (by decide)]
  decide

end ChromaticIndex

end Papers.arxiv_2212_01284
