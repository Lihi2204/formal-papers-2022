module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2212_01284.ChromaticNumberMixed

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Chromatic Number Vulnerability of Path Graphs

Exact formulas for the chromatic number edge, vertex, and mixed removal parameters on path graphs
`SimpleGraph.pathGraph n`, together with path edge-count and edge-drop bounds, following Grace
Mulry, Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`, §§2.1–2.3).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- `edgeSet_ncard_pathGraph`, `chromaticNumber_pathGraph_le_two`,
  `sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges`.
- `chromaticEdgeRemoval_pathGraph` (§2.1, `\label{cnekPath}`).
- `chromaticVertexRemoval_pathGraph` (§2.2, `\label{cnvkpaths}`).
- `chromaticMixedRemoval_pathGraph`, `chromaticMixedRemoval_pathGraph_int`,
  `chromaticMixedRemoval_pathGraph_four_counterexample` (§2.3, `\label{cnmkpaths}`).

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §2.1 (`\label{cnekPath}`): `chromaticEdgeRemoval_pathGraph`.
- §2.2 (`\label{cnvkpaths}`): `chromaticVertexRemoval_pathGraph`.
- §2.3 (`\label{cnmkpaths}`): `chromaticMixedRemoval_pathGraph` and
  `chromaticMixedRemoval_pathGraph_int`.

## Formalization notes

- **Statement discrepancy in `\label{cnmkpaths}` (`arXiv:2212.01284v1`, §2.3)**: For `k = 1` and
  `0 ≤ j ≤ ⌊n / 2⌋`, the source displays `n - 1 - 2j` and writes `0 = n - 1 - 2j` in Case 2
  (`j = ⌊n / 2⌋`). When `n ≥ 2` is even and `j = n / 2`, integer arithmetic gives
  `n - 1 - 2j = -1`, whereas removing the `n / 2` odd-indexed vertices removes all `n - 1` edges
  so the parameter equals `0`. Both `chromaticMixedRemoval_pathGraph` and
  `chromaticMixedRemoval_pathGraph_int` guard the boundary `n ≤ 2 * j` explicitly.
-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-! ### Path graph edge count, coloring, and edge-drop bounds -/

section Preliminaries

/-- The path graph `pathGraph n` on `n` vertices has `n - 1` edges in `edgeSet`. -/
theorem edgeSet_ncard_pathGraph (n : ℕ) : (pathGraph n).edgeSet.ncard = n - 1 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_pathGraph]

private def pathGraphColoringTwo (n : ℕ) : (pathGraph n).Coloring (Fin 2) :=
  Coloring.mk (fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} hadj heq ↦ by
    rw [pathGraph_adj] at hadj
    have hval : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    omega

@[simp]
private lemma pathGraphColoringTwo_val (n : ℕ) (u : Fin n) :
    (pathGraphColoringTwo n u).val = u.val % 2 := rfl

/-- Every path graph `pathGraph n` has chromatic number at most `2`. -/
theorem chromaticNumber_pathGraph_le_two (n : ℕ) : (pathGraph n).chromaticNumber ≤ 2 := by
  have hcol : (pathGraph n).Colorable 2 := ⟨pathGraphColoringTwo n⟩
  simpa using hcol.chromaticNumber_le

private lemma ncard_odd_fin (m : ℕ) :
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

private def incidentEdgeIdx {n : ℕ} (w : Fin n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) ↦ i.val = w.val ∨ i.val + 1 = w.val

private lemma card_incidentEdgeIdx_le_two {n : ℕ} (w : Fin n) :
    (incidentEdgeIdx w).card ≤ 2 := by
  let s₁ : Finset (Fin (n - 1)) := if h : w.val < n - 1 then {⟨w.val, h⟩} else ∅
  let s₂ : Finset (Fin (n - 1)) :=
    if h : 1 ≤ w.val ∧ w.val - 1 < n - 1 then {⟨w.val - 1, h.2⟩} else ∅
  have hsub : incidentEdgeIdx w ⊆ s₁ ∪ s₂ := by
    intro i hi
    simp only [incidentEdgeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    rcases hi with h1 | h2
    · left
      have hw : w.val < n - 1 := h1 ▸ i.2
      simp only [s₁, hw, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext h1
    · right
      have hw : 1 ≤ w.val ∧ w.val - 1 < n - 1 := ⟨by omega, by omega⟩
      simp only [s₂, hw, and_self, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp only; omega)
  have hs₁ : s₁.card ≤ 1 := by dsimp only [s₁]; split_ifs <;> simp
  have hs₂ : s₂.card ≤ 1 := by dsimp only [s₂]; split_ifs <;> simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le s₁ s₂).trans (by omega))

/-- Master edge-drop bound for `pathGraph n`: deleting a vertex set `V'` and an edge set `E'`
removes at most `2 * V'.ncard + E'.ncard` of the `n - 1` edges of `pathGraph n`. -/
theorem sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges {n : ℕ}
    (V' : Set (Fin n)) (E' : Set (Sym2 (Fin n))) :
    ∀ [Fintype ↑V'ᶜ] [DecidableRel (((pathGraph n).deleteEdges E').induce V'ᶜ).Adj],
      n - 1 ≤ (((pathGraph n).deleteEdges E').induce V'ᶜ).edgeFinset.card +
        2 * V'.ncard + E'.ncard := by
  classical
  intro _ _
  let H := ((pathGraph n).deleteEdges E').induce V'ᶜ
  let embH : Sym2 ↑V'ᶜ ↪ Sym2 (Fin n) :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.coe_injective⟩
  let badV : Finset (Sym2 (Fin n)) :=
    (V'.toFinset.biUnion incidentEdgeIdx).map (pathGraphEdgeEmb n)
  have hsub : (pathGraph n).edgeFinset ⊆ H.edgeFinset.map embH ∪ badV ∪ E'.toFinset := by
    intro e he
    rw [edgeFinset_pathGraph, Finset.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    simp only [Finset.mem_union, Set.mem_toFinset]
    by_cases heE : pathGraphEdgeEmb n i ∈ E'
    · exact Or.inr heE
    · left
      by_cases hu : (⟨i.val, by omega⟩ : Fin n) ∈ V'
      · refine Or.inr ?_
        simp only [badV, Finset.mem_map, Finset.mem_biUnion, Set.mem_toFinset, incidentEdgeIdx,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, ⟨⟨i.val, by omega⟩, hu, Or.inl rfl⟩, rfl⟩
      · by_cases hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ V'
        · refine Or.inr ?_
          simp only [badV, Finset.mem_map, Finset.mem_biUnion, Set.mem_toFinset, incidentEdgeIdx,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, ⟨⟨i.val + 1, by omega⟩, hv, Or.inr rfl⟩, rfl⟩
        · refine Or.inl ?_
          rw [Finset.mem_map]
          let u' : ↑V'ᶜ := ⟨⟨i.val, by omega⟩, hu⟩
          let v' : ↑V'ᶜ := ⟨⟨i.val + 1, by omega⟩, hv⟩
          refine ⟨s(u', v'), ?_, rfl⟩
          rw [mem_edgeFinset, mem_edgeSet]
          change ((pathGraph n).deleteEdges E').Adj u'.1 v'.1
          rw [deleteEdges_adj]
          refine ⟨?_, heE⟩
          rw [pathGraph_adj]
          exact Or.inl rfl
  have hbad : badV.card ≤ 2 * V'.ncard := by
    rw [Finset.card_map]
    calc
      (V'.toFinset.biUnion incidentEdgeIdx).card
          ≤ ∑ w ∈ V'.toFinset, (incidentEdgeIdx w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ V'.toFinset, 2 := Finset.sum_le_sum fun w _ ↦ card_incidentEdgeIdx_le_two w
      _ = 2 * V'.toFinset.card := by simp [Nat.mul_comm]
      _ = 2 * V'.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hEcard : E'.toFinset.card = E'.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  calc
    n - 1 = (pathGraph n).edgeFinset.card := (SimpleGraph.card_edgeFinset_pathGraph n).symm
    _ ≤ (H.edgeFinset.map embH ∪ badV ∪ E'.toFinset).card := Finset.card_le_card hsub
    _ ≤ (H.edgeFinset.map embH ∪ badV).card + E'.toFinset.card := Finset.card_union_le _ _
    _ ≤ (H.edgeFinset.map embH).card + badV.card + E'.toFinset.card := by
      have h1 := Finset.card_union_le (H.edgeFinset.map embH) badV
      omega
    _ = H.edgeFinset.card + badV.card + E'.ncard := by rw [Finset.card_map, hEcard]
    _ ≤ H.edgeFinset.card + 2 * V'.ncard + E'.ncard := by omega

private lemma edgeFinset_eq_empty_of_chromaticNumber_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.chromaticNumber ≤ 1) :
    G.edgeFinset.card = 0 := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, chromaticNumber_le_iff_colorable, colorable_one_iff] at h
  subst h
  simp

end Preliminaries

/-! ### §§2.1–2.3 Chromatic number vulnerability of `pathGraph n` -/

section ChromaticNumber

/-- For `1 ≤ k`, `chromaticEdgeRemoval (pathGraph n) k` equals `0` if `1 < k` and `n - 1`
if `k = 1`. -/
theorem chromaticEdgeRemoval_pathGraph {n k : ℕ} (hk : 1 ≤ k) :
    chromaticEdgeRemoval (pathGraph n) k = if 1 < k then 0 else n - 1 := by
  split_ifs with h
  · rw [chromaticEdgeRemoval_eq_zero_iff hk]
    exact (chromaticNumber_pathGraph_le_two n).trans (by exact_mod_cast h)
  · obtain rfl : k = 1 := by omega
    rw [chromaticEdgeRemoval_one, edgeSet_ncard_pathGraph]

/-- For `1 ≤ k`, `chromaticVertexRemoval (pathGraph n) k` equals `0` if `2 ≤ k` and `n / 2`
if `k = 1`. -/
theorem chromaticVertexRemoval_pathGraph {n k : ℕ} (hk : 1 ≤ k) :
    chromaticVertexRemoval (pathGraph n) k = if 2 ≤ k then 0 else n / 2 := by
  split_ifs with h
  · rw [chromaticVertexRemoval_eq_zero_iff]
    exact (chromaticNumber_pathGraph_le_two n).trans (by exact_mod_cast h)
  · obtain rfl : k = 1 := by omega
    apply le_antisymm
    · have hle := chromaticVertexRemoval_le_ncard_compl_colorSet (k := 1)
        (pathGraphColoringTwo n) {(0 : Fin 2)} (Set.finite_singleton _) (by simp)
      have hset : (pathGraphColoringTwo n ⁻¹' {(0 : Fin 2)}ᶜ : Set (Fin n)) =
          {u : Fin n | u.val % 2 = 1} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
          Fin.ext_iff, pathGraphColoringTwo_val, Fin.val_zero]
        change u.val % 2 ≠ 0 ↔ u.val % 2 = 1
        omega
      rwa [hset, ncard_odd_fin] at hle
    · refine le_chromaticVertexRemoval_of_forall fun V' hV' ↦ ?_
      classical
      rw [isChromaticVertexRemovalSet_iff, Nat.cast_one] at hV'
      have hH : (((pathGraph n).deleteEdges ∅).induce V'ᶜ).chromaticNumber ≤ 1 := by
        rwa [deleteEdges_empty]
      have h0 := edgeFinset_eq_empty_of_chromaticNumber_le_one hH
      have hdrop := sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges V' ∅
      rw [h0, Set.ncard_empty] at hdrop
      omega

/-- For `1 ≤ k` and `j ≤ n / 2`, `chromaticMixedRemoval (pathGraph n) k j` equals `0` when
`2 ≤ k ∨ n ≤ 2 * j`, and `n - 1 - 2 * j` otherwise. -/
theorem chromaticMixedRemoval_pathGraph {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n / 2) :
    chromaticMixedRemoval (pathGraph n) k j =
      if 2 ≤ k ∨ n ≤ 2 * j then 0 else n - 1 - 2 * j := by
  have hjcard : j ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  split_ifs with h
  · refine chromaticMixedRemoval_eq_zero_of_chromaticVertexRemoval_le ?_ hjcard
    rw [chromaticVertexRemoval_pathGraph hk]
    split_ifs <;> omega
  · push Not at h
    obtain ⟨hk2, hjn⟩ := h
    obtain rfl : k = 1 := by omega
    apply le_antisymm
    · classical
      let f : Fin j → Fin n := fun i ↦ ⟨2 * i.val + 1, by omega⟩
      have hf : Function.Injective f := by
        intro a b hab
        ext
        have hval : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val hab
        omega
      let V' : Set (Fin n) := Set.range f
      have hV'card : V'.ncard = j := by
        rw [Set.ncard_range_of_injective hf, Nat.card_fin]
      have hle := chromaticMixedRemoval_le_chromaticEdgeRemoval_induce
        (G := pathGraph n) (k := 1) le_rfl hV'card
      rw [chromaticEdgeRemoval_one, ← coe_edgeFinset, Set.ncard_coe_finset] at hle
      let embI : Sym2 ↑V'ᶜ ↪ Sym2 (Fin n) :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.coe_injective⟩
      let dropEmb : Fin (2 * j) ↪ Sym2 (Fin n) :=
        (Fin.castLEEmb (by omega : 2 * j ≤ n - 1)).trans (pathGraphEdgeEmb n)
      let S₁ : Finset (Sym2 (Fin n)) := ((pathGraph n).induce V'ᶜ).edgeFinset.map embI
      let S₂ : Finset (Sym2 (Fin n)) := Finset.univ.map dropEmb
      have hS₁sub : S₁ ⊆ (pathGraph n).edgeFinset := by
        intro e he
        rw [Finset.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        induction e₀ with
        | h a b =>
          rw [mem_edgeFinset] at he₀ ⊢
          exact he₀
      have hS₂sub : S₂ ⊆ (pathGraph n).edgeFinset := by
        intro e he
        rw [Finset.mem_map] at he
        obtain ⟨m, _, rfl⟩ := he
        rw [edgeFinset_pathGraph, Finset.mem_map]
        exact ⟨Fin.castLE (by omega) m, Finset.mem_univ _, rfl⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rw [Finset.mem_map] at he₁ he₂
        obtain ⟨e₀, _, he₀eq⟩ := he₁
        obtain ⟨m, _, hmeq⟩ := he₂
        induction e₀ with
        | h a b =>
          have hpair : s(a.val, b.val) =
              s((⟨m.val, by omega⟩ : Fin n), ⟨m.val + 1, by omega⟩) := by
            have h1 : Sym2.map Subtype.val s(a, b) = e := he₀eq
            have h2 : pathGraphEdgeEmb n (Fin.castLE (by omega) m) = e := hmeq
            simpa [pathGraphEdgeEmb_apply] using h1.trans h2.symm
          have hmemV' : (⟨m.val, by omega⟩ : Fin n) ∈ V' ∨
              (⟨m.val + 1, by omega⟩ : Fin n) ∈ V' := by
            by_cases hm : m.val % 2 = 1
            · exact Or.inl ⟨⟨m.val / 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
            · exact Or.inr ⟨⟨(m.val + 1) / 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hmemV' with hm1 | hm2
          · exact a.2 (ha ▸ hm1)
          · exact b.2 (hb ▸ hm2)
          · exact b.2 (hb ▸ hm1)
          · exact a.2 (ha ▸ hm2)
      have hcard_union : S₁.card + S₂.card ≤ (pathGraph n).edgeFinset.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hS₁sub hS₂sub)
      have hS₁card : S₁.card = ((pathGraph n).induce V'ᶜ).edgeFinset.card := Finset.card_map _
      have hS₂card : S₂.card = 2 * j := by simp [S₂]
      rw [hS₁card, hS₂card, SimpleGraph.card_edgeFinset_pathGraph] at hcard_union
      omega
    · refine le_chromaticMixedRemoval_of_forall le_rfl hjcard fun E' hE' ↦ ?_
      classical
      rw [isChromaticMixedRemovalSet_iff, Nat.cast_one] at hE'
      obtain ⟨_, V', _, hV'card, hchr⟩ := hE'
      have h0 := edgeFinset_eq_empty_of_chromaticNumber_le_one hchr
      have hdrop := sub_one_le_card_edgeFinset_pathGraph_induce_deleteEdges V' E'
      rw [h0, hV'card] at hdrop
      omega

/-- Integer-valued formulation of `chromaticMixedRemoval_pathGraph`, making explicit the `0` value
when `n` is even and `j = n / 2` (where `(n : ℤ) - 1 - 2 * j = -1`). -/
theorem chromaticMixedRemoval_pathGraph_int {n k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ n / 2) :
    (chromaticMixedRemoval (pathGraph n) k j : ℤ) =
      if k = 1 ∧ 2 * j < n then (n : ℤ) - 1 - 2 * j else 0 := by
  rw [chromaticMixedRemoval_pathGraph hk hj]
  split_ifs <;> omega

/-- Boundary counterexample on `pathGraph 4`: for `n = 4`, `k = 1`, and `j = 2 ≤ 4 / 2`,
`chromaticMixedRemoval (pathGraph 4) 1 2 = 0 ≠ (4 : ℤ) - 1 - 2 * 2 = -1`. -/
theorem chromaticMixedRemoval_pathGraph_four_counterexample :
    (2 : ℕ) ≤ 4 / 2 ∧
      (chromaticMixedRemoval (pathGraph 4) 1 2 : ℤ) = 0 ∧
      (chromaticMixedRemoval (pathGraph 4) 1 2 : ℤ) ≠ (4 : ℤ) - 1 - 2 * 2 := by
  rw [chromaticMixedRemoval_pathGraph_int (n := 4) (k := 1) (j := 2) (by decide) (by decide)]
  decide

end ChromaticNumber

end Papers.arxiv_2212_01284
