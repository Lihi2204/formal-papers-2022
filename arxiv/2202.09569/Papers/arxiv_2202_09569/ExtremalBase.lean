/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.Prelims
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

/-!
# Extremal Graph Bounds, Apex Partition, and Outer-Component Structure

This module establishes the spectral bounds and structural lemmas shared by both the small-order
(`n = t + 1`) and large-order (`n ≥ t + 2`) cases of Theorem 1.5 in Zhang–Lou
(`arXiv:2202.09569`):

- Graph-transport bridges comparing arbitrary `n`-vertex extremal graphs against the canonical
  constructions on `Fin n` and `Fin t ⊕ Fin (n - t)`.
- **Lemma 3.1** (`lem::3.1`): `2t - 3 < q* ≤ 2t - 2` and, for `n ≥ t + 2`,
  `2t - 2 - 2/(t - 1) < q*`.
- **Apex partition** around a Perron-maximum vertex `u*`: `A = N_{G*}(u*)`, `outerVerts` `B`,
  `nearApexA0` `A₀`, `nearApexA1` `A₁`, and `secondNbrs` `N²(u*)`.
- **Lemma 3.2** (`lem::3.2`): `|A| = t - 1` and `Δ(G*) = t - 1`.
- **Lemma 3.3** (`lem::3.3`): outer-degree bounds `(i)` `d_B(v) = 0` for `v ∈ A₀`,
  `(ii)` `d_B(v) ≤ 1` for `v ∈ A`, `(iii)` `d_B(w) ≤ 2` for `w ∈ B` and `d_B(w) ≤ 1` for
  `w ∈ N²(u*)`.
- Degree-sum boundary inequality and exact `pathGraph` isomorphism for connected `B`-components.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem::3.1` (`main.tex:195-228`): `two_mul_sub_three_lt_signlessLapSpectralRadius`,
  `signlessLapSpectralRadius_le_two_mul_sub_two`,
  `doublePendant_bound_lt_signlessLapSpectralRadius`.
- `lem::3.2` (`main.tex:230-240`): `card_neighborFinset_perronMax_eq`,
  `degree_le_sub_one_of_isStarMinorFree`.
- `lem::3.3` (`main.tex:241-259`): `card_neighborFinset_inter_outerVerts_eq_zero_of_mem_A0`,
  `card_neighborFinset_inter_outerVerts_le_one_of_mem_A`,
  `card_neighborFinset_inter_outerVerts_le_two`.

## Formalization Notes

None for the statements in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Transport of Canonical Constructions and Lemma 3.1 -/

section CanonicalTransportAndBounds

private lemma exists_comap_iso {V W : Type*} [Fintype V] [Fintype W] (H₀ : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) :
    ∃ H : SimpleGraph V, Nonempty (H ≃g H₀) := by
  let e := Fintype.equivOfCardEq hcard
  exact ⟨H₀.comap e, ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩⟩

/-- Every `n`-vertex type (`t ≤ n`) supports an isomorphic copy of `subdividedCompleteGraph t n`.
-/
theorem exists_iso_subdividedCompleteGraph {V : Type*} [Fintype V] {t n : ℕ}
    (hcard : Fintype.card V = n) (hn : t ≤ n) :
    ∃ H : SimpleGraph V, Nonempty (H ≃g subdividedCompleteGraph t n) :=
  exists_comap_iso (subdividedCompleteGraph t n)
    (by simp [hcard, Fintype.card_sum, Nat.add_sub_cancel' hn])

/-- Every `n`-vertex type supports an isomorphic copy of `completeMinusMatching n`. -/
theorem exists_iso_completeMinusMatching {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) :
    ∃ H : SimpleGraph V, Nonempty (H ≃g completeMinusMatching n) :=
  exists_comap_iso (completeMinusMatching n) (by simp [hcard])

/-- Every `n`-vertex type supports an isomorphic copy of `completeMinusStarAndMatching n`. -/
theorem exists_iso_completeMinusStarAndMatching {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) :
    ∃ H : SimpleGraph V, Nonempty (H ≃g completeMinusStarAndMatching n) :=
  exists_comap_iso (completeMinusStarAndMatching n) (by simp [hcard])

/-- Any connected `K_{1,t}`-minor-free maximizer `G` on `n ≥ t + 1` vertices (`t ≥ 3`) has
`Q`-index at least `q₁(S^{n-t}(K_t))`. -/
theorem subdividedCompleteGraph_signlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    (subdividedCompleteGraph t n).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_subdividedCompleteGraph (V := V) (t := t) (n := n) hcard (by omega)
  have hHconn : H.Connected := e.symm.connected_iff.mp (connected_subdividedCompleteGraph ht)
  have hHfree : IsStarMinorFree t H :=
    (Iso.isStarMinorFree_iff e t).mpr (isStarMinorFree_subdividedCompleteGraph ht hn)
  rw [← e.signlessLapSpectralRadius_eq]
  exact hmax H hHconn hHfree

/-- Any connected `K_{1,t}`-minor-free maximizer `G` on `n = t + 1` even vertices (`t ≥ 3`) has
`Q`-index at least `q₁(K_n \ (n/2) K_{1,1})`. -/
theorem completeMinusMatching_signlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ n) (heven : Even n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    (completeMinusMatching n).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_completeMinusMatching (V := V) (n := n) hcard
  have hHconn : H.Connected := e.symm.connected_iff.mp (connected_completeMinusMatching hn)
  have hHfree : IsStarMinorFree (n - 1) H :=
    (Iso.isStarMinorFree_iff e (n - 1)).mpr (isStarMinorFree_completeMinusMatching_even hn heven)
  rw [← e.signlessLapSpectralRadius_eq]
  exact hmax H hHconn hHfree

/-- Any connected `K_{1,t}`-minor-free maximizer `G` on `n = t + 1` odd vertices (`n ≥ 5`) has
`Q`-index at least `q₁(completeMinusStarAndMatching n)`. -/
theorem completeMinusStarAndMatching_signlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 5 ≤ n) (hodd : Odd n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    (completeMinusStarAndMatching n).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_completeMinusStarAndMatching (V := V) (n := n) hcard
  have hHconn : H.Connected :=
    e.symm.connected_iff.mp (connected_completeMinusStarAndMatching hn hodd).1
  have hHfree : IsStarMinorFree (n - 1) H :=
    (Iso.isStarMinorFree_iff e (n - 1)).mpr
      (isStarMinorFree_completeMinusStarAndMatching hn hodd)
  rw [← e.signlessLapSpectralRadius_eq]
  exact hmax H hHconn hHfree

/-- **Lemma 3.1 (lower bound)** (`lem::3.1`, `main.tex:195-207`): `2 * t - 3 < q₁(G)` for any
`n`-vertex (`n ≥ t + 1`, `t ≥ 3`) connected `K_{1,t}`-minor-free maximizer `G`. -/
theorem two_mul_sub_three_lt_signlessLapSpectralRadius {V : Type*} [Fintype V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    2 * (t : ℝ) - 3 < G.signlessLapSpectralRadius := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hnot_iso : ¬ (Function.Bijective (completeMinusEdgeToSubdividedHom t n) ∧
      ∀ a b, (completeMinusEdge t).Adj a b ↔
        (subdividedCompleteGraph t n).Adj (completeMinusEdgeToSubdividedHom t n a)
          (completeMinusEdgeToSubdividedHom t n b)) := by
    rintro ⟨hbij, _⟩
    exact not_surjective_completeMinusEdgeToSubdividedHom hn hbij.2
  have hlt :=
    (connected_subdividedCompleteGraph
      ht).signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso
      (completeMinusEdgeToSubdividedHom t n)
      (injective_completeMinusEdgeToSubdividedHom t n) hnot_iso
  have hK := two_mul_sub_three_le_completeMinusEdge_signlessLapSpectralRadius ht
  have hS := subdividedCompleteGraph_signlessLapSpectralRadius_le ht hn hcard hmax
  linarith

/-- **Lemma 3.1 (upper bound)** (`lem::3.1`, `main.tex:195-200`): `q₁(G) ≤ 2 * t - 2` for any
nonempty finite `K_{1,t}`-minor-free graph `G` (`t ≥ 1`). -/
theorem signlessLapSpectralRadius_le_two_mul_sub_two {V : Type*} [Fintype V] [Nonempty V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 1 ≤ t) (hfree : IsStarMinorFree t G) :
    G.signlessLapSpectralRadius ≤ 2 * (t : ℝ) - 2 := by
  have hmax_deg : G.maxDegree ≤ t - 1 := Nat.le_pred_of_lt hfree.maxDegree_lt
  have hq := G.signlessLapSpectralRadius_le_two_mul_maxDegree
  have hcast : (G.maxDegree : ℝ) ≤ (t : ℝ) - 1 := by
    have := Nat.cast_le (α := ℝ).mpr hmax_deg
    rwa [Nat.cast_sub ht, Nat.cast_one] at this
  linarith

/-- **Lemma 3.1 (refined `n ≥ t + 2` bound)** (`lem::3.1`, `main.tex:196, 209-227`): for `n ≥ t + 2`
and `t ≥ 3`, `2 * t - 2 - 2 / (t - 1) < q₁(G)`. -/
theorem doublePendant_bound_lt_signlessLapSpectralRadius {V : Type*} [Fintype V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.signlessLapSpectralRadius := by
  have : Nonempty (Fin t ⊕ Fin 2) := ⟨.inr 0⟩
  have hnot_iso : ¬ (Function.Bijective (doublePendantToSubdividedHom (t := t) (n := n) hn) ∧
      ∀ a b, (doublePendantComplete t).Adj a b ↔
        (subdividedCompleteGraph t n).Adj (doublePendantToSubdividedHom hn a)
          (doublePendantToSubdividedHom hn b)) := by
    rintro ⟨hbij, hiff⟩
    exact not_iso_doublePendantToSubdividedHom hn ⟨hbij, fun a b h ↦ (hiff a b).mpr h⟩
  have hlt :=
    (connected_subdividedCompleteGraph
      ht).signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso
      (doublePendantToSubdividedHom hn) (injective_doublePendantToSubdividedHom hn) hnot_iso
  have hGe := doublePendantComplete_signlessLapSpectralRadius_gt ht
  have hS := subdividedCompleteGraph_signlessLapSpectralRadius_le ht (by omega) hcard hmax
  linarith

end CanonicalTransportAndBounds

/-! ### 2. Apex Partition (`B`, `A₀`, `A₁`, `N²(u*)`) and Lemma 3.2 -/

section PartitionAndLemma32

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `B = V \ ({u*} ∪ N_G(u*))` of vertices at distance at least `2` from `u*`. -/
def outerVerts (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ \ insert u (G.neighborFinset u)

lemma outerVerts_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    outerVerts G u = Finset.univ \ insert u (G.neighborFinset u) := by
  unfold outerVerts; rfl

@[simp]
lemma mem_outerVerts {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} :
    w ∈ outerVerts G u ↔ w ≠ u ∧ ¬ G.Adj u w := by
  rw [outerVerts_def, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset]
  simp [not_or]

/-- `A₀ = {v ∈ N_G(u) | d_A(v) = t - 2}`: neighbors of `u` adjacent to all other neighbors of `u`.
-/
def nearApexA0 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v ↦ ((G.neighborFinset u).filter (G.Adj v)).card = t - 2

omit [DecidableEq V] in
lemma nearApexA0_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA0 G t u =
      (G.neighborFinset u).filter fun v ↦ ((G.neighborFinset u).filter (G.Adj v)).card = t - 2 := by
  unfold nearApexA0; rfl

omit [DecidableEq V] in
@[simp]
lemma mem_nearApexA0 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {u v : V} :
    v ∈ nearApexA0 G t u ↔ G.Adj u v ∧ ((G.neighborFinset u).filter (G.Adj v)).card = t - 2 := by
  rw [nearApexA0_def, Finset.mem_filter, mem_neighborFinset]

/-- `A₁ = A \ A₀`: neighbors of `u` missing at least one other vertex in `N_G(u)`. -/
def nearApexA1 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) : Finset V :=
  G.neighborFinset u \ nearApexA0 G t u

lemma nearApexA1_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA1 G t u = G.neighborFinset u \ nearApexA0 G t u := by
  unfold nearApexA1; rfl

@[simp]
lemma mem_nearApexA1 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {u v : V} :
    v ∈ nearApexA1 G t u ↔ G.Adj u v ∧ ((G.neighborFinset u).filter (G.Adj v)).card ≠ t - 2 := by
  rw [nearApexA1_def, Finset.mem_sdiff, mem_neighborFinset, mem_nearApexA0]
  tauto

/-- `N²(u) = {w ∈ B | ∃ v ∈ N_G(u), G.Adj v w}`: vertices at distance `2` from `u`. -/
def secondNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (outerVerts G u).filter fun w ↦ ∃ v ∈ G.neighborFinset u, G.Adj v w

lemma secondNbrs_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    secondNbrs G u = (outerVerts G u).filter fun w ↦ ∃ v ∈ G.neighborFinset u, G.Adj v w := by
  unfold secondNbrs; rfl

@[simp]
lemma mem_secondNbrs {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} :
    w ∈ secondNbrs G u ↔ w ∈ outerVerts G u ∧ ∃ v ∈ G.neighborFinset u, G.Adj v w := by
  rw [secondNbrs_def, Finset.mem_filter]

lemma disjoint_nearApexA0_nearApexA1 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    Disjoint (nearApexA0 G t u) (nearApexA1 G t u) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  simp only [mem_nearApexA0] at hv0
  simp only [mem_nearApexA1] at hv1
  exact hv1.2 hv0.2

lemma nearApexA0_union_nearApexA1 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (u : V) :
    nearApexA0 G t u ∪ nearApexA1 G t u = G.neighborFinset u := by
  ext v
  simp only [Finset.mem_union, mem_nearApexA0, mem_nearApexA1, mem_neighborFinset]
  tauto

lemma card_nearApexA0_add_card_nearApexA1 (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (u : V) :
    (nearApexA0 G t u).card + (nearApexA1 G t u).card = G.degree u := by
  rw [← Finset.card_union_of_disjoint (disjoint_nearApexA0_nearApexA1 G t u),
    nearApexA0_union_nearApexA1, card_neighborFinset_eq_degree]

lemma card_outerVerts_eq {G : SimpleGraph V} [DecidableRel G.Adj] {t n : ℕ} {u : V}
    (hcard : Fintype.card V = n) (hdeg : (G.neighborFinset u).card = t - 1) (ht : 1 ≤ t) :
    (outerVerts G u).card = n - t := by
  rw [outerVerts_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), hdeg]
  omega

omit [DecidableEq V] in
lemma card_filter_adj_le_sub_two_of_mem_A {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    {u v : V} (hA : (G.neighborFinset u).card = t - 1) (hv : v ∈ G.neighborFinset u) :
    ((G.neighborFinset u).filter (G.Adj v)).card ≤ t - 2 := by
  classical
  have hsub : (G.neighborFinset u).filter (G.Adj v) ⊆ (G.neighborFinset u).erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv, hA] at hle
  omega

lemma card_filter_adj_le_sub_three_of_mem_nearApexA1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {u v : V} (hA : (G.neighborFinset u).card = t - 1) (hv : v ∈ nearApexA1 G t u) :
    ((G.neighborFinset u).filter (G.Adj v)).card ≤ t - 3 := by
  rw [mem_nearApexA1, ← mem_neighborFinset] at hv
  have hle := card_filter_adj_le_sub_two_of_mem_A hA hv.1
  have hne := hv.2
  omega

omit [DecidableEq V] in
lemma adj_of_mem_nearApexA0 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {u v w : V}
    (hA : (G.neighborFinset u).card = t - 1) (hv : v ∈ nearApexA0 G t u)
    (hw : w ∈ G.neighborFinset u) (hwv : w ≠ v) :
    G.Adj v w := by
  classical
  rw [mem_nearApexA0, ← mem_neighborFinset] at hv
  have hsub : (G.neighborFinset u).filter (G.Adj v) ⊆ (G.neighborFinset u).erase v := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, hz.1⟩
  have hcard_eq : ((G.neighborFinset u).filter (G.Adj v)).card =
      ((G.neighborFinset u).erase v).card := by
    rw [Finset.card_erase_of_mem hv.1, hA, hv.2]
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv.1⟩
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hw_mem : w ∈ (G.neighborFinset u).filter (G.Adj v) := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hwv, hw⟩
  exact (Finset.mem_filter.mp hw_mem).2

lemma ne_of_mem_outerVerts_of_mem_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (hv : v ∈ G.neighborFinset u) (hw : w ∈ outerVerts G u) :
    v ≠ w := by
  rintro rfl
  rw [mem_outerVerts] at hw
  exact hw.2 ((G.mem_neighborFinset u v).mp hv)

/-- Every nonempty connected finite simple graph admits a strictly positive Perron eigenvector `x`
and a vertex `u*` attaining the maximum entry of `x`. -/
theorem exists_pos_eigenvector_max_vertex {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧
      G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x ∧
      ∃ u : V, ∀ v, x v ≤ x u := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx_pos, _, hx_eig⟩ := hconn.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  exact ⟨x, hx_pos, hx_eig, u, fun v ↦ hu_max v (Finset.mem_univ v)⟩

/-- **Lemma 3.2** (`lem::3.2`, `main.tex:230-239`): a Perron-maximum vertex `u*` in a connected
`n`-vertex (`n ≥ t + 1`, `t ≥ 3`) `K_{1,t}`-minor-free maximizer `G` has `|N_G(u*)| = t - 1`. -/
theorem card_neighborFinset_perronMax_eq {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : 3 ≤ t) (hn : t + 1 ≤ n) (hcard : Fintype.card V = n)
    (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) :
    (G.neighborFinset u).card = t - 1 := by
  have hdeg_lt : G.degree u < t := hfree.degree_lt u
  rw [← card_neighborFinset_eq_degree] at hdeg_lt
  by_contra hne
  have hle : (G.neighborFinset u).card ≤ t - 2 := by omega
  have hrow := congrFun hx_eig u
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    ← card_neighborFinset_eq_degree] at hrow
  have hsum_le : ∑ v ∈ G.neighborFinset u, x v ≤ ((G.neighborFinset u).card : ℝ) * x u := by
    calc ∑ v ∈ G.neighborFinset u, x v
        ≤ ∑ _v ∈ G.neighborFinset u, x u := Finset.sum_le_sum fun v _ ↦ hu_max v
      _ = ((G.neighborFinset u).card : ℝ) * x u := by rw [Finset.sum_const, nsmul_eq_mul]
  have hq_le : G.signlessLapSpectralRadius ≤ 2 * (t : ℝ) - 4 := by
    have hmul : G.signlessLapSpectralRadius * x u ≤
        (2 * ((G.neighborFinset u).card : ℝ)) * x u := by
      linarith
    have hq_le' : G.signlessLapSpectralRadius ≤ 2 * ((G.neighborFinset u).card : ℝ) :=
      le_of_mul_le_mul_right hmul (hx_pos u)
    have hcast : ((G.neighborFinset u).card : ℝ) ≤ (t : ℝ) - 2 := by
      have := Nat.cast_le (α := ℝ).mpr hle
      rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at this
    linarith
  have hq_gt := two_mul_sub_three_lt_signlessLapSpectralRadius ht hn hcard hmax
  linarith

omit [DecidableEq V] in
/-- Under Lemma 3.2, every vertex of `G` has degree at most `t - 1`. -/
theorem degree_le_sub_one_of_isStarMinorFree {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : IsStarMinorFree t G) (v : V) :
    G.degree v ≤ t - 1 :=
  Nat.le_pred_of_lt (hfree.degree_lt v)

end PartitionAndLemma32

/-! ### 3. Outer Neighborhood Bounds (Lemma 3.3) -/

section Lemma33

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 3.3(i)** (`lem::3.3`, `main.tex:245, 253`): every `v ∈ A₀` has `d_B(v) = 0`. -/
theorem card_neighborFinset_inter_outerVerts_eq_zero_of_mem_A0 {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : IsStarMinorFree t G) {u v : V}
    (hv : v ∈ nearApexA0 G t u) :
    (G.neighborFinset v ∩ outerVerts G u).card = 0 := by
  have hdeg_le : (G.neighborFinset v).card ≤ t - 1 := by
    rw [card_neighborFinset_eq_degree]
    exact Nat.le_pred_of_lt (hfree.degree_lt v)
  rw [mem_nearApexA0] at hv
  have hpos : 1 ≤ (G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hv.1.symm⟩
  have ht2 : 2 ≤ t := by omega
  let A_v : Finset V := (G.neighborFinset u).filter (G.Adj v)
  let B_v : Finset V := G.neighborFinset v ∩ outerVerts G u
  have hsub : insert u (A_v ∪ B_v) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_union, A_v, B_v, Finset.mem_filter, Finset.mem_inter,
      mem_outerVerts, mem_neighborFinset] at hw
    rw [mem_neighborFinset]
    rcases hw with hwu | ⟨_, hvw⟩ | ⟨hvw, _⟩
    · rw [hwu]; exact hv.1.symm
    · exact hvw
    · exact hvw
  have hu_notMem : u ∉ A_v ∪ B_v := by
    simp only [Finset.mem_union, A_v, B_v, Finset.mem_filter, Finset.mem_inter, mem_outerVerts,
      not_or, not_and]
    exact ⟨fun h _ ↦ G.notMem_neighborFinset_self u h, fun _ hne _ ↦ hne rfl⟩
  have hdisj : Disjoint A_v B_v := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    simp only [A_v, Finset.mem_filter] at hwA
    simp only [B_v, Finset.mem_inter, mem_outerVerts] at hwB
    exact hwB.2.2 ((G.mem_neighborFinset u w).mp hwA.1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_union_of_disjoint hdisj, hv.2] at hcard
  change t - 2 + (G.neighborFinset v ∩ outerVerts G u).card + 1 ≤ (G.neighborFinset v).card at hcard
  omega

/-- No vertex in `A₀` is adjacent to any vertex in `B`. -/
theorem not_adj_of_mem_A0_of_mem_outerVerts {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : IsStarMinorFree t G) {u v w : V}
    (hv : v ∈ nearApexA0 G t u) (hw : w ∈ outerVerts G u) :
    ¬ G.Adj v w := fun hvw ↦ by
  have hzero := card_neighborFinset_inter_outerVerts_eq_zero_of_mem_A0 hfree hv
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
  exact hzero w (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hw⟩)

/-- **Lemma 3.3(ii)** (`lem::3.3`, `main.tex:247, 255`): every `v ∈ N_G(u)` (hence every `v ∈ A₁`)
has `d_B(v) ≤ 1`. -/
theorem card_neighborFinset_inter_outerVerts_le_one_of_mem_A {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : IsStarMinorFree t G) {u v : V}
    (huA : (G.neighborFinset u).card = t - 1) (hv : v ∈ G.neighborFinset u) :
    (G.neighborFinset v ∩ outerVerts G u).card ≤ 1 := by
  let C : Set V := {u, v}
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hCconn : (G.induce C).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨u, Set.mem_insert u {v}⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hadj : (G.induce C).Adj ⟨u, Set.mem_insert u {v}⟩ ⟨v, Set.mem_insert_of_mem u rfl⟩ := huv
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact Reachable.refl _
  have hlt : (neighborBoundary G C).ncard < t :=
    hfree.ncard_neighborBoundary_lt ⟨u, Set.mem_insert u {v}⟩ hCconn
  let A' : Finset V := (G.neighborFinset u).erase v
  let B_v : Finset V := G.neighborFinset v ∩ outerVerts G u
  have hsub : ((A' ∪ B_v : Finset V) : Set V) ⊆ neighborBoundary G C := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_union] at hw
    rw [mem_neighborBoundary_iff]
    rcases hw with hwA | hwB
    · have hne_v : w ≠ v := (Finset.mem_erase.mp hwA).1
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwA).2
      have hne_u : w ≠ u := (G.ne_of_adj huw).symm
      exact ⟨fun h ↦ by rcases h with rfl | rfl <;> contradiction, u, Set.mem_insert u {v}, huw⟩
    · rw [Finset.mem_inter, mem_neighborFinset, mem_outerVerts] at hwB
      have hvw : G.Adj v w := hwB.1
      have hne_v : w ≠ v := (G.ne_of_adj hvw).symm
      exact ⟨fun h ↦ by rcases h with rfl | rfl <;> [exact hwB.2.1 rfl; exact hne_v rfl],
        v, Set.mem_insert_of_mem u rfl, hvw⟩
  have hle : (A' ∪ B_v).card ≤ (neighborBoundary G C).ncard := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdisj : Disjoint A' B_v := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact (mem_outerVerts.mp (Finset.mem_inter.mp hwB).2).2
      ((G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwA).2)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv, huA] at hle
  have hpos : 1 ≤ t - 1 := huA ▸ Finset.card_pos.mpr ⟨v, hv⟩
  have hB_eq : B_v.card = (G.neighborFinset v ∩ outerVerts G u).card := rfl
  omega

/-- Every `A`-neighbor of a `secondNbrs` vertex lies in `nearApexA1`. -/
theorem secondNbr_adj_mem_nearApexA1 {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : IsStarMinorFree t G) {u v w : V}
    (hv : v ∈ G.neighborFinset u) (hw : w ∈ outerVerts G u) (hvw : G.Adj v w) :
    v ∈ nearApexA1 G t u := by
  rw [nearApexA1_def, Finset.mem_sdiff]
  refine ⟨hv, fun hv0 ↦ not_adj_of_mem_A0_of_mem_outerVerts hfree hv0 hw hvw⟩

omit [DecidableEq V] in
private lemma exists_walk_to_neighbor_aux {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    ∀ {w c : V} (p0 : G.Walk w c), c = u → w ≠ u →
      ∃ v ∈ G.neighborFinset u, ∃ q : G.Walk w v, q.length ≤ p0.length := by
  intro w c p0
  induction p0 with
  | nil =>
    intro hc hw_ne
    exact absurd hc hw_ne
  | @cons a b c hab q ih =>
    intro hc _
    subst hc
    by_cases hb : b = c
    · subst hb
      exact ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, .nil, Nat.zero_le _⟩
    · obtain ⟨v, hv, q', hlen⟩ := ih rfl hb
      exact ⟨v, hv, .cons hab q', by simp; omega⟩

private lemma exists_min_walk_to_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u w : V} (hw : w ∈ outerVerts G u) :
    ∃ v ∈ G.neighborFinset u, ∃ p : G.Walk w v,
      ∀ (v' : V), v' ∈ G.neighborFinset u → ∀ q : G.Walk w v', p.length ≤ q.length := by
  have hw_ne : w ≠ u := (mem_outerVerts.mp hw).1
  obtain ⟨p0⟩ := hconn w u
  let S : Set ℕ :=
    {k : ℕ | ∃ (v : V), v ∈ G.neighborFinset u ∧ ∃ q : G.Walk w v, q.length = k}
  have hSne : S.Nonempty := by
    obtain ⟨v, hv, q, _⟩ := exists_walk_to_neighbor_aux p0 rfl hw_ne
    exact ⟨q.length, v, hv, q, rfl⟩
  classical
  let k := Nat.find hSne
  obtain ⟨v, hv, p, hp_len⟩ := Nat.find_spec hSne
  refine ⟨v, hv, p, fun v' hv' q ↦ ?_⟩
  rw [hp_len]
  exact Nat.find_min' hSne ⟨v', hv', q, rfl⟩

private lemma walk_min_mem_outerVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v : V} (hw_ne : w ≠ u) {p : G.Walk w v}
    (hmin : ∀ v' ∈ G.neighborFinset u, ∀ q : G.Walk w v', p.length ≤ q.length) :
    ∀ y ∈ p.support, y ≠ v → y ∈ outerVerts G u := by
  classical
  intro y hy hy_ne
  rw [mem_outerVerts]
  refine ⟨?_, fun huy ↦ ?_⟩
  · intro hyu
    rw [hyu] at hy
    let hdrop := p.takeUntil u hy
    have hlen_rev : hdrop.reverse.length ≤ p.length := by
      simpa [hdrop] using Walk.length_takeUntil_le_length p hy
    revert hlen_rev
    cases hdrop.reverse with
    | nil => exact fun _ ↦ absurd rfl hw_ne
    | @cons _ b _ hab q =>
      intro hlen_rev
      have hbA : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hab
      have hq_len : q.reverse.length < p.length := by
        rw [Walk.length_cons] at hlen_rev
        rw [Walk.length_reverse]
        omega
      exact (Nat.not_lt.mpr (hmin b hbA q.reverse)) hq_len
  · let htake := p.takeUntil y hy
    have hlt : htake.length < p.length := Walk.length_takeUntil_lt_length hy hy_ne
    exact (Nat.not_lt.mpr (hmin y ((G.mem_neighborFinset u y).mpr huy) htake)) hlt

omit [DecidableEq V] in
private lemma adj_walk_min_unique {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v z : V} {q : G.Walk z v} (hwz : G.Adj w z)
    (hmin : ∀ v' ∈ G.neighborFinset u, ∀ r : G.Walk w v', (Walk.cons hwz q).length ≤ r.length)
    (hv : v ∈ G.neighborFinset u) :
    ∀ y ∈ q.support, G.Adj w y → y = z := by
  classical
  intro y hy hwy
  by_contra hyz
  let r : G.Walk w v := Walk.cons hwy (q.dropUntil y hy)
  have hsum : (q.takeUntil y hy).length + (q.dropUntil y hy).length = q.length := by
    rw [← Walk.length_append, q.take_spec hy]
  have hpos : 0 < (q.takeUntil y hy).length := by
    by_contra hle
    have h0 : (q.takeUntil y hy).length = 0 := by omega
    exact hyz (Walk.eq_of_length_eq_zero h0).symm
  have hr_lt : r.length < (Walk.cons hwz q).length := by
    simp only [r, Walk.length_cons]
    omega
  exact (Nat.not_lt.mpr (hmin v hv r)) hr_lt

/-- **Lemma 3.3(iii)** (`lem::3.3`, `main.tex:249, 257-258`): every `w ∈ B` has `d_B(w) ≤ 2`, and
every `w ∈ N²(u*)` has `d_B(w) ≤ 1`. -/
theorem card_neighborFinset_inter_outerVerts_le_two {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u w : V}
    (huA : (G.neighborFinset u).card = t - 1) (hw : w ∈ outerVerts G u) :
    (G.neighborFinset w ∩ outerVerts G u).card ≤ 2 ∧
      (w ∈ secondNbrs G u → (G.neighborFinset w ∩ outerVerts G u).card ≤ 1) := by
  classical
  obtain ⟨v, hv, p, hmin⟩ := exists_min_walk_to_neighbor hconn hw
  have hw_ne_u : w ≠ u := (mem_outerVerts.mp hw).1
  have hmem_outer : ∀ y ∈ p.support, y ≠ v → y ∈ outerVerts G u :=
    walk_min_mem_outerVerts hw_ne_u hmin
  let C : Set V := insert u {y : V | y ∈ p.support}
  have hCne : C.Nonempty := ⟨u, Set.mem_insert u _⟩
  have hCconn : (G.induce C).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨u, Set.mem_insert u _⟩⟩⟩
    have hvC : v ∈ C := Set.mem_insert_of_mem u p.end_mem_support
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hto_u : ∀ x : C, (G.induce C).Reachable x ⟨u, Set.mem_insert u _⟩ := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | hx_sup
      · exact Reachable.refl _
      · have hxv : (G.induce C).Reachable ⟨x, Set.mem_insert_of_mem u hx_sup⟩ ⟨v, hvC⟩ := by
          let q := p.dropUntil x hx_sup
          have hq_sub : ∀ y ∈ q.support, y ∈ C := fun y hy ↦
            Set.mem_insert_of_mem u (Walk.support_dropUntil_subset_support p hx_sup hy)
          exact (q.induce C hq_sub).reachable
        exact hxv.trans (Adj.reachable (show (G.induce C).Adj ⟨v, hvC⟩ ⟨u, Set.mem_insert u _⟩
          from huv.symm))
    exact fun a b ↦ (hto_u a).trans (hto_u b).symm
  have hlt := hfree.ncard_neighborBoundary_lt hCne hCconn
  let A' : Finset V := (G.neighborFinset u).erase v
  let Bw : Finset V := G.neighborFinset w ∩ outerVerts G u
  let S₁ : Finset V := Bw \ p.support.toFinset
  let S₂ : Finset V := Bw ∩ p.support.toFinset
  have hsub_bnd : ((A' ∪ S₁ : Finset V) : Set V) ⊆ neighborBoundary G C := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_union] at hy
    rw [mem_neighborBoundary_iff]
    rcases hy with hyA | hyS
    · have hyv : y ≠ v := (Finset.mem_erase.mp hyA).1
      have hyu : y ∈ G.neighborFinset u := (Finset.mem_erase.mp hyA).2
      have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hyu
      refine ⟨fun hyC ↦ ?_, u, Set.mem_insert u _, huy⟩
      rcases hyC with rfl | hy_sup
      · exact G.loopless.irrefl _ huy
      · exact (mem_outerVerts.mp (hmem_outer y hy_sup hyv)).2 huy
    · rw [Finset.mem_sdiff, List.mem_toFinset] at hyS
      have hyBw := Finset.mem_inter.mp hyS.1
      have hy_ne_u : y ≠ u := (mem_outerVerts.mp hyBw.2).1
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp hyBw.1
      refine ⟨fun hyC ↦ ?_, w, Set.mem_insert_of_mem u p.start_mem_support, hwy⟩
      rcases hyC with rfl | hy_sup
      · exact hy_ne_u rfl
      · exact hyS.2 hy_sup
  have hdisj : Disjoint A' S₁ := by
    rw [Finset.disjoint_left]
    intro y hyA hyS
    have hy_out := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hyS).1).2
    exact (mem_outerVerts.mp hy_out).2
      ((G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hyA).2)
  have hle_bnd := Set.ncard_le_ncard hsub_bnd (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv,
    huA] at hle_bnd
  have hS₁_le : S₁.card ≤ 1 := by
    have hpos : 1 ≤ t - 1 := huA ▸ Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hwv : w ≠ v := (ne_of_mem_outerVerts_of_mem_neighborFinset hv hw).symm
  have hBw_eq : Bw = S₁ ∪ S₂ := by
    ext y
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hS₂_le : S₂.card ≤ 1 := by
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ z _ hwz q =>
      have hsub_z : S₂ ⊆ {z} := by
        intro y hy
        rw [Finset.mem_inter, List.mem_toFinset, Walk.support_cons, List.mem_cons] at hy
        have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy.1).1
        rcases hy.2 with rfl | hy_q
        · exact absurd hwy (G.loopless.irrefl y)
        · exact Finset.mem_singleton.mpr (adj_walk_min_unique hwz hmin hv y hy_q hwy)
      exact (Finset.card_le_card hsub_z).trans (by simp)
  have hBw_le2 : (G.neighborFinset w ∩ outerVerts G u).card ≤ 2 := by
    change Bw.card ≤ 2
    rw [hBw_eq]
    exact (Finset.card_union_le S₁ S₂).trans (by omega)
  refine ⟨hBw_le2, fun hw2 ↦ ?_⟩
  obtain ⟨_, v', hv', hv'w⟩ := mem_secondNbrs.mp hw2
  have hp_len_le1 : p.length ≤ 1 :=
    (hmin v' hv' (Walk.cons hv'w.symm .nil)).trans (by simp)
  have hS₂_empty : S₂ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Finset.mem_inter, List.mem_toFinset] at hy
    have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy.1).1
    have hy_out := (Finset.mem_inter.mp hy.1).2
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ z _ hwz q =>
      simp only [Walk.length_cons] at hp_len_le1
      have hq_nil : q.length = 0 := by omega
      have hzv : z = v := Walk.eq_of_length_eq_zero hq_nil
      subst hzv
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy.2 with rfl | hy_q
      · exact G.loopless.irrefl _ hwy
      · have hq_eq : q = .nil := (Walk.length_eq_zero_iff.mp hq_nil).eq_nil
        rw [hq_eq, Walk.support_nil, List.mem_singleton] at hy_q
        rw [hy_q] at hy_out
        exact (mem_outerVerts.mp hy_out).2 ((G.mem_neighborFinset u z).mp hv)
  change Bw.card ≤ 1
  rw [hBw_eq, hS₂_empty, Finset.union_empty]
  exact hS₁_le

end Lemma33

/-! ### 4. Connected Outer Components, Boundary Sums, and Path-Graph Isomorphisms -/

section OuterComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Degree-sum boundary inequality**: for any nonempty connected `C₀ ⊆ outerVerts G u`, the sum
of `B \ C₀`-neighbors across `C₀` plus `|C₀ ∩ secondNbrs G u|` is at most `2`. -/
theorem sum_outerBoundary_add_card_inter_secondNbrs_le_two {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u : V}
    (huA : (G.neighborFinset u).card = t - 1) {C₀ : Finset V} (hC₀_ne : C₀.Nonempty)
    (hC₀_sub : C₀ ⊆ outerVerts G u) (hC₀_conn : (G.induce (C₀ : Set V)).Connected) :
    (∑ w ∈ C₀, (G.neighborFinset w ∩ (outerVerts G u \ C₀)).card) +
        (C₀ ∩ secondNbrs G u).card ≤ 2 := by
  classical
  let H := G.induce (C₀ : Set V)
  have htree : 2 * C₀.card - 2 ≤ ∑ x : C₀, H.degree x := by
    have hedge : Fintype.card C₀ - 1 ≤ H.edgeFinset.card :=
      hC₀_conn.card_sub_one_le_card_edgeFinset
    have hsum : ∑ x : C₀, H.degree x = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    have hcard : Fintype.card C₀ = C₀.card := Fintype.card_coe C₀
    omega
  have hdeg_le : ∀ x : C₀,
      H.degree x + (G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)).card +
        (if x.1 ∈ secondNbrs G u then 1 else 0) ≤ 2 := fun x ↦ by
    have hxB : x.1 ∈ outerVerts G u := hC₀_sub x.2
    have h33 := card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hxB
    let S_in : Finset V := G.neighborFinset x.1 ∩ C₀
    let S_out : Finset V := G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)
    have hS_in_eq : H.degree x = S_in.card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ by
          rw [mem_neighborFinset, induce_adj] at hy
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ by
          rw [Finset.mem_inter, mem_neighborFinset] at hz
          exact ⟨⟨z, hz.2⟩, (H.mem_neighborFinset x ⟨z, hz.2⟩).mpr hz.1, rfl⟩)
    have hdisj : Disjoint S_in S_out := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
    have hunion : S_in ∪ S_out ⊆ G.neighborFinset x.1 ∩ outerVerts G u := by
      intro y hy
      rw [Finset.mem_union] at hy
      rcases hy with hy1 | hy2
      · rw [Finset.mem_inter] at hy1
        exact Finset.mem_inter.mpr ⟨hy1.1, hC₀_sub hy1.2⟩
      · rw [Finset.mem_inter, Finset.mem_sdiff] at hy2
        exact Finset.mem_inter.mpr ⟨hy2.1, hy2.2.1⟩
    have hsum_card : S_in.card + S_out.card ≤ (G.neighborFinset x.1 ∩ outerVerts G u).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    have hsum_card' : S_in.card + (G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)).card ≤
        (G.neighborFinset x.1 ∩ outerVerts G u).card := hsum_card
    rw [hS_in_eq]
    split_ifs with hx2
    · have := h33.2 hx2; omega
    · have := h33.1; omega
  have hsum_all :
      (∑ x : C₀, H.degree x) +
          (∑ w ∈ C₀, (G.neighborFinset w ∩ (outerVerts G u \ C₀)).card) +
          (C₀ ∩ secondNbrs G u).card ≤ 2 * C₀.card := by
    have h1 : (∑ x : C₀, (H.degree x +
        (G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)).card +
        (if x.1 ∈ secondNbrs G u then 1 else 0))) ≤ 2 * C₀.card := by
      calc ∑ x : C₀, (H.degree x +
              (G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)).card +
              (if x.1 ∈ secondNbrs G u then 1 else 0))
          ≤ ∑ _x : C₀, 2 := Finset.sum_le_sum fun x _ ↦ hdeg_le x
        _ = 2 * C₀.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe C₀, smul_eq_mul, mul_comm]
    have hsum_out :
        (∑ x : C₀, (G.neighborFinset x.1 ∩ (outerVerts G u \ C₀)).card) =
          ∑ w ∈ C₀, (G.neighborFinset w ∩ (outerVerts G u \ C₀)).card :=
      Finset.sum_coe_sort C₀ fun w ↦ (G.neighborFinset w ∩ (outerVerts G u \ C₀)).card
    have hsum_sec :
        (∑ x : C₀, (if x.1 ∈ secondNbrs G u then 1 else 0)) =
          (C₀ ∩ secondNbrs G u).card := by
      rw [Finset.sum_coe_sort C₀ (fun w ↦ if w ∈ secondNbrs G u then 1 else 0),
        Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_out, hsum_sec] at h1
    exact h1
  have hne_pos : 1 ≤ C₀.card := Finset.card_pos.mpr hC₀_ne
  omega

/-- Every nonempty connected subset `C₀ ⊆ outerVerts G u` has boundary in `outerVerts G u \ C₀` plus
`|C₀ ∩ N²(u*)|` at most `2`. -/
theorem card_outerBoundary_add_card_inter_secondNbrs_le_two {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u : V}
    (huA : (G.neighborFinset u).card = t - 1) {C₀ : Finset V} (hC₀_ne : C₀.Nonempty)
    (hC₀_sub : C₀ ⊆ outerVerts G u) (hC₀_conn : (G.induce (C₀ : Set V)).Connected) :
    ((outerVerts G u \ C₀).filter fun y ↦ ∃ w ∈ C₀, G.Adj w y).card +
        (C₀ ∩ secondNbrs G u).card ≤ 2 := by
  have hsub : ((outerVerts G u \ C₀).filter fun y ↦ ∃ w ∈ C₀, G.Adj w y) ⊆
      C₀.biUnion fun w ↦ G.neighborFinset w ∩ (outerVerts G u \ C₀) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨w, hw, hwy⟩ := hy.2
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset w y).mpr hwy, hy.1⟩⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum := sum_outerBoundary_add_card_inter_secondNbrs_le_two hconn hfree huA hC₀_ne
    hC₀_sub hC₀_conn
  omega

/-- Every nonempty connected subset `C₀ ⊆ outerVerts G u` meets `secondNbrs G u` in at most `2`
vertices. -/
theorem card_inter_secondNbrs_le_two_of_connected {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u : V}
    (huA : (G.neighborFinset u).card = t - 1) {C₀ : Finset V} (hC₀_ne : C₀.Nonempty)
    (hC₀_sub : C₀ ⊆ outerVerts G u) (hC₀_conn : (G.induce (C₀ : Set V)).Connected) :
    (C₀ ∩ secondNbrs G u).card ≤ 2 := by
  have := sum_outerBoundary_add_card_inter_secondNbrs_le_two hconn hfree huA hC₀_ne
    hC₀_sub hC₀_conn
  omega

/-- Every `w₀ ∈ outerVerts G u` in a connected graph `G` is reachable inside `G[outerVerts G u]`
from some vertex in `secondNbrs G u`. -/
theorem exists_secondNbr_reachable_in_outerVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u w₀ : V} (hw₀ : w₀ ∈ outerVerts G u) :
    ∃ (w' : V) (hw' : w' ∈ outerVerts G u), w' ∈ secondNbrs G u ∧
      (G.induce (outerVerts G u : Set V)).Reachable ⟨w', hw'⟩ ⟨w₀, hw₀⟩ := by
  classical
  obtain ⟨v, hv, p, hmin⟩ := exists_min_walk_to_neighbor hconn hw₀
  have hw₀_ne : w₀ ≠ u := (mem_outerVerts.mp hw₀).1
  have hmem_outer := walk_min_mem_outerVerts hw₀_ne hmin
  have hne : v ≠ w₀ := ne_of_mem_outerVerts_of_mem_neighborFinset hv hw₀
  have hrev_cons : ∃ w' : V, ∃ (hvw' : G.Adj v w') (q : G.Walk w' w₀),
      p.reverse = Walk.cons hvw' q ∧ v ∉ q.support := by
    cases hr_eq : p.reverse with
    | nil => exact absurd rfl hne
    | @cons _ w' _ hvw' q =>
      refine ⟨w', hvw', q, rfl, fun hv_q ↦ ?_⟩
      let q_drop := q.dropUntil v hv_q
      have hsum : (q.takeUntil v hv_q).length + q_drop.length = q.length := by
        rw [← Walk.length_append, q.take_spec hv_q]
      have hlen_cons : (Walk.cons hvw' q).length = p.length := by
        rw [← hr_eq, Walk.length_reverse]
      rw [Walk.length_cons] at hlen_cons
      have hdrop_lt : q_drop.reverse.length < p.length := by
        rw [Walk.length_reverse]
        omega
      exact (Nat.not_lt.mpr (hmin v hv q_drop.reverse)) hdrop_lt
  obtain ⟨w', hvw', q, hrev_eq, hv_notMem⟩ := hrev_cons
  have hq_sub : ∀ y ∈ q.support, y ∈ outerVerts G u := fun y hy ↦ by
    have hy_rev : y ∈ p.reverse.support := by
      rw [hrev_eq, Walk.support_cons]
      exact List.mem_cons_of_mem v hy
    rw [Walk.support_reverse, List.mem_reverse] at hy_rev
    exact hmem_outer y hy_rev fun hy_eq ↦ hv_notMem (hy_eq ▸ hy)
  have hw'_out : w' ∈ outerVerts G u := hq_sub w' q.start_mem_support
  have hw'_sec : w' ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hw'_out, v, hv, hvw'⟩
  exact ⟨w', hw'_out, hw'_sec, (q.induce _ hq_sub).reachable⟩

/-- A vertex `i : Fin k` (`1 ≤ k`) has degree at most `1` in `pathGraph k` iff `i` is an endpoint
(`0` or `k - 1`). -/
theorem degree_pathGraph_le_one_iff {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (pathGraph k).degree i ≤ 1 ↔ i.val = 0 ∨ i.val = k - 1 := by
  classical
  have hi_lt := i.isLt
  rw [← card_neighborFinset_eq_degree]
  by_cases hi0 : i.val = 0
  · refine ⟨fun _ ↦ Or.inl hi0, fun _ ↦ ?_⟩
    by_cases hk1 : k = 1
    · have hset : (pathGraph k).neighborFinset i = ∅ := by
        ext j
        have hj_lt := j.isLt
        simp only [mem_neighborFinset, pathGraph_adj, Finset.notMem_empty, iff_false]
        omega
      simp [hset]
    · have hk2 : 2 ≤ k := by omega
      have hsub : (pathGraph k).neighborFinset i ⊆ {⟨1, hk2⟩} := by
        intro j hj
        have hj_lt := j.isLt
        rw [mem_neighborFinset, pathGraph_adj] at hj
        rw [Finset.mem_singleton, Fin.ext_iff]
        dsimp only
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hitop : i.val = k - 1
    · refine ⟨fun _ ↦ Or.inr hitop, fun _ ↦ ?_⟩
      have hk2 : 2 ≤ k := by omega
      have hsub : (pathGraph k).neighborFinset i ⊆ {⟨k - 2, by omega⟩} := by
        intro j hj
        have hj_lt := j.isLt
        rw [mem_neighborFinset, pathGraph_adj] at hj
        rw [Finset.mem_singleton, Fin.ext_iff]
        dsimp only
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · refine ⟨fun hle ↦ ?_, fun h ↦ by rcases h with h0 | htop <;> contradiction⟩
      exfalso
      let a : Fin k := ⟨i.val - 1, by omega⟩
      let b : Fin k := ⟨i.val + 1, by omega⟩
      have hab : a ≠ b := Fin.ext_iff.not.mpr (by dsimp [a, b]; omega)
      have ha_mem : a ∈ (pathGraph k).neighborFinset i := by
        rw [mem_neighborFinset, pathGraph_adj]
        dsimp [a]; omega
      have hb_mem : b ∈ (pathGraph k).neighborFinset i := by
        rw [mem_neighborFinset, pathGraph_adj]
        dsimp [b]; omega
      have hsub : {a, b} ⊆ (pathGraph k).neighborFinset i := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at hcard
      omega

/-- Every vertex of `pathGraph k` has degree at most `2`. -/
theorem degree_pathGraph_le_two (k : ℕ) (i : Fin k) : (pathGraph k).degree i ≤ 2 := by
  classical
  have hi_lt := i.isLt
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
  rw [← card_neighborFinset_eq_degree]
  let a : Fin k := ⟨i.val - 1, by omega⟩
  by_cases hi_top : i.val + 1 < k
  · let b : Fin k := ⟨i.val + 1, hi_top⟩
    have hsub : (pathGraph k).neighborFinset i ⊆ {a, b} := by
      intro j hj
      have hj_lt := j.isLt
      rw [mem_neighborFinset, pathGraph_adj] at hj
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
      dsimp [a, b]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : (pathGraph k).neighborFinset i ⊆ {a} := by
      intro j hj
      have hj_lt := j.isLt
      rw [mem_neighborFinset, pathGraph_adj] at hj
      rw [Finset.mem_singleton, Fin.ext_iff]
      dsimp [a]
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Reversing `Fin k` is an automorphism of `pathGraph k`. -/
def pathGraphReverseIso (k : ℕ) : pathGraph k ≃g pathGraph k where
  toFun i := ⟨k - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨k - 1 - i.val, by have := i.isLt; omega⟩
  left_inv i := Fin.ext (by have := i.isLt; dsimp; omega)
  right_inv i := Fin.ext (by have := i.isLt; dsimp; omega)
  map_rel_iff' {a b} := by
    have ha := a.isLt
    have hb := b.isLt
    simp only [Equiv.coe_fn_mk, pathGraph_adj]
    omega

private lemma reachable_induce_ne_of_degree_le_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r₀ r' : W} :
    ∀ {x r : W}, H.Walk x r →
      r = r₀ → (hnb : H.neighborFinset r₀ = {r'}) → (hx : x ≠ r₀) →
        (H.induce {z : W | z ≠ r₀}).Reachable ⟨x, hx⟩
          ⟨r', fun h ↦ H.ne_of_adj
            ((H.mem_neighborFinset r₀ r').mp (by rw [hnb]; simp))
            h.symm⟩ := by
  intro x r q
  induction q with
  | nil =>
    intro hr _ hx
    exact absurd hr hx
  | @cons a b c hab q' ih =>
    intro hc hnb ha
    subst hc
    by_cases hb : b = c
    · subst hb
      have har' : a = r' := by
        have ha_mem : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hab.symm
        rw [hnb, Finset.mem_singleton] at ha_mem
        exact ha_mem
      subst har'
      exact Reachable.refl _
    · have hadj : (H.induce {z : W | z ≠ c}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hadj.reachable.trans (ih rfl hnb hb)

/-- Every finite connected graph `H` of maximum degree at most `2` with a vertex `r` of degree at
most `1` is isomorphic to `pathGraph (Fintype.card W)` via an isomorphism mapping `r` to `0`. -/
theorem exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one :
    ∀ (k : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = k → H.Connected → (∀ x : W, H.degree x ≤ 2) →
        ∀ r : W, H.degree r ≤ 1 →
          ∃ e : H ≃g pathGraph k, (e r).val = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro W _ H _ hcard hconn _ _ _
    exfalso
    have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  | succ k ih =>
    intro W _ H _ hcard hconn hdeg2 r hr1
    rcases k with _ | k'
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have heq_r : ∀ x : W, x = r := fun x ↦ Subsingleton.elim x r
      let f : W ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ r
          left_inv := fun x ↦ (heq_r x).symm
          right_inv := fun i ↦ Fin.ext (by have := i.isLt; omega) }
      refine ⟨{ toEquiv := f, map_rel_iff' := fun {a b} ↦ ?_ }, rfl⟩
      rw [heq_r a, heq_r b]
      simp [f]
    · have hcard2 : 2 ≤ Fintype.card W := by omega
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne r
      obtain ⟨p0⟩ := hconn r y
      have hr_adj : ∃ r' : W, H.Adj r r' := by
        cases p0 with
        | nil => exact absurd rfl hy.symm
        | @cons _ r' _ hrr' _ => exact ⟨r', hrr'⟩
      obtain ⟨r', hrr'⟩ := hr_adj
      have hne_r' : r' ≠ r := (H.ne_of_adj hrr').symm
      have hnb_r : H.neighborFinset r = {r'} := by
        have hr_mem : r' ∈ H.neighborFinset r := (H.mem_neighborFinset r r').mpr hrr'
        have hsub : {r'} ⊆ H.neighborFinset r := Finset.singleton_subset_iff.mpr hr_mem
        have hcard_le : (H.neighborFinset r).card ≤ 1 := by
          rwa [card_neighborFinset_eq_degree]
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard_le)).symm
      let W' := {z : W | z ≠ r}
      let H' := H.induce W'
      have hcard_W' : Fintype.card W' = k' + 1 := by
        have hsub_card := Fintype.card_subtype_compl (fun z : W ↦ z = r)
        have heq_card : Fintype.card {z : W // z = r} = 1 := Fintype.card_unique
        change Fintype.card {z : W // ¬ z = r} = k' + 1
        omega
      have hH'_conn : H'.Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨⟨r', hne_r'⟩⟩⟩
        have ha := reachable_induce_ne_of_degree_le_one (hconn a.1 r).some rfl hnb_r a.2
        have hb := reachable_induce_ne_of_degree_le_one (hconn b.1 r).some rfl hnb_r b.2
        exact ha.trans hb.symm
      have hH'_deg2 : ∀ x : W', H'.degree x ≤ 2 := fun x ↦ by
        rw [← card_neighborFinset_eq_degree]
        have hle : (H'.neighborFinset x).card ≤ (H.neighborFinset x.1).card := by
          refine Finset.card_le_card_of_injOn Subtype.val
            (fun y hy ↦ by
              rw [Finset.mem_coe, mem_neighborFinset, induce_adj] at hy
              exact (H.mem_neighborFinset x.1 y.1).mpr hy)
            (fun _ _ _ _ h ↦ Subtype.ext h)
        rw [card_neighborFinset_eq_degree] at hle
        exact hle.trans (hdeg2 x.1)
      have hr'_deg1 : H'.degree ⟨r', hne_r'⟩ ≤ 1 := by
        rw [← card_neighborFinset_eq_degree]
        let S := (H'.neighborFinset ⟨r', hne_r'⟩).map ⟨Subtype.val, Subtype.val_injective⟩
        have hS_sub : S ⊆ (H.neighborFinset r').erase r := by
          intro z hz
          rw [Finset.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          rw [mem_neighborFinset, induce_adj] at hy
          exact Finset.mem_erase.mpr ⟨y.2, (H.mem_neighborFinset r' y.1).mpr hy⟩
        have hr_mem_r' : r ∈ H.neighborFinset r' := (H.mem_neighborFinset r' r).mpr hrr'.symm
        have hcard_le := Finset.card_le_card hS_sub
        rw [Finset.card_map, Finset.card_erase_of_mem hr_mem_r',
          card_neighborFinset_eq_degree] at hcard_le
        have hdeg_r' := hdeg2 r'
        have hpos : 1 ≤ H.degree r' := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨r, hr_mem_r'⟩
        have hS_card : S.card = (H'.neighborFinset ⟨r', hne_r'⟩).card := Finset.card_map _
        have hcard_le' : (H'.neighborFinset ⟨r', hne_r'⟩).card ≤ H.degree r' - 1 := by
          simpa [S] using hcard_le
        omega
      obtain ⟨e', he'_r⟩ := ih H' hcard_W' hH'_conn hH'_deg2 ⟨r', hne_r'⟩ hr'_deg1
      let toF : W → Fin (k' + 1 + 1) := fun x ↦
        if hx : x = r then ⟨0, by omega⟩
        else ⟨(e' ⟨x, hx⟩).val + 1, by have := (e' ⟨x, hx⟩).isLt; omega⟩
      let invF : Fin (k' + 1 + 1) → W := fun i ↦
        if hi : i.val = 0 then r
        else (e'.symm ⟨i.val - 1, by have := i.isLt; omega⟩).1
      have hleft : Function.LeftInverse invF toF := fun x ↦ by
        dsimp only [toF, invF]
        by_cases hx : x = r
        · simp [hx]
        · simp [hx]
      have hright : Function.RightInverse invF toF := fun i ↦ by
        have hi_lt := i.isLt
        dsimp only [toF, invF]
        by_cases hi : i.val = 0
        · simp [hi, Fin.ext_iff]
        · have hne : (e'.symm ⟨i.val - 1, by omega⟩).1 ≠ r :=
            (e'.symm ⟨i.val - 1, by omega⟩).2
          simp only [hi, ↓reduceDIte, hne]
          ext
          simp only [e'.apply_symm_apply]
          omega
      refine ⟨{ toEquiv := ⟨toF, invF, hleft, hright⟩, map_rel_iff' := fun {a b} ↦ ?_ }, ?_⟩
      · dsimp only [Equiv.coe_fn_mk, toF]
        by_cases ha : a = r <;> by_cases hb : b = r
        · subst ha; subst hb
          simp
        · subst ha
          have hb_lt := (e' ⟨b, hb⟩).isLt
          have hadj_iff : H.Adj a b ↔ b = r' := by
            rw [← H.mem_neighborFinset a b, hnb_r, Finset.mem_singleton]
          have he'_iff : (e' ⟨b, hb⟩).val = 0 ↔ b = r' := by
            constructor
            · intro h0
              have heq : e' ⟨b, hb⟩ = e' ⟨r', hne_r'⟩ := Fin.ext (h0.trans he'_r.symm)
              exact congrArg Subtype.val (e'.injective heq)
            · rintro rfl; exact he'_r
          simp only [↓reduceDIte, hb, pathGraph_adj, Nat.zero_add]
          constructor
          · intro h
            have h0 : (e' ⟨b, hb⟩).val = 0 := by omega
            exact hadj_iff.mpr (he'_iff.mp h0)
          · intro h
            have h0 : (e' ⟨b, hb⟩).val = 0 := he'_iff.mpr (hadj_iff.mp h)
            omega
        · subst hb
          have ha_lt := (e' ⟨a, ha⟩).isLt
          have hadj_iff : H.Adj a b ↔ a = r' := by
            rw [adj_comm, ← H.mem_neighborFinset b a, hnb_r, Finset.mem_singleton]
          have he'_iff : (e' ⟨a, ha⟩).val = 0 ↔ a = r' := by
            constructor
            · intro h0
              have heq : e' ⟨a, ha⟩ = e' ⟨r', hne_r'⟩ := Fin.ext (h0.trans he'_r.symm)
              exact congrArg Subtype.val (e'.injective heq)
            · rintro rfl; exact he'_r
          simp only [ha, ↓reduceDIte, pathGraph_adj, Nat.zero_add]
          constructor
          · intro h
            have h0 : (e' ⟨a, ha⟩).val = 0 := by omega
            exact hadj_iff.mpr (he'_iff.mp h0)
          · intro h
            have h0 : (e' ⟨a, ha⟩).val = 0 := he'_iff.mpr (hadj_iff.mp h)
            omega
        · have ha_lt := (e' ⟨a, ha⟩).isLt
          have hb_lt := (e' ⟨b, hb⟩).isLt
          simp only [ha, hb, ↓reduceDIte, pathGraph_adj]
          have hadj_iff : (pathGraph (k' + 1)).Adj (e' ⟨a, ha⟩) (e' ⟨b, hb⟩) ↔
              H'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := e'.map_rel_iff
          rw [pathGraph_adj, induce_adj] at hadj_iff
          rw [← hadj_iff]
          omega
      · dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, toF]
        simp

end OuterComponents

end Papers.arxiv_2202_09569
