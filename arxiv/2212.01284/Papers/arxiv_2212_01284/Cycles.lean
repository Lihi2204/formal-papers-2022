module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_01284.PathsChromaticIndex

import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Chromatic Network Vulnerability of Cycle Graphs

Complete formulas for the six chromatic number and chromatic index vulnerability parameters on
simple cycle graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`), together with cycle edge-count,
single-vertex deletion (`C_n - {v} ≃g P_{n-1}`), and line-graph self-isomorphism
(`L(C_n) ≃g C_n`) preliminaries, following Grace Mulry, Mia DeStefano, Mason Nakamura, Rodrigo
Rios, and Nathan Shank, *Graph Coloring as a Measure of Network Vulnerability*,
`arXiv:2212.01284v1` (`GraphColorV1.tex`, §§2.1–2.3 and §§3.1–3.3).

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- **Cycle graph structure and coloring preliminaries**:
  `card_edgeFinset_cycleGraph`, `edgeSet_ncard_cycleGraph`,
  `cycleGraph_induce_compl_singleton_iso`, `cycleGraph_lineGraph_iso`,
  `chromaticNumber_cycleGraph_le_three`, `chromaticNumber_lineGraph_cycleGraph`,
  `chromaticNumber_lineGraph_cycleGraph_of_even`,
  `chromaticNumber_lineGraph_cycleGraph_of_odd`,
  `chromaticNumber_lineGraph_cycleGraph_le_three`.
- **Chromatic number vulnerability on `cycleGraph n` (§§2.1–2.3)**:
  `chromaticEdgeRemoval_cycleGraph`, `chromaticVertexRemoval_cycleGraph`,
  `chromaticMixedRemoval_cycleGraph`.
- **Chromatic index vulnerability on `cycleGraph n` (§§3.1–3.3)**:
  `chromaticIndexEdgeRemoval_cycleGraph`, `chromaticIndexVertexRemoval_cycleGraph_eq_pathGraph`,
  `chromaticIndexVertexRemoval_cycleGraph`, `chromaticIndexMixedRemoval_cycleGraph`,
  `chromaticIndexMixedRemoval_cycleGraph_eval`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §2.1 (`\label{cnekCycles}`): `chromaticEdgeRemoval_cycleGraph`.
- §2.2 (`\label{cnvkcycles}`): `chromaticVertexRemoval_cycleGraph`.
- §2.3 (`\label{cnmkcycles}`): `chromaticMixedRemoval_cycleGraph`.
- §3.1 (`\label{ciekcycles}`): `chromaticIndexEdgeRemoval_cycleGraph`.
- §3.2 (`\label{ChromIndexVertexRemoval}`, line 603):
  `chromaticIndexVertexRemoval_cycleGraph_eq_pathGraph` and
  `chromaticIndexVertexRemoval_cycleGraph`.
- §3.3 (`\label{cimkcycles}`): `chromaticIndexMixedRemoval_cycleGraph` and
  `chromaticIndexMixedRemoval_cycleGraph_eval`.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-! ### Cycle graph structure and coloring preliminaries -/

section Preliminaries

/-- Every simple cycle graph `cycleGraph n` on `3 ≤ n` vertices has `n` edges in `edgeFinset`. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- Every simple cycle graph `cycleGraph n` on `3 ≤ n` vertices has `n` edges in `edgeSet`. -/
theorem edgeSet_ncard_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph hn]

/-- Deleting any single vertex `v` from `cycleGraph n` (`3 ≤ n`) yields an induced subgraph
isomorphic to `pathGraph (n - 1)`. -/
theorem cycleGraph_induce_compl_singleton_iso {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    Nonempty ((cycleGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let shift : Fin (m + 2) → Fin (m + 3) := fun i ↦ ⟨i.val + 1, by omega⟩
  have hnot_v : ∀ i : Fin (m + 2), v + shift i ∈ ({v}ᶜ : Set (Fin (m + 3))) := by
    intro i hmem
    rw [Set.mem_singleton_iff, add_eq_left, Fin.ext_iff] at hmem
    change i.val + 1 = 0 at hmem
    omega
  refine ⟨SimpleGraph.Iso.symm
    { toFun := fun i ↦ ⟨v + shift i, hnot_v i⟩
      invFun := fun w ↦ ⟨(w.1 - v).val - 1, by omega⟩
      left_inv := fun i ↦ by
        apply Fin.ext
        dsimp only [shift]
        rw [add_sub_cancel_left]
        change (i.val + 1) - 1 = i.val
        omega
      right_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        dsimp only [shift]
        have hw0 : (w - v).val ≠ 0 := fun h ↦ hw (sub_eq_zero.mp (Fin.ext h))
        have hfin : (⟨(w - v).val - 1 + 1, by omega⟩ : Fin (m + 3)) = w - v := by
          ext; dsimp only; omega
        rw [hfin, add_sub_cancel]
      map_rel_iff' := by
        intro i j
        change (cycleGraph (m + 3)).Adj (v + shift i) (v + shift j) ↔ (pathGraph (m + 2)).Adj i j
        rw [cycleGraph_adj, pathGraph_adj, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
          sub_eq_iff_eq_add', sub_eq_iff_eq_add']
        have hstep : ∀ a b : Fin (m + 2), shift a = shift b + 1 ↔ b.val + 1 = a.val := by
          intro a b
          rw [Fin.ext_iff, Fin.val_add]
          dsimp only [shift]
          change a.val + 1 = (b.val + 1 + 1) % (m + 3) ↔ b.val + 1 = a.val
          by_cases hb : b.val + 1 + 1 < m + 3
          · rw [Nat.mod_eq_of_lt hb]; omega
          · rw [show b.val + 1 + 1 = m + 3 by omega, Nat.mod_self]; omega
        rw [hstep i j, hstep j i, or_comm] }⟩

/-- For `3 ≤ n`, the line graph of `cycleGraph n` is isomorphic to `cycleGraph n`. -/
theorem cycleGraph_lineGraph_iso {n : ℕ} (hn : 3 ≤ n) :
    Nonempty ((cycleGraph n).lineGraph ≃g cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hadj_succ : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).Adj v (v + 1) :=
    fun v ↦ cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1))
  have hne_add_two : ∀ v : Fin (m + 3), v + 1 + 1 ≠ v := by
    intro v h
    rw [add_assoc, add_eq_left, Fin.ext_iff, Fin.val_add] at h
    change (1 + 1) % (m + 3) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at h
    omega
  have hne_succ : ∀ v : Fin (m + 3), v + 1 ≠ v := by
    intro v h
    rw [add_eq_left, Fin.ext_iff] at h
    change 1 = 0 at h
    omega
  let f : Fin (m + 3) → (cycleGraph (m + 3)).edgeSet :=
    fun v ↦ ⟨s(v, v + 1), (cycleGraph (m + 3)).mem_edgeSet.mpr (hadj_succ v)⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hsym : s(u, u + 1) = s(v, v + 1) := congrArg Subtype.val huv
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · rfl
    · exact absurd h2 (hne_add_two v)
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e with
    | h a b =>
      rw [mem_edgeSet, cycleGraph_adj] at he
      rcases he with hab | hba
      · refine ⟨b, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← sub_eq_iff_eq_add'.mp hab, Sym2.eq_swap]
      · refine ⟨a, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← sub_eq_iff_eq_add'.mp hba]
  refine ⟨SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := by
        intro u v
        change (cycleGraph (m + 3)).lineGraph.Adj (f u) (f v) ↔ (cycleGraph (m + 3)).Adj u v
        rw [lineGraph_adj_iff_exists, hf_inj.ne_iff]
        dsimp only [f]
        simp only [Sym2.mem_iff]
        rw [cycleGraph_adj]
        constructor
        · rintro ⟨huv, w, rfl | rfl, hwv | hwv⟩
          · exact absurd hwv huv
          · exact Or.inl (sub_eq_iff_eq_add'.mpr hwv)
          · exact Or.inr (sub_eq_iff_eq_add'.mpr hwv.symm)
          · exact absurd (add_right_cancel hwv) huv
        · rintro (h | h)
          · have huv : u = v + 1 := sub_eq_iff_eq_add'.mp h
            exact ⟨huv ▸ hne_succ v, u, Or.inl rfl, Or.inr huv⟩
          · have hvu : v = u + 1 := sub_eq_iff_eq_add'.mp h
            exact ⟨fun hc ↦ hne_succ u (hvu.symm.trans hc.symm), v, Or.inr hvu, Or.inl rfl⟩ }⟩

/-- Every cycle graph `cycleGraph n` has chromatic number at most `3`. -/
theorem chromaticNumber_cycleGraph_le_three (n : ℕ) : (cycleGraph n).chromaticNumber ≤ 3 := by
  match n with
  | 0 => simp
  | 1 =>
    exact (colorable_one_iff.mpr cycleGraph_one_eq_bot).chromaticNumber_le.trans (by decide)
  | m + 2 => simpa using (cycleGraph.tricoloring (m + 2)).colorable.chromaticNumber_le

/-- For `3 ≤ n`, the chromatic index of `cycleGraph n` equals its chromatic number. -/
theorem chromaticNumber_lineGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).lineGraph.chromaticNumber = (cycleGraph n).chromaticNumber := by
  obtain ⟨e⟩ := cycleGraph_lineGraph_iso hn
  exact chromaticNumber_congr e

/-- For even `n ≥ 3`, `cycleGraph n` has chromatic index `2`. -/
theorem chromaticNumber_lineGraph_cycleGraph_of_even {n : ℕ} (hn : 3 ≤ n) (hEven : Even n) :
    (cycleGraph n).lineGraph.chromaticNumber = 2 := by
  rw [chromaticNumber_lineGraph_cycleGraph hn,
    chromaticNumber_cycleGraph_of_even n (by omega) hEven]

/-- For odd `n ≥ 3`, `cycleGraph n` has chromatic index `3`. -/
theorem chromaticNumber_lineGraph_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).lineGraph.chromaticNumber = 3 := by
  rw [chromaticNumber_lineGraph_cycleGraph hn, chromaticNumber_cycleGraph_of_odd n (by omega) hOdd]

/-- For `3 ≤ n`, `cycleGraph n` has chromatic index at most `3`. -/
theorem chromaticNumber_lineGraph_cycleGraph_le_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).lineGraph.chromaticNumber ≤ 3 := by
  rw [chromaticNumber_lineGraph_cycleGraph hn]
  exact chromaticNumber_cycleGraph_le_three n

end Preliminaries

/-! ### §§2.1–2.3 Chromatic number vulnerability of `cycleGraph n` -/

section ChromaticNumber

/-- For `3 ≤ n` and `1 ≤ k`, `chromaticEdgeRemoval (cycleGraph n) k` equals `n` if `k = 1`,
`n % 2` if `k = 2`, and `0` if `2 < k`. -/
theorem chromaticEdgeRemoval_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    chromaticEdgeRemoval (cycleGraph n) k =
      if k = 1 then n else if k = 2 then n % 2 else 0 := by
  split_ifs with hk1 hk2
  · subst hk1
    rw [chromaticEdgeRemoval_one, edgeSet_ncard_cycleGraph hn]
  · subst hk2
    by_cases hEven : Even n
    · rw [Nat.even_iff.mp hEven, chromaticEdgeRemoval_eq_zero_iff hk,
        chromaticNumber_cycleGraph_of_even n (by omega) hEven]
      rfl
    · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
      rw [Nat.odd_iff.mp hOdd]
      apply le_antisymm
      · have hle := chromaticEdgeRemoval_le_card_edgeFinset_sub (cycleGraph n) (k := 2)
          pathGraph_le_cycleGraph (chromaticNumber_pathGraph_le_two n)
        rw [card_edgeFinset_cycleGraph hn, SimpleGraph.card_edgeFinset_pathGraph] at hle
        omega
      · have hne0 : chromaticEdgeRemoval (cycleGraph n) 2 ≠ 0 := by
          rw [ne_eq, chromaticEdgeRemoval_eq_zero_iff hk,
            chromaticNumber_cycleGraph_of_odd n (by omega) hOdd]
          decide
        omega
  · rw [chromaticEdgeRemoval_eq_zero_iff hk]
    exact (chromaticNumber_cycleGraph_le_three n).trans (by exact_mod_cast (by omega : 3 ≤ k))

/-- For `3 ≤ n` and `1 ≤ k`, `chromaticVertexRemoval (cycleGraph n) k` equals `0` if `3 ≤ k`,
and `n % 2 + (2 - k) * (n / 2)` if `k < 3`. -/
theorem chromaticVertexRemoval_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    chromaticVertexRemoval (cycleGraph n) k =
      if 3 ≤ k then 0 else n % 2 + (2 - k) * (n / 2) := by
  split_ifs with hk3
  · rw [chromaticVertexRemoval_eq_zero_iff]
    exact (chromaticNumber_cycleGraph_le_three n).trans (by exact_mod_cast hk3)
  · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · have hfail : ¬ (cycleGraph n).chromaticNumber ≤ (1 : ℕ) := by
        by_cases hEven : Even n
        · rw [chromaticNumber_cycleGraph_of_even n (by omega) hEven]; decide
        · rw [chromaticNumber_cycleGraph_of_odd n (by omega) (Nat.not_even_iff_odd.mp hEven)]
          decide
      rw [chromaticVertexRemoval_eq_one_add_of_induce_iso hfail
        (cycleGraph_induce_compl_singleton_iso hn), chromaticVertexRemoval_pathGraph hk]
      simp only [Nat.not_ofNat_le_one, ↓reduceIte]
      omega
    · by_cases hEven : Even n
      · rw [Nat.even_iff.mp hEven, Nat.sub_self, zero_mul, add_zero,
          chromaticVertexRemoval_eq_zero_iff,
          chromaticNumber_cycleGraph_of_even n (by omega) hEven]
        rfl
      · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
        have hfail : ¬ (cycleGraph n).chromaticNumber ≤ (2 : ℕ) := by
          rw [chromaticNumber_cycleGraph_of_odd n (by omega) hOdd]; decide
        rw [chromaticVertexRemoval_eq_one_add_of_induce_iso hfail
          (cycleGraph_induce_compl_singleton_iso hn), chromaticVertexRemoval_pathGraph hk,
          Nat.odd_iff.mp hOdd]
        simp

/-- For `3 ≤ n`, `1 ≤ k`, and `j ≤ n / 2`, `chromaticMixedRemoval (cycleGraph n) k j` equals `1`
if `n` is odd, `k = 2`, and `j = 0`; `n - 2 * j` if `k = 1`; and `0` otherwise. -/
theorem chromaticMixedRemoval_cycleGraph {n k j : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hj : j ≤ n / 2) :
    chromaticMixedRemoval (cycleGraph n) k j =
      if Odd n ∧ k = 2 ∧ j = 0 then 1 else if k = 1 then n - 2 * j else 0 := by
  have hjcard : j ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  split_ifs with h1 hk1
  · obtain ⟨hOdd, rfl, rfl⟩ := h1
    rw [chromaticMixedRemoval_zero, chromaticEdgeRemoval_cycleGraph hn hk]
    simpa using Nat.odd_iff.mp hOdd
  · subst hk1
    by_cases hj0 : j = 0
    · subst hj0
      rw [chromaticMixedRemoval_zero, chromaticEdgeRemoval_cycleGraph hn hk]
      simp
    · rw [chromaticMixedRemoval_eq_of_induce_iso hk (by omega) hjcard
          (cycleGraph_induce_compl_singleton_iso hn),
        chromaticMixedRemoval_pathGraph hk (by omega : j - 1 ≤ (n - 1) / 2)]
      split_ifs with hp
      · omega
      · omega
  · refine chromaticMixedRemoval_eq_zero_of_chromaticVertexRemoval_le ?_ hjcard
    rw [chromaticVertexRemoval_cycleGraph hn hk]
    rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
    · by_cases hOdd : Odd n
      · have hmod : n % 2 = 1 := Nat.odd_iff.mp hOdd
        have hj0 : j ≠ 0 := fun hj0 ↦ h1 ⟨hOdd, rfl, hj0⟩
        simp only [show ¬(3 ≤ 2) by omega, ↓reduceIte, hmod, Nat.sub_self,
          zero_mul, add_zero]
        omega
      · have hmod : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hOdd)
        simp [hmod]
    · simp [hk3]

end ChromaticNumber

/-! ### §§3.1–3.3 Chromatic index vulnerability of `cycleGraph n` -/

section ChromaticIndex

/-- For `3 ≤ n` and `1 ≤ k`, `chromaticIndexEdgeRemoval (cycleGraph n) k` equals `0` if `2 < k`,
`n % 2` if `k = 2`, and `1 + (n - 1) / 2` if `k = 1`. -/
theorem chromaticIndexEdgeRemoval_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    chromaticIndexEdgeRemoval (cycleGraph n) k =
      if 2 < k then 0 else if k = 2 then n % 2 else 1 + (n - 1) / 2 := by
  split_ifs with hk2 hk_eq2
  · rw [chromaticIndexEdgeRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_cycleGraph_le_three hn).trans (by exact_mod_cast hk2)
  · subst hk_eq2
    by_cases hEven : Even n
    · rw [Nat.even_iff.mp hEven, chromaticIndexEdgeRemoval_eq_zero_iff,
        chromaticNumber_lineGraph_cycleGraph_of_even hn hEven]
      rfl
    · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
      rw [Nat.odd_iff.mp hOdd]
      apply le_antisymm
      · have hle := chromaticIndexEdgeRemoval_le_card_edgeFinset_sub (cycleGraph n) (k := 2)
          pathGraph_le_cycleGraph (chromaticNumber_lineGraph_pathGraph_le_two n)
        rw [card_edgeFinset_cycleGraph hn, SimpleGraph.card_edgeFinset_pathGraph] at hle
        omega
      · have hne0 : chromaticIndexEdgeRemoval (cycleGraph n) 2 ≠ 0 := by
          rw [ne_eq, chromaticIndexEdgeRemoval_eq_zero_iff,
            chromaticNumber_lineGraph_cycleGraph_of_odd hn hOdd]
          decide
        omega
  · obtain rfl : k = 1 := by omega
    apply le_antisymm
    · obtain ⟨H, hHP, hHchr, hHcard⟩ :=
        exists_le_chromaticIndexEdgeRemoval_eq_sdiff (pathGraph n) 1
      have hle :=
        chromaticIndexEdgeRemoval_le_sdiff_of_le (hHP.trans pathGraph_le_cycleGraph) hHchr
      have hHle : H.edgeSet.ncard ≤ (pathGraph n).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hHP) (Set.toFinite _)
      rw [chromaticIndexEdgeRemoval_pathGraph le_rfl, edgeSet_ncard_pathGraph] at hHcard
      simp only [lt_self_iff_false, ↓reduceIte] at hHcard
      rw [edgeSet_ncard_pathGraph] at hHle
      rw [edgeSet_ncard_cycleGraph hn] at hle
      omega
    · refine le_chromaticIndexEdgeRemoval_of_forall_le_edgeFinset (cycleGraph n)
        fun H _ _ hHchr ↦ ?_
      have h2 := two_mul_card_edgeFinset_le_card_of_lineGraph_le_one hHchr
      rw [Fintype.card_fin] at h2
      rw [card_edgeFinset_cycleGraph hn]
      omega

/-- Path-reduction formulation of `chromaticIndexVertexRemoval (cycleGraph n) k` for `3 ≤ n` and
`1 ≤ k`, giving `1 + chromaticIndexVertexRemoval (pathGraph (n - 1)) k` when `k = 1`. -/
theorem chromaticIndexVertexRemoval_cycleGraph_eq_pathGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    chromaticIndexVertexRemoval (cycleGraph n) k =
      if 3 ≤ k then 0
      else if k = 2 then n % 2
      else 1 + chromaticIndexVertexRemoval (pathGraph (n - 1)) k := by
  split_ifs with hk3 hk2
  · rw [chromaticIndexVertexRemoval_eq_zero_iff]
    exact (chromaticNumber_lineGraph_cycleGraph_le_three hn).trans (by exact_mod_cast hk3)
  · subst hk2
    by_cases hEven : Even n
    · rw [Nat.even_iff.mp hEven, chromaticIndexVertexRemoval_eq_zero_iff,
        chromaticNumber_lineGraph_cycleGraph_of_even hn hEven]
      rfl
    · have hOdd : Odd n := Nat.not_even_iff_odd.mp hEven
      have hfail : ¬ (cycleGraph n).lineGraph.chromaticNumber ≤ (2 : ℕ) := by
        rw [chromaticNumber_lineGraph_cycleGraph_of_odd hn hOdd]; decide
      rw [chromaticIndexVertexRemoval_eq_one_add_of_induce_iso hfail
        (cycleGraph_induce_compl_singleton_iso hn), chromaticIndexVertexRemoval_pathGraph hk,
        Nat.odd_iff.mp hOdd]
      simp
  · obtain rfl : k = 1 := by omega
    have hfail : ¬ (cycleGraph n).lineGraph.chromaticNumber ≤ (1 : ℕ) := by
      by_cases hEven : Even n
      · rw [chromaticNumber_lineGraph_cycleGraph_of_even hn hEven]; decide
      · rw [chromaticNumber_lineGraph_cycleGraph_of_odd hn (Nat.not_even_iff_odd.mp hEven)]
        decide
    exact chromaticIndexVertexRemoval_eq_one_add_of_induce_iso hfail
      (cycleGraph_induce_compl_singleton_iso hn)

/-- Closed-form formula for `chromaticIndexVertexRemoval (cycleGraph n) k` when `3 ≤ n` and
`1 ≤ k`: `0` if `3 ≤ k`, `n % 2` if `k = 2`, and `1 + (n - 1) / 3` if `k = 1`. -/
theorem chromaticIndexVertexRemoval_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    chromaticIndexVertexRemoval (cycleGraph n) k =
      if 3 ≤ k then 0 else if k = 2 then n % 2 else 1 + (n - 1) / 3 := by
  rw [chromaticIndexVertexRemoval_cycleGraph_eq_pathGraph hn hk]
  split_ifs with hk3 hk2
  · rfl
  · rfl
  · obtain rfl : k = 1 := by omega
    rw [chromaticIndexVertexRemoval_pathGraph le_rfl]
    simp

/-- Piecewise reduction formula for `chromaticIndexMixedRemoval (cycleGraph n) k j` when `3 ≤ n`,
`1 ≤ k`, and `j ≤ n / 2`. -/
theorem chromaticIndexMixedRemoval_cycleGraph {n k j : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hj : j ≤ n / 2) :
    chromaticIndexMixedRemoval (cycleGraph n) k j =
      if j = 0 then chromaticIndexEdgeRemoval (cycleGraph n) k
      else if 3 ≤ k then 0
      else if k = 2 then 0
      else chromaticIndexMixedRemoval (pathGraph (n - 1)) k (j - 1) := by
  have hjcard : j ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  split_ifs with hj0 hk3 hk2
  · subst hj0
    exact chromaticIndexMixedRemoval_zero (cycleGraph n) k
  · refine chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le ?_ hjcard
    rw [chromaticIndexVertexRemoval_cycleGraph hn hk]
    simp [hk3]
  · subst hk2
    refine chromaticIndexMixedRemoval_eq_zero_of_chromaticIndexVertexRemoval_le ?_ hjcard
    rw [chromaticIndexVertexRemoval_cycleGraph hn hk]
    simp only [show ¬(3 ≤ 2) by omega, ↓reduceIte]
    omega
  · exact chromaticIndexMixedRemoval_eq_of_induce_iso (by omega) hjcard
      (cycleGraph_induce_compl_singleton_iso hn)

/-- Closed-form evaluation of `chromaticIndexMixedRemoval (cycleGraph n) k j` when `3 ≤ n`,
`1 ≤ k`, and `j ≤ n / 2`: `1` if `n` is odd, `k = 2`, and `j = 0`; `(n + 1 - 3 * j) / 2` if
`k = 1` and `3 * j < n`; and `0` otherwise. -/
theorem chromaticIndexMixedRemoval_cycleGraph_eval {n k j : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hj : j ≤ n / 2) :
    chromaticIndexMixedRemoval (cycleGraph n) k j =
      if Odd n ∧ k = 2 ∧ j = 0 then 1
      else if k = 1 ∧ 3 * j < n then (n + 1 - 3 * j) / 2
      else 0 := by
  rw [chromaticIndexMixedRemoval_cycleGraph hn hk hj]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, chromaticIndexEdgeRemoval_cycleGraph hn hk, and_true, mul_zero]
    by_cases hOdd : Odd n
    · have hmod : n % 2 = 1 := Nat.odd_iff.mp hOdd
      simp only [hOdd, true_and, hmod]
      split_ifs <;> omega
    · have hmod : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hOdd)
      simp only [hOdd, false_and, ↓reduceIte, hmod]
      split_ifs <;> omega
  · have hj_sub : j - 1 ≤ (n - 1) / 2 := by omega
    simp only [hj0, ↓reduceIte, and_false, chromaticIndexMixedRemoval_pathGraph hk hj_sub]
    split_ifs <;> omega

end ChromaticIndex

end Papers.arxiv_2212_01284
