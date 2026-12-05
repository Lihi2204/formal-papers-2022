module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import Papers.arxiv_2211_09327.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exact Domination and Metric Dimension Invariants for Path and Cycle Graphs

This module computes all six domination and metric-dimension invariants from `arXiv:2211.09327v1`
under standard Lean axioms on the canonical path graph `SimpleGraph.pathGraph n` ($P_n$) and cycle
graph `SimpleGraph.cycleGraph n` ($C_n$).

## Main declarations

- **Path graphs ($P_n$)**:
  - Two-vertex resolvability: `isMetricGenerator_pathGraph_of_two_le_card`,
    `isEdgeMetricGenerator_pathGraph_of_two_le_card`.
  - Classical invariants: `dominationNumber_pathGraph`, `dominationNumber_pathGraph_eq_ceil`,
    `veDomNum_pathGraph`, `veDomNum_pathGraph_eq_floor`, `metricDim_pathGraph`,
    `edgeMetricDim_pathGraph_two`, `edgeMetricDim_pathGraph`.
  - Dominant metric dimension: `domMetricDim_pathGraph_two`, `domMetricDim_pathGraph_three`,
    `domMetricDim_pathGraph_four`, `domMetricDim_pathGraph_of_five_le`,
    `domMetricDim_pathGraph_eq_div_of_five_le`, `domMetricDim_pathGraph_eq_ceil_of_five_le`,
    `domMetricDim_pathGraph`.
  - Vertex-edge dominant edge metric dimension: `veDomEdgeMetricDim_pathGraph_of_le_three`,
    `veDomEdgeMetricDim_pathGraph_three`, `veDomEdgeMetricDim_pathGraph_of_four_le_of_le_five`,
    `veDomEdgeMetricDim_pathGraph_eq_two_of_four_le_of_le_five`,
    `veDomEdgeMetricDim_pathGraph_of_six_le`, `veDomEdgeMetricDim_pathGraph_eq_div_of_six_le`,
    `veDomEdgeMetricDim_pathGraph_eq_floor_of_six_le`, `veDomEdgeMetricDim_pathGraph`, and
    `veDomEdgeMetricDim_pathGraph_le_domMetricDim`.
- **Cycle graphs ($C_n$, $n \ge 3$)**:
  - Modular reflection and classical invariants: `add_eq_add_of_dist_cycleGraph_eq`,
    `mod_add_eq_two_mul_of_dist_cycleGraph_eq`, `dominationNumber_cycleGraph`,
    `dominationNumber_cycleGraph_eq_ceil`, `veDomNum_cycleGraph`, `veDomNum_cycleGraph_eq_floor`,
    `metricDim_cycleGraph`, `edgeMetricDim_cycleGraph`.
  - Dominant metric dimension: `domMetricDim_cycleGraph_of_le_five`, `domMetricDim_cycleGraph_six`,
    `domMetricDim_cycleGraph_of_seven_le`, `domMetricDim_cycleGraph_eq_div_of_seven_le`,
    `domMetricDim_cycleGraph_eq_ceil_of_seven_le`, `domMetricDim_cycleGraph`.
  - Vertex-edge dominant edge metric dimension: `veDomEdgeMetricDim_cycleGraph_of_le_seven`,
    `veDomEdgeMetricDim_cycleGraph_eq_two_of_le_seven`,
    `veDomEdgeMetricDim_cycleGraph_eight_eq_add_one`, `veDomEdgeMetricDim_cycleGraph_eight`,
    `veDomEdgeMetricDim_cycleGraph_of_nine_le`, `veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le`,
    `veDomEdgeMetricDim_cycleGraph_eq_floor_of_nine_le`, `veDomEdgeMetricDim_cycleGraph`,
    `veDomEdgeMetricDim_cycleGraph_le_domMetricDim`, and
    `not_isIsolatingSet_cycleGraph_twelve_step_five`.

## Source correspondence

- Section 2 (`\label{prelim}`):
  - `dominationNumber_pathGraph`, `dominationNumber_pathGraph_eq_ceil`,
    `domMetricDim_pathGraph_of_five_le`, `domMetricDim_pathGraph_eq_div_of_five_le`,
    `domMetricDim_pathGraph_eq_ceil_of_five_le`, `dominationNumber_cycleGraph`,
    `dominationNumber_cycleGraph_eq_ceil`, `domMetricDim_cycleGraph_of_seven_le`,
    `domMetricDim_cycleGraph_eq_div_of_seven_le`, `domMetricDim_cycleGraph_eq_ceil_of_seven_le`
    (Susilowati et al.).
  - `metricDim_pathGraph`, `edgeMetricDim_pathGraph_two`, `edgeMetricDim_pathGraph`
    (`\label{tab:EP}`), `metricDim_cycleGraph`, `edgeMetricDim_cycleGraph` (`\label{tab:EC}`).
  - `veDomNum_pathGraph`, `veDomNum_pathGraph_eq_floor`, `veDomNum_cycleGraph`,
    `veDomNum_cycleGraph_eq_floor` (`\label{tab:DP}`).
- Section 3.1 (`\label{sec3}`):
  - `isMetricGenerator_pathGraph_of_two_le_card`, `isEdgeMetricGenerator_pathGraph_of_two_le_card`,
    `veDomEdgeMetricDim_pathGraph_of_le_three`, `veDomEdgeMetricDim_pathGraph_three`,
    `veDomEdgeMetricDim_pathGraph_of_four_le_of_le_five`,
    `veDomEdgeMetricDim_pathGraph_eq_two_of_four_le_of_le_five`,
    `veDomEdgeMetricDim_pathGraph_of_six_le`, `veDomEdgeMetricDim_pathGraph_eq_div_of_six_le`,
    `veDomEdgeMetricDim_pathGraph_eq_floor_of_six_le`, `veDomEdgeMetricDim_pathGraph`.
  - `add_eq_add_of_dist_cycleGraph_eq`, `mod_add_eq_two_mul_of_dist_cycleGraph_eq`,
    `veDomEdgeMetricDim_cycleGraph_of_le_seven`, `veDomEdgeMetricDim_cycleGraph_eq_two_of_le_seven`,
    `veDomEdgeMetricDim_cycleGraph_eight_eq_add_one`, `veDomEdgeMetricDim_cycleGraph_eight`,
    `veDomEdgeMetricDim_cycleGraph_of_nine_le`, `veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le`,
    `veDomEdgeMetricDim_cycleGraph_eq_floor_of_nine_le`, `veDomEdgeMetricDim_cycleGraph`,
    `not_isIsolatingSet_cycleGraph_twelve_step_five`.
- Section 6, Table 2 (`\label{tab:COM}`):
  - `domMetricDim_pathGraph_two`, `domMetricDim_pathGraph_three`, `domMetricDim_pathGraph_four`,
    `domMetricDim_pathGraph`, `veDomEdgeMetricDim_pathGraph_le_domMetricDim`.
  - `domMetricDim_cycleGraph_of_le_five`, `domMetricDim_cycleGraph_six`,
    `domMetricDim_cycleGraph`, `veDomEdgeMetricDim_cycleGraph_le_domMetricDim`.

## Formalization notes

In Case 6 ($n \ge 9$) of the cycle-graph proof in Section 3.1, the printed witness uses step-$5$
indices $u_{1 + 5i}$, which leaves edges un-dominated when $n \ge 10$ (see
`not_isIsolatingSet_cycleGraph_twelve_step_five` on $C_{12}$, where $\{0, 5, 10\}$ fails to
vertex-edge dominate edge $\{2, 3\}$). Using step-$4$ spacing $\{u_{1 + 4i} : 0 \le i <
\lfloor(n + 3)/4\rfloor\}$ vertex-edge dominates all edges and resolves $C_n$ for every $n \ge 9$,
confirming the stated formula $\gamma_{emd}(C_n) = \lfloor(n + 3)/4\rfloor$.
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Arithmetic and General Degree/Domination Helpers -/

section Helpers

private lemma nat_ceil_div_three (n : ℕ) : Nat.ceil ((n : ℚ) / 3) = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have hle : n ≤ (n + 2) / 3 * 3 := by omega
    exact_mod_cast hle
  · rcases Nat.eq_zero_or_pos ((n + 2) / 3) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hlt : (n + 2) / 3 - 1 < Nat.ceil ((n : ℚ) / 3) := by
        rw [Nat.lt_ceil, lt_div_iff₀ (by norm_num)]
        have hlt' : ((n + 2) / 3 - 1) * 3 < n := by omega
        exact_mod_cast hlt'
      omega

private lemma nat_floor_add_two_div_four (n : ℕ) :
    Nat.floor (((n : ℚ) + 2) / 4) = (n + 2) / 4 := by
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    have hle : (n + 2) / 4 * 4 ≤ n + 2 := by omega
    exact_mod_cast hle
  · rw [div_lt_iff₀ (by norm_num)]
    have hlt : n + 2 < ((n + 2) / 4 + 1) * 4 := by omega
    exact_mod_cast hlt

private lemma nat_floor_add_three_div_four (n : ℕ) :
    Nat.floor (((n : ℚ) + 3) / 4) = (n + 3) / 4 := by
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    have hle : (n + 3) / 4 * 4 ≤ n + 3 := by omega
    exact_mod_cast hle
  · rw [div_lt_iff₀ (by norm_num)]
    have hlt : n + 3 < ((n + 3) / 4 + 1) * 4 := by omega
    exact_mod_cast hlt

private lemma dominationNumber_ge_of_closedNeighbor_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, (G.closedNeighborFinset v).card ≤ 3) :
    (n + 2) / 3 ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have huniv := (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS
  have hn : n ≤ S.card * 3 := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (G.finsetClosedNeighborFinset S).card := by rw [huniv]
      _ ≤ (S.biUnion G.closedNeighborFinset).card := by
        rw [G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
      _ ≤ ∑ v ∈ S, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = S.card * 3 := by simp
  omega

private lemma maxDegree_le_two_of_degree_le_two {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v ≤ 2) :
    G.maxDegree ≤ 2 := by
  cases isEmpty_or_nonempty (Fin n)
  · simp
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    exact hw.trans_le (hdeg w)

end Helpers

/-! ### 2. Path Graph `pathGraph n` -/

section PathGraph

private def pEdge {n : ℕ} (i : ℕ) (hi : i + 1 < n) : Sym2 (Fin n) :=
  s(⟨i, by omega⟩, ⟨i + 1, hi⟩)

private lemma pEdge_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    pEdge i hi = s(⟨i, by omega⟩, ⟨i + 1, hi⟩) := rfl

private lemma pEdge_mem_edgeSet {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    pEdge i hi ∈ (pathGraph n).edgeSet := by
  rw [pEdge_eq, mem_edgeSet, pathGraph_adj]
  exact Or.inl rfl

private lemma exists_pEdge_of_mem_edgeSet {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (pathGraph n).edgeSet) :
    ∃ (i : ℕ) (hi : i + 1 < n), e = pEdge i hi := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, pathGraph_adj] at he
    rcases he with hxy | hyx
    · have hi : x.val + 1 < n := hxy ▸ y.isLt
      refine ⟨x.val, hi, ?_⟩
      rw [pEdge_eq, show (⟨x.val, by omega⟩ : Fin n) = x from Fin.ext rfl,
        show (⟨x.val + 1, hi⟩ : Fin n) = y from Fin.ext hxy]
    · have hi : y.val + 1 < n := hyx ▸ x.isLt
      refine ⟨y.val, hi, ?_⟩
      rw [pEdge_eq, show (⟨y.val, by omega⟩ : Fin n) = y from Fin.ext rfl,
        show (⟨y.val + 1, hi⟩ : Fin n) = x from Fin.ext hyx, Sym2.eq_swap]

private lemma pEdge_inj {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (heq : pEdge i hi = pEdge j hj) : i = j := by
  rw [pEdge_eq, pEdge_eq, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact congrArg Fin.val h1
  · simp only [Fin.ext_iff] at h1 h2; omega

private lemma card_edgeFinset_pathGraph (n : ℕ) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  have himg : (pathGraph n).edgeFinset =
      Finset.univ.image (fun i : Fin (n - 1) ↦ pEdge i.val (by omega)) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun he ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ pEdge_mem_edgeSet i.val (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := exists_pEdge_of_mem_edgeSet he
    exact ⟨⟨i, by omega⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (pEdge_inj (by omega) (by omega) hij)

private lemma degree_pathGraph_le_two (n : ℕ) (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  have hv := v.isLt
  have hsub : (pathGraph n).neighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (n - 1) (v.val + 1), by omega⟩} : Finset (Fin n)) := by
    intro w hw
    rw [mem_neighborFinset, pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_closedNeighborFinset_pathGraph_le_three (n : ℕ) (v : Fin n) :
    ((pathGraph n).closedNeighborFinset v).card ≤ 3 := by
  have hv := v.isLt
  have hsub : (pathGraph n).closedNeighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, v, ⟨min (n - 1) (v.val + 1), by omega⟩} : Finset (Fin n)) := by
    intro w hw
    rw [mem_closedNeighborFinset, pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

private def pathDomWitness (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n) :=
  (Finset.range ((n + 2) / 3)).image fun k ↦ ⟨min (n - 1) (3 * k + 1), by omega⟩

private lemma card_pathDomWitness {n : ℕ} (hn : 1 ≤ n) :
    (pathDomWitness n hn).card = (n + 2) / 3 := by
  rw [pathDomWitness, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  simp only [Fin.ext_iff] at heq
  omega

private lemma isDominatingSet_pathDomWitness {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsDominatingSet (pathDomWitness n hn : Set (Fin n)) := by
  rw [isDominatingSet_iff]
  intro u hu
  let w : Fin n := ⟨min (n - 1) (3 * (u.val / 3) + 1), by omega⟩
  have hw : w ∈ pathDomWitness n hn :=
    Finset.mem_image.mpr ⟨u.val / 3, Finset.mem_range.mpr (by omega), rfl⟩
  have hne : u ≠ w := fun h ↦ hu (h ▸ hw)
  have hne_val : u.val ≠ w.val := Fin.val_ne_of_ne hne
  refine ⟨w, hw, pathGraph_adj.mpr ?_⟩
  dsimp [w] at hne_val ⊢
  omega

/-- Every subset of `pathGraph n` containing at least two vertices is a metric generator. -/
theorem isMetricGenerator_pathGraph_of_two_le_card {n : ℕ} {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) : (pathGraph n).IsMetricGenerator (S : Set (Fin n)) := by
  rw [isMetricGenerator_iff]
  intro x y hxy
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hda : Int.natAbs ((a.val : ℤ) - x.val) = Int.natAbs ((a.val : ℤ) - y.val) := by
    have h := hxy a ha
    simpa only [edist_pathGraph, Nat.cast_inj] using h
  have hdb : Int.natAbs ((b.val : ℤ) - x.val) = Int.natAbs ((b.val : ℤ) - y.val) := by
    have h := hxy b hb
    simpa only [edist_pathGraph, Nat.cast_inj] using h
  have hab_val : a.val ≠ b.val := Fin.val_ne_of_ne hab
  rw [Int.natAbs_eq_natAbs_iff] at hda hdb
  exact Fin.ext (by omega)

private lemma two_mul_edgeDist_pathGraph_pEdge {n i : ℕ} (hi : i + 1 < n) (a : Fin n) :
    (2 * ((pathGraph n).edgeDist a (pEdge i hi) : ℤ) + 1) =
      Int.natAbs ((2 * (i : ℤ) + 1) - 2 * (a.val : ℤ)) := by
  rw [pEdge_eq, edgeDist_mk, dist_pathGraph, dist_pathGraph]
  rcases le_or_gt a.val i with hle | hgt
  · have h1 : Int.natAbs ((a.val : ℤ) - i) = i - a.val := by omega
    have h2 : Int.natAbs ((a.val : ℤ) - (i + 1 : ℕ)) = i + 1 - a.val := by omega
    rw [h1, h2]; omega
  · have h1 : Int.natAbs ((a.val : ℤ) - i) = a.val - i := by omega
    have h2 : Int.natAbs ((a.val : ℤ) - (i + 1 : ℕ)) = a.val - (i + 1) := by omega
    rw [h1, h2]; omega

/-- Every subset of `pathGraph n` containing at least two vertices is an edge metric generator. -/
theorem isEdgeMetricGenerator_pathGraph_of_two_le_card {n : ℕ} {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) : (pathGraph n).IsEdgeMetricGenerator (S : Set (Fin n)) := by
  rw [isEdgeMetricGenerator_iff]
  intro e₁ e₂ heq
  obtain ⟨i, hi, he₁⟩ := exists_pEdge_of_mem_edgeSet e₁.2
  obtain ⟨j, hj, he₂⟩ := exists_pEdge_of_mem_edgeSet e₂.2
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h_ed : ∀ v ∈ S, (pathGraph n).edgeDist v (pEdge i hi) =
      (pathGraph n).edgeDist v (pEdge j hj) := fun v hv ↦ by
    have h := heq v hv
    rw [he₁, he₂, ← hconn.coe_edgeDist_eq_edgeEDist, ← hconn.coe_edgeDist_eq_edgeEDist,
      Nat.cast_inj] at h
    exact h
  have hda : Int.natAbs ((2 * (i : ℤ) + 1) - 2 * (a.val : ℤ)) =
      Int.natAbs ((2 * (j : ℤ) + 1) - 2 * (a.val : ℤ)) := by
    have h := congrArg (fun d : ℕ ↦ 2 * (d : ℤ) + 1) (h_ed a ha)
    rwa [two_mul_edgeDist_pathGraph_pEdge, two_mul_edgeDist_pathGraph_pEdge, Nat.cast_inj] at h
  have hdb : Int.natAbs ((2 * (i : ℤ) + 1) - 2 * (b.val : ℤ)) =
      Int.natAbs ((2 * (j : ℤ) + 1) - 2 * (b.val : ℤ)) := by
    have h := congrArg (fun d : ℕ ↦ 2 * (d : ℤ) + 1) (h_ed b hb)
    rwa [two_mul_edgeDist_pathGraph_pEdge, two_mul_edgeDist_pathGraph_pEdge, Nat.cast_inj] at h
  have hab_val : a.val ≠ b.val := Fin.val_ne_of_ne hab
  rw [Int.natAbs_eq_natAbs_iff] at hda hdb
  have hij : i = j := by omega
  subst hij
  exact Subtype.ext (he₁.trans he₂.symm)

/-- For `1 ≤ n`, the domination number of `pathGraph n` equals `(n + 2) / 3`. -/
theorem dominationNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).dominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ (dominationNumber_ge_of_closedNeighbor_le_three
    (card_closedNeighborFinset_pathGraph_le_three n))
  exact ((pathGraph n).dominationNumber_le_of_isDominatingSet
    (isDominatingSet_pathDomWitness hn)).trans_eq (card_pathDomWitness hn)

/-- Rational ceiling form of the domination number of `pathGraph n`:
$\gamma(P_n) = \lceil n / 3 \rceil$ for `1 ≤ n`. -/
theorem dominationNumber_pathGraph_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).dominationNumber = Nat.ceil ((n : ℚ) / 3) := by
  rw [dominationNumber_pathGraph hn, nat_ceil_div_three]

private def pathVEDomWitness (n : ℕ) (hn : 2 ≤ n) : Finset (Fin n) :=
  (Finset.range ((n + 2) / 4)).image fun k ↦ ⟨min (n - 1) (4 * k + 2), by omega⟩

private lemma card_pathVEDomWitness {n : ℕ} (hn : 2 ≤ n) :
    (pathVEDomWitness n hn).card = (n + 2) / 4 := by
  rw [pathVEDomWitness, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  simp only [Fin.ext_iff] at heq
  omega

private lemma isIsolatingSet_pathVEDomWitness {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsIsolatingSet (pathVEDomWitness n hn : Set (Fin n)) := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩
  obtain ⟨i, hi, rfl⟩ := exists_pEdge_of_mem_edgeSet he
  let w : Fin n := ⟨min (n - 1) (4 * (i / 4) + 2), by omega⟩
  have hw : w ∈ pathVEDomWitness n hn :=
    Finset.mem_image.mpr ⟨i / 4, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨w, hw, ?_⟩
  dsimp only; rw [pEdge_eq, veDominatesEdge_mk]
  simp only [Fin.ext_iff, pathGraph_adj, w]
  omega

/-- For `2 ≤ n`, the vertex-edge domination number of `pathGraph n` equals `(n + 2) / 4`. -/
theorem veDomNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    veDomNum (pathGraph n) = (n + 2) / 4 := by
  refine le_antisymm ?_ ?_
  · exact (veDomNum_le_of_isIsolatingSet (isIsolatingSet_pathVEDomWitness hn)).trans_eq
      (card_pathVEDomWitness hn)
  · have hcard := card_edgeFinset_le_veDomNum_mul_maxDegree_sq (pathGraph n)
    rw [card_edgeFinset_pathGraph] at hcard
    have hΔ : (pathGraph n).maxDegree ^ 2 ≤ 4 := by
      have h2 := maxDegree_le_two_of_degree_le_two (degree_pathGraph_le_two n)
      exact (Nat.pow_le_pow_left h2 2).trans_eq rfl
    have hmul : n - 1 ≤ veDomNum (pathGraph n) * 4 :=
      hcard.trans (Nat.mul_le_mul_left _ hΔ)
    omega

/-- Rational floor form of the vertex-edge domination number of `pathGraph n`:
$\gamma_{ve}(P_n) = \lfloor (n + 2) / 4 \rfloor$ for `2 ≤ n`. -/
theorem veDomNum_pathGraph_eq_floor {n : ℕ} (hn : 2 ≤ n) :
    veDomNum (pathGraph n) = Nat.floor (((n : ℚ) + 2) / 4) := by
  rw [veDomNum_pathGraph hn, nat_floor_add_two_div_four]

private lemma isMetricGenerator_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsMetricGenerator (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by
  rw [isMetricGenerator_iff]
  intro x y hxy
  have h := hxy ⟨0, hn⟩ (by simp)
  simp only [edist_pathGraph, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
    Nat.cast_inj] at h
  exact Fin.ext h

private lemma isEdgeMetricGenerator_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsEdgeMetricGenerator (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by
  rw [isEdgeMetricGenerator_iff]
  intro e₁ e₂ heq
  obtain ⟨i, hi, he₁⟩ := exists_pEdge_of_mem_edgeSet e₁.2
  obtain ⟨j, hj, he₂⟩ := exists_pEdge_of_mem_edgeSet e₂.2
  have h := heq ⟨0, hn⟩ (by simp)
  rw [he₁, he₂, pEdge_eq, pEdge_eq, edgeEDist_mk, edgeEDist_mk] at h
  simp only [edist_pathGraph, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at h
  have hi_min : min (i : ℕ∞) ((i + 1 : ℕ) : ℕ∞) = i :=
    min_eq_left (Nat.cast_le.mpr (Nat.le_succ i))
  have hj_min : min (j : ℕ∞) ((j + 1 : ℕ) : ℕ∞) = j :=
    min_eq_left (Nat.cast_le.mpr (Nat.le_succ j))
  rw [hi_min, hj_min, Nat.cast_inj] at h
  subst h
  exact Subtype.ext (he₁.trans he₂.symm)

/-- For `2 ≤ n`, the metric dimension of `pathGraph n` equals `1`. -/
theorem metricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).metricDim = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ (one_le_metricDim_of_nontrivial (pathGraph n))
  exact (metricDim_le_of_isMetricGenerator
    (isMetricGenerator_pathGraph_zero (by omega))).trans_eq (Finset.card_singleton _)

/-- The 2-vertex path `pathGraph 2` has at most one edge, so its edge metric dimension is `0`. -/
theorem edgeMetricDim_pathGraph_two : (pathGraph 2).edgeMetricDim = 0 := by
  have : Subsingleton (pathGraph 2).edgeSet := ⟨by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    obtain ⟨i, hi, rfl⟩ := exists_pEdge_of_mem_edgeSet he₁
    obtain ⟨j, hj, rfl⟩ := exists_pEdge_of_mem_edgeSet he₂
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rfl⟩
  exact edgeMetricDim_eq_zero_of_subsingleton_edgeSet (pathGraph 2)

/-- For `3 ≤ n`, the edge metric dimension of `pathGraph n` equals `1`. -/
theorem edgeMetricDim_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).edgeMetricDim = 1 := by
  have : Nontrivial (pathGraph n).edgeSet :=
    ⟨⟨pEdge 0 (by omega), pEdge_mem_edgeSet 0 (by omega)⟩,
      ⟨pEdge 1 (by omega), pEdge_mem_edgeSet 1 (by omega)⟩,
      fun h ↦ by have := pEdge_inj (by omega) (by omega) (congrArg Subtype.val h); omega⟩
  refine le_antisymm ?_ (one_le_edgeMetricDim_of_nontrivial_edgeSet (pathGraph n))
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator
    (isEdgeMetricGenerator_pathGraph_zero (by omega))).trans_eq (Finset.card_singleton _)

/-- The dominant metric dimension of `pathGraph 2` equals `1`. -/
theorem domMetricDim_pathGraph_two : domMetricDim (pathGraph 2) = 1 := by
  refine le_antisymm ?_ ?_
  · have hdom : (pathGraph 2).IsDominatingSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      rw [isDominatingSet_iff]
      intro u hu
      fin_cases u
      · exact absurd (by simp) hu
      · exact ⟨0, by simp, pathGraph_adj.mpr (Or.inr rfl)⟩
    have hgen : IsDomMetricGenerator (pathGraph 2) (({0} : Finset (Fin 2)) : Set (Fin 2)) :=
      ⟨hdom, isMetricGenerator_pathGraph_zero (by omega)⟩
    exact (domMetricDim_le_of_isDomMetricGenerator hgen).trans_eq (Finset.card_singleton _)
  · exact (metricDim_pathGraph (by omega)).symm.trans_le (metricDim_le_domMetricDim (pathGraph 2))

/-- The dominant metric dimension of `pathGraph 3` equals `2`. -/
theorem domMetricDim_pathGraph_three : domMetricDim (pathGraph 3) = 2 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 3) := {0, 1}
    have hdom : (pathGraph 3).IsDominatingSet (S : Set (Fin 3)) := by
      rw [isDominatingSet_iff]
      intro u hu
      fin_cases u
      · exact absurd (by simp [S]) hu
      · exact absurd (by simp [S]) hu
      · exact ⟨1, by simp [S], pathGraph_adj.mpr (Or.inr rfl)⟩
    have hgen : IsDomMetricGenerator (pathGraph 3) (S : Set (Fin 3)) :=
      ⟨hdom, isMetricGenerator_pathGraph_of_two_le_card (by decide : 2 ≤ S.card)⟩
    exact (domMetricDim_le_of_isDomMetricGenerator hgen).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim (pathGraph 3)
    by_contra hlt
    have hge1 : 1 ≤ S.card :=
      (metricDim_pathGraph (by omega)).symm.trans_le
        ((metricDim_le_domMetricDim (pathGraph 3)).trans_eq hcard.symm)
    have hcard1 : S.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
    fin_cases w
    · obtain ⟨v, hv, hadj⟩ := hS.1 2 (by simp)
      obtain rfl : v = 0 := Finset.mem_singleton.mp hv
      exact absurd hadj (by decide)
    · obtain ⟨v, hv, hne⟩ := hS.2 (by decide : (0 : Fin 3) ≠ 2)
      obtain rfl : v = 1 := Finset.mem_singleton.mp hv
      exact hne (by simp [edist_pathGraph])
    · obtain ⟨v, hv, hadj⟩ := hS.1 0 (by simp)
      obtain rfl : v = 2 := Finset.mem_singleton.mp hv
      exact absurd hadj (by decide)

private lemma domMetricDim_pathGraph_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    domMetricDim (pathGraph n) = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · have h1 : 1 ≤ n := by omega
    have hcard : 2 ≤ (pathDomWitness n h1).card := by rw [card_pathDomWitness h1]; omega
    have hgen : IsDomMetricGenerator (pathGraph n) (pathDomWitness n h1 : Set (Fin n)) :=
      ⟨isDominatingSet_pathDomWitness h1, isMetricGenerator_pathGraph_of_two_le_card hcard⟩
    exact (domMetricDim_le_of_isDomMetricGenerator hgen).trans_eq (card_pathDomWitness h1)
  · exact (dominationNumber_pathGraph (by omega)).symm.trans_le
      (dominationNumber_le_domMetricDim (pathGraph n))

/-- The dominant metric dimension of `pathGraph 4` equals `2`. -/
theorem domMetricDim_pathGraph_four : domMetricDim (pathGraph 4) = 2 :=
  domMetricDim_pathGraph_eq_of_four_le (by omega)

/-- For `4 < n`, the dominant metric dimension of `pathGraph n` equals its domination number. -/
theorem domMetricDim_pathGraph_of_five_le {n : ℕ} (hn : 4 < n) :
    domMetricDim (pathGraph n) = (pathGraph n).dominationNumber := by
  rw [domMetricDim_pathGraph_eq_of_four_le (by omega), dominationNumber_pathGraph (by omega)]

/-- For `4 < n`, the dominant metric dimension of `pathGraph n` equals `(n + 2) / 3`. -/
theorem domMetricDim_pathGraph_eq_div_of_five_le {n : ℕ} (hn : 4 < n) :
    domMetricDim (pathGraph n) = (n + 2) / 3 :=
  domMetricDim_pathGraph_eq_of_four_le (by omega)

/-- Rational ceiling form of the dominant metric dimension of `pathGraph n` for `4 < n`:
$\gamma_{md}(P_n) = \lceil n / 3 \rceil$. -/
theorem domMetricDim_pathGraph_eq_ceil_of_five_le {n : ℕ} (hn : 4 < n) :
    domMetricDim (pathGraph n) = Nat.ceil ((n : ℚ) / 3) := by
  rw [domMetricDim_pathGraph_eq_div_of_five_le hn, nat_ceil_div_three]

/-- Unified formula for the dominant metric dimension of `pathGraph n` for all `2 ≤ n`:
`2` when `n = 3`, and `(n + 2) / 3` otherwise. -/
theorem domMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    domMetricDim (pathGraph n) = if n = 3 then 2 else (n + 2) / 3 := by
  rcases eq_or_ne n 3 with rfl | hne
  · simp [domMetricDim_pathGraph_three]
  · simp only [hne, ↓reduceIte]
    rcases eq_or_ne n 2 with rfl | hne2
    · exact domMetricDim_pathGraph_two
    · exact domMetricDim_pathGraph_eq_of_four_le (by omega)

/-- For `2 ≤ n` and `n ≤ 3`, `veDomEdgeMetricDim (pathGraph n) = 1`. -/
theorem veDomEdgeMetricDim_pathGraph_of_le_three {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    veDomEdgeMetricDim (pathGraph n) = 1 := by
  have hne_bot : pathGraph n ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    rw [hbot] at hadj; exact hadj
  refine le_antisymm ?_ ((one_le_veDomNum_of_ne_bot hne_bot).trans
    (veDomNum_le_veDomEdgeMetricDim (pathGraph n)))
  let W : Finset (Fin n) := {⟨0, by omega⟩}
  have hiso : (pathGraph n).IsIsolatingSet (W : Set (Fin n)) := by
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
    rintro ⟨e, he⟩; obtain ⟨i, hi, rfl⟩ := exists_pEdge_of_mem_edgeSet he
    refine ⟨⟨0, by omega⟩, by simp [W], ?_⟩
    dsimp only; rw [pEdge_eq, veDominatesEdge_mk]; simp only [Fin.ext_iff, pathGraph_adj]; omega
  have hgen : IsVEDomEdgeGenerator (pathGraph n) (W : Set (Fin n)) :=
    ⟨hiso, isEdgeMetricGenerator_pathGraph_zero (by omega)⟩
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (Finset.card_singleton _)

/-- On `pathGraph 3`, the vertex-edge dominant edge metric dimension equals the edge metric
dimension (`1`). -/
theorem veDomEdgeMetricDim_pathGraph_three :
    veDomEdgeMetricDim (pathGraph 3) = (pathGraph 3).edgeMetricDim := by
  rw [veDomEdgeMetricDim_pathGraph_of_le_three (by omega) (by omega),
    edgeMetricDim_pathGraph (by omega)]

private lemma two_le_veDomEdgeMetricDim_pathGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ veDomEdgeMetricDim (pathGraph n) := by
  have hne_bot : pathGraph n ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    rw [hbot] at hadj; exact hadj
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim (pathGraph n)
  have hge1 : 1 ≤ S.card := (one_le_veDomNum_of_ne_bot hne_bot).trans
    ((veDomNum_le_veDomEdgeMetricDim (pathGraph n)).trans_eq hcard.symm)
  by_contra hlt
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  by_cases hw0 : w.val = 0
  · obtain ⟨v, hv, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge (pathGraph n) _).mp
      hS.1 ⟨pEdge 2 (by omega), pEdge_mem_edgeSet 2 (by omega)⟩
    obtain rfl : v = w := Finset.mem_singleton.mp hv
    dsimp only at hdom; rw [pEdge_eq, veDominatesEdge_mk] at hdom
    simp only [Fin.ext_iff, pathGraph_adj] at hdom; omega
  · by_cases hwn : w.val = n - 1
    · obtain ⟨v, hv, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge (pathGraph n) _).mp
        hS.1 ⟨pEdge 0 (by omega), pEdge_mem_edgeSet 0 (by omega)⟩
      obtain rfl : v = w := Finset.mem_singleton.mp hv
      dsimp only at hdom; rw [pEdge_eq, veDominatesEdge_mk] at hdom
      simp only [Fin.ext_iff, pathGraph_adj] at hdom; omega
    · have hw_lt : w.val + 1 < n := by have := w.isLt; omega
      let e₁ : (pathGraph n).edgeSet :=
        ⟨pEdge (w.val - 1) (by omega), pEdge_mem_edgeSet (w.val - 1) (by omega)⟩
      let e₂ : (pathGraph n).edgeSet := ⟨pEdge w.val hw_lt, pEdge_mem_edgeSet w.val hw_lt⟩
      have hne : e₁ ≠ e₂ := fun h ↦ by
        have := pEdge_inj (by omega) hw_lt (congrArg Subtype.val h); omega
      obtain ⟨v, hv, hdiff⟩ := hS.2 hne
      obtain rfl : v = w := Finset.mem_singleton.mp hv
      have hm1 : v ∈ e₁.1 := by
        change v ∈ pEdge (v.val - 1) _
        rw [pEdge_eq, Sym2.mem_iff]; exact Or.inr (Fin.ext (by dsimp; omega))
      have hm2 : v ∈ e₂.1 := by
        change v ∈ pEdge v.val hw_lt; rw [pEdge_eq, Sym2.mem_iff]; exact Or.inl rfl
      exact hdiff (by rw [(pathGraph n).edgeEDist_eq_zero_iff.mpr hm1,
        (pathGraph n).edgeEDist_eq_zero_iff.mpr hm2])

/-- For `4 ≤ n` and `n ≤ 5`, `veDomEdgeMetricDim (pathGraph n) = 2`. -/
theorem veDomEdgeMetricDim_pathGraph_eq_two_of_four_le_of_le_five {n : ℕ} (hn4 : 4 ≤ n)
    (hn5 : n ≤ 5) : veDomEdgeMetricDim (pathGraph n) = 2 := by
  refine le_antisymm ?_ (two_le_veDomEdgeMetricDim_pathGraph_of_four_le hn4)
  let W : Finset (Fin n) := {⟨0, by omega⟩, ⟨2, by omega⟩}
  have hcard : W.card = 2 := Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))
  have hiso : (pathGraph n).IsIsolatingSet (W : Set (Fin n)) := by
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
    rintro ⟨e, he⟩; obtain ⟨i, hi, rfl⟩ := exists_pEdge_of_mem_edgeSet he
    by_cases hi1 : i ≤ 1
    · refine ⟨⟨0, by omega⟩, by simp [W], ?_⟩
      dsimp only; rw [pEdge_eq, veDominatesEdge_mk]; simp only [Fin.ext_iff, pathGraph_adj]; omega
    · refine ⟨⟨2, by omega⟩, by simp [W], ?_⟩
      dsimp only; rw [pEdge_eq, veDominatesEdge_mk]; simp only [Fin.ext_iff, pathGraph_adj]; omega
  have hgen : IsVEDomEdgeGenerator (pathGraph n) (W : Set (Fin n)) :=
    ⟨hiso, isEdgeMetricGenerator_pathGraph_of_two_le_card (by omega)⟩
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq hcard

/-- For `4 ≤ n` and `n ≤ 5`,
`veDomEdgeMetricDim (pathGraph n) = (pathGraph n).edgeMetricDim + 1`. -/
theorem veDomEdgeMetricDim_pathGraph_of_four_le_of_le_five {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) :
    veDomEdgeMetricDim (pathGraph n) = (pathGraph n).edgeMetricDim + 1 := by
  rw [veDomEdgeMetricDim_pathGraph_eq_two_of_four_le_of_le_five hn4 hn5,
    edgeMetricDim_pathGraph (by omega)]

/-- For `6 ≤ n`, `veDomEdgeMetricDim (pathGraph n)` equals `(n + 2) / 4`. -/
theorem veDomEdgeMetricDim_pathGraph_eq_div_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    veDomEdgeMetricDim (pathGraph n) = (n + 2) / 4 := by
  have hn2 : 2 ≤ n := by omega
  refine le_antisymm ?_ ((veDomNum_pathGraph hn2).symm.trans_le
    (veDomNum_le_veDomEdgeMetricDim (pathGraph n)))
  have hcard2 : 2 ≤ (pathVEDomWitness n hn2).card := by rw [card_pathVEDomWitness hn2]; omega
  have hgen : IsVEDomEdgeGenerator (pathGraph n) (pathVEDomWitness n hn2 : Set (Fin n)) :=
    ⟨isIsolatingSet_pathVEDomWitness hn2, isEdgeMetricGenerator_pathGraph_of_two_le_card hcard2⟩
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (card_pathVEDomWitness hn2)

/-- For `6 ≤ n`, `veDomEdgeMetricDim (pathGraph n)` equals `veDomNum (pathGraph n)`. -/
theorem veDomEdgeMetricDim_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    veDomEdgeMetricDim (pathGraph n) = veDomNum (pathGraph n) := by
  rw [veDomEdgeMetricDim_pathGraph_eq_div_of_six_le hn, veDomNum_pathGraph (by omega)]

/-- Rational floor form of `veDomEdgeMetricDim (pathGraph n)` for `6 ≤ n`:
$\gamma_{emd}(P_n) = \lfloor (n + 2) / 4 \rfloor$. -/
theorem veDomEdgeMetricDim_pathGraph_eq_floor_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    veDomEdgeMetricDim (pathGraph n) = Nat.floor (((n : ℚ) + 2) / 4) := by
  rw [veDomEdgeMetricDim_pathGraph_eq_div_of_six_le hn, nat_floor_add_two_div_four]

/-- Exact vertex-edge dominant edge metric dimension of `pathGraph n` for all `2 ≤ n`:
`1` for `n = 2, 3`, `2` for `n = 4, 5`, and `(n + 2) / 4` for `6 ≤ n`. -/
theorem veDomEdgeMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (pathGraph n) =
      if n ≤ 3 then 1
      else if n ≤ 5 then 2
      else (n + 2) / 4 := by
  split_ifs with h3 h5
  · exact veDomEdgeMetricDim_pathGraph_of_le_three hn h3
  · exact veDomEdgeMetricDim_pathGraph_eq_two_of_four_le_of_le_five (by omega) h5
  · exact veDomEdgeMetricDim_pathGraph_eq_div_of_six_le (by omega)

/-- For every `2 ≤ n`, `veDomEdgeMetricDim (pathGraph n) ≤ domMetricDim (pathGraph n)`. -/
theorem veDomEdgeMetricDim_pathGraph_le_domMetricDim {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (pathGraph n) ≤ domMetricDim (pathGraph n) := by
  rw [veDomEdgeMetricDim_pathGraph hn, domMetricDim_pathGraph hn]
  split_ifs <;> omega

end PathGraph

/-! ### 3. Cycle Graph `cycleGraph n` (`3 ≤ n`) -/

section CycleGraph

private lemma connected_cycleGraph_of_pos {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma degree_cycleGraph_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma card_closedNeighborFinset_cycleGraph_le_three {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ((cycleGraph n).closedNeighborFinset v).card ≤ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [closedNeighborFinset_def, cycleGraph_neighborFinset]
  exact Finset.card_le_three

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_neg_of_ne_zero {n : ℕ} [NeZero n] {z : Fin n} (hz : z ≠ 0) :
    (-z).val = n - z.val := by
  have hz_ne : z.val ≠ 0 := by have h0 := Fin.val_ne_of_ne hz; rwa [Fin.val_zero] at h0
  have hz_pos : 0 < z.val := Nat.pos_of_ne_zero hz_ne
  have hz_lt : z.val < n := z.isLt
  have hadd : (⟨n - z.val, by omega⟩ : Fin n) + z = 0 :=
    Fin.ext (by rw [Fin.val_add, Fin.val_zero]; simp [show n - z.val + z.val = n by omega])
  exact congrArg Fin.val (eq_neg_of_add_eq_zero_left hadd).symm

/-- Modular vertex reflection on `cycleGraph n`: if distinct vertices `x ≠ y` in `Fin n` lie at
equal distance from `a`, then `x + y = a + a` in `Fin n`. -/
theorem add_eq_add_of_dist_cycleGraph_eq {n : ℕ} {a x y : Fin n} (hxy : x ≠ y)
    (hd : (cycleGraph n).dist a x = (cycleGraph n).dist a y) :
    x + y = a + a := by
  have : NeZero n := ⟨a.pos.ne'⟩
  rw [dist_cycleGraph, dist_cycleGraph] at hd
  have hnu : a - x = -(x - a) := (neg_sub x a).symm
  have hnv : a - y = -(y - a) := (neg_sub y a).symm
  rw [hnu, hnv] at hd
  set u : Fin n := x - a
  set v : Fin n := y - a
  have huv : u ≠ v := fun h ↦ hxy (by
    calc x = u + a := (sub_add_cancel x a).symm
      _ = v + a := by rw [h]
      _ = y := sub_add_cancel y a)
  have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
  have hu0 : u ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, Fin.val_zero, min_self] at hd
    rcases (show (-v).val = 0 ∨ v.val = 0 by omega) with hv0 | hv0
    · exact huv (h0.trans (neg_eq_zero.mp (Fin.ext hv0)).symm)
    · exact huv (h0.trans (Fin.ext hv0).symm)
  have hv0 : v ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, Fin.val_zero, min_self] at hd
    rcases (show (-u).val = 0 ∨ u.val = 0 by omega) with hu0' | hu0'
    · exact hu0 (neg_eq_zero.mp (Fin.ext hu0'))
    · exact hu0 (Fin.ext hu0')
  rw [fin_val_neg_of_ne_zero hu0, fin_val_neg_of_ne_zero hv0] at hd
  have hsum : u.val + v.val = n := by have := u.isLt; have := v.isLt; omega
  have huv_zero : u + v = 0 := Fin.ext (by rw [Fin.val_add, hsum, Nat.mod_self, Fin.val_zero])
  calc x + y = (u + v) + (a + a) := by dsimp [u, v]; abel
    _ = a + a := by rw [huv_zero, zero_add]

/-- Modular arithmetic form of vertex reflection on `cycleGraph n`: equal distances from `a` to
distinct vertices `x ≠ y` force `(x.val + y.val) % n = (2 * a.val) % n`. -/
theorem mod_add_eq_two_mul_of_dist_cycleGraph_eq {n : ℕ} {a x y : Fin n} (hxy : x ≠ y)
    (hd : (cycleGraph n).dist a x = (cycleGraph n).dist a y) :
    (x.val + y.val) % n = (2 * a.val) % n := by
  have h := congrArg Fin.val (add_eq_add_of_dist_cycleGraph_eq hxy hd)
  rwa [Fin.val_add, Fin.val_add, ← two_mul] at h

private lemma isMetricGenerator_cycleGraph_of_add_ne {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a + a ≠ b + b) :
    (cycleGraph n).IsMetricGenerator S := by
  rw [(connected_cycleGraph_of_pos hn).isMetricGenerator_iff_dist]
  intro x y hxy; by_contra hnot; push Not at hnot
  exact hab ((add_eq_add_of_dist_cycleGraph_eq hxy (hnot a ha)).symm.trans
    (add_eq_add_of_dist_cycleGraph_eq hxy (hnot b hb)))

private def cEdge {n : ℕ} [NeZero n] (i : Fin n) : Sym2 (Fin n) := s(i, i + 1)

private lemma cEdge_eq {n : ℕ} [NeZero n] (i : Fin n) : cEdge i = s(i, i + 1) := rfl

private lemma cEdge_mem_edgeSet {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    cEdge i ∈ (cycleGraph n).edgeSet :=
  (cycleGraph n).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hn i)

private lemma exists_cEdge_of_mem_edgeSet {n : ℕ} [NeZero n] {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) : ∃ i : Fin n, e = cEdge i := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he with hy | hx
    · exact ⟨x, by rw [hy, cEdge_eq]⟩
    · exact ⟨y, by rw [hx, Sym2.eq_swap, cEdge_eq]⟩

private lemma cEdge_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n} (heq : cEdge i = cEdge j) :
    i = j := by
  rw [cEdge_eq, cEdge_eq, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hj2 : j + 1 + 1 = j := by rw [← h1, h2]
    have h2' : (1 : Fin n) + 1 = 0 := by
      calc (1 : Fin n) + 1 = (j + 1 + 1) - j := by abel
        _ = j - j := by rw [hj2]
        _ = 0 := sub_self j
    have hv := congrArg Fin.val h2'
    rw [Fin.val_add, fin_val_one (by omega), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  have : NeZero n := ⟨by omega⟩
  have himg : (cycleGraph n).edgeFinset = Finset.univ.image cEdge := by
    ext e; simp only [mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun he ↦ let ⟨i, hi⟩ := exists_cEdge_of_mem_edgeSet he; ⟨i, hi.symm⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ cEdge_mem_edgeSet hn i⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ cEdge_inj hn h, Finset.card_univ,
    Fintype.card_fin]

private lemma veDominatesEdge_cycleGraph_cEdge_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w i : Fin n) :
    VEDominatesEdge (cycleGraph n) w (cEdge i) ↔
      i = w - 1 - 1 ∨ i = w - 1 ∨ i = w ∨ i = w + 1 := by
  rw [cEdge_eq, veDominatesEdge_mk]
  constructor
  · rintro ((rfl | hwi1) | (hadj1 | hadj2))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (by rw [hwi1]; abel))
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj1 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl (by abel))
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj2 with hiw | hwi
      · exact Or.inr (Or.inr (Or.inl (add_right_cancel hiw)))
      · exact Or.inl (by rw [hwi]; abel)
  · rintro (rfl | rfl | rfl | rfl)
    · refine Or.inr (Or.inr ?_)
      rw [sub_add_cancel]
      have hadj := TauCeti.cycleGraph_adj_add_one hn (w - 1)
      rw [sub_add_cancel] at hadj; exact hadj.symm
    · rw [sub_add_cancel]; exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (TauCeti.cycleGraph_adj_add_one hn w))

private lemma edgeDist_cycleGraph_cEdge {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a i : Fin n) :
    (cycleGraph n).edgeDist a (cEdge i) = min (i - a).val (n - 1 - (i - a).val) := by
  rw [cEdge_eq, edgeDist_mk, dist_cycleGraph, dist_cycleGraph]
  have h1 : a - i = -(i - a) := (neg_sub i a).symm
  have h2 : i + 1 - a = (i - a) + 1 := by abel
  have h3 : a - (i + 1) = -((i - a) + 1) := by rw [← neg_sub, h2]
  have h1_val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  change min (min (a - i).val (i - a).val) (min (a - (i + 1)).val (i + 1 - a).val) =
    min (i - a).val (n - 1 - (i - a).val)
  rw [h1, h2, h3]
  set u : Fin n := i - a
  by_cases hu0 : u = 0
  · rw [hu0]; simp
  · by_cases hu1 : u + 1 = 0
    · have hval : u.val = n - 1 := by
        have hv := congrArg Fin.val (eq_neg_of_add_eq_zero_left hu1)
        rw [fin_val_neg_of_ne_zero (Fin.ne_of_val_ne (by rw [h1_val, Fin.val_zero]; omega)),
          h1_val] at hv
        exact hv
      rw [hu1]; simp [hval]
    · have hv1 : (u + 1).val = u.val + 1 := by
        have hlt : u.val + 1 < n := by
          by_contra hge
          have heq : u.val + 1 = n := by have := u.isLt; omega
          exact hu1 (Fin.ext (by rw [Fin.val_add, h1_val, heq, Nat.mod_self, Fin.val_zero]))
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hlt]
      rw [fin_val_neg_of_ne_zero hu0, fin_val_neg_of_ne_zero hu1, hv1]
      omega

private lemma add_add_one_eq_add_of_edgeDist_cycleGraph_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {a i j : Fin n} (hij : i ≠ j)
    (hd : (cycleGraph n).edgeDist a (cEdge i) = (cycleGraph n).edgeDist a (cEdge j)) :
    i + j + 1 = a + a := by
  rw [edgeDist_cycleGraph_cEdge hn, edgeDist_cycleGraph_cEdge hn] at hd
  set u : Fin n := i - a
  set v : Fin n := j - a
  have huv : u ≠ v := fun h ↦ hij (by
    calc i = u + a := (sub_add_cancel i a).symm
      _ = v + a := by rw [h]
      _ = j := sub_add_cancel j a)
  have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
  have h1_val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have hsum : u.val + v.val + 1 = n := by have := u.isLt; have := v.isLt; omega
  have hzero : u + v + 1 = 0 := Fin.ext (by
    rw [Fin.val_add, Fin.val_add, h1_val, Nat.mod_add_mod, hsum, Nat.mod_self, Fin.val_zero])
  calc i + j + 1 = (u + v + 1) + (a + a) := by dsimp [u, v]; abel
    _ = a + a := by rw [hzero, zero_add]

private lemma isEdgeMetricGenerator_cycleGraph_of_add_ne {n : ℕ} (hn : 3 ≤ n)
    {S : Set (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a + a ≠ b + b) :
    (cycleGraph n).IsEdgeMetricGenerator S := by
  have : NeZero n := ⟨by omega⟩
  rw [(connected_cycleGraph_of_pos (by omega)).isEdgeMetricGenerator_iff_dist]
  intro e₁ e₂ hne
  obtain ⟨i, he₁⟩ := exists_cEdge_of_mem_edgeSet e₁.2
  obtain ⟨j, he₂⟩ := exists_cEdge_of_mem_edgeSet e₂.2
  have hij : i ≠ j := fun h ↦ hne (Subtype.ext (he₁.trans (h ▸ he₂.symm)))
  by_contra hnot; push Not at hnot
  have h1 := add_add_one_eq_add_of_edgeDist_cycleGraph_eq hn hij
    (by rw [← he₁, ← he₂]; exact hnot a ha)
  have h2 := add_add_one_eq_add_of_edgeDist_cycleGraph_eq hn hij
    (by rw [← he₁, ← he₂]; exact hnot b hb)
  exact hab (h1.symm.trans h2)

/-- For `3 ≤ n`, the domination number of `cycleGraph n` equals `(n + 2) / 3`. -/
theorem dominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).dominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ (dominationNumber_ge_of_closedNeighbor_le_three
    (card_closedNeighborFinset_cycleGraph_le_three (by omega)))
  have hle : (cycleGraph n).dominationNumber ≤ (pathGraph n).dominationNumber := by
    rw [← distDomNum_one, ← distDomNum_one]
    exact distDomNum_anti_graph 1 pathGraph_le_cycleGraph
  exact hle.trans_eq (dominationNumber_pathGraph (by omega))

/-- Rational ceiling form of the domination number of `cycleGraph n`:
$\gamma(C_n) = \lceil n / 3 \rceil$ for `3 ≤ n`. -/
theorem dominationNumber_cycleGraph_eq_ceil {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).dominationNumber = Nat.ceil ((n : ℚ) / 3) := by
  rw [dominationNumber_cycleGraph hn, nat_ceil_div_three]

private def cycleVEDomWitness (n : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin ((n + 3) / 4))).image fun k ↦ ⟨4 * k.val, by have := k.isLt; omega⟩

private lemma card_cycleVEDomWitness (n : ℕ) :
    (cycleVEDomWitness n).card = (n + 3) / 4 := by
  rw [cycleVEDomWitness, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro k₁ k₂ heq; simp only [Fin.ext_iff] at heq ⊢; omega

private lemma isIsolatingSet_cycleVEDomWitness {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsIsolatingSet (cycleVEDomWitness n : Set (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  have h1_val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h2_val : ((1 : Fin n) + 1).val = 2 := by
    rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩; obtain ⟨i, rfl⟩ := exists_cEdge_of_mem_edgeSet he
  by_cases hwrap : n - 2 ≤ i.val
  · let w0 : Fin n := ⟨0, by omega⟩
    have hw0_eq : w0 = 0 := Fin.ext (Fin.val_zero n).symm
    have hw0 : w0 ∈ cycleVEDomWitness n :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    refine ⟨w0, hw0, (veDominatesEdge_cycleGraph_cEdge_iff hn w0 i).mpr ?_⟩
    have hi_lt := i.isLt
    rcases eq_or_ne i.val (n - 2) with hi2 | hi1
    · refine Or.inl (Fin.ext ?_)
      have hsub : w0 - 1 - 1 = -((1 : Fin n) + 1) := by rw [hw0_eq]; abel
      rw [hsub, fin_val_neg_of_ne_zero (Fin.ne_of_val_ne (by rw [h2_val, Fin.val_zero]; omega)),
        h2_val, hi2]
    · refine Or.inr (Or.inl (Fin.ext ?_))
      rw [hw0_eq, zero_sub,
        fin_val_neg_of_ne_zero (Fin.ne_of_val_ne (by rw [h1_val, Fin.val_zero]; omega)), h1_val]
      omega
  · let k := (i.val + 2) / 4
    let w : Fin n := ⟨4 * k, by omega⟩
    have hw : w ∈ cycleVEDomWitness n :=
      Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
    refine ⟨w, hw, (veDominatesEdge_cycleGraph_cEdge_iff hn w i).mpr ?_⟩
    by_cases hk0 : k = 0
    · rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [w]; omega))))
      · refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
        rw [Fin.val_add, h1_val]; dsimp [w]
        rw [hk0, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]; exact hi1
    · have hle2 : (1 : Fin n) + 1 ≤ w := by rw [Fin.le_iff_val_le_val, h2_val]; dsimp [w]; omega
      have hle1 : (1 : Fin n) ≤ w := by rw [Fin.le_iff_val_le_val, h1_val]; dsimp [w]; omega
      have hw_sub2 : (w - 1 - 1).val = 4 * k - 2 := by
        rw [sub_sub, Fin.sub_val_of_le hle2, h2_val]
      have hw_sub1 : (w - 1).val = 4 * k - 1 := by rw [Fin.sub_val_of_le hle1, h1_val]
      rcases (show i.val = 4 * k - 2 ∨ i.val = 4 * k - 1 ∨ i.val = 4 * k ∨ i.val = 4 * k + 1
          by omega) with h | h | h | h
      · exact Or.inl (Fin.ext (h.trans hw_sub2.symm))
      · exact Or.inr (Or.inl (Fin.ext (h.trans hw_sub1.symm)))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
        rw [Fin.val_add, h1_val]; dsimp [w]; rw [Nat.mod_eq_of_lt (by omega)]; exact h

/-- For `3 ≤ n`, the vertex-edge domination number of `cycleGraph n` equals `(n + 3) / 4`. -/
theorem veDomNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    veDomNum (cycleGraph n) = (n + 3) / 4 := by
  refine le_antisymm ?_ ?_
  · exact (veDomNum_le_of_isIsolatingSet (isIsolatingSet_cycleVEDomWitness hn)).trans_eq
      (card_cycleVEDomWitness n)
  · have hcard := card_edgeFinset_le_veDomNum_mul_maxDegree_sq (cycleGraph n)
    rw [card_edgeFinset_cycleGraph hn] at hcard
    have hΔ : (cycleGraph n).maxDegree ^ 2 ≤ 4 := by
      have h2 := maxDegree_le_two_of_degree_le_two fun v ↦ (degree_cycleGraph_eq_two hn v).le
      exact (Nat.pow_le_pow_left h2 2).trans_eq rfl
    have hmul : n ≤ veDomNum (cycleGraph n) * 4 := hcard.trans (Nat.mul_le_mul_left _ hΔ)
    omega

/-- Rational floor form of the vertex-edge domination number of `cycleGraph n`:
$\gamma_{ve}(C_n) = \lfloor (n + 3) / 4 \rfloor$ for `3 ≤ n`. -/
theorem veDomNum_cycleGraph_eq_floor {n : ℕ} (hn : 3 ≤ n) :
    veDomNum (cycleGraph n) = Nat.floor (((n : ℚ) + 3) / 4) := by
  rw [veDomNum_cycleGraph hn, nat_floor_add_three_div_four]

private lemma zero_add_zero_ne_one_add_one {n : ℕ} (hn : 3 ≤ n) :
    (⟨0, by omega⟩ : Fin n) + ⟨0, by omega⟩ ≠ ⟨1, by omega⟩ + ⟨1, by omega⟩ := by
  refine Fin.ne_of_val_ne ?_
  rw [Fin.val_add, Fin.val_add]; dsimp
  rw [Nat.mod_eq_of_lt (by omega : 2 < n)]; omega

/-- For `3 ≤ n`, the metric dimension of `cycleGraph n` equals `2`. -/
theorem metricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).metricDim = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨0⟩
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hgen : (cycleGraph n).IsMetricGenerator (S : Set (Fin n)) :=
      isMetricGenerator_cycleGraph_of_add_ne (by omega)
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [S]) (by simp [S])
        (zero_add_zero_ne_one_add_one hn)
    exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
  · obtain ⟨S, hcard, hS⟩ := (cycleGraph n).exists_finset_card_eq_metricDim
    by_contra hlt
    obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
    have h1_val : (1 : Fin n).val = 1 := fin_val_one (by omega)
    have hne : w - 1 ≠ w + 1 := fun h ↦ by
      have h2 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (w + 1) - (w - 1) := by abel
          _ = (w - 1) - (w - 1) := by rw [h]
          _ = 0 := sub_self (w - 1)
      have hv := congrArg Fin.val h2
      rw [Fin.val_add, h1_val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    obtain ⟨v, hv, hdiff⟩ := ((connected_cycleGraph_of_pos (by omega)).isMetricGenerator_iff_dist
      (S : Set (Fin n))).mp hS hne
    obtain rfl : v = w := Finset.mem_singleton.mp (hw hv)
    have hd1 : (cycleGraph n).dist v (v - 1) = 1 := dist_eq_one_iff_adj.mpr (by
      have hadj := TauCeti.cycleGraph_adj_add_one hn (v - 1)
      rw [sub_add_cancel] at hadj; exact hadj.symm)
    have hd2 : (cycleGraph n).dist v (v + 1) = 1 :=
      dist_eq_one_iff_adj.mpr (TauCeti.cycleGraph_adj_add_one hn v)
    exact hdiff (hd1.trans hd2.symm)

/-- For `3 ≤ n`, the edge metric dimension of `cycleGraph n` equals `2`. -/
theorem edgeMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeMetricDim = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨0⟩
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hgen : (cycleGraph n).IsEdgeMetricGenerator (S : Set (Fin n)) :=
      isEdgeMetricGenerator_cycleGraph_of_add_ne hn
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [S]) (by simp [S])
        (zero_add_zero_ne_one_add_one hn)
    exact (edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans Finset.card_le_two
  · obtain ⟨S, hcard, hS⟩ := (cycleGraph n).exists_finset_card_eq_edgeMetricDim
    by_contra hlt
    obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
    let e₁ : (cycleGraph n).edgeSet := ⟨cEdge (w - 1), cEdge_mem_edgeSet hn (w - 1)⟩
    let e₂ : (cycleGraph n).edgeSet := ⟨cEdge w, cEdge_mem_edgeSet hn w⟩
    have hne : e₁ ≠ e₂ := fun h ↦ by
      have hw_eq := cEdge_inj hn (congrArg Subtype.val h)
      have h10 : (1 : Fin n) = 0 := by
        have := congrArg (fun z : Fin n ↦ w - z) hw_eq
        abel_nf at this; simpa using this
      have hv := congrArg Fin.val h10
      rw [fin_val_one (by omega), Fin.val_zero] at hv; omega
    obtain ⟨v, hv, hdiff⟩ := hS hne
    obtain rfl : v = w := Finset.mem_singleton.mp (hw hv)
    have hm1 : v ∈ e₁.1 := by
      change v ∈ cEdge (v - 1); rw [cEdge_eq, Sym2.mem_iff]; exact Or.inr (sub_add_cancel v 1).symm
    have hm2 : v ∈ e₂.1 := by change v ∈ cEdge v; rw [cEdge_eq, Sym2.mem_iff]; exact Or.inl rfl
    exact hdiff (by rw [(cycleGraph n).edgeEDist_eq_zero_iff.mpr hm1,
      (cycleGraph n).edgeEDist_eq_zero_iff.mpr hm2])

/-- For `3 ≤ n` and `n ≤ 5`, `domMetricDim (cycleGraph n) = 2`. -/
theorem domMetricDim_cycleGraph_of_le_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    domMetricDim (cycleGraph n) = 2 := by
  refine le_antisymm ?_ ((metricDim_cycleGraph hn3).symm.trans_le
    (metricDim_le_domMetricDim (cycleGraph n)))
  by_cases hn4 : n ≤ 4
  · have : NeZero n := ⟨by omega⟩
    have h1_val : (1 : Fin n).val = 1 := fin_val_one (by omega)
    let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hdom : (cycleGraph n).IsDominatingSet (S : Set (Fin n)) := by
      rw [isDominatingSet_iff]; intro u hu
      rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = n - 1 by
          have := u.isLt; omega) with h0 | h1 | h2 | hn1
      · exact absurd (by simp [S, Fin.ext_iff, h0]) hu
      · exact absurd (by simp [S, Fin.ext_iff, h1]) hu
      · refine ⟨⟨1, by omega⟩, by simp [S], ?_⟩
        have hu_eq : u = ⟨1, by omega⟩ + 1 := Fin.ext (by
          rw [Fin.val_add, h1_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; exact h2)
        rw [hu_eq]; exact (TauCeti.cycleGraph_adj_add_one hn3 _).symm
      · refine ⟨⟨0, by omega⟩, by simp [S], ?_⟩
        have hu_eq : u + 1 = ⟨0, by omega⟩ := Fin.ext (by
          rw [Fin.val_add, h1_val, hn1]; dsimp; simp [show n - 1 + 1 = n by omega])
        have hadj := TauCeti.cycleGraph_adj_add_one hn3 u
        rwa [hu_eq] at hadj
    have hres : (cycleGraph n).IsMetricGenerator (S : Set (Fin n)) :=
      isMetricGenerator_cycleGraph_of_add_ne (by omega)
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [S]) (by simp [S])
        (zero_add_zero_ne_one_add_one hn3)
    exact (domMetricDim_le_of_isDomMetricGenerator ⟨hdom, hres⟩).trans Finset.card_le_two
  · obtain rfl : n = 5 := by omega
    let S : Finset (Fin 5) := {0, 2}
    have hdom : (cycleGraph 5).IsDominatingSet (S : Set (Fin 5)) := by
      rw [isDominatingSet_iff]; intro u hu
      fin_cases u
      · exact absurd (by simp [S]) hu
      · exact ⟨0, by simp [S], by decide⟩
      · exact absurd (by simp [S]) hu
      · exact ⟨2, by simp [S], by decide⟩
      · exact ⟨0, by simp [S], by decide⟩
    have hres : (cycleGraph 5).IsMetricGenerator (S : Set (Fin 5)) :=
      isMetricGenerator_cycleGraph_of_add_ne (by omega)
        (a := 0) (b := 2) (by simp [S]) (by simp [S]) (by decide)
    exact (domMetricDim_le_of_isDomMetricGenerator ⟨hdom, hres⟩).trans (by decide)

private lemma cycle6_sub_one_ne_add_one (a : Fin 6) : a - 1 ≠ a + 1 := by revert a; decide

private lemma cycle6_dist_opp_eq (a : Fin 6) :
    min (a - (a - 1)).val (a - 1 - a).val = min (a - (a + 1)).val (a + 1 - a).val ∧
      min (a + 3 - (a - 1)).val (a - 1 - (a + 3)).val =
        min (a + 3 - (a + 1)).val (a + 1 - (a + 3)).val := by
  revert a; decide

private lemma cycle6_exists_undom_of_ne_opp (a b : Fin 6) (hab : a ≠ b) (hopp : b ≠ a + 3) :
    ∃ u : Fin 6, u ≠ a ∧ u ≠ b ∧ ¬ (cycleGraph 6).Adj u a ∧ ¬ (cycleGraph 6).Adj u b := by
  revert a b hab hopp; decide

/-- On `cycleGraph 6`, no two-vertex dominating set is resolving, so `domMetricDim (cycleGraph 6)`
equals `3`. -/
theorem domMetricDim_cycleGraph_six : domMetricDim (cycleGraph 6) = 3 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 6) := {0, 1, 3}
    have hdom : (cycleGraph 6).IsDominatingSet (S : Set (Fin 6)) := by
      rw [isDominatingSet_iff]; intro u hu
      fin_cases u
      · exact absurd (by simp [S]) hu
      · exact absurd (by simp [S]) hu
      · exact ⟨1, by simp [S], by decide⟩
      · exact absurd (by simp [S]) hu
      · exact ⟨3, by simp [S], by decide⟩
      · exact ⟨0, by simp [S], by decide⟩
    have hres : (cycleGraph 6).IsMetricGenerator (S : Set (Fin 6)) :=
      isMetricGenerator_cycleGraph_of_add_ne (by omega)
        (a := 0) (b := 1) (by simp [S]) (by simp [S]) (by decide)
    exact (domMetricDim_le_of_isDomMetricGenerator ⟨hdom, hres⟩).trans (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim (cycleGraph 6)
    have hge2 : 2 ≤ S.card := (metricDim_cycleGraph (by omega)).symm.trans_le
      ((metricDim_le_domMetricDim (cycleGraph 6)).trans_eq hcard.symm)
    by_contra hlt
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    by_cases hopp : b = a + 3
    · subst hopp
      obtain ⟨v, hv, hdiff⟩ :=
        ((connected_cycleGraph_of_pos (by omega)).isMetricGenerator_iff_dist _).mp hS.2
          (cycle6_sub_one_ne_add_one a)
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      have hpair := cycle6_dist_opp_eq a
      rcases hv with rfl | rfl
      · exact hdiff (by rw [dist_cycleGraph, dist_cycleGraph]; exact hpair.1)
      · exact hdiff (by rw [dist_cycleGraph, dist_cycleGraph]; exact hpair.2)
    · obtain ⟨u, hua, hub, hna, hnb⟩ := cycle6_exists_undom_of_ne_opp a b hab hopp
      obtain ⟨v, hv, hadj⟩ := hS.1 u (by simp [hua, hub])
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hna hadj
      · exact hnb hadj

/-- For `7 ≤ n`, `domMetricDim (cycleGraph n)` equals `(n + 2) / 3`. -/
theorem domMetricDim_cycleGraph_eq_div_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    domMetricDim (cycleGraph n) = (n + 2) / 3 := by
  refine le_antisymm ?_ ((dominationNumber_cycleGraph (by omega)).symm.trans_le
    (dominationNumber_le_domMetricDim (cycleGraph n)))
  have h1 : 1 ≤ n := by omega
  have hdom : (cycleGraph n).IsDominatingSet (pathDomWitness n h1 : Set (Fin n)) :=
    (isDominatingSet_pathDomWitness h1).of_le pathGraph_le_cycleGraph
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨4, by omega⟩
  have ha : a ∈ (pathDomWitness n h1 : Set (Fin n)) := by
    rw [Finset.mem_coe, pathDomWitness, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp [a]; omega)⟩
  have hb : b ∈ (pathDomWitness n h1 : Set (Fin n)) := by
    rw [Finset.mem_coe, pathDomWitness, Finset.mem_image]
    exact ⟨1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp [b]; omega)⟩
  have hab : a + a ≠ b + b := by
    refine Fin.ne_of_val_ne ?_
    rw [Fin.val_add, Fin.val_add]; dsimp [a, b]
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
    rcases eq_or_ne n 7 with rfl | hn7
    · omega
    · rcases eq_or_ne n 8 with rfl | hn8
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 4 + 4 < n)]; omega
  have hres := isMetricGenerator_cycleGraph_of_add_ne h1 ha hb hab
  exact (domMetricDim_le_of_isDomMetricGenerator ⟨hdom, hres⟩).trans_eq (card_pathDomWitness h1)

/-- For `7 ≤ n`, `domMetricDim (cycleGraph n)` equals `(cycleGraph n).dominationNumber`. -/
theorem domMetricDim_cycleGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    domMetricDim (cycleGraph n) = (cycleGraph n).dominationNumber := by
  rw [domMetricDim_cycleGraph_eq_div_of_seven_le hn, dominationNumber_cycleGraph (by omega)]

/-- Rational ceiling form of `domMetricDim (cycleGraph n)` for `7 ≤ n`:
$\gamma_{md}(C_n) = \lceil n / 3 \rceil$. -/
theorem domMetricDim_cycleGraph_eq_ceil_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    domMetricDim (cycleGraph n) = Nat.ceil ((n : ℚ) / 3) := by
  rw [domMetricDim_cycleGraph_eq_div_of_seven_le hn, nat_ceil_div_three]

/-- Unified formula for the dominant metric dimension of `cycleGraph n` for all `3 ≤ n`:
`2` for `3 ≤ n ≤ 5`, `3` for `n = 6`, and `(n + 2) / 3` for `7 ≤ n`. -/
theorem domMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    domMetricDim (cycleGraph n) =
      if n ≤ 5 then 2
      else if n = 6 then 3
      else (n + 2) / 3 := by
  split_ifs with h5 h6
  · exact domMetricDim_cycleGraph_of_le_five hn h5
  · subst h6; exact domMetricDim_cycleGraph_six
  · exact domMetricDim_cycleGraph_eq_div_of_seven_le (by omega)

/-- For `3 ≤ n` and `n ≤ 7`, `veDomEdgeMetricDim (cycleGraph n) = 2`. -/
theorem veDomEdgeMetricDim_cycleGraph_eq_two_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    veDomEdgeMetricDim (cycleGraph n) = 2 := by
  refine le_antisymm ?_ ((edgeMetricDim_cycleGraph hn3).symm.trans_le
    (edgeMetricDim_le_veDomEdgeMetricDim (cycleGraph n)))
  by_cases hn4 : n ≤ 4
  · let W : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : (cycleVEDomWitness n : Set (Fin n)) ⊆ (W : Set (Fin n)) := by
      intro x hx
      rw [Finset.mem_coe, cycleVEDomWitness, Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      have hk0 : k.val = 0 := by have := k.isLt; omega
      simp [W, Fin.ext_iff, hk0]
    have hiso : (cycleGraph n).IsIsolatingSet (W : Set (Fin n)) :=
      (isIsolatingSet_cycleVEDomWitness hn3).mono hsub
    have hres : (cycleGraph n).IsEdgeMetricGenerator (W : Set (Fin n)) :=
      isEdgeMetricGenerator_cycleGraph_of_add_ne hn3
        (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [W]) (by simp [W])
        (zero_add_zero_ne_one_add_one hn3)
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator ⟨hiso, hres⟩).trans Finset.card_le_two
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨4, by omega⟩
    have ha : a ∈ (cycleVEDomWitness n : Set (Fin n)) :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hb : b ∈ (cycleVEDomWitness n : Set (Fin n)) :=
      Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hab : a + a ≠ b + b := by
      refine Fin.ne_of_val_ne ?_
      rw [Fin.val_add, Fin.val_add]; dsimp [a, b]
      rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl | rfl | rfl <;> omega
    have hgen : IsVEDomEdgeGenerator (cycleGraph n) (cycleVEDomWitness n : Set (Fin n)) :=
      ⟨isIsolatingSet_cycleVEDomWitness hn3,
        isEdgeMetricGenerator_cycleGraph_of_add_ne hn3 ha hb hab⟩
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq
      ((card_cycleVEDomWitness n).trans (by omega : (n + 3) / 4 = 2))

/-- For `3 ≤ n` and `n ≤ 7`, `veDomEdgeMetricDim (cycleGraph n) = (cycleGraph n).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_cycleGraph_of_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    veDomEdgeMetricDim (cycleGraph n) = (cycleGraph n).edgeMetricDim := by
  rw [veDomEdgeMetricDim_cycleGraph_eq_two_of_le_seven hn3 hn7, edgeMetricDim_cycleGraph hn3]

private lemma cycle8_ne_sub_one (a : Fin 8) : a ≠ a - 1 := by revert a; decide

private lemma cycle8_edgeDist_opp_eq (a : Fin 8) :
    min (a - a).val (7 - (a - a).val) = min (a - 1 - a).val (7 - (a - 1 - a).val) ∧
      min (a - (a + 4)).val (7 - (a - (a + 4)).val) =
        min (a - 1 - (a + 4)).val (7 - (a - 1 - (a + 4)).val) := by
  revert a; decide

private lemma cycle8_exists_undom_edge_of_ne_opp (a b : Fin 8) (hab : a ≠ b) (hopp : b ≠ a + 4) :
    ∃ i : Fin 8,
      ¬ (i = a - 1 - 1 ∨ i = a - 1 ∨ i = a ∨ i = a + 1) ∧
        ¬ (i = b - 1 - 1 ∨ i = b - 1 ∨ i = b ∨ i = b + 1) := by
  revert a b hab hopp; decide

/-- On `cycleGraph 8`, every two-vertex isolating set consists of antipodal vertices `{a, a + 4}`
which fail to resolve incident edge pairs, so `veDomEdgeMetricDim (cycleGraph 8) = 3`. -/
theorem veDomEdgeMetricDim_cycleGraph_eight : veDomEdgeMetricDim (cycleGraph 8) = 3 := by
  refine le_antisymm ?_ ?_
  · let W : Finset (Fin 8) := {0, 2, 4}
    have hsub : (cycleVEDomWitness 8 : Set (Fin 8)) ⊆ (W : Set (Fin 8)) := by
      intro x hx
      rw [Finset.mem_coe, cycleVEDomWitness, Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      rcases (show k.val = 0 ∨ k.val = 1 by have := k.isLt; omega) with hk | hk <;>
        simp [W, Fin.ext_iff, hk]
    have hiso : (cycleGraph 8).IsIsolatingSet (W : Set (Fin 8)) :=
      (isIsolatingSet_cycleVEDomWitness (by omega)).mono hsub
    have hres : (cycleGraph 8).IsEdgeMetricGenerator (W : Set (Fin 8)) :=
      isEdgeMetricGenerator_cycleGraph_of_add_ne (by omega)
        (a := 0) (b := 2) (by simp [W]) (by simp [W]) (by decide)
    exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator ⟨hiso, hres⟩).trans (by decide)
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim (cycleGraph 8)
    have hge2 : 2 ≤ S.card := (edgeMetricDim_cycleGraph (by omega)).symm.trans_le
      ((edgeMetricDim_le_veDomEdgeMetricDim (cycleGraph 8)).trans_eq hcard.symm)
    by_contra hlt
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    by_cases hopp : b = a + 4
    · subst hopp
      let e₁ : (cycleGraph 8).edgeSet := ⟨cEdge a, cEdge_mem_edgeSet (by omega) a⟩
      let e₂ : (cycleGraph 8).edgeSet := ⟨cEdge (a - 1), cEdge_mem_edgeSet (by omega) (a - 1)⟩
      have hne : e₁ ≠ e₂ := fun h ↦
        cycle8_ne_sub_one a (cEdge_inj (by omega) (congrArg Subtype.val h))
      obtain ⟨v, hv, hdiff⟩ :=
        ((connected_cycleGraph_of_pos (by omega)).isEdgeMetricGenerator_iff_dist _).mp hS.2 hne
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      have hpair := cycle8_edgeDist_opp_eq a
      change (cycleGraph 8).edgeDist v (cEdge a) ≠
        (cycleGraph 8).edgeDist v (cEdge (a - 1)) at hdiff
      rw [edgeDist_cycleGraph_cEdge (by omega), edgeDist_cycleGraph_cEdge (by omega)] at hdiff
      rcases hv with rfl | rfl
      · exact hdiff hpair.1
      · exact hdiff hpair.2
    · obtain ⟨i, hna, hnb⟩ := cycle8_exists_undom_edge_of_ne_opp a b hab hopp
      have hiso := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge (cycleGraph 8) _).mp hS.1
      obtain ⟨w, hw, hdom⟩ := hiso ⟨cEdge i, cEdge_mem_edgeSet (by omega) i⟩
      dsimp only at hdom; rw [veDominatesEdge_cycleGraph_cEdge_iff (by omega)] at hdom
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hna hdom
      · exact hnb hdom

/-- On `cycleGraph 8`, `veDomEdgeMetricDim (cycleGraph 8) = (cycleGraph 8).edgeMetricDim + 1`. -/
theorem veDomEdgeMetricDim_cycleGraph_eight_eq_add_one :
    veDomEdgeMetricDim (cycleGraph 8) = (cycleGraph 8).edgeMetricDim + 1 := by
  rw [veDomEdgeMetricDim_cycleGraph_eight, edgeMetricDim_cycleGraph (by omega)]

/-- For `9 ≤ n`, `veDomEdgeMetricDim (cycleGraph n)` equals `(n + 3) / 4`. -/
theorem veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n) = (n + 3) / 4 := by
  have hn3 : 3 ≤ n := by omega
  refine le_antisymm ?_ ((veDomNum_cycleGraph hn3).symm.trans_le
    (veDomNum_le_veDomEdgeMetricDim (cycleGraph n)))
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨4, by omega⟩
  have ha : a ∈ (cycleVEDomWitness n : Set (Fin n)) :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hb : b ∈ (cycleVEDomWitness n : Set (Fin n)) :=
    Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hab : a + a ≠ b + b := by
    refine Fin.ne_of_val_ne ?_
    rw [Fin.val_add, Fin.val_add]; dsimp [a, b]
    rw [Nat.mod_eq_of_lt (by omega : 8 < n)]; omega
  have hgen : IsVEDomEdgeGenerator (cycleGraph n) (cycleVEDomWitness n : Set (Fin n)) :=
    ⟨isIsolatingSet_cycleVEDomWitness hn3,
      isEdgeMetricGenerator_cycleGraph_of_add_ne hn3 ha hb hab⟩
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (card_cycleVEDomWitness n)

/-- For `9 ≤ n`, `veDomEdgeMetricDim (cycleGraph n)` equals `veDomNum (cycleGraph n)`. -/
theorem veDomEdgeMetricDim_cycleGraph_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n) = veDomNum (cycleGraph n) := by
  rw [veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le hn, veDomNum_cycleGraph (by omega)]

/-- Rational floor form of `veDomEdgeMetricDim (cycleGraph n)` for `9 ≤ n`:
$\gamma_{emd}(C_n) = \lfloor (n + 3) / 4 \rfloor$. -/
theorem veDomEdgeMetricDim_cycleGraph_eq_floor_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n) = Nat.floor (((n : ℚ) + 3) / 4) := by
  rw [veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le hn, nat_floor_add_three_div_four]

/-- Exact vertex-edge dominant edge metric dimension of `cycleGraph n` for all `3 ≤ n`:
`2` for `3 ≤ n ≤ 7`, `3` for `n = 8`, and `(n + 3) / 4` for `9 ≤ n`. -/
theorem veDomEdgeMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n) =
      if n ≤ 7 then 2
      else if n = 8 then 3
      else (n + 3) / 4 := by
  split_ifs with h7 h8
  · exact veDomEdgeMetricDim_cycleGraph_eq_two_of_le_seven hn h7
  · subst h8; exact veDomEdgeMetricDim_cycleGraph_eight
  · exact veDomEdgeMetricDim_cycleGraph_eq_div_of_nine_le (by omega)

/-- For every `3 ≤ n`, `veDomEdgeMetricDim (cycleGraph n) ≤ domMetricDim (cycleGraph n)`. -/
theorem veDomEdgeMetricDim_cycleGraph_le_domMetricDim {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n) ≤ domMetricDim (cycleGraph n) := by
  rw [veDomEdgeMetricDim_cycleGraph hn, domMetricDim_cycleGraph hn]
  split_ifs <;> omega

/-- Counterexample to step-`5` spacing on `cycleGraph 12`: the 3-element step-`5` set `{0, 5, 10}`
leaves edge `s(2, 3)` un-dominated in `cycleGraph 12`. -/
theorem not_isIsolatingSet_cycleGraph_twelve_step_five :
    ¬ (cycleGraph 12).IsIsolatingSet ({0, 5, 10} : Set (Fin 12)) := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  intro hall
  obtain ⟨w, hw, hdom⟩ := hall ⟨cEdge 2, cEdge_mem_edgeSet (by omega) 2⟩
  dsimp only at hdom; rw [veDominatesEdge_cycleGraph_cEdge_iff (by omega)] at hdom
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl <;> exact absurd hdom (by decide)

end CycleGraph

end Papers.arxiv_2211_09327
