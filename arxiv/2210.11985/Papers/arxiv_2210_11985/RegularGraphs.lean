module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2210_11985.Topology

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Regular Token Graphs: Edge Counts, Degree Sequences, and Symmetries

Formalizes Section 5 of `arXiv:2210.11985v2` in Lean with standard Lean axioms: edge counts and
normalized average degrees of `tokenGraph L k`, degree identities and parity via cut-bipartite
graphs, degree sets and concrete `Fin 8` comparisons, and complement/level-set symmetries.

## Source correspondence

`arXiv:2210.11985v2`, Section 5 (`chapters/kPG_regular_graph.tex`, lines 1–282):
- Prop. 5.1:
  `two_mul_card_edgeFinset_tokenGraph_of_isRegularOfDegree`,
  `two_mul_sub_one_mul_card_edgeFinset_tokenGraph`, `card_edgeFinset_tokenGraph_rat`.
- Cor. 5.2: `card_edgeFinset_tokenGraph`,
  `card_edgeFinset_tokenGraph_of_isRegularOfDegree`, `card_edgeFinset_tokenGraph_div_johnsonGraph`.
- Prop. 5.3: `graphAvgDegree_tokenGraph_div`,
  `graphAvgDegree_tokenGraph_div_le_one`, `isRegularOfDegree_card_sub_one_iff_eq_top`,
  `graphAvgDegree_tokenGraph_div_eq_one_iff`.
- Prop. 5.4:
  `degree_tokenGraph_sub_eq_of_adj`, `degree_tokenGraph_eq_iff_degree_induce_eq`,
  `degree_induce_add_degree_induce_compl_eq_sub_one`.
- Cor. 5.5: `even_degree_tokenGraph_sub`,
  `two_dvd_degree_tokenGraph_add`.
- Prop. 5.6: `two_mul_card_edgeFinset_induce_le`,
  `degree_tokenGraph_eq_of_isRegularOfDegree`, `minDegree_tokenGraph_of_isRegularOfDegree`,
  `maxDegree_tokenGraph_of_isRegularOfDegree`.
- Lem. 5.7:
  `degree_tokenGraph_eq_of_cutBipartiteGraph_iso`, `even_degree_tokenGraph_iff`,
  `forall_even_degree_tokenGraph_of_exists`, `forall_even_or_forall_odd_degree_tokenGraph`.
- Prop. 5.8, Figs. 3–4: `card_tokenDegreeSet_one`,
  `card_tokenDegreeSet_one_le`, `c3SumC5Compl`, `c3SumC5ComplIso`, `connected_c3SumC5Compl`,
  `isRegularOfDegree_c3SumC5Compl`, `tokenDegreeSet_c3SumC5Compl_three`,
  `tokenDegreeSet_c3SumC5Compl_four`, `card_tokenDegreeSet_c3SumC5Compl_four_lt_three`,
  `connected_cycleGraph_eight`, `isRegularOfDegree_cycleGraph_eight`,
  `tokenDegreeSet_cycleGraph_eight_three`, `tokenDegreeSet_cycleGraph_eight_four`,
  `ssubset_tokenDegreeSet_cycleGraph_eight`, `regular3Graph8`, `connected_regular3Graph8`,
  `isRegularOfDegree_regular3Graph8`, `tokenDegreeSet_regular3Graph8_three`,
  `tokenDegreeSet_regular3Graph8_four`, `disjoint_tokenDegreeSet_regular3Graph8`,
  `not_forall_card_tokenDegreeSet_mono`.
- Prop. 5.9:
  `card_edgeFinset_induce_compl_eq_maxInducedEdges`,
  `card_edgeFinset_cutBipartiteGraph_le_of_eq_maxInducedEdges`.
- Prop. 5.10: `two_dvd_sub_of_mem_tokenDegreeSet`,
  `card_tokenDegreeLevel_eq_card_inducedSubgraphsWithEdges`,
  `card_inducedSubgraphsWithEdges_eq_compl`.
- Lem. 5.11:
  `two_mul_card_edgeFinset_induce_compl_sub`, `graphAvgDegree_induce_compl`,
  `abs_card_edgeFinset_induce_sub_compl`.
- Lem. 5.12:
  `card_edgeFinset_induce_add_compl`, `card_edgeFinset_induce_compl_eq_maxInducedEdges_compl`.

## Formalization notes

- **Prop. 5.1**: $\binom{\bar{n}-2}{k-2} = 0$ at $k = 1$,
  while `ℕ` subtraction gives `(n - 2).choose 0 = 1`; guarded in
  `two_mul_card_edgeFinset_tokenGraph_of_isRegularOfDegree`.
- **Prop. 5.8**: `D_{n-k} = D_k` and `|D_1| ≤ |D_k|` hold, but
  monotonicity is refuted under all standing hypotheses by
  `not_forall_card_tokenDegreeSet_mono` on `c3SumC5Compl ≃g (C_3 ⊕g C_5)ᶜ`
  (`|D_4| = 3 < 4 = |D_3|`).
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Edge Counts and Average Degrees -/

section EdgeCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_edgeFinset_congr {W : Type*} [Fintype W] {G₁ G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by subst h; congr!

omit [Fintype V] [DecidableEq V] in
private lemma card_edgeFinset_induce_congr (L : SimpleGraph V) [DecidableRel L.Adj]
    {s t : Finset V} (h : s = t) :
    (L.induce (s : Set V)).edgeFinset.card = (L.induce (t : Set V)).edgeFinset.card := by
  subst h; rfl

/-- Edge-count formula for `tokenGraph L k` over any finite simple graph `L` when `1 ≤ k`,
recalled from `SimpleGraph.card_edgeFinset_tokenGraph`. -/
theorem card_edgeFinset_tokenGraph (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk1 : 1 ≤ k) :
    (tokenGraph L k).edgeFinset.card =
      (Fintype.card V - 2).choose (k - 1) * L.edgeFinset.card :=
  SimpleGraph.card_edgeFinset_tokenGraph L hk1

/-- Edge-count formula for `tokenGraph L k` when `L` is `d`-regular and `1 ≤ k`. -/
theorem card_edgeFinset_tokenGraph_of_isRegularOfDegree (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) :
    2 * (tokenGraph L k).edgeFinset.card =
      (Fintype.card V - 2).choose (k - 1) * (Fintype.card V * d) := by
  have hhand : 2 * L.edgeFinset.card = Fintype.card V * d := by
    rw [← L.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
  rw [card_edgeFinset_tokenGraph L hk1, mul_left_comm, hhand]

/-- Vertex count and Zhu–Vandermonde edge-count formula for `tokenGraph L k` when `L` is
`d`-regular and `1 ≤ k ≤ Fintype.card V - 1`, guarding the `k = 1` boundary case. -/
theorem two_mul_card_edgeFinset_tokenGraph_of_isRegularOfDegree (L : SimpleGraph V)
    [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k)
    (hkn : k ≤ Fintype.card V - 1) :
    Fintype.card {s : Finset V // s.card = k} = (Fintype.card V).choose k ∧
      2 * (tokenGraph L k).edgeFinset.card =
        if 2 ≤ k then
          d * k * (Fintype.card V).choose k -
            Fintype.card V * d * (Fintype.card V - 2).choose (k - 2)
        else d * k * (Fintype.card V).choose k := by
  refine ⟨card_finset_card_eq k, ?_⟩; have hn2 : 2 ≤ Fintype.card V := by omega
  have hbase := card_edgeFinset_tokenGraph_of_isRegularOfDegree L hreg hk1
  split_ifs with hk2
  · have hvan := Nat.add_choose_eq (Fintype.card V - 2) 1 (k - 1)
    rw [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (k - 1).succ = k by omega,
      show k = (k - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ] at hvan
    dsimp only at hvan
    have hzero : ∑ x ∈ Finset.range (k - 2),
        (Fintype.card V - 2).choose x * (1).choose (k - 2 + 1 - x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Nat.choose_eq_zero_of_lt (show 1 < k - 2 + 1 - x by
          have := Finset.mem_range.mp hx; omega), mul_zero]
    rw [show k - 2 + 2 - 1 = k - 2 + 1 by omega, hzero, zero_add,
      show k - 2 + 1 - (k - 2) = 1 by omega, show k - 2 + 1 - (k - 2 + 1) = 0 by omega,
      Nat.choose_self, Nat.choose_zero_right, mul_one, mul_one,
      show k - 2 + 1 = k - 1 by omega] at hvan
    have hbin := Nat.add_one_mul_choose_eq (Fintype.card V - 1) (k - 1)
    rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega,
      show k - 1 + 1 = k by omega] at hbin
    have hmul : d * k * (Fintype.card V).choose k =
        (Fintype.card V - 2).choose (k - 1) * (Fintype.card V * d) +
          Fintype.card V * d * (Fintype.card V - 2).choose (k - 2) := by
      calc d * k * (Fintype.card V).choose k
          = d * (Fintype.card V * (Fintype.card V - 1).choose (k - 1)) := by
            rw [mul_assoc, mul_comm k, ← hbin]
        _ = Fintype.card V * d * ((Fintype.card V - 2).choose (k - 2) +
              (Fintype.card V - 2).choose (k - 1)) := by rw [hvan]; ring
        _ = _ := by ring
    omega
  · have hk_eq : k = 1 := by omega
    subst hk_eq; rw [Nat.sub_self, Nat.choose_zero_right, one_mul] at hbase
    rw [mul_one, Nat.choose_one_right, hbase, mul_comm]

/-- Closed product formula in `ℕ` for the edge count of `tokenGraph L k` when `L` is `d`-regular
and `1 ≤ k ≤ Fintype.card V - 1`. -/
theorem two_mul_sub_one_mul_card_edgeFinset_tokenGraph (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    2 * (Fintype.card V - 1) * (tokenGraph L k).edgeFinset.card =
      k * (Fintype.card V - k) * (Fintype.card V).choose k * d := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have h1 : (Fintype.card V - 1) * (Fintype.card V - 2).choose (k - 1) =
      (Fintype.card V - k) * (Fintype.card V - 1).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ Fintype.card V - 2),
      ← Nat.choose_symm (by omega : k - 1 ≤ Fintype.card V - 1),
      show Fintype.card V - 1 - (k - 1) = Fintype.card V - k by omega]
    have hbin := Nat.add_one_mul_choose_eq (Fintype.card V - 2) (Fintype.card V - 2 - (k - 1))
    rwa [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega,
      show Fintype.card V - 2 - (k - 1) + 1 = Fintype.card V - k by omega,
      mul_comm _ (Fintype.card V - k)] at hbin
  have h2 : Fintype.card V * (Fintype.card V - 1).choose (k - 1) =
      k * (Fintype.card V).choose k := by
    have hbin := Nat.add_one_mul_choose_eq (Fintype.card V - 1) (k - 1)
    rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega,
      show k - 1 + 1 = k by omega] at hbin; rw [hbin, mul_comm]
  calc 2 * (Fintype.card V - 1) * (tokenGraph L k).edgeFinset.card
      = (Fintype.card V - 1) * (2 * (tokenGraph L k).edgeFinset.card) := by ring
    _ = (Fintype.card V - 1) *
          ((Fintype.card V - 2).choose (k - 1) * (Fintype.card V * d)) := by
        rw [card_edgeFinset_tokenGraph_of_isRegularOfDegree L hreg hk1]
    _ = (Fintype.card V - k) * (Fintype.card V * (Fintype.card V - 1).choose (k - 1)) * d := by
        rw [← mul_assoc, h1]; ring
    _ = k * (Fintype.card V - k) * (Fintype.card V).choose k * d := by rw [h2]; ring

/-- Rational closed-form expression for the edge count of `tokenGraph L k`. -/
theorem card_edgeFinset_tokenGraph_rat (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    ((tokenGraph L k).edgeFinset.card : ℚ) =
      (k : ℚ) * ((Fintype.card V : ℚ) - k) * ((Fintype.card V).choose k : ℚ) * (d : ℚ) /
        (2 * ((Fintype.card V : ℚ) - 1)) := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hden : (2 * ((Fintype.card V : ℚ) - 1)) ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn2
    linarith
  have hnat : ((2 * (Fintype.card V - 1) * (tokenGraph L k).edgeFinset.card : ℕ) : ℚ) =
      ((k * (Fintype.card V - k) * (Fintype.card V).choose k * d : ℕ) : ℚ) := by
    exact_mod_cast two_mul_sub_one_mul_card_edgeFinset_tokenGraph L hreg hk1 hkn
  push_cast [Nat.cast_sub (by omega : k ≤ Fintype.card V),
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hnat
  exact eq_div_of_mul_eq hden (by linarith)

/-- Ratio of edge counts of `tokenGraph L k` and `johnsonGraph V k` for `d`-regular `L`. -/
theorem card_edgeFinset_tokenGraph_div_johnsonGraph (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    ((tokenGraph L k).edgeFinset.card : ℚ) / ((johnsonGraph V k).edgeFinset.card : ℚ) =
      (d : ℚ) / (Fintype.card V - 1 : ℚ) := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hJ_mul : 2 * (johnsonGraph V k).edgeFinset.card =
      (Fintype.card V - 2).choose (k - 1) * (Fintype.card V * (Fintype.card V - 1)) := by
    rw [card_edgeFinset_congr (tokenGraph_top (V := V) k).symm]
    exact card_edgeFinset_tokenGraph_of_isRegularOfDegree ⊤ IsRegularOfDegree.top hk1
  have hJ_pos : 0 < 2 * (johnsonGraph V k).edgeFinset.card := hJ_mul ▸ Nat.mul_pos
    (Nat.choose_pos (by omega : k - 1 ≤ Fintype.card V - 2)) (Nat.mul_pos (by omega) (by omega))
  have hJ_ne : ((johnsonGraph V k).edgeFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (Fintype.card V : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  have hL_q : 2 * ((tokenGraph L k).edgeFinset.card : ℚ) =
      ((Fintype.card V - 2).choose (k - 1) : ℚ) * ((Fintype.card V : ℚ) * d) := by
    exact_mod_cast card_edgeFinset_tokenGraph_of_isRegularOfDegree L hreg hk1
  have hJ_q : 2 * ((johnsonGraph V k).edgeFinset.card : ℚ) =
      ((Fintype.card V - 2).choose (k - 1) : ℚ) *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
    have h : ((2 * (johnsonGraph V k).edgeFinset.card : ℕ) : ℚ) =
        (((Fintype.card V - 2).choose (k - 1) *
          (Fintype.card V * (Fintype.card V - 1)) : ℕ) : ℚ) := by exact_mod_cast hJ_mul
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at h; exact h
  rw [div_eq_div_iff hJ_ne hn1_ne]
  have hcross : 2 * ((tokenGraph L k).edgeFinset.card : ℚ) * ((Fintype.card V : ℚ) - 1) =
      2 * ((d : ℚ) * ((johnsonGraph V k).edgeFinset.card : ℚ)) := by
    calc 2 * ((tokenGraph L k).edgeFinset.card : ℚ) * ((Fintype.card V : ℚ) - 1)
        = ((Fintype.card V - 2).choose (k - 1) : ℚ) * ((Fintype.card V : ℚ) * d) *
            ((Fintype.card V : ℚ) - 1) := by rw [← hL_q]
      _ = d * (((Fintype.card V - 2).choose (k - 1) : ℚ) *
            ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))) := by ring
      _ = 2 * ((d : ℚ) * ((johnsonGraph V k).edgeFinset.card : ℚ)) := by rw [← hJ_q]; ring
  linarith

/-- Normalized average degree of `tokenGraph L k` for a `d`-regular graph `L`. -/
theorem graphAvgDegree_tokenGraph_div (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    graphAvgDegree (tokenGraph L k) / (k * (Fintype.card V - k) : ℚ) =
      (d : ℚ) / (Fintype.card V - 1 : ℚ) := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hc : ((Fintype.card V).choose k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk : (Fintype.card V : ℚ) - k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ k))
  have hn1 : (Fintype.card V : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  rw [graphAvgDegree_eq_two_mul_card_edgeFinset_div, card_finset_card_eq,
    card_edgeFinset_tokenGraph_rat L hreg hk1 hkn, mul_div_assoc', div_div, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hn1)
      (mul_ne_zero hc (mul_ne_zero hk_ne hnk))) hn1]; ring

/-- Upper bound on the normalized average degree of `tokenGraph L k` for `d`-regular `L`. -/
theorem graphAvgDegree_tokenGraph_div_le_one (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    graphAvgDegree (tokenGraph L k) / (k * (Fintype.card V - k) : ℚ) ≤ 1 := by
  rw [graphAvgDegree_tokenGraph_div L hreg hk1 hkn]
  have hn2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hd_lt : d < Fintype.card V := by simpa [hreg.degree_eq v] using L.degree_lt_card_verts v
  have hn1_pos : (0 : ℚ) < Fintype.card V - 1 := by
    have : (1 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
    linarith
  rw [div_le_one hn1_pos]
  have hd_le : (d : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : d ≤ Fintype.card V - 1)
  rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hd_le

omit [DecidableEq V] in
/-- A finite graph is `(Fintype.card V - 1)`-regular iff it is the complete graph `⊤`. -/
theorem isRegularOfDegree_card_sub_one_iff_eq_top (L : SimpleGraph V)
    [DecidableRel L.Adj] : L.IsRegularOfDegree (Fintype.card V - 1) ↔ L = ⊤ := by
  classical
  refine ⟨fun hreg ↦ ?_, fun htop ↦ by subst htop; intro v; simp⟩
  ext u v; simp only [top_adj]
  exact ⟨fun h ↦ L.ne_of_adj h, fun huv ↦ ((L.degree_eq_card_sub_one u).mp (hreg.degree_eq u)) huv⟩

/-- The normalized average degree of `tokenGraph L k` equals `1` iff `L = ⊤`. -/
theorem graphAvgDegree_tokenGraph_div_eq_one_iff (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    graphAvgDegree (tokenGraph L k) / (k * (Fintype.card V - k) : ℚ) = 1 ↔ L = ⊤ := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn1 : (Fintype.card V : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
  rw [graphAvgDegree_tokenGraph_div L hreg hk1 hkn, div_eq_one_iff_eq hn1,
    ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_inj]
  refine ⟨fun hd ↦ (isRegularOfDegree_card_sub_one_iff_eq_top L).mp (hd ▸ hreg), fun htop ↦ ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have h2 := ((isRegularOfDegree_card_sub_one_iff_eq_top L).mpr htop).degree_eq v
  have h1 := hreg.degree_eq v; omega

end EdgeCounts

/-! ### 2. Degree Formula, Parity, and Cut-Bipartite Invariance -/

section DegreeSequence

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Twice the number of edges induced on `s.1` in a `d`-regular graph `L` is at most `k * d`. -/
theorem two_mul_card_edgeFinset_induce_le (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (s : {s : Finset V // s.card = k}) :
    2 * (L.induce (s.1 : Set V)).edgeFinset.card ≤ k * d := by
  classical
  have h := degree_tokenGraph_add_two_mul_card_induce_edges L s
  simp only [hreg.degree_eq, Finset.sum_const, s.2, smul_eq_mul] at h; omega

/-- Exact degree formula in `tokenGraph L k` for a `d`-regular graph `L`. -/
theorem degree_tokenGraph_eq_of_isRegularOfDegree (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).degree s = k * d - 2 * (L.induce (s.1 : Set V)).edgeFinset.card := by
  have h := degree_tokenGraph_add_two_mul_card_induce_edges L s
  simp only [hreg.degree_eq, Finset.sum_const, s.2, smul_eq_mul] at h; omega

/-- Minimum degree of `tokenGraph L k` for a `d`-regular graph `L` when `k ≤ Fintype.card V`. -/
theorem minDegree_tokenGraph_of_isRegularOfDegree (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V) :
    (tokenGraph L k).minDegree = k * d - 2 * maxInducedEdges L k := by
  obtain ⟨s₀, hs₀⟩ := exists_card_edgeFinset_induce_eq_maxInducedEdges L hk
  have : Nonempty {s : Finset V // s.card = k} := ⟨s₀⟩
  refine le_antisymm ((minDegree_le_degree _ s₀).trans_eq
    (by rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg s₀, hs₀]))
    (le_minDegree_of_forall_le_degree _ _ fun s ↦ by
      rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg s]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (le_maxInducedEdges L s)) (k * d))

/-- Maximum degree of `tokenGraph L k` for a `d`-regular graph `L` when `k ≤ Fintype.card V`. -/
theorem maxDegree_tokenGraph_of_isRegularOfDegree (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V) :
    (tokenGraph L k).maxDegree = k * d - 2 * minInducedEdges L k := by
  obtain ⟨s₀, hs₀⟩ := exists_card_edgeFinset_induce_eq_minInducedEdges L hk
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun s ↦ by
    rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg s]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (minInducedEdges_le L s)) (k * d)) ?_
  calc k * d - 2 * minInducedEdges L k
      = (tokenGraph L k).degree s₀ := by
        rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg s₀, hs₀]
    _ ≤ (tokenGraph L k).maxDegree := degree_le_maxDegree _ s₀

private lemma degree_induce_eq_card_inter (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) (u : ↥(s : Set V)) :
    (L.induce (s : Set V)).degree u = (L.neighborFinset u.1 ∩ s).card := by
  rw [← card_neighborFinset_eq_degree]; refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_inter.mpr ⟨(L.mem_neighborFinset _ _).mpr
      (((L.induce (s : Set V)).mem_neighborFinset u w).mp hw), w.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_inter.mp hx).2⟩,
      ((L.induce (s : Set V)).mem_neighborFinset u _).mpr
        ((L.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1), rfl⟩)

omit [Fintype V] in
private lemma card_edgeFinset_induce_eq_erase_add_degree (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) {v : V} (hv : v ∈ s) :
    (L.induce (s : Set V)).edgeFinset.card =
      (L.induce ((s.erase v : Finset V) : Set V)).edgeFinset.card +
        (L.induce (s : Set V)).degree ⟨v, hv⟩ := by
  classical
  let H := L.induce (s : Set V); let v₀ : ↥(s : Set V) := ⟨v, hv⟩
  have hpart : H.edgeFinset.card = (H.edgeFinset.filter (fun e ↦ v₀ ∉ e)).card +
      (H.edgeFinset.filter (fun e ↦ v₀ ∈ e)).card := by
    simpa [add_comm] using (Finset.card_filter_add_card_filter_not (s := H.edgeFinset)
      (p := fun e ↦ v₀ ∈ e)).symm
  have hinc : (H.edgeFinset.filter (fun e ↦ v₀ ∈ e)).card = H.degree v₀ := by
    rw [← SimpleGraph.incidenceFinset_eq_filter (G := H) v₀, card_incidenceFinset_eq_degree]
  have hrest : (H.edgeFinset.filter (fun e ↦ v₀ ∉ e)).card =
      (L.induce ((s.erase v : Finset V) : Set V)).edgeFinset.card := by
    let emb : ↥((s.erase v : Finset V) : Set V) ↪ ↥(s : Set V) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    symm; refine Finset.card_bij (fun e _ ↦ e.map emb) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective emb.injective h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ x y =>
      have hadj : L.Adj x.1 y.1 := mem_edgeFinset.mp he
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, ?_⟩
      simp only [Sym2.map_mk, Sym2.mem_iff, emb]; rintro (hx | hy)
      · exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx).symm
      · exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val hy).symm
    · induction e using Sym2.ind with | _ x y =>
      obtain ⟨he_edge, hv_n⟩ := Finset.mem_filter.mp he
      have hadj : L.Adj x.1 y.1 := mem_edgeFinset.mp he_edge
      have hxv : x.1 ≠ v := fun h ↦ hv_n (Sym2.mem_iff.mpr (Or.inl (Subtype.ext h.symm)))
      have hyv : y.1 ≠ v := fun h ↦ hv_n (Sym2.mem_iff.mpr (Or.inr (Subtype.ext h.symm)))
      exact ⟨s(⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩,
        ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩), mem_edgeFinset.mpr hadj, rfl⟩
  rw [hpart, hinc, hrest]

/-- Exact integer difference between degrees of adjacent configurations `s` and `t` in
`tokenGraph L k` for a `d`-regular graph `L`. -/
theorem degree_tokenGraph_sub_eq_of_adj (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) {s t : {s : Finset V // s.card = k}}
    (hadj : (tokenGraph L k).Adj s t) {v w : V} (hsv : s.1 \ t.1 = {v})
    (htw : t.1 \ s.1 = {w}) :
    ((tokenGraph L k).degree s : ℤ) - (tokenGraph L k).degree t =
      2 * (((L.induce (t.1 : Set V)).degree
          ⟨w, Finset.sdiff_subset (htw ▸ Finset.mem_singleton_self w)⟩ : ℤ) -
        (L.induce (s.1 : Set V)).degree
          ⟨v, Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)⟩) := by
  have hv_s : v ∈ s.1 := Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)
  have hw_t : w ∈ t.1 := Finset.sdiff_subset (htw ▸ Finset.mem_singleton_self w)
  have herase_eq : s.1.erase v = t.1.erase w := by
    obtain ⟨v', _, w', hw', -, ht'⟩ := tokenGraph_adj_iff_exists_mem.mp hadj
    have hsv' : s.1 \ t.1 = {v'} := by
      rw [ht']; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      grind
    have htw' : t.1 \ s.1 = {w'} := by
      rw [ht']; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      grind
    obtain rfl := Finset.singleton_inj.mp (hsv.symm.trans hsv')
    obtain rfl := Finset.singleton_inj.mp (htw.symm.trans htw')
    rw [ht', Finset.erase_insert (fun h ↦ hw' (Finset.mem_of_mem_erase h))]
  have hs_e := card_edgeFinset_induce_eq_erase_add_degree L s.1 hv_s
  have ht_e := card_edgeFinset_induce_eq_erase_add_degree L t.1 hw_t; rw [herase_eq] at hs_e
  have hds := degree_tokenGraph_add_two_mul_card_induce_edges L s
  have hdt := degree_tokenGraph_add_two_mul_card_induce_edges L t
  simp only [hreg.degree_eq, Finset.sum_const, s.2, t.2, smul_eq_mul] at hds hdt; omega

/-- Adjacent configurations `s` and `t` in `tokenGraph L k` (for `d`-regular `L`) have equal
degrees iff `v ∈ s \ t` and `w ∈ t \ s` have equal induced degrees. -/
theorem degree_tokenGraph_eq_iff_degree_induce_eq (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) {s t : {s : Finset V // s.card = k}}
    (hadj : (tokenGraph L k).Adj s t) {v w : V} (hsv : s.1 \ t.1 = {v})
    (htw : t.1 \ s.1 = {w}) :
    (tokenGraph L k).degree s = (tokenGraph L k).degree t ↔
      (L.induce (s.1 : Set V)).degree
          ⟨v, Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)⟩ =
        (L.induce (t.1 : Set V)).degree
          ⟨w, Finset.sdiff_subset (htw ▸ Finset.mem_singleton_self w)⟩ := by
  have hdiff := degree_tokenGraph_sub_eq_of_adj L hreg hadj hsv htw; omega

/-- Conservation of induced degree across `s` and `tᶜ` for adjacent `s, t` in `tokenGraph L k`. -/
theorem degree_induce_add_degree_induce_compl_eq_sub_one (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) {s t : {s : Finset V // s.card = k}}
    (hadj : (tokenGraph L k).Adj s t) {v w : V} (hsv : s.1 \ t.1 = {v})
    (htw : t.1 \ s.1 = {w}) :
    (L.induce (s.1 : Set V)).degree
          ⟨v, Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)⟩ +
        (L.induce ((t.1ᶜ : Finset V) : Set V)).degree
          ⟨v, Finset.mem_compl.mpr
            (Finset.mem_sdiff.mp (hsv ▸ Finset.mem_singleton_self v)).2⟩ = d - 1 := by
  have hv_s : v ∈ s.1 := Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)
  have hv_nt : v ∉ t.1 := (Finset.mem_sdiff.mp (hsv ▸ Finset.mem_singleton_self v)).2
  have hw_t : w ∈ t.1 := Finset.sdiff_subset (htw ▸ Finset.mem_singleton_self w)
  have hw_ns : w ∉ s.1 := (Finset.mem_sdiff.mp (htw ▸ Finset.mem_singleton_self w)).2
  have hLvw : L.Adj v w := by
    obtain ⟨v', w', hsv', htw', hL⟩ := tokenGraph_adj_iff_sdiff.mp hadj
    exact (Finset.singleton_inj.mp (hsv.symm.trans hsv')) ▸
      (Finset.singleton_inj.mp (htw.symm.trans htw')) ▸ hL
  have hdisj : Disjoint (L.neighborFinset v ∩ s.1) (L.neighborFinset v ∩ t.1ᶜ) := by
    refine Finset.disjoint_left.mpr fun x hxs hxtc ↦ ?_
    have hxv : x ∈ s.1 \ t.1 := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hxs).2, Finset.mem_compl.mp (Finset.mem_inter.mp hxtc).2⟩
    rw [hsv, Finset.mem_singleton] at hxv
    exact L.notMem_neighborFinset_self v (hxv ▸ (Finset.mem_inter.mp hxs).1)
  have hunion :
      (L.neighborFinset v ∩ s.1) ∪ (L.neighborFinset v ∩ t.1ᶜ) = (L.neighborFinset v).erase w := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_erase,
      mem_neighborFinset]
    refine ⟨?_, fun ⟨hxw, hx⟩ ↦ ?_⟩
    · rintro (⟨hx, hxs⟩ | ⟨hx, hxt⟩) <;>
        [exact ⟨fun h ↦ hw_ns (h ▸ hxs), hx⟩; exact ⟨fun h ↦ hxt (h ▸ hw_t), hx⟩]
    · by_cases hxt : x ∈ t.1
      · exact Or.inl ⟨hx, by
          by_contra hxs
          exact hxw <| Finset.mem_singleton.mp (htw ▸ Finset.mem_sdiff.mpr ⟨hxt, hxs⟩)⟩
      · exact Or.inr ⟨hx, hxt⟩
  have hcard_tot : (L.neighborFinset v ∩ s.1).card + (L.neighborFinset v ∩ t.1ᶜ).card + 1 = d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_add_one ((L.mem_neighborFinset v w).mpr hLvw),
      card_neighborFinset_eq_degree, hreg.degree_eq v]
  have h1 : (L.induce (s.1 : Set V)).degree
      ⟨v, Finset.sdiff_subset (hsv ▸ Finset.mem_singleton_self v)⟩ =
      (L.neighborFinset v ∩ s.1).card := degree_induce_eq_card_inter L s.1 ⟨v, hv_s⟩
  have h2 : (L.induce ((t.1ᶜ : Finset V) : Set V)).degree
      ⟨v, Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hsv ▸ Finset.mem_singleton_self v)).2⟩ =
      (L.neighborFinset v ∩ t.1ᶜ).card :=
    degree_induce_eq_card_inter L t.1ᶜ ⟨v, Finset.mem_compl.mpr hv_nt⟩
  omega

/-- For `d`-regular `L`, the degree difference between any two `k`-configurations is even. -/
theorem even_degree_tokenGraph_sub (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (s t : {s : Finset V // s.card = k}) :
    Even (((tokenGraph L k).degree s : ℤ) - (tokenGraph L k).degree t) := by
  have hs := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s
  have ht := degree_tokenGraph_eq_of_isRegularOfDegree L hreg t
  have hle_s := two_mul_card_edgeFinset_induce_le L hreg s
  have hle_t := two_mul_card_edgeFinset_induce_le L hreg t
  exact ⟨((L.induce (t.1 : Set V)).edgeFinset.card : ℤ) -
    (L.induce (s.1 : Set V)).edgeFinset.card, by omega⟩

/-- For any `d`-regular graph `L`, the degree sum of any two `k`-configurations is even. -/
theorem two_dvd_degree_tokenGraph_add (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (s t : {s : Finset V // s.card = k}) :
    2 ∣ (tokenGraph L k).degree s + (tokenGraph L k).degree t := by
  have hs := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s
  have ht := degree_tokenGraph_eq_of_isRegularOfDegree L hreg t
  have hle_s := two_mul_card_edgeFinset_induce_le L hreg s
  have hle_t := two_mul_card_edgeFinset_induce_le L hreg t
  exact ⟨k * d - (L.induce (s.1 : Set V)).edgeFinset.card -
    (L.induce (t.1 : Set V)).edgeFinset.card, by omega⟩

/-- Isomorphic cut-bipartite subgraphs force equal degrees in `tokenGraph L k`. -/
theorem degree_tokenGraph_eq_of_cutBipartiteGraph_iso (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} {s t : {s : Finset V // s.card = k}}
    (hiso : Nonempty (cutBipartiteGraph L s.1 ≃g cutBipartiteGraph L t.1)) :
    (tokenGraph L k).degree s = (tokenGraph L k).degree t := by
  obtain ⟨e⟩ := hiso; rw [← card_edgeFinset_cutBipartiteGraph, ← card_edgeFinset_cutBipartiteGraph]
  exact e.card_edgeFinset_eq

/-- For `d`-regular `L`, `(tokenGraph L k).degree s` is even iff `k * d` is even. -/
theorem even_degree_tokenGraph_iff (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (s : {s : Finset V // s.card = k}) :
    Even ((tokenGraph L k).degree s) ↔ Even (k * d) := by
  have h := degree_tokenGraph_add_two_mul_card_induce_edges L s
  simp only [hreg.degree_eq, Finset.sum_const, s.2, smul_eq_mul] at h; rw [← h, Nat.even_add]; simp

/-- If some `k`-configuration in `tokenGraph L k` has even degree, then all do. -/
theorem forall_even_degree_tokenGraph_of_exists (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hex : ∃ s : {s : Finset V // s.card = k},
      Even ((tokenGraph L k).degree s)) :
    ∀ t : {s : Finset V // s.card = k}, Even ((tokenGraph L k).degree t) := by
  obtain ⟨s, hs⟩ := hex; intro t
  exact (even_degree_tokenGraph_iff L hreg t).mpr ((even_degree_tokenGraph_iff L hreg s).mp hs)

/-- Either every vertex of `tokenGraph L k` has even degree or every vertex has odd degree. -/
theorem forall_even_or_forall_odd_degree_tokenGraph (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) :
    (∀ s : {s : Finset V // s.card = k}, Even ((tokenGraph L k).degree s)) ∨
      (∀ s : {s : Finset V // s.card = k}, Odd ((tokenGraph L k).degree s)) := by
  by_cases hkd : Even (k * d)
  · exact Or.inl fun s ↦ (even_degree_tokenGraph_iff L hreg s).mpr hkd
  · exact Or.inr fun s ↦ Nat.not_even_iff_odd.mp fun hs ↦
      hkd ((even_degree_tokenGraph_iff L hreg s).mp hs)

end DegreeSequence

/-! ### 3. Degree Sets, Counterexample, and Concrete Graph Comparisons -/

section DegreeSetsAndExamples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `d`-regular graph on a nonempty finite vertex set, `tokenDegreeSet L 1` has card `1`. -/
theorem card_tokenDegreeSet_one [Nonempty V] (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ}
    (hreg : L.IsRegularOfDegree d) : (tokenDegreeSet L 1).card = 1 := by
  have heq : tokenDegreeSet L 1 = {d} := by
    ext l; rw [mem_tokenDegreeSet, Finset.mem_singleton]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hl ↦ ?_⟩
    · have h1 := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s
      have he : (L.induce (s.1 : Set V)).edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        induction e using Sym2.ind with | _ x y =>
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
          exact (L.induce (s.1 : Set V)).ne_of_adj (mem_edgeFinset.mp he) (Subtype.ext
            ((by simpa [ha] using x.2 : x.1 = a).trans (by simpa [ha] using y.2 : y.1 = a).symm))
      rw [h1, he, Finset.card_empty] at hs; omega
    · obtain ⟨v⟩ := ‹Nonempty V›; refine ⟨⟨{v}, Finset.card_singleton v⟩, ?_⟩
      rw [hl, ← (tokenGraphOneIso L).degree_eq ⟨{v}, Finset.card_singleton v⟩,
        tokenGraphOneIso_apply, hreg.degree_eq]
  rw [heq, Finset.card_singleton]

/-- For `d`-regular `L` and `1 ≤ k ≤ Fintype.card V`,
`(tokenDegreeSet L 1).card ≤ (tokenDegreeSet L k).card`. -/
theorem card_tokenDegreeSet_one_le (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (tokenDegreeSet L 1).card ≤ (tokenDegreeSet L k).card := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); rw [card_tokenDegreeSet_one L hreg]
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hkn)
  exact Finset.card_pos.mpr ⟨(tokenGraph L k).degree ⟨s, hs⟩, degree_mem_tokenDegreeSet L ⟨s, hs⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma two_mul_card_induce_edges_eq_filter (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) :
    2 * (L.induce (s : Set V)).edgeFinset.card =
      ((s ×ˢ s).filter fun p ↦ L.Adj p.1 p.2).card := by
  classical
  rw [SimpleGraph.two_mul_card_edgeFinset]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩,
      (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
    (fun p hp ↦ ?_)
  obtain ⟨hp_prod, hp_adj⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_prod
  exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_adj⟩, rfl⟩

private def count8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
  (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0)

private def row8 (r : Fin 8 → Bool) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 && r 0 then 1 else 0) + (if b1 && r 1 then 1 else 0) +
  (if b2 && r 2 then 1 else 0) + (if b3 && r 3 then 1 else 0) +
  (if b4 && r 4 then 1 else 0) + (if b5 && r 5 then 1 else 0) +
  (if b6 && r 6 then 1 else 0) + (if b7 && r 7 then 1 else 0)

private def twoEdges8 (adj : Fin 8 → Fin 8 → Bool) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then row8 (adj 0) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b1 then row8 (adj 1) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b2 then row8 (adj 2) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b3 then row8 (adj 3) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b4 then row8 (adj 4) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b5 then row8 (adj 5) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b6 then row8 (adj 6) b0 b1 b2 b3 b4 b5 b6 b7 else 0) +
  (if b7 then row8 (adj 7) b0 b1 b2 b3 b4 b5 b6 b7 else 0)

private lemma sum_fin8 (f : Fin 8 → ℕ) :
    (∑ i : Fin 8, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have hu : (Finset.univ : Finset (Fin 8)) =
      ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).toFinset := by decide
  have hn : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
  rw [hu, List.sum_toFinset _ hn]; simp [add_assoc]

private lemma count8_eq_card (s : Finset (Fin 8)) :
    count8 (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))
      (decide (4 ∈ s)) (decide (5 ∈ s)) (decide (6 ∈ s)) (decide (7 ∈ s)) = s.card := by
  have hs : s.card = ∑ i : Fin 8, if i ∈ s then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hs, sum_fin8]; simp [count8]

private lemma twoEdges8_eq_filter (L : SimpleGraph (Fin 8)) [DecidableRel L.Adj]
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, adj i j = decide (L.Adj i j))
    (s : Finset (Fin 8)) :
    twoEdges8 adj (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))
      (decide (4 ∈ s)) (decide (5 ∈ s)) (decide (6 ∈ s)) (decide (7 ∈ s)) =
      ((s ×ˢ s).filter fun p ↦ L.Adj p.1 p.2).card := by
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (if Q then (1 : ℕ) else 0) else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _; by_cases h : P <;> simp [h]
  have hrow : ∀ i : Fin 8, (∑ j ∈ s, if L.Adj i j then 1 else 0) =
      row8 (adj i) (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))
        (decide (4 ∈ s)) (decide (5 ∈ s)) (decide (6 ∈ s)) (decide (7 ∈ s)) := fun i ↦ by
    have h1 : (∑ j ∈ s, if L.Adj i j then 1 else 0) =
        ∑ j : Fin 8, if j ∈ s then (if L.Adj i j then 1 else 0) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, sum_fin8]; simp [row8, hadj, hite]
  have houter : ((s ×ˢ s).filter fun p ↦ L.Adj p.1 p.2).card =
      ∑ i : Fin 8, if i ∈ s then ∑ j ∈ s, if L.Adj i j then 1 else 0 else 0 := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_ite_mem, Finset.univ_inter]
  rw [houter]; simp_rw [hrow]; rw [sum_fin8]; simp [twoEdges8]

private lemma tokenDegreeSet_eq_of_adj8 (L : SimpleGraph (Fin 8)) [DecidableRel L.Adj]
    (adj : Fin 8 → Fin 8 → Bool) (hadj : ∀ i j : Fin 8, adj i j = decide (L.Adj i j))
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (target : Finset ℕ)
    (hsub : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, count8 b0 b1 b2 b3 b4 b5 b6 b7 = k →
      k * d - twoEdges8 adj b0 b1 b2 b3 b4 b5 b6 b7 ∈ target)
    (hsup : ∀ l ∈ target, ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      count8 b0 b1 b2 b3 b4 b5 b6 b7 = k ∧ k * d - twoEdges8 adj b0 b1 b2 b3 b4 b5 b6 b7 = l) :
    tokenDegreeSet L k = target := by
  ext l; refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨⟨s, hs⟩, rfl⟩ := (mem_tokenDegreeSet L k l).mp hl
    rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg ⟨s, hs⟩,
      two_mul_card_induce_edges_eq_filter, ← twoEdges8_eq_filter L adj hadj s]
    exact hsub _ _ _ _ _ _ _ _ ((count8_eq_card s).trans hs)
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hcnt, hedg⟩ := hsup l hl
    let f : Fin 8 → Bool := fun i ↦ match i with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    let s : Finset (Fin 8) := Finset.univ.filter fun i ↦ f i
    have hf : ∀ i : Fin 8, decide (i ∈ s) = f i := fun i ↦ by simp [s]
    have hcnt' : s.card = k := by
      rw [← count8_eq_card s, hf 0, hf 1, hf 2, hf 3, hf 4, hf 5, hf 6, hf 7]; exact hcnt
    refine (mem_tokenDegreeSet L k l).mpr ⟨⟨s, hcnt'⟩, ?_⟩
    rw [degree_tokenGraph_eq_of_isRegularOfDegree L hreg ⟨s, hcnt'⟩,
      two_mul_card_induce_edges_eq_filter, ← twoEdges8_eq_filter L adj hadj s,
      hf 0, hf 1, hf 2, hf 3, hf 4, hf 5, hf 6, hf 7]
    exact hedg

/-- Complement of the disjoint union `cycleGraph 3 ⊕g cycleGraph 5` realized on `Fin 8`. -/
@[expose] def c3SumC5Compl : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧
    ¬ (3 ≤ u.val ∧ 3 ≤ v.val ∧ ((u.val - 3 + 1) % 5 = v.val - 3 ∨ (v.val - 3 + 1) % 5 = u.val - 3))
  symm.symm _ _ h :=
    ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩, fun ⟨h1, h2, h3⟩ ↦ h.2.2 ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `c3SumC5Compl`. -/
theorem c3SumC5Compl_def :
    c3SumC5Compl.Adj = fun u v ↦ u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧
      ¬ (3 ≤ u.val ∧ 3 ≤ v.val ∧
        ((u.val - 3 + 1) % 5 = v.val - 3 ∨ (v.val - 3 + 1) % 5 = u.val - 3)) := rfl

/-- Adjacency characterization in `c3SumC5Compl`. -/
@[simp, grind =]
theorem c3SumC5Compl_adj (u v : Fin 8) :
    c3SumC5Compl.Adj u v ↔ u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧
      ¬ (3 ≤ u.val ∧ 3 ≤ v.val ∧
        ((u.val - 3 + 1) % 5 = v.val - 3 ∨ (v.val - 3 + 1) % 5 = u.val - 3)) := Iff.rfl

/-- Decidable adjacency for `c3SumC5Compl`. -/
scoped instance instDecidableRelC3SumC5ComplAdj : DecidableRel c3SumC5Compl.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧
    ¬ (3 ≤ u.val ∧ 3 ≤ v.val ∧
      ((u.val - 3 + 1) % 5 = v.val - 3 ∨ (v.val - 3 + 1) % 5 = u.val - 3))))

/-- Explicit graph isomorphism between `c3SumC5Compl` and `(cycleGraph 3 ⊕g cycleGraph 5)ᶜ`. -/
@[expose] def c3SumC5ComplIso : c3SumC5Compl ≃g (cycleGraph 3 ⊕g cycleGraph 5)ᶜ where
  toFun i := if h : i.val < 3 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 3, by omega⟩
  invFun x := match x with | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr j => ⟨j.val + 3, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_rel_iff' {u v} := by
    let _inst : DecidableRel (cycleGraph 3 ⊕g cycleGraph 5).Adj := fun x y ↦ match x, y with
      | .inl a, .inl b => inferInstanceAs (Decidable ((cycleGraph 3).Adj a b))
      | .inr a, .inr b => inferInstanceAs (Decidable ((cycleGraph 5).Adj a b))
      | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)
    revert u v; decide

/-- `c3SumC5Compl` is connected. -/
theorem connected_c3SumC5Compl : c3SumC5Compl.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨3, fun v ↦ ?_⟩
  have h03 : c3SumC5Compl.Adj 0 3 := by decide
  have h3v : ∀ w : Fin 8, w.val < 3 → c3SumC5Compl.Adj 3 w := by decide
  have h0v : ∀ w : Fin 8, 3 ≤ w.val → c3SumC5Compl.Adj 0 w := by decide
  by_cases hv : v.val < 3
  · exact (h3v v hv).reachable
  · exact h03.symm.reachable.trans (h0v v (by omega)).reachable

/-- `c3SumC5Compl` is `5`-regular. -/
theorem isRegularOfDegree_c3SumC5Compl : c3SumC5Compl.IsRegularOfDegree 5 := fun v ↦ by
  fin_cases v <;> decide

private def c3SumC5Adj (i j : Fin 8) : Bool :=
  (i != j) && !(Nat.blt i.val 3 && Nat.blt j.val 3) &&
    !(Nat.ble 3 i.val && Nat.ble 3 j.val &&
      ((i.val - 3 + 1) % 5 == j.val - 3 || (j.val - 3 + 1) % 5 == i.val - 3))

/-- The degree set of `tokenGraph c3SumC5Compl 3` is `{9, 11, 13, 15}`. -/
theorem tokenDegreeSet_c3SumC5Compl_three : tokenDegreeSet c3SumC5Compl 3 = {9, 11, 13, 15} :=
  tokenDegreeSet_eq_of_adj8 _ c3SumC5Adj (by decide) isRegularOfDegree_c3SumC5Compl _
    (by decide) (by decide)

/-- The degree set of `tokenGraph c3SumC5Compl 4` is `{10, 12, 14}`. -/
theorem tokenDegreeSet_c3SumC5Compl_four : tokenDegreeSet c3SumC5Compl 4 = {10, 12, 14} :=
  tokenDegreeSet_eq_of_adj8 _ c3SumC5Adj (by decide) isRegularOfDegree_c3SumC5Compl _
    (by decide) (by decide)

/-- Counterexample refuting monotonicity of `|D_k|`: `c3SumC5Compl` satisfies `|D_4| < |D_3|`. -/
theorem card_tokenDegreeSet_c3SumC5Compl_four_lt_three :
    (tokenDegreeSet c3SumC5Compl 4).card < (tokenDegreeSet c3SumC5Compl 3).card := by
  rw [tokenDegreeSet_c3SumC5Compl_four, tokenDegreeSet_c3SumC5Compl_three]; decide

/-- Literal refutation of Proposition 5.8 under all standing and
local hypotheses (`L` connected and `d`-regular, `1 ≤ k' ≤ k ≤ Fintype.card V / 2`): on
`c3SumC5Compl` (`n = 8`), `|D_4| = 3 < 4 = |D_3|` (and likewise `|D_4| < |D_5|` on the upper
half). -/
theorem not_forall_card_tokenDegreeSet_mono :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
        (_ : L.Connected) (d : ℕ) (_ : L.IsRegularOfDegree d) (k' k : ℕ) (_ : 1 ≤ k')
        (_ : k' ≤ k) (_ : k ≤ Fintype.card V / 2),
        (tokenDegreeSet L k').card ≤ (tokenDegreeSet L k).card) := by
  intro h
  have hle := h (Fin 8) c3SumC5Compl connected_c3SumC5Compl 5 isRegularOfDegree_c3SumC5Compl
    3 4 (by omega) (by omega) (by decide)
  exact card_tokenDegreeSet_c3SumC5Compl_four_lt_three.not_ge hle

/-- `cycleGraph 8` is connected. -/
theorem connected_cycleGraph_eight : (cycleGraph 8).Connected :=
  SimpleGraph.connected_cycleGraph_add_one (n := 7)

/-- `cycleGraph 8` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_eight : (cycleGraph 8).IsRegularOfDegree 2 :=
  fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 5)

private def cycle8Adj (i j : Fin 8) : Bool :=
  (i.val + 1) % 8 == j.val || (j.val + 1) % 8 == i.val

/-- The degree set of `tokenGraph (cycleGraph 8) 3` is `{2, 4, 6}`. -/
theorem tokenDegreeSet_cycleGraph_eight_three : tokenDegreeSet (cycleGraph 8) 3 = {2, 4, 6} :=
  tokenDegreeSet_eq_of_adj8 _ cycle8Adj (by decide) isRegularOfDegree_cycleGraph_eight _
    (by decide) (by decide)

/-- The degree set of `tokenGraph (cycleGraph 8) 4` is `{2, 4, 6, 8}`. -/
theorem tokenDegreeSet_cycleGraph_eight_four : tokenDegreeSet (cycleGraph 8) 4 = {2, 4, 6, 8} :=
  tokenDegreeSet_eq_of_adj8 _ cycle8Adj (by decide) isRegularOfDegree_cycleGraph_eight _
    (by decide) (by decide)

/-- Proper inclusion of degree sets for `cycleGraph 8`: `D_3 ⊂ D_4`. -/
theorem ssubset_tokenDegreeSet_cycleGraph_eight :
    tokenDegreeSet (cycleGraph 8) 3 ⊂ tokenDegreeSet (cycleGraph 8) 4 := by
  rw [tokenDegreeSet_cycleGraph_eight_three, tokenDegreeSet_cycleGraph_eight_four]; decide

/-- The connected `3`-regular graph on `8` vertices with triangles `{0,1,2}`, `{4,5,6}` and
cross-edges `(0,4),(1,3),(6,3),(2,7),(5,7),(3,7)`. -/
@[expose] def regular3Graph8 : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.val v.val
    let b := max u.val v.val
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 7) ∨
      (a = 3 ∧ (b = 6 ∨ b = 7)) ∨ (a = 4 ∧ (b = 5 ∨ b = 6)) ∨ (a = 5 ∧ (b = 6 ∨ b = 7))
  symm.symm _ _ h := by simpa only [Nat.min_comm, Nat.max_comm] using h
  loopless := ⟨fun _ h ↦ by dsimp at h; omega⟩

/-- Definitional unfolding of adjacency in `regular3Graph8`. -/
theorem regular3Graph8_def :
    regular3Graph8.Adj = fun u v ↦
      let a := min u.val v.val
      let b := max u.val v.val
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 7) ∨
        (a = 3 ∧ (b = 6 ∨ b = 7)) ∨ (a = 4 ∧ (b = 5 ∨ b = 6)) ∨ (a = 5 ∧ (b = 6 ∨ b = 7)) := rfl

/-- Adjacency characterization in `regular3Graph8`. -/
@[simp, grind =]
theorem regular3Graph8_adj (u v : Fin 8) :
    regular3Graph8.Adj u v ↔
      let a := min u.val v.val
      let b := max u.val v.val
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 7) ∨
        (a = 3 ∧ (b = 6 ∨ b = 7)) ∨ (a = 4 ∧ (b = 5 ∨ b = 6)) ∨ (a = 5 ∧ (b = 6 ∨ b = 7)) :=
  Iff.rfl

/-- Decidable adjacency for `regular3Graph8`. -/
scoped instance instDecidableRelRegular3Graph8Adj : DecidableRel regular3Graph8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    let a := min u.val v.val
    let b := max u.val v.val
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 7) ∨
      (a = 3 ∧ (b = 6 ∨ b = 7)) ∨ (a = 4 ∧ (b = 5 ∨ b = 6)) ∨ (a = 5 ∧ (b = 6 ∨ b = 7))))

/-- `regular3Graph8` is connected. -/
theorem connected_regular3Graph8 : regular3Graph8.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
  have e : ∀ a b : Fin 8, regular3Graph8.Adj a b → regular3Graph8.Reachable a b :=
    fun _ _ h ↦ h.reachable
  have r01 := e 0 1 (by decide)
  have r03 := r01.trans (e 1 3 (by decide)); have r06 := r03.trans (e 3 6 (by decide))
  have r04 := r06.trans (e 6 4 (by decide)); have r05 := r04.trans (e 4 5 (by decide))
  have r07 := r05.trans (e 5 7 (by decide)); have r02 := r07.trans (e 7 2 (by decide))
  fin_cases v <;> [exact .refl 0; exact r01; exact r02; exact r03;
    exact r04; exact r05; exact r06; exact r07]

/-- `regular3Graph8` is `3`-regular. -/
theorem isRegularOfDegree_regular3Graph8 : regular3Graph8.IsRegularOfDegree 3 := fun v ↦ by
  fin_cases v <;> decide

private def regular3Adj (i j : Fin 8) : Bool :=
  let a := min i.val j.val; let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 4)) || (a == 1 && (b == 2 || b == 3)) ||
    (a == 2 && b == 7) || (a == 3 && (b == 6 || b == 7)) || (a == 4 && (b == 5 || b == 6)) ||
    (a == 5 && (b == 6 || b == 7))

/-- The degree set of `tokenGraph regular3Graph8 3` is `{3, 5, 7, 9}`. -/
theorem tokenDegreeSet_regular3Graph8_three : tokenDegreeSet regular3Graph8 3 = {3, 5, 7, 9} :=
  tokenDegreeSet_eq_of_adj8 _ regular3Adj (by decide) isRegularOfDegree_regular3Graph8 _
    (by decide) (by decide)

/-- The degree set of `tokenGraph regular3Graph8 4` is `{4, 6, 8, 10}`. -/
theorem tokenDegreeSet_regular3Graph8_four : tokenDegreeSet regular3Graph8 4 = {4, 6, 8, 10} :=
  tokenDegreeSet_eq_of_adj8 _ regular3Adj (by decide) isRegularOfDegree_regular3Graph8 _
    (by decide) (by decide)

/-- Degree sets of `tokenGraph regular3Graph8 3` and `tokenGraph regular3Graph8 4` are disjoint. -/
theorem disjoint_tokenDegreeSet_regular3Graph8 :
    Disjoint (tokenDegreeSet regular3Graph8 3) (tokenDegreeSet regular3Graph8 4) := by
  rw [tokenDegreeSet_regular3Graph8_three, tokenDegreeSet_regular3Graph8_four]; decide

end DegreeSetsAndExamples

/-! ### 4. Densest Subgraphs, Level-Set Symmetries, and Complement Duality -/

section SymmetriesAndInducedSubgraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement of a densest `k`-vertex induced subgraph is densest on `Fintype.card V - k`. -/
theorem card_edgeFinset_induce_compl_eq_maxInducedEdges (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V)
    {s : {s : Finset V // s.card = k}}
    (hmax : (L.induce (s.1 : Set V)).edgeFinset.card = maxInducedEdges L k) :
    (L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card =
      maxInducedEdges L (Fintype.card V - k) := by
  let e := tokenGraphSymmIso L hk
  have hc : (L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card =
      (L.induce ((e s).1 : Set V)).edgeFinset.card :=
    card_edgeFinset_induce_congr L (tokenGraphSymmIso_apply_val L hk s).symm
  rw [hc]; refine le_antisymm (le_maxInducedEdges L (e s)) ?_; rw [maxInducedEdges_le_iff]; intro t
  have h1 := degree_tokenGraph_eq_of_isRegularOfDegree L hreg (e s)
  have h2 := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s
  have h3 := degree_tokenGraph_eq_of_isRegularOfDegree L hreg (e.symm t)
  have h4 := degree_tokenGraph_eq_of_isRegularOfDegree L hreg t
  have hle_t := two_mul_card_edgeFinset_induce_le L hreg t
  have hle_es := two_mul_card_edgeFinset_induce_le L hreg (e s)
  have hdeg_le : (tokenGraph L (Fintype.card V - k)).degree (e s) ≤
      (tokenGraph L (Fintype.card V - k)).degree t := by
    rw [e.degree_eq s, ← e.symm.degree_eq t, h2, h3, hmax]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (le_maxInducedEdges L (e.symm t))) (k * d)
  rw [h1, h4] at hdeg_le; omega

/-- A densest `k`-vertex induced subgraph `s` minimizes the cut-bipartite edge count. -/
theorem card_edgeFinset_cutBipartiteGraph_le_of_eq_maxInducedEdges (L : SimpleGraph V)
    [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    {s : {s : Finset V // s.card = k}}
    (hmax : (L.induce (s.1 : Set V)).edgeFinset.card = maxInducedEdges L k) :
    ∀ t : {t : Finset V // t.card = k},
      (cutBipartiteGraph L s.1).edgeFinset.card ≤ (cutBipartiteGraph L t.1).edgeFinset.card := by
  intro t; rw [card_edgeFinset_cutBipartiteGraph, card_edgeFinset_cutBipartiteGraph,
    degree_tokenGraph_eq_of_isRegularOfDegree L hreg s,
    degree_tokenGraph_eq_of_isRegularOfDegree L hreg t, hmax]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (le_maxInducedEdges L t)) (k * d)

/-- Divisibility and upper bounds for any attained degree `l ∈ tokenDegreeSet L k`. -/
theorem two_dvd_sub_of_mem_tokenDegreeSet (L : SimpleGraph V) [DecidableRel L.Adj] {d k l : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V) (hl : l ∈ tokenDegreeSet L k) :
    l ≤ k * d ∧ 2 ∣ k * d - l ∧
      l ≤ (Fintype.card V - k) * d ∧ 2 ∣ (Fintype.card V - k) * d - l := by
  obtain ⟨s, rfl⟩ := (mem_tokenDegreeSet L k l).mp hl
  have h1 := degree_tokenGraph_add_two_mul_card_induce_edges L s
  let e := tokenGraphSymmIso L hk
  have h2 := degree_tokenGraph_add_two_mul_card_induce_edges L (e s)
  simp only [hreg.degree_eq, Finset.sum_const, s.2, (e s).2, smul_eq_mul] at h1 h2
  rw [e.degree_eq s] at h2
  refine ⟨by omega, ⟨(L.induce (s.1 : Set V)).edgeFinset.card, by omega⟩,
    by omega, ⟨(L.induce ((e s).1 : Set V)).edgeFinset.card, by omega⟩⟩

/-- For `d`-regular `L` and `l ∈ tokenDegreeSet L k`, `(tokenDegreeLevel L k l).card` equals
`(inducedSubgraphsWithEdges L k ((k * d - l) / 2)).card`. -/
theorem card_tokenDegreeLevel_eq_card_inducedSubgraphsWithEdges (L : SimpleGraph V)
    [DecidableRel L.Adj] {d k l : ℕ} (hreg : L.IsRegularOfDegree d)
    (hl : l ∈ tokenDegreeSet L k) :
    (tokenDegreeLevel L k l).card = (inducedSubgraphsWithEdges L k ((k * d - l) / 2)).card := by
  obtain ⟨s₀, hs₀⟩ := (mem_tokenDegreeSet L k l).mp hl
  have hs₀_eq := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s₀
  have hs₀_le := two_mul_card_edgeFinset_induce_le L hreg s₀
  congr 1; ext s; rw [mem_tokenDegreeLevel, mem_inducedSubgraphsWithEdges,
    degree_tokenGraph_eq_of_isRegularOfDegree L hreg s]
  have hs_le := two_mul_card_edgeFinset_induce_le L hreg s; omega

/-- Symmetry between numbers of `k`-vertex and `(n - k)`-vertex induced subgraphs at degree `l`. -/
theorem card_inducedSubgraphsWithEdges_eq_compl (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k l : ℕ} (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V)
    (hl : l ∈ tokenDegreeSet L k) :
    (inducedSubgraphsWithEdges L k ((k * d - l) / 2)).card =
      (inducedSubgraphsWithEdges L (Fintype.card V - k)
        (((Fintype.card V - k) * d - l) / 2)).card := by
  have hl' : l ∈ tokenDegreeSet L (Fintype.card V - k) := by rwa [tokenDegreeSet_symm L hk]
  rw [← card_tokenDegreeLevel_eq_card_inducedSubgraphsWithEdges L hreg hl,
    ← card_tokenDegreeLevel_eq_card_inducedSubgraphsWithEdges L hreg hl']
  let e := tokenGraphSymmIso L hk
  refine Finset.card_bij (fun s _ ↦ e s) (fun s hs ↦ by
    rw [mem_tokenDegreeLevel] at hs ⊢; rw [e.degree_eq s, hs]) (fun _ _ _ _ h ↦ e.injective h)
    (fun t ht ↦ ⟨e.symm t, (mem_tokenDegreeLevel L l _).mpr
      (by rw [e.symm.degree_eq t, (mem_tokenDegreeLevel L l t).mp ht]), e.apply_symm_apply t⟩)

/-- Integer edge-count difference between `s.1` and `s.1ᶜ` in a `d`-regular graph `L`. -/
theorem two_mul_card_edgeFinset_induce_compl_sub (L : SimpleGraph V) [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V)
    (s : {s : Finset V // s.card = k}) :
    2 * (((L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card : ℤ) -
        (L.induce (s.1 : Set V)).edgeFinset.card) =
      (d : ℤ) * ((Fintype.card V : ℤ) - 2 * k) := by
  let e := tokenGraphSymmIso L hk; have hdeg := e.degree_eq s
  have h1 := degree_tokenGraph_add_two_mul_card_induce_edges L s
  have h2 := degree_tokenGraph_add_two_mul_card_induce_edges L (e s)
  simp only [hreg.degree_eq, Finset.sum_const, s.2, (e s).2, smul_eq_mul] at h1 h2
  rw [card_edgeFinset_induce_congr L (tokenGraphSymmIso_apply_val L hk s)] at h2
  have hz : ((k * d + 2 * (L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card : ℕ) : ℤ) =
      (((Fintype.card V - k) * d + 2 * (L.induce (s.1 : Set V)).edgeFinset.card : ℕ) : ℤ) :=
    congrArg Nat.cast (by omega)
  push_cast [Nat.cast_sub hk] at hz; linarith

/-- Average degree of `L.induce ((s.1ᶜ : Finset V) : Set V)` expressed via `s.1`. -/
theorem graphAvgDegree_induce_compl (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (s : {s : Finset V // s.card = k}) :
    graphAvgDegree (L.induce ((s.1ᶜ : Finset V) : Set V)) =
      ((d : ℚ) * ((Fintype.card V : ℚ) - 2 * k) +
          (k : ℚ) * graphAvgDegree (L.induce (s.1 : Set V))) /
        ((Fintype.card V : ℚ) - k) := by
  have hk_le : k ≤ Fintype.card V := by omega
  have hcs : Fintype.card ↥(s.1 : Set V) = k := by simp [s.2]
  have hcsc : Fintype.card ↥((s.1ᶜ : Finset V) : Set V) = Fintype.card V - k := by
    rw [Fintype.card_of_finset' s.1ᶜ (fun _ ↦ by simp), Finset.card_compl, s.2]
  have : Nonempty ↥(s.1 : Set V) := Fintype.card_pos_iff.mp (by rw [hcs]; omega)
  have : Nonempty ↥((s.1ᶜ : Finset V) : Set V) := Fintype.card_pos_iff.mp (by rw [hcsc]; omega)
  have hs := mul_graphAvgDegree (L.induce (s.1 : Set V)); rw [hcs] at hs
  have hsc := mul_graphAvgDegree (L.induce ((s.1ᶜ : Finset V) : Set V))
  rw [hcsc, Nat.cast_sub hk_le] at hsc
  have hdiff : 2 * (((L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card : ℚ) -
      (L.induce (s.1 : Set V)).edgeFinset.card) = (d : ℚ) * ((Fintype.card V : ℚ) - 2 * k) := by
    exact_mod_cast two_mul_card_edgeFinset_induce_compl_sub L hreg hk_le s
  have hne : (Fintype.card V : ℚ) - k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ k))
  apply eq_div_of_mul_eq hne; rw [mul_comm, hsc, hs]; linarith

/-- Absolute difference between the induced edge counts on `s.1` and `s.1ᶜ` in `L`. -/
theorem abs_card_edgeFinset_induce_sub_compl (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk : k ≤ Fintype.card V) (s : {s : Finset V // s.card = k}) :
    |((L.induce (s.1 : Set V)).edgeFinset.card : ℚ) -
        (L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card| =
      |((d : ℚ) * ((Fintype.card V : ℚ) - 2 * k)) / 2| := by
  have hdiff : 2 * (((L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card : ℚ) -
      (L.induce (s.1 : Set V)).edgeFinset.card) = (d : ℚ) * ((Fintype.card V : ℚ) - 2 * k) := by
    exact_mod_cast two_mul_card_edgeFinset_induce_compl_sub L hreg hk s
  rw [show ((L.induce (s.1 : Set V)).edgeFinset.card : ℚ) -
      (L.induce ((s.1ᶜ : Finset V) : Set V)).edgeFinset.card =
      -((d : ℚ) * ((Fintype.card V : ℚ) - 2 * k)) / 2 by linarith, neg_div, abs_neg]

omit [Fintype V] in
/-- Induced edge counts of `L` and `Lᶜ` inside `s.1` sum to `k.choose 2`. -/
theorem card_edgeFinset_induce_add_compl (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) :
    (L.induce (s.1 : Set V)).edgeFinset.card +
        (Lᶜ.induce (s.1 : Set V)).edgeFinset.card = k.choose 2 := by
  classical
  have hc : Lᶜ.induce (s.1 : Set V) = (L.induce (s.1 : Set V))ᶜ := by
    ext x y; simp only [induce_adj, compl_adj]
    exact ⟨fun ⟨h, hn⟩ ↦ ⟨fun e ↦ h (congrArg Subtype.val e), hn⟩,
      fun ⟨h, hn⟩ ↦ ⟨fun e ↦ h (Subtype.ext e), hn⟩⟩
  rw [card_edgeFinset_congr hc]
  have hd : Disjoint (L.induce (s.1 : Set V)).edgeFinset (L.induce (s.1 : Set V))ᶜ.edgeFinset := by
    rw [disjoint_edgeFinset]; exact disjoint_compl_right
  have hu : (L.induce (s.1 : Set V)).edgeFinset ∪ (L.induce (s.1 : Set V))ᶜ.edgeFinset =
      (⊤ : SimpleGraph ↥(s.1 : Set V)).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      refine ⟨fun h ↦ h.elim (L.induce (s.1 : Set V)).ne_of_adj And.left, fun hne ↦ ?_⟩
      by_cases hadj : (L.induce (s.1 : Set V)).Adj x y
      · exact Or.inl hadj
      · exact Or.inr ⟨hne, hadj⟩
  rw [← Finset.card_union_of_disjoint hd, hu, card_edgeFinset_top_eq_card_choose_two]; simp [s.2]

/-- A least-dense `k`-vertex induced subgraph of `L` is densest in `Lᶜ`. -/
theorem card_edgeFinset_induce_compl_eq_maxInducedEdges_compl (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} {s : {s : Finset V // s.card = k}}
    (hmin : (L.induce (s.1 : Set V)).edgeFinset.card = minInducedEdges L k) :
    (Lᶜ.induce (s.1 : Set V)).edgeFinset.card = maxInducedEdges Lᶜ k := by
  refine le_antisymm (le_maxInducedEdges Lᶜ s) ?_; rw [maxInducedEdges_le_iff]; intro t
  have hs := card_edgeFinset_induce_add_compl L s; have ht := card_edgeFinset_induce_add_compl L t
  have hle := minInducedEdges_le L t; omega

end SymmetriesAndInducedSubgraphs

end Papers.arxiv_2210_11985
