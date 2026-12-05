module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tournament Basics, Score Vectors, SCC Decomposition, and Arc Reversal (`arXiv:2210.12371v1`)

Foundational combinatorial and matrix lemmas for Matt Burnham, *Structure of singular and
nonsingular tournament matrices* (`arXiv:2210.12371v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `isTournamentMatrix_iff_exists_isTournament`, `isTournamentMatrix_adjMatrix`,
  `matrixToDigraph_adjMatrix`, `det_adjMatrix_map_eq_zero_iff`, `iso_threeCycleCount_eq`,
  `threeCycleCount_reverse`, `threeCycleCount_le_choose_three`,
  `threeCycleCount_add_sum_choose_two`, `threeCycleCount_eq_choose_sub_sum`,
  `threeCycleCount_eq_choose_sub_sum_sorted`, `threeCycleCount_matrix_score`: matrix–tournament
  equivalence, determinant invariance, `3`-cycle invariance, and Score Vector Formula for
  `3`-cycles (`main.tex`, lines 103–111).
- `sortedOutDegreeSeq_of_isTrans`, `isRegularTournament_odd_card`,
  `isRegularTournament_outDegree_eq`, `isRegularTournament_sortedOutDegreeSeq`,
  `isAlmostRegularTournament_even_card`, `isAlmostRegularTournament_iff_outDegree_mem`,
  `isAlmostRegularTournament_sortedOutDegreeSeq`,
  `isAlmostRegularTournament_iff_max_outDegree_diff_eq_one`, `iso_isRegularTournament_iff`,
  `iso_isAlmostRegularTournament_iff`, `iso_isUpsetTournament_iff`: sorted score vectors and
  full equivalence between `IsAlmostRegularTournament` and maximum outdegree difference `1`
  (`main.tex`, lines 113–119).
- `threeCycleCount_eq_sum_scc`, `threeCycleCount_delete_order_one_scc`,
  `threeCycleCount_subset_le`: SCC additivity, singleton-SCC invariance, and vertex-deletion
  monotonicity of `C₃` (`main.tex`, lines 115–118).
- `threeCycleCount_reverseArc_sub`: arc-reversal `3`-cycle difference lemma
  `C₃(T₂) - C₃(T₁) = sᵢ - sⱼ - 1` (`main.tex`, lines 241–243).
- `bddAbove_tournamentThreeCycleCount`, `nonempty_tournamentThreeCycleCount`,
  `threeCycleCount_le_maxTournamentThreeCycleCount`, `bddAbove_singularThreeCycleCount`,
  `nonempty_singularThreeCycleCount`, `threeCycleCount_le_maxSingularThreeCycleCount`:
  boundedness, nonemptiness, and `sSup` bounds for `maxTournamentThreeCycleCount` and
  `maxSingularThreeCycleCount` (`main.tex`, Section 2).

## Source correspondence

- `main.tex`:
  - Section 1 (lines 103–119): tournament matrices, Score Vector Formula for `3`-Cycles,
    transitive/regular/almost-regular score vectors, and SCC decomposition.
  - Section 2 (lines 185–243): extremal `sSup` bounds and arc-reversal `3`-cycle difference
    lemma.

## Formalization notes

None. See `Papers/arxiv_2210_12371/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Canonical Recalls and the Score Vector Formula for `3`-Cycles -/

/-- Equivalence between tournament matrices over a ring with `2 ≠ 0` and adjacency matrices of
tournaments. -/
theorem isTournamentMatrix_iff_exists_isTournament {V R : Type*} [DecidableEq V] [Ring R]
    (h2 : (2 : R) ≠ 0) {M : Matrix V V R} :
    IsTournamentMatrix M ↔ ∃ D : Digraph V, D.IsTournament ∧ M = D.adjMatrix R :=
  Matrix.isTournamentMatrix_iff_exists_isTournament h2

/-- The adjacency matrix of any tournament is a tournament matrix. -/
theorem isTournamentMatrix_adjMatrix {V R : Type*} [DecidableEq V] [Ring R]
    {D : Digraph V} (hD : D.IsTournament) :
    IsTournamentMatrix (D.adjMatrix R) :=
  hD.isTournamentMatrix_adjMatrix

/-- Recovering a digraph from its adjacency matrix over any nontrivial ring. -/
theorem matrixToDigraph_adjMatrix {V R : Type*} [Ring R] [Nontrivial R] (D : Digraph V) :
    matrixToDigraph (D.adjMatrix R) = D :=
  Matrix.toDigraph_adjMatrix D

/-- Over any characteristic-`0` commutative ring `R`, `D.adjMatrix R` is singular iff
`D.adjMatrix ℤ` is singular. -/
theorem det_adjMatrix_map_eq_zero_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CharZero R] (D : Digraph V) :
    (D.adjMatrix R).det = 0 ↔ (D.adjMatrix ℤ).det = 0 :=
  Digraph.det_adjMatrix_map_eq_zero_iff D

/-- Digraph isomorphisms preserve `threeCycleCount`. -/
theorem iso_threeCycleCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    threeCycleCount D = threeCycleCount E :=
  φ.cyclicTriangleCount_eq.symm

/-- Reversing all arcs preserves `threeCycleCount`. -/
theorem threeCycleCount_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    threeCycleCount D.reverse = threeCycleCount D :=
  Digraph.cyclicTriangleCount_reverse D

/-- A finite digraph on `n` vertices has at most `choose n 3` directed `3`-cycles. -/
theorem threeCycleCount_le_choose_three {V : Type*} [Fintype V] (D : Digraph V) :
    threeCycleCount D ≤ (Fintype.card V).choose 3 := by
  change D.cyclicTriangleCount ≤ _
  rw [Digraph.cyclicTriangleCount_def]
  calc D.cyclicTriangleFinset.card
      ≤ (Finset.powersetCard 3 (Finset.univ : Finset V)).card :=
        Finset.card_le_card fun C hC ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ C, Digraph.card_eq_three_of_mem_cyclicTriangleFinset hC⟩
    _ = (Fintype.card V).choose 3 := by simp

/-- Additive Score Vector Formula for `3`-Cycles in a finite tournament:
`C₃(D) + ∑ v, choose (outDegree v) 2 = choose n 3`. -/
theorem threeCycleCount_add_sum_choose_two {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    threeCycleCount D + ∑ v : V, (D.outDegree v).choose 2 = (Fintype.card V).choose 3 :=
  hD.cyclicTriangleCount_add_sum_outDegree_choose_two

/-- Score Vector Formula for `3`-Cycles in a finite tournament:
`C₃(D) = choose n 3 - ∑ v, choose (outDegree v) 2`. -/
theorem threeCycleCount_eq_choose_sub_sum {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    threeCycleCount D = (Fintype.card V).choose 3 - ∑ v : V, (D.outDegree v).choose 2 :=
  hD.cyclicTriangleCount_eq

/-- Score Vector Formula for `3`-Cycles written with the nondecreasing score vector
`D.sortedOutDegreeSeq`. -/
theorem threeCycleCount_eq_choose_sub_sum_sorted {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    threeCycleCount D =
      (Fintype.card V).choose 3 -
        ∑ i : Fin (Fintype.card V), (D.sortedOutDegreeSeq i).choose 2 := by
  let e := (Fintype.equivFin V).symm
  let σ := Tuple.sort (D.outDegree ∘ e)
  have hsum : (∑ i : Fin (Fintype.card V), (D.sortedOutDegreeSeq i).choose 2) =
      ∑ v : V, (D.outDegree v).choose 2 := by
    rw [D.sortedOutDegreeSeq_eq_comp_sort (Fintype.equivFin V)]
    calc ∑ i : Fin (Fintype.card V), (((D.outDegree ∘ e) ∘ σ) i).choose 2
        = ∑ i : Fin (Fintype.card V), (D.outDegree (e i)).choose 2 :=
          Equiv.sum_comp σ (fun i ↦ (D.outDegree (e i)).choose 2)
      _ = ∑ v : V, (D.outDegree v).choose 2 :=
          Equiv.sum_comp e (fun v ↦ (D.outDegree v).choose 2)
  rw [hsum, threeCycleCount_eq_choose_sub_sum hD]

/-- Score Vector Formula for `3`-Cycles on a tournament matrix `M` over a characteristic-`0` field
`K`: `C₃(M) = choose n 3 - ∑ i, sᵢ (sᵢ - 1) / 2` where `sᵢ = ∑ j, M i j`. -/
theorem threeCycleCount_matrix_score {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [CharZero K] {M : Matrix V V K} (hM : IsTournamentMatrix M) :
    (threeCycleCount (matrixToDigraph M) : K) =
      ((Fintype.card V).choose 3 : K) -
        ∑ i : V, (∑ j : V, M i j) * ((∑ j : V, M i j) - 1) / 2 := by
  simpa [Matrix.mulVec, dotProduct] using hM.cyclicTriangleCount_eq_mulVec_one

/-! ### 2. Score Vectors and Equivalences for Transitive, Regular, and Almost Regular Tournaments -/

private lemma ofLinearOrder_fin_outDegree {n : ℕ} (v : Fin n) :
    (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).outDegree v = n - 1 - v.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_fin (n - 1 - v.1)]
  symm
  refine Finset.card_bij (fun (k : Fin _) _ ↦ (⟨v.1 + 1 + k.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega)) fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.ofLinearOrder_adj,
    Fin.lt_def] at hj
  exact ⟨⟨j.1 - v.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Every transitive tournament of order `n` has ordered score vector `(0, 1, ..., n - 1)`. -/
theorem sortedOutDegreeSeq_of_isTrans {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (htrans : IsTrans V D.Adj) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i = i.1 := by
  classical
  let l : LinearOrder V := hD.toLinearOrder htrans
  let e : V ≃o Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V l _ _ rfl).symm
  have he : ∀ u v : V, D.Adj u v ↔ e u < e v := fun u v ↦ by
    rw [← hD.toLinearOrder_lt htrans u v]
    exact (@OrderIso.lt_iff_lt V (Fin (Fintype.card V)) l.toPreorder inferInstance e u v).symm
  have hDeq : D = (Digraph.ofLinearOrder
      (inferInstance : LinearOrder (Fin (Fintype.card V)))).mapEquiv e.toEquiv.symm := by
    ext a b
    simp only [Digraph.mapEquiv_adj, Digraph.ofLinearOrder_adj, Equiv.symm_symm]
    exact he a b
  have hout : ∀ v : V, D.outDegree v = Fintype.card V - 1 - (e v).1 := fun v ↦ by
    simpa [Digraph.isoMapEquiv_apply, ← hDeq, ofLinearOrder_fin_outDegree] using
      ((Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V)))).isoMapEquiv
        e.toEquiv.symm).outDegree_eq (e v)
  let rev : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
    ⟨fun j ↦ ⟨Fintype.card V - 1 - j.1, by omega⟩,
     fun j ↦ ⟨Fintype.card V - 1 - j.1, by omega⟩,
     fun j ↦ Fin.ext (by dsimp; omega), fun j ↦ Fin.ext (by dsimp; omega)⟩
  let f : Fin (Fintype.card V) → ℕ := fun j ↦ j.1
  have hf_mono : Monotone f := fun a b hab ↦ hab
  have hcnt : ∀ k : ℕ, (Finset.univ.filter fun v : V ↦ D.outDegree v < k).card =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ f j < k).card :=
    fun k ↦ Finset.card_equiv (e.toEquiv.trans rev) fun v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, hout, f, rev,
        Equiv.coe_fn_mk]
      rfl
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, Digraph.sortedOutDegreeSeq_lt_iff, hcnt,
      Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono]
    exact Nat.lt_succ_self _
  · rw [Digraph.le_sortedOutDegreeSeq_iff, hcnt, ← not_lt,
      Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono]
    exact Nat.lt_irrefl _

/-- Every nonempty regular tournament has odd order. -/
theorem isRegularTournament_odd_card {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (h : IsRegularTournament D) : Odd (Fintype.card V) :=
  h.odd_card

/-- In a regular tournament of order `n`, every vertex has outdegree `(n - 1) / 2`. -/
theorem isRegularTournament_outDegree_eq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsRegularTournament D) (v : V) : D.outDegree v = (Fintype.card V - 1) / 2 := by
  have _ : Nonempty V := ⟨v⟩
  obtain ⟨n, hcard, hdeg⟩ := h.exists_card_eq_two_mul_add_one
  rw [(hdeg v).2, hcard]
  omega

/-- Every regular tournament of order `n` has constant score vector
`((n - 1) / 2, ..., (n - 1) / 2)`. -/
theorem isRegularTournament_sortedOutDegreeSeq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsRegularTournament D) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i = (Fintype.card V - 1) / 2 := by
  rw [D.sortedOutDegreeSeq_def]
  exact isRegularTournament_outDegree_eq h _

/-- Every almost regular tournament has even order. -/
theorem isAlmostRegularTournament_even_card {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsAlmostRegularTournament D) : Even (Fintype.card V) :=
  h.even_card

/-- A tournament on a nonempty finite vertex type is almost regular iff it has even order `n` and
every vertex has outdegree `n / 2 - 1` or `n / 2`. -/
theorem isAlmostRegularTournament_iff_outDegree_mem {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} :
    IsAlmostRegularTournament D ↔
      D.IsTournament ∧ Even (Fintype.card V) ∧
        ∀ v : V, D.outDegree v = Fintype.card V / 2 - 1 ∨
          D.outDegree v = Fintype.card V / 2 := by
  constructor
  · intro halm
    obtain ⟨n, _, hcard, hdeg, _⟩ := halm.exists_card_eq_two_mul_and_degree_count
    refine ⟨halm.isTournament, halm.even_card, fun v ↦ ?_⟩
    have hhalf : Fintype.card V / 2 = n := by omega
    rw [hhalf]
    exact (hdeg v).imp (fun h ↦ h.2) (fun h ↦ h.2)
  · rintro ⟨hT, ⟨n, hn⟩, hmem⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hcard : Fintype.card V = 2 * n := by omega
    have hhalf : Fintype.card V / 2 = n := by omega
    refine Digraph.isAlmostRegularTournament_iff.mpr ⟨hT, le_antisymm ?_ ?_⟩
    · rw [Digraph.irregularity_le_iff]
      intro v
      have hsum := hT.outDegree_add_inDegree v
      have hv := hmem v; rw [hhalf] at hv
      rcases hv with hlo | hhi <;> omega
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      have hle := D.natAbs_outDegree_sub_inDegree_le_irregularity v₀
      have hsum := hT.outDegree_add_inDegree v₀
      have hv := hmem v₀; rw [hhalf] at hv
      rcases hv with hlo | hhi <;> omega

/-- Every almost regular tournament of even order `n` has ordered score vector
`(n / 2 - 1, ..., n / 2 - 1, n / 2, ..., n / 2)` with `n / 2` entries of each value. -/
theorem isAlmostRegularTournament_sortedOutDegreeSeq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsAlmostRegularTournament D) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i =
      if i.1 < Fintype.card V / 2 then Fintype.card V / 2 - 1 else Fintype.card V / 2 := by
  classical
  obtain ⟨n, hn1, hcard, hdeg, _, hcnt_out⟩ := h.exists_card_eq_two_mul_and_degree_count
  have hhalf : Fintype.card V / 2 = n := by omega
  rw [hhalf]
  have hlt_lo : (Finset.univ.filter fun v : V ↦ D.outDegree v < n - 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; rcases hdeg v with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
  have hlt_hi : (Finset.univ.filter fun v : V ↦ D.outDegree v < n + 1).card = 2 * n := by
    have hall : (Finset.univ.filter fun v : V ↦ D.outDegree v < n + 1) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hdeg v with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
    rw [hall, Finset.card_univ, hcard]
  have hcard_eq_n : (Finset.univ.filter fun v : V ↦ D.outDegree v = n).card = n := by
    calc (Finset.univ.filter fun v : V ↦ D.outDegree v = n).card
        = ({v : V | D.outDegree v = n} : Set V).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      _ = n := hcnt_out
  have hlt_n : (Finset.univ.filter fun v : V ↦ D.outDegree v < n).card = n := by
    have hcompl : (Finset.univ.filter fun v : V ↦ D.outDegree v < n) =
        (Finset.univ.filter fun v : V ↦ D.outDegree v = n)ᶜ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rcases hdeg v with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
    rw [hcompl, Finset.card_compl, hcard, hcard_eq_n]; omega
  have hge_lo : n - 1 ≤ D.sortedOutDegreeSeq i := by
    rw [Digraph.le_sortedOutDegreeSeq_iff, hlt_lo]; omega
  have hlt_succ : D.sortedOutDegreeSeq i < n + 1 := by
    rw [Digraph.sortedOutDegreeSeq_lt_iff, hlt_hi]; omega
  split_ifs with hi
  · have hlt : D.sortedOutDegreeSeq i < n := by
      rw [Digraph.sortedOutDegreeSeq_lt_iff, hlt_n]; exact hi
    omega
  · have hge : n ≤ D.sortedOutDegreeSeq i := by
      rw [Digraph.le_sortedOutDegreeSeq_iff, hlt_n]; omega
    omega

/-- Equivalence between `IsAlmostRegularTournament` and being a tournament whose maximum
difference in outdegrees between vertices is `1`. -/
theorem isAlmostRegularTournament_iff_max_outDegree_diff_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} :
    IsAlmostRegularTournament D ↔
      D.IsTournament ∧
        (∀ u v : V, Int.natAbs ((D.outDegree u : ℤ) - D.outDegree v) ≤ 1) ∧
        (∃ u v : V, Int.natAbs ((D.outDegree u : ℤ) - D.outDegree v) = 1) := by
  classical
  constructor
  · intro halm
    obtain ⟨n, hn1, _, hdeg, hcnt_in, hcnt_out⟩ := halm.exists_card_eq_two_mul_and_degree_count
    refine ⟨halm.isTournament, fun u v ↦ ?_, ?_⟩
    · rcases hdeg u with ⟨_, hu⟩ | ⟨_, hu⟩ <;> rcases hdeg v with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
    · have hne_lo : ({v : V | D.inDegree v = n} : Set V).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), hcnt_in]; omega
      have hne_hi : ({v : V | D.outDegree v = n} : Set V).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), hcnt_out]; omega
      obtain ⟨u, hu⟩ := hne_lo; obtain ⟨v, hv⟩ := hne_hi
      have hu_out : D.outDegree u = n - 1 := by
        rcases hdeg u with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd (Set.mem_ofPred.mp hu) (by omega)
      have hv_out : D.outDegree v = n := hv
      exact ⟨u, v, by rw [hu_out, hv_out]; omega⟩
  · rintro ⟨hT, hle, u₀, v₀, heq1⟩
    have _ : Nonempty V := ⟨u₀⟩
    obtain ⟨x, y, a, hx, hy⟩ : ∃ x y : V, ∃ a : ℕ, D.outDegree x = a ∧ D.outDegree y = a + 1 := by
      rcases le_total (D.outDegree u₀) (D.outDegree v₀) with h | h
      · exact ⟨u₀, v₀, D.outDegree u₀, rfl, by omega⟩
      · exact ⟨v₀, u₀, D.outDegree v₀, rfl, by omega⟩
    have hmem : ∀ w : V, D.outDegree w = a ∨ D.outDegree w = a + 1 := fun w ↦ by
      have h1 := hle w x; have h2 := hle w y; rw [hx] at h1; rw [hy] at h2; omega
    let S : Finset V := Finset.univ.filter fun w : V ↦ D.outDegree w = a + 1
    let N : ℕ := Fintype.card V
    let k : ℕ := S.card
    have hx_not : x ∉ S := by simp [S, hx]
    have hy_mem : y ∈ S := by simp [S, hy]
    have hk_pos : 1 ≤ k := Finset.one_le_card.mpr ⟨y, hy_mem⟩
    have hk_lt : k < N := Finset.card_lt_card
      (Finset.ssubset_univ_iff.mpr fun h ↦ hx_not (h ▸ Finset.mem_univ x))
    have hsum : ∑ w : V, D.outDegree w = N * a + k := by
      rw [← Finset.sum_add_sum_compl S (fun w ↦ D.outDegree w)]
      have hS : ∑ w ∈ S, D.outDegree w = k * (a + 1) := by
        rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2,
          Finset.sum_const, smul_eq_mul]
      have hSc : ∑ w ∈ Sᶜ, D.outDegree w = (N - k) * a := by
        rw [Finset.sum_congr rfl fun w hw ↦ (hmem w).resolve_right (by simpa [S] using hw),
          Finset.sum_const, smul_eq_mul, Finset.card_compl]
      rw [hS, hSc]
      have hle_k : k ≤ N := le_of_lt hk_lt
      zify [hle_k]; ring
    have htot : 2 * ∑ w : V, D.outDegree w = N * (N - 1) := by
      rw [D.sum_outDegree_eq_arcCount, hT.arcCount_eq_choose_two, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have hrel : 2 * N * a + 2 * k = N * (N - 1) := by rw [hsum] at htot; linarith
    have h2a_lt : 2 * a < N - 1 := by nlinarith
    have hq : N * (N - 1 - 2 * a) = 2 * k := by
      have hle2a : 2 * a ≤ N - 1 := le_of_lt h2a_lt
      zify [hle2a, (show 1 ≤ N by omega)] at hrel ⊢; linarith
    have hq_eq : N - 1 - 2 * a = 1 := by
      by_contra hne
      have hge2 : 2 ≤ N - 1 - 2 * a := by omega
      have hmul : N * 2 ≤ N * (N - 1 - 2 * a) := Nat.mul_le_mul_left N hge2
      omega
    have hN_eq : N = 2 * k := by rw [hq_eq, mul_one] at hq; exact hq
    have ha_eq : a = k - 1 := by omega
    rw [isAlmostRegularTournament_iff_outDegree_mem]
    refine ⟨hT, ⟨k, by omega⟩, fun w ↦ ?_⟩
    have hhalf : Fintype.card V / 2 = k := by omega
    rw [hhalf]
    rcases hmem w with hw | hw <;> [left; right] <;> omega

/-- Digraph isomorphisms preserve `IsRegularTournament`. -/
theorem iso_isRegularTournament_iff {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsRegularTournament D ↔ IsRegularTournament E :=
  φ.isRegularTournament_iff.symm

/-- Digraph isomorphisms preserve `IsAlmostRegularTournament`. -/
theorem iso_isAlmostRegularTournament_iff {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsAlmostRegularTournament D ↔ IsAlmostRegularTournament E :=
  φ.isAlmostRegularTournament_iff.symm

/-- Digraph isomorphisms preserve `IsUpsetTournament`. -/
theorem iso_isUpsetTournament_iff {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsUpsetTournament D ↔ IsUpsetTournament E :=
  φ.isUpsetTournament_iff

/-! ### 3. Strongly Connected Component Decomposition of `3`-Cycles -/

private lemma isCyclicTriangle_subset_scc {V : Type*} {D : Digraph V} {C : Set V}
    (hC : D.IsCyclicTriangle C) : ∃ K : D.SCC, C ⊆ K.carrier := by
  rw [Digraph.isCyclicTriangle_iff] at hC
  obtain ⟨u, v, w, _, _, _, rfl, huv, hvw, hwu⟩ := hC
  refine ⟨D.toSCC u, ?_⟩
  have h1 : D.toSCC u = D.toSCC v :=
    le_antisymm (D.toSCC_le_of_adj huv)
      ((D.toSCC_le_of_adj hvw).trans (D.toSCC_le_of_adj hwu))
  have h2 : D.toSCC u = D.toSCC w :=
    le_antisymm ((D.toSCC_le_of_adj huv).trans (D.toSCC_le_of_adj hvw))
      (D.toSCC_le_of_adj hwu)
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact Digraph.SCC.mem_carrier_self D x
  · exact Digraph.SCC.mem_carrier.mpr h1.symm
  · exact Digraph.SCC.mem_carrier.mpr h2.symm

/-- Every `3`-cycle lies inside a single strongly connected component, so `C₃(D)` equals the sum of
`C₃` over all strongly connected components of `D`. -/
theorem threeCycleCount_eq_sum_scc {V : Type*} [Fintype V] (D : Digraph V) [Fintype D.SCC]
    [∀ K : D.SCC, Fintype K.carrier] :
    threeCycleCount D = ∑ K : D.SCC, threeCycleCount (D.induce K.carrier) := by
  classical
  let cycAll : Finset (Finset V) := Finset.univ.filter fun C ↦ D.IsCyclicTriangle (C : Set V)
  let cycK (K : D.SCC) : Finset (Finset V) :=
    Finset.univ.filter fun C ↦ (C : Set V) ⊆ K.carrier ∧ D.IsCyclicTriangle (C : Set V)
  have hbi : cycAll = Finset.univ.biUnion cycK := by
    ext C
    simp only [cycAll, cycK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hC ↦ let ⟨K, hCK⟩ := isCyclicTriangle_subset_scc hC; ⟨K, hCK, hC⟩,
      fun ⟨_, _, hC⟩ ↦ hC⟩
  have hdisj : ((Finset.univ : Finset D.SCC) : Set D.SCC).PairwiseDisjoint cycK := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC₁ hC₂
    simp only [cycK, Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
    obtain ⟨u, hu⟩ : (C : Set V).Nonempty := by
      rw [← Set.ncard_pos C.finite_toSet, hC₁.2.ncard_eq_three]; omega
    exact (Digraph.SCC.disjoint_carrier_of_ne hne).le_bot ⟨hC₁.1 hu, hC₂.1 hu⟩
  have hcardK : ∀ K : D.SCC, (cycK K).card = (D.induce K.carrier).cyclicTriangleCount := fun K ↦ by
    rw [Digraph.cyclicTriangleCount_def]
    refine Finset.card_bij (fun (C : Finset V) _ ↦ C.subtype (· ∈ K.carrier)) ?_ ?_ ?_
    · intro C hC
      simp only [cycK, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rw [Digraph.mem_cyclicTriangleFinset_iff, Digraph.isCyclicTriangle_induce_iff]
      convert hC.2 using 1
      ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, haC, haeq⟩ ↦ haeq ▸ haC, fun hxC ↦ ⟨x, hC.1 hxC, hxC, rfl⟩⟩
    · intro C₁ hC₁ C₂ hC₂ heq
      simp only [cycK, Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
      ext x; constructor
      · intro hx
        have hx' : (⟨x, hC₁.1 hx⟩ : K.carrier) ∈ C₁.subtype (· ∈ K.carrier) :=
          Finset.mem_subtype.mpr hx
        rw [heq] at hx'; exact Finset.mem_subtype.mp hx'
      · intro hx
        have hx' : (⟨x, hC₂.1 hx⟩ : K.carrier) ∈ C₂.subtype (· ∈ K.carrier) :=
          Finset.mem_subtype.mpr hx
        rw [← heq] at hx'; exact Finset.mem_subtype.mp hx'
    · intro S hS
      rw [Digraph.mem_cyclicTriangleFinset_iff] at hS
      refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, by ext x; simp⟩
      simp only [cycK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_map,
        Function.Embedding.coeFn_mk]
      exact ⟨by rintro x ⟨a, _, rfl⟩; exact a.2, Digraph.isCyclicTriangle_induce_iff.mp hS⟩
  have hcycAll : D.cyclicTriangleCount = cycAll.card := by
    rw [Digraph.cyclicTriangleCount_def]; congr 1; ext C; simp [cycAll]
  change D.cyclicTriangleCount = ∑ K : D.SCC, (D.induce K.carrier).cyclicTriangleCount
  rw [hcycAll, hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun K _ ↦ hcardK K

/-- Deleting a vertex belonging to a singleton strongly connected component preserves `C₃`. -/
theorem threeCycleCount_delete_order_one_scc {V : Type*} [Fintype V] (D : Digraph V) {K : D.SCC}
    {v : V} [Fintype {w : V | w ≠ v}] (hK : K.carrier = {v}) :
    threeCycleCount (D.induce {w : V | w ≠ v}) = threeCycleCount D := by
  change (D.induce {w : V | w ≠ v}).cyclicTriangleCount = D.cyclicTriangleCount
  rw [Digraph.cyclicTriangleCount_eq_ncard, Digraph.cyclicTriangleCount_eq_ncard]
  refine Set.ncard_congr (fun S _ ↦ Subtype.val '' S) (fun _ hS ↦
    Digraph.isCyclicTriangle_induce_iff.mp hS) (fun _ _ _ _ h ↦
    Subtype.val_injective.image_injective h) fun C hC ↦ ?_
  obtain ⟨K', hCK'⟩ := isCyclicTriangle_subset_scc hC
  have hvnot : v ∉ C := by
    intro hvC
    have hvK : v ∈ K'.carrier := hCK' hvC
    have hvK0 : v ∈ K.carrier := by rw [hK]; rfl
    rw [Digraph.SCC.mem_carrier] at hvK hvK0
    rw [hvK.symm.trans hvK0, hK] at hCK'
    have hle := Set.ncard_le_ncard hCK' (Set.finite_singleton v)
    rw [hC.ncard_eq_three, Set.ncard_singleton] at hle; omega
  have hsub : C ⊆ {w : V | w ≠ v} := fun w hw hweq ↦ hvnot (hweq ▸ hw)
  exact ⟨Subtype.val ⁻¹' C, (Digraph.isCyclicTriangle_iff_induce_preimage hsub).mp hC,
    Set.image_preimage_eq_iff.mpr (by simpa using hsub)⟩

/-- Deleting vertices cannot increase `threeCycleCount`. -/
theorem threeCycleCount_subset_le {V : Type*} [Fintype V] (D : Digraph V) (S : Set V)
    [Fintype S] :
    threeCycleCount (D.induce S) ≤ threeCycleCount D := by
  change (D.induce S).cyclicTriangleCount ≤ D.cyclicTriangleCount
  rw [Digraph.cyclicTriangleCount_eq_ncard, Digraph.cyclicTriangleCount_eq_ncard,
    ← Set.ncard_image_of_injective {S' : Set S | (D.induce S).IsCyclicTriangle S'}
      Subtype.val_injective.image_injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro C ⟨S', hS', rfl⟩
  exact Digraph.isCyclicTriangle_induce_iff.mp hS'

/-! ### 4. Arc-Reversal `3`-Cycle Difference Lemma -/

/-- Reversing an arc `u → v` in a finite tournament `D` changes `C₃` by
`outDegree u - outDegree v - 1` (stated in `ℤ` to avoid natural subtraction truncation). -/
theorem threeCycleCount_reverseArc_sub {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {u v : V} (huv : D.Adj u v) :
    (threeCycleCount (D.reverseArc u v) : ℤ) - (threeCycleCount D : ℤ) =
      (D.outDegree u : ℤ) - (D.outDegree v : ℤ) - 1 := by
  classical
  have hD' : (D.reverseArc u v).IsTournament := Digraph.isOrientationOf_reverseArc_iff.mpr hD
  have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
  have h1 : (threeCycleCount D : ℤ) + ∑ w : V, ((D.outDegree w).choose 2 : ℤ) =
      ((Fintype.card V).choose 3 : ℤ) := by exact_mod_cast threeCycleCount_add_sum_choose_two hD
  have h2 : (threeCycleCount (D.reverseArc u v) : ℤ) +
      ∑ w : V, (((D.reverseArc u v).outDegree w).choose 2 : ℤ) =
      ((Fintype.card V).choose 3 : ℤ) := by exact_mod_cast threeCycleCount_add_sum_choose_two hD'
  have hsplit : ∀ f : V → ℤ,
      ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := fun f ↦ by
    have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u), ← Finset.add_sum_erase _ f hvmem, add_assoc]
  have hrest :
      (∑ w ∈ (Finset.univ.erase u).erase v, (((D.reverseArc u v).outDegree w).choose 2 : ℤ)) =
      ∑ w ∈ (Finset.univ.erase u).erase v, ((D.outDegree w).choose 2 : ℤ) :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp only [Finset.mem_erase] at hw; rw [Digraph.outDegree_reverseArc_of_ne hw.2.1 hw.1]
  have hu : (D.reverseArc u v).outDegree u + 1 = D.outDegree u :=
    hD.isOrientationOf_top.outDegree_reverseArc_left_add_one huv
  have hv : (D.reverseArc u v).outDegree v = D.outDegree v + 1 :=
    hD.isOrientationOf_top.outDegree_reverseArc_right huv
  have hchu : ((D.outDegree u).choose 2 : ℤ) - (((D.reverseArc u v).outDegree u).choose 2 : ℤ) =
      (D.outDegree u : ℤ) - 1 := by
    rw [← hu, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
  have hchv : (((D.reverseArc u v).outDegree v).choose 2 : ℤ) - ((D.outDegree v).choose 2 : ℤ) =
      (D.outDegree v : ℤ) := by
    rw [hv, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
  rw [hsplit (fun w ↦ ((D.outDegree w).choose 2 : ℤ))] at h1
  rw [hsplit (fun w ↦ (((D.reverseArc u v).outDegree w).choose 2 : ℤ)), hrest] at h2
  linarith

/-! ### 5. Extremal `sSup` Helper Lemmas -/

/-- The set of achievable `3`-cycle counts among order-`n` tournaments is bounded above. -/
theorem bddAbove_tournamentThreeCycleCount (n : ℕ) :
    BddAbove {k : ℕ | ∃ D : Digraph (Fin n), D.IsTournament ∧ threeCycleCount D = k} :=
  ⟨n.choose 3, by rintro k ⟨D, _, rfl⟩; simpa using threeCycleCount_le_choose_three D⟩

/-- Every order `n` admits at least one tournament. -/
theorem nonempty_tournamentThreeCycleCount (n : ℕ) :
    {k : ℕ | ∃ D : Digraph (Fin n), D.IsTournament ∧ threeCycleCount D = k}.Nonempty :=
  ⟨threeCycleCount (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))),
    _, Digraph.isTournament_ofLinearOrder _, rfl⟩

/-- Every tournament of order `|V|` satisfies `C₃(D) ≤ maxTournamentThreeCycleCount |V|`. -/
theorem threeCycleCount_le_maxTournamentThreeCycleCount {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    threeCycleCount D ≤ maxTournamentThreeCycleCount (Fintype.card V) := by
  let e := Fintype.equivFin V
  let D' := D.mapEquiv e
  rw [iso_threeCycleCount_eq (D.isoMapEquiv e), maxTournamentThreeCycleCount_def]
  exact le_csSup (bddAbove_tournamentThreeCycleCount (Fintype.card V))
    ⟨D', (D.isoMapEquiv e).isTournament_iff.mp hD, rfl⟩

/-- The set of achievable `3`-cycle counts among order-`n` singular tournaments is bounded above. -/
theorem bddAbove_singularThreeCycleCount (n : ℕ) :
    BddAbove {k : ℕ | ∃ D : Digraph (Fin n),
      D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧ threeCycleCount D = k} :=
  ⟨n.choose 3, by rintro k ⟨D, _, _, rfl⟩; simpa using threeCycleCount_le_choose_three D⟩

/-- For every `n ≥ 1`, there exists an order-`n` singular tournament matrix. -/
theorem nonempty_singularThreeCycleCount {n : ℕ} (hn : 1 ≤ n) :
    {k : ℕ | ∃ D : Digraph (Fin n),
      D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧ threeCycleCount D = k}.Nonempty := by
  let T := Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))
  have hT : T.IsTournament := Digraph.isTournament_ofLinearOrder _
  have htr : IsTrans (Fin n) T.Adj := ⟨fun _ _ _ ↦ lt_trans⟩
  exact ⟨threeCycleCount T, T, hT,
    hT.det_adjMatrix_eq_zero_of_isTrans htr (by simpa using hn), rfl⟩

/-- Every singular tournament of order `|V|` satisfies `C₃(D) ≤ maxSingularThreeCycleCount |V|`. -/
theorem threeCycleCount_le_maxSingularThreeCycleCount {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) (hsing : (D.adjMatrix ℤ).det = 0) :
    threeCycleCount D ≤ maxSingularThreeCycleCount (Fintype.card V) := by
  let e := Fintype.equivFin V
  let D' := D.mapEquiv e
  have hsub : D'.adjMatrix ℤ = Matrix.reindex e e (D.adjMatrix ℤ) := by
    classical
    ext i j
    simp only [D', Digraph.adjMatrix_apply, Digraph.mapEquiv_adj, Matrix.reindex_apply,
      Matrix.submatrix_apply]
  have hdet' : (D'.adjMatrix ℤ).det = 0 := by
    rw [hsub, Matrix.det_reindex_self e (D.adjMatrix ℤ), hsing]
  rw [iso_threeCycleCount_eq (D.isoMapEquiv e), maxSingularThreeCycleCount_def]
  exact le_csSup (bddAbove_singularThreeCycleCount (Fintype.card V))
    ⟨D', (D.isoMapEquiv e).isTournament_iff.mp hD, hdet', rfl⟩

end Papers.arxiv_2210_12371
