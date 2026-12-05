module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Lewandowski, Joanna Polcyn,
   Christian Reiher, "Two disjoint cycles in digraphs", arXiv:2205.10826,
   https://arxiv.org/abs/2205.10826, DOI: https://doi.org/10.1002/jgt.22972. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10826.Defs

/-!
# Extremal Constructions and Necessity of Largeness for Two Disjoint Cycles

This module formalizes the extremal digraph constructions (Figures 3.1 and 3.2), the necessity
direction of Theorem 1.4, and the introductory degree-sequence benchmarks of Mikołaj Lewandowski,
Joanna Polcyn, and Christian Reiher, *Two disjoint cycles in digraphs* (`arXiv:2205.10826`),
under standard Lean axioms on canonical `Digraph` carriers:

1. **Figure 3.1 (`loopedStarTournament`)**:
   a transitive tournament `T_{n-1}` on `{1, …, n - 1}` joined by directed 2-cycles to a looped
   vertex `0`, showing that every cycle contains `0` and hence `(1, 2, …, n) ↛ 2`.
2. **Figure 3.2 (`thresholdExtremalSeq`, `thresholdExtremalDigraph`)**:
   for `1 ≤ r ≤ s` and `2 * s - r + 2 ≤ n`, the extremal digraph built from three transitive
   tournaments `T_{r-1}`, `T_{s-r}`, `T_{n-2s+r-2}`, a directed cycle `C_{s-r+2}`, and a vertex
   `v` with outdegree sequence
   `(0, …, r - 2, r, …, s - 1, s + 1, …, s + 1, 2s - r + 2, …, n - 1)`, showing that every
   cycle other than `C_{s-r+2}` meets both `v` and `V(C_{s-r+2})` and hence this sequence does
   not force two disjoint cycles.
3. **Necessity of largeness (`isLarge_of_forcesDisjointCycles_two`)**:
   the forward direction of Theorem 1.4, showing that every nonempty nondecreasing sequence `d`
   with `ForcesDisjointCycles d 2` is large via minimal indices `s` and `r`.
4. **Introductory benchmark (`main.tex` lines 242–244)**:
   formalization of the `(1, 3, 3, 3, 4, …)` vs. `(1, 3, 3, 3, 3, 4, …)` boundary and the
   `(1, 3, 3, 3, 5, …)` / `(1, 3, 3, 3, 3, 6, …)` `(1, 2)`-large examples.

## Main declarations

- `Papers.arxiv_2205_10826.loopedStarTournament`,
  `Papers.arxiv_2205_10826.outDegreeSeqFin_loopedStarTournament`,
  `Papers.arxiv_2205_10826.not_hasCyclePacking_two_loopedStarTournament`,
  `Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_range_succ`
- `Papers.arxiv_2205_10826.thresholdExtremalSeq`,
  `Papers.arxiv_2205_10826.thresholdExtremalDigraph`,
  `Papers.arxiv_2205_10826.outDegreeSeqFin_thresholdExtremalDigraph`,
  `Papers.arxiv_2205_10826.not_hasCyclePacking_two_thresholdExtremalDigraph`,
  `Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_thresholdExtremalSeq`
- `Papers.arxiv_2205_10826.isLarge_of_forcesDisjointCycles_two`
- `Papers.arxiv_2205_10826.isRSLarge_introThreeThrees`,
  `Papers.arxiv_2205_10826.not_isLarge_introFourThrees`,
  `Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_introFourThrees`,
  `Papers.arxiv_2205_10826.isRSLarge_introFive`,
  `Papers.arxiv_2205_10826.isRSLarge_introFourThreesSix`

## Source correspondence

- `main.tex` (`arXiv:2205.10826`):
  - Section 1 introductory example (lines 242–244): `isRSLarge_introThreeThrees`,
    `not_isLarge_introFourThrees`, `not_forcesDisjointCycles_two_introFourThrees`,
    `isRSLarge_introFive`, `isRSLarge_introFourThreesSix`.
  - Section 3 Figure 3.1 (`\label{fig:1}`, lines 371–386): `loopedStarTournament`,
    `mem_zero_of_cycle_loopedStarTournament`, `not_hasCyclePacking_two_loopedStarTournament`,
    `not_forcesDisjointCycles_two_range_succ`.
  - Section 3 Figure 3.2 (`\label{fig:2}`, lines 395–437): `thresholdExtremalSeq`,
    `thresholdExtremalDigraph`, `cycle_thresholdExtremalDigraph_eq_or_mem`,
    `not_hasCyclePacking_two_thresholdExtremalDigraph`,
    `not_forcesDisjointCycles_two_thresholdExtremalSeq`.
  - Section 3 Theorem 1.4 (`\label{thm:main}`, forward direction, lines 287–296, 371–403):
    `isLarge_of_forcesDisjointCycles_two`.

## Formalization Notes

In the informal sentence at `main.tex` lines 242–244, `(1, 3, 3, 3, 4, 4, …)` (three `3`s) is
actually `(1, 2)`-large (`isRSLarge_introThreeThrees`), whereas `(1, 3, 3, 3, 3, 4, …)` (four
`3`s, matching `s - r + 3 = 4` in Figure 3.2) is non-large (`not_isLarge_introFourThrees`) and
fails to force two disjoint cycles (`not_forcesDisjointCycles_two_introFourThrees`). See
`README.md#formalization-notes`.
-/

public section

open Finset Function

namespace Papers.arxiv_2205_10826

/-! ### Section 1: Figure 3.1 (`loopedStarTournament`, `(1, …, n) ↛ 2`) -/

section LoopedStarTournament

/-- The digraph of Figure 3.1 on `Fin n`: vertex `0` has a self-loop and 2-cycles to every
`j ≠ 0`, while `{1, …, n - 1}` carries the transitive tournament `T_{n-1}` (`j < i`). -/
def loopedStarTournament (n : ℕ) : Digraph (Fin n) where
  Adj i j := i.val = 0 ∨ j.val = 0 ∨ j < i

lemma loopedStarTournament_def (n : ℕ) :
    loopedStarTournament n = ⟨fun i j : Fin n ↦ i.val = 0 ∨ j.val = 0 ∨ j < i⟩ := by rfl

@[simp, grind =] theorem loopedStarTournament_adj {n : ℕ} {i j : Fin n} :
    (loopedStarTournament n).Adj i j ↔ i.val = 0 ∨ j.val = 0 ∨ j < i := by rfl

/-- Vertex `0` dominates every vertex of `loopedStarTournament n` (including itself). -/
theorem loopedStarTournament_adj_zero_left {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (loopedStarTournament n).Adj ⟨0, hn⟩ j :=
  Or.inl rfl

/-- Every vertex of `loopedStarTournament n` dominates vertex `0`. -/
theorem loopedStarTournament_adj_zero_right {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (loopedStarTournament n).Adj i ⟨0, hn⟩ :=
  Or.inr (Or.inl rfl)

/-- Every vertex `j` with `j.val ≠ 0` forms a 2-cycle with vertex `0` in
`loopedStarTournament n`. -/
theorem isTwoCycle_loopedStarTournament_zero {n : ℕ} (hn : 1 ≤ n) {j : Fin n} (hj : j.val ≠ 0) :
    IsTwoCycle (loopedStarTournament n) ⟨0, hn⟩ j :=
  isTwoCycle_iff.mpr ⟨fun h ↦ hj (congrArg Fin.val h).symm,
    loopedStarTournament_adj_zero_left hn j, loopedStarTournament_adj_zero_right hn j⟩

/-- Vertex `0` has outdegree `n` in `loopedStarTournament n` when `1 ≤ n`. -/
theorem outDegree_loopedStarTournament_zero {n : ℕ} (hn : 1 ≤ n) :
    (loopedStarTournament n).outDegree ⟨0, hn⟩ = n := by
  have hset : (loopedStarTournament n).outNeighborSet ⟨0, hn⟩ = Set.univ := by
    ext j; simp [Digraph.mem_outNeighborSet_iff]
  rw [Digraph.outDegree_def, hset, Set.ncard_univ, Nat.card_fin]

/-- Every vertex `i` with `0 < i.val` has outdegree `i.val` in `loopedStarTournament n`. -/
theorem outDegree_loopedStarTournament_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (loopedStarTournament n).outDegree i = i.val := by
  have hset : (loopedStarTournament n).outNeighborSet i = ↑(Finset.Iio i) := by
    ext j
    simp only [Digraph.mem_outNeighborSet_iff, loopedStarTournament_adj, Finset.mem_coe,
      Finset.mem_Iio, Fin.lt_def]
    omega
  rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset, Fin.card_Iio]

/-- Exact vertex outdegree formula for `loopedStarTournament n`. -/
theorem outDegree_loopedStarTournament {n : ℕ} (i : Fin n) :
    (loopedStarTournament n).outDegree i = if i.val = 0 then n else i.val := by
  by_cases hi : i.val = 0
  · have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi).elim), hi0,
      outDegree_loopedStarTournament_zero hn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim),
      outDegree_loopedStarTournament_of_pos (Nat.pos_of_ne_zero hi)]

/-- The sorted outdegree sequence of `loopedStarTournament n` is `(1, 2, …, n)`. -/
@[simp] theorem outDegreeSeqFin_loopedStarTournament (n : ℕ) :
    outDegreeSeqFin (loopedStarTournament n) = fun i : Fin n ↦ i.val + 1 := by
  by_cases hn : n = 0
  · subst hn; ext i; exact i.elim0
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have : NeZero n := ⟨hn⟩
    refine outDegreeSeqFin_eq_iff_exists_perm
      (fun _ _ h ↦ Nat.succ_le_succ (Fin.le_iff_val_le_val.mp h)) |>.mpr ?_
    refine ⟨Equiv.addRight (1 : Fin n), fun i ↦ ?_⟩
    change (loopedStarTournament n).outDegree (i + 1) = i.val + 1
    rw [outDegree_loopedStarTournament]
    by_cases hn2 : n = 1
    · subst hn2; have hi0 : i.val = 0 := by omega
      have hval : (i + 1 : Fin 1).val = 0 := by omega
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hval).elim), hi0]
    · have hn2' : 2 ≤ n := by omega
      have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn2'
      have hadd : (i + 1 : Fin n).val = (i.val + 1) % n := by
        rw [Fin.val_add, h1]
      by_cases hlast : i.val + 1 = n
      · have hzero : (i + 1 : Fin n).val = 0 := by rw [hadd, hlast, Nat.mod_self]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hzero).elim), hlast]
      · have hlt : i.val + 1 < n := by have := i.isLt; omega
        have hpos : (i + 1 : Fin n).val = i.val + 1 := by
          rw [hadd, Nat.mod_eq_of_lt hlt]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hpos]

/-- Every directed cycle in `loopedStarTournament n` (`1 ≤ n`) contains vertex `0`. -/
theorem mem_zero_of_cycle_loopedStarTournament {n : ℕ} (hn : 1 ≤ n)
    (c : (loopedStarTournament n).Cycle) : ⟨0, hn⟩ ∈ c.verts := by
  let m : Fin n := c.finset.min' c.finset_nonempty
  have hm : m ∈ c.verts := Digraph.Cycle.mem_finset_iff.mp (Finset.min'_mem _ _)
  by_cases hm0 : m.val = 0
  · exact (Fin.ext hm0 : m = ⟨0, hn⟩) ▸ hm
  · obtain ⟨w, hw, hadj⟩ := c.exists_adj_of_mem_verts m hm
    rw [loopedStarTournament_adj] at hadj
    rcases hadj with h0 | hw0 | hlt
    · exact (hm0 h0).elim
    · exact (Fin.ext hw0 : w = ⟨0, hn⟩) ▸ hw
    · exact absurd hlt (not_lt.mpr (Finset.min'_le _ _ (Digraph.Cycle.mem_finset_iff.mpr hw)))

/-- `loopedStarTournament n` contains no two vertex-disjoint directed cycles. -/
theorem not_hasCyclePacking_two_loopedStarTournament (n : ℕ) (hn : 1 ≤ n) :
    ¬ (loopedStarTournament n).HasCyclePacking 2 := by
  rw [Digraph.hasCyclePacking_iff_fin]
  rintro ⟨f, hdisj⟩
  have h0 : ⟨0, hn⟩ ∈ (f 0).verts := mem_zero_of_cycle_loopedStarTournament hn (f 0)
  have h1 : ⟨0, hn⟩ ∈ (f 1).verts := mem_zero_of_cycle_loopedStarTournament hn (f 1)
  exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) h0 h1

/-- The sequence `(1, 2, …, n)` does not force two vertex-disjoint directed cycles. -/
theorem not_forcesDisjointCycles_two_range_succ (n : ℕ) (hn : 1 ≤ n) :
    ¬ ForcesDisjointCycles (fun i : Fin n ↦ i.val + 1) 2 :=
  not_forcesDisjointCycles_of_le
    (fun _ _ h ↦ Nat.succ_le_succ (Fin.le_iff_val_le_val.mp h))
    (not_hasCyclePacking_two_loopedStarTournament n hn)
    (fun i ↦ by rw [outDegreeSeqFin_loopedStarTournament])

end LoopedStarTournament

/-! ### Section 2: Figure 3.2 (`thresholdExtremalSeq`, `thresholdExtremalDigraph`) -/

section ThresholdExtremal

/-- The extremal outdegree sequence of Figure 3.2 (0-indexed on `Fin n`):
`(0, …, r - 2, r, …, s - 1, s + 1, …, s + 1 [s - r + 3 times], 2s - r + 2, …, n - 1)`. -/
def thresholdExtremalSeq (n r s : ℕ) : Fin n → ℕ :=
  fun i ↦
    if i.val < r - 1 then i.val
    else if i.val < s - 1 then i.val + 1
    else if i.val < 2 * s - r + 2 then s + 1
    else i.val

lemma thresholdExtremalSeq_def (n r s : ℕ) :
    thresholdExtremalSeq n r s = fun i : Fin n ↦
      if i.val < r - 1 then i.val
      else if i.val < s - 1 then i.val + 1
      else if i.val < 2 * s - r + 2 then s + 1
      else i.val := by rfl

@[simp] theorem thresholdExtremalSeq_apply (n r s : ℕ) (i : Fin n) :
    thresholdExtremalSeq n r s i =
      if i.val < r - 1 then i.val
      else if i.val < s - 1 then i.val + 1
      else if i.val < 2 * s - r + 2 then s + 1
      else i.val := by rfl

/-- `thresholdExtremalSeq n r s` is nondecreasing whenever `1 ≤ r ≤ s`. -/
theorem monotone_thresholdExtremalSeq {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    Monotone (thresholdExtremalSeq n r s) := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij
  simp only [thresholdExtremalSeq_apply]
  split_ifs <;> omega

/-- The extremal digraph of Figure 3.2 on `Fin n` with five vertex blocks:
`B₁ = [0, r - 1)` (`T_{r-1}`), `B₂ = [r - 1, s - 1)` (`T_{s-r}`),
`B₃ = [s - 1, 2s - r + 1)` (`C_{s-r+2}`), `B₄ = {2s - r + 1}` (`v`), and
`B₅ = [2s - r + 2, n)` (`T_{n-2s+r-2}`). -/
def thresholdExtremalDigraph (n r s : ℕ) : Digraph (Fin n) where
  Adj i j :=
    if i.val < r - 1 then j.val < i.val
    else if i.val < s - 1 then j.val < i.val ∨ j.val = 2 * s - r + 1
    else if i.val < 2 * s - r + 1 then
      j.val < s - 1 ∨ j.val = 2 * s - r + 1 ∨
        j.val = (s - 1) + (i.val - (s - 1) + 1) % (s - r + 2)
    else if i.val = 2 * s - r + 1 then
      j.val < r - 1 ∨ (s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1)
    else j.val < i.val

lemma thresholdExtremalDigraph_def (n r s : ℕ) :
    thresholdExtremalDigraph n r s =
      ⟨fun i j : Fin n ↦
        if i.val < r - 1 then j.val < i.val
        else if i.val < s - 1 then j.val < i.val ∨ j.val = 2 * s - r + 1
        else if i.val < 2 * s - r + 1 then
          j.val < s - 1 ∨ j.val = 2 * s - r + 1 ∨
            j.val = (s - 1) + (i.val - (s - 1) + 1) % (s - r + 2)
        else if i.val = 2 * s - r + 1 then
          j.val < r - 1 ∨ (s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1)
        else j.val < i.val⟩ := by rfl

@[simp] theorem thresholdExtremalDigraph_adj {n r s : ℕ} {i j : Fin n} :
    (thresholdExtremalDigraph n r s).Adj i j ↔
      if i.val < r - 1 then j.val < i.val
      else if i.val < s - 1 then j.val < i.val ∨ j.val = 2 * s - r + 1
      else if i.val < 2 * s - r + 1 then
        j.val < s - 1 ∨ j.val = 2 * s - r + 1 ∨
          j.val = (s - 1) + (i.val - (s - 1) + 1) % (s - r + 2)
      else if i.val = 2 * s - r + 1 then
        j.val < r - 1 ∨ (s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1)
      else j.val < i.val := by rfl

/-- Each vertex `i : Fin n` in `thresholdExtremalDigraph n r s` has exact outdegree
`thresholdExtremalSeq n r s i`. -/
theorem outDegree_thresholdExtremalDigraph {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) (i : Fin n) :
    (thresholdExtremalDigraph n r s).outDegree i = thresholdExtremalSeq n r s i := by
  by_cases h1 : i.val < r - 1
  · have hset : (thresholdExtremalDigraph n r s).outNeighborSet i = ↑(Finset.Iio i) := by
      ext j
      simp only [Digraph.mem_outNeighborSet_iff, thresholdExtremalDigraph_adj, Finset.mem_coe,
        Finset.mem_Iio, Fin.lt_def]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot h1).elim)]
    rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset, Fin.card_Iio,
      thresholdExtremalSeq_apply, ite_eq_left_iff.mpr (fun hnot ↦ (hnot h1).elim)]
  · by_cases h2 : i.val < s - 1
    · let v₀ : Fin n := ⟨2 * s - r + 1, by omega⟩
      have hv₀_not : v₀ ∉ Finset.Iio i := by
        simp [Finset.mem_Iio, Fin.lt_def, v₀]; omega
      have hset : (thresholdExtremalDigraph n r s).outNeighborSet i =
          ↑(insert v₀ (Finset.Iio i)) := by
        ext j
        simp only [Digraph.mem_outNeighborSet_iff, thresholdExtremalDigraph_adj,
          Finset.mem_coe, Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff, v₀]
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_left_iff.mpr (fun hnot ↦ (hnot h2).elim)]
        tauto
      rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem hv₀_not, Fin.card_Iio, thresholdExtremalSeq_apply,
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot h2).elim)]
    · by_cases h3 : i.val < 2 * s - r + 1
      · have hmod : (i.val - (s - 1) + 1) % (s - r + 2) < s - r + 2 :=
          Nat.mod_lt _ (by omega)
        let u₁ : Fin n := ⟨(s - 1) + (i.val - (s - 1) + 1) % (s - r + 2), by omega⟩
        let u₂ : Fin n := ⟨2 * s - r + 1, by omega⟩
        let lo : Fin n := ⟨s - 1, by omega⟩
        have hu₁_not : u₁ ∉ Finset.Iio lo := by
          simp [Finset.mem_Iio, Fin.lt_def, u₁, lo]
        have hu₂_ne : u₂ ≠ u₁ := by
          simp only [ne_eq, Fin.ext_iff, u₂, u₁]; omega
        have hu₂_not : u₂ ∉ insert u₁ (Finset.Iio lo) := by
          simp only [Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, not_or, not_lt, u₂, lo]
          exact ⟨hu₂_ne, by omega⟩
        have hset : (thresholdExtremalDigraph n r s).outNeighborSet i =
            ↑(insert u₂ (insert u₁ (Finset.Iio lo))) := by
          ext j
          simp only [Digraph.mem_outNeighborSet_iff, thresholdExtremalDigraph_adj,
            Finset.mem_coe, Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff, u₁, u₂, lo]
          rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
            ite_eq_left_iff.mpr (fun hnot ↦ (hnot h3).elim)]
          tauto
        rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset,
          Finset.card_insert_of_notMem hu₂_not, Finset.card_insert_of_notMem hu₁_not,
          Fin.card_Iio, thresholdExtremalSeq_apply,
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_left_iff.mpr (fun hnot ↦ (hnot (by omega)).elim)]
        dsimp only [lo]; omega
      · by_cases h4 : i.val = 2 * s - r + 1
        · let A : Finset (Fin n) := Finset.Iio ⟨r - 1, by omega⟩
          let B : Finset (Fin n) := Finset.Ico ⟨s - 1, by omega⟩ ⟨2 * s - r + 1, by omega⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro j hjA hjB
            simp only [A, Finset.mem_Iio, Fin.lt_def] at hjA
            simp only [B, Finset.mem_Ico, Fin.le_def] at hjB
            omega
          have hset : (thresholdExtremalDigraph n r s).outNeighborSet i = ↑(A ∪ B) := by
            ext j
            simp only [Digraph.mem_outNeighborSet_iff, thresholdExtremalDigraph_adj,
              Finset.mem_coe, Finset.mem_union, A, B, Finset.mem_Iio, Finset.mem_Ico,
              Fin.lt_def, Fin.le_def]
            rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim),
              ite_eq_left_iff.mpr (fun hnot ↦ (hnot h4).elim)]
          rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset,
            Finset.card_union_of_disjoint hdisj, thresholdExtremalSeq_apply,
            ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
            ite_eq_left_iff.mpr (fun hnot ↦ (hnot (by omega)).elim)]
          have hA : A.card = r - 1 := Fin.card_Iio _
          have hB : B.card = (2 * s - r + 1) - (s - 1) := Fin.card_Ico _ _
          rw [hA, hB]; omega
        · have h5 : 2 * s - r + 2 ≤ i.val := by omega
          have hset : (thresholdExtremalDigraph n r s).outNeighborSet i = ↑(Finset.Iio i) := by
            ext j
            simp only [Digraph.mem_outNeighborSet_iff, thresholdExtremalDigraph_adj,
              Finset.mem_coe, Finset.mem_Iio, Fin.lt_def]
            rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h4 h).elim)]
          rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset, Fin.card_Iio,
            thresholdExtremalSeq_apply, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- The sorted outdegree sequence of `thresholdExtremalDigraph n r s` is
`thresholdExtremalSeq n r s`. -/
theorem outDegreeSeqFin_thresholdExtremalDigraph {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) :
    outDegreeSeqFin (thresholdExtremalDigraph n r s) = thresholdExtremalSeq n r s :=
  outDegreeSeqFin_eq_of_outDegree_eq (monotone_thresholdExtremalSeq hr hrs)
    (outDegree_thresholdExtremalDigraph hr hrs hlen)

private lemma exists_pred_of_mem_verts {V : Type*} {D : Digraph V} (c : D.Cycle) :
    ∀ v ∈ c.verts, ∃ u ∈ c.verts, D.Adj u v := by
  induction c using Digraph.Cycle.ind with
  | h C hC =>
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((Digraph.Cycle.mem_verts_mk C hC v).mp hv)
    by_cases hi0 : i = 0
    · refine ⟨C.getLast hC.ne_nil, ?_, ?_⟩
      · exact (Digraph.Cycle.mem_verts_mk C hC _).mpr (List.getLast_mem hC.ne_nil)
      · have hhd : C[i] = C.head hC.ne_nil := by subst hi0; rw [List.head_eq_getElem]
        rw [hhd]
        exact hC.adj_getLast_head
    · refine ⟨C[i - 1], ?_, ?_⟩
      · exact (Digraph.Cycle.mem_verts_mk C hC _).mpr (List.getElem_mem (by omega))
      · have hadj := List.isChain_iff_getElem.mp hC.isChain (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        simpa [hidx] using hadj

private lemma cycle_ge_r_sub_one {n r s : ℕ} (c : (thresholdExtremalDigraph n r s).Cycle) :
    ∀ u ∈ c.verts, r - 1 ≤ u.val := by
  by_contra h
  push Not at h
  let S : Finset (Fin n) := c.finset.filter (fun u ↦ u.val < r - 1)
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, hult⟩ := h
    exact ⟨u, Finset.mem_filter.mpr ⟨Digraph.Cycle.mem_finset_iff.mpr hu, hult⟩⟩
  let m : Fin n := S.min' hSne
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  have hm_verts : m ∈ c.verts := Digraph.Cycle.mem_finset_iff.mp hm_mem.1
  have hm_lt : m.val < r - 1 := hm_mem.2
  obtain ⟨w, hw, hadj⟩ := c.exists_adj_of_mem_verts m hm_verts
  rw [thresholdExtremalDigraph_adj, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm_lt).elim)] at hadj
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Digraph.Cycle.mem_finset_iff.mpr hw, by omega⟩
  exact absurd hadj (not_lt.mpr (Fin.le_iff_val_le_val.mp (S.min'_le w hwS)))

private lemma cycle_le_two_mul_s_sub_r_add_one {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (c : (thresholdExtremalDigraph n r s).Cycle) :
    ∀ u ∈ c.verts, u.val ≤ 2 * s - r + 1 := by
  let M : Fin n := c.finset.max' c.finset_nonempty
  have hM_verts : M ∈ c.verts := Digraph.Cycle.mem_finset_iff.mp (Finset.max'_mem _ _)
  have hM_le : M.val ≤ 2 * s - r + 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨u, hu, hadj⟩ := exists_pred_of_mem_verts c M hM_verts
    rw [thresholdExtremalDigraph_adj] at hadj
    split_ifs at hadj with hu1 hu2 hu3 hu4
    · omega
    · rcases hadj with hlt | heq <;> omega
    · rcases hadj with hlt | heq | hcyc
      · omega
      · omega
      · have hmod := Nat.mod_lt (u.val - (s - 1) + 1) (by omega : 0 < s - r + 2)
        omega
    · rcases hadj with hlt | ⟨_, hlt⟩ <;> omega
    · exact absurd hadj (not_lt.mpr (Fin.le_iff_val_le_val.mp
        (Finset.le_max' _ _ (Digraph.Cycle.mem_finset_iff.mpr hu))))
  intro u hu
  have huM := Fin.le_iff_val_le_val.mp (Finset.le_max' _ _ (Digraph.Cycle.mem_finset_iff.mpr hu))
  omega

private lemma cycle_cycNext_iterate {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) (c : (thresholdExtremalDigraph n r s).Cycle)
    (hc : ∀ u ∈ c.verts, s - 1 ≤ u.val ∧ u.val < 2 * s - r + 1)
    {x₀ : Fin n} (hx₀ : x₀ ∈ c.verts) (k : ℕ) :
    ⟨(s - 1) + (x₀.val - (s - 1) + k) % (s - r + 2), by
      have := Nat.mod_lt (x₀.val - (s - 1) + k) (by omega : 0 < s - r + 2)
      omega⟩ ∈ c.verts := by
  induction k with
  | zero =>
    have hx := hc x₀ hx₀
    have hmod : (x₀.val - (s - 1) + 0) % (s - r + 2) = x₀.val - (s - 1) :=
      Nat.mod_eq_of_lt (by omega)
    have heq : (⟨(s - 1) + (x₀.val - (s - 1) + 0) % (s - r + 2), by
        have := Nat.mod_lt (x₀.val - (s - 1) + 0) (by omega : 0 < s - r + 2)
        omega⟩ : Fin n) = x₀ := by
      ext; dsimp only; omega
    rwa [heq]
  | succ k ih =>
    let xk : Fin n := ⟨(s - 1) + (x₀.val - (s - 1) + k) % (s - r + 2), by
      have := Nat.mod_lt (x₀.val - (s - 1) + k) (by omega : 0 < s - r + 2)
      omega⟩
    have ih' : xk ∈ c.verts := ih
    have hxk_bounds := hc xk ih'
    obtain ⟨y, hy, hadj⟩ := c.exists_adj_of_mem_verts xk ih'
    have hy_bounds := hc y hy
    rw [thresholdExtremalDigraph_adj] at hadj
    have hx1 : ¬ xk.val < r - 1 := by omega
    have hx2 : ¬ xk.val < s - 1 := by omega
    have hx3 : xk.val < 2 * s - r + 1 := hxk_bounds.2
    rw [ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hx2 h).elim),
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot hx3).elim)] at hadj
    rcases hadj with hlt | heq | hcyc
    · omega
    · omega
    · have hsub : xk.val - (s - 1) = (x₀.val - (s - 1) + k) % (s - r + 2) := by
        dsimp only [xk]; omega
      have hmod_step :
          (xk.val - (s - 1) + 1) % (s - r + 2) =
            (x₀.val - (s - 1) + (k + 1)) % (s - r + 2) := by
        rw [hsub, Nat.mod_add_mod, Nat.add_assoc]
      have hy_eq : y = ⟨(s - 1) + (x₀.val - (s - 1) + (k + 1)) % (s - r + 2), by
          have := Nat.mod_lt (x₀.val - (s - 1) + (k + 1)) (by omega : 0 < s - r + 2)
          omega⟩ := by
        ext; dsimp only; omega
      exact hy_eq ▸ hy

/-- Every directed cycle `c` in `thresholdExtremalDigraph n r s` either equals the cycle
`C_{s-r+2}` (`{j | s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1}`), or contains both the vertex
`v` (`2 * s - r + 1`) and at least one vertex of `C_{s-r+2}`. -/
theorem cycle_thresholdExtremalDigraph_eq_or_mem {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) (c : (thresholdExtremalDigraph n r s).Cycle) :
    c.verts = {j : Fin n | s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1} ∨
      (⟨2 * s - r + 1, by omega⟩ ∈ c.verts ∧
        ∃ w ∈ c.verts, s - 1 ≤ w.val ∧ w.val < 2 * s - r + 1) := by
  let v₀ : Fin n := ⟨2 * s - r + 1, by omega⟩
  by_cases hv₀ : v₀ ∈ c.verts
  · right
    refine ⟨hv₀, ?_⟩
    obtain ⟨w, hw, hadj⟩ := c.exists_adj_of_mem_verts v₀ hv₀
    have hw_lo := cycle_ge_r_sub_one c w hw
    rw [thresholdExtremalDigraph_adj] at hadj
    have h1 : ¬ v₀.val < r - 1 := by dsimp only [v₀]; omega
    have h2 : ¬ v₀.val < s - 1 := by dsimp only [v₀]; omega
    have h3 : ¬ v₀.val < 2 * s - r + 1 := by dsimp only [v₀]; omega
    have h4 : v₀.val = 2 * s - r + 1 := rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim),
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot h4).elim)] at hadj
    rcases hadj with hlt | hmem
    · omega
    · exact ⟨w, hw, hmem⟩
  · left
    have hge_s : ∀ u ∈ c.verts, s - 1 ≤ u.val := by
      by_contra h
      push Not at h
      let S : Finset (Fin n) := c.finset.filter (fun u ↦ u.val < s - 1)
      have hSne : S.Nonempty := by
        obtain ⟨u, hu, hult⟩ := h
        exact ⟨u, Finset.mem_filter.mpr ⟨Digraph.Cycle.mem_finset_iff.mpr hu, hult⟩⟩
      let m : Fin n := S.min' hSne
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hm_verts : m ∈ c.verts := Digraph.Cycle.mem_finset_iff.mp hm_mem.1
      have hm_lt : m.val < s - 1 := hm_mem.2
      have hm_ge := cycle_ge_r_sub_one c m hm_verts
      obtain ⟨w, hw, hadj⟩ := c.exists_adj_of_mem_verts m hm_verts
      rw [thresholdExtremalDigraph_adj, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm_lt).elim)] at hadj
      rcases hadj with hlt | heq
      · have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Digraph.Cycle.mem_finset_iff.mpr hw, by omega⟩
        exact absurd hlt (not_lt.mpr (Fin.le_iff_val_le_val.mp (S.min'_le w hwS)))
      · have hw_eq : w = v₀ := Fin.ext heq
        exact hv₀ (hw_eq ▸ hw)
    have hsub : ∀ u ∈ c.verts, s - 1 ≤ u.val ∧ u.val < 2 * s - r + 1 := by
      intro u hu
      have hhi := cycle_le_two_mul_s_sub_r_add_one hr hrs c u hu
      have hne : u ≠ v₀ := fun heq ↦ hv₀ (heq ▸ hu)
      have hne_val : u.val ≠ 2 * s - r + 1 := fun hval ↦ hne (Fin.ext hval)
      exact ⟨hge_s u hu, by omega⟩
    ext z
    refine ⟨fun hz ↦ hsub z hz, fun hz ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := c.verts_nonempty
    have hx₀_b := hsub x₀ hx₀
    let a : ℕ := x₀.val - (s - 1)
    let b : ℕ := z.val - (s - 1)
    have ha : a < s - r + 2 := by dsimp only [a]; omega
    have hb : b < s - r + 2 := by
      have hz1 := hz.1
      have hz2 := hz.2
      dsimp only [b]; omega
    let k : ℕ := (s - r + 2) - a + b
    have hiter := cycle_cycNext_iterate hr hrs hlen c hsub hx₀ k
    have hk_eq : (x₀.val - (s - 1) + k) % (s - r + 2) = b := by
      have hsum : x₀.val - (s - 1) + k = (s - r + 2) + b := by
        dsimp only [k, a]; omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    have hz_eq : ⟨(s - 1) + (x₀.val - (s - 1) + k) % (s - r + 2), by
        have := Nat.mod_lt (x₀.val - (s - 1) + k) (by omega : 0 < s - r + 2)
        omega⟩ = z := by
      have hz1 := hz.1
      ext; dsimp only; rw [hk_eq]; dsimp only [b]; omega
    exact hz_eq ▸ hiter

/-- `thresholdExtremalDigraph n r s` contains no two vertex-disjoint directed cycles whenever
`1 ≤ r ≤ s` and `2 * s - r + 2 ≤ n`. -/
theorem not_hasCyclePacking_two_thresholdExtremalDigraph {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) :
    ¬ (thresholdExtremalDigraph n r s).HasCyclePacking 2 := by
  rw [Digraph.hasCyclePacking_iff_fin]
  rintro ⟨f, hdisj⟩
  have hd := hdisj (by decide : (0 : Fin 2) ≠ 1)
  rcases cycle_thresholdExtremalDigraph_eq_or_mem hr hrs hlen (f 0) with h0 | ⟨hv0, w0, hw0c, hw0⟩
  · rcases cycle_thresholdExtremalDigraph_eq_or_mem hr hrs hlen (f 1) with
      h1 | ⟨_, w1, hw1c, hw1⟩
    · let c₀ : Fin n := ⟨s - 1, by omega⟩
      have hc₀ : c₀ ∈ ({j : Fin n | s - 1 ≤ j.val ∧ j.val < 2 * s - r + 1} : Set (Fin n)) :=
        ⟨le_rfl, by dsimp only [c₀]; omega⟩
      exact Set.disjoint_left.mp hd (h0.symm ▸ hc₀) (h1.symm ▸ hc₀)
    · exact Set.disjoint_left.mp hd (h0.symm ▸ hw1) hw1c
  · rcases cycle_thresholdExtremalDigraph_eq_or_mem hr hrs hlen (f 1) with h1 | ⟨hv1, _⟩
    · exact Set.disjoint_left.mp hd hw0c (h1.symm ▸ hw0)
    · exact Set.disjoint_left.mp hd hv0 hv1

/-- The extremal degree sequence `thresholdExtremalSeq n r s` does not force two vertex-disjoint
directed cycles whenever `1 ≤ r ≤ s` and `2 * s - r + 2 ≤ n`. -/
theorem not_forcesDisjointCycles_two_thresholdExtremalSeq {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlen : 2 * s - r + 2 ≤ n) :
    ¬ ForcesDisjointCycles (thresholdExtremalSeq n r s) 2 :=
  not_forcesDisjointCycles_of_le (monotone_thresholdExtremalSeq hr hrs)
    (not_hasCyclePacking_two_thresholdExtremalDigraph hr hrs hlen)
    (fun i ↦ by rw [outDegreeSeqFin_thresholdExtremalDigraph hr hrs hlen])

end ThresholdExtremal

/-! ### Section 3: Forward Direction of Theorem 1.4 (`ForcesDisjointCycles d 2 → IsLarge d`) -/

section NecessityOfLargeness

/-- **Theorem 1.4 (necessity direction)**: if a nonempty nondecreasing sequence `d : Fin n → ℕ`
forces two vertex-disjoint directed cycles (`ForcesDisjointCycles d 2`), then `d` is large. -/
theorem isLarge_of_forcesDisjointCycles_two {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Monotone d) (hforce : ForcesDisjointCycles d 2) : IsLarge d := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ hk : 1 ≤ k ∧ k ≤ n, k + 1 ≤ d ⟨k - 1, by omega⟩
  have hP : ∃ k : ℕ, P k := by
    by_contra hno
    have hle : ∀ i : Fin n, d i ≤ i.val + 1 := fun i ↦ by
      by_contra hgt
      apply hno
      refine ⟨i.val + 1, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩, ?_⟩
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      rw [hidx]; omega
    exact not_forcesDisjointCycles_of_le hd
      (not_hasCyclePacking_two_loopedStarTournament n hn)
      (fun i ↦ by rw [outDegreeSeqFin_loopedStarTournament]; exact hle i) hforce
  let s : ℕ := Nat.find hP
  have hs_spec : P s := Nat.find_spec hP
  obtain ⟨⟨hs1, hsn⟩, hds⟩ := hs_spec
  have hs_min : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hks : k < s),
      d ⟨k - 1, lt_of_lt_of_le (lt_trans (Nat.sub_lt hk1 Nat.one_pos) hks) hsn⟩ ≤ k := by
    intro k hk1 hks
    have hnot : ¬ P k := Nat.find_min hP hks
    by_contra hgt
    exact hnot ⟨⟨hk1, hks.le.trans hsn⟩, by omega⟩
  let Q : ℕ → Prop := fun k ↦ ∃ hk : 1 ≤ k ∧ k ≤ s, k ≤ d ⟨k - 1, by omega⟩
  have hQ : ∃ k : ℕ, Q k := ⟨s, ⟨hs1, le_rfl⟩, by omega⟩
  let r : ℕ := Nat.find hQ
  have hr_spec : Q r := Nat.find_spec hQ
  obtain ⟨⟨hr1, hrs⟩, hdr⟩ := hr_spec
  have hr_min : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k < r),
      d ⟨k - 1, lt_of_lt_of_le (lt_trans (Nat.sub_lt hk1 Nat.one_pos) hkr) (hrs.trans hsn)⟩ <
        k := by
    intro k hk1 hkr
    have hnot : ¬ Q k := Nat.find_min hQ hkr
    by_contra hge
    exact hnot ⟨⟨hk1, hkr.le.trans hrs⟩, by omega⟩
  rw [isLarge_iff]
  refine ⟨r, s, IsRSLarge.mk' hr1 hrs hsn hdr hds fun hlen heq ↦ ?_⟩
  by_contra hno
  have htail : ∀ i : Fin n, 2 * s - r + 2 ≤ i.val → d i ≤ i.val := by
    intro i hi
    by_contra hgt
    apply hno
    refine ⟨i.val + 1, Nat.succ_le_of_lt i.isLt, by omega, ?_⟩
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
    rw [hidx]; omega
  have hle_ext : ∀ i : Fin n, d i ≤ thresholdExtremalSeq n r s i := by
    intro i
    rw [thresholdExtremalSeq_apply]
    split_ifs with h1 h2 h3
    · have hk := hr_min (i.val + 1) (by omega) (by omega)
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      rw [hidx] at hk; omega
    · have hk := hs_min (i.val + 1) (by omega) (by omega)
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      rw [hidx] at hk; omega
    · have hmono : d i ≤ d ⟨2 * s - r + 1, by omega⟩ :=
        hd (by rw [Fin.le_iff_val_le_val]; dsimp only; omega)
      omega
    · exact htail i (by omega)
  exact not_forcesDisjointCycles_of_le hd
    (not_hasCyclePacking_two_thresholdExtremalDigraph hr1 hrs hlen)
    (fun i ↦ by rw [outDegreeSeqFin_thresholdExtremalDigraph hr1 hrs hlen]; exact hle_ext i) hforce

end NecessityOfLargeness

/-! ### Section 4: Introductory Benchmark (`main.tex` lines 242–244) -/

section IntroductoryBenchmark

/-- Any sequence `d : Fin n → ℕ` (`n ≥ 5`) with `d₁ = 1`, `d₂ = 3`, and `d₅ ≥ 4` (in particular,
any nondecreasing sequence of the form `(1, 3, 3, 3, d₅, …)` with `d₅ ≥ 4`) is `(1, 2)`-large. -/
theorem isRSLarge_introThreeThrees {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd4 : 4 ≤ d ⟨4, by omega⟩) : IsRSLarge d 1 2 := by
  rw [isRSLarge_one_iff]
  have h1 : d ⟨2 - 1, by omega⟩ = d ⟨1, by omega⟩ := rfl
  refine ⟨by omega, by omega, by omega, by rw [h1, hd1], fun hlen heq ↦ ?_⟩
  have hidx : (⟨2 * 2, by omega⟩ : Fin n) = ⟨4, by omega⟩ := rfl
  rw [hidx] at heq
  omega

/-- Any sequence `d : Fin n → ℕ` (`n ≥ 5`) with `d₁ = 1`, `d₃ = d₄ = d₅ = 3`, and `dⱼ ≤ j - 1`
for all `j ≥ 6` (0-indexed `d j ≤ j.val` for `5 ≤ j.val`) is not large. -/
theorem not_isLarge_introFourThrees {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd2 : d ⟨2, by omega⟩ = 3)
    (hd3 : d ⟨3, by omega⟩ = 3) (hd4 : d ⟨4, by omega⟩ = 3)
    (hdge : ∀ j : Fin n, 5 ≤ j.val → d j ≤ j.val) : ¬ IsLarge d := by
  rw [isLarge_iff]
  rintro ⟨r, s, h⟩
  have hr1 := h.one_le_r
  have hrs := h.r_le_s
  have hsn := h.s_le_n
  have hds := h.s_add_one_le_apply
  by_cases hs1 : s = 1
  · subst hs1
    have hidx : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
    rw [hidx, hd0] at hds; omega
  · by_cases hs2 : s = 2
    · subst hs2
      have heq : d ⟨2 * 2 - r + 1, by omega⟩ = 3 := by
        by_cases hr_eq : r = 1
        · have hidx : (⟨2 * 2 - r + 1, by omega⟩ : Fin n) = ⟨4, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx, hd4]
        · have hidx : (⟨2 * 2 - r + 1, by omega⟩ : Fin n) = ⟨3, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx, hd3]
      obtain ⟨j, hj, hjlo, hjd⟩ := h.exists_ge_of_eq (by omega) heq
      by_cases hj5 : j = 5
      · subst hj5
        have hidx : (⟨5 - 1, by omega⟩ : Fin n) = ⟨4, by omega⟩ := rfl
        rw [hidx, hd4] at hjd; omega
      · have hj6 : 6 ≤ j := by omega
        have hle := hdge ⟨j - 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hle; omega
    · by_cases hs3 : s = 3
      · subst hs3
        have hidx : (⟨3 - 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
        rw [hidx, hd2] at hds; omega
      · by_cases hs4 : s = 4
        · subst hs4
          have hidx : (⟨4 - 1, by omega⟩ : Fin n) = ⟨3, by omega⟩ := rfl
          rw [hidx, hd3] at hds; omega
        · by_cases hs5 : s = 5
          · subst hs5
            have hidx : (⟨5 - 1, by omega⟩ : Fin n) = ⟨4, by omega⟩ := rfl
            rw [hidx, hd4] at hds; omega
          · have hs6 : 6 ≤ s := by omega
            have hle := hdge ⟨s - 1, by omega⟩ (by dsimp only; omega)
            dsimp only at hle; omega

/-- Any nondecreasing sequence of the form `(1, 3, 3, 3, 3, d₆, …)` (`n ≥ 5`) with
`d j ≤ j.val` for all `5 ≤ j.val` does not force two vertex-disjoint directed cycles. -/
theorem not_forcesDisjointCycles_two_introFourThrees {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd : Monotone d) (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd2 : d ⟨2, by omega⟩ = 3) (hd3 : d ⟨3, by omega⟩ = 3) (hd4 : d ⟨4, by omega⟩ = 3)
    (hdge : ∀ j : Fin n, 5 ≤ j.val → d j ≤ j.val) : ¬ ForcesDisjointCycles d 2 := by
  refine not_forcesDisjointCycles_of_le hd
    (not_hasCyclePacking_two_thresholdExtremalDigraph (r := 1) (s := 2) (by omega) (by omega)
      (by omega))
    fun i ↦ ?_
  rw [outDegreeSeqFin_thresholdExtremalDigraph (by omega) (by omega) (by omega),
    thresholdExtremalSeq_apply]
  rcases Nat.lt_or_ge i.val 5 with hi5 | hi5
  · interval_cases hiv : i.val
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hiv
      simp [hi, hd0]
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hiv
      simp [hi, hd1]
    · have hi : i = ⟨2, by omega⟩ := Fin.ext hiv
      simp [hi, hd2]
    · have hi : i = ⟨3, by omega⟩ := Fin.ext hiv
      simp [hi, hd3]
    · have hi : i = ⟨4, by omega⟩ := Fin.ext hiv
      simp [hi, hd4]
  · split_ifs <;> [omega; omega; omega; exact hdge i hi5]

/-- Any sequence `d : Fin n → ℕ` (`n ≥ 5`) with `d₁ = 1`, `d₂ = 3`, and `d₅ ≥ 5` (in particular,
any nondecreasing sequence of the form `(1, 3, 3, 3, d₅, …)` with `d₅ ≥ 5`) is `(1, 2)`-large. -/
theorem isRSLarge_introFive {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd4 : 5 ≤ d ⟨4, by omega⟩) : IsRSLarge d 1 2 :=
  isRSLarge_introThreeThrees hn hd0 hd1 (by omega)

/-- Any sequence `d : Fin n → ℕ` (`n ≥ 6`) with `d₁ = 1`, `d₂ = 3`, and `d₆ ≥ 6` (in particular,
any nondecreasing sequence of the form `(1, 3, 3, 3, 3, d₆, …)` with `d₆ ≥ 6`) is
`(1, 2)`-large. -/
theorem isRSLarge_introFourThreesSix {n : ℕ} (hn : 6 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd5 : 6 ≤ d ⟨5, by omega⟩) : IsRSLarge d 1 2 := by
  rw [isRSLarge_one_iff]
  have h1 : d ⟨2 - 1, by omega⟩ = d ⟨1, by omega⟩ := rfl
  refine ⟨by omega, by omega, by omega, by rw [h1, hd1], fun _ _ ↦ ?_⟩
  exact ⟨6, by omega, by omega, hd5⟩

end IntroductoryBenchmark

end Papers.arxiv_2205_10826
