module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10968.Defs

/-!
# Bimatrix Coordination Game, Proposition 1, and Standard Normal CDF Symmetry

This module formalizes the deterministic two-player bimatrix coordination game (Section II-A,
Figure 2, Proposition 1, Equations (5)–(8)) and the standard normal CDF expectation identity
(Section V, Lemma 1, Equations (29)–(31)) from Yi Wei and Marcos M. Vasconcelos, *Strategic
multi-task coordination over regular networks of robots with limited computation and communication
capabilities* (`arXiv:2212.10968v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.printedPairwiseUtility_eq_pairwiseUtility`,
  `exists_connected_printedPairwiseUtility_ne`: Equivalence of `printedPairwiseUtility` and
  `pairwiseUtility` on equal-degree / regular graphs and witness on unequal-degree `pathGraph3`.
* `Papers.arxiv_2212_10968.bimatrixPayoff`, `IsBimatrixPureNash`,
  `isBimatrixPureNash_iff_isNashEquilibrium`, `bimatrixNashSet`, `bimatrixThreshold`,
  `bimatrixThresholdMin`: Two-player coordination game bridged to `GameTheory.IsNashEquilibrium`,
  pure-strategy Nash equilibrium set, and regime thresholds.
* `Papers.arxiv_2212_10968.bimatrixNashSet_eq_singleton_task1_of_lt`,
  `bimatrixNashSet_eq_pair_of_mem_Icc`, `bimatrixNashSet_eq_singleton_task2_of_gt`,
  `bimatrixNashSet_regular_regimes`: Complete three-regime classification of Proposition 1 for
  arbitrary and regular graphs.
* `Papers.arxiv_2212_10968.pathGraph3`,
  `exists_connected_bimatrixNashSet_ne_of_bimatrixThresholdMin`: Connected 3-agent counterexample
  demonstrating the unequal-degree threshold discrepancy (`max` vs. `min`) in Proposition 1.
* `Papers.arxiv_2212_10968.integral_stdNormalCdf_gaussianReal_zero`,
  `integral_stdNormalCdf_neg_gaussianReal`, `integral_stdNormalCdf_gaussianReal_zero_one`:
  Lemma 1 (`E[Φ(W)] = 1 / 2` for `W ∼ N(0, 1)` and centered Gaussian laws).

## Source correspondence

* Section II-A, Figure 2, Proposition 1, Equations (5)–(8): `IsBimatrixPureNash`,
  `bimatrixNashSet`, `bimatrixThreshold`, `bimatrixThresholdMin`,
  `bimatrixNashSet_eq_singleton_task1_of_lt`, `bimatrixNashSet_eq_pair_of_mem_Icc`,
  `bimatrixNashSet_eq_singleton_task2_of_gt`, `bimatrixNashSet_regular_regimes`.
* Section V, Lemma 1, Equations (29)–(31): `integral_stdNormalCdf_gaussianReal_zero_one`,
  `integral_stdNormalCdf_neg_gaussianReal`.

## Formalization Notes

* Proposition 1 (`MTGG.tex` lines 223–230, Equations (5)–(7)) prints
  `L_{ij} = N / min(|N_i|, |N_j|)`, whereas the Figure 2 bimatrix game gives the sharp threshold
  `N / max(|N_i|, |N_j|)`. The two coincide on regular graphs, while
  `exists_connected_bimatrixNashSet_ne_of_bimatrixThresholdMin` gives an explicit counterexample
  for unequal degrees.
* Equation (8) (`MTGG.tex` lines 242–245) prints `1 / |N_j|` in the `a_i = 2` branch instead of
  `1 / |N_i|` (as in Figure 2 and Equation (15)); both agree when `|N_i| = |N_j|`, and
  `exists_connected_printedPairwiseUtility_ne` shows strict separation on `pathGraph3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

/-! ### Section 1: Printed Equation (8) Comparison and Connected Unequal-Degree Graph -/

/-- When agents `i` and `j` have equal degree, `printedPairwiseUtility` coincides with
`pairwiseUtility`. -/
theorem printedPairwiseUtility_eq_pairwiseUtility {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N} (hdeg : G.degree i = G.degree j)
    (a_i a_j : TaskId) :
    printedPairwiseUtility G θ i j a_i a_j = pairwiseUtility G θ i a_i a_j := by
  simp [printedPairwiseUtility_def, pairwiseUtility_def, hdeg]

/-- On any `K`-regular graph, `printedPairwiseUtility` coincides with `pairwiseUtility` for all
pairs of agents. -/
theorem printedPairwiseUtility_eq_pairwiseUtility_of_isRegularOfDegree {N K : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K)
    (θ : Fin 2 → ℝ) (i j : Fin N) (a_i a_j : TaskId) :
    printedPairwiseUtility G θ i j a_i a_j = pairwiseUtility G θ i a_i a_j :=
  printedPairwiseUtility_eq_pairwiseUtility G θ ((hreg i).trans (hreg j).symm) a_i a_j

/-- Concrete connected 3-agent path graph `0 — 1 — 2` used to demonstrate unequal-degree
discrepancies in Equation (8) and Proposition 1. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected where
  preconnected u v := by
    have h01 : pathGraph3.Adj 0 1 := by decide
    have h12 : pathGraph3.Adj 1 2 := by decide
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact (h01.reachable.trans h12.reachable).symm
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _

@[simp]
theorem pathGraph3_degree_zero : pathGraph3.degree 0 = 1 := by decide

@[simp]
theorem pathGraph3_degree_one : pathGraph3.degree 1 = 2 := by decide

/-- On an irregular connected graph (`pathGraph3`), the literal Equation (8) utility
`printedPairwiseUtility` strictly differs from Figure 2's `pairwiseUtility` at `(task2, task2)`. -/
theorem exists_connected_printedPairwiseUtility_ne (θ : Fin 2 → ℝ) :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (i j : Fin 3),
      G.Connected ∧ G.Adj i j ∧
      printedPairwiseUtility G θ i j task2 task2 ≠ pairwiseUtility G θ i task2 task2 := by
  refine ⟨pathGraph3, instDecidableRelPathGraph3Adj, 0, 1, pathGraph3_connected, by decide, ?_⟩
  rw [printedPairwiseUtility_def, pairwiseUtility_def]
  simp only [task2_ne_task1, ↓reduceIte, pathGraph3_degree_zero, pathGraph3_degree_one]
  norm_num

/-! ### Section 2: Deterministic Bimatrix Coordination Game (Proposition 1) -/

/-- Two-player strategic-form utility table of the Figure 2 bimatrix coordination game between
agents `i` (player `0`) and `j` (player `1`). -/
def bimatrixPayoff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (k : Fin 2) (a : Fin 2 → TaskId) : ℝ :=
  if k = 0 then pairwiseUtility G θ i (a 0) (a 1)
  else pairwiseUtility G θ j (a 1) (a 0)

theorem bimatrixPayoff_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (k : Fin 2) (a : Fin 2 → TaskId) :
    bimatrixPayoff G θ i j k a =
      if k = 0 then pairwiseUtility G θ i (a 0) (a 1)
      else pairwiseUtility G θ j (a 1) (a 0) := (rfl)

@[simp]
theorem bimatrixPayoff_zero {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a : Fin 2 → TaskId) :
    bimatrixPayoff G θ i j 0 a = pairwiseUtility G θ i (a 0) (a 1) := by
  simp [bimatrixPayoff]

@[simp]
theorem bimatrixPayoff_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a : Fin 2 → TaskId) :
    bimatrixPayoff G θ i j 1 a = pairwiseUtility G θ j (a 1) (a 0) := by
  simp [bimatrixPayoff]

/-- Pure-strategy Nash equilibrium predicate for the two-player bimatrix coordination game between
agents `i` and `j` with payoff table given by `pairwiseUtility`. -/
def IsBimatrixPureNash {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a : TaskId × TaskId) : Prop :=
  (∀ a_i' : TaskId, pairwiseUtility G θ i a_i' a.2 ≤ pairwiseUtility G θ i a.1 a.2) ∧
    (∀ a_j' : TaskId, pairwiseUtility G θ j a_j' a.1 ≤ pairwiseUtility G θ j a.2 a.1)

theorem isBimatrixPureNash_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a : TaskId × TaskId) :
    IsBimatrixPureNash G θ i j a ↔
      (∀ a_i' : TaskId, pairwiseUtility G θ i a_i' a.2 ≤ pairwiseUtility G θ i a.1 a.2) ∧
        (∀ a_j' : TaskId, pairwiseUtility G θ j a_j' a.1 ≤ pairwiseUtility G θ j a.2 a.1) :=
  Iff.rfl

/-- Bridge identifying `IsBimatrixPureNash` with `GameTheory.IsNashEquilibrium` on
`bimatrixPayoff`. -/
theorem isBimatrixPureNash_iff_isNashEquilibrium {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) (i j : Fin N) (a : TaskId × TaskId) :
    IsBimatrixPureNash G θ i j a ↔
      GameTheory.IsNashEquilibrium (bimatrixPayoff G θ i j) ![a.1, a.2] := by
  rw [isBimatrixPureNash_def, GameTheory.isNashEquilibrium_iff]
  constructor
  · rintro ⟨h0, h1⟩ k y
    fin_cases k
    · simpa [bimatrixPayoff_zero, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using h0 y
    · simpa [bimatrixPayoff_one, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h1 y
  · intro h
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · simpa [bimatrixPayoff_zero, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using h 0 y
    · simpa [bimatrixPayoff_one, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h 1 y

/-- The set `S_{ij}` of pure-strategy Nash equilibria of the bimatrix coordination game between
agents `i` and `j`. -/
def bimatrixNashSet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) : Set (TaskId × TaskId) :=
  {a | IsBimatrixPureNash G θ i j a}

theorem bimatrixNashSet_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) :
    bimatrixNashSet G θ i j = {a | IsBimatrixPureNash G θ i j a} := (rfl)

@[simp]
theorem mem_bimatrixNashSet_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i j : Fin N) (a : TaskId × TaskId) :
    a ∈ bimatrixNashSet G θ i j ↔ IsBimatrixPureNash G θ i j a := Iff.rfl

/-- The printed threshold parameter `L_{ij} = N / min(|N_i|, |N_j|)`. -/
def bimatrixThresholdMin {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) : ℝ :=
  (N : ℝ) / (min (G.degree i) (G.degree j) : ℝ)

theorem bimatrixThresholdMin_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    bimatrixThresholdMin G i j = (N : ℝ) / (min (G.degree i) (G.degree j) : ℝ) := (rfl)

/-- The exact threshold parameter `N / max(|N_i|, |N_j|)` governing the pure-strategy Nash
equilibrium regimes of the bimatrix coordination game for arbitrary degrees. -/
def bimatrixThreshold {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) : ℝ :=
  (N : ℝ) / (max (G.degree i) (G.degree j) : ℝ)

theorem bimatrixThreshold_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    bimatrixThreshold G i j = (N : ℝ) / (max (G.degree i) (G.degree j) : ℝ) := (rfl)

/-- When agents `i` and `j` have the same degree, `bimatrixThresholdMin` and `bimatrixThreshold`
are identical. -/
theorem bimatrixThresholdMin_eq_bimatrixThreshold {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {i j : Fin N} (hdeg : G.degree i = G.degree j) :
    bimatrixThresholdMin G i j = bimatrixThreshold G i j := by
  simp [bimatrixThresholdMin, bimatrixThreshold, hdeg]

/-- On a `K`-regular graph, `bimatrixThresholdMin G i j = N / K`. -/
theorem bimatrixThresholdMin_eq_of_isRegularOfDegree {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (i j : Fin N) :
    bimatrixThresholdMin G i j = (N : ℝ) / (K : ℝ) := by
  simp [bimatrixThresholdMin, hreg i, hreg j]

/-- On a `K`-regular graph, `bimatrixThreshold G i j = N / K`. -/
theorem bimatrixThreshold_eq_of_isRegularOfDegree {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (i j : Fin N) :
    bimatrixThreshold G i j = (N : ℝ) / (K : ℝ) := by
  simp [bimatrixThreshold, hreg i, hreg j]

private theorem le_bimatrixThreshold_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j : Fin N} (hi : 0 < G.degree i) (hj : 0 < G.degree j) (x : ℝ) :
    x ≤ bimatrixThreshold G i j ↔
      x ≤ (N : ℝ) / (G.degree i : ℝ) ∧ x ≤ (N : ℝ) / (G.degree j : ℝ) := by
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hiR : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr hi
  have hjR : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr hj
  rw [bimatrixThreshold, ← le_min_iff]
  rcases le_total (G.degree i : ℝ) (G.degree j : ℝ) with hij | hji
  · rw [max_eq_right hij, min_eq_right (div_le_div_of_nonneg_left hNR hiR hij)]
  · rw [max_eq_left hji, min_eq_left (div_le_div_of_nonneg_left hNR hjR hji)]

private theorem neg_bimatrixThreshold_le_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j : Fin N} (hi : 0 < G.degree i) (hj : 0 < G.degree j) (x : ℝ) :
    -bimatrixThreshold G i j ≤ x ↔
      -((N : ℝ) / (G.degree i : ℝ)) ≤ x ∧ -((N : ℝ) / (G.degree j : ℝ)) ≤ x := by
  rw [neg_le, le_bimatrixThreshold_iff G hi hj (-x)]
  exact and_congr neg_le neg_le

private theorem neg_div_le_one_div_sub_div_iff {a b N d : ℝ} (hN : 0 < N) :
    -(b / N) ≤ 1 / d - a / N ↔ a - b ≤ N / d := by
  have h1 : (-(b / N) ≤ 1 / d - a / N) ↔ (a - b) / N ≤ 1 / d := by
    rw [sub_div]
    constructor <;> intro h <;> linarith
  rw [h1, div_le_iff₀ hN, one_div_mul_eq_div]

/-- Characterization of when `(task1, task1)` is a pure-strategy Nash equilibrium of the bimatrix
coordination game. -/
theorem task1_task1_mem_bimatrixNashSet_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) {i j : Fin N} (hN : 0 < N) (hi : 0 < G.degree i) (hj : 0 < G.degree j) :
    (task1, task1) ∈ bimatrixNashSet G θ i j ↔ θ 0 - θ 1 ≤ bimatrixThreshold G i j := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mem_bimatrixNashSet_iff, IsBimatrixPureNash, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [pairwiseUtility_task1_task1, pairwiseUtility_task2_task1, le_refl, true_and]
  rw [le_bimatrixThreshold_iff G hi hj (θ 0 - θ 1)]
  exact and_congr (neg_div_le_one_div_sub_div_iff hNR) (neg_div_le_one_div_sub_div_iff hNR)

/-- Characterization of when `(task2, task2)` is a pure-strategy Nash equilibrium of the bimatrix
coordination game. -/
theorem task2_task2_mem_bimatrixNashSet_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) {i j : Fin N} (hN : 0 < N) (hi : 0 < G.degree i) (hj : 0 < G.degree j) :
    (task2, task2) ∈ bimatrixNashSet G θ i j ↔ -bimatrixThreshold G i j ≤ θ 0 - θ 1 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mem_bimatrixNashSet_iff, IsBimatrixPureNash, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [pairwiseUtility_task2_task2, pairwiseUtility_task1_task2, le_refl, and_true]
  rw [neg_bimatrixThreshold_le_iff G hi hj (θ 0 - θ 1)]
  refine and_congr ?_ ?_
  · rw [neg_div_le_one_div_sub_div_iff hNR]
    constructor <;> intro h <;> linarith
  · rw [neg_div_le_one_div_sub_div_iff hNR]
    constructor <;> intro h <;> linarith

/-- Misaligned profile `(task1, task2)` is never a pure-strategy Nash equilibrium when both agents
have positive degree. -/
theorem task1_task2_notMem_bimatrixNashSet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) {i j : Fin N} (hi : 0 < G.degree i) (hj : 0 < G.degree j) :
    (task1, task2) ∉ bimatrixNashSet G θ i j := by
  have hiR : (0 : ℝ) < 1 / (G.degree i : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hi)
  have hjR : (0 : ℝ) < 1 / (G.degree j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hj)
  rintro ⟨hi_nash, hj_nash⟩
  have h1 := hi_nash task2
  have h2 := hj_nash task1
  simp only [pairwiseUtility_task2_task2, pairwiseUtility_task1_task2,
    pairwiseUtility_task1_task1, pairwiseUtility_task2_task1] at h1 h2
  linarith

/-- Misaligned profile `(task2, task1)` is never a pure-strategy Nash equilibrium when both agents
have positive degree. -/
theorem task2_task1_notMem_bimatrixNashSet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) {i j : Fin N} (hi : 0 < G.degree i) (hj : 0 < G.degree j) :
    (task2, task1) ∉ bimatrixNashSet G θ i j := by
  have hiR : (0 : ℝ) < 1 / (G.degree i : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hi)
  have hjR : (0 : ℝ) < 1 / (G.degree j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hj)
  rintro ⟨hi_nash, hj_nash⟩
  have h1 := hi_nash task1
  have h2 := hj_nash task2
  simp only [pairwiseUtility_task1_task1, pairwiseUtility_task2_task1,
    pairwiseUtility_task2_task2, pairwiseUtility_task1_task2] at h1 h2
  linarith

/-- First regime of the bimatrix coordination game: when `θ_1 - θ_2 < -bimatrixThreshold G i j`,
`(task1, task1)` is the unique pure-strategy Nash equilibrium. -/
theorem bimatrixNashSet_eq_singleton_task1_of_lt {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hj : 0 < G.degree j)
    (hθ : θ 0 - θ 1 < -bimatrixThreshold G i j) :
    bimatrixNashSet G θ i j = {(task1, task1)} := by
  have hmax : (0 : ℝ) < max (G.degree i : ℝ) (G.degree j : ℝ) :=
    lt_max_of_lt_left (Nat.cast_pos.mpr hi)
  have hpos : 0 < bimatrixThreshold G i j := div_pos (Nat.cast_pos.mpr hN) hmax
  ext ⟨a_i, a_j⟩
  rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;>
    rcases eq_task1_or_eq_task2 a_j with rfl | rfl
  · simp only [Set.mem_singleton_iff, iff_true]
    rw [task1_task1_mem_bimatrixNashSet_iff G θ hN hi hj]
    linarith
  · simp [task1_task2_notMem_bimatrixNashSet G θ hi hj]
  · simp [task2_task1_notMem_bimatrixNashSet G θ hi hj]
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, task2_ne_task1, and_self, iff_false]
    rw [task2_task2_mem_bimatrixNashSet_iff G θ hN hi hj]
    linarith

/-- Second regime of the bimatrix coordination game: when
`-bimatrixThreshold G i j ≤ θ_1 - θ_2 ≤ bimatrixThreshold G i j`, both `(task1, task1)` and
`(task2, task2)` are pure-strategy Nash equilibria. -/
theorem bimatrixNashSet_eq_pair_of_mem_Icc {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hj : 0 < G.degree j)
    (hlo : -bimatrixThreshold G i j ≤ θ 0 - θ 1)
    (hhi : θ 0 - θ 1 ≤ bimatrixThreshold G i j) :
    bimatrixNashSet G θ i j = {(task1, task1), (task2, task2)} := by
  ext ⟨a_i, a_j⟩
  rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;>
    rcases eq_task1_or_eq_task2 a_j with rfl | rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact (task1_task1_mem_bimatrixNashSet_iff G θ hN hi hj).mpr hhi
  · simp [task1_task2_notMem_bimatrixNashSet G θ hi hj]
  · simp [task2_task1_notMem_bimatrixNashSet G θ hi hj]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
    exact (task2_task2_mem_bimatrixNashSet_iff G θ hN hi hj).mpr hlo

/-- Third regime of the bimatrix coordination game: when `bimatrixThreshold G i j < θ_1 - θ_2`,
`(task2, task2)` is the unique pure-strategy Nash equilibrium. -/
theorem bimatrixNashSet_eq_singleton_task2_of_gt {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hj : 0 < G.degree j)
    (hθ : bimatrixThreshold G i j < θ 0 - θ 1) :
    bimatrixNashSet G θ i j = {(task2, task2)} := by
  have hmax : (0 : ℝ) < max (G.degree i : ℝ) (G.degree j : ℝ) :=
    lt_max_of_lt_left (Nat.cast_pos.mpr hi)
  have hpos : 0 < bimatrixThreshold G i j := div_pos (Nat.cast_pos.mpr hN) hmax
  ext ⟨a_i, a_j⟩
  rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;>
    rcases eq_task1_or_eq_task2 a_j with rfl | rfl
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, task1_ne_task2, and_self, iff_false]
    rw [task1_task1_mem_bimatrixNashSet_iff G θ hN hi hj]
    linarith
  · simp [task1_task2_notMem_bimatrixNashSet G θ hi hj]
  · simp [task2_task1_notMem_bimatrixNashSet G θ hi hj]
  · simp only [Set.mem_singleton_iff, iff_true]
    rw [task2_task2_mem_bimatrixNashSet_iff G θ hN hi hj]
    linarith

/-- First regime of the bimatrix coordination game with the literal threshold
`bimatrixThresholdMin` when agents `i` and `j` have equal degree. -/
theorem bimatrixNashSet_eq_singleton_task1_of_lt_min {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hdeg : G.degree i = G.degree j)
    (hθ : θ 0 - θ 1 < -bimatrixThresholdMin G i j) :
    bimatrixNashSet G θ i j = {(task1, task1)} := by
  rw [bimatrixThresholdMin_eq_bimatrixThreshold G hdeg] at hθ
  exact bimatrixNashSet_eq_singleton_task1_of_lt G θ hN hi (hdeg ▸ hi) hθ

/-- Second regime of the bimatrix coordination game with the literal threshold
`bimatrixThresholdMin` when agents `i` and `j` have equal degree. -/
theorem bimatrixNashSet_eq_pair_of_mem_Icc_min {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hdeg : G.degree i = G.degree j)
    (hlo : -bimatrixThresholdMin G i j ≤ θ 0 - θ 1)
    (hhi : θ 0 - θ 1 ≤ bimatrixThresholdMin G i j) :
    bimatrixNashSet G θ i j = {(task1, task1), (task2, task2)} := by
  rw [bimatrixThresholdMin_eq_bimatrixThreshold G hdeg] at hlo hhi
  exact bimatrixNashSet_eq_pair_of_mem_Icc G θ hN hi (hdeg ▸ hi) hlo hhi

/-- Third regime of the bimatrix coordination game with the literal threshold
`bimatrixThresholdMin` when agents `i` and `j` have equal degree. -/
theorem bimatrixNashSet_eq_singleton_task2_of_gt_min {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (θ : Fin 2 → ℝ) {i j : Fin N}
    (hN : 0 < N) (hi : 0 < G.degree i) (hdeg : G.degree i = G.degree j)
    (hθ : bimatrixThresholdMin G i j < θ 0 - θ 1) :
    bimatrixNashSet G θ i j = {(task2, task2)} := by
  rw [bimatrixThresholdMin_eq_bimatrixThreshold G hdeg] at hθ
  exact bimatrixNashSet_eq_singleton_task2_of_gt G θ hN hi (hdeg ▸ hi) hθ

/-- On a connected `K`-regular graph with `1 < N`, the three regimes of Proposition 1 hold with
the printed threshold `bimatrixThresholdMin`. -/
theorem bimatrixNashSet_regular_regimes {N K : ℕ} (hN : 1 < N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) (hreg : G.IsRegularOfDegree K)
    (θ : Fin 2 → ℝ) (i j : Fin N) :
    (θ 0 - θ 1 < -bimatrixThresholdMin G i j →
      bimatrixNashSet G θ i j = {(task1, task1)}) ∧
    (-bimatrixThresholdMin G i j ≤ θ 0 - θ 1 ∧ θ 0 - θ 1 ≤ bimatrixThresholdMin G i j →
      bimatrixNashSet G θ i j = {(task1, task1), (task2, task2)}) ∧
    (bimatrixThresholdMin G i j < θ 0 - θ 1 →
      bimatrixNashSet G θ i j = {(task2, task2)}) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have hi : 0 < G.degree i := degree_pos_of_connected hN hG i
  have hdeg : G.degree i = G.degree j := (hreg i).trans (hreg j).symm
  exact ⟨bimatrixNashSet_eq_singleton_task1_of_lt_min G θ hN0 hi hdeg,
    fun ⟨hlo, hhi⟩ ↦ bimatrixNashSet_eq_pair_of_mem_Icc_min G θ hN0 hi hdeg hlo hhi,
    bimatrixNashSet_eq_singleton_task2_of_gt_min G θ hN0 hi hdeg⟩

/-- Non-vacuity witness of the regular-graph bimatrix coordination regimes on `fig1RegularGraph`
(`N = 10`, `K = 4`, threshold `L_{ij} = 5 / 2`). -/
theorem fig1RegularGraph_bimatrixNashSet_witness :
    bimatrixNashSet fig1RegularGraph ![0, 3] 0 1 = {(task1, task1)} ∧
    bimatrixNashSet fig1RegularGraph ![1, 0] 0 1 = {(task1, task1), (task2, task2)} ∧
    bimatrixNashSet fig1RegularGraph ![3, 0] 0 1 = {(task2, task2)} := by
  have hreg := bimatrixNashSet_regular_regimes (by decide : 1 < 10) fig1RegularGraph
    fig1RegularGraph_connected fig1RegularGraph_isRegularOfDegree
  have hL : bimatrixThresholdMin fig1RegularGraph 0 1 = 5 / 2 := by
    rw [bimatrixThresholdMin_eq_of_isRegularOfDegree fig1RegularGraph
      fig1RegularGraph_isRegularOfDegree]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine (hreg ![0, 3] 0 1).1 ?_
    rw [hL]
    norm_num
  · refine (hreg ![1, 0] 0 1).2.1 ⟨?_, ?_⟩ <;>
    · rw [hL]
      norm_num
  · refine (hreg ![3, 0] 0 1).2.2 ?_
    rw [hL]
    norm_num

@[simp]
theorem pathGraph3_bimatrixThresholdMin_zero_one :
    bimatrixThresholdMin pathGraph3 0 1 = 3 := by
  simp [bimatrixThresholdMin_def]

@[simp]
theorem pathGraph3_bimatrixThreshold_zero_one :
    bimatrixThreshold pathGraph3 0 1 = 3 / 2 := by
  simp [bimatrixThreshold_def]

/-- Counterexample showing that on a connected graph with `1 < N` and unequal degrees (`N = 3`,
agents `0` and `1` in `pathGraph3` with degrees `1` and `2`), `θ_1 - θ_2 = 2` lies in
`[-L_{01}, L_{01}] = [-3, 3]` where `L_{01} = N / min(|N_0|, |N_1|)`, yet the pure-strategy Nash
equilibrium set is `{(task2, task2)}` rather than `{(task1, task1), (task2, task2)}`. -/
theorem exists_connected_bimatrixNashSet_ne_of_bimatrixThresholdMin :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (θ : Fin 2 → ℝ) (i j : Fin 3),
      G.Connected ∧ G.Adj i j ∧
      -bimatrixThresholdMin G i j ≤ θ 0 - θ 1 ∧
      θ 0 - θ 1 ≤ bimatrixThresholdMin G i j ∧
      bimatrixNashSet G θ i j = {(task2, task2)} ∧
      bimatrixNashSet G θ i j ≠ {(task1, task1), (task2, task2)} := by
  refine ⟨pathGraph3, instDecidableRelPathGraph3Adj, ![2, 0], 0, 1,
    pathGraph3_connected, by decide, ?_, ?_, ?_, ?_⟩
  · simp [pathGraph3_bimatrixThresholdMin_zero_one]
    norm_num
  · simp [pathGraph3_bimatrixThresholdMin_zero_one]
    norm_num
  · apply bimatrixNashSet_eq_singleton_task2_of_gt pathGraph3 ![2, 0] (by decide)
      (by simp) (by simp)
    simp [pathGraph3_bimatrixThreshold_zero_one]
    norm_num
  · rw [bimatrixNashSet_eq_singleton_task2_of_gt pathGraph3 ![2, 0] (by decide)
      (by simp) (by simp) (by simp [pathGraph3_bimatrixThreshold_zero_one]; norm_num)]
    intro h
    have hmem : (task1, task1) ∈ ({(task2, task2)} : Set (TaskId × TaskId)) := by
      rw [h]
      simp
    simp at hmem

/-! ### Section 3: Standard Gaussian CDF Expectation Symmetry (Lemma 1) -/

/-- For any centered Gaussian law `N(0, v)`, the expected value of `Φ(W)` equals `1 / 2`. -/
theorem integral_stdNormalCdf_gaussianReal_zero (v : ℝ≥0) :
    ∫ w, stdNormalCdf w ∂gaussianReal 0 v = 1 / 2 := by
  have hmap : (gaussianReal (0 : ℝ) v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hsymm : ∫ w, stdNormalCdf w ∂gaussianReal 0 v =
      ∫ w, stdNormalCdf (-w) ∂gaussianReal 0 v := by
    conv_lhs => rw [← hmap]
    rw [integral_map measurable_neg.aemeasurable measurable_stdNormalCdf.aestronglyMeasurable]
  have hneg : ∫ w, stdNormalCdf (-w) ∂gaussianReal 0 v =
      1 - ∫ w, stdNormalCdf w ∂gaussianReal 0 v := by
    simp_rw [stdNormalCdf_neg]
    rw [integral_sub (integrable_const (1 : ℝ)) (integrable_stdNormalCdf_gaussianReal 0 v),
      integral_const, probReal_univ, one_smul]
  linarith

/-- For any centered Gaussian law `N(0, v)`, the expected value of `Φ(-W)` equals `1 / 2`. -/
theorem integral_stdNormalCdf_neg_gaussianReal (v : ℝ≥0) :
    ∫ w, stdNormalCdf (-w) ∂gaussianReal 0 v = 1 / 2 := by
  have hneg : ∫ w, stdNormalCdf (-w) ∂gaussianReal 0 v =
      1 - ∫ w, stdNormalCdf w ∂gaussianReal 0 v := by
    simp_rw [stdNormalCdf_neg]
    rw [integral_sub (integrable_const (1 : ℝ)) (integrable_stdNormalCdf_gaussianReal 0 v),
      integral_const, probReal_univ, one_smul]
  rw [hneg, integral_stdNormalCdf_gaussianReal_zero v]
  norm_num

/-- **Lemma 1** (Section V, Equations (29)–(31)): If `W ∼ N(0, 1)`, then `E[Φ(W)] = 1 / 2`. -/
theorem integral_stdNormalCdf_gaussianReal_zero_one :
    ∫ w, stdNormalCdf w ∂gaussianReal 0 1 = 1 / 2 :=
  integral_stdNormalCdf_gaussianReal_zero 1

end Papers.arxiv_2212_10968
