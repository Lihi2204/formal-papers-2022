module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08187.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Basic

/-!
# General Approximation Ratios and Metric Transfer (Sections 2.1–2.2)

This module formalizes Sections 2.1 and 2.2 of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Metric structure of `d^{max}` (`main.tex:418-420`)**: `dmaxDist`, `dmaxPseudoMetricSpace`,
  `dmax_eq_zero_iff`, and `costMax_eq_weightCost_dmaxDist` show that replacing uncertain distances
  by worst-case pairwise distances produces a genuine metric instance (after separating identical
  singleton sets via `SeparationQuotient`).
- **Observation 1 (`main.tex:404-409`)**: `observation_geometric_median_unbounded` proves that
  Algorithm 1 using geometric medians has unbounded approximation ratio `1 / ε`, even in `ℝ`.
- **Theorem 1 (`thm:approx`, `main.tex:422-436`)**: `theorem_approx_transfer` transfers any
  `ρ₁`-approximation for the `d^{max}` deterministic counterpart and any graph-class bound
  `c^{max}(G) ≤ ρ₂ c(G)` to a `ρ₁ ρ₂`-approximation for `ROBUST-Π`.
- **Lemma 1 (`lem:triangle`, `main.tex:517-530`)**: `lemma_ptolemaic_triangle` proves
  `d(O, A) ≤ d(O, B) + d(O, C)` in any Ptolemaic space whenever `d(B, C) ≥ max(d(A, B), d(A, C))`.
- **Theorem 3 (`thm:constant_ratio_general`, `main.tex:535-565`)**:
  `theorem_constant_ratio_ptolemaic` proves `c^{max}(G) ≤ 4 c(G)` in any Ptolemaic space.
- **Example 1 (`example:nonptolemaic`, `main.tex:581-596`)**: `NonPtolemaicPoint` constructs the
  4-point metric space `{A, B, C, O}` refuting Lemma 1 and showing Lemma 2 is tight.
- **Lemma 2 (`lem:triangle_any_distance`, `main.tex:599-611`)**: `lemma_triangle_any_distance`
  proves `d(O, A) ≤ (3/2) (d(O, B) + d(O, C))` in any metric space.
- **Theorem 4 (`thm:constant_ratio_non_pto`, `main.tex:616-633`)**:
  `theorem_constant_ratio_general_metric` proves `c^{max}(G) ≤ 9 c(G)` in any metric space.
- **Theorem 2 (`thm:approx:gnl`, `main.tex:488-494`)**: `theorem_approx_general_ptolemaic` and
  `theorem_approx_general` combine Theorem 1 with Theorems 3 and 4 to give `4 ρ₁` and `9 ρ₁`.
-/

public section

namespace Papers.arxiv_2206_08187

/-! ### 1. Metric Space Induced by Worst-Case Pairwise Distances (Section 2.1) -/

section DmaxMetric

variable {V M : Type*}

/-- Worst-case pairwise distance on vertices `V`: `0` on the diagonal and `dmax U i j` for
distinct vertices `i ≠ j` (`main.tex:418-420`). -/
noncomputable def dmaxDist [PseudoMetricSpace M] (U : V → Finset M) (i j : V) : ℝ := by
  classical
  exact if i = j then 0 else dmax U i j

/-- `dmaxDist U` vanishes on the diagonal. -/
@[simp]
theorem dmaxDist_self [PseudoMetricSpace M] (U : V → Finset M) (i : V) :
    dmaxDist U i i = 0 := by
  classical
  simp [dmaxDist]

/-- For distinct vertices `i ≠ j`, `dmaxDist U i j = dmax U i j`. -/
theorem dmaxDist_of_ne [PseudoMetricSpace M] (U : V → Finset M) {i j : V} (hij : i ≠ j) :
    dmaxDist U i j = dmax U i j := by
  classical
  simp [dmaxDist, hij]

/-- Symmetry of `dmaxDist`. -/
theorem dmaxDist_comm [PseudoMetricSpace M] (U : V → Finset M) (i j : V) :
    dmaxDist U i j = dmaxDist U j i := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [dmaxDist, hij, hji, dmax_comm]

/-- Triangle inequality for `dmaxDist` when every uncertainty set `U k` is nonempty. -/
theorem dmaxDist_triangle [PseudoMetricSpace M] {U : V → Finset M} (hU : ∀ k, (U k).Nonempty)
    (i j k : V) : dmaxDist U i k ≤ dmaxDist U i j + dmaxDist U j k := by
  classical
  by_cases hik : i = k
  · subst hik
    rw [dmaxDist_self]
    by_cases hij : i = j
    · subst hij; simp
    · rw [dmaxDist_of_ne U hij, dmaxDist_of_ne U (Ne.symm hij)]
      exact add_nonneg (dmax_nonneg U i j) (dmax_nonneg U j i)
  · by_cases hij : i = j
    · subst hij; simp [dmaxDist_self]
    · by_cases hjk : j = k
      · subst hjk; simp [dmaxDist_self]
      · rw [dmaxDist_of_ne U hik, dmaxDist_of_ne U hij, dmaxDist_of_ne U hjk]
        obtain ⟨x, hx, z, hz, hxz⟩ := exists_dmax_attained U (hU i) (hU k)
        obtain ⟨y, hy⟩ := hU j
        calc dmax U i k = dist x z := hxz.symm
          _ ≤ dist x y + dist y z := dist_triangle x y z
          _ ≤ dmax U i j + dmax U j k := add_le_add (dist_le_dmax hx hy) (dist_le_dmax hy hz)

/-- The pseudometric space on `V` induced by `dmaxDist U` (when every `U i` is nonempty).
Taking `SeparationQuotient` yields the genuine metric space `(M', d')` of `main.tex:418-420`,
whose quotient identifies vertices with identical singleton uncertainty sets. -/
@[instance_reducible]
noncomputable def dmaxPseudoMetricSpace [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ k, (U k).Nonempty) : PseudoMetricSpace V where
  dist := dmaxDist U
  dist_self := dmaxDist_self U
  dist_comm := dmaxDist_comm U
  dist_triangle := dmaxDist_triangle hU

/-- In a metric space `(M, d)`, `dmax U i j = 0` holds if and only if `U i` and `U j` are the same
singleton (`main.tex:419`). -/
theorem dmax_eq_zero_iff [MetricSpace M] {U : V → Finset M} {i j : V}
    (hi : (U i).Nonempty) (hj : (U j).Nonempty) :
    dmax U i j = 0 ↔ ∃ x : M, U i = {x} ∧ U j = {x} := by
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := hi
    refine ⟨x, ?_, ?_⟩
    · ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        obtain ⟨y, hy⟩ := hj
        have hay : dist a y = 0 :=
          le_antisymm (h0 ▸ dist_le_dmax ha hy) dist_nonneg
        have hxy : dist x y = 0 :=
          le_antisymm (h0 ▸ dist_le_dmax hx hy) dist_nonneg
        rw [dist_eq_zero] at hay hxy
        exact hay.trans hxy.symm
      · rintro rfl; exact hx
    · ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb
        have hxb : dist x b = 0 :=
          le_antisymm (h0 ▸ dist_le_dmax hx hb) dist_nonneg
        exact (dist_eq_zero.mp hxb).symm
      · rintro rfl
        obtain ⟨y, hy⟩ := hj
        have hxy : dist b y = 0 :=
          le_antisymm (h0 ▸ dist_le_dmax hx hy) dist_nonneg
        rw [dist_eq_zero.mp hxy]
        exact hy
  · rintro ⟨x, hUi, hUj⟩
    apply le_antisymm _ (dmax_nonneg U i j)
    rw [dmax_le_iff hi hj]
    intro a ha b hb
    rw [hUi, Finset.mem_singleton] at ha
    rw [hUj, Finset.mem_singleton] at hb
    simp [ha, hb]

/-- `costMax U G` equals the deterministic edge cost of `G` under the metric `dmaxDist U`
(so `min_{G ∈ 𝒢} c^{max}(G)` is an instance of the deterministic problem `Π`,
`main.tex:420`). -/
theorem costMax_eq_weightCost_dmaxDist [Fintype V] [PseudoMetricSpace M] (U : V → Finset M)
    (G : SimpleGraph V) :
    costMax U G = weightCost (dmaxDist U) (dmaxDist_comm U) id G := by
  classical
  rw [costMax_eq_sum, weightCost_eq_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (by simpa [SimpleGraph.mem_edgeFinset] using he)
    simp [dmaxDist_of_ne U hij]

end DmaxMetric

/-! ### 2. Observation 1: Geometric Median Heuristic Has Unbounded Ratio (`main.tex:404-409`) -/

section GeometricMedianCounterexample

private def gmEdge12 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))}

private def gmEdge23 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((1 : Fin 3), (2 : Fin 3))}

private noncomputable def gmUncertainty (ε : ℝ) : Fin 3 → Finset ℝ
  | ⟨0, _⟩ => {ε}
  | ⟨1, _⟩ => {0}
  | ⟨2, _⟩ => {-1, 0, 1}

private theorem gmUncertainty_nonempty (ε : ℝ) (i : Fin 3) : (gmUncertainty ε i).Nonempty := by
  fin_cases i <;> simp [gmUncertainty]

private theorem gm_unique_median (ε : ℝ) (u : Fin 3 → ℝ)
    (hgm : ∀ i, IsGeometricMedian (gmUncertainty ε i) (u i)) :
    u 0 = ε ∧ u 1 = 0 ∧ u 2 = 0 := by
  have h0 : u 0 = ε := by
    have hm := ((isGeometricMedian_iff _ _).mp (hgm 0)).1
    simpa [gmUncertainty] using hm
  have h1 : u 1 = 0 := by
    have hm := ((isGeometricMedian_iff _ _).mp (hgm 1)).1
    simpa [gmUncertainty] using hm
  have h2 : u 2 = 0 := by
    obtain ⟨hmem, hmin⟩ := (isGeometricMedian_iff _ _).mp (hgm 2)
    have hle := hmin 0 (by simp [gmUncertainty])
    have hcases : u 2 = -1 ∨ u 2 = 0 ∨ u 2 = 1 := by
      simpa [gmUncertainty] using hmem
    have hsum0 : ∑ y ∈ ({-1, 0, 1} : Finset ℝ), dist (0 : ℝ) y = 2 := by
      rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      norm_num [Real.dist_eq]
    rcases hcases with hu | hu | hu
    · exfalso
      have hgm2 : gmUncertainty ε 2 = {-1, 0, 1} := rfl
      rw [hgm2, hu, hsum0] at hle
      have hsum1 : ∑ y ∈ ({-1, 0, 1} : Finset ℝ), dist (-1 : ℝ) y = 3 := by
        rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
          Finset.sum_singleton]
        norm_num [Real.dist_eq]
      linarith
    · exact hu
    · exfalso
      have hgm2 : gmUncertainty ε 2 = {-1, 0, 1} := rfl
      rw [hgm2, hu, hsum0] at hle
      have hsum1 : ∑ y ∈ ({-1, 0, 1} : Finset ℝ), dist (1 : ℝ) y = 3 := by
        rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
          Finset.sum_singleton]
        norm_num [Real.dist_eq]
      linarith
  exact ⟨h0, h1, h2⟩

private theorem gm_median_is_valid (ε : ℝ) :
    ∀ i, IsGeometricMedian (gmUncertainty ε i) (![ε, 0, 0] i) := by
  intro i
  rw [isGeometricMedian_iff]
  fin_cases i
  · refine ⟨by simp [gmUncertainty], fun x hx ↦ ?_⟩
    simp only [gmUncertainty, Finset.mem_singleton] at hx
    simp [hx]
  · refine ⟨by simp [gmUncertainty], fun x hx ↦ ?_⟩
    simp only [gmUncertainty, Finset.mem_singleton] at hx
    simp [hx]
  · refine ⟨by simp [gmUncertainty], fun x hx ↦ ?_⟩
    have hcases : x = -1 ∨ x = 0 ∨ x = 1 := by simpa [gmUncertainty] using hx
    have hgm2 : gmUncertainty ε 2 = {-1, 0, 1} := rfl
    have hval2 : (![ε, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    have hsum0 : ∑ y ∈ ({-1, 0, 1} : Finset ℝ), dist (0 : ℝ) y = 2 := by
      rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      norm_num [Real.dist_eq]
    rw [show gmUncertainty ε ((fun i : Fin 3 ↦ i) ⟨2, by omega⟩) = {-1, 0, 1} from hgm2,
      show (![ε, 0, 0] : Fin 3 → ℝ) ((fun i : Fin 3 ↦ i) ⟨2, by omega⟩) = 0 from hval2, hsum0]
    rcases hcases with rfl | rfl | rfl
    · rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      norm_num [Real.dist_eq]
    · rw [hsum0]
    · rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      norm_num [Real.dist_eq]

private theorem gm_robustCost_edge12 {ε : ℝ} (hε : 0 < ε) :
    robustCost (gmUncertainty ε) gmEdge12 = ε := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  apply le_antisymm
  · rw [robustCost_le_iff (gmUncertainty_nonempty ε)]
    intro u hu
    rw [show gmEdge12 = SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))} from rfl,
      graphCost_edge_eq u hne]
    have h0 : u 0 = ε := by simpa [gmUncertainty] using (isRealization_iff _ _).mp hu 0
    have h1 : u 1 = 0 := by simpa [gmUncertainty] using (isRealization_iff _ _).mp hu 1
    rw [h0, h1, Real.dist_eq, sub_zero, abs_of_pos hε]
  · let u : Fin 3 → ℝ := ![ε, 0, 0]
    have hu : IsRealization (gmUncertainty ε) u :=
      (isRealization_iff _ _).mpr fun i ↦
        ((isGeometricMedian_iff _ _).mp (gm_median_is_valid ε i)).1
    calc ε = dist (u 0) (u 1) := by
            simp [u, abs_of_pos hε]
      _ = graphCost u gmEdge12 := (graphCost_edge_eq u hne).symm
      _ ≤ robustCost (gmUncertainty ε) gmEdge12 := graphCost_le_robustCost hu gmEdge12

private theorem gm_robustCost_edge23 (ε : ℝ) :
    robustCost (gmUncertainty ε) gmEdge23 = 1 := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  apply le_antisymm
  · rw [robustCost_le_iff (gmUncertainty_nonempty ε)]
    intro u hu
    rw [show gmEdge23 = SimpleGraph.fromEdgeSet {s((1 : Fin 3), (2 : Fin 3))} from rfl,
      graphCost_edge_eq u hne]
    have h1 : u 1 = 0 := by simpa [gmUncertainty] using (isRealization_iff _ _).mp hu 1
    have h2 : u 2 = -1 ∨ u 2 = 0 ∨ u 2 = 1 := by
      simpa [gmUncertainty] using (isRealization_iff _ _).mp hu 2
    rw [h1]
    rcases h2 with h2 | h2 | h2 <;> norm_num [h2, Real.dist_eq]
  · let u : Fin 3 → ℝ := ![ε, 0, 1]
    have hu : IsRealization (gmUncertainty ε) u := (isRealization_iff _ _).mpr fun i ↦ by
      fin_cases i <;> simp [u, gmUncertainty]
    calc (1 : ℝ) = dist (u 1) (u 2) := by norm_num [u, Real.dist_eq]
      _ = graphCost u gmEdge23 := (graphCost_edge_eq u hne).symm
      _ ≤ robustCost (gmUncertainty ε) gmEdge23 := graphCost_le_robustCost hu gmEdge23

/-- **Observation 1 (`main.tex:404-409`)**: For the single-edge subgraph problem on `3` vertices in
the 1-dimensional Euclidean space `ℝ`, the geometric-median heuristic (Algorithm 1 with
`u^* = u^{gm}`) has arbitrarily large approximation ratio `c(e^{gm}) / OPT = 1 / ε` for every
`ε > 0`. -/
theorem observation_geometric_median_unbounded (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Fin 3 → Finset ℝ) (e₁₂ e₂₃ : SimpleGraph (Fin 3)),
      (∀ i, (U i).Nonempty) ∧
      (∃ u_gm : Fin 3 → ℝ,
        (∀ i, IsGeometricMedian (U i) (u_gm i)) ∧
        (∀ u : Fin 3 → ℝ, (∀ i, IsGeometricMedian (U i) (u i)) → u = u_gm) ∧
        graphCost u_gm e₂₃ = 0 ∧ graphCost u_gm e₁₂ = ε) ∧
      robustCost U e₁₂ = ε ∧
      robustCost U e₂₃ = 1 ∧
      robustCost U e₂₃ / robustCost U e₁₂ = 1 / ε := by
  refine ⟨gmUncertainty ε, gmEdge12, gmEdge23,
    gmUncertainty_nonempty ε, ?_, gm_robustCost_edge12 hε, gm_robustCost_edge23 ε, ?_⟩
  · refine ⟨![ε, 0, 0], gm_median_is_valid ε, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨h0, h1, h2⟩ := gm_unique_median ε u hu
      funext i
      fin_cases i <;> simp [h0, h1, h2]
    · rw [show gmEdge23 = SimpleGraph.fromEdgeSet {s((1 : Fin 3), (2 : Fin 3))} from rfl,
        graphCost_edge_eq _ (by decide : (1 : Fin 3) ≠ 2)]
      simp
    · rw [show gmEdge12 = SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))} from rfl,
        graphCost_edge_eq _ (by decide : (0 : Fin 3) ≠ 1)]
      simp [abs_of_pos hε]
  · rw [gm_robustCost_edge12 hε, gm_robustCost_edge23 ε]

end GeometricMedianCounterexample

/-! ### 3. Theorem 1: Approximation Transfer via `d^{max}` (`thm:approx`, `main.tex:422-436`) -/

section ApproxTransfer

/-- **Theorem 1 (`thm:approx`, `main.tex:422-436`)**: If `G` is a `ρ₁`-approximate solution to the
deterministic `d^{max}` counterpart (`Algorithm 2`), and `c^{max}(H) ≤ ρ₂ c(H)` for every feasible
subgraph `H ∈ P.feasible`, then `G` is a `(ρ₁ * ρ₂)`-approximate solution to `ROBUST-Π`. -/
theorem theorem_approx_transfer {V M : Type*} [Fintype V] [PseudoMetricSpace M]
    (P : SubgraphOptProblem V) {U : V → Finset M} (hU : ∀ i, (U i).Nonempty)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) {G : SimpleGraph V}
    (hG : IsCostMaxApprox P U ρ₁ G)
    (hbound : ∀ H ∈ P.feasible, costMax U H ≤ ρ₂ * robustCost U H) :
    IsRobustApprox P U (ρ₁ * ρ₂) G := by
  obtain ⟨hGmem, hGopt⟩ := (isCostMaxApprox_iff P U ρ₁ G).mp hG
  rw [isRobustApprox_iff]
  refine ⟨hGmem, fun H hH ↦ ?_⟩
  calc robustCost U G
      ≤ costMax U G := robustCost_le_costMax hU G
    _ ≤ ρ₁ * costMax U H := hGopt H hH
    _ ≤ ρ₁ * (ρ₂ * robustCost U H) := mul_le_mul_of_nonneg_left (hbound H hH) hρ₁
    _ = (ρ₁ * ρ₂) * robustCost U H := (mul_assoc ρ₁ ρ₂ _).symm

end ApproxTransfer

/-! ### 4. Section 2.2: General Graphs — Ptolemaic (`4`) and Arbitrary (`9`) Metric Spaces -/

section GeneralGraphs

variable {V M : Type*}

/-- **Lemma 1 (`lem:triangle`, `main.tex:517-530`)**: In a Ptolemaic pseudometric space `(M, d)`,
if `d(B, C) ≥ max(d(A, B), d(A, C))`, then `d(O, A) ≤ d(O, B) + d(O, C)` for every `O : M`. -/
theorem lemma_ptolemaic_triangle [PseudoMetricSpace M] (hpto : IsPtolemaic M)
    {a b c : M} (hbc : max (dist a b) (dist a c) ≤ dist b c) (o : M) :
    dist o a ≤ dist o b + dist o c := by
  have hab : dist a b ≤ dist b c := (le_max_left _ _).trans hbc
  have hac : dist a c ≤ dist b c := (le_max_right _ _).trans hbc
  rcases eq_or_lt_of_le (dist_nonneg (x := b) (y := c)) with hzero | hpos
  · have hab0 : dist a b = 0 := le_antisymm (hab.trans hzero.symm.le) dist_nonneg
    have htri : dist o a ≤ dist o b + dist a b := by
      simpa [dist_comm] using dist_triangle o b a
    linarith [dist_nonneg (x := o) (y := c)]
  · have hpt := (isPtolemaic_iff M).mp hpto o b a c
    have hmul : dist o a * dist b c ≤ dist b c * (dist o b + dist o c) := by
      have h1 : dist o b * dist a c ≤ dist o b * dist b c :=
        mul_le_mul_of_nonneg_left hac dist_nonneg
      have h2 : dist b a * dist o c ≤ dist b c * dist o c :=
        mul_le_mul_of_nonneg_right (by simpa [dist_comm] using hab) dist_nonneg
      linarith
    have hmul' : dist o a * dist b c ≤ (dist o b + dist o c) * dist b c := by linarith
    exact le_of_mul_le_mul_right hmul' hpos

/-- **Lemma 2 (`lem:triangle_any_distance`, `main.tex:599-611`)**: In any pseudometric space
`(M, d)`, if `d(B, C) ≥ max(d(A, B), d(A, C))`, then
`d(O, A) ≤ (3 / 2) * (d(O, B) + d(O, C))` for every `O : M`. -/
theorem lemma_triangle_any_distance [PseudoMetricSpace M]
    {a b c : M} (hbc : max (dist a b) (dist a c) ≤ dist b c) (o : M) :
    dist o a ≤ (3 / 2 : ℝ) * (dist o b + dist o c) := by
  have hab : dist a b ≤ dist b c := (le_max_left _ _).trans hbc
  have hac : dist a c ≤ dist b c := (le_max_right _ _).trans hbc
  have h1 : dist o a ≤ dist o b + dist a b := by
    simpa [dist_comm] using dist_triangle o b a
  have h2 : dist o a ≤ dist o c + dist a c := by
    simpa [dist_comm] using dist_triangle o c a
  have h3 : dist b c ≤ dist o b + dist o c := by
    simpa [dist_comm b o] using dist_triangle b o c
  linarith

/-- Every nonempty finite set `S ⊆ M` contains a diameter pair `(u₁, u₂)` satisfying
`max (dist x u₁) (dist x u₂) ≤ dist u₁ u₂` for all `x ∈ S`. -/
theorem exists_diameter_pair [PseudoMetricSpace M] {S : Finset M} (hS : S.Nonempty) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∀ x ∈ S, max (dist x u₁) (dist x u₂) ≤ dist u₁ u₂ := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hEq⟩ := exists_maxWeightPair_attained dist hS hS
  refine ⟨u₁, hu₁, u₂, hu₂, fun x hx ↦ max_le ?_ ?_⟩
  · rw [hEq]; exact le_maxWeightPair hx hu₁
  · rw [hEq]; exact le_maxWeightPair hx hu₂

private theorem sum_bool_pair_avg [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (g : Bool → Bool → ℝ) :
    4 * (∑ b : V → Bool, g (b i) (b j)) =
      (Fintype.card (V → Bool) : ℝ) *
        (g false false + g false true + g true false + g true true) := by
  let S := {v : V // v ≠ i ∧ v ≠ j}
  let e : (V → Bool) ≃ Bool × Bool × (S → Bool) :=
    { toFun := fun b ↦ (b i, b j, fun v ↦ b v.1)
      invFun := fun ⟨bi, bj, rest⟩ v ↦
        if hv : v = i then bi
        else if hv' : v = j then bj
        else rest ⟨v, hv, hv'⟩
      left_inv := fun b ↦ by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp
        · by_cases hvj : v = j
          · subst hvj; simp [hvi]
          · simp [hvi, hvj]
      right_inv := fun ⟨bi, bj, rest⟩ ↦ by
        refine Prod.ext (by simp) (Prod.ext (by simp [hij.symm]) ?_)
        funext ⟨v, hvi, hvj⟩
        simp [hvi, hvj] }
  have hsum : ∑ b : V → Bool, g (b i) (b j) =
      ∑ p : Bool × Bool × (S → Bool), g p.1 p.2.1 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hcard : Fintype.card (V → Bool) = 4 * Fintype.card (S → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : Bool,
      ∑ y : Bool × (S → Bool), g a y.1 =
        (Fintype.card (S → Bool) : ℝ) * (g a false + g a true) := by
    intro a
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_bool]
    ring
  simp only [hinner, Fintype.sum_bool]
  rw [hcard]
  push_cast
  ring

/-- Shared probabilistic-method reduction for Theorems 3 and 4: choosing each vertex location
uniformly from a two-point diameter pair `(u₁ i, u₂ i)` yields
`α * c^{max}(G) ≤ 4 * c(G)` whenever every edge satisfies the four-term lower bound with factor
`α`. -/
private theorem costMax_le_of_two_point_bound [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (u₁ u₂ : V → M) (hu₁ : IsRealization U u₁) (hu₂ : IsRealization U u₂)
    (G : SimpleGraph V) {α : ℝ}
    (hpair : ∀ i j, G.Adj i j →
      α * dmax U i j ≤
        dist (u₁ i) (u₁ j) + dist (u₁ i) (u₂ j) + dist (u₂ i) (u₁ j) + dist (u₂ i) (u₂ j)) :
    α * costMax U G ≤ 4 * robustCost U G := by
  classical
  let f : (V → Bool) → V → M := fun b v ↦ if b v then u₂ v else u₁ v
  have hf : ∀ b, IsRealization U (f b) := fun b ↦ (isRealization_iff _ _).mpr fun v ↦ by
    dsimp [f]
    split_ifs
    · exact (isRealization_iff _ _).mp hu₂ v
    · exact (isRealization_iff _ _).mp hu₁ v
  have havg := avg_graphCost_le_robustCost f hf G
  have hcard_pos : (0 : ℝ) < Fintype.card (V → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have h4avg : 4 * (∑ b : V → Bool, graphCost (f b) G) ≤
      4 * ((Fintype.card (V → Bool) : ℝ) * robustCost U G) := by
    have hmul := (div_le_iff₀ hcard_pos).mp havg
    linarith
  have hswap : 4 * (∑ b : V → Bool, graphCost (f b) G) =
      ∑ e ∈ G.edgeFinset, 4 * ∑ b : V → Bool, sym2Weight dist dist_comm (f b) e := by
    simp only [graphCost_eq_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hlower : (Fintype.card (V → Bool) : ℝ) * (α * costMax U G) ≤
      4 * (∑ b : V → Bool, graphCost (f b) G) := by
    rw [hswap, costMax_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := by simpa [SimpleGraph.mem_edgeFinset] using he
      have hij : i ≠ j := G.ne_of_adj hadj
      have hterm := sum_bool_pair_avg hij (fun bi bj ↦
        dist (if bi then u₂ i else u₁ i) (if bj then u₂ j else u₁ j))
      simp only [Bool.false_eq_true, ↓reduceIte, sym2Weight_mk, Sym2.lift_mk] at hterm ⊢
      have hpe : α * dmax U i j ≤
          dist (u₁ i) (u₁ j) + dist (u₁ i) (u₂ j) + dist (u₂ i) (u₁ j) + dist (u₂ i) (u₂ j) :=
        hpair i j hadj
      rw [show (∑ b : V → Bool, dist (f b i) (f b j)) =
          ∑ b : V → Bool, dist (if b i then u₂ i else u₁ i) (if b j then u₂ j else u₁ j) from rfl,
        hterm]
      exact mul_le_mul_of_nonneg_left hpe hcard_pos.le
  have hfinal : (Fintype.card (V → Bool) : ℝ) * (α * costMax U G) ≤
      (Fintype.card (V → Bool) : ℝ) * (4 * robustCost U G) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hcard_pos

/-- **Theorem 3 (`thm:constant_ratio_general`, `main.tex:535-565`)**: For any finite graph `G`
with finite nonempty uncertainty sets in a Ptolemaic pseudometric space `(M, d)`,
`c^{max}(G) ≤ 4 c(G)`. -/
theorem theorem_constant_ratio_ptolemaic [Fintype V] [PseudoMetricSpace M]
    (hpto : IsPtolemaic M) {U : V → Finset M} (hU : ∀ i, (U i).Nonempty)
    (G : SimpleGraph V) :
    costMax U G ≤ 4 * robustCost U G := by
  classical
  have hdiam : ∀ i : V, ∃ u₁ ∈ U i, ∃ u₂ ∈ U i,
      ∀ x ∈ U i, max (dist x u₁) (dist x u₂) ≤ dist u₁ u₂ :=
    fun i ↦ exists_diameter_pair (hU i)
  let u₁ : V → M := fun i ↦ (hdiam i).choose
  let u₂ : V → M := fun i ↦ (hdiam i).choose_spec.2.choose
  have hu₁ : IsRealization U u₁ := (isRealization_iff _ _).mpr fun i ↦ (hdiam i).choose_spec.1
  have hu₂ : IsRealization U u₂ :=
    (isRealization_iff _ _).mpr fun i ↦ (hdiam i).choose_spec.2.choose_spec.1
  have hd : ∀ i x, x ∈ U i → max (dist x (u₁ i)) (dist x (u₂ i)) ≤ dist (u₁ i) (u₂ i) :=
    fun i ↦ (hdiam i).choose_spec.2.choose_spec.2
  have hbound := costMax_le_of_two_point_bound u₁ u₂ hu₁ hu₂ G (α := 1) fun i j _ ↦ by
    obtain ⟨xi, hxi, xj, hxj, hEq⟩ := exists_dmax_attained U (hU i) (hU j)
    have h1 : dist (u₁ i) xj ≤ dist (u₁ i) (u₁ j) + dist (u₁ i) (u₂ j) :=
      lemma_ptolemaic_triangle hpto (hd j xj hxj) (u₁ i)
    have h2 : dist (u₂ i) xj ≤ dist (u₂ i) (u₁ j) + dist (u₂ i) (u₂ j) :=
      lemma_ptolemaic_triangle hpto (hd j xj hxj) (u₂ i)
    have h3 : dist xj xi ≤ dist xj (u₁ i) + dist xj (u₂ i) :=
      lemma_ptolemaic_triangle hpto (hd i xi hxi) xj
    rw [dist_comm xj xi, dist_comm xj (u₁ i), dist_comm xj (u₂ i), hEq] at h3
    linarith
  simpa using hbound

/-- **Theorem 4 (`thm:constant_ratio_non_pto`, `main.tex:616-633`)**: For any finite graph `G`
with finite nonempty uncertainty sets in an arbitrary pseudometric space `(M, d)`,
`c^{max}(G) ≤ 9 c(G)`. -/
theorem theorem_constant_ratio_general_metric [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty)
    (G : SimpleGraph V) :
    costMax U G ≤ 9 * robustCost U G := by
  classical
  have hdiam : ∀ i : V, ∃ u₁ ∈ U i, ∃ u₂ ∈ U i,
      ∀ x ∈ U i, max (dist x u₁) (dist x u₂) ≤ dist u₁ u₂ :=
    fun i ↦ exists_diameter_pair (hU i)
  let u₁ : V → M := fun i ↦ (hdiam i).choose
  let u₂ : V → M := fun i ↦ (hdiam i).choose_spec.2.choose
  have hu₁ : IsRealization U u₁ := (isRealization_iff _ _).mpr fun i ↦ (hdiam i).choose_spec.1
  have hu₂ : IsRealization U u₂ :=
    (isRealization_iff _ _).mpr fun i ↦ (hdiam i).choose_spec.2.choose_spec.1
  have hd : ∀ i x, x ∈ U i → max (dist x (u₁ i)) (dist x (u₂ i)) ≤ dist (u₁ i) (u₂ i) :=
    fun i ↦ (hdiam i).choose_spec.2.choose_spec.2
  have hbound := costMax_le_of_two_point_bound u₁ u₂ hu₁ hu₂ G (α := (4 / 9 : ℝ)) fun i j _ ↦ by
    obtain ⟨xi, hxi, xj, hxj, hEq⟩ := exists_dmax_attained U (hU i) (hU j)
    have h1 : dist (u₁ i) xj ≤ (3 / 2 : ℝ) * (dist (u₁ i) (u₁ j) + dist (u₁ i) (u₂ j)) :=
      lemma_triangle_any_distance (hd j xj hxj) (u₁ i)
    have h2 : dist (u₂ i) xj ≤ (3 / 2 : ℝ) * (dist (u₂ i) (u₁ j) + dist (u₂ i) (u₂ j)) :=
      lemma_triangle_any_distance (hd j xj hxj) (u₂ i)
    have h3 : dist xj xi ≤ (3 / 2 : ℝ) * (dist xj (u₁ i) + dist xj (u₂ i)) :=
      lemma_triangle_any_distance (hd i xi hxi) xj
    rw [dist_comm xj xi, dist_comm xj (u₁ i), dist_comm xj (u₂ i), hEq] at h3
    linarith
  linarith

/-- **Theorem 2 (Ptolemaic case, `thm:approx:gnl`, `main.tex:488-494`)**: Using a
`ρ₁`-approximation for the `d^{max}` deterministic counterpart in Algorithm 2 yields a
`4 ρ₁`-approximation for `ROBUST-Π` in any Ptolemaic metric space. -/
theorem theorem_approx_general_ptolemaic [Fintype V] [PseudoMetricSpace M]
    (hpto : IsPtolemaic M) (P : SubgraphOptProblem V) {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    {G : SimpleGraph V} (hG : IsCostMaxApprox P U ρ₁ G) :
    IsRobustApprox P U (4 * ρ₁) G := by
  rw [mul_comm]
  exact theorem_approx_transfer P hU hρ₁ hG fun H _ ↦
    theorem_constant_ratio_ptolemaic hpto hU H

/-- **Theorem 2 (general metric case, `thm:approx:gnl`, `main.tex:488-494`)**: Using a
`ρ₁`-approximation for the `d^{max}` deterministic counterpart in Algorithm 2 yields a
`9 ρ₁`-approximation for `ROBUST-Π` in any metric space. -/
theorem theorem_approx_general [Fintype V] [PseudoMetricSpace M]
    (P : SubgraphOptProblem V) {U : V → Finset M} (hU : ∀ i, (U i).Nonempty)
    {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) {G : SimpleGraph V} (hG : IsCostMaxApprox P U ρ₁ G) :
    IsRobustApprox P U (9 * ρ₁) G := by
  rw [mul_comm]
  exact theorem_approx_transfer P hU hρ₁ hG fun H _ ↦
    theorem_constant_ratio_general_metric hU H

end GeneralGraphs

/-! ### 5. Example 1: Four-Point Non-Ptolemaic Metric Space (`main.tex:581-596`) -/

section NonPtolemaicExample

/-- The four points `{A, B, C, O}` of Example 1 (`example:nonptolemaic`, `main.tex:581-596`). -/
inductive NonPtolemaicPoint : Type
  /-- Point `A`. -/
  | A
  /-- Point `B`. -/
  | B
  /-- Point `C`. -/
  | C
  /-- Point `O`. -/
  | O
  deriving DecidableEq

/-- The distance function of Example 1 (`main.tex:584-594`): `1` between distinct points in
`{A, B, C}`, `1/2` between `O` and `B` or `C`, and `3/2` between `O` and `A`. -/
noncomputable def nonPtolemaicDist : NonPtolemaicPoint → NonPtolemaicPoint → ℝ
  | .A, .A => 0
  | .B, .B => 0
  | .C, .C => 0
  | .O, .O => 0
  | .A, .B | .B, .A | .A, .C | .C, .A | .B, .C | .C, .B => 1
  | .O, .B | .B, .O | .O, .C | .C, .O => 1 / 2
  | .O, .A | .A, .O => 3 / 2

private theorem nonPtolemaicDist_self (x : NonPtolemaicPoint) : nonPtolemaicDist x x = 0 := by
  cases x <;> rfl

private theorem nonPtolemaicDist_comm (x y : NonPtolemaicPoint) :
    nonPtolemaicDist x y = nonPtolemaicDist y x := by
  cases x <;> cases y <;> rfl

private theorem nonPtolemaicDist_triangle (x y z : NonPtolemaicPoint) :
    nonPtolemaicDist x z ≤ nonPtolemaicDist x y + nonPtolemaicDist y z := by
  cases x <;> cases y <;> cases z <;> norm_num [nonPtolemaicDist]

private theorem nonPtolemaicDist_eq_zero {x y : NonPtolemaicPoint}
    (h : nonPtolemaicDist x y = 0) : x = y := by
  cases x <;> cases y <;> first | rfl | (norm_num [nonPtolemaicDist] at h)

/-- Metric space structure on `NonPtolemaicPoint` (`example:nonptolemaic`, `main.tex:581-596`). -/
noncomputable instance instMetricSpaceNonPtolemaicPoint : MetricSpace NonPtolemaicPoint where
  dist := nonPtolemaicDist
  dist_self := by exact nonPtolemaicDist_self
  dist_comm := by exact nonPtolemaicDist_comm
  dist_triangle := by exact nonPtolemaicDist_triangle
  eq_of_dist_eq_zero := by exact nonPtolemaicDist_eq_zero

/-- **Example 1 (`example:nonptolemaic`, `main.tex:581-596`)**: On `NonPtolemaicPoint`, triangle
`A, B, C` satisfies `d(B, C) ≥ max(d(A, B), d(A, C))`, while
`d(O, A) = (3/2) * (d(O, B) + d(O, C)) > d(O, B) + d(O, C)`, refuting Lemma 1 in non-Ptolemaic
metric spaces and showing Lemma 2 is tight. -/
theorem example_nonptolemaic :
    max (dist NonPtolemaicPoint.A NonPtolemaicPoint.B)
        (dist NonPtolemaicPoint.A NonPtolemaicPoint.C) ≤
      dist NonPtolemaicPoint.B NonPtolemaicPoint.C ∧
    dist NonPtolemaicPoint.O NonPtolemaicPoint.A =
      (3 / 2 : ℝ) * (dist NonPtolemaicPoint.O NonPtolemaicPoint.B +
        dist NonPtolemaicPoint.O NonPtolemaicPoint.C) ∧
    dist NonPtolemaicPoint.O NonPtolemaicPoint.B + dist NonPtolemaicPoint.O NonPtolemaicPoint.C <
      dist NonPtolemaicPoint.O NonPtolemaicPoint.A ∧
    ¬ IsPtolemaic NonPtolemaicPoint := by
  have hdist : ∀ x y : NonPtolemaicPoint, dist x y = nonPtolemaicDist x y := fun _ _ ↦ rfl
  have h1 : max (dist NonPtolemaicPoint.A NonPtolemaicPoint.B)
      (dist NonPtolemaicPoint.A NonPtolemaicPoint.C) ≤
      dist NonPtolemaicPoint.B NonPtolemaicPoint.C := by
    simp only [hdist]; norm_num [nonPtolemaicDist]
  have h2 : dist NonPtolemaicPoint.O NonPtolemaicPoint.A =
      (3 / 2 : ℝ) * (dist NonPtolemaicPoint.O NonPtolemaicPoint.B +
        dist NonPtolemaicPoint.O NonPtolemaicPoint.C) := by
    simp only [hdist]; norm_num [nonPtolemaicDist]
  have h3 : dist NonPtolemaicPoint.O NonPtolemaicPoint.B +
      dist NonPtolemaicPoint.O NonPtolemaicPoint.C <
      dist NonPtolemaicPoint.O NonPtolemaicPoint.A := by
    simp only [hdist]; norm_num [nonPtolemaicDist]
  refine ⟨h1, h2, h3, fun hpto ↦ ?_⟩
  have hle := lemma_ptolemaic_triangle hpto h1 NonPtolemaicPoint.O
  linarith

end NonPtolemaicExample

end Papers.arxiv_2206_08187
