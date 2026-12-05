module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Vadim
   Zverovich, "Weighted domination models and randomized heuristics", arXiv:2203.00799v2,
   https://arxiv.org/abs/2203.00799. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Weighted

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Preliminaries, Rescaling, and Zero-Weight Reduction for Weighted Domination

Formalization of Section 1 (*Introduction*) of Lukas Dijkstra, Andrei Gagarin, and Vadim
Zverovich, *"Weighted domination models and randomized heuristics"* (`arXiv:2203.00799v2`).

## Main declarations

- **Basic domination and weight inequalities**:
  `Papers.arxiv_2203_00799.weightedDominationNumber_le_minCardWeightedDominationNumber`,
  `Papers.arxiv_2203_00799.minWeight_le_aveWeight_le_maxWeight`,
  `Papers.arxiv_2203_00799.dominationNumber_eq_weightedDominationNumber_const_one`,
  `Papers.arxiv_2203_00799.dominationNumber_eq_minCardWeightedDominationNumber_const_one`.
- **Maximization-to-minimization rescaling**:
  `Papers.arxiv_2203_00799.rescaledMaxToMinWeight`,
  `Papers.arxiv_2203_00799.rescaledMaxToMinWeight_mem_Icc`,
  `Papers.arxiv_2203_00799.subsetWeight_rescaledMaxToMinWeight`,
  `Papers.arxiv_2203_00799.subsetWeight_eq_maxWeight_mul_sub_rescaled`,
  `Papers.arxiv_2203_00799.maxCardWeightedDominationNumber`,
  `Papers.arxiv_2203_00799.exists_isDominatingSet_card_eq_maxCardWeightedDominationNumber`,
  `Papers.arxiv_2203_00799.maxCardWeightedDominationNumber_eq_rescaled`,
  `Papers.arxiv_2203_00799.isMax_subsetWeight_iff_isMin_rescaledMaxToMinWeight`,
  `Papers.arxiv_2203_00799.isMaxMinDomSet_iff_isMinRescaledDomSet`.
- **Zero-weight reduction, monotonicity, and counterexample**:
  `Papers.arxiv_2203_00799.zeroWeightSet`,
  `Papers.arxiv_2203_00799.zeroWeightReducedSets`,
  `Papers.arxiv_2203_00799.zeroWeightReducedDominationNumber`,
  `Papers.arxiv_2203_00799.zeroWeightReduction_eq`,
  `Papers.arxiv_2203_00799.zeroWeightReduction_isLeast`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_le_induce_sdiff_closedNeighborFinset`,
  `Papers.arxiv_2203_00799.zeroWeightRemoval_counterexample`.
- **Classic unweighted bounds**:
  `Papers.arxiv_2203_00799.alonSpencer_unweighted`,
  `Papers.arxiv_2203_00799.caroRoditty_unweighted`.
- **Concrete joint-satisfiability witnesses**:
  `Papers.arxiv_2203_00799.preliminaries_witness_top_fin_two`,
  `Papers.arxiv_2203_00799.preliminaries_witness_pathGraph_three`.

## Source correspondence

Corresponds to `DGZ_weighted_dom_arxiv_v2.tex`, Section 1 (*Introduction*):
- Subsection 1.1 (*Basic notions, notation, and motivation*):
  - Line 177 ($\gamma_w(G) \le \gamma_w^*(G)$):
    `weightedDominationNumber_le_minCardWeightedDominationNumber`.
  - Line 189 ($w_{\min} \le w_{\mathrm{ave}} \le w_{\max}$): `minWeight_le_aveWeight_le_maxWeight`.
  - Lines 207–223 (maximization-to-minimization rescaling $\psi_i = 1 - \alpha w_i$ with
    $\alpha = 1/w_{\max}$): `rescaledMaxToMinWeight`, `rescaledMaxToMinWeight_mem_Icc`,
    `subsetWeight_rescaledMaxToMinWeight`, `subsetWeight_eq_maxWeight_mul_sub_rescaled`,
    `maxCardWeightedDominationNumber`, `maxCardWeightedDominationNumber_eq_rescaled`,
    `isMax_subsetWeight_iff_isMin_rescaledMaxToMinWeight`,
    `isMaxMinDomSet_iff_isMinRescaledDomSet`.
  - Line 224 (and Section 2, line 330): `zeroWeightReduction_eq`,
    `zeroWeightReduction_isLeast`, `weightedDominationNumber_le_induce_sdiff_closedNeighborFinset`,
    and `zeroWeightRemoval_counterexample`.
- Subsection 1.2 (*Related results and complexity issues*):
  - Theorem 1 (Alon–Spencer bound): `alonSpencer_unweighted`.
  - Theorem 2 (Caro–Roditty bound): `caroRoditty_unweighted`.
  - Line 267 (unit-weight specialization):
    `dominationNumber_eq_weightedDominationNumber_const_one`,
    `dominationNumber_eq_minCardWeightedDominationNumber_const_one`.

See `README.md` (`## Formalization Notes`) for details on the zero-weight vertex and
closed-neighborhood removal counterexample and sharp reduction.
-/

@[expose] public section

namespace Papers.arxiv_2203_00799

/-! ### 1. Basic Weighted Domination and Extremal Weight Inequalities -/

section BasicInequalities

/-- Unconstrained minimum weighted domination never exceeds minimum-cardinality weighted
domination: $\gamma_w(G) \le \gamma_w^*(G)$. -/
theorem weightedDominationNumber_le_minCardWeightedDominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w ≤ G.minCardWeightedDominationNumber w :=
  SimpleGraph.weightedDominationNumber_le_minCardWeightedDominationNumber G w

/-- Ordering of minimum, average, and maximum vertex weights on a nonempty finite vertex set:
$w_{\min} \le w_{\mathrm{ave}} \le w_{\max}$. -/
theorem minWeight_le_aveWeight_le_maxWeight {V : Type*} [Fintype V] [Nonempty V] (w : V → ℝ) :
    SimpleGraph.minWeight w ≤ SimpleGraph.aveWeight w ∧
      SimpleGraph.aveWeight w ≤ SimpleGraph.maxWeight w :=
  ⟨SimpleGraph.minWeight_le_aveWeight w, SimpleGraph.aveWeight_le_maxWeight w⟩

/-- The domination number of a finite simple graph equals its unconstrained weighted domination
number under unit weights. -/
theorem dominationNumber_eq_weightedDominationNumber_const_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.dominationNumber : ℝ) = G.weightedDominationNumber (fun _ ↦ (1 : ℝ)) :=
  (SimpleGraph.weightedDominationNumber_const_one G).symm

/-- The domination number equals the minimum-cardinality weighted domination number under unit
weights. -/
theorem dominationNumber_eq_minCardWeightedDominationNumber_const_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.dominationNumber : ℝ) = G.minCardWeightedDominationNumber (fun _ ↦ (1 : ℝ)) :=
  (SimpleGraph.minCardWeightedDominationNumber_const_one G).symm

end BasicInequalities

/-! ### 2. Maximization-to-Minimization Rescaling -/

section MaxToMinRescaling

variable {V : Type*} [Fintype V]

/-- Rescaled vertex weight $\psi_v = 1 - \alpha w(v)$ with $\alpha = 1 / w_{\max}$ used to convert
maximizing total weight over minimum-cardinality dominating sets into minimizing total weight. -/
noncomputable def rescaledMaxToMinWeight [Nonempty V] (w : V → ℝ) (v : V) : ℝ :=
  1 - (1 / SimpleGraph.maxWeight w) * w v

/-- Definitional expansion of `rescaledMaxToMinWeight`. -/
theorem rescaledMaxToMinWeight_def [Nonempty V] (w : V → ℝ) :
    rescaledMaxToMinWeight w = fun v ↦ 1 - (1 / SimpleGraph.maxWeight w) * w v := rfl

/-- Pointwise evaluation of `rescaledMaxToMinWeight`. -/
@[simp, grind =]
theorem rescaledMaxToMinWeight_apply [Nonempty V] (w : V → ℝ) (v : V) :
    rescaledMaxToMinWeight w v = 1 - (1 / SimpleGraph.maxWeight w) * w v := rfl

/-- When all vertex weights are nonnegative and $w_{\max} > 0$, the scaled weights
$\alpha w(v) = (1 / w_{\max}) w(v)$ lie in $[0, 1]$. -/
theorem scaledWeight_mem_Icc [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hmax : 0 < SimpleGraph.maxWeight w) (v : V) :
    (1 / SimpleGraph.maxWeight w) * w v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (div_nonneg zero_le_one hmax.le) (hw v), ?_⟩
  rw [one_div_mul_eq_div, div_le_one hmax]
  exact SimpleGraph.le_maxWeight w v

/-- When all vertex weights are nonnegative and $w_{\max} > 0$, every rescaled weight
$\psi(v) = 1 - (1 / w_{\max}) w(v)$ lies in $[0, 1]$. -/
theorem rescaledMaxToMinWeight_mem_Icc [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hmax : 0 < SimpleGraph.maxWeight w) (v : V) :
    rescaledMaxToMinWeight w v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := scaledWeight_mem_Icc hw hmax v
  exact ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩

/-- On any vertex finset `X` of cardinality `G.dominationNumber`, the rescaled weight is
$\gamma(G) - (1 / w_{\max})\, w(X)$. -/
theorem subsetWeight_rescaledMaxToMinWeight [Nonempty V] (G : SimpleGraph V) (w : V → ℝ)
    {X : Finset V} (hc : X.card = G.dominationNumber) :
    SimpleGraph.subsetWeight (rescaledMaxToMinWeight w) X =
      (G.dominationNumber : ℝ) - (1 / SimpleGraph.maxWeight w) * SimpleGraph.subsetWeight w X := by
  rw [SimpleGraph.subsetWeight_def, SimpleGraph.subsetWeight_def]
  simp_rw [rescaledMaxToMinWeight_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, hc, Finset.mul_sum]

/-- Inversion of the rescaling identity: when $w_{\max} > 0$ and $|X| = \gamma(G)$,
$w(X) = w_{\max} \bigl(\gamma(G) - \psi(X)\bigr)$. -/
theorem subsetWeight_eq_maxWeight_mul_sub_rescaled [Nonempty V] (G : SimpleGraph V) {w : V → ℝ}
    (hmax : 0 < SimpleGraph.maxWeight w) {X : Finset V} (hc : X.card = G.dominationNumber) :
    SimpleGraph.subsetWeight w X =
      SimpleGraph.maxWeight w *
        ((G.dominationNumber : ℝ) - SimpleGraph.subsetWeight (rescaledMaxToMinWeight w) X) := by
  rw [subsetWeight_rescaledMaxToMinWeight G w hc]
  have hne : SimpleGraph.maxWeight w ≠ 0 := hmax.ne'
  field_simp [hne]
  ring

/-- The **maximum-weight minimum-cardinality domination value**: the maximum of `subsetWeight w D`
over all dominating finsets `D` of minimum cardinality `G.dominationNumber`. -/
noncomputable def maxCardWeightedDominationNumber (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  ((G.dominatingSetsOfCard G.dominationNumber).image (SimpleGraph.subsetWeight w)).max'
    (G.dominatingSetsOfCard_dominationNumber_nonempty.image (SimpleGraph.subsetWeight w))

/-- Definitional expansion of `maxCardWeightedDominationNumber`. -/
theorem maxCardWeightedDominationNumber_def (G : SimpleGraph V) (w : V → ℝ) :
    maxCardWeightedDominationNumber G w =
      (let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
       ((G.dominatingSetsOfCard G.dominationNumber).image (SimpleGraph.subsetWeight w)).max'
         (G.dominatingSetsOfCard_dominationNumber_nonempty.image (SimpleGraph.subsetWeight w))) :=
  rfl

/-- Any minimum-cardinality dominating set `D` has weight at most
`maxCardWeightedDominationNumber G w`. -/
theorem le_maxCardWeightedDominationNumber_of_isDominatingSet_card_eq {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hc : D.card = G.dominationNumber)
    (w : V → ℝ) :
    SimpleGraph.subsetWeight w D ≤ maxCardWeightedDominationNumber G w := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  rw [maxCardWeightedDominationNumber_def]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨D, (G.mem_dominatingSetsOfCard G.dominationNumber D).mpr ⟨hD, hc⟩, rfl⟩)

/-- Every finite simple graph admits a minimum-cardinality dominating finset attaining
`maxCardWeightedDominationNumber G w`. -/
theorem exists_isDominatingSet_card_eq_maxCardWeightedDominationNumber
    (G : SimpleGraph V) (w : V → ℝ) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
      SimpleGraph.subsetWeight w D = maxCardWeightedDominationNumber G w := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  have hmem := Finset.max'_mem
    ((G.dominatingSetsOfCard G.dominationNumber).image (SimpleGraph.subsetWeight w))
    (G.dominatingSetsOfCard_dominationNumber_nonempty.image (SimpleGraph.subsetWeight w))
  obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hdom, hcard⟩ := (G.mem_dominatingSetsOfCard G.dominationNumber D).mp hD
  exact ⟨D, hdom, hcard, hEq⟩

/-- To bound `maxCardWeightedDominationNumber G w` from above by `c`, it suffices to check
`subsetWeight w D ≤ c` on every minimum-cardinality dominating finset `D`. -/
theorem maxCardWeightedDominationNumber_le_of_forall {G : SimpleGraph V} {w : V → ℝ} {c : ℝ}
    (h : ∀ D : Finset V, G.IsDominatingSet (D : Set V) → D.card = G.dominationNumber →
      SimpleGraph.subsetWeight w D ≤ c) :
    maxCardWeightedDominationNumber G w ≤ c := by
  obtain ⟨D, hD, hc, hEq⟩ := exists_isDominatingSet_card_eq_maxCardWeightedDominationNumber G w
  exact hEq ▸ h D hD hc

/-- Minimum-cardinality min-weight domination never exceeds minimum-cardinality max-weight
domination. -/
theorem minCardWeightedDominationNumber_le_maxCardWeightedDominationNumber (G : SimpleGraph V)
    (w : V → ℝ) :
    G.minCardWeightedDominationNumber w ≤ maxCardWeightedDominationNumber G w := by
  obtain ⟨D, hD, hc, hEq⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  exact hEq ▸ le_maxCardWeightedDominationNumber_of_isDominatingSet_card_eq hD hc w

/-- At constant weight `c`, `maxCardWeightedDominationNumber G (fun _ ↦ c)` equals
`(G.dominationNumber : ℝ) * c`. -/
@[simp]
theorem maxCardWeightedDominationNumber_const (G : SimpleGraph V) (c : ℝ) :
    maxCardWeightedDominationNumber G (fun _ ↦ c) = (G.dominationNumber : ℝ) * c := by
  obtain ⟨D, _, hc, hEq⟩ :=
    exists_isDominatingSet_card_eq_maxCardWeightedDominationNumber G (fun _ ↦ c)
  rw [← hEq, SimpleGraph.subsetWeight_const, hc]

/-- At unit weight `1`, `maxCardWeightedDominationNumber` recovers `(G.dominationNumber : ℝ)`. -/
theorem maxCardWeightedDominationNumber_const_one (G : SimpleGraph V) :
    maxCardWeightedDominationNumber G (fun _ ↦ (1 : ℝ)) = (G.dominationNumber : ℝ) := by
  simp only [maxCardWeightedDominationNumber_const, mul_one]

/-- Exact duality between maximum-weight and rescaled minimum-weight minimum-cardinality
domination when $w_{\max} > 0$. -/
theorem maxCardWeightedDominationNumber_eq_rescaled [Nonempty V] (G : SimpleGraph V) {w : V → ℝ}
    (hmax : 0 < SimpleGraph.maxWeight w) :
    maxCardWeightedDominationNumber G w =
      SimpleGraph.maxWeight w *
        ((G.dominationNumber : ℝ) -
          G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w)) := by
  refine le_antisymm ?_ ?_
  · refine maxCardWeightedDominationNumber_le_of_forall fun D hD hc ↦ ?_
    rw [subsetWeight_eq_maxWeight_mul_sub_rescaled G hmax hc]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hmax.le
    exact G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hD hc
      (rescaledMaxToMinWeight w)
  · obtain ⟨D, hD, hc, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
        (rescaledMaxToMinWeight w)
    rw [← hEq, ← subsetWeight_eq_maxWeight_mul_sub_rescaled G hmax hc]
    exact le_maxCardWeightedDominationNumber_of_isDominatingSet_card_eq hD hc w

/-- When $w_{\max} > 0$, a finset `X` of cardinality `G.dominationNumber` achieves
`maxCardWeightedDominationNumber G w` if and only if it achieves
`G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w)`. -/
theorem isMax_subsetWeight_iff_isMin_rescaledMaxToMinWeight [Nonempty V] (G : SimpleGraph V)
    {w : V → ℝ} (hmax : 0 < SimpleGraph.maxWeight w) {X : Finset V}
    (hc : X.card = G.dominationNumber) :
    SimpleGraph.subsetWeight w X = maxCardWeightedDominationNumber G w ↔
      SimpleGraph.subsetWeight (rescaledMaxToMinWeight w) X =
        G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) := by
  rw [subsetWeight_eq_maxWeight_mul_sub_rescaled G hmax hc,
    maxCardWeightedDominationNumber_eq_rescaled G hmax]
  constructor <;> intro h
  · have hsub :
        (G.dominationNumber : ℝ) - SimpleGraph.subsetWeight (rescaledMaxToMinWeight w) X =
          (G.dominationNumber : ℝ) -
            G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) :=
      mul_left_cancel₀ hmax.ne' h
    linarith
  · rw [h]

/-- When $w_{\max} > 0$, a minimum-size dominating set maximizes `w(X)` if and only if it minimizes
the rescaled weight $\psi(X)$. -/
theorem isMaxMinDomSet_iff_isMinRescaledDomSet [Nonempty V] (G : SimpleGraph V)
    {w : V → ℝ} (hmax : 0 < SimpleGraph.maxWeight w) (X : Finset V) :
    (G.IsDominatingSet (X : Set V) ∧ X.card = G.dominationNumber ∧
        SimpleGraph.subsetWeight w X = maxCardWeightedDominationNumber G w) ↔
      (G.IsDominatingSet (X : Set V) ∧ X.card = G.dominationNumber ∧
        SimpleGraph.subsetWeight (rescaledMaxToMinWeight w) X =
          G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w)) :=
  and_congr_right fun _ ↦
    ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (isMax_subsetWeight_iff_isMin_rescaledMaxToMinWeight G hmax hc).mp h⟩,
     fun ⟨hc, h⟩ ↦ ⟨hc, (isMax_subsetWeight_iff_isMin_rescaledMaxToMinWeight G hmax hc).mpr h⟩⟩

end MaxToMinRescaling

/-! ### 3. Zero-Weight Vertices, Sharp Reduction, and Counterexample -/

section ZeroWeightReduction

variable {V : Type*} [Fintype V]

/-- The finset `Z = {v ∈ V | w(v) = 0}` of zero-weight vertices under `w : V → ℝ`. -/
noncomputable def zeroWeightSet (w : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ w v = 0

/-- Definitional expansion of `zeroWeightSet`. -/
theorem zeroWeightSet_def (w : V → ℝ) :
    zeroWeightSet w = let _ : DecidablePred (fun v ↦ w v = 0) := Classical.decPred _;
      Finset.univ.filter fun v ↦ w v = 0 := by
  ext v; classical simp [zeroWeightSet]

/-- Membership characterization for `zeroWeightSet`. -/
@[simp, grind =]
theorem mem_zeroWeightSet (w : V → ℝ) (v : V) : v ∈ zeroWeightSet w ↔ w v = 0 := by
  classical simp [zeroWeightSet]

/-- Under nonnegative vertex weights, every vertex outside `zeroWeightSet w` has strictly
positive weight. -/
theorem pos_of_mem_sdiff_zeroWeightSet [DecidableEq V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {v : V}
    (hv : v ∈ Finset.univ \ zeroWeightSet w) : 0 < w v := by
  have hne : w v ≠ 0 := by
    intro hz
    exact (Finset.mem_sdiff.mp hv).2 ((mem_zeroWeightSet w v).mpr hz)
  exact lt_of_le_of_ne (hw v) (Ne.symm hne)

/-- The finset of candidate vertex subsets `S ⊆ V \ Z` whose closed neighborhood in `G` covers
`V \ N[Z]`, where `Z = zeroWeightSet w`. Notice that `S` may use vertices from `N(Z)`. -/
noncomputable def zeroWeightReducedSets [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    S ⊆ Finset.univ \ zeroWeightSet w ∧
      Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
        G.finsetClosedNeighborFinset S

/-- Definitional expansion of `zeroWeightReducedSets`. -/
theorem zeroWeightReducedSets_def [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    zeroWeightReducedSets G w =
      let _ : DecidablePred (fun S : Finset V ↦
        S ⊆ Finset.univ \ zeroWeightSet w ∧
          Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
            G.finsetClosedNeighborFinset S) := Classical.decPred _;
      Finset.univ.filter fun S : Finset V ↦
        S ⊆ Finset.univ \ zeroWeightSet w ∧
          Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
            G.finsetClosedNeighborFinset S := by
  ext S; classical simp [zeroWeightReducedSets]

/-- Membership characterization for `zeroWeightReducedSets`. -/
@[simp, grind =]
theorem mem_zeroWeightReducedSets [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) :
    S ∈ zeroWeightReducedSets G w ↔
      S ⊆ Finset.univ \ zeroWeightSet w ∧
        Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
          G.finsetClosedNeighborFinset S := by
  classical simp [zeroWeightReducedSets]

/-- `Finset.univ \ zeroWeightSet w` always belongs to `zeroWeightReducedSets G w`. -/
theorem sdiff_zeroWeightSet_mem_zeroWeightReducedSets [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) :
    Finset.univ \ zeroWeightSet w ∈ zeroWeightReducedSets G w := by
  rw [mem_zeroWeightReducedSets]
  refine ⟨Finset.Subset.rfl, fun u hu ↦ ?_⟩
  have huN : u ∉ G.finsetClosedNeighborFinset (zeroWeightSet w) := (Finset.mem_sdiff.mp hu).2
  have huZ : u ∉ zeroWeightSet w := fun h ↦
    huN ((G.mem_finsetClosedNeighborFinset (zeroWeightSet w) u).mpr (Or.inl h))
  exact (G.mem_finsetClosedNeighborFinset _ u).mpr
    (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huZ⟩))

/-- `zeroWeightReducedSets G w` is always nonempty. -/
theorem zeroWeightReducedSets_nonempty [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    (zeroWeightReducedSets G w).Nonempty :=
  ⟨Finset.univ \ zeroWeightSet w, sdiff_zeroWeightSet_mem_zeroWeightReducedSets G w⟩

/-- Minimum vertex weight over all sets `S ⊆ V \ Z` dominating `V \ N[Z]` in `G`. -/
noncomputable def zeroWeightReducedDominationNumber [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  ((zeroWeightReducedSets G w).image (SimpleGraph.subsetWeight w)).min'
    ((zeroWeightReducedSets_nonempty G w).image (SimpleGraph.subsetWeight w))

/-- Definitional expansion of `zeroWeightReducedDominationNumber`. -/
theorem zeroWeightReducedDominationNumber_def [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    zeroWeightReducedDominationNumber G w =
      (let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
       ((zeroWeightReducedSets G w).image (SimpleGraph.subsetWeight w)).min'
         ((zeroWeightReducedSets_nonempty G w).image (SimpleGraph.subsetWeight w))) := rfl

/-- Any candidate `S ∈ zeroWeightReducedSets G w` has weight at least
`zeroWeightReducedDominationNumber G w`. -/
theorem zeroWeightReducedDominationNumber_le [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    {S : Finset V} (hS : S ∈ zeroWeightReducedSets G w) :
    zeroWeightReducedDominationNumber G w ≤ SimpleGraph.subsetWeight w S := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  rw [zeroWeightReducedDominationNumber_def]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)

/-- Every finite simple graph admits a candidate `S ∈ zeroWeightReducedSets G w` attaining
`zeroWeightReducedDominationNumber G w`. -/
theorem exists_mem_zeroWeightReducedSets_weight_eq [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ S : Finset V, S ∈ zeroWeightReducedSets G w ∧
      SimpleGraph.subsetWeight w S = zeroWeightReducedDominationNumber G w := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  have hmem := Finset.min'_mem
    ((zeroWeightReducedSets G w).image (SimpleGraph.subsetWeight w))
    ((zeroWeightReducedSets_nonempty G w).image (SimpleGraph.subsetWeight w))
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨S, hS, hEq⟩

/-- Sharp zero-weight reduction theorem: `G.weightedDominationNumber w` equals the minimum of
`subsetWeight w S` over sets `S ⊆ V \ Z` dominating `V \ N[Z]` in `G` (possibly using vertices
from `N(Z)`). -/
theorem zeroWeightReduction_eq [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w = zeroWeightReducedDominationNumber G w := by
  let Z : Finset V := zeroWeightSet w
  have hZ_sum : SimpleGraph.subsetWeight w Z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ (mem_zeroWeightSet w z).mp hz
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hEq⟩ := exists_mem_zeroWeightReducedSets_weight_eq G w
    obtain ⟨hS_sub, hS_cov⟩ := (mem_zeroWeightReducedSets G w S).mp hS
    have hdisj : Disjoint S Z := by
      rw [Finset.disjoint_right]
      intro z hz hzS
      exact (Finset.mem_sdiff.mp (hS_sub hzS)).2 hz
    have hdom : G.IsDominatingSet ((S ∪ Z : Finset V) : Set V) := by
      rw [G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ, Finset.eq_univ_iff_forall]
      intro u
      by_cases hu : u ∈ G.finsetClosedNeighborFinset Z
      · rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu ⊢
        rcases hu with huZ | ⟨z, hz, hadj⟩
        · exact Or.inl (Finset.mem_union_right S huZ)
        · exact Or.inr ⟨z, Finset.mem_union_right S hz, hadj⟩
      · have huS := hS_cov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
        rw [SimpleGraph.mem_finsetClosedNeighborFinset] at huS ⊢
        rcases huS with huS | ⟨v, hvS, hadj⟩
        · exact Or.inl (Finset.mem_union_left Z huS)
        · exact Or.inr ⟨v, Finset.mem_union_left Z hvS, hadj⟩
    calc
      G.weightedDominationNumber w ≤ SimpleGraph.subsetWeight w (S ∪ Z) :=
        G.weightedDominationNumber_le_of_isDominatingSet hdom w
      _ = SimpleGraph.subsetWeight w S + SimpleGraph.subsetWeight w Z :=
        SimpleGraph.subsetWeight_union_disjoint w hdisj
      _ = zeroWeightReducedDominationNumber G w := by rw [hZ_sum, add_zero, hEq]
  · obtain ⟨D, hD, hEq⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber w
    let S : Finset V := D \ Z
    have hS_sub : S ⊆ Finset.univ \ Z := by
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
    have hS_cov : Finset.univ \ G.finsetClosedNeighborFinset Z ⊆
        G.finsetClosedNeighborFinset S := by
      intro u hu
      have huN : u ∉ G.finsetClosedNeighborFinset Z := (Finset.mem_sdiff.mp hu).2
      have huZ : u ∉ Z := fun h ↦
        huN ((G.mem_finsetClosedNeighborFinset Z u).mpr (Or.inl h))
      have hcov := (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D).mp hD
      have huD : u ∈ G.finsetClosedNeighborFinset D := by rw [hcov]; exact Finset.mem_univ u
      rw [SimpleGraph.mem_finsetClosedNeighborFinset] at huD ⊢
      rcases huD with huD | ⟨v, hvD, hadj⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨huD, huZ⟩)
      · have hvZ : v ∉ Z := fun hv ↦
          huN ((G.mem_finsetClosedNeighborFinset Z u).mpr (Or.inr ⟨v, hv, hadj⟩))
        exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvD, hvZ⟩, hadj⟩
    have hS_mem : S ∈ zeroWeightReducedSets G w :=
      (mem_zeroWeightReducedSets G w S).mpr ⟨hS_sub, hS_cov⟩
    have hD_split : SimpleGraph.subsetWeight w D = SimpleGraph.subsetWeight w S := by
      have hunion : S ∪ (D ∩ Z) = D := Finset.sdiff_union_inter D Z
      have hdisj : Disjoint S (D ∩ Z) := Finset.disjoint_sdiff_inter D Z
      have hinter_zero : SimpleGraph.subsetWeight w (D ∩ Z) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ (mem_zeroWeightSet w z).mp (Finset.mem_inter.mp hz).2
      calc
        SimpleGraph.subsetWeight w D = SimpleGraph.subsetWeight w (S ∪ (D ∩ Z)) := by rw [hunion]
        _ = SimpleGraph.subsetWeight w S + SimpleGraph.subsetWeight w (D ∩ Z) :=
          SimpleGraph.subsetWeight_union_disjoint w hdisj
        _ = SimpleGraph.subsetWeight w S := by rw [hinter_zero, add_zero]
    calc
      zeroWeightReducedDominationNumber G w ≤ SimpleGraph.subsetWeight w S :=
        zeroWeightReducedDominationNumber_le G w hS_mem
      _ = G.weightedDominationNumber w := by rw [← hD_split, hEq]

/-- `IsLeast` formulation of the sharp zero-weight reduction: `G.weightedDominationNumber w` is
the least weight among sets `S ⊆ V \ Z` dominating `V \ N[Z]` in `G`. -/
theorem zeroWeightReduction_isLeast [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) :
    IsLeast
      {r : ℝ | ∃ S : Finset V, S ⊆ Finset.univ \ zeroWeightSet w ∧
        Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
          G.finsetClosedNeighborFinset S ∧ r = SimpleGraph.subsetWeight w S}
      (G.weightedDominationNumber w) := by
  rw [zeroWeightReduction_eq G w]
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hEq⟩ := exists_mem_zeroWeightReducedSets_weight_eq G w
    obtain ⟨h1, h2⟩ := (mem_zeroWeightReducedSets G w S).mp hS
    exact ⟨S, h1, h2, hEq.symm⟩
  · rintro r ⟨S, h1, h2, rfl⟩
    exact zeroWeightReducedDominationNumber_le G w
      ((mem_zeroWeightReducedSets G w S).mpr ⟨h1, h2⟩)

/-- Monotonicity against induced-subgraph removal of `N[Z]`: the true weighted domination number
`γ_w(G)` never exceeds `γ_w(G[V \ N[Z]])`, where `Z = zeroWeightSet w`. -/
theorem weightedDominationNumber_le_induce_sdiff_closedNeighborFinset [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w ≤
      SimpleGraph.weightedDominationNumber
        (G.induce {v : V | v ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)})
        (fun v ↦ w v.1) := by
  let R : Set V := {v : V | v ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)}
  obtain ⟨D_H, hD_H, hEq⟩ :=
    (G.induce R).exists_isDominatingSet_weight_eq_weightedDominationNumber (fun v ↦ w v.1)
  let emb : ↥R ↪ V := Function.Embedding.subtype _
  let S : Finset V := D_H.map emb
  have hS_sub : S ⊆ Finset.univ \ zeroWeightSet w := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, fun hxZ ↦ x.2 ?_⟩
    exact (G.mem_finsetClosedNeighborFinset (zeroWeightSet w) x.1).mpr (Or.inl hxZ)
  have hS_cov : Finset.univ \ G.finsetClosedNeighborFinset (zeroWeightSet w) ⊆
      G.finsetClosedNeighborFinset S := by
    intro u hu
    have huR : u ∈ R := (Finset.mem_sdiff.mp hu).2
    let u' : ↥R := ⟨u, huR⟩
    rw [SimpleGraph.mem_finsetClosedNeighborFinset]
    by_cases hu'D : u' ∈ D_H
    · exact Or.inl (Finset.mem_map.mpr ⟨u', hu'D, rfl⟩)
    · obtain ⟨v', hv'D, hadj⟩ := hD_H u' hu'D
      exact Or.inr ⟨v'.1, Finset.mem_map.mpr ⟨v', hv'D, rfl⟩, hadj.symm⟩
  have hS_mem : S ∈ zeroWeightReducedSets G w :=
    (mem_zeroWeightReducedSets G w S).mpr ⟨hS_sub, hS_cov⟩
  calc
    G.weightedDominationNumber w = zeroWeightReducedDominationNumber G w :=
      zeroWeightReduction_eq G w
    _ ≤ SimpleGraph.subsetWeight w S := zeroWeightReducedDominationNumber_le G w hS_mem
    _ = SimpleGraph.subsetWeight (fun v ↦ w v.1) D_H := SimpleGraph.subsetWeight_map emb w D_H
    _ = (G.induce R).weightedDominationNumber (fun v ↦ w v.1) := hEq

private lemma pathGraph_three_minDegree : (SimpleGraph.pathGraph 3).minDegree = 1 := by
  have hdeg0 : (SimpleGraph.pathGraph 3).degree (0 : Fin 3) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  have hdeg_ge : ∀ v : Fin 3, 1 ≤ (SimpleGraph.pathGraph 3).degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  refine le_antisymm ?_ ?_
  · simpa [hdeg0] using (SimpleGraph.pathGraph 3).minDegree_le_degree (0 : Fin 3)
  · obtain ⟨v, hv⟩ := (SimpleGraph.pathGraph 3).exists_minimal_degree_vertex
    rw [hv]
    exact hdeg_ge v

private lemma pathGraph_three_dominationNumber :
    (SimpleGraph.pathGraph 3).dominationNumber = 1 := by
  have hdom1 :
      (SimpleGraph.pathGraph 3).IsDominatingSet (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u hu
    fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact absurd (by simp) hu
    · exact ⟨1, by simp, by decide⟩
  exact le_antisymm ((SimpleGraph.pathGraph 3).dominationNumber_le_of_isDominatingSet hdom1)
    (SimpleGraph.pathGraph 3).one_le_dominationNumber_of_nonempty

private lemma pathGraph_three_unique_minCard (D : Finset (Fin 3))
    (hD : (SimpleGraph.pathGraph 3).IsDominatingSet (D : Set (Fin 3))) (hc : D.card = 1) :
    D = {1} := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
  fin_cases v
  · exfalso
    obtain ⟨w, hw, hadj⟩ := hD 2 (by simp)
    obtain rfl : w = 0 := Finset.mem_singleton.mp hw
    revert hadj; decide
  · rfl
  · exfalso
    obtain ⟨w, hw, hadj⟩ := hD 0 (by simp)
    obtain rfl : w = 2 := Finset.mem_singleton.mp hw
    revert hadj; decide

private lemma pathGraph_three_w0_zeroWeightSet :
    zeroWeightSet (![0, 1, 10] : Fin 3 → ℝ) = {0} := by
  ext v
  fin_cases v <;> simp [zeroWeightSet]

private lemma pathGraph_three_closedNeighbor_singleton_zero :
    (SimpleGraph.pathGraph 3).finsetClosedNeighborFinset ({0} : Finset (Fin 3)) = {0, 1} := by
  ext v
  rw [SimpleGraph.finsetClosedNeighborFinset_singleton, SimpleGraph.mem_closedNeighborFinset]
  fin_cases v <;> decide

private lemma pathGraph_three_w0_weightedDominationNumber :
    (SimpleGraph.pathGraph 3).weightedDominationNumber (![0, 1, 10] : Fin 3 → ℝ) = 1 := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let w : Fin 3 → ℝ := ![0, 1, 10]
  have hw_nonneg : ∀ v : Fin 3, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hdom01 : G.IsDominatingSet (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u hu
    fin_cases u
    · exact absurd (by simp) hu
    · exact absurd (by simp) hu
    · exact ⟨1, by simp, by decide⟩
  refine le_antisymm ?_ ?_
  · refine (G.weightedDominationNumber_le_of_isDominatingSet hdom01 w).trans_eq ?_
    rw [SimpleGraph.subsetWeight_insert _ (by decide), SimpleGraph.subsetWeight_singleton]
    norm_num [w]
  · refine SimpleGraph.le_weightedDominationNumber_of_forall fun D hD ↦ ?_
    by_cases h2 : (2 : Fin 3) ∈ D
    · calc
        (1 : ℝ) ≤ 10 := by norm_num
        _ = SimpleGraph.subsetWeight w {2} := by
          rw [SimpleGraph.subsetWeight_singleton]; norm_num [w]
        _ ≤ SimpleGraph.subsetWeight w D :=
          SimpleGraph.subsetWeight_mono hw_nonneg (Finset.singleton_subset_iff.mpr h2)
    · obtain ⟨v, hvD, hadj⟩ := hD 2 h2
      have hv1 : v = 1 := by
        fin_cases v
        · revert hadj; decide
        · rfl
        · revert hadj; decide
      subst hv1
      calc
        (1 : ℝ) = SimpleGraph.subsetWeight w {1} := by
          rw [SimpleGraph.subsetWeight_singleton]; norm_num [w]
        _ ≤ SimpleGraph.subsetWeight w D :=
          SimpleGraph.subsetWeight_mono hw_nonneg (Finset.singleton_subset_iff.mpr hvD)

/-- Counterexample to the zero-weight vertex and closed-neighborhood removal claim: on the
connected path graph `pathGraph 3` (`0-1-2`) with nonnegative weights `w = ![0, 1, 10]`, the
zero-weight set is `Z = {0}`, its closed neighborhood is `N[Z] = {0, 1}`, and the induced
subgraph on `V \ N[Z] = {2}` has weighted domination number `10`, whereas `{0, 1}` dominates
`pathGraph 3` with total weight `γ_w(pathGraph 3) = 1 < 10`. -/
theorem zeroWeightRemoval_counterexample :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let w : Fin 3 → ℝ := ![0, 1, 10]
    G.Connected ∧
      1 ≤ G.minDegree ∧
      (∀ v, 0 ≤ w v) ∧
      zeroWeightSet w = {0} ∧
      G.finsetClosedNeighborFinset (zeroWeightSet w) = {0, 1} ∧
      G.weightedDominationNumber w = 1 ∧
      SimpleGraph.weightedDominationNumber
        (G.induce {v : Fin 3 | v ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)})
        (fun v ↦ w v.1) = 10 ∧
      G.weightedDominationNumber w <
        SimpleGraph.weightedDominationNumber
          (G.induce {v : Fin 3 | v ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)})
          (fun v ↦ w v.1) := by
  dsimp only
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let w : Fin 3 → ℝ := ![0, 1, 10]
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hminDeg : 1 ≤ G.minDegree := by rw [pathGraph_three_minDegree]
  have hw : ∀ v, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hZ : zeroWeightSet w = {0} := pathGraph_three_w0_zeroWeightSet
  have hNZ : G.finsetClosedNeighborFinset (zeroWeightSet w) = {0, 1} := by
    rw [hZ, pathGraph_three_closedNeighbor_singleton_zero]
  have hwd : G.weightedDominationNumber w = 1 := pathGraph_three_w0_weightedDominationNumber
  let R : Set (Fin 3) := {v : Fin 3 | v ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)}
  have h2_mem : (2 : Fin 3) ∈ R := by
    change (2 : Fin 3) ∉ G.finsetClosedNeighborFinset (zeroWeightSet w)
    rw [hNZ]
    decide
  have hR_unique : ∀ x : ↥R, x = ⟨2, h2_mem⟩ := by
    intro x
    ext
    obtain ⟨k, hk⟩ := x
    have hk' : k ∉ ({0, 1} : Finset (Fin 3)) := by
      simpa [R, hNZ] using hk
    fin_cases k <;> simp_all
  have hwd_induce : (G.induce R).weightedDominationNumber (fun v ↦ w v.1) = 10 := by
    refine le_antisymm ?_ ?_
    · have hdom : (G.induce R).IsDominatingSet (({⟨2, h2_mem⟩} : Finset ↥R) : Set ↥R) := by
        intro u hu
        exfalso
        apply hu
        simp [hR_unique u]
      refine ((G.induce R).weightedDominationNumber_le_of_isDominatingSet hdom _).trans_eq ?_
      rw [SimpleGraph.subsetWeight_singleton]
      norm_num [w]
    · refine SimpleGraph.le_weightedDominationNumber_of_forall fun D hD ↦ ?_
      have hne : D.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        subst hem
        rw [Finset.coe_empty, SimpleGraph.isDominatingSet_empty_iff] at hD
        exact hD.false ⟨2, h2_mem⟩
      obtain ⟨x, hx⟩ := hne
      have hx2 : x = ⟨2, h2_mem⟩ := hR_unique x
      have hsub : ({x} : Finset ↥R) ⊆ D := Finset.singleton_subset_iff.mpr hx
      calc
        (10 : ℝ) = SimpleGraph.subsetWeight (fun v : ↥R ↦ w v.1) {x} := by
          rw [SimpleGraph.subsetWeight_singleton, hx2]
          norm_num [w]
        _ ≤ SimpleGraph.subsetWeight (fun v : ↥R ↦ w v.1) D :=
          SimpleGraph.subsetWeight_mono (fun v ↦ hw v.1) hsub
  refine ⟨hconn, hminDeg, hw, hZ, hNZ, hwd, hwd_induce, ?_⟩
  rw [hwd, hwd_induce]
  norm_num

end ZeroWeightReduction

/-! ### 4. Classic Unweighted Alon–Spencer and Caro–Roditty Bounds -/

section ClassicBounds

/-- Unweighted Alon–Spencer upper bound on the domination number: for any finite simple graph `G`,
$\gamma(G) \le \frac{\ln(\delta(G) + 1) + 1}{\delta(G) + 1} |V(G)|$. -/
theorem alonSpencer_unweighted {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.dominationNumber : ℝ) ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) *
        (Fintype.card V : ℝ) :=
  SimpleGraph.dominationNumber_le_alonSpencer G

/-- Unweighted Caro–Roditty upper bound on the domination number: for any finite simple graph `G`
with minimum degree $\delta(G) \ge 1$,
$\gamma(G) \le \left(1 - \frac{\delta(G)}{(1 + \delta(G))^{1 + 1 / \delta(G)}}\right) |V(G)|$. -/
theorem caroRoditty_unweighted {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) :
    (G.dominationNumber : ℝ) ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
        (Fintype.card V : ℝ) :=
  SimpleGraph.dominationNumber_le_caroRoditty G hδ

end ClassicBounds

/-! ### 5. Concrete Nontrivial Joint-Satisfiability Witnesses -/

section Witnesses

/-- Concrete evaluation on $K_2$ with asymmetric positive weights $w = ![2, 5]$: jointly
witnesses the weight ordering $w_{\min} < w_{\mathrm{ave}} < w_{\max}$, strict separation
$\gamma_w(K_2) = \gamma_w^*(K_2) = 2 < 5 = \gamma_{w,\max}^*(K_2)$, exact rescaling
$\psi = ![3/5, 0]$ with duality $5 = 5(1 - 0)$, empty zero-weight reduction, and both classic
unweighted bounds. -/
theorem preliminaries_witness_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := ![2, 5]
    (∀ v, 0 ≤ w v) ∧
      SimpleGraph.minWeight w = 2 ∧
      SimpleGraph.aveWeight w = 7 / 2 ∧
      SimpleGraph.maxWeight w = 5 ∧
      0 < SimpleGraph.maxWeight w ∧
      (∀ v, rescaledMaxToMinWeight w v ∈ Set.Icc (0 : ℝ) 1) ∧
      G.weightedDominationNumber w = 2 ∧
      G.minCardWeightedDominationNumber w = 2 ∧
      maxCardWeightedDominationNumber G w = 5 ∧
      G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) = 0 ∧
      maxCardWeightedDominationNumber G w =
        SimpleGraph.maxWeight w *
          ((G.dominationNumber : ℝ) -
            G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w)) ∧
      zeroWeightSet w = ∅ ∧
      zeroWeightReducedDominationNumber G w = 2 ∧
      (G.dominationNumber : ℝ) ≤
        ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * 2 ∧
      (G.dominationNumber : ℝ) ≤
        (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * 2 := by
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → ℝ := ![2, 5]
  have hw : ∀ v, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hmin : SimpleGraph.minWeight w = 2 := by
    refine le_antisymm ?_ ?_
    · exact (SimpleGraph.minWeight_le w 0).trans_eq (by norm_num [w])
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w
      rw [← hv]
      fin_cases v <;> norm_num [w]
  have haveW : SimpleGraph.aveWeight w = 7 / 2 := by
    rw [SimpleGraph.aveWeight_def, Fin.sum_univ_two]
    norm_num [w]
  have hmax : SimpleGraph.maxWeight w = 5 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_maxWeight w
      rw [← hv]
      fin_cases v <;> norm_num [w]
    · exact (by norm_num [w] : (5 : ℝ) = w 1).trans_le (SimpleGraph.le_maxWeight w 1)
  have hmax_pos : 0 < SimpleGraph.maxWeight w := by rw [hmax]; norm_num
  have hpsi_Icc : ∀ v, rescaledMaxToMinWeight w v ∈ Set.Icc (0 : ℝ) 1 :=
    rescaledMaxToMinWeight_mem_Icc hw hmax_pos
  have hdom0 : G.IsDominatingSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    intro u hu
    fin_cases u
    · exact absurd (by simp) hu
    · exact ⟨0, by simp, by decide⟩
  have hdom1 : G.IsDominatingSet (({1} : Finset (Fin 2)) : Set (Fin 2)) := by
    intro u hu
    fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact absurd (by simp) hu
  have hdomNum : G.dominationNumber = 1 := by
    refine le_antisymm ?_ G.one_le_dominationNumber_of_nonempty
    exact G.dominationNumber_le_of_isDominatingSet hdom0
  have hwd : G.weightedDominationNumber w = 2 := by
    refine le_antisymm ?_ (SimpleGraph.le_weightedDominationNumber_of_forall fun D hD ↦ ?_)
    · simpa [SimpleGraph.subsetWeight_singleton, w] using
        G.weightedDominationNumber_le_of_isDominatingSet hdom0 w
    · have hne : D.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        subst hem
        rw [Finset.coe_empty, SimpleGraph.isDominatingSet_empty_iff] at hD
        exact hD.false 0
      obtain ⟨v, hv⟩ := hne
      calc
        (2 : ℝ) ≤ w v := by fin_cases v <;> norm_num [w]
        _ = SimpleGraph.subsetWeight w {v} := (SimpleGraph.subsetWeight_singleton w v).symm
        _ ≤ SimpleGraph.subsetWeight w D :=
          SimpleGraph.subsetWeight_mono hw (Finset.singleton_subset_iff.mpr hv)
  have hmcd : G.minCardWeightedDominationNumber w = 2 := by
    refine le_antisymm ?_ (hwd ▸ weightedDominationNumber_le_minCardWeightedDominationNumber G w)
    have hc0 : ({0} : Finset (Fin 2)).card = G.dominationNumber := by rw [hdomNum]; rfl
    simpa [SimpleGraph.subsetWeight_singleton, w] using
      G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hdom0 hc0 w
  have hmaxcd : maxCardWeightedDominationNumber G w = 5 := by
    refine le_antisymm (maxCardWeightedDominationNumber_le_of_forall fun D _ hcD ↦ ?_) ?_
    · rw [hdomNum] at hcD
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcD
      rw [SimpleGraph.subsetWeight_singleton]
      fin_cases v <;> norm_num [w]
    · have hc1 : ({1} : Finset (Fin 2)).card = G.dominationNumber := by rw [hdomNum]; rfl
      simpa [SimpleGraph.subsetWeight_singleton, w] using
        le_maxCardWeightedDominationNumber_of_isDominatingSet_card_eq hdom1 hc1 w
  have hmin_psi : G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) = 0 := by
    refine le_antisymm ?_ ?_
    · have hc1 : ({1} : Finset (Fin 2)).card = G.dominationNumber := by rw [hdomNum]; rfl
      have hle := G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hdom1 hc1
        (rescaledMaxToMinWeight w)
      refine hle.trans_eq ?_
      rw [SimpleGraph.subsetWeight_singleton, rescaledMaxToMinWeight_apply, hmax]
      norm_num [w]
    · obtain ⟨D, _, _, hEq⟩ :=
        G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
          (rescaledMaxToMinWeight w)
      rw [← hEq]
      exact SimpleGraph.subsetWeight_nonneg (fun v ↦ (hpsi_Icc v).1) D
  have hduality := maxCardWeightedDominationNumber_eq_rescaled G hmax_pos
  have hZ : zeroWeightSet w = ∅ := by
    ext v
    fin_cases v <;> simp [zeroWeightSet, w]
  have hZ_red : zeroWeightReducedDominationNumber G w = 2 := by
    rw [← zeroWeightReduction_eq G w, hwd]
  have hAS : (G.dominationNumber : ℝ) ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * 2 := by
    simpa [Fintype.card_fin] using alonSpencer_unweighted G
  have hCR : (G.dominationNumber : ℝ) ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * 2 := by
    have hminDeg : G.minDegree = 1 := by simp [G]
    simpa [Fintype.card_fin] using caroRoditty_unweighted G (by omega)
  exact ⟨hw, hmin, haveW, hmax, hmax_pos, hpsi_Icc, hwd, hmcd, hmaxcd, hmin_psi, hduality, hZ,
    hZ_red, hAS, hCR⟩

/-- Concrete joint-satisfiability witness on `pathGraph 3` (`0-1-2`) with nonnegative weights
`w = ![0, 1, 10]`: jointly satisfies `rescaledMaxToMinWeight_mem_Icc`, exact rescaling duality
`1 = 10 * (1 - 9/10)`, `zeroWeightReduction_eq` with `γ_w(P_3) = 1`, strict separation against
removing `N[Z]` (`1 < 10`), and both classic unweighted bounds. -/
theorem preliminaries_witness_pathGraph_three :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let w : Fin 3 → ℝ := ![0, 1, 10]
    (∀ v, 0 ≤ w v) ∧
      SimpleGraph.minWeight w = 0 ∧
      SimpleGraph.aveWeight w = 11 / 3 ∧
      SimpleGraph.maxWeight w = 10 ∧
      0 < SimpleGraph.maxWeight w ∧
      (∀ v, rescaledMaxToMinWeight w v ∈ Set.Icc (0 : ℝ) 1) ∧
      G.dominationNumber = 1 ∧
      G.minCardWeightedDominationNumber w = 1 ∧
      maxCardWeightedDominationNumber G w = 1 ∧
      G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) = 9 / 10 ∧
      maxCardWeightedDominationNumber G w =
        SimpleGraph.maxWeight w *
          ((G.dominationNumber : ℝ) -
            G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w)) ∧
      G.weightedDominationNumber w = 1 ∧
      zeroWeightReducedDominationNumber G w = 1 ∧
      (G.dominationNumber : ℝ) ≤
        ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * 3 ∧
      (G.dominationNumber : ℝ) ≤
        (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * 3 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let w : Fin 3 → ℝ := ![0, 1, 10]
  have hw : ∀ v, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hmin : SimpleGraph.minWeight w = 0 := by
    refine le_antisymm ?_ ?_
    · exact (SimpleGraph.minWeight_le w 0).trans_eq (by norm_num [w])
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_minWeight w
      rw [← hv]
      exact hw v
  have haveW : SimpleGraph.aveWeight w = 11 / 3 := by
    rw [SimpleGraph.aveWeight_def, Fin.sum_univ_three]
    norm_num [w]
  have hmax : SimpleGraph.maxWeight w = 10 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_eq_maxWeight w
      rw [← hv]
      fin_cases v <;> norm_num [w]
    · exact (by norm_num [w] : (10 : ℝ) = w 2).trans_le (SimpleGraph.le_maxWeight w 2)
  have hmax_pos : 0 < SimpleGraph.maxWeight w := by rw [hmax]; norm_num
  have hpsi_Icc : ∀ v, rescaledMaxToMinWeight w v ∈ Set.Icc (0 : ℝ) 1 :=
    rescaledMaxToMinWeight_mem_Icc hw hmax_pos
  have hdomNum : G.dominationNumber = 1 := pathGraph_three_dominationNumber
  have hmcd : G.minCardWeightedDominationNumber w = 1 := by
    obtain ⟨D, hD, hcD, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    rw [hdomNum] at hcD
    rw [← hEq, pathGraph_three_unique_minCard D hD hcD, SimpleGraph.subsetWeight_singleton]
    norm_num [w]
  have hmaxcd : maxCardWeightedDominationNumber G w = 1 := by
    obtain ⟨D, hD, hcD, hEq⟩ := exists_isDominatingSet_card_eq_maxCardWeightedDominationNumber G w
    rw [hdomNum] at hcD
    rw [← hEq, pathGraph_three_unique_minCard D hD hcD, SimpleGraph.subsetWeight_singleton]
    norm_num [w]
  have hmin_psi : G.minCardWeightedDominationNumber (rescaledMaxToMinWeight w) = 9 / 10 := by
    obtain ⟨D, hD, hcD, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
        (rescaledMaxToMinWeight w)
    rw [hdomNum] at hcD
    rw [← hEq, pathGraph_three_unique_minCard D hD hcD, SimpleGraph.subsetWeight_singleton,
      rescaledMaxToMinWeight_apply, hmax]
    norm_num [w]
  have hduality := maxCardWeightedDominationNumber_eq_rescaled G hmax_pos
  have hwd : G.weightedDominationNumber w = 1 := pathGraph_three_w0_weightedDominationNumber
  have hZ_red : zeroWeightReducedDominationNumber G w = 1 := by
    rw [← zeroWeightReduction_eq G w, hwd]
  have hAS : (G.dominationNumber : ℝ) ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * 3 := by
    simpa [Fintype.card_fin] using alonSpencer_unweighted G
  have hCR : (G.dominationNumber : ℝ) ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * 3 := by
    have hminDeg : G.minDegree = 1 := pathGraph_three_minDegree
    simpa [Fintype.card_fin] using caroRoditty_unweighted G (by omega)
  exact ⟨hw, hmin, haveW, hmax, hmax_pos, hpsi_Icc, hdomNum, hmcd, hmaxcd, hmin_psi, hduality,
    hwd, hZ_red, hAS, hCR⟩

end Witnesses

end Papers.arxiv_2203_00799
