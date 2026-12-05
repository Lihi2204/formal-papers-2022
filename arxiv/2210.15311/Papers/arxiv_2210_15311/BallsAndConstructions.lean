module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "Round and sleek
   topological spaces", arXiv:2210.15311, https://arxiv.org/abs/2210.15311. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15311.Defs
public import PaperLib.Topology.Instances.ArithmeticTopology
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.WithTopology

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Balls, Subspace Constructions, Components, and Products

This module formalizes the ball characterizations, counterexamples, union and component
constructions, and product theorems from Sections 1 and 2 of Jitender Singh's
*Round and sleek topological spaces* (`arXiv:2210.15311`), together with complete repaired
statements and counterexamples where the source claims omit necessary hypotheses.

## Main declarations

- **Generalized ball characterizations**: `IsRoundMap.closure_roundOpenBall_eq`,
  `isRoundMap_of_closure_roundOpenBall_eq`, `IsSleekMap.interior_roundClosedBall_eq`,
  `zeroMap_real_counterexample_prop_p3b`, `isSleekMap_of_interior_roundClosedBall_eq`.
- **Metric ball characterization**: `isRoundMap_dist_iff_closure_ball_eq`,
  `isRoundSpace_of_closure_ball_eq`, `isSleekMap_dist_iff_interior_closedBall_eq`,
  `isSleekSpace_of_interior_closedBall_eq`, `not_metric_round_iff_exists_isMinOn`,
  `not_metric_sleek_iff_exists_isMaxOn`.
- **Zero-set separation and $T_1$ characterization**: `IsRoundMap.eq_of_eq_zero`,
  `twoIntervals_counterexample_prop_p8_converse`, `zeroMap_real_counterexample_cor_c3`,
  `isRoundMap_iff_closure_ball_and_eq_of_zero`.
- **Pairwise unions**: `isRoundMap_iUnion_of_pairwise`, `isSleekMap_iUnion_of_pairwise`.
- **Connected-component union criteria and counterexamples**:
  `isRoundSpace_connectedComponent_union_of_isRoundSpace`,
  `isSleekSpace_connectedComponent_union_of_isSleekSpace`,
  `unitInterval_counterexample_prop_p7_sleek`, `locallyConnectedSpace_kirchSpace`,
  `kirchSpace_not_isRoundSpace_not_isSleekSpace`,
  `isRoundSpace_iff_forall_pair_connectedComponent`,
  `isSleekSpace_iff_forall_pair_connectedComponent`.
- **Product constructions and counterexamples**: `isSleekSpace_pi`,
  `bool_prod_real_counterexample_prop_p10a`, `uncountable_pi_unitInterval_counterexample_prop_p10a`,
  `isRoundSpace_pi_of_countable`.

## Source correspondence

- `main.tex`, Section 1 (lines 85–90) and Section 2 (line 105):
  - Metric round and sleek ball characterizations and metrically round/sleek implications:
    `isRoundMap_dist_iff_closure_ball_eq`, `isRoundSpace_of_closure_ball_eq`,
    `isSleekMap_dist_iff_interior_closedBall_eq`, `isSleekSpace_of_interior_closedBall_eq`,
    `not_metric_round_iff_exists_isMinOn`, `not_metric_sleek_iff_exists_isMaxOn`.
- `main.tex`, Section 2 (lines 226–282):
  - Generalized open/closed ball characterizations (lines 226–238):
    `IsRoundMap.closure_roundOpenBall_eq`, `isRoundMap_of_closure_roundOpenBall_eq`,
    `IsSleekMap.interior_roundClosedBall_eq`, `zeroMap_real_counterexample_prop_p3b`,
    `isSleekMap_of_interior_roundClosedBall_eq`.
  - Zero-set separation in $T_1$ spaces and ball equivalence (lines 239–251):
    `IsRoundMap.eq_of_eq_zero`, `twoIntervals_counterexample_prop_p8_converse`,
    `zeroMap_real_counterexample_cor_c3`, `isRoundMap_iff_closure_ball_and_eq_of_zero`.
  - Pairwise-union principle (lines 252–258):
    `isRoundMap_iUnion_of_pairwise`, `isSleekMap_iUnion_of_pairwise`.
  - Component-union characterization for locally connected spaces (lines 259–267):
    `isRoundSpace_connectedComponent_union_of_isRoundSpace`,
    `isSleekSpace_connectedComponent_union_of_isSleekSpace`,
    `unitInterval_counterexample_prop_p7_sleek`, `locallyConnectedSpace_kirchSpace`,
    `kirchSpace_not_isRoundSpace_not_isSleekSpace`,
    `isRoundSpace_iff_forall_pair_connectedComponent`,
    `isSleekSpace_iff_forall_pair_connectedComponent`.
  - Product spaces (lines 268–282):
    `isSleekSpace_pi`, `bool_prod_real_counterexample_prop_p10a`,
    `uncountable_pi_unitInterval_counterexample_prop_p10a`, `isRoundSpace_pi_of_countable`.

## Formalization Notes

- In the generalized-ball characterizations (lines 226–251), the converses for sleek maps and
  for round maps on $T_1$ spaces require the separation condition `f (x, y) = 0 → x = y` (and
  nontriviality of the space in the sleek case); without it, the identically zero map on `ℝ`
  provides a counterexample (`zeroMap_real_counterexample_prop_p3b`,
  `zeroMap_real_counterexample_cor_c3`), and the repaired converses hold
  (`isSleekMap_of_interior_roundClosedBall_eq`, `isRoundMap_iff_closure_ball_and_eq_of_zero`).
- In the connected-component union characterization (lines 259–267), the converse fails on
  connected locally connected spaces where the pairwise condition is vacuously satisfied: `[0, 1]`
  refutes the sleekness direction (`unitInterval_counterexample_prop_p7_sleek`), and `KirchSpace`
  is a connected, locally connected Hausdorff space that is neither round nor sleek
  (`kirchSpace_not_isRoundSpace_not_isSleekSpace`). The repaired equivalences add the hypothesis
  `¬ ConnectedSpace X` (`isRoundSpace_iff_forall_pair_connectedComponent`,
  `isSleekSpace_iff_forall_pair_connectedComponent`).
- In the product-space theorem (lines 268–282), a product of round spaces need not be round in
  general (`ℝ → [0, 1]` is not round, `uncountable_pi_unitInterval_counterexample_prop_p10a`),
  and a round product need not have round factors (`WithTopology Bool ⊥ × ℝ` is round while its
  discrete factor is not, `bool_prod_real_counterexample_prop_p10a`). The repaired roundness
  theorem holds for arbitrary countable products (`isRoundSpace_pi_of_countable`).
-/

@[expose] public section

open Set
open scoped NNReal Topology

namespace Papers.arxiv_2210_15311

/-! ### Private Helpers -/

private lemma isRoundMap_of_isOpen {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    {f : X × X → ℝ≥0} (hf : IsRoundMap f) :
    IsRoundMap (fun p : ↥W × ↥W ↦ f (p.1, p.2)) := by
  refine isRoundMap_iff'.mpr
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val), ?_⟩
  intro U hU x hx y hy
  have hU_open : IsOpen ((Subtype.val '' U) : Set X) :=
    (IsOpen.isOpenEmbedding_subtypeVal hW).isOpenMap U hU
  have hx_not : (x : X) ∉ (Subtype.val '' U : Set X) := by
    rintro ⟨z, hz, hzx⟩
    exact hx (Subtype.ext hzx ▸ hz)
  have hy_mem : (y : X) ∈ (Subtype.val '' U : Set X) := ⟨y, hy, rfl⟩
  obtain ⟨u, ⟨u', hu', rfl⟩, hlt⟩ := hf.exists_lt hU_open hx_not hy_mem
  exact ⟨u', hu', hlt⟩

private lemma isSleekMap_of_isOpen {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    {f : X × X → ℝ≥0} (hf : IsSleekMap f) :
    IsSleekMap (fun p : ↥W × ↥W ↦ f (p.1, p.2)) := by
  refine isSleekMap_iff'.mpr
    ⟨hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val), ?_⟩
  intro U hU x hx y hy
  have hU_open : IsOpen ((Subtype.val '' U) : Set X) :=
    (IsOpen.isOpenEmbedding_subtypeVal hW).isOpenMap U hU
  have hx_mem : (x : X) ∈ (Subtype.val '' U : Set X) := ⟨x, hx, rfl⟩
  have hy_mem : (y : X) ∈ (Subtype.val '' U : Set X) := ⟨y, hy, rfl⟩
  obtain ⟨u, ⟨u', hu', rfl⟩, hlt⟩ := hf.exists_gt hU_open hx_mem hy_mem
  exact ⟨u', hu', hlt⟩

private lemma isRoundSpace_of_isOpen {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    (hX : IsRoundSpace X) : IsRoundSpace ↥W := by
  obtain ⟨f, hf⟩ := isRoundSpace_iff.mp hX
  exact isRoundSpace_iff.mpr ⟨_, isRoundMap_of_isOpen hW hf⟩

private lemma isSleekSpace_of_isOpen {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    (hX : IsSleekSpace X) : IsSleekSpace ↥W := by
  obtain ⟨f, hf⟩ := isSleekSpace_iff.mp hX
  exact isSleekSpace_iff.mpr ⟨_, isSleekMap_of_isOpen hW hf⟩

private lemma not_isSleekSpace_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] : ¬ IsSleekSpace X := by
  intro hX
  obtain ⟨f, hf⟩ := isSleekSpace_iff.mp hX
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcont : Continuous (fun y : X ↦ f (x, y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨u, _, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ y)
  exact not_lt_of_ge (hy (Set.mem_univ u)) hlt

private lemma continuousAt_of_open_piece {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsOpen S) {F : X → Y} (g : ↥S → Y) (hg : Continuous g)
    (heq : ∀ x (hx : x ∈ S), F x = g ⟨x, hx⟩) {x : X} (hx : x ∈ S) : ContinuousAt F x := by
  have hsub : F ∘ Subtype.val = g := funext fun y ↦ heq y.1 y.2
  exact ((IsOpen.isOpenEmbedding_subtypeVal hS).continuousAt_iff (x := ⟨x, hx⟩)).mp
    (hsub ▸ hg.continuousAt)

private lemma isRoundSpace_unitInterval : IsRoundSpace ↥(Set.Icc (0 : ℝ) 1) := by
  let I := ↥(Set.Icc (0 : ℝ) 1)
  refine isRoundSpace_iff.mpr ⟨fun p : I × I ↦ ⟨dist p.1 p.2, dist_nonneg⟩,
    isRoundMap_iff'.mpr ⟨(continuous_dist.subtype_mk _), ?_⟩⟩
  intro U hU x hx y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
  have hdist_pos : 0 < dist x y := dist_pos.mpr hne
  let t : ℝ := min (1 / 2) (δ / (2 * dist x y))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hdist_pos))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_one : t ≤ 1 := ht_le.trans (by norm_num)
  have ht_nonneg : 0 ≤ t := ht_pos.le
  let uVal : ℝ := (1 - t) * (y : ℝ) + t * (x : ℝ)
  have hu_mem : uVal ∈ Set.Icc (0 : ℝ) 1 := by
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    constructor
    · nlinarith
    · nlinarith
  let u : I := ⟨uVal, hu_mem⟩
  have hduy : dist u y < δ := by
    have hdiff : (u : ℝ) - (y : ℝ) = t * ((x : ℝ) - (y : ℝ)) := by dsimp [u, uVal]; ring
    rw [Subtype.dist_eq, Real.dist_eq, hdiff, abs_mul, abs_of_pos ht_pos]
    have ht_le2 : t ≤ δ / (2 * dist x y) := min_le_right _ _
    have hmul : t * |(x : ℝ) - (y : ℝ)| ≤ (δ / (2 * dist x y)) * dist x y :=
      mul_le_mul_of_nonneg_right (by simpa [Subtype.dist_eq, Real.dist_eq] using ht_le2)
        (abs_nonneg _)
    have hsimp : (δ / (2 * dist x y)) * dist x y = δ / 2 := by field_simp [hdist_pos.ne']
    linarith
  have hdxu : dist x u < dist x y := by
    have hdiff : (x : ℝ) - (u : ℝ) = (1 - t) * ((x : ℝ) - (y : ℝ)) := by dsimp [u, uVal]; ring
    rw [Subtype.dist_eq, Real.dist_eq, hdiff, abs_mul, abs_of_pos (by linarith)]
    have hlt : (1 - t) * |(x : ℝ) - (y : ℝ)| < 1 * |(x : ℝ) - (y : ℝ)| :=
      mul_lt_mul_of_pos_right (by linarith)
        (by simpa [Subtype.dist_eq, Real.dist_eq] using hdist_pos)
    simpa [Subtype.dist_eq, Real.dist_eq] using hlt
  refine ⟨u, hball hduy, NNReal.coe_lt_coe.mp hdxu⟩

/-! ### Generalized Ball Characterizations -/

/-- Forward generalized-ball characterization for round maps: if `f` is a continuous round map
vanishing on the diagonal, then the closure of every positive-radius open ball equals the
corresponding closed ball. -/
theorem IsRoundMap.closure_roundOpenBall_eq {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hc : Continuous f) (hdiag : ∀ x, f (x, x) = 0) (hf : IsRoundMap f) :
    ∀ x : X, ∀ r : ℝ, 0 < r → closure (roundOpenBall f x r) = roundClosedBall f x r := by
  intro x r hr
  refine subset_antisymm (closure_roundOpenBall_subset_roundClosedBall hc x r) fun y hy ↦ ?_
  by_contra hynot
  let U : Set X := (closure (roundOpenBall f x r))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  have hx_not : x ∉ U := by
    simp only [U, Set.mem_compl_iff, not_not]
    exact subset_closure (self_mem_roundOpenBall (hdiag x) hr)
  have hyU : y ∈ U := hynot
  obtain ⟨u, huU, hlt⟩ := hf.exists_lt hU hx_not hyU
  have hu_ball : u ∈ roundOpenBall f x r :=
    mem_roundOpenBall_iff.mpr ((NNReal.coe_lt_coe.mpr hlt).trans_le (mem_roundClosedBall_iff.mp hy))
  exact huU (subset_closure hu_ball)

/-- Converse generalized-ball characterization for round maps: a continuous map separating distinct
points from `0` whose positive-radius open balls have closures equal to the corresponding closed
balls is a round map. -/
theorem isRoundMap_of_closure_roundOpenBall_eq {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hc : Continuous f) (hzero : ∀ x y, f (x, y) = 0 → x = y)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → closure (roundOpenBall f x r) = roundClosedBall f x r) :
    IsRoundMap f := by
  refine isRoundMap_iff'.mpr ⟨hc, fun U hU x hx y hy ↦ ?_⟩
  have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
  have hf_pos : (0 : ℝ) < (f (x, y) : ℝ) := by
    by_contra hle
    have h0 : f (x, y) = 0 := NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp hle) (f (x, y)).2)
    exact hne (hzero x y h0)
  have hy_closed : y ∈ roundClosedBall f x (f (x, y) : ℝ) := mem_roundClosedBall_iff.mpr le_rfl
  rw [← hball x (f (x, y) : ℝ) hf_pos] at hy_closed
  obtain ⟨u, huU, hu_ball⟩ := mem_closure_iff.mp hy_closed U hU hy
  exact ⟨u, huU, NNReal.coe_lt_coe.mp (mem_roundOpenBall_iff.mp hu_ball)⟩

/-- Forward generalized-ball characterization for sleek maps: if `f` is a continuous sleek map
vanishing on the diagonal, then the interior of every positive-radius closed ball equals the
corresponding open ball. -/
theorem IsSleekMap.interior_roundClosedBall_eq {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hc : Continuous f) (hdiag : ∀ x, f (x, x) = 0) (hf : IsSleekMap f) :
    ∀ x : X, ∀ r : ℝ, 0 < r → interior (roundClosedBall f x r) = roundOpenBall f x r := by
  intro x r hr
  refine subset_antisymm ?_ (roundOpenBall_subset_interior_roundClosedBall hc x r)
  intro y hy
  have hx_int : x ∈ interior (roundClosedBall f x r) :=
    roundOpenBall_subset_interior_roundClosedBall hc x r (self_mem_roundOpenBall (hdiag x) hr)
  obtain ⟨u, hu_int, hlt⟩ := hf.exists_gt isOpen_interior hx_int hy
  have hu_le : (f (x, u) : ℝ) ≤ r := mem_roundClosedBall_iff.mp (interior_subset hu_int)
  exact mem_roundOpenBall_iff.mpr ((NNReal.coe_lt_coe.mpr hlt).trans_le hu_le)

/-- Counterexample showing that the converse sleek generalized-ball characterization fails without
the separation condition `f (x, y) = 0 → x = y`: the identically zero map on `ℝ` satisfies
`interior (roundClosedBall f x r) = roundOpenBall f x r` for all `r > 0`, yet is not sleek. -/
theorem zeroMap_real_counterexample_prop_p3b :
    let f : ℝ × ℝ → ℝ≥0 := fun _ ↦ 0
    Continuous f ∧ (∀ x, f (x, x) = 0) ∧
      (∀ x : ℝ, ∀ r : ℝ, 0 < r → interior (roundClosedBall f x r) = roundOpenBall f x r) ∧
      ¬ IsSleekMap f := by
  dsimp only
  refine ⟨continuous_const, fun _ ↦ rfl, fun x r hr ↦ ?_, fun hf ↦ ?_⟩
  · have hclosed : roundClosedBall (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0)) x r = Set.univ := by
      ext y
      simp only [mem_roundClosedBall_iff, NNReal.coe_zero, Set.mem_univ, iff_true]
      exact hr.le
    have hopen : roundOpenBall (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0)) x r = Set.univ := by
      ext y
      simp only [mem_roundOpenBall_iff, NNReal.coe_zero, Set.mem_univ, iff_true]
      exact hr
    rw [hclosed, hopen, interior_univ]
  · obtain ⟨u, _, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ (0 : ℝ))
    exact (lt_irrefl (0 : ℝ≥0)) hlt

/-- Repaired converse generalized-ball characterization for sleek maps on a nontrivial space under
the separation hypothesis `f (x, y) = 0 → x = y`. -/
theorem isSleekMap_of_interior_roundClosedBall_eq {X : Type*} [TopologicalSpace X] [Nontrivial X]
    {f : X × X → ℝ≥0} (hc : Continuous f) (hzero : ∀ x y, f (x, y) = 0 → x = y)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → interior (roundClosedBall f x r) = roundOpenBall f x r) :
    IsSleekMap f := by
  refine isSleekMap_iff'.mpr ⟨hc, fun U hU x hx y hy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  by_cases hf0 : f (x, y) = 0
  · have hU_sing : U = {x} := by
      ext u
      refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hx⟩
      have hfu : f (x, u) = 0 := le_antisymm (hf0 ▸ hnot u hu) zero_le
      exact (hzero x u hfu).symm
    have hx_open : IsOpen ({x} : Set X) := hU_sing ▸ hU
    obtain ⟨z, hzx⟩ := exists_ne x
    have hzx_pos : (0 : ℝ) < (f (z, x) : ℝ) := by
      by_contra hle
      have hz0 : f (z, x) = 0 := NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp hle) (f (z, x)).2)
      exact hzx (hzero z x hz0)
    have hx_int : x ∈ interior (roundClosedBall f z (f (z, x) : ℝ)) :=
      interior_maximal (Set.singleton_subset_iff.mpr (mem_roundClosedBall_iff.mpr le_rfl)) hx_open
        (Set.mem_singleton x)
    rw [hball z (f (z, x) : ℝ) hzx_pos] at hx_int
    exact (lt_irrefl (f (z, x) : ℝ)) (mem_roundOpenBall_iff.mp hx_int)
  · have hr_pos : (0 : ℝ) < (f (x, y) : ℝ) :=
      lt_of_le_of_ne (f (x, y)).2 (fun h ↦ hf0 (NNReal.coe_eq_zero.mp h.symm))
    have hU_sub : U ⊆ roundClosedBall f x (f (x, y) : ℝ) :=
      fun u hu ↦ mem_roundClosedBall_iff.mpr (NNReal.coe_le_coe.mpr (hnot u hu))
    have hy_int : y ∈ interior (roundClosedBall f x (f (x, y) : ℝ)) :=
      interior_maximal hU_sub hU hy
    rw [hball x (f (x, y) : ℝ) hr_pos] at hy_int
    exact (lt_irrefl (f (x, y) : ℝ)) (mem_roundOpenBall_iff.mp hy_int)

/-! ### Metric Ball Characterizations -/

/-- A metric `dist` is a round map iff the closure of every positive-radius open metric ball equals
the corresponding closed metric ball. -/
theorem isRoundMap_dist_iff_closure_ball_eq {X : Type*} [MetricSpace X] :
    IsRoundMap (fun p : X × X ↦ (⟨dist p.1 p.2, dist_nonneg⟩ : ℝ≥0)) ↔
      ∀ x : X, ∀ r : ℝ, 0 < r → closure (Metric.ball x r) = Metric.closedBall x r := by
  let f : X × X → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
  have hc : Continuous f := continuous_dist.subtype_mk _
  have hdiag : ∀ x : X, f (x, x) = 0 := fun x ↦ Subtype.ext (dist_self x)
  have hzero : ∀ x y : X, f (x, y) = 0 → x = y :=
    fun x y h ↦ dist_eq_zero.mp (congrArg Subtype.val h)
  have hopen_eq : ∀ x r, roundOpenBall f x r = Metric.ball x r := fun x r ↦ by
    ext y; simp only [mem_roundOpenBall_iff, Metric.mem_ball, dist_comm]; rfl
  have hclosed_eq : ∀ x r, roundClosedBall f x r = Metric.closedBall x r := fun x r ↦ by
    ext y; simp only [mem_roundClosedBall_iff, Metric.mem_closedBall, dist_comm]; rfl
  refine ⟨fun hf x r hr ↦ ?_, fun h ↦ isRoundMap_of_closure_roundOpenBall_eq hc hzero ?_⟩
  · rw [← hopen_eq, ← hclosed_eq]; exact hf.closure_roundOpenBall_eq hc hdiag x r hr
  · intro x r hr; rw [hopen_eq, hclosed_eq]; exact h x r hr

/-- Every metrically round metric space is a round topological space. -/
theorem isRoundSpace_of_closure_ball_eq {X : Type*} [MetricSpace X]
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → closure (Metric.ball x r) = Metric.closedBall x r) :
    IsRoundSpace X :=
  isRoundSpace_iff.mpr ⟨_, isRoundMap_dist_iff_closure_ball_eq.mpr h⟩

/-- On a metric space with at least two points, `dist` is a sleek map iff the interior of every
positive-radius closed metric ball equals the corresponding open metric ball. -/
theorem isSleekMap_dist_iff_interior_closedBall_eq {X : Type*} [MetricSpace X] [Nontrivial X] :
    IsSleekMap (fun p : X × X ↦ (⟨dist p.1 p.2, dist_nonneg⟩ : ℝ≥0)) ↔
      ∀ x : X, ∀ r : ℝ, 0 < r → interior (Metric.closedBall x r) = Metric.ball x r := by
  let f : X × X → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
  have hc : Continuous f := continuous_dist.subtype_mk _
  have hdiag : ∀ x : X, f (x, x) = 0 := fun x ↦ Subtype.ext (dist_self x)
  have hzero : ∀ x y : X, f (x, y) = 0 → x = y :=
    fun x y h ↦ dist_eq_zero.mp (congrArg Subtype.val h)
  have hopen_eq : ∀ x r, roundOpenBall f x r = Metric.ball x r := fun x r ↦ by
    ext y; simp only [mem_roundOpenBall_iff, Metric.mem_ball, dist_comm]; rfl
  have hclosed_eq : ∀ x r, roundClosedBall f x r = Metric.closedBall x r := fun x r ↦ by
    ext y; simp only [mem_roundClosedBall_iff, Metric.mem_closedBall, dist_comm]; rfl
  refine ⟨fun hf x r hr ↦ ?_, fun h ↦ isSleekMap_of_interior_roundClosedBall_eq hc hzero ?_⟩
  · rw [← hclosed_eq, ← hopen_eq]; exact hf.interior_roundClosedBall_eq hc hdiag x r hr
  · intro x r hr; rw [hclosed_eq, hopen_eq]; exact h x r hr

/-- Every metrically sleek metric space with at least two points is a sleek topological space. -/
theorem isSleekSpace_of_interior_closedBall_eq {X : Type*} [MetricSpace X] [Nontrivial X]
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → interior (Metric.closedBall x r) = Metric.ball x r) :
    IsSleekSpace X :=
  isSleekSpace_iff.mpr ⟨_, isSleekMap_dist_iff_interior_closedBall_eq.mpr h⟩

/-- Metric characterization of roundness failure: in any metric space,
closure of open balls equals closed balls for all centers and positive radii iff there is no open
set `U` and point `x ∉ U` such that `u ↦ dist x u` attains a minimum on `U`. -/
theorem not_metric_round_iff_exists_isMinOn {X : Type*} [MetricSpace X] :
    (¬ ∀ x : X, ∀ r : ℝ, 0 < r → closure (Metric.ball x r) = Metric.closedBall x r) ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∉ U, ∃ y ∈ U, IsMinOn (fun u ↦ dist x u) U y := by
  let f : X × X → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
  have hc : Continuous f := continuous_dist.subtype_mk _
  have hball_iff :
      (∀ x : X, ∀ r : ℝ, 0 < r → closure (Metric.ball x r) = Metric.closedBall x r) ↔
        IsRoundMap f :=
    (isRoundMap_dist_iff_closure_ball_eq (X := X)).symm
  rw [hball_iff, isRoundMap_iff']
  simp only [hc, true_and]
  push Not
  simp only [isMinOn_iff]
  constructor
  · rintro ⟨U, hU, x, hx, y, hy, hmin⟩
    exact ⟨U, hU, x, hx, y, hy, fun u hu ↦ NNReal.coe_le_coe.mpr (hmin u hu)⟩
  · rintro ⟨U, hU, x, hx, y, hy, hmin⟩
    exact ⟨U, hU, x, hx, y, hy, fun u hu ↦ NNReal.coe_le_coe.mp (hmin u hu)⟩

/-- Metric characterization of sleekness failure: in a metric space with at least two points,
interior of closed balls equals open balls for all centers and positive radii iff there is no open
set `U` and point `x ∈ U` such that `u ↦ dist x u` attains a maximum on `U`. -/
theorem not_metric_sleek_iff_exists_isMaxOn {X : Type*} [MetricSpace X] [Nontrivial X] :
    (¬ ∀ x : X, ∀ r : ℝ, 0 < r → interior (Metric.closedBall x r) = Metric.ball x r) ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ U, ∃ y ∈ U, IsMaxOn (fun u ↦ dist x u) U y := by
  let f : X × X → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
  have hc : Continuous f := continuous_dist.subtype_mk _
  have hball_iff :
      (∀ x : X, ∀ r : ℝ, 0 < r → interior (Metric.closedBall x r) = Metric.ball x r) ↔
        IsSleekMap f :=
    (isSleekMap_dist_iff_interior_closedBall_eq (X := X)).symm
  rw [hball_iff, isSleekMap_iff']
  simp only [hc, true_and]
  push Not
  simp only [isMaxOn_iff]
  constructor
  · rintro ⟨U, hU, x, hx, y, hy, hmax⟩
    exact ⟨U, hU, x, hx, y, hy, fun u hu ↦ NNReal.coe_le_coe.mpr (hmax u hu)⟩
  · rintro ⟨U, hU, x, hx, y, hy, hmax⟩
    exact ⟨U, hU, x, hx, y, hy, fun u hu ↦ NNReal.coe_le_coe.mp (hmax u hu)⟩

/-! ### Zero-Set Separation in $T_1$ Spaces and Ball Equivalence -/

/-- Every round map on a $T_1$ space vanishes only on the diagonal. -/
theorem IsRoundMap.eq_of_eq_zero {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : X × X → ℝ≥0} (hf : IsRoundMap f) : ∀ x y : X, f (x, y) = 0 → x = y := by
  intro x y hxy
  by_contra hne
  have hy_mem : y ∈ ({x}ᶜ : Set X) := fun h ↦ hne h.symm
  have hx_not : x ∉ ({x}ᶜ : Set X) := fun h ↦ h rfl
  obtain ⟨u, _, hlt⟩ := hf.exists_lt isOpen_compl_singleton hx_not hy_mem
  rw [hxy] at hlt
  exact (not_lt_zero (a := f (x, u))) hlt

/-- Counterexample showing the converse of `IsRoundMap.eq_of_eq_zero` fails: on the $T_1$
subspace `[0, 1] ∪ [2, 3]` of `ℝ`, the Euclidean distance satisfies `f (x, y) = 0 → x = y`, yet
is not a round map because `[2, 3]` is a compact nonempty clopen subset. -/
theorem twoIntervals_counterexample_prop_p8_converse :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3
    let f : ↥S × ↥S → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
    T1Space ↥S ∧ Nontrivial ↥S ∧ Continuous f ∧
      (∀ x y : ↥S, f (x, y) = 0 → x = y) ∧ ¬ IsRoundMap f := by
  dsimp only
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3
  let f : ↥S × ↥S → ℝ≥0 := fun p ↦ ⟨dist p.1 p.2, dist_nonneg⟩
  refine ⟨inferInstance, ?_, continuous_dist.subtype_mk _,
    fun x y h ↦ dist_eq_zero.mp (congrArg Subtype.val h), fun hf ↦ ?_⟩
  · refine ⟨⟨⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩, ?_⟩⟩
    simp [Subtype.ext_iff]
  · let U : Set ↥S := {u : ↥S | (3 / 2 : ℝ) < (u : ℝ)}
    have hU : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
    let x : ↥S := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩
    let y : ↥S := ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩
    have hx : x ∉ U := by simp [U, x]; norm_num
    have hy : y ∈ U := by simp [U, y]; norm_num
    obtain ⟨u, hu, hlt⟩ := hf.exists_lt hU hx hy
    have hu_ge : (2 : ℝ) ≤ (u : ℝ) := by
      rcases u.2 with hu1 | hu2
      · linarith [hu1.2, show (3 / 2 : ℝ) < (u : ℝ) from hu]
      · exact hu2.1
    have hle : f (x, y) ≤ f (x, u) := by
      change dist x y ≤ dist x u
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have hx0 : (x : ℝ) = 0 := rfl
      have hy2 : (y : ℝ) = 2 := rfl
      rw [hx0, hy2]
      simp only [zero_sub, abs_neg]
      rw [abs_of_pos two_pos, abs_of_pos (by linarith)]
      exact hu_ge
    exact (not_lt_of_ge hle) hlt

/-- Counterexample showing that the converse of the $T_1$ generalized-ball characterization fails
without the separation condition `f (x, y) = 0 → x = y`: the identically zero map on `ℝ` satisfies
`closure (roundOpenBall f x r) = roundClosedBall f x r` for all `r > 0`, yet is not round. -/
theorem zeroMap_real_counterexample_cor_c3 :
    let f : ℝ × ℝ → ℝ≥0 := fun _ ↦ 0
    T1Space ℝ ∧ Nontrivial ℝ ∧ Continuous f ∧ (∀ x : ℝ, f (x, x) = 0) ∧
      (∀ x : ℝ, ∀ r : ℝ, 0 < r → closure (roundOpenBall f x r) = roundClosedBall f x r) ∧
      ¬ IsRoundMap f := by
  dsimp only
  refine ⟨inferInstance, inferInstance, continuous_const, fun _ ↦ rfl, fun x r hr ↦ ?_, fun hf ↦ ?_⟩
  · have hopen : roundOpenBall (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0)) x r = Set.univ := by
      ext y
      simp only [mem_roundOpenBall_iff, NNReal.coe_zero, Set.mem_univ, iff_true]
      exact hr
    have hclosed : roundClosedBall (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0)) x r = Set.univ := by
      ext y
      simp only [mem_roundClosedBall_iff, NNReal.coe_zero, Set.mem_univ, iff_true]
      exact hr.le
    rw [hopen, hclosed, closure_univ]
  · exact zero_ne_one (hf.eq_of_eq_zero 0 1 rfl)

/-- Repaired $T_1$ generalized-ball equivalence for round maps: a continuous map vanishing on the
diagonal on a $T_1$ space is a round map iff every positive-radius open ball has closure equal to
the corresponding closed ball and `f` separates distinct points from `0`. -/
theorem isRoundMap_iff_closure_ball_and_eq_of_zero {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : X × X → ℝ≥0} (hc : Continuous f) (hdiag : ∀ x, f (x, x) = 0) :
    IsRoundMap f ↔
      (∀ x : X, ∀ r : ℝ, 0 < r → closure (roundOpenBall f x r) = roundClosedBall f x r) ∧
      (∀ x y, f (x, y) = 0 → x = y) :=
  ⟨fun hf ↦ ⟨hf.closure_roundOpenBall_eq hc hdiag, hf.eq_of_eq_zero⟩,
    fun ⟨hball, hzero⟩ ↦ isRoundMap_of_closure_roundOpenBall_eq hc hzero hball⟩

/-! ### Pairwise-Union Criteria -/

/-- If a continuous map `f : X × X → ℝ≥0` restricts to a round map on every pairwise union
`Y α ∪ Y β`, then it restricts to a round map on the union `⋃ α, Y α`. -/
theorem isRoundMap_iUnion_of_pairwise {X : Type*} [TopologicalSpace X] {J : Type*}
    (Y : J → Set X) {f : X × X → ℝ≥0} (hc : Continuous f)
    (h : ∀ α β : J, IsRoundMap (fun p : ↥(Y α ∪ Y β) × ↥(Y α ∪ Y β) ↦ f (p.1, p.2))) :
    IsRoundMap (fun p : ↥(⋃ α, Y α) × ↥(⋃ α, Y α) ↦ f (p.1, p.2)) := by
  refine isRoundMap_iff'.mpr
    ⟨hc.comp (continuous_subtype_val.prodMap continuous_subtype_val), ?_⟩
  intro U hU x hx y hy
  obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp x.2
  obtain ⟨β, hyβ⟩ := Set.mem_iUnion.mp y.2
  let ι : ↥(Y α ∪ Y β) → ↥(⋃ γ, Y γ) := fun z ↦
    ⟨z.1, z.2.elim (fun hz ↦ Set.mem_iUnion_of_mem α hz) (fun hz ↦ Set.mem_iUnion_of_mem β hz)⟩
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  let V : Set ↥(Y α ∪ Y β) := ι ⁻¹' U
  have hV : IsOpen V := hU.preimage hι_cont
  let x' : ↥(Y α ∪ Y β) := ⟨x.1, Or.inl hxα⟩
  let y' : ↥(Y α ∪ Y β) := ⟨y.1, Or.inr hyβ⟩
  have hx' : x' ∉ V := fun hmem ↦ hx (by simpa [V, ι, x'] using hmem)
  have hy' : y' ∈ V := by simpa [V, ι, y'] using hy
  obtain ⟨u', hu', hlt⟩ := (h α β).exists_lt hV hx' hy'
  exact ⟨ι u', hu', hlt⟩

/-- If a continuous map `f : X × X → ℝ≥0` restricts to a sleek map on every pairwise union
`Y α ∪ Y β`, then it restricts to a sleek map on the union `⋃ α, Y α`. -/
theorem isSleekMap_iUnion_of_pairwise {X : Type*} [TopologicalSpace X] {J : Type*}
    (Y : J → Set X) {f : X × X → ℝ≥0} (hc : Continuous f)
    (h : ∀ α β : J, IsSleekMap (fun p : ↥(Y α ∪ Y β) × ↥(Y α ∪ Y β) ↦ f (p.1, p.2))) :
    IsSleekMap (fun p : ↥(⋃ α, Y α) × ↥(⋃ α, Y α) ↦ f (p.1, p.2)) := by
  refine isSleekMap_iff'.mpr
    ⟨hc.comp (continuous_subtype_val.prodMap continuous_subtype_val), ?_⟩
  intro U hU x hx y hy
  obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp x.2
  obtain ⟨β, hyβ⟩ := Set.mem_iUnion.mp y.2
  let ι : ↥(Y α ∪ Y β) → ↥(⋃ γ, Y γ) := fun z ↦
    ⟨z.1, z.2.elim (fun hz ↦ Set.mem_iUnion_of_mem α hz) (fun hz ↦ Set.mem_iUnion_of_mem β hz)⟩
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  let V : Set ↥(Y α ∪ Y β) := ι ⁻¹' U
  have hV : IsOpen V := hU.preimage hι_cont
  let x' : ↥(Y α ∪ Y β) := ⟨x.1, Or.inl hxα⟩
  let y' : ↥(Y α ∪ Y β) := ⟨y.1, Or.inr hyβ⟩
  have hx' : x' ∈ V := by simpa [V, ι, x'] using hx
  have hy' : y' ∈ V := by simpa [V, ι, y'] using hy
  obtain ⟨u', hu', hlt⟩ := (h α β).exists_gt hV hx' hy'
  exact ⟨ι u', hu', hlt⟩

/-! ### Connected-Component Unions, Kirch Space Counterexample, and Repaired Equivalences -/

/-- Forward direction of the connected-component union criterion for round spaces: in a locally
connected round space, the union of any two connected components is round. -/
theorem isRoundSpace_connectedComponent_union_of_isRoundSpace {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (hX : IsRoundSpace X) :
    ∀ x y : X, connectedComponent x ≠ connectedComponent y →
      IsRoundSpace ↥(connectedComponent x ∪ connectedComponent y) :=
  fun _ _ _ ↦
    isRoundSpace_of_isOpen (isOpen_connectedComponent.union isOpen_connectedComponent) hX

/-- Forward direction of the connected-component union criterion for sleek spaces: in a locally
connected sleek space, the union of any two connected components is sleek. -/
theorem isSleekSpace_connectedComponent_union_of_isSleekSpace {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (hX : IsSleekSpace X) :
    ∀ x y : X, connectedComponent x ≠ connectedComponent y →
      IsSleekSpace ↥(connectedComponent x ∪ connectedComponent y) :=
  fun _ _ _ ↦
    isSleekSpace_of_isOpen (isOpen_connectedComponent.union isOpen_connectedComponent) hX

/-- Counterexample showing that the converse connected-component criterion for sleek spaces fails
when `X` is connected: `[0, 1]` is nontrivial, Hausdorff, locally connected, and connected (so it
has no pairs of distinct connected components), yet is compact and therefore not sleek. -/
theorem unitInterval_counterexample_prop_p7_sleek :
    let I := ↥(Set.Icc (0 : ℝ) 1)
    Nontrivial I ∧ T2Space I ∧ LocallyConnectedSpace I ∧ ConnectedSpace I ∧
      (∀ x y : I, connectedComponent x ≠ connectedComponent y →
        IsSleekSpace ↥(connectedComponent x ∪ connectedComponent y)) ∧
      ¬ IsSleekSpace I := by
  dsimp only
  let I := ↥(Set.Icc (0 : ℝ) 1)
  have hI_conn : ConnectedSpace I :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hI_loc : LocallyConnectedSpace I := by
    rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
    intro x U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball x ε, hball, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    refine ⟨⟨x, Metric.mem_ball_self hε⟩, ?_⟩
    have himg : Subtype.val '' Metric.ball x ε =
        Set.Icc (0 : ℝ) 1 ∩ Set.Ioo ((x : ℝ) - ε) ((x : ℝ) + ε) := by
      ext r
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hdist : |(z : ℝ) - (x : ℝ)| < ε := by
          simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hz
        rw [abs_sub_lt_iff] at hdist
        exact ⟨z.2, by linarith, by linarith⟩
      · rintro ⟨hrI, hr1, hr2⟩
        refine ⟨⟨r, hrI⟩, ?_, rfl⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith, by linarith⟩
    have hord : (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo ((x : ℝ) - ε) ((x : ℝ) + ε)).OrdConnected :=
      Set.ordConnected_Icc.inter Set.ordConnected_Ioo
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ hord.isPreconnected)
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, by simp⟩⟩,
    inferInstance, hI_loc, hI_conn, ?_, not_isSleekSpace_of_compactSpace⟩
  intro x y hne
  have hx_eq : connectedComponent x = Set.univ := PreconnectedSpace.connectedComponent_eq_univ x
  have hy_eq : connectedComponent y = Set.univ := PreconnectedSpace.connectedComponent_eq_univ y
  exact absurd (hx_eq.trans hy_eq.symm) hne

private lemma coprime_div_gcd_of_squarefree {a b : ℕ} (ha : Squarefree a) :
    Nat.Coprime (a / Nat.gcd a b) b := by
  refine Nat.coprime_of_dvd fun p hp hpdvd hpb ↦ ?_
  have hdiv_dvd : a / Nat.gcd a b ∣ a := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)
  have hpa : p ∣ a := hpdvd.trans hdiv_dvd
  have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have hpp : p * p ∣ a := by
    have heq : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    rw [← heq]
    exact mul_dvd_mul hpgcd hpdvd
  exact hp.not_isUnit (ha p hpp)

private lemma isConnected_kirch_arithProg {a b : ℕ+} (hcop : Nat.Coprime (a : ℕ) (b : ℕ))
    (hsq : Squarefree (b : ℕ)) : IsConnected (KirchSpace.arithProg a b) := by
  refine ⟨KirchSpace.arithProg_nonempty a b, ?_⟩
  let S : Set KirchSpace := KirchSpace.arithProg a b
  have hS_open : IsOpen S := KirchSpace.isOpen_arithProg hcop hsq
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U₁ U₂ hU₁ hU₂ hsub hdisj
  by_contra hnot
  push Not at hnot
  obtain ⟨y₂, hy₂S, hy₂nU₁⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y₁, hy₁S, hy₁nU₂⟩ := Set.not_subset.mp hnot.2
  have hy₁U : y₁ ∈ U₁ := (hsub hy₁S).resolve_right hy₁nU₂
  have hy₂U : y₂ ∈ U₂ := (hsub hy₂S).resolve_left hy₂nU₁
  have hW₁_open : IsOpen (S ∩ U₁) := hS_open.inter hU₁
  have hW₂_open : IsOpen (S ∩ U₂) := hS_open.inter hU₂
  obtain ⟨b₁, _, hsq₁, hsub₁⟩ :=
    KirchSpace.exists_squarefree_coprime_arithProg_subset hW₁_open ⟨hy₁S, hy₁U⟩
  obtain ⟨b₂, _, hsq₂, hsub₂⟩ :=
    KirchSpace.exists_squarefree_coprime_arithProg_subset hW₂_open ⟨hy₂S, hy₂U⟩
  let b₁' : ℕ := (b₁ : ℕ) / Nat.gcd (b₁ : ℕ) (b : ℕ)
  let b₂' : ℕ := (b₂ : ℕ) / Nat.gcd (b₂ : ℕ) (b : ℕ)
  have hb₁'_pos : 0 < b₁' :=
    Nat.div_pos (Nat.gcd_le_left (b : ℕ) b₁.pos) (Nat.gcd_pos_of_pos_left _ b₁.pos)
  have hb₂'_pos : 0 < b₂' :=
    Nat.div_pos (Nat.gcd_le_left (b : ℕ) b₂.pos) (Nat.gcd_pos_of_pos_left _ b₂.pos)
  let m : ℕ := Nat.lcm b₁' b₂'
  have hm_pos : 0 < m := Nat.lcm_pos hb₁'_pos hb₂'_pos
  have hcop₁ : Nat.Coprime b₁' (b : ℕ) := coprime_div_gcd_of_squarefree hsq₁
  have hcop₂ : Nat.Coprime b₂' (b : ℕ) := coprime_div_gcd_of_squarefree hsq₂
  have hcop_m : Nat.Coprime m (b : ℕ) :=
    (hcop₁.mul_left hcop₂).coprime_dvd_left (Nat.lcm_dvd_mul b₁' b₂')
  let mPN : ℕ+ := ⟨m, hm_pos⟩
  have hgcd_dvd : ((Nat.gcd (b : ℕ) (mPN : ℕ) : ℕ) : ℤ) ∣
      ((mPN : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    rw [show (mPN : ℕ) = m from rfl, hcop_m.symm.gcd_eq_one]
    exact one_dvd _
  obtain ⟨z, hzS, hzm⟩ := PNat.arithProg_inter_nonempty_of_gcd_dvd hgcd_dvd
  have hm_dvd_z : m ∣ (z : ℕ) := by
    rcases PNat.mem_arithProg_iff.mp hzm with ⟨k, hk⟩
    exact ⟨1 + k, by dsimp [mPN] at hk; linarith⟩
  let zk : KirchSpace := ⟨z⟩
  have hzk_S : zk ∈ S := hzS
  have hz_mod_b : (z : ℕ) ≡ (a : ℕ) [MOD (b : ℕ)] := (PNat.mem_arithProg_iff_le_and_modEq.mp hzS).2
  have hy₁_mod_b : y₁.natVal ≡ (a : ℕ) [MOD (b : ℕ)] :=
    (PNat.mem_arithProg_iff_le_and_modEq.mp hy₁S).2
  have hy₂_mod_b : y₂.natVal ≡ (a : ℕ) [MOD (b : ℕ)] :=
    (PNat.mem_arithProg_iff_le_and_modEq.mp hy₂S).2
  have hzk_clos₁ : zk ∈ closure (KirchSpace.arithProg y₁.val b₁) := by
    rw [KirchSpace.mem_closure_arithProg_iff]
    intro p hp hpb₁
    by_cases hpb : p ∣ (b : ℕ)
    · right
      exact (hz_mod_b.trans hy₁_mod_b.symm).of_dvd hpb
    · left
      have hpgcd : ¬ p ∣ Nat.gcd (b₁ : ℕ) (b : ℕ) := fun h ↦ hpb (h.trans (Nat.gcd_dvd_right _ _))
      have heq₁ : Nat.gcd (b₁ : ℕ) (b : ℕ) * b₁' = (b₁ : ℕ) :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hpb₁' : p ∣ b₁' := (hp.dvd_mul.mp (by rwa [heq₁])).resolve_left hpgcd
      exact hpb₁'.trans ((Nat.dvd_lcm_left b₁' b₂').trans hm_dvd_z)
  have hzk_clos₂ : zk ∈ closure (KirchSpace.arithProg y₂.val b₂) := by
    rw [KirchSpace.mem_closure_arithProg_iff]
    intro p hp hpb₂
    by_cases hpb : p ∣ (b : ℕ)
    · right
      exact (hz_mod_b.trans hy₂_mod_b.symm).of_dvd hpb
    · left
      have hpgcd : ¬ p ∣ Nat.gcd (b₂ : ℕ) (b : ℕ) := fun h ↦ hpb (h.trans (Nat.gcd_dvd_right _ _))
      have heq₂ : Nat.gcd (b₂ : ℕ) (b : ℕ) * b₂' = (b₂ : ℕ) :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hpb₂' : p ∣ b₂' := (hp.dvd_mul.mp (by rwa [heq₂])).resolve_left hpgcd
      exact hpb₂'.trans ((Nat.dvd_lcm_right b₁' b₂').trans hm_dvd_z)
  have hzk_W₁ : zk ∈ closure (S ∩ U₁) := closure_mono hsub₁ hzk_clos₁
  have hzk_W₂ : zk ∈ closure (S ∩ U₂) := closure_mono hsub₂ hzk_clos₂
  rcases hsub hzk_S with h1 | h2
  · obtain ⟨w, hwW₁, hwW₂⟩ := mem_closure_iff.mp hzk_W₂ (S ∩ U₁) hW₁_open ⟨hzk_S, h1⟩
    have hw_mem : w ∈ S ∩ (U₁ ∩ U₂) := ⟨hwW₁.1, hwW₁.2, hwW₂.2⟩
    rw [hdisj] at hw_mem
    exact hw_mem
  · obtain ⟨w, hwW₂, hwW₁⟩ := mem_closure_iff.mp hzk_W₁ (S ∩ U₂) hW₂_open ⟨hzk_S, h2⟩
    have hw_mem : w ∈ S ∩ (U₁ ∩ U₂) := ⟨hwW₁.1, hwW₁.2, hwW₂.2⟩
    rw [hdisj] at hw_mem
    exact hw_mem

/-- `KirchSpace` is locally connected: every neighborhood of `x` contains a basic coprime
squarefree-step arithmetic progression, which is open and connected. -/
theorem locallyConnectedSpace_kirchSpace : LocallyConnectedSpace KirchSpace := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨b, hcop, hsq, hsub⟩ := KirchSpace.exists_squarefree_coprime_arithProg_subset hV_open hxV
  exact ⟨KirchSpace.arithProg x.val b, hsub.trans hVU, KirchSpace.isOpen_arithProg hcop hsq,
    KirchSpace.mk_mem_arithProg x.val b, isConnected_kirch_arithProg hcop hsq⟩

private lemma kirchSpace_continuous_const {g : KirchSpace → ℝ≥0} (hg : Continuous g)
    (x y : KirchSpace) : g x = g y := by
  by_contra hne
  let h : KirchSpace → ℝ := fun z ↦ (g z : ℝ)
  have hh_cont : Continuous h := NNReal.continuous_coe.comp hg
  have hrange_pre : IsPreconnected (Set.range h) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image h hh_cont.continuousOn
  have hrange_ord : (Set.range h).OrdConnected := isPreconnected_iff_ordConnected.mp hrange_pre
  have hne' : h x ≠ h y := fun heq ↦ hne (NNReal.coe_injective heq)
  have hIcc_count : ∀ a b : ℝ, a < b → a ∈ Set.range h → b ∈ Set.range h → False := by
    intro a b hab ha hb
    have hsub : Set.Icc a b ⊆ Set.range h := hrange_ord.out ha hb
    have hcnt : (Set.Icc a b).Countable := (Set.countable_range h).mono hsub
    exact (not_le_of_gt hab) (Cardinal.Real.Icc_countable_iff.mp hcnt)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hIcc_count (h x) (h y) hlt (Set.mem_range_self x) (Set.mem_range_self y)
  · exact hIcc_count (h y) (h x) hgt (Set.mem_range_self y) (Set.mem_range_self x)

/-- Counterexample showing that the converse connected-component criterion fails for BOTH roundness
and sleekness on connected locally connected Hausdorff spaces: `KirchSpace` is nontrivial,
Hausdorff, locally connected, and connected (so it has no pairs of distinct connected components),
yet every continuous map `KirchSpace → ℝ≥0` is constant, so `KirchSpace` is neither round nor
sleek. -/
theorem kirchSpace_not_isRoundSpace_not_isSleekSpace :
    Nontrivial KirchSpace ∧ T2Space KirchSpace ∧ LocallyConnectedSpace KirchSpace ∧
      ConnectedSpace KirchSpace ∧
      (∀ x y : KirchSpace, connectedComponent x ≠ connectedComponent y →
        IsRoundSpace ↥(connectedComponent x ∪ connectedComponent y) ∧
        IsSleekSpace ↥(connectedComponent x ∪ connectedComponent y)) ∧
      ¬ IsRoundSpace KirchSpace ∧ ¬ IsSleekSpace KirchSpace := by
  refine ⟨inferInstance, inferInstance, locallyConnectedSpace_kirchSpace, inferInstance,
    fun x y hne ↦ ?_, ?_, ?_⟩
  · have hx_eq : connectedComponent x = Set.univ := PreconnectedSpace.connectedComponent_eq_univ x
    have hy_eq : connectedComponent y = Set.univ := PreconnectedSpace.connectedComponent_eq_univ y
    exact absurd (hx_eq.trans hy_eq.symm) hne
  · intro hround
    obtain ⟨f, hf⟩ := isRoundSpace_iff.mp hround
    let x := KirchSpace.ofNat 1
    let y := KirchSpace.ofNat 2
    have hne : x ≠ y := by decide
    have hU : IsOpen ({x}ᶜ : Set KirchSpace) := isOpen_compl_singleton
    have hx_not : x ∉ ({x}ᶜ : Set KirchSpace) := fun h ↦ h rfl
    have hy_mem : y ∈ ({x}ᶜ : Set KirchSpace) := fun h ↦ hne h.symm
    obtain ⟨u, _, hlt⟩ := hf.exists_lt hU hx_not hy_mem
    have hcont : Continuous (fun z : KirchSpace ↦ f (x, z)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    rw [kirchSpace_continuous_const hcont u y] at hlt
    exact (lt_irrefl _) hlt
  · intro hsleek
    obtain ⟨f, hf⟩ := isSleekSpace_iff.mp hsleek
    let x := KirchSpace.ofNat 1
    obtain ⟨u, _, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ x)
    have hcont : Continuous (fun z : KirchSpace ↦ f (x, z)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    rw [kirchSpace_continuous_const hcont u x] at hlt
    exact (lt_irrefl _) hlt

/-- Repaired connected-component union characterization for round spaces: a disconnected, nonempty,
locally connected space is round iff the union of every pair of distinct connected components is
round. -/
theorem isRoundSpace_iff_forall_pair_connectedComponent {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [Nonempty X] (hdisc : ¬ ConnectedSpace X) :
    IsRoundSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        IsRoundSpace ↥(connectedComponent x ∪ connectedComponent y) := by
  classical
  refine ⟨fun hX ↦ isRoundSpace_connectedComponent_union_of_isRoundSpace hX, fun h ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hex : ∃ x₁ : X, connectedComponent x₁ ≠ connectedComponent x₀ := by
    by_contra hnot
    push Not at hnot
    have huniv : connectedComponent x₀ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ (hnot x) ▸ mem_connectedComponent
    exact hdisc (connectedSpace_iff_univ.mpr (huniv ▸ isConnected_connectedComponent))
  obtain ⟨x₁, h01⟩ := hex
  let other (C : Set X) : X := if C = connectedComponent x₀ then x₁ else x₀
  have hother_ne : ∀ a : X,
      connectedComponent (other (connectedComponent a)) ≠ connectedComponent a := by
    intro a
    dsimp only [other]
    split_ifs with hC
    · rw [hC]; exact h01
    · exact Ne.symm hC
  have hother_ne_set : ∀ {C : Set X} {a : X},
      connectedComponent a = C → connectedComponent (other C) ≠ connectedComponent a := by
    intro C a ha
    rw [← ha]
    exact hother_ne a
  let pieceMap (C : Set X) : X × X → ℝ≥0 := fun p ↦
    if hC : ∃ a : X, connectedComponent a = C then
      let a := hC.choose
      let ha : connectedComponent a = C := hC.choose_spec
      let S := connectedComponent (other C) ∪ connectedComponent a
      let f := (isRoundSpace_iff.mp (h (other C) a (hother_ne_set ha))).choose
      if hp1 : p.1 ∈ S then
        if hp2 : p.2 ∈ S then f (⟨p.1, hp1⟩, ⟨p.2, hp2⟩) else 0
      else 0
    else 0
  have hpiece_prop : ∀ C : Set X, ∀ a : X, connectedComponent a = C →
      ∃ (a' : X) (ha' : connectedComponent a' = C)
        (f : ↥(connectedComponent (other C) ∪ connectedComponent a') ×
            ↥(connectedComponent (other C) ∪ connectedComponent a') → ℝ≥0),
        IsRoundMap f ∧
        ∀ u v (hu : u ∈ connectedComponent (other C) ∪ connectedComponent a')
          (hv : v ∈ connectedComponent (other C) ∪ connectedComponent a'),
          pieceMap C (u, v) = f (⟨u, hu⟩, ⟨v, hv⟩) := by
    intro C a ha
    have hC : ∃ a' : X, connectedComponent a' = C := ⟨a, ha⟩
    refine ⟨hC.choose, hC.choose_spec,
      (isRoundSpace_iff.mp (h (other C) hC.choose (hother_ne_set hC.choose_spec))).choose,
      (isRoundSpace_iff.mp (h (other C) hC.choose (hother_ne_set hC.choose_spec))).choose_spec,
      fun u v hu hv ↦ ?_⟩
    simp only [pieceMap, hC, ↓reduceDIte, hu, hv]
  let F : X × X → ℝ≥0 := fun p ↦
    if connectedComponent p.1 = connectedComponent p.2
      then pieceMap (connectedComponent p.2) p
      else pieceMap (connectedComponent p.2) (other (connectedComponent p.2), p.2)
  refine isRoundSpace_iff.mpr ⟨F, isRoundMap_iff'.mpr ⟨?_, ?_⟩⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    obtain ⟨a', ha', f, hf_round, hpiece_eq⟩ := hpiece_prop (connectedComponent y) y rfl
    let C := connectedComponent y
    let S := connectedComponent (other C) ∪ connectedComponent a'
    have hN_open : IsOpen (connectedComponent x ×ˢ C) :=
      isOpen_connectedComponent.prod isOpen_connectedComponent
    have hxy_N : (x, y) ∈ connectedComponent x ×ˢ C :=
      ⟨mem_connectedComponent, mem_connectedComponent⟩
    by_cases hxy : connectedComponent x = C
    · have hN_sub : connectedComponent x ×ˢ C ⊆ S ×ˢ S := by
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        have hu' : u ∈ C := hxy ▸ hu
        have ha_mem : ∀ z ∈ C, z ∈ connectedComponent a' := fun z hz ↦ ha' ▸ hz
        exact ⟨Or.inr (ha_mem u hu'), Or.inr (ha_mem v hv)⟩
      let g : ↥(connectedComponent x ×ˢ C) → ℝ≥0 := fun p ↦
        f (⟨p.1.1, (hN_sub p.2).1⟩, ⟨p.1.2, (hN_sub p.2).2⟩)
      have hg_cont : Continuous g := by
        refine hf_round.continuous.comp ?_
        exact (continuous_subtype_val.fst.subtype_mk _).prodMk
          (continuous_subtype_val.snd.subtype_mk _)
      refine continuousAt_of_open_piece hN_open g hg_cont (fun p hp ↦ ?_) hxy_N
      have hp1 : connectedComponent p.1 = connectedComponent x := (connectedComponent_eq hp.1).symm
      have hp2 : connectedComponent p.2 = C := (connectedComponent_eq hp.2).symm
      have hpeq : connectedComponent p.1 = connectedComponent p.2 := hp1.trans (hxy.trans hp2.symm)
      dsimp only [F, g]
      split_ifs
      rw [hp2]
      exact hpiece_eq p.1 p.2 (hN_sub hp).1 (hN_sub hp).2
    · have hother_mem : other C ∈ S := Or.inl mem_connectedComponent
      have hC_sub : C ⊆ S := fun v hv ↦ Or.inr (ha' ▸ hv)
      let g : ↥(connectedComponent x ×ˢ C) → ℝ≥0 := fun p ↦
        f (⟨other C, hother_mem⟩, ⟨p.1.2, hC_sub p.2.2⟩)
      have hg_cont : Continuous g := by
        refine hf_round.continuous.comp ?_
        exact continuous_const.prodMk (continuous_subtype_val.snd.subtype_mk _)
      refine continuousAt_of_open_piece hN_open g hg_cont (fun p hp ↦ ?_) hxy_N
      have hp1 : connectedComponent p.1 = connectedComponent x := (connectedComponent_eq hp.1).symm
      have hp2 : connectedComponent p.2 = C := (connectedComponent_eq hp.2).symm
      have hpne : connectedComponent p.1 ≠ connectedComponent p.2 := by
        rw [hp1, hp2]; exact hxy
      dsimp only [F, g]
      split_ifs
      · exact absurd ‹_› hpne
      · rw [hp2]
        exact hpiece_eq (other C) p.2 hother_mem (hC_sub hp.2)
  · intro U hU x hx y hy
    let C := connectedComponent y
    obtain ⟨a', ha', f, hf_round, hpiece_eq⟩ := hpiece_prop C y rfl
    let S := connectedComponent (other C) ∪ connectedComponent a'
    let ι : ↥S → X := Subtype.val
    let V : Set ↥S := ι ⁻¹' (U ∩ C)
    have hV : IsOpen V := (hU.inter isOpen_connectedComponent).preimage continuous_subtype_val
    have hy_S : y ∈ S := Or.inr (ha' ▸ mem_connectedComponent)
    have hy' : (⟨y, hy_S⟩ : ↥S) ∈ V := ⟨hy, mem_connectedComponent⟩
    by_cases hxy : connectedComponent x = C
    · have hx_C : x ∈ C := hxy ▸ mem_connectedComponent
      have hx_S : x ∈ S := Or.inr (ha' ▸ hx_C)
      have hx' : (⟨x, hx_S⟩ : ↥S) ∉ V := fun hmem ↦ hx hmem.1
      obtain ⟨u', hu', hlt⟩ := hf_round.exists_lt hV hx' hy'
      have hu_C : u'.1 ∈ C := hu'.2
      have hCu : connectedComponent u'.1 = C := (connectedComponent_eq hu_C).symm
      have hxu : connectedComponent x = connectedComponent u'.1 := hxy.trans hCu.symm
      have hF1 : F (x, u'.1) = f (⟨x, hx_S⟩, u') := by
        dsimp only [F]
        split_ifs
        rw [hCu, hpiece_eq x u'.1 hx_S u'.2]
      have hF2 : F (x, y) = f (⟨x, hx_S⟩, ⟨y, hy_S⟩) := by
        dsimp only [F]
        split_ifs
        · exact hpiece_eq x y hx_S hy_S
        · exact absurd hxy ‹_›
      refine ⟨u'.1, hu'.1, ?_⟩
      rw [hF1, hF2]
      exact hlt
    · have hother_S : other C ∈ S := Or.inl mem_connectedComponent
      have hother_not_C : other C ∉ C := fun hmem ↦
        hother_ne y (connectedComponent_eq hmem).symm
      have hx' : (⟨other C, hother_S⟩ : ↥S) ∉ V := fun hmem ↦ hother_not_C hmem.2
      obtain ⟨u', hu', hlt⟩ := hf_round.exists_lt hV hx' hy'
      have hu_C : u'.1 ∈ C := hu'.2
      have hCu : connectedComponent u'.1 = C := (connectedComponent_eq hu_C).symm
      have hxu : connectedComponent x ≠ connectedComponent u'.1 := by
        rw [hCu]; exact hxy
      have hF1 : F (x, u'.1) = f (⟨other C, hother_S⟩, u') := by
        dsimp only [F]
        split_ifs
        · exact absurd ‹_› hxu
        · rw [hCu, hpiece_eq (other C) u'.1 hother_S u'.2]
      have hF2 : F (x, y) = f (⟨other C, hother_S⟩, ⟨y, hy_S⟩) := by
        dsimp only [F]
        split_ifs
        · exact absurd ‹_› hxy
        · exact hpiece_eq (other C) y hother_S hy_S
      refine ⟨u'.1, hu'.1, ?_⟩
      rw [hF1, hF2]
      exact hlt

/-- Repaired connected-component union characterization for sleek spaces: a disconnected, nonempty,
locally connected space is sleek iff the union of every pair of distinct connected components is
sleek. -/
theorem isSleekSpace_iff_forall_pair_connectedComponent {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [Nonempty X] (hdisc : ¬ ConnectedSpace X) :
    IsSleekSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        IsSleekSpace ↥(connectedComponent x ∪ connectedComponent y) := by
  classical
  refine ⟨fun hX ↦ isSleekSpace_connectedComponent_union_of_isSleekSpace hX, fun h ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hex : ∃ x₁ : X, connectedComponent x₁ ≠ connectedComponent x₀ := by
    by_contra hnot
    push Not at hnot
    have huniv : connectedComponent x₀ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ (hnot x) ▸ mem_connectedComponent
    exact hdisc (connectedSpace_iff_univ.mpr (huniv ▸ isConnected_connectedComponent))
  obtain ⟨x₁, h01⟩ := hex
  let other (C : Set X) : X := if C = connectedComponent x₀ then x₁ else x₀
  have hother_ne : ∀ a : X,
      connectedComponent (other (connectedComponent a)) ≠ connectedComponent a := by
    intro a
    dsimp only [other]
    split_ifs with hC
    · rw [hC]; exact h01
    · exact Ne.symm hC
  have hother_ne_set : ∀ {C : Set X} {a : X},
      connectedComponent a = C → connectedComponent (other C) ≠ connectedComponent a := by
    intro C a ha
    rw [← ha]
    exact hother_ne a
  let pieceMap (C : Set X) : X × X → ℝ≥0 := fun p ↦
    if hC : ∃ a : X, connectedComponent a = C then
      let a := hC.choose
      let ha : connectedComponent a = C := hC.choose_spec
      let S := connectedComponent (other C) ∪ connectedComponent a
      let f := (isSleekSpace_iff.mp (h (other C) a (hother_ne_set ha))).choose
      if hp1 : p.1 ∈ S then
        if hp2 : p.2 ∈ S then f (⟨p.1, hp1⟩, ⟨p.2, hp2⟩) else 0
      else 0
    else 0
  have hpiece_prop : ∀ C : Set X, ∀ a : X, connectedComponent a = C →
      ∃ (a' : X) (ha' : connectedComponent a' = C)
        (f : ↥(connectedComponent (other C) ∪ connectedComponent a') ×
            ↥(connectedComponent (other C) ∪ connectedComponent a') → ℝ≥0),
        IsSleekMap f ∧
        ∀ u v (hu : u ∈ connectedComponent (other C) ∪ connectedComponent a')
          (hv : v ∈ connectedComponent (other C) ∪ connectedComponent a'),
          pieceMap C (u, v) = f (⟨u, hu⟩, ⟨v, hv⟩) := by
    intro C a ha
    have hC : ∃ a' : X, connectedComponent a' = C := ⟨a, ha⟩
    refine ⟨hC.choose, hC.choose_spec,
      (isSleekSpace_iff.mp (h (other C) hC.choose (hother_ne_set hC.choose_spec))).choose,
      (isSleekSpace_iff.mp (h (other C) hC.choose (hother_ne_set hC.choose_spec))).choose_spec,
      fun u v hu hv ↦ ?_⟩
    simp only [pieceMap, hC, ↓reduceDIte, hu, hv]
  let F : X × X → ℝ≥0 := fun p ↦
    if connectedComponent p.1 = connectedComponent p.2
      then pieceMap (connectedComponent p.1) p
      else 0
  refine isSleekSpace_iff.mpr ⟨F, isSleekMap_iff'.mpr ⟨?_, ?_⟩⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    obtain ⟨a', ha', f, hf_sleek, hpiece_eq⟩ := hpiece_prop (connectedComponent x) x rfl
    let C := connectedComponent x
    let S := connectedComponent (other C) ∪ connectedComponent a'
    have hN_open : IsOpen (C ×ˢ connectedComponent y) :=
      isOpen_connectedComponent.prod isOpen_connectedComponent
    have hxy_N : (x, y) ∈ C ×ˢ connectedComponent y :=
      ⟨mem_connectedComponent, mem_connectedComponent⟩
    by_cases hxy : C = connectedComponent y
    · have hN_sub : C ×ˢ connectedComponent y ⊆ S ×ˢ S := by
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        have hv' : v ∈ C := hxy.symm ▸ hv
        have ha_mem : ∀ z ∈ C, z ∈ connectedComponent a' := fun z hz ↦ ha' ▸ hz
        exact ⟨Or.inr (ha_mem u hu), Or.inr (ha_mem v hv')⟩
      let g : ↥(C ×ˢ connectedComponent y) → ℝ≥0 := fun p ↦
        f (⟨p.1.1, (hN_sub p.2).1⟩, ⟨p.1.2, (hN_sub p.2).2⟩)
      have hg_cont : Continuous g := by
        refine hf_sleek.continuous.comp ?_
        exact (continuous_subtype_val.fst.subtype_mk _).prodMk
          (continuous_subtype_val.snd.subtype_mk _)
      refine continuousAt_of_open_piece hN_open g hg_cont (fun p hp ↦ ?_) hxy_N
      have hp1 : connectedComponent p.1 = C := (connectedComponent_eq hp.1).symm
      have hp2 : connectedComponent p.2 = connectedComponent y := (connectedComponent_eq hp.2).symm
      have hpeq : connectedComponent p.1 = connectedComponent p.2 :=
        hp1.trans (hxy.trans hp2.symm)
      dsimp only [F, g]
      split_ifs
      rw [hp1]
      exact hpiece_eq p.1 p.2 (hN_sub hp).1 (hN_sub hp).2
    · refine continuousAt_of_open_piece hN_open (fun _ ↦ (0 : ℝ≥0)) continuous_const
        (fun p hp ↦ ?_) hxy_N
      have hp1 : connectedComponent p.1 = C := (connectedComponent_eq hp.1).symm
      have hp2 : connectedComponent p.2 = connectedComponent y := (connectedComponent_eq hp.2).symm
      have hpne : connectedComponent p.1 ≠ connectedComponent p.2 := by
        rw [hp1, hp2]; exact hxy
      dsimp only [F]
      split_ifs
      · exact absurd ‹_› hpne
      · rfl
  · intro U hU x hx y hy
    let C := connectedComponent x
    obtain ⟨a', ha', f, hf_sleek, hpiece_eq⟩ := hpiece_prop C x rfl
    let S := connectedComponent (other C) ∪ connectedComponent a'
    let ι : ↥S → X := Subtype.val
    let V : Set ↥S := ι ⁻¹' (U ∩ C)
    have hV : IsOpen V := (hU.inter isOpen_connectedComponent).preimage continuous_subtype_val
    have hx_S : x ∈ S := Or.inr (ha' ▸ mem_connectedComponent)
    have hx' : (⟨x, hx_S⟩ : ↥S) ∈ V := ⟨hx, mem_connectedComponent⟩
    by_cases hxy : C = connectedComponent y
    · have hy_S : y ∈ S := Or.inr (ha' ▸ (hxy ▸ mem_connectedComponent))
      have hy' : (⟨y, hy_S⟩ : ↥S) ∈ V := ⟨hy, hxy ▸ mem_connectedComponent⟩
      obtain ⟨u', hu', hlt⟩ := hf_sleek.exists_gt hV hx' hy'
      have hu_C : u'.1 ∈ C := hu'.2
      have hxu : connectedComponent x = connectedComponent u'.1 := connectedComponent_eq hu_C
      have hF1 : F (x, y) = f (⟨x, hx_S⟩, ⟨y, hy_S⟩) := by
        dsimp only [F]
        split_ifs
        · exact hpiece_eq x y hx_S hy_S
        · exact absurd hxy ‹_›
      have hF2 : F (x, u'.1) = f (⟨x, hx_S⟩, u') := by
        dsimp only [F]
        split_ifs
        exact hpiece_eq x u'.1 hx_S u'.2
      refine ⟨u'.1, hu'.1, ?_⟩
      rw [hF1, hF2]
      exact hlt
    · obtain ⟨u', hu', hlt⟩ := hf_sleek.exists_gt hV hx' hx'
      have hu_C : u'.1 ∈ C := hu'.2
      have hxu : connectedComponent x = connectedComponent u'.1 := connectedComponent_eq hu_C
      have hF1 : F (x, y) = 0 := by
        dsimp only [F]
        split_ifs
        · exact absurd ‹_› hxy
        · rfl
      have hF2 : F (x, u'.1) = f (⟨x, hx_S⟩, u') := by
        dsimp only [F]
        split_ifs
        exact hpiece_eq x u'.1 hx_S u'.2
      refine ⟨u'.1, hu'.1, ?_⟩
      rw [hF1, hF2]
      exact lt_of_le_of_lt zero_le hlt

/-! ### Product Spaces, Counterexamples, and Countable Products -/

/-- If one factor `X β` of an arbitrary product `∀ α, X α` is sleek, then the product space
`∀ α, X α` is sleek. -/
theorem isSleekSpace_pi {J : Type*} {X : J → Type*} [∀ α, TopologicalSpace (X α)]
    (β : J) (hβ : IsSleekSpace (X β)) : IsSleekSpace (∀ α, X α) := by
  classical
  obtain ⟨fβ, hfβ⟩ := isSleekSpace_iff.mp hβ
  let f : (∀ α, X α) × (∀ α, X α) → ℝ≥0 := fun p ↦ fβ (p.1 β, p.2 β)
  refine isSleekSpace_iff.mpr ⟨f, isSleekMap_iff'.mpr
    ⟨hfβ.continuous.comp ((continuous_apply β).prodMap (continuous_apply β)), ?_⟩⟩
  intro U hU x hx y hy
  have hupd_cont : ∀ w : ∀ α, X α, Continuous (Function.update w β) := fun w ↦
    continuous_pi fun α ↦ by
      by_cases h : α = β
      · subst h; simp only [Function.update_self]; exact continuous_id
      · simpa [Function.update_of_ne h] using continuous_const
  let Vx : Set (X β) := (Function.update x β) ⁻¹' U
  let Vy : Set (X β) := (Function.update y β) ⁻¹' U
  have hW_open : IsOpen (Vx ∪ Vy) :=
    (hU.preimage (hupd_cont x)).union (hU.preimage (hupd_cont y))
  have hx_mem : x β ∈ Vx ∪ Vy := Or.inl (by simpa [Vx, Function.update_eq_self] using hx)
  have hy_mem : y β ∈ Vx ∪ Vy := Or.inr (by simpa [Vy, Function.update_eq_self] using hy)
  obtain ⟨z, hzW, hlt⟩ := hfβ.exists_gt hW_open hx_mem hy_mem
  rcases hzW with hzVx | hzVy
  · refine ⟨Function.update x β z, hzVx, ?_⟩
    simpa [f] using hlt
  · refine ⟨Function.update y β z, hzVy, ?_⟩
    simpa [f] using hlt

/-- Counterexample showing that a product space can be round even when a factor is not round:
`WithTopology Bool ⊥ × ℝ` is round (witnessed by `fun (_, y) ↦ exp y.2`), while the discrete
factor `WithTopology Bool ⊥` is not round. -/
theorem bool_prod_real_counterexample_prop_p10a :
    IsRoundSpace (WithTopology Bool ⊥ × ℝ) ∧ ¬ IsRoundSpace (WithTopology Bool ⊥) := by
  constructor
  · let f : (WithTopology Bool ⊥ × ℝ) × (WithTopology Bool ⊥ × ℝ) → ℝ≥0 :=
      fun (_, y) ↦ ⟨Real.exp y.2, (Real.exp_pos _).le⟩
    refine isRoundSpace_iff.mpr ⟨f, isRoundMap_iff'.mpr
      ⟨(Real.continuous_exp.comp continuous_snd.snd).subtype_mk _, ?_⟩⟩
    intro U hU _ _ y hy
    have hslice_open : IsOpen {r : ℝ | (y.1, r) ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hslice_open y.2 hy
    let u : WithTopology Bool ⊥ × ℝ := (y.1, y.2 - δ / 2)
    have hu_mem : u ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : y.2 - δ / 2 - y.2 = -(δ / 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
    refine ⟨u, hu_mem, NNReal.coe_lt_coe.mp ?_⟩
    change Real.exp (y.2 - δ / 2) < Real.exp y.2
    exact Real.exp_lt_exp.mpr (by linarith)
  · intro hbool
    obtain ⟨g, hg⟩ := isRoundSpace_iff.mp hbool
    let b₀ : WithTopology Bool ⊥ := WithTopology.toTopology ⊥ false
    let b₁ : WithTopology Bool ⊥ := WithTopology.toTopology ⊥ true
    have hopen : IsOpen ({b₁} : Set (WithTopology Bool ⊥)) := by
      rw [WithTopology.isOpen_iff]
      trivial
    have hne : b₀ ≠ b₁ := by
      intro h
      exact Bool.false_ne_true (congrArg WithTopology.ofTopology h)
    obtain ⟨u, hu, hlt⟩ := hg.exists_lt hopen hne (Set.mem_singleton b₁)
    rw [Set.mem_singleton_iff.mp hu] at hlt
    exact (lt_irrefl _) hlt

private lemma continuous_pi_unitInterval_countable_support
    (g : (ℝ → ↥(Set.Icc (0 : ℝ) 1)) → ℝ≥0) (hg : Continuous g) :
    ∃ C : Set ℝ, C.Countable ∧
      ∀ y z : ℝ → ↥(Set.Icc (0 : ℝ) 1), (∀ α ∈ C, y α = z α) → g y = g z := by
  classical
  let I := ↥(Set.Icc (0 : ℝ) 1)
  have hcov : ∀ n : ℕ, ∀ y : ℝ → I, ∃ (s : Finset ℝ) (t : ℝ → Set I),
      (∀ α ∈ s, IsOpen (t α) ∧ y α ∈ t α) ∧
      (s : Set ℝ).pi t ⊆ {z : ℝ → I | dist (g z) (g y) < 1 / ((n : ℝ) + 1)} := by
    intro n y
    have hU : IsOpen {z : ℝ → I | dist (g z) (g y) < 1 / ((n : ℝ) + 1)} :=
      Metric.isOpen_ball.preimage hg
    exact isOpen_pi_iff.mp hU y
      (by simp only [one_div, mem_ofPred_eq, dist_self, inv_pos]; positivity)
  let sFun : ℕ → (ℝ → I) → Finset ℝ := fun n y ↦ (hcov n y).choose
  let tFun : ℕ → (ℝ → I) → ℝ → Set I := fun n y ↦ (hcov n y).choose_spec.choose
  have hsub : ∀ n y, (sFun n y : Set ℝ).pi (tFun n y) ⊆
      {z : ℝ → I | dist (g z) (g y) < 1 / ((n : ℝ) + 1)} :=
    fun n y ↦ (hcov n y).choose_spec.choose_spec.2
  have hmem : ∀ n y, y ∈ (sFun n y : Set ℝ).pi (tFun n y) :=
    fun n y α hα ↦ ((hcov n y).choose_spec.choose_spec.1 α hα).2
  have hopen : ∀ n y, IsOpen ((sFun n y : Set ℝ).pi (tFun n y)) := fun n y ↦
    isOpen_set_pi (sFun n y).finite_toSet fun α hα ↦
      ((hcov n y).choose_spec.choose_spec.1 α hα).1
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfin : ∀ n : ℕ, ∃ F : Finset (ℝ → I),
      (Set.univ : Set (ℝ → I)) ⊆ ⋃ y ∈ F, (sFun n y : Set ℝ).pi (tFun n y) := by
    intro n
    exact isCompact_univ.elim_finite_subcover (fun y ↦ (sFun n y : Set ℝ).pi (tFun n y))
      (hopen n) fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hmem n y⟩
  let FFun : ℕ → Finset (ℝ → I) := fun n ↦ (hfin n).choose
  let C : Set ℝ := ⋃ n : ℕ, ⋃ w ∈ FFun n, (sFun n w : Set ℝ)
  refine ⟨C,
    Set.countable_iUnion fun n ↦
      (FFun n).countable_toSet.biUnion fun w _ ↦ (sFun n w).countable_toSet,
    fun y z hyz ↦ ?_⟩
  have hdist_lt : ∀ n : ℕ, dist (g y) (g z) < 2 / ((n : ℝ) + 1) := by
    intro n
    have hy_cov := (hfin n).choose_spec (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy_cov
    obtain ⟨w, hwF, hyw⟩ := hy_cov
    have hzw : z ∈ (sFun n w : Set ℝ).pi (tFun n w) := by
      intro α hα
      have hαC : α ∈ C := Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨w, hwF, hα⟩⟩
      rw [← hyz α hαC]
      exact hyw α hα
    have hdy : dist (g y) (g w) < 1 / ((n : ℝ) + 1) := hsub n w hyw
    have hdz : dist (g z) (g w) < 1 / ((n : ℝ) + 1) := hsub n w hzw
    calc dist (g y) (g z) ≤ dist (g y) (g w) + dist (g w) (g z) := dist_triangle _ _ _
      _ = dist (g y) (g w) + dist (g z) (g w) := by rw [dist_comm (g w) (g z)]
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hdy hdz
      _ = 2 / ((n : ℝ) + 1) := by ring
  have hdist_zero : dist (g y) (g z) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have h2 : 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hn
      nlinarith
    linarith [hdist_lt n]
  exact dist_eq_zero.mp hdist_zero

/-- Counterexample showing that an uncountable product of round spaces need not be round:
`I := [0, 1]` is a round space, yet the uncountable product `ℝ → I` is not a round space. -/
theorem uncountable_pi_unitInterval_counterexample_prop_p10a :
    let I := ↥(Set.Icc (0 : ℝ) 1)
    IsRoundSpace I ∧ ¬ IsRoundSpace (ℝ → I) := by
  dsimp only
  refine ⟨isRoundSpace_unitInterval, fun hround ↦ ?_⟩
  let I := ↥(Set.Icc (0 : ℝ) 1)
  obtain ⟨f, hf⟩ := isRoundSpace_iff.mp hround
  let x₀ : ℝ → I := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  have hg_cont : Continuous (fun y : ℝ → I ↦ f (x₀, y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC_count, hC_eq⟩ :=
    continuous_pi_unitInterval_countable_support (fun y ↦ f (x₀, y)) hg_cont
  have hnot_sub : ¬ Set.Icc (0 : ℝ) 1 ⊆ C := fun hsub ↦
    (not_le_of_gt zero_lt_one) (Cardinal.Real.Icc_countable_iff.mp (hC_count.mono hsub))
  obtain ⟨β, _, hβ_not⟩ := Set.not_subset.mp hnot_sub
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨y_min, _, hy_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
  classical
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let y₀ : ℝ → I := Function.update y_min β half
  let U : Set (ℝ → I) := {y : ℝ → I | (y β : ℝ) ∈ Set.Ioo 0 1}
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply β))
  have hx₀_not : x₀ ∉ U := by
    simp only [U, Set.mem_ofPred_eq, Set.mem_Ioo, not_and]
    intro hlt
    exact absurd hlt (lt_irrefl _)
  have hy₀_mem : y₀ ∈ U := by
    simp only [U, Set.mem_ofPred_eq, y₀, Function.update_self, Set.mem_Ioo]
    norm_num [half]
  obtain ⟨u, _, hlt⟩ := hf.exists_lt hU hx₀_not hy₀_mem
  have hy₀_eq : f (x₀, y₀) = f (x₀, y_min) := hC_eq y₀ y_min fun α hα ↦ by
    have hne : α ≠ β := fun h ↦ hβ_not (h ▸ hα)
    exact Function.update_of_ne hne half y_min
  rw [hy₀_eq] at hlt
  exact (not_lt_of_ge (hy_min (Set.mem_univ u))) hlt

private lemma exists_bdd_isRoundMap {X : Type*} [TopologicalSpace X] (hX : IsRoundSpace X) :
    ∃ f : X × X → ℝ≥0, IsRoundMap f ∧ ∀ p : X × X, f p < 1 := by
  obtain ⟨g, hg⟩ := isRoundSpace_iff.mp hX
  let f : X × X → ℝ≥0 := fun p ↦ g p / (1 + g p)
  have hf_cont : Continuous f :=
    hg.continuous.div (continuous_const.add hg.continuous)
      fun p ↦ (zero_lt_one.trans_le le_self_add).ne'
  have hf_lt_one : ∀ p, f p < 1 := fun p ↦ div_lt_one (zero_lt_one.trans_le le_self_add) |>.mpr
    (lt_add_of_pos_left (g p) zero_lt_one)
  have hf_lt_iff : ∀ a b : ℝ≥0, a / (1 + a) < b / (1 + b) ↔ a < b := fun a b ↦ by
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    push_cast
    have ha : (0 : ℝ) < 1 + a := by positivity
    have hb : (0 : ℝ) < 1 + b := by positivity
    rw [div_lt_div_iff₀ ha hb]
    constructor <;> intro h <;> nlinarith
  refine ⟨f, isRoundMap_iff'.mpr ⟨hf_cont, fun U hU x hx y hy ↦ ?_⟩, hf_lt_one⟩
  obtain ⟨u, hu, hlt⟩ := hg.exists_lt hU hx hy
  exact ⟨u, hu, (hf_lt_iff (g (x, u)) (g (x, y))).mpr hlt⟩

/-- Repaired product roundness theorem: any countable product of round spaces is a round
space. -/
theorem isRoundSpace_pi_of_countable {J : Type*} [Countable J] {X : J → Type*}
    [∀ α, TopologicalSpace (X α)] (h : ∀ α, IsRoundSpace (X α)) :
    IsRoundSpace (∀ α, X α) := by
  classical
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat J
  let fb : ∀ α, X α × X α → ℝ≥0 := fun α ↦ (exists_bdd_isRoundMap (h α)).choose
  have hfb_round : ∀ α, IsRoundMap (fb α) := fun α ↦ (exists_bdd_isRoundMap (h α)).choose_spec.1
  have hfb_lt : ∀ α p, fb α p < 1 := fun α p ↦ (exists_bdd_isRoundMap (h α)).choose_spec.2 p
  let w : J → ℝ≥0 := fun j ↦ (1 / 2 : ℝ≥0) ^ (ι j + 1)
  have hw_pos : ∀ j, 0 < w j := fun j ↦ pow_pos (by positivity) _
  have hw_sum_real : Summable (fun j : J ↦ (w j : ℝ)) := by
    have hnat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    have hcomp := hnat.comp_injective hι
    simpa [Function.comp_def, w] using hcomp
  let f : (∀ α, X α) × (∀ α, X α) → ℝ≥0 := fun p ↦ ∑' j : J, w j * fb j (p.1 j, p.2 j)
  have hf_sum : ∀ p : (∀ α, X α) × (∀ α, X α),
      Summable (fun j : J ↦ (w j : ℝ) * (fb j (p.1 j, p.2 j) : ℝ)) := fun p ↦ by
    refine hw_sum_real.of_nonneg_of_le (fun j ↦ mul_nonneg (w j).coe_nonneg (fb j _).coe_nonneg)
      fun j ↦ ?_
    have hle1 : (fb j (p.1 j, p.2 j) : ℝ) ≤ 1 := (NNReal.coe_lt_coe.mpr (hfb_lt j _)).le
    exact mul_le_of_le_one_right (w j).coe_nonneg hle1
  have hf_cont : Continuous f := by
    rw [NNReal.isEmbedding_coe.continuous_iff]
    have hreal : NNReal.toReal ∘ f =
        fun p ↦ ∑' j : J, (w j : ℝ) * (fb j (p.1 j, p.2 j) : ℝ) := by
      ext p
      simp only [Function.comp_apply, f, NNReal.coe_tsum, NNReal.coe_mul]
    rw [hreal]
    refine continuous_tsum (fun j ↦ ?_) hw_sum_real fun j p ↦ ?_
    · exact continuous_const.mul
        (NNReal.continuous_coe.comp ((hfb_round j).continuous.comp
          ((continuous_apply j).prodMap (continuous_apply j))))
    · rw [Real.norm_of_nonneg (mul_nonneg (w j).coe_nonneg (fb j _).coe_nonneg)]
      have hle1 : (fb j (p.1 j, p.2 j) : ℝ) ≤ 1 := (NNReal.coe_lt_coe.mpr (hfb_lt j _)).le
      exact mul_le_of_le_one_right (w j).coe_nonneg hle1
  refine isRoundSpace_iff.mpr ⟨f, isRoundMap_iff'.mpr ⟨hf_cont, fun U hU x hx y hy ↦ ?_⟩⟩
  obtain ⟨s, t, ht, hpi_sub⟩ := isOpen_pi_iff.mp hU y hy
  have hx_not_pi : x ∉ (s : Set J).pi t := fun hmem ↦ hx (hpi_sub hmem)
  simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hx_not_pi
  obtain ⟨α, hαs, hxα⟩ := hx_not_pi
  obtain ⟨z, hz_mem, hlt⟩ := (hfb_round α).exists_lt (ht α hαs).1 hxα ((ht α hαs).2)
  let u : ∀ γ, X γ := Function.update y α z
  have hu_pi : u ∈ (s : Set J).pi t := fun γ hγ ↦ by
    by_cases hγα : γ = α
    · subst hγα; simpa [u] using hz_mem
    · simp only [u, Function.update_of_ne hγα]; exact (ht γ hγ).2
  refine ⟨u, hpi_sub hu_pi, NNReal.coe_lt_coe.mp ?_⟩
  simp only [f, NNReal.coe_tsum, NNReal.coe_mul]
  refine (hf_sum (x, u)).tsum_lt_tsum (i := α) (fun j ↦ ?_) ?_ (hf_sum (x, y))
  · by_cases hjα : j = α
    · subst hjα
      simp only [u, Function.update_self]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hlt.le) (w j).coe_nonneg
    · simp [u, Function.update_of_ne hjα]
  · simp only [u, Function.update_self]
    exact mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hlt) (NNReal.coe_pos.mpr (hw_pos α))

end Papers.arxiv_2210_15311
