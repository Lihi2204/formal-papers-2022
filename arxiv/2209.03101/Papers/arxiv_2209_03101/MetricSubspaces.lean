module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.RoundMetric.Extremum
public import PaperLib.Topology.MetricSpace.RoundMetric.MetricConvexity
public import Papers.arxiv_2209_03101.LinearSubspaces

/-!
# Metric Subspaces, External Convexity, Open Subsets, and Segments (`arXiv:2209.03101v1`)

This module formalizes the metric-space theorems of the second half of Section 3 (`\label{sec2}`,
lines 274--328 and 342--369) of Jitender Singh and T. D. Narang, *"Round and sleek subspaces of
linear metric spaces and metric spaces"* (`arXiv:2209.03101v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Connected components & Kiventidis sequence criteria**: roundness and sleekness of connected
   components in locally connected spaces (`isRoundMetricSpace_connectedComponent`,
   `isSleekMetricSpace_connectedComponent`), and Kiventidis's ball-intersection sequence criteria
   (`isRoundMetricSpace_of_ball_inter_sequences`,
   `isSleekMetricSpace_of_externallyConvex_and_ball_inter_sequences`).
2. **External convexity and sleekness**: sleekness of externally convex round metric spaces
   (`\label{th3}`), of complete Menger-convex and externally convex metric spaces (`\label{cor2}`),
   and of convex externally convex subsets of strictly convex linear metric spaces (`\label{cor3}`).
3. **Proper open-subset characterizations**: characterization on spaces without isolated points via
   proper nonempty open subsets (`\label{th6}`), together with the topological open-subset
   obstructions (`not_isRoundSpace_of_isOpen_not_isRoundSpace`,
   `not_isSleekSpace_of_isOpen_not_isSleekSpace`).
4. **Segment-ball intersection criteria**: nonemptiness of $S(x, y) \cap B(x, r)$,
   $S_c(x, y) \cap B(x, r)$, $S(x, y) \cap B(y, r)$, and $S_c(x, y) \cap B(y, r)$ in normed
   spaces, and general metric segment-ball intersection criteria (`\label{th5}`).

(The locally connected component-pair characterization `\label{th7}` and the $[0, 1] \cup [2, 3]$
sharpness witness live in `Papers.«arxiv-2209.03101».ComponentCharacterizations`.)

## Main declarations

- `Papers.«arxiv-2209.03101».isRoundMetricSpace_connectedComponent`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_connectedComponent`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_of_ball_inter_sequences`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_externallyConvex_and_ball_inter_sequences`.
- `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_externallyConvex_round`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_metricallyConvex_externallyConvex_complete`,
  `Papers.«arxiv-2209.03101».isSleek_of_convex_and_externallyConvex_strictlyConvexLinearMetric`,
  `Papers.«arxiv-2209.03101».isSleek_of_convex_and_externallyConvexSet_strictlyConvexLinearMetric`.
- `Papers.«arxiv-2209.03101».isRoundMetricSpace_iff_proper_nonempty_open`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_iff_proper_nonempty_open`,
  `Papers.«arxiv-2209.03101».not_isRoundSpace_of_isOpen_not_isRoundSpace`,
  `Papers.«arxiv-2209.03101».not_isSleekSpace_of_isOpen_not_isSleekSpace`.
- `Papers.«arxiv-2209.03101».normed_openMetricSegment_and_externalSegment_inter_ball_nonempty`,
  `Papers.«arxiv-2209.03101».isMengerConvex_of_segment_inter_ball`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_of_segment_inter_ball`,
  `Papers.«arxiv-2209.03101».isExternallyConvex_of_externalSegment_inter_ball`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_externalSegment_inter_ball`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 3
  (`\label{sec2}`, lines 274--328 and 342--369): lines 276 and 278, `\label{th3}`, `\label{cor2}`,
  `\label{cor3}`, `\label{th6}`, line 353, and `\label{th5}`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_03101

private lemma eq_singleton_of_dist_le_self {X : Type*} [MetricSpace X] {U : Set X} {x : X}
    (hxU : x ∈ U) (hmax : ∀ u ∈ U, dist x u ≤ dist x x) : U = {x} :=
  Subset.antisymm (fun u hu ↦ mem_singleton_iff.mpr
    (dist_le_zero.mp (by simpa only [dist_self] using hmax u hu)).symm)
    (singleton_subset_iff.mpr hxU)

/-! ### 1. Connected Components and Kiventidis Sequence Criteria -/

/-- In a locally connected round metric space, every connected component is round in the induced
metric. -/
theorem isRoundMetricSpace_connectedComponent {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    [Metric.IsRoundMetricSpace X] (x : X) : Metric.IsRoundMetricSpace (connectedComponent x) :=
  inferInstance

/-- In a locally connected sleek metric space, every connected component is sleek in the induced
metric. -/
theorem isSleekMetricSpace_connectedComponent {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    [Metric.IsSleekMetricSpace X] (x : X) : Metric.IsSleekMetricSpace (connectedComponent x) :=
  inferInstance

/-- **Kiventidis's ball-intersection sequence criterion for roundness**: if for every pair of
distinct points $x, y \in X$ there exist sequences $(u_n)$ and $(v_n)$ in
$(B(x, \mathrm{dist}(x, y)) \cap B(y, \mathrm{dist}(x, y))) \setminus \{x, y\}$ converging to $x$
and $y$ respectively, then $X$ is a round metric space. -/
theorem isRoundMetricSpace_of_ball_inter_sequences {X : Type*} [MetricSpace X]
    (hseq : ∀ ⦃x y : X⦄, x ≠ y →
      ∃ u v : ℕ → X,
        (∀ n, u n ∈ (Metric.ball x (dist x y) ∩ Metric.ball y (dist x y)) \ {x, y}) ∧
        (∀ n, v n ∈ (Metric.ball x (dist x y) ∩ Metric.ball y (dist x y)) \ {x, y}) ∧
        Tendsto u atTop (nhds x) ∧ Tendsto v atTop (nhds y)) :
    Metric.IsRoundMetricSpace X := by
  by_contra hnr
  obtain ⟨U, hU, x, hxU, y, hyU, hmin⟩ := Metric.not_isRoundMetricSpace_iff.mp hnr
  obtain ⟨_, v, -, hv_mem, -, hv_tend⟩ := hseq (fun h : x = y ↦ hxU (h ▸ hyU))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv_tend.eventually (hU.mem_nhds hyU))
  have hvN_lt : dist (v N) x < dist x y := ((hv_mem N).1).1
  rw [dist_comm] at hvN_lt
  exact (hmin (v N) (hN N le_rfl)).not_gt hvN_lt

/-! ### 2. External Convexity and Sleekness (`\label{th3}`, `\label{cor2}`, `\label{cor3}`) -/

/-- **Theorem `\label{th3}`**: every externally convex round metric space is sleek. -/
theorem isSleekMetricSpace_of_externallyConvex_round {X : Type*} [MetricSpace X]
    [Metric.IsExternallyConvex X] [Metric.IsRoundMetricSpace X] :
    Metric.IsSleekMetricSpace X := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact Metric.instIsSleekMetricSpaceOfSubsingleton
  · by_contra hns
    obtain ⟨U, hU, x, hxU, y, hyU, hmax⟩ := Metric.not_isSleekMetricSpace_iff.mp hns
    have hxy : x ≠ y := by
      rintro rfl
      exact Metric.not_isRoundMetricSpace_of_isOpen_singleton
        (eq_singleton_of_dist_le_self hxU hmax ▸ hU) ‹Metric.IsRoundMetricSpace X›
    obtain ⟨z, -, hzy, hsum⟩ := Metric.IsExternallyConvex.exists_external hxy
    have hyz_pos : 0 < dist y z := dist_pos.mpr hzy.symm
    have hzU : z ∈ Uᶜ := fun hz ↦ by linarith [hmax z hz]
    refine Metric.not_isRoundMetricSpace_iff.mpr ⟨U, hU, z, hzU, y, hyU, fun u hu ↦ ?_⟩
      ‹Metric.IsRoundMetricSpace X›
    have htri : dist x z ≤ dist x u + dist u z := dist_triangle x u z
    have hxu : dist x u ≤ dist x y := hmax u hu
    rw [dist_comm z y, dist_comm z u]
    linarith

/-- **Kiventidis's ball-intersection sequence criterion for sleekness**: an externally convex metric
space admitting converging sequences in
$(B(x, \mathrm{dist}(x, y)) \cap B(y, \mathrm{dist}(x, y))) \setminus \{x, y\}$ for all distinct
$x, y \in X$ is sleek. -/
theorem isSleekMetricSpace_of_externallyConvex_and_ball_inter_sequences {X : Type*} [MetricSpace X]
    [Metric.IsExternallyConvex X]
    (hseq : ∀ ⦃x y : X⦄, x ≠ y →
      ∃ u v : ℕ → X,
        (∀ n, u n ∈ (Metric.ball x (dist x y) ∩ Metric.ball y (dist x y)) \ {x, y}) ∧
        (∀ n, v n ∈ (Metric.ball x (dist x y) ∩ Metric.ball y (dist x y)) \ {x, y}) ∧
        Tendsto u atTop (nhds x) ∧ Tendsto v atTop (nhds y)) :
    Metric.IsSleekMetricSpace X := by
  have _ : Metric.IsRoundMetricSpace X := isRoundMetricSpace_of_ball_inter_sequences hseq
  exact isSleekMetricSpace_of_externallyConvex_round

/-- **Corollary `\label{cor2}`**: every complete Menger-convex and externally convex metric
space is sleek. -/
theorem isSleekMetricSpace_of_metricallyConvex_externallyConvex_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Metric.IsMengerConvex X] [Metric.IsExternallyConvex X] :
    Metric.IsSleekMetricSpace X :=
  isSleekMetricSpace_of_externallyConvex_round

/-- **Corollary `\label{cor3}` (induced metric/subspace form)**: every convex and metrically
externally convex subset of a strictly convex linear metric space is sleek in the induced metric and
subspace topology. -/
theorem isSleek_of_convex_and_externallyConvex_strictlyConvexLinearMetric {X : Type*}
    [MetricSpace X] [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyConvexLinearMetric X] {C : Set X} [Metric.IsExternallyConvex C]
    (hC : Convex ℝ C) :
    Metric.IsSleekMetricSpace C ∧ TopologicalSpace.IsSleekSpace C := by
  have _ : Metric.IsRoundMetricSpace C := (isRound_convex_strictlyConvexLinearMetric hC).1
  have hS : Metric.IsSleekMetricSpace C := isSleekMetricSpace_of_externallyConvex_round
  exact ⟨hS, inferInstance⟩

/-- **Corollary `\label{cor3}` (subset-external-convexity form)**: every convex subset $C$ of a
strictly convex linear metric space satisfying `Metric.IsExternallyConvexSet C` is sleek in the
induced metric and subspace topology. -/
theorem isSleek_of_convex_and_externallyConvexSet_strictlyConvexLinearMetric {X : Type*}
    [MetricSpace X] [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyConvexLinearMetric X] {C : Set X} (hC_conv : Convex ℝ C)
    (hC_ext : Metric.IsExternallyConvexSet C) :
    Metric.IsSleekMetricSpace C ∧ TopologicalSpace.IsSleekSpace C := by
  have hExt : Metric.IsExternallyConvex C := (Metric.isExternallyConvexSet_iff.mp hC_ext).1
  exact isSleek_of_convex_and_externallyConvex_strictlyConvexLinearMetric hC_conv

/-! ### 3. Proper Nonempty Open Subset Characterizations (`\label{th6}`) -/

/-- **Theorem `\label{th6}` (roundness)**: on a metric space having no isolated points, the metric
is round on $X$ if and only if it is round on every proper nonempty open subset of $X$. -/
theorem isRoundMetricSpace_iff_proper_nonempty_open {X : Type*} [MetricSpace X]
    (hno_iso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Metric.IsRoundMetricSpace X ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ univ → Metric.IsRoundMetricSpace U := by
  refine ⟨fun _ _ hU _ _ ↦ Metric.isRoundMetricSpace_of_isOpen hU, fun hforall ↦ ?_⟩
  by_contra hnr
  obtain ⟨U, hU, x, hxU, y, hyU, hmin⟩ := Metric.not_isRoundMetricSpace_iff.mp hnr
  have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
  have hr : 0 < dist x y := dist_pos.mpr hxy
  have hball_ne : Metric.ball x (dist x y) ≠ {x} := fun heq ↦ hno_iso x (heq ▸ Metric.isOpen_ball)
  obtain ⟨z, hz_ball, hzx⟩ : ∃ z ∈ Metric.ball x (dist x y), z ≠ x := by
    by_contra! hall
    exact hball_ne (Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
      (singleton_subset_iff.mpr (Metric.mem_ball_self hr)))
  have hzU : z ∉ U := fun hz ↦ by
    have h1 : dist x y ≤ dist x z := hmin z hz
    rw [Metric.mem_ball, dist_comm] at hz_ball
    linarith
  let O : Set X := {z}ᶜ
  have hO_open : IsOpen O := isOpen_compl_singleton
  have hyO : y ∈ O := fun hyz ↦ hzU (hyz ▸ hyU)
  have hxO : x ∈ O := hzx.symm
  have hO_ne_univ : O ≠ Set.univ := fun hall ↦ (hall ▸ mem_univ z) rfl
  have hO_round : Metric.IsRoundMetricSpace O := hforall O hO_open ⟨y, hyO⟩ hO_ne_univ
  refine Metric.not_isRoundMetricSpace_iff.mpr
    ⟨(↑) ⁻¹' U, hU.preimage continuous_subtype_val, ⟨x, hxO⟩, hxU, ⟨y, hyO⟩, hyU,
      fun u hu ↦ hmin u.1 hu⟩ hO_round

/-- **Theorem `\label{th6}` (sleekness)**: on a metric space having no isolated points, the metric
is sleek on $X$ if and only if it is sleek on every proper nonempty open subset of $X$. -/
theorem isSleekMetricSpace_iff_proper_nonempty_open {X : Type*} [MetricSpace X]
    (hno_iso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Metric.IsSleekMetricSpace X ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ univ → Metric.IsSleekMetricSpace U := by
  refine ⟨fun _ _ hU _ _ ↦ Metric.isSleekMetricSpace_of_isOpen hU, fun hforall ↦ ?_⟩
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact Metric.instIsSleekMetricSpaceOfSubsingleton
  · by_contra hns
    obtain ⟨U, hU, x, hxU, y, hyU, hmax⟩ := Metric.not_isSleekMetricSpace_iff.mp hns
    have hxy : x ≠ y := by
      rintro rfl
      exact hno_iso x (eq_singleton_of_dist_le_self hxU hmax ▸ hU)
    have hW_open : IsOpen (U \ {y}) := hU.sdiff isClosed_singleton
    have hW_ne : U \ {y} ≠ {x} := fun heq ↦ hno_iso x (heq ▸ hW_open)
    obtain ⟨z, ⟨hzU, hzy⟩, hzx⟩ : ∃ z ∈ U \ {y}, z ≠ x := by
      by_contra! hall
      exact hW_ne (Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
        (singleton_subset_iff.mpr ⟨hxU, hxy⟩))
    let O : Set X := U \ {z}
    have hO_open : IsOpen O := hU.sdiff isClosed_singleton
    have hxO : x ∈ O := ⟨hxU, hzx.symm⟩
    have hyO : y ∈ O := ⟨hyU, Ne.symm hzy⟩
    have hO_ne_univ : O ≠ Set.univ := fun hall ↦ (hall ▸ mem_univ z).2 rfl
    have : Nontrivial O := ⟨⟨x, hxO⟩, ⟨y, hyO⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩
    have hO_sleek : Metric.IsSleekMetricSpace O := hforall O hO_open ⟨x, hxO⟩ hO_ne_univ
    refine Metric.not_isSleekMetricSpace_iff.mpr
      ⟨Set.univ, isOpen_univ, ⟨x, hxO⟩, trivial, ⟨y, hyO⟩, trivial,
        fun u _ ↦ hmax u.1 u.2.1⟩ hO_sleek

/-- If a topological space admits an open subset that is not a round space, then the ambient space
is not a round space. -/
theorem not_isRoundSpace_of_isOpen_not_isRoundSpace {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (hnot : ¬ TopologicalSpace.IsRoundSpace U) :
    ¬ TopologicalSpace.IsRoundSpace X :=
  fun _ ↦ hnot (TopologicalSpace.isRoundSpace_of_isOpen hU)

/-- If a topological space admits an open subset that is not a sleek space, then the ambient space
is not a sleek space. -/
theorem not_isSleekSpace_of_isOpen_not_isSleekSpace {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (hnot : ¬ TopologicalSpace.IsSleekSpace U) :
    ¬ TopologicalSpace.IsSleekSpace X :=
  fun _ ↦ hnot (TopologicalSpace.isSleekSpace_of_isOpen hU)

/-! ### 4. Local Segment-Ball Intersection Criteria (`\label{th5}`) -/

private lemma normed_open_and_external_inter_left {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X} (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    (Metric.openMetricSegment x y ∩ Metric.ball x r).Nonempty ∧
      (Metric.externalSegment x y ∩ Metric.ball x r).Nonempty := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  let t : ℝ := min (2⁻¹ : ℝ) (r / (2 * ‖x - y‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul_lt : t * ‖x - y‖ < r := by
    have hle : t * ‖x - y‖ ≤ r / (2 * ‖x - y‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
    have heq : r / (2 * ‖x - y‖) * ‖x - y‖ = r / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm_pos.ne']
    linarith [half_lt_self hr]
  constructor
  · let z : X := (1 - t) • x + t • y
    have hzx_sub : z - x = t • (y - x) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
    have hzy_sub : z - y = (1 - t) • (x - y) := by
      simp only [z, sub_smul, one_smul, smul_sub]; abel
    have hdist_zx : dist z x = t * ‖x - y‖ := by
      rw [dist_eq_norm, hzx_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
    have hdist_zy : dist z y = (1 - t) * ‖x - y‖ := by
      rw [dist_eq_norm, hzy_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le)]
    have hzx : z ≠ x := fun h ↦ by rw [h, dist_self] at hdist_zx; nlinarith
    have hzy : z ≠ y := fun h ↦ by rw [h, dist_self] at hdist_zy; nlinarith
    have hsum : dist x z + dist z y = dist x y := by
      rw [dist_comm x z, hdist_zx, hdist_zy, dist_eq_norm]; ring
    exact ⟨z, Metric.mem_openMetricSegment_iff.mpr ⟨hzx, hzy, hsum⟩,
      Metric.mem_ball.mpr (hdist_zx.trans_lt ht_mul_lt)⟩
  · let z' : X := (1 + t) • x - t • y
    have hz'x_sub : z' - x = t • (x - y) := by
      simp only [z', add_smul, one_smul, smul_sub]; abel
    have hyz'_sub : y - z' = (1 + t) • (y - x) := by
      simp only [z', add_smul, one_smul, smul_sub]; abel
    have hdist_z'x : dist z' x = t * ‖x - y‖ := by
      rw [dist_eq_norm, hz'x_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hdist_yz' : dist y z' = (1 + t) * ‖x - y‖ := by
      rw [dist_eq_norm, hyz'_sub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hz'x : z' ≠ x := fun h ↦ by rw [h, dist_self] at hdist_z'x; nlinarith
    have hz'y : z' ≠ y := fun h ↦ by rw [h, dist_self] at hdist_yz'; nlinarith
    have hsum' : dist y x + dist x z' = dist y z' := by
      rw [dist_comm y x, dist_eq_norm, dist_comm x z', hdist_z'x, hdist_yz']; ring
    exact ⟨z', Metric.mem_externalSegment_iff.mpr (Or.inr ⟨hz'x, hz'y, hsum'⟩),
      Metric.mem_ball.mpr (hdist_z'x.trans_lt ht_mul_lt)⟩

/-- In any real normed vector space, for all distinct $x \neq y$ and $r > 0$, all four segment-ball
intersections $S(x, y) \cap B(x, r)$, $S_c(x, y) \cap B(x, r)$, $S(x, y) \cap B(y, r)$, and
$S_c(x, y) \cap B(y, r)$ are nonempty. -/
theorem normed_openMetricSegment_and_externalSegment_inter_ball_nonempty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X} (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    (Metric.openMetricSegment x y ∩ Metric.ball x r).Nonempty ∧
      (Metric.externalSegment x y ∩ Metric.ball x r).Nonempty ∧
      (Metric.openMetricSegment x y ∩ Metric.ball y r).Nonempty ∧
      (Metric.externalSegment x y ∩ Metric.ball y r).Nonempty := by
  have hleft := normed_open_and_external_inter_left hxy hr
  have hright := normed_open_and_external_inter_left hxy.symm hr
  rw [Metric.openMetricSegment_comm, Metric.externalSegment_comm] at hright
  exact ⟨hleft.1, hleft.2, hright.1, hright.2⟩

/-- Nonemptiness of $S(x, y) \cap B(y, r)$ for all $x \neq y$ and $r > 0$ implies Menger metric
convexity. -/
theorem isMengerConvex_of_segment_inter_ball {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, x ≠ y → ∀ r : ℝ, 0 < r →
      (Metric.openMetricSegment x y ∩ Metric.ball y r).Nonempty) :
    Metric.IsMengerConvex X :=
  ⟨fun _ _ hxy ↦
    let ⟨z, hz_seg, _⟩ := hseg _ _ hxy 1 zero_lt_one
    ⟨z, Metric.mem_openMetricSegment_iff.mp hz_seg⟩⟩

/-- **Theorem `\label{th5}`(a)**: if $S(x, y) \cap B(y, r)$ is nonempty for all distinct $x \neq y$
and $r > 0$ in a metric space $X$ (making $X$ Menger-convex), then $X$ is a round metric space. -/
theorem isRoundMetricSpace_of_segment_inter_ball {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, x ≠ y → ∀ r : ℝ, 0 < r →
      (Metric.openMetricSegment x y ∩ Metric.ball y r).Nonempty) :
    Metric.IsRoundMetricSpace X := by
  by_contra hnr
  obtain ⟨U, hU, x, hxU, y, hyU, hmin⟩ := Metric.not_isRoundMetricSpace_iff.mp hnr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  obtain ⟨z, hz_seg, hz_ball⟩ := hseg x y (fun h : x = y ↦ hxU (h ▸ hyU)) ε hε
  obtain ⟨-, hzy, hsum⟩ := Metric.mem_openMetricSegment_iff.mp hz_seg
  linarith [dist_pos.mpr hzy, hmin z (hball hz_ball)]

/-- Nonemptiness of $S_c(x, y) \cap B(y, r)$ for all $x \neq y$ and $r > 0$ implies external
convexity. -/
theorem isExternallyConvex_of_externalSegment_inter_ball {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, x ≠ y → ∀ r : ℝ, 0 < r →
      (Metric.externalSegment x y ∩ Metric.ball y r).Nonempty) :
    Metric.IsExternallyConvex X where
  exists_external x y hxy := by
    obtain ⟨w, hw_seg, hw_ball⟩ := hseg x y hxy (dist x y) (dist_pos.mpr hxy)
    rw [Metric.mem_ball, dist_comm] at hw_ball
    rcases Metric.mem_externalSegment_iff.mp hw_seg with ⟨hwx, hwy, hsum⟩ | ⟨hwx, -, hsum⟩
    · exact ⟨w, hwx, hwy, hsum⟩
    · rw [dist_comm y x] at hsum; linarith [dist_pos.mpr hwx.symm]

/-- **Theorem `\label{th5}`(b)**: if $S_c(x, y) \cap B(y, r)$ is nonempty for all distinct
$x \neq y$ and $r > 0$ in a metric space $X$ (making $X$ externally convex), then $X$ is a sleek
metric space. -/
theorem isSleekMetricSpace_of_externalSegment_inter_ball {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, x ≠ y → ∀ r : ℝ, 0 < r →
      (Metric.externalSegment x y ∩ Metric.ball y r).Nonempty) :
    Metric.IsSleekMetricSpace X := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact Metric.instIsSleekMetricSpaceOfSubsingleton
  · by_contra hns
    obtain ⟨V, hV, x, hxV, y, hyV, hmax⟩ := Metric.not_isSleekMetricSpace_iff.mp hns
    have hxy : x ≠ y := by
      rintro rfl; obtain ⟨y₀, hy₀⟩ := exists_ne x
      obtain ⟨r, hr, hball_sub⟩ :=
        Metric.isOpen_iff.mp (eq_singleton_of_dist_le_self hxV hmax ▸ hV) x rfl
      obtain ⟨w, hw_seg, hw_ball⟩ := hseg y₀ x hy₀ r hr
      rcases Metric.mem_externalSegment_iff.mp hw_seg with ⟨_, hwx', -⟩ | ⟨_, hwx', -⟩ <;>
        exact hwx' (mem_singleton_iff.mp (hball_sub hw_ball))
    obtain ⟨δ, hδ, hballV⟩ := Metric.isOpen_iff.mp hV y hyV
    obtain ⟨w, hw_seg, hw_ball⟩ := hseg x y hxy (min δ (dist x y)) (lt_min hδ (dist_pos.mpr hxy))
    have hxw_le : dist x w ≤ dist x y :=
      hmax w (hballV (hw_ball.trans_le (min_le_left δ (dist x y))))
    have hyw_lt : dist y w < dist x y := by
      rw [dist_comm]; exact hw_ball.trans_le (min_le_right δ (dist x y))
    rcases Metric.mem_externalSegment_iff.mp hw_seg with ⟨-, hwy, hsum⟩ | ⟨hwx, -, hsum⟩
    · linarith [dist_pos.mpr hwy.symm]
    · rw [dist_comm y x] at hsum; linarith [dist_pos.mpr hwx.symm]

end Papers.arxiv_2209_03101
