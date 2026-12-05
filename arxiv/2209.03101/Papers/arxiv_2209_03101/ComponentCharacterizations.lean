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

/-!
# Connected-Component Pair Characterizations and Spider Gluing (`arXiv:2209.03101v1`)

This module formalizes Theorem 3.14 (`\label{th7}`, lines 329--338) and Remark 2 (lines 339--341)
of Section 3 (`\label{sec2}`) of Jitender Singh and T. D. Narang, *"Round and sleek subspaces of
linear metric spaces and metric spaces"* (`arXiv:2209.03101v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Fixed-metric component-pair characterizations**:
   `isRoundMetricSpace_iff_pair_connectedComponents` and
   `isSleekMetricSpace_iff_pair_connectedComponents`.
2. **Spider-metric gluing and topological component-pair characterizations (`\label{th7}`)**:
   `isRoundSpace_iff_pair_connectedComponents` and `isSleekSpace_iff_pair_connectedComponents`
   (constructed by gluing compatible round/sleek metrics from component pairs along a hub vertex
   without requiring a pre-existing ambient metric).
3. **Sharpness against single-component roundness (Remark 2)**:
   `two_closed_intervals_locallyConnected_components_round_not_round`, showing that
   $X = [0, 1] \cup [2, 3] \subseteq \mathbb{R}$ is metrizable and locally connected and every
   connected component of $X$ is round, yet $X$ itself is not a round space.

## Main declarations

- `Papers.«arxiv-2209.03101».exists_open_separation_iff_exists_connectedComponent_ne`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_iff_pair_connectedComponents`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_iff_pair_connectedComponents`,
  `Papers.«arxiv-2209.03101».isRoundSpace_iff_pair_connectedComponents`,
  `Papers.«arxiv-2209.03101».isSleekSpace_iff_pair_connectedComponents`.
- `Papers.«arxiv-2209.03101».isRoundMetricSpace_Icc`,
  `Papers.«arxiv-2209.03101».isRoundSpace_Icc`,
  `Papers.«arxiv-2209.03101».locallyConnectedSpace_Icc_union_Icc`,
  `Papers.«arxiv-2209.03101».isRoundSpace_connectedComponent_Icc_union_Icc`,
  `Papers.«arxiv-2209.03101».not_isRoundSpace_Icc_union_Icc`,
  `Papers.«arxiv-2209.03101».two_closed_intervals_locallyConnected_components_round_not_round`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 3
  (`\label{sec2}`): Theorem 3.14 (`\label{th7}`, lines 329--338) and Remark 2 (lines 339--341).
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2209_03101

/-! ### 1. Open Separations and Fixed-Metric Component-Pair Characterizations -/

/-- A locally connected topological space admits a separation into two disjoint nonempty open sets
covering the space if and only if it has at least two distinct connected components. -/
theorem exists_open_separation_iff_exists_connectedComponent_ne {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] :
    (∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = Set.univ ∧ Disjoint U V) ↔
      ∃ x y : X, connectedComponent x ≠ connectedComponent y := by
  constructor
  · rintro ⟨U, V, hU, hV, ⟨x, hxU⟩, ⟨y, hyV⟩, hUV, hdisj⟩
    refine ⟨x, y, fun hEq ↦ ?_⟩
    have hx_sub : connectedComponent x ⊆ U :=
      isPreconnected_connectedComponent.subset_left_of_subset_union hU hV hdisj
        (hUV ▸ subset_univ _) ⟨x, mem_connectedComponent, hxU⟩
    exact hdisj.notMem_of_mem_left (hx_sub (hEq ▸ mem_connectedComponent)) hyV
  · rintro ⟨x, y, hne⟩
    exact ⟨connectedComponent x, (connectedComponent x)ᶜ, isOpen_connectedComponent,
      isClosed_connectedComponent.isOpen_compl, ⟨x, mem_connectedComponent⟩,
      ⟨y, fun hy ↦ hne (connectedComponent_eq hy)⟩, union_compl_self _, disjoint_compl_right⟩

private lemma exists_connectedComponent_ne_and_mem_union {X : Type*} [TopologicalSpace X]
    (hdisc : ∃ x y : X, connectedComponent x ≠ connectedComponent y) (x y : X) :
    ∃ z : X, connectedComponent x ≠ connectedComponent z ∧
      y ∈ connectedComponent x ∪ connectedComponent z := by
  by_cases hxy : connectedComponent x = connectedComponent y
  · obtain ⟨a, b, hab⟩ := hdisc
    by_cases hxa : connectedComponent x = connectedComponent a
    · exact ⟨b, hxa ▸ hab, Or.inl (hxy ▸ mem_connectedComponent)⟩
    · exact ⟨a, hxa, Or.inl (hxy ▸ mem_connectedComponent)⟩
  · exact ⟨y, hxy, Or.inr mem_connectedComponent⟩

/-- Fixed-metric counterpart of `\label{th7}` (roundness): on a locally connected metric space
admitting an open separation, the metric is round iff it is round on the union of every pair of
distinct connected components. -/
theorem isRoundMetricSpace_iff_pair_connectedComponents {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X]
    (hsep : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ ∧ Disjoint U V) :
    Metric.IsRoundMetricSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        Metric.IsRoundMetricSpace ↑(connectedComponent x ∪ connectedComponent y) := by
  have hdisc := exists_open_separation_iff_exists_connectedComponent_ne.mp hsep
  refine ⟨fun _ _ _ _ ↦ Metric.isRoundMetricSpace_of_isOpen
    (isOpen_connectedComponent.union isOpen_connectedComponent), fun hpair ↦ ⟨fun x r hr ↦ ?_⟩⟩
  refine Subset.antisymm Metric.closure_ball_subset_closedBall fun y hy ↦ ?_
  obtain ⟨z, hxz, hyS⟩ := exists_connectedComponent_ne_and_mem_union hdisc x y
  let S : Set X := connectedComponent x ∪ connectedComponent z
  have hS_round : Metric.IsRoundMetricSpace S := hpair x z hxz
  have hxS : x ∈ S := Or.inl mem_connectedComponent
  have hy_cb : (⟨y, hyS⟩ : S) ∈ Metric.closedBall (⟨x, hxS⟩ : S) r := hy
  rw [← Metric.closure_ball_eq_closedBall (⟨x, hxS⟩ : S) hr] at hy_cb
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨w, hw_ball, hw_dist⟩ := Metric.mem_closure_iff.mp hy_cb ε hε
  exact ⟨w.1, hw_ball, hw_dist⟩

/-- Fixed-metric counterpart of `\label{th7}` (sleekness): on a locally connected metric space
admitting an open separation, the metric is sleek iff it is sleek on the union of every pair of
distinct connected components. -/
theorem isSleekMetricSpace_iff_pair_connectedComponents {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X]
    (hsep : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ ∧ Disjoint U V) :
    Metric.IsSleekMetricSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        Metric.IsSleekMetricSpace ↑(connectedComponent x ∪ connectedComponent y) := by
  have hdisc := exists_open_separation_iff_exists_connectedComponent_ne.mp hsep
  refine ⟨fun _ _ _ _ ↦ Metric.isSleekMetricSpace_of_isOpen
    (isOpen_connectedComponent.union isOpen_connectedComponent), fun hpair ↦ ⟨fun x r hr ↦ ?_⟩⟩
  refine Subset.antisymm (fun y hy ↦ ?_) Metric.ball_subset_interior_closedBall
  obtain ⟨z, hxz, hyS⟩ := exists_connectedComponent_ne_and_mem_union hdisc x y
  let S : Set X := connectedComponent x ∪ connectedComponent z
  have hS_sleek : Metric.IsSleekMetricSpace S := hpair x z hxz
  have hxS : x ∈ S := Or.inl mem_connectedComponent
  obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_interior.mp hy
  have hy_int : (⟨y, hyS⟩ : S) ∈ interior (Metric.closedBall (⟨x, hxS⟩ : S) r) :=
    mem_interior.mpr ⟨(Subtype.val : S → X) ⁻¹' V, fun u hu ↦ hV_sub hu,
      hV_open.preimage continuous_subtype_val, hyV⟩
  rwa [Metric.interior_closedBall_eq_ball (⟨x, hxS⟩ : S) hr] at hy_int

/-! ### 2. Spider-Metric Gluing and Topological Component-Pair Characterizations (`\label{th7}`) -/

section SpiderGluing

variable {X : Type*} [TopologicalSpace X] {ν : ConnectedComponents X → ConnectedComponents X}

private noncomputable def compRep (c : ConnectedComponents X) : X := Quotient.out c
private lemma mk_compRep (c : ConnectedComponents X) :
    ConnectedComponents.mk (compRep c) = c := Quotient.out_eq' c
private lemma mem_compRep_iff {c : ConnectedComponents X} {x : X} :
    x ∈ connectedComponent (compRep c) ↔ ConnectedComponents.mk x = c := by
  rw [← connectedComponent_eq_iff_mem, ← ConnectedComponents.coe_eq_coe, mk_compRep]

private noncomputable def pairUnionSet (ν : ConnectedComponents X → ConnectedComponents X)
    (c : ConnectedComponents X) : Set X :=
  connectedComponent (compRep c) ∪ connectedComponent (compRep (ν c))
private noncomputable def spiderToPair (ν : ConnectedComponents X → ConnectedComponents X)
    {c : ConnectedComponents X} {x : X} (hx : ConnectedComponents.mk x = c) : pairUnionSet ν c :=
  ⟨x, Or.inl (mem_compRep_iff.mpr hx)⟩
private noncomputable def spiderBase (ν : ConnectedComponents X → ConnectedComponents X)
    (c : ConnectedComponents X) : pairUnionSet ν c := ⟨compRep (ν c), Or.inr mem_connectedComponent⟩

private lemma spiderBase_ne_toPair (hν : ∀ c, ν c ≠ c) {c : ConnectedComponents X} {x : X}
    (hx : ConnectedComponents.mk x = c) : spiderBase ν c ≠ spiderToPair ν hx := by
  intro h; have hval : compRep (ν c) = x := congrArg Subtype.val h
  exact hν c (by rw [← mk_compRep (ν c), hval, hx])

private noncomputable def spiderDistSame (ν : ConnectedComponents X → ConnectedComponents X)
    (m : ∀ c, MetricSpace (pairUnionSet ν c)) (c : ConnectedComponents X) (x y : X)
    (hx : ConnectedComponents.mk x = c) (hy : ConnectedComponents.mk y = c) : ℝ :=
  (m c).dist (spiderToPair ν hx) (spiderToPair ν hy)
private lemma spiderDistSame_congr (m : ∀ c, MetricSpace (pairUnionSet ν c))
    {c₁ c₂ : ConnectedComponents X} (hc : c₁ = c₂) {x y : X}
    (hx₁ : ConnectedComponents.mk x = c₁) (hy₁ : ConnectedComponents.mk y = c₁)
    (hx₂ : ConnectedComponents.mk x = c₂) (hy₂ : ConnectedComponents.mk y = c₂) :
    spiderDistSame ν m c₁ x y hx₁ hy₁ = spiderDistSame ν m c₂ x y hx₂ hy₂ := by subst hc; rfl

private noncomputable def spiderPsiAt (ν : ConnectedComponents X → ConnectedComponents X)
    (m : ∀ c, MetricSpace (pairUnionSet ν c)) (c : ConnectedComponents X) (x : X)
    (hx : ConnectedComponents.mk x = c) : ℝ :=
  (m c).dist (spiderBase ν c) (spiderToPair ν hx) + 1
private lemma spiderPsiAt_congr (m : ∀ c, MetricSpace (pairUnionSet ν c))
    {c₁ c₂ : ConnectedComponents X} (hc : c₁ = c₂) {x : X}
    (hx₁ : ConnectedComponents.mk x = c₁) (hx₂ : ConnectedComponents.mk x = c₂) :
    spiderPsiAt ν m c₁ x hx₁ = spiderPsiAt ν m c₂ x hx₂ := by subst hc; rfl

private lemma one_lt_spiderPsiAt (hν : ∀ c, ν c ≠ c) (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (c : ConnectedComponents X) (x : X) (hx : ConnectedComponents.mk x = c) :
    1 < spiderPsiAt ν m c x hx := by
  have hpos : 0 < (m c).dist (spiderBase ν c) (spiderToPair ν hx) :=
    @dist_pos (pairUnionSet ν c) (m c) _ _ |>.mpr (spiderBase_ne_toPair hν hx)
  dsimp only [spiderPsiAt]; linarith

private lemma spiderDistSame_comm (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (c : ConnectedComponents X) (x y : X)
    (hx : ConnectedComponents.mk x = c) (hy : ConnectedComponents.mk y = c) :
    spiderDistSame ν m c x y hx hy = spiderDistSame ν m c y x hy hx := (m c).dist_comm _ _
private lemma spiderDistSame_triangle (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (c : ConnectedComponents X) (x y z : X) (hx : ConnectedComponents.mk x = c)
    (hy : ConnectedComponents.mk y = c) (hz : ConnectedComponents.mk z = c) :
    spiderDistSame ν m c x z hx hz ≤
      spiderDistSame ν m c x y hx hy + spiderDistSame ν m c y z hy hz := (m c).dist_triangle _ _ _

private lemma spiderDistSame_le_psi_add (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (c : ConnectedComponents X) (x z : X)
    (hx : ConnectedComponents.mk x = c) (hz : ConnectedComponents.mk z = c) :
    spiderDistSame ν m c x z hx hz ≤ spiderPsiAt ν m c x hx + spiderPsiAt ν m c z hz - 2 := by
  have htri := (m c).dist_triangle (spiderToPair ν hx) (spiderBase ν c) (spiderToPair ν hz)
  rw [(m c).dist_comm (spiderToPair ν hx) (spiderBase ν c)] at htri
  dsimp only [spiderDistSame, spiderPsiAt]; linarith

private lemma spiderPsiAt_le_distSame_add (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (c : ConnectedComponents X) (x y : X)
    (hx : ConnectedComponents.mk x = c) (hy : ConnectedComponents.mk y = c) :
    spiderPsiAt ν m c x hx ≤ spiderDistSame ν m c x y hx hy + spiderPsiAt ν m c y hy := by
  have htri := (m c).dist_triangle (spiderBase ν c) (spiderToPair ν hy) (spiderToPair ν hx)
  rw [(m c).dist_comm (spiderToPair ν hy) (spiderToPair ν hx)] at htri
  dsimp only [spiderDistSame, spiderPsiAt]; linarith

private noncomputable def spiderDist (ν : ConnectedComponents X → ConnectedComponents X)
    (m : ∀ c, MetricSpace (pairUnionSet ν c)) (x y : X) : ℝ := by
  classical
  exact if h : ConnectedComponents.mk x = ConnectedComponents.mk y
    then spiderDistSame ν m (ConnectedComponents.mk x) x y rfl h.symm
    else spiderPsiAt ν m (ConnectedComponents.mk x) x rfl +
      spiderPsiAt ν m (ConnectedComponents.mk y) y rfl

private lemma spiderDist_eq_same (m : ∀ c, MetricSpace (pairUnionSet ν c))
    {c : ConnectedComponents X} {x y : X}
    (hx : ConnectedComponents.mk x = c) (hy : ConnectedComponents.mk y = c) :
    spiderDist ν m x y = spiderDistSame ν m c x y hx hy := by
  classical
  have hxy : ConnectedComponents.mk x = ConnectedComponents.mk y := hx.trans hy.symm
  dsimp only [spiderDist]; split_ifs
  exact spiderDistSame_congr m hx rfl hxy.symm hx hy

private lemma spiderDist_eq_diff (m : ∀ c, MetricSpace (pairUnionSet ν c)) {x y : X}
    (hxy : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    spiderDist ν m x y =
      spiderPsiAt ν m (ConnectedComponents.mk x) x rfl +
        spiderPsiAt ν m (ConnectedComponents.mk y) y rfl := by
  classical
  dsimp only [spiderDist]; split_ifs with h
  · exact (hxy h).elim
  · rfl

@[instance_reducible]
private noncomputable def spiderMetricSpace [LocallyConnectedSpace X] (hν : ∀ c, ν c ≠ c)
    (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (hm_top : ∀ c, (m c).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    MetricSpace X := by
  refine MetricSpace.ofDistTopology (spiderDist ν m) (fun x ↦ ?_) (fun x y ↦ ?_)
    (fun x y z ↦ ?_) (fun s ↦ ?_) (fun x y hzero ↦ ?_)
  · rw [spiderDist_eq_same m rfl rfl]; exact (m _).dist_self _
  · by_cases hxy : ConnectedComponents.mk x = ConnectedComponents.mk y
    · rw [spiderDist_eq_same m rfl hxy.symm, spiderDist_eq_same m hxy.symm rfl,
        spiderDistSame_comm]
    · rw [spiderDist_eq_diff m hxy, spiderDist_eq_diff m (Ne.symm hxy), add_comm]
  · by_cases hxy : ConnectedComponents.mk x = ConnectedComponents.mk y
    · by_cases hyz : ConnectedComponents.mk y = ConnectedComponents.mk z
      · have hxz : ConnectedComponents.mk x = ConnectedComponents.mk z := hxy.trans hyz
        rw [spiderDist_eq_same m rfl hxz.symm, spiderDist_eq_same m rfl hxy.symm,
          spiderDist_eq_same m hxy.symm hxz.symm]
        exact spiderDistSame_triangle m _ x y z rfl hxy.symm hxz.symm
      · have hxz : ConnectedComponents.mk x ≠ ConnectedComponents.mk z :=
          fun h ↦ hyz (hxy.symm.trans h)
        rw [spiderDist_eq_diff m hxz, spiderDist_eq_same m rfl hxy.symm,
          spiderDist_eq_diff m hyz, spiderPsiAt_congr m hxy.symm rfl hxy.symm]
        linarith [spiderPsiAt_le_distSame_add m (ConnectedComponents.mk x) x y rfl hxy.symm]
    · by_cases hyz : ConnectedComponents.mk y = ConnectedComponents.mk z
      · have hxz : ConnectedComponents.mk x ≠ ConnectedComponents.mk z :=
          fun h ↦ hxy (h.trans hyz.symm)
        rw [spiderDist_eq_diff m hxz, spiderDist_eq_diff m hxy,
          spiderDist_eq_same m hyz rfl, spiderDistSame_comm, spiderPsiAt_congr m hyz rfl hyz]
        linarith [spiderPsiAt_le_distSame_add m (ConnectedComponents.mk z) z y rfl hyz]
      · by_cases hxz : ConnectedComponents.mk x = ConnectedComponents.mk z
        · rw [spiderDist_eq_same m rfl hxz.symm, spiderDist_eq_diff m hxy,
            spiderDist_eq_diff m hyz, spiderPsiAt_congr m hxz.symm rfl hxz.symm]
          linarith [spiderDistSame_le_psi_add m (ConnectedComponents.mk x) x z rfl hxz.symm,
            one_lt_spiderPsiAt hν m (ConnectedComponents.mk y) y rfl]
        · rw [spiderDist_eq_diff m hxz, spiderDist_eq_diff m hxy, spiderDist_eq_diff m hyz]
          linarith [one_lt_spiderPsiAt hν m (ConnectedComponents.mk y) y rfl]
  · refine ⟨fun hs x hx ↦ ?_, fun hall ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
    · let c := ConnectedComponents.mk x
      have hs_pre : @IsOpen (pairUnionSet ν c) (m c).toUniformSpace.toTopologicalSpace
          ((↑) ⁻¹' s) := by rw [hm_top c]; exact hs.preimage continuous_subtype_val
      obtain ⟨δ, hδ, hball⟩ := @Metric.isOpen_iff (pairUnionSet ν c) (m c).toPseudoMetricSpace _
        |>.mp hs_pre (spiderToPair ν rfl) hx
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun y hy ↦ ?_⟩
      by_cases hxy : ConnectedComponents.mk x = ConnectedComponents.mk y
      · rw [spiderDist_eq_same m rfl hxy.symm] at hy; dsimp only [spiderDistSame] at hy
        have hy_lt : (m c).dist (spiderToPair ν hxy.symm)
            (spiderToPair ν (rfl : ConnectedComponents.mk x = c)) < δ := by
          rw [(m c).dist_comm]; exact hy.trans_le (min_le_left δ 1)
        exact hball hy_lt
      · rw [spiderDist_eq_diff m hxy] at hy
        linarith [one_lt_spiderPsiAt hν m (ConnectedComponents.mk x) x rfl,
          one_lt_spiderPsiAt hν m (ConnectedComponents.mk y) y rfl, hy.trans_le (min_le_right δ 1)]
    · obtain ⟨ε, hε, hsub⟩ := hall x hx
      let c := ConnectedComponents.mk x
      have hSc_open : IsOpen (pairUnionSet ν c) :=
        isOpen_connectedComponent.union isOpen_connectedComponent
      have hB_open : @IsOpen (pairUnionSet ν c) instTopologicalSpaceSubtype
          (@Metric.ball (pairUnionSet ν c) (m c).toPseudoMetricSpace (spiderToPair ν rfl) ε) := by
        rw [← hm_top c]; exact @Metric.isOpen_ball _ (m c).toPseudoMetricSpace _ _
      let V : Set X := (Subtype.val '' @Metric.ball (pairUnionSet ν c) (m c).toPseudoMetricSpace
        (spiderToPair ν rfl) ε) ∩ connectedComponent (compRep c)
      refine mem_nhds_iff.mpr ⟨V, fun y ⟨⟨u, hu_ball, hu_eq⟩, hy_comp⟩ ↦ ?_,
        (hSc_open.isOpenMap_subtype_val _ hB_open).inter isOpen_connectedComponent,
        ⟨⟨spiderToPair ν rfl, @Metric.mem_ball_self _ (m c).toPseudoMetricSpace
          (spiderToPair ν rfl) ε hε, rfl⟩, mem_compRep_iff.mpr rfl⟩⟩
      have hy_mk : ConnectedComponents.mk y = c := mem_compRep_iff.mp hy_comp
      have hu_pair : u = spiderToPair ν hy_mk := Subtype.ext hu_eq
      refine hsub y ?_
      rw [spiderDist_eq_same m (rfl : ConnectedComponents.mk x = c) hy_mk]
      dsimp only [spiderDistSame]
      have hu_lt : (m c).dist u (spiderToPair ν (rfl : ConnectedComponents.mk x = c)) < ε := hu_ball
      rwa [(m c).dist_comm, ← hu_pair]
  · by_cases hxy : ConnectedComponents.mk x = ConnectedComponents.mk y
    · rw [spiderDist_eq_same m rfl hxy.symm] at hzero
      exact congrArg Subtype.val ((m _).eq_of_dist_eq_zero hzero)
    · rw [spiderDist_eq_diff m hxy] at hzero
      linarith [one_lt_spiderPsiAt hν m (ConnectedComponents.mk x) x rfl,
        one_lt_spiderPsiAt hν m (ConnectedComponents.mk y) y rfl]

private lemma isRoundMetricSpace_spiderMetricSpace [LocallyConnectedSpace X]
    (hν : ∀ c, ν c ≠ c) (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (hm_top : ∀ c, (m c).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (hm_round : ∀ c, @Metric.IsRoundMetricSpace (pairUnionSet ν c) (m c).toPseudoMetricSpace) :
    @Metric.IsRoundMetricSpace X (spiderMetricSpace hν m hm_top).toPseudoMetricSpace := by
  by_contra hnr
  obtain ⟨U, hU, x, hxU, y, hyU, hmin⟩ :=
    @Metric.not_isRoundMetricSpace_iff X (spiderMetricSpace hν m hm_top).toPseudoMetricSpace
      |>.mp hnr
  let cy := ConnectedComponents.mk y
  let W : Set X := U ∩ connectedComponent (compRep cy)
  have hW'_open : @IsOpen (pairUnionSet ν cy) (m cy).toUniformSpace.toTopologicalSpace
      ((↑) ⁻¹' W) := by
    rw [hm_top cy]; exact (hU.inter isOpen_connectedComponent).preimage continuous_subtype_val
  have hyW' : spiderToPair ν (rfl : ConnectedComponents.mk y = cy) ∈ (↑) ⁻¹' W :=
    ⟨hyU, mem_compRep_iff.mpr rfl⟩
  by_cases hxy : ConnectedComponents.mk x = cy
  · refine @Metric.not_isRoundMetricSpace_iff (pairUnionSet ν cy) (m cy).toPseudoMetricSpace
      |>.mpr ⟨(↑) ⁻¹' W, hW'_open, spiderToPair ν hxy, fun h ↦ hxU h.1, spiderToPair ν rfl, hyW',
        fun u hu ↦ ?_⟩ (hm_round cy)
    have hu_mk : ConnectedComponents.mk u.1 = cy := mem_compRep_iff.mp hu.2
    have hle : spiderDist ν m x y ≤ spiderDist ν m x u.1 := hmin u.1 hu.1
    rw [spiderDist_eq_same m hxy (rfl : ConnectedComponents.mk y = cy),
      spiderDist_eq_same m hxy hu_mk] at hle
    exact hle.trans_eq (congrArg ((m cy).dist (spiderToPair ν hxy))
      (Subtype.ext rfl : spiderToPair ν hu_mk = u))
  · have hbW' : spiderBase ν cy ∈ ((↑) ⁻¹' W : Set (pairUnionSet ν cy))ᶜ := fun h ↦ by
      have hmk : ConnectedComponents.mk (compRep (ν cy)) = cy := mem_compRep_iff.mp h.2
      rw [mk_compRep (ν cy)] at hmk; exact hν cy hmk
    refine @Metric.not_isRoundMetricSpace_iff (pairUnionSet ν cy) (m cy).toPseudoMetricSpace
      |>.mpr ⟨(↑) ⁻¹' W, hW'_open, spiderBase ν cy, hbW', spiderToPair ν rfl, hyW',
        fun u hu ↦ ?_⟩ (hm_round cy)
    have hu_mk : ConnectedComponents.mk u.1 = cy := mem_compRep_iff.mp hu.2
    have hle : spiderDist ν m x y ≤ spiderDist ν m x u.1 := hmin u.1 hu.1
    rw [spiderDist_eq_diff m hxy, spiderDist_eq_diff m (fun h ↦ hxy (h.trans hu_mk)),
      spiderPsiAt_congr m hu_mk rfl hu_mk] at hle
    have hpsi_le : spiderPsiAt ν m cy y (rfl : ConnectedComponents.mk y = cy) ≤
        spiderPsiAt ν m cy u.1 hu_mk := by linarith
    dsimp only [spiderPsiAt] at hpsi_le
    exact (by linarith : (m cy).dist (spiderBase ν cy)
        (spiderToPair ν (rfl : ConnectedComponents.mk y = cy)) ≤
      (m cy).dist (spiderBase ν cy) (spiderToPair ν hu_mk)).trans_eq
        (congrArg ((m cy).dist (spiderBase ν cy)) (Subtype.ext rfl : spiderToPair ν hu_mk = u))

private lemma isSleekMetricSpace_spiderMetricSpace [LocallyConnectedSpace X] [Nontrivial X]
    (hν : ∀ c, ν c ≠ c) (m : ∀ c, MetricSpace (pairUnionSet ν c))
    (hm_top : ∀ c, (m c).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (hm_sleek : ∀ c, @Metric.IsSleekMetricSpace (pairUnionSet ν c) (m c).toPseudoMetricSpace) :
    @Metric.IsSleekMetricSpace X (spiderMetricSpace hν m hm_top).toPseudoMetricSpace := by
  by_contra hns
  obtain ⟨U, hU, x, hxU, y, hyU, hmax⟩ :=
    @Metric.not_isSleekMetricSpace_iff X (spiderMetricSpace hν m hm_top) ‹_› |>.mp hns
  let cy := ConnectedComponents.mk y
  let W : Set X := U ∩ connectedComponent (compRep cy)
  have hnt_cy : Nontrivial (pairUnionSet ν cy) :=
    ⟨spiderBase ν cy, spiderToPair ν (rfl : ConnectedComponents.mk y = cy),
      spiderBase_ne_toPair hν (rfl : ConnectedComponents.mk y = cy)⟩
  have hW'_open : @IsOpen (pairUnionSet ν cy) (m cy).toUniformSpace.toTopologicalSpace
      ((↑) ⁻¹' W) := by
    rw [hm_top cy]; exact (hU.inter isOpen_connectedComponent).preimage continuous_subtype_val
  have hyW' : spiderToPair ν (rfl : ConnectedComponents.mk y = cy) ∈ (↑) ⁻¹' W :=
    ⟨hyU, mem_compRep_iff.mpr rfl⟩
  by_cases hxy : ConnectedComponents.mk x = cy
  · refine @Metric.not_isSleekMetricSpace_iff (pairUnionSet ν cy) (m cy) hnt_cy
      |>.mpr ⟨(↑) ⁻¹' W, hW'_open, spiderToPair ν hxy, ⟨hxU, mem_compRep_iff.mpr hxy⟩,
        spiderToPair ν rfl, hyW', fun u hu ↦ ?_⟩ (hm_sleek cy)
    have hu_mk : ConnectedComponents.mk u.1 = cy := mem_compRep_iff.mp hu.2
    have hle : spiderDist ν m x u.1 ≤ spiderDist ν m x y := hmax u.1 hu.1
    rw [spiderDist_eq_same m hxy hu_mk,
      spiderDist_eq_same m hxy (rfl : ConnectedComponents.mk y = cy)] at hle
    exact (congrArg ((m cy).dist (spiderToPair ν hxy))
      (Subtype.ext rfl : u = spiderToPair ν hu_mk)).trans_le hle
  · let r₀ : ℝ := (m cy).dist (spiderBase ν cy)
      (spiderToPair ν (rfl : ConnectedComponents.mk y = cy))
    have hr₀ : 0 < r₀ := @dist_pos (pairUnionSet ν cy) (m cy) _ _
      |>.mpr (spiderBase_ne_toPair hν (rfl : ConnectedComponents.mk y = cy))
    let B' : Set (pairUnionSet ν cy) :=
      @Metric.ball (pairUnionSet ν cy) (m cy).toPseudoMetricSpace (spiderBase ν cy) r₀
    have hV'_open : @IsOpen (pairUnionSet ν cy) (m cy).toUniformSpace.toTopologicalSpace
        (((↑) ⁻¹' W) ∪ B') := by
      let _ : TopologicalSpace (pairUnionSet ν cy) := (m cy).toUniformSpace.toTopologicalSpace
      exact IsOpen.union hW'_open
        (@Metric.isOpen_ball (pairUnionSet ν cy) (m cy).toPseudoMetricSpace (spiderBase ν cy) r₀)
    refine @Metric.not_isSleekMetricSpace_iff (pairUnionSet ν cy) (m cy) hnt_cy
      |>.mpr ⟨((↑) ⁻¹' W) ∪ B', hV'_open, spiderBase ν cy,
        Or.inr (@Metric.mem_ball_self _ (m cy).toPseudoMetricSpace (spiderBase ν cy) r₀ hr₀),
        spiderToPair ν (rfl : ConnectedComponents.mk y = cy), Or.inl hyW', fun u hu ↦ ?_⟩
        (hm_sleek cy)
    rcases hu with huW | huB
    · have hu_mk : ConnectedComponents.mk u.1 = cy := mem_compRep_iff.mp huW.2
      have hle : spiderDist ν m x u.1 ≤ spiderDist ν m x y := hmax u.1 huW.1
      rw [spiderDist_eq_diff m (fun h ↦ hxy (h.trans hu_mk)), spiderDist_eq_diff m hxy,
        spiderPsiAt_congr m hu_mk rfl hu_mk] at hle
      have hpsi_le : spiderPsiAt ν m cy u.1 hu_mk ≤
          spiderPsiAt ν m cy y (rfl : ConnectedComponents.mk y = cy) := by linarith
      dsimp only [spiderPsiAt] at hpsi_le
      have hd_le : (m cy).dist (spiderBase ν cy) (spiderToPair ν hu_mk) ≤
          (m cy).dist (spiderBase ν cy)
            (spiderToPair ν (rfl : ConnectedComponents.mk y = cy)) := by linarith
      exact (congrArg ((m cy).dist (spiderBase ν cy))
        (Subtype.ext rfl : u = spiderToPair ν hu_mk)).trans_le hd_le
    · have hu_lt : (m cy).dist u (spiderBase ν cy) < r₀ := huB
      rw [(m cy).dist_comm] at hu_lt; exact hu_lt.le

end SpiderGluing

private lemma compRep_connectedComponent_ne {X : Type*} [TopologicalSpace X]
    {ν : ConnectedComponents X → ConnectedComponents X} (hν : ∀ c, ν c ≠ c)
    (c : ConnectedComponents X) :
    connectedComponent (compRep c) ≠ connectedComponent (compRep (ν c)) := fun hEq ↦ by
  have h1 := ConnectedComponents.coe_eq_coe.mpr hEq
  rw [mk_compRep c, mk_compRep (ν c)] at h1; exact hν c h1.symm

/-- **Theorem `\label{th7}` (roundness)**: on a locally connected topological space (in particular,
any locally connected metrizable space) admitting an open separation, the space is a round space iff
the union of every pair of distinct connected components is a round space. -/
theorem isRoundSpace_iff_pair_connectedComponents {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X]
    (hsep : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ ∧ Disjoint U V) :
    TopologicalSpace.IsRoundSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        TopologicalSpace.IsRoundSpace ↑(connectedComponent x ∪ connectedComponent y) := by
  have hdisc := exists_open_separation_iff_exists_connectedComponent_ne.mp hsep
  refine ⟨fun _ _ _ _ ↦ TopologicalSpace.isRoundSpace_of_isOpen
    (isOpen_connectedComponent.union isOpen_connectedComponent), fun hpair ↦ ?_⟩
  classical
  obtain ⟨a₀, b₀, hab₀⟩ := hdisc
  have : Nontrivial (ConnectedComponents X) :=
    ⟨ConnectedComponents.mk a₀, ConnectedComponents.mk b₀, ConnectedComponents.coe_ne_coe.mpr hab₀⟩
  choose ν hν using fun c : ConnectedComponents X ↦ exists_ne c
  choose m hm_top hm_round using fun c ↦
    (hpair (compRep c) (compRep (ν c)) (compRep_connectedComponent_ne hν c)).exists_round_metric
  exact ⟨⟨spiderMetricSpace hν m hm_top, rfl,
    isRoundMetricSpace_spiderMetricSpace hν m hm_top hm_round⟩⟩

/-- **Theorem `\label{th7}` (sleekness)**: on a locally connected topological space (in particular,
any locally connected metrizable space) admitting an open separation, the space is a sleek space iff
the union of every pair of distinct connected components is a sleek space. -/
theorem isSleekSpace_iff_pair_connectedComponents {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X]
    (hsep : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ ∧ Disjoint U V) :
    TopologicalSpace.IsSleekSpace X ↔
      ∀ x y : X, connectedComponent x ≠ connectedComponent y →
        TopologicalSpace.IsSleekSpace ↑(connectedComponent x ∪ connectedComponent y) := by
  have hdisc := exists_open_separation_iff_exists_connectedComponent_ne.mp hsep
  refine ⟨fun _ _ _ _ ↦ TopologicalSpace.isSleekSpace_of_isOpen
    (isOpen_connectedComponent.union isOpen_connectedComponent), fun hpair ↦ ?_⟩
  classical
  obtain ⟨a₀, b₀, hab₀⟩ := hdisc
  have : Nontrivial X := ⟨a₀, b₀, fun h ↦ hab₀ (h ▸ rfl)⟩
  have : Nontrivial (ConnectedComponents X) :=
    ⟨ConnectedComponents.mk a₀, ConnectedComponents.mk b₀, ConnectedComponents.coe_ne_coe.mpr hab₀⟩
  choose ν hν using fun c : ConnectedComponents X ↦ exists_ne c
  choose m hm_top hm_sleek using fun c ↦
    (hpair (compRep c) (compRep (ν c)) (compRep_connectedComponent_ne hν c)).exists_sleek_metric
  exact ⟨⟨spiderMetricSpace hν m hm_top, rfl,
    isSleekMetricSpace_spiderMetricSpace hν m hm_top hm_sleek⟩⟩

/-! ### 3. Compact-Interval Witness (Remark 2: $[0, 1] \cup [2, 3] \subseteq \mathbb{R}$) -/

/-- Every closed real interval $[a, b] \subseteq \mathbb{R}$ is a round metric space. -/
theorem isRoundMetricSpace_Icc (a b : ℝ) : Metric.IsRoundMetricSpace ↑(Icc a b) :=
  have _ : CompleteSpace ↑(Icc a b) := isClosed_Icc.completeSpace_coe
  inferInstance

/-- Every closed real interval $[a, b] \subseteq \mathbb{R}$ is a round topological space. -/
theorem isRoundSpace_Icc (a b : ℝ) : TopologicalSpace.IsRoundSpace ↑(Icc a b) :=
  have _ : Metric.IsRoundMetricSpace ↑(Icc a b) := isRoundMetricSpace_Icc a b
  inferInstance

/-- The disconnected subspace $[0, 1] \cup [2, 3] \subseteq \mathbb{R}$ is locally connected. -/
theorem locallyConnectedSpace_Icc_union_Icc :
    LocallyConnectedSpace ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3) := by
  let S : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min ε (2⁻¹ : ℝ)
  have hr : 0 < r := lt_min hε (by norm_num)
  have hr_half : r ≤ 2⁻¹ := min_le_right _ _
  refine ⟨Metric.ball x r, fun y hy ↦ hball (hy.trans_le (min_le_left ε 2⁻¹)),
    Metric.isOpen_ball, Metric.mem_ball_self hr, ⟨x, Metric.mem_ball_self hr⟩, ?_⟩
  rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
  rcases x.2 with hx1 | hx2
  · have himg : Subtype.val '' (Metric.ball x r : Set S) =
        Icc (0 : ℝ) 1 ∩ Ioo ((x : ℝ) - r) ((x : ℝ) + r) := by
      ext y; refine ⟨fun ⟨⟨z, hzS⟩, hz_b, hzy⟩ ↦ ?_,
        fun ⟨hy1, hg, hl⟩ ↦ ⟨⟨y, Or.inl hy1⟩, ?_, rfl⟩⟩
      · subst hzy; have hlt := abs_sub_lt_iff.mp (show |z - (x : ℝ)| < r from hz_b)
        exact ⟨hzS.resolve_right fun hz2 ↦ by linarith [hx1.2, hz2.1],
          by linarith, by linarith⟩
      · exact show |y - (x : ℝ)| < r from abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [himg]; exact ((convex_Icc 0 1).inter (convex_Ioo _ _)).isPreconnected
  · have himg : Subtype.val '' (Metric.ball x r : Set S) =
        Icc (2 : ℝ) 3 ∩ Ioo ((x : ℝ) - r) ((x : ℝ) + r) := by
      ext y; refine ⟨fun ⟨⟨z, hzS⟩, hz_b, hzy⟩ ↦ ?_,
        fun ⟨hy2, hg, hl⟩ ↦ ⟨⟨y, Or.inr hy2⟩, ?_, rfl⟩⟩
      · subst hzy; have hlt := abs_sub_lt_iff.mp (show |z - (x : ℝ)| < r from hz_b)
        exact ⟨hzS.resolve_left fun hz1 ↦ by linarith [hx2.1, hz1.2],
          by linarith, by linarith⟩
      · exact show |y - (x : ℝ)| < r from abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [himg]; exact ((convex_Icc 2 3).inter (convex_Ioo _ _)).isPreconnected

private lemma isClopen_left_Icc_union_Icc :
    IsClopen ((↑) ⁻¹' Icc (0 : ℝ) 1 : Set ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3)) := by
  refine ⟨isClosed_Icc.preimage continuous_subtype_val, ?_⟩
  suffices h : ((↑) ⁻¹' Icc (0 : ℝ) 1 : Set ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3)) = (↑) ⁻¹' Iio (3 / 2 : ℝ) by
    rw [h]; exact isOpen_Iio.preimage continuous_subtype_val
  ext x; simp only [mem_preimage, mem_Iio]
  exact ⟨fun hx ↦ by linarith [hx.2], fun hx ↦ x.2.resolve_right fun hx2 ↦ by linarith [hx2.1]⟩

private lemma isClopen_right_Icc_union_Icc :
    IsClopen ((↑) ⁻¹' Icc (2 : ℝ) 3 : Set ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3)) := by
  refine ⟨isClosed_Icc.preimage continuous_subtype_val, ?_⟩
  suffices h : ((↑) ⁻¹' Icc (2 : ℝ) 3 : Set ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3)) = (↑) ⁻¹' Ioi (3 / 2 : ℝ) by
    rw [h]; exact isOpen_Ioi.preimage continuous_subtype_val
  ext x; simp only [mem_preimage, mem_Ioi]
  exact ⟨fun hx ↦ by linarith [hx.1], fun hx ↦ x.2.resolve_left fun hx1 ↦ by linarith [hx1.2]⟩

/-- Every connected component of the disconnected locally connected subspace
$[0, 1] \cup [2, 3] \subseteq \mathbb{R}$ is a round space. -/
theorem isRoundSpace_connectedComponent_Icc_union_Icc
    (x : ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3)) : TopologicalSpace.IsRoundSpace (connectedComponent x) := by
  let S : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
  rcases x.2 with hx1 | hx2
  · let K₁ : Set S := (↑) ⁻¹' Icc (0 : ℝ) 1
    have hK₁_pre : IsPreconnected K₁ := by
      rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
      suffices h : Subtype.val '' K₁ = Icc (0 : ℝ) 1 by rw [h]; exact isPreconnected_Icc
      ext y; exact ⟨by rintro ⟨_, hz, rfl⟩; exact hz, fun hy ↦ ⟨⟨y, Or.inl hy⟩, hy, rfl⟩⟩
    have hcomp_eq : connectedComponent x = K₁ := Subset.antisymm
      (isClopen_left_Icc_union_Icc.connectedComponent_subset hx1)
      (hK₁_pre.subset_connectedComponent hx1)
    exact (TopologicalSpace.isRoundSpace_iff_of_homeomorph (IsometryEquiv.mk
      ⟨fun u ↦ ⟨u.1.1, hcomp_eq.subset u.2⟩,
       fun v ↦ ⟨⟨v.1, Or.inl v.2⟩, hcomp_eq.symm.subset v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun _ _ ↦ rfl) : connectedComponent x ≃ᵢ ↑(Icc (0 : ℝ) 1)).toHomeomorph).mpr
      (isRoundSpace_Icc 0 1)
  · let K₂ : Set S := (↑) ⁻¹' Icc (2 : ℝ) 3
    have hK₂_pre : IsPreconnected K₂ := by
      rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
      suffices h : Subtype.val '' K₂ = Icc (2 : ℝ) 3 by rw [h]; exact isPreconnected_Icc
      ext y; exact ⟨by rintro ⟨_, hz, rfl⟩; exact hz, fun hy ↦ ⟨⟨y, Or.inr hy⟩, hy, rfl⟩⟩
    have hcomp_eq : connectedComponent x = K₂ := Subset.antisymm
      (isClopen_right_Icc_union_Icc.connectedComponent_subset hx2)
      (hK₂_pre.subset_connectedComponent hx2)
    exact (TopologicalSpace.isRoundSpace_iff_of_homeomorph (IsometryEquiv.mk
      ⟨fun u ↦ ⟨u.1.1, hcomp_eq.subset u.2⟩,
       fun v ↦ ⟨⟨v.1, Or.inr v.2⟩, hcomp_eq.symm.subset v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun _ _ ↦ rfl) : connectedComponent x ≃ᵢ ↑(Icc (2 : ℝ) 3)).toHomeomorph).mpr
      (isRoundSpace_Icc 2 3)

/-- The disconnected locally connected subspace $[0, 1] \cup [2, 3] \subseteq \mathbb{R}$ is not a
round space, showing that roundness of all individual connected components does not imply roundness
of the ambient space without the component-pair condition. -/
theorem not_isRoundSpace_Icc_union_Icc :
    ¬ TopologicalSpace.IsRoundSpace ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3) := by
  let S : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let K₁ : Set S := (↑) ⁻¹' Icc (0 : ℝ) 1
  have hK₁_ne : K₁.Nonempty := ⟨⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, le_rfl, zero_le_one⟩
  have hK₁_ne_univ : K₁ ≠ Set.univ := fun hall ↦ by
    have hmem : (⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩ : S) ∈ K₁ := hall ▸ mem_univ _
    linarith [hmem.2]
  exact TopologicalSpace.not_isRoundSpace_of_isOpen_isCompact isClopen_left_Icc_union_Icc.2
    isClopen_left_Icc_union_Icc.1.isCompact hK₁_ne hK₁_ne_univ

/-- Sharpness witness for `\label{th7}` (Remark 2): $X = [0, 1] \cup [2, 3] \subseteq \mathbb{R}$ is
metrizable and locally connected, and every connected component of $X$ is a round space, yet $X$
itself admits no compatible round metric. -/
theorem two_closed_intervals_locallyConnected_components_round_not_round :
    TopologicalSpace.MetrizableSpace ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3) ∧
      LocallyConnectedSpace ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3) ∧
      (∀ x : ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3),
        TopologicalSpace.IsRoundSpace (connectedComponent x)) ∧
      ¬ TopologicalSpace.IsRoundSpace ↑(Icc (0 : ℝ) 1 ∪ Icc 2 3) :=
  ⟨UniformSpace.metrizableSpace, locallyConnectedSpace_Icc_union_Icc,
    isRoundSpace_connectedComponent_Icc_union_Icc, not_isRoundSpace_Icc_union_Icc⟩

end Papers.arxiv_2209_03101
