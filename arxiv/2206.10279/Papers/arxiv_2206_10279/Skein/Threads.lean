module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10279.Skein.Construction
public import Papers.arxiv_2206_10279.Threads.Reverse

/-!
# Threads Inside the Skein Metric Space `Sk(ω₁)`

This module develops the metric and topological interface for the embedded fat Cantor threads
$T_\gamma(p, q) \subset \mathrm{Sk}(\omega_1)$ from Section 4.1 of Petr Hájek and Andrés Quilis,
*A complete metric space without non-trivial separable Lipschitz retracts*
(`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

For every successor stage $\lambda + 1 < \omega_1$, we lift the attachment equivalence
`skSuccEquiv` to concrete thread embeddings `inclPairThread`, prove that the thread interiors
$T_\gamma(p, q) \setminus \{p, q\}$ partition the successor generation $G_{\lambda + 1}$ into
pairwise disjoint open subsets of $\mathrm{Sk}(\lambda + 1)$, establish exact distance formulas
from thread points to $\mathrm{Sk}(\lambda)$ and between points of $G_{\lambda + 1}$, and construct
oriented thread embeddings `inclSkeinThread` between arbitrary pairs
$p, q \in \mathrm{Sk}(\omega_1)$ with $0 < d(p, q) \le 1 / 2$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `skPairA`, `skPairB`, `pairThread`, `inclPairThread`, `pairThreadRange`, `pairThreadInterior`:
  canonical anchor points and fat Cantor thread embeddings at stage $\lambda + 1$.
- `isometry_inclPairThread`, `inclPairThread_zero`, `inclPairThread_endpoint`,
  `inclPairThread_mem_skSub`, `inclPairThread_mem_skGen`: basic properties of `inclPairThread`.
- `exists_pairThread_of_mem_skGen`, `disjoint_pairThreadInterior`,
  `isOpen_pairThreadInterior_in_skSub`, `exists_clopen_in_skSub_of_mem_skGen`: partition of
  $G_{\lambda + 1}$ into pairwise disjoint open thread interiors and compact clopen neighborhoods
  in $\mathrm{Sk}(\lambda + 1)$.
- `dist_pairThread_base`, `infDist_skSub_pairThread`, `min_dist_pairAnchors_le_one_half`,
  `dist_pairThread_base_of_lt_quarter_left`, `dist_pairThread_base_of_lt_quarter_right`,
  `dist_pairThread_pairThread_ne_pair`, `dist_pairThread_pairThread_same_pair`,
  `min_dist_pairAnchors_le_of_not_mem_pairThreadInterior`: exact distance formulas in
  $\mathrm{Sk}(\lambda + 1)$.
- `skeinThread`, `inclSkeinThread`, `isometry_inclSkeinThread`, `inclSkeinThread_zero`,
  `inclSkeinThread_endpoint`, `hasSmallGaps_skeinThread`, `gapLength_lt_of_skeinThread`,
  `one_half_lt_volume_skeinThread`, `interior_skeinThread_eq_empty`: oriented thread
  $T_\gamma(p, q)$ between any $p, q \in \mathrm{Sk}(\omega_1)$ with $0 < d(p, q) \le 1 / 2$.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.1 (lines 891–898): `skeinThread`, `inclSkeinThread`,
    `isOpen_pairThreadInterior_in_skSub`, `exists_pairThread_of_mem_skGen`,
    `exists_clopen_in_skSub_of_mem_skGen`, and the successor-stage distance formulas used
    throughout Sections 4.2–4.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10279

open MeasureTheory Metric Set
open scoped NNReal Ordinal Topology

/-! ### Canonical Pair Anchors and Threads at Stage `λ + 1` -/

/-- The first anchor point `p ∈ skSub λ` of an ordered pair `i : skPairs λ`. -/
noncomputable def skPairA {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) : SkOmega1 :=
  (skSubEquiv hlam.le ⟨i.1.1.1, i.1.1.2⟩).1

/-- The second anchor point `q ∈ skSub λ` of an ordered pair `i : skPairs λ`. -/
noncomputable def skPairB {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) : SkOmega1 :=
  (skSubEquiv hlam.le ⟨i.1.2.1, i.1.2.2⟩).1

theorem skPairA_val {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    (skPairA hlam i).1 = i.1.1.1 :=
  skSubEquiv_val hlam.le ⟨i.1.1.1, i.1.1.2⟩

theorem skPairB_val {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    (skPairB hlam i).1 = i.1.2.1 :=
  skSubEquiv_val hlam.le ⟨i.1.2.1, i.1.2.2⟩

theorem skPairA_mem_skSub {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    skPairA hlam i ∈ skSub lam :=
  (skSubEquiv hlam.le ⟨i.1.1.1, i.1.1.2⟩).2

theorem skPairB_mem_skSub {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    skPairB hlam i ∈ skSub lam :=
  (skSubEquiv hlam.le ⟨i.1.2.1, i.1.2.2⟩).2

theorem skPair_dist_eq {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    dist (skPairA hlam i) (skPairB hlam i) = skeinDist lam i.1.1.1 i.1.2.1 := by
  rw [dist_eq_skeinDist hlam.le (skPairA_mem_skSub hlam i) (skPairB_mem_skSub hlam i),
    skPairA_val, skPairB_val]

theorem skPair_dist_pos {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    0 < dist (skPairA hlam i) (skPairB hlam i) := by
  rw [skPair_dist_eq]; exact i.2.2.2.1

theorem skPair_dist_le {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    dist (skPairA hlam i) (skPairB hlam i) ≤ 1 / 2 := by
  rw [skPair_dist_eq]; exact i.2.2.2.2

theorem skPairA_ne_skPairB {lam : Ordinal.{0}} (hlam : lam < omega1) (i : skPairs lam) :
    skPairA hlam i ≠ skPairB hlam i :=
  dist_pos.mp (skPair_dist_pos hlam i)

/-- The canonical fat Cantor thread `T_γ(1, d(p, q))` attached to `i : skPairs λ`. -/
noncomputable abbrev pairThread {lam : Ordinal.{0}} (i : skPairs lam) (γ : DeltaSeq) : RThread :=
  fatThread γ (skeinDist lam i.1.1.1 i.1.2.1) i.2.2.2.1 (i.2.2.2.2.trans (by norm_num))

/-- Isometric embedding of `pairThread i γ` into `Sk(ω₁)` at stage `λ + 1`. -/
noncomputable def inclPairThread {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point) : SkOmega1 :=
  (skSuccEquiv hlam (Attachment.inclPiece pairAnchorMap i (ThreadingSpace.inclThread γ t))).1

theorem isometry_inclPairThread {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    Isometry (inclPairThread hlam i γ) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  rw [inclPairThread, inclPairThread, skSuccEquiv_dist_eq hlam]
  exact (Attachment.dist_inclPiece_inclPiece_eq pairAnchorMap
    (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
    (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
    (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j)
    (ThreadingSpace.inclThread γ t₁) (ThreadingSpace.inclThread γ t₂)).trans
    ((ThreadingSpace.isometry_inclThread γ).dist_eq t₁ t₂)

theorem inclPairThread_zero {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    inclPairThread hlam i γ (pairThread i γ).zero = skPairA hlam i := by
  apply Subtype.ext
  unfold inclPairThread
  rw [ThreadingSpace.inclThread_zero, skSuccEquiv_inclPiece_anchorA, skPairA_val]

theorem inclPairThread_endpoint {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    inclPairThread hlam i γ (pairThread i γ).endpoint = skPairB hlam i := by
  apply Subtype.ext
  unfold inclPairThread
  rw [ThreadingSpace.inclThread_endpoint, skSuccEquiv_inclPiece_anchorB, skPairB_val]

theorem inclPairThread_mem_skSub {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point) :
    inclPairThread hlam i γ t ∈ skSub (Order.succ lam) :=
  (skSuccEquiv hlam _).2

private theorem inclThread_notMem_anchorSet {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}
    {γ : DeltaSeq} {t : (fatThread γ a ha ha1).Point}
    (ht0 : t ≠ (fatThread γ a ha ha1).zero) (ht1 : t ≠ (fatThread γ a ha ha1).endpoint) :
    ThreadingSpace.inclThread γ t ∉ ThreadingSpace.anchorSet := by
  rintro (hA | hB)
  · rw [← ThreadingSpace.inclThread_zero γ] at hA
    exact ht0 ((ThreadingSpace.isometry_inclThread γ).injective hA)
  · rw [← ThreadingSpace.inclThread_endpoint γ] at hB
    exact ht1 ((ThreadingSpace.isometry_inclThread γ).injective hB)

private theorem skSuccEquiv_piece_notMem_skSub {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (y : pairThreadSpace i) (hy : y ∉ ThreadingSpace.anchorSet) :
    (skSuccEquiv hlam (.piece i y hy)).1 ∉ skSub lam := by
  intro hmem
  have hbase : skSuccEquiv hlam (.base ⟨(skSuccEquiv hlam (.piece i y hy)).1.1, hmem⟩) =
      skSuccEquiv hlam (.piece i y hy) := by
    apply Subtype.ext
    apply Subtype.ext
    exact skSuccEquiv_base hlam _
  have heq := (skSuccEquiv hlam).injective hbase
  cases heq

theorem inclPairThread_mem_skGen {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) {t : (pairThread i γ).Point}
    (ht0 : t ≠ (pairThread i γ).zero) (ht1 : t ≠ (pairThread i γ).endpoint) :
    inclPairThread hlam i γ t ∈ skGen (Order.succ lam) := by
  refine ⟨inclPairThread_mem_skSub hlam i γ t, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro α hα
  have hnot : inclPairThread hlam i γ t ∉ skSub lam := by
    have hna := inclThread_notMem_anchorSet ht0 ht1
    unfold inclPairThread
    rw [Attachment.inclPiece_not_mem pairAnchorMap hna]
    exact skSuccEquiv_piece_notMem_skSub hlam i _ hna
  exact hnot (skSub_mono (Order.le_of_lt_succ α.2) hα)

/-- The embedded thread `T_γ(p, q)` as a subset of `Sk(ω₁)`. -/
noncomputable def pairThreadRange {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) : Set SkOmega1 :=
  Set.range (inclPairThread hlam i γ)

/-- The interior `T_γ(p, q) \ {p, q}` of an embedded thread at stage `λ + 1`. -/
noncomputable def pairThreadInterior {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) : Set SkOmega1 :=
  pairThreadRange hlam i γ \ {skPairA hlam i, skPairB hlam i}

theorem mem_pairThreadInterior_iff {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) {x : SkOmega1} :
    x ∈ pairThreadInterior hlam i γ ↔
      ∃ t : (pairThread i γ).Point,
        t ≠ (pairThread i γ).zero ∧ t ≠ (pairThread i γ).endpoint ∧
        inclPairThread hlam i γ t = x := by
  constructor
  · rintro ⟨⟨t, rfl⟩, hnot⟩
    refine ⟨t, fun ht0 ↦ hnot ?_, fun ht1 ↦ hnot ?_, rfl⟩
    · simp [ht0, inclPairThread_zero]
    · simp [ht1, inclPairThread_endpoint]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
    · rw [← inclPairThread_zero hlam i γ] at hA
      exact ht0 ((isometry_inclPairThread hlam i γ).injective hA)
    · rw [← inclPairThread_endpoint hlam i γ] at hB
      exact ht1 ((isometry_inclPairThread hlam i γ).injective hB)

theorem pairThreadInterior_subset_skGen {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    pairThreadInterior hlam i γ ⊆ skGen (Order.succ lam) := by
  intro x hx
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hx
  exact inclPairThread_mem_skGen hlam i γ ht0 ht1

theorem isCompact_pairThreadRange {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    IsCompact (pairThreadRange hlam i γ) :=
  isCompact_range (isometry_inclPairThread hlam i γ).continuous

theorem isClosed_pairThreadRange {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    IsClosed (pairThreadRange hlam i γ) :=
  (isCompact_pairThreadRange hlam i γ).isClosed

/-! ### Partition and Openness of Thread Interiors in `Sk(λ + 1)` -/

theorem inclPairThread_injective_params {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i₁ i₂ : skPairs lam} {γ₁ γ₂ : DeltaSeq}
    {t₁ : (pairThread i₁ γ₁).Point} {t₂ : (pairThread i₂ γ₂).Point}
    (ht₁0 : t₁ ≠ (pairThread i₁ γ₁).zero) (ht₁1 : t₁ ≠ (pairThread i₁ γ₁).endpoint)
    (ht₂0 : t₂ ≠ (pairThread i₂ γ₂).zero) (ht₂1 : t₂ ≠ (pairThread i₂ γ₂).endpoint)
    (heq : inclPairThread hlam i₁ γ₁ t₁ = inclPairThread hlam i₂ γ₂ t₂) :
    i₁ = i₂ ∧ γ₁ = γ₂ := by
  have h1 := inclThread_notMem_anchorSet ht₁0 ht₁1
  have h2 := inclThread_notMem_anchorSet ht₂0 ht₂1
  have hsub : skSuccEquiv hlam
      (Attachment.inclPiece pairAnchorMap i₁ (ThreadingSpace.inclThread γ₁ t₁)) =
      skSuccEquiv hlam
      (Attachment.inclPiece pairAnchorMap i₂ (ThreadingSpace.inclThread γ₂ t₂)) :=
    Subtype.ext heq
  have hatt := (skSuccEquiv hlam).injective hsub
  rw [Attachment.inclPiece_not_mem pairAnchorMap h1,
    Attachment.inclPiece_not_mem pairAnchorMap h2] at hatt
  injection hatt with hi hy_heq
  subst hi
  have hy_eq : ThreadingSpace.inclThread γ₁ t₁ = ThreadingSpace.inclThread γ₂ t₂ :=
    eq_of_heq hy_heq
  refine ⟨rfl, ?_⟩
  by_contra hγ
  have hmem : ThreadingSpace.inclThread γ₁ t₁ ∈
      Set.range (ThreadingSpace.inclThread γ₁) ∩ Set.range (ThreadingSpace.inclThread γ₂) :=
    ⟨⟨t₁, rfl⟩, ⟨t₂, hy_eq.symm⟩⟩
  rw [ThreadingSpace.range_inclThread_inter hγ] at hmem
  exact h1 hmem

theorem disjoint_pairThreadInterior {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i₁ i₂ : skPairs lam} {γ₁ γ₂ : DeltaSeq} (hne : i₁ ≠ i₂ ∨ γ₁ ≠ γ₂) :
    Disjoint (pairThreadInterior hlam i₁ γ₁) (pairThreadInterior hlam i₂ γ₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨t₁, ht₁0, ht₁1, rfl⟩ := (mem_pairThreadInterior_iff hlam i₁ γ₁).mp hx₁
  obtain ⟨t₂, ht₂0, ht₂1, heq⟩ := (mem_pairThreadInterior_iff hlam i₂ γ₂).mp hx₂
  have ⟨hi, hγ⟩ := inclPairThread_injective_params hlam ht₁0 ht₁1 ht₂0 ht₂1 heq.symm
  exact hne.elim (fun h ↦ h hi) (fun h ↦ h hγ)

/-- Every point of a successor generation `G_{λ + 1}` belongs to a unique pair-thread interior. -/
theorem exists_pairThread_of_mem_skGen {lam : Ordinal.{0}} (hlam : lam < omega1)
    {x : SkOmega1} (hx : x ∈ skGen (Order.succ lam)) :
    ∃ (i : skPairs lam) (γ : DeltaSeq), x ∈ pairThreadInterior hlam i γ := by
  let a : skSuccAttach lam := (skSuccEquiv hlam).symm ⟨x, hx.1⟩
  have ha : (skSuccEquiv hlam a).1 = x :=
    congrArg Subtype.val ((skSuccEquiv hlam).apply_symm_apply _)
  cases h : a with
  | base y =>
    exfalso
    have hx_lam : x ∈ skSub lam := by
      have : x.1 = y.1 := by rw [← ha, h]; exact skSuccEquiv_base hlam y
      change x.1 ∈ skeinSet lam
      rw [this]; exact y.2
    exact hx.2 (mem_iUnion.mpr ⟨⟨lam, Order.lt_succ lam⟩, hx_lam⟩)
  | piece i y hy =>
    rcases ThreadingSpace.exists_mem_inclThread y with hA | hB | ⟨γ, ⟨⟨t, hy_eq⟩, _⟩, _⟩
    · exact (hy (Or.inl hA)).elim
    · exact (hy (Or.inr hB)).elim
    · have ht0 : t ≠ (pairThread i γ).zero := fun h0 ↦ by
        rw [h0, ThreadingSpace.inclThread_zero] at hy_eq
        exact hy (Or.inl hy_eq.symm)
      have ht1 : t ≠ (pairThread i γ).endpoint := fun h1 ↦ by
        rw [h1, ThreadingSpace.inclThread_endpoint] at hy_eq
        exact hy (Or.inr hy_eq.symm)
      refine ⟨i, γ, (mem_pairThreadInterior_iff hlam i γ).mpr ⟨t, ht0, ht1, ?_⟩⟩
      unfold inclPairThread
      rw [hy_eq, Attachment.inclPiece_not_mem pairAnchorMap hy, ← h, ha]

/-- Each thread interior `T_γ(p, q) \ {p, q}` is open in `Sk(λ + 1)` (Section 4.1). -/
theorem isOpen_pairThreadInterior_in_skSub {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) :
    IsOpen (((↑) : skSub (Order.succ lam) → SkOmega1) ⁻¹' pairThreadInterior hlam i γ) := by
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  let _ := Attachment.metricSpace
    (Φ := pairAnchorMap (S := skeinSet lam)
      (prev := ⋃ α : Set.Iio lam, skeinSet α.1) (d := skeinDist lam))
    (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
    (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
    (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j)
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨t, ht0, ht1, ht_eq⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hx
  have hna := inclThread_notMem_anchorSet ht0 ht1
  let y : pairThreadSpace i := ThreadingSpace.inclThread γ t
  have hy_open : y ∈ Set.range (ThreadingSpace.inclThread γ) \ ThreadingSpace.anchorSet :=
    ⟨⟨t, rfl⟩, hna⟩
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (ThreadingSpace.isOpen_threadInterior γ) y hy_open
  have hpiece_open := Attachment.isOpen_piece
    (Φ := pairAnchorMap (S := skeinSet lam)
      (prev := ⋃ α : Set.Iio lam, skeinSet α.1) (d := skeinDist lam))
    (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
    (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
    (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j) i
  have ha_mem : (Attachment.piece i y hna : Attachment (skeinSet lam)
      (fun j : skPairs lam ↦ pairThreadSpace j) (fun _ ↦ ThreadingSpace.anchorSet)) ∈
      {a | ∃ p hp, a = .piece i p hp} := ⟨y, hna, rfl⟩
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hpiece_open _ ha_mem
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz ↦ ?_⟩
  have hxa : x = skSuccEquiv hlam (.piece i y hna) := by
    apply Subtype.ext
    rw [← ht_eq]
    unfold inclPairThread
    rw [Attachment.inclPiece_not_mem pairAnchorMap hna]
  let b : Attachment (skeinSet lam) (fun j : skPairs lam ↦ pairThreadSpace j)
      (fun _ ↦ ThreadingSpace.anchorSet) := (skSuccEquiv hlam).symm z
  have hdist_ba : dist b (.piece i y hna) < min r₁ r₂ := by
    have hzx : dist z.1 x.1 < min r₁ r₂ := Metric.mem_ball.mp hz
    have hzb : z.1 = (skSuccEquiv hlam b).1 :=
      congrArg Subtype.val ((skSuccEquiv hlam).apply_symm_apply z).symm
    rw [hzb, hxa, skSuccEquiv_dist_eq hlam] at hzx
    exact hzx
  obtain ⟨w, hw, hbw⟩ := hball₂ (Metric.mem_ball.mpr (lt_of_lt_of_le hdist_ba (min_le_right _ _)))
  have hdist_wy : dist w y < r₁ := by
    have hlt := lt_of_lt_of_le hdist_ba (min_le_left _ _)
    rw [hbw] at hlt
    rwa [Attachment.dist_piece_piece_same pairAnchorMap
      (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
      (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
      (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j)] at hlt
  obtain ⟨⟨s, hs⟩, hw_na⟩ := hball₁ (Metric.mem_ball.mpr hdist_wy)
  have hs0 : s ≠ (pairThread i γ).zero := fun h0 ↦ by
    rw [h0, ThreadingSpace.inclThread_zero] at hs
    exact hw_na (hs ▸ Or.inl rfl)
  have hs1 : s ≠ (pairThread i γ).endpoint := fun h1 ↦ by
    rw [h1, ThreadingSpace.inclThread_endpoint] at hs
    exact hw_na (hs ▸ Or.inr rfl)
  refine (mem_pairThreadInterior_iff hlam i γ).mpr ⟨s, hs0, hs1, ?_⟩
  unfold inclPairThread
  rw [hs, Attachment.inclPiece_not_mem pairAnchorMap hw, ← hbw]
  exact congrArg Subtype.val ((skSuccEquiv hlam).apply_symm_apply z)

/-- Every point `x ∈ pairThreadInterior hlam i γ` has an arbitrarily small compact neighborhood
`C₀ ⊆ pairThreadInterior hlam i γ` which is clopen in `Sk(λ + 1)` (used in Section 4.4). -/
theorem exists_clopen_in_skSub_of_mem_skGen {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i : skPairs lam} {γ : DeltaSeq} {x : SkOmega1}
    (hx : x ∈ pairThreadInterior hlam i γ) {r : ℝ} (hr : 0 < r) :
    ∃ C₀ : Set SkOmega1,
      IsCompact C₀ ∧ C₀ ⊆ pairThreadInterior hlam i γ ∧ x ∈ C₀ ∧ Metric.diam C₀ < r ∧
      IsClopen (((↑) : skSub (Order.succ lam) → SkOmega1) ⁻¹' C₀) := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hx
  have hd0 : 0 < dist t (pairThread i γ).zero := dist_pos.mpr ht0
  have hd1 : 0 < dist t (pairThread i γ).endpoint := dist_pos.mpr ht1
  let r' := min r (min (dist t (pairThread i γ).zero) (dist t (pairThread i γ).endpoint))
  have hr' : 0 < r' := lt_min hr (lt_min hd0 hd1)
  obtain ⟨U, hU_clopen, htU, hU_diam, _⟩ := exists_isClopen_mem_diam_lt t hr'
  have hU_no0 : (pairThread i γ).zero ∉ U := fun h0 ↦ by
    have hle : dist t (pairThread i γ).zero ≤ Metric.diam U :=
      Metric.dist_le_diam_of_mem hU_clopen.isClosed.isCompact.isBounded htU h0
    linarith [hU_diam, min_le_right r (min (dist t (pairThread i γ).zero)
      (dist t (pairThread i γ).endpoint)),
      min_le_left (dist t (pairThread i γ).zero) (dist t (pairThread i γ).endpoint)]
  have hU_no1 : (pairThread i γ).endpoint ∉ U := fun h1 ↦ by
    have hle : dist t (pairThread i γ).endpoint ≤ Metric.diam U :=
      Metric.dist_le_diam_of_mem hU_clopen.isClosed.isCompact.isBounded htU h1
    linarith [hU_diam, min_le_right r (min (dist t (pairThread i γ).zero)
      (dist t (pairThread i γ).endpoint)),
      min_le_right (dist t (pairThread i γ).zero) (dist t (pairThread i γ).endpoint)]
  let C₀ : Set SkOmega1 := inclPairThread hlam i γ '' U
  have hC₀_comp : IsCompact C₀ :=
    hU_clopen.isClosed.isCompact.image (isometry_inclPairThread hlam i γ).continuous
  have hC₀_sub : C₀ ⊆ pairThreadInterior hlam i γ := by
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_pairThreadInterior_iff hlam i γ).mpr
      ⟨u, fun h ↦ hU_no0 (h ▸ hu), fun h ↦ hU_no1 (h ▸ hu), rfl⟩
  have hC₀_diam : Metric.diam C₀ < r := by
    rw [(isometry_inclPairThread hlam i γ).diam_image]
    exact hU_diam.trans_le (min_le_left _ _)
  have hC₀_closed : IsClosed (((↑) : skSub (Order.succ lam) → SkOmega1) ⁻¹' C₀) :=
    hC₀_comp.isClosed.preimage continuous_subtype_val
  have hC₀_open : IsOpen (((↑) : skSub (Order.succ lam) → SkOmega1) ⁻¹' C₀) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨u, hu, huz⟩
    obtain ⟨δ₁, hδ₁, hUball⟩ := Metric.isOpen_iff.mp hU_clopen.isOpen u hu
    have hz_int : z ∈ ((↑) : skSub (Order.succ lam) → SkOmega1) ⁻¹'
        pairThreadInterior hlam i γ := hC₀_sub ⟨u, hu, huz⟩
    obtain ⟨δ₂, hδ₂, hIball⟩ :=
      Metric.isOpen_iff.mp (isOpen_pairThreadInterior_in_skSub hlam i γ) z hz_int
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
    have hw_int : w.1 ∈ pairThreadInterior hlam i γ :=
      hIball (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))
    obtain ⟨v, _, _, hvw⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hw_int
    have hvu : dist v u < δ₁ := by
      have hlt : dist w.1 z.1 < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
      rw [← hvw, ← huz, (isometry_inclPairThread hlam i γ).dist_eq] at hlt
      exact hlt
    exact ⟨v, hUball (Metric.mem_ball.mpr hvu), hvw⟩
  exact ⟨C₀, hC₀_comp, hC₀_sub, ⟨t, htU, rfl⟩, hC₀_diam, ⟨hC₀_closed, hC₀_open⟩⟩

/-! ### Exact Distance Formulas in `Sk(λ + 1)` -/

private theorem dist_thread_zero_eq {T : RThread} (t : T.Point) :
    dist t T.zero = min t.val (T.len - t.val + T.width) := by
  rw [RThread.Point.dist_eq, threadDist_def, RThread.zero_val, sub_zero, abs_of_nonneg t.val_nonneg]
  have h1 : t.val + (T.len - 0) + T.width = T.len + t.val + T.width := by ring
  have h2 : 0 + (T.len - t.val) + T.width = T.len - t.val + T.width := by ring
  have hmin : min (T.len + t.val + T.width) (T.len - t.val + T.width) =
      T.len - t.val + T.width := min_eq_right (by linarith [t.val_nonneg])
  rw [h1, h2, hmin]

private theorem dist_thread_endpoint_eq {T : RThread} (t : T.Point) :
    dist t T.endpoint = min (T.len - t.val) (t.val + T.width) := by
  rw [RThread.Point.dist_eq, threadDist_def, RThread.endpoint_val,
    abs_of_nonpos (sub_nonpos.mpr t.val_le_len), neg_sub]
  have h1 : t.val + (T.len - T.len) + T.width = t.val + T.width := by ring
  have h2 : T.len + (T.len - t.val) + T.width = 2 * T.len - t.val + T.width := by ring
  have hmin : min (t.val + T.width) (2 * T.len - t.val + T.width) = t.val + T.width :=
    min_eq_left (by linarith [t.val_le_len])
  rw [h1, h2, hmin]

private theorem distToBase_pair_eq {lam : Ordinal.{0}} (i : skPairs lam)
    (y : pairThreadSpace i) (z : skeinSet lam) :
    let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
    Attachment.distToBase
      (Φ := pairAnchorMap (S := skeinSet lam)
        (prev := ⋃ α : Set.Iio lam, skeinSet α.1) (d := skeinDist lam)) i y z =
      min (dist y ThreadingSpace.anchorA + skeinDist lam i.1.1.1 z.1)
          (dist y ThreadingSpace.anchorB + skeinDist lam i.1.2.1 z.1) := by
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  let aA : ThreadingSpace.anchorSet (a := skeinDist lam i.1.1.1 i.1.2.1)
      (ha := i.2.2.2.1) (ha1 := i.2.2.2.2.trans (by norm_num)) :=
    ⟨ThreadingSpace.anchorA, Or.inl rfl⟩
  let aB : ThreadingSpace.anchorSet (a := skeinDist lam i.1.1.1 i.1.2.1)
      (ha := i.2.2.2.1) (ha1 := i.2.2.2.2.trans (by norm_num)) :=
    ⟨ThreadingSpace.anchorB, Or.inr rfl⟩
  have hA_val : pairAnchorMap i aA = i.1.1 := pairAnchorMap_anchorA i
  have hB_val : pairAnchorMap i aB = i.1.2 := pairAnchorMap_anchorB i
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have hle := Attachment.distToBase_le pairAnchorMap y z aA
      rw [hA_val] at hle
      exact hle
    · have hle := Attachment.distToBase_le pairAnchorMap y z aB
      rw [hB_val] at hle
      exact hle
  · obtain ⟨u, hu⟩ := Attachment.exists_distToBase_eq pairAnchorMap
      ThreadingSpace.anchorSet_nonempty ThreadingSpace.isCompact_anchorSet
      (isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) i) y z
    rw [hu]
    rcases u.2 with huA | huB
    · have hu_eq : u = aA := Subtype.ext huA
      rw [hu_eq, hA_val]; exact min_le_left _ _
    · have hu_eq : u = aB := Subtype.ext huB
      rw [hu_eq, hB_val]; exact min_le_right _ _

/-- Distance from a thread point in `Sk(λ + 1)` to any `z ∈ Sk(λ)` is the minimum over its two
anchors. -/
theorem dist_pairThread_base {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    {z : SkOmega1} (hz : z ∈ skSub lam) :
    dist (inclPairThread hlam i γ t) z =
      min (dist (inclPairThread hlam i γ t) (skPairA hlam i) + dist (skPairA hlam i) z)
          (dist (inclPairThread hlam i γ t) (skPairB hlam i) + dist (skPairB hlam i) z) := by
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  have hz_eq : (skSuccEquiv hlam (.base ⟨z.1, hz⟩)).1 = z :=
    Subtype.ext (skSuccEquiv_base hlam ⟨z.1, hz⟩)
  have hd : dist (inclPairThread hlam i γ t) z =
      Attachment.distToBase pairAnchorMap i (ThreadingSpace.inclThread γ t) ⟨z.1, hz⟩ := by
    conv_lhs => rw [← hz_eq]
    rw [inclPairThread, skSuccEquiv_dist_eq hlam]
    exact Attachment.dist_inclPiece_base pairAnchorMap
      (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
      (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
      (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j) _ _
  have hdA : dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorA := by
    rw [← inclPairThread_zero hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
      ← ThreadingSpace.inclThread_zero γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
  have hdB : dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorB := by
    rw [← inclPairThread_endpoint hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
      ← ThreadingSpace.inclThread_endpoint γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
  rw [hd, distToBase_pair_eq i _ ⟨z.1, hz⟩, hdA, hdB,
    dist_eq_skeinDist hlam.le (skPairA_mem_skSub hlam i) hz,
    dist_eq_skeinDist hlam.le (skPairB_mem_skSub hlam i) hz, skPairA_val, skPairB_val]

/-- Distance from a thread point in `Sk(λ + 1)` to `Sk(λ)` equals the minimum distance to its two
anchors. -/
theorem infDist_skSub_pairThread {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point) :
    Metric.infDist (inclPairThread hlam i γ t) (skSub lam) =
      min (dist (inclPairThread hlam i γ t) (skPairA hlam i))
          (dist (inclPairThread hlam i γ t) (skPairB hlam i)) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Metric.infDist_le_dist_of_mem (skPairA_mem_skSub hlam i))
      (Metric.infDist_le_dist_of_mem (skPairB_mem_skSub hlam i))
  · rw [Metric.le_infDist (skSub_nonempty lam)]
    intro z hz
    rw [dist_pairThread_base hlam i γ t hz]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg))
      ((min_le_right _ _).trans (le_add_of_nonneg_right dist_nonneg))

/-- Every thread point in `Sk(λ + 1)` has distance at most `1 / 2` to one of its two anchors. -/
theorem min_dist_pairAnchors_le_one_half {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point) :
    min (dist (inclPairThread hlam i γ t) (skPairA hlam i))
        (dist (inclPairThread hlam i γ t) (skPairB hlam i)) ≤ 1 / 2 := by
  have hA : dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorA := by
    rw [← inclPairThread_zero hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
      ← ThreadingSpace.inclThread_zero γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
  have hB : dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorB := by
    rw [← inclPairThread_endpoint hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
      ← ThreadingSpace.inclThread_endpoint γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
  rw [hA, hB]
  exact ThreadingSpace.min_dist_anchors_le_one_half (ThreadingSpace.inclThread γ t)

private theorem dist_pairThread_anchorB_of_lt_quarter {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    (ht : dist (inclPairThread hlam i γ t) (skPairA hlam i) < 1 / 4)
    (hleAB : dist (inclPairThread hlam i γ t) (skPairA hlam i) ≤
      dist (inclPairThread hlam i γ t) (skPairB hlam i)) :
    dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      dist (inclPairThread hlam i γ t) (skPairA hlam i) +
        dist (skPairA hlam i) (skPairB hlam i) := by
  have hA : dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      dist t (pairThread i γ).zero := by
    rw [← inclPairThread_zero hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq]
  have hB : dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      dist t (pairThread i γ).endpoint := by
    rw [← inclPairThread_endpoint hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq]
  have hAB : dist (skPairA hlam i) (skPairB hlam i) = (pairThread i γ).width :=
    skPair_dist_eq hlam i
  have ha_le : (pairThread i γ).width ≤ 1 / 2 := i.2.2.2.2
  have ha_pos : 0 < (pairThread i γ).width := i.2.2.2.1
  have ht0 : 0 ≤ t.val := t.val_nonneg
  have ht1 : t.val ≤ 1 := t.val_le_len
  rw [hA, dist_thread_zero_eq] at ht
  rw [hA, hB, dist_thread_zero_eq, dist_thread_endpoint_eq] at hleAB
  have ht_lt : t.val < 1 / 4 := by
    rcases le_total t.val ((pairThread i γ).len - t.val + (pairThread i γ).width) with hle | hle
    · rwa [min_eq_left hle] at ht
    · rw [min_eq_right hle] at hleAB
      have h1 : (pairThread i γ).len - t.val + (pairThread i γ).width ≤
          (pairThread i γ).len - t.val := hleAB.trans (min_le_left _ _)
      linarith
  have hd0 : dist t (pairThread i γ).zero = t.val := by
    rw [dist_thread_zero_eq]; exact min_eq_left (by change t.val ≤ 1 - t.val + _; linarith)
  have hd1 : dist t (pairThread i γ).endpoint = t.val + (pairThread i γ).width := by
    rw [dist_thread_endpoint_eq]
    exact min_eq_right (by change t.val + (pairThread i γ).width ≤ 1 - t.val; linarith)
  rw [hB, hA, hAB, hd0, hd1]

private theorem dist_pairThread_anchorA_of_lt_quarter {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    (ht : dist (inclPairThread hlam i γ t) (skPairB hlam i) < 1 / 4)
    (hleBA : dist (inclPairThread hlam i γ t) (skPairB hlam i) ≤
      dist (inclPairThread hlam i γ t) (skPairA hlam i)) :
    dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      dist (inclPairThread hlam i γ t) (skPairB hlam i) +
        dist (skPairB hlam i) (skPairA hlam i) := by
  have hA : dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      dist t (pairThread i γ).zero := by
    rw [← inclPairThread_zero hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq]
  have hB : dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      dist t (pairThread i γ).endpoint := by
    rw [← inclPairThread_endpoint hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq]
  have hAB : dist (skPairB hlam i) (skPairA hlam i) = (pairThread i γ).width := by
    rw [dist_comm]; exact skPair_dist_eq hlam i
  have ha_le : (pairThread i γ).width ≤ 1 / 2 := i.2.2.2.2
  have ha_pos : 0 < (pairThread i γ).width := i.2.2.2.1
  have ht0 : 0 ≤ t.val := t.val_nonneg
  have ht1 : t.val ≤ 1 := t.val_le_len
  rw [hB, dist_thread_endpoint_eq] at ht
  rw [hA, hB, dist_thread_zero_eq, dist_thread_endpoint_eq] at hleBA
  have ht_gt : 3 / 4 < t.val := by
    rcases le_total ((pairThread i γ).len - t.val) (t.val + (pairThread i γ).width) with hle | hle
    · rw [min_eq_left hle] at ht
      change 1 - t.val < 1 / 4 at ht; linarith
    · rw [min_eq_right hle] at hleBA
      have h1 : t.val + (pairThread i γ).width ≤ t.val := hleBA.trans (min_le_left _ _)
      linarith
  have hd1 : dist t (pairThread i γ).endpoint = 1 - t.val := by
    rw [dist_thread_endpoint_eq]; exact min_eq_left (by change 1 - t.val ≤ t.val + _; linarith)
  have hd0 : dist t (pairThread i γ).zero = 1 - t.val + (pairThread i γ).width := by
    rw [dist_thread_zero_eq]
    exact min_eq_right (by change 1 - t.val + (pairThread i γ).width ≤ t.val; linarith)
  rw [hA, hB, hAB, hd0, hd1]

/-- A thread point closest to `skPairA i` with distance `< 1 / 4` is bound to `skPairA i` over
`Sk(λ)`. -/
theorem dist_pairThread_base_of_lt_quarter_left {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    (ht : dist (inclPairThread hlam i γ t) (skPairA hlam i) < 1 / 4)
    (hleAB : dist (inclPairThread hlam i γ t) (skPairA hlam i) ≤
      dist (inclPairThread hlam i γ t) (skPairB hlam i))
    {z : SkOmega1} (hz : z ∈ skSub lam) :
    dist (inclPairThread hlam i γ t) z =
      dist (inclPairThread hlam i γ t) (skPairA hlam i) + dist (skPairA hlam i) z := by
  rw [dist_pairThread_base hlam i γ t hz,
    dist_pairThread_anchorB_of_lt_quarter hlam i γ t ht hleAB]
  exact min_eq_left (by linarith [dist_triangle (skPairA hlam i) (skPairB hlam i) z])

/-- A thread point closest to `skPairB i` with distance `< 1 / 4` is bound to `skPairB i` over
`Sk(λ)`. -/
theorem dist_pairThread_base_of_lt_quarter_right {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ : DeltaSeq) (t : (pairThread i γ).Point)
    (ht : dist (inclPairThread hlam i γ t) (skPairB hlam i) < 1 / 4)
    (hleBA : dist (inclPairThread hlam i γ t) (skPairB hlam i) ≤
      dist (inclPairThread hlam i γ t) (skPairA hlam i))
    {z : SkOmega1} (hz : z ∈ skSub lam) :
    dist (inclPairThread hlam i γ t) z =
      dist (inclPairThread hlam i γ t) (skPairB hlam i) + dist (skPairB hlam i) z := by
  rw [dist_pairThread_base hlam i γ t hz,
    dist_pairThread_anchorA_of_lt_quarter hlam i γ t ht hleBA]
  exact min_eq_right (by linarith [dist_triangle (skPairB hlam i) (skPairA hlam i) z])

/-- Distance between two bound thread points from distinct threading spaces at stage `λ + 1`. -/
theorem dist_pairThread_pairThread_ne_pair {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i₁ i₂ : skPairs lam} (hne : i₁ ≠ i₂) (γ₁ γ₂ : DeltaSeq)
    (t₁ : (pairThread i₁ γ₁).Point) (t₂ : (pairThread i₂ γ₂).Point)
    {a₁ a₂ : SkOmega1}
    (ha₁ : (a₁ = skPairA hlam i₁ ∧
        dist (inclPairThread hlam i₁ γ₁ t₁) (skPairA hlam i₁) ≤
          dist (inclPairThread hlam i₁ γ₁ t₁) (skPairB hlam i₁)) ∨
      (a₁ = skPairB hlam i₁ ∧
        dist (inclPairThread hlam i₁ γ₁ t₁) (skPairB hlam i₁) ≤
          dist (inclPairThread hlam i₁ γ₁ t₁) (skPairA hlam i₁)))
    (ha₂ : (a₂ = skPairA hlam i₂ ∧
        dist (inclPairThread hlam i₂ γ₂ t₂) (skPairA hlam i₂) ≤
          dist (inclPairThread hlam i₂ γ₂ t₂) (skPairB hlam i₂)) ∨
      (a₂ = skPairB hlam i₂ ∧
        dist (inclPairThread hlam i₂ γ₂ t₂) (skPairB hlam i₂) ≤
          dist (inclPairThread hlam i₂ γ₂ t₂) (skPairA hlam i₂)))
    (ht₁ : dist (inclPairThread hlam i₁ γ₁ t₁) a₁ < 1 / 4)
    (ht₂ : dist (inclPairThread hlam i₂ γ₂ t₂) a₂ < 1 / 4) :
    dist (inclPairThread hlam i₁ γ₁ t₁) (inclPairThread hlam i₂ γ₂ t₂) =
      dist (inclPairThread hlam i₁ γ₁ t₁) a₁ + dist a₁ a₂ +
        dist a₂ (inclPairThread hlam i₂ γ₂ t₂) := by
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  refine le_antisymm (dist_triangle4 _ a₁ a₂ _) ?_
  have hd : dist (inclPairThread hlam i₁ γ₁ t₁) (inclPairThread hlam i₂ γ₂ t₂) =
      Attachment.distPiecePiece pairAnchorMap i₁ i₂
        (ThreadingSpace.inclThread γ₁ t₁) (ThreadingSpace.inclThread γ₂ t₂) := by
    rw [inclPairThread, inclPairThread, skSuccEquiv_dist_eq hlam]
    exact Attachment.dist_inclPiece_inclPiece_ne pairAnchorMap
      (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
      (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
      (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j) hne _ _
  rw [hd]
  obtain ⟨u, v, huv⟩ := Attachment.exists_distPiecePiece_eq pairAnchorMap
    ThreadingSpace.anchorSet_nonempty ThreadingSpace.anchorSet_nonempty
    ThreadingSpace.isCompact_anchorSet ThreadingSpace.isCompact_anchorSet
    (isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) i₁)
    (isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) i₂)
    (ThreadingSpace.inclThread γ₁ t₁) (ThreadingSpace.inclThread γ₂ t₂)
  rw [huv]
  let uSk : SkOmega1 := (skSubEquiv hlam.le ⟨(pairAnchorMap i₁ u).1, (pairAnchorMap i₁ u).2⟩).1
  let vSk : SkOmega1 := (skSubEquiv hlam.le ⟨(pairAnchorMap i₂ v).1, (pairAnchorMap i₂ v).2⟩).1
  have hu_mem : uSk ∈ skSub lam :=
    (skSubEquiv hlam.le ⟨(pairAnchorMap i₁ u).1, (pairAnchorMap i₁ u).2⟩).2
  have hv_mem : vSk ∈ skSub lam :=
    (skSubEquiv hlam.le ⟨(pairAnchorMap i₂ v).1, (pairAnchorMap i₂ v).2⟩).2
  have hu_val : uSk.1 = (pairAnchorMap i₁ u).1 :=
    skSubEquiv_val hlam.le ⟨(pairAnchorMap i₁ u).1, (pairAnchorMap i₁ u).2⟩
  have hv_val : vSk.1 = (pairAnchorMap i₂ v).1 :=
    skSubEquiv_val hlam.le ⟨(pairAnchorMap i₂ v).1, (pairAnchorMap i₂ v).2⟩
  have hd1 : dist (ThreadingSpace.inclThread γ₁ t₁) u.1 =
      dist (inclPairThread hlam i₁ γ₁ t₁) uSk := by
    rcases u.2 with huA | huB
    · have hu_eq : u = ⟨ThreadingSpace.anchorA, Or.inl rfl⟩ := Subtype.ext huA
      have hu_sk : uSk = skPairA hlam i₁ := by
        apply Subtype.ext
        rw [hu_val, skPairA_val, hu_eq, pairAnchorMap_anchorA]
      rw [hu_sk, huA, ← inclPairThread_zero hlam i₁ γ₁,
        (isometry_inclPairThread hlam i₁ γ₁).dist_eq,
        ← ThreadingSpace.inclThread_zero γ₁, (ThreadingSpace.isometry_inclThread γ₁).dist_eq]
    · have hu_eq : u = ⟨ThreadingSpace.anchorB, Or.inr rfl⟩ := Subtype.ext huB
      have hu_sk : uSk = skPairB hlam i₁ := by
        apply Subtype.ext
        rw [hu_val, skPairB_val, hu_eq, pairAnchorMap_anchorB]
      rw [hu_sk, huB, ← inclPairThread_endpoint hlam i₁ γ₁,
        (isometry_inclPairThread hlam i₁ γ₁).dist_eq,
        ← ThreadingSpace.inclThread_endpoint γ₁, (ThreadingSpace.isometry_inclThread γ₁).dist_eq]
  have hd2 : dist v.1 (ThreadingSpace.inclThread γ₂ t₂) =
      dist vSk (inclPairThread hlam i₂ γ₂ t₂) := by
    rcases v.2 with hvA | hvB
    · have hv_eq : v = ⟨ThreadingSpace.anchorA, Or.inl rfl⟩ := Subtype.ext hvA
      have hv_sk : vSk = skPairA hlam i₂ := by
        apply Subtype.ext
        rw [hv_val, skPairA_val, hv_eq, pairAnchorMap_anchorA]
      rw [hv_sk, hvA, ← inclPairThread_zero hlam i₂ γ₂,
        (isometry_inclPairThread hlam i₂ γ₂).dist_eq,
        ← ThreadingSpace.inclThread_zero γ₂, (ThreadingSpace.isometry_inclThread γ₂).dist_eq]
    · have hv_eq : v = ⟨ThreadingSpace.anchorB, Or.inr rfl⟩ := Subtype.ext hvB
      have hv_sk : vSk = skPairB hlam i₂ := by
        apply Subtype.ext
        rw [hv_val, skPairB_val, hv_eq, pairAnchorMap_anchorB]
      rw [hv_sk, hvB, ← inclPairThread_endpoint hlam i₂ γ₂,
        (isometry_inclPairThread hlam i₂ γ₂).dist_eq,
        ← ThreadingSpace.inclThread_endpoint γ₂, (ThreadingSpace.isometry_inclThread γ₂).dist_eq]
  have hduv : dist (pairAnchorMap i₁ u) (pairAnchorMap i₂ v) = dist uSk vSk := by
    rw [dist_eq_skeinDist hlam.le hu_mem hv_mem, hu_val, hv_val]
    rfl
  rw [hd1, hd2, hduv]
  have h1 : dist (inclPairThread hlam i₁ γ₁ t₁) uSk =
      dist (inclPairThread hlam i₁ γ₁ t₁) a₁ + dist a₁ uSk := by
    rcases ha₁ with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
    · exact dist_pairThread_base_of_lt_quarter_left hlam i₁ γ₁ t₁ ht₁ hle hu_mem
    · exact dist_pairThread_base_of_lt_quarter_right hlam i₁ γ₁ t₁ ht₁ hle hu_mem
  have h2 : dist vSk (inclPairThread hlam i₂ γ₂ t₂) =
      dist (inclPairThread hlam i₂ γ₂ t₂) a₂ + dist a₂ vSk := by
    rw [dist_comm]
    rcases ha₂ with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
    · exact dist_pairThread_base_of_lt_quarter_left hlam i₂ γ₂ t₂ ht₂ hle hv_mem
    · exact dist_pairThread_base_of_lt_quarter_right hlam i₂ γ₂ t₂ ht₂ hle hv_mem
  rw [h1, h2]
  have htri : dist a₁ a₂ ≤ dist a₁ uSk + dist uSk vSk + dist vSk a₂ := dist_triangle4 a₁ uSk vSk a₂
  rw [dist_comm vSk a₂] at htri
  rw [dist_comm a₂ (inclPairThread hlam i₂ γ₂ t₂)]
  linarith

/-- Distance between two points in the same threading space at stage `λ + 1` bound to opposite
anchors (each strictly closest to its anchor and within distance `< 1 / 8`). -/
theorem dist_pairThread_pairThread_same_pair {lam : Ordinal.{0}} (hlam : lam < omega1)
    (i : skPairs lam) (γ₁ γ₂ : DeltaSeq)
    (t₁ : (pairThread i γ₁).Point) (t₂ : (pairThread i γ₂).Point)
    (ht₁ : dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) < 1 / 8)
    (hle₁ : dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) ≤
      dist (inclPairThread hlam i γ₁ t₁) (skPairB hlam i))
    (ht₂ : dist (inclPairThread hlam i γ₂ t₂) (skPairB hlam i) < 1 / 8)
    (hle₂ : dist (inclPairThread hlam i γ₂ t₂) (skPairB hlam i) ≤
      dist (inclPairThread hlam i γ₂ t₂) (skPairA hlam i)) :
    dist (inclPairThread hlam i γ₁ t₁) (inclPairThread hlam i γ₂ t₂) =
      dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) +
        dist (skPairA hlam i) (skPairB hlam i) +
        dist (skPairB hlam i) (inclPairThread hlam i γ₂ t₂) := by
  let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
  have hd_same : dist (inclPairThread hlam i γ₁ t₁) (inclPairThread hlam i γ₂ t₂) =
      dist (ThreadingSpace.inclThread γ₁ t₁) (ThreadingSpace.inclThread γ₂ t₂) := by
    rw [inclPairThread, inclPairThread, skSuccEquiv_dist_eq hlam]
    exact Attachment.dist_inclPiece_inclPiece_eq pairAnchorMap
      (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
      (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
      (fun j ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j) _ _
  have h1A : dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) =
      dist t₁ (pairThread i γ₁).zero := by
    rw [← inclPairThread_zero hlam i γ₁, (isometry_inclPairThread hlam i γ₁).dist_eq]
  have h1B : dist (inclPairThread hlam i γ₁ t₁) (skPairB hlam i) =
      dist t₁ (pairThread i γ₁).endpoint := by
    rw [← inclPairThread_endpoint hlam i γ₁, (isometry_inclPairThread hlam i γ₁).dist_eq]
  have h2A : dist (inclPairThread hlam i γ₂ t₂) (skPairA hlam i) =
      dist t₂ (pairThread i γ₂).zero := by
    rw [← inclPairThread_zero hlam i γ₂, (isometry_inclPairThread hlam i γ₂).dist_eq]
  have h2B : dist (skPairB hlam i) (inclPairThread hlam i γ₂ t₂) =
      dist t₂ (pairThread i γ₂).endpoint := by
    rw [dist_comm, ← inclPairThread_endpoint hlam i γ₂,
      (isometry_inclPairThread hlam i γ₂).dist_eq]
  have hAB : dist (skPairA hlam i) (skPairB hlam i) = (pairThread i γ₁).width :=
    skPair_dist_eq hlam i
  have ha_le : (pairThread i γ₁).width ≤ 1 / 2 := i.2.2.2.2
  have ha_pos : 0 < (pairThread i γ₁).width := i.2.2.2.1
  by_cases hγ : γ₁ = γ₂
  · subst hγ
    rw [hd_same, (ThreadingSpace.isometry_inclThread γ₁).dist_eq, h1A, h2B, hAB]
    have ht₁' : dist t₁ (pairThread i γ₁).zero < 1 / 8 := h1A ▸ ht₁
    have hle₁' : dist t₁ (pairThread i γ₁).zero ≤ dist t₁ (pairThread i γ₁).endpoint := by
      rwa [← h1A, ← h1B]
    have ht₂' : dist t₂ (pairThread i γ₁).endpoint < 1 / 8 := by
      rw [← h2B, dist_comm]; exact ht₂
    have hle₂' : dist t₂ (pairThread i γ₁).endpoint ≤ dist t₂ (pairThread i γ₁).zero := by
      rwa [← h2A, ← h2B, dist_comm]
    have ht1_lt : t₁.val < 1 / 8 := by
      rw [dist_thread_zero_eq] at ht₁'
      rw [dist_thread_zero_eq, dist_thread_endpoint_eq] at hle₁'
      rcases le_total t₁.val ((pairThread i γ₁).len - t₁.val + (pairThread i γ₁).width) with h | h
      · rwa [min_eq_left h] at ht₁'
      · rw [min_eq_right h] at hle₁'
        have h' : (pairThread i γ₁).len - t₁.val + (pairThread i γ₁).width ≤
            (pairThread i γ₁).len - t₁.val := hle₁'.trans (min_le_left _ _)
        linarith
    have ht2_gt : 7 / 8 < t₂.val := by
      rw [dist_thread_endpoint_eq] at ht₂'
      rw [dist_thread_endpoint_eq, dist_thread_zero_eq] at hle₂'
      rcases le_total ((pairThread i γ₁).len - t₂.val) (t₂.val + (pairThread i γ₁).width) with
        h | h
      · rw [min_eq_left h] at ht₂'; change 1 - t₂.val < 1 / 8 at ht₂'; linarith
      · rw [min_eq_right h] at hle₂'
        have h' : t₂.val + (pairThread i γ₁).width ≤ t₂.val := hle₂'.trans (min_le_left _ _)
        linarith
    have hd0 : dist t₁ (pairThread i γ₁).zero = t₁.val := by
      rw [dist_thread_zero_eq]
      exact min_eq_left (by change t₁.val ≤ 1 - t₁.val + _; linarith)
    have hd1 : dist t₂ (pairThread i γ₁).endpoint = 1 - t₂.val := by
      rw [dist_thread_endpoint_eq]
      exact min_eq_left (by change 1 - t₂.val ≤ t₂.val + _; linarith)
    rw [hd0, hd1]
    change threadDist 1 (pairThread i γ₁).width t₁.val t₂.val = _
    rw [threadDist_def, abs_of_neg (by linarith : t₁.val - t₂.val < 0)]
    have hmin1 : min (t₁.val + (1 - t₂.val) + (pairThread i γ₁).width)
        (t₂.val + (1 - t₁.val) + (pairThread i γ₁).width) =
        t₁.val + (1 - t₂.val) + (pairThread i γ₁).width :=
      min_eq_left (by linarith)
    rw [hmin1, min_eq_right (by linarith)]
    ring
  · rw [hd_same, ThreadingSpace.dist_inclThread_ne hγ]
    have h1_aA : dist (ThreadingSpace.inclThread γ₁ t₁) ThreadingSpace.anchorA =
        dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) := by
      rw [← inclPairThread_zero hlam i γ₁, (isometry_inclPairThread hlam i γ₁).dist_eq,
        ← ThreadingSpace.inclThread_zero γ₁, (ThreadingSpace.isometry_inclThread γ₁).dist_eq]
    have h1_aB : dist (ThreadingSpace.inclThread γ₁ t₁) ThreadingSpace.anchorB =
        dist (inclPairThread hlam i γ₁ t₁) (skPairB hlam i) := by
      rw [← inclPairThread_endpoint hlam i γ₁, (isometry_inclPairThread hlam i γ₁).dist_eq,
        ← ThreadingSpace.inclThread_endpoint γ₁, (ThreadingSpace.isometry_inclThread γ₁).dist_eq]
    have h2_aA : dist ThreadingSpace.anchorA (ThreadingSpace.inclThread γ₂ t₂) =
        dist (skPairA hlam i) (inclPairThread hlam i γ₂ t₂) := by
      rw [dist_comm, dist_comm (skPairA hlam i), ← inclPairThread_zero hlam i γ₂,
        (isometry_inclPairThread hlam i γ₂).dist_eq,
        ← ThreadingSpace.inclThread_zero γ₂, (ThreadingSpace.isometry_inclThread γ₂).dist_eq]
    have h2_aB : dist ThreadingSpace.anchorB (ThreadingSpace.inclThread γ₂ t₂) =
        dist (skPairB hlam i) (inclPairThread hlam i γ₂ t₂) := by
      rw [dist_comm, dist_comm (skPairB hlam i), ← inclPairThread_endpoint hlam i γ₂,
        (isometry_inclPairThread hlam i γ₂).dist_eq,
        ← ThreadingSpace.inclThread_endpoint γ₂, (ThreadingSpace.isometry_inclThread γ₂).dist_eq]
    rw [h1_aA, h1_aB, h2_aA, h2_aB,
      dist_pairThread_anchorB_of_lt_quarter hlam i γ₁ t₁ (ht₁.trans (by norm_num)) hle₁,
      dist_comm (skPairA hlam i) (inclPairThread hlam i γ₂ t₂),
      dist_pairThread_anchorA_of_lt_quarter hlam i γ₂ t₂ (ht₂.trans (by norm_num)) hle₂,
      dist_comm (skPairB hlam i) (skPairA hlam i),
      dist_comm (inclPairThread hlam i γ₂ t₂) (skPairB hlam i)]
    have heq : dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) +
        (dist (skPairB hlam i) (inclPairThread hlam i γ₂ t₂) +
          dist (skPairA hlam i) (skPairB hlam i)) =
        dist (inclPairThread hlam i γ₁ t₁) (skPairA hlam i) +
          dist (skPairA hlam i) (skPairB hlam i) +
          dist (skPairB hlam i) (inclPairThread hlam i γ₂ t₂) := by ring
    rw [heq, min_self]

/-- Distance from a thread interior point `x ∈ pairThreadInterior hlam i γ` to any point
`z ∈ Sk(λ + 1) \ pairThreadInterior hlam i γ` is at least `min (dist x A) (dist x B)`. -/
theorem min_dist_pairAnchors_le_of_not_mem_pairThreadInterior
    {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i : skPairs lam} {γ : DeltaSeq} {t : (pairThread i γ).Point}
    {z : SkOmega1} (hz_sub : z ∈ skSub (Order.succ lam))
    (hz_not : z ∉ pairThreadInterior hlam i γ) :
    min (dist (inclPairThread hlam i γ t) (skPairA hlam i))
        (dist (inclPairThread hlam i γ t) (skPairB hlam i)) ≤
      dist (inclPairThread hlam i γ t) z := by
  by_cases hz_lam : z ∈ skSub lam
  · rw [← infDist_skSub_pairThread hlam i γ t]
    exact Metric.infDist_le_dist_of_mem hz_lam
  · have hz_gen : z ∈ skGen (Order.succ lam) := by
      refine ⟨hz_sub, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro α hα
      exact hz_lam (skSub_mono (Order.le_of_lt_succ α.2) hα)
    obtain ⟨j, η, hj⟩ := exists_pairThread_of_mem_skGen hlam hz_gen
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_pairThreadInterior_iff hlam j η).mp hj
    let _ := subsetMetricSpace (isSubsetMetric_skeinSet lam)
    by_cases hij : i = j
    · subst hij
      have hγ : γ ≠ η := fun h ↦ by
        subst h
        exact hz_not ((mem_pairThreadInterior_iff hlam i γ).mpr ⟨s, hs0, hs1, rfl⟩)
      have hd_same : dist (inclPairThread hlam i γ t) (inclPairThread hlam i η s) =
          dist (ThreadingSpace.inclThread γ t) (ThreadingSpace.inclThread η s) := by
        rw [inclPairThread, inclPairThread, skSuccEquiv_dist_eq hlam]
        exact Attachment.dist_inclPiece_inclPiece_eq pairAnchorMap
          (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
          (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
          (fun k ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) k) _ _
      rw [hd_same, ThreadingSpace.dist_inclThread_ne hγ]
      have hA : dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorA =
          dist (inclPairThread hlam i γ t) (skPairA hlam i) := by
        rw [← inclPairThread_zero hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
          ← ThreadingSpace.inclThread_zero γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
      have hB : dist (ThreadingSpace.inclThread γ t) ThreadingSpace.anchorB =
          dist (inclPairThread hlam i γ t) (skPairB hlam i) := by
        rw [← inclPairThread_endpoint hlam i γ, (isometry_inclPairThread hlam i γ).dist_eq,
          ← ThreadingSpace.inclThread_endpoint γ, (ThreadingSpace.isometry_inclThread γ).dist_eq]
      rw [hA, hB]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg))
        ((min_le_right _ _).trans (le_add_of_nonneg_right dist_nonneg))
    · have hd : dist (inclPairThread hlam i γ t) (inclPairThread hlam j η s) =
          Attachment.distPiecePiece pairAnchorMap i j
            (ThreadingSpace.inclThread γ t) (ThreadingSpace.inclThread η s) := by
        rw [inclPairThread, inclPairThread, skSuccEquiv_dist_eq hlam]
        exact Attachment.dist_inclPiece_inclPiece_ne pairAnchorMap
          (fun _ ↦ ThreadingSpace.anchorSet_nonempty)
          (fun _ ↦ ThreadingSpace.isCompact_anchorSet)
          (fun k ↦ isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) k) hij _ _
      rw [hd]
      obtain ⟨u, v, huv⟩ := Attachment.exists_distPiecePiece_eq pairAnchorMap
        ThreadingSpace.anchorSet_nonempty ThreadingSpace.anchorSet_nonempty
        ThreadingSpace.isCompact_anchorSet ThreadingSpace.isCompact_anchorSet
        (isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) i)
        (isometry_pairAnchorMap (isSubsetMetric_skeinSet lam) j)
        (ThreadingSpace.inclThread γ t) (ThreadingSpace.inclThread η s)
      rw [huv]
      have hmin_le : min (dist (inclPairThread hlam i γ t) (skPairA hlam i))
          (dist (inclPairThread hlam i γ t) (skPairB hlam i)) ≤
          dist (ThreadingSpace.inclThread γ t) u.1 := by
        rcases u.2 with huA | huB
        · rw [huA, ← ThreadingSpace.inclThread_zero γ,
            (ThreadingSpace.isometry_inclThread γ).dist_eq,
            ← (isometry_inclPairThread hlam i γ).dist_eq, inclPairThread_zero]
          exact min_le_left _ _
        · rw [huB, ← ThreadingSpace.inclThread_endpoint γ,
            (ThreadingSpace.isometry_inclThread γ).dist_eq,
            ← (isometry_inclPairThread hlam i γ).dist_eq, inclPairThread_endpoint]
          exact min_le_right _ _
      linarith [dist_nonneg (x := pairAnchorMap i u) (y := pairAnchorMap j v),
        dist_nonneg (x := v.1) (y := ThreadingSpace.inclThread η s)]

/-! ### Oriented Threads `T_γ(p, q)` for Arbitrary Pairs `p, q ∈ Sk(ω₁)` -/

private theorem max_skOrd_lt_omega1 (p q : SkOmega1) : max (skOrd p) (skOrd q) < omega1 :=
  max_lt (skOrd_lt_omega1 p) (skOrd_lt_omega1 q)

private theorem pair_mem_skPairs_of_rel {p q : SkOmega1}
    (hpq_pos : 0 < dist p q) (hpq_le : dist p q ≤ 1 / 2)
    (hrel : WellOrderingRel p.1 q.1) :
    ((⟨p.1, skSub_mono (le_max_left _ _) (mem_skSub_skOrd p)⟩,
      ⟨q.1, skSub_mono (le_max_right _ _) (mem_skSub_skOrd q)⟩) :
      skeinSet (max (skOrd p) (skOrd q)) × skeinSet (max (skOrd p) (skOrd q))) ∈
      skPairs (max (skOrd p) (skOrd q)) := by
  let lam := max (skOrd p) (skOrd q)
  have hlam : lam < omega1 := max_skOrd_lt_omega1 p q
  have hp : p ∈ skSub lam := skSub_mono (le_max_left _ _) (mem_skSub_skOrd p)
  have hq : q ∈ skSub lam := skSub_mono (le_max_right _ _) (mem_skSub_skOrd q)
  have hnot_prev : p.1 ∉ (⋃ α : Set.Iio lam, skeinSet α.1) ∨
      q.1 ∉ (⋃ α : Set.Iio lam, skeinSet α.1) := by
    rcases le_total (skOrd p) (skOrd q) with h | h
    · right
      have hlam_eq : lam = skOrd q := max_eq_right h
      intro hmem
      obtain ⟨⟨α, hα⟩, hqα⟩ := mem_iUnion.mp hmem
      exact not_lt_of_ge (skOrd_le_iff.mpr hqα) (hlam_eq ▸ hα)
    · left
      have hlam_eq : lam = skOrd p := max_eq_left h
      intro hmem
      obtain ⟨⟨α, hα⟩, hpα⟩ := mem_iUnion.mp hmem
      exact not_lt_of_ge (skOrd_le_iff.mpr hpα) (hlam_eq ▸ hα)
  have hd : skeinDist lam p.1 q.1 = dist p q := (dist_eq_skeinDist hlam.le hp hq).symm
  exact ⟨hnot_prev, hrel, hd ▸ hpq_pos, hd ▸ hpq_le⟩

private structure OrientedThreadBundle (p q : SkOmega1) (γ : DeltaSeq) where
  thread : RThread
  incl : thread.Point → SkOmega1
  len_eq : thread.len = 1
  width_eq : thread.width = dist p q
  isometry : Isometry incl
  incl_zero : incl thread.zero = p
  incl_endpoint : incl thread.endpoint = q
  smallGaps : HasSmallGaps thread γ.toFun
  gapLength_lt : ∀ r, γ.toFun 0 < r → ∀ u v, thread.IsGap u v → dist u v < r
  volume_gt : ENNReal.ofReal (1 / 2) < volume thread.carrier
  interior_empty : interior thread.carrier = ∅

private noncomputable def orientedThreadBundle (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) : OrientedThreadBundle p q γ := by
  classical
  by_cases hrel : WellOrderingRel p.1 q.1
  · let lam := max (skOrd p) (skOrd q)
    have hlam : lam < omega1 := max_skOrd_lt_omega1 p q
    have hp : p ∈ skSub lam := skSub_mono (le_max_left _ _) (mem_skSub_skOrd p)
    have hq : q ∈ skSub lam := skSub_mono (le_max_right _ _) (mem_skSub_skOrd q)
    let i : skPairs lam := ⟨(⟨p.1, hp⟩, ⟨q.1, hq⟩), pair_mem_skPairs_of_rel hpq_pos hpq_le hrel⟩
    have hA : skPairA hlam i = p := Subtype.ext (skPairA_val hlam i)
    have hB : skPairB hlam i = q := Subtype.ext (skPairB_val hlam i)
    refine
      { thread := pairThread i γ
        incl := inclPairThread hlam i γ
        len_eq := rfl
        width_eq := by
          change skeinDist lam i.1.1.1 i.1.2.1 = dist p q
          rw [← skPair_dist_eq hlam i, hA, hB]
        isometry := isometry_inclPairThread hlam i γ
        incl_zero := (inclPairThread_zero hlam i γ).trans hA
        incl_endpoint := (inclPairThread_endpoint hlam i γ).trans hB
        smallGaps := hasSmallGaps_fatThread γ _ _ _
        gapLength_lt := fun _ hr _ _ hg ↦ gapLength_lt_of_fatThread hr hg
        volume_gt := one_half_lt_volume_fatThreadSet γ
        interior_empty := interior_fatThreadSet_eq_empty γ }
  · have hne : p.1 ≠ q.1 := fun h ↦ dist_pos.mp hpq_pos (Subtype.ext h)
    have hrel' : WellOrderingRel q.1 p.1 := by
      rcases trichotomous_of WellOrderingRel p.1 q.1 with h | h | h
      · exact absurd h hrel
      · exact absurd h hne
      · exact h
    have hqp_pos : 0 < dist q p := by rwa [dist_comm]
    have hqp_le : dist q p ≤ 1 / 2 := by rwa [dist_comm]
    let lam := max (skOrd q) (skOrd p)
    have hlam : lam < omega1 := max_skOrd_lt_omega1 q p
    have hq : q ∈ skSub lam := skSub_mono (le_max_left _ _) (mem_skSub_skOrd q)
    have hp : p ∈ skSub lam := skSub_mono (le_max_right _ _) (mem_skSub_skOrd p)
    let i : skPairs lam := ⟨(⟨q.1, hq⟩, ⟨p.1, hp⟩), pair_mem_skPairs_of_rel hqp_pos hqp_le hrel'⟩
    have hA : skPairA hlam i = q := Subtype.ext (skPairA_val hlam i)
    have hB : skPairB hlam i = p := Subtype.ext (skPairB_val hlam i)
    let T := pairThread i γ
    refine
      { thread := T.reverse
        incl := fun t ↦ inclPairThread hlam i γ (T.reverseIso t)
        len_eq := rfl
        width_eq := by
          rw [RThread.reverse_width]
          change skeinDist lam i.1.1.1 i.1.2.1 = dist p q
          rw [← skPair_dist_eq hlam i, hA, hB, dist_comm]
        isometry := (isometry_inclPairThread hlam i γ).comp T.reverseIso.isometry
        incl_zero := by
          rw [RThread.reverseIso_zero, inclPairThread_endpoint hlam i γ, hB]
        incl_endpoint := by
          rw [RThread.reverseIso_endpoint, inclPairThread_zero hlam i γ, hA]
        smallGaps := hasSmallGaps_reverse (hasSmallGaps_fatThread γ _ _ _)
        gapLength_lt := fun _ hr u v hg ↦ by
          have hrev := (T.isGap_reverse_iff u v).mp hg
          have hd := gapLength_lt_of_fatThread hr hrev
          rwa [dist_comm, T.reverseIso.dist_eq] at hd
        volume_gt := by
          rw [RThread.volume_reverse]; exact one_half_lt_volume_fatThreadSet γ
        interior_empty := RThread.interior_reverse (interior_fatThreadSet_eq_empty γ) }

/-- The oriented fat Cantor thread `T_γ(p, q)` from `p` to `q` for any `p, q ∈ Sk(ω₁)` with
`0 < dist p q ≤ 1 / 2`. -/
noncomputable def skeinThread (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) : RThread :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).thread

/-- Isometric embedding of the oriented thread `T_γ(p, q)` into `Sk(ω₁)` sending `0 ↦ p` and
`1 ↦ q`. -/
noncomputable def inclSkeinThread (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    (skeinThread p q hpq_pos hpq_le γ).Point → SkOmega1 :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).incl

@[simp]
theorem skeinThread_len (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    (skeinThread p q hpq_pos hpq_le γ).len = 1 :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).len_eq

@[simp]
theorem skeinThread_width (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    (skeinThread p q hpq_pos hpq_le γ).width = dist p q :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).width_eq

theorem isometry_inclSkeinThread (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    Isometry (inclSkeinThread p q hpq_pos hpq_le γ) :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).isometry

theorem inclSkeinThread_zero (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    inclSkeinThread p q hpq_pos hpq_le γ (skeinThread p q hpq_pos hpq_le γ).zero = p :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).incl_zero

theorem inclSkeinThread_endpoint (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    inclSkeinThread p q hpq_pos hpq_le γ (skeinThread p q hpq_pos hpq_le γ).endpoint = q :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).incl_endpoint

theorem hasSmallGaps_skeinThread (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    HasSmallGaps (skeinThread p q hpq_pos hpq_le γ) γ.toFun :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).smallGaps

theorem gapLength_lt_of_skeinThread {p q : SkOmega1} {hpq_pos : 0 < dist p q}
    {hpq_le : dist p q ≤ 1 / 2} {γ : DeltaSeq} {r : ℝ} (hr : γ.toFun 0 < r)
    {u v : (skeinThread p q hpq_pos hpq_le γ).Point}
    (hgap : (skeinThread p q hpq_pos hpq_le γ).IsGap u v) :
    dist u v < r :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).gapLength_lt r hr u v hgap

theorem one_half_lt_volume_skeinThread (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    ENNReal.ofReal (1 / 2) < volume (skeinThread p q hpq_pos hpq_le γ).carrier :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).volume_gt

theorem interior_skeinThread_eq_empty (p q : SkOmega1) (hpq_pos : 0 < dist p q)
    (hpq_le : dist p q ≤ 1 / 2) (γ : DeltaSeq) :
    interior (skeinThread p q hpq_pos hpq_le γ).carrier = ∅ :=
  (orientedThreadBundle p q hpq_pos hpq_le γ).interior_empty

end Papers.arxiv_2206_10279
