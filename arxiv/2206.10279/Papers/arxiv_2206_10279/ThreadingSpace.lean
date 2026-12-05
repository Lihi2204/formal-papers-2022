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

public import Papers.arxiv_2206_10279.Attachment
public import Papers.arxiv_2206_10279.Threads.FatCantor

import Mathlib.Analysis.Real.Cardinality

/-!
# Threading Spaces and Maximal Extended Intervals

This module formalizes the threading spaces $\mathrm{Th}(A, B)$ and the maximal extended interval
modification results from Section 3 (together with the two-anchor bridge variant used in Section 4)
of Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz
retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`):

1. **Two-point anchor space** (`AnchorPair`): the two-point metric space $\{A, B\}$ at distance
   $a > 0$, with its complete metric space structure.
2. **Threading space** (`ThreadingSpace`): the metric attachment of `AnchorPair a ha` with the
   family $\{T_\gamma(1, a)\}_{\gamma \in \Delta}$ of fat Cantor threads along their endpoints,
   including completeness, isometric thread embeddings, pairwise intersections, cross-thread
   distance formula, openness of thread interiors, exact anchor distances, the bound point
   characterization, and continuum cardinality.
3. **Maximal extended intervals and Lipschitz modification** (`IsMaximalExtendedInterval`,
   `replaceMaximal`, `lipschitzWith_replaceMaximal`, `IsMaximalInnerInterval`, `bridgeInner`,
   `lipschitzWith_bridgeInner`, `lipschitzWith_bridgeMaximal`): existence of maximal extended and
   inner intervals, the non-expansive replacement proposition
   with a counterexample to literal equality of Lipschitz constants, and the two-anchor
   gap-bridging lemma.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `AnchorPair`, `AnchorPair.instMetricSpace`, `AnchorPair.instCompleteSpace`,
  `AnchorPair.dist_anchorA_anchorB`.
- `ThreadingSpace`, `ThreadingSpace.instMetricSpace`, `ThreadingSpace.instCompleteSpace`,
  `ThreadingSpace.anchorA`, `ThreadingSpace.anchorB`, `ThreadingSpace.anchorSet`,
  `ThreadingSpace.inclThread`, `ThreadingSpace.isometry_inclThread`,
  `ThreadingSpace.range_inclThread_inter`, `ThreadingSpace.dist_inclThread_ne`,
  `ThreadingSpace.isOpen_threadInterior`, `ThreadingSpace.exists_mem_inclThread`,
  `ThreadingSpace.min_dist_anchors_le_one_half`, `ThreadingSpace.isBoundTo_anchorA_iff`,
  `ThreadingSpace.isBoundTo_anchorB_iff`, `ThreadingSpace.card_eq_continuum`.
- `IsMaximalExtendedInterval`, `exists_isMaximalExtendedInterval`, `replaceMaximal`,
  `lipschitzWith_replaceMaximal`, `exists_replaceMaximal_strict_lt_lip`,
  `IsMaximalInnerInterval`, `exists_isMaximalInnerInterval`, `replaceInner`,
  `abs_bound_replaceInner`, `lipschitzWith_replaceInner`, `bridgeInner`,
  `abs_bound_bridgeInner`, `lipschitzWith_bridgeInner`, `lipschitzWith_bridgeMaximal`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 3 (lines 732–740, threading space $\mathrm{Th}(A, B)$): `AnchorPair`, `ThreadingSpace`,
    `ThreadingSpace.inclThread`, `ThreadingSpace.range_inclThread_inter`,
    `ThreadingSpace.dist_inclThread_ne`, `ThreadingSpace.isOpen_threadInterior`,
    `ThreadingSpace.exists_mem_inclThread`, `ThreadingSpace.card_eq_continuum`.
  - Section 3 (line 809, bound points in $\mathrm{Th}(A, B)$):
    `ThreadingSpace.isBoundTo_anchorA_iff`, `ThreadingSpace.isBoundTo_anchorB_iff`.
  - Section 3 (`\label{maximalwithentryeqexit}`, lines 813–855):
    `IsMaximalExtendedInterval`, `exists_isMaximalExtendedInterval`, `replaceMaximal`,
    `lipschitzWith_replaceMaximal`, `exists_replaceMaximal_strict_lt_lip`.
  - Section 4 (lines 1260–1270 and 1320–1329, two-anchor gap bridge):
    `IsMaximalInnerInterval`, `exists_isMaximalInnerInterval`, `replaceInner`,
    `lipschitzWith_replaceInner`, `bridgeInner`, `abs_bound_bridgeInner`,
    `lipschitzWith_bridgeInner`, `lipschitzWith_bridgeMaximal`.

## Formalization Notes

- Statement discrepancy in `\label{maximalwithentryeqexit}` (Section 3, line 825 of
  `arXiv:2206.10279`): the proposition statement writes $\|\widehat{F}\|_\mathrm{Lip} =
  \|F\|_\mathrm{Lip}$, whereas the paper's own proof (line 854) establishes the inequality
  $\|\widehat{F}\|_\mathrm{Lip} \le \|F\|_\mathrm{Lip}$. Equality can fail strictly when
  collapsing $I$ to $s$ removes the maximal slope of $F$, for instance when $I = T$ collapses a
  non-constant $1$-Lipschitz map to a constant $0$-Lipschitz map
  (`exists_replaceMaximal_strict_lt_lip`). The sharp bound `LipschitzWith K (replaceMaximal F I s)`
  is proved in `lipschitzWith_replaceMaximal`.
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open Filter MeasureTheory Metric Set
open scoped Cardinal NNReal Topology

/-! ### Two-Point Anchor Space -/

/-- Two-point metric space `{A, B}` with distance `a > 0` between its two anchors. -/
inductive AnchorPair (a : ℝ) (ha : 0 < a) : Type where
  /-- The first anchor point `A`. -/
  | anchorA : AnchorPair a ha
  /-- The second anchor point `B`. -/
  | anchorB : AnchorPair a ha

namespace AnchorPair

variable {a : ℝ} {ha : 0 < a}

/-- Decidable equality on `AnchorPair a ha`. -/
instance instDecidableEq : DecidableEq (AnchorPair a ha)
  | .anchorA, .anchorA => isTrue rfl
  | .anchorA, .anchorB => isFalse fun h ↦ by cases h
  | .anchorB, .anchorA => isFalse fun h ↦ by cases h
  | .anchorB, .anchorB => isTrue rfl

/-- The two anchors `anchorA` and `anchorB` are distinct. -/
theorem anchorA_ne_anchorB : (AnchorPair.anchorA : AnchorPair a ha) ≠ AnchorPair.anchorB :=
  fun h ↦ by cases h

/-- The two-point metric on `AnchorPair a ha`, placing `anchorA` and `anchorB` at distance `a`. -/
instance instMetricSpace : MetricSpace (AnchorPair a ha) where
  dist x y := if x = y then 0 else a
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, Ne.symm]
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp [ha.le]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have h' : a = 0 := by simpa only [hne, ↓reduceIte] using h
    exact ha.ne' h'

/-- Unfolding lemma for `dist` on `AnchorPair a ha`. -/
theorem dist_eq (x y : AnchorPair a ha) : dist x y = if x = y then 0 else a := rfl

/-- The distance between `anchorA` and `anchorB` equals `a`. -/
@[simp, grind =]
theorem dist_anchorA_anchorB :
    dist (AnchorPair.anchorA : AnchorPair a ha) AnchorPair.anchorB = a := by
  simp [dist_eq, anchorA_ne_anchorB]

/-- The distance between `anchorB` and `anchorA` equals `a`. -/
@[simp, grind =]
theorem dist_anchorB_anchorA :
    dist (AnchorPair.anchorB : AnchorPair a ha) AnchorPair.anchorA = a := by
  rw [dist_comm, dist_anchorA_anchorB]

/-- `AnchorPair a ha` is finite (has cardinality `2`). -/
instance instFintype : Fintype (AnchorPair a ha) where
  elems := {.anchorA, .anchorB}
  complete x := by cases x <;> simp

/-- Every two-point anchor space is complete. -/
instance instCompleteSpace : CompleteSpace (AnchorPair a ha) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu a ha
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  have hlt := hN n hn N le_rfl
  rw [dist_eq, ite_eq_right hne] at hlt
  exact lt_irrefl a hlt

end AnchorPair

/-! ### Threading Space `Th(A, B)` -/

section ThreadingSetup

/-- The endpoint attaching map sending `0_γ ↦ anchorA` and `1_γ ↦ anchorB`. -/
noncomputable def fatThreadAttach (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (γ : DeltaSeq) :
    ({(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint} :
      Set (fatThread γ a ha ha1).Point) → AnchorPair a ha := by
  classical
  exact fun x ↦ if x.1 = (fatThread γ a ha ha1).zero then .anchorA else .anchorB

/-- The endpoint set `{0_γ, 1_γ}` of a fat Cantor thread is nonempty. -/
theorem fatThreadAnchors_nonempty {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1} (γ : DeltaSeq) :
    ({(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint} :
      Set (fatThread γ a ha ha1).Point).Nonempty :=
  ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩

/-- The endpoint set `{0_γ, 1_γ}` of a fat Cantor thread is compact. -/
theorem fatThreadAnchors_isCompact {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1} (γ : DeltaSeq) :
    IsCompact ({(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint} :
      Set (fatThread γ a ha ha1).Point) :=
  ((Set.finite_singleton _).insert _).isCompact

/-- `fatThreadAttach` maps `0_γ` to `AnchorPair.anchorA`. -/
theorem fatThreadAttach_zero {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1} (γ : DeltaSeq) :
    fatThreadAttach a ha ha1 γ ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ = .anchorA := by
  classical
  simp [fatThreadAttach]

/-- `fatThreadAttach` maps `1_γ` to `AnchorPair.anchorB`. -/
theorem fatThreadAttach_endpoint {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1} (γ : DeltaSeq) :
    fatThreadAttach a ha ha1 γ ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ = .anchorB := by
  classical
  have hne : (fatThread γ a ha ha1).endpoint ≠ (fatThread γ a ha ha1).zero :=
    (fatThread γ a ha ha1).zero_lt_endpoint.ne'
  simp [fatThreadAttach, hne]

/-- The endpoint attaching map `fatThreadAttach a ha ha1 γ` is an isometry. -/
theorem isometry_fatThreadAttach {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1} (γ : DeltaSeq) :
    Isometry (fatThreadAttach a ha ha1 γ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hx : x.1 = (fatThread γ a ha ha1).zero ∨ x.1 = (fatThread γ a ha ha1).endpoint := x.2
  have hy : y.1 = (fatThread γ a ha ha1).zero ∨ y.1 = (fatThread γ a ha ha1).endpoint := y.2
  have h01 : dist (fatThread γ a ha ha1).zero (fatThread γ a ha ha1).endpoint = a := by
    rw [RThread.dist_zero_endpoint, fatThread_width]
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · have hx' : x = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hx0
    have hy' : y = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hy0
    subst hx'; subst hy'; simp
  · have hx' : x = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hx0
    have hy' : y = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hy1
    subst hx'; subst hy'
    rw [fatThreadAttach_zero, fatThreadAttach_endpoint, AnchorPair.dist_anchorA_anchorB,
      Subtype.dist_eq, h01]
  · have hx' : x = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hx1
    have hy' : y = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hy0
    subst hx'; subst hy'
    rw [fatThreadAttach_endpoint, fatThreadAttach_zero, AnchorPair.dist_anchorB_anchorA,
      Subtype.dist_eq, dist_comm, h01]
  · have hx' : x = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hx1
    have hy' : y = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hy1
    subst hx'; subst hy'; simp

end ThreadingSetup

/-- The threading space `Th(A, B)` of width `a` (`0 < a ≤ 1`), obtained by attaching the family
`{fatThread γ a ha ha1}_{γ : DeltaSeq}` of fat Cantor threads to `AnchorPair a ha` along their
endpoints `{0_γ, 1_γ}`. -/
@[ext]
structure ThreadingSpace (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : Type where
  /-- Underlying point in the metric space attachment. -/
  toAttachment : Attachment (AnchorPair a ha)
    (fun γ : DeltaSeq ↦ (fatThread γ a ha ha1).Point)
    (fun γ ↦ {(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint})

namespace ThreadingSpace

section MetricAndBasic

variable {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}

/-- Metric space structure on `ThreadingSpace a ha ha1`, inherited from
`Attachment.metricSpace`. -/
noncomputable instance instMetricSpace : MetricSpace (ThreadingSpace a ha ha1) where
  dist x y := Attachment.attachDist (fatThreadAttach a ha ha1) x.toAttachment y.toAttachment
  dist_self x := Attachment.attachDist_self (fatThreadAttach a ha ha1) x.toAttachment
  dist_comm x y :=
    Attachment.attachDist_comm (fatThreadAttach a ha ha1) x.toAttachment y.toAttachment
  dist_triangle x y z := Attachment.attachDist_triangle (fatThreadAttach a ha ha1)
    (fun γ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) γ)
    (fun γ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) γ)
    (fun γ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) γ)
    x.toAttachment y.toAttachment z.toAttachment
  eq_of_dist_eq_zero h := ThreadingSpace.ext <|
    Attachment.eq_of_attachDist_eq_zero (fatThreadAttach a ha ha1)
      (fun γ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) γ)
      (fun γ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) γ)
      (fun γ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) γ) h

/-- Every threading space `ThreadingSpace a ha ha1` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (ThreadingSpace a ha ha1) := by
  let _ := Attachment.metricSpace (fatThreadAttach a ha ha1)
    (fun γ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) γ)
    (fun γ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) γ)
    (fun γ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) γ)
  have hcomp : CompleteSpace (Attachment (AnchorPair a ha)
      (fun γ : DeltaSeq ↦ (fatThread γ a ha ha1).Point)
      (fun γ ↦ {(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint})) :=
    Attachment.completeSpace (fatThreadAttach a ha ha1)
      (fun γ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) γ)
      (fun γ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) γ)
      (fun γ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) γ)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toAttachment) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨x⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢; exact hx

/-- The first anchor point `A` of `ThreadingSpace a ha ha1`. -/
noncomputable def anchorA : ThreadingSpace a ha ha1 := ⟨Attachment.inclBase .anchorA⟩

/-- The second anchor point `B` of `ThreadingSpace a ha ha1`. -/
noncomputable def anchorB : ThreadingSpace a ha ha1 := ⟨Attachment.inclBase .anchorB⟩

/-- The two-point anchor set `{A, B}` inside `ThreadingSpace a ha ha1`. -/
noncomputable def anchorSet : Set (ThreadingSpace a ha ha1) := {anchorA, anchorB}

/-- The two anchors `anchorA` and `anchorB` are distinct. -/
theorem anchorA_ne_anchorB : (anchorA : ThreadingSpace a ha ha1) ≠ anchorB := fun h ↦
  AnchorPair.anchorA_ne_anchorB (Attachment.inclBase_injective (congrArg toAttachment h))

/-- The distance between the anchors `anchorA` and `anchorB` equals `a`. -/
@[simp, grind =]
theorem dist_anchorA_anchorB : dist (anchorA : ThreadingSpace a ha ha1) anchorB = a :=
  AnchorPair.dist_anchorA_anchorB (a := a) (ha := ha)

/-- The distance between `anchorB` and `anchorA` equals `a`. -/
@[simp, grind =]
theorem dist_anchorB_anchorA : dist (anchorB : ThreadingSpace a ha ha1) anchorA = a :=
  AnchorPair.dist_anchorB_anchorA (a := a) (ha := ha)

/-- The anchor set `{anchorA, anchorB}` is nonempty. -/
theorem anchorSet_nonempty : (anchorSet (a := a) (ha := ha) (ha1 := ha1)).Nonempty :=
  ⟨anchorA, Or.inl rfl⟩

/-- The anchor set `{anchorA, anchorB}` is compact. -/
theorem isCompact_anchorSet : IsCompact (anchorSet (a := a) (ha := ha) (ha1 := ha1)) :=
  ((Set.finite_singleton anchorB).insert anchorA).isCompact

/-- Canonical isometric inclusion of the thread `fatThread γ a ha ha1` into
`ThreadingSpace a ha ha1`. -/
noncomputable def inclThread (γ : DeltaSeq) (p : (fatThread γ a ha ha1).Point) :
    ThreadingSpace a ha ha1 :=
  ⟨Attachment.inclPiece (fatThreadAttach a ha ha1) γ p⟩

/-- Each thread inclusion `inclThread γ` is an isometry. -/
theorem isometry_inclThread (γ : DeltaSeq) :
    Isometry (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) :=
  Isometry.of_dist_eq fun p q ↦
    Attachment.dist_inclPiece_inclPiece_eq (fatThreadAttach a ha ha1)
      (fun η ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) η)
      (fun η ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) η)
      (fun η ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) η) p q

/-- The range of each thread inclusion `inclThread γ` is closed in `ThreadingSpace a ha ha1`. -/
theorem isClosed_range_inclThread (γ : DeltaSeq) :
    IsClosed (Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ)) :=
  (isometry_inclThread γ).isClosedEmbedding.isClosed_range

/-- Each thread inclusion sends `0_γ` to `anchorA`. -/
@[simp, grind =]
theorem inclThread_zero (γ : DeltaSeq) :
    inclThread (a := a) (ha := ha) (ha1 := ha1) γ (fatThread γ a ha ha1).zero = anchorA := by
  apply ThreadingSpace.ext
  change Attachment.inclPiece (fatThreadAttach a ha ha1) γ (fatThread γ a ha ha1).zero =
    Attachment.base .anchorA
  rw [Attachment.inclPiece_mem (fatThreadAttach a ha ha1) (Or.inl rfl), fatThreadAttach_zero]

/-- Each thread inclusion sends `1_γ` to `anchorB`. -/
@[simp, grind =]
theorem inclThread_endpoint (γ : DeltaSeq) :
    inclThread (a := a) (ha := ha) (ha1 := ha1) γ (fatThread γ a ha ha1).endpoint = anchorB := by
  apply ThreadingSpace.ext
  change Attachment.inclPiece (fatThreadAttach a ha ha1) γ (fatThread γ a ha ha1).endpoint =
    Attachment.base .anchorB
  rw [Attachment.inclPiece_mem (fatThreadAttach a ha ha1) (Or.inr rfl), fatThreadAttach_endpoint]

/-- Two distinct threads `T_γ(1, a)` and `T_η(1, a)` intersect precisely at `{anchorA, anchorB}`. -/
theorem range_inclThread_inter {γ η : DeltaSeq} (h : γ ≠ η) :
    Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) ∩
      Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) η) = {anchorA, anchorB} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨q, hqp⟩⟩
    by_cases hp : p ∈ ({(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint} :
        Set (fatThread γ a ha ha1).Point)
    · rcases hp with rfl | rfl
      exacts [Or.inl (inclThread_zero γ), Or.inr (inclThread_endpoint γ)]
    · by_cases hq : q ∈ ({(fatThread η a ha ha1).zero, (fatThread η a ha ha1).endpoint} :
          Set (fatThread η a ha ha1).Point)
      · rcases hq with rfl | rfl
        · rw [inclThread_zero] at hqp; exact Or.inl hqp.symm
        · rw [inclThread_endpoint] at hqp; exact Or.inr hqp.symm
      · exfalso
        have hattach : Attachment.inclPiece (fatThreadAttach a ha ha1) η q =
            Attachment.inclPiece (fatThreadAttach a ha ha1) γ p := congrArg toAttachment hqp
        rw [Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hq,
          Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hp] at hattach
        cases hattach; exact h rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨_, inclThread_zero γ⟩, ⟨_, inclThread_zero η⟩⟩
    · exact ⟨⟨_, inclThread_endpoint γ⟩, ⟨_, inclThread_endpoint η⟩⟩

/-- Cross-thread distance formula in `ThreadingSpace a ha ha1`: for `γ ≠ η`, the distance between
`inclThread γ p` and `inclThread η q` is the minimum of the two paths through `anchorA` and
`anchorB`. -/
theorem dist_inclThread_ne {γ η : DeltaSeq} (h : γ ≠ η)
    (p : (fatThread γ a ha ha1).Point) (q : (fatThread η a ha ha1).Point) :
    dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p)
        (inclThread (a := a) (ha := ha) (ha1 := ha1) η q) =
      min (dist (inclThread γ p) anchorA + dist anchorA (inclThread η q))
        (dist (inclThread γ p) anchorB + dist anchorB (inclThread η q)) := by
  refine le_antisymm (le_min (dist_triangle _ anchorA _) (dist_triangle _ anchorB _)) ?_
  have hdist : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) (inclThread η q) =
      Attachment.distPiecePiece (fatThreadAttach a ha ha1) γ η p q :=
    Attachment.dist_inclPiece_inclPiece_ne (fatThreadAttach a ha ha1)
      (fun ζ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) ζ)
      (fun ζ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) ζ)
      (fun ζ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) ζ) h p q
  obtain ⟨u, v, huv⟩ := Attachment.exists_distPiecePiece_eq (fatThreadAttach a ha ha1)
    (fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) γ)
    (fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) η)
    (fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) γ)
    (fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) η)
    (isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) γ)
    (isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) η) p q
  rw [hdist, huv]
  have hpA : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA =
      dist p (fatThread γ a ha ha1).zero := by
    rw [← inclThread_zero γ, (isometry_inclThread γ).dist_eq]
  have hpB : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB =
      dist p (fatThread γ a ha ha1).endpoint := by
    rw [← inclThread_endpoint γ, (isometry_inclThread γ).dist_eq]
  have hAq : dist (anchorA : ThreadingSpace a ha ha1) (inclThread η q) =
      dist (fatThread η a ha ha1).zero q := by
    rw [← inclThread_zero η, (isometry_inclThread η).dist_eq]
  have hBq : dist (anchorB : ThreadingSpace a ha ha1) (inclThread η q) =
      dist (fatThread η a ha ha1).endpoint q := by
    rw [← inclThread_endpoint η, (isometry_inclThread η).dist_eq]
  have hu : u.1 = (fatThread γ a ha ha1).zero ∨ u.1 = (fatThread γ a ha ha1).endpoint := u.2
  have hv : v.1 = (fatThread η a ha ha1).zero ∨ v.1 = (fatThread η a ha ha1).endpoint := v.2
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  · have hu' : u = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hu0
    have hv' : v = ⟨(fatThread η a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hv0
    subst hu'; subst hv'
    rw [fatThreadAttach_zero, fatThreadAttach_zero, dist_self, add_zero, ← hpA, ← hAq]
    exact min_le_left _ _
  · have hu' : u = ⟨(fatThread γ a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hu0
    have hv' : v = ⟨(fatThread η a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hv1
    subst hu'; subst hv'
    rw [fatThreadAttach_zero, fatThreadAttach_endpoint, AnchorPair.dist_anchorA_anchorB,
      ← hpA, ← hBq]
    have htri := dist_triangle (anchorA : ThreadingSpace a ha ha1) anchorB (inclThread η q)
    rw [dist_anchorA_anchorB] at htri; exact (min_le_left _ _).trans (by linarith)
  · have hu' : u = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hu1
    have hv' : v = ⟨(fatThread η a ha ha1).zero, Or.inl rfl⟩ := Subtype.ext hv0
    subst hu'; subst hv'
    rw [fatThreadAttach_endpoint, fatThreadAttach_zero, AnchorPair.dist_anchorB_anchorA,
      ← hpB, ← hAq]
    have htri := dist_triangle (anchorB : ThreadingSpace a ha ha1) anchorA (inclThread η q)
    rw [dist_anchorB_anchorA] at htri; exact (min_le_right _ _).trans (by linarith)
  · have hu' : u = ⟨(fatThread γ a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hu1
    have hv' : v = ⟨(fatThread η a ha ha1).endpoint, Or.inr rfl⟩ := Subtype.ext hv1
    subst hu'; subst hv'
    rw [fatThreadAttach_endpoint, fatThreadAttach_endpoint, dist_self, add_zero, ← hpB, ← hBq]
    exact min_le_right _ _

/-- The thread interior `Set.range (inclThread γ) \ {anchorA, anchorB}` is open in
`ThreadingSpace a ha ha1`. -/
theorem isOpen_threadInterior (γ : DeltaSeq) :
    IsOpen (Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) \ {anchorA, anchorB}) := by
  let _ := Attachment.metricSpace (fatThreadAttach a ha ha1)
    (fun ζ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) ζ)
    (fun ζ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) ζ)
    (fun ζ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) ζ)
  have hcont : Continuous (ThreadingSpace.toAttachment (a := a) (ha := ha) (ha1 := ha1)) :=
    (Isometry.of_dist_eq
      (f := ThreadingSpace.toAttachment (a := a) (ha := ha) (ha1 := ha1)) fun _ _ ↦ rfl).continuous
  have hopen := Attachment.isOpen_piece (fatThreadAttach a ha ha1)
    (fun ζ ↦ fatThreadAnchors_nonempty (a := a) (ha := ha) (ha1 := ha1) ζ)
    (fun ζ ↦ fatThreadAnchors_isCompact (a := a) (ha := ha) (ha1 := ha1) ζ)
    (fun ζ ↦ isometry_fatThreadAttach (a := a) (ha := ha) (ha1 := ha1) ζ) γ
  have hpre : Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) \ {anchorA, anchorB} =
      ThreadingSpace.toAttachment ⁻¹' {z | ∃ p hp, z = Attachment.piece γ p hp} := by
    ext x; constructor
    · rintro ⟨⟨p, rfl⟩, hAB⟩
      have hp : p ∉ ({(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint} :
          Set (fatThread γ a ha ha1).Point) := by
        rintro (rfl | rfl)
        exacts [hAB (Or.inl (inclThread_zero γ)), hAB (Or.inr (inclThread_endpoint γ))]
      exact ⟨p, hp, Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hp⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨⟨p, ThreadingSpace.ext
        ((Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hp).trans hx.symm)⟩, ?_⟩
      rintro (hA | hB)
      · have := congrArg toAttachment hA; rw [hx] at this; cases this
      · have := congrArg toAttachment hB; rw [hx] at this; cases this
  rw [hpre]; exact hopen.preimage hcont

/-- Every point of `ThreadingSpace a ha ha1` is either `anchorA`, `anchorB`, or lies in the
interior `Set.range (inclThread γ) \ {anchorA, anchorB}` of a unique thread `γ : DeltaSeq`. -/
theorem exists_mem_inclThread (x : ThreadingSpace a ha ha1) :
    x = anchorA ∨ x = anchorB ∨
      ∃! γ : DeltaSeq,
        x ∈ Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) \ {anchorA, anchorB} := by
  rcases x with ⟨z⟩
  cases z with
  | base b => cases b with | anchorA => exact Or.inl rfl | anchorB => exact Or.inr (Or.inl rfl)
  | piece γ p hp =>
    right; right
    refine ⟨γ, ⟨⟨p, ThreadingSpace.ext
      (Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hp)⟩, ?_⟩, ?_⟩
    · rintro (hA | hB) <;> cases congrArg toAttachment ‹_›
    · intro η ⟨⟨q, hq⟩, hnot⟩
      by_contra hne
      have hmem : ThreadingSpace.mk (Attachment.piece γ p hp) ∈
          Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) ∩
            Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) η) :=
        ⟨⟨p, ThreadingSpace.ext
          (Attachment.inclPiece_not_mem (fatThreadAttach a ha ha1) hp)⟩, ⟨q, hq⟩⟩
      rw [range_inclThread_inter (Ne.symm hne)] at hmem; exact hnot hmem

/-- Exact distance from a thread point `inclThread γ p` to `anchorA`. -/
theorem dist_inclThread_anchorA (γ : DeltaSeq) (p : (fatThread γ a ha ha1).Point) :
    dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA =
      min p.val (1 - p.val + a) := by
  rw [← inclThread_zero γ, (isometry_inclThread γ).dist_eq, RThread.Point.dist_eq,
    threadDist_def, fatThread_len, fatThread_width, RThread.zero_val, sub_zero,
    abs_of_nonneg p.val_nonneg]
  have hp0 : 0 ≤ p.val := p.val_nonneg
  rw [show p.val + (1 - 0) + a = 1 + p.val + a by ring,
    show 0 + (1 - p.val) + a = 1 - p.val + a by ring,
    min_eq_right (by linarith : 1 - p.val + a ≤ 1 + p.val + a)]

/-- Exact distance from a thread point `inclThread γ p` to `anchorB`. -/
theorem dist_inclThread_anchorB (γ : DeltaSeq) (p : (fatThread γ a ha ha1).Point) :
    dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB =
      min (1 - p.val) (p.val + a) := by
  rw [← inclThread_endpoint γ, (isometry_inclThread γ).dist_eq, RThread.Point.dist_eq,
    threadDist_def, fatThread_len, fatThread_width, RThread.endpoint_val, fatThread_len]
  have hp1 : p.val ≤ 1 := p.val_le_len
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - p.val),
    show p.val + (1 - 1) + a = p.val + a by ring,
    show 1 + (1 - p.val) + a = 2 - p.val + a by ring,
    min_eq_left (by linarith : p.val + a ≤ 2 - p.val + a)]

/-- Every point of `ThreadingSpace a ha ha1` is within distance `1 / 2` of one of the two
anchors. -/
theorem min_dist_anchors_le_one_half (x : ThreadingSpace a ha ha1) :
    min (dist x anchorA) (dist x anchorB) ≤ 1 / 2 := by
  rcases exists_mem_inclThread x with rfl | rfl | ⟨γ, ⟨⟨p, rfl⟩, -⟩, -⟩
  · exact (min_le_left _ _).trans (by simp)
  · exact (min_le_right _ _).trans (by simp)
  · rw [dist_inclThread_anchorA, dist_inclThread_anchorB]
    exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans <| by
      rcases le_total p.val (1 - p.val) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)

private theorem exists_other_thread_near_one (γ : DeltaSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : DeltaSeq) (q : (fatThread η a ha ha1).Point),
      η ≠ γ ∧ max (1 - ε) 0 < q.val ∧ q.val < 1 := by
  let u : ℝ := max (1 - ε) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  have hu1 : u < 1 := max_lt (by linarith) one_pos
  obtain ⟨η, hη⟩ := DeltaSeq.exists_lt (lt_min (by linarith : 0 < (1 - u) / 2) (γ.pos 0))
  have hne : η ≠ γ := fun heq ↦ lt_irrefl _
    ((heq ▸ hη 0).trans_le (min_le_right _ _))
  let t : ℝ := (u + 1) / 2
  by_cases ht : t ∈ fatThreadSet η
  · exact ⟨η, ⟨t, ht⟩, hne, by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  · have ht_u : t ∈ ⋃ i : ℕ, gapInterval η i := by
      by_contra hnot; exact ht ⟨⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, hnot⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht_u
    rw [gapInterval_def] at hi
    have hηi : η.toFun i < (1 - u) / 2 := (hη i).trans_le (min_le_left _ _)
    exact ⟨η, ⟨ratPos (gapIdx η i), left_mem_fatThreadSet η i⟩, hne,
      by dsimp only [t] at hi; linarith [hi.2], by dsimp only [t] at hi; linarith [hi.1]⟩

private theorem exists_other_thread_near_zero (γ : DeltaSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : DeltaSeq) (q : (fatThread η a ha ha1).Point),
      η ≠ γ ∧ 0 < q.val ∧ q.val < min ε 1 := by
  let v : ℝ := min ε 1
  have hv0 : 0 < v := lt_min hε one_pos
  have hv1 : v ≤ 1 := min_le_right _ _
  obtain ⟨η, hη⟩ := DeltaSeq.exists_lt (lt_min (by linarith : 0 < v / 2) (γ.pos 0))
  have hne : η ≠ γ := fun heq ↦ lt_irrefl _
    ((heq ▸ hη 0).trans_le (min_le_right _ _))
  let t : ℝ := v / 2
  by_cases ht : t ∈ fatThreadSet η
  · exact ⟨η, ⟨t, ht⟩, hne, by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  · have ht_u : t ∈ ⋃ i : ℕ, gapInterval η i := by
      by_contra hnot; exact ht ⟨⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, hnot⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht_u
    rw [gapInterval_def] at hi
    have hηi : η.toFun i < v / 2 := (hη i).trans_le (min_le_left _ _)
    exact ⟨η, ⟨ratPos (gapIdx η i) + η.toFun i, right_mem_fatThreadSet η i⟩, hne,
      by dsimp only [t] at hi; linarith [hi.2], by dsimp only [t] at hi; linarith [hi.1]⟩

private theorem not_mem_range_inclThread_of_Ioo {γ η : DeltaSeq} (hne : η ≠ γ)
    {q : (fatThread η a ha ha1).Point} (hq0 : 0 < q.val) (hq1 : q.val < 1) :
    inclThread (a := a) (ha := ha) (ha1 := ha1) η q ∉
      Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) := by
  intro hmem
  have hinter : inclThread (a := a) (ha := ha) (ha1 := ha1) η q ∈
      Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) ∩
        Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) η) := ⟨hmem, ⟨q, rfl⟩⟩
  rw [range_inclThread_inter hne.symm] at hinter
  rcases hinter with hA | hB
  · have hq := (isometry_inclThread η).injective (hA.trans (inclThread_zero η).symm)
    linarith [show q.val = 0 by rw [hq]; exact RThread.zero_val _]
  · have hq := (isometry_inclThread η).injective (hB.trans (inclThread_endpoint η).symm)
    linarith [show q.val = 1 by rw [hq]; exact RThread.endpoint_val _]

/-- Bound point characterization for `anchorA` in `ThreadingSpace a ha ha1` (Section 3, line 809):
a thread point `inclThread γ p` is bound to `anchorA` in `Set.range (inclThread γ)` if and only if
`dist (inclThread γ p) anchorA < dist (inclThread γ p) anchorB` and
`dist (inclThread γ p) anchorA ≤ (1 - a) / 2`. -/
theorem isBoundTo_anchorA_iff (γ : DeltaSeq) (p : (fatThread γ a ha ha1).Point) :
    IsBoundTo (Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ))
        (inclThread γ p) anchorA ↔
      dist (inclThread γ p) anchorA < dist (inclThread γ p) anchorB ∧
        dist (inclThread γ p) anchorA ≤ (1 - a) / 2 := by
  have hp0 : 0 ≤ p.val := p.val_nonneg
  have hp1 : p.val ≤ 1 := p.val_le_len
  constructor
  · intro hbound
    have hp_le : p.val ≤ (1 - a) / 2 := by
      by_contra hlt; push Not at hlt
      let ε : ℝ := min ((2 * p.val - (1 - a)) / 2) (1 / 2)
      obtain ⟨η, q, hne, hq_gt, hq_lt⟩ :=
        exists_other_thread_near_one (a := a) (ha := ha) (ha1 := ha1) γ
          (lt_min (by linarith) (by norm_num) : 0 < ε)
      have heq := hbound.dist_eq_of_not_mem (not_mem_range_inclThread_of_Ioo hne
        ((le_max_right (1 - ε) 0).trans_lt hq_gt) hq_lt)
      rw [dist_inclThread_ne hne.symm p q] at heq
      have hle : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA +
            dist anchorA (inclThread η q) ≤
          dist (inclThread γ p) anchorB + dist anchorB (inclThread η q) := by
        linarith [min_le_right
          (dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA +
            dist anchorA (inclThread η q))
          (dist (inclThread γ p) anchorB + dist anchorB (inclThread η q))]
      have hB_le : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB +
          dist anchorB (inclThread η q) ≤ (1 - p.val) + (1 - q.val) := by
        rw [dist_inclThread_anchorB, dist_comm anchorB, dist_inclThread_anchorB]
        exact add_le_add (min_le_left _ _) (min_le_left _ _)
      have hq1_lt : 1 - q.val < ε := by linarith [le_max_left (1 - ε) 0]
      have hq1_half : 1 - q.val < 1 / 2 := hq1_lt.trans_le (min_le_right _ _)
      have hq1_bd : 2 * (1 - q.val) < 2 * p.val - (1 - a) := by
        have := hq1_lt.trans_le (min_le_left _ _); linarith
      rw [dist_inclThread_anchorA, dist_comm anchorA, dist_inclThread_anchorA] at hle
      rcases min_cases p.val (1 - p.val + a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases q.val (1 - q.val + a) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] at hle <;> linarith
    rw [dist_inclThread_anchorA, dist_inclThread_anchorB,
      min_eq_left (by linarith : p.val ≤ 1 - p.val + a),
      min_eq_right (by linarith : p.val + a ≤ 1 - p.val)]
    exact ⟨by linarith, hp_le⟩
  · rintro ⟨hlt, hle⟩
    have hp_eq : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA = p.val := by
      rw [dist_inclThread_anchorA]
      rcases min_cases p.val (1 - p.val + a) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rw [dist_inclThread_anchorA, dist_inclThread_anchorB, h] at hlt
        linarith [min_le_left (1 - p.val) (p.val + a)]
    have hp_le : p.val ≤ (1 - a) / 2 := hp_eq ▸ hle
    have hB_eq : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB = p.val + a := by
      rw [dist_inclThread_anchorB, min_eq_right (by linarith : p.val + a ≤ 1 - p.val)]
    refine ⟨⟨p, rfl⟩, ⟨_, inclThread_zero γ⟩, fun x hx ↦ ?_⟩
    rcases exists_mem_inclThread x with rfl | rfl | ⟨η, ⟨⟨q, rfl⟩, -⟩, -⟩
    · exact absurd ⟨_, inclThread_zero γ⟩ hx
    · exact absurd ⟨_, inclThread_endpoint γ⟩ hx
    · have hne : γ ≠ η := by rintro rfl; exact hx ⟨q, rfl⟩
      rw [dist_inclThread_ne hne p q, min_eq_left]
      have htri := dist_triangle (anchorA : ThreadingSpace a ha ha1) anchorB (inclThread η q)
      rw [dist_anchorA_anchorB] at htri; linarith

/-- Bound point characterization for `anchorB` in `ThreadingSpace a ha ha1` (Section 3, line 809):
a thread point `inclThread γ p` is bound to `anchorB` in `Set.range (inclThread γ)` if and only if
`dist (inclThread γ p) anchorB < dist (inclThread γ p) anchorA` and
`dist (inclThread γ p) anchorB ≤ (1 - a) / 2`. -/
theorem isBoundTo_anchorB_iff (γ : DeltaSeq) (p : (fatThread γ a ha ha1).Point) :
    IsBoundTo (Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ))
        (inclThread γ p) anchorB ↔
      dist (inclThread γ p) anchorB < dist (inclThread γ p) anchorA ∧
        dist (inclThread γ p) anchorB ≤ (1 - a) / 2 := by
  have hp0 : 0 ≤ p.val := p.val_nonneg
  have hp1 : p.val ≤ 1 := p.val_le_len
  constructor
  · intro hbound
    have hp_ge : 1 - p.val ≤ (1 - a) / 2 := by
      by_contra hlt; push Not at hlt
      let ε : ℝ := min ((2 * (1 - p.val) - (1 - a)) / 2) (1 / 2)
      obtain ⟨η, q, hne, hq_pos, hq_lt⟩ :=
        exists_other_thread_near_zero (a := a) (ha := ha) (ha1 := ha1) γ
          (lt_min (by linarith) (by norm_num) : 0 < ε)
      have heq := hbound.dist_eq_of_not_mem (not_mem_range_inclThread_of_Ioo hne hq_pos
        (hq_lt.trans_le (min_le_right ε 1)))
      rw [dist_inclThread_ne hne.symm p q] at heq
      have hle : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB +
            dist anchorB (inclThread η q) ≤
          dist (inclThread γ p) anchorA + dist anchorA (inclThread η q) := by
        linarith [min_le_left
          (dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA +
            dist anchorA (inclThread η q))
          (dist (inclThread γ p) anchorB + dist anchorB (inclThread η q))]
      have hA_le : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA +
          dist anchorA (inclThread η q) ≤ p.val + q.val := by
        rw [dist_inclThread_anchorA, dist_comm anchorA, dist_inclThread_anchorA]
        exact add_le_add (min_le_left _ _) (min_le_left _ _)
      have hq_lt_ε : q.val < ε := hq_lt.trans_le (min_le_left _ _)
      have hq_half : q.val < 1 / 2 := hq_lt_ε.trans_le (min_le_right _ _)
      have hq_bd : 2 * q.val < 2 * (1 - p.val) - (1 - a) := by
        have := hq_lt_ε.trans_le (min_le_left _ _); linarith
      rw [dist_inclThread_anchorB, dist_comm anchorB, dist_inclThread_anchorB] at hle
      rcases min_cases (1 - p.val) (p.val + a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (1 - q.val) (q.val + a) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] at hle <;> linarith
    rw [dist_inclThread_anchorA, dist_inclThread_anchorB,
      min_eq_left (by linarith : 1 - p.val ≤ p.val + a),
      min_eq_right (by linarith : 1 - p.val + a ≤ p.val)]
    exact ⟨by linarith, hp_ge⟩
  · rintro ⟨hlt, hle⟩
    have hp_eq : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorB = 1 - p.val := by
      rw [dist_inclThread_anchorB]
      rcases min_cases (1 - p.val) (p.val + a) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rw [dist_inclThread_anchorA, dist_inclThread_anchorB, h] at hlt
        linarith [min_le_left p.val (1 - p.val + a)]
    have hp_ge : 1 - p.val ≤ (1 - a) / 2 := hp_eq ▸ hle
    have hA_eq : dist (inclThread (a := a) (ha := ha) (ha1 := ha1) γ p) anchorA =
        1 - p.val + a := by
      rw [dist_inclThread_anchorA, min_eq_right (by linarith : 1 - p.val + a ≤ p.val)]
    refine ⟨⟨p, rfl⟩, ⟨_, inclThread_endpoint γ⟩, fun x hx ↦ ?_⟩
    rcases exists_mem_inclThread x with rfl | rfl | ⟨η, ⟨⟨q, rfl⟩, -⟩, -⟩
    · exact absurd ⟨_, inclThread_zero γ⟩ hx
    · exact absurd ⟨_, inclThread_endpoint γ⟩ hx
    · have hne : γ ≠ η := by rintro rfl; exact hx ⟨q, rfl⟩
      rw [dist_inclThread_ne hne p q, min_eq_right]
      have htri := dist_triangle (anchorB : ThreadingSpace a ha ha1) anchorA (inclThread η q)
      rw [dist_anchorB_anchorA] at htri; linarith

/-- The cardinality of `ThreadingSpace a ha ha1` equals the continuum. -/
theorem card_eq_continuum :
    Cardinal.mk (ThreadingSpace a ha ha1) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hbij : Cardinal.mk (ThreadingSpace a ha ha1) ≤
        Cardinal.mk (Attachment (AnchorPair a ha)
          (fun γ : DeltaSeq ↦ (fatThread γ a ha ha1).Point)
          (fun γ ↦ {(fatThread γ a ha ha1).zero, (fatThread γ a ha ha1).endpoint})) :=
      Cardinal.mk_le_of_injective fun _ _ h ↦ ThreadingSpace.ext h
    have hbase : Cardinal.mk (AnchorPair a ha) ≤ Cardinal.continuum :=
      (Cardinal.lt_aleph0_of_finite _).le.trans Cardinal.aleph0_le_continuum
    have hpiece : ∀ γ : DeltaSeq,
        Cardinal.mk ((fatThread γ a ha ha1).Point) ≤ Cardinal.continuum := fun γ ↦ by
      rw [← Cardinal.mk_real]
      exact Cardinal.mk_le_of_injective fun x y h ↦ RThread.Point.ext h
    have hsum : Cardinal.sum (fun γ : DeltaSeq ↦ Cardinal.mk ((fatThread γ a ha ha1).Point)) ≤
        Cardinal.continuum := by
      calc Cardinal.sum (fun γ : DeltaSeq ↦ Cardinal.mk ((fatThread γ a ha ha1).Point))
          ≤ Cardinal.sum (fun _ : DeltaSeq ↦ Cardinal.continuum) := Cardinal.sum_le_sum _ _ hpiece
        _ = Cardinal.mk DeltaSeq * Cardinal.continuum := by simp [Cardinal.sum_const]
        _ = Cardinal.continuum * Cardinal.continuum := by rw [card_deltaSeq]
        _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
    exact (hbij.trans Attachment.card_le).trans
      ((add_le_add hbase hsum).trans_eq (Cardinal.add_eq_self Cardinal.aleph0_le_continuum))
  · rw [← card_deltaSeq]
    let f : DeltaSeq → ThreadingSpace a ha ha1 := fun γ ↦
      inclThread γ ⟨ratPos (gapIdx γ 0), left_mem_fatThreadSet γ 0⟩
    refine Cardinal.mk_le_of_injective (f := f) fun γ η h ↦ ?_
    by_contra hne
    have hmem : f γ ∈ Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) γ) ∩
        Set.range (inclThread (a := a) (ha := ha) (ha1 := ha1) η) := ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩
    rw [range_inclThread_inter hne] at hmem
    rcases hmem with hA | hB
    · have h0 := (isometry_inclThread γ).injective (hA.trans (inclThread_zero γ).symm)
      linarith [show ratPos (gapIdx γ 0) = 0 from congrArg RThread.Point.val h0,
        ratPos_pos (gapIdx γ 0)]
    · have h1 := (isometry_inclThread γ).injective (hB.trans (inclThread_endpoint γ).symm)
      linarith [show ratPos (gapIdx γ 0) = 1 from congrArg RThread.Point.val h1,
        ratPos_lt_one (gapIdx γ 0)]

end MetricAndBasic

end ThreadingSpace

/-! ### Maximal Extended Intervals and Replacement Maps -/

section MaximalIntervalDefs

variable {T : RThread} {M : Type*}

/-- An extended interval `I` in a thread `T` is *maximal* with respect to `F : T.Point → M` and
`N : Set M` if `F '' I.toSet ⊆ N` and every extended interval `J` containing `I` with
`F '' J.toSet ⊆ N` has the same underlying set as `I`. -/
def IsMaximalExtendedInterval (F : T.Point → M) (N : Set M) (I : ExtendedInterval T) : Prop :=
  F '' I.toSet ⊆ N ∧
    ∀ J : ExtendedInterval T, I.toSet ⊆ J.toSet → F '' J.toSet ⊆ N → J.toSet = I.toSet

/-- Unfolding characterization of `IsMaximalExtendedInterval`. -/
theorem isMaximalExtendedInterval_def (F : T.Point → M) (N : Set M) (I : ExtendedInterval T) :
    IsMaximalExtendedInterval F N I ↔
      F '' I.toSet ⊆ N ∧
        ∀ J : ExtendedInterval T, I.toSet ⊆ J.toSet → F '' J.toSet ⊆ N → J.toSet = I.toSet :=
  Iff.rfl

/-- An inner closed interval `[a, b]_T` (`a ≤ b`) is *maximal among inner intervals* with respect
to `F` and `N` if `F '' Set.Icc a b ⊆ N` and neither endpoint can be extended while staying in
`N`. -/
def IsMaximalInnerInterval (F : T.Point → M) (N : Set M) (a b : T.Point) : Prop :=
  a ≤ b ∧ F '' Set.Icc a b ⊆ N ∧
    (a = T.zero ∨ ∀ x : T.Point, x < a → ∃ t ∈ Set.Ico x a, F t ∉ N) ∧
    (b = T.endpoint ∨ ∀ y : T.Point, b < y → ∃ t ∈ Set.Ioc b y, F t ∉ N)

/-- Unfolding characterization of `IsMaximalInnerInterval`. -/
theorem isMaximalInnerInterval_def (F : T.Point → M) (N : Set M) (a b : T.Point) :
    IsMaximalInnerInterval F N a b ↔
      a ≤ b ∧ F '' Set.Icc a b ⊆ N ∧
        (a = T.zero ∨ ∀ x : T.Point, x < a → ∃ t ∈ Set.Ico x a, F t ∉ N) ∧
        (b = T.endpoint ∨ ∀ y : T.Point, b < y → ∃ t ∈ Set.Ioc b y, F t ∉ N) :=
  Iff.rfl

/-- Every maximal extended interval of inner type `[a, b]_T` is also maximal among inner
intervals. -/
theorem IsMaximalExtendedInterval.to_inner {F : T.Point → M} {N : Set M} {a b : T.Point}
    {hab : a ≤ b} (hI : IsMaximalExtendedInterval F N (.inner a b hab)) :
    IsMaximalInnerInterval F N a b := by
  refine ⟨hab, hI.1, Or.inr fun x hxa ↦ ?_, Or.inr fun y hby ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hsub : F '' Set.Icc x b ⊆ N := by
      rintro _ ⟨z, ⟨hxz, hzb⟩, rfl⟩
      exact (lt_or_ge z a).elim (fun h ↦ hno z ⟨hxz, h⟩) fun h ↦ hI.1 ⟨z, ⟨h, hzb⟩, rfl⟩
    have heq := hI.2 (.inner x b (hxa.le.trans hab)) (Set.Icc_subset_Icc_left hxa.le) hsub
    have hx : x ∈ (ExtendedInterval.inner a b hab).toSet := heq ▸ ⟨le_rfl, hxa.le.trans hab⟩
    exact not_le_of_gt hxa hx.1
  · by_contra hno; push Not at hno
    have hsub : F '' Set.Icc a y ⊆ N := by
      rintro _ ⟨z, ⟨haz, hzy⟩, rfl⟩
      exact (le_or_gt z b).elim (fun h ↦ hI.1 ⟨z, ⟨haz, h⟩, rfl⟩) fun h ↦ hno z ⟨h, hzy⟩
    have heq := hI.2 (.inner a y (hab.trans hby.le)) (Set.Icc_subset_Icc_right hby.le) hsub
    have hy : y ∈ (ExtendedInterval.inner a b hab).toSet := heq ▸ ⟨hab.trans hby.le, le_rfl⟩
    exact not_le_of_gt hby hy.2

/-- Replacing a map `F : T.Point → M` by a constant value `s` on an extended interval `I`. -/
noncomputable def replaceMaximal (F : T.Point → M) (I : ExtendedInterval T) (s : M)
    (x : T.Point) : M := by
  classical exact if x ∈ I.toSet then s else F x

@[simp, grind =]
theorem replaceMaximal_of_mem {F : T.Point → M} {I : ExtendedInterval T} {s : M} {x : T.Point}
    (hx : x ∈ I.toSet) : replaceMaximal F I s x = s := by
  classical exact ite_eq_left hx

@[simp, grind =]
theorem replaceMaximal_of_not_mem {F : T.Point → M} {I : ExtendedInterval T} {s : M} {x : T.Point}
    (hx : x ∉ I.toSet) : replaceMaximal F I s x = F x := by
  classical exact ite_eq_right hx

/-- Replacing a map `F : T.Point → M` by a constant value `s` on an inner interval `[a, b]_T`. -/
noncomputable def replaceInner (F : T.Point → M) (a b : T.Point) (s : M) (x : T.Point) : M := by
  classical exact if x ∈ Set.Icc a b then s else F x

@[simp, grind =]
theorem replaceInner_of_mem {F : T.Point → M} {a b : T.Point} {s : M} {x : T.Point}
    (hx : x ∈ Set.Icc a b) : replaceInner F a b s x = s := by
  classical exact ite_eq_left hx

@[simp, grind =]
theorem replaceInner_of_not_mem {F : T.Point → M} {a b : T.Point} {s : M} {x : T.Point}
    (hx : x ∉ Set.Icc a b) : replaceInner F a b s x = F x := by
  classical exact ite_eq_right hx

/-- Two-anchor bridge modification of `F : T.Point → M` on an inner interval `[a, b]_T` split at a
gap `(c, d)`: equals `x₀` on `[a, c]_T`, `y₀` on `(c, b]_T`, and `F` outside `[a, b]_T`. -/
noncomputable def bridgeInner (F : T.Point → M) (a b c : T.Point) (x₀ y₀ : M)
    (t : T.Point) : M := by
  classical exact if t ∈ Set.Icc a b then (if t ≤ c then x₀ else y₀) else F t

@[simp, grind =]
theorem bridgeInner_of_not_mem {F : T.Point → M} {a b c : T.Point} {x₀ y₀ : M} {t : T.Point}
    (ht : t ∉ Set.Icc a b) : bridgeInner F a b c x₀ y₀ t = F t := by
  classical exact ite_eq_right ht

@[simp, grind =]
theorem bridgeInner_of_mem_le {F : T.Point → M} {a b c : T.Point} {x₀ y₀ : M} {t : T.Point}
    (ht : t ∈ Set.Icc a b) (htc : t ≤ c) : bridgeInner F a b c x₀ y₀ t = x₀ := by
  classical rw [bridgeInner, ite_eq_left ht, ite_eq_left htc]

@[simp, grind =]
theorem bridgeInner_of_mem_gt {F : T.Point → M} {a b c : T.Point} {x₀ y₀ : M} {t : T.Point}
    (ht : t ∈ Set.Icc a b) (hct : c < t) : bridgeInner F a b c x₀ y₀ t = y₀ := by
  classical rw [bridgeInner, ite_eq_left ht, ite_eq_right (not_le_of_gt hct)]

end MaximalIntervalDefs

section MaximalIntervals

variable {T : RThread} {M : Type*} [MetricSpace M]

private theorem exists_left_maximal_bound {F : T.Point → M} {N : Set M}
    (hN : IsClosed N) (hF : Continuous F) {t₀ : T.Point} (ht₀ : F t₀ ∈ N) :
    ∃ a : T.Point, a ≤ t₀ ∧ (∀ x ∈ Set.Icc a t₀, F x ∈ N) ∧
      (a = T.zero ∨ ∀ x : T.Point, x < a → ∃ t ∈ Set.Ico x a, F t ∉ N) := by
  let L : Set T.Point := {u : T.Point | u ≤ t₀ ∧ ∀ x ∈ Set.Icc u t₀, F x ∈ N}
  have hL_closed : IsClosed L := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun u hu ↦ ?_
    simp only [L, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hu
    by_cases hut : u ≤ t₀
    · obtain ⟨x, hx, hFx⟩ := hu hut
      rcases eq_or_lt_of_le hx.1 with rfl | hux
      · exact ⟨F ⁻¹' Nᶜ, fun v hv hvL ↦ hv (hvL.2 v ⟨le_rfl, hvL.1⟩),
          hN.isOpen_compl.preimage hF, hFx⟩
      · exact ⟨Set.Iio x, fun v hv hvL ↦ hFx (hvL.2 x ⟨hv.le, hx.2⟩), isOpen_Iio, hux⟩
    · exact ⟨Set.Ioi t₀, fun v hv hvL ↦ not_lt_of_ge hvL.1 hv, isOpen_Ioi, lt_of_not_ge hut⟩
  obtain ⟨a, haL, ha_min⟩ := hL_closed.isCompact.exists_isLeast
    ⟨t₀, le_rfl, fun x hx ↦ by rw [le_antisymm hx.2 hx.1]; exact ht₀⟩
  refine ⟨a, haL.1, haL.2, Or.inr fun x hxa ↦ ?_⟩
  by_contra hno; push Not at hno
  exact not_le_of_gt hxa <| ha_min ⟨hxa.le.trans haL.1, fun z ⟨hxz, hzt⟩ ↦
    (lt_or_ge z a).elim (fun h ↦ hno z ⟨hxz, h⟩) fun h ↦ haL.2 z ⟨h, hzt⟩⟩

private theorem exists_right_maximal_bound {F : T.Point → M} {N : Set M}
    (hN : IsClosed N) (hF : Continuous F) {t₀ : T.Point} (ht₀ : F t₀ ∈ N) :
    ∃ b : T.Point, t₀ ≤ b ∧ (∀ x ∈ Set.Icc t₀ b, F x ∈ N) ∧
      (b = T.endpoint ∨ ∀ y : T.Point, b < y → ∃ t ∈ Set.Ioc b y, F t ∉ N) := by
  let R : Set T.Point := {v : T.Point | t₀ ≤ v ∧ ∀ x ∈ Set.Icc t₀ v, F x ∈ N}
  have hR_closed : IsClosed R := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun v hv ↦ ?_
    simp only [R, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hv
    by_cases htv : t₀ ≤ v
    · obtain ⟨x, hx, hFx⟩ := hv htv
      rcases eq_or_lt_of_le hx.2 with rfl | hxv
      · exact ⟨F ⁻¹' Nᶜ, fun w hw hwR ↦ hw (hwR.2 w ⟨hwR.1, le_rfl⟩),
          hN.isOpen_compl.preimage hF, hFx⟩
      · exact ⟨Set.Ioi x, fun w hw hwR ↦ hFx (hwR.2 x ⟨hx.1, hw.le⟩), isOpen_Ioi, hxv⟩
    · exact ⟨Set.Iio t₀, fun w hw hwR ↦ not_lt_of_ge hwR.1 hw, isOpen_Iio, lt_of_not_ge htv⟩
  obtain ⟨b, hbR, hb_max⟩ := hR_closed.isCompact.exists_isGreatest
    ⟨t₀, le_rfl, fun x hx ↦ by rw [le_antisymm hx.2 hx.1]; exact ht₀⟩
  refine ⟨b, hbR.1, hbR.2, Or.inr fun y hby ↦ ?_⟩
  by_contra hno; push Not at hno
  exact not_le_of_gt hby <| hb_max ⟨hbR.1.trans hby.le, fun z ⟨htz, hzy⟩ ↦
    (le_or_gt z b).elim (fun h ↦ hbR.2 z ⟨htz, h⟩) fun h ↦ hno z ⟨h, hzy⟩⟩

/-- If `N` is closed, `F` is continuous, and `F t₀ ∈ N`, then there exists a maximal inner
interval `[a, b]_T` containing `t₀` with `F '' Set.Icc a b ⊆ N`. -/
theorem exists_isMaximalInnerInterval {F : T.Point → M} {N : Set M}
    (hN : IsClosed N) (hF : Continuous F) {t₀ : T.Point} (ht₀ : F t₀ ∈ N) :
    ∃ a b : T.Point, t₀ ∈ Set.Icc a b ∧ IsMaximalInnerInterval F N a b := by
  obtain ⟨a, hat₀, ha_sub, ha_max⟩ := exists_left_maximal_bound hN hF ht₀
  obtain ⟨b, ht₀b, hb_sub, hb_max⟩ := exists_right_maximal_bound hN hF ht₀
  refine ⟨a, b, ⟨hat₀, ht₀b⟩, hat₀.trans ht₀b, ?_, ha_max, hb_max⟩
  rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
  exact (le_total x t₀).elim (fun h ↦ ha_sub x ⟨hax, h⟩) fun h ↦ hb_sub x ⟨h, hxb⟩

/-- If `N` is closed, `F` is continuous, and `F t₀ ∈ N`, then there exists a maximal extended
interval `I` in `T` containing `t₀` with `F '' I.toSet ⊆ N`. -/
theorem exists_isMaximalExtendedInterval {F : T.Point → M} {N : Set M}
    (hN : IsClosed N) (hF : Continuous F) {t₀ : T.Point} (ht₀ : F t₀ ∈ N) :
    ∃ I : ExtendedInterval T, t₀ ∈ I.toSet ∧ IsMaximalExtendedInterval F N I := by
  by_cases hall : ∀ x : T.Point, F x ∈ N
  · refine ⟨.inner T.zero T.endpoint T.zero_lt_endpoint.le, ⟨T.zero_le t₀, T.le_endpoint t₀⟩,
      ?_, fun J hsub _ ↦ Set.Subset.antisymm (fun x _ ↦ ⟨T.zero_le x, T.le_endpoint x⟩) hsub⟩
    rintro _ ⟨x, -, rfl⟩; exact hall x
  · push Not at hall; obtain ⟨z₀, hz₀⟩ := hall
    obtain ⟨a, b, ht₀_mem, hab, hI_sub, ha_max, hb_max⟩ :=
      exists_isMaximalInnerInterval hN hF ht₀
    have ha_ext : ∀ x < a, ∃ t ∈ Set.Ico x a, F t ∉ N := fun x hxa ↦
      ha_max.elim (fun h ↦ absurd (T.zero_le x) (not_le_of_gt (h ▸ hxa))) (fun h ↦ h x hxa)
    have hb_ext : ∀ y > b, ∃ t ∈ Set.Ioc b y, F t ∉ N := fun y hby ↦
      hb_max.elim (fun h ↦ absurd (T.le_endpoint y) (not_le_of_gt (h ▸ hby))) (fun h ↦ h y hby)
    by_cases hwrap : (a = T.zero ∨ b = T.endpoint) ∧ F T.zero ∈ N ∧ F T.endpoint ∈ N
    · obtain ⟨h0l, hF0, hFl⟩ := hwrap
      obtain ⟨p, -, hp_sub, hp_max⟩ := exists_right_maximal_bound hN hF hF0
      obtain ⟨q, -, hq_sub, hq_max⟩ := exists_left_maximal_bound hN hF hFl
      have hpq : p < q := by
        by_contra hle; push Not at hle
        exact (le_total z₀ p).elim (fun h ↦ hz₀ (hp_sub z₀ ⟨T.zero_le z₀, h⟩))
          fun h ↦ hz₀ (hq_sub z₀ ⟨hle.trans h, T.le_endpoint z₀⟩)
      have hp_ext : ∀ y > p, ∃ t ∈ Set.Ioc p y, F t ∉ N := fun y hpy ↦
        hp_max.elim (fun h ↦ absurd (T.le_endpoint y) (not_le_of_gt (h ▸ hpy))) (fun h ↦ h y hpy)
      have hq_ext : ∀ x < q, ∃ t ∈ Set.Ico x q, F t ∉ N := fun x hxq ↦
        hq_max.elim (fun h ↦ absurd (T.zero_le x) (not_le_of_gt (h ▸ hxq))) (fun h ↦ h x hxq)
      have ht₀_outer : t₀ ∈ (ExtendedInterval.outer p q hpq).toSet := by
        rw [ExtendedInterval.toSet_outer]
        rcases h0l with rfl | rfl
        · left; by_contra hlt
          obtain ⟨t, ht, hFt⟩ := hp_ext t₀ (lt_of_not_ge hlt)
          exact hFt (hI_sub ⟨t, ⟨T.zero_le t, ht.2.trans ht₀_mem.2⟩, rfl⟩)
        · right; by_contra hlt
          obtain ⟨t, ht, hFt⟩ := hq_ext t₀ (lt_of_not_ge hlt)
          exact hFt (hI_sub ⟨t, ⟨ht₀_mem.1.trans ht.1, T.le_endpoint t⟩, rfl⟩)
      refine ⟨.outer p q hpq, ht₀_outer, ?_, fun J hsub hJ_sub ↦ ?_⟩
      · rintro _ ⟨x, hx | hx, rfl⟩
        exacts [hp_sub x ⟨T.zero_le x, hx⟩, hq_sub x ⟨hx, T.le_endpoint x⟩]
      · refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub
        by_contra hx_not
        rw [ExtendedInterval.toSet_outer, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
          not_or, not_le, not_le] at hx_not
        cases J with
        | inner c d hcd =>
          have hc0 : c = T.zero := le_antisymm (hsub (Or.inl (T.zero_le p))).1 (T.zero_le c)
          have hdl : d = T.endpoint :=
            le_antisymm (T.le_endpoint d) (hsub (Or.inr (T.le_endpoint q))).2
          exact hz₀ (hJ_sub ⟨z₀, ⟨hc0 ▸ T.zero_le z₀, hdl ▸ T.le_endpoint z₀⟩, rfl⟩)
        | outer c d hcd =>
          rcases hx with hxc | hdx
          · obtain ⟨t, ht, hFt⟩ := hp_ext x hx_not.1
            exact hFt (hJ_sub ⟨t, Or.inl (ht.2.trans hxc), rfl⟩)
          · obtain ⟨t, ht, hFt⟩ := hq_ext x hx_not.2
            exact hFt (hJ_sub ⟨t, Or.inr (hdx.trans ht.1), rfl⟩)
    · refine ⟨.inner a b hab, ht₀_mem, hI_sub, fun J hsub hJ_sub ↦ ?_⟩
      refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub
      by_contra hx_not
      rw [ExtendedInterval.toSet_inner, Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
      cases J with
      | inner c d hcd =>
        rcases hx_not with hxa | hbx
        · obtain ⟨t, ht, hFt⟩ := ha_ext x hxa
          exact hFt (hJ_sub ⟨t, ⟨hx.1.trans ht.1,
            (ht.2.le.trans hab).trans (hsub ⟨hab, le_rfl⟩).2⟩, rfl⟩)
        · obtain ⟨t, ht, hFt⟩ := hb_ext x hbx
          exact hFt (hJ_sub ⟨t, ⟨((hsub ⟨le_rfl, hab⟩).1.trans hab).trans ht.1.le,
            ht.2.trans hx.2⟩, rfl⟩)
      | outer c d hcd =>
        have hF0 : F T.zero ∈ N := hJ_sub ⟨T.zero, Or.inl (T.zero_le c), rfl⟩
        have hFl : F T.endpoint ∈ N := hJ_sub ⟨T.endpoint, Or.inr (T.le_endpoint d), rfl⟩
        have ha_ne : a ≠ T.zero := fun ha0 ↦ hwrap ⟨Or.inl ha0, hF0, hFl⟩
        have hb_ne : b ≠ T.endpoint := fun hbl ↦ hwrap ⟨Or.inr hbl, hF0, hFl⟩
        rcases hsub ht₀_mem with ht₀c | hd_t₀
        · obtain ⟨t, ht, hFt⟩ := ha_ext T.zero (lt_of_le_of_ne (T.zero_le a) ha_ne.symm)
          exact hFt (hJ_sub ⟨t, Or.inl (ht.2.le.trans (ht₀_mem.1.trans ht₀c)), rfl⟩)
        · obtain ⟨t, ht, hFt⟩ := hb_ext T.endpoint (lt_of_le_of_ne (T.le_endpoint b) hb_ne)
          exact hFt (hJ_sub ⟨t, Or.inr ((hd_t₀.trans ht₀_mem.2).trans ht.1.le), rfl⟩)

private theorem dist_bound_right_exit {K : ℝ≥0} {F : T.Point → M} (hF : LipschitzWith K F)
    {N : Set M} {b v : T.Point} {s : M} (hb : IsBoundTo N (F b) s)
    (hex : ∃ t ∈ Set.Ioc b v, F t ∉ N) : dist s (F v) ≤ K * (v.val - b.val) := by
  have hFabs := (lipschitzWith_iff_of_thread.mp hF).2
  obtain ⟨t, ⟨hbt, htv⟩, hFt⟩ := hex
  have h2 := hFabs b t
  have h3 := hFabs t v
  rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hbt))] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp htv))] at h3
  calc dist s (F v) ≤ dist s (F t) + dist (F t) (F v) := dist_triangle _ _ _
    _ ≤ dist (F b) (F t) + dist (F t) (F v) := by gcongr; exact hb.dist_le hFt
    _ ≤ K * (t.val - b.val) + K * (v.val - t.val) := add_le_add h2 h3
    _ = K * (v.val - b.val) := by ring

private theorem dist_bound_left_exit {K : ℝ≥0} {F : T.Point → M} (hF : LipschitzWith K F)
    {N : Set M} {u a : T.Point} {s : M} (ha : IsBoundTo N (F a) s)
    (hex : ∃ t ∈ Set.Ico u a, F t ∉ N) : dist (F u) s ≤ K * (a.val - u.val) := by
  have hFabs := (lipschitzWith_iff_of_thread.mp hF).2
  obtain ⟨t, ⟨hut, hta⟩, hFt⟩ := hex
  have h1 : dist (F t) s ≤ dist (F t) (F a) := by
    rw [dist_comm (F t) s, dist_comm (F t) (F a)]; exact ha.dist_le hFt
  have h2 := hFabs u t
  have h3 := hFabs t a
  rw [abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp hut))] at h2
  rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hta))] at h3
  calc dist (F u) s ≤ dist (F u) (F t) + dist (F t) s := dist_triangle _ _ _
    _ ≤ dist (F u) (F t) + dist (F t) (F a) := by gcongr
    _ ≤ K * (t.val - u.val) + K * (a.val - t.val) := add_le_add h2 h3
    _ = K * (a.val - u.val) := by ring

omit [MetricSpace M] in
private theorem not_mem_endpoint_of_maximal_inner {F : T.Point → M} {N : Set M}
    {a b : T.Point} {hab : a ≤ b} (hI : IsMaximalExtendedInterval F N (.inner a b hab))
    (ha0 : a = T.zero) (hl : T.endpoint ∉ Set.Icc a b) : F T.endpoint ∉ N := by
  intro hFl
  have hbl : b < T.endpoint :=
    lt_of_le_of_ne (T.le_endpoint b) fun h ↦ hl ⟨hab.trans h.le, h.symm.le⟩
  have hsub : F '' (ExtendedInterval.outer b T.endpoint hbl).toSet ⊆ N := by
    rintro _ ⟨z, hz | hz, rfl⟩
    · exact hI.1 ⟨z, ⟨ha0 ▸ T.zero_le z, hz⟩, rfl⟩
    · rw [le_antisymm (T.le_endpoint z) hz]; exact hFl
  have heq := hI.2 (.outer b T.endpoint hbl) (fun z hz ↦ Or.inl hz.2) hsub
  have hmem : T.endpoint ∈ (ExtendedInterval.inner a b hab).toSet := heq ▸ Or.inr le_rfl
  exact hl hmem

omit [MetricSpace M] in
private theorem not_mem_zero_of_maximal_inner {F : T.Point → M} {N : Set M}
    {a b : T.Point} {hab : a ≤ b} (hI : IsMaximalExtendedInterval F N (.inner a b hab))
    (hbl : b = T.endpoint) (h0 : T.zero ∉ Set.Icc a b) : F T.zero ∉ N := by
  intro hF0
  have ha0 : T.zero < a :=
    lt_of_le_of_ne (T.zero_le a) fun h ↦ h0 ⟨h.symm.le, h.le.trans hab⟩
  have hsub : F '' (ExtendedInterval.outer T.zero a ha0).toSet ⊆ N := by
    rintro _ ⟨z, hz | hz, rfl⟩
    · have hz0 : z = T.zero := le_antisymm hz (T.zero_le z)
      rw [hz0]; exact hF0
    · exact hI.1 ⟨z, ⟨hz, hbl ▸ T.le_endpoint z⟩, rfl⟩
  have heq := hI.2 (.outer T.zero a ha0) (fun z hz ↦ Or.inr hz.1) hsub
  have hmem : T.zero ∈ (ExtendedInterval.inner a b hab).toSet := heq ▸ Or.inl le_rfl
  exact h0 hmem

/-- Euclidean segment Lipschitz bound for `replaceInner` using only inner-interval maximality. -/
theorem abs_bound_replaceInner {K : ℝ≥0} {F : T.Point → M} (hF : LipschitzWith K F)
    {N : Set M} {a b : T.Point} (hI : IsMaximalInnerInterval F N a b) {s : M}
    (ha : IsBoundTo N (F a) s) (hb : IsBoundTo N (F b) s) (x y : T.Point) :
    dist (replaceInner F a b s x) (replaceInner F a b s y) ≤ K * |y.val - x.val| := by
  suffices hle : ∀ u v : T.Point, u < v →
      dist (replaceInner F a b s u) (replaceInner F a b s v) ≤ K * (v.val - u.val) by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hlt))]; exact hle x y hlt
    · simp
    · rw [dist_comm, abs_sub_comm, abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hgt))]
      exact hle y x hgt
  intro u v huv
  by_cases hu : u ∈ Set.Icc a b <;> by_cases hv : v ∈ Set.Icc a b
  · rw [replaceInner_of_mem hu, replaceInner_of_mem hv, dist_self]
    exact mul_nonneg K.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv.le))
  · rw [replaceInner_of_mem hu, replaceInner_of_not_mem hv]
    have hbv : b < v := by by_contra hle; exact hv ⟨hu.1.trans huv.le, le_of_not_gt hle⟩
    have hex : ∃ t ∈ Set.Ioc b v, F t ∉ N :=
      hI.2.2.2.elim (fun h ↦ absurd (T.le_endpoint v) (not_le_of_gt (h ▸ hbv))) (fun h ↦ h v hbv)
    exact (dist_bound_right_exit hF hb hex).trans (by gcongr; exact hu.2)
  · rw [replaceInner_of_not_mem hu, replaceInner_of_mem hv]
    have hua : u < a := by by_contra hge; exact hu ⟨le_of_not_gt hge, huv.le.trans hv.2⟩
    have hex : ∃ t ∈ Set.Ico u a, F t ∉ N :=
      hI.2.2.1.elim (fun h ↦ absurd (T.zero_le u) (not_le_of_gt (h ▸ hua))) (fun h ↦ h u hua)
    exact (dist_bound_left_exit hF ha hex).trans (by gcongr; exact hv.1)
  · rw [replaceInner_of_not_mem hu, replaceInner_of_not_mem hv,
      ← abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp huv))]
    exact (lipschitzWith_iff_of_thread.mp hF).2 u v

/-- Lipschitz bound for `replaceInner` when the endpoint condition
`dist (replaceInner F a b s T.zero) (replaceInner F a b s T.endpoint) ≤ K * T.width` holds. -/
theorem lipschitzWith_replaceInner {K : ℝ≥0} {F : T.Point → M} (hF : LipschitzWith K F)
    {N : Set M} {a b : T.Point} (hI : IsMaximalInnerInterval F N a b) {s : M}
    (ha : IsBoundTo N (F a) s) (hb : IsBoundTo N (F b) s)
    (h0l : dist (replaceInner F a b s T.zero) (replaceInner F a b s T.endpoint) ≤ K * T.width) :
    LipschitzWith K (replaceInner F a b s) :=
  lipschitzWith_iff_of_thread.mpr ⟨h0l, abs_bound_replaceInner hF hI ha hb⟩

/-- Sharp repaired form of Proposition `\label{maximalwithentryeqexit}` (Section 3, lines 815–855):
if `I` is a maximal extended interval for a `K`-Lipschitz map `F : T.Point → M` and `N : Set M`,
and both `F I.leftEnd` and `F I.rightEnd` are bound to `s` in `N`, then `replaceMaximal F I s` is
`K`-Lipschitz (i.e., `‖F̂‖_Lip ≤ ‖F‖_Lip`). -/
theorem lipschitzWith_replaceMaximal {K : ℝ≥0} {F : T.Point → M} (hF : LipschitzWith K F)
    {N : Set M} {I : ExtendedInterval T} (hI : IsMaximalExtendedInterval F N I) {s : M}
    (hleft : IsBoundTo N (F I.leftEnd) s) (hright : IsBoundTo N (F I.rightEnd) s) :
    LipschitzWith K (replaceMaximal F I s) := by
  have hF0l : dist (F T.zero) (F T.endpoint) ≤ K * T.width :=
    (lipschitzWith_iff_of_thread.mp hF).1
  cases I with
  | inner a b hab =>
    rw [ExtendedInterval.leftEnd_inner] at hleft
    rw [ExtendedInterval.rightEnd_inner] at hright
    have heq_fn : replaceMaximal F (.inner a b hab) s = replaceInner F a b s := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · rw [replaceMaximal_of_mem hx, replaceInner_of_mem hx]
      · rw [replaceMaximal_of_not_mem hx, replaceInner_of_not_mem hx]
    rw [heq_fn]
    refine lipschitzWith_replaceInner hF hI.to_inner hleft hright ?_
    by_cases h0 : T.zero ∈ Set.Icc a b <;> by_cases hl : T.endpoint ∈ Set.Icc a b
    · rw [replaceInner_of_mem h0, replaceInner_of_mem hl, dist_self]
      exact mul_nonneg K.coe_nonneg T.width_pos.le
    · have ha0 : a = T.zero := le_antisymm h0.1 (T.zero_le a)
      rw [replaceInner_of_mem h0, replaceInner_of_not_mem hl]
      exact ((ha0 ▸ hleft).dist_le (not_mem_endpoint_of_maximal_inner hI ha0 hl)).trans hF0l
    · have hbl : b = T.endpoint := le_antisymm (T.le_endpoint b) hl.2
      rw [replaceInner_of_not_mem h0, replaceInner_of_mem hl, dist_comm]
      rw [dist_comm] at hF0l
      exact ((hbl ▸ hright).dist_le (not_mem_zero_of_maximal_inner hI hbl h0)).trans hF0l
    · rw [replaceInner_of_not_mem h0, replaceInner_of_not_mem hl]; exact hF0l
  | outer p q hpq =>
    rw [ExtendedInterval.leftEnd_outer] at hleft
    rw [ExtendedInterval.rightEnd_outer] at hright
    rw [lipschitzWith_iff_of_thread]
    refine ⟨by
      rw [replaceMaximal_of_mem (Or.inl (T.zero_le p)),
        replaceMaximal_of_mem (Or.inr (T.le_endpoint q)), dist_self]
      exact mul_nonneg K.coe_nonneg T.width_pos.le, ?_⟩
    suffices hle : ∀ u v : T.Point, u < v →
        dist (replaceMaximal F (.outer p q hpq) s u)
          (replaceMaximal F (.outer p q hpq) s v) ≤ K * (v.val - u.val) by
      intro x y
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hlt))]; exact hle x y hlt
      · simp
      · rw [dist_comm, abs_sub_comm, abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hgt))]
        exact hle y x hgt
    intro u v huv
    by_cases hu : u ∈ (ExtendedInterval.outer p q hpq).toSet <;>
      by_cases hv : v ∈ (ExtendedInterval.outer p q hpq).toSet
    · rw [replaceMaximal_of_mem hu, replaceMaximal_of_mem hv, dist_self]
      exact mul_nonneg K.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv.le))
    · rw [replaceMaximal_of_mem hu, replaceMaximal_of_not_mem hv]
      rw [ExtendedInterval.toSet_outer, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
        not_or, not_le, not_le] at hv
      have hup : u ≤ p := hu.resolve_right fun hqu ↦ not_lt_of_ge (hqu.trans huv.le) hv.2
      have hex : ∃ t ∈ Set.Ioc p v, F t ∉ N := by
        by_contra hno; push Not at hno
        have hsub : F '' (ExtendedInterval.outer v q hv.2).toSet ⊆ N := by
          rintro _ ⟨z, hz | hz, rfl⟩
          · exact (le_or_gt z p).elim (fun h ↦ hI.1 ⟨z, Or.inl h, rfl⟩) fun h ↦ hno z ⟨h, hz⟩
          · exact hI.1 ⟨z, Or.inr hz, rfl⟩
        have heq := hI.2 (.outer v q hv.2)
          (fun z hz ↦ hz.elim (fun h ↦ Or.inl (h.trans hv.1.le)) Or.inr) hsub
        have hvin : v ∈ (ExtendedInterval.outer p q hpq).toSet := heq ▸ Or.inl le_rfl
        exact hvin.elim (fun h ↦ not_lt_of_ge h hv.1) (fun h ↦ not_lt_of_ge h hv.2)
      exact (dist_bound_right_exit hF hleft hex).trans
        (by gcongr; exact RThread.Point.le_iff.mp hup)
    · rw [replaceMaximal_of_not_mem hu, replaceMaximal_of_mem hv]
      rw [ExtendedInterval.toSet_outer, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
        not_or, not_le, not_le] at hu
      have hqv : q ≤ v := hv.resolve_left fun hvp ↦ not_lt_of_ge (huv.le.trans hvp) hu.1
      have hex : ∃ t ∈ Set.Ico u q, F t ∉ N := by
        by_contra hno; push Not at hno
        have hsub : F '' (ExtendedInterval.outer p u hu.1).toSet ⊆ N := by
          rintro _ ⟨z, hz | hz, rfl⟩
          · exact hI.1 ⟨z, Or.inl hz, rfl⟩
          · exact (lt_or_ge z q).elim (fun h ↦ hno z ⟨hz, h⟩) fun h ↦ hI.1 ⟨z, Or.inr h, rfl⟩
        have heq := hI.2 (.outer p u hu.1)
          (fun z hz ↦ hz.elim Or.inl fun h ↦ Or.inr (hu.2.le.trans h)) hsub
        have huin : u ∈ (ExtendedInterval.outer p q hpq).toSet := heq ▸ Or.inr le_rfl
        exact huin.elim (fun h ↦ not_lt_of_ge h hu.1) (fun h ↦ not_lt_of_ge h hu.2)
      exact (dist_bound_left_exit hF hright hex).trans
        (by gcongr; exact RThread.Point.le_iff.mp hqv)
    · rw [replaceMaximal_of_not_mem hu, replaceMaximal_of_not_mem hv,
        ← abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp huv))]
      exact (lipschitzWith_iff_of_thread.mp hF).2 u v

/-- Counterexample to literal equality `‖F̂‖_Lip = ‖F‖_Lip` in `\label{maximalwithentryeqexit}`
(Section 3, line 825): on `ThreadingSpace (1 / 2) _ _`, there exist a fat Cantor thread `T`,
`N = Set.range (inclThread γ)`, a non-constant Lipschitz map `F` (`¬ LipschitzWith 0 F`), and a
maximal extended interval `I` whose extremes are bound to `anchorA` in `N`, such that
`replaceMaximal F I anchorA` is constant (`0`-Lipschitz). -/
theorem exists_replaceMaximal_strict_lt_lip :
    ∃ (γ : DeltaSeq) (K : ℝ≥0)
      (F : (fatThread γ (1 / 2) (by norm_num) (by norm_num)).Point →
        ThreadingSpace (1 / 2) (by norm_num) (by norm_num))
      (I : ExtendedInterval (fatThread γ (1 / 2) (by norm_num) (by norm_num))),
      LipschitzWith K F ∧ ¬ LipschitzWith 0 F ∧
        IsMaximalExtendedInterval F
          (Set.range (ThreadingSpace.inclThread (a := 1 / 2) (ha := by norm_num)
            (ha1 := by norm_num) γ)) I ∧
        IsBoundTo
          (Set.range (ThreadingSpace.inclThread (a := 1 / 2) (ha := by norm_num)
            (ha1 := by norm_num) γ))
          (F I.leftEnd) ThreadingSpace.anchorA ∧
        IsBoundTo
          (Set.range (ThreadingSpace.inclThread (a := 1 / 2) (ha := by norm_num)
            (ha1 := by norm_num) γ))
          (F I.rightEnd) ThreadingSpace.anchorA ∧
        LipschitzWith 0 (replaceMaximal F I ThreadingSpace.anchorA) := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨γ, hγ⟩ := DeltaSeq.exists_lt (by norm_num : (0 : ℝ) < 1 / 8)
  let T := fatThread γ (1 / 2) ha ha1
  have h18_ne : (fatThreadSet γ ∩ Set.Ioo (0 : ℝ) (1 / 8)).Nonempty := by
    by_cases ht : (1 / 16 : ℝ) ∈ fatThreadSet γ
    · exact ⟨1 / 16, ht, by norm_num, by norm_num⟩
    · have ht_u : (1 / 16 : ℝ) ∈ ⋃ i : ℕ, gapInterval γ i := by
        by_contra hnot; exact ht ⟨⟨by norm_num, by norm_num⟩, hnot⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht_u
      rw [gapInterval_def] at hi
      exact ⟨ratPos (gapIdx γ i), left_mem_fatThreadSet γ i,
        ratPos_pos (gapIdx γ i), by linarith [hi.1, hγ i]⟩
  obtain ⟨r, hr_mem, hr0, hr18⟩ := h18_ne
  let q : T.Point := ⟨r, hr_mem⟩
  let gL : T.Point := ⟨ratPos (gapIdx γ 0), left_mem_fatThreadSet γ 0⟩
  let gR : T.Point := ⟨ratPos (gapIdx γ 0) + γ.toFun 0, right_mem_fatThreadSet γ 0⟩
  have hgap : T.IsGap gL gR := (isGap_fatThread_iff gL gR).mpr ⟨0, rfl, rfl⟩
  let F : T.Point → ThreadingSpace (1 / 2) ha ha1 := fun x ↦
    if x ≤ gL then ThreadingSpace.anchorA else ThreadingSpace.inclThread γ q
  let K : ℝ≥0 := ⟨1 / (γ.toFun 0), by positivity [γ.pos 0]⟩
  have hqA : dist (ThreadingSpace.anchorA : ThreadingSpace (1 / 2) ha ha1)
      (ThreadingSpace.inclThread γ q) = r := by
    rw [dist_comm, ThreadingSpace.dist_inclThread_anchorA]; exact min_eq_left (by linarith)
  have h1_gt : ¬ (T.endpoint ≤ gL) :=
    not_le_of_gt (show ratPos (gapIdx γ 0) < 1 from ratPos_lt_one (gapIdx γ 0))
  have hF_lip : LipschitzWith K F := by
    rw [lipschitzWith_iff_of_thread]
    refine ⟨?_, fun x y ↦ ?_⟩
    · dsimp only [F]; rw [ite_eq_left (T.zero_le gL), ite_eq_right h1_gt, hqA, fatThread_width]
      have hpos : 0 < γ.toFun 0 := γ.pos 0; have hγ0 : γ.toFun 0 < 1 / 8 := hγ 0
      change r ≤ (1 / γ.toFun 0) * (1 / 2); rw [one_div_mul_eq_div, le_div_iff₀ hpos]; nlinarith
    · dsimp only [F]; split_ifs with hx hy hy
      · rw [dist_self]; positivity
      · have hgy : gR ≤ y := ((RThread.isGap_iff T gL gR).mp hgap).2 y |>.resolve_left hy
        rw [hqA]
        have habs : γ.toFun 0 ≤ |y.val - x.val| :=
          (by linarith [RThread.Point.le_iff.mp hx, RThread.Point.le_iff.mp hgy] :
            γ.toFun 0 ≤ y.val - x.val).trans (le_abs_self _)
        have hpos : 0 < γ.toFun 0 := γ.pos 0
        calc r ≤ 1 := by linarith
          _ = (1 / γ.toFun 0) * γ.toFun 0 := by field_simp
          _ ≤ (1 / γ.toFun 0) * |y.val - x.val| := by gcongr
      · have hgx : gR ≤ x := ((RThread.isGap_iff T gL gR).mp hgap).2 x |>.resolve_left hx
        rw [dist_comm, hqA]
        have habs : γ.toFun 0 ≤ |y.val - x.val| := by
          rw [abs_sub_comm]
          exact (by linarith [RThread.Point.le_iff.mp hy, RThread.Point.le_iff.mp hgx] :
            γ.toFun 0 ≤ x.val - y.val).trans (le_abs_self _)
        have hpos : 0 < γ.toFun 0 := γ.pos 0
        calc r ≤ 1 := by linarith
          _ = (1 / γ.toFun 0) * γ.toFun 0 := by field_simp
          _ ≤ (1 / γ.toFun 0) * |y.val - x.val| := by gcongr
      · rw [dist_self]; positivity
  have hF_not0 : ¬ LipschitzWith 0 F := fun h0 ↦ by
    have hd := h0.dist_le_mul T.zero T.endpoint
    simp only [NNReal.coe_zero, zero_mul] at hd
    dsimp only [F] at hd; rw [ite_eq_left (T.zero_le gL), ite_eq_right h1_gt, hqA] at hd; linarith
  let I : ExtendedInterval T := .inner T.zero T.endpoint T.zero_lt_endpoint.le
  have hI_univ : I.toSet = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ ⟨T.zero_le x, T.le_endpoint x⟩
  have hI_max : IsMaximalExtendedInterval F (Set.range (ThreadingSpace.inclThread
      (a := 1 / 2) (ha := ha) (ha1 := ha1) γ)) I := by
    refine ⟨?_, fun J hsub _ ↦ Set.Subset.antisymm (hI_univ ▸ Set.subset_univ _) hsub⟩
    rintro _ ⟨x, -, rfl⟩; dsimp only [F]; split_ifs
    exacts [⟨T.zero, ThreadingSpace.inclThread_zero γ⟩, ⟨q, rfl⟩]
  have hleft_bound : IsBoundTo (Set.range (ThreadingSpace.inclThread (a := 1 / 2)
      (ha := ha) (ha1 := ha1) γ)) (F I.leftEnd) ThreadingSpace.anchorA := by
    rw [show F I.leftEnd = ThreadingSpace.anchorA from ite_eq_left (T.zero_le gL)]
    exact IsBoundTo.self ⟨T.zero, ThreadingSpace.inclThread_zero γ⟩
  have hright_bound : IsBoundTo (Set.range (ThreadingSpace.inclThread (a := 1 / 2)
      (ha := ha) (ha1 := ha1) γ)) (F I.rightEnd) ThreadingSpace.anchorA := by
    rw [show F I.rightEnd = ThreadingSpace.inclThread γ q from ite_eq_right h1_gt,
      ThreadingSpace.isBoundTo_anchorA_iff, ThreadingSpace.dist_inclThread_anchorA,
      ThreadingSpace.dist_inclThread_anchorB,
      min_eq_left (by change r ≤ 1 - r + 1 / 2; linarith),
      min_eq_right (by change r + 1 / 2 ≤ 1 - r; linarith)]
    exact ⟨by change r < r + 1 / 2; linarith, by change r ≤ (1 - 1 / 2) / 2; linarith⟩
  have hrep0 : LipschitzWith 0 (replaceMaximal F I ThreadingSpace.anchorA) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [replaceMaximal_of_mem (hI_univ ▸ Set.mem_univ x),
        replaceMaximal_of_mem (hI_univ ▸ Set.mem_univ y), dist_self]; simp
  exact ⟨γ, K, F, I, hF_lip, hF_not0, hI_max, hleft_bound, hright_bound, hrep0⟩

/-- Euclidean segment Lipschitz bound for the two-anchor gap bridge `bridgeInner` on a maximal
inner interval `[a, b]_T`, using only inner-interval maximality (Section 4, lines 1260–1270 and
1320–1329). -/
theorem abs_bound_bridgeInner {K K' : ℝ≥0} (hKK' : K ≤ K') {F : T.Point → M}
    (hF : LipschitzWith K F) {N : Set M} {a b c d : T.Point}
    (hI : IsMaximalInnerInterval F N a b) (hac : a ≤ c) (hgap : T.IsGap c d) (hdb : d ≤ b)
    {x₀ y₀ : M} (ha : IsBoundTo N (F a) x₀) (hb : IsBoundTo N (F b) y₀)
    (hbridge : dist x₀ y₀ ≤ K' * (d.val - c.val)) (x y : T.Point) :
    dist (bridgeInner F a b c x₀ y₀ x) (bridgeInner F a b c x₀ y₀ y) ≤ K' * |y.val - x.val| := by
  have hF' : LipschitzWith K' F := hF.weaken hKK'
  suffices hle : ∀ u v : T.Point, u < v →
      dist (bridgeInner F a b c x₀ y₀ u) (bridgeInner F a b c x₀ y₀ v) ≤ K' * (v.val - u.val) by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hlt))]; exact hle x y hlt
    · simp
    · rw [dist_comm, abs_sub_comm, abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp hgt))]
      exact hle y x hgt
  intro u v huv
  by_cases hu : u ∈ Set.Icc a b <;> by_cases hv : v ∈ Set.Icc a b
  · by_cases huc : u ≤ c <;> by_cases hvc : v ≤ c
    · rw [bridgeInner_of_mem_le hu huc, bridgeInner_of_mem_le hv hvc, dist_self]
      exact mul_nonneg K'.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv.le))
    · have hdv : d ≤ v := ((RThread.isGap_iff T c d).mp hgap).2 v |>.resolve_left hvc
      rw [bridgeInner_of_mem_le hu huc, bridgeInner_of_mem_gt hv (lt_of_not_ge hvc)]
      exact hbridge.trans (mul_le_mul_of_nonneg_left
        (by linarith [RThread.Point.le_iff.mp huc, RThread.Point.le_iff.mp hdv]) K'.coe_nonneg)
    · exact absurd (huv.le.trans hvc) huc
    · rw [bridgeInner_of_mem_gt hu (lt_of_not_ge huc),
        bridgeInner_of_mem_gt hv (lt_of_not_ge hvc), dist_self]
      exact mul_nonneg K'.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv.le))
  · have hbv : b < v := by by_contra hle; exact hv ⟨hu.1.trans huv.le, le_of_not_gt hle⟩
    have hex : ∃ t ∈ Set.Ioc b v, F t ∉ N :=
      hI.2.2.2.elim (fun h ↦ absurd (T.le_endpoint v) (not_le_of_gt (h ▸ hbv))) (fun h ↦ h v hbv)
    have hyF : dist y₀ (F v) ≤ K' * (v.val - b.val) := dist_bound_right_exit hF' hb hex
    rw [bridgeInner_of_not_mem hv]
    by_cases huc : u ≤ c
    · rw [bridgeInner_of_mem_le hu huc]
      have hcd : d.val - c.val ≤ b.val - u.val := by
        linarith [RThread.Point.le_iff.mp huc, RThread.Point.le_iff.mp hdb]
      calc dist x₀ (F v) ≤ dist x₀ y₀ + dist y₀ (F v) := dist_triangle _ _ _
        _ ≤ K' * (d.val - c.val) + K' * (v.val - b.val) := add_le_add hbridge hyF
        _ ≤ K' * (b.val - u.val) + K' * (v.val - b.val) := by gcongr
        _ = K' * (v.val - u.val) := by ring
    · rw [bridgeInner_of_mem_gt hu (lt_of_not_ge huc)]
      exact hyF.trans (by gcongr; exact hu.2)
  · have hua : u < a := by by_contra hge; exact hu ⟨le_of_not_gt hge, huv.le.trans hv.2⟩
    have hex : ∃ t ∈ Set.Ico u a, F t ∉ N :=
      hI.2.2.1.elim (fun h ↦ absurd (T.zero_le u) (not_le_of_gt (h ▸ hua))) (fun h ↦ h u hua)
    have hFx : dist (F u) x₀ ≤ K' * (a.val - u.val) := dist_bound_left_exit hF' ha hex
    rw [bridgeInner_of_not_mem hu]
    by_cases hvc : v ≤ c
    · rw [bridgeInner_of_mem_le hv hvc]
      exact hFx.trans (by gcongr; exact hv.1)
    · have hdv : d ≤ v := ((RThread.isGap_iff T c d).mp hgap).2 v |>.resolve_left hvc
      rw [bridgeInner_of_mem_gt hv (lt_of_not_ge hvc)]
      have hcd : d.val - c.val ≤ v.val - a.val := by
        linarith [RThread.Point.le_iff.mp hac, RThread.Point.le_iff.mp hdv]
      calc dist (F u) y₀ ≤ dist (F u) x₀ + dist x₀ y₀ := dist_triangle _ _ _
        _ ≤ K' * (a.val - u.val) + K' * (d.val - c.val) := add_le_add hFx hbridge
        _ ≤ K' * (a.val - u.val) + K' * (v.val - a.val) := by gcongr
        _ = K' * (v.val - u.val) := by ring
  · rw [bridgeInner_of_not_mem hu, bridgeInner_of_not_mem hv,
      ← abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp huv))]
    exact (lipschitzWith_iff_of_thread.mp hF').2 u v

/-- Lipschitz bound for `bridgeInner` on a maximal inner interval `[a, b]_T` when the endpoint
distance satisfies `dist (bridgeInner F a b c x₀ y₀ T.zero) (bridgeInner F a b c x₀ y₀ T.endpoint)
≤ K' * T.width`. -/
theorem lipschitzWith_bridgeInner {K K' : ℝ≥0} (hKK' : K ≤ K') {F : T.Point → M}
    (hF : LipschitzWith K F) {N : Set M} {a b c d : T.Point}
    (hI : IsMaximalInnerInterval F N a b) (hac : a ≤ c) (hgap : T.IsGap c d) (hdb : d ≤ b)
    {x₀ y₀ : M} (ha : IsBoundTo N (F a) x₀) (hb : IsBoundTo N (F b) y₀)
    (hbridge : dist x₀ y₀ ≤ K' * (d.val - c.val))
    (h0l : dist (bridgeInner F a b c x₀ y₀ T.zero) (bridgeInner F a b c x₀ y₀ T.endpoint) ≤
      K' * T.width) :
    LipschitzWith K' (bridgeInner F a b c x₀ y₀) :=
  lipschitzWith_iff_of_thread.mpr
    ⟨h0l, abs_bound_bridgeInner hKK' hF hI hac hgap hdb ha hb hbridge⟩

/-- Lipschitz bound for `bridgeInner` on an inner maximal extended interval `[a, b]_T`, using the
endpoint bound `dist x₀ y₀ ≤ K' * T.width` only in the full-thread case `a = T.zero ∧ b =
T.endpoint`. -/
theorem lipschitzWith_bridgeMaximal {K K' : ℝ≥0} (hKK' : K ≤ K') {F : T.Point → M}
    (hF : LipschitzWith K F) {N : Set M} {a b c d : T.Point} {hab : a ≤ b}
    (hI : IsMaximalExtendedInterval F N (.inner a b hab))
    (hac : a ≤ c) (hgap : T.IsGap c d) (hdb : d ≤ b)
    {x₀ y₀ : M} (ha : IsBoundTo N (F a) x₀) (hb : IsBoundTo N (F b) y₀)
    (hbridge : dist x₀ y₀ ≤ K' * (d.val - c.val))
    (hfull : a = T.zero → b = T.endpoint → dist x₀ y₀ ≤ K' * T.width) :
    LipschitzWith K' (bridgeInner F a b c x₀ y₀) := by
  have hF0l : dist (F T.zero) (F T.endpoint) ≤ K' * T.width :=
    (lipschitzWith_iff_of_thread.mp (hF.weaken hKK')).1
  refine lipschitzWith_bridgeInner hKK' hF hI.to_inner hac hgap hdb ha hb hbridge ?_
  by_cases h0 : T.zero ∈ Set.Icc a b <;> by_cases hl : T.endpoint ∈ Set.Icc a b
  · have ha0 : a = T.zero := le_antisymm h0.1 (T.zero_le a)
    have hbl : b = T.endpoint := le_antisymm (T.le_endpoint b) hl.2
    rw [bridgeInner_of_mem_le h0 (T.zero_le c),
      bridgeInner_of_mem_gt hl (hgap.1.trans_le (T.le_endpoint d))]
    exact hfull ha0 hbl
  · have ha0 : a = T.zero := le_antisymm h0.1 (T.zero_le a)
    rw [bridgeInner_of_mem_le h0 (T.zero_le c), bridgeInner_of_not_mem hl]
    exact ((ha0 ▸ ha).dist_le (not_mem_endpoint_of_maximal_inner hI ha0 hl)).trans hF0l
  · have hbl : b = T.endpoint := le_antisymm (T.le_endpoint b) hl.2
    rw [bridgeInner_of_not_mem h0,
      bridgeInner_of_mem_gt hl (hgap.1.trans_le (T.le_endpoint d)), dist_comm]
    rw [dist_comm] at hF0l
    exact ((hbl ▸ hb).dist_le (not_mem_zero_of_maximal_inner hI hbl h0)).trans hF0l
  · rw [bridgeInner_of_not_mem h0, bridgeInner_of_not_mem hl]; exact hF0l

end MaximalIntervals

end Papers.arxiv_2206_10279
