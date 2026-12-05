module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kh. Galstyan, "About the continuity of
   one operation with convex compacts in finite-dimensional normed spaces", arXiv:2211.03847,
   https://arxiv.org/abs/2211.03847. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2211_03847.ThickeningIntersection

/-!
# Counterexamples on Non-Lipschitz Behavior and Necessity of Convexity

Formalizes the two illustrative counterexamples from Section 1 of A. Kh. Galstyan,
"About the continuity of one operation with convex compacts in finite-dimensional normed spaces"
(`arXiv:2211.03847`):

1. Even in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the map
   `r ↦ Metric.cthickening r A ∩ B` for convex compact sets `A` and `B` need not be
   `1`-Lipschitz (`not_lipschitzWith_one_thickeningInterCompacts`).
2. When `B` is compact but not convex, the map `r ↦ Metric.cthickening r A ∩ B` on
   `Set.Ici (compactSetDist A B)` can fail to be continuous
   (`not_continuous_thickeningInter_nonconvex`).

## Main declarations

* `Papers.arxiv_2211_03847.planePt`: embeds `(x, y) : ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2211_03847.counterexampleA`: the singleton convex body `{(-3, 0)}` in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2211_03847.counterexampleB`: the line-segment convex body connecting `(0, 0)`
  and `(4, 3)` in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2211_03847.not_lipschitzWith_one_thickeningInterCompacts`: proves that
  `thickeningInterCompacts counterexampleA counterexampleB` is not `1`-Lipschitz.
* `Papers.arxiv_2211_03847.nonconvexStepMap`: the thickening-intersection map for `A = {0}` and
  the non-convex compact set `B = {0, 1}` in `ℝ`.
* `Papers.arxiv_2211_03847.not_continuous_thickeningInter_nonconvex`: proves that
  `nonconvexStepMap` is discontinuous at `r = 1`.

## Source correspondence

* Figure 1 (`\label{Examp :image}`, `____________.tex`, lines 110–120):
  `not_lipschitzWith_one_thickeningInterCompacts`.
* Figure 2 (`\label{Examp2 :image}`, `____________.tex`, lines 121–130):
  `not_continuous_thickeningInter_nonconvex`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03847

open Set Metric TopologicalSpace

section EuclideanPlaneCounterexample

/-- Constructs a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma planePt_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [planePt, Real.dist_eq, sq_abs]

private lemma planePt_dist_nonneg (x₁ y₁ x₂ y₂ : ℝ) :
    0 ≤ dist (planePt x₁ y₁) (planePt x₂ y₂) :=
  dist_nonneg

/-- The singleton convex body `{(-3, 0)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def counterexampleA : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {planePt (-3) 0}
  convex' := convex_singleton _
  isCompact' := isCompact_singleton
  nonempty' := singleton_nonempty _

/-- The inclined line-segment convex body connecting `(0, 0)` and `(4, 3)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def counterexampleB : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := segment ℝ (planePt 0 0) (planePt 4 3)
  convex' := convex_segment _ _
  isCompact' := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  nonempty' := ⟨planePt 0 0, left_mem_segment ℝ _ _⟩

private lemma compactSetDist_counterexampleAB :
    compactSetDist (convexBodyToNonemptyCompacts counterexampleA)
      (convexBodyToNonemptyCompacts counterexampleB) = 3 := by
  refine le_antisymm ?_ ?_
  · have hdist3 : dist (planePt (-3) 0) (planePt 0 0) = 3 := by
      have hsq : dist (planePt (-3) 0) (planePt 0 0) ^ 2 = 3 ^ 2 := by
        rw [planePt_dist_sq]
        norm_num
      nlinarith [planePt_dist_nonneg (-3) 0 0 0]
    exact hdist3 ▸ compactSetDist_le_dist_of_mem
      (A := convexBodyToNonemptyCompacts counterexampleA)
      (B := convexBodyToNonemptyCompacts counterexampleB) rfl (left_mem_segment ℝ _ _)
  · obtain ⟨a, haA, b, hbB, hdist⟩ :=
      exists_mem_compactSetDist_eq (convexBodyToNonemptyCompacts counterexampleA)
        (convexBodyToNonemptyCompacts counterexampleB)
    have ha_eq : a = planePt (-3) 0 := haA
    subst ha_eq
    change b ∈ segment ℝ (planePt 0 0) (planePt 4 3) at hbB
    rw [segment_eq_image] at hbB
    rcases hbB with ⟨t, ht, rfl⟩
    have hpt : (1 - t) • planePt 0 0 + t • planePt 4 3 = planePt (4 * t) (3 * t) := by
      ext i
      fin_cases i <;> simp [planePt] <;> ring
    dsimp only at hdist
    rw [hpt] at hdist
    have hsq : dist (planePt (-3) 0) (planePt (4 * t) (3 * t)) ^ 2 =
        25 * t ^ 2 + 24 * t + 9 := by
      rw [planePt_dist_sq]
      ring
    have ht0 : 0 ≤ t := ht.1
    have hge9 : 3 ^ 2 ≤ dist (planePt (-3) 0) (planePt (4 * t) (3 * t)) ^ 2 := by
      nlinarith [sq_nonneg t]
    nlinarith [planePt_dist_nonneg (-3) 0 (4 * t) (3 * t)]

/-- Even in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the intersection map
`thickeningInterCompacts A B` for convex compact sets `A` and `B` need not be `1`-Lipschitz. -/
theorem not_lipschitzWith_one_thickeningInterCompacts :
    ¬ LipschitzWith 1 (thickeningInterCompacts counterexampleA counterexampleB) := by
  intro hlip
  have hr₀ : compactSetDist (convexBodyToNonemptyCompacts counterexampleA)
      (convexBodyToNonemptyCompacts counterexampleB) = 3 :=
    compactSetDist_counterexampleAB
  let r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts counterexampleA)
      (convexBodyToNonemptyCompacts counterexampleB)) := ⟨3, by rw [hr₀]; exact le_rfl⟩
  let r' : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts counterexampleA)
      (convexBodyToNonemptyCompacts counterexampleB)) := ⟨39 / 5, by rw [hr₀]; norm_num⟩
  have h_eq_r : (thickeningInterCompacts counterexampleA counterexampleB r :
      Set (EuclideanSpace ℝ (Fin 2))) = {planePt 0 0} := by
    rw [coe_thickeningInterCompacts]
    ext p
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hpA, hpB⟩
      have hpA' : Metric.infDist p (counterexampleA : Set (EuclideanSpace ℝ (Fin 2))) ≤ 3 :=
        (mem_cthickening_iff_infDist_le counterexampleA.nonempty (by norm_num)).1 hpA
      have hdist_p : dist (planePt (-3) 0) p ≤ 3 := by
        have h1 : Metric.infDist p {planePt (-3) 0} ≤ 3 := hpA'
        rwa [Metric.infDist_singleton, dist_comm] at h1
      change p ∈ segment ℝ (planePt 0 0) (planePt 4 3) at hpB
      rw [segment_eq_image] at hpB
      rcases hpB with ⟨t, ht, rfl⟩
      have hpt : (1 - t) • planePt 0 0 + t • planePt 4 3 = planePt (4 * t) (3 * t) := by
        ext i
        fin_cases i <;> simp [planePt] <;> ring
      dsimp only at hdist_p ⊢
      rw [hpt] at hdist_p ⊢
      have hsq : dist (planePt (-3) 0) (planePt (4 * t) (3 * t)) ^ 2 =
          25 * t ^ 2 + 24 * t + 9 := by
        rw [planePt_dist_sq]
        ring
      have ht0 : 0 ≤ t := ht.1
      have hle9 : dist (planePt (-3) 0) (planePt (4 * t) (3 * t)) ^ 2 ≤ 9 := by
        nlinarith [planePt_dist_nonneg (-3) 0 (4 * t) (3 * t)]
      have ht_zero : t = 0 := by
        nlinarith [sq_nonneg t]
      rw [ht_zero]
      ext i
      fin_cases i <;> simp [planePt]
    · rintro rfl
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      rw [mem_cthickening_iff_infDist_le counterexampleA.nonempty (by norm_num)]
      have hdist3 : dist (planePt (-3) 0) (planePt 0 0) = 3 := by
        have hsq : dist (planePt (-3) 0) (planePt 0 0) ^ 2 = 3 ^ 2 := by
          rw [planePt_dist_sq]
          norm_num
        nlinarith [planePt_dist_nonneg (-3) 0 0 0]
      change Metric.infDist (planePt 0 0) {planePt (-3) 0} ≤ 3
      rw [Metric.infDist_singleton, dist_comm, hdist3]
  have hp43_mem : planePt 4 3 ∈
      (thickeningInterCompacts counterexampleA counterexampleB r' :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_thickeningInterCompacts]
    refine ⟨?_, right_mem_segment ℝ _ _⟩
    rw [mem_cthickening_iff_infDist_le counterexampleA.nonempty (by norm_num)]
    have hdist_le : dist (planePt (-3) 0) (planePt 4 3) ≤ 39 / 5 := by
      have hsq : dist (planePt (-3) 0) (planePt 4 3) ^ 2 ≤ (39 / 5 : ℝ) ^ 2 := by
        rw [planePt_dist_sq]
        norm_num
      nlinarith [planePt_dist_nonneg (-3) 0 4 3]
    change Metric.infDist (planePt 4 3) {planePt (-3) 0} ≤ 39 / 5
    rw [Metric.infDist_singleton, dist_comm]
    exact hdist_le
  have hdist_ge5 : 5 ≤ dist (thickeningInterCompacts counterexampleA counterexampleB r')
      (thickeningInterCompacts counterexampleA counterexampleB r) := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, h_eq_r]
    have hfin : Metric.hausdorffEDist
        (thickeningInterCompacts counterexampleA counterexampleB r' :
          Set (EuclideanSpace ℝ (Fin 2))) {planePt 0 0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (thickeningInterCompacts counterexampleA counterexampleB r').nonempty
        (singleton_nonempty _)
        (thickeningInterCompacts counterexampleA counterexampleB r').isCompact.isBounded
        Bornology.isBounded_singleton
    have h5 : dist (planePt 4 3) (planePt 0 0) = 5 := by
      have hsq : dist (planePt 4 3) (planePt 0 0) ^ 2 = 5 ^ 2 := by
        rw [planePt_dist_sq]
        norm_num
      nlinarith [planePt_dist_nonneg 4 3 0 0]
    calc
      (5 : ℝ) = Metric.infDist (planePt 4 3) {planePt 0 0} := by
        rw [Metric.infDist_singleton, h5]
      _ ≤ Metric.hausdorffDist
            (thickeningInterCompacts counterexampleA counterexampleB r' :
              Set (EuclideanSpace ℝ (Fin 2))) {planePt 0 0} :=
          Metric.infDist_le_hausdorffDist_of_mem hp43_mem hfin
  have hlip_app := hlip.dist_le_mul r' r
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at hlip_app
  have hr_diff : |(r' : ℝ) - (r : ℝ)| = 24 / 5 := by
    simp only [r', r]
    norm_num
  rw [hr_diff] at hlip_app
  have h5_gt : (24 / 5 : ℝ) < 5 := by norm_num
  linarith

end EuclideanPlaneCounterexample

section NonConvexDiscontinuity

/-- The thickening-intersection map `r ↦ Metric.cthickening r {0} ∩ {0, 1}` on `Set.Ici 0`
in `ℝ`, where `{0, 1}` is compact but non-convex. -/
noncomputable def nonconvexStepMap (r : Set.Ici (0 : ℝ)) : NonemptyCompacts ℝ where
  carrier := Metric.cthickening (r : ℝ) ({(0 : ℝ)} : Set ℝ) ∩ ({(0 : ℝ), 1} : Set ℝ)
  isCompact' :=
    (isCompact_singleton.union isCompact_singleton).inter_left Metric.isClosed_cthickening
  nonempty' := by
    refine ⟨0, ?_, mem_insert 0 _⟩
    exact Metric.self_subset_cthickening ({(0 : ℝ)} : Set ℝ) rfl

private lemma nonconvexStepMap_of_lt_one {r : Set.Ici (0 : ℝ)} (hr : (r : ℝ) < 1) :
    (nonconvexStepMap r : Set ℝ) = {0} := by
  ext x
  change x ∈ Metric.cthickening (r : ℝ) ({(0 : ℝ)} : Set ℝ) ∩ ({(0 : ℝ), 1} : Set ℝ) ↔ x = 0
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx0, rfl | rfl⟩
    · rfl
    · have hle : Metric.infDist (1 : ℝ) {0} ≤ (r : ℝ) :=
        (mem_cthickening_iff_infDist_le (singleton_nonempty (0 : ℝ)) r.2).1 hx0
      rw [Metric.infDist_singleton, Real.dist_eq] at hle
      norm_num at hle
      linarith
  · rintro rfl
    exact ⟨Metric.self_subset_cthickening ({(0 : ℝ)} : Set ℝ) rfl, Or.inl rfl⟩

private lemma nonconvexStepMap_one :
    (nonconvexStepMap ⟨1, zero_le_one⟩ : Set ℝ) = {0, 1} := by
  ext x
  change x ∈ Metric.cthickening (1 : ℝ) ({(0 : ℝ)} : Set ℝ) ∩ ({(0 : ℝ), 1} : Set ℝ) ↔
    x ∈ ({(0 : ℝ), 1} : Set ℝ)
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro (rfl | rfl)
    · exact ⟨Metric.self_subset_cthickening ({(0 : ℝ)} : Set ℝ) rfl, Or.inl rfl⟩
    · refine ⟨?_, Or.inr rfl⟩
      rw [mem_cthickening_iff_infDist_le (singleton_nonempty (0 : ℝ)) zero_le_one,
        Metric.infDist_singleton, Real.dist_eq]
      norm_num

/-- Convexity of both sets is essential: for the convex compact set `A = {0}` and the non-convex
compact set `B = {0, 1}` in `ℝ`, the map `r ↦ Metric.cthickening r A ∩ B` on `Set.Ici 0` is
discontinuous at `r = 1`. -/
theorem not_continuous_thickeningInter_nonconvex :
    ¬ Continuous nonconvexStepMap := by
  intro hcont
  have hcontAt := hcont.continuousAt (x := ⟨1, zero_le_one⟩)
  rw [Metric.continuousAt_iff] at hcontAt
  obtain ⟨δ, hδ_pos, hδ⟩ := hcontAt (1 / 2) (by norm_num)
  set t : ℝ := max 0 (1 - δ / 2)
  have ht_nonneg : 0 ≤ t := le_max_left 0 _
  have ht_lt_one : t < 1 := max_lt zero_lt_one (by linarith)
  have ht_dist : dist (⟨t, ht_nonneg⟩ : Set.Ici (0 : ℝ)) ⟨1, zero_le_one⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_one), neg_sub]
    have : 1 - δ / 2 ≤ t := le_max_right 0 _
    linarith
  have hstep := hδ ht_dist
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, nonconvexStepMap_of_lt_one ht_lt_one,
    nonconvexStepMap_one] at hstep
  have hfin' : Metric.hausdorffEDist ({(0 : ℝ), 1} : Set ℝ) {0} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (insert_nonempty 0 {1}) (singleton_nonempty 0)
      (Bornology.isBounded_singleton.union Bornology.isBounded_singleton)
      Bornology.isBounded_singleton
  have hge1 : (1 : ℝ) ≤ Metric.hausdorffDist ({(0 : ℝ)} : Set ℝ) {0, 1} := by
    rw [Metric.hausdorffDist_comm]
    calc
      (1 : ℝ) = Metric.infDist (1 : ℝ) {0} := by
        rw [Metric.infDist_singleton, Real.dist_eq]
        norm_num
      _ ≤ Metric.hausdorffDist ({(0 : ℝ), 1} : Set ℝ) {0} :=
          Metric.infDist_le_hausdorffDist_of_mem (mem_insert_of_mem 0 rfl) hfin'
  linarith

end NonConvexDiscontinuity

end Papers.arxiv_2211_03847
