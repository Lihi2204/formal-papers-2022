module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Performative.Sensitivity
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Preliminaries and Core Foundations for Geometrically Decaying Performative Prediction

This module formalizes the mathematical preliminaries, standing assumptions, geometric-decay
transition dynamics, Kantorovich–Rubinstein expectation bounds, and Miller–Perdomo–Zrnic strong
convexity and unique optimality of performative risk for decision-dependent risk minimization in
geometrically decaying dynamic environments, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.projSet`: Euclidean metric projection onto `X : Set E`, with
  membership, variational inequality, `1`-Lipschitz continuity, three-point quadratic contraction
  (`half_norm_projSet_sub_sq_le`), and fixed-point optimality (`projSet_sub_smul_eq_self_iff`).
- `Papers.arxiv_2204_08281.IsDecisionSet`: closed convex decision sets sandwiched between
  `r B ⊆ X ⊆ R B` (`0 < r`, `0 < R`), compactness, and `(1 - δ) • X` feasibility API.
- `Papers.arxiv_2204_08281.IsFiniteFirstMomentProb`, `Papers.arxiv_2204_08281.wasserstein1`,
  `Papers.arxiv_2204_08281.maxWasserstein1`: probability measures with finite first moments,
  `1`-Wasserstein distance, KR duality (`wasserstein1_eq_sSup_lipschitzWith_one`), scalar and
  Hilbert-space expectation bounds, and worst-case initial discrepancy `W̄(p₀)`.
- `Papers.arxiv_2204_08281.expectedLoss`, `Papers.arxiv_2204_08281.performativeRisk`,
  `Papers.arxiv_2204_08281.IsPerformativelyOptimal`, `Papers.arxiv_2204_08281.transitionStep`,
  `Papers.arxiv_2204_08281.transitionIter`: performative risk, performative optimality, and
  `n`-step geometric-decay measure transitions `p ↦ λ^n p + (1 - λ^n) D(x)`.
- `Papers.arxiv_2204_08281.jointLoss`, `Papers.arxiv_2204_08281.gradX`,
  `Papers.arxiv_2204_08281.gradZ`, `Papers.arxiv_2204_08281.StandingAssumptions`,
  `Papers.arxiv_2204_08281.IsMixtureDominant`, `Papers.arxiv_2204_08281.performativeOpt`,
  `Papers.arxiv_2204_08281.strongConvexOn_performativeRisk`,
  `Papers.arxiv_2204_08281.IsSmoothPerformativeRisk`: standing assumptions, `(ξ - 2 γ β)`-strong
  convexity, unique performative optimum, and `C^2` smoothness.

## Source correspondence

- Section 2 (`prelims.tex:7–36`, `55–80`): `projSet`, `IsDecisionSet`, `IsFiniteFirstMomentProb`,
  `wasserstein1`, `wasserstein1_eq_sSup_lipschitzWith_one`, `expectedLoss`, `performativeRisk`,
  `IsPerformativelyOptimal`, `transitionStep`, `transitionIter`, `StandingAssumptions`,
  `IsMixtureDominant`, `strongConvexOn_performativeRisk`, `performativeOpt`,
  `IsSmoothPerformativeRisk`.
- Section 3.1 (`results_empirical.tex:47`) & Appendix A, Lemma 5 (`2022aaai_final.tex:194–199`):
  `maxWasserstein1`, `norm_integral_sub_integral_le_mul_wasserstein1`,
  `norm_expectation_sub_le_mul_wasserstein1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. Euclidean metric projection `projSet` -/

section ProjSet

/-- Euclidean metric projection of `y : E` onto `X : Set E`, selecting a nearest point in
`VariationalAnalysis.nearestPts X y` when one exists and returning `y` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def projSet {E : Type*} [PseudoMetricSpace E]
    (X : Set E) (y : E) : E :=
  @dite _ (VariationalAnalysis.nearestPts X y).Nonempty (Classical.propDecidable _)
    (fun h ↦ h.some) (fun _ ↦ y)

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def {E : Type*} [PseudoMetricSpace E]
    (X : Set E) (y : E) :
    projSet X y = @dite _ (VariationalAnalysis.nearestPts X y).Nonempty (Classical.propDecidable _)
      (fun h ↦ h.some) (fun _ ↦ y) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a nonempty closed convex subset `X` of a real Hilbert space, `projSet X y` belongs to
`VariationalAnalysis.nearestPts X y`. -/
theorem projSet_mem_nearestPts {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) (y : E) : projSet X y ∈ VariationalAnalysis.nearestPts X y := by
  have hne : (VariationalAnalysis.nearestPts X y).Nonempty :=
    (VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hXne hXcl hXconv y).exists
  rw [projSet_def, dite_eq_left hne]; exact hne.some_mem

/-- `projSet X` is a metric projection selector onto any nonempty closed convex set `X`. -/
theorem isMetricProj_projSet {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) : VariationalAnalysis.IsMetricProj X (projSet X) :=
  fun y ↦ projSet_mem_nearestPts hXne hXcl hXconv y

/-- On a nonempty closed convex set `X`, `projSet X y ∈ X` for every `y : E`. -/
theorem projSet_mem {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (y : E) : projSet X y ∈ X := (isMetricProj_projSet hXne hXcl hXconv).apply_mem y

/-- Distance-minimization property `‖projSet X y - y‖ ≤ ‖x - y‖` for all `x ∈ X`. -/
theorem norm_projSet_sub_le {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) (y : E) {x : E} (hx : x ∈ X) : ‖projSet X y - y‖ ≤ ‖x - y‖ := by
  have hd := (isMetricProj_projSet hXne hXcl hXconv).dist_le y hx
  rwa [dist_comm y (projSet X y), dist_comm y x, dist_eq_norm, dist_eq_norm] at hd

/-- `projSet X y` minimizes `x ↦ ‖x - y‖` over `X`. -/
theorem isMinOn_norm_sub_projSet {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) (y : E) : IsMinOn (fun x ↦ ‖x - y‖) X (projSet X y) :=
  fun _ hx ↦ norm_projSet_sub_le hXne hXcl hXconv y hx

/-- Uniqueness of Euclidean projection: any `p ∈ X` minimizing `x ↦ ‖x - y‖` equals `projSet X y`.
-/
theorem eq_projSet_of_isMinOn_norm_sub {X : Set E} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {y p : E} (hp : p ∈ X) (hmin : IsMinOn (fun x ↦ ‖x - y‖) X p) : p = projSet X y :=
  VariationalAnalysis.subsingleton_nearestPts_of_convex hXconv y
    (VariationalAnalysis.mem_nearestPts_iff.mpr ⟨hp, fun z hz ↦ by
      rw [dist_comm y p, dist_comm y z, dist_eq_norm, dist_eq_norm]; exact hmin hz⟩)
    (projSet_mem_nearestPts ⟨p, hp⟩ hXcl hXconv y)

/-- Obtuse-angle variational inequality `⟪y - projSet X y, x - projSet X y⟫_ℝ ≤ 0` for `x ∈ X`. -/
theorem inner_sub_projSet_le_zero {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) (y : E) {x : E} (hx : x ∈ X) :
    ⟪y - projSet X y, x - projSet X y⟫_ℝ ≤ 0 :=
  ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hXconv).mp
    (projSet_mem_nearestPts hXne hXcl hXconv y)).2 x hx

/-- Every point `x ∈ X` is fixed by `projSet X`. -/
theorem projSet_eq_self_of_mem {F : Type*} [MetricSpace F]
    {X : Set F} {x : F} (hx : x ∈ X) : projSet X x = x := by
  have hsing := VariationalAnalysis.nearestPts_eq_singleton_of_mem hx
  have hne : (VariationalAnalysis.nearestPts X x).Nonempty := hsing ▸ singleton_nonempty x
  exact mem_singleton_iff.mp (hsing ▸ (by rw [projSet_def, dite_eq_left hne]; exact hne.some_mem))

/-- `projSet X` is `1`-Lipschitz on a nonempty closed convex subset `X` of a real Hilbert space. -/
theorem lipschitzWith_one_projSet {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) : LipschitzWith 1 (projSet X) :=
  (isMetricProj_projSet hXne hXcl hXconv).lipschitzWith_one_of_convex hXconv

/-- Nonexpansiveness bound `‖projSet X y₁ - projSet X y₂‖ ≤ ‖y₁ - y₂‖`. -/
theorem norm_projSet_sub_projSet_le {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) (y₁ y₂ : E) : ‖projSet X y₁ - projSet X y₂‖ ≤ ‖y₁ - y₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_projSet hXne hXcl hXconv).dist_le_mul y₁ y₂

/-- Continuity of `projSet X` on a nonempty closed convex subset `X` of a real Hilbert space. -/
theorem continuous_projSet {X : Set E} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) : Continuous (projSet X) :=
  (lipschitzWith_one_projSet hXne hXcl hXconv).continuous

/-- Borel measurability of `projSet X` on a nonempty closed convex subset `X` of a Hilbert space. -/
theorem measurable_projSet [MeasurableSpace E] [BorelSpace E] {X : Set E} (hXne : X.Nonempty)
    (hXcl : IsClosed X) (hXconv : Convex ℝ X) : Measurable (projSet X) :=
  (continuous_projSet hXne hXcl hXconv).measurable

/-- Three-point quadratic contraction for Euclidean projection onto a closed convex set `X`:
`(1 / 2) * ‖projSet X y - x‖ ^ 2 ≤ (1 / 2) * ‖y - x‖ ^ 2 - (1 / 2) * ‖y - projSet X y‖ ^ 2`. -/
theorem half_norm_projSet_sub_sq_le {X : Set E} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (y : E) {x : E} (hx : x ∈ X) :
    (1 / 2 : ℝ) * ‖projSet X y - x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖y - projSet X y‖ ^ 2 := by
  set p := projSet X y
  have hvi := inner_sub_projSet_le_zero ⟨x, hx⟩ hXcl hXconv y hx
  have hexp : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - x⟫_ℝ + ‖p - x‖ ^ 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real]
  have hneg : ⟪y - p, p - x⟫_ℝ = -⟪y - p, x - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- Projected-gradient fixed-point optimality characterization: for `x ∈ X` and `0 < η`,
`projSet X (x - η • g) = x` if and only if `Performative.IsFirstOrderOptimalOn X (fun _ ↦ g) x`. -/
theorem projSet_sub_smul_eq_self_iff {X : Set E} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {x g : E} {η : ℝ} (hx : x ∈ X) (hη : 0 < η) :
    projSet X (x - η • g) = x ↔ Performative.IsFirstOrderOptimalOn X (fun _ ↦ g) x := by
  rw [Performative.isFirstOrderOptimalOn_iff]
  refine ⟨fun heq ↦ ⟨hx, fun z hz ↦ ?_⟩, fun ⟨_, hopt⟩ ↦ ?_⟩
  · have hvi := inner_sub_projSet_le_zero ⟨x, hx⟩ hXcl hXconv (x - η • g) hz
    rw [heq, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hvi
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ η * ⟪g, z - x⟫_ℝ) hη
  · exact (VariationalAnalysis.subsingleton_nearestPts_of_convex hXconv (x - η • g)
      ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hXconv).mpr ⟨hx,
        fun z hz ↦ by
          rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
          linarith [mul_nonneg hη.le (hopt z hz)]⟩)
      (projSet_mem_nearestPts ⟨x, hx⟩ hXcl hXconv (x - η • g))).symm

end ProjSet

/-! ### 2. Decision set `IsDecisionSet` -/

section DecisionSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `X : Set E` is closed and convex with `0 < r`, `0 < R`, and
`Metric.closedBall 0 r ⊆ X ⊆ Metric.closedBall 0 R`. -/
@[nolint defsWithUnderscore]
def IsDecisionSet (X : Set E) (r R : ℝ) : Prop :=
  IsClosed X ∧ Convex ℝ X ∧ 0 < r ∧ 0 < R ∧
    Metric.closedBall (0 : E) r ⊆ X ∧ X ⊆ Metric.closedBall (0 : E) R

/-- Definitional unfolding of `IsDecisionSet`. -/
theorem isDecisionSet_def (X : Set E) (r R : ℝ) :
    IsDecisionSet X r R = (IsClosed X ∧ Convex ℝ X ∧ 0 < r ∧ 0 < R ∧
      Metric.closedBall (0 : E) r ⊆ X ∧ X ⊆ Metric.closedBall (0 : E) R) := by rfl

/-- Equivalence characterization of `IsDecisionSet`. -/
@[simp, grind =]
theorem isDecisionSet_iff {X : Set E} {r R : ℝ} :
    IsDecisionSet X r R ↔ IsClosed X ∧ Convex ℝ X ∧ 0 < r ∧ 0 < R ∧
      Metric.closedBall (0 : E) r ⊆ X ∧ X ⊆ Metric.closedBall (0 : E) R := by rfl

section GeneralNormed

variable {X : Set E} {r R : ℝ}

/-- A decision set is closed. -/
theorem IsDecisionSet.isClosed (hX : IsDecisionSet X r R) : IsClosed X := hX.1

/-- A decision set is convex. -/
theorem IsDecisionSet.convex (hX : IsDecisionSet X r R) : Convex ℝ X := hX.2.1

/-- Inner radius positivity `0 < r`. -/
theorem IsDecisionSet.r_pos (hX : IsDecisionSet X r R) : 0 < r := hX.2.2.1

/-- Outer radius positivity `0 < R`. -/
theorem IsDecisionSet.R_pos (hX : IsDecisionSet X r R) : 0 < R := hX.2.2.2.1

/-- Inner closed-ball inclusion `Metric.closedBall 0 r ⊆ X`. -/
theorem IsDecisionSet.closedBall_subset (hX : IsDecisionSet X r R) :
    Metric.closedBall (0 : E) r ⊆ X := hX.2.2.2.2.1

/-- Outer closed-ball inclusion `X ⊆ Metric.closedBall 0 R`. -/
theorem IsDecisionSet.subset_closedBall (hX : IsDecisionSet X r R) :
    X ⊆ Metric.closedBall (0 : E) R := hX.2.2.2.2.2

/-- Every decision set contains the origin `0`. -/
theorem IsDecisionSet.zero_mem (hX : IsDecisionSet X r R) : (0 : E) ∈ X :=
  hX.closedBall_subset (Metric.mem_closedBall_self hX.r_pos.le)

/-- Every decision set is nonempty. -/
theorem IsDecisionSet.nonempty (hX : IsDecisionSet X r R) : X.Nonempty := ⟨0, hX.zero_mem⟩

/-- Every point `x ∈ X` of a decision set has norm at most `R`. -/
theorem IsDecisionSet.norm_le (hX : IsDecisionSet X r R) {x : E} (hx : x ∈ X) : ‖x‖ ≤ R := by
  simpa [Metric.mem_closedBall, dist_zero_right] using hX.subset_closedBall hx

/-- Any two points `x, y ∈ X` of a decision set lie at distance at most `2 * R`. -/
theorem IsDecisionSet.norm_sub_le_two_mul (hX : IsDecisionSet X r R) {x y : E} (hx : x ∈ X)
    (hy : y ∈ X) : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hX.norm_le hx, hX.norm_le hy]

/-- On a nontrivial normed space, `r ≤ R` for any `IsDecisionSet X r R`. -/
theorem IsDecisionSet.r_le_R [Nontrivial E] (hX : IsDecisionSet X r R) : r ≤ R := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_norm : ‖(r / ‖v‖) • v‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hX.r_pos.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  exact hu_norm ▸ hX.norm_le (hX.closedBall_subset (by simp [Metric.mem_closedBall, hu_norm]))

/-- In a proper normed space, any decision set `X` is compact. -/
theorem IsDecisionSet.isCompact [ProperSpace E] (hX : IsDecisionSet X r R) : IsCompact X :=
  (isCompact_closedBall (0 : E) R).of_isClosed_subset hX.isClosed hX.subset_closedBall

/-- Closedness of `(1 - δ) • X` for any `δ : ℝ`. -/
theorem IsDecisionSet.isClosed_one_sub_smul (hX : IsDecisionSet X r R) (δ : ℝ) :
    IsClosed ((1 - δ) • X) := by
  by_cases h0 : 1 - δ = 0
  · rw [h0, zero_smul_set hX.nonempty]; exact isClosed_singleton
  · exact (Homeomorph.smulOfNeZero (1 - δ) h0).isClosed_image.mpr hX.isClosed

/-- Convexity of `(1 - δ) • X` for any `δ : ℝ`. -/
theorem IsDecisionSet.convex_one_sub_smul (hX : IsDecisionSet X r R) (δ : ℝ) :
    Convex ℝ ((1 - δ) • X) := hX.convex.smul (1 - δ)

/-- The origin belongs to `(1 - δ) • X` for every `δ : ℝ`. -/
theorem IsDecisionSet.zero_mem_one_sub_smul (hX : IsDecisionSet X r R) (δ : ℝ) :
    (0 : E) ∈ (1 - δ) • X := ⟨0, hX.zero_mem, smul_zero (1 - δ)⟩

/-- Nonemptiness of `(1 - δ) • X` for every `δ : ℝ`. -/
theorem IsDecisionSet.one_sub_smul_nonempty (hX : IsDecisionSet X r R) (δ : ℝ) :
    ((1 - δ) • X).Nonempty := ⟨0, hX.zero_mem_one_sub_smul δ⟩

/-- Shrunk-set inclusion `(1 - δ) • X ⊆ X` for `0 ≤ δ ≤ 1`. -/
theorem IsDecisionSet.one_sub_smul_subset (hX : IsDecisionSet X r R) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) : (1 - δ) • X ⊆ X := fun _ ⟨_, hy, h⟩ ↦
  h ▸ by simpa using hX.convex hy hX.zero_mem (sub_nonneg.mpr hδ₁) hδ₀ (sub_add_cancel 1 δ)

/-- Feasibility `x + δ • v ∈ X` when `x ∈ (1 - δ) • X`, `0 ≤ δ ≤ 1`, and `v ∈ closedBall 0 r`. -/
theorem IsDecisionSet.add_smul_mem_of_le_r (hX : IsDecisionSet X r R) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) {x v : E} (hx : x ∈ (1 - δ) • X) (hv : v ∈ Metric.closedBall (0 : E) r) :
    x + δ • v ∈ X := by
  rcases hx with ⟨y, hy, rfl⟩
  exact hX.convex hy (hX.closedBall_subset hv) (sub_nonneg.mpr hδ₁) hδ₀ (sub_add_cancel 1 δ)

/-- Feasibility `x + δ • v ∈ X` when `1 ≤ r`, `0 ≤ δ ≤ 1`, `x ∈ (1 - δ) • X`, `v ∈ closedBall 0 1`.
-/
theorem IsDecisionSet.add_smul_mem_of_one_le_r (hX : IsDecisionSet X r R) (hr : 1 ≤ r) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {x v : E} (hx : x ∈ (1 - δ) • X)
    (hv : v ∈ Metric.closedBall (0 : E) 1) : x + δ • v ∈ X :=
  hX.add_smul_mem_of_le_r hδ₀ hδ₁ hx (Metric.closedBall_subset_closedBall hr hv)

/-- Feasibility `x + δ • v ∈ X` for arbitrary `r > 0` when `x ∈ (1 - δ / r) • X`, `0 ≤ δ ≤ r`, and
`v ∈ Metric.closedBall 0 1`. -/
theorem IsDecisionSet.add_smul_mem_of_div_r (hX : IsDecisionSet X r R) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδr : δ ≤ r) {x v : E} (hx : x ∈ (1 - δ / r) • X) (hv : v ∈ Metric.closedBall (0 : E) 1) :
    x + δ • v ∈ X := by
  rcases hx with ⟨y, hy, rfl⟩
  have hrv : r • v ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hX.r_pos.le]
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact mul_le_of_le_one_right hX.r_pos.le hv
  have hconv := hX.convex hy (hX.closedBall_subset hrv)
    (sub_nonneg.mpr ((div_le_one hX.r_pos).mpr hδr)) (div_nonneg hδ₀ hX.r_pos.le)
    (sub_add_cancel 1 (δ / r))
  rwa [smul_smul, div_mul_cancel₀ δ hX.r_pos.ne'] at hconv

end GeneralNormed

end DecisionSet

/-! ### 3. Finite-first-moment probability measures, `wasserstein1`, KR duality, and Lemma 5 -/

section Wasserstein1

section MetricDefs

variable {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]

/-- Predicate asserting that `μ : Measure Z` is a probability measure with finite first moment. -/
@[nolint defsWithUnderscore]
def IsFiniteFirstMomentProb (μ : Measure Z) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ

/-- Definitional unfolding of `IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb_def (μ : Measure Z) :
    IsFiniteFirstMomentProb μ = (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ) := by rfl

/-- Equivalence characterization of `IsFiniteFirstMomentProb`. -/
@[simp, grind =]
theorem isFiniteFirstMomentProb_iff {μ : Measure Z} :
    IsFiniteFirstMomentProb μ ↔ IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ := by rfl

/-- Probability-measure extractor for `IsFiniteFirstMomentProb`. -/
theorem IsFiniteFirstMomentProb.isProbabilityMeasure {μ : Measure Z}
    (hμ : IsFiniteFirstMomentProb μ) : IsProbabilityMeasure μ := hμ.1

/-- Finite-first-moment extractor for `IsFiniteFirstMomentProb`. -/
theorem IsFiniteFirstMomentProb.hasFiniteMoment {μ : Measure Z}
    (hμ : IsFiniteFirstMomentProb μ) : TauCeti.HasFiniteMoment 1 μ := hμ.2

/-- Equivalence with the paper's integrability condition `∃ z', E_{z ~ μ}[d(z, z')] < ∞`. -/
theorem isFiniteFirstMomentProb_iff_exists_integrable_dist {μ : Measure Z} :
    IsFiniteFirstMomentProb μ ↔
      IsProbabilityMeasure μ ∧ ∃ z' : Z, Integrable (fun z ↦ dist z z') μ := by
  rw [isFiniteFirstMomentProb_iff, TauCeti.hasFiniteMoment_def]
  refine and_congr_right fun _ ↦ exists_congr fun z' ↦ ?_
  rw [← memLp_dist_iff_memLp_edist, memLp_one_iff_integrable]

/-- Every Dirac measure has total mass `1` and finite first moment. -/
theorem isFiniteFirstMomentProb_dirac [OpensMeasurableSpace Z] (z₀ : Z) :
    IsFiniteFirstMomentProb (Measure.dirac z₀) :=
  ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 1 z₀⟩

/-- Any real-valued `L`-Lipschitz function is integrable against `IsFiniteFirstMomentProb`. -/
theorem IsFiniteFirstMomentProb.integrable_of_lipschitz [OpensMeasurableSpace Z] {μ : Measure Z}
    (hμ : IsFiniteFirstMomentProb μ) {L : ℝ} {f : Z → ℝ}
    (hf : ∀ z₁ z₂ : Z, |f z₁ - f z₂| ≤ L * dist z₁ z₂) : Integrable f μ := by
  have _ : IsProbabilityMeasure μ := hμ.1
  let K : ℝ≥0 := ⟨max L 0, le_max_right L 0⟩
  exact hμ.2.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := K) fun z₁ z₂ ↦ by
    rw [Real.dist_eq]
    exact (hf z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) dist_nonneg))

/-- Any `AEStronglyMeasurable` `L`-Lipschitz map into a normed group is Bochner integrable against
`IsFiniteFirstMomentProb`. -/
theorem IsFiniteFirstMomentProb.integrable_normed_of_lipschitz {F : Type*}
    [NormedAddCommGroup F] {μ : Measure Z} (hμ : IsFiniteFirstMomentProb μ) {L : ℝ} {f : Z → F}
    (hmeas : AEStronglyMeasurable f μ) (hf : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ L * dist z₁ z₂) :
    Integrable f μ := by
  have _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨z₀, hz₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ.2
  have hdist : Integrable (fun z ↦ dist z z₀) μ :=
    memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr hz₀)
  refine ((integrable_const ‖f z₀‖).add (hdist.const_mul (max L 0))).mono' hmeas
    (.of_forall fun z ↦ (norm_le_insert' (f z) (f z₀)).trans
      (add_le_add_right ((hf z z₀).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) dist_nonneg)) _))

/-- Real-valued `1`-Wasserstein distance `(TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def wasserstein1 (μ ν : Measure Z) : ℝ :=
  (TauCeti.wassersteinEDist 1 μ ν).toReal

/-- Definitional unfolding of `wasserstein1`. -/
theorem wasserstein1_def (μ ν : Measure Z) :
    wasserstein1 μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by rfl

/-- Finiteness of `wassersteinEDist 1 μ ν` between `IsFiniteFirstMomentProb` measures. -/
theorem wassersteinEDist_one_ne_top {μ ν : Measure Z}
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hμ : IsFiniteFirstMomentProb μ)
    (hν : IsFiniteFirstMomentProb ν) : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
  have _ := hμ.1; have _ := hν.1
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ.2).mp hν.2

/-- Round-trip `ENNReal.ofReal (wasserstein1 μ ν) = TauCeti.wassersteinEDist 1 μ ν`. -/
theorem ofReal_wasserstein1 {μ ν : Measure Z} (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hμ : IsFiniteFirstMomentProb μ) (hν : IsFiniteFirstMomentProb ν) :
    ENNReal.ofReal (wasserstein1 μ ν) = TauCeti.wassersteinEDist 1 μ ν :=
  ENNReal.ofReal_toReal (wassersteinEDist_one_ne_top hd hμ hν)

/-- Nonnegativity `0 ≤ wasserstein1 μ ν`. -/
theorem wasserstein1_nonneg (μ ν : Measure Z) : 0 ≤ wasserstein1 μ ν := ENNReal.toReal_nonneg

/-- `wasserstein1 μ μ = 0` when `edist` is jointly measurable. -/
theorem wasserstein1_self_of_measurable_edist (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (μ : Measure Z) : wasserstein1 μ μ = 0 := by
  simp [wasserstein1_def, TauCeti.wassersteinEDist_self_of_measurable_edist hd]

/-- `wasserstein1 μ μ = 0` on spaces with measurable diagonal. -/
@[simp]
theorem wasserstein1_self [MeasurableEq Z] (μ : Measure Z) : wasserstein1 μ μ = 0 := by
  simp [wasserstein1_def]

/-- Symmetry `wasserstein1 μ ν = wasserstein1 ν μ` when `edist` is jointly measurable. -/
theorem wasserstein1_comm_of_measurable_edist (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (μ ν : Measure Z) : wasserstein1 μ ν = wasserstein1 ν μ := by
  rw [wasserstein1_def, wasserstein1_def, TauCeti.wassersteinEDist_comm hd 1 μ ν]

/-- Symmetry `wasserstein1 μ ν = wasserstein1 ν μ` on second-countable spaces. -/
theorem wasserstein1_comm [OpensMeasurableSpace Z] [SecondCountableTopology Z] (μ ν : Measure Z) :
    wasserstein1 μ ν = wasserstein1 ν μ :=
  wasserstein1_comm_of_measurable_edist measurable_edist μ ν

/-- Triangle inequality for `wasserstein1` among `IsFiniteFirstMomentProb` measures on a
second-countable standard Borel pseudometric space. -/
theorem wasserstein1_triangle [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    [StandardBorelSpace Z] {μ ν ρ : Measure Z} (hμ : IsFiniteFirstMomentProb μ)
    (hν : IsFiniteFirstMomentProb ν) (hρ : IsFiniteFirstMomentProb ρ) :
    wasserstein1 μ ρ ≤ wasserstein1 μ ν + wasserstein1 ν ρ := by
  have _ := hν.1
  have h1 := wassersteinEDist_one_ne_top measurable_edist hμ hν
  have h2 := wassersteinEDist_one_ne_top measurable_edist hν hρ
  rw [wasserstein1_def, wasserstein1_def, wasserstein1_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ ν ρ)

/-- Exact Dirac identity `wasserstein1 (Measure.dirac z₁) (Measure.dirac z₂) = dist z₁ z₂`. -/
@[simp]
theorem wasserstein1_dirac_dirac [MeasurableSingletonClass Z] (z₁ z₂ : Z) :
    wasserstein1 (Measure.dirac z₁) (Measure.dirac z₂) = dist z₁ z₂ := by
  rw [wasserstein1_def, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero z₁ z₂, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- **Kantorovich–Rubinstein duality**: for probability measures `μ, ν` with finite first moments
on a second-countable standard Borel pseudometric space, `wasserstein1 μ ν` equals the supremum of
`∫ z, h z ∂μ - ∫ z, h z ∂ν` over `1`-Lipschitz real functions `h`. -/
theorem wasserstein1_eq_sSup_lipschitzWith_one [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    [StandardBorelSpace Z] {μ ν : Measure Z}
    (hμ : IsFiniteFirstMomentProb μ) (hν : IsFiniteFirstMomentProb ν) :
    wasserstein1 μ ν =
      sSup { r : ℝ | ∃ h : Z → ℝ, LipschitzWith 1 h ∧ r = ∫ z, h z ∂μ - ∫ z, h z ∂ν } := by
  have _ := hμ.1; have _ := hν.1
  set S : Set ℝ := { r : ℝ | ∃ h : Z → ℝ, LipschitzWith 1 h ∧ r = ∫ z, h z ∂μ - ∫ z, h z ∂ν }
  have h0mem : (0 : ℝ) ∈ S := ⟨fun _ ↦ 0, LipschitzWith.const' 0, by simp⟩
  have hub : ∀ r ∈ S, r ≤ wasserstein1 μ ν := by
    rintro r ⟨h, hh, rfl⟩
    have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh
      (hμ.2.integrable_of_lipschitzWith hh) (hν.2.integrable_of_lipschitzWith hh)
    rw [← ofReal_wasserstein1 measurable_edist hμ hν] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (wasserstein1_nonneg μ ν)).mp hle
  have hbdd : BddAbove S := ⟨wasserstein1 μ ν, hub⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0mem⟩ hub)
  rw [← ENNReal.ofReal_le_ofReal_iff (le_csSup hbdd h0mem),
    ofReal_wasserstein1 measurable_edist hμ hν, TauCeti.wassersteinEDist_one_eq_iSup hμ.2 hν.2]
  exact iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨h, hh, rfl⟩)

/-- **Scalar Kantorovich–Rubinstein Lipschitz expectation bound**:
`|∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ β * wasserstein1 μ ν`. -/
theorem abs_integral_sub_integral_le_mul_wasserstein1 [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] {μ ν : Measure Z} (hμ : IsFiniteFirstMomentProb μ)
    (hν : IsFiniteFirstMomentProb ν) {β : ℝ} (hβ : 0 ≤ β) {f : Z → ℝ}
    (hf : ∀ z₁ z₂ : Z, |f z₁ - f z₂| ≤ β * dist z₁ z₂) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ β * wasserstein1 μ ν := by
  refine Performative.abs_integral_sub_integral_le_of_lipschitz hβ (wasserstein1_nonneg μ ν) hf
    (hμ.integrable_of_lipschitz hf) (hν.integrable_of_lipschitz hf) measurable_edist ?_
  rw [ofReal_wasserstein1 measurable_edist hμ hν]

/-- **Hilbert-space Kantorovich–Rubinstein Lipschitz expectation bound** (measure form):
`‖∫ z, f z ∂μ - ∫ z, f z ∂ν‖ ≤ β * wasserstein1 μ ν`. -/
theorem norm_integral_sub_integral_le_mul_wasserstein1 {F : Type*} [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ ν : Measure Z} (hμ : IsFiniteFirstMomentProb μ) (hν : IsFiniteFirstMomentProb ν)
    {β : ℝ} (hβ : 0 ≤ β) {f : Z → F} (hf : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ β * dist z₁ z₂) :
    ‖∫ z, f z ∂μ - ∫ z, f z ∂ν‖ ≤ β * wasserstein1 μ ν := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨β, hβ⟩) fun z₁ z₂ ↦ by
    rw [dist_eq_norm]; exact hf z₁ z₂).continuous
  refine Performative.norm_integral_sub_integral_le_of_wassersteinEDist_le hβ
    (wasserstein1_nonneg μ ν) hf
    (hμ.integrable_normed_of_lipschitz hcont.aestronglyMeasurable hf)
    (hν.integrable_normed_of_lipschitz hcont.aestronglyMeasurable hf) measurable_edist ?_
  rw [ofReal_wasserstein1 measurable_edist hμ hν]

/-- **Hilbert-space Kantorovich–Rubinstein Lipschitz expectation bound** (random-vector form):
`‖∫ ω, f (X ω) ∂P - ∫ ω, f (X' ω) ∂P‖ ≤ β * wasserstein1 (P.map X) (P.map X')`. -/
theorem norm_expectation_sub_le_mul_wasserstein1 {Ω F : Type*} [MeasurableSpace Ω]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : Measure Ω} {X X' : Ω → Z} (hX : AEMeasurable X P) (hX' : AEMeasurable X' P)
    (hp : IsFiniteFirstMomentProb (P.map X)) (hp' : IsFiniteFirstMomentProb (P.map X'))
    {β : ℝ} (hβ : 0 ≤ β) {f : Z → F} (hf : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ β * dist z₁ z₂) :
    ‖∫ ω, f (X ω) ∂P - ∫ ω, f (X' ω) ∂P‖ ≤ β * wasserstein1 (P.map X) (P.map X') := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨β, hβ⟩) fun z₁ z₂ ↦ by
    rw [dist_eq_norm]; exact hf z₁ z₂).continuous
  rw [← integral_map hX hcont.aestronglyMeasurable, ← integral_map hX' hcont.aestronglyMeasurable]
  exact norm_integral_sub_integral_le_mul_wasserstein1 hp hp' hβ hf

/-- Worst-case initial Wasserstein discrepancy `W̄(p₀) = sup_{x ∈ X} W₁(p₀, D(x))`. -/
@[nolint defsWithUnderscore]
noncomputable def maxWasserstein1 {E : Type*} (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    ℝ := sSup ((fun x ↦ wasserstein1 p₀ (D x)) '' X)

/-- Definitional unfolding of `maxWasserstein1`. -/
theorem maxWasserstein1_def {E : Type*} (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    maxWasserstein1 X D p₀ = sSup ((fun x ↦ wasserstein1 p₀ (D x)) '' X) := by rfl

/-- Boundedness above of `{ wasserstein1 p₀ (D x) | x ∈ X }` on bounded `X`. -/
theorem bddAbove_wasserstein1_image {E : Type*} [NormedAddCommGroup E] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z] {X : Set E} (hbdd : Bornology.IsBounded X)
    {D : E → Measure Z} {p₀ : Measure Z} {γ : ℝ} (hγ : 0 ≤ γ) (hp₀ : IsFiniteFirstMomentProb p₀)
    (hDprob : ∀ x ∈ X, IsFiniteFirstMomentProb (D x))
    (hDlip : ∀ x ∈ X, ∀ x' ∈ X, wasserstein1 (D x) (D x') ≤ γ * ‖x - x'‖) :
    BddAbove ((fun x ↦ wasserstein1 p₀ (D x)) '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨B, hB⟩ := hbdd.subset_closedBall x₀
    refine ⟨wasserstein1 p₀ (D x₀) + γ * max B 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have htri := wasserstein1_triangle hp₀ (hDprob x₀ hx₀) (hDprob x hx)
    have hdist : ‖x - x₀‖ ≤ max B 0 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hB hx : ‖x - x₀‖ ≤ B).trans
        (le_max_left B 0)
    have hlip : wasserstein1 (D x₀) (D x) ≤ γ * max B 0 := by
      rw [wasserstein1_comm (D x₀) (D x)]
      exact (hDlip x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left hdist hγ)
    linarith

/-- Pointwise upper bound `wasserstein1 p₀ (D x) ≤ maxWasserstein1 X D p₀` for `x ∈ X`. -/
theorem wasserstein1_le_maxWasserstein1 {E : Type*} {X : Set E} {D : E → Measure Z} {p₀ : Measure Z}
    (hbdd : BddAbove ((fun x ↦ wasserstein1 p₀ (D x)) '' X)) {x : E} (hx : x ∈ X) :
    wasserstein1 p₀ (D x) ≤ maxWasserstein1 X D p₀ := le_csSup hbdd (mem_image_of_mem _ hx)

/-- Nonnegativity `0 ≤ maxWasserstein1 X D p₀`. -/
theorem maxWasserstein1_nonneg {E : Type*} (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    0 ≤ maxWasserstein1 X D p₀ :=
  Real.sSup_nonneg fun _ ⟨x, _, hr⟩ ↦ hr ▸ wasserstein1_nonneg p₀ (D x)

end MetricDefs

end Wasserstein1

/-! ### 4. Performative risk, performative optimality, and geometric decay dynamics -/

section Dynamics

section Defs

variable {E Z : Type*} [MeasurableSpace Z]

/-- Expected loss `E_{z ~ p}[ℓ(x, z)]` under a fixed distribution `p : Measure Z`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedLoss (ℓ : E → Z → ℝ) (p : Measure Z) (x : E) : ℝ := ∫ z, ℓ x z ∂p

/-- Definitional unfolding of `expectedLoss`. -/
theorem expectedLoss_def (ℓ : E → Z → ℝ) (p : Measure Z) (x : E) :
    expectedLoss ℓ p x = ∫ z, ℓ x z ∂p := by rfl

/-- Performative risk `L(x) = E_{z ~ D(x)}[ℓ(x, z)]`. -/
@[nolint defsWithUnderscore]
noncomputable def performativeRisk (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) : ℝ :=
  ∫ z, ℓ x z ∂(D x)

/-- Definitional unfolding of `performativeRisk`. -/
theorem performativeRisk_def (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) :
    performativeRisk ℓ D x = ∫ z, ℓ x z ∂(D x) := by rfl

/-- Agreement `performativeRisk ℓ D x = expectedLoss ℓ (D x) x`. -/
theorem performativeRisk_eq_expectedLoss (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) :
    performativeRisk ℓ D x = expectedLoss ℓ (D x) x := by
  rw [performativeRisk_def, expectedLoss_def]

/-- `xStar` is performatively optimal on `X` if `xStar ∈ X` and `xStar` minimizes
`performativeRisk ℓ D` over `X`. -/
@[nolint defsWithUnderscore]
def IsPerformativelyOptimal (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) (xStar : E) : Prop :=
  xStar ∈ X ∧ IsMinOn (performativeRisk ℓ D) X xStar

/-- Definitional unfolding of `IsPerformativelyOptimal`. -/
theorem isPerformativelyOptimal_def (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) (xStar : E) :
    IsPerformativelyOptimal X ℓ D xStar =
      (xStar ∈ X ∧ IsMinOn (performativeRisk ℓ D) X xStar) := by rfl

/-- Equivalence characterization of `IsPerformativelyOptimal`. -/
@[simp, grind =]
theorem isPerformativelyOptimal_iff {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {xStar : E} :
    IsPerformativelyOptimal X ℓ D xStar ↔
      xStar ∈ X ∧ IsMinOn (performativeRisk ℓ D) X xStar := by rfl

/-- Membership extractor for `IsPerformativelyOptimal`. -/
theorem IsPerformativelyOptimal.mem {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {xStar : E}
    (h : IsPerformativelyOptimal X ℓ D xStar) : xStar ∈ X := h.1

/-- Minimality extractor for `IsPerformativelyOptimal`. -/
theorem IsPerformativelyOptimal.isMinOn {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {xStar : E}
    (h : IsPerformativelyOptimal X ℓ D xStar) : IsMinOn (performativeRisk ℓ D) X xStar := h.2

/-- Single-step geometric-decay environment transition `T(p, x) = λ p + (1 - λ) D(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def transitionStep (lam : ℝ) (D : E → Measure Z) (p : Measure Z) (x : E) :
    Measure Z :=
  ENNReal.ofReal lam • p + ENNReal.ofReal (1 - lam) • D x

/-- Definitional unfolding of `transitionStep`. -/
theorem transitionStep_def (lam : ℝ) (D : E → Measure Z) (p : Measure Z) (x : E) :
    transitionStep lam D p x = ENNReal.ofReal lam • p + ENNReal.ofReal (1 - lam) • D x := by rfl

/-- `n`-step geometric-decay environment transition `T^n(p, x)` holding decision `x` fixed. -/
@[nolint defsWithUnderscore]
noncomputable def transitionIter (lam : ℝ) (D : E → Measure Z) (n : ℕ) (p : Measure Z) (x : E) :
    Measure Z :=
  (fun q ↦ transitionStep lam D q x)^[n] p

/-- Definitional unfolding of `transitionIter`. -/
theorem transitionIter_def (lam : ℝ) (D : E → Measure Z) (n : ℕ) (p : Measure Z) (x : E) :
    transitionIter lam D n p x = (fun q ↦ transitionStep lam D q x)^[n] p := by rfl

/-- Zero-step transition `transitionIter lam D 0 p x = p`. -/
@[simp, grind =]
theorem transitionIter_zero (lam : ℝ) (D : E → Measure Z) (p : Measure Z) (x : E) :
    transitionIter lam D 0 p x = p := by rw [transitionIter_def, Function.iterate_zero_apply]

/-- Successor identity for `transitionIter`. -/
theorem transitionIter_succ (lam : ℝ) (D : E → Measure Z) (n : ℕ) (p : Measure Z) (x : E) :
    transitionIter lam D (n + 1) p x = transitionStep lam D (transitionIter lam D n p x) x := by
  rw [transitionIter_def, transitionIter_def, Function.iterate_succ_apply']

/-- Fixed-point property `T(D(x), x) = D(x)` for `0 ≤ lam ≤ 1`. -/
theorem transitionStep_fixedPoint {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (D : E → Measure Z) (x : E) : transitionStep lam D (D x) x = D x := by
  rw [transitionStep_def, ← add_smul, ← ENNReal.ofReal_add hlam₀ (sub_nonneg.mpr hlam₁),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- **Closed-form `n`-step geometric decay**: for `0 ≤ lam ≤ 1`,
`transitionIter lam D n p x = ENNReal.ofReal (lam ^ n) • p + ENNReal.ofReal (1 - lam ^ n) • D x`. -/
theorem transitionIter_eq_closedForm {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (D : E → Measure Z) (n : ℕ) (p : Measure Z) (x : E) :
    transitionIter lam D n p x =
      ENNReal.ofReal (lam ^ n) • p + ENNReal.ofReal (1 - lam ^ n) • D x := by
  induction n with
  | zero => simp [transitionIter_zero]
  | succ n ih =>
    have hpow₁ : lam ^ n ≤ 1 := pow_le_one₀ hlam₀ hlam₁
    rw [transitionIter_succ, ih, transitionStep_def, smul_add, smul_smul, smul_smul, add_assoc,
      ← add_smul, ← ENNReal.ofReal_mul hlam₀, ← pow_succ', ← ENNReal.ofReal_mul hlam₀,
      ← ENNReal.ofReal_add (mul_nonneg hlam₀ (sub_nonneg.mpr hpow₁)) (sub_nonneg.mpr hlam₁),
      show lam * (1 - lam ^ n) + (1 - lam) = 1 - lam ^ (n + 1) by ring]

/-- Fixed-point property `T^n(D(x), x) = D(x)` for `0 ≤ lam ≤ 1`. -/
theorem transitionIter_fixedPoint {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (D : E → Measure Z) (n : ℕ) (x : E) : transitionIter lam D n (D x) x = D x := by
  rw [transitionIter_eq_closedForm hlam₀ hlam₁, ← add_smul,
    ← ENNReal.ofReal_add (pow_nonneg hlam₀ n) (sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁)),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

end Defs

private lemma isFiniteFirstMomentProb_convex_comb {Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z] {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    {μ ν : Measure Z} (hμ : IsFiniteFirstMomentProb μ) (hν : IsFiniteFirstMomentProb ν) :
    IsFiniteFirstMomentProb (ENNReal.ofReal a • μ + ENNReal.ofReal (1 - a) • ν) := by
  have _ := hμ.1; have _ := hν.1
  have hprob : IsProbabilityMeasure (ENNReal.ofReal a • μ + ENNReal.ofReal (1 - a) • ν) :=
    ⟨by simp [← ENNReal.ofReal_add ha₀ (sub_nonneg.mpr ha₁)]⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal (1 - a) • ν) := ⟨by simp⟩
  exact ⟨hprob, (hμ.2.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hν.2.smul_measure ENNReal.ofReal_ne_top)⟩

/-- Preservation of `IsFiniteFirstMomentProb` under `transitionStep`. -/
theorem isFiniteFirstMomentProb_transitionStep {E Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z] {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {D : E → Measure Z} {p : Measure Z} {x : E}
    (hp : IsFiniteFirstMomentProb p) (hDx : IsFiniteFirstMomentProb (D x)) :
    IsFiniteFirstMomentProb (transitionStep lam D p x) :=
  transitionStep_def lam D p x ▸ isFiniteFirstMomentProb_convex_comb hlam₀ hlam₁ hp hDx

/-- Preservation of `IsFiniteFirstMomentProb` under `transitionIter`. -/
theorem isFiniteFirstMomentProb_transitionIter {E Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z] {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {D : E → Measure Z} (n : ℕ) {p : Measure Z} {x : E}
    (hp : IsFiniteFirstMomentProb p) (hDx : IsFiniteFirstMomentProb (D x)) :
    IsFiniteFirstMomentProb (transitionIter lam D n p x) :=
  transitionIter_eq_closedForm hlam₀ hlam₁ D n p x ▸
    isFiniteFirstMomentProb_convex_comb (pow_nonneg hlam₀ n) (pow_le_one₀ hlam₀ hlam₁) hp hDx

/-- Bochner integral decomposition along `transitionIter`. -/
theorem integral_transitionIter {E Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {D : E → Measure Z} (n : ℕ) {p : Measure Z} {x : E} {f : Z → F}
    (hp : Integrable f p) (hDx : Integrable f (D x)) :
    ∫ z, f z ∂(transitionIter lam D n p x) =
      lam ^ n • ∫ z, f z ∂p + (1 - lam ^ n) • ∫ z, f z ∂(D x) := by
  rw [transitionIter_eq_closedForm hlam₀ hlam₁,
    integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
      (hDx.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hlam₀ n),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁))]

/-- Convexity of `wasserstein1` along `transitionIter`. -/
theorem wasserstein1_transitionIter_le {E Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z] {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {D : E → Measure Z} (n : ℕ) {p q : Measure Z} {x : E}
    (hp : IsFiniteFirstMomentProb p) (hDx : IsFiniteFirstMomentProb (D x))
    (hq : IsFiniteFirstMomentProb q) :
    wasserstein1 (transitionIter lam D n p x) q ≤
      lam ^ n * wasserstein1 p q + (1 - lam ^ n) * wasserstein1 (D x) q := by
  have hpow₀ : 0 ≤ lam ^ n := pow_nonneg hlam₀ n
  have hpow₁ : lam ^ n ≤ 1 := pow_le_one₀ hlam₀ hlam₁
  have hab : ENNReal.ofReal (lam ^ n) + ENNReal.ofReal (1 - lam ^ n) = 1 := by
    rw [← ENNReal.ofReal_add hpow₀ (sub_nonneg.mpr hpow₁), add_sub_cancel, ENNReal.ofReal_one]
  have hmix := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := 1) measurable_edist hab q p
    (D x)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmix
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1 q _,
    TauCeti.wassersteinEDist_comm measurable_edist 1 q p,
    TauCeti.wassersteinEDist_comm measurable_edist 1 q (D x),
    ← transitionIter_eq_closedForm hlam₀ hlam₁] at hmix
  have hfin1 : ENNReal.ofReal (lam ^ n) * TauCeti.wassersteinEDist 1 p q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_one_ne_top measurable_edist hp hq)
  have hfin2 : ENNReal.ofReal (1 - lam ^ n) * TauCeti.wassersteinEDist 1 (D x) q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_one_ne_top measurable_edist hDx hq)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hmix
  rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpow₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hpow₁)] at hreal

/-- Geometric contraction `wasserstein1 (transitionIter lam D n p x) (D x) ≤ lam ^ n * W₁(p, D x)`.
-/
theorem wasserstein1_transitionIter_self_le {E Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z] {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {D : E → Measure Z} (n : ℕ) {p : Measure Z} {x : E}
    (hp : IsFiniteFirstMomentProb p) (hDx : IsFiniteFirstMomentProb (D x)) :
    wasserstein1 (transitionIter lam D n p x) (D x) ≤ lam ^ n * wasserstein1 p (D x) := by
  simpa [wasserstein1_self_of_measurable_edist measurable_edist (D x)] using
    wasserstein1_transitionIter_le hlam₀ hlam₁ n hp hDx hDx

end Dynamics

/-! ### 5. Standing assumptions, mixture dominance, `performativeOpt`, and smoothness -/

section AssumptionsAndOptimality

/-- Joint loss `(x, z) ↦ ℓ x z` packaged on `WithLp 2 (E × Z)`. -/
@[nolint defsWithUnderscore]
def jointLoss {E Z : Type*} (ℓ : E → Z → ℝ) (p : WithLp 2 (E × Z)) : ℝ := ℓ p.ofLp.1 p.ofLp.2

/-- Definitional unfolding of `jointLoss`. -/
theorem jointLoss_def {E Z : Type*} (ℓ : E → Z → ℝ) (p : WithLp 2 (E × Z)) :
    jointLoss ℓ p = ℓ p.ofLp.1 p.ofLp.2 := by rfl

/-- Evaluation of `jointLoss` on `WithLp.toLp 2 (x, z)`. -/
@[simp, grind =]
theorem jointLoss_toLp {E Z : Type*} (ℓ : E → Z → ℝ) (x : E) (z : Z) :
    jointLoss ℓ (WithLp.toLp 2 (x, z)) = ℓ x z := by rfl

/-- Partial gradient `∇_x ℓ(x, z)` with respect to the decision variable `x`. -/
@[nolint defsWithUnderscore]
noncomputable def gradX {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ℓ : E → Z → ℝ) (x : E) (z : Z) : E := gradient (fun y ↦ ℓ y z) x

/-- Definitional unfolding of `gradX`. -/
theorem gradX_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ℓ : E → Z → ℝ) (x : E) (z : Z) :
    gradX ℓ x z = gradient (fun y ↦ ℓ y z) x := by rfl

/-- Partial gradient `∇_z ℓ(x, z)` with respect to the outcome variable `z`. -/
@[nolint defsWithUnderscore]
noncomputable def gradZ {E Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (ℓ : E → Z → ℝ) (x : E) (z : Z) : Z := gradient (fun w ↦ ℓ x w) z

/-- Definitional unfolding of `gradZ`. -/
theorem gradZ_def {E Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (ℓ : E → Z → ℝ) (x : E) (z : Z) :
    gradZ ℓ x z = gradient (fun w ↦ ℓ x w) z := by rfl

section Lp2Helpers

private noncomputable def inlLp2 (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : E →L[ℝ] WithLp 2 (E × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.toContinuousLinearMap.comp (.inl ℝ E Z)

private noncomputable def inrLp2 (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Z →L[ℝ] WithLp 2 (E × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).symm.toContinuousLinearMap.comp (.inr ℝ E Z)

private lemma inlLp2_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : E) :
    inlLp2 E Z v = WithLp.toLp 2 (v, (0 : Z)) := rfl

private lemma inrLp2_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (w : Z) :
    inrLp2 E Z w = WithLp.toLp 2 ((0 : E), w) := rfl

private lemma withLp2_ext {E Z : Type*} {p q : WithLp 2 (E × Z)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma norm_toLp_sub_fst {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    (x₁ x₂ : E) (z : Z) : ‖WithLp.toLp 2 (x₁, z) - WithLp.toLp 2 (x₂, z)‖ = ‖x₁ - x₂‖ := by
  rw [withLp2_ext (p := WithLp.toLp 2 (x₁, z) - WithLp.toLp 2 (x₂, z))
    (q := WithLp.toLp 2 (x₁ - x₂, (0 : Z))) (by simp) (by simp), WithLp.norm_toLp_fst]

private lemma norm_toLp_sub_snd {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    (x : E) (z₁ z₂ : Z) : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
  rw [withLp2_ext (p := WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂))
    (q := WithLp.toLp 2 ((0 : E), z₁ - z₂)) (by simp) (by simp), WithLp.norm_toLp_snd]

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Partial `x`-gradient from joint differentiability of `jointLoss ℓ`. -/
theorem hasGradientAt_fst_of_differentiableAt_jointLoss {ℓ : E → Z → ℝ} {x : E} {z : Z}
    (hd : DifferentiableAt ℝ (jointLoss ℓ) (WithLp.toLp 2 (x, z))) :
    HasGradientAt (fun y ↦ ℓ y z) (gradient (jointLoss ℓ) (WithLp.toLp 2 (x, z))).fst x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hpath : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, z)) (inlLp2 E Z) x := by
    convert ((inlLp2 E Z).hasFDerivAt (x := x)).add_const (WithLp.toLp 2 ((0 : E), z)) using 1
    ext y; exact withLp2_ext (by simp [inlLp2_apply]) (by simp [inlLp2_apply])
  refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt).comp x hpath).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, inlLp2_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.ofLp_fst]

/-- Partial `z`-gradient from joint differentiability of `jointLoss ℓ`. -/
theorem hasGradientAt_snd_of_differentiableAt_jointLoss {ℓ : E → Z → ℝ} {x : E} {z : Z}
    (hd : DifferentiableAt ℝ (jointLoss ℓ) (WithLp.toLp 2 (x, z))) :
    HasGradientAt (fun w ↦ ℓ x w) (gradient (jointLoss ℓ) (WithLp.toLp 2 (x, z))).snd z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hpath : HasFDerivAt (fun w : Z ↦ WithLp.toLp 2 (x, w)) (inrLp2 E Z) z := by
    convert ((inrLp2 E Z).hasFDerivAt (x := z)).const_add (WithLp.toLp 2 (x, (0 : Z))) using 1
    ext w; exact withLp2_ext (by simp [inrLp2_apply]) (by simp [inrLp2_apply])
  refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt).comp z hpath).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, inrLp2_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.ofLp_snd]

/-- Joint gradient decomposition `∇_{x,z} ℓ(x, z) = (∇_x ℓ(x, z), ∇_z ℓ(x, z))`. -/
theorem gradient_jointLoss_eq {ℓ : E → Z → ℝ} {x : E} {z : Z}
    (hd : DifferentiableAt ℝ (jointLoss ℓ) (WithLp.toLp 2 (x, z))) :
    gradient (jointLoss ℓ) (WithLp.toLp 2 (x, z)) = WithLp.toLp 2 (gradX ℓ x z, gradZ ℓ x z) :=
  withLp2_ext (by simp [gradX_def, (hasGradientAt_fst_of_differentiableAt_jointLoss hd).gradient])
    (by simp [gradZ_def, (hasGradientAt_snd_of_differentiableAt_jointLoss hd).gradient])

/-- Norm bound `‖gradient (jointLoss ℓ) p‖ ≤ L` from `L`-Lipschitz `jointLoss ℓ`. -/
theorem norm_gradient_jointLoss_le {ℓ : E → Z → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖)
    (p : WithLp 2 (E × Z)) : ‖gradient (jointLoss ℓ) p‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ (jointLoss ℓ) p
  · rw [gradient, LinearIsometryEquiv.norm_map]
    exact hd.hasFDerivAt.le_of_lip' hL
      (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hLip q p)
  · rw [gradient_eq_zero_of_not_differentiableAt hd, norm_zero]; exact hL

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- Partial `x`-gradient norm bound `‖gradX ℓ x z‖ ≤ L` from `L`-Lipschitz `jointLoss ℓ`. -/
theorem norm_gradX_le {ℓ : E → Z → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖)
    (x : E) (z : Z) : ‖gradX ℓ x z‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ (fun y ↦ ℓ y z) x
  · rw [gradX_def, gradient, LinearIsometryEquiv.norm_map]
    exact hd.hasFDerivAt.le_of_lip' hL (.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs, norm_toLp_sub_fst] using
        hLip (WithLp.toLp 2 (y, z)) (WithLp.toLp 2 (x, z)))
  · rw [gradX_def, gradient_eq_zero_of_not_differentiableAt hd, norm_zero]; exact hL

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Partial `z`-gradient norm bound `‖gradZ ℓ x z‖ ≤ L` from `L`-Lipschitz `jointLoss ℓ`. -/
theorem norm_gradZ_le {ℓ : E → Z → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖)
    (x : E) (z : Z) : ‖gradZ ℓ x z‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ (fun w ↦ ℓ x w) z
  · rw [gradZ_def, gradient, LinearIsometryEquiv.norm_map]
    exact hd.hasFDerivAt.le_of_lip' hL (.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs, norm_toLp_sub_snd] using
        hLip (WithLp.toLp 2 (x, w)) (WithLp.toLp 2 (x, z)))
  · rw [gradZ_def, gradient_eq_zero_of_not_differentiableAt hd, norm_zero]; exact hL

/-- Joint Lipschitz bound on `gradX ℓ` from `β`-Lipschitz `gradient (jointLoss ℓ)`. -/
theorem norm_gradX_sub_le {ℓ : E → Z → ℝ} {β : ℝ} (hd : Differentiable ℝ (jointLoss ℓ))
    (hβ : ∀ p₁ p₂ : WithLp 2 (E × Z), ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤
      β * ‖p₁ - p₂‖) (x₁ x₂ : E) (z₁ z₂ : Z) :
    ‖gradX ℓ x₁ z₁ - gradX ℓ x₂ z₂‖ ≤ β * ‖WithLp.toLp 2 (x₁, z₁) - WithLp.toLp 2 (x₂, z₂)‖ := by
  set δ := gradient (jointLoss ℓ) (WithLp.toLp 2 (x₁, z₁)) -
    gradient (jointLoss ℓ) (WithLp.toLp 2 (x₂, z₂))
  have hfst : gradX ℓ x₁ z₁ - gradX ℓ x₂ z₂ = δ.fst := by
    simp [δ, gradient_jointLoss_eq (hd _)]
  have hn : ‖δ.fst‖ ≤ ‖δ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg δ.fst), ← Real.sqrt_sq (norm_nonneg δ)]
    exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖δ.snd‖])
  exact hfst ▸ hn.trans (hβ _ _)

/-- Joint Lipschitz bound on `gradZ ℓ` from `β`-Lipschitz `gradient (jointLoss ℓ)`. -/
theorem norm_gradZ_sub_le {ℓ : E → Z → ℝ} {β : ℝ} (hd : Differentiable ℝ (jointLoss ℓ))
    (hβ : ∀ p₁ p₂ : WithLp 2 (E × Z), ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤
      β * ‖p₁ - p₂‖) (x₁ x₂ : E) (z₁ z₂ : Z) :
    ‖gradZ ℓ x₁ z₁ - gradZ ℓ x₂ z₂‖ ≤ β * ‖WithLp.toLp 2 (x₁, z₁) - WithLp.toLp 2 (x₂, z₂)‖ := by
  set δ := gradient (jointLoss ℓ) (WithLp.toLp 2 (x₁, z₁)) -
    gradient (jointLoss ℓ) (WithLp.toLp 2 (x₂, z₂))
  have hsnd : gradZ ℓ x₁ z₁ - gradZ ℓ x₂ z₂ = δ.snd := by
    simp [δ, gradient_jointLoss_eq (hd _)]
  have hn : ‖δ.snd‖ ≤ ‖δ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg δ.snd), ← Real.sqrt_sq (norm_nonneg δ)]
    exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖δ.fst‖])
  exact hsnd ▸ hn.trans (hβ _ _)

end Lp2Helpers

section StandingDefs

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]

/-- Standing regularity, strong convexity, and Wasserstein sensitivity assumptions on `(X, ℓ, D)`.
-/
@[nolint defsWithUnderscore]
def StandingAssumptions (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ) : Prop :=
  ContDiff ℝ 1 (jointLoss ℓ) ∧
    (0 ≤ L ∧ ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖) ∧
    (0 ≤ β ∧ ∀ p₁ p₂ : WithLp 2 (E × Z),
      ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤ β * ‖p₁ - p₂‖) ∧
    (0 < ξ ∧ ∀ z : Z, StrongConvexOn X ξ (fun x ↦ ℓ x z)) ∧
    (0 < γ ∧ (∀ x : E, IsFiniteFirstMomentProb (D x)) ∧
      ∀ x ∈ X, ∀ x' ∈ X, wasserstein1 (D x) (D x') ≤ γ * ‖x - x'‖)

/-- Definitional unfolding of `StandingAssumptions`. -/
theorem standingAssumptions_def (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) (L β ξ γ : ℝ) :
    StandingAssumptions X ℓ D L β ξ γ =
      (ContDiff ℝ 1 (jointLoss ℓ) ∧
        (0 ≤ L ∧ ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖) ∧
        (0 ≤ β ∧ ∀ p₁ p₂ : WithLp 2 (E × Z),
          ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤ β * ‖p₁ - p₂‖) ∧
        (0 < ξ ∧ ∀ z : Z, StrongConvexOn X ξ (fun x ↦ ℓ x z)) ∧
        (0 < γ ∧ (∀ x : E, IsFiniteFirstMomentProb (D x)) ∧
          ∀ x ∈ X, ∀ x' ∈ X, wasserstein1 (D x) (D x') ≤ γ * ‖x - x'‖)) := by rfl

/-- Equivalence characterization of `StandingAssumptions`. -/
@[simp, grind =]
theorem standingAssumptions_iff {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ} :
    StandingAssumptions X ℓ D L β ξ γ ↔
      ContDiff ℝ 1 (jointLoss ℓ) ∧
        (0 ≤ L ∧ ∀ p₁ p₂ : WithLp 2 (E × Z), |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖) ∧
        (0 ≤ β ∧ ∀ p₁ p₂ : WithLp 2 (E × Z),
          ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤ β * ‖p₁ - p₂‖) ∧
        (0 < ξ ∧ ∀ z : Z, StrongConvexOn X ξ (fun x ↦ ℓ x z)) ∧
        (0 < γ ∧ (∀ x : E, IsFiniteFirstMomentProb (D x)) ∧
          ∀ x ∈ X, ∀ x' ∈ X, wasserstein1 (D x) (D x') ≤ γ * ‖x - x'‖) := by rfl

end StandingDefs

section StandingAPI

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
  {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}

/-- Joint `C^1` smoothness of `jointLoss ℓ`. -/
theorem StandingAssumptions.contDiff_jointLoss (h : StandingAssumptions X ℓ D L β ξ γ) :
    ContDiff ℝ 1 (jointLoss ℓ) := h.1

/-- Differentiability of `jointLoss ℓ`. -/
theorem StandingAssumptions.differentiable_jointLoss (h : StandingAssumptions X ℓ D L β ξ γ) :
    Differentiable ℝ (jointLoss ℓ) := h.1.differentiable one_ne_zero

/-- Nonnegativity `0 ≤ L`. -/
theorem StandingAssumptions.L_nonneg (h : StandingAssumptions X ℓ D L β ξ γ) : 0 ≤ L := h.2.1.1

/-- Joint `L`-Lipschitz bound on `jointLoss ℓ`. -/
theorem StandingAssumptions.lip_jointLoss (h : StandingAssumptions X ℓ D L β ξ γ)
    (p₁ p₂ : WithLp 2 (E × Z)) : |jointLoss ℓ p₁ - jointLoss ℓ p₂| ≤ L * ‖p₁ - p₂‖ := h.2.1.2 p₁ p₂

/-- Nonnegativity `0 ≤ β`. -/
theorem StandingAssumptions.beta_nonneg (h : StandingAssumptions X ℓ D L β ξ γ) : 0 ≤ β := h.2.2.1.1

/-- Joint `β`-Lipschitz bound on `gradient (jointLoss ℓ)`. -/
theorem StandingAssumptions.lip_gradient_jointLoss (h : StandingAssumptions X ℓ D L β ξ γ)
    (p₁ p₂ : WithLp 2 (E × Z)) :
    ‖gradient (jointLoss ℓ) p₁ - gradient (jointLoss ℓ) p₂‖ ≤ β * ‖p₁ - p₂‖ := h.2.2.1.2 p₁ p₂

/-- Positivity `0 < ξ`. -/
theorem StandingAssumptions.xi_pos (h : StandingAssumptions X ℓ D L β ξ γ) : 0 < ξ := h.2.2.2.1.1

/-- Strong convexity of `x ↦ ℓ x z` on `X` with parameter `ξ`. -/
theorem StandingAssumptions.strongConvexOn (h : StandingAssumptions X ℓ D L β ξ γ) (z : Z) :
    StrongConvexOn X ξ (fun x ↦ ℓ x z) := h.2.2.2.1.2 z

/-- Positivity `0 < γ`. -/
theorem StandingAssumptions.gamma_pos (h : StandingAssumptions X ℓ D L β ξ γ) : 0 < γ :=
  h.2.2.2.2.1

/-- Every `D x` is a probability measure with finite first moment. -/
theorem StandingAssumptions.prob_D (h : StandingAssumptions X ℓ D L β ξ γ) (x : E) :
    IsFiniteFirstMomentProb (D x) := h.2.2.2.2.2.1 x

/-- `γ`-sensitivity of `D` on `X` in `wasserstein1`. -/
theorem StandingAssumptions.wasserstein1_D_le (h : StandingAssumptions X ℓ D L β ξ γ)
    {x x' : E} (hx : x ∈ X) (hx' : x' ∈ X) : wasserstein1 (D x) (D x') ≤ γ * ‖x - x'‖ :=
  h.2.2.2.2.2.2 x hx x' hx'

/-- Pointwise `L`-Lipschitz bound in `x`: `|ℓ x₁ z - ℓ x₂ z| ≤ L * ‖x₁ - x₂‖`. -/
theorem StandingAssumptions.abs_loss_sub_left (h : StandingAssumptions X ℓ D L β ξ γ)
    (x₁ x₂ : E) (z : Z) : |ℓ x₁ z - ℓ x₂ z| ≤ L * ‖x₁ - x₂‖ := by
  simpa [norm_toLp_sub_fst] using h.lip_jointLoss (WithLp.toLp 2 (x₁, z)) (WithLp.toLp 2 (x₂, z))

/-- Pointwise `L`-Lipschitz bound in `z`: `|ℓ x z₁ - ℓ x z₂| ≤ L * ‖z₁ - z₂‖`. -/
theorem StandingAssumptions.abs_loss_sub_right (h : StandingAssumptions X ℓ D L β ξ γ)
    (x : E) (z₁ z₂ : Z) : |ℓ x z₁ - ℓ x z₂| ≤ L * ‖z₁ - z₂‖ := by
  simpa [norm_toLp_sub_snd] using h.lip_jointLoss (WithLp.toLp 2 (x, z₁)) (WithLp.toLp 2 (x, z₂))

/-- Partial `x`-gradient `HasGradientAt (fun y ↦ ℓ y z) (gradX ℓ x z) x` everywhere. -/
theorem StandingAssumptions.hasGradientAt_gradX (h : StandingAssumptions X ℓ D L β ξ γ)
    (x : E) (z : Z) : HasGradientAt (fun y ↦ ℓ y z) (gradX ℓ x z) x := by
  have hd := h.differentiable_jointLoss (WithLp.toLp 2 (x, z))
  have hfst := hasGradientAt_fst_of_differentiableAt_jointLoss hd
  rwa [gradient_jointLoss_eq hd, WithLp.toLp_fst] at hfst

/-- Partial `z`-gradient `HasGradientAt (fun w ↦ ℓ x w) (gradZ ℓ x z) z` everywhere. -/
theorem StandingAssumptions.hasGradientAt_gradZ (h : StandingAssumptions X ℓ D L β ξ γ)
    (x : E) (z : Z) : HasGradientAt (fun w ↦ ℓ x w) (gradZ ℓ x z) z := by
  have hd := h.differentiable_jointLoss (WithLp.toLp 2 (x, z))
  have hsnd := hasGradientAt_snd_of_differentiableAt_jointLoss hd
  rwa [gradient_jointLoss_eq hd, WithLp.toLp_snd] at hsnd

/-- `β`-Lipschitzness of `gradX ℓ` in `x`. -/
theorem StandingAssumptions.norm_gradX_sub_left (h : StandingAssumptions X ℓ D L β ξ γ)
    (x₁ x₂ : E) (z : Z) : ‖gradX ℓ x₁ z - gradX ℓ x₂ z‖ ≤ β * ‖x₁ - x₂‖ := by
  simpa [norm_toLp_sub_fst] using norm_gradX_sub_le h.differentiable_jointLoss
    h.lip_gradient_jointLoss x₁ x₂ z z

/-- `β`-Lipschitzness of `gradX ℓ` in `z`. -/
theorem StandingAssumptions.norm_gradX_sub_right (h : StandingAssumptions X ℓ D L β ξ γ)
    (x : E) (z₁ z₂ : Z) : ‖gradX ℓ x z₁ - gradX ℓ x z₂‖ ≤ β * ‖z₁ - z₂‖ := by
  simpa [norm_toLp_sub_snd] using norm_gradX_sub_le h.differentiable_jointLoss
    h.lip_gradient_jointLoss x x z₁ z₂

/-- `β`-Lipschitzness of `gradZ ℓ` in `x`. -/
theorem StandingAssumptions.norm_gradZ_sub_left (h : StandingAssumptions X ℓ D L β ξ γ)
    (x₁ x₂ : E) (z : Z) : ‖gradZ ℓ x₁ z - gradZ ℓ x₂ z‖ ≤ β * ‖x₁ - x₂‖ := by
  simpa [norm_toLp_sub_fst] using norm_gradZ_sub_le h.differentiable_jointLoss
    h.lip_gradient_jointLoss x₁ x₂ z z

/-- `β`-Lipschitzness of `gradZ ℓ` in `z`. -/
theorem StandingAssumptions.norm_gradZ_sub_right (h : StandingAssumptions X ℓ D L β ξ γ)
    (x : E) (z₁ z₂ : Z) : ‖gradZ ℓ x z₁ - gradZ ℓ x z₂‖ ≤ β * ‖z₁ - z₂‖ := by
  simpa [norm_toLp_sub_snd] using norm_gradZ_sub_le h.differentiable_jointLoss
    h.lip_gradient_jointLoss x x z₁ z₂

/-- Integrability of `z ↦ ℓ x z` against any `IsFiniteFirstMomentProb` measure `p`. -/
theorem StandingAssumptions.integrable_loss [OpensMeasurableSpace Z]
    (h : StandingAssumptions X ℓ D L β ξ γ) (x : E) {p : Measure Z}
    (hp : IsFiniteFirstMomentProb p) : Integrable (ℓ x) p :=
  hp.integrable_of_lipschitz fun z₁ z₂ ↦ by simpa [dist_eq_norm] using h.abs_loss_sub_right x z₁ z₂

/-- Bochner integrability of `z ↦ gradX ℓ x z` against any `IsFiniteFirstMomentProb` measure `p`. -/
theorem StandingAssumptions.integrable_gradX [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    (h : StandingAssumptions X ℓ D L β ξ γ) (x : E) {p : Measure Z}
    (hp : IsFiniteFirstMomentProb p) : Integrable (gradX ℓ x) p := by
  have hc : Continuous (gradX ℓ x) := (LipschitzWith.of_dist_le_mul (K := ⟨β, h.beta_nonneg⟩)
    fun z₁ z₂ ↦ by rw [dist_eq_norm, dist_eq_norm]; exact h.norm_gradX_sub_right x z₁ z₂).continuous
  exact hp.integrable_normed_of_lipschitz hc.aestronglyMeasurable
    fun z₁ z₂ ↦ by simpa [dist_eq_norm] using h.norm_gradX_sub_right x z₁ z₂

/-- Bochner integrability of `z ↦ gradZ ℓ x z` against any `IsFiniteFirstMomentProb` measure `p`. -/
theorem StandingAssumptions.integrable_gradZ [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    (h : StandingAssumptions X ℓ D L β ξ γ) (x : E) {p : Measure Z}
    (hp : IsFiniteFirstMomentProb p) : Integrable (gradZ ℓ x) p := by
  have hc : Continuous (gradZ ℓ x) := (LipschitzWith.of_dist_le_mul (K := ⟨β, h.beta_nonneg⟩)
    fun z₁ z₂ ↦ by rw [dist_eq_norm, dist_eq_norm]; exact h.norm_gradZ_sub_right x z₁ z₂).continuous
  exact hp.integrable_normed_of_lipschitz hc.aestronglyMeasurable
    fun z₁ z₂ ↦ by simpa [dist_eq_norm] using h.norm_gradZ_sub_right x z₁ z₂

/-- `L`-Lipschitz continuity of `expectedLoss ℓ p` for any `IsFiniteFirstMomentProb` measure `p`. -/
theorem StandingAssumptions.abs_expectedLoss_sub_le [OpensMeasurableSpace Z]
    (h : StandingAssumptions X ℓ D L β ξ γ) {p : Measure Z} (hp : IsFiniteFirstMomentProb p)
    (x₁ x₂ : E) : |expectedLoss ℓ p x₁ - expectedLoss ℓ p x₂| ≤ L * ‖x₁ - x₂‖ := by
  have _ := hp.1
  rw [expectedLoss_def, expectedLoss_def,
    ← integral_sub (h.integrable_loss x₁ hp) (h.integrable_loss x₂ hp), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((h.integrable_loss x₁ hp).sub (h.integrable_loss x₂ hp)).norm (integrable_const _) fun z ↦ by
      simpa [Real.norm_eq_abs] using h.abs_loss_sub_left x₁ x₂ z).trans ?_)
  rw [integral_const, probReal_univ, one_smul]

/-- `(L * (1 + γ))`-Lipschitz bound on `performativeRisk ℓ D` over `X`. -/
theorem StandingAssumptions.abs_performativeRisk_sub_le [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] (h : StandingAssumptions X ℓ D L β ξ γ)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    |performativeRisk ℓ D x₁ - performativeRisk ℓ D x₂| ≤ L * (1 + γ) * ‖x₁ - x₂‖ := by
  have h1 := h.abs_expectedLoss_sub_le (h.prob_D x₁) x₁ x₂
  have h2 : |expectedLoss ℓ (D x₁) x₂ - expectedLoss ℓ (D x₂) x₂| ≤ L * (γ * ‖x₁ - x₂‖) := by
    rw [expectedLoss_def, expectedLoss_def]
    refine (abs_integral_sub_integral_le_mul_wasserstein1 (h.prob_D x₁) (h.prob_D x₂) h.L_nonneg
      fun z₁ z₂ ↦ ?_).trans (mul_le_mul_of_nonneg_left (h.wasserstein1_D_le hx₁ hx₂) h.L_nonneg)
    simpa [dist_eq_norm] using h.abs_loss_sub_right x₂ z₁ z₂
  rw [performativeRisk_eq_expectedLoss, performativeRisk_eq_expectedLoss]
  calc |expectedLoss ℓ (D x₁) x₁ - expectedLoss ℓ (D x₂) x₂|
      = |(expectedLoss ℓ (D x₁) x₁ - expectedLoss ℓ (D x₁) x₂) +
          (expectedLoss ℓ (D x₁) x₂ - expectedLoss ℓ (D x₂) x₂)| := by ring_nf
    _ ≤ |expectedLoss ℓ (D x₁) x₁ - expectedLoss ℓ (D x₁) x₂| +
          |expectedLoss ℓ (D x₁) x₂ - expectedLoss ℓ (D x₂) x₂| := abs_add_le _ _
    _ ≤ L * ‖x₁ - x₂‖ + L * (γ * ‖x₁ - x₂‖) := add_le_add h1 h2
    _ = L * (1 + γ) * ‖x₁ - x₂‖ := by ring

/-- Continuity of `performativeRisk ℓ D` on `X`. -/
theorem StandingAssumptions.continuousOn_performativeRisk [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] (h : StandingAssumptions X ℓ D L β ξ γ) :
    ContinuousOn (performativeRisk ℓ D) X :=
  (LipschitzOnWith.of_dist_le_mul
    (K := ⟨L * (1 + γ), mul_nonneg h.L_nonneg (by linarith [h.gamma_pos])⟩)
    fun x₁ hx₁ x₂ hx₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact h.abs_performativeRisk_sub_le hx₁ hx₂).continuousOn

/-- Parametric Fréchet derivative `HasGradientAt (expectedLoss ℓ p) (∫ z, gradX ℓ x z ∂p) x`. -/
theorem StandingAssumptions.hasGradientAt_expectedLoss [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] (h : StandingAssumptions X ℓ D L β ξ γ)
    {p : Measure Z} (hp : IsFiniteFirstMomentProb p) (x₀ : E) :
    HasGradientAt (expectedLoss ℓ p) (∫ z, gradX ℓ x₀ z ∂p) x₀ := by
  have _ := hp.1
  have hexp : expectedLoss ℓ p = fun x ↦ ∫ z, ℓ x z ∂p := funext (expectedLoss_def ℓ p)
  rw [hexp, hasGradientAt_iff_hasFDerivAt_innerSL]
  let F' : E → Z → E →L[ℝ] ℝ := fun x z ↦ innerSL ℝ (gradX ℓ x z)
  have hg_int := h.integrable_gradX x₀ hp
  have hF'_meas : AEStronglyMeasurable (F' x₀) p :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hg_int.aestronglyMeasurable
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := ℓ) (F' := F')
    Filter.univ_mem (Eventually.of_forall fun x ↦ (h.integrable_loss x hp).aestronglyMeasurable)
    (h.integrable_loss x₀ hp) hF'_meas
    (.of_forall fun z x _ ↦ by
      rw [innerSL_apply_norm]; exact norm_gradX_le h.L_nonneg h.lip_jointLoss x z)
    (integrable_const L)
    (.of_forall fun z x _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt_gradX x z))
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (∫ z, gradX ℓ x₀ z ∂p) = ∫ z, F' x₀ z ∂p :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

end StandingAPI

section MixtureDominance

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]

/-- Mixture dominance of `(ℓ, D)` on `X`. -/
@[nolint defsWithUnderscore]
def IsMixtureDominant (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) : Prop :=
  ∀ x ∈ X, ∀ v ∈ X, ∀ w ∈ X, ∀ s : ℝ, 0 < s → s < 1 →
    ∫ z, ℓ x z ∂(D (s • v + (1 - s) • w)) ≤
      ∫ z, ℓ x z ∂(ENNReal.ofReal s • D v + ENNReal.ofReal (1 - s) • D w)

/-- Definitional unfolding of `IsMixtureDominant`. -/
theorem isMixtureDominant_def (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) :
    IsMixtureDominant X ℓ D =
      (∀ x ∈ X, ∀ v ∈ X, ∀ w ∈ X, ∀ s : ℝ, 0 < s → s < 1 →
        ∫ z, ℓ x z ∂(D (s • v + (1 - s) • w)) ≤
          ∫ z, ℓ x z ∂(ENNReal.ofReal s • D v + ENNReal.ofReal (1 - s) • D w)) := by rfl

/-- Equivalence characterization of `IsMixtureDominant`. -/
@[simp, grind =]
theorem isMixtureDominant_iff {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} :
    IsMixtureDominant X ℓ D ↔
      ∀ x ∈ X, ∀ v ∈ X, ∀ w ∈ X, ∀ s : ℝ, 0 < s → s < 1 →
        ∫ z, ℓ x z ∂(D (s • v + (1 - s) • w)) ≤
          ∫ z, ℓ x z ∂(ENNReal.ofReal s • D v + ENNReal.ofReal (1 - s) • D w) := by rfl

/-- Scalar convex-combination form of `IsMixtureDominant`. -/
theorem isMixtureDominant_iff_linear {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    (hint : ∀ x ∈ X, ∀ y ∈ X, Integrable (ℓ x) (D y)) :
    IsMixtureDominant X ℓ D ↔
      ∀ x ∈ X, ∀ v ∈ X, ∀ w ∈ X, ∀ s : ℝ, 0 < s → s < 1 →
        ∫ z, ℓ x z ∂(D (s • v + (1 - s) • w)) ≤
          s * ∫ z, ℓ x z ∂(D v) + (1 - s) * ∫ z, ℓ x z ∂(D w) := by
  rw [isMixtureDominant_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun v hv ↦ forall₂_congr fun w hw ↦
    forall_congr' fun s ↦ imp_congr_right fun hs₀ ↦ imp_congr_right fun hs₁ ↦ ?_
  rw [integral_add_measure ((hint x hx v hv).smul_measure ENNReal.ofReal_ne_top)
      ((hint x hx w hw).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hs₀.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs₁.le), smul_eq_mul, smul_eq_mul]

end MixtureDominance

/-- **Miller–Perdomo–Zrnic strong convexity of performative risk**: under `StandingAssumptions`
and `IsMixtureDominant` on a convex set `X`, `performativeRisk ℓ D` is `(ξ - 2 * γ * β)`-strongly
convex on `X`. -/
theorem strongConvexOn_performativeRisk {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}
    (hX : Convex ℝ X) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) :
    StrongConvexOn X (ξ - 2 * γ * β) (performativeRisk ℓ D) := by
  refine ⟨hX, fun v hv w hw a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | hapos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases hb.eq_or_lt with rfl | hbpos
    · obtain rfl : a = 1 := by linarith
      simp
    · set x := a • v + b • w
      have hx : x ∈ X := hX hv hw ha hb hab
      have hb_eq : b = 1 - a := by linarith
      have hmix_step : performativeRisk ℓ D x ≤
          a * expectedLoss ℓ (D v) x + b * expectedLoss ℓ (D w) x := by
        have hm := (isMixtureDominant_iff_linear
          (fun y _ u _ ↦ hStand.integrable_loss y (hStand.prob_D u))).mp hMix x hx v hv w hw a hapos
          (by linarith)
        rw [← hb_eq] at hm; simpa only [performativeRisk_def, expectedLoss_def, x] using hm
      have hsc_u (u : E) : StrongConvexOn X ξ (expectedLoss ℓ (D u)) := by
        have _ := (hStand.prob_D u).1
        exact Performative.strongConvexOn_integral hX hStand.strongConvexOn
          fun y _ ↦ hStand.integrable_loss y (hStand.prob_D u)
      have htan_v := (strongConvexOn_iff_tangent_le_of_hasGradientAt hX
        (fun y _ ↦ hStand.hasGradientAt_expectedLoss (hStand.prob_D v) y)).mp (hsc_u v) x hx v hv
      have htan_w := (strongConvexOn_iff_tangent_le_of_hasGradientAt hX
        (fun y _ ↦ hStand.hasGradientAt_expectedLoss (hStand.prob_D w) y)).mp (hsc_u w) x hx w hw
      have hvx : v - x = b • (v - w) := by dsimp [x]; rw [hb_eq]; module
      have hwx : w - x = -(a • (v - w)) := by dsimp [x]; rw [hb_eq]; module
      rw [show ‖v - x‖ ^ 2 = b ^ 2 * ‖v - w‖ ^ 2 by
        rw [hvx, norm_smul, Real.norm_of_nonneg hbpos.le, mul_pow], hvx,
        real_inner_smul_right] at htan_v
      rw [show ‖w - x‖ ^ 2 = a ^ 2 * ‖v - w‖ ^ 2 by
        rw [hwx, norm_neg, norm_smul, Real.norm_of_nonneg hapos.le, mul_pow], hwx,
        inner_neg_right, real_inner_smul_right] at htan_w
      set gv := ∫ z, gradX ℓ x z ∂(D v); set gw := ∫ z, gradX ℓ x z ∂(D w)
      have hg_diff : ‖gv - gw‖ ≤ β * (γ * ‖v - w‖) :=
        (norm_integral_sub_integral_le_mul_wasserstein1 (hStand.prob_D v) (hStand.prob_D w)
          hStand.beta_nonneg fun z₁ z₂ ↦ by
            simpa [dist_eq_norm] using hStand.norm_gradX_sub_right x z₁ z₂).trans
          (mul_le_mul_of_nonneg_left (hStand.wasserstein1_D_le hv hw) hStand.beta_nonneg)
      have hinner_shift : -⟪gv - gw, v - w⟫_ℝ ≤ γ * β * ‖v - w‖ ^ 2 := by
        calc -⟪gv - gw, v - w⟫_ℝ = ⟪gw - gv, v - w⟫_ℝ := by rw [← inner_neg_left, neg_sub]
          _ ≤ ‖gw - gv‖ * ‖v - w‖ := real_inner_le_norm _ _
          _ ≤ (β * (γ * ‖v - w‖)) * ‖v - w‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hg_diff (norm_nonneg _)
          _ = γ * β * ‖v - w‖ ^ 2 := by ring
      have hcomb_v := mul_le_mul_of_nonneg_left htan_v hapos.le
      have hcomb_w := mul_le_mul_of_nonneg_left htan_w hbpos.le
      rw [← performativeRisk_eq_expectedLoss ℓ D v] at hcomb_v
      rw [← performativeRisk_eq_expectedLoss ℓ D w] at hcomb_w
      have hinner_id : a * (b * ⟪gv, v - w⟫_ℝ) + b * -(a * ⟪gw, v - w⟫_ℝ) =
          a * b * ⟪gv - gw, v - w⟫_ℝ := by rw [inner_sub_left]; ring
      have hquad_id : a * (ξ / 2 * (b ^ 2 * ‖v - w‖ ^ 2)) + b * (ξ / 2 * (a ^ 2 * ‖v - w‖ ^ 2)) =
          a * b * (ξ / 2 * ‖v - w‖ ^ 2) := by
        calc _ = a * b * ((a + b) * (ξ / 2 * ‖v - w‖ ^ 2)) := by ring
          _ = _ := by rw [hab, one_mul]
      have hshift_mul := mul_le_mul_of_nonneg_left hinner_shift (mul_nonneg hapos.le hbpos.le)
      simp only [smul_eq_mul]
      change performativeRisk ℓ D x ≤ a * performativeRisk ℓ D v + b * performativeRisk ℓ D w -
        a * b * ((ξ - 2 * γ * β) / 2 * ‖v - w‖ ^ 2)
      nlinarith

/-- Selected performatively optimal decision `x* ∈ X`, returning `0` when none exists. -/
@[nolint defsWithUnderscore]
noncomputable def performativeOpt {E Z : Type*} [Zero E] [MeasurableSpace Z]
    (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) : E :=
  @dite _ (∃ x, IsPerformativelyOptimal X ℓ D x) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `performativeOpt`. -/
theorem performativeOpt_def {E Z : Type*} [Zero E] [MeasurableSpace Z]
    (X : Set E) (ℓ : E → Z → ℝ) (D : E → Measure Z) :
    performativeOpt X ℓ D = @dite _ (∃ x, IsPerformativelyOptimal X ℓ D x)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

section PerformativeOptimality

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
  {X : Set E} {r R : ℝ} {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ : ℝ}

/-- Existence and uniqueness of the performatively optimal decision on finite-dimensional `E`. -/
theorem existsUnique_isPerformativelyOptimal (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hα : 0 < ξ - 2 * γ * β) : ∃! xStar : E, IsPerformativelyOptimal X ℓ D xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := hX.isCompact.exists_isMinOn hX.nonempty
    hStand.continuousOn_performativeRisk
  exact ⟨xStar, ⟨hxStar, hmin⟩, fun y hy ↦ Performative.eq_of_isMinOn_of_strongConvexOn hα
    (strongConvexOn_performativeRisk hX.convex hStand hMix) hy.1 hxStar hy.2 hmin⟩

/-- `performativeOpt X ℓ D` satisfies `IsPerformativelyOptimal X ℓ D`. -/
theorem performativeOpt_isPerformativelyOptimal (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hα : 0 < ξ - 2 * γ * β) : IsPerformativelyOptimal X ℓ D (performativeOpt X ℓ D) := by
  have hex := (existsUnique_isPerformativelyOptimal hX hStand hMix hα).exists
  rw [performativeOpt_def, dite_eq_left hex]; exact hex.choose_spec

/-- Membership `performativeOpt X ℓ D ∈ X`. -/
theorem performativeOpt_mem (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hα : 0 < ξ - 2 * γ * β) : performativeOpt X ℓ D ∈ X :=
  (performativeOpt_isPerformativelyOptimal hX hStand hMix hα).mem

/-- Uniqueness characterization: any performatively optimal `x` equals `performativeOpt X ℓ D`. -/
theorem eq_performativeOpt_of_isPerformativelyOptimal (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hMix : IsMixtureDominant X ℓ D)
    (hα : 0 < ξ - 2 * γ * β) {x : E} (hx : IsPerformativelyOptimal X ℓ D x) :
    x = performativeOpt X ℓ D :=
  (existsUnique_isPerformativelyOptimal hX hStand hMix hα).unique hx
    (performativeOpt_isPerformativelyOptimal hX hStand hMix hα)

end PerformativeOptimality

section SmoothAPI

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z]

/-- `C^2` smoothness of `performativeRisk` with `G`-Lipschitz gradient and `H`-Lipschitz Hessian. -/
@[nolint defsWithUnderscore]
def IsSmoothPerformativeRisk (ℓ : E → Z → ℝ) (D : E → Measure Z) (G H : ℝ) : Prop :=
  ContDiff ℝ 2 (performativeRisk ℓ D) ∧ 0 ≤ G ∧ 0 ≤ H ∧
    (∀ x y : E,
      ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖ ≤ G * ‖x - y‖) ∧
    (∀ x y : E, ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
      fderiv ℝ (gradient (performativeRisk ℓ D)) y‖ ≤ H * ‖x - y‖)

/-- Definitional unfolding of `IsSmoothPerformativeRisk`. -/
theorem isSmoothPerformativeRisk_def (ℓ : E → Z → ℝ) (D : E → Measure Z) (G H : ℝ) :
    IsSmoothPerformativeRisk ℓ D G H = (ContDiff ℝ 2 (performativeRisk ℓ D) ∧ 0 ≤ G ∧ 0 ≤ H ∧
      (∀ x y : E,
        ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖ ≤ G * ‖x - y‖) ∧
      (∀ x y : E, ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
        fderiv ℝ (gradient (performativeRisk ℓ D)) y‖ ≤ H * ‖x - y‖)) := by rfl

/-- Equivalence characterization of `IsSmoothPerformativeRisk`. -/
@[simp, grind =]
theorem isSmoothPerformativeRisk_iff {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ} :
    IsSmoothPerformativeRisk ℓ D G H ↔ ContDiff ℝ 2 (performativeRisk ℓ D) ∧ 0 ≤ G ∧ 0 ≤ H ∧
      (∀ x y : E,
        ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖ ≤ G * ‖x - y‖) ∧
      (∀ x y : E, ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
        fderiv ℝ (gradient (performativeRisk ℓ D)) y‖ ≤ H * ‖x - y‖) := by rfl

section Accessors

variable {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ}

/-- `C^2` extractor for `IsSmoothPerformativeRisk`. -/
theorem IsSmoothPerformativeRisk.contDiff (h : IsSmoothPerformativeRisk ℓ D G H) :
    ContDiff ℝ 2 (performativeRisk ℓ D) := h.1

/-- Differentiability of `performativeRisk` under `IsSmoothPerformativeRisk`. -/
theorem IsSmoothPerformativeRisk.differentiable (h : IsSmoothPerformativeRisk ℓ D G H) :
    Differentiable ℝ (performativeRisk ℓ D) := h.1.differentiable (by decide)

/-- Nonnegativity `0 ≤ G`. -/
theorem IsSmoothPerformativeRisk.G_nonneg (h : IsSmoothPerformativeRisk ℓ D G H) : 0 ≤ G := h.2.1

/-- Nonnegativity `0 ≤ H`. -/
theorem IsSmoothPerformativeRisk.H_nonneg (h : IsSmoothPerformativeRisk ℓ D G H) : 0 ≤ H := h.2.2.1

/-- `G`-Lipschitz gradient bound under `IsSmoothPerformativeRisk`. -/
theorem IsSmoothPerformativeRisk.lip_gradient (h : IsSmoothPerformativeRisk ℓ D G H) (x y : E) :
    ‖gradient (performativeRisk ℓ D) x - gradient (performativeRisk ℓ D) y‖ ≤ G * ‖x - y‖ :=
  h.2.2.2.1 x y

/-- `H`-Lipschitz Hessian bound under `IsSmoothPerformativeRisk`. -/
theorem IsSmoothPerformativeRisk.lip_hessian (h : IsSmoothPerformativeRisk ℓ D G H) (x y : E) :
    ‖fderiv ℝ (gradient (performativeRisk ℓ D)) x -
      fderiv ℝ (gradient (performativeRisk ℓ D)) y‖ ≤ H * ‖x - y‖ := h.2.2.2.2 x y

end Accessors

omit [MeasurableSpace Z] in
/-- On a nontrivial real Hilbert space, `α`-strong convexity on a decision set `X` and `G`-Lipschitz
gradient imply `α ≤ G`. -/
theorem alpha_le_lip_of_strongConvexOn_isDecisionSet [Nontrivial E]
    {X : Set E} {r R α G : ℝ} {f : E → ℝ} (hX : IsDecisionSet X r R) (hsc : StrongConvexOn X α f)
    (hdf : Differentiable ℝ f) (hLip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ G * ‖x - y‖) :
    α ≤ G := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (r / ‖v‖) • v
  have hu_norm : ‖u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hX.r_pos.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hu_mem : u ∈ X := hX.closedBall_subset (by simp [Metric.mem_closedBall, hu_norm])
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX.convex
    (fun x _ ↦ (hdf x).hasGradientAt)).mp hsc 0 hX.zero_mem u hu_mem
  rw [sub_zero] at hmono
  have hub : ⟪gradient f u - gradient f 0, u⟫_ℝ ≤ G * ‖u‖ ^ 2 := by
    calc ⟪gradient f u - gradient f 0, u⟫_ℝ ≤ ‖gradient f u - gradient f 0‖ * ‖u‖ :=
        real_inner_le_norm _ _
      _ ≤ (G * ‖u - 0‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hLip u 0) (norm_nonneg u)
      _ = G * ‖u‖ ^ 2 := by rw [sub_zero]; ring
  exact le_of_mul_le_mul_right (hmono.trans hub) (pow_pos (hu_norm ▸ hX.r_pos) 2)

end SmoothAPI

end AssumptionsAndOptimality

end Papers.arxiv_2204_08281
