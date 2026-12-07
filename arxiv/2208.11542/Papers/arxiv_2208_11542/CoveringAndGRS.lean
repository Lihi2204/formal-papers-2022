module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v2), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2208_11542.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Covering Geometry, Sukharev Optimality, and Adaptive Global Random Search Convergence

Formalizes Sections 1, 2.1, and 2.2 (`lines 234–466`) of Noonan and Zhigljavsky, *Improving
exploration strategies in large dimensions and rate of convergence of global random search
algorithms*, `arXiv:2208.11542v2`, under standard Lean axioms: weak vs. full coverings, convex
metric projection, covering radius and Sukharev's minimax bound, sublevel vs. minimizer-ball
neighborhoods (`EuclideanSpace.unitCube 10` counterexample and LSC converse), and adaptive GRS
convergence.
-/

public section
namespace Papers.arxiv_2208_11542
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

section CoveringGeometry
variable {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}

/-- Closed convex `X` of positive volume has nonempty interior and `closure (interior X) = X`. -/
theorem closure_interior_eq_self_of_isClosed_convex_pos_volume (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hX_vol : 0 < volume.real X) :
    (interior X).Nonempty ∧ closure (interior X) = X := by
  have hne : (interior X).Nonempty := hX_conv.interior_nonempty_iff_affineSpan_eq_top.mpr <|
    by_contra fun hspan ↦ by simp [Measure.real, measure_mono_null (subset_affineSpan ℝ X)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ X) hspan)] at hX_vol
  exact ⟨hne, (hX_conv.closure_interior_eq_closure_of_nonempty_interior hne).trans
    hX_closed.closure_eq⟩

/-- On compact convex `X` of positive volume, `IsWeakCovering X pts r 0 ↔ X ⊆ ballUnion pts r`. -/
theorem isWeakCovering_zero_iff_subset_ballUnion (hX_compact : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_vol : 0 < volume.real X)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsWeakCovering X pts r 0 ↔ X ⊆ ballUnion pts r := by
  refine ⟨fun hw x hx ↦ by_contra fun hx_not ↦ ?_, fun hsub ↦ ?_⟩
  · have hcl : IsClosed (ballUnion pts r) :=
      ballUnion_def pts r ▸ isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
    have hx_cl := (closure_interior_eq_self_of_isClosed_convex_pos_volume
      hX_compact.isClosed hX_conv hX_vol).2.symm ▸ hx
    obtain ⟨z, hzc, hzi⟩ := mem_closure_iff.mp hx_cl (ballUnion pts r)ᶜ hcl.isOpen_compl hx_not
    have hVp := (hcl.isOpen_compl.inter isOpen_interior).measure_pos volume ⟨z, hzc, hzi⟩
    have hXf : volume X ≠ ∞ := hX_compact.measure_lt_top.ne
    have hVs : (ballUnion pts r)ᶜ ∩ interior X ⊆ X \ coveredRegion X pts r := fun w hw' ↦
      ⟨interior_subset hw'.2, fun h ↦ hw'.1 (coveredRegion_eq_inter_ballUnion X pts r ▸ h).2⟩
    have hsf := ne_top_of_le_ne_top hXf (measure_mono (sdiff_subset (t := coveredRegion X pts r)))
    have hsp := (ENNReal.toReal_pos hVp.ne' (ne_top_of_le_ne_top hsf (measure_mono hVs))).trans_le
      (measureReal_mono hVs hsf)
    have hcm : MeasurableSet (coveredRegion X pts r) := coveredRegion_eq_inter_ballUnion X pts r ▸
      hX_compact.isClosed.measurableSet.inter hcl.measurableSet
    have hsum := measureReal_sdiff (coveredRegion_subset X pts r) hcm hXf
    rw [isWeakCovering_iff, sub_zero, one_mul] at hw; linarith
  · rw [isWeakCovering_iff, sub_zero, one_mul, coveredRegion_eq_inter_ballUnion,
      inter_eq_self_of_subset_left hsub]

/-- Metric projection onto nonempty closed convex `X` enlarges every `restrictedBall X y r`. -/
theorem exists_mem_dist_le_of_convex (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ X, (∀ z ∈ X, dist z x ≤ dist z y) ∧
      ∀ r, restrictedBall X y r ⊆ restrictedBall X x r := by
  obtain ⟨x, hx, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv y
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hX_conv hx).mp hmin
  have hdist : ∀ z ∈ X, dist z x ≤ dist z y := fun z hz ↦ by
    have hsq : dist z x ^ 2 ≤ dist z y ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, show z - y = (z - x) - (y - x) by abel,
        norm_sub_sq_real (z - x) (y - x), real_inner_comm (y - x) (z - x)]
      linarith [hinner z hz, sq_nonneg ‖y - x‖]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs
  exact ⟨x, hx, hdist, fun r z hz ↦
    mem_restrictedBall.mpr ⟨(mem_restrictedBall.mp hz).1,
      (hdist z (mem_restrictedBall.mp hz).1).trans (mem_restrictedBall.mp hz).2⟩⟩

/-- Projecting centers onto nonempty closed convex `X` never decreases covered volume. -/
theorem exists_mem_coveredRegion_subset_and_volumeReal_le (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_fin : volume X ≠ ∞)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∃ pts' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, pts' i ∈ X) ∧
      coveredRegion X pts r ⊆ coveredRegion X pts' r ∧
      volume.real (coveredRegion X pts r) ≤ volume.real (coveredRegion X pts' r) := by
  choose pts' hm hd using fun i ↦ exists_mem_dist_le_of_convex hX_ne hX_closed hX_conv (pts i)
  have hsub : coveredRegion X pts r ⊆ coveredRegion X pts' r := by
    rw [coveredRegion_def, coveredRegion_def]; exact iUnion_mono fun i ↦ (hd i).2 r
  exact ⟨pts', hm, hsub, measureReal_mono hsub
    (ne_top_of_le_ne_top hX_fin (measure_mono (coveredRegion_subset X pts' r)))⟩

private lemma designDist_le_coveringRadius [NeZero n] (hX_compact : IsCompact X)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    designDist x pts ≤ coveringRadius X pts :=
  coveringRadius_eq_sSup_designDist X pts ▸
    le_csSup (hX_compact.image (continuous_designDist pts)).bddAbove ⟨x, hx, rfl⟩

/-- Attainment, nonnegativity, and full-covering characterizations of `coveringRadius X pts`. -/
theorem coveringRadius_basic [NeZero n] (hX_compact : IsCompact X) (hX_ne : X.Nonempty)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∃ x ∈ X, designDist x pts = coveringRadius X pts) ∧ 0 ≤ coveringRadius X pts ∧
      (∀ r, X ⊆ ballUnion pts r ↔ coveringRadius X pts ≤ r) ∧
      (∀ r, X ⊆ ballUnion pts r ↔ 0 ≤ r ∧ coveringRadius X pts ≤ r) := by
  have hatt := coveringRadius_eq_sSup_designDist X pts ▸
    (hX_compact.image (continuous_designDist pts)).sSup_mem (hX_ne.image _)
  have hnn : 0 ≤ coveringRadius X pts := let ⟨x, hx⟩ := hX_ne
    (designDist_nonneg x pts).trans (designDist_le_coveringRadius hX_compact pts hx)
  have hcov : ∀ r, X ⊆ ballUnion pts r ↔ coveringRadius X pts ≤ r := fun r ↦
    (forall₂_congr fun _ _ ↦ designDist_le_iff_mem_ballUnion.symm).trans
      ⟨fun h ↦ coveringRadius_eq_sSup_designDist X pts ▸
          csSup_le (hX_ne.image _) (forall_mem_image.2 h),
        fun hr _ hx ↦ (designDist_le_coveringRadius hX_compact pts hx).trans hr⟩
  exact ⟨hatt, hnn, hcov, fun r ↦ (hcov r).trans ⟨fun hr ↦ ⟨hnn.trans hr, hr⟩, And.right⟩⟩

/-- Infimal-radius characterization of `coveringRadius X pts` over full coverings. -/
theorem coveringRadius_eq_sInf_ballUnion [NeZero n] (hX_compact : IsCompact X)
    (hX_ne : X.Nonempty) (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    coveringRadius X pts = sInf {r : ℝ | 0 ≤ r ∧ X ⊆ ballUnion pts r} := by
  have hb := coveringRadius_basic hX_compact hX_ne pts
  have hm : coveringRadius X pts ∈ {r : ℝ | 0 ≤ r ∧ X ⊆ ballUnion pts r} :=
    ⟨hb.2.1, (hb.2.2.1 _).mpr le_rfl⟩
  exact le_antisymm (le_csInf ⟨_, hm⟩ fun _ hr ↦ (hb.2.2.1 _).mp hr.2)
    (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ hm)

private lemma designDist_lipschitz_point [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) : LipschitzWith 1 (fun x ↦ designDist x pts) :=
  LipschitzWith.of_le_add fun x y ↦ sub_le_iff_le_add.mp <| by
    nth_rw 2 [designDist_def]; rw [Finset.le_inf'_iff]; intro j _
    linarith [designDist_le x pts j, dist_triangle x y (pts j)]

/-- `pts ↦ coveringRadius X pts` is `1`-Lipschitz (hence continuous) on nonempty compact `X`. -/
theorem lipschitzWith_one_coveringRadius [NeZero n] (hX_compact : IsCompact X)
    (hX_ne : X.Nonempty) : LipschitzWith 1 (coveringRadius (n := n) X) :=
  LipschitzWith.of_le_add fun p₁ p₂ ↦ by
    rw [← (coveringRadius_basic hX_compact hX_ne p₁).2.2.1]; intro x hx
    rw [← designDist_le_iff_mem_ballUnion]
    have hstep : designDist x p₁ - dist p₁ p₂ ≤ designDist x p₂ := by
      nth_rw 2 [designDist_def]; rw [Finset.le_inf'_iff]; intro j _
      linarith [designDist_le x p₁ j, dist_triangle_right x (p₁ j) (p₂ j),
        dist_le_pi_dist p₁ p₂ j]
    linarith [designDist_le_coveringRadius hX_compact p₂ hx]

/-- Existence of an optimal `n`-point covering design in nonempty compact `X`. -/
theorem exists_isMinOn_coveringRadius [NeZero n] (hX_compact : IsCompact X) (hX_ne : X.Nonempty) :
    ∃ pts_star : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, pts_star j ∈ X) ∧
      IsMinOn (coveringRadius X) {pts | ∀ j, pts j ∈ X} pts_star ∧
      coveringRadius X pts_star =
        sInf ((coveringRadius X) ''
          {pts : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j, pts j ∈ X}) := by
  let D : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {pts | ∀ j, pts j ∈ X}
  have hDc : IsCompact D := (show D = Set.pi univ (fun _ : Fin n ↦ X) by ext; simp [D]) ▸
    isCompact_univ_pi fun _ ↦ hX_compact
  obtain ⟨p₀, hm, hmin⟩ := hDc.exists_isMinOn ⟨fun _ ↦ hX_ne.some, fun _ ↦ hX_ne.some_mem⟩
    (lipschitzWith_one_coveringRadius hX_compact hX_ne).continuous.continuousOn
  exact ⟨p₀, hm, hmin, le_antisymm (le_csInf ⟨_, p₀, hm, rfl⟩ (forall_mem_image.2 hmin))
    (csInf_le ⟨0, forall_mem_image.2 fun p _ ↦ (coveringRadius_basic hX_compact hX_ne p).2.1⟩
      ⟨p₀, hm, rfl⟩)⟩

/-- Sukharev's minimax upper bound on `X` for `L`-Lipschitz objectives. -/
theorem sukharev_minimax_bound [NeZero n] (hX_compact : IsCompact X) (hX_ne : X.Nonempty)
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} (hpts : ∀ j, pts j ∈ X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzOnWith L f X) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (pts j)) - sInf (f '' X) ≤
      (L : ℝ) * coveringRadius X pts := by
  have hc : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (pts j)) -
      (L : ℝ) * coveringRadius X pts ≤ sInf (f '' X) :=
    le_csInf (hX_ne.image f) <| forall_mem_image.2 fun x hx ↦ by
      obtain ⟨j, hj⟩ := designDist_le_iff.mp (designDist_le_coveringRadius hX_compact pts hx)
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hf) (pts j) (hpts j) x hx
      rw [Real.dist_eq, dist_comm] at hlip
      have hfle := (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hj L.coe_nonneg))
      linarith [Finset.inf'_le (fun k ↦ f (pts k)) (Finset.mem_univ j)]
  linarith

/-- Worst-case sharpness of Sukharev's minimax bound via `x ↦ -(L : ℝ) * designDist x pts`. -/
theorem sukharev_worst_case_sharp [NeZero n] (hX_compact : IsCompact X) (hX_ne : X.Nonempty)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(L : ℝ) * designDist x pts
    LipschitzOnWith L f X ∧ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f (pts j)) -
      sInf (f '' X) = (L : ℝ) * coveringRadius X pts := by
  intro f
  have hlip : LipschitzWith L f := LipschitzWith.of_le_add_mul L fun x y ↦ by
    have hd := (designDist_lipschitz_point pts).le_add_mul y x
    rw [NNReal.coe_one, one_mul, dist_comm] at hd
    have hm := mul_le_mul_of_nonneg_left hd L.coe_nonneg; simp only [f]; linarith
  have hval : ∀ j : Fin n, f (pts j) = 0 := fun j ↦ by
    simp [f, le_antisymm ((designDist_le (pts j) pts j).trans (by simp)) (designDist_nonneg _ _)]
  obtain ⟨x_s, hx_s, hcr⟩ := (coveringRadius_basic hX_compact hX_ne pts).1
  have hlb : ∀ y ∈ f '' X, -(L : ℝ) * coveringRadius X pts ≤ y := forall_mem_image.2 fun x hx ↦ by
    simp only [f, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (designDist_le_coveringRadius hX_compact pts hx) L.coe_nonneg)
  have hsInf : sInf (f '' X) = -(L : ℝ) * coveringRadius X pts :=
    le_antisymm (csInf_le ⟨_, hlb⟩ ⟨x_s, hx_s, by simp [f, hcr]⟩) (le_csInf (hX_ne.image f) hlb)
  exact ⟨hlip.lipschitzOnWith, by simp [hval, hsInf]⟩
end CoveringGeometry

section SublevelAndMinimizers
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}

/-- Global infimum `inf_{x ∈ X} f(x)` of `f` on `X`. -/
noncomputable def globalInf (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sInf (f '' X)
theorem globalInf_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : globalInf f X = sInf (f '' X) := by rfl

/-- Objective `δ`-sublevel set `{x ∈ X | f x - globalInf f X ≤ δ}`. -/
noncomputable def sublevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | f x - globalInf f X ≤ δ}
theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    sublevelSet f X δ = {x ∈ X | f x - globalInf f X ≤ δ} := by rfl
@[simp] theorem mem_sublevelSet {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sublevelSet f X δ ↔ x ∈ X ∧ f x - globalInf f X ≤ δ := by rfl

/-- Global minimizer set `{x ∈ X | f x = globalInf f X}`. -/
noncomputable def minimizerSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | f x = globalInf f X}
theorem minimizerSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    minimizerSet f X = {x ∈ X | f x = globalInf f X} := by rfl
@[simp] theorem mem_minimizerSet {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ minimizerSet f X ↔ x ∈ X ∧ f x = globalInf f X := by rfl

/-- Union of restricted `ε`-balls around all global minimizers of `f` on `X`. -/
noncomputable def minimizerBalls (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x_star ∈ minimizerSet f X, restrictedBall X x_star ε
theorem minimizerBalls_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    minimizerBalls f X ε = ⋃ x_star ∈ minimizerSet f X, restrictedBall X x_star ε := by rfl
@[simp] theorem mem_minimizerBalls {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ minimizerBalls f X ε ↔ ∃ x_star ∈ minimizerSet f X, x ∈ X ∧ dist x x_star ≤ ε := by
  simp only [minimizerBalls_def, mem_iUnion, mem_restrictedBall, exists_prop]

/-- Forward inclusion `minimizerBalls f X ε ⊆ sublevelSet f X δ` under finite `minimizerSet`. -/
theorem exists_minimizerBalls_subset_sublevelSet (hfin : (minimizerSet f X).Finite)
    (hcont : ∀ x_star ∈ minimizerSet f X, ContinuousWithinAt f X x_star) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, minimizerBalls f X ε ⊆ sublevelSet f X δ := by
  rcases (minimizerSet f X).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, by simp [minimizerBalls_def, hemp]⟩
  · have hloc : ∀ x_s ∈ minimizerSet f X, ∃ r > 0, restrictedBall X x_s r ⊆ sublevelSet f X δ :=
      fun x_s hx_s ↦ by
        obtain ⟨r, hr, hb⟩ := Metric.continuousWithinAt_iff.mp (hcont x_s hx_s) δ hδ
        refine ⟨r / 2, half_pos hr, fun x hx ↦ ?_⟩; rw [mem_restrictedBall] at hx
        have hlt := hb hx.1 (hx.2.trans_lt (half_lt_self hr)); rw [Real.dist_eq, hx_s.2] at hlt
        exact ⟨hx.1, (le_abs_self _).trans hlt.le⟩
    choose rad hrp hrs using fun z : hfin.toFinset ↦ hloc z.1 (hfin.mem_toFinset.mp z.2)
    have hatt := Finset.attach_nonempty_iff.mpr (hfin.toFinset_nonempty.mpr hne)
    refine ⟨hfin.toFinset.attach.inf' hatt rad, (Finset.lt_inf'_iff hatt).mpr fun z _ ↦ hrp z,
      fun x hx ↦ ?_⟩
    obtain ⟨x_s, hx_s, hxX, hd⟩ := mem_minimizerBalls.mp hx
    let z : hfin.toFinset := ⟨x_s, hfin.mem_toFinset.mpr hx_s⟩
    exact hrs z (mem_restrictedBall.mpr
      ⟨hxX, hd.trans (Finset.inf'_le rad (Finset.mem_attach _ z))⟩)

/-- Explicit objective on `EuclideanSpace.unitCube 10` for the sublevel vs. minimizer-ball
counterexample. -/
noncomputable def errataDiscontinuousAwayObj (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  if ‖x‖ ≤ 1 / 4 then ‖x‖ else if x = constVec 10 1 then 1 else ‖x - constVec 10 1‖
theorem errataDiscontinuousAwayObj_def (x : EuclideanSpace ℝ (Fin 10)) :
    errataDiscontinuousAwayObj x =
      if ‖x‖ ≤ 1 / 4 then ‖x‖ else if x = constVec 10 1 then 1 else ‖x - constVec 10 1‖ := by rfl

/-- Counterexample on `EuclideanSpace.unitCube 10` showing continuity on a positive sublevel set
does not imply `sublevelSet f X δ ⊆ minimizerBalls f X 1` without lower semicontinuity. -/
theorem counterexample_sublevelSet_not_subset_minimizerBalls :
    let X₀ := EuclideanSpace.unitCube 10; let f₀ := errataDiscontinuousAwayObj
    globalInf f₀ X₀ = 0 ∧ minimizerSet f₀ X₀ = {constVec 10 0} ∧
      (∀ x ∈ sublevelSet f₀ X₀ (1 / 8), ContinuousAt f₀ x) ∧
      (∀ δ > 0, ¬ (sublevelSet f₀ X₀ δ ⊆ minimizerBalls f₀ X₀ 1)) ∧
      ∃ seq : ℕ → EuclideanSpace ℝ (Fin 10), (∀ j, seq j ∈ X₀) ∧ (∀ j, seq j ≠ constVec 10 1) ∧
        Tendsto seq atTop (nhds (constVec 10 1)) ∧
        (∀ δ > 0, ∀ᶠ j in atTop, seq j ∈ sublevelSet f₀ X₀ δ) ∧
        ∀ j, seq j ∉ minimizerBalls f₀ X₀ 1 := by
  intro X₀ f₀; have hcv0 : constVec 10 0 = 0 := by ext i; simp
  have hnn : ∀ x, 0 ≤ f₀ x := fun x ↦ by
    simp only [f₀, errataDiscontinuousAwayObj_def]; split_ifs <;> positivity
  have hf0 : f₀ (constVec 10 0) = 0 := by simp [f₀, errataDiscontinuousAwayObj_def, hcv0]
  have hm0 : constVec 10 0 ∈ X₀ := constVec_mem_unitCube 10 le_rfl zero_le_one
  have hinf : globalInf f₀ X₀ = 0 := le_antisymm
    (csInf_le ⟨0, forall_mem_image.2 fun x _ ↦ hnn x⟩ ⟨_, hm0, hf0⟩)
    (le_csInf ⟨0, _, hm0, hf0⟩ (forall_mem_image.2 fun x _ ↦ hnn x))
  have hmin : minimizerSet f₀ X₀ = {constVec 10 0} := by
    ext x; simp only [mem_minimizerSet, hinf, mem_singleton_iff]
    refine ⟨fun ⟨_, hfx⟩ ↦ ?_, fun h ↦ h ▸ ⟨hm0, hf0⟩⟩
    simp only [f₀, errataDiscontinuousAwayObj_def] at hfx; split_ifs at hfx with h1 h2
    · rw [norm_eq_zero.mp hfx, hcv0]
    · norm_num at hfx
    · exact False.elim (h2 (sub_eq_zero.mp (norm_eq_zero.mp hfx)))
  have hf_le : ∀ z, ‖z‖ ≤ 1 / 4 → f₀ z = ‖z‖ := fun z hz ↦
    (errataDiscontinuousAwayObj_def z).trans (ite_eq_left hz)
  have hf_gt : ∀ z, ¬ ‖z‖ ≤ 1 / 4 → z ≠ constVec 10 1 → f₀ z = ‖z - constVec 10 1‖ :=
    fun z hz hn ↦ (errataDiscontinuousAwayObj_def z).trans
      ((ite_eq_right hz).trans (ite_eq_right hn))
  have hcont : ∀ x ∈ sublevelSet f₀ X₀ (1 / 8), ContinuousAt f₀ x := fun x hx ↦ by
    rw [mem_sublevelSet, hinf, sub_zero] at hx; rcases hx with ⟨_, hfx⟩
    by_cases h1 : ‖x‖ ≤ 1 / 4
    · have hlt : ‖x‖ < 1 / 4 := by rw [hf_le x h1] at hfx; linarith
      exact continuous_norm.continuousAt.congr (Filter.EventuallyEq.symm <| by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        exact hf_le y hy.le)
    · have hne1 : x ≠ constVec 10 1 := fun heq ↦ by
        have hv : f₀ x = 1 :=
          (errataDiscontinuousAwayObj_def x).trans ((ite_eq_right h1).trans (ite_eq_left heq))
        linarith
      have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin 10) | 1 / 4 < ‖y‖} ∩ {constVec 10 1}ᶜ) :=
        (isOpen_lt continuous_const continuous_norm).inter isClosed_singleton.isOpen_compl
      exact ((continuous_id.sub continuous_const).norm).continuousAt.congr <|
        Filter.EventuallyEq.symm <| by
          filter_upwards [hopen.mem_nhds ⟨lt_of_not_ge h1, hne1⟩] with y hy
          exact hf_gt y (not_le.mpr (hy.1 : 1 / 4 < ‖y‖)) (hy.2 : y ≠ constVec 10 1)
  let seq : ℕ → EuclideanSpace ℝ (Fin 10) := fun j ↦ constVec 10 (1 - 1 / ((j : ℝ) + 2))
  have hj_le : ∀ j : ℕ, 1 / ((j : ℝ) + 2) ≤ 1 / 2 := fun j ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hj_pos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) := fun _ ↦ by positivity
  have hs_mem : ∀ j, seq j ∈ X₀ := fun j ↦
    constVec_mem_unitCube 10 (by linarith [hj_le j]) (by linarith [hj_pos j])
  have hs_ne : ∀ j, seq j ≠ constVec 10 1 := fun j h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 10) ↦ v 0) h
    simp only [seq, constVec_apply] at h0; linarith [hj_pos j]
  have hs_gt1 : ∀ j, 1 < ‖seq j‖ := fun j ↦ by
    have hsq := norm_sub_constVec_sq (seq j) 0; rw [hcv0, sub_zero] at hsq
    simp only [seq, constVec_apply, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsq; nlinarith [hj_le j, norm_nonneg (seq j)]
  have hs_nb : ∀ j, seq j ∉ minimizerBalls f₀ X₀ 1 := fun j hm ↦ by
    rw [mem_minimizerBalls, hmin] at hm; rcases hm with ⟨_, rfl, _, hd⟩
    rw [hcv0, dist_zero_right] at hd; linarith [hs_gt1 j]
  have hs_lim : Tendsto seq atTop (nhds (constVec 10 1)) := by
    have ht : Tendsto (fun j : ℕ ↦ 1 - ((j : ℝ) + 2)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
    simpa using (ht.smul_const (constVec 10 1)).congr fun j ↦ by ext i; simp [seq, one_div]
  have hs_ev : ∀ δ > 0, ∀ᶠ j in atTop, seq j ∈ sublevelSet f₀ X₀ δ := fun δ hδ ↦ by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hs_lim).eventually (gt_mem_nhds hδ)]
      with j hj
    exact ⟨hs_mem j, by
      rw [hinf, sub_zero, hf_gt (seq j) (not_le.mpr (by linarith [hs_gt1 j])) (hs_ne j)]
      exact hj.le⟩
  exact ⟨hinf, hmin, hcont, fun δ hδ hsub ↦ let ⟨j, hj⟩ := (hs_ev δ hδ).exists; hs_nb j (hsub hj),
    seq, hs_mem, hs_ne, hs_lim, hs_ev, hs_nb⟩

/-- Repaired converse under lower semicontinuity on nonempty compact `X`. -/
theorem exists_sublevelSet_subset_minimizerBalls_of_lowerSemicontinuousOn
    (hX_compact : IsCompact X) (hX_ne : X.Nonempty) (hf : LowerSemicontinuousOn f X) :
    (minimizerSet f X).Nonempty ∧ BddBelow (f '' X) ∧
      ∀ ε > 0, ∃ δ > 0, sublevelSet f X δ ⊆ minimizerBalls f X ε := by
  obtain ⟨x₀, hx₀, hmin₀⟩ := hf.exists_isMinOn hX_ne hX_compact
  have hbdd : BddBelow (f '' X) := ⟨f x₀, forall_mem_image.2 hmin₀⟩
  have hinf_eq : globalInf f X = f x₀ := le_antisymm (csInf_le hbdd ⟨x₀, hx₀, rfl⟩)
    (le_csInf (hX_ne.image f) (forall_mem_image.2 hmin₀))
  refine ⟨⟨x₀, hx₀, hinf_eq.symm⟩, hbdd, fun ε hε ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x_s ∈ minimizerSet f X, ball x_s ε
  let K : Set (EuclideanSpace ℝ (Fin d)) := X \ U
  have hKc : IsCompact K :=
    hX_compact.inter_right (isOpen_biUnion fun _ _ ↦ isOpen_ball).isClosed_compl
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    obtain ⟨x_s, hx_s, hd⟩ := mem_iUnion₂.mp (by_contra fun hnot ↦ hK_emp.subset ⟨hz.1, hnot⟩)
    exact mem_minimizerBalls.mpr ⟨x_s, hx_s, hz.1, hd.le⟩
  · obtain ⟨y, hyK, hy_min⟩ := (hf.mono sdiff_subset).exists_isMinOn hK_ne hKc
    have hyn : y ∉ minimizerSet f X := fun hm ↦ hyK.2 (mem_iUnion₂.mpr ⟨y, hm, mem_ball_self hε⟩)
    have hlt : globalInf f X < f y := lt_of_le_of_ne (csInf_le hbdd ⟨y, hyK.1, rfl⟩)
      fun heq ↦ hyn ⟨hyK.1, heq.symm⟩
    refine ⟨(f y - globalInf f X) / 2, half_pos (sub_pos.mpr hlt), fun z hz ↦ ?_⟩
    obtain ⟨x_s, hx_s, hd⟩ := mem_iUnion₂.mp (by_contra fun hnot ↦ by
      linarith [show f y ≤ f z from hy_min ⟨hz.1, hnot⟩, hz.2])
    exact mem_minimizerBalls.mpr ⟨x_s, hx_s, hz.1, hd.le⟩

/-- Equivalence of visiting `sublevelSet f X δ` and `minimizerBalls f X ε` under LSC. -/
theorem sublevelSet_visits_iff_minimizerBalls (hX_compact : IsCompact X) (hX_ne : X.Nonempty)
    (hfin : (minimizerSet f X).Finite) (hf_lsc : LowerSemicontinuousOn f X)
    (hcont : ∀ x_star ∈ minimizerSet f X, ContinuousWithinAt f X x_star)
    (seq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ((∀ δ > 0, ∃ᶠ j in atTop, seq j ∈ sublevelSet f X δ) ↔
        ∀ ε > 0, ∃ᶠ j in atTop, seq j ∈ minimizerBalls f X ε) ∧
      ((∀ δ > 0, ∃ j, seq j ∈ sublevelSet f X δ) ↔
        ∀ ε > 0, ∃ j, seq j ∈ minimizerBalls f X ε) := by
  have hlsc := (exists_sublevelSet_subset_minimizerBalls_of_lowerSemicontinuousOn
    hX_compact hX_ne hf_lsc).2.2
  refine ⟨⟨fun h ε hε ↦ ?_, fun h δ hδ ↦ ?_⟩, ⟨fun h ε hε ↦ ?_, fun h δ hδ ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hsub⟩ := hlsc ε hε; exact (h δ hδ).mono fun _ hj ↦ hsub hj
  · obtain ⟨ε, hε, hsub⟩ := exists_minimizerBalls_subset_sublevelSet hfin hcont hδ
    exact (h ε hε).mono fun _ hj ↦ hsub hj
  · obtain ⟨δ, hδ, hsub⟩ := hlsc ε hε; obtain ⟨j, hj⟩ := h δ hδ; exact ⟨j, hsub hj⟩
  · obtain ⟨ε, hε, hsub⟩ := exists_minimizerBalls_subset_sublevelSet hfin hcont hδ
    obtain ⟨j, hj⟩ := h ε hε; exact ⟨j, hsub hj⟩
end SublevelAndMinimizers

section GeneralGRS
variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional expectation bridge from `q ≤ᵐ P[1_E | 𝓕 j]` to `q * P.real H ≤ P.real (H ∩ E)`. -/
theorem condExp_indicator_ge_imp_measureReal_inter_ge (𝓕 : Filtration ℕ mΩ) {j : ℕ} {E : Set Ω}
    (hE : MeasurableSet E) {q : ℝ} (hq : (fun _ : Ω ↦ q) ≤ᵐ[P] P[E.indicator (1 : Ω → ℝ) | 𝓕 j])
    {H : Set Ω} (hH : MeasurableSet[𝓕 j] H) : q * P.real H ≤ P.real (H ∩ E) := by
  have hint : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hE
  have hle : ∫ _ in H, q ∂P ≤ ∫ ω in H, (P[E.indicator (1 : Ω → ℝ) | 𝓕 j]) ω ∂P :=
    integral_mono_ae (integrable_const q).integrableOn integrable_condExp.integrableOn
      (ae_restrict_of_ae hq)
  have hce : ∫ ω in H, (P[E.indicator (1 : Ω → ℝ) | 𝓕 j]) ω ∂P =
      ∫ ω in H, E.indicator (1 : Ω → ℝ) ω ∂P := setIntegral_condExp (𝓕.le j) hint hH
  rw [setIntegral_const, smul_eq_mul, mul_comm, hce, setIntegral_indicator hE] at hle
  simpa [setIntegral_const] using hle

/-- Exact finite-horizon miss-probability bound for an adaptive GRS sequence over `[m, m + n)`. -/
theorem grs_miss_prob_range_Ico_le (𝓕 : Filtration ℕ mΩ) (X : ℕ → Ω → α) (B : Set α)
    (hmeas : ∀ j, MeasurableSet[𝓕 (j + 1)] {ω | X j ω ∈ B}) {q : ℕ → ℝ}
    (hstep : ∀ j (H : Set Ω), MeasurableSet[𝓕 j] H →
      q j * P.real H ≤ P.real (H ∩ {ω | X j ω ∈ B})) (m n : ℕ) :
    P.real (⋂ j ∈ Finset.Ico m (m + n), {ω | X j ω ∉ B}) ≤ ∏ j ∈ Finset.Ico m (m + n), (1 - q j) ∧
      ∏ j ∈ Finset.Ico m (m + n), (1 - q j) ≤ Real.exp (- ∑ j ∈ Finset.Ico m (m + n), q j) := by
  have hq1 : ∀ j, q j ≤ 1 := fun j ↦ by
    have h1 := hstep j univ MeasurableSet.univ
    simp only [probReal_univ, mul_one, univ_inter] at h1; exact h1.trans measureReal_le_one
  have hind : ∀ k : ℕ, MeasurableSet[𝓕 (m + k)] (⋂ j ∈ Finset.Ico m (m + k), {ω | X j ω ∉ B}) ∧
      P.real (⋂ j ∈ Finset.Ico m (m + k), {ω | X j ω ∉ B}) ≤
        ∏ j ∈ Finset.Ico m (m + k), (1 - q j) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      let H : Set Ω := ⋂ j ∈ Finset.Ico m (m + k), {ω | X j ω ∉ B}
      let E : Set Ω := {ω | X (m + k) ω ∈ B}
      have hins := (Finset.insert_Ico_right_eq_Ico_add_one (Nat.le_add_right m k)).symm
      have hset : (⋂ j ∈ Finset.Ico m (m + k + 1), {ω | X j ω ∉ B}) = H \ E := by
        ext ω; simp only [hins, Finset.mem_insert, mem_iInter, Set.mem_sdiff, H, E, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inr hj), h (m + k) (Or.inl rfl)⟩,
          fun ⟨hH, hE⟩ j hj ↦ Or.elim hj (fun e ↦ e ▸ hE) (hH j)⟩
      rw [← Nat.add_assoc m k 1, hset, hins, Finset.prod_insert Finset.right_notMem_Ico]
      have hsplit := measureReal_inter_add_sdiff (s := H)
        (measurableSet_of_filtration (hmeas (m + k))) (μ := P)
      have hd : P.real (H \ E) ≤ (1 - q (m + k)) * P.real H := by linarith [hstep (m + k) H ih.1]
      exact ⟨(𝓕.mono (Nat.le_succ (m + k)) H ih.1).diff (hmeas (m + k)),
        hd.trans (mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr (hq1 (m + k))))⟩
  have hpe : ∀ s : Finset ℕ, ∏ j ∈ s, (1 - q j) ≤ Real.exp (- ∑ j ∈ s, q j) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, neg_add, Real.exp_add]
      exact mul_le_mul (Real.one_sub_le_exp_neg _) ih
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hq1 j)) (Real.exp_pos _).le
  exact ⟨(hind n).2, hpe _⟩

/-- Adaptive GRS Borel–Cantelli theorem: if `q j ≥ 0` and `¬ Summable q`, then `X j` visits `B`
infinitely often `P`-almost surely and with probability `1`. -/
theorem grs_infinitely_often_of_not_summable (𝓕 : Filtration ℕ mΩ) (X : ℕ → Ω → α) (B : Set α)
    (hmeas : ∀ j, MeasurableSet[𝓕 (j + 1)] {ω | X j ω ∈ B}) {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_div : ¬ Summable q)
    (hstep : ∀ j (H : Set Ω), MeasurableSet[𝓕 j] H →
      q j * P.real H ≤ P.real (H ∩ {ω | X j ω ∈ B})) :
    (∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ B) ∧ P {ω | ∃ᶠ j in atTop, X j ω ∈ B} = 1 := by
  have htend_full := (not_summable_iff_tendsto_nat_atTop_of_nonneg hq_nonneg).mp hq_div
  have htail_zero : ∀ m : ℕ, P (⋂ j ≥ m, {ω | X j ω ∉ B}) = 0 := fun m ↦ by
    let A : Set Ω := ⋂ j ≥ m, {ω | X j ω ∉ B}
    have htend_Ico : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m (m + n), q j) atTop atTop := by
      simp_rw [Finset.sum_Ico_eq_sub q (Nat.le_add_right m _), sub_eq_add_neg, Nat.add_comm m]
      exact tendsto_atTop_add_const_right atTop _ ((tendsto_add_atTop_iff_nat m).mpr htend_full)
    have hexp_zero := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend_Ico)
    have hbound : ∀ n : ℕ, P.real A ≤ Real.exp (- ∑ j ∈ Finset.Ico m (m + n), q j) := fun n ↦ by
      have hsub : A ⊆ ⋂ j ∈ Finset.Ico m (m + n), {ω | X j ω ∉ B} := fun ω hω ↦ by
        simp only [mem_iInter, Finset.mem_Ico, A] at hω ⊢; exact fun j hj ↦ hω j hj.1
      have hmiss := grs_miss_prob_range_Ico_le 𝓕 X B hmeas hstep m n
      exact (measureReal_mono hsub).trans (hmiss.1.trans hmiss.2)
    exact (measureReal_eq_zero_iff (h := measure_ne_top P A)).mp (le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hexp_zero (Eventually.of_forall hbound))
      measureReal_nonneg)
  have hae : ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ B := by
    rw [ae_iff, show {ω | ¬ ∃ᶠ j in atTop, X j ω ∈ B} = ⋃ m : ℕ, ⋂ j ≥ m, {ω | X j ω ∉ B}
      by ext ω; simp [not_frequently, eventually_atTop]]
    exact measure_iUnion_null htail_zero
  exact ⟨hae, (prob_compl_eq_zero_iff₀ (.of_compl (.of_null (ae_iff.mp hae)))).mp (ae_iff.mp hae)⟩

/-- Conditional-expectation form of the adaptive GRS Borel–Cantelli theorem. -/
theorem grs_infinitely_often_of_condExp_ge (𝓕 : Filtration ℕ mΩ) (X : ℕ → Ω → α) (B : Set α)
    (hmeas : ∀ j, MeasurableSet[𝓕 (j + 1)] {ω | X j ω ∈ B}) {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_div : ¬ Summable q)
    (hcond : ∀ j, (fun _ : Ω ↦ q j) ≤ᵐ[P] P[Set.indicator {ω | X j ω ∈ B} (1 : Ω → ℝ) | 𝓕 j]) :
    (∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ B) ∧ P {ω | ∃ᶠ j in atTop, X j ω ∈ B} = 1 :=
  grs_infinitely_often_of_not_summable 𝓕 X B hmeas hq_nonneg hq_div fun j _ hH ↦
    condExp_indicator_ge_imp_measureReal_inter_ge 𝓕
      (measurableSet_of_filtration (hmeas j)) (hcond j) hH
end GeneralGRS

/-- Noise-free running record value `min_{0 ≤ ℓ ≤ j} f(X_ℓ)`. -/
noncomputable def recordValue {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (j : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one (fun ℓ ↦ f (X ℓ ω))
theorem recordValue_def {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (j : ℕ) (ω : Ω) :
    recordValue f X j ω =
      (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one (fun ℓ ↦ f (X ℓ ω)) := by rfl
@[simp] theorem recordValue_zero {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (ω : Ω) :
    recordValue f X 0 ω = f (X 0 ω) := by simp [recordValue_def]
@[simp] theorem recordValue_succ {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (j : ℕ) (ω : Ω) :
    recordValue f X (j + 1) ω = min (recordValue f X j ω) (f (X (j + 1) ω)) := by
  simp only [recordValue_def]; refine le_antisymm (le_min ?_ ?_) ?_
  · rw [Finset.le_inf'_iff]; intro ℓ hℓ
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hℓ)))
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self (j + 1)))
  · rw [Finset.le_inf'_iff]; intro ℓ hℓ
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hℓ) with hlt | rfl
    · exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
    · exact min_le_right _ _

/-- First-attainment running record index satisfying `f(X_{i_j}) = recordValue f X j`. -/
noncomputable def recordIndex {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) : ℕ → Ω → ℕ
  | 0, _ => 0
  | j + 1, ω =>
      if f (X (j + 1) ω) < f (X (recordIndex f X j ω) ω) then j + 1 else recordIndex f X j ω
@[simp] theorem recordIndex_zero {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (ω : Ω) :
    recordIndex f X 0 ω = 0 := by rfl
@[simp] theorem recordIndex_succ {Ω α : Type*} (f : α → ℝ) (X : ℕ → Ω → α) (j : ℕ) (ω : Ω) :
    recordIndex f X (j + 1) ω =
      if f (X (j + 1) ω) < f (X (recordIndex f X j ω) ω) then j + 1 else recordIndex f X j ω := by
  rfl

section EuclideanGRS
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {X_set : Set (EuclideanSpace ℝ (Fin d))}

/-- Subsequence convergence to `minimizerSet` when `X j` visits every `minimizerBalls` i.o. -/
theorem grs_subseq_converges_to_minimizerSet (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvisit : ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ minimizerBalls f X_set ε) :
    (∀ᵐ ω ∂P, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ Metric.infDist (X (φ k) ω) (minimizerSet f X_set)) atTop (nhds 0)) ∧
      ((minimizerSet f X_set).Finite → BddBelow (f '' X_set) →
        (∀ x_star ∈ minimizerSet f X_set, ContinuousWithinAt f X_set x_star) →
        ∀ᵐ ω ∂P, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k ↦ Metric.infDist (X (φ k) ω) (minimizerSet f X_set)) atTop (nhds 0) ∧
          Tendsto (fun k ↦ f (X (φ k) ω)) atTop (nhds (globalInf f X_set))) := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∃ᶠ j in atTop, X j ω ∈ minimizerBalls f X_set (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.mpr fun k ↦ hvisit (1 / ((k : ℝ) + 1)) (by positivity)
  have h1_div := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdist : ∀ {ω} {φ : ℕ → ℕ},
      (∀ k : ℕ, X (φ k) ω ∈ minimizerBalls f X_set (1 / ((k : ℝ) + 1))) →
      Tendsto (fun k ↦ Metric.infDist (X (φ k) ω) (minimizerSet f X_set)) atTop (nhds 0) :=
    fun hmem ↦ squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ by
      obtain ⟨x_s, hx_s, _, hd⟩ := mem_minimizerBalls.mp (hmem k)
      exact (Metric.infDist_le_dist_of_mem hx_s).trans hd) h1_div
  refine ⟨hae_all.mono fun ω hω ↦ let ⟨φ, hmo, hm⟩ := extraction_forall_of_frequently hω
      ⟨φ, hmo, hdist hm⟩,
    fun hfin hbdd hcont ↦ hae_all.mono fun ω hω ↦ ?_⟩
  obtain ⟨φ, hmo, hmem⟩ := extraction_forall_of_frequently hω
  refine ⟨φ, hmo, hdist hmem, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨ε, hε, hsub⟩ := exists_minimizerBalls_subset_sublevelSet hfin hcont (half_pos hδ)
  obtain ⟨K, hK⟩ := (h1_div.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨x_s, hx_s, hxX, hd⟩ := mem_minimizerBalls.mp (hmem k)
  have hk_sub := hsub (mem_minimizerBalls.mpr ⟨x_s, hx_s, hxX, hd.trans (hK k hk).le⟩)
  have hge : globalInf f X_set ≤ f (X (φ k) ω) :=
    globalInf_def f X_set ▸ csInf_le hbdd ⟨_, hk_sub.1, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; exact hk_sub.2.trans_lt (half_lt_self hδ)

/-- Index attainment, antitonicity, measurability, and lower bound of `recordValue`. -/
theorem recordValue_basic_properties (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    (∀ j ω, recordIndex f X j ω ≤ j ∧ f (X (recordIndex f X j ω) ω) = recordValue f X j ω) ∧
      (∀ ω, Antitone (fun j ↦ recordValue f X j ω)) ∧
      (Measurable f → (∀ j, Measurable (X j)) → ∀ j, Measurable (recordValue f X j)) ∧
      ∀ {X_set : Set (EuclideanSpace ℝ (Fin d))}, BddBelow (f '' X_set) →
        ∀ ω, (∀ j, X j ω ∈ X_set) → ∀ j, globalInf f X_set ≤ recordValue f X j ω := by
  refine ⟨fun j ω ↦ ?_, fun ω ↦ antitone_nat_of_succ_le fun j ↦ by simp,
    fun hf hX j ↦ ?_, fun hbdd ω hmem j ↦ ?_⟩
  · induction j with
    | zero => simp
    | succ j ih =>
      simp only [recordIndex_succ, recordValue_succ]; split_ifs with hlt
      · exact ⟨le_rfl, (min_eq_right (ih.2 ▸ hlt.le)).symm⟩
      · exact ⟨ih.1.trans (Nat.le_succ j), ih.2.trans (min_eq_left (not_lt.mp (ih.2 ▸ hlt))).symm⟩
  · induction j with
    | zero => rw [funext (recordValue_zero f X)]; exact hf.comp (hX 0)
    | succ j ih => rw [funext (recordValue_succ f X j)]; exact ih.min (hf.comp (hX (j + 1)))
  · rw [recordValue_def, Finset.le_inf'_iff]; exact fun ℓ _ ↦ csInf_le hbdd ⟨X ℓ ω, hmem ℓ, rfl⟩

/-- Almost-sure, mean, and mean-square convergence of noise-free record values to `globalInf`. -/
theorem tendsto_recordValue_ae_and_moments (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hbdd_below : BddBelow (f '' X_set)) (hmem : ∀ j ω, X j ω ∈ X_set)
    (harrive : ∀ δ > 0, ∀ᵐ ω ∂P, ∃ j, X j ω ∈ sublevelSet f X_set δ) :
    (∀ᵐ ω ∂P, Tendsto (fun j ↦ recordValue f X j ω) atTop (nhds (globalInf f X_set))) ∧
      (∀ [IsProbabilityMeasure P], Measurable f → (∀ j, Measurable (X j)) →
        BddAbove (f '' X_set) →
        Tendsto (fun j ↦ ∫ ω, recordValue f X j ω ∂P) atTop (nhds (globalInf f X_set)) ∧
          Tendsto (fun j ↦ ∫ ω, (recordValue f X j ω - globalInf f X_set) ^ 2 ∂P)
            atTop (nhds 0)) := by
  have props := recordValue_basic_properties f X
  have hae : ∀ᵐ ω ∂P, Tendsto (fun j ↦ recordValue f X j ω) atTop (nhds (globalInf f X_set)) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ harrive (1 / ((k : ℝ) + 1)) (by positivity)]
      with ω hω
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨j₀, hj₀⟩ := hω k
    refine ⟨j₀, fun j hj ↦ ?_⟩
    have hlow := props.2.2.2 hbdd_below ω (hmem · ω) j
    have hup : recordValue f X j ω ≤ f (X j₀ ω) := (props.2.1 ω hj).trans <| by
      dsimp only; rw [recordValue_def]
      exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self j₀))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith [hj₀.2]
  refine ⟨hae, fun hf_m hX_m hbdd_above ↦ ?_⟩
  have hIcc : ∀ j ω, globalInf f X_set ≤ recordValue f X j ω ∧
      recordValue f X j ω ≤ sSup (f '' X_set) := fun j ω ↦
    ⟨props.2.2.2 hbdd_below ω (hmem · ω) j, ((props.2.1 ω (Nat.zero_le j)).trans (by simp)).trans
      (le_csSup hbdd_above ⟨X 0 ω, hmem 0 ω, rfl⟩)⟩
  let a := |globalInf f X_set|; let b := |sSup (f '' X_set)|; let M : ℝ := max a b
  have hdom1 : ∀ j, ∀ᵐ ω ∂P, ‖recordValue f X j ω‖ ≤ M := fun j ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hIcc j ω).1, neg_abs_le (globalInf f X_set), le_max_left a b],
      by linarith [(hIcc j ω).2, le_abs_self (sSup (f '' X_set)), le_max_right a b]⟩
  let C : ℝ := (sSup (f '' X_set) - globalInf f X_set) ^ 2
  have hdom2 : ∀ j, ∀ᵐ ω ∂P, ‖(recordValue f X j ω - globalInf f X_set) ^ 2‖ ≤ C := fun j ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hIcc j ω).1) (sub_le_sub_right (hIcc j ω).2 _) 2
  have hae_sq := hae.mono fun ω hω ↦ by
    have h0 := hω.sub_const (globalInf f X_set); rw [sub_self] at h0; simpa using h0.pow 2
  refine ⟨?_, ?_⟩
  · simpa [integral_const] using tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ M)
      (fun j ↦ (props.2.2.1 hf_m hX_m j).aestronglyMeasurable) (integrable_const M) hdom1 hae
  · simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ C)
      (fun j ↦ (((props.2.2.1 hf_m hX_m j).sub_const _).pow_const 2).aestronglyMeasurable)
      (integrable_const C) hdom2 hae_sq

/-- Almost-sure density in `X_set` when `X j` visits every `restrictedBall X_set x ε` i.o. -/
theorem grs_dense_ae_of_restrictedBall (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvisit : ∀ x ∈ X_set, ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ restrictedBall X_set x ε) :
    (∀ᵐ ω ∂P, X_set ⊆ closure (Set.range fun j ↦ X j ω)) ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, (minimizerSet f X_set).Nonempty →
        ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ minimizerBalls f X_set ε := by
  obtain ⟨D, hD_cnt, hD_sub, hD_cl⟩ := TopologicalSpace.exists_countable_dense_subset X_set
  have hae_D : ∀ᵐ ω ∂P, ∀ y ∈ D, ∀ k : ℕ,
      ∃ᶠ j in atTop, X j ω ∈ restrictedBall X_set y (1 / ((k : ℝ) + 1)) :=
    (ae_ball_iff hD_cnt).mpr fun y hy ↦
      ae_all_iff.mpr fun k ↦ hvisit y (hD_sub hy) (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨hae_D.mono fun ω hω z hz ↦ Metric.mem_closure_iff.mpr fun r hr ↦ ?_,
    fun {f} ⟨x_s, hx_s⟩ ε hε ↦ (hvisit x_s hx_s.1 ε hε).mono fun ω hω ↦ hω.mono fun j hj ↦ by
      rw [mem_restrictedBall] at hj; exact mem_minimizerBalls.mpr ⟨x_s, hx_s, hj.1, hj.2⟩⟩
  obtain ⟨y, hyD, hzy⟩ := Metric.mem_closure_iff.mp (hD_cl hz) (r / 2) (half_pos hr)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨j, hj⟩ := (hω y hyD k).exists; rw [mem_restrictedBall] at hj
  exact ⟨X j ω, mem_range_self j, (dist_triangle_right z (X j ω) y).trans_lt
    ((add_lt_add hzy (hj.2.trans_lt hk)).trans_eq (add_halves r))⟩

/-- Uniform positive volume lower bound for `restrictedBall` on compact convex `X_set`. -/
theorem exists_pos_le_volumeReal_restrictedBall_of_convex (hX_compact : IsCompact X_set)
    (hX_conv : Convex ℝ X_set) (hX_vol : 0 < volume.real X_set) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ x ∈ X_set, c ≤ volume.real (restrictedBall X_set x ε) := by
  have hXf : volume X_set ≠ ∞ := hX_compact.measure_lt_top.ne
  let R : ℝ := Metric.diam X_set + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  let t : ℝ := min 1 (ε / R)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε hR_pos)
  have ht_R : t * R ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le).trans_eq
    (div_mul_cancel₀ ε hR_pos.ne')
  refine ⟨t ^ d * volume.real X_set, mul_pos (pow_pos ht_pos d) hX_vol, fun x hx ↦ ?_⟩
  have hsub : AffineMap.homothety x t '' X_set ⊆ restrictedBall X_set x ε := by
    rintro _ ⟨z, hz, rfl⟩; rw [mem_restrictedBall]
    have hhom : AffineMap.homothety x t z = (1 - t) • x + t • z := by
      simp [AffineMap.homothety_def, vsub_eq_sub, vadd_eq_add]; module
    refine ⟨hhom ▸ hX_conv hx hz (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
      (sub_add_cancel 1 t), ?_⟩
    rw [dist_eq_norm, AffineMap.homothety_apply]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, ← dist_eq_norm]
    have hdR : dist z x ≤ R := (Metric.dist_le_diam_of_mem hX_compact.isBounded hz hx).trans
      (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hdR ht_pos.le).trans ht_R
  have hrb_fin : volume (restrictedBall X_set x ε) ≠ ∞ :=
    restrictedBall_def X_set x ε ▸ ne_top_of_le_ne_top hXf (measure_mono inter_subset_left)
  have hhom_vol : volume.real (AffineMap.homothety x t '' X_set) = t ^ d * volume.real X_set := by
    rw [Measure.real, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos ht_pos d), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht_pos.le d), Measure.real]
  exact hhom_vol ▸ measureReal_mono hsub hrb_fin

/-- Lower bound for a mixture law `α • lebesgueUniformOn X_set + (1 - α) • Q` (`0 ≤ α ≤ 1`). -/
theorem mixture_measureReal_ge_lebesgueUniformOn (X_set B : Set (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure Q] : α * (lebesgueUniformOn X_set).real B ≤
      (ENNReal.ofReal α • lebesgueUniformOn X_set + ENNReal.ofReal (1 - α) • Q).real B := by
  have h1 : (ENNReal.ofReal α • lebesgueUniformOn X_set) B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (lebesgueUniformOn X_set) B)
  have h2 : (ENNReal.ofReal (1 - α) • Q) B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q B)
  rw [measureReal_add_apply h1 h2]
  simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
  linarith [mul_nonneg (sub_nonneg.mpr hα1) (ENNReal.toReal_nonneg (a := Q B))]
end EuclideanGRS

/-- Adaptive mixture GRS convergence on a compact convex region `X_set` of positive volume. -/
theorem grs_mixture_dense_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) {d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_compact : IsCompact X_set)
    (hX_conv : Convex ℝ X_set) (hX_vol : 0 < volume.real X_set)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX_adapted : ∀ j, Measurable[𝓕 (j + 1)] (X j))
    {α : ℕ → ℝ} (hα_nonneg : ∀ j, 0 ≤ α j) (hα_div : ¬ Summable α)
    (hmix : ∀ j (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B → B ⊆ X_set →
      (fun _ : Ω ↦ α j * (lebesgueUniformOn X_set).real B) ≤ᵐ[P]
        P[Set.indicator {ω | X j ω ∈ B} (1 : Ω → ℝ) | 𝓕 j]) :
    (∀ x ∈ X_set, ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ restrictedBall X_set x ε) ∧
      (∀ᵐ ω ∂P, X_set ⊆ closure (Set.range fun j ↦ X j ω)) ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, (minimizerSet f X_set).Nonempty →
        ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ minimizerBalls f X_set ε := by
  have hXm : MeasurableSet X_set := hX_compact.isClosed.measurableSet
  have hvisit : ∀ x ∈ X_set, ∀ ε > 0,
      ∀ᵐ ω ∂P, ∃ᶠ j in atTop, X j ω ∈ restrictedBall X_set x ε := fun x hx ε hε ↦ by
    obtain ⟨c, hc_pos, hc_le⟩ :=
      exists_pos_le_volumeReal_restrictedBall_of_convex hX_compact hX_conv hX_vol hε
    let B := restrictedBall X_set x ε
    have hBm : MeasurableSet B := by
      rw [show B = _ from restrictedBall_def X_set x ε]
      exact hXm.inter isClosed_closedBall.measurableSet
    have hBs : B ⊆ X_set := by
      rw [show B = _ from restrictedBall_def X_set x ε]; exact inter_subset_left
    have hp_pos : 0 < (lebesgueUniformOn X_set).real B := by
      rw [lebesgueUniformOn_real_of_subset hXm hBs]
      exact div_pos (hc_pos.trans_le (hc_le x hx)) hX_vol
    have hq_div : ¬ Summable (fun j ↦ α j * (lebesgueUniformOn X_set).real B) := fun hsum ↦ by
      have hsum_α := hsum.mul_right ((lebesgueUniformOn X_set).real B)⁻¹
      simp only [mul_inv_cancel_right₀ hp_pos.ne'] at hsum_α; exact hα_div hsum_α
    exact (grs_infinitely_often_of_condExp_ge 𝓕 X B (fun j ↦ hX_adapted j hBm)
      (fun j ↦ mul_nonneg (hα_nonneg j) hp_pos.le) hq_div (fun j ↦ hmix j B hBm hBs)).1
  have hdense := grs_dense_ae_of_restrictedBall X hvisit
  exact ⟨hvisit, hdense.1, hdense.2⟩

end Papers.arxiv_2208_11542
