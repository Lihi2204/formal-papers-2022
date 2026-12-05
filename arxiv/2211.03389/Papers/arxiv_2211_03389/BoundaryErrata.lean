module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "A role of potential on
   L^{2}-estimates for some evolution equations", arXiv:2211.03389,
   https://arxiv.org/abs/2211.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03389.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Positive-Measure Boundary Counterexample for Localized Damped Waves (`arXiv:2211.03389v1`)

In one spatial dimension (`Space 1`), we construct an open dense subset `errataOpenSet ⊆ ℝ¹` of
Lebesgue measure at most `1 / 2` (hence with positive-measure topological frontier) and a
nonnegative bounded continuous potential `errataPotential ∈ BC(ℝ¹)` strictly positive on
`errataOpenSet`, vanishing on `errataOpenSetᶜ`, and decaying as `O(exp(-|x|²))` as `|x| → ∞`.

Testing the time-integrated damped-wave equation against shifted rescaled smooth cutoff functions
in `H²(ℝ¹)` refutes any uniform `(1 + t)⁻¹` `L²` decay constant across initial data supported in
`closure errataOpenSet = Set.univ` (`not_dampedWave_unguarded_closure_uniform_decay`). Applying the
Banach–Steinhaus uniform boundedness principle on the closed subspace of `L²(ℝ¹)` functions
vanishing almost everywhere on `errataOpenSet` upgrades this family of obstructions to a single
initial datum `(u₀, u₁) ∈ H¹(ℝ¹) × L²(ℝ¹)` satisfying all localized-potential hypotheses with
`L₀² = 0` whose unique weak solution admits no `(1 + t)⁻¹` `L²` decay bound for any constant
`C > 0` (`exists_dampedWave_unguarded_closure_counterexample`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03389.errataOpenSet`: open dense subset of `Space 1` with Lebesgue measure
  at most `1 / 2` and positive-measure frontier.
- `Papers.arxiv_2211_03389.errataPotential`: bounded continuous potential strictly positive on
  `errataOpenSet`, zero on `errataOpenSetᶜ`, and bounded above by `exp(-‖x‖²)`.
- `Papers.arxiv_2211_03389.exists_dampedWave_unguarded_closure_counterexample`: single-datum
  counterexample refuting data-dependent `(1 + t)⁻¹` `L²` decay under unguarded `closure Ω`
  support.
- `Papers.arxiv_2211_03389.not_dampedWave_unguarded_closure_uniform_decay`: refutation of a
  uniform `(1 + t)⁻¹` `L²` decay constant under unguarded `closure Ω` support.
- `Papers.arxiv_2211_03389.not_dampedWave_fast_decay_localized_without_frontier_null`: necessity
  of `volume (frontier Ω) = 0` in `dampedWave_fast_decay_localized`.
- `Papers.arxiv_2211_03389.exists_heat_factor_one_dissipation_counterexample`,
  `Papers.arxiv_2211_03389.exists_heat_factor_one_dissipation_testFunction_counterexample`:
  refutations of the factor-`1` heat norm-squared dissipation display identity in Section 4
  (for both `H²` and `C₀^∞` test-function initial data).

## Source correspondence

- `main.tex` lines 167–174 and line 448:
  boundary-support closure counterexample and Section 4 dissipation factor-`2` check.

## Formalization notes

Documents and refutes both compiled-source statement discrepancies cataloged in
`Papers/arxiv_2211_03389/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03389

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal Real
  RealInnerProductSpace Topology

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma pairing_rearrange {a b c d e f g : ℝ} (h : a + b + (c + d) = e) (hc : c = f)
    (hd : d = g) : a + b + f + g = e := by linarith

private lemma deriv_lb_of_pairing {f' u v1 v2 rhs r m mΔ nf : ℝ}
    (htp : f' + u + v1 + v2 = rhs) (hu : |u| ≤ 2 * m * nf)
    (hlap : |v1| ≤ 4 * mΔ * m * nf) (hpot : |v2| ≤ m * nf) (hrhs : r * nf ≤ rhs) :
    (r - (3 + 4 * mΔ) * m) * nf ≤ f' := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hlap).2, (abs_le.mp hpot).2]

/-! ### 1. One-Dimensional Open Dense Set of Small Lebesgue Measure -/

private def toReal1Equiv : Space 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_toReal1Equiv : MeasurePreserving toReal1Equiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma dist_toReal1 (y x : Space 1) : dist y x = dist (y 0) (x 0) := by
  rw [dist_eq_norm, Real.dist_eq, ← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma volume_ball_space1 (x : Space 1) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  have hpre : Metric.ball x r = toReal1Equiv ⁻¹' Metric.ball (toReal1Equiv x) r := by
    ext y; change dist y x < r ↔ dist (y 0) (x 0) < r; rw [dist_toReal1]
  rw [hpre, measurePreserving_toReal1Equiv.measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, Real.volume_ball]

private lemma volume_closedBall_space1 (x : Space 1) (r : ℝ) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
  have hpre : Metric.closedBall x r = toReal1Equiv ⁻¹' Metric.closedBall (toReal1Equiv x) r := by
    ext y; change dist y x ≤ r ↔ dist (y 0) (x 0) ≤ r; rw [dist_toReal1]
  rw [hpre, measurePreserving_toReal1Equiv.measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, Real.volume_closedBall]

/-- Countable union of exponentially shrinking open balls around a dense sequence in `Space 1`,
forming an open dense set of Lebesgue measure at most `1 / 2`. -/
def errataOpenSet : Set (Space 1) :=
  ⋃ k : ℕ, Metric.ball (TopologicalSpace.denseSeq (Space 1) k) ((1 / 2 : ℝ) ^ (k + 4))

/-- Unapplied definition of `errataOpenSet`. -/
theorem errataOpenSet_def :
    errataOpenSet =
      ⋃ k : ℕ, Metric.ball (TopologicalSpace.denseSeq (Space 1) k) ((1 / 2 : ℝ) ^ (k + 4)) := by
  rfl

/-- `errataOpenSet` is open in `Space 1`. -/
theorem isOpen_errataOpenSet : IsOpen errataOpenSet := by
  rw [errataOpenSet_def]; exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- `errataOpenSet` is dense in `Space 1`. -/
theorem dense_errataOpenSet : Dense errataOpenSet := by
  rw [errataOpenSet_def]
  refine (TopologicalSpace.denseRange_denseSeq (Space 1)).mono ?_
  rintro _ ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, Metric.mem_ball_self (by positivity)⟩

/-- The topological closure of `errataOpenSet` is the whole space `Space 1`. -/
@[simp] theorem closure_errataOpenSet : closure errataOpenSet = Set.univ :=
  dense_errataOpenSet.closure_eq

/-- The Lebesgue measure of `errataOpenSet` is at most `1 / 2`. -/
theorem volume_errataOpenSet_le : volume errataOpenSet ≤ (1 / 2 : ℝ≥0∞) := by
  rw [errataOpenSet_def]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  calc
    volume (⋃ k : ℕ, Metric.ball (TopologicalSpace.denseSeq (Space 1) k) ((1 / 2 : ℝ) ^ (k + 4)))
      ≤ ∑' k : ℕ,
          volume (Metric.ball (TopologicalSpace.denseSeq (Space 1) k) ((1 / 2 : ℝ) ^ (k + 4))) :=
      measure_iUnion_le _
    _ = ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ k) := by
      congr 1; ext k
      rw [volume_ball_space1, show (2 : ℝ) * (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ (k + 3) by ring,
        ENNReal.ofReal_pow (by positivity), hhalf, pow_add, mul_comm]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 3 * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞)⁻¹ ^ 3 * 2 := by rw [ENNReal.tsum_geometric_two]
    _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      have hmul : (2 : ℝ≥0∞)⁻¹ ^ 3 * 2 =
          ((2 : ℝ≥0∞)⁻¹ * 2) * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by ring
      rw [hmul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 1 / 2 := by
      rw [one_div]
      exact (mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr one_le_two) zero_le).trans
        (mul_one _).le

/-- The topological frontier of `errataOpenSet` equals `errataOpenSetᶜ` and has strictly positive
Lebesgue measure. -/
theorem volume_frontier_errataOpenSet_ne_zero : volume (frontier errataOpenSet) ≠ 0 := by
  have hfront : frontier errataOpenSet = errataOpenSetᶜ := by
    rw [frontier, closure_errataOpenSet, isOpen_errataOpenSet.interior_eq, compl_eq_univ_sdiff]
  rw [hfront]
  intro hnull
  have hcov : Metric.closedBall (0 : Space 1) 1 ⊆ errataOpenSet ∪ errataOpenSetᶜ := by
    rw [union_compl_self]; exact subset_univ _
  have hle : volume (Metric.closedBall (0 : Space 1) 1) ≤
      volume errataOpenSet + volume errataOpenSetᶜ :=
    (measure_mono hcov).trans (measure_union_le _ _)
  rw [volume_closedBall_space1, hnull, add_zero] at hle
  have hbad : (ENNReal.ofReal (2 * 1) : ℝ≥0∞) ≤ 1 / 2 := hle.trans volume_errataOpenSet_le
  norm_num at hbad

/-- The complement of `errataOpenSet` is nonempty. -/
theorem nonempty_compl_errataOpenSet : errataOpenSetᶜ.Nonempty := by
  rw [nonempty_compl]
  intro huniv
  apply volume_frontier_errataOpenSet_ne_zero
  rw [huniv, frontier_univ, measure_empty]

/-! ### 2. Localized Rapidly Decaying Potential and Vanishing-on-`Ω` Subspace -/

/-- Bounded continuous potential `x ↦ min(dist(x, Ωᶜ), exp(-‖x‖²))` on `Space 1`, strictly positive
on `errataOpenSet`, zero on `errataOpenSetᶜ`, and rapidly decaying at spatial infinity. -/
def errataPotential : BoundedPotential 1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Space 1 ↦ min (Metric.infDist x errataOpenSetᶜ) (Real.exp (-‖x‖ ^ 2)))
    ((Metric.continuous_infDist_pt errataOpenSetᶜ).min
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg))
    1
    fun x ↦ by
      have h0 : 0 ≤ min (Metric.infDist x errataOpenSetᶜ) (Real.exp (-‖x‖ ^ 2)) :=
        le_min Metric.infDist_nonneg (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact (min_le_right _ _).trans <| Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

/-- Unapplied definition of `errataPotential`. -/
theorem errataPotential_def :
    errataPotential = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Space 1 ↦ min (Metric.infDist x errataOpenSetᶜ) (Real.exp (-‖x‖ ^ 2)))
      ((Metric.continuous_infDist_pt errataOpenSetᶜ).min
        (Real.continuous_exp.comp (continuous_norm.pow 2).neg))
      1
      (fun x ↦ by
        have h0 : 0 ≤ min (Metric.infDist x errataOpenSetᶜ) (Real.exp (-‖x‖ ^ 2)) :=
          le_min Metric.infDist_nonneg (Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact (min_le_right _ _).trans <|
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) := by
  rfl

/-- Pointwise evaluation formula for `errataPotential`. -/
@[simp] theorem errataPotential_apply (x : Space 1) :
    errataPotential x = min (Metric.infDist x errataOpenSetᶜ) (Real.exp (-‖x‖ ^ 2)) := by
  rw [errataPotential_def, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- `errataPotential` is nonnegative everywhere on `Space 1`. -/
theorem errataPotential_nonneg (x : Space 1) : 0 ≤ errataPotential x := by
  rw [errataPotential_apply]; exact le_min Metric.infDist_nonneg (Real.exp_nonneg _)

/-- `errataPotential` is bounded above by `exp(-‖x‖²)` everywhere on `Space 1`. -/
theorem errataPotential_le_exp (x : Space 1) : errataPotential x ≤ Real.exp (-‖x‖ ^ 2) := by
  rw [errataPotential_apply]; exact min_le_right _ _

/-- `errataPotential` is strictly positive at every point of `errataOpenSet`. -/
theorem errataPotential_pos_on {x : Space 1} (hx : x ∈ errataOpenSet) :
    0 < errataPotential x := by
  rw [errataPotential_apply]
  have hclosed : IsClosed errataOpenSetᶜ := isClosed_compl_iff.mpr isOpen_errataOpenSet
  have hdist : 0 < Metric.infDist x errataOpenSetᶜ :=
    (hclosed.notMem_iff_infDist_pos nonempty_compl_errataOpenSet).mp (not_not.mpr hx)
  exact lt_min hdist (Real.exp_pos _)

/-- `errataPotential` vanishes identically outside `errataOpenSet`. -/
theorem errataPotential_eq_zero_of_notMem {x : Space 1} (hx : x ∉ errataOpenSet) :
    errataPotential x = 0 := by
  rw [errataPotential_apply, Metric.infDist_zero_of_mem hx, min_eq_left (Real.exp_nonneg _)]

private def zeroOnOpenSubmodule : Submodule ℝ (L2Space 1) :=
  LinearMap.ker (SobolevGreen.mulBoundedContL2 errataPotential : L2Space 1 →ₗ[ℝ] L2Space 1)

private instance instCompleteSpaceZeroOnOpenSubmodule : CompleteSpace zeroOnOpenSubmodule :=
  completeSpace_coe_iff_isComplete.mpr
    (SobolevGreen.mulBoundedContL2 errataPotential).isClosed_ker.isComplete

private lemma mem_zeroOnOpenSubmodule_iff (f : L2Space 1) :
    f ∈ zeroOnOpenSubmodule ↔
      ∀ᵐ x ∂(volume : Measure (Space 1)), x ∈ errataOpenSet → f x = 0 := by
  rw [zeroOnOpenSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [SobolevGreen.mulBoundedContL2_ae errataPotential f, h,
      Lp.coeFn_zero ℝ 2 (volume : Measure (Space 1))] with x hx1 hx2 hx0 hxΩ
    have hmul : errataPotential x * f x = 0 :=
      hx1.symm.trans (hx2.trans hx0)
    exact (mul_eq_zero.mp hmul).resolve_left (errataPotential_pos_on hxΩ).ne'
  · intro h
    filter_upwards [SobolevGreen.mulBoundedContL2_ae errataPotential f, h,
      Lp.coeFn_zero ℝ 2 (volume : Measure (Space 1))] with x hx1 hxΩ hx0
    rw [hx1, hx0, Pi.zero_apply]
    by_cases hmem : x ∈ errataOpenSet
    · rw [hxΩ hmem, mul_zero]
    · rw [errataPotential_eq_zero_of_notMem hmem, zero_mul]

private lemma integrableOn_and_invPotentialIntegral_eq_zero {f : L2Space 1}
    (hf : f ∈ zeroOnOpenSubmodule) :
    IntegrableOn (fun x ↦ |f x| ^ 2 / errataPotential x) errataOpenSet volume ∧
      invPotentialIntegral errataPotential errataOpenSet f = 0 := by
  have hae : ∀ᵐ x ∂((volume : Measure (Space 1)).restrict errataOpenSet),
      |f x| ^ 2 / errataPotential x = 0 := by
    rw [ae_restrict_iff' isOpen_errataOpenSet.measurableSet]
    filter_upwards [(mem_zeroOnOpenSubmodule_iff f).mp hf] with x hx hxΩ
    simp [hx hxΩ]
  refine ⟨(integrable_zero _ _ _).congr (ae_eq_symm hae), ?_⟩
  rw [invPotentialIntegral_def, integral_congr_ae hae, integral_zero]

/-! ### 3. Scaled Shifted Bump Test Functions and Indicator Initial Velocities -/

private def unitBasisVec : Space 1 := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_unitBasisVec : ‖unitBasisVec‖ = 1 := by simp [unitBasisVec]
private def baseBump : ContDiffBump (0 : Space 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private def shiftedBump (y : Space 1) : ℝ := baseBump (y + (-((4 : ℝ) • unitBasisVec)))
private lemma contDiff_shiftedBump : ContDiff ℝ (⊤ : ℕ∞) shiftedBump :=
  baseBump.contDiff.comp (contDiff_id.add contDiff_const)

private lemma laplacian_baseBump_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Space 1, |Δ (baseBump : Space 1 → ℝ) z| ≤ M := by
  have hcont : Continuous (Δ (baseBump : Space 1 → ℝ)) :=
    (baseBump.contDiff (n := 2)).continuous_laplacian
  obtain ⟨C, hC⟩ := baseBump.hasCompactSupport.laplacian.exists_bound_of_continuous hcont
  exact ⟨max C 0, le_max_right C 0, fun z ↦ (Real.norm_eq_abs _ ▸ hC z).trans (le_max_left C 0)⟩

private def scaledCenter (R : ℝ) : Space 1 := (4 * R) • unitBasisVec

private lemma scaledArg_eq {R : ℝ} (hR : 0 < R) (x : Space 1) :
    R⁻¹ • x + (-((4 : ℝ) • unitBasisVec)) = R⁻¹ • (x - scaledCenter R) := by
  have h4 : R⁻¹ * (4 * R) = 4 := by field_simp
  rw [scaledCenter, smul_sub, ← mul_smul, h4, sub_eq_add_neg]

private def scaledBumpFun (R : ℝ) (x : Space 1) : ℝ := shiftedBump (R⁻¹ • x)
private lemma contDiff_scaledBumpFun (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledBumpFun R) :=
  contDiff_shiftedBump.comp (ContDiff.const_smul R⁻¹ contDiff_id)
private lemma scaledBumpFun_nonneg (R : ℝ) (x : Space 1) : 0 ≤ scaledBumpFun R x :=
  baseBump.nonneg' _
private lemma scaledBumpFun_le_one (R : ℝ) (x : Space 1) : scaledBumpFun R x ≤ 1 := baseBump.le_one

private lemma scaledBumpFun_eq_one_of_mem {R : ℝ} (hR : 0 < R) {x : Space 1}
    (hx : x ∈ Metric.closedBall (scaledCenter R) R) : scaledBumpFun R x = 1 := by
  change baseBump (R⁻¹ • x + (-((4 : ℝ) • unitBasisVec))) = 1
  rw [scaledArg_eq hR x]
  apply baseBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    ← dist_eq_norm]
  exact (inv_mul_le_iff₀ hR).mpr (by simpa [baseBump] using Metric.mem_closedBall.mp hx)

private lemma scaledBumpFun_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : Space 1}
    (hx : x ∉ Metric.closedBall (scaledCenter R) (2 * R)) : scaledBumpFun R x = 0 := by
  change baseBump (R⁻¹ • x + (-((4 : ℝ) • unitBasisVec))) = 0
  rw [scaledArg_eq hR x]
  apply baseBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm]
  have hd : 2 * R < dist x (scaledCenter R) := not_le.mp (hx ∘ Metric.mem_closedBall.mpr)
  exact (le_inv_mul_iff₀ hR).mpr (by simpa [baseBump, mul_comm] using hd.le)

private lemma hasCompactSupport_scaledBumpFun {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (scaledBumpFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (scaledCenter R) (2 * R)) fun x hx ↦ ?_
  by_contra hnot; exact hx (scaledBumpFun_eq_zero_of_notMem hR hnot)

private def scaledTestFunction {R : ℝ} (hR : 0 < R) : 𝓓((⊤ : Opens (Space 1)), ℝ) :=
  ⟨scaledBumpFun R, contDiff_scaledBumpFun R, hasCompactSupport_scaledBumpFun hR, subset_univ _⟩

private def scaledH2Test {R : ℝ} (hR : 0 < R) : H2Space 1 :=
  TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (scaledTestFunction hR)

private lemma w22ToW1p_scaledH2Test {R : ℝ} (hR : 0 < R) :
    SobolevGreen.w22ToW1p (scaledH2Test hR) =
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (scaledTestFunction hR) := by
  apply TauCeti.W1p.ext_value
  rw [SobolevGreen.w22ToW1p_apply, scaledH2Test, TauCeti.Wkp.value_firstOrder,
    TauCeti.Wkp.value_ofTestFunctionₗ, TauCeti.W1p.value_ofTestFunctionₗ]

private lemma laplacian_scaledBumpFun {R : ℝ} (x : Space 1) :
    Δ (scaledBumpFun R) x =
      (R⁻¹) ^ 2 * Δ (baseBump : Space 1 → ℝ) (R⁻¹ • x + (-((4 : ℝ) • unitBasisVec))) := by
  have h1 := congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ shiftedBump) x
  have h2 := congrFun
    (TauCeti.laplacian_comp_add_right (baseBump : Space 1 → ℝ) (-((4 : ℝ) • unitBasisVec)))
    (R⁻¹ • x)
  change Δ (fun z ↦ shiftedBump (R⁻¹ • z)) x = _
  rw [h1]
  change (R⁻¹) ^ 2 •
    Δ (fun y ↦ (baseBump : Space 1 → ℝ) (y + (-((4 : ℝ) • unitBasisVec)))) (R⁻¹ • x) = _
  rw [h2, smul_eq_mul]

private lemma laplacian_scaledBumpFun_eq_zero_of_notMem {R : ℝ} (hR : 0 < R) {x : Space 1}
    (hx : x ∉ Metric.closedBall (scaledCenter R) (2 * R)) : Δ (scaledBumpFun R) x = 0 := by
  rw [laplacian_scaledBumpFun, scaledArg_eq hR x]
  have hnot_cb : R⁻¹ • (x - scaledCenter R) ∉ Metric.closedBall (0 : Space 1) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm]
    intro hle
    exact hx (Metric.mem_closedBall.mpr (by linarith [(inv_mul_le_iff₀ hR).mp hle]))
  have htsupp : tsupport (Δ (baseBump : Space 1 → ℝ)) ⊆ Metric.closedBall (0 : Space 1) 2 :=
    (TauCeti.tsupport_laplacian_subset (baseBump : Space 1 → ℝ)).trans
      (by simpa [baseBump] using baseBump.tsupport_eq.le)
  rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hnot_cb (htsupp hmem)), mul_zero]

private lemma norm_ge_two_mul_of_mem_outerBall {R : ℝ} (hR : 0 < R) {x : Space 1}
    (hx : x ∈ Metric.closedBall (scaledCenter R) (2 * R)) : 2 * R ≤ ‖x‖ := by
  have hc : ‖scaledCenter R‖ = 4 * R := by
    rw [scaledCenter, norm_smul, Real.norm_of_nonneg (by positivity), norm_unitBasisVec, mul_one]
  have hd : ‖x - scaledCenter R‖ ≤ 2 * R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  linarith [norm_le_insert x (scaledCenter R)]

private lemma integrable_of_zero_outside_outerBall {R : ℝ} {F : Space 1 → ℝ}
    (hF_cont : Continuous F)
    (hF_out : ∀ x ∉ Metric.closedBall (scaledCenter R) (2 * R), F x = 0) :
    Integrable F volume :=
  hF_cont.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) fun x hx ↦ by
      by_contra hnot; exact hx (hF_out x hnot)

private lemma integral_le_const_mul_four_R {R C : ℝ} (hR : 0 < R) {F : Space 1 → ℝ}
    (hF_int : Integrable F volume)
    (hF_out : ∀ x ∉ Metric.closedBall (scaledCenter R) (2 * R), F x = 0)
    (hF_le : ∀ x ∈ Metric.closedBall (scaledCenter R) (2 * R), F x ≤ C) :
    ∫ x, F x ≤ C * (4 * R) := by
  let B : Set (Space 1) := Metric.closedBall (scaledCenter R) (2 * R)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < (⊤ : ℝ≥0∞) := by
    rw [volume_closedBall_space1]; exact ENNReal.ofReal_lt_top
  have hind_int : Integrable (B.indicator fun _ ↦ C) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := hB_fin.ne))
  have hdom : ∀ x, F x ≤ B.indicator (fun _ ↦ C) x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp [hx, hF_le x hx]
    · simp [hx, hF_out x hx]
  calc
    ∫ x, F x ≤ ∫ x, B.indicator (fun _ ↦ C) x := integral_mono hF_int hind_int hdom
    _ = volume.real B • C := integral_indicator_const C hB_meas
    _ = C * (4 * R) := by
      rw [Measure.real, volume_closedBall_space1, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul]; ring

private lemma norm_w22ValueL2_scaledH2Test_le {R : ℝ} (hR : 0 < R) :
    ‖SobolevGreen.w22ValueL2 (scaledH2Test hR)‖ ≤ 2 * Real.sqrt R := by
  have hsq : ‖SobolevGreen.w22ValueL2 (scaledH2Test hR)‖ ^ 2 ≤ (2 * Real.sqrt R) ^ 2 := by
    rw [scaledH2Test, norm_w22ValueL2_ofTestFunction_sq]
    have hout : ∀ x ∉ Metric.closedBall (scaledCenter R) (2 * R),
        (scaledTestFunction hR x) ^ 2 = 0 := fun x hx ↦ by
      change (scaledBumpFun R x) ^ 2 = 0
      rw [scaledBumpFun_eq_zero_of_notMem hR hx, zero_pow two_ne_zero]
    have hint := integrable_of_zero_outside_outerBall ((scaledTestFunction hR).continuous.pow 2)
      hout
    have hle := integral_le_const_mul_four_R hR hint hout fun x _ ↦ by
      change (scaledBumpFun R x) ^ 2 ≤ 1
      nlinarith [scaledBumpFun_nonneg R x, scaledBumpFun_le_one R x]
    exact hle.trans (by rw [mul_pow, Real.sq_sqrt hR.le]; ring_nf; rfl)
  exact le_of_sq_le_sq_nonneg (by positivity) hsq

private lemma norm_w22LaplacianL2_scaledH2Test_le {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hM_bd : ∀ z : Space 1, |Δ (baseBump : Space 1 → ℝ) z| ≤ M) :
    ‖SobolevGreen.w22LaplacianL2 (scaledH2Test (zero_lt_one.trans_le hR))‖ ≤ 2 * M / R := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hsq : ‖SobolevGreen.w22LaplacianL2 (scaledH2Test hR_pos)‖ ^ 2 ≤ (2 * M / R) ^ 2 := by
    rw [scaledH2Test, norm_w22LaplacianL2_ofTestFunction_sq]
    change (∫ x, (Δ (scaledBumpFun R) x) ^ 2) ≤ (2 * M / R) ^ 2
    have hcont : Continuous (Δ (scaledBumpFun R)) :=
      ((contDiff_scaledBumpFun R).of_le (by decide)).continuous_laplacian
    have hout : ∀ x ∉ Metric.closedBall (scaledCenter R) (2 * R),
        (Δ (scaledBumpFun R) x) ^ 2 = 0 := fun x hx ↦ by
      rw [laplacian_scaledBumpFun_eq_zero_of_notMem hR_pos hx, zero_pow two_ne_zero]
    have hint := integrable_of_zero_outside_outerBall (hcont.pow 2) hout
    have hpt : ∀ x, (Δ (scaledBumpFun R) x) ^ 2 ≤ ((R⁻¹) ^ 2 * M) ^ 2 := fun x ↦ by
      rw [laplacian_scaledBumpFun, ← sq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hM_bd _) (sq_nonneg _)) 2
    have hle := integral_le_const_mul_four_R hR_pos hint hout fun x _ ↦ hpt x
    have h1 : ((R⁻¹) ^ 2 * M) ^ 2 * (4 * R) = (2 * M / R) ^ 2 * R⁻¹ := by field_simp; ring
    exact hle.trans (h1 ▸ mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hR))
  exact le_of_sq_le_sq_nonneg (div_nonneg (by positivity) hR_pos.le) hsq

private lemma norm_mulPotential_scaledH2Test_le {R : ℝ} (hR : 0 < R) :
    ‖SobolevGreen.mulBoundedContL2 errataPotential
        (SobolevGreen.w22ValueL2 (scaledH2Test hR))‖ ≤
      2 * Real.sqrt R * Real.exp (-4 * R ^ 2) := by
  let w : L2Space 1 := SobolevGreen.w22ValueL2 (scaledH2Test hR)
  let mw : L2Space 1 := SobolevGreen.mulBoundedContL2 errataPotential w
  have hw_eq : w = SobolevGreen.w1pValueL2
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (scaledTestFunction hR)) := by
    change SobolevGreen.w22ValueL2 (scaledH2Test hR) = _
    rw [← SobolevGreen.w1pValueL2_w22ToW1p, w22ToW1p_scaledH2Test]
  have hmw_int : Integrable (fun x ↦ (mw x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp mw).integrable_norm_pow two_ne_zero
  have hae : (fun x ↦ (mw x) ^ 2) =ᵐ[volume]
      fun x ↦ (errataPotential x * scaledBumpFun R x) ^ 2 := by
    filter_upwards [SobolevGreen.mulBoundedContL2_ae errataPotential w,
      hw_eq ▸ abs_w1pValueL2_ofTestFunction_ae (scaledTestFunction hR)] with x hx1 hx2
    rw [hx1, mul_pow, mul_pow, ← sq_abs (w x), hx2, sq_abs]; rfl
  have hsq : ‖mw‖ ^ 2 ≤ (2 * Real.sqrt R * Real.exp (-4 * R ^ 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint_eq : (∫ x, ⟪mw x, mw x⟫_ℝ) =
        ∫ x, (errataPotential x * scaledBumpFun R x) ^ 2 :=
      integral_congr_ae (by filter_upwards [hae] with x hx; simpa [RCLike.inner_apply, sq] using hx)
    rw [hint_eq]
    have hle := integral_le_const_mul_four_R hR (hmw_int.congr hae)
      (fun x hx ↦ by rw [scaledBumpFun_eq_zero_of_notMem hR hx, mul_zero, zero_pow two_ne_zero])
      (fun x hx ↦ by
        have hnorm : 2 * R ≤ ‖x‖ := norm_ge_two_mul_of_mem_outerBall hR hx
        have hVle : errataPotential x ≤ Real.exp (-4 * R ^ 2) :=
          (errataPotential_le_exp x).trans <| Real.exp_le_exp.mpr (by nlinarith)
        have hprod : errataPotential x * scaledBumpFun R x ≤ Real.exp (-4 * R ^ 2) :=
          (mul_le_mul hVle (scaledBumpFun_le_one R x) (scaledBumpFun_nonneg R x)
            ((errataPotential_nonneg x).trans hVle)).trans (mul_one _).le
        exact pow_le_pow_left₀
          (mul_nonneg (errataPotential_nonneg x) (scaledBumpFun_nonneg R x)) hprod 2)
    exact hle.trans (by rw [mul_pow, mul_pow, Real.sq_sqrt hR.le]; ring_nf; rfl)
  exact le_of_sq_le_sq_nonneg (by positivity) hsq

private def scaledSupportSet (R : ℝ) : Set (Space 1) :=
  Metric.closedBall (scaledCenter R) R \ errataOpenSet

private lemma measurableSet_scaledSupportSet (R : ℝ) : MeasurableSet (scaledSupportSet R) :=
  Metric.isClosed_closedBall.measurableSet.diff isOpen_errataOpenSet.measurableSet

private lemma volume_scaledSupportSet_lt_top (R : ℝ) :
    volume (scaledSupportSet R) < (⊤ : ℝ≥0∞) := by
  refine (measure_mono sdiff_subset).trans_lt ?_
  rw [volume_closedBall_space1]; exact ENNReal.ofReal_lt_top

private lemma volume_real_scaledSupportSet_ge {R : ℝ} (hR : 1 ≤ R) :
    R ≤ volume.real (scaledSupportSet R) := by
  have hcov : Metric.closedBall (scaledCenter R) R ⊆ scaledSupportSet R ∪ errataOpenSet :=
    fun x hx ↦ by
      by_cases hmem : x ∈ errataOpenSet
      · exact Or.inr hmem
      · exact Or.inl ⟨hx, hmem⟩
  have h1 : ENNReal.ofReal (2 * R) ≤ volume (scaledSupportSet R) + 1 / 2 := by
    calc
      ENNReal.ofReal (2 * R) = volume (Metric.closedBall (scaledCenter R) R) :=
        (volume_closedBall_space1 _ _).symm
      _ ≤ volume (scaledSupportSet R ∪ errataOpenSet) := measure_mono hcov
      _ ≤ volume (scaledSupportSet R) + volume errataOpenSet := measure_union_le _ _
      _ ≤ volume (scaledSupportSet R) + 1 / 2 := add_le_add_right volume_errataOpenSet_le _
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal R + 1 / 2 ≤ ENNReal.ofReal (2 * R) := by
    calc
      ENNReal.ofReal R + 1 / 2 ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add_right hhalf _
      _ = ENNReal.ofReal (2 * R) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  have h4 : ENNReal.ofReal R ≤ volume (scaledSupportSet R) :=
    (ENNReal.add_le_add_iff_right (by norm_num)).mp (h2.trans h1)
  have h5 := ENNReal.toReal_mono (volume_scaledSupportSet_lt_top R).ne h4
  rwa [ENNReal.toReal_ofReal (by linarith), ← Measure.real] at h5

private abbrev topMeasure1 : Measure (Space 1) :=
  (volume : Measure (Space 1)).restrict ((⊤ : Opens (Space 1)) : Set (Space 1))

private lemma topMeasure1_eq : topMeasure1 = (volume : Measure (Space 1)) := by
  rw [topMeasure1, Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_topMeasure1 {p : Space 1 → Prop} (h : ∀ᵐ x ∂topMeasure1, p x) :
    ∀ᵐ x ∂(volume : Measure (Space 1)), p x := by
  change Filter.Eventually p (ae _); rwa [← topMeasure1_eq]

private lemma topMeasure1_scaledSupportSet_ne_top (R : ℝ) :
    topMeasure1 (scaledSupportSet R) ≠ (⊤ : ℝ≥0∞) := by
  rw [topMeasure1_eq]; exact (volume_scaledSupportSet_lt_top R).ne

private def scaledVelocity {R : ℝ} (_hR : 1 ≤ R) : L2Space 1 :=
  SobolevGreen.toWholeL2 <|
    indicatorConstLp (μ := topMeasure1) 2 (measurableSet_scaledSupportSet R)
      (topMeasure1_scaledSupportSet_ne_top R) (1 : ℝ)

private lemma norm_scaledVelocity_sq {R : ℝ} (hR : 1 ≤ R) :
    ‖scaledVelocity hR‖ ^ 2 = volume.real (scaledSupportSet R) := by
  rw [scaledVelocity, SobolevGreen.toWholeL2.norm_map,
    norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat, topMeasure1_eq, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt measureReal_nonneg

private lemma norm_scaledVelocity_ge_sqrt {R : ℝ} (hR : 1 ≤ R) :
    Real.sqrt R ≤ ‖scaledVelocity hR‖ :=
  le_of_sq_le_sq_nonneg (norm_nonneg _) <| by
    rw [Real.sq_sqrt (by linarith), norm_scaledVelocity_sq]
    exact volume_real_scaledSupportSet_ge hR

private lemma scaledVelocity_mem_zeroOnOpenSubmodule {R : ℝ} (hR : 1 ≤ R) :
    scaledVelocity hR ∈ zeroOnOpenSubmodule := by
  rw [mem_zeroOnOpenSubmodule_iff]
  let g : Lp ℝ 2 topMeasure1 :=
    indicatorConstLp (μ := topMeasure1) 2 (measurableSet_scaledSupportSet R)
      (topMeasure1_scaledSupportSet_ne_top R) (1 : ℝ)
  have hg_not : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∉ scaledSupportSet R → g x = 0 :=
    ae_of_topMeasure1 (indicatorConstLp_coeFn_notMem (μ := topMeasure1) (p := 2)
      (hs := measurableSet_scaledSupportSet R) (hμs := topMeasure1_scaledSupportSet_ne_top R)
      (c := (1 : ℝ)))
  filter_upwards [abs_toWholeL2_ae g, hg_not] with x hx_abs hx_out hxΩ
  have habs : |scaledVelocity hR x| = 0 := by
    change |SobolevGreen.toWholeL2 g x| = 0
    rw [hx_abs, hx_out (fun hmem ↦ hmem.2 hxΩ), abs_zero]
  exact abs_eq_zero.mp habs

private lemma inner_scaledVelocity_scaledH2Test {R : ℝ} (hR : 1 ≤ R) :
    ⟪scaledVelocity hR,
        SobolevGreen.w22ValueL2 (scaledH2Test (zero_lt_one.trans_le hR))⟫_ℝ =
      ‖scaledVelocity hR‖ ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let g : Lp ℝ 2 topMeasure1 :=
    indicatorConstLp (μ := topMeasure1) 2 (measurableSet_scaledSupportSet R)
      (topMeasure1_scaledSupportSet_ne_top R) (1 : ℝ)
  change ⟪SobolevGreen.toWholeL2 g,
      SobolevGreen.w22ValueL2
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (scaledTestFunction hR_pos))⟫_ℝ =
    ‖scaledVelocity hR‖ ^ 2
  rw [inner_toWholeL2_w22ValueL2_ofTestFunction, norm_scaledVelocity_sq]
  have hg_ae : (g : Space 1 → ℝ) =ᵐ[volume] (scaledSupportSet R).indicator fun _ ↦ (1 : ℝ) :=
    ae_of_topMeasure1 (indicatorConstLp_coeFn (μ := topMeasure1) (p := 2)
      (hs := measurableSet_scaledSupportSet R) (hμs := topMeasure1_scaledSupportSet_ne_top R)
      (c := (1 : ℝ)))
  have hint_eq : (∫ x, g x * scaledTestFunction hR_pos x) =
      ∫ x, (scaledSupportSet R).indicator (fun _ ↦ (1 : ℝ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx]
    by_cases hmem : x ∈ scaledSupportSet R
    · simp [hmem, show scaledTestFunction hR_pos x = 1 from
        scaledBumpFun_eq_one_of_mem hR_pos hmem.1]
    · simp [hmem]
  rw [hint_eq, integral_indicator_const (1 : ℝ) (measurableSet_scaledSupportSet R), smul_eq_mul,
    mul_one]

/-! ### 4. Quantitative Refutation and Banach–Steinhaus Single-Datum Counterexample -/

private lemma timePrimitive_pairing_eq {n : ℕ} {V : BoundedPotential n} {f : L2Space n}
    {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V 0 f u) (φ : H2Space n) {s : ℝ}
    (hs : 0 ≤ s) :
    ⟪SecondOrderEvolution.velocity (V := H1Space n) (H := L2Space n)
        SobolevGreen.w1pValueL2 u s, SobolevGreen.w22ValueL2 φ⟫_ℝ +
      ⟪SobolevGreen.w1pValueL2 (u s), SobolevGreen.w22ValueL2 φ⟫_ℝ +
      ⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u s),
        -SobolevGreen.w22LaplacianL2 φ⟫_ℝ +
      ⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u s),
        SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 φ)⟫_ℝ =
      ⟪f, SobolevGreen.w22ValueL2 φ⟫_ℝ := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have htp := SecondOrderEvolution.IsWeakSolution.timePrimitive_weak_eq
    (V := H1Space n) (H := L2Space n) hu2 (SobolevGreen.w22ToW1p φ) hs
  have hsmul : (1 : ℝ) • SobolevGreen.w1pValueL2 (0 : H1Space n) = 0 := by rw [map_zero, smul_zero]
  rw [SobolevGreen.w1pValueL2_w22ToW1p, one_mul, hsmul, add_zero,
    stiffnessForm_wavePerturbation, SobolevGreen.w1pValueL2_w22ToW1p] at htp
  have hgrad : ⟪SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u s),
      SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p φ)⟫_ℝ =
      ⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u s),
        -SobolevGreen.w22LaplacianL2 φ⟫_ℝ := by
    rw [real_inner_comm, ← SobolevGreen.inner_neg_w22LaplacianL2_eq_grad, real_inner_comm]
  exact pairing_rearrange htp hgrad (SobolevGreen.inner_mulBoundedContL2 V _ _)

private lemma four_mul_r_sqrt_exp_le_one {R : ℝ} (hR : 1 ≤ R) :
    4 * R * Real.sqrt R * Real.exp (-4 * R ^ 2) ≤ 1 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hsqrt_le : Real.sqrt R ≤ R := by nlinarith [Real.sq_sqrt hR_pos.le, Real.sqrt_nonneg R]
  have hpoly : 4 * R * Real.sqrt R ≤ 4 * R ^ 2 := by nlinarith [hR_pos]
  have hexp_ge : 4 * R ^ 2 ≤ Real.exp (4 * R ^ 2) := by linarith [Real.add_one_le_exp (4 * R ^ 2)]
  rw [show -4 * R ^ 2 = -(4 * R ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (hpoly.trans hexp_ge)

private lemma sqrt_scale_le_of_dampedWave_bound {n : ℕ} {V : BoundedPotential n} {f : L2Space n}
    {u : ℝ → H1Space n} {φ : H2Space n} {R M M_Δ : ℝ}
    (hR1 : 1 ≤ R) (hM_pos : 0 < M)
    (hf_norm_sqrt : Real.sqrt R ≤ ‖f‖)
    (hu_sol : IsDampedWaveWeakSolution V 0 f u)
    (hu_bd : ∀ t : ℝ, 0 ≤ t →
      (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤ M * ‖f‖ ^ 2)
    (hw_norm : ‖SobolevGreen.w22ValueL2 φ‖ ≤ 2 * Real.sqrt R)
    (hlap_norm : ‖SobolevGreen.w22LaplacianL2 φ‖ ≤ 2 * M_Δ / R)
    (hpot_norm : ‖SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 φ)‖ ≤
      2 * Real.sqrt R * Real.exp (-4 * R ^ 2))
    (hf_inner : Real.sqrt R * ‖f‖ ≤ ⟪f, SobolevGreen.w22ValueL2 φ⟫_ℝ) :
    Real.sqrt R ≤ (7 + 4 * M_Δ) * Real.sqrt M := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hf_norm_pos : 0 < ‖f‖ := (Real.sqrt_pos.mpr hR_pos).trans_le hf_norm_sqrt
  have hu := isDampedWaveWeakSolution_iff_secondOrder.mp hu_sol
  have hu_all : ∀ τ : ℝ, 0 ≤ τ → ‖SobolevGreen.w1pValueL2 (u τ)‖ ≤ Real.sqrt M * ‖f‖ := by
    intro τ hτ
    refine le_of_sq_le_sq_nonneg (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hM_pos.le]
    exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith)).trans (hu_bd τ hτ)
  have hu_pair_ge : ∀ s : ℝ, R ≤ s →
      |⟪SobolevGreen.w1pValueL2 (u s), SobolevGreen.w22ValueL2 φ⟫_ℝ| ≤
        2 * Real.sqrt M * ‖f‖ := by
    intro s hs
    have h2 : R * ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 ≤ M * ‖f‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hu_bd s (by linarith))
    have h4 : Real.sqrt R * ‖SobolevGreen.w1pValueL2 (u s)‖ ≤ Real.sqrt M * ‖f‖ :=
      le_of_sq_le_sq_nonneg (by positivity)
        (by rwa [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt hM_pos.le])
    calc
      |⟪SobolevGreen.w1pValueL2 (u s), SobolevGreen.w22ValueL2 φ⟫_ℝ|
        ≤ ‖SobolevGreen.w1pValueL2 (u s)‖ * ‖SobolevGreen.w22ValueL2 φ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖SobolevGreen.w1pValueL2 (u s)‖ * (2 * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
      _ = 2 * (Real.sqrt R * ‖SobolevGreen.w1pValueL2 (u s)‖) := by ring
      _ ≤ 2 * Real.sqrt M * ‖f‖ := by linarith
  have hv_le : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * R →
      ‖SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u s)‖ ≤
        2 * R * Real.sqrt M * ‖f‖ := by
    intro s hs0 hs2
    rw [SecondOrderEvolution.map_timePrimitive SobolevGreen.w1pValueL2 hu.continuousOn hs0]
    calc
      ‖∫ τ in (0 : ℝ)..s, SobolevGreen.w1pValueL2 (u τ)‖
        ≤ (Real.sqrt M * ‖f‖) * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
            hu_all τ ((Set.uIoc_of_le hs0 ▸ hτ).1.le)
      _ = s * (Real.sqrt M * ‖f‖) := by rw [sub_zero, abs_of_nonneg hs0, mul_comm]
      _ ≤ 2 * R * Real.sqrt M * ‖f‖ := by
          have h := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ Real.sqrt M * ‖f‖)
          linarith
  let F : ℝ → ℝ := fun s ↦ ⟪SobolevGreen.w1pValueL2 (u s), SobolevGreen.w22ValueL2 φ⟫_ℝ
  let F' : ℝ → ℝ := fun s ↦
    ⟪SecondOrderEvolution.velocity (V := H1Space n) (H := L2Space n)
        SobolevGreen.w1pValueL2 u s, SobolevGreen.w22ValueL2 φ⟫_ℝ
  have hF_cont : ContinuousOn F (Set.Icc R (2 * R)) :=
    (SobolevGreen.w1pValueL2.continuous.comp_continuousOn
      (hu.continuousOn.mono fun s hs ↦ by simp only [Set.mem_Ici]; linarith [hs.1])).inner
      continuousOn_const
  have hF_deriv : ∀ s ∈ Set.Ioo R (2 * R), HasDerivAt F (F' s) s := fun s hs ↦ by
    have hs_pos : 0 < s := hR_pos.trans hs.1
    have hd_u := (SecondOrderEvolution.IsWeakSolution.hasDerivWithinAt_embed
      (V := H1Space n) (H := L2Space n) hu hs_pos.le).hasDerivAt (Ici_mem_nhds hs_pos)
    simpa [F, F'] using HasDerivAt.inner ℝ hd_u (hasDerivAt_const s (SobolevGreen.w22ValueL2 φ))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' (by linarith : R < 2 * R) hF_cont
    hF_deriv
  have hξ_pos : 0 ≤ ξ := by linarith [hξ.1]
  have htp := timePrimitive_pairing_eq hu_sol φ hξ_pos
  have hterm_lap : |⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ),
        -SobolevGreen.w22LaplacianL2 φ⟫_ℝ| ≤ 4 * M_Δ * Real.sqrt M * ‖f‖ := by
    calc
      |⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ),
          -SobolevGreen.w22LaplacianL2 φ⟫_ℝ|
        ≤ ‖SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ)‖ *
            ‖SobolevGreen.w22LaplacianL2 φ‖ := by
          rw [← norm_neg (SobolevGreen.w22LaplacianL2 φ)]; exact abs_real_inner_le_norm _ _
      _ ≤ (2 * R * Real.sqrt M * ‖f‖) * (2 * M_Δ / R) :=
          mul_le_mul (hv_le ξ hξ_pos hξ.2.le) hlap_norm (norm_nonneg _)
            (by positivity : 0 ≤ 2 * R * Real.sqrt M * ‖f‖)
      _ = 4 * M_Δ * Real.sqrt M * ‖f‖ := by field_simp; ring
  have hterm_pot : |⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ),
        SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 φ)⟫_ℝ| ≤
      Real.sqrt M * ‖f‖ := by
    calc
      |⟪SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ),
          SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 φ)⟫_ℝ|
        ≤ ‖SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u ξ)‖ *
            ‖SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 φ)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * R * Real.sqrt M * ‖f‖) * (2 * Real.sqrt R * Real.exp (-4 * R ^ 2)) :=
          mul_le_mul (hv_le ξ hξ_pos hξ.2.le) hpot_norm (norm_nonneg _) (by positivity)
      _ = (4 * R * Real.sqrt R * Real.exp (-4 * R ^ 2)) * (Real.sqrt M * ‖f‖) := by ring
      _ ≤ 1 * (Real.sqrt M * ‖f‖) :=
          mul_le_mul_of_nonneg_right (four_mul_r_sqrt_exp_le_one hR1) (by positivity)
      _ = Real.sqrt M * ‖f‖ := one_mul _
  have hF'_lb : (Real.sqrt R - (3 + 4 * M_Δ) * Real.sqrt M) * ‖f‖ ≤ F' ξ :=
    deriv_lb_of_pairing htp (hu_pair_ge ξ hξ.1.le) hterm_lap hterm_pot hf_inner
  have hdiff_ub : F (2 * R) - F R ≤ 4 * Real.sqrt M * ‖f‖ := by
    linarith [(abs_le.mp (hu_pair_ge (2 * R) (by linarith))).2,
      (abs_le.mp (hu_pair_ge R le_rfl)).1]
  have hmul_slope : F' ξ * R = F (2 * R) - F R := by
    rw [show 2 * R - R = R by ring] at hslope
    exact (eq_div_iff hR_pos.ne').mp hslope
  have hineq : (Real.sqrt R - (3 + 4 * M_Δ) * Real.sqrt M) * (R * ‖f‖) ≤
      (4 * Real.sqrt M) * (R * ‖f‖) := by
    calc
      (Real.sqrt R - (3 + 4 * M_Δ) * Real.sqrt M) * (R * ‖f‖)
        = ((Real.sqrt R - (3 + 4 * M_Δ) * Real.sqrt M) * ‖f‖) * R := by ring
      _ ≤ F' ξ * R := mul_le_mul_of_nonneg_right hF'_lb hR_pos.le
      _ = F (2 * R) - F R := hmul_slope
      _ ≤ 4 * Real.sqrt M * ‖f‖ := hdiff_ub
      _ ≤ (4 * Real.sqrt M) * (R * ‖f‖) := by
          linarith [mul_le_mul_of_nonneg_right hR1 (by positivity : 0 ≤ 4 * Real.sqrt M * ‖f‖)]
  have hcancel : Real.sqrt R - (3 + 4 * M_Δ) * Real.sqrt M ≤ 4 * Real.sqrt M :=
    le_of_mul_le_mul_right hineq (mul_pos hR_pos hf_norm_pos)
  linarith

private lemma not_uniform_bound_on_zeroOnOpenSubmodule :
    ¬ ∃ M > 0, ∀ f : zeroOnOpenSubmodule, ∀ t : ℝ, 0 ≤ t →
      (1 + t) *
          ‖SobolevGreen.w1pValueL2 (dampedWaveSolution errataPotential 0 (f : L2Space 1) t)‖ ^ 2 ≤
        M * ‖(f : L2Space 1)‖ ^ 2 := by
  rintro ⟨M, hM_pos, hM⟩
  obtain ⟨M_Δ, hMΔ_nonneg, hMΔ_bd⟩ := laplacian_baseBump_bounded
  let R : ℝ := max 1 (((7 + 4 * M_Δ) * Real.sqrt M + 1) ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hf_sqrt : Real.sqrt R ≤ ‖scaledVelocity hR1‖ := norm_scaledVelocity_ge_sqrt hR1
  have hf_inner : Real.sqrt R * ‖scaledVelocity hR1‖ ≤
      ⟪scaledVelocity hR1, SobolevGreen.w22ValueL2 (scaledH2Test hR_pos)⟫_ℝ := by
    rw [inner_scaledVelocity_scaledH2Test hR1, sq]
    exact mul_le_mul_of_nonneg_right hf_sqrt (norm_nonneg _)
  have hsqrtR_ub : Real.sqrt R ≤ (7 + 4 * M_Δ) * Real.sqrt M :=
    sqrt_scale_le_of_dampedWave_bound hR1 hM_pos hf_sqrt
      (isDampedWaveWeakSolution_dampedWaveSolution errataPotential 0 (scaledVelocity hR1))
      (hM ⟨scaledVelocity hR1, scaledVelocity_mem_zeroOnOpenSubmodule hR1⟩)
      (norm_w22ValueL2_scaledH2Test_le hR_pos)
      (norm_w22LaplacianL2_scaledH2Test_le hR1 hMΔ_nonneg hMΔ_bd)
      (norm_mulPotential_scaledH2Test_le hR_pos)
      hf_inner
  have hbase_nonneg : 0 ≤ (7 + 4 * M_Δ) * Real.sqrt M + 1 := by positivity
  have hsqrtR_lb : (7 + 4 * M_Δ) * Real.sqrt M + 1 ≤ Real.sqrt R := by
    have h := Real.sqrt_le_sqrt (le_max_right 1 (((7 + 4 * M_Δ) * Real.sqrt M + 1) ^ 2))
    rwa [Real.sqrt_sq hbase_nonneg] at h
  linarith

/-- **Single-Datum Counterexample to Unguarded Closure Support in Localized Damped Waves**: in
spatial dimension `n = 1`, there exist an open set `Ω ⊆ Space 1`, a nonnegative bounded continuous
potential `V ∈ BC(Space 1)` strictly positive on `Ω`, and initial data
`(u₀, u₁) ∈ H¹(Space 1) × L²(Space 1)` with essential and distributional support contained in
`closure Ω` and vanishing weighted integral `L₀² = ∫_Ω |u₁ + u₀|² / V = 0`, such that the unique
damped-wave weak solution `u = dampedWaveSolution V u₀ u₁` admits **no** constant `C > 0`
bounding `(1 + t) ‖u(t)‖² ≤ C (‖u₀‖² + ‖u₁‖² + ‖∇u₀‖² + L₀²)` for all `t ≥ 0`. -/
theorem exists_dampedWave_unguarded_closure_counterexample :
    ∃ (Ω : Set (Space 1)) (V : BoundedPotential 1) (u₀ : H1Space 1) (u₁ : L2Space 1),
      IsOpen Ω ∧
      (∀ x ∈ Ω, 0 < V x) ∧
      (∀ x, 0 ≤ V x) ∧
      essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω ∧
      Distribution.dsupport (l2Distribution (u₁ + SobolevGreen.w1pValueL2 u₀)) ⊆ closure Ω ∧
      IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume ∧
      invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀) = 0 ∧
      IsDampedWaveWeakSolution V u₀ u₁ (dampedWaveSolution V u₀ u₁) ∧
      ¬ ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
        (1 + t) * ‖SobolevGreen.w1pValueL2 (dampedWaveSolution V u₀ u₁ t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
            ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  let T : {t : ℝ // 0 ≤ t} → zeroOnOpenSubmodule →L[ℝ] L2Space 1 := fun t ↦
    Real.sqrt (1 + t.1) •
      (SobolevGreen.w1pValueL2.comp
        ((dampedWaveFromVelocityCLM errataPotential t.1).comp zeroOnOpenSubmodule.subtypeL))
  have hT_norm_sq : ∀ (t : {t : ℝ // 0 ≤ t}) (f : zeroOnOpenSubmodule),
      ‖T t f‖ ^ 2 =
        (1 + t.1) *
          ‖SobolevGreen.w1pValueL2
              (dampedWaveSolution errataPotential 0 (f : L2Space 1) t.1)‖ ^ 2 := by
    intro t f
    simp only [T, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, dampedWaveFromVelocityCLM_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith [t.2] : 0 ≤ 1 + t.1)]
  have hexists_f : ∃ f : zeroOnOpenSubmodule, ¬ ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (1 + t) *
          ‖SobolevGreen.w1pValueL2 (dampedWaveSolution errataPotential 0 (f : L2Space 1) t)‖ ^ 2 ≤
        C * ‖(f : L2Space 1)‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hpt : ∀ f : zeroOnOpenSubmodule, ∃ B : ℝ, ∀ t : {t : ℝ // 0 ≤ t}, ‖T t f‖ ≤ B := by
      intro f
      obtain ⟨C, hC_pos, hC⟩ := hall f
      refine ⟨Real.sqrt C * ‖(f : L2Space 1)‖, fun t ↦ le_of_sq_le_sq_nonneg (by positivity) ?_⟩
      rw [hT_norm_sq, mul_pow, Real.sq_sqrt hC_pos.le]
      exact hC t.1 t.2
    obtain ⟨B, hB⟩ := banach_steinhaus hpt
    let K : ℝ := max B 1
    refine not_uniform_bound_on_zeroOnOpenSubmodule
      ⟨K ^ 2, sq_pos_of_pos (lt_max_of_lt_right zero_lt_one), fun f t ht ↦ ?_⟩
    have hop : ‖T ⟨t, ht⟩ f‖ ≤ K * ‖(f : L2Space 1)‖ :=
      ((T ⟨t, ht⟩).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right ((hB ⟨t, ht⟩).trans (le_max_left B 1)) (norm_nonneg f))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rwa [hT_norm_sq, mul_pow] at hsq
  obtain ⟨f, hf_no⟩ := hexists_f
  obtain ⟨hint_Ω, hinv_zero⟩ := integrableOn_and_invPotentialIntegral_eq_zero f.2
  refine ⟨errataOpenSet, errataPotential, 0, (f : L2Space 1), isOpen_errataOpenSet,
    fun _ hx ↦ errataPotential_pos_on hx, errataPotential_nonneg, ?_, ?_, ?_, ?_,
    isDampedWaveWeakSolution_dampedWaveSolution errataPotential 0 (f : L2Space 1), ?_⟩
  · rw [closure_errataOpenSet]; exact subset_univ _
  · rw [closure_errataOpenSet]; exact subset_univ _
  · simpa [map_zero, add_zero] using hint_Ω
  · simpa [map_zero, add_zero] using hinv_zero
  · rintro ⟨C, hC_pos, hC⟩
    refine hf_no ⟨C, hC_pos, fun t ht ↦ ?_⟩
    simpa [map_zero, norm_zero, add_zero, hinv_zero] using hC t ht

/-- **Refutation of Uniform Localized Decay Under Unguarded Closure Support**: there exist an open
set `Ω ⊆ Space 1` and a nonnegative bounded continuous potential `V ∈ BC(Space 1)` strictly
positive on `Ω` for which no uniform constant `C > 0` bounds `(1 + t) ‖u(t)‖²` across all initial
data `(u₀, u₁)` with `essSupportL2 (u₁ + u₀) ⊆ closure Ω` and integrable `|u₁ + u₀|² / V` on `Ω`. -/
theorem not_dampedWave_unguarded_closure_uniform_decay :
    ∃ (Ω : Set (Space 1)) (V : BoundedPotential 1),
      IsOpen Ω ∧
      (∀ x ∈ Ω, 0 < V x) ∧
      (∀ x, 0 ≤ V x) ∧
      ¬ ∃ C > 0, ∀ (u₀ : H1Space 1) (u₁ : L2Space 1),
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω →
        IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume →
        ∀ t : ℝ, 0 ≤ t →
          (1 + t) * ‖SobolevGreen.w1pValueL2 (dampedWaveSolution V u₀ u₁ t)‖ ^ 2 ≤
            C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
              ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
              invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  obtain ⟨Ω, V, u₀, u₁, hΩ, hV_pos, hV_nonneg, hsupp, _, hint, _, _, hno⟩ :=
    exists_dampedWave_unguarded_closure_counterexample
  refine ⟨Ω, V, hΩ, hV_pos, hV_nonneg, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  exact hno ⟨C, hC_pos, hC u₀ u₁ hsupp hint⟩

/-- **Necessity of Frontier Regularity in `dampedWave_fast_decay_localized`**: omitting the
null-frontier hypothesis `volume (frontier Ω) = 0` from `dampedWave_fast_decay_localized` makes its
joint energy-and-`L²` decay conclusion false in dimension `n = 1`. -/
theorem not_dampedWave_fast_decay_localized_without_frontier_null :
    ∃ (Ω : Set (Space 1)) (V : BoundedPotential 1),
      IsOpen Ω ∧
      volume (frontier Ω) ≠ 0 ∧
      (∀ x ∈ Ω, 0 < V x) ∧
      (∀ x, 0 ≤ V x) ∧
      ¬ ∃ C > 0, ∀ (u₀ : H1Space 1) (u₁ : L2Space 1),
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω →
        IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume →
        ∀ (u : ℝ → H1Space 1), IsDampedWaveWeakSolution V u₀ u₁ u →
        ∀ t : ℝ, 0 ≤ t →
          (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
            C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
              ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
              invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
          (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
            C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
              ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
              invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  refine ⟨errataOpenSet, errataPotential, isOpen_errataOpenSet,
    volume_frontier_errataOpenSet_ne_zero, fun _ hx ↦ errataPotential_pos_on hx,
    errataPotential_nonneg, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  refine not_uniform_bound_on_zeroOnOpenSubmodule ⟨C, hC_pos, fun f t ht ↦ ?_⟩
  obtain ⟨hint_Ω, hinv_zero⟩ := integrableOn_and_invPotentialIntegral_eq_zero f.2
  have hsupp : essSupportL2 ((f : L2Space 1) + SobolevGreen.w1pValueL2 (0 : H1Space 1)) ⊆
      closure errataOpenSet := by rw [closure_errataOpenSet]; exact subset_univ _
  have hint : IntegrableOn
      (fun x ↦
        |((f : L2Space 1) + SobolevGreen.w1pValueL2 (0 : H1Space 1)) x| ^ 2 / errataPotential x)
      errataOpenSet volume := by simpa [map_zero, add_zero] using hint_Ω
  have h := (hC 0 (f : L2Space 1) hsupp hint
    (dampedWaveSolution errataPotential 0 (f : L2Space 1))
    (isDampedWaveWeakSolution_dampedWaveSolution errataPotential 0 (f : L2Space 1)) t ht).2
  simpa [map_zero, norm_zero, add_zero, hinv_zero] using h

private lemma heat_factor_one_dissipation_neg_of_ne_zero {u₀ : L2Space 1} (hu₀_ne : u₀ ≠ 0) :
    let V : BoundedPotential 1 := BoundedContinuousFunction.const (Space 1) (1 : ℝ)
    let hV : ∀ x : Space 1, 0 ≤ V x := fun _ ↦ zero_le_one
    Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume ∧
      ∃ t > 0, ∀ (uH2 : ℝ → H2Space 1),
        ContinuousOn uH2 (Set.Ioi 0) →
        (∀ s > 0, SobolevGreen.w22ValueL2 (uH2 s) = heatSolution V hV u₀ s) →
        (∀ s > 0, deriv (heatSolution V hV u₀) s - SobolevGreen.w22LaplacianL2 (uH2 s) +
          SobolevGreen.mulBoundedContL2 V (heatSolution V hV u₀ s) = 0) →
        deriv (fun s ↦ ‖heatSolution V hV u₀ s‖ ^ 2) t +
          ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
          ∫ x, V x * |heatSolution V hV u₀ t x| ^ 2 < 0 := by
  intro V hV_nonneg
  have hint_u₀ : Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume := by
    have hfun : (fun x : Space 1 ↦ |u₀ x| ^ 2 / V x) = fun x ↦ ‖u₀ x‖ ^ 2 := by
      ext x; simp [V, Real.norm_eq_abs]
    rw [hfun]
    exact (Lp.memLp u₀).integrable_norm_pow two_ne_zero
  let u := heatSolution V hV_nonneg u₀
  obtain ⟨hu_cont, hu_zero, hu_C1, _⟩ :=
    (isHeatClassicalSolution_iff V u₀ u).mp (isHeatClassicalSolution_heatSolution hV_nonneg u₀)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  have hnorm_cwa : ContinuousWithinAt (fun s ↦ ‖u s‖) (Set.Ici 0) 0 :=
    (hu_cont.norm).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hnorm_cwa (‖u₀‖ / 2) (by positivity)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    change δ / 2 < δ
    linarith
  have ht_ball : dist ‖u t‖ ‖u 0‖ < ‖u₀‖ / 2 := hδ (Set.mem_Ici.mpr ht_pos.le) ht_dist
  have hut_pos : 0 < ‖u t‖ := by
    rw [Real.dist_eq, hu_zero] at ht_ball
    linarith [(abs_lt.mp ht_ball).1]
  refine ⟨hint_u₀, t, ht_pos, fun uH2 _ hval hpde ↦ ?_⟩
  have hderiv := PotentialParabolic.hasDerivAt_norm_sq hu_C1 hval hpde ht_pos
  rw [hderiv.deriv, SobolevGreen.inner_mulBoundedContL2_self]
  have hmul : SobolevGreen.mulBoundedContL2 V (u t) = u t := by
    apply Lp.ext
    filter_upwards [SobolevGreen.mulBoundedContL2_ae V (u t)] with x hx
    simpa [V] using hx
  have hV_int : ∫ x : Space 1, V x * |u t x| ^ 2 = ‖u t‖ ^ 2 := by
    rw [← SobolevGreen.inner_mulBoundedContL2_self, hmul, real_inner_self_eq_norm_sq]
  have hgrad_nonneg : 0 ≤ ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 :=
    sq_nonneg _
  have hut_sq_pos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos hut_pos
  linarith

/-- **Counterexample to the Factor-1 Heat Dissipation Display Identity**: on `Space 1` with constant
potential `V ≡ 1` and nonzero Gaussian initial datum `u₀ = h2ValueL2 gaussianH2`, the canonical
classical solution `u = heatSolution V hV u₀` admits a time `t > 0` at which every spatial lift
`uH2` witnessing `IsHeatClassicalSolution V u₀ u` satisfies
`deriv (fun s ↦ ‖u s‖ ^ 2) t + ‖∇ uH2 t‖² + ∫ x, V x * |u t x|² < 0`, refuting the literal
factor-`1` display identity missing the `1 / 2` prefactor on `d/dt ‖u(t)‖²`. -/
theorem exists_heat_factor_one_dissipation_counterexample :
    ∃ (V : BoundedPotential 1) (hV : ∀ x, 0 ≤ V x) (u₀ : L2Space 1),
      (∀ x, 0 < V x) ∧
      u₀ ≠ 0 ∧
      Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume ∧
      ∃ t > 0, ∀ (uH2 : ℝ → H2Space 1),
        ContinuousOn uH2 (Set.Ioi 0) →
        (∀ s > 0, SobolevGreen.w22ValueL2 (uH2 s) = heatSolution V hV u₀ s) →
        (∀ s > 0, deriv (heatSolution V hV u₀) s - SobolevGreen.w22LaplacianL2 (uH2 s) +
          SobolevGreen.mulBoundedContL2 V (heatSolution V hV u₀ s) = 0) →
        deriv (fun s ↦ ‖heatSolution V hV u₀ s‖ ^ 2) t +
          ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
          ∫ x, V x * |heatSolution V hV u₀ t x| ^ 2 < 0 := by
  let u₀ : L2Space 1 :=
    have : Nontrivial (Space 1) := nontrivial_space le_rfl
    SobolevGreen.h2ValueL2 (TauCeti.LaplacianH2Space.gaussianH2 (E := Space 1))
  have hu₀_ne : u₀ ≠ 0 := by
    have : Nontrivial (Space 1) := nontrivial_space le_rfl
    intro h0
    exact TauCeti.LaplacianH2Space.gaussianH2_ne_zero (E := Space 1)
      (SobolevGreen.injective_h2ValueL2 (h0.trans (map_zero _).symm))
  obtain ⟨hint_u₀, t, ht_pos, hneg⟩ := heat_factor_one_dissipation_neg_of_ne_zero hu₀_ne
  exact ⟨BoundedContinuousFunction.const (Space 1) (1 : ℝ), fun _ ↦ zero_le_one, u₀,
    fun _ ↦ zero_lt_one, hu₀_ne, hint_u₀, t, ht_pos, hneg⟩

/-- **Smooth Compactly Supported Counterexample to the Factor-1 Heat Dissipation Display**:
even when the initial datum `u₀` arises from a nonzero smooth compactly supported test function
`φ ∈ C₀^∞(Space 1)` (matching the smoothness hypothesis in Section 4), the literal factor-`1`
dissipation sum is strictly negative at some `t > 0`. -/
theorem exists_heat_factor_one_dissipation_testFunction_counterexample :
    ∃ (V : BoundedPotential 1) (hV : ∀ x, 0 ≤ V x) (φ : 𝓓((⊤ : Opens (Space 1)), ℝ)),
      let u₀ : L2Space 1 := SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      (∀ x, 0 < V x) ∧
      φ ≠ 0 ∧
      u₀ ≠ 0 ∧
      Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume ∧
      ∃ t > 0, ∀ (uH2 : ℝ → H2Space 1),
        ContinuousOn uH2 (Set.Ioi 0) →
        (∀ s > 0, SobolevGreen.w22ValueL2 (uH2 s) = heatSolution V hV u₀ s) →
        (∀ s > 0, deriv (heatSolution V hV u₀) s - SobolevGreen.w22LaplacianL2 (uH2 s) +
          SobolevGreen.mulBoundedContL2 V (heatSolution V hV u₀ s) = 0) →
        deriv (fun s ↦ ‖heatSolution V hV u₀ s‖ ^ 2) t +
          ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
          ∫ x, V x * |heatSolution V hV u₀ t x| ^ 2 < 0 := by
  let φ : 𝓓((⊤ : Opens (Space 1)), ℝ) := scaledTestFunction zero_lt_one
  let u₀ : L2Space 1 := SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval : φ (scaledCenter 1) = 0 := by rw [h0]; rfl
    have h1 : φ (scaledCenter 1) = 1 :=
      scaledBumpFun_eq_one_of_mem zero_lt_one (Metric.mem_closedBall_self zero_le_one)
    linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
    have h1 : TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ = 0 :=
      SobolevGreen.injective_w1pValueL2 (h0.trans (map_zero _).symm)
    hφ_ne (TauCeti.W1p.ofTestFunctionₗ_injective (h1.trans (map_zero _).symm))
  obtain ⟨hint_u₀, t, ht_pos, hneg⟩ := heat_factor_one_dissipation_neg_of_ne_zero hu₀_ne
  exact ⟨BoundedContinuousFunction.const (Space 1) (1 : ℝ), fun _ ↦ zero_le_one, φ,
    fun _ ↦ zero_lt_one, hφ_ne, hu₀_ne, hint_u₀, t, ht_pos, hneg⟩

end Papers.arxiv_2211_03389

end
