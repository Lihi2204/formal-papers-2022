module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_09291.Defs

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Preliminary Deterministic Estimates for the Laplace Lower Bound

This module formalizes Section 4.1 of Budhiraja and Waterbury
(`arXiv:2205.09291v1`), carrying out the three-step deterministic approximation of a near-optimal
controlled trajectory for the empirical measure rate function `rateFun`:

1. **Uniform continuity and variational infimum** (`exists_pos_forall_l1Dist_lt_abs_sub_lt`,
   `bddBelow_range_add_rateFun`, `exists_near_optimal_measure_and_control`).
2. **Step 1: Nondegeneracy and time reversal** (`SolvesControlEq.mix_stationaryDist`, `revPath`,
   `revControl`, `revCost`, `revPath_eq_integral`, `revCost_le_controlCost`).
3. **Closed-form forward trajectory solver** (`revForwardSol`, `revForwardPath`,
   `probVec_revForwardPath_eq_integral`, `l1Dist_revForwardPath_le_of_integral_diff`,
   `revForwardPath_eq_revPath`): explicit variation of constants
   `M̂(t) = e^{-t} q + ∫_0^t e^{-(t - s)} u(s) ds` inside `ProbabilityMeasure (Fin d)`.
4. **Step 2: Mollification of the control** (`extControl`, `mollifyControl`,
   `l1Dist_mollifyControl_le`, `l1Dist_revForwardPath_mollifyControl_le`,
   `relEnt_mollifyControl_le`, `revCost_mollifyControl_le`).
5. **Step 3: Piecewise constant discretization and master near-optimal trajectory**
   (`piecewiseControl`, `l1Dist_revForwardPath_piecewiseControl_le`,
   `revCost_piecewiseControl_le`, `exists_piecewise_near_optimal_trajectory`).

## Main declarations

- `Papers.arxiv_2205_09291.exists_pos_forall_l1Dist_lt_abs_sub_lt`
- `Papers.arxiv_2205_09291.SolvesControlEq.mix_stationaryDist`
- `Papers.arxiv_2205_09291.revPath`, `revControl`, `revCost`,
  `revPath_eq_integral`, `revCost_le_controlCost`
- `Papers.arxiv_2205_09291.revForwardSol`, `revForwardPath`,
  `probVec_revForwardPath_eq_integral`, `l1Dist_revForwardPath_le_of_integral_diff`
- `Papers.arxiv_2205_09291.extControl`, `mollifyControl`,
  `l1Dist_mollifyControl_le`, `l1Dist_revForwardPath_mollifyControl_le`,
  `revCost_mollifyControl_le`
- `Papers.arxiv_2205_09291.piecewiseControl`,
  `l1Dist_revForwardPath_piecewiseControl_le`, `revCost_piecewiseControl_le`
- `Papers.arxiv_2205_09291.exists_piecewise_near_optimal_trajectory`

## Source correspondence

- Section 4.1:
  - Step 1: `SolvesControlEq.mix_stationaryDist`,
    `revPath`, `revControl`, `revPath_eq_integral`, `revCost_le_controlCost`.
  - Step 2:
    `revForwardPath`, `mollifyControl`, `l1Dist_mollifyControl_le`,
    `l1Dist_revForwardPath_mollifyControl_le`, `revCost_mollifyControl_le`.
  - Step 3: `piecewiseControl`,
    `l1Dist_revForwardPath_piecewiseControl_le`, `revCost_piecewiseControl_le`.
- Section 4.3:
  `exists_piecewise_near_optimal_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

/-! ### 0. Private Measurability and Integrability Helpers -/

section PrivateHelpers

variable {d : ℕ}

private lemma continuous_to_measurable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {f : α → ProbabilityMeasure (Fin d)} (hf : Continuous f) :
    Measurable f :=
  measurable_iff_forall_probVec.mpr fun x ↦ ((continuous_probVec x).comp hf).measurable

private lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C a b : ℝ}
    (hC : ∀ r ∈ Set.uIcc a b, |f r| ≤ C) : IntervalIntegrable f volume a b := by
  have : Fact (volume (uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
  refine intervalIntegrable_iff.mpr (Integrable.of_bound hf.aestronglyMeasurable C ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Real.norm_eq_abs]; exact hC r (Set.uIoc_subset_uIcc hr)

private lemma intervalIntegrable_probVec_control' {η : ℝ → ProbabilityMeasure (Fin d)}
    (hη : Measurable η) (x : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ probVec (η s) x) volume a b := by
  have hm : Measurable (fun s ↦ probVec (η s) x) := (measurable_probVec x).comp hη
  refine intervalIntegrable_of_bound hm (C := 1) fun s _ ↦ ?_
  rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _

private lemma intervalIntegrable_probVec_path' (M : C(ℝ≥0, ProbabilityMeasure (Fin d)))
    (x : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ probVec (M s.toNNReal) x) volume a b :=
  ((continuous_probVec x).comp (M.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b

private lemma measurable_relEnt_kernelMap {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {η M : ℝ → ProbabilityMeasure (Fin d)}
    (hη : Measurable η) (hM : Measurable M) :
    Measurable (fun s ↦ relEnt (η s) (kernelMap A hA (M s))) := by
  have heq : (fun s ↦ relEnt (η s) (kernelMap A hA (M s))) =
      fun s ↦ ∑ x : Fin d, probVec (η s) x *
        Real.log (probVec (η s) x / probVec (kernelMap A hA (M s)) x) :=
    funext fun s ↦ relEnt_eq_sum (probVec_kernelMap_pos A hA (M s))
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have h1 := (measurable_probVec x).comp hη
  have h2 : Measurable (fun s ↦ probVec (kernelMap A hA (M s)) x) := by
    simp only [probVec_kernelMap]
    exact Finset.measurable_sum Finset.univ fun y _ ↦
      ((measurable_probVec y).comp hM).mul measurable_const
  exact h1.mul (Real.measurable_log.comp (h1.div h2))

private lemma intervalIntegrable_exp_mul_relEnt [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {η M : ℝ → ProbabilityMeasure (Fin d)}
    (hη : Measurable η) (hM : Measurable M) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp s * relEnt (η s) (kernelMap A hA (M s)))
      volume a b := by
  have hm : Measurable (fun s : ℝ ↦ Real.exp s * relEnt (η s) (kernelMap A hA (M s))) :=
    Real.continuous_exp.measurable.mul (measurable_relEnt_kernelMap hA hη hM)
  refine intervalIntegrable_of_bound hm
    (C := Real.exp (max a b) * |Real.log (posLowerBound A)|) fun s hs ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.exp_pos s).le, abs_of_nonneg (relEnt_nonneg _ _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hs.2)
    ((relEnt_le_neg_log_of_pos A hA _ _).trans (neg_le_abs _))
    (relEnt_nonneg _ _) (Real.exp_pos _).le

private lemma mul_log_abs_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |p * Real.log p| ≤ 1 := by
  rcases hp₀.eq_or_lt with rfl | hpos
  · simp
  · rw [abs_mul, abs_of_nonneg hpos.le, abs_of_nonpos (Real.log_nonpos hpos.le hp₁)]
    have hsub : -Real.log p ≤ p⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have hmul := mul_le_mul_of_nonneg_left hsub hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul; linarith

private lemma exp_neg_mul_exp_sub_one_mul_le {T E : ℝ} (hE : 0 ≤ E) :
    Real.exp (-T) * ((Real.exp T - 1) * E) ≤ E := by
  rw [← mul_assoc, show Real.exp (-T) * (Real.exp T - 1) = 1 - Real.exp (-T) by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
  exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hE).trans_eq (one_mul E)

private lemma intervalIntegral_add_const_le {f g : ℝ → ℝ} {T E : ℝ} (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hf : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * f s) volume 0 T)
    (hg : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * g s) volume 0 T)
    (hpt : ∀ s ∈ Set.Icc 0 T, f s ≤ g s + E) :
    Real.exp (-T) * (∫ s in (0 : ℝ)..T, Real.exp s * f s) ≤
      Real.exp (-T) * (∫ s in (0 : ℝ)..T, Real.exp s * g s) + E := by
  have h2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * E) volume 0 T :=
    (Real.continuous_exp.mul (continuous_const (y := E))).intervalIntegrable 0 T
  have hfn : (fun s : ℝ ↦ Real.exp s * (g s + E)) = fun s ↦ Real.exp s * g s + Real.exp s * E :=
    funext fun s ↦ by ring
  have hmono := intervalIntegral.integral_mono_on hT hf (by rw [hfn]; exact hg.add h2) fun s hs ↦
    mul_le_mul_of_nonneg_left (hpt s hs) (Real.exp_pos _).le
  rw [hfn, intervalIntegral.integral_add hg h2, intervalIntegral.integral_mul_const,
    integral_exp, Real.exp_zero] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-T)).le
  linarith [exp_neg_mul_exp_sub_one_mul_le (T := T) hE]

end PrivateHelpers

/-! ### 1. Uniform Continuity on `ProbabilityMeasure (Fin d)` and Variational Infimum -/

section UniformContinuity

variable {d : ℕ}

private lemma continuous_l1Dist_right (x : ProbabilityMeasure (Fin d)) :
    Continuous (fun m : ProbabilityMeasure (Fin d) ↦ l1Dist m x) := by
  simp only [l1Dist_def]
  exact continuous_finsetSum Finset.univ fun y _ ↦
    ((continuous_probVec y).sub continuous_const).abs

/-- Every continuous real-valued function on `ProbabilityMeasure (Fin d)` is uniformly continuous
with respect to `l1Dist`. -/
theorem exists_pos_forall_l1Dist_lt_abs_sub_lt {F : ProbabilityMeasure (Fin d) → ℝ}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ m₁ m₂ : ProbabilityMeasure (Fin d), l1Dist m₁ m₂ < η → |F m₁ - F m₂| < ε := by
  by_cases hne : Nonempty (ProbabilityMeasure (Fin d))
  · have hloc : ∀ x : ProbabilityMeasure (Fin d),
        ∃ r > 0, ∀ y : ProbabilityMeasure (Fin d), l1Dist y x < 2 * r → |F y - F x| < ε / 2 := by
      intro x; by_contra h; push Not at h
      choose y hy_d hy_v using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
      have htend_d : Tendsto (fun n ↦ l1Dist (y n) x) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ l1Dist_nonneg _ _) (fun n ↦ (hy_d n).le) <| by
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_F : Tendsto (fun n ↦ |F (y n) - F x|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, abs_zero] using
          (((hF.tendsto x).comp (tendsto_iff_l1Dist.mpr htend_d)).sub
            (tendsto_const_nhds (x := F x))).abs
      linarith [ge_of_tendsto' htend_F hy_v]
    choose r hr_pos hr_bound using hloc
    let V : ProbabilityMeasure (Fin d) → Set (ProbabilityMeasure (Fin d)) :=
      fun x ↦ {m | l1Dist m x < r x}
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun x ↦
      (isOpen_lt (continuous_l1Dist_right x) continuous_const).mem_nhds
        (by change l1Dist x x < r x; rw [l1Dist_self]; exact hr_pos x)
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨m₀⟩
      rcases Set.mem_iUnion₂.mp (show m₀ ∈ ⋃ x ∈ t, V x by rw [ht]; trivial) with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hr_pos x, fun m₁ m₂ hm ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (show m₁ ∈ ⋃ x ∈ t, V x by rw [ht]; trivial) with ⟨x, hx_m, hx_V⟩
    have hr_le : t.inf' ht_ne r ≤ r x := Finset.inf'_le r hx_m
    have hd₁ : l1Dist m₁ x < r x := hx_V
    have hd₂ : l1Dist m₂ x < 2 * r x := by
      have htri := l1Dist_triangle m₂ m₁ x; rw [l1Dist_comm m₂ m₁] at htri; linarith
    calc
      |F m₁ - F m₂| = |(F m₁ - F x) - (F m₂ - F x)| := by ring_nf
      _ ≤ |F m₁ - F x| + |F m₂ - F x| := abs_sub _ _
      _ < ε / 2 + ε / 2 :=
        add_lt_add (hr_bound x m₁ (by linarith [hr_pos x])) (hr_bound x m₂ hd₂)
      _ = ε := add_halves ε
  · exact ⟨1, zero_lt_one, fun m₁ _ _ ↦ (hne ⟨m₁⟩).elim⟩

/-- For any continuous `F : ProbabilityMeasure (Fin d) → ℝ`, the variational range
`Set.range (fun m ↦ F m + rateFun A hA m)` is bounded below. -/
lemma bddBelow_range_add_rateFun (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    {F : ProbabilityMeasure (Fin d) → ℝ} (hF : Continuous F) :
    BddBelow (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hF).bddBelow
  exact ⟨C, by rintro _ ⟨m, rfl⟩; linarith [hC ⟨m, Set.mem_univ m, rfl⟩, rateFun_nonneg A hA m]⟩

/-- Selection of a near-optimal target measure `m₀` and admissible trajectory `(η₀, M₀)` whose
combined functional `F m₀ + controlCost A hA η₀ M₀` is within `2 * ε` of
`⨅ m, (F m + rateFun A hA m)`. -/
lemma exists_near_optimal_measure_and_control [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {F : ProbabilityMeasure (Fin d) → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : ProbabilityMeasure (Fin d)) (η₀ : ℝ → ProbabilityMeasure (Fin d))
      (M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d))),
      SolvesControlEq m₀ η₀ M₀ ∧
        F m₀ + controlCost A hA η₀ M₀ ≤
          (⨅ m : ProbabilityMeasure (Fin d), F m + rateFun A hA m) + 2 * ε := by
  have : Nonempty (ProbabilityMeasure (Fin d)) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  have hbdd := bddBelow_range_add_rateFun A hA hF
  obtain ⟨m₀, hm₀⟩ := exists_lt_of_ciInf_lt
    (show (⨅ m : ProbabilityMeasure (Fin d), F m + rateFun A hA m) <
      (⨅ m : ProbabilityMeasure (Fin d), F m + rateFun A hA m) + ε by linarith)
  obtain ⟨η₀, M₀, hsol, hcost⟩ := exists_admissible_controlCost_lt A hA m₀ hε
  exact ⟨m₀, η₀, M₀, hsol, by linarith [hbdd]⟩

end UniformContinuity

/-! ### 2. Step 1: Nondegeneracy Mixing and Time Reversal -/

section Step1Nondegeneracy

variable {d : ℕ}

/-- Mixing an admissible trajectory `(m₀, η₀, M₀)` with the stationary trajectory `(m_*, m_*, m_*)`
by `κ ∈ (0, 1]` yields a uniformly nondegenerate admissible trajectory with no larger cost
(`eq:mkappacomb`, `eq:358`, `eq:1243`). -/
theorem SolvesControlEq.mix_stationaryDist [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {m₀ : ProbabilityMeasure (Fin d)}
    {η₀ : ℝ → ProbabilityMeasure (Fin d)} {M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h₀ : SolvesControlEq m₀ η₀ M₀) (κ : ℝ) (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    let hκ' : κ ∈ Set.Icc (0 : ℝ) 1 := ⟨hκ.1.le, hκ.2⟩
    let m₁ := probMix κ hκ' m₀ (stationaryDist A hA)
    let η₁ := fun s ↦ probMix κ hκ' (η₀ s) (stationaryDist A hA)
    let M₁ := probMixPath κ hκ' M₀ (ContinuousMap.const ℝ≥0 (stationaryDist A hA))
    SolvesControlEq m₁ η₁ M₁ ∧
      l1Dist m₁ m₀ ≤ 2 * κ ∧
      controlCost A hA η₁ M₁ ≤ controlCost A hA η₀ M₀ ∧
      0 < κ * posLowerBound A ∧
      (∀ (s : ℝ) (x : Fin d), κ * posLowerBound A ≤ probVec (η₁ s) x) ∧
      (∀ (t : ℝ≥0) (x : Fin d), κ * posLowerBound A ≤ probVec (M₁ t) x) := by
  set hκ' : κ ∈ Set.Icc (0 : ℝ) 1 := ⟨hκ.1.le, hκ.2⟩
  set mstar := stationaryDist A hA
  set m₁ := probMix κ hκ' m₀ mstar; set η₁ := fun s ↦ probMix κ hκ' (η₀ s) mstar
  set M₁ := probMixPath κ hκ' M₀ (ContinuousMap.const ℝ≥0 mstar)
  have hsol₁ := h₀.convex_comb (solvesControlEq_const mstar) κ hκ'
  have hdist : l1Dist m₁ m₀ ≤ 2 * κ := by
    rw [l1Dist_comm, l1Dist_probMix_left κ hκ' m₀ mstar, mul_comm]
    exact mul_le_mul_of_nonneg_right (l1Dist_le_two m₀ mstar) hκ'.1
  have hcost : controlCost A hA η₁ M₁ ≤ controlCost A hA η₀ M₀ := by
    rw [controlCost_def, controlCost_def]
    refine integral_mono (integrableOn_controlCost_integrand A hA hsol₁.1 M₁)
      (integrableOn_controlCost_integrand A hA h₀.1 M₀) fun s ↦
      mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [show kernelMap A hA (M₁ s.toNNReal) =
        probMix κ hκ' (kernelMap A hA (M₀ s.toNNReal)) (kernelMap A hA mstar) by
      simp only [M₁, probMixPath_apply, ContinuousMap.const_apply, kernelMap_probMix]]
    have hconv := relEnt_convex κ hκ' (ν₁ := η₀ s) (ν₂ := mstar)
      (probVec_kernelMap_pos A hA (M₀ s.toNNReal)) (probVec_kernelMap_pos A hA mstar)
    have hstat : relEnt mstar (kernelMap A hA mstar) = 0 := by simp [mstar]
    rw [hstat, mul_zero, add_zero] at hconv
    exact hconv.trans ((mul_le_mul_of_nonneg_right (sub_le_self 1 hκ'.1)
      (relEnt_nonneg _ _)).trans_eq (one_mul _))
  have hlower (ν : ProbabilityMeasure (Fin d)) (x : Fin d) :
      κ * posLowerBound A ≤ probVec (probMix κ hκ' ν mstar) x := by
    rw [probVec_probMix]
    have h1 := mul_nonneg (sub_nonneg.mpr hκ'.2) (probVec_nonneg ν x)
    have h2 := mul_le_mul_of_nonneg_left (posLowerBound_le_probVec_stationaryDist A hA x) hκ'.1
    linarith
  exact ⟨hsol₁, hdist, hcost, mul_pos hκ.1 hA.posLowerBound_pos, fun s x ↦ hlower (η₀ s) x,
    fun t x ↦ by
      simpa only [M₁, probMixPath_apply, ContinuousMap.const_apply] using hlower (M₀ t) x⟩

/-- Time reversal `M̂(t) = M((T - t)₊)` of a trajectory `M` relative to horizon `T`. -/
noncomputable def revPath (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) (T t : ℝ) :
    ProbabilityMeasure (Fin d) := M (T - t).toNNReal
/-- Unfolding formula for `revPath`. -/
lemma revPath_def (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) (T t : ℝ) :
    revPath M T t = M (T - t).toNNReal := rfl
/-- Evaluation of `revPath` at `t = 0` yields `M T.toNNReal`. -/
@[simp] lemma revPath_zero (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) (T : ℝ) :
    revPath M T 0 = M T.toNNReal := by simp [revPath_def]
/-- Evaluation of `revPath` at `t = T` yields `M 0`. -/
@[simp] lemma revPath_self (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) (T : ℝ) :
    revPath M T T = M 0 := by simp [revPath_def]
/-- Continuity of `t ↦ revPath M T t`. -/
@[fun_prop] lemma continuous_revPath (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) (T : ℝ) :
    Continuous (revPath M T) :=
  M.continuous.comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))

/-- `revPath M T` inherits `2`-Lipschitz regularity on `[0, T]` from `SolvesControlEq`. -/
lemma l1Dist_revPath_le {m : ProbabilityMeasure (Fin d)} {η : ℝ → ProbabilityMeasure (Fin d)}
    {M : C(ℝ≥0, ProbabilityMeasure (Fin d))} (h : SolvesControlEq m η M) {T u s : ℝ}
    (hu : u ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    l1Dist (revPath M T u) (revPath M T s) ≤ 2 * |u - s| := by
  have hlip := h.lipschitz (T - u).toNNReal (T - s).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2), Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
    show (T - u) - (T - s) = -(u - s) by ring, abs_neg] at hlip
  exact hlip

/-- Time reversal `η̂(s) = η(T - s)` of a control `η` relative to horizon `T`. -/
noncomputable def revControl (η : ℝ → ProbabilityMeasure (Fin d)) (T s : ℝ) :
    ProbabilityMeasure (Fin d) := η (T - s)

/-- Unfolding formula for `revControl`. -/
lemma revControl_def (η : ℝ → ProbabilityMeasure (Fin d)) (T s : ℝ) :
    revControl η T s = η (T - s) := rfl

/-- `revControl` preserves Giry measurability. -/
lemma measurable_revControl {η : ℝ → ProbabilityMeasure (Fin d)} (hη : Measurable η) (T : ℝ) :
    Measurable (revControl η T) := hη.comp (measurable_const.sub measurable_id)

/-- Forward integral equation for `revPath` on `[0, T]` (`eq:hatmit`):
`M̂(t) = M(T) + ∫_0^t η̂(s) ds - ∫_0^t M̂(s) ds`. -/
theorem revPath_eq_integral {m : ProbabilityMeasure (Fin d)} {η : ℝ → ProbabilityMeasure (Fin d)}
    {M : C(ℝ≥0, ProbabilityMeasure (Fin d))} (h : SolvesControlEq m η M) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : Fin d) :
    probVec (revPath M T t) x = probVec (M T.toNNReal) x +
      (∫ s in (0 : ℝ)..t, probVec (revControl η T s) x) -
      ∫ s in (0 : ℝ)..t, probVec (revPath M T s) x := by
  let T' : ℝ≥0 := ⟨T, ht.1.trans ht.2⟩; let u' : ℝ≥0 := ⟨T - t, sub_nonneg.mpr ht.2⟩
  have eqT : probVec (M T') x = probVec m x - (∫ s in (0 : ℝ)..T, probVec (η s) x) +
      ∫ s in (0 : ℝ)..T, probVec (M s.toNNReal) x := h.2 T' x
  have equ : probVec (M u') x = probVec m x - (∫ s in (0 : ℝ)..(T - t), probVec (η s) x) +
      ∫ s in (0 : ℝ)..(T - t), probVec (M s.toNNReal) x := h.2 u' x
  have hchg_η : ∫ s in (0 : ℝ)..t, probVec (revControl η T s) x =
      ∫ r in (T - t)..T, probVec (η r) x := by
    simpa only [revControl_def, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun r ↦ probVec (η r) x) T (a := 0) (b := t)
  have hchg_M : ∫ s in (0 : ℝ)..t, probVec (revPath M T s) x =
      ∫ r in (T - t)..T, probVec (M r.toNNReal) x := by
    simpa only [revPath_def, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun r ↦ probVec (M r.toNNReal) x) T (a := 0) (b := t)
  have hadj_η := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_probVec_control' h.1 x 0 (T - t))
    (intervalIntegrable_probVec_control' h.1 x (T - t) T)
  have hadj_M := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_probVec_path' M x 0 (T - t))
    (intervalIntegrable_probVec_path' M x (T - t) T)
  have hT_eq : T.toNNReal = T' := Real.toNNReal_of_nonneg (ht.1.trans ht.2)
  have hu_eq : (T - t).toNNReal = u' := Real.toNNReal_of_nonneg (sub_nonneg.mpr ht.2)
  rw [revPath_def, hT_eq, hu_eq, hchg_η, hchg_M]; linarith

/-- Finite-horizon time-reversed relative-entropy cost
`exp (-T) * ∫_0^T exp s * relEnt (u s) (K (M s)) ds`. -/
noncomputable def revCost (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T : ℝ) (u M : ℝ → ProbabilityMeasure (Fin d)) : ℝ :=
  Real.exp (-T) * ∫ s in (0 : ℝ)..T, Real.exp s * relEnt (u s) (kernelMap A hA (M s))

/-- Unfolding formula for `revCost`. -/
lemma revCost_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T : ℝ) (u M : ℝ → ProbabilityMeasure (Fin d)) :
    revCost A hA T u M =
      Real.exp (-T) * ∫ s in (0 : ℝ)..T, Real.exp s * relEnt (u s) (kernelMap A hA (M s)) := rfl

/-- The time-reversed cost on `[0, T]` is bounded above by the infinite-horizon `controlCost`
(`eq:firscostapp`). -/
theorem revCost_le_controlCost [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {η : ℝ → ProbabilityMeasure (Fin d)} (hη : Measurable η)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) {T : ℝ} (hT : 0 ≤ T) :
    revCost A hA T (revControl η T) (revPath M T) ≤ controlCost A hA η M := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r) * relEnt (η r) (kernelMap A hA (M r.toNNReal))
  have hcalc : revCost A hA T (revControl η T) (revPath M T) = ∫ r in (0 : ℝ)..T, g r := by
    rw [revCost_def, ← intervalIntegral.integral_const_mul,
      show (fun s : ℝ ↦ Real.exp (-T) *
          (Real.exp s * relEnt (revControl η T s) (kernelMap A hA (revPath M T s)))) =
        fun s : ℝ ↦ g (T - s) from funext fun s ↦ by
          simp only [g, revControl_def, revPath_def, ← mul_assoc, ← Real.exp_add,
            show -T + s = -(T - s) by ring]]
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left g T (a := 0) (b := T)
  rw [hcalc, controlCost_def, intervalIntegral.integral_of_le hT]
  exact setIntegral_mono_set (integrableOn_controlCost_integrand A hA hη M)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _))
    (Eventually.of_forall fun _ (hr : _ ∈ Set.Ioc 0 T) ↦ hr.1)

/-- Existence of a positive horizon `T > 0` satisfying `exp (-T + 1) * |log (posLowerBound A)| ≤ ε`
(`eq:sizeofT`). -/
lemma exists_pos_horizon_exp_bound [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ Real.exp (-T + 1) * |Real.log (posLowerBound A)| ≤ ε := by
  have htend : Tendsto (fun T : ℝ ↦ Real.exp (-T + 1) * |Real.log (posLowerBound A)|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds)).mul
        (tendsto_const_nhds (x := |Real.log (posLowerBound A)|))
  obtain ⟨T₀, hT₀⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  exact ⟨max 1 T₀, by positivity, (hT₀ (max 1 T₀) (le_max_right 1 T₀)).le⟩

end Step1Nondegeneracy

/-! ### 3. Closed-Form Forward Trajectory Solver and Perturbation Stability -/

section ForwardTrajectory

variable {d : ℕ}

/-- Explicit variation-of-constants coordinate formula
`e^{-t} q(x) + ∫_0^t e^{-(t - s)} u(s)(x) ds` for `t : ℝ≥0`. -/
noncomputable def revForwardCoord (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) (t : ℝ≥0) (x : Fin d) : ℝ :=
  Real.exp (-(t : ℝ)) * probVec q x +
    ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-((t : ℝ) - s)) * probVec (u s) x

private lemma intervalIntegrable_exp_mul_probVec {u : ℝ → ProbabilityMeasure (Fin d)}
    (hu : Measurable u) (x : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp s * probVec (u s) x) volume a b := by
  have hm : Measurable (fun s ↦ Real.exp s * probVec (u s) x) :=
    Real.continuous_exp.measurable.mul ((measurable_probVec x).comp hu)
  refine intervalIntegrable_of_bound hm (C := Real.exp (max a b)) fun s hs ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.exp_pos s).le, abs_of_nonneg (probVec_nonneg _ _)]
  exact (mul_le_of_le_one_right (Real.exp_pos s).le (probVec_le_one _ _)).trans
    (Real.exp_le_exp.mpr hs.2)

private lemma revForwardCoord_eq_factor (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) (t : ℝ≥0) (x : Fin d) :
    revForwardCoord q u t x =
      Real.exp (-(t : ℝ)) *
        (probVec q x + ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * probVec (u s) x) := by
  rw [revForwardCoord, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← mul_assoc, ← Real.exp_add, show -(t : ℝ) + s = -((t : ℝ) - s) by ring]

/-- The variation-of-constants coordinate formula `revForwardCoord` defines a probability
distribution on `Fin d` for any measurable control `u`. -/
lemma isProbDist_revForwardCoord (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) (t : ℝ≥0) :
    IsProbDist (revForwardCoord q u t) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ add_nonneg
    (mul_nonneg (Real.exp_pos _).le (probVec_nonneg q x))
    (intervalIntegral.integral_nonneg t.2 fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ x)), ?_⟩
  simp_rw [revForwardCoord_eq_factor]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_probVec_eq_one,
    ← intervalIntegral.integral_finsetSum (fun x _ ↦ intervalIntegrable_exp_mul_probVec hu x 0 t)]
  have hcongr : (fun s : ℝ ↦ ∑ x : Fin d, Real.exp s * probVec (u s) x) = Real.exp :=
    funext fun s ↦ by rw [← Finset.mul_sum, sum_probVec_eq_one, mul_one]
  rw [hcongr, integral_exp, Real.exp_zero]
  have hmul : Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination hmul

/-- Explicit forward state `M̂(t) = e^{-t} q + ∫_0^t e^{-(t - s)} u(s) ds` as a probability measure
on `Fin d` (falling back to `q` if `u` is not measurable). -/
noncomputable def revForwardSol (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) (t : ℝ≥0) : ProbabilityMeasure (Fin d) := by
  classical
  exact if hu : Measurable u then ofProbDist (isProbDist_revForwardCoord q hu t) else q

/-- Coordinate formula for `revForwardSol` when `u` is measurable. -/
lemma probVec_revForwardSol (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) (t : ℝ≥0) (x : Fin d) :
    probVec (revForwardSol q u t) x =
      Real.exp (-(t : ℝ)) * probVec q x +
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-((t : ℝ) - s)) * probVec (u s) x := by
  classical
  have hsol : revForwardSol q u t = ofProbDist (isProbDist_revForwardCoord q hu t) := by
    rw [revForwardSol]; exact dite_eq_left_of_eq_true (eq_true hu)
  rw [hsol, probVec_ofProbDist, revForwardCoord]

/-- Continuity of `t ↦ revForwardSol q u t`. -/
lemma continuous_revForwardSol (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) : Continuous (revForwardSol q u) := by
  classical
  by_cases hu : Measurable u
  · rw [continuous_iff_continuousAt]; intro t
    rw [ContinuousAt, tendsto_iff_forall_probVec]; intro x
    let φ : ℝ≥0 → ℝ := fun r ↦ Real.exp (-(r : ℝ)) *
      (probVec q x + ∫ s in (0 : ℝ)..(r : ℝ), Real.exp s * probVec (u s) x)
    have hfn : (fun r : ℝ≥0 ↦ probVec (revForwardSol q u r) x) = φ := funext fun r ↦ by
      rw [probVec_revForwardSol q hu r x, ← revForwardCoord, revForwardCoord_eq_factor]
    have hcont : Continuous φ := (Real.continuous_exp.comp continuous_subtype_val.neg).mul
      (continuous_const.add ((intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_exp_mul_probVec hu x a b) 0).comp continuous_subtype_val))
    rw [hfn, congrFun hfn t]; exact hcont.tendsto t
  · rw [show revForwardSol q u = fun _ ↦ q from funext fun _ ↦ by
      rw [revForwardSol]; exact dite_eq_right_of_eq_false (eq_false hu)]
    exact continuous_const

/-- Continuous trajectory `C(ℝ≥0, ProbabilityMeasure (Fin d))` solving the forward equation
`M̂(t) = q + ∫_0^t u(s) ds - ∫_0^t M̂(s) ds`. -/
noncomputable def revForwardPath (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) : C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
  ⟨revForwardSol q u, continuous_revForwardSol q u⟩
/-- Pointwise evaluation of `revForwardPath`. -/
@[simp] lemma revForwardPath_apply (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) (t : ℝ≥0) :
    revForwardPath q u t = revForwardSol q u t := rfl
/-- Initial value `revForwardPath q u 0 = q`. -/
lemma revForwardPath_zero (q : ProbabilityMeasure (Fin d))
    (u : ℝ → ProbabilityMeasure (Fin d)) : revForwardPath q u 0 = q := by
  classical
  by_cases hu : Measurable u
  · exact ext_probVec fun x ↦ by simp [probVec_revForwardSol q hu 0 x]
  · rw [revForwardPath_apply, revForwardSol]; exact dite_eq_right_of_eq_false (eq_false hu)

/-- `revForwardPath q u` solves the forward integral equation
`M̂(t) = q + ∫_0^t u(s) ds - ∫_0^t M̂(s) ds` for every measurable control `u`
(`eq:1153`, `eq:1208`). -/
theorem probVec_revForwardPath_eq_integral (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) (t : ℝ≥0) (x : Fin d) :
    probVec (revForwardPath q u t) x =
      probVec q x +
        (∫ s in (0 : ℝ)..(t : ℝ), probVec (u s) x) -
        ∫ s in (0 : ℝ)..(t : ℝ), probVec (revForwardPath q u s.toNNReal) x := by
  let g : ℝ → ℝ := fun r ↦ Real.exp r * probVec (u r) x
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ intervalIntegrable_exp_mul_probVec hu x a b
  have hM_eq : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      probVec (revForwardPath q u s.toNNReal) x =
        Real.exp (-s) * probVec q x + Real.exp (-s) * G s := fun s hs ↦ by
    have hs' : s ∈ Set.Icc (0 : ℝ) (t : ℝ) := by rwa [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
    rw [revForwardPath_apply, probVec_revForwardSol q hu s.toNNReal x, ← revForwardCoord,
      revForwardCoord_eq_factor, Real.coe_toNNReal s hs'.1, mul_add]
  have hfub : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * G s =
      (∫ r in (0 : ℝ)..(t : ℝ), probVec (u r) x) - Real.exp (-(t : ℝ)) * G (t : ℝ) := by
    let k : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then Real.exp (-p.1) * g p.2 else 0
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
    have : Fact (volume (Set.Ioc (0 : ℝ) (t : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
    have hk_int : Integrable k (μ.prod μ) := Integrable.of_bound
      (Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
        ((Real.continuous_exp.comp continuous_fst.neg).measurable.mul
          ((Real.continuous_exp.comp continuous_snd).measurable.mul
            ((measurable_probVec x).comp (hu.comp continuous_snd.measurable))))
        measurable_const).aestronglyMeasurable (Real.exp (t : ℝ)) (Eventually.of_forall fun p ↦ by
      dsimp only [k, g]; split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (probVec_nonneg _ _),
          ← mul_assoc, ← Real.exp_add]
        exact ((mul_le_of_le_one_right (Real.exp_pos _).le (probVec_le_one _ _)).trans
          (Real.exp_le_one_iff.mpr (by linarith))).trans (Real.one_le_exp t.2)
      · simp [(Real.exp_pos (t : ℝ)).le])
    have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
      (f := fun s r ↦ k (s, r)) hk_int
    have hlhs : (∫ s, ∫ r, k (s, r) ∂μ ∂μ) = ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * G s := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [G, μ, k]
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ r ∂volume, r ≠ s := by
        rw [ae_iff, show {r : ℝ | ¬ r ≠ s} = {s} by ext r; simp]; exact measure_singleton s
      filter_upwards [hae] with r hr_ne
      by_cases hr0 : 0 < r <;> by_cases hrs : r < s
      · simp [Set.mem_Ioc, hr0, hrs, hrs.le, hrs.le.trans hs.2]
      · have hnot : ¬ r ≤ s := fun hle ↦ hrs (lt_of_le_of_ne hle hr_ne)
        by_cases hrt : r ≤ (t : ℝ) <;> simp [Set.mem_Ioc, hr0, hrs, hnot, hrt]
      · simp [Set.mem_Ioc, hr0]
      · simp [Set.mem_Ioc, hr0]
    have hinner : ∀ r ∈ Set.Ioc (0 : ℝ) (t : ℝ),
        (∫ s, k (s, r) ∂μ) = probVec (u r) x - Real.exp (-(t : ℝ)) * g r := fun r hr ↦ by
      have heq_s : (∫ s, k (s, r) ∂μ) = ∫ s in r..(t : ℝ), Real.exp (-s) * g r := by
        rw [intervalIntegral.integral_of_le hr.2,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [k]
        by_cases hlt : r < s <;> by_cases hst : s ≤ (t : ℝ)
        · simp [Set.mem_Ioc, hr.1.trans hlt, hlt, hst]
        · simp [Set.mem_Ioc, hst]
        · by_cases hs0 : 0 < s <;> simp [Set.mem_Ioc, hs0, hlt, hst]
        · simp [Set.mem_Ioc, hst]
      have hneg : ∫ s in r..(t : ℝ), Real.exp (-s) = Real.exp (-r) - Real.exp (-(t : ℝ)) := by
        have hc := intervalIntegral.integral_comp_neg Real.exp (a := r) (b := (t : ℝ))
        rw [integral_exp] at hc; linarith
      rw [heq_s, intervalIntegral.integral_mul_const, hneg, sub_mul]
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hrhs : (∫ r, ∫ s, k (s, r) ∂μ ∂μ) =
        (∫ r in (0 : ℝ)..(t : ℝ), probVec (u r) x) - Real.exp (-(t : ℝ)) * G (t : ℝ) := by
      rw [show (∫ r, ∫ s, k (s, r) ∂μ ∂μ) =
            ∫ r in (0 : ℝ)..(t : ℝ), (probVec (u r) x - Real.exp (-(t : ℝ)) * g r) by
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
          exact setIntegral_congr_fun measurableSet_Ioc hinner,
        intervalIntegral.integral_sub (intervalIntegrable_probVec_control' hu x 0 t)
          ((hg_int 0 t).const_mul _), intervalIntegral.integral_const_mul]
    linarith
  have hint_q : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * probVec q x =
      (1 - Real.exp (-(t : ℝ))) * probVec q x := by
    have hneg : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) = 1 - Real.exp (-(t : ℝ)) := by
      have hc := intervalIntegral.integral_comp_neg Real.exp (a := (0 : ℝ)) (b := (t : ℝ))
      rw [integral_exp, neg_zero, Real.exp_zero] at hc; linarith
    rw [intervalIntegral.integral_mul_const, hneg]
  have hint_M : ∫ s in (0 : ℝ)..(t : ℝ), probVec (revForwardPath q u s.toNNReal) x =
      (1 - Real.exp (-(t : ℝ))) * probVec q x +
        ((∫ r in (0 : ℝ)..(t : ℝ), probVec (u r) x) - Real.exp (-(t : ℝ)) * G (t : ℝ)) := by
    rw [intervalIntegral.integral_congr hM_eq,
      intervalIntegral.integral_add
        (show IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * probVec q x) volume 0 t from
          ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 t)
        (show IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * G s) volume 0 t from
          ((Real.continuous_exp.comp continuous_neg).mul
            (intervalIntegral.continuous_primitive hg_int 0)).intervalIntegrable 0 t),
      hint_q, hfub]
  have hMt : probVec (revForwardPath q u t) x =
      Real.exp (-(t : ℝ)) * probVec q x + Real.exp (-(t : ℝ)) * G (t : ℝ) := by
    simpa only [Real.toNNReal_coe] using hM_eq (t : ℝ) Set.right_mem_uIcc
  linarith

/-- Perturbation bound via Grönwall's inequality: if `M₂` solves the forward integral equation on
`[0, T]` with initial value `q₂` and measurable control `u₂`, and the integrated control difference
is bounded in `ℓ¹` by `B`, then
`l1Dist (revForwardPath q₁ u₁ t.toNNReal) (M₂ t) ≤ (l1Dist q₁ q₂ + B) * exp T`. -/
theorem l1Dist_revForwardPath_le_of_integral_diff {q₁ q₂ : ProbabilityMeasure (Fin d)}
    {u₁ u₂ : ℝ → ProbabilityMeasure (Fin d)} {M₂ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) {T B : ℝ}
    (hM₂_cont : ContinuousOn M₂ (Set.Icc 0 T))
    (hM₂_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₂ t) x = probVec q₂ x +
        (∫ s in (0 : ℝ)..t, probVec (u₂ s) x) - ∫ s in (0 : ℝ)..t, probVec (M₂ s) x)
    (hB : ∀ t ∈ Set.Icc 0 T,
      (∑ x : Fin d, |∫ s in (0 : ℝ)..t, (probVec (u₁ s) x - probVec (u₂ s) x)|) ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l1Dist (revForwardPath q₁ u₁ t.toNNReal) (M₂ t) ≤ (l1Dist q₁ q₂ + B) * Real.exp T := by
  let f : ℝ → ℝ := fun r ↦ l1Dist (revForwardPath q₁ u₁ r.toNNReal) (M₂ r)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun x _ ↦
      (((continuous_probVec x).comp
        ((revForwardPath q₁ u₁).continuous.comp continuous_real_toNNReal)).continuousOn.sub
        ((continuous_probVec x).comp_continuousOn hM₂_cont)).abs
  have hgron : ∀ r ∈ Set.Icc 0 T, f r ≤ (l1Dist q₁ q₂ + B) + 1 * ∫ s in (0 : ℝ)..r, f s := by
    intro r hr
    let r' : ℝ≥0 := ⟨r, hr.1⟩
    have hM₁_int (x : Fin d) := intervalIntegrable_probVec_path' (revForwardPath q₁ u₁) x 0 r
    have hM₂_int (x : Fin d) : IntervalIntegrable (fun s : ℝ ↦ probVec (M₂ s) x) volume 0 r :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hr.1]
        exact (continuous_probVec x).comp_continuousOn
          (hM₂_cont.mono (Set.Icc_subset_Icc_right hr.2)))
    have hcoord (x : Fin d) :
        probVec (revForwardPath q₁ u₁ r.toNNReal) x - probVec (M₂ r) x =
          (probVec q₁ x - probVec q₂ x) +
            (∫ s in (0 : ℝ)..r, (probVec (u₁ s) x - probVec (u₂ s) x)) -
            ∫ s in (0 : ℝ)..r,
              (probVec (revForwardPath q₁ u₁ s.toNNReal) x - probVec (M₂ s) x) := by
      have eq₁ : probVec (revForwardPath q₁ u₁ r') x = probVec q₁ x +
          (∫ s in (0 : ℝ)..r, probVec (u₁ s) x) -
          ∫ s in (0 : ℝ)..r, probVec (revForwardPath q₁ u₁ s.toNNReal) x :=
        probVec_revForwardPath_eq_integral q₁ hu₁ r' x
      have hr' : r.toNNReal = r' := Real.toNNReal_of_nonneg hr.1
      rw [hr', intervalIntegral.integral_sub (intervalIntegrable_probVec_control' hu₁ x 0 r)
          (intervalIntegrable_probVec_control' hu₂ x 0 r),
        intervalIntegral.integral_sub (hM₁_int x) (hM₂_int x), eq₁, hM₂_eq r hr x]
      ring
    calc
      f r ≤ l1Dist q₁ q₂ +
            (∑ x : Fin d, |∫ s in (0 : ℝ)..r, (probVec (u₁ s) x - probVec (u₂ s) x)|) +
            ∫ s in (0 : ℝ)..r, f s := by
            have hsum_f : ∫ s in (0 : ℝ)..r, f s =
                ∑ x : Fin d, ∫ s in (0 : ℝ)..r,
                  |probVec (revForwardPath q₁ u₁ s.toNNReal) x - probVec (M₂ s) x| :=
              intervalIntegral.integral_finsetSum fun x _ ↦ ((hM₁_int x).sub (hM₂_int x)).abs
            rw [hsum_f, l1Dist_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun x _ ↦ by
              rw [hcoord x]
              exact (abs_sub _ _).trans
                (add_le_add (abs_add_le _ _) (intervalIntegral.abs_integral_le_integral_abs hr.1))
      _ ≤ (l1Dist q₁ q₂ + B) + 1 * ∫ s in (0 : ℝ)..r, f s := by linarith [hB r hr]
  have hle := PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
    hf_cont zero_le_one hgron t ht
  have hB0 := hB 0 ⟨le_rfl, ht.1.trans ht.2⟩
  simp only [intervalIntegral.integral_same, abs_zero, Finset.sum_const_zero] at hB0
  rw [one_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2)
    (by linarith [l1Dist_nonneg q₁ q₂]))

/-- On `[0, T]`, the time reversal `revPath M T t` coincides with the closed-form forward
trajectory `revForwardPath (M T.toNNReal) (revControl η T) t.toNNReal`. -/
theorem revForwardPath_eq_revPath {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h : SolvesControlEq m η M) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    revForwardPath (M T.toNNReal) (revControl η T) t.toNNReal = revPath M T t := by
  have hle := l1Dist_revForwardPath_le_of_integral_diff
    (q₁ := M T.toNNReal) (q₂ := M T.toNNReal) (u₁ := revControl η T) (u₂ := revControl η T)
    (M₂ := revPath M T) (measurable_revControl h.1 T) (measurable_revControl h.1 T) (B := 0)
    (continuous_revPath M T).continuousOn (fun _ hr x ↦ revPath_eq_integral h hr x)
    (fun _ _ ↦ by simp) ht
  simp only [l1Dist_self, add_zero, zero_mul] at hle
  exact l1Dist_eq_zero_iff.mp (le_antisymm hle (l1Dist_nonneg _ _))

end ForwardTrajectory

/-! ### 4. Step 2: Mollification of the Control -/

section Step2Mollification

variable {d : ℕ}

/-- Extension `u_ext(r) = u(min r T)` freezing `u` at `u(T)` for `r ≥ T` (`ldppath.tex` l. 713). -/
noncomputable def extControl (u : ℝ → ProbabilityMeasure (Fin d)) (T r : ℝ) :
    ProbabilityMeasure (Fin d) := u (min r T)
/-- Unfolding formula for `extControl`. -/
lemma extControl_def (u : ℝ → ProbabilityMeasure (Fin d)) (T r : ℝ) :
    extControl u T r = u (min r T) := rfl
/-- `extControl` preserves Giry measurability. -/
lemma measurable_extControl {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) (T : ℝ) :
    Measurable (extControl u T) := hu.comp (measurable_id.min measurable_const)
/-- On `(-∞, T]`, `extControl u T` agrees with `u`. -/
lemma extControl_of_le (u : ℝ → ProbabilityMeasure (Fin d)) {T r : ℝ} (hr : r ≤ T) :
    extControl u T r = u r := by rw [extControl_def, min_eq_left hr]
/-- Coordinate formula for the moving average `κ⁻¹ ∫_s^{s+κ} u_ext(r)(x) dr`. -/
noncomputable def mollifyCoord (u : ℝ → ProbabilityMeasure (Fin d)) (T κ s : ℝ) (x : Fin d) : ℝ :=
  κ⁻¹ * ∫ r in s..(s + κ), probVec (extControl u T r) x
/-- For `0 < κ` and measurable `u`, `mollifyCoord` defines a probability distribution on `Fin d`. -/
lemma isProbDist_mollifyCoord {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) (s : ℝ) : IsProbDist (mollifyCoord u T κ s) := by
  have hext := measurable_extControl hu T
  refine isProbDist_iff.mpr ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hκ.le)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ probVec_nonneg _ x), ?_⟩
  simp only [mollifyCoord, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum
    (fun x _ ↦ intervalIntegrable_probVec_control' hext x s (s + κ)),
    show (fun r : ℝ ↦ ∑ x : Fin d, probVec (extControl u T r) x) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ sum_probVec_eq_one _,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left,
    inv_mul_cancel₀ hκ.ne']
/-- Moving-average mollification `η̂^κ(s) = κ⁻¹ ∫_s^{s+κ} u_ext(r) dr` (`ldppath.tex` eq. (710)),
falling back to `extControl u T s` if `¬ (Measurable u ∧ 0 < κ)`. -/
noncomputable def mollifyControl (u : ℝ → ProbabilityMeasure (Fin d)) (T κ s : ℝ) :
    ProbabilityMeasure (Fin d) := by
  classical
  exact if h : Measurable u ∧ 0 < κ then ofProbDist (isProbDist_mollifyCoord h.1 T h.2 s)
    else extControl u T s
/-- Coordinate formula for `mollifyControl`. -/
lemma probVec_mollifyControl {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (x : Fin d) :
    probVec (mollifyControl u T κ s) x =
      κ⁻¹ * ∫ r in s..(s + κ), probVec (extControl u T r) x := by
  classical
  rw [show mollifyControl u T κ s = ofProbDist (isProbDist_mollifyCoord hu T hκ s) by
    rw [mollifyControl]; exact dite_eq_left_of_eq_true (eq_true ⟨hu, hκ⟩),
    probVec_ofProbDist, mollifyCoord]
/-- `mollifyControl u T κ` is `(2 / κ)`-Lipschitz in `l1Dist` across all `s₁, s₂ : ℝ` (`eq:220`). -/
theorem l1Dist_mollifyControl_le {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) (s₁ s₂ : ℝ) :
    l1Dist (mollifyControl u T κ s₁) (mollifyControl u T κ s₂) ≤ (2 * κ⁻¹) * |s₁ - s₂| := by
  have hext := measurable_extControl hu T
  have hbound_int (c₁ c₂ : ℝ) (hc : c₁ ≤ c₂) :
      ∑ x : Fin d, |∫ r in c₁..c₂, probVec (extControl u T r) x| = c₂ - c₁ := by
    rw [Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg
        (intervalIntegral.integral_nonneg hc fun _ _ ↦ probVec_nonneg _ x),
      ← intervalIntegral.integral_finsetSum
        (fun x _ ↦ intervalIntegrable_probVec_control' hext x c₁ c₂),
      show (fun r : ℝ ↦ ∑ x : Fin d, probVec (extControl u T r) x) = fun _ ↦ (1 : ℝ) from
        funext fun _ ↦ sum_probVec_eq_one _, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hle_case (a b : ℝ) (hab : a ≤ b) :
      l1Dist (mollifyControl u T κ b) (mollifyControl u T κ a) ≤ (2 * κ⁻¹) * (b - a) := by
    have hcoord (x : Fin d) :
        probVec (mollifyControl u T κ b) x - probVec (mollifyControl u T κ a) x =
          κ⁻¹ * ((∫ r in (a + κ)..(b + κ), probVec (extControl u T r) x) -
            ∫ r in a..b, probVec (extControl u T r) x) := by
      rw [probVec_mollifyControl hu T hκ b x, probVec_mollifyControl hu T hκ a x, ← mul_sub]
      congr 1
      have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_probVec_control' hext x a b)
        (intervalIntegrable_probVec_control' hext x b (b + κ))
      have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_probVec_control' hext x a (a + κ))
        (intervalIntegrable_probVec_control' hext x (a + κ) (b + κ))
      linarith
    calc
      l1Dist (mollifyControl u T κ b) (mollifyControl u T κ a)
          ≤ ∑ x : Fin d, κ⁻¹ * (|∫ r in (a + κ)..(b + κ), probVec (extControl u T r) x| +
              |∫ r in a..b, probVec (extControl u T r) x|) :=
            Finset.sum_le_sum fun x _ ↦ by
              rw [hcoord x, abs_mul, abs_of_nonneg (inv_nonneg.mpr hκ.le)]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hκ.le)
      _ = κ⁻¹ * (((b + κ) - (a + κ)) + (b - a)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib,
              hbound_int (a + κ) (b + κ) (by linarith), hbound_int a b hab]
      _ = (2 * κ⁻¹) * (b - a) := by ring
  rcases le_total s₂ s₁ with hle | hle
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hle_case s₂ s₁ hle
  · rw [l1Dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hle_case s₁ s₂ hle
/-- Continuity of `s ↦ mollifyControl u T κ s`. -/
lemma continuous_mollifyControl {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) : Continuous (mollifyControl u T κ) := by
  rw [continuous_iff_continuousAt]; intro s₀; rw [ContinuousAt, tendsto_iff_l1Dist]
  refine squeeze_zero (fun _ ↦ l1Dist_nonneg _ _)
    (fun s ↦ l1Dist_mollifyControl_le hu T hκ s s₀) ?_
  have hc : Continuous (fun s : ℝ ↦ |s - s₀|) := (continuous_id.sub continuous_const).abs
  simpa only [sub_self, abs_zero, mul_zero] using
    (tendsto_const_nhds (x := 2 * κ⁻¹)).mul (hc.tendsto s₀)
/-- Measurability of `s ↦ mollifyControl u T κ s`. -/
lemma measurable_mollifyControl {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) : Measurable (mollifyControl u T κ) :=
  continuous_to_measurable (continuous_mollifyControl hu T hκ)

/-- Uniform coordinate lower bound preservation under `mollifyControl` (`eq:219`). -/
lemma le_probVec_mollifyControl {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    {T κ δ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
    (hδ : ∀ r ∈ Set.Icc 0 T, ∀ x : Fin d, δ ≤ probVec (u r) x)
    {s : ℝ} (hs : 0 ≤ s) (x : Fin d) : δ ≤ probVec (mollifyControl u T κ s) x := by
  rw [probVec_mollifyControl hu T hκ s x]
  have hint_le := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (intervalIntegrable_probVec_control' (measurable_extControl hu T) x s (s + κ))
    fun r hr ↦ hδ (min r T) ⟨le_min (hs.trans hr.1) hT, min_le_right r T⟩ x
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint_le
  exact (show δ = κ⁻¹ * (κ * δ) by field_simp [hκ.ne']).trans_le
    (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hκ.le))

/-- Trajectory proximity under mollification (`eq:mkappam1diffbound`):
`l1Dist (M̂^κ(t)) (M̂(t)) ≤ 3 * κ * exp T`. -/
theorem l1Dist_revForwardPath_mollifyControl_le (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) {T κ : ℝ} (hκ : 0 < κ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l1Dist (revForwardPath q (mollifyControl u T κ) t.toNNReal)
        (revForwardPath q u t.toNNReal) ≤
      3 * κ * Real.exp T := by
  have hext := measurable_extControl hu T
  have hmoll := measurable_mollifyControl hu T hκ
  have hsum_double (a : ℝ) :
      ∑ x : Fin d, |∫ v in (0 : ℝ)..κ, ∫ r in a..(a + v), probVec (extControl u T r) x| ≤
        κ ^ 2 := by
    have hci (x : Fin d) :
        Continuous (fun v : ℝ ↦ ∫ r in a..(a + v), probVec (extControl u T r) x) :=
      (intervalIntegral.continuous_primitive
        (fun c₁ c₂ ↦ intervalIntegrable_probVec_control' hext x c₁ c₂) a).comp
        (continuous_const.add continuous_id)
    calc
      ∑ x : Fin d, |∫ v in (0 : ℝ)..κ, ∫ r in a..(a + v), probVec (extControl u T r) x|
          = ∫ v in (0 : ℝ)..κ, ∑ x : Fin d, ∫ r in a..(a + v), probVec (extControl u T r) x := by
            rw [Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg
              (intervalIntegral.integral_nonneg hκ.le fun v hv ↦
                intervalIntegral.integral_nonneg (by linarith [hv.1]) fun _ _ ↦ probVec_nonneg _ x),
              ← intervalIntegral.integral_finsetSum fun x _ ↦ (hci x).intervalIntegrable 0 κ]
      _ = ∫ v in (0 : ℝ)..κ, v := intervalIntegral.integral_congr fun v _ ↦ by
            rw [← intervalIntegral.integral_finsetSum
                (fun x _ ↦ intervalIntegrable_probVec_control' hext x a (a + v)),
              show (fun r : ℝ ↦ ∑ x : Fin d, probVec (extControl u T r) x) = fun _ ↦ (1 : ℝ) from
                funext fun _ ↦ sum_probVec_eq_one _,
              intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left]
      _ ≤ κ ^ 2 := by
            have hle := intervalIntegral.integral_mono_on hκ.le
              (continuous_id.intervalIntegrable (μ := volume) 0 κ)
              intervalIntegrable_const fun v (hv : v ∈ Set.Icc 0 κ) ↦ hv.2
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← sq] at hle
            exact hle
  have hR : ∀ a ∈ Set.Icc 0 T,
      (∑ x : Fin d, |∫ s in (0 : ℝ)..a,
        (probVec (mollifyControl u T κ s) x - probVec (u s) x)|) ≤ 3 * κ := fun a ha ↦ by
    have hcoord (x : Fin d) :
        (∫ s in (0 : ℝ)..a, probVec (mollifyControl u T κ s) x) -
          (∫ s in (0 : ℝ)..a, probVec (u s) x) =
        κ⁻¹ * ((∫ v in (0 : ℝ)..κ, ∫ r in a..(a + v), probVec (extControl u T r) x) -
          ∫ v in (0 : ℝ)..κ, ∫ r in (0 : ℝ)..(0 + v), probVec (extControl u T r) x) := by
      let F : ℝ → ℝ := fun z ↦ ∫ r in (0 : ℝ)..z, probVec (extControl u T r) x
      have hFc : Continuous F := intervalIntegral.continuous_primitive
        (fun c₁ c₂ ↦ intervalIntegrable_probVec_control' hext x c₁ c₂) 0
      have hm_eq : (fun s ↦ probVec (mollifyControl u T κ s) x) = fun s ↦ κ⁻¹ * (F (s + κ) - F s) :=
        funext fun s ↦ by
          rw [probVec_mollifyControl hu T hκ s x]; congr 1
          have := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_probVec_control' hext x 0 s)
            (intervalIntegrable_probVec_control' hext x s (s + κ))
          dsimp only [F]; linarith
      have hf1 : IntervalIntegrable (fun s ↦ F (s + κ)) volume 0 a :=
        (hFc.comp (continuous_id.add continuous_const)).intervalIntegrable 0 a
      have hg1 : IntervalIntegrable (fun v ↦ F (a + v)) volume 0 κ :=
        (hFc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 κ
      have hcomp1 : ∫ s in (0 : ℝ)..a, F (s + κ) = ∫ z in κ..(a + κ), F z := by
        simpa only [zero_add] using intervalIntegral.integral_comp_add_right F κ (a := 0) (b := a)
      have hcomp2 : ∫ v in (0 : ℝ)..κ, F (a + v) = ∫ z in a..(a + κ), F z := by
        simpa only [add_zero] using intervalIntegral.integral_comp_add_left F a (a := 0) (b := κ)
      have hcomp0 : ∫ v in (0 : ℝ)..κ, F (0 + v) = ∫ v in (0 : ℝ)..κ, F v := by simp
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable (μ := volume) 0 κ) (hFc.intervalIntegrable (μ := volume) κ (a + κ))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable (μ := volume) 0 a) (hFc.intervalIntegrable (μ := volume) a (a + κ))
      have hu_eq : ∫ s in (0 : ℝ)..a, probVec (u s) x = κ⁻¹ * ∫ _v in (0 : ℝ)..κ, F a := by
        have h1 : ∫ s in (0 : ℝ)..a, probVec (u s) x = F a := intervalIntegral.integral_congr
          fun s hs ↦ by
            rw [Set.uIcc_of_le ha.1] at hs
            exact (congrArg (fun m ↦ probVec m x) (extControl_of_le u (hs.2.trans ha.2))).symm
        rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
          inv_mul_cancel₀ hκ.ne', one_mul]
      have hsub_Fa : (∫ v in (0 : ℝ)..κ, F (a + v)) - (∫ _v in (0 : ℝ)..κ, F a) =
          ∫ v in (0 : ℝ)..κ, ∫ r in a..(a + v), probVec (extControl u T r) x := by
        rw [← intervalIntegral.integral_sub hg1 intervalIntegrable_const]
        exact intervalIntegral.integral_congr fun v _ ↦ by
          have := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_probVec_control' hext x 0 a)
            (intervalIntegrable_probVec_control' hext x a (a + v))
          dsimp only [F]; linarith
      rw [hm_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hf1 (hFc.intervalIntegrable 0 a), hu_eq, ← mul_sub]
      congr 1
      have hF0 : (∫ v in (0 : ℝ)..κ, F (0 + v)) =
          ∫ v in (0 : ℝ)..κ, ∫ r in (0 : ℝ)..(0 + v), probVec (extControl u T r) x := rfl
      linarith
    calc
      ∑ x : Fin d, |∫ s in (0 : ℝ)..a, (probVec (mollifyControl u T κ s) x - probVec (u s) x)|
          ≤ κ⁻¹ * ((∑ x : Fin d,
                |∫ v in (0 : ℝ)..κ, ∫ r in a..(a + v), probVec (extControl u T r) x|) +
              ∑ x : Fin d,
                |∫ v in (0 : ℝ)..κ, ∫ r in (0 : ℝ)..(0 + v), probVec (extControl u T r) x|) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_le_sum fun x _ ↦ by
              rw [intervalIntegral.integral_sub (intervalIntegrable_probVec_control' hmoll x 0 a)
                (intervalIntegrable_probVec_control' hu x 0 a), hcoord x, abs_mul,
                abs_of_nonneg (inv_nonneg.mpr hκ.le)]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hκ.le)
      _ ≤ κ⁻¹ * (κ ^ 2 + κ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (hsum_double a) (hsum_double 0))
              (inv_nonneg.mpr hκ.le)
      _ = 2 * κ := by field_simp [hκ.ne']; ring
      _ ≤ 3 * κ := by linarith
  have hle := l1Dist_revForwardPath_le_of_integral_diff (q₁ := q) (q₂ := q)
    (u₁ := mollifyControl u T κ) (u₂ := u)
    (M₂ := fun r ↦ revForwardPath q u r.toNNReal) hmoll hu (B := 3 * κ)
    ((revForwardPath q u).continuous.comp continuous_real_toNNReal).continuousOn
    (fun r hr x ↦ by
      let r' : ℝ≥0 := ⟨r, hr.1⟩
      rw [Real.toNNReal_of_nonneg hr.1]; exact probVec_revForwardPath_eq_integral q hu r' x)
    hR ht
  simpa only [l1Dist_self, zero_add] using hle

/-- Componentwise integral Jensen inequality for `relEnt` under `mollifyControl`:
`relEnt (mollifyControl u T κ s) (K m) ≤ κ⁻¹ * ∫_{s}^{s+κ} relEnt (extControl u T r) (K m) dr`. -/
lemma relEnt_mollifyControl_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u)
    (T : ℝ) {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (m : ProbabilityMeasure (Fin d)) :
    relEnt (mollifyControl u T κ s) (kernelMap A hA m) ≤
      κ⁻¹ * ∫ r in s..(s + κ), relEnt (extControl u T r) (kernelMap A hA m) := by
  have hext := measurable_extControl hu T
  let μ : Measure ℝ := volume.restrict (Set.Ioc s (s + κ))
  have hμ_real : μ.real Set.univ = κ := by
    change (volume.restrict (Set.Ioc s (s + κ))).real Set.univ = κ
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hκ.le]
  have : Fact (volume (Set.Ioc s (s + κ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  have : NeZero μ := ⟨fun h0 ↦ by
    have h1 := hμ_real; rw [h0] at h1; simp [Measure.real] at h1; linarith⟩
  let g : ℝ → ℝ := fun p ↦ p * Real.log p
  have hcoord_jensen (x : Fin d) :
      probVec (mollifyControl u T κ s) x *
          Real.log (probVec (mollifyControl u T κ s) x / probVec (kernelMap A hA m) x) ≤
        κ⁻¹ * ∫ r in s..(s + κ), probVec (extControl u T r) x *
          Real.log (probVec (extControl u T r) x / probVec (kernelMap A hA m) x) := by
    let f : ℝ → ℝ := fun r ↦ probVec (extControl u T r) x
    have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegrable_probVec_control' hext x s (s + κ))
    have hgf_int : Integrable (g ∘ f) μ := Integrable.of_bound
      (Real.continuous_mul_log.measurable.comp
        ((measurable_probVec x).comp hext)).aestronglyMeasurable 1 (Eventually.of_forall fun r ↦ by
          rw [Function.comp_apply, Real.norm_eq_abs]
          exact mul_log_abs_le_one (probVec_nonneg _ x) (probVec_le_one _ x))
    have hjensen := Real.convexOn_mul_log.map_average_le Real.continuous_mul_log.continuousOn
      isClosed_Ici (Eventually.of_forall fun r ↦ probVec_nonneg (extControl u T r) x)
      hf_int hgf_int
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq, hμ_real, smul_eq_mul, smul_eq_mul,
      show κ⁻¹ * ∫ r, probVec (extControl u T r) x ∂μ = probVec (mollifyControl u T κ s) x by
        rw [probVec_mollifyControl hu T hκ s x, intervalIntegral.integral_of_le (by linarith)]]
      at hjensen
    have hsplit (p : ℝ) (hp : 0 ≤ p) : p * Real.log (p / probVec (kernelMap A hA m) x) =
        g p - p * Real.log (probVec (kernelMap A hA m) x) := by
      rcases hp.eq_or_lt with rfl | hpos
      · simp [g]
      · rw [Real.log_div hpos.ne' (probVec_kernelMap_pos A hA m x).ne']; dsimp only [g]; ring
    have hrhs_eq : ∫ r in s..(s + κ), f r * Real.log (f r / probVec (kernelMap A hA m) x) =
        (∫ r, (g ∘ f) r ∂μ) -
          (∫ r in s..(s + κ), f r) * Real.log (probVec (kernelMap A hA m) x) := by
      have hgf_ii : IntervalIntegrable (fun r ↦ g (f r)) volume s (s + κ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hgf_int
      have hf_ii : IntervalIntegrable (fun r ↦ f r * Real.log (probVec (kernelMap A hA m) x))
          volume s (s + κ) :=
        (intervalIntegrable_probVec_control' hext x s (s + κ)).mul_const _
      rw [intervalIntegral.integral_congr fun r _ ↦ hsplit (f r) (probVec_nonneg _ x),
        intervalIntegral.integral_sub hgf_ii hf_ii,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by linarith)]; rfl
    rw [hsplit _ (probVec_nonneg _ x), hrhs_eq, mul_sub, ← mul_assoc,
      (probVec_mollifyControl hu T hκ s x).symm]
    exact sub_le_sub_right hjensen _
  rw [relEnt_eq_sum (probVec_kernelMap_pos A hA m)]
  refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hcoord_jensen x).trans_eq ?_
  rw [← Finset.mul_sum]; congr 1
  have hint_coord (x : Fin d) :
      IntervalIntegrable (fun r ↦ probVec (extControl u T r) x *
        Real.log (probVec (extControl u T r) x / probVec (kernelMap A hA m) x))
        volume s (s + κ) := by
    have h1 := (measurable_probVec x).comp hext
    have hm : Measurable (fun r ↦ probVec (extControl u T r) x *
        Real.log (probVec (extControl u T r) x / probVec (kernelMap A hA m) x)) :=
      h1.mul (Real.measurable_log.comp (h1.div measurable_const))
    refine intervalIntegrable_of_bound hm (C := 1 + |Real.log (posLowerBound A)|) fun r _ ↦ ?_
    rcases (probVec_nonneg (extControl u T r) x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_div, Real.log_zero, mul_zero, abs_zero]; positivity
    · rw [Real.log_div hpos.ne' (probVec_kernelMap_pos A hA m x).ne', mul_sub]
      have hlog_le := Real.log_nonpos (probVec_nonneg _ _) (probVec_le_one (kernelMap A hA m) x)
      have hlog_ge := Real.log_le_log hA.posLowerBound_pos
        (posLowerBound_le_probVec_kernelMap A hA m x)
      have hb2 : |probVec (extControl u T r) x * Real.log (probVec (kernelMap A hA m) x)| ≤
          |Real.log (posLowerBound A)| := by
        rw [abs_mul, abs_of_nonneg hpos.le, abs_of_nonpos hlog_le,
          abs_of_nonpos (hlog_ge.trans hlog_le)]
        exact (mul_le_mul (probVec_le_one _ x) (by linarith) (by linarith) zero_le_one).trans_eq
          (one_mul _)
      exact (abs_sub _ _).trans (add_le_add (mul_log_abs_le_one hpos.le (probVec_le_one _ x)) hb2)
  rw [← intervalIntegral.integral_finsetSum (fun x _ ↦ hint_coord x)]
  exact intervalIntegral.integral_congr fun _ _ ↦
    (relEnt_eq_sum (probVec_kernelMap_pos A hA m)).symm

/-- Discounted relative-entropy cost bound for the mollified trajectory (`eq:relentmkappam1011`). -/
theorem revCost_mollifyControl_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h : SolvesControlEq m η M) {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) :
    let u₁ := revControl η T
    let M₁ := revPath M T
    let q := M T.toNNReal
    revCost A hA T (mollifyControl u₁ T κ)
        (fun s ↦ revForwardPath q (mollifyControl u₁ T κ) s.toNNReal) ≤
      revCost A hA T u₁ M₁ +
        κ * Real.exp κ * |Real.log (posLowerBound A)| +
        (posLowerBound A)⁻¹ * (3 * κ * Real.exp T + 2 * κ) := by
  intro u₁ M₁ q
  have hu₁ := measurable_revControl h.1 T
  have hmoll := measurable_mollifyControl hu₁ T hκ
  let M₁κ : ℝ → ProbabilityMeasure (Fin d) :=
    fun s ↦ revForwardPath q (mollifyControl u₁ T κ) s.toNNReal
  have hM₁κ_meas : Measurable M₁κ := continuous_to_measurable
    ((revForwardPath q (mollifyControl u₁ T κ)).continuous.comp continuous_real_toNNReal)
  have hM₁_meas : Measurable M₁ := continuous_to_measurable (continuous_revPath M T)
  let E : ℝ := (posLowerBound A)⁻¹ * (3 * κ * Real.exp T + 2 * κ)
  let Rext : ℝ → ℝ := fun r ↦ relEnt (extControl u₁ T r) (kernelMap A hA (M₁ (min r T)))
  have hRext_meas : Measurable Rext :=
    measurable_relEnt_kernelMap hA (measurable_extControl hu₁ T)
      (hM₁_meas.comp (measurable_id.min measurable_const))
  have hRext_le (r : ℝ) : Rext r ≤ |Real.log (posLowerBound A)| :=
    (relEnt_le_neg_log_of_pos A hA _ _).trans (neg_le_abs _)
  have hRext_int (a b : ℝ) : IntervalIntegrable Rext volume a b :=
    intervalIntegrable_of_bound hRext_meas (C := |Real.log (posLowerBound A)|) fun r _ ↦ by
      rw [abs_of_nonneg (relEnt_nonneg _ _)]; exact hRext_le r
  have hpt : ∀ s ∈ Set.Icc 0 T,
      relEnt (mollifyControl u₁ T κ s) (kernelMap A hA (M₁κ s)) ≤
        κ⁻¹ * (∫ r in s..(s + κ), Rext r) + E := by
    intro s hs
    have hstep_r : ∀ r ∈ Set.Icc s (s + κ),
        relEnt (extControl u₁ T r) (kernelMap A hA (M₁κ s)) ≤ Rext r + E := fun r hr ↦ by
      have hmin_mem : min r T ∈ Set.Icc 0 T := ⟨le_min (hs.1.trans hr.1) hT, min_le_right r T⟩
      have hmin_diff : |min r T - s| ≤ κ := abs_le.mpr
        ⟨by have := le_min hr.1 hs.2; linarith, by have := min_le_left r T; linarith [hr.2]⟩
      have hd1 : l1Dist (M₁κ s) (M₁ s) ≤ 3 * κ * Real.exp T := by
        change l1Dist (M₁κ s) (revPath M T s) ≤ _
        rw [← revForwardPath_eq_revPath h hs]
        exact l1Dist_revForwardPath_mollifyControl_le q hu₁ hκ hs
      have hd2 : l1Dist (M₁ s) (M₁ (min r T)) ≤ 2 * κ := by
        rw [l1Dist_comm]
        exact (l1Dist_revPath_le h hmin_mem hs).trans
          (mul_le_mul_of_nonneg_left hmin_diff zero_le_two)
      have hdiff := (le_abs_self _).trans
        ((relEnt_sub_relEnt_right_le A hA (extControl u₁ T r) (M₁κ s) (M₁ (min r T))).trans
          (mul_le_mul_of_nonneg_left
            ((l1Dist_triangle (M₁κ s) (M₁ s) (M₁ (min r T))).trans (add_le_add hd1 hd2))
            (inv_nonneg.mpr hA.posLowerBound_pos.le)))
      linarith
    have hint_lhs : IntervalIntegrable
        (fun r ↦ relEnt (extControl u₁ T r) (kernelMap A hA (M₁κ s))) volume s (s + κ) := by
      have hm := measurable_relEnt_kernelMap hA (measurable_extControl hu₁ T)
        (measurable_const (a := M₁κ s))
      refine intervalIntegrable_of_bound hm (C := |Real.log (posLowerBound A)|) fun r _ ↦ ?_
      rw [abs_of_nonneg (relEnt_nonneg _ _)]
      exact (relEnt_le_neg_log_of_pos A hA _ _).trans (neg_le_abs _)
    have hint_mono := intervalIntegral.integral_mono_on (by linarith) hint_lhs
      ((hRext_int s (s + κ)).add intervalIntegrable_const) hstep_r
    rw [intervalIntegral.integral_add (hRext_int s (s + κ)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint_mono
    calc
      relEnt (mollifyControl u₁ T κ s) (kernelMap A hA (M₁κ s))
          ≤ κ⁻¹ * ((∫ r in s..(s + κ), Rext r) + κ * E) :=
            (relEnt_mollifyControl_le A hA hu₁ T hκ s (M₁κ s)).trans
              (mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hκ.le))
      _ = κ⁻¹ * (∫ r in s..(s + κ), Rext r) + E := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  have heq1010 : ∫ s in (0 : ℝ)..T, Real.exp s * (κ⁻¹ * ∫ r in s..(s + κ), Rext r) ≤
      (∫ r in (0 : ℝ)..T, Real.exp r * Rext r) +
        κ * Real.exp (T + κ) * |Real.log (posLowerBound A)| := by
    let μT := volume.restrict (Set.Ioc (0 : ℝ) T); let μκ := volume.restrict (Set.Ioc (0 : ℝ) κ)
    have : Fact (volume (Set.Ioc (0 : ℝ) T) < ∞) := ⟨measure_Ioc_lt_top⟩
    have : Fact (volume (Set.Ioc (0 : ℝ) κ) < ∞) := ⟨measure_Ioc_lt_top⟩
    let k : ℝ × ℝ → ℝ := fun p ↦ Real.exp (min p.1 T) * Rext (p.1 + p.2)
    have hk_int : Integrable k (μT.prod μκ) := Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_fst.min continuous_const)).measurable.mul
        (hRext_meas.comp (continuous_fst.add continuous_snd).measurable)).aestronglyMeasurable
      (Real.exp T * |Real.log (posLowerBound A)|) (Eventually.of_forall fun p ↦ by
        dsimp only [k]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (relEnt_nonneg _ _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (min_le_right _ _)) (hRext_le _)
          (relEnt_nonneg _ _) (Real.exp_pos _).le)
    have hlhs_eq : ∫ s in (0 : ℝ)..T, Real.exp s * (κ⁻¹ * ∫ r in s..(s + κ), Rext r) =
        κ⁻¹ * ∫ v, ∫ s, k (s, v) ∂μT ∂μκ := by
      rw [intervalIntegral.integral_of_le hT,
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ show
            Real.exp s * (κ⁻¹ * ∫ r in s..(s + κ), Rext r) = κ⁻¹ * ∫ v, k (s, v) ∂μκ by
          have hshift : ∫ v in (0 : ℝ)..κ, Rext (s + v) = ∫ r in s..(s + κ), Rext r := by
            simpa only [add_zero] using
              intervalIntegral.integral_comp_add_left Rext s (a := (0 : ℝ)) (b := κ)
          rw [← hshift, mul_left_comm (Real.exp s), ← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le hκ.le]
          dsimp only [μκ, k]; simp only [min_eq_left hs.2]]
      change (∫ s, κ⁻¹ * (∫ v, k (s, v) ∂μκ) ∂μT) = κ⁻¹ * ∫ v, ∫ s, k (s, v) ∂μT ∂μκ
      rw [integral_const_mul, MeasureTheory.integral_integral_swap (μ := μT) (ν := μκ)
        (f := fun s v ↦ k (s, v)) hk_int]
    have hexp_Rext_int (a b : ℝ) : IntervalIntegrable (fun r ↦ Real.exp r * Rext r) volume a b := by
      have hm : Measurable (fun r ↦ Real.exp r * Rext r) :=
        Real.continuous_exp.measurable.mul hRext_meas
      refine intervalIntegrable_of_bound hm
        (C := Real.exp (max a b) * |Real.log (posLowerBound A)|) fun r hr ↦ ?_
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (relEnt_nonneg _ _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hr.2) (hRext_le r) (relEnt_nonneg _ _)
        (Real.exp_pos _).le
    let B : ℝ := (∫ r in (0 : ℝ)..T, Real.exp r * Rext r) +
      κ * Real.exp (T + κ) * |Real.log (posLowerBound A)|
    have hinner_v : ∀ v ∈ Set.Ioc (0 : ℝ) κ, (∫ s, k (s, v) ∂μT) ≤ B := fun v hv ↦ by
      have hshift_s : (∫ s, k (s, v) ∂μT) =
          Real.exp (-v) * ∫ r in v..(T + v), Real.exp r * Rext r := by
        change (∫ s in Set.Ioc (0 : ℝ) T, k (s, v)) = _
        rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ show
              k (s, v) = Real.exp (-v) * (Real.exp (s + v) * Rext (s + v)) by
            dsimp only [k]
            rw [min_eq_left hs.2, ← mul_assoc, ← Real.exp_add, show -v + (s + v) = s by ring],
          ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul]
        congr 1; simpa only [zero_add] using
          intervalIntegral.integral_comp_add_right (fun r ↦ Real.exp r * Rext r) v (a := 0) (b := T)
      have := intervalIntegral.integral_add_adjacent_intervals
        (hexp_Rext_int 0 v) (hexp_Rext_int v (T + v))
      have := intervalIntegral.integral_add_adjacent_intervals
        (hexp_Rext_int 0 T) (hexp_Rext_int T (T + v))
      have := intervalIntegral.integral_add_adjacent_intervals
        (hexp_Rext_int T (T + v)) (hexp_Rext_int (T + v) (T + κ))
      have : 0 ≤ ∫ r in (0 : ℝ)..v, Real.exp r * Rext r :=
        intervalIntegral.integral_nonneg hv.1.le fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)
      have : 0 ≤ ∫ r in (T + v)..(T + κ), Real.exp r * Rext r :=
        intervalIntegral.integral_nonneg (by linarith [hv.2]) fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)
      have htail := intervalIntegral.integral_mono_on (by linarith) (hexp_Rext_int T (T + κ))
        intervalIntegrable_const fun r (hr : r ∈ Set.Icc T (T + κ)) ↦
          mul_le_mul (Real.exp_le_exp.mpr hr.2) (hRext_le r) (relEnt_nonneg _ _)
            (Real.exp_pos _).le
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at htail
      have hint_v_nn : 0 ≤ ∫ r in v..(T + v), Real.exp r * Rext r :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)
      have hsub : ∫ r in v..(T + v), Real.exp r * Rext r ≤ B := by dsimp only [B]; linarith
      rw [hshift_s]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [hv.1]))
        hint_v_nn).trans (by rwa [one_mul])
    have hmono_v : (∫ v, (∫ s, k (s, v) ∂μT) ∂μκ) ≤ κ * B :=
      (integral_mono_ae hk_int.swap.integral_prod_left (integrable_const B) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact hinner_v v hv).trans_eq <| by
          rw [integral_const, smul_eq_mul]; congr 1
          change (volume.restrict (Set.Ioc (0 : ℝ) κ)).real Set.univ = κ
          rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hκ.le]
    rw [hlhs_eq]
    exact (mul_le_mul_of_nonneg_left hmono_v (inv_nonneg.mpr hκ.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul])
  have hRext_eq_on : ∫ r in (0 : ℝ)..T, Real.exp r * Rext r =
      ∫ r in (0 : ℝ)..T, Real.exp r * relEnt (u₁ r) (kernelMap A hA (M₁ r)) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le hT] at hr
      dsimp only [Rext]; rw [extControl_of_le u₁ hr.2, min_eq_left hr.2]
  have hprim_cont : Continuous (fun s : ℝ ↦ ∫ r in s..(s + κ), Rext r) := by
    let Φ : ℝ → ℝ := fun z ↦ ∫ r in (0 : ℝ)..z, Rext r
    rw [show (fun s : ℝ ↦ ∫ r in s..(s + κ), Rext r) = fun s ↦ Φ (s + κ) - Φ s from
      funext fun s ↦ by
        have := intervalIntegral.integral_add_adjacent_intervals (hRext_int 0 s)
          (hRext_int s (s + κ))
        dsimp only [Φ]; linarith]
    exact ((intervalIntegral.continuous_primitive hRext_int 0).comp
      (continuous_id.add continuous_const)).sub (intervalIntegral.continuous_primitive hRext_int 0)
  have h1_int : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp s * (κ⁻¹ * ∫ r in s..(s + κ), Rext r)) volume 0 T :=
    (Real.continuous_exp.mul (continuous_const.mul hprim_cont)).intervalIntegrable 0 T
  have hstep := intervalIntegral_add_const_le hT
    (mul_nonneg (inv_nonneg.mpr hA.posLowerBound_pos.le) (by positivity))
    (intervalIntegrable_exp_mul_relEnt A hA hmoll hM₁κ_meas 0 T) h1_int hpt
  have hmul := mul_le_mul_of_nonneg_left (heq1010.trans_eq (by rw [hRext_eq_on]))
    (Real.exp_pos (-T)).le
  rw [mul_add, show Real.exp (-T) * (κ * Real.exp (T + κ) * |Real.log (posLowerBound A)|) =
    κ * (Real.exp (-T) * Real.exp (T + κ)) * |Real.log (posLowerBound A)| by ring,
    show Real.exp (-T) * Real.exp (T + κ) = Real.exp κ by rw [← Real.exp_add]; congr 1; ring]
    at hmul
  rw [revCost_def, revCost_def]; dsimp only [M₁κ, E] at hstep; linarith

end Step2Mollification

/-! ### 5. Step 3: Piecewise Constant Discretization and Master Theorem -/

section Step3Discretization

variable {d : ℕ}

/-- Piecewise constant grid discretization `u_c(s) = u(⌊s / c⌋₊ * c)` (`ldppath.tex` eq. (814)). -/
noncomputable def piecewiseControl (u : ℝ → ProbabilityMeasure (Fin d)) (c s : ℝ) :
    ProbabilityMeasure (Fin d) := u ((⌊s / c⌋₊ : ℝ) * c)
/-- Unfolding formula for `piecewiseControl`. -/
lemma piecewiseControl_def (u : ℝ → ProbabilityMeasure (Fin d)) (c s : ℝ) :
    piecewiseControl u c s = u ((⌊s / c⌋₊ : ℝ) * c) := rfl

/-- On each grid interval `[j * c, (j + 1) * c)` (`0 < c`), `piecewiseControl u c s = u (j * c)`. -/
lemma piecewiseControl_eq_on_Ico (u : ℝ → ProbabilityMeasure (Fin d)) {c : ℝ} (hc : 0 < c)
    (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico ((j : ℝ) * c) (((j + 1 : ℕ) : ℝ) * c)) :
    piecewiseControl u c s = u ((j : ℝ) * c) := by
  have hdiv₁ : (j : ℝ) ≤ s / c := (le_div_iff₀ hc).mpr hs.1
  have hdiv₂ : s / c < (j : ℝ) + 1 := (div_lt_iff₀ hc).mpr (by simpa [Nat.cast_add] using hs.2)
  rw [piecewiseControl_def, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hdiv₁)).mpr
    ⟨hdiv₁, hdiv₂⟩]

/-- For `s ≥ 0` and `0 < c`, the grid point `⌊s / c⌋₊ * c` lies in `[0, s]` and within `c` of
`s`. -/
lemma abs_floor_mul_sub_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    0 ≤ (⌊s / c⌋₊ : ℝ) * c ∧ (⌊s / c⌋₊ : ℝ) * c ≤ s ∧ |(⌊s / c⌋₊ : ℝ) * c - s| ≤ c := by
  have hle : (⌊s / c⌋₊ : ℝ) * c ≤ s := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hs hc.le))
  have hlt : s < ((⌊s / c⌋₊ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (s / c))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hc.le, hle, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- `piecewiseControl u c` is Giry-measurable for every control `u` and `c : ℝ`. -/
lemma measurable_piecewiseControl (u : ℝ → ProbabilityMeasure (Fin d)) (c : ℝ) :
    Measurable (piecewiseControl u c) := by
  have hnat : Measurable (fun n : ℕ ↦ u ((n : ℝ) * c)) := measurable_of_countable _
  have hfl : Measurable (fun x : ℝ ↦ ⌊x⌋₊) := measurable_to_countable' fun n ↦ by
    rcases n with _ | n
    · rw [show (fun x : ℝ ↦ ⌊x⌋₊) ⁻¹' {0} = Set.Iio 1 by ext x; simp]; exact measurableSet_Iio
    · rw [show (fun x : ℝ ↦ ⌊x⌋₊) ⁻¹' {n + 1} = Set.Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h1)).mpr
          ⟨h1, by push_cast at h2 ⊢; linarith⟩⟩
        have h0 : 0 ≤ x := by by_contra hx; push Not at hx; simp [Nat.floor_of_nonpos hx.le] at h
        have hiff := (Nat.floor_eq_iff h0).mp h
        exact ⟨hiff.1, by push_cast at hiff ⊢; linarith [hiff.2]⟩]
      exact measurableSet_Ico
  exact hnat.comp (hfl.comp (measurable_id.div_const c))

/-- Uniform coordinate lower bound preservation under `piecewiseControl` (`eq:219b`). -/
lemma le_probVec_piecewiseControl {u : ℝ → ProbabilityMeasure (Fin d)} {T c δ : ℝ} (hc : 0 < c)
    (hδ : ∀ r ∈ Set.Icc 0 T, ∀ x : Fin d, δ ≤ probVec (u r) x)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (x : Fin d) : δ ≤ probVec (piecewiseControl u c s) x :=
  have hfl := abs_floor_mul_sub_le hc hs.1
  hδ ((⌊s / c⌋₊ : ℝ) * c) ⟨hfl.1, hfl.2.1.trans hs.2⟩ x

/-- Trajectory proximity under piecewise constant discretization (`eq:221`):
if `u` is `C₁`-Lipschitz on `[0, T]`, then `l1Dist (M̂_2^c(t)) (M̂_2(t)) ≤ C₁ * c * T * exp T`. -/
theorem l1Dist_revForwardPath_piecewiseControl_le (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) {T c C₁ : ℝ}
    (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    (hlip : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, l1Dist (u s₁) (u s₂) ≤ C₁ * |s₁ - s₂|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l1Dist (revForwardPath q (piecewiseControl u c) t.toNNReal) (revForwardPath q u t.toNNReal) ≤
      C₁ * c * T * Real.exp T := by
  have hpc := measurable_piecewiseControl u c
  have hR : ∀ a ∈ Set.Icc 0 T,
      (∑ x : Fin d, |∫ s in (0 : ℝ)..a,
        (probVec (piecewiseControl u c s) x - probVec (u s) x)|) ≤ C₁ * c * T := fun a ha ↦ by
    have hpt_l1 : ∀ s ∈ Set.Icc 0 a, l1Dist (piecewiseControl u c s) (u s) ≤ C₁ * c := fun s hs ↦ by
      have hfl := abs_floor_mul_sub_le hc hs.1
      exact (hlip _ ⟨hfl.1, hfl.2.1.trans (hs.2.trans ha.2)⟩ s ⟨hs.1, hs.2.trans ha.2⟩).trans
        (mul_le_mul_of_nonneg_left hfl.2.2 hC₁)
    have hint_l1 : IntervalIntegrable
        (fun s : ℝ ↦ l1Dist (piecewiseControl u c s) (u s)) volume 0 a := by
      have hm : Measurable (fun s : ℝ ↦ l1Dist (piecewiseControl u c s) (u s)) :=
        Finset.measurable_sum Finset.univ fun x _ ↦ continuous_abs.measurable.comp
          (((measurable_probVec x).comp hpc).sub ((measurable_probVec x).comp hu))
      exact intervalIntegrable_of_bound hm (C := 2) fun _ _ ↦ by
        rw [abs_of_nonneg (l1Dist_nonneg _ _)]; exact l1Dist_le_two _ _
    calc
      ∑ x : Fin d, |∫ s in (0 : ℝ)..a, (probVec (piecewiseControl u c s) x - probVec (u s) x)|
          ≤ ∫ s in (0 : ℝ)..a, l1Dist (piecewiseControl u c s) (u s) :=
            (Finset.sum_le_sum fun _ _ ↦ intervalIntegral.abs_integral_le_integral_abs ha.1)
              |>.trans_eq (intervalIntegral.integral_finsetSum fun x _ ↦
                ((intervalIntegrable_probVec_control' hpc x 0 a).sub
                  (intervalIntegrable_probVec_control' hu x 0 a)).abs).symm
      _ ≤ C₁ * c * a := by
            have hle := intervalIntegral.integral_mono_on ha.1 hint_l1
              intervalIntegrable_const hpt_l1
            rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hle
      _ ≤ C₁ * c * T := mul_le_mul_of_nonneg_left ha.2 (mul_nonneg hC₁ hc.le)
  simpa only [l1Dist_self, zero_add] using l1Dist_revForwardPath_le_of_integral_diff (q₁ := q)
    (q₂ := q) (u₁ := piecewiseControl u c) (u₂ := u) (M₂ := fun r ↦ revForwardPath q u r.toNNReal)
    hpc hu (B := C₁ * c * T)
    ((revForwardPath q u).continuous.comp continuous_real_toNNReal).continuousOn
    (fun r hr x ↦ by
      let r' : ℝ≥0 := ⟨r, hr.1⟩
      rw [Real.toNNReal_of_nonneg hr.1]; exact probVec_revForwardPath_eq_integral q hu r' x) hR ht

/-- Discounted relative-entropy cost bound under piecewise constant discretization (`eq:1206`). -/
theorem revCost_piecewiseControl_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (q : ProbabilityMeasure (Fin d))
    {u : ℝ → ProbabilityMeasure (Fin d)} (hu : Measurable u) {T c C₁ δ : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hδ : 0 < δ)
    (hlip : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, l1Dist (u s₁) (u s₂) ≤ C₁ * |s₁ - s₂|)
    (hlower : ∀ r ∈ Set.Icc 0 T, ∀ x : Fin d, δ ≤ probVec (u r) x) :
    let uc := piecewiseControl u c
    let M₂ := fun s : ℝ ↦ revForwardPath q u s.toNNReal
    let M₂c := fun s : ℝ ↦ revForwardPath q uc s.toNNReal
    revCost A hA T uc M₂c ≤ revCost A hA T u M₂ +
      C₁ * c * (|Real.log (posLowerBound A)| + |Real.log δ| + 1) +
      (posLowerBound A)⁻¹ * C₁ * c * T * Real.exp T := by
  intro uc M₂ M₂c
  have hpc := measurable_piecewiseControl u c
  have hM₂_meas : Measurable M₂ := continuous_to_measurable
    ((revForwardPath q u).continuous.comp continuous_real_toNNReal)
  have hM₂c_meas : Measurable M₂c := continuous_to_measurable
    ((revForwardPath q uc).continuous.comp continuous_real_toNNReal)
  let E : ℝ := C₁ * c * (|Real.log (posLowerBound A)| + |Real.log δ| + 1) +
    (posLowerBound A)⁻¹ * C₁ * c * T * Real.exp T
  have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg (mul_nonneg hC₁ hc.le) (by positivity))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hA.posLowerBound_pos.le) hC₁)
      hc.le) hT) (Real.exp_pos T).le)
  have hpt : ∀ s ∈ Set.Icc 0 T,
      relEnt (uc s) (kernelMap A hA (M₂c s)) ≤ relEnt (u s) (kernelMap A hA (M₂ s)) + E := by
    intro s hs; have hfl := abs_floor_mul_sub_le hc hs.1
    have h1 := ((relEnt_sub_relEnt_left_le A hA hδ (M₂ s) (le_probVec_piecewiseControl hc hlower hs)
        (hlower s hs)).trans
      (mul_le_mul_of_nonneg_left
        ((hlip _ ⟨hfl.1, hfl.2.1.trans hs.2⟩ s hs).trans (mul_le_mul_of_nonneg_left hfl.2.2 hC₁))
        (by positivity))).trans_eq (mul_comm _ _)
    have h2 := ((relEnt_sub_relEnt_right_le A hA (uc s) (M₂c s) (M₂ s)).trans
      (mul_le_mul_of_nonneg_left
        (l1Dist_revForwardPath_piecewiseControl_le q hu hc hC₁ hlip hs)
        (inv_nonneg.mpr hA.posLowerBound_pos.le))).trans_eq (show (posLowerBound A)⁻¹ *
          (C₁ * c * T * Real.exp T) = (posLowerBound A)⁻¹ * C₁ * c * T * Real.exp T by ring)
    have htot := (le_abs_self _).trans ((abs_sub_le (relEnt (uc s) (kernelMap A hA (M₂c s)))
      (relEnt (uc s) (kernelMap A hA (M₂ s))) (relEnt (u s) (kernelMap A hA (M₂ s)))).trans
      (add_le_add h2 h1))
    dsimp only [E]; linarith
  have hstep := intervalIntegral_add_const_le hT hE_nn
    (intervalIntegrable_exp_mul_relEnt A hA hpc hM₂c_meas 0 T)
    (intervalIntegrable_exp_mul_relEnt A hA hu hM₂_meas 0 T) hpt
  rw [revCost_def, revCost_def]; dsimp only [E] at hstep; linarith

/-- Master deterministic approximation theorem (Section 4.1, Steps 1–3 and `eq:402`): for any
strictly positive stochastic matrix `A`, continuous `F : ProbabilityMeasure (Fin d) → ℝ`, and
`ε > 0`, there exist `T > 0`, `c > 0`, `δ > 0`, initial measure `q`, measurable piecewise constant
control `u₃` (`u₃ s = u₃ (⌊s / c⌋₊ * c)`), and continuous forward trajectory `M₃` on `[0, T]` with
`δ ≤ probVec (u₃ s) x`, `exp (-T + 1) * |log (posLowerBound A)| ≤ ε`, and
`F (M₃ T) + revCost A hA T u₃ M₃ ≤ (⨅ m, F m + rateFun A hA m) + 7 * ε`. -/
theorem exists_piecewise_near_optimal_trajectory [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {F : ProbabilityMeasure (Fin d) → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T c δ : ℝ) (q : ProbabilityMeasure (Fin d))
      (u₃ : ℝ → ProbabilityMeasure (Fin d)) (M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))),
      0 < T ∧ 0 < c ∧ 0 < δ ∧ Measurable u₃ ∧
        (∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c)) ∧
        (∀ s ∈ Set.Icc 0 T, ∀ x : Fin d, δ ≤ probVec (u₃ s) x) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
          probVec (M₃ t.toNNReal) x =
            probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
              ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x) ∧
        Real.exp (-T + 1) * |Real.log (posLowerBound A)| ≤ ε ∧
        F (M₃ T.toNNReal) + revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) ≤
          (⨅ m : ProbabilityMeasure (Fin d), F m + rateFun A hA m) + 7 * ε := by
  obtain ⟨m₀, η₀, M₀, hsol₀, hopt₀⟩ := exists_near_optimal_measure_and_control A hA hF hε
  obtain ⟨ηF, hηF_pos, hF_unif⟩ := exists_pos_forall_l1Dist_lt_abs_sub_lt hF hε
  let κ₁ : ℝ := min 1 (ηF / 4)
  have hκ₁_mem : κ₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  set hκ₁' : κ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hκ₁_mem.1.le, hκ₁_mem.2⟩
  set m₁ := probMix κ₁ hκ₁' m₀ (stationaryDist A hA)
  set η₁ := fun s ↦ probMix κ₁ hκ₁' (η₀ s) (stationaryDist A hA)
  set M₁ := probMixPath κ₁ hκ₁' M₀ (ContinuousMap.const ℝ≥0 (stationaryDist A hA))
  rcases hsol₀.mix_stationaryDist A hA κ₁ hκ₁_mem with ⟨hsol₁, hdist₁, hcost₁, hδ_pos, hη₁_low, _⟩
  set δ : ℝ := κ₁ * posLowerBound A
  have hFm₁ : |F m₁ - F m₀| < ε := hF_unif m₁ m₀ (by
    have := min_le_right (1 : ℝ) (ηF / 4); linarith)
  obtain ⟨T, hT_pos, hT_bound⟩ := exists_pos_horizon_exp_bound A hε
  let q := M₁ T.toNNReal; let u₁ := revControl η₁ T
  have hu₁ := measurable_revControl hsol₁.1 T
  have hcost_rev₁ := revCost_le_controlCost A hA hsol₁.1 M₁ hT_pos.le
  let L₀ : ℝ := |Real.log (posLowerBound A)|
  let A₂ : ℝ := Real.exp 1 * L₀ + (posLowerBound A)⁻¹ * (3 * Real.exp T + 2)
  have hA₂_pos : 0 < A₂ := add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (inv_pos.mpr hA.posLowerBound_pos) (by positivity))
  let κ₂ : ℝ := min 1 (min (ε / A₂) (ηF / (6 * Real.exp T)))
  have hκ₂_pos : 0 < κ₂ := lt_min zero_lt_one (lt_min (div_pos hε hA₂_pos) (by positivity))
  have hκ₂_cost : κ₂ * A₂ ≤ ε :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hA₂_pos.le).trans_eq
      (div_mul_cancel₀ ε hA₂_pos.ne')
  have hκ₂_dist : 3 * κ₂ * Real.exp T < ηF := by
    have h6 : 0 < 6 * Real.exp T := by positivity
    have hmul : κ₂ * (6 * Real.exp T) ≤ ηF := (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) h6.le).trans_eq (div_mul_cancel₀ ηF h6.ne')
    linarith
  let u₂ := mollifyControl u₁ T κ₂; let M₂ := revForwardPath q u₂
  have hu₂_meas := measurable_mollifyControl hu₁ T hκ₂_pos
  have hu₂_low : ∀ r ∈ Set.Icc 0 T, ∀ x : Fin d, δ ≤ probVec (u₂ r) x := fun r hr x ↦
    le_probVec_mollifyControl hu₁ hT_pos.le hκ₂_pos (fun s _ y ↦ hη₁_low (T - s) y) hr.1 x
  have hF₂ : |F (M₂ T.toNNReal) - F m₁| < ε := hF_unif _ _ <| by
    rw [show m₁ = revForwardPath q u₁ T.toNNReal by
      rw [revForwardPath_eq_revPath hsol₁ ⟨hT_pos.le, le_rfl⟩, revPath_self, hsol₁.eval_zero]]
    exact (l1Dist_revForwardPath_mollifyControl_le q hu₁ hκ₂_pos ⟨hT_pos.le, le_rfl⟩).trans_lt
      hκ₂_dist
  have hcost₂ : revCost A hA T u₂ (fun s ↦ M₂ s.toNNReal) ≤
      revCost A hA T u₁ (revPath M₁ T) + ε := by
    have hraw := revCost_mollifyControl_le A hA hsol₁ hT_pos.le hκ₂_pos
    have hexp_le : κ₂ * Real.exp κ₂ * L₀ ≤ κ₂ * Real.exp 1 * L₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_left _ _)) hκ₂_pos.le) (abs_nonneg _)
    have : κ₂ * Real.exp 1 * L₀ + (posLowerBound A)⁻¹ * (3 * κ₂ * Real.exp T + 2 * κ₂) = κ₂ * A₂ :=
      by dsimp only [A₂]; ring
    linarith
  let C₁ : ℝ := 2 * κ₂⁻¹; have hC₁_pos : 0 < C₁ := by positivity
  let A₃ : ℝ := C₁ * (L₀ + |Real.log δ| + 1) + (posLowerBound A)⁻¹ * C₁ * T * Real.exp T
  have hA₃_pos : 0 < A₃ := add_pos_of_pos_of_nonneg (mul_pos hC₁_pos (by positivity))
    (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hA.posLowerBound_pos.le) hC₁_pos.le)
      hT_pos.le) (Real.exp_pos T).le)
  let c : ℝ := min (ε / A₃) (ηF / (2 * C₁ * T * Real.exp T))
  have hc_pos : 0 < c := lt_min (div_pos hε hA₃_pos) (by positivity)
  have hc_cost : c * A₃ ≤ ε := (mul_le_mul_of_nonneg_right (min_le_left _ _) hA₃_pos.le).trans_eq
    (div_mul_cancel₀ ε hA₃_pos.ne')
  have hc_dist : C₁ * c * T * Real.exp T < ηF := by
    have hden : 0 < 2 * C₁ * T * Real.exp T := by positivity
    have hmul : c * (2 * C₁ * T * Real.exp T) ≤ ηF :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans_eq (div_mul_cancel₀ ηF hden.ne')
    linarith
  let u₃ := piecewiseControl u₂ c; let M₃ := revForwardPath q u₃
  have hlip₂ : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, l1Dist (u₂ s₁) (u₂ s₂) ≤ C₁ * |s₁ - s₂| :=
    fun s₁ _ s₂ _ ↦ l1Dist_mollifyControl_le hu₁ T hκ₂_pos s₁ s₂
  have hF₃ : |F (M₃ T.toNNReal) - F (M₂ T.toNNReal)| < ε := hF_unif _ _
    ((l1Dist_revForwardPath_piecewiseControl_le q hu₂_meas hc_pos hC₁_pos.le hlip₂
      ⟨hT_pos.le, le_rfl⟩).trans_lt hc_dist)
  have hcost₃ : revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) ≤
      revCost A hA T u₂ (fun s ↦ M₂ s.toNNReal) + ε := by
    have hraw := revCost_piecewiseControl_le A hA q hu₂_meas hT_pos.le hc_pos hC₁_pos.le hδ_pos
      hlip₂ hu₂_low
    have : C₁ * c * (L₀ + |Real.log δ| + 1) + (posLowerBound A)⁻¹ * C₁ * c * T * Real.exp T =
        c * A₃ := by dsimp only [A₃]; ring
    linarith
  refine ⟨T, c, δ, q, u₃, M₃, hT_pos, hc_pos, hδ_pos, measurable_piecewiseControl u₂ c, fun s ↦ by
      dsimp only [u₃, piecewiseControl]; rw [mul_div_cancel_right₀ _ hc_pos.ne', Nat.floor_natCast],
    fun s hs x ↦ le_probVec_piecewiseControl hc_pos hu₂_low hs x, fun t ht x ↦ by
      let t' : ℝ≥0 := ⟨t, ht.1⟩
      rw [Real.toNNReal_of_nonneg ht.1]
      exact probVec_revForwardPath_eq_integral q (measurable_piecewiseControl u₂ c) t' x,
    hT_bound, by
      have := (abs_lt.mp hFm₁).2; have := (abs_lt.mp hF₂).2; have := (abs_lt.mp hF₃).2; linarith⟩

end Step3Discretization

end Papers.arxiv_2205_09291
