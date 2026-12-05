module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Papers.arxiv_2205_02330.FinitePlayerLQ
public import Papers.arxiv_2205_02330.LimitMFCG
public import TauCeti.Probability.Process.TimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Player Group Cost, Empirical-Mean SDEs, and $\varepsilon$-Nash Equilibrium Reduction

This module formalizes Appendix A.3 of Angiuli, Detering, Fouque, Laurière,
and Lin (`arXiv:2205.02330v1`), connecting the limiting Mean Field Control Game optimal strategy
$\alpha^\infty$ to an $\varepsilon$-Nash equilibrium for the finite-player coalition game:

1. **Limiting feedback control and empirical-mean SDE dynamics**: the closed-loop limiting
   feedback law `limitFeedbackControl`, its group-average and population-average drift identities
   (`groupAvg_limitFeedbackControl` and `globalAvg_limitFeedbackControl`), and the induced
   multi-Brownian Itô SDEs for the group and global empirical means
   (`isMultiItoProcess_groupEmpMean`, `isMultiItoProcess_globalEmpMean`).
2. **Finite-player group cost decomposition**: running state cost `finiteRunningStateCost`, total
   running cost `finiteRunningCost`, group state cost `finiteGroupStateCost`, total group cost
   `finiteGroupCost`, and the additive decomposition `finiteGroupCost_eq_control_add_state`.
3. **Group-level Nash and $\varepsilon$-Nash equilibrium predicates**: unilateral coalition
   deviation `groupDeviate`, `IsGroupNashEquilibrium`, and `IsEpsNashEquilibrium`.
4. **Approximation-to-$\varepsilon$-Nash reduction and Brownian witness**:
   `finiteGroupCost_gt_sub_eps_of_approx_bounds`, `isEpsNash_of_approx_bounds`, the concrete
   `finiteGroupCost` theorem `isEpsNash_finiteGroupCost_of_approx_bounds`, and the concrete
   `MultiWienerSpace (Fin 2 × Fin 2)` witness `epsilonNash_nondegenerate_witness`.

## Main declarations

* `Papers.arxiv_2205_02330.limitFeedbackControl`,
  `Papers.arxiv_2205_02330.groupAvg_limitFeedbackControl`,
  `Papers.arxiv_2205_02330.globalAvg_limitFeedbackControl`,
  `Papers.arxiv_2205_02330.isMultiItoProcess_groupEmpMean`,
  `Papers.arxiv_2205_02330.isMultiItoProcess_globalEmpMean`,
  `Papers.arxiv_2205_02330.paper_empMean_sde_discrepancy`
* `Papers.arxiv_2205_02330.finiteRunningStateCost`,
  `Papers.arxiv_2205_02330.finiteRunningCost`,
  `Papers.arxiv_2205_02330.finiteGroupStateCost`,
  `Papers.arxiv_2205_02330.finiteGroupCost`,
  `Papers.arxiv_2205_02330.finiteGroupCost_eq_control_add_state`
* `Papers.arxiv_2205_02330.groupDeviate`,
  `Papers.arxiv_2205_02330.IsGroupNashEquilibrium`,
  `Papers.arxiv_2205_02330.IsEpsNashEquilibrium`,
  `Papers.arxiv_2205_02330.finiteGroupCost_gt_sub_eps_of_approx_bounds`,
  `Papers.arxiv_2205_02330.isEpsNash_of_approx_bounds`,
  `Papers.arxiv_2205_02330.isEpsNash_finiteGroupCost_of_approx_bounds`,
  `Papers.arxiv_2205_02330.epsilonNash_nondegenerate_witness`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  * , , : limiting feedback control empirical
    averages and empirical-mean SDEs, finite-player group cost, and $\varepsilon$-Nash equilibrium
    reduction principle.

## Formalization notes

* In  (`main.tex`, lines 784–790,
  `arXiv:2205.02330v1`), averaging lines 775–780 omits $\sigma$ on the Brownian sums (printing
  $1/N$ and $1/(MN)$) and prints $\bar{\mu}_t$ for $\bar{\mu}_t^\infty$. See
  `isMultiItoProcess_groupEmpMean`, `isMultiItoProcess_globalEmpMean`, and
  `paper_empMean_sde_discrepancy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Limiting Feedback Control and Empirical-Mean Drift Identities -/

/-- Limiting MFCG closed-loop feedback control law
$\alpha^\infty(t, x) =
  \eta^\infty_t (\bar{\mu}^\infty_t - x) - \phi^\infty_t \bar{\mu}^\infty_t$. -/
def limitFeedbackControl (c₁ c₂ T x₀ t x : ℝ) : ℝ :=
  riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - x) -
    riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t

/-- Definitional unfolding of `limitFeedbackControl`. -/
theorem limitFeedbackControl_def (c₁ c₂ T x₀ t x : ℝ) :
    limitFeedbackControl c₁ c₂ T x₀ t x =
      riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - x) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by rfl

/-- Pointwise evaluation of `limitFeedbackControl`. -/
@[simp, grind =]
theorem limitFeedbackControl_apply (c₁ c₂ T x₀ t x : ℝ) :
    limitFeedbackControl c₁ c₂ T x₀ t x =
      riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - x) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by rfl

/-- Group-average drift identity (Appendix A.3): averaging the limiting feedback control across
group `m` (`N ≠ 0`) replaces `x m n` with the group empirical mean `groupEmpMean x m`. -/
theorem groupAvg_limitFeedbackControl {M N : ℕ} (hN : N ≠ 0) (c₁ c₂ T x₀ t : ℝ)
    (x : Fin M → Fin N → ℝ) (m : Fin M) :
    (1 / (N : ℝ)) * ∑ n : Fin N, limitFeedbackControl c₁ c₂ T x₀ t (x m n) =
      riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - groupEmpMean x m) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [limitFeedbackControl_apply, groupEmpMean_apply, sub_eq_add_neg, mul_add,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hN0]

/-- Population-average drift identity (Appendix A.3): averaging the limiting feedback control
across all `M * N` players (`M ≠ 0`, `N ≠ 0`) replaces `x m n` with the global empirical mean
`globalEmpMean x`. -/
theorem globalAvg_limitFeedbackControl {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) (c₁ c₂ T x₀ t : ℝ)
    (x : Fin M → Fin N → ℝ) :
    (1 / ((M : ℝ) * (N : ℝ))) * ∑ m : Fin M, ∑ n : Fin N,
        limitFeedbackControl c₁ c₂ T x₀ t (x m n) =
      riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - globalEmpMean x) -
        riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsplit :
      (1 / ((M : ℝ) * (N : ℝ))) * ∑ m : Fin M, ∑ n : Fin N,
        limitFeedbackControl c₁ c₂ T x₀ t (x m n) =
      (1 / (M : ℝ)) * ∑ m : Fin M,
        ((1 / (N : ℝ)) * ∑ n : Fin N, limitFeedbackControl c₁ c₂ T x₀ t (x m n)) := by
    simp only [← Finset.mul_sum]; ring
  rw [hsplit]
  simp_rw [groupAvg_limitFeedbackControl hN]
  rw [globalEmpMean_eq_avg_groupEmpMean]
  simp only [groupEmpMean_apply, sub_eq_add_neg, mul_add, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp [hM0, hN0]

/-- Discrepancy witness for the printed empirical-mean SDEs: at
`M = 2, N = 2, c₁ = 4, c₂ = 1, σ = 1 / 2, T = 1, x₀ = 1, t = 0` with `x _ _ = 0`, the true group-
and global-averaged drifts of `limitFeedbackControl` differ from the printed formulas using
`globalEmpMean x` for `limitMeanTraj`, and `σ / N ≠ 1 / N`, `σ / (M * N) ≠ 1 / (M * N)`. -/
theorem paper_empMean_sde_discrepancy :
    let x : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    ((1 / (2 : ℝ)) * ∑ n : Fin 2, limitFeedbackControl 4 1 1 1 0 (x 0 n) ≠
        riccatiTanh 4 1 0 * (globalEmpMean x - groupEmpMean x 0) -
          riccatiTanh 1 1 0 * globalEmpMean x) ∧
      ((1 / ((2 : ℝ) * 2)) * ∑ m : Fin 2, ∑ n : Fin 2, limitFeedbackControl 4 1 1 1 0 (x m n) ≠
        -riccatiTanh 1 1 0 * globalEmpMean x) ∧
      ((1 / 2 : ℝ) / 2 ≠ 1 / 2) ∧ ((1 / 2 : ℝ) / (2 * 2) ≠ 1 / (2 * 2)) := by
  intro x
  have h1 : riccatiTanh 1 1 0 < 1 := by
    rw [riccatiTanh_apply]; norm_num; rw [div_lt_one (by positivity)]; linarith
  have h4 : 1 < riccatiTanh 4 1 0 := by
    rw [riccatiTanh_apply, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num; rw [lt_div_iff₀ (by positivity)]; linarith [Real.add_one_le_exp (4 : ℝ)]
  simp only [x, limitFeedbackControl_apply, groupEmpMean_apply, globalEmpMean_apply,
    limitMeanTraj_zero, Fin.sum_univ_two]
  exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩

private theorem isMultiItoProcess_zero {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsMultiItoProcess ℱ W P hW (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const 0,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const),
    .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 0, hbi0, fun _ ↦ hbi0, fun t ↦ ?_⟩
  have hzero (j : ι) := ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  have hsum : ∑ j : ι, (hW j).itoIntegral (fun _ _ ↦ 0) t ω = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hω j
  simp [hsum]

private theorem isMultiItoProcess_add {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b)
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c d) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ X t ω + Y t ω) (fun ω ↦ X₀ ω + Y₀ ω)
      (fun t ω ↦ a t ω + c t ω) (fun j t ω ↦ b j t ω + d j t ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.add hY.stronglyMeasurable_init,
    hX.memLp_init.add hY.memLp_init,
    hX.isStronglyPredictable_X.add hY.isStronglyPredictable_X,
    ?_, fun t ↦ (hX.memLp_X t).add (hY.memLp_X t),
    hX.brownianIntegrable_drift.add hY.brownianIntegrable_drift,
    fun j ↦ (hX.brownianIntegrable_diff j).add (hY.brownianIntegrable_diff j), fun t ↦ ?_⟩
  · filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω h1 h2
    exact h1.add h2
  · have ha_prod : Integrable (Function.uncurry a) ((timeMeasure t).prod P) :=
      (TauCeti.BrownianIntegrable.memLp_timeMeasure hX.brownianIntegrable_drift t).integrable
        one_le_two
    have hc_prod : Integrable (Function.uncurry c) ((timeMeasure t).prod P) :=
      (TauCeti.BrownianIntegrable.memLp_timeMeasure hY.brownianIntegrable_drift t).integrable
        one_le_two
    have hI_add (j : ι) :=
      ((hW j).itoIntegral_add_indist (hW_cont j) (hX.brownianIntegrable_diff j)
        (hY.brownianIntegrable_diff j)).ae_eq_eval t
    filter_upwards [hX.ae_eq t, hY.ae_eq t, ha_prod.prod_left_ae, hc_prod.prod_left_ae,
      ae_all_iff.mpr hI_add] with ω hωX hωY haω hcω hIω
    have haω' : IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) nnvolume := by
      simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def, Function.uncurry_apply_pair]
        using haω
    have hcω' : IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) nnvolume := by
      simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def, Function.uncurry_apply_pair]
        using hcω
    have hsum : ∑ j : ι, (hW j).itoIntegral (fun s ω ↦ b j s ω + d j s ω) t ω =
        (∑ j : ι, (hW j).itoIntegral (b j) t ω) + ∑ j : ι, (hW j).itoIntegral (d j) t ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hIω j
    change X t ω + Y t ω = _
    rw [hωX, hωY, integral_add haω' hcω', hsum]
    ring

private theorem isMultiItoProcess_sum {Ω ι κ : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (s : Finset κ) (X : κ → ℝ≥0 → Ω → ℝ) (X₀ : κ → Ω → ℝ)
    (a : κ → ℝ≥0 → Ω → ℝ) (b : κ → ι → ℝ≥0 → Ω → ℝ)
    (hX : ∀ k ∈ s, IsMultiItoProcess ℱ W P hW (X k) (X₀ k) (a k) (b k)) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ ∑ k ∈ s, X k t ω) (fun ω ↦ ∑ k ∈ s, X₀ k ω)
      (fun t ω ↦ ∑ k ∈ s, a k t ω) (fun j t ω ↦ ∑ k ∈ s, b k j t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isMultiItoProcess_zero (hW := hW) hW_cont
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact isMultiItoProcess_add hW_cont (hX k (Finset.mem_insert_self k s))
      (ih fun k' hk' ↦ hX k' (Finset.mem_insert_of_mem hk'))

private theorem isMultiItoProcess_const_mul {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (r : ℝ) {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ r * X t ω) (fun ω ↦ r * X₀ ω)
      (fun t ω ↦ r * a t ω) (fun j t ω ↦ r * b j t ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.const_mul r,
    hX.memLp_init.const_mul r,
    hX.isStronglyPredictable_X.const_mul r,
    hX.ae_continuous_X.mono fun ω hω ↦ continuous_const.mul hω,
    fun t ↦ (hX.memLp_X t).const_mul r,
    hX.brownianIntegrable_drift.const_mul r,
    fun j ↦ (hX.brownianIntegrable_diff j).const_mul r, fun t ↦ ?_⟩
  have hI_mul (j : ι) :=
    ((hW j).itoIntegral_const_mul_indist (hW_cont j) (hX.brownianIntegrable_diff j) r).ae_eq_eval t
  filter_upwards [hX.ae_eq t, ae_all_iff.mpr hI_mul] with ω hωX hIω
  have hsum : ∑ j : ι, (hW j).itoIntegral (fun s ω ↦ r * b j s ω) t ω =
      r * ∑ j : ι, (hW j).itoIntegral (b j) t ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hIω j
  change r * X t ω = _
  rw [hωX, integral_const_mul, hsum]
  ring

/-- **Group empirical-mean SDE (Appendix A.3)**: if the finite-player states `X^{m,n}` follow the
limiting feedback SDE `dX^{m,n}_t = α^∞(t, X^{m,n}_t) dt + σ dW^{m,n}_t` on `[0, T]`, then the
group empirical mean $\bar{\mu}^m_t = \frac{1}{N} \sum_{n=1}^N X^{m,n}_t$ is an `IsMultiItoProcess`
with closed-form averaged drift `η^∞_t (μ̄^∞_t - μ̄^m_t) - φ^∞_t μ̄^∞_t` and group-scaled diffusion
`(σ / N) 1_{j.1 = m}` on `[0, T]`. -/
theorem isMultiItoProcess_groupEmpMean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {M N : ℕ} (hN : N ≠ 0)
    {W : (Fin M × Fin N) → ℝ≥0 → Ω → ℝ}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → Fin M → Fin N → ℝ} {X₀ : Ω → Fin M → Fin N → ℝ}
    (hX : ∀ m n, IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ X t ω m n) (fun ω ↦ X₀ ω m n)
      (fun t ω ↦ if t ≤ T then limitFeedbackControl c₁ c₂ T x₀ t (X t ω m n) else 0)
      (fun j t _ ↦ if j = (m, n) then (if t ≤ T then σ else 0) else 0))
    (m : Fin M) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ groupEmpMean (X t ω) m)
      (fun ω ↦ groupEmpMean (X₀ ω) m)
      (fun t ω ↦ if t ≤ T then
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - groupEmpMean (X t ω) m) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0)
      (fun j t _ ↦ if j.1 = m then (if t ≤ T then σ / (N : ℝ) else 0) else 0) := by
  have hP : IsProbabilityMeasure P :=
    ((hW (m, ⟨0, Nat.pos_of_ne_zero hN⟩)).hasLaw_eval 0).isProbabilityMeasure
  have havg := isMultiItoProcess_const_mul hW_cont (1 / (N : ℝ))
    (isMultiItoProcess_sum hW_cont Finset.univ
      (fun n t ω ↦ X t ω m n) (fun n ω ↦ X₀ ω m n)
      (fun n t ω ↦ if t ≤ T then limitFeedbackControl c₁ c₂ T x₀ t (X t ω m n) else 0)
      (fun n j t _ ↦ if j = (m, n) then (if t ≤ T then σ else 0) else 0)
      fun n _ ↦ hX m n)
  have hX_eq : (fun t ω ↦ (1 / (N : ℝ)) * ∑ n : Fin N, X t ω m n) =
      fun t ω ↦ groupEmpMean (X t ω) m := by
    ext t ω; simp [groupEmpMean_apply]
  have hX₀_eq : (fun ω ↦ (1 / (N : ℝ)) * ∑ n : Fin N, X₀ ω m n) =
      fun ω ↦ groupEmpMean (X₀ ω) m := by
    ext ω; simp [groupEmpMean_apply]
  have ha_eq :
      (fun t ω ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
        if t ≤ T then limitFeedbackControl c₁ c₂ T x₀ t (X t ω m n) else 0) =
      fun t ω ↦ if t ≤ T then
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - groupEmpMean (X t ω) m) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0 := by
    ext t ω
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]
      exact groupAvg_limitFeedbackControl hN c₁ c₂ T x₀ t (X t ω) m
    · simp [ht]
  have hb_eq :
      (fun j t (_ : Ω) ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
        if j = (m, n) then (if t ≤ T then σ else 0) else 0) =
      fun j t _ ↦ if j.1 = m then (if t ≤ T then σ / (N : ℝ) else 0) else 0 := by
    ext ⟨m', n'⟩ t ω
    by_cases hm : m' = m
    · subst hm
      have hsum : (∑ n : Fin N, if (m', n') = (m', n) then (if t ≤ T then σ else 0) else 0) =
          if t ≤ T then σ else 0 := by
        rw [Finset.sum_eq_single n']
        · simp
        · intro n _ hne
          simp [hne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ n') hmem
      simp only [hsum, ↓reduceIte]
      split_ifs <;> ring
    · simp [hm]
  rw [hX_eq, hX₀_eq, ha_eq, hb_eq] at havg
  exact havg

/-- **Global empirical-mean SDE (Appendix A.3)**: under the limiting feedback SDE
`dX^{m,n}_t = α^∞(t, X^{m,n}_t) dt + σ dW^{m,n}_t` on `[0, T]`, the population empirical mean
$\bar{\mu}_t = \frac{1}{MN} \sum_{m=1}^M \sum_{n=1}^N X^{m,n}_t$ is an `IsMultiItoProcess` with
averaged drift `η^∞_t (μ̄^∞_t - μ̄_t) - φ^∞_t μ̄^∞_t` and uniform diffusion `σ / (M * N)` across all
coordinates on `[0, T]`. -/
theorem isMultiItoProcess_globalEmpMean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    {W : (Fin M × Fin N) → ℝ≥0 → Ω → ℝ}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (c₁ c₂ σ x₀ : ℝ) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → Fin M → Fin N → ℝ} {X₀ : Ω → Fin M → Fin N → ℝ}
    (hX : ∀ m n, IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ X t ω m n) (fun ω ↦ X₀ ω m n)
      (fun t ω ↦ if t ≤ T then limitFeedbackControl c₁ c₂ T x₀ t (X t ω m n) else 0)
      (fun j t _ ↦ if j = (m, n) then (if t ≤ T then σ else 0) else 0)) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ globalEmpMean (X t ω))
      (fun ω ↦ globalEmpMean (X₀ ω))
      (fun t ω ↦ if t ≤ T then
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - globalEmpMean (X t ω)) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0)
      (fun _ t _ ↦ if t ≤ T then σ / ((M : ℝ) * (N : ℝ)) else 0) := by
  have hP : IsProbabilityMeasure P :=
    ((hW (⟨0, Nat.pos_of_ne_zero hM⟩, ⟨0, Nat.pos_of_ne_zero hN⟩)).hasLaw_eval
      0).isProbabilityMeasure
  have havg := isMultiItoProcess_const_mul hW_cont (1 / (M : ℝ))
    (isMultiItoProcess_sum hW_cont Finset.univ
      (fun m t ω ↦ groupEmpMean (X t ω) m)
      (fun m ω ↦ groupEmpMean (X₀ ω) m)
      (fun m t ω ↦ if t ≤ T then
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - groupEmpMean (X t ω) m) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0)
      (fun m j t _ ↦ if j.1 = m then (if t ≤ T then σ / (N : ℝ) else 0) else 0)
      fun m _ ↦ isMultiItoProcess_groupEmpMean hN hW_cont c₁ c₂ σ x₀ T hX m)
  have hX_eq : (fun t ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, groupEmpMean (X t ω) m) =
      fun t ω ↦ globalEmpMean (X t ω) := by
    ext t ω; exact (globalEmpMean_eq_avg_groupEmpMean (X t ω)).symm
  have hX₀_eq : (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, groupEmpMean (X₀ ω) m) =
      fun ω ↦ globalEmpMean (X₀ ω) := by
    ext ω; exact (globalEmpMean_eq_avg_groupEmpMean (X₀ ω)).symm
  have ha_eq :
      (fun t ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M,
        if t ≤ T then
          riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - groupEmpMean (X t ω) m) -
            riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0) =
      fun t ω ↦ if t ≤ T then
        riccatiTanh c₁ T t * (limitMeanTraj c₂ T x₀ t - globalEmpMean (X t ω)) -
          riccatiTanh c₂ T t * limitMeanTraj c₂ T x₀ t else 0 := by
    ext t ω
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      rw [globalEmpMean_eq_avg_groupEmpMean]
      simp only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hM0]
    · simp [ht]
  have hb_eq :
      (fun (j : Fin M × Fin N) t (_ : Ω) ↦ (1 / (M : ℝ)) * ∑ m : Fin M,
        if j.1 = m then (if t ≤ T then σ / (N : ℝ) else 0) else 0) =
      fun _ t _ ↦ if t ≤ T then σ / ((M : ℝ) * (N : ℝ)) else 0 := by
    ext ⟨m', n'⟩ t ω
    have hsum : (∑ m : Fin M, if m' = m then (if t ≤ T then σ / (N : ℝ) else 0) else 0) =
        if t ≤ T then σ / (N : ℝ) else 0 := by
      rw [Finset.sum_eq_single m']
      · simp
      · intro m _ hne
        simp [hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ m') hmem
    simp only [hsum]
    split_ifs <;> ring
  rw [hX_eq, hX₀_eq, ha_eq, hb_eq] at havg
  exact havg

/-! ### 2. Finite-Player Group Cost and $\varepsilon$-Nash Equilibrium Reduction -/

/-- Running state cost $F(x, \bar{\mu}, \bar{\mu}^m) = \frac{1}{2}\left\{c_1(\bar{\mu} - x)^2 +
c_2(\bar{\mu}^m)^2\right\}$. -/
def finiteRunningStateCost (c₁ c₂ x μbar μbarM : ℝ) : ℝ :=
  (1 / 2) * (c₁ * (μbar - x) ^ 2 + c₂ * μbarM ^ 2)

/-- Definitional unfolding of `finiteRunningStateCost`. -/
theorem finiteRunningStateCost_def (c₁ c₂ x μbar μbarM : ℝ) :
    finiteRunningStateCost c₁ c₂ x μbar μbarM =
      (1 / 2) * (c₁ * (μbar - x) ^ 2 + c₂ * μbarM ^ 2) := by rfl

/-- Pointwise evaluation of `finiteRunningStateCost`. -/
@[simp, grind =]
theorem finiteRunningStateCost_apply (c₁ c₂ x μbar μbarM : ℝ) :
    finiteRunningStateCost c₁ c₂ x μbar μbarM =
      (1 / 2) * (c₁ * (μbar - x) ^ 2 + c₂ * μbarM ^ 2) := by rfl

/-- Total running cost $f(x, \alpha, \bar{\mu}, \bar{\mu}^m) =
\frac{1}{2}\alpha^2 + F(x, \bar{\mu}, \bar{\mu}^m)$. -/
def finiteRunningCost (c₁ c₂ x α μbar μbarM : ℝ) : ℝ :=
  (1 / 2) * α ^ 2 + finiteRunningStateCost c₁ c₂ x μbar μbarM

/-- Definitional unfolding of `finiteRunningCost`. -/
theorem finiteRunningCost_def (c₁ c₂ x α μbar μbarM : ℝ) :
    finiteRunningCost c₁ c₂ x α μbar μbarM =
      (1 / 2) * α ^ 2 + finiteRunningStateCost c₁ c₂ x μbar μbarM := by rfl

/-- Pointwise evaluation of `finiteRunningCost`. -/
@[simp, grind =]
theorem finiteRunningCost_apply (c₁ c₂ x α μbar μbarM : ℝ) :
    finiteRunningCost c₁ c₂ x α μbar μbarM =
      (1 / 2) * α ^ 2 + finiteRunningStateCost c₁ c₂ x μbar μbarM := by rfl

/-- Finite-player group state cost averaged over players in group `m` on `[0, T]`. -/
def finiteGroupStateCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
    finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
      (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
    ∂((timeMeasure T).prod P)

/-- Definitional unfolding of `finiteGroupStateCost`. -/
theorem finiteGroupStateCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) :
    finiteGroupStateCost P c₁ c₂ T m X =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
        finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
        ∂((timeMeasure T).prod P) := by rfl

/-- Pointwise evaluation of `finiteGroupStateCost`. -/
@[simp, grind =]
theorem finiteGroupStateCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) :
    finiteGroupStateCost P c₁ c₂ T m X =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
        finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
        ∂((timeMeasure T).prod P) := by rfl

/-- Finite-player group total cost functional
$$J^m(\alpha) = \frac{1}{N}\sum_{n=1}^N \mathbb{E}\left[\int_0^T \left\{\frac{1}{2}
(\alpha^{m,n}_t)^2 + \frac{c_1}{2}(\bar{\mu}_t - X^{m,n}_t)^2 +
\frac{c_2}{2}(\bar{\mu}^m_t)^2\right\} dt\right].$$ -/
def finiteGroupCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (α X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
    finiteRunningCost c₁ c₂ (X p.1 p.2 m n) (α p.1 p.2 m n)
      (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
    ∂((timeMeasure T).prod P)

/-- Definitional unfolding of `finiteGroupCost`. -/
theorem finiteGroupCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (α X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) :
    finiteGroupCost P c₁ c₂ T m α X =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
        finiteRunningCost c₁ c₂ (X p.1 p.2 m n) (α p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
        ∂((timeMeasure T).prod P) := by rfl

/-- Pointwise evaluation of `finiteGroupCost`. -/
@[simp, grind =]
theorem finiteGroupCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    (α X : ℝ≥0 → Ω → Fin M → Fin N → ℝ) :
    finiteGroupCost P c₁ c₂ T m α X =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ p,
        finiteRunningCost c₁ c₂ (X p.1 p.2 m n) (α p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
        ∂((timeMeasure T).prod P) := by rfl

/-- Additive decomposition of `finiteGroupCost` into control quadratic energy plus
`finiteGroupStateCost`. -/
theorem finiteGroupCost_eq_control_add_state {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (c₁ c₂ : ℝ) (T : ℝ≥0) (m : Fin M)
    {α X : ℝ≥0 → Ω → Fin M → Fin N → ℝ}
    (hα : ∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2) * (α p.1 p.2 m n) ^ 2)
      ((timeMeasure T).prod P))
    (hF : ∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
      finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
        (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m))
      ((timeMeasure T).prod P)) :
    finiteGroupCost P c₁ c₂ T m α X =
      (1 / (N : ℝ)) * (∑ n : Fin N, ∫ p, (1 / 2) * (α p.1 p.2 m n) ^ 2
        ∂((timeMeasure T).prod P)) +
        finiteGroupStateCost P c₁ c₂ T m X := by
  simp only [finiteGroupCost_apply, finiteGroupStateCost_apply, finiteRunningCost_apply]
  have hsum : (∑ n : Fin N, ∫ p,
      ((1 / 2) * (α p.1 p.2 m n) ^ 2 +
        finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m))
      ∂((timeMeasure T).prod P)) =
      (∑ n : Fin N, ∫ p, (1 / 2) * (α p.1 p.2 m n) ^ 2 ∂((timeMeasure T).prod P)) +
      (∑ n : Fin N, ∫ p,
        finiteRunningStateCost c₁ c₂ (X p.1 p.2 m n)
          (globalEmpMean (X p.1 p.2)) (groupEmpMean (X p.1 p.2) m)
        ∂((timeMeasure T).prod P)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ integral_add (hα n) (hF n)
  rw [hsum]
  ring

/-- Group-level unilateral deviation of strategy profile `α` replacing group `m`'s controls by
`β`. -/
def groupDeviate {M N : ℕ} {A : Type*} (α : Fin M → Fin N → A) (m : Fin M) (β : Fin N → A) :
    Fin M → Fin N → A :=
  fun m' n ↦ if m' = m then β n else α m' n

/-- Definitional unfolding of `groupDeviate`. -/
theorem groupDeviate_def {M N : ℕ} {A : Type*} (α : Fin M → Fin N → A) (m : Fin M)
    (β : Fin N → A) :
    groupDeviate α m β = fun m' n ↦ if m' = m then β n else α m' n := by rfl

/-- Pointwise evaluation of `groupDeviate`. -/
@[simp, grind =]
theorem groupDeviate_apply {M N : ℕ} {A : Type*} (α : Fin M → Fin N → A) (m : Fin M)
    (β : Fin N → A) (m' : Fin M) (n : Fin N) :
    groupDeviate α m β m' n = if m' = m then β n else α m' n := by rfl

/-- Group-level Nash equilibrium predicate for a finite-player control profile `α` relative to a
control-to-state map `stateOf` and admissible deviation class `Adm`. -/
def IsGroupNashEquilibrium {Ω : Type*} {M N : ℕ} {Ctrl State : Type*}
    (J : Fin M → Ctrl → State → ℝ) (stateOf : Ctrl → State)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (profile : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → Ctrl)
    (α : Fin M → Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
    J m (profile α) (stateOf (profile α)) ≤
      J m (profile (groupDeviate α m β)) (stateOf (profile (groupDeviate α m β)))

/-- Definitional unfolding of `IsGroupNashEquilibrium`. -/
theorem isGroupNashEquilibrium_def {Ω : Type*} {M N : ℕ} {Ctrl State : Type*}
    (J : Fin M → Ctrl → State → ℝ) (stateOf : Ctrl → State)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (profile : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → Ctrl)
    (α : Fin M → Fin N → ℝ≥0 → Ω → ℝ) :
    IsGroupNashEquilibrium J stateOf Adm profile α =
      (∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
        J m (profile α) (stateOf (profile α)) ≤
          J m (profile (groupDeviate α m β)) (stateOf (profile (groupDeviate α m β)))) := by rfl

/-- Group-level $\varepsilon$-Nash equilibrium predicate: unilateral group deviations cannot
improve a group's cost by more than $\varepsilon$. -/
def IsEpsNashEquilibrium {Ω : Type*} {M N : ℕ} {Ctrl State : Type*}
    (ε : ℝ) (J : Fin M → Ctrl → State → ℝ) (stateOf : Ctrl → State)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (profile : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → Ctrl)
    (α : Fin M → Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
    J m (profile α) (stateOf (profile α)) - ε <
      J m (profile (groupDeviate α m β)) (stateOf (profile (groupDeviate α m β)))

/-- Definitional unfolding of `IsEpsNashEquilibrium`. -/
theorem isEpsNashEquilibrium_def {Ω : Type*} {M N : ℕ} {Ctrl State : Type*}
    (ε : ℝ) (J : Fin M → Ctrl → State → ℝ) (stateOf : Ctrl → State)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (profile : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → Ctrl)
    (α : Fin M → Fin N → ℝ≥0 → Ω → ℝ) :
    IsEpsNashEquilibrium ε J stateOf Adm profile α =
      (∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
        J m (profile α) (stateOf (profile α)) - ε <
          J m (profile (groupDeviate α m β)) (stateOf (profile (groupDeviate α m β)))) := by rfl

/-- Algebraic reduction step from state-cost approximation (`|ΔF| < ε/2`), finite-player Nash
optimality, and equilibrium-cost approximation (`|J(α^∞) - J(α̂)| < ε/2`) to the strict
$\varepsilon$-Nash inequality for `finiteGroupCost`. -/
theorem finiteGroupCost_gt_sub_eps_of_approx_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M N : ℕ} (c₁ c₂ ε : ℝ) (T : ℝ≥0)
    (m : Fin M) (αInfty αHat β : ℝ≥0 → Ω → Fin M → Fin N → ℝ)
    (XInftyDev XHatDev XHat XInfty : ℝ≥0 → Ω → Fin M → Fin N → ℝ)
    (hInftyDev_int :
      (∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        (1 / 2) * (groupDeviate (αInfty p.1 p.2) m (β p.1 p.2 m) m n) ^ 2)
        ((timeMeasure T).prod P)) ∧
      (∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        finiteRunningStateCost c₁ c₂ (XInftyDev p.1 p.2 m n)
          (globalEmpMean (XInftyDev p.1 p.2)) (groupEmpMean (XInftyDev p.1 p.2) m))
        ((timeMeasure T).prod P)))
    (hHatDev_int :
      (∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        (1 / 2) * (groupDeviate (αHat p.1 p.2) m (β p.1 p.2 m) m n) ^ 2)
        ((timeMeasure T).prod P)) ∧
      (∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        finiteRunningStateCost c₁ c₂ (XHatDev p.1 p.2 m n)
          (globalEmpMean (XHatDev p.1 p.2)) (groupEmpMean (XHatDev p.1 p.2) m))
        ((timeMeasure T).prod P)))
    (hineq1 : |finiteGroupStateCost P c₁ c₂ T m XInftyDev -
        finiteGroupStateCost P c₁ c₂ T m XHatDev| < ε / 2)
    (hnash : finiteGroupCost P c₁ c₂ T m αHat XHat ≤
      finiteGroupCost P c₁ c₂ T m
        (fun t ω ↦ groupDeviate (αHat t ω) m (β t ω m)) XHatDev)
    (hineq2 : |finiteGroupCost P c₁ c₂ T m αInfty XInfty -
        finiteGroupCost P c₁ c₂ T m αHat XHat| < ε / 2) :
    finiteGroupCost P c₁ c₂ T m αInfty XInfty - ε <
      finiteGroupCost P c₁ c₂ T m
        (fun t ω ↦ groupDeviate (αInfty t ω) m (β t ω m)) XInftyDev := by
  have h1 : finiteGroupCost P c₁ c₂ T m
        (fun t ω ↦ groupDeviate (αInfty t ω) m (β t ω m)) XInftyDev -
      finiteGroupCost P c₁ c₂ T m
        (fun t ω ↦ groupDeviate (αHat t ω) m (β t ω m)) XHatDev =
      finiteGroupStateCost P c₁ c₂ T m XInftyDev -
        finiteGroupStateCost P c₁ c₂ T m XHatDev := by
    rw [finiteGroupCost_eq_control_add_state P c₁ c₂ T m hInftyDev_int.1 hInftyDev_int.2,
      finiteGroupCost_eq_control_add_state P c₁ c₂ T m hHatDev_int.1 hHatDev_int.2]
    have hctrl :
        (∑ n : Fin N, ∫ p, (1 / 2) *
          (groupDeviate (αInfty p.1 p.2) m (β p.1 p.2 m) m n) ^ 2
          ∂((timeMeasure T).prod P)) =
        (∑ n : Fin N, ∫ p, (1 / 2) *
          (groupDeviate (αHat p.1 p.2) m (β p.1 p.2 m) m n) ^ 2
          ∂((timeMeasure T).prod P)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    have hctrl' :
        (1 / (N : ℝ)) * (∑ n : Fin N, ∫ p, (1 / 2) *
          (groupDeviate (αInfty p.1 p.2) m (β p.1 p.2 m) m n) ^ 2
          ∂((timeMeasure T).prod P)) =
        (1 / (N : ℝ)) * (∑ n : Fin N, ∫ p, (1 / 2) *
          (groupDeviate (αHat p.1 p.2) m (β p.1 p.2 m) m n) ^ 2
          ∂((timeMeasure T).prod P)) :=
      congrArg ((1 / (N : ℝ)) * ·) hctrl
    linarith [hctrl']
  have hdiff1 : finiteGroupCost P c₁ c₂ T m
      (fun t ω ↦ groupDeviate (αHat t ω) m (β t ω m)) XHatDev - ε / 2 <
      finiteGroupCost P c₁ c₂ T m
        (fun t ω ↦ groupDeviate (αInfty t ω) m (β t ω m)) XInftyDev := by
    linarith [(abs_lt.mp hineq1).1]
  have hdiff2 : finiteGroupCost P c₁ c₂ T m αInfty XInfty - ε / 2 <
      finiteGroupCost P c₁ c₂ T m αHat XHat := by
    linarith [(abs_lt.mp hineq2).2]
  linarith

/-- General abstract $\varepsilon$-Nash reduction theorem: if the unilateral deviation state-cost
approximation error is strictly less than $\varepsilon / 2$, `αHat` is a finite-player group
Nash equilibrium, and the equilibrium value discrepancy is strictly less than $\varepsilon / 2$,
then `αInfty` is an $\varepsilon$-Nash equilibrium. -/
theorem isEpsNash_of_approx_bounds
    {Ω : Type*} {M N : ℕ} {Ctrl State : Type*}
    (ε : ℝ) (J : Fin M → Ctrl → State → ℝ) (stateOf : Ctrl → State)
    (Fcost : Fin M → State → ℝ) (Kcost : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → ℝ)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (profile : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → Ctrl)
    (αInfty αHat : Fin M → Fin N → ℝ≥0 → Ω → ℝ)
    (hdecomp : ∀ m : Fin M, ∀ α : Fin M → Fin N → ℝ≥0 → Ω → ℝ,
      J m (profile α) (stateOf (profile α)) = Kcost m (α m) + Fcost m (stateOf (profile α)))
    (hineq1 : ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
      |Fcost m (stateOf (profile (groupDeviate αInfty m β))) -
        Fcost m (stateOf (profile (groupDeviate αHat m β)))| < ε / 2)
    (hnash : IsGroupNashEquilibrium J stateOf Adm profile αHat)
    (hineq2 : ∀ m : Fin M,
      |J m (profile αInfty) (stateOf (profile αInfty)) -
        J m (profile αHat) (stateOf (profile αHat))| < ε / 2) :
    IsEpsNashEquilibrium ε J stateOf Adm profile αInfty := by
  intro m β hβ
  have hd1 := hdecomp m (groupDeviate αInfty m β)
  have hd2 := hdecomp m (groupDeviate αHat m β)
  have hgroup_eq : groupDeviate αInfty m β m = groupDeviate αHat m β m := by ext n t ω; simp
  have hF := (abs_lt.mp (hineq1 m β hβ)).1
  have hJ := (abs_lt.mp (hineq2 m)).2
  have hN := hnash m β hβ
  rw [hgroup_eq] at hd1
  linarith

/-- Concrete $\varepsilon$-Nash reduction theorem directly for `finiteGroupCost` and
`finiteGroupStateCost` (without abstract cost functionals): if admissible deviation controls and
deviated state costs are product-integrable, the deviation state-cost discrepancy is strictly below
$\varepsilon / 2$, `αHat` is a finite-player group Nash equilibrium for
`finiteGroupCost`, and the equilibrium value discrepancy is strictly below $\varepsilon / 2$,
then `αInfty` is an $\varepsilon$-Nash equilibrium for `finiteGroupCost`. -/
theorem isEpsNash_finiteGroupCost_of_approx_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M N : ℕ} (c₁ c₂ ε : ℝ) (T : ℝ≥0)
    (stateOf : (Fin M → Fin N → ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → Fin M → Fin N → ℝ)
    (Adm : Fin M → (Fin N → ℝ≥0 → Ω → ℝ) → Prop)
    (αInfty αHat : Fin M → Fin N → ℝ≥0 → Ω → ℝ)
    (hβ_int : ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
      ∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2) * (β n p.1 p.2) ^ 2)
        ((timeMeasure T).prod P))
    (hXInftyDev_int : ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
      ∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        finiteRunningStateCost c₁ c₂
          (stateOf (groupDeviate αInfty m β) p.1 p.2 m n)
          (globalEmpMean (stateOf (groupDeviate αInfty m β) p.1 p.2))
          (groupEmpMean (stateOf (groupDeviate αInfty m β) p.1 p.2) m))
        ((timeMeasure T).prod P))
    (hXHatDev_int : ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
      ∀ n : Fin N, Integrable (fun p : ℝ≥0 × Ω ↦
        finiteRunningStateCost c₁ c₂
          (stateOf (groupDeviate αHat m β) p.1 p.2 m n)
          (globalEmpMean (stateOf (groupDeviate αHat m β) p.1 p.2))
          (groupEmpMean (stateOf (groupDeviate αHat m β) p.1 p.2) m))
        ((timeMeasure T).prod P))
    (hineq1 : ∀ m : Fin M, ∀ β : Fin N → ℝ≥0 → Ω → ℝ, Adm m β →
      |finiteGroupStateCost P c₁ c₂ T m (stateOf (groupDeviate αInfty m β)) -
        finiteGroupStateCost P c₁ c₂ T m (stateOf (groupDeviate αHat m β))| < ε / 2)
    (hnash : IsGroupNashEquilibrium
      (fun m u X ↦ finiteGroupCost P c₁ c₂ T m (fun t ω m' n ↦ u m' n t ω) X)
      stateOf Adm id αHat)
    (hineq2 : ∀ m : Fin M,
      |finiteGroupCost P c₁ c₂ T m (fun t ω m' n ↦ αInfty m' n t ω) (stateOf αInfty) -
        finiteGroupCost P c₁ c₂ T m (fun t ω m' n ↦ αHat m' n t ω) (stateOf αHat)| < ε / 2) :
    IsEpsNashEquilibrium ε
      (fun m u X ↦ finiteGroupCost P c₁ c₂ T m (fun t ω m' n ↦ u m' n t ω) X)
      stateOf Adm id αInfty := by
  intro m β hβ
  dsimp only [id_eq]
  have hdev_eq (u : Fin M → Fin N → ℝ≥0 → Ω → ℝ) :
      (fun t ω m' n ↦ groupDeviate u m β m' n t ω) =
      fun t ω ↦ groupDeviate (fun m' n ↦ u m' n t ω) m (fun n ↦ β n t ω) := by
    ext t ω m' n
    by_cases hm' : m' = m <;> simp [groupDeviate_apply, hm']
  have hβ_dev (u : Fin M → Fin N → ℝ≥0 → Ω → ℝ) (n : Fin N) :
      Integrable (fun p : ℝ≥0 × Ω ↦
        (1 / 2) * (groupDeviate (fun m' n' ↦ u m' n' p.1 p.2) m (fun n' ↦ β n' p.1 p.2) m n) ^ 2)
        ((timeMeasure T).prod P) := by
    simpa [groupDeviate_apply] using hβ_int m β hβ n
  have hnash_m := hnash m β hβ
  dsimp only [id_eq] at hnash_m
  rw [hdev_eq αHat] at hnash_m
  rw [hdev_eq αInfty]
  exact finiteGroupCost_gt_sub_eps_of_approx_bounds P c₁ c₂ ε T m
    (fun t ω m' n ↦ αInfty m' n t ω) (fun t ω m' n ↦ αHat m' n t ω)
    (fun t ω _ n ↦ β n t ω)
    (stateOf (groupDeviate αInfty m β)) (stateOf (groupDeviate αHat m β))
    (stateOf αHat) (stateOf αInfty)
    ⟨hβ_dev αInfty, hXInftyDev_int m β hβ⟩
    ⟨hβ_dev αHat, hXHatDev_int m β hβ⟩
    (hineq1 m β hβ) hnash_m (hineq2 m)

private theorem memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_real s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem multiWiener22_coord_ito (j : Fin 2 × Fin 2) :
    IsMultiItoProcess (multiWienerFiltration (Fin 2 × Fin 2))
      (multiWienerCoord (κ := Fin 2 × Fin 2)) (multiWienerMeasure (Fin 2 × Fin 2))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 × Fin 2) k)
      (multiWienerCoord (κ := Fin 2 × Fin 2) j) 0 0
      (fun k _ _ ↦ if k = j then 1 else 0) := by
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  let ℱ := multiWienerFiltration (Fin 2 × Fin 2)
  let W := multiWienerCoord (κ := Fin 2 × Fin 2)
  let hW := fun k : Fin 2 × Fin 2 ↦
    isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 × Fin 2) k
  have hW_cont : ∀ k : Fin 2 × Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hW_lp (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2 × Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred : IsStronglyPredictable ℱ (W j) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable)
      (continuous_multiWienerCoord j)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, MemLp.zero, hW_pred, hW_cont j, hW_lp, hbi_const 0,
    fun k ↦ by by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte] <;> exact hbi_const _,
    fun t ↦ ?_⟩
  filter_upwards [((hW j).itoIntegral_one_indist (hW_cont j)).ae_eq_eval t,
    ae_all_iff.mpr fun k ↦ ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t] with
    ω h1 h0
  have hsum : (∑ k : Fin 2 × Fin 2,
      (hW k).itoIntegral (fun _ _ ↦ if k = j then (1 : ℝ) else 0) t ω) = W j t ω := by
    rw [Finset.sum_eq_single j]
    · have h1' : (hW j).itoIntegral (fun _ _ ↦ 1) t ω = W j t ω := h1
      have hf' : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2 × Fin 2)) ↦
          if j = j then (1 : ℝ) else 0) = fun _ _ ↦ 1 := by
        ext; simp
      rw [hf']
      exact h1'
    · intro k _ hkj
      have hf' : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2 × Fin 2)) ↦
          if k = j then (1 : ℝ) else 0) = 0 := by
        ext; simp [hkj]
      rw [hf']
      exact h0 k
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  simp only [Pi.zero_apply, integral_zero, add_zero, zero_add, hsum]
  rfl

private theorem multiWiener22_integral_sq_lin (a : ℝ) (c : Fin 2 × Fin 2 → ℝ) (t : ℝ≥0) :
    ∫ ω, (a + ∑ j : Fin 2 × Fin 2, c j * multiWienerCoord (κ := Fin 2 × Fin 2) j t ω) ^ 2
        ∂(multiWienerMeasure (Fin 2 × Fin 2)) =
      a ^ 2 + (t : ℝ) * ∑ j : Fin 2 × Fin 2, (c j) ^ 2 := by
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  let W := multiWienerCoord (κ := Fin 2 × Fin 2)
  have hW_cont : ∀ k : Fin 2 × Fin 2, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hW_lp (j : Fin 2 × Fin 2) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2 × Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_mean (j : Fin 2 × Fin 2) : ∫ ω, W j t ω ∂P = 0 := by
    simpa using (multiWiener22_coord_ito j).integral_eq hW_cont t
  have hW_cov (j k : Fin 2 × Fin 2) :
      ∫ ω, W j t ω * W k t ω ∂P = if j = k then (t : ℝ) else 0 := by
    have hibp := (multiWiener22_coord_ito j).integral_mul_sub_eq hW_cont
      isCrossOrthogonalBrownian_multiWienerCoord (multiWiener22_coord_ito k) t
    have hsum_ind : (∑ l : Fin 2 × Fin 2,
        (if l = j then (1 : ℝ) else 0) * (if l = k then 1 else 0)) =
        if j = k then 1 else 0 := by
      rw [Finset.sum_eq_single j]
      · by_cases hjk : j = k <;> simp [hjk]
      · intro l _ hlj
        simp [hlj]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have huniv : ((timeMeasure t).prod P) Set.univ = t := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
    simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero, add_zero, zero_add,
      hsum_ind] at hibp
    rw [hibp, integral_const, smul_eq_mul, Measure.real, huniv, ENNReal.coe_toReal]
    split_ifs <;> ring
  let S : MultiWienerSpace (Fin 2 × Fin 2) → ℝ := fun ω ↦ ∑ j : Fin 2 × Fin 2, c j * W j t ω
  have hS_lp : MemLp S 2 P :=
    memLp_finset_sum_real Finset.univ fun j _ ↦ (hW_lp j).const_mul (c j)
  have hS_int : Integrable S P := hS_lp.integrable one_le_two
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := hS_lp.integrable_sq
  have hexpand : (fun ω ↦ (a + S ω) ^ 2) = fun ω ↦ (a ^ 2 + 2 * a * S ω) + (S ω) ^ 2 := by
    ext ω; ring
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    simp only [S]
    rw [integral_finset_sum_real _ fun j _ ↦ ((hW_lp j).integrable one_le_two).const_mul (c j)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hW_mean j, mul_zero]
  have hS_sq : ∫ ω, (S ω) ^ 2 ∂P = (t : ℝ) * ∑ j : Fin 2 × Fin 2, (c j) ^ 2 := by
    have hsq_eq : (fun ω ↦ (S ω) ^ 2) =
        fun ω ↦ ∑ j : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2,
          (c j * c k) * (W j t ω * W k t ω) := by
      ext ω
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hprod_int (j k : Fin 2 × Fin 2) :
        Integrable (fun ω ↦ (c j * c k) * (W j t ω * W k t ω)) P :=
      ((hW_lp j).integrable_mul (hW_lp k)).const_mul (c j * c k)
    rw [hsq_eq, integral_finset_sum_real _ fun j _ ↦
      integrable_finset_sum_real _ fun k _ ↦ hprod_int j k]
    calc (∑ j : Fin 2 × Fin 2, ∫ ω, ∑ k : Fin 2 × Fin 2,
            (c j * c k) * (W j t ω * W k t ω) ∂P)
        = ∑ j : Fin 2 × Fin 2, ∑ k : Fin 2 × Fin 2,
            (c j * c k) * (if j = k then (t : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finset_sum_real _ fun k _ ↦ hprod_int j k]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, hW_cov j k]
      _ = (t : ℝ) * ∑ j : Fin 2 × Fin 2, (c j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; ring
          · intro k _ hkj
            simp [hkj.symm]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
  change ∫ ω, (a + S ω) ^ 2 ∂P = _
  rw [hexpand,
    integral_add (f := fun ω ↦ a ^ 2 + 2 * a * S ω) (g := fun ω ↦ (S ω) ^ 2)
      ((integrable_const _).add (hS_int.const_mul (2 * a))) hS_sq_int,
    integral_add (f := fun _ ↦ a ^ 2) (g := fun ω ↦ 2 * a * S ω)
      (integrable_const _) (hS_int.const_mul (2 * a)),
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, hS_mean, mul_zero, add_zero, hS_sq]

private def witnessStateOf
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2 × Fin 2)) (m n : Fin 2) : ℝ :=
  (∫ s in Set.Ioc (0 : ℝ≥0) t, u m n s ω ∂nnvolume) +
    (1 / 4 : ℝ) * multiWienerCoord (κ := Fin 2 × Fin 2) (m, n) t ω

private def witnessDrift
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (s : ℝ) (m' n' : Fin 2) : ℝ :=
  ∫ r in (0 : ℝ)..s, u m' n' r.toNNReal (fun _ _ ↦ 0)

private def witnessTermF
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (m n : Fin 2) (s : ℝ) : ℝ :=
  (1 / 2) * ((globalEmpMean (witnessDrift u s) - witnessDrift u s m n) ^ 2 +
    (groupEmpMean (witnessDrift u s) m) ^ 2 + (5 / 64 : ℝ) * s)

private theorem witnessDrift_continuous
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0))) (m' n' : Fin 2) :
    Continuous (fun s : ℝ ↦ witnessDrift u s m' n') :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ ((hu m' n').comp continuous_real_toNNReal).intervalIntegrable a b) 0

private theorem witnessTermF_continuous
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0))) (m n : Fin 2) :
    Continuous (witnessTermF u m n) := by
  have hd := witnessDrift_continuous u hu
  unfold witnessTermF
  simp only [globalEmpMean_apply, groupEmpMean_apply, Fin.sum_univ_two]
  exact continuous_const.mul (((((continuous_const.mul
    (((hd 0 0).add (hd 0 1)).add ((hd 1 0).add (hd 1 1)))).sub (hd m n)).pow 2).add
    ((continuous_const.mul ((hd m 0).add (hd m 1))).pow 2)).add
    (continuous_const.mul continuous_id))

private theorem witness_integral_Ioc_eq
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0)) ∧
      ∀ t : ℝ≥0, ∀ ω, u m' n' t ω = u m' n' t (fun _ _ ↦ 0))
    (m n : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2 × Fin 2)) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, u m n s ω ∂nnvolume = witnessDrift u (t : ℝ) m n := by
  rw [← timeMeasure_eq_nnvolume_restrict, integral_timeMeasure_eq_setIntegral,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  exact intervalIntegral.integral_congr fun r _ ↦ (hu m n).2 r.toNNReal ω

private theorem witness_brownianIntegrable
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0)) ∧
      ∀ t : ℝ≥0, ∀ ω, u m' n' t ω = u m' n' t (fun _ _ ↦ 0))
    (m n : Fin 2) :
    BrownianIntegrable (multiWienerFiltration (Fin 2 × Fin 2))
      (multiWienerMeasure (Fin 2 × Fin 2)) (u m n) := by
  refine brownianIntegrable_of_local_bound ?_ fun T ↦ ?_
  · refine StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ ?_) (fun ω ↦ ?_)
    · have heq : u m n t = fun _ ↦ u m n t (fun _ _ ↦ 0) := funext fun ω ↦ (hu m n).2 t ω
      rw [heq]
      exact stronglyMeasurable_const
    · have heq : (fun t ↦ u m n t ω) = fun t ↦ u m n t (fun _ _ ↦ 0) :=
        funext fun t ↦ (hu m n).2 t ω
      rw [heq]
      exact (hu m n).1
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ≥0) T) (hu m n).1.continuousOn
    refine ⟨C, fun t ht ω ↦ ?_⟩
    rw [(hu m n).2 t ω]
    exact hC t ⟨zero_le, ht⟩

private theorem witnessStateOf_isMultiItoProcess
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0)) ∧
      ∀ t : ℝ≥0, ∀ ω, u m' n' t ω = u m' n' t (fun _ _ ↦ 0))
    (m n : Fin 2) :
    IsMultiItoProcess (multiWienerFiltration (Fin 2 × Fin 2))
      (multiWienerCoord (κ := Fin 2 × Fin 2)) (multiWienerMeasure (Fin 2 × Fin 2))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 × Fin 2) k)
      (fun t ω ↦ witnessStateOf u t ω m n) 0 (u m n)
      (fun j _ _ ↦ if j = (m, n) then (1 / 4 : ℝ) else 0) := by
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  let ℱ := multiWienerFiltration (Fin 2 × Fin 2)
  let W := multiWienerCoord (κ := Fin 2 × Fin 2)
  let hW := fun k : Fin 2 × Fin 2 ↦
    isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 × Fin 2) k
  have hW_cont : ∀ k : Fin 2 × Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hW_lp (t : ℝ≥0) : MemLp (W (m, n) t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2 × Fin 2) (m, n) (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred : IsStronglyPredictable ℱ (W (m, n)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord (m, n) t).stronglyMeasurable)
      (continuous_multiWienerCoord (m, n))
  have hφ_cont : Continuous (fun t : ℝ≥0 ↦ witnessDrift u (t : ℝ) m n) :=
    (witnessDrift_continuous u (fun m' n' ↦ (hu m' n').1) m n).comp NNReal.continuous_coe
  have hst_eq : (fun (t : ℝ≥0) ω ↦ witnessStateOf u t ω m n) =
      fun (t : ℝ≥0) ω ↦ witnessDrift u (t : ℝ) m n + (1 / 4 : ℝ) * W (m, n) t ω := by
    ext t ω; simp only [witnessStateOf, witness_integral_Ioc_eq u hu m n t ω]; rfl
  have hI_qtr : (hW (m, n)).itoIntegral (fun _ _ ↦ (1 / 4 : ℝ)) ≡ᵐ[P]
      fun t ω ↦ (1 / 4 : ℝ) * W (m, n) t ω := by
    filter_upwards [(hW (m, n)).itoIntegral_const_mul_indist (hW_cont (m, n)) (hbi_const 1)
        (1 / 4), (hW (m, n)).itoIntegral_one_indist (hW_cont (m, n))] with ω h1 h2 t
    have ha := h1 t
    simp only [mul_one] at ha
    exact ha.trans (congrArg ((1 / 4 : ℝ) * ·) (h2 t))
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, MemLp.zero, ?_, ?_, ?_, witness_brownianIntegrable u hu m n,
    fun j ↦ by by_cases hj : j = (m, n) <;> simp only [hj, ↓reduceIte] <;> exact hbi_const _,
    fun t ↦ ?_⟩
  · rw [hst_eq]
    exact (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ_cont)).add (hW_pred.const_mul (1 / 4))
  · refine .of_forall fun ω ↦ ?_
    simp only [witnessStateOf, witness_integral_Ioc_eq u hu m n _ ω]
    exact hφ_cont.add (continuous_const.mul (continuous_multiWienerCoord (m, n) ω))
  · intro t
    have heq : (fun ω ↦ witnessStateOf u t ω m n) =
        fun ω ↦ witnessDrift u (t : ℝ) m n + (1 / 4 : ℝ) * W (m, n) t ω :=
      funext fun ω ↦ by simp only [witnessStateOf, witness_integral_Ioc_eq u hu m n t ω]; rfl
    rw [heq]
    exact (memLp_const _).add ((hW_lp t).const_mul (1 / 4))
  · filter_upwards [hI_qtr.ae_eq_eval t,
      ae_all_iff.mpr fun j ↦ ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t] with
      ω h1 h0
    have hsum : (∑ j : Fin 2 × Fin 2,
        (hW j).itoIntegral (fun _ _ ↦ if j = (m, n) then (1 / 4 : ℝ) else 0) t ω) =
        (1 / 4 : ℝ) * W (m, n) t ω := by
      rw [Finset.sum_eq_single (m, n)]
      · have hf' : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2 × Fin 2)) ↦
            if (m, n) = (m, n) then (1 / 4 : ℝ) else 0) = fun _ _ ↦ 1 / 4 := by
          ext; simp
        rw [hf']
        exact h1
      · intro j _ hj
        have hf' : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2 × Fin 2)) ↦
            if j = (m, n) then (1 / 4 : ℝ) else 0) = 0 := by
          ext; simp [hj]
        rw [hf']
        exact h0 j
      · intro hmem
        exact absurd (Finset.mem_univ (m, n)) hmem
    simp only [witnessStateOf, Pi.zero_apply, zero_add, hsum]
    rfl

private theorem witnessStateOf_integrable
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0)) ∧
      ∀ t : ℝ≥0, ∀ ω, u m' n' t ω = u m' n' t (fun _ _ ↦ 0)) :
    (∀ m n : Fin 2, Integrable (fun p : ℝ≥0 × MultiWienerSpace (Fin 2 × Fin 2) ↦
        (1 / 2) * (u m n p.1 p.2) ^ 2)
      ((timeMeasure 1).prod (multiWienerMeasure (Fin 2 × Fin 2)))) ∧
    (∀ m n : Fin 2, Integrable (fun p : ℝ≥0 × MultiWienerSpace (Fin 2 × Fin 2) ↦
      finiteRunningStateCost 1 1 (witnessStateOf u p.1 p.2 m n)
        (globalEmpMean (witnessStateOf u p.1 p.2)) (groupEmpMean (witnessStateOf u p.1 p.2) m))
      ((timeMeasure 1).prod (multiWienerMeasure (Fin 2 × Fin 2)))) := by
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  have hW_cont : ∀ k : Fin 2 × Fin 2, ∀ᵐ ω ∂P,
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2 × Fin 2) k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  refine ⟨fun m n ↦
    ((TauCeti.BrownianIntegrable.memLp_timeMeasure (witness_brownianIntegrable u hu m n)
      1).integrable_sq).const_mul (1 / 2), fun m n ↦ ?_⟩
  have hZ_lp (m' n' : Fin 2) :
      MemLp (fun p : ℝ≥0 × MultiWienerSpace (Fin 2 × Fin 2) ↦ witnessStateOf u p.1 p.2 m' n')
        2 ((timeMeasure 1).prod P) :=
    (witnessStateOf_isMultiItoProcess u hu m' n').memLp_timeMeasure hW_cont 1
  have hglob_lp :
      MemLp (fun p : ℝ≥0 × MultiWienerSpace (Fin 2 × Fin 2) ↦
        globalEmpMean (witnessStateOf u p.1 p.2)) 2 ((timeMeasure 1).prod P) := by
    simp only [globalEmpMean_apply]
    exact (memLp_finset_sum_real Finset.univ fun m' _ ↦
      memLp_finset_sum_real Finset.univ fun n' _ ↦ hZ_lp m' n').const_mul _
  have hgrp_lp :
      MemLp (fun p : ℝ≥0 × MultiWienerSpace (Fin 2 × Fin 2) ↦
        groupEmpMean (witnessStateOf u p.1 p.2) m) 2 ((timeMeasure 1).prod P) := by
    simp only [groupEmpMean_apply]
    exact (memLp_finset_sum_real Finset.univ fun n' _ ↦ hZ_lp m n').const_mul _
  simp only [finiteRunningStateCost_apply, one_mul]
  exact ((hglob_lp.sub (hZ_lp m n)).integrable_sq.add hgrp_lp.integrable_sq).const_mul (1 / 2)

private theorem witnessStateOf_stateCost_eq
    (u : Fin 2 → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2 × Fin 2) → ℝ)
    (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t (fun _ _ ↦ 0)) ∧
      ∀ t : ℝ≥0, ∀ ω, u m' n' t ω = u m' n' t (fun _ _ ↦ 0)) (m : Fin 2) :
    finiteGroupStateCost (multiWienerMeasure (Fin 2 × Fin 2)) 1 1 1 m (witnessStateOf u) =
      (1 / (2 : ℝ)) * ∑ n : Fin 2, ∫ s in (0 : ℝ)..1, witnessTermF u m n s := by
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  let W := multiWienerCoord (κ := Fin 2 × Fin 2)
  have hW_lp (j : Fin 2 × Fin 2) (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2 × Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  rw [finiteGroupStateCost_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_prod _ ((witnessStateOf_integrable u hu).2 m n),
    integral_timeMeasure_eq_setIntegral, NNReal.coe_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  let t : ℝ≥0 := s.toNNReal
  have ht_coe : (t : ℝ) = s := Real.coe_toNNReal s hs.1
  have hsplit1 (ω : MultiWienerSpace (Fin 2 × Fin 2)) :
      globalEmpMean (witnessStateOf u t ω) - witnessStateOf u t ω m n =
        (globalEmpMean (witnessDrift u s) - witnessDrift u s m n) +
          ∑ j : Fin 2 × Fin 2, (if j = (m, n) then (-3 / 16 : ℝ) else 1 / 16) * W j t ω := by
    fin_cases m <;> fin_cases n <;>
      · simp only [globalEmpMean_apply, witnessStateOf, witness_integral_Ioc_eq u hu, ht_coe,
          Fin.sum_univ_two, Fintype.sum_prod_type]
        norm_num
        ring
  have hsplit2 (ω : MultiWienerSpace (Fin 2 × Fin 2)) :
      groupEmpMean (witnessStateOf u t ω) m =
        groupEmpMean (witnessDrift u s) m +
          ∑ j : Fin 2 × Fin 2, (if j.1 = m then (1 / 8 : ℝ) else 0) * W j t ω := by
    fin_cases m <;>
      · simp only [groupEmpMean_apply, witnessStateOf, witness_integral_Ioc_eq u hu, ht_coe,
          Fin.sum_univ_two, Fintype.sum_prod_type]
        norm_num
        ring
  have hsq1_int :
      Integrable (fun ω ↦ (globalEmpMean (witnessStateOf u t ω) -
        witnessStateOf u t ω m n) ^ 2) P := by
    simp_rw [hsplit1]
    exact ((memLp_const _).add (memLp_finset_sum_real Finset.univ fun j _ ↦
      (hW_lp j t).const_mul _)).integrable_sq
  have hsq2_int : Integrable (fun ω ↦ (groupEmpMean (witnessStateOf u t ω) m) ^ 2) P := by
    simp_rw [hsplit2]
    exact ((memLp_const _).add (memLp_finset_sum_real Finset.univ fun j _ ↦
      (hW_lp j t).const_mul _)).integrable_sq
  have hsum_c1 : (∑ j : Fin 2 × Fin 2,
      (if j = (m, n) then (-3 / 16 : ℝ) else 1 / 16) ^ 2) = 3 / 64 := by
    fin_cases m <;> fin_cases n <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have hsum_c2 : (∑ j : Fin 2 × Fin 2,
      (if j.1 = m then (1 / 8 : ℝ) else 0) ^ 2) = 1 / 32 := by
    fin_cases m <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  change ∫ ω, finiteRunningStateCost 1 1 (witnessStateOf u t ω m n)
    (globalEmpMean (witnessStateOf u t ω)) (groupEmpMean (witnessStateOf u t ω) m) ∂P =
    witnessTermF u m n s
  simp only [finiteRunningStateCost_apply, one_mul]
  rw [integral_const_mul, integral_add hsq1_int hsq2_int]
  simp_rw [hsplit1, hsplit2]
  rw [multiWiener22_integral_sq_lin, multiWiener22_integral_sq_lin, hsum_c1, hsum_c2, ht_coe]
  dsimp only [witnessTermF]
  ring

/-- **Concrete non-degenerate Brownian intended-domain witness** for Appendix A.3 on
`MultiWienerSpace (Fin 2 × Fin 2)` (`M = 2`, `N = 2`, `c₁ = 1`, `c₂ = 1`, `ε = 1`, `T = 1`,
`σ = 1/4`): the coordinate Brownian motions are pairwise cross-orthogonal, the controlled state
trajectories `stateOf u` solve the genuine multi-Brownian Itô SDE
`dX^{m,n}_t = u^{m,n}_t dt + (1/4) dW^{m,n}_t` for `αHat`, `αInfty`, and every admissible
unilateral coalition deviation, `αHat` is a group Nash equilibrium directly for `finiteGroupCost`,
`αInfty` is a `1`-Nash equilibrium via `isEpsNash_finiteGroupCost_of_approx_bounds`,
`finiteGroupCost_eq_control_add_state` holds, and every group incurs strictly positive cost under
both profiles. -/
theorem epsilonNash_nondegenerate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : (Fin 2 × Fin 2) → ℝ≥0 → Ω → ℝ)
      (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
      (stateOf : (Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → Fin 2 → Fin 2 → ℝ)
      (Adm : Fin 2 → (Fin 2 → ℝ≥0 → Ω → ℝ) → Prop)
      (αInfty αHat : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      (∀ m n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ stateOf αHat t ω m n) 0 (αHat m n)
        (fun j _ _ ↦ if j = (m, n) then (1 / 4 : ℝ) else 0)) ∧
      (∀ m n, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ stateOf αInfty t ω m n) 0 (αInfty m n)
        (fun j _ _ ↦ if j = (m, n) then (1 / 4 : ℝ) else 0)) ∧
      (∀ m : Fin 2, Adm m (αHat m) ∧ Adm m (αInfty m)) ∧
      (∀ m : Fin 2,
        0 < finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αHat m' n t ω) (stateOf αHat) ∧
        0 < finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αInfty m' n t ω) (stateOf αInfty)) ∧
      (∀ m : Fin 2,
        finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αInfty m' n t ω) (stateOf αInfty) =
          (1 / (2 : ℝ)) * (∑ n : Fin 2, ∫ p, (1 / 2) * (αInfty m n p.1 p.2) ^ 2
            ∂((timeMeasure 1).prod P)) +
            finiteGroupStateCost P 1 1 1 m (stateOf αInfty)) ∧
      IsGroupNashEquilibrium
        (fun m u X ↦ finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ u m' n t ω) X)
        stateOf Adm id αHat ∧
      IsEpsNashEquilibrium 1
        (fun m u X ↦ finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ u m' n t ω) X)
        stateOf Adm id αInfty := by
  let Ω := MultiWienerSpace (Fin 2 × Fin 2)
  let P := multiWienerMeasure (Fin 2 × Fin 2)
  let ℱ := multiWienerFiltration (Fin 2 × Fin 2)
  let W := multiWienerCoord (κ := Fin 2 × Fin 2)
  let hW := fun j : Fin 2 × Fin 2 ↦
    isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 × Fin 2) j
  let ω₀ : Ω := fun _ _ ↦ 0
  have hnt : Nontrivial Ω :=
    ⟨ω₀, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f (0, 0) 0 0) h)⟩
  have hW_cont : ∀ j : Fin 2 × Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  let Adm : Fin 2 → (Fin 2 → ℝ≥0 → Ω → ℝ) → Prop :=
    fun _ β ↦ ∀ n : Fin 2,
      Continuous (fun t : ℝ≥0 ↦ β n t ω₀) ∧
        (∀ t : ℝ≥0, ∀ ω : Ω, β n t ω = β n t ω₀) ∧
        ∀ t : ℝ≥0, |β n t ω₀| ≤ 1
  let αHat : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun _ _ _ _ ↦ 0
  let αInfty : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun _ _ _ _ ↦ 1 / 4
  have hHat_adm : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ αHat m' n' t ω₀) ∧
      ∀ t : ℝ≥0, ∀ ω : Ω, αHat m' n' t ω = αHat m' n' t ω₀ :=
    fun _ _ ↦ ⟨continuous_const, fun _ _ ↦ rfl⟩
  have hInfty_adm : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ αInfty m' n' t ω₀) ∧
      ∀ t : ℝ≥0, ∀ ω : Ω, αInfty m' n' t ω = αInfty m' n' t ω₀ :=
    fun _ _ ↦ ⟨continuous_const, fun _ _ ↦ rfl⟩
  have hdev_adm (u : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ)
      (hu : ∀ m' n', Continuous (fun t : ℝ≥0 ↦ u m' n' t ω₀) ∧
        ∀ t : ℝ≥0, ∀ ω : Ω, u m' n' t ω = u m' n' t ω₀)
      (m : Fin 2) (β : Fin 2 → ℝ≥0 → Ω → ℝ) (hβ : Adm m β) :
      ∀ m' n', Continuous (fun t : ℝ≥0 ↦ groupDeviate u m β m' n' t ω₀) ∧
        ∀ t : ℝ≥0, ∀ ω : Ω, groupDeviate u m β m' n' t ω = groupDeviate u m β m' n' t ω₀ := by
    intro m' n'
    by_cases hm' : m' = m
    · subst hm'
      exact ⟨by simpa [groupDeviate_apply] using (hβ n').1,
        fun t ω ↦ by simp [groupDeviate_apply, (hβ n').2.1 t ω]⟩
    · exact ⟨by simpa [groupDeviate_apply, hm'] using (hu m' n').1,
        fun t ω ↦ by simp [groupDeviate_apply, hm', (hu m' n').2 t ω]⟩
  have hK_const (r : ℝ) :
      (1 / (2 : ℝ)) * (∑ _n : Fin 2, ∫ _p, (1 / 2) * r ^ 2 ∂((timeMeasure 1).prod P)) =
        (1 / 2) * r ^ 2 := by
    have huniv : ((timeMeasure 1).prod P) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
        ENNReal.coe_one]
    simp only [integral_const, smul_eq_mul, Measure.real, huniv, ENNReal.toReal_one, one_mul,
      Fin.sum_univ_two]
    ring
  have hFHat (m : Fin 2) : finiteGroupStateCost P 1 1 1 m (witnessStateOf αHat) = 5 / 256 := by
    rw [witnessStateOf_stateCost_eq αHat hHat_adm]
    have hterm (n : Fin 2) : ∫ s in (0 : ℝ)..1, witnessTermF αHat m n s = 5 / 256 := by
      have heq : witnessTermF αHat m n = fun s : ℝ ↦ (5 / 128 : ℝ) * s := by
        ext s
        simp [witnessTermF, witnessDrift, αHat, globalEmpMean_apply, groupEmpMean_apply]
        ring
      rw [heq, intervalIntegral.integral_const_mul]
      simpa using (by norm_num : (5 / 128 : ℝ) * ((1 ^ 2 - 0 ^ 2) / 2) = 5 / 256)
    simp only [hterm, Fin.sum_univ_two]
    norm_num
  have hJHat (m : Fin 2) :
      finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αHat m' n t ω) (witnessStateOf αHat) =
        5 / 256 := by
    have h := witnessStateOf_integrable αHat hHat_adm
    rw [finiteGroupCost_eq_control_add_state P 1 1 1 m (h.1 m) (h.2 m), hFHat m]
    simp [αHat]
  have hJInfty (m : Fin 2) :
      finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αInfty m' n t ω) (witnessStateOf αInfty) =
        5 / 256 + 1 / 24 := by
    have h := witnessStateOf_integrable αInfty hInfty_adm
    rw [finiteGroupCost_eq_control_add_state P 1 1 1 m (h.1 m) (h.2 m),
      witnessStateOf_stateCost_eq αInfty hInfty_adm]
    have hK : (1 / ((2 : ℕ) : ℝ)) * (∑ n : Fin 2, ∫ p, (1 / 2) * (αInfty m n p.1 p.2) ^ 2
        ∂((timeMeasure 1).prod P)) = 1 / 32 := by
      simpa only [αInfty, Nat.cast_ofNat] using (hK_const (1 / 4)).trans (by norm_num)
    have hterm (n : Fin 2) : ∫ s in (0 : ℝ)..1, witnessTermF αInfty m n s = 5 / 256 + 1 / 96 := by
      have heq : witnessTermF αInfty m n =
        fun s : ℝ ↦ (1 / 32 : ℝ) * s ^ 2 + (5 / 128 : ℝ) * s := by
        ext s
        simp [witnessTermF, witnessDrift, αInfty, globalEmpMean_apply, groupEmpMean_apply]
        ring
      rw [heq]
      dsimp only
      rw [intervalIntegral.integral_add
          (f := fun s : ℝ ↦ (1 / 32 : ℝ) * s ^ 2)
          (g := fun s : ℝ ↦ (5 / 128 : ℝ) * s)
          ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hK]
    simp only [hterm, Fin.sum_univ_two]
    norm_num
  have hnash : IsGroupNashEquilibrium
      (fun m u X ↦ finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ u m' n t ω) X)
      witnessStateOf Adm id αHat := by
    intro m β hβ
    dsimp only [id_eq]
    have hdev_c := hdev_adm αHat hHat_adm m β hβ
    have hdev_i := witnessStateOf_integrable (groupDeviate αHat m β) hdev_c
    rw [hJHat m, finiteGroupCost_eq_control_add_state P 1 1 1 m (hdev_i.1 m) (hdev_i.2 m),
      witnessStateOf_stateCost_eq (groupDeviate αHat m β) hdev_c]
    have hK_nn : 0 ≤ (1 / (2 : ℝ)) * (∑ n : Fin 2, ∫ p,
        (1 / 2) * (groupDeviate αHat m β m n p.1 p.2) ^ 2 ∂((timeMeasure 1).prod P)) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ ↦ ?_)
      exact integral_nonneg fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    have hF_ge : (5 / 256 : ℝ) ≤
        (1 / (2 : ℝ)) * ∑ n : Fin 2,
          ∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m n s := by
      have hterm_ge (n : Fin 2) :
          (5 / 256 : ℝ) ≤ ∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m n s := by
        have hbase : (5 / 256 : ℝ) = ∫ s in (0 : ℝ)..1, (5 / 128 : ℝ) * s := by
          rw [intervalIntegral.integral_const_mul]
          simpa using (by norm_num : (5 / 256 : ℝ) = (5 / 128 : ℝ) * ((1 ^ 2 - 0 ^ 2) / 2))
        rw [hbase]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
          ((witnessTermF_continuous _ (fun m' n' ↦ (hdev_c m' n').1) m n).intervalIntegrable 0 1)
          fun s _ ↦ ?_
        dsimp only [witnessTermF]
        nlinarith [sq_nonneg (globalEmpMean (witnessDrift (groupDeviate αHat m β) s) -
              witnessDrift (groupDeviate αHat m β) s m n),
            sq_nonneg (groupEmpMean (witnessDrift (groupDeviate αHat m β) s) m)]
      have hsum_ge := add_le_add (hterm_ge 0) (hterm_ge 1)
      simp only [Fin.sum_univ_two]
      linarith
    linarith
  have hineq1 : ∀ m : Fin 2, ∀ β : Fin 2 → ℝ≥0 → Ω → ℝ, Adm m β →
      |finiteGroupStateCost P 1 1 1 m (witnessStateOf (groupDeviate αInfty m β)) -
        finiteGroupStateCost P 1 1 1 m (witnessStateOf (groupDeviate αHat m β))| <
        (1 : ℝ) / 2 := by
    intro m β hβ
    have hdevI := hdev_adm αInfty hInfty_adm m β hβ
    have hdevH := hdev_adm αHat hHat_adm m β hβ
    rw [witnessStateOf_stateCost_eq (groupDeviate αInfty m β) hdevI,
      witnessStateOf_stateCost_eq (groupDeviate αHat m β) hdevH]
    let dB : Fin 2 → ℝ → ℝ := fun n s ↦ ∫ r in (0 : ℝ)..s, β n r.toNNReal ω₀
    have hdB_bound (n : Fin 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : |dB n s| ≤ 1 := by
      dsimp only [dB]
      have hint_b : IntervalIntegrable (fun r : ℝ ↦ β n r.toNNReal ω₀) volume 0 s :=
        ((hβ n).1.comp continuous_real_toNNReal).intervalIntegrable 0 s
      have hle := intervalIntegral.abs_integral_le_integral_abs
        (f := fun r : ℝ ↦ β n r.toNNReal ω₀) (μ := volume) hs0
      have hle2 : ∫ r in (0 : ℝ)..s, |β n r.toNNReal ω₀| ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs0 hint_b.abs intervalIntegrable_const
          fun r _ ↦ (hβ n).2.2 r.toNNReal
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle2
      linarith
    have hdiff_n (n : Fin 2) :
        |(∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αInfty m β) m n s) -
          (∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m n s)| ≤ 25 / 128 := by
      have hci :=
        (witnessTermF_continuous _ (fun m' n' ↦ (hdevI m' n').1) m n).intervalIntegrable
          (μ := volume) 0 1
      have hch :=
        (witnessTermF_continuous _ (fun m' n' ↦ (hdevH m' n').1) m n).intervalIntegrable
          (μ := volume) 0 1
      rw [← intervalIntegral.integral_sub hci hch]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |witnessTermF (groupDeviate αInfty m β) m n s -
            witnessTermF (groupDeviate αHat m β) m n s| ≤ 25 / 128 := by
        rintro s ⟨hs0, hs1⟩
        have hb0 : |dB 0 s| ≤ 1 := hdB_bound 0 hs0 hs1
        have hb1 : |dB 1 s| ≤ 1 := hdB_bound 1 hs0 hs1
        have hdiff_id :
            witnessTermF (groupDeviate αInfty m β) m n s -
              witnessTermF (groupDeviate αHat m β) m n s =
              (1 / 8) * s * (((dB 0 s + dB 1 s) / 4 - dB n s) + (1 / 16) * s) := by
          fin_cases m <;> fin_cases n <;>
            · simp only [witnessTermF, witnessDrift, globalEmpMean_apply, groupEmpMean_apply,
                groupDeviate_apply, Fin.sum_univ_two, αInfty, αHat, dB]
              norm_num
              ring
        rw [hdiff_id, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
          abs_of_nonneg hs0]
        have hlin : |((dB 0 s + dB 1 s) / 4 - dB n s) + (1 / 16) * s| ≤ 25 / 16 := by
          have hbn : |dB n s| ≤ 1 := by fin_cases n <;> assumption
          have htri : |((dB 0 s + dB 1 s) / 4 - dB n s) + (1 / 16) * s| ≤
              (|dB 0 s| + |dB 1 s|) / 4 + |dB n s| + (1 / 16) * s := by
            have h1 := abs_add_le ((dB 0 s + dB 1 s) / 4 - dB n s) ((1 / 16) * s)
            have h2 := abs_sub_le ((dB 0 s + dB 1 s) / 4) 0 (dB n s)
            simp only [sub_zero, zero_sub, abs_neg] at h2
            have h3 : |(dB 0 s + dB 1 s) / 4| ≤ (|dB 0 s| + |dB 1 s|) / 4 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
            rw [abs_of_nonneg (mul_nonneg (by norm_num) hs0)] at h1
            linarith
          linarith [hs1]
        nlinarith [abs_nonneg (((dB 0 s + dB 1 s) / 4 - dB n s) + (1 / 16) * s)]
      have hmono := intervalIntegral.integral_mono_on zero_le_one (hci.sub hch).abs
        intervalIntegrable_const hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
      exact hmono
    calc |(1 / (2 : ℝ)) *
            (∑ n : Fin 2, ∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αInfty m β) m n s) -
          (1 / (2 : ℝ)) *
            (∑ n : Fin 2, ∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m n s)|
        = (1 / 2) * |((∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αInfty m β) m 0 s) -
              (∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m 0 s)) +
            ((∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αInfty m β) m 1 s) -
              (∫ s in (0 : ℝ)..1, witnessTermF (groupDeviate αHat m β) m 1 s))| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 2
          simp only [Fin.sum_univ_two]
          ring
      _ ≤ (1 / 2) * ((25 / 128) + (25 / 128)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (abs_add_le _ _).trans (add_le_add (hdiff_n 0) (hdiff_n 1))
      _ < 1 / 2 := by norm_num
  have hineq2 : ∀ m : Fin 2,
      |finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αInfty m' n t ω) (witnessStateOf αInfty) -
        finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ αHat m' n t ω) (witnessStateOf αHat)| <
        (1 : ℝ) / 2 := by
    intro m
    rw [hJInfty m, hJHat m]
    norm_num
  have heps : IsEpsNashEquilibrium 1
      (fun m u X ↦ finiteGroupCost P 1 1 1 m (fun t ω m' n ↦ u m' n t ω) X)
      witnessStateOf Adm id αInfty := by
    refine isEpsNash_finiteGroupCost_of_approx_bounds P 1 1 1 1 witnessStateOf Adm αInfty αHat
      (fun m β hβ n ↦ ?_)
      (fun m β hβ n ↦
        (witnessStateOf_integrable (groupDeviate αInfty m β)
          (hdev_adm αInfty hInfty_adm m β hβ)).2 m n)
      (fun m β hβ n ↦
        (witnessStateOf_integrable (groupDeviate αHat m β)
          (hdev_adm αHat hHat_adm m β hβ)).2 m n)
      hineq1 hnash hineq2
    simpa [groupDeviate_apply] using
      (witnessStateOf_integrable (groupDeviate αHat m β)
        (hdev_adm αHat hHat_adm m β hβ)).1 m n
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, witnessStateOf, Adm, αInfty, αHat,
    hnt, hW_cont, isCrossOrthogonalBrownian_multiWienerCoord,
    witnessStateOf_isMultiItoProcess αHat hHat_adm,
    witnessStateOf_isMultiItoProcess αInfty hInfty_adm,
    fun _ ↦ ⟨fun _ ↦ ⟨continuous_const, fun _ _ ↦ rfl, fun _ ↦ by norm_num⟩,
      fun _ ↦ ⟨continuous_const, fun _ _ ↦ rfl, fun _ ↦ by norm_num⟩⟩,
    fun m ↦ ⟨by rw [hJHat m]; norm_num, by rw [hJInfty m]; norm_num⟩,
    fun m ↦ ?_, hnash, heps⟩
  have h := witnessStateOf_integrable αInfty hInfty_adm
  exact finiteGroupCost_eq_control_add_state P 1 1 1 m (h.1 m) (h.2 m)

end Papers.arxiv_2205_02330

end
end
