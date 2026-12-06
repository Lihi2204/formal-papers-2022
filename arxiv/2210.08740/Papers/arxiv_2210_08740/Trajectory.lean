module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08740.Model
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import PaperLib.Probability.MarkovChain.KernelInterop.MatrixKernelEquiv
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.Kernel.Reachability

/-!
# Canonical MDP Sample-Path Laws and Trajectory Ergodicity

Formalizes the canonical Markov chain trajectory space $(X_t, A_t)_{t \in \mathbb{N}}$, the
instantaneous cost random variables $C_t^\pi = c(X_t, A_t)$, their sample-path random-variable
CVaR/VaR bridges, the almost-sure sample-path Cesàro
ergodic theorem for pseudo-costs under both deterministic and randomized stationary policies,
and the sample-path expectation series characterization of performance
potentials for Li Xia and Peter W. Glynn, *"Risk-Sensitive Markov Decision
Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2210_08740.mdpStateLaw`: canonical state trajectory law on `ℕ → S` induced by
  `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2210_08740.mdpSAMatrix`,
  `Papers.arxiv_2210_08740.isStochasticMatrix_mdpSAMatrix`,
  `Papers.arxiv_2210_08740.isStationaryMeasure_policyStateActionOccupancy_mdpSAMatrix`:
  joint state-action transition matrix on `S × A`, its stochasticity, and stationarity of
  `policyStateActionOccupancy`.
- `Papers.arxiv_2210_08740.mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.isProbabilityMeasure_mdpStateLaw`,
  `Papers.arxiv_2210_08740.isProbabilityMeasure_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.hasLaw_cost_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.rvExpectedShortfall_cost_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.rvValueAtRisk_cost_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.tendsto_rvExpectedShortfall_cost_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.tendsto_cesaro_rvExpectedShortfall_cost_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.tendsto_rvValueAtRisk_cost_mdpStateActionLaw`: canonical joint
  state-action path law on `ℕ → S × A` and sample-path random-variable CVaR/VaR bridges and limits.
- `Papers.arxiv_2210_08740.ae_tendsto_cesaro_pseudoCost_deterministic`,
  `Papers.arxiv_2210_08740.ae_tendsto_cesaro_pseudoCost`: almost-sure sample-path Cesàro
  convergence in an ergodic MDP under deterministic and general randomized
  stationary policies.
- `Papers.arxiv_2210_08740.integral_pseudoCost_sub_mdpStateActionLaw`,
  `Papers.arxiv_2210_08740.tendsto_integral_sum_pseudoCost_sub_eq_pseudoPotential`: sample-path
  expectation bridge to matrix-power terms and infinite-horizon series characterization of
  `pseudoPotential`.

## Source correspondence

- Section 2 (`CVaR_MDP_v16.tex:290-360`): `mdpStateLaw`, `mdpSAMatrix`, `mdpStateActionLaw`,
  `hasLaw_cost_mdpStateActionLaw`, `rvExpectedShortfall_cost_mdpStateActionLaw`,
  `rvValueAtRisk_cost_mdpStateActionLaw`, `tendsto_rvExpectedShortfall_cost_mdpStateActionLaw`,
  `tendsto_cesaro_rvExpectedShortfall_cost_mdpStateActionLaw`,
  `tendsto_rvValueAtRisk_cost_mdpStateActionLaw`, `ae_tendsto_cesaro_pseudoCost_deterministic`,
  `ae_tendsto_cesaro_pseudoCost`.
- Section 3, Eq. (15) (`CVaR_MDP_v16.tex:524-531`):
  `integral_pseudoCost_sub_mdpStateActionLaw`,
  `tendsto_integral_sum_pseudoCost_sub_eq_pseudoPotential`.

## Formalization notes

In `tendsto_rvValueAtRisk_cost_mdpStateActionLaw` (corresponding to Eq. (2),
`CVaR_MDP_v16.tex:327-329`), the sharp quantile non-degeneracy hypothesis
$F^\pi(\mathrm{VaR}^\pi) > \alpha$ is required because discrete time-marginal $\mathrm{VaR}$ can
oscillate when $F^\pi(\mathrm{VaR}^\pi) = \alpha$ (see `Model.lean` and
`Papers.arxiv_2210_08740.counterexample_eq_VaR1` in `Witnesses.lean`). Time-marginal and
Cesàro $\mathrm{CVaR}$ limits use `ProbabilityTheory.rvExpectedShortfall` as in `Model.lean`.
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Canonical State and State-Action Trajectory Kernels and Laws -/

section TrajectoryDefs

variable {S A : Type*}

/-- Joint state-action transition matrix on `S × A` induced by an MDP kernel `P` and a
stationary randomized policy `π`: `(s, a) ↦ (s', a')` has probability `P s a s' * π s' a'`. -/
@[expose] noncomputable def mdpSAMatrix (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2

/-- Definitional equality for `Papers.arxiv_2210_08740.mdpSAMatrix`. -/
lemma mdpSAMatrix_def (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    mdpSAMatrix P π = Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_08740.mdpSAMatrix`. -/
@[simp, grind =]
lemma mdpSAMatrix_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ) (sa sa' : S × A) :
    mdpSAMatrix P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 :=
  rfl

/-- `mdpSAMatrix P π` is row-stochastic whenever `P` is an MDP transition kernel and `π` is a
row-stochastic policy matrix. -/
theorem isStochasticMatrix_mdpSAMatrix [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (mdpSAMatrix P π) := by
  refine ⟨fun sa sa' ↦ mul_nonneg (hP.nonneg sa.1 sa.2 sa'.1) (hπ.nonneg sa'.1 sa'.2),
    fun sa ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [mdpSAMatrix_apply, ← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hP.sum_eq_one sa.1 sa.2

/-- The stationary state-action occupancy distribution `policyStateActionOccupancy hPπ` is a
stationary measure for `mdpSAMatrix P π`. -/
theorem isStationaryMeasure_policyStateActionOccupancy_mdpSAMatrix
    [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsStationaryMeasure (mdpSAMatrix P π) (policyStateActionOccupancy hPπ) := by
  ext sa'
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  have hterm :
      ∑ s : S, ∑ a : A,
          policyStateActionOccupancy hPπ (s, a) * mdpSAMatrix P π (s, a) sa' =
        (∑ s : S, policyStationary hPπ s * mdpPolicyTransitionMatrix P π s sa'.1) *
          π sa'.1 sa'.2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [policyStateActionOccupancy_apply, mdpSAMatrix_apply, mdpPolicyTransitionMatrix_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hterm]
  have hstat := congrFun (isStationaryMeasure_policyStationary hPπ) sa'.1
  rw [Matrix.vecMul, dotProduct] at hstat
  rw [hstat, policyStateActionOccupancy_apply]

/-- Canonical state-trajectory path law on `ℕ → S` started from initial distribution `ν` under
stationary policy `π`. Outside the stochastic-matrix domain of `mdpPolicyTransitionMatrix P π`,
defaults to `0`. -/
noncomputable def mdpStateLaw [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → S → ℝ) (ν : S → ℝ) (π : Matrix S A ℝ) : Measure (ℕ → S) := by
  classical
  exact if hM : IsStochasticMatrix (mdpPolicyTransitionMatrix P π) then
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    TauCeti.Probability.markovChainLaw (MarkovKernelInterop.probVecToMeasure ν)
      (MarkovKernelInterop.stochasticMatrixToKernel (mdpPolicyTransitionMatrix P π))
  else 0

/-- Identification of `mdpStateLaw P ν π` with `TauCeti.Probability.markovChainLaw` whenever
`mdpPolicyTransitionMatrix P π` is row-stochastic. -/
theorem mdpStateLaw_eq_markovChainLaw [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → S → ℝ} (ν : S → ℝ) {π : Matrix S A ℝ}
    (hM : IsStochasticMatrix (mdpPolicyTransitionMatrix P π)) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    mdpStateLaw P ν π =
      TauCeti.Probability.markovChainLaw (MarkovKernelInterop.probVecToMeasure ν)
        (MarkovKernelInterop.stochasticMatrixToKernel (mdpPolicyTransitionMatrix P π)) := by
  classical
  dsimp only [mdpStateLaw]
  split_ifs
  rfl

/-- Identification of `mdpStateLaw P ν π` with `TauCeti.Probability.markovChainLaw` under
`IsMDPTransitionKernel P` and `IsStochasticMatrix π`. -/
theorem mdpStateLaw_eq_markovChainLaw_of_kernel [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (ν : S → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
      (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ)
    mdpStateLaw P ν π =
      TauCeti.Probability.markovChainLaw (MarkovKernelInterop.probVecToMeasure ν)
        (MarkovKernelInterop.stochasticMatrixToKernel (mdpPolicyTransitionMatrix P π)) :=
  mdpStateLaw_eq_markovChainLaw ν (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ)

/-- Canonical state-action trajectory path law on `ℕ → S × A` started from initial distribution
`(s, a) ↦ ν s * π s a` under stationary policy `π`. Outside the stochastic-matrix domain of
`mdpSAMatrix P π`, defaults to `0`. -/
noncomputable def mdpStateActionLaw [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → S → ℝ) (ν : S → ℝ) (π : Matrix S A ℝ) : Measure (ℕ → S × A) := by
  classical
  exact if hM : IsStochasticMatrix (mdpSAMatrix P π) then
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    TauCeti.Probability.markovChainLaw
      (MarkovKernelInterop.probVecToMeasure fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2)
      (MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π))
  else 0

/-- Identification of `mdpStateActionLaw P ν π` with `TauCeti.Probability.markovChainLaw` whenever
`mdpSAMatrix P π` is row-stochastic. -/
theorem mdpStateActionLaw_eq_markovChainLaw [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (ν : S → ℝ) {π : Matrix S A ℝ}
    (hM : IsStochasticMatrix (mdpSAMatrix P π)) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    mdpStateActionLaw P ν π =
      TauCeti.Probability.markovChainLaw
        (MarkovKernelInterop.probVecToMeasure fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2)
        (MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π)) := by
  classical
  dsimp only [mdpStateActionLaw]
  split_ifs
  rfl

/-- Identification of `mdpStateActionLaw P ν π` with `TauCeti.Probability.markovChainLaw` under
`IsMDPTransitionKernel P` and `IsStochasticMatrix π`. -/
theorem mdpStateActionLaw_eq_markovChainLaw_of_kernel [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (ν : S → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
      (isStochasticMatrix_mdpSAMatrix hP hπ)
    mdpStateActionLaw P ν π =
      TauCeti.Probability.markovChainLaw
        (MarkovKernelInterop.probVecToMeasure fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2)
        (MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π)) :=
  mdpStateActionLaw_eq_markovChainLaw ν (isStochasticMatrix_mdpSAMatrix hP hπ)

end TrajectoryDefs

/-! ### 2. Probability Measure Properties, Marginals, and Sample-Path Risk Bridges -/

section MarginalsAndHasLaw

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [DecidableEq S] in
private lemma isProbDist_stateActionInit {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    IsProbDist (fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2) := by
  refine ⟨fun sa ↦ mul_nonneg (hν.nonneg sa.1) (hπ.nonneg sa.1 sa.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hν.sum_eq_one

omit [DecidableEq S] in
/-- The state-trajectory law `mdpStateLaw P ν π` is a probability measure on `ℕ → S`. -/
theorem isProbabilityMeasure_mdpStateLaw [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbabilityMeasure (mdpStateLaw P ν π) := by
  let hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  let _ := MarkovKernelInterop.isProbabilityMeasure_probVecToMeasure hν
  rw [mdpStateLaw_eq_markovChainLaw ν hM]
  infer_instance

omit [DecidableEq S] in
/-- The state-action trajectory law `mdpStateActionLaw P ν π` is a probability measure on
`ℕ → S × A`. -/
theorem isProbabilityMeasure_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsProbabilityMeasure (mdpStateActionLaw P ν π) := by
  let hM := isStochasticMatrix_mdpSAMatrix hP hπ
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  let _ := MarkovKernelInterop.isProbabilityMeasure_probVecToMeasure
    (isProbDist_stateActionInit hν hπ)
  rw [mdpStateActionLaw_eq_markovChainLaw ν hM]
  infer_instance

/-- Vector-matrix propagation along powers of `mdpSAMatrix P π` starting from `(s, a) ↦ ν s * π s a`
recovers `timeMarginalStateAction P ν π t`. -/
theorem vecMul_mdpSAMatrix_pow [DecidableEq A] (P : S → A → S → ℝ) (ν : S → ℝ)
    (π : Matrix S A ℝ) (t : ℕ) :
    (fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2) ᵥ* (mdpSAMatrix P π) ^ t =
      timeMarginalStateAction P ν π t := by
  induction t with
  | zero =>
    ext ⟨s, a⟩
    simp [timeMarginalStateAction_apply]
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    ext ⟨s', a'⟩
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    have hsum :
        ∑ s : S, ∑ a : A,
            timeMarginalStateAction P ν π t (s, a) * mdpSAMatrix P π (s, a) (s', a') =
          (∑ s : S, (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s *
            mdpPolicyTransitionMatrix P π s s') * π s' a' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [timeMarginalStateAction_apply, mdpSAMatrix_apply, mdpPolicyTransitionMatrix_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum]
    have hpow :
        (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ (t + 1)) s' =
          ∑ s : S, (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s *
            mdpPolicyTransitionMatrix P π s s' := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      rfl
    rw [← hpow, timeMarginalStateAction_apply]

/-- Time-`t` coordinate marginal of `mdpStateLaw P ν π`. -/
theorem mdpStateLaw_map_eval [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : ∀ s, 0 ≤ ν s)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    (mdpStateLaw P ν π).map (fun ω ↦ ω t) =
      MarkovKernelInterop.probVecToMeasure (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) := by
  let hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  rw [mdpStateLaw_eq_markovChainLaw ν hM, Measure.markovChainLaw_map_eval]
  change (MarkovKernelInterop.probVecToMeasure ν).bind
      ((MarkovKernelInterop.stochasticMatrixToKernel (mdpPolicyTransitionMatrix P π)) ^ t) = _
  exact (MarkovKernelInterop.probVecToMeasure_vecMul_pow hν hM.nonneg t).symm

/-- Time-`t` coordinate marginal of `mdpStateActionLaw P ν π` equals
`probVecToMeasure (timeMarginalStateAction P ν π t)`. -/
theorem mdpStateActionLaw_map_eval
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν : S → ℝ} (hν : ∀ s, 0 ≤ ν s)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    (mdpStateActionLaw P ν π).map (fun ω ↦ ω t) =
      MarkovKernelInterop.probVecToMeasure (timeMarginalStateAction P ν π t) := by
  classical
  let hM := isStochasticMatrix_mdpSAMatrix hP hπ
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  rw [mdpStateActionLaw_eq_markovChainLaw ν hM, Measure.markovChainLaw_map_eval]
  have hinit_nn : ∀ sa : S × A, 0 ≤ ν sa.1 * π sa.1 sa.2 :=
    fun sa ↦ mul_nonneg (hν sa.1) (hπ.nonneg sa.1 sa.2)
  change (MarkovKernelInterop.probVecToMeasure fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2).bind
      ((MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π)) ^ t) = _
  rw [← MarkovKernelInterop.probVecToMeasure_vecMul_pow hinit_nn hM.nonneg t,
    vecMul_mdpSAMatrix_pow]

/-- The pushforward of `mdpStateActionLaw P ν π` along the time-`t` instantaneous cost
`ω ↦ c (ω t).1 (ω t).2` equals `timeMarginalCostMeasure P c ν π t`. -/
theorem map_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    (mdpStateActionLaw P ν π).map (fun ω ↦ c (ω t).1 (ω t).2) =
      timeMarginalCostMeasure P c ν π t := by
  have hmeas_c : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
  have hcomp : (fun ω : ℕ → S × A ↦ c (ω t).1 (ω t).2) =
      (fun sa : S × A ↦ c sa.1 sa.2) ∘ (fun ω ↦ ω t) := rfl
  rw [hcomp, ← Measure.map_map hmeas_c (measurable_pi_apply t),
    mdpStateActionLaw_map_eval hP hν.nonneg hπ t,
    MarkovKernelInterop.probVecToMeasure_def, Measure.map_sum hmeas_c.aemeasurable,
    timeMarginalCostMeasure_def]
  congr 1
  funext sa
  rw [Measure.map_smul, Measure.map_dirac' hmeas_c sa]
  exact hmeas_c.aemeasurable

/-- The time-`t` instantaneous cost process $C_t^\pi = c(X_t, A_t)$ on `mdpStateActionLaw P ν π`
has law `timeMarginalCostMeasure P c ν π t`. -/
theorem hasLaw_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    HasLaw (fun ω ↦ c (ω t).1 (ω t).2) (timeMarginalCostMeasure P c ν π t)
      (mdpStateActionLaw P ν π) := by
  have hmeas_c : Measurable (fun sa : S × A ↦ c sa.1 sa.2) := measurable_of_finite _
  exact ⟨(hmeas_c.comp (measurable_pi_apply t)).aemeasurable,
    map_cost_mdpStateActionLaw hP c hν hπ t⟩

/-- Sample-path random-variable expected shortfall of the time-`t`
instantaneous cost $C_t^\pi = c(X_t, A_t)$ under `mdpStateActionLaw P ν π` equals
`expectedShortfall (timeMarginalCostMeasure P c ν π t) α`. -/
theorem rvExpectedShortfall_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    rvExpectedShortfall (mdpStateActionLaw P ν π) α (fun ω ↦ c (ω t).1 (ω t).2) =
      expectedShortfall (timeMarginalCostMeasure P c ν π t) α := by
  rw [rvExpectedShortfall_apply, map_cost_mdpStateActionLaw hP c hν hπ t]

/-- Sample-path random-variable Value-at-Risk of the time-`t`
instantaneous cost $C_t^\pi = c(X_t, A_t)$ under `mdpStateActionLaw P ν π` equals
`valueAtRisk (timeMarginalCostMeasure P c ν π t) α`. -/
theorem rvValueAtRisk_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) :
    rvValueAtRisk (mdpStateActionLaw P ν π) α (fun ω ↦ c (ω t).1 (ω t).2) =
      valueAtRisk (timeMarginalCostMeasure P c ν π t) α := by
  rw [rvValueAtRisk_apply, map_cost_mdpStateActionLaw hP c hν hπ t]

/-- Sample-path asymptotic convergence of time-`t` random-variable CVaR:
under an aperiodic unichain policy `π` and confidence level `α ∈ (0, 1)`, the random-variable
expected shortfall of $C_t^\pi = c(X_t, A_t)$ under `mdpStateActionLaw P ν π` converges to
`longRunCVaR c α hPπ` as `t → ∞`. -/
theorem tendsto_rvExpectedShortfall_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (c : S → A → ℝ) (hP : IsMDPTransitionKernel P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto
      (fun t : ℕ ↦ rvExpectedShortfall (mdpStateActionLaw P ν π) α (fun ω ↦ c (ω t).1 (ω t).2))
      atTop (𝓝 (longRunCVaR c α hPπ)) := by
  simp_rw [rvExpectedShortfall_cost_mdpStateActionLaw hP c α hν hπ]
  exact tendsto_timeMarginalCVaR c hP hα hπ hPπ hAp hν

/-- Sample-path Cesàro convergence of random-variable CVaR: under an
aperiodic unichain policy `π` and confidence level `α ∈ (0, 1)`, the Cesàro time-average
$\frac{1}{T} \sum_{t=0}^{T-1} \mathrm{CVaR}(C_t^\pi)$ converges to `longRunCVaR c α hPπ` as
$T \to \infty$. -/
theorem tendsto_cesaro_rvExpectedShortfall_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (c : S → A → ℝ) (hP : IsMDPTransitionKernel P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        rvExpectedShortfall (mdpStateActionLaw P ν π) α (fun ω ↦ c (ω t).1 (ω t).2))
      atTop (𝓝 (longRunCVaR c α hPπ)) := by
  simp_rw [rvExpectedShortfall_cost_mdpStateActionLaw hP c α hν hπ]
  exact tendsto_cesaro_timeMarginalCVaR c hP hα hπ hPπ hAp hν

/-- Sample-path asymptotic convergence of time-`t` random-variable VaR: under an
aperiodic unichain policy `π`, confidence level `α ∈ (0, 1)`, and the quantile-continuity condition
$F^\pi(\mathrm{VaR}^\pi) > \alpha$, the random-variable Value-at-Risk of $C_t^\pi = c(X_t, A_t)$
under `mdpStateActionLaw P ν π` converges to `longRunVaR c α hPπ` as `t → ∞`. -/
theorem tendsto_rvValueAtRisk_cost_mdpStateActionLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (c : S → A → ℝ) (hP : IsMDPTransitionKernel P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν)
    (hcdf_gt : α < (steadyCostMeasure c hPπ).real (Set.Iic (longRunVaR c α hPπ))) :
    Tendsto
      (fun t : ℕ ↦ rvValueAtRisk (mdpStateActionLaw P ν π) α (fun ω ↦ c (ω t).1 (ω t).2))
      atTop (𝓝 (longRunVaR c α hPπ)) := by
  simp_rw [rvValueAtRisk_cost_mdpStateActionLaw hP c α hν hπ]
  exact tendsto_timeMarginalVaR c hP hα hπ hPπ hAp hν hcdf_gt

end MarginalsAndHasLaw

/-! ### 3. Almost-Sure Sample-Path Cesàro Ergodic Theorem -/

section TrajectoryErgodic

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [MeasurableSpace S] [MeasurableSingletonClass S]

omit [DecidableEq S] in
private lemma invariant_probVecToMeasure_stochasticMatrixToKernel {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (hstat : IsStationaryMeasure M μ) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    (MarkovKernelInterop.stochasticMatrixToKernel M).Invariant
      (MarkovKernelInterop.probVecToMeasure μ) := by
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  rw [Kernel.Invariant, ← MarkovKernelInterop.probVecToMeasure_vecMul hμ hM.nonneg, hstat]

omit [DecidableEq S] in
private lemma isIrreducible_count_stochasticMatrixToKernel {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    (MarkovKernelInterop.stochasticMatrixToKernel M).IsIrreducible Measure.count := by
  classical
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ ?_
  obtain ⟨k, _, hk_lt⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hIrr x y
  refine (Kernel.reaches_def x y).mpr ⟨k, ?_⟩
  rw [← MarkovKernelInterop.matrixPow_toKernel_eq_iterComp hM.nonneg k,
    MarkovKernelInterop.stochasticMatrixToKernel_apply_singleton, ENNReal.ofReal_pos]
  exact hk_lt

omit [Fintype S] [DecidableEq S] in
private lemma absolutelyContinuous_probVecToMeasure_of_pos (ν : S → ℝ) {μ : S → ℝ}
    (hμ : ∀ s, 0 < μ s) :
    MarkovKernelInterop.probVecToMeasure ν ≪ MarkovKernelInterop.probVecToMeasure μ := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have hEmpty : A = ∅ := by
    by_contra hne
    obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : MarkovKernelInterop.probVecToMeasure μ {s} ≤
        MarkovKernelInterop.probVecToMeasure μ A :=
      measure_mono (Set.singleton_subset_iff.mpr hs)
    rw [hA, MarkovKernelInterop.probVecToMeasure_apply_singleton, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hle
    exact (hμ s).not_ge hle
  rw [hEmpty, measure_empty]

private lemma absolutelyContinuous_markovChainLaw {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {ν₁ ν₂ : Measure E} (h : ν₁ ≪ ν₂) :
    TauCeti.Probability.markovChainLaw ν₁ κ ≪ TauCeti.Probability.markovChainLaw ν₂ κ := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hB₂ ↦ ?_
  rw [Measure.markovChainLaw_eq_comp] at hB₂ ⊢
  rw [Measure.bind_apply hB κ.markovChainKernel.aemeasurable] at hB₂ ⊢
  have hae₂ : ∀ᵐ x ∂ν₂, κ.markovChainKernel x B = 0 :=
    (lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hB)).mp hB₂
  have hae₁ : ∀ᵐ x ∂ν₁, κ.markovChainKernel x B = 0 := h.ae_le hae₂
  exact (lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hB)).mpr hae₁

/-- **Almost-sure sample-path Cesàro ergodic theorem** for deterministic
stationary policies in an ergodic finite MDP: for every initial state distribution `ν`, policy
`d : S → A`, and threshold `y : ℝ`, the sample-path time-average
$\frac{1}{T} \sum_{t=0}^{T-1} \tilde{c}(y, X_t, d(X_t))$ converges almost surely under
`mdpStateLaw P ν (deterministicPolicyMatrix d)` to `pseudoCVaR c α _ y`. -/
theorem ae_tendsto_cesaro_pseudoCost_deterministic
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) (c : S → A → ℝ) (α : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) (d : S → A) (y : ℝ) :
    ∀ᵐ ω ∂(mdpStateLaw P ν (deterministicPolicyMatrix d)),
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, pseudoCost c α y (ω t) (d (ω t)))
        atTop (𝓝 (pseudoCVaR c α (hE.isUnichainMDP.isUnichain_deterministic d) y)) := by
  let πd := deterministicPolicyMatrix d
  let Md := mdpPolicyTransitionMatrix P πd
  let hπd : IsStochasticMatrix πd := isStochasticMatrix_deterministicPolicyMatrix d
  let hPd : Md.IsUnichain := hE.isUnichainMDP.isUnichain_deterministic d
  let hM : IsStochasticMatrix Md := isStochasticMatrix_mdpPolicyTransitionMatrix
    hE.isMDPTransitionKernel hπd
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  let κd := MarkovKernelInterop.stochasticMatrixToKernel Md
  let μ_stat := MarkovKernelInterop.probVecToMeasure (policyStationary hPd)
  let _ := MarkovKernelInterop.isProbabilityMeasure_probVecToMeasure
    (isProbDist_policyStationary hPd)
  let _ : κd.IsIrreducible Measure.count :=
    isIrreducible_count_stochasticMatrixToKernel hM (hE.isIrreducible_deterministic d)
  have hinv : κd.Invariant μ_stat :=
    invariant_probVecToMeasure_stochasticMatrixToKernel hM
      (isProbDist_policyStationary hPd).nonneg (isStationaryMeasure_policyStationary hPd)
  let f : S → ℝ := fun s ↦ pseudoCost c α y s (d s)
  have hf_int : Integrable f μ_stat := by
    refine Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (∑ s : S, |f s|) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) (Finset.mem_univ s)
  have hf_avg : ∫ s, f s ∂μ_stat = pseudoCVaR c α hPd y := by
    rw [show μ_stat = MarkovKernelInterop.probVecToMeasure (policyStationary hPd) from rfl,
      MarkovKernelInterop.probVecToMeasure_def,
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype,
      pseudoCVaR_eq_policyAverageCost, policyAverageCost_deterministic]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_ofReal ((isProbDist_policyStationary hPd).nonneg s), smul_eq_mul]
  have hae_stat := hinv.ae_tendsto_cesaro_of_isIrreducible hf_int
  rw [hf_avg] at hae_stat
  have hac_init : MarkovKernelInterop.probVecToMeasure ν ≪ μ_stat :=
    absolutelyContinuous_probVecToMeasure_of_pos ν
      (fun s ↦ hE.policyStationary_pos hπd s)
  have hac_path :
      TauCeti.Probability.markovChainLaw (MarkovKernelInterop.probVecToMeasure ν) κd ≪
        TauCeti.Probability.markovChainLaw μ_stat κd :=
    absolutelyContinuous_markovChainLaw κd hac_init
  have _ := isProbabilityMeasure_mdpStateLaw hE.isMDPTransitionKernel hν hπd
  rw [mdpStateLaw_eq_markovChainLaw ν hM]
  filter_upwards [hac_path.ae_le hae_stat] with ω hω
  simpa only [one_div] using hω

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma mdpSAMatrix_pow_succ [DecidableEq A]
    (P : S → A → S → ℝ) (π : Matrix S A ℝ) (m : ℕ) (s : S) (a : A) (s' : S) (a' : A) :
    ((mdpSAMatrix P π) ^ (m + 1)) (s, a) (s', a') =
      (∑ w : S, P s a w * ((mdpPolicyTransitionMatrix P π) ^ m) w s') * π s' a' := by
  induction m generalizing s' a' with
  | zero =>
    simp only [zero_add, pow_one, mdpSAMatrix_apply, pow_zero, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsplit :
        ∑ u : S, ∑ b : A,
            ((mdpSAMatrix P π) ^ (m + 1)) (s, a) (u, b) * mdpSAMatrix P π (u, b) (s', a') =
          (∑ u : S, (∑ w : S, P s a w * ((mdpPolicyTransitionMatrix P π) ^ m) w u) *
            mdpPolicyTransitionMatrix P π u s') * π s' a' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [ih u _, mdpSAMatrix_apply, mdpPolicyTransitionMatrix_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsplit]
    congr 1
    calc
      ∑ u : S, (∑ w : S, P s a w * ((mdpPolicyTransitionMatrix P π) ^ m) w u) *
          mdpPolicyTransitionMatrix P π u s'
        = ∑ u : S, ∑ w : S, P s a w *
            (((mdpPolicyTransitionMatrix P π) ^ m) w u *
              mdpPolicyTransitionMatrix P π u s') := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : S, P s a w * ∑ u : S,
            ((mdpPolicyTransitionMatrix P π) ^ m) w u *
              mdpPolicyTransitionMatrix P π u s' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ w : S, P s a w * ((mdpPolicyTransitionMatrix P π) ^ (m + 1)) w s' := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [pow_succ, Matrix.mul_apply]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma exists_pow_pos_mdpSAMatrix [DecidableEq A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (sa sa' : S × A) (hsa' : 0 < π sa'.1 sa'.2) :
    ∃ k : ℕ, 0 < ((mdpSAMatrix P π) ^ (k + 1)) sa sa' := by
  rcases sa with ⟨s, a⟩
  rcases sa' with ⟨s', a'⟩
  have hex_w : ∃ w : S, 0 < P s a w := by
    by_contra hNo; push Not at hNo
    have hzero : ∑ w : S, P s a w = 0 :=
      Finset.sum_eq_zero fun w _ ↦ le_antisymm (hNo w) (hE.isMDPTransitionKernel.nonneg s a w)
    linarith [hE.isMDPTransitionKernel.sum_eq_one s a]
  obtain ⟨w, hw⟩ := hex_w
  let Mπ := mdpPolicyTransitionMatrix P π
  have hMπ : IsStochasticMatrix Mπ :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel hπ
  have hpow_nn : ∀ (k : ℕ) (u v : S), 0 ≤ (Mπ ^ k) u v := by
    intro k
    induction k with
    | zero =>
      intro u v
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ihn =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihn u z) (hMπ.nonneg z v)
  have hIrr := hE.isIrreducible_stochastic hπ
  obtain ⟨k, _, hk_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hMπ.nonneg).mp hIrr w s'
  refine ⟨k, ?_⟩
  rw [mdpSAMatrix_pow_succ]
  have hsum_pos : 0 < ∑ z : S, P s a z * (Mπ ^ k) z s' :=
    lt_of_lt_of_le (mul_pos hw hk_pos)
      (Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (hE.isMDPTransitionKernel.nonneg s a z) (hpow_nn k z s'))
        (Finset.mem_univ w))
  exact mul_pos hsum_pos hsa'

private lemma ergodic_shift_markovChainLaw_mdpSAMatrix
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := hE.isUnichainMDP.isUnichain_stochastic hπ
    let hM := isStochasticMatrix_mdpSAMatrix hE.isMDPTransitionKernel hπ
    let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
    Ergodic (TauCeti.Probability.shift (S × A))
      (TauCeti.Probability.markovChainLaw
        (MarkovKernelInterop.probVecToMeasure (policyStateActionOccupancy hPπ))
        (MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π))) := by
  classical
  intro hPπ hM _
  let M := mdpSAMatrix P π
  let κ := MarkovKernelInterop.stochasticMatrixToKernel M
  let μ := MarkovKernelInterop.probVecToMeasure (policyStateActionOccupancy hPπ)
  have _ := MarkovKernelInterop.isProbabilityMeasure_probVecToMeasure
    (isProbDist_policyStateActionOccupancy hπ hPπ)
  have hinv : κ.Invariant μ :=
    invariant_probVecToMeasure_stochasticMatrixToKernel hM
      (policyStateActionOccupancy_nonneg hπ hPπ)
      (isStationaryMeasure_policyStateActionOccupancy_mdpSAMatrix hPπ)
  rw [hinv.ergodic_shift_markovChainLaw_iff_isAEHarmonic]
  intro h _ hh
  let U : Finset (S × A) := Finset.univ.filter fun sa : S × A ↦ 0 < π sa.1 sa.2
  have hU_mem : ∀ sa : S × A, sa ∈ U ↔ 0 < π sa.1 sa.2 := fun sa ↦ by
    simp [U]
  have hU_ne : U.Nonempty := by
    obtain ⟨s₀⟩ := hE.nonempty_state
    have hex_a : ∃ a₀ : A, 0 < π s₀ a₀ := by
      by_contra hNo; push Not at hNo
      have hzero : ∑ a : A, π s₀ a = 0 :=
        Finset.sum_eq_zero fun a _ ↦ le_antisymm (hNo a) (hπ.nonneg s₀ a)
      linarith [hπ.row_sum s₀]
    obtain ⟨a₀, ha₀⟩ := hex_a
    exact ⟨(s₀, a₀), (hU_mem (s₀, a₀)).mpr ha₀⟩
  have hμ_pos_of_mem : ∀ sa ∈ U, μ {sa} ≠ 0 := fun sa hsa ↦ by
    rw [MarkovKernelInterop.probVecToMeasure_apply_singleton, ne_eq, ENNReal.ofReal_eq_zero,
      not_le, policyStateActionOccupancy_apply]
    exact mul_pos (hE.policyStationary_pos hπ sa.1) ((hU_mem sa).mp hsa)
  have hM_zero_of_notMem : ∀ x y : S × A, y ∉ U → M x y = 0 := fun x y hy ↦ by
    have hle : π y.1 y.2 ≤ 0 := by
      by_contra hlt; push Not at hlt
      exact hy ((hU_mem y).mpr hlt)
    have h0 : π y.1 y.2 = 0 := le_antisymm hle (hπ.nonneg y.1 y.2)
    simp [M, mdpSAMatrix_apply, h0]
  have hpow_zero_of_notMem : ∀ (n : ℕ) (x y : S × A), x ∈ U → y ∉ U → (M ^ n) x y = 0 := by
    intro n x y hx hy
    cases n with
    | zero =>
      have hne : x ≠ y := fun heq ↦ hy (heq ▸ hx)
      simp [hne]
    | succ n =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [hM_zero_of_notMem z y hy, mul_zero]
  have hpow_row_sum_U : ∀ (n : ℕ) (x : S × A), x ∈ U → ∑ y ∈ U, (M ^ n) x y = 1 := by
    intro n x hx
    have hstoch_pow : IsStochasticMatrix (M ^ n) := by
      induction n with
      | zero =>
        refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
        · simp only [pow_zero, Matrix.one_apply]
          split_ifs <;> norm_num
        · simp [Matrix.one_apply]
      | succ n ihn =>
        rw [pow_succ]
        exact ihn.mul hM
    rw [← hstoch_pow.row_sum x, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    have hzero : ∑ y ∈ Finset.univ.filter (· ∉ U), (M ^ n) x y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ hpow_zero_of_notMem n x y hx (Finset.mem_filter.mp hy).2
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hharm_U : ∀ x ∈ U, ∑ y ∈ U, M x y * h y = h x := fun x hx ↦ by
    have hae := hh.ae_integral_eq
    have hpt : ∫ y, h y ∂(κ x) = h x := by
      by_contra hne
      have hnull : μ {z : S × A | ∫ y, h y ∂(κ z) ≠ h z} = 0 := hae
      exact hμ_pos_of_mem x hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) hnull)
    have hint_eq : ∫ y, h y ∂(κ x) = ∑ y ∈ U, M x y * h y := by
      rw [show κ x = MarkovKernelInterop.stochasticMatrixToKernel M x from rfl,
        MarkovKernelInterop.stochasticMatrixToKernel_apply,
        integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
      have hterm_eq : ∑ y : S × A, (ENNReal.ofReal (M x y)).toReal • h y =
          ∑ y : S × A, M x y * h y :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [smul_eq_mul, ENNReal.toReal_ofReal (hM.nonneg x y)]
      rw [hterm_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
      have hzero : ∑ y ∈ Finset.univ.filter (· ∉ U), M x y * h y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [hM_zero_of_notMem x y (Finset.mem_filter.mp hy).2, zero_mul]
      rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hint_eq.symm.trans hpt
  let c : ℝ := U.sup' hU_ne h
  obtain ⟨x₀, hx₀_U, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hU_ne h
  have hc_pow : ∀ (n : ℕ) (x : S × A), x ∈ U → h x = c →
      ∑ y ∈ U, (M ^ n) x y * h y = c := by
    intro n
    induction n with
    | zero =>
      intro x hx hxeq
      simp [Matrix.one_apply, hx, hxeq]
    | succ n ih =>
      intro x hx hxeq
      have hrew :
          ∑ z ∈ U, (M ^ (n + 1)) x z * h z =
            ∑ y ∈ U, (M ^ n) x y * ∑ z ∈ U, M y z * h z := by
        calc
          ∑ z ∈ U, (M ^ (n + 1)) x z * h z
            = ∑ z ∈ U, (∑ y : S × A, (M ^ n) x y * M y z) * h z := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [pow_succ, Matrix.mul_apply]
          _ = ∑ z ∈ U, (∑ y ∈ U, (M ^ n) x y * M y z) * h z := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
                have hz0 : ∑ y ∈ Finset.univ.filter (· ∉ U), (M ^ n) x y * M y z = 0 :=
                  Finset.sum_eq_zero fun y hy ↦ by
                    rw [hpow_zero_of_notMem n x y hx (Finset.mem_filter.mp hy).2, zero_mul]
                rw [hz0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ y ∈ U, (M ^ n) x y * ∑ z ∈ U, M y z * h z := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hrew]
      have hcongr : ∑ y ∈ U, (M ^ n) x y * ∑ z ∈ U, M y z * h z =
          ∑ y ∈ U, (M ^ n) x y * h y :=
        Finset.sum_congr rfl fun y hy ↦ by rw [hharm_U y hy]
      rw [hcongr]
      exact ih x hx hxeq
  have hconst_U : ∀ y ∈ U, h y = c := fun y hy ↦ by
    obtain ⟨k, hk_pos⟩ := exists_pow_pos_mdpSAMatrix hE hπ x₀ y ((hU_mem y).mp hy)
    have hpow_nn : ∀ u v, 0 ≤ (M ^ (k + 1)) u v := by
      intro u v
      induction (k + 1) generalizing u v with
      | zero =>
        simp only [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      | succ n ihn =>
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihn u z) (hM.nonneg z v)
    have hdiff_zero : ∑ z ∈ U, (M ^ (k + 1)) x₀ z * (c - h z) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hpow_row_sum_U (k + 1) x₀ hx₀_U, one_mul,
        hc_pow (k + 1) x₀ hx₀_U hx₀_eq.symm, sub_self]
    have hterm_zero : (M ^ (k + 1)) x₀ y * (c - h y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        mul_nonneg (hpow_nn x₀ z) (sub_nonneg.mpr (Finset.le_sup' h hz))).mp hdiff_zero y hy
    have hcy : c - h y = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hk_pos.ne'
    linarith
  refine ⟨c, ae_iff.mpr ?_⟩
  rw [measure_null_iff_singleton (Set.to_countable _)]
  intro z hz
  have hz_not : z ∉ U := fun hzU ↦ hz (hconst_U z hzU)
  have hle : π z.1 z.2 ≤ 0 := by
    by_contra hlt; push Not at hlt
    exact hz_not ((hU_mem z).mpr hlt)
  have h0 : π z.1 z.2 = 0 := le_antisymm hle (hπ.nonneg z.1 z.2)
  rw [MarkovKernelInterop.probVecToMeasure_apply_singleton, policyStateActionOccupancy_apply,
    h0, mul_zero, ENNReal.ofReal_zero]

/-- **Almost-sure sample-path Cesàro ergodic theorem** for general randomized
stationary policies in an ergodic finite MDP: for every initial state distribution `ν`, any
row-stochastic policy `π : Matrix S A ℝ`, and any threshold `y : ℝ`, the sample-path time-average
$\frac{1}{T} \sum_{t=0}^{T-1} \tilde{c}(y, X_t, A_t)$ converges almost surely under
`mdpStateActionLaw P ν π` to `pseudoCVaR c α _ y`. -/
theorem ae_tendsto_cesaro_pseudoCost
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) (c : S → A → ℝ) (α : ℝ)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (y : ℝ) :
    ∀ᵐ ω ∂(mdpStateActionLaw P ν π),
      Tendsto
        (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, pseudoCost c α y (ω t).1 (ω t).2)
        atTop (𝓝 (pseudoCVaR c α (hE.isUnichainMDP.isUnichain_stochastic hπ) y)) := by
  let hPπ := hE.isUnichainMDP.isUnichain_stochastic hπ
  let hM := isStochasticMatrix_mdpSAMatrix hE.isMDPTransitionKernel hπ
  let _ := MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hM
  let κ := MarkovKernelInterop.stochasticMatrixToKernel (mdpSAMatrix P π)
  let μ := MarkovKernelInterop.probVecToMeasure (policyStateActionOccupancy hPπ)
  let _ := MarkovKernelInterop.isProbabilityMeasure_probVecToMeasure
    (isProbDist_policyStateActionOccupancy hπ hPπ)
  have herg :
      Ergodic (TauCeti.Probability.shift (S × A)) (TauCeti.Probability.markovChainLaw μ κ) :=
    ergodic_shift_markovChainLaw_mdpSAMatrix hE hπ
  let f : S × A → ℝ := fun sa ↦ pseudoCost c α y sa.1 sa.2
  let F : (ℕ → S × A) → ℝ := fun ω ↦ f (ω 0)
  have hmap0 := TauCeti.Probability.markovChainLaw_map_eval_zero μ κ
  have hF_int : Integrable F (TauCeti.Probability.markovChainLaw μ κ) :=
    Integrable.of_bound
      ((measurable_of_finite f).comp (measurable_pi_apply 0)).aestronglyMeasurable
      (∑ sa : S × A, |f sa|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) (Finset.mem_univ (ω 0)))
  have hF_avg : ∫ ω, F ω ∂TauCeti.Probability.markovChainLaw μ κ = pseudoCVaR c α hPπ y := by
    have hint_map := integral_map (μ := TauCeti.Probability.markovChainLaw μ κ)
      (φ := fun ω : ℕ → S × A ↦ ω 0)
      (measurable_pi_apply 0).aemeasurable (measurable_of_finite f).aestronglyMeasurable
    rw [← hint_map, hmap0,
      show μ = MarkovKernelInterop.probVecToMeasure (policyStateActionOccupancy hPπ) from rfl,
      MarkovKernelInterop.probVecToMeasure_def,
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype, pseudoCVaR_apply]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [ENNReal.toReal_ofReal (policyStateActionOccupancy_nonneg hπ hPπ sa), smul_eq_mul]
  have hae_stat := herg.ae_tendsto_birkhoffAverage_integral hF_int
  rw [hF_avg] at hae_stat
  have hac_init :
      MarkovKernelInterop.probVecToMeasure (fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2) ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun B _ hB ↦ ?_
    rw [measure_null_iff_singleton (Set.to_countable B)]
    intro sa hsa
    have hμ0 : μ {sa} = 0 :=
      le_zero_iff.mp (hB ▸ measure_mono (Set.singleton_subset_iff.mpr hsa))
    rw [MarkovKernelInterop.probVecToMeasure_apply_singleton, ENNReal.ofReal_eq_zero,
      policyStateActionOccupancy_apply] at hμ0
    have hπ0 : π sa.1 sa.2 = 0 := by
      by_contra hne
      have hpos : 0 < π sa.1 sa.2 := lt_of_le_of_ne (hπ.nonneg sa.1 sa.2) (Ne.symm hne)
      exact (mul_pos (hE.policyStationary_pos hπ sa.1) hpos).not_ge hμ0
    rw [MarkovKernelInterop.probVecToMeasure_apply_singleton, hπ0, mul_zero, ENNReal.ofReal_zero]
  have hac_path :
      TauCeti.Probability.markovChainLaw
          (MarkovKernelInterop.probVecToMeasure (fun sa : S × A ↦ ν sa.1 * π sa.1 sa.2)) κ ≪
        TauCeti.Probability.markovChainLaw μ κ :=
    absolutelyContinuous_markovChainLaw κ hac_init
  have _ := isProbabilityMeasure_mdpStateActionLaw hE.isMDPTransitionKernel hν hπ
  rw [mdpStateActionLaw_eq_markovChainLaw ν hM]
  filter_upwards [hac_path.ae_le hae_stat] with ω hω
  refine hω.congr fun T ↦ ?_
  simp [birkhoffAverage, birkhoffSum, TauCeti.Probability.shift_iterate_apply, F, f, one_div]

end TrajectoryErgodic

/-! ### 4. Sample-Path Expectations and Series Characterization of `pseudoPotential` -/

section PotentialSeriesBridge

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Expected instantaneous function `f (ω t).1 (ω t).2` under `mdpStateActionLaw P ν π` equals
the matrix-vector dot product `(ν ᵥ* (P^π)^t) ⬝ᵥ mdpPolicyCost f π`. -/
theorem integral_mdpStateActionLaw {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ν : S → ℝ} (hν : IsProbDist ν) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (f : S → A → ℝ) (t : ℕ) :
    ∫ ω, f (ω t).1 (ω t).2 ∂(mdpStateActionLaw P ν π) =
      (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) ⬝ᵥ mdpPolicyCost f π := by
  have hmeas_f : Measurable (fun sa : S × A ↦ f sa.1 sa.2) := measurable_of_finite _
  have hint_map := integral_map (μ := mdpStateActionLaw P ν π)
    (φ := fun ω : ℕ → S × A ↦ ω t)
    (measurable_pi_apply t).aemeasurable hmeas_f.aestronglyMeasurable
  rw [← hint_map, mdpStateActionLaw_map_eval hP hν.nonneg hπ t,
    MarkovKernelInterop.probVecToMeasure_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype,
    Fintype.sum_prod_type, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec_nn : 0 ≤ (ν ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s := by
    rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hν.nonneg i)
        ((isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ).pow t |>.nonneg i s)
  simp only [smul_eq_mul, timeMarginalStateAction_apply, mdpPolicyCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg hvec_nn (hπ.nonneg s a))]
  ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma isProbDist_diracVec (i : S) :
    IsProbDist (fun s : S ↦ if s = i then (1 : ℝ) else 0) := by
  refine ⟨fun s ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [Finset.sum_ite_eq']

/-- **Single-step expectation bridge**: starting from deterministic initial state `i : S`, the
expected centered pseudo-cost at time `t` under `mdpStateActionLaw` equals the `i`-th entry of
`(P^π)^t *ᵥ (c̃^π(y) - \widetilde{\mathrm{CVaR}}^\pi(y) 1)`. -/
theorem integral_pseudoCost_sub_mdpStateActionLaw
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) (i : S) (t : ℕ) :
    ∫ ω, (pseudoCost c α y (ω t).1 (ω t).2 - pseudoCVaR c α hPπ y)
        ∂(mdpStateActionLaw P (fun s ↦ if s = i then 1 else 0) π) =
      ((mdpPolicyTransitionMatrix P π) ^ t *ᵥ
        (mdpPolicyCost (pseudoCost c α y) π - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i := by
  rw [integral_mdpStateActionLaw hP (isProbDist_diracVec i) hπ
    (fun s a ↦ pseudoCost c α y s a - pseudoCVaR c α hPπ y) t]
  rw [dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec :
      ((fun u : S ↦ if u = i then (1 : ℝ) else 0) ᵥ* (mdpPolicyTransitionMatrix P π) ^ t) s =
        ((mdpPolicyTransitionMatrix P π) ^ t) i s := by
    simp [Matrix.vecMul, dotProduct]
  have hcost :
      mdpPolicyCost (fun u a ↦ pseudoCost c α y u a - pseudoCVaR c α hPπ y) π s =
        (mdpPolicyCost (pseudoCost c α y) π - pseudoCVaR c α hPπ y • (1 : S → ℝ)) s := by
    simp only [mdpPolicyCost_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ.row_sum s]
  rw [hvec, hcost, mul_comm]

/-- **Sample-path series characterization of the pseudo-cost potential**: for
any unichain aperiodic stationary policy `π` in an MDP, the expected cumulative centered pseudo-cost
along `mdpStateActionLaw` started from state `i` converges to `policyBias (pseudoCost c α y) hPπ i`
(the canonical performance potential $g^\pi(y, i)$). -/
theorem tendsto_integral_sum_pseudoCost_sub_eq_pseudoPotential
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α : ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hAp : (mdpPolicyTransitionMatrix P π).IsAperiodic) (y : ℝ) (i : S) :
    Tendsto
      (fun T : ℕ ↦
        ∫ ω, ∑ t ∈ Finset.range (T + 1),
          (pseudoCost c α y (ω t).1 (ω t).2 - pseudoCVaR c α hPπ y)
          ∂(mdpStateActionLaw P (fun s ↦ if s = i then 1 else 0) π))
      atTop (𝓝 (policyBias (pseudoCost c α y) hPπ i)) := by
  let νi : S → ℝ := fun s ↦ if s = i then 1 else 0
  let _ := isProbabilityMeasure_mdpStateActionLaw hP (isProbDist_diracVec i) hπ
  have hint (t : ℕ) :
      Integrable (fun ω : ℕ → S × A ↦
        pseudoCost c α y (ω t).1 (ω t).2 - pseudoCVaR c α hPπ y)
        (mdpStateActionLaw P νi π) := by
    let g : S × A → ℝ := fun sa ↦ pseudoCost c α y sa.1 sa.2 - pseudoCVaR c α hPπ y
    refine Integrable.of_bound
      ((measurable_of_finite g).comp (measurable_pi_apply t)).aestronglyMeasurable
      (∑ sa : S × A, |g sa|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (g u)) (Finset.mem_univ (ω t))
  have heq (T : ℕ) :
      (∫ ω, ∑ t ∈ Finset.range (T + 1),
          (pseudoCost c α y (ω t).1 (ω t).2 - pseudoCVaR c α hPπ y)
          ∂(mdpStateActionLaw P νi π)) =
        ∑ t ∈ Finset.range (T + 1),
          ((mdpPolicyTransitionMatrix P π) ^ t *ᵥ
            (mdpPolicyCost (pseudoCost c α y) π - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i := by
    rw [MeasureTheory.integral_finsetSum _ fun t _ ↦ hint t]
    exact Finset.sum_congr rfl fun t _ ↦
      integral_pseudoCost_sub_mdpStateActionLaw hP c α hπ hPπ y i t
  let M := mdpPolicyTransitionMatrix P π
  let r := mdpPolicyCost (pseudoCost c α y) π
  have hstat_r : hPπ.stationaryMatrix *ᵥ r = pseudoCVaR c α hPπ y • (1 : S → ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, pseudoCVaR_eq_policyAverageCost,
      policyAverageCost_def, policyStationary_apply, r]
  have hterm (t : ℕ) :
      (M ^ t *ᵥ (r - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i =
        ((M ^ t - hPπ.stationaryMatrix) *ᵥ r) i := by
    rw [← hstat_r, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      hPπ.pow_mul_stationaryMatrix t]
  have hsum_eq (T : ℕ) :
      (∑ t ∈ Finset.range (T + 1),
        (M ^ t *ᵥ (r - pseudoCVaR c α hPπ y • (1 : S → ℝ))) i) =
      ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j := by
    simp_rw [hterm]
    rw [← Finset.sum_apply i (Finset.range (T + 1))
      (fun t ↦ (M ^ t - hPπ.stationaryMatrix) *ᵥ r), ← Matrix.sum_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
  have hlim_mat :
      Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix))
        atTop (𝓝 hPπ.deviationMatrix) :=
    (hPπ.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
      (fun x _ ↦ (Matrix.isAperiodic_iff M).mp hAp x)).comp (tendsto_add_atTop_nat 1)
  have hlim :
      Tendsto
        (fun T : ℕ ↦
          ∑ j : S, (∑ t ∈ Finset.range (T + 1), (M ^ t - hPπ.stationaryMatrix)) i j * r j)
        atTop (𝓝 (∑ j : S, hPπ.deviationMatrix i j * r j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_mat i) j).mul_const (r j))
  have hrhs : (∑ j : S, hPπ.deviationMatrix i j * r j) = policyBias (pseudoCost c α y) hPπ i := by
    rw [policyBias_apply, Matrix.mulVec, dotProduct]
  rw [hrhs] at hlim
  exact hlim.congr fun T ↦ (heq T).trans (hsum_eq T) |>.symm

end PotentialSeriesBridge

end Papers.arxiv_2210_08740
