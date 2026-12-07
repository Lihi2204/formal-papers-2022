module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.Existence
public import Papers.arxiv_2202_00081.MDPAndMean

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ConditionalProbability

/-!
# Existence and Uniqueness of Return Distributions for Markov Decision Processes

This module formalizes Section 1, Theorem 1 (`thm:existence-drl`), its state-action
counterpart, and Section 1.1 finite-expectation return existence of Julian Gerstenberg, Ralph
Neininger, and Denis Spiegel, *On solutions of the distributional Bellman equation*
(`arXiv:2202.00081v3`), under standard Lean axioms:

1. **Canonical Markov reward process**: `diracProb`, `mrpStepKernel`, `mrpStateInit`,
   `mrpStateActionInit`, `mrpLaw`, `mrpSALaw`, `mrpReturnPartialSum`, `mrpReturn`, and
   `mrpReturn_zero_discount`.
2. **State and state-action chains and essentiality**: `stateTransition`, `stateActionTransition`,
   `isEssential_stateActionTransition_iff`, `essential_stateAction_logPlus_iff`, and exact law
   identifications between the Markov reward process returns and the canonical Bellman series.
3. **Existence and uniqueness for MDPs**: `tfae_stateBellmanOp_existence`,
   `unique_fixedPoint_stateBellmanOp`, `tendsto_iterate_stateBellmanOp_of_fixedPoint`,
   `hasLaw_mrpReturn_of_fixedPoint`, `tfae_stateActionBellmanOp_existence`,
   `unique_fixedPoint_stateActionBellmanOp`, `tendsto_iterate_stateActionBellmanOp_of_fixedPoint`,
   `hasLaw_mrpReturn_of_stateActionFixedPoint`, and `coupled_returnDistributions_satisfy_equations`.
4. **Finite-expectation existence**: `integrable_mrpReturn_of_integrable_reward` and
   `exists_unique_finiteMean_returnDistributions_of_integrable_reward`.

## Source correspondence

- Section 1 (`arXiv:2202.00081v3`): Markov reward process (`eq:mdp-process`), discounted
  return (`eq:return`), Remark 1 (`mrpReturn_zero_discount`), return distributions
  (`eq:value_dist`), coupling (`eq:state_vs_stateaction`), and Theorem 1
  (`thm:existence-drl`) with its state-action counterpart.
- Section 1.1 (`arXiv:2202.00081v3`): finite-expectation return existence and ordinary Bellman
  equations (`eq:be`).
-/
public section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2202_00081
/-! ### 1. Canonical Markov Reward Process -/
section CanonicalMRP
/-- Dirac probability measure concentrated at `x`. -/
noncomputable def diracProb {α : Type*} [MeasurableSpace α] (x : α) : ProbabilityMeasure α :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
/-- Underlying measure of `diracProb x`. -/
@[simp] lemma toMeasure_diracProb {α : Type*} [MeasurableSpace α] (x : α) :
    (diracProb x : Measure α) = Measure.dirac x := by rfl
section StepAndInit
variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
private lemma measurable_mrpStep_inner (π : Policy S A) :
    Measurable (fun q : S × ℝ ↦ (π q.1 : Measure A).map fun a' ↦ (q.1, a', q.2)) := by
  classical
  have := Fintype.ofFinite A; refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  have h_eq : (fun q : S × ℝ ↦ ((π q.1 : Measure A).map fun a' ↦ (q.1, a', q.2)) U) =
      fun q : S × ℝ ↦ ∑ a' : A, (π q.1 {a'} : ℝ≥0∞) * U.indicator 1 (q.1, a', q.2) := by
    ext q
    rw [Measure.map_apply Measurable.of_discrete hU,
      ← lintegral_indicator_one ((Measurable.of_discrete : Measurable fun a' ↦ (q.1, a', q.2)) hU),
      measure_fintype_eq_sum_dirac (π q.1 : Measure A), ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (by fun_prop)]
    simp [Set.indicator_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [h_eq]; exact Finset.measurable_fun_sum Finset.univ fun a' _ ↦ Measurable.mul
    ((ENNReal.continuous_coe.measurable.comp
      (Measurable.of_discrete : Measurable fun s' : S ↦ π s' {a'})).comp measurable_fst)
    ((measurable_one.indicator hU).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
/-- One-step Markov transition kernel on `S × A × ℝ` sending `(s, a, r)` to `(S', A', R)`. -/
noncomputable def mrpStepKernel (ρ : MDP S A) (π : Policy S A) :
    Kernel (S × A × ℝ) (S × A × ℝ) :=
  let step : S × A → Measure (S × A × ℝ) := fun u ↦
    (ρ u.1 u.2 : Measure (S × ℝ)).bind fun q ↦ (π q.1 : Measure A).map fun a' ↦ (q.1, a', q.2)
  Kernel.mk (fun p ↦ step (p.1, p.2.1)) ((Measurable.of_discrete : Measurable step).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
/-- Definitional unfolding of `mrpStepKernel`. -/
lemma mrpStepKernel_def (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) (r : ℝ) :
    mrpStepKernel ρ π (s, a, r) = (ρ s a : Measure (S × ℝ)).bind fun q ↦
      (π q.1 : Measure A).map fun a' ↦ (q.1, a', q.2) := by rfl
instance isMarkovKernel_mrpStepKernel (ρ : MDP S A) (π : Policy S A) :
    IsMarkovKernel (mrpStepKernel ρ π) :=
  ⟨fun _ ↦ isProbabilityMeasure_bind (measurable_mrpStep_inner π).aemeasurable
    (ae_of_all _ fun q ↦ ((π q.1).map fun a' ↦ (q.1, a', q.2)).prop)⟩
omit [Finite A] [MeasurableSingletonClass A] in
/-- Initial law on `S × A × ℝ` starting from `S^{(0)} ~ μ₀`, `A^{(0)} ~ π_{S^{(0)}}`, and `0`. -/
noncomputable def mrpStateInit (μ₀ : ProbabilityMeasure S) (π : Policy S A) :
    ProbabilityMeasure (S × A × ℝ) :=
  ⟨(μ₀ : Measure S).bind fun s ↦ (π s : Measure A).map fun a ↦ (s, a, 0),
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun s ↦ ((π s).map fun a ↦ (s, a, 0)).prop)⟩
omit [Finite A] [MeasurableSingletonClass A] in
/-- Definitional unfolding of `mrpStateInit`. -/
lemma mrpStateInit_def (μ₀ : ProbabilityMeasure S) (π : Policy S A) :
    (mrpStateInit μ₀ π : Measure (S × A × ℝ)) =
      (μ₀ : Measure S).bind fun s ↦ (π s : Measure A).map fun a ↦ (s, a, 0) := by rfl
omit [Finite S] [Finite A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
/-- Initial law on `S × A × ℝ` starting from `(S^{(0)}, A^{(0)}) ~ ν₀` and dummy reward `0`. -/
noncomputable def mrpStateActionInit (ν₀ : ProbabilityMeasure (S × A)) :
    ProbabilityMeasure (S × A × ℝ) := ν₀.map fun p : S × A ↦ (p.1, p.2, 0)
omit [Finite S] [Finite A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
/-- Definitional unfolding of `mrpStateActionInit`. -/
lemma mrpStateActionInit_def (ν₀ : ProbabilityMeasure (S × A)) :
    (mrpStateActionInit ν₀ : Measure (S × A × ℝ)) =
      (ν₀ : Measure (S × A)).map fun p : S × A ↦ (p.1, p.2, 0) := by rfl
/-- Canonical path law `P^π` of the Markov reward process starting from `S^{(0)} ~ μ₀`. -/
noncomputable def mrpLaw (μ₀ : ProbabilityMeasure S) (ρ : MDP S A) (π : Policy S A) :
    Measure (ℕ → S × A × ℝ) :=
  markovChainLaw (mrpStateInit μ₀ π : Measure (S × A × ℝ)) (mrpStepKernel ρ π)
/-- Definitional unfolding of `mrpLaw`. -/
lemma mrpLaw_def (μ₀ : ProbabilityMeasure S) (ρ : MDP S A) (π : Policy S A) :
    mrpLaw μ₀ ρ π =
      markovChainLaw (mrpStateInit μ₀ π : Measure (S × A × ℝ)) (mrpStepKernel ρ π) := by rfl
instance isProbabilityMeasure_mrpLaw (μ₀ : ProbabilityMeasure S) (ρ : MDP S A) (π : Policy S A) :
    IsProbabilityMeasure (mrpLaw μ₀ ρ π) :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw _ _))
/-- Canonical path law of the Markov reward process starting from `(S^{(0)}, A^{(0)}) ~ ν₀`. -/
noncomputable def mrpSALaw (ν₀ : ProbabilityMeasure (S × A)) (ρ : MDP S A) (π : Policy S A) :
    Measure (ℕ → S × A × ℝ) :=
  markovChainLaw (mrpStateActionInit ν₀ : Measure (S × A × ℝ)) (mrpStepKernel ρ π)
/-- Definitional unfolding of `mrpSALaw`. -/
lemma mrpSALaw_def (ν₀ : ProbabilityMeasure (S × A)) (ρ : MDP S A) (π : Policy S A) :
    mrpSALaw ν₀ ρ π =
      markovChainLaw (mrpStateActionInit ν₀ : Measure (S × A × ℝ)) (mrpStepKernel ρ π) := by rfl
instance isProbabilityMeasure_mrpSALaw (ν₀ : ProbabilityMeasure (S × A))
    (ρ : MDP S A) (π : Policy S A) : IsProbabilityMeasure (mrpSALaw ν₀ ρ π) :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw _ _))
end StepAndInit
section ReturnSeries
variable {S A : Type*}
/-- Finite-horizon discounted return `∑_{t=0}^{n-1} γ^t R^{(t)}`. -/
def mrpReturnPartialSum (γ : ℝ) (n : ℕ) (ω : ℕ → S × A × ℝ) : ℝ :=
  ∑ t ∈ Finset.range n, γ ^ t * (ω (t + 1)).2.2
/-- Definitional unfolding of `mrpReturnPartialSum`. -/
lemma mrpReturnPartialSum_def (γ : ℝ) (n : ℕ) (ω : ℕ → S × A × ℝ) :
    mrpReturnPartialSum γ n ω = ∑ t ∈ Finset.range n, γ ^ t * (ω (t + 1)).2.2 := by rfl
/-- Base case `n = 0` of `mrpReturnPartialSum`. -/
@[simp] lemma mrpReturnPartialSum_zero (γ : ℝ) (ω : ℕ → S × A × ℝ) :
    mrpReturnPartialSum γ 0 ω = 0 := by simp [mrpReturnPartialSum]
/-- Inductive step `n + 1` of `mrpReturnPartialSum`. -/
@[simp] lemma mrpReturnPartialSum_succ (γ : ℝ) (n : ℕ) (ω : ℕ → S × A × ℝ) :
    mrpReturnPartialSum γ (n + 1) ω = mrpReturnPartialSum γ n ω + γ ^ n * (ω (n + 1)).2.2 := by
  simp [mrpReturnPartialSum, Finset.sum_range_succ]
/-- Measurability of `mrpReturnPartialSum γ n`. -/
@[fun_prop] lemma measurable_mrpReturnPartialSum [MeasurableSpace S] [MeasurableSpace A] (γ : ℝ)
    (n : ℕ) : Measurable (mrpReturnPartialSum (S := S) (A := A) γ n) :=
  Finset.measurable_sum (Finset.range n) fun t _ ↦
    measurable_const.mul ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (t + 1)))
/-- Infinite-horizon discounted return `G = ∑' t : ℕ, γ^t R^{(t)}` along `ω : ℕ → S × A × ℝ`. -/
noncomputable def mrpReturn (γ : ℝ) (ω : ℕ → S × A × ℝ) : ℝ := ∑' t : ℕ, γ ^ t * (ω (t + 1)).2.2
/-- Definitional unfolding of `mrpReturn`. -/
lemma mrpReturn_def (γ : ℝ) (ω : ℕ → S × A × ℝ) :
    mrpReturn γ ω = ∑' t : ℕ, γ ^ t * (ω (t + 1)).2.2 := by rfl
private lemma measurable_tsum_nat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Measurable (f t)) : Measurable (fun ω ↦ ∑' t : ℕ, f t ω) := by
  let F : Finset ℕ → Ω → ℝ := fun I ω ↦ ∑ t ∈ I, f t ω
  let E : Set Ω := {ω | Summable (fun t ↦ f t ω)}; have hE : MeasurableSet E := by
    rw [show E = ⋂ k : ℕ, ⋃ I₀ : Finset ℕ, ⋂ I ≥ I₀, ⋂ J ≥ I₀,
        {ω : Ω | dist (F I ω) (F J ω) < 1 / ((k : ℝ) + 1)} from by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      rw [show Summable (fun t ↦ f t ω) ↔ CauchySeq (fun I : Finset ℕ ↦ F I ω) from
        ⟨fun h ↦ h.hasSum.cauchySeq, cauchySeq_tendsto_of_complete⟩, Metric.cauchySeq_iff]
      refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨I₀, hI₀⟩ := h k
      exact ⟨I₀, fun I hI J hJ ↦ (hI₀ I hI J hJ).trans hk⟩]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun J ↦ ?_
    exact MeasurableSet.iInter fun _ ↦ measurableSet_lt (continuous_dist.measurable.comp
      ((Finset.measurable_sum I fun t _ ↦ hf t).prodMk (Finset.measurable_sum J fun t _ ↦ hf t)))
      measurable_const
  refine measurable_of_tendsto_metrizable
    (fun n ↦ (Finset.measurable_sum (Finset.range n) fun t _ ↦ hf t).indicator hE)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simpa [hω] using (Summable.hasSum hω).tendsto_sum_nat
  · simp [hω, tsum_eq_zero_of_not_summable hω]
/-- Measurability of `mrpReturn γ`. -/
@[fun_prop] lemma measurable_mrpReturn [MeasurableSpace S] [MeasurableSpace A] (γ : ℝ) :
    Measurable (mrpReturn (S := S) (A := A) γ) :=
  measurable_tsum_nat fun t ↦
    measurable_const.mul ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (t + 1)))
/-- Zero-discount specialization (`Remark 1` of `arXiv:2202.00081v3`):
`mrpReturn 0 ω = (ω 1).2.2`. -/
@[simp] theorem mrpReturn_zero_discount (ω : ℕ → S × A × ℝ) : mrpReturn 0 ω = (ω 1).2.2 := by
  rw [mrpReturn_def, tsum_eq_single 0] <;> simp +contextual
end ReturnSeries
section LawDecompositions
variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
omit [Finite S] [Finite A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
private lemma toMeasure_mrpStateActionInit_diracProb (p : S × A) :
    (mrpStateActionInit (diracProb p) : Measure (S × A × ℝ)) = Measure.dirac (p.1, p.2, 0) := by
  rw [mrpStateActionInit_def, toMeasure_diracProb]
  exact Measure.map_dirac' (by fun_prop : Measurable fun q : S × A ↦ (q.1, q.2, (0 : ℝ))) p
/-- Decomposition of `mrpLaw (diracProb s) ρ π` into a `π s`-weighted mixture of `mrpSALaw`. -/
theorem mrpLaw_dirac_eq_sum_mrpSALaw (s : S) (ρ : MDP S A) (π : Policy S A) :
    let _instA : Fintype A := Fintype.ofFinite A
    mrpLaw (diracProb s) ρ π = ∑ a : A, (π s {a} : ℝ≥0∞) • mrpSALaw (diracProb (s, a)) ρ π := by
  let _instA : Fintype A := Fintype.ofFinite A; rw [mrpLaw_def, Measure.markovChainLaw_eq_comp,
    mrpStateInit_def, toMeasure_diracProb, Measure.dirac_bind Measurable.of_discrete,
    Measure.bind_map (by fun_prop) (Kernel.aemeasurable _), bind_fintype_eq_sum (π s : Measure A) _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Kernel.markovChainKernel_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    mrpSALaw_def, toMeasure_mrpStateActionInit_diracProb]
/-- Decomposition of `mrpLaw μ₀ ρ π` as a `μ₀`-weighted mixture of Dirac-started laws. -/
theorem mrpLaw_eq_sum_dirac (μ₀ : ProbabilityMeasure S) (ρ : MDP S A) (π : Policy S A) :
    let _instS : Fintype S := Fintype.ofFinite S
    mrpLaw μ₀ ρ π = ∑ s : S, (μ₀ {s} : ℝ≥0∞) • mrpLaw (diracProb s) ρ π := by
  let _instS : Fintype S := Fintype.ofFinite S; rw [mrpLaw_def, Measure.markovChainLaw_eq_comp,
    mrpStateInit_def, bind_fintype_eq_sum (μ₀ : Measure S) _, ← Measure.sum_fintype]
  change (Measure.sum _).bind _ = _; rw [Measure.bind_sum _ _ (Kernel.aemeasurable _),
    Measure.sum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Measure.bind_smul _ _ (Kernel.aemeasurable _),
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, mrpLaw_def,
    Measure.markovChainLaw_eq_comp, mrpStateInit_def, toMeasure_diracProb,
    Measure.dirac_bind Measurable.of_discrete]
/-- Decomposition of `mrpSALaw ν₀ ρ π` as a `ν₀`-weighted mixture of Dirac-started laws. -/
theorem mrpSALaw_eq_sum_dirac (ν₀ : ProbabilityMeasure (S × A)) (ρ : MDP S A) (π : Policy S A) :
    let _instS : Fintype S := Fintype.ofFinite S; let _instA : Fintype A := Fintype.ofFinite A
    mrpSALaw ν₀ ρ π = ∑ p : S × A, (ν₀ {p} : ℝ≥0∞) • mrpSALaw (diracProb p) ρ π := by
  let _instS : Fintype S := Fintype.ofFinite S; let _instA : Fintype A := Fintype.ofFinite A
  rw [mrpSALaw_def, Measure.markovChainLaw_eq_comp, mrpStateActionInit_def,
    Measure.bind_map (by fun_prop) (Kernel.aemeasurable _),
    bind_fintype_eq_sum (ν₀ : Measure (S × A)) _]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Kernel.markovChainKernel_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    mrpSALaw_def, toMeasure_mrpStateActionInit_diracProb]
private lemma ae_mrpSALaw_dirac_zero (p : S × A) (ρ : MDP S A) (π : Policy S A) :
    ∀ᵐ ω ∂mrpSALaw (diracProb p) ρ π, ω 0 = (p.1, p.2, 0) := by
  rw [mrpSALaw_def, toMeasure_mrpStateActionInit_diracProb]
  exact markovChainLaw_dirac_ae_apply_zero _ _
private lemma cond_fin_sum_dirac {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (μ : ι → Measure Ω) (w : ι → ℝ≥0∞) (E : Set Ω) (hE : MeasurableSet E)
    (i₀ : ι) (hP : P = ∑ i : ι, w i • μ i) (hw : w i₀ ≠ 0) (hwtop : w i₀ ≠ ⊤)
    (hprob : IsProbabilityMeasure (μ i₀)) (hae : ∀ i : ι, ∀ᵐ ω ∂μ i, (ω ∈ E) ↔ i = i₀) :
    ProbabilityTheory.cond P E = μ i₀ := by
  classical
  have h1 : μ i₀ E = 1 :=
    (prob_compl_eq_zero_iff hE).mp (ae_iff.mp ((hae i₀).mono fun ω hω ↦ by simp [hω]))
  have h0 : ∀ i, i ≠ i₀ → μ i E = 0 := fun i hi ↦ by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp ((hae i).mono fun ω hω ↦ hω.not.mpr hi)
  have hae₀ : ∀ᵐ ω ∂μ i₀, ω ∈ E := (hae i₀).mono fun ω hω ↦ hω.mpr rfl
  have hmass : P E = w i₀ := by
    rw [hP, ← Measure.sum_fintype, Measure.sum_apply _ hE, tsum_fintype, Finset.sum_eq_single i₀]
    · rw [smul_apply, smul_eq_mul, h1, mul_one]
    · intro i _ hi; rw [smul_apply, smul_eq_mul, h0 i hi, mul_zero]
    · simp
  have hrest : P.restrict E = w i₀ • μ i₀ := by
    ext F hF
    rw [Measure.restrict_apply hF, smul_apply, smul_eq_mul, hP, ← Measure.sum_fintype,
      Measure.sum_apply _ (hF.inter hE), tsum_fintype, Finset.sum_eq_single i₀]
    · rw [smul_apply, smul_eq_mul, Set.inter_comm F E, Measure.measure_inter_eq_of_ae hae₀]
    · intro i _ hi
      rw [smul_apply, smul_eq_mul, measure_mono_null Set.inter_subset_right (h0 i hi), mul_zero]
    · simp
  rw [ProbabilityTheory.cond, hmass, hrest, smul_smul, ENNReal.inv_mul_cancel hw hwtop, one_smul]
/-- Conditioning `mrpLaw μ₀ ρ π` on `{ω | (ω 0).1 = s}` recovers `mrpLaw (diracProb s) ρ π`
whenever `0 < (μ₀ : Measure S) {s}`. -/
theorem cond_mrpLaw_state_eq_dirac (μ₀ : ProbabilityMeasure S) (ρ : MDP S A) (π : Policy S A)
    {s : S} (hs : 0 < (μ₀ : Measure S) {s}) :
    ProbabilityTheory.cond (mrpLaw μ₀ ρ π) {ω : ℕ → S × A × ℝ | (ω 0).1 = s} =
      mrpLaw (diracProb s) ρ π := by
  classical
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have hE : MeasurableSet {ω : ℕ → S × A × ℝ | (ω 0).1 = s} :=
    (measurableSet_singleton s).preimage (measurable_fst.comp (measurable_pi_apply 0))
  refine cond_fin_sum_dirac _ _ (fun s' ↦ (μ₀ {s'} : ℝ≥0∞)) _ hE s (mrpLaw_eq_sum_dirac μ₀ ρ π)
    (by simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hs.ne') (by simp)
    inferInstance fun s' ↦ ?_
  rw [mrpLaw_dirac_eq_sum_mrpSALaw, ← Measure.sum_fintype, Measure.ae_sum_iff]; intro a'
  by_cases ha' : (π s' : Measure A) {a'} = 0
  · simp [ha']
  · exact Measure.ae_smul_measure
      ((ae_mrpSALaw_dirac_zero (s', a') ρ π).mono fun ω hω ↦ by simp [hω]) _
omit [Finite S] [Finite A] in private lemma measurableSet_init_stateAction (s : S) (a : A) :
    MeasurableSet {ω : ℕ → S × A × ℝ | (ω 0).1 = s ∧ (ω 0).2.1 = a} :=
  ((measurableSet_singleton s).preimage (measurable_fst.comp (measurable_pi_apply 0))).inter
    ((measurableSet_singleton a).preimage
      ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply 0)))
/-- Conditioning `mrpLaw μ₀ ρ π` on `{ω | (ω 0).1 = s ∧ (ω 0).2.1 = a}` recovers `mrpSALaw
(diracProb (s, a)) ρ π`. -/
theorem cond_mrpLaw_stateAction_eq_dirac (μ₀ : ProbabilityMeasure S) (ρ : MDP S A)
    (π : Policy S A) {s : S} {a : A} (hs : 0 < (μ₀ : Measure S) {s})
    (ha : 0 < (π s : Measure A) {a}) :
    ProbabilityTheory.cond (mrpLaw μ₀ ρ π) {ω : ℕ → S × A × ℝ | (ω 0).1 = s ∧ (ω 0).2.1 = a} =
      mrpSALaw (diracProb (s, a)) ρ π := by
  classical
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have hdecomp : mrpLaw μ₀ ρ π =
      ∑ p : S × A, ((μ₀ : Measure S) {p.1} * (π p.1 : Measure A) {p.2}) •
        mrpSALaw (diracProb p) ρ π := by
    rw [mrpLaw_eq_sum_dirac]; simp_rw [mrpLaw_dirac_eq_sum_mrpSALaw, Finset.smul_sum, smul_smul,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (Fintype.sum_prod_type (f := fun p : S × A ↦
      ((μ₀ : Measure S) {p.1} * (π p.1 : Measure A) {p.2}) • mrpSALaw (diracProb p) ρ π)).symm
  refine cond_fin_sum_dirac _ _ _ _ (measurableSet_init_stateAction s a) (s, a) hdecomp
    (ENNReal.mul_pos hs.ne' ha.ne').ne'
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) inferInstance fun p ↦ ?_
  filter_upwards [ae_mrpSALaw_dirac_zero p ρ π] with ω hω; simp [hω, Prod.ext_iff]
/-- Conditioning `mrpSALaw ν₀ ρ π` on `{ω | (ω 0).1 = s ∧ (ω 0).2.1 = a}` recovers `mrpSALaw
(diracProb (s, a)) ρ π` whenever `0 < (ν₀ : Measure (S × A)) {(s, a)}`. -/
theorem cond_mrpSALaw_eq_dirac (ν₀ : ProbabilityMeasure (S × A)) (ρ : MDP S A) (π : Policy S A)
    {s : S} {a : A} (hsa : 0 < (ν₀ : Measure (S × A)) {(s, a)}) :
    ProbabilityTheory.cond (mrpSALaw ν₀ ρ π)
        {ω : ℕ → S × A × ℝ | (ω 0).1 = s ∧ (ω 0).2.1 = a} =
      mrpSALaw (diracProb (s, a)) ρ π := by
  classical
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  refine cond_fin_sum_dirac _ _ (fun p ↦ (ν₀ {p} : ℝ≥0∞)) _ (measurableSet_init_stateAction s a)
    (s, a) (mrpSALaw_eq_sum_dirac ν₀ ρ π)
    (by simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hsa.ne') (by simp)
    inferInstance fun p ↦ ?_
  filter_upwards [ae_mrpSALaw_dirac_zero p ρ π] with ω hω; simp [hω, Prod.ext_iff]
end LawDecompositions
end CanonicalMRP
/-! ### 2. State and State-Action Transition Chains, Essentiality, and Process Laws -/
section TransitionAndProcessLaw
section Transitions
variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
omit [Finite S] [MeasurableSingletonClass S] in
/-- One-step state transition distributions `P^π(s, ·)` induced by `(ρ, π)`. -/
noncomputable def stateTransition (ρ : MDP S A) (π : Policy S A) :
    S → ProbabilityMeasure S :=
  fun s ↦ ⟨(π s : Measure A).bind fun a ↦ (ρ s a : Measure (S × ℝ)).map Prod.fst,
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun a ↦ ((ρ s a).map Prod.fst).prop)⟩
omit [Finite S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `stateTransition`. -/
lemma stateTransition_def (ρ : MDP S A) (π : Policy S A) (s : S) :
    (stateTransition ρ π s : Measure S) =
      (π s : Measure A).bind fun a ↦ (ρ s a : Measure (S × ℝ)).map Prod.fst := by rfl
omit [Finite S] in
/-- Singleton transition probability under `stateTransition ρ π`. -/
lemma stateTransition_apply_singleton (ρ : MDP S A) (π : Policy S A) (s s' : S) :
    let _instA : Fintype A := Fintype.ofFinite A
    (stateTransition ρ π s : Measure S) {s'} =
      ∑ a : A, (π s : Measure A) {a} * (ρ s a : Measure (S × ℝ)) ({s'} ×ˢ Set.univ) := by
  let _instA : Fintype A := Fintype.ofFinite A; rw [stateTransition_def,
    bind_fintype_eq_sum (π s : Measure A) _, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton s'), tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_fst (measurableSet_singleton s')]
  congr 2; ext ⟨x, r⟩; simp
/-- One-step state-action transition distributions `P^π((s, a), ·)` induced by `(ρ, π)`. -/
noncomputable def stateActionTransition (ρ : MDP S A) (π : Policy S A) :
    S × A → ProbabilityMeasure (S × A) :=
  let inner : S → Measure (S × A) := fun s' ↦ (π s' : Measure A).map fun a' ↦ (s', a')
  fun p ↦ ⟨(ρ p.1 p.2 : Measure (S × ℝ)).bind fun q ↦ inner q.1, isProbabilityMeasure_bind
      ((Measurable.of_discrete : Measurable inner).comp measurable_fst).aemeasurable
      (ae_of_all _ fun q ↦ ((π q.1).map fun a' ↦ (q.1, a')).prop)⟩
omit [Finite A] [MeasurableSingletonClass A] in
/-- Definitional unfolding of `stateActionTransition`. -/
lemma stateActionTransition_def (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) :
    (stateActionTransition ρ π (s, a) : Measure (S × A)) =
      (ρ s a : Measure (S × ℝ)).bind fun q ↦ (π q.1 : Measure A).map fun a' ↦ (q.1, a') := by rfl
/-- Singleton transition probability under `stateActionTransition ρ π`. -/
lemma stateActionTransition_apply_singleton (ρ : MDP S A) (π : Policy S A) (s s' : S) (a a' : A) :
    (stateActionTransition ρ π (s, a) : Measure (S × A)) {(s', a')} =
      (ρ s a : Measure (S × ℝ)) ({s'} ×ˢ Set.univ) * (π s' : Measure A) {a'} := by
  have hm : Measurable (fun q : S × ℝ ↦ (π q.1 : Measure A).map fun a' ↦ (q.1, a')) :=
    (Measurable.of_discrete :
      Measurable fun s'' : S ↦ (π s'' : Measure A).map fun a' ↦ (s'', a')).comp measurable_fst
  rw [stateActionTransition_def,
    Measure.bind_apply (measurableSet_singleton (s', a')) hm.aemeasurable]
  have h_int : (fun q : S × ℝ ↦ ((π q.1 : Measure A).map fun a'' ↦ (q.1, a'')) {(s', a')}) =
      ({s'} ×ˢ (Set.univ : Set ℝ)).indicator (fun _ ↦ (π s' : Measure A) {a'}) := by
    ext ⟨q1, q2⟩
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (s', a'))]
    by_cases hq : q1 = s'
    · subst hq; rw [Set.indicator_of_mem (by simp),
        show (fun a'' : A ↦ (q1, a'')) ⁻¹' {(q1, a')} = {a'} from by ext; simp]
    · rw [Set.indicator_of_notMem (by simp [hq]),
        show (fun a'' : A ↦ (q1, a'')) ⁻¹' {(s', a')} = ∅ from by ext; simp [hq], measure_empty]
  rw [h_int, lintegral_indicator ((measurableSet_singleton s').prod MeasurableSet.univ),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
private lemma reaches_iff_reflTransGen' {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (Q : κ → ProbabilityMeasure κ) (x y : κ) :
    Reaches Q x y ↔ Relation.ReflTransGen (fun u v : κ ↦ (Q u : Measure κ) {v} ≠ 0) x y := by
  let instK : Fintype κ := Fintype.ofFinite κ; rw [reaches_def, Kernel.reaches_def]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · induction m generalizing y with
    | zero =>
      by_cases hxy : x = y
      · subst hxy; exact Relation.ReflTransGen.refl
      · rw [show (transitionKernel Q ^ 0 : Kernel κ κ) = Kernel.id from rfl,
          Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at hm
        simp [hxy] at hm
    | succ m ih =>
      rw [show m + 1 = 1 + m from Nat.add_comm m 1, Kernel.pow_add, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype,
        pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff] at hm
      push Not at hm; obtain ⟨z, _, hz⟩ := hm; rw [mul_ne_zero_iff, transitionKernel_apply] at hz
      exact Relation.ReflTransGen.tail
        (ih z ⟨m, pos_iff_ne_zero.mpr hz.2⟩ (pos_iff_ne_zero.mpr hz.2)) hz.1
  · induction h with
    | refl =>
      exact ⟨0, by rw [show (transitionKernel Q ^ 0 : Kernel κ κ) = Kernel.id from rfl,
        Kernel.id_apply]; simp⟩
    | @tail u v _ huv ih =>
      obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, Kernel.pow_add_apply_pos hm
        (by simpa [pow_one, transitionKernel_apply] using pos_iff_ne_zero.mpr huv)⟩
private lemma reaches_of_step_ne_zero {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {Q : κ → ProbabilityMeasure κ} {x y : κ}
    (h : (Q x : Measure κ) {y} ≠ 0) : Reaches Q x y :=
  (reaches_iff_reflTransGen' Q x y).mpr (Relation.ReflTransGen.single h)
omit [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma exists_policy_action_ne_zero (π : Policy S A) (s : S) :
    ∃ a : A, (π s : Measure A) {a} ≠ 0 := by
  let instA : Fintype A := Fintype.ofFinite A; by_contra! h
  have h1 : (π s : Measure A) Set.univ = 1 := measure_univ
  rw [measure_fintype_eq_sum_dirac (π s : Measure A)] at h1; simp [h] at h1
omit [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma exists_mdp_nextState_ne_zero (ρ : MDP S A) (s : S) (a : A) :
    ∃ s' : S, (ρ s a : Measure (S × ℝ)) ({s'} ×ˢ Set.univ) ≠ 0 := by
  let instS : Fintype S := Fintype.ofFinite S; by_contra! h
  have h1 : (ρ s a : Measure (S × ℝ)) Set.univ = 1 := measure_univ
  have hunion : (⋃ s' ∈ (Finset.univ : Finset S), ({s'} : Set S) ×ˢ (Set.univ : Set ℝ)) =
      Set.univ := by ext ⟨s', r⟩; simp
  rw [← hunion, measure_biUnion_finset
    (fun s₁ _ s₂ _ hs ↦ Set.disjoint_prod.mpr (Or.inl (Set.disjoint_singleton.mpr hs)))
    (fun s' _ ↦ (measurableSet_singleton s').prod MeasurableSet.univ)] at h1; simp [h] at h1
private lemma reaches_stateActionTransition_iff (ρ : MDP S A) (π : Policy S A)
    (s s' : S) (a a' : A) :
    Reaches (stateActionTransition ρ π) (s, a) (s', a') ↔ (s, a) = (s', a') ∨ ∃ s₁ : S,
        (ρ s a : Measure (S × ℝ)) ({s₁} ×ˢ Set.univ) ≠ 0 ∧
        Reaches (stateTransition ρ π) s₁ s' ∧ (π s' : Measure A) {a'} ≠ 0 := by
  let instA : Fintype A := Fintype.ofFinite A
  have hstepSA : ∀ p₁ p₂ : S × A, (stateActionTransition ρ π p₁ : Measure (S × A)) {p₂} ≠ 0 ↔
      (ρ p₁.1 p₁.2 : Measure (S × ℝ)) ({p₂.1} ×ˢ Set.univ) ≠ 0 ∧ (π p₂.1 : Measure A) {p₂.2} ≠ 0 :=
    fun ⟨u, b⟩ ⟨v, c⟩ ↦ by rw [stateActionTransition_apply_singleton, mul_ne_zero_iff]
  have hstepS : ∀ u v : S, (stateTransition ρ π u : Measure S) {v} ≠ 0 ↔
      ∃ b : A, (π u : Measure A) {b} ≠ 0 ∧ (ρ u b : Measure (S × ℝ)) ({v} ×ˢ Set.univ) ≠ 0 :=
    fun u v ↦ by
      rw [stateTransition_apply_singleton, ne_eq, Finset.sum_eq_zero_iff]; push Not
      simp only [Finset.mem_univ, true_and, mul_ne_zero_iff]
  rw [reaches_iff_reflTransGen']; refine ⟨fun h ↦ ?_, ?_⟩
  · suffices ∀ p₁ p₂ : S × A, Relation.ReflTransGen
        (fun u v : S × A ↦ (stateActionTransition ρ π u : Measure (S × A)) {v} ≠ 0) p₁ p₂ →
        p₁ = p₂ ∨ ∃ s₁ : S, (ρ p₁.1 p₁.2 : Measure (S × ℝ)) ({s₁} ×ˢ Set.univ) ≠ 0 ∧
          Reaches (stateTransition ρ π) s₁ p₂.1 ∧ (π p₂.1 : Measure A) {p₂.2} ≠ 0 from
      this (s, a) (s', a') h
    intro p₁ p₂ h'; induction h' with
    | refl => exact Or.inl rfl
    | @tail u v _ huv ih =>
      obtain ⟨huv1, huv2⟩ := (hstepSA u v).mp huv
      rcases ih with rfl | ⟨s₁, hs₁, hreach, hub⟩
      · exact Or.inr ⟨v.1, huv1, reaches_refl _ v.1, huv2⟩
      · exact Or.inr ⟨s₁, hs₁, hreach.trans
          (reaches_of_step_ne_zero ((hstepS u.1 v.1).mpr ⟨u.2, hub, huv1⟩)), huv2⟩
  · rintro (h_eq | ⟨s₁, hs₁, hreach, ha'⟩)
    · rw [h_eq]
    · rw [reaches_iff_reflTransGen'] at hreach
      suffices ∀ v : S, Relation.ReflTransGen
          (fun u w : S ↦ (stateTransition ρ π u : Measure S) {w} ≠ 0) s₁ v →
          ∀ c : A, (π v : Measure A) {c} ≠ 0 → Relation.ReflTransGen
            (fun p₁ p₂ : S × A ↦ (stateActionTransition ρ π p₁ : Measure (S × A)) {p₂} ≠ 0)
            (s, a) (v, c) from this s' hreach a' ha'
      intro v huv; induction huv with
      | refl =>
        exact fun c hc ↦ Relation.ReflTransGen.single ((hstepSA (s, a) (s₁, c)).mpr ⟨hs₁, hc⟩)
      | @tail w z _ hwz ih =>
        intro c hc; obtain ⟨b, hb, hwz_b⟩ := (hstepS w z).mp hwz
        exact Relation.ReflTransGen.tail (ih b hb) ((hstepSA (w, b) (z, c)).mpr ⟨hwz_b, hc⟩)
/-- Key essentiality equivalence connecting state-action pairs `(s, a)` under
`stateActionTransition ρ π` and states `s` under `stateTransition ρ π`: `(s, a)` is essential if
and only if `s` is essential and `π s {a} > 0`. -/
theorem isEssential_stateActionTransition_iff (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) :
    IsEssential (stateActionTransition ρ π) (s, a) ↔
      IsEssential (stateTransition ρ π) s ∧ 0 < (π s : Measure A) {a} := by
  let instA : Fintype A := Fintype.ofFinite A; have hSstep : ∀ u v b, (π u : Measure A) {b} ≠ 0 →
      (ρ u b : Measure (S × ℝ)) ({v} ×ˢ Set.univ) ≠ 0 → Reaches (stateTransition ρ π) u v :=
    fun u v b hb hρ ↦ reaches_of_step_ne_zero (by
      rw [stateTransition_apply_singleton, ne_eq, Finset.sum_eq_zero_iff]; push Not
      exact ⟨b, Finset.mem_univ b, mul_ne_zero hb hρ⟩)
  constructor
  · intro hSA
    obtain ⟨s₁, hs₁⟩ := exists_mdp_nextState_ne_zero ρ s a
    obtain ⟨a₁, ha₁⟩ := exists_policy_action_ne_zero π s₁
    have hback := (reaches_stateActionTransition_iff ρ π s₁ s a₁ a).mp
      (hSA (s₁, a₁) ((reaches_stateActionTransition_iff ρ π s s₁ a a₁).mpr
        (Or.inr ⟨s₁, hs₁, reaches_refl _ s₁, ha₁⟩)))
    have ha_pos : 0 < (π s : Measure A) {a} := by
      rcases hback with h_eq | ⟨_, _, _, ha_ne⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h_eq; rw [← h1, ← h2]; exact pos_iff_ne_zero.mpr ha₁
      · exact pos_iff_ne_zero.mpr ha_ne
    have hs₁s : Reaches (stateTransition ρ π) s₁ s := by
      rcases hback with h_eq | ⟨s₂, hs₂, hs₂s, _⟩
      · rw [(Prod.mk.inj h_eq).1]
      · exact (hSstep s₁ s₂ a₁ ha₁ hs₂).trans hs₂s
    refine ⟨fun s' hss' ↦ ?_, ha_pos⟩; obtain ⟨a', ha'⟩ := exists_policy_action_ne_zero π s'
    rcases (reaches_stateActionTransition_iff ρ π s' s a' a).mp
      (hSA (s', a') ((reaches_stateActionTransition_iff ρ π s s' a a').mpr
        (Or.inr ⟨s₁, hs₁, hs₁s.trans hss', ha'⟩))) with h_eq | ⟨s₂, hs₂, hs₂s, _⟩
    · rw [(Prod.mk.inj h_eq).1]; exact reaches_refl _ s
    · exact (hSstep s' s₂ a' ha' hs₂).trans hs₂s
  · rintro ⟨hS, ha_pos⟩ ⟨s', a'⟩ hreach
    rcases (reaches_stateActionTransition_iff ρ π s s' a a').mp hreach with h_eq |
      ⟨s₁, hs₁, hs₁s', ha'⟩
    · rw [h_eq]; exact reaches_refl _ _
    · obtain ⟨s₂, hs₂⟩ := exists_mdp_nextState_ne_zero ρ s' a'
      exact (reaches_stateActionTransition_iff ρ π s' s a' a).mpr (Or.inr
        ⟨s₂, hs₂, hS s₂ (((hSstep s s₁ a ha_pos.ne' hs₁).trans hs₁s').trans
          (hSstep s' s₂ a' ha' hs₂)), ha_pos.ne'⟩)
end Transitions

section EssentialityConjugacy
variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
private lemma isEssential_bellmanTransition_of_apply_eq {κ : Type*} [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (P : κ → ProbabilityMeasure κ)
    (pairLaw : Fin (Fintype.card κ) → ProbabilityMeasure (ℝ × Fin (Fintype.card κ)))
    (hstep : ∀ i j : Fin (Fintype.card κ),
      (bellmanTransition pairLaw i : Measure (Fin (Fintype.card κ))) {j} =
        (P ((Fintype.equivFin κ).symm i) : Measure κ) {(Fintype.equivFin κ).symm j})
    (i : Fin (Fintype.card κ)) :
    IsEssential (bellmanTransition pairLaw) i ↔ IsEssential P ((Fintype.equivFin κ).symm i) := by
  let e := Fintype.equivFin κ; have hreach : ∀ u v : Fin (Fintype.card κ),
      Reaches (bellmanTransition pairLaw) u v ↔ Reaches P (e.symm u) (e.symm v) := fun u v ↦ by
    rw [reaches_iff_reflTransGen', reaches_iff_reflTransGen']; simp_rw [hstep]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail _ _ _ hxy ih => exact Relation.ReflTransGen.tail ih hxy
    · suffices ∀ x y : κ, Relation.ReflTransGen (fun a b : κ ↦ (P a : Measure κ) {b} ≠ 0) x y →
          Relation.ReflTransGen (fun a b : Fin (Fintype.card κ) ↦
            (P (e.symm a) : Measure κ) {e.symm b} ≠ 0) (e x) (e y) by
        have h' := this (e.symm u) (e.symm v) h; rwa [e.apply_symm_apply, e.apply_symm_apply] at h'
      intro x y hxy; induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        exact Relation.ReflTransGen.tail ih (by rwa [e.symm_apply_apply, e.symm_apply_apply])
  refine ⟨fun hi s' hs' ↦ e.symm_apply_apply s' ▸ (hreach (e s') i).mp
    (hi (e s') ((hreach i (e s')).mpr (by rw [e.symm_apply_apply]; exact hs'))),
    fun hs j hj ↦ (hreach j i).mpr (hs (e.symm j) ((hreach i j).mp hj))⟩
/-- Essentiality under `bellmanTransition (stateReturnPairLaw ρ π)` vs `stateTransition ρ π`. -/
theorem isEssential_bellmanTransition_stateReturnPairLaw_iff (ρ : MDP S A) (π : Policy S A)
    (i : Fin (Fintype.card S)) :
    IsEssential (bellmanTransition (stateReturnPairLaw ρ π)) i ↔
      IsEssential (stateTransition ρ π) ((Fintype.equivFin S).symm i) :=
  isEssential_bellmanTransition_of_apply_eq (stateTransition ρ π) (stateReturnPairLaw ρ π)
    (fun i j ↦ by
      rw [toMeasure_bellmanTransition_apply_singleton, transProb_def,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        stateReturnPairLaw_apply ρ π i j MeasurableSet.univ, stateTransition_apply_singleton]
      exact Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim (α := Fintype A) _ _))
        fun a _ ↦ by rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]) i
/-- Essentiality under `bellmanTransition (stateActionReturnPairLaw ρ π)` vs
`stateActionTransition ρ π`. -/
theorem isEssential_bellmanTransition_stateActionReturnPairLaw_iff (ρ : MDP S A) (π : Policy S A)
    (i : Fin (Fintype.card (S × A))) :
    IsEssential (bellmanTransition (stateActionReturnPairLaw ρ π)) i ↔
      IsEssential (stateActionTransition ρ π) ((Fintype.equivFin (S × A)).symm i) :=
  isEssential_bellmanTransition_of_apply_eq (stateActionTransition ρ π)
    (stateActionReturnPairLaw ρ π) (fun i j ↦ by
      rw [toMeasure_bellmanTransition_apply_singleton, transProb_def,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        stateActionReturnPairLaw_apply ρ π i j MeasurableSet.univ]
      rcases h_ej : (Fintype.equivFin (S × A)).symm j with ⟨s', a'⟩
      rw [stateActionTransition_apply_singleton,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]) i
/-- `logPlus |r|` integrability on essential state-action pairs vs `stateReturnPairLaw ρ π`. -/
theorem essential_stateAction_logPlus_iff (ρ : MDP S A) (π : Policy S A) :
    (∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
        Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ))) ↔
      (∀ i : Fin (Fintype.card S), IsEssential (bellmanTransition (stateReturnPairLaw ρ π)) i →
        Integrable (fun p : ℝ × Fin (Fintype.card S) ↦ logPlus |p.1|)
          (stateReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card S)))) := by
  let e := Fintype.equivFin S
  have hmeas_log : Measurable (fun p : ℝ × Fin (Fintype.card S) ↦ logPlus |p.1|) :=
    (measurable_logPlus.comp continuous_abs.measurable).comp measurable_fst
  have hmap_meas : Measurable (fun q : S × ℝ ↦ (q.2, e q.1)) :=
    measurable_snd.prodMk ((Measurable.of_discrete : Measurable e).comp measurable_fst)
  have hint_s : ∀ s : S, Integrable (fun p : ℝ × Fin (Fintype.card S) ↦ logPlus |p.1|)
        (stateReturnPairLaw ρ π (e s) : Measure (ℝ × Fin (Fintype.card S))) ↔
      ∀ a : A, 0 < (π s : Measure A) {a} →
        Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ s a : Measure (S × ℝ)) := fun s ↦ by
    rw [stateReturnPairLaw_def, e.symm_apply_apply, bind_fintype_eq_sum (π s : Measure A) _,
      integrable_finsetSum_measure]
    refine ⟨fun h a ha ↦ (integrable_map_measure hmeas_log.aestronglyMeasurable
        hmap_meas.aemeasurable).mp ((integrable_smul_measure ha.ne' (measure_ne_top _ _)).mp
        (h a (Finset.mem_univ a))), fun h a _ ↦ ?_⟩
    by_cases ha : (π s : Measure A) {a} = 0
    · simp [ha]
    · exact (integrable_smul_measure ha (measure_ne_top _ _)).mpr
        ((integrable_map_measure hmeas_log.aestronglyMeasurable hmap_meas.aemeasurable).mpr
          (h a (pos_iff_ne_zero.mpr ha)))
  refine ⟨fun h i hi ↦ ?_, fun h ⟨s, a⟩ hp ↦ ?_⟩
  · rw [← e.apply_symm_apply i, hint_s]
    exact fun a ha ↦ h (e.symm i, a) ((isEssential_stateActionTransition_iff ρ π (e.symm i) a).mpr
      ⟨(isEssential_bellmanTransition_stateReturnPairLaw_iff ρ π i).mp hi, ha⟩)
  · obtain ⟨hs, ha⟩ := (isEssential_stateActionTransition_iff ρ π s a).mp hp
    exact (hint_s s).mp (h (e s) ((isEssential_bellmanTransition_stateReturnPairLaw_iff ρ π
      (e s)).mpr (by rw [e.symm_apply_apply]; exact hs))) a ha
private lemma stateActionReturnPairLaw_map_fst (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) :
    ((stateActionReturnPairLaw ρ π (Fintype.equivFin (S × A) (s, a)) :
      Measure (ℝ × Fin (Fintype.card (S × A))))).map Prod.fst =
      (ρ s a : Measure (S × ℝ)).map Prod.snd := by
  let e := Fintype.equivFin (S × A); rw [stateActionReturnPairLaw_def, e.symm_apply_apply,
    Measure.map_bind (measurable_stateActionReturn_inner π e).aemeasurable
      measurable_fst.aemeasurable]
  have h_inner : (fun q : S × ℝ ↦
      ((π q.1 : Measure A).map fun a' ↦ (q.2, e (q.1, a'))).map Prod.fst) =
      fun q : S × ℝ ↦ Measure.dirac q.2 := by
    ext q; rw [Measure.map_map measurable_fst Measurable.of_discrete]; simp [Function.comp_def]
  rw [h_inner, Measure.bind_dirac_eq_map _ measurable_snd]
/-- `logPlus |r|` integrability on essential state-action pairs vs
`stateActionReturnPairLaw ρ π`. -/
theorem essential_stateAction_logPlus_iff_stateActionReturnPairLaw (ρ : MDP S A) (π : Policy S A) :
    (∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
        Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ))) ↔
      (∀ i : Fin (Fintype.card (S × A)),
        IsEssential (bellmanTransition (stateActionReturnPairLaw ρ π)) i →
        Integrable (fun p : ℝ × Fin (Fintype.card (S × A)) ↦ logPlus |p.1|)
          (stateActionReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card (S × A))))) := by
  let e := Fintype.equivFin (S × A); have hmeas_log : Measurable (fun r : ℝ ↦ logPlus |r|) :=
    measurable_logPlus.comp continuous_abs.measurable
  have hint_p : ∀ p : S × A, Integrable (fun u : ℝ × Fin (Fintype.card (S × A)) ↦ logPlus |u.1|)
        (stateActionReturnPairLaw ρ π (e p) : Measure (ℝ × Fin (Fintype.card (S × A)))) ↔
      Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ)) := fun ⟨s, a⟩ ↦ by
    change Integrable ((fun r : ℝ ↦ logPlus |r|) ∘ Prod.fst) _ ↔
      Integrable ((fun r : ℝ ↦ logPlus |r|) ∘ Prod.snd) _
    rw [← integrable_map_measure hmeas_log.aestronglyMeasurable measurable_fst.aemeasurable,
      stateActionReturnPairLaw_map_fst,
      integrable_map_measure hmeas_log.aestronglyMeasurable measurable_snd.aemeasurable]
  refine ⟨fun h i hi ↦ e.apply_symm_apply i ▸ (hint_p (e.symm i)).mpr
      (h (e.symm i) ((isEssential_bellmanTransition_stateActionReturnPairLaw_iff ρ π i).mp hi)),
    fun h p hp ↦ (hint_p p).mp (h (e p)
      ((isEssential_bellmanTransition_stateActionReturnPairLaw_iff ρ π (e p)).mpr
        (by rw [e.symm_apply_apply]; exact hp)))⟩
end EssentialityConjugacy
section ProcessLawEquivalence
variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
omit [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
  [MeasurableSingletonClass A] in
private def bellmanToMRP (e : S × A ≃ Fin (Fintype.card (S × A)))
    (ω : BellmanProcessSpace (Fintype.card (S × A))) : ℕ → S × A × ℝ
  | 0 => ((e.symm (ω.1 0)).1, (e.symm (ω.1 0)).2, 0)
  | t + 1 => ((e.symm (ω.1 (t + 1))).1, (e.symm (ω.1 (t + 1))).2, ω.2 ((ω.1 t, ω.1 (t + 1)), t))
omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
private lemma measurable_bellmanToMRP (e : S × A ≃ Fin (Fintype.card (S × A))) (t : ℕ) :
    Measurable (fun ω : BellmanProcessSpace (Fintype.card (S × A)) ↦ bellmanToMRP e ω t) := by
  have hm : ∀ k : ℕ, Measurable (fun ω : BellmanProcessSpace (Fintype.card (S × A)) ↦
      e.symm (ω.1 k)) := fun k ↦
    (Measurable.of_discrete : Measurable e.symm).comp ((measurable_pi_apply k).comp measurable_fst)
  cases t with
  | zero =>
    exact (measurable_fst.comp (hm 0)).prodMk ((measurable_snd.comp (hm 0)).prodMk measurable_const)
  | succ t =>
    refine (measurable_fst.comp (hm (t + 1))).prodMk ((measurable_snd.comp (hm (t + 1))).prodMk ?_)
    exact measurable_modulatedTerm (κ := Fin (Fintype.card (S × A)) × Fin (Fintype.card (S × A)))
      (X := fun q (ω : BellmanProcessSpace (Fintype.card (S × A))) ↦ ω.2 (q, t))
      (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp measurable_fst)
      fun q ↦ (measurable_pi_apply (q, t)).comp measurable_snd
private lemma measure_eq_sum_fin_fiber {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (M : Measure Ω) {f : Ω → ι} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A) :
    M A = ∑ u : ι, M (A ∩ {z | f z = u}) := by
  have hUnion : A = ⋃ u ∈ (Finset.univ : Finset ι), (A ∩ {z : Ω | f z = u}) := by ext z; simp
  conv_lhs => rw [hUnion]
  exact measure_biUnion_finset
    (fun u₁ _ u₂ _ hu ↦ Set.disjoint_left.mpr fun z ⟨_, h1⟩ ⟨_, h2⟩ ↦ hu (h1.symm.trans h2))
    fun u _ ↦ hA.inter ((measurableSet_singleton u).preimage hf)
private lemma bellmanChain_prefix_snoc {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (n : ℕ)
    (u : Fin (n + 1) → Fin d) (l : Fin d) :
    let P_chain := markovChainLaw (ν₀ : Measure (Fin d))
      (transitionKernel (bellmanTransition pairLaw))
    P_chain ({x | (fun i : Fin (n + 1) ↦ x i) = u} ∩ {x | x (n + 1) = l}) =
      P_chain {x | (fun i : Fin (n + 1) ↦ x i) = u} *
        (transProb pairLaw (u (Fin.last n)) l : ℝ≥0∞) := by
  intro P_chain
  rw [show ({x : ℕ → Fin d | (fun i : Fin (n + 1) ↦ x i) = u} ∩ {x | x (n + 1) = l}) =
      (fun (x : ℕ → Fin d) (t : Fin (n + 2)) ↦ x t) ⁻¹' {Fin.snoc u l} from by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, funext_iff]
      exact ⟨fun ⟨hu, hl⟩ t ↦ Fin.lastCases (by simpa using hl) (fun s ↦ by simpa using hu s) t,
        fun h ↦ ⟨fun s ↦ by simpa using h s.castSucc, by simpa using h (Fin.last (n + 1))⟩⟩,
    show {x : ℕ → Fin d | (fun i : Fin (n + 1) ↦ x i) = u} =
      (fun (x : ℕ → Fin d) (t : Fin (n + 1)) ↦ x t) ⁻¹' {u} from rfl,
    ← Measure.map_apply (f := fun (x : ℕ → Fin d) (t : Fin (n + 2)) ↦ x t)
      (by fun_prop) (measurableSet_singleton _),
    ← Measure.map_apply (f := fun (x : ℕ → Fin d) (t : Fin (n + 1)) ↦ x t)
      (by fun_prop) (measurableSet_singleton _),
    markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton,
    Fin.prod_univ_castSucc]
  simp only [Fin.succ_last, Fin.succ_castSucc, ← Fin.castSucc_zero, Fin.snoc_castSucc,
    Fin.snoc_last, transitionKernel_bellmanTransition_apply_singleton]
  exact (mul_assoc (_ : ℝ≥0∞) _ _).symm
private lemma hasLaw_bellmanToMRP_stateAction (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) :
    let e := Fintype.equivFin (S × A)
    HasLaw (fun (ω : BellmanProcessSpace (Fintype.card (S × A))) t ↦ bellmanToMRP e ω t)
      (mrpSALaw (diracProb (s, a)) ρ π)
      (bellmanProcessMeasure (diracStateMeasure (e (s, a))) (stateActionReturnPairLaw ρ π)) := by
  intro e; let d := Fintype.card (S × A); let pairLaw := stateActionReturnPairLaw ρ π
  let P := bellmanProcessMeasure (diracStateMeasure (e (s, a))) pairLaw
  let P_chain := markovChainLaw (diracStateMeasure (e (s, a)) : Measure (Fin d))
    (transitionKernel (bellmanTransition pairLaw))
  let P_rew := Measure.infinitePi fun q : (Fin d × Fin d) × ℕ ↦
    (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)
  let X : ℕ → BellmanProcessSpace d → S × A × ℝ := fun t ω ↦ bellmanToMRP e ω t
  have hX : ∀ t, Measurable (X t) := measurable_bellmanToMRP e
  rw [mrpSALaw_def, toMeasure_mrpStateActionInit_diracProb]
  refine (hasLaw_markovChainLaw_iff (Measure.dirac (s, a, 0)) (mrpStepKernel ρ π)
    fun t ↦ (hX t).aemeasurable).mpr ⟨?_, fun n ↦ ?_⟩
  · have h0 : ∀ᵐ x ∂P_chain, x 0 = e (s, a) := by
      dsimp only [P_chain]; rw [toMeasure_diracStateMeasure]
      exact markovChainLaw_dirac_ae_apply_zero _ (e (s, a))
    have hae : (fun ω : BellmanProcessSpace d ↦ X 0 ω) =ᵐ[P] fun _ ↦ (s, a, 0) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with ω hω
      simp [X, bellmanToMRP, hω, e.symm_apply_apply]
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  · refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    let prefX : BellmanProcessSpace d → Fin (n + 1) → S × A × ℝ := fun ω i ↦ X i.1 ω
    have hprefX : Measurable prefX := measurable_pi_iff.2 fun i ↦ hX i.1
    rw [Measure.map_apply (hprefX.prodMk (hX (n + 1))) (hE.prod hF),
      Measure.compProd_apply_prod hE hF, prefixLaw_def, blockLaw_def,
      setLIntegral_map (f := fun w : Fin (n + 1) → S × A × ℝ ↦
        ((mrpStepKernel ρ π).comap (fun y : Fin (n + 1) → S × A × ℝ ↦ y (Fin.last n))
          (measurable_pi_apply (Fin.last n)) w) F) hE (Kernel.measurable_coe _ hF) hprefX]
    let projChain : BellmanProcessSpace d → Fin (n + 1) → Fin d := fun ω i ↦ ω.1 i
    have hprojChain : Measurable projChain :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp measurable_fst
    have hpreE : MeasurableSet (prefX ⁻¹' E) := hprefX hE
    have hpreEF : MeasurableSet ((fun ω ↦ (prefX ω, X (n + 1) ω)) ⁻¹' (E ×ˢ F)) :=
      (hprefX.prodMk (hX (n + 1))) (hE.prod hF)
    let K_F : Fin d → ℝ≥0∞ := fun q ↦ (mrpStepKernel ρ π ((e.symm q).1, (e.symm q).2, 0)) F
    have hXlast : ∀ ω : BellmanProcessSpace d,
        ((prefX ω (Fin.last n)).1, (prefX ω (Fin.last n)).2.1) = e.symm (ω.1 n) := fun ω ↦ by
      rcases n with _ | m <;> simp [prefX, X, bellmanToMRP]
    have hkernel_val : ∀ ω : BellmanProcessSpace d,
        ((mrpStepKernel ρ π).comap (fun y : Fin (n + 1) → S × A × ℝ ↦ y (Fin.last n))
          (measurable_pi_apply (Fin.last n)) (prefX ω)) F = K_F (ω.1 n) := fun ω ↦ by
      rw [Kernel.comap_apply]
      have h1 : (prefX ω (Fin.last n)).1 = (e.symm (ω.1 n)).1 := congrArg Prod.fst (hXlast ω)
      have h2 : (prefX ω (Fin.last n)).2.1 = (e.symm (ω.1 n)).2 := congrArg Prod.snd (hXlast ω)
      change (mrpStepKernel ρ π ((prefX ω (Fin.last n)).1, (prefX ω (Fin.last n)).2.1,
        (prefX ω (Fin.last n)).2.2)) F = _
      rw [h1, h2]; rfl
    simp_rw [hkernel_val]
    rw [measure_eq_sum_fin_fiber P hprojChain hpreEF,
      ← lintegral_indicator (f := fun ω : BellmanProcessSpace d ↦ K_F (ω.1 n)) hpreE]
    have hsum_rhs : (∫⁻ ω, (prefX ⁻¹' E).indicator (fun ω ↦ K_F (ω.1 n)) ω ∂P) =
        ∑ u : Fin (n + 1) → Fin d,
          P ((prefX ⁻¹' E) ∩ {ω | projChain ω = u}) * K_F (u (Fin.last n)) := by
      have hind_eq : (prefX ⁻¹' E).indicator (fun ω ↦ K_F (ω.1 n)) =
          fun ω ↦ ∑ u : Fin (n + 1) → Fin d,
            ((prefX ⁻¹' E) ∩ projChain ⁻¹' {u}).indicator (fun _ ↦ K_F (u (Fin.last n))) ω := by
        ext ω
        by_cases hω : prefX ω ∈ E
        · rw [Set.indicator_of_mem (show ω ∈ prefX ⁻¹' E from hω),
            Finset.sum_eq_single_of_mem (projChain ω) (Finset.mem_univ _)]
          · rw [Set.indicator_of_mem
              (show ω ∈ prefX ⁻¹' E ∩ projChain ⁻¹' {projChain ω} from ⟨hω, rfl⟩)]; rfl
          · intro u _ hu
            exact Set.indicator_of_notMem
              (fun h : ω ∈ prefX ⁻¹' E ∩ projChain ⁻¹' {u} ↦ hu h.2.symm) _
        · rw [Set.indicator_of_notMem (show ω ∉ prefX ⁻¹' E from hω)]
          exact (Finset.sum_eq_zero fun u _ ↦
            Set.indicator_of_notMem (fun h : ω ∈ prefX ⁻¹' E ∩ projChain ⁻¹' {u} ↦ hω h.1) _).symm
      rw [hind_eq, lintegral_finsetSum Finset.univ fun u _ ↦ measurable_const.indicator
        (hpreE.inter ((measurableSet_singleton u).preimage hprojChain))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [lintegral_indicator_const (hpreE.inter ((measurableSet_singleton u).preimage hprojChain)),
        mul_comm]; rfl
    rw [hsum_rhs]; refine Finset.sum_congr rfl fun u _ ↦ ?_; let k : Fin d := u (Fin.last n)
    let E_u : Set (ℕ → Fin d) := {x | (fun i : Fin (n + 1) ↦ x i) = u}
    let fromU : (((Fin d × Fin d) × ℕ) → ℝ) → Fin (n + 1) → S × A × ℝ :=
      fun y i ↦ Fin.cases ((e.symm (u 0)).1, (e.symm (u 0)).2, 0)
        (fun t : Fin n ↦ ((e.symm (u t.succ)).1, (e.symm (u t.succ)).2,
          y ((u t.castSucc, u t.succ), t.1))) i
    have hpref_on_u : ∀ {ω : BellmanProcessSpace d}, projChain ω = u → prefX ω = fromU ω.2 := by
      intro ω hu; funext i; refine Fin.cases ?_ (fun t ↦ ?_) i
      · have h0 : ω.1 0 = u 0 := congrFun hu 0; simp [prefX, X, bellmanToMRP, h0, fromU]
      · have hc : ω.1 t.1 = u t.castSucc := congrFun hu t.castSucc
        have hs : ω.1 (t.1 + 1) = u t.succ := congrFun hu t.succ
        simp [prefX, X, bellmanToMRP, hc, hs, fromU]
    have hrhs_term : P ((prefX ⁻¹' E) ∩ {ω | projChain ω = u}) =
        P_chain E_u * P_rew (fromU ⁻¹' E) := by
      rw [show (prefX ⁻¹' E) ∩ {ω | projChain ω = u} = E_u ×ˢ (fromU ⁻¹' E) from by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, E_u]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rwa [← hpref_on_u h2]⟩,
          fun ⟨h2, h1⟩ ↦ ⟨by rwa [hpref_on_u h2], h2⟩⟩]
      dsimp only [P]; rw [bellmanProcessMeasure_def, Measure.prod_prod]
    have hsum_lhs := measure_eq_sum_fin_fiber P (f := fun ω : BellmanProcessSpace d ↦ ω.1 (n + 1))
      ((measurable_pi_apply (n + 1)).comp measurable_fst)
      (hpreEF.inter ((measurableSet_singleton u).preimage hprojChain))
    have hset_u : projChain ⁻¹' {u} = {z | projChain z = u} := rfl
    rw [hset_u] at hsum_lhs; rw [hrhs_term, mul_assoc, hsum_lhs]
    let F_r : Fin d → Set ℝ := fun l ↦ {r | ((e.symm l).1, (e.symm l).2, r) ∈ F}
    have hlhs_l : ∀ l : Fin d, P ((((fun ω ↦ (prefX ω, X (n + 1) ω)) ⁻¹' (E ×ˢ F)) ∩
          {ω | projChain ω = u}) ∩ {ω | ω.1 (n + 1) = l}) =
        P_chain E_u * ((transProb pairLaw k l : ℝ≥0∞) *
          (P_rew (fromU ⁻¹' E) * (condRewardLaw pairLaw k l : Measure ℝ) (F_r l))) := fun l ↦ by
      let F_l : Set (ℕ → Fin d) := {x | x (n + 1) = l}
      let G_l : Set (((Fin d × Fin d) × ℕ) → ℝ) := {y | y ((k, l), n) ∈ F_r l}
      rw [show (((fun ω ↦ (prefX ω, X (n + 1) ω)) ⁻¹' (E ×ˢ F)) ∩ {ω | projChain ω = u}) ∩
          {ω | ω.1 (n + 1) = l} = (E_u ∩ F_l) ×ˢ ((fromU ⁻¹' E) ∩ G_l) from by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
          E_u, F_l, G_l, F_r]
        refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨h3, h4⟩, ⟨by rwa [← hpref_on_u h3], ?_⟩⟩,
          fun ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩ ↦ ⟨⟨⟨by rwa [hpref_on_u h3], ?_⟩, h3⟩, h4⟩⟩ <;>
          { have hn : ω.1 n = k := by simpa [projChain, k] using congrFun h3 (Fin.last n)
            simpa only [X, bellmanToMRP, hn, h4] using h2 }]
      dsimp only [P]; rw [bellmanProcessMeasure_def, Measure.prod_prod]
      have hrew_ind : P_rew ((fromU ⁻¹' E) ∩ G_l) =
          P_rew (fromU ⁻¹' E) * (condRewardLaw pairLaw k l : Measure ℝ) (F_r l) := by
        let I₁ := Finset.univ.image fun t : Fin n ↦ ((u t.castSucc, u t.succ), t.1)
        have hdisj : Disjoint I₁ {((k, l), n)} := by
          rw [Finset.disjoint_singleton_right]; rintro hmem
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem; exact t.isLt.ne (congrArg Prod.snd ht)
        have hind_sub := (iIndepFun_infinitePi
          (P := fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
          (X := fun _ r ↦ r) (fun _ ↦ measurable_id)).indepFun_finset I₁ {((k, l), n)} hdisj
          fun q ↦ measurable_pi_apply q
        let φ₁ : (↥I₁ → ℝ) → Fin (n + 1) → S × A × ℝ := fun w i ↦
          Fin.cases ((e.symm (u 0)).1, (e.symm (u 0)).2, 0) (fun t : Fin n ↦
            ((e.symm (u t.succ)).1, (e.symm (u t.succ)).2, w ⟨((u t.castSucc, u t.succ), t.1),
              Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)) i
        have hφ₁ : Measurable φ₁ := measurable_pi_iff.2 fun i ↦ Fin.cases measurable_const
          (fun t ↦ measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply _))) i
        have hind := hind_sub.comp hφ₁ (measurable_pi_apply
          (⟨((k, l), n), Finset.mem_singleton_self _⟩ : ↥({((k, l), n)} : Finset _)))
        have heq₁ : φ₁ ∘ (fun y : ((Fin d × Fin d) × ℕ) → ℝ ↦ fun q : ↥I₁ ↦ y q.1) = fromU := by
          funext y i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [heq₁] at hind
        have hSl : MeasurableSet (F_r l) :=
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hF
        have hG : G_l = ((fun f : ↥({((k, l), n)} : Finset ((Fin d × Fin d) × ℕ)) → ℝ ↦
            f ⟨((k, l), n), Finset.mem_singleton_self _⟩) ∘
              (fun y : ((Fin d × Fin d) × ℕ) → ℝ ↦ fun q ↦ y q.1)) ⁻¹' F_r l := rfl
        rw [hG, hind.measure_inter_preimage_eq_mul E _ hE hSl]
        change P_rew (fromU ⁻¹' E) *
          P_rew ((fun y : ((Fin d × Fin d) × ℕ) → ℝ ↦ y ((k, l), n)) ⁻¹' F_r l) = _
        rw [← Measure.map_apply (measurable_pi_apply ((k, l), n)) hSl, Measure.infinitePi_map_eval]
      rw [bellmanChain_prefix_snoc (diracStateMeasure (e (s, a))) pairLaw n u l,
        hrew_ind, mul_assoc]
    rw [Finset.sum_congr rfl fun l _ ↦ hlhs_l l, ← Finset.mul_sum]; congr 1
    simp_rw [mul_left_comm _ (P_rew (fromU ⁻¹' E)), ← Finset.mul_sum]; congr 1
    let φ : ℝ × Fin d → S × A × ℝ := fun z ↦ ((e.symm z.2).1, (e.symm z.2).2, z.1)
    have hφ : Measurable φ :=
      ((Measurable.of_discrete : Measurable fun j ↦ (e.symm j).1).comp measurable_snd).prodMk
        (((Measurable.of_discrete : Measurable fun j ↦ (e.symm j).2).comp measurable_snd).prodMk
          measurable_fst)
    have hmap_mrp : ((pairLaw k : Measure (ℝ × Fin d))).map φ =
        mrpStepKernel ρ π ((e.symm k).1, (e.symm k).2, 0) := by
      dsimp only [pairLaw]; rw [stateActionReturnPairLaw_def, mrpStepKernel_def,
        Measure.map_bind (measurable_stateActionReturn_inner π e).aemeasurable hφ.aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun q ↦ ?_)
      dsimp only; rw [Measure.map_map hφ Measurable.of_discrete]
      congr 1; funext a'; simp [φ, e.symm_apply_apply]
    dsimp only [K_F, k]
    rw [← hmap_mrp, Measure.map_apply hφ hF,
      pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw k,
      Measure.sum_apply _ (hφ hF), tsum_fintype]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.prod_apply_symm (hφ hF),
      lintegral_dirac' _ (measurable_measure_prodMk_right (hφ hF))]; rfl
private lemma mrpSALaw_dirac_map_eq {β : Type*} [MeasurableSpace β] (ρ : MDP S A) (π : Policy S A)
    (s : S) (a : A) {f : (ℕ → S × A × ℝ) → β} (hf : Measurable f) :
    (mrpSALaw (diracProb (s, a)) ρ π).map f =
      (bellmanProcessMeasure (diracStateMeasure (Fintype.equivFin (S × A) (s, a)))
        (stateActionReturnPairLaw ρ π)).map (f ∘ bellmanToMRP (Fintype.equivFin (S × A))) := by
  have hlaw := hasLaw_bellmanToMRP_stateAction ρ π s a; dsimp only at hlaw
  rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hlaw.aemeasurable]
/-- Exact law equality for finite-horizon discounted returns under `mrpSALaw (diracProb (s, a))`. -/
theorem mrpReturnPartialSum_map_eq_bellmanPartialSum_stateActionReturn
    (ρ : MDP S A) (π : Policy S A) (γ : ℝ) (n : ℕ) (s : S) (a : A) :
    (mrpSALaw (diracProb (s, a)) ρ π).map (mrpReturnPartialSum γ n) =
      (bellmanProcessMeasure (diracStateMeasure (Fintype.equivFin (S × A) (s, a)))
        (stateActionReturnPairLaw ρ π)).map (bellmanPartialSum γ n) :=
  mrpSALaw_dirac_map_eq ρ π s a (measurable_mrpReturnPartialSum γ n)
/-- Exact law equality for infinite-horizon discounted returns under
`mrpSALaw (diracProb (s, a))`. -/
theorem mrpReturn_map_eq_bellmanSeriesRV_stateActionReturn
    (ρ : MDP S A) (π : Policy S A) (γ : ℝ) (s : S) (a : A) :
    (mrpSALaw (diracProb (s, a)) ρ π).map (mrpReturn γ) =
      (bellmanProcessMeasure (diracStateMeasure (Fintype.equivFin (S × A) (s, a)))
        (stateActionReturnPairLaw ρ π)).map (bellmanSeriesRV γ) :=
  mrpSALaw_dirac_map_eq ρ π s a (measurable_mrpReturn γ)
private lemma measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω : Ω | ∃ g : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 g)} := by
  have heq : {ω : Ω | ∃ g : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 g)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ l ≥ N, {ω | dist (f m ω) (f l ω) < 1 / ((k : ℝ) + 1)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [show (∃ g : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 g)) ↔ CauchySeq (fun n ↦ f n ω) from
      ⟨fun ⟨g, hg⟩ ↦ hg.cauchySeq, cauchySeq_tendsto_of_complete⟩, Metric.cauchySeq_iff]
    refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm l hl ↦ (hN m hm l hl).trans hk⟩
  rw [heq]; exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun l ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_dist.measurable.comp ((hf m).prodMk (hf l))) measurable_const
/-- Almost-sure convergence equivalence for `mrpReturnPartialSum γ n` under `mrpSALaw (diracProb
(s, a)) ρ π` and `bellmanPartialSum γ n` under `stateActionReturnPairLaw ρ π`. -/
theorem ae_tendsto_mrpReturnPartialSum_iff_stateActionReturn
    (ρ : MDP S A) (π : Policy S A) (γ : ℝ) (s : S) (a : A) :
    (∀ᵐ ω ∂mrpSALaw (diracProb (s, a)) ρ π,
        ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g)) ↔
      (∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure (Fintype.equivFin (S × A) (s, a)))
          (stateActionReturnPairLaw ρ π),
        ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)) := by
  have hlaw := hasLaw_bellmanToMRP_stateAction ρ π s a; dsimp only at hlaw
  rw [← hlaw.map_eq, ae_iff]
  change (Measure.map _ _) {ω | ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g)}ᶜ =
    0 ↔ _
  rw [Measure.map_apply (measurable_pi_iff.2 (measurable_bellmanToMRP _))
    (measurableSet_tendsto_real (measurable_mrpReturnPartialSum γ)).compl, ae_iff]
  suffices bellmanToMRP (Fintype.equivFin (S × A)) ⁻¹'
      {ω | ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g)}ᶜ =
      {ω | ¬∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)} by rw [this]
  ext ω; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    mrpReturnPartialSum_def, bellmanPartialSum_def, bellmanToMRP]
private lemma bellmanProcessMeasure_cylinder {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (T : ℕ) (path : ℕ → Fin d) :
    bellmanProcessMeasure ν₀ pairLaw {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      (ν₀ : Measure (Fin d)) {path 0} *
        ∏ t ∈ Finset.range T, (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞) := by
  rw [show {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} ×ˢ Set.univ from by ext ω; simp,
    bellmanProcessMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  let w_fin : Fin (T + 1) → Fin d := fun i ↦ path i.1
  have hpre : {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} =
      (fun (w : ℕ → Fin d) (i : Fin (T + 1)) ↦ w i) ⁻¹' {w_fin} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w_fin]
    exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w_fin),
    markovChainLaw_map_prefix_apply_singleton]
  congr 1; simp only [w_fin, Fin.val_castSucc, Fin.val_succ,
    transitionKernel_bellmanTransition_apply_singleton]
  exact Fin.prod_univ_eq_prod_range
    (fun t : ℕ ↦ (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞)) T
private lemma compProd_bellmanTransition_apply_singleton {d : ℕ} (ν₀ : Measure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    (ν₀ ⊗ₘ transitionKernel (bellmanTransition pairLaw)) {(i, j)} =
      ν₀ {i} * (transProb pairLaw i j : ℝ≥0∞) := by
  rw [Measure.compProd_apply (measurableSet_singleton (i, j))]; simp_rw [show ∀ x : Fin d,
      transitionKernel (bellmanTransition pairLaw) x (Prod.mk x ⁻¹' {(i, j)}) =
        ({i} : Set (Fin d)).indicator (fun _ ↦ (transProb pairLaw i j : ℝ≥0∞)) x from fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; rw [Set.indicator_of_mem (Set.mem_singleton x), show Prod.mk x ⁻¹' {(x, j)} = {j}
          from by ext y; simp, transitionKernel_bellmanTransition_apply_singleton]
      · rw [Set.indicator_of_notMem hxi, show Prod.mk x ⁻¹' {(i, j)} = ∅ from by ext y; simp [hxi],
          measure_empty], lintegral_indicator_const (measurableSet_singleton i), mul_comm]
private lemma hasLaw_pairChain {d : ℕ} [NeZero d] (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    let ν_pair : ProbabilityMeasure (Fin d × Fin d) :=
      ⟨(ν₀ : Measure (Fin d)) ⊗ₘ transitionKernel (bellmanTransition pairLaw), inferInstance⟩
    HasLaw (fun (ω : BellmanProcessSpace d) t ↦ (ω.1 t, ω.1 (t + 1)))
      (markovChainLaw (ν_pair : Measure (Fin d × Fin d))
        (transitionKernel (pairStepKernel pairLaw)))
      (bellmanProcessMeasure ν₀ pairLaw) := by
  intro ν_pair; let K : ℕ → BellmanProcessSpace d → Fin d × Fin d := fun t ω ↦ (ω.1 t, ω.1 (t + 1))
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton (ν_pair : Measure (Fin d × Fin d))
    (transitionKernel (pairStepKernel pairLaw)) fun t ↦ (((measurable_pi_apply t).prodMk
      (measurable_pi_apply (t + 1))).comp measurable_fst).aemeasurable).mpr fun n w ↦ ?_
  rw [prefixLaw_def, blockLaw_def, Measure.map_apply (measurable_pi_iff.2 fun t ↦
    ((measurable_pi_apply t.1).prodMk (measurable_pi_apply (t.1 + 1))).comp measurable_fst)
    (measurableSet_singleton w)]
  change (bellmanProcessMeasure ν₀ pairLaw) ((fun ω (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w}) = _
  by_cases hcompat : ∀ t : Fin n, (w t.castSucc).2 = (w t.succ).1
  · let path : ℕ → Fin d := fun s ↦
      if hs0 : s = 0 then (w 0).1 else if hs : s - 1 < n + 1 then (w ⟨s - 1, hs⟩).2 else 0
    have hpath0 : path 0 = (w 0).1 := by simp [path]
    have hpath_succ : ∀ t : Fin (n + 1), path (t.1 + 1) = (w t).2 := fun t ↦ by simp only [path,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, t.isLt]
    have hpath_cast : ∀ t : Fin (n + 1), path t.1 = (w t).1 := fun t ↦
      Fin.cases hpath0 (fun k ↦ by rw [Fin.val_succ, ← hcompat k]; exact hpath_succ k.castSucc) t
    have hpre_eq : (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} =
        {ω : BellmanProcessSpace d | ∀ s ≤ n + 1, ω.1 s = path s} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq, K]
      refine ⟨fun h s hs ↦ ?_, fun h t ↦ Prod.ext
        ((h t.1 (Nat.le_succ_of_le (Nat.lt_succ_iff.mp t.isLt))).trans (hpath_cast t))
        ((h (t.1 + 1) (Nat.add_le_add_right (Nat.lt_succ_iff.mp t.isLt) 1)).trans
          (hpath_succ t))⟩
      rcases s with _ | m
      · exact (congrArg Prod.fst (h 0)).trans hpath0.symm
      · have hm : m < n + 1 := Nat.lt_of_succ_le hs
        exact (congrArg Prod.snd (h ⟨m, hm⟩)).trans (hpath_succ ⟨m, hm⟩).symm
    rw [hpre_eq, bellmanProcessMeasure_cylinder ν₀ pairLaw (n + 1) path,
      ← Fin.prod_univ_eq_prod_range _ (n + 1),
      show (∏ t : Fin (n + 1), (transProb pairLaw (path t.1) (path (t.1 + 1)) : ℝ≥0∞)) =
        ∏ t : Fin (n + 1), (transProb pairLaw (w t).1 (w t).2 : ℝ≥0∞) from
        Finset.prod_congr rfl fun t _ ↦ by rw [hpath_cast t, hpath_succ t],
      Fin.prod_univ_succ, ← mul_assoc, hpath0,
      ← compProd_bellmanTransition_apply_singleton (ν₀ : Measure (Fin d)) pairLaw (w 0).1 (w 0).2]
    congr 1; exact Finset.prod_congr rfl fun t _ ↦ by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hcompat t))), hcompat t]
  · push Not at hcompat; obtain ⟨t₀, ht₀⟩ := hcompat
    rw [show (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} = ∅ from by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          Set.mem_empty_iff_false, iff_false, K]
        intro h; exact ht₀ ((congrArg Prod.snd (h t₀.castSucc)).symm.trans
          (congrArg Prod.fst (h t₀.succ))), measure_empty]
    exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t₀) (by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₀ h))]))).symm
private lemma ae_bellmanProcess_dirac_of_unif {d : ℕ} [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {p : BellmanProcessSpace d → Prop}
    (hp : ∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw, p ω) (i : Fin d) :
    ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw, p ω := by
  rw [← cond_bellmanProcessMeasure_unif_eq_dirac d pairLaw i, ProbabilityTheory.cond, ae_iff,
    smul_apply, smul_eq_mul, mul_eq_zero]; exact Or.inr (ae_iff.mp (ae_restrict_of_ae hp))
end ProcessLawEquivalence
end TransitionAndProcessLaw

/-! ### 3. Existence and Uniqueness Theorems for MDPs -/

section MDPExistenceTheorems
section StateAndActionTFAE
variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
private lemma ae_mrpLaw_dirac_iff_stateAction (ρ : MDP S A) (π : Policy S A) (s : S)
    {p : (ℕ → S × A × ℝ) → Prop} :
    (∀ᵐ ω ∂mrpLaw (diracProb s) ρ π, p ω) ↔
      ∀ a : A, 0 < (π s : Measure A) {a} → ∀ᵐ ω ∂mrpSALaw (diracProb (s, a)) ρ π, p ω := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  rw [mrpLaw_dirac_eq_sum_mrpSALaw, ← Measure.sum_fintype, Measure.ae_sum_iff]
  refine forall_congr' fun a ↦ ?_; by_cases ha : (π s : Measure A) {a} = 0
  · simp [ha]
  · have ha' : π s {a} ≠ 0 := fun h ↦ ha (by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h, ENNReal.coe_zero])
    change (∀ᵐ ω ∂((π s {a} : ℝ≥0) • mrpSALaw (diracProb (s, a)) ρ π), p ω) ↔ _
    rw [Measure.ae_smul_measure_iff ha']; exact ⟨fun h _ ↦ h, fun h ↦ h (pos_iff_ne_zero.mpr ha)⟩
private lemma ae_tendsto_dirac_imp_essential_logPlus {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i : Fin d}
    (hi : IsEssential (bellmanTransition pairLaw) i)
    (hconv : ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw,
      ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)) :
    Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|) (pairLaw i : Measure (ℝ × Fin d)) := by
  let ν_pair : ProbabilityMeasure (Fin d × Fin d) :=
    ⟨(diracStateMeasure i : Measure (Fin d)) ⊗ₘ transitionKernel (bellmanTransition pairLaw),
      inferInstance⟩
  have htfae := tfae_modulatedPartialSum (ν₀ := ν_pair) (Q := pairStepKernel pairLaw)
    (μ := fun q : Fin d × Fin d ↦ condRewardLaw pairLaw q.1 q.2) (γ := γ)
    (K := fun t (ω : BellmanProcessSpace d) ↦ (ω.1 t, ω.1 (t + 1)))
    (X := fun q t (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
    (hasLaw_pairChain (diracStateMeasure i) pairLaw)
    (iIndepFun_bellmanRewardArray (diracStateMeasure i) pairLaw)
    ((indepFun_chain_bellmanRewardArray (diracStateMeasure i) pairLaw).comp
      (measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      measurable_id)
    (fun q t ↦ hasLaw_bellmanRewardArray (diracStateMeasure i) pairLaw q.1 q.2 t) hγ₀ hγ₁
  have hconv' : ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw,
      ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ
        (fun t (ω : BellmanProcessSpace d) ↦ (ω.1 t, ω.1 (t + 1)))
        (fun q t (ω : BellmanProcessSpace d) ↦ ω.2 (q, t)) n ω) atTop (𝓝 s) := by
    simpa only [bellmanPartialSum_def, modulatedPartialSum_def] using hconv
  have hess := (htfae.out 2 3).mp hconv'; rw [integrable_logPlus_pairLaw_iff]; intro j hij
  have hacc : IsAccessible ν_pair (pairStepKernel pairLaw) (i, j) := ⟨0, by
    rw [pow_zero, show (1 : Kernel (Fin d × Fin d) (Fin d × Fin d)) = Kernel.id from rfl,
      Measure.id_comp]
    change ((diracStateMeasure i : Measure (Fin d)) ⊗ₘ
      transitionKernel (bellmanTransition pairLaw)) {(i, j)} > 0
    rw [compProd_bellmanTransition_apply_singleton, toMeasure_diracStateMeasure,
      Measure.dirac_apply_of_mem (Set.mem_singleton i), one_mul]
    exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hij)⟩
  simpa only [logPlus_eq_max_of_nonneg (abs_nonneg _)] using
    hess (i, j) hacc ((isEssential_pairStepKernel_iff pairLaw i j).mpr ⟨hi, hij⟩)
private lemma essential_stateAction_logPlus_of_ae_tendsto [Nonempty S] [Nonempty A]
    (ρ : MDP S A) (π : Policy S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hconv : ∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
      ∀ᵐ ω ∂mrpSALaw (diracProb p) ρ π,
        ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g)) :
    ∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
      Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ)) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let eSA := Fintype.equivFin (S × A)
  have hneSA : NeZero (Fintype.card (S × A)) := ⟨Fintype.card_ne_zero⟩
  rw [essential_stateAction_logPlus_iff_stateActionReturnPairLaw]
  intro i hi; rcases he : eSA.symm i with ⟨s, a⟩
  have h_ess : IsEssential (stateActionTransition ρ π) (s, a) := by
    have h' := (isEssential_bellmanTransition_stateActionReturnPairLaw_iff ρ π i).mp hi
    rwa [he] at h'
  have hconv_sa := hconv (s, a) h_ess
  rw [ae_tendsto_mrpReturnPartialSum_iff_stateActionReturn] at hconv_sa
  change ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure (eSA (s, a)))
    (stateActionReturnPairLaw ρ π), ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)
    at hconv_sa
  rw [(by rw [← he, eSA.apply_symm_apply] : eSA (s, a) = i)] at hconv_sa
  exact ae_tendsto_dirac_imp_essential_logPlus hγ₀ hγ₁ (stateActionReturnPairLaw ρ π) hi hconv_sa
private lemma iterate_conj_equiv {α β V : Type*} (e : α ≃ β) (T₁ : (α → V) → α → V)
    (T₂ : (β → V) → β → V) (hstep : ∀ ν x, T₂ (ν ∘ e.symm) (e x) = T₁ ν x) (n : ℕ) :
    (∀ ν x, (T₁^[n] ν) x = (T₂^[n] (ν ∘ e.symm)) (e x)) ∧
      (∀ ν' i, (T₂^[n] ν') i = (T₁^[n] (ν' ∘ e)) (e.symm i)) := by
  have h1 : ∀ (n : ℕ) ν x, (T₁^[n] ν) x = (T₂^[n] (ν ∘ e.symm)) (e x) := fun m ↦ by
    induction m with
    | zero => intro ν x; simp
    | succ m ih =>
      intro ν x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hstep]
      congr 1; ext i; simpa [Function.comp_def] using ih ν (e.symm i)
  exact ⟨h1 n, fun ν' i ↦ by
    have h := (h1 n (ν' ∘ e) (e.symm i)).symm; simpa [Function.comp_def] using h⟩
private lemma exists_fixedPoint_conj_iff {α β V : Type*} (e : α ≃ β)
    (T₁ : (α → V) → α → V) (T₂ : (β → V) → β → V)
    (hconj : ∀ η : α → V, T₁ η = η ↔ T₂ (η ∘ e.symm) = η ∘ e.symm) :
    (∃ η : α → V, T₁ η = η) ↔ ∃ η' : β → V, T₂ η' = η' :=
  ⟨fun ⟨η, hη⟩ ↦ ⟨η ∘ e.symm, (hconj η).mp hη⟩,
    fun ⟨η', hη'⟩ ↦ ⟨η' ∘ e, (hconj (η' ∘ e)).mpr (by simpa [Function.comp_def] using hη')⟩⟩
private lemma forall_tendsto_iterate_conj_iff {α β V : Type*} [TopologicalSpace V] (e : α ≃ β)
    (T₁ : (α → V) → α → V) (T₂ : (β → V) → β → V)
    (hstep : ∀ ν x, T₂ (ν ∘ e.symm) (e x) = T₁ ν x) :
    (∀ ν : α → V, ∃ η : α → V, Tendsto (fun n ↦ T₁^[n] ν) atTop (𝓝 η)) ↔
      ∀ ν' : β → V, ∃ η' : β → V, Tendsto (fun n ↦ T₂^[n] ν') atTop (𝓝 η') := by
  refine ⟨fun h ν' ↦ ?_, fun h ν ↦ ?_⟩
  · obtain ⟨η, hη⟩ := h (ν' ∘ e); exact ⟨η ∘ e.symm, tendsto_pi_nhds.2 fun i ↦ by
      simpa [(iterate_conj_equiv e T₁ T₂ hstep _).2] using (tendsto_pi_nhds.mp hη) (e.symm i)⟩
  · obtain ⟨η', hη'⟩ := h (ν ∘ e.symm); exact ⟨η' ∘ e, tendsto_pi_nhds.2 fun x ↦ by
      simpa [(iterate_conj_equiv e T₁ T₂ hstep _).1] using (tendsto_pi_nhds.mp hη') (e x)⟩

/-- **Theorem 1 (`\label{thm:existence-drl}` of `arXiv:2202.00081v3`)**:
for an MDP `ρ`, stationary policy `π`, and discount factor `0 < γ < 1`, the following are
equivalent:
1. `stateBellmanOp ρ π γ` has a fixed point `η : S → ProbabilityMeasure ℝ`;
2. the discounted return `∑_{t=0}^{n-1} γ^t R^{(t)}` converges `P^π(· | S^{(0)} = s)`-almost
   surely in `ℝ` for every initial state `s : S`;
3. `logPlus |r|` is `ρ_{(s,a)}`-integrable for every essential pair `(s, a)` of
   `(S^{(t)}, A^{(t)})`;
4. for every `ν : S → ProbabilityMeasure ℝ`, the iterates `(stateBellmanOp ρ π γ)^[n] ν` converge
   weakly in the product topology. -/
theorem tfae_stateBellmanOp_existence [Nonempty S] [Nonempty A] (ρ : MDP S A) (π : Policy S A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    [ ∃ η : S → ProbabilityMeasure ℝ, stateBellmanOp ρ π γ η = η,
      ∀ s : S, ∀ᵐ ω ∂mrpLaw (diracProb s) ρ π,
        ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g),
      ∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
        Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ)),
      ∀ ν : S → ProbabilityMeasure ℝ, ∃ η : S → ProbabilityMeasure ℝ,
        Tendsto (fun n ↦ (stateBellmanOp ρ π γ)^[n] ν) atTop (𝓝 η) ].TFAE := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let eS := Fintype.equivFin S; let eSA := Fintype.equivFin (S × A)
  have hneS : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  have hneSA : NeZero (Fintype.card (S × A)) := ⟨Fintype.card_ne_zero⟩
  have hfix := exists_fixedPoint_conj_iff eS (stateBellmanOp ρ π γ)
    (bellmanOp γ (stateReturnPairLaw ρ π)) (stateBellmanOp_fixedPoint_iff_stateReturnPairLaw ρ π γ)
  have htfaeS := tfae_bellmanOp_existence (Fintype.card S) hγ₀ hγ₁ (stateReturnPairLaw ρ π)
  have htfaeSA := tfae_bellmanOp_existence (Fintype.card (S × A)) hγ₀ hγ₁
    (stateActionReturnPairLaw ρ π)
  tfae_have 1 ↔ 3 := by rw [hfix, essential_stateAction_logPlus_iff]; exact htfaeS.out 1 2
  tfae_have 3 → 2 := fun hiii s ↦ by
    rw [essential_stateAction_logPlus_iff_stateActionReturnPairLaw] at hiii
    rw [ae_mrpLaw_dirac_iff_stateAction]; intro a _
    rw [ae_tendsto_mrpReturnPartialSum_iff_stateActionReturn]
    exact ae_bellmanProcess_dirac_of_unif (stateActionReturnPairLaw ρ π)
      ((htfaeSA.out 2 3).mp hiii) (eSA (s, a))
  tfae_have 2 → 3 := fun hii ↦
    essential_stateAction_logPlus_of_ae_tendsto ρ π hγ₀ hγ₁ fun ⟨s, a⟩ hp ↦
      (ae_mrpLaw_dirac_iff_stateAction ρ π s).mp (hii s) a
        ((isEssential_stateActionTransition_iff ρ π s a).mp hp).2
  tfae_have 1 ↔ 4 := hfix.trans ((htfaeS.out 1 4).trans
    (forall_tendsto_iterate_conj_iff eS (stateBellmanOp ρ π γ)
      (bellmanOp γ (stateReturnPairLaw ρ π)) (bellmanOp_stateReturnPairLaw ρ π γ)).symm)
  tfae_finish
/-- Uniqueness of the fixed point of `stateBellmanOp ρ π γ` when `0 < γ < 1`. -/
theorem unique_fixedPoint_stateBellmanOp (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {η₁ η₂ : S → ProbabilityMeasure ℝ}
    (h₁ : stateBellmanOp ρ π γ η₁ = η₁) (h₂ : stateBellmanOp ρ π γ η₂ = η₂) : η₁ = η₂ := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have h_eq := unique_fixedPoint_bellmanOp hγ₀ hγ₁ (stateReturnPairLaw ρ π)
    ((stateBellmanOp_fixedPoint_iff_stateReturnPairLaw ρ π γ η₁).mp h₁)
    ((stateBellmanOp_fixedPoint_iff_stateReturnPairLaw ρ π γ η₂).mp h₂)
  ext1 s; simpa using congrFun h_eq (Fintype.equivFin S s)
/-- Global weak convergence `(stateBellmanOp ρ π γ)^[n] ν → η` from a fixed point `η`. -/
theorem tendsto_iterate_stateBellmanOp_of_fixedPoint (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {η : S → ProbabilityMeasure ℝ}
    (hfix : stateBellmanOp ρ π γ η = η) (ν : S → ProbabilityMeasure ℝ) :
    Tendsto (fun n ↦ (stateBellmanOp ρ π γ)^[n] ν) atTop (𝓝 η) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have ht := tendsto_iterate_bellmanOp_of_fixedPoint hγ₀ hγ₁ (stateReturnPairLaw ρ π)
    ((stateBellmanOp_fixedPoint_iff_stateReturnPairLaw ρ π γ η).mp hfix)
    (ν ∘ (Fintype.equivFin S).symm); rw [tendsto_pi_nhds]; intro s
  simpa [(iterate_conj_equiv (Fintype.equivFin S) (stateBellmanOp ρ π γ)
    (bellmanOp γ (stateReturnPairLaw ρ π)) (bellmanOp_stateReturnPairLaw ρ π γ) _).1] using
    (tendsto_pi_nhds.mp ht) (Fintype.equivFin S s)
/-- **State-action counterpart of Theorem 1** (line 251 of `arXiv:2202.00081v3`). -/
theorem tfae_stateActionBellmanOp_existence [Nonempty S] [Nonempty A] (ρ : MDP S A)
    (π : Policy S A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    [ ∃ η : S × A → ProbabilityMeasure ℝ, stateActionBellmanOp ρ π γ η = η,
      ∀ p : S × A, ∀ᵐ ω ∂mrpSALaw (diracProb p) ρ π,
        ∃ g : ℝ, Tendsto (fun n ↦ mrpReturnPartialSum γ n ω) atTop (𝓝 g),
      ∀ p : S × A, IsEssential (stateActionTransition ρ π) p →
        Integrable (fun q : S × ℝ ↦ logPlus |q.2|) (ρ p.1 p.2 : Measure (S × ℝ)),
      ∀ ν : S × A → ProbabilityMeasure ℝ, ∃ η : S × A → ProbabilityMeasure ℝ,
        Tendsto (fun n ↦ (stateActionBellmanOp ρ π γ)^[n] ν) atTop (𝓝 η) ].TFAE := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let eSA := Fintype.equivFin (S × A)
  have hneSA : NeZero (Fintype.card (S × A)) := ⟨Fintype.card_ne_zero⟩
  have hfix := exists_fixedPoint_conj_iff eSA (stateActionBellmanOp ρ π γ)
    (bellmanOp γ (stateActionReturnPairLaw ρ π))
    (stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw ρ π γ)
  have htfaeSA := tfae_bellmanOp_existence (Fintype.card (S × A)) hγ₀ hγ₁
    (stateActionReturnPairLaw ρ π)
  tfae_have 1 ↔ 3 := by
    rw [hfix, essential_stateAction_logPlus_iff_stateActionReturnPairLaw]; exact htfaeSA.out 1 2
  tfae_have 3 → 2 := fun hiii ⟨s, a⟩ ↦ by
    rw [essential_stateAction_logPlus_iff_stateActionReturnPairLaw] at hiii
    rw [ae_tendsto_mrpReturnPartialSum_iff_stateActionReturn]
    exact ae_bellmanProcess_dirac_of_unif (stateActionReturnPairLaw ρ π)
      ((htfaeSA.out 2 3).mp hiii) (eSA (s, a))
  tfae_have 2 → 3 := fun hii ↦
    essential_stateAction_logPlus_of_ae_tendsto ρ π hγ₀ hγ₁ fun p _ ↦ hii p
  tfae_have 1 ↔ 4 := hfix.trans ((htfaeSA.out 1 4).trans
    (forall_tendsto_iterate_conj_iff eSA (stateActionBellmanOp ρ π γ)
      (bellmanOp γ (stateActionReturnPairLaw ρ π))
      (bellmanOp_stateActionReturnPairLaw ρ π γ)).symm)
  tfae_finish
/-- Uniqueness of the fixed point of `stateActionBellmanOp ρ π γ` when `0 < γ < 1`. -/
theorem unique_fixedPoint_stateActionBellmanOp (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {η₁ η₂ : S × A → ProbabilityMeasure ℝ}
    (h₁ : stateActionBellmanOp ρ π γ η₁ = η₁) (h₂ : stateActionBellmanOp ρ π γ η₂ = η₂) :
    η₁ = η₂ := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have h_eq := unique_fixedPoint_bellmanOp hγ₀ hγ₁ (stateActionReturnPairLaw ρ π)
    ((stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw ρ π γ η₁).mp h₁)
    ((stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw ρ π γ η₂).mp h₂)
  ext1 p; simpa using congrFun h_eq (Fintype.equivFin (S × A) p)
/-- Global weak convergence `(stateActionBellmanOp ρ π γ)^[n] ν → η` from a fixed point `η`. -/
theorem tendsto_iterate_stateActionBellmanOp_of_fixedPoint (ρ : MDP S A) (π : Policy S A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {η : S × A → ProbabilityMeasure ℝ}
    (hfix : stateActionBellmanOp ρ π γ η = η) (ν : S × A → ProbabilityMeasure ℝ) :
    Tendsto (fun n ↦ (stateActionBellmanOp ρ π γ)^[n] ν) atTop (𝓝 η) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  have ht := tendsto_iterate_bellmanOp_of_fixedPoint hγ₀ hγ₁ (stateActionReturnPairLaw ρ π)
    ((stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw ρ π γ η).mp hfix)
    (ν ∘ (Fintype.equivFin (S × A)).symm); rw [tendsto_pi_nhds]; intro p
  simpa [(iterate_conj_equiv (Fintype.equivFin (S × A)) (stateActionBellmanOp ρ π γ)
    (bellmanOp γ (stateActionReturnPairLaw ρ π)) (bellmanOp_stateActionReturnPairLaw ρ π γ) _).1]
    using (tendsto_pi_nhds.mp ht) (Fintype.equivFin (S × A) p)
/-- Identification of the unique fixed point `ηSA` of `stateActionBellmanOp ρ π γ` as the law of
`mrpReturn γ` under Dirac and conditioned MRP laws. -/
theorem hasLaw_mrpReturn_of_stateActionFixedPoint (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ηSA : S × A → ProbabilityMeasure ℝ}
    (hfix : stateActionBellmanOp ρ π γ ηSA = ηSA) (s : S) (a : A) :
    (ηSA (s, a) : Measure ℝ) = (mrpSALaw (diracProb (s, a)) ρ π).map (mrpReturn γ) ∧
      (∀ (μ₀ : ProbabilityMeasure S), 0 < (μ₀ : Measure S) {s} → 0 < (π s : Measure A) {a} →
        (ηSA (s, a) : Measure ℝ) = (ProbabilityTheory.cond (mrpLaw μ₀ ρ π)
            {ω : ℕ → S × A × ℝ | (ω 0).1 = s ∧ (ω 0).2.1 = a}).map (mrpReturn γ)) ∧
      (∀ (ν₀ : ProbabilityMeasure (S × A)), 0 < (ν₀ : Measure (S × A)) {(s, a)} →
        (ηSA (s, a) : Measure ℝ) = (ProbabilityTheory.cond (mrpSALaw ν₀ ρ π)
            {ω : ℕ → S × A × ℝ | (ω 0).1 = s ∧ (ω 0).2.1 = a}).map (mrpReturn γ)) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let eSA := Fintype.equivFin (S × A); have : Nonempty S := ⟨s⟩; have : Nonempty A := ⟨a⟩
  have hne : NeZero (Fintype.card (S × A)) := ⟨Fintype.card_ne_zero⟩
  have h1 := (hasLaw_bellmanSeriesRV_of_fixedPoint (Fintype.card (S × A)) hγ₀ hγ₁
    (stateActionReturnPairLaw ρ π)
    ((stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw ρ π γ ηSA).mp hfix)
    (eSA (s, a))).1
  dsimp only [Function.comp_apply, eSA] at h1
  rw [Equiv.symm_apply_apply, ← mrpReturn_map_eq_bellmanSeriesRV_stateActionReturn] at h1
  exact ⟨h1, fun μ₀ hs ha ↦ h1.trans (by rw [cond_mrpLaw_stateAction_eq_dirac μ₀ ρ π hs ha]),
    fun ν₀ hsa ↦ h1.trans (by rw [cond_mrpSALaw_eq_dirac ν₀ ρ π hsa])⟩
/-- Identification of the unique fixed point `ηS` of `stateBellmanOp ρ π γ` as the law of
`mrpReturn γ` under Dirac and conditioned `mrpLaw μ₀ ρ π`. -/
theorem hasLaw_mrpReturn_of_fixedPoint (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ηS : S → ProbabilityMeasure ℝ}
    (hfix : stateBellmanOp ρ π γ ηS = ηS) (s : S) :
    (ηS s : Measure ℝ) = (mrpLaw (diracProb s) ρ π).map (mrpReturn γ) ∧
      (∀ (μ₀ : ProbabilityMeasure S), 0 < (μ₀ : Measure S) {s} → (ηS s : Measure ℝ) =
          (ProbabilityTheory.cond (mrpLaw μ₀ ρ π)
            {ω : ℕ → S × A × ℝ | (ω 0).1 = s}).map (mrpReturn γ)) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let ηSA := stateActionBackup ρ γ ηS
  have hfixSA := stateActionBellmanOp_fixedPoint_of_stateBellmanOp_fixedPoint ρ π γ hfix
  have hmix : ηS s = stateMixture π ηSA s := by change ηS s = stateBellmanOp ρ π γ ηS s; rw [hfix]
  have h1 : (ηS s : Measure ℝ) = (mrpLaw (diracProb s) ρ π).map (mrpReturn γ) := by
    ext B hB
    rw [hmix, stateMixture_def, bind_fintype_eq_sum, mrpLaw_dirac_eq_sum_mrpSALaw,
      Measure.map_apply (measurable_mrpReturn γ) hB, ← Measure.sum_fintype, ← Measure.sum_fintype,
      Measure.sum_apply _ hB, Measure.sum_apply _ ((measurable_mrpReturn γ) hB)]
    refine tsum_congr fun a ↦ ?_; rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      (hasLaw_mrpReturn_of_stateActionFixedPoint ρ π hγ₀ hγ₁ hfixSA s a).1,
      Measure.map_apply (measurable_mrpReturn γ) hB]
  exact ⟨h1, fun μ₀ hs ↦ h1.trans (by rw [cond_mrpLaw_state_eq_dirac μ₀ ρ π hs])⟩
/-- Unique state and state-action return distributions satisfy `\eqref{eq:state_vs_stateaction}`. -/
theorem coupled_returnDistributions_satisfy_equations (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ηS : S → ProbabilityMeasure ℝ}
    {ηSA : S × A → ProbabilityMeasure ℝ} (hS : stateBellmanOp ρ π γ ηS = ηS)
    (hSA : stateActionBellmanOp ρ π γ ηSA = ηSA) :
    (∀ s : S, ηS s = stateMixture π ηSA s) ∧
      (∀ s : S, ∀ a : A, ηSA (s, a) = stateActionBackup ρ γ ηS (s, a)) := by
  have hS' := stateBellmanOp_fixedPoint_of_stateActionBellmanOp_fixedPoint ρ π γ hSA
  have h_eq := unique_fixedPoint_stateBellmanOp ρ π hγ₀ hγ₁ hS hS'
  exact (coupled_state_stateAction_fixedPoint_iff ρ π γ ηS ηSA).mpr
    ⟨hS, hSA, fun s ↦ congrFun h_eq s⟩
end StateAndActionTFAE
end MDPExistenceTheorems
/-! ### 4. Section 1.1: Finite-Expectation Return Existence and Ordinary Bellman Equations -/
section FiniteMeanExistence
variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]
private lemma integrable_id_map_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) : Integrable id (μ.map f) ↔ Integrable f μ :=
  integrable_map_measure (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
    hf.aemeasurable
private lemma integrable_bellmanSeriesRV_of_integrable_pairLaw {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (hpair : ∀ i : Fin d, Integrable (fun p : ℝ × Fin d ↦ p.1) (pairLaw i : Measure (ℝ × Fin d)))
    (ν₀ : ProbabilityMeasure (Fin d)) :
    Integrable (bellmanSeriesRV γ) (bellmanProcessMeasure ν₀ pairLaw) := by
  let P := bellmanProcessMeasure ν₀ pairLaw
  let K := transitionKernel (bellmanTransition pairLaw)
  let P_chain := markovChainLaw (ν₀ : Measure (Fin d)) K
  let P_rew := Measure.infinitePi fun q : (Fin d × Fin d) × ℕ ↦
    (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)
  let absI : Fin d → ℝ≥0∞ := fun i ↦
    ∫⁻ p : ℝ × Fin d, ENNReal.ofReal |p.1| ∂(pairLaw i : Measure (ℝ × Fin d))
  let M : ℝ≥0∞ := ⨆ i : Fin d, absI i
  have hM_lt : M < ∞ := iSup_lt_iff.2 (by
    rcases isEmpty_or_nonempty (Fin d) with _ | _
    · exact ⟨0, by norm_num, fun i ↦ (IsEmpty.false i).elim⟩
    · refine ⟨∑ i : Fin d, absI i, ENNReal.sum_lt_top.mpr fun i _ ↦ ?_,
        fun i ↦ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)⟩
      dsimp only [absI]; simpa only [← Real.eNorm_eq_ofReal_abs, ← hasFiniteIntegral_iff_eNorm]
        using (hpair i).hasFiniteIntegral)
  let term : ℕ → BellmanProcessSpace d → ℝ≥0∞ := fun t ω ↦
    ENNReal.ofReal |ω.2 ((ω.1 t, ω.1 (t + 1)), t)|
  have hmeas_term : ∀ t : ℕ, Measurable (term t) := fun t ↦
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
      (measurable_modulatedTerm (X := fun q (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
        (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp measurable_fst)
        fun q ↦ (measurable_pi_apply (q, t)).comp measurable_snd))
  have hcoord : ∀ t : ℕ, ∫⁻ ω : BellmanProcessSpace d, term t ω ∂P ≤ M := fun t ↦ by
    change ∫⁻ ω, term t ω ∂(P_chain.prod P_rew) ≤ M
    rw [lintegral_prod _ (hmeas_term t).aemeasurable]; dsimp only [term]
    have h_step : ∀ x : ℕ → Fin d, (∫⁻ y : ((Fin d × Fin d) × ℕ) → ℝ,
        ENNReal.ofReal |y ((x t, x (t + 1)), t)| ∂P_rew) =
        ∫⁻ r : ℝ, ENNReal.ofReal |r| ∂(condRewardLaw pairLaw (x t) (x (t + 1)) : Measure ℝ) :=
      fun x ↦ by
        rw [← Measure.infinitePi_map_eval
          (μ := fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
          ((x t, x (t + 1)), t)]
        exact (lintegral_map (f := fun r : ℝ ↦ ENNReal.ofReal |r|)
          (g := fun y : ((Fin d × Fin d) × ℕ) → ℝ ↦ y ((x t, x (t + 1)), t))
          (ENNReal.continuous_ofReal.measurable.comp continuous_abs.measurable)
          (measurable_pi_apply ((x t, x (t + 1)), t))).symm
    simp_rw [h_step]
    let f : Fin d × Fin d → ℝ≥0∞ := fun q ↦
      ∫⁻ r : ℝ, ENNReal.ofReal |r| ∂(condRewardLaw pairLaw q.1 q.2 : Measure ℝ)
    rw [show (∫⁻ x : ℕ → Fin d, f (x t, x (t + 1)) ∂P_chain) =
        ∫⁻ z : (Fin (t + 1) → Fin d) × Fin d, f (z.1 (Fin.last t), z.2)
          ∂(P_chain.map fun x : ℕ → Fin d ↦ ((fun i : Fin (t + 1) ↦ x i), x (t + 1))) from by
        rw [lintegral_map Measurable.of_discrete
          ((measurable_pi_iff.2 fun i : Fin (t + 1) ↦ measurable_pi_apply i.1).prodMk
            (measurable_pi_apply (t + 1)))]; simp]
    dsimp only [P_chain, K]; rw [markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.lintegral_compProd Measurable.of_discrete]
    refine (lintegral_mono (g := fun _ ↦ M) fun w : Fin (t + 1) → Fin d ↦ ?_).trans
      (by rw [lintegral_const, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp)
    rw [Kernel.comap_apply, lintegral_fintype]
    refine le_trans (le_of_eq ?_) (le_iSup _ (w (Fin.last t)))
    change ∑ j : Fin d, f (w (Fin.last t), j) *
      (transitionKernel (bellmanTransition pairLaw) (w (Fin.last t))) {j} = absI (w (Fin.last t))
    dsimp only [absI]
    rw [lintegral_pairLaw (f := fun p : ℝ × Fin d ↦ ENNReal.ofReal |p.1|) pairLaw (w (Fin.last t))
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [transitionKernel_bellmanTransition_apply_singleton, mul_comm]
  have htsum_lt : (∫⁻ ω : BellmanProcessSpace d, ∑' t : ℕ, ENNReal.ofReal γ ^ t * term t ω ∂P) <
      ∞ := by
    rw [lintegral_tsum (f := fun t (ω : BellmanProcessSpace d) ↦ ENNReal.ofReal γ ^ t * term t ω)
      (fun t ↦ (measurable_const.mul (hmeas_term t)).aemeasurable)]
    calc ∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal γ ^ t * term t ω ∂P
        ≤ ∑' t : ℕ, ENNReal.ofReal γ ^ t * M := tsum_le_tsum fun t ↦ by
          rw [lintegral_const_mul _ (hmeas_term t)]; exact mul_le_mul_right (hcoord t) _
      _ = (1 - ENNReal.ofReal γ)⁻¹ * M := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by
          rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]; exact hγ₁)) hM_lt
  have hfin_ae : ∀ᵐ ω ∂P, (∑' t : ℕ, ENNReal.ofReal γ ^ t * term t ω) < ∞ :=
    ae_lt_top (Measurable.tsum fun t ↦ measurable_const.mul (hmeas_term t)) htsum_lt.ne
  refine ⟨(measurable_bellmanSeriesRV γ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]; refine (lintegral_mono_ae ?_).trans_lt htsum_lt
  filter_upwards [hfin_ae] with ω hω
  let f : ℕ → ℝ≥0 := fun t ↦ ⟨γ ^ t * |ω.2 ((ω.1 t, ω.1 (t + 1)), t)|,
    mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _)⟩
  have hcoe : ∀ t : ℕ, (f t : ℝ≥0∞) = ENNReal.ofReal γ ^ t * term t ω := fun t ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_mul (pow_nonneg hγ₀.le t)).trans (by rw [ENNReal.ofReal_pow hγ₀.le t])
  have hsum_nn : Summable f :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [hcoe] using hω.ne)
  have hsum_norm : Summable fun t : ℕ ↦ ‖γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖ := by
    refine (NNReal.summable_coe.mpr hsum_nn).congr fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]; rfl
  rw [Real.eNorm_eq_ofReal_abs, bellmanSeriesRV_def, ← Real.norm_eq_abs]
  calc ENNReal.ofReal ‖∑' t : ℕ, γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖
      ≤ ENNReal.ofReal (∑' t : ℕ, ‖γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖) :=
        ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum_norm)
    _ = ∑' t : ℕ, ENNReal.ofReal γ ^ t * term t ω := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm]
        exact tsum_congr fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t),
            ENNReal.ofReal_mul (pow_nonneg hγ₀.le t), ENNReal.ofReal_pow hγ₀.le t]
/-- **Section 1.1 Finite-Mean Return Integrability**: if every reward distribution `ρ s a` has
finite expectation and `0 < γ < 1`, then `mrpReturn γ` is integrable under all MRP path laws. -/
theorem integrable_mrpReturn_of_integrable_reward (ρ : MDP S A) (π : Policy S A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hρ : ∀ s a, Integrable (fun q : S × ℝ ↦ q.2) (ρ s a : Measure (S × ℝ))) :
    (∀ s a, Integrable (mrpReturn γ) (mrpSALaw (diracProb (s, a)) ρ π)) ∧
      (∀ s, Integrable (mrpReturn γ) (mrpLaw (diracProb s) ρ π)) ∧
      (∀ μ₀, Integrable (mrpReturn γ) (mrpLaw μ₀ ρ π)) ∧
      (∀ ν₀, Integrable (mrpReturn γ) (mrpSALaw ν₀ ρ π)) := by
  let instS : Fintype S := Fintype.ofFinite S; let instA : Fintype A := Fintype.ofFinite A
  let eSA := Fintype.equivFin (S × A)
  have hpair : ∀ i : Fin (Fintype.card (S × A)),
      Integrable (fun p : ℝ × Fin (Fintype.card (S × A)) ↦ p.1)
        (stateActionReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card (S × A)))) := fun i ↦ by
    rcases hi : eSA.symm i with ⟨s, a⟩
    rw [← (by rw [← hi, eSA.apply_symm_apply] : eSA (s, a) = i)]
    exact (integrable_id_map_iff _ measurable_fst).mp (by
      rw [stateActionReturnPairLaw_map_fst, integrable_id_map_iff _ measurable_snd]; exact hρ s a)
  have hsa : ∀ s a, Integrable (mrpReturn γ) (mrpSALaw (diracProb (s, a)) ρ π) := fun s a ↦ by
    rw [← integrable_id_map_iff _ (measurable_mrpReturn γ),
      mrpReturn_map_eq_bellmanSeriesRV_stateActionReturn,
      integrable_id_map_iff _ (measurable_bellmanSeriesRV γ)]
    exact integrable_bellmanSeriesRV_of_integrable_pairLaw hγ₀ hγ₁
      (stateActionReturnPairLaw ρ π) hpair (diracStateMeasure (eSA (s, a)))
  have hs : ∀ s, Integrable (mrpReturn γ) (mrpLaw (diracProb s) ρ π) := fun s ↦ by
    rw [mrpLaw_dirac_eq_sum_mrpSALaw]
    exact integrable_finsetSum_measure.mpr fun a _ ↦ (hsa s a).smul_measure ENNReal.coe_ne_top
  refine ⟨hsa, hs, fun μ₀ ↦ ?_, fun ν₀ ↦ ?_⟩
  · rw [mrpLaw_eq_sum_dirac]
    exact integrable_finsetSum_measure.mpr fun s _ ↦ (hs s).smul_measure ENNReal.coe_ne_top
  · rw [mrpSALaw_eq_sum_dirac]
    exact integrable_finsetSum_measure.mpr fun p _ ↦ (hsa p.1 p.2).smul_measure ENNReal.coe_ne_top
/-- **Section 1.1 Finite-Expectation Return Existence and Ordinary Bellman Equations**
(`\eqref{eq:be}`). -/
theorem exists_unique_finiteMean_returnDistributions_of_integrable_reward
    [Nonempty S] [Nonempty A] (ρ : MDP S A) (π : Policy S A) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (hρ : ∀ s a, Integrable (fun q : S × ℝ ↦ q.2) (ρ s a : Measure (S × ℝ))) :
    let _instS : Fintype S := Fintype.ofFinite S; let _instA : Fintype A := Fintype.ofFinite A
    ∃! p : (S → ProbabilityMeasure ℝ) × (S × A → ProbabilityMeasure ℝ),
      stateBellmanOp ρ π γ p.1 = p.1 ∧ stateActionBellmanOp ρ π γ p.2 = p.2 ∧
      (∀ s, Integrable id (p.1 s : Measure ℝ)) ∧ (∀ q, Integrable id (p.2 q : Measure ℝ)) ∧
      (∀ s, p.1 s = stateMixture π p.2 s) ∧
      (∀ s a, p.2 (s, a) = stateActionBackup ρ γ p.1 (s, a)) ∧
      (∀ s, ∫ g : ℝ, g ∂(p.1 s : Measure ℝ) = ∑ a : A, (π s {a} : ℝ) * (expectedReward ρ s a +
          γ * ∑ s' : S, nextStateProb ρ s a s' * ∫ g : ℝ, g ∂(p.1 s' : Measure ℝ))) ∧
      (∀ s a, ∫ g : ℝ, g ∂(p.2 (s, a) : Measure ℝ) =
        expectedReward ρ s a + γ * ∑ s' : S, nextStateProb ρ s a s' *
          ∑ a' : A, (π s' {a'} : ℝ) * ∫ g : ℝ, g ∂(p.2 (s', a') : Measure ℝ)) := by
  let _instS : Fintype S := Fintype.ofFinite S; let _instA : Fintype A := Fintype.ofFinite A
  have hlog : ∀ q : S × A, IsEssential (stateActionTransition ρ π) q →
      Integrable (fun z : S × ℝ ↦ logPlus |z.2|) (ρ q.1 q.2 : Measure (S × ℝ)) := fun ⟨s, a⟩ _ ↦ by
    refine Integrable.mono' ((hρ s a).abs) (measurable_logPlus.comp
      (continuous_abs.measurable.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (logPlus_nonneg _)]; by_cases hz : |z.2| ≤ 1
    · rw [logPlus_eq_zero_of_le_one hz]; exact abs_nonneg _
    · push Not at hz; rw [logPlus_eq_of_one_le hz.le]
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans hz)).trans (by linarith)
  obtain ⟨ηS, hηS⟩ := ((tfae_stateBellmanOp_existence ρ π hγ₀ hγ₁).out 1 3).mpr hlog
  obtain ⟨ηSA, hηSA⟩ := ((tfae_stateActionBellmanOp_existence ρ π hγ₀ hγ₁).out 1 3).mpr hlog
  have hret := integrable_mrpReturn_of_integrable_reward ρ π hγ₀ hγ₁ hρ
  have hηS_int : ∀ s, Integrable id (ηS s : Measure ℝ) := fun s ↦ by
    rw [(hasLaw_mrpReturn_of_fixedPoint ρ π hγ₀ hγ₁ hηS s).1,
      integrable_id_map_iff _ (measurable_mrpReturn γ)]; exact hret.2.1 s
  have hηSA_int : ∀ q : S × A, Integrable id (ηSA q : Measure ℝ) := fun ⟨s, a⟩ ↦ by
    rw [(hasLaw_mrpReturn_of_stateActionFixedPoint ρ π hγ₀ hγ₁ hηSA s a).1,
      integrable_id_map_iff _ (measurable_mrpReturn γ)]; exact hret.1 s a
  obtain ⟨hmix, hback⟩ := coupled_returnDistributions_satisfy_equations ρ π hγ₀ hγ₁ hηS hηSA
  refine ⟨(ηS, ηSA), ⟨hηS, hηSA, hηS_int, hηSA_int, hmix, hback,
    stateValue_bellmanEq_of_fixedPoint ρ π γ hηS hηS_int hρ,
    stateActionValue_bellmanEq_of_fixedPoint ρ π γ hηSA hηSA_int hρ⟩, ?_⟩
  rintro ⟨ηS', ηSA'⟩ ⟨h1, h2, _⟩; exact Prod.ext
    (unique_fixedPoint_stateBellmanOp ρ π hγ₀ hγ₁ h1 hηS)
    (unique_fixedPoint_stateActionBellmanOp ρ π hγ₀ hγ₁ h2 hηSA)
end FiniteMeanExistence
end Papers.arxiv_2202_00081
