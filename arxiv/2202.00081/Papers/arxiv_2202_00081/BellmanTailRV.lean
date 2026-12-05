module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.BellmanSeriesMRV
public import Papers.arxiv_2202_00081.CouplingAndMultivariate
public import Papers.arxiv_2202_00081.Existence
public import Papers.arxiv_2202_00081.IndependentCoordMRV
public import Papers.arxiv_2202_00081.MDPAndMean

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Pareto

/-!
# Regular Variation Transfer for Distributional Bellman Equations

Reachability reduction, geometric-time Markov occupation weights, axis-measure half-space
evaluations, regular variation transfer (Theorem 4, `\label{thm:regulary_varying_tails}`),
distributional policy evaluation corollary (Remark 6,
`\label{rem:distributional-policy-evaluation}`), Pareto-like tail preservation (Example 3,
`\label{ex:regvar}`), and an unreachable-subset counterexample from Sections 2 and 3.3 of
Julian Gerstenberg, Ralph Neininger, and Denis Spiegel, *On solutions of the distributional
Bellman equation* (`arXiv:2202.00081v1`), formalized under standard Lean axioms.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (Section 2, `\label{thm:regulary_varying_tails}`, `\label{ex:regvar}`,
  `\label{rem:distributional-policy-evaluation}`, and Section 3.3,
  `\label{sec:regularly_varying_tails}`, `arXiv:2202.00081v1`).

## Formalization notes

None beyond the singular-transition continuity-set condition documented in
`Papers.«arxiv-2202.00081».BellmanSeriesMRV`.
-/

public section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Reachability Reduction -/

section ReachabilityReduction

/-- Restriction of `pairLaw` to states reachable from `i`: unreachable states `j` are replaced by
`Dirac (0, j)` so that their rewards have trivial tails without altering the Markov chain or
discounted return series started at `i`. -/
@[expose] noncomputable def reachablePairLaw {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    Fin d → ProbabilityMeasure (ℝ × Fin d) := by
  classical
  exact fun j ↦ if Reaches (bellmanTransition pairLaw) i j then pairLaw j
    else ⟨Measure.dirac (0, j), Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `reachablePairLaw`. -/
theorem reachablePairLaw_def {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    reachablePairLaw pairLaw i j = by
      classical
      exact if Reaches (bellmanTransition pairLaw) i j then pairLaw j
        else ⟨Measure.dirac (0, j), Measure.dirac.isProbabilityMeasure⟩ := by
  classical
  simp [reachablePairLaw]

/-- On states `j` reachable from `i`, `reachablePairLaw pairLaw i j` agrees with `pairLaw j`. -/
theorem reachablePairLaw_of_reaches {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (h : Reaches (bellmanTransition pairLaw) i j) :
    reachablePairLaw pairLaw i j = pairLaw j := by
  classical
  dsimp only [reachablePairLaw]; exact ite_eq_left_iff.mpr fun hr ↦ absurd h hr

/-- On states `j` not reachable from `i`, `reachablePairLaw pairLaw i j` is `Dirac (0, j)`. -/
theorem reachablePairLaw_of_not_reaches {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (h : ¬ Reaches (bellmanTransition pairLaw) i j) :
    reachablePairLaw pairLaw i j = ⟨Measure.dirac (0, j), Measure.dirac.isProbabilityMeasure⟩ := by
  classical
  dsimp only [reachablePairLaw]; exact ite_eq_right_iff.mpr fun hr ↦ absurd hr h

private lemma transitionKernel_pow_succ_apply_singleton {d : ℕ}
    (Q : Fin d → ProbabilityMeasure (Fin d)) (t : ℕ) (i j : Fin d) :
    ((transitionKernel Q ^ (t + 1)) i) {j} =
      ∑ k : Fin d, ((transitionKernel Q ^ t) i) {k} * (transitionKernel Q k) {j} := by
  rw [show t + 1 = 1 + t from Nat.add_comm t 1, Kernel.pow_add, pow_one,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton j), lintegral_fintype]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma reaches_of_transitionKernel_pow_pos {d : ℕ}
    (Q : Fin d → ProbabilityMeasure (Fin d)) {t : ℕ} {i j : Fin d}
    (h : 0 < ((transitionKernel Q ^ t) i) {j}) : Reaches Q i j := by
  rw [reaches_def, Kernel.reaches_def]; exact ⟨t, h⟩

/-- Every `t`-step transition probability starting at `i` is unchanged under
`reachablePairLaw pairLaw i`. -/
theorem reachablePairLaw_transitionKernel_pow_apply {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) (t : ℕ) (j : Fin d) :
    ((transitionKernel (bellmanTransition (reachablePairLaw pairLaw i)) ^ t) i) {j} =
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i) {j} := by
  let Q := bellmanTransition pairLaw
  let Q' := bellmanTransition (reachablePairLaw pairLaw i)
  change ((transitionKernel Q' ^ t) i) {j} = ((transitionKernel Q ^ t) i) {j}
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [transitionKernel_pow_succ_apply_singleton, transitionKernel_pow_succ_apply_singleton]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [ih k]
    by_cases hreach : Reaches Q i k
    · rw [transitionKernel_apply, transitionKernel_apply, show Q' k = Q k by
        simp [Q', Q, bellmanTransition_def, reachablePairLaw_of_reaches pairLaw hreach]]
    · have hzero : ((transitionKernel Q ^ t) i) {k} = 0 := by
        by_contra hne
        exact hreach (reaches_of_transitionKernel_pow_pos Q (pos_iff_ne_zero.mpr hne))
      rw [hzero, zero_mul, zero_mul]

/-- Reachability from `i` is preserved under `reachablePairLaw pairLaw i`. -/
theorem reaches_reachablePairLaw_iff {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    Reaches (bellmanTransition (reachablePairLaw pairLaw i)) i j ↔
      Reaches (bellmanTransition pairLaw) i j := by
  simp only [reaches_def, Kernel.reaches_def, reachablePairLaw_transitionKernel_pow_apply pairLaw i]

/-- Starting from `diracStateMeasure i`, the Markov chain law on `ℕ → Fin d` is invariant under
replacing `pairLaw` with `reachablePairLaw pairLaw i`. -/
theorem reachablePairLaw_markovChainLaw_eq {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    markovChainLaw (diracStateMeasure i : Measure (Fin d))
        (transitionKernel (bellmanTransition (reachablePairLaw pairLaw i))) =
      markovChainLaw (diracStateMeasure i : Measure (Fin d))
        (transitionKernel (bellmanTransition pairLaw)) := by
  let Q := bellmanTransition pairLaw
  let Q' := bellmanTransition (reachablePairLaw pairLaw i)
  have hQ_eq : ∀ k : Fin d, Reaches Q i k → Q' k = Q k := fun k hk ↦ by
    simp [Q', Q, bellmanTransition_def, reachablePairLaw_of_reaches pairLaw hk]
  have hlaw : HasLaw (fun (ω : ℕ → Fin d) (n : ℕ) ↦ ω n)
      (markovChainLaw (diracStateMeasure i : Measure (Fin d)) (transitionKernel Q))
      (markovChainLaw (diracStateMeasure i : Measure (Fin d)) (transitionKernel Q')) := by
    refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (diracStateMeasure i : Measure (Fin d)) (transitionKernel Q)
      (X := fun (n : ℕ) (ω : ℕ → Fin d) ↦ ω n)
      (fun k ↦ (measurable_pi_apply k).aemeasurable)).mpr fun n w ↦ ?_
    rw [prefixLaw_def, blockLaw_def, markovChainLaw_map_prefix_apply_singleton]
    by_cases hw0 : w 0 = i
    · by_cases hall : ∀ k : Fin n, Reaches Q i (w k.castSucc)
      · congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [transitionKernel_apply, transitionKernel_apply, hQ_eq _ (hall k)]
      · push Not at hall
        have hbad : ∃ m : ℕ, ∃ hm : m < n, ¬ Reaches Q i (w ⟨m, Nat.lt_succ_of_lt hm⟩) := by
          obtain ⟨k, hk⟩ := hall; exact ⟨k.1, k.isLt, hk⟩
        classical
        let m₀ := Nat.find hbad
        obtain ⟨hm₀_lt, hm₀_not⟩ := Nat.find_spec hbad
        have hm₀_pos : 0 < m₀ := by
          by_contra h0; apply hm₀_not; rw [show (⟨m₀, Nat.lt_succ_of_lt hm₀_lt⟩ : Fin (n + 1)) = 0
            from Fin.ext (Nat.eq_zero_of_not_pos h0), hw0]
        obtain ⟨k₀, hk₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
        have hk₀_lt : k₀ < n := Nat.lt_of_succ_lt (hk₀_eq ▸ hm₀_lt)
        have hk₀_reach : Reaches Q i (w ⟨k₀, Nat.lt_succ_of_lt hk₀_lt⟩) := by
          by_contra hnot; exact Nat.find_min hbad (by omega) ⟨hk₀_lt, hnot⟩
        let kfin : Fin n := ⟨k₀, hk₀_lt⟩
        have hsucc_eq : w kfin.succ = w ⟨m₀, Nat.lt_succ_of_lt hm₀_lt⟩ :=
          congrArg w (Fin.ext hk₀_eq.symm)
        have htrans_zero : (transitionKernel Q (w kfin.castSucc)) {w kfin.succ} = 0 := by
          by_contra hne
          have hstep : Reaches Q (w kfin.castSucc) (w kfin.succ) := by
            rw [reaches_def]; exact Kernel.reaches_of_pos (pos_iff_ne_zero.mpr hne)
          rw [hsucc_eq] at hstep; exact hm₀_not (reaches_trans hk₀_reach hstep)
        have hQk0 : Q' (w kfin.castSucc) = Q (w kfin.castSucc) := hQ_eq _ hk₀_reach
        have htrans'_zero : (transitionKernel Q' (w kfin.castSucc)) {w kfin.succ} = 0 := by
          rw [transitionKernel_apply, hQk0, ← transitionKernel_apply, htrans_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ kfin) htrans'_zero,
          Finset.prod_eq_zero (Finset.mem_univ kfin) htrans_zero, mul_zero]
    · have hdirac : (diracStateMeasure i : Measure (Fin d)) {w 0} = 0 := by
        rw [toMeasure_diracStateMeasure, Measure.dirac_apply,
          Set.indicator_of_notMem (Ne.symm hw0)]
      rw [hdirac, zero_mul, zero_mul]
  have hmap := hlaw.map_eq
  rwa [show (fun (ω : ℕ → Fin d) (n : ℕ) ↦ ω n) = id from rfl, Measure.map_id] at hmap

private lemma condRewardLaw_reachablePairLaw_of_reaches {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i k : Fin d}
    (h : Reaches (bellmanTransition pairLaw) i k) (l : Fin d) :
    condRewardLaw (reachablePairLaw pairLaw i) k l = condRewardLaw pairLaw k l := by
  have h1 : transProb (reachablePairLaw pairLaw i) k l = transProb pairLaw k l := by
    simp [transProb_def, reachablePairLaw_of_reaches pairLaw h]
  by_cases hp : transProb pairLaw k l = 0
  · rw [condRewardLaw_of_transProb_eq_zero _ (h1.trans hp),
      condRewardLaw_of_transProb_eq_zero _ hp]
  · apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_condRewardLaw_of_transProb_ne_zero _ (by rwa [h1]),
      toMeasure_condRewardLaw_of_transProb_ne_zero _ hp, reachablePairLaw_of_reaches pairLaw h]

private lemma condRewardLaw_reachablePairLaw_of_not_reaches {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i k : Fin d}
    (h : ¬ Reaches (bellmanTransition pairLaw) i k) (l : Fin d) :
    condRewardLaw (reachablePairLaw pairLaw i) k l =
      ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
  by_cases hkl : k = l
  · subst hkl
    have hp : transProb (reachablePairLaw pairLaw i) k k = 1 := by
      rw [← NNReal.coe_inj, NNReal.coe_one, transProb_def,
        ← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real,
        reachablePairLaw_of_not_reaches pairLaw h]; simp
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_condRewardLaw_of_transProb_ne_zero _ (by simp [hp]),
      reachablePairLaw_of_not_reaches pairLaw h,
      ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk]
    ext B hB
    rw [Measure.map_apply measurable_fst hB,
      ProbabilityTheory.cond_apply (MeasurableSet.univ.prod (measurableSet_singleton k)),
      Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
    by_cases hB0 : (0 : ℝ) ∈ B <;> simp [hB0]
  · have hp : transProb (reachablePairLaw pairLaw i) k l = 0 := by
      rw [← NNReal.coe_inj, NNReal.coe_zero, transProb_def,
        ← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real,
        reachablePairLaw_of_not_reaches pairLaw h, ProbabilityMeasure.coe_mk,
        Measure.dirac_apply, Set.indicator_of_notMem (by simp [hkl]), ENNReal.toReal_zero]
    exact condRewardLaw_of_transProb_eq_zero _ hp

/-- The law of the infinite discounted return series `bellmanSeriesRV γ` started at `i` is
unchanged under replacing `pairLaw` with `reachablePairLaw pairLaw i`. -/
theorem bellmanSeriesRV_law_reachablePairLaw_eq {d : ℕ} (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    (bellmanProcessMeasure (diracStateMeasure i) (reachablePairLaw pairLaw i)).map
        (bellmanSeriesRV γ) =
      (bellmanProcessMeasure (diracStateMeasure i) pairLaw).map (bellmanSeriesRV γ) := by
  classical
  let Q := bellmanTransition pairLaw
  let P_rew := Measure.infinitePi
    (fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
  let P_rew' := Measure.infinitePi (fun q : (Fin d × Fin d) × ℕ ↦
    (condRewardLaw (reachablePairLaw pairLaw i) q.1.1 q.1.2 : Measure ℝ))
  let restr : (((Fin d × Fin d) × ℕ) → ℝ) → (((Fin d × Fin d) × ℕ) → ℝ) :=
    fun y q ↦ if Reaches Q i q.1.1 then y q else 0
  have hrestr_meas : Measurable restr := measurable_pi_iff.mpr fun q ↦ by
    by_cases h : Reaches Q i q.1.1 <;> simp only [restr, h, ↓reduceIte]
    exacts [measurable_pi_apply q, measurable_const]
  have hrew_map : P_rew.map restr = P_rew' := by
    have hind : iIndepFun (fun q (y : ((Fin d × Fin d) × ℕ) → ℝ) ↦ restr y q) P_rew :=
      (iIndepFun_infinitePi
        (P := fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
        (X := fun _ r ↦ r) (fun _ ↦ measurable_id)).comp
        (fun q r ↦ if Reaches Q i q.1.1 then r else 0) (fun q ↦ by
          by_cases h : Reaches Q i q.1.1 <;> simp only [h, ↓reduceIte]
          exacts [measurable_id, measurable_const])
    have hlaw : ∀ q : (Fin d × Fin d) × ℕ, HasLaw (fun y ↦ restr y q)
        (condRewardLaw (reachablePairLaw pairLaw i) q.1.1 q.1.2 : Measure ℝ) P_rew := fun q ↦ by
      by_cases h : Reaches Q i q.1.1
      · have hm : (fun y ↦ restr y q) = Function.eval q := funext fun y ↦ by simp [restr, h]
        refine ⟨hm ▸ (measurable_pi_apply q).aemeasurable, ?_⟩
        rw [hm, Measure.infinitePi_map_eval, condRewardLaw_reachablePairLaw_of_reaches pairLaw h]
      · have hm : (fun y ↦ restr y q) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [restr, h]
        refine ⟨hm ▸ measurable_const.aemeasurable, ?_⟩
        rw [hm, Measure.map_const, measure_univ, one_smul,
          condRewardLaw_reachablePairLaw_of_not_reaches pairLaw h]; rfl
    exact (hind.hasLaw_infinitePi hlaw hrestr_meas.aemeasurable).map_eq
  have hproc_map : (bellmanProcessMeasure (diracStateMeasure i) pairLaw).map (Prod.map id restr) =
      bellmanProcessMeasure (diracStateMeasure i) (reachablePairLaw pairLaw i) := by
    rw [bellmanProcessMeasure_def, bellmanProcessMeasure_def,
      ← reachablePairLaw_markovChainLaw_eq pairLaw i,
      ← Measure.map_prod_map _ _ measurable_id hrestr_meas, Measure.map_id, hrew_map]
  have hae_eq : (bellmanSeriesRV γ ∘ Prod.map id restr) =ᵐ[
      bellmanProcessMeasure (diracStateMeasure i) pairLaw] bellmanSeriesRV γ := by
    have hacc := ae_isAccessible_markovChainLaw (diracStateMeasure i) Q
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hacc] with ω hω
    simp only [Function.comp_apply, bellmanSeriesRV_def]; congr 1; ext t
    have ht_reach : Reaches Q i (ω.1 t) := by
      obtain ⟨i₀, hi₀, hr⟩ := (isAccessible_iff_exists_reaches (diracStateMeasure i) Q (ω.1 t)).mp
        (hω t)
      by_cases hi₀_eq : i₀ = i
      · rwa [hi₀_eq] at hr
      · rw [toMeasure_diracStateMeasure, Measure.dirac_apply,
          Set.indicator_of_notMem (by simp [Ne.symm hi₀_eq])] at hi₀
        exact absurd hi₀ (lt_irrefl 0)
    simp [restr, ht_reach]
  rw [← hproc_map, Measure.map_map (measurable_bellmanSeriesRV γ)
    (measurable_id.prodMap hrestr_meas), Measure.map_congr hae_eq]

/-- Fixed-point representation reduced to `reachablePairLaw pairLaw i`. -/
theorem fixedPoint_apply_eq_map_bellmanSeriesRV_reachablePairLaw {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) (i : Fin d) :
    (η i : Measure ℝ) = (bellmanProcessMeasure (diracStateMeasure i)
      (reachablePairLaw pairLaw i)).map (bellmanSeriesRV γ) := by
  rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ0 hγ1 pairLaw hfix i).1,
    bellmanSeriesRV_law_reachablePairLaw_eq]

end ReachabilityReduction

/-! ### 2. Geometric-Time Markov Occupation Weights -/

section GeometricOccupation

/-- Geometric-time occupation weight
$w_{ij} = \sum_{t=0}^\infty (1 - \gamma^\alpha) \gamma^{\alpha t} \mathbb{P}[I_t = j \mid I_0 = i]$
of state `j` starting from state `i`. -/
@[expose] noncomputable def geomMarkovWeight {d : ℕ} (γ α : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) : ℝ :=
  ∑' t : ℕ, (1 - γ ^ α) * γ ^ (α * t) *
    ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j}

/-- Definitional unfolding of `geomMarkovWeight`. -/
theorem geomMarkovWeight_def {d : ℕ} (γ α : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    geomMarkovWeight γ α pairLaw i j = ∑' t : ℕ, (1 - γ ^ α) * γ ^ (α * t) *
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j} := rfl

private lemma rpow_mul_natCast_eq_pow {γ α : ℝ} (hγ0 : 0 ≤ γ) (t : ℕ) :
    γ ^ (α * (t : ℝ)) = (γ ^ α) ^ t := by rw [Real.rpow_mul hγ0, Real.rpow_natCast]

/-- Geometric-time occupation weights are nonnegative for `0 < γ < 1` and `0 < α`. -/
theorem geomMarkovWeight_nonneg {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    0 ≤ geomMarkovWeight γ α pairLaw i j :=
  tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr
    (Real.rpow_lt_one hγ0.le hγ1 hα).le) (Real.rpow_nonneg hγ0.le _)) measureReal_nonneg

/-- Summability of the defining series for `geomMarkovWeight`. -/
theorem summable_geomMarkovWeight {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    Summable (fun t : ℕ ↦ (1 - γ ^ α) * γ ^ (α * t) *
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j}) := by
  have hγα_nonneg : 0 ≤ γ ^ α := Real.rpow_nonneg hγ0.le α
  have hγα_lt1 : γ ^ α < 1 := Real.rpow_lt_one hγ0.le hγ1 hα
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hγα_lt1.le)
    (Real.rpow_nonneg hγ0.le _)) measureReal_nonneg) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hγα_nonneg hγα_lt1).mul_left (1 - γ ^ α))
  rw [rpow_mul_natCast_eq_pow hγ0.le t, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hγα_nonneg t) ?_)
    (sub_nonneg.mpr hγα_lt1.le)
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := _))

/-- For `0 < γ < 1` and `0 < α`, the geometric occupation weights `w_{ij}` sum over `j` to `1`. -/
theorem sum_geomMarkovWeight_eq_one {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∑ j : Fin d, geomMarkovWeight γ α pairLaw i j = 1 := by
  have hγα_nonneg : 0 ≤ γ ^ α := Real.rpow_nonneg hγ0.le α
  have hγα_lt1 : γ ^ α < 1 := Real.rpow_lt_one hγ0.le hγ1 hα
  simp_rw [geomMarkovWeight_def]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ summable_geomMarkovWeight hγ0 hγ1 hα pairLaw i j)]
  have hterm : ∀ t : ℕ, (∑ j : Fin d, (1 - γ ^ α) * γ ^ (α * t) *
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j}) =
      (1 - γ ^ α) * (γ ^ α) ^ t := fun t ↦ by
    rw [← Finset.mul_sum, rpow_mul_natCast_eq_pow hγ0.le t]
    have hsum1 : ∑ j : Fin d,
        ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j} = 1 := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
        ← measure_biUnion_finset (fun j _ k _ hjk ↦ Set.disjoint_singleton.mpr hjk)
          (fun _ _ ↦ measurableSet_singleton _),
        show (⋃ j ∈ (Finset.univ : Finset (Fin d)), ({j} : Set (Fin d))) = Set.univ by ext; simp,
        measure_univ, ENNReal.toReal_one]
    rw [hsum1, mul_one]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hγα_nonneg hγα_lt1,
    mul_inv_cancel₀ (sub_pos.mpr hγα_lt1).ne']

/-- If `j` is reachable from `i`, then `geomMarkovWeight γ α pairLaw i j > 0`. -/
theorem geomMarkovWeight_pos_of_reaches {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (hreach : Reaches (bellmanTransition pairLaw) i j) :
    0 < geomMarkovWeight γ α pairLaw i j := by
  rw [reaches_def, Kernel.reaches_def] at hreach
  obtain ⟨t₀, ht₀⟩ := hreach
  have hγα_lt1 : γ ^ α < 1 := Real.rpow_lt_one hγ0.le hγ1 hα
  exact lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr hγα_lt1) (Real.rpow_pos_of_pos hγ0 _))
      (by rw [measureReal_def]; exact ENNReal.toReal_pos ht₀.ne' (measure_ne_top _ _)))
    ((summable_geomMarkovWeight hγ0 hγ1 hα pairLaw i j).le_tsum t₀ fun _ _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hγα_lt1.le) (Real.rpow_nonneg hγ0.le _))
        measureReal_nonneg)

/-- If `j` is not reachable from `i`, then `geomMarkovWeight γ α pairLaw i j = 0`. -/
theorem geomMarkovWeight_eq_zero_of_not_reaches {d : ℕ} (γ α : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (hnot : ¬ Reaches (bellmanTransition pairLaw) i j) :
    geomMarkovWeight γ α pairLaw i j = 0 := by
  rw [geomMarkovWeight_def]
  have hzero : ∀ t : ℕ, (1 - γ ^ α) * γ ^ (α * t) *
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j} = 0 := fun t ↦ by
    have hmeas0 : ((transitionKernel (bellmanTransition pairLaw) ^ t) i) {j} = 0 := by
      by_contra hne; exact hnot (reaches_of_transitionKernel_pow_pos _ (pos_iff_ne_zero.mpr hne))
    simp [measureReal_def, hmeas0]
  simp [hzero]

/-- `geomMarkovWeight` is invariant under replacing `pairLaw` with `reachablePairLaw pairLaw i`. -/
theorem geomMarkovWeight_reachablePairLaw_eq {d : ℕ} (γ α : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    geomMarkovWeight γ α (reachablePairLaw pairLaw i) i j =
      geomMarkovWeight γ α pairLaw i j := by
  simp only [geomMarkovWeight_def, measureReal_def,
    reachablePairLaw_transitionKernel_pow_apply pairLaw i]

/-- Geometric probability distribution on `ℕ` with failure parameter `q ∈ [0, 1)`, assigning mass
`(1 - q) * q ^ n` to `{n}`. -/
@[expose] noncomputable def geomNatMeasure (q : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 - q) * q ^ n) • Measure.dirac n

/-- Definitional unfolding of `geomNatMeasure`. -/
theorem geomNatMeasure_def (q : ℝ) :
    geomNatMeasure q =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 - q) * q ^ n) • Measure.dirac n := rfl

/-- Singleton mass of `geomNatMeasure q` at `n : ℕ`. -/
@[simp] theorem geomNatMeasure_apply_singleton (q : ℝ) (n : ℕ) :
    geomNatMeasure q {n} = ENNReal.ofReal ((1 - q) * q ^ n) := by
  rw [geomNatMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton n), tsum_eq_single n]
  exacts [by simp, fun m hm ↦ by simp [hm]]

/-- For `0 ≤ q < 1`, `geomNatMeasure q` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomNatMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsProbabilityMeasure (geomNatMeasure q) := by
  refine ⟨?_⟩
  rw [geomNatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 n))
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (1 - q)),
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
    mul_inv_cancel₀ (sub_pos.mpr hq1).ne', ENNReal.ofReal_one]

/-- Probabilistic interpretation of `geomMarkovWeight`: on `ℕ × (ℕ → Fin d)` with geometric law
`geomNatMeasure (γ ^ α)` independent of the Markov chain started at `i`, `w_{ij}` equals
`P.real {p | p.2 p.1 = j}`. -/
theorem geomMarkovWeight_eq_prob_geometric {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα : 0 < α) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    let P := (geomNatMeasure (γ ^ α)).prod
      (markovChainLaw (diracStateMeasure i : Measure (Fin d))
        (transitionKernel (bellmanTransition pairLaw)))
    geomMarkovWeight γ α pairLaw i j = P.real {p : ℕ × (ℕ → Fin d) | p.2 p.1 = j} := by
  intro P
  have hγα_nonneg : 0 ≤ γ ^ α := Real.rpow_nonneg hγ0.le α
  have hγα_lt1 : γ ^ α < 1 := Real.rpow_lt_one hγ0.le hγ1 hα
  have : IsProbabilityMeasure (geomNatMeasure (γ ^ α)) :=
    isProbabilityMeasure_geomNatMeasure hγα_nonneg hγα_lt1
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 - γ ^ α) * γ ^ (α * n) *
      ((transitionKernel (bellmanTransition pairLaw) ^ n) i).real {j} := fun _ ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hγα_lt1.le) (Real.rpow_nonneg hγ0.le _))
      measureReal_nonneg
  have hP_meas : P {p : ℕ × (ℕ → Fin d) | p.2 p.1 = j} =
      ∑' n : ℕ, ENNReal.ofReal ((1 - γ ^ α) * γ ^ (α * n) *
        ((transitionKernel (bellmanTransition pairLaw) ^ n) i).real {j}) := by
    rw [show {p : ℕ × (ℕ → Fin d) | p.2 p.1 = j} =
        ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ ((fun w : ℕ → Fin d ↦ w n) ⁻¹' {j}) by ext ⟨n, w⟩; simp,
      measure_iUnion (fun m n hmn ↦ Set.disjoint_prod.mpr (Or.inl (Set.disjoint_singleton.mpr hmn)))
        (fun n ↦ (measurableSet_singleton n).prod
          ((measurableSet_singleton j).preimage (measurable_pi_apply n)))]
    refine tsum_congr fun n ↦ ?_
    dsimp only [P]; rw [Measure.prod_prod, geomNatMeasure_apply_singleton,
      show ((fun w : ℕ → Fin d ↦ w n) ⁻¹' {j}) = {w : ℕ → Fin d | w n = j} from rfl,
      Measure.markovChainLaw_setOf_apply_eq_comp, toMeasure_diracStateMeasure,
      Measure.dirac_bind (Kernel.measurable _), rpow_mul_natCast_eq_pow hγ0.le n,
      ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hγα_lt1.le) (pow_nonneg hγα_nonneg n)),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, hP_meas,
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg (summable_geomMarkovWeight hγ0 hγ1 hα pairLaw i j),
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg), geomMarkovWeight_def]

end GeometricOccupation

/-! ### 3. Axis-Measure Frontier Vanishing and Half-Space Evaluations -/

section AxisHalfSpaces

private lemma mrvLimitMeasure_coord_eq_zero {d : ℕ} (α : ℝ)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] (j : Fin d) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    mrvLimitMeasure α P_Θ {x : EuclideanSpace ℝ (Fin d) | x j = r₀} = 0 := by
  have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
  let F : Set (EuclideanSpace ℝ (Fin d)) := {x | x j = r₀}
  have hF_meas : MeasurableSet F :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ hF_meas,
    Measure.prod_apply_symm (((measurable_polarMap d) hF_meas).inter
      (measurableSet_Ioi.prod MeasurableSet.univ))]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun θ ↦ ?_)
  refine measure_mono_null (s := {r : ℝ | (r, θ) ∈ (polarMap d ⁻¹' F) ∩
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)}) (t := {r₀ / ((θ : EuclideanSpace ℝ (Fin d)) j)})
      ?_ (radialMeasure_singleton α _)
  rintro r ⟨hr1, _⟩
  simp only [Set.mem_preimage, F, polarMap_apply, PiLp.smul_apply, smul_eq_mul,
    Set.mem_ofPred_eq] at hr1
  have hθj : (θ : EuclideanSpace ℝ (Fin d)) j ≠ 0 := by
    intro hz; simp [hz] at hr1; exact hr₀ hr1.symm
  rw [Set.mem_singleton_iff, eq_div_iff hθj]; exact hr1

private lemma mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_eq_zero
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d)
    {B : Set (EuclideanSpace ℝ (Fin d))} {b : ℝ} (hb : b ≠ 0)
    (hfront_sub : frontier B ⊆ {z : EuclideanSpace ℝ (Fin d) | z i = b}) :
    mrvLimitMeasure α (axisSpectralMeasure d q' c')
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈ frontier B} = 0 := by
  have : IsProbabilityMeasure (axisSpectralMeasure d q' c') :=
    isProbabilityMeasure_axisSpectralMeasure hq0 hq1 hc0 hc_pos
  let j := bellmanIndex J_seq t i
  have hsub : {x : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈ frontier B} ⊆
      {x : EuclideanSpace ℝ (Fin d) | x j = (γ ^ t)⁻¹ * b} := by
    intro x hx
    have h1 : (WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp)) i = b := hfront_sub hx
    simp only [Set.mem_ofPred_eq, prod_bellmanMatrix_mulVec] at h1 ⊢
    change x.ofLp j = (γ ^ t)⁻¹ * b
    calc x.ofLp j = (γ ^ t)⁻¹ * (γ ^ t * x.ofLp j) := by field_simp [(pow_pos hγ t).ne']
      _ = (γ ^ t)⁻¹ * b := by rw [h1]
  exact measure_mono_null hsub (mrvLimitMeasure_coord_eq_zero α (axisSpectralMeasure d q' c') j
    (mul_ne_zero (inv_ne_zero (pow_pos hγ t).ne') hb))

private lemma frontier_halfspace_subset {d : ℕ} (i : Fin d) (b : ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_open : IsOpen C)
    (hC_cl : closure C ⊆ {z : EuclideanSpace ℝ (Fin d) | z i = b} ∪ C) :
    frontier C ⊆ {z : EuclideanSpace ℝ (Fin d) | z i = b} := by
  rw [hC_open.frontier_eq]; rintro z ⟨hz_cl, hz_not⟩; exact (hC_cl hz_cl).resolve_right hz_not

/-- Frontier vanishing for preimages of `{z | 1 < z i}` under `bellmanMatrixProd γ J_seq t`
against `mrvLimitMeasure α (axisSpectralMeasure d q' c')`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_Ioi_eq_zero
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) :
    mrvLimitMeasure α (axisSpectralMeasure d q' c')
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
          frontier {z : EuclideanSpace ℝ (Fin d) | 1 < z i}} = 0 := by
  refine mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_eq_zero
    hq0 hq1 hc0 hc_pos hγ J_seq t i (b := 1) one_ne_zero
    (frontier_halfspace_subset i 1
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)) fun z hz ↦ ?_)
  have hle : 1 ≤ z i := (isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).closure_subset_iff.mpr
    (fun _ hw ↦ le_of_lt hw) hz
  rcases eq_or_lt_of_le hle with h | h; exacts [Or.inl h.symm, Or.inr h]

/-- Frontier vanishing for preimages of `{z | z i < -1}` under `bellmanMatrixProd γ J_seq t`
against `mrvLimitMeasure α (axisSpectralMeasure d q' c')`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_Iio_eq_zero
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) :
    mrvLimitMeasure α (axisSpectralMeasure d q' c')
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
          frontier {z : EuclideanSpace ℝ (Fin d) | z i < -1}} = 0 := by
  refine mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_eq_zero
    hq0 hq1 hc0 hc_pos hγ J_seq t i (b := -1) (by norm_num)
    (frontier_halfspace_subset i (-1)
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i) continuous_const) fun z hz ↦ ?_)
  have hle : z i ≤ -1 := (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    continuous_const).closure_subset_iff.mpr (fun _ hw ↦ le_of_lt hw) hz
  rcases eq_or_lt_of_le hle with h | h; exacts [Or.inl h, Or.inr h]

private lemma mrvLimitMeasure_smul_inv_pow_real {d : ℕ}
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ] {α γ : ℝ} (hγ : 0 < γ) (t : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (mrvLimitMeasure α P_Θ).real ((γ ^ t)⁻¹ • A) =
      γ ^ (α * t) * (mrvLimitMeasure α P_Θ).real A := by
  have hγt_pos : 0 < γ ^ t := pow_pos hγ t
  rw [measureReal_def, mrvLimitMeasure_smul α P_Θ (inv_pos.mpr hγt_pos), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr hγt_pos.le) _), ← measureReal_def]
  congr 1; rw [Real.inv_rpow hγt_pos.le, ← Real.rpow_neg hγt_pos.le, neg_neg, ← Real.rpow_natCast,
    ← Real.rpow_mul hγ.le, mul_comm (t : ℝ) α]

private lemma mrvLimitMeasure_axisSpectralMeasure_preimage_coord_mem_real
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) (S : Set ℝ) :
    (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
          {z : EuclideanSpace ℝ (Fin d) | z i ∈ S}} =
      γ ^ (α * t) * (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {y : EuclideanSpace ℝ (Fin d) | y (bellmanIndex J_seq t i) ∈ S} := by
  have : IsProbabilityMeasure (axisSpectralMeasure d q' c') :=
    isProbabilityMeasure_axisSpectralMeasure hq0 hq1 hc0 hc_pos
  have hset : {x : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
        {z : EuclideanSpace ℝ (Fin d) | z i ∈ S}} =
      (γ ^ t)⁻¹ • {y : EuclideanSpace ℝ (Fin d) | y (bellmanIndex J_seq t i) ∈ S} := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero (pow_pos hγ t).ne'), inv_inv]
    simp [prod_bellmanMatrix_mulVec]
  rw [hset, mrvLimitMeasure_smul_inv_pow_real _ hγ t]

/-- Exact evaluation of `mrvLimitMeasure α (axisSpectralMeasure d q' c')` on the preimage of
`{z | 1 < z i}` under `bellmanMatrixProd γ J_seq t`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_preimage_Ioi_real
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) :
    (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
          {z : EuclideanSpace ℝ (Fin d) | 1 < z i}} =
      γ ^ (α * t) *
        (q' (bellmanIndex J_seq t i) * c' (bellmanIndex J_seq t i) / ∑ k : Fin d, c' k) := by
  have h1 := mrvLimitMeasure_axisSpectralMeasure_preimage_coord_mem_real (α := α)
    hq0 hq1 hc0 hc_pos hγ J_seq t i (Set.Ioi 1)
  simp only [Set.mem_Ioi] at h1
  exact h1.trans (by rw [mrvLimitMeasure_axisSpectralMeasure_Ioi hα hq0 hq1 hc0 hc_pos])

/-- Exact evaluation of `mrvLimitMeasure α (axisSpectralMeasure d q' c')` on the preimage of
`{z | z i < -1}` under `bellmanMatrixProd γ J_seq t`. -/
theorem mrvLimitMeasure_axisSpectralMeasure_preimage_Iio_real
    {d : ℕ} {q' c' : Fin d → ℝ} (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1)
    (hc0 : ∀ j, 0 ≤ c' j) (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) :
    (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈
          {z : EuclideanSpace ℝ (Fin d) | z i < -1}} =
      γ ^ (α * t) *
        ((1 - q' (bellmanIndex J_seq t i)) * c' (bellmanIndex J_seq t i) / ∑ k : Fin d, c' k) := by
  have h1 := mrvLimitMeasure_axisSpectralMeasure_preimage_coord_mem_real (α := α)
    hq0 hq1 hc0 hc_pos hγ J_seq t i (Set.Iio (-1))
  simp only [Set.mem_Iio] at h1
  exact h1.trans (by rw [mrvLimitMeasure_axisSpectralMeasure_Iio hα hq0 hq1 hc0 hc_pos])

private lemma integral_comp_bellmanIndex {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (t : ℕ) (i : Fin d) (f : Fin d → ℝ) :
    (∫ ω : CouplingProcessSpace d, f (bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i)
      ∂couplingProcessMeasure jointLaw) = ∑ j : Fin d,
      ((transitionKernel (bellmanTransition (couplingMarginals jointLaw)) ^ t) i).real {j} *
        f j := by
  let P := couplingProcessMeasure jointLaw
  let Q := bellmanTransition (couplingMarginals jointLaw)
  let I_t : CouplingProcessSpace d → Fin d := fun ω ↦ bellmanIndex (fun s ↦ (couplingRJ s ω).2) t i
  have hchain := hasLaw_bellmanIndex_chain jointLaw i
  have hI_law : HasLaw I_t ((transitionKernel Q ^ t) i) P := by
    refine ⟨(measurable_pi_apply t).comp_aemeasurable hchain.aemeasurable, ?_⟩
    change (P.map (Function.eval t ∘ fun ω s ↦ bellmanIndex (fun r ↦ (couplingRJ r ω).2) s i)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply t).aemeasurable
        hchain.aemeasurable, hchain.map_eq, Measure.markovChainLaw_map_eval,
      toMeasure_diracStateMeasure, Measure.dirac_bind (Kernel.measurable _)]
  rw [show (∫ ω : CouplingProcessSpace d, f (I_t ω) ∂P) = ∫ j : Fin d, f j ∂(P.map I_t) from
      (integral_map hI_law.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm,
    hI_law.map_eq, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]

private lemma integral_mrvLimitMeasure_axisSpectralMeasure_preimage_set
    {d : ℕ} (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {q' c' : Fin d → ℝ}
    {α γ : ℝ} (t : ℕ) (i : Fin d) (C : Set (EuclideanSpace ℝ (Fin d))) (w : Fin d → ℝ)
    (hpoint : ∀ J_seq : ℕ → Fin d → Fin d,
      (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ x.ofLp) ∈ C} =
      γ ^ (α * t) * (w (bellmanIndex J_seq t i) / ∑ k : Fin d, c' k)) :
    (∫ ω : CouplingProcessSpace d,
      (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
      ∂couplingProcessMeasure jointLaw) = γ ^ (α * t) * (∑ j : Fin d,
      ((transitionKernel (bellmanTransition (couplingMarginals jointLaw)) ^ t) i).real {j} *
        w j) / ∑ k : Fin d, c' k := by
  simp_rw [hpoint]
  rw [integral_comp_bellmanIndex jointLaw t i (fun j ↦ γ ^ (α * t) * (w j / ∑ k : Fin d, c' k)),
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expected `t`-step axis-limit measure of `{z | 1 < z i}` under
`couplingProcessMeasure jointLaw`. -/
theorem integral_mrvLimitMeasure_axisSpectralMeasure_preimage_Ioi
    {d : ℕ} (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {q' c' : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1) (hc0 : ∀ j, 0 ≤ c' j)
    (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (t : ℕ) (i : Fin d) :
    (∫ ω : CouplingProcessSpace d,
      (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
            {z : EuclideanSpace ℝ (Fin d) | 1 < z i}}
      ∂couplingProcessMeasure jointLaw) = γ ^ (α * t) * (∑ j : Fin d,
      ((transitionKernel (bellmanTransition (couplingMarginals jointLaw)) ^ t) i).real {j} *
        (q' j * c' j)) / ∑ k : Fin d, c' k :=
  integral_mrvLimitMeasure_axisSpectralMeasure_preimage_set jointLaw t i _ _ fun J_seq ↦
    mrvLimitMeasure_axisSpectralMeasure_preimage_Ioi_real hq0 hq1 hc0 hc_pos hα hγ J_seq t i

/-- Expected `t`-step axis-limit measure of `{z | z i < -1}` under
`couplingProcessMeasure jointLaw`. -/
theorem integral_mrvLimitMeasure_axisSpectralMeasure_preimage_Iio
    {d : ℕ} (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {q' c' : Fin d → ℝ}
    (hq0 : ∀ j, 0 ≤ q' j) (hq1 : ∀ j, q' j ≤ 1) (hc0 : ∀ j, 0 ≤ c' j)
    (hc_pos : 0 < ∑ j : Fin d, c' j) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (t : ℕ) (i : Fin d) :
    (∫ ω : CouplingProcessSpace d,
      (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
            {z : EuclideanSpace ℝ (Fin d) | z i < -1}}
      ∂couplingProcessMeasure jointLaw) = γ ^ (α * t) * (∑ j : Fin d,
      ((transitionKernel (bellmanTransition (couplingMarginals jointLaw)) ^ t) i).real {j} *
        ((1 - q' j) * c' j)) / ∑ k : Fin d, c' k :=
  integral_mrvLimitMeasure_axisSpectralMeasure_preimage_set jointLaw t i _ _ fun J_seq ↦
    mrvLimitMeasure_axisSpectralMeasure_preimage_Iio_real hq0 hq1 hc0 hc_pos hα hγ J_seq t i

end AxisHalfSpaces

/-! ### 4. Regular Variation Transfer for Bellman Fixed Points and MDPs -/

section BellmanRegularVariation

private lemma hasLaw_indepCoupling_coord_fst {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (j : Fin d) :
    HasLaw (fun rj : Fin d → ℝ × Fin d ↦ (rj j).1)
      ((pairLaw j : Measure (ℝ × Fin d)).map Prod.fst)
      (indepCoupling pairLaw : Measure (Fin d → ℝ × Fin d)) := by
  refine ⟨(measurable_fst.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
  rw [toMeasure_indepCoupling, show (fun rj : Fin d → ℝ × Fin d ↦ (rj j).1) =
    Prod.fst ∘ Function.eval j from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply j),
    (measurePreserving_eval (fun k ↦ (pairLaw k : Measure (ℝ × Fin d))) j).map_eq]

private lemma iIndepFun_indepCoupling_fst {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    iIndepFun (fun (j : Fin d) (rj : Fin d → ℝ × Fin d) ↦ (rj j).1)
      (indepCoupling pairLaw : Measure (Fin d → ℝ × Fin d)) := by
  rw [toMeasure_indepCoupling]
  exact (iIndepFun_pi (X := fun (_ : Fin d) (p : ℝ × Fin d) ↦ p)
    (fun _ ↦ aemeasurable_id)).comp (fun _ (p : ℝ × Fin d) ↦ p.1) (fun _ ↦ measurable_fst)

private lemma tsum_geom_weighted_sum {d : ℕ} {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) (a : Fin d → ℝ) :
    (∑' t : ℕ, γ ^ (α * t) * (∑ j : Fin d,
      ((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j} * a j)) =
    (∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * a j) / (1 - γ ^ α) := by
  have h1m_pos : 0 < 1 - γ ^ α := sub_pos.mpr (Real.rpow_lt_one hγ0.le hγ1 hα)
  have hsum_j : ∀ j : Fin d, Summable (fun t : ℕ ↦
      γ ^ (α * t) * (((transitionKernel (bellmanTransition pairLaw) ^ t) i).real {j} * a j)) :=
    fun j ↦ ((summable_geomMarkovWeight hγ0 hγ1 hα pairLaw i j).mul_left
      ((1 - γ ^ α)⁻¹ * a j)).congr fun t ↦ by field_simp [h1m_pos.ne']
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun j _ ↦ hsum_j j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [geomMarkovWeight_def, ← tsum_mul_right, ← tsum_div_const]
  exact tsum_congr fun t ↦ by field_simp [h1m_pos.ne']

private lemma logPlus_mono : Monotone logPlus := fun x y hxy ↦ by
  rw [logPlus_eq_log_max, logPlus_eq_log_max]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right x 1)) (max_le_max_right 1 hxy)

private lemma lt_logPlus_iff_exp_lt {t x : ℝ} (ht : 0 < t) :
    t < logPlus x ↔ Real.exp t < x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hgt1 : 1 < x := lt_of_not_ge fun hle ↦ by
      rw [logPlus_eq_zero_of_le_one hle] at h; exact lt_asymm ht h
    rw [logPlus_eq_of_one_le hgt1.le] at h
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hgt1)).mp h
  · have hgt1 : 1 < x := (Real.one_lt_exp_iff.mpr ht).trans h
    rw [logPlus_eq_of_one_le hgt1.le]; exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hgt1)).mpr h

private lemma integrable_logPlus_coord_of_isMultivariateRegularlyVarying {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α) (k : Fin d) :
    Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
      (couplingMarginals jointLaw k : Measure (ℝ × Fin d)) := by
  let P := (jointLaw : Measure (Fin d → ℝ × Fin d))
  let R_vec : (Fin d → ℝ × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)
  have hR_meas : Measurable R_vec := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hlogV_aem : AEMeasurable (fun rj ↦ logPlus ‖R_vec rj‖) P :=
    continuous_logPlus.measurable.comp_aemeasurable hR_meas.norm.aemeasurable
  have hint_norm : Integrable (fun rj ↦ logPlus ‖R_vec rj‖) P := by
    refine ⟨hlogV_aem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ logPlus_nonneg _),
      lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ ↦ logPlus_nonneg _) hlogV_aem]
    let f : ℝ → ℝ := fun x ↦ P.real {rj | x < ‖R_vec rj‖}
    have hf_anti : Antitone f := fun _ _ hxy ↦
      measureReal_mono (fun _ hrj ↦ lt_of_le_of_lt hxy hrj) (measure_ne_top P _)
    obtain ⟨A, _, T, hT_pos, hf_pos, hpot⟩ :=
      hMRV.isRegularlyVarying_norm.hasPotterBound hf_anti.measurable (α / 2) (half_pos hMRV.α_pos)
    let t₀ : ℝ := max 0 (Real.log T)
    let C : ℝ := max (P.real Set.univ * Real.exp ((α / 2) * t₀)) (A * f T * T ^ (α / 2))
    have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
        P {rj | t < logPlus ‖R_vec rj‖} ≤ ENNReal.ofReal (C * Real.exp (-(α / 2) * t)) := by
      intro t ht
      rw [show {rj | t < logPlus ‖R_vec rj‖} = {rj | Real.exp t < ‖R_vec rj‖} from
          by ext rj; exact lt_logPlus_iff_exp_lt ht,
        ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases ht_le : t ≤ t₀
      · calc f (Real.exp t) ≤ P.real Set.univ :=
              measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
          _ ≤ P.real Set.univ * Real.exp ((α / 2) * (t₀ - t)) := le_mul_of_one_le_right
              measureReal_nonneg (Real.one_le_exp (mul_nonneg (half_pos hMRV.α_pos).le
                (sub_nonneg.mpr ht_le)))
          _ = (P.real Set.univ * Real.exp ((α / 2) * t₀)) * Real.exp (-(α / 2) * t) := by
              rw [show (α / 2) * (t₀ - t) = (α / 2) * t₀ + -(α / 2) * t by ring,
                Real.exp_add, mul_assoc]
          _ ≤ C * Real.exp (-(α / 2) * t) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      · have hT_le_exp : T ≤ Real.exp t := ((Real.log_lt_iff_lt_exp hT_pos).mp
          (lt_of_le_of_lt (le_max_right 0 (Real.log T)) (lt_of_not_ge ht_le))).le
        have hpot_t := hpot T le_rfl (Real.exp t) hT_le_exp
        rw [div_le_iff₀ (hf_pos T le_rfl), max_eq_left (Real.rpow_le_rpow_of_exponent_le
          ((one_le_div hT_pos).mpr hT_le_exp) (by linarith [hMRV.α_pos]))] at hpot_t
        have hpos_div : 0 < Real.exp t / T := div_pos (Real.exp_pos t) hT_pos
        have hexp_simpl : A * (Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2) * f T =
            (A * f T * T ^ (α / 2)) * Real.exp (-(α / 2) * t) := by
          rw [show A * (Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2) * f T =
                A * f T * ((Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2)) by ring,
            ← Real.rpow_add hpos_div, show -α + α / 2 = -(α / 2) by ring,
            Real.div_rpow (Real.exp_pos t).le hT_pos.le, Real.rpow_neg hT_pos.le,
            div_inv_eq_mul, ← Real.exp_mul, mul_comm t (-(α / 2))]; ring
        rw [hexp_simpl] at hpot_t
        exact hpot_t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hexp_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(α / 2) * t)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith [hMRV.α_pos] : -(α / 2) < 0) 0).const_mul C
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound) hexp_int.setLIntegral_lt_top
  have hint_coord : Integrable (fun rj : Fin d → ℝ × Fin d ↦ logPlus |(rj k).1|) P := by
    refine hint_norm.mono' (continuous_logPlus.measurable.comp (continuous_abs.measurable.comp
      (measurable_fst.comp (measurable_pi_apply k)))).aestronglyMeasurable
      (Eventually.of_forall fun rj ↦ ?_)
    rw [Real.norm_of_nonneg (logPlus_nonneg _)]
    exact logPlus_mono (by simpa [R_vec, Real.norm_eq_abs] using PiLp.norm_apply_le (R_vec rj) k)
  rw [couplingMarginals_apply, ProbabilityMeasure.toMeasure_map jointLaw]
  exact (integrable_map_measure ((continuous_logPlus.measurable.comp
    (continuous_abs.measurable.comp measurable_fst)).aestronglyMeasurable)
    (measurable_pi_apply k).aemeasurable).mpr hint_coord

/-- **Theorem 4 (`\label{thm:regulary_varying_tails}`, series form)**: under the reachability-only
regular variation assumptions at state `i`, the discounted Bellman return series
`bellmanSeriesRV γ` started at `i` satisfies the exact positive and negative tail asymptotics
and is univariate regularly varying with index `α`. -/
theorem bellmanSeriesRV_tail_asymptotics_of_reaches {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (q c : Fin d → ℝ)
    (hreach : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      0 ≤ q j ∧ q j ≤ 1 ∧ 0 ≤ c j ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | x < p.1} /
          (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)) ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | p.1 < -x} /
          (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j)))
    (hex_pos : ∃ j : Fin d, Reaches (bellmanTransition pairLaw) i j ∧ 0 < c j) :
    let μ := (bellmanProcessMeasure (diracStateMeasure i) pairLaw).map (bellmanSeriesRV γ)
    Tendsto (fun x ↦ μ.real (Set.Ioi x) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * q j * c j) / (1 - γ ^ α))) ∧
    Tendsto (fun x ↦ μ.real (Set.Iio (-x)) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * (1 - q j) * c j) / (1 - γ ^ α))) ∧
    IsUnivariateRegularlyVarying μ id α := by
  classical
  intro μ
  let Q := bellmanTransition pairLaw
  let pairLaw' := reachablePairLaw pairLaw i
  let q' : Fin d → ℝ := fun j ↦ if Reaches Q i j then q j else 0
  let c' : Fin d → ℝ := fun j ↦ if Reaches Q i j then c j else 0
  have hq0' : ∀ j, 0 ≤ q' j := fun j ↦ by
    dsimp only [q']; split_ifs with h; exacts [(hreach j h).1, le_rfl]
  have hq1' : ∀ j, q' j ≤ 1 := fun j ↦ by
    dsimp only [q']; split_ifs with h; exacts [(hreach j h).2.1, zero_le_one]
  have hc0' : ∀ j, 0 ≤ c' j := fun j ↦ by
    dsimp only [c']; split_ifs with h; exacts [(hreach j h).2.2.1, le_rfl]
  obtain ⟨j₀, hj₀_reach, hj₀_pos⟩ := hex_pos
  have hc'_pos : 0 < ∑ j : Fin d, c' j := lt_of_lt_of_le
    (by dsimp only [c']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₀_reach h]; exact hj₀_pos)
    (Finset.single_le_sum (f := c') (fun j _ ↦ hc0' j) (Finset.mem_univ j₀))
  let jointLaw' := indepCoupling pairLaw'
  let P' : Measure (Fin d → ℝ × Fin d) := (jointLaw' : Measure (Fin d → ℝ × Fin d))
  have hR_meas : ∀ j : Fin d, Measurable (fun rj : Fin d → ℝ × Fin d ↦ (rj j).1) :=
    fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hR_indep := iIndepFun_indepCoupling_fst pairLaw'
  have hR_tail' : ∀ (j : Fin d) (S : ℝ → Set ℝ) (lim : ℝ),
      (∀ x, MeasurableSet (S x)) → (∀ᶠ x in atTop, (0 : ℝ) ∉ S x) →
      (Reaches Q i j → Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | p.1 ∈ S x} /
        (x ^ (-α) * L x)) atTop (𝓝 lim)) →
      Tendsto (fun x ↦ P'.real {rj | (rj j).1 ∈ S x} / (x ^ (-α) * L x))
        atTop (𝓝 (if Reaches Q i j then lim else 0)) := by
    intro j S lim hS_meas hS_not0 hlim
    have hlaw_j : ∀ x : ℝ, P'.real {rj | (rj j).1 ∈ S x} =
        (pairLaw' j : Measure (ℝ × Fin d)).real {p | p.1 ∈ S x} := fun x ↦ by
      rw [show {rj : Fin d → ℝ × Fin d | (rj j).1 ∈ S x} =
          (fun rj : Fin d → ℝ × Fin d ↦ (rj j).1) ⁻¹' S x from rfl,
        measureReal_def, ← Measure.map_apply (hR_meas j) (hS_meas x),
        (hasLaw_indepCoupling_coord_fst pairLaw' j).map_eq,
        Measure.map_apply measurable_fst (hS_meas x), measureReal_def]; rfl
    by_cases h : Reaches Q i j
    · rw [ite_eq_left_iff.mpr fun hr ↦ absurd h hr]
      refine (hlim h).congr fun x ↦ ?_
      rw [hlaw_j]; simp [pairLaw', reachablePairLaw_of_reaches pairLaw h]
    · rw [ite_eq_right_iff.mpr fun hr ↦ absurd hr h]
      refine tendsto_const_nhds.congr' (hS_not0.mono fun x hx0 ↦ ?_)
      have hdir : (pairLaw' j : Measure (ℝ × Fin d)).real {p | p.1 ∈ S x} = 0 := by
        dsimp only [pairLaw']
        rw [reachablePairLaw_of_not_reaches pairLaw h, ProbabilityMeasure.coe_mk, measureReal_def,
          Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx0), ENNReal.toReal_zero]
      dsimp only; rw [hlaw_j, hdir, zero_div]
  have hR_pos' : ∀ j : Fin d,
      Tendsto (fun x ↦ P'.real {rj | x < (rj j).1} / (x ^ (-α) * L x)) atTop (𝓝 (q' j * c' j)) :=
    fun j ↦ (show q' j * c' j = if Reaches Q i j then q j * c j else 0 by
      by_cases h : Reaches Q i j <;> simp [q', c', h]) ▸
    hR_tail' j Set.Ioi (q j * c j) (fun _ ↦ measurableSet_Ioi)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ not_lt.mpr hx.le)
      (fun h ↦ (hreach j h).2.2.2.1)
  have hR_neg' : ∀ j : Fin d, Tendsto (fun x ↦ P'.real {rj | (rj j).1 < -x} / (x ^ (-α) * L x))
      atTop (𝓝 ((1 - q' j) * c' j)) := fun j ↦
    (show (1 - q' j) * c' j = if Reaches Q i j then (1 - q j) * c j else 0 by
      by_cases h : Reaches Q i j <;> simp [q', c', h]) ▸
    hR_tail' j (fun x ↦ Set.Iio (-x)) ((1 - q j) * c j) (fun _ ↦ measurableSet_Iio)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by simp only [Set.mem_Iio, not_lt]; linarith)
      (fun h ↦ (hreach j h).2.2.2.2)
  have hMRV' : IsMultivariateRegularlyVarying P' (fun rj ↦ WithLp.toLp 2 (fun j ↦ (rj j).1)) α :=
    isMultivariateRegularlyVarying_of_indep hR_meas hR_indep hα hL hq0' hq1' hc0' hc'_pos
      hR_pos' hR_neg'
  have hSpec' := tendsto_evalOnUnitDirection_of_indep hR_meas hR_indep hα hL hq0' hq1' hc0' hc'_pos
    hR_pos' hR_neg'
  have hnorm' := tendsto_norm_piLp_div_of_indep hR_meas hR_indep hα hL hq0' hq1' hc0' hc'_pos
    hR_pos' hR_neg'
  have : IsProbabilityMeasure (axisSpectralMeasure d q' c') :=
    isProbabilityMeasure_axisSpectralMeasure hq0' hq1' hc0' hc'_pos
  obtain ⟨ζ', hfix'⟩ := ((tfae_multivariateBellmanOp_existence hγ0 hγ1 jointLaw').out 6 1).mp
    (fun k _ ↦ integrable_logPlus_coord_of_isMultivariateRegularlyVarying jointLaw' hMRV' k)
  have hfix'_law := fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw' hfix'
  have hη'_fix : bellmanOp γ pairLaw' (fun k ↦ ζ'.map (Function.eval k)) =
      fun k ↦ ζ'.map (Function.eval k) := by
    rw [← couplingMarginals_indepCoupling pairLaw']
    exact fixedPoint_couplingMarginals_of_multivariateBellmanOp γ jointLaw' hfix'
  have hμ_eq_ζ' : μ = (ζ'.map (Function.eval i) : Measure ℝ) := by
    rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ0 hγ1 pairLaw' hη'_fix i).1,
      bellmanSeriesRV_law_reachablePairLaw_eq]
  let P_coup := couplingProcessMeasure jointLaw'
  let V0 : (Fin d → ℝ × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun rj ↦ WithLp.toLp 2 (fun k ↦ (rj k).1)
  have hV0_meas : Measurable V0 := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))
  have hcoord0_law := hasLaw_couplingCoord jointLaw' 0
  have hnorm_coup_eq : ∀ x : ℝ,
      P_coup.real {ω | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
        P'.real {rj | x < ‖V0 rj‖} := fun x ↦ by
    have hpre : {ω : CouplingProcessSpace d | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
        (fun ω ↦ ω 0) ⁻¹' {rj | x < ‖V0 rj‖} := by ext ω; simp [V0, couplingRJ_apply]
    rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_lt measurable_const hV0_meas.norm), hcoord0_law.map_eq, measureReal_def]
  have hSpec_coup : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (couplingRJ 0 ω).1) ∂P_coup) /
          P_coup.real {ω | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖}) atTop
          (𝓝 (s ^ (-α) * ∫ θ, f θ ∂axisSpectralMeasure d q' c')) := fun s hs f ↦ by
    refine (hSpec' s hs f).congr fun x ↦ ?_
    have hpre : {ω : CouplingProcessSpace d | s * x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
        (fun ω ↦ ω 0) ⁻¹' {rj | s * x < ‖V0 rj‖} := by ext ω; simp [V0, couplingRJ_apply]
    let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ if z = 0 then 0 else f (unitDir θ₀ z)
    have hg_meas : Measurable g := Measurable.ite (measurableSet_singleton 0) measurable_const
      (f.continuous.measurable.comp (measurable_unitDir θ₀))
    have hf_eq : (fun rj ↦ evalOnUnitDirection f (V0 rj)) = g ∘ V0 := by
      funext rj; by_cases hz : V0 rj = 0
      · simp [hz, g]
      · simp only [Function.comp_apply, g, hz, ↓reduceIte]
        exact evalOnUnitDirection_eq_comp_unitDir θ₀ f hz
    have hf_meas : AEStronglyMeasurable (fun rj ↦ evalOnUnitDirection f (V0 rj))
        (P_coup.map (fun ω ↦ ω 0)) := (hf_eq ▸ hg_meas.comp hV0_meas).aestronglyMeasurable
    change (∫ rj in {rj | s * x < ‖V0 rj‖}, evalOnUnitDirection f (V0 rj) ∂P') /
      P'.real {rj | x < ‖V0 rj‖} = _
    dsimp only [P', P_coup]
    rw [hnorm_coup_eq, hpre, ← hcoord0_law.map_eq,
      setIntegral_map (measurableSet_lt measurable_const hV0_meas.norm) hf_meas
        (measurable_pi_apply 0).aemeasurable, hcoord0_law.map_eq]
    simp only [V0, couplingRJ_apply]; rfl
  have hMRV_coup : IsMultivariateRegularlyVarying P_coup
      (fun ω ↦ WithLp.toLp 2 (couplingRJ 0 ω).1) α :=
    ⟨hα, hMRV'.isRegularlyVarying_norm.congr (Eventually.of_forall fun x ↦ (hnorm_coup_eq x).symm),
      axisSpectralMeasure d q' c', inferInstance, hSpec_coup⟩
  have hden_ev_pos : ∀ᶠ x in atTop,
      0 < P_coup.real {ω | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
      hnorm'.eventually (lt_mem_nhds hc'_pos)] with x hx0 hLx hx_norm
    rw [hnorm_coup_eq]
    exact (div_pos_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos hx0 (-α)) hLx)).mp hx_norm
  have hC_lim : ∀ (S : ℝ → Set ℝ) (I : Set ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
      (w w' : Fin d → ℝ), MeasurableSet I → IsOpen C → (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
      (∀ z : EuclideanSpace ℝ (Fin d), z ∈ C ↔ z i ∈ I) →
      (∀ x : ℝ, 0 < x → {r : ℝ | x⁻¹ * r ∈ I} = S x) →
      (∀ (ω : CouplingProcessSpace d) (t : ℕ), mrvLimitMeasure α (axisSpectralMeasure d q' c')
        {x | WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
          frontier C} = 0) →
      (∀ t : ℕ, (∫ ω, (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x | WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
        ∂couplingProcessMeasure jointLaw') = γ ^ (α * t) * (∑ j : Fin d,
          ((transitionKernel (bellmanTransition (couplingMarginals jointLaw')) ^ t) i).real {j} *
            w' j) / ∑ k : Fin d, c' k) →
      (∀ j, w' j = if Reaches Q i j then w j else 0) →
      Tendsto (fun x ↦ μ.real (S x) / (x ^ (-α) * L x)) atTop
        (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * w j) / (1 - γ ^ α))) := by
    intro S I C w w' hI_meas hC_open hC_bdd hCI hSI hC_fr hint_eval hw'
    have hC_cont : ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α (axisSpectralMeasure d q' c'))
        {x | WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
          frontier C}).toReal ∂P_coup) = 0 := fun t ↦
      integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ by
        change ((mrvLimitMeasure α (axisSpectralMeasure d q' c')) _).toReal = 0
        rw [hC_fr ω t, ENNReal.toReal_zero])
    have ht_prod := (tendsto_bellmanSeries_div_of_continuity hγ0 hγ1
      (iIndepFun_couplingRJ jointLaw') (identDistrib_couplingRJ jointLaw')
      hMRV_coup hSpec_coup hC_open.measurableSet hC_bdd hC_cont).mul
      (hnorm'.congr fun x ↦ by rw [← hnorm_coup_eq x])
    have hlim_eq : (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α (axisSpectralMeasure d q' c')).real
        {x | WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
        ∂P_coup) * (∑ k : Fin d, c' k) =
        (∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * w j) / (1 - γ ^ α) := by
      dsimp only [P_coup, jointLaw']
      rw [tsum_congr hint_eval, couplingMarginals_indepCoupling, tsum_div_const,
        div_mul_cancel₀ _ hc'_pos.ne', tsum_geom_weighted_sum hγ0 hγ1 hα pairLaw' i w']
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [geomMarkovWeight_reachablePairLaw_eq]
      by_cases h : Reaches Q i j
      · simp [hw' j, h]
      · simp [geomMarkovWeight_eq_zero_of_not_reaches γ α pairLaw h]
    rw [hlim_eq] at ht_prod; refine ht_prod.congr' ?_
    filter_upwards [hden_ev_pos, eventually_gt_atTop (0 : ℝ)] with x hden hx0
    have hpre_meas : MeasurableSet {r : ℝ | x⁻¹ * r ∈ I} :=
      hI_meas.preimage (measurable_const_mul x⁻¹)
    have hnum_eq : μ.real (S x) =
        P_coup.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ couplingRJ ω) ∈ C} := by
      rw [← hSI x hx0, hμ_eq_ζ', ProbabilityMeasure.toMeasure_map, measureReal_def,
        Measure.map_apply (measurable_pi_apply i) hpre_meas, hfix'_law,
        Measure.map_apply_of_aemeasurable (aemeasurable_bellmanSeries hγ0 hγ1
          (identDistrib_couplingRJ jointLaw') hα hMRV_coup.isRegularlyVarying_norm)
          (measurable_pi_apply i hpre_meas), measureReal_def]
      congr 2; ext ω; simp [hCI]
    dsimp only [P_coup] at hden ⊢; rw [hnum_eq, div_mul_div_cancel₀ hden.ne']
  have hC_pos_lim :
      Tendsto (fun x ↦ μ.real (Set.Ioi x) / (x ^ (-α) * L x)) atTop
        (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * q j * c j) / (1 - γ ^ α))) := by
    simpa [mul_assoc] using
      hC_lim Set.Ioi (Set.Ioi 1) {z | 1 < z i} (fun j ↦ q j * c j) (fun j ↦ q' j * c' j)
        measurableSet_Ioi
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))
        ⟨1, zero_lt_one, fun z hz ↦ (le_of_lt hz).trans ((le_abs_self (z i)).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i))⟩
        (fun _ ↦ Iff.rfl)
        (fun x hx0 ↦ by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, inv_mul_eq_div, one_lt_div hx0])
        (fun ω t ↦ mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_Ioi_eq_zero
          hq0' hq1' hc0' hc'_pos hγ0 _ t i)
        (fun t ↦ integral_mrvLimitMeasure_axisSpectralMeasure_preimage_Ioi
          jointLaw' hq0' hq1' hc0' hc'_pos hα hγ0 t i)
        (fun j ↦ by by_cases h : Reaches Q i j <;> simp [q', c', h])
  have hC_neg_lim :
      Tendsto (fun x ↦ μ.real (Set.Iio (-x)) / (x ^ (-α) * L x)) atTop
        (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * (1 - q j) * c j) /
          (1 - γ ^ α))) := by
    simpa [mul_assoc] using
      hC_lim (fun x ↦ Set.Iio (-x)) (Set.Iio (-1)) {z | z i < -1}
        (fun j ↦ (1 - q j) * c j) (fun j ↦ (1 - q' j) * c' j) measurableSet_Iio
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i) continuous_const)
        ⟨1, zero_lt_one, fun z hz ↦ by
          have hz' : z.ofLp i < -1 := hz
          have habs : 1 ≤ |z.ofLp i| := by rw [abs_of_neg (lt_trans hz' (by norm_num))]; linarith
          exact habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i)⟩
        (fun _ ↦ Iff.rfl)
        (fun x hx0 ↦ by ext y; simp only [Set.mem_ofPred_eq, Set.mem_Iio,
          inv_mul_eq_div, div_lt_iff₀ hx0, neg_one_mul])
        (fun ω t ↦ mrvLimitMeasure_axisSpectralMeasure_preimage_frontier_Iio_eq_zero
          hq0' hq1' hc0' hc'_pos hγ0 _ t i)
        (fun t ↦ integral_mrvLimitMeasure_axisSpectralMeasure_preimage_Iio
          jointLaw' hq0' hq1' hc0' hc'_pos hα hγ0 t i)
        (fun j ↦ by by_cases h : Reaches Q i j <;> simp [q', c', h])
  refine ⟨hC_pos_lim, hC_neg_lim, ?_⟩
  let W_pos : ℝ := ∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * q j * c j
  let W_neg : ℝ := ∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * (1 - q j) * c j
  let W : ℝ := ∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * c j
  have hW_term_nonneg : ∀ (u : Fin d → ℝ), (∀ j, Reaches Q i j → 0 ≤ u j) →
      ∀ j : Fin d, 0 ≤ geomMarkovWeight γ α pairLaw i j * u j := fun u hu j ↦ by
    by_cases h : Reaches Q i j
    · exact mul_nonneg (geomMarkovWeight_nonneg hγ0 hγ1 hα pairLaw i j) (hu j h)
    · simp [geomMarkovWeight_eq_zero_of_not_reaches γ α pairLaw h]
  have hW_pos_nonneg : 0 ≤ W_pos := by
    simpa [W_pos, mul_assoc] using Finset.sum_nonneg fun j _ ↦
      hW_term_nonneg (fun j ↦ q j * c j) (fun j h ↦ mul_nonneg (hreach j h).1 (hreach j h).2.2.1) j
  have hW_neg_nonneg : 0 ≤ W_neg := by
    simpa [W_neg, mul_assoc] using Finset.sum_nonneg fun j _ ↦
      hW_term_nonneg (fun j ↦ (1 - q j) * c j)
        (fun j h ↦ mul_nonneg (sub_nonneg.mpr (hreach j h).2.1) (hreach j h).2.2.1) j
  have hW_sum : W_pos + W_neg = W := by
    simpa [W_pos, W_neg, W, ← Finset.sum_add_distrib] using Finset.sum_congr rfl fun j _ ↦ by ring
  have hW_pos : 0 < W := lt_of_lt_of_le
    (mul_pos (geomMarkovWeight_pos_of_reaches hγ0 hγ1 hα pairLaw hj₀_reach) hj₀_pos)
    (Finset.single_le_sum (f := fun j ↦ geomMarkovWeight γ α pairLaw i j * c j)
      (fun j _ ↦ hW_term_nonneg c (fun j h ↦ (hreach j h).2.2.1) j) (Finset.mem_univ j₀))
  have h1m_pos : 0 < 1 - γ ^ α := sub_pos.mpr (Real.rpow_lt_one hγ0.le hγ1 hα)
  let C_G : ℝ := W / (1 - γ ^ α)
  let L_G : ℝ → ℝ := fun x ↦ C_G * L x
  let q_G : ℝ := W_pos / W
  have h1mqG : 1 - q_G = W_neg / W := by
    dsimp only [q_G]; rw [one_sub_div hW_pos.ne', ← hW_sum]; ring
  have hdiv_step : ∀ (S : ℝ → Set ℝ) (W_side q_side : ℝ),
      Tendsto (fun x ↦ μ.real (S x) / (x ^ (-α) * L x)) atTop (𝓝 (W_side / (1 - γ ^ α))) →
      W_side / W = q_side →
      Tendsto (fun x ↦ μ.real (S x) / (x ^ (-α) * L_G x)) atTop (𝓝 q_side) := by
    intro S W_side q_side hlim hq_eq
    have hd := hlim.div_const C_G
    have hlim_eq : (W_side / (1 - γ ^ α)) / C_G = q_side := by
      rw [← hq_eq]; dsimp only [C_G]; field_simp [h1m_pos.ne', hW_pos.ne']
    rw [hlim_eq] at hd; refine hd.congr fun x ↦ ?_; dsimp only [L_G]; ring
  exact ⟨hα, L_G, (Asymptotics.isSlowlyVarying_const (div_pos hW_pos h1m_pos)).mul hL,
    q_G, div_nonneg hW_pos_nonneg hW_pos.le, (div_le_one hW_pos).mpr (by linarith),
    hdiv_step Set.Ioi W_pos q_G hC_pos_lim rfl,
    hdiv_step (fun x ↦ Set.Iio (-x)) W_neg (1 - q_G) hC_neg_lim h1mqG.symm⟩

/-- **Theorem 4 (`\label{thm:regulary_varying_tails}`, fixed-point form)**: if `0 < γ < 1`,
`bellmanOp γ pairLaw η = η`, and every state `j` reachable from `i` has regularly varying reward
tails with index `α > 0`, slowly varying function `L`, and parameters `q j ∈ [0, 1]`, `c j ≥ 0`
(with `c j > 0` for at least one reachable `j`), then `η i` satisfies the exact tail asymptotics
with geometric occupation weights `geomMarkovWeight γ α pairLaw i j` and is univariate regularly
varying with index `α`. -/
theorem bellmanOp_fixedPoint_tail_asymptotics_of_reaches {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) (i : Fin d)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (q c : Fin d → ℝ)
    (hreach : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      0 ≤ q j ∧ q j ≤ 1 ∧ 0 ≤ c j ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | x < p.1} /
          (x ^ (-α) * L x)) atTop (𝓝 (q j * c j)) ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | p.1 < -x} /
          (x ^ (-α) * L x)) atTop (𝓝 ((1 - q j) * c j)))
    (hex_pos : ∃ j : Fin d, Reaches (bellmanTransition pairLaw) i j ∧ 0 < c j) :
    Tendsto (fun x ↦ (η i : Measure ℝ).real (Set.Ioi x) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * q j * c j) / (1 - γ ^ α))) ∧
    Tendsto (fun x ↦ (η i : Measure ℝ).real (Set.Iio (-x)) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * (1 - q j) * c j) / (1 - γ ^ α))) ∧
    IsUnivariateRegularlyVarying (η i : Measure ℝ) id α := by
  rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ0 hγ1 pairLaw hfix i).1]
  exact bellmanSeriesRV_tail_asymptotics_of_reaches hγ0 hγ1 pairLaw i hα hL q c hreach hex_pos

/-- Geometric-time state occupation weight $w_{s_0, s'}$ for an MDP `ρ` under stationary policy
`π`. -/
@[expose] noncomputable def stateGeomMarkovWeight {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : MDP S A) (π : Policy S A) (γ α : ℝ) (s₀ s' : S) : ℝ :=
  geomMarkovWeight γ α (stateReturnPairLaw ρ π) (Fintype.equivFin S s₀) (Fintype.equivFin S s')

/-- Definitional unfolding of `stateGeomMarkovWeight`. -/
theorem stateGeomMarkovWeight_def {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : MDP S A) (π : Policy S A) (γ α : ℝ) (s₀ s' : S) :
    stateGeomMarkovWeight ρ π γ α s₀ s' = geomMarkovWeight γ α (stateReturnPairLaw ρ π)
      (Fintype.equivFin S s₀) (Fintype.equivFin S s') := rfl

private lemma stateReturnPairLaw_real_fst_mem {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (ρ : MDP S A) (π : Policy S A) (s : S)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (stateReturnPairLaw ρ π (Fintype.equivFin S s) :
        Measure (ℝ × Fin (Fintype.card S))).real {p | p.1 ∈ B} =
      ∑ a : A, (π s {a} : ℝ) * (ρ s a : Measure (S × ℝ)).real {p | p.2 ∈ B} := by
  let e := Fintype.equivFin S
  have hunion : {p : ℝ × Fin (Fintype.card S) | p.1 ∈ B} =
      ⋃ j ∈ (Finset.univ : Finset (Fin (Fintype.card S))), B ×ˢ {j} := by ext ⟨r, j⟩; simp
  have hdisj : Pairwise (Disjoint on fun j : Fin (Fintype.card S) ↦ B ×ˢ ({j} : Set _)) :=
    fun j k hjk ↦ Set.disjoint_prod.mpr (Or.inr (Set.disjoint_singleton.mpr hjk))
  rw [measureReal_def, hunion, measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
      (fun j _ ↦ hB.prod (measurableSet_singleton j)),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [fun j ↦ stateReturnPairLaw_apply ρ π ((Fintype.equivFin S) s) j hB,
    Equiv.symm_apply_apply,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hunion_s : (⋃ j ∈ (Finset.univ : Finset (Fin (Fintype.card S))),
      ({e.symm j} : Set S) ×ˢ B) = {p : S × ℝ | p.2 ∈ B} := by
    ext ⟨s', r⟩; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, _, hr⟩ ↦ hr, fun hr ↦ ⟨e s', (e.symm_apply_apply s').symm, hr⟩⟩
  have hdisj_s : Pairwise (Disjoint on fun j : Fin (Fintype.card S) ↦
      ({e.symm j} : Set S) ×ˢ B) := fun j k hjk ↦
    Set.disjoint_prod.mpr (Or.inl (Set.disjoint_singleton.mpr (fun h ↦ hjk (e.symm.injective h))))
  rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj_s hjk)
      (fun j _ ↦ (measurableSet_singleton _).prod hB), hunion_s, measureReal_def]
  simp [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- **Remark 6 (`\label{rem:distributional-policy-evaluation}`)**: for a fixed point `η` of the
state distributional Bellman operator `stateBellmanOp ρ π γ` of a finite MDP `(ρ, π)`, if every
state `s'` reachable from `s₀` has regularly varying policy-averaged immediate reward tails with
index `α > 0`, slowly varying function `L`, and parameters `q s' ∈ [0, 1]`, `c s' ≥ 0` (with
`c s' > 0` for at least one reachable `s'`), then `η s₀` has exact regular variation tail
parameters with geometric occupation weights `stateGeomMarkovWeight ρ π γ α s₀ s'`. -/
theorem stateBellmanOp_fixedPoint_tail_asymptotics {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A]
    (ρ : MDP S A) (π : Policy S A) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {η : S → ProbabilityMeasure ℝ} (hfix : stateBellmanOp ρ π γ η = η) (s₀ : S)
    {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (q c : S → ℝ)
    (hreach : ∀ s' : S,
      Reaches (bellmanTransition (stateReturnPairLaw ρ π))
        (Fintype.equivFin S s₀) (Fintype.equivFin S s') →
      0 ≤ q s' ∧ q s' ≤ 1 ∧ 0 ≤ c s' ∧
        Tendsto (fun x ↦
          (∑ a : A, (π s' {a} : ℝ) * (ρ s' a : Measure (S × ℝ)).real {p | x < p.2}) /
            (x ^ (-α) * L x)) atTop (𝓝 (q s' * c s')) ∧
        Tendsto (fun x ↦
          (∑ a : A, (π s' {a} : ℝ) * (ρ s' a : Measure (S × ℝ)).real {p | p.2 < -x}) /
            (x ^ (-α) * L x)) atTop (𝓝 ((1 - q s') * c s')))
    (hex_pos : ∃ s' : S,
      Reaches (bellmanTransition (stateReturnPairLaw ρ π))
        (Fintype.equivFin S s₀) (Fintype.equivFin S s') ∧ 0 < c s') :
    Tendsto (fun x ↦ (η s₀ : Measure ℝ).real (Set.Ioi x) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ s' : S, stateGeomMarkovWeight ρ π γ α s₀ s' * q s' * c s') / (1 - γ ^ α))) ∧
    Tendsto (fun x ↦ (η s₀ : Measure ℝ).real (Set.Iio (-x)) / (x ^ (-α) * L x)) atTop
      (𝓝 ((∑ s' : S, stateGeomMarkovWeight ρ π γ α s₀ s' * (1 - q s') * c s') / (1 - γ ^ α))) ∧
    IsUnivariateRegularlyVarying (η s₀ : Measure ℝ) id α := by
  let e := Fintype.equivFin S
  have : NeZero (Fintype.card S) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨s₀⟩)⟩
  have hfix' : bellmanOp γ (stateReturnPairLaw ρ π) (η ∘ e.symm) = η ∘ e.symm :=
    (stateBellmanOp_fixedPoint_iff_stateReturnPairLaw ρ π γ η).mp hfix
  have hreach' : ∀ j : Fin (Fintype.card S),
      Reaches (bellmanTransition (stateReturnPairLaw ρ π)) (e s₀) j →
      0 ≤ (q ∘ e.symm) j ∧ (q ∘ e.symm) j ≤ 1 ∧ 0 ≤ (c ∘ e.symm) j ∧
        Tendsto (fun x ↦
          (stateReturnPairLaw ρ π j : Measure (ℝ × Fin (Fintype.card S))).real {p | x < p.1} /
            (x ^ (-α) * L x)) atTop (𝓝 ((q ∘ e.symm) j * (c ∘ e.symm) j)) ∧
        Tendsto (fun x ↦
          (stateReturnPairLaw ρ π j : Measure (ℝ × Fin (Fintype.card S))).real {p | p.1 < -x} /
            (x ^ (-α) * L x)) atTop (𝓝 ((1 - (q ∘ e.symm) j) * (c ∘ e.symm) j)) := by
    intro j hj
    have hj' : Reaches (bellmanTransition (stateReturnPairLaw ρ π)) (e s₀) (e (e.symm j)) := by
      dsimp only [e]; rwa [Equiv.apply_symm_apply]
    obtain ⟨hq0, hq1, hc0, hp, hn⟩ := hreach (e.symm j) hj'
    refine ⟨hq0, hq1, hc0, ?_, ?_⟩
    · refine hp.congr fun x ↦ congrArg (· / (x ^ (-α) * L x)) ?_
      have hrew := stateReturnPairLaw_real_fst_mem ρ π (e.symm j) (measurableSet_Ioi (a := x))
      dsimp only [e] at hrew; rw [Equiv.apply_symm_apply] at hrew; exact hrew.symm
    · refine hn.congr fun x ↦ congrArg (· / (x ^ (-α) * L x)) ?_
      have hrew := stateReturnPairLaw_real_fst_mem ρ π (e.symm j) (measurableSet_Iio (a := -x))
      dsimp only [e] at hrew; rw [Equiv.apply_symm_apply] at hrew; exact hrew.symm
  obtain ⟨s₁, hs₁_reach, hs₁_pos⟩ := hex_pos
  obtain ⟨h1, h2, h3⟩ := bellmanOp_fixedPoint_tail_asymptotics_of_reaches hγ0 hγ1
    (stateReturnPairLaw ρ π) hfix' (e s₀) hα hL (q ∘ e.symm) (c ∘ e.symm) hreach'
    ⟨e s₁, hs₁_reach, by simp [e, hs₁_pos]⟩
  have heta_eq : (η ∘ e.symm) (e s₀) = η s₀ := by simp [e]
  rw [heta_eq] at h1 h2 h3
  have hsum_eq : ∀ w : S → ℝ, (∑ j : Fin (Fintype.card S),
      geomMarkovWeight γ α (stateReturnPairLaw ρ π) (e s₀) j * (w ∘ e.symm) j * (c ∘ e.symm) j) =
      ∑ s' : S, stateGeomMarkovWeight ρ π γ α s₀ s' * w s' * c s' := fun w ↦ by
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun s' _ ↦ by simp [stateGeomMarkovWeight_def, e]
  have hsum1 : (∑ j : Fin (Fintype.card S), geomMarkovWeight γ α (stateReturnPairLaw ρ π)
      (e s₀) j * (1 - (q ∘ e.symm) j) * (c ∘ e.symm) j) =
      ∑ s' : S, stateGeomMarkovWeight ρ π γ α s₀ s' * (1 - q s') * c s' :=
    hsum_eq (fun s' ↦ 1 - q s')
  rw [hsum_eq q] at h1; rw [hsum1] at h2; exact ⟨h1, h2, h3⟩

end BellmanRegularVariation

/-! ### 5. Pareto-Like Tails and Unreachable Subset Witness -/

section ParetoLikeExample

/-- **Example 3 (`\label{ex:regvar}`)**: if a subset `J : Finset (Fin d)` contains at least one
state reachable from `i`, every reachable `j ∈ J` has Pareto-like reward `IsParetoLike _ Prod.fst
α (c j) (q j)`, and every reachable `j ∉ J` has lighter tail
`(pairLaw j).real {p | x < |p.1|} / x ^ (-α) → 0`, then the fixed-point component `η i` is
Pareto-like with index `α` and explicit scale `cG` and tail balance `qG`. -/
theorem isParetoLike_bellmanOp_fixedPoint {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) (i : Fin d)
    (α : ℝ) (J : Finset (Fin d))
    (hJ_ne : ∃ j ∈ J, Reaches (bellmanTransition pairLaw) i j)
    (q c : Fin d → ℝ)
    (hJ : ∀ j ∈ J, Reaches (bellmanTransition pairLaw) i j →
      IsParetoLike (pairLaw j : Measure (ℝ × Fin d)) Prod.fst α (c j) (q j))
    (hnotJ : ∀ j ∉ J, Reaches (bellmanTransition pairLaw) i j →
      Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | x < |p.1|} / x ^ (-α))
        atTop (𝓝 0)) :
    let cG : ℝ := (∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * c j) / (1 - γ ^ α)
    let qG : ℝ := (∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * q j * c j) /
      (∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * c j)
    IsParetoLike (η i : Measure ℝ) id α cG qG := by
  intro cG qG
  obtain ⟨j₀, hj₀J, hj₀_reach⟩ := hJ_ne
  obtain ⟨hα, hcj₀, _, _, _, _⟩ := hJ j₀ hj₀J hj₀_reach
  let L : ℝ → ℝ := fun _ ↦ 1
  have hL : Asymptotics.IsSlowlyVarying L := Asymptotics.isSlowlyVarying_const zero_lt_one
  let q' : Fin d → ℝ := fun j ↦ if j ∈ J then q j else 0
  let c' : Fin d → ℝ := fun j ↦ if j ∈ J then c j else 0
  have hreach' : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      0 ≤ q' j ∧ q' j ≤ 1 ∧ 0 ≤ c' j ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | x < p.1} /
          (x ^ (-α) * L x)) atTop (𝓝 (q' j * c' j)) ∧
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | p.1 < -x} /
          (x ^ (-α) * L x)) atTop (𝓝 ((1 - q' j) * c' j)) := by
    intro j hj
    by_cases hjJ : j ∈ J
    · obtain ⟨_, hcj, hqj0, hqj1, hpos_j, hneg_j⟩ := hJ j hjJ hj
      refine ⟨by simp [q', hjJ, hqj0], by simp [q', hjJ, hqj1], by simp [c', hjJ, hcj.le], ?_, ?_⟩
      · have hm := hpos_j.mul_const (c j)
        simp_rw [div_mul_eq_mul_div, mul_comm _ (c j), mul_div_mul_left _ _ hcj.ne'] at hm
        rw [show c j * q j = q' j * c' j by simp [q', c', hjJ, mul_comm]] at hm
        exact hm.congr fun x ↦ by dsimp only [L]; ring
      · have hm := hneg_j.mul_const (c j)
        simp_rw [div_mul_eq_mul_div, mul_comm _ (c j), mul_div_mul_left _ _ hcj.ne'] at hm
        rw [show c j * (1 - q j) = (1 - q' j) * c' j by simp [q', c', hjJ, mul_comm]] at hm
        exact hm.congr fun x ↦ by dsimp only [L]; ring
    · have hlight : ∀ (S : ℝ → Set ℝ), (∀ x (p : ℝ × Fin d), p.1 ∈ S x → x < |p.1|) →
          Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin d)).real {p | p.1 ∈ S x} /
            (x ^ (-α) * L x)) atTop (𝓝 0) := fun S hsub ↦ by
        simp only [L, mul_one]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnotJ j hjJ hj)
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦
            div_nonneg measureReal_nonneg (Real.rpow_pos_of_pos hx0 (-α)).le)
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ div_le_div_of_nonneg_right
            (measureReal_mono (fun p hp ↦ hsub x p hp) (measure_ne_top _ _))
            (Real.rpow_pos_of_pos hx0 (-α)).le)
      refine ⟨by simp [q', hjJ], by simp [q', hjJ], by simp [c', hjJ], ?_, ?_⟩
      · simp only [q', c', hjJ, ↓reduceIte, mul_zero]
        exact hlight Set.Ioi fun _ p hp ↦ lt_of_lt_of_le hp (le_abs_self p.1)
      · simp only [q', c', hjJ, ↓reduceIte, sub_zero, mul_zero]
        exact hlight (fun x ↦ Set.Iio (-x)) fun x p hp ↦ by
          have hp' : p.1 < -x := hp; exact lt_of_lt_of_le (by linarith) (neg_le_abs p.1)
  obtain ⟨h_pos_lim, h_neg_lim, _⟩ :=
    bellmanOp_fixedPoint_tail_asymptotics_of_reaches hγ0 hγ1 pairLaw hfix i hα hL q' c' hreach'
      ⟨j₀, hj₀_reach, by simp [c', hj₀J, hcj₀]⟩
  let W_J : ℝ := ∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * c j
  let W_pos : ℝ := ∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * q j * c j
  let W_neg : ℝ := ∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * (1 - q j) * c j
  have hWJ_term : ∀ (u : Fin d → ℝ),
      (∀ j ∈ J, Reaches (bellmanTransition pairLaw) i j → 0 ≤ u j) →
      ∀ j ∈ J, 0 ≤ geomMarkovWeight γ α pairLaw i j * u j := fun u hu j hjJ ↦ by
    by_cases hr : Reaches (bellmanTransition pairLaw) i j
    · exact mul_nonneg (geomMarkovWeight_nonneg hγ0 hγ1 hα pairLaw i j) (hu j hjJ hr)
    · simp [geomMarkovWeight_eq_zero_of_not_reaches γ α pairLaw hr]
  have hWJ_pos : 0 < W_J := lt_of_lt_of_le
    (mul_pos (geomMarkovWeight_pos_of_reaches hγ0 hγ1 hα pairLaw hj₀_reach) hcj₀)
    (Finset.single_le_sum (f := fun j ↦ geomMarkovWeight γ α pairLaw i j * c j)
      (hWJ_term c fun j hjJ hr ↦ (hJ j hjJ hr).2.1.le) hj₀J)
  have hWpos_nonneg : 0 ≤ W_pos := by
    simpa [W_pos, mul_assoc] using Finset.sum_nonneg (hWJ_term (fun j ↦ q j * c j)
      fun j hjJ hr ↦ mul_nonneg (hJ j hjJ hr).2.2.1 (hJ j hjJ hr).2.1.le)
  have hWneg_nonneg : 0 ≤ W_neg := by
    simpa [W_neg, mul_assoc] using Finset.sum_nonneg (hWJ_term (fun j ↦ (1 - q j) * c j)
      fun j hjJ hr ↦ mul_nonneg (sub_nonneg.mpr (hJ j hjJ hr).2.2.2.1) (hJ j hjJ hr).2.1.le)
  have hW_add : W_pos + W_neg = W_J := by
    simpa [W_pos, W_neg, W_J, ← Finset.sum_add_distrib] using
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_sub_eq : ∀ (u u' : Fin d → ℝ), (∀ j ∈ J, u' j = u j) → (∀ j ∉ J, u' j = 0) →
      (∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * u' j) =
        ∑ j ∈ J, geomMarkovWeight γ α pairLaw i j * u j := fun u u' hmem hnot ↦
    (Finset.sum_subset (Finset.subset_univ J) fun j _ hjJ ↦ by rw [hnot j hjJ, mul_zero]).symm.trans
      (Finset.sum_congr rfl fun j hjJ ↦ by rw [hmem j hjJ])
  have h1m_pos : 0 < 1 - γ ^ α := sub_pos.mpr (Real.rpow_lt_one hγ0.le hγ1 hα)
  have h1mqG : 1 - qG = W_neg / W_J := by
    dsimp only [qG, W_pos, W_neg, W_J] at *; rw [one_sub_div hWJ_pos.ne', ← hW_add]; ring
  have hdiv_step : ∀ (S : ℝ → Set ℝ) (W_side q_side : ℝ),
      Tendsto (fun x ↦ (η i : Measure ℝ).real (S x) / (x ^ (-α) * L x)) atTop
        (𝓝 (W_side / (1 - γ ^ α))) → W_side / W_J = q_side →
      Tendsto (fun x ↦ (η i : Measure ℝ).real (S x) / (cG * x ^ (-α))) atTop (𝓝 q_side) := by
    intro S W_side q_side hlim hq_eq
    have hd := hlim.div_const cG
    have hlim_eq : (W_side / (1 - γ ^ α)) / cG = q_side := by
      rw [← hq_eq]; dsimp only [cG, W_J]; field_simp [h1m_pos.ne', hWJ_pos.ne']
    rw [hlim_eq] at hd; refine hd.congr fun x ↦ ?_; dsimp only [L]; ring
  rw [show (∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * q' j * c' j) = W_pos by
    simpa [W_pos, mul_assoc] using hsum_sub_eq (fun j ↦ q j * c j) (fun j ↦ q' j * c' j)
      (fun j hjJ ↦ by simp [q', c', hjJ]) (fun j hjJ ↦ by simp [q', c', hjJ])] at h_pos_lim
  rw [show (∑ j : Fin d, geomMarkovWeight γ α pairLaw i j * (1 - q' j) * c' j) = W_neg by
    simpa [W_neg, mul_assoc] using hsum_sub_eq (fun j ↦ (1 - q j) * c j) (fun j ↦ (1 - q' j) * c' j)
      (fun j hjJ ↦ by simp [q', c', hjJ]) (fun j hjJ ↦ by simp [q', c', hjJ])] at h_neg_lim
  exact ⟨hα, div_pos hWJ_pos h1m_pos, div_nonneg hWpos_nonneg hWJ_pos.le,
    (div_le_one hWJ_pos).mpr (by linarith), hdiv_step Set.Ioi W_pos qG h_pos_lim rfl,
    hdiv_step (fun x ↦ Set.Iio (-x)) W_neg (1 - qG) h_neg_lim h1mqG.symm⟩

/-- Explicit 2-state witness showing that `∃ j ∈ J, Reaches (bellmanTransition pairLaw) i j` in
Example 3 (`isParetoLike_bellmanOp_fixedPoint`) is necessary: with `γ = 1 / 2`, state `0` absorbing
with zero reward (`R_0 = 0`, `J_0 = 0`), state `1` having `R_1 ~ Pareto(1, 2)` and `J_1 = 0`, and
`J = {1}`, every `j ∈ J` is Pareto-like and every `j ∉ J` has `o(x⁻²)` tail, yet the fixed point
at `i = 0` is `Dirac 0` and fails to be Pareto-like for every `cG, qG : ℝ`. -/
theorem not_isParetoLike_of_unreachable_subset :
    ∃ (pairLaw : Fin 2 → ProbabilityMeasure (ℝ × Fin 2))
      (η : Fin 2 → ProbabilityMeasure ℝ),
      bellmanOp (1 / 2) pairLaw η = η ∧
      let J : Finset (Fin 2) := {1}
      (∀ j ∈ J, IsParetoLike (pairLaw j : Measure (ℝ × Fin 2)) Prod.fst 2 1 1) ∧
      (∀ j ∉ J,
        Tendsto (fun x ↦ (pairLaw j : Measure (ℝ × Fin 2)).real {p | x < |p.1|} / x ^ (-2 : ℝ))
          atTop (𝓝 0)) ∧
      (∀ cG qG : ℝ, ¬ IsParetoLike (η 0 : Measure ℝ) id 2 cG qG) := by
  have hpareto_prob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  let step1 : ℝ → ℝ × Fin 2 := fun r ↦ (r, (0 : Fin 2))
  have hstep1_meas : Measurable step1 := measurable_id.prodMk measurable_const
  let pairLaw : Fin 2 → ProbabilityMeasure (ℝ × Fin 2) :=
    ![⟨Measure.dirac (0, (0 : Fin 2)), inferInstance⟩,
      ⟨(paretoMeasure 1 2).map step1,
        (Measure.isProbabilityMeasure_map_iff hstep1_meas.aemeasurable).mpr hpareto_prob⟩]
  let η : Fin 2 → ProbabilityMeasure ℝ :=
    ![⟨Measure.dirac 0, inferInstance⟩, ⟨paretoMeasure 1 2, hpareto_prob⟩]
  refine ⟨pairLaw, η, ?_, ?_, ?_, ?_⟩
  · ext1 i; apply ProbabilityMeasure.toMeasure_injective
    have hmeas_aff (B : Set ℝ) (hB : MeasurableSet B) :
        Measurable (fun p : ℝ × Fin 2 ↦
          (affinePushforward p.1 (1 / 2 : ℝ) (η p.2) : Measure ℝ) B) :=
      ((Measure.measurable_coe hB).comp
        (measurable_prod_toMeasure_affinePushforward (1 / 2 : ℝ) η)).comp measurable_swap
    fin_cases i
    · ext B hB; rw [bellmanOp_apply_eq_lintegral_pairLaw (1 / 2) pairLaw η _ hB]
      change ∫⁻ p : ℝ × Fin 2, (affinePushforward p.1 (1 / 2 : ℝ) (η p.2) : Measure ℝ) B
        ∂Measure.dirac (0, (0 : Fin 2)) = Measure.dirac (0 : ℝ) B
      rw [lintegral_dirac' _ (hmeas_aff B hB), affinePushforward_toMeasure_apply]
      · change Measure.dirac (0 : ℝ) ((fun x : ℝ ↦ 0 + (1 / 2 : ℝ) * x) ⁻¹' B) =
          Measure.dirac (0 : ℝ) B
        rw [Measure.dirac_apply, Measure.dirac_apply]; by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0]
      · exact hB
    · ext B hB; rw [bellmanOp_apply_eq_lintegral_pairLaw (1 / 2) pairLaw η _ hB]
      change ∫⁻ p : ℝ × Fin 2, (affinePushforward p.1 (1 / 2 : ℝ) (η p.2) : Measure ℝ) B
        ∂((paretoMeasure 1 2).map step1) = paretoMeasure 1 2 B
      rw [lintegral_map (hmeas_aff B hB) hstep1_meas]
      have h_eq : ∀ r : ℝ,
          (affinePushforward (step1 r).1 (1 / 2 : ℝ) (η (step1 r).2) : Measure ℝ) B =
            B.indicator 1 r := fun r ↦ by
        rw [affinePushforward_toMeasure_apply]
        · change Measure.dirac (0 : ℝ) ((fun x : ℝ ↦ r + (1 / 2 : ℝ) * x) ⁻¹' B) =
            B.indicator 1 r
          rw [Measure.dirac_apply]; by_cases hrB : r ∈ B <;> simp [hrB]
        · exact hB
      simp_rw [h_eq]; exact lintegral_indicator_one hB
  · intro j hj; rw [Finset.mem_singleton] at hj; subst hj
    have hpareto_tail : ∀ y : ℝ, 1 ≤ y → (paretoMeasure 1 2).real (Set.Ioi y) = y ^ (-2 : ℝ) := by
      intro y hy
      have heq : ∫⁻ z in Set.Ioi y, paretoPDF 1 2 z =
          ∫⁻ z in Set.Ioi y, ENNReal.ofReal ((2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) * z ^ (-(2 + 1 : ℝ))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ paretoPDF_of_le (hy.trans hz.out.le)
      rw [paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Ioi, heq,
        ← integral_eq_lintegral_of_nonneg_ae]
      · simp only [Real.one_rpow, mul_one]
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hy),
          show -(2 + 1 : ℝ) + 1 = -2 by norm_num]; ring_nf
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with z hz using by have := hy.trans hz.out.le; positivity
      · fun_prop
    have hae_ge1 : ∀ᵐ r ∂paretoMeasure 1 2, 1 ≤ r := by
      rw [ae_iff, show {r : ℝ | ¬ (1 : ℝ) ≤ r} = Set.Iio 1 from by ext r; simp [not_le],
        paretoMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_paretoPDF_of_le le_rfl
    refine ⟨zero_lt_two, zero_lt_one, zero_le_one, le_rfl, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      have hset : (pairLaw 1 : Measure (ℝ × Fin 2)).real {p | x < p.1} =
          (paretoMeasure 1 2).real (Set.Ioi x) := by
        change ((paretoMeasure 1 2).map step1).real {p | x < p.1} = _
        rw [measureReal_def, Measure.map_apply hstep1_meas
          (measurableSet_lt measurable_const measurable_fst), measureReal_def]; rfl
      dsimp only; rw [hset, hpareto_tail x hx, one_mul,
        div_self (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _).ne']
    · rw [sub_self]
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      have hnull : (pairLaw 1 : Measure (ℝ × Fin 2)) {p | p.1 < -x} = 0 := by
        change ((paretoMeasure 1 2).map step1) {p | p.1 < -x} = 0
        rw [Measure.map_apply hstep1_meas (measurableSet_lt measurable_fst measurable_const)]
        refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp hae_ge1)
        simp only [Set.mem_preimage, step1, Set.mem_ofPred_eq, not_le] at hr ⊢; linarith
      dsimp only; rw [measureReal_def, hnull, ENNReal.toReal_zero, zero_div]
  · intro j hj; fin_cases j
    · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      have h0 : (pairLaw 0 : Measure (ℝ × Fin 2)) {p | x < |p.1|} = 0 := by
        change (Measure.dirac (0, (0 : Fin 2))) {p | x < |p.1|} = 0
        rw [Measure.dirac_apply, Set.indicator_of_notMem
          (by simp only [Set.mem_ofPred_eq, abs_zero, not_lt]; exact hx.le)]
      dsimp only [Fin.zero_eta, Fin.isValue]; rw [measureReal_def, h0]; simp
    · simp at hj
  · intro cG qG ⟨_, hcG, _, _, hpos_lim, hneg_lim⟩
    have hdirac_zero : ∀ (S : ℝ → Set ℝ), (∀ᶠ x in atTop, (0 : ℝ) ∉ S x) →
        Tendsto (fun x : ℝ ↦ (η 0 : Measure ℝ).real (S x) / (cG * x ^ (-2 : ℝ))) atTop (𝓝 0) :=
      fun S hS ↦ tendsto_const_nhds.congr' (hS.mono fun x hx ↦ by
        change (0 : ℝ) = (Measure.dirac (0 : ℝ)).real (S x) / (cG * x ^ (-2 : ℝ))
        rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem hx]; simp)
    linarith [tendsto_nhds_unique hpos_lim (hdirac_zero _
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ not_lt.mpr hx.le)),
      tendsto_nhds_unique hneg_lim (hdirac_zero _ ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ by
        simp only [Set.mem_ofPred_eq, id_eq, not_lt]; linarith))]

end ParetoLikeExample

end Papers.arxiv_2202_00081
