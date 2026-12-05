module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01828.ConnectednessHit

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.HasLaw

/-!
# Sharp Connectedness Phase Transition for Erdős–Rényi Graphs (Section 3)

This module completes the formalization of Section 3 of Nicolas Curien's *Erdős–Rényi Poissonized*
(`arXiv:2211.01828`, lines 287–302), building on the hitting-time CLT `eq:tau-1n` from
`ConnectednessHit`:

1. **Exact Markov stopping identity**: `prob_corePlusRootGraph_connected_eq_integral` proves
   $\mathbb{P}(\rho \cup G(N, p)\text{ connected}) = \mathbb{E}[\exp(-\alpha (1 - p)^{\tau_{-1}})]$.
2. **Poissonized connectedness limit**: `tendsto_prob_corePlusRootGraph_connected_general` and
   `tendsto_prob_corePlusRootGraph_connected` prove convergence to $\exp(-\exp(-c))$ for all
   $\alpha_n$ with $|\alpha_n - n| \le 2 n^{7/12}$, and in particular for $\alpha_n = n$.
3. **Finite-$n$ quasi-monotonicity and depoissonization sandwich**: `erConnectedProb`,
   `erConnectedProb_succ_ge`, `erConnectedProb_succ_ge_exp`, `erConnectedProb_add_ge_exp`,
   `prob_corePlusRootGraph_connected_eq_tsum`, `αMinus`, `αPlus`, and the headline Section 3
   Proposition `prop_erdos_renyi_connectedness`:
   $\mathbb{P}(G(n, (\log n + c)/n)\text{ connected}) \to \exp(-\exp(-c))$.

## Source correspondence

`PoissonER.tex` (lines 287–302):
- Exact stopping expectation and Poissonized limit (lines 294–297):
  `prob_corePlusRootGraph_connected_eq_integral`,
  `tendsto_prob_corePlusRootGraph_connected_general`, `tendsto_prob_corePlusRootGraph_connected`.
- Quasi-monotonicity, two-sided sandwich, and Section 3 Proposition (lines 289–291, 299–301):
  `erConnectedProb`, `erConnectedProb_succ_ge`, `erConnectedProb_succ_ge_exp`,
  `erConnectedProb_add_ge_exp`, `prob_corePlusRootGraph_connected_eq_tsum`, `αMinus`, `αPlus`,
  `prop_erdos_renyi_connectedness`.
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open MeasureTheory ProbabilityTheory SimpleGraph Filter Set
open scoped ENNReal NNReal Finset Topology

/-! ### 1. Exact Markov Stopping Identity for `ρ ∪ G(N, p)` -/

private def prefixWalk (k : ℕ) (d : Fin k → ℕ) (j : ℕ) : ℤ :=
  ∑ i : Fin k with i.1 < j, ((d i : ℤ) - 1)

private lemma prefixWalk_eq_lukasiewiczWalk (g : PoissonERGraph) {k j : ℕ} (hjk : j ≤ k) :
    prefixWalk k (fun i : Fin k ↦ stepDiscovery (i.1 + 1) g) j = lukasiewiczWalk g j := by
  unfold prefixWalk
  rw [lukasiewiczWalk_def]
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hjk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private def hitAtSet (k : ℕ) : Set (Fin k → ℕ) :=
  {d | prefixWalk k d k = -1 ∧ ∀ j < k, prefixWalk k d j ≠ -1}

private lemma hitNegOne_eq_iff_mem_hitAtSet (g : PoissonERGraph) (k : ℕ) :
    hitNegOne g = k ↔ (fun i : Fin k ↦ stepDiscovery (i.1 + 1) g) ∈ hitAtSet k := by
  have hex : ∃ i ≥ 0, lukasiewiczWalk g i = -1 := exists_lukasiewiczWalk_eq g (by norm_num)
  simp only [hitAtSet, Set.mem_ofPred_eq, prefixWalk_eq_lukasiewiczWalk g le_rfl]
  constructor
  · intro hk
    refine ⟨?_, fun j hjk hSj ↦ ?_⟩
    · rw [← hk, hitNegOne_def]; exact firstHitBelow_eq hex
    · rw [prefixWalk_eq_lukasiewiczWalk g hjk.le] at hSj
      have hlt := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by simp)
        (Nat.zero_le j) (by rw [← hitNegOne_def, hk]; exact hjk)
      omega
  · rintro ⟨hSk, hmin⟩
    have hle : hitNegOne g ≤ k := by
      rw [hitNegOne_def]; exact firstHitBelow_le (Nat.zero_le k) hSk
    have hge : k ≤ hitNegOne g := by
      by_contra hlt
      push Not at hlt
      have heq : lukasiewiczWalk g (hitNegOne g) = -1 := by
        rw [hitNegOne_def]; exact firstHitBelow_eq hex
      exact hmin (hitNegOne g) hlt (by rwa [prefixWalk_eq_lukasiewiczWalk g hlt.le])
    exact le_antisymm hle hge

/-- **Exact Markov stopping identity** (lines 294–297 of `PoissonER.tex`): under `G_{Poi}(α, p)`,
the probability that `corePlusRootGraph g` (`ρ ∪ G(N, p)`) is connected equals
`𝔼[exp(-α (1 - p)^{hitNegOne})]`. -/
theorem prob_corePlusRootGraph_connected_eq_integral (α : ℝ≥0) (p : unitInterval) :
    (poissonErdosRenyi α p).real {g | (corePlusRootGraph g).Connected} =
      ∫ g, Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ (hitNegOne g)) ∂poissonErdosRenyi α p := by
  let P := poissonErdosRenyi α p
  have hpart : {g : PoissonERGraph | (corePlusRootGraph g).Connected} =
      ⋃ k : ℕ, {g : PoissonERGraph | hitNegOne g = k ∧ (explorationState k g).1 = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
      corePlusRootGraph_connected_iff_explorationState_eq_zero, ← hitNegOne_def]
    exact ⟨fun h ↦ ⟨hitNegOne g, rfl, h⟩, fun ⟨k, hk, h0⟩ ↦ hk ▸ h0⟩
  have hdisj : Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint {g : PoissonERGraph | hitNegOne g = k₁ ∧ (explorationState k₁ g).1 = 0}
        {g : PoissonERGraph | hitNegOne g = k₂ ∧ (explorationState k₂ g).1 = 0} := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro g ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hmeas_piece (k : ℕ) :
      MeasurableSet {g : PoissonERGraph | hitNegOne g = k ∧ (explorationState k g).1 = 0} :=
    (measurable_hitNegOne (measurableSet_singleton k)).inter
      ((measurable_poissonER_fst.comp (measurable_explorationState k)) (measurableSet_singleton 0))
  have hpiece (k : ℕ) :
      P {g : PoissonERGraph | hitNegOne g = k ∧ (explorationState k g).1 = 0} =
        P {g : PoissonERGraph | hitNegOne g = k} *
          ENNReal.ofReal (Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ k)) := by
    let Φ : PoissonERGraph → (Fin k → ℕ) × PoissonERGraph :=
      fun g ↦ (fun i : Fin k ↦ stepDiscovery (i.1 + 1) g, explorationState k g)
    have hlaw := hasLaw_explorationPrefixAndState α p k
    have hpre : {g : PoissonERGraph | hitNegOne g = k ∧ (explorationState k g).1 = 0} =
        Φ ⁻¹' (hitAtSet k ×ˢ {h : PoissonERGraph | h.1 = 0}) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Φ]
      exact and_congr_left fun _ ↦ hitNegOne_eq_iff_mem_hitAtSet g k
    have hhit_meas : MeasurableSet (hitAtSet k) := .of_discrete
    have hzero_meas : MeasurableSet {h : PoissonERGraph | h.1 = 0} :=
      measurable_poissonER_fst (measurableSet_singleton 0)
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hhit_meas.prod hzero_meas),
      hlaw.map_eq, Measure.prod_prod]
    have hleft : (Measure.pi fun i : Fin k ↦
        ProbabilityTheory.poissonMeasure
          (α * unitInterval.toNNReal p * (unitInterval.toNNReal (unitInterval.symm p)) ^ i.1))
        (hitAtSet k) = P {g : PoissonERGraph | hitNegOne g = k} := by
      have hmarg := hasLaw_stepDiscovery_prefix α p k
      rw [← hmarg.map_eq, Measure.map_apply_of_aemeasurable hmarg.aemeasurable hhit_meas]
      congr 1; ext g; exact (hitNegOne_eq_iff_mem_hitAtSet g k).symm
    have hright : poissonErdosRenyi (α * (unitInterval.toNNReal (unitInterval.symm p)) ^ k) p
        {h : PoissonERGraph | h.1 = 0} =
        ENNReal.ofReal (Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ k)) := by
      have hfst := hasLaw_fst_poissonErdosRenyi
        (α * (unitInterval.toNNReal (unitInterval.symm p)) ^ k) p
      have hpre0 : {h : PoissonERGraph | h.1 = 0} = Sigma.fst ⁻¹' {0} := rfl
      rw [hpre0, ← Measure.map_apply_of_aemeasurable hfst.aemeasurable (measurableSet_singleton 0),
        hfst.map_eq, poissonMeasure_singleton]
      simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, neg_mul]
    rw [hleft, hright]
  have hLHS : P.real {g | (corePlusRootGraph g).Connected} =
      ∑' k : ℕ, P.real {g | hitNegOne g = k} * Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ k) := by
    rw [hpart, measureReal_def, measure_iUnion hdisj hmeas_piece,
      ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)]
    refine tsum_congr fun k ↦ ?_
    rw [hpiece k, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), measureReal_def]
  have hRHS : ∫ g, Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ (hitNegOne g)) ∂P =
      ∑' k : ℕ, P.real {g | hitNegOne g = k} * Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ k) := by
    let f : ℕ → ℝ := fun k ↦ Real.exp (-(α : ℝ) * (1 - (p : ℝ)) ^ k)
    have hf_int : Integrable f (P.map hitNegOne) := by
      have : IsProbabilityMeasure (P.map hitNegOne) :=
        (Measure.isProbabilityMeasure_map_iff measurable_hitNegOne.aemeasurable).mpr inferInstance
      refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
        (.of_forall fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_one_iff.mpr ?_
      have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
      nlinarith [α.coe_nonneg, pow_nonneg h1p k]
    have hmap := integral_map measurable_hitNegOne.aemeasurable hf_int.aestronglyMeasurable
    rw [← hmap, integral_countable hf_int]
    refine tsum_congr fun k ↦ ?_
    simp only [smul_eq_mul, f, measureReal_def,
      Measure.map_apply measurable_hitNegOne (measurableSet_singleton k)]
    rfl
  exact hLHS.trans hRHS.symm

/-! ### 2. Poissonized Connectedness Limit -/

private lemma tendsto_log_div_rpow_nat' {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (2 / r) * (n : ℝ) ^ (-(r / 2))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (half_pos hr)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hpow.const_mul (2 / r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : (r / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (r / 2) := by
      rw [← Real.log_rpow hn_pos]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (r / 2))]
    have hlog' : Real.log (n : ℝ) ≤ (2 / r) * (n : ℝ) ^ (r / 2) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 / r by positivity)
      have hcancel : (2 / r) * ((r / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [hr.ne']
      linarith
    calc Real.log (n : ℝ) / (n : ℝ) ^ r
      _ ≤ ((2 / r) * (n : ℝ) ^ (r / 2)) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right hlog' (by positivity)
      _ = (2 / r) * ((n : ℝ) ^ (r / 2) * ((n : ℝ) ^ r)⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
      _ = (2 / r) * (n : ℝ) ^ (-(r / 2)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 2; ring

private lemma exists_tight_bound_real
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, P n {ω | M ≤ |X n ω|} < δ := by
  let A (m : ℕ) : Set ℝ := {x : ℝ | (m : ℝ) ≤ |x|}
  have hA_closed (m : ℕ) : IsClosed (A m) :=
    isClosed_le continuous_const continuous_abs
  have hA_anti : Antitone A := fun m₁ m₂ hm x hx ↦ by
    dsimp only [A, Set.mem_ofPred_eq] at hx ⊢
    exact (Nat.cast_le.mpr hm).trans hx
  have hA_inter : ⋂ m : ℕ, A m = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact exists_nat_gt |x|
  have hZ_lim : Tendsto (fun m : ℕ ↦ (P'.map Z) (A m)) atTop (𝓝 0) := by
    have h0 : (P'.map Z) (⋂ m : ℕ, A m) = 0 := by rw [hA_inter, measure_empty]
    have hZ_ne_top : (P'.map Z) (A 0) ≠ ∞ := by
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_limit (hA_closed 0).measurableSet]
      exact measure_ne_top P' _
    simpa only [Function.comp_def, h0] using
      tendsto_measure_iInter_atTop (fun m ↦ (hA_closed m).measurableSet.nullMeasurableSet)
        hA_anti ⟨0, hZ_ne_top⟩
  obtain ⟨m, hm⟩ := (hZ_lim.eventually (Iio_mem_nhds hδ)).exists
  let M : ℝ := max (m : ℝ) 1
  have hM_ge : (m : ℝ) ≤ M := le_max_left _ _
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hA_closed m)
  have hlt : limsup (fun n ↦ (P n).map (X n) (A m)) atTop < δ := hlim.trans_lt hm
  refine ⟨M, le_max_right _ _, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hsub : {ω | M ≤ |X n ω|} ⊆ X n ⁻¹' A m := fun ω hω ↦ hM_ge.trans hω
  calc P n {ω | M ≤ |X n ω|}
    _ ≤ P n (X n ⁻¹' A m) := measure_mono hsub
    _ = ((P n).map (X n)) (A m) :=
      (Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n)
        (hA_closed m).measurableSet).symm
    _ < δ := hn

private lemma log_one_sub_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  refine ⟨?_, ?_⟩
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hdiff : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
      have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
      rw [this, div_le_iff₀ hpos]
      nlinarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos hpos]

private lemma uniform_exp_neg_alpha_pow_tendsto (c : ℝ) {α : ℕ → ℝ≥0}
    (hα : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) - (α n : ℝ)| ≤ M * √(n : ℝ) →
      |Real.exp (-(α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k) -
        Real.exp (-Real.exp (-c))| < ε := by
  have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (-Real.exp u)) (-c) :=
    (Real.continuous_exp.comp (Real.continuous_exp.neg)).continuousAt
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul 2
  have h2 : Tendsto (fun n : ℕ ↦ (M + 2) * (Real.log (n : ℝ) + |c|) *
      (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
      refine (tendsto_log_div_rpow_nat' (show (0 : ℝ) < 5 / 12 by norm_num)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), neg_div]
    have hb : Tendsto (fun n : ℕ ↦ |c| * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div, mul_zero] using h.const_mul |c|
    have hab := (ha.add hb).const_mul (M + 2)
    simpa [mul_add, add_mul, mul_assoc, add_zero, mul_zero] using hab
  have h3 : Tendsto (fun n : ℕ ↦ 4 * ((Real.log (n : ℝ) + c) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
    have hlog_rt : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + c) / √(n : ℝ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
        tendsto_log_div_rpow_nat' (by norm_num)
      have hb : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, mul_zero] using h.const_mul c
      have hsum : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2) +
          c * (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by simpa [add_zero] using ha.add hb
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [add_div, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (Nat.cast_nonneg n)]; ring
    have hsq : Tendsto (fun n : ℕ ↦ 4 * (((Real.log (n : ℝ) + c) / √(n : ℝ)) *
        ((Real.log (n : ℝ) + c) / √(n : ℝ)))) atTop (𝓝 0) := by
      simpa [mul_zero] using (hlog_rt.mul hlog_rt).const_mul 4
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log ((α n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have hdiv_lim : Tendsto (fun n : ℕ ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      filter_upwards [eventually_ge_atTop 1, hα, h1.eventually (Iio_mem_nhds hη)] with n hn hαn h1n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.dist_eq, show (α n : ℝ) / (n : ℝ) - 1 = ((α n : ℝ) - (n : ℝ)) / (n : ℝ) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
      have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
      exact hαn.trans_lt (by rw [hpow]; nlinarith)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_lim
  have hM_rt : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul M
  filter_upwards [eventually_ge_atTop 2, hα, eventually_connThresholdProb_bounds c,
    h1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    hM_rt.eventually (Iio_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num)),
    hlog_lim.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < δ / 3 by positivity)),
    h2.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 3 by positivity)),
    h3.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))]
    with n hn hαn ⟨hp_eq, hp_pos, hp_half⟩ h1n hMn hlog_err h2n h3n k hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hα_pos : 0 < (α n : ℝ) := by
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
    have := (abs_le.mp hαn).1
    nlinarith
  have hrt_le : √(n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hk_n : |(k : ℝ) - (n : ℝ)| ≤ (M + 2) * (n : ℝ) ^ ((7 : ℝ) / 12) := by
    calc |(k : ℝ) - (n : ℝ)|
      _ = |((k : ℝ) - (α n : ℝ)) + ((α n : ℝ) - (n : ℝ))| := by ring_nf
      _ ≤ |(k : ℝ) - (α n : ℝ)| + |(α n : ℝ) - (n : ℝ)| := abs_add_le _ _
      _ ≤ M * √(n : ℝ) + 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := add_le_add hk hαn
      _ ≤ M * (n : ℝ) ^ ((7 : ℝ) / 12) + 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := by gcongr
      _ = (M + 2) * (n : ℝ) ^ ((7 : ℝ) / 12) := by ring
  have hk_le_2n : (k : ℝ) ≤ 2 * (n : ℝ) := by
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
    have hα_le : (α n : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) := by
      have := (abs_le.mp hαn).2; nlinarith
    have hrt_eq : √(n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
    have hM_le : M * √(n : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
      rw [hrt_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMn.le hn_pos.le
    have := (abs_le.mp hk).2
    linarith
  let u : ℝ := Real.log (α n : ℝ) + (k : ℝ) * Real.log (1 - (connThresholdProb c n : ℝ))
  have hexp_u : (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k = Real.exp u := by
    have h1p_pos : 0 < 1 - (connThresholdProb c n : ℝ) := by linarith
    dsimp only [u]
    rw [Real.exp_add, Real.exp_log hα_pos, Real.exp_nat_mul, Real.exp_log h1p_pos]
  rw [neg_mul, hexp_u]
  refine hδ_map ?_
  rw [Real.dist_eq]
  have hlog_split : Real.log (α n : ℝ) = Real.log (n : ℝ) + Real.log ((α n : ℝ) / (n : ℝ)) := by
    rw [Real.log_div hα_pos.ne' hn_pos.ne']; ring
  have hlb := log_one_sub_bounds hp_half
  have hlog_abs : |Real.log ((α n : ℝ) / (n : ℝ))| < δ / 3 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hlog_err
  have hlin : |-(k : ℝ) * (connThresholdProb c n : ℝ) + (Real.log (n : ℝ) + c)| < δ / 3 := by
    rw [hp_eq]
    have heq : -(k : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) + (Real.log (n : ℝ) + c) =
        -((k : ℝ) - (n : ℝ)) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos hn_pos]
    have hlc_pos : 0 ≤ Real.log (n : ℝ) + c := by
      have := hp_pos.le; rw [hp_eq, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    have hlc_le : |Real.log (n : ℝ) + c| ≤ Real.log (n : ℝ) + |c| := by
      rw [abs_of_nonneg hlc_pos]; linarith [le_abs_self c]
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ) = (n : ℝ) ^ (-(5 : ℝ) / 12) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc |(k : ℝ) - (n : ℝ)| * (|Real.log (n : ℝ) + c| / (n : ℝ))
      _ ≤ ((M + 2) * (n : ℝ) ^ ((7 : ℝ) / 12)) * ((Real.log (n : ℝ) + |c|) / (n : ℝ)) := by
        gcongr
      _ = (M + 2) * (Real.log (n : ℝ) + |c|) * ((n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ)) := by ring
      _ = (M + 2) * (Real.log (n : ℝ) + |c|) * (n : ℝ) ^ (-(5 : ℝ) / 12) := by rw [hpow]
      _ < δ / 3 := h2n
  have hquad : (k : ℝ) * (2 * (connThresholdProb c n : ℝ) ^ 2) < δ / 3 := by
    rw [hp_eq, div_pow]
    calc (k : ℝ) * (2 * ((Real.log (n : ℝ) + c) ^ 2 / (n : ℝ) ^ 2))
      _ ≤ (2 * (n : ℝ)) * (2 * ((Real.log (n : ℝ) + c) ^ 2 / (n : ℝ) ^ 2)) := by
        gcongr
      _ = 4 * ((Real.log (n : ℝ) + c) ^ 2 / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
      _ < δ / 3 := h3n
  have hu_diff : |u - (-c)| ≤ |Real.log ((α n : ℝ) / (n : ℝ))| +
      |-(k : ℝ) * (connThresholdProb c n : ℝ) + (Real.log (n : ℝ) + c)| +
      (k : ℝ) * (2 * (connThresholdProb c n : ℝ) ^ 2) := by
    dsimp only [u]; rw [hlog_split]
    have h1 : (k : ℝ) * Real.log (1 - (connThresholdProb c n : ℝ)) ≤
        -(k : ℝ) * (connThresholdProb c n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlb.2 (Nat.cast_nonneg k); linarith
    have h2 : -(k : ℝ) * (connThresholdProb c n : ℝ) -
        (k : ℝ) * (2 * (connThresholdProb c n : ℝ) ^ 2) ≤
        (k : ℝ) * Real.log (1 - (connThresholdProb c n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlb.1 (Nat.cast_nonneg k); linarith
    have ha1 := abs_le.mp (le_rfl : |Real.log ((α n : ℝ) / (n : ℝ))| ≤ _)
    have ha2 := abs_le.mp (le_rfl :
      |-(k : ℝ) * (connThresholdProb c n : ℝ) + (Real.log (n : ℝ) + c)| ≤ _)
    have hq_nn : 0 ≤ (k : ℝ) * (2 * (connThresholdProb c n : ℝ) ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **Poissonized connectedness limit (general intensity `α_n`)**: for `|α_n - n| ≤ 2 n^(7/12)`,
the probability that `corePlusRootGraph g` (`ρ ∪ G(N, p_n)`) is connected converges to
`exp(-exp(-c))`. -/
theorem tendsto_prob_corePlusRootGraph_connected_general (c : ℝ) {α : ℕ → ℝ≥0}
    (hα : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12)) :
    Tendsto (fun n ↦ (poissonErdosRenyi (α n) (connThresholdProb c n)).real
      {g | (corePlusRootGraph g).Connected}) atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM1, htight⟩ := exists_tight_bound_real
    (tendstoInDistribution_hitNegOne_general c hα)
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hunif := uniform_exp_neg_alpha_pow_tendsto c hα (zero_le_one.trans hM1) (half_pos hε)
  filter_upwards [eventually_ge_atTop 1, htight, hunif] with n hn htn hun
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.dist_eq, prob_corePlusRootGraph_connected_eq_integral]
  let P := poissonErdosRenyi (α n) (connThresholdProb c n)
  let F : PoissonERGraph → ℝ := fun g ↦
    Real.exp (-(α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ (hitNegOne g))
  let L : ℝ := Real.exp (-Real.exp (-c))
  have hF_meas : Measurable F :=
    (measurable_of_countable (fun k : ℕ ↦
      Real.exp (-(α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k))).comp measurable_hitNegOne
  have hF_bounds (g : PoissonERGraph) : 0 ≤ F g ∧ F g ≤ 1 := by
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
    have h1p : 0 ≤ 1 - (connThresholdProb c n : ℝ) := sub_nonneg.mpr (unitInterval.le_one _)
    nlinarith [(α n).coe_nonneg, pow_nonneg h1p (hitNegOne g)]
  have hL_bounds : 0 ≤ L ∧ L ≤ 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (-c)])⟩
  have hdiff_le_one (g : PoissonERGraph) : |F g - L| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hF_bounds g, hL_bounds]
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_bounds g).1]; exact (hF_bounds g).2)
  have hsub_eq : (∫ g, F g ∂P) - L = ∫ g, (F g - L) ∂P := by
    rw [integral_sub hF_int (integrable_const L), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  let B : Set PoissonERGraph := {g | M ≤ |((hitNegOne g : ℝ) - (α n : ℝ)) / √(n : ℝ)|}
  have hB_meas : MeasurableSet B :=
    isClosed_le continuous_const continuous_abs |>.measurableSet.preimage
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp measurable_hitNegOne).sub
        measurable_const |>.div_const _)
  have hB_real : P.real B < ε / 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top P B) ENNReal.ofReal_ne_top).mpr htn
      |>.trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
  have hpw (g : PoissonERGraph) : |F g - L| ≤ ε / 2 + B.indicator (fun _ ↦ (1 : ℝ)) g := by
    by_cases hg : g ∈ B
    · simp only [Set.indicator_of_mem hg]
      linarith [hdiff_le_one g]
    · simp only [Set.indicator_of_notMem hg, add_zero]
      have hlt : |((hitNegOne g : ℝ) - (α n : ℝ)) / √(n : ℝ)| < M := not_le.mp hg
      rw [abs_div, abs_of_pos hrt_pos, div_lt_iff₀ hrt_pos] at hlt
      exact (hun (hitNegOne g) hlt.le).le
  have hint_ind : Integrable (fun g ↦ ε / 2 + B.indicator (fun _ ↦ (1 : ℝ)) g) P :=
    (integrable_const _).add ((integrable_const 1).indicator hB_meas)
  calc |(∫ g, F g ∂P) - L|
    _ = |∫ g, (F g - L) ∂P| := by rw [hsub_eq]
    _ ≤ ∫ g, |F g - L| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ g, (ε / 2 + B.indicator (fun _ ↦ (1 : ℝ)) g) ∂P :=
      integral_mono ((hF_int.sub (integrable_const L)).abs) hint_ind hpw
    _ = ε / 2 + P.real B := by
      rw [integral_add (integrable_const _) ((integrable_const 1).indicator hB_meas),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_indicator_const _ hB_meas, smul_eq_mul, mul_one]
    _ < ε := by linarith

/-- **Poissonized connectedness limit (line 297 of `PoissonER.tex`)**: under
`G_{Poi}(n, (log n + c) / n)`, the probability that `corePlusRootGraph g` (`ρ ∪ G(N, p_n)`)
is connected converges to `exp(-exp(-c))`. -/
theorem tendsto_prob_corePlusRootGraph_connected (c : ℝ) :
    Tendsto (fun (n : ℕ) ↦ (poissonErdosRenyi (n : ℝ≥0) (connThresholdProb c n)).real
      {g | (corePlusRootGraph g).Connected}) atTop (𝓝 (Real.exp (-Real.exp (-c)))) :=
  tendsto_prob_corePlusRootGraph_connected_general c (α := fun n : ℕ ↦ (n : ℝ≥0))
    (.of_forall fun n ↦ by simp only [NNReal.coe_natCast, sub_self, abs_zero]; positivity)

/-! ### 3. Finite-`n` Quasi-Monotonicity, Two-Sided Sandwich, and Headline Proposition -/

/-- Probability that the fixed-size Erdős–Rényi random graph `G(Fin n, p)` is connected. -/
noncomputable def erConnectedProb (n : ℕ) (p : unitInterval) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) p).real {G | G.Connected}

/-- Definitional unfolding of `erConnectedProb`. -/
theorem erConnectedProb_def (n : ℕ) (p : unitInterval) :
    erConnectedProb n p = (SimpleGraph.binomialRandom (Fin n) p).real {G | G.Connected} := rfl

private lemma fromEdgeSet_comap_of_injective' {V W : Type*} {f : V → W}
    (hf : Function.Injective f) (S : Set (Sym2 W)) :
    (SimpleGraph.fromEdgeSet S).comap f = SimpleGraph.fromEdgeSet (Sym2.map f ⁻¹' S) := by
  ext u v
  simp only [comap_adj, fromEdgeSet_adj, Set.mem_preimage, Sym2.map_mk, ne_eq, hf.eq_iff]

private lemma sym2_map_injective_of' {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at he ⊢
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hf h₁, hf h₂⟩
  · exact Or.inr ⟨hf h₁, hf h₂⟩

private lemma map_comap_binomialRandom {V W : Type*} [Countable V] [Countable W]
    {f : V → W} (hf : Function.Injective f) (p : unitInterval) :
    (SimpleGraph.binomialRandom W p).map (SimpleGraph.comap f) =
      SimpleGraph.binomialRandom V p := by
  rw [binomialRandom_eq_map, binomialRandom_eq_map,
    Measure.map_map (measurable_comap f) measurable_fromEdgeSet]
  have hcomp : SimpleGraph.comap f ∘ SimpleGraph.fromEdgeSet =
      SimpleGraph.fromEdgeSet ∘ Set.preimage (Sym2.map f) :=
    funext fun S ↦ fromEdgeSet_comap_of_injective' hf S
  have hpre : Sym2.map f ⁻¹' (Sym2.diagSetᶜ : Set (Sym2 W)) = Sym2.diagSetᶜ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp [Sym2.mk_isDiag_iff, hf.eq_iff]
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_preimage_set _),
    map_preimage_setBernoulli_of_injective (sym2_map_injective_of' hf), hpre]

/-- **One-step quasi-monotonicity of connectedness** (line 300 of `PoissonER.tex`):
`erConnectedProb n p - (1 - p)^n ≤ erConnectedProb (n + 1) p`. -/
theorem erConnectedProb_succ_ge (n : ℕ) (p : unitInterval) :
    erConnectedProb n p - (1 - (p : ℝ)) ^ n ≤ erConnectedProb (n + 1) p := by
  let P := SimpleGraph.binomialRandom (Fin (n + 1)) p
  let A : Set (SimpleGraph (Fin (n + 1))) := {G | (G.comap Fin.castSucc).Connected}
  let B : Set (SimpleGraph (Fin (n + 1))) := {G | ∃ i : Fin n, G.Adj i.castSucc (Fin.last n)}
  have hAB : A ∩ B ⊆ {G : SimpleGraph (Fin (n + 1)) | G.Connected} := by
    rintro G ⟨hconn, i₀, hadj₀⟩
    change G.Connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨i₀.castSucc, fun v ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ v
    · exact hadj₀.reachable
    · intro i
      change (G.comap Fin.castSucc).Connected at hconn
      obtain ⟨w⟩ := hconn i₀ i
      exact ⟨w.map (SimpleGraph.Hom.comap Fin.castSucc G)⟩
  have hA_sub : A ⊆ {G : SimpleGraph (Fin (n + 1)) | G.Connected} ∪ Bᶜ := fun G hG ↦ by
    by_cases hB : G ∈ B
    · exact Or.inl (hAB ⟨hG, hB⟩)
    · exact Or.inr hB
  have hA_prob : P.real A = erConnectedProb n p := by
    have hmap := map_comap_binomialRandom (Fin.castSucc_injective n) p
    have hpre : A = SimpleGraph.comap Fin.castSucc ⁻¹' {H : SimpleGraph (Fin n) | H.Connected} :=
      rfl
    have hmeas : MeasurableSet {H : SimpleGraph (Fin n) | H.Connected} := .of_discrete
    simp only [erConnectedProb_def, measureReal_def, ← hmap,
      Measure.map_apply (measurable_comap Fin.castSucc) hmeas, ← hpre]
    rfl
  have hBc_prob : P.real Bᶜ = (1 - (p : ℝ)) ^ n := by
    let C : Finset (Sym2 (Fin (n + 1))) :=
      Finset.univ.image fun i : Fin n ↦ s(i.castSucc, Fin.last n)
    have hinj : Function.Injective (fun i : Fin n ↦ s(i.castSucc, Fin.last n)) := by
      intro i j h
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_injective n h1
      · exact absurd h1 (Fin.castSucc_ne_last i)
    have hC_card : #C = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hC_sub : (C : Set (Sym2 (Fin (n + 1)))) ⊆ Sym2.diagSetᶜ := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      simp [Sym2.mk_isDiag_iff, Fin.castSucc_ne_last i]
    have hpre : SimpleGraph.fromEdgeSet ⁻¹' Bᶜ =
        {E : Set (Sym2 (Fin (n + 1))) | Disjoint (C : Set _) E} := by
      ext E
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, B, not_exists,
        fromEdgeSet_adj, ne_eq, not_and, Set.disjoint_left, Finset.mem_coe, Finset.mem_image, C]
      constructor
      · rintro h e ⟨i, _, rfl⟩ heE
        exact h i heE (Fin.castSucc_ne_last i)
      · intro h i heE _
        exact h ⟨i, Finset.mem_univ i, rfl⟩ heE
    have hmeas_Bc : MeasurableSet Bᶜ := .of_discrete
    rw [measureReal_def, show P = setBer(Sym2.diagSetᶜ, p).map SimpleGraph.fromEdgeSet from
      binomialRandom_eq_map (Fin (n + 1)) p,
      Measure.map_apply measurable_fromEdgeSet hmeas_Bc, hpre, ← measureReal_def,
      setBernoulli_real_disjoint_finset p hC_sub, hC_card]
  have hunion : P.real A ≤ erConnectedProb (n + 1) p + P.real Bᶜ := by
    calc P.real A
      _ ≤ P.real ({G : SimpleGraph (Fin (n + 1)) | G.Connected} ∪ Bᶜ) :=
        measureReal_mono hA_sub
      _ ≤ P.real {G : SimpleGraph (Fin (n + 1)) | G.Connected} + P.real Bᶜ :=
        measureReal_union_le _ _
  linarith

/-- Exponential form of one-step quasi-monotonicity (line 300 of `PoissonER.tex`):
`erConnectedProb n p - exp(-n p) ≤ erConnectedProb (n + 1) p`. -/
theorem erConnectedProb_succ_ge_exp (n : ℕ) (p : unitInterval) :
    erConnectedProb n p - Real.exp (-(n : ℝ) * (p : ℝ)) ≤ erConnectedProb (n + 1) p := by
  have h1p : (1 - (p : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) * (p : ℝ)) := by
    calc (1 - (p : ℝ)) ^ n
      _ ≤ (Real.exp (-(p : ℝ))) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one p))
          (by linarith [Real.add_one_le_exp (-(p : ℝ))]) n
      _ = Real.exp (-(n : ℝ) * (p : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  linarith [erConnectedProb_succ_ge n p]

/-- Iterated `k`-step quasi-monotonicity (line 300 of `PoissonER.tex`):
`erConnectedProb n p - k * exp(-n p) ≤ erConnectedProb (n + k) p`. -/
theorem erConnectedProb_add_ge_exp (n k : ℕ) (p : unitInterval) :
    erConnectedProb n p - (k : ℝ) * Real.exp (-(n : ℝ) * (p : ℝ)) ≤ erConnectedProb (n + k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := erConnectedProb_succ_ge_exp (n + k) p
    have hexp : Real.exp (-((n + k : ℕ) : ℝ) * (p : ℝ)) ≤ Real.exp (-(n : ℝ) * (p : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [← add_assoc]; push_cast; linarith

/-- **Poisson mixture representation of root-plus-core connectedness**:
`(poissonErdosRenyi α p).real {g | (corePlusRootGraph g).Connected} =
  ∑' m, (poissonMeasure α).real {m} * erConnectedProb (m + 1) p`. -/
theorem prob_corePlusRootGraph_connected_eq_tsum (α : ℝ≥0) (p : unitInterval) :
    (poissonErdosRenyi α p).real {g | (corePlusRootGraph g).Connected} =
      ∑' m : ℕ, (poissonMeasure α).real {m} * erConnectedProb (m + 1) p := by
  let S : Set PoissonERGraph := {g | (corePlusRootGraph g).Connected}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable (fun g : PoissonERGraph ↦ (corePlusRootGraph g).Connected) :=
      measurable_sigma_of_fiber _ fun m ↦ by
        change Measurable (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦
          (SimpleGraph.comap (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr) G).Connected)
        exact (measurable_of_countable fun H : SimpleGraph (Unit ⊕ Fin m) ↦ H.Connected).comp
          (measurable_comap _)
    have hpreS : S = (fun g : PoissonERGraph ↦ (corePlusRootGraph g).Connected) ⁻¹' {True} := by
      ext g; simp [S]
    rw [hpreS]
    exact hm (measurableSet_singleton True)
  have hfiber (m : ℕ) :
      ((poissonERCond m p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦ (⟨m, G⟩ : PoissonERGraph))) S =
        SimpleGraph.binomialRandom (Fin (m + 1)) p {H | H.Connected} := by
    rw [Measure.map_apply (measurable_sigmaMkER m) hS_meas]
    let f : Unit ⊕ Fin m → ℕ ⊕ Fin m := Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr
    have hpre : (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦ (⟨m, G⟩ : PoissonERGraph)) ⁻¹' S =
        (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦ G.comap f) ⁻¹'
          {H : SimpleGraph (Unit ⊕ Fin m) | H.Connected} := rfl
    rw [hpre, ← Measure.map_apply (measurable_comap f) .of_discrete,
      map_corePlusRoot_poissonERCond m p]
    let e : Fin (m + 1) ≃ Unit ⊕ Fin m :=
      { toFun := Fin.cases (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ 0) Fin.succ
        left_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun u ↦ by cases u with | inl _ => rfl | inr _ => rfl }
    have hmap := map_comap_binomialRandom e.injective p
    have hpre_e : SimpleGraph.comap e ⁻¹' {H : SimpleGraph (Fin (m + 1)) | H.Connected} =
        {H : SimpleGraph (Unit ⊕ Fin m) | H.Connected} := by
      ext H
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      let iso : H.comap e ≃g H :=
        { toEquiv := e
          map_rel_iff' := Iff.rfl }
      exact iso.connected_iff
    rw [← hmap, Measure.map_apply (measurable_comap e) .of_discrete, hpre_e]
  rw [measureReal_def, poissonErdosRenyi_def,
    Measure.bind_apply hS_meas (measurable_of_countable _).aemeasurable, lintegral_countable']
  simp_rw [hfiber, mul_comm _ (poissonMeasure α _)]
  rw [ENNReal.tsum_toReal_eq (fun m ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_mul]; rfl

/-- Lower depoissonization intensity `αMinus n = n - n^{7/12}` in `ℝ≥0`. -/
noncomputable def αMinus (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12))

/-- Upper depoissonization intensity `αPlus n = n + n^{7/12}` in `ℝ≥0`. -/
noncomputable def αPlus (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12))

private lemma eventually_coe_αMinus :
    ∀ᶠ n : ℕ in atTop, (αMinus n : ℝ) = (n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hle : (n : ℝ) ^ ((7 : ℝ) / 12) ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (show (7 : ℝ) / 12 ≤ 1 by norm_num)
  exact Real.coe_toNNReal _ (sub_nonneg.mpr hle)

private lemma coe_αPlus (n : ℕ) :
    (αPlus n : ℝ) = (n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12) :=
  Real.coe_toNNReal _ (by positivity)

private lemma poisson_chebyshev (r : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (poissonMeasure r).real {m : ℕ | δ ≤ |(m : ℝ) - (r : ℝ)|} ≤ (r : ℝ) / δ ^ 2 := by
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hmem : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (poissonMeasure r) :=
    (memLp_map_measure_iff (p := 2) (μ := poissonMeasure r) (f := (Nat.cast : ℕ → ℝ))
      (g := id) aestronglyMeasurable_id hmeas.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  rw [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma tendsto_poisson_αMinus_bad :
    Tendsto (fun n : ℕ ↦ (poissonMeasure (αMinus n)).real
      {m : ℕ | (n : ℝ) - 2 * (n : ℝ) ^ ((7 : ℝ) / 12) ≤ ((m + 1 : ℕ) : ℝ) ∧ m + 1 ≤ n}ᶜ)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul 4
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 12)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, eventually_coe_αMinus,
    hpow_top.eventually_ge_atTop 2] with n hn hαm hpow2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 12)
  have hδ : 0 < δ := by positivity
  let S : Set ℕ :=
    {m : ℕ | (n : ℝ) - 2 * (n : ℝ) ^ ((7 : ℝ) / 12) ≤ ((m + 1 : ℕ) : ℝ) ∧ m + 1 ≤ n}
  have hsub : Sᶜ ⊆ {m : ℕ | δ ≤ |(m : ℝ) - (αMinus n : ℝ)|} := by
    intro m hm
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    apply hm
    rw [hαm] at hlt
    have hab := abs_lt.mp hlt
    dsimp only [δ] at hab
    refine ⟨by push_cast; linarith, ?_⟩
    rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith
  calc (poissonMeasure (αMinus n)).real Sᶜ
    _ ≤ (poissonMeasure (αMinus n)).real {m : ℕ | δ ≤ |(m : ℝ) - (αMinus n : ℝ)|} :=
      measureReal_mono hsub
    _ ≤ (αMinus n : ℝ) / δ ^ 2 := poisson_chebyshev (αMinus n) hδ
    _ ≤ (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 12)) ^ 2 := by
      gcongr; rw [hαm]; linarith [Real.rpow_nonneg hn_pos.le ((7 : ℝ) / 12)]
    _ = 4 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((7 : ℝ) / 12)) 2,
        ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hn_pos.le, ← mul_assoc, mul_comm (n : ℝ) _, mul_assoc,
        ← Real.rpow_one_add' hn_pos.le (by norm_num)]
      norm_num

private lemma tendsto_poisson_αPlus_bad :
    Tendsto (fun n : ℕ ↦ (poissonMeasure (αPlus n)).real
      {m : ℕ | n ≤ m + 1 ∧ ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 * (n : ℝ) ^ ((7 : ℝ) / 12)}ᶜ)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 8 * (n : ℝ) ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul 8
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 12)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hpow_top.eventually_ge_atTop 2] with n hn hpow2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 12)
  have hδ : 0 < δ := by positivity
  let S : Set ℕ :=
    {m : ℕ | n ≤ m + 1 ∧ ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 * (n : ℝ) ^ ((7 : ℝ) / 12)}
  have hsub : Sᶜ ⊆ {m : ℕ | δ ≤ |(m : ℝ) - (αPlus n : ℝ)|} := by
    intro m hm
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    apply hm
    rw [coe_αPlus] at hlt
    have hab := abs_lt.mp hlt
    dsimp only [δ] at hab
    refine ⟨?_, by push_cast; linarith⟩
    rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith
  have hαp_le : (αPlus n : ℝ) ≤ 2 * (n : ℝ) := by
    rw [coe_αPlus]
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    have hle : (n : ℝ) ^ ((7 : ℝ) / 12) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h1 (show (7 : ℝ) / 12 ≤ 1 by norm_num)
    linarith
  calc (poissonMeasure (αPlus n)).real Sᶜ
    _ ≤ (poissonMeasure (αPlus n)).real {m : ℕ | δ ≤ |(m : ℝ) - (αPlus n : ℝ)|} :=
      measureReal_mono hsub
    _ ≤ (αPlus n : ℝ) / δ ^ 2 := poisson_chebyshev (αPlus n) hδ
    _ ≤ (2 * (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 12)) ^ 2 := by gcongr
    _ = 8 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((7 : ℝ) / 12)) 2,
        ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hn_pos.le]
      have hmul : (n : ℝ) * (n : ℝ) ^ (-(7 / 12 * 2 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / 6) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; congr 1; norm_num
      calc 2 * (n : ℝ) * (((1 / 2 : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (-(7 / 12 * 2 : ℝ)))
        _ = 8 * ((n : ℝ) * (n : ℝ) ^ (-(7 / 12 * 2 : ℝ))) := by ring
        _ = 8 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by rw [hmul]

private lemma poisson_tsum_le_of_pw (r : ℝ≥0) {f : ℕ → ℝ} {a : ℝ} {S : Set ℕ}
    (hf0 : ∀ m, 0 ≤ f m) (hf1 : ∀ m, f m ≤ 1) (ha : ∀ m ∈ S, f m ≤ a) (ha0 : 0 ≤ a) :
    ∑' m : ℕ, (poissonMeasure r).real {m} * f m ≤ a + (poissonMeasure r).real Sᶜ := by
  have hpw (m : ℕ) : f m ≤ a + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m := by
    by_cases hm : m ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm), add_zero]; exact ha m hm
    · simp only [Set.indicator_of_mem (Set.mem_compl hm)]; linarith [hf1 m]
  have hint_f : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (.of_forall fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 m)]; exact hf1 m)
  have hint_rhs : Integrable (fun m ↦ a + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m) (poissonMeasure r) :=
    (integrable_const a).add ((integrable_const 1).indicator .of_discrete)
  have h1 := integral_countable hint_f
  simp only [smul_eq_mul] at h1
  rw [← h1]
  calc ∫ m, f m ∂poissonMeasure r
    _ ≤ ∫ m, (a + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m) ∂poissonMeasure r :=
      integral_mono hint_f hint_rhs hpw
    _ = a + (poissonMeasure r).real Sᶜ := by
      rw [integral_add (integrable_const a) ((integrable_const 1).indicator .of_discrete),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]

private lemma poisson_le_tsum_of_pw (r : ℝ≥0) {f : ℕ → ℝ} {a : ℝ} {S : Set ℕ}
    (hf0 : ∀ m, 0 ≤ f m) (hf1 : ∀ m, f m ≤ 1) (ha : ∀ m ∈ S, a ≤ f m) (ha1 : a ≤ 1) :
    a ≤ (∑' m : ℕ, (poissonMeasure r).real {m} * f m) + (poissonMeasure r).real Sᶜ := by
  have hpw (m : ℕ) : a ≤ f m + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m := by
    by_cases hm : m ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm), add_zero]; exact ha m hm
    · simp only [Set.indicator_of_mem (Set.mem_compl hm)]; linarith [hf0 m]
  have hint_f : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (.of_forall fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 m)]; exact hf1 m)
  have hint_rhs : Integrable (fun m ↦ f m + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m) (poissonMeasure r) :=
    hint_f.add ((integrable_const 1).indicator .of_discrete)
  have h1 := integral_countable hint_f
  simp only [smul_eq_mul] at h1
  rw [← h1]
  calc a = ∫ _ : ℕ, a ∂poissonMeasure r := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ m, (f m + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) m) ∂poissonMeasure r :=
      integral_mono (integrable_const a) hint_rhs hpw
    _ = (∫ m, f m ∂poissonMeasure r) + (poissonMeasure r).real Sᶜ := by
      rw [integral_add hint_f ((integrable_const 1).indicator .of_discrete),
        integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]

/-- **Sharp connectedness threshold for fixed-size Erdős–Rényi random graphs**
(Section 3 Proposition, lines 289–291 of `PoissonER.tex`): for every `c : ℝ`,
`ℙ(G(Fin n, (log n + c) / n) is connected) → exp(-exp(-c))` as `n → ∞`. -/
theorem prop_erdos_renyi_connectedness (c : ℝ) :
    Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (connThresholdProb c n)).real
      {G | G.Connected}) atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hαMinus_cond : ∀ᶠ n : ℕ in atTop,
      |(αMinus n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := by
    filter_upwards [eventually_coe_αMinus] with n hn
    rw [hn, show (n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12) - (n : ℝ) = -((n : ℝ) ^ ((7 : ℝ) / 12)) by ring,
      abs_neg, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((7 : ℝ) / 12)]
  have hαPlus_cond : ∀ᶠ n : ℕ in atTop,
      |(αPlus n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := by
    filter_upwards with n
    rw [coe_αPlus, show (n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12) - (n : ℝ) = (n : ℝ) ^ ((7 : ℝ) / 12) by
      ring, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((7 : ℝ) / 12)]
  have hlim_minus := tendsto_prob_corePlusRootGraph_connected_general c hαMinus_cond
  have hlim_plus := tendsto_prob_corePlusRootGraph_connected_general c hαPlus_cond
  let eMinus (n : ℕ) : ℝ := 2 * Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(1 : ℝ) / 6)
  let ePlus (n : ℕ) : ℝ := 2 * Real.exp (-c) * (n : ℝ) ^ (-(5 : ℝ) / 12)
  let SMinus (n : ℕ) : Set ℕ :=
    {m : ℕ | (n : ℝ) - 2 * (n : ℝ) ^ ((7 : ℝ) / 12) ≤ ((m + 1 : ℕ) : ℝ) ∧ m + 1 ≤ n}
  let SPlus (n : ℕ) : Set ℕ :=
    {m : ℕ | n ≤ m + 1 ∧ ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 * (n : ℝ) ^ ((7 : ℝ) / 12)}
  have heM_lim : Tendsto eMinus atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [eMinus, neg_div, mul_zero] using h.const_mul (2 * Real.exp (-(3 / 4 : ℝ) * c))
  have heP_lim : Tendsto ePlus atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [ePlus, neg_div, mul_zero] using h.const_mul (2 * Real.exp (-c))
  have hlo_lim : Tendsto (fun n : ℕ ↦
      (poissonErdosRenyi (αMinus n) (connThresholdProb c n)).real
        {g | (corePlusRootGraph g).Connected} - eMinus n -
        (poissonMeasure (αMinus n)).real (SMinus n)ᶜ)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
    have h := (hlim_minus.sub heM_lim).sub tendsto_poisson_αMinus_bad
    rwa [sub_zero, sub_zero] at h
  have hhi_lim : Tendsto (fun n : ℕ ↦
      (poissonErdosRenyi (αPlus n) (connThresholdProb c n)).real
        {g | (corePlusRootGraph g).Connected} + ePlus n +
        (poissonMeasure (αPlus n)).real (SPlus n)ᶜ)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
    have h := (hlim_plus.add heP_lim).add tendsto_poisson_αPlus_bad
    rwa [add_zero, add_zero] at h
  have hfrac : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, eventually_connThresholdProb_bounds c,
      hfrac.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
      with n hn ⟨hp_eq, hp_pos, _⟩ hfn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
    have h2pow_le : 2 * (n : ℝ) ^ ((7 : ℝ) / 12) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      rw [hpow]; nlinarith
    rw [prob_corePlusRootGraph_connected_eq_tsum]
    have hbound := poisson_tsum_le_of_pw (αMinus n)
      (f := fun m ↦ erConnectedProb (m + 1) (connThresholdProb c n))
      (a := erConnectedProb n (connThresholdProb c n) + eMinus n) (S := SMinus n)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
      (fun m hm ↦ by
        rcases hm with ⟨hm_lb, hm_le⟩
        let k : ℕ := n - (m + 1)
        have hadd : m + 1 + k = n := Nat.add_sub_of_le hm_le
        have hqm := erConnectedProb_add_ge_exp (m + 1) k (connThresholdProb c n)
        rw [hadd] at hqm
        have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := by
          have : (k : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm_le]
          linarith
        have hm_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by linarith
        have hexp_le : Real.exp (-((m + 1 : ℕ) : ℝ) * (connThresholdProb c n : ℝ)) ≤
            Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
          have h1 : (3 / 4 : ℝ) * (Real.log (n : ℝ) + c) ≤
              ((m + 1 : ℕ) : ℝ) * (connThresholdProb c n : ℝ) := by
            rw [hp_eq]
            have hpos' : 0 ≤ (Real.log (n : ℝ) + c) / (n : ℝ) := hp_eq ▸ hp_pos.le
            have := mul_le_mul_of_nonneg_right hm_ge hpos'
            calc (3 / 4 : ℝ) * (Real.log (n : ℝ) + c)
              _ = ((3 / 4 : ℝ) * (n : ℝ)) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by
                field_simp [hn_pos.ne']
              _ ≤ ((m + 1 : ℕ) : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := this
          have heq : Real.exp (-((3 / 4 : ℝ) * (Real.log (n : ℝ) + c))) =
              Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
          exact (Real.exp_le_exp.mpr (by linarith)).trans_eq heq
        have herr : (k : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * (connThresholdProb c n : ℝ)) ≤
            eMinus n := by
          calc (k : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * (connThresholdProb c n : ℝ))
            _ ≤ (2 * (n : ℝ) ^ ((7 : ℝ) / 12)) *
                (Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by gcongr
            _ = 2 * Real.exp (-(3 / 4 : ℝ) * c) *
                ((n : ℝ) ^ ((7 : ℝ) / 12) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
            _ = eMinus n := by
              dsimp only [eMinus]
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        linarith)
      (add_nonneg measureReal_nonneg (by dsimp only [eMinus]; positivity))
    change _ ≤ erConnectedProb n (connThresholdProb c n)
    linarith
  · filter_upwards [eventually_ge_atTop 2, eventually_connThresholdProb_bounds c]
      with n hn ⟨hp_eq, _, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [prob_corePlusRootGraph_connected_eq_tsum]
    have hbound := poisson_le_tsum_of_pw (αPlus n)
      (f := fun m ↦ erConnectedProb (m + 1) (connThresholdProb c n))
      (a := erConnectedProb n (connThresholdProb c n) - ePlus n) (S := SPlus n)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
      (fun m hm ↦ by
        rcases hm with ⟨hn_le, hm_ub⟩
        let k : ℕ := m + 1 - n
        have hadd : n + k = m + 1 := Nat.add_sub_of_le hn_le
        have hqm := erConnectedProb_add_ge_exp n k (connThresholdProb c n)
        rw [hadd] at hqm
        have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := by
          have : (k : ℝ) = ((m + 1 : ℕ) : ℝ) - (n : ℝ) := by rw [Nat.cast_sub hn_le]
          linarith
        have hexp_eq : Real.exp (-(n : ℝ) * (connThresholdProb c n : ℝ)) =
            Real.exp (-c) * (n : ℝ) ^ (-(1 : ℝ)) := by
          rw [hp_eq, show -(n : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) =
            -c + Real.log (n : ℝ) * (-1) by field_simp [hn_pos.ne']; ring,
            Real.exp_add, ← Real.rpow_def_of_pos hn_pos]
        have herr : (k : ℝ) * Real.exp (-(n : ℝ) * (connThresholdProb c n : ℝ)) ≤ ePlus n := by
          rw [hexp_eq]
          calc (k : ℝ) * (Real.exp (-c) * (n : ℝ) ^ (-(1 : ℝ)))
            _ ≤ (2 * (n : ℝ) ^ ((7 : ℝ) / 12)) * (Real.exp (-c) * (n : ℝ) ^ (-(1 : ℝ))) := by
              gcongr
            _ = 2 * Real.exp (-c) * ((n : ℝ) ^ ((7 : ℝ) / 12) * (n : ℝ) ^ (-(1 : ℝ))) := by ring
            _ = ePlus n := by
              dsimp only [ePlus]
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        linarith)
      (by
        have h1 : erConnectedProb n (connThresholdProb c n) ≤ 1 := measureReal_le_one
        have he0 : 0 ≤ ePlus n := by dsimp only [ePlus]; positivity
        linarith)
    change erConnectedProb n (connThresholdProb c n) ≤ _
    linarith

end Papers.arxiv_2211_01828
