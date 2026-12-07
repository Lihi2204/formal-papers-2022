module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.PhaseSpaceWitness

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Formalization Counterexamples on `PhaseSpace (Fin 2)` (`arXiv:2206.07202`)

Constructs concrete 4D `PhaseSpace (Fin 2)` counterexamples establishing sharpness of the
source-paper repairs in Ruzayqat, Chada, and Jasra, *Unbiased Estimation Using Underdamped
Langevin Dynamics* (`arXiv:2206.07202v2`,
`ub_under_damped_06_10.tex`), under standard Lean axioms:

1. Under `(A1)`–`(A4)` without `(A5)`, independent cross-level couplings satisfy `(A1)`–`(A4)` and
   all coupling/faithfulness conditions (`witIndep_couplings_and_assumptionA2`), yet both the
   Appendix A Lemma bounds fail at $n = 0$ (`counterexample_appendix_lemma_without_A5`) and the
   Proposition 3.1 single-term estimator fails $L^2(\mu)$ membership for every positive level
   distribution `p` (`counterexample_prop_main_without_A5`).
2. Under all standing assumptions `(A1)`–`(A4)`, `AssumptionA5Cross`, coupling, faithfulness, and
   geometric meeting tails, choosing distinct initial pairs `(u₀, uTilde₀) = (witPlus, witMinus)` as
   permitted by Algorithm 1's input/Step 2 produces a non-zero single-level and multilevel bias
   `2 / 3 ≠ 0` (`counterexample_alg1_distinct_init_bias`).

## Main declarations

* `Papers.arxiv_2206_07202.witIndepCrossInitKernel`,
  `Papers.arxiv_2206_07202.witIndepFourKernel`,
  `Papers.arxiv_2206_07202.witIndepFourChainLaw`:
  independent cross-level initialization kernel, four-chain coupled kernel, and path law.
* `Papers.arxiv_2206_07202.witIndep_couplings_and_assumptionA2`,
  `Papers.arxiv_2206_07202.counterexample_appendix_lemma_without_A5`,
  `Papers.arxiv_2206_07202.counterexample_prop_main_without_A5`:
  Discrepancy 1 counterexamples refuting Appendix A Lemma and Proposition 3.1 without `(A5)`.
* `Papers.arxiv_2206_07202.witSingleDistinctInitLaw`,
  `Papers.arxiv_2206_07202.counterexample_alg1_distinct_init_bias`:
  Algorithm 1 distinct initial-point bias counterexample (`(u₀, uTilde₀) = (witPlus, witMinus)`).

## Source correspondence

* `ub_under_damped_06_10.tex:611, 876, 882` (Proposition 3.1 `\label{prop:main_prop}` omitting
  `(A5)`, Appendix A Lemma misprinting `(A4)`): Section 1.
* `ub_under_damped_06_10.tex:371, 454, 489-496` (Algorithm 1 `\label{alg:final}` distinct initial
  values `(u_0, \tilde{u}_0)` vs Section 2.4.2 equal-marginal couplings): Section 2.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-- Local `MeasurableSpace` instance on `PhaseSpace ι` keeping `synthInstance` size small. -/
local instance instMeasurableSpacePhaseSpaceErrata {ι : Type*} :
    MeasurableSpace (PhaseSpace ι) :=
  Prod.instMeasurableSpace

private abbrev PS2 := PhaseSpace (Fin 2)
private abbrev TwoU := PS2 × PS2
private abbrev FourU := TwoU × TwoU
private abbrev FourSeq := ℕ → FourU

private lemma tendsto_dyadicStep_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun l : ℕ ↦ dyadicStep l ^ r) atTop (𝓝 0) := by
  have heq : (fun l : ℕ ↦ dyadicStep l ^ r) = fun l ↦ (((2 : ℝ)⁻¹) ^ r) ^ l := by
    ext l; rw [dyadicStep_def, ← inv_pow, ← Real.rpow_natCast ((2 : ℝ)⁻¹) l,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (((2 : ℝ)⁻¹) ^ r) l,
      ← Real.rpow_mul (by norm_num), mul_comm r]
  exact heq ▸ tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hr)

/-! ### 1. Counterexamples under `(A1)`–`(A4)` without `(A5)` -/

section ErratumOneCounterexamples

/-- Independent cross-level initialization kernel $K_l \otimes K_{l-1}$. -/
noncomputable def witIndepCrossInitKernel (l : ℕ) :
    Kernel (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :=
  witKernel l ∥ₖ witKernel (l - 1)

/-- Independent four-chain coupled kernel $\check{K}_l \otimes \check{K}_{l-1}$ satisfying
`(A2)` and all coupling/faithfulness conditions without `(A5)`. -/
noncomputable def witIndepFourKernel (l : ℕ) :
    Kernel ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))
      ((PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
        (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) :=
  witCoupledKernel l ∥ₖ witCoupledKernel (l - 1)

instance instIsMarkovKernelWitIndepCrossInitKernel (l : ℕ) :
    IsMarkovKernel (witIndepCrossInitKernel l) := by
  dsimp [witIndepCrossInitKernel]; infer_instance

instance instIsMarkovKernelWitIndepFourKernel (l : ℕ) :
    IsMarkovKernel (witIndepFourKernel l) := by
  dsimp [witIndepFourKernel]; infer_instance

/-- Independent cross-level four-chain trajectory law `PLevel l`. -/
noncomputable def witIndepFourChainLaw (l : ℕ) :
    Measure (ℕ → (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
      (PhaseSpace (Fin 2) × PhaseSpace (Fin 2))) :=
  markovChainLaw (fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
    (witIndepCrossInitKernel l)) (witIndepFourKernel l)

private instance instIsProbabilityMeasureWitIndepFourChainLaw (l : ℕ) :
    IsProbabilityMeasure (witIndepFourChainLaw l) := by
  dsimp [witIndepFourChainLaw]; infer_instance

/-- Under the independent cross-level construction, `(A1)`–`(A4)` and all coupling and
faithfulness hypotheses hold simultaneously. -/
theorem witIndep_couplings_and_assumptionA2 :
    AssumptionA1 3 witKernel witLevelMeasure witLyapunov ∧
    AssumptionA2 3 witBaseChainLaw witIndepFourKernel ∧
    AssumptionA3 3 witKernel dist ∧
    AssumptionA4 3 witKernel witLevelMeasure witTarget 9 ∧
    (∀ l, 4 ≤ l → ∀ q,
      IsCoupling (witIndepCrossInitKernel l q) (witKernel l q.1) (witKernel (l - 1) q.2)) ∧
    (∀ l, 4 ≤ l → ∀ z, IsCoupling (witIndepFourKernel l z)
      (witCoupledKernel l z.1) (witCoupledKernel (l - 1) z.2)) ∧
    (∀ s, 3 ≤ s → ∀ p, IsCoupling (witCoupledKernel s p) (witKernel s p.1) (witKernel s p.2)) ∧
    (∀ s, 3 ≤ s → ∀ u, witCoupledKernel s (u, u) {p | p.1 ≠ p.2} = 0) :=
  ⟨wit_assumptionA1, wit_assumptionA2_of_fst (fun l _ z ↦ by
      dsimp [witIndepFourKernel]; rw [Kernel.parallelComp_apply, Measure.fst_prod]),
    wit_assumptionA3, wit_assumptionA4,
    fun l _ q ↦ by
      dsimp [witIndepCrossInitKernel]; rw [Kernel.parallelComp_apply]; exact isCoupling_prod _ _,
    fun l _ z ↦ by
      dsimp [witIndepFourKernel]; rw [Kernel.parallelComp_apply]; exact isCoupling_prod _ _,
    fun s _ p ↦ witCoupledKernel_isCoupling s p, fun s _ u ↦ witCoupledKernel_diag s u⟩

private lemma witIndepFourChainLaw_event0_pair {l : ℕ} {A : Set TwoU} (hA : MeasurableSet A) :
    (witIndepFourChainLaw l) {ω | ((ω 0).1.1, (ω 0).2.1) ∈ A} =
      (witKernel l witPlus).prod (witKernel (l - 1) witPlus) A := by
  have hm : Measurable (fun z : FourU ↦ (z.1.1, z.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  change (witIndepFourChainLaw l) ((fun ω : FourSeq ↦ ω 0) ⁻¹' ((fun z : FourU ↦
    (z.1.1, z.2.1)) ⁻¹' A)) = _
  rw [← Measure.map_apply (measurable_pi_apply 0) (hA.preimage hm), witIndepFourChainLaw,
    markovChainLaw_map_eval_zero,
    show ((fun z : FourU ↦ (z.1.1, z.2.1)) ⁻¹' A) = {z : FourU | (z.1.1, z.2.1) ∈ A} from rfl,
    fourChainLaggedInit_dirac_plus_apply_pair _ hA,
    witIndepCrossInitKernel, Kernel.parallelComp_apply]

private lemma witIndepFourChainLaw_event0_ge {l : ℕ} (hl : 4 ≤ l) :
    ENNReal.ofReal (1 / 16) ≤ (witIndepFourChainLaw l)
      {ω | (ω 0).1.1 = witPlus ∧ (ω 0).2.1 = witMinus} := by
  have hA : MeasurableSet ({witPlus} ×ˢ {witMinus} : Set TwoU) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _)
  rw [show {ω : FourSeq | (ω 0).1.1 = witPlus ∧ (ω 0).2.1 = witMinus} =
      {ω | ((ω 0).1.1, (ω 0).2.1) ∈ ({witPlus} ×ˢ {witMinus})} by ext; simp,
    witIndepFourChainLaw_event0_pair hA, Measure.prod_prod]
  exact (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num :
    ENNReal.ofReal (1 / 16) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 4)).trans_le
    (mul_le_mul' (witKernel_ge_quarter_atoms (by omega) witPlus).1
      (witKernel_ge_quarter_atoms (by omega) witPlus).2)

/-- **Appendix A Lemma counterexample without `(A5)`**: under `(A1)`–`(A4)` alone, both the
closeness-ball complement bound (for `fourTupleBall` and `crossLevelBall`) and the
$(2 + \varepsilon)$-moment bound fail at $n = 0$ on `PhaseSpace (Fin 2)` for every choice of
$C, \beta_2, \varepsilon > 0$. -/
theorem counterexample_appendix_lemma_without_A5 :
    AssumptionA1 3 witKernel witLevelMeasure witLyapunov ∧
    AssumptionA2 3 witBaseChainLaw witIndepFourKernel ∧
    AssumptionA3 3 witKernel dist ∧
    AssumptionA4 3 witKernel witLevelMeasure witTarget 9 ∧
    ∀ (C β₂ ε : ℝ), 0 < C → 0 < β₂ → 0 < ε → ∃ l : ℕ, 4 ≤ l ∧
      C * (0 + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) <
        (witIndepFourChainLaw l).real
          {ω | ω 0 ∉ fourTupleBall C (dyadicStep l ^ β₂) dist} ∧
      C * (0 + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) <
        (witIndepFourChainLaw l).real
          {ω | ω 0 ∉ crossLevelBall C (dyadicStep l ^ β₂) dist} ∧
      C * (0 + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) <
        ∫ ω, dist (ω 0).1.1 (ω 0).2.1 ^ (2 + ε) ∂(witIndepFourChainLaw l) := by
  classical
  obtain ⟨hA1, hA2, hA3, hA4, _⟩ := witIndep_couplings_and_assumptionA2
  refine ⟨hA1, hA2, hA3, hA4, fun C β₂ ε hC hβ₂ hε ↦ ?_⟩
  have h1 := ((tendsto_dyadicStep_rpow_zero hβ₂).const_mul C).eventually
    (eventually_lt_nhds (by rw [mul_zero]; norm_num : C * 0 < 2))
  have h2 := ((tendsto_dyadicStep_rpow_zero (mul_pos hβ₂ (half_pos hε))).const_mul C).eventually
    (eventually_lt_nhds (by rw [mul_zero]; norm_num : C * 0 < 1 / 16))
  obtain ⟨l, hl4, hl1, hl2⟩ := ((eventually_ge_atTop 4).and (h1.and h2)).exists
  let E₀ : Set FourSeq := {ω | (ω 0).1.1 = witPlus ∧ (ω 0).2.1 = witMinus}
  have hE₀_m : MeasurableSet E₀ :=
    (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0)))
      measurable_const).inter
    (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 0)))
      measurable_const)
  have hE₀_p : 1 / 16 ≤ (witIndepFourChainLaw l).real E₀ := by
    rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      (witIndepFourChainLaw_event0_ge hl4)
  have hsub_c : E₀ ⊆ {ω | ω 0 ∉ crossLevelBall C (dyadicStep l ^ β₂) dist} := fun ω ⟨h1, h2⟩ hb ↦
    by have := (mem_crossLevelBall_iff.mp hb).1; rw [h1, h2, dist_witPlus_witMinus] at this
       linarith
  have hΔ₁ := Real.rpow_le_rpow_of_exponent_ge (dyadicStep_pos l) (dyadicStep_le_one l)
    (by nlinarith : β₂ * (ε / 2) ≤ β₂ * (2 + ε))
  have hΔ₂ := Real.rpow_le_rpow_of_exponent_ge (dyadicStep_pos l) (dyadicStep_le_one l)
    (by nlinarith : β₂ * (ε / 2) ≤ β₂ * (1 + ε / 2))
  have hcross_lt : C * (0 + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) <
      (witIndepFourChainLaw l).real {ω | ω 0 ∉ crossLevelBall C (dyadicStep l ^ β₂) dist} := by
    have := measureReal_mono (μ := witIndepFourChainLaw l) hsub_c
    have := mul_le_mul_of_nonneg_left hΔ₁ hC.le; linarith
  have hae : ∀ᵐ ω ∂(witIndepFourChainLaw l), (ω 0).1.1 ∈ witAtomSet ∧ (ω 0).2.1 ∈ witAtomSet := by
    rw [ae_iff, show {ω : FourSeq | ¬((ω 0).1.1 ∈ witAtomSet ∧ (ω 0).2.1 ∈ witAtomSet)} =
      {ω | ((ω 0).1.1, (ω 0).2.1) ∈ (witAtomSet ×ˢ witAtomSet)ᶜ} from rfl,
      witIndepFourChainLaw_event0_pair
        (measurableSet_witAtomSet.prod measurableSet_witAtomSet).compl]
    exact le_antisymm ((measure_mono (fun p hp ↦ if h1 : p.1 ∈ witAtomSet then
      Or.inr ⟨trivial, fun h2 ↦ hp ⟨h1, h2⟩⟩ else Or.inl ⟨h1, trivial⟩ :
      (witAtomSet ×ˢ witAtomSet)ᶜ ⊆ (witAtomSetᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ witAtomSetᶜ))).trans
      ((measure_union_le _ _).trans (by simp [Measure.prod_prod, witKernel_atomSet_compl])))
      zero_le
  have hint_m : Measurable (fun ω : FourSeq ↦ dist (ω 0).1.1 (ω 0).2.1 ^ (2 + ε)) :=
    (continuous_dist.measurable.comp ((measurable_fst.comp (measurable_fst.comp
      (measurable_pi_apply 0))).prodMk (measurable_fst.comp (measurable_snd.comp
        (measurable_pi_apply 0))))).pow_const _
  have hint_i := Integrable.of_bound hint_m.aestronglyMeasurable ((2 : ℝ) ^ (2 + ε))
    (hae.mono fun ω ⟨ha, hb⟩ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      exact Real.rpow_le_rpow dist_nonneg (dist_bounds_of_mem_witAtomSet ha hb).1 (by linarith))
  have h1_i := le_trans (setIntegral_mono_on (integrableOn_const (C := (4 : ℝ)))
    hint_i.integrableOn hE₀_m fun ω ⟨h1, h2⟩ ↦ by
      rw [h1, h2, dist_witPlus_witMinus, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    (setIntegral_le_integral (s := E₀) hint_i
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _))
  rw [setIntegral_const, smul_eq_mul] at h1_i
  have := mul_le_mul_of_nonneg_left hΔ₂ hC.le
  exact ⟨l, hl4, hcross_lt.trans_le (measureReal_mono fun _ hω hc ↦
    hω (fourTupleBall_subset_crossLevelBall _ _ _ hc)), hcross_lt, by linarith⟩

private lemma not_memLp_singleTerm_of_sq_lower {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p) {PStar : Measure (ℕ → U × U)}
    [IsProbabilityMeasure PStar] {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))}
    [∀ l, IsProbabilityMeasure (PLevel l)] {φ : U → ℝ} (hφ : Measurable φ) (k : ℕ)
    (hmem0 : MemLp (glynnRheeEstimator φ k (fun n w ↦ (w n).1) (fun n w ↦ (w n).2)) 2 PStar)
    (hmemL : ∀ r : ℕ, MemLp (glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1)
      (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2)) 2
      (PLevel (lStar + (r + 1)))) {c : ℝ} (hc : 0 < c)
    (hsq : ∀ m : ℕ, c ≤ ∫ w, (glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1)
      (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) w) ^ 2
      ∂(PLevel (lStar + (m + 1)))) :
    ¬ MemLp (singleTermEstimator lStar p φ k) 2 (multilevelMeasure p PStar PLevel) := by
  let μ := multilevelMeasure p PStar PLevel
  have _ := hp.isProbabilityMeasure_multilevelMeasure PStar PLevel
  have hp_iff := isPositiveLevelPMF_iff.mp hp
  have hξ : ∀ r : ℕ, MemLp (multilevelIncrement lStar φ k (lStar + r)) 2 μ := fun r ↦ by
    rcases r with _ | m
    · simp only [Nat.add_zero]
      rw [show multilevelIncrement lStar φ k lStar = glynnRheeEstimator φ k (fun n w ↦ (w n).1)
        (fun n w ↦ (w n).2) ∘ (fun ω : MultilevelSampleSpace U ↦ ω.2.1) by ext; simp]
      have hm := hmem0; rw [← multilevelMeasure_map_base hp PStar PLevel] at hm
      exact (memLp_map_measure_iff hm.aestronglyMeasurable
        (measurable_fst.comp measurable_snd).aemeasurable).mp hm
    · let l := lStar + (m + 1)
      rw [show multilevelIncrement lStar φ k l = glynnRheeIncrementEstimator φ k
        (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) ∘
        (fun ω : MultilevelSampleSpace U ↦ ω.2.2 l) by ext; simp [l]]
      have hm := hmemL m; rw [← multilevelMeasure_map_level hp PStar PLevel l] at hm
      exact (memLp_map_measure_iff hm.aestronglyMeasurable
        ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)).aemeasurable).mp hm
  have hindep : ∀ r, IndepFun Prod.fst (multilevelIncrement lStar φ k (lStar + r)) μ := fun r ↦ by
    simpa only [multilevelTimeAvgIncrement_self] using
      indepFun_fst_multilevelTimeAvgIncrement hp PStar PLevel hφ k k (lStar + r)
  rw [singleTermEstimator_def, memLp_rheeGlynnSingleTerm_two_iff measurable_fst
    (multilevelMeasure_real_preimage_fst hp PStar PLevel) hp_iff.2.1 hindep hξ]
  intro hsum
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) c hc
  have hp_le : p (lStar + (N + 1)) ≤ 1 := by
    have h := hp_iff.2.2.summable.le_tsum (N + 1) fun j _ ↦ (hp_iff.2.1 j).le
    rwa [hp_iff.2.2.tsum_eq] at h
  have h1 := hN (N + 1) (by omega); have hpos := hp_iff.2.1 (N + 1); let l := lStar + (N + 1)
  have hmap := multilevelMeasure_map_level hp PStar PLevel l
  have hm_l : Measurable (fun ω : MultilevelSampleSpace U ↦ ω.2.2 l) :=
    (measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)
  let g : (ℕ → (U × U) × (U × U)) → ℝ :=
    glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1)
      (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2)
  have hint_eq : ∫ ω, (multilevelIncrement lStar φ k l ω) ^ 2 ∂μ =
      ∫ w, g w ^ 2 ∂(PLevel l) := by
    rw [show (fun ω : MultilevelSampleSpace U ↦ (multilevelIncrement lStar φ k l ω) ^ 2) =
      fun ω ↦ g (ω.2.2 l) ^ 2 by ext; simp [l, g], ← hmap,
      integral_map hm_l.aemeasurable (hmap ▸ (hmemL N).integrable_sq.aestronglyMeasurable)]
  have h2 := ((le_div_iff₀ hpos).mpr (by simpa using mul_le_of_le_one_right hc.le hp_le)).trans
    (div_le_div_of_nonneg_right (hint_eq ▸ hsq N) hpos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    hpos.le)] at h1; linarith

/-- **Proposition 3.1 counterexample without `(A5)`**: under `(A1)`–`(A4)` alone and for
$\varphi_0 = \mathrm{witTestObs} \in \mathcal{B}_b \cap \mathrm{Lip}_{\mathrm{dist}}$ ($k = 0$),
the single-term estimator `singleTermEstimator 3 p witTestObs 0` fails $L^2(\mu)$ membership for
every positive level distribution `p` satisfying `IsPositiveLevelPMF 3 p`. -/
theorem counterexample_prop_main_without_A5 :
    AssumptionA1 3 witKernel witLevelMeasure witLyapunov ∧
    AssumptionA2 3 witBaseChainLaw witIndepFourKernel ∧
    AssumptionA3 3 witKernel dist ∧
    AssumptionA4 3 witKernel witLevelMeasure witTarget 9 ∧
    IsBoundedLipschitz dist witTestObs ∧
    ∀ p : ℕ → ℝ, IsPositiveLevelPMF 3 p →
      ¬ MemLp (singleTermEstimator 3 p witTestObs 0) 2
        (multilevelMeasure p witBaseChainLaw witIndepFourChainLaw) := by
  obtain ⟨hA1, hA2, hA3, hA4, _⟩ := witIndep_couplings_and_assumptionA2
  refine ⟨hA1, hA2, hA3, hA4, isBoundedLipschitz_witTestObs, fun p hp ↦ ?_⟩
  have hmφ : Measurable witTestObs :=
    (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp isBoundedLipschitz_witTestObs).1).1
  have hmem_base : ∀ (s : ℕ) (_ : 1 ≤ s) (ρ : Measure TwoU) [IsProbabilityMeasure ρ],
      MemLp (glynnRheeEstimator witTestObs 0 (fun n w ↦ (w n).1) (fun n w ↦ (w n).2)) 2
        (markovChainLaw ρ (witCoupledKernel s)) := fun s hs ρ _ ↦
    memLp_glynnRheeEstimator (B := 1) (C := 1) (ρ := 3 / 4) 0
      (fun n ↦ (hmφ.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable)
      (fun n ↦ (hmφ.comp (measurable_snd.comp (measurable_pi_apply n))).aestronglyMeasurable)
      (measurable_coupledMeetingTime (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
        (fun n ↦ measurable_snd.comp (measurable_pi_apply n)))
      (isFaithfulPair_markovChainLaw_of_offDiag_eq_zero ρ (witCoupledKernel_diag s))
      witTestObs_abs_le (by norm_num) (by norm_num) (by norm_num)
      (fun n _ ↦ by simpa using markovChainLaw_witCoupledKernel_tail hs ρ n)
  have hmem_lvl : ∀ l, 4 ≤ l → MemLp (glynnRheeIncrementEstimator witTestObs 0
      (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1)
      (fun n w ↦ (w n).2.2)) 2 (witIndepFourChainLaw l) := fun l hl ↦ by
    let init := fourChainLaggedInit (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
      (witIndepCrossInitKernel l)
    have hmF0 := hmem_base l (by omega) init.fst
    rw [← markovChainLaw_fourChain_map_fst init (witIndepFourKernel l) (witCoupledKernel l)
      (fun z ↦ by dsimp [witIndepFourKernel]; rw [Kernel.parallelComp_apply, Measure.fst_prod])]
      at hmF0
    have hmC0 := hmem_base (l - 1) (by omega) init.snd
    rw [← markovChainLaw_fourChain_map_snd init (witIndepFourKernel l) (witCoupledKernel (l - 1))
      (fun z ↦ by dsimp [witIndepFourKernel]; rw [Kernel.parallelComp_apply, Measure.snd_prod])]
      at hmC0
    exact ((memLp_map_measure_iff hmF0.aestronglyMeasurable (measurable_pi_iff.mpr fun n ↦
      measurable_fst.comp (measurable_pi_apply n)).aemeasurable).mp hmF0).sub
      ((memLp_map_measure_iff hmC0.aestronglyMeasurable (measurable_pi_iff.mpr fun n ↦
        measurable_snd.comp (measurable_pi_apply n)).aemeasurable).mp hmC0)
  refine not_memLp_singleTerm_of_sq_lower hp hmφ 0 (witBaseChainLaw_def ▸ hmem_base 3 (by omega) _)
    (fun m ↦ hmem_lvl (3 + (m + 1)) (by omega)) (c := 1 / 64) (by norm_num) fun m ↦ ?_
  let l := 3 + (m + 1); have hl4 : 4 ≤ l := by omega
  let A₀ : Set FourSeq := {w | (w 0).1.1 = witPlus ∧ (w 0).2.1 = witMinus}
  let D : Set FourU := {z | z.1.1 = z.1.2 ∧ z.2.1 = z.2.2}
  have hA₀_pi : MeasurableSet[Filtration.piLE 0] A₀ :=
    ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)).preimage
      (Filtration.adapted_piLE 0)
  have hD_m : MeasurableSet D :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)).inter (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hE_m := (Filtration.le _ 0 _ hA₀_pi).inter (hD_m.preimage (measurable_pi_apply 1))
  have hE_prob : 1 / 256 ≤ (witIndepFourChainLaw l).real (A₀ ∩ (fun w ↦ w 1) ⁻¹' D) := by
    rw [measureReal_def]; refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
    have hK_ge : ∀ z : FourU, ENNReal.ofReal (1 / 16) ≤ witIndepFourKernel l z D := fun z ↦ by
      rw [witIndepFourKernel, Kernel.parallelComp_apply, show D = {p : TwoU | p.1 = p.2} ×ˢ
          {q : TwoU | q.1 = q.2} by ext ⟨_, _⟩; simp [D], Measure.prod_prod]
      exact (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num :
        ENNReal.ofReal (1 / 16) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 4)).trans_le
        (mul_le_mul' (witCoupledKernel_onDiag_ge_quarter (by omega) z.1)
          (witCoupledKernel_onDiag_ge_quarter (by omega) z.2))
    rw [witIndepFourChainLaw,
      Measure.markovChainLaw_inter_preimage_eval_succ _ (witIndepFourKernel l) 0 hA₀_pi hD_m]
    calc ENNReal.ofReal (1 / 256)
        = ENNReal.ofReal (1 / 16) * ENNReal.ofReal (1 / 16) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 16) * (witIndepFourChainLaw l) A₀ :=
            mul_le_mul_of_nonneg_left (witIndepFourChainLaw_event0_ge hl4) zero_le
      _ = ∫⁻ _ in A₀, ENNReal.ofReal (1 / 16) ∂(markovChainLaw _ (witIndepFourKernel l)) := by
            rw [setLIntegral_const]; rfl
      _ ≤ ∫⁻ ω in A₀, witIndepFourKernel l (ω 0) D ∂(markovChainLaw _ (witIndepFourKernel l)) :=
            setLIntegral_mono' (Filtration.le _ 0 _ hA₀_pi) fun ω _ ↦ hK_ge (ω 0)
  have hcon : EqOn (fun w ↦ (glynnRheeIncrementEstimator witTestObs 0 (fun n w ↦ (w n).1.1)
      (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) w) ^ 2)
      (fun _ ↦ (4 : ℝ)) (A₀ ∩ (fun w ↦ w 1) ⁻¹' D) := fun w ⟨⟨hw01, hw02⟩, hw11, hw12⟩ ↦ by
    have hτF := (coupledMeetingTime_le_natCast_iff
      (X := fun n (w' : FourSeq) ↦ (w' n).1.1) (Y := fun n (w' : FourSeq) ↦ (w' n).1.2)).mpr
      ⟨1, le_rfl, le_rfl, hw11⟩
    have hτC := (coupledMeetingTime_le_natCast_iff
      (X := fun n (w' : FourSeq) ↦ (w' n).2.1) (Y := fun n (w' : FourSeq) ↦ (w' n).2.2)).mpr
      ⟨1, le_rfl, le_rfl, hw12⟩
    dsimp only; rw [glynnRheeIncrementEstimator_def,
      glynnRheeEstimator_of_coupledMeetingTime_le (k := 0) hτF,
      glynnRheeEstimator_of_coupledMeetingTime_le (k := 0) hτC, hw01, hw02,
      witTestObs_atoms.1, witTestObs_atoms.2.1]; norm_num
  have hle_tot := setIntegral_le_integral (s := A₀ ∩ (fun w ↦ w 1) ⁻¹' D)
    (hmem_lvl l hl4).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [setIntegral_congr_fun hE_m hcon, setIntegral_const, smul_eq_mul, mul_comm] at hle_tot
  linarith

end ErratumOneCounterexamples

/-! ### 2. Algorithm 1 Distinct Initial-State Bias Counterexample -/

section Alg1DistinctInitCounterexample

/-- Single-level coupled chain law on `PhaseSpace (Fin 2)` initialized at distinct Algorithm 1
initial states `(u₀, uTilde₀) = (witPlus, witMinus)`. -/
noncomputable def witSingleDistinctInitLaw :
    Measure (ℕ → PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) :=
  markovChainLaw
    (laggedCoupledInit ((Measure.dirac witPlus).prod (Measure.dirac witMinus)) (witKernel 3))
    (witCoupledKernel 3)

private instance instIsProbabilityMeasureWitSingleDistinctInitLaw :
    IsProbabilityMeasure witSingleDistinctInitLaw := by
  dsimp [witSingleDistinctInitLaw]; infer_instance

private lemma map_fst_comp_witCoupled (μ : Measure TwoU) :
    (witCoupledKernel 3 ∘ₘ μ).fst = witKernel 3 ∘ₘ μ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs)
      (witCoupledKernel 3).aemeasurable,
    Measure.bind_apply hs (witKernel 3).aemeasurable, Measure.fst,
    lintegral_map ((witKernel 3).measurable_coe hs) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  rw [← Measure.fst_apply hs, (witCoupledKernel_isCoupling 3 p).fst_eq]

private lemma map_snd_comp_witCoupled (μ : Measure TwoU) :
    (witCoupledKernel 3 ∘ₘ μ).snd = witKernel 3 ∘ₘ μ.snd := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs)
      (witCoupledKernel 3).aemeasurable,
    Measure.bind_apply hs (witKernel 3).aemeasurable, Measure.snd,
    lintegral_map ((witKernel 3).measurable_coe hs) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  rw [← Measure.snd_apply hs, (witCoupledKernel_isCoupling 3 p).snd_eq]

private lemma markovChainLaw_witCoupled_map_fst (ρ : Measure TwoU) (n : ℕ) :
    (markovChainLaw ρ (witCoupledKernel 3)).map (fun ω ↦ (ω n).1) =
      (witKernel 3 ^ n) ∘ₘ ρ.fst := by
  induction n with
  | zero =>
    have hc : (fun ω : ℕ → TwoU ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, pow_zero, Kernel.one_def, Measure.id_comp, Measure.fst]
  | succ n ih =>
    have hc : (fun ω : ℕ → TwoU ↦ (ω (n + 1)).1) = Prod.fst ∘ fun ω ↦ ω (n + 1) := rfl
    have hcn : (fun ω : ℕ → TwoU ↦ (ω n).1) = Prod.fst ∘ fun ω ↦ ω n := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply (n + 1)),
      markovChainLaw_map_eval_succ, ← Measure.fst, map_fst_comp_witCoupled, Measure.fst,
      Measure.map_map measurable_fst (measurable_pi_apply n), ← hcn, ih, Measure.comp_assoc,
      add_comm, Kernel.pow_add, pow_one]

private lemma markovChainLaw_witCoupled_map_snd (ρ : Measure TwoU) (n : ℕ) :
    (markovChainLaw ρ (witCoupledKernel 3)).map (fun ω ↦ (ω n).2) =
      (witKernel 3 ^ n) ∘ₘ ρ.snd := by
  induction n with
  | zero =>
    have hc : (fun ω : ℕ → TwoU ↦ (ω 0).2) = Prod.snd ∘ fun ω ↦ ω 0 := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, pow_zero, Kernel.one_def, Measure.id_comp, Measure.snd]
  | succ n ih =>
    have hc : (fun ω : ℕ → TwoU ↦ (ω (n + 1)).2) = Prod.snd ∘ fun ω ↦ ω (n + 1) := rfl
    have hcn : (fun ω : ℕ → TwoU ↦ (ω n).2) = Prod.snd ∘ fun ω ↦ ω n := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply (n + 1)),
      markovChainLaw_map_eval_succ, ← Measure.snd, map_snd_comp_witCoupled, Measure.snd,
      Measure.map_map measurable_snd (measurable_pi_apply n), ← hcn, ih, Measure.comp_assoc,
      add_comm, Kernel.pow_add, pow_one]

private lemma kernel_bind_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (a : α) : κ ∘ₘ Measure.dirac a = κ a := by
  ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' a (κ.measurable_coe hs)]

private lemma witSingleDistinctInitLaw_integral_fst (n : ℕ) :
    ∫ ω, witTestObs (ω n).1 ∂witSingleDistinctInitLaw = 2 * (1 / 4 : ℝ) ^ n * (1 / 8) := by
  have hm := (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp
    isBoundedLipschitz_witTestObs).1).1
  have hm_n : Measurable (fun ω : ℕ → TwoU ↦ (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hpow : (witKernel 3 ^ n) ∘ₖ witKernel 3 = witKernel 3 ^ (n + 1) := by
    rw [Kernel.pow_add, pow_one]
  rw [← integral_map hm_n.aemeasurable hm.aestronglyMeasurable, witSingleDistinctInitLaw,
    markovChainLaw_witCoupled_map_fst, fst_laggedCoupledInit, Measure.fst_prod,
    Measure.comp_assoc, hpow, kernel_bind_dirac, ← kernelEval_apply,
    kernelEval_pow_witKernel_witTestObs, witTestObs_atoms.1]

private lemma witSingleDistinctInitLaw_integral_snd (m : ℕ) :
    ∫ ω, witTestObs (ω (m + 1)).2 ∂witSingleDistinctInitLaw =
      2 * (1 / 4 : ℝ) ^ m * (-1 / 8) := by
  have hm := (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp
    isBoundedLipschitz_witTestObs).1).1
  have hm_n : Measurable (fun ω : ℕ → TwoU ↦ (ω (m + 1)).2) :=
    measurable_snd.comp (measurable_pi_apply (m + 1))
  rw [← integral_map hm_n.aemeasurable hm.aestronglyMeasurable, witSingleDistinctInitLaw,
    markovChainLaw_witCoupled_map_snd, snd_laggedCoupledInit, Measure.snd_prod,
    kernel_bind_dirac, ← kernelEval_apply, kernelEval_pow_witKernel_witTestObs,
    witTestObs_atoms.2.1]

private lemma measureEval_witTarget_witTestObs : measureEval witTarget witTestObs = 0 := by
  have hm := (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp
    isBoundedLipschitz_witTestObs).1).1
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hi : ∀ u : PS2, Integrable witTestObs ((1 / 2 : ℝ≥0∞) • Measure.dirac u) := fun u ↦
    (integrable_dirac' hm.stronglyMeasurable eNorm_lt_top).smul_measure hne
  rw [measureEval_apply, witTarget_def, integral_add_measure (hi _) (hi _),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    witTestObs_atoms.1, witTestObs_atoms.2.1]
  simp [smul_eq_mul]

/-- **Algorithm 1 distinct initial-point bias counterexample
(`ub_under_damped_06_10.tex:489-496`)**:
when `(u₀, uTilde₀) = (witPlus, witMinus)` are chosen distinctly as permitted by Algorithm 1's
input specification, all standing assumptions `(A1)`–`(A4)`, `AssumptionA5Cross`, coupling,
faithfulness, and `(3 / 4) ^ n` geometric meeting tails hold simultaneously, yet the single-level
estimator has exact expectation `2 / 3 ≠ 0 = measureEval (witLevelMeasure 3) witTestObs` and for
every positive level PMF `p` (`IsPositiveLevelPMF 3 p`) the multilevel single-term estimator
`singleTermEstimator 3 p witTestObs 0` is integrable with non-zero bias `2 / 3 ≠ 0` relative to
`measureEval witTarget witTestObs = 0`. -/
theorem counterexample_alg1_distinct_init_bias :
    AssumptionA1 3 witKernel witLevelMeasure witLyapunov ∧
    AssumptionA2 3 witSingleDistinctInitLaw witFourCoupledKernel ∧
    AssumptionA3 3 witKernel dist ∧
    AssumptionA4 3 witKernel witLevelMeasure witTarget 9 ∧
    AssumptionA5Cross 3 witFourChainLaw dist witLyapunov 3 1 ∧
    IsBoundedLipschitz dist witTestObs ∧
    IsFaithfulPair (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) witSingleDistinctInitLaw ∧
    measureEval (witLevelMeasure 3) witTestObs = 0 ∧
    measureEval witTarget witTestObs = 0 ∧
    ∫ ω, glynnRheeEstimator witTestObs 0 (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω
        ∂witSingleDistinctInitLaw = 2 / 3 ∧
    estimatorBias (glynnRheeEstimator witTestObs 0 (fun n w ↦ (w n).1) (fun n w ↦ (w n).2))
        (measureEval (witLevelMeasure 3) witTestObs) witSingleDistinctInitLaw ≠ 0 ∧
    ∀ p : ℕ → ℝ, IsPositiveLevelPMF 3 p →
      let μ := multilevelMeasure p witSingleDistinctInitLaw witFourChainLaw
      Integrable (singleTermEstimator 3 p witTestObs 0) μ ∧
      ∫ ω, singleTermEstimator 3 p witTestObs 0 ω ∂μ = 2 / 3 ∧
      estimatorBias (singleTermEstimator 3 p witTestObs 0)
        (measureEval witTarget witTestObs) μ ≠ 0 := by
  have hmφ : Measurable witTestObs :=
    (isBoundedMeasurable_iff.mp (isBoundedLipschitz_iff.mp isBoundedLipschitz_witTestObs).1).1
  let P := witSingleDistinctInitLaw
  let X : ℕ → (ℕ → TwoU) → PS2 := fun n w ↦ (w n).1
  let Y : ℕ → (ℕ → TwoU) → PS2 := fun n w ↦ (w n).2
  have hA2_base : AssumptionA2 3 witBaseChainLaw witFourCoupledKernel :=
    wit_assumptionA2_of_fst fun l _ z ↦ (witFourCoupledKernel_isCoupling l z).fst_eq
  have hA2 : AssumptionA2 3 witSingleDistinctInitLaw witFourCoupledKernel := by
    refine ⟨1, 3 / 4, zero_lt_one, by norm_num, by norm_num, fun n _ ↦ ?_,
      fun l n hl hn z ↦ ?_⟩
    · simpa [witSingleDistinctInitLaw] using
        markovChainLaw_witCoupledKernel_tail (by norm_num) _ n
    · have hm : Measurable (fun (ω : FourSeq) m ↦ (ω m).1) :=
        measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)
      have hS : MeasurableSet {w : ℕ → TwoU | (n : ℕ∞) <
          coupledMeetingTime (fun m w' ↦ (w' m).1) (fun m w' ↦ (w' m).2) w} :=
        measurableSet_natCast_lt_coupledMeetingTime (measurable_coupledMeetingTime
          (fun m ↦ measurable_fst.comp (measurable_pi_apply m))
          (fun m ↦ measurable_snd.comp (measurable_pi_apply m))) n
      rw [show {ω : FourSeq | (n : ℕ∞) < coupledMeetingTime (fun m ω' ↦ (ω' m).1.1)
            (fun m ω' ↦ (ω' m).1.2) ω} = (fun ω m ↦ (ω m).1) ⁻¹'
          {w : ℕ → TwoU | (n : ℕ∞) < coupledMeetingTime (fun m w' ↦ (w' m).1)
            (fun m w' ↦ (w' m).2) w} from rfl,
        ← map_measureReal_apply hm hS, markovChainLaw_fourChain_map_fst (Measure.dirac z)
          (witFourCoupledKernel l) (witCoupledKernel l)
          (fun z' ↦ (witFourCoupledKernel_isCoupling l z').fst_eq),
        Measure.fst, Measure.map_dirac' measurable_fst z]
      simpa [one_mul] using
        markovChainLaw_witCoupledKernel_tail (by omega : 1 ≤ l) (Measure.dirac z.1) n
  have hfaith : IsFaithfulPair X Y P :=
    isFaithfulPair_markovChainLaw_of_offDiag_eq_zero _ (witCoupledKernel_diag 3)
  have hτ : Measurable (coupledMeetingTime X Y) :=
    measurable_coupledMeetingTime (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
      (fun n ↦ measurable_snd.comp (measurable_pi_apply n))
  have htail : ∀ n : ℕ, 1 ≤ n →
      P.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ 1 * (3 / 4 : ℝ) ^ n := fun n _ ↦ by
    simpa [P, witSingleDistinctInitLaw] using
      markovChainLaw_witCoupledKernel_tail (by norm_num) _ n
  have hfin : ∀ᵐ ω ∂P, coupledMeetingTime X Y ω < ⊤ :=
    ae_coupledMeetingTime_lt_top_of_geom_tail hτ (by norm_num) (by norm_num) htail
  have hmem_est : MemLp (glynnRheeEstimator witTestObs 0 X Y) 2 P :=
    memLp_glynnRheeEstimator (B := 1) (C := 1) (ρ := 3 / 4) 0
      (fun n ↦ (hmφ.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable)
      (fun n ↦ (hmφ.comp (measurable_snd.comp (measurable_pi_apply n))).aestronglyMeasurable)
      hτ hfaith witTestObs_abs_le (by norm_num) (by norm_num) (by norm_num) htail
  have hX_int : ∀ n, Integrable (fun ω ↦ witTestObs (X n ω)) P := fun n ↦
    (MemLp.of_bound (hmφ.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦
        (Real.norm_eq_abs _).trans_le (witTestObs_abs_le _))).integrable one_le_two
  have hY_int : ∀ n, Integrable (fun ω ↦ witTestObs (Y n ω)) P := fun n ↦
    (MemLp.of_bound (hmφ.comp (measurable_snd.comp (measurable_pi_apply n))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦
        (Real.norm_eq_abs _).trans_le (witTestObs_abs_le _))).integrable one_le_two
  let F : ℕ → (ℕ → TwoU) → ℝ := fun m ω ↦
    {ω' | ((1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}.indicator
      (fun ω' ↦ witTestObs (X (1 + m) ω') - witTestObs (Y (1 + m) ω')) ω
  have hS_meas : ∀ m, MeasurableSet {ω' | ((1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'} :=
    fun m ↦ measurableSet_natCast_lt_coupledMeetingTime hτ (1 + m)
  have hF_int : ∀ m, Integrable (F m) P := fun m ↦
    ((hX_int (1 + m)).sub (hY_int (1 + m))).indicator (hS_meas m)
  have hF_norm_le : ∀ m, ∫ ω, ‖F m ω‖ ∂P ≤ 2 * (3 / 4 : ℝ) ^ (1 + m) := fun m ↦ by
    have hpt : ∀ ω, ‖F m ω‖ ≤
        {ω' | ((1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}.indicator (fun _ ↦ (2 : ℝ)) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ {ω' | ((1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}
        · simp only [F, indicator_of_mem hω, Real.norm_eq_abs]
          have h1 := witTestObs_abs_le (X (1 + m) ω)
          have h2 := witTestObs_abs_le (Y (1 + m) ω)
          exact (abs_sub _ _).trans (by linarith)
        · dsimp only [F]; rw [indicator_of_notMem hω, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ zero_le_two) _
    refine (integral_mono (hF_int m).norm ((integrable_const (2 : ℝ)).indicator (hS_meas m))
      hpt).trans ?_
    rw [integral_indicator (hS_meas m), setIntegral_const, smul_eq_mul, mul_comm]
    have ht := htail (1 + m) (by omega); rw [one_mul] at ht
    exact mul_le_mul_of_nonneg_left ht zero_le_two
  have hF_sum_norm : Summable fun m ↦ ∫ ω, ‖F m ω‖ ∂P :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
      (by simpa [pow_add, mul_assoc] using (summable_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left (2 * (3 / 4 : ℝ)))
  have hF_ae : ∀ m, F m =ᵐ[P] fun ω ↦ witTestObs (X (1 + m) ω) - witTestObs (Y (1 + m) ω) :=
    fun m ↦ hfaith.mono fun ω hω ↦ by
      dsimp only [F]
      by_cases hlt : ω ∈ {ω' | ((1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}
      · rw [indicator_of_mem hlt]
      · rw [indicator_of_notMem hlt, hω (1 + m) (le_of_not_gt hlt), sub_self]
  have hF_term : ∀ m, ∫ ω, F m ω ∂P = (5 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [integral_congr_ae (hF_ae m), integral_sub (hX_int (1 + m)) (hY_int (1 + m)),
      show (1 + m : ℕ) = m + 1 by omega, witSingleDistinctInitLaw_integral_fst (m + 1),
      witSingleDistinctInitLaw_integral_snd m]
    ring
  have hdiff_eq :
      ∫ ω, (glynnRheeEstimator witTestObs 0 X Y ω - witTestObs (X 0 ω)) ∂P = 5 / 12 := by
    have hae := (ae_hasSum_glynnRheeEstimator (φ := witTestObs) 0 hfaith hfin).mono fun ω hω ↦
      hω.tsum_eq.symm
    change (fun ω ↦ glynnRheeEstimator witTestObs 0 X Y ω - witTestObs (X 0 ω)) =ᵐ[P]
      fun ω ↦ ∑' m, F m ω at hae
    rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
    simp_rw [hF_term, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)]
    norm_num
  have hsingle_eq : ∫ ω, glynnRheeEstimator witTestObs 0 X Y ω ∂P = 2 / 3 := by
    have h0 := witSingleDistinctInitLaw_integral_fst 0
    simp only [pow_zero] at h0
    rw [integral_sub (hmem_est.integrable one_le_two) (hX_int 0)] at hdiff_eq
    change _ - ∫ ω, witTestObs (ω 0).1 ∂witSingleDistinctInitLaw = 5 / 12 at hdiff_eq
    linarith
  have hsingle_bias :
      estimatorBias (glynnRheeEstimator witTestObs 0 X Y)
        (measureEval (witLevelMeasure 3) witTestObs) P ≠ 0 := by
    rw [estimatorBias_apply, hsingle_eq, measureEval_witLevelMeasure_witTestObs 3]; norm_num
  refine ⟨wit_assumptionA1, hA2, wit_assumptionA3, wit_assumptionA4,
    witFourChainLaw_assumptionA5Cross, isBoundedLipschitz_witTestObs, hfaith,
    measureEval_witLevelMeasure_witTestObs 3, measureEval_witTarget_witTestObs, hsingle_eq,
    hsingle_bias, fun p hp ↦ ?_⟩
  let μ := multilevelMeasure p P witFourChainLaw
  let μ_good := multilevelMeasure p witBaseChainLaw witFourChainLaw
  have _ := hp.isProbabilityMeasure_multilevelMeasure P witFourChainLaw
  have _ := hp.isProbabilityMeasure_multilevelMeasure witBaseChainLaw witFourChainLaw
  have hp_iff := isPositiveLevelPMF_iff.mp hp
  have hdirac_prod : (Measure.dirac witPlus).prod (Measure.dirac witPlus) =
      Measure.dirac (witPlus, witPlus) := by
    rw [Measure.dirac_prod, Measure.map_dirac' measurable_prodMk_left]
  have hdirac_pair : (Measure.dirac (witPlus, witPlus)).prod (Measure.dirac (witPlus, witPlus)) =
      Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)) := by
    rw [Measure.dirac_prod, Measure.map_dirac' measurable_prodMk_left]
  have hνPair : ∀ l, 4 ≤ l →
      IsCoupling (Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
        ((Measure.dirac witPlus).prod (Measure.dirac witPlus))
        ((Measure.dirac witPlus).prod (Measure.dirac witPlus)) := fun _ _ ↦ by
    rw [← hdirac_pair, ← hdirac_prod]
    exact isCoupling_prod _ _
  have hν_mom : ∃ M₀ : ℝ, ∀ s, 3 ≤ s →
      Integrable witLyapunov (Measure.dirac witPlus) ∧
      ∫ u, witLyapunov u ∂(Measure.dirac witPlus) ≤ M₀ := by
    have hmV : Measurable witLyapunov := (isLyapunovFun_iff.mp wit_assumptionA1.isLyapunov).1
    refine ⟨witLyapunov witPlus, fun _ _ ↦ ⟨?_, ?_⟩⟩
    · rw [← Measure.map_dirac' (f := fun _ : Unit ↦ witPlus) measurable_const (),
        integrable_map_measure hmV.aestronglyMeasurable measurable_const.aemeasurable]
      exact integrable_const _
    · rw [← Measure.map_dirac' (f := fun _ : Unit ↦ witPlus) measurable_const (),
        integral_map measurable_const.aemeasurable hmV.aestronglyMeasurable]
      simp
  obtain ⟨C_inc, hC_inc, _, hinc_good⟩ :=
    multilevelIncrement_telescoping_and_secondMoment (lStar := 3)
      (ν := fun _ ↦ Measure.dirac witPlus)
      (νCheck := fun _ ↦ (Measure.dirac witPlus).prod (Measure.dirac witPlus))
      (νCheckPair := fun _ ↦ Measure.dirac ((witPlus, witPlus), (witPlus, witPlus)))
      wit_assumptionA1 hA2_base wit_assumptionA3 wit_assumptionA4
      witFourChainLaw_assumptionA5Cross
      (by rw [witBaseChainLaw_def, hdirac_prod]) (fun l _ ↦ witFourChainLaw_def l)
      (fun _ _ ↦ isCoupling_prod _ _) hνPair
      (fun l _ q ↦ witCrossInitKernel_isCoupling l q)
      (fun s _ p ↦ witCoupledKernel_isCoupling s p) (fun s _ u ↦ witCoupledKernel_diag s u)
      (fun l _ z ↦ witFourCoupledKernel_isCoupling l z) hν_mom
      isBoundedLipschitz_witTestObs 0
  obtain ⟨_, _, hmem_good⟩ := hinc_good p hp
  let ξ : ℕ → MultilevelSampleSpace PS2 → ℝ := multilevelIncrement 3 witTestObs 0
  have hindep : ∀ r, IndepFun Prod.fst (ξ (3 + r)) μ := fun r ↦ by
    simpa only [multilevelTimeAvgIncrement_self] using
      indepFun_fst_multilevelTimeAvgIncrement hp P witFourChainLaw hmφ 0 0 (3 + r)
  have hmem0 : MemLp (ξ 3) 2 μ := by
    rw [show ξ 3 = glynnRheeEstimator witTestObs 0 X Y ∘
      (fun ω : MultilevelSampleSpace PS2 ↦ ω.2.1) by ext; simp [ξ, X, Y]]
    have hm := hmem_est; rw [← multilevelMeasure_map_base hp P witFourChainLaw] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mp hm
  have hint0_eq : ∫ ω, ξ 3 ω ∂μ = 2 / 3 := by
    rw [show ξ 3 = fun ω ↦ glynnRheeEstimator witTestObs 0 X Y ω.2.1 by ext; simp [ξ, X, Y],
      ← hsingle_eq, ← multilevelMeasure_map_base hp P witFourChainLaw]
    exact (integral_map (measurable_fst.comp measurable_snd).aemeasurable
      ((multilevelMeasure_map_base hp P witFourChainLaw).symm ▸
        hmem_est.aestronglyMeasurable)).symm
  have hsucc : ∀ m : ℕ, MemLp (ξ (3 + (m + 1))) 2 μ ∧ ∫ ω, ξ (3 + (m + 1)) ω ∂μ = 0 ∧
      ∫ ω, |ξ (3 + (m + 1)) ω| ∂μ ≤ Real.sqrt C_inc * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    let l := 3 + (m + 1)
    let g : FourSeq → ℝ := glynnRheeIncrementEstimator witTestObs 0
      (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2)
    have hm_l : Measurable (fun ω : MultilevelSampleSpace PS2 ↦ ω.2.2 l) :=
      (measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)
    have heq_l : ξ l = g ∘ (fun ω : MultilevelSampleSpace PS2 ↦ ω.2.2 l) := by ext; simp [ξ, l, g]
    obtain ⟨hmem_g, hsq_g⟩ := hmem_good (m + 1)
    have hmem_g' : MemLp (ξ l) 2 μ_good := hmem_g
    have hg_meas : Measurable g := by
      let XF4 : ℕ → FourSeq → PS2 := fun n w ↦ (w n).1.1
      let YF4 : ℕ → FourSeq → PS2 := fun n w ↦ (w n).1.2
      let XC4 : ℕ → FourSeq → PS2 := fun n w ↦ (w n).2.1
      let YC4 : ℕ → FourSeq → PS2 := fun n w ↦ (w n).2.2
      have hm_c : ∀ n, Measurable (XF4 n) ∧ Measurable (YF4 n) ∧
          Measurable (XC4 n) ∧ Measurable (YC4 n) := fun n ↦
        ⟨measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)),
          measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n)),
          measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n)),
          measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))⟩
      have hmF := measurable_glynnRheeEstimator (φ := witTestObs) (k := 0)
        (fun n ↦ hmφ.comp (hm_c n).1) (fun n ↦ hmφ.comp (hm_c n).2.1)
        (measurable_coupledMeetingTime (fun n ↦ (hm_c n).1) (fun n ↦ (hm_c n).2.1))
      have hmC := measurable_glynnRheeEstimator (φ := witTestObs) (k := 0)
        (fun n ↦ hmφ.comp (hm_c n).2.2.1) (fun n ↦ hmφ.comp (hm_c n).2.2.2)
        (measurable_coupledMeetingTime (fun n ↦ (hm_c n).2.2.1) (fun n ↦ (hm_c n).2.2.2))
      change Measurable (glynnRheeIncrementEstimator witTestObs 0 XF4 YF4 XC4 YC4)
      rw [funext (glynnRheeIncrementEstimator_def witTestObs 0 XF4 YF4 XC4 YC4)]
      exact hmF.sub hmC
    have hmem_law : MemLp g 2 (witFourChainLaw l) := by
      rw [← multilevelMeasure_map_level hp witBaseChainLaw witFourChainLaw l]
      exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hm_l.aemeasurable).mpr
        (by simpa [← heq_l] using hmem_g')
    have hmem_μ : MemLp (ξ l) 2 μ := by
      rw [heq_l]; have hm := hmem_law
      rw [← multilevelMeasure_map_level hp P witFourChainLaw l] at hm
      exact (memLp_map_measure_iff hm.aestronglyMeasurable hm_l.aemeasurable).mp hm
    have hgm_μ : AEStronglyMeasurable g (μ.map (fun ω ↦ ω.2.2 l)) :=
      (multilevelMeasure_map_level hp P witFourChainLaw l).symm ▸ hmem_law.aestronglyMeasurable
    have hgm_good : AEStronglyMeasurable g (μ_good.map (fun ω ↦ ω.2.2 l)) :=
      (multilevelMeasure_map_level hp witBaseChainLaw witFourChainLaw l).symm ▸
        hmem_law.aestronglyMeasurable
    have heq_int : ∫ ω, ξ l ω ∂μ = ∫ ω, ξ l ω ∂μ_good := by
      rw [show (fun ω ↦ ξ l ω) = fun ω ↦ g (ω.2.2 l) by ext ω; exact congrFun heq_l ω,
        ← integral_map hm_l.aemeasurable hgm_μ,
        multilevelMeasure_map_level hp P witFourChainLaw l,
        ← multilevelMeasure_map_level hp witBaseChainLaw witFourChainLaw l,
        integral_map hm_l.aemeasurable hgm_good]
    have hint_good : ∫ ω, ξ l ω ∂μ_good = 0 := by
      have h := (hinc_good p hp).2.1 m
      rw [measureEval_witLevelMeasure_witTestObs, measureEval_witLevelMeasure_witTestObs,
        sub_self] at h
      simpa [ξ, l, Nat.add_assoc] using h
    have heq_sq : ∫ ω, (ξ l ω) ^ 2 ∂μ = ∫ ω, (ξ l ω) ^ 2 ∂μ_good := by
      have hsq_law : AEStronglyMeasurable (fun w ↦ g w ^ 2) (witFourChainLaw l) :=
        (hmem_law.integrable_sq).aestronglyMeasurable
      have hsq_μ : AEStronglyMeasurable (fun w ↦ g w ^ 2) (μ.map (fun ω ↦ ω.2.2 l)) :=
        (multilevelMeasure_map_level hp P witFourChainLaw l).symm ▸ hsq_law
      have hsq_good : AEStronglyMeasurable (fun w ↦ g w ^ 2) (μ_good.map (fun ω ↦ ω.2.2 l)) :=
        (multilevelMeasure_map_level hp witBaseChainLaw witFourChainLaw l).symm ▸ hsq_law
      rw [show (fun ω : MultilevelSampleSpace PS2 ↦ (ξ l ω) ^ 2) =
          fun ω ↦ g (ω.2.2 l) ^ 2 by ext ω; exact congrArg (· ^ 2) (congrFun heq_l ω),
        ← integral_map hm_l.aemeasurable hsq_μ,
        multilevelMeasure_map_level hp P witFourChainLaw l,
        ← multilevelMeasure_map_level hp witBaseChainLaw witFourChainLaw l,
        integral_map hm_l.aemeasurable hsq_good]
    have hvar_nn : 0 ≤ variance (|ξ l|) μ := variance_nonneg _ _
    rw [variance_eq_sub hmem_μ.abs] at hvar_nn
    simp only [Pi.abs_apply, Pi.pow_apply, sq_abs] at hvar_nn
    have hbase_le : ((2 : ℝ) ^ (-(3 + (m + 1) : ℤ))) ^ (2 * min (9 : ℝ) (3 / 2)) ≤
        (1 / 4 : ℝ) ^ (m + 1) := by
      have h2eq : (2 * min (9 : ℝ) (3 / 2) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h2eq, Real.rpow_natCast]
      have hz : (2 : ℝ) ^ (-(3 + (m + 1) : ℤ)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [show (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      have h3 := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) hz 3
      refine h3.trans ?_
      rw [← pow_mul, mul_comm (m + 1) 3, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ^ 3 ≤ 1 / 4) (m + 1)
    have hsq_le : (∫ ω, |ξ l ω| ∂μ) ^ 2 ≤
        (Real.sqrt C_inc * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 := by
      have h1 := (sub_nonneg.mp hvar_nn).trans (heq_sq ▸ hsq_g)
      refine h1.trans ((mul_le_mul_of_nonneg_left hbase_le hC_inc.le).trans_eq ?_)
      rw [mul_pow, Real.sq_sqrt hC_inc.le, ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
    have habs_le : |∫ ω, |ξ l ω| ∂μ| ≤ |Real.sqrt C_inc * (1 / 2 : ℝ) ^ (m + 1)| :=
      sq_le_sq.mp hsq_le
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      abs_of_nonneg (by positivity)] at habs_le
    exact ⟨hmem_μ, heq_int.trans hint_good, habs_le⟩
  have hξ_int : ∀ r, Integrable (ξ (3 + r)) μ := fun r ↦ by
    rcases r with _ | m
    · exact hmem0.integrable one_le_two
    · exact (hsucc m).1.integrable one_le_two
  have hfact : ∀ r, ∫ ω in Prod.fst ⁻¹' {3 + r}, ξ (3 + r) ω ∂μ =
      p (3 + r) * ∫ ω, ξ (3 + r) ω ∂μ := fun r ↦ by
    rw [(hindep r).setIntegral_preimage_singleton_eq measurable_fst
      (hξ_int r).aestronglyMeasurable, multilevelMeasure_real_preimage_fst hp P witFourChainLaw]
  have hfact_abs : ∀ r, ∫ ω in Prod.fst ⁻¹' {3 + r}, |ξ (3 + r) ω| ∂μ =
      p (3 + r) * ∫ ω, |ξ (3 + r) ω| ∂μ := fun r ↦ by
    simpa [μ, Function.comp_def, multilevelMeasure_real_preimage_fst hp P witFourChainLaw] using
      ((hindep r).comp measurable_id continuous_abs.measurable).setIntegral_preimage_singleton_eq
        measurable_fst (hξ_int r).abs.aestronglyMeasurable (3 + r)
  have hsum_abs : Summable fun r ↦ ∫ ω, |ξ (3 + r) ω| ∂μ := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun m ↦ (hsucc m).2.2) (by
        simpa [pow_succ', mul_left_comm, mul_assoc] using
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).mul_left (Real.sqrt C_inc * (1 / 2 : ℝ)))
  have hsum_int : Summable fun r ↦ ∫ ω, ξ (3 + r) ω ∂μ :=
    Summable.of_norm_bounded hsum_abs fun r ↦ by
      simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs
  have hint_est : Integrable (singleTermEstimator 3 p witTestObs 0) μ := by
    rw [singleTermEstimator_def]
    exact integrable_rheeGlynnSingleTerm measurable_fst hp_iff.2.1 hξ_int hfact_abs hsum_abs
  have hint_eq : ∫ ω, singleTermEstimator 3 p witTestObs 0 ω ∂μ = 2 / 3 := by
    have h0m : ∀ m, ∫ ω, ξ (3 + (m + 1)) ω ∂μ = 0 := fun m ↦ (hsucc m).2.1
    rw [singleTermEstimator_def, integral_rheeGlynnSingleTerm_eq_tsum measurable_fst hp_iff.2.1
      hξ_int hfact hfact_abs hsum_abs, hsum_int.tsum_eq_zero_add]
    simp_rw [Nat.add_zero, hint0_eq, h0m, tsum_zero, add_zero]
  dsimp only
  refine ⟨hint_est, hint_eq, ?_⟩
  rw [estimatorBias_apply, hint_eq, measureEval_witTarget_witTestObs]; norm_num

end Alg1DistinctInitCounterexample

end Papers.arxiv_2206_07202
