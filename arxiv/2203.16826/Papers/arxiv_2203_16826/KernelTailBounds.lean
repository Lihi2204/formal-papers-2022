module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v1), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16826.MarkovDynamics

import Mathlib.Probability.Kernel.Composition.Comp
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Kernel-Power Channel Marginals, Sub-Markov Failure Recursion, and Cesàro Tail Bounds

This module provides multi-step Markov kernel channel marginals, sub-Markov failure-step
recursions, and Cesàro `limsup` tail lower bounds for the multi-sensor remote state estimation
system of Wanchun Liu, Daniel E. Quevedo, Branka Vucetic, and Yonghui Li, *"Stability Conditions
for Remote State Estimation of Multiple Systems over Semi-Markov Fading Channels"*
(`arXiv:2203.16826v1`), proved under standard Lean axioms:

1. **Kernel-power channel marginals and AoI invariance**: `kernel_pow_lintegral_snd`,
   `currentCSIKernel_pow_lintegral_channel`, `delayedCSIKernel_pow_lintegral_channel`,
   `currentCSIKernel_pow_apply_one_le_aoi`, and `delayedCSIKernel_pow_apply_one_le_aoi`.
2. **Sub-Markov failure-step recursion and Chapman–Kolmogorov tail bounds**:
   `indicator_mul_iter_stepFail_le_kernel_pow` and
   `lintegral_le_markovChainLaw_add_of_stepFail`.
3. **Cesàro tail-sum `limsup` lower bound**: `ofReal_sum_le_limsup_of_eventually_ge`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

section KernelPowerAndTailBounds

private theorem measurable_set_le_aoiCoord {N M_tilde : Type*} [MeasurableSpace M_tilde]
    (n : N) (k : ℕ) :
    MeasurableSet {p : (N → ℕ) × M_tilde | k ≤ p.1 n} :=
  (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m})).preimage
    ((measurable_pi_apply n).comp measurable_fst)

private theorem map_markovChainLaw_dirac {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (p₀ : α) (s : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac p₀) κ).map (fun ω ↦ ω s) =
      (κ ^ s) p₀ := by
  rw [MeasureTheory.Measure.markovChainLaw_map_eval]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_dirac' _ (Kernel.measurable_coe _ hA)]

private theorem ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hmeas : MeasurableSet s)
    (hs : μ s = 1) :
    ∀ᵐ x ∂μ, x ∈ s := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hmeas).mpr hs

/-- For any Markov kernel `κ` on `(N → ℕ) × M_tilde`, the `s`-step transition measure `(κ ^ s) p₀`
has the same channel-marginal Lebesgue integral as time `s` under
`markovChainLaw (Measure.dirac p₀) κ`. -/
theorem kernel_pow_lintegral_snd {N M_tilde : Type*}
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (p₀ : (N → ℕ) × M_tilde) (s : ℕ) (f : M_tilde → ℝ≥0∞) :
    ∫⁻ p, f p.2 ∂((κ ^ s) p₀) =
      ∫⁻ ω, f (ω s).2 ∂(TauCeti.Probability.markovChainLaw (Measure.dirac p₀) κ) := by
  have hf : Measurable (fun p : (N → ℕ) × M_tilde ↦ f p.2) :=
    Measurable.of_discrete.comp measurable_snd
  rw [← map_markovChainLaw_dirac κ p₀ s,
    MeasureTheory.lintegral_map hf (measurable_pi_apply s)]

/-- Under `currentCSIKernel`, the `s`-step transition measure `(κ ^ s) (ϕ₀, h₀)` has
channel marginal `(M_mat ^ s) h₀ i`. -/
theorem currentCSIKernel_pow_lintegral_channel {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (s : ℕ) (f : M_tilde → ℝ≥0∞) :
    let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
      isMarkovKernel_currentCSIKernel π hd hM
    ∫⁻ p, f p.2 ∂(((currentCSIKernel d M_mat π) ^ s) (ϕ₀, h₀)) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ s) h₀ i) * f i := by
  dsimp only
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  rw [kernel_pow_lintegral_snd, ← currentCSILaw_def d M_mat π hd hM ϕ₀ h₀]
  exact currentCSILaw_lintegral_channel d M_mat π hd hM ϕ₀ h₀ s f

/-- Under `delayedCSIKernel`, the `s`-step transition measure `(κ ^ s) (ϕ₀, h₀)` has
channel marginal `(M_mat ^ s) h₀ i`. -/
theorem delayedCSIKernel_pow_lintegral_channel {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (s : ℕ) (f : M_tilde → ℝ≥0∞) :
    let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
      isMarkovKernel_delayedCSIKernel π hd hM
    ∫⁻ p, f p.2 ∂(((delayedCSIKernel d M_mat π) ^ s) (ϕ₀, h₀)) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ s) h₀ i) * f i := by
  dsimp only
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  rw [kernel_pow_lintegral_snd, ← delayedCSILaw_def d M_mat π hd hM ϕ₀ h₀]
  exact delayedCSILaw_lintegral_channel d M_mat π hd hM ϕ₀ h₀ s f

/-- Under `currentCSIKernel`, at any step `s : ℕ` when `∀ n, 1 ≤ ϕ₀ n`,
`((κ ^ s) (ϕ₀, h₀)) {p | 1 ≤ p.1 n} = 1`. -/
theorem currentCSIKernel_pow_apply_one_le_aoi {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) (s : ℕ) (n : N) :
    let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
      isMarkovKernel_currentCSIKernel π hd hM
    ((currentCSIKernel d M_mat π ^ s) (ϕ₀, h₀)) {p | 1 ≤ p.1 n} = 1 := by
  dsimp only
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  have hmeas_set : MeasurableSet {p : (N → ℕ) × M_tilde | 1 ≤ p.1 n} :=
    measurable_set_le_aoiCoord n 1
  have hmeas_eval : Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω s) := measurable_pi_apply s
  rw [← map_markovChainLaw_dirac (currentCSIKernel d M_mat π) (ϕ₀, h₀) s,
    Measure.map_apply hmeas_eval hmeas_set, ← prob_compl_eq_zero_iff (hmeas_eval hmeas_set)]
  have hcompl : ((fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω s) ⁻¹' {p | 1 ≤ p.1 n})ᶜ =
      {ω : ℕ → (N → ℕ) × M_tilde | ¬ (1 ≤ (ω s).1 n)} := rfl
  rw [hcompl, ← ae_iff, ← currentCSILaw_def d M_mat π hd hM ϕ₀ h₀]
  filter_upwards [currentCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ s] with ω hω
  exact (hω n).1 (hϕ₀ n)

/-- Under `delayedCSIKernel`, at any step `s : ℕ` when `∀ n, 1 ≤ ϕ₀ n`,
`((κ ^ s) (ϕ₀, h₀)) {p | 1 ≤ p.1 n} = 1`. -/
theorem delayedCSIKernel_pow_apply_one_le_aoi {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) (s : ℕ) (n : N) :
    let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
      isMarkovKernel_delayedCSIKernel π hd hM
    ((delayedCSIKernel d M_mat π ^ s) (ϕ₀, h₀)) {p | 1 ≤ p.1 n} = 1 := by
  dsimp only
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  have hmeas_set : MeasurableSet {p : (N → ℕ) × M_tilde | 1 ≤ p.1 n} :=
    measurable_set_le_aoiCoord n 1
  have hmeas_eval : Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω s) := measurable_pi_apply s
  rw [← map_markovChainLaw_dirac (delayedCSIKernel d M_mat π) (ϕ₀, h₀) s,
    Measure.map_apply hmeas_eval hmeas_set, ← prob_compl_eq_zero_iff (hmeas_eval hmeas_set)]
  have hcompl : ((fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω s) ⁻¹' {p | 1 ≤ p.1 n})ᶜ =
      {ω : ℕ → (N → ℕ) × M_tilde | ¬ (1 ≤ (ω s).1 n)} := rfl
  rw [hcompl, ← ae_iff, ← delayedCSILaw_def d M_mat π hd hM ϕ₀ h₀]
  filter_upwards [delayedCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ s] with ω hω
  exact (hω n).1 (hϕ₀ n)

/-- Sub-Markov failure-step lower bound for `k`-step AoI survival probabilities. -/
theorem indicator_mul_iter_stepFail_le_kernel_pow {N M_tilde : Type*}
    [MeasurableSpace M_tilde]
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (n₀ : N)
    (stepFail : ((N → ℕ) × M_tilde → ℝ≥0∞) → ((N → ℕ) × M_tilde → ℝ≥0∞))
    (hle : ∀ f p, stepFail f p ≤ ∫⁻ y, f y ∂(κ p))
    (hshift : ∀ (m : ℕ) (f : (N → ℕ) × M_tilde → ℝ≥0∞) (p : (N → ℕ) × M_tilde),
      stepFail (fun y ↦ {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 y * f y) p =
        {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * stepFail f p) :
    ∀ (k m : ℕ) (p : (N → ℕ) × M_tilde),
      {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * (stepFail^[k] 1) p ≤
        ((κ ^ k) p) {y | m + k ≤ y.1 n₀}
  | 0, m, p => by
    rw [Function.iterate_zero_apply, Pi.one_apply, mul_one, pow_zero, add_zero]
    change {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p ≤
      (Kernel.id p) {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀}
    rw [Kernel.id_apply]
    by_cases hp : m ≤ p.1 n₀
    · have hmem : p ∈ {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀} := hp
      simp [Set.indicator, hmem]
    · have hmem : p ∉ {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀} := hp
      simp [Set.indicator, hmem]
  | k + 1, m, p => by
    have hpow : κ ^ (k + 1) = (κ ^ k) ∘ₖ κ := by
      rw [Kernel.pow_add, pow_one]
    have hmeas_g : Measurable
        ({y : (N → ℕ) × M_tilde | m + (k + 1) ≤ y.1 n₀}.indicator
          (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
      (measurable_indicator_const_iff 1).mpr (measurable_set_le_aoiCoord n₀ (m + (k + 1)))
    have hlhs_eq : (((κ ^ k) ∘ₖ κ) p) {y | m + (k + 1) ≤ y.1 n₀} =
        ∫⁻ y, {x : (N → ℕ) × M_tilde | m + (k + 1) ≤ x.1 n₀}.indicator 1 y
          ∂(((κ ^ k) ∘ₖ κ) p) :=
      (lintegral_indicator_one (measurable_set_le_aoiCoord n₀ (m + (k + 1)))).symm
    rw [hpow, hlhs_eq, Kernel.lintegral_comp (κ ^ k) κ p hmeas_g]
    have h1 : {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * (stepFail^[k + 1] 1) p =
        stepFail (fun y ↦
          {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 y * (stepFail^[k] 1) y) p := by
      rw [Function.iterate_succ_apply', hshift m (stepFail^[k] 1) p]
    rw [h1]
    refine (hle _ p).trans (lintegral_mono fun y ↦ ?_)
    have hih := indicator_mul_iter_stepFail_le_kernel_pow κ n₀ stepFail hle hshift k (m + 1) y
    have hadd : m + 1 + k = m + (k + 1) := by omega
    rw [hadd] at hih
    have hrhs_eq : ((κ ^ k) y) {z | m + (k + 1) ≤ z.1 n₀} =
        ∫⁻ z, {x : (N → ℕ) × M_tilde | m + (k + 1) ≤ x.1 n₀}.indicator 1 z ∂((κ ^ k) y) :=
      (lintegral_indicator_one (measurable_set_le_aoiCoord n₀ (m + (k + 1)))).symm
    exact hih.trans_eq hrhs_eq

/-- Chapman–Kolmogorov tail lower bound: if `((κ ^ s) p₀) {p | 1 ≤ p.1 n₀} = 1` and
`∀ p, ENNReal.ofReal (u p.2) ≤ (stepFail^[k] 1) p`, then the law `μ = markovChainLaw (dirac p₀) κ`
satisfies
`∫⁻ p, ENNReal.ofReal (u p.2) ∂((κ ^ s) p₀) ≤ μ {ω | k + 1 ≤ (ω (s + k)).1 n₀}`. -/
theorem lintegral_le_markovChainLaw_add_of_stepFail {N M_tilde : Type*}
    [MeasurableSpace M_tilde]
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (n₀ : N)
    (stepFail : ((N → ℕ) × M_tilde → ℝ≥0∞) → ((N → ℕ) × M_tilde → ℝ≥0∞))
    (hle : ∀ f p, stepFail f p ≤ ∫⁻ y, f y ∂(κ p))
    (hshift : ∀ (m : ℕ) (f : (N → ℕ) × M_tilde → ℝ≥0∞) (p : (N → ℕ) × M_tilde),
      stepFail (fun y ↦ {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 y * f y) p =
        {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * stepFail f p)
    (p₀ : (N → ℕ) × M_tilde) {s : ℕ}
    (hs1 : ((κ ^ s) p₀) {p | 1 ≤ p.1 n₀} = 1)
    (k : ℕ) (u : M_tilde → ℝ)
    (hu : ∀ p : (N → ℕ) × M_tilde, ENNReal.ofReal (u p.2) ≤ (stepFail^[k] 1) p) :
    ∫⁻ p, ENNReal.ofReal (u p.2) ∂((κ ^ s) p₀) ≤
      (TauCeti.Probability.markovChainLaw (Measure.dirac p₀) κ)
        {ω | k + 1 ≤ (ω (s + k)).1 n₀} := by
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac p₀) κ
  have hmeas_set : MeasurableSet {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n₀} :=
    measurable_set_le_aoiCoord n₀ (k + 1)
  have hmeas_eval : Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω (s + k)) :=
    measurable_pi_apply (s + k)
  have heq_law : μ {ω | k + 1 ≤ (ω (s + k)).1 n₀} = ((κ ^ (s + k)) p₀) {p | k + 1 ≤ p.1 n₀} := by
    rw [← map_markovChainLaw_dirac κ p₀ (s + k), Measure.map_apply hmeas_eval hmeas_set]
    rfl
  have hpow_comm : κ ^ (s + k) = (κ ^ k) ∘ₖ (κ ^ s) := by
    rw [add_comm, Kernel.pow_add]
  have hmeas_g : Measurable
      ({p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n₀}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hmeas_set
  have hlhs_eq : (((κ ^ k) ∘ₖ (κ ^ s)) p₀) {p | k + 1 ≤ p.1 n₀} =
      ∫⁻ y, {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n₀}.indicator 1 y
        ∂(((κ ^ k) ∘ₖ (κ ^ s)) p₀) :=
    (lintegral_indicator_one hmeas_set).symm
  rw [heq_law, hpow_comm, hlhs_eq, Kernel.lintegral_comp (κ ^ k) (κ ^ s) p₀ hmeas_g]
  have hae : ∀ᵐ p ∂((κ ^ s) p₀),
      ENNReal.ofReal (u p.2) ≤ ∫⁻ y, {p | k + 1 ≤ p.1 n₀}.indicator 1 y ∂((κ ^ k) p) := by
    filter_upwards [ae_mem_of_measure_eq_one (measurable_set_le_aoiCoord n₀ 1) hs1] with p hp
    rw [lintegral_indicator_one hmeas_set]
    have hp' : 1 ≤ p.1 n₀ := hp
    have hind : {x : (N → ℕ) × M_tilde | 1 ≤ x.1 n₀}.indicator (1 : (N → ℕ) × M_tilde →
      ℝ≥0∞) p = 1 := by
      simp [Set.indicator, hp']
    have hstep := indicator_mul_iter_stepFail_le_kernel_pow κ n₀ stepFail hle hshift k 1 p
    rw [hind, one_mul, add_comm 1 k] at hstep
    exact (hu p).trans hstep
  exact lintegral_mono_ae hae

/-- Elementary `ℝ≥0∞` Cesàro tail-sum `limsup` lower bound: if `∑ k ∈ Icc 1 K, f k T ≤ E T`
for all `T ≥ 1` and each `k ↦ f k T` eventually exceeds `L k - ε` as `T → ∞`, then
`ENNReal.ofReal (∑ k ∈ Icc 1 K, L k) ≤
  Filter.limsup (fun T ↦ ENNReal.ofReal (E T)) atTop`. -/
theorem ofReal_sum_le_limsup_of_eventually_ge (K : ℕ) (L : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (hE : ∀ T : ℕ, 1 ≤ T → ∑ k ∈ Finset.Icc 1 K, f k T ≤ E T)
    (hlim : ∀ k ∈ Finset.Icc 1 K, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, L k - ε ≤ f k T) :
    ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, L k) ≤
      Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (E T)) atTop := by
  by_cases htop : Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (E T)) atTop = ⊤
  · rw [htop]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_real : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hε_pos : (0 : ℝ) < (δ : ℝ) / ((K : ℝ) + 1) := by positivity
  have hev_all : ∀ᶠ T in atTop, ∀ k ∈ Finset.Icc 1 K,
      L k - (δ : ℝ) / ((K : ℝ) + 1) ≤ f k T :=
    (Finset.eventually_all (Finset.Icc 1 K)).mpr fun k hk ↦ hlim k hk _ hε_pos
  have hev_sum : ∀ᶠ T in atTop, ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, L k) ≤
      ENNReal.ofReal (E T) + (δ : ℝ≥0∞) := by
    filter_upwards [hev_all, eventually_ge_atTop 1] with T hT hT1
    have hsum1 : ∑ k ∈ Finset.Icc 1 K, (L k - (δ : ℝ) / ((K : ℝ) + 1)) ≤ E T := by
      refine (Finset.sum_le_sum fun k hk ↦ hT k hk).trans (hE T hT1)
    have hcard : ((Finset.Icc 1 K).card : ℝ) * ((δ : ℝ) / ((K : ℝ) + 1)) ≤ (δ : ℝ) := by
      rw [Nat.card_Icc]
      have hK_le : ((K + 1 - 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
        have : K + 1 - 1 = K := Nat.add_sub_cancel K 1
        rw [this]
        linarith
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1), mul_comm (δ : ℝ)]
      exact mul_le_mul_of_nonneg_right hK_le hδ_real.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hreal_le : ∑ k ∈ Finset.Icc 1 K, L k ≤ E T + (δ : ℝ) := by linarith
    calc ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, L k)
        ≤ ENNReal.ofReal (E T + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hreal_le
      _ ≤ ENNReal.ofReal (E T) + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (E T) + (δ : ℝ≥0∞) := by simp
  have hev_sub : ∀ᶠ T in atTop,
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, L k) - (δ : ℝ≥0∞) ≤ ENNReal.ofReal (E T) :=
    hev_sum.mono fun _ h ↦ tsub_le_iff_right.mpr h
  exact tsub_le_iff_right.mp
    (Filter.le_limsup_of_frequently_le hev_sub.frequently (by isBoundedDefault))

end KernelPowerAndTailBounds

end Papers.arxiv_2203_16826
