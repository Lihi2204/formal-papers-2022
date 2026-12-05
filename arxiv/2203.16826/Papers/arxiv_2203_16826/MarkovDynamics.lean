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

public import Papers.arxiv_2203_16826.SystemModel
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.MarkovChain.Unichain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Stochastic Multi-Sensor Markov Dynamics, Channel Marginals, and Expected Estimation Cost

This module builds the stochastic Markov-chain dynamics on `TauCeti.Probability.markovChainLaw`
for the multi-sensor remote state estimation system of Wanchun Liu, Daniel E. Quevedo, Branka
Vucetic, and Yonghui Li, *"Stability Conditions for Remote State Estimation of Multiple Systems
over Semi-Markov Fading Channels"* (`arXiv:2203.16826v1`), proved under standard Lean axioms:

1. **Packet reception probabilities and AoI vector update**: per-sensor drop probability
   `sensorDropProb`, independent multi-sensor reception distribution `receptionProb`, single-sensor
   reduction lemmas, and vectorized AoI update `aoiNextVec`.
2. **Genuine Markov kernels and path-space laws**: current-CSI (`currentCSIKernel`,
   `currentCSILaw`, `currentCSILaw_def`), delayed-CSI (`delayedCSIKernel`, `delayedCSILaw`,
   `delayedCSILaw_def`), and single-sensor virtual current-CSI (`singleSensorCurrentCSIKernel`,
   `singleSensorCurrentCSILaw`, `singleSensorCurrentCSILaw_def`) Markov chains, with channel
   marginal formulas and almost-sure AoI bounds.
3. **Expected estimation cost and tail-sum bounds**: `expectedSensorCost`, Lebesgue-integral
   identities, uniform bounds, lower tail-sum inequality `tail_sum_le_expectedSensorCost`, and
   upper tail-sum inequality `expectedSensorCost_le_of_tail_bound`.
4. **Irreducible channel Cesàro convergence**: `exists_pos_stationary_tendsto_cesaro_shifted`
   from `PaperLib.Probability.MarkovChain.Unichain`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

/-! ### 1. Reception Probabilities and AoI Vector Update -/

section ReceptionAndAoI

variable {N M_tilde M_freq : Type*}

/-- Packet drop probability for sensor `n` under channel state `h` and scheduling action `ν`:
`1` when unscheduled (`none`), and `d h m` when scheduled on frequency channel `m` (`some m`). -/
def sensorDropProb (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    (ν : SchedulingAction N M_freq) (n : N) : ℝ :=
  match ν n with
  | none => 1
  | some m => d h m

@[simp, grind =]
theorem sensorDropProb_none (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    {ν : SchedulingAction N M_freq} {n : N} (hν : ν n = none) :
    sensorDropProb d h ν n = 1 := by
  simp [sensorDropProb, hν]

theorem sensorDropProb_some (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    {ν : SchedulingAction N M_freq} {n : N} {m : M_freq} (hν : ν n = some m) :
    sensorDropProb d h ν n = d h m := by
  simp [sensorDropProb, hν]

/-- Every per-sensor drop probability lies in `[0, 1]` whenever `d` is a valid drop matrix. -/
theorem sensorDropProb_mem_Icc {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    (h : M_tilde) (ν : SchedulingAction N M_freq) (n : N) :
    sensorDropProb d h ν n ∈ Set.Icc (0 : ℝ) 1 := by
  cases hν : ν n with
  | none => simp [sensorDropProb_none d h hν]
  | some m =>
    rw [sensorDropProb_some d h hν]
    exact (isValidDropProbMatrix_def d).mp hd h m

/-- Independent joint packet reception probability across all sensors under channel state `h`
and scheduling action `ν`. -/
def receptionProb [Fintype N] (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    (ν : SchedulingAction N M_freq) (γ : N → Bool) : ℝ :=
  ∏ n : N, if γ n then 1 - sensorDropProb d h ν n else sensorDropProb d h ν n

theorem receptionProb_def [Fintype N] (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    (ν : SchedulingAction N M_freq) (γ : N → Bool) :
    receptionProb d h ν γ =
      ∏ n : N, if γ n then 1 - sensorDropProb d h ν n else sensorDropProb d h ν n := by rfl

/-- Joint reception probabilities are nonnegative for any valid drop matrix. -/
theorem receptionProb_nonneg [Fintype N] {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) (h : M_tilde) (ν : SchedulingAction N M_freq)
    (γ : N → Bool) : 0 ≤ receptionProb d h ν γ := by
  rw [receptionProb_def]
  refine Finset.prod_nonneg fun n _ ↦ ?_
  have hmem := sensorDropProb_mem_Icc hd h ν n
  cases γ n <;> simp [hmem.1, sub_nonneg.mpr hmem.2]

/-- The joint reception probabilities over all reception vectors `γ : N → Bool` sum to `1`. -/
theorem sum_receptionProb [Fintype N] [DecidableEq N] (d : Matrix M_tilde M_freq ℝ) (h : M_tilde)
    (ν : SchedulingAction N M_freq) :
    ∑ γ : N → Bool, receptionProb d h ν γ = 1 := by
  have hps := Fintype.prod_sum (fun (n : N) (b : Bool) ↦
    if b then 1 - sensorDropProb d h ν n else sensorDropProb d h ν n)
  simp_rw [receptionProb_def]
  rw [← hps]
  refine Finset.prod_eq_one fun n _ ↦ ?_
  simp

/-- Marginalizing `receptionProb` over `{γ | γ n₀ = false}` recovers `sensorDropProb d h ν n₀`. -/
theorem sum_receptionProb_filter_false [Fintype N] [DecidableEq N] (d : Matrix M_tilde M_freq ℝ)
    (h : M_tilde) (ν : SchedulingAction N M_freq) (n₀ : N) :
    ∑ γ ∈ Finset.univ.filter (fun γ : N → Bool ↦ γ n₀ = false), receptionProb d h ν γ =
      sensorDropProb d h ν n₀ := by
  let f : N → Bool → ℝ := fun n b ↦
    if n = n₀ then
      if b then 0 else sensorDropProb d h ν n₀
    else
      if b then 1 - sensorDropProb d h ν n else sensorDropProb d h ν n
  have hlhs : ∏ n : N, ∑ b : Bool, f n b = sensorDropProb d h ν n₀ := by
    rw [Finset.prod_eq_single n₀]
    · simp [f]
    · intro n _ hne
      simp [f, hne]
    · intro hmem
      exact absurd (Finset.mem_univ n₀) hmem
  have hrhs : ∑ γ : N → Bool, ∏ n : N, f n (γ n) =
      ∑ γ ∈ Finset.univ.filter (fun γ : N → Bool ↦ γ n₀ = false), receptionProb d h ν γ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : γ n₀ = false
    · simp only [hγ, receptionProb_def]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      by_cases hn : n = n₀
      · subst hn
        simp [f, hγ]
      · simp [f, hn]
    · simp only [hγ]
      refine Finset.prod_eq_zero (Finset.mem_univ n₀) ?_
      have htrue : γ n₀ = true := by cases hval : γ n₀ <;> simp_all
      simp [f, htrue]
  rw [← hrhs, ← Fintype.prod_sum f, hlhs]

/-- Under a single-sensor scheduling action on sensor `a` and frequency `m`, the all-false
reception vector has probability `d h m`. -/
theorem receptionProb_singleScheduled_allFalse [Fintype N] [DecidableEq N]
    (d : Matrix M_tilde M_freq ℝ) (h : M_tilde) (a : N) (m : M_freq) :
    receptionProb d h (fun n ↦ if n = a then some m else none) (fun _ ↦ false) = d h m := by
  rw [receptionProb_def, Finset.prod_eq_single a]
  · simp [sensorDropProb]
  · intro n _ hne
    simp [sensorDropProb, hne]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- Under a single-sensor scheduling action on sensor `a` and frequency `m`, the reception vector
succeeding only at `a` has probability `1 - d h m`. -/
theorem receptionProb_singleScheduled_onlyTrue [Fintype N] [DecidableEq N]
    (d : Matrix M_tilde M_freq ℝ) (h : M_tilde) (a : N) (m : M_freq) :
    receptionProb d h (fun n ↦ if n = a then some m else none) (fun n ↦ decide (n = a)) =
      1 - d h m := by
  rw [receptionProb_def, Finset.prod_eq_single a]
  · simp [sensorDropProb]
  · intro n _ hne
    simp [sensorDropProb, hne]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- Under a single-sensor scheduling action on sensor `a`, every reception vector other than
all-false and only-`a`-true has probability `0`. -/
theorem receptionProb_singleScheduled_eq_zero [Fintype N] [DecidableEq N]
    (d : Matrix M_tilde M_freq ℝ) (h : M_tilde) (a : N) (m : M_freq) {γ : N → Bool}
    (h1 : γ ≠ fun _ ↦ false) (h2 : γ ≠ fun n ↦ decide (n = a)) :
    receptionProb d h (fun n ↦ if n = a then some m else none) γ = 0 := by
  have hex : ∃ b : N, b ≠ a ∧ γ b = true := by
    by_contra hno
    push Not at hno
    cases hγa : γ a with
    | false =>
      apply h1
      ext n
      by_cases hn : n = a
      · subst hn; exact hγa
      · cases hγn : γ n with
        | false => rfl
        | true => exact absurd hγn (hno n hn)
    | true =>
      apply h2
      ext n
      by_cases hn : n = a
      · subst hn; simp [hγa]
      · cases hγn : γ n with
        | false => simp [hn]
        | true => exact absurd hγn (hno n hn)
  obtain ⟨b, hba, hγb⟩ := hex
  rw [receptionProb_def]
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  simp [sensorDropProb, hba, hγb]

/-- Coordinatewise AoI vector update induced by reception vector `γ`. -/
def aoiNextVec (γ : N → Bool) (ϕ : N → ℕ) : N → ℕ :=
  fun n ↦ aoiNext (γ n) (ϕ n)

@[simp, grind =]
theorem aoiNextVec_apply (γ : N → Bool) (ϕ : N → ℕ) (n : N) :
    aoiNextVec γ ϕ n = aoiNext (γ n) (ϕ n) := by rfl

theorem one_le_aoiNextVec (γ : N → Bool) (ϕ : N → ℕ) (n : N) :
    1 ≤ aoiNextVec γ ϕ n :=
  one_le_aoiNext (γ n) (ϕ n)

theorem aoiNextVec_le_add_one (γ : N → Bool) (ϕ : N → ℕ) (n : N) :
    aoiNextVec γ ϕ n ≤ ϕ n + 1 := by
  rw [aoiNextVec_apply]
  cases γ n <;> simp

end ReceptionAndAoI

/-! ### 2. Genuine Markov Kernels and Path-Space Laws -/

section MarkovDynamics

private theorem ae_eval_of_step {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (x₀ : α) (P : ℕ → α → Prop)
    (hmeas : ∀ s, MeasurableSet {y : α | ¬ P s y})
    (h0 : P 0 x₀) (hstep : ∀ t x, P t x → ∀ᵐ y ∂(κ x), P (t + 1) y) (t : ℕ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ), P t (ω t) := by
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ
  induction t with
  | zero =>
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) x₀] with ω hω
    simpa [hω] using h0
  | succ t ih =>
    have hmap : μ.map (fun ω ↦ ω (t + 1)) = κ ∘ₘ (μ.map (fun ω ↦ ω t)) :=
      TauCeti.Probability.markovChainLaw_map_eval_succ (ν := Measure.dirac x₀) (κ := κ) t
    have hmeas_set : MeasurableSet {y : α | ¬ P (t + 1) y} := hmeas (t + 1)
    have hmeas_eval : Measurable (fun ω : ℕ → α ↦ ω (t + 1)) := measurable_pi_apply (t + 1)
    have hmeas_eval_t : Measurable (fun ω : ℕ → α ↦ ω t) := measurable_pi_apply t
    rw [ae_iff]
    have hpre : {ω : ℕ → α | ¬ P (t + 1) (ω (t + 1))} =
        (fun ω : ℕ → α ↦ ω (t + 1)) ⁻¹' {y : α | ¬ P (t + 1) y} := rfl
    rw [hpre, ← Measure.map_apply hmeas_eval hmeas_set, hmap,
      Measure.bind_apply hmeas_set (Kernel.aemeasurable _)]
    have hae_map : ∀ᵐ x ∂(μ.map (fun ω ↦ ω t)), P t x := by
      rw [ae_iff, Measure.map_apply hmeas_eval_t (hmeas t)]
      exact ae_iff.mp ih
    have hae_zero : ∀ᵐ x ∂(μ.map (fun ω ↦ ω t)), κ x {y : α | ¬ P (t + 1) y} = 0 := by
      filter_upwards [hae_map] with x hx
      exact ae_iff.mp (hstep t x hx)
    rw [lintegral_congr_ae hae_zero, lintegral_zero]

private theorem lintegral_channel_of_kernel {α M_tilde : Type*}
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace α]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (κ : Kernel (α × M_tilde) (α × M_tilde)) [IsMarkovKernel κ]
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hstep : ∀ (ϕ : α) (h : M_tilde) (f : M_tilde → ℝ≥0∞),
      ∫⁻ y, f y.2 ∂(κ (ϕ, h)) = ∑ h' : M_tilde, ENNReal.ofReal (M_mat h h') * f h')
    (ϕ₀ : α) (h₀ : M_tilde) (t : ℕ) (f : M_tilde → ℝ≥0∞) :
    ∫⁻ ω, f (ω t).2 ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) κ) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ t) h₀ i) * f i := by
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) κ
  induction t generalizing f with
  | zero =>
    have hmap0 : μ.map (fun ω ↦ ω 0) = Measure.dirac (ϕ₀, h₀) :=
      TauCeti.Probability.markovChainLaw_map_eval_zero (ν := Measure.dirac (ϕ₀, h₀)) (κ := κ)
    have hf : Measurable (fun y : α × M_tilde ↦ f y.2) :=
      Measurable.of_discrete.comp measurable_snd
    have h1 : ∫⁻ ω, f (ω 0).2 ∂μ = ∫⁻ y, f y.2 ∂(μ.map (fun ω ↦ ω 0)) := by
      rw [← MeasureTheory.lintegral_map hf (measurable_pi_apply 0)]
    rw [h1, hmap0, lintegral_dirac' _ hf]
    rw [Finset.sum_eq_single h₀]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ h₀) hmem
  | succ t ih =>
    have hmap : μ.map (fun ω ↦ ω (t + 1)) = κ ∘ₘ (μ.map (fun ω ↦ ω t)) :=
      TauCeti.Probability.markovChainLaw_map_eval_succ (ν := Measure.dirac (ϕ₀, h₀)) (κ := κ) t
    have hf : Measurable (fun y : α × M_tilde ↦ f y.2) :=
      Measurable.of_discrete.comp measurable_snd
    have h1 : ∫⁻ ω, f (ω (t + 1)).2 ∂μ = ∫⁻ y, f y.2 ∂(μ.map (fun ω ↦ ω (t + 1))) := by
      rw [← MeasureTheory.lintegral_map hf (measurable_pi_apply (t + 1))]
    rw [h1, hmap, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
    have h2 : ∫⁻ x, (∫⁻ y, f y.2 ∂(κ x)) ∂(μ.map (fun ω ↦ ω t)) =
        ∫⁻ ω, (∑ i : M_tilde, ENNReal.ofReal (M_mat (ω t).2 i) * f i) ∂μ := by
      have h2_eq : (fun x : α × M_tilde ↦ ∫⁻ y, f y.2 ∂(κ x)) =
          fun x ↦ ∑ i : M_tilde, ENNReal.ofReal (M_mat x.2 i) * f i :=
        funext fun ⟨ϕ, h⟩ ↦ hstep ϕ h f
      have hf2 : Measurable (fun x : α × M_tilde ↦
          ∑ i : M_tilde, ENNReal.ofReal (M_mat x.2 i) * f i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (Measurable.of_discrete (f := fun h : M_tilde ↦ ENNReal.ofReal (M_mat h i) * f i)).comp
            measurable_snd
      rw [h2_eq, MeasureTheory.lintegral_map hf2 (measurable_pi_apply t)]
    rw [h2, ih (fun j ↦ ∑ i : M_tilde, ENNReal.ofReal (M_mat j i) * f i)]
    have hpow_nn : ∀ j, 0 ≤ (M_mat ^ t) h₀ j :=
      fun j ↦ (Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow t).nonneg h₀ j
    calc ∑ j : M_tilde, ENNReal.ofReal ((M_mat ^ t) h₀ j) *
          ∑ i : M_tilde, ENNReal.ofReal (M_mat j i) * f i
        = ∑ j : M_tilde, ∑ i : M_tilde,
            ENNReal.ofReal ((M_mat ^ t) h₀ j) * (ENNReal.ofReal (M_mat j i) * f i) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : M_tilde, ∑ j : M_tilde,
            ENNReal.ofReal ((M_mat ^ t) h₀ j * M_mat j i) * f i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (hpow_nn j)]
      _ = ∑ i : M_tilde, (∑ j : M_tilde, ENNReal.ofReal ((M_mat ^ t) h₀ j * M_mat j i)) * f i := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ (t + 1)) h₀ i) * f i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ, Matrix.mul_apply,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hpow_nn j) (hM.1 j i)]

private theorem aoi_step_invariant {N : Type*} (ϕ₀ : N → ℕ) (t : ℕ) (ϕ : N → ℕ) (γ : N → Bool)
    (h : ∀ n, (1 ≤ ϕ₀ n → 1 ≤ ϕ n) ∧ (ϕ n ≤ t ∨ ϕ n = ϕ₀ n + t)) :
    ∀ n, (1 ≤ ϕ₀ n → 1 ≤ aoiNextVec γ ϕ n) ∧
      (aoiNextVec γ ϕ n ≤ t + 1 ∨ aoiNextVec γ ϕ n = ϕ₀ n + (t + 1)) := by
  intro n
  refine ⟨fun _ ↦ one_le_aoiNextVec γ ϕ n, ?_⟩
  rw [aoiNextVec_apply]
  cases γ n with
  | true =>
    left
    simp
  | false =>
    simp only [aoiNext_false]
    rcases (h n).2 with hle | heq
    · left; omega
    · right; omega

variable {N M_tilde M_freq : Type*}
variable [Fintype N] [DecidableEq N]
variable [Fintype M_tilde] [DecidableEq M_tilde]
variable [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]

/-! #### 2a. Current CSI Markov Kernel and Path-Space Law -/

/-- One-step Markov transition kernel on `(N → ℕ) × M_tilde` under current CSI: the scheduling
action `π ϕ h` depends on the current AoI vector `ϕ` and current channel state `h`, packet
receptions follow `receptionProb d h (π ϕ h)`, and the channel evolves independently via `M_mat`. -/
@[expose] noncomputable def currentCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq) :
    Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde) :=
  Kernel.mk (fun p ↦
    ∑ γ : N → Bool, ∑ h' : M_tilde,
      ENNReal.ofReal (receptionProb d p.2 (π p.1 p.2) γ * M_mat p.2 h') •
        Measure.dirac (aoiNextVec γ p.1, h'))
    (by
      refine Measure.measurable_of_measurable_coe _ fun t _ ↦ ?_
      simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦
        Finset.measurable_sum Finset.univ fun _ _ ↦ Measurable.of_discrete)

omit [DecidableEq M_tilde] in
theorem currentCSIKernel_apply (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (ϕ : N → ℕ) (h : M_tilde) :
    currentCSIKernel d M_mat π (ϕ, h) =
      ∑ γ : N → Bool, ∑ h' : M_tilde,
        ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') •
          Measure.dirac (aoiNextVec γ ϕ, h') := by rfl

omit [DecidableEq M_tilde] in
/-- Exact finite-sum Lebesgue integral formula for `currentCSIKernel`. -/
theorem lintegral_currentCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞) :
    ∫⁻ y, f y ∂(currentCSIKernel d M_mat π (ϕ, h)) =
      ∑ γ : N → Bool, ∑ h' : M_tilde,
        ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') *
          f (aoiNextVec γ ϕ, h') := by
  rw [currentCSIKernel_apply, MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- `currentCSIKernel` is a Markov kernel whenever `d` is valid and `M_mat` is row-stochastic. -/
theorem isMarkovKernel_currentCSIKernel {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    IsMarkovKernel (currentCSIKernel d M_mat π) := by
  refine ⟨fun ⟨ϕ, h⟩ ↦ ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_currentCSIKernel]
  simp_rw [mul_one]
  have hnn : ∀ γ h', 0 ≤ receptionProb d h (π ϕ h) γ * M_mat h h' :=
    fun γ h' ↦ mul_nonneg (receptionProb_nonneg hd h (π ϕ h) γ) (hM.1 h h')
  have hsum : ∑ γ : N → Bool, ∑ h' : M_tilde,
      ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') =
      ENNReal.ofReal (∑ γ : N → Bool, ∑ h' : M_tilde,
        receptionProb d h (π ϕ h) γ * M_mat h h') := by
    rw [ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ Finset.sum_nonneg fun h' _ ↦ hnn γ h']
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun h' _ ↦ hnn γ h']
  rw [hsum]
  have hreal : ∑ γ : N → Bool, ∑ h' : M_tilde, receptionProb d h (π ϕ h) γ * M_mat h h' = 1 := by
    simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM h, mul_one]
    exact sum_receptionProb d h (π ϕ h)
  rw [hreal, ENNReal.ofReal_one]

/-- Path-space probability law of the current-CSI multi-sensor Markov chain starting at
`(ϕ₀, h₀)`, built via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def currentCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) : Measure (ℕ → (N → ℕ) × M_tilde) :=
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) (currentCSIKernel d M_mat π)

theorem currentCSILaw_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) :
    currentCSILaw d M_mat π hd hM ϕ₀ h₀ =
      let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
        isMarkovKernel_currentCSIKernel π hd hM
      TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀))
        (currentCSIKernel d M_mat π) := by rfl

theorem isProbabilityMeasure_currentCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) :
    IsProbabilityMeasure (currentCSILaw d M_mat π hd hM ϕ₀ h₀) := by
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  dsimp only [currentCSILaw]
  infer_instance

/-- Under `currentCSILaw`, the channel state marginal at time `t` has law `(M_mat ^ t) h₀ ·`. -/
theorem currentCSILaw_lintegral_channel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) (f : M_tilde → ℝ≥0∞) :
    ∫⁻ ω, f (ω t).2 ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ t) h₀ i) * f i := by
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  refine lintegral_channel_of_kernel (currentCSIKernel d M_mat π) hM ?_ ϕ₀ h₀ t f
  intro ϕ h g
  rw [lintegral_currentCSIKernel, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun γ _ ↦
    mul_nonneg (receptionProb_nonneg hd h (π ϕ h) γ) (hM.1 h h'),
    ← Finset.sum_mul, sum_receptionProb, one_mul]

/-- Exact marginal probability of channel state `i` at time `t` under `currentCSILaw`. -/
theorem currentCSILaw_channel_marginal (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) (i : M_tilde) :
    currentCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | (ω t).2 = i} =
      ENNReal.ofReal ((M_mat ^ t) h₀ i) := by
  have hmeas : MeasurableSet {ω : ℕ → (N → ℕ) × M_tilde | (ω t).2 = i} :=
    (measurable_snd.comp (measurable_pi_apply t)) (MeasurableSet.singleton i)
  have hind : ∫⁻ ω, ({i} : Set M_tilde).indicator (1 : M_tilde → ℝ≥0∞) (ω t).2
        ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀) =
      currentCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | (ω t).2 = i} := by
    have hfun : (fun ω : ℕ → (N → ℕ) × M_tilde ↦
          ({i} : Set M_tilde).indicator (1 : M_tilde → ℝ≥0∞) (ω t).2) =
        {ω : ℕ → (N → ℕ) × M_tilde | (ω t).2 = i}.indicator 1 := by
      ext ω
      by_cases hω : (ω t).2 = i <;> simp [Set.indicator, hω]
    rw [hfun, lintegral_indicator_one hmeas]
  rw [← hind, currentCSILaw_lintegral_channel, Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Set.indicator, hne]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Sharp almost-sure AoI dichotomy under `currentCSILaw`: at time `t`, either `(ω t).1 n ≤ t`
(if sensor `n` succeeded at least once) or `(ω t).1 n = ϕ₀ n + t` (if it never succeeded). -/
theorem currentCSILaw_ae_aoi_le_or_eq (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) :
    ∀ᵐ ω ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀),
      ∀ n, (1 ≤ ϕ₀ n → 1 ≤ (ω t).1 n) ∧ ((ω t).1 n ≤ t ∨ (ω t).1 n = ϕ₀ n + t) := by
  let _ : IsMarkovKernel (currentCSIKernel d M_mat π) :=
    isMarkovKernel_currentCSIKernel π hd hM
  have hmeas_inv : ∀ s : ℕ, MeasurableSet
      {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s)} := by
    intro s
    have heq : {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s)} =
        (⋃ n : N, (fun p : (N → ℕ) × M_tilde ↦ p.1 n) ⁻¹'
          {x : ℕ | ¬ ((1 ≤ ϕ₀ n → 1 ≤ x) ∧ (x ≤ s ∨ x = ϕ₀ n + s))}) := by
      ext p
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ ((measurable_pi_apply n).comp measurable_fst) .of_discrete
  refine ae_eval_of_step (currentCSIKernel d M_mat π) (ϕ₀, h₀)
    (fun s p ↦ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s))
    hmeas_inv (fun n ↦ ⟨id, Or.inr (Nat.add_zero _).symm⟩) ?_ t
  intro s ⟨ϕ, h⟩ hinv
  rw [ae_iff, ← lintegral_indicator_one (hmeas_inv (s + 1)), lintegral_currentCSIKernel]
  refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun h' _ ↦ ?_
  have hnot : (aoiNextVec γ ϕ, h') ∉
      {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s + 1 ∨ p.1 n = ϕ₀ n + (s + 1))} :=
    not_not.mpr (aoi_step_invariant ϕ₀ s ϕ γ hinv)
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Almost-sure lower and upper AoI bounds at time `t` under `currentCSILaw`. -/
theorem currentCSILaw_ae_aoi_bounds (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) :
    ∀ᵐ ω ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀),
      ∀ n, (1 ≤ ϕ₀ n → 1 ≤ (ω t).1 n) ∧ (ω t).1 n ≤ ϕ₀ n + t := by
  filter_upwards [currentCSILaw_ae_aoi_le_or_eq d M_mat π hd hM ϕ₀ h₀ t] with ω hω n
  refine ⟨(hω n).1, ?_⟩
  rcases (hω n).2 with hle | heq
  · omega
  · omega

/-! #### 2b. Delayed CSI Markov Kernel and Path-Space Law -/

/-- One-step Markov transition kernel on `(N → ℕ) × M_tilde` under one-step delayed CSI: the
scheduling action `π ϕ h` is chosen using the previous channel state `h`, then the channel
transitions to `h'` via `M_mat h h'`, and packet receptions follow `receptionProb d h' (π ϕ h)`. -/
@[expose] noncomputable def delayedCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq) :
    Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde) :=
  Kernel.mk (fun p ↦
    ∑ h' : M_tilde, ∑ γ : N → Bool,
      ENNReal.ofReal (M_mat p.2 h' * receptionProb d h' (π p.1 p.2) γ) •
        Measure.dirac (aoiNextVec γ p.1, h'))
    (by
      refine Measure.measurable_of_measurable_coe _ fun t _ ↦ ?_
      simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦
        Finset.measurable_sum Finset.univ fun _ _ ↦ Measurable.of_discrete)

omit [DecidableEq M_tilde] in
theorem delayedCSIKernel_apply (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (ϕ : N → ℕ) (h : M_tilde) :
    delayedCSIKernel d M_mat π (ϕ, h) =
      ∑ h' : M_tilde, ∑ γ : N → Bool,
        ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) •
          Measure.dirac (aoiNextVec γ ϕ, h') := by rfl

omit [DecidableEq M_tilde] in
/-- Exact finite-sum Lebesgue integral formula for `delayedCSIKernel`. -/
theorem lintegral_delayedCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞) :
    ∫⁻ y, f y ∂(delayedCSIKernel d M_mat π (ϕ, h)) =
      ∑ h' : M_tilde, ∑ γ : N → Bool,
        ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) *
          f (aoiNextVec γ ϕ, h') := by
  rw [delayedCSIKernel_apply, MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- `delayedCSIKernel` is a Markov kernel whenever `d` is valid and `M_mat` is row-stochastic. -/
theorem isMarkovKernel_delayedCSIKernel {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    IsMarkovKernel (delayedCSIKernel d M_mat π) := by
  refine ⟨fun ⟨ϕ, h⟩ ↦ ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_delayedCSIKernel]
  simp_rw [mul_one]
  have hnn : ∀ h' γ, 0 ≤ M_mat h h' * receptionProb d h' (π ϕ h) γ :=
    fun h' γ ↦ mul_nonneg (hM.1 h h') (receptionProb_nonneg hd h' (π ϕ h) γ)
  have hsum : ∑ h' : M_tilde, ∑ γ : N → Bool,
      ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) =
      ENNReal.ofReal (∑ h' : M_tilde, ∑ γ : N → Bool,
        M_mat h h' * receptionProb d h' (π ϕ h) γ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun h' _ ↦ Finset.sum_nonneg fun γ _ ↦ hnn h' γ]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ hnn h' γ]
  rw [hsum]
  have hreal : ∑ h' : M_tilde, ∑ γ : N → Bool, M_mat h h' * receptionProb d h' (π ϕ h) γ = 1 := by
    simp_rw [← Finset.mul_sum, sum_receptionProb, mul_one]
    exact Matrix.sum_row_of_mem_rowStochastic hM h
  rw [hreal, ENNReal.ofReal_one]

/-- Path-space probability law of the delayed-CSI multi-sensor Markov chain starting at
`(ϕ₀, h₀)`. -/
noncomputable def delayedCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) : Measure (ℕ → (N → ℕ) × M_tilde) :=
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) (delayedCSIKernel d M_mat π)

theorem delayedCSILaw_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) :
    delayedCSILaw d M_mat π hd hM ϕ₀ h₀ =
      let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
        isMarkovKernel_delayedCSIKernel π hd hM
      TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀))
        (delayedCSIKernel d M_mat π) := by rfl

theorem isProbabilityMeasure_delayedCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) :
    IsProbabilityMeasure (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) := by
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  dsimp only [delayedCSILaw]
  infer_instance

/-- Under `delayedCSILaw`, the channel state marginal at time `t` has law `(M_mat ^ t) h₀ ·`. -/
theorem delayedCSILaw_lintegral_channel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) (f : M_tilde → ℝ≥0∞) :
    ∫⁻ ω, f (ω t).2 ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ t) h₀ i) * f i := by
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  refine lintegral_channel_of_kernel (delayedCSIKernel d M_mat π) hM ?_ ϕ₀ h₀ t f
  intro ϕ h g
  rw [lintegral_delayedCSIKernel]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun γ _ ↦
    mul_nonneg (hM.1 h h') (receptionProb_nonneg hd h' (π ϕ h) γ),
    ← Finset.mul_sum, sum_receptionProb, mul_one]

/-- Exact marginal probability of channel state `i` at time `t` under `delayedCSILaw`. -/
theorem delayedCSILaw_channel_marginal (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) (i : M_tilde) :
    delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | (ω t).2 = i} =
      ENNReal.ofReal ((M_mat ^ t) h₀ i) := by
  have hmeas : MeasurableSet {ω : ℕ → (N → ℕ) × M_tilde | (ω t).2 = i} :=
    (measurable_snd.comp (measurable_pi_apply t)) (MeasurableSet.singleton i)
  have hind : ∫⁻ ω, ({i} : Set M_tilde).indicator (1 : M_tilde → ℝ≥0∞) (ω t).2
        ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀) =
      delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | (ω t).2 = i} := by
    have hfun : (fun ω : ℕ → (N → ℕ) × M_tilde ↦
          ({i} : Set M_tilde).indicator (1 : M_tilde → ℝ≥0∞) (ω t).2) =
        {ω : ℕ → (N → ℕ) × M_tilde | (ω t).2 = i}.indicator 1 := by
      ext ω
      by_cases hω : (ω t).2 = i <;> simp [Set.indicator, hω]
    rw [hfun, lintegral_indicator_one hmeas]
  rw [← hind, delayedCSILaw_lintegral_channel, Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Set.indicator, hne]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Sharp almost-sure AoI dichotomy under `delayedCSILaw`: at time `t`, either `(ω t).1 n ≤ t`
or `(ω t).1 n = ϕ₀ n + t`. -/
theorem delayedCSILaw_ae_aoi_le_or_eq (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) :
    ∀ᵐ ω ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀),
      ∀ n, (1 ≤ ϕ₀ n → 1 ≤ (ω t).1 n) ∧ ((ω t).1 n ≤ t ∨ (ω t).1 n = ϕ₀ n + t) := by
  let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
    isMarkovKernel_delayedCSIKernel π hd hM
  have hmeas_inv : ∀ s : ℕ, MeasurableSet
      {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s)} := by
    intro s
    have heq : {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s)} =
        (⋃ n : N, (fun p : (N → ℕ) × M_tilde ↦ p.1 n) ⁻¹'
          {x : ℕ | ¬ ((1 ≤ ϕ₀ n → 1 ≤ x) ∧ (x ≤ s ∨ x = ϕ₀ n + s))}) := by
      ext p
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ ((measurable_pi_apply n).comp measurable_fst) .of_discrete
  refine ae_eval_of_step (delayedCSIKernel d M_mat π) (ϕ₀, h₀)
    (fun s p ↦ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s ∨ p.1 n = ϕ₀ n + s))
    hmeas_inv (fun n ↦ ⟨id, Or.inr (Nat.add_zero _).symm⟩) ?_ t
  intro s ⟨ϕ, h⟩ hinv
  rw [ae_iff, ← lintegral_indicator_one (hmeas_inv (s + 1)), lintegral_delayedCSIKernel]
  refine Finset.sum_eq_zero fun h' _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
  have hnot : (aoiNextVec γ ϕ, h') ∉
      {p : (N → ℕ) × M_tilde |
        ¬ ∀ n, (1 ≤ ϕ₀ n → 1 ≤ p.1 n) ∧ (p.1 n ≤ s + 1 ∨ p.1 n = ϕ₀ n + (s + 1))} :=
    not_not.mpr (aoi_step_invariant ϕ₀ s ϕ γ hinv)
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Almost-sure lower and upper AoI bounds at time `t` under `delayedCSILaw`. -/
theorem delayedCSILaw_ae_aoi_bounds (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (t : ℕ) :
    ∀ᵐ ω ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀),
      ∀ n, (1 ≤ ϕ₀ n → 1 ≤ (ω t).1 n) ∧ (ω t).1 n ≤ ϕ₀ n + t := by
  filter_upwards [delayedCSILaw_ae_aoi_le_or_eq d M_mat π hd hM ϕ₀ h₀ t] with ω hω n
  refine ⟨(hω n).1, ?_⟩
  rcases (hω n).2 with hle | heq
  · omega
  · omega

/-! #### 2c. Single-Sensor Virtual Current-CSI Markov Chain (for Lemma 2) -/

/-- One-step Markov kernel on `ℕ × M_tilde` for the single-sensor virtual system under current CSI
with frequency selection rule `π : ℕ → M_tilde → M_freq`. -/
@[expose] noncomputable def singleSensorCurrentCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq) :
    Kernel (ℕ × M_tilde) (ℕ × M_tilde) :=
  Kernel.mk (fun p ↦
    ∑ h' : M_tilde,
      (ENNReal.ofReal ((1 - d p.2 (π p.1 p.2)) * M_mat p.2 h') • Measure.dirac (1, h') +
        ENNReal.ofReal (d p.2 (π p.1 p.2) * M_mat p.2 h') • Measure.dirac (p.1 + 1, h')))
    (by
      refine Measure.measurable_of_measurable_coe _ fun t _ ↦ ?_
      simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦ Measurable.of_discrete)

omit [DecidableEq M_tilde] in
theorem singleSensorCurrentCSIKernel_apply (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (ϕ : ℕ) (h : M_tilde) :
    singleSensorCurrentCSIKernel d M_mat π (ϕ, h) =
      ∑ h' : M_tilde,
        (ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') • Measure.dirac (1, h') +
          ENNReal.ofReal (d h (π ϕ h) * M_mat h h') • Measure.dirac (ϕ + 1, h')) := by rfl

omit [DecidableEq M_tilde] in
/-- Exact finite-sum Lebesgue integral formula for `singleSensorCurrentCSIKernel`. -/
theorem lintegral_singleSensorCurrentCSIKernel (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (ϕ : ℕ) (h : M_tilde) (f : ℕ × M_tilde → ℝ≥0∞) :
    ∫⁻ y, f y ∂(singleSensorCurrentCSIKernel d M_mat π (ϕ, h)) =
      ∑ h' : M_tilde,
        (ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') * f (1, h') +
          ENNReal.ofReal (d h (π ϕ h) * M_mat h h') * f (ϕ + 1, h')) := by
  rw [singleSensorCurrentCSIKernel_apply, MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  simp only [smul_eq_mul]

/-- `singleSensorCurrentCSIKernel` is a Markov kernel for valid `d` and row-stochastic `M_mat`. -/
theorem isMarkovKernel_singleSensorCurrentCSIKernel {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) := by
  refine ⟨fun ⟨ϕ, h⟩ ↦ ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_singleSensorCurrentCSIKernel]
  simp_rw [mul_one]
  have hd_mem := (isValidDropProbMatrix_def d).mp hd h (π ϕ h)
  have hterm (h' : M_tilde) :
      ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') +
        ENNReal.ofReal (d h (π ϕ h) * M_mat h h') = ENNReal.ofReal (M_mat h h') := by
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hd_mem.2) (hM.1 h h'))
      (mul_nonneg hd_mem.1 (hM.1 h h'))]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun h' _ ↦ hM.1 h h',
    Matrix.sum_row_of_mem_rowStochastic hM h, ENNReal.ofReal_one]

/-- Path-space probability law of the single-sensor virtual current-CSI Markov chain starting at
`(ϕ₀, h₀)`. -/
noncomputable def singleSensorCurrentCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : ℕ) (h₀ : M_tilde) : Measure (ℕ → ℕ × M_tilde) :=
  let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) :=
    isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
  TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀))
    (singleSensorCurrentCSIKernel d M_mat π)

theorem singleSensorCurrentCSILaw_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : ℕ) (h₀ : M_tilde) :
    singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀ =
      let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) :=
        isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
      TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀))
        (singleSensorCurrentCSIKernel d M_mat π) := by rfl

theorem isProbabilityMeasure_singleSensorCurrentCSILaw (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : ℕ) (h₀ : M_tilde) :
    IsProbabilityMeasure (singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀) := by
  let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) :=
    isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
  dsimp only [singleSensorCurrentCSILaw]
  infer_instance

/-- Almost-sure lower and upper AoI bounds at time `t` under `singleSensorCurrentCSILaw`. -/
theorem singleSensorCurrentCSILaw_ae_aoi_bounds (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : ℕ) (h₀ : M_tilde) (t : ℕ) :
    ∀ᵐ ω ∂(singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀),
      (1 ≤ ϕ₀ → 1 ≤ (ω t).1) ∧ (ω t).1 ≤ ϕ₀ + t := by
  let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) :=
    isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
  have hmeas_inv : ∀ s : ℕ, MeasurableSet
      {p : ℕ × M_tilde | ¬ ((1 ≤ ϕ₀ → 1 ≤ p.1) ∧ p.1 ≤ ϕ₀ + s)} := by
    intro s
    have heq : {p : ℕ × M_tilde | ¬ ((1 ≤ ϕ₀ → 1 ≤ p.1) ∧ p.1 ≤ ϕ₀ + s)} =
        Prod.fst ⁻¹' {x : ℕ | ¬ ((1 ≤ ϕ₀ → 1 ≤ x) ∧ x ≤ ϕ₀ + s)} := rfl
    rw [heq]
    exact measurable_fst .of_discrete
  refine ae_eval_of_step (singleSensorCurrentCSIKernel d M_mat π) (ϕ₀, h₀)
    (fun s p ↦ (1 ≤ ϕ₀ → 1 ≤ p.1) ∧ p.1 ≤ ϕ₀ + s) hmeas_inv ⟨id, by omega⟩ ?_ t
  intro s ⟨ϕ, h⟩ ⟨_, hle⟩
  rw [ae_iff, ← lintegral_indicator_one (hmeas_inv (s + 1)), lintegral_singleSensorCurrentCSIKernel]
  refine Finset.sum_eq_zero fun h' _ ↦ ?_
  have hnot1 : (1, h') ∉ {p : ℕ × M_tilde | ¬ ((1 ≤ ϕ₀ → 1 ≤ p.1) ∧ p.1 ≤ ϕ₀ + (s + 1))} :=
    not_not.mpr ⟨fun _ ↦ le_rfl, by omega⟩
  have hnot2 : (ϕ + 1, h') ∉
      {p : ℕ × M_tilde | ¬ ((1 ≤ ϕ₀ → 1 ≤ p.1) ∧ p.1 ≤ ϕ₀ + (s + 1))} :=
    not_not.mpr ⟨fun _ ↦ by omega, by omega⟩
  rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, mul_zero, mul_zero, add_zero]

/-- Expected single-sensor cost `E[g(ϕ(t))]` at time `t` under a path law `μ`. -/
noncomputable def singleSensorExpectedCost (μ : Measure (ℕ → ℕ × M_tilde))
    (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, g (ω t).1 ∂μ

omit [Fintype M_tilde] [DecidableEq M_tilde] [DiscreteMeasurableSpace M_tilde] in
theorem singleSensorExpectedCost_def (μ : Measure (ℕ → ℕ × M_tilde))
    (g : ℕ → ℝ) (t : ℕ) :
    singleSensorExpectedCost μ g t = ∫ ω, g (ω t).1 ∂μ := by rfl

/-- For any nonnegative cost function `g : ℕ → ℝ`, `singleSensorExpectedCost` under
`singleSensorCurrentCSILaw` equals the real part of the corresponding Lebesgue integral. -/
theorem singleSensorExpectedCost_eq_lintegral_toReal (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (π : ℕ → M_tilde → M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : ℕ) (h₀ : M_tilde) {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (t : ℕ) :
    singleSensorExpectedCost (singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀) g t =
      (∫⁻ ω, ENNReal.ofReal (g (ω t).1)
        ∂(singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀)).toReal := by
  have hmeas : Measurable (fun ω : ℕ → ℕ × M_tilde ↦ g (ω t).1) :=
    Measurable.of_discrete.comp (measurable_fst.comp (measurable_pi_apply t))
  rw [singleSensorExpectedCost_def]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ hg (ω t).1)
    hmeas.aestronglyMeasurable

end MarkovDynamics

/-! ### 3. Expected Estimation Cost and Tail-Sum Helpers -/

section ExpectedCost

variable {N M_tilde l : Type*} [Fintype l] [MeasurableSpace M_tilde]

/-- Expected estimation cost `E[c_n(ϕ_n(t))]` of sensor `n` at time `t` under path law `μ`. -/
noncomputable def expectedSensorCost (μ : Measure (ℕ → (N → ℕ) × M_tilde))
    (A W PBar : Matrix l l ℝ) (n : N) (t : ℕ) : ℝ :=
  ∫ ω, estimationCost A W PBar ((ω t).1 n) ∂μ

theorem expectedSensorCost_def (μ : Measure (ℕ → (N → ℕ) × M_tilde))
    (A W PBar : Matrix l l ℝ) (n : N) (t : ℕ) :
    expectedSensorCost μ A W PBar n t = ∫ ω, estimationCost A W PBar ((ω t).1 n) ∂μ := by rfl

private theorem measurable_aoiCoord (n : N) (t : ℕ) :
    Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ (ω t).1 n) :=
  (measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply t))

private theorem measurable_estimationCost_eval (A W PBar : Matrix l l ℝ) (n : N) (t : ℕ) :
    Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ estimationCost A W PBar ((ω t).1 n)) :=
  Measurable.of_discrete.comp (measurable_aoiCoord (M_tilde := M_tilde) n t)

/-- Expected estimation cost is nonnegative when `W ⪰ 0` and `PBar ⪰ 0`. -/
theorem expectedSensorCost_nonneg (μ : Measure (ℕ → (N → ℕ) × M_tilde))
    {A W PBar : Matrix l l ℝ} (hW : W.PosSemidef) (hPBar : PBar.PosSemidef)
    (n : N) (t : ℕ) : 0 ≤ expectedSensorCost μ A W PBar n t :=
  integral_nonneg fun ω ↦ estimationCost_nonneg hW hPBar ((ω t).1 n)

/-- Integrability of `ω ↦ estimationCost A W PBar ((ω t).1 n)` on any probability measure where
`(ω t).1 n` is a.e. bounded above by `B`. -/
theorem integrable_estimationCost_of_ae_le {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {n : N} {t B : ℕ}
    (hae : ∀ᵐ ω ∂μ, (ω t).1 n ≤ B) :
    Integrable (fun ω ↦ estimationCost A W PBar ((ω t).1 n)) μ := by
  let C : ℝ := ∑ i ∈ Finset.range (B + 1), estimationCost A W PBar i
  refine Integrable.mono' (integrable_const C)
    (measurable_estimationCost_eval A W PBar n t).aestronglyMeasurable ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (estimationCost_nonneg hW hPBar _)]
  refine Finset.single_le_sum (fun i _ ↦ estimationCost_nonneg hW hPBar i) ?_
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hω)

/-- For any probability measure with a.e. bounded AoI `(ω t).1 n ≤ B`, `ENNReal.ofReal` of the
expected sensor cost equals the Lebesgue integral of `ENNReal.ofReal ∘ estimationCost`. -/
theorem ofReal_expectedSensorCost_eq_lintegral_of_ae_le {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {n : N} {t B : ℕ}
    (hae : ∀ᵐ ω ∂μ, (ω t).1 n ≤ B) :
    ENNReal.ofReal (expectedSensorCost μ A W PBar n t) =
      ∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n)) ∂μ := by
  rw [expectedSensorCost_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_estimationCost_of_ae_le hW hPBar hae)
      (Eventually.of_forall fun ω ↦ estimationCost_nonneg hW hPBar _)]

/-- Real-valued version of `ofReal_expectedSensorCost_eq_lintegral_of_ae_le`. -/
theorem expectedSensorCost_eq_lintegral_toReal_of_ae_le {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {n : N} {t B : ℕ}
    (hae : ∀ᵐ ω ∂μ, (ω t).1 n ≤ B) :
    expectedSensorCost μ A W PBar n t =
      (∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n)) ∂μ).toReal := by
  rw [← ofReal_expectedSensorCost_eq_lintegral_of_ae_le hW hPBar hae,
    ENNReal.toReal_ofReal (expectedSensorCost_nonneg μ hW hPBar n t)]

/-- `currentCSILaw` corollary for `ofReal_expectedSensorCost_eq_lintegral_of_ae_le`. -/
theorem ofReal_expectedSensorCost_currentCSILaw_eq_lintegral {M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) (n : N) (t : ℕ) :
    ENNReal.ofReal (expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) A W PBar n t) =
      ∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n))
        ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀) := by
  have _ : IsProbabilityMeasure (currentCSILaw d M_mat π hd hM ϕ₀ h₀) :=
    isProbabilityMeasure_currentCSILaw d M_mat π hd hM ϕ₀ h₀
  refine ofReal_expectedSensorCost_eq_lintegral_of_ae_le hW hPBar (B := ϕ₀ n + t) ?_
  filter_upwards [currentCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ t] with ω hω
  exact (hω n).2

/-- `currentCSILaw` corollary for `expectedSensorCost_eq_lintegral_toReal_of_ae_le`. -/
theorem expectedSensorCost_currentCSILaw_eq_lintegral_toReal {M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) (n : N) (t : ℕ) :
    expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) A W PBar n t =
      (∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n))
        ∂(currentCSILaw d M_mat π hd hM ϕ₀ h₀)).toReal := by
  rw [← ofReal_expectedSensorCost_currentCSILaw_eq_lintegral d M_mat π hd hM ϕ₀ h₀ hW hPBar n t,
    ENNReal.toReal_ofReal (expectedSensorCost_nonneg _ hW hPBar n t)]

/-- `delayedCSILaw` corollary for `ofReal_expectedSensorCost_eq_lintegral_of_ae_le`. -/
theorem ofReal_expectedSensorCost_delayedCSILaw_eq_lintegral {M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) (n : N) (t : ℕ) :
    ENNReal.ofReal (expectedSensorCost (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) A W PBar n t) =
      ∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n))
        ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀) := by
  have _ : IsProbabilityMeasure (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) :=
    isProbabilityMeasure_delayedCSILaw d M_mat π hd hM ϕ₀ h₀
  refine ofReal_expectedSensorCost_eq_lintegral_of_ae_le hW hPBar (B := ϕ₀ n + t) ?_
  filter_upwards [delayedCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ t] with ω hω
  exact (hω n).2

/-- `delayedCSILaw` corollary for `expectedSensorCost_eq_lintegral_toReal_of_ae_le`. -/
theorem expectedSensorCost_delayedCSILaw_eq_lintegral_toReal {M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) (n : N) (t : ℕ) :
    expectedSensorCost (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) A W PBar n t =
      (∫⁻ ω, ENNReal.ofReal (estimationCost A W PBar ((ω t).1 n))
        ∂(delayedCSILaw d M_mat π hd hM ϕ₀ h₀)).toReal := by
  rw [← ofReal_expectedSensorCost_delayedCSILaw_eq_lintegral d M_mat π hd hM ϕ₀ h₀ hW hPBar n t,
    ENNReal.toReal_ofReal (expectedSensorCost_nonneg _ hW hPBar n t)]

/-- Uniform upper bound on `expectedSensorCost` whenever `estimationCost ≤ B` everywhere. -/
theorem expectedSensorCost_le_of_forall_le {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {B : ℝ}
    (hB : ∀ i, estimationCost A W PBar i ≤ B) (n : N) (t : ℕ) :
    expectedSensorCost μ A W PBar n t ≤ B := by
  have hint : Integrable (fun ω : ℕ → (N → ℕ) × M_tilde ↦
      estimationCost A W PBar ((ω t).1 n)) μ := by
    refine Integrable.mono' (integrable_const B)
      (measurable_estimationCost_eval A W PBar n t).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (estimationCost_nonneg hW hPBar _)]
    exact hB _
  rw [expectedSensorCost_def]
  calc ∫ ω, estimationCost A W PBar ((ω t).1 n) ∂μ
      ≤ ∫ _ω, B ∂μ := integral_mono hint (integrable_const B) (fun ω ↦ hB _)
    _ = B := by simp

/-- Lower tail-sum bound on `expectedSensorCost`: if nonnegative weights `w` satisfy
`∑ k ∈ Icc 1 (i - 1), w k ≤ estimationCost A W PBar i` for all `i ≥ 1`, then for every `K`,
`∑ k ∈ Icc 1 K, w k * P(ϕ_n(t) ≥ k + 1) ≤ E[c_n(ϕ_n(t))]`. -/
theorem tail_sum_le_expectedSensorCost {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {n : N} {t B_aoi : ℕ}
    (hae : ∀ᵐ ω ∂μ, 1 ≤ (ω t).1 n ∧ (ω t).1 n ≤ B_aoi)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hlower : ∀ i, 1 ≤ i → ∑ k ∈ Finset.Icc 1 (i - 1), w k ≤ estimationCost A W PBar i)
    (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, w k * (μ {ω | k + 1 ≤ (ω t).1 n}).toReal ≤
      expectedSensorCost μ A W PBar n t := by
  let s : ℕ → Set (ℕ → (N → ℕ) × M_tilde) := fun k ↦ {ω | k + 1 ≤ (ω t).1 n}
  have hs_meas (k : ℕ) : MeasurableSet (s k) :=
    (measurable_aoiCoord (M_tilde := M_tilde) n t) (MeasurableSet.of_discrete (s :=
      {m : ℕ | k + 1 ≤ m}))
  have hint_ind (k : ℕ) : Integrable ((s k).indicator (fun _ ↦ w k)) μ :=
    (integrable_const (w k)).indicator (hs_meas k)
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 K, w k * (μ (s k)).toReal =
        ∫ ω, (∑ k ∈ Finset.Icc 1 K, (s k).indicator (fun _ ↦ w k) ω) ∂μ := by
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_ind k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hs_meas k), smul_eq_mul, mul_comm, Measure.real]
  have hint_cost : Integrable (fun ω ↦ estimationCost A W PBar ((ω t).1 n)) μ :=
    integrable_estimationCost_of_ae_le hW hPBar (hae.mono fun _ h ↦ h.2)
  rw [hsum_int, expectedSensorCost_def]
  refine integral_mono_ae (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_ind k) hint_cost ?_
  filter_upwards [hae] with ω ⟨h1, _⟩
  have hfilter : ∑ k ∈ Finset.Icc 1 K, (s k).indicator (fun _ ↦ w k) ω =
      ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k + 1 ≤ (ω t).1 n), w k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k + 1 ≤ (ω t).1 n
    · have hmem : ω ∈ s k := hk
      simp [Set.indicator, hmem, hk]
    · have hmem : ω ∉ s k := hk
      simp [Set.indicator, hmem, hk]
  rw [hfilter]
  have hsub : (Finset.Icc 1 K).filter (fun k ↦ k + 1 ≤ (ω t).1 n) ⊆
      Finset.Icc 1 ((ω t).1 n - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hw k).trans
    (hlower ((ω t).1 n) h1)

/-- Upper tail-sum bound on `expectedSensorCost` using the sharp AoI dichotomy
`(ω t).1 n ≤ t ∨ (ω t).1 n = ϕ₀_n + t`. -/
theorem expectedSensorCost_le_of_tail_bound {μ : Measure (ℕ → (N → ℕ) × M_tilde)}
    [IsProbabilityMeasure μ] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosSemidef) {n : N} {t ϕ₀_n : ℕ}
    (hae : ∀ᵐ ω ∂μ, 1 ≤ (ω t).1 n ∧ ((ω t).1 n ≤ t ∨ (ω t).1 n = ϕ₀_n + t))
    {bound tail : ℕ → ℝ} (hbound_nn : ∀ i, 0 ≤ bound i)
    (hbound : ∀ i, estimationCost A W PBar i ≤ bound i)
    (htail_lt : ∀ k < t, (μ {ω | k + 1 ≤ (ω t).1 n}).toReal ≤ tail k)
    (htail_top : (μ {ω | t + ϕ₀_n ≤ (ω t).1 n}).toReal ≤ tail t) :
    expectedSensorCost μ A W PBar n t ≤
      bound (t + ϕ₀_n) * tail t + ∑ k ∈ Finset.range t, bound (k + 1) * tail k := by
  let sTop : Set (ℕ → (N → ℕ) × M_tilde) := {ω | t + ϕ₀_n ≤ (ω t).1 n}
  let s : ℕ → Set (ℕ → (N → ℕ) × M_tilde) := fun k ↦ {ω | k + 1 ≤ (ω t).1 n}
  have hsTop_meas : MeasurableSet sTop :=
    (measurable_aoiCoord (M_tilde := M_tilde) n t)
      (MeasurableSet.of_discrete (s := {m : ℕ | t + ϕ₀_n ≤ m}))
  have hs_meas (k : ℕ) : MeasurableSet (s k) :=
    (measurable_aoiCoord (M_tilde := M_tilde) n t) (MeasurableSet.of_discrete (s :=
      {m : ℕ | k + 1 ≤ m}))
  have hint_top : Integrable (sTop.indicator (fun _ ↦ bound (t + ϕ₀_n))) μ :=
    (integrable_const _).indicator hsTop_meas
  have hint_s (k : ℕ) : Integrable ((s k).indicator (fun _ ↦ bound (k + 1))) μ :=
    (integrable_const _).indicator (hs_meas k)
  have hint_cost : Integrable (fun ω ↦ estimationCost A W PBar ((ω t).1 n)) μ := by
    refine integrable_estimationCost_of_ae_le hW hPBar (B := ϕ₀_n + t) ?_
    filter_upwards [hae] with ω ⟨_, hor⟩
    rcases hor with hle | heq <;> omega
  have hrhs_int :
      ∫ ω, (sTop.indicator (fun _ ↦ bound (t + ϕ₀_n)) ω +
          ∑ k ∈ Finset.range t, (s k).indicator (fun _ ↦ bound (k + 1)) ω) ∂μ =
        bound (t + ϕ₀_n) * (μ sTop).toReal +
          ∑ k ∈ Finset.range t, bound (k + 1) * (μ (s k)).toReal := by
    rw [integral_add hint_top (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_s k),
      integral_indicator_const _ hsTop_meas, smul_eq_mul, mul_comm,
      MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_s k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hs_meas k), smul_eq_mul, mul_comm, Measure.real]
  have hle_int : expectedSensorCost μ A W PBar n t ≤
      bound (t + ϕ₀_n) * (μ sTop).toReal +
        ∑ k ∈ Finset.range t, bound (k + 1) * (μ (s k)).toReal := by
    rw [expectedSensorCost_def, ← hrhs_int]
    refine integral_mono_ae hint_cost
      (hint_top.add (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_s k)) ?_
    filter_upwards [hae] with ω ⟨h1, hor⟩
    have htop_nn : 0 ≤ sTop.indicator (fun _ ↦ bound (t + ϕ₀_n)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ hbound_nn _) _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range t, (s k).indicator (fun _ ↦ bound (k + 1)) ω :=
      Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hbound_nn _) _
    rcases hor with hle | heq
    · set k₀ : ℕ := (ω t).1 n - 1
      have hk₀_mem : k₀ ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      have hk₀_eq : k₀ + 1 = (ω t).1 n := by omega
      have hsingle : bound ((ω t).1 n) ≤
          ∑ k ∈ Finset.range t, (s k).indicator (fun _ ↦ bound (k + 1)) ω := by
        have hterm : (s k₀).indicator (fun _ ↦ bound (k₀ + 1)) ω = bound ((ω t).1 n) := by
          have hmem : ω ∈ s k₀ := by change k₀ + 1 ≤ (ω t).1 n; omega
          simp [Set.indicator, hmem, hk₀_eq]
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun k ↦ (s k).indicator (fun _ ↦ bound (k + 1)) ω)
          (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hbound_nn _) _)
          hk₀_mem
      linarith [hbound ((ω t).1 n)]
    · have hmem : ω ∈ sTop := by change t + ϕ₀_n ≤ (ω t).1 n; omega
      have htop_eq : sTop.indicator (fun _ ↦ bound (t + ϕ₀_n)) ω = bound ((ω t).1 n) := by
        have heq' : t + ϕ₀_n = (ω t).1 n := by omega
        simp [Set.indicator, hmem, heq']
      linarith [hbound ((ω t).1 n)]
  refine hle_int.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left htail_top (hbound_nn _)
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_left (htail_lt k (Finset.mem_range.mp hk)) (hbound_nn _)

end ExpectedCost

/-! ### 4. Irreducible Channel Cesàro Convergence -/

section IrreducibleCesaro

/-- Every irreducible finite row-stochastic matrix `M_mat` admits a strictly positive stationary
probability distribution `π_M` to which all shifted Cesàro averages
`(1 / T) * ∑_{t = k + 1}^T (M_mat ^ (t - k)) h₀ i` converge as `T → ∞`. -/
theorem exists_pos_stationary_tendsto_cesaro_shifted {M_tilde : Type*}
    [Fintype M_tilde] [Nonempty M_tilde] [DecidableEq M_tilde]
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible) :
    ∃ π_M : M_tilde → ℝ,
      (∀ i, 0 < π_M i) ∧ (∑ i, π_M i = 1) ∧
      ∀ (h₀ i : M_tilde) (k : ℕ),
        Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T, (M_mat ^ (t - k)) h₀ i)
          atTop (𝓝 (π_M i)) := by
  have hStoch : IsStochasticMatrix M_mat :=
    ⟨hM.1, Matrix.sum_row_of_mem_rowStochastic hM⟩
  have hU : M_mat.IsUnichain := hM_irr.isUnichain hStoch
  refine ⟨hU.stationary, ?_, hU.isProbDist_stationary.sum_eq_one, ?_⟩
  · intro i
    rw [hU.stationary_pos_iff_mem_uniqueClosedClass, hM_irr.uniqueClosedClass_eq_univ hU]
    exact Set.mem_univ i
  · intro h₀ i k
    have hbase := hU.tendsto_cesaro_pow h₀ i
    let a : ℕ → ℝ := fun s ↦ (M_mat ^ s) h₀ i
    have ha_nn (s : ℕ) : 0 ≤ a s :=
      (Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow s).nonneg h₀ i
    have ha_le (s : ℕ) : a s ≤ 1 :=
      (Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow s).le_one h₀ i
    have hdiff_zero :
        Tendsto (fun T : ℕ ↦
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T, a (t - k) -
          (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, a s) atTop (𝓝 0) := by
      have hbound_zero : Tendsto (fun T : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [eventually_ge_atTop (k + 1)] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hreindex : ∑ t ∈ Finset.Icc (k + 1) T, a (t - k) =
          ∑ s ∈ Finset.Icc 1 (T - k), a s := by
        refine Finset.sum_bij (fun t _ ↦ t - k) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_Icc] at ht ⊢
          omega
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_Icc] at ht₁ ht₂
          omega
        · intro s hs
          simp only [Finset.mem_Icc] at hs
          refine ⟨s + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hreindex, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ)), one_div, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hT_pos.le
      rcases eq_or_ne k 0 with rfl | hk_ne
      · have hsplit1 : ∑ s ∈ Finset.range (T + 1), a s =
            a 0 + ∑ s ∈ Finset.Icc 1 T, a s := by
          have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 T) := by
            simp [Finset.disjoint_singleton_left]
          have hunion : {0} ∪ Finset.Icc 1 T = Finset.range (T + 1) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
            omega
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        have hsplit2 : ∑ s ∈ Finset.range (T + 1), a s =
            ∑ s ∈ Finset.range T, a s + a T := Finset.sum_range_succ a T
        have hsub : ∑ s ∈ Finset.Icc 1 (T - 0), a s - ∑ s ∈ Finset.range T, a s = a T - a 0 := by
          simp only [Nat.sub_zero]
          linarith
        rw [hsub]
        have := ha_nn T; have := ha_le T; have := ha_nn 0; have := ha_le 0
        rw [abs_le]
        push_cast
        constructor <;> linarith
      · have hsub_set : Finset.Icc 1 (T - k) ⊆ Finset.range T := by
          intro s hs
          simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
          omega
        have hsplit : ∑ s ∈ Finset.range T \ Finset.Icc 1 (T - k), a s +
            ∑ s ∈ Finset.Icc 1 (T - k), a s = ∑ s ∈ Finset.range T, a s :=
          Finset.sum_sdiff hsub_set
        have hdiff_eq : ∑ s ∈ Finset.range T, a s - ∑ s ∈ Finset.Icc 1 (T - k), a s =
            ∑ s ∈ Finset.range T \ Finset.Icc 1 (T - k), a s := by linarith
        have hdiff_nn : 0 ≤ ∑ s ∈ Finset.range T \ Finset.Icc 1 (T - k), a s :=
          Finset.sum_nonneg fun s _ ↦ ha_nn s
        have hcard : (Finset.range T \ Finset.Icc 1 (T - k)).card = k := by
          rw [Finset.card_sdiff_of_subset hsub_set, Finset.card_range, Nat.card_Icc]
          omega
        have hdiff_le : ∑ s ∈ Finset.range T \ Finset.Icc 1 (T - k), a s ≤ (k : ℝ) := by
          calc ∑ s ∈ Finset.range T \ Finset.Icc 1 (T - k), a s
              ≤ ∑ _s ∈ Finset.range T \ Finset.Icc 1 (T - k), (1 : ℝ) :=
                Finset.sum_le_sum fun s _ ↦ ha_le s
            _ = (k : ℝ) := by simp [hcard]
        rw [abs_sub_comm, hdiff_eq, abs_of_nonneg hdiff_nn]
        push_cast
        linarith
    have hadd := hdiff_zero.add hbase
    simpa [a] using hadd

end IrreducibleCesaro

end Papers.arxiv_2203_16826
