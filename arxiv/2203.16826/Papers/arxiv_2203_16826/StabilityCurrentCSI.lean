module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v3), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16826.PersistentSerial
public import Papers.arxiv_2203_16826.GreedyAndPreCycle

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Necessary and Sufficient Stability Condition under Known Current Channel State Information

This module formalizes **Theorem 1** (`\label{theo:main}`, `\label{eq:key1}`) and the
persistent serial scheduling action (`PersistentSerialScheduling`) on `currentCSILaw` from
Section III (`\label{sec:key}`) of Wanchun Liu, Daniel E. Quevedo, Branka Vucetic, and Yonghui Li,
*"Stability Conditions for Remote State Estimation of Multiple Systems over Semi-Markov Fading
Channels"* (`arXiv:2203.16826v3`), proved under standard Lean axioms (greedy frequency selection,
nonnegative spectral monotonicity, Lemma 2, and Lemma 3 live in
`Papers.«arxiv-2203.16826».GreedyAndPreCycle`):

1. **Theorem 1 (`\label{theo:main}`, `\label{eq:key1}`)**:
   `currentCSIExpectedCost` (the expected per-step estimation cost $\mathbb{E}[c_n(\phi_n(t))]$
   under `currentCSILaw`), necessity (`theorem1_necessity`, via Chapman–Kolmogorov failure runs,
   Lemma 1, Perron–Frobenius eigenvector of $\mathbf{V}^\star \tilde{\mathbf{M}}$, and irreducible
   channel Cesàro convergence), sufficiency (`theorem1_sufficiency`, via persistent serial greedy
   scheduling and exponential AoI tail decay), and both the uniform-initial-state equivalence
   (`theorem1_main_stability_iff`) and fixed-initial-state equivalence
   (`theorem1_currentCSI_stability_iff`) proving that there exists a valid stationary scheduling
   policy stabilizing the system if and only if
   $$\rho_{\max}^2 \lambda < 1.$$
2. **Persistent Serial Scheduling (`PersistentSerialScheduling`)**:
   round-robin active sensor pointer update `persistentSerialNextSensor`, single-step action
   `persistentSerialAction`, and contention-constraint proof
   `isValidSchedulingAction_persistentSerialAction`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

/-! ### 1. Theorem 1: Necessary and Sufficient Stability Condition
(`\label{theo:main}`, `\label{eq:key1}`) -/

section Theorem1MainStability

/-- Expected estimation cost $\mathbb{E}[c_n(\phi_n(t))]$ of process $n$ at time $t$ under the
current-CSI multi-sensor Markov chain `currentCSILaw` (`\label{sec:key}`, `\label{longterm}`). -/
noncomputable def currentCSIExpectedCost
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde)
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (n : N) (t : ℕ) : ℝ :=
  expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) (A n) (W n) (PBar n) n t

theorem currentCSIExpectedCost_def
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde)
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (n : N) (t : ℕ) :
    currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n t =
      expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) (A n) (W n) (PBar n) n t := by
  rfl

private theorem pow_mulVec_eq_pow_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {r : ℝ} {u : ι → ℝ}
    (hBu : B *ᵥ u = r • u) (k : ℕ) :
    (B ^ k) *ᵥ u = (r ^ k) • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBu, smul_smul, pow_succ',
      mul_comm]

private theorem currentCSIKernel_tail_prob_ge_of_perronVec
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) (n₀ : N)
    {r : ℝ} (hr_nn : 0 ≤ r) {u : M_tilde → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_le : ∀ i, u i ≤ 1)
    (hBu : (optimalPacketDropDiag d * M_mat) *ᵥ u = r • u)
    {k t : ℕ} (hkt : k + 1 ≤ t) :
    ∑ i : M_tilde, (M_mat ^ (t - k)) h₀ i * (r ^ k * u i) ≤
      ((currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n₀}).toReal := by
  let κ := currentCSIKernel d M_mat π
  let _ : IsMarkovKernel κ := isMarkovKernel_currentCSIKernel π hd hM
  let B := optimalPacketDropDiag d * M_mat
  have hB_nn : ∀ i j, 0 ≤ B i j := optimalPacketDropDiag_mul_nonneg hd hM.1
  have haoi_eq : ∀ {m : ℕ} {γ : N → Bool} (hγ : γ n₀ = false) (ϕ : N → ℕ) (h' : M_tilde),
      {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)
        (aoiNextVec γ ϕ, h') =
      {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)
        (ϕ, h') := by
    intro m γ hγ ϕ h'
    have hval : aoiNextVec γ ϕ n₀ = ϕ n₀ + 1 := by
      rw [aoiNextVec_apply, hγ, aoiNext_false]
    by_cases hm : m ≤ ϕ n₀
    · have hm1 : m + 1 ≤ aoiNextVec γ ϕ n₀ := by omega
      have hmem1 : (aoiNextVec γ ϕ, h') ∈ {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀} := hm1
      have hmem0 : (ϕ, h') ∈ {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀} := hm
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem0]; rfl
    · have hm1 : ¬ (m + 1 ≤ aoiNextVec γ ϕ n₀) := by omega
      have hmem1 : (aoiNextVec γ ϕ, h') ∉ {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀} := hm1
      have hmem0 : (ϕ, h') ∉ {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀} := hm
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem0]
  have hle_const : ∀ (g : M_tilde → ℝ≥0∞) (m : ℕ) (p : (N → ℕ) × M_tilde),
      {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p *
          ∑ h' : M_tilde, ENNReal.ofReal (B p.2 h') * g h' ≤
        ∫⁻ y, {x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 y * g y.2 ∂(κ p) := by
    intro g m ⟨ϕ, h⟩
    dsimp only [κ]
    rw [lintegral_currentCSIKernel]
    let failSet : Finset (N → Bool) := Finset.univ.filter (fun γ : N → Bool ↦ γ n₀ = false)
    have hfilt :
        ∑ γ ∈ failSet, ∑ h' : M_tilde,
          ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') *
            ({x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 (aoiNextVec γ ϕ, h') * g h') ≤
        ∑ γ : N → Bool, ∑ h' : M_tilde,
          ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') *
            ({x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 (aoiNextVec γ ϕ, h') *
              g h') :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine le_trans ?_ hfilt
    have hrewrite :
        ∑ γ ∈ failSet, ∑ h' : M_tilde,
          ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') *
            ({x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 (aoiNextVec γ ϕ, h') * g h') =
        {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 (ϕ, h) *
          ∑ h' : M_tilde,
            ENNReal.ofReal (sensorDropProb d h (π ϕ h) n₀ * M_mat h h') * g h' := by
      have hcomm :
          ∑ γ ∈ failSet, ∑ h' : M_tilde,
            ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') *
              ({x : (N → ℕ) × M_tilde | m + 1 ≤ x.1 n₀}.indicator 1 (aoiNextVec γ ϕ, h') *
                g h') =
          ∑ γ ∈ failSet, ∑ h' : M_tilde,
            {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 (ϕ, h) *
              (ENNReal.ofReal (receptionProb d h (π ϕ h) γ * M_mat h h') * g h') := by
        refine Finset.sum_congr rfl fun γ hγ ↦ Finset.sum_congr rfl fun h' _ ↦ ?_
        rw [haoi_eq (Finset.mem_filter.mp hγ).2 ϕ h']
        ac_rfl
      rw [hcomm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun h' _ ↦ ?_)
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun γ _ ↦
        mul_nonneg (receptionProb_nonneg hd h (π ϕ h) γ) (hM.1 h h'),
        ← Finset.sum_mul, sum_receptionProb_filter_false]
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h' _ ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) bot_le
    dsimp [B]
    rw [optimalPacketDropDiag_mul_apply]
    refine mul_le_mul_of_nonneg_right ?_ (hM.1 h h')
    cases hact : π ϕ h n₀ with
    | none =>
      rw [sensorDropProb_none d h hact]
      exact (minDropProb_mem_Icc hd h).2
    | some m_freq =>
      rw [sensorDropProb_some d h hact]
      exact minDropProb_le d h m_freq
  let stepIter : ℕ → M_tilde → ℝ≥0∞ :=
    fun j h ↦ ∑ z : M_tilde, ENNReal.ofReal ((B ^ j) h z)
  have hstepIter_zero : ∀ h, stepIter 0 h = 1 := by
    intro h
    dsimp only [stepIter]
    rw [pow_zero, Finset.sum_eq_single h]
    · simp
    · intro z _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  have hstepIter_succ : ∀ j h,
      stepIter (j + 1) h = ∑ h' : M_tilde, ENNReal.ofReal (B h h') * stepIter j h' := by
    intro j h
    dsimp only [stepIter]
    calc ∑ z : M_tilde, ENNReal.ofReal ((B ^ (j + 1)) h z)
        = ∑ z : M_tilde, ∑ h' : M_tilde, ENNReal.ofReal (B h h' * (B ^ j) h' z) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [pow_succ', Matrix.mul_apply,
            ENNReal.ofReal_sum_of_nonneg fun h' _ ↦
              mul_nonneg (hB_nn h h') (Matrix.pow_apply_nonneg hB_nn j h' z)]
      _ = ∑ h' : M_tilde, ∑ z : M_tilde, ENNReal.ofReal (B h h' * (B ^ j) h' z) :=
          Finset.sum_comm
      _ = ∑ h' : M_tilde, ENNReal.ofReal (B h h') * ∑ z : M_tilde,
        ENNReal.ofReal ((B ^ j) h' z) := by
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [ENNReal.ofReal_mul (hB_nn h h')]
  have hrec : ∀ (j m : ℕ) (p : (N → ℕ) × M_tilde),
      {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * stepIter j p.2 ≤
        ((κ ^ j) p) {y | m + j ≤ y.1 n₀} := by
    intro j
    induction j with
    | zero =>
      intro m p
      rw [hstepIter_zero, mul_one, pow_zero, add_zero]
      change {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p ≤
        (Kernel.id p) {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀}
      rw [Kernel.id_apply]
      by_cases hp : m ≤ p.1 n₀
      · have hmem : p ∈ {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀} := hp
        simp [Set.indicator, hmem]
      · have hmem : p ∉ {y : (N → ℕ) × M_tilde | m ≤ y.1 n₀} := hp
        simp [Set.indicator, hmem]
    | succ j ih =>
      intro m p
      have hmeas_S : MeasurableSet {y : (N → ℕ) × M_tilde | m + (j + 1) ≤ y.1 n₀} :=
        (MeasurableSet.of_discrete (s := {x : ℕ | m + (j + 1) ≤ x})).preimage
          ((measurable_pi_apply n₀).comp measurable_fst)
      have hmeas_ind : Measurable
          ({y : (N → ℕ) × M_tilde | m + (j + 1) ≤ y.1 n₀}.indicator
            (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
        (measurable_indicator_const_iff 1).mpr hmeas_S
      have hpow_comp : κ ^ (j + 1) = (κ ^ j) ∘ₖ κ := by rw [Kernel.pow_add, pow_one]
      rw [← lintegral_indicator_one hmeas_S, hpow_comp, Kernel.lintegral_comp _ _ _ hmeas_ind]
      have hrewrite :
          {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p * stepIter (j + 1) p.2 =
            {x : (N → ℕ) × M_tilde | m ≤ x.1 n₀}.indicator 1 p *
              ∑ h' : M_tilde, ENNReal.ofReal (B p.2 h') * stepIter j h' := by
        rw [hstepIter_succ]
      rw [hrewrite]
      refine (hle_const (stepIter j) m p).trans (lintegral_mono fun y ↦ ?_)
      have hy := ih (m + 1) y
      have hadd : m + 1 + j = m + (j + 1) := by omega
      rw [hadd] at hy
      rw [← lintegral_indicator_one hmeas_S] at hy
      exact hy
  have hu_bound : ∀ h : M_tilde, ENNReal.ofReal (r ^ k * u h) ≤ stepIter k h := by
    intro h
    dsimp only [stepIter]
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ Matrix.pow_apply_nonneg hB_nn k h z]
    refine ENNReal.ofReal_le_ofReal ?_
    have heig := congrFun (pow_mulVec_eq_pow_smul_real B hBu k) h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    rw [← heig]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu_le z)
      (Matrix.pow_apply_nonneg hB_nn k h z)
  have hmeas_set : MeasurableSet {y : (N → ℕ) × M_tilde | k + 1 ≤ y.1 n₀} :=
    (MeasurableSet.of_discrete (s := {x : ℕ | k + 1 ≤ x})).preimage
      ((measurable_pi_apply n₀).comp measurable_fst)
  have hmeas_ind : Measurable
      ({y : (N → ℕ) × M_tilde | k + 1 ≤ y.1 n₀}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hmeas_set
  have hmap : (currentCSILaw d M_mat π hd hM ϕ₀ h₀).map (fun ω ↦ ω t) = (κ ^ t) (ϕ₀, h₀) := by
    rw [currentCSILaw_def]
    change (TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) κ).map
      (fun ω ↦ ω t) = _
    rw [MeasureTheory.Measure.markovChainLaw_map_eval]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
  have hlaw_eq :
      (currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n₀} =
        ((κ ^ t) (ϕ₀, h₀)) {y | k + 1 ≤ y.1 n₀} := by
    rw [← show (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω t) ⁻¹'
        {y : (N → ℕ) × M_tilde | k + 1 ≤ y.1 n₀} =
        {ω : ℕ → (N → ℕ) × M_tilde | k + 1 ≤ (ω t).1 n₀} from rfl,
      ← Measure.map_apply (measurable_pi_apply t) hmeas_set, hmap]
  have hsplit_t : t = k + (t - k) := by omega
  have hpow_comp : κ ^ t = (κ ^ k) ∘ₖ (κ ^ (t - k)) := by
    conv_lhs => rw [hsplit_t]
    rw [Kernel.pow_add]
  have _ : IsProbabilityMeasure ((κ ^ (t - k)) (ϕ₀, h₀)) :=
    IsMarkovKernel.isProbabilityMeasure (ϕ₀, h₀)
  have hae_one_le : ∀ᵐ p ∂((κ ^ (t - k)) (ϕ₀, h₀)), 1 ≤ p.1 n₀ := by
    rw [ae_iff]
    have h1 := currentCSIKernel_pow_apply_one_le_aoi d M_mat π hd hM hϕ₀ h₀ (t - k) n₀
    change ((κ ^ (t - k)) (ϕ₀, h₀)) {p | 1 ≤ p.1 n₀} = 1 at h1
    have hmeas_m : MeasurableSet {p : (N → ℕ) × M_tilde | 1 ≤ p.1 n₀} :=
      (MeasurableSet.of_discrete (s := {x : ℕ | 1 ≤ x})).preimage
        ((measurable_pi_apply n₀).comp measurable_fst)
    exact (prob_compl_eq_zero_iff hmeas_m).mpr h1
  have hck : ∫⁻ p, ENNReal.ofReal (r ^ k * u p.2) ∂((κ ^ (t - k)) (ϕ₀, h₀)) ≤
      (currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n₀} := by
    rw [hlaw_eq, hpow_comp, ← lintegral_indicator_one hmeas_set,
      Kernel.lintegral_comp _ _ _ hmeas_ind]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_one_le] with p hp
    rw [lintegral_indicator_one hmeas_set]
    have hp1 : 1 ≤ p.1 n₀ := hp
    have hind1 : {x : (N → ℕ) × M_tilde | 1 ≤ x.1 n₀}.indicator (1 : (N → ℕ) × M_tilde →
      ℝ≥0∞) p = 1 := by
      simp [Set.indicator, hp1]
    have hrec1 := hrec k 1 p
    rw [hind1, one_mul, add_comm 1 k] at hrec1
    exact (hu_bound p.2).trans hrec1
  have hlint_lhs :
      ∫⁻ p, ENNReal.ofReal (r ^ k * u p.2) ∂((κ ^ (t - k)) (ϕ₀, h₀)) =
        ENNReal.ofReal (∑ i : M_tilde, (M_mat ^ (t - k)) h₀ i * (r ^ k * u i)) := by
    have hch := currentCSIKernel_pow_lintegral_channel d M_mat π hd hM ϕ₀ h₀ (t - k)
      (fun i ↦ ENNReal.ofReal (r ^ k * u i))
    change ∫⁻ p, ENNReal.ofReal (r ^ k * u p.2) ∂((κ ^ (t - k)) (ϕ₀, h₀)) =
      ∑ i : M_tilde, ENNReal.ofReal ((M_mat ^ (t - k)) h₀ i) * ENNReal.ofReal (r ^ k * u i) at hch
    rw [hch, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg
      ((Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow (t - k)).nonneg h₀ i)
      (mul_nonneg (pow_nonneg hr_nn k) (hu_nn i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul
      ((Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow (t - k)).nonneg h₀ i)]
  rw [hlint_lhs] at hck
  have _ : IsProbabilityMeasure (currentCSILaw d M_mat π hd hM ϕ₀ h₀) :=
    isProbabilityMeasure_currentCSILaw d M_mat π hd hM ϕ₀ h₀
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hck
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    ((Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow (t - k)).nonneg h₀ i)
    (mul_nonneg (pow_nonneg hr_nn k) (hu_nn i)))] at hto

private theorem not_sensorLongTermCost_lt_top_of_tail_weights
    {N M_tilde M_freq l : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde] [Nonempty M_tilde]
    [Fintype M_freq] [Nonempty M_freq] [Fintype l]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde)
    (A W PBar : Matrix l l ℝ) (hW : W.PosSemidef) (hPBar : PBar.PosSemidef)
    (n₀ : N) {r : ℝ} (hr_nn : 0 ≤ r) {u : M_tilde → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_le : ∀ i, u i ≤ 1) (hu_pos : ∃ i₀, 0 < u i₀)
    (hBu : (optimalPacketDropDiag d * M_mat) *ᵥ u = r • u)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hlower : ∀ i, 1 ≤ i → ∑ k ∈ Finset.Icc 1 (i - 1), w k ≤ estimationCost A W PBar i)
    (hdiv_true : ∀ (c_u : ℝ), 0 < c_u → ∀ M : ℝ, ∃ K : ℕ,
      M ≤ ∑ k ∈ Finset.Icc 1 K, w k * (c_u * r ^ k)) :
    ¬ sensorLongTermCost
        (expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) A W PBar n₀) < ⊤ := by
  let μ := currentCSILaw d M_mat π hd hM ϕ₀ h₀
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_currentCSILaw d M_mat π hd hM ϕ₀ h₀
  obtain ⟨π_M, hπ_pos, _, hcesaro⟩ := exists_pos_stationary_tendsto_cesaro_shifted hM hM_irr
  obtain ⟨i₀, hi₀⟩ := hu_pos
  set c_u : ℝ := ∑ i : M_tilde, π_M i * u i
  have hc_u_pos : 0 < c_u :=
    lt_of_lt_of_le (mul_pos (hπ_pos i₀) hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hπ_pos i).le (hu_nn i)) (Finset.mem_univ i₀))
  intro hlt
  set M : ℝ := (sensorLongTermCost (expectedSensorCost μ A W PBar n₀)).toReal + 1
  obtain ⟨K, hK⟩ := hdiv_true c_u hc_u_pos M
  have hlim_k : ∀ k ∈ Finset.Icc 1 K, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      w k * (c_u * r ^ k) - ε ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          w k * (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal := by
    intro k _ ε hε
    by_cases hwk : w k = 0
    · filter_upwards [eventually_ge_atTop 1] with T hT1
      simp only [hwk, zero_mul, Finset.sum_const_zero, mul_zero]
      linarith
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hwk)
      have htend_sum : Tendsto (fun T : ℕ ↦
          ∑ i : M_tilde, ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
            (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i)) atTop
          (𝓝 (∑ i : M_tilde, π_M i * (r ^ k * u i))) :=
        tendsto_finsetSum Finset.univ fun i _ ↦ (hcesaro h₀ i k).mul_const _
      have hsum_eq : ∑ i : M_tilde, π_M i * (r ^ k * u i) = c_u * r ^ k := by
        dsimp [c_u]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq] at htend_sum
      have htend_w : Tendsto (fun T : ℕ ↦
          w k * ∑ i : M_tilde, ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
            (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i)) atTop
          (𝓝 (w k * (c_u * r ^ k))) :=
        htend_sum.const_mul (w k)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend_w ε hε
      refine eventually_atTop.mpr ⟨max N₁ (k + 1), fun T hT ↦ ?_⟩
      have hT_N₁ : N₁ ≤ T := le_trans (le_max_left _ _) hT
      have hT_k1 : k + 1 ≤ T := le_trans (le_max_right _ _) hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hclose := (abs_sub_lt_iff.mp (hN₁ T hT_N₁)).2
      have hsub_Icc : Finset.Icc (k + 1) T ⊆ Finset.Icc 1 T := by
        intro t ht
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      have hchain :
          w k * ∑ i : M_tilde, ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
            (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i) ≤
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            w k * (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal := by
        have hswap :
            w k * ∑ i : M_tilde, ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
              (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i) =
            (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
              w k * ∑ i : M_tilde, (M_mat ^ (t - k)) h₀ i * (r ^ k * u i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have hinner (i : M_tilde) :
              w k * (((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
                (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i)) =
              ∑ t ∈ Finset.Icc (k + 1) T,
                (1 / (T : ℝ)) * (w k * ((M_mat ^ (t - k)) h₀ i * (r ^ k * u i))) := by
            rw [show w k * (((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
                (M_mat ^ (t - k)) h₀ i) * (r ^ k * u i)) =
              ((1 / (T : ℝ)) * (w k * (r ^ k * u i))) *
                ∑ t ∈ Finset.Icc (k + 1) T, (M_mat ^ (t - k)) h₀ i from by ring,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
        rw [hswap]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
          (currentCSIKernel_tail_prob_ge_of_perronVec d M_mat π hd hM hϕ₀ h₀ n₀ hr_nn
            hu_nn hu_le hBu (Finset.mem_Icc.mp ht).1) hwk_pos.le) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun t _ _ ↦
          mul_nonneg hwk_pos.le ENNReal.toReal_nonneg
      linarith
  have hlimsup_le :
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 K, w k * (c_u * r ^ k)) ≤
        sensorLongTermCost (expectedSensorCost μ A W PBar n₀) := by
    rw [sensorLongTermCost_def]
    refine ofReal_sum_le_limsup_of_eventually_ge K
      (fun k ↦ w k * (c_u * r ^ k))
      (fun k T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        w k * (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal)
      (fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        expectedSensorCost μ A W PBar n₀ t)
      (fun T hT ↦ ?_) hlim_k
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
    exact tail_sum_le_expectedSensorCost hW hPBar
      (B_aoi := ϕ₀ n₀ + t)
      (by filter_upwards [currentCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ t] with ω hω
          exact ⟨(hω n₀).1 (hϕ₀ n₀), (hω n₀).2⟩)
      hw hlower K
  have hM_le : ENNReal.ofReal M ≤ sensorLongTermCost (expectedSensorCost μ A W PBar n₀) :=
    (ENNReal.ofReal_le_ofReal hK).trans hlimsup_le
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have htoReal : M ≤ (sensorLongTermCost (expectedSensorCost μ A W PBar n₀)).toReal := by
    simpa [ENNReal.toReal_ofReal hM_nn] using ENNReal.toReal_mono hlt.ne hM_le
  dsimp [M] at htoReal
  linarith

/-- **Theorem 1, Necessity (`\label{theo:main}`, `\label{eq:key1}`)**: if an irreducible
current-CSI multi-sensor remote estimation system is average mean-square stable under some
stationary scheduling policy $\pi$, then
$$\rho_{\max}^2 \lambda < 1.$$ -/
theorem theorem1_necessity
    {N M_tilde M_freq : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde] [Nonempty M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hstable : IsAverageMeanSquareStable
      (currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) :
    maxProcessSpectralRadius A ^ 2 * criticalLambda d M_mat < 1 := by
  obtain ⟨n₀, hn₀⟩ := exists_perronRoot_eq_maxProcessSpectralRadius A
  rw [← hn₀]
  set ρ₀ : ℝ := (A n₀).perronRoot
  by_cases hρ₀ : ρ₀ = 0
  · rw [hρ₀, sq, zero_mul, zero_mul]
    exact zero_lt_one
  · have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_ne (Matrix.perronRoot_nonneg (A n₀)) (Ne.symm hρ₀)
    by_contra! hge
    have hlam_le : criticalLambda d M_mat ≤ 1 := criticalLambda_le_one hd hM
    have hρ₀_ge : 1 ≤ ρ₀ := by
      by_contra! hlt1
      have hsq_lt : ρ₀ ^ 2 < 1 := by nlinarith
      have hprod_lt : ρ₀ ^ 2 * criticalLambda d M_mat < 1 :=
        (mul_le_mul_of_nonneg_left hlam_le (sq_nonneg ρ₀)).trans_lt (by linarith)
      linarith
    set B : Matrix M_tilde M_tilde ℝ := optimalPacketDropDiag d * M_mat
    obtain ⟨r, hr_nn, hr_spec, v_eig, hv_nn, hv_ne, hBv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (optimalPacketDropDiag_mul_nonneg hd hM.1)
    have hr_eq : r = criticalLambda d M_mat := by
      rw [criticalLambda_def, Matrix.perronRoot_def, hr_spec, ENNReal.toReal_ofReal hr_nn]
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hv_ne
    have hi₀_pos : 0 < v_eig i₀ := lt_of_le_of_ne (hv_nn i₀) (Ne.symm hi₀_ne)
    set uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty v_eig
    have hv_le (j : M_tilde) : v_eig j ≤ uMax := Finset.le_sup' v_eig (Finset.mem_univ j)
    have huMax_pos : 0 < uMax := hi₀_pos.trans_le (hv_le i₀)
    let u : M_tilde → ℝ := fun i ↦ v_eig i / uMax
    have hu_nn (i : M_tilde) : 0 ≤ u i := div_nonneg (hv_nn i) huMax_pos.le
    have hu_le (i : M_tilde) : u i ≤ 1 := (div_le_one huMax_pos).mpr (hv_le i)
    have hu_pos : ∃ i₀, 0 < u i₀ := ⟨i₀, div_pos hi₀_pos huMax_pos⟩
    have hBu : B *ᵥ u = r • u := by
      ext i
      have heig := congrFun hBv i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at heig ⊢
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, heig, mul_div_assoc]
    have hlt_top : sensorLongTermCost
        (expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀)
          (A n₀) (W n₀) (PBar n₀) n₀) < ⊤ :=
      (isAverageMeanSquareStable_iff_forall _).mp hstable n₀
    rcases lt_or_eq_of_le hρ₀_ge with hρ₀_gt | hρ₀_eq
    · obtain ⟨η, hη_pos, hlo⟩ :=
        lemma1_estimationCost_lower_bound (A n₀) (hW n₀).posSemidef (hPBar n₀)
      have hρ_sq_gt : 1 < ρ₀ ^ 2 := by nlinarith
      let w : ℕ → ℝ := fun k ↦ η * (ρ₀ ^ 2 - 1) * ρ₀ ^ (2 * k)
      have hw_nn (k : ℕ) : 0 ≤ w k := by
        dsimp [w]
        have : 0 < ρ₀ ^ 2 - 1 := sub_pos.mpr hρ_sq_gt
        positivity
      have hlower (i : ℕ) (hi : 1 ≤ i) :
          ∑ k ∈ Finset.Icc 1 (i - 1), w k ≤ estimationCost (A n₀) (W n₀) (PBar n₀) i := by
        have hsum_w : ∑ k ∈ Finset.Icc 1 (i - 1), w k = η * (ρ₀ ^ (2 * i) - ρ₀ ^ 2) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
          induction m with
          | zero => simp [w]
          | succ m ih =>
            have hsub : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by omega
            have hle_m : 1 ≤ (1 + m - 1) + 1 := by omega
            rw [hsub, Finset.sum_Icc_succ_top hle_m, ih (by omega)]
            dsimp [w]
            have hexp : 2 * (1 + (m + 1)) = 2 * (1 + m) + 2 := by omega
            have heq_idx : 1 + m - 1 + 1 = 1 + m := by omega
            rw [heq_idx, hexp, pow_add, pow_two]
            ring
        have hle_last : η * (ρ₀ ^ (2 * i) - ρ₀ ^ 2) ≤ η * ρ₀ ^ (2 * i) := by
          have : 0 ≤ η * ρ₀ ^ 2 := by positivity
          linarith
        exact (hsum_w.trans_le hle_last).trans (hlo i)
      refine absurd hlt_top (not_sensorLongTermCost_lt_top_of_tail_weights d M_mat π hd hM hM_irr
        hϕ₀ h₀ (A n₀) (W n₀) (PBar n₀) (hW n₀).posSemidef (hPBar n₀).posSemidef n₀ hr_nn
        hu_nn hu_le hu_pos hBu hw_nn hlower ?_)
      intro c_u hc_u M
      have hbase_pos : 0 < η * (ρ₀ ^ 2 - 1) * c_u := by
        have : 0 < ρ₀ ^ 2 - 1 := sub_pos.mpr hρ_sq_gt
        positivity
      obtain ⟨K, hK⟩ := exists_nat_gt (max 0 M / (η * (ρ₀ ^ 2 - 1) * c_u))
      refine ⟨K, ?_⟩
      have hge1 : 1 ≤ ρ₀ ^ 2 * r := by rwa [hr_eq]
      have hterm_ge (k : ℕ) : η * (ρ₀ ^ 2 - 1) * c_u ≤ w k * (c_u * r ^ k) := by
        have h1 : (1 : ℝ) ≤ (ρ₀ ^ 2 * r) ^ k := one_le_pow₀ hge1
        have heq : w k * (c_u * r ^ k) = (η * (ρ₀ ^ 2 - 1) * c_u) * (ρ₀ ^ 2 * r) ^ k := by
          dsimp [w]
          rw [mul_pow, pow_mul]
          ring
        rw [heq]
        nlinarith
      calc M ≤ max 0 M := le_max_right 0 M
        _ ≤ (K : ℝ) * (η * (ρ₀ ^ 2 - 1) * c_u) := by
            rw [div_lt_iff₀ hbase_pos] at hK
            exact hK.le
        _ = ∑ _k ∈ Finset.Icc 1 K, (η * (ρ₀ ^ 2 - 1) * c_u) := by simp [Nat.card_Icc]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, w k * (c_u * r ^ k) := Finset.sum_le_sum fun k _ ↦ hterm_ge k
    · obtain ⟨η, hη_pos, hlo⟩ :=
        lemma1_estimationCost_linear_lower_bound_of_one_le (A n₀) (hW n₀)
          (hPBar n₀).posSemidef hρ₀_ge
      have hr1 : r = 1 := by
        refine le_antisymm (hr_eq ▸ hlam_le) ?_
        have h1 : 1 ≤ ρ₀ ^ 2 * r := by rwa [hr_eq]
        rw [← hρ₀_eq] at h1
        linarith
      let w : ℕ → ℝ := fun _ ↦ η
      have hlower (i : ℕ) (hi : 1 ≤ i) :
          ∑ k ∈ Finset.Icc 1 (i - 1), w k ≤ estimationCost (A n₀) (W n₀) (PBar n₀) i := by
        have hsum_w : ∑ k ∈ Finset.Icc 1 (i - 1), w k = ((i - 1 : ℕ) : ℝ) * η := by
          simp [w, Nat.card_Icc]
        have hi_le : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
        calc ∑ k ∈ Finset.Icc 1 (i - 1), w k
            = ((i - 1 : ℕ) : ℝ) * η := hsum_w
          _ ≤ η * (i : ℝ) := by nlinarith
          _ ≤ estimationCost (A n₀) (W n₀) (PBar n₀) i := hlo i
      refine absurd hlt_top (not_sensorLongTermCost_lt_top_of_tail_weights d M_mat π hd hM hM_irr
        hϕ₀ h₀ (A n₀) (W n₀) (PBar n₀) (hW n₀).posSemidef (hPBar n₀).posSemidef n₀ hr_nn
        hu_nn hu_le hu_pos hBu (fun _ ↦ hη_pos.le) hlower ?_)
      intro c_u hc_u M
      have hbase_pos : 0 < η * c_u := mul_pos hη_pos hc_u
      obtain ⟨K, hK⟩ := exists_nat_gt (max 0 M / (η * c_u))
      refine ⟨K, ?_⟩
      calc M ≤ max 0 M := le_max_right 0 M
        _ ≤ (K : ℝ) * (η * c_u) := by
            rw [div_lt_iff₀ hbase_pos] at hK
            exact hK.le
        _ = ∑ k ∈ Finset.Icc 1 K, w k * (c_u * r ^ k) := by
            simp [w, hr1, Nat.card_Icc]

private theorem persistentSerial_kernel_pow_tail_le_exp_of_le
    {N M_tilde M_freq : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {C_run ρ_run : ℝ} (hC_ge : 1 ≤ C_run) (hρ_pos : 0 < ρ_run) (hρ_lt : ρ_run < 1)
    (hrun : ∀ (m : ℕ) (ϕ : N → ℕ) (h : M_tilde),
      ∑ h' : M_tilde,
        persistentSerialFailRun e (fun _ ↦ optimalPacketDropDiag d * M_mat) m ϕ h h' ≤
          C_run * ρ_run ^ m)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ m, 1 ≤ ϕ₀ m) (h₀ : M_tilde) (n : N) {k t : ℕ} (hkt : k ≤ t) :
    ((currentCSILaw d M_mat (persistentSerialPolicyOf e (fun _ h ↦ greedyFreqSelection d h))
        hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n}).toReal ≤
      (C_run / ρ_run) ^ Fintype.card N * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) := by
  let π := persistentSerialPolicyOf e (fun _ h ↦ greedyFreqSelection d h)
  let κ := currentCSIKernel d M_mat π
  let _ : IsMarkovKernel κ := isMarkovKernel_currentCSIKernel π hd hM
  let failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ := fun _ ↦ optimalPacketDropDiag d * M_mat
  let succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ :=
    fun _ ↦ (1 - optimalPacketDropDiag d) * M_mat
  have hκ : ∀ (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞),
      ∫⁻ y, f y ∂(κ (ϕ, h)) =
        ∑ h' : M_tilde,
          (ENNReal.ofReal (failMat ϕ h h') * f (persistentSerialStepAoi e ϕ false, h') +
            ENNReal.ofReal (succMat ϕ h h') * f (persistentSerialStepAoi e ϕ true, h')) := by
    intro ϕ h f
    dsimp only [κ, π]
    rw [lintegral_currentCSIKernel_persistentSerial]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    simp [failMat, succMat, dropProb_greedyFreqSelection, one_sub_optimalPacketDropDiag_mul_apply]
  have hsucc_row : ∀ ϕ h, ∑ h' : M_tilde, succMat ϕ h h' ≤ 1 := by
    intro ϕ h
    dsimp [succMat]
    simp_rw [one_sub_optimalPacketDropDiag_mul_apply, ← Finset.mul_sum,
      sum_row_of_mem_rowStochastic hM h, mul_one]
    have hnn := (minDropProb_mem_Icc hd h).1
    linarith
  set B : ℝ := (C_run / ρ_run) ^ Fintype.card N * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ C_run / ρ_run := div_nonneg (zero_le_one.trans hC_ge) hρ_pos.le
    positivity
  have hmeas_set : MeasurableSet {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n} :=
    (MeasurableSet.of_discrete (s := {m : ℕ | k + 1 ≤ m})).preimage
      ((measurable_pi_apply n).comp measurable_fst)
  have hmap : (currentCSILaw d M_mat π hd hM ϕ₀ h₀).map (fun ω ↦ ω t) = (κ ^ t) (ϕ₀, h₀) := by
    rw [currentCSILaw_def]
    change (TauCeti.Probability.markovChainLaw (Measure.dirac (ϕ₀, h₀)) κ).map
      (fun ω ↦ ω t) = _
    rw [MeasureTheory.Measure.markovChainLaw_map_eval]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
  have hlaw_eq :
      (currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n} =
        ((κ ^ t) (ϕ₀, h₀)) {p | k + 1 ≤ p.1 n} := by
    rw [← show (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω t) ⁻¹'
        {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n} =
        {ω : ℕ → (N → ℕ) × M_tilde | k + 1 ≤ (ω t).1 n} from rfl,
      ← Measure.map_apply (measurable_pi_apply t) hmeas_set, hmap]
  have hsplit_t : t = k + (t - k) := by omega
  have hpow_comp : κ ^ t = (κ ^ k) ∘ₖ (κ ^ (t - k)) := by
    conv_lhs => rw [hsplit_t]
    rw [Kernel.pow_add]
  have hmeas_ind : Measurable
      ({p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hmeas_set
  have _ : IsProbabilityMeasure ((κ ^ (t - k)) (ϕ₀, h₀)) :=
    IsMarkovKernel.isProbabilityMeasure (ϕ₀, h₀)
  have hae_one_le : ∀ᵐ p ∂((κ ^ (t - k)) (ϕ₀, h₀)), ∀ m : N, 1 ≤ p.1 m := by
    rw [ae_iff]
    have hcompl_eq : {p : (N → ℕ) × M_tilde | ¬ ∀ m : N, 1 ≤ p.1 m} =
        ⋃ m : N, {p : (N → ℕ) × M_tilde | 1 ≤ p.1 m}ᶜ := by
      ext p; simp
    rw [hcompl_eq]
    refine measure_iUnion_null fun m ↦ ?_
    have h1 := currentCSIKernel_pow_apply_one_le_aoi d M_mat π hd hM hϕ₀ h₀ (t - k) m
    change ((κ ^ (t - k)) (ϕ₀, h₀)) {p | 1 ≤ p.1 m} = 1 at h1
    have hmeas_m : MeasurableSet {p : (N → ℕ) × M_tilde | 1 ≤ p.1 m} :=
      (MeasurableSet.of_discrete (s := {x : ℕ | 1 ≤ x})).preimage
        ((measurable_pi_apply m).comp measurable_fst)
    rwa [prob_compl_eq_zero_iff hmeas_m]
  have hmeas_le : ((κ ^ t) (ϕ₀, h₀)) {p | k + 1 ≤ p.1 n} ≤ ENNReal.ofReal B := by
    rw [hpow_comp, ← lintegral_indicator_one hmeas_set, Kernel.lintegral_comp _ _ _ hmeas_ind]
    have hstep : ∀ᵐ p ∂((κ ^ (t - k)) (ϕ₀, h₀)),
        ∫⁻ y, {p | k + 1 ≤ p.1 n}.indicator 1 y ∂((κ ^ k) p) ≤ ENNReal.ofReal B := by
      filter_upwards [hae_one_le] with ⟨ϕ', h'⟩ hϕ'
      rw [lintegral_indicator_one hmeas_set]
      have hexp := persistentSerial_kernel_pow_tail_le_exp e
        (fun _ i j ↦ optimalPacketDropDiag_mul_nonneg hd hM.1 i j)
        (fun _ i j ↦ one_sub_optimalPacketDropDiag_mul_nonneg hd hM.1 i j)
        hsucc_row hC_ge hρ_pos hρ_lt hrun κ hκ k hϕ' h' n
      have _ : IsProbabilityMeasure ((κ ^ k) (ϕ', h')) :=
        IsMarkovKernel.isProbabilityMeasure (ϕ', h')
      have hfin : ((κ ^ k) (ϕ', h')) {x | k + 1 ≤ x.1 n} ≠ ⊤ := measure_ne_top _ _
      exact (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal hexp)
    calc ∫⁻ p, ∫⁻ y, {p | k + 1 ≤ p.1 n}.indicator 1 y ∂((κ ^ k) p) ∂((κ ^ (t - k)) (ϕ₀, h₀))
        ≤ ∫⁻ _p, ENNReal.ofReal B ∂((κ ^ (t - k)) (ϕ₀, h₀)) := lintegral_mono_ae hstep
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  rw [hlaw_eq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal hB_nn] at hto

private theorem summable_nat_add_one_pow_mul_pow (d : ℕ) {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ d * q ^ k) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    simp [hk0]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq_nn]; exact hq_lt
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d * q ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d hnorm)
    refine (h1.mul_left q⁻¹).congr fun k ↦ ?_
    push_cast
    rw [pow_succ', show q⁻¹ * ((k + 1 : ℝ) ^ d * (q * q ^ k)) =
      (q⁻¹ * q) * ((k + 1 : ℝ) ^ d * q ^ k) from by ring, inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Theorem 1, Sufficiency (`\label{theo:main}`, `\label{eq:key1}`)**: if $\rho_{\max}^2 \lambda
< 1$, then the persistent serial greedy scheduling policy stabilizes the multi-sensor remote
estimation system (`IsAverageMeanSquareStable`) for every initial AoI vector $\bm{\phi}_0 \ge 1$
and initial channel state $\tilde{h}_0 \in \tilde{\mathcal{M}}$. -/
theorem theorem1_sufficiency
    {N M_tilde M_freq : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosSemidef) (hPBar : ∀ n, (PBar n).PosSemidef)
    (hkey : maxProcessSpectralRadius A ^ 2 * criticalLambda d M_mat < 1) :
    ∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      ∀ (ϕ₀ : N → ℕ) (h₀ : M_tilde), (∀ n, 1 ≤ ϕ₀ n) →
        IsAverageMeanSquareStable
          (currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar) := by
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  let π : StationarySchedulingPolicy N M_tilde M_freq :=
    persistentSerialPolicyOf e (fun _ h ↦ greedyFreqSelection d h)
  refine ⟨π, fun ϕ h ↦ isValidSchedulingAction_persistentSerialPolicyOf e _ ϕ h,
    fun ϕ₀ h₀ hϕ₀ ↦ ?_⟩
  rw [isAverageMeanSquareStable_iff_forall]
  intro n
  set ρMax : ℝ := maxProcessSpectralRadius A
  by_cases hρ_lt : ρMax < 1
  · have hρn_lt : (A n).perronRoot < 1 :=
      (perronRoot_le_maxProcessSpectralRadius A n).trans_lt hρ_lt
    obtain ⟨κ, _, hup⟩ := exists_estimationCost_upper_bound_of_perronRoot_lt_one
      (A n) (W n) (PBar n) hρn_lt
    have _ : IsProbabilityMeasure (currentCSILaw d M_mat π hd hM ϕ₀ h₀) :=
      isProbabilityMeasure_currentCSILaw d M_mat π hd hM ϕ₀ h₀
    have hcost_le : ∀ t : ℕ, 1 ≤ t →
        currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n t ≤ κ :=
      fun t _ ↦ expectedSensorCost_le_of_forall_le (hW n) (hPBar n) hup n t
    exact (sensorLongTermCost_le_of_forall_le hcost_le).trans_lt ENNReal.ofReal_lt_top
  · push Not at hρ_lt
    set lam : ℝ := criticalLambda d M_mat
    have hlam_nn : 0 ≤ lam := criticalLambda_nonneg d M_mat
    have hlam_lt_one : lam < 1 := by
      have h1_le_sq : 1 ≤ ρMax ^ 2 := by nlinarith
      nlinarith
    set ε : ℝ := (1 - ρMax ^ 2 * lam) / (2 * (lam + 1))
    have hε_pos : 0 < ε := by
      have hnum : 0 < 1 - ρMax ^ 2 * lam := sub_pos.mpr hkey
      have hden : 0 < 2 * (lam + 1) := by linarith
      exact div_pos hnum hden
    set r : ℝ := ρMax ^ 2 + ε
    have hr_gt_one : 1 < r := by
      have : 1 ≤ ρMax ^ 2 := by nlinarith
      dsimp [r]; linarith
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    have hrlam_lt_one : r * lam < 1 := by
      have hε_lam : ε * lam ≤ (1 - ρMax ^ 2 * lam) / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      dsimp [r]
      linarith
    have hlam_lt_inv : lam < r⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀' hr_pos]
      exact hrlam_lt_one
    set θ₁ : ℝ := (lam + min 1 r⁻¹) / 2
    have hlam_lt_θ₁ : lam < θ₁ := by
      have hmin : lam < min 1 r⁻¹ := lt_min hlam_lt_one hlam_lt_inv
      dsimp [θ₁]; linarith
    have hθ₁_le_one : θ₁ ≤ 1 := by
      have hmin : min 1 r⁻¹ ≤ 1 := min_le_left _ _
      have : lam < 1 := hlam_lt_one
      dsimp [θ₁]; linarith
    have hθ₁_lt_inv : θ₁ < r⁻¹ := by
      have hmin : min 1 r⁻¹ ≤ r⁻¹ := min_le_right _ _
      dsimp [θ₁]; linarith
    set ε_n : ℝ := r - (A n).perronRoot ^ 2
    have hρn_sq_le : (A n).perronRoot ^ 2 ≤ ρMax ^ 2 :=
      pow_le_pow_left₀ (Matrix.perronRoot_nonneg (A n))
        (perronRoot_le_maxProcessSpectralRadius A n) 2
    have hεn_pos : 0 < ε_n := by dsimp [ε_n, r]; linarith
    have hr_eq : (A n).perronRoot ^ 2 + ε_n = r := by dsimp [ε_n]; ring
    obtain ⟨κ, hκ_pos, hup⟩ :=
      lemma1_estimationCost_upper_bound_of_one_lt (A n) (W n) (PBar n) hεn_pos
        (by rw [hr_eq]; exact hr_gt_one)
    simp only [hr_eq] at hup
    let B_fail := optimalPacketDropDiag d * M_mat
    obtain ⟨C_run, ρ_run, hC_ge, hρ_pos, hρ_lt_θ₁, hrun⟩ :=
      cyclic_failRun_rowSum_le e Nat.one_pos
        (fun _ : Fin 1 ↦ B_fail)
        (fun _ i j ↦ optimalPacketDropDiag_mul_nonneg hd hM.1 i j)
        (fun _ i ↦ (optimalPacketDropDiag_mul_isRowSubstochastic hd hM).rowSum_le_one i)
        (fun _ ↦ rfl)
        (fun m ↦ B_fail ^ m) rfl (fun m ↦ pow_succ B_fail m)
        (by
          rw [pow_one]
          change (optimalPacketDropDiag d * M_mat).perronRoot < θ₁
          rw [← criticalLambda_def]
          exact hlam_lt_θ₁) hθ₁_le_one
    have hρ_run_lt_θ₁ : ρ_run < θ₁ := by simpa using hρ_lt_θ₁
    have hρ_run_lt_one : ρ_run < 1 := hρ_run_lt_θ₁.trans_le hθ₁_le_one
    have hq_lt_one : r * ρ_run < 1 := by
      calc r * ρ_run < r * r⁻¹ := mul_lt_mul_of_pos_left (hρ_run_lt_θ₁.trans hθ₁_lt_inv) hr_pos
        _ = 1 := mul_inv_cancel₀ hr_pos.ne'
    let C_tail : ℝ := (C_run / ρ_run) ^ Fintype.card N
    have hC_tail_nn : 0 ≤ C_tail := by
      have : 0 ≤ C_run / ρ_run := div_nonneg (zero_le_one.trans hC_ge) hρ_pos.le
      dsimp [C_tail]; positivity
    let tail : ℕ → ℝ := fun k ↦ C_tail * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k)
    let bound : ℕ → ℝ := fun i ↦ κ * r ^ i
    have hsummable : Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ k) :=
      summable_nat_add_one_pow_mul_pow (Fintype.card N) (by positivity) hq_lt_one
    set S_geom : ℝ := ∑' k : ℕ, (k + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ k
    have hS_geom_nn : 0 ≤ S_geom := tsum_nonneg fun k ↦ by positivity
    set B_unif : ℝ := (κ * r ^ (ϕ₀ n) * C_tail + κ * r * C_tail) * S_geom
    have _ : IsProbabilityMeasure (currentCSILaw d M_mat π hd hM ϕ₀ h₀) :=
      isProbabilityMeasure_currentCSILaw d M_mat π hd hM ϕ₀ h₀
    have hcost_unif : ∀ t : ℕ, 1 ≤ t →
        currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n t ≤ B_unif := by
      intro t _
      rw [currentCSIExpectedCost_def]
      have htail_le (k : ℕ) (hkt : k ≤ t) :
          ((currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | k + 1 ≤ (ω t).1 n}).toReal ≤ tail k :=
        persistentSerial_kernel_pow_tail_le_exp_of_le e hd hM hC_ge hρ_pos hρ_run_lt_one
          hrun hϕ₀ h₀ n hkt
      have htail_top :
          ((currentCSILaw d M_mat π hd hM ϕ₀ h₀) {ω | t + ϕ₀ n ≤ (ω t).1 n}).toReal ≤ tail t := by
        have hsub : {ω : ℕ → (N → ℕ) × M_tilde | t + ϕ₀ n ≤ (ω t).1 n} ⊆
            {ω : ℕ → (N → ℕ) × M_tilde | t + 1 ≤ (ω t).1 n} := by
          intro ω hω
          have h1 := hϕ₀ n
          change t + ϕ₀ n ≤ (ω t).1 n at hω
          change t + 1 ≤ (ω t).1 n
          omega
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
          (htail_le t le_rfl)
      have hbound_exp := expectedSensorCost_le_of_tail_bound (hW n) (hPBar n)
        (by filter_upwards [currentCSILaw_ae_aoi_le_or_eq d M_mat π hd hM ϕ₀ h₀ t] with ω hω
            exact ⟨(hω n).1 (hϕ₀ n), (hω n).2⟩)
        (fun i ↦ mul_nonneg hκ_pos.le (pow_nonneg hr_pos.le i))
        (fun i ↦ (hup i).le)
        (fun k hkt ↦ htail_le k hkt.le)
        htail_top
      have hterm_single (k : ℕ) :
          (k + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ k ≤ S_geom :=
        hsummable.le_tsum k (fun j _ ↦ by positivity)
      have htop_le : bound (t + ϕ₀ n) * tail t ≤ (κ * r ^ (ϕ₀ n) * C_tail) * S_geom := by
        have heq : bound (t + ϕ₀ n) * tail t =
            (κ * r ^ (ϕ₀ n) * C_tail) * ((t + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ t) := by
          dsimp [bound, tail]
          rw [pow_add, mul_pow]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hterm_single t) (by positivity)
      have hsum_le : ∑ k ∈ Finset.range t, bound (k + 1) * tail k ≤
          (κ * r * C_tail) * S_geom := by
        have h1 : ∑ k ∈ Finset.range t, bound (k + 1) * tail k ≤
            (κ * r * C_tail) * ∑ k ∈ Finset.range t,
              (k + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp [bound, tail]
          rw [pow_succ', mul_pow]
          ring_nf
          exact le_rfl
        have h2 : ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ Fintype.card N * (r * ρ_run) ^ k ≤
            S_geom :=
          hsummable.sum_le_tsum (Finset.range t) (fun j _ ↦ by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc expectedSensorCost (currentCSILaw d M_mat π hd hM ϕ₀ h₀) (A n) (W n) (PBar n) n t
          ≤ bound (t + ϕ₀ n) * tail t + ∑ k ∈ Finset.range t, bound (k + 1) * tail k :=
            hbound_exp
        _ ≤ (κ * r ^ (ϕ₀ n) * C_tail) * S_geom + (κ * r * C_tail) * S_geom :=
            add_le_add htop_le hsum_le
        _ = B_unif := by dsimp [B_unif]; ring
    exact (sensorLongTermCost_le_of_forall_le hcost_unif).trans_lt ENNReal.ofReal_lt_top

/-- **Theorem 1 (`\label{theo:main}`, `\label{eq:key1}`, `\label{eq:lambda_inf1}`,
`\label{eq:theo_v}`)**:
for an $N$-sensor-$M$-frequency remote estimation system over an irreducible semi-Markov fading
channel $\tilde{\mathbf{M}}$ with positive-definite steady-state local Kalman filter covariances
$\bar{\mathbf{P}}_n \succ 0$ and positive-definite disturbance covariances $\mathbf{W}_n \succ 0$,
there exists a valid stationary scheduling policy $\pi$ achieving average mean-square stability for
every initial AoI vector $\bm{\phi}_0 \ge 1$ and initial channel state $\tilde{h}_0$ if and only
if
$$\rho_{\max}^2 \lambda < 1, \quad \text{where }
\rho_{\max} = \max_{n \in \mathcal{N}} \rho(\mathbf{A}_n),\
\lambda = \rho(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}}).$$ -/
theorem theorem1_main_stability_iff
    {N M_tilde M_freq : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde] [Nonempty M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef) :
    (∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      ∀ (ϕ₀ : N → ℕ) (h₀ : M_tilde), (∀ n, 1 ≤ ϕ₀ n) →
        IsAverageMeanSquareStable
          (currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) ↔
      maxProcessSpectralRadius A ^ 2 * criticalLambda d M_mat < 1 := by
  constructor
  · rintro ⟨π, _, hπ⟩
    obtain ⟨h₀⟩ := ‹Nonempty M_tilde›
    exact theorem1_necessity hd hM hM_irr (fun _ ↦ le_rfl) h₀ A W PBar hW hPBar π
      (hπ (fun _ ↦ 1) h₀ (fun _ ↦ le_rfl))
  · intro hkey
    exact theorem1_sufficiency hd hM A W PBar
      (fun n ↦ (hW n).posSemidef) (fun n ↦ (hPBar n).posSemidef) hkey

/-- Fixed-initial-state equivalence for **Theorem 1 (`\label{theo:main}`, `\label{eq:key1}`)**:
given a fixed initial AoI vector $\bm{\phi}_0 \ge 1$ and initial channel state
$\tilde{h}_0 \in \tilde{\mathcal{M}}$, there exists a valid stationary scheduling policy $\pi$
achieving average mean-square stability from $(\bm{\phi}_0, \tilde{h}_0)$ if and only if
$\rho_{\max}^2 \lambda < 1$. -/
theorem theorem1_currentCSI_stability_iff
    {N M_tilde M_freq : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) :
    (∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      IsAverageMeanSquareStable
        (currentCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) ↔
      maxProcessSpectralRadius A ^ 2 * criticalLambda d M_mat < 1 := by
  let _ : Nonempty M_tilde := ⟨h₀⟩
  refine ⟨fun ⟨π, _, hstab⟩ ↦ theorem1_necessity hd hM hM_irr hϕ₀ h₀ A W PBar hW hPBar π hstab,
    fun hkey ↦ ?_⟩
  obtain ⟨π, hπ, hstab⟩ := theorem1_sufficiency hd hM A W PBar
    (fun n ↦ (hW n).posSemidef) (fun n ↦ (hPBar n).posSemidef) hkey
  exact ⟨π, hπ, hstab ϕ₀ h₀ hϕ₀⟩

end Theorem1MainStability

/-! ### 2. Persistent Serial Scheduling Policy (Proof of Sufficiency, Section III) -/

section PersistentSerialScheduling

/-- Round-robin active sensor pointer update under persistent serial scheduling (Section III, Proof
of Sufficiency): the scheduler persistently schedules the current sensor until its transmission
succeeds (`success = true`), and then advances to the next sensor modulo $N$. -/
@[expose] def persistentSerialNextSensor {N : ℕ} [NeZero N] (activeSensor : Fin N)
    (success : Bool) : Fin N :=
  if success then activeSensor + 1 else activeSensor

@[simp, grind =]
theorem persistentSerialNextSensor_true {N : ℕ} [NeZero N] (activeSensor : Fin N) :
    persistentSerialNextSensor activeSensor true = activeSensor + 1 := rfl

@[simp, grind =]
theorem persistentSerialNextSensor_false {N : ℕ} [NeZero N] (activeSensor : Fin N) :
    persistentSerialNextSensor activeSensor false = activeSensor := rfl

/-- Single-step scheduling action under the persistent serial scheduling policy (Section III, Proof
of Sufficiency): only `activeSensor` is scheduled, and it is assigned the greedy frequency
$\nu_h^\star = \mathrm{greedyFreqSelection}\,d\,h$ for the current channel state $h$. -/
noncomputable def persistentSerialAction {N_sens M_tilde M_freq : Type*}
    [DecidableEq N_sens] [Fintype M_freq] [Nonempty M_freq]
    (d : Matrix M_tilde M_freq ℝ) (activeSensor : N_sens) (h : M_tilde) :
    SchedulingAction N_sens M_freq :=
  fun n ↦ if n = activeSensor then some (greedyFreqSelection d h) else none

theorem persistentSerialAction_def {N_sens M_tilde M_freq : Type*}
    [DecidableEq N_sens] [Fintype M_freq] [Nonempty M_freq]
    (d : Matrix M_tilde M_freq ℝ) (activeSensor : N_sens) (h : M_tilde) :
    persistentSerialAction d activeSensor h =
      fun n ↦ if n = activeSensor then some (greedyFreqSelection d h) else none := by rfl

/-- The persistent serial scheduling action always satisfies the single-packet-per-frequency channel
contention constraint `IsValidSchedulingAction`. -/
theorem isValidSchedulingAction_persistentSerialAction {N_sens M_tilde M_freq : Type*}
    [DecidableEq N_sens] [Fintype M_freq] [Nonempty M_freq]
    (d : Matrix M_tilde M_freq ℝ) (activeSensor : N_sens) (h : M_tilde) :
    IsValidSchedulingAction (persistentSerialAction d activeSensor h) := by
  rw [isValidSchedulingAction_def]
  intro n₁ n₂ m h₁ h₂
  rw [persistentSerialAction_def] at h₁ h₂
  dsimp only at h₁ h₂
  split_ifs at h₁ with heq₁
  split_ifs at h₂ with heq₂
  exact heq₁.trans heq₂.symm

end PersistentSerialScheduling

end Papers.arxiv_2203_16826
