module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhang Zhu, Jie Gong, "Online Scheduling
   of Transmission and Processing for AoI Minimization with Edge Computing", arXiv:2202.06193
   (v1), https://arxiv.org/abs/2202.06193. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.AgeOfInformation.TailExpectation
public import Papers.arxiv_2202_06193.LongWaitPolicy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peak Age Threshold Policy (PAoI-T) (`arXiv:2202.06193v1`)

This module formalizes Section 3.2 (*Peak Age Threshold Policy*) of Jianhang Zhu and Jie Gong,
*Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing*
(`arXiv:2202.06193v1`).

## Main declarations

* `Papers.arxiv_2202_06193.HasServiceStartConstraint`,
  `Papers.arxiv_2202_06193.hasServiceStartConstraint_iff_wait_ge`,
  `Papers.arxiv_2202_06193.looserConstraint_buffer_subsingleton`: the post-service-start
  generation constraint `t_k ≥ c_{k-1}` and proof that at most one packet occupies the buffer at
  any time.
* `Papers.arxiv_2202_06193.peakAoI`,
  `Papers.arxiv_2202_06193.estPeakAoIHigh`,
  `Papers.arxiv_2202_06193.estPeakAoILow`,
  `Papers.arxiv_2202_06193.monotone_estPeakAoIHigh`,
  `Papers.arxiv_2202_06193.monotoneOn_estPeakAoILow`,
  `Papers.arxiv_2202_06193.le_estPeakAoIHigh`,
  `Papers.arxiv_2202_06193.le_estPeakAoILow`: exact Peak Age of Information `A_k = d_k - t_{k-1}`,
  conditional PAoI estimators `\hat{A}_k^h(t)` and `\hat{A}_k^g(t)`, monotonicity in `t`, and the
  universal lower bound `E[T] + E[C]`.
* `Papers.arxiv_2202_06193.paoiThresholdTimeHigh`,
  `Papers.arxiv_2202_06193.paoiThresholdTimeLow`,
  `Papers.arxiv_2202_06193.paoiThresholdWaitHigh`,
  `Papers.arxiv_2202_06193.paoiThresholdTimeLow_eq_serverStart_of_le`,
  `Papers.arxiv_2202_06193.paoiThreshold_largeThreshold_regime`,
  `Papers.arxiv_2202_06193.paoiThreshold_largeThreshold_avgAoI`: PAoI-T threshold rules,
  immediate dispatch when `λ ≤ E[T] + E[C]`, and asymptotic linear scaling
  `Δ_p = (1 / 2) * (λ + E[T] + E[C])` for sufficiently large thresholds `λ`.

## Source correspondence

- `conference.tex`: , ,
  , , , , .

## Formalization notes

- In Lemma 2 (`conference.tex:213-222`), the proof asserts
  `P[W_k > T_{k-1} + C_{k-1}] = 1` and `P[D_k = 0] = 1` for finite sufficiently large `λ`
  "for any distribution of `T_{k-1}, C_{k-1}`". That exact finite-`λ` identity holds whenever
  `T_{k-1} + C_{k-1} ≤ M` is almost surely bounded (for `λ > 2 * M + E[T] + E[C]`), whereas for
  unbounded distributions such as exponential service times `P[D_k = 0] < 1` for every finite `λ`
  and equality holds asymptotically as `λ → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Finset
open scoped Topology

namespace Papers.arxiv_2202_06193

section LooserConstraint

/-- A sample-path schedule `s` satisfies the post-service-start generation constraint if every
packet `k ≥ 1` is generated only after packet `k - 1` begins service (`t_k ≥ c_{k-1}`). -/
def HasServiceStartConstraint (s : TandemSchedule) : Prop :=
  ∀ k ≥ 1, serverStart s (k - 1) ≤ genTime s k

/-- Characterization of `HasServiceStartConstraint` in terms of waiting durations:
`t_k ≥ c_{k-1}` holds iff `W_k ≥ D_{k-1}` for every `k ≥ 1`. -/
theorem hasServiceStartConstraint_iff_wait_ge (s : TandemSchedule) :
    HasServiceStartConstraint s ↔ ∀ k ≥ 1, bufferWait s (k - 1) ≤ s.W k := by
  constructor
  · intro h k hk
    have h1 := h k hk
    rw [genTime_eq_pred hk] at h1
    rw [bufferWait_def]
    linarith
  · intro h k hk
    have h1 := h k hk
    rw [bufferWait_def] at h1
    rw [genTime_eq_pred hk]
    linarith

/-- Single-buffer-slot invariant: under `HasServiceStartConstraint s`, at most one packet can
occupy the edge-server buffer at any instant `τ` (`{m | a_m ≤ τ < c_m}` is a subsingleton). -/
theorem looserConstraint_buffer_subsingleton {s : TandemSchedule}
    (hcons : HasServiceStartConstraint s) (τ : ℝ) :
    Set.Subsingleton {m : ℕ | arrivalTime s m ≤ τ ∧ τ < serverStart s m} := by
  intro m₁ hm₁ m₂ hm₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hm₂_ge : 1 ≤ m₂ := by omega
    have h1 : m₁ ≤ m₂ - 1 := by omega
    have hsrv : serverStart s m₁ ≤ serverStart s (m₂ - 1) := serverStart_mono s h1
    have hgen : serverStart s (m₂ - 1) ≤ genTime s m₂ := hcons m₂ hm₂_ge
    have harr : genTime s m₂ ≤ arrivalTime s m₂ := genTime_le_arrivalTime s m₂
    linarith [hm₁.2, hm₂.1]
  · rfl
  · have hm₁_ge : 1 ≤ m₁ := by omega
    have h1 : m₂ ≤ m₁ - 1 := by omega
    have hsrv : serverStart s m₂ ≤ serverStart s (m₁ - 1) := serverStart_mono s h1
    have hgen : serverStart s (m₁ - 1) ≤ genTime s m₁ := hcons m₁ hm₁_ge
    have harr : genTime s m₁ ≤ arrivalTime s m₁ := genTime_le_arrivalTime s m₁
    linarith [hm₂.2, hm₁.1]

end LooserConstraint

section PeakAgeEstimators

/-- Peak Age of Information `A_k = c_k + C_k - t_{k-1} = d_k - t_{k-1}` of packet `k`. -/
noncomputable def peakAoI (s : TandemSchedule) (k : ℕ) : ℝ :=
  deliveryTime s k - genTime s (k - 1)

/-- Definitional unfolding of `peakAoI`. -/
theorem peakAoI_def (s : TandemSchedule) (k : ℕ) :
    peakAoI s k = deliveryTime s k - genTime s (k - 1) :=
  rfl

/-- Estimated Peak AoI `\hat{A}_k^h(t) = t + E[T_k] + E[C_k] - t_{k-1}` when packet `k` is
transmitted after packet `k - 1` has been delivered (`t ≥ c_{k-1} + C_{k-1}`). -/
def estPeakAoIHigh (meanT meanC t_prev t : ℝ) : ℝ :=
  t + meanT + meanC - t_prev

/-- Definitional unfolding of `estPeakAoIHigh`. -/
theorem estPeakAoIHigh_def (meanT meanC t_prev t : ℝ) :
    estPeakAoIHigh meanT meanC t_prev t = t + meanT + meanC - t_prev :=
  rfl

/-- Estimated Peak AoI
`\hat{A}_k^g(t) = max {t + E[T_k], c_{k-1} + E[C_{k-1} | C_{k-1} > t - c_{k-1}]} + E[C_k] - t_{k-1}`
when packet `k` is transmitted while packet `k - 1` is being processed
(`c_{k-1} ≤ t < c_{k-1} + C_{k-1}`). -/
noncomputable def estPeakAoILow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) (meanT meanC t_prev c_prev t : ℝ) : ℝ :=
  max (t + meanT) (c_prev + condTailExpectation μ C_prev (t - c_prev)) + meanC - t_prev

/-- Definitional unfolding of `estPeakAoILow`. -/
theorem estPeakAoILow_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) (meanT meanC t_prev c_prev t : ℝ) :
    estPeakAoILow μ C_prev meanT meanC t_prev c_prev t =
      max (t + meanT) (c_prev + condTailExpectation μ C_prev (t - c_prev)) + meanC - t_prev :=
  rfl

/-- Monotonicity of `\hat{A}_k^h(t)` in the candidate transmission epoch `t`. -/
theorem monotone_estPeakAoIHigh (meanT meanC t_prev : ℝ) :
    Monotone (estPeakAoIHigh meanT meanC t_prev) := by
  intro t₁ t₂ hle
  rw [estPeakAoIHigh_def, estPeakAoIHigh_def]
  linarith

/-- Monotonicity of `\hat{A}_k^g(t)` in the candidate transmission epoch `t` on the positive-tail
locus `{t | 0 < μ.real (C_{k-1} ⁻¹' Set.Ioi (t - c_{k-1}))}`. -/
theorem monotoneOn_estPeakAoILow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C_prev : Ω → ℝ} (hC : Integrable C_prev μ)
    (meanT meanC t_prev c_prev : ℝ) :
    MonotoneOn (estPeakAoILow μ C_prev meanT meanC t_prev c_prev)
      {t : ℝ | 0 < μ.real (C_prev ⁻¹' Set.Ioi (t - c_prev))} := by
  intro t₁ _ t₂ ht₂ hle
  rw [estPeakAoILow_def, estPeakAoILow_def]
  have htail := condTailExpectation_mono hC (by linarith : t₁ - c_prev ≤ t₂ - c_prev) ht₂
  have hmax : max (t₁ + meanT) (c_prev + condTailExpectation μ C_prev (t₁ - c_prev)) ≤
      max (t₂ + meanT) (c_prev + condTailExpectation μ C_prev (t₂ - c_prev)) :=
    max_le_max (by linarith) (by linarith)
  linarith

/-- Universal lower bound `\hat{A}_k^h(t) ≥ E[T] + E[C]` for all `t ≥ c_{k-1} ≥ t_{k-1}`. -/
theorem le_estPeakAoIHigh {meanT meanC t_prev c_prev t : ℝ}
    (htc : t_prev ≤ c_prev) (hct : c_prev ≤ t) :
    meanT + meanC ≤ estPeakAoIHigh meanT meanC t_prev t := by
  rw [estPeakAoIHigh_def]
  linarith

/-- Universal lower bound `\hat{A}_k^g(t) ≥ E[T] + E[C]` for all `t ≥ c_{k-1} ≥ t_{k-1}`. -/
theorem le_estPeakAoILow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) {meanT meanC t_prev c_prev t : ℝ}
    (htc : t_prev ≤ c_prev) (hct : c_prev ≤ t) :
    meanT + meanC ≤ estPeakAoILow μ C_prev meanT meanC t_prev c_prev t := by
  rw [estPeakAoILow_def]
  have h1 : t + meanT ≤ max (t + meanT) (c_prev + condTailExpectation μ C_prev (t - c_prev)) :=
    le_max_left _ _
  linarith

end PeakAgeEstimators

section ThresholdPolicy

/-- Post-delivery threshold sending epoch `\widetilde{t}_p^h` solving
`\arg\min_{t ≥ c_{k-1} + C_{k-1}, \hat{A}_k^h(t) ≥ λ} \hat{A}_k^h(t)`. -/
def paoiThresholdTimeHigh (meanT meanC t_prev c_prev C_prev lam : ℝ) : ℝ :=
  max (c_prev + C_prev) (lam + t_prev - meanT - meanC)

/-- Post-delivery waiting duration
`h_p(T_{k-1}, D_{k-1}, C_{k-1}) = \widetilde{t}_p^h - t_{k-1} - T_{k-1}` under PAoI-T. -/
def paoiThresholdWaitHigh (meanT meanC T_prev D_prev C_prev lam : ℝ) : ℝ :=
  max (D_prev + C_prev) (lam - T_prev - meanT - meanC)

/-- Definitional unfolding of `paoiThresholdWaitHigh`. -/
theorem paoiThresholdWaitHigh_def (meanT meanC T_prev D_prev C_prev lam : ℝ) :
    paoiThresholdWaitHigh meanT meanC T_prev D_prev C_prev lam =
      max (D_prev + C_prev) (lam - T_prev - meanT - meanC) :=
  rfl

/-- Consistency between `paoiThresholdTimeHigh` and `paoiThresholdWaitHigh` when
`c_{k-1} = t_{k-1} + T_{k-1} + D_{k-1}`. -/
theorem paoiThresholdTimeHigh_sub_eq_wait (meanT meanC t_prev T_prev D_prev C_prev lam : ℝ) :
    paoiThresholdTimeHigh meanT meanC t_prev (t_prev + T_prev + D_prev) C_prev lam -
      t_prev - T_prev = paoiThresholdWaitHigh meanT meanC T_prev D_prev C_prev lam := by
  rw [paoiThresholdTimeHigh, paoiThresholdWaitHigh]
  rcases le_total (t_prev + T_prev + D_prev + C_prev) (lam + t_prev - meanT - meanC) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- During-service threshold sending epoch `\widetilde{t}_p^g` defined as the earliest
`t ≥ c_{k-1}` with `\hat{A}_k^g(t) ≥ λ`. -/
noncomputable def paoiThresholdTimeLow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) (meanT meanC t_prev c_prev lam : ℝ) : ℝ :=
  sInf {t : ℝ | c_prev ≤ t ∧ lam ≤ estPeakAoILow μ C_prev meanT meanC t_prev c_prev t}

/-- Definitional unfolding of `paoiThresholdTimeLow`. -/
theorem paoiThresholdTimeLow_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) (meanT meanC t_prev c_prev lam : ℝ) :
    paoiThresholdTimeLow μ C_prev meanT meanC t_prev c_prev lam =
      sInf {t : ℝ | c_prev ≤ t ∧ lam ≤ estPeakAoILow μ C_prev meanT meanC t_prev c_prev t} :=
  rfl

/-- Immediate dispatch regime: when `λ ≤ E[T] + E[C]`, the PAoI-T threshold epoch during service
coincides with service start (`\widetilde{t}_p^g = c_{k-1}`). -/
theorem paoiThresholdTimeLow_eq_serverStart_of_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) {meanT meanC t_prev c_prev lam : ℝ}
    (htc : t_prev ≤ c_prev) (hlam : lam ≤ meanT + meanC) :
    paoiThresholdTimeLow μ C_prev meanT meanC t_prev c_prev lam = c_prev := by
  rw [paoiThresholdTimeLow]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨c_prev, fun _ ht ↦ ht.1⟩ ?_
    exact ⟨le_rfl, hlam.trans (le_estPeakAoILow μ C_prev htc le_rfl)⟩
  · refine le_csInf ⟨c_prev, le_rfl, hlam.trans (le_estPeakAoILow μ C_prev htc le_rfl)⟩ ?_
    intro t ht
    exact ht.1

/-- Large-threshold regime for PAoI-T under bounded support `T_{k-1} + C_{k-1} ≤ M`: when
`D_{k-1} = 0` and `λ > 2 * M + E[T] + E[C]`, the during-service threshold `\hat{A}_k^g(t) ≥ λ`
is never reached on `[c_{k-1}, c_{k-1} + C_{k-1})`, and the post-delivery dispatch rule sets
`W_k = λ - T_{k-1} - E[T] - E[C]` with `W_k > T_{k-1} + C_{k-1}`. -/
theorem paoiThreshold_largeThreshold_regime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C_prev : Ω → ℝ}
    (hC_int : Integrable C_prev μ)
    {M : ℝ} (hC_le_M : ∀ᵐ ω ∂μ, C_prev ω ≤ M)
    {meanT meanC t_prev T_prev C_val lam : ℝ}
    (hT_nonneg : 0 ≤ T_prev) (hC_nonneg : 0 ≤ C_val)
    (hTC_le : T_prev + C_val ≤ M) (hmeanT : 0 ≤ meanT)
    (hlam : 2 * M + meanT + meanC < lam) :
    let c_prev := t_prev + T_prev
    (∀ t ∈ Set.Ico c_prev (c_prev + C_val),
      0 < μ.real (C_prev ⁻¹' Set.Ioi (t - c_prev)) →
        estPeakAoILow μ C_prev meanT meanC t_prev c_prev t < lam) ∧
    paoiThresholdWaitHigh meanT meanC T_prev 0 C_val lam = lam - T_prev - meanT - meanC ∧
    T_prev + C_val < lam - T_prev - meanT - meanC := by
  dsimp only
  have hM_nonneg : 0 ≤ M := by linarith
  refine ⟨fun t ht hpos ↦ ?_, ?_, ?_⟩
  · rw [estPeakAoILow_def]
    have h2 : condTailExpectation μ C_prev (t - (t_prev + T_prev)) ≤ M :=
      condTailExpectation_le_of_ae_le hC_int hpos hC_le_M
    have ht_lt : t < t_prev + T_prev + C_val := ht.2
    rcases le_total (t + meanT)
        (t_prev + T_prev + condTailExpectation μ C_prev (t - (t_prev + T_prev))) with h | h
    · rw [max_eq_right h]
      have hsimp : t_prev + T_prev + condTailExpectation μ C_prev (t - (t_prev + T_prev)) +
          meanC - t_prev =
          T_prev + condTailExpectation μ C_prev (t - (t_prev + T_prev)) + meanC := by ring
      rw [hsimp]
      linarith
    · rw [max_eq_left h]
      have hsimp : t + meanT + meanC - t_prev = (t - t_prev) + meanT + meanC := by ring
      rw [hsimp]
      linarith
  · rw [paoiThresholdWaitHigh]
    exact max_eq_right (by linarith)
  · linarith

/-- Linear asymptotic AoI scaling of PAoI-T for large thresholds: whenever
`W_1 = λ - T_0 - E[T] - E[C]` and `D_1 = 0` hold `μ`-almost surely with `λ > E[T] + E[C]`, the
stationary AoI objective equals `(1 / 2) * (λ + E[T] + E[C])`. -/
theorem paoiThreshold_largeThreshold_avgAoI {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → TandemSchedule)
    {meanT meanC lam : ℝ} (hlam : meanT + meanC < lam)
    (hQ_stat : ∀ k ≥ 1, ∫ ω, trapezoidArea (S ω) k ∂μ = ∫ ω, trapezoidArea (S ω) 1 ∂μ)
    (hU_stat : ∀ k ≥ 1, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ =
      ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ)
    (hW1 : ∀ᵐ ω ∂μ, (S ω).W 1 = lam - (S ω).T 0 - meanT - meanC)
    (hD1 : ∀ᵐ ω ∂μ, bufferWait (S ω) 1 = 0)
    (hmean_next : ∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ = meanT + meanC)
    (hind : IndepFun (fun ω ↦ (S ω).T 0 + (S ω).W 1) (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    (hInt3 : Integrable (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, ∫ ω, trapezoidArea (S ω) k ∂μ) /
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) =
      (1 / 2 : ℝ) * (lam + meanT + meanC) := by
  let c : ℝ := lam - meanT - meanC
  have hc_pos : 0 < c := by linarith
  have hcyc_ae : (fun ω ↦ (S ω).T 0 + (S ω).W 1) =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [hW1] with ω hω
    change (S ω).T 0 + (S ω).W 1 = lam - meanT - meanC
    linarith
  have hU_eq : ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ = c := by
    rw [integral_congr_ae hcyc_ae]
    simp [integral_const, probReal_univ]
  have hU_pos : 0 < ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ := by
    rwa [hU_eq]
  have hInt2 : Integrable (fun ω ↦ (S ω).T 0 + (S ω).W 1) μ :=
    (integrable_const c).congr hcyc_ae.symm
  have hquad_ae : (fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) *
      ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) =ᵐ[μ]
      fun _ ↦ (1 / 2 : ℝ) * c ^ 2 := by
    filter_upwards [hcyc_ae, hD1] with ω h1 h2
    rw [h1, h2]
    ring
  have hInt1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) *
      ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) μ :=
    (integrable_const ((1 / 2 : ℝ) * c ^ 2)).congr hquad_ae.symm
  have hquad_eq : ∫ ω, ((S ω).T 0 + (S ω).W 1) *
      ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1) ∂μ = c ^ 2 := by
    have hae2 : (fun ω ↦ ((S ω).T 0 + (S ω).W 1) *
        ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) =ᵐ[μ] fun _ ↦ c ^ 2 := by
      filter_upwards [hcyc_ae, hD1] with ω h1 h2
      rw [h1, h2]
      ring
    rw [integral_congr_ae hae2]
    simp [integral_const, probReal_univ]
  rw [stationary_aoiRatio_eq S hQ_stat hU_stat hU_pos hind hInt1 hInt2 hInt3 hn,
    hquad_eq, hU_eq, hmean_next]
  change (lam - meanT - meanC) ^ 2 / (2 * (lam - meanT - meanC)) + (meanT + meanC) =
    (1 / 2 : ℝ) * (lam + meanT + meanC)
  field_simp [hc_pos.ne']
  ring

end ThresholdPolicy

end Papers.arxiv_2202_06193
