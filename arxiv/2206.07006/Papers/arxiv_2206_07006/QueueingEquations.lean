module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07006.FluidModel
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Stochastic Ring Network: Discrete-Time Queueing Equations, Path Law, and SLLN

Formalization of Section 5.1 (`\label{sec: queueing equations}`,
`\label{queueing eq 1}`–`\label{queueing eq 6}`), the Markov chain path-law identification for the
service-indexed sample-path construction (`Stability1_9_sec5.tex:31-33`), and the almost-sure
strong law of large numbers for exogenous arrivals and cumulative routing of *Stability of a
Stochastic Ring Network* (`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager, Michel Mandjes,
Sem Borst), proved under standard Lean axioms.

## Main declarations

* `QueueingSampleSpace`, `queueingMeasure`, `exogArrivals`, `routingVec`, `cumRouting`,
  `integral_routingVec_eq_routingMatrix`: sample space, product probability measure, cumulative
  arrivals, and routing indicators.
* `stepService`, `queueingStepNoise`, `queueStateProcess`, `serviceCount`, `queueLength`,
  `stationIdleTime`, `stationAvailTimeZero`: discrete-time queueing processes.
* `queueing_eq_one`–`queueing_eq_six`: discrete queueing equations (5)–(10).
* `hasLaw_queueStateProcess`: path-law equivalence with `markovChainLaw` under `multiclassKernel`.
* `ae_slln_exogArrivals_and_cumRouting`: almost-sure strong law of large numbers for exogenous
  arrivals and cumulative routing.

## Source correspondence

* `Stability1_9_sec5.tex` (`\label{sec: queueing equations}`,
  `\label{queueing eq 1}`–`\label{queueing eq 6}`, lines 21–110).
* `Stability1_9_secB.tex` (`\label{sec: appendix convergence fluid limit}`, lines 80–115).
-/

public section

namespace Papers.arxiv_2206_07006

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology Matrix Fin.NatCast unitInterval

/-! ### 1. Section 5.1: Queueing Sample Space and Queueing Equations -/

/-- Common sample space `Ω = (𝒦 × ℕ) → [0, 1]` carrying independent arrival and routing streams. -/
abbrev QueueingSampleSpace (L : ℕ) : Type := (NetworkClass L × ℕ) → unitInterval

/-- Product Lebesgue probability measure on `QueueingSampleSpace L`. -/
noncomputable def queueingMeasure (L : ℕ) : Measure (QueueingSampleSpace L) :=
  Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)

/-- Unfolding identity for `queueingMeasure`. -/
theorem queueingMeasure_def (L : ℕ) :
    queueingMeasure L = Measure.infinitePi fun _ ↦ (volume : Measure unitInterval) := by rfl

/-- `queueingMeasure L` is a probability measure. -/
instance instIsProbabilityMeasureQueueingMeasure (L : ℕ) :
    IsProbabilityMeasure (queueingMeasure L) := by rw [queueingMeasure_def]; infer_instance

private lemma unitInterval_indicator_one_spec {S : Set unitInterval} (hS : MeasurableSet S) :
    let f : unitInterval → ℝ := S.indicator fun _ ↦ (1 : ℝ)
    Measurable f ∧ (∀ u, ‖f u‖ ≤ 1) ∧
      ∫ u, f u ∂(volume : Measure unitInterval) = (volume : Measure unitInterval).real S := by
  refine ⟨measurable_const.indicator hS, fun u ↦ ?_, ?_⟩
  · by_cases hu : u ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private lemma unitInterval_ite_le_spec {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let f : unitInterval → ℝ := fun u ↦ if (u : ℝ) ≤ r then 1 else 0
    Measurable f ∧ (∀ u, ‖f u‖ ≤ 1) ∧ ∫ u, f u ∂(volume : Measure unitInterval) = r := by
  intro f; let S : Set unitInterval := Set.Iic ⟨r, hr0, hr1⟩
  have hf_eq : f = S.indicator fun _ ↦ (1 : ℝ) := funext fun u ↦ by
    by_cases hu : (u : ℝ) ≤ r <;> [have hm : u ∈ S := hu; have hm : u ∉ S := hu] <;>
      simp [f, hu, hm, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hf_eq]; simpa [S, Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hr0] using
    unitInterval_indicator_one_spec measurableSet_Iic

private lemma unitInterval_ite_lt_spec {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let f : unitInterval → ℝ := fun u ↦ if r < (u : ℝ) then 1 else 0
    Measurable f ∧ (∀ u, ‖f u‖ ≤ 1) ∧ ∫ u, f u ∂(volume : Measure unitInterval) = 1 - r := by
  intro f; let S : Set unitInterval := Set.Ioi ⟨r, hr0, hr1⟩
  have hf_eq : f = S.indicator fun _ ↦ (1 : ℝ) := funext fun u ↦ by
    by_cases hu : r < (u : ℝ) <;> [have hm : u ∈ S := hu; have hm : u ∉ S := hu] <;>
      simp [f, hu, hm, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hf_eq]; simpa [S, Measure.real_def, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)] using
    unitInterval_indicator_one_spec measurableSet_Ioi

section ExogAndService

variable {L : ℕ} (net : RingNetwork L) (ω : QueueingSampleSpace L) (st : MulticlassState L)

/-- Cumulative exogenous arrivals `A_{ij}(t)` up to time `t : ℕ`. -/
noncomputable def exogArrivals (c : NetworkClass L) (t : ℕ) : ℕ :=
  Fin.cases (∑ s ∈ Finset.range t, if (ω ((c.1, 0), s) : ℝ) ≤ net.p c.1 then 1 else 0)
    (fun _ ↦ 0) c.2

/-- Exogenous arrivals up to time `t` at external queue `(i, 0)`. -/
@[simp, grind =]
theorem exogArrivals_zero (i : Fin L) (t : ℕ) :
    exogArrivals net ω (i, 0) t =
      ∑ s ∈ Finset.range t, if (ω ((i, 0), s) : ℝ) ≤ net.p i then 1 else 0 := by rfl

/-- Exogenous arrivals at ring cell class `(i, j.succ)` are identically `0`. -/
@[simp, grind =]
theorem exogArrivals_succ (i j : Fin L) (t : ℕ) : exogArrivals net ω (i, j.succ) t = 0 := by rfl

/-- Zero cumulative exogenous arrivals at `t = 0`. -/
@[simp, grind =]
theorem exogArrivals_at_zero (c : NetworkClass L) : exogArrivals net ω c 0 = 0 := by
  rcases c with ⟨_, jc⟩; induction jc using Fin.cases <;> simp

/-- Monotonicity in time of cumulative exogenous arrivals `exogArrivals net ω c`. -/
theorem monotone_exogArrivals (c : NetworkClass L) : Monotone (exogArrivals net ω c) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_; rcases c with ⟨i, jc⟩
  induction jc using Fin.cases with
  | zero => simp only [exogArrivals_zero, Finset.sum_range_succ]; exact Nat.le_add_right _ _
  | succ _ => simp

/-- One-step service indicator at state `st : MulticlassState L` for class `c : NetworkClass L`. -/
def stepService (c : NetworkClass L) : ℕ :=
  Fin.cases
    (if 0 < multiclassQueue st (c.1, 0) ∧ ∑ j : Fin L, multiclassQueue st (c.1, j.succ) = 0
      then 1 else 0)
    (fun j ↦ multiclassQueue st (c.1, j.succ)) c.2

/-- One-step service indicator at external queue `(i, 0)` under ring priority. -/
@[simp, grind =]
theorem stepService_zero (i : Fin L) :
    stepService st (i, 0) =
      if 0 < multiclassQueue st (i, 0) ∧ ∑ j : Fin L, multiclassQueue st (i, j.succ) = 0
      then 1 else 0 := by rfl

/-- One-step service indicator at ring cell class `(i, j.succ)`. -/
@[simp, grind =]
theorem stepService_succ (i j : Fin L) :
    stepService st (i, j.succ) = multiclassQueue st (i, j.succ) := by rfl

private lemma stepService_le_one (c : NetworkClass L) : stepService st c ≤ 1 := by
  rcases c with ⟨i, jc⟩; induction jc using Fin.cases with
  | zero => rw [stepService_zero]; split_ifs <;> omega
  | succ j => exact multiclassQueue_succ_le_one st i j

private lemma stepService_le_queue (c : NetworkClass L) :
    stepService st c ≤ multiclassQueue st c := by
  rcases c with ⟨i, jc⟩; induction jc using Fin.cases with
  | zero => rw [stepService_zero]; split_ifs with h <;> [exact h.1; exact Nat.zero_le _]
  | succ _ => exact le_rfl

private lemma sum_stepService_station_eq (i : Fin L) :
    ∑ j : Fin (L + 1), stepService st (i, j) =
      if ∑ j : Fin (L + 1), multiclassQueue st (i, j) = 0 then 0 else 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, stepService_zero]; simp_rw [stepService_succ]
  have := sum_multiclassQueue_succ_le_one st i; split_ifs <;> omega

private lemma sum_stepService_station_le_one (i : Fin L) :
    ∑ j : Fin (L + 1), stepService st (i, j) ≤ 1 := by
  rw [sum_stepService_station_eq]; split_ifs <;> omega

end ExogAndService

/-- Step-`t` Bernoulli arrival and service-indexed routing noise read from `ω`. -/
noncomputable def queueingStepNoise {L : ℕ} (net : RingNetwork L) (T : NetworkClass L → ℕ) (t : ℕ)
    (ω : QueueingSampleSpace L) : StepNoise L :=
  (fun i ↦ decide ((ω ((i, 0), t) : ℝ) ≤ net.p i),
   fun i j ↦ decide (net.q i j < (ω ((i, j.succ), T (i, j.succ)) : ℝ)))

/-- Unfolding identity for `queueingStepNoise`. -/
theorem queueingStepNoise_def {L : ℕ} (net : RingNetwork L) (T : NetworkClass L → ℕ) (t : ℕ)
    (ω : QueueingSampleSpace L) :
    queueingStepNoise net T t ω =
      (fun i ↦ decide ((ω ((i, 0), t) : ℝ) ≤ net.p i),
       fun i j ↦ decide (net.q i j < (ω ((i, j.succ), T (i, j.succ)) : ℝ))) := by rfl

section Routing

variable {L : ℕ} [NeZero L] (net : RingNetwork L) (ω : QueueingSampleSpace L)

/-- Routing indicator vector `φ^{c}_{kl}(n)` for the `(n + 1)`-th (`0`-indexed `n`-th) service
completion at customer class `c`. -/
noncomputable def routingVec (c : NetworkClass L) (n : ℕ) (kl : NetworkClass L) : ℕ :=
  Fin.cases (if kl = (c.1 + 1, c.1.succ) then 1 else 0)
    (fun j ↦ if kl = (c.1 + 1, j.succ) ∧ net.q c.1 j < (ω ((c.1, j.succ), n) : ℝ) then 1 else 0)
    c.2

/-- Deterministic routing indicator from external queue `(i, 0)` into ring class
`(i + 1, i.succ)`. -/
@[simp, grind =]
theorem routingVec_zero (i : Fin L) (n : ℕ) (kl : NetworkClass L) :
    routingVec net ω (i, 0) n kl = if kl = (i + 1, i.succ) then 1 else 0 := by rfl

/-- Bernoulli routing indicator from ring class `(i, j.succ)` into `(i + 1, j.succ)`. -/
@[simp, grind =]
theorem routingVec_succ (i j : Fin L) (n : ℕ) (kl : NetworkClass L) :
    routingVec net ω (i, j.succ) n kl =
      if kl = (i + 1, j.succ) ∧ net.q i j < (ω ((i, j.succ), n) : ℝ) then 1 else 0 := by rfl

/-- Each one-step routing indicator `routingVec net ω c n kl` is at most `1`. -/
theorem routingVec_le_one (c : NetworkClass L) (n : ℕ) (kl : NetworkClass L) :
    routingVec net ω c n kl ≤ 1 := by
  rcases c with ⟨i, jc⟩; induction jc using Fin.cases <;>
    [rw [routingVec_zero]; rw [routingVec_succ]] <;> split_ifs <;> omega

/-- No internal routing ever targets an external queue `(k, 0)`. -/
@[simp]
theorem routingVec_to_zero (c : NetworkClass L) (n : ℕ) (k : Fin L) :
    routingVec net ω c n (k, 0) = 0 := by
  rcases c with ⟨_, jc⟩; induction jc using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]

/-- Cumulative routing process `Φ^c_{kl}(N) = ∑_{m < N} φ^c_{kl}(m)`. -/
noncomputable def cumRouting (c kl : NetworkClass L) (N : ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, routingVec net ω c m kl

/-- Unfolding identity for `cumRouting`. -/
theorem cumRouting_def (c kl : NetworkClass L) (N : ℕ) :
    cumRouting net ω c kl N = ∑ m ∈ Finset.range N, routingVec net ω c m kl := by rfl

/-- Zero cumulative routing at `N = 0`. -/
@[simp, grind =]
theorem cumRouting_zero (c kl : NetworkClass L) : cumRouting net ω c kl 0 = 0 := by
  simp [cumRouting_def]

/-- One-step recursion for `cumRouting net ω c kl`. -/
theorem cumRouting_succ (c kl : NetworkClass L) (N : ℕ) :
    cumRouting net ω c kl (N + 1) = cumRouting net ω c kl N + routingVec net ω c N kl := by
  rw [cumRouting_def, cumRouting_def, Finset.sum_range_succ]

/-- Monotonicity of `cumRouting net ω c kl` in the service-count argument. -/
theorem monotone_cumRouting (c kl : NetworkClass L) : Monotone (cumRouting net ω c kl) :=
  monotone_nat_of_le_succ fun N ↦ by rw [cumRouting_succ]; exact Nat.le_add_right _ _

end Routing

-- `Stability1_9_sec5.tex:44-47`.
/-- Expectation identity `𝔼[φ^c_{kl}(n)] = P_{c, kl}` for the one-step routing indicators. -/
theorem integral_routingVec_eq_routingMatrix {L : ℕ} [NeZero L] (net : RingNetwork L)
    (c : NetworkClass L) (n : ℕ) (kl : NetworkClass L) :
    ∫ ω, (routingVec net ω c n kl : ℝ) ∂queueingMeasure L = routingMatrix net c kl := by
  rcases c with ⟨i, jc⟩; induction jc using Fin.cases with
  | zero => simp only [routingVec_zero, routingMatrix_zero_apply]; split_ifs <;> simp
  | succ j =>
    rw [routingMatrix_succ_apply]; by_cases hkl : kl = (i + 1, j.succ)
    · subst hkl; let hf : unitInterval → ℝ := fun u ↦ if net.q i j < (u : ℝ) then 1 else 0
      obtain ⟨hf_m, _, hf_int⟩ : Measurable hf ∧ (∀ u, ‖hf u‖ ≤ 1) ∧
          ∫ u, hf u ∂(volume : Measure unitInterval) = 1 - net.q i j :=
        unitInterval_ite_lt_spec (net.q_nonneg i j) (net.q_le_one i j)
      have heval : (queueingMeasure L).map (fun ω ↦ ω ((i, j.succ), n)) = volume := by
        rw [queueingMeasure_def]; exact Measure.infinitePi_map_eval _ ((i, j.succ), n)
      have hcongr : (fun ω : QueueingSampleSpace L ↦
          (routingVec net ω (i, j.succ) n (i + 1, j.succ) : ℝ)) = fun ω ↦ hf (ω ((i, j.succ), n)) :=
        funext fun ω ↦ by rw [routingVec_succ]; simp only [hf, true_and]; split_ifs <;> simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hcongr,
        ← integral_map (measurable_pi_apply ((i, j.succ), n)).aemeasurable
          hf_m.aestronglyMeasurable,
        heval, hf_int]
    · simp [routingVec_succ, hkl]

section QueueProcesses

variable {L : ℕ} [NeZero L] (net : RingNetwork L) (x : MulticlassState L)
  (ω : QueueingSampleSpace L)

private noncomputable def queueRun : ℕ → MulticlassState L × (NetworkClass L → ℕ)
  | 0 => (x, 0)
  | t + 1 =>
    let p := queueRun t
    (multiclassStep p.1 (queueingStepNoise net p.2 t ω), fun c ↦ p.2 c + stepService p.1 c)

/-- Discrete-time multiclass network state process `X²(ω, t)` started at `x`. -/
noncomputable def queueStateProcess (t : ℕ) : MulticlassState L := (queueRun net x ω t).1

/-- Cumulative service-completion process `T^x_c(t)` started at `x`. -/
noncomputable def serviceCount (t : ℕ) (c : NetworkClass L) : ℕ := (queueRun net x ω t).2 c

/-- Initial condition `queueStateProcess net x ω 0 = x`. -/
@[simp, grind =]
theorem queueStateProcess_zero : queueStateProcess net x ω 0 = x := by rfl

/-- Initial condition `serviceCount net x ω 0 c = 0`. -/
@[simp, grind =]
theorem serviceCount_zero (c : NetworkClass L) : serviceCount net x ω 0 c = 0 := by rfl

/-- One-step evolution of `queueStateProcess`. -/
@[simp, grind =]
theorem queueStateProcess_succ (t : ℕ) :
    queueStateProcess net x ω (t + 1) =
      multiclassStep (queueStateProcess net x ω t)
        (queueingStepNoise net (serviceCount net x ω t) t ω) := by rfl

/-- One-step evolution of `serviceCount`. -/
@[simp, grind =]
theorem serviceCount_succ (t : ℕ) (c : NetworkClass L) :
    serviceCount net x ω (t + 1) c =
      serviceCount net x ω t c + stepService (queueStateProcess net x ω t) c := by rfl

/-- Discrete-time queue-length process `Q^x_c(t)`. -/
noncomputable def queueLength (t : ℕ) (c : NetworkClass L) : ℕ :=
  multiclassQueue (queueStateProcess net x ω t) c

/-- Unfolding identity for `queueLength`. -/
theorem queueLength_def (t : ℕ) (c : NetworkClass L) :
    queueLength net x ω t c = multiclassQueue (queueStateProcess net x ω t) c := by rfl

/-- Initial queue length `queueLength net x ω 0 c = multiclassQueue x c`. -/
@[simp, grind =]
theorem queueLength_at_zero (c : NetworkClass L) :
    queueLength net x ω 0 c = multiclassQueue x c := by rfl

/-- Cumulative idle time `I^x_i(t) = t - ∑_{j=0}^L T^x_{ij}(t)` of station `i`. -/
noncomputable def stationIdleTime (t : ℕ) (i : Fin L) : ℕ :=
  t - ∑ j : Fin (L + 1), serviceCount net x ω t (i, j)

/-- Unfolding identity for `stationIdleTime`. -/
theorem stationIdleTime_def (t : ℕ) (i : Fin L) :
    stationIdleTime net x ω t i = t - ∑ j : Fin (L + 1), serviceCount net x ω t (i, j) := by rfl

/-- Cumulative service time `I^x_{i0}(t) = t - ∑_{j=1}^L T^x_{ij}(t)` available for `(i, 0)`. -/
noncomputable def stationAvailTimeZero (t : ℕ) (i : Fin L) : ℕ :=
  t - ∑ j : Fin L, serviceCount net x ω t (i, j.succ)

/-- Unfolding identity for `stationAvailTimeZero`. -/
theorem stationAvailTimeZero_def (t : ℕ) (i : Fin L) :
    stationAvailTimeZero net x ω t i = t - ∑ j : Fin L, serviceCount net x ω t (i, j.succ) := by rfl

private lemma cumRouting_add_stepService (st : MulticlassState L) (kl c : NetworkClass L) (N : ℕ) :
    cumRouting net ω kl c (N + stepService st kl) =
      cumRouting net ω kl c N + stepService st kl * routingVec net ω kl N c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (stepService_le_one st kl) with h | h <;>
    simp [h, cumRouting_succ]

private lemma queueLength_add_serviceCount_eq (t : ℕ) (c : NetworkClass L) :
    queueLength net x ω t c + serviceCount net x ω t c =
      queueLength net x ω 0 c + exogArrivals net ω c t +
        ∑ kl : NetworkClass L, cumRouting net ω kl c (serviceCount net x ω t kl) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum :
        (∑ kl : NetworkClass L, cumRouting net ω kl c (serviceCount net x ω (t + 1) kl)) =
          (∑ kl : NetworkClass L, cumRouting net ω kl c (serviceCount net x ω t kl)) +
            ∑ kl : NetworkClass L, stepService (queueStateProcess net x ω t) kl *
              routingVec net ω kl (serviceCount net x ω t kl) c := by
      simp_rw [serviceCount_succ, cumRouting_add_stepService]; exact Finset.sum_add_distrib
    rcases c with ⟨i, jc⟩; induction jc using Fin.cases with
    | zero =>
      have hle : stepService (queueStateProcess net x ω t) (i, 0) ≤ queueLength net x ω t (i, 0) :=
        stepService_le_queue (queueStateProcess net x ω t) (i, 0)
      have hqstep : queueLength net x ω (t + 1) (i, 0) =
          queueLength net x ω t (i, 0) - stepService (queueStateProcess net x ω t) (i, 0) +
            (if (ω ((i, 0), t) : ℝ) ≤ net.p i then 1 else 0) := by
        rw [queueLength_def, queueStateProcess_succ, multiclassQueue_multiclassStep_zero,
          queueLength_def, stepService_zero, queueingStepNoise_def]; simp
      rw [hqstep, serviceCount_succ, exogArrivals_zero, Finset.sum_range_succ, ← exogArrivals_zero,
        hsum, show (∑ kl : NetworkClass L, stepService (queueStateProcess net x ω t) kl *
          routingVec net ω kl (serviceCount net x ω t kl) (i, 0)) = 0 by simp, add_zero]; omega
    | succ j =>
      let k := i - 1; rw [show i = k + 1 from (sub_add_cancel i 1).symm] at ih hsum ⊢
      let st := queueStateProcess net x ω t; let T := serviceCount net x ω t
      have hrout : (∑ kl : NetworkClass L, stepService st kl * routingVec net ω kl (T kl)
          (k + 1, j.succ)) = queueLength net x ω (t + 1) (k + 1, j.succ) := by
        rw [Fintype.sum_prod_type]
        have hrow (r : Fin L) :
            (∑ col : Fin (L + 1), stepService st (r, col) *
                routingVec net ω (r, col) (T (r, col)) (k + 1, j.succ)) =
              if r = k then (if k = j then 1 else 0) * stepService st (k, 0) +
                multiclassQueue st (k, j.succ) *
                  (if net.q k j < (ω ((k, j.succ), T (k, j.succ)) : ℝ) then 1 else 0)
              else 0 := by
          rw [Fin.sum_univ_succ]; by_cases hrk : r = k
          · simp only [hrk, ↓reduceIte, stepService_succ, routingVec_zero, routingVec_succ,
              Prod.mk.injEq, Fin.succ_inj, true_and]; congr 1
            · by_cases hkj : k = j <;> [simp [hkj]; simp [hkj, Ne.symm hkj]]
            · rw [Finset.sum_eq_single j]
              · by_cases hq : net.q k j < (ω ((k, j.succ), T (k, j.succ)) : ℝ) <;> simp [hq]
              · intro l _ hlj; simp [hlj.symm]
              · intro hm; exact absurd (Finset.mem_univ j) hm
          · simp [hrk, show k + 1 ≠ r + 1 from fun heq ↦ hrk (add_right_cancel heq).symm,
              routingVec_zero, routingVec_succ]
        simp_rw [hrow]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ k) hc,
          queueLength_def, queueStateProcess_succ, multiclassQueue_multiclassStep_add_one_succ,
          stepService_zero, queueingStepNoise_def]
        simp [st, T]
      change queueLength net x ω (t + 1) (k + 1, j.succ) +
        serviceCount net x ω (t + 1) (k + 1, j.succ) = _
      rw [serviceCount_succ, stepService_succ, ← queueLength_def, exogArrivals_succ, hsum]
      rw [exogArrivals_succ] at ih; dsimp only [st, T] at hrout; rw [hrout]; omega

-- `Stability1_9_sec5.tex:63-65`, `\label{queueing eq 1}`.
/-- Discrete-time flow conservation equation for `queueLength`. -/
theorem queueing_eq_one (t : ℕ) (c : NetworkClass L) :
    (queueLength net x ω t c : ℝ) =
      (queueLength net x ω 0 c : ℝ) + (exogArrivals net ω c t : ℝ) +
        (∑ kl : NetworkClass L, (cumRouting net ω kl c (serviceCount net x ω t kl) : ℝ)) -
        (serviceCount net x ω t c : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (queueLength_add_serviceCount_eq net x ω t c)
  push_cast at hnat; linarith

-- `Stability1_9_sec5.tex:66-68`, `\label{queueing eq 2}`.
/-- Nonnegativity and `{-1, 0, 1}` one-step increment bound for `queueLength`. -/
theorem queueing_eq_two (t : ℕ) (c : NetworkClass L) :
    0 ≤ (queueLength net x ω t c : ℤ) ∧
      (queueLength net x ω (t + 1) c : ℤ) - (queueLength net x ω t c : ℤ) ∈
        ({-1, 0, 1} : Set ℤ) := by
  refine ⟨Nat.cast_nonneg _, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases c with ⟨i, jc⟩; induction jc using Fin.cases with
  | zero =>
    let st := queueStateProcess net x ω t
    have hqstep : queueLength net x ω (t + 1) (i, 0) =
        queueLength net x ω t (i, 0) - stepService st (i, 0) +
          (if (ω ((i, 0), t) : ℝ) ≤ net.p i then 1 else 0) := by
      rw [queueLength_def, queueStateProcess_succ, multiclassQueue_multiclassStep_zero,
        queueLength_def, stepService_zero, queueingStepNoise_def]; simp [st]
    have hle1 := stepService_le_one st (i, 0)
    have hleQ : stepService st (i, 0) ≤ queueLength net x ω t (i, 0) := stepService_le_queue st _
    rw [hqstep]; split_ifs <;> omega
  | succ j =>
    have h0 : queueLength net x ω t (i, j.succ) ≤ 1 := multiclassQueue_succ_le_one _ i j
    have h1 : queueLength net x ω (t + 1) (i, j.succ) ≤ 1 := multiclassQueue_succ_le_one _ i j
    omega

/-- `{0, 1}` step dichotomy for `serviceCount`. -/
theorem serviceCount_succ_eq_or (t : ℕ) (c : NetworkClass L) :
    serviceCount net x ω (t + 1) c = serviceCount net x ω t c ∨
      serviceCount net x ω (t + 1) c = serviceCount net x ω t c + 1 := by
  rw [serviceCount_succ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
    (stepService_le_one (queueStateProcess net x ω t) c) with h | h <;> simp [h]

-- `Stability1_9_sec5.tex:70-72`, `\label{queueing eq 3}`.
/-- Monotonicity, unit-increment bound, and zero initial value for `serviceCount`. -/
theorem queueing_eq_three (c : NetworkClass L) :
    Monotone (fun t ↦ serviceCount net x ω t c) ∧
      (∀ t, serviceCount net x ω (t + 1) c - serviceCount net x ω t c ≤ 1) ∧
      serviceCount net x ω 0 c = 0 :=
  ⟨monotone_nat_of_le_succ fun t ↦ by rw [serviceCount_succ]; exact Nat.le_add_right _ _,
   fun t ↦ by rw [serviceCount_succ, Nat.add_sub_cancel_left]; exact stepService_le_one _ c, rfl⟩

private lemma sum_serviceCount_station_le (t : ℕ) (i : Fin L) :
    ∑ j : Fin (L + 1), serviceCount net x ω t (i, j) ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [serviceCount_succ]; rw [Finset.sum_add_distrib]
    exact Nat.add_le_add ih (sum_stepService_station_le_one _ i)

/-- One-step recursion for `stationIdleTime`. -/
theorem stationIdleTime_succ (t : ℕ) (i : Fin L) :
    stationIdleTime net x ω (t + 1) i =
      stationIdleTime net x ω t i +
        (1 - ∑ j : Fin (L + 1), stepService (queueStateProcess net x ω t) (i, j)) := by
  rw [stationIdleTime_def, stationIdleTime_def]; simp_rw [serviceCount_succ]
  rw [Finset.sum_add_distrib]; have := sum_serviceCount_station_le net x ω t i
  have := sum_stepService_station_le_one (queueStateProcess net x ω t) i; omega

-- `Stability1_9_sec5.tex:82-84`, `\label{queueing eq 4}`.
/-- Real-cast identity `I^x_i(t) = t - ∑_j T^x_{ij}(t)` and monotonicity of `stationIdleTime`. -/
theorem queueing_eq_four (i : Fin L) :
    (∀ t, (stationIdleTime net x ω t i : ℝ) =
      (t : ℝ) - ∑ j : Fin (L + 1), (serviceCount net x ω t (i, j) : ℝ)) ∧
      Monotone (fun t ↦ stationIdleTime net x ω t i) :=
  ⟨fun t ↦ by
      rw [stationIdleTime_def, Nat.cast_sub (sum_serviceCount_station_le net x ω t i),
        Nat.cast_sum],
   monotone_nat_of_le_succ fun t ↦ by rw [stationIdleTime_succ]; exact Nat.le_add_right _ _⟩

/-- Pointwise work-conserving identity at time `t` and class `(i, j)`. -/
theorem queueLength_mul_idleTime_diff_eq_zero (t : ℕ) (i : Fin L) (j : Fin (L + 1)) :
    queueLength net x ω t (i, j) *
      (stationIdleTime net x ω (t + 1) i - stationIdleTime net x ω t i) = 0 := by
  rw [stationIdleTime_succ, Nat.add_sub_cancel_left, sum_stepService_station_eq]
  by_cases hsum : ∑ l : Fin (L + 1), multiclassQueue (queueStateProcess net x ω t) (i, l) = 0
  · simp [show queueLength net x ω t (i, j) = 0 from
      Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)]
  · simp [hsum]

-- `Stability1_9_sec5.tex:85-87`, `\label{queueing eq 5}`.
/-- Discrete-time work-conserving identity `∑_{t=0}^∞ ∑_j Q^x_{ij}(t) ΔI^x_i(t) = 0`. -/
theorem queueing_eq_five (i : Fin L) :
    (∑' t : ℕ, ∑ j : Fin (L + 1), queueLength net x ω t (i, j) *
      (stationIdleTime net x ω (t + 1) i - stationIdleTime net x ω t i)) = 0 := by
  simp [queueLength_mul_idleTime_diff_eq_zero]

private lemma sum_serviceCount_succ_le (t : ℕ) (i : Fin L) :
    ∑ j : Fin L, serviceCount net x ω t (i, j.succ) ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [serviceCount_succ, stepService_succ]; rw [Finset.sum_add_distrib]
    exact Nat.add_le_add ih (sum_multiclassQueue_succ_le_one _ i)

private lemma stationAvailTimeZero_succ (t : ℕ) (i : Fin L) :
    stationAvailTimeZero net x ω (t + 1) i =
      stationAvailTimeZero net x ω t i +
        (1 - ∑ j : Fin L, multiclassQueue (queueStateProcess net x ω t) (i, j.succ)) := by
  rw [stationAvailTimeZero_def, stationAvailTimeZero_def]
  simp_rw [serviceCount_succ, stepService_succ]; rw [Finset.sum_add_distrib]
  have := sum_serviceCount_succ_le net x ω t i
  have := sum_multiclassQueue_succ_le_one (queueStateProcess net x ω t) i; omega

-- `Stability1_9_sec5.tex:98-100`, `\label{queueing eq 6}`.
/-- High-priority ring-service identity `∑_{t=0}^∞ ∑_{j ≥ 1} Q^x_{ij}(t) ΔI^x_{i0}(t) = 0`. -/
theorem queueing_eq_six (i : Fin L) :
    (∑' t : ℕ, ∑ j : Fin L, queueLength net x ω t (i, j.succ) *
      (stationAvailTimeZero net x ω (t + 1) i - stationAvailTimeZero net x ω t i)) = 0 := by
  have hterm (t : ℕ) (j : Fin L) :
      queueLength net x ω t (i, j.succ) *
        (stationAvailTimeZero net x ω (t + 1) i - stationAvailTimeZero net x ω t i) = 0 := by
    rw [stationAvailTimeZero_succ, Nat.add_sub_cancel_left]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (sum_multiclassQueue_succ_le_one (queueStateProcess net x ω t) i) with h0 | h1
    · rw [show queueLength net x ω t (i, j.succ) = 0 from
        Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j), zero_mul]
    · rw [h1, Nat.sub_self, mul_zero]
  simp [hterm]

end QueueProcesses

/-! ### 2. Markov Chain Law of `queueStateProcess` -/

private noncomputable def queueSliceStepNoise {L : ℕ} (net : RingNetwork L)
    (u : NetworkClass L → unitInterval) : StepNoise L :=
  (fun i ↦ decide ((u (i, 0) : ℝ) ≤ net.p i),
   fun i j ↦ decide (net.q i j < (u (i, j.succ) : ℝ)))

private lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α] {P : α → Prop}
    [DecidablePred P] (hP : MeasurableSet {x | P x}) : Measurable (fun x ↦ decide (P x)) := by
  rw [show (fun x ↦ decide (P x)) = fun x ↦ if P x then true else false from
    funext fun x ↦ by by_cases hx : P x <;> simp [hx]]
  exact Measurable.ite hP measurable_const measurable_const

private lemma measurable_queueSliceStepNoise {L : ℕ} (net : RingNetwork L) :
    Measurable (queueSliceStepNoise net) :=
  Measurable.prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_decide_of_measurableSet
      (measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply (i, 0)))
        measurable_const))
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_decide_of_measurableSet (measurableSet_lt measurable_const
        (measurable_subtype_coe.comp (measurable_pi_apply (i, j.succ)))))

private def detService {L : ℕ} (ws : ℕ → MulticlassState L) (t : ℕ) (c : NetworkClass L) : ℕ :=
  ∑ s ∈ Finset.range t, stepService (ws s) c

private lemma monotone_detService {L : ℕ} (ws : ℕ → MulticlassState L) (c : NetworkClass L) :
    Monotone (fun t ↦ detService ws t c) :=
  monotone_nat_of_le_succ fun _ ↦ by simp [detService, Finset.sum_range_succ]

private def pastCoords {L : ℕ} (ws : ℕ → MulticlassState L) (n : ℕ) : Set (NetworkClass L × ℕ) :=
  {p | p.2 < Fin.cases n (fun j ↦ detService ws n (p.1.1, j.succ)) p.1.2}

private lemma map_multiclassStep_queueSliceStepNoise {L : ℕ} [NeZero L] (net : RingNetwork L)
    (st : MulticlassState L) :
    (Measure.infinitePi fun _ : NetworkClass L ↦ (volume : Measure unitInterval)).map
      (fun u ↦ multiclassStep st (queueSliceStepNoise net u)) = multiclassKernel net st := by
  let emb : NetworkClass L → ℕ × NetworkClass L := fun c ↦
    Fin.cases (1, (c.1, 0)) (fun j ↦ (0, (c.1, j.succ))) c.2
  have hemb_inj : Function.Injective emb := fun c₁ c₂ h ↦ by
    have hsnd : ∀ c, (emb c).2 = c := fun ⟨_, jc⟩ ↦ by induction jc using Fin.cases <;> rfl
    rw [← hsnd c₁, ← hsnd c₂, h]
  have hm1 : Measurable fun u ↦ multiclassStep st (queueSliceStepNoise net u) :=
    (measurable_of_countable (multiclassStep st)).comp (measurable_queueSliceStepNoise net)
  have hm2 : Measurable (fun (ω : CouplingSpace L) c ↦ ω (emb c)) :=
    measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (emb c)
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ (volume : Measure unitInterval))
      hemb_inj, Measure.map_map hm1 hm2]
  change (couplingMeasure L).map ((fun path : ℕ → MulticlassState L ↦ path 1) ∘
      fun ω t ↦ coupledMulticlass net st t ω) = multiclassKernel net st
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable
      (hasLaw_coupledMulticlass net st).aemeasurable, (hasLaw_coupledMulticlass net st).map_eq,
      Measure.markovChainLaw_map_eval, pow_one,
      Measure.dirac_bind (multiclassKernel net).measurable]

section MarkovLaw

variable {L : ℕ} [NeZero L] (net : RingNetwork L) (x : MulticlassState L)

private lemma measurable_queueRun (t : ℕ) :
    Measurable (fun ω : QueueingSampleSpace L ↦ queueRun net x ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hst : Measurable (fun ω ↦ (queueRun net x ω t).1) := measurable_fst.comp ih
    have hT : Measurable (fun ω ↦ (queueRun net x ω t).2) := measurable_snd.comp ih
    let coord (ω : QueueingSampleSpace L) (c : NetworkClass L) : unitInterval :=
      Fin.cases (ω ((c.1, 0), t))
        (fun j ↦ ω ((c.1, j.succ), (queueRun net x ω t).2 (c.1, j.succ))) c.2
    have hslice : Measurable coord := measurable_pi_iff.mpr fun ⟨i, jc⟩ ↦ by
      induction jc using Fin.cases with
      | zero => exact measurable_pi_apply ((i, 0), t)
      | succ j =>
        dsimp only [coord, Fin.cases_succ]; intro s hs
        rw [show (fun ω : QueueingSampleSpace L ↦
            ω ((i, j.succ), (queueRun net x ω t).2 (i, j.succ))) ⁻¹' s =
            ⋃ m : ℕ, ((fun ω ↦ (queueRun net x ω t).2 (i, j.succ)) ⁻¹' {m}) ∩
              ((fun ω : QueueingSampleSpace L ↦ ω ((i, j.succ), m)) ⁻¹' s) by ext ω; simp]
        exact MeasurableSet.iUnion fun m ↦ ((measurableSet_singleton m).preimage
          ((measurable_pi_apply (i, j.succ)).comp hT)).inter ((measurable_pi_apply _) hs)
    exact ((measurable_of_countable (Function.uncurry multiclassStep)).comp (hst.prodMk
      ((measurable_queueSliceStepNoise net).comp hslice))).prodMk (measurable_pi_iff.mpr fun c ↦
      (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp (((measurable_pi_apply c).comp
      hT).prodMk ((measurable_of_countable (fun st ↦ stepService st c)).comp hst)))

/-- Measurability of `queueStateProcess net x · t` on `QueueingSampleSpace L`. -/
theorem measurable_queueStateProcess (t : ℕ) :
    Measurable (fun ω : QueueingSampleSpace L ↦ queueStateProcess net x ω t) :=
  measurable_fst.comp (measurable_queueRun net x t)

private lemma serviceCount_eq_detService (ω : QueueingSampleSpace L) (ws : ℕ → MulticlassState L)
    (t : ℕ) (h : ∀ s < t, queueStateProcess net x ω s = ws s) :
    serviceCount net x ω t = detService ws t := by
  induction t with
  | zero => ext c; simp [detService]
  | succ t ih =>
    ext c
    rw [serviceCount_succ, ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]
    simp [detService, Finset.sum_range_succ]

private lemma queueStateProcess_prefix_congr (ws : ℕ → MulticlassState L) (n : ℕ)
    {ω₁ ω₂ : QueueingSampleSpace L}
    (hdom : (pastCoords ws n).domRestrict ω₁ = (pastCoords ws n).domRestrict ω₂)
    (h₁ : ∀ s ≤ n, queueStateProcess net x ω₁ s = ws s) :
    ∀ s ≤ n, queueStateProcess net x ω₂ s = ws s := by
  have heq_on : ∀ p ∈ pastCoords ws n, ω₁ p = ω₂ p := fun p hp ↦ congrFun hdom ⟨p, hp⟩
  intro s hs; induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s
    · simpa using h₁ 0 (Nat.zero_le n)
    · have hsn : s < n := Nat.lt_of_succ_le hs
      have hT₁ := serviceCount_eq_detService net x ω₁ ws s fun r hr ↦ h₁ r (hr.le.trans hsn.le)
      have hT₂ := serviceCount_eq_detService net x ω₂ ws s fun r hr ↦
        ih r (Nat.lt_succ_of_lt hr) (hr.le.trans hsn.le)
      rw [queueStateProcess_succ, ih s (Nat.lt_succ_self s) hsn.le, hT₂, ← h₁ (s + 1) hs,
        queueStateProcess_succ, h₁ s hsn.le, hT₁]
      refine ext_multiclassQueue fun ⟨i, jc⟩ ↦ ?_; induction jc using Fin.cases with
      | zero => simp [queueingStepNoise_def, (heq_on ((i, 0), s) hsn).symm]
      | succ j =>
        let k := i - 1; rw [show i = k + 1 from (sub_add_cancel i 1).symm,
          multiclassQueue_multiclassStep_add_one_succ, multiclassQueue_multiclassStep_add_one_succ,
          queueingStepNoise_def, queueingStepNoise_def]; dsimp only; congr 1
        by_cases hqk : multiclassQueue (ws s) (k, j.succ) = 0
        · rw [hqk, zero_mul, zero_mul]
        · have hlt_s1 : detService ws s (k, j.succ) < detService ws (s + 1) (k, j.succ) := by
            have hpos : 0 < stepService (ws s) (k, j.succ) := by
              simpa [stepService_succ] using Nat.pos_of_ne_zero hqk
            simp only [detService, Finset.sum_range_succ]; omega
          simp only [heq_on ((k, j.succ), detService ws s (k, j.succ))
            (hlt_s1.trans_le (monotone_detService ws (k, j.succ) hs))]

private lemma queueingMeasure_prefix_eq (ws : ℕ → MulticlassState L) (n : ℕ) :
    queueingMeasure L {ω | ∀ s ≤ n, queueStateProcess net x ω s = ws s} =
      (Measure.dirac x) {ws 0} *
        ∏ i : Fin n, multiclassKernel net (ws i.val) {ws (i.val + 1)} := by
  classical
  induction n with
  | zero =>
    simp only [Nat.le_zero, forall_eq, queueStateProcess_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hx : x = ws 0 <;> simp [hx]
  | succ n ih =>
    let A_n : Set (QueueingSampleSpace L) := {ω | ∀ s ≤ n, queueStateProcess net x ω s = ws s}
    have hAn_meas : MeasurableSet A_n := by
      rw [show A_n = ⋂ s ∈ Finset.range (n + 1),
        (fun ω ↦ queueStateProcess net x ω s) ⁻¹' {ws s} by ext ω; simp [A_n]]
      exact MeasurableSet.biInter (Finset.range (n + 1)).countable_toSet fun s _ ↦
        (measurableSet_singleton _).preimage (measurable_queueStateProcess net x s)
    let S := pastCoords ws n
    let extPast : (S → unitInterval) → QueueingSampleSpace L := fun u p ↦
      if hp : p ∈ S then u ⟨p, hp⟩ else 0
    have hext_meas : Measurable extPast := measurable_pi_iff.mpr fun p ↦ by
      dsimp [extPast]
      split_ifs with hp <;> [exact measurable_pi_apply (⟨p, hp⟩ : S); exact measurable_const]
    have hAn_eq : A_n = S.domRestrict ⁻¹' (extPast ⁻¹' A_n) := by
      ext ω; simp only [Set.mem_preimage]
      have hdom : S.domRestrict (extPast (S.domRestrict ω)) = S.domRestrict ω :=
        funext fun q ↦ by simp [extPast, q.2]
      exact ⟨queueStateProcess_prefix_congr net x ws n hdom.symm,
        queueStateProcess_prefix_congr net x ws n hdom⟩
    let g : NetworkClass L → NetworkClass L × ℕ := fun c ↦
      Fin.cases ((c.1, 0), n) (fun j ↦ ((c.1, j.succ), detService ws n (c.1, j.succ))) c.2
    have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ by
      have hfst : ∀ c, (g c).1 = c := fun ⟨_, jc⟩ ↦ by induction jc using Fin.cases <;> rfl
      rw [← hfst c₁, ← hfst c₂, h]
    have hg_compl (c : NetworkClass L) : g c ∈ Sᶜ := by
      rcases c with ⟨_, jc⟩; induction jc using Fin.cases <;> simp [g, S, pastCoords]
    let stepNext : QueueingSampleSpace L → MulticlassState L := fun ω ↦
      multiclassStep (ws n) (queueSliceStepNoise net (fun c ↦ ω (g c)))
    have hindep : IndepFun S.domRestrict stepNext (queueingMeasure L) := by
      rw [queueingMeasure_def]
      exact (indepFun_domRestrict_infinitePi
        (fun _ : NetworkClass L × ℕ ↦ (volume : Measure unitInterval))
        disjoint_compl_right).comp measurable_id
        (((measurable_of_countable (multiclassStep (ws n))).comp
          (measurable_queueSliceStepNoise net)).comp
          (measurable_pi_iff.mpr fun c ↦ measurable_pi_apply ⟨g c, hg_compl c⟩))
    have hstep_set :
        {ω | ∀ s ≤ n + 1, queueStateProcess net x ω s = ws s} =
          (S.domRestrict ⁻¹' (extPast ⁻¹' A_n)) ∩ (stepNext ⁻¹' {ws (n + 1)}) := by
      rw [← hAn_eq]; ext ω
      simp only [A_n, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hprev, hnext⟩ s hs ↦ ?_⟩
      · have hprev : ∀ s ≤ n, queueStateProcess net x ω s = ws s :=
          fun s hs ↦ h s (Nat.le_succ_of_le hs)
        have hlast := h (n + 1) le_rfl
        rw [queueStateProcess_succ, hprev n le_rfl,
          serviceCount_eq_detService net x ω ws n fun s hs ↦ hprev s hs.le] at hlast
        exact ⟨hprev, hlast⟩
      · rcases Nat.of_le_succ hs with hle | rfl
        · exact hprev s hle
        · rw [queueStateProcess_succ, hprev n le_rfl,
            serviceCount_eq_detService net x ω ws n fun r hr ↦ hprev r hr.le]
          exact hnext
    have hm1 : Measurable fun u ↦ multiclassStep (ws n) (queueSliceStepNoise net u) :=
      (measurable_of_countable (multiclassStep (ws n))).comp (measurable_queueSliceStepNoise net)
    have hm2 : Measurable (fun (ω : QueueingSampleSpace L) c ↦ ω (g c)) :=
      measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (g c)
    have hlaw_next :
        queueingMeasure L (stepNext ⁻¹' {ws (n + 1)}) =
          multiclassKernel net (ws n) {ws (n + 1)} := by
      change queueingMeasure L
        (((fun u ↦ multiclassStep (ws n) (queueSliceStepNoise net u)) ∘ fun ω c ↦ ω (g c)) ⁻¹'
          {ws (n + 1)}) = _
      rw [← Measure.map_apply (hm1.comp hm2) (measurableSet_singleton _), ← Measure.map_map hm1 hm2,
        queueingMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hg_inj,
        map_multiclassStep_queueSliceStepNoise]
    rw [hstep_set, hindep.measure_inter_preimage_eq_mul _ _ (hAn_meas.preimage hext_meas)
      (measurableSet_singleton _), ← hAn_eq, ih, hlaw_next, Fin.prod_univ_castSucc, mul_assoc]; rfl

-- `Stability1_9_sec5.tex:31-33`.
/-- **Path-law identification**: under `queueingMeasure L`, `t ↦ queueStateProcess net x ω t` has
law `markovChainLaw (Measure.dirac x) (multiclassKernel net)`. -/
theorem hasLaw_queueStateProcess :
    HasLaw (fun ω t ↦ queueStateProcess net x ω t)
      (markovChainLaw (Measure.dirac x) (multiclassKernel net)) (queueingMeasure L) := by
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ queueStateProcess net x ω t) (queueingMeasure L) :=
    fun t ↦ (measurable_queueStateProcess net x t).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac x) (multiclassKernel net) hmeas]
  intro n w; let ws : ℕ → MulticlassState L := fun s ↦ if hs : s < n + 1 then w ⟨s, hs⟩ else x
  have hws_lt {s : ℕ} (hs : s < n + 1) : ws s = w ⟨s, hs⟩ := by simp only [ws, hs, ↓reduceDIte]
  have hpre : prefixLaw (queueingMeasure L) (fun t ω ↦ queueStateProcess net x ω t) (n + 1) {w} =
      queueingMeasure L {ω | ∀ s ≤ n, queueStateProcess net x ω s = ws s} := by
    rw [prefixLaw_def, blockLaw_apply_of_measurable _ _ _ (fun i ↦ hmeas i.val)
      (measurableSet_singleton w)]; congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h s hs ↦ (congrFun h ⟨s, Nat.lt_succ_of_le hs⟩).trans
        (hws_lt (Nat.lt_succ_of_le hs)).symm,
      fun h ↦ funext fun ⟨s, hs⟩ ↦ (h s (Nat.le_of_lt_succ hs)).trans (hws_lt hs)⟩
  rw [hpre, queueingMeasure_prefix_eq, hws_lt (Nat.zero_lt_succ n)]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hws_lt (Nat.lt_succ_of_lt i.isLt), hws_lt (Nat.succ_lt_succ i.isLt)]; rfl

end MarkovLaw

/-! ### 3. Almost-Sure Strong Law of Large Numbers for Exogenous Arrivals and Routing -/

private lemma streamSlln_spec {L : ℕ} (c : NetworkClass L) {f : unitInterval → ℝ}
    (hf : Measurable f) (hbdd : ∀ u, ‖f u‖ ≤ 1) :
    let E : Set (QueueingSampleSpace L) :=
      {ω | Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n, f (ω (c, s))) / (n : ℝ)) atTop
        (𝓝 (∫ u, f u ∂(volume : Measure unitInterval)))}
    MeasurableSet E ∧ ∀ᵐ ω ∂queueingMeasure L, ω ∈ E := by
  intro E
  have hE : MeasurableSet E := MeasureTheory.measurableSet_tendsto_fun
    (fun _ ↦ (Finset.measurable_sum _ fun s _ ↦ hf.comp (measurable_pi_apply (c, s))).div_const _)
    measurable_const
  have hint : Integrable f (volume : Measure unitInterval) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hbdd)
  have hsl : ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)),
      Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n, f (u s)) / (n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂(volume : Measure unitInterval))) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi
      (volume : Measure unitInterval) hint] with u hu
    simpa only [smul_eq_mul, inv_mul_eq_div] using hu
  have hmap : (queueingMeasure L).map (fun ω s ↦ ω (c, s)) =
      Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval) := by
    rw [queueingMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ (Prod.mk.inj h).2
  have hset : MeasurableSet {u : ℕ → unitInterval |
      Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n, f (u s)) / (n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂(volume : Measure unitInterval)))} :=
    MeasureTheory.measurableSet_tendsto_fun
      (fun _ ↦ (Finset.measurable_sum _ fun s _ ↦ hf.comp (measurable_pi_apply s)).div_const _)
      measurable_const
  exact ⟨hE, (ae_map_iff (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (c, s)).aemeasurable
    hset).mp (hmap ▸ hsl)⟩

private def rawGoodSet {L : ℕ} (net : RingNetwork L) : Set (QueueingSampleSpace L) :=
  (⋂ i : Fin L,
    {ω | Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n,
      if (ω ((i, 0), s) : ℝ) ≤ net.p i then (1 : ℝ) else 0) / (n : ℝ)) atTop (𝓝 (net.p i))}) ∩
  (⋂ p : Fin L × Fin L,
    {ω | Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n,
      if net.q p.1 p.2 < (ω ((p.1, p.2.succ), s) : ℝ) then (1 : ℝ) else 0) / (n : ℝ)) atTop
      (𝓝 (1 - net.q p.1 p.2))})

private lemma rawGoodSet_spec {L : ℕ} [NeZero L] (net : RingNetwork L) :
    MeasurableSet (rawGoodSet net) ∧ queueingMeasure L (rawGoodSet net) = 1 ∧
      ∀ ω ∈ rawGoodSet net,
        (∀ c : NetworkClass L,
          Tendsto (fun n : ℕ ↦ (exogArrivals net ω c n : ℝ) / (n : ℝ)) atTop
            (𝓝 (fluidArrivalVec net c))) ∧
        (∀ kl c : NetworkClass L,
          Tendsto (fun n : ℕ ↦ (cumRouting net ω kl c n : ℝ) / (n : ℝ)) atTop
            (𝓝 (routingMatrix net kl c))) := by
  have h1 (i : Fin L) := by
    obtain ⟨hm, hb, hi⟩ := unitInterval_ite_le_spec (net.p_nonneg i) (net.p_le_one i)
    have hs := streamSlln_spec (L := L) (i, 0) hm hb; rwa [hi] at hs
  have h2 (p : Fin L × Fin L) := by
    obtain ⟨hm, hb, hi⟩ := unitInterval_ite_lt_spec (net.q_nonneg p.1 p.2) (net.q_le_one p.1 p.2)
    have hs := streamSlln_spec (L := L) (p.1, p.2.succ) hm hb; rwa [hi] at hs
  have hmeas : MeasurableSet (rawGoodSet net) :=
    (MeasurableSet.iInter fun i ↦ (h1 i).1).inter (MeasurableSet.iInter fun p ↦ (h2 p).1)
  have hae : ∀ᵐ ω ∂queueingMeasure L, ω ∈ rawGoodSet net := by
    simp only [rawGoodSet, Set.mem_inter_iff, Set.mem_iInter, eventually_and, ae_all_iff]
    exact ⟨fun i ↦ (h1 i).2, fun p ↦ (h2 p).2⟩
  have hone : queueingMeasure L (rawGoodSet net) = 1 := by
    have hc : queueingMeasure L (rawGoodSet net)ᶜ = 0 := ae_iff.mp hae
    simpa [hc] using (measure_add_measure_compl hmeas).trans (measure_univ (μ := queueingMeasure L))
  refine ⟨hmeas, hone, fun ω hω ↦ ⟨fun ⟨i, jc⟩ ↦ ?_, fun ⟨k, jkl⟩ c ↦ ?_⟩⟩
  · induction jc using Fin.cases with
    | zero =>
      rw [fluidArrivalVec_zero]; refine (Set.mem_iInter.mp hω.1 i).congr fun n ↦ ?_
      rw [exogArrivals_zero, Nat.cast_sum]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    | succ _ => simp
  · induction jkl using Fin.cases with
    | zero =>
      rw [routingMatrix_zero_apply]; by_cases hkc : c = (k + 1, k.succ)
      · simp only [hkc, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        simp [cumRouting_def, routingVec_zero, div_self hn_pos.ne']
      · simp [cumRouting_def, routingVec_zero, hkc]
    | succ j =>
      rw [routingMatrix_succ_apply]; by_cases hkc : c = (k + 1, j.succ)
      · subst hkc; simp only [↓reduceIte]
        refine (Set.mem_iInter.mp hω.2 (k, j)).congr fun n ↦ ?_
        rw [cumRouting_def, Nat.cast_sum]; congr 1
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [routingVec_succ]; simp only [true_and]; split_ifs <;> simp
      · simp [cumRouting_def, routingVec_succ, hkc]

/-- **Strong law of large numbers for exogenous arrivals and cumulative routing**: almost surely
under `queueingMeasure L`, `exogArrivals net ω c n / n → fluidArrivalVec net c` and
`cumRouting net ω kl c n / n → routingMatrix net kl c` for all classes `kl, c`. -/
theorem ae_slln_exogArrivals_and_cumRouting {L : ℕ} [NeZero L] (net : RingNetwork L) :
    ∀ᵐ ω ∂queueingMeasure L,
      (∀ c : NetworkClass L,
        Tendsto (fun n : ℕ ↦ (exogArrivals net ω c n : ℝ) / (n : ℝ)) atTop
          (𝓝 (fluidArrivalVec net c))) ∧
      (∀ kl c : NetworkClass L,
        Tendsto (fun n : ℕ ↦ (cumRouting net ω kl c n : ℝ) / (n : ℝ)) atTop
          (𝓝 (routingMatrix net kl c))) := by
  obtain ⟨hmeas, hone, hspec⟩ := rawGoodSet_spec net
  have hae : ∀ᵐ ω ∂queueingMeasure L, ω ∈ rawGoodSet net :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hone)
  exact hae.mono hspec

end Papers.arxiv_2206_07006
