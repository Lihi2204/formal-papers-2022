module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang and He Chen,
   "Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals",
   arXiv:2206.00874 (v1, 2022), https://arxiv.org/abs/2206.00874.
   Original paper copyright (c) 2022 Qian Wang and He Chen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2206_00874.SamplePathAoI

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Moments, Variance Cancellation, and Ergodic Average AoI Limit in FSA-RD

This module proves the probabilistic renewal properties, variance-cancellation identities
(Eqs. (5)–(8)), and almost-sure ergodic time-average AoI limit (Eqs. (3) and (18)) on the
infinite-frame FSA-RD space `NetworkOmega N M V` / `networkMeasure` of Wang and Chen
(`arXiv:2206.00874v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cycle service-time & offset distributions (Eqs. (9)–(10))**:
   Using `hasLaw_renewalBlock` and `iIndepFun_renewalBlock`, we prove `identDistrib_rxOffset`,
   `identDistrib_genAgeCycle`, `identDistrib_serviceTimeCycle`, `L²`/`L¹` integrability, and exact
   closed-form expectations `expected_genAgeCycle`, `expected_rxOffset`, and
   `expected_serviceTimeCycle`.
2. **Independence & variance-cancellation identities (Eqs. (5)–(8))**:
   Combining `indepFun_stopping_shiftAfter` with
   `indepFun_generationAge_transmissionOffset_cond_succeeds` and the product structure of
   `cycleMeasure`, we prove Eqs. (5)–(8):
   `expected_interDeparture_sq`, `expected_serviceTime_mul_interDeparture`, and
   `expected_cyclePolygonArea_div_eq`.
3. **Almost-sure time-average AoI limit (Eqs. (3) and (18))**:
   Applying `strong_law_one_dependent_ae` to consecutive renewal blocks yields
   `tendsto_slotAoI_cesaro_ae`, proving convergence of `(∑ t ∈ Finset.range T, δ_u(t)) / T`
   almost surely to Eq. (18).
4. **Non-degenerate witnesses**:
   `exists_networkMeasure_ergodic_witness` and `variance_rxOffset_pos_witness` verify joint
   satisfiability and genuine variance positivity `0 < Var(α)`.
-/

public section

namespace Papers.arxiv_2206_00874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function ProbabilityTheory

/-! ### Helper Infrastructure -/

private lemma measurable_discrete_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (f : α → β) : Measurable f :=
  fun _ _ ↦ MeasurableSet.of_discrete

private lemma prob_succEvent_pos' (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) := by
  rw [show succEvent u = {x : FrameOutcome N M V | succeeds x u = true} by
    ext x; exact mem_succEvent_iff u x]
  rw [prob_succeeds]
  have hp := packetAvailProb_pos (by omega : 1 ≤ M) hρ0 hρ1
  positivity

private lemma succEvent_eq_set {N M V : ℕ} (u : Fin N) :
    succEvent (M := M) (V := V) u = {x : FrameOutcome N M V | succeeds x u = true} := by
  ext x; exact mem_succEvent_iff u x

private lemma succFrame_eval_eq {N M V : ℕ} (u : Fin N) (i : ℕ) :
    (fun ω : NetworkOmega N M V ↦ ω (succFrame u ω i)) =
      fun ω ↦ (renewalBlock (succEvent u) ω i).2 := by
  funext ω
  simp only [renewalBlock_def, succFrame_def]

private lemma measurable_succFrame_eval {N M V : ℕ} (u : Fin N) (i : ℕ) :
    Measurable (fun ω : NetworkOmega N M V ↦ ω (succFrame u ω i)) := by
  rw [succFrame_eval_eq u i]
  exact measurable_snd.comp (measurable_renewalBlock (succEvent u) i)

private lemma ae_infinitelyOften_succEvent (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    ∀ᵐ ω ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1),
      ω ∈ infinitelyOften (succEvent u) := by
  rw [networkMeasure_def]
  exact ae_infinitelyOften (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
    (prob_succEvent_pos' N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u)

private lemma hasLaw_succFrame_eval (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    HasLaw (fun ω : NetworkOmega N M V ↦ ω (succFrame u ω i))
      ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| succEvent u])
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hA := prob_succEvent_pos' N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hblock := hasLaw_renewalBlock
    (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) hA i
  have : IsProbabilityMeasure
      ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| succEvent u]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) = 0 := by
        simp [measureReal_def, h0]
      linarith
  refine ⟨(measurable_succFrame_eval u i).aemeasurable, ?_⟩
  have hcomp : (fun ω : NetworkOmega N M V ↦ ω (succFrame u ω i)) =
      Prod.snd ∘ (fun ω ↦ renewalBlock (succEvent u) ω i) :=
    succFrame_eval_eq u i
  rw [hcomp, networkMeasure_def,
    ← Measure.map_map measurable_snd (measurable_renewalBlock _ i),
    hblock.map_eq, cycleMeasure_def, Measure.map_snd_prod]
  simp

private lemma memLp_two_of_measurable_finite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] [Finite E] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Measurable X) (g : E → ℝ) : MemLp (fun ω ↦ g (X ω)) 2 P := by
  have : Fintype E := Fintype.ofFinite E
  by_cases hne : Nonempty E
  · have hne' : (Finset.univ : Finset E).Nonempty := Finset.univ_nonempty
    let Mbound : ℝ := Finset.univ.sup' hne' (fun x : E ↦ ‖g x‖)
    refine MemLp.of_bound ((measurable_discrete_fun g |>.comp hX).aestronglyMeasurable) Mbound
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.le_sup' (fun x : E ↦ ‖g x‖) (Finset.mem_univ (X ω))
  · refine MemLp.of_bound ((measurable_discrete_fun g |>.comp hX).aestronglyMeasurable) 0
      (Filter.Eventually.of_forall fun ω ↦ False.elim (hne ⟨X ω⟩))

/-! ### Cycle Service-Time & Offset Distributions (Eqs. (9)–(10)) -/

/-- Cycle transmission offsets `(rxOffset u · i)` are identically distributed for all `i : ℕ`. -/
theorem identDistrib_rxOffset (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i j : ℕ) :
    IdentDistrib (fun ω ↦ (rxOffset u ω i : ℝ)) (fun ω ↦ (rxOffset u ω j : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hi := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hj := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u j
  have hcast : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω i : ℝ)) =
      (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω i)) := by
    ext ω; simp [rxOffset_def]
  have hcastj : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω j : ℝ)) =
      (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω j)) := by
    ext ω; simp [rxOffset_def]
  rw [hcast, hcastj]
  exact (hi.identDistrib hj).comp (measurable_discrete_fun _)

/-- Cycle generation ages `(genAgeCycle u · i)` are identically distributed for all `i : ℕ`. -/
theorem identDistrib_genAgeCycle (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i j : ℕ) :
    IdentDistrib (fun ω ↦ (genAgeCycle u ω i : ℝ)) (fun ω ↦ (genAgeCycle u ω j : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hi := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hj := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u j
  have hcast : (fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω i : ℝ)) =
      (fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω i)) := by
    ext ω; simp [genAgeCycle_def]
  have hcastj : (fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω j : ℝ)) =
      (fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω j)) := by
    ext ω; simp [genAgeCycle_def]
  rw [hcast, hcastj]
  exact (hi.identDistrib hj).comp (measurable_discrete_fun _)

/-- Cycle service times `(serviceTimeCycle u · i)` are identically distributed for all `i : ℕ`. -/
theorem identDistrib_serviceTimeCycle (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i j : ℕ) :
    IdentDistrib (fun ω ↦ (serviceTimeCycle u ω i : ℝ)) (fun ω ↦ (serviceTimeCycle u ω j : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hi := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hj := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u j
  have hcast : (fun ω : NetworkOmega N M V ↦ (serviceTimeCycle u ω i : ℝ)) =
      (fun x : FrameOutcome N M V ↦ ((generationAge x u + transmissionOffset x u : ℕ) : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω i)) := by
    ext ω; simp [serviceTimeCycle_def]
  have hcastj : (fun ω : NetworkOmega N M V ↦ (serviceTimeCycle u ω j : ℝ)) =
      (fun x : FrameOutcome N M V ↦ ((generationAge x u + transmissionOffset x u : ℕ) : ℝ)) ∘
        (fun ω ↦ ω (succFrame u ω j)) := by
    ext ω; simp [serviceTimeCycle_def]
  rw [hcast, hcastj]
  exact (hi.identDistrib hj).comp (measurable_discrete_fun _)

/-- Cycle transmission offset `rxOffset u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_rxOffset (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (rxOffset u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hcast : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω i : ℝ)) =
      fun ω ↦ (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ))
        (ω (succFrame u ω i)) := by
    ext ω; simp [rxOffset_def]
  rw [hcast]
  exact memLp_two_of_measurable_finite (P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
    (measurable_succFrame_eval u i) (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ))

/-- Cycle transmission offset `rxOffset u · i` is integrable under `networkMeasure`. -/
theorem integrable_rxOffset (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (rxOffset u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
  (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).integrable one_le_two

/-- Cycle generation age `genAgeCycle u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_genAgeCycle (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (genAgeCycle u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hcast : (fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω i : ℝ)) =
      fun ω ↦ (fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ))
        (ω (succFrame u ω i)) := by
    ext ω; simp [genAgeCycle_def]
  rw [hcast]
  exact memLp_two_of_measurable_finite (P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
    (measurable_succFrame_eval u i) (fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ))

/-- Cycle generation age `genAgeCycle u · i` is integrable under `networkMeasure`. -/
theorem integrable_genAgeCycle (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (genAgeCycle u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
  (memLp_two_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).integrable one_le_two

/-- Cycle service time `serviceTimeCycle u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_serviceTimeCycle (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (serviceTimeCycle u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hcast : (fun ω : NetworkOmega N M V ↦ (serviceTimeCycle u ω i : ℝ)) =
      fun ω ↦ (genAgeCycle u ω i : ℝ) + (rxOffset u ω i : ℝ) := by
    ext ω; simp [serviceTimeCycle_eq_add]
  rw [hcast]
  exact (memLp_two_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).add
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)

/-- Cycle service time `serviceTimeCycle u · i` is integrable under `networkMeasure`. -/
theorem integrable_serviceTimeCycle (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (serviceTimeCycle u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
  (memLp_two_serviceTimeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).integrable one_le_two

/-- Eq. (9) on `networkMeasure`: expected generation age of the `i`-th received packet equals
`1 / ρ - M (1 - ρ)^M / (1 - (1 - ρ)^M)`. -/
theorem expected_genAgeCycle (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (genAgeCycle u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) := by
  have hlaw := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hcomp :
      ∫ ω, (genAgeCycle u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
        ∫ x : FrameOutcome N M V, (generationAge x u : ℝ)
          ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| succEvent u]) := by
    have hfun : (fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω i : ℝ)) =
        (fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ∘
          (fun ω ↦ ω (succFrame u ω i)) := by
      ext ω; simp [genAgeCycle_def]
    rw [hfun, hlaw.integral_comp (measurable_discrete_fun _).aestronglyMeasurable]
  rw [hcomp, succEvent_eq_set]
  exact expected_generationAge_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u

/-- Expected transmission offset on `networkMeasure` equals
`(∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * α) / successProbFormula N M V ρ γ`. -/
theorem expected_rxOffset (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (rxOffset u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
        successProbFormula N M V ρ γ := by
  have hlaw := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hcomp :
      ∫ ω, (rxOffset u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
        ∫ x : FrameOutcome N M V, (transmissionOffset x u : ℝ)
          ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| succEvent u]) := by
    have hfun : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω i : ℝ)) =
        (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ∘
          (fun ω ↦ ω (succFrame u ω i)) := by
      ext ω; simp [rxOffset_def]
    rw [hfun, hlaw.integral_comp (measurable_discrete_fun _).aestronglyMeasurable]
  rw [hcomp, succEvent_eq_set]
  exact expected_transmissionOffset_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u

/-- Eq. (10) on `networkMeasure`: expected service time of the `i`-th received packet. -/
theorem expected_serviceTimeCycle (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (serviceTimeCycle u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ := by
  have hcast : (fun ω : NetworkOmega N M V ↦ (serviceTimeCycle u ω i : ℝ)) =
      fun ω ↦ (genAgeCycle u ω i : ℝ) + (rxOffset u ω i : ℝ) := by
    ext ω; simp [serviceTimeCycle_eq_add]
  rw [hcast, integral_add
    (integrable_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i),
    expected_genAgeCycle N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i,
    expected_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i]

/-! ### Cycle Independence Structure & Variance-Cancellation Identities (Eqs. (5)–(8)) -/

private lemma firstHitFrom_shiftAfter_zero' {E : Type*} (A : Set E)
    (T : (ℕ → E) → ℕ) (ω : ℕ → E) :
    firstHitFrom A (shiftAfter T ω) 0 = firstHitFrom A ω (T ω + 1) :=
  ProbabilityTheory.firstHitFrom_shiftAfter_zero A T ω

private lemma succFrame_succ_eq_shiftAfter {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V)
    (i : ℕ) :
    succFrame u ω (i + 1) =
      succFrame u ω i + 1 + firstHitFrom (succEvent u) (shiftAfter (succFrame u · i) ω) 0 := by
  rw [succFrame_def, succFrame_def, hitTime_succ_eq,
    firstHitFrom_shiftAfter_zero' (succEvent u) (succFrame u · i) ω]
  simp only [renewalGap_succ, succFrame_def]

private lemma shiftAfter_succFrame_succ {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V)
    (i : ℕ) :
    shiftAfter (succFrame u · i) ω (firstHitFrom (succEvent u) (shiftAfter (succFrame u · i) ω) 0) =
      ω (succFrame u ω (i + 1)) := by
  rw [succFrame_succ_eq_shiftAfter, shiftAfter_apply]

private lemma measurable_firstHit_eval {N M V : ℕ} (u : Fin N) :
    Measurable (fun ω' : NetworkOmega N M V ↦ ω' (firstHitFrom (succEvent u) ω' 0)) := by
  refine measurable_to_countable' fun x ↦ ?_
  have hpre : (fun ω' : NetworkOmega N M V ↦ ω' (firstHitFrom (succEvent u) ω' 0)) ⁻¹' {x} =
      ⋃ d : ℕ, ((fun ω' : NetworkOmega N M V ↦ firstHitFrom (succEvent u) ω' 0) ⁻¹' {d} ∩
        (fun ω' : NetworkOmega N M V ↦ ω' d) ⁻¹' {x}) := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨firstHitFrom (succEvent u) ω' 0, rfl, h⟩, fun ⟨_, hd, hx⟩ ↦ hd ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun d ↦
    ((measurable_firstHitFrom (succEvent u) 0) (MeasurableSet.singleton d)).inter
      ((measurable_pi_apply d) MeasurableSet.of_discrete)

private lemma measurable_postShift_pair {N M V : ℕ} (u : Fin N) :
    Measurable (fun ω' : NetworkOmega N M V ↦
      ((interFrameTime0 u ω' : ℝ),
        (transmissionOffset (ω' (firstHitFrom (succEvent u) ω' 0)) u : ℝ))) := by
  have h1 : Measurable (fun ω' : NetworkOmega N M V ↦ (interFrameTime0 u ω' : ℝ)) := by
    have heq : (fun ω' : NetworkOmega N M V ↦ (interFrameTime0 u ω' : ℝ)) =
        fun ω' ↦ (((firstHitFrom (succEvent u) ω' 0 + 1) * M : ℕ) : ℝ) := by
      ext ω'; simp [interFrameTime0_def]
    rw [heq]
    exact (measurable_discrete_fun (fun n : ℕ ↦ (n : ℝ))).comp
      (((measurable_firstHitFrom (succEvent u) 0).add_const 1).mul_const M)
  have h2 : Measurable (fun ω' : NetworkOmega N M V ↦
      (transmissionOffset (ω' (firstHitFrom (succEvent u) ω' 0)) u : ℝ)) :=
    (measurable_discrete_fun (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ))).comp
      (measurable_firstHit_eval u)
  exact h1.prodMk h2

/-- `(l_i, α_i)` and `(Y_{i+1}, α_{i+1})` are independent under `networkMeasure` by the strong
Markov property at stopping time `succFrame u · i`. -/
theorem indepFun_cycleFrame_postShift (N M V : ℕ) (_hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (_hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    IndepFun
      (fun ω ↦ ((genAgeCycle u ω i : ℝ), (rxOffset u ω i : ℝ)))
      (fun ω ↦ ((interFrameTime u ω i : ℝ), (rxOffset u ω (i + 1) : ℝ)))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hstop : IsAEStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) (succFrame u · i) := by
    have h := isAEStoppingTime_hitTime (μ := μ) (succEvent u) i
    simpa only [show (fun ω : NetworkOmega N M V ↦ succFrame u ω i) =
      fun ω ↦ hitTime (succEvent u) ω i from funext fun ω ↦ succFrame_def u ω i] using h
  have hind := indepFun_stopping_shiftAfter hstop
  let φ : ℕ × FrameOutcome N M V → ℝ × ℝ := fun p ↦
    ((generationAge p.2 u : ℝ), (transmissionOffset p.2 u : ℝ))
  let ψ : NetworkOmega N M V → ℝ × ℝ := fun ω' ↦
    ((interFrameTime0 u ω' : ℝ),
      (transmissionOffset (ω' (firstHitFrom (succEvent u) ω' 0)) u : ℝ))
  have hfst_eq : (fun ω : NetworkOmega N M V ↦ φ (succFrame u ω i, ω (succFrame u ω i))) =
      fun ω ↦ ((genAgeCycle u ω i : ℝ), (rxOffset u ω i : ℝ)) := by
    ext ω <;> simp [φ, genAgeCycle_def, rxOffset_def]
  have hsnd_eq : (fun ω : NetworkOmega N M V ↦ ψ (shiftAfter (succFrame u · i) ω)) =
      fun ω ↦ ((interFrameTime u ω i : ℝ), (rxOffset u ω (i + 1) : ℝ)) := by
    ext ω
    · simp [ψ, interFrameTime_def]
    · simp only [ψ, rxOffset_def, shiftAfter_succFrame_succ]
  rw [networkMeasure_def, ← hfst_eq, ← hsnd_eq]
  exact hind.comp (measurable_discrete_fun φ) (measurable_postShift_pair u)

/-- `genAgeCycle u · i` and `rxOffset u · i` are independent under `networkMeasure`. -/
theorem indepFun_genAgeCycle_rxOffset (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    IndepFun (fun ω ↦ (genAgeCycle u ω i : ℝ)) (fun ω ↦ (rxOffset u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hind := indepFun_generationAge_transmissionOffset_cond_succeeds
    N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u
  rw [← succEvent_eq_set] at hind
  have hlaw := hasLaw_succFrame_eval N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have hms : MeasurableSet ((fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ⁻¹' s) :=
    (measurable_discrete_fun _) hs
  have hmt : MeasurableSet ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t) :=
    (measurable_discrete_fun _) ht
  have hpre1 :
      ((fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω i : ℝ)) ⁻¹' s) ∩
        ((fun ω ↦ (rxOffset u ω i : ℝ)) ⁻¹' t) =
      (fun ω ↦ ω (succFrame u ω i)) ⁻¹'
        (((fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ⁻¹' s) ∩
          ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t)) := by
    ext ω; simp [genAgeCycle_def, rxOffset_def]
  have hpre2 : (fun ω : NetworkOmega N M V ↦ (genAgeCycle u ω i : ℝ)) ⁻¹' s =
      (fun ω ↦ ω (succFrame u ω i)) ⁻¹'
        ((fun x : FrameOutcome N M V ↦ (generationAge x u : ℝ)) ⁻¹' s) := by
    ext ω; simp [genAgeCycle_def]
  have hpre3 : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω i : ℝ)) ⁻¹' t =
      (fun ω ↦ ω (succFrame u ω i)) ⁻¹'
        ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t) := by
    ext ω; simp [rxOffset_def]
  rw [hpre1, hpre2, hpre3]
  have heval := measurable_succFrame_eval (M := M) (V := V) u i
  rw [← Measure.map_apply heval (hms.inter hmt), ← Measure.map_apply heval hms,
    ← Measure.map_apply heval hmt, hlaw.map_eq]
  exact hind s t hs ht

/-- `interFrameTime u · i` and `rxOffset u · (i + 1)` are independent under `networkMeasure`. -/
theorem indepFun_interFrameTime_rxOffset_succ (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    IndepFun (fun ω ↦ (interFrameTime u ω i : ℝ)) (fun ω ↦ (rxOffset u ω (i + 1) : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hA := prob_succEvent_pos' N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hblock := hasLaw_renewalBlock (μ := μ) hA (i + 1)
  have : IsProbabilityMeasure (μ[| succEvent u]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : μ.real (succEvent u) = 0 := by simp [measureReal_def, h0]
      linarith
  let p : unitInterval := ⟨μ.real (succEvent u), measureReal_nonneg, measureReal_le_one⟩
  have hprod : IndepFun (fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ)))
      (fun q : ℕ × FrameOutcome N M V ↦ (transmissionOffset q.2 u : ℝ))
      ((ProbabilityTheory.geometricMeasure p).prod (μ[| succEvent u])) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hms : MeasurableSet ((fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) :=
      (measurable_discrete_fun _) hs
    have hmt : MeasurableSet ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t) :=
      (measurable_discrete_fun _) ht
    have hinter :
        ((fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) ∩
          ((fun q ↦ (transmissionOffset q.2 u : ℝ)) ⁻¹' t) =
        ((fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) ×ˢ
          ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t) := rfl
    have hfst : (fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s =
        ((fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) ×ˢ Set.univ := by
      ext q; simp
    have hsnd : (fun q : ℕ × FrameOutcome N M V ↦ (transmissionOffset q.2 u : ℝ)) ⁻¹' t =
        Set.univ ×ˢ ((fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ)) ⁻¹' t) := by
      ext q; simp
    rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hprod ⊢
  intro s t hs ht
  have hY : (fun ω : NetworkOmega N M V ↦ (interFrameTime u ω i : ℝ)) =
      (fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ∘
        (fun ω ↦ renewalBlock (succEvent u) ω (i + 1)) := by
    ext ω
    rw [interFrameTime_eq_renewalGap]
    simp [renewalBlock_def]
  have hα : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω (i + 1) : ℝ)) =
      (fun q : ℕ × FrameOutcome N M V ↦ (transmissionOffset q.2 u : ℝ)) ∘
        (fun ω ↦ renewalBlock (succEvent u) ω (i + 1)) := by
    ext ω; simp [rxOffset_def, renewalBlock_def, succFrame_def]
  have hms : MeasurableSet ((fun q : ℕ × FrameOutcome N M V ↦
      (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) :=
    ((measurable_discrete_fun (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) * (M : ℝ)))).comp
      measurable_fst) hs
  have hmt : MeasurableSet ((fun q : ℕ × FrameOutcome N M V ↦
      (transmissionOffset q.2 u : ℝ)) ⁻¹' t) :=
    ((measurable_discrete_fun (fun x : FrameOutcome N M V ↦ (transmissionOffset x u : ℝ))).comp
      measurable_snd) ht
  have hinter :
      ((fun ω : NetworkOmega N M V ↦ (interFrameTime u ω i : ℝ)) ⁻¹' s) ∩
        ((fun ω ↦ (rxOffset u ω (i + 1) : ℝ)) ⁻¹' t) =
      (fun ω ↦ renewalBlock (succEvent u) ω (i + 1)) ⁻¹'
        (((fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) ∩
          ((fun q ↦ (transmissionOffset q.2 u : ℝ)) ⁻¹' t)) := by
    rw [hY, hα]; rfl
  have hpre1 : (fun ω : NetworkOmega N M V ↦ (interFrameTime u ω i : ℝ)) ⁻¹' s =
      (fun ω ↦ renewalBlock (succEvent u) ω (i + 1)) ⁻¹'
        ((fun q : ℕ × FrameOutcome N M V ↦ (((q.1 + 1 : ℕ) : ℝ) * (M : ℝ))) ⁻¹' s) := by
    rw [hY]; rfl
  have hpre2 : (fun ω : NetworkOmega N M V ↦ (rxOffset u ω (i + 1) : ℝ)) ⁻¹' t =
      (fun ω ↦ renewalBlock (succEvent u) ω (i + 1)) ⁻¹'
        ((fun q : ℕ × FrameOutcome N M V ↦ (transmissionOffset q.2 u : ℝ)) ⁻¹' t) := by
    rw [hα]; rfl
  rw [hinter, hpre1, hpre2]
  have hbmeas := measurable_renewalBlock (succEvent (M := M) (V := V) u) (i + 1)
  rw [networkMeasure_def, ← Measure.map_apply hbmeas (hms.inter hmt),
    ← Measure.map_apply hbmeas hms, ← Measure.map_apply hbmeas hmt, hblock.map_eq, cycleMeasure_def]
  exact hprod s t hs ht

/-- Eq. (5) on `networkMeasure`: `E[X_{i+1}^2] = E[Y_{i+1}^2] + 2 Var(α_i)`. -/
theorem expected_interDeparture_sq (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (interDeparture u ω i : ℝ) ^ 2
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (∫ ω, (interFrameTime u ω i : ℝ) ^ 2
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
        2 * ProbabilityTheory.variance (fun ω ↦ (rxOffset u ω i : ℝ))
          (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae : (fun ω : NetworkOmega N M V ↦ (interDeparture u ω i : ℝ) ^ 2) =ᵐ[P]
      fun ω ↦ (decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
        (rxOffset u ω (i + 1) : ℝ)) ^ 2 := by
    filter_upwards [hae_io] with ω hω
    rw [interDeparture_eq_decomposed u hM hω i]
  have hind_pair := indepFun_cycleFrame_postShift N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have h_ind_Yαi : IndepFun (fun ω ↦ (interFrameTime u ω i : ℝ)) (fun ω ↦ (rxOffset u ω i : ℝ)) P :=
    (hind_pair.comp measurable_snd measurable_fst).symm
  have h_ind_Yαs : IndepFun (fun ω ↦ (interFrameTime u ω i : ℝ))
      (fun ω ↦ (rxOffset u ω (i + 1) : ℝ)) P :=
    indepFun_interFrameTime_rxOffset_succ N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have h_ind_αiαs : IndepFun (fun ω ↦ (rxOffset u ω i : ℝ))
      (fun ω ↦ (rxOffset u ω (i + 1) : ℝ)) P :=
    hind_pair.comp measurable_snd measurable_snd
  have hid := identDistrib_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u (i + 1) i
  have hα_mean : (∫ ω, (rxOffset u ω (i + 1) : ℝ) ∂P) = ∫ ω, (rxOffset u ω i : ℝ) ∂P :=
    hid.integral_eq
  have hα_sq : (∫ ω, (rxOffset u ω (i + 1) : ℝ) ^ 2 ∂P) =
      ∫ ω, (rxOffset u ω i : ℝ) ^ 2 ∂P :=
    (hid.comp (measurable_id.pow_const 2)).integral_eq
  rw [integral_congr_ae hae]
  exact integral_decomposedInterDeparture_sq_eq_variance P (M : ℝ)
    (fun ω ↦ (interFrameTime u ω i : ℝ)) (fun ω ↦ (rxOffset u ω i : ℝ))
    (fun ω ↦ (rxOffset u ω (i + 1) : ℝ))
    (memLp_two_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u (i + 1))
    h_ind_Yαi h_ind_Yαs h_ind_αiαs hα_mean hα_sq

/-- Eq. (6) on `networkMeasure`: `E[S_i * X_{i+1}] = E[S_i] * E[Y_{i+1}] - Var(α_i)`. -/
theorem expected_serviceTime_mul_interDeparture (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (serviceTimeCycle u ω i : ℝ) * (interDeparture u ω i : ℝ)
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (∫ ω, (serviceTimeCycle u ω i : ℝ)
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) *
      (∫ ω, (interDeparture u ω i : ℝ)
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) -
      ProbabilityTheory.variance (fun ω ↦ (rxOffset u ω i : ℝ))
        (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae_mul : (fun ω : NetworkOmega N M V ↦
        (serviceTimeCycle u ω i : ℝ) * (interDeparture u ω i : ℝ)) =ᵐ[P]
      fun ω ↦ decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ) *
        decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
          (rxOffset u ω (i + 1) : ℝ) := by
    filter_upwards [hae_io] with ω hω
    rw [interDeparture_eq_decomposed u hM hω i]
    have hS : (serviceTimeCycle u ω i : ℝ) =
        decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ) := by
      rw [serviceTimeCycle_eq_add, decomposedServiceTime_def]; push_cast; rfl
    rw [hS]
  have hae_X : (fun ω : NetworkOmega N M V ↦ (interDeparture u ω i : ℝ)) =ᵐ[P]
      fun ω ↦ decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
        (rxOffset u ω (i + 1) : ℝ) := by
    filter_upwards [hae_io] with ω hω
    exact interDeparture_eq_decomposed u hM hω i
  have hid := identDistrib_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u (i + 1) i
  have hα_mean : (∫ ω, (rxOffset u ω (i + 1) : ℝ) ∂P) = ∫ ω, (rxOffset u ω i : ℝ) ∂P :=
    hid.integral_eq
  have hEX_eq_EY : (∫ ω, (interDeparture u ω i : ℝ) ∂P) =
      ∫ ω, (interFrameTime u ω i : ℝ) ∂P := by
    rw [integral_congr_ae hae_X]
    exact integral_decomposedInterDeparture_eq P (M : ℝ) (fun ω ↦ (interFrameTime u ω i : ℝ))
      (fun ω ↦ (rxOffset u ω i : ℝ)) (fun ω ↦ (rxOffset u ω (i + 1) : ℝ))
      (integrable_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
      (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
      (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u (i + 1)) hα_mean
  have hS_eq : (fun ω : NetworkOmega N M V ↦ (serviceTimeCycle u ω i : ℝ)) =
      fun ω ↦ decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ) := by
    ext ω; rw [serviceTimeCycle_eq_add, decomposedServiceTime_def]; push_cast; rfl
  have hind_pair := indepFun_cycleFrame_postShift N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  rw [integral_congr_ae hae_mul, hEX_eq_EY, hS_eq]
  exact integral_decomposedServiceTime_mul_interDeparture_eq_variance P (M : ℝ)
    (fun ω ↦ (genAgeCycle u ω i : ℝ)) (fun ω ↦ (interFrameTime u ω i : ℝ))
    (fun ω ↦ (rxOffset u ω i : ℝ)) (fun ω ↦ (rxOffset u ω (i + 1) : ℝ))
    (integrable_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (integrable_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u (i + 1))
    (hind_pair.comp measurable_fst measurable_fst)
    (hind_pair.comp measurable_snd measurable_fst)
    (indepFun_genAgeCycle_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (hind_pair.comp measurable_fst measurable_snd)
    (hind_pair.comp measurable_snd measurable_snd)
    hα_mean

/-- Eqs. (7)–(8) & Eq. (18) on `networkMeasure`:
`E[Q_{i+1}] / E[X_{i+1}]` equals the closed-form Average AoI expression. -/
theorem expected_cyclePolygonArea_div_eq (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    (∫ ω, polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) /
      (∫ ω, (interDeparture u ω i : ℝ)
        ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) =
      (M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) -
        (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        1 / ρ - ((M : ℝ) + 1) / 2 +
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae_Q : (fun ω : NetworkOmega N M V ↦
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) =ᵐ[P]
      fun ω ↦ polygonArea (decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ))
        (decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
          (rxOffset u ω (i + 1) : ℝ)) := by
    filter_upwards [hae_io] with ω hω
    rw [interDeparture_eq_decomposed u hM hω i]
    have hS : (serviceTimeCycle u ω i : ℝ) =
        decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ) := by
      rw [serviceTimeCycle_eq_add, decomposedServiceTime_def]; push_cast; rfl
    rw [hS]
  have hae_X : (fun ω : NetworkOmega N M V ↦ (interDeparture u ω i : ℝ)) =ᵐ[P]
      fun ω ↦ decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
        (rxOffset u ω (i + 1) : ℝ) := by
    filter_upwards [hae_io] with ω hω
    exact interDeparture_eq_decomposed u hM hω i
  have hid := identDistrib_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u (i + 1) i
  have hα_mean : (∫ ω, (rxOffset u ω (i + 1) : ℝ) ∂P) = ∫ ω, (rxOffset u ω i : ℝ) ∂P :=
    hid.integral_eq
  have hα_sq : (∫ ω, (rxOffset u ω (i + 1) : ℝ) ^ 2 ∂P) =
      ∫ ω, (rxOffset u ω i : ℝ) ^ 2 ∂P :=
    (hid.comp (measurable_id.pow_const 2)).integral_eq
  have hEY_val := expected_interFrameTime_simplified N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hEY2_val := expected_interFrameTime_sq_simplified N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hES_val := expected_serviceTimeCycle N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hp_pos : 0 < 1 - (1 - ρ) ^ M := by
    rw [← packetAvailProb_def]; exact packetAvailProb_pos (by omega) hρ0 hρ1
  have hEY_ne : (∫ ω, (interFrameTime u ω i : ℝ) ∂P) ≠ 0 := by
    rw [hEY_val]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    positivity
  have hind_pair := indepFun_cycleFrame_postShift N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  rw [integral_congr_ae hae_Q, integral_congr_ae hae_X]
  rw [integral_polygonArea_decomposed_div_eq_of_indepFun P (M : ℝ)
    (fun ω ↦ (genAgeCycle u ω i : ℝ)) (fun ω ↦ (interFrameTime u ω i : ℝ))
    (fun ω ↦ (rxOffset u ω i : ℝ)) (fun ω ↦ (rxOffset u ω (i + 1) : ℝ))
    (integrable_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (memLp_two_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i)
    (memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u (i + 1))
    (hind_pair.comp measurable_snd measurable_fst).symm
    (indepFun_interFrameTime_rxOffset_succ N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (hind_pair.comp measurable_snd measurable_snd)
    (hind_pair.comp measurable_fst measurable_fst)
    (indepFun_genAgeCycle_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
    (hind_pair.comp measurable_fst measurable_snd)
    hα_mean hα_sq hEY_ne]
  have hS_eq : (fun ω : NetworkOmega N M V ↦
        decomposedServiceTime (genAgeCycle u ω i : ℝ) (rxOffset u ω i : ℝ)) =
      fun ω ↦ (serviceTimeCycle u ω i : ℝ) := by
    ext ω; rw [serviceTimeCycle_eq_add, decomposedServiceTime_def]; push_cast; rfl
  rw [aaoiFromFrameMoments_def, hEY_val, hEY2_val, hS_eq, hES_val]
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := hp_pos.ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hps_ne : successProbFormula N M V ρ γ ≠ 0 := hps.ne'
  field_simp
  ring

/-! ### Almost-Sure Time-Average AoI Ergodic Limit (Eqs. (3) and (18)) -/

private lemma integrable_interDeparture_zero (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    Integrable (fun ω ↦ (interDeparture u ω 0 : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae : (fun ω : NetworkOmega N M V ↦ (interDeparture u ω 0 : ℝ)) =ᵐ[P]
      fun ω ↦ decomposedInterDeparture (M : ℝ) (rxOffset u ω 0 : ℝ) (interFrameTime u ω 0 : ℝ)
        (rxOffset u ω 1 : ℝ) := by
    filter_upwards [hae_io] with ω hω
    exact interDeparture_eq_decomposed u hM hω 0
  have hint : Integrable (fun ω : NetworkOmega N M V ↦
      decomposedInterDeparture (M : ℝ) (rxOffset u ω 0 : ℝ) (interFrameTime u ω 0 : ℝ)
        (rxOffset u ω 1 : ℝ)) P := by
    simp_rw [decomposedInterDeparture_eq]
    exact ((integrable_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 0).sub
      (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 0)).add
      (integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 1)
  exact hint.congr hae.symm

private lemma integrable_polygonArea_zero (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    Integrable (fun ω ↦ polygonArea (serviceTimeCycle u ω 0 : ℝ) (interDeparture u ω 0 : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae : (fun ω : NetworkOmega N M V ↦
        polygonArea (serviceTimeCycle u ω 0 : ℝ) (interDeparture u ω 0 : ℝ)) =ᵐ[P]
      fun ω ↦ ((((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) +
          (rxOffset u ω 1 : ℝ)) ^ 2 -
        ((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) + (rxOffset u ω 1 : ℝ))) / 2 +
        ((genAgeCycle u ω 0 : ℝ) + (rxOffset u ω 0 : ℝ)) *
          ((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) + (rxOffset u ω 1 : ℝ))) := by
    filter_upwards [hae_io] with ω hω
    rw [polygonArea_def, interDeparture_eq_decomposed u hM hω 0, decomposedInterDeparture_eq,
      serviceTimeCycle_eq_add]
    push_cast; rfl
  have hY2 := memLp_two_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 0
  have hα02 := memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 0
  have hα12 := memLp_two_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 1
  have hl2 := memLp_two_genAgeCycle N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 0
  have hX2 : MemLp (fun ω ↦ (interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) +
      (rxOffset u ω 1 : ℝ)) 2 P := (hY2.sub hα02).add hα12
  have hS2 : MemLp (fun ω ↦ (genAgeCycle u ω 0 : ℝ) + (rxOffset u ω 0 : ℝ)) 2 P :=
    hl2.add hα02
  have hXsq : Integrable (fun ω ↦ ((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) +
      (rxOffset u ω 1 : ℝ)) ^ 2) P :=
    (memLp_two_iff_integrable_sq hX2.aestronglyMeasurable).mp hX2
  have hint : Integrable (fun ω ↦ ((((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) +
      (rxOffset u ω 1 : ℝ)) ^ 2 -
      ((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) + (rxOffset u ω 1 : ℝ))) / 2 +
      ((genAgeCycle u ω 0 : ℝ) + (rxOffset u ω 0 : ℝ)) *
        ((interFrameTime u ω 0 : ℝ) - (rxOffset u ω 0 : ℝ) + (rxOffset u ω 1 : ℝ)))) P :=
    ((hXsq.sub (hX2.integrable one_le_two)).div_const 2).add (hS2.integrable_mul hX2)
  exact hint.congr hae.symm

/-- 1-dependent block representation of `interDeparture u ω i` for `M ≥ 2`. -/
private def gInterDep {N V : ℕ} (M : ℕ) (u : Fin N)
    (b₀ b₁ : ℕ × FrameOutcome N M V) : ℝ :=
  (((b₁.1 + 1 : ℕ) : ℝ) * (M : ℝ)) -
    (transmissionOffset b₀.2 u : ℝ) + (transmissionOffset b₁.2 u : ℝ)

private lemma gInterDep_eq {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    gInterDep M u (renewalBlock (succEvent u) ω i) (renewalBlock (succEvent u) ω (i + 1)) =
      (interDeparture u ω i : ℝ) := by
  rw [interDeparture_eq_decomposed u hM hω i, decomposedInterDeparture_eq]
  simp only [gInterDep, renewalBlock_def, rxOffset_def, succFrame_def, interFrameTime_eq_renewalGap]
  push_cast; rfl

/-- 1-dependent block representation of `polygonArea (serviceTimeCycle u ω i)
(interDeparture u ω i)`. -/
private noncomputable def gPolyArea {N V : ℕ} (M : ℕ) (u : Fin N)
    (b₀ b₁ : ℕ × FrameOutcome N M V) : ℝ :=
  polygonArea ((generationAge b₀.2 u + transmissionOffset b₀.2 u : ℕ) : ℝ)
    (gInterDep M u b₀ b₁)

private lemma gPolyArea_eq {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    gPolyArea M u (renewalBlock (succEvent u) ω i) (renewalBlock (succEvent u) ω (i + 1)) =
      polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ) := by
  rw [gPolyArea, gInterDep_eq u hM hω i]
  simp only [serviceTimeCycle_def, renewalBlock_def, succFrame_def]

/-- Number of reception slots `rxSlot u ω i < T` (which equals `n + 1` whenever
`rxSlot u ω n < T ≤ rxSlot u ω (n + 1)`). -/
private noncomputable def rxCountBefore {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V)
    (T : ℕ) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin T ↦ rxSlot u ω i.1 < T)

private lemma card_fin_filter_lt (T k : ℕ) (hk : k ≤ T) :
    (Finset.univ.filter fun i : Fin T ↦ i.1 < k).card = k := by
  have h1 : (Finset.univ.filter fun i : Fin T ↦ i.1 < k).card = (Finset.range k).card :=
    Finset.card_bij (fun (j : Fin T) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  exact h1.trans (Finset.card_range k)

private lemma rxCountBefore_spec {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) {T : ℕ} (hT : rxSlot u ω 0 < T) :
    1 ≤ rxCountBefore u ω T ∧
      rxSlot u ω (rxCountBefore u ω T - 1) < T ∧
      T ≤ rxSlot u ω (rxCountBefore u ω T) := by
  have hmono := rxSlot_strictMono u hM hω
  have hpos : ∀ m : ℕ, m ≤ rxSlot u ω m := hmono.id_le
  let S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ rxSlot u ω i.1 < T
  have h0T : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hT
  have h0_mem : (⟨0, h0T⟩ : Fin T) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, h0_mem⟩
  have hcard_le : S.card ≤ T := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hlt_card : ∀ {i : Fin T}, i ∈ S → ∀ {j : Fin T}, j.1 < i.1 → j ∈ S :=
    fun {i} hi {j} hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (hmono (show j.1 < i.1 from hj)) (Finset.mem_filter.mp hi).2⟩
  have hS_eq : S = Finset.univ.filter fun i : Fin T ↦ i.1 < S.card := by
    have hsub : Finset.univ.filter (fun i : Fin T ↦ i.1 < S.card) ⊆ S := by
      intro i hi
      by_contra hnot
      have hall : ∀ j ∈ S, j.1 < i.1 := fun j hj ↦ by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · exact hnot (Fin.ext heq ▸ hj)
        · exact hnot (hlt_card hj hlt)
      have hSsub : S ⊆ Finset.univ.filter fun j : Fin T ↦ j.1 < i.1 := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩
      have hc := Finset.card_le_card hSsub
      rw [card_fin_filter_lt T i.1 i.2.le] at hc
      have hi_lt := (Finset.mem_filter.mp hi).2
      omega
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_fin_filter_lt T S.card hcard_le]
  change 1 ≤ S.card ∧ rxSlot u ω (S.card - 1) < T ∧ T ≤ rxSlot u ω S.card
  refine ⟨hcard_pos, ?_, ?_⟩
  · have hltT : S.card - 1 < T := Nat.lt_of_lt_of_le (Nat.sub_lt hcard_pos zero_lt_one) hcard_le
    have hm : (⟨S.card - 1, hltT⟩ : Fin T) ∈ Finset.univ.filter fun i : Fin T ↦ i.1 < S.card :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_lt hcard_pos zero_lt_one⟩
    rw [← hS_eq] at hm
    exact (Finset.mem_filter.mp hm).2
  · by_contra hlt
    have hlt' : rxSlot u ω S.card < T := not_le.mp hlt
    have hSc_lt : S.card < T := lt_of_le_of_lt (hpos S.card) hlt'
    have hmem : (⟨S.card, hSc_lt⟩ : Fin T) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
    have hmem' : (⟨S.card, hSc_lt⟩ : Fin T) ∈ Finset.univ.filter fun i : Fin T ↦ i.1 < S.card :=
      hS_eq ▸ hmem
    exact lt_irrefl S.card (Finset.mem_filter.mp hmem').2

private lemma rxCountBefore_tendsto {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) :
    Tendsto (fun T : ℕ ↦ rxCountBefore u ω T) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨rxSlot u ω b + 1, fun T hT ↦ ?_⟩
  have hT0 : rxSlot u ω 0 < T := by
    have := (rxSlot_strictMono u hM hω).monotone (Nat.zero_le b)
    omega
  obtain ⟨_, _, hle⟩ := rxCountBefore_spec u hM hω hT0
  by_contra hlt
  have hlt' : rxCountBefore u ω T < b := not_le.mp hlt
  have hslot_lt := (rxSlot_strictMono u hM hω) hlt'
  omega

/-- Main almost-sure time-average AoI ergodic limit theorem (Eqs. (3) and (18)):
for every non-degenerate FSA-RD system (`1 ≤ N`, `2 ≤ M`, `1 ≤ V`, `0 < ρ ≤ 1`, `0 < γ ≤ 1`,
and `2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1`), any user's slot-level AoI Cesàro mean converges almost surely
to Eq. (18). -/
theorem tendsto_slotAoI_cesaro_ae (N M V : ℕ)
    (hN : 1 ≤ N) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hnd : 2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1) (u : Fin N) (δ₀ : ℕ) :
    ∀ᵐ ω ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1),
      Filter.Tendsto
        (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (slotAoI u ω δ₀ t : ℝ)) / (T : ℝ))
        Filter.atTop
        (nhds
          ((M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) -
            (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
            1 / ρ - ((M : ℝ) + 1) / 2 +
            (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
              successProbFormula N M V ρ γ)) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hps : 0 < successProbFormula N M V ρ γ :=
    successProbFormula_pos N M V hN hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hnd
  have hA := prob_succEvent_pos' N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  have hintX := integrable_interDeparture_zero N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u
  have hintQ := integrable_polygonArea_zero N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u
  have hae_io := ae_infinitelyOften_succEvent N M V hM hV hρ0 hρ1 hγ0 hγ1 hps u
  rw [networkMeasure_def] at hintX hintQ hae_io
  have hgX_int : Integrable (fun ω ↦ gInterDep M u (renewalBlock (succEvent u) ω 0)
      (renewalBlock (succEvent u) ω 1)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    refine hintX.congr ?_
    filter_upwards [hae_io] with ω hω
    exact (gInterDep_eq u hM hω 0).symm
  have hgQ_int : Integrable (fun ω ↦ gPolyArea M u (renewalBlock (succEvent u) ω 0)
      (renewalBlock (succEvent u) ω 1)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    refine hintQ.congr ?_
    filter_upwards [hae_io] with ω hω
    exact (gPolyArea_eq u hM hω 0).symm
  have hsllnX := strong_law_one_dependent_ae (μ := μ) hA (gInterDep M u) hgX_int
  have hsllnQ := strong_law_one_dependent_ae (μ := μ) hA (gPolyArea M u) hgQ_int
  have hEX_eq : (∫ ω', gInterDep M u (renewalBlock (succEvent u) ω' 0)
      (renewalBlock (succEvent u) ω' 1) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) =
      ∫ ω', (interDeparture u ω' 0 : ℝ) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_io] with ω hω
    exact gInterDep_eq u hM hω 0
  have hEQ_eq : (∫ ω', gPolyArea M u (renewalBlock (succEvent u) ω' 0)
      (renewalBlock (succEvent u) ω' 1) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) =
      ∫ ω', polygonArea (serviceTimeCycle u ω' 0 : ℝ) (interDeparture u ω' 0 : ℝ)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_io] with ω hω
    exact gPolyArea_eq u hM hω 0
  have hEX_pos : 0 < ∫ ω', (interDeparture u ω' 0 : ℝ)
      ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    have hae_X : (fun ω : NetworkOmega N M V ↦ (interDeparture u ω 0 : ℝ)) =ᵐ[
        Measure.infinitePi (fun _ : ℕ ↦ μ)]
        fun ω ↦ decomposedInterDeparture (M : ℝ) (rxOffset u ω 0 : ℝ) (interFrameTime u ω 0 : ℝ)
          (rxOffset u ω 1 : ℝ) := by
      filter_upwards [hae_io] with ω hω
      exact interDeparture_eq_decomposed u hM hω 0
    have hid := identDistrib_rxOffset N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 1 0
    have hint_Y := integrable_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 0
    have hint_a0 := integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 0
    have hint_a1 := integrable_rxOffset N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u 1
    have hEY_eq := expected_interFrameTime_simplified N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 0
    rw [networkMeasure_def] at hid hint_Y hint_a0 hint_a1 hEY_eq
    rw [integral_congr_ae hae_X, integral_decomposedInterDeparture_eq
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (M : ℝ)
      (fun ω ↦ (interFrameTime u ω 0 : ℝ)) (fun ω ↦ (rxOffset u ω 0 : ℝ))
      (fun ω ↦ (rxOffset u ω 1 : ℝ)) hint_Y hint_a0 hint_a1 hid.integral_eq, hEY_eq]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hp_pos : 0 < 1 - (1 - ρ) ^ M := by
      rw [← packetAvailProb_def]; exact packetAvailProb_pos (by omega) hρ0 hρ1
    positivity
  have hratio_eq := expected_cyclePolygonArea_div_eq N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u 0
  rw [networkMeasure_def] at hratio_eq ⊢
  filter_upwards [hae_io, hsllnX, hsllnQ] with ω hω hX hQ
  change Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n,
      gInterDep M u (renewalBlock (succEvent u) ω i)
        (renewalBlock (succEvent u) ω (i + 1))) / (n : ℝ)) atTop
    (nhds (∫ ω', gInterDep M u (renewalBlock (succEvent u) ω' 0)
      (renewalBlock (succEvent u) ω' 1) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)))) at hX
  change Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n,
      gPolyArea M u (renewalBlock (succEvent u) ω i)
        (renewalBlock (succEvent u) ω (i + 1))) / (n : ℝ)) atTop
    (nhds (∫ ω', gPolyArea M u (renewalBlock (succEvent u) ω' 0)
      (renewalBlock (succEvent u) ω' 1) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)))) at hQ
  rw [hEX_eq] at hX
  rw [hEQ_eq] at hQ
  set EX := ∫ ω', (interDeparture u ω' 0 : ℝ) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))
  set EQ := ∫ ω', polygonArea (serviceTimeCycle u ω' 0 : ℝ) (interDeparture u ω' 0 : ℝ)
    ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))
  rw [← hratio_eq]
  have hX_id : Tendsto (fun n : ℕ ↦ (rxSlot u ω n : ℝ) / (n : ℝ)) atTop (nhds EX) := by
    have hsum : ∀ n : ℕ, (rxSlot u ω n : ℝ) = (rxSlot u ω 0 : ℝ) +
        ∑ i ∈ Finset.range n, gInterDep M u (renewalBlock (succEvent u) ω i)
          (renewalBlock (succEvent u) ω (i + 1)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hle : rxSlot u ω n ≤ rxSlot u ω (n + 1) :=
          (rxSlot_strictMono u hM hω).le_iff_le.mpr (by omega)
        rw [Finset.sum_range_succ, gInterDep_eq u hM hω n, interDeparture_def, Nat.cast_sub hle]
        linarith
    have h0 : Tendsto (fun n : ℕ ↦ (rxSlot u ω 0 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd := h0.add hX
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [hsum n, add_div]
  have hQ_sum : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) / (n : ℝ))
      atTop (nhds EQ) := by
    refine hQ.congr fun n ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ gPolyArea_eq u hM hω i
  let c : ℕ → ℕ := fun T ↦ rxCountBefore u ω T
  have hc_tend : Tendsto c atTop atTop := rxCountBefore_tendsto u hM hω
  have hc_pred_ratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn]; push_cast; field_simp
  have hc_ratio : Tendsto (fun T : ℕ ↦ (c T : ℝ) / (T : ℝ)) atTop (nhds (1 / EX)) := by
    have h1 : Tendsto (fun T : ℕ ↦ (rxSlot u ω (c T - 1) : ℝ) / ((c T - 1 : ℕ) : ℝ))
        atTop (nhds EX) :=
      hX_id.comp (tendsto_atTop_atTop.mpr fun b ↦
        let ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hc_tend (b + 1)
        ⟨T₀, fun T hT ↦ Nat.le_sub_of_add_le (hT₀ T hT)⟩)
    have h2 : Tendsto (fun T : ℕ ↦ (rxSlot u ω (c T) : ℝ) / (c T : ℝ)) atTop (nhds EX) :=
      hX_id.comp hc_tend
    have h1' : Tendsto (fun T : ℕ ↦ (rxSlot u ω (c T - 1) : ℝ) / (c T : ℝ)) atTop (nhds EX) := by
      have hmul := h1.mul (hc_pred_ratio.comp hc_tend)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hc_tend.eventually_ge_atTop 2] with T hT
      have hne1 : ((c T - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ c T - 1 := by omega
        positivity
      dsimp only [Function.comp_apply]
      field_simp
    have h_inv_hi : Tendsto (fun T : ℕ ↦ (c T : ℝ) / (rxSlot u ω (c T - 1) : ℝ))
        atTop (nhds (1 / EX)) := by
      have hinv := h1'.inv₀ hEX_pos.ne'
      rw [← one_div] at hinv
      exact hinv.congr fun T ↦ inv_div (rxSlot u ω (c T - 1) : ℝ) (c T : ℝ)
    have h_inv_lo : Tendsto (fun T : ℕ ↦ (c T : ℝ) / (rxSlot u ω (c T) : ℝ))
        atTop (nhds (1 / EX)) := by
      have hinv := h2.inv₀ hEX_pos.ne'
      rw [← one_div] at hinv
      exact hinv.congr fun T ↦ inv_div (rxSlot u ω (c T) : ℝ) (c T : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv_lo h_inv_hi ?_ ?_
    · filter_upwards [eventually_gt_atTop (rxSlot u ω 0)] with T hT
      obtain ⟨_, _, hle⟩ := rxCountBefore_spec u hM hω hT
      have hleR : (T : ℝ) ≤ (rxSlot u ω (c T) : ℝ) := by exact_mod_cast hle
      have hTpos : (0 : ℝ) < (T : ℝ) := by
        have : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hT; positivity
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTpos hleR
    · filter_upwards [eventually_gt_atTop (rxSlot u ω 1)] with T hT
      have hT0 : rxSlot u ω 0 < T := lt_trans ((rxSlot_strictMono u hM hω) zero_lt_one) hT
      obtain ⟨_, hlt, _⟩ := rxCountBefore_spec u hM hω hT0
      have hc2 : 2 ≤ c T := by
        by_contra hlt2
        have hlt1 : rxSlot u ω 1 < T := hT
        have hspec := rxCountBefore_spec u hM hω hT0
        have hc1 : 1 ≤ c T := hspec.1
        have hle1 : T ≤ rxSlot u ω (c T) := hspec.2.2
        have hc_eq : c T = 1 := by omega
        have hle1' : T ≤ rxSlot u ω 1 := hc_eq ▸ hle1
        omega
      have hr_pos : (0 : ℝ) < (rxSlot u ω (c T - 1) : ℝ) := by
        have hpos1 : 0 < rxSlot u ω (c T - 1) :=
          lt_of_le_of_lt (Nat.zero_le _)
            ((rxSlot_strictMono u hM hω) (by omega : 0 < c T - 1))
        exact_mod_cast hpos1
      have hltR : (rxSlot u ω (c T - 1) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlt.le
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr_pos hltR
  let B₀ : ℝ := ∑ t ∈ Finset.range (rxSlot u ω 0 + 1), (slotAoI u ω δ₀ t : ℝ)
  have hB_vanish : Tendsto (fun T : ℕ ↦ B₀ / (T : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_lo_lim : Tendsto (fun T : ℕ ↦ (B₀ +
      ∑ i ∈ Finset.range (c T - 1),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) / (T : ℝ))
      atTop (nhds (EQ / EX)) := by
    have hq_sub : Tendsto (fun T : ℕ ↦ (∑ i ∈ Finset.range (c T - 1),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) / (c T : ℝ))
        atTop (nhds EQ) := by
      have hq1 := hQ_sum.comp (tendsto_atTop_atTop.mpr fun b ↦
        let ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hc_tend (b + 1)
        ⟨T₀, fun T hT ↦ Nat.le_sub_of_add_le (hT₀ T hT)⟩)
      have hmul := hq1.mul (hc_pred_ratio.comp hc_tend)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hc_tend.eventually_ge_atTop 2] with T hT
      have hne1 : ((c T - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ c T - 1 := by omega
        positivity
      dsimp only [Function.comp_apply]
      field_simp
    have hprod := hB_vanish.add (hc_ratio.mul hq_sub)
    rw [zero_add, show (1 / EX) * EQ = EQ / EX by field_simp [hEX_pos.ne']] at hprod
    refine hprod.congr' ?_
    filter_upwards [hc_tend.eventually_ge_atTop 1] with T hT
    have hne : (c T : ℝ) ≠ 0 := by positivity
    rw [add_div]
    congr 1
    field_simp
  have h_hi_lim : Tendsto (fun T : ℕ ↦ (B₀ +
      ∑ i ∈ Finset.range (c T),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) / (T : ℝ))
      atTop (nhds (EQ / EX)) := by
    have hq_sup : Tendsto (fun T : ℕ ↦ (∑ i ∈ Finset.range (c T),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) / (c T : ℝ))
        atTop (nhds EQ) := hQ_sum.comp hc_tend
    have hprod := hB_vanish.add (hc_ratio.mul hq_sup)
    rw [zero_add, show (1 / EX) * EQ = EQ / EX by field_simp [hEX_pos.ne']] at hprod
    refine hprod.congr' ?_
    filter_upwards [hc_tend.eventually_ge_atTop 1] with T hT
    have hne : (c T : ℝ) ≠ 0 := by positivity
    rw [add_div]
    congr 1
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (rxSlot u ω 0 + 1)] with T hT
    have hT0 : rxSlot u ω 0 < T := by omega
    obtain ⟨_, hlt, _⟩ := rxCountBefore_spec u hM hω hT0
    have hlt' : rxSlot u ω (c T - 1) < T := hlt
    have hsplit : Finset.range T =
        Finset.range (rxSlot u ω 0 + 1) ∪ Finset.Icc (rxSlot u ω 0 + 1) (T - 1) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (rxSlot u ω 0 + 1))
        (Finset.Icc (rxSlot u ω 0 + 1) (T - 1)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_range] at ht1; rw [Finset.mem_Icc] at ht2; omega
    have hsum_eq : ∑ t ∈ Finset.range T, (slotAoI u ω δ₀ t : ℝ) =
        B₀ + ∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) (T - 1), (slotAoI u ω δ₀ t : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hsub : Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω (c T - 1)) ⊆
        Finset.Icc (rxSlot u ω 0 + 1) (T - 1) := by
      intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    have hbound : ∑ i ∈ Finset.range (c T - 1),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ) ≤
        ∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) (T - 1), (slotAoI u ω δ₀ t : ℝ) := by
      rw [← sum_slotAoI_Icc_rxSlot_eq u δ₀ hM hω (c T - 1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (rxSlot u ω 0 + 1)] with T hT
    have hT0 : rxSlot u ω 0 < T := by omega
    obtain ⟨_, _, hle⟩ := rxCountBefore_spec u hM hω hT0
    have hle' : T ≤ rxSlot u ω (c T) := hle
    have hsplit : Finset.range T =
        Finset.range (rxSlot u ω 0 + 1) ∪ Finset.Icc (rxSlot u ω 0 + 1) (T - 1) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (rxSlot u ω 0 + 1))
        (Finset.Icc (rxSlot u ω 0 + 1) (T - 1)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_range] at ht1; rw [Finset.mem_Icc] at ht2; omega
    have hsum_eq : ∑ t ∈ Finset.range T, (slotAoI u ω δ₀ t : ℝ) =
        B₀ + ∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) (T - 1), (slotAoI u ω δ₀ t : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hsub : Finset.Icc (rxSlot u ω 0 + 1) (T - 1) ⊆
        Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω (c T)) := by
      intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    have hbound : ∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) (T - 1), (slotAoI u ω δ₀ t : ℝ) ≤
        ∑ i ∈ Finset.range (c T),
          polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ) := by
      rw [← sum_slotAoI_Icc_rxSlot_eq u δ₀ hM hω (c T)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-! ### Non-Degenerate Witnesses -/

/-- Joint satisfiability and strict positivity witness for `tendsto_slotAoI_cesaro_ae`
(`N = 2, M = 3, V = 4, ρ = 1/10, γ = 1/2`): all standing hypotheses hold and the limiting AAoI
is strictly positive. -/
theorem exists_networkMeasure_ergodic_witness :
    let N : ℕ := 2
    let M : ℕ := 3
    let V : ℕ := 4
    let ρ : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let u : Fin N := ⟨0, by decide⟩
    let δ₀ : ℕ := 0
    1 ≤ N ∧ 2 ≤ M ∧ 1 ≤ V ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      (2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1) ∧
      0 < (M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) -
          (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
          1 / ρ - ((M : ℝ) + 1) / 2 +
          (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
            successProbFormula N M V ρ γ ∧
      ∀ᵐ ω ∂(networkMeasure N M V (by decide : 1 ≤ V) ρ (by norm_num) (by norm_num)
          γ (by norm_num) (by norm_num)),
        Filter.Tendsto
          (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (slotAoI u ω δ₀ t : ℝ)) / (T : ℝ))
          Filter.atTop
          (nhds
            ((M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) -
              (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
              1 / ρ - ((M : ℝ) + 1) / 2 +
              (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
                successProbFormula N M V ρ γ)) := by
  dsimp only
  have hps : 0 < successProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) :=
    successProbFormula_pos 2 3 4 (by decide) (by decide) (by decide)
      (1 / 10) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (Or.inl (by decide))
  have hlim := tendsto_slotAoI_cesaro_ae 2 3 4 (by decide) (by decide) (by decide)
    (1 / 10) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (Or.inl (by decide))
    ⟨0, by decide⟩ 0
  have h1m : (0 : ℝ) < 1 - (1 - (1 / 10 : ℝ)) ^ 3 := by norm_num
  have hsum_nn : 0 ≤ ∑ α ∈ Finset.Icc 2 3,
      dataSlotProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) α * (α : ℝ) := by
    refine Finset.sum_nonneg fun α hα ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
    have hp := prob_succeeds_and_offset 2 3 4 (by decide) (1 / 10) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num) ⟨0, by decide⟩ hα
    have hmul_pos : 0 < packetAvailProb 3 (1 / 10 : ℝ) * (1 / 2 : ℝ) := by
      have hpkt := packetAvailProb_pos (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num)
      positivity
    nlinarith [measureReal_nonneg (μ := frameMeasure 2 3 4 (by decide) (1 / 10) (by norm_num)
      (by norm_num) (1 / 2) (by norm_num) (by norm_num))
      (s := {ω | succeeds ω ⟨0, by decide⟩ = true ∧
        transmissionOffset ω ⟨0, by decide⟩ = α})]
  have hps_le1 : successProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) ≤ 1 := by
    have hl1 := lemma1_successProb 2 3 4 (by decide) (by decide) (1 / 10) (by norm_num)
      (by norm_num)
      (1 / 2) (by norm_num) (by norm_num) ⟨0, by decide⟩
    rw [← hl1]
    exact measureReal_le_one
  have hterm1 : (3 : ℝ) / (1 - (1 - (1 / 10 : ℝ)) ^ 3) ≤
      (3 : ℝ) / ((1 / 2 : ℝ) * successProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) *
        (1 - (1 - (1 / 10 : ℝ)) ^ 3)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hq : (1 / 2 : ℝ) * successProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) ≤ 1 := by nlinarith
    nlinarith
  have hdiff : (3 : ℝ) / (1 - (1 - (1 / 10 : ℝ)) ^ 3) -
      (3 : ℝ) * (1 - (1 / 10 : ℝ)) ^ 3 / (1 - (1 - (1 / 10 : ℝ)) ^ 3) = 3 := by norm_num
  have hdiv_nn : 0 ≤ (∑ α ∈ Finset.Icc 2 3,
      dataSlotProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) α * (α : ℝ)) /
      successProbFormula 2 3 4 (1 / 10 : ℝ) (1 / 2 : ℝ) := div_nonneg hsum_nn hps.le
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inl (by decide), ?_, hlim⟩
  linarith

/-- Non-trivial variance witness (`N = 2, M = 3, V = 2, ρ = 1/2, γ = 1`):
`0 < Var(α_0)` under `networkMeasure`, showing that the `Var(α)` cancellation in Eqs. (5)–(7)
is genuinely non-trivial (both `α = 2` and `α = 3` occur with positive probability). -/
theorem variance_rxOffset_pos_witness :
    let N : ℕ := 2
    let M : ℕ := 3
    let V : ℕ := 2
    let ρ : ℝ := 1 / 2
    let γ : ℝ := 1
    let u : Fin N := ⟨0, by decide⟩
    let P := networkMeasure N M V (by decide : 1 ≤ V) ρ (by norm_num) (by norm_num)
      γ (by norm_num) (by norm_num)
    0 < ProbabilityTheory.variance (fun ω ↦ (rxOffset u ω 0 : ℝ)) P := by
  dsimp only
  let μ := frameMeasure 2 3 2 (by decide : 1 ≤ 2) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (1 : ℝ) (by norm_num) (by norm_num)
  let P := networkMeasure 2 3 2 (by decide : 1 ≤ 2) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (1 : ℝ) (by norm_num) (by norm_num)
  let u : Fin 2 := ⟨0, by decide⟩
  have hps : 0 < successProbFormula 2 3 2 (1 / 2 : ℝ) 1 :=
    successProbFormula_pos 2 3 2 (by decide) (by decide) (by decide)
      (1 / 2) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num) (Or.inl (by decide))
  have hlaw := hasLaw_succFrame_eval 2 3 2 (by decide) (by decide) (1 / 2) (by norm_num)
    (by norm_num) 1 (by norm_num) (by norm_num) hps u 0
  have hL2 := memLp_two_rxOffset 2 3 2 (by decide) (1 / 2) (by norm_num) (by norm_num)
    1 (by norm_num) (by norm_num) u 0
  have hnot_const : ¬ (∀ᵐ ω ∂P, (rxOffset u ω 0 : ℝ) = ∫ ω', (rxOffset u ω' 0 : ℝ) ∂P) := by
    intro hae
    set c : ℝ := ∫ ω', (rxOffset u ω' 0 : ℝ) ∂P
    have hmap : ∀ (α : ℕ), 0 < μ.real {x : FrameOutcome 2 3 2 |
        succeeds x u = true ∧ transmissionOffset x u = α} →
        (α : ℝ) = c := by
      intro α hpos
      have hcond_pos : 0 < (μ[| succEvent u]).real {x | (transmissionOffset x u : ℝ) = α} := by
        rw [cond_measureReal_apply, succEvent_eq_set]
        have hinter : {x : FrameOutcome 2 3 2 | succeeds x u = true} ∩
            {x | (transmissionOffset x u : ℝ) = α} =
            {x | succeeds x u = true ∧ transmissionOffset x u = α} := by
          ext x; simp
        rw [hinter]
        have hμs : 0 < μ.real {x | succeeds x u = true} := by
          rw [← succEvent_eq_set]
          exact prob_succEvent_pos' 2 3 2 (by decide) (by decide) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) hps u
        exact div_pos hpos hμs
      have hP_pos : 0 < P.real {ω | (rxOffset u ω 0 : ℝ) = α} := by
        have hpre : {ω : NetworkOmega 2 3 2 | (rxOffset u ω 0 : ℝ) = α} =
            (fun ω ↦ ω (succFrame u ω 0)) ⁻¹' {x | (transmissionOffset x u : ℝ) = α} := by
          ext ω; simp [rxOffset_def]
        rw [hpre, measureReal_def, ← Measure.map_apply (measurable_succFrame_eval u 0)
          MeasurableSet.of_discrete, hlaw.map_eq, ← measureReal_def]
        exact hcond_pos
      by_contra hne
      have hae0 : P.real {ω | (rxOffset u ω 0 : ℝ) ≠ c} = 0 := by
        rw [measureReal_eq_zero_iff]; exact ae_iff.mp hae
      have hle : P.real {ω | (rxOffset u ω 0 : ℝ) = α} ≤
          P.real {ω | (rxOffset u ω 0 : ℝ) ≠ c} :=
        measureReal_mono fun ω (hω : (rxOffset u ω 0 : ℝ) = α) ↦ by
          change (rxOffset u ω 0 : ℝ) ≠ c
          rw [hω]; exact hne
      linarith
    let x₂ : FrameOutcome 2 3 2 :=
      (fun _ _ ↦ true, fun _ ↦ true, fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    let x₃ : FrameOutcome 2 3 2 :=
      (fun _ _ ↦ true, fun _ ↦ true, fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    have h2_pos : 0 < μ.real {x : FrameOutcome 2 3 2 |
        succeeds x u = true ∧ transmissionOffset x u = 2} := by
      have hmass : 0 < μ.real {x₂} := by
        rw [frameMeasure_real_singleton]
        have h1 : 0 < ∏ i : Fin 2, ∏ s : Fin 3,
            if x₂.1 i s = true then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ) :=
          Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by norm_num
        have h2 : 0 < ∏ i : Fin 2, if x₂.2.1 i = true then (1 : ℝ) else 1 - (1 : ℝ) :=
          Finset.prod_pos fun i _ ↦ by change (0 : ℝ) < if true = true then 1 else 1 - 1; norm_num
        positivity
      have hs₂ : succeeds x₂ u = true ∧ transmissionOffset x₂ u = 2 := by
        simp only [succeeds_def, transmissionOffset_def, miniSlotRank_def,
          singletonMiniSlots_def, reserves_def, hasPacket_def]
        decide
      exact lt_of_lt_of_le hmass (measureReal_mono (Set.singleton_subset_iff.mpr hs₂))
    have h3_pos : 0 < μ.real {x : FrameOutcome 2 3 2 |
        succeeds x u = true ∧ transmissionOffset x u = 3} := by
      have hmass : 0 < μ.real {x₃} := by
        rw [frameMeasure_real_singleton]
        have h1 : 0 < ∏ i : Fin 2, ∏ s : Fin 3,
            if x₃.1 i s = true then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ) :=
          Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by norm_num
        have h2 : 0 < ∏ i : Fin 2, if x₃.2.1 i = true then (1 : ℝ) else 1 - (1 : ℝ) :=
          Finset.prod_pos fun i _ ↦ by change (0 : ℝ) < if true = true then 1 else 1 - 1; norm_num
        positivity
      have hs₃ : succeeds x₃ u = true ∧ transmissionOffset x₃ u = 3 := by
        simp only [succeeds_def, transmissionOffset_def, miniSlotRank_def,
          singletonMiniSlots_def, reserves_def, hasPacket_def]
        decide
      exact lt_of_lt_of_le hmass (measureReal_mono (Set.singleton_subset_iff.mpr hs₃))
    have hc2 := hmap 2 h2_pos
    have hc3 := hmap 3 h3_pos
    norm_num at hc2 hc3
    linarith
  have hne : ProbabilityTheory.variance (fun ω ↦ (rxOffset u ω 0 : ℝ)) P ≠ 0 := fun h0 ↦
    hnot_const (ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hL2 h0)
  exact lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) hne.symm

end Papers.arxiv_2206_00874
