module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_02376.Defs

/-!
# The DIAMOND Algorithm, Momentum Errors, and Lyapunov Potential (`arXiv:2212.02376v4`)

Finite-horizon product probability law, single-loop decentralized momentum and gradient-tracking
updates (`DIAMOND`), momentum estimation errors, decreasing step-size schedule, and Lyapunov
potential function for `arXiv:2212.02376v4`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.AgentStepSample`, `Papers.arxiv_2212_02376.StepSample`,
  `Papers.arxiv_2212_02376.AlgSample`, `Papers.arxiv_2212_02376.agentStepMeasure`,
  `Papers.arxiv_2212_02376.stepMeasure`, `Papers.arxiv_2212_02376.algMeasure`,
  `Papers.arxiv_2212_02376.sampleAt`.
* `Papers.arxiv_2212_02376.DiamondInit`, `Papers.arxiv_2212_02376.DiamondSchedule`,
  `Papers.arxiv_2212_02376.DiamondState`, `Papers.arxiv_2212_02376.diamondIter`,
  `Papers.arxiv_2212_02376.errF`, `Papers.arxiv_2212_02376.errG`.
* `Papers.arxiv_2212_02376.alphaSeq`, `Papers.arxiv_2212_02376.cBarX`,
  `Papers.arxiv_2212_02376.potentialBase`, `Papers.arxiv_2212_02376.potentialW`, and
  `BilevelParams` Lyapunov/step-size constants (`cBarY`, `printedCBarY`, `cBeta`, `printedCBeta`,
  `cBarEta`, `cBarGamma`, `cBarU`, `printedCBarU`, `cEta`, `cGamma`, `theoremSchedule`,
  `alphaMax`).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec4_Algorithm.tex:39-105` (Algorithm 1 and Eqs. (5)–(10)):
  `AgentStepSample`, `StepSample`, `AlgSample`, `agentStepMeasure`, `stepMeasure`, `algMeasure`,
  `DiamondInit`, `DiamondSchedule`, `DiamondState`, `diamondIter`.
* `Sec5_ConvergenceAnalysis.tex:16-35`: `errF`, `errG`.
* `Sec5_ConvergenceAnalysis.tex:139-156` (Theorem 1) and `287-291`
  (Lyapunov potential function): `BilevelParams.cBarY`, `BilevelParams.printedCBarY`,
  `BilevelParams.cBeta`, `BilevelParams.printedCBeta`, `BilevelParams.cBarEta`,
  `BilevelParams.cBarGamma`, `BilevelParams.cBarU`, `BilevelParams.printedCBarU`,
  `BilevelParams.cEta`, `BilevelParams.cGamma`, `alphaSeq`, `BilevelParams.theoremSchedule`,
  `cBarX`, `BilevelParams.alphaMax`, `potentialBase`, `potentialW`.

## Formalization notes

* `Sec5_ConvergenceAnalysis.tex:141-156` (Theorem 1):
  (a) `printedCBarU` gives `1 - 3 \bar{c}_u \bar{c}_η = 0`, repaired in `cBarU` using
      `1 / (6 \bar{c}_η)`;
  (b) `printedCBarY` and `printedCBeta` use `L_f` instead of `L_f²`, repaired in `cBarY` and
      `cBeta`;
  (c) `cGamma` uses `\bar{c}_γ` in place of the misprinted `\bar{c}_r` (`line 145`), and
      `theoremSchedule` initializes `η_0 = γ_0 = 1` (left implicit in `line 141`, matching
      `p_{-1} = v_{-1} = 0` at `Sec4_Algorithm.tex:54` and Step 7 at `lines 313-314`);
  (d) `alphaMax` strengthens `\bar{c}_u (1 - λ)² / 30` to `\bar{c}_u (1 - λ)³ / 40` and includes
      `(1 - λ) / 2` and momentum bounds `η_{t+1}, γ_{t+1} ≤ 1`.
-/

public section

open MeasureTheory Optimization.Bilevel
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. Finite-Horizon Product Sample Space and Probability Measures -/

/-- Per-agent per-iteration sample tuple `(ξ̄_i, ζ_i)` combining the `(K + 3)`-tuple for the
truncated Neumann estimator and an independent lower-level sample `ζ_i`. -/
abbrev AgentStepSample (Ξ Ζ : Type*) (K : ℕ) : Type _ :=
  NeumannSample Ξ Ζ K × Ζ

/-- Multi-agent per-iteration sample space across `ι`. -/
abbrev StepSample (ι Ξ Ζ : Type*) (K : ℕ) : Type _ :=
  ι → AgentStepSample Ξ Ζ K

/-- Finite-horizon trajectory sample space across iterations `0, 1, ..., T`. -/
abbrev AlgSample (T : ℕ) (ι Ξ Ζ : Type*) (K : ℕ) : Type _ :=
  Fin (T + 1) → StepSample ι Ξ Ζ K

/-- Product probability measure of `(ξ̄_i, ζ_i)` at agent `i` in a single iteration. -/
noncomputable def agentStepMeasure {ι Ξ Ζ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) (i : ι) :
    Measure (AgentStepSample Ξ Ζ K) :=
  (neumannSampleMeasure (π_f i) (π_g i) K).prod (π_g i)

theorem agentStepMeasure_def {ι Ξ Ζ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) (i : ι) :
    agentStepMeasure π_f π_g K i = (neumannSampleMeasure (π_f i) (π_g i) K).prod (π_g i) := by
  rfl

/-- Product probability measure across all agents in a single iteration. -/
noncomputable def stepMeasure {ι Ξ Ζ : Type*} [Fintype ι] [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) :
    Measure (StepSample ι Ξ Ζ K) :=
  Measure.pi (agentStepMeasure π_f π_g K)

theorem stepMeasure_def {ι Ξ Ζ : Type*} [Fintype ι] [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) :
    stepMeasure π_f π_g K = Measure.pi (agentStepMeasure π_f π_g K) := by rfl

/-- Joint product probability measure across all iterations `0, 1, ..., T`. -/
noncomputable def algMeasure {ι Ξ Ζ : Type*} [Fintype ι] [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (T : ℕ) (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) :
    Measure (AlgSample T ι Ξ Ζ K) :=
  Measure.pi fun _ : Fin (T + 1) ↦ stepMeasure π_f π_g K

theorem algMeasure_def {ι Ξ Ζ : Type*} [Fintype ι] [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (T : ℕ) (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ) (K : ℕ) :
    algMeasure T π_f π_g K = Measure.pi fun _ : Fin (T + 1) ↦ stepMeasure π_f π_g K := by rfl

/-- `agentStepMeasure` is a probability measure whenever `[NeZero K]` and `π_f i`, `π_g i` are
probability measures. -/
theorem isProbabilityMeasure_agentStepMeasure {ι Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ} (K : ℕ) [NeZero K]
    (hpf : ∀ i, IsProbabilityMeasure (π_f i)) (hpg : ∀ i, IsProbabilityMeasure (π_g i)) (i : ι) :
    IsProbabilityMeasure (agentStepMeasure π_f π_g K i) := by
  have := hpf i; have := hpg i
  rw [agentStepMeasure_def]
  infer_instance

/-- `stepMeasure` is a probability measure whenever `[NeZero K]` and all `π_f i`, `π_g i` are
probability measures. -/
theorem isProbabilityMeasure_stepMeasure {ι Ξ Ζ : Type*} [Fintype ι]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ} (K : ℕ) [NeZero K]
    (hpf : ∀ i, IsProbabilityMeasure (π_f i)) (hpg : ∀ i, IsProbabilityMeasure (π_g i)) :
    IsProbabilityMeasure (stepMeasure π_f π_g K) := by
  have := fun i ↦ isProbabilityMeasure_agentStepMeasure K hpf hpg i
  rw [stepMeasure_def]
  infer_instance

/-- `algMeasure` is a probability measure whenever `[NeZero K]` and all `π_f i`, `π_g i` are
probability measures. -/
theorem isProbabilityMeasure_algMeasure {ι Ξ Ζ : Type*} [Fintype ι]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (T : ℕ) {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ} (K : ℕ) [NeZero K]
    (hpf : ∀ i, IsProbabilityMeasure (π_f i)) (hpg : ∀ i, IsProbabilityMeasure (π_g i)) :
    IsProbabilityMeasure (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_stepMeasure K hpf hpg
  rw [algMeasure_def]
  infer_instance

/-- Step-`s` sample lookup on `AlgSample T ι Ξ Ζ K`, coinciding with `ω ⟨s, _⟩` for all `s ≤ T`. -/
def sampleAt {T : ℕ} {ι Ξ Ζ : Type*} {K : ℕ}
    (ω : AlgSample T ι Ξ Ζ K) (s : ℕ) : StepSample ι Ξ Ζ K :=
  ω ⟨s % (T + 1), Nat.mod_lt s (Nat.succ_pos T)⟩

@[simp]
theorem sampleAt_of_le {T : ℕ} {ι Ξ Ζ : Type*} {K : ℕ}
    (ω : AlgSample T ι Ξ Ζ K) {s : ℕ} (hs : s ≤ T) :
    sampleAt ω s = ω ⟨s, Nat.lt_succ_of_le hs⟩ := by
  simp [sampleAt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)]

/-! ### 2. Single-Loop Decentralized Momentum and Gradient-Tracking Trajectory -/

/-- Initialization points `(x_{-1}, y_{-1}, x_0, y_0)` for the `DIAMOND` recursion. -/
structure DiamondInit (ι E F : Type*) where
  /-- Initial pre-iterate `x_{-1}`. -/
  xPrev : StackVec ι E
  /-- Initial pre-iterate `y_{-1}`. -/
  yPrev : StackVec ι F
  /-- Starting upper-level iterate `x_0`. -/
  x0 : StackVec ι E
  /-- Starting lower-level iterate `y_0`. -/
  y0 : StackVec ι F

/-- Step-size sequences `(α_t, β_t)` and momentum sequences `(η_t, γ_t)`. -/
structure DiamondSchedule where
  /-- Upper-level step-size sequence `α_t`. -/
  α : ℕ → ℝ
  /-- Lower-level step-size sequence `β_t`. -/
  β : ℕ → ℝ
  /-- Upper-level momentum weight sequence `η_t`. -/
  η : ℕ → ℝ
  /-- Lower-level momentum weight sequence `γ_t`. -/
  γ : ℕ → ℝ

/-- Iteration state `(x_t, y_t, p_t, v_t, u_t)` of the decentralized bilevel recursion. -/
structure DiamondState (ι E F : Type*) where
  /-- Stacked local upper-level iterates `x_t`. -/
  x : StackVec ι E
  /-- Stacked local lower-level iterates `y_t`. -/
  y : StackVec ι F
  /-- Stacked upper-level momentum gradient estimators `p_t`. -/
  p : StackVec ι E
  /-- Stacked lower-level momentum gradient estimators `v_t`. -/
  v : StackVec ι F
  /-- Stacked global gradient-tracking vectors `u_t`. -/
  u : StackVec ι E

/-- Recursive trajectory of the `DIAMOND` algorithm initialized with `p_{-1} = 0`, `v_{-1} = 0`,
`u_{-1} = 0`. -/
noncomputable def diamondIter {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) : ℕ → DiamondState ι E F
  | 0 =>
      let ξ0 := sampleAt ω 0
      let p0 : StackVec ι E := WithLp.toLp 2 fun i ↦
        neumannHypergradEst (fStoch i) (gStoch i) L_g K (init.x0 i) (init.y0 i) (ξ0 i).1 +
          (1 - sched.η 0) •
            (0 - neumannHypergradEst (fStoch i) (gStoch i) L_g K
              (init.xPrev i) (init.yPrev i) (ξ0 i).1)
      let v0 : StackVec ι F := WithLp.toLp 2 fun i ↦
        partialGradY (gStoch i (ξ0 i).2) (init.x0 i) (init.y0 i) +
          (1 - sched.γ 0) •
            (0 - partialGradY (gStoch i (ξ0 i).2) (init.xPrev i) (init.yPrev i))
      { x := init.x0, y := init.y0, p := p0, v := v0, u := p0 }
  | t + 1 =>
      let prev := diamondIter net fStoch gStoch L_g K sched init ω t
      let xNext : StackVec ι E := Matrix.kronIdMap net.M prev.x - sched.α t • prev.u
      let yNext : StackVec ι F := prev.y - sched.β t • prev.v
      let ξNext := sampleAt ω (t + 1)
      let pNext : StackVec ι E := WithLp.toLp 2 fun i ↦
        neumannHypergradEst (fStoch i) (gStoch i) L_g K (xNext i) (yNext i) (ξNext i).1 +
          (1 - sched.η (t + 1)) •
            (prev.p i - neumannHypergradEst (fStoch i) (gStoch i) L_g K
              (prev.x i) (prev.y i) (ξNext i).1)
      let vNext : StackVec ι F := WithLp.toLp 2 fun i ↦
        partialGradY (gStoch i (ξNext i).2) (xNext i) (yNext i) +
          (1 - sched.γ (t + 1)) •
            (prev.v i - partialGradY (gStoch i (ξNext i).2) (prev.x i) (prev.y i))
      let uNext : StackVec ι E := Matrix.kronIdMap net.M prev.u + pNext - prev.p
      { x := xNext, y := yNext, p := pNext, v := vNext, u := uNext }

section DiamondIterAPI

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

@[simp]
theorem diamondIter_x_zero (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) :
    (diamondIter net fStoch gStoch L_g K sched init ω 0).x = init.x0 := by rfl

@[simp]
theorem diamondIter_y_zero (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) :
    (diamondIter net fStoch gStoch L_g K sched init ω 0).y = init.y0 := by rfl

@[simp]
theorem diamondIter_u_zero (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) :
    (diamondIter net fStoch gStoch L_g K sched init ω 0).u =
      (diamondIter net fStoch gStoch L_g K sched init ω 0).p := by rfl

/-- Initial upper-level momentum estimator formula at `t = 0`. -/
theorem diamondIter_p_zero_apply (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (i : ι) :
    (diamondIter net fStoch gStoch L_g K sched init ω 0).p i =
      neumannHypergradEst (fStoch i) (gStoch i) L_g K (init.x0 i) (init.y0 i)
        (sampleAt ω 0 i).1 +
        (1 - sched.η 0) •
          (0 - neumannHypergradEst (fStoch i) (gStoch i) L_g K
            (init.xPrev i) (init.yPrev i) (sampleAt ω 0 i).1) := by rfl

/-- Initial lower-level momentum estimator formula at `t = 0`. -/
theorem diamondIter_v_zero_apply (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (i : ι) :
    (diamondIter net fStoch gStoch L_g K sched init ω 0).v i =
      partialGradY (gStoch i (sampleAt ω 0 i).2) (init.x0 i) (init.y0 i) +
        (1 - sched.γ 0) •
          (0 - partialGradY (gStoch i (sampleAt ω 0 i).2)
            (init.xPrev i) (init.yPrev i)) := by rfl

/-- Consensus-SGD upper-level update `x_{t+1} = (M ⊗ I) x_t - α_t u_t`. -/
theorem diamondIter_x_succ (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) :
    (diamondIter net fStoch gStoch L_g K sched init ω (t + 1)).x =
      Matrix.kronIdMap net.M (diamondIter net fStoch gStoch L_g K sched init ω t).x -
        sched.α t • (diamondIter net fStoch gStoch L_g K sched init ω t).u := by rfl

/-- Local lower-level SGD update `y_{t+1} = y_t - β_t v_t`. -/
theorem diamondIter_y_succ (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) :
    (diamondIter net fStoch gStoch L_g K sched init ω (t + 1)).y =
      (diamondIter net fStoch gStoch L_g K sched init ω t).y -
        sched.β t • (diamondIter net fStoch gStoch L_g K sched init ω t).v := by rfl

/-- Global gradient-tracking update `u_{t+1} = (M ⊗ I) u_t + p_{t+1} - p_t`. -/
theorem diamondIter_u_succ (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) :
    (diamondIter net fStoch gStoch L_g K sched init ω (t + 1)).u =
      Matrix.kronIdMap net.M (diamondIter net fStoch gStoch L_g K sched init ω t).u +
        (diamondIter net fStoch gStoch L_g K sched init ω (t + 1)).p -
        (diamondIter net fStoch gStoch L_g K sched init ω t).p := by rfl

/-- Recursive upper-level momentum estimator update at `t + 1`. -/
theorem diamondIter_p_succ_apply (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) (i : ι) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    let ξNext := sampleAt ω (t + 1)
    stNext.p i =
      neumannHypergradEst (fStoch i) (gStoch i) L_g K (stNext.x i) (stNext.y i) (ξNext i).1 +
        (1 - sched.η (t + 1)) •
          (st.p i - neumannHypergradEst (fStoch i) (gStoch i) L_g K
            (st.x i) (st.y i) (ξNext i).1) := by rfl

/-- Recursive lower-level momentum estimator update at `t + 1`. -/
theorem diamondIter_v_succ_apply (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) (i : ι) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    let ξNext := sampleAt ω (t + 1)
    stNext.v i =
      partialGradY (gStoch i (ξNext i).2) (stNext.x i) (stNext.y i) +
        (1 - sched.γ (t + 1)) •
          (st.v i - partialGradY (gStoch i (ξNext i).2) (st.x i) (st.y i)) := by rfl

end DiamondIterAPI

section ErrorVectors

/-- Stacked upper-level momentum estimation error `e_t^f` with components
`e_{i,t}^f = p_{i,t} - ∇̄ f_i(x_{i,t}, y_{i,t}) - b_{i,t}`. -/
noncomputable def errF {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (st : DiamondState ι E F) : StackVec ι E :=
  WithLp.toLp 2 fun i ↦
    st.p i - surrogateHypergrad (P.f i) (P.g i) (st.x i) (st.y i) -
      biasVec P π_f π_g fStoch gStoch L_g K i (st.x i) (st.y i)

@[simp]
theorem errF_apply {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (st : DiamondState ι E F) (i : ι) :
    errF P π_f π_g fStoch gStoch L_g K st i =
      st.p i - surrogateHypergrad (P.f i) (P.g i) (st.x i) (st.y i) -
        biasVec P π_f π_g fStoch gStoch L_g K i (st.x i) (st.y i) := by rfl

/-- Stacked lower-level momentum estimation error `e_t^g` with components
`e_{i,t}^g = v_{i,t} - ∇_y g_i(x_{i,t}, y_{i,t})`. -/
noncomputable def errG {ι E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : DecentralizedBilevelProblem ι E F)
    (st : DiamondState ι E F) : StackVec ι F :=
  WithLp.toLp 2 fun i ↦ st.v i - partialGradY (P.g i) (st.x i) (st.y i)

@[simp]
theorem errG_apply {ι E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (P : DecentralizedBilevelProblem ι E F)
    (st : DiamondState ι E F) (i : ι) :
    errG P st i = st.v i - partialGradY (P.g i) (st.x i) (st.y i) := by rfl

end ErrorVectors

/-! ### 3. Step-Size / Momentum Constants and Lyapunov Potential Function -/

/-- Lower-level Lyapunov weight `\bar{c}_y = min {√(L_f² / (2 L_y² m)), √(L_f² / (10 L_y² m²))}`. -/
noncomputable def BilevelParams.cBarY (pm : BilevelParams) (m : ℕ) : ℝ :=
  min (Real.sqrt (pm.L_f ^ 2 / (2 * pm.L_y ^ 2 * (m : ℝ))))
    (Real.sqrt (pm.L_f ^ 2 / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2)))

theorem BilevelParams.cBarY_def (pm : BilevelParams) (m : ℕ) :
    pm.cBarY m = min (Real.sqrt (pm.L_f ^ 2 / (2 * pm.L_y ^ 2 * (m : ℝ))))
      (Real.sqrt (pm.L_f ^ 2 / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2))) := by rfl

/-- Verbatim printed `\bar{c}_y` using `L_f` in place of `L_f²`. -/
noncomputable def BilevelParams.printedCBarY (pm : BilevelParams) (m : ℕ) : ℝ :=
  min (Real.sqrt (pm.L_f / (2 * pm.L_y ^ 2 * (m : ℝ))))
    (Real.sqrt (pm.L_f / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2)))

theorem BilevelParams.printedCBarY_def (pm : BilevelParams) (m : ℕ) :
    pm.printedCBarY m = min (Real.sqrt (pm.L_f / (2 * pm.L_y ^ 2 * (m : ℝ))))
      (Real.sqrt (pm.L_f / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2))) := by rfl

/-- Lower-level step-size ratio `c_β = 8 L_f² / (m L_{μ_g} \bar{c}_y)`. -/
noncomputable def BilevelParams.cBeta (pm : BilevelParams) (m : ℕ) : ℝ :=
  8 * pm.L_f ^ 2 / ((m : ℝ) * pm.L_mu_g * pm.cBarY m)

theorem BilevelParams.cBeta_def (pm : BilevelParams) (m : ℕ) :
    pm.cBeta m = 8 * pm.L_f ^ 2 / ((m : ℝ) * pm.L_mu_g * pm.cBarY m) := by rfl

/-- Verbatim printed `c_β = 8 L_f / (m L_{μ_g} \bar{c}_y)`. -/
noncomputable def BilevelParams.printedCBeta (pm : BilevelParams) (m : ℕ) : ℝ :=
  8 * pm.L_f / ((m : ℝ) * pm.L_mu_g * pm.printedCBarY m)

theorem BilevelParams.printedCBeta_def (pm : BilevelParams) (m : ℕ) :
    pm.printedCBeta m = 8 * pm.L_f / ((m : ℝ) * pm.L_mu_g * pm.printedCBarY m) := by rfl

/-- Upper-level error denominator scaling `\bar{c}_η`. -/
noncomputable def BilevelParams.cBarEta (pm : BilevelParams) (m K : ℕ) : ℝ :=
  max (32 * pm.L_K_sq K)
    (max (160 * pm.L_K_sq K * (m : ℝ))
      (24 * (pm.μ_g + pm.L_g) * pm.L_K_sq K * pm.cBeta m / pm.cBarY m))

theorem BilevelParams.cBarEta_def (pm : BilevelParams) (m K : ℕ) :
    pm.cBarEta m K = max (32 * pm.L_K_sq K)
      (max (160 * pm.L_K_sq K * (m : ℝ))
        (24 * (pm.μ_g + pm.L_g) * pm.L_K_sq K * pm.cBeta m / pm.cBarY m)) := by rfl

/-- Lower-level error denominator scaling `\bar{c}_γ`. -/
noncomputable def BilevelParams.cBarGamma (pm : BilevelParams) (m : ℕ) : ℝ :=
  max (32 * pm.L_g ^ 2)
    (max (160 * pm.L_g ^ 2 * (m : ℝ))
      (24 * (pm.μ_g + pm.L_g) * pm.L_g ^ 2 * pm.cBeta m / pm.cBarY m))

theorem BilevelParams.cBarGamma_def (pm : BilevelParams) (m : ℕ) :
    pm.cBarGamma m = max (32 * pm.L_g ^ 2)
      (max (160 * pm.L_g ^ 2 * (m : ℝ))
        (24 * (pm.μ_g + pm.L_g) * pm.L_g ^ 2 * pm.cBeta m / pm.cBarY m)) := by rfl

/-- Gradient-tracking Lyapunov weight `\bar{c}_u = min {1 / (48 L_K²), 1 / (6 \bar{c}_η)}`. -/
noncomputable def BilevelParams.cBarU (pm : BilevelParams) (m K : ℕ) : ℝ :=
  min (1 / (48 * pm.L_K_sq K)) (1 / (6 * pm.cBarEta m K))

theorem BilevelParams.cBarU_def (pm : BilevelParams) (m K : ℕ) :
    pm.cBarU m K = min (1 / (48 * pm.L_K_sq K)) (1 / (6 * pm.cBarEta m K)) := by rfl

/-- Verbatim printed `\bar{c}_u = min {1 / (48 L_K²), 1 / (3 \bar{c}_η)}`. -/
noncomputable def BilevelParams.printedCBarU (pm : BilevelParams) (m K : ℕ) : ℝ :=
  min (1 / (48 * pm.L_K_sq K)) (1 / (3 * pm.cBarEta m K))

theorem BilevelParams.printedCBarU_def (pm : BilevelParams) (m K : ℕ) :
    pm.printedCBarU m K = min (1 / (48 * pm.L_K_sq K)) (1 / (3 * pm.cBarEta m K)) := by rfl

/-- Upper-level momentum multiplier `c_η`. -/
noncomputable def BilevelParams.cEta (pm : BilevelParams) (m K : ℕ) : ℝ :=
  (6 * pm.L_f * pm.cBarEta m K + (m : ℝ)) /
    (3 * pm.L_f * (m : ℝ) * (1 - 3 * pm.cBarU m K * pm.cBarEta m K))

theorem BilevelParams.cEta_def (pm : BilevelParams) (m K : ℕ) :
    pm.cEta m K = (6 * pm.L_f * pm.cBarEta m K + (m : ℝ)) /
      (3 * pm.L_f * (m : ℝ) * (1 - 3 * pm.cBarU m K * pm.cBarEta m K)) := by rfl

/-- Lower-level momentum multiplier `c_γ`. -/
noncomputable def BilevelParams.cGamma (pm : BilevelParams) (m K : ℕ) : ℝ :=
  1 / (3 * pm.L_f) + 8 * pm.L_g ^ 2 * pm.cBeta m ^ 2 +
    pm.cBarGamma m *
      (2 * pm.cBeta m * pm.cBarY m / pm.L_mu_g +
        8 * pm.L_K_sq K * pm.cBeta m ^ 2 / pm.cBarEta m K +
        12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2)

theorem BilevelParams.cGamma_def (pm : BilevelParams) (m K : ℕ) :
    pm.cGamma m K = 1 / (3 * pm.L_f) + 8 * pm.L_g ^ 2 * pm.cBeta m ^ 2 +
      pm.cBarGamma m *
        (2 * pm.cBeta m * pm.cBarY m / pm.L_mu_g +
          8 * pm.L_K_sq K * pm.cBeta m ^ 2 / pm.cBarEta m K +
          12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2) := by rfl

/-- Decreasing step-size sequence `α_t = (ω + t)^{-1/3}` indexed over `ℤ` (`t = -1` gives
`α_{-1} = (ω - 1)^{-1/3}`). -/
noncomputable def alphaSeq (ω_shift : ℝ) (t : ℤ) : ℝ :=
  (ω_shift + (t : ℝ)) ^ (-(1 / 3 : ℝ))

@[simp]
theorem alphaSeq_apply (ω_shift : ℝ) (t : ℤ) :
    alphaSeq ω_shift t = (ω_shift + (t : ℝ)) ^ (-(1 / 3 : ℝ)) := by rfl

/-- Canonical `DIAMOND` step-size and momentum schedule with `η_0 = γ_0 = 1`,
`β_t = c_β α_t`, `η_{t+1} = c_η α_t²`, and `γ_{t+1} = c_γ α_t²`. -/
noncomputable def BilevelParams.theoremSchedule (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ) :
    DiamondSchedule where
  α t := alphaSeq ω_shift t
  β t := pm.cBeta m * alphaSeq ω_shift t
  η
    | 0 => 1
    | t + 1 => pm.cEta m K * alphaSeq ω_shift t ^ 2
  γ
    | 0 => 1
    | t + 1 => pm.cGamma m K * alphaSeq ω_shift t ^ 2

@[simp]
theorem BilevelParams.theoremSchedule_α (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ) (t : ℕ) :
    (pm.theoremSchedule m K ω_shift).α t = alphaSeq ω_shift t := by rfl

@[simp]
theorem BilevelParams.theoremSchedule_β (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ) (t : ℕ) :
    (pm.theoremSchedule m K ω_shift).β t = pm.cBeta m * alphaSeq ω_shift t := by rfl

@[simp]
theorem BilevelParams.theoremSchedule_η_zero (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ) :
    (pm.theoremSchedule m K ω_shift).η 0 = 1 := by rfl

@[simp]
theorem BilevelParams.theoremSchedule_η_succ (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ)
    (t : ℕ) :
    (pm.theoremSchedule m K ω_shift).η (t + 1) = pm.cEta m K * alphaSeq ω_shift t ^ 2 := by rfl

@[simp]
theorem BilevelParams.theoremSchedule_γ_zero (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ) :
    (pm.theoremSchedule m K ω_shift).γ 0 = 1 := by rfl

@[simp]
theorem BilevelParams.theoremSchedule_γ_succ (pm : BilevelParams) (m K : ℕ) (ω_shift : ℝ)
    (t : ℕ) :
    (pm.theoremSchedule m K ω_shift).γ (t + 1) = pm.cGamma m K * alphaSeq ω_shift t ^ 2 := by rfl

/-- Consensus Lyapunov weight `\bar{c}_{x,t} = 6 / ((1 - λ) α_t)`. -/
noncomputable def cBarX (lam α_t : ℝ) : ℝ :=
  6 / ((1 - lam) * α_t)

@[simp]
theorem cBarX_apply (lam α_t : ℝ) : cBarX lam α_t = 6 / ((1 - lam) * α_t) := by rfl

/-- Step-size ceiling `α_max` collecting all upper-level, lower-level, consensus, and momentum
step-size constraints for potential descent. -/
noncomputable def BilevelParams.alphaMax (pm : BilevelParams) (m K : ℕ) (lam : ℝ) : ℝ :=
  let b1 := Real.sqrt ((m : ℝ) / (2 * pm.L_l ^ 2))
  let b2 := pm.cBarU m K * (1 - lam) ^ 3 / 40
  let b3 := pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m / (40 * pm.L_y ^ 2 * pm.cBarY m)
  let b4 := pm.cBarU m K * (1 - lam) * pm.cBarEta m K / (80 * pm.L_K_sq K)
  let b5 := pm.cBarU m K * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2)
  let b6 := 1 / (5 * pm.L_l)
  let b7 := 1 / (3 * pm.L_f)
  let b8 := Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq K))
  let b9 := (1 - lam) / (240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ))
  let b10 := pm.cBarY m * (1 - lam) /
    (36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m)
  let b11 := (1 - lam) / 2
  let b12 := 1 / Real.sqrt (pm.cEta m K)
  let b13 := 1 / Real.sqrt (pm.cGamma m K)
  let b14 := 1 / (pm.cBeta m * (pm.μ_g + pm.L_g))
  min b1 (min b2 (min b3 (min b4 (min b5 (min b6 (min b7
    (min b8 (min b9 (min b10 (min b11 (min b12 (min b13 b14))))))))))))

theorem BilevelParams.alphaMax_def (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam =
      min (Real.sqrt ((m : ℝ) / (2 * pm.L_l ^ 2)))
        (min (pm.cBarU m K * (1 - lam) ^ 3 / 40)
          (min (pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m /
              (40 * pm.L_y ^ 2 * pm.cBarY m))
            (min (pm.cBarU m K * (1 - lam) * pm.cBarEta m K / (80 * pm.L_K_sq K))
              (min (pm.cBarU m K * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2))
                (min (1 / (5 * pm.L_l))
                  (min (1 / (3 * pm.L_f))
                    (min (Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq K)))
                      (min ((1 - lam) / (240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ)))
                        (min (pm.cBarY m * (1 - lam) /
                            (36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m))
                          (min ((1 - lam) / 2)
                            (min (1 / Real.sqrt (pm.cEta m K))
                              (min (1 / Real.sqrt (pm.cGamma m K))
                                (1 / (pm.cBeta m * (pm.μ_g + pm.L_g))))))))))))))) :=
  by rfl

/-- Base Lyapunov functional `𝔅_t` combining `l(x̄_t)`, lower-level optimality gap, consensus
error, and gradient-tracking consensus error. -/
noncomputable def potentialBase {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F]
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι) (pm : BilevelParams)
    (K : ℕ) (ω_shift : ℝ) (t : ℕ) (st : DiamondState ι E F) : ℝ :=
  let m := Fintype.card ι
  P.globalUpperObj (Matrix.consensusMean st.x) +
    pm.cBarY m * ‖st.y - P.yStarStack st.x‖ ^ 2 +
    cBarX net.lam (alphaSeq ω_shift t) *
      ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
    pm.cBarU m K *
      ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2

@[simp]
theorem potentialBase_apply {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F]
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι) (pm : BilevelParams)
    (K : ℕ) (ω_shift : ℝ) (t : ℕ) (st : DiamondState ι E F) :
    potentialBase P net pm K ω_shift t st =
      P.globalUpperObj (Matrix.consensusMean st.x) +
        pm.cBarY (Fintype.card ι) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
        cBarX net.lam (alphaSeq ω_shift t) *
          ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
        pm.cBarU (Fintype.card ι) K *
          ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by rfl

/-- Full Lyapunov potential `W_t` augmenting `potentialBase` with the scaled momentum estimation
error terms `‖e_t^f‖² / (\bar{c}_η α_{t-1})` and `‖e_t^g‖² / (\bar{c}_γ α_{t-1})`. -/
noncomputable def potentialW {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (K : ℕ) (ω_shift : ℝ) (t : ℕ) (st : DiamondState ι E F) : ℝ :=
  let m := Fintype.card ι
  potentialBase P net pm K ω_shift t st +
    ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 /
      (pm.cBarEta m K * alphaSeq ω_shift ((t : ℤ) - 1)) +
    ‖errG P st‖ ^ 2 /
      (pm.cBarGamma m * alphaSeq ω_shift ((t : ℤ) - 1))

@[simp]
theorem potentialW_apply {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (K : ℕ) (ω_shift : ℝ) (t : ℕ) (st : DiamondState ι E F) :
    potentialW P net π_f π_g fStoch gStoch pm K ω_shift t st =
      potentialBase P net pm K ω_shift t st +
        ‖errF P π_f π_g fStoch gStoch pm.L_g K st‖ ^ 2 /
          (pm.cBarEta (Fintype.card ι) K * alphaSeq ω_shift ((t : ℤ) - 1)) +
        ‖errG P st‖ ^ 2 /
          (pm.cBarGamma (Fintype.card ι) * alphaSeq ω_shift ((t : ℤ) - 1)) := by rfl

end Papers.arxiv_2212_02376
