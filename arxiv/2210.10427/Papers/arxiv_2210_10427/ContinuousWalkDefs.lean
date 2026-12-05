module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import Papers.arxiv_2210_10427.DiscreteWalk

import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Continuous-Time ε-Random Walk: Construction, Path Behavior, and Spatial Shift Invariance

This module sets up the continuous-time `ε`-random walk `(X^{x,ε}_t)_{t ≥ 0}` of
`arxiv-2210.10427` (Section 2.3) driven by a unit-rate Poisson point process
`(T_n)_{n ∈ ℕ}` and i.i.d. uniform `[0, 1]` coin flips `(U_n)_{n ∈ ℕ}` independent of a
right-continuous dynamic Boolean environment `η : ℝ≥0 → Ω → ℤ → Bool`, together with the
sampled discrete-time environment `\sigma_n = \eta_{T_n}`, the Poisson-renewal bridge, the
almost-sure càdlàg and jump characterization, and spatial shift invariance.

## Main declarations

- `Papers.«arxiv-2210.10427».poissonOccTime`,
  `Papers.«arxiv-2210.10427».sigmaEnv`: the `n`-th Poisson occurrence time `T_n` and the
  sampled discrete-time environment `\sigma_n = \eta_{T_n}`.
- `Papers.«arxiv-2210.10427».contWalkAtJump`,
  `Papers.«arxiv-2210.10427».contWalk`,
  `Papers.«arxiv-2210.10427».contJumpWalk`,
  `Papers.«arxiv-2210.10427».discreteWalkSingle`: the jump-indexed skeleton, the
  continuous-time `ε`-random walk `(X^{x,ε}_t)_{t ≥ 0}`, the jump-embedded walk
  `(0 ↦ x, n + 1 ↦ X^{x,ε}_{T_n})`, and the single-clock discrete `ε`-walk.
- `Papers.«arxiv-2210.10427».ae_poisson_renewal_bridge`,
  `Papers.«arxiv-2210.10427».ae_contWalk_path_properties`,
  `Papers.«arxiv-2210.10427».identDistrib_contWalk_sub`: Poisson-renewal bridge, almost-sure
  càdlàg and jump characterization (Section 2.3), and spatial shift invariance
  `(X^{x,ε}_t - x)_{t ≥ 0} =^{(d)} (X^{0,ε}_t)_{t ≥ 0}`.

## Source correspondence

- `antisymmetry.tex`:
  - Section 2.3 (L174–L180): `poissonOccTime`, `contWalkAtJump`, `contWalk`,
    `ae_contWalk_path_properties` (using the intended time condition `t ∉ {T_n}` at L177).
  - Section 4 (L243): `sigmaEnv`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Continuous-time definitions, measurability, and spatial shift invariance -/

section ContinuousWalkDefs

/-- The `n`-th Poisson occurrence time `T_n(ω) ∈ ℝ≥0` extracted from the random measure `M`. -/
noncomputable def poissonOccTime {Ω : Type*} (M : Ω → Measure ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ((M ω).occurrenceTime n).toNNReal

/-- Definitional expansion of `poissonOccTime`. -/
theorem poissonOccTime_def {Ω : Type*} (M : Ω → Measure ℝ≥0) (n : ℕ) (ω : Ω) :
    poissonOccTime M n ω = ((M ω).occurrenceTime n).toNNReal := rfl

/-- Measurability of `poissonOccTime M n` on `Ω`. -/
@[fun_prop]
theorem measurable_poissonOccTime {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℝ≥0}
    (hM : Measurable M) (n : ℕ) : Measurable (poissonOccTime M n) :=
  ((Measure.measurable_occurrenceTime n).comp hM).ennreal_toNNReal

/-- Sampled discrete-time spin environment `\sigma_n(ω) = \eta_{T_n(ω)}(ω)`. -/
noncomputable def sigmaEnv {Ω : Type*} (η : ℝ≥0 → Ω → ℤ → Bool) (M : Ω → Measure ℝ≥0)
    (n : ℕ) (ω : Ω) : ℤ → Bool :=
  η (poissonOccTime M n ω) ω

/-- Definitional expansion of `sigmaEnv`. -/
theorem sigmaEnv_def {Ω : Type*} (η : ℝ≥0 → Ω → ℤ → Bool) (M : Ω → Measure ℝ≥0)
    (n : ℕ) (ω : Ω) :
    sigmaEnv η M n ω = η (poissonOccTime M n ω) ω := rfl

/-- Measurability of `sigmaEnv η M n` when `η` is pointwise measurable and right-continuous. -/
@[fun_prop]
theorem measurable_sigmaEnv {Ω : Type*} [MeasurableSpace Ω] {η : ℝ≥0 → Ω → ℤ → Bool}
    {M : Ω → Measure ℝ≥0} (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω)) (hM : Measurable M) (n : ℕ) :
    Measurable (sigmaEnv η M n) :=
  (measurable_uncurry_of_isRightContinuous hη_meas hη_rc).comp
    ((measurable_poissonOccTime hM n).prodMk measurable_id)

/-- Jump-indexed skeleton of the continuous-time `ε`-random walk started at `x : ℤ`, updated at
each Poisson ring `T_n` using `U_n` and `\eta_{T_n}`. -/
noncomputable def contWalkAtJump {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) : ℕ → Ω → ℤ
  | 0, _ => x
  | n + 1, ω =>
      let y := contWalkAtJump ε η U M x n ω
      y + discreteDir ε (η (poissonOccTime M n ω) ω y) (U n ω)

/-- Definitional expansion of `contWalkAtJump`. -/
theorem contWalkAtJump_def {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) :
    contWalkAtJump ε η U M x = fun
      | 0, _ => x
      | n + 1, ω =>
          let y := contWalkAtJump ε η U M x n ω
          y + discreteDir ε (η (poissonOccTime M n ω) ω y) (U n ω) := by
  ext n ω
  cases n <;> rfl

/-- Initial value `X_0 = x` of `contWalkAtJump`. -/
@[simp, grind =]
theorem contWalkAtJump_zero {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (ω : Ω) :
    contWalkAtJump ε η U M x 0 ω = x := rfl

/-- One-step recursion of `contWalkAtJump`. -/
@[simp, grind =]
theorem contWalkAtJump_succ {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (n : ℕ) (ω : Ω) :
    contWalkAtJump ε η U M x (n + 1) ω =
      contWalkAtJump ε η U M x n ω +
        discreteDir ε (η (poissonOccTime M n ω) ω (contWalkAtJump ε η U M x n ω)) (U n ω) := rfl

/-- Continuous-time `ε`-random walk `(X^{x,ε}_t)_{t ≥ 0}` started at `x : ℤ`. -/
noncomputable def contWalk {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (t : ℝ≥0) (ω : Ω) : ℤ :=
  contWalkAtJump ε η U M x ⌊(M ω (Set.Ioc 0 t)).toNNReal⌋₊ ω

/-- Definitional expansion of `contWalk`. -/
theorem contWalk_def {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (t : ℝ≥0) (ω : Ω) :
    contWalk ε η U M x t ω =
      contWalkAtJump ε η U M x ⌊(M ω (Set.Ioc 0 t)).toNNReal⌋₊ ω := rfl

/-- Initial value `X^{x,ε}_0 = x` of `contWalk` for every sample point `ω`. -/
@[simp, grind =]
theorem contWalk_zero {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (ω : Ω) :
    contWalk ε η U M x 0 ω = x := by
  simp [contWalk_def]

/-- Repaired jump-embedded sequence `(0 ↦ X^{x,ε}_0, n + 1 ↦ X^{x,ε}_{T_n})` matching the
indexing of the discrete-time `ε`-walk on `\sigma_n = \eta_{T_n}`. -/
noncomputable def contJumpWalk {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) : ℕ → Ω → ℤ
  | 0, _ => x
  | n + 1, ω => contWalk ε η U M x (poissonOccTime M n ω) ω

/-- Definitional expansion of `contJumpWalk`. -/
theorem contJumpWalk_def {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) :
    contJumpWalk ε η U M x = fun
      | 0, _ => x
      | n + 1, ω => contWalk ε η U M x (poissonOccTime M n ω) ω := by
  ext n ω
  cases n <;> rfl

/-- Initial value of `contJumpWalk`. -/
@[simp, grind =]
theorem contJumpWalk_zero {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (ω : Ω) :
    contJumpWalk ε η U M x 0 ω = x := rfl

/-- Value of `contJumpWalk` at step `n + 1` equals `contWalk` at `T_n`. -/
@[simp, grind =]
theorem contJumpWalk_succ {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (n : ℕ) (ω : Ω) :
    contJumpWalk ε η U M x (n + 1) ω = contWalk ε η U M x (poissonOccTime M n ω) ω := rfl

/-- Single-clock discrete-time `ε`-random walk driven by one uniform `U_n` per time step `n`
(`discreteWalkSingle ε (sigmaEnv η M) U x = contWalkAtJump ε η U M x`). -/
noncomputable def discreteWalkSingle {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (x : ℤ) : ℕ → Ω → ℤ
  | 0, _ => x
  | n + 1, ω =>
      let y := discreteWalkSingle ε η U x n ω
      y + discreteDir ε (η n ω y) (U n ω)

/-- Definitional expansion of `discreteWalkSingle`. -/
theorem discreteWalkSingle_def {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (x : ℤ) :
    discreteWalkSingle ε η U x = fun
      | 0, _ => x
      | n + 1, ω =>
          let y := discreteWalkSingle ε η U x n ω
          y + discreteDir ε (η n ω y) (U n ω) := by
  ext n ω
  cases n <;> rfl

/-- Initial value of `discreteWalkSingle`. -/
@[simp, grind =]
theorem discreteWalkSingle_zero {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (x : ℤ) (ω : Ω) :
    discreteWalkSingle ε η U x 0 ω = x := rfl

/-- One-step recursion of `discreteWalkSingle`. -/
@[simp, grind =]
theorem discreteWalkSingle_succ {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    discreteWalkSingle ε η U x (n + 1) ω =
      discreteWalkSingle ε η U x n ω +
        discreteDir ε (η n ω (discreteWalkSingle ε η U x n ω)) (U n ω) := rfl

/-- `contWalkAtJump` is pointwise equal to `discreteWalkSingle` on `sigmaEnv`. -/
theorem contWalkAtJump_eq_discreteWalkSingle {Ω : Type*} (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool)
    (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (x : ℤ) (n : ℕ) (ω : Ω) :
    contWalkAtJump ε η U M x n ω = discreteWalkSingle ε (sigmaEnv η M) U x n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simp [contWalkAtJump_succ, discreteWalkSingle_succ, sigmaEnv_def, ih]

private lemma measurable_eval_int'' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {w : Ω → ℤ} {g : ℤ → Ω → α} (hw : Measurable w) (hg : ∀ y, Measurable (g y)) :
    Measurable fun ω ↦ g (w ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (w ω) ω) ⁻¹' s = ⋃ y : ℤ, w ⁻¹' {y} ∩ g y ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hw (measurableSet_singleton y)).inter (hg y hs)

private lemma measurable_eval_nat'' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : Ω → ℕ} {g : ℕ → Ω → α} (hk : Measurable k) (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω ↦ g (k ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (k ω) ω) ⁻¹' s = ⋃ n : ℕ, k ⁻¹' {n} ∩ g n ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

/-- Measurability of `discreteWalkSingle ε σ U x n`. -/
@[fun_prop]
theorem measurable_discreteWalkSingle {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {σ : ℕ → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ}
    (hσ : ∀ n, Measurable (σ n)) (hU : ∀ n, Measurable (U n)) (x : ℤ) (n : ℕ) :
    Measurable (discreteWalkSingle ε σ U x n) := by
  induction n with
  | zero =>
    rw [show discreteWalkSingle ε σ U x 0 = fun _ ↦ x from rfl]
    exact measurable_const
  | succ n ih =>
    rw [show discreteWalkSingle ε σ U x (n + 1) = fun ω ↦
        discreteWalkSingle ε σ U x n ω +
          discreteDir ε (σ n ω (discreteWalkSingle ε σ U x n ω)) (U n ω) from rfl]
    refine ih.add (measurable_eval_int'' ih
      (g := fun y ω ↦ discreteDir ε (σ n ω y) (U n ω)) fun y ↦ ?_)
    have hb : Measurable fun ω ↦ σ n ω y := (measurable_pi_apply y).comp (hσ n)
    exact (measurable_discreteDir_uncurry ε).comp (hb.prodMk (hU n))

/-- Measurability of `contWalkAtJump ε η U M x n`. -/
@[fun_prop]
theorem measurable_contWalkAtJump {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t)) (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU : ∀ n, Measurable (U n)) (hM : Measurable M) (x : ℤ) (n : ℕ) :
    Measurable (contWalkAtJump ε η U M x n) := by
  have heq : contWalkAtJump ε η U M x n = discreteWalkSingle ε (sigmaEnv η M) U x n := by
    ext ω
    exact contWalkAtJump_eq_discreteWalkSingle ε η U M x n ω
  rw [heq]
  exact measurable_discreteWalkSingle ε (measurable_sigmaEnv hη_meas hη_rc hM) hU x n

/-- Measurability of `contWalk ε η U M x t`. -/
@[fun_prop]
theorem measurable_contWalk {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t)) (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU : ∀ n, Measurable (U n)) (hM : Measurable M) (x : ℤ) (t : ℝ≥0) :
    Measurable (contWalk ε η U M x t) :=
  measurable_eval_nat''
    (((Measure.measurable_coe measurableSet_Ioc).comp hM).ennreal_toNNReal.nat_floor)
    (measurable_contWalkAtJump ε hη_meas hη_rc hU hM x)

private noncomputable def contWalkDet (ε : ℝ) (x : ℤ)
    (p : ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ))) (t : ℝ≥0) : ℤ :=
  walkOfArrows
    (fun y k ↦ discreteDir ε (evalDyadicLim p.1 ((p.2.1.occurrenceTime k).toNNReal) y) (p.2.2 k))
    x ⌊(p.2.1 (Set.Ioc 0 t)).toNNReal⌋₊

private lemma measurable_contWalkDet (ε : ℝ) (x : ℤ) : Measurable (contWalkDet ε x) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  dsimp only [contWalkDet]
  have hM0 : Measurable fun p : ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ)) ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hcnt : Measurable fun p : ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ)) ↦
      (p.2.1 (Set.Ioc 0 t)).toNNReal :=
    ((Measure.measurable_coe (s := Set.Ioc (0 : ℝ≥0) t) measurableSet_Ioc).comp
      hM0).ennreal_toNNReal
  have hc : Measurable fun p : ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ)) ↦
      ⌊(p.2.1 (Set.Ioc 0 t)).toNNReal⌋₊ :=
    hcnt.nat_floor
  refine measurable_eval_nat'' hc (g := fun n p ↦ walkOfArrows (fun y k ↦
      discreteDir ε (evalDyadicLim p.1 ((p.2.1.occurrenceTime k).toNNReal) y) (p.2.2 k)) x n)
    fun n ↦ ?_
  let σ : ℕ → (((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ))) → ℤ → Bool :=
    fun k p ↦ evalDyadicLim p.1 ((p.2.1.occurrenceTime k).toNNReal)
  let U : ℕ → (((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ))) → ℝ :=
    fun k p ↦ p.2.2 k
  have hσ : ∀ k, Measurable (σ k) := fun k ↦
    measurable_evalDyadicLim.comp (measurable_fst.prodMk
      ((Measure.measurable_occurrenceTime k).comp hM0 |>.ennreal_toNNReal))
  have hU : ∀ k, Measurable (U k) := fun k ↦ (measurable_pi_apply k).comp
    (measurable_snd.comp measurable_snd)
  have heq : (fun p : ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ)) ↦
      walkOfArrows (fun y k ↦ discreteDir ε (evalDyadicLim p.1
        ((p.2.1.occurrenceTime k).toNNReal) y) (p.2.2 k)) x n) =
      discreteWalkSingle ε σ U x n := by
    ext p
    induction n with
    | zero => rfl
    | succ k ih => simp [walkOfArrows_succ, discreteWalkSingle_succ, σ, U, ih]
  rw [heq]
  exact measurable_discreteWalkSingle ε hσ hU x n

private lemma contWalkDet_shift (ε : ℝ) (x : ℤ) (g : (ℕ × ℕ) → ℤ → Bool)
    (μ : Measure ℝ≥0) (u : ℕ → ℝ) (t : ℝ≥0) :
    contWalkDet ε 0 ((fun q ↦ shiftConfig x (g q)), (μ, u)) t =
      contWalkDet ε x (g, (μ, u)) t - x := by
  have heval (s : ℝ≥0) (z : ℤ) :
      evalDyadicLim (fun q ↦ shiftConfig x (g q)) s z = evalDyadicLim g s (z + x) := by
    rw [Bool.eq_iff_iff]
    simp only [evalDyadicLim_eq_true_iff, shiftConfig_apply]
  simp only [contWalkDet, heval]
  exact (walkOfArrows_shift (fun y k ↦
    discreteDir ε (evalDyadicLim g ((μ.occurrenceTime k).toNNReal) y) (u k))
    x ⌊(μ (Set.Ioc 0 t)).toNNReal⌋₊).symm

/-- **Spatial shift invariance of the continuous walk**: for every `x : ℤ`,
`(X^{x,ε}_t - x)_{t ≥ 0} =^{(d)} (X^{0,ε}_t)_{t ≥ 0}`. -/
theorem identDistrib_contWalk_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ}
    {M : Ω → Measure ℝ≥0} (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU_meas : ∀ n, Measurable (U n)) (hM_meas : Measurable M)
    (hη_stat : IsStationaryContEnv P η)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P)
    (hMη_indep : IndepFun M (fun ω t ↦ η t ω) P) (x : ℤ) :
    IdentDistrib (fun ω t ↦ contWalk ε η U M x t ω - x)
      (fun ω t ↦ contWalk ε η U M 0 t ω) P P := by
  let pickGrid : (ℝ≥0 → ℤ → Bool) → ((ℕ × ℕ) → ℤ → Bool) := fun ζ q ↦ ζ (dyadicGrid q)
  have hpickGrid : Measurable pickGrid :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (dyadicGrid q)
  have hη_dyad_id :
      IdentDistrib (fun ω q ↦ shiftConfig x (η (dyadicGrid q) ω))
        (fun ω q ↦ η (dyadicGrid q) ω) P P := by
    simpa only [pickGrid, Function.comp_def, contEnvShift_apply, zero_add] using
      (hη_stat 0 x).comp hpickGrid
  have hind_shiftM : IndepFun (fun ω q ↦ shiftConfig x (η (dyadicGrid q) ω)) M P := by
    let f : (ℝ≥0 → ℤ → Bool) → ((ℕ × ℕ) → ℤ → Bool) := fun ζ q ↦ shiftConfig x (ζ (dyadicGrid q))
    have hf : Measurable f :=
      measurable_pi_iff.mpr fun q ↦ (measurable_shiftConfig x).comp (measurable_pi_apply _)
    exact hMη_indep.symm.comp hf measurable_id
  have hind_origM : IndepFun (fun ω q ↦ η (dyadicGrid q) ω) M P :=
    hMη_indep.symm.comp hpickGrid measurable_id
  have hηM_id :
      IdentDistrib (fun ω ↦ ((fun q ↦ shiftConfig x (η (dyadicGrid q) ω)), M ω))
        (fun ω ↦ ((fun q ↦ η (dyadicGrid q) ω), M ω)) P P :=
    hη_dyad_id.prodMk (IdentDistrib.refl hM_meas.aemeasurable) hind_shiftM hind_origM
  let gShift : (Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool)) → ((ℕ × ℕ) → ℤ → Bool) × Measure ℝ≥0 :=
    fun p ↦ ((fun q ↦ shiftConfig x (p.2 (dyadicGrid q))), p.1)
  let gOrig : (Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool)) → ((ℕ × ℕ) → ℤ → Bool) × Measure ℝ≥0 :=
    fun p ↦ ((fun q ↦ p.2 (dyadicGrid q)), p.1)
  have hgShift : Measurable gShift :=
    (measurable_pi_iff.mpr fun q ↦ (measurable_shiftConfig x).comp
      ((measurable_pi_apply (dyadicGrid q)).comp measurable_snd)).prodMk measurable_fst
  have hgOrig : Measurable gOrig := (hpickGrid.comp measurable_snd).prodMk measurable_fst
  have hηMU_shift : IndepFun (fun ω ↦ ((fun q ↦ shiftConfig x (η (dyadicGrid q) ω)), M ω))
      (fun ω n ↦ U n ω) P :=
    hUMη_indep.symm.comp hgShift measurable_id
  have hηMU_orig : IndepFun (fun ω ↦ ((fun q ↦ η (dyadicGrid q) ω), M ω))
      (fun ω n ↦ U n ω) P :=
    hUMη_indep.symm.comp hgOrig measurable_id
  have hU_id : IdentDistrib (fun ω n ↦ U n ω) (fun ω n ↦ U n ω) P P :=
    IdentDistrib.refl (measurable_pi_iff.mpr hU_meas).aemeasurable
  have htriple :
      IdentDistrib
        (fun ω ↦ ((fun q ↦ shiftConfig x (η (dyadicGrid q) ω)), (M ω, fun n ↦ U n ω)))
        (fun ω ↦ ((fun q ↦ η (dyadicGrid q) ω), (M ω, fun n ↦ U n ω))) P P := by
    let swapR : (((ℕ × ℕ) → ℤ → Bool) × Measure ℝ≥0) × (ℕ → ℝ) →
        ((ℕ × ℕ) → ℤ → Bool) × (Measure ℝ≥0 × (ℕ → ℝ)) :=
      fun p ↦ (p.1.1, (p.1.2, p.2))
    have hswapR : Measurable swapR :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hηM_id.prodMk hU_id hηMU_shift hηMU_orig).comp hswapR
  have hcomp := htriple.comp (measurable_contWalkDet ε 0)
  have hleft :
      (contWalkDet ε 0 ∘
        fun ω ↦ ((fun q ↦ shiftConfig x (η (dyadicGrid q) ω)), (M ω, fun n ↦ U n ω))) =
      fun ω t ↦ contWalk ε η U M x t ω - x := by
    ext ω t
    simp only [Function.comp_apply, contWalkDet_shift]
    have hcont : contWalkDet ε x
        ((fun q ↦ η (dyadicGrid q) ω), (M ω, fun n ↦ U n ω)) t = contWalk ε η U M x t ω := by
      have hev (k : ℕ) :
          evalDyadicLim (fun q ↦ η (dyadicGrid q) ω) (poissonOccTime M k ω) =
            η (poissonOccTime M k ω) ω :=
        evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω) (poissonOccTime M k ω)
      have hwalk (n : ℕ) :
          walkOfArrows (fun y k ↦ discreteDir ε
            (evalDyadicLim (fun q ↦ η (dyadicGrid q) ω) ((M ω).occurrenceTime k).toNNReal y)
            (U k ω)) x n = contWalkAtJump ε η U M x n ω := by
        induction n with
        | zero => rfl
        | succ k ih =>
          rw [walkOfArrows_succ, contWalkAtJump_succ, ih]
          simp only [← poissonOccTime_def, hev]
      rw [contWalk_def]
      exact hwalk _
    rw [hcont]
  have hright :
      (contWalkDet ε 0 ∘
        fun ω ↦ ((fun q ↦ η (dyadicGrid q) ω), (M ω, fun n ↦ U n ω))) =
      fun ω t ↦ contWalk ε η U M 0 t ω := by
    ext ω t
    have hwalk (n : ℕ) :
        walkOfArrows (fun y k ↦ discreteDir ε
          (evalDyadicLim (fun q ↦ η (dyadicGrid q) ω) ((M ω).occurrenceTime k).toNNReal y)
          (U k ω)) 0 n = contWalkAtJump ε η U M 0 n ω := by
      induction n with
      | zero => rfl
      | succ k ih =>
        have hev : evalDyadicLim (fun q ↦ η (dyadicGrid q) ω) (poissonOccTime M k ω) =
            η (poissonOccTime M k ω) ω :=
          evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω) (poissonOccTime M k ω)
        rw [walkOfArrows_succ, contWalkAtJump_succ, ih]
        simp only [← poissonOccTime_def, hev]
    rw [contWalk_def]
    exact hwalk _
  simpa only [hleft, hright] using hcomp

end ContinuousWalkDefs

/-! ### Poisson-renewal pathwise bridge and continuous walk trajectory behavior -/

section PoissonPathProperties

private lemma isPoissonRandomMeasure_rate_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume) :
    IsPoissonRandomMeasure P M (ENNReal.ofReal 1 • nnvolume) := by
  simpa using hM

/-- Almost-sure exponential-renewal representation of a unit-rate Poisson point process `M`:
strictly positive inter-arrivals, nonexplosion of partial sums, identification of `poissonOccTime`
with shifted arrivals, and identification of the counting measure with `renewalCountNat`. -/
theorem ae_poisson_renewal_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume) :
    ∀ᵐ ω ∂P,
      (∀ n, 0 < (M ω).interarrivalTime n) ∧
      Tendsto (fun n ↦ arrival (fun k ω' ↦ (M ω').interarrivalTime k) n ω) atTop atTop ∧
      (∀ n, poissonOccTime M n ω =
        arrival (fun k ω' ↦ (M ω').interarrivalTime k) (n + 1) ω) ∧
      (∀ t : ℝ≥0, ⌊(M ω (Set.Ioc 0 t)).toNNReal⌋₊ =
        renewalCountNat (fun k ω' ↦ (M ω').interarrivalTime k) t ω) := by
  have hM1 := isPoissonRandomMeasure_rate_one hM
  have hind := hM1.iIndepFun_interarrivalTime zero_lt_one
  have hlaw : ∀ n, HasLaw (fun ω ↦ ((M ω).interarrivalTime n : ℝ)) (expMeasure (1 : ℝ≥0)) P :=
    fun n ↦ by simpa using hM1.hasLaw_coe_interarrivalTime zero_lt_one n
  have hpos_all : ∀ᵐ ω ∂P, ∀ n, 0 < (M ω).interarrivalTime n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hlaw n)] with ω hω
    exact_mod_cast hω
  have hlim := ae_tendsto_arrival_atTop_of_expMeasure hind hlaw
  have hrecon := hM1.ae_eq_renewalArrivalMeasure_interarrivalTime zero_lt_one
  have hioc := ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure hind hlaw
  filter_upwards [hpos_all, hlim, hrecon, hioc] with ω hpos hnonexp hm hk
  refine ⟨hpos, hnonexp, fun n ↦ ?_, fun t ↦ ?_⟩
  · simp [poissonOccTime_def, hm]
  · have hcount : M ω (Set.Ioc 0 t) =
        (renewalCountNat (fun k ω' ↦ (M ω').interarrivalTime k) t ω : ℝ≥0∞) := by
      rw [hm]
      exact hk t
    rw [hcount]
    simp

/-- **Almost-sure càdlàg path and jump behavior of `contWalk`**: for almost every `ω`, the clock
rings satisfy `0 < T_0 < T_1 < ... → ∞`, the walk stays constant at `x` on `[0, T_0)` and
constant on each `[T_n, T_{n+1})`, is locally constant outside `{T_n}`, has left-limit
`contWalkAtJump n` at `T_n` with exact jump to `contWalkAtJump (n + 1)` at `T_n`, and is
globally `IsCadlag`. -/
theorem ae_contWalk_path_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ) {M : Ω → Measure ℝ≥0}
    (hM : IsPoissonRandomMeasure P M nnvolume) (x : ℤ) :
    ∀ᵐ ω ∂P,
      0 < poissonOccTime M 0 ω ∧
      StrictMono (fun n ↦ poissonOccTime M n ω) ∧
      Tendsto (fun n ↦ poissonOccTime M n ω) atTop atTop ∧
      (∀ t < poissonOccTime M 0 ω, contWalk ε η U M x t ω = x) ∧
      (∀ n t, poissonOccTime M n ω ≤ t → t < poissonOccTime M (n + 1) ω →
        contWalk ε η U M x t ω = contWalkAtJump ε η U M x (n + 1) ω) ∧
      (∀ n, contJumpWalk ε η U M x n ω = contWalkAtJump ε η U M x n ω) ∧
      (∀ t, t ∉ Set.range (fun n ↦ poissonOccTime M n ω) →
        ∀ᶠ s in 𝓝 t, contWalk ε η U M x s ω = contWalk ε η U M x t ω) ∧
      (∀ n, Tendsto (fun s ↦ contWalk ε η U M x s ω) (𝓝[<] (poissonOccTime M n ω))
          (𝓝 (contWalkAtJump ε η U M x n ω)) ∧
        contWalk ε η U M x (poissonOccTime M n ω) ω =
          contWalkAtJump ε η U M x n ω +
            discreteDir ε (η (poissonOccTime M n ω) ω (contWalkAtJump ε η U M x n ω))
              (U n ω)) ∧
      IsCadlag (fun t ↦ contWalk ε η U M x t ω) := by
  filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨hpos, hnonexp, hocc, hcnt⟩
  let Δ : ℕ → Ω → ℝ≥0 := fun k ω' ↦ (M ω').interarrivalTime k
  have hT0 : 0 < poissonOccTime M 0 ω := by
    rw [hocc 0, arrival_succ, arrival_zero, zero_add]
    exact hpos 0
  have hstrict : StrictMono (fun n ↦ poissonOccTime M n ω) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [hocc n, hocc (n + 1)]
    conv_rhs => rw [arrival_succ]
    exact lt_add_of_pos_right _ (hpos (n + 1))
  have hlim : Tendsto (fun n ↦ poissonOccTime M n ω) atTop atTop :=
    (hnonexp.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ (hocc n).symm
  have hinit : ∀ t < poissonOccTime M 0 ω, contWalk ε η U M x t ω = x := by
    intro t ht
    rw [contWalk_def, hcnt t]
    have hzero : renewalCountNat Δ t ω = 0 :=
      (renewalCountNat_eq_iff hnonexp).mpr ⟨by simp, by simpa [hocc 0] using ht⟩
    rw [hzero, contWalkAtJump_zero]
  have hconst : ∀ n t, poissonOccTime M n ω ≤ t → t < poissonOccTime M (n + 1) ω →
      contWalk ε η U M x t ω = contWalkAtJump ε η U M x (n + 1) ω := by
    intro n t hle hlt
    rw [contWalk_def, hcnt t]
    have hn : renewalCountNat Δ t ω = n + 1 :=
      (renewalCountNat_eq_iff hnonexp).mpr
        ⟨by simpa [hocc n] using hle, by simpa [hocc (n + 1)] using hlt⟩
    rw [hn]
  have hjump : ∀ n, contJumpWalk ε η U M x n ω = contWalkAtJump ε η U M x n ω := by
    intro n
    cases n with
    | zero => rfl
    | succ n => exact hconst n _ le_rfl (hstrict (Nat.lt_succ_self n))
  have houtside : ∀ t, t ∉ Set.range (fun n ↦ poissonOccTime M n ω) →
      ∀ᶠ s in 𝓝 t, contWalk ε η U M x s ω = contWalk ε η U M x t ω := by
    intro t ht
    by_cases hlt0 : t < poissonOccTime M 0 ω
    · filter_upwards [Iio_mem_nhds hlt0] with s hs
      rw [hinit s hs, hinit t hlt0]
    · have hex : ∃ k, t < poissonOccTime M k ω := (hlim.eventually_gt_atTop t).exists
      classical
      let k := Nat.find hex
      have hk_spec : t < poissonOccTime M k ω := Nat.find_spec hex
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hlt0 (hk0 ▸ hk_spec)
      obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hlt_k : n < k := by rw [hn_eq]; exact Nat.lt_succ_self n
      have hle_n : poissonOccTime M n ω ≤ t := not_lt.mp (Nat.find_min hex hlt_k)
      have hlt_n : poissonOccTime M n ω < t := lt_of_le_of_ne hle_n (fun heq ↦ ht ⟨n, heq⟩)
      have hk_eq' : poissonOccTime M (n + 1) ω = poissonOccTime M k ω := by
        rw [show n + 1 = k from hn_eq.symm]
      filter_upwards [Ioo_mem_nhds hlt_n hk_spec] with s hs
      rw [hconst n s hs.1.le (hk_eq'.symm ▸ hs.2), hconst n t hle_n (hk_eq'.symm ▸ hk_spec)]
  have hat : ∀ n, Tendsto (fun s ↦ contWalk ε η U M x s ω) (𝓝[<] (poissonOccTime M n ω))
        (𝓝 (contWalkAtJump ε η U M x n ω)) ∧
      contWalk ε η U M x (poissonOccTime M n ω) ω =
        contWalkAtJump ε η U M x n ω +
          discreteDir ε (η (poissonOccTime M n ω) ω (contWalkAtJump ε η U M x n ω)) (U n ω) := by
    intro n
    constructor
    · have hprev_lt : arrival Δ n ω < poissonOccTime M n ω := by
        rw [hocc n, arrival_succ]
        exact lt_add_of_pos_right _ (hpos n)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT hprev_lt] with s hs
      have hcn : renewalCountNat Δ s ω = n :=
        (renewalCountNat_eq_iff hnonexp).mpr ⟨hs.1, by simpa [hocc n] using hs.2⟩
      rw [contWalk_def, hcnt s, hcn]
    · rw [hconst n _ le_rfl (hstrict (Nat.lt_succ_self n)), contWalkAtJump_succ]
  have hrc : IsRightContinuous (fun t ↦ contWalk ε η U M x t ω) := by
    intro t
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ s in 𝓝[>] t, renewalCountNat Δ s ω = renewalCountNat Δ t ω :=
      (eventually_renewalCountNat_eq_nhdsGE Δ t ω).filter_mono
        (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
    filter_upwards [hev] with s hs
    dsimp only [Δ] at hs
    rw [contWalk_def, contWalk_def, hcnt t, hcnt s, hs]
  have hleftlim : ∀ t, ∃ l, Tendsto (fun s ↦ contWalk ε η U M x s ω) (𝓝[<] t) (𝓝 l) := by
    intro t
    by_cases hmem : t ∈ Set.range (fun n ↦ poissonOccTime M n ω)
    · obtain ⟨n, rfl⟩ := hmem
      exact ⟨contWalkAtJump ε η U M x n ω, (hat n).1⟩
    · exact ⟨contWalk ε η U M x t ω, tendsto_const_nhds.congr'
        (((houtside t hmem).filter_mono nhdsWithin_le_nhds).mono fun _ hs ↦ hs.symm)⟩
  exact ⟨hT0, hstrict, hlim, hinit, hconst, hjump, houtside, hat, ⟨hrc, hleftlim⟩⟩

end PoissonPathProperties

end Papers.arxiv_2210_10427
