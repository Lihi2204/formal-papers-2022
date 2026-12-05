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

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Function.Floor

/-!
# Dynamic Boolean Random Environments: Stationarity, Reversibility, and Joint Measurability

This module formalizes the random environment setting of `arxiv-2210.10427`
(Section 2.1): Boolean spin configurations on `ℤ` indexed by discrete time `ℕ` or
continuous time `ℝ≥0`, together with space-time stationarity, time-reversibility, and a dyadic
right-limit reconstruction showing that every right-continuous, pointwise-measurable continuous-time
spin environment is jointly measurable.

## Main declarations

- `Papers.«arxiv-2210.10427».discreteEnvShift`,
  `Papers.«arxiv-2210.10427».discreteEnvRev`,
  `Papers.«arxiv-2210.10427».discreteEnvRestrict`: space-time shifts and finite-horizon time
  reversals/restrictions on discrete-time paths `ℕ → ℤ → Bool`.
- `Papers.«arxiv-2210.10427».IsStationaryDiscreteEnv`,
  `Papers.«arxiv-2210.10427».IsReversibleDiscreteEnv`: space-time stationarity and
  time-reversibility for discrete-time Boolean environments.
- `Papers.«arxiv-2210.10427».contEnvShift`,
  `Papers.«arxiv-2210.10427».contEnvRev`,
  `Papers.«arxiv-2210.10427».contEnvRestrict`: space-time shifts and finite-horizon time
  reversals/restrictions on continuous-time paths `ℝ≥0 → ℤ → Bool`.
- `Papers.«arxiv-2210.10427».IsStationaryContEnv`,
  `Papers.«arxiv-2210.10427».IsReversibleContEnv`: space-time stationarity and time-reversibility
  for continuous-time Boolean environments.
- `Papers.«arxiv-2210.10427».dyadicGrid`,
  `Papers.«arxiv-2210.10427».dyadicStrictAbove`,
  `Papers.«arxiv-2210.10427».evalDyadicLim`,
  `Papers.«arxiv-2210.10427».measurable_uncurry_of_isRightContinuous`: jointly measurable dyadic
  right-limit reconstruction on `ℝ≥0 × Ω`.

## Source correspondence

- `antisymmetry.tex`, Section 2.1 (L125–L137):
  - Stationarity (`\mathbb{L} = \mathbb{N}` and `\mathbb{L} = \mathbb{R}_+`):
    `Papers.«arxiv-2210.10427».IsStationaryDiscreteEnv`,
    `Papers.«arxiv-2210.10427».IsStationaryContEnv`.
  - Reversibility (`\mathbb{L} = \mathbb{N}` and `\mathbb{L} = \mathbb{R}_+`):
    `Papers.«arxiv-2210.10427».IsReversibleDiscreteEnv`,
    `Papers.«arxiv-2210.10427».IsReversibleContEnv`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-! ### Discrete-time environment shifts, reversals, stationarity, and reversibility -/

section DiscreteEnv

/-- Space-time shift on discrete-time spin paths `ℕ → ℤ → Bool`, sending `ζ` to
`s ↦ shiftConfig x (ζ (t + s))`. -/
def discreteEnvShift (t : ℕ) (x : ℤ) (ζ : ℕ → ℤ → Bool) : ℕ → ℤ → Bool :=
  fun s ↦ shiftConfig x (ζ (t + s))

/-- Definitional expansion of `discreteEnvShift`. -/
theorem discreteEnvShift_def (t : ℕ) (x : ℤ) (ζ : ℕ → ℤ → Bool) :
    discreteEnvShift t x ζ = fun s ↦ shiftConfig x (ζ (t + s)) := rfl

/-- Evaluation of `discreteEnvShift` at time `s`. -/
@[simp, grind =]
theorem discreteEnvShift_apply (t : ℕ) (x : ℤ) (ζ : ℕ → ℤ → Bool) (s : ℕ) :
    discreteEnvShift t x ζ s = shiftConfig x (ζ (t + s)) := rfl

/-- `discreteEnvShift` is measurable on `ℕ → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_discreteEnvShift (t : ℕ) (x : ℤ) :
    Measurable (discreteEnvShift t x) :=
  measurable_pi_iff.mpr fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply (t + s))

/-- Time reversal on discrete interval `[0, N]` for paths `ℕ → ℤ → Bool`, mapping `t` to
`ζ (N - t.1)`. -/
def discreteEnvRev (N : ℕ) (ζ : ℕ → ℤ → Bool) (t : Set.Icc (0 : ℕ) N) : ℤ → Bool :=
  ζ (N - t.1)

/-- Definitional expansion of `discreteEnvRev`. -/
theorem discreteEnvRev_def (N : ℕ) (ζ : ℕ → ℤ → Bool) :
    discreteEnvRev N ζ = fun t : Set.Icc (0 : ℕ) N ↦ ζ (N - t.1) := rfl

/-- Evaluation of `discreteEnvRev` at `t ∈ [0, N]`. -/
@[simp, grind =]
theorem discreteEnvRev_apply (N : ℕ) (ζ : ℕ → ℤ → Bool) (t : Set.Icc (0 : ℕ) N) :
    discreteEnvRev N ζ t = ζ (N - t.1) := rfl

/-- `discreteEnvRev N` is measurable on `ℕ → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_discreteEnvRev (N : ℕ) : Measurable (discreteEnvRev N) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (N - t.1)

/-- Restriction of a discrete-time spin path `ℕ → ℤ → Bool` to `[0, N]`. -/
def discreteEnvRestrict (N : ℕ) (ζ : ℕ → ℤ → Bool) (t : Set.Icc (0 : ℕ) N) : ℤ → Bool :=
  ζ t.1

/-- Definitional expansion of `discreteEnvRestrict`. -/
theorem discreteEnvRestrict_def (N : ℕ) (ζ : ℕ → ℤ → Bool) :
    discreteEnvRestrict N ζ = fun t : Set.Icc (0 : ℕ) N ↦ ζ t.1 := rfl

/-- Evaluation of `discreteEnvRestrict` at `t ∈ [0, N]`. -/
@[simp, grind =]
theorem discreteEnvRestrict_apply (N : ℕ) (ζ : ℕ → ℤ → Bool) (t : Set.Icc (0 : ℕ) N) :
    discreteEnvRestrict N ζ t = ζ t.1 := rfl

/-- `discreteEnvRestrict N` is measurable on `ℕ → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_discreteEnvRestrict (N : ℕ) : Measurable (discreteEnvRestrict N) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1

/-- Space-time stationarity of a discrete-time spin environment `η : ℕ → Ω → ℤ → Bool` under `P`:
for every `t : ℕ` and `x : ℤ`, `(η_{t+s}(x + ·))_{s ∈ ℕ} =^{(d)} (η_s(·))_{s ∈ ℕ}`. -/
def IsStationaryDiscreteEnv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) : Prop :=
  ∀ (t : ℕ) (x : ℤ),
    IdentDistrib (fun ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P

/-- Definitional expansion of `IsStationaryDiscreteEnv`. -/
theorem isStationaryDiscreteEnv_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) :
    IsStationaryDiscreteEnv P η =
      ∀ (t : ℕ) (x : ℤ),
        IdentDistrib (fun ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P := rfl

/-- Characterization of `IsStationaryDiscreteEnv`. -/
@[simp, grind =]
theorem isStationaryDiscreteEnv_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) :
    IsStationaryDiscreteEnv P η ↔
      ∀ (t : ℕ) (x : ℤ),
        IdentDistrib (fun ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P :=
  Iff.rfl

/-- Time-reversibility of a discrete-time spin environment `η : ℕ → Ω → ℤ → Bool` under `P`:
for every `N > 0`, `(η_{N-n})_{n ∈ [0, N]} =^{(d)} (η_n)_{n ∈ [0, N]}`. -/
def IsReversibleDiscreteEnv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) : Prop :=
  ∀ N : ℕ, 0 < N →
    IdentDistrib (fun ω ↦ discreteEnvRev N (fun s ↦ η s ω))
      (fun ω ↦ discreteEnvRestrict N (fun s ↦ η s ω)) P P

/-- Definitional expansion of `IsReversibleDiscreteEnv`. -/
theorem isReversibleDiscreteEnv_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) :
    IsReversibleDiscreteEnv P η =
      ∀ N : ℕ, 0 < N →
        IdentDistrib (fun ω ↦ discreteEnvRev N (fun s ↦ η s ω))
          (fun ω ↦ discreteEnvRestrict N (fun s ↦ η s ω)) P P := rfl

/-- Characterization of `IsReversibleDiscreteEnv`. -/
@[simp, grind =]
theorem isReversibleDiscreteEnv_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℕ → Ω → ℤ → Bool) :
    IsReversibleDiscreteEnv P η ↔
      ∀ N : ℕ, 0 < N →
        IdentDistrib (fun ω ↦ discreteEnvRev N (fun s ↦ η s ω))
          (fun ω ↦ discreteEnvRestrict N (fun s ↦ η s ω)) P P :=
  Iff.rfl

/-- Spatial translation invariance of a stationary discrete environment (`t = 0`). -/
theorem IsStationaryDiscreteEnv.identDistrib_shiftConfig {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ → Ω → ℤ → Bool} (hstat : IsStationaryDiscreteEnv P η) (x : ℤ) :
    IdentDistrib (fun ω s ↦ shiftConfig x (η s ω)) (fun ω s ↦ η s ω) P P := by
  simpa [discreteEnvShift_def] using hstat 0 x

/-- Finite-tuple form of discrete reversibility on `Fin (N + 1)` for all `N : ℕ` (including
`N = 0`). -/
theorem IsReversibleDiscreteEnv.identDistrib_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ → Ω → ℤ → Bool} (hmeas : ∀ t, Measurable (η t))
    (hrev : IsReversibleDiscreteEnv P η) (N : ℕ) :
    IdentDistrib (fun ω (t : Fin (N + 1)) ↦ η (N - t.1) ω)
      (fun ω (t : Fin (N + 1)) ↦ η t.1 ω) P P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have heq : (fun ω (t : Fin 1) ↦ η (0 - t.1) ω) = (fun ω (t : Fin 1) ↦ η t.1 ω) := by
      ext ω t x
      simp [Fin.eq_zero t]
    rw [heq]
    exact IdentDistrib.refl ((measurable_pi_iff.mpr fun t : Fin 1 ↦ hmeas t.1).aemeasurable)
  · let toIcc : Fin (N + 1) → Set.Icc (0 : ℕ) N :=
      fun t ↦ ⟨t.1, Nat.zero_le _, Nat.lt_succ_iff.mp t.isLt⟩
    let pick : (Set.Icc (0 : ℕ) N → ℤ → Bool) → (Fin (N + 1) → ℤ → Bool) :=
      fun ζ t ↦ ζ (toIcc t)
    have hpick : Measurable pick :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (toIcc t)
    simpa only [pick, Function.comp_def, discreteEnvRev_apply, discreteEnvRestrict_apply, toIcc]
      using (hrev N hN).comp hpick

end DiscreteEnv

/-! ### Continuous-time environment shifts, reversals, stationarity, and reversibility -/

section ContinuousEnv

/-- Space-time shift on continuous-time spin paths `ℝ≥0 → ℤ → Bool`, sending `ζ` to
`s ↦ shiftConfig x (ζ (t + s))`. -/
def contEnvShift (t : ℝ≥0) (x : ℤ) (ζ : ℝ≥0 → ℤ → Bool) : ℝ≥0 → ℤ → Bool :=
  fun s ↦ shiftConfig x (ζ (t + s))

/-- Definitional expansion of `contEnvShift`. -/
theorem contEnvShift_def (t : ℝ≥0) (x : ℤ) (ζ : ℝ≥0 → ℤ → Bool) :
    contEnvShift t x ζ = fun s ↦ shiftConfig x (ζ (t + s)) := rfl

/-- Evaluation of `contEnvShift` at time `s`. -/
@[simp, grind =]
theorem contEnvShift_apply (t : ℝ≥0) (x : ℤ) (ζ : ℝ≥0 → ℤ → Bool) (s : ℝ≥0) :
    contEnvShift t x ζ s = shiftConfig x (ζ (t + s)) := rfl

/-- `contEnvShift` is measurable on `ℝ≥0 → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_contEnvShift (t : ℝ≥0) (x : ℤ) :
    Measurable (contEnvShift t x) :=
  measurable_pi_iff.mpr fun s ↦ (measurable_shiftConfig x).comp (measurable_pi_apply (t + s))

/-- Time reversal on continuous interval `[0, T]` for paths `ℝ≥0 → ℤ → Bool`, mapping `t` to
`ζ (T - t.1)`. -/
def contEnvRev (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) (t : Set.Icc (0 : ℝ≥0) T) : ℤ → Bool :=
  ζ (T - t.1)

/-- Definitional expansion of `contEnvRev`. -/
theorem contEnvRev_def (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) :
    contEnvRev T ζ = fun t : Set.Icc (0 : ℝ≥0) T ↦ ζ (T - t.1) := rfl

/-- Evaluation of `contEnvRev` at `t ∈ [0, T]`. -/
@[simp, grind =]
theorem contEnvRev_apply (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) (t : Set.Icc (0 : ℝ≥0) T) :
    contEnvRev T ζ t = ζ (T - t.1) := rfl

/-- `contEnvRev T` is measurable on `ℝ≥0 → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_contEnvRev (T : ℝ≥0) : Measurable (contEnvRev T) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (T - t.1)

/-- Restriction of a continuous-time spin path `ℝ≥0 → ℤ → Bool` to `[0, T]`. -/
def contEnvRestrict (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) (t : Set.Icc (0 : ℝ≥0) T) : ℤ → Bool :=
  ζ t.1

/-- Definitional expansion of `contEnvRestrict`. -/
theorem contEnvRestrict_def (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) :
    contEnvRestrict T ζ = fun t : Set.Icc (0 : ℝ≥0) T ↦ ζ t.1 := rfl

/-- Evaluation of `contEnvRestrict` at `t ∈ [0, T]`. -/
@[simp, grind =]
theorem contEnvRestrict_apply (T : ℝ≥0) (ζ : ℝ≥0 → ℤ → Bool) (t : Set.Icc (0 : ℝ≥0) T) :
    contEnvRestrict T ζ t = ζ t.1 := rfl

/-- `contEnvRestrict T` is measurable on `ℝ≥0 → ℤ → Bool`. -/
@[fun_prop]
theorem measurable_contEnvRestrict (T : ℝ≥0) : Measurable (contEnvRestrict T) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1

/-- Space-time stationarity of a continuous-time spin environment `η : ℝ≥0 → Ω → ℤ → Bool` under
`P`: for every `t : ℝ≥0` and `x : ℤ`, `(η_{t+s}(x + ·))_{s ≥ 0} =^{(d)} (η_s(·))_{s ≥ 0}`. -/
def IsStationaryContEnv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) : Prop :=
  ∀ (t : ℝ≥0) (x : ℤ),
    IdentDistrib (fun ω ↦ contEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P

/-- Definitional expansion of `IsStationaryContEnv`. -/
theorem isStationaryContEnv_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) :
    IsStationaryContEnv P η =
      ∀ (t : ℝ≥0) (x : ℤ),
        IdentDistrib (fun ω ↦ contEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P := rfl

/-- Characterization of `IsStationaryContEnv`. -/
@[simp, grind =]
theorem isStationaryContEnv_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) :
    IsStationaryContEnv P η ↔
      ∀ (t : ℝ≥0) (x : ℤ),
        IdentDistrib (fun ω ↦ contEnvShift t x (fun s ↦ η s ω)) (fun ω s ↦ η s ω) P P :=
  Iff.rfl

/-- Time-reversibility of a continuous-time spin environment `η : ℝ≥0 → Ω → ℤ → Bool` under `P`:
for every `T > 0`, `(η_{T-t})_{t ∈ [0, T]} =^{(d)} (η_t)_{t ∈ [0, T]}`. -/
def IsReversibleContEnv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) : Prop :=
  ∀ T : ℝ≥0, 0 < T →
    IdentDistrib (fun ω ↦ contEnvRev T (fun s ↦ η s ω))
      (fun ω ↦ contEnvRestrict T (fun s ↦ η s ω)) P P

/-- Definitional expansion of `IsReversibleContEnv`. -/
theorem isReversibleContEnv_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) :
    IsReversibleContEnv P η =
      ∀ T : ℝ≥0, 0 < T →
        IdentDistrib (fun ω ↦ contEnvRev T (fun s ↦ η s ω))
          (fun ω ↦ contEnvRestrict T (fun s ↦ η s ω)) P P := rfl

/-- Characterization of `IsReversibleContEnv`. -/
@[simp, grind =]
theorem isReversibleContEnv_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℤ → Bool) :
    IsReversibleContEnv P η ↔
      ∀ T : ℝ≥0, 0 < T →
        IdentDistrib (fun ω ↦ contEnvRev T (fun s ↦ η s ω))
          (fun ω ↦ contEnvRestrict T (fun s ↦ η s ω)) P P :=
  Iff.rfl

end ContinuousEnv

/-! ### Dyadic right-limit reconstruction and joint measurability -/

section DyadicRightLimit

/-- Dyadic grid point `(k : ℝ≥0) / 2 ^ m` indexed by `(k, m) : ℕ × ℕ`. -/
noncomputable def dyadicGrid (p : ℕ × ℕ) : ℝ≥0 :=
  (p.1 : ℝ≥0) / 2 ^ p.2

/-- Definitional expansion of `dyadicGrid`. -/
theorem dyadicGrid_def (p : ℕ × ℕ) : dyadicGrid p = (p.1 : ℝ≥0) / 2 ^ p.2 := rfl

/-- Dyadic rational `(⌊t * 2^m⌋₊ + 1) / 2^m` strictly above `t : ℝ≥0`. -/
noncomputable def dyadicStrictAbove (m : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  dyadicGrid (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) + 1, m)

/-- Definitional expansion of `dyadicStrictAbove`. -/
theorem dyadicStrictAbove_def (m : ℕ) (t : ℝ≥0) :
    dyadicStrictAbove m t = dyadicGrid (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) + 1, m) := rfl

/-- Every `dyadicStrictAbove m t` is strictly greater than `t`. -/
theorem lt_dyadicStrictAbove (m : ℕ) (t : ℝ≥0) : t < dyadicStrictAbove m t := by
  rw [dyadicStrictAbove_def, dyadicGrid_def, ← NNReal.coe_lt_coe]
  push_cast
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [lt_div_iff₀ hpow]
  exact Nat.lt_floor_add_one _

/-- Upper bound `dyadicStrictAbove m t ≤ t + 1 / 2 ^ m`. -/
theorem dyadicStrictAbove_le (m : ℕ) (t : ℝ≥0) :
    dyadicStrictAbove m t ≤ t + (1 : ℝ≥0) / 2 ^ m := by
  rw [dyadicStrictAbove_def, dyadicGrid_def, ← NNReal.coe_le_coe]
  push_cast
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hfloor : (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ m :=
    Nat.floor_le (by positivity)
  calc
    ((Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) : ℝ) + 1) / (2 : ℝ) ^ m
        ≤ ((t : ℝ) * (2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m := by gcongr
    _ = (t : ℝ) + 1 / (2 : ℝ) ^ m := by
        rw [add_div, mul_div_cancel_right₀ _ hpow.ne']

/-- Reconstructs a right-continuous Boolean trajectory `t ↦ x ↦ Bool` from its values on
`dyadicGrid : ℕ × ℕ → ℝ≥0` by checking whether `g (⌊t * 2^m⌋₊ + 1, m) x` is eventually `true`. -/
noncomputable def evalDyadicLim (g : (ℕ × ℕ) → (ℤ → Bool)) (t : ℝ≥0) (x : ℤ) : Bool := by
  classical
  exact decide (∃ M : ℕ, ∀ m : ℕ, M ≤ m → g (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) + 1, m) x = true)

/-- Definitional expansion of `evalDyadicLim`. -/
theorem evalDyadicLim_def (g : (ℕ × ℕ) → (ℤ → Bool)) (t : ℝ≥0) (x : ℤ) :
    evalDyadicLim g t x =
      @decide (∃ M : ℕ, ∀ m : ℕ, M ≤ m → g (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) + 1, m) x = true)
        (Classical.propDecidable _) := rfl

/-- Characterization of `evalDyadicLim g t x = true`. -/
@[simp]
theorem evalDyadicLim_eq_true_iff (g : (ℕ × ℕ) → (ℤ → Bool)) (t : ℝ≥0) (x : ℤ) :
    evalDyadicLim g t x = true ↔
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → g (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) + 1, m) x = true := by
  classical
  simp only [evalDyadicLim_def, decide_eq_true_eq]

/-- On every right-continuous function `f : ℝ≥0 → ℤ → Bool`, `evalDyadicLim` of its restriction to
`dyadicGrid` recovers `f` everywhere. -/
theorem evalDyadicLim_dyadicGrid_of_isRightContinuous {f : ℝ≥0 → ℤ → Bool}
    (hf : IsRightContinuous f) (t : ℝ≥0) :
    evalDyadicLim (fun p ↦ f (dyadicGrid p)) t = f t := by
  ext x
  have hx : ContinuousWithinAt (fun s ↦ f s x) (Set.Ioi t) t := by
    have hpi := (continuousWithinAt_pi.mp (hf t)) x
    exact hpi
  have hev : ∀ᶠ s in 𝓝[>] t, f s x = f t x := hx (isOpen_discrete {f t x} |>.mem_nhds rfl)
  obtain ⟨δ, hδt, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hsub_pos : (0 : ℝ) < (δ : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hδt)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hsub_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hgrid : ∀ m : ℕ, M ≤ m → f (dyadicStrictAbove m t) x = f t x := by
    intro m hm
    refine hδ ⟨lt_dyadicStrictAbove m t, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    have hcoe : (dyadicStrictAbove m t : ℝ) < δ := by
      have h1 : (dyadicStrictAbove m t : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ m := by
        simpa [one_div, inv_pow] using NNReal.coe_le_coe.mpr (dyadicStrictAbove_le m t)
      linarith
    exact NNReal.coe_lt_coe.mp hcoe
  cases hval : f t x with
  | true =>
    rw [evalDyadicLim_eq_true_iff]
    exact ⟨M, fun m hm ↦ (hgrid m hm).trans hval⟩
  | false =>
    rw [Bool.eq_false_iff, ne_eq, evalDyadicLim_eq_true_iff]
    rintro ⟨K, hK⟩
    have hcontra := hK (max M K) (le_max_right M K)
    rw [← dyadicStrictAbove_def, hgrid (max M K) (le_max_left M K), hval] at hcontra
    exact Bool.false_ne_true hcontra

/-- Joint measurability of `evalDyadicLim` as a map `((ℕ × ℕ → ℤ → Bool) × ℝ≥0) → (ℤ → Bool)`. -/
@[fun_prop]
theorem measurable_evalDyadicLim :
    Measurable (fun p : ((ℕ × ℕ) → ℤ → Bool) × ℝ≥0 ↦ evalDyadicLim p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  have htrue : MeasurableSet
      {p : ((ℕ × ℕ) → ℤ → Bool) × ℝ≥0 | evalDyadicLim p.1 p.2 x = true} := by
    have hset : {p : ((ℕ × ℕ) → ℤ → Bool) × ℝ≥0 | evalDyadicLim p.1 p.2 x = true} =
        ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m), ⋃ k : ℕ,
          {p | Nat.floor ((p.2 : ℝ) * (2 : ℝ) ^ m) + 1 = k} ∩ {p | p.1 (k, m) x = true} := by
      ext p
      simp only [Set.mem_ofPred_eq, evalDyadicLim_eq_true_iff, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_inter_iff, exists_eq_left']
    rw [hset]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · have hm_idx : Measurable fun p : ((ℕ × ℕ) → ℤ → Bool) × ℝ≥0 ↦
          Nat.floor ((p.2 : ℝ) * (2 : ℝ) ^ m) + 1 :=
        ((measurable_coe_nnreal_real.comp measurable_snd).mul measurable_const).nat_floor.add
          measurable_const
      exact hm_idx (measurableSet_singleton k)
    · have hm_eval : Measurable fun p : ((ℕ × ℕ) → ℤ → Bool) × ℝ≥0 ↦ p.1 (k, m) x :=
        (measurable_pi_apply x).comp ((measurable_pi_apply (k, m)).comp measurable_fst)
      exact hm_eval (measurableSet_singleton true)
  refine measurable_to_countable' fun b ↦ ?_
  cases b with
  | true => exact htrue
  | false =>
    convert htrue.compl using 1
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Bool.eq_false_iff]

/-- Every pointwise-measurable, right-continuous spin environment `η : ℝ≥0 → Ω → ℤ → Bool` is
jointly measurable as `Function.uncurry η : ℝ≥0 × Ω → ℤ → Bool`. -/
theorem measurable_uncurry_of_isRightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {η : ℝ≥0 → Ω → ℤ → Bool} (hmeas : ∀ t, Measurable (η t))
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ η t ω)) :
    Measurable (Function.uncurry η) := by
  have heq : Function.uncurry η =
      fun p : ℝ≥0 × Ω ↦ evalDyadicLim (fun q ↦ η (dyadicGrid q) p.2) p.1 := by
    ext ⟨t, ω⟩ x
    change η t ω x = evalDyadicLim (fun q ↦ η (dyadicGrid q) ω) t x
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hrc ω) t]
  rw [heq]
  have hpair : Measurable fun p : ℝ≥0 × Ω ↦
      ((fun q ↦ η (dyadicGrid q) p.2), p.1) :=
    (measurable_pi_iff.mpr fun q ↦ (hmeas (dyadicGrid q)).comp measurable_snd).prodMk
      measurable_fst
  exact measurable_evalDyadicLim.comp hpair

end DyadicRightLimit

end Papers.arxiv_2210_10427
