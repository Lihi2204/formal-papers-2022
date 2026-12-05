module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2208_08980.Defs

/-!
# Bounded Independent Identically Distributed Noise and Consecutive High-Noise Windows

This module formalizes the stochastic foundations for prediction-based control perturbed by
bounded additive i.i.d. noise from Section 2.4 of Elena Braverman and Alexandra Rodkina,
*Stabilizing multiple equilibria and cycles with noisy prediction-based control*
(`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`), under
standard Lean axioms:

1. **Bounded i.i.d. noise (`IsBoundedIIDNoise`)**: mutual independence, coordinatewise
   measurability, identical marginal distributions, uniform samplewise bound `|ξ n ω| ≤ 1`, and
   positive upper-endpoint mass `0 < P {ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1}` for every `ε > 0`,
   together with its bridge to `ProbabilityTheory.IsIIDSample`.
2. **Stochastically perturbed prediction-based control (`IsStochPBCSolution`, `stochPBCTraj`)**:
   solution predicate, recursive trajectory constructor, samplewise bridge to `IsPBCSolution` and
   `pbcTraj`, uniqueness from the initial state, time-shift invariance along deterministic and
   random moments, and coordinatewise as well as random-time measurability.
3. **Consecutive high-noise windows via disjoint-block Borel--Cantelli recurrence**: almost-sure
   infinitely-often appearance of arbitrarily long runs where `1 - ε < ξ (n + i) ω` (and
   `1 - ε ≤ ξ (n + i) ω`) for all `i ≤ J`, together with the existence of a random moment
   `N : Ω → ℕ` dominating any given moment `M : Ω → ℕ` (measurably whenever `M` is measurable)
   such that `P {ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} = 1` and
   `P {ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} = 1`.
4. **Canonical intended-domain Rademacher witness (`clampedRademacherSeq`)**: coordinatewise
   `[-1, 1]`-clamped sequence on `(ℕ → ℝ, rademacherProductMeasure)`, satisfying
   `IsBoundedIIDNoise` everywhere on `Ω = ℕ → ℝ` while charging both endpoints `-1` and `1` with
   probability `1 / 2`, paired with a comonotonic Rademacher counterexample showing that mutual
   independence is essential for high-noise window hitting.

## Main declarations

* `Papers.«arxiv-2208.08980».IsBoundedIIDNoise`,
  `Papers.«arxiv-2208.08980».IsBoundedIIDNoise.isIIDSample`:
  bounded i.i.d. noise predicate with positive mass near `1` and bridge to `IsIIDSample`.
* `Papers.«arxiv-2208.08980».IsStochPBCSolution`, `Papers.«arxiv-2208.08980».stochPBCTraj`,
  `Papers.«arxiv-2208.08980».IsStochPBCSolution.isPBCSolution_sample`:
  stochastically perturbed PBC recursion, trajectory API, and samplewise deterministic bridge.
* `Papers.«arxiv-2208.08980».IsBoundedIIDNoise.exists_random_moment_consecutive_gt`,
  `Papers.«arxiv-2208.08980».IsBoundedIIDNoise.exists_random_moment_consecutive_ge`,
  `Papers.«arxiv-2208.08980».IsBoundedIIDNoise.exists_moment_consecutive_gt`,
  `Papers.«arxiv-2208.08980».IsBoundedIIDNoise.exists_moment_consecutive_ge`:
  measurable and general random-moment consecutive high-noise window theorems.
* `Papers.«arxiv-2208.08980».rademacherProductMeasure`,
  `Papers.«arxiv-2208.08980».clampedRademacherSeq`,
  `Papers.«arxiv-2208.08980».isBoundedIIDNoise_clampedRademacherSeq`,
  `Papers.«arxiv-2208.08980».not_exists_moment_consecutive_ge_comonotonic_rademacher`:
  canonical intended-domain witness and independence sharpness counterexample.

## Source correspondence

- `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`),
  Section 2.4 (`\label{subsec:stoch}`, lines 462--507):
  - `\label{as:noise}` (lines 476--479): `IsBoundedIIDNoise`,
    `isBoundedIIDNoise_clampedRademacherSeq`.
  - `\eqref{eq:PBCstoch}` (lines 482--486): `IsStochPBCSolution`, `stochPBCTraj`.
  - `\label{lem:topor}` (lines 500--506): `IsBoundedIIDNoise.ae_forall_exists_consecutive_gt`,
    `IsBoundedIIDNoise.exists_random_moment_consecutive_ge`,
    `IsBoundedIIDNoise.exists_moment_consecutive_ge`.
-/

public section

namespace Papers.arxiv_2208_08980

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section BoundedIIDNoise

/-- A sequence of real-valued random variables `ξ : ℕ → Ω → ℝ` on `(Ω, P)` is **bounded i.i.d.
noise with upper-endpoint support at `1`** if `ξ` is mutually independent under `P`, every `ξ n`
is measurable and identically distributed with `ξ 0`, `|ξ n ω| ≤ 1` holds everywhere on `ℕ × Ω`,
and `0 < P {ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1}` holds for every `ε > 0`. -/
def IsBoundedIIDNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop :=
  iIndepFun ξ P ∧
    (∀ n : ℕ, Measurable (ξ n)) ∧
    (∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P P) ∧
    (∀ (n : ℕ) (ω : Ω), |ξ n ω| ≤ 1) ∧
    ∀ ε : ℝ, 0 < ε → 0 < P {ω : Ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1}

/-- Definitional unfolding of `IsBoundedIIDNoise`. -/
lemma isBoundedIIDNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ) :
    IsBoundedIIDNoise P ξ =
      (iIndepFun ξ P ∧
        (∀ n : ℕ, Measurable (ξ n)) ∧
        (∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P P) ∧
        (∀ (n : ℕ) (ω : Ω), |ξ n ω| ≤ 1) ∧
        ∀ ε : ℝ, 0 < ε → 0 < P {ω : Ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1}) := by rfl

@[simp, grind =]
lemma isBoundedIIDNoise_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ} :
    IsBoundedIIDNoise P ξ ↔
      iIndepFun ξ P ∧
        (∀ n : ℕ, Measurable (ξ n)) ∧
        (∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P P) ∧
        (∀ (n : ℕ) (ω : Ω), |ξ n ω| ≤ 1) ∧
        ∀ ε : ℝ, 0 < ε → 0 < P {ω : Ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1} := by rfl

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- Mutual independence projection from `IsBoundedIIDNoise`. -/
lemma IsBoundedIIDNoise.iIndepFun (hξ : IsBoundedIIDNoise P ξ) :
    ProbabilityTheory.iIndepFun ξ P :=
  (isBoundedIIDNoise_iff.mp hξ).1

/-- Any `IsBoundedIIDNoise` family forces the underlying measure `P` to be a probability measure. -/
theorem IsBoundedIIDNoise.isProbabilityMeasure (hξ : IsBoundedIIDNoise P ξ) :
    IsProbabilityMeasure P :=
  hξ.iIndepFun.isProbabilityMeasure

/-- Coordinatewise measurability projection from `IsBoundedIIDNoise`. -/
lemma IsBoundedIIDNoise.measurable (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) :
    Measurable (ξ n) :=
  (isBoundedIIDNoise_iff.mp hξ).2.1 n

/-- Coordinatewise `IdentDistrib` projection from `IsBoundedIIDNoise`. -/
lemma IsBoundedIIDNoise.identDistrib (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) :
    IdentDistrib (ξ n) (ξ 0) P P :=
  (isBoundedIIDNoise_iff.mp hξ).2.2.1 n

/-- Pushforward law equality `Measure.map (ξ n) P = Measure.map (ξ 0) P` for bounded i.i.d.
noise. -/
lemma IsBoundedIIDNoise.map_eq (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) :
    Measure.map (ξ n) P = Measure.map (ξ 0) P :=
  (hξ.identDistrib n).map_eq

/-- Uniform absolute-value bound `|ξ n ω| ≤ 1` from `IsBoundedIIDNoise`. -/
lemma IsBoundedIIDNoise.abs_le_one (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) (ω : Ω) :
    |ξ n ω| ≤ 1 :=
  (isBoundedIIDNoise_iff.mp hξ).2.2.2.1 n ω

/-- Lower bound `-1 ≤ ξ n ω` for bounded i.i.d. noise. -/
lemma IsBoundedIIDNoise.neg_one_le (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) (ω : Ω) :
    -1 ≤ ξ n ω :=
  (abs_le.mp (hξ.abs_le_one n ω)).1

/-- Upper bound `ξ n ω ≤ 1` for bounded i.i.d. noise. -/
lemma IsBoundedIIDNoise.le_one (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) (ω : Ω) :
    ξ n ω ≤ 1 :=
  (abs_le.mp (hξ.abs_le_one n ω)).2

/-- Every sample value `ξ n ω` of bounded i.i.d. noise belongs to `Set.Icc (-1) 1`. -/
lemma IsBoundedIIDNoise.mem_Icc (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) (ω : Ω) :
    ξ n ω ∈ Set.Icc (-1) 1 :=
  ⟨hξ.neg_one_le n ω, hξ.le_one n ω⟩

/-- Lower bound `α - ℓ ≤ α + ℓ * ξ n ω` on the additively perturbed control parameter whenever
`0 ≤ ℓ`. -/
lemma IsBoundedIIDNoise.sub_le_add_mul (hξ : IsBoundedIIDNoise P ξ) (α : ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (n : ℕ) (ω : Ω) :
    α - ℓ ≤ α + ℓ * ξ n ω := by
  have := mul_le_mul_of_nonneg_left (hξ.neg_one_le n ω) hℓ
  linarith

/-- Upper bound `α + ℓ * ξ n ω ≤ α + ℓ` on the additively perturbed control parameter whenever
`0 ≤ ℓ`. -/
lemma IsBoundedIIDNoise.add_mul_le_add (hξ : IsBoundedIIDNoise P ξ) (α : ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (n : ℕ) (ω : Ω) :
    α + ℓ * ξ n ω ≤ α + ℓ := by
  have := mul_le_mul_of_nonneg_left (hξ.le_one n ω) hℓ
  linarith

/-- Positive upper-endpoint mass at index `0`: `0 < P {ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1}` for every
`ε > 0`. -/
lemma IsBoundedIIDNoise.measure_Ioc_zero_pos (hξ : IsBoundedIIDNoise P ξ) {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω : Ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1} :=
  (isBoundedIIDNoise_iff.mp hξ).2.2.2.2 ε hε

/-- Positive upper-endpoint mass at arbitrary index `n`:
`0 < P {ω | ξ n ω ∈ Set.Ioc (1 - ε) 1}` for every `n : ℕ` and `ε > 0`. -/
theorem IsBoundedIIDNoise.measure_Ioc_pos (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    0 < P {ω : Ω | ξ n ω ∈ Set.Ioc (1 - ε) 1} := by
  have heq :
      P {ω : Ω | ξ n ω ∈ Set.Ioc (1 - ε) 1} = P {ω : Ω | ξ 0 ω ∈ Set.Ioc (1 - ε) 1} :=
    (hξ.identDistrib n).measure_mem_eq measurableSet_Ioc
  rw [heq]
  exact hξ.measure_Ioc_zero_pos hε

/-- Positive strict-exceedance mass `0 < P {ω | 1 - ε < ξ n ω}` at every index `n : ℕ` and
`ε > 0`. -/
theorem IsBoundedIIDNoise.measure_gt_pos (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    0 < P {ω : Ω | 1 - ε < ξ n ω} := by
  have hset : {ω : Ω | ξ n ω ∈ Set.Ioc (1 - ε) 1} = {ω : Ω | 1 - ε < ξ n ω} := by
    ext ω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hξ.le_one n ω⟩⟩
  rw [← hset]
  exact hξ.measure_Ioc_pos n hε

/-- Bridge from `IsBoundedIIDNoise` to `ProbabilityTheory.IsIIDSample` with common marginal law
`Measure.map (ξ 0) P`. -/
theorem IsBoundedIIDNoise.isIIDSample (hξ : IsBoundedIIDNoise P ξ) :
    IsIIDSample ξ (Measure.map (ξ 0) P) P :=
  isIIDSample_iff.mpr ⟨hξ.iIndepFun, hξ.measurable, hξ.map_eq⟩

end Projections

end BoundedIIDNoise

section StochPBC

/-- A sequence of state variables `x : ℕ → Ω → ℝ` is a solution of the **stochastically perturbed
prediction-based control difference equation** driven by map `g : ℝ → ℝ`, baseline control
parameter `α : ℝ`, noise amplitude `ℓ : ℝ`, and noise sequence `ξ : ℕ → Ω → ℝ` if
`x (n + 1) ω = g (x n ω) - (α + ℓ * ξ n ω) * (g (x n ω) - x n ω)` holds for all `n : ℕ` and
`ω : Ω`. -/
def IsStochPBCSolution {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ x : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω), x (n + 1) ω = g (x n ω) - (α + ℓ * ξ n ω) * (g (x n ω) - x n ω)

/-- Definitional unfolding of `IsStochPBCSolution`. -/
lemma isStochPBCSolution_def {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ x : ℕ → Ω → ℝ) :
    IsStochPBCSolution g α ℓ ξ x =
      ∀ (n : ℕ) (ω : Ω), x (n + 1) ω = g (x n ω) - (α + ℓ * ξ n ω) * (g (x n ω) - x n ω) := by rfl

@[simp, grind =]
lemma isStochPBCSolution_iff {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ} {ξ x : ℕ → Ω → ℝ} :
    IsStochPBCSolution g α ℓ ξ x ↔
      ∀ (n : ℕ) (ω : Ω), x (n + 1) ω = g (x n ω) - (α + ℓ * ξ n ω) * (g (x n ω) - x n ω) := by rfl

/-- Single-step evaluation of `IsStochPBCSolution`. -/
lemma IsStochPBCSolution.step {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsStochPBCSolution g α ℓ ξ x) (n : ℕ) (ω : Ω) :
    x (n + 1) ω = g (x n ω) - (α + ℓ * ξ n ω) * (g (x n ω) - x n ω) :=
  isStochPBCSolution_iff.mp hx n ω

/-- Samplewise bridge: along each sample `ω : Ω`, `x · ω` solves `IsPBCSolution` with control
sequence `n ↦ α + ℓ * ξ n ω`. -/
theorem IsStochPBCSolution.isPBCSolution_sample {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsStochPBCSolution g α ℓ ξ x) (ω : Ω) :
    IsPBCSolution g (fun n ↦ α + ℓ * ξ n ω) (fun n ↦ x n ω) :=
  isPBCSolution_iff.mpr fun n ↦ hx.step n ω

/-- Single-step evaluation via `pbcMap`. -/
lemma IsStochPBCSolution.step_eq_pbcMap {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsStochPBCSolution g α ℓ ξ x) (n : ℕ) (ω : Ω) :
    x (n + 1) ω = pbcMap g (α + ℓ * ξ n ω) (x n ω) :=
  (hx.isPBCSolution_sample ω).step_eq_pbcMap n

/-- Deterministic time-shift invariance of `IsStochPBCSolution`. -/
theorem IsStochPBCSolution.shift {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsStochPBCSolution g α ℓ ξ x) (k : ℕ) :
    IsStochPBCSolution g α ℓ (fun n ω ↦ ξ (k + n) ω) (fun n ω ↦ x (k + n) ω) :=
  isStochPBCSolution_iff.mpr fun n ω ↦ by
    simpa only [Nat.add_assoc] using hx.step (k + n) ω

/-- Pathwise random-moment shift invariance of `IsStochPBCSolution`: shifting both noise and state
by an arbitrary sample-dependent moment `N : Ω → ℕ` preserves the recursion. -/
theorem IsStochPBCSolution.shift_random {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ} {ξ x : ℕ → Ω → ℝ}
    (hx : IsStochPBCSolution g α ℓ ξ x) (N : Ω → ℕ) :
    IsStochPBCSolution g α ℓ (fun n ω ↦ ξ (N ω + n) ω) (fun n ω ↦ x (N ω + n) ω) :=
  isStochPBCSolution_iff.mpr fun n ω ↦ by
    simpa only [Nat.add_assoc] using hx.step (N ω + n) ω

/-- Trajectory of the stochastically perturbed prediction-based control difference equation
starting from deterministic initial state `x₀ : ℝ`. -/
def stochPBCTraj {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ) : ℕ → Ω → ℝ
  | 0, _ => x₀
  | n + 1, ω =>
    g (stochPBCTraj g α ℓ ξ x₀ n ω) -
      (α + ℓ * ξ n ω) * (g (stochPBCTraj g α ℓ ξ x₀ n ω) - stochPBCTraj g α ℓ ξ x₀ n ω)

@[simp, grind =]
lemma stochPBCTraj_zero {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) :
    stochPBCTraj g α ℓ ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
lemma stochPBCTraj_succ {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ) (n : ℕ)
    (ω : Ω) :
    stochPBCTraj g α ℓ ξ x₀ (n + 1) ω =
      g (stochPBCTraj g α ℓ ξ x₀ n ω) -
        (α + ℓ * ξ n ω) *
          (g (stochPBCTraj g α ℓ ξ x₀ n ω) - stochPBCTraj g α ℓ ξ x₀ n ω) := by rfl

/-- For every deterministic initial condition `x₀ : ℝ`, `stochPBCTraj g α ℓ ξ x₀` solves
`IsStochPBCSolution g α ℓ ξ`. -/
theorem isStochPBCSolution_stochPBCTraj {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ)
    (x₀ : ℝ) :
    IsStochPBCSolution g α ℓ ξ (stochPBCTraj g α ℓ ξ x₀) :=
  isStochPBCSolution_iff.mpr fun _ _ ↦ rfl

/-- Samplewise agreement between `stochPBCTraj` and `pbcTraj`. -/
theorem stochPBCTraj_eq_pbcTraj {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ)
    (n : ℕ) (ω : Ω) :
    stochPBCTraj g α ℓ ξ x₀ n ω = pbcTraj g (fun k ↦ α + ℓ * ξ k ω) x₀ n := by
  have h := ((isStochPBCSolution_stochPBCTraj g α ℓ ξ x₀).isPBCSolution_sample ω).eq_pbcTraj
  exact congrFun h n

/-- Pathwise uniqueness along a single sample `ω : Ω`: any solution `x` of `IsStochPBCSolution`
agrees at `(n, ω)` with `stochPBCTraj` started from `x 0 ω`. -/
theorem IsStochPBCSolution.apply_eq_stochPBCTraj {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ}
    {ξ x : ℕ → Ω → ℝ} (hx : IsStochPBCSolution g α ℓ ξ x) (n : ℕ) (ω : Ω) :
    x n ω = stochPBCTraj g α ℓ ξ (x 0 ω) n ω := by
  induction n with
  | zero => simp
  | succ n ih => simp [hx.step n ω, ih]

/-- Uniqueness of solutions to `IsStochPBCSolution` with deterministic initial condition
`∀ ω, x 0 ω = x₀`. -/
theorem IsStochPBCSolution.eq_stochPBCTraj_of_zero_eq {Ω : Type*} {g : ℝ → ℝ} {α ℓ : ℝ}
    {ξ x : ℕ → Ω → ℝ} {x₀ : ℝ} (hx : IsStochPBCSolution g α ℓ ξ x) (hx₀ : ∀ ω : Ω, x 0 ω = x₀) :
    x = stochPBCTraj g α ℓ ξ x₀ := by
  funext n ω
  rw [hx.apply_eq_stochPBCTraj n ω, hx₀ ω]

/-- Semigroup/cocycle property of `stochPBCTraj` across `k + n` steps. -/
theorem stochPBCTraj_add {Ω : Type*} (g : ℝ → ℝ) (α ℓ : ℝ) (ξ : ℕ → Ω → ℝ) (x₀ : ℝ) (k n : ℕ)
    (ω : Ω) :
    stochPBCTraj g α ℓ ξ x₀ (k + n) ω =
      stochPBCTraj g α ℓ (fun m ω' ↦ ξ (k + m) ω') (stochPBCTraj g α ℓ ξ x₀ k ω) n ω :=
  ((isStochPBCSolution_stochPBCTraj g α ℓ ξ x₀).shift k).apply_eq_stochPBCTraj n ω

/-- Coordinatewise measurability of `stochPBCTraj` at every step `n : ℕ` whenever `g` is
continuous and every noise coordinate `ξ k` is measurable. -/
theorem measurable_stochPBCTraj {Ω : Type*} [MeasurableSpace Ω] {g : ℝ → ℝ} (hg : Continuous g)
    (α ℓ : ℝ) {ξ : ℕ → Ω → ℝ} (hξ : ∀ n : ℕ, Measurable (ξ n)) (x₀ : ℝ) (n : ℕ) :
    Measurable (stochPBCTraj g α ℓ ξ x₀ n) := by
  induction n with
  | zero =>
    change Measurable fun _ : Ω ↦ x₀
    exact measurable_const
  | succ n ih =>
    have hgn : Measurable fun ω ↦ g (stochPBCTraj g α ℓ ξ x₀ n ω) := hg.measurable.comp ih
    have heq : stochPBCTraj g α ℓ ξ x₀ (n + 1) =
        fun ω ↦ g (stochPBCTraj g α ℓ ξ x₀ n ω) -
          (α + ℓ * ξ n ω) * (g (stochPBCTraj g α ℓ ξ x₀ n ω) - stochPBCTraj g α ℓ ξ x₀ n ω) :=
      funext (stochPBCTraj_succ g α ℓ ξ x₀ n)
    rw [heq]
    exact hgn.sub ((measurable_const.add (measurable_const.mul (hξ n))).mul (hgn.sub ih))

/-- Random-time measurability of `ω ↦ stochPBCTraj g α ℓ ξ x₀ (N ω) ω` for any measurable random
moment `N : Ω → ℕ`. -/
theorem measurable_stochPBCTraj_comp_nat {Ω : Type*} [MeasurableSpace Ω] {g : ℝ → ℝ}
    (hg : Continuous g) (α ℓ : ℝ) {ξ : ℕ → Ω → ℝ} (hξ : ∀ n : ℕ, Measurable (ξ n)) (x₀ : ℝ)
    {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω : Ω ↦ stochPBCTraj g α ℓ ξ x₀ (N ω) ω := by
  have hp : Measurable fun p : Ω × ℕ ↦ stochPBCTraj g α ℓ ξ x₀ p.2 p.1 :=
    measurable_from_prod_countable_left fun n ↦ measurable_stochPBCTraj hg α ℓ hξ x₀ n
  exact hp.comp (measurable_id.prodMk hN)

end StochPBC

section ConsecutiveHighNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- For any measurable random moment `N : Ω → ℕ`, the consecutive strict high-noise event
`{ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω}` is measurable. -/
theorem IsBoundedIIDNoise.measurableSet_consecutive_gt (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    (ε : ℝ) {N : Ω → ℕ} (hN : Measurable N) :
    MeasurableSet {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} := by
  have heq :
      {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} =
        ⋂ i ∈ Finset.range (J + 1),
          (fun ω : Ω ↦ ξ (N ω + i) ω) ⁻¹' Set.Ioi (1 - ε) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_preimage, Set.mem_Ioi]
  rw [heq]
  refine (Finset.range (J + 1)).measurableSet_biInter fun i _ ↦ ?_
  have hNi : Measurable fun ω : Ω ↦ N ω + i := hN.add_const i
  have hp : Measurable fun p : Ω × ℕ ↦ ξ p.2 p.1 :=
    measurable_from_prod_countable_left fun k ↦ hξ.measurable k
  exact (hp.comp (measurable_id.prodMk hNi)) measurableSet_Ioi

/-- For any measurable random moment `N : Ω → ℕ`, the consecutive closed high-noise event
`{ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω}` is measurable. -/
theorem IsBoundedIIDNoise.measurableSet_consecutive_ge (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    (ε : ℝ) {N : Ω → ℕ} (hN : Measurable N) :
    MeasurableSet {ω : Ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} := by
  have heq :
      {ω : Ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} =
        ⋂ i ∈ Finset.range (J + 1),
          (fun ω : Ω ↦ ξ (N ω + i) ω) ⁻¹' Set.Ici (1 - ε) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_preimage, Set.mem_Ici]
  rw [heq]
  refine (Finset.range (J + 1)).measurableSet_biInter fun i _ ↦ ?_
  have hNi : Measurable fun ω : Ω ↦ N ω + i := hN.add_const i
  have hp : Measurable fun p : Ω × ℕ ↦ ξ p.2 p.1 :=
    measurable_from_prod_countable_left fun k ↦ hξ.measurable k
  exact (hp.comp (measurable_id.prodMk hNi)) measurableSet_Ici

/-- Under bounded i.i.d. noise, for every fixed window parameter `J : ℕ` and tolerance `ε > 0`,
almost every sample path admits arbitrarily large starting indices `n ≥ m` followed by `J + 1`
consecutive values strictly above `1 - ε`. -/
theorem IsBoundedIIDNoise.ae_forall_exists_consecutive_gt (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n ≥ m, ∀ i ≤ J, 1 - ε < ξ (n + i) ω := by
  let ν : Measure ℝ := Measure.map (ξ 0) P
  have hiid : IsIIDSample ξ ν P := hξ.isIIDSample
  have : IsProbabilityMeasure ν := hiid.isProbabilityMeasure_right
  let U : Set (Fin (J + 1) → ℝ) := Set.univ.pi fun _ : Fin (J + 1) ↦ Set.Ioc (1 - ε) 1
  have hs : ∀ r : ℕ, r * (J + 1) + (J + 1) ≤ (r + 1) * (J + 1) :=
    fun r ↦ le_of_eq (Nat.succ_mul r (J + 1)).symm
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hν_pos : ν (Set.Ioc (1 - ε) 1) ≠ 0 := by
    rw [Measure.map_apply (hξ.measurable 0) measurableSet_Ioc]
    exact (hξ.measure_Ioc_zero_pos hε).ne'
  have hpos : Measure.pi (Function.const (Fin (J + 1)) ν) U ≠ 0 := by
    change (Measure.pi fun _ : Fin (J + 1) ↦ ν) U ≠ 0
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hν_pos
  filter_upwards [hiid.ae_frequently_blockSample_mem hs hU hpos] with ω hfreq m
  obtain ⟨r, hrm, hrU⟩ := frequently_atTop.mp hfreq m
  refine ⟨r * (J + 1), ?_, fun i hi ↦ ?_⟩
  · calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ r * (J + 1) := Nat.mul_le_mul hrm (Nat.succ_pos J)
  · have hmem := hrU ⟨i, Nat.lt_succ_of_le hi⟩ trivial
    simpa only [blockSample_apply] using hmem.1

/-- Non-strict counterpart of `IsBoundedIIDNoise.ae_forall_exists_consecutive_gt`: almost surely,
for every `m : ℕ` there exists `n ≥ m` such that `1 - ε ≤ ξ (n + i) ω` for all `i ≤ J`. -/
theorem IsBoundedIIDNoise.ae_forall_exists_consecutive_ge (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n ≥ m, ∀ i ≤ J, 1 - ε ≤ ξ (n + i) ω := by
  filter_upwards [hξ.ae_forall_exists_consecutive_gt J hε] with ω hω m
  obtain ⟨n, hnm, hgt⟩ := hω m
  exact ⟨n, hnm, fun i hi ↦ (hgt i hi).le⟩

/-- Simultaneous almost-sure recurrence of strict high-noise runs across all window lengths `J : ℕ`
and starting thresholds `m : ℕ`. -/
theorem IsBoundedIIDNoise.ae_forall_length_exists_consecutive_gt (hξ : IsBoundedIIDNoise P ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ (J m : ℕ), ∃ n ≥ m, ∀ i ≤ J, 1 - ε < ξ (n + i) ω :=
  ae_all_iff.mpr fun J ↦ hξ.ae_forall_exists_consecutive_gt J hε

/-- Simultaneous almost-sure recurrence of non-strict high-noise runs across all window lengths
`J : ℕ` and starting thresholds `m : ℕ`. -/
theorem IsBoundedIIDNoise.ae_forall_length_exists_consecutive_ge (hξ : IsBoundedIIDNoise P ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ (J m : ℕ), ∃ n ≥ m, ∀ i ≤ J, 1 - ε ≤ ξ (n + i) ω :=
  ae_all_iff.mpr fun J ↦ hξ.ae_forall_exists_consecutive_ge J hε

section WithProbMeasure

variable [IsProbabilityMeasure P]

/-- Strict-inequality measurable random-moment theorem for bounded i.i.d. noise: for every
deterministic run parameter `J : ℕ`, tolerance `ε > 0`, and measurable random moment `M : Ω → ℕ`,
there exists a measurable random moment `N : Ω → ℕ` with `∀ ω, M ω ≤ N ω` and
`P {ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} = 1`. -/
theorem IsBoundedIIDNoise.exists_random_moment_consecutive_gt (hξ : IsBoundedIIDNoise P ξ)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) (M : Ω → ℕ) (hM : Measurable M) :
    ∃ N : Ω → ℕ, Measurable N ∧ (∀ ω : Ω, M ω ≤ N ω) ∧
      P {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} = 1 := by
  classical
  let S : ℕ → Set Ω := fun k ↦
    {ω : Ω | M ω ≤ k} ∩ ⋂ i ∈ Finset.range (J + 1), {ω : Ω | 1 - ε < ξ (k + i) ω}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    (hM measurableSet_Iic).inter
      ((Finset.range (J + 1)).measurableSet_biInter fun i _ ↦
        (hξ.measurable (k + i)) measurableSet_Ioi)
  let E : Set Ω := ⋃ k : ℕ, S k
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion hS_meas
  let N : Ω → ℕ := fun ω ↦ if h : ω ∈ E then Nat.find (Set.mem_iUnion.mp h) else M ω
  have hN_meas : Measurable N := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre :
        N ⁻¹' {k} = (Eᶜ ∩ M ⁻¹' {k}) ∪ (S k \ ⋃ j ∈ Finset.range k, S j) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
      by_cases hω : ω ∈ E
      · have hex : ∃ m : ℕ, ω ∈ S m := Set.mem_iUnion.mp hω
        have hNω : N ω = Nat.find hex := by simp [N, hω]
        rw [hNω, Nat.find_eq_iff]
        exact ⟨fun ⟨hk, hlt⟩ ↦ Or.inr ⟨hk, fun j hj ↦ hlt j hj⟩,
          fun h ↦ h.elim (fun ⟨hnE, _⟩ ↦ absurd hω hnE) fun ⟨hk, hlt⟩ ↦ ⟨hk, hlt⟩⟩
      · have hNω : N ω = M ω := by simp [N, hω]
        rw [hNω]
        refine ⟨fun hMk ↦ Or.inl ⟨hω, hMk⟩, fun h ↦ h.elim (fun ⟨_, hMk⟩ ↦ hMk) ?_⟩
        rintro ⟨hk, _⟩
        exact absurd (Set.mem_iUnion.mpr ⟨k, hk⟩) hω
    rw [hpre]
    exact (hE_meas.compl.inter (hM (measurableSet_singleton k))).union
      ((hS_meas k).diff ((Finset.range k).measurableSet_biUnion fun j _ ↦ hS_meas j))
  have hM_le : ∀ ω : Ω, M ω ≤ N ω := by
    intro ω
    by_cases hω : ω ∈ E
    · have hex : ∃ m : ℕ, ω ∈ S m := Set.mem_iUnion.mp hω
      have hspec : ω ∈ S (Nat.find hex) := Nat.find_spec hex
      have hNω : N ω = Nat.find hex := by simp [N, hω]
      rw [hNω]
      exact hspec.1
    · simp [N, hω]
  have hae : ∀ᵐ ω ∂P, ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω := by
    filter_upwards [hξ.ae_forall_exists_consecutive_gt J hε] with ω hω
    obtain ⟨k, hMk, hk⟩ := hω (M ω)
    have hmemS : ω ∈ S k :=
      ⟨hMk, Set.mem_iInter₂.mpr fun i hi ↦ hk i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
    have hωE : ω ∈ E := Set.mem_iUnion.mpr ⟨k, hmemS⟩
    have hex : ∃ m : ℕ, ω ∈ S m := Set.mem_iUnion.mp hωE
    have hspec : ω ∈ S (Nat.find hex) := Nat.find_spec hex
    have hNω : N ω = Nat.find hex := by simp [N, hωE]
    intro i hi
    have hi_range : i ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hgt : 1 - ε < ξ (Nat.find hex + i) ω := Set.mem_iInter₂.mp hspec.2 i hi_range
    rwa [hNω]
  have hprob : P {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} = 1 :=
    (mem_ae_iff_prob_eq_one (hξ.measurableSet_consecutive_gt J ε hN_meas)).mp hae
  exact ⟨N, hN_meas, hM_le, hprob⟩

/-- Non-strict measurable random-moment theorem for bounded i.i.d. noise: for every deterministic
run parameter `J : ℕ`, tolerance `ε > 0`, and measurable random moment `M : Ω → ℕ`, there exists a
measurable random moment `N : Ω → ℕ` with `∀ ω, M ω ≤ N ω` and
`P {ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} = 1`. -/
theorem IsBoundedIIDNoise.exists_random_moment_consecutive_ge (hξ : IsBoundedIIDNoise P ξ)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) (M : Ω → ℕ) (hM : Measurable M) :
    ∃ N : Ω → ℕ, Measurable N ∧ (∀ ω : Ω, M ω ≤ N ω) ∧
      P {ω : Ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} = 1 := by
  obtain ⟨N, hN_meas, hM_le, hprob_gt⟩ := hξ.exists_random_moment_consecutive_gt J hε M hM
  refine ⟨N, hN_meas, hM_le, le_antisymm prob_le_one ?_⟩
  rw [← hprob_gt]
  exact measure_mono fun ω hω i hi ↦ (hω i hi).le

/-- Strict-inequality random-moment theorem without measurability assumptions on `M : Ω → ℕ`. -/
theorem IsBoundedIIDNoise.exists_moment_consecutive_gt (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    {ε : ℝ} (hε : 0 < ε) (M : Ω → ℕ) :
    ∃ N : Ω → ℕ, (∀ ω : Ω, M ω ≤ N ω) ∧
      P {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} = 1 := by
  classical
  let A : Set Ω := {ω : Ω | ∀ m : ℕ, ∃ n ≥ m, ∀ i ≤ J, 1 - ε < ξ (n + i) ω}
  have hA_eq :
      A = ⋂ m : ℕ, ⋃ k : ℕ,
        ⋂ i ∈ Finset.range (J + 1), {ω : Ω | 1 - ε < ξ (m + k + i) ω} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff]
    refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
    · obtain ⟨n, hmn, hn⟩ := h m
      exact ⟨n - m, fun i hi ↦ by simpa only [Nat.add_sub_of_le hmn] using hn i hi⟩
    · obtain ⟨k, hk⟩ := h m
      exact ⟨m + k, Nat.le_add_right m k, hk⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
      (Finset.range (J + 1)).measurableSet_biInter fun i _ ↦
        (hξ.measurable (m + k + i)) measurableSet_Ioi
  have hA_prob : P A = 1 :=
    (mem_ae_iff_prob_eq_one hA_meas).mp (hξ.ae_forall_exists_consecutive_gt J hε)
  let N : Ω → ℕ := fun ω ↦
    if h : ∃ n ≥ M ω, ∀ i ≤ J, 1 - ε < ξ (n + i) ω then Classical.choose h else M ω
  have hM_le : ∀ ω : Ω, M ω ≤ N ω := by
    intro ω
    by_cases h : ∃ n ≥ M ω, ∀ i ≤ J, 1 - ε < ξ (n + i) ω
    · have hNω : N ω = Classical.choose h := by simp [N, h]
      rw [hNω]
      exact (Classical.choose_spec h).1
    · simp [N, h]
  have hsub : A ⊆ {ω : Ω | ∀ i ≤ J, 1 - ε < ξ (N ω + i) ω} := by
    intro ω hω i hi
    have h : ∃ n ≥ M ω, ∀ j ≤ J, 1 - ε < ξ (n + j) ω := hω (M ω)
    have hNω : N ω = Classical.choose h := by simp [N, h]
    change 1 - ε < ξ (N ω + i) ω
    rw [hNω]
    exact (Classical.choose_spec h).2 i hi
  exact ⟨N, hM_le, le_antisymm prob_le_one (hA_prob ▸ measure_mono hsub)⟩

/-- Non-strict random-moment theorem without measurability assumptions on `M : Ω → ℕ`. -/
theorem IsBoundedIIDNoise.exists_moment_consecutive_ge (hξ : IsBoundedIIDNoise P ξ) (J : ℕ)
    {ε : ℝ} (hε : 0 < ε) (M : Ω → ℕ) :
    ∃ N : Ω → ℕ, (∀ ω : Ω, M ω ≤ N ω) ∧
      P {ω : Ω | ∀ i ≤ J, 1 - ε ≤ ξ (N ω + i) ω} = 1 := by
  obtain ⟨N, hM_le, hprob_gt⟩ := hξ.exists_moment_consecutive_gt J hε M
  refine ⟨N, hM_le, le_antisymm prob_le_one ?_⟩
  rw [← hprob_gt]
  exact measure_mono fun ω hω i hi ↦ (hω i hi).le

end WithProbMeasure

end ConsecutiveHighNoise

section ClampedRademacherWitness

/-- Continuous clamping map onto `[-1, 1]`, defined by `clampUnit t = max (-1) (min 1 t)`. -/
def clampUnit (t : ℝ) : ℝ :=
  max (-1) (min 1 t)

/-- Unapplied definitional unfolding of `clampUnit`. -/
lemma clampUnit_def : clampUnit = fun t ↦ max (-1) (min 1 t) := by rfl

@[simp, grind =]
lemma clampUnit_apply (t : ℝ) : clampUnit t = max (-1) (min 1 t) := by rfl

/-- Continuity of `clampUnit`. -/
theorem continuous_clampUnit : Continuous clampUnit := by
  rw [clampUnit_def]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Borel measurability of `clampUnit`. -/
theorem measurable_clampUnit : Measurable clampUnit :=
  continuous_clampUnit.measurable

/-- Lower bound `-1 ≤ clampUnit t` for every `t : ℝ`. -/
theorem neg_one_le_clampUnit (t : ℝ) : -1 ≤ clampUnit t := by
  rw [clampUnit_apply]
  exact le_max_left (-1) (min 1 t)

/-- Upper bound `clampUnit t ≤ 1` for every `t : ℝ`. -/
theorem clampUnit_le_one (t : ℝ) : clampUnit t ≤ 1 := by
  rw [clampUnit_apply]
  exact max_le (by norm_num) (min_le_left 1 t)

/-- Absolute-value bound `|clampUnit t| ≤ 1` for every `t : ℝ`. -/
theorem abs_clampUnit_le_one (t : ℝ) : |clampUnit t| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_clampUnit t, clampUnit_le_one t⟩

/-- `clampUnit` fixes every point in `[-1, 1]`. -/
theorem clampUnit_eq_self {t : ℝ} (hneg : -1 ≤ t) (hone : t ≤ 1) : clampUnit t = t := by
  rw [clampUnit_apply, min_eq_right hone, max_eq_right hneg]

/-- `clampUnit 1 = 1`. -/
theorem clampUnit_one : clampUnit 1 = 1 :=
  clampUnit_eq_self (by norm_num) le_rfl

/-- `clampUnit (-1) = -1`. -/
theorem clampUnit_neg_one : clampUnit (-1) = -1 :=
  clampUnit_eq_self le_rfl (by norm_num)

/-- Pushforward of `TauCeti.Probability.rademacherMeasure` under `clampUnit` equals
`rademacherMeasure`. -/
theorem map_clampUnit_rademacherMeasure :
    Measure.map clampUnit TauCeti.Probability.rademacherMeasure =
      TauCeti.Probability.rademacherMeasure := by
  rw [TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_add _ _ measurable_clampUnit,
    Measure.map_smul _ measurable_clampUnit.aemeasurable,
    Measure.map_smul _ measurable_clampUnit.aemeasurable]
  simp [measurable_clampUnit]

/-- Canonical infinite-product Rademacher probability measure on `ℕ → ℝ`. -/
noncomputable def rademacherProductMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)

/-- Definitional unfolding of `rademacherProductMeasure`. -/
lemma rademacherProductMeasure_def :
    rademacherProductMeasure =
      Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure) := by rfl

/-- `rademacherProductMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureRademacherProductMeasure :
    IsProbabilityMeasure rademacherProductMeasure := by
  rw [rademacherProductMeasure_def]
  exact isIIDSample_eval_rademacherMeasure.isProbabilityMeasure_left

/-- Coordinatewise `[-1, 1]`-clamped noise sequence on `ℕ → ℝ`, sending `(n, ω)` to
`clampUnit (ω n)`. -/
def clampedRademacherSeq (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  clampUnit (ω n)

/-- Unapplied definitional unfolding of `clampedRademacherSeq`. -/
lemma clampedRademacherSeq_def :
    clampedRademacherSeq = fun (n : ℕ) (ω : ℕ → ℝ) ↦ clampUnit (ω n) := by rfl

@[simp, grind =]
lemma clampedRademacherSeq_apply (n : ℕ) (ω : ℕ → ℝ) :
    clampedRademacherSeq n ω = clampUnit (ω n) := by rfl

/-- `clampedRademacherSeq` is an `IsIIDSample` family under `rademacherProductMeasure` with common
marginal law `TauCeti.Probability.rademacherMeasure`. -/
theorem isIIDSample_clampedRademacherSeq :
    IsIIDSample clampedRademacherSeq TauCeti.Probability.rademacherMeasure
      rademacherProductMeasure := by
  rw [clampedRademacherSeq_def, rademacherProductMeasure_def]
  have hiid :
      IsIIDSample (fun n ↦ clampUnit ∘ fun ω : ℕ → ℝ ↦ ω n)
        (Measure.map clampUnit TauCeti.Probability.rademacherMeasure)
        (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) :=
    isIIDSample_eval_rademacherMeasure.comp_measurable measurable_clampUnit
  rwa [map_clampUnit_rademacherMeasure] at hiid

/-- Each coordinate `clampedRademacherSeq n` takes the value `1` with probability `1 / 2` under
`rademacherProductMeasure`. -/
theorem rademacherProductMeasure_clampedRademacherSeq_eq_one (n : ℕ) :
    rademacherProductMeasure {ω : ℕ → ℝ | clampedRademacherSeq n ω = 1} = 1 / 2 := by
  have hpre :
      {ω : ℕ → ℝ | clampedRademacherSeq n ω = 1} = clampedRademacherSeq n ⁻¹' {(1 : ℝ)} := by rfl
  rw [hpre, ← Measure.map_apply (isIIDSample_clampedRademacherSeq.measurable n)
      (measurableSet_singleton 1), isIIDSample_clampedRademacherSeq.map_eq n]
  simp [TauCeti.Probability.rademacherMeasure_singleton]

/-- Each coordinate `clampedRademacherSeq n` takes the value `-1` with probability `1 / 2` under
`rademacherProductMeasure`. -/
theorem rademacherProductMeasure_clampedRademacherSeq_eq_neg_one (n : ℕ) :
    rademacherProductMeasure {ω : ℕ → ℝ | clampedRademacherSeq n ω = -1} = 1 / 2 := by
  have hpre :
      {ω : ℕ → ℝ | clampedRademacherSeq n ω = -1} = clampedRademacherSeq n ⁻¹' {(-1 : ℝ)} := by rfl
  rw [hpre, ← Measure.map_apply (isIIDSample_clampedRademacherSeq.measurable n)
      (measurableSet_singleton (-1)), isIIDSample_clampedRademacherSeq.map_eq n]
  simp [TauCeti.Probability.rademacherMeasure_singleton]

/-- Distinct time indices yield distinct coordinate maps `clampedRademacherSeq 0 ≠
clampedRademacherSeq 1`. -/
theorem clampedRademacherSeq_zero_ne_one :
    clampedRademacherSeq 0 ≠ clampedRademacherSeq 1 := by
  intro heq
  have hval := congrFun heq (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else -1)
  simp only [clampedRademacherSeq_apply, ↓reduceIte, Nat.one_ne_zero, clampUnit_one,
    clampUnit_neg_one] at hval
  norm_num at hval

/-- Canonical concrete witness on `(ℕ → ℝ, rademacherProductMeasure)` satisfying
`IsBoundedIIDNoise` everywhere on the sample space. -/
theorem isBoundedIIDNoise_clampedRademacherSeq :
    IsBoundedIIDNoise rademacherProductMeasure clampedRademacherSeq := by
  have hiid := isIIDSample_clampedRademacherSeq
  refine isBoundedIIDNoise_iff.mpr ⟨hiid.iIndepFun, hiid.measurable,
    fun n ↦ hiid.identDistrib n 0, fun n ω ↦ by
      rw [clampedRademacherSeq_apply]; exact abs_clampUnit_le_one (ω n),
    fun ε hε ↦ ?_⟩
  have hsub :
      {ω : ℕ → ℝ | clampedRademacherSeq 0 ω = 1} ⊆
        {ω : ℕ → ℝ | clampedRademacherSeq 0 ω ∈ Set.Ioc (1 - ε) 1} := by
    intro ω hω
    have h1 : clampedRademacherSeq 0 ω = 1 := hω
    exact ⟨by linarith, h1.le⟩
  have hhalf :
      (0 : ℝ≥0∞) < rademacherProductMeasure {ω : ℕ → ℝ | clampedRademacherSeq 0 ω = 1} := by
    rw [rademacherProductMeasure_clampedRademacherSeq_eq_one 0]
    norm_num
  exact hhalf.trans_le (measure_mono hsub)

/-- Sharpness of mutual independence for random-moment high-noise hitting: on
`(ℝ, rademacherMeasure)`, the comonotonic bounded sequence `fun _ x ↦ clampUnit x` has identical
Rademacher marginals, satisfies `|clampUnit x| ≤ 1` everywhere, and assigns mass `1 / 2 > 0` to
`Set.Ioc (1 - ε) 1` for every `ε > 0`, yet no random moment `N : ℝ → ℕ` can achieve
`rademacherMeasure {x | 1 / 2 ≤ clampUnit x} = 1`. -/
theorem not_exists_moment_consecutive_ge_comonotonic_rademacher :
    (∀ (n : ℕ) (x : ℝ), |Function.const ℕ clampUnit n x| ≤ 1) ∧
      (∀ n : ℕ, IdentDistrib (Function.const ℕ clampUnit n) (Function.const ℕ clampUnit 0)
        TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure) ∧
      (∀ ε : ℝ, 0 < ε →
        0 < TauCeti.Probability.rademacherMeasure
          {x : ℝ | Function.const ℕ clampUnit 0 x ∈ Set.Ioc (1 - ε) 1}) ∧
      ¬ ∃ N : ℝ → ℕ,
          TauCeti.Probability.rademacherMeasure
            {x : ℝ | ∀ i ≤ 0, 1 - (1 / 2 : ℝ) ≤ Function.const ℕ clampUnit (N x + i) x} = 1 := by
  refine ⟨fun _ x ↦ abs_clampUnit_le_one x,
    fun _ ↦ IdentDistrib.refl measurable_clampUnit.aemeasurable,
    fun ε hε ↦ ?_, ?_⟩
  · have hsub : {(1 : ℝ)} ⊆ {x : ℝ | clampUnit x ∈ Set.Ioc (1 - ε) 1} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, clampUnit_one, le_rfl, and_true]
      linarith
    have h1 : (0 : ℝ≥0∞) < TauCeti.Probability.rademacherMeasure {(1 : ℝ)} := by
      simp [TauCeti.Probability.rademacherMeasure_singleton]
    exact h1.trans_le (measure_mono hsub)
  · rintro ⟨N, hN⟩
    have hsub :
        {x : ℝ | ∀ i ≤ 0, 1 - (1 / 2 : ℝ) ≤ Function.const ℕ clampUnit (N x + i) x} ⊆
          {(-1 : ℝ)}ᶜ := by
      intro x hx hneg
      have hx0 := hx 0 le_rfl
      rw [Set.mem_singleton_iff.mp hneg, Function.const_apply, clampUnit_neg_one] at hx0
      norm_num at hx0
    have hle : (1 : ℝ≥0∞) ≤ TauCeti.Probability.rademacherMeasure {(-1 : ℝ)}ᶜ := by
      rw [← hN]
      exact measure_mono hsub
    rw [prob_compl_eq_one_sub (measurableSet_singleton (-1 : ℝ)),
      rademacherMeasure_singleton_neg_one, one_div,
      ENNReal.one_sub_inv_two] at hle
    norm_num at hle

end ClampedRademacherWitness

end Papers.arxiv_2208_08980
