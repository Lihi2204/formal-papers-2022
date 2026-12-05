module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Concentration.Cantelli
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stochastic Optimal Control, Chance Constraints, and Smoothed Variance Regularization

Formalization of the discrete-time stochastic optimal control formulation, chance-constrained
programming reductions, and smoothed variance regularization from Ozaki, Campagnola, and Funase
(`arXiv:2202.12158v1`):

1. **Discrete-time stochastic dynamical system and Markov control policy**: sample-path rollout
   `Papers.arxiv_2202_12158.stochasticStateRollout` built on `Dynamics.stateRollout`, causal
   congruence, finite-horizon trajectory uniqueness, and measurability of the rolled-out state
   process.
2. **Stochastic optimal control problem and expectation linearity**: sample-path cost
   `Papers.arxiv_2202_12158.samplePathCost`, expected objective
   `Papers.arxiv_2202_12158.socObjective`,
   stagewise linearity of expectation `Papers.arxiv_2202_12158.socObjective_eq_sum_integral`, and
   admissible/optimal Markov policy predicates.
3. **Chance-constrained programming, Gaussian equivalence, and Cantelli bound**:
   `Papers.arxiv_2202_12158.IsChanceConstraintFeasible` bridged to
   `ChanceConstrained.IsMeasureJCCFeasible`, exact Gaussian $z$-sigma equivalence, verified
   $3$-sigma Gaussian satisfaction bound ($\Phi(3) > 0.997$), and the distribution-free Cantelli
   one-sided $L^2$ guarantee ($k^2 / (1 + k^2)$, specializing to $9 / 10$ at $k = 3$).
4. **Smoothed variance regularization**: `Papers.arxiv_2202_12158.smoothedChanceBound`, uniform
   relaxation bounds relative to $\mu + k\sqrt{v}$, vanishing-variance exactness, convergence as
   $\varepsilon \to 0$, $C^\infty$ regularity on $[0, \infty)$ for $\varepsilon > 0$, and exact
   derivative at zero variance.

## Main declarations

- `Papers.arxiv_2202_12158.stochasticStateRollout`,
  `Papers.arxiv_2202_12158.stochasticStateRollout_def`,
  `Papers.arxiv_2202_12158.stochasticStateRollout_zero`,
  `Papers.arxiv_2202_12158.stochasticStateRollout_succ`,
  `Papers.arxiv_2202_12158.stochasticStateRollout_congr`,
  `Papers.arxiv_2202_12158.eq_stochasticStateRollout_of_recurrence`,
  `Papers.arxiv_2202_12158.measurable_stochasticStateRollout`.
- `Papers.arxiv_2202_12158.samplePathCost`, `Papers.arxiv_2202_12158.samplePathCost_def`,
  `Papers.arxiv_2202_12158.samplePathCost_zero`, `Papers.arxiv_2202_12158.socObjective`,
  `Papers.arxiv_2202_12158.socObjective_def`,
  `Papers.arxiv_2202_12158.socObjective_zero_measure`,
  `Papers.arxiv_2202_12158.socObjective_zero_horizon`,
  `Papers.arxiv_2202_12158.socObjective_eq_sum_integral`,
  `Papers.arxiv_2202_12158.IsAdmissibleMarkovPolicy`,
  `Papers.arxiv_2202_12158.IsOptimalMarkovPolicy`,
  `Papers.arxiv_2202_12158.socObjective_eq_of_isOptimalMarkovPolicy`.
- `Papers.arxiv_2202_12158.IsChanceConstraintFeasible`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_iff_isMeasureJCCFeasible`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_of_forall_le_zero`,
  `Papers.arxiv_2202_12158.IsChanceConstraintFeasible.mono_level`,
  `Papers.arxiv_2202_12158.IsChanceConstraintFeasible.mono_constraint`,
  `Papers.arxiv_2202_12158.gaussianReal_Iic_zero_eq_cdf_zero_one`,
  `Papers.arxiv_2202_12158.add_mul_le_zero_iff_cdf_le_gaussianReal_Iic_zero`,
  `Papers.arxiv_2202_12158.cdf_gaussianReal_zero_one_three_gt`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_gaussianReal_of_three_sigma`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_of_hasLaw_gaussianReal_of_three_sigma`,
  `Papers.arxiv_2202_12158.measureReal_le_zero_ge_of_mean_add_mul_std_le_zero`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_of_mean_add_mul_std_le_zero`,
  `Papers.arxiv_2202_12158.measureReal_le_zero_ge_nine_tenths_of_three_sigma`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_nine_tenths_of_three_sigma`.
- `Papers.arxiv_2202_12158.smoothedChanceBound`,
  `Papers.arxiv_2202_12158.smoothedChanceBound_def`,
  `Papers.arxiv_2202_12158.smoothedChanceBound_zero_var`,
  `Papers.arxiv_2202_12158.smoothedChanceBound_zero_eps`,
  `Papers.arxiv_2202_12158.smoothedChanceBound_le_exact`,
  `Papers.arxiv_2202_12158.exact_sub_smoothedChanceBound_le`,
  `Papers.arxiv_2202_12158.tendsto_smoothedChanceBound_zero`,
  `Papers.arxiv_2202_12158.contDiffOn_smoothedChanceBound_var`,
  `Papers.arxiv_2202_12158.hasDerivAt_smoothedChanceBound`,
  `Papers.arxiv_2202_12158.hasDerivAt_smoothedChanceBound_zero`.

## Source correspondence

Anchored to `arXiv:2202.12158v1`:
- `contents/2_socp.tex`:
  `stochasticStateRollout`, `stochasticStateRollout_zero`, `stochasticStateRollout_succ`,
  `stochasticStateRollout_congr`, `eq_stochasticStateRollout_of_recurrence`,
  `measurable_stochasticStateRollout`.
- `contents/2_socp.tex` and
  `contents/3_tsoc_by_ut.tex`:
  `samplePathCost`, `socObjective`, `socObjective_eq_sum_integral`,
  `IsAdmissibleMarkovPolicy`, `IsOptimalMarkovPolicy`.
- `contents/9_appendix.tex` and
  `contents/3_tsoc_by_ut.tex`:
  `IsChanceConstraintFeasible`, `isChanceConstraintFeasible_iff_isMeasureJCCFeasible`,
  `isChanceConstraintFeasible_of_forall_le_zero`, `IsChanceConstraintFeasible.mono_level`,
  `IsChanceConstraintFeasible.mono_constraint`, `gaussianReal_Iic_zero_eq_cdf_zero_one`,
  `add_mul_le_zero_iff_cdf_le_gaussianReal_Iic_zero`, `cdf_gaussianReal_zero_one_three_gt`,
  `isChanceConstraintFeasible_gaussianReal_of_three_sigma`,
  `isChanceConstraintFeasible_of_hasLaw_gaussianReal_of_three_sigma`,
  `measureReal_le_zero_ge_of_mean_add_mul_std_le_zero`,
  `measureReal_le_zero_ge_nine_tenths_of_three_sigma`.
- `contents/3_tsoc_by_ut.tex`:
  `smoothedChanceBound`, `smoothedChanceBound_le_exact`, `exact_sub_smoothedChanceBound_le`,
  `smoothedChanceBound_zero_var`, `tendsto_smoothedChanceBound_zero`,
  `contDiffOn_smoothedChanceBound_var`, `hasDerivAt_smoothedChanceBound_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2202_12158

/-! ### Discrete-time stochastic dynamical system and Markov control policy -/

section StochasticRollout
variable {Ω X U W : Type*}

/-- Closed-loop discrete-time stochastic state rollout under transition map `f`, Markov feedback
policy `π`, random initial state `x₀`, and disturbance process `w`, obtained sample-by-sample via
`Dynamics.stateRollout`. -/
def stochasticStateRollout (f : ℕ → X → U → W → X) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) (k : ℕ) (ω : Ω) : X :=
  Dynamics.stateRollout (fun t x wk ↦ f t x (π t x) wk) (x₀ ω) (fun t ↦ w t ω) k

/-- Definitional bridge expressing `stochasticStateRollout` in terms of `Dynamics.stateRollout`. -/
theorem stochasticStateRollout_def (f : ℕ → X → U → W → X) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) (k : ℕ) (ω : Ω) :
    stochasticStateRollout f π x₀ w k ω =
      Dynamics.stateRollout (fun t x wk ↦ f t x (π t x) wk) (x₀ ω) (fun t ↦ w t ω) k :=
  rfl

/-- At stage `0`, the stochastic state rollout equals the initial state `x₀ ω`. -/
@[simp, grind =]
lemma stochasticStateRollout_zero (f : ℕ → X → U → W → X) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) (ω : Ω) :
    stochasticStateRollout f π x₀ w 0 ω = x₀ ω :=
  rfl

/-- One-step closed-loop transition identity for `stochasticStateRollout`. -/
@[simp, grind =]
lemma stochasticStateRollout_succ (f : ℕ → X → U → W → X) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) (k : ℕ) (ω : Ω) :
    stochasticStateRollout f π x₀ w (k + 1) ω =
      f k (stochasticStateRollout f π x₀ w k ω)
        (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω) :=
  rfl

/-- Strict causality of `stochasticStateRollout`: the state at stage `k` for sample `ω` depends
only on `x₀ ω` and on `f t`, `π t`, and `w t ω` at strictly earlier stages `t < k`. -/
theorem stochasticStateRollout_congr {f₁ f₂ : ℕ → X → U → W → X} {π₁ π₂ : ℕ → X → U}
    {x₀₁ x₀₂ : Ω → X} {w₁ w₂ : ℕ → Ω → W} {k : ℕ} {ω : Ω}
    (hx₀ : x₀₁ ω = x₀₂ ω) (hf : ∀ t < k, f₁ t = f₂ t) (hπ : ∀ t < k, π₁ t = π₂ t)
    (hw : ∀ t < k, w₁ t ω = w₂ t ω) :
    stochasticStateRollout f₁ π₁ x₀₁ w₁ k ω = stochasticStateRollout f₂ π₂ x₀₂ w₂ k ω := by
  simp only [stochasticStateRollout_def, hx₀]
  refine Dynamics.stateRollout_congr (fun t ht ↦ ?_) hw
  funext x wk
  rw [hf t ht, hπ t ht]

/-- Sample-path uniqueness on a finite horizon: any state process matching `x₀ ω` at stage `0`
and satisfying the closed-loop recurrence for all `t < N` agrees with `stochasticStateRollout`
at every stage `k ≤ N`. -/
theorem eq_stochasticStateRollout_of_recurrence {f : ℕ → X → U → W → X} {π : ℕ → X → U}
    {x₀ : Ω → X} {w : ℕ → Ω → W} {x : ℕ → Ω → X} {N : ℕ} {ω : Ω}
    (hx₀ : x 0 ω = x₀ ω)
    (hstep : ∀ t < N, x (t + 1) ω = f t (x t ω) (π t (x t ω)) (w t ω))
    {k : ℕ} (hk : k ≤ N) :
    x k ω = stochasticStateRollout f π x₀ w k ω :=
  Dynamics.eq_stateRollout_of_lt (x := fun t ↦ x t ω) hx₀ hstep hk

/-- Measurability of the stage-`k` rolled-out state random variable when the initial state,
prior dynamics, prior Markov policies, and prior disturbances are measurable. -/
theorem measurable_stochasticStateRollout [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W]
    {f : ℕ → X → U → W → X} {π : ℕ → X → U} {x₀ : Ω → X} {w : ℕ → Ω → W} {k : ℕ}
    (hf : ∀ t < k, Measurable (fun p : X × U × W ↦ f t p.1 p.2.1 p.2.2))
    (hπ : ∀ t < k, Measurable (π t)) (hx₀ : Measurable x₀)
    (hw : ∀ t < k, Measurable (w t)) :
    Measurable (stochasticStateRollout f π x₀ w k) := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    have hxk : Measurable (stochasticStateRollout f π x₀ w k) :=
      ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hπ t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht))
    have hfk := hf k (Nat.lt_succ_self k)
    have hπk := hπ k (Nat.lt_succ_self k)
    have hwk := hw k (Nat.lt_succ_self k)
    exact hfk.comp (hxk.prodMk ((hπk.comp hxk).prodMk hwk))

end StochasticRollout

/-! ### Stochastic optimal control problem and expectation linearity -/

section SOCP
variable {Ω X U W : Type*}

/-- Sample-path cost over an `N`-stage horizon under stage costs `l`, terminal cost `φ`,
dynamics `f`, and Markov control policy `π`. -/
def samplePathCost (N : ℕ) (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ)
    (φ : X → ℝ) (π : ℕ → X → U) (x₀ : Ω → X) (w : ℕ → Ω → W) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range N,
    l k (stochasticStateRollout f π x₀ w k ω)
      (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω)) +
    φ (stochasticStateRollout f π x₀ w N ω)

/-- Definitional formula for `samplePathCost`. -/
theorem samplePathCost_def (N : ℕ) (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ)
    (φ : X → ℝ) (π : ℕ → X → U) (x₀ : Ω → X) (w : ℕ → Ω → W) (ω : Ω) :
    samplePathCost N f l φ π x₀ w ω =
      (∑ k ∈ Finset.range N,
        l k (stochasticStateRollout f π x₀ w k ω)
          (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω)) +
        φ (stochasticStateRollout f π x₀ w N ω) :=
  rfl

/-- At horizon `0`, `samplePathCost` reduces to the terminal cost evaluated at the initial state. -/
@[simp, grind =]
lemma samplePathCost_zero (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ)
    (φ : X → ℝ) (π : ℕ → X → U) (x₀ : Ω → X) (w : ℕ → Ω → W) (ω : Ω) :
    samplePathCost 0 f l φ π x₀ w ω = φ (x₀ ω) := by
  simp [samplePathCost_def]

/-- Expected finite-horizon objective `J(x₀, π)` of the stochastic optimal control problem under
measure `P`. -/
noncomputable def socObjective [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) : ℝ :=
  ∫ ω, samplePathCost N f l φ π x₀ w ω ∂P

/-- Definitional integral representation of `socObjective`. -/
theorem socObjective_def [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) :
    socObjective P N f l φ π x₀ w = ∫ ω, samplePathCost N f l φ π x₀ w ω ∂P :=
  rfl

/-- Under the zero measure, `socObjective` vanishes. -/
@[simp, grind =]
lemma socObjective_zero_measure [MeasurableSpace Ω] (N : ℕ)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) :
    socObjective (0 : Measure Ω) N f l φ π x₀ w = 0 := by
  simp [socObjective_def]

/-- At horizon `0`, `socObjective` reduces to the expected terminal cost at `x₀`. -/
theorem socObjective_zero_horizon [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ) (π : ℕ → X → U)
    (x₀ : Ω → X) (w : ℕ → Ω → W) :
    socObjective P 0 f l φ π x₀ w = ∫ ω, φ (x₀ ω) ∂P := by
  simp [socObjective_def]

/-- Linearity of expectation for the stochastic optimal control objective: when each stage cost
and the terminal cost are `P`-integrable, the expected path cost decomposes into the sum of
stagewise expected costs plus the expected terminal cost. -/
theorem socObjective_eq_sum_integral [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {f : ℕ → X → U → W → X} {l : ℕ → X → U → W → ℝ} {φ : X → ℝ} {π : ℕ → X → U}
    {x₀ : Ω → X} {w : ℕ → Ω → W}
    (hl : ∀ k < N, Integrable (fun ω ↦ l k (stochasticStateRollout f π x₀ w k ω)
      (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω)) P)
    (hφ : Integrable (fun ω ↦ φ (stochasticStateRollout f π x₀ w N ω)) P) :
    socObjective P N f l φ π x₀ w =
      (∑ k ∈ Finset.range N,
        ∫ ω, l k (stochasticStateRollout f π x₀ w k ω)
          (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω) ∂P) +
        ∫ ω, φ (stochasticStateRollout f π x₀ w N ω) ∂P := by
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range N,
      l k (stochasticStateRollout f π x₀ w k ω)
        (π k (stochasticStateRollout f π x₀ w k ω)) (w k ω)) P :=
    integrable_finsetSum (Finset.range N) fun k hk ↦ hl k (Finset.mem_range.mp hk)
  rw [socObjective_def]
  simp_rw [samplePathCost_def]
  rw [integral_add hsum_int hφ, integral_finsetSum (Finset.range N)
    fun k hk ↦ hl k (Finset.mem_range.mp hk)]

/-- Deterministic admissibility of a Markov feedback policy `π` over an `N`-stage horizon:
at every stage `k < N` and every state `x ∈ Xset k`, the control `π k x` lies in `Uset k`. -/
def IsAdmissibleMarkovPolicy (N : ℕ) (Xset : ℕ → Set X) (Uset : ℕ → Set U)
    (π : ℕ → X → U) : Prop :=
  ∀ k < N, ∀ x ∈ Xset k, π k x ∈ Uset k

/-- Definitional unfolding of `IsAdmissibleMarkovPolicy`. -/
theorem isAdmissibleMarkovPolicy_def (N : ℕ) (Xset : ℕ → Set X) (Uset : ℕ → Set U)
    (π : ℕ → X → U) :
    IsAdmissibleMarkovPolicy N Xset Uset π ↔ ∀ k < N, ∀ x ∈ Xset k, π k x ∈ Uset k :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleMarkovPolicy_iff {N : ℕ} {Xset : ℕ → Set X} {Uset : ℕ → Set U}
    {π : ℕ → X → U} :
    IsAdmissibleMarkovPolicy N Xset Uset π ↔ ∀ k < N, ∀ x ∈ Xset k, π k x ∈ Uset k :=
  Iff.rfl

/-- Optimality of a Markov feedback policy `π` for the finite-horizon stochastic optimal control
problem: `π` is admissible with `P`-integrable sample-path cost and achieves expected cost at most
that of every admissible policy with `P`-integrable sample-path cost. -/
def IsOptimalMarkovPolicy [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ)
    (Xset : ℕ → Set X) (Uset : ℕ → Set U) (x₀ : Ω → X) (w : ℕ → Ω → W)
    (π : ℕ → X → U) : Prop :=
  IsAdmissibleMarkovPolicy N Xset Uset π ∧
    Integrable (samplePathCost N f l φ π x₀ w) P ∧
    ∀ π', IsAdmissibleMarkovPolicy N Xset Uset π' →
      Integrable (samplePathCost N f l φ π' x₀ w) P →
      socObjective P N f l φ π x₀ w ≤ socObjective P N f l φ π' x₀ w

/-- Definitional unfolding of `IsOptimalMarkovPolicy`. -/
theorem isOptimalMarkovPolicy_def [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (f : ℕ → X → U → W → X) (l : ℕ → X → U → W → ℝ) (φ : X → ℝ)
    (Xset : ℕ → Set X) (Uset : ℕ → Set U) (x₀ : Ω → X) (w : ℕ → Ω → W)
    (π : ℕ → X → U) :
    IsOptimalMarkovPolicy P N f l φ Xset Uset x₀ w π ↔
      IsAdmissibleMarkovPolicy N Xset Uset π ∧
        Integrable (samplePathCost N f l φ π x₀ w) P ∧
        ∀ π', IsAdmissibleMarkovPolicy N Xset Uset π' →
          Integrable (samplePathCost N f l φ π' x₀ w) P →
          socObjective P N f l φ π x₀ w ≤ socObjective P N f l φ π' x₀ w :=
  Iff.rfl

@[simp, grind =]
lemma isOptimalMarkovPolicy_iff [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {f : ℕ → X → U → W → X} {l : ℕ → X → U → W → ℝ} {φ : X → ℝ}
    {Xset : ℕ → Set X} {Uset : ℕ → Set U} {x₀ : Ω → X} {w : ℕ → Ω → W}
    {π : ℕ → X → U} :
    IsOptimalMarkovPolicy P N f l φ Xset Uset x₀ w π ↔
      IsAdmissibleMarkovPolicy N Xset Uset π ∧
        Integrable (samplePathCost N f l φ π x₀ w) P ∧
        ∀ π', IsAdmissibleMarkovPolicy N Xset Uset π' →
          Integrable (samplePathCost N f l φ π' x₀ w) P →
          socObjective P N f l φ π x₀ w ≤ socObjective P N f l φ π' x₀ w :=
  Iff.rfl

/-- Any two optimal Markov policies achieve the same expected objective value. -/
theorem socObjective_eq_of_isOptimalMarkovPolicy [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {f : ℕ → X → U → W → X} {l : ℕ → X → U → W → ℝ} {φ : X → ℝ}
    {Xset : ℕ → Set X} {Uset : ℕ → Set U} {x₀ : Ω → X} {w : ℕ → Ω → W}
    {π₁ π₂ : ℕ → X → U}
    (h₁ : IsOptimalMarkovPolicy P N f l φ Xset Uset x₀ w π₁)
    (h₂ : IsOptimalMarkovPolicy P N f l φ Xset Uset x₀ w π₂) :
    socObjective P N f l φ π₁ x₀ w = socObjective P N f l φ π₂ x₀ w :=
  le_antisymm (h₁.2.2 π₂ h₂.1 h₂.2.1) (h₂.2.2 π₁ h₁.1 h₁.2.1)

end SOCP

/-! ### Chance-constrained programming, Gaussian chance constraints, and Cantelli bound -/

section ChanceConstraints
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scalar chance-constraint feasibility at probability level `p`: the event `{ω | c ω ≤ 0}` has
real measure at least `p` under `P`. -/
def IsChanceConstraintFeasible (P : Measure Ω) (c : Ω → ℝ) (p : ℝ) : Prop :=
  p ≤ P.real {ω | c ω ≤ 0}

/-- Definitional unfolding of `IsChanceConstraintFeasible`. -/
theorem isChanceConstraintFeasible_def (P : Measure Ω) (c : Ω → ℝ) (p : ℝ) :
    IsChanceConstraintFeasible P c p ↔ p ≤ P.real {ω | c ω ≤ 0} :=
  Iff.rfl

@[simp, grind =]
lemma isChanceConstraintFeasible_iff {P : Measure Ω} {c : Ω → ℝ} {p : ℝ} :
    IsChanceConstraintFeasible P c p ↔ p ≤ P.real {ω | c ω ≤ 0} :=
  Iff.rfl

/-- Equivalence between `IsChanceConstraintFeasible P c p` and the single-constraint (`Fin 1`)
instance of `ChanceConstrained.IsMeasureJCCFeasible` at risk budget `1 - p`. -/
theorem isChanceConstraintFeasible_iff_isMeasureJCCFeasible (P : Measure Ω) (c : Ω → ℝ) (p : ℝ) :
    IsChanceConstraintFeasible P c p ↔
      ChanceConstrained.IsMeasureJCCFeasible P (fun (_ : Fin 1) (_ : Unit) ↦ c) (1 - p) () := by
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff, isChanceConstraintFeasible_iff,
    sub_sub_cancel]

/-- Pointwise deterministic satisfaction `∀ ω, c ω ≤ 0` implies chance-constraint feasibility
under any probability measure `P` and probability level `p ≤ 1`. -/
theorem isChanceConstraintFeasible_of_forall_le_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℝ} {p : ℝ} (hc : ∀ ω, c ω ≤ 0) (hp : p ≤ 1) :
    IsChanceConstraintFeasible P c p := by
  have huniv : {ω | c ω ≤ 0} = Set.univ := Set.eq_univ_of_forall hc
  rw [isChanceConstraintFeasible_iff, huniv, probReal_univ]
  exact hp

/-- Monotonicity of chance-constraint feasibility in the required probability level: satisfying a
higher level `p₂` implies satisfying any lower level `p₁ ≤ p₂`. -/
theorem IsChanceConstraintFeasible.mono_level {P : Measure Ω} {c : Ω → ℝ} {p₁ p₂ : ℝ}
    (h : IsChanceConstraintFeasible P c p₂) (hp : p₁ ≤ p₂) :
    IsChanceConstraintFeasible P c p₁ :=
  hp.trans h

/-- Monotonicity of chance-constraint feasibility in the constraint function under a finite
measure: tightening `c₂ ω ≤ c₁ ω` pointwise preserves feasibility. -/
theorem IsChanceConstraintFeasible.mono_constraint {P : Measure Ω} [IsFiniteMeasure P]
    {c₁ c₂ : Ω → ℝ} {p : ℝ} (h : IsChanceConstraintFeasible P c₁ p)
    (hc : ∀ ω, c₂ ω ≤ c₁ ω) :
    IsChanceConstraintFeasible P c₂ p :=
  h.trans (measureReal_mono fun ω hω ↦ (hc ω).trans hω)

/-- Standardized nonpositivity probability for a nondegenerate Gaussian law:
`P(Y ≤ 0) = Φ(-m / √v)` for `Y ~ N(m, v)` with `v ≠ 0`. -/
theorem gaussianReal_Iic_zero_eq_cdf_zero_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Iic 0) =
      ProbabilityTheory.cdf (gaussianReal 0 1) (-m / Real.sqrt (v : ℝ)) := by
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv 0, zero_sub]

/-- Exact deterministic equivalent of a Gaussian chance constraint for every variance `v : ℝ≥0`
(including the Dirac boundary `v = 0`) and every threshold multiplier `z : ℝ`:
`m + z * √v ≤ 0 ↔ Φ(z) ≤ (N(m, v)).real (Iic 0)`. -/
theorem add_mul_le_zero_iff_cdf_le_gaussianReal_Iic_zero (m : ℝ) (v : ℝ≥0) (z : ℝ) :
    m + z * Real.sqrt (v : ℝ) ≤ 0 ↔
      ProbabilityTheory.cdf (gaussianReal 0 1) z ≤ (gaussianReal m v).real (Set.Iic 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_zero]
    split_ifs with hm
    · exact iff_of_true hm (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    · exact iff_of_false hm
        (not_le_of_gt (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z))
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
    rw [gaussianReal_Iic_zero_eq_cdf_zero_one m hv,
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      le_div_iff₀ hsqrt_pos]
    constructor <;> intro h <;> linarith

/-- Verified $3$-sigma lower bound for the standard Gaussian cumulative distribution function:
`0.997 < Φ(3)`. -/
theorem cdf_gaussianReal_zero_one_three_gt :
    (0.997 : ℝ) < ProbabilityTheory.cdf (gaussianReal 0 1) 3 := by
  have hQ : gaussianQ 3 = 1 - ProbabilityTheory.cdf (gaussianReal 0 1) 3 :=
    gaussianQ_eq_one_sub_cdf 3
  have hG : 3 * gaussianQ 3 < gaussianPDFReal 0 1 3 := mul_gaussianQ_lt_gaussianPDFReal 3
  have hsqrt : (2.4 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hexp_ge : (47.8 : ℝ) < Real.exp (9 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2) 5
    have hval : (47.8 : ℝ) < ∑ i ∈ Finset.range 5, (9 / 2 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    exact hval.trans_le hsum
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := lt_trans (by norm_num) hsqrt
  have hexp_pos : 0 < Real.exp (9 / 2) := Real.exp_pos _
  have hpdf : gaussianPDFReal 0 1 3 =
      (Real.sqrt (2 * Real.pi) * Real.exp (9 / 2))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, ← Real.exp_neg]
    norm_num
  have hprod : (1 / 0.009 : ℝ) < Real.sqrt (2 * Real.pi) * Real.exp (9 / 2) := by
    nlinarith
  have hpdf_lt : gaussianPDFReal 0 1 3 < 0.009 := by
    rw [hpdf]
    exact (inv_lt_comm₀ (mul_pos hsqrt_pos hexp_pos) (by norm_num)).mpr (by linarith)
  linarith

/-- A Gaussian random variable satisfying the $3$-sigma deterministic bound `m + 3 * √v ≤ 0`
satisfies the scalar chance constraint at probability level `0.997`. -/
theorem isChanceConstraintFeasible_gaussianReal_of_three_sigma {m : ℝ} {v : ℝ≥0}
    (h : m + 3 * Real.sqrt (v : ℝ) ≤ 0) :
    IsChanceConstraintFeasible (gaussianReal m v) id 0.997 := by
  rw [isChanceConstraintFeasible_iff]
  have hset : {ω : ℝ | id ω ≤ 0} = Set.Iic 0 := rfl
  rw [hset]
  exact cdf_gaussianReal_zero_one_three_gt.le.trans
    ((add_mul_le_zero_iff_cdf_le_gaussianReal_Iic_zero m v 3).mp h)

/-- Random-variable form of the Gaussian $3$-sigma chance-constraint guarantee: any random variable
`Y` with law `gaussianReal m v` satisfying `m + 3 * √v ≤ 0` is chance-constraint feasible at
probability level `0.997`. -/
theorem isChanceConstraintFeasible_of_hasLaw_gaussianReal_of_three_sigma {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal m v) P)
    (h : m + 3 * Real.sqrt (v : ℝ) ≤ 0) :
    IsChanceConstraintFeasible P Y 0.997 := by
  rw [isChanceConstraintFeasible_iff,
    hY.measureReal_eq (p := fun y : ℝ ↦ y ≤ 0) measurableSet_Iic]
  exact isChanceConstraintFeasible_gaussianReal_of_three_sigma h

/-- **Cantelli's distribution-free one-sided chance-constraint bound**: for any square-integrable
random variable `Y` on a probability space `(Ω, P)` and any `k ≥ 0`, if
`𝔼[Y] + k * √(Var[Y]) ≤ 0`, then `P(Y ≤ 0) ≥ k² / (1 + k²)`. -/
theorem measureReal_le_zero_ge_of_mean_add_mul_std_le_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) {k : ℝ} (hk : 0 ≤ k)
    (h : (∫ ω, Y ω ∂P) + k * Real.sqrt (variance Y P) ≤ 0) :
    k ^ 2 / (1 + k ^ 2) ≤ P.real {ω | Y ω ≤ 0} := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp [measureReal_nonneg]
  set m : ℝ := ∫ ω, Y ω ∂P
  set v : ℝ := variance Y P
  have hv_nonneg : 0 ≤ v := variance_nonneg Y P
  have h1k_pos : 0 < 1 + k ^ 2 := by positivity
  have hle_one : k ^ 2 / (1 + k ^ 2) ≤ 1 :=
    (div_le_one h1k_pos).mpr (by linarith)
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · have hae : ∀ᵐ ω ∂P, Y ω = m := ae_eq_integral_of_variance_eq_zero hY hv0.symm
    have hm_le : m ≤ 0 := by
      have h' := h
      rw [← hv0, Real.sqrt_zero, mul_zero, add_zero] at h'
      exact h'
    have hnull : P {ω | 0 < Y ω} = 0 := by
      rw [ae_iff] at hae
      exact measure_mono_null (fun ω (hω : 0 < Y ω) ↦
        show ¬ Y ω = m from fun heq ↦ not_lt_of_ge hm_le (heq ▸ hω)) hae
    have hcover : (1 : ℝ) ≤ P.real {ω | Y ω ≤ 0} + P.real {ω | 0 < Y ω} := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ ≤ P.real ({ω | Y ω ≤ 0} ∪ {ω | 0 < Y ω}) :=
          measureReal_mono fun ω _ ↦ by
            rcases le_or_gt (Y ω) 0 with hle | hgt
            · exact Or.inl hle
            · exact Or.inr hgt
        _ ≤ P.real {ω | Y ω ≤ 0} + P.real {ω | 0 < Y ω} := measureReal_union_le _ _
    have hnull_real : P.real {ω | 0 < Y ω} = 0 := by simp [measureReal_def, hnull]
    linarith
  · set s : ℝ := Real.sqrt v
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    have hs_sq : s ^ 2 = v := Real.sq_sqrt hv_pos.le
    set t : ℝ := k * s
    have ht_pos : 0 < t := mul_pos hk_pos hs_pos
    have hcant := ProbabilityTheory.measureReal_sub_integral_ge_le_variance_div hY ht_pos
    have hsub : {ω | 0 < Y ω} ⊆ {ω | t ≤ Y ω - m} := fun ω (hω : 0 < Y ω) ↦ by
      change t ≤ Y ω - m
      linarith
    have hpos_le : P.real {ω | 0 < Y ω} ≤ v / (v + t ^ 2) :=
      (measureReal_mono hsub).trans hcant
    have hratio : v / (v + t ^ 2) = 1 / (1 + k ^ 2) := by
      dsimp only [t]
      rw [mul_pow, hs_sq]
      field_simp [hv_pos.ne', h1k_pos.ne']
    have hcover : (1 : ℝ) ≤ P.real {ω | Y ω ≤ 0} + P.real {ω | 0 < Y ω} := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ ≤ P.real ({ω | Y ω ≤ 0} ∪ {ω | 0 < Y ω}) :=
          measureReal_mono fun ω _ ↦ by
            rcases le_or_gt (Y ω) 0 with hle | hgt
            · exact Or.inl hle
            · exact Or.inr hgt
        _ ≤ P.real {ω | Y ω ≤ 0} + P.real {ω | 0 < Y ω} := measureReal_union_le _ _
    have hcomp : 1 - 1 / (1 + k ^ 2) = k ^ 2 / (1 + k ^ 2) := by
      field_simp [h1k_pos.ne']
      ring
    linarith

/-- Chance-constraint form of Cantelli's one-sided inequality: for any `L²` random variable `Y`
and `k ≥ 0`, `𝔼[Y] + k * √(Var[Y]) ≤ 0` guarantees feasibility at level `k² / (1 + k²)`. -/
theorem isChanceConstraintFeasible_of_mean_add_mul_std_le_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) {k : ℝ} (hk : 0 ≤ k)
    (h : (∫ ω, Y ω ∂P) + k * Real.sqrt (variance Y P) ≤ 0) :
    IsChanceConstraintFeasible P Y (k ^ 2 / (1 + k ^ 2)) :=
  measureReal_le_zero_ge_of_mean_add_mul_std_le_zero hY hk h

/-- Distribution-free $3$-sigma Cantelli bound: for any square-integrable random variable `Y` on
a probability space, `𝔼[Y] + 3 * √(Var[Y]) ≤ 0` guarantees `P(Y ≤ 0) ≥ 9 / 10`. -/
theorem measureReal_le_zero_ge_nine_tenths_of_three_sigma {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (h : (∫ ω, Y ω ∂P) + 3 * Real.sqrt (variance Y P) ≤ 0) :
    (9 / 10 : ℝ) ≤ P.real {ω | Y ω ≤ 0} := by
  have hbound := measureReal_le_zero_ge_of_mean_add_mul_std_le_zero hY (by norm_num : (0 : ℝ) ≤ 3) h
  norm_num at hbound
  exact hbound

/-- Chance-constraint form of the distribution-free $3$-sigma Cantelli bound at level `9 / 10`. -/
theorem isChanceConstraintFeasible_nine_tenths_of_three_sigma {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (h : (∫ ω, Y ω ∂P) + 3 * Real.sqrt (variance Y P) ≤ 0) :
    IsChanceConstraintFeasible P Y (9 / 10) :=
  measureReal_le_zero_ge_nine_tenths_of_three_sigma hY h

end ChanceConstraints

/-! ### Smoothed variance regularization -/

section SmoothedVariance

/-- Smoothed variance-regularized deterministic chance-constraint surrogate
`μ + k * √(v + ε) - k * √ε`, removing the square-root singularity at `v = 0` for `ε > 0`. -/
noncomputable def smoothedChanceBound (k ε μ v : ℝ) : ℝ :=
  μ + k * Real.sqrt (v + ε) - k * Real.sqrt ε

/-- Definitional formula for `smoothedChanceBound`. -/
theorem smoothedChanceBound_def (k ε μ v : ℝ) :
    smoothedChanceBound k ε μ v = μ + k * Real.sqrt (v + ε) - k * Real.sqrt ε :=
  rfl

/-- At zero variance `v = 0`, `smoothedChanceBound` recovers the mean `μ` exactly for every
regularization parameter `ε`. -/
@[simp, grind =]
lemma smoothedChanceBound_zero_var (k ε μ : ℝ) :
    smoothedChanceBound k ε μ 0 = μ := by
  simp [smoothedChanceBound_def]

/-- At zero regularization `ε = 0`, `smoothedChanceBound` recovers the unregularized bound
`μ + k * √v`. -/
@[simp, grind =]
lemma smoothedChanceBound_zero_eps (k μ v : ℝ) :
    smoothedChanceBound k 0 μ v = μ + k * Real.sqrt v := by
  simp [smoothedChanceBound_def]

/-- The smoothed variance-regularized bound is always a relaxation of the unregularized bound
`μ + k * √v` for `k ≥ 0`, `ε ≥ 0`, and `v ≥ 0`. -/
theorem smoothedChanceBound_le_exact {k ε v : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε) (hv : 0 ≤ v) (μ : ℝ) :
    smoothedChanceBound k ε μ v ≤ μ + k * Real.sqrt v := by
  have hsubadd : Real.sqrt (v + ε) ≤ Real.sqrt v + Real.sqrt ε := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg ε), ?_⟩
    nlinarith [Real.sq_sqrt hv, Real.sq_sqrt hε,
      mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg ε)]
  rw [smoothedChanceBound_def]
  nlinarith

/-- Uniform approximation error bound: the gap between the exact bound `μ + k * √v` and
`smoothedChanceBound k ε μ v` is at most `k * √ε` for all `k ≥ 0`, `ε ≥ 0`, `v : ℝ`, and `μ`. -/
theorem exact_sub_smoothedChanceBound_le {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε) (μ v : ℝ) :
    (μ + k * Real.sqrt v) - smoothedChanceBound k ε μ v ≤ k * Real.sqrt ε := by
  have hmono : Real.sqrt v ≤ Real.sqrt (v + ε) := Real.sqrt_le_sqrt (by linarith)
  rw [smoothedChanceBound_def]
  nlinarith

/-- Pointwise convergence of the smoothed variance-regularized bound to `μ + k * √v` as
`ε → 0`. -/
theorem tendsto_smoothedChanceBound_zero (k μ v : ℝ) :
    Tendsto (fun ε ↦ smoothedChanceBound k ε μ v) (𝓝 0) (𝓝 (μ + k * Real.sqrt v)) := by
  have hcont : Continuous (fun ε : ℝ ↦ smoothedChanceBound k ε μ v) := by
    simp only [smoothedChanceBound_def]
    fun_prop
  simpa using hcont.tendsto 0

/-- Smoothness (`C^n` for every order `n : WithTop ℕ∞`, including `C^∞`) of
`v ↦ smoothedChanceBound k ε μ v` on the nonnegative variance half-line `[0, ∞)` whenever
`ε > 0`. -/
theorem contDiffOn_smoothedChanceBound_var {ε : ℝ} (hε : 0 < ε) {n : WithTop ℕ∞} (k μ : ℝ) :
    ContDiffOn ℝ n (fun v ↦ smoothedChanceBound k ε μ v) (Set.Ici 0) := by
  have hlin : ContDiffOn ℝ n (fun v : ℝ ↦ v + ε) (Set.Ici 0) :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hsqrt : ContDiffOn ℝ n (fun v : ℝ ↦ Real.sqrt (v + ε)) (Set.Ici 0) :=
    hlin.sqrt fun v (hv : 0 ≤ v) ↦ by linarith
  have heq : (fun v : ℝ ↦ smoothedChanceBound k ε μ v) =
      fun v : ℝ ↦ μ + k * Real.sqrt (v + ε) - k * Real.sqrt ε := by
    funext v; exact smoothedChanceBound_def k ε μ v
  rw [heq]
  exact (contDiffOn_const.add (contDiffOn_const.mul hsqrt)).sub contDiffOn_const

/-- Exact derivative of `v ↦ smoothedChanceBound k ε μ v` at any variance `v` with `0 < v + ε`. -/
theorem hasDerivAt_smoothedChanceBound {ε v : ℝ} (hpos : 0 < v + ε) (k μ : ℝ) :
    HasDerivAt (fun t ↦ smoothedChanceBound k ε μ t) (k / (2 * Real.sqrt (v + ε))) v := by
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + ε)) (1 / (2 * Real.sqrt (v + ε))) v := by
    simpa using ((hasDerivAt_id v).add_const ε).sqrt hpos.ne'
  have hfull : HasDerivAt (fun t : ℝ ↦ μ + k * Real.sqrt (t + ε) - k * Real.sqrt ε)
      (k * (1 / (2 * Real.sqrt (v + ε)))) v := by
    simpa using ((hsqrt.const_mul k).const_add μ).sub_const (k * Real.sqrt ε)
  have heq : (fun t : ℝ ↦ smoothedChanceBound k ε μ t) =
      fun t : ℝ ↦ μ + k * Real.sqrt (t + ε) - k * Real.sqrt ε := by
    funext t; exact smoothedChanceBound_def k ε μ t
  rw [heq]
  exact hfull.congr_deriv (by ring)

/-- Exact finite derivative of `v ↦ smoothedChanceBound k ε μ v` at zero variance `v = 0` for
every `ε > 0`, equal to `k / (2 * √ε)`. -/
theorem hasDerivAt_smoothedChanceBound_zero {ε : ℝ} (hε : 0 < ε) (k μ : ℝ) :
    HasDerivAt (fun v ↦ smoothedChanceBound k ε μ v) (k / (2 * Real.sqrt ε)) 0 := by
  simpa using hasDerivAt_smoothedChanceBound (v := 0) (by linarith : 0 < (0 : ℝ) + ε) k μ

end SmoothedVariance

end Papers.arxiv_2202_12158
