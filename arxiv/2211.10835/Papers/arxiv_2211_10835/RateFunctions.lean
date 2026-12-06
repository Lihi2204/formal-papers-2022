module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Benjamin
   Peherstorfer, Tobias Neckel, Frank Jenko, Hans-Joachim Bungartz, "Context-aware learning of
   hierarchies of low-fidelity models for multi-fidelity uncertainty quantification",
   arXiv:2211.10835v1, https://arxiv.org/abs/2211.10835. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Accuracy and Cost Rate Functions and Ratio-Objective Calculus for CA-MFMC

This module formalizes the accuracy and evaluation cost rate-function assumptions, the canonical
algebraic and exponential decay and growth rate families, stationary-point existence results for
rate combinations, and the univariate perspective-ratio optimization calculus underlying
context-aware multi-fidelity Monte Carlo (CA-MFMC) estimation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_10835.IsAccuracyRateFunction`: a positive, decreasing (`AntitoneOn`), twice
  continuously differentiable function $r : (0, \infty) \to \mathbb{R}$.
* `Papers.arxiv_2211_10835.SatisfiesAccuracyRateBound` and
  `Papers.arxiv_2211_10835.HasAccuracyRate`: correlation residual bound
  $1 - \rho(n)^2 \le c \, r(n)$ on $(0, \infty)$ with $c > 0$ and an accuracy rate function $r$.
* `Papers.arxiv_2211_10835.IsCostRateFunction`: a positive, increasing (`MonotoneOn`), twice
  continuously differentiable function $r : (0, \infty) \to \mathbb{R}$.
* `Papers.arxiv_2211_10835.SatisfiesCostRateBound` and
  `Papers.arxiv_2211_10835.HasCostRate`: evaluation cost bound $w(n) \le c \, r(n)$ on
  $(0, \infty)$ with $c > 0$ and a cost rate function $r$.
* `Papers.arxiv_2211_10835.algebraicDecayRate`, `Papers.arxiv_2211_10835.expDecayRate`,
  `Papers.arxiv_2211_10835.algebraicGrowthRate`, `Papers.arxiv_2211_10835.expGrowthRate`:
  canonical rate families $n^{-\alpha}$, $e^{-\alpha n}$, $n^{\beta}$, and $e^{\beta n}$, together
  with first and second derivatives, rate-predicate membership, strict convexity/concavity, and
  stationary-point existence for combined objectives.
* `Papers.arxiv_2211_10835.ratioObjective`: univariate ratio objective
  $u(n) = \frac{1}{P - n} h(n)$ on $[1, P - 1]$ for budget parameter $P \ge 2$, with first and
  second derivative identities, unique global minimizer theorems under strict convexity of $h$ and
  under positive second derivative $h'' > 0$, and budget-independent upper bounds
  $n^* \le \max(1, \bar{n})$.
* `Papers.arxiv_2211_10835.counterexample_remark1_strictConvex_secondDeriv_zero`: concrete smooth
  strictly convex accuracy rate $r_a(n) = (n^2 + 2) e^{-n}$ and convex linear cost rate $r_c(n) = n$
  satisfying the rate assumptions whose combined second derivative vanishes at $n = 2$, while the
  associated ratio objective still admits a unique global minimizer via strict convexity.

## Source correspondence

* Assumption 1 (`sections/03_ca_mfmc.tex`): `IsAccuracyRateFunction`,
  `SatisfiesAccuracyRateBound`, `HasAccuracyRate`.
* Assumption 2 (`sections/03_ca_mfmc.tex`): `IsCostRateFunction`, `SatisfiesCostRateBound`,
  `HasCostRate`.
* Canonical rate examples: `isAccuracyRateFunction_algebraicDecayRate`,
  `strictConvexOn_algebraicDecayRate`, `isAccuracyRateFunction_expDecayRate`,
  `strictConvexOn_expDecayRate`, `isCostRateFunction_algebraicGrowthRate`,
  `strictConvexOn_algebraicGrowthRate`, `convexOn_algebraicGrowthRate`,
  `strictConcaveOn_algebraicGrowthRate`, `isCostRateFunction_expGrowthRate`,
  `strictConvexOn_expGrowthRate`.
* Eq. (3.5) and Proposition 4 (general ratio-objective calculus engine): `ratioObjective`,
  `deriv_ratioObjective`, `iteratedDeriv_two_ratioObjective`,
  `existsUnique_isMinOn_ratioObjective_of_strictConvexOn`,
  `existsUnique_isMinOn_ratioObjective_of_iteratedDeriv_two_pos`,
  `existsUnique_stationary_point_of_iteratedDeriv_two_pos`,
  `le_max_one_of_isMinOn_ratioObjective`, `existsUnique_isMinOn_ratioObjective_and_le_max_one`.
* Convexity remark for single-model objective: `pos_comb_iteratedDeriv_two_of_convexOn`,
  `strictConvexOn_comb_of_strictConvexOn_convexOn`,
  `counterexample_remark1_strictConvex_secondDeriv_zero`.

## Formalization Notes

* In the single-model convexity subsection, Remark 1 following Proposition 1
  states that strict convexity of $r_{a,1}$ together with convexity of $r_{c,1}$ suffices for the
  strict second-derivative inequality $c_{a,1} r_{a,1}''(n_1) + c_{c,1} r_{c,1}''(n_1) > 0$ on
  $[1, p - 1]$. For general twice continuously differentiable strictly convex accuracy rates,
  $r_{a,1}''$ is nonnegative and cannot vanish on any nonempty open interval, yet it may vanish at
  isolated points: taking $r_{a,1}(n) = (n^2 + 2) e^{-n}$ and $r_{c,1}(n) = n$ yields
  $r_{a,1}''(2) = (2 - 2)^2 e^{-2} = 0$ and $r_{c,1}''(2) = 0$
  (`counterexample_remark1_strictConvex_secondDeriv_zero`). For all canonical algebraic and
  exponential rate families in the paper, $r_{a,1}'' > 0$ holds everywhere on $(0, \infty)$;
  moreover, strict convexity of $h_1 = c_{a,1} r_{a,1} + c_{c,1} r_{c,1}$ directly guarantees a
  unique global minimizer of $u_1$ on $[1, p - 1]$ even when $h_1''$ vanishes at isolated points
  (`existsUnique_isMinOn_ratioObjective_of_strictConvexOn`).
-/

public section

namespace Papers.arxiv_2211_10835

/-! ### Smoothness helpers on $(0, \infty)$ -/

private lemma differentiableOn_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) : DifferentiableOn ℝ (deriv f) (Set.Ioi 0) := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.Ioi 0)) (Set.Ioi 0) :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) isOpen_Ioi.uniqueDiffOn
  exact hd.congr fun _ hx ↦ by rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx, iteratedDeriv_one]

private lemma differentiableAt_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv f) x :=
  (differentiableOn_deriv_of_contDiffOn_two hf).differentiableAt (isOpen_Ioi.mem_nhds hx)

private lemma continuousOn_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) : ContinuousOn (deriv f) (Set.Ioi 0) :=
  (differentiableOn_deriv_of_contDiffOn_two hf).continuousOn

/-! ### Accuracy and evaluation cost rate predicates -/

/-- An accuracy rate function on $(0, \infty)$ is twice continuously differentiable, strictly
positive, and decreasing (`AntitoneOn`) on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
def IsAccuracyRateFunction (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 r (Set.Ioi 0) ∧ (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ AntitoneOn r (Set.Ioi 0)

theorem isAccuracyRateFunction_def (r : ℝ → ℝ) :
    IsAccuracyRateFunction r = (ContDiffOn ℝ 2 r (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ AntitoneOn r (Set.Ioi 0)) := by rfl

@[simp, grind =]
theorem isAccuracyRateFunction_iff {r : ℝ → ℝ} :
    IsAccuracyRateFunction r ↔ ContDiffOn ℝ 2 r (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ AntitoneOn r (Set.Ioi 0) := by rfl

/-- An accuracy rate function is twice continuously differentiable on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.contDiffOn {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) :
    ContDiffOn ℝ 2 r (Set.Ioi 0) := hr.1

/-- An accuracy rate function is strictly positive on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.pos {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) {x : ℝ}
    (hx : 0 < x) : 0 < r x := hr.2.1 x hx

/-- An accuracy rate function is nonnegative on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.nonneg {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) {x : ℝ}
    (hx : 0 < x) : 0 ≤ r x := (hr.pos hx).le

/-- An accuracy rate function is decreasing (`AntitoneOn`) on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.antitoneOn {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) :
    AntitoneOn r (Set.Ioi 0) := hr.2.2

/-- An accuracy rate function is continuous on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.continuousOn {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) :
    ContinuousOn r (Set.Ioi 0) := hr.contDiffOn.continuousOn

/-- An accuracy rate function is twice continuously differentiable at every $x > 0$. -/
theorem IsAccuracyRateFunction.contDiffAt {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) {x : ℝ}
    (hx : 0 < x) : ContDiffAt ℝ 2 r x := hr.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hx)

/-- An accuracy rate function is differentiable on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.differentiableOn {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) :
    DifferentiableOn ℝ r (Set.Ioi 0) := hr.contDiffOn.differentiableOn (by decide)

/-- An accuracy rate function is differentiable at every $x > 0$. -/
theorem IsAccuracyRateFunction.differentiableAt {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ r x := (hr.contDiffAt hx).differentiableAt (by decide)

/-- The first derivative of an accuracy rate function is differentiable at every $x > 0$. -/
theorem IsAccuracyRateFunction.differentiableAt_deriv {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (deriv r) x :=
  differentiableAt_deriv_of_contDiffOn_two hr.contDiffOn hx

/-- The first derivative of an accuracy rate function is nonpositive on $(0, \infty)$. -/
theorem IsAccuracyRateFunction.deriv_nonpos {r : ℝ → ℝ} (hr : IsAccuracyRateFunction r) {x : ℝ}
    (hx : 0 < x) : deriv r x ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]; exact hr.antitoneOn.derivWithin_nonpos

/-- A correlation function $\rho : \mathbb{R} \to \mathbb{R}$ satisfies an accuracy rate bound with
constant $c > 0$ and accuracy rate function $r$ if $1 - \rho(n)^2 \le c \, r(n)$ for all $n > 0$. -/
@[nolint defsWithUnderscore]
def SatisfiesAccuracyRateBound (ρ : ℝ → ℝ) (c : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < c ∧ IsAccuracyRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), 1 - ρ n ^ 2 ≤ c * r n

theorem satisfiesAccuracyRateBound_def (ρ : ℝ → ℝ) (c : ℝ) (r : ℝ → ℝ) :
    SatisfiesAccuracyRateBound ρ c r =
      (0 < c ∧ IsAccuracyRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), 1 - ρ n ^ 2 ≤ c * r n) := by rfl

@[simp, grind =]
theorem satisfiesAccuracyRateBound_iff {ρ : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ} :
    SatisfiesAccuracyRateBound ρ c r ↔
      0 < c ∧ IsAccuracyRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), 1 - ρ n ^ 2 ≤ c * r n := by rfl

/-- Positivity of the constant in `SatisfiesAccuracyRateBound`. -/
theorem SatisfiesAccuracyRateBound.c_pos {ρ : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesAccuracyRateBound ρ c r) : 0 < c := h.1

/-- Rate-function regularity and monotonicity from `SatisfiesAccuracyRateBound`. -/
theorem SatisfiesAccuracyRateBound.isAccuracyRateFunction {ρ : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesAccuracyRateBound ρ c r) : IsAccuracyRateFunction r := h.2.1

/-- Pointwise correlation residual bound from `SatisfiesAccuracyRateBound` at $n > 0$. -/
theorem SatisfiesAccuracyRateBound.bound {ρ : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesAccuracyRateBound ρ c r) {n : ℝ} (hn : 0 < n) : 1 - ρ n ^ 2 ≤ c * r n :=
  h.2.2 n hn

/-- Existential accuracy rate predicate asserting the existence of $c > 0$ and an accuracy rate
function $r$ bounding $1 - \rho(n)^2 \le c \, r(n)$ on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
def HasAccuracyRate (ρ : ℝ → ℝ) : Prop := ∃ c r, SatisfiesAccuracyRateBound ρ c r

theorem hasAccuracyRate_def (ρ : ℝ → ℝ) :
    HasAccuracyRate ρ = ∃ c r, SatisfiesAccuracyRateBound ρ c r := by rfl

@[simp, grind =]
theorem hasAccuracyRate_iff {ρ : ℝ → ℝ} :
    HasAccuracyRate ρ ↔ ∃ c r, SatisfiesAccuracyRateBound ρ c r := by rfl

/-- An evaluation cost rate function on $(0, \infty)$ is twice continuously differentiable,
strictly positive, and increasing (`MonotoneOn`) on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
def IsCostRateFunction (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 r (Set.Ioi 0) ∧ (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ MonotoneOn r (Set.Ioi 0)

theorem isCostRateFunction_def (r : ℝ → ℝ) :
    IsCostRateFunction r = (ContDiffOn ℝ 2 r (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ MonotoneOn r (Set.Ioi 0)) := by rfl

@[simp, grind =]
theorem isCostRateFunction_iff {r : ℝ → ℝ} :
    IsCostRateFunction r ↔ ContDiffOn ℝ 2 r (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < r x) ∧ MonotoneOn r (Set.Ioi 0) := by rfl

/-- A cost rate function is twice continuously differentiable on $(0, \infty)$. -/
theorem IsCostRateFunction.contDiffOn {r : ℝ → ℝ} (hr : IsCostRateFunction r) :
    ContDiffOn ℝ 2 r (Set.Ioi 0) := hr.1

/-- A cost rate function is strictly positive on $(0, \infty)$. -/
theorem IsCostRateFunction.pos {r : ℝ → ℝ} (hr : IsCostRateFunction r) {x : ℝ} (hx : 0 < x) :
    0 < r x := hr.2.1 x hx

/-- A cost rate function is nonnegative on $(0, \infty)$. -/
theorem IsCostRateFunction.nonneg {r : ℝ → ℝ} (hr : IsCostRateFunction r) {x : ℝ} (hx : 0 < x) :
    0 ≤ r x := (hr.pos hx).le

/-- A cost rate function is increasing (`MonotoneOn`) on $(0, \infty)$. -/
theorem IsCostRateFunction.monotoneOn {r : ℝ → ℝ} (hr : IsCostRateFunction r) :
    MonotoneOn r (Set.Ioi 0) := hr.2.2

/-- A cost rate function is continuous on $(0, \infty)$. -/
theorem IsCostRateFunction.continuousOn {r : ℝ → ℝ} (hr : IsCostRateFunction r) :
    ContinuousOn r (Set.Ioi 0) := hr.contDiffOn.continuousOn

/-- A cost rate function is twice continuously differentiable at every $x > 0$. -/
theorem IsCostRateFunction.contDiffAt {r : ℝ → ℝ} (hr : IsCostRateFunction r) {x : ℝ}
    (hx : 0 < x) : ContDiffAt ℝ 2 r x := hr.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hx)

/-- A cost rate function is differentiable on $(0, \infty)$. -/
theorem IsCostRateFunction.differentiableOn {r : ℝ → ℝ} (hr : IsCostRateFunction r) :
    DifferentiableOn ℝ r (Set.Ioi 0) := hr.contDiffOn.differentiableOn (by decide)

/-- A cost rate function is differentiable at every $x > 0$. -/
theorem IsCostRateFunction.differentiableAt {r : ℝ → ℝ} (hr : IsCostRateFunction r) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ r x := (hr.contDiffAt hx).differentiableAt (by decide)

/-- The first derivative of a cost rate function is differentiable at every $x > 0$. -/
theorem IsCostRateFunction.differentiableAt_deriv {r : ℝ → ℝ} (hr : IsCostRateFunction r)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (deriv r) x :=
  differentiableAt_deriv_of_contDiffOn_two hr.contDiffOn hx

/-- The first derivative of an evaluation cost rate function is nonnegative on $(0, \infty)$. -/
theorem IsCostRateFunction.deriv_nonneg {r : ℝ → ℝ} (hr : IsCostRateFunction r) {x : ℝ}
    (hx : 0 < x) : 0 ≤ deriv r x := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]; exact hr.monotoneOn.derivWithin_nonneg

/-- An evaluation cost function $w : \mathbb{R} \to \mathbb{R}$ satisfies a cost rate bound with
constant $c > 0$ and cost rate function $r$ if $w(n) \le c \, r(n)$ for all $n > 0$. -/
@[nolint defsWithUnderscore]
def SatisfiesCostRateBound (w : ℝ → ℝ) (c : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < c ∧ IsCostRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), w n ≤ c * r n

theorem satisfiesCostRateBound_def (w : ℝ → ℝ) (c : ℝ) (r : ℝ → ℝ) :
    SatisfiesCostRateBound w c r =
      (0 < c ∧ IsCostRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), w n ≤ c * r n) := by rfl

@[simp, grind =]
theorem satisfiesCostRateBound_iff {w : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ} :
    SatisfiesCostRateBound w c r ↔
      0 < c ∧ IsCostRateFunction r ∧ ∀ n ∈ Set.Ioi (0 : ℝ), w n ≤ c * r n := by rfl

/-- Positivity of the constant in `SatisfiesCostRateBound`. -/
theorem SatisfiesCostRateBound.c_pos {w : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesCostRateBound w c r) : 0 < c := h.1

/-- Rate-function regularity and monotonicity from `SatisfiesCostRateBound`. -/
theorem SatisfiesCostRateBound.isCostRateFunction {w : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesCostRateBound w c r) : IsCostRateFunction r := h.2.1

/-- Pointwise evaluation cost bound from `SatisfiesCostRateBound` at $n > 0$. -/
theorem SatisfiesCostRateBound.bound {w : ℝ → ℝ} {c : ℝ} {r : ℝ → ℝ}
    (h : SatisfiesCostRateBound w c r) {n : ℝ} (hn : 0 < n) : w n ≤ c * r n := h.2.2 n hn

/-- Existential evaluation cost rate predicate asserting the existence of $c > 0$ and a cost rate
function $r$ bounding $w(n) \le c \, r(n)$ on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
def HasCostRate (w : ℝ → ℝ) : Prop := ∃ c r, SatisfiesCostRateBound w c r

theorem hasCostRate_def (w : ℝ → ℝ) :
    HasCostRate w = ∃ c r, SatisfiesCostRateBound w c r := by rfl

@[simp, grind =]
theorem hasCostRate_iff {w : ℝ → ℝ} :
    HasCostRate w ↔ ∃ c r, SatisfiesCostRateBound w c r := by rfl

/-! ### Canonical algebraic and exponential rate families -/

/-- Canonical algebraic accuracy decay rate $r_{a}(n) = n^{-\alpha}$. -/
@[nolint defsWithUnderscore]
noncomputable def algebraicDecayRate (α : ℝ) (n : ℝ) : ℝ := n ^ (-α)

theorem algebraicDecayRate_def (α : ℝ) : algebraicDecayRate α = fun n ↦ n ^ (-α) := by rfl

@[simp, grind =]
theorem algebraicDecayRate_apply (α n : ℝ) : algebraicDecayRate α n = n ^ (-α) := by rfl

/-- Canonical exponential accuracy decay rate $r_{a}(n) = \exp(-\alpha n)$. -/
@[nolint defsWithUnderscore]
noncomputable def expDecayRate (α : ℝ) (n : ℝ) : ℝ := Real.exp (-α * n)

theorem expDecayRate_def (α : ℝ) : expDecayRate α = fun n ↦ Real.exp (-α * n) := by rfl

@[simp, grind =]
theorem expDecayRate_apply (α n : ℝ) : expDecayRate α n = Real.exp (-α * n) := by rfl

/-- Canonical algebraic evaluation cost growth rate $r_{c}(n) = n^{\beta}$. -/
@[nolint defsWithUnderscore]
noncomputable def algebraicGrowthRate (β : ℝ) (n : ℝ) : ℝ := n ^ β

theorem algebraicGrowthRate_def (β : ℝ) : algebraicGrowthRate β = fun n ↦ n ^ β := by rfl

@[simp, grind =]
theorem algebraicGrowthRate_apply (β n : ℝ) : algebraicGrowthRate β n = n ^ β := by rfl

/-- Canonical exponential evaluation cost growth rate $r_{c}(n) = \exp(\beta n)$. -/
@[nolint defsWithUnderscore]
noncomputable def expGrowthRate (β : ℝ) (n : ℝ) : ℝ := Real.exp (β * n)

theorem expGrowthRate_def (β : ℝ) : expGrowthRate β = fun n ↦ Real.exp (β * n) := by rfl

@[simp, grind =]
theorem expGrowthRate_apply (β n : ℝ) : expGrowthRate β n = Real.exp (β * n) := by rfl

/-! #### Derivatives and properties of `algebraicGrowthRate` and `algebraicDecayRate` -/

private lemma hasDerivAt_algebraicGrowthRate (β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (algebraicGrowthRate β) (β * x ^ (β - 1)) x :=
  algebraicGrowthRate_def β ▸ Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.ne')

/-- First derivative of the algebraic growth rate $n^{\beta}$ at $x > 0$. -/
theorem deriv_algebraicGrowthRate (β : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (algebraicGrowthRate β) x = β * x ^ (β - 1) :=
  (hasDerivAt_algebraicGrowthRate β hx).deriv

/-- Second derivative of the algebraic growth rate $n^{\beta}$ at $x > 0$. -/
theorem iteratedDeriv_two_algebraicGrowthRate (β : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (algebraicGrowthRate β) x = β * (β - 1) * x ^ (β - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (algebraicGrowthRate β) =ᶠ[nhds x] fun y ↦ β * y ^ (β - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using deriv_algebraicGrowthRate β hy
  rw [heq.deriv_eq, ((Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hx.ne')).const_mul β).deriv]
  ring_nf

/-- Smoothness of `algebraicGrowthRate` on $(0, \infty)$. -/
theorem contDiffOn_algebraicGrowthRate (β : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (algebraicGrowthRate β) (Set.Ioi 0) :=
  fun _ hx ↦ (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt

/-- First derivative of the algebraic decay rate $n^{-\alpha}$ at $x > 0$. -/
theorem deriv_algebraicDecayRate (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (algebraicDecayRate α) x = -α * x ^ (-α - 1) := deriv_algebraicGrowthRate (-α) hx

/-- Second derivative of the algebraic decay rate $n^{-\alpha}$ at $x > 0$. -/
theorem iteratedDeriv_two_algebraicDecayRate (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (algebraicDecayRate α) x = α * (α + 1) * x ^ (-α - 2) := by
  rw [show algebraicDecayRate α = algebraicGrowthRate (-α) from rfl,
    iteratedDeriv_two_algebraicGrowthRate (-α) hx]; ring

/-- Smoothness of `algebraicDecayRate` on $(0, \infty)$. -/
theorem contDiffOn_algebraicDecayRate (α : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (algebraicDecayRate α) (Set.Ioi 0) := contDiffOn_algebraicGrowthRate (-α)

/-- For $\alpha > 0$, the second derivative of $n^{-\alpha}$ is strictly positive on
$(0, \infty)$. -/
theorem iteratedDeriv_two_algebraicDecayRate_pos {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    0 < iteratedDeriv 2 (algebraicDecayRate α) x := by
  rw [iteratedDeriv_two_algebraicDecayRate α hx]; positivity

/-- For $\alpha > 0$, the algebraic decay rate $n^{-\alpha}$ satisfies `IsAccuracyRateFunction`. -/
theorem isAccuracyRateFunction_algebraicDecayRate {α : ℝ} (hα : 0 < α) :
    IsAccuracyRateFunction (algebraicDecayRate α) := by
  have hc2 : ContDiffOn ℝ 2 (algebraicDecayRate α) (Set.Ioi 0) := contDiffOn_algebraicDecayRate α
  refine ⟨hc2, fun x hx ↦ Real.rpow_pos_of_pos hx (-α), ?_⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hc2.continuousOn
    ((hc2.differentiableOn (by decide)).mono interior_subset) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_algebraicDecayRate α hx]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hx _).le

/-- For $\alpha > 0$, the algebraic decay rate $n^{-\alpha}$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_algebraicDecayRate {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioi 0) (algebraicDecayRate α) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (contDiffOn_algebraicDecayRate (k := 2) α).continuousOn fun x hx ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_two_algebraicDecayRate_pos hα hx

/-- For $\beta > 0$, the algebraic growth rate $n^{\beta}$ satisfies `IsCostRateFunction`. -/
theorem isCostRateFunction_algebraicGrowthRate {β : ℝ} (hβ : 0 < β) :
    IsCostRateFunction (algebraicGrowthRate β) :=
  ⟨contDiffOn_algebraicGrowthRate β, fun _ hx ↦ Real.rpow_pos_of_pos hx β,
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hxy hβ.le⟩

/-- For $\beta > 1$, the second derivative of $n^{\beta}$ is strictly positive on $(0, \infty)$. -/
theorem iteratedDeriv_two_algebraicGrowthRate_pos {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : 0 < x) :
    0 < iteratedDeriv 2 (algebraicGrowthRate β) x := by
  rw [iteratedDeriv_two_algebraicGrowthRate β hx]
  have h1 : 0 < β - 1 := sub_pos.mpr hβ
  have h0 : 0 < β := zero_lt_one.trans hβ
  positivity

/-- For $\beta > 1$, the algebraic growth rate $n^{\beta}$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_algebraicGrowthRate {β : ℝ} (hβ : 1 < β) :
    StrictConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate β) :=
  (strictConvexOn_rpow hβ).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- For $\beta \ge 1$, the second derivative of $n^{\beta}$ is nonnegative on $(0, \infty)$. -/
theorem iteratedDeriv_two_algebraicGrowthRate_nonneg {β : ℝ} (hβ : 1 ≤ β) {x : ℝ} (hx : 0 < x) :
    0 ≤ iteratedDeriv 2 (algebraicGrowthRate β) x := by
  rw [iteratedDeriv_two_algebraicGrowthRate β hx]
  have h1 : 0 ≤ β - 1 := sub_nonneg.mpr hβ
  have h0 : 0 ≤ β := zero_le_one.trans hβ
  positivity

/-- For $\beta \ge 1$, the algebraic growth rate $n^{\beta}$ is convex on $(0, \infty)$. -/
theorem convexOn_algebraicGrowthRate {β : ℝ} (hβ : 1 ≤ β) :
    ConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate β) :=
  (convexOn_rpow hβ).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- For $0 < \beta < 1$, the second derivative of $n^{\beta}$ is strictly negative on
$(0, \infty)$. -/
theorem iteratedDeriv_two_algebraicGrowthRate_neg {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {x : ℝ}
    (hx : 0 < x) : iteratedDeriv 2 (algebraicGrowthRate β) x < 0 := by
  rw [iteratedDeriv_two_algebraicGrowthRate β hx]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ₀ (sub_neg.mpr hβ₁))
    (Real.rpow_pos_of_pos hx (β - 2))

/-- For $0 < \beta < 1$, the algebraic growth rate $n^{\beta}$ is strictly concave on
$(0, \infty)$. -/
theorem strictConcaveOn_algebraicGrowthRate {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (algebraicGrowthRate β) :=
  (Real.strictConcaveOn_rpow hβ₀ hβ₁).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-! #### Derivatives and properties of `expGrowthRate` and `expDecayRate` -/

private lemma hasDerivAt_expGrowthRate (β x : ℝ) :
    HasDerivAt (expGrowthRate β) (β * Real.exp (β * x)) x := by
  rw [expGrowthRate_def]
  have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by simpa using (hasDerivAt_id x).const_mul β
  convert hlin.exp using 1
  ring

/-- First derivative of the exponential growth rate $\exp(\beta x)$. -/
theorem deriv_expGrowthRate (β x : ℝ) :
    deriv (expGrowthRate β) x = β * Real.exp (β * x) :=
  (hasDerivAt_expGrowthRate β x).deriv

/-- Second derivative of the exponential growth rate $\exp(\beta x)$. -/
theorem iteratedDeriv_two_expGrowthRate (β x : ℝ) :
    iteratedDeriv 2 (expGrowthRate β) x = β ^ 2 * Real.exp (β * x) := by
  have heq : deriv (expGrowthRate β) = fun y ↦ β * expGrowthRate β y :=
    funext (deriv_expGrowthRate β)
  have hd : HasDerivAt (fun y ↦ β * expGrowthRate β y) (β * (β * Real.exp (β * x))) x :=
    (hasDerivAt_expGrowthRate β x).const_mul β
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hd.deriv]
  ring

/-- Global smoothness of `expGrowthRate`. -/
theorem contDiff_expGrowthRate (β : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (expGrowthRate β) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- First derivative of the exponential decay rate $\exp(-\alpha x)$. -/
theorem deriv_expDecayRate (α x : ℝ) :
    deriv (expDecayRate α) x = -α * Real.exp (-α * x) :=
  deriv_expGrowthRate (-α) x

/-- Second derivative of the exponential decay rate $\exp(-\alpha x)$. -/
theorem iteratedDeriv_two_expDecayRate (α x : ℝ) :
    iteratedDeriv 2 (expDecayRate α) x = α ^ 2 * Real.exp (-α * x) := by
  calc
    iteratedDeriv 2 (expDecayRate α) x = (-α) ^ 2 * Real.exp (-α * x) :=
      iteratedDeriv_two_expGrowthRate (-α) x
    _ = α ^ 2 * Real.exp (-α * x) := by ring

/-- Global smoothness of `expDecayRate`. -/
theorem contDiff_expDecayRate (α : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (expDecayRate α) :=
  contDiff_expGrowthRate (-α)

/-- For $\alpha > 0$, the second derivative of $\exp(-\alpha x)$ is strictly positive. -/
theorem iteratedDeriv_two_expDecayRate_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 < iteratedDeriv 2 (expDecayRate α) x := by
  rw [iteratedDeriv_two_expDecayRate]; positivity

/-- For $\alpha > 0$, the exponential decay rate $\exp(-\alpha n)$ satisfies
`IsAccuracyRateFunction`. -/
theorem isAccuracyRateFunction_expDecayRate {α : ℝ} (hα : 0 < α) :
    IsAccuracyRateFunction (expDecayRate α) :=
  ⟨(contDiff_expDecayRate α).contDiffOn, fun _ _ ↦ Real.exp_pos _,
    fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith)⟩

/-- For $\alpha > 0$, the exponential decay rate $\exp(-\alpha n)$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_expDecayRate {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioi 0) (expDecayRate α) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (contDiff_expDecayRate (k := 2) α).continuous.continuousOn fun x _ ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_two_expDecayRate_pos hα x

/-- For $\beta > 0$, the second derivative of $\exp(\beta x)$ is strictly positive. -/
theorem iteratedDeriv_two_expGrowthRate_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < iteratedDeriv 2 (expGrowthRate β) x := by
  rw [iteratedDeriv_two_expGrowthRate]; positivity

/-- For $\beta > 0$, the exponential growth rate $\exp(\beta n)$ satisfies `IsCostRateFunction`. -/
theorem isCostRateFunction_expGrowthRate {β : ℝ} (hβ : 0 < β) :
    IsCostRateFunction (expGrowthRate β) :=
  ⟨(contDiff_expGrowthRate β).contDiffOn, fun _ _ ↦ Real.exp_pos _,
    fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith)⟩

/-- For $\beta > 0$, the exponential growth rate $\exp(\beta n)$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_expGrowthRate {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (Set.Ioi 0) (expGrowthRate β) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (contDiff_expGrowthRate (k := 2) β).continuous.continuousOn fun x _ ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_two_expGrowthRate_pos hβ x

/-! ### Stationary points for canonical rate combinations -/

/-- Closed-form stationary point
$\bar{n} = \left(\frac{c_a \alpha}{c_c \beta}\right)^{1/(\alpha+\beta)}$ for combining algebraic
decay $n^{-\alpha}$ ($\alpha > 0$) and algebraic growth $n^{\beta}$ ($\beta > 0$) with weights
$c_a, c_c > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def algebraicPairStationaryPoint (c_a α c_c β : ℝ) : ℝ :=
  (c_a * α / (c_c * β)) ^ (1 / (α + β))

theorem algebraicPairStationaryPoint_def (c_a α c_c β : ℝ) :
    algebraicPairStationaryPoint c_a α c_c β = (c_a * α / (c_c * β)) ^ (1 / (α + β)) := by rfl

@[simp, grind =]
theorem algebraicPairStationaryPoint_apply (c_a α c_c β : ℝ) :
    algebraicPairStationaryPoint c_a α c_c β = (c_a * α / (c_c * β)) ^ (1 / (α + β)) := by rfl

/-- Positivity of `algebraicPairStationaryPoint` for $c_a, \alpha, c_c, \beta > 0$. -/
theorem algebraicPairStationaryPoint_pos {c_a α c_c β : ℝ} (hca : 0 < c_a) (hα : 0 < α)
    (hcc : 0 < c_c) (hβ : 0 < β) : 0 < algebraicPairStationaryPoint c_a α c_c β := by
  rw [algebraicPairStationaryPoint_def]; positivity

/-- Exact stationary-point identity for `algebraicPairStationaryPoint`. -/
theorem stationary_eq_zero_algebraicPairStationaryPoint {c_a α c_c β : ℝ} (hca : 0 < c_a)
    (hα : 0 < α) (hcc : 0 < c_c) (hβ : 0 < β) :
    c_a * deriv (algebraicDecayRate α) (algebraicPairStationaryPoint c_a α c_c β) +
      c_c * deriv (algebraicGrowthRate β) (algebraicPairStationaryPoint c_a α c_c β) = 0 := by
  set nBar := algebraicPairStationaryPoint c_a α c_c β
  have hn : 0 < nBar := algebraicPairStationaryPoint_pos hca hα hcc hβ
  rw [deriv_algebraicDecayRate α hn, deriv_algebraicGrowthRate β hn]
  have hsum : 0 < α + β := by linarith
  have hratio_pos : 0 < c_a * α / (c_c * β) := by positivity
  have hrpow_sum : nBar ^ (α + β) = c_a * α / (c_c * β) := by
    dsimp [nBar, algebraicPairStationaryPoint]
    rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hsum.ne', Real.rpow_one]
  have hsplit : nBar ^ (β - 1) = nBar ^ (-α - 1) * nBar ^ (α + β) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  rw [hsplit, hrpow_sum]
  have hcb_ne : c_c * β ≠ 0 := by positivity
  field_simp [hcb_ne]
  ring

/-- Existence of a positive stationary point for combining algebraic decay $n^{-\alpha}$
($\alpha > 0$) and algebraic growth $n^{\beta}$ ($\beta > 0$) with $c_a, c_c > 0$. -/
theorem exists_stationary_algebraicDecay_algebraicGrowth {c_a α c_c β : ℝ} (hca : 0 < c_a)
    (hα : 0 < α) (hcc : 0 < c_c) (hβ : 0 < β) :
    ∃ nBar ∈ Set.Ioi (0 : ℝ),
      c_a * deriv (algebraicDecayRate α) nBar + c_c * deriv (algebraicGrowthRate β) nBar = 0 :=
  ⟨algebraicPairStationaryPoint c_a α c_c β,
    algebraicPairStationaryPoint_pos hca hα hcc hβ,
    stationary_eq_zero_algebraicPairStationaryPoint hca hα hcc hβ⟩

/-- Existence of a positive stationary point for combining exponential decay $\exp(-\alpha n)$
($\alpha > 0$) and superlinear algebraic growth $n^{\beta}$ ($\beta > 1$) with $c_a, c_c > 0$,
proved via the intermediate value theorem. -/
theorem exists_stationary_expDecay_algebraicGrowth {c_a α c_c β : ℝ} (hca : 0 < c_a)
    (hα : 0 < α) (hcc : 0 < c_c) (hβ : 1 < β) :
    ∃ nBar ∈ Set.Ioi (0 : ℝ),
      c_a * deriv (expDecayRate α) nBar + c_c * deriv (algebraicGrowthRate β) nBar = 0 := by
  let g : ℝ → ℝ := fun x ↦ -c_a * α * Real.exp (-α * x) + c_c * β * x ^ (β - 1)
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_rpow_const hβ1.le))
  have hg0 : g 0 < 0 := by
    simp only [g, mul_zero, Real.exp_zero, mul_one, Real.zero_rpow hβ1.ne']; nlinarith
  obtain ⟨ε, hε, hε_neg⟩ :=
    Metric.eventually_nhds_iff.mp (hg_cont.continuousAt.eventually (gt_mem_nhds hg0))
  set a : ℝ := ε / 2
  have ha_pos : 0 < a := half_pos hε
  have ha_neg : g a < 0 :=
    hε_neg (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact half_lt_self hε)
  have htend_top : Filter.Tendsto (fun x : ℝ ↦ c_c * β * x ^ (β - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hcc hβ0) (tendsto_rpow_atTop hβ1)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (htend_top.eventually (Filter.eventually_ge_atTop (c_a * α + 1)))
  set b : ℝ := max a (max 1 B)
  have hab : a ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hexp_le_one : Real.exp (-α * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb_pos_val : 0 < g b := by
    have hlarge := hB b (le_trans (le_max_right 1 B) (le_max_right a _))
    have hexp_bound : -c_a * α * Real.exp (-α * b) ≥ -c_a * α := by
      nlinarith [mul_pos hca hα, Real.exp_pos (-α * b)]
    dsimp [g]; linarith
  obtain ⟨nBar, hnBar_mem, hnBar_eq⟩ :=
    intermediate_value_Icc hab hg_cont.continuousOn ⟨ha_neg.le, hb_pos_val.le⟩
  have hnBar_pos : 0 < nBar := lt_of_lt_of_le ha_pos hnBar_mem.1
  refine ⟨nBar, hnBar_pos, ?_⟩
  rw [deriv_expDecayRate α nBar, deriv_algebraicGrowthRate β hnBar_pos]
  calc
    c_a * (-α * Real.exp (-α * nBar)) + c_c * (β * nBar ^ (β - 1)) = g nBar := by dsimp [g]; ring
    _ = 0 := hnBar_eq

/-! ### Convexity and second-derivative helpers -/

/-- The second derivative of a twice continuously differentiable convex function on $(0, \infty)$
is nonnegative everywhere on $(0, \infty)$. -/
theorem iteratedDeriv_two_nonneg_of_convexOn {r : ℝ → ℝ} (hr_diff : ContDiffOn ℝ 2 r (Set.Ioi 0))
    (hr_conv : ConvexOn ℝ (Set.Ioi 0) r) {x : ℝ} (hx : 0 < x) :
    0 ≤ iteratedDeriv 2 r x := by
  have hmono : MonotoneOn (deriv r) (Set.Ioi 0) :=
    hr_conv.monotoneOn_deriv fun y hy ↦
      (hr_diff.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by decide)
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hmono.derivWithin_nonneg

/-- If $r_c$ is $C^2$ and convex on $(0, \infty)$ and $r_a''(x) > 0$ on $s \subseteq (0, \infty)$,
then $c_a r_a''(x) + c_c r_c''(x) > 0$ on $s$ for all $c_a > 0$ and $c_c \ge 0$. -/
theorem pos_comb_iteratedDeriv_two_of_convexOn {r_a r_c : ℝ → ℝ} {s : Set ℝ} {c_a c_c : ℝ}
    (hs : s ⊆ Set.Ioi 0) (hca : 0 < c_a) (hcc : 0 ≤ c_c)
    (hrc : ContDiffOn ℝ 2 r_c (Set.Ioi 0))
    (hra_pos : ∀ x ∈ s, 0 < iteratedDeriv 2 r_a x) (hrc_conv : ConvexOn ℝ (Set.Ioi 0) r_c) :
    ∀ x ∈ s, 0 < c_a * iteratedDeriv 2 r_a x + c_c * iteratedDeriv 2 r_c x := fun x hx ↦
  add_pos_of_pos_of_nonneg (mul_pos hca (hra_pos x hx))
    (mul_nonneg hcc (iteratedDeriv_two_nonneg_of_convexOn hrc hrc_conv (hs hx)))

/-- Positive scalar multiple of a strictly convex function on a real set is strictly convex. -/
theorem strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : StrictConvexOn ℝ s f) : StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  calc
    c * f (a * x + b * y) < c * (a * f x + b * f y) := mul_lt_mul_of_pos_left h hc
    _ = a * (c * f x) + b * (c * f y) := by ring

/-- If $r_a$ is strictly convex on $s$ and $r_c$ is convex on $s$, then for $c_a > 0$, $c_c \ge 0$,
and any constant $\kappa \in \mathbb{R}$, $\kappa + c_a r_a + c_c r_c$ is strictly convex on $s$. -/
theorem strictConvexOn_comb_of_strictConvexOn_convexOn {s : Set ℝ} {r_a r_c : ℝ → ℝ}
    {κ c_a c_c : ℝ} (hca : 0 < c_a) (hcc : 0 ≤ c_c) (hra : StrictConvexOn ℝ s r_a)
    (hrc : ConvexOn ℝ s r_c) :
    StrictConvexOn ℝ s (fun x ↦ κ + c_a * r_a x + c_c * r_c x) := by
  refine ⟨hra.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have ha_lt := hra.2 hx hy hxy ha hb hab
  have hc_le := hrc.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at ha_lt hc_le ⊢
  have h1 := mul_lt_mul_of_pos_left ha_lt hca
  have h2 := mul_le_mul_of_nonneg_left hc_le hcc
  have hκ : κ = (a + b) * κ := by rw [hab, one_mul]
  linarith

/-- Smoothness on $(0, \infty)$ of the affine-linear rate combination
$h(n) = \kappa + c_a r_a(n) + c_c r_c(n)$. -/
theorem contDiffOn_two_comb {r_a r_c : ℝ → ℝ} (κ c_a c_c : ℝ)
    (hra : ContDiffOn ℝ 2 r_a (Set.Ioi 0)) (hrc : ContDiffOn ℝ 2 r_c (Set.Ioi 0)) :
    ContDiffOn ℝ 2 (fun n ↦ κ + c_a * r_a n + c_c * r_c n) (Set.Ioi 0) :=
  (contDiffOn_const.add (contDiffOn_const.mul hra)).add (contDiffOn_const.mul hrc)

/-- First derivative on $(0, \infty)$ of $h(n) = \kappa + c_a r_a(n) + c_c r_c(n)$. -/
theorem deriv_comb {r_a r_c : ℝ → ℝ} (κ c_a c_c : ℝ)
    (hra : ContDiffOn ℝ 2 r_a (Set.Ioi 0)) (hrc : ContDiffOn ℝ 2 r_c (Set.Ioi 0))
    {n : ℝ} (hn : 0 < n) :
    deriv (fun x ↦ κ + c_a * r_a x + c_c * r_c x) n = c_a * deriv r_a n + c_c * deriv r_c n := by
  have da : DifferentiableAt ℝ r_a n :=
    (hra.contDiffAt (isOpen_Ioi.mem_nhds hn)).differentiableAt (by decide)
  have dc : DifferentiableAt ℝ r_c n :=
    (hrc.contDiffAt (isOpen_Ioi.mem_nhds hn)).differentiableAt (by decide)
  have hd : HasDerivAt (fun x ↦ κ + c_a * r_a x + c_c * r_c x)
      (0 + c_a * deriv r_a n + c_c * deriv r_c n) n :=
    ((hasDerivAt_const n κ).add (da.hasDerivAt.const_mul c_a)).add (dc.hasDerivAt.const_mul c_c)
  rw [hd.deriv, zero_add]

/-- Second derivative on $(0, \infty)$ of $h(n) = \kappa + c_a r_a(n) + c_c r_c(n)$. -/
theorem iteratedDeriv_two_comb {r_a r_c : ℝ → ℝ} (κ c_a c_c : ℝ)
    (hra : ContDiffOn ℝ 2 r_a (Set.Ioi 0)) (hrc : ContDiffOn ℝ 2 r_c (Set.Ioi 0))
    {n : ℝ} (hn : 0 < n) :
    iteratedDeriv 2 (fun x ↦ κ + c_a * r_a x + c_c * r_c x) n =
      c_a * iteratedDeriv 2 r_a n + c_c * iteratedDeriv 2 r_c n := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun x ↦ κ + c_a * r_a x + c_c * r_c x) =ᶠ[nhds n]
      fun x ↦ c_a * deriv r_a x + c_c * deriv r_c x := by
    filter_upwards [isOpen_Ioi.mem_nhds hn] with x hx using deriv_comb κ c_a c_c hra hrc hx
  rw [heq.deriv_eq]
  have da' := differentiableAt_deriv_of_contDiffOn_two hra hn
  have dc' := differentiableAt_deriv_of_contDiffOn_two hrc hn
  have hd : HasDerivAt (fun x ↦ c_a * deriv r_a x + c_c * deriv r_c x)
      (c_a * deriv (deriv r_a) n + c_c * deriv (deriv r_c) n) n :=
    (da'.hasDerivAt.const_mul c_a).add (dc'.hasDerivAt.const_mul c_c)
  rw [hd.deriv, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]

/-! ### General perspective-ratio objective calculus -/

/-- Univariate perspective-ratio objective $u(n) = \frac{1}{P - n} h(n)$ used across single-model
and sequential multi-model context-aware multi-fidelity Monte Carlo optimization. -/
@[nolint defsWithUnderscore]
noncomputable def ratioObjective (P : ℝ) (h : ℝ → ℝ) (n : ℝ) : ℝ := 1 / (P - n) * h n

theorem ratioObjective_def (P : ℝ) (h : ℝ → ℝ) :
    ratioObjective P h = fun n ↦ 1 / (P - n) * h n := by rfl

@[simp, grind =]
theorem ratioObjective_apply (P : ℝ) (h : ℝ → ℝ) (n : ℝ) :
    ratioObjective P h n = 1 / (P - n) * h n := by rfl

/-- Division form $u(n) = h(n) / (P - n)$ of `ratioObjective`. -/
theorem ratioObjective_eq_div (P : ℝ) (h : ℝ → ℝ) (n : ℝ) :
    ratioObjective P h n = h n / (P - n) := by
  rw [ratioObjective_apply, one_div_mul_eq_div]

/-- Continuity of `ratioObjective P h` on $[1, P - 1]$ when $h$ is continuous on $[1, P - 1]$. -/
theorem continuousOn_ratioObjective {P : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 1 (P - 1))) :
    ContinuousOn (ratioObjective P h) (Set.Icc 1 (P - 1)) := by
  refine ContinuousOn.mul ?_ hh
  refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
  linarith [hx.2]

private lemma hasDerivAt_ratioObjective_of_differentiableAt {P : ℝ} {h : ℝ → ℝ} {n : ℝ}
    (hh : DifferentiableAt ℝ h n) (hnP : n < P) :
    HasDerivAt (ratioObjective P h) (((P - n) * deriv h n + h n) / (P - n) ^ 2) n := by
  have hsub : HasDerivAt (fun x ↦ P - x) (-1) n := by simpa using (hasDerivAt_id n).const_sub P
  have hdiv : HasDerivAt (fun x ↦ h x / (P - x))
      ((deriv h n * (P - n) - h n * (-1)) / (P - n) ^ 2) n :=
    hh.hasDerivAt.div hsub (by linarith)
  rw [funext fun x ↦ (ratioObjective_eq_div P h x).symm] at hdiv
  convert hdiv using 1
  ring

/-- First derivative of `ratioObjective P h` at $n \in (0, P)$ when $h$ is $C^2$ on $(0, \infty)$:
$u'(n) = \frac{(P - n) h'(n) + h(n)}{(P - n)^2}$. -/
theorem deriv_ratioObjective {P : ℝ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Set.Ioi 0)) {n : ℝ}
    (hn0 : 0 < n) (hnP : n < P) :
    deriv (ratioObjective P h) n = ((P - n) * deriv h n + h n) / (P - n) ^ 2 :=
  (hasDerivAt_ratioObjective_of_differentiableAt
    ((hh.contDiffAt (isOpen_Ioi.mem_nhds hn0)).differentiableAt (by decide)) hnP).deriv

/-- Differentiability of `ratioObjective P h` at $n \in (0, P)$ when $h$ is $C^2$ on
$(0, \infty)$. -/
theorem differentiableAt_ratioObjective {P : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0)) {n : ℝ} (hn0 : 0 < n) (hnP : n < P) :
    DifferentiableAt ℝ (ratioObjective P h) n :=
  (hasDerivAt_ratioObjective_of_differentiableAt
    ((hh.contDiffAt (isOpen_Ioi.mem_nhds hn0)).differentiableAt (by decide)) hnP).differentiableAt

/-- Second derivative of `ratioObjective P h` at $n \in (0, P)$ when $h$ is $C^2$ on $(0, \infty)$:
$u''(n) = \frac{h''(n)}{P - n} + \frac{2}{P - n} u'(n)$. -/
theorem iteratedDeriv_two_ratioObjective {P : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0)) {n : ℝ} (hn0 : 0 < n) (hnP : n < P) :
    iteratedDeriv 2 (ratioObjective P h) n =
      iteratedDeriv 2 h n / (P - n) + 2 / (P - n) * deriv (ratioObjective P h) n := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (ratioObjective P h) =ᶠ[nhds n]
      fun x ↦ ((P - x) * deriv h x + h x) / (P - x) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hn0, hnP⟩] with x hx
      using deriv_ratioObjective hh hx.1 hx.2
  rw [heq.deriv_eq]
  have hh_diff := (hh.contDiffAt (isOpen_Ioi.mem_nhds hn0)).differentiableAt (by decide)
  have hdh_diff := differentiableAt_deriv_of_contDiffOn_two hh hn0
  have hsub : HasDerivAt (fun x ↦ P - x) (-1) n := by simpa using (hasDerivAt_id n).const_sub P
  have hnum : HasDerivAt (fun x ↦ (P - x) * deriv h x + h x)
      ((-1) * deriv h n + (P - n) * deriv (deriv h) n + deriv h n) n :=
    (hsub.mul hdh_diff.hasDerivAt).add hh_diff.hasDerivAt
  have hne : P - n ≠ 0 := by linarith
  have hquot : HasDerivAt (fun x ↦ ((P - x) * deriv h x + h x) / (P - x) ^ 2)
      ((((-1) * deriv h n + (P - n) * deriv (deriv h) n + deriv h n) * (P - n) ^ 2 -
          ((P - n) * deriv h n + h n) * ((2 : ℕ) * (P - n) ^ (2 - 1) * (-1))) /
        ((P - n) ^ 2) ^ 2) n :=
    hnum.div (hsub.fun_pow 2) (pow_ne_zero 2 hne)
  rw [hquot.deriv, deriv_ratioObjective hh hn0 hnP, iteratedDeriv_succ, iteratedDeriv_one]
  push_cast
  field_simp [hne]
  ring

/-- At any stationary point $n \in (0, P)$ of `ratioObjective P h` where $h''(n) > 0$, the second
derivative of `ratioObjective P h` is strictly positive:
$u''(n) = h''(n) / (P - n) > 0$. -/
theorem iteratedDeriv_two_ratioObjective_pos_of_stationary {P : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0)) {n : ℝ} (hn0 : 0 < n) (hnP : n < P)
    (hstat : deriv (ratioObjective P h) n = 0) (hh2 : 0 < iteratedDeriv 2 h n) :
    0 < iteratedDeriv 2 (ratioObjective P h) n := by
  rw [iteratedDeriv_two_ratioObjective hh hn0 hnP, hstat, mul_zero, add_zero]
  exact div_pos hh2 (sub_pos.mpr hnP)

/-- Unique global minimizer of `ratioObjective` under strict convexity: if $P \ge 2$ and $h$ is
continuous and strictly convex on $[1, P - 1]$, then $u(n) = \frac{1}{P - n} h(n)$ attains a unique
global minimum on $[1, P - 1]$. -/
theorem existsUnique_isMinOn_ratioObjective_of_strictConvexOn {P : ℝ} {h : ℝ → ℝ} (hP : 2 ≤ P)
    (hh_cont : ContinuousOn h (Set.Icc 1 (P - 1)))
    (hh_conv : StrictConvexOn ℝ (Set.Icc 1 (P - 1)) h) :
    ∃! nStar, nStar ∈ Set.Icc 1 (P - 1) ∧ IsMinOn (ratioObjective P h) (Set.Icc 1 (P - 1)) nStar :=
  by
  obtain ⟨nStar, hnStar_mem, hnStar_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith))
      (continuousOn_ratioObjective hh_cont)
  refine ⟨nStar, ⟨hnStar_mem, hnStar_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  by_contra hne_y
  set m := ratioObjective P h nStar
  have hy_eq : ratioObjective P h y = m := le_antisymm (hy_min hnStar_mem) (hnStar_min hy_mem)
  let L : ℝ → ℝ := fun x ↦ h x - m * (P - x)
  have hL_conv : StrictConvexOn ℝ (Set.Icc 1 (P - 1)) L := by
    refine ⟨convex_Icc 1 (P - 1), fun x hx z hz hxz a b ha hb hab ↦ ?_⟩
    have hh_lt := hh_conv.2 hx hz hxz ha hb hab
    simp only [smul_eq_mul, L] at hh_lt ⊢
    have haff : m * (P - (a * x + b * z)) = a * (m * (P - x)) + b * (m * (P - z)) := by
      calc
        m * (P - (a * x + b * z)) = m * ((a + b) * P - (a * x + b * z)) := by rw [hab, one_mul]
        _ = a * (m * (P - x)) + b * (m * (P - z)) := by ring
    linarith
  have hL_nonneg : ∀ x ∈ Set.Icc 1 (P - 1), 0 ≤ L x := fun x hx ↦ by
    have hPx : 0 < P - x := by linarith [hx.2]
    have hmin_x : m ≤ h x / (P - x) := ratioObjective_eq_div P h x ▸ hnStar_min hx
    have hmul := (le_div_iff₀ hPx).mp hmin_x
    dsimp [L]; linarith
  have hL_nStar : L nStar = 0 := by
    have hPn : P - nStar ≠ 0 := by linarith [hnStar_mem.2]
    have hm_eq : m = h nStar / (P - nStar) := ratioObjective_eq_div P h nStar
    dsimp [L]; rw [hm_eq, div_mul_cancel₀ _ hPn, sub_self]
  have hL_y : L y = 0 := by
    have hPy : P - y ≠ 0 := by linarith [hy_mem.2]
    have hm_eq : m = h y / (P - y) := by rw [← hy_eq, ratioObjective_eq_div]
    dsimp [L]; rw [hm_eq, div_mul_cancel₀ _ hPy, sub_self]
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_mem := (convex_Icc 1 (P - 1)) hy_mem hnStar_mem hhalf_pos.le hhalf_pos.le hhalf_sum
  have hmid_lt := hL_conv.2 hy_mem hnStar_mem hne_y hhalf_pos hhalf_pos hhalf_sum
  have hmid_nonneg := hL_nonneg _ hmid_mem
  rw [hL_y, hL_nStar, smul_zero, add_zero] at hmid_lt
  linarith

/-- If $h$ is $C^2$ on $(0, \infty)$ and $h''(n) > 0$ on $[1, P - 1]$, then $h$ is strictly convex
on $[1, P - 1]$. -/
theorem strictConvexOn_Icc_of_iteratedDeriv_two_pos {P : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh2 : ∀ n ∈ Set.Icc 1 (P - 1), 0 < iteratedDeriv 2 h n) :
    StrictConvexOn ℝ (Set.Icc 1 (P - 1)) h := by
  have hsub : Set.Icc 1 (P - 1) ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  refine strictConvexOn_of_deriv2_pos (convex_Icc 1 (P - 1)) (hh.continuousOn.mono hsub) fun x hx ↦
    ?_
  rw [← iteratedDeriv_eq_iterate]
  exact hh2 x (interior_subset hx)

/-- Unique global minimizer of `ratioObjective` under positive second derivative: if $P \ge 2$,
$h$ is $C^2$ on $(0, \infty)$, and $h''(n) > 0$ for all $n \in [1, P - 1]$, then
`ratioObjective P h` has a unique global minimum on $[1, P - 1]$. -/
theorem existsUnique_isMinOn_ratioObjective_of_iteratedDeriv_two_pos {P : ℝ} {h : ℝ → ℝ}
    (hP : 2 ≤ P) (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh2 : ∀ n ∈ Set.Icc 1 (P - 1), 0 < iteratedDeriv 2 h n) :
    ∃! nStar, nStar ∈ Set.Icc 1 (P - 1) ∧ IsMinOn (ratioObjective P h) (Set.Icc 1 (P - 1)) nStar :=
  existsUnique_isMinOn_ratioObjective_of_strictConvexOn hP
    (hh.continuousOn.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
    (strictConvexOn_Icc_of_iteratedDeriv_two_pos hh hh2)

/-- Strict monotonicity of $h'$ on $(0, \infty)$ when $h$ is $C^2$ on $(0, \infty)$ and
$h''(n) > 0$ on $(0, \infty)$. -/
theorem strictMonoOn_deriv_of_iteratedDeriv_two_pos {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh2 : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h n) :
    StrictMonoOn (deriv h) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_deriv_of_contDiffOn_two hh)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have h2 := hh2 x hx
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

/-- Uniqueness of stationary point of $h$: if $h$ is $C^2$ on $(0, \infty)$ with $h''(n) > 0$ on
$(0, \infty)$ and $h'(\bar{n}) = 0$ for some $\bar{n} > 0$, then $\bar{n}$ is the unique root of
$h'$ in $(0, \infty)$. -/
theorem existsUnique_stationary_point_of_iteratedDeriv_two_pos {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh2 : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h n)
    {nBar : ℝ} (hnBar : nBar ∈ Set.Ioi (0 : ℝ)) (hstat : deriv h nBar = 0) :
    ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ deriv h x = 0 := by
  have hmono := strictMonoOn_deriv_of_iteratedDeriv_two_pos hh hh2
  exact ⟨nBar, ⟨hnBar, hstat⟩, fun x ⟨hx, hx0⟩ ↦ hmono.injOn hx hnBar (hx0.trans hstat.symm)⟩

/-- Budget-independent upper bound for `ratioObjective`: if $h$ is $C^2$ on $(0, \infty)$ with
$h(n) > 0$ and $h''(n) > 0$ for all $n > 0$, and $h'(\bar{n}) = 0$ for $\bar{n} > 0$, then any
minimizer $n^* \in [1, P - 1]$ of `ratioObjective P h` on $[1, P - 1]$ satisfies
$n^* \le \max(1, \bar{n})$. -/
theorem le_max_one_of_isMinOn_ratioObjective {P : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh_pos : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < h n)
    (hh2 : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h n)
    {nBar nStar : ℝ} (hnBar : nBar ∈ Set.Ioi (0 : ℝ)) (hstat : deriv h nBar = 0)
    (hnStar_mem : nStar ∈ Set.Icc 1 (P - 1))
    (hnStar_min : IsMinOn (ratioObjective P h) (Set.Icc 1 (P - 1)) nStar) :
    nStar ≤ max 1 nBar := by
  by_contra hgt
  push Not at hgt
  set a := max 1 nBar
  have ha_mem : a ∈ Set.Icc 1 (P - 1) := ⟨le_max_left 1 nBar, le_trans hgt.le hnStar_mem.2⟩
  have hmono_dh := strictMonoOn_deriv_of_iteratedDeriv_two_pos hh hh2
  have hu_cont : ContinuousOn (ratioObjective P h) (Set.Icc a nStar) :=
    (continuousOn_ratioObjective (hh.continuousOn.mono fun _ hx ↦
      lt_of_lt_of_le zero_lt_one hx.1)).mono (Set.Icc_subset_Icc ha_mem.1 hnStar_mem.2)
  have hu_strictMono : StrictMonoOn (ratioObjective P h) (Set.Icc a nStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a nStar) hu_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_gt_nBar : nBar < x := lt_of_le_of_lt (le_max_right 1 nBar) hx.1
    have hx_pos : 0 < x := lt_trans hnBar hx_gt_nBar
    have hx_lt_P : x < P := by linarith [hx.2, hnStar_mem.2]
    have hdh_pos : 0 < deriv h x := hstat ▸ hmono_dh hnBar hx_pos hx_gt_nBar
    rw [deriv_ratioObjective hh hx_pos hx_lt_P]
    have hPx : 0 < P - x := sub_pos.mpr hx_lt_P
    have hhx : 0 < h x := hh_pos x hx_pos
    positivity
  have hlt := hu_strictMono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
  have hle : ratioObjective P h nStar ≤ ratioObjective P h a := hnStar_min ha_mem
  linarith

/-- Combined existence, uniqueness, and budget-independent upper bound $n^* \le \max(1, \bar{n})$
for the global minimizer of `ratioObjective P h` on $[1, P - 1]$ when $P \ge 2$, $h$ is $C^2$,
strictly positive, and has $h'' > 0$ on $(0, \infty)$, and $h'(\bar{n}) = 0$ for $\bar{n} > 0$. -/
theorem existsUnique_isMinOn_ratioObjective_and_le_max_one {P : ℝ} {h : ℝ → ℝ} (hP : 2 ≤ P)
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0))
    (hh_pos : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < h n)
    (hh2 : ∀ n ∈ Set.Ioi (0 : ℝ), 0 < iteratedDeriv 2 h n)
    {nBar : ℝ} (hnBar : nBar ∈ Set.Ioi (0 : ℝ)) (hstat : deriv h nBar = 0) :
    (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ deriv h x = 0) ∧
      ∃! nStar, nStar ∈ Set.Icc 1 (P - 1) ∧
        IsMinOn (ratioObjective P h) (Set.Icc 1 (P - 1)) nStar ∧
        nStar ≤ max 1 nBar := by
  have hstat_uniq := existsUnique_stationary_point_of_iteratedDeriv_two_pos hh hh2 hnBar hstat
  obtain ⟨nStar, ⟨hnStar_mem, hnStar_min⟩, hnStar_uniq⟩ :=
    existsUnique_isMinOn_ratioObjective_of_iteratedDeriv_two_pos hP hh
      (fun n hn ↦ hh2 n (lt_of_lt_of_le zero_lt_one hn.1))
  refine ⟨hstat_uniq, nStar, ⟨hnStar_mem, hnStar_min,
    le_max_one_of_isMinOn_ratioObjective hh hh_pos hh2 hnBar hstat hnStar_mem hnStar_min⟩,
    fun y ⟨hy_mem, hy_min, _⟩ ↦ hnStar_uniq y ⟨hy_mem, hy_min⟩⟩

/-! ### Sharpness of second-derivative positivity for strictly convex smooth accuracy rates -/

/-- Smooth strictly convex accuracy rate function $r_a(n) = (n^2 + 2) \exp(-n)$ whose second
derivative $(n - 2)^2 \exp(-n)$ vanishes at $n = 2$. -/
@[nolint defsWithUnderscore]
noncomputable def polyExpAccuracyRate (n : ℝ) : ℝ := (n ^ 2 + 2) * Real.exp (-n)

theorem polyExpAccuracyRate_def :
    polyExpAccuracyRate = fun n ↦ (n ^ 2 + 2) * Real.exp (-n) := by rfl

@[simp, grind =]
theorem polyExpAccuracyRate_apply (n : ℝ) :
    polyExpAccuracyRate n = (n ^ 2 + 2) * Real.exp (-n) := by rfl

private lemma hasDerivAt_polyExpAccuracyRate (x : ℝ) :
    HasDerivAt polyExpAccuracyRate (-((x - 1) ^ 2 + 1) * Real.exp (-x)) x := by
  rw [polyExpAccuracyRate_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
    (hasDerivAt_pow 2 x).add_const (2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id x).neg.exp
  have hprod : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + 2) * Real.exp (-y))
      (((2 : ℕ) * x ^ (2 - 1)) * Real.exp (-x) + (x ^ 2 + 2) * (Real.exp (-x) * (-1))) x :=
    h1.mul h2
  convert hprod using 1
  push_cast; ring

/-- First derivative of `polyExpAccuracyRate`:
$r_a'(x) = -((x - 1)^2 + 1) \exp(-x) < 0$. -/
theorem deriv_polyExpAccuracyRate (x : ℝ) :
    deriv polyExpAccuracyRate x = -((x - 1) ^ 2 + 1) * Real.exp (-x) :=
  (hasDerivAt_polyExpAccuracyRate x).deriv

/-- Second derivative of `polyExpAccuracyRate`:
$r_a''(x) = (x - 2)^2 \exp(-x) \ge 0$, vanishing uniquely at $x = 2$. -/
theorem iteratedDeriv_two_polyExpAccuracyRate (x : ℝ) :
    iteratedDeriv 2 polyExpAccuracyRate x = (x - 2) ^ 2 * Real.exp (-x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_polyExpAccuracyRate]
  have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by simpa using (hasDerivAt_id x).sub_const 1
  have hprod : HasDerivAt (fun y : ℝ ↦ -((y - 1) ^ 2 + 1) * Real.exp (-y))
      ((-((2 : ℕ) * (x - 1) ^ (2 - 1) * 1)) * Real.exp (-x) +
        (-((x - 1) ^ 2 + 1)) * (Real.exp (-x) * (-1))) x :=
    (((hsub.fun_pow 2).add_const (1 : ℝ)).neg).mul (hasDerivAt_id x).neg.exp
  rw [hprod.deriv]; push_cast; ring

private lemma strictMono_deriv_polyExpAccuracyRate :
    StrictMono (deriv polyExpAccuracyRate) := by
  have hd_cont : Continuous (deriv polyExpAccuracyRate) := by
    rw [funext deriv_polyExpAccuracyRate]; fun_prop
  have h_iic : StrictMonoOn (deriv polyExpAccuracyRate) (Set.Iic 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 2) hd_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    have h2 := iteratedDeriv_two_polyExpAccuracyRate x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [h2]; have hne : x - 2 ≠ 0 := sub_ne_zero.mpr hx.ne; positivity
  have h_ici : StrictMonoOn (deriv polyExpAccuracyRate) (Set.Ici 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2) hd_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have h2 := iteratedDeriv_two_polyExpAccuracyRate x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [h2]; have hne : x - 2 ≠ 0 := sub_ne_zero.mpr hx.ne'; positivity
  intro x y hxy
  rcases le_total y 2 with hy2 | hy2
  · exact h_iic (hxy.le.trans hy2) hy2 hxy
  · rcases le_total 2 x with hx2 | hx2
    · exact h_ici hx2 (hx2.trans hxy.le) hxy
    · rcases eq_or_lt_of_le hx2 with rfl | hx_lt
      · exact h_ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hy2 hxy
      · rcases eq_or_lt_of_le hy2 with rfl | hy_gt
        · exact h_iic hx_lt.le (le_rfl : (2 : ℝ) ∈ Set.Iic 2) hxy
        · exact lt_trans (h_iic hx_lt.le (le_rfl : (2 : ℝ) ∈ Set.Iic 2) hx_lt)
            (h_ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hy_gt.le hy_gt)

/-- `polyExpAccuracyRate` is a genuine accuracy rate function and is strictly convex on
$(0, \infty)$, while `algebraicGrowthRate 1` ($n \mapsto n$) is a genuine convex cost rate function,
yet for any constants $c_a, c_c > 0$ their combined second derivative vanishes at $n = 2$ (while
the associated ratio objective on $[1, P - 1]$ still admits a unique global minimizer for every
$P \ge 2$). -/
theorem counterexample_remark1_strictConvex_secondDeriv_zero {c_a c_c : ℝ} (hca : 0 < c_a)
    (hcc : 0 < c_c) :
    IsAccuracyRateFunction polyExpAccuracyRate ∧
      StrictConvexOn ℝ (Set.Ioi 0) polyExpAccuracyRate ∧
      IsCostRateFunction (algebraicGrowthRate 1) ∧
      ConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate 1) ∧
      c_a * iteratedDeriv 2 polyExpAccuracyRate 2 +
          c_c * iteratedDeriv 2 (algebraicGrowthRate 1) 2 = 0 ∧
      ∀ P : ℝ, 2 ≤ P →
        ∃! nStar, nStar ∈ Set.Icc 1 (P - 1) ∧
          IsMinOn (ratioObjective P
              (fun n ↦ c_a * polyExpAccuracyRate n + c_c * algebraicGrowthRate 1 n))
            (Set.Icc 1 (P - 1)) nStar := by
  have hcont_poly : ContDiff ℝ 2 polyExpAccuracyRate := by
    rw [polyExpAccuracyRate_def]
    exact ((contDiff_id.pow 2).add contDiff_const).mul (Real.contDiff_exp.comp contDiff_id.neg)
  have hacc : IsAccuracyRateFunction polyExpAccuracyRate := by
    refine ⟨hcont_poly.contDiffOn, fun x _ ↦ by rw [polyExpAccuracyRate_apply]; positivity, ?_⟩
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont_poly.continuous.continuousOn
      (hcont_poly.contDiffOn.differentiableOn (by decide) |>.mono interior_subset) fun x _ ↦ ?_
    rw [deriv_polyExpAccuracyRate x]
    have hpos : 0 < ((x - 1) ^ 2 + 1) * Real.exp (-x) := by positivity
    linarith
  have hstrictConv : StrictConvexOn ℝ (Set.Ioi 0) polyExpAccuracyRate :=
    (strictMono_deriv_polyExpAccuracyRate.strictMonoOn
      (interior (Set.Ioi 0))).strictConvexOn_of_deriv
      (convex_Ioi 0) hcont_poly.continuous.continuousOn
  have hcost : IsCostRateFunction (algebraicGrowthRate 1) :=
    isCostRateFunction_algebraicGrowthRate zero_lt_one
  have hconv_cost : ConvexOn ℝ (Set.Ioi 0) (algebraicGrowthRate 1) :=
    convexOn_algebraicGrowthRate le_rfl
  refine ⟨hacc, hstrictConv, hcost, hconv_cost, ?_, fun P hP ↦ ?_⟩
  · rw [iteratedDeriv_two_polyExpAccuracyRate 2,
      iteratedDeriv_two_algebraicGrowthRate 1 (by norm_num : (0 : ℝ) < 2)]
    ring
  · have hsub : Set.Icc 1 (P - 1) ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    have hh_cont : ContinuousOn
        (fun n ↦ c_a * polyExpAccuracyRate n + c_c * algebraicGrowthRate 1 n)
        (Set.Icc 1 (P - 1)) :=
      (continuousOn_const.mul (hacc.continuousOn.mono hsub)).add
        (continuousOn_const.mul (hcost.continuousOn.mono hsub))
    have hh_conv : StrictConvexOn ℝ (Set.Icc 1 (P - 1))
        (fun n ↦ c_a * polyExpAccuracyRate n + c_c * algebraicGrowthRate 1 n) := by
      simpa using strictConvexOn_comb_of_strictConvexOn_convexOn (κ := 0) hca hcc.le
        (hstrictConv.subset hsub (convex_Icc 1 (P - 1)))
        (hconv_cost.subset hsub (convex_Icc 1 (P - 1)))
    exact existsUnique_isMinOn_ratioObjective_of_strictConvexOn hP hh_cont hh_conv

end Papers.arxiv_2211_10835
