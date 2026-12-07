module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Abbaszadehpeivasti, Etienne de Klerk,
   Moslem Zamani, "Conditions for linear convergence of the gradient method for non-convex
   optimization", arXiv:2204.00647, https://arxiv.org/abs/2204.00647. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Algorithm Sequences for Non-Convex Gradient Convergence

This module defines the paper-specific minimizer level sets, fast-gradient iterate sequences,
piecewise worst-case convergence-rate functions, and optimal step-length expressions for smooth
non-convex optimization on $\mathbb{R}^n$, reusing canonical sublevel sets
(`Optimization.sublevelSet`), metric projections (`NormedSpace.metricProjSet`), and gradient
descent iterates (`Optimization.gdIter`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_00647.minimizerSet`: level set $\{x \in \mathbb{R}^n : f(x) = f^\star\}$.
- `Papers.arxiv_2204_00647.gdIter_one`: closed-form first gradient-descent step on
  `Optimization.gdIter`.
- `Papers.arxiv_2204_00647.fastGradientPair`, `fastGradientX`, `fastGradientY`: iterates of
  the accelerated gradient method with momentum parameter
  $(\sqrt{L} - \sqrt{\mu_p}) / (\sqrt{L} + \sqrt{\mu_p})$.
- `Papers.arxiv_2204_00647.plThresholdStep`, `plBoundLeft`, `plBoundMid`,
  `plBoundRight`, `plWorstCaseRate`, `plOptimalStepCubic`, `plOptimalStep`: piecewise worst-case
  contraction bound and optimal step length under the Polyak–Łojasiewicz inequality.

## Source correspondence

Formalizes the definitions, algorithms, and closed-form expressions from
`arXiv:2204.00647v1`
(`Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex`):
- Gradient method with fixed step lengths (Algorithm 1): `Optimization.gdIter`.
- Sublevel set (Definition 1, Theorem 1): `Optimization.sublevelSet`.
- Piecewise worst-case contraction rate $h(t)$ and threshold step length: Theorem 3.
- Cubic polynomial $r(t)$ and optimal step length $t^\star$: Proposition 1.
- Fast gradient method and first-iteration identity: Algorithm 2.
- Optimal solution set $X^\star$ and metric projection $\Pi_{X^\star}(x)$ (Section 3):
  `minimizerSet` and `NormedSpace.metricProjSet`.
- Star convexity at $x^\star$: Theorem 9.
-/

public section

namespace Papers.arxiv_2204_00647

/-! ### Minimizer Sets and First-Step Gradient Iterate Helper -/

/-- The set $\{x \in \mathbb{R}^n : f(x) = f^\star\}$ of points attaining value $f^\star$. -/
@[expose]
def minimizerSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fStar : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x = fStar}

theorem minimizerSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar : ℝ) :
    minimizerSet f fStar = {x | f x = fStar} :=
  rfl

@[simp]
theorem mem_minimizerSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ minimizerSet f fStar ↔ f x = fStar :=
  Iff.rfl

/-- Closed-form expression for the first iterate $x_1 - t_0 g(x_1)$ of `Optimization.gdIter`. -/
theorem gdIter_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (t : ℕ → ℝ) (x1 : E) :
    Optimization.gdIter g t x1 1 = x1 - t 0 • g x1 :=
  rfl

/-! ### Fast Gradient Method Iterates -/

/-- Coupled iterate sequence $(x_k, y_k)$ of the fast gradient method with parameters $L$ and
$\mu_p$, initialized at $(x_1, x_1)$ and updated via
$y_{k+1} = x_k - \frac{1}{L} g(x_k)$ and
$x_{k+1} = y_{k+1} + \frac{\sqrt{L} - \sqrt{\mu_p}}{\sqrt{L} + \sqrt{\mu_p}}(y_{k+1} - y_k)$. -/
@[expose]
noncomputable def fastGradientPair {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x1, x1)
  | k + 1 =>
    let p := fastGradientPair g L μp x1 k
    let yNext := p.1 - (1 / L) • g p.1
    let beta := (Real.sqrt L - Real.sqrt μp) / (Real.sqrt L + Real.sqrt μp)
    let xNext := yNext + beta • (yNext - p.2)
    (xNext, yNext)

/-- The primary iterate sequence $x_k$ of the fast gradient method. -/
@[expose]
noncomputable def fastGradientX {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (fastGradientPair g L μp x1 k).1

/-- The auxiliary iterate sequence $y_k$ of the fast gradient method. -/
@[expose]
noncomputable def fastGradientY {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (fastGradientPair g L μp x1 k).2

@[simp]
theorem fastGradientX_zero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) :
    fastGradientX g L μp x1 0 = x1 :=
  rfl

@[simp]
theorem fastGradientY_zero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) :
    fastGradientY g L μp x1 0 = x1 :=
  rfl

@[simp]
theorem fastGradientY_succ {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fastGradientY g L μp x1 (k + 1) =
      fastGradientX g L μp x1 k - (1 / L) • g (fastGradientX g L μp x1 k) :=
  rfl

@[simp]
theorem fastGradientX_succ {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L μp : ℝ) (x1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fastGradientX g L μp x1 (k + 1) =
      fastGradientY g L μp x1 (k + 1) +
        ((Real.sqrt L - Real.sqrt μp) / (Real.sqrt L + Real.sqrt μp)) •
          (fastGradientY g L μp x1 (k + 1) - fastGradientY g L μp x1 k) :=
  rfl

/-- At the first iteration, the fast gradient method produces
$x_1 - \frac{2}{L + \sqrt{L \mu_p}} g(x_1)$ whenever $L > 0$ and $\mu_p \ge 0$. -/
theorem fastGradientX_one {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L μp : ℝ} (hL : 0 < L) (hμp : 0 ≤ μp) (x1 : EuclideanSpace ℝ (Fin n)) :
    fastGradientX g L μp x1 1 = x1 - (2 / (L + Real.sqrt (L * μp))) • g x1 := by
  simp only [fastGradientX_succ, fastGradientY_succ, fastGradientX_zero, fastGradientY_zero]
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrtμp : 0 ≤ Real.sqrt μp := Real.sqrt_nonneg μp
  have hdenom : Real.sqrt L + Real.sqrt μp ≠ 0 := by linarith
  have hLne : L ≠ 0 := hL.ne'
  have hLμp : 0 ≤ L * μp := mul_nonneg hL.le hμp
  have hLdenom : L + Real.sqrt (L * μp) ≠ 0 := by
    have hnonneg : 0 ≤ Real.sqrt (L * μp) := Real.sqrt_nonneg _
    linarith [hLμp]
  have hscalar :
      (1 / L) + ((Real.sqrt L - Real.sqrt μp) / (Real.sqrt L + Real.sqrt μp)) * (1 / L) =
        2 / (L + Real.sqrt (L * μp)) := by
    rw [Real.sqrt_mul hL.le μp]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
    field_simp [hdenom, hLne, hLdenom]
    nlinarith [hsq]
  rw [sub_sub_cancel_left, ← hscalar]
  module

/-! ### Piecewise Worst-Case Contraction Rate and Optimal Step Length -/

/-- Threshold step length $\frac{3}{\mu + L + \sqrt{\mu^2 - L \mu + L^2}}$ separating the
middle and upper step-length regimes of the worst-case contraction bound. -/
@[expose]
noncomputable def plThresholdStep (μ L : ℝ) : ℝ :=
  3 / (μ + L + Real.sqrt (μ ^ 2 - L * μ + L ^ 2))

theorem plThresholdStep_def (μ L : ℝ) :
    plThresholdStep μ L = 3 / (μ + L + Real.sqrt (μ ^ 2 - L * μ + L ^ 2)) :=
  rfl

/-- Worst-case contraction bound on the lower step-length regime $t \in (0, 1/L)$. -/
@[expose]
noncomputable def plBoundLeft (μ L μp t : ℝ) : ℝ :=
  ((μp * (1 - L * t) +
      Real.sqrt ((L - μ) * (μ - μp) * (2 - L * t) * μp * t + (L - μ) ^ 2)) /
    (L - μ + μp)) ^ 2

theorem plBoundLeft_def (μ L μp t : ℝ) :
    plBoundLeft μ L μp t =
      ((μp * (1 - L * t) +
          Real.sqrt ((L - μ) * (μ - μp) * (2 - L * t) * μp * t + (L - μ) ^ 2)) /
        (L - μ + μp)) ^ 2 :=
  rfl

/-- Worst-case contraction bound on the middle step-length regime
$t \in [1/L, 3 / (\mu + L + \sqrt{\mu^2 - L\mu + L^2})]$. -/
@[expose]
noncomputable def plBoundMid (μ L μp t : ℝ) : ℝ :=
  ((L * t - 2) * (μ * t - 2) * μp * t) / ((L + μ - μp) * t - 2) + 1

theorem plBoundMid_def (μ L μp t : ℝ) :
    plBoundMid μ L μp t =
      ((L * t - 2) * (μ * t - 2) * μp * t) / ((L + μ - μp) * t - 2) + 1 :=
  rfl

/-- Worst-case contraction bound on the upper step-length regime
$t \in (3 / (\mu + L + \sqrt{\mu^2 - L\mu + L^2}), 2/L)$. -/
@[expose]
noncomputable def plBoundRight (L μp t : ℝ) : ℝ :=
  (L * t - 1) ^ 2 / ((L * t - 1) ^ 2 + μp * t * (2 - L * t))

theorem plBoundRight_def (L μp t : ℝ) :
    plBoundRight L μp t =
      (L * t - 1) ^ 2 / ((L * t - 1) ^ 2 + μp * t * (2 - L * t)) :=
  rfl

/-- Piecewise worst-case contraction rate $h(t)$ for gradient descent with step length $t$ on
functions with curvature bounds $[\mu, L]$ satisfying the Polyak–Łojasiewicz inequality with
constant $\mu_p$. -/
@[expose]
noncomputable def plWorstCaseRate (μ L μp t : ℝ) : ℝ :=
  if t < 1 / L then plBoundLeft μ L μp t
  else if t ≤ plThresholdStep μ L then plBoundMid μ L μp t
  else plBoundRight L μp t

theorem plWorstCaseRate_def (μ L μp t : ℝ) :
    plWorstCaseRate μ L μp t =
      if t < 1 / L then plBoundLeft μ L μp t
      else if t ≤ plThresholdStep μ L then plBoundMid μ L μp t
      else plBoundRight L μp t :=
  rfl

theorem plWorstCaseRate_of_lt {μ L μp t : ℝ} (ht : t < 1 / L) :
    plWorstCaseRate μ L μp t = plBoundLeft μ L μp t :=
  ite_eq_left_iff.mpr (fun h ↦ absurd ht h)

theorem plWorstCaseRate_of_mem_Icc {μ L μp t : ℝ}
    (ht1 : 1 / L ≤ t) (ht2 : t ≤ plThresholdStep μ L) :
    plWorstCaseRate μ L μp t = plBoundMid μ L μp t := by
  rw [plWorstCaseRate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]

theorem plWorstCaseRate_of_gt {μ L μp t : ℝ}
    (ht1 : 1 / L ≤ t) (ht2 : plThresholdStep μ L < t) :
    plWorstCaseRate μ L μp t = plBoundRight L μp t := by
  rw [plWorstCaseRate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht1)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht2))]

/-- When $\mu = 0$ and $L > 0$, the threshold step length simplifies to $\frac{3}{2L}$. -/
@[simp]
theorem plThresholdStep_zero {L : ℝ} (hL : 0 < L) :
    plThresholdStep 0 L = 3 / (2 * L) := by
  rw [plThresholdStep_def]
  have hsq : Real.sqrt (0 ^ 2 - L * 0 + L ^ 2) = L := by
    have hsimp : (0 : ℝ) ^ 2 - L * 0 + L ^ 2 = L ^ 2 := by ring
    rw [hsimp, Real.sqrt_sq hL.le]
  rw [hsq]
  ring

/-- At $t = 1/L$ and $\mu = -L$ with $L > 0$ and $2L + \mu_p \ne 0$, the middle contraction
bound evaluates to $\frac{2L - 2\mu_p}{2L + \mu_p}$. -/
theorem plBoundMid_special {L μp : ℝ} (hL : 0 < L) (hdenom : 2 * L + μp ≠ 0) :
    plBoundMid (-L) L μp (1 / L) = (2 * L - 2 * μp) / (2 * L + μp) := by
  have hLne : L ≠ 0 := hL.ne'
  have h1 : L * (1 / L) = 1 := mul_one_div_cancel hLne
  have h2 : -L * (1 / L) = -1 := by rw [neg_mul, h1]
  have h3 : (L + -L - μp) * (1 / L) - 2 = -(2 * L + μp) / L := by
    field_simp [hLne]
    ring
  rw [plBoundMid_def, h1, h2, h3]
  field_simp [hLne, hdenom]
  ring

/-- Cubic polynomial $r(t)$ whose root in $[1/L, 3 / (\mu + L + \sqrt{\mu^2 - L\mu + L^2})]$,
when it exists, minimizes the worst-case contraction rate $h(t)$. -/
@[expose]
def plOptimalStepCubic (μ L μp t : ℝ) : ℝ :=
  L * μ * (L + μ - μp) * t ^ 3 -
    (L ^ 2 - μp * (L + μ) + 5 * L * μ + μ ^ 2) * t ^ 2 +
    4 * (L + μ) * t - 4

theorem plOptimalStepCubic_def (μ L μp t : ℝ) :
    plOptimalStepCubic μ L μp t =
      L * μ * (L + μ - μp) * t ^ 3 -
        (L ^ 2 - μp * (L + μ) + 5 * L * μ + μ ^ 2) * t ^ 2 +
        4 * (L + μ) * t - 4 :=
  rfl

/-- Optimal step length $t^\star$ minimizing the worst-case contraction bound $h(t)$: the root
$\bar{t}$ of `plOptimalStepCubic` in $[1/L, \mathrm{plThresholdStep}(\mu, L)]$ when one exists,
and $\mathrm{plThresholdStep}(\mu, L)$ otherwise. -/
@[expose]
noncomputable def plOptimalStep (μ L μp : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Set.Icc (1 / L) (plThresholdStep μ L), plOptimalStepCubic μ L μp t = 0 then
    Classical.choose h
  else
    plThresholdStep μ L

theorem plOptimalStep_def (μ L μp : ℝ) :
    plOptimalStep μ L μp =
      by
        classical
        exact if h : ∃ t ∈ Set.Icc (1 / L) (plThresholdStep μ L), plOptimalStepCubic μ L μp t = 0
          then Classical.choose h
          else plThresholdStep μ L :=
  rfl

theorem plOptimalStep_of_not_exists {μ L μp : ℝ}
    (h : ¬ ∃ t ∈ Set.Icc (1 / L) (plThresholdStep μ L), plOptimalStepCubic μ L μp t = 0) :
    plOptimalStep μ L μp = plThresholdStep μ L := by
  classical
  rw [plOptimalStep_def]
  exact dite_eq_right_iff.mpr (fun h' ↦ absurd h' h)

/-! ### Concrete Evaluation and Non-Vacuity Checks -/

/-- Closed-form iterate formula for constant-step gradient descent applied to a scaled identity
gradient $g(x) = c x$. -/
theorem gdIter_smul {n : ℕ} (c τ : ℝ)
    (x1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Optimization.gdIter (fun x ↦ c • x) (fun _ ↦ τ) x1 k = (1 - τ * c) ^ k • x1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Optimization.gdIter_succ, ih, smul_smul, smul_smul, ← sub_smul, pow_succ]
    congr 1
    ring

/-- At $\mu = -L$ with $L > 0$, the threshold step length evaluates to
$\frac{3}{\sqrt{3}\,L}$. -/
theorem plThresholdStep_neg_self {L : ℝ} (hL : 0 < L) :
    plThresholdStep (-L) L = 3 / (Real.sqrt 3 * L) := by
  rw [plThresholdStep_def]
  have hsq : Real.sqrt ((-L) ^ 2 - L * (-L) + L ^ 2) = Real.sqrt 3 * L := by
    have hsimp : (-L) ^ 2 - L * (-L) + L ^ 2 = 3 * L ^ 2 := by ring
    rw [hsimp, Real.sqrt_mul (by norm_num) (L ^ 2), Real.sqrt_sq hL.le]
  rw [hsq]
  ring

/-- Concrete evaluation of `plBoundMid` at $\mu = -1$, $L = 1$, $\mu_p = 1/2$, $t = 1$. -/
theorem plBoundMid_unit_half :
    plBoundMid (-1) 1 (1 / 2) 1 = 2 / 5 := by
  have h := plBoundMid_special (L := 1) (μp := 1 / 2) zero_lt_one (by norm_num)
  norm_num at h
  exact h

/-- Any sublevel set of the squared norm $x \mapsto \|x\|^2$ is star convex at $0$. -/
theorem starConvex_sublevelSet_normSq {n : ℕ}
    (x1 : EuclideanSpace ℝ (Fin n)) :
    StarConvex ℝ 0 (Optimization.sublevelSet (fun x ↦ ‖x‖ ^ 2) x1) := by
  intro x hx a b _ hb hab
  rw [Optimization.mem_sublevelSet_iff] at hx ⊢
  rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hb1 : b ≤ 1 := by linarith
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖x‖]

end Papers.arxiv_2204_00647

end
