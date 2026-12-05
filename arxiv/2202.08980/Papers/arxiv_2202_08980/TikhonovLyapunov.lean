module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.TikhonovCurve
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2202_08980.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Tikhonov Approximation Curve and Strong-Convergence Lyapunov Inequality

This module formalizes the Section 3 Tikhonov approximation curve $x_t$ and the parameterized
strong-convergence Lyapunov energy functional $E(t)$ for `arXiv:2202.08980v1`, establishing the
regularity, coercivity, exact interior differentiation at differentiability points of $x_t$, and
asymptotic Gronwall differential inequality governing strong convergence to the minimum-norm
global minimizer $x^* = \mathrm{proj}_{\mathrm{argmin}\, g}(0)$.

## Main declarations

* `Papers.arxiv_2202_08980.tikhonovApprox`: power-law Tikhonov approximation curve
  $x_t = \mathrm{argmin}_{x \in H}\bigl(g(x) + \frac{a}{2 t^p}\|x\|^2\bigr)$, together with its
  Euler–Lagrange equation, strong-convexity quadratic growth, value-gap comparison, norm contraction
  against `argminSet g` and `InnerProductSpace.minNormMinimizer`, strong convergence $x_t \to x^*$,
  local Lipschitz regularity on compact intervals in $(0, \infty)$, and almost-everywhere
  differentiability with sharp derivative bound $\|\dot{x}_t\| \le \frac{p}{t}\|x_t\|$.
* `Papers.arxiv_2202_08980.strongLyapunovEnergy`: the strong-convergence Lyapunov functional
  $E(t)$ tracking the trajectory relative to the moving Tikhonov minimizer $x_t$, together with its
  quadratic upper bound and coercivity bounds for $g_t(x(t)) - g_t(x_t)$, $\|x(t) - x_t\|^2$, and
  $\|\dot{x}(t)\|^2$.
* `Papers.arxiv_2202_08980.absolutelyContinuousOnInterval_strongLyapunovEnergy`: local absolute
  continuity of $E(t)$ on every compact interval $[c, d] \subset (t_0, \infty)$.
* `Papers.arxiv_2202_08980.hasDerivAt_strongLyapunovEnergy`,
  `Papers.arxiv_2202_08980.strongLyapunovEnergy_deriv_le`,
  `Papers.arxiv_2202_08980.strongLyapunovEnergy_deriv_add_div_rpow_le`, and
  `Papers.arxiv_2202_08980.ae_strongLyapunovEnergy_deriv_add_div_rpow_le`: exact derivative
  identity and differential inequalities leading to the pre-Gronwall bound on $[t_3, \infty)$.

## Source correspondence

* Tikhonov curve $x_t$, minimum-norm minimizer $x^*$, and properties `\eqref{fontos0}`,
  `\eqref{fontos1}`, `\eqref{fontos3}`, `\eqref{fontos5}` (`arXiv:2202.08980v1`, Section 3,
  `strconv1.tex` L627–659): `tikhonovApprox`, `isMinOn_tikhonovApprox`,
  `gradient_add_smul_tikhonovApprox`, `gradient_tikhonovObj_tikhonovApprox`,
  `ae_differentiableAt_tikhonovApprox`, `tikhonovObj_sub_tikhonovApprox_ge`,
  `sub_le_tikhonovObj_sub_tikhonovApprox_add`, `tendsto_tikhonovApprox_atTop`.
* Strong Lyapunov functional `\eqref{Lyapunovstr}` and upper bound `\eqref{Lyapunovstrineq}`
  (`strconv1.tex` L680–685, L714–719): `strongLyapunovEnergy`, `strongLyapunovEnergy_nonneg`,
  `strongLyapunovEnergy_le`.
* Exact derivative `\eqref{strderiv}`, strong-convexity bound `\eqref{strderiv1}`, combined bound
  `\eqref{strderivforlimit}`, Young estimates `\eqref{xtderivest1}`–`\eqref{xtderivest2}`,
  `\eqref{strderivforlimit1}`, and pre-Gronwall inequality `\eqref{forgronwal}` (`strconv1.tex`
  L686–760): `hasDerivAt_strongLyapunovEnergy`, `strongLyapunovEnergy_deriv_le`,
  `strongLyapunovEnergy_deriv_forlimit_le`, `strongLyapunovEnergy_deriv_add_div_rpow_le`,
  `ae_strongLyapunovEnergy_deriv_add_div_rpow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Tikhonov Approximation Curve and Minimum-Norm Minimizer Bridges -/

section TikhonovApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Power-law Tikhonov approximation curve $x_t$, defined at time $t$ as the unique global minimizer
of $x \mapsto g(x) + \frac{a}{2 t^p}\|x\|^2$ via `InnerProductSpace.tikhonovCurve g (a / t ^ p)`. -/
noncomputable def tikhonovApprox (g : H → ℝ) (a p t : ℝ) : H :=
  InnerProductSpace.tikhonovCurve g (a / t ^ p)

theorem tikhonovApprox_def (g : H → ℝ) (a p : ℝ) :
    tikhonovApprox g a p = fun t ↦ InnerProductSpace.tikhonovCurve g (a / t ^ p) := by
  rfl

@[simp, grind =]
theorem tikhonovApprox_apply (g : H → ℝ) (a p t : ℝ) :
    tikhonovApprox g a p t = InnerProductSpace.tikhonovCurve g (a / t ^ p) := by
  rfl

/-- The minimum-norm global minimizer `InnerProductSpace.minNormMinimizer` belongs to
`argminSet g`. -/
theorem mem_argminSet_minNormMinimizer {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) (hg_argmin : (argminSet g).Nonempty) :
    InnerProductSpace.minNormMinimizer g hg_conv hg_cont (argminSet_def g ▸ hg_argmin) ∈
      argminSet g := by
  rw [mem_argminSet_iff_isMinOn]
  exact InnerProductSpace.isMinOn_minNormMinimizer hg_conv hg_cont (argminSet_def g ▸ hg_argmin)

/-- At `InnerProductSpace.minNormMinimizer`, `g` attains its global minimum `minVal g`. -/
theorem minVal_eq_g_minNormMinimizer {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) (hg_argmin : (argminSet g).Nonempty) :
    minVal g =
      g (InnerProductSpace.minNormMinimizer g hg_conv hg_cont (argminSet_def g ▸ hg_argmin)) :=
  minVal_eq_of_mem_argminSet (mem_argminSet_minNormMinimizer hg_conv hg_cont hg_argmin)

/-- `InnerProductSpace.minNormMinimizer` has minimal norm among all elements of `argminSet g`. -/
theorem norm_minNormMinimizer_le_of_mem_argminSet {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) (hg_argmin : (argminSet g).Nonempty) {z : H}
    (hz : z ∈ argminSet g) :
    ‖InnerProductSpace.minNormMinimizer g hg_conv hg_cont (argminSet_def g ▸ hg_argmin)‖ ≤ ‖z‖ :=
  InnerProductSpace.norm_minNormMinimizer_le hg_conv hg_cont (argminSet_def g ▸ hg_argmin)
    (mem_argminSet_iff_isMinOn.mp hz)

/-- For convex differentiable `g`, `a > 0`, and `t > 0`, `tikhonovApprox g a p t` globally minimizes
`tikhonovObj g a p t` on `H`. -/
theorem isMinOn_tikhonovApprox {g : H → ℝ} {a p t : ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) (ha : 0 < a) (ht : 0 < t) :
    IsMinOn (tikhonovObj g a p t) Set.univ (tikhonovApprox g a p t) := by
  rw [tikhonovObj_eq_tikhonovReg, tikhonovApprox_apply]
  exact InnerProductSpace.isMinOn_tikhonovCurve hg_conv hg_diff
    (div_pos ha (Real.rpow_pos_of_pos ht p))

/-- First-order optimality identity $\nabla g(x_t) + \frac{a}{t^p} x_t = 0$ for the Tikhonov
approximation curve when `a > 0` and `t > 0`. -/
theorem gradient_add_smul_tikhonovApprox {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (ha : 0 < a) (ht : 0 < t) :
    gradient g (tikhonovApprox g a p t) + (a / t ^ p) • tikhonovApprox g a p t = 0 := by
  rw [tikhonovApprox_apply]
  exact InnerProductSpace.gradient_add_smul_tikhonovCurve hg_conv hg_diff
    (div_pos ha (Real.rpow_pos_of_pos ht p))

/-- Vanishing of the regularized gradient $\nabla g_t(x_t) = 0$ along `tikhonovApprox` for `a > 0`
and `t > 0`. -/
theorem gradient_tikhonovObj_tikhonovApprox {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (ha : 0 < a) (ht : 0 < t) :
    gradient (tikhonovObj g a p t) (tikhonovApprox g a p t) = 0 := by
  rw [gradient_tikhonovObj (hg_diff (tikhonovApprox g a p t)) a p t]
  exact gradient_add_smul_tikhonovApprox hg_conv hg_diff ha ht

/-- Strong-convexity quadratic growth of `tikhonovObj g a p t` around its unique minimizer
`tikhonovApprox g a p t`:
$\frac{a}{2 t^p}\|x - x_t\|^2 \le g_t(x) - g_t(x_t)$. -/
theorem tikhonovObj_sub_tikhonovApprox_ge {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (ht : 0 < t) (x : H) :
    a / (2 * t ^ p) * ‖x - tikhonovApprox g a p t‖ ^ 2 ≤
      tikhonovObj g a p t x - tikhonovObj g a p t (tikhonovApprox g a p t) := by
  rw [tikhonovObj_eq_tikhonovReg, tikhonovApprox_apply]
  have h := InnerProductSpace.tikhonovReg_sub_tikhonovCurve_ge hg_conv hg_diff
    (div_pos ha (Real.rpow_pos_of_pos ht p)) x
  simpa only [div_div, mul_comm (t ^ p) 2] using h

/-- Nonnegativity of the regularized objective gap $g_t(x) - g_t(x_t)$ for `a > 0` and `t > 0`. -/
theorem tikhonovObj_sub_tikhonovApprox_nonneg {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (ht : 0 < t) (x : H) :
    0 ≤ tikhonovObj g a p t x - tikhonovObj g a p t (tikhonovApprox g a p t) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hnn : 0 ≤ a / (2 * t ^ p) * ‖x - tikhonovApprox g a p t‖ ^ 2 := by positivity
  exact hnn.trans (tikhonovObj_sub_tikhonovApprox_ge hg_conv hg_diff ha ht x)

/-- Value-excess comparison bounding `g x - g y` by the regularized gap at `tikhonovApprox` plus
$\frac{a}{2 t^p}\|y\|^2$:
$g(x) - g(y) \le g_t(x) - g_t(x_t) + \frac{a}{2 t^p}\|y\|^2$. -/
theorem sub_le_tikhonovObj_sub_tikhonovApprox_add {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (ht : 0 < t) (x y : H) :
    g x - g y ≤
      tikhonovObj g a p t x - tikhonovObj g a p t (tikhonovApprox g a p t) +
        a / (2 * t ^ p) * ‖y‖ ^ 2 := by
  rw [tikhonovObj_eq_tikhonovReg, tikhonovApprox_apply]
  have h := InnerProductSpace.sub_le_tikhonovReg_sub_tikhonovCurve_add hg_conv hg_diff
    (div_pos ha (Real.rpow_pos_of_pos ht p)) x y
  simpa only [div_div, mul_comm (t ^ p) 2] using h

/-- Norm contraction bound: for any global minimizer `z ∈ argminSet g`, `a > 0`, and `t > 0`,
`‖tikhonovApprox g a p t‖ ≤ ‖z‖`. -/
theorem norm_tikhonovApprox_le_of_mem_argminSet {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (ht : 0 < t) {z : H} (hz : z ∈ argminSet g) :
    ‖tikhonovApprox g a p t‖ ≤ ‖z‖ := by
  rw [tikhonovApprox_apply]
  exact InnerProductSpace.norm_tikhonovCurve_le_of_isMinOn hg_conv hg_diff
    (div_pos ha (Real.rpow_pos_of_pos ht p)) (mem_argminSet_iff_isMinOn.mp hz)

/-- Uniform norm bound against the minimum-norm global minimizer: `‖tikhonovApprox g a p t‖ ≤ ‖x*‖`
for all `a > 0` and `t > 0`. -/
theorem norm_tikhonovApprox_le_minNormMinimizer {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (ht : 0 < t) :
    ‖tikhonovApprox g a p t‖ ≤
      ‖InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
        (argminSet_def g ▸ hg_argmin)‖ :=
  norm_tikhonovApprox_le_of_mem_argminSet hg_conv hg_diff ha ht
    (mem_argminSet_minNormMinimizer hg_conv hg_diff.continuous hg_argmin)

/-- Strong convergence of `tikhonovApprox g a p t` as `t → ∞` to the minimum-norm global minimizer
of `g` when `a > 0` and `p > 0`. -/
theorem tendsto_tikhonovApprox_atTop {g : H → ℝ} {a p : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (hp : 0 < p) :
    Filter.Tendsto (tikhonovApprox g a p) Filter.atTop
      (nhds (InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
        (argminSet_def g ▸ hg_argmin))) := by
  rw [tikhonovApprox_def]
  exact InnerProductSpace.tendsto_tikhonovCurve_div_rpow_atTop hg_conv hg_diff
    (argminSet_def g ▸ hg_argmin) ha hp

/-- Local Lipschitz regularity of `tikhonovApprox g a p` on every compact interval `[c, d]` with
`c > 0`, `a > 0`, and `p > 0`. -/
theorem lipschitzOnWith_tikhonovApprox_Icc {g : H → ℝ} {a p c : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (d : ℝ) :
    LipschitzOnWith
      ((‖InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
          (argminSet_def g ▸ hg_argmin)‖ / c ^ p) *
        (p * max (c ^ (p - 1)) (d ^ (p - 1)))).toNNReal
      (tikhonovApprox g a p) (Set.Icc c d) := by
  rw [tikhonovApprox_def]
  exact InnerProductSpace.lipschitzOnWith_tikhonovCurve_div_rpow_Icc hg_conv hg_diff
    (argminSet_def g ▸ hg_argmin) ha hp hc d

/-- Pointwise derivative bound along `tikhonovApprox g a p`: at every `t > 0` where
`tikhonovApprox g a p` is differentiable, `‖deriv (tikhonovApprox g a p) t‖ ≤ (p / t) * ‖x_t‖`. -/
theorem norm_deriv_tikhonovApprox_le {g : H → ℝ} {a p t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (hp : 0 < p) (ht : 0 < t)
    (hd : DifferentiableAt ℝ (tikhonovApprox g a p) t) :
    ‖deriv (tikhonovApprox g a p) t‖ ≤ p / t * ‖tikhonovApprox g a p t‖ := by
  rw [tikhonovApprox_def] at hd ⊢
  exact InnerProductSpace.norm_deriv_tikhonovCurve_div_rpow_le hg_conv hg_diff ha hp ht hd

/-- Almost-everywhere differentiability and sharp derivative bound for `tikhonovApprox g a p` on
`(0, ∞)` when `a > 0` and `p > 0`:
`‖deriv (tikhonovApprox g a p) t‖ ≤ (p / t) * ‖tikhonovApprox g a p t‖`. -/
theorem ae_differentiableAt_tikhonovApprox {g : H → ℝ} {a p : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (hp : 0 < p) :
    ∀ᵐ t ∂MeasureTheory.volume, 0 < t →
      DifferentiableAt ℝ (tikhonovApprox g a p) t ∧
        ‖deriv (tikhonovApprox g a p) t‖ ≤ p / t * ‖tikhonovApprox g a p t‖ := by
  rw [tikhonovApprox_def]
  exact InnerProductSpace.ae_differentiableAt_and_norm_deriv_tikhonovCurve_div_rpow_le hg_conv
    hg_diff (argminSet_def g ▸ hg_argmin) ha hp

end TikhonovApprox

/-! ### 2. Strong-Convergence Lyapunov Functional and Coercivity Bounds -/

section StrongLyapunovEnergyDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong-convergence Lyapunov energy functional $E(t)$ tracking a trajectory `x : ℝ → H` relative
to the moving Tikhonov minimizer `tikhonovApprox g a p t`:
$$E(t) = t^{2q}(g_t(x(t)) - g_t(x_t)) + \frac{1}{2}\|b(x(t) - x_t) + t^q \dot{x}(t)\|^2
  + \frac{b(\alpha - b - q t^{q-1})}{2}\|x(t) - x_t\|^2.$$ -/
noncomputable def strongLyapunovEnergy (g : H → ℝ) (α q a p b : ℝ) (x : ℝ → H) (t : ℝ) : ℝ :=
  t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
    (1 / 2) * ‖b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t‖ ^ 2 +
    b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2

theorem strongLyapunovEnergy_def (g : H → ℝ) (α q a p b : ℝ) (x : ℝ → H) :
    strongLyapunovEnergy g α q a p b x = fun t ↦
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
        (1 / 2) * ‖b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem strongLyapunovEnergy_apply (g : H → ℝ) (α q a p b : ℝ) (x : ℝ → H) (t : ℝ) :
    strongLyapunovEnergy g α q a p b x t =
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
        (1 / 2) * ‖b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
  rfl

/-- Quadratic upper bound on `strongLyapunovEnergy` for `0 ≤ t`:
$$E(t) \le t^{2q}(g_t(x(t)) - g_t(x_t)) + t^{2q}\|\dot{x}(t)\|^2
  + \frac{b(\alpha + b - q t^{q-1})}{2}\|x(t) - x_t\|^2.$$ -/
theorem strongLyapunovEnergy_le (g : H → ℝ) (α q a p b : ℝ) (x : ℝ → H) {t : ℝ} (ht : 0 ≤ t) :
    strongLyapunovEnergy g α q a p b x t ≤
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
        t ^ (2 * q) * ‖deriv x t‖ ^ 2 +
        b * (α + b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
  set u := b • (x t - tikhonovApprox g a p t)
  set v := t ^ q • deriv x t
  have hquad :
      (1 / 2 : ℝ) * ‖u + v‖ ^ 2 ≤
        b ^ 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 + (t ^ q) ^ 2 * ‖deriv x t‖ ^ 2 := by
    have hp1 := norm_add_sq_real u v
    have hp2 := norm_sub_sq_real u v
    have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    have hu_n : ‖u‖ ^ 2 = b ^ 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv_n : ‖v‖ ^ 2 = (t ^ q) ^ 2 * ‖deriv x t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  have h2q : (t ^ q) ^ 2 = t ^ (2 * q) := by
    rw [← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht, Nat.cast_ofNat, mul_comm]
  rw [h2q] at hquad
  simp only [strongLyapunovEnergy_apply]
  linarith

/-- Regularized objective-gap coercivity bound: when `0 ≤ b` and `0 ≤ α - b - q * t ^ (q - 1)`,
`strongLyapunovEnergy` dominates
`t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t))`. -/
theorem tikhonovObj_sub_le_of_strongLyapunovEnergy {g : H → ℝ} {α q a p b t : ℝ} (x : ℝ → H)
    (hb : 0 ≤ b) (hcoef : 0 ≤ α - b - q * t ^ (q - 1)) :
    t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) ≤
      strongLyapunovEnergy g α q a p b x t := by
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t‖ ^ 2 := by
    positivity
  have h3 : 0 ≤ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hb hcoef) zero_le_two) (sq_nonneg _)
  simp only [strongLyapunovEnergy_apply]
  linarith

/-- Strong-convexity distance coercivity bound: when `0 < a`, `0 ≤ b`, `0 < t`, and
`0 ≤ α - b - q * t ^ (q - 1)`, `strongLyapunovEnergy` dominates
`(a / 2) * t ^ (2 * q - p) * ‖x t - tikhonovApprox g a p t‖ ^ 2`. -/
theorem norm_sub_tikhonovApprox_sq_le_of_strongLyapunovEnergy_reg {g : H → ℝ} {α q a p b t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) (hcoef : 0 ≤ α - b - q * t ^ (q - 1)) (x : ℝ → H) :
    a / 2 * t ^ (2 * q - p) * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
      strongLyapunovEnergy g α q a p b x t := by
  have h1 := tikhonovObj_sub_tikhonovApprox_ge (p := p) hg_conv hg_diff ha ht (x t)
  have ht2q : 0 ≤ t ^ (2 * q) := (Real.rpow_pos_of_pos ht (2 * q)).le
  have hmul := mul_le_mul_of_nonneg_left h1 ht2q
  have hexp : t ^ (2 * q) * (a / (2 * t ^ p)) = a / 2 * t ^ (2 * q - p) := by
    rw [Real.rpow_sub ht (2 * q) p]
    ring
  calc a / 2 * t ^ (2 * q - p) * ‖x t - tikhonovApprox g a p t‖ ^ 2
      = t ^ (2 * q) * (a / (2 * t ^ p) * ‖x t - tikhonovApprox g a p t‖ ^ 2) := by
        rw [← mul_assoc, hexp]
    _ ≤ t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) :=
        hmul
    _ ≤ strongLyapunovEnergy g α q a p b x t :=
        tikhonovObj_sub_le_of_strongLyapunovEnergy x hb hcoef

/-- Damping distance coercivity bound: when `0 < a` and `0 < t`, `strongLyapunovEnergy` dominates
`b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2`. -/
theorem norm_sub_tikhonovApprox_sq_le_of_strongLyapunovEnergy_damping {g : H → ℝ} {α q a p b t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (ht : 0 < t) (x : ℝ → H) :
    b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
      strongLyapunovEnergy g α q a p b x t := by
  have h1 : 0 ≤
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) :=
    mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le
      (tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha ht (x t))
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t‖ ^ 2 := by
    positivity
  simp only [strongLyapunovEnergy_apply]
  linarith

/-- Nonnegativity of `strongLyapunovEnergy` when `0 < a`, `0 ≤ b`, `0 < t`, and
`0 ≤ α - b - q * t ^ (q - 1)`. -/
theorem strongLyapunovEnergy_nonneg {g : H → ℝ} {α q a p b t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) (hcoef : 0 ≤ α - b - q * t ^ (q - 1)) (x : ℝ → H) :
    0 ≤ strongLyapunovEnergy g α q a p b x t := by
  have h1 : 0 ≤
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) :=
    mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le
      (tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha ht (x t))
  exact h1.trans (tikhonovObj_sub_le_of_strongLyapunovEnergy x hb hcoef)

/-- Velocity coercivity bound: when `0 < a`, `0 < b`, `0 < δ`, `0 < t`, and
`δ ≤ α - b - q * t ^ (q - 1)`, we have
`t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤ (4 + 4 * b / δ) * strongLyapunovEnergy g α q a p b x t`. -/
theorem norm_deriv_sq_le_of_strongLyapunovEnergy {g : H → ℝ} {α q a p b δ t : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (ht : 0 < t)
    (hcoef : δ ≤ α - b - q * t ^ (q - 1)) (x : ℝ → H) :
    t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤
      (4 + 4 * b / δ) * strongLyapunovEnergy g α q a p b x t := by
  have hg_nn : 0 ≤
      t ^ (2 * q) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) :=
    mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le
      (tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha ht (x t))
  set u := b • (x t - tikhonovApprox g a p t)
  set v := t ^ q • deriv x t
  have hv_norm : ‖v‖ ^ 2 = t ^ (2 * q) * ‖deriv x t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht q), mul_pow, sq,
      ← Real.rpow_add ht, ← two_mul]
  have hu_norm : ‖u‖ ^ 2 = b ^ 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow]
  have htri_sq : ‖v‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    set w := u + v
    have hp1 := norm_add_sq_real w u
    have hp2 := norm_sub_sq_real w u
    have heq : w - u = v := add_sub_cancel_left u v
    have hnn : 0 ≤ ‖w + u‖ ^ 2 := sq_nonneg _
    rw [heq] at hp2
    linarith
  have hterm2 : (1 / 2 : ℝ) * ‖u + v‖ ^ 2 ≤ strongLyapunovEnergy g α q a p b x t := by
    have h3 : 0 ≤ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hb.le (hδ.le.trans hcoef)) zero_le_two) (sq_nonneg _)
    simp only [strongLyapunovEnergy_apply]
    linarith
  have hterm3 : b * δ / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
      strongLyapunovEnergy g α q a p b x t := by
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖u + v‖ ^ 2 := by positivity
    have hmono : b * δ / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 := by
      gcongr
    simp only [strongLyapunovEnergy_apply]
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hterm2 (show (0 : ℝ) ≤ 4 by norm_num)
  have hmul3 := mul_le_mul_of_nonneg_left hterm3 (show (0 : ℝ) ≤ 4 * b / δ by positivity)
  have hcancel :
      (4 * b / δ) * (b * δ / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2) =
        2 * (b ^ 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2) := by
    field_simp
    ring
  rw [← hv_norm]
  linarith [htri_sq, hu_norm, hmul2, hmul3, hcancel]

end StrongLyapunovEnergyDef

/-! ### 3. Local Absolute Continuity of `strongLyapunovEnergy` -/

section StrongLyapunovAC

private lemma absolutelyContinuousOnInterval_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {u : ℝ → E} {c d : ℝ} (hu : AbsolutelyContinuousOnInterval u c d) :
    AbsolutelyContinuousOnInterval (fun s ↦ ‖u s‖ ^ 2) c d := by
  obtain ⟨M, hM⟩ := hu.exists_bound
  set B := max M 0
  let S : Set E := {z : E | ‖z‖ ≤ B}
  have hmaps : MapsTo u (Set.uIcc c d) S := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  have hlip : LipschitzOnWith (2 * B).toNNReal (fun z : E ↦ ‖z‖ ^ 2) S := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.coe_toNNReal (2 * B) (by positivity), Real.dist_eq, dist_eq_norm]
    have hsum_le : |‖z₁‖ + ‖z₂‖| ≤ 2 * B := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg z₁) (norm_nonneg z₂))]
      linarith [show ‖z₁‖ ≤ B from hz₁, show ‖z₂‖ ≤ B from hz₂]
    calc |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2|
        = |‖z₁‖ + ‖z₂‖| * |‖z₁‖ - ‖z₂‖| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (2 * B) * ‖z₁ - z₂‖ :=
          mul_le_mul hsum_le (abs_norm_sub_norm_le z₁ z₂) (abs_nonneg _) (by positivity)
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hu

private lemma absolutelyContinuousOnInterval_rpow_const {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (r : ℝ) : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s ^ r) c d := by
  refine ContDiffOn.absolutelyContinuousOnInterval fun s hs ↦ ?_
  rw [Set.uIcc_of_le hcd] at hs
  exact (Real.contDiffAt_rpow_const_of_ne (p := r) (lt_of_lt_of_le hc hs.1).ne').contDiffWithinAt

private lemma ac_tikhonovObj_comp {E : Type*} [NormedAddCommGroup E]
    (g : E → ℝ) (y : ℝ → E) (a p : ℝ) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hgy : AbsolutelyContinuousOnInterval (fun s ↦ g (y s)) c d)
    (hy : AbsolutelyContinuousOnInterval y c d) :
    AbsolutelyContinuousOnInterval (fun s ↦ tikhonovObj g a p s (y s)) c d := by
  have hrpow := absolutelyContinuousOnInterval_rpow_const hc hcd (-p)
  refine (hgy.add ((hrpow.const_mul (a / 2)).mul
    (absolutelyContinuousOnInterval_norm_sq hy))).congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hcd] at hs
  simp only [Pi.add_apply, Pi.mul_apply, tikhonovObj_apply,
    Real.rpow_neg (lt_of_lt_of_le hc hs.1).le]
  ring

section HilbertAC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma absolutelyContinuousOnInterval_g_tikhonovApprox {g : H → ℝ} {a p c d : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (fun s ↦ g (tikhonovApprox g a p s)) c d := by
  set γ := tikhonovApprox g a p
  set x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
    (argminSet_def g ▸ hg_argmin)
  have hγ_lip_Icc := lipschitzOnWith_tikhonovApprox_Icc hg_conv hg_diff hg_argmin ha hp hc d
  have hγ_ac : AbsolutelyContinuousOnInterval γ c d := by
    rw [← Set.uIcc_of_le hcd] at hγ_lip_Icc
    exact hγ_lip_Icc.absolutelyContinuousOnInterval
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  set M := (a / c ^ p) * ‖x_star‖
  let S : Set H := γ '' Set.uIcc c d
  have hgrad_le : ∀ y ∈ S, ‖gradient g y‖ ≤ M := by
    rintro y ⟨s, hs, rfl⟩
    rw [Set.uIcc_of_le hcd] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hc hs.1
    have hgrad_eq : gradient g (γ s) = -((a / s ^ p) • γ s) :=
      eq_neg_of_add_eq_zero_left (gradient_add_smul_tikhonovApprox hg_conv hg_diff ha hs_pos)
    have hdiv_le : a / s ^ p ≤ a / c ^ p :=
      div_le_div_of_nonneg_left ha.le hcp_pos (Real.rpow_le_rpow hc.le hs.1 hp.le)
    rw [hgrad_eq, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha (Real.rpow_pos_of_pos hs_pos p))]
    exact mul_le_mul hdiv_le (norm_tikhonovApprox_le_minNormMinimizer hg_conv hg_diff hg_argmin
      ha hs_pos) (norm_nonneg _) (by positivity)
  have hlip_g : LipschitzOnWith M.toNNReal g S := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.coe_toNNReal M (by positivity), Real.dist_eq, dist_eq_norm]
    have hsub_le : ∀ u ∈ S, ∀ v ∈ S, g u - g v ≤ M * ‖u - v‖ := fun u hu v _ ↦ by
      have hconv := sub_ge_inner_gradient hg_conv hg_diff u v
      have hcs : -⟪gradient g u, v - u⟫_ℝ ≤ ‖gradient g u‖ * ‖u - v‖ := by
        simpa only [norm_sub_rev] using
          (neg_le_abs _).trans (abs_real_inner_le_norm (gradient g u) (v - u))
      exact (by linarith : g u - g v ≤ -⟪gradient g u, v - u⟫_ℝ).trans
        (hcs.trans (mul_le_mul_of_nonneg_right (hgrad_le u hu) (norm_nonneg _)))
    have h21 := hsub_le y₂ hy₂ y₁ hy₁
    rw [norm_sub_rev] at h21
    exact abs_sub_le_iff.mpr ⟨hsub_le y₁ hy₁ y₂ hy₂, h21⟩
  exact hlip_g.comp_absolutelyContinuousOnInterval (mapsTo_image γ (Set.uIcc c d)) hγ_ac

/-- Local absolute continuity of `strongLyapunovEnergy` on every compact interval `[c, d]` with
`0 < t₀ < c ≤ d` along any classical solution `x` of the Tikhonov dynamical system. -/
theorem absolutelyContinuousOnInterval_strongLyapunovEnergy {g : H → ℝ}
    {α q a p t₀ c d : ℝ} {u₀ v₀ : H} {x : ℝ → H} (b : ℝ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (ha : 0 < a) (hp : 0 < p)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (hc : t₀ < c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (strongLyapunovEnergy g α q a p b x) c d := by
  have hc_pos : 0 < c := ht₀.trans hc
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  have hsub_Ici : Set.uIcc c d ⊆ Set.Ici t₀ := fun s hs ↦ by
    rw [Set.uIcc_of_le hcd] at hs; exact (hc.trans_le hs.1).le
  have hx_c1 : ContDiffOn ℝ 1 x (Set.uIcc c d) :=
    (hx.contDiffOn.of_le (by norm_num)).mono hsub_Ici
  have hx_ac : AbsolutelyContinuousOnInterval x c d := hx_c1.absolutelyContinuousOnInterval
  have hdx_ac : AbsolutelyContinuousOnInterval (deriv x) c d := by
    refine (hx.contDiffOn_derivWithin.mono hsub_Ici).absolutelyContinuousOnInterval.congr
      fun s hs ↦ ?_
    rw [Set.uIcc_of_le hcd] at hs
    exact hx.derivWithin_eq_deriv_of_gt (hc.trans_le hs.1)
  set γ := tikhonovApprox g a p
  have hγ_ac : AbsolutelyContinuousOnInterval γ c d := by
    have hlip := lipschitzOnWith_tikhonovApprox_Icc hg_conv hg_diff hg_argmin ha hp hc_pos d
    rw [← Set.uIcc_of_le hcd] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hgx_ac : AbsolutelyContinuousOnInterval (fun s ↦ g (x s)) c d :=
    (hg_smooth.comp_contDiffOn hx_c1).absolutelyContinuousOnInterval
  have hgγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ g (γ s)) c d :=
    absolutelyContinuousOnInterval_g_tikhonovApprox hg_conv hg_diff hg_argmin ha hp hc_pos hcd
  have hgt_x := ac_tikhonovObj_comp g x a p hc_pos hcd hgx_ac hx_ac
  have hgt_γ := ac_tikhonovObj_comp g γ a p hc_pos hcd hgγ_ac hγ_ac
  have hterm1 := (absolutelyContinuousOnInterval_rpow_const hc_pos hcd (2 * q)).mul
    (hgt_x.sub hgt_γ)
  have hw_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ b • (x s - γ s) + s ^ q • deriv x s) c d :=
    ((hx_ac.sub hγ_ac).const_smul b).add
      ((absolutelyContinuousOnInterval_rpow_const hc_pos hcd q).smul hdx_ac)
  have hterm2 := (absolutelyContinuousOnInterval_norm_sq hw_ac).const_mul (1 / 2)
  have hconst_αb : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ α - b) c d :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hcoef3 := (hconst_αb.sub
    ((absolutelyContinuousOnInterval_rpow_const hc_pos hcd (q - 1)).const_mul q)).const_mul (b / 2)
  have hterm3 := hcoef3.mul (absolutelyContinuousOnInterval_norm_sq (hx_ac.sub hγ_ac))
  refine ((hterm1.add hterm2).add hterm3).congr fun s _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, strongLyapunovEnergy_apply, γ]
  ring

end HilbertAC

end StrongLyapunovAC

/-! ### 4. Exact Derivative and Differential Inequalities up to Gronwall Form -/

section StrongLyapunovDeriv

private lemma rpow_add_eq {t a b c : ℝ} (ht : 0 < t) (h : a + b = c) :
    t ^ a * t ^ b = t ^ c := by
  rw [← Real.rpow_add ht, h]

private lemma norm_mul_le_young {c u v : ℝ} (hc : 0 < c) :
    u * v ≤ c / 2 * u ^ 2 + 1 / (2 * c) * v ^ 2 := by
  have hexp : c / 2 * u ^ 2 + 1 / (2 * c) * v ^ 2 - u * v = (c * u - v) ^ 2 / (2 * c) := by
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hnn : 0 ≤ (c * u - v) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma eventually_mul_rpow_le {c r B : ℝ} (hr : r < 0) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, c * t ^ r ≤ B := by
  have htend : Tendsto (fun t : ℝ ↦ c * t ^ r) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ ↦ t ^ r) atTop (𝓝 0) by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hr)).const_mul c
  exact (htend.eventually (gt_mem_nhds hB)).mono fun _ h ↦ h.le

private lemma neg_inner_le_young_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} {c M : ℝ} (hc : 0 < c) (hu : ‖u‖ ^ 2 ≤ M) :
    -⟪u, v⟫_ℝ ≤ c / 2 * M + 1 / (2 * c) * ‖v‖ ^ 2 := by
  have hcs : -⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm u v)
  have hy := norm_mul_le_young (u := ‖u‖) (v := ‖v‖) hc
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ c / 2 by positivity)
  linarith

section HilbertDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact interior derivative of `strongLyapunovEnergy` at any time `t > t₀` (`0 < t₀`, `0 < a`)
where `tikhonovApprox g a p` has derivative `γ'`. -/
theorem hasDerivAt_strongLyapunovEnergy {g : H → ℝ} {α q a p t₀ t : ℝ}
    {u₀ v₀ γ' : H} {x : ℝ → H} (b : ℝ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t)
    (hγ : HasDerivAt (tikhonovApprox g a p) γ' t) :
    HasDerivAt (strongLyapunovEnergy g α q a p b x)
      (2 * q * t ^ (2 * q - 1) *
          (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
        t ^ (2 * q) *
          (⟪gradient (tikhonovObj g a p t) (x t), deriv x t⟫_ℝ -
            a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2 +
            a * p / (2 * t ^ (p + 1)) * ‖tikhonovApprox g a p t‖ ^ 2) +
        ⟪b • (deriv x t - γ') + (q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t,
          b • (x t - tikhonovApprox g a p t) + t ^ q • deriv x t⟫_ℝ +
        b * (q * (1 - q) * t ^ (q - 2)) / 2 * ‖x t - tikhonovApprox g a p t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) * ⟪deriv x t - γ', x t - tikhonovApprox g a p t⟫_ℝ) t := by
  have ht_pos : 0 < t := ht₀.trans ht
  set γ := tikhonovApprox g a p
  have hx' : HasDerivAt x (deriv x t) t := hx.hasDerivAt_of_gt ht
  have hv' : HasDerivAt (deriv x) (deriv (deriv x) t) t := hx.hasDerivAt_deriv_of_gt ht
  have hgrad_γ : gradient g (γ t) + (a / t ^ p) • γ t = 0 :=
    gradient_add_smul_tikhonovApprox hg_conv hg_diff ha ht_pos
  have hgrad_x : gradient (tikhonovObj g a p t) (x t) = gradient g (x t) + (a / t ^ p) • x t :=
    gradient_tikhonovObj (hg_diff (x t)) a p t
  have hgap : HasDerivAt (fun s ↦ tikhonovObj g a p s (x s) - tikhonovObj g a p s (γ s))
      (⟪gradient (tikhonovObj g a p t) (x t), deriv x t⟫_ℝ -
        a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2 +
        a * p / (2 * t ^ (p + 1)) * ‖γ t‖ ^ 2) t := by
    refine ((hasDerivAt_tikhonovObj_comp hg_diff ht_pos hx').sub
      (hasDerivAt_tikhonovObj_comp hg_diff ht_pos hγ)).congr_deriv ?_
    rw [hgrad_γ, inner_zero_left, hgrad_x]; ring
  have hd1 := (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht_pos.ne')).mul hgap
  have hw : HasDerivAt (fun s ↦ b • (x s - γ s) + s ^ q • deriv x s)
      (b • (deriv x t - γ') + ((q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t)) t :=
    (((hx'.sub hγ).const_smul b).add
      ((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht_pos.ne')).smul hv')).congr_deriv (by abel)
  have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖b • (x s - γ s) + s ^ q • deriv x s‖ ^ 2)
      ⟪b • (deriv x t - γ') + (q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t,
        b • (x t - γ t) + t ^ q • deriv x t⟫_ℝ t := by
    refine (hw.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [← add_assoc, real_inner_comm]; ring
  have hcoeff3 : HasDerivAt (fun s ↦ b * (α - b - q * s ^ (q - 1)) / 2)
      (b * (q * (1 - q) * t ^ (q - 2)) / 2) t := by
    have hr := Real.hasDerivAt_rpow_const (x := t) (p := q - 1) (Or.inl ht_pos.ne')
    refine ((((hasDerivAt_const t (α - b)).sub (hr.const_mul q)).const_mul b).div_const
      2).congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]; ring
  have hd3 : HasDerivAt (fun s ↦ b * (α - b - q * s ^ (q - 1)) / 2 * ‖x s - γ s‖ ^ 2)
      (b * (q * (1 - q) * t ^ (q - 2)) / 2 * ‖x t - γ t‖ ^ 2 +
        b * (α - b - q * t ^ (q - 1)) * ⟪deriv x t - γ', x t - γ t⟫_ℝ) t := by
    refine (hcoeff3.mul (hx'.sub hγ).norm_sq).congr_deriv ?_
    rw [Pi.sub_apply, real_inner_comm]; ring
  have hsum : HasDerivAt (strongLyapunovEnergy g α q a p b x)
      ((2 * q * t ^ (2 * q - 1) * (tikhonovObj g a p t (x t) - tikhonovObj g a p t (γ t)) +
          t ^ (2 * q) * (⟪gradient (tikhonovObj g a p t) (x t), deriv x t⟫_ℝ -
            a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2 +
            a * p / (2 * t ^ (p + 1)) * ‖γ t‖ ^ 2)) +
        ⟪b • (deriv x t - γ') + (q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t,
          b • (x t - γ t) + t ^ q • deriv x t⟫_ℝ +
        (b * (q * (1 - q) * t ^ (q - 2)) / 2 * ‖x t - γ t‖ ^ 2 +
          b * (α - b - q * t ^ (q - 1)) * ⟪deriv x t - γ', x t - γ t⟫_ℝ)) t :=
    ((hd1.add hd2).add hd3).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [strongLyapunovEnergy_apply, γ])
  exact hsum.congr_deriv (by ring)

/-- Strong-convexity differential inequality for `strongLyapunovEnergy` at any `t > t₀`
(`0 < t₀`, `0 < a`, `0 ≤ b`) where `HasDerivAt (tikhonovApprox g a p) γ' t`. -/
theorem strongLyapunovEnergy_deriv_le {g : H → ℝ} {α q a p b t₀ t : ℝ}
    {u₀ v₀ γ' : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t)
    (hγ : HasDerivAt (tikhonovApprox g a p) γ' t) :
    deriv (strongLyapunovEnergy g α q a p b x) t ≤
      (2 * q * t ^ (2 * q - 1) - b * t ^ q) *
          (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) -
        a * p / (2 * t ^ (p - 2 * q + 1)) *
          (‖x t‖ ^ 2 - ‖tikhonovApprox g a p t‖ ^ 2) +
        (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 +
        b * (q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p)) / 2 *
          ‖x t - tikhonovApprox g a p t‖ ^ 2 -
        b * (α - q * t ^ (q - 1)) * ⟪γ', x t - tikhonovApprox g a p t⟫_ℝ -
        b * t ^ q * ⟪γ', deriv x t⟫_ℝ := by
  have ht_pos : 0 < t := ht₀.trans ht
  rw [(hasDerivAt_strongLyapunovEnergy b hg_conv hg_diff ht₀ ha hx ht hγ).deriv]
  set γ := tikhonovApprox g a p
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have hgrad_x : gradient (tikhonovObj g a p t) (x t) = gradient g (x t) + (a / t ^ p) • x t :=
    gradient_tikhonovObj (hg_diff (x t)) a p t
  have hvec_eq :
      b • (deriv x t - γ') + (q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t =
        (b + q * t ^ (q - 1) - α) • deriv x t -
          t ^ q • gradient (tikhonovObj g a p t) (x t) - b • γ' := by
    rw [hx.deriv_deriv_eq_of_gt ht, hgrad_x, smul_sub, smul_sub, smul_sub, smul_add,
      smul_smul, smul_smul, mul_div_cancel₀ α htq_pos.ne']
    module
  have h2q : t ^ q * t ^ q = t ^ (2 * q) := rpow_add_eq ht_pos (by ring)
  have hp_exp : t ^ (2 * q) * (a * p / (2 * t ^ (p + 1))) =
      a * p / (2 * t ^ (p - 2 * q + 1)) := by
    rw [← rpow_add_eq ht_pos (show 2 * q + (p - 2 * q + 1) = p + 1 by ring)]
    have hne1 : t ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have hne2 : t ^ (p - 2 * q + 1) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp
  have halg :
      t ^ (2 * q) * (⟪gradient (tikhonovObj g a p t) (x t), deriv x t⟫_ℝ -
          a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2 +
          a * p / (2 * t ^ (p + 1)) * ‖γ t‖ ^ 2) +
        ⟪b • (deriv x t - γ') + (q * t ^ (q - 1)) • deriv x t + t ^ q • deriv (deriv x) t,
          b • (x t - γ t) + t ^ q • deriv x t⟫_ℝ +
        b * (α - b - q * t ^ (q - 1)) * ⟪deriv x t - γ', x t - γ t⟫_ℝ =
      - (a * p / (2 * t ^ (p - 2 * q + 1)) * (‖x t‖ ^ 2 - ‖γ t‖ ^ 2)) +
        (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 -
        b * t ^ q * ⟪gradient (tikhonovObj g a p t) (x t), x t - γ t⟫_ℝ -
        b * (α - q * t ^ (q - 1)) * ⟪γ', x t - γ t⟫_ℝ -
        b * t ^ q * ⟪γ', deriv x t⟫_ℝ := by
    rw [hvec_eq]
    simp only [inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linear_combination - (‖x t‖ ^ 2 - ‖γ t‖ ^ 2) * hp_exp -
      ⟪gradient (tikhonovObj g a p t) (x t), deriv x t⟫_ℝ * h2q
  have hsc := tikhonovObj_sub_ge_inner_add_norm_sq a p t hg_conv hg_diff (x t) (γ t)
  rw [← hgrad_x, ge_iff_le, ← neg_sub (x t) (γ t), inner_neg_right] at hsc
  have hmul := mul_le_mul_of_nonneg_left hsc (mul_nonneg hb htq_pos.le)
  have hqp : b * t ^ q * (a / (2 * t ^ p) * ‖x t - γ t‖ ^ 2) =
      b * a * t ^ (q - p) / 2 * ‖x t - γ t‖ ^ 2 := by
    rw [← mul_assoc, Real.rpow_sub ht_pos q p]; ring
  linarith

/-- Combined differential inequality bounding `deriv E t + (K / t ^ r) * E t` at any `t > t₀`
(`0 < t₀`, `0 < a`, `0 ≤ b`, `0 ≤ K`) where `HasDerivAt (tikhonovApprox g a p) γ' t`. -/
theorem strongLyapunovEnergy_deriv_forlimit_le {g : H → ℝ} {α q a p b K r t₀ t : ℝ}
    {u₀ v₀ γ' : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t)
    (hγ : HasDerivAt (tikhonovApprox g a p) γ' t) :
    deriv (strongLyapunovEnergy g α q a p b x) t +
        (K / t ^ r) * strongLyapunovEnergy g α q a p b x t ≤
      (2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r)) *
          (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) -
        a * p / (2 * t ^ (p - 2 * q + 1)) *
          (‖x t‖ ^ 2 - ‖tikhonovApprox g a p t‖ ^ 2) +
        (b + q * t ^ (q - 1) - α + K * t ^ (q - r)) * t ^ q * ‖deriv x t‖ ^ 2 +
        b * (q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p) +
          (α + b - q * t ^ (q - 1)) * K * t ^ (-r)) / 2 *
          ‖x t - tikhonovApprox g a p t‖ ^ 2 -
        b * (α - q * t ^ (q - 1)) * ⟪γ', x t - tikhonovApprox g a p t⟫_ℝ -
        b * t ^ q * ⟪γ', deriv x t⟫_ℝ := by
  have ht_pos : 0 < t := ht₀.trans ht
  have h1 := strongLyapunovEnergy_deriv_le (b := b) hg_conv hg_diff ht₀ ha hb hx ht hγ
  have h2 := mul_le_mul_of_nonneg_left (strongLyapunovEnergy_le g α q a p b x ht_pos.le)
    (div_nonneg hK (Real.rpow_pos_of_pos ht_pos r).le)
  have he1 : (K / t ^ r) * t ^ (2 * q) = K * t ^ (2 * q - r) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub ht_pos (2 * q) r]
  have he2 : K * t ^ (2 * q - r) = (K * t ^ (q - r)) * t ^ q := by
    rw [mul_assoc, rpow_add_eq ht_pos (show (q - r) + q = 2 * q - r by ring)]
  have he3 : (K / t ^ r) * (b * (α + b - q * t ^ (q - 1)) / 2) =
      b * ((α + b - q * t ^ (q - 1)) * K * t ^ (-r)) / 2 := by
    rw [Real.rpow_neg ht_pos.le]; ring
  linear_combination h1 + h2 +
    (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) * he1 +
    ‖deriv x t‖ ^ 2 * (he1.trans he2) +
    ‖x t - tikhonovApprox g a p t‖ ^ 2 * he3

/-- Pointwise bound on `deriv E t + (K / t ^ r) * E t` after Cauchy–Schwarz, Young's inequalities
with parameters `β, γ > 0`, and the norm bound `‖x_t‖ ≤ ‖x*‖`, at every `t > t₀` where
`tikhonovApprox g a p` is differentiable and `0 ≤ α - q * t ^ (q - 1)`. -/
theorem strongLyapunovEnergy_deriv_add_div_rpow_le {g : H → ℝ}
    {α q a p b K r β γ t₀ t : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (ha : 0 < a) (hp : 0 < p) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hβ : 0 < β) (hγ_pos : 0 < γ) (hαq : 0 ≤ α - q * t ^ (q - 1))
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t)
    (hd_approx : DifferentiableAt ℝ (tikhonovApprox g a p) t) :
    deriv (strongLyapunovEnergy g α q a p b x) t +
        (K / t ^ r) * strongLyapunovEnergy g α q a p b x t ≤
      (2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r)) *
          (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) +
        (b + q * t ^ (q - 1) - α + K * t ^ (q - r) + b * γ) * t ^ q * ‖deriv x t‖ ^ 2 +
        b * (q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p) +
          (α + b - q * t ^ (q - 1)) * K * t ^ (-r) +
          (α - q * t ^ (q - 1)) / β * t ^ (q - p)) / 2 *
          ‖x t - tikhonovApprox g a p t‖ ^ 2 +
        (a * p / 2 * t ^ (2 * q - p - 1) +
          β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) +
          b * p ^ 2 / (4 * γ) * t ^ (q - 2)) *
          ‖InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
            (argminSet_def g ▸ hg_argmin)‖ ^ 2 := by
  have ht_pos : 0 < t := ht₀.trans ht
  set x_t := tikhonovApprox g a p t
  set γ' := deriv (tikhonovApprox g a p) t
  set x_star := InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
    (argminSet_def g ▸ hg_argmin)
  have hbase := strongLyapunovEnergy_deriv_forlimit_le (b := b) (K := K) (r := r)
    hg_conv hg_diff ht₀ ha hb hK hx ht hd_approx.hasDerivAt
  have hxt_sq : ‖x_t‖ ^ 2 ≤ ‖x_star‖ ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg x_t)
      (norm_tikhonovApprox_le_minNormMinimizer (p := p) hg_conv hg_diff hg_argmin ha ht_pos)
  have hγ_sq : ‖γ'‖ ^ 2 ≤ p ^ 2 / t ^ 2 * ‖x_star‖ ^ 2 := by
    have h1 := mul_self_le_mul_self (norm_nonneg γ')
      (norm_deriv_tikhonovApprox_le hg_conv hg_diff ha hp ht_pos hd_approx)
    calc ‖γ'‖ ^ 2 = ‖γ'‖ * ‖γ'‖ := sq _
      _ ≤ (p / t * ‖x_t‖) * (p / t * ‖x_t‖) := h1
      _ = p ^ 2 / t ^ 2 * ‖x_t‖ ^ 2 := by ring
      _ ≤ p ^ 2 / t ^ 2 * ‖x_star‖ ^ 2 := mul_le_mul_of_nonneg_left hxt_sq (by positivity)
  have hreg_drop :
      -(a * p / (2 * t ^ (p - 2 * q + 1)) * (‖x t‖ ^ 2 - ‖x_t‖ ^ 2)) ≤
        a * p / 2 * t ^ (2 * q - p - 1) * ‖x_star‖ ^ 2 := by
    have hpos_den : 0 < 2 * t ^ (p - 2 * q + 1) :=
      mul_pos zero_lt_two (Real.rpow_pos_of_pos ht_pos _)
    have hdrop_x : 0 ≤ a * p / (2 * t ^ (p - 2 * q + 1)) * ‖x t‖ ^ 2 := by positivity
    have hexp : a * p / (2 * t ^ (p - 2 * q + 1)) = a * p / 2 * t ^ (2 * q - p - 1) := by
      rw [show 2 * q - p - 1 = -(p - 2 * q + 1) by ring, Real.rpow_neg ht_pos.le]; ring
    calc -(a * p / (2 * t ^ (p - 2 * q + 1)) * (‖x t‖ ^ 2 - ‖x_t‖ ^ 2))
        ≤ a * p / (2 * t ^ (p - 2 * q + 1)) * ‖x_t‖ ^ 2 := by linarith
      _ = a * p / 2 * t ^ (2 * q - p - 1) * ‖x_t‖ ^ 2 := by rw [hexp]
      _ ≤ a * p / 2 * t ^ (2 * q - p - 1) * ‖x_star‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hxt_sq
            (mul_nonneg (by positivity) (Real.rpow_pos_of_pos ht_pos _).le)
  have hyoung1 :
      -(b * (α - q * t ^ (q - 1)) * ⟪γ', x t - x_t⟫_ℝ) ≤
        β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) * ‖x_star‖ ^ 2 +
          b * ((α - q * t ^ (q - 1)) / β * t ^ (q - p)) / 2 * ‖x t - x_t‖ ^ 2 := by
    have hy := neg_inner_le_young_sq (v := x t - x_t)
      (mul_pos hβ (Real.rpow_pos_of_pos ht_pos (p - q))) hγ_sq
    have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg hb hαq)
    have hinv : 1 / (2 * (β * t ^ (p - q))) = 1 / (2 * β) * t ^ (q - p) := by
      rw [show q - p = -(p - q) by ring, Real.rpow_neg ht_pos.le]; ring
    have hrpow_div : t ^ (p - q) / t ^ 2 = t ^ (p - q - 2) := by
      rw [Real.rpow_sub ht_pos (p - q) 2, Real.rpow_two]
    calc -(b * (α - q * t ^ (q - 1)) * ⟪γ', x t - x_t⟫_ℝ)
        = (b * (α - q * t ^ (q - 1))) * (-⟪γ', x t - x_t⟫_ℝ) := by ring
      _ ≤ (b * (α - q * t ^ (q - 1))) *
            (β * t ^ (p - q) / 2 * (p ^ 2 / t ^ 2 * ‖x_star‖ ^ 2) +
              1 / (2 * (β * t ^ (p - q))) * ‖x t - x_t‖ ^ 2) := hmul
      _ = β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * (t ^ (p - q) / t ^ 2) * ‖x_star‖ ^ 2 +
            (b * (α - q * t ^ (q - 1))) * (1 / (2 * (β * t ^ (p - q)))) * ‖x t - x_t‖ ^ 2 := by
          ring
      _ = β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) * ‖x_star‖ ^ 2 +
            b * ((α - q * t ^ (q - 1)) / β * t ^ (q - p)) / 2 * ‖x t - x_t‖ ^ 2 := by
          rw [hrpow_div, hinv]; ring
  have hyoung2 :
      -(b * t ^ q * ⟪γ', deriv x t⟫_ℝ) ≤
        b * p ^ 2 / (4 * γ) * t ^ (q - 2) * ‖x_star‖ ^ 2 +
          b * γ * t ^ q * ‖deriv x t‖ ^ 2 := by
    have hy := neg_inner_le_young_sq (v := deriv x t) (c := 1 / (2 * γ)) (by positivity) hγ_sq
    have hmul := mul_le_mul_of_nonneg_left hy
      (mul_nonneg hb (Real.rpow_pos_of_pos ht_pos q).le)
    have hc2_inv : 1 / (2 * (1 / (2 * γ))) = γ := by
      have hne : γ ≠ 0 := hγ_pos.ne'; field_simp
    have hrpow_q2 : t ^ q / t ^ 2 = t ^ (q - 2) := by
      rw [Real.rpow_sub ht_pos q 2, Real.rpow_two]
    calc -(b * t ^ q * ⟪γ', deriv x t⟫_ℝ)
        = (b * t ^ q) * (-⟪γ', deriv x t⟫_ℝ) := by ring
      _ ≤ (b * t ^ q) * ((1 / (2 * γ)) / 2 * (p ^ 2 / t ^ 2 * ‖x_star‖ ^ 2) +
            1 / (2 * (1 / (2 * γ))) * ‖deriv x t‖ ^ 2) := hmul
      _ = b * p ^ 2 / (4 * γ) * (t ^ q / t ^ 2) * ‖x_star‖ ^ 2 +
            b * (1 / (2 * (1 / (2 * γ)))) * t ^ q * ‖deriv x t‖ ^ 2 := by ring
      _ = b * p ^ 2 / (4 * γ) * t ^ (q - 2) * ‖x_star‖ ^ 2 +
            b * γ * t ^ q * ‖deriv x t‖ ^ 2 := by rw [hrpow_q2, hc2_inv]
  linarith [hbase, hreg_drop, hyoung1, hyoung2]

/-- Asymptotic pre-Gronwall differential inequality for `strongLyapunovEnergy`: when
`0 < q < 1`, `0 < p < q + 1`, `0 < α`, and `0 < a`, there exist parameters
`0 < b < α`, `K > 0`, `β > 0`, `γ > 0`, and `t₃ > t₀` such that
`(α - b) / 2 ≤ α - b - q * t ^ (q - 1)` and `0 < α - q * t ^ (q - 1)` for all `t ≥ t₃`, and almost
everywhere on `[t₃, ∞)`:
$$\dot{E}(t) + \frac{K}{t^{\max(q, p-q)}} E(t) \le
  \left(\frac{a p}{2} t^{2q-p-1} + \frac{\beta p^2 b(\alpha - q t^{q-1})}{2} t^{p-q-2}
    + \frac{b p^2}{4\gamma} t^{q-2}\right)\|x^*\|^2.$$ -/
theorem ae_strongLyapunovEnergy_deriv_add_div_rpow_le {g : H → ℝ}
    {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hp0 : 0 < p) (hpq : p < q + 1)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ b K β γ t₃ : ℝ,
      0 < b ∧ b < α ∧ 0 < K ∧ 0 < β ∧ 0 < γ ∧ t₀ < t₃ ∧
      (∀ t ≥ t₃, (α - b) / 2 ≤ α - b - q * t ^ (q - 1) ∧ 0 < α - q * t ^ (q - 1)) ∧
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₃),
        deriv (strongLyapunovEnergy g α q a p b x) t +
            (K / t ^ max q (p - q)) * strongLyapunovEnergy g α q a p b x t ≤
          (a * p / 2 * t ^ (2 * q - p - 1) +
            β * p ^ 2 * b * (α - q * t ^ (q - 1)) / 2 * t ^ (p - q - 2) +
            b * p ^ 2 / (4 * γ) * t ^ (q - 2)) *
            ‖InnerProductSpace.minNormMinimizer g hg_conv hg_diff.continuous
              (argminSet_def g ▸ hg_argmin)‖ ^ 2 := by
  let b : ℝ := α / 2
  let γ : ℝ := 1 / 2
  let β : ℝ := 2 * α / a
  let K : ℝ := min (α / 8) (a / (6 * α))
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < α := by dsimp [b]; linarith
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hβ_pos : 0 < β := by positivity
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  have hK_le_α8 : K ≤ α / 8 := min_le_left _ _
  have hK_le_a6α : K ≤ a / (6 * α) := min_le_right _ _
  have hK_lt_b : K < b := by dsimp [b]; linarith
  have hK_lt_m1 : K < α - b * (1 + γ) := by dsimp [b, γ]; linarith
  have hK_lt_m2 : (α + b) * K + α / β < a := by
    have hα_div_β : α / β = a / 2 := by
      dsimp [β]; have := hα.ne'; have := ha.ne'; field_simp
    have hαb_mul : (α + b) * K ≤ a / 4 := by
      refine (mul_le_mul_of_nonneg_left hK_le_a6α (by positivity)).trans_eq ?_
      dsimp [b]; have := hα.ne'; field_simp; ring
    linarith
  have hqm1_neg : q - 1 < 0 := by linarith
  have hpm2_neg : p - 2 < 0 := by linarith
  have hall : ∀ᶠ t : ℝ in atTop,
      t₀ < t ∧ 1 ≤ t ∧ q * t ^ (q - 1) ≤ (α - b) / 2 ∧
        2 * q * t ^ (q - 1) ≤ b - K ∧
        q * t ^ (q - 1) ≤ α - b * (1 + γ) - K ∧
        q * (1 - q) * t ^ (p - 2) ≤ a - ((α + b) * K + α / β) :=
    (eventually_gt_atTop t₀).and ((eventually_ge_atTop (1 : ℝ)).and
      ((eventually_mul_rpow_le hqm1_neg (by linarith)).and
        ((eventually_mul_rpow_le hqm1_neg (sub_pos.mpr hK_lt_b)).and
          ((eventually_mul_rpow_le hqm1_neg (sub_pos.mpr hK_lt_m1)).and
            (eventually_mul_rpow_le hpm2_neg (sub_pos.mpr hK_lt_m2))))))
  obtain ⟨t₃, ht₃_all⟩ := Filter.eventually_atTop.mp hall
  obtain ⟨ht₀_lt_t₃, _, _, _, _, _⟩ := ht₃_all t₃ le_rfl
  refine ⟨b, K, β, γ, t₃, hb_pos, hb_lt, hK_pos, hβ_pos, hγ_pos, ht₀_lt_t₃, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, hdamp, _, _, _⟩ := ht₃_all t ht
    exact ⟨by linarith, by linarith⟩
  · rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_differentiableAt_tikhonovApprox (p := p) hg_conv hg_diff hg_argmin ha hp0]
      with t ht_ae ht_mem
    obtain ⟨ht_gt_t₀, ht_ge_one, hdamp, hc1, hc2, hc3⟩ := ht₃_all t ht_mem
    have ht_pos : 0 < t := ht₀.trans ht_gt_t₀
    obtain ⟨hd_approx, _⟩ := ht_ae ht_pos
    set r := max q (p - q)
    have hforlimit1 := strongLyapunovEnergy_deriv_add_div_rpow_le (b := b) (K := K) (r := r)
      hg_conv hg_diff hg_argmin ht₀ ha hp0 hb_pos.le hK_pos.le hβ_pos hγ_pos (by linarith)
      hx ht_gt_t₀ hd_approx
    have hK_qr_le : K * t ^ (q - r) ≤ K :=
      mul_le_of_le_one_right hK_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos ht_ge_one (by linarith [le_max_left q (p - q)]))
    have hK_pqr : (α + b) * K * t ^ (p - q - r) ≤ (α + b) * K :=
      mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos ht_ge_one (by linarith [le_max_right q (p - q)]))
    have hline1_le :
        (2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r)) *
          (tikhonovObj g a p t (x t) - tikhonovObj g a p t (tikhonovApprox g a p t)) ≤ 0 := by
      have hfactor : 2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r) =
          t ^ q * (2 * q * t ^ (q - 1) - b + K * t ^ (q - r)) := by
        rw [← rpow_add_eq ht_pos (show q + (q - 1) = 2 * q - 1 by ring),
          ← rpow_add_eq ht_pos (show q + (q - r) = 2 * q - r by ring)]
        ring
      refine mul_nonpos_of_nonpos_of_nonneg ?_
        (tikhonovObj_sub_tikhonovApprox_nonneg hg_conv hg_diff ha ht_pos (x t))
      rw [hfactor]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos q).le (by linarith)
    have hline2_le :
        (b + q * t ^ (q - 1) - α + K * t ^ (q - r) + b * γ) * t ^ q * ‖deriv x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos ht_pos q).le)
        (sq_nonneg _)
    have hline3_le :
        b * (q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p) +
          (α + b - q * t ^ (q - 1)) * K * t ^ (-r) +
          (α - q * t ^ (q - 1)) / β * t ^ (q - p)) / 2 *
          ‖x t - tikhonovApprox g a p t‖ ^ 2 ≤ 0 := by
      have hqt_pos : 0 < q * t ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos ht_pos _)
      have hdrop1 : (α + b - q * t ^ (q - 1)) * K * t ^ (-r) ≤ (α + b) * K * t ^ (-r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK_pos.le)
          (Real.rpow_pos_of_pos ht_pos _).le
      have hdrop2 : (α - q * t ^ (q - 1)) / β * t ^ (q - p) ≤ (α / β) * t ^ (q - p) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hβ_pos.le)
          (Real.rpow_pos_of_pos ht_pos _).le
      have hfactor :
          q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p) + (α + b) * K * t ^ (-r) +
            (α / β) * t ^ (q - p) =
          t ^ (q - p) * (q * (1 - q) * t ^ (p - 2) - a + (α + b) * K * t ^ (p - q - r) +
            α / β) := by
        rw [← rpow_add_eq ht_pos (show (q - p) + (p - 2) = q - 2 by ring),
          ← rpow_add_eq ht_pos (show (q - p) + (p - q - r) = -r by ring)]
        ring
      have hstep :
          t ^ (q - p) * (q * (1 - q) * t ^ (p - 2) - a + (α + b) * K * t ^ (p - q - r) +
            α / β) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos _).le (by linarith)
      have hcoef_np :
          b * (q * (1 - q) * t ^ (q - 2) - a * t ^ (q - p) +
            (α + b - q * t ^ (q - 1)) * K * t ^ (-r) +
            (α - q * t ^ (q - 1)) / β * t ^ (q - p)) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hb_pos.le (by linarith [hdrop1, hdrop2, hfactor, hstep]))
          zero_le_two
      exact mul_nonpos_of_nonpos_of_nonneg hcoef_np (sq_nonneg _)
    exact hforlimit1.trans
      (add_le_of_nonpos_left (add_nonpos (add_nonpos hline1_le hline2_le) hline3_le))

end HilbertDeriv

end StrongLyapunovDeriv

end Papers.arxiv_2202_08980
