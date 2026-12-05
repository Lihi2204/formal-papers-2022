module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Munro Krull, Christoph Börgers, "Why
   strengthening gap junctions may hinder action potential propagation", arXiv:2205.12185,
   https://arxiv.org/abs/2205.12185. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Single-Cell Model, Gap-Junction Coupling, Rest Excitability, and Asymptotic Voltage

This module formalizes the foundational single-cell cubic model, gap-junction coupling, rest
excitability criterion, global forward ODE solution, and asymptotic equilibration voltage
$v_\infty$ from Sections 2.1–2.3 and 2.7 of Erin Munro Krull and Christoph Börgers, *Why
strengthening gap junctions may hinder action potential propagation* (`arXiv:2205.12185`), under
standard Lean axioms.

## Main declarations

- `firingCurrent`, `firingCurrentDeriv`, `firingCurrentSecondDeriv`: the cubic firing current
  $F(v) = v(v - v_T)(1 - v)$ and its first and second derivatives, with `hasDerivAt_firingCurrent`,
  `hasDerivAt_firingCurrentDeriv`, and `contDiff_firingCurrent`.
- `inflectionPoint`, `localMinPoint`, `localMaxPoint`, `restCollapsePoint`, `criticalSegment`:
  distinguished points $v_i, v_{\min}, v_{\max}, v_E$ and the critical segment $[v_{\min}, v_i]$,
  with ordering inequalities for $0 < v_T < 1 / 2$, convexity/concavity (`convexOn_firingCurrent`,
  `concaveOn_firingCurrent`), and strict monotonicity (`strictMonoOn_firingCurrent`,
  `strictMonoOn_firingCurrentDeriv`, `strictAntiOn_firingCurrentDeriv`).
- `gapCurrent`, `cellRhs`: the gap-junction current $G(v) = g(k + 1)v - g v_u$ and ODE vector
  field $F(v) - G(v)$, with regularity, factorizations, and boundary sign estimates.
- `kExc`, `IsExcitableAtRest`, `isExcitableAtRest_iff`: exact excitability characterization
  $g(k + 1) < F'(v_E)$ (equivalently $k < k_{\mathrm{exc}}(g)$) when all neighbors are at rest
  ($v_u = 0$), together with saddle-node collision at $v_E$ and uniqueness of the resting
  equilibrium above the boundary.
- `existsUnique_singleCellSolution`, `singleCellSolution`, `vInfty`, `isSmallestEquilibrium_vInfty`,
  `tendsto_singleCellSolution_vInfty`: global forward existence, compact trapping in
  $[0, \max(1, v_u)]$, uniqueness, and monotone convergence of the single-cell trajectory from
  $v(0) = 0$ to the smallest equilibrium $v_\infty$.

## Source correspondence

- Section 2.1: `firingCurrent`, `firingCurrentDeriv`,
  `firingCurrentSecondDeriv`, `inflectionPoint`, `localMinPoint`, `localMaxPoint`,
  `criticalSegment`.
- Section 2.2: `gapCurrent`, `cellRhs`,
  `singleCellSolution`.
- Section 2.3, Section 2.5: `restCollapsePoint`, `kExc`, `IsExcitableAtRest`,
  `isExcitableAtRest_iff`.
- Section 2.7: `vInfty`, `isSmallestEquilibrium_vInfty`,
  `tendsto_singleCellSolution_vInfty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_12185

open Filter Set
open scoped Topology

/-! ### 1. Single-Cell Cubic Firing Current -/

/-- The cubic firing current $F(v) = v(v - v_T)(1 - v)$ of an isolated excitable cell. -/
def firingCurrent (vT v : ℝ) : ℝ :=
  v * (v - vT) * (1 - v)

/-- Unfolding lemma for `firingCurrent`. -/
theorem firingCurrent_def (vT v : ℝ) :
    firingCurrent vT v = v * (v - vT) * (1 - v) := rfl

/-- The first derivative $F'(v) = -3v^2 + 2(1 + v_T)v - v_T$ of `firingCurrent`. -/
def firingCurrentDeriv (vT v : ℝ) : ℝ :=
  -3 * v ^ 2 + 2 * (1 + vT) * v - vT

/-- Unfolding lemma for `firingCurrentDeriv`. -/
theorem firingCurrentDeriv_def (vT v : ℝ) :
    firingCurrentDeriv vT v = -3 * v ^ 2 + 2 * (1 + vT) * v - vT := rfl

/-- The second derivative $F''(v) = -6v + 2(1 + v_T)$ of `firingCurrent`. -/
def firingCurrentSecondDeriv (vT v : ℝ) : ℝ :=
  -6 * v + 2 * (1 + vT)

/-- Unfolding lemma for `firingCurrentSecondDeriv`. -/
theorem firingCurrentSecondDeriv_def (vT v : ℝ) :
    firingCurrentSecondDeriv vT v = -6 * v + 2 * (1 + vT) := rfl

/-- The firing current is differentiable everywhere with derivative `firingCurrentDeriv`. -/
theorem hasDerivAt_firingCurrent (vT v : ℝ) :
    HasDerivAt (firingCurrent vT) (firingCurrentDeriv vT v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (x - vT)) (1 * (v - vT) + v * 1) v :=
    (hasDerivAt_id v).mul ((hasDerivAt_id v).sub_const vT)
  have h2 : HasDerivAt (fun x : ℝ ↦ x * (x - vT) * (1 - x))
      ((1 * (v - vT) + v * 1) * (1 - v) + v * (v - vT) * (-1)) v :=
    h1.mul ((hasDerivAt_id v).const_sub 1)
  refine h2.congr_deriv ?_
  rw [firingCurrentDeriv_def]
  ring

/-- The derivative `firingCurrentDeriv` is differentiable everywhere with derivative
`firingCurrentSecondDeriv`. -/
theorem hasDerivAt_firingCurrentDeriv (vT v : ℝ) :
    HasDerivAt (firingCurrentDeriv vT) (firingCurrentSecondDeriv vT v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -3 * x ^ 2) (-3 * (2 * v ^ (2 - 1))) v :=
    ((hasDerivAt_pow 2 v).const_mul (-3))
  have h2 : HasDerivAt (fun x : ℝ ↦ -3 * x ^ 2 + 2 * (1 + vT) * x - vT)
      (-3 * (2 * v ^ (2 - 1)) + 2 * (1 + vT) * 1 - 0) v :=
    (h1.add ((hasDerivAt_id v).const_mul (2 * (1 + vT)))).sub (hasDerivAt_const v vT)
  refine h2.congr_deriv ?_
  rw [firingCurrentSecondDeriv_def]
  ring

/-- The firing current is smooth ($C^n$ for every regularity order $n$). -/
theorem contDiff_firingCurrent (vT : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (firingCurrent vT) := by
  change ContDiff ℝ n (fun v : ℝ ↦ v * (v - vT) * (1 - v))
  exact (contDiff_id.mul (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id)

/-- The firing current is continuous. -/
theorem continuous_firingCurrent (vT : ℝ) : Continuous (firingCurrent vT) :=
  (contDiff_firingCurrent vT (n := 0)).continuous

/-- The firing current vanishes at rest $v = 0$. -/
@[simp]
theorem firingCurrent_zero (vT : ℝ) : firingCurrent vT 0 = 0 := by
  simp [firingCurrent]

/-- The firing current vanishes at threshold $v = v_T$. -/
@[simp]
theorem firingCurrent_self (vT : ℝ) : firingCurrent vT vT = 0 := by
  simp [firingCurrent]

/-- The firing current vanishes at peak voltage $v = 1$. -/
@[simp]
theorem firingCurrent_one (vT : ℝ) : firingCurrent vT 1 = 0 := by
  simp [firingCurrent]

/-- The equilibria of `firingCurrent vT` are precisely `0`, `vT`, and `1`. -/
theorem firingCurrent_eq_zero_iff (vT v : ℝ) :
    firingCurrent vT v = 0 ↔ v = 0 ∨ v = vT ∨ v = 1 := by
  rw [firingCurrent_def, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

/-- Value $F'(0) = -v_T$ of the derivative of the firing current at $v = 0$. -/
@[simp]
theorem firingCurrentDeriv_zero (vT : ℝ) : firingCurrentDeriv vT 0 = -vT := by
  simp [firingCurrentDeriv]

/-- Value $F'(v_T) = v_T (1 - v_T)$ of the derivative of the firing current at $v = v_T$. -/
theorem firingCurrentDeriv_self (vT : ℝ) : firingCurrentDeriv vT vT = vT * (1 - vT) := by
  rw [firingCurrentDeriv_def]
  ring

/-- Value $F'(1) = -(1 - v_T)$ of the derivative of the firing current at $v = 1$. -/
theorem firingCurrentDeriv_one (vT : ℝ) : firingCurrentDeriv vT 1 = -(1 - vT) := by
  rw [firingCurrentDeriv_def]
  ring

/-- When $0 < v_T$, the resting equilibrium $v = 0$ is linearly stable: $F'(0) < 0$. -/
theorem firingCurrentDeriv_zero_neg {vT : ℝ} (hvT0 : 0 < vT) :
    firingCurrentDeriv vT 0 < 0 := by
  rw [firingCurrentDeriv_zero]
  linarith

/-- When $0 < v_T < 1$, the threshold equilibrium $v = v_T$ is linearly unstable: $F'(v_T) > 0$. -/
theorem firingCurrentDeriv_self_pos {vT : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1) :
    0 < firingCurrentDeriv vT vT := by
  rw [firingCurrentDeriv_self]
  exact mul_pos hvT0 (sub_pos.mpr hvT1)

/-- When $v_T < 1$, the peak equilibrium $v = 1$ is linearly stable: $F'(1) < 0$. -/
theorem firingCurrentDeriv_one_neg {vT : ℝ} (hvT1 : vT < 1) :
    firingCurrentDeriv vT 1 < 0 := by
  rw [firingCurrentDeriv_one]
  linarith

/-- For $0 \le v_T$ and $v < 0$, the firing current is strictly positive. -/
theorem firingCurrent_pos_of_neg {vT v : ℝ} (hvT0 : 0 ≤ vT) (hv : v < 0) :
    0 < firingCurrent vT v := by
  rw [firingCurrent_def]
  have h1 : v - vT < 0 := by linarith
  have h2 : 0 < 1 - v := by linarith
  exact mul_pos (mul_pos_of_neg_of_neg hv h1) h2

/-- For $0 < v < v_T \le 1$, the firing current is strictly negative. -/
theorem firingCurrent_neg_of_Ioo_zero {vT v : ℝ} (hvT1 : vT ≤ 1) (hv0 : 0 < v) (hvT : v < vT) :
    firingCurrent vT v < 0 := by
  rw [firingCurrent_def]
  have h1 : v - vT < 0 := by linarith
  have h2 : 0 < 1 - v := by linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv0 h1) h2

/-- For $0 \le v_T < v < 1$, the firing current is strictly positive. -/
theorem firingCurrent_pos_of_Ioo_one {vT v : ℝ} (hvT0 : 0 ≤ vT) (hvT : vT < v) (hv1 : v < 1) :
    0 < firingCurrent vT v := by
  rw [firingCurrent_def]
  have h0 : 0 < v := lt_of_le_of_lt hvT0 hvT
  have h1 : 0 < v - vT := by linarith
  have h2 : 0 < 1 - v := by linarith
  exact mul_pos (mul_pos h0 h1) h2

/-- For $v_T \le 1 < v$, the firing current is strictly negative. -/
theorem firingCurrent_neg_of_one_lt {vT v : ℝ} (hvT1 : vT ≤ 1) (hv : 1 < v) :
    firingCurrent vT v < 0 := by
  rw [firingCurrent_def]
  have h0 : 0 < v := by linarith
  have h1 : 0 < v - vT := by linarith
  have h2 : 1 - v < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos h0 h1) h2

/-- The inflection point $v_i = (v_T + 1) / 3$ of `firingCurrent vT`. -/
noncomputable def inflectionPoint (vT : ℝ) : ℝ :=
  (vT + 1) / 3

/-- Unfolding lemma for `inflectionPoint`. -/
theorem inflectionPoint_def (vT : ℝ) : inflectionPoint vT = (vT + 1) / 3 := rfl

/-- The local minimum point $v_{\min} = (1 + v_T - \sqrt{v_T^2 - v_T + 1}) / 3$ of
`firingCurrent vT`. -/
noncomputable def localMinPoint (vT : ℝ) : ℝ :=
  (1 + vT - Real.sqrt (vT ^ 2 - vT + 1)) / 3

/-- Unfolding lemma for `localMinPoint`. -/
theorem localMinPoint_def (vT : ℝ) :
    localMinPoint vT = (1 + vT - Real.sqrt (vT ^ 2 - vT + 1)) / 3 := rfl

/-- The local maximum point $v_{\max} = (1 + v_T + \sqrt{v_T^2 - v_T + 1}) / 3$ of
`firingCurrent vT`. -/
noncomputable def localMaxPoint (vT : ℝ) : ℝ :=
  (1 + vT + Real.sqrt (vT ^ 2 - vT + 1)) / 3

/-- Unfolding lemma for `localMaxPoint`. -/
theorem localMaxPoint_def (vT : ℝ) :
    localMaxPoint vT = (1 + vT + Real.sqrt (vT ^ 2 - vT + 1)) / 3 := rfl

/-- The rest-excitability collapse voltage $v_E = (1 + v_T) / 2$ where threshold and peak
equilibria coalesce when all neighbors are at rest. -/
noncomputable def restCollapsePoint (vT : ℝ) : ℝ :=
  (1 + vT) / 2

/-- Unfolding lemma for `restCollapsePoint`. -/
theorem restCollapsePoint_def (vT : ℝ) : restCollapsePoint vT = (1 + vT) / 2 := rfl

/-- The critical segment $[v_{\min}, v_i]$ on which threshold-rest collisions occur. -/
noncomputable def criticalSegment (vT : ℝ) : Set ℝ :=
  Set.Icc (localMinPoint vT) (inflectionPoint vT)

/-- Unfolding lemma for `criticalSegment`. -/
theorem criticalSegment_def (vT : ℝ) :
    criticalSegment vT = Set.Icc (localMinPoint vT) (inflectionPoint vT) := rfl

private theorem disc_pos (vT : ℝ) : 0 < vT ^ 2 - vT + 1 := by
  have h : vT ^ 2 - vT + 1 = (vT - 1 / 2) ^ 2 + 3 / 4 := by ring
  rw [h]
  positivity

private theorem sqrt_disc_sq (vT : ℝ) :
    Real.sqrt (vT ^ 2 - vT + 1) ^ 2 = vT ^ 2 - vT + 1 :=
  Real.sq_sqrt (disc_pos vT).le

private theorem sqrt_disc_pos (vT : ℝ) : 0 < Real.sqrt (vT ^ 2 - vT + 1) :=
  Real.sqrt_pos.mpr (disc_pos vT)

/-- The threshold lies strictly below the inflection point if and only if $v_T < 1 / 2$. -/
theorem threshold_lt_inflectionPoint_iff (vT : ℝ) :
    vT < inflectionPoint vT ↔ vT < 1 / 2 := by
  rw [inflectionPoint_def]
  constructor <;> intro h <;> linarith

/-- The inflection point is strictly greater than `localMinPoint`. -/
theorem localMinPoint_lt_inflectionPoint (vT : ℝ) :
    localMinPoint vT < inflectionPoint vT := by
  rw [localMinPoint_def, inflectionPoint_def]
  linarith [sqrt_disc_pos vT]

/-- The local maximum point is strictly greater than `inflectionPoint`. -/
theorem inflectionPoint_lt_localMaxPoint (vT : ℝ) :
    inflectionPoint vT < localMaxPoint vT := by
  rw [inflectionPoint_def, localMaxPoint_def]
  linarith [sqrt_disc_pos vT]

/-- When $0 < v_T$, the local minimum voltage $v_{\min}$ is strictly positive. -/
theorem localMinPoint_pos {vT : ℝ} (hvT0 : 0 < vT) : 0 < localMinPoint vT := by
  rw [localMinPoint_def]
  have hsq : Real.sqrt (vT ^ 2 - vT + 1) < 1 + vT := by
    nlinarith [sqrt_disc_sq vT, sqrt_disc_pos vT]
  linarith

/-- When $0 < v_T$, the local minimum lies strictly below the threshold $v_T$. -/
theorem localMinPoint_lt_threshold {vT : ℝ} (hvT0 : 0 < vT) :
    localMinPoint vT < vT := by
  rw [localMinPoint_def]
  have hlt : 1 - 2 * vT < Real.sqrt (vT ^ 2 - vT + 1) := by
    by_cases h : 0 ≤ 1 - 2 * vT
    · nlinarith [sqrt_disc_sq vT, sqrt_disc_pos vT]
    · exact lt_of_lt_of_le (not_le.mp h) (sqrt_disc_pos vT).le
  linarith

/-- When $v_T < 1 / 2$, the threshold lies strictly below the inflection point. -/
theorem threshold_lt_inflectionPoint {vT : ℝ} (hvT : vT < 1 / 2) :
    vT < inflectionPoint vT :=
  (threshold_lt_inflectionPoint_iff vT).mpr hvT

/-- When $0 < v_T$, the inflection point lies strictly below $v_E$. -/
theorem inflectionPoint_lt_restCollapsePoint {vT : ℝ} (hvT0 : 0 < vT) :
    inflectionPoint vT < restCollapsePoint vT := by
  rw [inflectionPoint_def, restCollapsePoint_def]
  linarith

/-- When $v_T < 1$, the collapse voltage $v_E$ lies strictly below $v_{\max}$. -/
theorem restCollapsePoint_lt_localMaxPoint {vT : ℝ} (hvT1 : vT < 1) :
    restCollapsePoint vT < localMaxPoint vT := by
  rw [restCollapsePoint_def, localMaxPoint_def]
  have hlt : 1 + vT < 2 * Real.sqrt (vT ^ 2 - vT + 1) := by
    have hsq : (1 + vT) ^ 2 < (2 * Real.sqrt (vT ^ 2 - vT + 1)) ^ 2 := by
      have h1 : (2 * Real.sqrt (vT ^ 2 - vT + 1)) ^ 2 = 4 * (vT ^ 2 - vT + 1) := by
        nlinarith [sqrt_disc_sq vT]
      have h2 : 0 < 3 * (1 - vT) ^ 2 := by nlinarith
      linarith
    nlinarith [sqrt_disc_pos vT]
  linarith

/-- When $v_T < 1$, the local maximum $v_{\max}$ lies strictly below $1$. -/
theorem localMaxPoint_lt_one {vT : ℝ} (hvT1 : vT < 1) : localMaxPoint vT < 1 := by
  rw [localMaxPoint_def]
  have hlt : Real.sqrt (vT ^ 2 - vT + 1) < 2 - vT := by
    have hpos : 0 < 2 - vT := by linarith
    have hsq : Real.sqrt (vT ^ 2 - vT + 1) ^ 2 < (2 - vT) ^ 2 := by
      rw [sqrt_disc_sq]
      linarith
    nlinarith [sqrt_disc_pos vT]
  linarith

/-- The local minimum $v_{\min}$ belongs to the critical segment. -/
theorem localMinPoint_mem_criticalSegment (vT : ℝ) :
    localMinPoint vT ∈ criticalSegment vT :=
  ⟨le_rfl, (localMinPoint_lt_inflectionPoint vT).le⟩

/-- The inflection point $v_i$ belongs to the critical segment. -/
theorem inflectionPoint_mem_criticalSegment (vT : ℝ) :
    inflectionPoint vT ∈ criticalSegment vT :=
  ⟨(localMinPoint_lt_inflectionPoint vT).le, le_rfl⟩

/-- When $0 < v_T < 1 / 2$, the threshold $v_T$ lies in the critical segment. -/
theorem threshold_mem_criticalSegment {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    vT ∈ criticalSegment vT :=
  ⟨(localMinPoint_lt_threshold hvT0).le, (threshold_lt_inflectionPoint hvT2).le⟩

/-- The first derivative of `firingCurrent` vanishes at `localMinPoint`. -/
@[simp]
theorem firingCurrentDeriv_localMinPoint (vT : ℝ) :
    firingCurrentDeriv vT (localMinPoint vT) = 0 := by
  rw [firingCurrentDeriv_def, localMinPoint_def]
  have h : Real.sqrt (vT ^ 2 - vT + 1) ^ 2 = vT ^ 2 - vT + 1 := sqrt_disc_sq vT
  nlinarith

/-- The first derivative of `firingCurrent` vanishes at `localMaxPoint`. -/
@[simp]
theorem firingCurrentDeriv_localMaxPoint (vT : ℝ) :
    firingCurrentDeriv vT (localMaxPoint vT) = 0 := by
  rw [firingCurrentDeriv_def, localMaxPoint_def]
  have h : Real.sqrt (vT ^ 2 - vT + 1) ^ 2 = vT ^ 2 - vT + 1 := sqrt_disc_sq vT
  nlinarith

/-- Factored form $F'(v) = -3(v - v_{\min})(v - v_{\max})$. -/
theorem firingCurrentDeriv_eq_factor (vT v : ℝ) :
    firingCurrentDeriv vT v = -3 * (v - localMinPoint vT) * (v - localMaxPoint vT) := by
  rw [firingCurrentDeriv_def, localMinPoint_def, localMaxPoint_def]
  have h : Real.sqrt (vT ^ 2 - vT + 1) ^ 2 = vT ^ 2 - vT + 1 := sqrt_disc_sq vT
  nlinarith

/-- The second derivative of `firingCurrent` vanishes at `inflectionPoint`. -/
@[simp]
theorem firingCurrentSecondDeriv_inflectionPoint (vT : ℝ) :
    firingCurrentSecondDeriv vT (inflectionPoint vT) = 0 := by
  rw [firingCurrentSecondDeriv_def, inflectionPoint_def]
  ring

/-- Factored form $F''(v) = -6(v - v_i)$. -/
theorem firingCurrentSecondDeriv_eq (vT v : ℝ) :
    firingCurrentSecondDeriv vT v = -6 * (v - inflectionPoint vT) := by
  rw [firingCurrentSecondDeriv_def, inflectionPoint_def]
  ring

/-- Explicit formula $F'(v_i) = (v_T^2 - v_T + 1) / 3$. -/
theorem firingCurrentDeriv_inflectionPoint_eq (vT : ℝ) :
    firingCurrentDeriv vT (inflectionPoint vT) = (vT ^ 2 - vT + 1) / 3 := by
  rw [firingCurrentDeriv_def, inflectionPoint_def]
  ring

/-- The slope $F'(v_i)$ at the inflection point is strictly positive for every $v_T$. -/
theorem firingCurrentDeriv_inflectionPoint_pos (vT : ℝ) :
    0 < firingCurrentDeriv vT (inflectionPoint vT) := by
  rw [firingCurrentDeriv_inflectionPoint_eq]
  exact div_pos (disc_pos vT) (by norm_num)

/-- When $0 < v_T < 1 / 2$, the firing current at the inflection point is strictly positive. -/
theorem firingCurrent_inflectionPoint_pos {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    0 < firingCurrent vT (inflectionPoint vT) := by
  refine firingCurrent_pos_of_Ioo_one hvT0.le (threshold_lt_inflectionPoint hvT2) ?_
  rw [inflectionPoint_def]
  linarith

/-- When $0 < v_T < 1$, the firing current at $v_{\min}$ is strictly negative. -/
theorem firingCurrent_localMinPoint_neg {vT : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1) :
    firingCurrent vT (localMinPoint vT) < 0 :=
  firingCurrent_neg_of_Ioo_zero hvT1.le (localMinPoint_pos hvT0)
    (localMinPoint_lt_threshold hvT0)

/-- The derivative $F'$ is strictly increasing on $(-\infty, v_i]$. -/
theorem strictMonoOn_firingCurrentDeriv (vT : ℝ) :
    StrictMonoOn (firingCurrentDeriv vT) (Set.Iic (inflectionPoint vT)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic, inflectionPoint_def] at hx hy
  rw [firingCurrentDeriv_def, firingCurrentDeriv_def]
  nlinarith

/-- The derivative $F'$ is strictly decreasing on $[v_i, \infty)$. -/
theorem strictAntiOn_firingCurrentDeriv (vT : ℝ) :
    StrictAntiOn (firingCurrentDeriv vT) (Set.Ici (inflectionPoint vT)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici, inflectionPoint_def] at hx hy
  rw [firingCurrentDeriv_def, firingCurrentDeriv_def]
  nlinarith

/-- The firing current $F$ is strictly convex on $(-\infty, v_i]$. -/
theorem strictConvexOn_firingCurrent (vT : ℝ) :
    StrictConvexOn ℝ (Set.Iic (inflectionPoint vT)) (firingCurrent vT) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic _)
    (continuous_firingCurrent vT).continuousOn ?_
  intro x hx y hy hxy
  rw [(hasDerivAt_firingCurrent vT x).deriv, (hasDerivAt_firingCurrent vT y).deriv]
  exact strictMonoOn_firingCurrentDeriv vT (interior_subset hx) (interior_subset hy) hxy

/-- The firing current $F$ is convex on $(-\infty, v_i]$. -/
theorem convexOn_firingCurrent (vT : ℝ) :
    ConvexOn ℝ (Set.Iic (inflectionPoint vT)) (firingCurrent vT) :=
  (strictConvexOn_firingCurrent vT).convexOn

/-- The firing current $F$ is strictly concave on $[v_i, \infty)$. -/
theorem strictConcaveOn_firingCurrent (vT : ℝ) :
    StrictConcaveOn ℝ (Set.Ici (inflectionPoint vT)) (firingCurrent vT) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _)
    (continuous_firingCurrent vT).continuousOn ?_
  intro x hx y hy hxy
  rw [(hasDerivAt_firingCurrent vT x).deriv, (hasDerivAt_firingCurrent vT y).deriv]
  exact strictAntiOn_firingCurrentDeriv vT (interior_subset hx) (interior_subset hy) hxy

/-- The firing current $F$ is concave on $[v_i, \infty)$. -/
theorem concaveOn_firingCurrent (vT : ℝ) :
    ConcaveOn ℝ (Set.Ici (inflectionPoint vT)) (firingCurrent vT) :=
  (strictConcaveOn_firingCurrent vT).concaveOn

/-- The firing current $F$ is strictly increasing on $[v_{\min}, v_{\max}]$. -/
theorem strictMonoOn_firingCurrent (vT : ℝ) :
    StrictMonoOn (firingCurrent vT) (Set.Icc (localMinPoint vT) (localMaxPoint vT)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_firingCurrent vT).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_firingCurrent vT x).deriv, firingCurrentDeriv_eq_factor]
  have h1 : 0 < x - localMinPoint vT := sub_pos.mpr hx.1
  have h2 : x - localMaxPoint vT < 0 := sub_neg.mpr hx.2
  nlinarith

/-- The firing current $F$ is strictly decreasing on $(-\infty, v_{\min}]$. -/
theorem strictAntiOn_firingCurrent_Iic (vT : ℝ) :
    StrictAntiOn (firingCurrent vT) (Set.Iic (localMinPoint vT)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (continuous_firingCurrent vT).continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_firingCurrent vT x).deriv, firingCurrentDeriv_eq_factor]
  have hmin : x < localMinPoint vT := hx
  have hmax : x < localMaxPoint vT :=
    hmin.trans ((localMinPoint_lt_inflectionPoint vT).trans (inflectionPoint_lt_localMaxPoint vT))
  nlinarith

/-- The firing current $F$ is strictly decreasing on $[v_{\max}, \infty)$. -/
theorem strictAntiOn_firingCurrent_Ici (vT : ℝ) :
    StrictAntiOn (firingCurrent vT) (Set.Ici (localMaxPoint vT)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_firingCurrent vT).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_firingCurrent vT x).deriv, firingCurrentDeriv_eq_factor]
  have hmax : localMaxPoint vT < x := hx
  have hmin : localMinPoint vT < x :=
    ((localMinPoint_lt_inflectionPoint vT).trans (inflectionPoint_lt_localMaxPoint vT)).trans hmax
  nlinarith

/-! ### 2. Gap-Junction Coupling -/

/-- The gap-junctional load current $G(v) = g(k + 1)v - g v_u$ from one upstream neighbor at
voltage $v_u$ and downstream neighbors of total relative conductance $k$ held at rest. -/
def gapCurrent (g k vu v : ℝ) : ℝ :=
  g * (k + 1) * v - g * vu

/-- Unfolding lemma for `gapCurrent`. -/
theorem gapCurrent_def (g k vu v : ℝ) :
    gapCurrent g k vu v = g * (k + 1) * v - g * vu := rfl

/-- The right-hand side $F(v) - G(v)$ of the single-cell ODE with gap-junction coupling. -/
def cellRhs (vT g k vu v : ℝ) : ℝ :=
  firingCurrent vT v - gapCurrent g k vu v

/-- Unfolding lemma for `cellRhs`. -/
theorem cellRhs_def (vT g k vu v : ℝ) :
    cellRhs vT g k vu v = firingCurrent vT v - gapCurrent g k vu v := rfl

/-- Expanded form $v(v - v_T)(1 - v) + g(v_u - v) - gkv$ matching the single-cell equation. -/
theorem cellRhs_eq_expanded (vT g k vu v : ℝ) :
    cellRhs vT g k vu v = v * (v - vT) * (1 - v) + g * (vu - v) - g * k * v := by
  rw [cellRhs_def, firingCurrent_def, gapCurrent_def]
  ring

/-- Evaluation $G(0) = -g v_u$ of the gap-junctional load current at rest. -/
@[simp]
theorem gapCurrent_zero (g k vu : ℝ) : gapCurrent g k vu 0 = -(g * vu) := by
  simp [gapCurrent]

/-- Evaluation $F(0) - G(0) = g v_u$ of the single-cell ODE right-hand side at rest. -/
@[simp]
theorem cellRhs_zero (vT g k vu : ℝ) : cellRhs vT g k vu 0 = g * vu := by
  simp [cellRhs]

/-- Evaluation $F(1) - G(1) = -g(k + 1 - v_u)$ of the single-cell ODE right-hand side at $v = 1$. -/
theorem cellRhs_one (vT g k vu : ℝ) : cellRhs vT g k vu 1 = -g * (k + 1 - vu) := by
  rw [cellRhs_def, firingCurrent_one, gapCurrent_def]
  ring

/-- Evaluation $F(v_u) - G(v_u) = F(v_u) - g k v_u$ of the single-cell ODE right-hand side at
$v = v_u$. -/
theorem cellRhs_vu (vT g k vu : ℝ) :
    cellRhs vT g k vu vu = firingCurrent vT vu - g * k * vu := by
  rw [cellRhs_def, gapCurrent_def]
  ring

/-- The gap-junctional current is linear in $v$ with constant derivative $g(k + 1)$. -/
theorem hasDerivAt_gapCurrent (g k vu v : ℝ) :
    HasDerivAt (gapCurrent g k vu) (g * (k + 1)) v := by
  have h : HasDerivAt (fun x : ℝ ↦ g * (k + 1) * x - g * vu) (g * (k + 1) * 1 - 0) v :=
    ((hasDerivAt_id v).const_mul (g * (k + 1))).sub (hasDerivAt_const v (g * vu))
  refine h.congr_deriv ?_
  ring

/-- The single-cell vector field `cellRhs` has derivative $F'(v) - g(k + 1)$. -/
theorem hasDerivAt_cellRhs (vT g k vu v : ℝ) :
    HasDerivAt (cellRhs vT g k vu) (firingCurrentDeriv vT v - g * (k + 1)) v :=
  (hasDerivAt_firingCurrent vT v).sub (hasDerivAt_gapCurrent g k vu v)

/-- The gap-junctional current is smooth ($C^n$ for every $n$). -/
theorem contDiff_gapCurrent (g k vu : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gapCurrent g k vu) := by
  change ContDiff ℝ n (fun v : ℝ ↦ g * (k + 1) * v - g * vu)
  exact (contDiff_const.mul contDiff_id).sub contDiff_const

/-- The single-cell vector field `cellRhs` is smooth ($C^n$ for every $n$). -/
theorem contDiff_cellRhs (vT g k vu : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cellRhs vT g k vu) :=
  (contDiff_firingCurrent vT).sub (contDiff_gapCurrent g k vu)

/-- The single-cell vector field `cellRhs` is continuous. -/
theorem continuous_cellRhs (vT g k vu : ℝ) : Continuous (cellRhs vT g k vu) :=
  (contDiff_cellRhs vT g k vu (n := 0)).continuous

/-- When $0 < v_T$, $g > 0$, $k \ge 0$, $v_u \ge 0$, and $v \le 0$, we have
$0 \le F(v) - G(v)$. -/
theorem cellRhs_nonneg_of_nonpos {vT g k vu v : ℝ} (hvT0 : 0 < vT)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) (hv : v ≤ 0) :
    0 ≤ cellRhs vT g k vu v := by
  rw [cellRhs_eq_expanded]
  have hf : 0 ≤ v * (v - vT) * (1 - v) := by
    have h1 : v - vT < 0 := by linarith
    have h2 : 0 < 1 - v := by linarith
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hv h1.le) h2.le
  have hgap1 : 0 ≤ g * (vu - v) := mul_nonneg hg.le (by linarith)
  have hgap2 : 0 ≤ -(g * k * v) := by
    have : g * k * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le hk) hv
    linarith
  linarith

/-- When $0 < v_T$, $g > 0$, $k \ge 0$, $v_u \ge 0$, and $v < 0$, the vector field
$F(v) - G(v)$ is strictly positive. -/
theorem cellRhs_pos_of_neg {vT g k vu v : ℝ} (hvT0 : 0 < vT)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) (hv : v < 0) :
    0 < cellRhs vT g k vu v := by
  rw [cellRhs_def]
  have hf : 0 < firingCurrent vT v := firingCurrent_pos_of_neg hvT0.le hv
  have hg_neg : gapCurrent g k vu v < 0 := by
    rw [gapCurrent_def]
    have h1 : g * (k + 1) * v < 0 := mul_neg_of_pos_of_neg (mul_pos hg (by linarith)) hv
    have h2 : 0 ≤ g * vu := mul_nonneg hg.le hvu
    linarith
  linarith

/-- When $0 < v_T$, $g > 0$, $k \ge 0$, $v_u > 0$, and $v \le 0$, the vector field
$F(v) - G(v)$ is strictly positive. -/
theorem cellRhs_pos_of_nonpos_of_vu_pos {vT g k vu v : ℝ} (hvT0 : 0 < vT)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu) (hv : v ≤ 0) :
    0 < cellRhs vT g k vu v := by
  rw [cellRhs_eq_expanded]
  have hf : 0 ≤ v * (v - vT) * (1 - v) := by
    have h1 : v - vT < 0 := by linarith
    have h2 : 0 < 1 - v := by linarith
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hv h1.le) h2.le
  have hgap1 : 0 < g * (vu - v) := mul_pos hg (by linarith)
  have hgap2 : 0 ≤ -(g * k * v) := by
    have : g * k * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le hk) hv
    linarith
  linarith

/-- When $0 < v_T < 1$, $g > 0$, $k \ge 0$, and $v \ge \max(1, v_u)$, the vector field satisfies
$F(v) - G(v) \le 0$. -/
theorem cellRhs_nonpos_of_max_le {vT g k vu v : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hv : max 1 vu ≤ v) :
    cellRhs vT g k vu v ≤ 0 := by
  have hv1 : 1 ≤ v := (le_max_left 1 vu).trans hv
  have hv_vu : vu ≤ v := (le_max_right 1 vu).trans hv
  rw [cellRhs_eq_expanded]
  have hf : v * (v - vT) * (1 - v) ≤ 0 := by
    have h0 : 0 < v := by linarith
    have h1 : 0 < v - vT := by linarith
    have h2 : 1 - v ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h0 h1).le h2
  have hgap1 : g * (vu - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith)
  have hgap2 : 0 ≤ g * k * v := mul_nonneg (mul_nonneg hg.le hk) (by linarith)
  linarith

/-- At $v = \max(1, v_u)$, the single-cell vector field is nonpositive. -/
theorem cellRhs_max_nonpos {vT g k vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    cellRhs vT g k vu (max 1 vu) ≤ 0 :=
  cellRhs_nonpos_of_max_le hvT0 hvT1 hg hk le_rfl

/-! ### 3. All Neighbors at Rest and Excitability Boundary -/

/-- The critical connectivity ratio $k_{\mathrm{exc}}(g) = F'(v_E) / g - 1$ separating rest
excitability from non-excitability when all neighbors are held at rest. -/
noncomputable def kExc (vT g : ℝ) : ℝ :=
  firingCurrentDeriv vT (restCollapsePoint vT) / g - 1

/-- Unfolding lemma for `kExc`. -/
theorem kExc_def (vT g : ℝ) :
    kExc vT g = firingCurrentDeriv vT (restCollapsePoint vT) / g - 1 := rfl

/-- Exact value $F'(v_E) = (1 - v_T)^2 / 4$ at the rest collapse voltage $v_E = (1 + v_T)/2$. -/
theorem restCollapsePoint_deriv_eq (vT : ℝ) :
    firingCurrentDeriv vT (restCollapsePoint vT) = (1 - vT) ^ 2 / 4 := by
  rw [firingCurrentDeriv_def, restCollapsePoint_def]
  ring

/-- The ray tangency identity $F(v_E) = F'(v_E) v_E$ at $v_E = (1 + v_T)/2$. -/
theorem firingCurrent_restCollapsePoint (vT : ℝ) :
    firingCurrent vT (restCollapsePoint vT) =
      firingCurrentDeriv vT (restCollapsePoint vT) * restCollapsePoint vT := by
  rw [firingCurrent_def, restCollapsePoint_deriv_eq, restCollapsePoint_def]
  ring

/-- Exact factorization of the rest-neighbor vector field ($v_u = 0$) centered at $v_E$. -/
theorem cellRhs_zero_vu (vT g k v : ℝ) :
    cellRhs vT g k 0 v =
      -v * ((v - restCollapsePoint vT) ^ 2 -
        (firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1))) := by
  rw [cellRhs_def, firingCurrent_def, gapCurrent_def, restCollapsePoint_deriv_eq,
    restCollapsePoint_def]
  ring

/-- When $v_u = 0$, the central cell is excitable at rest if $v = 0$ is a linearly stable
equilibrium and there exist an unstable threshold $v_{\mathrm{thresh}} > 0$ and a linearly stable
peak $v_{\mathrm{peak}} > v_{\mathrm{thresh}}$. -/
def IsExcitableAtRest (vT g k : ℝ) : Prop :=
  (cellRhs vT g k 0 0 = 0 ∧ firingCurrentDeriv vT 0 < g * (k + 1)) ∧
    ∃ vThresh vPeak : ℝ,
      0 < vThresh ∧ vThresh < vPeak ∧
      cellRhs vT g k 0 vThresh = 0 ∧ cellRhs vT g k 0 vPeak = 0 ∧
      g * (k + 1) < firingCurrentDeriv vT vThresh ∧
      firingCurrentDeriv vT vPeak < g * (k + 1)

/-- Unfolding lemma for `IsExcitableAtRest`. -/
theorem isExcitableAtRest_def (vT g k : ℝ) :
    IsExcitableAtRest vT g k ↔
      (cellRhs vT g k 0 0 = 0 ∧ firingCurrentDeriv vT 0 < g * (k + 1)) ∧
        ∃ vThresh vPeak : ℝ,
          0 < vThresh ∧ vThresh < vPeak ∧
          cellRhs vT g k 0 vThresh = 0 ∧ cellRhs vT g k 0 vPeak = 0 ∧
          g * (k + 1) < firingCurrentDeriv vT vThresh ∧
          firingCurrentDeriv vT vPeak < g * (k + 1) := Iff.rfl

private theorem cellRhs_deriv_at_nonzero_zero_vu {vT g k v : ℝ} (hv0 : v ≠ 0)
    (hroot : cellRhs vT g k 0 v = 0) :
    firingCurrentDeriv vT v - g * (k + 1) = -2 * v * (v - restCollapsePoint vT) := by
  rw [cellRhs_zero_vu, mul_eq_zero] at hroot
  rcases hroot with hneg | hquad
  · exact absurd (neg_eq_zero.mp hneg) hv0
  · have hsum : (v - restCollapsePoint vT) ^ 2 =
        firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1) := sub_eq_zero.mp hquad
    rw [restCollapsePoint_deriv_eq] at hsum
    rw [restCollapsePoint_def] at hsum ⊢
    rw [firingCurrentDeriv_def]
    linear_combination -hsum

/-- Characterization of rest excitability over $0 < v_T < 1$: `IsExcitableAtRest vT g k` holds
if and only if $g(k + 1) < F'(v_E)$. -/
theorem isExcitableAtRest_iff_of_lt_one {vT g k : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) :
    IsExcitableAtRest vT g k ↔ g * (k + 1) < firingCurrentDeriv vT (restCollapsePoint vT) := by
  constructor
  · rintro ⟨_, vThresh, vPeak, hvTh0, hvThPeak, hTh, hPeak, _, _⟩
    have h1 : (vThresh - restCollapsePoint vT) ^ 2 =
        firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1) := by
      rw [cellRhs_zero_vu, mul_eq_zero] at hTh
      rcases hTh with h | h
      · exact absurd (neg_eq_zero.mp h) hvTh0.ne'
      · exact sub_eq_zero.mp h
    have h2 : (vPeak - restCollapsePoint vT) ^ 2 =
        firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1) := by
      rw [cellRhs_zero_vu, mul_eq_zero] at hPeak
      rcases hPeak with h | h
      · exact absurd (neg_eq_zero.mp h) (hvTh0.trans hvThPeak).ne'
      · exact sub_eq_zero.mp h
    have hsq : 0 < (vThresh - restCollapsePoint vT) ^ 2 := by
      by_contra hle
      have h0 : (vThresh - restCollapsePoint vT) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (sq_nonneg _)
      have hThEq : vThresh = restCollapsePoint vT := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hPeakEq : vPeak = restCollapsePoint vT :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (h2.trans (h1.symm.trans h0)))
      linarith
    linarith
  · intro hlt
    set Δ : ℝ := firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1)
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    set r : ℝ := Real.sqrt Δ
    have hr : 0 < r := Real.sqrt_pos.mpr hΔ
    have hr_sq : r ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have hr_bound : r < (1 - vT) / 2 := by
      have hgk : 0 < g * (k + 1) := mul_pos hg (by linarith)
      have hΔ_lt : Δ < ((1 - vT) / 2) ^ 2 := by
        dsimp [Δ]
        rw [restCollapsePoint_deriv_eq]
        linarith
      have hpos : 0 < (1 - vT) / 2 := by linarith
      nlinarith [hr_sq]
    refine ⟨⟨by simp, ?_⟩, restCollapsePoint vT - r, restCollapsePoint vT + r, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
    · rw [firingCurrentDeriv_zero]
      have hgk : 0 < g * (k + 1) := mul_pos hg (by linarith)
      linarith
    · rw [restCollapsePoint_def]
      linarith
    · linarith
    · rw [cellRhs_zero_vu]
      have h0 : (restCollapsePoint vT - r - restCollapsePoint vT) ^ 2 - Δ = 0 := by
        linear_combination hr_sq
      rw [h0, mul_zero]
    · rw [cellRhs_zero_vu]
      have h0 : (restCollapsePoint vT + r - restCollapsePoint vT) ^ 2 - Δ = 0 := by
        linear_combination hr_sq
      rw [h0, mul_zero]
    · have hTh0 : restCollapsePoint vT - r ≠ 0 := by
        rw [restCollapsePoint_def]
        linarith
      have hThRoot : cellRhs vT g k 0 (restCollapsePoint vT - r) = 0 := by
        rw [cellRhs_zero_vu]
        have h0 : (restCollapsePoint vT - r - restCollapsePoint vT) ^ 2 - Δ = 0 := by
          linear_combination hr_sq
        rw [h0, mul_zero]
      have hd := cellRhs_deriv_at_nonzero_zero_vu hTh0 hThRoot
      have hThPos : 0 < restCollapsePoint vT - r := by
        rw [restCollapsePoint_def]
        linarith
      have hpos : 0 < -2 * (restCollapsePoint vT - r) * (restCollapsePoint vT - r -
          restCollapsePoint vT) := by
        have hsub : restCollapsePoint vT - r - restCollapsePoint vT = -r := by ring
        rw [hsub]
        nlinarith
      linarith
    · have hPeak0 : restCollapsePoint vT + r ≠ 0 := by
        rw [restCollapsePoint_def]
        linarith
      have hPeakRoot : cellRhs vT g k 0 (restCollapsePoint vT + r) = 0 := by
        rw [cellRhs_zero_vu]
        have h0 : (restCollapsePoint vT + r - restCollapsePoint vT) ^ 2 - Δ = 0 := by
          linear_combination hr_sq
        rw [h0, mul_zero]
      have hd := cellRhs_deriv_at_nonzero_zero_vu hPeak0 hPeakRoot
      have hPeakPos : 0 < restCollapsePoint vT + r := by
        rw [restCollapsePoint_def]
        linarith
      have hneg : -2 * (restCollapsePoint vT + r) * (restCollapsePoint vT + r -
          restCollapsePoint vT) < 0 := by
        have hsub : restCollapsePoint vT + r - restCollapsePoint vT = r := by ring
        rw [hsub]
        nlinarith
      linarith

/-- For $0 < v_T < 1 / 2$, $g > 0$, and $k \ge 0$, the cell is excitable at rest if and only
if $g(k + 1) < F'(v_E)$. -/
theorem isExcitableAtRest_iff {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) :
    IsExcitableAtRest vT g k ↔ g * (k + 1) < firingCurrentDeriv vT (restCollapsePoint vT) :=
  isExcitableAtRest_iff_of_lt_one hvT0 (by linarith) hg hk

/-- For $0 < v_T < 1 / 2$, $g > 0$, and $k \ge 0$, the cell is excitable at rest if and only
if $k < k_{\mathrm{exc}}(g)$. -/
theorem isExcitableAtRest_iff_lt_kExc {vT g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) :
    IsExcitableAtRest vT g k ↔ k < kExc vT g := by
  rw [isExcitableAtRest_iff hvT0 hvT2 hg hk, kExc_def, lt_sub_iff_add_lt, lt_div_iff₀ hg,
    mul_comm]

/-- At the excitability boundary $g(k + 1) = F'(v_E)$, the threshold and peak equilibria collide
at $v_E$, leaving precisely the equilibria $0$ and $v_E$. -/
theorem cellRhs_zero_eq_zero_iff_of_eq_restCollapseDeriv {vT g k : ℝ}
    (heq : g * (k + 1) = firingCurrentDeriv vT (restCollapsePoint vT)) (v : ℝ) :
    cellRhs vT g k 0 v = 0 ↔ v = 0 ∨ v = restCollapsePoint vT := by
  rw [cellRhs_zero_vu, heq, sub_self, sub_zero, mul_eq_zero, neg_eq_zero, sq_eq_zero_iff,
    sub_eq_zero]

/-- Above the excitability boundary $F'(v_E) < g(k + 1)$, the resting state $v = 0$ is the
unique equilibrium when all neighbors are at rest. -/
theorem cellRhs_zero_eq_zero_iff_of_restCollapseDeriv_lt {vT g k : ℝ}
    (hlt : firingCurrentDeriv vT (restCollapsePoint vT) < g * (k + 1)) (v : ℝ) :
    cellRhs vT g k 0 v = 0 ↔ v = 0 := by
  rw [cellRhs_zero_vu, mul_eq_zero, neg_eq_zero]
  have hpos : 0 < (v - restCollapsePoint vT) ^ 2 -
      (firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1)) := by
    nlinarith [sq_nonneg (v - restCollapsePoint vT)]
  exact or_iff_left hpos.ne'

/-- Above the excitability boundary $F'(v_E) < g(k + 1)$, the vector field at $v_u = 0$ is
strictly negative for every $v > 0$. -/
theorem cellRhs_zero_neg_of_pos_of_restCollapseDeriv_lt {vT g k v : ℝ}
    (hlt : firingCurrentDeriv vT (restCollapsePoint vT) < g * (k + 1)) (hv : 0 < v) :
    cellRhs vT g k 0 v < 0 := by
  rw [cellRhs_zero_vu]
  have hpos : 0 < (v - restCollapsePoint vT) ^ 2 -
      (firingCurrentDeriv vT (restCollapsePoint vT) - g * (k + 1)) := by
    nlinarith [sq_nonneg (v - restCollapsePoint vT)]
  nlinarith

/-! ### 4. Single-Cell ODE Solution and Asymptotic Voltage `vInfty` -/

/-- Global forward existence, compact trapping in $[0, \max(1, v_u)]$, and forward uniqueness on
$[0, \infty)$ for the single-cell ODE $v' = F(v) - G(v)$. -/
theorem existsUnique_singleCellSolution {vT g k vu v₀ : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv₀ : v₀ ∈ Set.Icc 0 (max 1 vu)) :
    ∃ γ : ℝ → ℝ,
      γ 0 = v₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ Set.Icc 0 (max 1 vu) ∧ HasDerivAt γ (cellRhs vT g k vu (γ t)) t) ∧
      ∀ δ : ℝ → ℝ, δ 0 = v₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (cellRhs vT g k vu (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  let K : Set ℝ := Set.Icc 0 (max 1 vu)
  have htrap : ∀ (T : ℝ) (γ : ℝ → ℝ), 0 < T → γ 0 = v₀ →
      (∀ t ∈ Set.Ico 0 T, γ t ∈ Set.univ ∧
        HasDerivWithinAt γ (cellRhs vT g k vu (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hγ_cont : ContinuousOn γ (Set.Ico 0 T) := fun s hs ↦
      (hγ s hs).2.continuousWithinAt.mono Set.Ico_subset_Ici_self
    have hγ_right : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt γ (cellRhs vT g k vu (γ s)) (Set.Ici s) s := fun s hs ↦
      (hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1)
    have hupper : γ t ≤ max 1 vu :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt hγ_cont hγ_right (hγ0 ▸ hv₀.2)
        (fun s _ hs_gt ↦ cellRhs_nonpos_of_max_le hvT0 hvT1 hg hk hs_gt.le) t ht
    have hlower_neg : -γ t ≤ 0 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt hγ_cont.neg
        (fun s hs ↦ (hγ_right s hs).neg) (by simp [hγ0, hv₀.1])
        (fun s _ hs_gt ↦ by
          have hs_neg : γ s < 0 := neg_pos.mp hs_gt
          exact neg_nonpos.mpr (cellRhs_nonneg_of_nonpos hvT0 hg hk hvu hs_neg.le))
        t ht
    exact ⟨by linarith, hupper⟩
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_cellRhs vT g k vu).contDiffOn (Set.mem_univ v₀) isCompact_Icc
      (Set.subset_univ _) htrap
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2.1, (hγ t ht).2.2⟩, fun δ hδ0 hδ ↦ ?_⟩
  exact huniq δ hδ0 (fun t ht ↦ ⟨Set.mem_univ _, hδ t ht⟩)

/-- Canonical global forward solution $t \mapsto v(t)$ of the single-cell ODE with initial
condition $v(0) = v_0$, totalized by the constant function $v_0$ outside the admissible
parameter domain. -/
noncomputable def singleCellSolution (vT g k vu v₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < vT ∧ vT < 1 ∧ 0 < g ∧ 0 ≤ k ∧ 0 ≤ vu ∧ v₀ ∈ Set.Icc 0 (max 1 vu) then
    Classical.choose
      (existsUnique_singleCellSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else fun _ ↦ v₀

/-- Unfolding lemma for `singleCellSolution` under admissible parameters. -/
theorem singleCellSolution_def {vT g k vu v₀ : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv₀ : v₀ ∈ Set.Icc 0 (max 1 vu)) :
    singleCellSolution vT g k vu v₀ =
      Classical.choose
        (existsUnique_singleCellSolution hvT0 hvT1 hg hk hvu hv₀) := by
  have h : 0 < vT ∧ vT < 1 ∧ 0 < g ∧ 0 ≤ k ∧ 0 ≤ vu ∧ v₀ ∈ Set.Icc 0 (max 1 vu) :=
    ⟨hvT0, hvT1, hg, hk, hvu, hv₀⟩
  dsimp only [singleCellSolution]
  split_ifs
  rfl

/-- The canonical single-cell ODE solution satisfies $v(0) = v_0$. -/
@[simp]
theorem singleCellSolution_zero (vT g k vu v₀ : ℝ) :
    singleCellSolution vT g k vu v₀ 0 = v₀ := by
  dsimp only [singleCellSolution]
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_singleCellSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).1
  · rfl

/-- For admissible parameters and $v_0 \in [0, \max(1, v_u)]$, `singleCellSolution` stays in
$[0, \max(1, v_u)]$ for all $t \ge 0$. -/
theorem singleCellSolution_mem_Icc {vT g k vu v₀ : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv₀ : v₀ ∈ Set.Icc 0 (max 1 vu)) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    singleCellSolution vT g k vu v₀ t ∈ Set.Icc 0 (max 1 vu) := by
  dsimp only [singleCellSolution]
  split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_singleCellSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).2.1
      t ht).1
  · exact absurd ⟨hvT0, hvT1, hg, hk, hvu, hv₀⟩ h

/-- For admissible parameters and $v_0 \in [0, \max(1, v_u)]$, `singleCellSolution` solves the
ODE $v' = F(v) - G(v)$ at every $t \ge 0$. -/
theorem hasDerivAt_singleCellSolution {vT g k vu v₀ : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv₀ : v₀ ∈ Set.Icc 0 (max 1 vu)) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (singleCellSolution vT g k vu v₀)
      (cellRhs vT g k vu (singleCellSolution vT g k vu v₀ t)) t := by
  dsimp only [singleCellSolution]
  split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_singleCellSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).2.1
      t ht).2
  · exact absurd ⟨hvT0, hvT1, hg, hk, hvu, hv₀⟩ h

/-- Forward uniqueness on $[0, \infty)$: any solution of $v' = F(v) - G(v)$ on $[0, \infty)$
starting at $v_0 \in [0, \max(1, v_u)]$ coincides with `singleCellSolution`. -/
theorem eqOn_singleCellSolution {vT g k vu v₀ : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv₀ : v₀ ∈ Set.Icc 0 (max 1 vu)) {δ : ℝ → ℝ} (hδ0 : δ 0 = v₀)
    (hδ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (cellRhs vT g k vu (δ t)) (Set.Ici 0) t) :
    Set.EqOn δ (singleCellSolution vT g k vu v₀) (Set.Ici 0) := by
  dsimp only [singleCellSolution]
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_singleCellSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).2.2
      δ hδ0 hδ
  · exact absurd ⟨hvT0, hvT1, hg, hk, hvu, hv₀⟩ h

/-- The smallest nonnegative equilibrium $v_\infty = \inf \{v \ge 0 \mid F(v) - G(v) = 0\}$ of
the single-cell ODE. -/
noncomputable def vInfty (vT g k vu : ℝ) : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0}

/-- Unfolding lemma for `vInfty`. -/
theorem vInfty_def (vT g k vu : ℝ) :
    vInfty vT g k vu = sInf {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0} := rfl

private theorem equilibriumSet_bddBelow (vT g k vu : ℝ) :
    BddBelow {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0} :=
  ⟨0, fun _ hv ↦ hv.1⟩

private theorem equilibriumSet_isClosed (vT g k vu : ℝ) :
    IsClosed {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0} :=
  isClosed_Ici.inter (isClosed_singleton.preimage (continuous_cellRhs vT g k vu))

private theorem exists_equilibrium_in_Icc {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    ∃ w ∈ Set.Icc 0 (max 1 vu), cellRhs vT g k vu w = 0 := by
  have h0_le_max : (0 : ℝ) ≤ max 1 vu := le_trans zero_le_one (le_max_left 1 vu)
  have hcont : ContinuousOn (cellRhs vT g k vu) (Set.Icc 0 (max 1 vu)) :=
    (continuous_cellRhs vT g k vu).continuousOn
  have h0_nn : 0 ≤ cellRhs vT g k vu 0 := by
    rw [cellRhs_zero]
    exact mul_nonneg hg.le hvu
  have hmax_np : cellRhs vT g k vu (max 1 vu) ≤ 0 := cellRhs_max_nonpos hvT0 hvT1 hg hk
  exact intermediate_value_Icc' h0_le_max hcont ⟨hmax_np, h0_nn⟩

/-- For admissible parameters, `vInfty` belongs to $[0, \max(1, v_u)]$. -/
theorem vInfty_mem_Icc {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    vInfty vT g k vu ∈ Set.Icc 0 (max 1 vu) := by
  obtain ⟨w, hw_mem, hw_eq⟩ := exists_equilibrium_in_Icc hvT0 hvT1 hg hk hvu
  have hne : {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0}.Nonempty := ⟨w, hw_mem.1, hw_eq⟩
  have hmem := (equilibriumSet_isClosed vT g k vu).csInf_mem hne (equilibriumSet_bddBelow vT g k vu)
  have hle_w : vInfty vT g k vu ≤ w :=
    csInf_le (equilibriumSet_bddBelow vT g k vu) ⟨hw_mem.1, hw_eq⟩
  exact ⟨hmem.1, hle_w.trans hw_mem.2⟩

/-- When $v_u \le 1$, `vInfty` belongs to $[0, 1]$. -/
theorem vInfty_mem_Icc_one {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) (hvu1 : vu ≤ 1) :
    vInfty vT g k vu ∈ Set.Icc 0 1 := by
  simpa [max_eq_left hvu1] using vInfty_mem_Icc hvT0 hvT1 hg hk hvu

/-- The asymptotic voltage `vInfty` is an equilibrium of `cellRhs`. -/
theorem cellRhs_vInfty {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    cellRhs vT g k vu (vInfty vT g k vu) = 0 := by
  obtain ⟨w, hw_mem, hw_eq⟩ := exists_equilibrium_in_Icc hvT0 hvT1 hg hk hvu
  have hne : {v : ℝ | 0 ≤ v ∧ cellRhs vT g k vu v = 0}.Nonempty := ⟨w, hw_mem.1, hw_eq⟩
  exact ((equilibriumSet_isClosed vT g k vu).csInf_mem hne
    (equilibriumSet_bddBelow vT g k vu)).2

/-- Every voltage strictly below `vInfty` is not an equilibrium of `cellRhs`. -/
theorem cellRhs_ne_zero_of_lt_vInfty {vT g k vu v : ℝ}
    (hvT0 : 0 < vT) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu)
    (hv : v < vInfty vT g k vu) :
    cellRhs vT g k vu v ≠ 0 := by
  by_cases hv0 : v < 0
  · exact (cellRhs_pos_of_neg hvT0 hg hk hvu hv0).ne'
  · intro hzero
    have hle : vInfty vT g k vu ≤ v :=
      csInf_le (equilibriumSet_bddBelow vT g k vu) ⟨not_lt.mp hv0, hzero⟩
    linarith

/-- When $v_u > 0$, `vInfty` is strictly positive. -/
theorem vInfty_pos_of_vu_pos {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu) :
    0 < vInfty vT g k vu := by
  have hmem := vInfty_mem_Icc hvT0 hvT1 hg hk hvu.le
  refine lt_of_le_of_ne hmem.1 ?_
  intro h0
  have heq := cellRhs_vInfty hvT0 hvT1 hg hk hvu.le
  rw [← h0, cellRhs_zero] at heq
  linarith [mul_pos hg hvu]

/-- When $v_u > 0$, the vector field is strictly positive on $[0, v_\infty)$. -/
theorem cellRhs_pos_of_Ico_vInfty {vT g k vu v : ℝ}
    (hvT0 : 0 < vT) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu)
    (hv : v ∈ Set.Ico 0 (vInfty vT g k vu)) :
    0 < cellRhs vT g k vu v := by
  by_contra hle
  have hnp : cellRhs vT g k vu v ≤ 0 := not_lt.mp hle
  have h0_pos : 0 < cellRhs vT g k vu 0 := by
    rw [cellRhs_zero]
    exact mul_pos hg hvu
  have hcont : ContinuousOn (cellRhs vT g k vu) (Set.Icc 0 v) :=
    (continuous_cellRhs vT g k vu).continuousOn
  obtain ⟨w, hw_mem, hw_zero⟩ := intermediate_value_Icc' hv.1 hcont ⟨hnp, h0_pos.le⟩
  exact cellRhs_ne_zero_of_lt_vInfty hvT0 hg hk hvu.le
    (lt_of_le_of_lt hw_mem.2 hv.2) hw_zero

/-- When the upstream voltage vanishes ($v_u = 0$), the smallest nonnegative equilibrium is
$v_\infty = 0$. -/
@[simp]
theorem vInfty_vu_zero (vT g k : ℝ) : vInfty vT g k 0 = 0 := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (equilibriumSet_bddBelow vT g k 0) ⟨le_rfl, by simp⟩
  · exact le_csInf ⟨0, le_rfl, by simp⟩ fun _ h ↦ h.1

/-- `vInfty` is the smallest equilibrium of `cellRhs` over all of $\mathbb{R}$. -/
theorem isSmallestEquilibrium_vInfty {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    cellRhs vT g k vu (vInfty vT g k vu) = 0 ∧
      ∀ w : ℝ, cellRhs vT g k vu w = 0 → vInfty vT g k vu ≤ w := by
  refine ⟨cellRhs_vInfty hvT0 hvT1 hg hk hvu, fun w hw ↦ ?_⟩
  by_contra hnot
  exact cellRhs_ne_zero_of_lt_vInfty hvT0 hg hk hvu (not_le.mp hnot) hw

private theorem cellRhs_lipschitz_on_Icc {vT g k vu M x y : ℝ}
    (hvT0 : 0 < vT) (hg : 0 < g) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M) :
    |cellRhs vT g k vu x - cellRhs vT g k vu y| ≤
      (3 * M ^ 2 + 2 * (1 + vT) * M + (vT + g * (k + 1))) * |x - y| := by
  have hfactor : cellRhs vT g k vu x - cellRhs vT g k vu y =
      (x - y) * (-(x ^ 2 + x * y + y ^ 2) + (1 + vT) * (x + y) - (vT + g * (k + 1))) := by
    simp only [cellRhs_def, firingCurrent_def, gapCurrent_def]
    ring
  rw [hfactor, abs_mul]
  have h1 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
    have : 0 ≤ x * y := mul_nonneg hx.1 hy.1
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h2 : x ^ 2 + x * y + y ^ 2 ≤ 3 * M ^ 2 := by
    have hxx : x ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
    have hyy : y ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
    have hxy : x * y ≤ M ^ 2 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  have h3 : 0 ≤ (1 + vT) * (x + y) := mul_nonneg (by linarith) (add_nonneg hx.1 hy.1)
  have h4 : (1 + vT) * (x + y) ≤ 2 * (1 + vT) * M := by nlinarith [hx.2, hy.2]
  have h5 : 0 ≤ vT + g * (k + 1) := by
    have : 0 ≤ g * (k + 1) := mul_nonneg hg.le (by linarith)
    linarith
  have hbound : |-(x ^ 2 + x * y + y ^ 2) + (1 + vT) * (x + y) - (vT + g * (k + 1))| ≤
      3 * M ^ 2 + 2 * (1 + vT) * M + (vT + g * (k + 1)) := by
    rw [abs_le]
    constructor <;> linarith
  calc |x - y| * |-(x ^ 2 + x * y + y ^ 2) + (1 + vT) * (x + y) - (vT + g * (k + 1))|
      ≤ |x - y| * (3 * M ^ 2 + 2 * (1 + vT) * M + (vT + g * (k + 1))) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = (3 * M ^ 2 + 2 * (1 + vT) * M + (vT + g * (k + 1))) * |x - y| := mul_comm _ _

private theorem singleCellSolution_zero_lt_vInfty {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu) :
    ∀ t ∈ Set.Ici (0 : ℝ), singleCellSolution vT g k vu 0 t < vInfty vT g k vu := by
  let γ := singleCellSolution vT g k vu 0
  let vstar := vInfty vT g k vu
  let M : ℝ := max 1 vu
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 vu)
  have hv₀ : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, hM⟩
  have hvstar_mem : vstar ∈ Set.Icc 0 M := vInfty_mem_Icc hvT0 hvT1 hg hk hvu.le
  have hvstar_pos : 0 < vstar := vInfty_pos_of_vu_pos hvT0 hvT1 hg hk hvu
  have hvstar_eq : cellRhs vT g k vu vstar = 0 := cellRhs_vInfty hvT0 hvT1 hg hk hvu.le
  intro t ht
  by_contra hnot
  have hge : vstar ≤ γ t := not_lt.mp hnot
  have hcont_γ : ContinuousOn γ (Set.Icc 0 t) := fun s hs ↦
    (hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu.le hv₀ hs.1).continuousAt.continuousWithinAt
  have h0_le_vstar : γ 0 ≤ vstar := by simp [γ, hvstar_pos.le]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht hcont_γ ⟨h0_le_vstar, hge⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
    have : (0 : ℝ) = vstar := by simpa [γ, ← h] using ht₀_eq
    linarith
  let L : ℝ := 3 * M ^ 2 + 2 * (1 + vT) * M + (vT + g * (k + 1))
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * (γ (t₀ - s) - vstar) ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t₀) := by
    have hsub_maps : Set.MapsTo (fun s ↦ t₀ - s) (Set.Icc 0 t₀) (Set.Ici 0) :=
      fun s hs ↦ sub_nonneg.mpr hs.2
    have hγ_sub : ContinuousOn (fun s ↦ γ (t₀ - s)) (Set.Icc 0 t₀) :=
      ContinuousOn.comp (fun s hs ↦ (hasDerivAt_singleCellSolution
        hvT0 hvT1 hg hk hvu.le hv₀ hs).continuousAt.continuousWithinAt)
        (continuous_const.sub continuous_id).continuousOn hsub_maps
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-2 * L * s)) (Set.Icc 0 t₀) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hexp_cont.mul ((hγ_sub.sub continuousOn_const).pow 2)
  have hφ_deriv : ∀ s ∈ interior (Set.Icc 0 t₀),
      HasDerivWithinAt φ
        (Real.exp (-2 * L * s) * (-2 * L * (γ (t₀ - s) - vstar) ^ 2 -
          2 * (γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s))))
        (interior (Set.Icc 0 t₀)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_pos : 0 ≤ t₀ - s := by linarith [hs.2]
    have hγ_d : HasDerivAt γ (cellRhs vT g k vu (γ (t₀ - s))) (t₀ - s) :=
      hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu.le hv₀ hs_pos
    have hlin : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) s :=
      (hasDerivAt_id s).const_sub t₀
    have hcomp : HasDerivAt (fun r ↦ γ (t₀ - r) - vstar)
        (cellRhs vT g k vu (γ (t₀ - s)) * (-1)) s :=
      (hγ_d.comp s hlin).sub_const vstar
    have hsq : HasDerivAt (fun r ↦ (γ (t₀ - r) - vstar) ^ 2)
        (2 * (γ (t₀ - s) - vstar) * (cellRhs vT g k vu (γ (t₀ - s)) * (-1))) s := by
      have hp := hcomp.pow 2
      convert hp using 1
      ring
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * L * r))
        (Real.exp (-2 * L * s) * (-2 * L)) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ -2 * L * r) (-2 * L * 1) s :=
        (hasDerivAt_id s).const_mul (-2 * L)
      convert harg.exp using 1
      ring
    have hprod := hexp.mul hsq
    refine hprod.hasDerivWithinAt.congr_deriv ?_
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc 0 t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀) hφ_cont hφ_deriv fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hs_pos : 0 ≤ t₀ - s := by linarith [hs.2]
    have hγ_mem : γ (t₀ - s) ∈ Set.Icc 0 M :=
      singleCellSolution_mem_Icc hvT0 hvT1 hg hk hvu.le hv₀ hs_pos
    have hlip := cellRhs_lipschitz_on_Icc (vu := vu) hvT0 hg hk hM hγ_mem hvstar_mem
    rw [hvstar_eq, sub_zero] at hlip
    have hprod_le : |γ (t₀ - s) - vstar| * |cellRhs vT g k vu (γ (t₀ - s))| ≤
        L * (γ (t₀ - s) - vstar) ^ 2 := by
      calc |γ (t₀ - s) - vstar| * |cellRhs vT g k vu (γ (t₀ - s))|
          ≤ |γ (t₀ - s) - vstar| * (L * |γ (t₀ - s) - vstar|) :=
            mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ = L * (γ (t₀ - s) - vstar) ^ 2 := by
            rw [← mul_assoc, mul_comm _ L, mul_assoc, ← sq, sq_abs]
    have hneg_abs : -(γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s)) ≤
        L * (γ (t₀ - s) - vstar) ^ 2 := by
      have h1 : -(γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s)) ≤
          |-(γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s))| := le_abs_self _
      have h2 : |-(γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s))| =
          |γ (t₀ - s) - vstar| * |cellRhs vT g k vu (γ (t₀ - s))| := by
        rw [abs_mul, abs_neg]
      linarith
    have hbr : -2 * L * (γ (t₀ - s) - vstar) ^ 2 -
        2 * (γ (t₀ - s) - vstar) * cellRhs vT g k vu (γ (t₀ - s)) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbr
  have hle0 : φ t₀ ≤ φ 0 := hφ_anti ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
  have hφ0_eq : φ 0 = 0 := by simp [φ, ht₀_eq]
  have hφt_pos : 0 < φ t₀ := by
    dsimp [φ, γ]
    rw [sub_self, singleCellSolution_zero, zero_sub]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hvstar_pos.ne'))
  linarith

/-- Starting from $v(0) = 0$, the single-cell ODE solution converges monotonically to $v_\infty$
as $t \to \infty$. -/
theorem tendsto_singleCellSolution_vInfty {vT g k vu : ℝ}
    (hvT0 : 0 < vT) (hvT1 : vT < 1) (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 ≤ vu) :
    Tendsto (singleCellSolution vT g k vu 0) atTop (nhds (vInfty vT g k vu)) := by
  have hv₀ : (0 : ℝ) ∈ Set.Icc 0 (max 1 vu) :=
    ⟨le_rfl, le_trans zero_le_one (le_max_left 1 vu)⟩
  rcases eq_or_lt_of_le hvu with rfl | hvu_pos
  · have hconst : Set.EqOn (fun _ : ℝ ↦ (0 : ℝ)) (singleCellSolution vT g k 0 0) (Set.Ici 0) :=
      eqOn_singleCellSolution hvT0 hvT1 hg hk le_rfl hv₀ rfl fun t _ ↦ by
        simpa [cellRhs_zero] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    rw [vInfty_vu_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hconst ht
  · let γ := singleCellSolution vT g k vu 0
    let vstar := vInfty vT g k vu
    have hγ_lt : ∀ t ∈ Set.Ici (0 : ℝ), γ t < vstar :=
      singleCellSolution_zero_lt_vInfty hvT0 hvT1 hg hk hvu_pos
    have hγ_mem : ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ Set.Ico 0 vstar := fun t ht ↦
      ⟨(singleCellSolution_mem_Icc hvT0 hvT1 hg hk hvu hv₀ ht).1, hγ_lt t ht⟩
    have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦
      (hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu hv₀ ht).continuousAt.continuousWithinAt
    have hγ_smono : StrictMonoOn γ (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hγ_cont fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu hv₀ ht.le).deriv]
      exact cellRhs_pos_of_Ico_vInfty hvT0 hg hk hvu_pos (hγ_mem t ht.le)
    have hγ_mono : MonotoneOn γ (Set.Ici 0) := hγ_smono.monotoneOn
    let S : Set ℝ := γ '' Set.Ici 0
    have hS_ne : S.Nonempty := ⟨γ 0, 0, le_rfl, rfl⟩
    have hS_bdd : BddAbove S := ⟨vstar, by rintro y ⟨t, ht, rfl⟩; exact (hγ_lt t ht).le⟩
    let L : ℝ := sSup S
    have hL_le : L ≤ vstar := csSup_le hS_ne fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hγ_lt t ht).le
    have hL_tendsto : Tendsto γ atTop (nhds L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt : L - ε < L := sub_lt_self L hε
      obtain ⟨y, hy_mem, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      rcases hy_mem with ⟨t₀, ht₀, rfl⟩
      refine ⟨t₀, fun t ht ↦ ?_⟩
      have ht_nn : t ∈ Set.Ici (0 : ℝ) := le_trans ht₀ ht
      have hle_L : γ t ≤ L := le_csSup hS_bdd ⟨t, ht_nn, rfl⟩
      have hgt_L : L - ε < γ t := lt_of_lt_of_le hy_gt (hγ_mono ht₀ ht_nn ht)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hL_eq : L = vstar := by
      refine le_antisymm hL_le ?_
      by_contra hlt_L
      have hL_lt : L < vstar := not_le.mp hlt_L
      have h0_le_L : 0 ≤ L := by
        have h0_mem : γ 0 ∈ S := ⟨0, le_rfl, rfl⟩
        have hle := le_csSup hS_bdd h0_mem
        simpa [γ] using hle
      have hIcc_ne : (Set.Icc 0 L).Nonempty := ⟨0, le_rfl, h0_le_L⟩
      obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
        (continuous_cellRhs vT g k vu).continuousOn
      let c : ℝ := cellRhs vT g k vu m
      have hc_pos : 0 < c :=
        cellRhs_pos_of_Ico_vInfty hvT0 hg hk hvu_pos ⟨hm_mem.1, hm_mem.2.trans_lt hL_lt⟩
      have hle_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), c ≤ deriv γ t := by
        intro t ht
        rw [interior_Ici] at ht
        rw [(hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu hv₀ ht.le).deriv]
        exact hm_min ⟨(hγ_mem t ht.le).1, le_csSup hS_bdd ⟨t, ht.le, rfl⟩⟩
      have hdiff_Ioi : DifferentiableOn ℝ γ (interior (Set.Ici (0 : ℝ))) := by
        intro t ht
        rw [interior_Ici] at ht
        exact (hasDerivAt_singleCellSolution hvT0 hvT1 hg hk hvu hv₀
          ht.le).differentiableAt.differentiableWithinAt
      have hvstar_nn : 0 ≤ vstar := (vInfty_pos_of_vu_pos hvT0 hvT1 hg hk hvu_pos).le
      let T : ℝ := vstar / c + 1
      have hT_pos : 0 ≤ T := add_nonneg (div_nonneg hvstar_nn hc_pos.le) zero_le_one
      have hgrow := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hγ_cont hdiff_Ioi
        hle_deriv 0 le_rfl T hT_pos hT_pos
      simp only [sub_zero, γ, singleCellSolution_zero] at hgrow
      have hT_lt : γ T < vstar := hγ_lt T hT_pos
      have hcT : vstar < c * T := by
        dsimp [T]
        rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
        linarith
      linarith
    change Tendsto γ atTop (nhds vstar)
    exact hL_eq ▸ hL_tendsto

end Papers.arxiv_2205_12185
