module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Optimization of Outage Probability of Energy Efficiency

This module formalizes Section IV ("Optimization of OP") of Aaqib Bulla and Shahid M. Shah,
*Outage Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System*,
arXiv:2205.08242v1, under standard Lean axioms.

The energy-efficiency outage probability minimization problem with respect to transmit power
$\omega = p \in (0, P_{\max}]$ is decomposed into a composite objective $f(\omega) = g(h(\omega))$,
where $h(\omega) = \sqrt{(2^{k(\omega + c)} - 1) / \omega}$ and
$g(\omega) = \gamma(\varphi, \omega / \lambda) / \Gamma(\varphi)$. Here $k > 0$ represents the
scaled energy-efficiency threshold, $c \ge 0$ represents the total static circuit and IRS hardware
power $P_c + P_{\mathrm{IRS}}$, $\varphi > 0$ is the Gamma shape parameter, and $r = \lambda > 0$
is the Gamma scale parameter.

## Main declarations

* `Papers.arxiv_2205_08242.innerFunctionH`: the inner threshold-root function
  $h(\omega) = \sqrt{(2^{k(\omega + c)} - 1) / \omega}$.
* `Papers.arxiv_2205_08242.outerFunctionG`: the outer Gamma cumulative distribution function
  $g(\omega) = \gamma(\varphi, \omega / r) / \Gamma(\varphi)$.
* `Papers.arxiv_2205_08242.objectiveFunctionF`: the composite outage objective
  $f(\omega) = g(h(\omega))$.
* `Papers.arxiv_2205_08242.logInnerFunctionH`,
  `Papers.arxiv_2205_08242.strictConvexOn_logInnerFunctionH`, and
  `Papers.arxiv_2205_08242.strictConvexOn_innerFunctionH`: strict convexity of
  $z(\omega) = \log(h(\omega))$ and $h(\omega)$ on $(0, \infty)$.
* `Papers.arxiv_2205_08242.outerFunctionG_combo_le_max` and
  `Papers.arxiv_2205_08242.quasiconvexOn_outerFunctionG`: monotonicity and quasi-convexity of
  $g(\omega)$ on $(0, \infty)$.
* `Papers.arxiv_2205_08242.IsStrictPseudoconvexOn`,
  `Papers.arxiv_2205_08242.isStrictPseudoconvexOn_comp_of_strictConvexOn`, and
  `Papers.arxiv_2205_08242.isStrictPseudoconvexOn_objectiveFunctionF`: strict pseudo-convexity
  of compositions with strictly convex inner functions and of $f(\omega) = g(h(\omega))$ on
  $(0, \infty)$, together with twice differentiability
  (`differentiableOn_deriv_objectiveFunctionF`).
* `Papers.arxiv_2205_08242.optimalPowerStar`,
  `Papers.arxiv_2205_08242.kkt_objectiveFunctionF_iff`,
  `Papers.arxiv_2205_08242.existsUnique_isMinOn_objectiveFunctionF_Ioi`,
  `Papers.arxiv_2205_08242.existsUnique_isMinOn_objectiveFunctionF_Ioc`, and
  `Papers.arxiv_2205_08242.existsUnique_isMinOn_objectiveFunctionF_Ioo`: the unique positive
  critical point $\omega^* \in (0, (k \log 2)^{-1})$, KKT optimality characterization, and global
  minimum of $f(\omega)$ on $(0, \infty)$, $(0, P_{\max}]$, and $(0, P_{\max})$ when
  $\omega^* < P_{\max}$, plus the $c = 0$ sharpness results
  (`strictMonoOn_objectiveFunctionF_zero_static`,
  `not_exists_isMinOn_objectiveFunctionF_Ioc_zero_static`).

## Source correspondence

* Section IV, Equations (25)–(26) (lines 346–356): `innerFunctionH`, `outerFunctionG`,
  `objectiveFunctionF`, `objectiveFunctionF_eq_comp`, `objectiveFunctionF_eq_div_Gamma`.
* Section IV, Lemma 1 (lines 357–369): `logInnerFunctionH`, `logInnerFunctionH_eq`,
  `hasDerivAt_logInnerFunctionH`, `iteratedDeriv_two_logInnerFunctionH`,
  `strictConvexOn_logInnerFunctionH`, `strictConvexOn_innerFunctionH`.
* Section IV, Lemma 2 and Equation (27) (lines 370–379): `monotone_outerFunctionG`,
  `strictMonoOn_outerFunctionG`, `outerFunctionG_combo_le_max`, `quasiconvexOn_outerFunctionG`.
* Section IV, Theorem 3 (lines 380–387): `IsStrictPseudoconvexOn`,
  `isStrictPseudoconvexOn_comp_of_strictConvexOn`, `isStrictPseudoconvexOn_objectiveFunctionF`,
  `differentiableOn_deriv_objectiveFunctionF`, `existsUnique_criticalPoint`, `optimalPowerStar`,
  `kkt_objectiveFunctionF_iff`, `existsUnique_isMinOn_objectiveFunctionF_Ioi`,
  `existsUnique_isMinOn_objectiveFunctionF_Ioc`, `existsUnique_isMinOn_objectiveFunctionF_Ioo`,
  `strictMonoOn_objectiveFunctionF_zero_static`,
  `not_exists_isMinOn_objectiveFunctionF_Ioc_zero_static`.

## Formalization notes

* In the proof of Lemma 1 (line 364), the intermediate displayed formula writes
  $\frac{1}{2}[k(\omega + c)\log 2 - \frac{1}{2}\log \omega]$ and
  $z''(\omega) = \frac{1}{2\omega^2}$.
  The exact identity is $z(\omega) = \frac{1}{2}[\log(2^{k(\omega+c)} - 1) - \log \omega]$
  (`logInnerFunctionH_eq`, contrasted with `paperApproxLogH` in
  `logInnerFunctionH_ne_paperApproxLogH`), with second derivative
  $$z''(\omega) = \frac{1}{2\omega^2} -
    \frac{(k \log 2)^2 2^{k(\omega+c)}}{2(2^{k(\omega+c)} - 1)^2}$$
  (`iteratedDeriv_two_logInnerFunctionH`). The lemma's claim that $z''(\omega) > 0$, $z$ is
  strictly convex, and $h = \exp \circ z$ is strictly convex on $(0, \infty)$ remains valid
  because $\sinh(t) > t$ for $t = \frac{1}{2} k (\omega + c) \log 2 > 0$ implies
  $\frac{(k \log 2)^2 2^{k(\omega+c)}}{(2^{k(\omega+c)} - 1)^2} < \frac{1}{(\omega + c)^2} \le
  \frac{1}{\omega^2}$.
* In Theorem 3 (line 381), existence of an interior global minimum at a critical point on the
  open interval $(0, P_{\max})$ requires $P_{\max} > \omega^*$
  (`existsUnique_isMinOn_objectiveFunctionF_Ioo`); on the half-open feasible set $(0, P_{\max}]$
  of Problem (25) (line 348) the unique global minimum is $\min(\omega^*, P_{\max})$
  (`existsUnique_isMinOn_objectiveFunctionF_Ioc`), whereas when $0 < P_{\max} \le \omega^*$ the
  objective is strictly decreasing on $(0, P_{\max})$ and attains no minimum on the open interval
  (`not_exists_isMinOn_objectiveFunctionF_Ioo_of_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open Filter Set
open scoped Topology

/-! ### Objective decomposition: inner function, outer function, and composite objective -/

/-- The inner function $h(\omega) = \sqrt{(2^{k(\omega + c)} - 1) / \omega}$ in the decomposition
$f(\omega) = g(h(\omega))$ of the energy-efficiency outage probability objective. -/
def innerFunctionH (k c ω : ℝ) : ℝ := √(((2 : ℝ) ^ (k * (ω + c)) - 1) / ω)

/-- Definitional unfolding of `innerFunctionH`. -/
theorem innerFunctionH_def (k c ω : ℝ) :
    innerFunctionH k c ω = √(((2 : ℝ) ^ (k * (ω + c)) - 1) / ω) := by rfl

/-- The inner function $h(\omega)$ is nonnegative for all real arguments. -/
theorem innerFunctionH_nonneg (k c ω : ℝ) : 0 ≤ innerFunctionH k c ω := Real.sqrt_nonneg _

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, $2^{k(\omega + c)} - 1 > 0$. -/
theorem two_rpow_sub_one_pos {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    0 < (2 : ℝ) ^ (k * (ω + c)) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hk (by linarith)))

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, the inner function $h(\omega)$ is positive. -/
theorem innerFunctionH_pos {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    0 < innerFunctionH k c ω :=
  Real.sqrt_pos.mpr (div_pos (two_rpow_sub_one_pos hk hc hω) hω)

/-- The outer function $g(\omega) = \gamma(\varphi, \omega / r) / \Gamma(\varphi)$ representing
the Gamma cumulative distribution function with shape $\varphi$ and scale $r = \lambda$. -/
def outerFunctionG (φ r ω : ℝ) : ℝ := TauCeti.lowerIncompleteGamma φ (ω / r) / Real.Gamma φ

/-- Definitional unfolding of `outerFunctionG`. -/
theorem outerFunctionG_def (φ r ω : ℝ) :
    outerFunctionG φ r ω = TauCeti.lowerIncompleteGamma φ (ω / r) / Real.Gamma φ := by rfl

/-- The outer function $g(\omega)$ agrees with `TauCeti.regularizedGamma φ (ω / r)`. -/
theorem outerFunctionG_eq_regularizedGamma (φ r ω : ℝ) :
    outerFunctionG φ r ω = TauCeti.regularizedGamma φ (ω / r) :=
  (TauCeti.regularizedGamma_eq_div φ (ω / r)).symm

/-- The outer function $g(\omega)$ is everywhere nonnegative. -/
theorem outerFunctionG_nonneg (φ r ω : ℝ) : 0 ≤ outerFunctionG φ r ω := by
  rw [outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_nonneg φ (ω / r)

/-- The outer function $g(\omega)$ is bounded above by $1$. -/
theorem outerFunctionG_le_one (φ r ω : ℝ) : outerFunctionG φ r ω ≤ 1 := by
  rw [outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_le_one φ (ω / r)

/-- The outer function $g(\omega)$ is strictly less than $1$. -/
theorem outerFunctionG_lt_one (φ r ω : ℝ) : outerFunctionG φ r ω < 1 := by
  rw [outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_lt_one φ (ω / r)

/-- For $\varphi > 0$, $r > 0$, and $\omega > 0$, $g(\omega) > 0$. -/
theorem outerFunctionG_pos {φ r ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hω : 0 < ω) :
    0 < outerFunctionG φ r ω := by
  rw [outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_pos hφ (div_pos hω hr)

/-- The composite energy-efficiency outage probability objective $f(\omega) = g(h(\omega))$. -/
def objectiveFunctionF (φ r k c ω : ℝ) : ℝ := outerFunctionG φ r (innerFunctionH k c ω)

/-- Definitional unfolding of `objectiveFunctionF`. -/
theorem objectiveFunctionF_def (φ r k c ω : ℝ) :
    objectiveFunctionF φ r k c ω = outerFunctionG φ r (innerFunctionH k c ω) := by rfl

/-- The objective function $f$ is the functional composition $g \circ h$. -/
theorem objectiveFunctionF_eq_comp (φ r k c : ℝ) :
    objectiveFunctionF φ r k c = outerFunctionG φ r ∘ innerFunctionH k c := by rfl

/-- Explicit incomplete-gamma quotient representation
$f(\omega) = \gamma(\varphi, \frac{1}{r}\sqrt{(2^{k(\omega+c)} - 1)/\omega}) / \Gamma(\varphi)$
of the energy-efficiency outage objective. -/
theorem objectiveFunctionF_eq_div_Gamma (φ r k c ω : ℝ) :
    objectiveFunctionF φ r k c ω =
      TauCeti.lowerIncompleteGamma φ (√(((2 : ℝ) ^ (k * (ω + c)) - 1) / ω) / r) /
        Real.Gamma φ := by rfl

/-- Representation of the objective function in terms of `TauCeti.regularizedGamma`. -/
theorem objectiveFunctionF_eq_regularizedGamma (φ r k c ω : ℝ) :
    objectiveFunctionF φ r k c ω = TauCeti.regularizedGamma φ (innerFunctionH k c ω / r) :=
  outerFunctionG_eq_regularizedGamma φ r (innerFunctionH k c ω)

/-- For $\varphi > 0$, $r > 0$, $k > 0$, $c \ge 0$, and $\omega > 0$, $f(\omega) > 0$. -/
theorem objectiveFunctionF_pos {φ r k c ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hk : 0 < k)
    (hc : 0 ≤ c) (hω : 0 < ω) : 0 < objectiveFunctionF φ r k c ω :=
  outerFunctionG_pos hφ hr (innerFunctionH_pos hk hc hω)

/-- The outage objective $f(\omega)$ is strictly less than $1$. -/
theorem objectiveFunctionF_lt_one (φ r k c ω : ℝ) : objectiveFunctionF φ r k c ω < 1 :=
  outerFunctionG_lt_one φ r (innerFunctionH k c ω)

/-! ### Strict log-convexity and strict convexity of the inner function -/

/-- The logarithmic auxiliary function $z(\omega) = \log(h(\omega))$. -/
def logInnerFunctionH (k c ω : ℝ) : ℝ := Real.log (innerFunctionH k c ω)

/-- Definitional unfolding of `logInnerFunctionH`. -/
theorem logInnerFunctionH_def (k c ω : ℝ) :
    logInnerFunctionH k c ω = Real.log (innerFunctionH k c ω) := by rfl

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, $\exp(z(\omega)) = h(\omega)$. -/
theorem exp_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    Real.exp (logInnerFunctionH k c ω) = innerFunctionH k c ω :=
  Real.exp_log (innerFunctionH_pos hk hc hω)

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$,
$z(\omega) = \frac{1}{2}(\log(2^{k(\omega + c)} - 1) - \log \omega)$. -/
theorem logInnerFunctionH_eq {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    logInnerFunctionH k c ω =
      (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ (k * (ω + c)) - 1) - Real.log ω) := by
  have hnum : 0 < (2 : ℝ) ^ (k * (ω + c)) - 1 := two_rpow_sub_one_pos hk hc hω
  rw [logInnerFunctionH, innerFunctionH, Real.log_sqrt (div_nonneg hnum.le hω.le),
    Real.log_div hnum.ne' hω.ne']
  ring

/-- The intermediate logarithmic expression
$\frac{1}{2}[k(\omega + c)\log 2 - \frac{1}{2}\log \omega]$ printed in the paper's proof of strict
convexity of $h(\omega)$. -/
def paperApproxLogH (k c ω : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (k * (ω + c) * Real.log 2 - (1 / 2 : ℝ) * Real.log ω)

/-- Definitional unfolding of `paperApproxLogH`. -/
theorem paperApproxLogH_def (k c ω : ℝ) :
    paperApproxLogH k c ω =
      (1 / 2 : ℝ) * (k * (ω + c) * Real.log 2 - (1 / 2 : ℝ) * Real.log ω) := by rfl

/-- At $k = 1$, $c = 0$, $\omega = 1$, $z(\omega) = \log(h(\omega)) = 0$. -/
theorem logInnerFunctionH_one_zero_one : logInnerFunctionH 1 0 1 = 0 := by
  simp [logInnerFunctionH, innerFunctionH]; norm_num

/-- At $k = 1$, $c = 0$, $\omega = 1$, `paperApproxLogH` evaluates to $\frac{1}{2}\log 2$. -/
theorem paperApproxLogH_one_zero_one : paperApproxLogH 1 0 1 = (1 / 2 : ℝ) * Real.log 2 := by
  simp [paperApproxLogH]

/-- Counterexample showing that `paperApproxLogH` does not equal $\log(h(\omega))$ at
$k = 1$, $c = 0$, $\omega = 1$. -/
theorem logInnerFunctionH_ne_paperApproxLogH :
    logInnerFunctionH 1 0 1 ≠ paperApproxLogH 1 0 1 := by
  rw [logInnerFunctionH_one_zero_one, paperApproxLogH_one_zero_one]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem hasDerivAt_two_rpow_linear (k c ω : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (k * (x + c)))
      (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c))) ω := by
  have hlin : HasDerivAt (fun x : ℝ ↦ k * (x + c)) k ω := by
    simpa using ((hasDerivAt_id ω).add_const c).const_mul k
  convert hlin.const_rpow (by norm_num : (0 : ℝ) < 2) using 1
  ring

private theorem hasDerivAt_log_two_rpow_sub_one {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hω : 0 < ω) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((2 : ℝ) ^ (k * (x + c)) - 1))
      (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c)) / ((2 : ℝ) ^ (k * (ω + c)) - 1)) ω :=
  ((hasDerivAt_two_rpow_linear k c ω).sub_const 1).log (two_rpow_sub_one_pos hk hc hω).ne'

/-- First derivative of $z(\omega) = \log(h(\omega))$ at $\omega > 0$. -/
theorem hasDerivAt_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    HasDerivAt (logInnerFunctionH k c)
      ((1 / 2 : ℝ) *
        (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c)) / ((2 : ℝ) ^ (k * (ω + c)) - 1) - ω⁻¹)) ω := by
  have haux :=
    ((hasDerivAt_log_two_rpow_sub_one hk hc hω).sub (Real.hasDerivAt_log hω.ne')).const_mul
      (1 / 2 : ℝ)
  refine haux.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hω] with x hx
  exact logInnerFunctionH_eq hk hc hx

/-- Closed-form expression for `deriv (logInnerFunctionH k c) ω` for $\omega > 0$. -/
theorem deriv_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    deriv (logInnerFunctionH k c) ω =
      (1 / 2 : ℝ) *
        (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c)) / ((2 : ℝ) ^ (k * (ω + c)) - 1) - ω⁻¹) :=
  (hasDerivAt_logInnerFunctionH hk hc hω).deriv

/-- Continuity of `logInnerFunctionH k c` on $(0, \infty)$. -/
theorem continuousOn_logInnerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    ContinuousOn (logInnerFunctionH k c) (Ioi 0) := fun _ hω ↦
  (hasDerivAt_logInnerFunctionH hk hc hω).continuousAt.continuousWithinAt

/-- Differentiability of `logInnerFunctionH k c` on $(0, \infty)$. -/
theorem differentiableOn_logInnerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    DifferentiableOn ℝ (logInnerFunctionH k c) (Ioi 0) := fun _ hω ↦
  (hasDerivAt_logInnerFunctionH hk hc hω).differentiableAt.differentiableWithinAt

/-- First derivative of `deriv (logInnerFunctionH k c)` at $\omega > 0$. -/
theorem hasDerivAt_deriv_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    HasDerivAt (deriv (logInnerFunctionH k c))
      ((1 / 2 : ℝ) * (ω ^ 2)⁻¹ -
        (1 / 2 : ℝ) *
          ((k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
            ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2)) ω := by
  have hsub : 0 < (2 : ℝ) ^ (k * (ω + c)) - 1 := two_rpow_sub_one_pos hk hc hω
  have hnum := (hasDerivAt_two_rpow_linear k c ω).const_mul (k * Real.log 2)
  have hden := (hasDerivAt_two_rpow_linear k c ω).sub_const 1
  have hmain := ((hnum.div hden hsub.ne').sub (hasDerivAt_inv hω.ne')).const_mul (1 / 2 : ℝ)
  have hmain' :
      HasDerivAt
        (fun x : ℝ ↦
          (1 / 2 : ℝ) *
            (k * Real.log 2 * (2 : ℝ) ^ (k * (x + c)) / ((2 : ℝ) ^ (k * (x + c)) - 1) - x⁻¹))
        ((1 / 2 : ℝ) * (ω ^ 2)⁻¹ -
          (1 / 2 : ℝ) *
            ((k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
              ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2)) ω := by
    convert hmain using 1
    ring
  refine hmain'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hω] with x hx
  exact deriv_logInnerFunctionH hk hc hx

/-- Closed-form expression for `deriv (deriv (logInnerFunctionH k c)) ω` for $\omega > 0$. -/
theorem deriv_deriv_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    deriv (deriv (logInnerFunctionH k c)) ω =
      (1 / 2 : ℝ) * (ω ^ 2)⁻¹ -
        (1 / 2 : ℝ) *
          ((k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
            ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2) :=
  (hasDerivAt_deriv_logInnerFunctionH hk hc hω).deriv

/-- Closed-form expression for `iteratedDeriv 2 (logInnerFunctionH k c) ω` for $\omega > 0$. -/
theorem iteratedDeriv_two_logInnerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    iteratedDeriv 2 (logInnerFunctionH k c) ω =
      (1 / 2 : ℝ) * (ω ^ 2)⁻¹ -
        (1 / 2 : ℝ) *
          ((k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
            ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_logInnerFunctionH hk hc hω

/-- Hyperbolic-sine exponential inequality $2 t e^t < e^{2t} - 1$ for all $t > 0$. -/
theorem exp_two_mul_sub_one_gt {t : ℝ} (ht : 0 < t) :
    2 * t * Real.exp t < Real.exp (2 * t) - 1 := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt φ ((Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2) x := by
    intro x
    have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      ((hasDerivAt_id x).neg).exp
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    have hexp_pos : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_sq1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
    have hexp_sq2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; ring_nf
    calc
      (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 =
          Real.exp (x / 2) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2))) +
            Real.exp (-(x / 2)) ^ 2 := by ring
      _ = Real.exp x - Real.exp (-x) * (-1) - 2 := by rw [hexp_sq1, hexp_sq2, hexp_pos]; ring
  have hmono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hderiv x).deriv]
    exact sq_pos_of_ne_zero
      (sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -(x / 2) < x / 2)).ne')
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : 0 < φ t := by
    rw [← hφ0]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  have hmul : 0 < φ t * Real.exp t := mul_pos hφt (Real.exp_pos t)
  have hexp_neg : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_two : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add, two_mul]
  have hid : φ t * Real.exp t = Real.exp (2 * t) - 1 - 2 * t * Real.exp t := by
    dsimp [φ]
    calc
      (Real.exp t - Real.exp (-t) - 2 * t) * Real.exp t =
          Real.exp t * Real.exp t - Real.exp (-t) * Real.exp t - 2 * t * Real.exp t := by ring
      _ = Real.exp (2 * t) - 1 - 2 * t * Real.exp t := by rw [hexp_two, hexp_neg]
  linarith

/-- Key upper bound on the negative term in $z''(\omega)$: for $k > 0$, $c \ge 0$, and $\omega > 0$,
$(k \log 2)^2 2^{k(\omega + c)} / (2^{k(\omega + c)} - 1)^2 < (\omega^2)^{-1}$. -/
theorem rpow_second_deriv_term_lt_inv_sq {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    (k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
        ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2 <
      (ω ^ 2)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hωc : 0 < ω + c := by linarith
  let t : ℝ := (k * Real.log 2) * (ω + c) / 2
  have ht : 0 < t := div_pos (mul_pos (mul_pos hk hlog2) hωc) (by norm_num)
  have h2t : 2 * t = (k * Real.log 2) * (ω + c) := by dsimp [t]; ring
  have hexp2t : Real.exp (2 * t) = (2 : ℝ) ^ (k * (ω + c)) := by
    rw [h2t, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hexpt_sq : Real.exp t ^ 2 = (2 : ℝ) ^ (k * (ω + c)) := by
    rw [sq, ← Real.exp_add, ← two_mul, hexp2t]
  have hsinh : 2 * t * Real.exp t < (2 : ℝ) ^ (k * (ω + c)) - 1 := by
    simpa [hexp2t] using exp_two_mul_sub_one_gt ht
  have hlhs_pos : 0 < 2 * t * Real.exp t :=
    mul_pos (mul_pos (by norm_num) ht) (Real.exp_pos t)
  have hsq : (2 * t * Real.exp t) ^ 2 < ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hlhs_pos, abs_of_pos (two_rpow_sub_one_pos hk hc hω)])
  have hsq_eq :
      (2 * t * Real.exp t) ^ 2 =
        (k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) * (ω + c) ^ 2 := by
    calc
      (2 * t * Real.exp t) ^ 2 = (2 * t) ^ 2 * Real.exp t ^ 2 := by ring
      _ = ((k * Real.log 2) * (ω + c)) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) := by rw [h2t, hexpt_sq]
      _ = (k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) * (ω + c) ^ 2 := by ring
  rw [hsq_eq] at hsq
  have hsub_sq_pos : 0 < ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2 :=
    sq_pos_of_pos (two_rpow_sub_one_pos hk hc hω)
  have hdiv1 :
      (k * Real.log 2) ^ 2 * (2 : ℝ) ^ (k * (ω + c)) /
          ((2 : ℝ) ^ (k * (ω + c)) - 1) ^ 2 <
        ((ω + c) ^ 2)⁻¹ := by
    rw [div_lt_iff₀ hsub_sq_pos, inv_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hωc)]
    exact hsq
  exact hdiv1.trans_le (inv_anti₀ (sq_pos_of_pos hω) (by nlinarith))

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, `deriv (deriv (logInnerFunctionH k c)) ω > 0`. -/
theorem deriv_deriv_logInnerFunctionH_pos {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    0 < deriv (deriv (logInnerFunctionH k c)) ω := by
  rw [deriv_deriv_logInnerFunctionH hk hc hω]
  linarith [rpow_second_deriv_term_lt_inv_sq hk hc hω]

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, `iteratedDeriv 2 (logInnerFunctionH k c) ω > 0`. -/
theorem iteratedDeriv_two_logInnerFunctionH_pos {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hω : 0 < ω) : 0 < iteratedDeriv 2 (logInnerFunctionH k c) ω := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_logInnerFunctionH_pos hk hc hω

/-- For $k > 0$ and $c \ge 0$, `deriv (logInnerFunctionH k c)` is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_deriv_logInnerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    StrictMonoOn (deriv (logInnerFunctionH k c)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hω ↦ (hasDerivAt_deriv_logInnerFunctionH hk hc hω).continuousAt.continuousWithinAt)
    fun ω hω ↦ ?_
  rw [interior_Ioi] at hω
  exact deriv_deriv_logInnerFunctionH_pos hk hc hω

/-- For $k > 0$ and $c \ge 0$, $z(\omega) = \log(h(\omega))$ is strictly convex on $(0, \infty)$,
establishing that $h(\omega)$ is strictly log-convex on $(0, \infty)$. -/
theorem strictConvexOn_logInnerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    StrictConvexOn ℝ (Ioi 0) (logInnerFunctionH k c) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (continuousOn_logInnerFunctionH hk hc) ?_
  rw [interior_Ioi]
  exact strictMonoOn_deriv_logInnerFunctionH hk hc

/-- For $k > 0$ and $c \ge 0$, the inner function
$h(\omega) = \sqrt{(2^{k(\omega + c)} - 1) / \omega}$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_innerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    StrictConvexOn ℝ (Ioi 0) (innerFunctionH k c) := by
  refine ⟨convex_Ioi 0, fun ω₁ hω₁ ω₂ hω₂ hne a b ha hb hab ↦ ?_⟩
  have hcomb : a • ω₁ + b • ω₂ ∈ Ioi (0 : ℝ) := (convex_Ioi 0) hω₁ hω₂ ha.le hb.le hab
  have hz := (strictConvexOn_logInnerFunctionH hk hc).2 hω₁ hω₂ hne ha hb hab
  calc
    innerFunctionH k c (a • ω₁ + b • ω₂) =
        Real.exp (logInnerFunctionH k c (a • ω₁ + b • ω₂)) :=
      (exp_logInnerFunctionH hk hc hcomb).symm
    _ < Real.exp (a • logInnerFunctionH k c ω₁ + b • logInnerFunctionH k c ω₂) :=
      Real.exp_strictMono hz
    _ ≤ a • Real.exp (logInnerFunctionH k c ω₁) + b • Real.exp (logInnerFunctionH k c ω₂) :=
      convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
    _ = a • innerFunctionH k c ω₁ + b • innerFunctionH k c ω₂ := by
      rw [exp_logInnerFunctionH hk hc hω₁, exp_logInnerFunctionH hk hc hω₂]

/-! ### Monotonicity and quasi-convexity of the outer function -/

/-- For $r > 0$, the outer function $g(\omega) = \gamma(\varphi, \omega / r) / \Gamma(\varphi)$
is monotonically nondecreasing on $\mathbb{R}$. -/
theorem monotone_outerFunctionG (φ : ℝ) {r : ℝ} (hr : 0 < r) :
    Monotone (outerFunctionG φ r) := fun _ _ hle ↦ by
  rw [outerFunctionG_eq_regularizedGamma, outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_monotone φ (div_le_div_of_nonneg_right hle hr.le)

/-- For $\varphi > 0$ and $r > 0$, the outer function $g(\omega)$ is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_outerFunctionG {φ r : ℝ} (hφ : 0 < φ) (hr : 0 < r) :
    StrictMonoOn (outerFunctionG φ r) (Ici 0) := fun _ hω₁ _ hω₂ hlt ↦ by
  rw [outerFunctionG_eq_regularizedGamma, outerFunctionG_eq_regularizedGamma]
  exact TauCeti.strictMonoOn_regularizedGamma hφ
    (div_nonneg hω₁ hr.le) (div_nonneg hω₂ hr.le) (div_lt_div_of_pos_right hlt hr)

/-- Quasi-convexity inequality for the outer function $g$: for all $t \in [0, 1]$ and
$\omega_1, \omega_2 \in \mathbb{R}$,
$g(t \omega_1 + (1 - t) \omega_2) \le \max(g(\omega_1), g(\omega_2))$. -/
theorem outerFunctionG_combo_le_max (φ : ℝ) {r : ℝ} (hr : 0 < r) (ω₁ ω₂ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    outerFunctionG φ r (t * ω₁ + (1 - t) * ω₂) ≤
      max (outerFunctionG φ r ω₁) (outerFunctionG φ r ω₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases le_total ω₁ ω₂ with hle | hle
  · exact (monotone_outerFunctionG φ hr (by nlinarith)).trans (le_max_right _ _)
  · exact (monotone_outerFunctionG φ hr (by nlinarith)).trans (le_max_left _ _)

/-- For $r > 0$, the outer function $g(\omega)$ is quasi-convex on $(0, \infty)$. -/
theorem quasiconvexOn_outerFunctionG (φ : ℝ) {r : ℝ} (hr : 0 < r) :
    QuasiconvexOn ℝ (Ioi 0) (outerFunctionG φ r) :=
  ((monotone_outerFunctionG φ hr).monotoneOn (Ioi 0)).quasiconvexOn (convex_Ioi 0)

/-- The composite objective $f(\omega) = g(h(\omega))$ is quasi-convex on $(0, \infty)$. -/
theorem quasiconvexOn_objectiveFunctionF (φ : ℝ) {r k c : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hc : 0 ≤ c) : QuasiconvexOn ℝ (Ioi 0) (objectiveFunctionF φ r k c) :=
  ((strictConvexOn_innerFunctionH hk hc).convexOn.quasiconvexOn).monotone_comp
    (monotone_outerFunctionG φ hr)

/-! ### Strict pseudo-convexity and derivatives of the composite objective -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is strictly pseudo-convex on a domain $s$
if it is differentiable on $s$ and for all distinct $\omega_1, \omega_2 \in s$,
$f'(\omega_1)(\omega_2 - \omega_1) \ge 0$ implies $f(\omega_1) < f(\omega_2)$. -/
def IsStrictPseudoconvexOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ f s ∧
    ∀ ω₁ ∈ s, ∀ ω₂ ∈ s, ω₁ ≠ ω₂ → 0 ≤ deriv f ω₁ * (ω₂ - ω₁) → f ω₁ < f ω₂

/-- Definitional unfolding of `IsStrictPseudoconvexOn`. -/
theorem isStrictPseudoconvexOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    IsStrictPseudoconvexOn s f =
      (DifferentiableOn ℝ f s ∧
        ∀ ω₁ ∈ s, ∀ ω₂ ∈ s, ω₁ ≠ ω₂ → 0 ≤ deriv f ω₁ * (ω₂ - ω₁) → f ω₁ < f ω₂) := by rfl

/-- Characterization of `IsStrictPseudoconvexOn`. -/
@[simp, grind =]
theorem isStrictPseudoconvexOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    IsStrictPseudoconvexOn s f ↔
      DifferentiableOn ℝ f s ∧
        ∀ ω₁ ∈ s, ∀ ω₂ ∈ s, ω₁ ≠ ω₂ → 0 ≤ deriv f ω₁ * (ω₂ - ω₁) → f ω₁ < f ω₂ :=
  Iff.rfl

/-- Any critical point $\omega_0 \in s$ (with $f'(\omega_0) = 0$) of a strictly pseudo-convex
function $f$ on $s$ is the unique global minimizer of $f$ on $s$. -/
theorem isMinOn_and_unique_of_isStrictPseudoconvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hsp : IsStrictPseudoconvexOn s f) {ω₀ : ℝ} (hω₀ : ω₀ ∈ s) (hcrit : deriv f ω₀ = 0) :
    IsMinOn f s ω₀ ∧ ∀ ω ∈ s, ω ≠ ω₀ → f ω₀ < f ω := by
  have hstrict : ∀ ω ∈ s, ω ≠ ω₀ → f ω₀ < f ω := fun ω hω hne ↦
    hsp.2 ω₀ hω₀ ω hω (Ne.symm hne) (by simp [hcrit])
  refine ⟨fun ω hω ↦ ?_, hstrict⟩
  rcases eq_or_ne ω ω₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict ω hω hne).le

/-- Two critical points in $s$ of a strictly pseudo-convex function on $s$ must coincide. -/
theorem eq_of_isStrictPseudoconvexOn_of_deriv_eq_zero {s : Set ℝ} {f : ℝ → ℝ}
    (hsp : IsStrictPseudoconvexOn s f) {ω₁ ω₂ : ℝ} (hω₁ : ω₁ ∈ s) (hω₂ : ω₂ ∈ s)
    (hd₁ : deriv f ω₁ = 0) (hd₂ : deriv f ω₂ = 0) : ω₁ = ω₂ := by
  by_contra hne
  exact lt_asymm (hsp.2 ω₁ hω₁ ω₂ hω₂ hne (by simp [hd₁]))
    (hsp.2 ω₂ hω₂ ω₁ hω₁ (Ne.symm hne) (by simp [hd₂]))

/-- Any differentiable function on a convex set $s \subseteq \mathbb{R}$ whose derivative is
strictly monotone on $s$ is strictly pseudo-convex on $s$. -/
theorem isStrictPseudoconvexOn_of_strictMonoOn_deriv {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f s) (hmono : StrictMonoOn (deriv f) s) :
    IsStrictPseudoconvexOn s f := by
  refine ⟨hdiff, fun ω₁ hω₁ ω₂ hω₂ hne hprod ↦ ?_⟩
  rcases hne.lt_or_gt with hlt | hgt
  · have hIcc : Icc ω₁ ω₂ ⊆ s := hs.ordConnected.out hω₁ hω₂
    have hIoo : Ioo ω₁ ω₂ ⊆ s := Ioo_subset_Icc_self.trans hIcc
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hlt (hdiff.continuousOn.mono hIcc) (hdiff.mono hIoo)
    have hsub_pos : 0 < ω₂ - ω₁ := sub_pos.mpr hlt
    have hmul_lt := mul_lt_mul_of_pos_right (hmono hω₁ (hIoo hc) hc.1) hsub_pos
    have hslope_eq : deriv f c * (ω₂ - ω₁) = f ω₂ - f ω₁ := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    linarith
  · have hIcc : Icc ω₂ ω₁ ⊆ s := hs.ordConnected.out hω₂ hω₁
    have hIoo : Ioo ω₂ ω₁ ⊆ s := Ioo_subset_Icc_self.trans hIcc
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hgt (hdiff.continuousOn.mono hIcc) (hdiff.mono hIoo)
    have hsub_pos : 0 < ω₁ - ω₂ := sub_pos.mpr hgt
    have hmul_lt := mul_lt_mul_of_pos_right (hmono (hIoo hc) hω₁ hc.2) hsub_pos
    have hslope_eq : deriv f c * (ω₁ - ω₂) = f ω₁ - f ω₂ := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    linarith

/-- Composition of a differentiable function with strictly positive derivative on an open target
domain $t$ with a differentiable strictly convex function on an open domain $s$ is strictly
pseudo-convex on $s$. -/
theorem isStrictPseudoconvexOn_comp_of_strictConvexOn {s t : Set ℝ} {g h : ℝ → ℝ}
    (hs_open : IsOpen s) (ht_open : IsOpen t) (hmap : MapsTo h s t)
    (hh_diff : DifferentiableOn ℝ h s) (hh_conv : StrictConvexOn ℝ s h)
    (hg_diff : DifferentiableOn ℝ g t) (hg_pos : ∀ y ∈ t, 0 < deriv g y) :
    IsStrictPseudoconvexOn s (g ∘ h) := by
  refine ⟨hg_diff.comp hh_diff hmap, fun ω₁ hω₁ ω₂ hω₂ hne hprod ↦ ?_⟩
  have hh_at : HasDerivAt h (deriv h ω₁) ω₁ :=
    (hh_diff.differentiableAt (hs_open.mem_nhds hω₁)).hasDerivAt
  have hg_at : HasDerivAt g (deriv g (h ω₁)) (h ω₁) :=
    (hg_diff.differentiableAt (ht_open.mem_nhds (hmap hω₁))).hasDerivAt
  have hcomp_deriv : deriv (g ∘ h) ω₁ = deriv g (h ω₁) * deriv h ω₁ :=
    (hg_at.comp ω₁ hh_at).deriv
  rw [hcomp_deriv, mul_assoc] at hprod
  have hprod_h : 0 ≤ deriv h ω₁ * (ω₂ - ω₁) :=
    nonneg_of_mul_nonneg_right hprod (hg_pos (h ω₁) (hmap hω₁))
  have hh_lt : h ω₁ < h ω₂ := by
    rcases hne.lt_or_gt with hlt | hgt
    · have hslope := hh_conv.deriv_lt_slope hω₁ hω₂ hlt hh_at.differentiableAt
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hslope
      linarith
    · have hslope := hh_conv.slope_lt_deriv hω₂ hω₁ hgt hh_at.differentiableAt
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hslope
      linarith
  have hIcc : Icc (h ω₁) (h ω₂) ⊆ t := by
    have hconn : IsPreconnected (h '' s) :=
      hh_conv.1.isPreconnected.image h hh_diff.continuousOn
    exact (hconn.ordConnected.out ⟨ω₁, hω₁, rfl⟩ ⟨ω₂, hω₂, rfl⟩).trans hmap.image_subset
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hh_lt
    (hg_diff.continuousOn.mono hIcc) (hg_diff.mono (Ioo_subset_Icc_self.trans hIcc))
  have hc_pos : 0 < deriv g c := hg_pos c (hIcc (Ioo_subset_Icc_self hc))
  have hdiff_pos : 0 < h ω₂ - h ω₁ := sub_pos.mpr hh_lt
  have hsub_eq : deriv g c * (h ω₂ - h ω₁) = g (h ω₂) - g (h ω₁) := by
    rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
  have hpos_sub : 0 < g (h ω₂) - g (h ω₁) := hsub_eq ▸ mul_pos hc_pos hdiff_pos
  exact sub_pos.mp hpos_sub

/-- For $k > 0$ and $c \ge 0$, $z(\omega) = \log(h(\omega))$ is strictly pseudo-convex on
$(0, \infty)$. -/
theorem isStrictPseudoconvexOn_logInnerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    IsStrictPseudoconvexOn (Ioi 0) (logInnerFunctionH k c) :=
  isStrictPseudoconvexOn_of_strictMonoOn_deriv (convex_Ioi 0)
    (differentiableOn_logInnerFunctionH hk hc) (strictMonoOn_deriv_logInnerFunctionH hk hc)

/-- Derivative of the inner function $h(\omega) = \exp(z(\omega))$ at $\omega > 0$. -/
theorem hasDerivAt_innerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    HasDerivAt (innerFunctionH k c)
      (innerFunctionH k c ω * deriv (logInnerFunctionH k c) ω) ω := by
  have hexp :
      HasDerivAt (fun x : ℝ ↦ Real.exp (logInnerFunctionH k c x))
        (Real.exp (logInnerFunctionH k c ω) * deriv (logInnerFunctionH k c) ω) ω := by
    rw [deriv_logInnerFunctionH hk hc hω]
    exact (hasDerivAt_logInnerFunctionH hk hc hω).exp
  rw [exp_logInnerFunctionH hk hc hω] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hω] with x hx
  exact (exp_logInnerFunctionH hk hc hx).symm

/-- Closed-form expression for `deriv (innerFunctionH k c) ω` for $\omega > 0$. -/
theorem deriv_innerFunctionH {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hω : 0 < ω) :
    deriv (innerFunctionH k c) ω = innerFunctionH k c ω * deriv (logInnerFunctionH k c) ω :=
  (hasDerivAt_innerFunctionH hk hc hω).deriv

/-- Differentiability of the inner function $h(\omega)$ on $(0, \infty)$. -/
theorem differentiableOn_innerFunctionH {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    DifferentiableOn ℝ (innerFunctionH k c) (Ioi 0) := fun _ hω ↦
  (hasDerivAt_innerFunctionH hk hc hω).differentiableAt.differentiableWithinAt

/-- Derivative of the outer function $g(\omega) = P(\varphi, \omega / r)$ at $\omega > 0$. -/
theorem hasDerivAt_outerFunctionG {φ r ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hω : 0 < ω) :
    HasDerivAt (outerFunctionG φ r)
      (((ω / r) ^ (φ - 1) * Real.exp (-(ω / r)) / Real.Gamma φ) * r⁻¹) ω := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ ω := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ω).mul_const r⁻¹
  exact ((TauCeti.hasDerivAt_regularizedGamma hφ (div_pos hω hr)).comp ω hdiv).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ outerFunctionG_eq_regularizedGamma φ r x)

/-- Closed-form expression for `deriv (outerFunctionG φ r) ω` for $\omega > 0$. -/
theorem deriv_outerFunctionG {φ r ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hω : 0 < ω) :
    deriv (outerFunctionG φ r) ω =
      ((ω / r) ^ (φ - 1) * Real.exp (-(ω / r)) / Real.Gamma φ) * r⁻¹ :=
  (hasDerivAt_outerFunctionG hφ hr hω).deriv

/-- Differentiability of the outer function $g(\omega)$ on $(0, \infty)$. -/
theorem differentiableOn_outerFunctionG {φ r : ℝ} (hφ : 0 < φ) (hr : 0 < r) :
    DifferentiableOn ℝ (outerFunctionG φ r) (Ioi 0) := fun _ hω ↦
  (hasDerivAt_outerFunctionG hφ hr hω).differentiableAt.differentiableWithinAt

/-- For $\varphi > 0$, $r > 0$, and $\omega > 0$, $g'(\omega) > 0$. -/
theorem deriv_outerFunctionG_pos {φ r ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hω : 0 < ω) :
    0 < deriv (outerFunctionG φ r) ω := by
  rw [deriv_outerFunctionG hφ hr hω]
  exact mul_pos
    (div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hω hr) _) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos hφ))
    (inv_pos.mpr hr)

/-- Chain-rule derivative of the composite outage objective $f(\omega) = g(h(\omega))$ at
$\omega > 0$: $f'(\omega) = g'(h(\omega)) h(\omega) z'(\omega)$. -/
theorem hasDerivAt_objectiveFunctionF {φ r k c ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hk : 0 < k)
    (hc : 0 ≤ c) (hω : 0 < ω) :
    HasDerivAt (objectiveFunctionF φ r k c)
      (deriv (outerFunctionG φ r) (innerFunctionH k c ω) *
        (innerFunctionH k c ω * deriv (logInnerFunctionH k c) ω)) ω := by
  have hg := hasDerivAt_outerFunctionG hφ hr (innerFunctionH_pos hk hc hω)
  rw [← deriv_outerFunctionG hφ hr (innerFunctionH_pos hk hc hω)] at hg
  exact hg.comp ω (hasDerivAt_innerFunctionH hk hc hω)

/-- Closed-form factored expression for `deriv (objectiveFunctionF φ r k c) ω` at $\omega > 0$. -/
theorem deriv_objectiveFunctionF {φ r k c ω : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hk : 0 < k)
    (hc : 0 ≤ c) (hω : 0 < ω) :
    deriv (objectiveFunctionF φ r k c) ω =
      deriv (outerFunctionG φ r) (innerFunctionH k c ω) *
        (innerFunctionH k c ω * deriv (logInnerFunctionH k c) ω) :=
  (hasDerivAt_objectiveFunctionF hφ hr hk hc hω).deriv

/-- Differentiability of the composite outage objective $f(\omega)$ on $(0, \infty)$. -/
theorem differentiableOn_objectiveFunctionF {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hk : 0 < k)
    (hc : 0 ≤ c) : DifferentiableOn ℝ (objectiveFunctionF φ r k c) (Ioi 0) := fun _ hω ↦
  (hasDerivAt_objectiveFunctionF hφ hr hk hc hω).differentiableAt.differentiableWithinAt

private theorem differentiableAt_deriv_outerFunctionG {φ r y : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hy : 0 < y) : DifferentiableAt ℝ (deriv (outerFunctionG φ r)) y := by
  have hdiv : DifferentiableAt ℝ (fun u : ℝ ↦ u / r) y := differentiableAt_id.div_const r
  have hpow : DifferentiableAt ℝ (fun u : ℝ ↦ (u / r) ^ (φ - 1)) y :=
    hdiv.rpow_const (Or.inl (div_pos hy hr).ne')
  have hexp : DifferentiableAt ℝ (fun u : ℝ ↦ Real.exp (-(u / r))) y := hdiv.neg.exp
  have hform :
      DifferentiableAt ℝ
        (fun u : ℝ ↦ ((u / r) ^ (φ - 1) * Real.exp (-(u / r)) / Real.Gamma φ) * r⁻¹) y :=
    (((hpow.mul hexp).div_const (Real.Gamma φ)).mul_const r⁻¹)
  refine hform.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with u hu
  exact deriv_outerFunctionG hφ hr hu

/-- Twice differentiability of the composite outage objective $f(\omega)$ on $(0, \infty)$:
`deriv (objectiveFunctionF φ r k c)` is differentiable on $(0, \infty)$. -/
theorem differentiableOn_deriv_objectiveFunctionF {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 ≤ c) :
    DifferentiableOn ℝ (deriv (objectiveFunctionF φ r k c)) (Ioi 0) := by
  intro ω hω
  have hh : DifferentiableAt ℝ (innerFunctionH k c) ω :=
    (hasDerivAt_innerFunctionH hk hc hω).differentiableAt
  have hdz : DifferentiableAt ℝ (deriv (logInnerFunctionH k c)) ω :=
    (hasDerivAt_deriv_logInnerFunctionH hk hc hω).differentiableAt
  have hdg : DifferentiableAt ℝ (deriv (outerFunctionG φ r)) (innerFunctionH k c ω) :=
    differentiableAt_deriv_outerFunctionG hφ hr (innerFunctionH_pos hk hc hω)
  have hprod :
      DifferentiableAt ℝ
        (fun x : ℝ ↦
          deriv (outerFunctionG φ r) (innerFunctionH k c x) *
            (innerFunctionH k c x * deriv (logInnerFunctionH k c) x)) ω :=
    (hdg.comp ω hh).mul (hh.mul hdz)
  refine (hprod.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [eventually_gt_nhds hω] with x hx
  exact deriv_objectiveFunctionF hφ hr hk hc hx

/-- For $\varphi > 0$, $r > 0$, $k > 0$, and $c \ge 0$, the composite outage objective
$f(\omega) = g(h(\omega))$ is strictly pseudo-convex on $(0, \infty)$. -/
theorem isStrictPseudoconvexOn_objectiveFunctionF {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 ≤ c) :
    IsStrictPseudoconvexOn (Ioi 0) (objectiveFunctionF φ r k c) := by
  rw [objectiveFunctionF_eq_comp]
  exact isStrictPseudoconvexOn_comp_of_strictConvexOn isOpen_Ioi isOpen_Ioi
    (fun _ hω ↦ innerFunctionH_pos hk hc hω) (differentiableOn_innerFunctionH hk hc)
    (strictConvexOn_innerFunctionH hk hc) (differentiableOn_outerFunctionG hφ hr)
    (fun _ hy ↦ deriv_outerFunctionG_pos hφ hr hy)

/-! ### Existence and uniqueness of the critical point and global minimum -/

/-- The critical-point numerator function
$\psi(\omega) = (k (\log 2) \omega - 1) 2^{k(\omega + c)} + 1$, whose zeros in $(0, \infty)$
coincide with the critical points of $z(\omega)$, $h(\omega)$, and $f(\omega)$. -/
def criticalAuxPsi (k c ω : ℝ) : ℝ :=
  (k * Real.log 2 * ω - 1) * (2 : ℝ) ^ (k * (ω + c)) + 1

/-- Definitional unfolding of `criticalAuxPsi`. -/
theorem criticalAuxPsi_def (k c ω : ℝ) :
    criticalAuxPsi k c ω = (k * Real.log 2 * ω - 1) * (2 : ℝ) ^ (k * (ω + c)) + 1 := by rfl

/-- For $k > 0$, $c \ge 0$, and $\omega > 0$, the derivative of $z(\omega) = \log(h(\omega))$
factors as $\psi(\omega) / (2 \omega (2^{k(\omega + c)} - 1))$. -/
theorem deriv_logInnerFunctionH_eq_criticalAuxPsi {k c ω : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hω : 0 < ω) :
    deriv (logInnerFunctionH k c) ω =
      criticalAuxPsi k c ω / (2 * ω * ((2 : ℝ) ^ (k * (ω + c)) - 1)) := by
  have hsub : (2 : ℝ) ^ (k * (ω + c)) - 1 ≠ 0 := (two_rpow_sub_one_pos hk hc hω).ne'
  have hω_ne : ω ≠ 0 := hω.ne'
  rw [deriv_logInnerFunctionH hk hc hω, criticalAuxPsi]
  field_simp [hsub, hω_ne]
  ring

/-- Derivative of `criticalAuxPsi k c` at every $\omega \in \mathbb{R}$:
$\psi'(\omega) = (k \log 2)^2 \omega \, 2^{k(\omega + c)}$. -/
theorem hasDerivAt_criticalAuxPsi (k c ω : ℝ) :
    HasDerivAt (criticalAuxPsi k c)
      ((k * Real.log 2) ^ 2 * ω * (2 : ℝ) ^ (k * (ω + c))) ω := by
  have h1 : HasDerivAt (fun x : ℝ ↦ k * Real.log 2 * x - 1) (k * Real.log 2) ω := by
    simpa using ((hasDerivAt_id ω).const_mul (k * Real.log 2)).sub_const 1
  have h3 :
      HasDerivAt (criticalAuxPsi k c)
        (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c)) +
          (k * Real.log 2 * ω - 1) * (k * Real.log 2 * (2 : ℝ) ^ (k * (ω + c)))) ω :=
    (h1.mul (hasDerivAt_two_rpow_linear k c ω)).add_const 1
  convert h3 using 1; ring

/-- Continuity of `criticalAuxPsi k c`. -/
theorem continuous_criticalAuxPsi (k c : ℝ) : Continuous (criticalAuxPsi k c) :=
  continuous_iff_continuousAt.mpr fun ω ↦ (hasDerivAt_criticalAuxPsi k c ω).continuousAt

/-- For $k > 0$, `criticalAuxPsi k c` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_criticalAuxPsi {k : ℝ} (hk : 0 < k) (c : ℝ) :
    StrictMonoOn (criticalAuxPsi k c) (Ici 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun ω _ ↦ (hasDerivAt_criticalAuxPsi k c ω).continuousAt.continuousWithinAt) fun ω hω ↦ ?_
  rw [interior_Ici] at hω; rw [(hasDerivAt_criticalAuxPsi k c ω).deriv]
  exact mul_pos (mul_pos (sq_pos_of_pos (mul_pos hk hlog2)) hω)
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- At $\omega = 0$, $\psi(0) = 1 - 2^{kc} < 0$ whenever $k > 0$ and $c > 0$. -/
theorem criticalAuxPsi_zero_lt_zero {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    criticalAuxPsi k c 0 < 0 := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (k * c) := Real.one_lt_rpow (by norm_num) (mul_pos hk hc)
  have h0 : criticalAuxPsi k c 0 = 1 - (2 : ℝ) ^ (k * c) := by simp [criticalAuxPsi]; ring
  linarith

/-- At $\omega = (k \log 2)^{-1}$, $\psi((k \log 2)^{-1}) = 1$. -/
theorem criticalAuxPsi_inv_mul_log_two {k : ℝ} (hk : 0 < k) (c : ℝ) :
    criticalAuxPsi k c (1 / (k * Real.log 2)) = 1 := by
  have hne : k * Real.log 2 ≠ 0 := (mul_pos hk (Real.log_pos (by norm_num))).ne'
  rw [criticalAuxPsi, one_div, mul_inv_cancel₀ hne, sub_self, zero_mul, zero_add]

/-- For $k > 0$ and $c > 0$, there exists a unique $\omega_0 > 0$ with $\psi(\omega_0) = 0$. -/
theorem existsUnique_criticalPoint {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ∃! ω₀ : ℝ, 0 < ω₀ ∧ criticalAuxPsi k c ω₀ = 0 := by
  let ω_high : ℝ := 1 / (k * Real.log 2)
  have hhigh_pos : 0 < ω_high := div_pos one_pos (mul_pos hk (Real.log_pos (by norm_num)))
  have h0_lt : criticalAuxPsi k c 0 < 0 := criticalAuxPsi_zero_lt_zero hk hc
  have hhigh_eq : criticalAuxPsi k c ω_high = 1 := criticalAuxPsi_inv_mul_log_two hk c
  obtain ⟨ω₀, hω₀_mem, hω₀_eq⟩ :=
    intermediate_value_Icc hhigh_pos.le (continuous_criticalAuxPsi k c).continuousOn
      ⟨h0_lt.le, by linarith⟩
  have hω₀_pos : 0 < ω₀ := hω₀_mem.1.eq_or_lt.resolve_left (by rintro rfl; linarith)
  refine ⟨ω₀, ⟨hω₀_pos, hω₀_eq⟩, fun ω₁ ⟨hω₁_pos, hω₁_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_criticalAuxPsi hk c).injOn hω₁_pos.le hω₀_pos.le (hω₁_eq.trans hω₀_eq.symm)

/-- The unique unconstrained positive critical point $\omega^*$ of $h(\omega)$ and $f(\omega)$
when $k > 0$ and $c > 0$ (totalized to $0$ outside $k > 0 \land c > 0$). -/
def optimalPowerStar (k c : ℝ) : ℝ :=
  if h : 0 < k ∧ 0 < c then (existsUnique_criticalPoint h.1 h.2).choose else 0

/-- For $k > 0$ and $c > 0$, $\omega^* > 0$. -/
theorem optimalPowerStar_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : 0 < optimalPowerStar k c := by
  rw [optimalPowerStar, dite_eq_left ⟨hk, hc⟩]
  exact (existsUnique_criticalPoint hk hc).choose_spec.1.1

/-- For $k > 0$ and $c > 0$, $\psi(\omega^*) = 0$. -/
theorem criticalAuxPsi_optimalPowerStar {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    criticalAuxPsi k c (optimalPowerStar k c) = 0 := by
  rw [optimalPowerStar, dite_eq_left ⟨hk, hc⟩]
  exact (existsUnique_criticalPoint hk hc).choose_spec.1.2

/-- For $k > 0$, $c > 0$, and $\omega > 0$, $\psi(\omega) = 0 \leftrightarrow \omega = \omega^*$. -/
theorem criticalAuxPsi_eq_zero_iff {k c ω : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    criticalAuxPsi k c ω = 0 ↔ ω = optimalPowerStar k c := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ criticalAuxPsi_optimalPowerStar hk hc⟩
  rw [optimalPowerStar, dite_eq_left ⟨hk, hc⟩]
  exact (existsUnique_criticalPoint hk hc).choose_spec.2 ω ⟨hω, hzero⟩

/-- Explicit upper bound $\omega^* < (k \log 2)^{-1}$ on the unconstrained optimal power. -/
theorem optimalPowerStar_lt_inv_mul_log_two {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    optimalPowerStar k c < 1 / (k * Real.log 2) := by
  have hhigh_pos : 0 < 1 / (k * Real.log 2) :=
    div_pos one_pos (mul_pos hk (Real.log_pos (by norm_num)))
  by_contra! hle
  have hmono := (strictMonoOn_criticalAuxPsi hk c).monotoneOn
    hhigh_pos.le (optimalPowerStar_pos hk hc).le hle
  rw [criticalAuxPsi_inv_mul_log_two hk c, criticalAuxPsi_optimalPowerStar hk hc] at hmono
  linarith

/-- At $\omega = \omega^*$, $z'(\omega^*) = 0$. -/
theorem deriv_logInnerFunctionH_optimalPowerStar {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    deriv (logInnerFunctionH k c) (optimalPowerStar k c) = 0 := by
  rw [deriv_logInnerFunctionH_eq_criticalAuxPsi hk hc.le (optimalPowerStar_pos hk hc),
    criticalAuxPsi_optimalPowerStar hk hc, zero_div]

/-- At $\omega = \omega^*$, $h'(\omega^*) = 0$. -/
theorem deriv_innerFunctionH_optimalPowerStar {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    deriv (innerFunctionH k c) (optimalPowerStar k c) = 0 := by
  rw [deriv_innerFunctionH hk hc.le (optimalPowerStar_pos hk hc),
    deriv_logInnerFunctionH_optimalPowerStar hk hc, mul_zero]

/-- At $\omega = \omega^*$, $f'(\omega^*) = 0$. -/
theorem deriv_objectiveFunctionF_optimalPowerStar {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) :
    deriv (objectiveFunctionF φ r k c) (optimalPowerStar k c) = 0 := by
  rw [deriv_objectiveFunctionF hφ hr hk hc.le (optimalPowerStar_pos hk hc),
    deriv_logInnerFunctionH_optimalPowerStar hk hc, mul_zero, mul_zero]

/-- For $\omega > 0$, $f'(\omega) = 0 \leftrightarrow \omega = \omega^*$. -/
theorem deriv_objectiveFunctionF_eq_zero_iff {φ r k c ω : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    deriv (objectiveFunctionF φ r k c) ω = 0 ↔ ω = optimalPowerStar k c := by
  refine ⟨fun hderiv ↦ ?_, fun h ↦ h ▸ deriv_objectiveFunctionF_optimalPowerStar hφ hr hk hc⟩
  exact eq_of_isStrictPseudoconvexOn_of_deriv_eq_zero
    (isStrictPseudoconvexOn_objectiveFunctionF hφ hr hk hc.le)
    hω (optimalPowerStar_pos hk hc) hderiv
    (deriv_objectiveFunctionF_optimalPowerStar hφ hr hk hc)

/-- On $(0, \omega^*]$, $z(\omega) = \log(h(\omega))$ is strictly decreasing. -/
theorem strictAntiOn_logInnerFunctionH_Ioc {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    StrictAntiOn (logInnerFunctionH k c) (Ioc 0 (optimalPowerStar k c)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (optimalPowerStar k c))
    ((continuousOn_logInnerFunctionH hk hc.le).mono Ioc_subset_Ioi_self) fun ω hω ↦ ?_
  rw [interior_Ioc] at hω; rw [deriv_logInnerFunctionH_eq_criticalAuxPsi hk hc.le hω.1]
  have hpsi_neg : criticalAuxPsi k c ω < 0 := by
    rw [← criticalAuxPsi_optimalPowerStar hk hc]
    exact strictMonoOn_criticalAuxPsi hk c hω.1.le (optimalPowerStar_pos hk hc).le hω.2
  exact div_neg_of_neg_of_pos hpsi_neg
    (mul_pos (mul_pos (by norm_num) hω.1) (two_rpow_sub_one_pos hk hc.le hω.1))

/-- On $[\omega^*, \infty)$, $z(\omega) = \log(h(\omega))$ is strictly increasing. -/
theorem strictMonoOn_logInnerFunctionH_Ici {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    StrictMonoOn (logInnerFunctionH k c) (Ici (optimalPowerStar k c)) := by
  have hstar : 0 < optimalPowerStar k c := optimalPowerStar_pos hk hc
  refine strictMonoOn_of_deriv_pos (convex_Ici (optimalPowerStar k c))
    ((continuousOn_logInnerFunctionH hk hc.le).mono fun _ hω ↦ hstar.trans_le hω) fun ω hω ↦ ?_
  rw [interior_Ici] at hω
  have hω_pos : 0 < ω := hstar.trans hω
  rw [deriv_logInnerFunctionH_eq_criticalAuxPsi hk hc.le hω_pos]
  have hpsi_pos : 0 < criticalAuxPsi k c ω := by
    rw [← criticalAuxPsi_optimalPowerStar hk hc]
    exact strictMonoOn_criticalAuxPsi hk c hstar.le hω_pos.le hω
  exact div_pos hpsi_pos
    (mul_pos (mul_pos (by norm_num) hω_pos) (two_rpow_sub_one_pos hk hc.le hω_pos))

/-- On $(0, \omega^*]$, the composite outage objective $f(\omega)$ is strictly decreasing. -/
theorem strictAntiOn_objectiveFunctionF_Ioc {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) :
    StrictAntiOn (objectiveFunctionF φ r k c) (Ioc 0 (optimalPowerStar k c)) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hh : innerFunctionH k c ω₂ < innerFunctionH k c ω₁ := by
    rw [← exp_logInnerFunctionH hk hc.le hω₂.1, ← exp_logInnerFunctionH hk hc.le hω₁.1]
    exact Real.exp_strictMono (strictAntiOn_logInnerFunctionH_Ioc hk hc hω₁ hω₂ hlt)
  exact strictMonoOn_outerFunctionG hφ hr
    (innerFunctionH_nonneg k c ω₂) (innerFunctionH_nonneg k c ω₁) hh

/-- On $[\omega^*, \infty)$, the composite outage objective $f(\omega)$ is strictly increasing. -/
theorem strictMonoOn_objectiveFunctionF_Ici {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) :
    StrictMonoOn (objectiveFunctionF φ r k c) (Ici (optimalPowerStar k c)) := by
  have hstar : 0 < optimalPowerStar k c := optimalPowerStar_pos hk hc
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hh : innerFunctionH k c ω₁ < innerFunctionH k c ω₂ := by
    rw [← exp_logInnerFunctionH hk hc.le (hstar.trans_le hω₁),
      ← exp_logInnerFunctionH hk hc.le (hstar.trans_le hω₂)]
    exact Real.exp_strictMono (strictMonoOn_logInnerFunctionH_Ici hk hc hω₁ hω₂ hlt)
  exact strictMonoOn_outerFunctionG hφ hr
    (innerFunctionH_nonneg k c ω₁) (innerFunctionH_nonneg k c ω₂) hh

/-- Unconstrained global minimum of the outage objective on $(0, \infty)$:
$\omega^* = \mathrm{optimalPowerStar}\;k\;c$ is the unique global minimizer of $f$ on
$(0, \infty)$. -/
theorem isMinOn_and_unique_objectiveFunctionF_Ioi {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) :
    IsMinOn (objectiveFunctionF φ r k c) (Ioi 0) (optimalPowerStar k c) ∧
      ∀ ω ∈ Ioi (0 : ℝ), ω ≠ optimalPowerStar k c →
        objectiveFunctionF φ r k c (optimalPowerStar k c) < objectiveFunctionF φ r k c ω :=
  isMinOn_and_unique_of_isStrictPseudoconvexOn
    (isStrictPseudoconvexOn_objectiveFunctionF hφ hr hk hc.le)
    (optimalPowerStar_pos hk hc) (deriv_objectiveFunctionF_optimalPowerStar hφ hr hk hc)

/-- Existence and uniqueness of the global minimum of $f(\omega)$ over $(0, \infty)$. -/
theorem existsUnique_isMinOn_objectiveFunctionF_Ioi {φ r k c : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) :
    ∃! p₀ : ℝ, p₀ ∈ Ioi (0 : ℝ) ∧ IsMinOn (objectiveFunctionF φ r k c) (Ioi 0) p₀ := by
  obtain ⟨hmin, hstrict⟩ := isMinOn_and_unique_objectiveFunctionF_Ioi hφ hr hk hc
  refine ⟨optimalPowerStar k c, ⟨optimalPowerStar_pos hk hc, hmin⟩, fun p ⟨hp_pos, hp_min⟩ ↦ ?_⟩
  by_contra hne
  exact lt_irrefl _ ((hstrict p hp_pos hne).trans_le (hp_min (optimalPowerStar_pos hk hc)))

/-- Interior global minimum of the outage objective on the open power interval $(0, P_{\max})$
when $\omega^* < P_{\max}$. -/
theorem existsUnique_isMinOn_objectiveFunctionF_Ioo {φ r k c P_max : ℝ} (hφ : 0 < φ)
    (hr : 0 < r) (hk : 0 < k) (hc : 0 < c) (hP : optimalPowerStar k c < P_max) :
    ∃! p₀ : ℝ, p₀ ∈ Ioo 0 P_max ∧ IsMinOn (objectiveFunctionF φ r k c) (Ioo 0 P_max) p₀ := by
  obtain ⟨hmin_Ioi, hstrict⟩ := isMinOn_and_unique_objectiveFunctionF_Ioi hφ hr hk hc
  have hmem : optimalPowerStar k c ∈ Ioo 0 P_max := ⟨optimalPowerStar_pos hk hc, hP⟩
  refine ⟨optimalPowerStar k c, ⟨hmem, fun ω hω ↦ hmin_Ioi hω.1⟩, fun p ⟨hp_mem, hp_min⟩ ↦ ?_⟩
  by_contra hne
  exact lt_irrefl _ ((hstrict p hp_mem.1 hne).trans_le (hp_min hmem))

/-- Constrained global minimum of the outage objective on the feasible power interval
$(0, P_{\max}]$ for any $P_{\max} > 0$: $\min(\omega^*, P_{\max})$ is the unique global minimizer
of $f(\omega)$ on $(0, P_{\max}]$. -/
theorem isMinOn_and_unique_objectiveFunctionF_Ioc {φ r k c P_max : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) (hP : 0 < P_max) :
    min (optimalPowerStar k c) P_max ∈ Ioc 0 P_max ∧
      IsMinOn (objectiveFunctionF φ r k c) (Ioc 0 P_max) (min (optimalPowerStar k c) P_max) ∧
      ∀ ω ∈ Ioc 0 P_max, ω ≠ min (optimalPowerStar k c) P_max →
        objectiveFunctionF φ r k c (min (optimalPowerStar k c) P_max) <
          objectiveFunctionF φ r k c ω := by
  let p_opt : ℝ := min (optimalPowerStar k c) P_max
  have hmem : p_opt ∈ Ioc 0 P_max := ⟨lt_min (optimalPowerStar_pos hk hc) hP, min_le_right _ _⟩
  have hstrict : ∀ ω ∈ Ioc 0 P_max, ω ≠ p_opt →
      objectiveFunctionF φ r k c p_opt < objectiveFunctionF φ r k c ω := by
    intro ω hω hne
    rcases hne.lt_or_gt with hlt | hgt
    · exact strictAntiOn_objectiveFunctionF_Ioc hφ hr hk hc
        ⟨hω.1, hlt.le.trans (min_le_left _ _)⟩ ⟨hmem.1, min_le_left _ _⟩ hlt
    · have hp_eq : p_opt = optimalPowerStar k c := by
        apply min_eq_left; by_contra! hP_lt
        have : p_opt = P_max := min_eq_right hP_lt.le
        linarith [hω.2]
      rw [hp_eq] at hgt ⊢
      exact strictMonoOn_objectiveFunctionF_Ici hφ hr hk hc le_rfl hgt.le hgt
  refine ⟨hmem, fun ω hω ↦ ?_, hstrict⟩
  rcases eq_or_ne ω p_opt with rfl | hne
  · exact le_rfl
  · exact (hstrict ω hω hne).le

/-- Existence and uniqueness of the global minimum of $f(\omega)$ over $(0, P_{\max}]$. -/
theorem existsUnique_isMinOn_objectiveFunctionF_Ioc {φ r k c P_max : ℝ} (hφ : 0 < φ)
    (hr : 0 < r) (hk : 0 < k) (hc : 0 < c) (hP : 0 < P_max) :
    ∃! p₀ : ℝ, p₀ ∈ Ioc 0 P_max ∧ IsMinOn (objectiveFunctionF φ r k c) (Ioc 0 P_max) p₀ := by
  obtain ⟨hmem, hmin, hstrict⟩ := isMinOn_and_unique_objectiveFunctionF_Ioc hφ hr hk hc hP
  refine ⟨min (optimalPowerStar k c) P_max, ⟨hmem, hmin⟩, fun p ⟨hp_mem, hp_min⟩ ↦ ?_⟩
  by_contra hne
  exact lt_irrefl _ ((hstrict p hp_mem hne).trans_le (hp_min hmem))

/-- Sharpness of $\omega^* < P_{\max}$ on the open interval $(0, P_{\max})$: when
$0 < P_{\max} \le \omega^*$, $f(\omega)$ has no minimum on $(0, P_{\max})$. -/
theorem not_exists_isMinOn_objectiveFunctionF_Ioo_of_le {φ r k c P_max : ℝ} (hφ : 0 < φ)
    (hr : 0 < r) (hk : 0 < k) (hc : 0 < c) (hP : P_max ≤ optimalPowerStar k c) :
    ¬ ∃ p₀ ∈ Ioo 0 P_max, IsMinOn (objectiveFunctionF φ r k c) (Ioo 0 P_max) p₀ := by
  rintro ⟨p₀, hp₀, hmin⟩
  let p₁ : ℝ := (p₀ + P_max) / 2
  have hp₀_lt_p₁ : p₀ < p₁ := by dsimp [p₁]; linarith [hp₀.2]
  have hp₁_mem : p₁ ∈ Ioo 0 P_max := by
    dsimp [p₁]; exact ⟨by linarith [hp₀.1, hp₀.2], by linarith [hp₀.2]⟩
  have hlt : objectiveFunctionF φ r k c p₁ < objectiveFunctionF φ r k c p₀ :=
    strictAntiOn_objectiveFunctionF_Ioc hφ hr hk hc
      ⟨hp₀.1, hp₀.2.le.trans hP⟩ ⟨hp₁_mem.1, hp₁_mem.2.le.trans hP⟩ hp₀_lt_p₁
  exact lt_irrefl _ (hlt.trans_le (hmin hp₁_mem))

/-! ### KKT optimality characterization and zero static-power sharpness -/

private theorem deriv_objectiveFunctionF_neg_iff {φ r k c ω : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    deriv (objectiveFunctionF φ r k c) ω < 0 ↔ ω < optimalPowerStar k c := by
  have hpos_gh :
      0 < deriv (outerFunctionG φ r) (innerFunctionH k c ω) * innerFunctionH k c ω :=
    mul_pos (deriv_outerFunctionG_pos hφ hr (innerFunctionH_pos hk hc.le hω))
      (innerFunctionH_pos hk hc.le hω)
  have hden : 0 < 2 * ω * ((2 : ℝ) ^ (k * (ω + c)) - 1) :=
    mul_pos (mul_pos (by norm_num) hω) (two_rpow_sub_one_pos hk hc.le hω)
  rw [deriv_objectiveFunctionF hφ hr hk hc.le hω,
    deriv_logInnerFunctionH_eq_criticalAuxPsi hk hc.le hω, ← mul_assoc]
  constructor
  · intro hneg
    by_contra! hle
    have hpsi_nonneg : 0 ≤ criticalAuxPsi k c ω := by
      have hmono := (strictMonoOn_criticalAuxPsi hk c).monotoneOn
        (optimalPowerStar_pos hk hc).le hω.le hle
      rwa [criticalAuxPsi_optimalPowerStar hk hc] at hmono
    have hnonneg :
        0 ≤ deriv (outerFunctionG φ r) (innerFunctionH k c ω) * innerFunctionH k c ω *
          (criticalAuxPsi k c ω / (2 * ω * ((2 : ℝ) ^ (k * (ω + c)) - 1))) :=
      mul_nonneg hpos_gh.le (div_nonneg hpsi_nonneg hden.le)
    linarith
  · intro hlt
    have hpsi_neg : criticalAuxPsi k c ω < 0 := by
      rw [← criticalAuxPsi_optimalPowerStar hk hc]
      exact strictMonoOn_criticalAuxPsi hk c hω.le (optimalPowerStar_pos hk hc).le hlt
    exact mul_neg_of_pos_of_neg hpos_gh (div_neg_of_neg_of_pos hpsi_neg hden)

/-- Karush–Kuhn–Tucker optimality characterization for the power-constrained minimization of
$f(\omega)$ over $(0, P_{\max}]$ with inequality constraint $p - P_{\max} \le 0$: a feasible
transmit power $p \in (0, P_{\max}]$ satisfies the KKT conditions with multiplier $\mu \ge 0$ if
and only if $p = \min(\omega^*, P_{\max})$. -/
theorem kkt_objectiveFunctionF_iff {φ r k c P_max p : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hk : 0 < k)
    (hc : 0 < c) (hP : 0 < P_max) (hp : p ∈ Ioc 0 P_max) :
    (∃ μ : ℝ, 0 ≤ μ ∧ deriv (objectiveFunctionF φ r k c) p + μ = 0 ∧
        μ * (p - P_max) = 0) ↔
      p = min (optimalPowerStar k c) P_max := by
  constructor
  · rintro ⟨μ, hμ, hstat, hcs⟩
    rcases hμ.eq_or_lt with rfl | hμ_pos
    · rw [add_zero] at hstat
      have hp_eq : p = optimalPowerStar k c :=
        (deriv_objectiveFunctionF_eq_zero_iff hφ hr hk hc hp.1).mp hstat
      rw [hp_eq] at hp ⊢
      exact (min_eq_left hp.2).symm
    · have hp_eq : p = P_max := sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_left hμ_pos.ne')
      rw [hp_eq] at hstat ⊢
      have hderiv_neg : deriv (objectiveFunctionF φ r k c) P_max < 0 := by linarith
      have hlt : P_max < optimalPowerStar k c :=
        (deriv_objectiveFunctionF_neg_iff hφ hr hk hc hP).mp hderiv_neg
      exact (min_eq_right hlt.le).symm
  · intro hp_eq
    rcases le_or_gt (optimalPowerStar k c) P_max with hle | hgt
    · have hp_star : p = optimalPowerStar k c := hp_eq.trans (min_eq_left hle)
      refine ⟨0, le_rfl, ?_, zero_mul _⟩
      rw [hp_star, deriv_objectiveFunctionF_optimalPowerStar hφ hr hk hc, add_zero]
    · have hp_max : p = P_max := hp_eq.trans (min_eq_right hgt.le)
      have hderiv_neg : deriv (objectiveFunctionF φ r k c) P_max < 0 :=
        (deriv_objectiveFunctionF_neg_iff hφ hr hk hc hP).mpr hgt
      refine ⟨-deriv (objectiveFunctionF φ r k c) P_max, by linarith, ?_, ?_⟩
      · rw [hp_max, add_neg_cancel]
      · rw [hp_max, sub_self, mul_zero]

/-- When static circuit and IRS power vanishes ($c = 0$), the outage objective
$f(\omega) = g(h(\omega))$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_objectiveFunctionF_zero_static {φ r k : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hk : 0 < k) : StrictMonoOn (objectiveFunctionF φ r k 0) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (differentiableOn_objectiveFunctionF hφ hr hk le_rfl).continuousOn fun ω hω ↦ ?_
  rw [interior_Ioi] at hω
  rw [deriv_objectiveFunctionF hφ hr hk le_rfl hω,
    deriv_logInnerFunctionH_eq_criticalAuxPsi hk le_rfl hω]
  have hpsi0 : criticalAuxPsi k 0 0 = 0 := by simp [criticalAuxPsi]
  have hpsi_pos : 0 < criticalAuxPsi k 0 ω :=
    lt_of_eq_of_lt hpsi0.symm (strictMonoOn_criticalAuxPsi hk 0 le_rfl hω.le hω)
  exact mul_pos (deriv_outerFunctionG_pos hφ hr (innerFunctionH_pos hk le_rfl hω))
    (mul_pos (innerFunctionH_pos hk le_rfl hω)
      (div_pos hpsi_pos
        (mul_pos (mul_pos (by norm_num) hω) (two_rpow_sub_one_pos hk le_rfl hω))))

/-- Sharpness of $c > 0$: when $c = 0$, the outage objective $f(\omega)$ attains no minimum on
$(0, P_{\max}]$ for any $P_{\max} > 0$. -/
theorem not_exists_isMinOn_objectiveFunctionF_Ioc_zero_static {φ r k P_max : ℝ} (hφ : 0 < φ)
    (hr : 0 < r) (hk : 0 < k) (hP : 0 < P_max) :
    ¬ ∃ p₀ ∈ Ioc 0 P_max, IsMinOn (objectiveFunctionF φ r k 0) (Ioc 0 P_max) p₀ := by
  rintro ⟨p₀, hp₀, hmin⟩
  have hp_pos : 0 < min p₀ P_max := lt_min hp₀.1 hP
  let p₁ : ℝ := min p₀ P_max / 2
  have hp₁_pos : 0 < p₁ := half_pos hp_pos
  have hp₁_lt : p₁ < p₀ := by
    dsimp [p₁]
    linarith [min_le_left p₀ P_max, hp_pos]
  have hp₁_mem : p₁ ∈ Ioc 0 P_max :=
    ⟨hp₁_pos, by dsimp [p₁]; linarith [min_le_right p₀ P_max, hp_pos]⟩
  have hlt : objectiveFunctionF φ r k 0 p₁ < objectiveFunctionF φ r k 0 p₀ :=
    strictMonoOn_objectiveFunctionF_zero_static hφ hr hk hp₁_pos hp₀.1 hp₁_lt
  exact lt_irrefl _ (hlt.trans_le (hmin hp₁_mem))

end Papers.arxiv_2205_08242
end
