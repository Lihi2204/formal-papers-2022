module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09350.IntraPairConcavity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases

/-!
# Section III-C: Exact Horizontal Partial Derivatives of UAV Placement Objectives

Formalization of exact first-order horizontal partial derivatives with respect to $(x_0, y_0)$
for the beacon-to-UAV and UAV-to-user Euclidean distances $d_{PU}, d_{n,k}$, large-scale path
losses $\beta_{PU}, \beta_{n,k}$, ULA steering vectors $\mathbf{a}(\theta)$, harvested WPT power
$P_T$, beamformed gains $|h_{n,k}|^2$, and system energy efficiency $\Xi_{\mathrm{EE}}(x_0, y_0)$
(`arXiv:2204.09350v1`, Section III-C).

## Main declarations

* `Papers.arxiv_2204_09350.altitude_lt_distUser_of_nonpos`: vertical clearance guard
  $h < d_{n,k}(x_0, y_0)$ for ground users with $z_{n,k} \le 0$ away from $(x_{n,k}, y_{n,k})$.
* `Papers.arxiv_2204_09350.hasDerivAt_distPB_x`, `Papers.arxiv_2204_09350.hasDerivAt_distPB_y`,
  `Papers.arxiv_2204_09350.hasDerivAt_distUser_x`,
  `Papers.arxiv_2204_09350.hasDerivAt_distUser_y`: exact partial derivatives of 3D Euclidean
  distances $d_{PU}$ and $d_{n,k}$.
* `Papers.arxiv_2204_09350.hasDerivAt_pathLossPB_x`,
  `Papers.arxiv_2204_09350.hasDerivAt_pathLossPB_y`,
  `Papers.arxiv_2204_09350.hasDerivAt_pathLossUser_x`,
  `Papers.arxiv_2204_09350.hasDerivAt_pathLossUser_y`: exact partial derivatives of large-scale
  path losses $\beta_{PU}$ and $\beta_{n,k}$.
* `Papers.arxiv_2204_09350.hasDerivAt_energyEfficiency_x`,
  `Papers.arxiv_2204_09350.hasDerivAt_energyEfficiency_y`,
  `Papers.arxiv_2204_09350.hasDerivAt_energyEfficiency_x_of_one_antenna`,
  `Papers.arxiv_2204_09350.hasDerivAt_energyEfficiency_y_of_one_antenna`: exact partial
  derivatives of $\Xi_{\mathrm{EE}}(x_0, y_0)$ for general $M$-element ULAs and for single-antenna
  ($M = 1$) UAVs.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-C (`ll. 756–794`, `eqn_long1`, `eqn_long2`): exact partial derivatives of
    distances, path losses, array factors, harvested power, and $\Xi_{\mathrm{EE}}(x_0, y_0)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section DistanceAndPathLossDerivatives

private lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ Real.sqrt_eq_rpow y)
  refine h.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow]
  ring

private lemma distPB_eq_sqrt (net : NomaNetwork) (x₀ y₀ : ℝ) :
    distPB net x₀ y₀ =
      Real.sqrt ((x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 + net.altitude ^ 2) := by
  rw [← Real.sqrt_sq (distPB_pos net x₀ y₀).le, distPB_sq_eq]

private lemma distUser_eq_sqrt (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) :
    distUser net x₀ y₀ n k =
      Real.sqrt ((x₀ - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 +
        (net.altitude - net.userPos n k 2) ^ 2) := by
  rw [distUser_apply, ← Real.sqrt_sq (norm_nonneg _), ← distUser_apply, distUser_sq_eq]

/-- Ground-user elevation helper: if $\mathrm{User}_{n,k}$ has elevation $z_{n,k} \le 0$ and
$(x_0, y_0) \neq (x_{n,k}, y_{n,k})$, then $h < d_{n,k}(x_0, y_0)$. -/
theorem altitude_lt_distUser_of_nonpos (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) (hz : net.userPos n k 2 ≤ 0)
    (hne : (x₀, y₀) ≠ (net.userPos n k 0, net.userPos n k 1)) :
    net.altitude < distUser net x₀ y₀ n k := by
  have hxy : 0 < (x₀ - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 := by
    by_contra! hle
    have hx0 : x₀ - net.userPos n k 0 = 0 := by
      nlinarith [sq_nonneg (x₀ - net.userPos n k 0), sq_nonneg (y₀ - net.userPos n k 1)]
    have hy0 : y₀ - net.userPos n k 1 = 0 := by
      nlinarith [sq_nonneg (x₀ - net.userPos n k 0), sq_nonneg (y₀ - net.userPos n k 1)]
    exact hne (Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0))
  have halt_sq : net.altitude ^ 2 ≤ (net.altitude - net.userPos n k 2) ^ 2 := by
    nlinarith [net.altitude_pos]
  have hd_sq : net.altitude ^ 2 < distUser net x₀ y₀ n k ^ 2 := by
    rw [distUser_sq_eq]
    linarith
  nlinarith [norm_nonneg (uavPos net x₀ y₀ - net.userPos n k), distUser_apply net x₀ y₀ n k]

/-- Exact $x_0$-partial derivative of the UAV-to-beacon distance $d_{PU}(x_0, y_0)$. -/
theorem hasDerivAt_distPB_x (net : NomaNetwork) (x₀ y₀ : ℝ) :
    HasDerivAt (fun x ↦ distPB net x y₀) ((x₀ - net.beaconX) / distPB net x₀ y₀) x₀ := by
  have hrad_pos : 0 < (x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 + net.altitude ^ 2 := by
    have halt : 0 < net.altitude ^ 2 := sq_pos_of_pos net.altitude_pos
    positivity
  have hinner : HasDerivAt
      (fun x ↦ (x - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 + net.altitude ^ 2)
      (2 * (x₀ - net.beaconX)) x₀ := by
    have hsub : HasDerivAt (fun x ↦ x - net.beaconX) 1 x₀ := (hasDerivAt_id x₀).sub_const _
    have hsq : HasDerivAt (fun x ↦ (x - net.beaconX) ^ 2) (2 * (x₀ - net.beaconX)) x₀ := by
      refine ((hsub.fun_mul hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)).congr_deriv ?_
      ring
    exact (hsq.add_const _).add_const _
  have hcomp := (hasDerivAt_real_sqrt hrad_pos).comp x₀ hinner
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ distPB_eq_sqrt net x y₀)).congr_deriv ?_
  rw [← distPB_eq_sqrt]
  have hd : distPB net x₀ y₀ ≠ 0 := (distPB_pos net x₀ y₀).ne'
  field_simp

/-- Exact $y_0$-partial derivative of the UAV-to-beacon distance $d_{PU}(x_0, y_0)$. -/
theorem hasDerivAt_distPB_y (net : NomaNetwork) (x₀ y₀ : ℝ) :
    HasDerivAt (fun y ↦ distPB net x₀ y) ((y₀ - net.beaconY) / distPB net x₀ y₀) y₀ := by
  have hrad_pos : 0 < (x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 + net.altitude ^ 2 := by
    have halt : 0 < net.altitude ^ 2 := sq_pos_of_pos net.altitude_pos
    positivity
  have hinner : HasDerivAt
      (fun y ↦ (x₀ - net.beaconX) ^ 2 + (y - net.beaconY) ^ 2 + net.altitude ^ 2)
      (2 * (y₀ - net.beaconY)) y₀ := by
    have hsub : HasDerivAt (fun y ↦ y - net.beaconY) 1 y₀ := (hasDerivAt_id y₀).sub_const _
    have hsq : HasDerivAt (fun y ↦ (y - net.beaconY) ^ 2) (2 * (y₀ - net.beaconY)) y₀ := by
      refine ((hsub.fun_mul hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)).congr_deriv ?_
      ring
    exact ((hsq.const_add _).add_const _)
  have hcomp := (hasDerivAt_real_sqrt hrad_pos).comp y₀ hinner
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ distPB_eq_sqrt net x₀ y)).congr_deriv ?_
  rw [← distPB_eq_sqrt]
  have hd : distPB net x₀ y₀ ≠ 0 := (distPB_pos net x₀ y₀).ne'
  field_simp

/-- Exact $x_0$-partial derivative of the UAV-to-user distance $d_{n,k}(x_0, y_0)$ whenever
$0 < d_{n,k}(x_0, y_0)$. -/
theorem hasDerivAt_distUser_x (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) (hd : 0 < distUser net x₀ y₀ n k) :
    HasDerivAt (fun x ↦ distUser net x y₀ n k)
      ((x₀ - net.userPos n k 0) / distUser net x₀ y₀ n k) x₀ := by
  have hrad_pos : 0 < (x₀ - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 +
      (net.altitude - net.userPos n k 2) ^ 2 := by
    rw [← distUser_sq_eq]
    exact sq_pos_of_pos hd
  have hinner : HasDerivAt
      (fun x ↦ (x - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 +
        (net.altitude - net.userPos n k 2) ^ 2)
      (2 * (x₀ - net.userPos n k 0)) x₀ := by
    have hsub : HasDerivAt (fun x ↦ x - net.userPos n k 0) 1 x₀ := (hasDerivAt_id x₀).sub_const _
    have hsq : HasDerivAt (fun x ↦ (x - net.userPos n k 0) ^ 2)
        (2 * (x₀ - net.userPos n k 0)) x₀ := by
      refine ((hsub.fun_mul hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)).congr_deriv ?_
      ring
    exact (hsq.add_const _).add_const _
  have hcomp := (hasDerivAt_real_sqrt hrad_pos).comp x₀ hinner
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ distUser_eq_sqrt net x y₀ n k)).congr_deriv ?_
  dsimp only
  rw [← distUser_eq_sqrt]
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hd.ne'
  field_simp

/-- Exact $y_0$-partial derivative of the UAV-to-user distance $d_{n,k}(x_0, y_0)$ whenever
$0 < d_{n,k}(x_0, y_0)$. -/
theorem hasDerivAt_distUser_y (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) (hd : 0 < distUser net x₀ y₀ n k) :
    HasDerivAt (fun y ↦ distUser net x₀ y n k)
      ((y₀ - net.userPos n k 1) / distUser net x₀ y₀ n k) y₀ := by
  have hrad_pos : 0 < (x₀ - net.userPos n k 0) ^ 2 + (y₀ - net.userPos n k 1) ^ 2 +
      (net.altitude - net.userPos n k 2) ^ 2 := by
    rw [← distUser_sq_eq]
    exact sq_pos_of_pos hd
  have hinner : HasDerivAt
      (fun y ↦ (x₀ - net.userPos n k 0) ^ 2 + (y - net.userPos n k 1) ^ 2 +
        (net.altitude - net.userPos n k 2) ^ 2)
      (2 * (y₀ - net.userPos n k 1)) y₀ := by
    have hsub : HasDerivAt (fun y ↦ y - net.userPos n k 1) 1 y₀ := (hasDerivAt_id y₀).sub_const _
    have hsq : HasDerivAt (fun y ↦ (y - net.userPos n k 1) ^ 2)
        (2 * (y₀ - net.userPos n k 1)) y₀ := by
      refine ((hsub.fun_mul hsub).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)).congr_deriv ?_
      ring
    exact ((hsq.const_add _).add_const _)
  have hcomp := (hasDerivAt_real_sqrt hrad_pos).comp y₀ hinner
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ distUser_eq_sqrt net x₀ y n k)).congr_deriv ?_
  dsimp only
  rw [← distUser_eq_sqrt]
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hd.ne'
  field_simp

/-- Exact $x_0$-partial derivative of the beacon-to-UAV path loss $\beta_{PU}(x_0, y_0)$:
$$\frac{\partial \beta_{PU}}{\partial x_0} =
-\beta \beta_0 (x_0 - x_b) d_{PU}^{-\beta - 2}.$$ -/
theorem hasDerivAt_pathLossPB_x (net : NomaNetwork) (x₀ y₀ : ℝ) :
    HasDerivAt (fun x ↦ pathLossPB net x y₀)
      (-net.pathLossExp * net.refPathLoss * (x₀ - net.beaconX) *
        (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)) x₀ := by
  have hdpos : 0 < distPB net x₀ y₀ := distPB_pos net x₀ y₀
  have hrpow := ((hasDerivAt_distPB_x net x₀ y₀).rpow_const
    (p := -net.pathLossExp) (Or.inl hdpos.ne')).const_mul net.refPathLoss
  refine (hrpow.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (pathLossPB_apply net x y₀).symm)).congr_deriv ?_
  have hpow : distPB net x₀ y₀ ^ (-net.pathLossExp - 1) =
      distPB net x₀ y₀ ^ (-net.pathLossExp - 2) * distPB net x₀ y₀ := by
    rw [← Real.rpow_add_one hdpos.ne']
    ring_nf
  rw [hpow]
  have hdne : distPB net x₀ y₀ ≠ 0 := hdpos.ne'
  field_simp

/-- Exact $y_0$-partial derivative of the beacon-to-UAV path loss $\beta_{PU}(x_0, y_0)$:
$$\frac{\partial \beta_{PU}}{\partial y_0} =
-\beta \beta_0 (y_0 - y_b) d_{PU}^{-\beta - 2}.$$ -/
theorem hasDerivAt_pathLossPB_y (net : NomaNetwork) (x₀ y₀ : ℝ) :
    HasDerivAt (fun y ↦ pathLossPB net x₀ y)
      (-net.pathLossExp * net.refPathLoss * (y₀ - net.beaconY) *
        (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)) y₀ := by
  have hdpos : 0 < distPB net x₀ y₀ := distPB_pos net x₀ y₀
  have hrpow := ((hasDerivAt_distPB_y net x₀ y₀).rpow_const
    (p := -net.pathLossExp) (Or.inl hdpos.ne')).const_mul net.refPathLoss
  refine (hrpow.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (pathLossPB_apply net x₀ y).symm)).congr_deriv ?_
  have hpow : distPB net x₀ y₀ ^ (-net.pathLossExp - 1) =
      distPB net x₀ y₀ ^ (-net.pathLossExp - 2) * distPB net x₀ y₀ := by
    rw [← Real.rpow_add_one hdpos.ne']
    ring_nf
  rw [hpow]
  have hdne : distPB net x₀ y₀ ≠ 0 := hdpos.ne'
  field_simp

/-- Exact $x_0$-partial derivative of the UAV-to-user path loss $\beta_{n,k}(x_0, y_0)$:
$$\frac{\partial \beta_{n,k}}{\partial x_0} =
-\beta \beta_0 (x_0 - x_{n,k}) d_{n,k}^{-\beta - 2}.$$ -/
theorem hasDerivAt_pathLossUser_x (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) (hd : 0 < distUser net x₀ y₀ n k) :
    HasDerivAt (fun x ↦ pathLossUser net x y₀ n k)
      (-net.pathLossExp * net.refPathLoss * (x₀ - net.userPos n k 0) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2)) x₀ := by
  have hrpow := ((hasDerivAt_distUser_x net x₀ y₀ n k hd).rpow_const
    (p := -net.pathLossExp) (Or.inl hd.ne')).const_mul net.refPathLoss
  refine (hrpow.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (pathLossUser_apply net x y₀ n k).symm)).congr_deriv ?_
  have hpow : distUser net x₀ y₀ n k ^ (-net.pathLossExp - 1) =
      distUser net x₀ y₀ n k ^ (-net.pathLossExp - 2) * distUser net x₀ y₀ n k := by
    rw [← Real.rpow_add_one hd.ne']
    ring_nf
  rw [hpow]
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hd.ne'
  field_simp

/-- Exact $y_0$-partial derivative of the UAV-to-user path loss $\beta_{n,k}(x_0, y_0)$:
$$\frac{\partial \beta_{n,k}}{\partial y_0} =
-\beta \beta_0 (y_0 - y_{n,k}) d_{n,k}^{-\beta - 2}.$$ -/
theorem hasDerivAt_pathLossUser_y (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2) (hd : 0 < distUser net x₀ y₀ n k) :
    HasDerivAt (fun y ↦ pathLossUser net x₀ y n k)
      (-net.pathLossExp * net.refPathLoss * (y₀ - net.userPos n k 1) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2)) y₀ := by
  have hrpow := ((hasDerivAt_distUser_y net x₀ y₀ n k hd).rpow_const
    (p := -net.pathLossExp) (Or.inl hd.ne')).const_mul net.refPathLoss
  refine (hrpow.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (pathLossUser_apply net x₀ y n k).symm)).congr_deriv ?_
  have hpow : distUser net x₀ y₀ n k ^ (-net.pathLossExp - 1) =
      distUser net x₀ y₀ n k ^ (-net.pathLossExp - 2) * distUser net x₀ y₀ n k := by
    rw [← Real.rpow_add_one hd.ne']
    ring_nf
  rw [hpow]
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hd.ne'
  field_simp

end DistanceAndPathLossDerivatives

section EnergyEfficiencyDerivatives

private lemma hasDerivAt_ulaSteeringVec_apply (M : ℕ) (d lam θ : ℝ) (m : Fin M) :
    HasDerivAt (fun t : ℝ ↦ ulaSteeringVec M d lam t m)
      (ulaSteeringVec M d lam θ m *
        (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.sin θ) : ℝ) : ℂ)))
      θ := by
  let c : ℝ := 2 * Real.pi * ((m : ℕ) : ℝ) * d / lam
  have hcos : HasDerivAt (fun t : ℝ ↦ c * Real.cos t) (-c * Real.sin θ) θ := by
    simpa [c] using (Real.hasDerivAt_cos θ).const_mul c
  have hreal : HasDerivAt (fun t : ℝ ↦ ((c * Real.cos t : ℝ) : ℂ))
      (((-(2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.sin θ) : ℝ) : ℂ)) θ := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp θ hcos.hasFDerivAt).hasDerivAt
    refine h.congr_deriv ?_
    change Complex.ofRealCLM ((1 : ℝ) • (-c * Real.sin θ)) = _
    rw [one_smul]
    simp only [Complex.ofRealCLM_apply, c]
    ring_nf
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((c * Real.cos t : ℝ) : ℂ))
      (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.sin θ) : ℝ) : ℂ)) θ :=
    hreal.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * Real.cos t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((c * Real.cos θ : ℝ) : ℂ)) *
        (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.sin θ) : ℝ) : ℂ))) θ :=
    (Complex.hasDerivAt_exp _).comp θ harg
  have hfull := hexp.const_mul ((1 / Real.sqrt M : ℝ) : ℂ)
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (ulaSteeringVec_apply M d lam t m).symm)).congr_deriv ?_
  rw [ulaSteeringVec_apply]
  ring

private lemma hasDerivAt_aodPB_x (net : NomaNetwork) (x₀ y₀ : ℝ)
    (hne : (x₀, y₀) ≠ (net.beaconX, net.beaconY)) :
    HasDerivAt (fun x ↦ aodPB net x y₀)
      ((-net.altitude * (x₀ - net.beaconX) / distPB net x₀ y₀ ^ 3) /
        Real.sqrt (1 - (net.altitude / distPB net x₀ y₀) ^ 2)) x₀ := by
  have hdpos : 0 < distPB net x₀ y₀ := distPB_pos net x₀ y₀
  have hdne : distPB net x₀ y₀ ≠ 0 := hdpos.ne'
  have hsq_gt : net.altitude ^ 2 < distPB net x₀ y₀ ^ 2 := by
    rw [distPB_sq_eq]
    have hxy : 0 < (x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 := by
      by_contra! hle
      have hx0 : x₀ - net.beaconX = 0 := by
        nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]
      have hy0 : y₀ - net.beaconY = 0 := by
        nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]
      exact hne (Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0))
    linarith
  have hlt1 : net.altitude / distPB net x₀ y₀ < 1 := by
    rw [div_lt_one hdpos]
    nlinarith [net.altitude_pos]
  have hgt_neg1 : -1 < net.altitude / distPB net x₀ y₀ := by
    have hpos : 0 < net.altitude / distPB net x₀ y₀ := div_pos net.altitude_pos hdpos
    linarith
  have hratio : HasDerivAt (fun x ↦ net.altitude / distPB net x y₀)
      (-net.altitude * (x₀ - net.beaconX) / distPB net x₀ y₀ ^ 3) x₀ := by
    have h := (hasDerivAt_distPB_x net x₀ y₀).inv hdne |>.const_mul net.altitude
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp
  have harcsin := (Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp x₀ hratio
  refine (harcsin.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (aodPB_apply net x y₀).symm)).congr_deriv ?_
  ring

private lemma hasDerivAt_aodPB_y (net : NomaNetwork) (x₀ y₀ : ℝ)
    (hne : (x₀, y₀) ≠ (net.beaconX, net.beaconY)) :
    HasDerivAt (fun y ↦ aodPB net x₀ y)
      ((-net.altitude * (y₀ - net.beaconY) / distPB net x₀ y₀ ^ 3) /
        Real.sqrt (1 - (net.altitude / distPB net x₀ y₀) ^ 2)) y₀ := by
  have hdpos : 0 < distPB net x₀ y₀ := distPB_pos net x₀ y₀
  have hdne : distPB net x₀ y₀ ≠ 0 := hdpos.ne'
  have hsq_gt : net.altitude ^ 2 < distPB net x₀ y₀ ^ 2 := by
    rw [distPB_sq_eq]
    have hxy : 0 < (x₀ - net.beaconX) ^ 2 + (y₀ - net.beaconY) ^ 2 := by
      by_contra! hle
      have hx0 : x₀ - net.beaconX = 0 := by
        nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]
      have hy0 : y₀ - net.beaconY = 0 := by
        nlinarith [sq_nonneg (x₀ - net.beaconX), sq_nonneg (y₀ - net.beaconY)]
      exact hne (Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0))
    linarith
  have hlt1 : net.altitude / distPB net x₀ y₀ < 1 := by
    rw [div_lt_one hdpos]
    nlinarith [net.altitude_pos]
  have hgt_neg1 : -1 < net.altitude / distPB net x₀ y₀ := by
    have hpos : 0 < net.altitude / distPB net x₀ y₀ := div_pos net.altitude_pos hdpos
    linarith
  have hratio : HasDerivAt (fun y ↦ net.altitude / distPB net x₀ y)
      (-net.altitude * (y₀ - net.beaconY) / distPB net x₀ y₀ ^ 3) y₀ := by
    have h := (hasDerivAt_distPB_y net x₀ y₀).inv hdne |>.const_mul net.altitude
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp
  have harcsin := (Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp y₀ hratio
  refine (harcsin.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (aodPB_apply net x₀ y).symm)).congr_deriv ?_
  ring

private lemma hasDerivAt_aodUser_x (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2)
    (hd : net.altitude < distUser net x₀ y₀ n k) :
    HasDerivAt (fun x ↦ aodUser net x y₀ n k)
      ((-net.altitude * (x₀ - net.userPos n k 0) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2)) x₀ := by
  have hdpos : 0 < distUser net x₀ y₀ n k := lt_trans net.altitude_pos hd
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hdpos.ne'
  have hlt1 : net.altitude / distUser net x₀ y₀ n k < 1 := (div_lt_one hdpos).mpr hd
  have hgt_neg1 : -1 < net.altitude / distUser net x₀ y₀ n k := by
    have hpos : 0 < net.altitude / distUser net x₀ y₀ n k := div_pos net.altitude_pos hdpos
    linarith
  have hratio : HasDerivAt (fun x ↦ net.altitude / distUser net x y₀ n k)
      (-net.altitude * (x₀ - net.userPos n k 0) / distUser net x₀ y₀ n k ^ 3) x₀ := by
    have h := (hasDerivAt_distUser_x net x₀ y₀ n k hdpos).inv hdne |>.const_mul net.altitude
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp
  have harcsin := (Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp x₀ hratio
  refine (harcsin.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (aodUser_apply net x y₀ n k).symm)).congr_deriv ?_
  ring

private lemma hasDerivAt_aodUser_y (net : NomaNetwork) (x₀ y₀ : ℝ)
    (n : Fin net.numPairs) (k : Fin 2)
    (hd : net.altitude < distUser net x₀ y₀ n k) :
    HasDerivAt (fun y ↦ aodUser net x₀ y n k)
      ((-net.altitude * (y₀ - net.userPos n k 1) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2)) y₀ := by
  have hdpos : 0 < distUser net x₀ y₀ n k := lt_trans net.altitude_pos hd
  have hdne : distUser net x₀ y₀ n k ≠ 0 := hdpos.ne'
  have hlt1 : net.altitude / distUser net x₀ y₀ n k < 1 := (div_lt_one hdpos).mpr hd
  have hgt_neg1 : -1 < net.altitude / distUser net x₀ y₀ n k := by
    have hpos : 0 < net.altitude / distUser net x₀ y₀ n k := div_pos net.altitude_pos hdpos
    linarith
  have hratio : HasDerivAt (fun y ↦ net.altitude / distUser net x₀ y n k)
      (-net.altitude * (y₀ - net.userPos n k 1) / distUser net x₀ y₀ n k ^ 3) y₀ := by
    have h := (hasDerivAt_distUser_y net x₀ y₀ n k hdpos).inv hdne |>.const_mul net.altitude
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp
  have harcsin := (Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne).comp y₀ hratio
  refine (harcsin.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (aodUser_apply net x₀ y n k).symm)).congr_deriv ?_
  ring

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) :
    HasDerivAt (fun x ↦ star (f x)) (star f') x₀ := by
  have h := (Complex.conjCLE.hasFDerivAt.comp x₀ hf.hasFDerivAt).hasDerivAt
  exact h.congr_deriv (by
    change Complex.conjCLE ((1 : ℝ) • f') = star f'
    rw [one_smul]
    rfl)

private lemma hasDerivAt_complex_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) :
    HasDerivAt (fun x ↦ ‖f x‖ ^ 2) (2 * (star (f x₀) * f').re) x₀ := by
  have hconj : HasDerivAt (fun x ↦ star (f x)) (star f') x₀ := hasDerivAt_conj hf
  have hmul : HasDerivAt (fun x ↦ star (f x) * f x) (star (f x₀) * f' + star f' * f x₀) x₀ :=
    (hconj.fun_mul hf).congr_deriv (by ring)
  have hre : HasDerivAt (fun x ↦ (star (f x) * f x).re)
      (star (f x₀) * f' + star f' * f x₀).re x₀ := by
    have h := (Complex.reCLM.hasFDerivAt.comp x₀ hmul.hasFDerivAt).hasDerivAt
    exact h.congr_deriv (by
      change Complex.reCLM ((1 : ℝ) • (star (f x₀) * f' + star f' * f x₀)) = _
      rw [one_smul]
      rfl)
  refine (hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only
    have hstar : star (f x) = starRingEnd ℂ (f x) := rfl
    rw [hstar, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · have hconj_eq : star f' * f x₀ = star (star (f x₀) * f') := by
      rw [star_mul, star_star, mul_comm]
    rw [Complex.add_re, hconj_eq, Complex.star_def, Complex.conj_re]
    ring

/-- Closed-form product representation of `wptHarvestedPower` separating path loss and array
inner-product norm squared. -/
theorem wptHarvestedPower_eq_product (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    wptHarvestedPower net x₀ y₀ τ wPU =
      τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ *
        ‖∑ j : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodPB net x₀ y₀) j) * wPU j‖ ^ 2 *
        net.beaconPower * net.harvestEff / (net.cycleTime - τ) := by
  rw [wptHarvestedPower_apply]
  set a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)
  set s : ℂ := ∑ j : Fin net.numAntennas, star (a j) * wPU j
  set c : ℝ := Real.sqrt ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀)
  have hrx : ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
      EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 =
      (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ * ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin net.numAntennas,
        ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
          EuclideanSpace ℂ (Fin net.numAntennas)) i‖ ^ 2 =
          ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀ * ‖s‖ ^ 2) * ‖a i‖ ^ 2 := by
      intro i
      rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin net.numAntennas, wptChannelMatrix net x₀ y₀ i j * wPU j) =
          ((c : ℂ) * s) * a i := by
        simp only [wptChannelMatrix_apply, c, a, s]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (sq_nonneg _) (pathLossPB_pos net x₀ y₀).le)]
    simp_rw [hterm, ← Finset.mul_sum]
    have ha_norm : (∑ i : Fin net.numAntennas, ‖a i‖ ^ 2) = 1 := by
      simpa only [EuclideanSpace.norm_sq_eq] using
        sq_norm_ulaSteeringVec net.numAntennas_pos net.antennaSpacing net.wavelength
          (aodPB net x₀ y₀)
    rw [ha_norm, mul_one]
  rw [hrx]
  ring

/-- Closed-form product representation of `beamformedGain` separating path loss and array
inner-product norm squared. -/
theorem beamformedGain_eq_product (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2) :
    beamformedGain net x₀ y₀ q n k =
      (net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k *
        ‖∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodUser net x₀ y₀ n k) m) * q n m‖ ^ 2 := by
  rw [beamformedGain_apply]
  set a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodUser net x₀ y₀ n k)
  set s : ℂ := ∑ m : Fin net.numAntennas, star (a m) * q n m
  set c : ℝ := Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k)
  have hinner : inner ℂ (userChannelVec net x₀ y₀ n k) (q n) = (c : ℂ) * s := by
    rw [PiLp.inner_apply]
    simp only [s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [userChannelVec_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      ← RCLike.star_def]
    dsimp only [a, c]
    ring
  have hnonneg : 0 ≤ (net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k := by
    rw [pathLossUser_apply]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg net.refPathLoss_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hnonneg]

private lemma hasDerivAt_conj_mul {f : ℝ → ℂ} {f' : ℂ} {x₀ : ℝ} (c : ℂ)
    (hf : HasDerivAt f f' x₀) :
    HasDerivAt (fun x ↦ star (f x) * c) (star f' * c) x₀ :=
  (hasDerivAt_conj hf).mul_const c

private lemma hasDerivAt_wptHarvestedPower_general (net : NomaNetwork)
    (pathLoss : ℝ → ℝ) (pathLoss' : ℝ)
    (aod : ℝ → ℝ) (aod' : ℝ) (τ x₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (hpl : HasDerivAt pathLoss pathLoss' x₀)
    (haod : HasDerivAt aod aod' x₀) :
    let u := fun θ : ℝ ↦
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ j) * wPU j
    let u' :=
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aod x₀) j *
          (Complex.I * ((-(2 * Real.pi * ((j : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
            Real.sin (aod x₀)) : ℝ) : ℂ))) * wPU j
    HasDerivAt
      (fun x ↦ τ * (net.numAntennas : ℝ) ^ 2 * pathLoss x *
        ‖u (aod x)‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ))
      (τ * (net.numAntennas : ℝ) ^ 2 *
        (pathLoss' * ‖u (aod x₀)‖ ^ 2 + pathLoss x₀ * (2 * (star (u (aod x₀)) * (aod' • u')).re)) *
        net.beaconPower * net.harvestEff / (net.cycleTime - τ)) x₀ := by
  intro u u'
  have hu : HasDerivAt u u' (aod x₀) := by
    simpa only [u, u', Finset.sum_apply] using HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_conj_mul (wPU j)
        (hasDerivAt_ulaSteeringVec_apply net.numAntennas net.antennaSpacing net.wavelength
          (aod x₀) j)
  have hcomp : HasDerivAt (fun x ↦ u (aod x)) (aod' • u') x₀ :=
    HasDerivAt.scomp x₀ hu haod
  have hnorm := hasDerivAt_complex_norm_sq hcomp
  have hprod : HasDerivAt (fun x ↦ pathLoss x * ‖u (aod x)‖ ^ 2)
      (pathLoss' * ‖u (aod x₀)‖ ^ 2 + pathLoss x₀ * (2 * (star (u (aod x₀)) * (aod' • u')).re))
      x₀ := hpl.mul hnorm
  have hscale := ((hprod.const_mul (τ * (net.numAntennas : ℝ) ^ 2)).mul_const
    (net.beaconPower * net.harvestEff)).div_const (net.cycleTime - τ)
  refine (hscale.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; ring)).congr_deriv ?_
  ring

private lemma hasDerivAt_beamformedGain_general (net : NomaNetwork)
    (pathLoss : ℝ → ℝ) (pathLoss' : ℝ)
    (aod : ℝ → ℝ) (aod' : ℝ) (x₀ : ℝ)
    (qVec : EuclideanSpace ℂ (Fin net.numAntennas))
    (hpl : HasDerivAt pathLoss pathLoss' x₀)
    (haod : HasDerivAt aod aod' x₀) :
    let u := fun θ : ℝ ↦
      ∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m) * qVec m
    let u' :=
      ∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aod x₀) m *
          (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
            Real.sin (aod x₀)) : ℝ) : ℂ))) * qVec m
    HasDerivAt
      (fun x ↦ (net.numAntennas : ℝ) * pathLoss x * ‖u (aod x)‖ ^ 2)
      ((net.numAntennas : ℝ) *
        (pathLoss' * ‖u (aod x₀)‖ ^ 2 +
          pathLoss x₀ * (2 * (star (u (aod x₀)) * (aod' • u')).re))) x₀ := by
  intro u u'
  have hu : HasDerivAt u u' (aod x₀) := by
    simpa only [u, u', Finset.sum_apply] using HasDerivAt.fun_sum fun m _ ↦
      hasDerivAt_conj_mul (qVec m)
        (hasDerivAt_ulaSteeringVec_apply net.numAntennas net.antennaSpacing net.wavelength
          (aod x₀) m)
  have hcomp : HasDerivAt (fun x ↦ u (aod x)) (aod' • u') x₀ :=
    HasDerivAt.scomp x₀ hu haod
  have hnorm := hasDerivAt_complex_norm_sq hcomp
  have hprod : HasDerivAt (fun x ↦ pathLoss x * ‖u (aod x)‖ ^ 2)
      (pathLoss' * ‖u (aod x₀)‖ ^ 2 + pathLoss x₀ * (2 * (star (u (aod x₀)) * (aod' • u')).re))
      x₀ := hpl.mul hnorm
  exact (hprod.const_mul (net.numAntennas : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma hasDerivAt_pairRate_of_gain (B α₀ α₁ p g₀ g₀' g₁ g₁' x₀ : ℝ)
    (gain₀ gain₁ : ℝ → ℝ)
    (hg₀_nonneg : 0 ≤ gain₀ x₀) (hg₁_nonneg : 0 ≤ gain₁ x₀)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hp : 0 ≤ p)
    (h0 : HasDerivAt gain₀ g₀' x₀) (h1 : HasDerivAt gain₁ g₁' x₀)
    (hval₀ : gain₀ x₀ = g₀) (hval₁ : gain₁ x₀ = g₁) :
    let rCC' := B * (α₀ * p * g₀') / (Real.log 2 * (1 + α₀ * p * g₀))
    let rCE' := B * (α₁ * p * g₁') /
      (Real.log 2 * (1 + α₀ * p * g₁ + α₁ * p * g₁) * (1 + α₀ * p * g₁))
    HasDerivAt
      (fun x ↦ userRate B (α₀ * p * gain₀ x) +
        userRate B ((α₁ * p * gain₁ x) / (1 + α₀ * p * gain₁ x)))
      (rCC' + rCE') x₀ := by
  intro rCC' rCE'
  have hcc_arg : HasDerivAt (fun x ↦ 1 + α₀ * p * gain₀ x) (α₀ * p * g₀') x₀ := by
    simpa using (h0.const_mul (α₀ * p)).const_add 1
  have hcc_pos : 1 + α₀ * p * gain₀ x₀ ≠ 0 := by positivity
  have hcc_log : HasDerivAt (fun x ↦ Real.log (1 + α₀ * p * gain₀ x))
      ((α₀ * p * g₀') / (1 + α₀ * p * g₀)) x₀ := by
    have h := hcc_arg.log hcc_pos
    rwa [hval₀] at h
  have hcc_rate : HasDerivAt (fun x ↦ userRate B (α₀ * p * gain₀ x)) rCC' x₀ := by
    have h := (hcc_log.div_const (Real.log 2)).const_mul B
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      rw [userRate_apply, Real.logb])).congr_deriv ?_
    simp only [rCC']
    rw [div_div, mul_comm (1 + α₀ * p * g₀) (Real.log 2)]
    ring
  have hnum : HasDerivAt (fun x ↦ α₁ * p * gain₁ x) (α₁ * p * g₁') x₀ := h1.const_mul (α₁ * p)
  have hden : HasDerivAt (fun x ↦ 1 + α₀ * p * gain₁ x) (α₀ * p * g₁') x₀ := by
    simpa using (h1.const_mul (α₀ * p)).const_add 1
  have hden_pos : 0 < 1 + α₀ * p * gain₁ x₀ := by positivity
  have hden1 : 1 + α₀ * p * g₁ ≠ 0 := by rw [← hval₁]; exact hden_pos.ne'
  have hsinr : HasDerivAt (fun x ↦ (α₁ * p * gain₁ x) / (1 + α₀ * p * gain₁ x))
      ((α₁ * p * g₁') / (1 + α₀ * p * g₁) ^ 2) x₀ := by
    have h := hnum.div hden hden_pos.ne'
    refine h.congr_deriv ?_
    rw [hval₁]
    ring
  have hone_plus_sinr : HasDerivAt
      (fun x ↦ 1 + (α₁ * p * gain₁ x) / (1 + α₀ * p * gain₁ x))
      ((α₁ * p * g₁') / (1 + α₀ * p * g₁) ^ 2) x₀ :=
    hsinr.const_add 1
  have hone_plus_sinr_pos : 0 < 1 + (α₁ * p * gain₁ x₀) / (1 + α₀ * p * gain₁ x₀) := by
    positivity
  have hce_log : HasDerivAt
      (fun x ↦ Real.log (1 + (α₁ * p * gain₁ x) / (1 + α₀ * p * gain₁ x)))
      ((α₁ * p * g₁') / ((1 + α₀ * p * g₁ + α₁ * p * g₁) * (1 + α₀ * p * g₁))) x₀ := by
    have h := hone_plus_sinr.log hone_plus_sinr_pos.ne'
    refine h.congr_deriv ?_
    rw [hval₁, one_add_div hden1, sq, ← div_div, div_div_div_cancel_right₀ hden1,
      div_div, mul_comm (1 + α₀ * p * g₁)]
  have hce_rate : HasDerivAt
      (fun x ↦ userRate B ((α₁ * p * gain₁ x) / (1 + α₀ * p * gain₁ x))) rCE' x₀ := by
    have h := (hce_log.div_const (Real.log 2)).const_mul B
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      rw [userRate_apply, Real.logb])).congr_deriv ?_
    simp only [rCE']
    rw [div_div, mul_comm _ (Real.log 2)]
    ring
  exact hcc_rate.add hce_rate

/-- First-order directional derivative of system sum throughput $R_{\mathrm{sum}}$ induced by
directional derivatives `gain' n k` of the effective beamformed channel gains $|h_{n,k}|^2$. -/
noncomputable def sumThroughputDeriv (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (gain' : Fin net.numPairs → Fin 2 → ℝ) : ℝ :=
  (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
    (net.bandwidth * (α n 0 * p n * gain' n 0) /
        (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0)) +
      net.bandwidth * (α n 1 * p n * gain' n 1) /
        (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * p n * beamformedGain net x₀ y₀ q n 1) *
          (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1)))

/-- Definitional equation for `Papers.arxiv_2204_09350.sumThroughputDeriv`. -/
theorem sumThroughputDeriv_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (gain' : Fin net.numPairs → Fin 2 → ℝ) :
    sumThroughputDeriv net x₀ y₀ τ q p α gain' =
      (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
        (net.bandwidth * (α n 0 * p n * gain' n 0) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0)) +
          net.bandwidth * (α n 1 * p n * gain' n 1) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
                α n 1 * p n * beamformedGain net x₀ y₀ q n 1) *
              (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1))) :=
  rfl

@[simp, grind =]
theorem sumThroughputDeriv_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (gain' : Fin net.numPairs → Fin 2 → ℝ) :
    sumThroughputDeriv net x₀ y₀ τ q p α gain' =
      (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
        (net.bandwidth * (α n 0 * p n * gain' n 0) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0)) +
          net.bandwidth * (α n 1 * p n * gain' n 1) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
                α n 1 * p n * beamformedGain net x₀ y₀ q n 1) *
              (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1))) :=
  rfl

private lemma hasDerivAt_energyEfficiency_along
    (net : NomaNetwork) (τ : ℝ) (coord : ℝ → ℝ × ℝ) (t₀ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (wptFn : ℝ → ℝ) (wpt' : ℝ)
    (gainFn : Fin net.numPairs → Fin 2 → ℝ → ℝ) (gain' : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k)
    (hwpt_eq : ∀ t, wptFn t = wptHarvestedPower net (coord t).1 (coord t).2 τ wPU)
    (hgain_eq : ∀ n k t, gainFn n k t = beamformedGain net (coord t).1 (coord t).2 q n k)
    (hwpt_deriv : HasDerivAt wptFn wpt' t₀)
    (hgain_deriv : ∀ n k, HasDerivAt (gainFn n k) (gain' n k) t₀) :
    let x₀ := (coord t₀).1
    let y₀ := (coord t₀).2
    let rSum' := sumThroughputDeriv net x₀ y₀ τ q p α gain'
    let eSum' := wpt' * net.cycleTime
    let rSum := sumThroughput net x₀ y₀ τ q p α
    let eSum := totalEnergy net x₀ y₀ τ wPU
    HasDerivAt (fun t ↦ energyEfficiency net (coord t).1 (coord t).2 τ wPU q p α)
      ((rSum' * eSum - rSum * eSum') / eSum ^ 2) t₀ := by
  intro x₀ y₀ rSum' eSum' rSum eSum
  have hpair : ∀ n : Fin net.numPairs,
      HasDerivAt
        (fun t ↦ userRate net.bandwidth (α n 0 * p n * gainFn n 0 t) +
          userRate net.bandwidth ((α n 1 * p n * gainFn n 1 t) /
            (1 + α n 0 * p n * gainFn n 1 t)))
        (net.bandwidth * (α n 0 * p n * gain' n 0) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 0)) +
          net.bandwidth * (α n 1 * p n * gain' n 1) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
                α n 1 * p n * beamformedGain net x₀ y₀ q n 1) *
              (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1))) t₀ := by
    intro n
    exact hasDerivAt_pairRate_of_gain net.bandwidth (α n 0) (α n 1) (p n)
      (beamformedGain net x₀ y₀ q n 0) (gain' n 0)
      (beamformedGain net x₀ y₀ q n 1) (gain' n 1) t₀
      (gainFn n 0) (gainFn n 1)
      (by rw [hgain_eq n 0 t₀]; exact beamformedGain_nonneg net x₀ y₀ q n 0)
      (by rw [hgain_eq n 1 t₀]; exact beamformedGain_nonneg net x₀ y₀ q n 1)
      (hα n 0) (hα n 1) (hp n) (hgain_deriv n 0) (hgain_deriv n 1)
      (hgain_eq n 0 t₀) (hgain_eq n 1 t₀)
  have hrsum : HasDerivAt (fun t ↦ sumThroughput net (coord t).1 (coord t).2 τ q p α) rSum' t₀ := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hpair n).const_mul
      (net.cycleTime - τ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [sumThroughput_apply]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ccSnr_apply, ceSinr_apply, ← beamformedGain_apply net (coord t).1 (coord t).2 q n 0,
      ← beamformedGain_apply net (coord t).1 (coord t).2 q n 1, hgain_eq n 0 t, hgain_eq n 1 t]
  have hesum : HasDerivAt (fun t ↦ totalEnergy net (coord t).1 (coord t).2 τ wPU) eSum' t₀ := by
    have h1 := ((hwpt_deriv.add_const
      ((net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0)).mul_const
      net.cycleTime).const_add
      ((net.numAntennas : ℝ) * net.rfChainPower * τ) |>.add_const
      (2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [totalEnergy_apply, uavHoverPower_apply, hwpt_eq t]
    ring
  have hepos : 0 < eSum := totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT
  exact (hrsum.div hesum hepos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦
      (energyEfficiency_apply net (coord t).1 (coord t).2 τ wPU q p α).symm)

/-- Exact $x_0$-partial derivative of system energy efficiency $\Xi_{\mathrm{EE}}(x_0, y_0)$
for a general $M$-antenna ULA away from the power beacon and user horizontal coordinates
($h < d_{n,k}$). -/
theorem hasDerivAt_energyEfficiency_x (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k)
    (hpb : (x₀, y₀) ≠ (net.beaconX, net.beaconY))
    (hd : ∀ n k, net.altitude < distUser net x₀ y₀ n k) :
    let uPB := fun θ : ℝ ↦
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ j) * wPU j
    let uPB' :=
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀) j *
          (Complex.I * ((-(2 * Real.pi * ((j : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
            Real.sin (aodPB net x₀ y₀)) : ℝ) : ℂ))) * wPU j
    let aodPBx' := (-net.altitude * (x₀ - net.beaconX) / distPB net x₀ y₀ ^ 3) /
      Real.sqrt (1 - (net.altitude / distPB net x₀ y₀) ^ 2)
    let plPBx' := -net.pathLossExp * net.refPathLoss * (x₀ - net.beaconX) *
      (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)
    let wpt' := τ * (net.numAntennas : ℝ) ^ 2 *
      (plPBx' * ‖uPB (aodPB net x₀ y₀)‖ ^ 2 +
        pathLossPB net x₀ y₀ * (2 * (star (uPB (aodPB net x₀ y₀)) * (aodPBx' • uPB')).re)) *
      net.beaconPower * net.harvestEff / (net.cycleTime - τ)
    let gain' : Fin net.numPairs → Fin 2 → ℝ := fun n k ↦
      let uU := fun θ : ℝ ↦
        ∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m) * q n m
      let uU' :=
        ∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
              (aodUser net x₀ y₀ n k) m *
            (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.sin (aodUser net x₀ y₀ n k)) : ℝ) : ℂ))) * q n m
      let aodUx' := (-net.altitude * (x₀ - net.userPos n k 0) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2)
      let plUx' := -net.pathLossExp * net.refPathLoss * (x₀ - net.userPos n k 0) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2)
      (net.numAntennas : ℝ) *
        (plUx' * ‖uU (aodUser net x₀ y₀ n k)‖ ^ 2 +
          pathLossUser net x₀ y₀ n k *
            (2 * (star (uU (aodUser net x₀ y₀ n k)) * (aodUx' • uU')).re))
    let rSum' := sumThroughputDeriv net x₀ y₀ τ q p α gain'
    let eSum' := wpt' * net.cycleTime
    HasDerivAt (fun x ↦ energyEfficiency net x y₀ τ wPU q p α)
      ((rSum' * totalEnergy net x₀ y₀ τ wPU - sumThroughput net x₀ y₀ τ q p α * eSum') /
        totalEnergy net x₀ y₀ τ wPU ^ 2) x₀ := by
  intro uPB uPB' aodPBx' plPBx' wpt' gain' rSum' eSum'
  let wptFn : ℝ → ℝ := fun x ↦
    τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x y₀ *
      ‖uPB (aodPB net x y₀)‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ)
  let gainFn : Fin net.numPairs → Fin 2 → ℝ → ℝ := fun n k x ↦
    (net.numAntennas : ℝ) * pathLossUser net x y₀ n k *
      ‖∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x y₀ n k) m) * q n m‖ ^ 2
  have hwpt_d : HasDerivAt wptFn wpt' x₀ :=
    hasDerivAt_wptHarvestedPower_general net (fun x ↦ pathLossPB net x y₀) plPBx'
      (fun x ↦ aodPB net x y₀) aodPBx' τ x₀ wPU
      (hasDerivAt_pathLossPB_x net x₀ y₀) (hasDerivAt_aodPB_x net x₀ y₀ hpb)
  have hgain_d : ∀ n k, HasDerivAt (gainFn n k) (gain' n k) x₀ := by
    intro n k
    have hdpos : 0 < distUser net x₀ y₀ n k := lt_trans net.altitude_pos (hd n k)
    exact hasDerivAt_beamformedGain_general net (fun x ↦ pathLossUser net x y₀ n k)
      (-net.pathLossExp * net.refPathLoss * (x₀ - net.userPos n k 0) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2))
      (fun x ↦ aodUser net x y₀ n k)
      ((-net.altitude * (x₀ - net.userPos n k 0) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2))
      x₀ (q n) (hasDerivAt_pathLossUser_x net x₀ y₀ n k hdpos)
      (hasDerivAt_aodUser_x net x₀ y₀ n k (hd n k))
  exact hasDerivAt_energyEfficiency_along net τ (fun x ↦ (x, y₀)) x₀ wPU q p α wptFn wpt'
    gainFn gain' hτ0 hτT hp hα
    (fun x ↦ (wptHarvestedPower_eq_product net x y₀ τ wPU).symm)
    (fun n k x ↦ (beamformedGain_eq_product net x y₀ q n k).symm) hwpt_d hgain_d

/-- Exact $y_0$-partial derivative of system energy efficiency $\Xi_{\mathrm{EE}}(x_0, y_0)$
for a general $M$-antenna ULA away from the power beacon and user horizontal coordinates
($h < d_{n,k}$). -/
theorem hasDerivAt_energyEfficiency_y (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k)
    (hpb : (x₀, y₀) ≠ (net.beaconX, net.beaconY))
    (hd : ∀ n k, net.altitude < distUser net x₀ y₀ n k) :
    let uPB := fun θ : ℝ ↦
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ j) * wPU j
    let uPB' :=
      ∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀) j *
          (Complex.I * ((-(2 * Real.pi * ((j : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
            Real.sin (aodPB net x₀ y₀)) : ℝ) : ℂ))) * wPU j
    let aodPBy' := (-net.altitude * (y₀ - net.beaconY) / distPB net x₀ y₀ ^ 3) /
      Real.sqrt (1 - (net.altitude / distPB net x₀ y₀) ^ 2)
    let plPBy' := -net.pathLossExp * net.refPathLoss * (y₀ - net.beaconY) *
      (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)
    let wpt' := τ * (net.numAntennas : ℝ) ^ 2 *
      (plPBy' * ‖uPB (aodPB net x₀ y₀)‖ ^ 2 +
        pathLossPB net x₀ y₀ * (2 * (star (uPB (aodPB net x₀ y₀)) * (aodPBy' • uPB')).re)) *
      net.beaconPower * net.harvestEff / (net.cycleTime - τ)
    let gain' : Fin net.numPairs → Fin 2 → ℝ := fun n k ↦
      let uU := fun θ : ℝ ↦
        ∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m) * q n m
      let uU' :=
        ∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
              (aodUser net x₀ y₀ n k) m *
            (Complex.I * ((-(2 * Real.pi * ((m : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.sin (aodUser net x₀ y₀ n k)) : ℝ) : ℂ))) * q n m
      let aodUy' := (-net.altitude * (y₀ - net.userPos n k 1) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2)
      let plUy' := -net.pathLossExp * net.refPathLoss * (y₀ - net.userPos n k 1) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2)
      (net.numAntennas : ℝ) *
        (plUy' * ‖uU (aodUser net x₀ y₀ n k)‖ ^ 2 +
          pathLossUser net x₀ y₀ n k *
            (2 * (star (uU (aodUser net x₀ y₀ n k)) * (aodUy' • uU')).re))
    let rSum' := sumThroughputDeriv net x₀ y₀ τ q p α gain'
    let eSum' := wpt' * net.cycleTime
    HasDerivAt (fun y ↦ energyEfficiency net x₀ y τ wPU q p α)
      ((rSum' * totalEnergy net x₀ y₀ τ wPU - sumThroughput net x₀ y₀ τ q p α * eSum') /
        totalEnergy net x₀ y₀ τ wPU ^ 2) y₀ := by
  intro uPB uPB' aodPBy' plPBy' wpt' gain' rSum' eSum'
  let wptFn : ℝ → ℝ := fun y ↦
    τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y *
      ‖uPB (aodPB net x₀ y)‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ)
  let gainFn : Fin net.numPairs → Fin 2 → ℝ → ℝ := fun n k y ↦
    (net.numAntennas : ℝ) * pathLossUser net x₀ y n k *
      ‖∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y n k) m) * q n m‖ ^ 2
  have hwpt_d : HasDerivAt wptFn wpt' y₀ :=
    hasDerivAt_wptHarvestedPower_general net (fun y ↦ pathLossPB net x₀ y) plPBy'
      (fun y ↦ aodPB net x₀ y) aodPBy' τ y₀ wPU
      (hasDerivAt_pathLossPB_y net x₀ y₀) (hasDerivAt_aodPB_y net x₀ y₀ hpb)
  have hgain_d : ∀ n k, HasDerivAt (gainFn n k) (gain' n k) y₀ := by
    intro n k
    have hdpos : 0 < distUser net x₀ y₀ n k := lt_trans net.altitude_pos (hd n k)
    exact hasDerivAt_beamformedGain_general net (fun y ↦ pathLossUser net x₀ y n k)
      (-net.pathLossExp * net.refPathLoss * (y₀ - net.userPos n k 1) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2))
      (fun y ↦ aodUser net x₀ y n k)
      ((-net.altitude * (y₀ - net.userPos n k 1) / distUser net x₀ y₀ n k ^ 3) /
        Real.sqrt (1 - (net.altitude / distUser net x₀ y₀ n k) ^ 2))
      y₀ (q n) (hasDerivAt_pathLossUser_y net x₀ y₀ n k hdpos)
      (hasDerivAt_aodUser_y net x₀ y₀ n k (hd n k))
  exact hasDerivAt_energyEfficiency_along net τ (fun y ↦ (x₀, y)) y₀ wPU q p α wptFn wpt'
    gainFn gain' hτ0 hτT hp hα
    (fun y ↦ (wptHarvestedPower_eq_product net x₀ y τ wPU).symm)
    (fun n k y ↦ (beamformedGain_eq_product net x₀ y q n k).symm) hwpt_d hgain_d

private lemma one_antenna_wpt_and_gain (net : NomaNetwork) (hM : net.numAntennas = 1)
    (x y τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
    (τ * pathLossPB net x y * ‖wPU i0‖ ^ 2 * net.beaconPower * net.harvestEff /
        (net.cycleTime - τ) =
      wptHarvestedPower net x y τ wPU) ∧
    (∀ n k, pathLossUser net x y n k * ‖q n i0‖ ^ 2 = beamformedGain net x y q n k) := by
  intro i0
  have hi0_eq : ∀ m : Fin net.numAntennas, m = i0 := fun m ↦ Fin.ext (by omega)
  have hi0_nat : (i0 : ℕ) = 0 := rfl
  have hM_real : (net.numAntennas : ℝ) = 1 := by exact_mod_cast hM
  have hM_sqrt : Real.sqrt (net.numAntennas : ℝ) = 1 := by rw [hM_real, Real.sqrt_one]
  have hM_sq : (net.numAntennas : ℝ) ^ 2 = 1 := by rw [hM_real, one_pow]
  have ha_one : ∀ θ (m : Fin net.numAntennas),
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m = 1 := by
    intro θ m
    have hm0 : (m : ℕ) = 0 := by rw [hi0_eq m, hi0_nat]
    rw [ulaSteeringVec_apply, hM_sqrt, hm0]
    simp only [div_one, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  refine ⟨?_, fun n k ↦ ?_⟩
  · rw [wptHarvestedPower_eq_product]
    have hsum : (∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net x y) j) * wPU j) = wPU i0 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi0_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one, star_one, one_mul]
    rw [hsum, hM_sq]
    ring
  · rw [beamformedGain_eq_product]
    have hsum : (∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x y n k) m) * q n m) = q n i0 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi0_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one, star_one, one_mul]
    rw [hsum, hM_real, one_mul]

/-- Single-antenna ($M = 1$) specialization of the $x_0$-partial derivative of $\Xi_{\mathrm{EE}}$:
since the single-element array factor has zero phase offset, the angular dependence disappears and
$\Xi_{\mathrm{EE}}$ is differentiable everywhere with $0 < d_{n,k}$ (even directly above users
or the power beacon). -/
theorem hasDerivAt_energyEfficiency_x_of_one_antenna (net : NomaNetwork)
    (hM : net.numAntennas = 1) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k)
    (hd : ∀ n k, 0 < distUser net x₀ y₀ n k) :
    let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
    let plPBx' := -net.pathLossExp * net.refPathLoss * (x₀ - net.beaconX) *
      (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)
    let wpt' := τ * plPBx' * ‖wPU i0‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ)
    let gain' : Fin net.numPairs → Fin 2 → ℝ := fun n k ↦
      -net.pathLossExp * net.refPathLoss * (x₀ - net.userPos n k 0) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2) * ‖q n i0‖ ^ 2
    let rSum' := sumThroughputDeriv net x₀ y₀ τ q p α gain'
    let eSum' := wpt' * net.cycleTime
    HasDerivAt (fun x ↦ energyEfficiency net x y₀ τ wPU q p α)
      ((rSum' * totalEnergy net x₀ y₀ τ wPU - sumThroughput net x₀ y₀ τ q p α * eSum') /
        totalEnergy net x₀ y₀ τ wPU ^ 2) x₀ := by
  intro i0 plPBx' wpt' gain' rSum' eSum'
  have hwpt_d : HasDerivAt
      (fun x ↦ τ * pathLossPB net x y₀ * ‖wPU i0‖ ^ 2 * net.beaconPower *
        net.harvestEff / (net.cycleTime - τ)) wpt' x₀ := by
    have h := (((hasDerivAt_pathLossPB_x net x₀ y₀).const_mul τ).mul_const
      (‖wPU i0‖ ^ 2 * net.beaconPower * net.harvestEff)).div_const (net.cycleTime - τ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv ?_
    simp only [wpt', plPBx']
    ring
  have hgain_d : ∀ n k,
      HasDerivAt (fun x ↦ pathLossUser net x y₀ n k * ‖q n i0‖ ^ 2) (gain' n k) x₀ :=
    fun n k ↦ (hasDerivAt_pathLossUser_x net x₀ y₀ n k (hd n k)).mul_const (‖q n i0‖ ^ 2)
  exact hasDerivAt_energyEfficiency_along net τ (fun x ↦ (x, y₀)) x₀ wPU q p α
    (fun x ↦ τ * pathLossPB net x y₀ * ‖wPU i0‖ ^ 2 * net.beaconPower *
      net.harvestEff / (net.cycleTime - τ))
    wpt' (fun n k x ↦ pathLossUser net x y₀ n k * ‖q n i0‖ ^ 2) gain'
    hτ0 hτT hp hα
    (fun x ↦ (one_antenna_wpt_and_gain net hM x y₀ τ wPU q).1)
    (fun n k x ↦ (one_antenna_wpt_and_gain net hM x y₀ τ wPU q).2 n k) hwpt_d hgain_d

/-- Single-antenna ($M = 1$) specialization of the $y_0$-partial derivative of $\Xi_{\mathrm{EE}}$:
differentiable everywhere with $0 < d_{n,k}$. -/
theorem hasDerivAt_energyEfficiency_y_of_one_antenna (net : NomaNetwork)
    (hM : net.numAntennas = 1) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime)
    (hp : ∀ n, 0 ≤ p n) (hα : ∀ n k, 0 ≤ α n k)
    (hd : ∀ n k, 0 < distUser net x₀ y₀ n k) :
    let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
    let plPBy' := -net.pathLossExp * net.refPathLoss * (y₀ - net.beaconY) *
      (distPB net x₀ y₀) ^ (-net.pathLossExp - 2)
    let wpt' := τ * plPBy' * ‖wPU i0‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ)
    let gain' : Fin net.numPairs → Fin 2 → ℝ := fun n k ↦
      -net.pathLossExp * net.refPathLoss * (y₀ - net.userPos n k 1) *
        (distUser net x₀ y₀ n k) ^ (-net.pathLossExp - 2) * ‖q n i0‖ ^ 2
    let rSum' := sumThroughputDeriv net x₀ y₀ τ q p α gain'
    let eSum' := wpt' * net.cycleTime
    HasDerivAt (fun y ↦ energyEfficiency net x₀ y τ wPU q p α)
      ((rSum' * totalEnergy net x₀ y₀ τ wPU - sumThroughput net x₀ y₀ τ q p α * eSum') /
        totalEnergy net x₀ y₀ τ wPU ^ 2) y₀ := by
  intro i0 plPBy' wpt' gain' rSum' eSum'
  have hwpt_d : HasDerivAt
      (fun y ↦ τ * pathLossPB net x₀ y * ‖wPU i0‖ ^ 2 * net.beaconPower *
        net.harvestEff / (net.cycleTime - τ)) wpt' y₀ := by
    have h := (((hasDerivAt_pathLossPB_y net x₀ y₀).const_mul τ).mul_const
      (‖wPU i0‖ ^ 2 * net.beaconPower * net.harvestEff)).div_const (net.cycleTime - τ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)).congr_deriv ?_
    simp only [wpt', plPBy']
    ring
  have hgain_d : ∀ n k,
      HasDerivAt (fun y ↦ pathLossUser net x₀ y n k * ‖q n i0‖ ^ 2) (gain' n k) y₀ :=
    fun n k ↦ (hasDerivAt_pathLossUser_y net x₀ y₀ n k (hd n k)).mul_const (‖q n i0‖ ^ 2)
  exact hasDerivAt_energyEfficiency_along net τ (fun y ↦ (x₀, y)) y₀ wPU q p α
    (fun y ↦ τ * pathLossPB net x₀ y * ‖wPU i0‖ ^ 2 * net.beaconPower *
      net.harvestEff / (net.cycleTime - τ))
    wpt' (fun n k y ↦ pathLossUser net x₀ y n k * ‖q n i0‖ ^ 2) gain'
    hτ0 hτT hp hα
    (fun y ↦ (one_antenna_wpt_and_gain net hM x₀ y τ wPU q).1)
    (fun n k y ↦ (one_antenna_wpt_and_gain net hM x₀ y τ wPU q).2 n k) hwpt_d hgain_d

end EnergyEfficiencyDerivatives

end Papers.arxiv_2204_09350

end
