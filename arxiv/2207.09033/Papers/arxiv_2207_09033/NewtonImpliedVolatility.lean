module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09033.BlackScholes
public import Papers.arxiv_2207_09033.BinomialModel
public import Papers.arxiv_2207_09033.AutomaticDifferentiation
public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Newton--Raphson Implied Volatility Solver with Forward-Mode Automatic Differentiation

This module formalizes the 1D forward-mode automatic differentiation (AD) Newton--Raphson solver,
its bridge to `NumericalAnalysis.NonlinearEquations.newtonStep` and `newtonIter`, and local
quadratic and Q-superlinear convergence for the 10-layer binomial implied volatility algorithm
from Sections 2.3 and 3.1 of Wunkaew, Liu, and Golubnichiy (`arXiv:2207.09033`):

1. **1D forward-mode AD Newton--Raphson solver (`adNewtonStep`, `adNewtonIter`)**: dual-number
   Newton step and iteration sequence, identification with
   `NumericalAnalysis.NonlinearEquations.newtonStep` and `newtonIter` via `adJacobian`, local
   quadratic error bound `norm_adNewtonIter_succ_sub_le`, topological convergence
   `tendsto_adNewtonIter`, and Q-superlinear convergence `convergesQSuperlinearlyTo_adNewtonIter`.
2. **10-layer binomial implied volatility solver (Section 3.1)**: paper default hyperparameters
   (`paperDefaultInitVol`, `paperDefaultTolerance`, `paperDefaultMaxIter`), stopping criterion
   `paperStoppingCriterion`, 10-layer AD Newton solver `paperTenLayerNewtonStep` and
   `paperTenLayerNewtonIter`, existence and uniqueness of zero-rate binomial implied volatility
   (`existsUnique_paperBinomImpliedVol_zero_rate`,
   `existsUnique_paperTenLayerImpliedVol_zero_rate`), local quadratic and Q-superlinear convergence
   (`tendsto_paperTenLayerNewtonIter`, `convergesQSuperlinearlyTo_paperTenLayerNewtonIter`,
   `tendsto_paperTenLayerNewtonIter_atm`), and eventual satisfaction of the stopping criterion
   (`eventually_paperStoppingCriterion`).

## Main declarations

* `Papers.«arxiv-2207.09033».adNewtonStep`, `Papers.«arxiv-2207.09033».adNewtonIter`,
  `Papers.«arxiv-2207.09033».adJacobian`, `Papers.«arxiv-2207.09033».adNewtonStep_eq_newtonStep`,
  `Papers.«arxiv-2207.09033».adNewtonIter_eq_newtonIter`,
  `Papers.«arxiv-2207.09033».norm_adNewtonIter_succ_sub_le`,
  `Papers.«arxiv-2207.09033».tendsto_adNewtonIter`,
  `Papers.«arxiv-2207.09033».convergesQSuperlinearlyTo_adNewtonIter`: 1D AD Newton--Raphson solver
  and local quadratic/Q-superlinear convergence.
* `Papers.«arxiv-2207.09033».paperDefaultInitVol`,
  `Papers.«arxiv-2207.09033».paperDefaultTolerance`,
  `Papers.«arxiv-2207.09033».paperDefaultMaxIter`,
  `Papers.«arxiv-2207.09033».paperStoppingCriterion`,
  `Papers.«arxiv-2207.09033».paperTenLayerNewtonStep`,
  `Papers.«arxiv-2207.09033».paperTenLayerNewtonIter`,
  `Papers.«arxiv-2207.09033».adPaperBinomCallPrice_fst`,
  `Papers.«arxiv-2207.09033».adPaperTenLayerCallPrice_fst`,
  `Papers.«arxiv-2207.09033».existsUnique_paperBinomImpliedVol_zero_rate`,
  `Papers.«arxiv-2207.09033».existsUnique_paperTenLayerImpliedVol_zero_rate`,
  `Papers.«arxiv-2207.09033».norm_paperTenLayerNewtonIter_succ_sub_le`,
  `Papers.«arxiv-2207.09033».tendsto_paperTenLayerNewtonIter`,
  `Papers.«arxiv-2207.09033».convergesQSuperlinearlyTo_paperTenLayerNewtonIter`,
  `Papers.«arxiv-2207.09033».tendsto_paperTenLayerNewtonIter_atm`,
  `Papers.«arxiv-2207.09033».eventually_paperStoppingCriterion`: 10-layer binomial implied
  volatility solver and convergence theory.

## Source correspondence

Anchored to `main.tex` (`arXiv:2207.09033`):
* `\subsubsection{Newton-Raphson method}` and `\subsubsection{Automatic Differentiation}`:
  `adNewtonStep`, `adNewtonIter`, `adNewtonStep_eq_newtonStep`, `tendsto_adNewtonIter`,
  `convergesQSuperlinearlyTo_adNewtonIter`.
* `\subsection{Calculating implied volatility inversely via binomial model}`:
  `paperDefaultInitVol`, `paperDefaultTolerance`, `paperDefaultMaxIter`, `paperStoppingCriterion`,
  `paperTenLayerNewtonStep`, `paperTenLayerNewtonIter`,
  `existsUnique_paperTenLayerImpliedVol_zero_rate`, `tendsto_paperTenLayerNewtonIter`,
  `convergesQSuperlinearlyTo_paperTenLayerNewtonIter`, `eventually_paperStoppingCriterion`.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set
open scoped DualNumber NNReal Topology

namespace Papers.arxiv_2207_09033

/-! ### 1. 1D Forward-Mode AD Newton--Raphson Solver and Bridge to `PicardNewton` -/

section ADNewtonSolver

/-- Single 1D forward-mode AD Newton--Raphson step for solving `(fDual (dualVar x)).fst = C`:
`x - ((fDual (dualVar x)).fst - C) / (fDual (dualVar x)).snd`. -/
def adNewtonStep (fDual : DualNumber ℝ → DualNumber ℝ) (C x : ℝ) : ℝ :=
  x - ((fDual (dualVar x)).fst - C) / (fDual (dualVar x)).snd

/-- Definitional identity for `adNewtonStep`. -/
theorem adNewtonStep_def (fDual : DualNumber ℝ → DualNumber ℝ) (C : ℝ) :
    adNewtonStep fDual C =
      fun x ↦ x - ((fDual (dualVar x)).fst - C) / (fDual (dualVar x)).snd :=
  rfl

/-- Evaluation formula for `adNewtonStep`. -/
@[simp, grind =]
theorem adNewtonStep_apply (fDual : DualNumber ℝ → DualNumber ℝ) (C x : ℝ) :
    adNewtonStep fDual C x =
      x - ((fDual (dualVar x)).fst - C) / (fDual (dualVar x)).snd :=
  rfl

/-- Forward-mode AD Newton--Raphson iterate sequence starting from `x₀`. -/
def adNewtonIter (fDual : DualNumber ℝ → DualNumber ℝ) (C x₀ : ℝ) (k : ℕ) : ℝ :=
  (adNewtonStep fDual C)^[k] x₀

/-- Definitional identity for `adNewtonIter`. -/
theorem adNewtonIter_def (fDual : DualNumber ℝ → DualNumber ℝ) (C x₀ : ℝ) (k : ℕ) :
    adNewtonIter fDual C x₀ k = (adNewtonStep fDual C)^[k] x₀ :=
  rfl

/-- Base case `k = 0` for `adNewtonIter`. -/
@[simp, grind =]
theorem adNewtonIter_zero (fDual : DualNumber ℝ → DualNumber ℝ) (C x₀ : ℝ) :
    adNewtonIter fDual C x₀ 0 = x₀ :=
  rfl

/-- Recursive step `k + 1` for `adNewtonIter`. -/
@[simp, grind =]
theorem adNewtonIter_succ (fDual : DualNumber ℝ → DualNumber ℝ) (C x₀ : ℝ) (k : ℕ) :
    adNewtonIter fDual C x₀ (k + 1) = adNewtonStep fDual C (adNewtonIter fDual C x₀ k) :=
  Function.iterate_succ_apply' (adNewtonStep fDual C) k x₀

/-- Continuous linear automorphism on `ℝ` induced by the forward-mode AD derivative
`(fDual (dualVar y)).snd` when nonzero (falling back to the identity at singular points). -/
def adJacobian (fDual : DualNumber ℝ → DualNumber ℝ) (y : ℝ) : ℝ ≃L[ℝ] ℝ :=
  if h : (fDual (dualVar y)).snd = 0 then ContinuousLinearEquiv.refl ℝ ℝ
  else
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ (fDual (dualVar y)).snd * v
        map_add' := mul_add (fDual (dualVar y)).snd
        map_smul' := fun c v ↦ by simp [mul_left_comm]
        invFun := fun v ↦ ((fDual (dualVar y)).snd)⁻¹ * v
        left_inv := fun v ↦ by simp [h]
        right_inv := fun v ↦ by simp [h] }

/-- Definitional formula for `adJacobian`. -/
theorem adJacobian_def (fDual : DualNumber ℝ → DualNumber ℝ) (y : ℝ) :
    adJacobian fDual y =
      if h : (fDual (dualVar y)).snd = 0 then ContinuousLinearEquiv.refl ℝ ℝ
      else
        LinearEquiv.toContinuousLinearEquiv
          { toFun := fun v ↦ (fDual (dualVar y)).snd * v
            map_add' := mul_add (fDual (dualVar y)).snd
            map_smul' := fun c v ↦ by simp [mul_left_comm]
            invFun := fun v ↦ ((fDual (dualVar y)).snd)⁻¹ * v
            left_inv := fun v ↦ by simp [h]
            right_inv := fun v ↦ by simp [h] } :=
  rfl

private lemma adJacobian_coe_of_ne_zero {fDual : DualNumber ℝ → DualNumber ℝ} {y : ℝ}
    (hy : (fDual (dualVar y)).snd ≠ 0) :
    (adJacobian fDual y : ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (fDual (dualVar y)).snd := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [adJacobian_def]
  split_ifs with h
  · exact absurd h hy
  · simp [mul_comm]

private lemma adJacobian_symm_apply_of_ne_zero {fDual : DualNumber ℝ → DualNumber ℝ} {y : ℝ}
    (hy : (fDual (dualVar y)).snd ≠ 0) (w : ℝ) :
    (adJacobian fDual y).symm w = ((fDual (dualVar y)).snd)⁻¹ * w := by
  rw [adJacobian_def]
  split_ifs with h
  · exact absurd h hy
  · rfl

private lemma norm_adJacobian_symm_le {fDual : DualNumber ℝ → DualNumber ℝ} {y vMin : ℝ}
    (hvMin_pos : 0 < vMin) (hy : vMin ≤ (fDual (dualVar y)).snd) :
    ‖((adJacobian fDual y).symm : ℝ →L[ℝ] ℝ)‖ ≤ vMin⁻¹ := by
  have hdy_pos : 0 < (fDual (dualVar y)).snd := lt_of_lt_of_le hvMin_pos hy
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hvMin_pos.le) fun w ↦ ?_
  change ‖(adJacobian fDual y).symm w‖ ≤ vMin⁻¹ * ‖w‖
  rw [adJacobian_symm_apply_of_ne_zero hdy_pos.ne', norm_mul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hdy_pos]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hvMin_pos hy) (norm_nonneg w)

private lemma lipschitzOnWith_adJacobian {fDual : DualNumber ℝ → DualNumber ℝ} {s : Set ℝ}
    {L : ℝ≥0} (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) s)
    (hne : ∀ y ∈ s, (fDual (dualVar y)).snd ≠ 0) :
    LipschitzOnWith L (fun y ↦ (adJacobian fDual y : ℝ →L[ℝ] ℝ)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, adJacobian_coe_of_ne_zero (hne x hx),
    adJacobian_coe_of_ne_zero (hne y hy)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L.coe_nonneg (norm_nonneg _))
    fun v ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs]
  have hxy : |(fDual (dualVar x)).snd - (fDual (dualVar y)).snd| ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hLip.dist_le_mul x hx y hy
  calc |v| * |(fDual (dualVar x)).snd - (fDual (dualVar y)).snd|
      = |(fDual (dualVar x)).snd - (fDual (dualVar y)).snd| * |v| := mul_comm _ _
    _ ≤ ((L : ℝ) * ‖x - y‖) * |v| := mul_le_mul_of_nonneg_right hxy (abs_nonneg v)
    _ = (L : ℝ) * |x - y| * |v| := by rw [Real.norm_eq_abs]

/-- Bridge identifying `adNewtonStep fDual C x` with
`NumericalAnalysis.NonlinearEquations.newtonStep` whenever `(fDual (dualVar x)).snd ≠ 0`. -/
theorem adNewtonStep_eq_newtonStep (fDual : DualNumber ℝ → DualNumber ℝ) (C : ℝ) {x : ℝ}
    (hx : (fDual (dualVar x)).snd ≠ 0) :
    adNewtonStep fDual C x =
      NumericalAnalysis.NonlinearEquations.newtonStep (adJacobian fDual)
        (fun y ↦ (fDual (dualVar y)).fst - C) x := by
  rw [adNewtonStep_apply, NumericalAnalysis.NonlinearEquations.newtonStep_eq_sub,
    adJacobian_symm_apply_of_ne_zero hx, div_eq_inv_mul]

/-- Bridge identifying `adNewtonStep fDual C x` with
`NumericalAnalysis.NonlinearEquations.newtonStep (adJacobian fDual) (fun y ↦ f y - C) x`
whenever `(fDual (dualVar x)).fst = f x` and `(fDual (dualVar x)).snd ≠ 0`. -/
theorem adNewtonStep_eq_newtonStep_of_fst_eq (fDual : DualNumber ℝ → DualNumber ℝ)
    (f : ℝ → ℝ) (C : ℝ) {x : ℝ} (hfst : (fDual (dualVar x)).fst = f x)
    (hx : (fDual (dualVar x)).snd ≠ 0) :
    adNewtonStep fDual C x =
      NumericalAnalysis.NonlinearEquations.newtonStep (adJacobian fDual)
        (fun y ↦ f y - C) x := by
  rw [adNewtonStep_eq_newtonStep fDual C hx]
  simp [NumericalAnalysis.NonlinearEquations.newtonStep_eq_sub, hfst]

private lemma adNewton_basin_bridge {fDual : DualNumber ℝ → DualNumber ℝ} {f : ℝ → ℝ}
    {C xStar r vMin : ℝ} {L : ℝ≥0} (hroot : f xStar = C)
    (hdual : ∀ y ∈ Metric.closedBall xStar r, IsDualDeriv (fun v ↦ fDual (dualVar v)) f y)
    (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) (Metric.closedBall xStar r))
    (hvMin_pos : 0 < vMin)
    (hvMin : ∀ y ∈ Metric.closedBall xStar r, vMin ≤ (fDual (dualVar y)).snd) :
    (fun y ↦ f y - C) xStar = 0 ∧
      (∀ y ∈ Metric.closedBall xStar r,
        HasFDerivAt (fun y ↦ f y - C) (adJacobian fDual y : ℝ →L[ℝ] ℝ) y) ∧
      LipschitzOnWith L (fun y ↦ (adJacobian fDual y : ℝ →L[ℝ] ℝ))
        (Metric.closedBall xStar r) ∧
      (∀ y ∈ Metric.closedBall xStar r,
        ‖((adJacobian fDual y).symm : ℝ →L[ℝ] ℝ)‖ ≤ vMin⁻¹) := by
  have hne : ∀ y ∈ Metric.closedBall xStar r, (fDual (dualVar y)).snd ≠ 0 :=
    fun y hy ↦ (lt_of_lt_of_le hvMin_pos (hvMin y hy)).ne'
  refine ⟨sub_eq_zero.mpr hroot, fun y hy ↦ ?_, lipschitzOnWith_adJacobian hLip hne,
    fun y hy ↦ norm_adJacobian_symm_le hvMin_pos (hvMin y hy)⟩
  rw [adJacobian_coe_of_ne_zero (hne y hy)]
  exact ((hdual y hy).2.sub_const C).hasFDerivAt

/-- Bridge identifying `adNewtonIter fDual C x₀ k` with
`NumericalAnalysis.NonlinearEquations.newtonIter` inside the local quadratic convergence basin. -/
theorem adNewtonIter_eq_newtonIter {fDual : DualNumber ℝ → DualNumber ℝ} {f : ℝ → ℝ}
    {C xStar r vMin : ℝ} {L : ℝ≥0} (hroot : f xStar = C)
    (hdual : ∀ y ∈ Metric.closedBall xStar r, IsDualDeriv (fun v ↦ fDual (dualVar v)) f y)
    (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) (Metric.closedBall xStar r))
    (hvMin_pos : 0 < vMin)
    (hvMin : ∀ y ∈ Metric.closedBall xStar r, vMin ≤ (fDual (dualVar y)).snd)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hq : (vMin⁻¹ * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) (k : ℕ) :
    adNewtonIter fDual C x₀ k =
      NumericalAnalysis.NonlinearEquations.newtonIter (adJacobian fDual)
        (fun y ↦ f y - C) x₀ k := by
  obtain ⟨hF0, hF, hJ, hM⟩ := adNewton_basin_bridge hroot hdual hLip hvMin_pos hvMin
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmem : NumericalAnalysis.NonlinearEquations.newtonIter (adJacobian fDual)
        (fun y ↦ f y - C) x₀ k ∈ Metric.closedBall xStar r :=
      NumericalAnalysis.NonlinearEquations.newtonIter_mem_closedBall
        (F := fun y ↦ f y - C) hF0 hF hJ hM hx₀ hq k
    have hne : (fDual (dualVar (NumericalAnalysis.NonlinearEquations.newtonIter
        (adJacobian fDual) (fun y ↦ f y - C) x₀ k))).snd ≠ 0 :=
      (lt_of_lt_of_le hvMin_pos (hvMin _ hmem)).ne'
    rw [adNewtonIter_succ, ih, NumericalAnalysis.NonlinearEquations.newtonIter_succ]
    exact adNewtonStep_eq_newtonStep_of_fst_eq fDual f C (hdual _ hmem).1 hne

/-- Local Q-quadratic error bound for `adNewtonIter` inside the convergence basin. -/
theorem norm_adNewtonIter_succ_sub_le {fDual : DualNumber ℝ → DualNumber ℝ} {f : ℝ → ℝ}
    {C xStar r vMin : ℝ} {L : ℝ≥0} (hroot : f xStar = C)
    (hdual : ∀ y ∈ Metric.closedBall xStar r, IsDualDeriv (fun v ↦ fDual (dualVar v)) f y)
    (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) (Metric.closedBall xStar r))
    (hvMin_pos : 0 < vMin)
    (hvMin : ∀ y ∈ Metric.closedBall xStar r, vMin ≤ (fDual (dualVar y)).snd)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hq : (vMin⁻¹ * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) (k : ℕ) :
    ‖adNewtonIter fDual C x₀ (k + 1) - xStar‖ ≤
      (vMin⁻¹ * (L : ℝ) / 2) * ‖adNewtonIter fDual C x₀ k - xStar‖ ^ 2 := by
  obtain ⟨hF0, hF, hJ, hM⟩ := adNewton_basin_bridge hroot hdual hLip hvMin_pos hvMin
  rw [adNewtonIter_eq_newtonIter hroot hdual hLip hvMin_pos hvMin hx₀ hq (k + 1),
    adNewtonIter_eq_newtonIter hroot hdual hLip hvMin_pos hvMin hx₀ hq k]
  exact NumericalAnalysis.NonlinearEquations.norm_newtonIter_succ_sub_le
    (F := fun y ↦ f y - C) hF0 hF hJ hM hx₀ hq k

/-- Local topological convergence of `adNewtonIter fDual C x₀` to `xStar`. -/
theorem tendsto_adNewtonIter {fDual : DualNumber ℝ → DualNumber ℝ} {f : ℝ → ℝ}
    {C xStar r vMin : ℝ} {L : ℝ≥0} (hroot : f xStar = C)
    (hdual : ∀ y ∈ Metric.closedBall xStar r, IsDualDeriv (fun v ↦ fDual (dualVar v)) f y)
    (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) (Metric.closedBall xStar r))
    (hvMin_pos : 0 < vMin)
    (hvMin : ∀ y ∈ Metric.closedBall xStar r, vMin ≤ (fDual (dualVar y)).snd)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hq : (vMin⁻¹ * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) :
    Tendsto (adNewtonIter fDual C x₀) atTop (𝓝 xStar) := by
  obtain ⟨hF0, hF, hJ, hM⟩ := adNewton_basin_bridge hroot hdual hLip hvMin_pos hvMin
  refine (NumericalAnalysis.NonlinearEquations.tendsto_newtonIter
    (F := fun y ↦ f y - C) hF0 hF hJ hM hx₀ hq).congr fun k ↦ ?_
  exact (adNewtonIter_eq_newtonIter hroot hdual hLip hvMin_pos hvMin hx₀ hq k).symm

/-- Local Q-superlinear convergence of `adNewtonIter fDual C x₀` to `xStar`. -/
theorem convergesQSuperlinearlyTo_adNewtonIter {fDual : DualNumber ℝ → DualNumber ℝ}
    {f : ℝ → ℝ} {C xStar r vMin : ℝ} {L : ℝ≥0} (hroot : f xStar = C)
    (hdual : ∀ y ∈ Metric.closedBall xStar r, IsDualDeriv (fun v ↦ fDual (dualVar v)) f y)
    (hLip : LipschitzOnWith L (fun y ↦ (fDual (dualVar y)).snd) (Metric.closedBall xStar r))
    (hvMin_pos : 0 < vMin)
    (hvMin : ∀ y ∈ Metric.closedBall xStar r, vMin ≤ (fDual (dualVar y)).snd)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hq : (vMin⁻¹ * (L : ℝ) / 2) * ‖x₀ - xStar‖ < 1) :
    Optimization.ConvergesQSuperlinearlyTo (adNewtonIter fDual C x₀) xStar := by
  obtain ⟨hF0, hF, hJ, hM⟩ := adNewton_basin_bridge hroot hdual hLip hvMin_pos hvMin
  refine (Optimization.convergesQSuperlinearlyTo_congr ?_).mp
    (NumericalAnalysis.NonlinearEquations.convergesQSuperlinearlyTo_newtonIter
      (F := fun y ↦ f y - C) hF0 hF hJ hM hx₀ hq)
  exact Eventually.of_forall fun k ↦
    (adNewtonIter_eq_newtonIter hroot hdual hLip hvMin_pos hvMin hx₀ hq k).symm

end ADNewtonSolver

/-! ### 2. Paper's 10-Layer Binomial Implied Volatility Solver (Section 3.1) -/

section TenLayerImpliedVolSolver

/-- Paper default initial volatility guess `x₀ = 0.2 = 1 / 5` (Section 3.1). -/
def paperDefaultInitVol : ℝ := 1 / 5

/-- Definitional identity for `paperDefaultInitVol`. -/
theorem paperDefaultInitVol_def : paperDefaultInitVol = 1 / 5 := rfl

/-- Evaluation formula for `paperDefaultInitVol`. -/
@[simp, grind =]
theorem paperDefaultInitVol_eq : paperDefaultInitVol = 1 / 5 := rfl

/-- Paper default stopping tolerance `10⁻⁵` (Section 3.1). -/
def paperDefaultTolerance : ℝ := 1 / 10 ^ 5

/-- Definitional identity for `paperDefaultTolerance`. -/
theorem paperDefaultTolerance_def : paperDefaultTolerance = 1 / 10 ^ 5 := rfl

/-- Evaluation formula for `paperDefaultTolerance`. -/
@[simp, grind =]
theorem paperDefaultTolerance_eq : paperDefaultTolerance = 1 / 10 ^ 5 := rfl

/-- Paper default maximum iteration cap `100` (Section 3.1). -/
def paperDefaultMaxIter : ℕ := 100

/-- Definitional identity for `paperDefaultMaxIter`. -/
theorem paperDefaultMaxIter_def : paperDefaultMaxIter = 100 := rfl

/-- Evaluation formula for `paperDefaultMaxIter`. -/
@[simp, grind =]
theorem paperDefaultMaxIter_eq : paperDefaultMaxIter = 100 := rfl

/-- Paper stopping criterion `1 ≤ n ∧ |f (x n) - f (x (n - 1))| < tol` (Section 3.1). -/
def paperStoppingCriterion (f : ℝ → ℝ) (x : ℕ → ℝ) (tol : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ |f (x n) - f (x (n - 1))| < tol

/-- Definitional identity for `paperStoppingCriterion`. -/
theorem paperStoppingCriterion_def (f : ℝ → ℝ) (x : ℕ → ℝ) (tol : ℝ) (n : ℕ) :
    paperStoppingCriterion f x tol n = (1 ≤ n ∧ |f (x n) - f (x (n - 1))| < tol) := rfl

/-- Equivalence characterization of `paperStoppingCriterion`. -/
@[simp, grind =]
theorem paperStoppingCriterion_iff (f : ℝ → ℝ) (x : ℕ → ℝ) (tol : ℝ) (n : ℕ) :
    paperStoppingCriterion f x tol n ↔ 1 ≤ n ∧ |f (x n) - f (x (n - 1))| < tol := Iff.rfl

end TenLayerImpliedVolSolver
end Papers.arxiv_2207_09033
end
end

public section

noncomputable section

namespace Papers.arxiv_2207_09033
section TenLayerImpliedVolSolver

/-- Single forward-mode AD Newton--Raphson step for the 10-layer binomial call option price
`adPaperTenLayerCallPrice S₀ K r T`. -/
def paperTenLayerNewtonStep (S₀ K r T C σ : ℝ) : ℝ :=
  adNewtonStep (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C σ

/-- Definitional identity for `paperTenLayerNewtonStep`. -/
theorem paperTenLayerNewtonStep_def (S₀ K r T C : ℝ) :
    paperTenLayerNewtonStep S₀ K r T C =
      adNewtonStep (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C := by
  unfold paperTenLayerNewtonStep
  rfl

/-- Evaluation formula for `paperTenLayerNewtonStep`. -/
@[simp, grind =]
theorem paperTenLayerNewtonStep_apply (S₀ K r T C σ : ℝ) :
    paperTenLayerNewtonStep S₀ K r T C σ =
      adNewtonStep (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C σ := by
  unfold paperTenLayerNewtonStep
  rfl

attribute [irreducible] paperTenLayerNewtonStep

end TenLayerImpliedVolSolver
end Papers.arxiv_2207_09033
end
end

@[expose] public section

noncomputable section

open Filter Finset Metric Set
open scoped DualNumber NNReal Topology

namespace Papers.arxiv_2207_09033
section TenLayerImpliedVolSolver

/-- Forward-mode AD Newton--Raphson iterate sequence for the 10-layer binomial call option price
starting from `σ₀`. -/
def paperTenLayerNewtonIter (S₀ K r T C σ₀ : ℝ) (k : ℕ) : ℝ :=
  adNewtonIter (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C σ₀ k

/-- Definitional identity for `paperTenLayerNewtonIter`. -/
theorem paperTenLayerNewtonIter_def (S₀ K r T C σ₀ : ℝ) (k : ℕ) :
    paperTenLayerNewtonIter S₀ K r T C σ₀ k =
      adNewtonIter (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C σ₀ k := rfl

/-- Base case `k = 0` for `paperTenLayerNewtonIter`. -/
@[simp, grind =]
theorem paperTenLayerNewtonIter_zero (S₀ K r T C σ₀ : ℝ) :
    paperTenLayerNewtonIter S₀ K r T C σ₀ 0 = σ₀ := rfl

/-- Recursive step `k + 1` for `paperTenLayerNewtonIter`. -/
@[simp, grind =]
theorem paperTenLayerNewtonIter_succ (S₀ K r T C σ₀ : ℝ) (k : ℕ) :
    paperTenLayerNewtonIter S₀ K r T C σ₀ (k + 1) =
      paperTenLayerNewtonStep S₀ K r T C (paperTenLayerNewtonIter S₀ K r T C σ₀ k) := by
  rw [paperTenLayerNewtonIter_def, paperTenLayerNewtonStep_apply]
  exact adNewtonIter_succ (fun v ↦ adPaperTenLayerCallPrice S₀ K r T v) C σ₀ k

/-- Primal coordinate of `adPaperBinomCallPrice` equals `paperBinomCallPrice`. -/
theorem adPaperBinomCallPrice_fst (N : ℕ) (S₀ K r T v : ℝ) :
    (adPaperBinomCallPrice N S₀ K r T (dualVar v)).fst = paperBinomCallPrice N S₀ K r T v := by
  rw [adPaperBinomCallPrice_def, adLatticeBackwardPrice_zero_fst,
    paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
  simp only [dualConst_fst, adPaperLinearUpProb_fst, dualVar_fst, dualCallPayoff_fst,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, adBinomUp_fst, adBinomDown_fst,
    binomGrossRate_apply, paperLinearUpProb_apply, ProbabilityTheory.callPayoff_apply,
    binomUp_apply, binomDown_apply, neg_mul]

/-- Primal coordinate of `adPaperTenLayerCallPrice` equals `paperTenLayerCallPrice`. -/
theorem adPaperTenLayerCallPrice_fst (S₀ K r T v : ℝ) :
    (adPaperTenLayerCallPrice S₀ K r T (dualVar v)).fst =
      paperTenLayerCallPrice S₀ K r T v := by
  rw [adPaperTenLayerCallPrice_def, paperTenLayerCallPrice_apply]
  exact adPaperBinomCallPrice_fst 10 S₀ K r T v

private lemma quad_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hg : Monotone g := monotone_of_deriv_nonneg (by fun_prop) fun t ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2) (1 + t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ 1) / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      convert h1.add h2 using 1
      ring
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2))
        (Real.exp t - (1 + t)) t := (Real.hasDerivAt_exp t).sub hp
    change 0 ≤ deriv (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2)) t
    rw [hd.deriv]
    linarith [Real.add_one_le_exp t]
  have h0 : g 0 ≤ g x := hg hx
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma terminalNode_eq_exp (S₀ : ℝ) {j N : ℕ} (hj : j ≤ N) (σ dt : ℝ) :
    S₀ * binomUp σ dt ^ j * binomDown σ dt ^ (N - j) =
      S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √dt) := by
  rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_assoc S₀, ← Real.exp_add]
  congr 2
  rw [Nat.cast_sub hj]
  ring

private lemma paperBinomCallPrice_zero_rate_eq_sum (N : ℕ) (S₀ K T σ : ℝ) :
    paperBinomCallPrice N S₀ K 0 T σ =
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
        max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0 := by
  rw [paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
  have hR : binomGrossRate 0 (T / N) = 1 := by simp [binomGrossRate_apply]
  rw [hR, one_pow, inv_one, one_mul, paperLinearUpProb_zero_rate]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpow : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (N - j) = (1 / 2 : ℝ) ^ N := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hjN]
  rw [ProbabilityTheory.callPayoff_apply, terminalNode_eq_exp S₀ hjN σ (T / N),
    mul_assoc _ ((1 / 2 : ℝ) ^ j), hpow]

private lemma continuous_paperBinomCallPrice_zero_rate (N : ℕ) (S₀ K T : ℝ) :
    Continuous (paperBinomCallPrice N S₀ K 0 T) := by
  have heq : paperBinomCallPrice N S₀ K 0 T =
      fun σ ↦ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
        max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0 :=
    funext (paperBinomCallPrice_zero_rate_eq_sum N S₀ K T)
  rw [heq]
  have hterm : ∀ j : ℕ, Continuous (fun σ : ℝ ↦ (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
      max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0) :=
    fun j ↦ by fun_prop
  induction (range (N + 1)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hterm a).add ih

private lemma paperBinomCallPrice_zero_vol (N : ℕ) (S₀ K T : ℝ) :
    paperBinomCallPrice N S₀ K 0 T 0 = max (S₀ - K) 0 := by
  rw [paperBinomCallPrice_zero_rate_eq_sum]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [← sum_mul]
  have hsum : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N = 1 := by
    have h := add_pow (1 / 2 : ℝ) (1 / 2 : ℝ) N
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 from by norm_num, one_pow] at h
    conv_rhs => rw [h]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (N - j) = (1 / 2 : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hjN]
    rw [mul_comm _ (N.choose j : ℝ), ← hpow]
  rw [hsum, one_mul]

private lemma tendsto_paperBinomCallPrice_zero_rate_atTop {N : ℕ} (hN : 1 ≤ N)
    {S₀ : ℝ} (hS₀ : 0 < S₀) (K : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (paperBinomCallPrice N S₀ K 0 T) atTop atTop := by
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  have hsq : 0 < √(T / N) := Real.sqrt_pos.mpr hdt
  have hcoef : 0 < (N : ℝ) * √(T / N) := mul_pos (Nat.cast_pos.mpr hN) hsq
  have htop_exp : Tendsto (fun σ : ℝ ↦ Real.exp (((N : ℝ) * √(T / N)) * σ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hcoef)
  have htop_lin : Tendsto
      (fun σ : ℝ ↦ (1 / 2 : ℝ) ^ N * (S₀ * Real.exp (((N : ℝ) * √(T / N)) * σ) - K))
      atTop atTop := by
    simp only [sub_eq_add_neg]
    exact ((htop_exp.const_mul_atTop hS₀).atTop_add tendsto_const_nhds).const_mul_atTop
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N)
  refine tendsto_atTop_mono (fun σ ↦ ?_) htop_lin
  rw [paperBinomCallPrice_zero_rate_eq_sum]
  have hnonneg : ∀ j ∈ range (N + 1),
      0 ≤ (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
        max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0 :=
    fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (le_max_right _ _)
  have hsingle := single_le_sum hnonneg (self_mem_range_succ N)
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at hsingle
  have hexp_eq : (2 * (N : ℝ) - (N : ℝ)) * σ * √(T / N) = ((N : ℝ) * √(T / N)) * σ := by ring
  rw [hexp_eq] at hsingle
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hsingle

private lemma symmCallPayoff_le_and_lt {S₀ : ℝ} (hS₀ : 0 < S₀) (K : ℝ) {x₁ x₂ : ℝ}
    (hx₁ : 1 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    (max (S₀ * x₁ - K) 0 + max (S₀ * x₁⁻¹ - K) 0 ≤
      max (S₀ * x₂ - K) 0 + max (S₀ * x₂⁻¹ - K) 0) ∧
    (x₁ < x₂ → K < S₀ * x₁ →
      max (S₀ * x₁ - K) 0 + max (S₀ * x₁⁻¹ - K) 0 <
        max (S₀ * x₂ - K) 0 + max (S₀ * x₂⁻¹ - K) 0) := by
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one hx₁
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁₂
  have hsum_le : x₁ + x₁⁻¹ ≤ x₂ + x₂⁻¹ := by
    have hdiff : (x₂ + x₂⁻¹) - (x₁ + x₁⁻¹) = (x₂ - x₁) * (x₁ * x₂ - 1) / (x₁ * x₂) := by
      field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring
    have h12 : 1 ≤ x₁ * x₂ := by nlinarith
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hx₁₂) (sub_nonneg.mpr h12))
      (mul_pos hx₁_pos hx₂_pos).le]
  have hsum_lt : x₁ < x₂ → x₁ + x₁⁻¹ < x₂ + x₂⁻¹ := fun hlt ↦ by
    have hdiff : (x₂ + x₂⁻¹) - (x₁ + x₁⁻¹) = (x₂ - x₁) * (x₁ * x₂ - 1) / (x₁ * x₂) := by
      field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring
    have h12 : 1 < x₁ * x₂ := by nlinarith
    linarith [div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h12)) (mul_pos hx₁_pos hx₂_pos)]
  have h2 := le_max_left (S₀ * x₂ - K) 0
  have h2' := le_max_left (S₀ * x₂⁻¹ - K) 0
  refine ⟨?_, fun hlt hK1 ↦ ?_⟩
  · rcases le_total (S₀ * x₁) K with hK1 | hK1
    · have hS_le : S₀ * x₁⁻¹ ≤ S₀ * x₁ :=
        mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hx₁).trans hx₁) hS₀.le
      rw [max_eq_right (sub_nonpos.mpr hK1), max_eq_right (sub_nonpos.mpr (hS_le.trans hK1)),
        zero_add]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · rcases le_total (S₀ * x₁⁻¹) K with hK2 | hK2
      · rw [max_eq_right (sub_nonpos.mpr hK2), add_zero, max_eq_left (sub_nonneg.mpr hK1)]
        linarith [mul_le_mul_of_nonneg_left hx₁₂ hS₀.le, le_max_right (S₀ * x₂⁻¹ - K) 0]
      · rw [max_eq_left (sub_nonneg.mpr hK1), max_eq_left (sub_nonneg.mpr hK2)]
        nlinarith
  · have hK2 : K < S₀ * x₂ := lt_trans hK1 (mul_lt_mul_of_pos_left hlt hS₀)
    rw [max_eq_left (sub_nonneg.mpr hK1.le), max_eq_left (sub_nonneg.mpr hK2.le)]
    rcases le_total (S₀ * x₁⁻¹) K with hK1' | hK1'
    · rw [max_eq_right (sub_nonpos.mpr hK1'), add_zero]
      linarith [mul_lt_mul_of_pos_left hlt hS₀, le_max_right (S₀ * x₂⁻¹ - K) 0]
    · rw [max_eq_left (sub_nonneg.mpr hK1')]
      have := hsum_lt hlt
      nlinarith

private lemma strictMono_paperBinomCallPrice_zero_rate_of_lt {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T σ₁ σ₂ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hσ₁ : 0 ≤ σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hgt : max (S₀ - K) 0 < paperBinomCallPrice N S₀ K 0 T σ₁) :
    paperBinomCallPrice N S₀ K 0 T σ₁ < paperBinomCallPrice N S₀ K 0 T σ₂ := by
  have hsq : 0 < √(T / N) := Real.sqrt_pos.mpr (div_pos hT (Nat.cast_pos.mpr hN))
  have hpos1 : 0 < paperBinomCallPrice N S₀ K 0 T σ₁ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hK_top : K < S₀ * Real.exp ((N : ℝ) * σ₁ * √(T / N)) := by
    by_contra hle; push Not at hle
    have hzero : paperBinomCallPrice N S₀ K 0 T σ₁ ≤ 0 := by
      rw [paperBinomCallPrice_zero_rate_eq_sum]
      refine sum_nonpos fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h2j : 2 * (j : ℝ) - (N : ℝ) ≤ (N : ℝ) := by
        have : (j : ℝ) ≤ N := Nat.cast_le.mpr hjN; linarith
      have harg : (2 * (j : ℝ) - (N : ℝ)) * σ₁ * √(T / N) ≤ (N : ℝ) * σ₁ * √(T / N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j hσ₁) hsq.le
      rw [max_eq_right (sub_nonpos.mpr
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hS₀.le).trans hle)), mul_zero]
    linarith
  have hdouble : ∀ σ : ℝ, 2 * paperBinomCallPrice N S₀ K 0 T σ =
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
        (max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0 +
          max (S₀ * Real.exp (-((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N))) - K) 0) := by
    intro σ; rw [paperBinomCallPrice_zero_rate_eq_sum]
    let g : ℕ → ℝ := fun j ↦ (N.choose j : ℝ) * (1 / 2 : ℝ) ^ N *
      max (S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) - K) 0
    rw [two_mul]
    conv_lhs => rhs; rw [← sum_range_reflect g (N + 1)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (N.choose (N - j) : ℝ) = (N.choose j : ℝ) := by exact_mod_cast Nat.choose_symm hjN
    have hexp : (2 * ((N - j : ℕ) : ℝ) - (N : ℝ)) * σ * √(T / N) =
        -((2 * (j : ℝ) - (N : ℝ)) * σ * √(T / N)) := by rw [Nat.cast_sub hjN]; ring
    dsimp only [g]; simp only [Nat.add_sub_cancel]; rw [hch, hexp]; ring
  suffices hlt2 : 2 * paperBinomCallPrice N S₀ K 0 T σ₁ < 2 * paperBinomCallPrice N S₀ K 0 T σ₂ by
    linarith
  rw [hdouble σ₁, hdouble σ₂]
  refine sum_lt_sum (fun j hj ↦ ?_) ⟨N, self_mem_range_succ N, ?_⟩
  · have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (N - j) j with hle | hle
    · have hd : (2 * (j : ℝ) - (N : ℝ)) = ((j - (N - j) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_sub hjN]; ring
      rw [hd, Real.exp_neg, Real.exp_neg]
      exact (symmCallPayoff_le_and_lt hS₀ K (Real.one_le_exp (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ₁₂.le (Nat.cast_nonneg _)) hsq.le))).1
    · have hd : (2 * (j : ℝ) - (N : ℝ)) = -(((N - j) - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_sub hjN]; ring
      rw [hd, neg_mul, neg_mul, neg_mul, neg_mul, neg_neg, neg_neg, Real.exp_neg, Real.exp_neg,
        add_comm (max (S₀ * (Real.exp (((N - j - j : ℕ) : ℝ) * σ₁ * √(T / N)))⁻¹ - K) 0),
        add_comm (max (S₀ * (Real.exp (((N - j - j : ℕ) : ℝ) * σ₂ * √(T / N)))⁻¹ - K) 0)]
      exact (symmCallPayoff_le_and_lt hS₀ K (Real.one_le_exp (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ₁₂.le (Nat.cast_nonneg _)) hsq.le))).1
  · simp only [Nat.choose_self, Nat.cast_one, one_mul]
    refine mul_lt_mul_of_pos_left ?_ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N)
    have h2N : (2 * (N : ℝ) - (N : ℝ)) = (N : ℝ) := by ring
    rw [h2N, Real.exp_neg, Real.exp_neg]
    have hexp_lt : Real.exp ((N : ℝ) * σ₁ * √(T / N)) < Real.exp ((N : ℝ) * σ₂ * √(T / N)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hσ₁₂ (Nat.cast_pos.mpr hN)) hsq)
    exact (symmCallPayoff_le_and_lt hS₀ K (Real.one_le_exp (by positivity))
      hexp_lt.le).2 hexp_lt hK_top

/-- **Existence and uniqueness of zero-rate `N`-layer binomial implied volatility**: for `1 ≤ N`,
`0 < S₀`, `0 < T`, and any call price `C > max (S₀ - K) 0`, there exists a unique `σ > 0` such
that `paperBinomCallPrice N S₀ K 0 T σ = C`. -/
theorem existsUnique_paperBinomImpliedVol_zero_rate {N : ℕ} (hN : 1 ≤ N)
    {S₀ K T C : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hC : max (S₀ - K) 0 < C) :
    ∃! σ ∈ Set.Ioi 0, paperBinomCallPrice N S₀ K 0 T σ = C := by
  have hb_ev : ∀ᶠ σ in atTop, C < paperBinomCallPrice N S₀ K 0 T σ ∧ 0 ≤ σ :=
    ((tendsto_paperBinomCallPrice_zero_rate_atTop hN hS₀ K hT).eventually
      (eventually_gt_atTop C)).and (eventually_ge_atTop 0)
  obtain ⟨b, hb_gt, hb0⟩ := hb_ev.exists
  have h0 : paperBinomCallPrice N S₀ K 0 T 0 = max (S₀ - K) 0 :=
    paperBinomCallPrice_zero_vol N S₀ K T
  obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Icc hb0
    (continuous_paperBinomCallPrice_zero_rate N S₀ K T).continuousOn ⟨h0.le.trans hC.le, hb_gt.le⟩
  have hσ_pos : σ ∈ Set.Ioi (0 : ℝ) := by
    rcases eq_or_lt_of_le hσ_mem.1 with h0_eq | hpos
    · exfalso; rw [← h0_eq, h0] at hσ_eq; linarith
    · exact hpos
  refine ⟨σ, ⟨hσ_pos, hσ_eq⟩, fun σ' ⟨hσ'_pos, hσ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy σ' σ with hlt | rfl | hgt
  · linarith [strictMono_paperBinomCallPrice_zero_rate_of_lt hN hS₀ hT
      (le_of_lt hσ'_pos) hlt (by rwa [hσ'_eq])]
  · rfl
  · linarith [strictMono_paperBinomCallPrice_zero_rate_of_lt hN hS₀ hT
      (le_of_lt hσ_pos) hgt (by rwa [hσ_eq])]

/-- **Existence and uniqueness of zero-rate 10-layer binomial implied volatility**: for `0 < S₀`,
`0 < T`, and any call price `C > max (S₀ - K) 0`, there exists a unique `σ > 0` such that
`paperTenLayerCallPrice S₀ K 0 T σ = C`. -/
theorem existsUnique_paperTenLayerImpliedVol_zero_rate
    {S₀ K T C : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hC : max (S₀ - K) 0 < C) :
    ∃! σ ∈ Set.Ioi 0, paperTenLayerCallPrice S₀ K 0 T σ = C := by
  simpa only [paperTenLayerCallPrice_apply] using
    existsUnique_paperBinomImpliedVol_zero_rate (N := 10) (by omega) hS₀ hT hC

private lemma adPaperBinomCallPrice_zero_rate_eq (N : ℕ) (S₀ K T v : ℝ) :
    adPaperBinomCallPrice N S₀ K 0 T (dualVar v) =
      dualConst (1 / 2 ^ N) * ∑ j ∈ range (N + 1),
        (N.choose j : DualNumber ℝ) *
          dualCallPayoff K
            (dualConst S₀ * adBinomUp (T / N) (dualVar v) ^ j *
              adBinomDown (T / N) (dualVar v) ^ (N - j)) := by
  let dt : ℝ := T / N
  rw [adPaperBinomCallPrice_def, adLatticeBackwardPrice_zero_eq_sum]
  have hR1 : dualInv (dualConst (Real.exp (0 * dt))) = 1 := by
    ext <;> simp [dualInv_fst, dualInv_snd, dualConst_fst, dualConst_snd]
  have hq1 : adPaperLinearUpProb 0 dt (dualVar v) = dualConst (1 / 2) := by
    ext <;> simp [adPaperLinearUpProb_fst, adPaperLinearUpProb_snd]
  rw [hR1, one_pow, one_mul, hq1, mul_sum]
  have hconst_pow : ∀ (c : ℝ) (k : ℕ), dualConst c ^ k = dualConst (c ^ k) :=
    fun c k ↦ (map_pow (TrivSqZeroExt.inlHom ℝ ℝ) c k).symm
  have hconst_mul : ∀ a b : ℝ, dualConst a * dualConst b = dualConst (a * b) :=
    fun a b ↦ (map_mul (TrivSqZeroExt.inlHom ℝ ℝ) a b).symm
  have h1sub : (1 - dualConst (1 / 2)) = dualConst (1 / 2) := by
    ext <;> simp [dualConst_fst, dualConst_snd]; ring
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hhalf : dualConst (1 / 2) ^ j * (1 - dualConst (1 / 2)) ^ (N - j) =
      dualConst (1 / 2 ^ N) := by
    rw [h1sub, hconst_pow, hconst_pow, hconst_mul, ← pow_add, Nat.add_sub_of_le hjN]
    congr 1; exact one_div_pow (2 : ℝ) N
  let payj := dualCallPayoff K
    (dualConst S₀ * adBinomUp dt (dualVar v) ^ j * adBinomDown dt (dualVar v) ^ (N - j))
  calc (N.choose j : DualNumber ℝ) * dualConst (1 / 2) ^ j *
        (1 - dualConst (1 / 2)) ^ (N - j) * payj
      = (dualConst (1 / 2) ^ j * (1 - dualConst (1 / 2)) ^ (N - j)) *
          ((N.choose j : DualNumber ℝ) * payj) := by ring
    _ = dualConst (1 / 2 ^ N) * ((N.choose j : DualNumber ℝ) * payj) := by rw [hhalf]

private lemma adTerminalStock_fst_snd (S₀ dt : ℝ) {j N : ℕ} (hj : j ≤ N) (v : ℝ) :
    let Z := dualConst S₀ * adBinomUp dt (dualVar v) ^ j * adBinomDown dt (dualVar v) ^ (N - j)
    Z.fst = S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * v * √dt) ∧
      Z.snd = S₀ * ((2 * (j : ℝ) - (N : ℝ)) * √dt) *
        Real.exp ((2 * (j : ℝ) - (N : ℝ)) * v * √dt) := by
  intro Z
  have hpow_eq : ∀ u : ℝ,
      S₀ * Real.exp (u * √dt) ^ j * Real.exp (-(u * √dt)) ^ (N - j) =
        S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * u * √dt) := fun u ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc S₀, ← Real.exp_add]
    congr 2; rw [Nat.cast_sub hj]; ring
  have hstock :=
    ((isDualDeriv_const S₀ v).mul ((isDualDeriv_adBinomUp dt v).pow j)).mul
      ((isDualDeriv_adBinomDown dt v).pow (N - j))
  refine ⟨?_, ?_⟩
  · have h1 := hstock.1; dsimp only at h1; rwa [hpow_eq v] at h1
  · have h1 : HasDerivAt
        (fun u ↦ S₀ * Real.exp ((2 * (j : ℝ) - (N : ℝ)) * u * √dt))
        (S₀ * ((2 * (j : ℝ) - (N : ℝ)) * √dt) *
          Real.exp ((2 * (j : ℝ) - (N : ℝ)) * v * √dt)) v := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (2 * (j : ℝ) - (N : ℝ)) * u * √dt)
          ((2 * (j : ℝ) - (N : ℝ)) * √dt) v := by
        simpa using ((hasDerivAt_id v).const_mul (2 * (j : ℝ) - (N : ℝ))).mul_const √dt
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul S₀
    exact (hstock.2.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hpow_eq u).symm)).unique h1

/-- Closed-form sum formula for the forward-mode AD volatility derivative
`(adPaperTenLayerCallPrice S₀ K 0 T (dualVar v)).snd` at zero risk-free rate `r = 0`. -/
theorem paperTenLayer_zero_rate_snd_eq (S₀ K T v : ℝ) :
    (adPaperTenLayerCallPrice S₀ K 0 T (dualVar v)).snd =
      (1 / 2 ^ 10) * ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) *
        (if K < S₀ * Real.exp ((2 * (j : ℝ) - 10) * v * √(T / 10)) then
          S₀ * ((2 * (j : ℝ) - 10) * √(T / 10)) *
            Real.exp ((2 * (j : ℝ) - 10) * v * √(T / 10))
        else if S₀ * Real.exp ((2 * (j : ℝ) - 10) * v * √(T / 10)) < K then 0
        else max (S₀ * ((2 * (j : ℝ) - 10) * √(T / 10)) *
          Real.exp ((2 * (j : ℝ) - 10) * v * √(T / 10))) 0) := by
  rw [adPaperTenLayerCallPrice_def, adPaperBinomCallPrice_zero_rate_eq 10 S₀ K T v,
    DualNumber.snd_mul, dualConst_fst, dualConst_snd, zero_mul, add_zero]
  congr 1
  have hsnd_sum : ∀ (s : Finset ℕ) (g : ℕ → DualNumber ℝ),
      (∑ j ∈ s, g j).snd = ∑ j ∈ s, (g j).snd :=
    fun s g ↦ map_sum (TrivSqZeroExt.sndHom ℝ ℝ) g s
  rw [hsnd_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  obtain ⟨hfst, hsnd⟩ := adTerminalStock_fst_snd S₀ (T / (10 : ℕ)) hj10 v
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
    zero_mul, add_zero]
  simp only [dualCallPayoff_snd]
  rw [hfst, hsnd]
  norm_num

private lemma two_mul_sum_choose_ten (f : ℕ → ℝ) :
    2 * ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * f j =
      ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * (f j + f (10 - j)) := by
  let g : ℕ → ℝ := fun j ↦ (Nat.choose 10 j : ℝ) * f j
  rw [two_mul]
  conv_lhs => rhs; rw [← sum_range_reflect g 11]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hch : (Nat.choose 10 (10 - j) : ℝ) = (Nat.choose 10 j : ℝ) := by
    exact_mod_cast Nat.choose_symm hj10
  dsimp only [g]
  rw [hch]
  ring

private lemma isDualDeriv_adPaperTenLayerCallPrice_of_ne_or_eq (S₀ K r T σ : ℝ)
    (hσ : σ ≠ 0)
    (hstrike : ∀ j ≤ 10,
      (S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K) ∨
        (S₀ = K ∧ j = 5)) :
    IsDualDeriv (fun v ↦ adPaperTenLayerCallPrice S₀ K r T (dualVar v))
      (fun v ↦ (adPaperTenLayerCallPrice S₀ K r T (dualVar v)).fst) σ := by
  let dt : ℝ := T / 10
  have hR := isDualDeriv_const (Real.exp (r * dt)) σ
  have hq := isDualDeriv_adPaperLinearUpProb r dt hσ
  have hu := isDualDeriv_adBinomUp dt σ
  have hd := isDualDeriv_adBinomDown dt σ
  have hp : ∀ j ≤ 10,
      IsDualDeriv
        (fun v ↦ dualCallPayoff K
          (dualConst S₀ * adBinomUp dt (dualVar v) ^ j * adBinomDown dt (dualVar v) ^ (10 - j)))
        (fun v ↦ max
          (S₀ * Real.exp (v * √dt) ^ j * Real.exp (-(v * √dt)) ^ (10 - j) - K) 0) σ := by
    intro j hj
    have hstock := ((isDualDeriv_const S₀ σ).mul (hu.pow j)).mul (hd.pow (10 - j))
    rcases hstrike j hj with hne | ⟨rfl, rfl⟩
    · have hne' : S₀ * Real.exp (σ * √dt) ^ j * Real.exp (-(σ * √dt)) ^ (10 - j) ≠ K := by
        simpa only [dt, neg_mul] using hne
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hstock.callPayoff_of_lt K hlt
      · exact hstock.callPayoff_of_gt K hgt
    · refine hstock.callPayoff_of_const_eq S₀ fun v ↦ ?_
      have h5 : (10 - 5 : ℕ) = 5 := rfl
      rw [h5, mul_assoc S₀, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_pow, mul_one]
  simpa [adPaperTenLayerCallPrice_def, adPaperBinomCallPrice_def, dt] using
    isDualDeriv_adLatticeBackwardPrice hR (Real.exp_ne_zero _) (fun _ ↦ rfl) hq
      (fun v ↦ by simp [adPaperLinearUpProb_fst]) hp (fun j v ↦ by simp)

private lemma exists_closedBall_node_sign_const (S₀ K s σStar : ℝ) (n : ℕ)
    (hstrike : ∀ j < n,
      (S₀ * Real.exp ((2 * (j : ℝ) - 10) * σStar * s) ≠ K) ∨ (S₀ = K ∧ j = 5)) :
    ∃ r > 0, ∀ j < n, ∀ v ∈ Metric.closedBall σStar r,
      (K < S₀ * Real.exp ((2 * (j : ℝ) - 10) * v * s) ↔
        K < S₀ * Real.exp ((2 * (j : ℝ) - 10) * σStar * s)) ∧
      (S₀ * Real.exp ((2 * (j : ℝ) - 10) * v * s) < K ↔
        S₀ * Real.exp ((2 * (j : ℝ) - 10) * σStar * s) < K) := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨r₁, hr₁, hm⟩ := ih (fun j hj ↦ hstrike j (Nat.lt_succ_of_lt hj))
    let node : ℝ → ℝ := fun v ↦ S₀ * Real.exp ((2 * (m : ℝ) - 10) * v * s)
    have hcont : ContinuousAt node σStar :=
      (Continuous.const_mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const)) _).continuousAt
    obtain ⟨r₂, hr₂, hr₂_prop⟩ : ∃ r₂ > 0, ∀ v ∈ Metric.closedBall σStar r₂,
        (K < node v ↔ K < node σStar) ∧ (node v < K ↔ node σStar < K) := by
      rcases lt_trichotomy (node σStar) K with hlt | heq | hgt
      · obtain ⟨δ, hδ, hball⟩ :=
          Metric.continuousAt_iff.mp hcont (K - node σStar) (sub_pos.mpr hlt)
        refine ⟨δ / 2, half_pos hδ, fun v hv ↦ ?_⟩
        have hdist : dist v σStar < δ :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hδ)
        have hv_lt : node v < K := by
          have := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hdist)).2
          linarith
        exact ⟨⟨fun h ↦ absurd h (not_lt.mpr hv_lt.le), fun h ↦ absurd h (not_lt.mpr hlt.le)⟩,
          ⟨fun _ ↦ hlt, fun _ ↦ hv_lt⟩⟩
      · rcases hstrike m (Nat.lt_succ_self m) with hne | ⟨rfl, rfl⟩
        · exact absurd heq hne
        · refine ⟨1, zero_lt_one, fun v _ ↦ ?_⟩
          have hnode5 : ∀ u : ℝ, node u = S₀ := fun u ↦ by dsimp only [node]; norm_num
          rw [hnode5 v, hnode5 σStar]; exact ⟨Iff.rfl, Iff.rfl⟩
      · obtain ⟨δ, hδ, hball⟩ :=
          Metric.continuousAt_iff.mp hcont (node σStar - K) (sub_pos.mpr hgt)
        refine ⟨δ / 2, half_pos hδ, fun v hv ↦ ?_⟩
        have hdist : dist v σStar < δ :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hδ)
        have hv_gt : K < node v := by
          have := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hdist)).1
          linarith
        exact ⟨⟨fun _ ↦ hgt, fun _ ↦ hv_gt⟩,
          ⟨fun h ↦ absurd h (not_lt.mpr hv_gt.le), fun h ↦ absurd h (not_lt.mpr hgt.le)⟩⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun j hj v hv ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
    · exact hm j hjm v (Metric.closedBall_subset_closedBall (min_le_left _ _) hv)
    · exact hr₂_prop v (Metric.closedBall_subset_closedBall (min_le_right _ _) hv)

private lemma abs_exp_sub_exp_le_of_le {u w M : ℝ} (hu : u ≤ M) (hw : w ≤ M) :
    |Real.exp u - Real.exp w| ≤ Real.exp M * |u - w| := by
  suffices h : ∀ a b : ℝ, a ≤ M → b ≤ M → b ≤ a → Real.exp a - Real.exp b ≤ Real.exp M * (a - b) by
    rcases le_total w u with hwu | huw
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hwu)),
        abs_of_nonneg (sub_nonneg.mpr hwu)]
      exact h u w hu hw hwu
    · rw [abs_sub_comm (Real.exp u) (Real.exp w), abs_sub_comm u w,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huw)),
        abs_of_nonneg (sub_nonneg.mpr huw)]
      exact h w u hw hu huw
  intro a b ha _ hba
  have h1 : 1 - Real.exp (-(a - b)) ≤ a - b := by linarith [Real.add_one_le_exp (-(a - b))]
  have h2 : 0 ≤ 1 - Real.exp (-(a - b)) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -(a - b) ≤ 0)]
  have hexp_eq : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (-(a - b))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hexp_eq]
  exact mul_le_mul (Real.exp_le_exp.mpr ha) h1 h2 (Real.exp_pos M).le

private lemma pair_exp_deriv_nonneg {S₀ K a σStar y : ℝ} (hS₀ : 0 < S₀) (ha : 0 < a)
    (hσStar : 0 < σStar) (hy : 0 < y) :
    (K < S₀ * Real.exp (a * σStar) →
      S₀ * a * (Real.exp (a * y) - Real.exp (-(a * y))) ≤
        (if K < S₀ * Real.exp (a * σStar) then S₀ * a * Real.exp (a * y) else 0) +
        (if K < S₀ * Real.exp (-(a * σStar)) then -(S₀ * a * Real.exp (-(a * y))) else 0)) ∧
    0 ≤ (if K < S₀ * Real.exp (a * σStar) then S₀ * a * Real.exp (a * y) else 0) +
        (if K < S₀ * Real.exp (-(a * σStar)) then -(S₀ * a * Real.exp (-(a * y))) else 0) := by
  have hlow : S₀ * a * (Real.exp (a * y) - Real.exp (-(a * y))) ≤ S₀ * a * Real.exp (a * y) := by
    have hexp_pos : 0 < Real.exp (-(a * y)) := Real.exp_pos _
    nlinarith [mul_pos hS₀ ha]
  have hdiff_pos : 0 < S₀ * a * (Real.exp (a * y) - Real.exp (-(a * y))) := by
    have h1 : Real.exp (-(a * y)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h2 : 1 < Real.exp (a * y) := Real.one_lt_exp_iff.mpr (by nlinarith)
    nlinarith [mul_pos hS₀ ha]
  have heq_sub : S₀ * a * (Real.exp (a * y) - Real.exp (-(a * y))) =
      S₀ * a * Real.exp (a * y) + -(S₀ * a * Real.exp (-(a * y))) := by ring
  by_cases h1 : K < S₀ * Real.exp (a * σStar) <;>
    by_cases h2 : K < S₀ * Real.exp (-(a * σStar))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact ⟨fun _ ↦ heq_sub.le, le_trans hdiff_pos.le heq_sub.le⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      add_zero]
    exact ⟨fun _ ↦ hlow, le_trans hdiff_pos.le hlow⟩
  · exfalso
    exact h1 (lt_trans h2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hS₀))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      add_zero]
    exact ⟨fun h ↦ absurd h h1, le_rfl⟩

private lemma exists_paperTenLayer_ad_smooth_basin {S₀ K T σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hstrike : ∀ j ≤ 10,
      (S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ K) ∨
        (S₀ = K ∧ j = 5))
    (hhigh : K < S₀ * binomUp σStar (T / 10) ^ 10) :
    ∃ r > 0, ∃ vMin > 0, ∃ L : ℝ≥0,
      (∀ y ∈ Metric.closedBall σStar r, 0 < y) ∧
      (∀ y ∈ Metric.closedBall σStar r,
        IsDualDeriv (fun v ↦ adPaperTenLayerCallPrice S₀ K 0 T (dualVar v))
          (paperTenLayerCallPrice S₀ K 0 T) y) ∧
      LipschitzOnWith L (fun y ↦ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar y)).snd)
        (Metric.closedBall σStar r) ∧
      (∀ y ∈ Metric.closedBall σStar r,
        vMin ≤ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar y)).snd) := by
  let dt : ℝ := T / 10
  have hdt : 0 < dt := by positivity
  let s : ℝ := √dt
  have hs : 0 < s := Real.sqrt_pos.mpr hdt
  let node : ℕ → ℝ → ℝ := fun j v ↦ S₀ * Real.exp ((2 * (j : ℝ) - 10) * v * s)
  have hnode_eq : ∀ j ≤ 10, ∀ v : ℝ,
      S₀ * binomUp v dt ^ j * binomDown v dt ^ (10 - j) = node j v :=
    fun j hj v ↦ terminalNode_eq_exp S₀ hj v dt
  have hstrike' : ∀ j < 11, (node j σStar ≠ K) ∨ (S₀ = K ∧ j = 5) := fun j hj ↦ by
    have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp hj
    rw [← hnode_eq j hj10 σStar]; exact hstrike j hj10
  obtain ⟨r₁, hr₁, hr₁_prop⟩ := exists_closedBall_node_sign_const S₀ K s σStar 11 hstrike'
  let r : ℝ := min (σStar / 2) r₁
  have hr : 0 < r := lt_min (half_pos hσStar) hr₁
  have hy_half : ∀ y ∈ Metric.closedBall σStar r, σStar / 2 ≤ y := fun y hy ↦ by
    have hle : |y - σStar| ≤ σStar / 2 :=
      le_trans (by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hy) (min_le_left _ _)
    linarith [(abs_le.mp hle).1]
  have hy_pos : ∀ y ∈ Metric.closedBall σStar r, 0 < y :=
    fun y hy ↦ lt_of_lt_of_le (half_pos hσStar) (hy_half y hy)
  have hy_dual : ∀ y ∈ Metric.closedBall σStar r,
      IsDualDeriv (fun v ↦ adPaperTenLayerCallPrice S₀ K 0 T (dualVar v))
        (paperTenLayerCallPrice S₀ K 0 T) y := by
    intro y hy
    have hy1 := Metric.closedBall_subset_closedBall (min_le_right _ _) hy
    have hstrike_y : ∀ j ≤ 10,
        (S₀ * Real.exp (y * √dt) ^ j * Real.exp (-y * √dt) ^ (10 - j) ≠ K) ∨
          (S₀ = K ∧ j = 5) := by
      intro j hj
      have hj11 : j < 11 := Nat.lt_succ_of_le hj
      have hnode_y : S₀ * Real.exp (y * √dt) ^ j * Real.exp (-y * √dt) ^ (10 - j) = node j y := by
        simpa only [binomUp_apply, binomDown_apply, neg_mul] using hnode_eq j hj y
      rw [hnode_y]
      rcases hstrike' j hj11 with hne | h5
      · left; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ((hr₁_prop j hj11 y hy1).2.mpr hlt).ne
        · exact ((hr₁_prop j hj11 y hy1).1.mpr hgt).ne'
      · exact Or.inr h5
    exact (isDualDeriv_adPaperTenLayerCallPrice_of_ne_or_eq S₀ K 0 T y
      (hy_pos y hy).ne' hstrike_y).congr_func (adPaperTenLayerCallPrice_fst S₀ K 0 T)
  let term : ℕ → ℝ → ℝ := fun j v ↦
    if K < node j σStar then
      S₀ * ((2 * (j : ℝ) - 10) * s) * Real.exp ((2 * (j : ℝ) - 10) * v * s)
    else 0
  have hsnd_eq : ∀ y ∈ Metric.closedBall σStar r,
      (adPaperTenLayerCallPrice S₀ K 0 T (dualVar y)).snd =
        (1 / 2 ^ 10) * ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * term j y := by
    intro y hy
    have hy1 := Metric.closedBall_subset_closedBall (min_le_right _ _) hy
    rw [paperTenLayer_zero_rate_snd_eq]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hj11 : j < 11 := mem_range.mp hj
    dsimp only [term]
    change _ * (if K < node j y then _ else if node j y < K then 0 else _) =
      _ * (if K < node j σStar then _ else 0)
    congr 1
    by_cases hgt : K < node j σStar
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hr₁_prop j hj11 y hy1).1.mpr hgt)),
        ite_eq_left_of_eq_true _ _ (eq_true hgt)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)]
      rcases lt_or_eq_of_le (not_lt.mp hgt) with hlt | heq
      · have hlt_y := (hr₁_prop j hj11 y hy1).2.mpr hlt
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hlt_y.le)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt_y)]
      · rcases hstrike' j hj11 with hne | ⟨rfl, rfl⟩
        · exact absurd heq hne
        · norm_num [node]
  let vMin : ℝ := (1 / 2 ^ 11 : ℝ) * S₀ * (10 * s) *
    (Real.exp (10 * s * (σStar / 2)) - Real.exp (-(10 * s * (σStar / 2))))
  have hvMin_pos : 0 < vMin := by
    have hdiff : 0 < Real.exp (10 * s * (σStar / 2)) - Real.exp (-(10 * s * (σStar / 2))) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 10 * s * (σStar / 2))),
        Real.one_lt_exp_iff.mpr (by positivity : 0 < 10 * s * (σStar / 2))]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hS₀) (mul_pos (by norm_num) hs)) hdiff
  have hvMin_le : ∀ y ∈ Metric.closedBall σStar r,
      vMin ≤ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar y)).snd := by
    intro y hy
    rw [hsnd_eq y hy]
    have hyp : 0 < y := hy_pos y hy
    have hpair_above5 : ∀ j : ℕ, 5 < j → j ≤ 10 →
        (K < node j σStar →
          S₀ * ((2 * (j : ℝ) - 10) * s) *
            (Real.exp ((2 * (j : ℝ) - 10) * s * y) -
              Real.exp (-((2 * (j : ℝ) - 10) * s * y))) ≤
          term j y + term (10 - j) y) ∧
        0 ≤ term j y + term (10 - j) y := by
      intro j hj5 hj10
      let a : ℝ := (2 * (j : ℝ) - 10) * s
      have ha : 0 < a := mul_pos (by have : (5 : ℝ) < j := Nat.cast_lt.mpr hj5; linarith) hs
      have hnode_j : node j σStar = S₀ * Real.exp (a * σStar) := by
        dsimp only [node, a]; rw [mul_right_comm _ σStar s]
      have hnode_sub : node (10 - j) σStar = S₀ * Real.exp (-(a * σStar)) := by
        dsimp only [node, a]; rw [Nat.cast_sub hj10]; congr 2; ring
      have hterm_j : term j y =
          if K < S₀ * Real.exp (a * σStar) then S₀ * a * Real.exp (a * y) else 0 := by
        dsimp only [term, a]; rw [← hnode_j]; congr 1; rw [mul_right_comm _ y s]
      have hterm_sub : term (10 - j) y =
          if K < S₀ * Real.exp (-(a * σStar)) then -(S₀ * a * Real.exp (-(a * y))) else 0 := by
        dsimp only [term]; rw [← hnode_sub]
        have harg : (2 * ((10 - j : ℕ) : ℝ) - 10) * y * s = -(a * y) := by
          dsimp only [a]; rw [Nat.cast_sub hj10]; ring
        have hcoef : (2 * ((10 - j : ℕ) : ℝ) - 10) * s = -a := by
          dsimp only [a]; rw [Nat.cast_sub hj10]; ring
        rw [harg, hcoef]; split_ifs <;> [ring; rfl]
      rw [hterm_j, hterm_sub, hnode_j]
      exact pair_exp_deriv_nonneg hS₀ ha hσStar hyp
    have hpair_nonneg : ∀ j ∈ range 11,
        0 ≤ (Nat.choose 10 j : ℝ) * (term j y + term (10 - j) y) := by
      intro j hj
      have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rcases lt_trichotomy j 5 with hj5 | rfl | hj5
      · have h := (hpair_above5 (10 - j) (by omega) (by omega)).2
        rwa [show 10 - (10 - j) = j by omega, add_comm] at h
      · have h5 : term 5 y = 0 := by dsimp only [term]; norm_num
        rw [show (10 - 5 : ℕ) = 5 from rfl, h5, add_zero]
      · exact (hpair_above5 j hj5 hj10).2
    have h10_gt : K < node 10 σStar := by
      have := hnode_eq 10 le_rfl σStar
      simp only [Nat.sub_self, pow_zero, mul_one] at this; rwa [← this]
    have h10_bound : S₀ * (10 * s) *
        (Real.exp (10 * s * y) - Real.exp (-(10 * s * y))) ≤ term 10 y + term 0 y := by
      have h := (hpair_above5 10 (by omega) le_rfl).1 h10_gt
      rwa [show (2 * ((10 : ℕ) : ℝ) - 10) * s = 10 * s by norm_num] at h
    have hmono_exp : Real.exp (10 * s * (σStar / 2)) - Real.exp (-(10 * s * (σStar / 2))) ≤
        Real.exp (10 * s * y) - Real.exp (-(10 * s * y)) := by
      have hyh := hy_half y hy
      linarith [Real.exp_le_exp.mpr (by nlinarith : 10 * s * (σStar / 2) ≤ 10 * s * y),
        Real.exp_le_exp.mpr (by nlinarith : -(10 * s * y) ≤ -(10 * s * (σStar / 2)))]
    have h10_vMin : S₀ * (10 * s) *
        (Real.exp (10 * s * (σStar / 2)) - Real.exp (-(10 * s * (σStar / 2)))) ≤
        (Nat.choose 10 10 : ℝ) * (term 10 y + term (10 - 10) y) := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      exact (mul_le_mul_of_nonneg_left hmono_exp (by positivity)).trans h10_bound
    have hsum_ge := h10_vMin.trans (single_le_sum hpair_nonneg (self_mem_range_succ 10))
    rw [← two_mul_sum_choose_ten (fun j ↦ term j y)] at hsum_ge
    have hvMin_eq : vMin = (1 / 2 ^ 10) * ((1 / 2) * (S₀ * (10 * s) *
        (Real.exp (10 * s * (σStar / 2)) - Real.exp (-(10 * s * (σStar / 2)))))) := by
      dsimp only [vMin]; ring
    rw [hvMin_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let c : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - 10) * s
  let L_real : ℝ := (1 / 2 ^ 10) * ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) *
    (S₀ * |c j| * (Real.exp (|c j| * (|σStar| + r)) * |c j|))
  have hL_nonneg : 0 ≤ L_real :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ by positivity)
  refine ⟨r, hr, vMin, hvMin_pos, L_real.toNNReal, hy_pos, hy_dual, ?_, hvMin_le⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal L_real hL_nonneg, Real.dist_eq, Real.dist_eq, hsnd_eq x hx, hsnd_eq y hy,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 10)]
  have hx_abs : |x| ≤ |σStar| + r := by
    have h1 : |x - σStar| ≤ r := by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hx
    linarith [abs_sub_abs_le_abs_sub x σStar]
  have hy_abs : |y| ≤ |σStar| + r := by
    have h1 : |y - σStar| ≤ r := by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hy
    linarith [abs_sub_abs_le_abs_sub y σStar]
  have hsum_le : |∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * term j x -
      ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * term j y| ≤
      ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) *
        (S₀ * |c j| * (Real.exp (|c j| * (|σStar| + r)) * |c j|)) * |x - y| := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    dsimp only [term]
    split_ifs
    · have hcx : c j * x ≤ |c j| * (|σStar| + r) := by
        calc c j * x ≤ |c j * x| := le_abs_self _
          _ = |c j| * |x| := abs_mul _ _
          _ ≤ |c j| * (|σStar| + r) := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _)
      have hcy : c j * y ≤ |c j| * (|σStar| + r) := by
        calc c j * y ≤ |c j * y| := le_abs_self _
          _ = |c j| * |y| := abs_mul _ _
          _ ≤ |c j| * (|σStar| + r) := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
      have hargx : (2 * (j : ℝ) - 10) * x * s = c j * x := by dsimp only [c]; ring
      have hargy : (2 * (j : ℝ) - 10) * y * s = c j * y := by dsimp only [c]; ring
      have h1 : S₀ * ((2 * (j : ℝ) - 10) * s) * Real.exp (c j * x) -
          S₀ * ((2 * (j : ℝ) - 10) * s) * Real.exp (c j * y) =
          S₀ * c j * (Real.exp (c j * x) - Real.exp (c j * y)) := by dsimp only [c]; ring
      have hcdiff : |c j * x - c j * y| = |c j| * |x - y| := by rw [← mul_sub, abs_mul]
      rw [hargx, hargy, h1, abs_mul, abs_mul, abs_of_pos hS₀]
      calc S₀ * |c j| * |Real.exp (c j * x) - Real.exp (c j * y)|
          ≤ S₀ * |c j| * (Real.exp (|c j| * (|σStar| + r)) * |c j * x - c j * y|) :=
            mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le_of_le hcx hcy) (by positivity)
        _ = S₀ * |c j| * (Real.exp (|c j| * (|σStar| + r)) * |c j|) * |x - y| := by
            rw [hcdiff]; ring_nf
    · simp only [sub_self, abs_zero]; positivity
  rw [← sum_mul] at hsum_le
  calc (1 / 2 ^ 10 : ℝ) * |∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * term j x -
        ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * term j y|
      ≤ (1 / 2 ^ 10 : ℝ) * ((∑ j ∈ range 11, (Nat.choose 10 j : ℝ) *
          (S₀ * |c j| * (Real.exp (|c j| * (|σStar| + r)) * |c j|))) * |x - y|) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = L_real * |x - y| := by dsimp only [L_real]; ring

private lemma exists_nhds_paperTenLayerNewtonIter_of_ne_or_eq {S₀ K T C σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hroot : paperTenLayerCallPrice S₀ K 0 T σStar = C)
    (hstrike : ∀ j ≤ 10,
      (S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ K) ∨
        (S₀ = K ∧ j = 5))
    (hhigh : K < S₀ * binomUp σStar (T / 10) ^ 10) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ σ₀ ∈ Metric.closedBall σStar δ,
      Tendsto (paperTenLayerNewtonIter S₀ K 0 T C σ₀) atTop (𝓝 σStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (paperTenLayerNewtonIter S₀ K 0 T C σ₀) σStar ∧
      (∀ k : ℕ, ‖paperTenLayerNewtonIter S₀ K 0 T C σ₀ (k + 1) - σStar‖ ≤
        M * ‖paperTenLayerNewtonIter S₀ K 0 T C σ₀ k - σStar‖ ^ 2) := by
  obtain ⟨r, hr, vMin, hvMin_pos, L, _, hy_dual, hLip, hvMin_le⟩ :=
    exists_paperTenLayer_ad_smooth_basin hS₀ hT hσStar hstrike hhigh
  let M : ℝ := vMin⁻¹ * (L : ℝ) / 2
  have hM : 0 ≤ M := by positivity
  let δ : ℝ := min r (1 / (M + 1))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ, M, hM, fun σ₀ hσ₀ ↦ ?_⟩
  have hσ₀_ball := Metric.closedBall_subset_closedBall (min_le_left _ _) hσ₀
  have hq : M * ‖σ₀ - σStar‖ < 1 := by
    have hnorm : ‖σ₀ - σStar‖ ≤ 1 / (M + 1) := by
      rw [Real.norm_eq_abs]
      exact le_trans (by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hσ₀)
        (min_le_right _ _)
    calc M * ‖σ₀ - σStar‖
        ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hnorm hM
      _ = M / (M + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨tendsto_adNewtonIter hroot hy_dual hLip hvMin_pos hvMin_le hσ₀_ball hq,
    convergesQSuperlinearlyTo_adNewtonIter hroot hy_dual hLip hvMin_pos hvMin_le hσ₀_ball hq,
    norm_adNewtonIter_succ_sub_le hroot hy_dual hLip hvMin_pos hvMin_le hσ₀_ball hq⟩

/-- **Local quadratic error bound for `paperTenLayerNewtonIter`**: around any off-kink positive
root `σStar > 0` of `paperTenLayerCallPrice S₀ K 0 T · = C`, there exists a neighborhood
`Metric.closedBall σStar δ` (`δ > 0`) on which `paperTenLayerNewtonIter` obeys a uniform
quadratic error bound. -/
theorem norm_paperTenLayerNewtonIter_succ_sub_le {S₀ K T C σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hroot : paperTenLayerCallPrice S₀ K 0 T σStar = C)
    (hstrike : ∀ j ≤ 10,
      S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ K)
    (hhigh : K < S₀ * binomUp σStar (T / 10) ^ 10) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ σ₀ ∈ Metric.closedBall σStar δ, ∀ k : ℕ,
      ‖paperTenLayerNewtonIter S₀ K 0 T C σ₀ (k + 1) - σStar‖ ≤
        M * ‖paperTenLayerNewtonIter S₀ K 0 T C σ₀ k - σStar‖ ^ 2 := by
  obtain ⟨δ, hδ, M, hM, hprop⟩ := exists_nhds_paperTenLayerNewtonIter_of_ne_or_eq
    hS₀ hT hσStar hroot (fun j hj ↦ Or.inl (hstrike j hj)) hhigh
  exact ⟨δ, hδ, M, hM, fun σ₀ hσ₀ ↦ (hprop σ₀ hσ₀).2.2⟩

/-- **Local convergence of `paperTenLayerNewtonIter`**: for any off-kink positive root
`σStar > 0` of `paperTenLayerCallPrice S₀ K 0 T · = C`, there exists `δ > 0` such that
`paperTenLayerNewtonIter S₀ K 0 T C σ₀` converges to `σStar` for all
`σ₀ ∈ Metric.closedBall σStar δ`. -/
theorem tendsto_paperTenLayerNewtonIter {S₀ K T C σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hroot : paperTenLayerCallPrice S₀ K 0 T σStar = C)
    (hstrike : ∀ j ≤ 10,
      S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ K)
    (hhigh : K < S₀ * binomUp σStar (T / 10) ^ 10) :
    ∃ δ > 0, ∀ σ₀ ∈ Metric.closedBall σStar δ,
      Tendsto (paperTenLayerNewtonIter S₀ K 0 T C σ₀) atTop (𝓝 σStar) := by
  obtain ⟨δ, hδ, _, _, hprop⟩ := exists_nhds_paperTenLayerNewtonIter_of_ne_or_eq
    hS₀ hT hσStar hroot (fun j hj ↦ Or.inl (hstrike j hj)) hhigh
  exact ⟨δ, hδ, fun σ₀ hσ₀ ↦ (hprop σ₀ hσ₀).1⟩

/-- **Local Q-superlinear convergence of `paperTenLayerNewtonIter`**: for any off-kink positive
root `σStar > 0` of `paperTenLayerCallPrice S₀ K 0 T · = C`, there exists `δ > 0` such that
`paperTenLayerNewtonIter S₀ K 0 T C σ₀` converges Q-superlinearly to `σStar` for all
`σ₀ ∈ Metric.closedBall σStar δ`. -/
theorem convergesQSuperlinearlyTo_paperTenLayerNewtonIter {S₀ K T C σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hroot : paperTenLayerCallPrice S₀ K 0 T σStar = C)
    (hstrike : ∀ j ≤ 10,
      S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ K)
    (hhigh : K < S₀ * binomUp σStar (T / 10) ^ 10) :
    ∃ δ > 0, ∀ σ₀ ∈ Metric.closedBall σStar δ,
      Optimization.ConvergesQSuperlinearlyTo (paperTenLayerNewtonIter S₀ K 0 T C σ₀) σStar := by
  obtain ⟨δ, hδ, _, _, hprop⟩ := exists_nhds_paperTenLayerNewtonIter_of_ne_or_eq
    hS₀ hT hσStar hroot (fun j hj ↦ Or.inl (hstrike j hj)) hhigh
  exact ⟨δ, hδ, fun σ₀ hσ₀ ↦ (hprop σ₀ hσ₀).2.1⟩

/-- **At-the-money local quadratic and Q-superlinear convergence of `paperTenLayerNewtonIter`**:
when `S₀ = K > 0`, `0 < T`, and `σStar > 0` solves `paperTenLayerCallPrice S₀ S₀ 0 T σStar = C`,
even though the central node `j = 5` sits identically on the strike kink for all `σ`, there
exist `δ > 0` and `M ≥ 0` such that on `Metric.closedBall σStar δ`, `paperTenLayerNewtonIter`
converges to `σStar`, converges Q-superlinearly, and satisfies the quadratic error bound. -/
theorem tendsto_paperTenLayerNewtonIter_atm {S₀ T C σStar : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hσStar : 0 < σStar)
    (hroot : paperTenLayerCallPrice S₀ S₀ 0 T σStar = C) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ σ₀ ∈ Metric.closedBall σStar δ,
      Tendsto (paperTenLayerNewtonIter S₀ S₀ 0 T C σ₀) atTop (𝓝 σStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (paperTenLayerNewtonIter S₀ S₀ 0 T C σ₀) σStar ∧
      (∀ k : ℕ, ‖paperTenLayerNewtonIter S₀ S₀ 0 T C σ₀ (k + 1) - σStar‖ ≤
        M * ‖paperTenLayerNewtonIter S₀ S₀ 0 T C σ₀ k - σStar‖ ^ 2) := by
  have hs : 0 < √(T / 10) := Real.sqrt_pos.mpr (by positivity)
  have hstrike : ∀ j ≤ 10,
      (S₀ * binomUp σStar (T / 10) ^ j * binomDown σStar (T / 10) ^ (10 - j) ≠ S₀) ∨
        (S₀ = S₀ ∧ j = 5) := by
    intro j hj
    rcases eq_or_ne j 5 with rfl | hj5
    · exact Or.inr ⟨rfl, rfl⟩
    · left
      rw [terminalNode_eq_exp S₀ hj σStar (T / 10)]
      intro heq
      have hexp : Real.exp ((2 * (j : ℝ) - 10) * σStar * √(T / 10)) = 1 :=
        mul_left_cancel₀ hS₀.ne' (by simpa using heq)
      have hzero : (2 * (j : ℝ) - 10) * σStar * √(T / 10) = 0 :=
        Real.exp_injective (by simpa using hexp)
      rcases mul_eq_zero.mp hzero with h1 | hs0
      · rcases mul_eq_zero.mp h1 with hj0 | hσ0
        · apply hj5
          have hj_real : (j : ℝ) = 5 := by linarith
          exact_mod_cast hj_real
        · exact hσStar.ne' hσ0
      · exact hs.ne' hs0
  have hhigh : S₀ < S₀ * binomUp σStar (T / 10) ^ 10 := by
    have h := terminalNode_eq_exp S₀ (N := 10) le_rfl σStar (T / 10)
    simp only [Nat.sub_self, pow_zero, mul_one] at h
    rw [h]
    have hexp : 1 < Real.exp ((2 * ((10 : ℕ) : ℝ) - 10) * σStar * √(T / 10)) :=
      Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) hσStar) hs)
    exact lt_mul_of_one_lt_right hS₀ hexp
  exact exists_nhds_paperTenLayerNewtonIter_of_ne_or_eq hS₀ hT hσStar hroot hstrike hhigh

/-- **Eventual termination under the paper's stopping criterion**: for any positive tolerance
`0 < tol`, any sequence `x : ℕ → ℝ` converging to `σStar` with `f` continuous at `σStar`
satisfies `paperStoppingCriterion f x tol n` for all sufficiently large `n`. -/
theorem eventually_paperStoppingCriterion {f : ℝ → ℝ} {x : ℕ → ℝ} {σStar tol : ℝ}
    (htol : 0 < tol) (hcont : ContinuousAt f σStar) (hlim : Tendsto x atTop (𝓝 σStar)) :
    ∀ᶠ n in atTop, paperStoppingCriterion f x tol n := by
  have hfx : Tendsto (fun n : ℕ ↦ f (x n)) atTop (𝓝 (f σStar)) := hcont.tendsto.comp hlim
  have hfx_prev : Tendsto (fun n : ℕ ↦ f (x (n - 1))) atTop (𝓝 (f σStar)) :=
    hfx.comp (tendsto_sub_atTop_nat 1)
  have hdiff : Tendsto (fun n : ℕ ↦ |f (x n) - f (x (n - 1))|) atTop (𝓝 0) := by
    have hsub := hfx.sub hfx_prev
    rw [sub_self] at hsub
    have habs : Tendsto (fun n : ℕ ↦ |f (x n) - f (x (n - 1))|) atTop (𝓝 |0|) :=
      continuous_abs.continuousAt.tendsto.comp hsub
    rwa [abs_zero] at habs
  exact (eventually_ge_atTop 1).and (hdiff (gt_mem_nhds htol))

end TenLayerImpliedVolSolver

/-! ### 3. General-Rate CRR Forward-Mode AD Newton--Raphson Convergence -/

section CrrImpliedVolSolver

/-- Single forward-mode AD Newton--Raphson step for the `N`-step Cox--Ross--Rubinstein call
option price `adCrrBinomCallPrice N S₀ K r T`. -/
def crrAdNewtonStep (N : ℕ) (S₀ K r T C σ : ℝ) : ℝ :=
  adNewtonStep (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C σ

/-- Definitional identity for `crrAdNewtonStep`. -/
theorem crrAdNewtonStep_def (N : ℕ) (S₀ K r T C : ℝ) :
    crrAdNewtonStep N S₀ K r T C =
      adNewtonStep (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C := rfl

/-- Evaluation formula for `crrAdNewtonStep`. -/
@[simp, grind =]
theorem crrAdNewtonStep_apply (N : ℕ) (S₀ K r T C σ : ℝ) :
    crrAdNewtonStep N S₀ K r T C σ =
      adNewtonStep (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C σ := rfl

/-- Forward-mode AD Newton--Raphson iterate sequence for the `N`-step CRR call option price
starting from `σ₀`. -/
def crrAdNewtonIter (N : ℕ) (S₀ K r T C σ₀ : ℝ) (k : ℕ) : ℝ :=
  adNewtonIter (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C σ₀ k

/-- Definitional identity for `crrAdNewtonIter`. -/
theorem crrAdNewtonIter_def (N : ℕ) (S₀ K r T C σ₀ : ℝ) (k : ℕ) :
    crrAdNewtonIter N S₀ K r T C σ₀ k =
      adNewtonIter (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C σ₀ k := rfl

/-- Base case `k = 0` for `crrAdNewtonIter`. -/
@[simp, grind =]
theorem crrAdNewtonIter_zero (N : ℕ) (S₀ K r T C σ₀ : ℝ) :
    crrAdNewtonIter N S₀ K r T C σ₀ 0 = σ₀ := rfl

/-- Recursive step `k + 1` for `crrAdNewtonIter`. -/
@[simp, grind =]
theorem crrAdNewtonIter_succ (N : ℕ) (S₀ K r T C σ₀ : ℝ) (k : ℕ) :
    crrAdNewtonIter N S₀ K r T C σ₀ (k + 1) =
      crrAdNewtonStep N S₀ K r T C (crrAdNewtonIter N S₀ K r T C σ₀ k) :=
  adNewtonIter_succ (fun v ↦ adCrrBinomCallPrice N S₀ K r T v) C σ₀ k

/-- Primal coordinate of `adCrrBinomCallPrice` equals `crrBinomCallPrice` for `1 ≤ N`, `0 < T`,
and `|r| * √(T / N) < σ`. -/
theorem adCrrBinomCallPrice_fst_eq_crrBinomCallPrice {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T σ : ℝ} (hT : 0 < T) (hrσ : |r| * √(T / N) < σ) :
    (adCrrBinomCallPrice N S₀ K r T (dualVar σ)).fst =
      crrBinomCallPrice N S₀ K r T σ := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hrσ
  rw [adCrrBinomCallPrice_fst N S₀ K r T σ hN hT hσ_pos hrσ.le, crrBinomCallPrice_def,
    binomGrossRate_apply, binomUp_apply, binomDown_apply]

/-- **Local quadratic and Q-superlinear convergence of `crrAdNewtonIter` at general interest rate
`r : ℝ`**: for any `1 ≤ N`, `0 < T`, and any off-kink arbitrage-free root
`σStar > |r| * √(T / N)` of `crrBinomCallPrice N S₀ K r T · = C` with positive AD Vega, whenever
`(adCrrBinomCallPrice N S₀ K r T (dualVar ·)).snd` is locally Lipschitz around `σStar`, there
exist `δ > 0` and `M ≥ 0` such that `crrAdNewtonIter N S₀ K r T C σ₀` converges quadratically
and Q-superlinearly to `σStar` for all `σ₀ ∈ Metric.closedBall σStar δ`. -/
theorem tendsto_crrAdNewtonIter {N : ℕ} (hN : 1 ≤ N) {S₀ K r T C σStar r₀ : ℝ} {L : ℝ≥0}
    (hT : 0 < T) (hr₀ : 0 < r₀) (hσStar : |r| * √(T / N) + r₀ < σStar)
    (hroot : crrBinomCallPrice N S₀ K r T σStar = C)
    (hvega : 0 < (adCrrBinomCallPrice N S₀ K r T (dualVar σStar)).snd)
    (hstrike : ∀ y ∈ Metric.closedBall σStar r₀, ∀ j ≤ N,
      S₀ * Real.exp (y * √(T / N)) ^ j * Real.exp (-y * √(T / N)) ^ (N - j) ≠ K)
    (hLip : LipschitzOnWith L
      (fun y ↦ (adCrrBinomCallPrice N S₀ K r T (dualVar y)).snd)
      (Metric.closedBall σStar r₀)) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ σ₀ ∈ Metric.closedBall σStar δ,
      Tendsto (crrAdNewtonIter N S₀ K r T C σ₀) atTop (𝓝 σStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (crrAdNewtonIter N S₀ K r T C σ₀) σStar ∧
      (∀ k : ℕ, ‖crrAdNewtonIter N S₀ K r T C σ₀ (k + 1) - σStar‖ ≤
        M * ‖crrAdNewtonIter N S₀ K r T C σ₀ k - σStar‖ ^ 2) := by
  let vMin : ℝ := (adCrrBinomCallPrice N S₀ K r T (dualVar σStar)).snd / 2
  have hvMin_pos : 0 < vMin := half_pos hvega
  have hcont : ContinuousAt
      (fun y ↦ (adCrrBinomCallPrice N S₀ K r T (dualVar y)).snd) σStar :=
    (hLip.continuousOn.continuousAt (Metric.closedBall_mem_nhds σStar hr₀))
  have hev : ∀ᶠ y in 𝓝 σStar,
      vMin ≤ (adCrrBinomCallPrice N S₀ K r T (dualVar y)).snd :=
    hcont.eventually (le_mem_nhds (half_lt_self hvega))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let r₂ : ℝ := min r₀ (r₁ / 2)
  have hr₂ : 0 < r₂ := lt_min hr₀ (half_pos hr₁)
  have hr₂_le_r₀ : r₂ ≤ r₀ := min_le_left _ _
  have hr₂_lt_r₁ : r₂ < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁)
  have hball_sub : Metric.closedBall σStar r₂ ⊆ Metric.closedBall σStar r₀ :=
    Metric.closedBall_subset_closedBall hr₂_le_r₀
  have hdual : ∀ y ∈ Metric.closedBall σStar r₂,
      IsDualDeriv (fun v ↦ adCrrBinomCallPrice N S₀ K r T (dualVar v))
        (crrBinomCallPrice N S₀ K r T) y := by
    intro y hy
    have hy_r₀ : y ∈ Metric.closedBall σStar r₀ := hball_sub hy
    have hy_dist : |y - σStar| ≤ r₀ := by
      simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hy_r₀
    have hy_gt : |r| * √(T / N) < y := by linarith [(abs_le.mp hy_dist).1]
    have hy_pos : 0 < y := lt_of_le_of_lt (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _)) hy_gt
    have hd := isDualDeriv_adCrrBinomCallPrice N S₀ K r T y hN hT hy_pos (hstrike y hy_r₀)
    refine ⟨adCrrBinomCallPrice_fst_eq_crrBinomCallPrice hN hT hy_gt, ?_⟩
    exact hd.2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy_gt) fun v hv ↦
        (adCrrBinomCallPrice_fst_eq_crrBinomCallPrice hN hT hv).symm)
  have hvMin_le : ∀ y ∈ Metric.closedBall σStar r₂,
      vMin ≤ (adCrrBinomCallPrice N S₀ K r T (dualVar y)).snd := by
    intro y hy
    have hy_ball : dist y σStar < r₁ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hr₂_lt_r₁
    exact hr₁_sub y hy_ball
  let M : ℝ := vMin⁻¹ * (L : ℝ) / 2
  have hM : 0 ≤ M := by positivity
  let δ : ℝ := min r₂ (1 / (M + 1))
  have hδ : 0 < δ := lt_min hr₂ (by positivity)
  refine ⟨δ, hδ, M, hM, fun σ₀ hσ₀ ↦ ?_⟩
  have hσ₀_ball : σ₀ ∈ Metric.closedBall σStar r₂ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hσ₀
  have hq : M * ‖σ₀ - σStar‖ < 1 := by
    have hnorm : ‖σ₀ - σStar‖ ≤ 1 / (M + 1) := by
      rw [Real.norm_eq_abs]
      exact le_trans (by simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hσ₀)
        (min_le_right _ _)
    calc M * ‖σ₀ - σStar‖
        ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hnorm hM
      _ = M / (M + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨tendsto_adNewtonIter hroot hdual (hLip.mono hball_sub) hvMin_pos hvMin_le hσ₀_ball hq,
    convergesQSuperlinearlyTo_adNewtonIter hroot hdual (hLip.mono hball_sub)
      hvMin_pos hvMin_le hσ₀_ball hq,
    norm_adNewtonIter_succ_sub_le hroot hdual (hLip.mono hball_sub)
      hvMin_pos hvMin_le hσ₀_ball hq⟩

end CrrImpliedVolSolver

end Papers.arxiv_2207_09033
