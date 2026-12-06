module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2203_12191.EnergyBounds
public import Papers.arxiv_2203_12191.EnergyLowerBounds
public import Papers.arxiv_2203_12191.Regret
public import Papers.arxiv_2203_12191.StochasticStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2203_12191.Algorithm

/-!
# Source Discrepancy Counterexamples for AEGDM (`arXiv:2203.12191`)

This module provides compiling Lean 4 counterexamples on genuine `EuclideanSpace ℝ (Fin 1)`
carriers documenting four discrepancies in Hailiang Liu and Xuping Tian, *An Adaptive Gradient
Method with Energy and Momentum* (`arXiv:2203.12191`). Every example satisfies all standing and
local hypotheses stated in `arXiv:2203.12191` (and in our formalized theorems) for the
corresponding result.

## Main declarations

- **Discrepancy 1 (negative momentum `μ < 0` in Lemma A.1, Theorem 4.1, Theorem 4.3,
  Theorem 4.5, Theorem 4.6, Theorem 4.7)**: `erratum_neg_momentum_lemmaA1_counterexample`,
  `erratum_neg_momentum_step_divergence`, `erratum_neg_momentum_stoch_step_sq_counterexample`.
- **Discrepancy 2 (strict vs. non-strict monotonicity of `r_{t,i}` in Theorem 4.1,
  Theorem 4.5, Eq. (4.8) / Theorem 4.7, Remark 4.8(2))**:
  `erratum_stationary_energy_not_strictly_decreasing`, `erratum_thm47_strict_ineq_counterexample`.
- **Discrepancy 3 (missing iterate feasibility `θ_t ∈ Θ` in unprojected Theorem 4.3,
  Eq. (4.3))**: `regretCounterexampleObj`,
  `erratum_unprojected_regret_counterexample`.
- **Discrepancy 4 (factor-of-2 omission in Appendix H Table 2 vs. Eq. (H.1)
  and Eq. (3.3))**: `erratum_table2_factor_two_counterexample`,
  `erratum_table2_aegd_factor_two_counterexample`.

## Corresponding repaired statements

Sharp repaired versions are proved in `Algorithm` (`aegdm_energy_antitone`,
`aegdm_energy_succ_lt_iff`, `aegdmStep_theta_eq_genericDiagStep`), `EnergyBounds`
(`aegdm_energy_momentum_sum_le`, `aegdm_tsum_step_sq_le`, `aegdm_step_norm_tendsto_zero`),
`EnergyLowerBounds` (`aegdm_energy_pos_lower_bound_of_noiseless`,
`aegd_energy_pos_lower_bound_of_noiseless`), `Regret` (`aegdm_regret_bound_of_mem`,
`projectedAegdm_regret_bound`, `boxProjectedAegdm_regret_bound`), and `StochasticStability`
(`stochAegdm_integral_energy_antitone`, `stochAegdm_integral_energy_succ_lt_iff`,
`stochAegdm_tsum_integral_step_sq_le`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Private 1D quadratic calculus and single-step helpers -/

section OneDimHelpers

private lemma norm_sq_fin1 (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private lemma norm_fin1 (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ = |θ 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma gradient_norm_sq {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) θ = (2 : ℝ) • θ :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt.congr_fderiv (by ext v; simp))).gradient

private lemma differentiableAt_norm_sq {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) θ :=
  (hasStrictFDerivAt_norm_sq θ).differentiableAt

private lemma convexOn_norm_sq {n : ℕ} :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun y ↦ ‖y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hquad : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real x y, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, mul_pow, mul_pow]
    obtain rfl : b = 1 - a := by linarith
    ring
  simp only [smul_eq_mul]; linarith [show 0 ≤ a * b * ‖x - y‖ ^ 2 by positivity]

private lemma hasGradientAt_affine_sq_fin1 (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (a * y 0 - b) ^ 2)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * (a * θ 0 - b))) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) θ := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = fun y ↦ innerSL ℝ e₀ y by
      ext y; simp [e₀, PiLp.inner_apply]]
    exact (innerSL ℝ e₀).hasFDerivAt
  have hpoly : HasDerivAt (fun u : ℝ ↦ (a * u - b) ^ 2) (2 * a * (a * θ 0 - b)) (θ 0) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ a * u - b) a (θ 0) := by
      simpa using ((hasDerivAt_id (θ 0)).const_mul a).sub_const b
    convert h1.pow 2 using 1; ring
  refine (hpoly.comp_hasFDerivAt θ hcoord).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, e₀]
  ring

private lemma convexOn_affine_sq_fin1 (a b : ℝ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun y ↦ (a * y 0 - b) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : β = 1 - α := by linarith
  have hid : α * (a * x 0 - b) ^ 2 + (1 - α) * (a * y 0 - b) ^ 2 -
      (a * (α * x 0 + (1 - α) * y 0) - b) ^ 2 =
      α * (1 - α) * ((a * x 0 - b) - (a * y 0 - b)) ^ 2 := by ring
  linarith [show 0 ≤ α * (1 - α) * ((a * x 0 - b) - (a * y 0 - b)) ^ 2 by positivity]

private lemma transformedGrad_norm_sq_one :
    transformedGrad (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) 1 (!₂[1]) 0 =
      1 / Real.sqrt 2 := by
  have hf0 : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + 1 = 2 := by rw [norm_sq_fin1]; norm_num
  rw [transformedGrad_apply, gradient_norm_sq, hf0]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; field_simp

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma aegdm_norm_sq_step1 {f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf0 : f 0 = fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) (μ : ℝ) :
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    (aegdmTraj f 1 μ 1 θ₀ 1).energy 0 = Real.sqrt 2 / 2 ∧
      (aegdmTraj f 1 μ 1 θ₀ 1).momentum 0 = 1 / Real.sqrt 2 ∧
      (aegdmTraj f 1 μ 1 θ₀ 1).theta 0 - (aegdmTraj f 1 μ 1 θ₀ 0).theta 0 = -1 := by
  intro θ₀
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hf0_val : f 0 θ₀ + 1 = 2 := by rw [hf0]; dsimp only; rw [norm_sq_fin1]; norm_num [θ₀]
  have hv0 : transformedGrad (f 0) 1 θ₀ 0 = 1 / Real.sqrt 2 := hf0 ▸ transformedGrad_norm_sq_one
  have hr1 : (aegdmTraj f 1 μ 1 θ₀ 1).energy 0 = Real.sqrt 2 / 2 := by
    rw [aegdmTraj_succ, aegdmStep_energy, aegdmTraj_zero, AEGDMState.init_theta,
      AEGDMState.init_energy, hf0_val, hv0, inv_sqrt_two_sq]; ring
  have hm1 : (aegdmTraj f 1 μ 1 θ₀ 1).momentum 0 = 1 / Real.sqrt 2 := by
    rw [aegdmTraj_succ, aegdmStep_momentum, aegdmTraj_zero, AEGDMState.init_theta,
      AEGDMState.init_momentum, PiLp.zero_apply, mul_zero, zero_add, hv0]
  refine ⟨hr1, hm1, ?_⟩
  rw [aegdmTraj_succ, aegdmStep_theta]
  rw [aegdmTraj_succ] at hr1 hm1
  rw [hr1, hm1]; field_simp [hsqrt_ne]; ring

end OneDimHelpers

/-! ### Discrepancy 1: negative momentum `μ < 0` in Lemma A.1, Theorem 4.1(i), and Theorem 4.5(i) -/

section Discrepancy1

/-- Counterexample for Appendix A, Lemma A.1 when `μ < 0`:
on `EuclideanSpace ℝ (Fin 1)` with smooth convex objective `f _ θ = ‖θ‖ ^ 2`, `c = 1`, `θ₀ = !₂[1]`,
`η = 1`, and `μ = -(1 / 2)` (satisfying `μ < 1`, `0 < η`, and `∀ t θ, 0 < f t θ + c`),
the first-step energy-momentum sum `G_0(1, μ)` strictly exceeds `G_0(1, 0) / (1 - μ) ^ 2`,
showing that the proof's condition `0 ≤ μ < 1` cannot be relaxed to `μ < 1`. -/
theorem erratum_neg_momentum_lemmaA1_counterexample :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let η : ℝ := 1
    let μ : ℝ := -(1 / 2 : ℝ)
    let c : ℝ := 1
    μ < 1 ∧ 0 < η ∧ (∀ t θ, 0 < f t θ + c) ∧
      (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t θ, DifferentiableAt ℝ (f t) θ) ∧
      coordEnergyGradSum f c (aegdmTraj f η μ c θ₀) 1 0 / (1 - μ) ^ 2 <
        coordEnergyMomentumSum (aegdmTraj f η μ c θ₀) 1 0 := by
  intro f θ₀ η μ c
  obtain ⟨hr1, hm1, _⟩ := aegdm_norm_sq_step1 (f := f) rfl μ
  have hv0 : transformedGrad (f 0) c θ₀ 0 = 1 / Real.sqrt 2 := transformedGrad_norm_sq_one
  have hGμ : coordEnergyMomentumSum (aegdmTraj f η μ c θ₀) 1 0 = Real.sqrt 2 / 4 := by
    rw [coordEnergyMomentumSum_succ, coordEnergyMomentumSum_zero, zero_add]
    dsimp only [η, c]; rw [hr1, hm1, inv_sqrt_two_sq]; ring
  have hG0 : coordEnergyGradSum f c (aegdmTraj f η μ c θ₀) 1 0 = Real.sqrt 2 / 4 := by
    rw [coordEnergyGradSum_succ, coordEnergyGradSum_zero, zero_add, aegdmTraj_zero,
      AEGDMState.init_theta, hv0]
    dsimp only [η, c]; rw [hr1, inv_sqrt_two_sq]; ring
  refine ⟨by norm_num [μ], by norm_num [η], fun _ θ ↦ by dsimp [f, c]; positivity,
    fun _ ↦ convexOn_norm_sq, fun _ θ ↦ differentiableAt_norm_sq θ, ?_⟩
  rw [hG0, hGμ]; dsimp [μ]
  have hdiv : Real.sqrt 2 / 4 / (1 - -(1 / 2 : ℝ)) ^ 2 = Real.sqrt 2 / 9 := by ring
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hdiv]; linarith

/-- Counterexample for Theorem 4.1(i) when `μ < 0`:
on `EuclideanSpace ℝ (Fin 1)` with online smooth convex objectives
`f t θ = if t = 0 then ‖θ‖ ^ 2 else 0`, `c = 1`, `θ₀ = !₂[1]`, `η = 1`, and `μ = -2`
(satisfying `μ < 1`, `0 < η`, `∀ t θ, 0 < f t θ + c`, and `∀ t, ConvexOn ℝ univ (f t)`),
the energy freezes at `√2 / 2`, the momentum grows as `(-2) ^ t / √2`, and step norms grow as
`2 ^ t`, so neither `‖θ_{t+1} - θ_t‖ → 0` nor `Summable (fun t ↦ ‖θ_{t+1} - θ_t‖ ^ 2)` holds. -/
theorem erratum_neg_momentum_step_divergence :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t θ ↦ if t = 0 then ‖θ‖ ^ 2 else 0
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let traj := aegdmTraj f 1 (-2) 1 θ₀
    ((-2 : ℝ) < 1) ∧ ((0 : ℝ) < 1) ∧ (∀ t θ, 0 < f t θ + 1) ∧
      (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t θ, DifferentiableAt ℝ (f t) θ) ∧
      (∀ t, (traj (t + 1)).energy 0 = Real.sqrt 2 / 2) ∧
      (∀ t, (traj (t + 1)).momentum 0 = (-2 : ℝ) ^ t / Real.sqrt 2) ∧
      (∀ t, ‖(traj (t + 1)).theta - (traj t).theta‖ = (2 : ℝ) ^ t) ∧
      ¬ Tendsto (fun t ↦ ‖(traj (t + 1)).theta - (traj t).theta‖) atTop (𝓝 0) ∧
      ¬ Summable (fun t ↦ ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2) := by
  intro f θ₀ traj
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hv_succ : ∀ t θ, transformedGrad (f (t + 1)) 1 θ 0 = 0 := fun t θ ↦ by
    have hfeq : f (t + 1) = Function.const _ (0 : ℝ) := funext fun _ ↦ rfl
    rw [hfeq, transformedGrad_apply, gradient_const, PiLp.zero_apply, zero_div]
  have hind : ∀ t,
      (traj (t + 1)).energy 0 = Real.sqrt 2 / 2 ∧
        (traj (t + 1)).momentum 0 = (-2 : ℝ) ^ t / Real.sqrt 2 := fun t ↦ by
    induction t with
    | zero =>
      obtain ⟨hr1, hm1, _⟩ := aegdm_norm_sq_step1 (f := f) (funext fun _ ↦ rfl) (-2)
      exact ⟨hr1, by simpa only [pow_zero] using hm1⟩
    | succ t ih =>
      rcases ih with ⟨ihr, ihm⟩
      refine ⟨?_, ?_⟩
      · dsimp only [traj] at ihr ⊢
        rw [aegdmTraj_succ, aegdmStep_energy, hv_succ, ihr]; ring
      · dsimp only [traj] at ihm ⊢
        rw [aegdmTraj_succ, aegdmStep_momentum, hv_succ, ihm, pow_succ']; ring
  have hnorm : ∀ t, ‖(traj (t + 1)).theta - (traj t).theta‖ = (2 : ℝ) ^ t := fun t ↦ by
    rw [norm_fin1, PiLp.sub_apply]
    have hdiff_eq : (traj (t + 1)).theta 0 - (traj t).theta 0 = -((-2 : ℝ) ^ t) := by
      have hr : (traj (t + 1)).energy 0 = Real.sqrt 2 / 2 := (hind t).1
      have hm : (traj (t + 1)).momentum 0 = (-2 : ℝ) ^ t / Real.sqrt 2 := (hind t).2
      dsimp only [traj] at hr hm ⊢
      rw [aegdmTraj_succ, aegdmStep_theta]
      rw [aegdmTraj_succ] at hr hm
      rw [hr, hm]; field_simp [hsqrt_ne]; ring
    rw [hdiff_eq, abs_neg, abs_pow]; norm_num
  have hnot_tendsto :
      ¬ Tendsto (fun t ↦ ‖(traj (t + 1)).theta - (traj t).theta‖) atTop (𝓝 0) := fun hlim ↦ by
    linarith [ge_of_tendsto' hlim fun t ↦ (hnorm t).symm ▸ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
  have hnot_summable :
      ¬ Summable (fun t ↦ ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2) := fun hsum ↦ by
    have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto' hsum.tendsto_atTop_zero fun t ↦ by
      rw [hnorm t]; nlinarith [one_le_pow₀ (n := t) (by norm_num : (1 : ℝ) ≤ 2)]
    linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, fun t ↦ (hind t).1, fun t ↦ (hind t).2,
    hnorm, hnot_tendsto, hnot_summable⟩
  · intro t θ; cases t with | zero => dsimp [f]; positivity | succ _ => dsimp [f]; norm_num
  · intro t; cases t with
    | zero => simpa [f] using (convexOn_norm_sq (n := 1))
    | succ _ => simpa [f] using (convexOn_const (0 : ℝ) convex_univ)
  · intro t θ; cases t with
    | zero => simpa [f] using differentiableAt_norm_sq θ
    | succ _ => simp [f]

/-- Counterexample for the series bound in Theorem 4.5(i) when
`μ < 0`: for the static smooth convex objective `f _ θ = ‖θ‖ ^ 2` under `P = Measure.dirac ()`
with `η = 1`, `μ = -2`, `c = 1`, and `θ₀ = !₂[1]`, the first-step squared increment
`E[‖θ₁ - θ₀‖ ^ 2] = 1` already exceeds the claimed upper bound
`2 η n / (1 - μ) ^ 2 * (f θ₀ + c) = 4 / 9`. -/
theorem erratum_neg_momentum_stoch_step_sq_counterexample :
    let f : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let P : Measure Unit := Measure.dirac ()
    let traj := stochAegdmTraj f 1 (-2) 1 θ₀ ξ
    ((-2 : ℝ) < 1) ∧ ((0 : ℝ) < 1) ∧ (∀ z θ, 0 < f z θ + 1) ∧
      (∫ ω, f (ξ 0 ω) θ₀ ∂P = f () θ₀) ∧
      2 * (1 : ℝ) * (1 : ℝ) / (1 - (-2 : ℝ)) ^ 2 * (f () θ₀ + 1) <
        ∑ t ∈ Finset.range 1, ∫ ω, ‖(traj (t + 1) ω).theta - (traj t ω).theta‖ ^ 2 ∂P := by
  intro f θ₀ ξ P traj
  have hf0 : f () θ₀ + 1 = 2 := by dsimp [f]; rw [norm_sq_fin1]; norm_num [θ₀]
  have hstep0 : ∀ ω : Unit, ‖(traj 1 ω).theta - (traj 0 ω).theta‖ ^ 2 = 1 := fun ω ↦ by
    obtain ⟨_, _, hdiff⟩ := aegdm_norm_sq_step1 (f := fun s θ ↦ f (ξ s ω) θ) rfl (-2)
    rw [norm_sq_fin1, PiLp.sub_apply]
    change ((aegdmTraj (fun s θ ↦ f (ξ s ω) θ) 1 (-2) 1 θ₀ 1).theta 0 -
      (aegdmTraj (fun s θ ↦ f (ξ s ω) θ) 1 (-2) 1 θ₀ 0).theta 0) ^ 2 = 1
    rw [hdiff]; norm_num
  refine ⟨by norm_num, by norm_num, fun _ θ ↦ by dsimp [f]; positivity, by simp [P, ξ], ?_⟩
  rw [Finset.sum_range_one, hf0]; simp_rw [hstep0]
  simp only [P, integral_const, probReal_univ, one_smul]; norm_num

end Discrepancy1

/-! ### Discrepancy 2: strict vs. non-strict monotonicity of `r_{t,i}` -/

section Discrepancy2

/-- Counterexample for strict monotonicity of `r_{t,i}` and `E[r_{t,i}]` in Theorem 4.1, Theorem
4.5, and Theorem 4.7 (Eq. (4.8)):
on `EuclideanSpace ℝ (Fin 1)` with `f _ θ = ‖θ‖ ^ 2`, `c = 1`, and stationary initialization
`θ₀ = 0`, for every `η`, `μ`, and `t` (in particular every `η > 0` and `0 ≤ μ < 1`), the trajectory
remains fixed at `θ_t = 0` with constant energy `r_{t,0} = 1 = ⨅ s, r_{s,0}`, so neither
`r_{t+1,0} < r_{t,0}`, nor `(⨅ s, r_{s,0}) < r_{t,0}`, nor `E[r_{t+1,0}] < E[r_{t,0}]` holds. -/
theorem erratum_stationary_energy_not_strictly_decreasing (η μ : ℝ) (t : ℕ) :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2
    let fStoch : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2
    let P : Measure Unit := Measure.dirac ()
    (∀ s θ, 0 < f s θ + 1) ∧ (∀ s, ConvexOn ℝ Set.univ (f s)) ∧
      (∀ s θ, DifferentiableAt ℝ (f s) θ) ∧
      (aegdmTraj f η μ 1 0 t).theta = 0 ∧ (aegdmTraj f η μ 1 0 t).energy 0 = 1 ∧
      ¬ ((aegdmTraj f η μ 1 0 (t + 1)).energy 0 < (aegdmTraj f η μ 1 0 t).energy 0) ∧
      (aegdmTraj f η μ 1 0 t).energy 0 = ⨅ s, (aegdmTraj f η μ 1 0 s).energy 0 ∧
      ¬ ((⨅ s, (aegdmTraj f η μ 1 0 s).energy 0) < (aegdmTraj f η μ 1 0 t).energy 0) ∧
      ¬ (∫ ω, (stochAegdmTraj fStoch η μ 1 0 (fun _ _ ↦ ()) (t + 1) ω).energy 0 ∂P <
          ∫ ω, (stochAegdmTraj fStoch η μ 1 0 (fun _ _ ↦ ()) t ω).energy 0 ∂P) := by
  intro f fStoch P
  have hv0 : ∀ s, transformedGrad (f s) 1 0 0 = 0 := fun s ↦ by
    rw [transformedGrad_apply, gradient_norm_sq]; simp
  have hfixed : ∀ s,
      (aegdmTraj f η μ 1 0 s).theta = 0 ∧ (aegdmTraj f η μ 1 0 s).momentum = 0 ∧
        (aegdmTraj f η μ 1 0 s).energy 0 = 1 := fun s ↦ by
    induction s with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      rw [aegdmTraj_zero, AEGDMState.init_energy]; dsimp [f]; simp
    | succ s ih =>
      rcases ih with ⟨ihθ, ihm, ihr⟩
      have hm : (aegdmTraj f η μ 1 0 (s + 1)).momentum = 0 := by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        rw [aegdmTraj_succ, aegdmStep_momentum, ihθ, ihm, PiLp.zero_apply, mul_zero, zero_add,
          hv0 s]
      have hr : (aegdmTraj f η μ 1 0 (s + 1)).energy 0 = 1 := by
        rw [aegdmTraj_succ, aegdmStep_energy, ihθ, ihr, hv0 s]; ring
      have hθ : (aegdmTraj f η μ 1 0 (s + 1)).theta = 0 := by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        rw [aegdmTraj_succ, aegdmStep_theta, ihθ]
        have hm0 : (aegdmStep (f s) η μ 1 (aegdmTraj f η μ 1 0 s)).momentum 0 = 0 := by
          simpa only [aegdmTraj_succ, PiLp.zero_apply] using
            congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hm
        rw [hm0]; simp
      exact ⟨hθ, hm, hr⟩
  have hinf : ⨅ s, (aegdmTraj f η μ 1 0 s).energy 0 = 1 := by
    have hfun : (fun s ↦ (aegdmTraj f η μ 1 0 s).energy 0) = fun _ ↦ (1 : ℝ) :=
      funext fun s ↦ (hfixed s).2.2
    rw [hfun, ciInf_const]
  have hstoch : ∀ s (ω : Unit),
      (stochAegdmTraj fStoch η μ 1 0 (fun _ _ ↦ ()) s ω).energy 0 = 1 :=
    fun s _ ↦ (hfixed s).2.2
  exact ⟨fun _ θ ↦ by dsimp [f]; positivity, fun _ ↦ convexOn_norm_sq,
    fun _ θ ↦ differentiableAt_norm_sq θ, (hfixed t).1, (hfixed t).2.2,
    by rw [(hfixed (t + 1)).2.2, (hfixed t).2.2]; exact lt_irrefl 1,
    by rw [(hfixed t).2.2, hinf], by rw [hinf, (hfixed t).2.2]; exact lt_irrefl 1,
    by simp_rw [hstoch]; exact lt_irrefl _⟩

/-- Explicit Theorem 4.7 and Remark 4.8(2) counterexample on a
globally smooth, bounded-gradient, bounded objective `f θ = 1 - cos (θ 0)` at `θ₀ = 0`, `η = 1 / 4`,
`μ = 0`, `L = 1`, `G_∞ = 1`, `fMin = 0`, `c = 1`, `a = 1`, `B = 3`:
every hypothesis of `EnergyLowerBounds.lean`'s `aegdm_energy_pos_lower_bound_of_noiseless`,
`aegd_energy_pos_lower_bound_of_noiseless`, and `stochAegdm_energy_lower_bound` (including
`TauCeti.HasLipschitzGrad 1 f (gradient f)`, `∀ x, ‖gradient f x‖ ≤ 1`, `∀ x, 0 ≤ f x`,
`∀ x, 1 ≤ f x + 1 ≤ 3`, and `η * D₁ + μ * D₂ < √(fMin + c)`) holds, yet the trajectory remains
stationary at `0` with `minCoord (traj T).energy = ⨅ i, ⨅ s, (traj s).energy i = 1 > 0`, refuting
the strict inequality `min_i r_{T,i} > min_i r^*_i` stated in Eq. (4.8) and Remark 4.8(2). -/
theorem erratum_thm47_strict_ineq_counterexample (T : ℕ) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ 1 - Real.cos (θ 0)
    let traj := aegdmTraj (fun _ ↦ f) (1 / 4) 0 1 0
    let rStar : Fin 1 → ℝ := fun i ↦ ⨅ s : ℕ, (traj s).energy i
    TauCeti.HasLipschitzGrad (1 : ℝ) f (gradient f) ∧
      (∀ x, ‖gradient f x‖ ≤ 1) ∧
      (∀ x, (0 : ℝ) ≤ f x) ∧
      (∀ x, (1 : ℝ) ≤ f x + 1 ∧ f x + 1 ≤ 3) ∧
      (1 / 4 : ℝ) * energyLowerConstD1 1 1 1 0 1 0 (f 0 + 1) +
        (0 : ℝ) * energyLowerConstD2 1 0 (f 0 + 1) < Real.sqrt (0 + 1) ∧
      0 < ⨅ i : Fin 1, rStar i ∧
      minCoord (traj T).energy = ⨅ i : Fin 1, rStar i ∧
      ¬ ((⨅ i : Fin 1, rStar i) < minCoord (traj T).energy) ∧
      ¬ ((⨅ i : Fin 1, ⨅ s : ℕ, (aegdTraj (fun _ ↦ f) (1 / 4) 1 0 s).energy i) <
          minCoord (aegdTraj (fun _ ↦ f) (1 / 4) 1 0 T).energy) := by
  intro f traj rStar
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (θ 0))
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) x := fun x ↦ by
    rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = fun y ↦ innerSL ℝ e₀ y by
      ext y; simp [e₀, PiLp.inner_apply]]
    exact (innerSL ℝ e₀).hasFDerivAt
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin (x 0)) (x 0) := by
      simpa using (Real.hasDerivAt_cos (x 0)).const_sub 1
    refine (hd.comp_hasFDerivAt x (hcoord x)).congr_fderiv ?_
    ext v
    simp [g, e₀, PiLp.inner_apply, mul_comm]
  have hgrad_eq : ∀ x, gradient f x = g x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hfd x)).gradient
  have hL : TauCeti.HasLipschitzGrad (1 : ℝ) f (gradient f) := by
    refine ⟨zero_le_one, fun x ↦ by rw [hgrad_eq x]; exact hfd x, fun x y ↦ ?_⟩
    rw [hgrad_eq x, hgrad_eq y, one_mul, norm_fin1, norm_fin1]
    simpa [g] using Real.abs_sin_sub_sin_le (x 0) (y 0)
  have hG : ∀ x, ‖gradient f x‖ ≤ 1 := fun x ↦ by
    rw [hgrad_eq x, norm_fin1]
    simpa [g] using Real.abs_sin_le_one (x 0)
  have hfMin : ∀ x, (0 : ℝ) ≤ f x := fun x ↦ by
    dsimp [f]; linarith [Real.cos_le_one (x 0)]
  have hfbdd : ∀ x, (1 : ℝ) ≤ f x + 1 ∧ f x + 1 ≤ 3 := fun x ↦ by
    dsimp [f]
    exact ⟨by linarith [Real.cos_le_one (x 0)], by linarith [Real.neg_one_le_cos (x 0)]⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hstep : (1 / 4 : ℝ) * energyLowerConstD1 1 1 1 0 1 0 (f 0 + 1) +
      (0 : ℝ) * energyLowerConstD2 1 0 (f 0 + 1) < Real.sqrt (0 + 1) := by
    rw [hf0, energyLowerConstD1_def, sqrtObjSmoothConst_def]
    norm_num
  have hpos_bound := aegdm_energy_pos_lower_bound_of_noiseless (by norm_num : 0 < 1) f hL
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl zero_lt_one hfMin (by norm_num : (0 : ℝ) < 0 + 1)
    0 hstep
  have hv0 : transformedGrad f 1 0 0 = 0 := by
    rw [transformedGrad_apply, hgrad_eq 0]
    simp [g]
  have hfixed : ∀ s, (traj s).theta = 0 ∧ (traj s).momentum = 0 ∧ (traj s).energy 0 = 1 := by
    intro s
    induction s with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      dsimp only [traj]
      rw [aegdmTraj_zero, AEGDMState.init_energy, hf0]
      norm_num
    | succ s ih =>
      rcases ih with ⟨ihθ, ihm, ihr⟩
      have hm : (traj (s + 1)).momentum = 0 := by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        dsimp only [traj] at ihθ ihm ⊢
        rw [aegdmTraj_succ, aegdmStep_momentum, ihθ, ihm, PiLp.zero_apply, mul_zero, zero_add, hv0]
      have hr : (traj (s + 1)).energy 0 = 1 := by
        dsimp only [traj] at ihθ ihr ⊢
        rw [aegdmTraj_succ, aegdmStep_energy, ihθ, ihr, hv0]; ring
      have hθ : (traj (s + 1)).theta = 0 := by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        dsimp only [traj] at ihθ hm ⊢
        rw [aegdmTraj_succ, aegdmStep_theta, ihθ]
        have hm0 : (aegdmStep f (1 / 4) 0 1 (aegdmTraj (fun _ ↦ f) (1 / 4) 0 1 0 s)).momentum 0 =
            0 := by
          simpa only [aegdmTraj_succ, PiLp.zero_apply] using
            congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hm
        rw [hm0]; simp
      exact ⟨hθ, hm, hr⟩
  have hrStar_eq : (⨅ i : Fin 1, rStar i) = 1 := by
    have hr0 : rStar 0 = 1 := by
      dsimp [rStar]
      rw [show (fun s : ℕ ↦ (traj s).energy 0) = fun _ ↦ (1 : ℝ) from funext fun s ↦ (hfixed s).2.2,
        ciInf_const]
    rw [ciInf_unique (s := rStar), Fin.default_eq_zero, hr0]
  have hmin_eq : minCoord (traj T).energy = 1 := by
    rw [minCoord_def, ciInf_unique, Fin.default_eq_zero, (hfixed T).2.2]
  have heq : minCoord (traj T).energy = ⨅ i : Fin 1, rStar i := by rw [hmin_eq, hrStar_eq]
  have haegd_not_lt :
      ¬ ((⨅ i : Fin 1, ⨅ s : ℕ, (aegdTraj (fun _ ↦ f) (1 / 4) 1 0 s).energy i) <
          minCoord (aegdTraj (fun _ ↦ f) (1 / 4) 1 0 T).energy) := by
    have hstep_aegd : (1 / 4 : ℝ) * energyLowerConstD1 1 1 1 0 1 0 (f 0 + 1) < Real.sqrt (0 + 1) :=
      by simpa using hstep
    have _ := aegd_energy_pos_lower_bound_of_noiseless (by norm_num : 0 < 1) f hL
      (by norm_num : (0 : ℝ) < 1 / 4) hfMin (by norm_num : (0 : ℝ) < 0 + 1) 0 hstep_aegd
    simpa only [aegdTraj_eq_aegdmTraj_zero, traj, rStar, heq] using lt_irrefl (⨅ i : Fin 1, rStar i)
  exact ⟨hL, hG, hfMin, hfbdd, hstep, hpos_bound.1, heq, by rw [heq]; exact lt_irrefl _,
    haegd_not_lt⟩

end Discrepancy2

/-! ### Discrepancy 3: missing iterate feasibility `θ_t ∈ Θ` in unprojected Theorem 4.3 -/

section Discrepancy3

/-- Sequence of smooth convex quadratic objectives on `EuclideanSpace ℝ (Fin 1)` witnessing
that unprojected AEGDM (Eq. (3.3)) can leave a bounded convex set `Θ` and violate the
Theorem 4.3 regret bound when iterate feasibility `θ_t ∈ Θ` is
omitted. -/
@[nolint defsWithUnderscore]
noncomputable def regretCounterexampleObj : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0, θ => (θ 0 / 10 - 1) ^ 2
  | 1, θ => (θ 0 / 10) ^ 2
  | 2, θ => (θ 0 / 5) ^ 2
  | 3, θ => (θ 0 / 3) ^ 2
  | _ + 4, _ => 0

@[simp] theorem regretCounterexampleObj_zero (θ : EuclideanSpace ℝ (Fin 1)) :
    regretCounterexampleObj 0 θ = (θ 0 / 10 - 1) ^ 2 := by rfl
@[simp] theorem regretCounterexampleObj_one (θ : EuclideanSpace ℝ (Fin 1)) :
    regretCounterexampleObj 1 θ = (θ 0 / 10) ^ 2 := by rfl
@[simp] theorem regretCounterexampleObj_two (θ : EuclideanSpace ℝ (Fin 1)) :
    regretCounterexampleObj 2 θ = (θ 0 / 5) ^ 2 := by rfl
@[simp] theorem regretCounterexampleObj_three (θ : EuclideanSpace ℝ (Fin 1)) :
    regretCounterexampleObj 3 θ = (θ 0 / 3) ^ 2 := by rfl
@[simp] theorem regretCounterexampleObj_add_four (k : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
    regretCounterexampleObj (k + 4) θ = 0 := by rfl

private lemma regretCounterexampleObj_eq_affine :
    (regretCounterexampleObj 0 = fun θ ↦ ((1 / 10 : ℝ) * θ 0 - 1) ^ 2) ∧
      (regretCounterexampleObj 1 = fun θ ↦ ((1 / 10 : ℝ) * θ 0 - 0) ^ 2) ∧
      (regretCounterexampleObj 2 = fun θ ↦ ((1 / 5 : ℝ) * θ 0 - 0) ^ 2) ∧
      (regretCounterexampleObj 3 = fun θ ↦ ((1 / 3 : ℝ) * θ 0 - 0) ^ 2) :=
  ⟨funext fun _ ↦ by rw [regretCounterexampleObj_zero]; ring,
    funext fun _ ↦ by rw [regretCounterexampleObj_one]; ring,
    funext fun _ ↦ by rw [regretCounterexampleObj_two]; ring,
    funext fun _ ↦ by rw [regretCounterexampleObj_three]; ring⟩

private lemma regretCounterexampleObj_reg (t : ℕ) :
    ConvexOn ℝ Set.univ (regretCounterexampleObj t) ∧
      (∀ θ, DifferentiableAt ℝ (regretCounterexampleObj t) θ) ∧
      (∀ θ, 0 < regretCounterexampleObj t θ + 1) := by
  have haff (a b : ℝ) :
      ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (a * y 0 - b) ^ 2) ∧
        (∀ θ, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (a * y 0 - b) ^ 2) θ) ∧
        (∀ θ : EuclideanSpace ℝ (Fin 1), 0 < (a * θ 0 - b) ^ 2 + 1) :=
    ⟨convexOn_affine_sq_fin1 a b, fun θ ↦ (hasGradientAt_affine_sq_fin1 a b θ).differentiableAt,
      fun _ ↦ by positivity⟩
  obtain ⟨heq0, heq1, heq2, heq3⟩ := regretCounterexampleObj_eq_affine
  match t with
  | 0 => rw [heq0]; exact haff _ _
  | 1 => rw [heq1]; exact haff _ _
  | 2 => rw [heq2]; exact haff _ _
  | 3 => rw [heq3]; exact haff _ _
  | k + 4 =>
    rw [show regretCounterexampleObj (k + 4) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ rfl]
    exact ⟨convexOn_const 0 convex_univ, fun _ ↦ differentiableAt_const (0 : ℝ),
      fun _ ↦ by norm_num⟩

private lemma aegdm_mu0_affine_step {f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin 1)} {t : ℕ} {a b x r q : ℝ}
    (hft : f t = fun y : EuclideanSpace ℝ (Fin 1) ↦ (a * y 0 - b) ^ 2)
    (hx : (aegdmTraj f 100 0 1 θ₀ t).theta 0 = x)
    (hr : (aegdmTraj f 100 0 1 θ₀ t).energy 0 = r)
    (hval : (a * x - b) ^ 2 = 1) (hq : a * (a * x - b) = q) :
    f t (aegdmTraj f 100 0 1 θ₀ t).theta + 1 = 2 ∧
      (aegdmTraj f 100 0 1 θ₀ (t + 1)).energy 0 = r / (1 + 100 * q ^ 2) ∧
      (aegdmTraj f 100 0 1 θ₀ (t + 1)).theta 0 =
        x - 200 * (r / (1 + 100 * q ^ 2)) * (q / Real.sqrt 2) := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hf_val : f t (aegdmTraj f 100 0 1 θ₀ t).theta + 1 = 2 := by
    rw [hft]; dsimp only; rw [hx]; linarith
  have hv : transformedGrad (f t) 1 (aegdmTraj f 100 0 1 θ₀ t).theta 0 = q / Real.sqrt 2 := by
    rw [transformedGrad_apply, hf_val, hft, (hasGradientAt_affine_sq_fin1 a b _).gradient, hx]
    change 2 * a * (a * x - b) / (2 * Real.sqrt 2) = q / Real.sqrt 2
    rw [mul_assoc, hq]; field_simp [hsqrt_ne]
  have hr_next : (aegdmTraj f 100 0 1 θ₀ (t + 1)).energy 0 = r / (1 + 100 * q ^ 2) := by
    rw [aegdmTraj_succ, aegdmStep_energy, hr, hv]
    rw [show 1 + 2 * 100 * (q / Real.sqrt 2) ^ 2 = 1 + 100 * q ^ 2 by rw [div_pow, hsqrt_sq]; ring]
  have hm_next : (aegdmTraj f 100 0 1 θ₀ (t + 1)).momentum 0 = q / Real.sqrt 2 := by
    rw [aegdmTraj_succ, aegdmStep_momentum, zero_mul, zero_add, hv]
  refine ⟨hf_val, hr_next, ?_⟩
  rw [aegdmTraj_succ, aegdmStep_theta]; rw [aegdmTraj_succ] at hr_next hm_next
  rw [hx, hr_next, hm_next]; ring

private lemma regretCounterexample_bound_lt :
    regretConstC1 1 0 (1 / 1000) 2 2 *
        Real.sqrt (100 * (9 * Real.sqrt 2 / 2180))⁻¹ * Real.sqrt 4 +
      regretConstC2 1 0 2 2 < 3 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [← hsqrt4]; exact Real.sqrt_le_sqrt (by norm_num)
  have hq_le : Real.sqrt (Real.sqrt 2) ≤ 2 := (Real.sqrt_le_sqrt hsqrt2_le).trans hsqrt2_le
  have hinv_le : (100 * (9 * Real.sqrt 2 / 2180))⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [hsqrt2_ge]
  have hsqrt_inv_le : Real.sqrt (100 * (9 * Real.sqrt 2 / 2180))⁻¹ ≤ 2 :=
    (Real.sqrt_le_sqrt hinv_le).trans_eq hsqrt4
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hC1_eq : regretConstC1 1 0 (1 / 1000) 2 2 = 2 * Real.sqrt (Real.sqrt 2) / 1000 := by
    rw [regretConstC1_def, Nat.cast_one, mul_one]
    linear_combination (Real.sqrt (Real.sqrt 2) / 1000) * hmul
  have hC2_eq : regretConstC2 1 0 2 2 = 2 := by
    rw [regretConstC2_def, Nat.cast_one]; linear_combination hmul
  rw [hC1_eq, hC2_eq, hsqrt4]
  have hprod_le : (2 * Real.sqrt (Real.sqrt 2) / 1000) *
      Real.sqrt (100 * (9 * Real.sqrt 2 / 2180))⁻¹ ≤ (4 / 1000) * 2 :=
    mul_le_mul (by linarith) hsqrt_inv_le (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- Counterexample for unprojected Theorem 4.3:
on `EuclideanSpace ℝ (Fin 1)` with convex box `Θ = [-1/1000, 0]` (`D_∞ = 1/1000`),
`θ₀ = θ* = 0 ∈ Θ`, `η = 100`, `μ = 0`, `c = 1`, `B = 2`, `T = 4`, and smooth convex objectives
`regretCounterexampleObj`, every hypothesis of Theorem 4.3 holds (including global positivity
`f_t(θ) + c > 0`, `θ* = argmin_{θ ∈ Θ} ∑_{t<4} f_t(θ)`, and `f_t(θ_t) + c ≤ 2` for `t < 4`),
yet the unprojected iterate `θ₁ = 10` leaves `Θ` and the cumulative regret `R(4) = 3` strictly
exceeds the bound in Eq. (4.3). -/
theorem erratum_unprojected_regret_counterexample :
    let f := regretCounterexampleObj
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
      boxSet (fun _ : Fin 1 ↦ -(1 / 1000 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let traj := aegdmTraj f 100 0 1 θ₀
    Convex ℝ Θ ∧ θ₀ ∈ Θ ∧ θStar ∈ Θ ∧
      (∀ x ∈ Θ, ∀ y ∈ Θ, ∀ i : Fin 1, |x i - y i| ≤ 1 / 1000) ∧
      (∀ x ∈ Θ, ∑ t ∈ Finset.range 4, f t θStar ≤ ∑ t ∈ Finset.range 4, f t x) ∧
      (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t θ, DifferentiableAt ℝ (f t) θ) ∧
      (∀ t θ, 0 < f t θ + 1) ∧ (∀ t < 4, f t (traj t).theta + 1 ≤ 2) ∧ (traj 1).theta ∉ Θ ∧
      (traj 0).theta 0 = 0 ∧ (traj 0).energy 0 = Real.sqrt 2 ∧
      (traj 1).theta 0 = 10 ∧ (traj 1).energy 0 = Real.sqrt 2 / 2 ∧
      (traj 2).theta 0 = 5 ∧ (traj 2).energy 0 = Real.sqrt 2 / 4 ∧
      (traj 3).theta 0 = 3 ∧ (traj 3).energy 0 = Real.sqrt 2 / 20 ∧
      (traj 4).energy 0 = 9 * Real.sqrt 2 / 2180 ∧
      onlineRegret f (fun t ↦ (traj t).theta) θStar 4 = 3 ∧
      regretConstC1 1 0 (1 / 1000) 2 (f 0 θ₀ + 1) *
          Real.sqrt (∑ i : Fin 1, (100 * (traj 4).energy i)⁻¹) * Real.sqrt 4 +
        regretConstC2 1 0 2 (f 0 θ₀ + 1) <
      onlineRegret f (fun t ↦ (traj t).theta) θStar 4 := by
  intro f Θ θ₀ θStar traj
  obtain ⟨heq0, heq1, heq2, heq3⟩ := regretCounterexampleObj_eq_affine
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hmem0 : θ₀ ∈ Θ := by
    rw [mem_boxSet_iff]; intro i; simp only [θ₀, PiLp.zero_apply]; norm_num
  have hargmin : ∀ x ∈ Θ, ∑ t ∈ Finset.range 4, f t θStar ≤ ∑ t ∈ Finset.range 4, f t x := by
    intro x hx; rw [mem_boxSet_iff] at hx
    have hx0 : x 0 ≤ 0 := (hx 0).2
    have hstar : ∑ t ∈ Finset.range 4, f t θStar = 1 := by simp [Finset.sum_range_succ, f, θStar]
    have hxsum : ∑ t ∈ Finset.range 4, f t x =
        (x 0 / 10 - 1) ^ 2 + (x 0 / 10) ^ 2 + (x 0 / 5) ^ 2 + (x 0 / 3) ^ 2 := by
      simp [Finset.sum_range_succ, f]
    rw [hstar, hxsum]
    have h0sq : 1 ≤ (x 0 / 10 - 1) ^ 2 := by nlinarith
    linarith [show 0 ≤ (x 0 / 10) ^ 2 + (x 0 / 5) ^ 2 + (x 0 / 3) ^ 2 by positivity]
  have hθ0 : (traj 0).theta 0 = 0 := rfl
  have hr0 : (traj 0).energy 0 = Real.sqrt 2 := by
    dsimp only [traj]; rw [aegdmTraj_zero, AEGDMState.init_energy]
    rw [show f 0 θ₀ + 1 = 2 by
      simp only [f, θ₀, regretCounterexampleObj_zero, PiLp.zero_apply]; norm_num]
  obtain ⟨hf0_val, hr1_raw, hθ1_raw⟩ := aegdm_mu0_affine_step heq0 hθ0 hr0
    (by norm_num) (by norm_num : (1 / 10 : ℝ) * (1 / 10 * 0 - 1) = -(1 / 10))
  have hr1 : (traj 1).energy 0 = Real.sqrt 2 / 2 := by dsimp only [traj]; rw [hr1_raw]; ring
  have hθ1 : (traj 1).theta 0 = 10 := by
    dsimp only [traj]; rw [hθ1_raw]; field_simp [hsqrt_ne]; ring
  obtain ⟨hf1_val, hr2_raw, hθ2_raw⟩ := aegdm_mu0_affine_step heq1 hθ1 hr1
    (by norm_num) (by norm_num : (1 / 10 : ℝ) * (1 / 10 * 10 - 0) = 1 / 10)
  have hr2 : (traj 2).energy 0 = Real.sqrt 2 / 4 := by dsimp only [traj]; rw [hr2_raw]; ring
  have hθ2 : (traj 2).theta 0 = 5 := by dsimp only [traj]; rw [hθ2_raw]; field_simp [hsqrt_ne]; ring
  obtain ⟨hf2_val, hr3_raw, hθ3_raw⟩ := aegdm_mu0_affine_step heq2 hθ2 hr2
    (by norm_num) (by norm_num : (1 / 5 : ℝ) * (1 / 5 * 5 - 0) = 1 / 5)
  have hr3 : (traj 3).energy 0 = Real.sqrt 2 / 20 := by dsimp only [traj]; rw [hr3_raw]; ring
  have hθ3 : (traj 3).theta 0 = 3 := by dsimp only [traj]; rw [hθ3_raw]; field_simp [hsqrt_ne]; ring
  obtain ⟨hf3_val, hr4_raw, _⟩ := aegdm_mu0_affine_step heq3 hθ3 hr3
    (by norm_num) (by norm_num : (1 / 3 : ℝ) * (1 / 3 * 3 - 0) = 1 / 3)
  have hr4 : (traj 4).energy 0 = 9 * Real.sqrt 2 / 2180 := by dsimp only [traj]; rw [hr4_raw]; ring
  have hf_le : ∀ t < 4, f t (traj t).theta + 1 ≤ 2 := fun t ht ↦ by
    interval_cases t <;>
      first | exact hf0_val.le | exact hf1_val.le | exact hf2_val.le | exact hf3_val.le
  have hreg : onlineRegret f (fun t ↦ (traj t).theta) θStar 4 = 3 := by
    rw [onlineRegret_succ, onlineRegret_succ, onlineRegret_succ, onlineRegret_succ,
      onlineRegret_zero, zero_add, show f 0 (traj 0).theta = 1 by linarith,
      show f 1 (traj 1).theta = 1 by linarith, show f 2 (traj 2).theta = 1 by linarith,
      show f 3 (traj 3).theta = 1 by linarith]
    simp only [f, θStar, regretCounterexampleObj_zero, regretCounterexampleObj_one,
      regretCounterexampleObj_two, regretCounterexampleObj_three, PiLp.zero_apply]
    norm_num
  exact ⟨convex_boxSet _ _, hmem0, hmem0,
    fun _ hx _ hy i ↦ abs_sub_le_of_mem_boxSet (fun _ ↦ by norm_num) hx hy i,
    hargmin, fun t ↦ (regretCounterexampleObj_reg t).1,
    fun t θ ↦ (regretCounterexampleObj_reg t).2.1 θ,
    fun t θ ↦ (regretCounterexampleObj_reg t).2.2 θ,
    hf_le, fun hmem ↦ by rw [mem_boxSet_iff] at hmem; linarith [(hmem 0).2, hθ1],
    hθ0, hr0, hθ1, hr1, hθ2, hr2, hθ3, hr3, hr4, hreg, by
      rw [hreg, show f 0 θ₀ + 1 = 2 from hf0_val, Fin.sum_univ_one, hr4]
      exact regretCounterexample_bound_lt⟩

end Discrepancy3

/-! ### Discrepancy 4: factor-of-2 omission in Appendix H Table 2 -/

section Discrepancy4

private lemma genericDiagStep_ne_aegdmStep_norm_sq {η : ℝ} (hη : 0 < η) (μ : ℝ) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let st := AEGDMState.init (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Real.sqrt 2)
    genericDiagStep st.theta η (aegdmStep f η μ 1 st).energy
      (aegdmStep f η μ 1 st).momentum ≠ (aegdmStep f η μ 1 st).theta := by
  intro f st heq
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
  rw [genericDiagStep_apply, aegdmStep_theta] at hcoord
  have hv0 : transformedGrad f 1 st.theta 0 = 1 / Real.sqrt 2 := transformedGrad_norm_sq_one
  have hr1_pos : 0 < (aegdmStep f η μ 1 st).energy 0 := by
    rw [aegdmStep_energy]
    exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  have hm1_pos : 0 < (aegdmStep f η μ 1 st).momentum 0 := by
    rw [aegdmStep_momentum]
    simp only [st, AEGDMState.init_momentum, PiLp.zero_apply, mul_zero, zero_add]
    rw [hv0]; positivity
  have hterm_pos : 0 < η * (aegdmStep f η μ 1 st).energy 0 * (aegdmStep f η μ 1 st).momentum 0 :=
    mul_pos (mul_pos hη hr1_pos) hm1_pos
  linarith

/-- Counterexample for the AEGDM row of Appendix H Table 2:
with Algorithm 2's default hyperparameters `η = 1 / 100`, `μ = 9 / 10`, `c = 1` on
`f θ = ‖θ‖ ^ 2` from `θ₀ = !₂[1]` and `r₀ = √2 = √(f θ₀ + c)`, substituting Table 2's diagonal
inverse metric `A_t⁻¹ = diag(r_{t+1})` into Eq. (H.1) (`genericDiagStep`) differs from the
AEGDM update Eq. (3.3) (`aegdmStep`), whereas `A_t⁻¹ = diag(2 r_{t+1})` matches identically
(`aegdmStep_theta_eq_genericDiagStep`). -/
theorem erratum_table2_factor_two_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let η : ℝ := 1 / 100
    let μ : ℝ := 9 / 10
    let c : ℝ := 1
    let st := AEGDMState.init (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Real.sqrt 2)
    (∀ θ, 0 < f θ + c) ∧ st.energy 0 = Real.sqrt (f st.theta + c) ∧
      genericDiagStep st.theta η (aegdmStep f η μ c st).energy
        (aegdmStep f η μ c st).momentum ≠ (aegdmStep f η μ c st).theta ∧
      genericDiagStep st.theta η ((2 : ℝ) • (aegdmStep f η μ c st).energy)
        (aegdmStep f η μ c st).momentum = (aegdmStep f η μ c st).theta := by
  intro f η μ c st
  have hf0 : f st.theta + c = 2 := by dsimp [f, c, st]; rw [norm_sq_fin1]; norm_num
  exact ⟨fun θ ↦ by dsimp [f, c]; positivity, by rw [hf0]; rfl,
    genericDiagStep_ne_aegdmStep_norm_sq (by norm_num : (0 : ℝ) < 1 / 100) (9 / 10),
    (aegdmStep_theta_eq_genericDiagStep f η μ c st).symm⟩

/-- Counterexample for the AEGD row (`μ = 0`) of Appendix H Table 2:
with Algorithm 1's default hyperparameters `η = 1 / 10`, `c = 1` on `f θ = ‖θ‖ ^ 2` from
`θ₀ = !₂[1]` and `r₀ = √2`, Table 2's `A_t⁻¹ = diag(r_{t+1})` also differs from the AEGD update
by the same factor of `2`. -/
theorem erratum_table2_aegd_factor_two_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let η : ℝ := 1 / 10
    let c : ℝ := 1
    let st := AEGDMState.init (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Real.sqrt 2)
    genericDiagStep st.theta η (aegdStep f η c st).energy
        (aegdStep f η c st).momentum ≠ (aegdStep f η c st).theta ∧
      genericDiagStep st.theta η ((2 : ℝ) • (aegdStep f η c st).energy)
        (aegdStep f η c st).momentum = (aegdStep f η c st).theta := by
  intro f η c st
  rw [aegdStep_def]
  exact ⟨genericDiagStep_ne_aegdmStep_norm_sq (by norm_num : (0 : ℝ) < 1 / 10) 0,
    (aegdmStep_theta_eq_genericDiagStep f η 0 c st).symm⟩

end Discrepancy4

end Papers.arxiv_2203_12191
