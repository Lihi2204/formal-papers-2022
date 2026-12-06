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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2203_12191.Algorithm
public import Papers.arxiv_2203_12191.EnergyLowerBounds
public import Papers.arxiv_2203_12191.StochasticAssumptions
public import Papers.arxiv_2203_12191.StochasticConvergencePrep
public import Papers.arxiv_2203_12191.StochasticStability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2203_12191.EnergyBounds
import Papers.arxiv_2203_12191.StochasticConvergence

/-!
# 2D-Rosenbrock Benchmark and Stochastic Non-Convex Witness for AEGDM

This module formalizes the deterministic 2D-Rosenbrock benchmark objective from Section 5.1
together with a genuinely stochastic, non-convex, two-dimensional
finite-sum optimization problem jointly inhabiting Assumption 4.1, Theorem 4.5, Theorem 4.6, and
Theorem 4.7 from Hailiang Liu and Xuping Tian, *An Adaptive Gradient Method
with Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **2D-Rosenbrock benchmark (Section 5.1)**: `rosenbrock2D`,
  `rosenbrock2D_def`, `rosenbrock2D_nonneg`, `rosenbrock2D_eq_zero_iff`, `rosenbrock2D_isMinOn`,
  `rosenbrock2D_isMinOn_iff`, `rosenbrock2D_parabolic_valley`, `rosenbrock2D_not_convex`,
  `rosenbrock2D_hasGradientAt`, `rosenbrock2D_gradient`, `rosenbrock2D_gradient_eq_zero_iff`,
  `rosenbrock2D_add_one_pos`, `rosenbrock2D_init_eval`, `rosenbrock2D_init_gradient`, and
  `rosenbrock2D_aegdm_stability`.
- **Two-dimensional i.i.d. Bernoulli probability space**: `benchSingleProb`, `benchProb`,
  `benchProb_map_eval`, `benchProb_iIndepFun`, `integrable_comp_eval_benchProb`,
  `memLp_comp_eval_benchProb`, and `integral_comp_eval_benchProb`.
- **Stochastic non-convex finite-sum witness (Assumption 4.1, Theorems 4.5, 4.6, and 4.7)**:
  `benchStochObj`, `benchMeanObj`, `benchMeanObj_eq_finiteSumObj`, `benchMeanObj_not_convex`,
  `benchStochObj_false_gradient`, `benchStochObj_true_gradient`, `benchMeanObj_gradient`,
  `benchMeanObj_hasLipschitzGrad`, `benchMeanObj_gradient_norm_le`, `benchStochObj_add_one_ge`,
  `benchStochObj_add_one_le`, `benchStochObj_gradient_norm_le`, `benchMeanObj_ge`,
  `benchStochObj_value_variance_eq`, `benchStochObj_grad_variance_eq`,
  `bench_isStochasticSmoothObj`, `stochAegdm_theorems_nontrivial_fin2`, and
  `stochAegdm_energy_lower_bound_nontrivial_fin2`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 5 & Section 5.1 (2D-Rosenbrock, lines 730, 737–765):
  `rosenbrock2D`, `rosenbrock2D_eq_zero_iff`, `rosenbrock2D_isMinOn`,
  `rosenbrock2D_parabolic_valley`, `rosenbrock2D_not_convex`, `rosenbrock2D_gradient`,
  `rosenbrock2D_add_one_pos`, `rosenbrock2D_init_eval`, `rosenbrock2D_aegdm_stability`.
- Section 4.2 & Section 4.3 (Assumption 4.1, Theorems 4.5–4.7, lines 502–596):
  `bench_isStochasticSmoothObj`, `stochAegdm_theorems_nontrivial_fin2`,
  `stochAegdm_energy_lower_bound_nontrivial_fin2`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Helper for two-dimensional gradients -/

section Fin2GradientHelper

/-- Fréchet derivative of a coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma hasFDerivAt_fin2_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Converts a coordinate-expanded Fréchet derivative on `EuclideanSpace ℝ (Fin 2)` into a
`HasGradientAt` witness with explicit vector `!₂[g0, g1]`. -/
private lemma hasGradientAt_fin2_of_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {g0 g1 : ℝ}
    (hf : HasFDerivAt f (g0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      g1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    HasGradientAt f !₂[g0, g1] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

end Fin2GradientHelper

/-! ### Section 5.1: 2D-Rosenbrock benchmark -/

section Rosenbrock2D

/-- The 2D-Rosenbrock benchmark objective from Section 5.1:
`f(x₀, x₁) = (1 - x₀)^2 + 100 (x₁ - x₀^2)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def rosenbrock2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2

/-- Definitional unfolding of `rosenbrock2D`. -/
theorem rosenbrock2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock2D x = (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2 := by rfl

/-- The 2D-Rosenbrock function is globally nonnegative. -/
theorem rosenbrock2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock2D x := by
  rw [rosenbrock2D_def]
  positivity

/-- The 2D-Rosenbrock function vanishes at `!₂[1, 1]`. -/
@[simp, grind =]
theorem rosenbrock2D_min_eval : rosenbrock2D !₂[1, 1] = 0 := by
  rw [rosenbrock2D_def]
  norm_num

/-- The 2D-Rosenbrock function vanishes if and only if `x = !₂[1, 1]`. -/
theorem rosenbrock2D_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock2D x = 0 ↔ x = !₂[1, 1] := by
  constructor
  · intro h
    rw [rosenbrock2D_def] at h
    have h1 : (1 - x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x 0), sq_nonneg (x 1 - (x 0) ^ 2)]
    have h2 : (x 1 - (x 0) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0), sq_nonneg (x 1 - (x 0) ^ 2)]
    have hx0 : x 0 = 1 := by nlinarith [sq_eq_zero_iff.mp h1]
    have hx1 : x 1 = 1 := by nlinarith [hx0, sq_eq_zero_iff.mp h2]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    exact rosenbrock2D_min_eval

/-- `!₂[1, 1]` is a global minimizer of `rosenbrock2D`. -/
theorem rosenbrock2D_isMinOn : IsMinOn rosenbrock2D univ !₂[1, 1] := by
  intro x _
  rw [rosenbrock2D_min_eval]
  exact rosenbrock2D_nonneg x

/-- `!₂[1, 1]` is the unique global minimizer of `rosenbrock2D`. -/
theorem rosenbrock2D_isMinOn_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn rosenbrock2D univ x ↔ x = !₂[1, 1] := by
  constructor
  · intro hmin
    have hle : rosenbrock2D x ≤ rosenbrock2D !₂[1, 1] := hmin (mem_univ !₂[1, 1])
    rw [rosenbrock2D_min_eval] at hle
    exact (rosenbrock2D_eq_zero_iff x).mp (le_antisymm hle (rosenbrock2D_nonneg x))
  · rintro rfl
    exact rosenbrock2D_isMinOn

/-- Along the parabolic valley `x₁ = x₀^2`, `rosenbrock2D` reduces to `(1 - t)^2`
(`AEGDM.tex` Section 5.1, line 743). -/
theorem rosenbrock2D_parabolic_valley (t : ℝ) :
    rosenbrock2D !₂[t, t ^ 2] = (1 - t) ^ 2 := by
  rw [rosenbrock2D_def]
  simp

/-- The 2D-Rosenbrock function is non-convex on `ℝ²` (witnessed by the midpoint `!₂[0, 1]` of
`!₂[1, 1]` and `!₂[-1, 1]`, where `101 > (0 + 4) / 2`). -/
theorem rosenbrock2D_not_convex : ¬ ConvexOn ℝ univ rosenbrock2D := by
  intro hconv
  have hineq := hconv.2 (mem_univ !₂[(1 : ℝ), 1]) (mem_univ !₂[(-1 : ℝ), 1])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • !₂[(1 : ℝ), 1] + (1 / 2 : ℝ) • !₂[(-1 : ℝ), 1] = !₂[(0 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num
  rw [hmid] at hineq
  have h01 : rosenbrock2D !₂[(0 : ℝ), 1] = 101 := by rw [rosenbrock2D_def]; norm_num
  have h11 : rosenbrock2D !₂[(1 : ℝ), 1] = 0 := rosenbrock2D_min_eval
  have hm11 : rosenbrock2D !₂[(-1 : ℝ), 1] = 4 := by rw [rosenbrock2D_def]; norm_num
  rw [h01, h11, hm11] at hineq
  norm_num at hineq

/-- Exact gradient of `rosenbrock2D` at any point `x ∈ EuclideanSpace ℝ (Fin 2)`. -/
theorem rosenbrock2D_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt rosenbrock2D
      !₂[-2 * (1 - x 0) - 400 * x 0 * (x 1 - (x 0) ^ 2), 200 * (x 1 - (x 0) ^ 2)] x := by
  have hx0 := hasFDerivAt_fin2_coord 0 x
  have hx1 := hasFDerivAt_fin2_coord 1 x
  have hterm1 := (hx0.const_sub 1).pow 2
  have hdiff := hx1.sub (hx0.pow 2)
  have hterm2 := (hdiff.pow 2).const_mul 100
  have hsum : HasFDerivAt rosenbrock2D _ x := hterm1.add hterm2
  refine hasGradientAt_fin2_of_fderiv (hsum.congr_fderiv ?_)
  ext v
  simp only [add_apply, smul_apply, neg_apply, sub_apply, Pi.sub_apply, PiLp.proj_apply,
    smul_eq_mul, Nat.add_one_sub_one, pow_one]
  ring

/-- Formula for `gradient rosenbrock2D x`. -/
theorem rosenbrock2D_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock2D x =
      !₂[-2 * (1 - x 0) - 400 * x 0 * (x 1 - (x 0) ^ 2), 200 * (x 1 - (x 0) ^ 2)] :=
  (rosenbrock2D_hasGradientAt x).gradient

/-- `rosenbrock2D` is everywhere differentiable on `ℝ²`. -/
theorem rosenbrock2D_differentiable : Differentiable ℝ rosenbrock2D := fun x ↦
  (rosenbrock2D_hasGradientAt x).differentiableAt

/-- `rosenbrock2D` is continuous on `ℝ²`. -/
theorem rosenbrock2D_continuous : Continuous rosenbrock2D :=
  rosenbrock2D_differentiable.continuous

/-- `!₂[1, 1]` is the unique stationary point of `rosenbrock2D`. -/
theorem rosenbrock2D_gradient_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock2D x = 0 ↔ x = !₂[1, 1] := by
  rw [rosenbrock2D_gradient]
  constructor
  · intro hg
    have hg0 : -2 * (1 - x 0) - 400 * x 0 * (x 1 - (x 0) ^ 2) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hg1 : 200 * (x 1 - (x 0) ^ 2) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hpar : x 1 = (x 0) ^ 2 := by linarith
    have hx0 : x 0 = 1 := by nlinarith [hg0, hpar]
    have hx1 : x 1 = 1 := by nlinarith [hx0, hpar]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    ext i
    fin_cases i <;> norm_num

/-- Strict positivity of the shifted Rosenbrock objective `f(x) + 1 > 0`, justifying the default
energy shift `c = 1` in Section 5 (`AEGDM.tex` line 730). -/
theorem rosenbrock2D_add_one_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < rosenbrock2D x + 1 := by
  linarith [rosenbrock2D_nonneg x]

/-- Initial function value `f(-3, -4) = 16916` at the Section 5.1 starting point `(-3, -4)`
(`AEGDM.tex` line 764). -/
theorem rosenbrock2D_init_eval : rosenbrock2D !₂[-3, -4] = 16916 := by
  rw [rosenbrock2D_def]
  norm_num

/-- Initial gradient `∇f(-3, -4) = (-15608, -2600)` at the Section 5.1 starting point. -/
theorem rosenbrock2D_init_gradient :
    gradient rosenbrock2D !₂[-3, -4] = !₂[-15608, -2600] := by
  rw [rosenbrock2D_gradient]
  ext i
  fin_cases i <;> norm_num

/-- Deterministic AEGDM run on `rosenbrock2D` from the Section 5.1 initial point `(-3, -4)` with
`aegdmDefaultParams` (`η = 0.01`, `μ = 0.9`, `c = 1`) preserves strict positivity of energy,
strictly decreases both energy coordinates on the first step, moves away from `(-3, -4)`, has
monotone energy coordinates, and satisfies the Theorem 4.1 squared step-size series bound. -/
theorem rosenbrock2D_aegdm_stability :
    let traj := aegdmTraj (fun _ ↦ rosenbrock2D) aegdmDefaultParams.lr
      aegdmDefaultParams.momentum aegdmDefaultParams.shift !₂[-3, -4]
    (∀ t i, 0 < (traj t).energy i) ∧
      (∀ i, Antitone fun t ↦ (traj t).energy i) ∧
      (∀ i, (traj 1).energy i < (traj 0).energy i) ∧
      (traj 1).theta ≠ !₂[-3, -4] ∧
      ∑' t, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤
        2 * aegdmDefaultParams.lr * (2 : ℝ) / (1 - aegdmDefaultParams.momentum) ^ 2 *
          (16916 + aegdmDefaultParams.shift) := by
  intro traj
  have h0 : 0 < rosenbrock2D !₂[-3, -4] + aegdmDefaultParams.shift := by
    simpa [aegdmDefaultParams_shift] using rosenbrock2D_add_one_pos !₂[-3, -4]
  have hη_pos : 0 < aegdmDefaultParams.lr := aegdmDefaultParams_isAdmissible.lr_pos
  have hμ0 : 0 ≤ aegdmDefaultParams.momentum := aegdmDefaultParams_isAdmissible.momentum_nonneg
  have hμ1 : aegdmDefaultParams.momentum < 1 := aegdmDefaultParams_isAdmissible.momentum_lt_one
  have hv_ne : ∀ i : Fin 2,
      transformedGrad rosenbrock2D aegdmDefaultParams.shift !₂[-3, -4] i ≠ 0 := by
    intro i
    rw [transformedGrad_apply, rosenbrock2D_init_eval, aegdmDefaultParams_shift,
      rosenbrock2D_init_gradient]
    have hden : 2 * Real.sqrt (16916 + 1) ≠ 0 := by positivity
    fin_cases i
    · exact div_ne_zero (by norm_num) hden
    · exact div_ne_zero (by norm_num) hden
  have hpos : ∀ t i, 0 < (traj t).energy i := fun t i ↦
    aegdm_energy_pos (fun _ ↦ rosenbrock2D) hη_pos.le aegdmDefaultParams.momentum
      aegdmDefaultParams.shift h0 t i
  have hanti : ∀ i, Antitone fun t ↦ (traj t).energy i := fun i ↦
    aegdm_energy_antitone (fun _ ↦ rosenbrock2D) hη_pos.le aegdmDefaultParams.momentum
      aegdmDefaultParams.shift h0 i
  have hlt1 : ∀ i, (traj 1).energy i < (traj 0).energy i := fun i ↦
    (aegdm_energy_succ_lt_iff (fun _ ↦ rosenbrock2D) hη_pos aegdmDefaultParams.momentum
      aegdmDefaultParams.shift h0 0 i).mpr (by simpa [traj] using hv_ne i)
  have hmove : (traj 1).theta ≠ !₂[-3, -4] := by
    intro heq
    have hc : (traj 1).theta 0 = (!₂[-3, -4] : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    have hstep0 : (traj 1).theta 0 = (!₂[-3, -4] : EuclideanSpace ℝ (Fin 2)) 0 -
        2 * aegdmDefaultParams.lr * (traj 1).energy 0 *
          transformedGrad rosenbrock2D aegdmDefaultParams.shift !₂[-3, -4] 0 := by
      simp [traj]
    rw [hstep0, sub_eq_self] at hc
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hη_pos.ne') (hpos 1 0).ne') (hv_ne 0) hc
  have htsum : ∑' t, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤
      2 * aegdmDefaultParams.lr * (2 : ℝ) / (1 - aegdmDefaultParams.momentum) ^ 2 *
        (16916 + aegdmDefaultParams.shift) := by
    simpa [traj, rosenbrock2D_init_eval] using
      aegdm_tsum_step_sq_le (fun _ ↦ rosenbrock2D) hη_pos hμ0 hμ1 aegdmDefaultParams.shift h0
  exact ⟨hpos, hanti, hlt1, hmove, htsum⟩

end Rosenbrock2D

/-! ### Two-dimensional i.i.d. fair Bernoulli probability space -/

section StochasticProbSpace

/-- Fair coin probability measure on `Bool`, assigning mass `1 / 2` to `true` and `1 / 2` to
`false`. -/
@[nolint defsWithUnderscore]
noncomputable def benchSingleProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `benchSingleProb`. -/
theorem benchSingleProb_def :
    benchSingleProb = ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl

instance instIsProbabilityMeasureBenchSingleProb : IsProbabilityMeasure benchSingleProb := by
  rw [benchSingleProb_def]
  infer_instance

/-- `benchSingleProb` assigns real probability `1 / 2` to `{true}`. -/
@[simp, grind =]
theorem benchSingleProb_real_singleton_true : benchSingleProb.real {true} = 1 / 2 := by
  rw [benchSingleProb_def,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]

/-- `benchSingleProb` assigns real probability `1 / 2` to `{false}`. -/
@[simp, grind =]
theorem benchSingleProb_real_singleton_false : benchSingleProb.real {false} = 1 / 2 := by
  rw [benchSingleProb_def,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
  norm_num

/-- Infinite product probability measure of i.i.d. fair `Bool` samples on `ℕ → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def benchProb : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ benchSingleProb)

/-- Definitional unfolding of `benchProb`. -/
theorem benchProb_def : benchProb = Measure.infinitePi (fun _ : ℕ ↦ benchSingleProb) := by rfl

instance instIsProbabilityMeasureBenchProb : IsProbabilityMeasure benchProb := by
  rw [benchProb_def]
  infer_instance

/-- Each coordinate evaluation `ω ↦ ω t` pushes `benchProb` forward to `benchSingleProb`. -/
theorem benchProb_map_eval (t : ℕ) :
    benchProb.map (fun ω : ℕ → Bool ↦ ω t) = benchSingleProb := by
  rw [benchProb_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ benchSingleProb) t

/-- The coordinate sampling process `ξ t ω = ω t` is mutually independent under `benchProb`. -/
theorem benchProb_iIndepFun : iIndepFun (fun t (ω : ℕ → Bool) ↦ ω t) benchProb := by
  rw [benchProb_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ benchSingleProb) (X := fun _ (z : Bool) ↦ z) (fun _ ↦ measurable_id)

/-- Any function of a single sample `ω t` is integrable under `benchProb`. -/
theorem integrable_comp_eval_benchProb {E : Type*} [NormedAddCommGroup E] (t : ℕ) (h : Bool → E) :
    Integrable (fun ω : ℕ → Bool ↦ h (ω t)) benchProb := by
  refine Integrable.of_bound
    ((StronglyMeasurable.of_discrete (f := h)).comp_measurable
      (measurable_pi_apply t)).aestronglyMeasurable
    (max ‖h false‖ ‖h true‖) (Eventually.of_forall fun ω ↦ ?_)
  cases ω t
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Any function of a single sample `ω t` belongs to `L²(benchProb)`. -/
theorem memLp_comp_eval_benchProb {E : Type*} [NormedAddCommGroup E] (t : ℕ) (h : Bool → E) :
    MemLp (fun ω : ℕ → Bool ↦ h (ω t)) 2 benchProb := by
  refine MemLp.of_bound
    ((StronglyMeasurable.of_discrete (f := h)).comp_measurable
      (measurable_pi_apply t)).aestronglyMeasurable
    (max ‖h false‖ ‖h true‖) (Eventually.of_forall fun ω ↦ ?_)
  cases ω t
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Expectation of `ω ↦ h (ω t)` under `benchProb` equals the fair average
`(1 / 2) • h false + (1 / 2) • h true`. -/
theorem integral_comp_eval_benchProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t : ℕ) (h : Bool → E) :
    ∫ ω, h (ω t) ∂benchProb = (1 / 2 : ℝ) • h false + (1 / 2 : ℝ) • h true := by
  have hmap := integral_map (μ := benchProb) (φ := fun ω : ℕ → Bool ↦ ω t)
    (measurable_pi_apply t).aemeasurable
    (StronglyMeasurable.of_discrete (f := h)).aestronglyMeasurable
  rw [benchProb_map_eval t] at hmap
  rw [← hmap, benchSingleProb_def, ProbabilityTheory.integral_bernoulliMeasure]
  change (1 / 2 : ℝ) • h true + (1 - 1 / 2 : ℝ) • h false = _
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, add_comm]

end StochasticProbSpace

/-! ### Non-degenerate `n = 2` stochastic non-convex witness (Theorems 4.5, 4.6, and 4.7) -/

section StochasticWitness

/-- Two-component stochastic non-convex objective on `EuclideanSpace ℝ (Fin 2)` indexed by
`z : Bool`:
- `z = false`: `3 + cos(θ₀) + (1 / 2) cos(θ₁)`,
- `z = true`:  `3 + (1 / 2) cos(θ₀) + cos(θ₁)`. -/
@[nolint defsWithUnderscore]
noncomputable def benchStochObj : Bool → EuclideanSpace ℝ (Fin 2) → ℝ
  | false, θ => 3 + Real.cos (θ 0) + (1 / 2) * Real.cos (θ 1)
  | true,  θ => 3 + (1 / 2) * Real.cos (θ 0) + Real.cos (θ 1)

/-- Evaluation of `benchStochObj` on `false`. -/
@[simp, grind =]
theorem benchStochObj_false (θ : EuclideanSpace ℝ (Fin 2)) :
    benchStochObj false θ = 3 + Real.cos (θ 0) + (1 / 2) * Real.cos (θ 1) := by rfl

/-- Evaluation of `benchStochObj` on `true`. -/
@[simp, grind =]
theorem benchStochObj_true (θ : EuclideanSpace ℝ (Fin 2)) :
    benchStochObj true θ = 3 + (1 / 2) * Real.cos (θ 0) + Real.cos (θ 1) := by rfl

/-- Expected objective `f(θ) = 3 + (3 / 4) cos(θ₀) + (3 / 4) cos(θ₁)` of `benchStochObj` under
`benchProb`. -/
@[nolint defsWithUnderscore]
noncomputable def benchMeanObj (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 + (3 / 4) * Real.cos (θ 0) + (3 / 4) * Real.cos (θ 1)

/-- Definitional unfolding of `benchMeanObj`. -/
theorem benchMeanObj_def (θ : EuclideanSpace ℝ (Fin 2)) :
    benchMeanObj θ = 3 + (3 / 4) * Real.cos (θ 0) + (3 / 4) * Real.cos (θ 1) := by rfl

/-- `benchMeanObj` realizes a two-term `finiteSumObj` over the two components of `benchStochObj`.
-/
theorem benchMeanObj_eq_finiteSumObj (θ : EuclideanSpace ℝ (Fin 2)) :
    benchMeanObj θ = finiteSumObj ![benchStochObj false, benchStochObj true] θ := by
  rw [benchMeanObj_def, finiteSumObj_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, benchStochObj_false, benchStochObj_true]
  ring

/-- The mean objective `benchMeanObj` is non-convex on `ℝ²` (witnessed by the midpoint `!₂[0, 0]`
of `!₂[π, 0]` and `!₂[-π, 0]`, where `9 / 2 > 3`). -/
theorem benchMeanObj_not_convex : ¬ ConvexOn ℝ univ benchMeanObj := by
  intro hconv
  have hineq := hconv.2 (mem_univ !₂[Real.pi, 0]) (mem_univ !₂[-Real.pi, 0])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • !₂[Real.pi, 0] + (1 / 2 : ℝ) • !₂[-Real.pi, 0] = !₂[(0 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp
  rw [hmid] at hineq
  have h0 : benchMeanObj !₂[(0 : ℝ), 0] = 9 / 2 := by
    rw [benchMeanObj_def]; simp [Real.cos_zero]; norm_num
  have hpi : benchMeanObj !₂[Real.pi, 0] = 3 := by
    rw [benchMeanObj_def]; simp [Real.cos_pi, Real.cos_zero]
  have hmpi : benchMeanObj !₂[-Real.pi, 0] = 3 := by
    rw [benchMeanObj_def]; simp [Real.cos_neg, Real.cos_pi, Real.cos_zero]
  rw [h0, hpi, hmpi] at hineq
  norm_num at hineq

/-- Shared gradient computation for linear combinations `c₀ + a cos(θ₀) + b cos(θ₁)`. -/
private lemma hasGradientAt_cos_linear (c0 a b : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        c0 + a * Real.cos (y 0) + b * Real.cos (y 1))
      !₂[-a * Real.sin (θ 0), -b * Real.sin (θ 1)] θ := by
  have hc0 := ((Real.hasDerivAt_cos (θ 0)).comp_hasFDerivAt θ
    (hasFDerivAt_fin2_coord 0 θ)).const_mul a
  have hc1 := ((Real.hasDerivAt_cos (θ 1)).comp_hasFDerivAt θ
    (hasFDerivAt_fin2_coord 1 θ)).const_mul b
  have hsum := (hc0.const_add c0).add hc1
  refine hasGradientAt_fin2_of_fderiv (hsum.congr_fderiv ?_)
  ext v
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

/-- Exact gradient witness for `benchStochObj false`. -/
theorem benchStochObj_false_hasGradientAt (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (benchStochObj false) !₂[-Real.sin (θ 0), -(1 / 2) * Real.sin (θ 1)] θ := by
  have hf : benchStochObj false = fun y : EuclideanSpace ℝ (Fin 2) ↦
      3 + 1 * Real.cos (y 0) + (1 / 2) * Real.cos (y 1) := by
    funext y; rw [benchStochObj_false, one_mul]
  rw [hf]
  convert hasGradientAt_cos_linear 3 1 (1 / 2) θ using 1
  ext i
  fin_cases i <;> simp

/-- Formula for `gradient (benchStochObj false) θ`. -/
theorem benchStochObj_false_gradient (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (benchStochObj false) θ = !₂[-Real.sin (θ 0), -(1 / 2) * Real.sin (θ 1)] :=
  (benchStochObj_false_hasGradientAt θ).gradient

/-- Exact gradient witness for `benchStochObj true`. -/
theorem benchStochObj_true_hasGradientAt (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (benchStochObj true) !₂[-(1 / 2) * Real.sin (θ 0), -Real.sin (θ 1)] θ := by
  have hf : benchStochObj true = fun y : EuclideanSpace ℝ (Fin 2) ↦
      3 + (1 / 2) * Real.cos (y 0) + 1 * Real.cos (y 1) := by
    funext y; rw [benchStochObj_true, one_mul]
  rw [hf]
  convert hasGradientAt_cos_linear 3 (1 / 2) 1 θ using 1
  ext i
  fin_cases i <;> simp

/-- Formula for `gradient (benchStochObj true) θ`. -/
theorem benchStochObj_true_gradient (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (benchStochObj true) θ = !₂[-(1 / 2) * Real.sin (θ 0), -Real.sin (θ 1)] :=
  (benchStochObj_true_hasGradientAt θ).gradient

/-- Exact gradient witness for `benchMeanObj`. -/
theorem benchMeanObj_hasGradientAt (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt benchMeanObj
      !₂[-(3 / 4) * Real.sin (θ 0), -(3 / 4) * Real.sin (θ 1)] θ :=
  hasGradientAt_cos_linear 3 (3 / 4) (3 / 4) θ

/-- Formula for `gradient benchMeanObj θ`. -/
theorem benchMeanObj_gradient (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient benchMeanObj θ = !₂[-(3 / 4) * Real.sin (θ 0), -(3 / 4) * Real.sin (θ 1)] :=
  (benchMeanObj_hasGradientAt θ).gradient

/-- Each stochastic component `benchStochObj z` is continuous on `ℝ²`. -/
theorem benchStochObj_continuous (z : Bool) : Continuous (benchStochObj z) := by
  cases z
  · exact Differentiable.continuous fun θ ↦ (benchStochObj_false_hasGradientAt θ).differentiableAt
  · exact Differentiable.continuous fun θ ↦ (benchStochObj_true_hasGradientAt θ).differentiableAt

/-- `benchMeanObj` is continuous on `ℝ²`. -/
theorem benchMeanObj_continuous : Continuous benchMeanObj :=
  Differentiable.continuous fun θ ↦ (benchMeanObj_hasGradientAt θ).differentiableAt

/-- `benchMeanObj` is `1`-smooth (`TauCeti.HasLipschitzGrad 1`). -/
theorem benchMeanObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 benchMeanObj (gradient benchMeanObj) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [benchMeanObj_gradient x]
    exact (benchMeanObj_hasGradientAt x).hasFDerivAt
  · rw [one_mul]
    have hsq : ‖gradient benchMeanObj x - gradient benchMeanObj y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [benchMeanObj_gradient x, benchMeanObj_gradient y,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x 0) (y 0)) 2
      have h1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x 1) (y 1)) 2
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Uniform lower bound `2 ≤ benchStochObj z x + 1` (with shift `c = 1`, `a = 2`). -/
theorem benchStochObj_add_one_ge (x : EuclideanSpace ℝ (Fin 2)) (z : Bool) :
    2 ≤ benchStochObj z x + 1 := by
  cases z
  · rw [benchStochObj_false]; linarith [Real.neg_one_le_cos (x 0), Real.neg_one_le_cos (x 1)]
  · rw [benchStochObj_true]; linarith [Real.neg_one_le_cos (x 0), Real.neg_one_le_cos (x 1)]

/-- Uniform upper bound `benchStochObj z x + 1 ≤ 6` (with shift `c = 1`, `B = 6`). -/
theorem benchStochObj_add_one_le (x : EuclideanSpace ℝ (Fin 2)) (z : Bool) :
    benchStochObj z x + 1 ≤ 6 := by
  cases z
  · rw [benchStochObj_false]; linarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)]
  · rw [benchStochObj_true]; linarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)]

/-- Uniform stochastic gradient norm bound `‖gradient (benchStochObj z) x‖ ≤ 2` (`Ginf = 2`). -/
theorem benchStochObj_gradient_norm_le (x : EuclideanSpace ℝ (Fin 2)) (z : Bool) :
    ‖gradient (benchStochObj z) x‖ ≤ 2 := by
  have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
  have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  have hsq : ‖gradient (benchStochObj z) x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    cases z
    · rw [benchStochObj_false_gradient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · rw [benchStochObj_true_gradient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Global lower bound `3 / 2 ≤ benchMeanObj θ` (`fMin = 3 / 2`). -/
theorem benchMeanObj_ge (θ : EuclideanSpace ℝ (Fin 2)) : 3 / 2 ≤ benchMeanObj θ := by
  rw [benchMeanObj_def]; linarith [Real.neg_one_le_cos (θ 0), Real.neg_one_le_cos (θ 1)]

/-- Unbiasedness of the stochastic objective `benchStochObj (ω t) θ` under `benchProb`. -/
theorem benchStochObj_integral_eq (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, benchStochObj (ω t) θ ∂benchProb = benchMeanObj θ := by
  rw [integral_comp_eval_benchProb t (fun z ↦ benchStochObj z θ),
    benchStochObj_false, benchStochObj_true, benchMeanObj_def]
  simp only [smul_eq_mul]; ring

/-- Unbiasedness of the stochastic gradient `gradient (benchStochObj (ω t)) θ` under `benchProb`.
-/
theorem benchStochObj_gradient_integral_eq (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, gradient (benchStochObj (ω t)) θ ∂benchProb = gradient benchMeanObj θ := by
  rw [integral_comp_eval_benchProb t (fun z ↦ gradient (benchStochObj z) θ),
    benchStochObj_false_gradient, benchStochObj_true_gradient, benchMeanObj_gradient]
  ext i; fin_cases i <;> simp <;> ring

/-- Exact stochastic objective variance formula:
`E[|f(θ; ξ_t) - f(θ)|^2] = (1 / 16) * (cos(θ₀) - cos(θ₁))^2`. -/
theorem benchStochObj_value_variance_eq (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, |benchStochObj (ω t) θ - benchMeanObj θ| ^ 2 ∂benchProb =
      (1 / 16 : ℝ) * (Real.cos (θ 0) - Real.cos (θ 1)) ^ 2 := by
  rw [integral_comp_eval_benchProb t (fun z ↦ |benchStochObj z θ - benchMeanObj θ| ^ 2)]
  simp only [smul_eq_mul, sq_abs, benchStochObj_false, benchStochObj_true, benchMeanObj_def]
  ring

/-- Uniform objective variance bound `E[|f(θ; ξ_t) - f(θ)|^2] ≤ (1 / 2)^2` (`σf = 1 / 2`). -/
theorem benchStochObj_value_variance_le (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, |benchStochObj (ω t) θ - benchMeanObj θ| ^ 2 ∂benchProb ≤ (1 / 2 : ℝ) ^ 2 := by
  rw [benchStochObj_value_variance_eq]
  nlinarith [Real.neg_one_le_cos (θ 0), Real.cos_le_one (θ 0),
    Real.neg_one_le_cos (θ 1), Real.cos_le_one (θ 1)]

/-- Exact stochastic gradient variance formula:
`E[‖∇f(θ; ξ_t) - ∇f(θ)‖^2] = (1 / 16) * (sin(θ₀)^2 + sin(θ₁)^2)`. -/
theorem benchStochObj_grad_variance_eq (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, ‖gradient (benchStochObj (ω t)) θ - gradient benchMeanObj θ‖ ^ 2 ∂benchProb =
      (1 / 16 : ℝ) * (Real.sin (θ 0) ^ 2 + Real.sin (θ 1) ^ 2) := by
  rw [integral_comp_eval_benchProb t
    (fun z ↦ ‖gradient (benchStochObj z) θ - gradient benchMeanObj θ‖ ^ 2)]
  rw [benchStochObj_false_gradient, benchStochObj_true_gradient, benchMeanObj_gradient,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [smul_eq_mul, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Uniform gradient variance bound `E[‖∇f(θ; ξ_t) - ∇f(θ)‖^2] ≤ (1 / 2)^2` (`σg = 1 / 2`). -/
theorem benchStochObj_grad_variance_le (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, ‖gradient (benchStochObj (ω t)) θ - gradient benchMeanObj θ‖ ^ 2 ∂benchProb ≤
      (1 / 2 : ℝ) ^ 2 := by
  rw [benchStochObj_grad_variance_eq]
  nlinarith [Real.sin_sq_le_one (θ 0), Real.sin_sq_le_one (θ 1)]

/-- Strictly positive objective variance `1 / 16` at `!₂[π / 2, 0]`. -/
theorem benchStochObj_value_variance_at_init :
    ∫ ω, |benchStochObj (ω 0) !₂[Real.pi / 2, 0] - benchMeanObj !₂[Real.pi / 2, 0]| ^ 2
        ∂benchProb = 1 / 16 := by
  rw [benchStochObj_value_variance_eq]
  simp [Real.cos_pi_div_two, Real.cos_zero]

/-- Strictly positive gradient variance `1 / 16` at `!₂[π / 2, 0]`. -/
theorem benchStochObj_grad_variance_at_init :
    ∫ ω, ‖gradient (benchStochObj (ω 0)) !₂[Real.pi / 2, 0] -
        gradient benchMeanObj !₂[Real.pi / 2, 0]‖ ^ 2 ∂benchProb = 1 / 16 := by
  rw [benchStochObj_grad_variance_eq]
  simp [Real.sin_pi_div_two, Real.sin_zero]

/-- The two-dimensional non-convex stochastic witness satisfies every condition of Assumption 4.1
(`IsStochasticSmoothObj`) with `L = 1`, `σg = 1 / 2`, and `σf = 1 / 2`. -/
theorem bench_isStochasticSmoothObj :
    IsStochasticSmoothObj benchMeanObj benchStochObj benchProb (fun t ω ↦ ω t)
      1 (1 / 2) (1 / 2) := by
  rw [isStochasticSmoothObj_iff]
  have hunc := measurable_uncurry_of_countable (f := benchStochObj) fun z ↦
    (benchStochObj_continuous z).measurable
  refine ⟨by norm_num, by norm_num, benchMeanObj_hasLipschitzGrad,
    fun t ↦ measurable_pi_apply t, benchProb_iIndepFun, hunc.1, hunc.2,
    fun t θ ↦ integrable_comp_eval_benchProb t (fun z ↦ benchStochObj z θ),
    fun t θ ↦ integrable_comp_eval_benchProb t (fun z ↦ gradient (benchStochObj z) θ),
    benchStochObj_integral_eq, benchStochObj_gradient_integral_eq,
    fun t θ ↦ memLp_comp_eval_benchProb t (fun z ↦ benchStochObj z θ - benchMeanObj θ),
    fun t θ ↦ memLp_comp_eval_benchProb t
      (fun z ↦ gradient (benchStochObj z) θ - gradient benchMeanObj θ),
    benchStochObj_grad_variance_le, benchStochObj_value_variance_le⟩

/-- Global gradient norm bound `‖gradient benchMeanObj x‖ ≤ 2` (`Ginf = 2`). -/
theorem benchMeanObj_gradient_norm_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient benchMeanObj x‖ ≤ 2 := by
  have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
  have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  have hsq : ‖gradient benchMeanObj x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [benchMeanObj_gradient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  exact le_of_sq_le_sq hsq (by norm_num)

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the
non-convex stochastic objective `(benchMeanObj, benchStochObj, benchProb)` has strictly positive
gradient and value variance at `θ₀ = !₂[π / 2, 0]`, satisfies Assumption 4.1
(`IsStochasticSmoothObj`), and jointly instantiates Theorem 4.5
(`stochAegdm_integral_energy_antitone`, `stochAegdm_tsum_integral_step_sq_le`) and Theorem 4.6
(`stochAegdm_convergence_rate`) on `aegdmDefaultParams` for every horizon `T ≥ 1`. -/
theorem stochAegdm_theorems_nontrivial_fin2 :
    ¬ ConvexOn ℝ univ benchMeanObj ∧
      0 < ∫ ω, ‖gradient (benchStochObj (ω 0)) !₂[Real.pi / 2, 0] -
          gradient benchMeanObj !₂[Real.pi / 2, 0]‖ ^ 2 ∂benchProb ∧
      0 < ∫ ω, |benchStochObj (ω 0) !₂[Real.pi / 2, 0] -
          benchMeanObj !₂[Real.pi / 2, 0]| ^ 2 ∂benchProb ∧
      IsStochasticSmoothObj benchMeanObj benchStochObj benchProb (fun t ω ↦ ω t)
        1 (1 / 2) (1 / 2) ∧
      (∀ i : Fin 2, Antitone fun t ↦
        ∫ ω, (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
          aegdmDefaultParams.shift !₂[Real.pi / 2, 0] (fun s ω ↦ ω s) t ω).energy i ∂benchProb) ∧
      (∑' t, ∫ ω, ‖(stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
          aegdmDefaultParams.shift !₂[Real.pi / 2, 0] (fun s ω ↦ ω s) (t + 1) ω).theta -
        (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
          aegdmDefaultParams.shift !₂[Real.pi / 2, 0] (fun s ω ↦ ω s) t ω).theta‖ ^ 2 ∂benchProb ≤
        2 * aegdmDefaultParams.lr * (2 : ℝ) / (1 - aegdmDefaultParams.momentum) ^ 2 *
          (benchMeanObj !₂[Real.pi / 2, 0] + aegdmDefaultParams.shift)) ∧
      (∀ T : ℕ, 1 ≤ T →
        (T : ℝ)⁻¹ * ∫ ω, minCoord
            (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
              aegdmDefaultParams.shift !₂[Real.pi / 2, 0] (fun s ω ↦ ω s) T ω).energy *
            ∑ t ∈ Finset.range T,
              ‖gradient benchMeanObj
                (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
                  aegdmDefaultParams.shift !₂[Real.pi / 2, 0] (fun s ω ↦ ω s) t ω).theta‖ ^ 2
            ∂benchProb ≤
          (stochConvConstC1 (benchMeanObj !₂[Real.pi / 2, 0]) (3 / 2) 6 +
              stochConvConstC2 aegdmDefaultParams.lr aegdmDefaultParams.momentum 1 2 2 6
                (benchMeanObj !₂[Real.pi / 2, 0] + aegdmDefaultParams.shift) * (2 : ℝ) +
              stochConvConstC3 aegdmDefaultParams.momentum aegdmDefaultParams.lr 2 6
                (benchMeanObj !₂[Real.pi / 2, 0] + aegdmDefaultParams.shift) * (1 / 2) *
                Real.sqrt ((2 : ℝ) * (T : ℝ))) /
            (aegdmDefaultParams.lr * (T : ℝ))) := by
  let ξ : ℕ → (ℕ → Bool) → Bool := fun s ω ↦ ω s
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, 0]
  have hasp := bench_isStochasticSmoothObj
  have hη : 0 < aegdmDefaultParams.lr := aegdmDefaultParams_isAdmissible.lr_pos
  have hμ0 : 0 ≤ aegdmDefaultParams.momentum := aegdmDefaultParams_isAdmissible.momentum_nonneg
  have hμ1 : aegdmDefaultParams.momentum < 1 := aegdmDefaultParams_isAdmissible.momentum_lt_one
  have ha : (0 : ℝ) < 2 := by norm_num
  have ha_stoch : ∀ x z, 2 ≤ benchStochObj z x + aegdmDefaultParams.shift := fun x z ↦ by
    simpa [aegdmDefaultParams_shift] using benchStochObj_add_one_ge x z
  have hB_stoch : ∀ x z, benchStochObj z x + aegdmDefaultParams.shift ≤ 6 := fun x z ↦ by
    simpa [aegdmDefaultParams_shift] using benchStochObj_add_one_le x z
  have h0_pos : ∀ ω : ℕ → Bool, 0 < benchStochObj (ξ 0 ω) θ₀ + aegdmDefaultParams.shift :=
    fun ω ↦ ha.trans_le (ha_stoch θ₀ (ξ 0 ω))
  have hf_unc : Measurable (Function.uncurry benchStochObj) := hasp.measurable_uncurry_fStoch
  have hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (benchStochObj z) θ) :=
    hasp.measurable_uncurry_gradient
  have hξm : ∀ t, Measurable (ξ t) := hasp.measurable_sample
  have hr_meas : ∀ t, Measurable (fun ω : ℕ → Bool ↦
      (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
        aegdmDefaultParams.shift θ₀ ξ t ω).energy) := fun t ↦
    (measurable_stochAegdmTraj_energy hf_unc hg_unc aegdmDefaultParams.lr
      aegdmDefaultParams.momentum aegdmDefaultParams.shift θ₀ ξ t).mono
      (sampleSigma_le hξm (max t 1)) le_rfl
  have hθ_meas : ∀ t, Measurable (fun ω : ℕ → Bool ↦
      (stochAegdmTraj benchStochObj aegdmDefaultParams.lr aegdmDefaultParams.momentum
        aegdmDefaultParams.shift θ₀ ξ t ω).theta) := fun t ↦
    (measurable_stochAegdmTraj_theta hf_unc hg_unc aegdmDefaultParams.lr
      aegdmDefaultParams.momentum aegdmDefaultParams.shift θ₀ ξ t).mono
      (sampleSigma_le hξm t) le_rfl
  have hsqrt_int : Integrable (fun ω : ℕ → Bool ↦
      Real.sqrt (benchStochObj (ξ 0 ω) θ₀ + aegdmDefaultParams.shift)) benchProb :=
    integrable_comp_eval_benchProb 0 fun z ↦
      Real.sqrt (benchStochObj z θ₀ + aegdmDefaultParams.shift)
  have hf0_int : Integrable (fun ω : ℕ → Bool ↦ benchStochObj (ξ 0 ω) θ₀) benchProb :=
    integrable_comp_eval_benchProb 0 fun z ↦ benchStochObj z θ₀
  refine ⟨benchMeanObj_not_convex, ?_, ?_, hasp, ?_, ?_, ?_⟩
  · rw [benchStochObj_grad_variance_at_init]; norm_num
  · rw [benchStochObj_value_variance_at_init]; norm_num
  · intro i
    exact stochAegdm_integral_energy_antitone benchStochObj hη.le aegdmDefaultParams.momentum
      aegdmDefaultParams.shift h0_pos hsqrt_int hr_meas i
  · exact stochAegdm_tsum_integral_step_sq_le benchStochObj hη hμ0 hμ1 aegdmDefaultParams.shift
      h0_pos hf0_int hθ_meas (benchStochObj_integral_eq 0 θ₀)
  · intro T hT
    exact stochAegdm_convergence_rate benchMeanObj benchStochObj ξ hasp hη hμ0 hμ1 ha hT
      (fun t _ ω ↦ ha_stoch _ (ξ t ω)) (fun t _ ω ↦ hB_stoch _ (ξ t ω))
      (fun t _ ω ↦ benchStochObj_gradient_norm_le _ (ξ t ω)) benchMeanObj_ge

/-- **Stochastic non-vacuity witness for Theorem 4.7 (`stochAegdm_energy_lower_bound`) on
`EuclideanSpace ℝ (Fin 2)`**: on the genuinely noisy, non-convex stochastic objective
`(benchMeanObj, benchStochObj, benchProb)` (`σf = 1 / 2`, `σg = 1 / 2`, strictly positive gradient
and value variance at `θ₀ = !₂[π / 2, 0]`) with `c = 100`, `a = 101`, `Ginf = 2`, `fMin = 3 / 2`,
`η = 1 / 1000`, `μ = 1 / 100`, and `T = 1`, the Theorem 4.7 lower-bound threshold
`√(fMin + c) - η D₁ - μ D₂ - max σf σg D₃` is strictly positive and lower-bounds the minimum
expected energy `⨅ i : Fin 2, E[r_{1, i}]`. -/
theorem stochAegdm_energy_lower_bound_nontrivial_fin2 :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, 0]
    let ξ : ℕ → (ℕ → Bool) → Bool := fun s ω ↦ ω s
    let lb : ℝ :=
      Real.sqrt ((3 / 2 : ℝ) + 100) -
        (1 / 1000 : ℝ) * energyLowerConstD1 2 1 2 (3 / 2) 100 (1 / 100) (benchMeanObj θ₀ + 100) -
        (1 / 100 : ℝ) * energyLowerConstD2 2 (1 / 100) (benchMeanObj θ₀ + 100) -
        max (1 / 2 : ℝ) (1 / 2) *
          energyLowerConstD3 2 1 (1 / 1000) (1 / 100) 101 2 (benchMeanObj θ₀ + 100)
    ¬ ConvexOn ℝ univ benchMeanObj ∧
      0 < ∫ ω, ‖gradient (benchStochObj (ω 0)) θ₀ - gradient benchMeanObj θ₀‖ ^ 2 ∂benchProb ∧
      0 < ∫ ω, |benchStochObj (ω 0) θ₀ - benchMeanObj θ₀| ^ 2 ∂benchProb ∧
      0 < lb ∧
      lb ≤ ⨅ i : Fin 2, ∫ ω,
        (stochAegdmTraj benchStochObj (1 / 1000) (1 / 100) 100 θ₀ ξ 1 ω).energy i ∂benchProb := by
  intro θ₀ ξ lb
  have hasp := bench_isStochasticSmoothObj
  have hf0_eq : benchMeanObj θ₀ + 100 = 415 / 4 := by
    rw [benchMeanObj_def]
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
  have ha_c : ∀ x z, (101 : ℝ) ≤ benchStochObj z x + 100 := fun x z ↦ by
    linarith [benchStochObj_add_one_ge x z]
  have hsqrt_min_ge : (10 : ℝ) ≤ Real.sqrt ((3 / 2 : ℝ) + 100) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_f0_le : Real.sqrt (415 / 4 : ℝ) ≤ 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hLF_le : sqrtObjSmoothConst 1 2 (3 / 2) 100 ≤ 1 := by
    rw [sqrtObjSmoothConst_def]
    have h1 : (2 * Real.sqrt ((3 / 2 : ℝ) + 100))⁻¹ ≤ (20 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    have h2 : (1 : ℝ) + 2 ^ 2 / (2 * ((3 / 2 : ℝ) + 100)) ≤ 2 := by norm_num
    calc (2 * Real.sqrt ((3 / 2 : ℝ) + 100))⁻¹ * (1 + 2 ^ 2 / (2 * ((3 / 2 : ℝ) + 100)))
        ≤ (20 : ℝ)⁻¹ * 2 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hD1_le : (1 / 1000 : ℝ) *
      energyLowerConstD1 2 1 2 (3 / 2) 100 (1 / 100) (415 / 4) ≤ 1 := by
    rw [energyLowerConstD1_def, Nat.cast_two,
      show (1 - 1 / 100 : ℝ) ^ 2 = 9801 / 10000 by norm_num, div_eq_mul_inv]
    linarith [hLF_le]
  have hD2_le : (1 / 100 : ℝ) * energyLowerConstD2 2 (1 / 100) (415 / 4) ≤ 1 := by
    rw [energyLowerConstD2_def, Nat.cast_two]
    linarith [hsqrt_f0_le]
  have hD3_le : max (1 / 2 : ℝ) (1 / 2) *
      energyLowerConstD3 2 1 (1 / 1000) (1 / 100) 101 2 (415 / 4) ≤ 2 := by
    rw [max_self, energyLowerConstD3_def, Nat.cast_two, Nat.cast_one]
    have hsqrt_a : (10 : ℝ) ≤ Real.sqrt 101 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_a : 1 / (2 * Real.sqrt 101) ≤ (1 / 20 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hrad1 : Real.sqrt ((2 : ℝ) ^ 2 / (4 * (101 : ℝ) ^ 3) + 1 / 101) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hrad2 : Real.sqrt ((1 / 1000 : ℝ) * 2 * 1) ≤ (1 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hfrac : Real.sqrt (415 / 4 : ℝ) / (1 - 1 / 100) ≤ 12 := by
      rw [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num, div_eq_mul_inv]
      linarith [hsqrt_f0_le]
    have hprod1 : Real.sqrt ((2 : ℝ) ^ 2 / (4 * (101 : ℝ) ^ 3) + 1 / 101) *
        (Real.sqrt (415 / 4 : ℝ) / (1 - 1 / 100)) ≤ 1 * 12 :=
      mul_le_mul hrad1 hfrac (by positivity) zero_le_one
    have hprod2 : Real.sqrt ((2 : ℝ) ^ 2 / (4 * (101 : ℝ) ^ 3) + 1 / 101) *
        (Real.sqrt (415 / 4 : ℝ) / (1 - 1 / 100)) *
        Real.sqrt ((1 / 1000 : ℝ) * 2 * 1) ≤ 12 * (1 / 10) :=
      mul_le_mul (by linarith) hrad2 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hlb_pos : 0 < lb := by
    dsimp only [lb]
    rw [hf0_eq]
    linarith
  have hthm := stochAegdm_energy_lower_bound (by norm_num : 0 < 2) benchMeanObj benchStochObj ξ
    hasp (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by norm_num : (1 / 100 : ℝ) < 1) (by norm_num : (0 : ℝ) < 101) θ₀ 1
    (fun ω ↦ ha_c θ₀ (ξ 0 ω))
    (fun t _ ω ↦ ha_c _ (ξ t ω)) (fun t _ ω ↦ benchStochObj_gradient_norm_le _ (ξ t ω))
    benchMeanObj_ge (by norm_num : (0 : ℝ) < 3 / 2 + 100)
  refine ⟨benchMeanObj_not_convex, ?_, ?_, hlb_pos, (le_max_left lb 0).trans hthm⟩
  · rw [benchStochObj_grad_variance_at_init]; norm_num
  · rw [benchStochObj_value_variance_at_init]; norm_num

end StochasticWitness

end Papers.arxiv_2203_12191
