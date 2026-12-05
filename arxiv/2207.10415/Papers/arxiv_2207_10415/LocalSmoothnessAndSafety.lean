module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.Problem
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Adaptive Step Size, Hessian-Free Local Smoothness, and Trajectory Safety

This module formalizes Sections 3.1.2–3.3 and Appendix B–C (`P1`, `P2`) of `arXiv:2207.10415`
(`ExtendedLogBarriers.tex`): subset log-barriers, directional projections, directional local
smoothness constants, the adaptive step-size rule and segment feasibility bootstrap, Hessian-free
directional local smoothness of the log-barrier, and high-probability trajectory safety.

## Main declarations

- `Papers.«arxiv-2207.10415».logBarrierSubset`, `Papers.«arxiv-2207.10415».dirProj`,
  `Papers.«arxiv-2207.10415».localSmoothConst`: subset log-barrier objective, unit-direction
  projection, and local smoothness constant `M_2` with monotonicity in confidence bounds.
- `Papers.«arxiv-2207.10415».stepSafetyBound`, `Papers.«arxiv-2207.10415».adaptiveGamma`:
  quadratic constraint-growth step bound and guarded adaptive step size.
- `Papers.«arxiv-2207.10415».lemma_adaptive_gamma`: segment strict-feasibility bootstrap
  yielding `fⁱ(x - u g) ≤ fⁱ(x)/2` and `-fⁱ(x - u g) ≤ 2 (-fⁱ(x))` for `u ∈ [0, γ]`.
- `Papers.«arxiv-2207.10415».abs_inner_logBarrierSubset_grad_sub_le`,
  `Papers.«arxiv-2207.10415».logBarrierSubset_sub_le`,
  `Papers.«arxiv-2207.10415».logBarrier_sub_le`,
  `Papers.«arxiv-2207.10415».logBarrier_descent_le`: Hessian-free directional local smoothness
  and quadratic descent bounds for `logBarrierSubset` and `P.logBarrier`.
- `Papers.«arxiv-2207.10415».step_strictFeasible_of_conf`,
  `Papers.«arxiv-2207.10415».probReal_forall_strictFeasible_ge`,
  `Papers.«arxiv-2207.10415».probReal_forall_strictFeasible_ge_of_perConstraint`,
  `Papers.«arxiv-2207.10415».probReal_forall_strictFeasible_ge_of_exactGrad`: deterministic step
  preservation and high-probability trajectory safety bounds.

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{eq:M2}`, `\label{eq:M2_estimate}`, L228, L327, L337):
  `localSmoothConst`, `localSmoothConst_le_of_le`.
- `ExtendedLogBarriers.tex` (`\label{lemma:adaptive_gamma}`, `\label{eq:gamma_long}`, `\label{P1}`,
  L357–380, L1532–1587): `stepSafetyBound`, `adaptiveGamma`, `lemma_adaptive_gamma`.
- `ExtendedLogBarriers.tex` (`\label{lemm:M2}`, `\label{P2}`, L317–330, L1589–1633):
  `abs_inner_logBarrierSubset_grad_sub_le`, `logBarrierSubset_sub_le`, `logBarrier_sub_le`.
- `ExtendedLogBarriers.tex` (`\label{thm:safety}`, L416–427): `step_strictFeasible_of_conf`,
  `probReal_forall_strictFeasible_ge`, `probReal_forall_strictFeasible_ge_of_perConstraint`,
  `probReal_forall_strictFeasible_ge_of_exactGrad`.

## Formalization notes

- Lemma 2 (`lemm:M2`) and Appendix `P2` are proved without $C^2$ Hessian assumptions using
  only `HasLipSmoothOn` ($C^{1,1}$ gradient-Lipschitz smoothness) and 1D mean value calculus.
- `adaptiveGamma` explicitly returns `0` if any `alphaLow i ≤ 0` and `(M_2)⁻¹` when `g = 0`.
- `probReal_forall_strictFeasible_ge` accounts for both constraint-value and directional-gradient
  confidence failures (`2 m T δ` in general, vs `m T δ` when directional gradient bounds hold
  deterministically), and corrects the theorem-statement typo `1 - δ` to `1 - δHat`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Subset Log-Barrier, Directional Projection, and Local Smoothness Constants -/

section BasicDefs

variable {d m : ℕ}

/-- Subset `η`-logarithmic barrier `c₀ f⁰(x) + η ∑ i ∈ s, -log(-fⁱ(x))`. -/
noncomputable def logBarrierSubset (P : BarrierProgram d m) (η c₀ : ℝ) (s : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c₀ * P.obj x + η * ∑ i ∈ s, -Real.log (-P.con i x)

/-- Definitional unfolding of `logBarrierSubset`. -/
theorem logBarrierSubset_def (P : BarrierProgram d m) (η c₀ : ℝ) (s : Finset (Fin m)) :
    logBarrierSubset P η c₀ s = fun x ↦ c₀ * P.obj x + η * ∑ i ∈ s, -Real.log (-P.con i x) :=
  rfl

@[simp, grind =]
theorem logBarrierSubset_apply (P : BarrierProgram d m) (η c₀ : ℝ) (s : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    logBarrierSubset P η c₀ s x = c₀ * P.obj x + η * ∑ i ∈ s, -Real.log (-P.con i x) :=
  rfl

/-- For `c₀ = 1` and `s = Finset.univ`, `logBarrierSubset` coincides with `P.logBarrier`. -/
theorem logBarrierSubset_one_univ (P : BarrierProgram d m) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logBarrierSubset P η 1 Finset.univ x = P.logBarrier η x := by simp

/-- Gradient of `logBarrierSubset P η c₀ s` at `x` when `P.con i x < 0` on `s`. -/
theorem hasGradientAt_logBarrierSubset {P : BarrierProgram d m} {η c₀ : ℝ}
    {s : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i ∈ s, P.con i x < 0) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i ∈ s, DifferentiableAt ℝ (P.con i) x) :
    HasGradientAt (logBarrierSubset P η c₀ s)
      (c₀ • ∇ P.obj x + η • ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x) x := by
  have hterm : ∀ i ∈ s, HasFDerivAt (fun y ↦ -Real.log (-P.con i y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-P.con i x)⁻¹ • ∇ (P.con i) x)) x := fun i hi ↦ by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hcon i hi).hasGradientAt).neg
    have hcomp := (Real.hasDerivAt_log (neg_pos.mpr (hx i hi)).ne').comp_hasFDerivAt x hfd
    refine hcomp.neg.congr_fderiv ?_
    ext v; simp [smul_neg, neg_neg]
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ s, -Real.log (-P.con i y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x)) x := by
    simpa [map_sum] using HasFDerivAt.fun_sum fun i hi ↦ hterm i hi
  have hmul : HasFDerivAt (fun y ↦ η * ∑ i ∈ s, -Real.log (-P.con i y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (η • ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x)) x := by
    simpa [map_smul] using hsum.const_mul η
  have hobj_mul : HasFDerivAt (fun y ↦ c₀ * P.obj y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (c₀ • ∇ P.obj x)) x := by
    simpa [map_smul] using (hasGradientAt_iff_hasFDerivAt.mp hobj.hasGradientAt).const_mul c₀
  rw [hasGradientAt_iff_hasFDerivAt]
  have hadd := hobj_mul.fun_add hmul
  change HasFDerivAt (logBarrierSubset P η c₀ s) _ x at hadd
  rwa [← map_add] at hadd

/-- Gradient formula for `logBarrierSubset P η c₀ s`. -/
theorem gradient_logBarrierSubset_eq {P : BarrierProgram d m} {η c₀ : ℝ}
    {s : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i ∈ s, P.con i x < 0) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i ∈ s, DifferentiableAt ℝ (P.con i) x) :
    ∇ (logBarrierSubset P η c₀ s) x =
      c₀ • ∇ P.obj x + η • ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x :=
  (hasGradientAt_logBarrierSubset hx hobj hcon).gradient

/-- Differentiability of `logBarrierSubset P η c₀ s`. -/
theorem differentiableAt_logBarrierSubset {P : BarrierProgram d m} {η c₀ : ℝ}
    {s : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i ∈ s, P.con i x < 0) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i ∈ s, DifferentiableAt ℝ (P.con i) x) :
    DifferentiableAt ℝ (logBarrierSubset P η c₀ s) x :=
  (hasGradientAt_logBarrierSubset hx hobj hcon).differentiableAt

/-- Normalized directional projection `⟪v, g / ‖g‖⟫_ℝ`, totalized to `0` when `g = 0`. -/
noncomputable def dirProj (v g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if g = 0 then 0 else ⟪v, (‖g‖⁻¹ • g)⟫_ℝ

/-- Definitional unfolding of `dirProj`. -/
theorem dirProj_def (v : EuclideanSpace ℝ (Fin d)) :
    dirProj v = fun g ↦ if g = 0 then 0 else ⟪v, (‖g‖⁻¹ • g)⟫_ℝ := rfl

@[simp, grind =]
theorem dirProj_apply (v g : EuclideanSpace ℝ (Fin d)) :
    dirProj v g = if g = 0 then 0 else ⟪v, (‖g‖⁻¹ • g)⟫_ℝ := rfl

/-- `dirProj 0 g = 0`. -/
theorem dirProj_zero_left (g : EuclideanSpace ℝ (Fin d)) : dirProj 0 g = 0 := by simp

/-- `dirProj v 0 = 0`. -/
theorem dirProj_zero_right (v : EuclideanSpace ℝ (Fin d)) : dirProj v 0 = 0 := by simp

/-- Unfolding `dirProj v g` when `g ≠ 0`. -/
theorem dirProj_of_ne_zero {v g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    dirProj v g = ⟪v, (‖g‖⁻¹ • g)⟫_ℝ := by simp [hg]

/-- Unconditional identity `dirProj v g * ‖g‖ = ⟪v, g⟫_ℝ`. -/
theorem dirProj_mul_norm (v g : EuclideanSpace ℝ (Fin d)) : dirProj v g * ‖g‖ = ⟪v, g⟫_ℝ := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [dirProj_of_ne_zero hg, inner_smul_right, mul_right_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]

/-- Cauchy–Schwarz bound `|dirProj v g| ≤ ‖v‖`. -/
theorem abs_dirProj_le_norm (v g : EuclideanSpace ℝ (Fin d)) : |dirProj v g| ≤ ‖v‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [dirProj_of_ne_zero hg]
    calc |⟪v, ‖g‖⁻¹ • g⟫_ℝ| ≤ ‖v‖ * ‖‖g‖⁻¹ • g‖ := abs_real_inner_le_norm v _
      _ = ‖v‖ := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), mul_one]

/-- Directional local smoothness constant (`eq:M2` / `eq:M2_estimate`):
`M₀ + 10 η ∑ i, M i / alpha i + 8 η ∑ i, (theta i)^2 / (alpha i)^2`. -/
noncomputable def localSmoothConst (η M₀ : ℝ) (M alpha theta : Fin m → ℝ) : ℝ :=
  M₀ + 10 * η * ∑ i : Fin m, M i / alpha i + 8 * η * ∑ i : Fin m, (theta i) ^ 2 / (alpha i) ^ 2

/-- Definitional unfolding of `localSmoothConst`. -/
theorem localSmoothConst_def (η M₀ : ℝ) (M alpha : Fin m → ℝ) :
    localSmoothConst η M₀ M alpha = fun theta ↦
      M₀ + 10 * η * ∑ i : Fin m, M i / alpha i +
        8 * η * ∑ i : Fin m, (theta i) ^ 2 / (alpha i) ^ 2 := rfl

@[simp, grind =]
theorem localSmoothConst_apply (η M₀ : ℝ) (M alpha theta : Fin m → ℝ) :
    localSmoothConst η M₀ M alpha theta =
      M₀ + 10 * η * ∑ i : Fin m, M i / alpha i +
        8 * η * ∑ i : Fin m, (theta i) ^ 2 / (alpha i) ^ 2 := rfl

/-- Nonnegativity of `localSmoothConst` under nonnegative `M₀, η, M` and positive `alpha`. -/
theorem localSmoothConst_nonneg {η M₀ : ℝ} {M alpha theta : Fin m → ℝ}
    (hM₀ : 0 ≤ M₀) (hη : 0 ≤ η) (hM : ∀ i, 0 ≤ M i) (hα : ∀ i, 0 < alpha i) :
    0 ≤ localSmoothConst η M₀ M alpha theta := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ div_nonneg (hM i) (hα i).le
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    div_nonneg (sq_nonneg (theta i)) (sq_nonneg (alpha i))
  rw [localSmoothConst_apply]; positivity

/-- Positivity of `localSmoothConst` when `0 < M₀`, `0 ≤ η`, `∀ i, 0 ≤ M i`, `∀ i, 0 < alpha i`. -/
theorem localSmoothConst_pos {η M₀ : ℝ} {M alpha theta : Fin m → ℝ}
    (hM₀ : 0 < M₀) (hη : 0 ≤ η) (hM : ∀ i, 0 ≤ M i) (hα : ∀ i, 0 < alpha i) :
    0 < localSmoothConst η M₀ M alpha theta := by
  have := localSmoothConst_nonneg (theta := theta) le_rfl hη hM hα
  rw [localSmoothConst_apply] at this ⊢; linarith

/-- Monotonicity of `localSmoothConst`: smaller slack `alpha₁ ≤ alpha₂` and larger directional
magnitude `|theta₁| ≤ |theta₂|` produce a larger local smoothness constant. -/
theorem localSmoothConst_le_of_le {η M₀ : ℝ} {M alpha₁ alpha₂ theta₁ theta₂ : Fin m → ℝ}
    (hη : 0 ≤ η) (hM : ∀ i, 0 ≤ M i) (hα_pos : ∀ i, 0 < alpha₁ i)
    (hα : ∀ i, alpha₁ i ≤ alpha₂ i) (hθ : ∀ i, |theta₁ i| ≤ |theta₂ i|) :
    localSmoothConst η M₀ M alpha₂ theta₁ ≤ localSmoothConst η M₀ M alpha₁ theta₂ := by
  have hsum1 : ∑ i : Fin m, M i / alpha₂ i ≤ ∑ i : Fin m, M i / alpha₁ i :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (hM i) (hα_pos i) (hα i)
  have hsum2 : ∑ i : Fin m, (theta₁ i) ^ 2 / (alpha₂ i) ^ 2 ≤
      ∑ i : Fin m, (theta₂ i) ^ 2 / (alpha₁ i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ div_le_div₀ (sq_nonneg _)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2)
      (pow_pos (hα_pos i) 2) (pow_le_pow_left₀ (hα_pos i).le (hα i) 2)
  rw [localSmoothConst_apply, localSmoothConst_apply]
  linarith [mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ 10 * η),
    mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 8 * η)]

end BasicDefs

/-! ### 2. Adaptive Step-Size Rule and Segment Feasibility Bootstrap -/

section StepSizeAndSafety

/-- Per-constraint safe displacement bound `α / (2 |θ| + √(α M))` (`lemma:adaptive_gamma`). -/
noncomputable def stepSafetyBound (alpha theta M : ℝ) : ℝ :=
  alpha / (2 * |theta| + Real.sqrt (alpha * M))

/-- Definitional unfolding of `stepSafetyBound`. -/
theorem stepSafetyBound_def (alpha theta : ℝ) :
    stepSafetyBound alpha theta = fun M ↦ alpha / (2 * |theta| + Real.sqrt (alpha * M)) := rfl

@[simp, grind =]
theorem stepSafetyBound_apply (alpha theta M : ℝ) :
    stepSafetyBound alpha theta M = alpha / (2 * |theta| + Real.sqrt (alpha * M)) := rfl

/-- Nonnegativity of `stepSafetyBound` whenever `0 ≤ alpha`. -/
theorem stepSafetyBound_nonneg {alpha : ℝ} (hα : 0 ≤ alpha) (theta M : ℝ) :
    0 ≤ stepSafetyBound alpha theta M :=
  div_nonneg hα (add_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- Positivity of `stepSafetyBound` when `0 < alpha` and `0 < M`. -/
theorem stepSafetyBound_pos {alpha M : ℝ} (hα : 0 < alpha) (hM : 0 < M) (theta : ℝ) :
    0 < stepSafetyBound alpha theta M :=
  div_pos hα (by have := Real.sqrt_pos.mpr (mul_pos hα hM); positivity)

/-- Monotonicity of `stepSafetyBound` in `(alpha, |theta|)` for `0 < alpha₁ ≤ alpha₂`,
`|theta₂| ≤ |theta₁|`, and `0 < M`. -/
theorem stepSafetyBound_mono {alpha₁ alpha₂ theta₁ theta₂ M : ℝ}
    (hα₁ : 0 < alpha₁) (hα : alpha₁ ≤ alpha₂) (hθ : |theta₂| ≤ |theta₁|) (hM : 0 < M) :
    stepSafetyBound alpha₁ theta₁ M ≤ stepSafetyBound alpha₂ theta₂ M := by
  have hα₂ : 0 < alpha₂ := lt_of_lt_of_le hα₁ hα
  have hinv : ∀ {a b : ℝ}, 0 < a → stepSafetyBound a b M = (2 * |b| / a + Real.sqrt (M / a))⁻¹ :=
    fun {a b} ha ↦ by
      have hsqrt_div : Real.sqrt (a * M) / a = Real.sqrt (M / a) := by
        calc Real.sqrt (a * M) / a = Real.sqrt (a * M) / Real.sqrt (a ^ 2) := by
              rw [Real.sqrt_sq ha.le]
          _ = Real.sqrt (a * M / a ^ 2) := (Real.sqrt_div (mul_pos ha hM).le (a ^ 2)).symm
          _ = Real.sqrt (M / a) := by congr 1; field_simp [ha.ne']
      rw [stepSafetyBound_apply, ← inv_div, add_div, hsqrt_div]
  rw [hinv hα₁, hinv hα₂]
  have h1 : 0 < 2 * |theta₁| / alpha₁ + Real.sqrt (M / alpha₁) := by
    have := Real.sqrt_pos.mpr (div_pos hM hα₁); positivity
  have h2 : 0 < 2 * |theta₂| / alpha₂ + Real.sqrt (M / alpha₂) := by
    have := Real.sqrt_pos.mpr (div_pos hM hα₂); positivity
  refine (inv_le_inv₀ h1 h2).mpr (add_le_add ?_ (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left hM.le hα₁ hα)))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ zero_le_two) hα₂.le).trans
    (div_le_div_of_nonneg_left (by positivity) hα₁ hα)

private lemma stepSafetyBound_le_div_sqrt {alpha M : ℝ} (hα : 0 < alpha) (hM : 0 < M)
    (theta : ℝ) : stepSafetyBound alpha theta M ≤ alpha / Real.sqrt (alpha * M) :=
  div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (mul_pos hα hM))
    (le_add_of_nonneg_left (by positivity))

/-- Guarded adaptive step size `γ_t` (`eq:gamma_long`): returns `0` if any `alphaLow i ≤ 0`,
returns `(localSmoothConst ...)⁻¹` if `∀ i, 0 < alphaLow i` and `g = 0`, and otherwise returns
`min ((min_{i} stepSafetyBound (alphaLow i) (thetaHat i) (M i)) / ‖g‖) (m2⁻¹)`. -/
noncomputable def adaptiveGamma {d m : ℕ} [NeZero m] (η M₀ : ℝ)
    (M alphaLow thetaHat : Fin m → ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if ∀ i, 0 < alphaLow i then
    let m2 := localSmoothConst η M₀ M alphaLow thetaHat
    if g = 0 then m2⁻¹
    else min
      (Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ stepSafetyBound (alphaLow i) (thetaHat i) (M i)) / ‖g‖) (m2⁻¹)
  else 0

/-- Definitional unfolding of `adaptiveGamma`. -/
theorem adaptiveGamma_def {d m : ℕ} [NeZero m] (η M₀ : ℝ) (M alphaLow thetaHat : Fin m → ℝ) :
    adaptiveGamma (d := d) η M₀ M alphaLow thetaHat = fun g ↦ by
      classical
      exact if ∀ i, 0 < alphaLow i then
        let m2 := localSmoothConst η M₀ M alphaLow thetaHat
        if g = 0 then m2⁻¹
        else min
          (Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ stepSafetyBound (alphaLow i) (thetaHat i) (M i)) / ‖g‖) (m2⁻¹)
      else 0 := rfl

/-- `adaptiveGamma` evaluates to `0` when some `alphaLow i ≤ 0`. -/
theorem adaptiveGamma_eq_zero_of_not_pos {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hα : ¬ ∀ i, 0 < alphaLow i)
    (g : EuclideanSpace ℝ (Fin d)) : adaptiveGamma η M₀ M alphaLow thetaHat g = 0 := by
  classical
  simp [adaptiveGamma, hα]

/-- `adaptiveGamma` evaluates to `(localSmoothConst ...)⁻¹` at `g = 0` when `0 < alphaLow`. -/
theorem adaptiveGamma_eq_inv_of_zero {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hα : ∀ i, 0 < alphaLow i) :
    adaptiveGamma (d := d) η M₀ M alphaLow thetaHat 0 =
      (localSmoothConst η M₀ M alphaLow thetaHat)⁻¹ := by
  classical
  simp [adaptiveGamma, hα]

/-- `adaptiveGamma` equals the minimum of the constraint-safety ratio and `(M₂)⁻¹` when
`∀ i, 0 < alphaLow i` and `g ≠ 0`. -/
theorem adaptiveGamma_eq_min {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hα : ∀ i, 0 < alphaLow i)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    adaptiveGamma η M₀ M alphaLow thetaHat g =
      min (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ stepSafetyBound (alphaLow i) (thetaHat i) (M i)) / ‖g‖)
        (localSmoothConst η M₀ M alphaLow thetaHat)⁻¹ := by
  classical
  simp [adaptiveGamma, hα, hg]

/-- Nonnegativity of `adaptiveGamma` under nonnegative `η, M₀, M`. -/
theorem adaptiveGamma_nonneg {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hη : 0 ≤ η) (hM₀ : 0 ≤ M₀) (hM : ∀ i, 0 ≤ M i)
    (g : EuclideanSpace ℝ (Fin d)) : 0 ≤ adaptiveGamma η M₀ M alphaLow thetaHat g := by
  by_cases hα : ∀ i, 0 < alphaLow i
  · have hm2 := localSmoothConst_nonneg (theta := thetaHat) hM₀ hη hM hα
    by_cases hg : g = 0
    · rw [hg, adaptiveGamma_eq_inv_of_zero hα]; exact inv_nonneg.mpr hm2
    · rw [adaptiveGamma_eq_min hα hg]
      refine le_min (div_nonneg ?_ (norm_nonneg g)) (inv_nonneg.mpr hm2)
      rw [Finset.le_inf'_iff]; exact fun i _ ↦ stepSafetyBound_nonneg (hα i).le _ _
  · rw [adaptiveGamma_eq_zero_of_not_pos hα]

/-- Upper bound `adaptiveGamma ≤ (localSmoothConst ...)⁻¹` whenever `∀ i, 0 < alphaLow i`. -/
theorem adaptiveGamma_le_inv_localSmoothConst {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hα : ∀ i, 0 < alphaLow i)
    (g : EuclideanSpace ℝ (Fin d)) :
    adaptiveGamma η M₀ M alphaLow thetaHat g ≤
      (localSmoothConst η M₀ M alphaLow thetaHat)⁻¹ := by
  by_cases hg : g = 0
  · rw [hg, adaptiveGamma_eq_inv_of_zero hα]
  · rw [adaptiveGamma_eq_min hα hg]; exact min_le_right _ _

/-- Displacement bound `adaptiveGamma * ‖g‖ ≤ stepSafetyBound (alphaLow i) (thetaHat i) (M i)`
whenever `∀ i, 0 < alphaLow i`. -/
theorem adaptiveGamma_mul_norm_le_stepSafetyBound {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hα : ∀ i, 0 < alphaLow i)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    adaptiveGamma η M₀ M alphaLow thetaHat g * ‖g‖ ≤
      stepSafetyBound (alphaLow i) (thetaHat i) (M i) := by
  by_cases hg : g = 0
  · rw [hg, norm_zero, mul_zero]; exact stepSafetyBound_nonneg (hα i).le _ _
  · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hle_div : adaptiveGamma η M₀ M alphaLow thetaHat g ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ stepSafetyBound (alphaLow j) (thetaHat j) (M j)) / ‖g‖ := by
      rw [adaptiveGamma_eq_min hα hg]; exact min_le_left _ _
    exact ((mul_le_mul_of_nonneg_right hle_div hnorm_pos.le).trans_eq
      (div_mul_cancel₀ _ hnorm_pos.ne')).trans (Finset.inf'_le _ (Finset.mem_univ i))

private lemma quad_step_le_half {α θ M r : ℝ} (hα : 0 < α) (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr : r ≤ stepSafetyBound α θ M) : |θ| * r + (M / 2) * r ^ 2 ≤ α / 2 := by
  set D : ℝ := 2 * |θ| + Real.sqrt (α * M)
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hα hM)
  have hD_pos : 0 < D := by positivity
  have hr_sq : r ^ 2 ≤ (α / D) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hD_sq : D ^ 2 = 4 * |θ| ^ 2 + 4 * |θ| * Real.sqrt (α * M) + α * M := by
    dsimp [D]; ring_nf; rw [Real.sq_sqrt (mul_pos hα hM).le]
  have hnum_le : 2 * |θ| * D + α * M ≤ D ^ 2 := by
    have : 2 * |θ| * D = 4 * |θ| ^ 2 + 2 * |θ| * Real.sqrt (α * M) := by dsimp [D]; ring
    nlinarith [abs_nonneg θ]
  have hfrac : 2 * |θ| * (α / D) + M * (α / D) ^ 2 ≤ α := by
    rw [show 2 * |θ| * (α / D) + M * (α / D) ^ 2 = α * (2 * |θ| * D + α * M) / D ^ 2 by
      field_simp [hD_pos.ne'], div_le_iff₀ (sq_pos_of_pos hD_pos)]
    nlinarith
  have h2 : 2 * |θ| * r + M * r ^ 2 ≤ 2 * |θ| * (α / D) + M * (α / D) ^ 2 := by
    have hrD : r ≤ α / D := hr
    nlinarith [abs_nonneg θ]
  linarith

private lemma con_bounds_of_segment {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)} {u : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hu : 0 ≤ u) (hseg : ∀ s ∈ Set.Icc 0 u, x - s • g ∈ P.feasibleSet)
    (hstep : ∀ i, u * ‖g‖ ≤ stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    (∀ i, P.con i (x - u • g) ≤ P.con i x / 2) ∧
      (∀ i, -P.con i (x - u • g) ≤ 2 * (-P.con i x)) := by
  have hseg' : ∀ s ∈ Set.Icc 0 u, x + s • (-g) ∈ P.feasibleSet := fun s hs ↦ by
    simpa only [smul_neg, ← sub_eq_add_neg] using hseg s hs
  have hterm : ∀ i : Fin m,
      P.con i (x - u • g) ≤ P.con i x / 2 ∧ -P.con i (x - u • g) ≤ 2 * (-P.con i x) := fun i ↦ by
    have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hu hseg'
      (fun z hz ↦ hls.2.2.2.2.2.1 i z hz) (fun y hy z hz ↦ hls.2.2.2.2.2.2.2.2.2 i y hy z hz)
    simp only [smul_neg, ← sub_eq_add_neg, inner_neg_right, norm_neg] at hrem
    have hquad : |dirProj (∇ (P.con i) x) g| * (u * ‖g‖) + (M i / 2) * u ^ 2 * ‖g‖ ^ 2 ≤
        (-P.con i x) / 2 := by
      simpa only [mul_pow, mul_assoc] using quad_step_le_half (neg_pos.mpr (hx i))
        (hls.2.2.2.1 i) (mul_nonneg hu (norm_nonneg g)) (hstep i)
    have hinner_abs : |u * ⟪∇ (P.con i) x, g⟫_ℝ| =
        |dirProj (∇ (P.con i) x) g| * (u * ‖g‖) := by
      rw [show u * ⟪∇ (P.con i) x, g⟫_ℝ = dirProj (∇ (P.con i) x) g * (u * ‖g‖) by
        rw [← dirProj_mul_norm]; ring, abs_mul, abs_of_nonneg (mul_nonneg hu (norm_nonneg g))]
    constructor <;> linarith [(abs_le.mp hrem).1, (abs_le.mp hrem).2,
      (abs_le.mp hinner_abs.le).1, (abs_le.mp hinner_abs.le).2]
  exact ⟨fun i ↦ (hterm i).1, fun i ↦ (hterm i).2⟩

/-- **Lemma 3 (`lemma:adaptive_gamma`) and segment feasibility bootstrap**:
If `x ∈ P.strictFeasibleSet`, all constraints are continuous, `P.HasLipSmoothOn` holds on
`P.feasibleSet`, `0 ≤ γ`, and `γ * ‖g‖ ≤ stepSafetyBound (-P.con i x) θᵢ (M i)` for every `i`,
then for every `u ∈ [0, γ]`, the point `x - u • g` remains strictly feasible with
`P.con i (x - u • g) ≤ P.con i x / 2` and `-P.con i (x - u • g) ≤ 2 * (-P.con i x)`. -/
theorem lemma_adaptive_gamma {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hγ : 0 ≤ γ)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    ∀ u ∈ Set.Icc 0 γ,
      (x - u • g ∈ P.strictFeasibleSet) ∧
      (∀ i, P.con i (x - u • g) ≤ P.con i x / 2) ∧
      (∀ i, -P.con i (x - u • g) ≤ 2 * (-P.con i x)) := by
  let S : Set ℝ := {u ∈ Set.Icc 0 γ | ∀ s ∈ Set.Icc 0 u, x - s • g ∈ P.feasibleSet}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hγ⟩, fun s hs ↦ by
    simpa [le_antisymm hs.2 hs.1] using P.strictFeasibleSet_subset_feasibleSet hx⟩
  have hbdd : BddAbove S := ⟨γ, fun _ hu ↦ hu.1.2⟩
  set u₀ : ℝ := sSup S
  have hu₀_b : u₀ ∈ Set.Icc 0 γ := ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hu ↦ hu.1.2⟩
  have hprefix_lt : ∀ s ∈ Set.Ico 0 u₀, x - s • g ∈ P.feasibleSet := fun s hs ↦ by
    obtain ⟨u, huS, hsu⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hs.2
    exact huS.2 s ⟨hs.1, hsu.le⟩
  have hline_cont : Continuous (fun t : ℝ ↦ x - t • g) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hprefix : ∀ s ∈ Set.Icc 0 u₀, x - s • g ∈ P.feasibleSet := fun s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact hprefix_lt s ⟨hs.1, hlt⟩
    · rcases eq_or_lt_of_le hu₀_b.1 with h0 | hu₀_pos
      · simpa [← h0] using P.strictFeasibleSet_subset_feasibleSet hx
      · have hclos : u₀ ∈ closure (Set.Ico 0 u₀) := by
          rw [closure_Ico hu₀_pos.ne]; exact right_mem_Icc.mpr hu₀_b.1
        exact ((P.isClosed_feasibleSet hcon_cont).closure_subset_iff.mpr
          (Set.image_subset_iff.mpr hprefix_lt))
          (image_closure_subset_closure_image hline_cont (Set.mem_image_of_mem _ hclos))
  have hstep_le : ∀ {u : ℝ}, u ∈ Set.Icc 0 γ →
      ∀ i, u * ‖g‖ ≤ stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i) :=
    fun {_} hu i ↦ (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg g)).trans (hstep i)
  have hu₀_strict : x - u₀ • g ∈ P.strictFeasibleSet := by
    have hbd := (con_bounds_of_segment hx hls hu₀_b.1 hprefix (hstep_le hu₀_b)).1
    exact fun i ↦ by linarith [hbd i, hx i]
  have hu₀_eq : u₀ = γ := by
    by_contra hne
    have hlt : u₀ < γ := lt_of_le_of_ne hu₀_b.2 hne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      ((P.isOpen_strictFeasibleSet hcon_cont).preimage hline_cont) u₀ hu₀_strict
    set u₁ : ℝ := min γ (u₀ + δ / 2)
    have hu₀_lt : u₀ < u₁ := lt_min hlt (by linarith)
    have hu₁S : u₁ ∈ S := by
      refine ⟨⟨hu₀_b.1.trans hu₀_lt.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s u₀ with hle | hgt
      · exact hprefix s ⟨hs.1, hle⟩
      · exact P.strictFeasibleSet_subset_feasibleSet (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          linarith [hs.2, min_le_right γ (u₀ + δ / 2)]))
    exact ((lt_csSup_iff hbdd ⟨0, h0S⟩).mpr ⟨u₁, hu₁S, hu₀_lt⟩).false
  have hfull : ∀ s ∈ Set.Icc 0 γ, x - s • g ∈ P.feasibleSet := by
    simpa [hu₀_eq] using hprefix
  intro u hu
  have hbd := con_bounds_of_segment hx hls hu.1
    (fun s hs ↦ hfull s ⟨hs.1, hs.2.trans hu.2⟩) (hstep_le hu)
  exact ⟨fun i ↦ by linarith [hbd.1 i, hx i], hbd.1, hbd.2⟩

end StepSizeAndSafety

/-! ### 3. Hessian-Free Directional Local Smoothness (`lemm:M2`) -/

section LocalSmoothness

private lemma hasDerivAt_neg_con_line {d m : ℕ} {P : BarrierProgram d m}
    {x g : EuclideanSpace ℝ (Fin d)} {i : Fin m} {t : ℝ}
    (hcon : DifferentiableAt ℝ (P.con i) (x - t • g)) :
    HasDerivAt (fun s : ℝ ↦ -P.con i (x - s • g)) ⟪∇ (P.con i) (x - t • g), g⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x - s • g) (-g) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).smul_const g)
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hcon.hasGradientAt).comp_hasDerivAt t hline
  change HasDerivAt (fun s : ℝ ↦ P.con i (x - s • g))
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (P.con i) (x - t • g)) (-g))
    t at hcomp
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at hcomp
  simpa only [neg_neg] using hcomp.fun_neg

private lemma abs_inner_con_grad_line_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)} {γ t : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (ht : t ∈ Set.Icc 0 γ) (hxt : x - t • g ∈ P.feasibleSet) (i : Fin m)
    (hstep : γ * ‖g‖ ≤ stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    |⟪∇ (P.con i) (x - t • g), g⟫_ℝ| ≤
      (|dirProj (∇ (P.con i) x) g| + Real.sqrt ((-P.con i x) * M i)) * ‖g‖ := by
  set α := -P.con i x
  set θ := dirProj (∇ (P.con i) x) g
  have hα_pos : 0 < α := neg_pos.mpr (hx i)
  have hMi_pos : 0 < M i := hls.2.2.2.1 i
  have hnorm : ‖(x - t • g) - x‖ = t * ‖g‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
  have hdiff : ‖∇ (P.con i) (x - t • g) - ∇ (P.con i) x‖ ≤ M i * (t * ‖g‖) := by
    rw [← hnorm]
    exact hls.2.2.2.2.2.2.2.2.2 i (x - t • g) hxt x (P.strictFeasibleSet_subset_feasibleSet hx)
  have hM_gamma : M i * (t * ‖g‖) ≤ Real.sqrt (α * M i) := by
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos hα_pos hMi_pos)
    have h1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg g))
      hMi_pos.le).trans (mul_le_mul_of_nonneg_left
      ((stepSafetyBound_le_div_sqrt hα_pos hMi_pos θ).trans' hstep) hMi_pos.le)
    exact h1.trans_eq (by rw [← mul_div_assoc, div_eq_iff hsqrt_pos.ne',
      Real.mul_self_sqrt (mul_pos hα_pos hMi_pos).le, mul_comm])
  have hsplit : ⟪∇ (P.con i) (x - t • g), g⟫_ℝ =
      ⟪∇ (P.con i) x, g⟫_ℝ + ⟪∇ (P.con i) (x - t • g) - ∇ (P.con i) x, g⟫_ℝ := by
    rw [inner_sub_left, add_sub_cancel]
  have h1 : |⟪∇ (P.con i) x, g⟫_ℝ| = |θ| * ‖g‖ := by rw [← dirProj_mul_norm, abs_mul, abs_norm]
  calc |⟪∇ (P.con i) (x - t • g), g⟫_ℝ|
      ≤ |⟪∇ (P.con i) x, g⟫_ℝ| + |⟪∇ (P.con i) (x - t • g) - ∇ (P.con i) x, g⟫_ℝ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ |θ| * ‖g‖ + ‖∇ (P.con i) (x - t • g) - ∇ (P.con i) x‖ * ‖g‖ :=
        add_le_add h1.le (abs_real_inner_le_norm _ _)
    _ ≤ |θ| * ‖g‖ + Real.sqrt (α * M i) * ‖g‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hdiff.trans hM_gamma) (norm_nonneg g))
    _ = (|θ| + Real.sqrt (α * M i)) * ‖g‖ := by ring

private lemma abs_inner_barrierTerm_sub_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)} {γ u₁ u₂ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hu₁ : u₁ ∈ Set.Icc 0 γ) (hu₂ : u₂ ∈ Set.Icc 0 γ) (hlt : u₁ < u₂) (hg : g ≠ 0)
    (hseg : ∀ t ∈ Set.Icc 0 γ, x - t • g ∈ P.feasibleSet)
    (hhalf : ∀ t ∈ Set.Icc 0 γ, ∀ i, (-P.con i x) / 2 ≤ -P.con i (x - t • g))
    (i : Fin m)
    (hstep : γ * ‖g‖ ≤ stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    |⟪(-P.con i (x - u₁ • g))⁻¹ • ∇ (P.con i) (x - u₁ • g) -
        (-P.con i (x - u₂ • g))⁻¹ • ∇ (P.con i) (x - u₂ • g), g⟫_ℝ| ≤
      (10 * M i / (-P.con i x) +
          8 * (dirProj (∇ (P.con i) x) g) ^ 2 / (-P.con i x) ^ 2) *
        ‖(x - u₁ • g) - (x - u₂ • g)‖ * ‖g‖ := by
  set y₁ := x - u₁ • g; set y₂ := x - u₂ • g
  set a₁ := -P.con i y₁; set a₂ := -P.con i y₂
  set α := -P.con i x; set θ := dirProj (∇ (P.con i) x) g
  have hα_pos : 0 < α := neg_pos.mpr (hx i)
  have hMi_pos : 0 < M i := hls.2.2.2.1 i
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (half_pos hα_pos) (hhalf u₁ hu₁ i)
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le (half_pos hα_pos) (hhalf u₂ hu₂ i)
  have hnorm_diff : ‖y₁ - y₂‖ = (u₂ - u₁) * ‖g‖ := by
    rw [show y₁ - y₂ = (u₂ - u₁) • g by dsimp [y₁, y₂]; rw [sub_smul]; abel,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt.le)]
  have hsplit : a₁⁻¹ • ∇ (P.con i) y₁ - a₂⁻¹ • ∇ (P.con i) y₂ =
      a₁⁻¹ • (∇ (P.con i) y₁ - ∇ (P.con i) y₂) + (a₁⁻¹ - a₂⁻¹) • ∇ (P.con i) y₂ := by
    rw [smul_sub, sub_smul]; abel
  have hpart1 : |⟪a₁⁻¹ • (∇ (P.con i) y₁ - ∇ (P.con i) y₂), g⟫_ℝ| ≤
      (2 * M i / α) * ‖y₁ - y₂‖ * ‖g‖ := by
    rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (inv_pos.mpr ha₁_pos)]
    have ha₁_inv : a₁⁻¹ ≤ 2 / α := by
      rw [inv_eq_one_div, div_le_div_iff₀ ha₁_pos hα_pos]; linarith [hhalf u₁ hu₁ i]
    calc a₁⁻¹ * |⟪∇ (P.con i) y₁ - ∇ (P.con i) y₂, g⟫_ℝ|
        ≤ a₁⁻¹ * (‖∇ (P.con i) y₁ - ∇ (P.con i) y₂‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.mpr ha₁_pos).le
      _ ≤ (2 / α) * (M i * ‖y₁ - y₂‖ * ‖g‖) := mul_le_mul ha₁_inv
          (mul_le_mul_of_nonneg_right (hls.2.2.2.2.2.2.2.2.2 i y₁ (hseg u₁ hu₁) y₂ (hseg u₂ hu₂))
            (norm_nonneg g)) (by positivity) (by positivity)
      _ = (2 * M i / α) * ‖y₁ - y₂‖ * ‖g‖ := by ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ -P.con i (x - s • g))
    (fun t ↦ ⟪∇ (P.con i) (x - t • g), g⟫_ℝ) hlt
    (fun t ht ↦ (hasDerivAt_neg_con_line
      (hls.2.2.2.2.2.1 i _ (hseg t ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩))).continuousAt
      |>.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_neg_con_line
      (hls.2.2.2.2.2.1 i _ (hseg t ⟨hu₁.1.trans ht.1.le, ht.2.le.trans hu₂.2⟩)))
  have hc_Icc : c ∈ Set.Icc 0 γ := ⟨hu₁.1.trans hc_mem.1.le, hc_mem.2.le.trans hu₂.2⟩
  have hdiff_a : |a₂ - a₁| = (u₂ - u₁) * |⟪∇ (P.con i) (x - c • g), g⟫_ℝ| := by
    rw [show a₂ - a₁ = (u₂ - u₁) * ⟪∇ (P.con i) (x - c • g), g⟫_ℝ by
      dsimp [a₂, a₁]; rw [hc_eq, mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'],
      abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  have hprod_grad : |⟪∇ (P.con i) (x - c • g), g⟫_ℝ| * |⟪∇ (P.con i) y₂, g⟫_ℝ| ≤
      (2 * θ ^ 2 + 2 * (α * M i)) * ‖g‖ ^ 2 := by
    have hmul := mul_le_mul (abs_inner_con_grad_line_le hx hls hc_Icc (hseg c hc_Icc) i hstep)
      (abs_inner_con_grad_line_le hx hls hu₂ (hseg u₂ hu₂) i hstep) (abs_nonneg _) (by positivity)
    have hsq : (|θ| + Real.sqrt (α * M i)) ^ 2 ≤ 2 * θ ^ 2 + 2 * (α * M i) := by
      have := two_mul_le_add_sq |θ| (Real.sqrt (α * M i))
      have hsqrt_sq := Real.sq_sqrt (mul_pos hα_pos hMi_pos).le
      nlinarith [sq_abs θ]
    calc _ ≤ (|θ| + Real.sqrt (α * M i)) ^ 2 * ‖g‖ ^ 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hden_prod : 1 / (a₁ * a₂) ≤ 4 / α ^ 2 := by
    have ha_sq : α ^ 2 / 4 ≤ a₁ * a₂ := by nlinarith [hhalf u₁ hu₁ i, hhalf u₂ hu₂ i]
    rw [div_le_div_iff₀ (mul_pos ha₁_pos ha₂_pos) (sq_pos_of_pos hα_pos)]; linarith
  have hpart2 : |⟪(a₁⁻¹ - a₂⁻¹) • ∇ (P.con i) y₂, g⟫_ℝ| ≤
      (8 * M i / α + 8 * θ ^ 2 / α ^ 2) * ‖y₁ - y₂‖ * ‖g‖ := by
    rw [inner_smul_left, conj_trivial, abs_mul, inv_sub_inv ha₁_pos.ne' ha₂_pos.ne', abs_div,
      abs_of_pos (mul_pos ha₁_pos ha₂_pos), hdiff_a, div_mul_eq_mul_div, mul_assoc (u₂ - u₁)]
    have h1 : (u₂ - u₁) * (|⟪∇ (P.con i) (x - c • g), g⟫_ℝ| * |⟪∇ (P.con i) y₂, g⟫_ℝ|) /
          (a₁ * a₂) ≤
        (u₂ - u₁) * ((2 * θ ^ 2 + 2 * (α * M i)) * ‖g‖ ^ 2) * (1 / (a₁ * a₂)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_grad (sub_nonneg.mpr hlt.le))
        (mul_pos ha₁_pos ha₂_pos).le
    have h2 := mul_le_mul_of_nonneg_left hden_prod
      (by positivity : 0 ≤ (u₂ - u₁) * ((2 * θ ^ 2 + 2 * (α * M i)) * ‖g‖ ^ 2))
    refine (h1.trans h2).trans_eq ?_
    rw [hnorm_diff]; field_simp [hα_pos.ne', (norm_pos_iff.mpr hg).ne']; ring
  calc |⟪a₁⁻¹ • ∇ (P.con i) y₁ - a₂⁻¹ • ∇ (P.con i) y₂, g⟫_ℝ|
      = |⟪a₁⁻¹ • (∇ (P.con i) y₁ - ∇ (P.con i) y₂), g⟫_ℝ +
          ⟪(a₁⁻¹ - a₂⁻¹) • ∇ (P.con i) y₂, g⟫_ℝ| := by rw [hsplit, inner_add_left]
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 * M i / α) * ‖y₁ - y₂‖ * ‖g‖ +
          (8 * M i / α + 8 * θ ^ 2 / α ^ 2) * ‖y₁ - y₂‖ * ‖g‖ := add_le_add hpart1 hpart2
    _ = (10 * M i / α + 8 * θ ^ 2 / α ^ 2) * ‖y₁ - y₂‖ * ‖g‖ := by ring

private lemma abs_inner_logBarrierSubset_grad_sub_le_of_lt {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ : ℝ} {L M : Fin m → ℝ} {η c₀ : ℝ} {s : Finset (Fin m)}
    {x g : EuclideanSpace ℝ (Fin d)} {γ u₁ u₂ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hη : 0 ≤ η) (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i))
    (hu₁ : u₁ ∈ Set.Icc 0 γ) (hu₂ : u₂ ∈ Set.Icc 0 γ) (hlt : u₁ < u₂) (hg : g ≠ 0)
    (hseg : ∀ t ∈ Set.Icc 0 γ, x - t • g ∈ P.feasibleSet)
    (hstrict : ∀ t ∈ Set.Icc 0 γ, x - t • g ∈ P.strictFeasibleSet)
    (hhalf : ∀ t ∈ Set.Icc 0 γ, ∀ i, (-P.con i x) / 2 ≤ -P.con i (x - t • g)) :
    |⟪∇ (logBarrierSubset P η c₀ s) (x - u₁ • g) -
        ∇ (logBarrierSubset P η c₀ s) (x - u₂ • g), g⟫_ℝ| ≤
      localSmoothConst η M₀ M (fun i ↦ -P.con i x)
        (fun i ↦ dirProj (∇ (P.con i) x) g) *
        ‖(x - u₁ • g) - (x - u₂ • g)‖ * ‖g‖ := by
  rw [gradient_logBarrierSubset_eq (fun i _ ↦ hstrict u₁ hu₁ i) (hls.2.2.2.2.1 _ (hseg u₁ hu₁))
      (fun i _ ↦ hls.2.2.2.2.2.1 i _ (hseg u₁ hu₁)),
    gradient_logBarrierSubset_eq (fun i _ ↦ hstrict u₂ hu₂ i) (hls.2.2.2.2.1 _ (hseg u₂ hu₂))
      (fun i _ ↦ hls.2.2.2.2.2.1 i _ (hseg u₂ hu₂)),
    show (c₀ • ∇ P.obj (x - u₁ • g) +
        η • ∑ i ∈ s, (-P.con i (x - u₁ • g))⁻¹ • ∇ (P.con i) (x - u₁ • g)) -
      (c₀ • ∇ P.obj (x - u₂ • g) +
        η • ∑ i ∈ s, (-P.con i (x - u₂ • g))⁻¹ • ∇ (P.con i) (x - u₂ • g)) =
      c₀ • (∇ P.obj (x - u₁ • g) - ∇ P.obj (x - u₂ • g)) +
      η • ∑ i ∈ s, ((-P.con i (x - u₁ • g))⁻¹ • ∇ (P.con i) (x - u₁ • g) -
        (-P.con i (x - u₂ • g))⁻¹ • ∇ (P.con i) (x - u₂ • g)) by
      simp only [smul_sub, Finset.sum_sub_distrib]; abel,
    inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, sum_inner]
  have hobj_bd : |c₀ * ⟪∇ P.obj (x - u₁ • g) - ∇ P.obj (x - u₂ • g), g⟫_ℝ| ≤
      M₀ * ‖(x - u₁ • g) - (x - u₂ • g)‖ * ‖g‖ := by
    rw [abs_mul, abs_of_nonneg hc₀0]
    refine (mul_le_mul hc₀1 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right
      (hls.2.2.2.2.2.2.2.2.1 _ (hseg u₁ hu₁) _ (hseg u₂ hu₂)) (norm_nonneg g)
  have hsum_bd : |η * ∑ i ∈ s, ⟪(-P.con i (x - u₁ • g))⁻¹ • ∇ (P.con i) (x - u₁ • g) -
        (-P.con i (x - u₂ • g))⁻¹ • ∇ (P.con i) (x - u₂ • g), g⟫_ℝ| ≤
      (10 * η * ∑ i : Fin m, M i / (-P.con i x) +
          8 * η * ∑ i : Fin m, (dirProj (∇ (P.con i) x) g) ^ 2 / (-P.con i x) ^ 2) *
        ‖(x - u₁ • g) - (x - u₂ • g)‖ * ‖g‖ := by
    rw [abs_mul, abs_of_nonneg hη]
    have htri := (Finset.abs_sum_le_sum_abs _ s).trans (Finset.sum_le_sum fun i (_ : i ∈ s) ↦
      abs_inner_barrierTerm_sub_le hx hls hu₁ hu₂ hlt hg hseg hhalf i (hstep i))
    have huniv : ∑ i ∈ s, (10 * M i / (-P.con i x) +
          8 * (dirProj (∇ (P.con i) x) g) ^ 2 / (-P.con i x) ^ 2) ≤
        ∑ i : Fin m, (10 * M i / (-P.con i x) +
          8 * (dirProj (∇ (P.con i) x) g) ^ 2 / (-P.con i x) ^ 2) :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
        have := neg_pos.mpr (hx i); have := (hls.2.2.2.1 i).le; positivity
    rw [← Finset.sum_mul, ← Finset.sum_mul] at htri
    refine (mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right huniv (norm_nonneg _)) (norm_nonneg g))) hη).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_div_assoc]; ring
  calc _ ≤ |c₀ * ⟪∇ P.obj (x - u₁ • g) - ∇ P.obj (x - u₂ • g), g⟫_ℝ| +
        |η * ∑ i ∈ s, ⟪(-P.con i (x - u₁ • g))⁻¹ • ∇ (P.con i) (x - u₁ • g) -
          (-P.con i (x - u₂ • g))⁻¹ • ∇ (P.con i) (x - u₂ • g), g⟫_ℝ| := abs_add_le _ _
    _ ≤ _ := add_le_add hobj_bd hsum_bd
    _ = _ := by rw [localSmoothConst_apply]; ring

/-- **Repaired Lemma 2 (`lemm:M2`, Hessian-free directional local smoothness)**:
Along the segment `x - [0, γ] • g` satisfying the adaptive step-size bound, the directional
variation of `∇ (logBarrierSubset P η c₀ s)` along `g` is bounded by `localSmoothConst`. -/
theorem abs_inner_logBarrierSubset_grad_sub_le {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ : ℝ} {L M : Fin m → ℝ} {η c₀ : ℝ} {s : Finset (Fin m)}
    {x g : EuclideanSpace ℝ (Fin d)} {γ u₁ u₂ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hη : 0 ≤ η) (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (hγ : 0 ≤ γ)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i))
    (hu₁ : u₁ ∈ Set.Icc 0 γ) (hu₂ : u₂ ∈ Set.Icc 0 γ) :
    |⟪∇ (logBarrierSubset P η c₀ s) (x - u₁ • g) -
        ∇ (logBarrierSubset P η c₀ s) (x - u₂ • g), g⟫_ℝ| ≤
      localSmoothConst η M₀ M (fun i ↦ -P.con i x)
        (fun i ↦ dirProj (∇ (P.con i) x) g) *
        ‖(x - u₁ • g) - (x - u₂ • g)‖ * ‖g‖ := by
  have hboot := lemma_adaptive_gamma hx hcon_cont hls hγ hstep
  have hseg : ∀ t ∈ Set.Icc 0 γ, x - t • g ∈ P.feasibleSet :=
    fun t ht ↦ P.strictFeasibleSet_subset_feasibleSet (hboot t ht).1
  have hstrict : ∀ t ∈ Set.Icc 0 γ, x - t • g ∈ P.strictFeasibleSet :=
    fun t ht ↦ (hboot t ht).1
  have hhalf : ∀ t ∈ Set.Icc 0 γ, ∀ i, (-P.con i x) / 2 ≤ -P.con i (x - t • g) :=
    fun t ht i ↦ by linarith [(hboot t ht).2.1 i]
  by_cases hg : g = 0
  · simp [hg]
  · rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact abs_inner_logBarrierSubset_grad_sub_le_of_lt hx hls hη hc₀0 hc₀1 hstep hu₁ hu₂ hlt
        hg hseg hstrict hhalf
    · simp only [sub_self, inner_zero_left, abs_zero, norm_zero, mul_zero, zero_mul, le_refl]
    · rw [show ⟪∇ (logBarrierSubset P η c₀ s) (x - u₁ • g) -
            ∇ (logBarrierSubset P η c₀ s) (x - u₂ • g), g⟫_ℝ =
          -⟪∇ (logBarrierSubset P η c₀ s) (x - u₂ • g) -
            ∇ (logBarrierSubset P η c₀ s) (x - u₁ • g), g⟫_ℝ by
        rw [← inner_neg_left, neg_sub], abs_neg, norm_sub_rev]
      exact abs_inner_logBarrierSubset_grad_sub_le_of_lt hx hls hη hc₀0 hc₀1 hstep hu₂ hu₁ hgt
        hg hseg hstrict hhalf

/-- **Directional quadratic Taylor bound for `logBarrierSubset`**:
`|B(x - γ g) - B(x) + γ ⟪∇ B x, g⟫| ≤ (M₂ / 2) γ² ‖g‖²`. -/
theorem logBarrierSubset_sub_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {η c₀ : ℝ} {s : Finset (Fin m)}
    {x g : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hη : 0 ≤ η) (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (hγ : 0 ≤ γ)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    |logBarrierSubset P η c₀ s (x - γ • g) - logBarrierSubset P η c₀ s x +
        γ * ⟪∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ| ≤
      (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
        (fun i ↦ dirProj (∇ (P.con i) x) g) / 2) * γ ^ 2 * ‖g‖ ^ 2 := by
  have hboot := lemma_adaptive_gamma hx hcon_cont hls hγ hstep
  set M₂ := localSmoothConst η M₀ M (fun i ↦ -P.con i x) (fun i ↦ dirProj (∇ (P.con i) x) g)
  let φ : ℝ → ℝ := fun t ↦ logBarrierSubset P η c₀ s (x - t • g) -
    logBarrierSubset P η c₀ s x + t * ⟪∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ
  let B : ℝ → ℝ := fun t ↦ (M₂ / 2) * t ^ 2 * ‖g‖ ^ 2
  have hφ_deriv : ∀ t ∈ Set.Icc 0 γ,
      HasDerivAt φ (-⟪∇ (logBarrierSubset P η c₀ s) (x - t • g) -
        ∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ) t := fun t ht ↦ by
    have hstrict := (hboot t ht).1
    have hfeas := P.strictFeasibleSet_subset_feasibleSet hstrict
    have hdiff_B := differentiableAt_logBarrierSubset (η := η) (c₀ := c₀) (s := s)
      (fun i _ ↦ hstrict i) (hls.2.2.2.2.1 _ hfeas) (fun i _ ↦ hls.2.2.2.2.2.1 i _ hfeas)
    have hline : HasDerivAt (fun u : ℝ ↦ x - u • g) (-g) t := by
      simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).smul_const g)
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hdiff_B.hasGradientAt).comp_hasDerivAt t hline
    change HasDerivAt (fun u : ℝ ↦ logBarrierSubset P η c₀ s (x - u • g))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∇ (logBarrierSubset P η c₀ s) (x - t • g)) (-g)) t at hcomp
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at hcomp
    have h2 : HasDerivAt (fun u : ℝ ↦ u * ⟪∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ)
        ⟪∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const (⟪∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ)
    convert (hcomp.sub_const (logBarrierSubset P η c₀ s x)).fun_add h2 using 1
    rw [inner_sub_left]; ring
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (M₂ * t * ‖g‖ ^ 2) t := fun t ↦
    (by ring : (M₂ / 2) * (2 * t) * ‖g‖ ^ 2 = M₂ * t * ‖g‖ ^ 2) ▸
      (((by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t).const_mul
        (M₂ / 2)).mul_const (‖g‖ ^ 2))
  have habs_deriv : ∀ t ∈ Set.Icc 0 γ,
      |-⟪∇ (logBarrierSubset P η c₀ s) (x - t • g) -
          ∇ (logBarrierSubset P η c₀ s) x, g⟫_ℝ| ≤ M₂ * t * ‖g‖ ^ 2 := fun t ht ↦ by
    rw [abs_neg]
    have hbound := abs_inner_logBarrierSubset_grad_sub_le (s := s) hx hcon_cont hls hη hc₀0 hc₀1
      hγ hstep ht (Set.left_mem_Icc.mpr hγ)
    have hnorm : ‖(x - t • g) - x‖ = t * ‖g‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    simp only [zero_smul, sub_zero, hnorm] at hbound; linarith [hbound]
  have hmono_sub : MonotoneOn (fun t ↦ B t - φ t) (Set.Icc 0 γ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 γ)
      (fun t ht ↦ ((hB_deriv t).fun_sub (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_sub
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [((hB_deriv t).fun_sub (hφ_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (habs_deriv t (interior_subset ht))).2]
  have hmono_add : MonotoneOn (fun t ↦ B t + φ t) (Set.Icc 0 γ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 γ)
      (fun t ht ↦ ((hB_deriv t).fun_add (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_add
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [((hB_deriv t).fun_add (hφ_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (habs_deriv t (interior_subset ht))).1]
  have hle1 := hmono_sub (Set.left_mem_Icc.mpr hγ) (Set.right_mem_Icc.mpr hγ) hγ
  have hle2 := hmono_add (Set.left_mem_Icc.mpr hγ) (Set.right_mem_Icc.mpr hγ) hγ
  simp only [φ, B, zero_smul, sub_zero, sub_self, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hle1 hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Directional quadratic Taylor bound for `P.logBarrier`**:
`|B_η(x - γ g) - B_η(x) + γ ⟪∇ B_η(x), g⟫| ≤ (M₂ / 2) γ² ‖g‖²`. -/
theorem logBarrier_sub_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {η : ℝ} {x g : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    |P.logBarrier η (x - γ • g) - P.logBarrier η x + γ * ⟪∇ (P.logBarrier η) x, g⟫_ℝ| ≤
      (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
        (fun i ↦ dirProj (∇ (P.con i) x) g) / 2) * γ ^ 2 * ‖g‖ ^ 2 := by
  have heq : logBarrierSubset P η 1 Finset.univ = P.logBarrier η :=
    funext fun y ↦ logBarrierSubset_one_univ P η y
  simpa only [heq] using logBarrierSubset_sub_le (s := Finset.univ) hx hcon_cont hls hη
    zero_le_one le_rfl hγ hstep

/-- **Directional quadratic descent bound for `P.logBarrier` using `P.logBarrierGrad`**:
`B_η(x - γ g) ≤ B_η(x) - γ ⟪P.logBarrierGrad η x, g⟫ + (M₂ / 2) γ² ‖g‖²`. -/
theorem logBarrier_descent_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ : ℝ}
    {L M : Fin m → ℝ} {η : ℝ} {x g : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    P.logBarrier η (x - γ • g) ≤
      P.logBarrier η x - γ * ⟪P.logBarrierGrad η x, g⟫_ℝ +
        (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
          (fun i ↦ dirProj (∇ (P.con i) x) g) / 2) * γ ^ 2 * ‖g‖ ^ 2 := by
  have hfeas := P.strictFeasibleSet_subset_feasibleSet hx
  have hgrad := P.gradient_logBarrier_eq (η := η) hx (hls.2.2.2.2.1 x hfeas)
    (fun i ↦ hls.2.2.2.2.2.1 i x hfeas)
  have hsub := (abs_le.mp (logBarrier_sub_le hx hcon_cont hls hη hγ hstep)).2
  rw [hgrad] at hsub; linarith

end LocalSmoothness

/-! ### 4. Single-Step and Trajectory Safety (`thm:safety`) -/

section SafetyTheorem

/-- **Deterministic single-step strict-feasibility preservation**: if `x ∈ P.strictFeasibleSet`,
`alphaLow i ≤ -P.con i x`, and `|dirProj (∇ (P.con i) x) g| ≤ thetaHat i` for every `i`, then
`x - adaptiveGamma η M₀ M alphaLow thetaHat g • g ∈ P.strictFeasibleSet`. -/
theorem step_strictFeasible_of_conf {d m : ℕ} [NeZero m] {P : BarrierProgram d m}
    {L₀ M₀ η : ℝ} {L M : Fin m → ℝ} {alphaLow thetaHat : Fin m → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η)
    (hα : ∀ i, alphaLow i ≤ -P.con i x)
    (hθ : ∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) :
    x - adaptiveGamma η M₀ M alphaLow thetaHat g • g ∈ P.strictFeasibleSet := by
  by_cases hα_pos : ∀ i, 0 < alphaLow i
  · have hγ_nn := adaptiveGamma_nonneg (M := M) (alphaLow := alphaLow) (thetaHat := thetaHat)
      hη hls.2.1.le (fun i ↦ (hls.2.2.2.1 i).le) g
    have hstep : ∀ i, adaptiveGamma η M₀ M alphaLow thetaHat g * ‖g‖ ≤
        stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i) := fun i ↦
      (adaptiveGamma_mul_norm_le_stepSafetyBound (η := η) (M₀ := M₀) (M := M)
        (thetaHat := thetaHat) hα_pos g i).trans
        (stepSafetyBound_mono (hα_pos i) (hα i) ((hθ i).trans (le_abs_self _)) (hls.2.2.2.1 i))
    exact (lemma_adaptive_gamma hx hcon_cont hls hγ_nn hstep _ (Set.right_mem_Icc.mpr hγ_nn)).1
  · rw [adaptiveGamma_eq_zero_of_not_pos hα_pos, zero_smul, sub_zero]; exact hx

/-- **Repaired Theorem 1 (`thm:safety`, general step-wise union bound)**:
On `(Ω, μ)` with `[IsProbabilityMeasure μ]`, if every initial point `x 0 ω` is strictly feasible
and each iteration `t < T` evolves via `adaptiveGamma` with bad-confidence-event probability at
most `δStep`, then all iterates `t ≤ T` stay strictly feasible with probability at least
`1 - (T : ℝ) * δStep`. -/
theorem probReal_forall_strictFeasible_ge {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {L₀ M₀ η : ℝ} {L M : Fin m → ℝ}
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (alphaLow thetaHat : ℕ → Ω → Fin m → ℝ)
    (T : ℕ) (δStep : ℝ)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η)
    (hx0 : ∀ ω, x 0 ω ∈ P.strictFeasibleSet)
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hbad : ∀ t < T, μ.real {ω | ∃ i,
      -P.con i (x t ω) < alphaLow t ω i ∨
        thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|} ≤ δStep) :
    1 - (T : ℝ) * δStep ≤ μ.real {ω | ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet} := by
  let bad : ℕ → Set Ω := fun t ↦ {ω | ∃ i, -P.con i (x t ω) < alphaLow t ω i ∨
    thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}
  let good : Set Ω := {ω | ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet}
  have hsub : goodᶜ ⊆ ⋃ t ∈ Finset.range T, bad t := by
    intro ω hω; by_contra hnot
    have hconf : ∀ t < T, ∀ i, alphaLow t ω i ≤ -P.con i (x t ω) ∧
        |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i := fun t ht i ↦ by
      have hnbad : ω ∉ bad t := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr ht) hm)
      simp only [bad, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hnbad
      exact hnbad i
    have hsafe : ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet := fun t ↦ by
      induction t with
      | zero => intro _; exact hx0 ω
      | succ t ih =>
        intro ht; have ht_lt := Nat.lt_of_succ_le ht; rw [hstep_eq t ht_lt ω]
        exact step_strictFeasible_of_conf (ih ht_lt.le) hcon_cont hls hη
          (fun i ↦ (hconf t ht_lt i).1) (fun i ↦ (hconf t ht_lt i).2)
    exact hω hsafe
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (good ∪ goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real good + μ.real goodᶜ := measureReal_union_le good goodᶜ
  have hbad_le : μ.real goodᶜ ≤ (T : ℝ) * δStep := by
    calc μ.real goodᶜ
        ≤ μ.real (⋃ t ∈ Finset.range T, bad t) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ t ∈ Finset.range T, μ.real (bad t) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range T, δStep :=
          Finset.sum_le_sum fun t ht ↦ hbad t (Finset.mem_range.mp ht)
      _ = (T : ℝ) * δStep := by simp [nsmul_eq_mul]
  linarith

/-- **Repaired Theorem 1 (`thm:safety`, `2 m T δ` per-constraint confidence bound)**:
When each of the `m` value confidence failures and `m` directional-gradient confidence failures
at each step `t < T` has probability at most `δ`, all iterates `t ≤ T` remain strictly feasible
with probability at least `1 - (T : ℝ) * (2 * (m : ℝ) * δ)`. -/
theorem probReal_forall_strictFeasible_ge_of_perConstraint {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {L₀ M₀ η : ℝ} {L M : Fin m → ℝ}
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (alphaLow thetaHat : ℕ → Ω → Fin m → ℝ)
    (T : ℕ) (δ : ℝ)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η)
    (hx0 : ∀ ω, x 0 ω ∈ P.strictFeasibleSet)
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hval : ∀ t < T, ∀ i, μ.real {ω | -P.con i (x t ω) < alphaLow t ω i} ≤ δ)
    (hgrad : ∀ t < T, ∀ i,
      μ.real {ω | thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|} ≤ δ) :
    1 - (T : ℝ) * (2 * (m : ℝ) * δ) ≤
      μ.real {ω | ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet} := by
  refine probReal_forall_strictFeasible_ge μ x g alphaLow thetaHat T (2 * (m : ℝ) * δ)
    hcon_cont hls hη hx0 hstep_eq fun t ht ↦ ?_
  have hsub : {ω | ∃ i, -P.con i (x t ω) < alphaLow t ω i ∨
        thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|} ⊆
      (⋃ i : Fin m, {ω | -P.con i (x t ω) < alphaLow t ω i}) ∪
        (⋃ i : Fin m, {ω | thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}) := by
    rintro ω ⟨i, hi | hi⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  calc μ.real {ω | ∃ i, -P.con i (x t ω) < alphaLow t ω i ∨
          thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}
      ≤ μ.real ((⋃ i : Fin m, {ω | -P.con i (x t ω) < alphaLow t ω i}) ∪
          (⋃ i : Fin m, {ω | thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|})) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (⋃ i : Fin m, {ω | -P.con i (x t ω) < alphaLow t ω i}) +
          μ.real (⋃ i : Fin m,
            {ω | thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}) :=
        measureReal_union_le _ _
    _ ≤ (∑ i : Fin m, μ.real {ω | -P.con i (x t ω) < alphaLow t ω i}) +
          (∑ i : Fin m, μ.real {ω | thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ (∑ _i : Fin m, δ) + (∑ _i : Fin m, δ) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hval t ht i)
          (Finset.sum_le_sum fun i _ ↦ hgrad t ht i)
    _ = 2 * (m : ℝ) * δ := by simp [nsmul_eq_mul]; ring

/-- **Theorem 1 (`thm:safety`, `m T δ` exact-gradient special case)**:
When directional-gradient bounds `|dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i`
hold deterministically and each value confidence failure has probability at most `δ`, all
iterates `t ≤ T` stay strictly feasible with probability at least `1 - (T : ℝ) * ((m : ℝ) * δ)`. -/
theorem probReal_forall_strictFeasible_ge_of_exactGrad {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {L₀ M₀ η : ℝ} {L M : Fin m → ℝ}
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (alphaLow thetaHat : ℕ → Ω → Fin m → ℝ)
    (T : ℕ) (δ : ℝ)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 ≤ η)
    (hx0 : ∀ ω, x 0 ω ∈ P.strictFeasibleSet)
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hval : ∀ t < T, ∀ i, μ.real {ω | -P.con i (x t ω) < alphaLow t ω i} ≤ δ)
    (hgrad_det : ∀ t < T, ∀ ω i,
      |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) :
    1 - (T : ℝ) * ((m : ℝ) * δ) ≤
      μ.real {ω | ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet} := by
  refine probReal_forall_strictFeasible_ge μ x g alphaLow thetaHat T ((m : ℝ) * δ)
    hcon_cont hls hη hx0 hstep_eq fun t ht ↦ ?_
  have hsub : {ω | ∃ i, -P.con i (x t ω) < alphaLow t ω i ∨
        thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|} ⊆
      ⋃ i : Fin m, {ω | -P.con i (x t ω) < alphaLow t ω i} := by
    rintro ω ⟨i, hi | hi⟩
    · exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · exact absurd (hgrad_det t ht ω i) (not_le.mpr hi)
  calc μ.real {ω | ∃ i, -P.con i (x t ω) < alphaLow t ω i ∨
          thetaHat t ω i < |dirProj (∇ (P.con i) (x t ω)) (g t ω)|}
      ≤ μ.real (⋃ i : Fin m, {ω | -P.con i (x t ω) < alphaLow t ω i}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i : Fin m, μ.real {ω | -P.con i (x t ω) < alphaLow t ω i} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, δ := Finset.sum_le_sum fun i _ ↦ hval t ht i
    _ = (m : ℝ) * δ := by simp [nsmul_eq_mul]

end SafetyTheorem

end Papers.arxiv_2207_10415
