module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2209_06986.CubicPotential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity and Unique Zero of the Displacement Function

This file proves the analytic properties of the displacement function
$L(c) = 2(J_1(c) - J_0(c))$ on the period annulus energy range $c \in (0, 4/3)$
for the reduced planar Hamiltonian system (`arXiv:2209.06986`, Section 4.1, Case 3).

Using the smooth trigonometric parametrization from `CubicPotential`, we establish:
1. Algebraic relations among the Abelian integrals $J_k(c)$ and $I_k(c)$ via the
   Fundamental Theorem of Calculus on $[-\pi/2, \pi/2]$.
2. Differentiation under the integral sign showing $I_k'(c) = J_k(c)$ and
   differentiability of $J_0, J_1$ on $(0, 4/3)$.
3. The exact Picard–Fuchs derivative formula for $L'(c)$, yielding $L'(c) > 0$ and
   strict monotonicity of $L$ on $(0, 4/3)$.
4. Sign change ($L(c) < 0$ for $c \in (0, 2/3]$, and $L(c) > 0$ for $c$ close to $4/3$),
   yielding a unique zero $c^* \in (2/3, 4/3)$.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2209_06986

open Set Filter Topology Real MeasureTheory

public section

noncomputable section

/-! ### 1. Algebraic Integral Identities via FTC on `[-π/2, π/2]` -/

private theorem zTrig_neg_pi_div_two (c : ℝ) : zTrig c (-Real.pi / 2) = 0 := by
  rw [zTrig_def, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_mul]

private theorem zTrig_pi_div_two (c : ℝ) : zTrig c (Real.pi / 2) = 0 := by
  rw [zTrig_def, Real.cos_pi_div_two, mul_zero, zero_mul]

private theorem zTrig_mul_yRad_cos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    zTrig c θ * (yRad c * Real.cos θ) = 2 * (c - U (yTrig c θ)) / omega c θ := by
  have hom : omega c θ ≠ 0 := ne_of_gt (omega_pos hc θ)
  rw [eq_div_iff hom, ← zTrig_sq hc θ]
  rw [zTrig_def]
  ring

private theorem continuous_yTrig_pow_div_omega {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (k : ℕ) :
    Continuous (fun θ => (yTrig c θ) ^ k / omega c θ) :=
  ((continuous_yTrig_theta c).pow k).div (continuous_omega_theta c) fun θ =>
    ne_of_gt (omega_pos hc θ)

private theorem intervalIntegrable_Jint {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (k : ℕ) :
    IntervalIntegrable (fun θ => (yTrig c θ) ^ k / omega c θ) volume
      (-Real.pi / 2) (Real.pi / 2) :=
  (continuous_yTrig_pow_div_omega hc k).intervalIntegrable _ _

/-- Fundamental identity `J_2(c) = 2 J_1(c)` obtained by integrating `z_θ = (y² - 2y)/ω`. -/
theorem Jint_two_eq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    Jint 2 c = 2 * Jint 1 c := by
  have hftc : ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      yTrig c θ * (yTrig c θ - 2) / omega c θ = 0 := by
    have hcont : Continuous (fun θ => yTrig c θ * (yTrig c θ - 2) / omega c θ) :=
      ((continuous_yTrig_theta c).mul ((continuous_yTrig_theta c).sub continuous_const)).div
        (continuous_omega_theta c) fun θ => ne_of_gt (omega_pos hc θ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_zTrig_theta hc θ) (hcont.intervalIntegrable _ _)]
    rw [zTrig_pi_div_two, zTrig_neg_pi_div_two, sub_self]
  have hsplit : (fun θ => yTrig c θ * (yTrig c θ - 2) / omega c θ) =
      fun θ => (yTrig c θ) ^ 2 / omega c θ - 2 * ((yTrig c θ) ^ 1 / omega c θ) := by
    ext θ; ring
  rw [hsplit, intervalIntegral.integral_sub (intervalIntegrable_Jint hc 2)
    ((intervalIntegrable_Jint hc 1).const_mul 2), intervalIntegral.integral_const_mul,
    ← Jint_def 2 c, ← Jint_def 1 c] at hftc
  linarith

/-- Strict positivity `J_1(c) > 0` for all `c ∈ (0, 4/3)`. -/
theorem Jint_one_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < Jint 1 c := by
  have h2 := Jint_two_pos hc
  rw [Jint_two_eq hc] at h2
  linarith

/-- Algebraic reduction `5 J_3(c) = 24 J_1(c) - 6 c J_0(c)` from integrating `(y z)_θ`. -/
theorem five_mul_Jint_three {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    5 * Jint 3 c = 24 * Jint 1 c - 6 * c * Jint 0 c := by
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun φ => yTrig c φ * zTrig c φ)
      ((2 * c * (yTrig c θ) ^ 0 - 4 * (yTrig c θ) ^ 2 + (5 / 3) * (yTrig c θ) ^ 3) /
        omega c θ) θ := by
    intro θ
    have hmul := (hasDerivAt_yTrig_theta c θ).mul (hasDerivAt_zTrig_theta hc θ)
    have hval : yRad c * Real.cos θ * zTrig c θ +
        yTrig c θ * (yTrig c θ * (yTrig c θ - 2) / omega c θ) =
        (2 * c * (yTrig c θ) ^ 0 - 4 * (yTrig c θ) ^ 2 + (5 / 3) * (yTrig c θ) ^ 3) /
          omega c θ := by
      have hz := zTrig_mul_yRad_cos hc θ
      rw [mul_comm (yRad c * Real.cos θ), hz, U_def]
      ring
    rwa [hval] at hmul
  have hcont : Continuous (fun θ =>
      (2 * c * (yTrig c θ) ^ 0 - 4 * (yTrig c θ) ^ 2 + (5 / 3) * (yTrig c θ) ^ 3) /
        omega c θ) := by
    have h1 := ((continuous_yTrig_theta c).pow 0).const_mul (2 * c)
    have h2 := ((continuous_yTrig_theta c).pow 2).const_mul 4
    have h3 := ((continuous_yTrig_theta c).pow 3).const_mul (5 / 3 : ℝ)
    exact ((h1.sub h2).add h3).div (continuous_omega_theta c) fun θ => ne_of_gt (omega_pos hc θ)
  have hftc : ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (2 * c * (yTrig c θ) ^ 0 - 4 * (yTrig c θ) ^ 2 + (5 / 3) * (yTrig c θ) ^ 3) /
        omega c θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      (hcont.intervalIntegrable _ _)]
    rw [zTrig_pi_div_two, zTrig_neg_pi_div_two, mul_zero, mul_zero, sub_self]
  have hsplit : (fun θ =>
      (2 * c * (yTrig c θ) ^ 0 - 4 * (yTrig c θ) ^ 2 + (5 / 3) * (yTrig c θ) ^ 3) /
        omega c θ) =
      fun θ => 2 * c * ((yTrig c θ) ^ 0 / omega c θ) -
        4 * ((yTrig c θ) ^ 2 / omega c θ) + (5 / 3) * ((yTrig c θ) ^ 3 / omega c θ) := by
    ext θ; ring
  have hi0 := (intervalIntegrable_Jint hc 0).const_mul (2 * c)
  have hi2 := (intervalIntegrable_Jint hc 2).const_mul 4
  have hi3 := (intervalIntegrable_Jint hc 3).const_mul (5 / 3 : ℝ)
  rw [hsplit, intervalIntegral.integral_add (hi0.sub hi2) hi3,
    intervalIntegral.integral_sub hi0 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← Jint_def 0 c, ← Jint_def 2 c, ← Jint_def 3 c] at hftc
  have h2 := Jint_two_eq hc
  linarith

/-- Algebraic reduction `7 J_4(c) = 18 J_3(c) - 12 c J_1(c)` from integrating `(y² z)_θ`. -/
theorem seven_mul_Jint_four {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    7 * Jint 4 c = 18 * Jint 3 c - 12 * c * Jint 1 c := by
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun φ => (yTrig c φ) ^ 2 * zTrig c φ)
      ((4 * c * (yTrig c θ) ^ 1 - 6 * (yTrig c θ) ^ 3 + (7 / 3) * (yTrig c θ) ^ 4) /
        omega c θ) θ := by
    intro θ
    have hy2 : HasDerivAt (fun φ => (yTrig c φ) ^ 2)
        (2 * yTrig c θ * (yRad c * Real.cos θ)) θ := by
      have h := (hasDerivAt_yTrig_theta c θ).pow 2
      have hv : (2 : ℕ) * yTrig c θ ^ (2 - 1) * (yRad c * Real.cos θ) =
          2 * yTrig c θ * (yRad c * Real.cos θ) := by norm_num
      rwa [hv] at h
    have hmul := hy2.mul (hasDerivAt_zTrig_theta hc θ)
    have hval : 2 * yTrig c θ * (yRad c * Real.cos θ) * zTrig c θ +
        (yTrig c θ) ^ 2 * (yTrig c θ * (yTrig c θ - 2) / omega c θ) =
        (4 * c * (yTrig c θ) ^ 1 - 6 * (yTrig c θ) ^ 3 + (7 / 3) * (yTrig c θ) ^ 4) /
          omega c θ := by
      have hz := zTrig_mul_yRad_cos hc θ
      have h1 : 2 * yTrig c θ * (yRad c * Real.cos θ) * zTrig c θ =
          2 * yTrig c θ * (zTrig c θ * (yRad c * Real.cos θ)) := by ring
      rw [h1, hz, U_def]
      ring
    rwa [hval] at hmul
  have hcont : Continuous (fun θ =>
      (4 * c * (yTrig c θ) ^ 1 - 6 * (yTrig c θ) ^ 3 + (7 / 3) * (yTrig c θ) ^ 4) /
        omega c θ) := by
    have h1 := ((continuous_yTrig_theta c).pow 1).const_mul (4 * c)
    have h2 := ((continuous_yTrig_theta c).pow 3).const_mul 6
    have h3 := ((continuous_yTrig_theta c).pow 4).const_mul (7 / 3 : ℝ)
    exact ((h1.sub h2).add h3).div (continuous_omega_theta c) fun θ => ne_of_gt (omega_pos hc θ)
  have hftc : ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (4 * c * (yTrig c θ) ^ 1 - 6 * (yTrig c θ) ^ 3 + (7 / 3) * (yTrig c θ) ^ 4) /
        omega c θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      (hcont.intervalIntegrable _ _)]
    rw [zTrig_pi_div_two, zTrig_neg_pi_div_two, mul_zero, mul_zero, sub_self]
  have hsplit : (fun θ =>
      (4 * c * (yTrig c θ) ^ 1 - 6 * (yTrig c θ) ^ 3 + (7 / 3) * (yTrig c θ) ^ 4) /
        omega c θ) =
      fun θ => 4 * c * ((yTrig c θ) ^ 1 / omega c θ) -
        6 * ((yTrig c θ) ^ 3 / omega c θ) + (7 / 3) * ((yTrig c θ) ^ 4 / omega c θ) := by
    ext θ; ring
  have hi1 := (intervalIntegrable_Jint hc 1).const_mul (4 * c)
  have hi3 := (intervalIntegrable_Jint hc 3).const_mul 6
  have hi4 := (intervalIntegrable_Jint hc 4).const_mul (7 / 3 : ℝ)
  rw [hsplit, intervalIntegral.integral_add (hi1.sub hi3) hi4,
    intervalIntegral.integral_sub hi1 hi3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← Jint_def 1 c, ← Jint_def 3 c, ← Jint_def 4 c] at hftc
  linarith

private theorem Iint_eq_linear_Jint (k : ℕ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    Iint k c = 2 * c * Jint k c - 2 * Jint (k + 2) c + (2 / 3) * Jint (k + 3) c := by
  rw [Iint_def]
  have heq : (fun θ => (yTrig c θ) ^ k * zTrig c θ * (yRad c * Real.cos θ)) =
      fun θ => 2 * c * ((yTrig c θ) ^ k / omega c θ) -
        2 * ((yTrig c θ) ^ (k + 2) / omega c θ) +
        (2 / 3) * ((yTrig c θ) ^ (k + 3) / omega c θ) := by
    ext θ
    rw [mul_assoc, zTrig_mul_yRad_cos hc θ, U_def]
    simp only [pow_add]
    ring
  have hi0 := (intervalIntegrable_Jint hc k).const_mul (2 * c)
  have hi2 := (intervalIntegrable_Jint hc (k + 2)).const_mul 2
  have hi3 := (intervalIntegrable_Jint hc (k + 3)).const_mul (2 / 3 : ℝ)
  rw [heq, intervalIntegral.integral_add (hi0.sub hi2) hi3,
    intervalIntegral.integral_sub hi0 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← Jint_def k c, ← Jint_def (k + 2) c, ← Jint_def (k + 3) c]

/-- Algebraic Picard–Fuchs relation `5 I_0(c) = 6 c J_0(c) - 4 J_1(c)`. -/
theorem five_mul_Iint_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    5 * Iint 0 c = 6 * c * Jint 0 c - 4 * Jint 1 c := by
  have hI := Iint_eq_linear_Jint 0 hc
  have h2 := Jint_two_eq hc
  have h3 := five_mul_Jint_three hc
  linarith

/-- Algebraic Picard–Fuchs relation `35 I_1(c) = 12 c J_0(c) + (30 c - 48) J_1(c)`. -/
theorem thirtyFive_mul_Iint_one {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    35 * Iint 1 c = 12 * c * Jint 0 c + (30 * c - 48) * Jint 1 c := by
  have hI := Iint_eq_linear_Jint 1 hc
  have h3 := five_mul_Jint_three hc
  have h4 := seven_mul_Jint_four hc
  linarith

/-! ### 2. Differentiation Under the Integral Sign on `[-π/2, π/2]` -/

private def dyMinus (c : ℝ) : ℝ := (yMinus c * (2 - yMinus c))⁻¹
private def dyPlus (c : ℝ) : ℝ := (yPlus c * (2 - yPlus c))⁻¹
private def dyThree (c : ℝ) : ℝ := (yThree c * (2 - yThree c))⁻¹
private def dyMid (c : ℝ) : ℝ := (dyPlus c + dyMinus c) / 2
private def dyRad (c : ℝ) : ℝ := (dyPlus c - dyMinus c) / 2
private def dyTrig (c θ : ℝ) : ℝ := dyMid c + dyRad c * Real.sin θ
private def domegaSq (c θ : ℝ) : ℝ := (2 / 3) * (dyThree c - dyTrig c θ)
private def domega (c θ : ℝ) : ℝ := domegaSq c θ / (2 * omega c θ)
private def dzTrig (c θ : ℝ) : ℝ :=
  dyRad c * Real.cos θ * omega c θ + yRad c * Real.cos θ * domega c θ

private theorem hasDerivAt_yMid {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt yMid (dyMid c) c := by
  have hy : yMid = fun x => (yPlus x + yMinus x) / 2 := funext yMid_def
  rw [hy]
  exact ((hasDerivAt_yPlus hc).add (hasDerivAt_yMinus hc)).div_const 2

private theorem hasDerivAt_yRad {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt yRad (dyRad c) c := by
  have hy : yRad = fun x => (yPlus x - yMinus x) / 2 := funext yRad_def
  rw [hy]
  exact ((hasDerivAt_yPlus hc).sub (hasDerivAt_yMinus hc)).div_const 2

private theorem hasDerivAt_yTrig_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun x => yTrig x θ) (dyTrig c θ) c := by
  have h : HasDerivAt (fun x => yMid x + yRad x * Real.sin θ)
      (dyMid c + dyRad c * Real.sin θ) c :=
    (hasDerivAt_yMid hc).add ((hasDerivAt_yRad hc).mul_const (Real.sin θ))
  simpa [yTrig_def, dyTrig] using h

private theorem hasDerivAt_omegaSq_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun x => omegaSq x θ) (domegaSq c θ) c := by
  have h : HasDerivAt (fun x => (2 / 3 : ℝ) * (yThree x - yTrig x θ))
      ((2 / 3 : ℝ) * (dyThree c - dyTrig c θ)) c :=
    ((hasDerivAt_yThree hc).sub (hasDerivAt_yTrig_c hc θ)).const_mul (2 / 3 : ℝ)
  simpa [omegaSq_def, domegaSq] using h

private theorem hasDerivAt_omega_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun x => omega x θ) (domega c θ) c := by
  have hne : omegaSq c θ ≠ 0 := ne_of_gt (omegaSq_pos hc θ)
  have h := (hasDerivAt_omegaSq_c hc θ).sqrt hne
  simpa [omega_def, domega] using h

private theorem hasDerivAt_zTrig_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun x => zTrig x θ) (dzTrig c θ) c := by
  have h1 : HasDerivAt (fun x => yRad x * Real.cos θ) (dyRad c * Real.cos θ) c :=
    (hasDerivAt_yRad hc).mul_const (Real.cos θ)
  have h : HasDerivAt (fun x => yRad x * Real.cos θ * omega x θ)
      (dyRad c * Real.cos θ * omega c θ + yRad c * Real.cos θ * domega c θ) c :=
    h1.mul (hasDerivAt_omega_c hc θ)
  simpa [zTrig_def, dzTrig] using h

private theorem continuousOn_yMinus : ContinuousOn yMinus (Ioo (0 : ℝ) (4 / 3)) :=
  fun _ hc => (continuousAt_yMinus hc).continuousWithinAt

private theorem continuousOn_yPlus : ContinuousOn yPlus (Ioo (0 : ℝ) (4 / 3)) :=
  fun _ hc => (continuousAt_yPlus hc).continuousWithinAt

private theorem continuousOn_yThree : ContinuousOn yThree (Ioo (0 : ℝ) (4 / 3)) :=
  fun _ hc => (continuousAt_yThree hc).continuousWithinAt

private theorem continuousOn_dyMinus : ContinuousOn dyMinus (Ioo (0 : ℝ) (4 / 3)) := by
  unfold dyMinus
  refine (continuousOn_yMinus.mul (continuousOn_const.sub continuousOn_yMinus)).inv₀ ?_
  intro c hc
  simp only [Pi.mul_apply, Pi.sub_apply]
  have hy := yMinus_mem_Ioo hc
  nlinarith [hy.1, hy.2]

private theorem continuousOn_dyPlus : ContinuousOn dyPlus (Ioo (0 : ℝ) (4 / 3)) := by
  unfold dyPlus
  refine (continuousOn_yPlus.mul (continuousOn_const.sub continuousOn_yPlus)).inv₀ ?_
  intro c hc
  simp only [Pi.mul_apply, Pi.sub_apply]
  have hy := yPlus_mem_Ioo hc
  nlinarith [hy.1, hy.2]

private theorem continuousOn_dyThree : ContinuousOn dyThree (Ioo (0 : ℝ) (4 / 3)) := by
  unfold dyThree
  refine (continuousOn_yThree.mul (continuousOn_const.sub continuousOn_yThree)).inv₀ ?_
  intro c hc
  simp only [Pi.mul_apply, Pi.sub_apply]
  have hy := yThree_mem_Ioo hc
  nlinarith [hy.1, hy.2]

private theorem continuousOn_yMid : ContinuousOn yMid (Ioo (0 : ℝ) (4 / 3)) := by
  have h : yMid = fun c => (yPlus c + yMinus c) / 2 := funext yMid_def
  rw [h]
  exact (continuousOn_yPlus.add continuousOn_yMinus).div_const 2

private theorem continuousOn_yRad : ContinuousOn yRad (Ioo (0 : ℝ) (4 / 3)) := by
  have h : yRad = fun c => (yPlus c - yMinus c) / 2 := funext yRad_def
  rw [h]
  exact (continuousOn_yPlus.sub continuousOn_yMinus).div_const 2

private theorem continuousOn_dyMid : ContinuousOn dyMid (Ioo (0 : ℝ) (4 / 3)) :=
  (continuousOn_dyPlus.add continuousOn_dyMinus).div_const 2

private theorem continuousOn_dyRad : ContinuousOn dyRad (Ioo (0 : ℝ) (4 / 3)) :=
  (continuousOn_dyPlus.sub continuousOn_dyMinus).div_const 2

private theorem continuousOn_prod_fst_comp {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (0 : ℝ) (4 / 3))) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) :=
  hf.comp continuous_fst.continuousOn fun _ hp => hp.1

private theorem continuousOn_yTrig_prod :
    ContinuousOn (fun p : ℝ × ℝ => yTrig p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  have h : (fun p : ℝ × ℝ => yTrig p.1 p.2) =
      fun p => yMid p.1 + yRad p.1 * Real.sin p.2 := by ext p; exact yTrig_def p.1 p.2
  rw [h]
  exact (continuousOn_prod_fst_comp continuousOn_yMid).add
    ((continuousOn_prod_fst_comp continuousOn_yRad).mul
      (Real.continuous_sin.comp continuous_snd).continuousOn)

private theorem continuousOn_dyTrig_prod :
    ContinuousOn (fun p : ℝ × ℝ => dyTrig p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  unfold dyTrig
  exact (continuousOn_prod_fst_comp continuousOn_dyMid).add
    ((continuousOn_prod_fst_comp continuousOn_dyRad).mul
      (Real.continuous_sin.comp continuous_snd).continuousOn)

private theorem continuousOn_omegaSq_prod :
    ContinuousOn (fun p : ℝ × ℝ => omegaSq p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  have h : (fun p : ℝ × ℝ => omegaSq p.1 p.2) =
      fun p => (2 / 3 : ℝ) * (yThree p.1 - yTrig p.1 p.2) := by
    ext p; exact omegaSq_def p.1 p.2
  rw [h]
  exact continuousOn_const.mul
    ((continuousOn_prod_fst_comp continuousOn_yThree).sub continuousOn_yTrig_prod)

private theorem continuousOn_omega_prod :
    ContinuousOn (fun p : ℝ × ℝ => omega p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  have h : (fun p : ℝ × ℝ => omega p.1 p.2) = fun p => Real.sqrt (omegaSq p.1 p.2) := by
    ext p; exact omega_def p.1 p.2
  rw [h]
  exact continuousOn_omegaSq_prod.sqrt

private theorem continuousOn_domegaSq_prod :
    ContinuousOn (fun p : ℝ × ℝ => domegaSq p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  unfold domegaSq
  exact continuousOn_const.mul
    ((continuousOn_prod_fst_comp continuousOn_dyThree).sub continuousOn_dyTrig_prod)

private theorem continuousOn_domega_prod :
    ContinuousOn (fun p : ℝ × ℝ => domega p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  unfold domega
  refine continuousOn_domegaSq_prod.div (continuousOn_const.mul continuousOn_omega_prod) ?_
  intro p hp
  exact mul_ne_zero two_ne_zero (ne_of_gt (omega_pos hp.1 p.2))

private theorem continuousOn_zTrig_prod :
    ContinuousOn (fun p : ℝ × ℝ => zTrig p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  have h : (fun p : ℝ × ℝ => zTrig p.1 p.2) =
      fun p => yRad p.1 * Real.cos p.2 * omega p.1 p.2 := by
    ext p; exact zTrig_def p.1 p.2
  rw [h]
  exact ((continuousOn_prod_fst_comp continuousOn_yRad).mul
    (Real.continuous_cos.comp continuous_snd).continuousOn).mul continuousOn_omega_prod

private theorem continuousOn_dzTrig_prod :
    ContinuousOn (fun p : ℝ × ℝ => dzTrig p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
  unfold dzTrig
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  exact (((continuousOn_prod_fst_comp continuousOn_dyRad).mul hcos).mul
      continuousOn_omega_prod).add
    (((continuousOn_prod_fst_comp continuousOn_yRad).mul hcos).mul continuousOn_domega_prod)

private theorem hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ))
    (hdiff : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), ∀ θ : ℝ, HasDerivAt (fun t => F t θ) (F' x θ) x) :
    HasDerivAt (fun x => ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F x θ)
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' c θ) c := by
  set δ := min c (4 / 3 - c) / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos (lt_min hc.1 (by linarith [hc.2]))
  have hδ_le1 : δ ≤ c / 2 := by
    have : min c (4 / 3 - c) ≤ c := min_le_left _ _
    linarith [hδ_def]
  have hδ_le2 : δ ≤ (4 / 3 - c) / 2 := by
    have : min c (4 / 3 - c) ≤ 4 / 3 - c := min_le_right _ _
    linarith [hδ_def]
  set s := Icc (c - δ) (c + δ)
  have hs_sub : s ⊆ Ioo (0 : ℝ) (4 / 3) := by
    intro x hx
    exact ⟨by linarith [hx.1, hc.1], by linarith [hx.2, hc.2]⟩
  have hs_nhds : s ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  set K := s ×ˢ Icc (-Real.pi / 2) (Real.pi / 2)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Ioo (0 : ℝ) (4 / 3) ×ˢ univ := fun p hp => ⟨hs_sub hp.1, trivial⟩
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hF'_cont.mono hK_sub)
  have hF_theta : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), Continuous (fun θ => F x θ) := fun x hx =>
    continuous_iff_continuousAt.mpr fun θ =>
      (hF_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hF'_theta : Continuous (fun θ => F' c θ) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (hF'_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hc, trivial⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    ?_ ((hF_theta c hc).intervalIntegrable _ _) hF'_theta.aestronglyMeasurable
    ?_ (intervalIntegrable_const (c := M)) ?_).2
  · exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx =>
      (hF_theta x hx).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ hθ x hx => ?_
    have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [uIoc_of_le hle] at hθ
    exact hM (x, θ) ⟨hx, le_of_lt hθ.1, hθ.2⟩
  · exact Filter.Eventually.of_forall fun θ _ x hx => hdiff x (hs_sub hx) θ

/-- Differentiability of `J_k(c)` at every `c ∈ (0, 4/3)`. -/
theorem differentiableAt_Jint (k : ℕ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    DifferentiableAt ℝ (Jint k) c := by
  let F : ℝ → ℝ → ℝ := fun x θ => (yTrig x θ) ^ k / omega x θ
  let F' : ℝ → ℝ → ℝ := fun x θ =>
    ((k : ℝ) * (yTrig x θ) ^ (k - 1) * dyTrig x θ * omega x θ -
      (yTrig x θ) ^ k * domega x θ) / omega x θ ^ 2
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) :=
    (continuousOn_yTrig_prod.pow k).div continuousOn_omega_prod fun p hp =>
      ne_of_gt (omega_pos hp.1 p.2)
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
    have h1 := (((continuousOn_const (c := (k : ℝ))).mul
      (continuousOn_yTrig_prod.pow (k - 1))).mul continuousOn_dyTrig_prod).mul
      continuousOn_omega_prod
    have h2 := (continuousOn_yTrig_prod.pow k).mul continuousOn_domega_prod
    exact (h1.sub h2).div (continuousOn_omega_prod.pow 2) fun p hp =>
      pow_ne_zero 2 (ne_of_gt (omega_pos hp.1 p.2))
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), ∀ θ : ℝ, HasDerivAt (fun t => F t θ) (F' x θ) x := by
    intro x hx θ
    exact ((hasDerivAt_yTrig_c hx θ).pow k).div (hasDerivAt_omega_c hx θ)
      (ne_of_gt (omega_pos hx θ))
  have h := hasDerivAt_intervalIntegral_of_continuousOn hc hF_cont hF'_cont hdiff
  have heq : (fun x => ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F x θ) = Jint k := by
    ext x; exact (Jint_def k x).symm
  rw [heq] at h
  exact h.differentiableAt

/-- Differentiability of `J_0` at `c ∈ (0, 4/3)`. -/
theorem differentiableAt_Jint_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    DifferentiableAt ℝ (Jint 0) c :=
  differentiableAt_Jint 0 hc

/-- Differentiability of `J_1` at `c ∈ (0, 4/3)`. -/
theorem differentiableAt_Jint_one {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    DifferentiableAt ℝ (Jint 1) c :=
  differentiableAt_Jint 1 hc

private theorem zTrig_mul_dzTrig {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    zTrig c θ * dzTrig c θ = 1 - yTrig c θ * (2 - yTrig c θ) * dyTrig c θ := by
  have h1 : HasDerivAt (fun x => zTrig x θ ^ 2) (2 * zTrig c θ * dzTrig c θ) c := by
    have h := (hasDerivAt_zTrig_c hc θ).pow 2
    have hv : (2 : ℕ) * zTrig c θ ^ (2 - 1) * dzTrig c θ = 2 * zTrig c θ * dzTrig c θ := by
      norm_num
    rwa [hv] at h
  have h2 : HasDerivAt (fun x => 2 * (x - U (yTrig x θ)))
      (2 * (1 - yTrig c θ * (2 - yTrig c θ) * dyTrig c θ)) c := by
    have hUy : HasDerivAt (fun x => U (yTrig x θ))
        (yTrig c θ * (2 - yTrig c θ) * dyTrig c θ) c :=
      (hasDerivAt_U (yTrig c θ)).comp c (hasDerivAt_yTrig_c hc θ)
    exact ((hasDerivAt_id c).sub hUy).const_mul 2
  have hev : (fun x => zTrig x θ ^ 2) =ᶠ[𝓝 c] fun x => 2 * (x - U (yTrig x θ)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => zTrig_sq hx θ
  have heq := (h1.congr_of_eventuallyEq hev.symm).unique h2
  linarith

private theorem dzTrig_yTheta_sub_zTheta_yC {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    dzTrig c θ * (yRad c * Real.cos θ) -
      (yTrig c θ * (yTrig c θ - 2) / omega c θ) * dyTrig c θ = 1 / omega c θ := by
  have hne_case : ∀ φ : ℝ, Real.cos φ ≠ 0 →
      dzTrig c φ * (yRad c * Real.cos φ) -
        (yTrig c φ * (yTrig c φ - 2) / omega c φ) * dyTrig c φ = 1 / omega c φ := by
    intro φ hcos
    have hom : omega c φ ≠ 0 := ne_of_gt (omega_pos hc φ)
    have hz_ne : zTrig c φ ≠ 0 := by
      rw [zTrig_def]
      exact mul_ne_zero (mul_ne_zero (ne_of_gt (yRad_pos hc)) hcos) hom
    have hzz := zTrig_mul_dzTrig hc φ
    apply mul_left_cancel₀ hz_ne
    have hlhs : zTrig c φ * (dzTrig c φ * (yRad c * Real.cos φ) -
        (yTrig c φ * (yTrig c φ - 2) / omega c φ) * dyTrig c φ) =
        (zTrig c φ * dzTrig c φ) * (yRad c * Real.cos φ) -
          (yRad c * Real.cos φ * omega c φ) *
            (yTrig c φ * (yTrig c φ - 2) / omega c φ) * dyTrig c φ := by
      rw [mul_sub, ← mul_assoc (zTrig c φ), ← mul_assoc (zTrig c φ)]
      congr 1
      rw [zTrig_def]
    rw [hlhs, hzz]
    have hrhs : zTrig c φ * (1 / omega c φ) = yRad c * Real.cos φ := by
      rw [zTrig_def]
      field_simp [hom]
    rw [hrhs]
    field_simp [hom]
    ring
  by_cases hcos : Real.cos θ ≠ 0
  · exact hne_case θ hcos
  · push Not at hcos
    let lhs : ℝ → ℝ := fun φ => dzTrig c φ * (yRad c * Real.cos φ) -
      (yTrig c φ * (yTrig c φ - 2) / omega c φ) * dyTrig c φ
    let rhs : ℝ → ℝ := fun φ => 1 / omega c φ
    have hcont_lhs : Continuous lhs := by
      have hdy : Continuous (fun φ => dyTrig c φ) := by
        unfold dyTrig; fun_prop
      have hdom : Continuous (fun φ => domega c φ) := by
        unfold domega domegaSq
        exact (continuous_const.mul (continuous_const.sub hdy)).div
          (continuous_const.mul (continuous_omega_theta c)) fun φ =>
            mul_ne_zero two_ne_zero (ne_of_gt (omega_pos hc φ))
      have hdz : Continuous (fun φ => dzTrig c φ) := by
        unfold dzTrig
        exact ((continuous_const.mul Real.continuous_cos).mul (continuous_omega_theta c)).add
          ((continuous_const.mul Real.continuous_cos).mul hdom)
      exact (hdz.mul (continuous_const.mul Real.continuous_cos)).sub
        ((((continuous_yTrig_theta c).mul ((continuous_yTrig_theta c).sub continuous_const)).div
          (continuous_omega_theta c) fun φ => ne_of_gt (omega_pos hc φ)).mul hdy)
    have hcont_rhs : Continuous rhs :=
      continuous_const.div (continuous_omega_theta c) fun φ => ne_of_gt (omega_pos hc φ)
    let u : ℕ → ℝ := fun n => θ + 1 / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 θ) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using tendsto_const_nhds.add h0
    have hu_eq : ∀ n : ℕ, lhs (u n) = rhs (u n) := by
      intro n
      apply hne_case
      rw [Real.cos_add, hcos, zero_mul, zero_sub]
      have hsin_ne : Real.sin θ ≠ 0 := by
        intro h0
        have := Real.sin_sq_add_cos_sq θ
        rw [h0, hcos] at this
        norm_num at this
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < Real.pi := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        linarith [Real.pi_gt_three]
      exact neg_ne_zero.mpr (mul_ne_zero hsin_ne
        (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)))
    have ht1 : Tendsto (fun n => lhs (u n)) atTop (𝓝 (lhs θ)) :=
      hcont_lhs.continuousAt.tendsto.comp hu
    have ht2 : Tendsto (fun n => rhs (u n)) atTop (𝓝 (rhs θ)) :=
      hcont_rhs.continuousAt.tendsto.comp hu
    exact tendsto_nhds_unique (ht1.congr hu_eq) ht2

/-- Derivative identity `I_k'(c) = J_k(c)` for all `k : ℕ` and `c ∈ (0, 4/3)`. -/
theorem hasDerivAt_Iint (k : ℕ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt (Iint k) (Jint k c) c := by
  let F : ℝ → ℝ → ℝ := fun x θ => (yTrig x θ) ^ k * zTrig x θ * (yRad x * Real.cos θ)
  let F' : ℝ → ℝ → ℝ := fun x θ =>
    ((k : ℝ) * (yTrig x θ) ^ (k - 1) * dyTrig x θ * zTrig x θ +
      (yTrig x θ) ^ k * dzTrig x θ) * (yRad x * Real.cos θ) +
    (yTrig x θ) ^ k * zTrig x θ * (dyRad x * Real.cos θ)
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) :=
    ((continuousOn_yTrig_prod.pow k).mul continuousOn_zTrig_prod).mul
      ((continuousOn_prod_fst_comp continuousOn_yRad).mul hcos)
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioo (0 : ℝ) (4 / 3) ×ˢ univ) := by
    have h1 := (((continuousOn_const (c := (k : ℝ))).mul
      (continuousOn_yTrig_prod.pow (k - 1))).mul continuousOn_dyTrig_prod).mul
      continuousOn_zTrig_prod
    have h2 := (continuousOn_yTrig_prod.pow k).mul continuousOn_dzTrig_prod
    have h3 := (h1.add h2).mul ((continuousOn_prod_fst_comp continuousOn_yRad).mul hcos)
    have h4 := ((continuousOn_yTrig_prod.pow k).mul continuousOn_zTrig_prod).mul
      ((continuousOn_prod_fst_comp continuousOn_dyRad).mul hcos)
    exact h3.add h4
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), ∀ θ : ℝ, HasDerivAt (fun t => F t θ) (F' x θ) x := by
    intro x hx θ
    have h1 := ((hasDerivAt_yTrig_c hx θ).pow k).mul (hasDerivAt_zTrig_c hx θ)
    have h2 := (hasDerivAt_yRad hx).mul_const (Real.cos θ)
    exact h1.mul h2
  have hderiv_int := hasDerivAt_intervalIntegral_of_continuousOn hc hF_cont hF'_cont hdiff
  have hIeq : (fun x => ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F x θ) = Iint k := by
    ext x; exact (Iint_def k x).symm
  rw [hIeq] at hderiv_int
  let G' : ℝ → ℝ := fun θ =>
    ((k : ℝ) * (yTrig c θ) ^ (k - 1) * (yRad c * Real.cos θ) * zTrig c θ +
      (yTrig c θ) ^ k * (yTrig c θ * (yTrig c θ - 2) / omega c θ)) * dyTrig c θ +
    (yTrig c θ) ^ k * zTrig c θ * (dyRad c * Real.cos θ)
  have hG_deriv : ∀ θ : ℝ,
      HasDerivAt (fun φ => (yTrig c φ) ^ k * zTrig c φ * dyTrig c φ) (G' θ) θ := by
    intro θ
    have h1 := ((hasDerivAt_yTrig_theta c θ).pow k).mul (hasDerivAt_zTrig_theta hc θ)
    have h2 : HasDerivAt (fun φ => dyTrig c φ) (dyRad c * Real.cos θ) θ := by
      have h : HasDerivAt (fun φ => dyMid c + dyRad c * Real.sin φ)
          (0 + dyRad c * Real.cos θ) θ :=
        (hasDerivAt_const θ (dyMid c)).add ((Real.hasDerivAt_sin θ).const_mul (dyRad c))
      simpa [dyTrig] using h
    exact h1.mul h2
  have hG'_cont : Continuous G' := by
    have hdy : Continuous (fun φ => dyTrig c φ) := by unfold dyTrig; fun_prop
    refine Continuous.add (Continuous.mul (Continuous.add ?_ ?_) hdy) ?_
    · exact (((continuous_const.mul ((continuous_yTrig_theta c).pow (k - 1))).mul
        (continuous_const.mul Real.continuous_cos)).mul (continuous_zTrig_theta c))
    · exact ((continuous_yTrig_theta c).pow k).mul
        (((continuous_yTrig_theta c).mul ((continuous_yTrig_theta c).sub continuous_const)).div
          (continuous_omega_theta c) fun φ => ne_of_gt (omega_pos hc φ))
    · exact (((continuous_yTrig_theta c).pow k).mul (continuous_zTrig_theta c)).mul
        (continuous_const.mul Real.continuous_cos)
  have hG_zero : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), G' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG_deriv θ)
      (hG'_cont.intervalIntegrable _ _)]
    rw [zTrig_pi_div_two, zTrig_neg_pi_div_two, mul_zero, zero_mul, mul_zero, zero_mul, sub_self]
  have hF'_eq : (fun θ => F' c θ) = fun θ => (yTrig c θ) ^ k / omega c θ + G' θ := by
    ext θ
    have hkey := dzTrig_yTheta_sub_zTheta_yC hc θ
    dsimp only [F', G']
    have hdiff_eq : F' c θ - G' θ = (yTrig c θ) ^ k *
        (dzTrig c θ * (yRad c * Real.cos θ) -
          (yTrig c θ * (yTrig c θ - 2) / omega c θ) * dyTrig c θ) := by
      dsimp only [F', G']
      ring
    dsimp only [F', G'] at hdiff_eq
    rw [hkey] at hdiff_eq
    have hdiv : (yTrig c θ) ^ k * (1 / omega c θ) = (yTrig c θ) ^ k / omega c θ := by ring
    linarith
  have hint_eq : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' c θ = Jint k c := by
    rw [hF'_eq, intervalIntegral.integral_add (intervalIntegrable_Jint hc k)
      (hG'_cont.intervalIntegrable _ _), hG_zero, add_zero, Jint_def]
  rwa [hint_eq] at hderiv_int

/-- Derivative identity `I_0'(c) = J_0(c)` for `c ∈ (0, 4/3)`. -/
theorem hasDerivAt_Iint_zero {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt (Iint 0) (Jint 0 c) c :=
  hasDerivAt_Iint 0 hc

/-- Derivative identity `I_1'(c) = J_1(c)` for `c ∈ (0, 4/3)`. -/
theorem hasDerivAt_Iint_one {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt (Iint 1) (Jint 1 c) c :=
  hasDerivAt_Iint 1 hc

/-! ### 3. Picard–Fuchs Derivative Formula and Strict Monotonicity of `dispFun` -/

/-- Exact Picard–Fuchs derivative of the displacement function `L(c) = 2(J_1(c) - J_0(c))` on
`(0, 4/3)`. -/
theorem hasDerivAt_dispFun {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt dispFun
      ((5 * Iint 0 c + (8 - 6 * c) * Jint 1 c) / (3 * c * (8 - 6 * c))) c := by
  have hJ0 : HasDerivAt (Jint 0) (deriv (Jint 0) c) c :=
    (differentiableAt_Jint_zero hc).hasDerivAt
  have hJ1 : HasDerivAt (Jint 1) (deriv (Jint 1) c) c :=
    (differentiableAt_Jint_one hc).hasDerivAt
  have hI0 := (hasDerivAt_Iint_zero hc).const_mul 5
  have hI1 := (hasDerivAt_Iint_one hc).const_mul 35
  have hR0 : HasDerivAt (fun x => 6 * x * Jint 0 x - 4 * Jint 1 x)
      ((6 * 1 * Jint 0 c + 6 * c * deriv (Jint 0) c) - 4 * deriv (Jint 1) c) c := by
    have ha : HasDerivAt (fun x => 6 * x) (6 * 1) c := (hasDerivAt_id c).const_mul 6
    exact (ha.mul hJ0).sub (hJ1.const_mul 4)
  have hR1 : HasDerivAt (fun x => 12 * x * Jint 0 x + (30 * x - 48) * Jint 1 x)
      ((12 * 1 * Jint 0 c + 12 * c * deriv (Jint 0) c) +
        ((30 * 1 - 0) * Jint 1 c + (30 * c - 48) * deriv (Jint 1) c)) c := by
    have ha : HasDerivAt (fun x => 12 * x) (12 * 1) c := (hasDerivAt_id c).const_mul 12
    have hb : HasDerivAt (fun x => 30 * x - 48) (30 * 1 - 0) c :=
      ((hasDerivAt_id c).const_mul 30).sub (hasDerivAt_const c 48)
    exact (ha.mul hJ0).add (hb.mul hJ1)
  have hev0 : (fun x => 5 * Iint 0 x) =ᶠ[𝓝 c] fun x => 6 * x * Jint 0 x - 4 * Jint 1 x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => five_mul_Iint_zero hx
  have hev1 : (fun x => 35 * Iint 1 x) =ᶠ[𝓝 c]
      fun x => 12 * x * Jint 0 x + (30 * x - 48) * Jint 1 x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => thirtyFive_mul_Iint_one hx
  have hpf0 : 6 * c * deriv (Jint 0) c - 4 * deriv (Jint 1) c = -Jint 0 c := by
    have heq := (hI0.congr_of_eventuallyEq hev0.symm).unique hR0
    linarith
  have hpf1 : 12 * c * deriv (Jint 0) c + (30 * c - 48) * deriv (Jint 1) c =
      5 * Jint 1 c - 12 * Jint 0 c := by
    have heq := (hI1.congr_of_eventuallyEq hev1.symm).unique hR1
    linarith
  have hdisp : HasDerivAt dispFun (2 * (deriv (Jint 1) c - deriv (Jint 0) c)) c := by
    have hd : dispFun = fun x => 2 * (Jint 1 x - Jint 0 x) := funext dispFun_def
    rw [hd]
    exact (hJ1.sub hJ0).const_mul 2
  have hden_pos : 0 < 3 * c * (8 - 6 * c) := by
    have h1 : 0 < c := hc.1
    have h2 : 0 < 8 - 6 * c := by linarith [hc.2]
    nlinarith
  have hden_ne : 3 * c * (8 - 6 * c) ≠ 0 := ne_of_gt hden_pos
  have hI0_alg := five_mul_Iint_zero hc
  have hval : 2 * (deriv (Jint 1) c - deriv (Jint 0) c) =
      (5 * Iint 0 c + (8 - 6 * c) * Jint 1 c) / (3 * c * (8 - 6 * c)) := by
    rw [eq_div_iff hden_ne]
    have h1 : (8 - 6 * c) * deriv (Jint 1) c = 2 * Jint 0 c - Jint 1 c := by linarith
    have h2 : 6 * c * (8 - 6 * c) * deriv (Jint 0) c = 6 * c * Jint 0 c - 4 * Jint 1 c := by
      linear_combination (8 - 6 * c) * hpf0 + 4 * h1
    linear_combination 6 * c * h1 - h2 - hI0_alg
  rwa [hval] at hdisp

/-- Positivity of the derivative of `dispFun` on `(0, 4/3)`. -/
theorem deriv_dispFun_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    0 < deriv dispFun c := by
  rw [(hasDerivAt_dispFun hc).deriv]
  have h1 : 0 < Iint 0 c := Iint_zero_pos hc
  have h2 : 0 < Jint 1 c := Jint_one_pos hc
  have h3 : 0 < 8 - 6 * c := by linarith [hc.2]
  have hnum : 0 < 5 * Iint 0 c + (8 - 6 * c) * Jint 1 c := by nlinarith
  have hden : 0 < 3 * c * (8 - 6 * c) := by nlinarith [hc.1]
  exact div_pos hnum hden

/-- Continuity of `dispFun` on `(0, 4/3)`. -/
theorem continuousOn_dispFun : ContinuousOn dispFun (Ioo (0 : ℝ) (4 / 3)) :=
  fun _ hc => (hasDerivAt_dispFun hc).continuousAt.continuousWithinAt

/-- Strict monotonicity of the displacement function `dispFun` on `(0, 4/3)`. -/
theorem strictMonoOn_dispFun : StrictMonoOn dispFun (Ioo (0 : ℝ) (4 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (4 / 3)) continuousOn_dispFun
  intro c hc
  rw [interior_Ioo] at hc
  exact deriv_dispFun_pos hc

/-! ### 4. Sign Change and Unique Zero `c* ∈ (2/3, 4/3)` -/

/-- For `0 < c ≤ 2/3`, the orbit remains in `{y ≤ 1}` and hence `dispFun c < 0`. -/
theorem dispFun_neg_of_le_two_thirds {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 2 / 3) :
    dispFun c < 0 := by
  have hc : c ∈ Ioo (0 : ℝ) (4 / 3) := ⟨hc0, by linarith⟩
  have hyPlus_le : yPlus c ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hmono := strictMonoOn_U_Icc_zero_two (by norm_num : (1 : ℝ) ∈ Icc 0 2)
      ⟨le_of_lt (yPlus_mem_Ioo hc).1, le_of_lt (yPlus_mem_Ioo hc).2⟩ hlt
    rw [U_one, U_yPlus hc] at hmono
    linarith
  have hpos : 0 < ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (1 - yTrig c θ) / omega c θ := by
    apply intervalIntegral.integral_pos (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2)
    · exact ((continuous_const.sub (continuous_yTrig_theta c)).div (continuous_omega_theta c)
        fun θ => ne_of_gt (omega_pos hc θ)).continuousOn
    · intro θ _
      have hy := (yTrig_mem_Icc hc θ).2
      exact div_nonneg (by linarith) (le_of_lt (omega_pos hc θ))
    · refine ⟨-Real.pi / 2, ⟨le_refl _, by linarith [Real.pi_pos]⟩, ?_⟩
      have hy : yTrig c (-Real.pi / 2) = yMinus c := by
        rw [yTrig_def, neg_div, Real.sin_neg, Real.sin_pi_div_two, yMid_def, yRad_def]; ring
      rw [hy]
      exact div_pos (by linarith [(yMinus_mem_Ioo hc).2]) (omega_pos hc (-Real.pi / 2))
  have hsplit : (fun θ => (1 - yTrig c θ) / omega c θ) =
      fun θ => (yTrig c θ) ^ 0 / omega c θ - (yTrig c θ) ^ 1 / omega c θ := by
    ext θ; ring
  rw [hsplit, intervalIntegral.integral_sub (intervalIntegrable_Jint hc 0)
    (intervalIntegrable_Jint hc 1), ← Jint_def 0 c, ← Jint_def 1 c] at hpos
  rw [dispFun_def]
  linarith

private theorem one_sub_sq_div_two_le_cos_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x - Real.sin x) x := by
    intro x
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).div_const 2
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub hp
      have hv : (0 : ℝ) - (2 : ℕ) * x ^ (2 - 1) / 2 = -x := by ring
      rwa [hv] at hsub
    have h := h1.sub h2
    have hv : -Real.sin x - -x = x - Real.sin x := by ring
    rwa [hv] at h
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub
        (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg_deriv x).deriv]
      linarith [Real.sin_le (le_of_lt hx)]
  have h0 : g 0 ≤ g t := hg_mono (le_refl 0) ht ht
  dsimp only [g] at h0
  rw [Real.cos_zero] at h0
  linarith

/-- Near the homoclinic level `c = 4/3`, the displacement function becomes strictly positive. -/
theorem exists_dispFun_pos : ∃ c ∈ Ioo (2 / 3 : ℝ) (4 / 3), 0 < dispFun c := by
  set δ := Real.exp (-20 * Real.pi)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp20 : (8 : ℝ) < Real.exp (20 * Real.pi) := by
    have := Real.add_one_le_exp (20 * Real.pi)
    linarith
  have hδ_lt : δ < 1 / 8 := by
    have hinv : δ = (Real.exp (20 * Real.pi))⁻¹ := by
      dsimp only [δ]; rw [show -20 * Real.pi = -(20 * Real.pi) by ring, Real.exp_neg]
    rw [hinv, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  set c := (4 : ℝ) / 3 - δ ^ 2 / 2 with hc_def
  have hc_Ioo23 : c ∈ Ioo (2 / 3 : ℝ) (4 / 3) := by
    constructor <;> nlinarith [hc_def]
  have hc : c ∈ Ioo (0 : ℝ) (4 / 3) := ⟨by linarith [hc_Ioo23.1], hc_Ioo23.2⟩
  refine ⟨c, hc_Ioo23, ?_⟩
  have hyPlus_gt : 2 - δ < yPlus c := by
    have hU : U (2 - δ) < U (yPlus c) := by
      rw [U_yPlus hc, U_def]
      nlinarith [hc_def, sq_pos_of_pos hδ_pos]
    by_contra hle
    push Not at hle
    have hmono := strictMonoOn_U_Icc_zero_two.monotoneOn
      ⟨le_of_lt (yPlus_mem_Ioo hc).1, le_of_lt (yPlus_mem_Ioo hc).2⟩
      ⟨by linarith, by linarith⟩ hle
    linarith
  have hyThree_lt : yThree c < 2 + δ := by
    have hU : U (2 + δ) < U (yThree c) := by
      rw [U_yThree hc, U_def]
      nlinarith [hc_def, sq_pos_of_pos hδ_pos]
    by_contra hle
    push Not at hle
    have hanti := strictAntiOn_U_Ici_two.antitoneOn
      (by linarith : (2 : ℝ) ≤ 2 + δ) (le_of_lt (yThree_mem_Ioo hc).1) hle
    linarith
  let f : ℝ → ℝ := fun θ => (yTrig c θ - 1) / omega c θ
  have hf_cont : Continuous f :=
    ((continuous_yTrig_theta c).sub continuous_const).div (continuous_omega_theta c) fun θ =>
      ne_of_gt (omega_pos hc θ)
  have hdisp_int : Jint 1 c - Jint 0 c = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ := by
    rw [Jint_def 1 c, Jint_def 0 c, ← intervalIntegral.integral_sub
      (intervalIntegrable_Jint hc 1) (intervalIntegrable_Jint hc 0)]
    congr 1; ext θ; dsimp only [f]; ring
  set θ₀ := Real.pi / 2 - 1 / 2 with hθ₀_def
  have hθ₀_ge : -Real.pi / 2 ≤ θ₀ := by linarith [hθ₀_def]
  have hθ₀_le : θ₀ ≤ Real.pi / 2 := by linarith [hθ₀_def]
  have hsplit : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ =
      (∫ θ in (-Real.pi / 2)..θ₀, f θ) + ∫ θ in θ₀..(Real.pi / 2), f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hlow_left : -4 * Real.pi ≤ ∫ θ in (-Real.pi / 2)..θ₀, f θ := by
    have hle_pt : ∀ θ : ℝ, (-4 : ℝ) ≤ f θ := by
      intro θ
      dsimp only [f]
      by_cases hy1 : 1 ≤ yTrig c θ
      · have : 0 ≤ (yTrig c θ - 1) / omega c θ :=
          div_nonneg (by linarith) (le_of_lt (omega_pos hc θ))
        linarith
      · push Not at hy1
        have hy_gt : -1 < yTrig c θ := lt_of_lt_of_le (yMinus_mem_Ioo hc).1 (yTrig_mem_Icc hc θ).1
        have hom_sq : (1 / 4 : ℝ) < omegaSq c θ := by
          rw [omegaSq_def]
          linarith [(yThree_mem_Ioo hc).1]
        have hom_gt : (1 / 2 : ℝ) < omega c θ := by
          rw [omega_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        rw [le_div_iff₀ (omega_pos hc θ)]
        nlinarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hθ₀_ge
      intervalIntegrable_const (hf_cont.intervalIntegrable _ _) fun θ _ => hle_pt θ
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [hθ₀_def]
  set a := Real.sqrt (2 * δ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hlow_right : (1 / 2) * Real.log ((a + 1 / 2) / a) ≤
      ∫ θ in θ₀..(Real.pi / 2), f θ := by
    let g : ℝ → ℝ := fun θ => (1 / 2) / (a + (Real.pi / 2 - θ))
    have hg_pos_den : ∀ θ ∈ Icc θ₀ (Real.pi / 2), 0 < a + (Real.pi / 2 - θ) := fun θ hθ => by
      linarith [hθ.2]
    have hg_cont : ContinuousOn g (uIcc θ₀ (Real.pi / 2)) := by
      rw [uIcc_of_le hθ₀_le]
      refine continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
        fun θ hθ => ne_of_gt (hg_pos_den θ hθ)
    have hpt : ∀ θ ∈ Icc θ₀ (Real.pi / 2), g θ ≤ f θ := by
      intro θ hθ
      set φ := Real.pi / 2 - θ with hφ_def
      have hφ0 : 0 ≤ φ := by linarith [hφ_def, hθ.2]
      have hφ1 : φ ≤ 1 / 2 := by linarith [hφ_def, hθ₀_def, hθ.1]
      have hsin : Real.sin θ = Real.cos φ := by
        rw [show θ = Real.pi / 2 - φ by linarith [hφ_def], Real.sin_pi_div_two_sub]
      have h1sub : 1 - Real.sin θ ≤ φ ^ 2 / 2 := by
        rw [hsin]; linarith [one_sub_sq_div_two_le_cos_nonneg hφ0]
      have hrad_lt : yRad c < 3 / 2 := by
        rw [yRad_def]
        linarith [(yPlus_mem_Ioo hc).2, (yMinus_mem_Ioo hc).1]
      have hy_diff : yPlus c - yTrig c θ = yRad c * (1 - Real.sin θ) := by
        rw [yTrig_def, yMid_def, yRad_def]; ring
      have hy_diff_le : yPlus c - yTrig c θ ≤ φ ^ 2 := by
        rw [hy_diff]
        have h1nn : 0 ≤ 1 - Real.sin θ := by linarith [Real.sin_le_one θ]
        nlinarith [yRad_pos hc]
      have hnum : (1 / 2 : ℝ) ≤ yTrig c θ - 1 := by nlinarith
      have hom_sq_le : omegaSq c θ ≤ (a + φ) ^ 2 := by
        rw [omegaSq_def]
        have ha_sq : a ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
        have hy3_diff : yThree c - yTrig c θ ≤ 2 * δ + φ ^ 2 := by linarith
        nlinarith [ha_pos, hφ0, hy3_diff]
      have hom_le : omega c θ ≤ a + φ := by
        rw [omega_def, ← Real.sqrt_sq (by linarith : 0 ≤ a + φ)]
        exact Real.sqrt_le_sqrt hom_sq_le
      dsimp only [g, f]
      have hdiv1 : (1 / 2) / (a + φ) ≤ (1 / 2) / omega c θ :=
        div_le_div_of_nonneg_left (by norm_num) (omega_pos hc θ) hom_le
      have hdiv2 : (1 / 2) / omega c θ ≤ (yTrig c θ - 1) / omega c θ :=
        div_le_div_of_nonneg_right hnum (le_of_lt (omega_pos hc θ))
      exact le_trans hdiv1 hdiv2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hθ₀_le
      (hg_cont.intervalIntegrable) (hf_cont.intervalIntegrable _ _) hpt
    have hftc : ∫ θ in θ₀..(Real.pi / 2), g θ = (1 / 2) * Real.log ((a + 1 / 2) / a) := by
      let H : ℝ → ℝ := fun θ => -(1 / 2) * Real.log (a + (Real.pi / 2 - θ))
      have hH : ∀ θ ∈ uIcc θ₀ (Real.pi / 2), HasDerivAt H (g θ) θ := by
        intro θ hθ
        rw [uIcc_of_le hθ₀_le] at hθ
        have hlin : HasDerivAt (fun φ => a + (Real.pi / 2 - φ)) (-1) θ := by
          have h := (hasDerivAt_const θ a).add
            ((hasDerivAt_const θ (Real.pi / 2)).sub (hasDerivAt_id θ))
          have hv : (0 : ℝ) + (0 - 1) = -1 := by ring
          rwa [hv] at h
        have hlog := hlin.log (ne_of_gt (hg_pos_den θ hθ))
        have hm := hlog.const_mul (-(1 / 2 : ℝ))
        have hv : -(1 / 2 : ℝ) * (-1 / (a + (Real.pi / 2 - θ))) = g θ := by
          dsimp only [g]; ring
        rwa [hv] at hm
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hg_cont.intervalIntegrable]
      dsimp only [H, θ₀]
      have hsub1 : a + (Real.pi / 2 - Real.pi / 2) = a := by ring
      have hsub2 : a + (Real.pi / 2 - (Real.pi / 2 - 1 / 2)) = a + 1 / 2 := by ring
      rw [hsub1, hsub2, Real.log_div (by positivity) (ne_of_gt ha_pos)]
      ring
    linarith
  have hlog_gt : 4 * Real.pi < (1 / 2) * Real.log ((a + 1 / 2) / a) := by
    have hexp4 : (8 : ℝ) < Real.exp (4 * Real.pi) := by
      have := Real.add_one_le_exp (4 * Real.pi)
      linarith
    have hsq_lt : (2 * a * Real.exp (8 * Real.pi)) ^ 2 < 1 := by
      have ha_sq : a ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
      have h1 : (2 * a * Real.exp (8 * Real.pi)) ^ 2 =
          8 * δ * Real.exp (16 * Real.pi) := by
        have he : Real.exp (8 * Real.pi) ^ 2 = Real.exp (16 * Real.pi) := by
          rw [sq, ← Real.exp_add]; ring_nf
        nlinarith [ha_sq, he]
      rw [h1]
      have h2 : δ * Real.exp (16 * Real.pi) = (Real.exp (4 * Real.pi))⁻¹ := by
        dsimp only [δ]
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1; ring
      rw [mul_assoc, h2, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hexp4
    have hprod_lt : 2 * a * Real.exp (8 * Real.pi) < 1 := by
      nlinarith [Real.exp_pos (8 * Real.pi)]
    have harg_gt : Real.exp (8 * Real.pi) < (a + 1 / 2) / a := by
      rw [lt_div_iff₀ ha_pos]
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) harg_gt
    rw [Real.log_exp] at hlog
    linarith
  rw [dispFun_def, hdisp_int, hsplit]
  linarith

/-- Every zero of `dispFun` in `(0, 4/3)` lies in `(2/3, 4/3)`. -/
theorem dispFun_zero_mem_Ioo_two_thirds {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (h0 : dispFun c = 0) : c ∈ Ioo (2 / 3 : ℝ) (4 / 3) := by
  refine ⟨?_, hc.2⟩
  by_contra hle
  push Not at hle
  linarith [dispFun_neg_of_le_two_thirds hc.1 hle]

/-- Existence and uniqueness of the zero `c* ∈ (0, 4/3)` of the displacement function. -/
theorem existsUnique_dispFun_eq_zero : ∃! c ∈ Ioo (0 : ℝ) (4 / 3), dispFun c = 0 := by
  obtain ⟨c₁, hc₁, hpos⟩ := exists_dispFun_pos
  have hneg : dispFun (2 / 3) < 0 := dispFun_neg_of_le_two_thirds (by norm_num) (le_refl _)
  have hsub : Icc (2 / 3 : ℝ) c₁ ⊆ Ioo (0 : ℝ) (4 / 3) := fun x hx =>
    ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hc₁.2⟩
  obtain ⟨cStar, hcStar_Icc, hzero⟩ := intermediate_value_Icc (le_of_lt hc₁.1)
    (continuousOn_dispFun.mono hsub) ⟨le_of_lt hneg, le_of_lt hpos⟩
  refine ⟨cStar, ⟨hsub hcStar_Icc, hzero⟩, ?_⟩
  intro c ⟨hc, hc0⟩
  exact strictMonoOn_dispFun.injOn hc (hsub hcStar_Icc) (hc0.trans hzero.symm)

end

end

end Papers.arxiv_2209_06986
