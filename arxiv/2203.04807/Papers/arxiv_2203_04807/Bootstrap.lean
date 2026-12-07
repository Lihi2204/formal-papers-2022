module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LpEstimate

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2203_04807.LpIdentity

/-!
# Bootstrap A Priori Estimates and Characteristic Triangle Bounds (Section 3.1)

This module formalizes Section 3.1 of Yuusuke Sugiyama, *"Formation of singularities for a family
of 1D quasilinear wave equations"* (`arXiv:2203.04807`), establishing small-data bootstrap
estimates on any finite interval `[0, T']` (`0 < T' ≤ T_b`) prior to blow-up:

* `bootstrapC1`, `bootstrapC2`, `bootstrapC3`, `bootstrapC4`, `blowupSigmaSq`,
  `blowupTimeBound`: explicit $\varepsilon$-independent constants of Sections 3.1–3.2.
* `exists_waveSpeed_bounds_near_zero`, `exists_eps_waveSpeed_bounds`: wave-speed and derivative
  bounds (eqs. (3.5)–(3.6)) in a neighborhood of `u = 0`.
* `riemannLpEnergy_zero_le_scaled`, `exists_eps_riemannLpEnergy_bootstrap`: initial energy
  scaling and $L^{2/\lambda}$ energy bootstrap bound (eq. (3.7)).
* `exists_eps_charTriangle_lp_bound`: characteristic triangle $\triangle_\varepsilon$ estimate
  (eq. (3.9)).
* `intervalIntegral_abs_le_rpow`: Hölder/Jensen inequality on compact intervals $[a, b]$.
* `bootstrap_step_tight_of_rough`, `bootstrap_bounds_on_Icc`: full continuity bootstrap argument
  proving eqs. (3.1)–(3.2), (3.5)–(3.7), and spatial
  Lipschitz wave speed on `[0, T']`.

## Formalization Notes

- In Section 3.1 (line 574 of `main.tex`), passing from line 573 to eq. (3.10)
  drops the factor $2^{2-\lambda} \le 4$ ($\lambda \in (0, 1]$); `bootstrapC1` includes the factor
  $4$ so eq. (3.2) holds unconditionally.
- In Section 3.1 (line 590 of `main.tex`), the integral representation along characteristics writes
  $x_-(s)$ instead of $x_+(s)$ for the characteristic along which
  $\frac{d}{ds} u(s, x_+(s)) = R(s, x_+(s))$; `bootstrap_step_tight_of_rough` integrates along the
  forward `+`-characteristic `xPlus`.
- In Section 3.2 (lines 621 and 625 of `main.tex`), $C^*_3$ omits the factor $2^{-(\lambda+7)/2}$
  coming from $\frac{1}{4}(c_1/2)(2c_0)^{-(\lambda+1)/2}$; `bootstrapC3` incorporates this exact
  factor so the differential inequality in Section 3.2 holds unconditionally. For the perturbation
  coefficient, $\frac{2-\lambda}{4}(2 c_1)(c_0/2)^{(\lambda-3)/2} =
  2^{(1-\lambda)/2}(2-\lambda) c_1 c_0^{(\lambda-3)/2}$ with $2^{(1-\lambda)/2} \le \sqrt{2} <
  2 \le 8$ for $\lambda \in (0, 1]$, so eq. (3.13)'s factor $2$ is already valid and `bootstrapC4`
  uses the conservative bound $8$ (matching $2^{(3-\lambda)/2} \le 4$).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. Bootstrap and Riccati comparison constants (Sections 3.1–3.2) -/

section Constants

/-- Bootstrap constant `C^*_1` controlling `‖R(t)‖_{L^∞}` and `‖u(t)‖_{L^∞}` (eq. (3.2) /
Section 3.1, with factor `4 ≥ 2^{2 - λ}` for `λ ∈ (0, 1]`). -/
def bootstrapC1 (c₀ c₁ lam I_φ : ℝ) : ℝ :=
  4 * (c₁ / c₀) * ((2 / c₀) * (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1)) ^ lam

/-- Bootstrap energy constant `C^*_2 = 2^{(4 + λ)/λ} c_0^{2/λ}` (eq. (3.7)). -/
def bootstrapC2 (c₀ lam : ℝ) : ℝ :=
  2 ^ ((4 + lam) / lam) * c₀ ^ (2 / lam)

/-- Riccati quadratic coefficient `C^*_3 = λ c_1 c_0^{-(λ + 1)/2} / 2^{(λ + 7)/2}` (Section 3.2). -/
def bootstrapC3 (c₀ c₁ lam : ℝ) : ℝ :=
  lam * c₁ * c₀ ^ (-(lam + 1) / 2) / 2 ^ ((lam + 7) / 2)

/-- Riccati perturbation coefficient `C^*_4 = 8 (2 - λ) c_1 c_0^{(λ - 3)/2} (C^*_1)^2`
(Section 3.2, with conservative factor `8 ≥ 2^{(1 - λ)/2}`). -/
def bootstrapC4 (c₀ c₁ lam I_φ : ℝ) : ℝ :=
  8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) * (bootstrapC1 c₀ c₁ lam I_φ) ^ 2

/-- Initial Riccati lower bound `σ^2 = 2^{(λ - 1)/2} c_0^{(λ + 1)/2} (-φ'(0))` (Section 3.2). -/
def blowupSigmaSq (c₀ lam dφ₀ : ℝ) : ℝ :=
  2 ^ ((lam - 1) / 2) * c₀ ^ ((lam + 1) / 2) * (-dφ₀)

/-- Finite lifespan upper bound `T_b = 2 / (C^*_3 σ^2)` (Section 3.2). -/
def blowupTimeBound (c₀ c₁ lam dφ₀ : ℝ) : ℝ :=
  2 / (bootstrapC3 c₀ c₁ lam * blowupSigmaSq c₀ lam dφ₀)

lemma bootstrapC3_def (c₀ c₁ lam : ℝ) :
    bootstrapC3 c₀ c₁ lam = lam * c₁ * c₀ ^ (-(lam + 1) / 2) / 2 ^ ((lam + 7) / 2) := by rfl

lemma bootstrapC4_def (c₀ c₁ lam I_φ : ℝ) :
    bootstrapC4 c₀ c₁ lam I_φ =
      8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) * (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 := by rfl

lemma blowupTimeBound_def (c₀ c₁ lam dφ₀ : ℝ) :
    blowupTimeBound c₀ c₁ lam dφ₀ =
      2 / (bootstrapC3 c₀ c₁ lam * blowupSigmaSq c₀ lam dφ₀) := by rfl

/-- Pointwise quadratic-coefficient lower bound for the Riccati differential inequality
along forward `+`-characteristics (Section 3.2). -/
lemma bootstrapC3_le_weighted {c₀ c₁ lam c_val c'_val : ℝ}
    (hlam0 : 0 < lam) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc_pos : 0 < c_val) (hc_hi : c_val ≤ 2 * c₀) (hc'_lo : c₁ / 2 ≤ c'_val) :
    bootstrapC3 c₀ c₁ lam ≤ lam * c'_val * c_val ^ (-(lam + 1) / 2) / 4 := by
  have hpow_ge : (2 * c₀) ^ (-(lam + 1) / 2) ≤ c_val ^ (-(lam + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_hi (by linarith)
  have h2c0_eq : (2 * c₀) ^ (-(lam + 1) / 2) = 2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2) :=
    Real.mul_rpow (by norm_num) hc₀.le
  have h2_div : (2 : ℝ) ^ (-(lam + 1) / 2) / 8 = 1 / 2 ^ ((lam + 7) / 2) := by
    rw [div_eq_mul_inv, one_div, ← Real.rpow_neg (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  calc bootstrapC3 c₀ c₁ lam
      = lam * c₁ * c₀ ^ (-(lam + 1) / 2) * (1 / 2 ^ ((lam + 7) / 2)) := by
        dsimp [bootstrapC3]; ring
    _ = lam * (c₁ / 2) * (2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2)) / 4 := by
        rw [← h2_div]; ring
    _ = lam * (c₁ / 2) * (2 * c₀) ^ (-(lam + 1) / 2) / 4 := by rw [h2c0_eq]
    _ ≤ lam * c'_val * c_val ^ (-(lam + 1) / 2) / 4 := by
        gcongr
        have : 0 ≤ c'_val := by linarith
        positivity

/-- Pointwise perturbation-coefficient upper bound for the Riccati differential inequality
along forward `+`-characteristics (Section 3.2). -/
lemma weighted_le_bootstrapC4 {c₀ c₁ lam I_φ c_val c'_val R_sq bound_sq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hI : 0 ≤ I_φ)
    (hc_lo : c₀ / 2 ≤ c_val) (hc'_hi : c'_val ≤ 2 * c₁)
    (hR_nn : 0 ≤ R_sq) (hbound_nn : 0 ≤ bound_sq)
    (hR_le : R_sq ≤ (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * bound_sq) :
    c'_val * c_val ^ ((lam - 3) / 2) / 4 * ((2 - lam) * R_sq) ≤
      bootstrapC4 c₀ c₁ lam I_φ * bound_sq := by
  have hC1_pos : 0 < bootstrapC1 c₀ c₁ lam I_φ := by dsimp [bootstrapC1]; positivity
  have h2lam : 0 < 2 - lam := by linarith
  have hval_pos : 0 < c_val := lt_of_lt_of_le (half_pos hc₀) hc_lo
  have hRHS_nn : 0 ≤ bootstrapC4 c₀ c₁ lam I_φ * bound_sq := by
    have : 0 ≤ bootstrapC4 c₀ c₁ lam I_φ := by dsimp [bootstrapC4]; positivity
    exact mul_nonneg this hbound_nn
  by_cases hc'_nn : 0 ≤ c'_val
  · have hc₀2 : (c₀ / 2) ^ ((lam - 3) / 2) = c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
      congr 1
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hpow_le : c_val ^ ((lam - 3) / 2) ≤ (c₀ / 2) ^ ((lam - 3) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hc_lo (by linarith)
    have h2pow_le : (2 : ℝ) ^ ((3 - lam) / 2) ≤ 4 := by
      calc (2 : ℝ) ^ ((3 - lam) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hcoeff : c'_val * c_val ^ ((lam - 3) / 2) / 4 * (2 - lam) ≤
        8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by
      calc c'_val * c_val ^ ((lam - 3) / 2) / 4 * (2 - lam)
          = ((2 - lam) / 4) * c'_val * c_val ^ ((lam - 3) / 2) := by ring
        _ ≤ ((2 - lam) / 4) * (2 * c₁) * (c₀ / 2) ^ ((lam - 3) / 2) := by gcongr
        _ = ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2)) := by
            rw [hc₀2]; ring
        _ ≤ ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 4) := by gcongr
        _ = 2 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by ring
        _ ≤ 8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by gcongr; norm_num
    calc c'_val * c_val ^ ((lam - 3) / 2) / 4 * ((2 - lam) * R_sq)
        = (c'_val * c_val ^ ((lam - 3) / 2) / 4 * (2 - lam)) * R_sq := by ring
      _ ≤ (8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2)) *
            ((bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * bound_sq) := by gcongr
      _ = bootstrapC4 c₀ c₁ lam I_φ * bound_sq := by dsimp [bootstrapC4]; ring
  · have hle0 : c'_val * c_val ^ ((lam - 3) / 2) / 4 * ((2 - lam) * R_sq) ≤ 0 := by
      have hc'_le : c'_val ≤ 0 := (not_le.mp hc'_nn).le
      have h1 : c'_val * c_val ^ ((lam - 3) / 2) / 4 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc'_le (Real.rpow_nonneg hval_pos.le _)) (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg h1 (mul_nonneg h2lam.le hR_nn)
    exact hle0.trans hRHS_nn

lemma blowupTimeBound_eq_two_div_sq {c₀ c₁ lam dφ₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam0 : 0 < lam) :
    blowupTimeBound c₀ c₁ lam dφ₀ =
      2 / ((Real.sqrt (bootstrapC3 c₀ c₁ lam)) ^ 2 * blowupSigmaSq c₀ lam dφ₀) := by
  have hC3_pos : 0 < bootstrapC3 c₀ c₁ lam := by dsimp [bootstrapC3]; positivity
  dsimp [blowupTimeBound]
  rw [Real.sq_sqrt hC3_pos.le]

/-- Monotonicity comparison for the initial blow-up amplitude `blowupSigmaSq` (Section 3.2). -/
lemma blowupSigmaSq_le_weighted {c₀ lam dφ₀ c_val : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hdφ₀ : dφ₀ < 0)
    (hc_lo : c₀ / 2 ≤ c_val) :
    blowupSigmaSq c₀ lam dφ₀ ≤ 2 * c_val ^ ((lam + 1) / 2) * (-dφ₀) := by
  have hpow_lo : (c₀ / 2) ^ ((lam + 1) / 2) ≤ c_val ^ ((lam + 1) / 2) :=
    Real.rpow_le_rpow (by positivity) hc_lo (by positivity)
  have hc02_eq : (c₀ / 2) ^ ((lam + 1) / 2) =
      c₀ ^ ((lam + 1) / 2) * 2 ^ (-(lam + 1) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
    congr 1
    rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h2pow_le : (2 : ℝ) ^ ((lam - 1) / 2) ≤ 2 ^ ((1 - lam) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hneg_dφ : 0 < -dφ₀ := by linarith
  calc blowupSigmaSq c₀ lam dφ₀
      = 2 ^ ((lam - 1) / 2) * c₀ ^ ((lam + 1) / 2) * (-dφ₀) := by dsimp [blowupSigmaSq]
    _ ≤ 2 ^ ((1 - lam) / 2) * c₀ ^ ((lam + 1) / 2) * (-dφ₀) := by gcongr
    _ = 2 * (c₀ ^ ((lam + 1) / 2) * 2 ^ (-(lam + 1) / 2)) * (-dφ₀) := by
        have h2 : (2 : ℝ) ^ ((1 - lam) / 2) = 2 * 2 ^ (-(lam + 1) / 2) := by
          conv_lhs => rw [show (1 - lam) / 2 = 1 + -(lam + 1) / 2 by ring]
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
        rw [h2]; ring
    _ = 2 * (c₀ / 2) ^ ((lam + 1) / 2) * (-dφ₀) := by rw [hc02_eq]
    _ ≤ 2 * c_val ^ ((lam + 1) / 2) * (-dφ₀) := by gcongr

lemma bootstrapC1_pos {c₀ c₁ lam I_φ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hI : 0 ≤ I_φ) :
    0 < bootstrapC1 c₀ c₁ lam I_φ := by
  dsimp [bootstrapC1]
  have h1 : 0 < 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1 := by
    have : 0 ≤ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ := by positivity
    linarith
  have h2 : 0 < ((2 / c₀) * (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1)) ^ lam :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

lemma bootstrapC2_pos {c₀ lam : ℝ} (hc₀ : 0 < c₀) :
    0 < bootstrapC2 c₀ lam := by
  dsimp [bootstrapC2]; positivity

lemma bootstrapC3_pos {c₀ c₁ lam : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam0 : 0 < lam) :
    0 < bootstrapC3 c₀ c₁ lam := by
  dsimp [bootstrapC3]; positivity

lemma bootstrapC4_pos {c₀ c₁ lam I_φ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam1 : lam ≤ 1) (hI : 0 ≤ I_φ) :
    0 < bootstrapC4 c₀ c₁ lam I_φ := by
  dsimp [bootstrapC4]
  have h2lam : 0 < 2 - lam := by linarith
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  positivity

lemma blowupSigmaSq_pos {c₀ lam dφ₀ : ℝ} (hc₀ : 0 < c₀) (hdφ₀ : dφ₀ < 0) :
    0 < blowupSigmaSq c₀ lam dφ₀ := by
  dsimp [blowupSigmaSq]
  have hneg : 0 < -dφ₀ := by linarith
  positivity

lemma blowupTimeBound_pos {c₀ c₁ lam dφ₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam0 : 0 < lam) (hdφ₀ : dφ₀ < 0) :
    0 < blowupTimeBound c₀ c₁ lam dφ₀ := by
  dsimp [blowupTimeBound]
  have h3 : 0 < bootstrapC3 c₀ c₁ lam := bootstrapC3_pos hc₀ hc₁ hlam0
  have hs : 0 < blowupSigmaSq c₀ lam dφ₀ := blowupSigmaSq_pos hc₀ hdφ₀
  positivity

end Constants

/-! ### 2. Wave-speed neighborhood bounds (eqs. (3.5)–(3.6)) -/

section WaveSpeedBounds

/-- Local bounds `(1/2) c_0 ≤ c(θ) ≤ 2 c_0` and `(1/2) c_1 ≤ c'(θ) ≤ 2 c_1` near `θ = 0` when
`c` is `C^1` at `0` with `c(0) = c_0 > 0` and `c'(0) = c_1 > 0` (eqs. (3.5)–(3.6)). -/
lemma exists_waveSpeed_bounds_near_zero {c : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, |θ| ≤ δ →
      (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁ ∧
      |deriv c θ / c θ| ≤ 4 * c₁ / c₀ := by
  have hc_cont : ContinuousAt c 0 := hc.continuousAt
  have hc'_cont : ContinuousAt (deriv c) 0 := by
    simpa only [derivWithin_univ] using (hc.derivWithin (m := 0) le_rfl).continuousAt
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc_cont (c₀ / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hc'_cont (c₁ / 2) (by linarith)
  refine ⟨min (δ₁ / 2) (δ₂ / 2), by positivity, fun θ hθ ↦ ?_⟩
  have hθ₁ : dist θ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero]
    exact hθ.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hθ₂ : dist θ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero]
    exact hθ.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hc_close : |c θ - c₀| < c₀ / 2 := by
    simpa only [Real.dist_eq, hc0] using h1 hθ₁
  have hc'_close : |deriv c θ - c₁| < c₁ / 2 := by
    simpa only [Real.dist_eq, hc'0] using h2 hθ₂
  rw [abs_lt] at hc_close hc'_close
  have hc_lo : (1 / 2) * c₀ ≤ c θ := by linarith
  have hc_hi : c θ ≤ 2 * c₀ := by linarith
  have hc'_lo : (1 / 2) * c₁ ≤ deriv c θ := by linarith
  have hc'_hi : deriv c θ ≤ 2 * c₁ := by linarith
  have hc_pos : 0 < c θ := by linarith
  have hc'_nn : 0 ≤ deriv c θ := by linarith
  have hdiv : |deriv c θ / c θ| ≤ 4 * c₁ / c₀ := by
    rw [abs_div, abs_of_nonneg hc'_nn, abs_of_pos hc_pos, div_le_div_iff₀ hc_pos hc₀]
    nlinarith
  exact ⟨hc_lo, hc_hi, hc'_lo, hc'_hi, hdiv⟩

/-- Small-`ε` threshold `ε₁ > 0` converting `|u(t, x)| ≤ A_u ε^λ` into the wave-speed and
wave-speed-derivative bounds (3.5)–(3.6). -/
lemma exists_eps_waveSpeed_bounds {c : ℝ → ℝ} {c₀ c₁ lam A_u : ℝ}
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam0 : 0 < lam) (hAu : 0 ≤ A_u) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ∀ {ε θ : ℝ}, 0 < ε → ε ≤ ε₁ → |θ| ≤ A_u * ε ^ lam →
      (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁ ∧
      |deriv c θ / c θ| ≤ 4 * c₁ / c₀ := by
  obtain ⟨δ, hδ, hbounds⟩ := exists_waveSpeed_bounds_near_zero hc hc0 hc'0 hc₀ hc₁
  let B : ℝ := A_u + 1
  have hB : 0 < B := by linarith
  let ε₁ : ℝ := min 1 ((δ / B) ^ (1 / lam))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hδ hB) _)
  refine ⟨ε₁, hε₁_pos, min_le_left _ _, fun {ε θ} hε hε_le hθ ↦ ?_⟩
  have hε_pow : ε ^ lam ≤ δ / B := by
    calc ε ^ lam ≤ ((δ / B) ^ (1 / lam)) ^ lam :=
          Real.rpow_le_rpow hε.le (hε_le.trans (min_le_right _ _)) hlam0.le
      _ = δ / B := by
          rw [← Real.rpow_mul (div_pos hδ hB).le, one_div_mul_cancel hlam0.ne', Real.rpow_one]
  have hθ_le : |θ| ≤ δ := by
    calc |θ| ≤ A_u * ε ^ lam := hθ
      _ ≤ B * (δ / B) :=
          mul_le_mul (by dsimp [B]; linarith) hε_pow (Real.rpow_nonneg hε.le _) hB.le
      _ = δ := mul_div_cancel₀ _ hB.ne'
  exact hbounds θ hθ_le

end WaveSpeedBounds

/-! ### 3. Initial energy scaling and $L^{2/\lambda}$ energy bootstrap bound (eq. (3.7)) -/

section EnergyBootstrap

/-- Initial $L^{2/\lambda}$ energy scaling for scaled initial data `u_0(x) = ε φ(x / ε)`,
`u_1(x) = -c(u_0(x)) ∂_x u_0(x)`:
`riemannLpEnergy c u (2 / λ) 0 ≤ 2^{4/λ} c_0^{2/λ} (∫ y, |φ'(y)|^{2/λ}) ε`. -/
lemma riemannLpEnergy_zero_le_scaled {c φ : ℝ → ℝ} {c₀ lam ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ)
    (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hc_bound : ∀ x : ℝ, 0 ≤ c (u 0 x) ∧ c (u 0 x) ≤ 2 * c₀) :
    riemannLpEnergy c u (2 / lam) 0 ≤
      2 ^ (4 / lam) * c₀ ^ (2 / lam) * (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) * ε := by
  have hp0 : 0 < 2 / lam := by positivity
  have hconst : (4 * c₀) ^ (2 / lam) = 2 ^ (4 / lam) * c₀ ^ (2 / lam) := by
    rw [Real.mul_rpow (by norm_num) hc₀.le]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpt : ∀ x : ℝ,
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam) ≤
        2 ^ (4 / lam) * c₀ ^ (2 / lam) * |deriv φ (x / ε)| ^ (2 / lam) := by
    intro x
    have hR0 : riemannR c u 0 x = 0 := riemannR_zero_of_hasScaledInitData hinit x
    have hS0 : riemannS c u 0 x = -2 * c (ε * φ (x / ε)) * deriv φ (x / ε) :=
      riemannS_zero_of_hasScaledInitData hinit hε (hφ_diff (x / ε))
    have hc_u : 0 ≤ c (ε * φ (x / ε)) ∧ c (ε * φ (x / ε)) ≤ 2 * c₀ := by
      simpa only [((hasScaledInitData_iff c φ ε u).mp hinit x).1] using hc_bound x
    have hS_abs : |riemannS c u 0 x| ≤ (4 * c₀) * |deriv φ (x / ε)| := by
      rw [hS0, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hc_u.1]
      calc 2 * c (ε * φ (x / ε)) * |deriv φ (x / ε)|
          ≤ 2 * (2 * c₀) * |deriv φ (x / ε)| := by gcongr; exact hc_u.2
        _ = 4 * c₀ * |deriv φ (x / ε)| := by ring
    rw [hR0, abs_zero, Real.zero_rpow hp0.ne', zero_add]
    calc |riemannS c u 0 x| ^ (2 / lam)
        ≤ (4 * c₀ * |deriv φ (x / ε)|) ^ (2 / lam) :=
          Real.rpow_le_rpow (abs_nonneg _) hS_abs hp0.le
      _ = (4 * c₀) ^ (2 / lam) * |deriv φ (x / ε)| ^ (2 / lam) :=
          Real.mul_rpow (by positivity) (abs_nonneg _)
      _ = 2 ^ (4 / lam) * c₀ ^ (2 / lam) * |deriv φ (x / ε)| ^ (2 / lam) := by rw [hconst]
  have hscaled_int :
      (∫ x : ℝ, |deriv φ (x / ε)| ^ (2 / lam)) = ε * ∫ y : ℝ, |deriv φ y| ^ (2 / lam) := by
    rw [Measure.integral_comp_div (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) ε,
      abs_of_pos hε, smul_eq_mul]
  have hscaled_integrable :
      Integrable (fun x : ℝ ↦ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * |deriv φ (x / ε)| ^ (2 / lam))
        volume :=
    (hφ_int.comp_div hε.ne').const_mul _
  calc riemannLpEnergy c u (2 / lam) 0
      ≤ ∫ x : ℝ, 2 ^ (4 / lam) * c₀ ^ (2 / lam) * |deriv φ (x / ε)| ^ (2 / lam) :=
        riemannLpEnergy_le_integral_of_le hscaled_integrable hpt
    _ = 2 ^ (4 / lam) * c₀ ^ (2 / lam) * ∫ x : ℝ, |deriv φ (x / ε)| ^ (2 / lam) :=
        integral_const_mul _ _
    _ = 2 ^ (4 / lam) * c₀ ^ (2 / lam) * (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) * ε := by
        rw [hscaled_int]; ring

/-- Energy bootstrap step (eq. (3.7)): under the rough `R`-bound
`|R| ≤ 2 C^*_1 T_b^{1 - λ} ε^λ` and wave-speed bounds (3.5)–(3.6), for sufficiently small `ε > 0`,
`riemannLpEnergy c u (2 / λ) t ≤ C^*_2 I_φ ε` for all `t ∈ [0, T']` (`T' ≤ T_b`). -/
lemma exists_eps_riemannLpEnergy_bootstrap {c₀ c₁ lam T_b I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hI : 0 ≤ I_φ) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ 1 ∧
      ∀ {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' t ε : ℝ},
        0 < ε → ε ≤ ε₂ → t ∈ Icc 0 T' → T' ≤ T_b →
        IsClassicalWaveSol c lam (Icc 0 T') u →
        (∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0) →
        HasScaledInitData c φ ε u →
        Differentiable ℝ φ →
        Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume →
        (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ →
        (∀ s ∈ Icc 0 T', ∀ x : ℝ,
          (1 / 2) * c₀ ≤ c (u s x) ∧ c (u s x) ≤ 2 * c₀ ∧
          |deriv c (u s x) / c (u s x)| ≤ 4 * c₁ / c₀) →
        (∀ s ∈ Icc 0 T', ∀ x : ℝ,
          |riemannR c u s x| ≤ 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) →
        riemannLpEnergy c u (2 / lam) t ≤ bootstrapC2 c₀ lam * I_φ * ε := by
  let K : ℝ := (2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
    (4 * c₁ / c₀) * T_b + 1
  have h2lam : 0 < 2 - lam := by linarith
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  have hK : 0 < K := by dsimp [K]; positivity
  let ε₂ : ℝ := min 1 ((Real.log 2 / K) ^ (1 / lam))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε₂_pos : 0 < ε₂ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hlog2 hK) _)
  refine ⟨ε₂, hε₂_pos, min_le_left _ _,
    fun {c φ u T' t ε} hε hε_le ht hTb_le hsol hsupp hinit hφ_diff hφ_int hI_le hc_bdd hR_bdd ↦ ?_⟩
  have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hE_exp := riemannLpEnergy_le_exp_on_Icc_of_compactSupport hlam0 hlam1 hsol hsupp ht
    (M_R := 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam)
    (M_c := 4 * c₁ / c₀)
    (by positivity) (by positivity)
    (fun s hs x ↦ by linarith [(hc_bdd s (hsub_t hs) x).1])
    (fun s hs x ↦ hR_bdd s (hsub_t hs) x)
    (fun s hs x ↦ (hc_bdd s (hsub_t hs) x).2.2)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, ht.1.trans ht.2⟩
  have hE0 := riemannLpEnergy_zero_le_scaled hlam0 hc₀ hε hinit hφ_diff hφ_int
    (fun x ↦ ⟨by linarith [(hc_bdd 0 h0_mem x).1], (hc_bdd 0 h0_mem x).2.1⟩)
  have hE0' : riemannLpEnergy c u (2 / lam) 0 ≤ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε :=
    hE0.trans (by gcongr)
  have hexp_arg :
      (2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
        (4 * c₁ / c₀) * t ≤ Real.log 2 := by
    have hε_pow : ε ^ lam ≤ Real.log 2 / K := by
      calc ε ^ lam ≤ ((Real.log 2 / K) ^ (1 / lam)) ^ lam :=
            Real.rpow_le_rpow hε.le (hε_le.trans (min_le_right _ _)) hlam0.le
        _ = Real.log 2 / K := by
            rw [← Real.rpow_mul (div_pos hlog2 hK).le, one_div_mul_cancel hlam0.ne', Real.rpow_one]
    calc (2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
          (4 * c₁ / c₀) * t
        ≤ ((2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
            (4 * c₁ / c₀) * T_b) * ε ^ lam := by
          have ht_Tb : t ≤ T_b := ht.2.trans hTb_le
          have hnonneg :
              0 ≤ (2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
                (4 * c₁ / c₀) * ε ^ lam := by positivity
          calc (2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
                (4 * c₁ / c₀) * t
              = ((2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
                  (4 * c₁ / c₀) * ε ^ lam) * t := by ring
            _ ≤ ((2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
                  (4 * c₁ / c₀) * ε ^ lam) * T_b :=
                mul_le_mul_of_nonneg_left ht_Tb hnonneg
            _ = ((2 / lam) * (2 - lam) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)) *
                  (4 * c₁ / c₀) * T_b) * ε ^ lam := by ring
      _ ≤ K * (Real.log 2 / K) :=
          mul_le_mul (by dsimp [K]; linarith) hε_pow (Real.rpow_nonneg hε.le _) hK.le
      _ = Real.log 2 := mul_div_cancel₀ _ hK.ne'
  have hexp_le :
      Real.exp ((2 / lam) * (2 - lam) *
        (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
        (4 * c₁ / c₀) * t) ≤ 2 := by
    calc Real.exp _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp_arg
      _ = 2 := Real.exp_log (by norm_num)
  have hC2_eq : 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε * 2 = bootstrapC2 c₀ lam * I_φ * ε := by
    dsimp [bootstrapC2]
    have hpow : (2 : ℝ) ^ ((4 + lam) / lam) = 2 ^ (4 / lam) * 2 := by
      rw [show (4 + lam) / lam = 4 / lam + 1 by field_simp [hlam0.ne'],
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [hpow]; ring
  calc riemannLpEnergy c u (2 / lam) t
      ≤ riemannLpEnergy c u (2 / lam) 0 *
          Real.exp ((2 / lam) * (2 - lam) *
            (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
            (4 * c₁ / c₀) * t) := hE_exp
    _ ≤ (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε) * 2 :=
        mul_le_mul hE0' hexp_le (Real.exp_pos _).le (by positivity)
    _ = bootstrapC2 c₀ lam * I_φ * ε := hC2_eq

end EnergyBootstrap

/-! ### 4. Characteristic triangle `△_ε` bound (eq. (3.9)) -/

section CharacteristicTriangleBound

/-- Characteristic triangle `△_ε` $L^{2/\lambda}$ bound (eq. (3.9)):
under the rough bootstrap bounds on `[0, T']` (`T' ≤ T_b`), for sufficiently small `ε > 0`,
$$\int_{x_+(0)}^{x_+(t)} |R(t_+(y), y)|^{2/\lambda}\,dy +
  \int_{x_-(t)}^{x_-(0)} |S(t_-(y), y)|^{2/\lambda}\,dy \le
  (2^{4/\lambda} c_0^{2/\lambda} I_\phi + 1)\varepsilon.$$ -/
lemma exists_eps_charTriangle_lp_bound {c₀ c₁ lam T_b I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hI : 0 ≤ I_φ) :
    ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ 1 ∧
      ∀ {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {xPlus xMinus tPlus tMinus : ℝ → ℝ} {T' t ε : ℝ},
        0 < ε → ε ≤ ε₃ → t ∈ Icc 0 T' → T' ≤ T_b →
        IsClassicalWaveSol c lam (Icc 0 T') u →
        (∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0) →
        HasScaledInitData c φ ε u →
        Differentiable ℝ φ →
        Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume →
        (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ →
        (∀ s ∈ Icc 0 T', ∀ x : ℝ,
          (1 / 2) * c₀ ≤ c (u s x) ∧ c (u s x) ≤ 2 * c₀ ∧
          |deriv c (u s x) / c (u s x)| ≤ 4 * c₁ / c₀) →
        (∀ s ∈ Icc 0 T', ∀ x : ℝ,
          |riemannR c u s x| ≤ 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) →
        IsPlusChar c u 0 t xPlus →
        IsMinusChar c u 0 t xMinus →
        xPlus t = xMinus t →
        (∀ s ∈ Icc 0 t, xPlus 0 ≤ xPlus s ∧ xPlus s ≤ xMinus s ∧ xMinus s ≤ xMinus 0) →
        ContinuousOn tPlus (Icc (xPlus 0) (xPlus t)) →
        (∀ y ∈ Icc (xPlus 0) (xPlus t), tPlus y ∈ Icc 0 t) →
        (∀ s ∈ Icc 0 t, tPlus (xPlus s) = s) →
        ContinuousOn tMinus (Icc (xMinus t) (xMinus 0)) →
        (∀ y ∈ Icc (xMinus t) (xMinus 0), tMinus y ∈ Icc 0 t) →
        (∀ s ∈ Icc 0 t, tMinus (xMinus s) = s) →
        (∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam)) +
            (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) ≤
          (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε := by
  obtain ⟨ε₂, hε₂, hε₂1, hE_boot⟩ :=
    exists_eps_riemannLpEnergy_bootstrap hlam0 hlam1 hc₀ hc₁ hTb hI
  let L : ℝ := (16 / lam) * (c₁ / c₀) * bootstrapC1 c₀ c₁ lam I_φ *
    bootstrapC2 c₀ lam * T_b ^ (2 - lam) * I_φ + 1
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  have hC2 : 0 < bootstrapC2 c₀ lam := bootstrapC2_pos hc₀
  have hL : 0 < L := by dsimp [L]; positivity
  let ε₃ : ℝ := min ε₂ ((1 / L) ^ (1 / lam))
  have hε₃_pos : 0 < ε₃ := lt_min hε₂ (Real.rpow_pos_of_pos (one_div_pos.mpr hL) _)
  refine ⟨ε₃, hε₃_pos, (min_le_left _ _).trans hε₂1,
    fun {c φ u xPlus xMinus tPlus tMinus T' t ε} hε hε_le ht hTb_le hsol hsupp hinit hφ_diff
      hφ_int hI_le hc_bdd hR_bdd hxPlus hxMinus hmeet hx_order htPlus_cont htPlus_mem htPlus_inv
      htMinus_cont htMinus_mem htMinus_inv ↦ ?_⟩
  have hε_le₂ : ε ≤ ε₂ := hε_le.trans (min_le_left _ _)
  have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hid := charTriangle_lp_identity_on_Icc hlam0 hlam1 hsol ht
    (fun s hs y ↦ by linarith [(hc_bdd s (hsub_t hs) y).1])
    hxPlus hxMinus hmeet hx_order htPlus_cont htPlus_mem htPlus_inv
    htMinus_cont htMinus_mem htMinus_inv
  rw [hid]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hmeet, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero, add_zero]
    have h1 : 0 ≤ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ := by positivity
    positivity
  have hT'_pos : 0 < T' := ht_pos.trans_le ht.2
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, ht.1.trans ht.2⟩
  have hE0 := riemannLpEnergy_zero_le_scaled hlam0 hc₀ hε hinit hφ_diff hφ_int
    (fun x ↦ ⟨by linarith [(hc_bdd 0 h0_mem x).1], (hc_bdd 0 h0_mem x).2.1⟩)
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
    hM₀ s hs x (by linarith)
  have hinit_integrable :
      Integrable (fun y : ℝ ↦ |riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))
        volume := by
    have hcontOn : ContinuousOn
        (fun y : ℝ ↦ |riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam)) univ :=
      ((((continuousOn_riemannR_of_sol hsol).comp (continuousOn_const.prodMk continuousOn_id)
          fun y _ ↦ ⟨h0_mem, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
        (((continuousOn_riemannS_of_sol hsol).comp (continuousOn_const.prodMk continuousOn_id)
          fun y _ ↦ ⟨h0_mem, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
    have hcont : Continuous (fun y : ℝ ↦
        |riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam)) :=
      continuousOn_univ.mp hcontOn
    have hcs : HasCompactSupport (fun y : ℝ ↦
        |riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun y hy ↦
        abs_le.mp (by
          by_contra hgt; push Not at hgt
          obtain ⟨hR0, hS0⟩ := riemann_vanish_of_abs_ge hsol hM hT'_pos h0_mem hgt.le
          rw [Function.mem_support, hR0, hS0, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hy
          exact hy rfl)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hx1_le_x2 : xPlus 0 ≤ xMinus 0 :=
    (hx_order 0 (left_mem_Icc.mpr ht.1)).1.trans
      ((hx_order 0 (left_mem_Icc.mpr ht.1)).2.1.trans (hx_order 0 (left_mem_Icc.mpr ht.1)).2.2)
  have hterm1 :
      (1 / 2) * (∫ y in (xPlus 0)..(xMinus 0),
        (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) ≤
      2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε := by
    have hsub_int :
        (∫ y in (xPlus 0)..(xMinus 0),
          (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) ≤
        riemannLpEnergy c u (2 / lam) 0 :=
      intervalIntegral_rpow_sum_le_riemannLpEnergy hx1_le_x2 hinit_integrable
    have hE0_le : riemannLpEnergy c u (2 / lam) 0 ≤ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε :=
      hE0.trans (by gcongr)
    have hRHS_nn : 0 ≤ 2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ * ε := by positivity
    linarith [hsub_int.trans hE0_le]
  let rhs : ℝ → ℝ → ℝ := fun s y ↦
    (1 / lam) * (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
      riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
      (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))
  let C_pt : ℝ :=
    (8 / lam) * (c₁ / c₀) * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam)
  have hC_pt : 0 ≤ C_pt := by dsimp [C_pt]; positivity
  have hrhs_pt : ∀ s ∈ Icc 0 t, ∀ y : ℝ,
      rhs s y ≤ C_pt * (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) := by
    intro s hs y
    have h2 : 0 ≤ (1 / lam) * (1 / 2 - lam / 4) := by
      have : 0 ≤ 1 / 2 - lam / 4 := by linarith
      positivity
    have h3 := abs_mul_mul_sub_abs_rpow_sub_le (riemannR c u s y) (riemannS c u s y) hp
    have h1 :
        rhs s y ≤
          (1 / lam) * (1 / 2 - lam / 4) * |deriv c (u s y) / c (u s y)| *
            |riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
              (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))| := by
      calc rhs s y ≤ |rhs s y| := le_abs_self _
        _ = (1 / lam) * (1 / 2 - lam / 4) * |deriv c (u s y) / c (u s y)| *
              |riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
                (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))| := by
            change |((1 / lam) * (1 / 2 - lam / 4)) * (deriv c (u s y) / c (u s y)) *
              riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
              (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))| = _
            simp only [abs_mul, mul_assoc]
            rw [abs_of_pos (one_div_pos.mpr hlam0),
              abs_of_nonneg (by linarith : 0 ≤ 1 / 2 - lam / 4)]
    have h4 :
        (1 / lam) * (1 / 2 - lam / 4) * |deriv c (u s y) / c (u s y)| *
            |riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
              (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))| ≤
          (1 / lam) * (1 / 2) * (4 * c₁ / c₀) *
            (4 * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
              (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (hc_bdd s (hsub_t hs) y).2.2 (abs_nonneg _) (by positivity))
        (h3.trans ?_) (abs_nonneg _) (by positivity)
      gcongr
      exact hR_bdd s (hsub_t hs) y
    have h5 :
        (1 / lam) * (1 / 2) * (4 * c₁ / c₀) *
            (4 * (2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) *
              (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))) =
          C_pt * (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) := by
      dsimp [C_pt]; ring
    exact h1.trans (h4.trans_eq h5)
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub_t
  have h2d : ContinuousOn (uncurry fun y r ↦ rhs r y) (univ ×ˢ Icc 0 t) := by
    have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
    have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (univ ×ˢ Icc 0 t) (Icc 0 t ×ˢ univ) :=
      fun q hq ↦ ⟨hq.2, mem_univ _⟩
    have hc1 := (continuousOn_deriv_c_comp hsol_t).comp hswap.continuousOn hmaps
    have hcu := hsol_t.continuousOn_c_comp.comp hswap.continuousOn hmaps
    have hRc := (continuousOn_riemannR_of_sol hsol_t).comp hswap.continuousOn hmaps
    have hSc := (continuousOn_riemannS_of_sol hsol_t).comp hswap.continuousOn hmaps
    have hp2 : 0 ≤ 2 / lam - 2 := by linarith
    exact (((((continuousOn_const.mul (hc1.div hcu fun q hq ↦ by
      dsimp only [Function.comp_apply, uncurry_apply_pair]
      linarith [(hc_bdd q.2 (hsub_t hq.2) q.1).1])).mul hRc).mul hSc).mul (hRc.sub hSc)).mul
      ((hRc.norm.rpow_const fun _ _ ↦ Or.inr hp2).sub
        (hSc.norm.rpow_const fun _ _ ↦ Or.inr hp2)))
  have hrhs_s_le : ∀ s ∈ Icc 0 t,
      (∫ y in (xPlus s)..(xMinus s), rhs s y) ≤ C_pt * (bootstrapC2 c₀ lam * I_φ * ε) := by
    intro s hs
    have hF_cont := continuousOn_abs_rpow_sum_swap hp hsol_t
    have hrhs_int : IntervalIntegrable (rhs s) volume (xPlus s) (xMinus s) :=
      ((intervalIntegral.continuousOn_slice_left h2d hs).mono
        (subset_univ (Icc (xPlus s) (xMinus s)))).intervalIntegrable_of_Icc (hx_order s hs).2.1
    have hdom_int : IntervalIntegrable (fun y ↦
        C_pt * (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)))
        volume (xPlus s) (xMinus s) :=
      (((intervalIntegral.continuousOn_slice_left hF_cont hs).mono
        (subset_univ (Icc (xPlus s) (xMinus s)))).intervalIntegrable_of_Icc
        (hx_order s hs).2.1).const_mul C_pt
    have hslice_integrable :
        Integrable (fun y : ℝ ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))
          volume := by
      have hcontOn : ContinuousOn
          (fun y : ℝ ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) univ :=
        ((((continuousOn_riemannR_of_sol hsol_t).comp (continuousOn_const.prodMk continuousOn_id)
            fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
          (((continuousOn_riemannS_of_sol hsol_t).comp (continuousOn_const.prodMk continuousOn_id)
            fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
      have hcont : Continuous (fun y : ℝ ↦
          |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
        continuousOn_univ.mp hcontOn
      have hcs : HasCompactSupport (fun y : ℝ ↦
          |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
          fun y hy ↦ abs_le.mp (by
            by_contra hgt; push Not at hgt
            obtain ⟨hR0, hS0⟩ := riemann_vanish_of_abs_ge hsol hM hT'_pos (hsub_t hs) hgt.le
            rw [Function.mem_support, hR0, hS0, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hy
            exact hy rfl)
      exact hcont.integrable_of_hasCompactSupport hcs
    have htri_le_E :
        (∫ y in (xPlus s)..(xMinus s),
          (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))) ≤
        riemannLpEnergy c u (2 / lam) s :=
      intervalIntegral_rpow_sum_le_riemannLpEnergy (hx_order s hs).2.1 hslice_integrable
    have hEs := hE_boot hε hε_le₂ (hsub_t hs) hTb_le hsol ⟨M₀, hM₀pos, hM₀⟩ hinit
      hφ_diff hφ_int hI_le hc_bdd hR_bdd
    calc ∫ y in (xPlus s)..(xMinus s), rhs s y
        ≤ ∫ y in (xPlus s)..(xMinus s),
            C_pt * (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
          intervalIntegral.integral_mono_on (hx_order s hs).2.1 hrhs_int hdom_int
            (fun y _ ↦ hrhs_pt s hs y)
      _ = C_pt * ∫ y in (xPlus s)..(xMinus s),
            (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C_pt * riemannLpEnergy c u (2 / lam) s :=
          mul_le_mul_of_nonneg_left htri_le_E hC_pt
      _ ≤ C_pt * (bootstrapC2 c₀ lam * I_φ * ε) :=
          mul_le_mul_of_nonneg_left hEs hC_pt
  have hterm2 :
      (∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y) ≤ ε := by
    have hrhs_s_cont : ContinuousOn (fun s ↦ ∫ y in (xPlus s)..(xMinus s), rhs s y) (Icc 0 t) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        (h2d.mono (prod_mono_left (subset_univ (Icc (xPlus 0) (xMinus 0)))))
        hxPlus.continuousOn hxMinus.continuousOn
        (fun s hs ↦ ⟨(hx_order s hs).1, (hx_order s hs).2.1.trans (hx_order s hs).2.2⟩)
        (fun s hs ↦ ⟨(hx_order s hs).1.trans (hx_order s hs).2.1, (hx_order s hs).2.2⟩)
    have hε_pow : ε ^ lam ≤ 1 / L := by
      calc ε ^ lam ≤ ((1 / L) ^ (1 / lam)) ^ lam :=
            Real.rpow_le_rpow hε.le (hε_le.trans (min_le_right _ _)) hlam0.le
        _ = 1 / L := by
            rw [← Real.rpow_mul (one_div_pos.mpr hL).le, one_div_mul_cancel hlam0.ne',
              Real.rpow_one]
    have hT_pow : T_b ^ (1 - lam) * T_b = T_b ^ (2 - lam) := by
      conv_rhs => rw [show 2 - lam = (1 - lam) + 1 by ring]
      rw [Real.rpow_add hTb, Real.rpow_one]
    have hC_bound : C_pt * (bootstrapC2 c₀ lam * I_φ * ε) * t ≤ ε := by
      have ht_Tb : t ≤ T_b := ht.2.trans hTb_le
      calc C_pt * (bootstrapC2 c₀ lam * I_φ * ε) * t
          ≤ C_pt * (bootstrapC2 c₀ lam * I_φ * ε) * T_b :=
            mul_le_mul_of_nonneg_left ht_Tb (by positivity)
        _ = ((16 / lam) * (c₁ / c₀) * bootstrapC1 c₀ c₁ lam I_φ * bootstrapC2 c₀ lam *
              (T_b ^ (1 - lam) * T_b) * I_φ) * (ε ^ lam * ε) := by
            dsimp [C_pt]; ring
        _ ≤ L * ((1 / L) * ε) := by
            rw [hT_pow]
            exact mul_le_mul (by dsimp [L]; linarith)
              (mul_le_mul_of_nonneg_right hε_pow hε.le) (by positivity) hL.le
        _ = ε := by rw [← mul_assoc, mul_one_div_cancel hL.ne', one_mul]
    calc ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y
        ≤ ∫ _ in (0 : ℝ)..t, C_pt * (bootstrapC2 c₀ lam * I_φ * ε) :=
          intervalIntegral.integral_mono_on ht.1 (hrhs_s_cont.intervalIntegrable_of_Icc ht.1)
            intervalIntegrable_const hrhs_s_le
      _ = C_pt * (bootstrapC2 c₀ lam * I_φ * ε) * t := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ ε := hC_bound
  linarith

end CharacteristicTriangleBound

/-! ### 5. Interval Hölder inequality and continuity bootstrap on `[0, T']` -/

section ContinuityBootstrap

/-- Interval Hölder/Jensen inequality: for `a ≤ b`, `1 ≤ p`, and `f : ℝ → ℝ` continuous on
`[a, b]`, `∫ s in a..b, |f s| ≤ (b - a) ^ (1 - 1 / p) * (∫ s in a..b, |f s| ^ p) ^ (1 / p)`. -/
lemma intervalIntegral_abs_le_rpow {f : ℝ → ℝ} {a b p : ℝ}
    (hab : a ≤ b) (hp : 1 ≤ p) (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, |f s|) ≤
      (b - a) ^ (1 - 1 / p) * (∫ s in a..b, |f s| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, intervalIntegral.integral_same, sub_self,
      Real.zero_rpow (one_div_pos.mpr hp0).ne', mul_zero]
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hlt
  let μ : Measure ℝ := (ENNReal.ofReal L)⁻¹ • volume.restrict (Ioc a b)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top⟩
  have hL_inv_ne_top : (ENNReal.ofReal L)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hL).ne'
  have hconv : ConvexOn ℝ (Ici 0) (fun z : ℝ ↦ z ^ p) := convexOn_rpow hp
  have hcont_g : ContinuousOn (fun z : ℝ ↦ z ^ p) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hfi : Integrable (fun s ↦ |f s|) μ :=
    ((hf.norm.intervalIntegrable_of_Icc hab).1).smul_measure hL_inv_ne_top
  have hgi : Integrable (fun s ↦ |f s| ^ p) μ :=
    (((hf.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab).1).smul_measure
      hL_inv_ne_top
  have hjensen := hconv.map_integral_le hcont_g isClosed_Ici
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hfi hgi
  have hμ_eq (h : ℝ → ℝ) : (∫ s, h s ∂μ) = L⁻¹ * ∫ s in a..b, h s := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hL.le, smul_eq_mul,
      intervalIntegral.integral_of_le hab]
  rw [hμ_eq (fun s ↦ |f s|), hμ_eq (fun s ↦ |f s| ^ p)] at hjensen
  have hfp_nonneg : 0 ≤ ∫ s in a..b, |f s| := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hgp_nonneg : 0 ≤ ∫ s in a..b, |f s| ^ p := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow := Real.rpow_le_rpow (by positivity) hjensen (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hL.le) hgp_nonneg] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow hL.le
  have hcancel : L * (L⁻¹ * ∫ s in a..b, |f s|) = ∫ s in a..b, |f s| := by
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hLpow : L * L⁻¹ ^ (1 / p) = L ^ (1 - 1 / p) := by
    calc L * L⁻¹ ^ (1 / p)
        = L ^ (1 : ℝ) * (L ^ (-1 : ℝ)) ^ (1 / p) := by rw [Real.rpow_one, Real.rpow_neg_one]
      _ = L ^ (1 : ℝ) * L ^ ((-1 : ℝ) * (1 / p)) := by rw [← Real.rpow_mul hL.le]
      _ = L ^ ((1 : ℝ) + (-1 : ℝ) * (1 / p)) := by rw [← Real.rpow_add hL]
      _ = L ^ (1 - 1 / p) := by congr 1; ring
  rw [hcancel, ← mul_assoc, hLpow] at hmul
  exact hmul

/-- Helper for `bootstrap_step_tight_of_rough`: closes the tight `R`-bound (eq. (3.2)) on `[0, T']`
from the rough `R`-bound via the characteristic triangle `L^{2/λ}` estimate. -/
private lemma riemannR_tight_of_rough {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b T' I_φ ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hT'_le : T' ≤ T_b)
    (hI : 0 ≤ I_φ)
    (hε : 0 < ε)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ)
    (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ)
    (hc_bdd : ∀ s ∈ Icc 0 T', ∀ x : ℝ,
      (1 / 2) * c₀ ≤ c (u s x) ∧ c (u s x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u s x) ∧ deriv c (u s x) ≤ 2 * c₁ ∧
      |deriv c (u s x) / c (u s x)| ≤ 4 * c₁ / c₀)
    (hR_rough : ∀ s ∈ Icc 0 T', ∀ x : ℝ,
      |riemannR c u s x| ≤ 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam)
    (hε_tri : ε ≤ (exists_eps_charTriangle_lp_bound hlam0 hlam1 hc₀ hc₁ hTb hI).choose) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by
  have htri_bound := @(exists_eps_charTriangle_lp_bound hlam0 hlam1 hc₀ hc₁ hTb hI).choose_spec.2.2
  have hp0 : 0 < 2 / lam := by positivity
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
    hM₀ s hs x (by linarith)
  have hdx_cont : ContinuousOn (uncurry fun s y ↦ deriv c (u s y) * dx u s y)
      (Icc 0 T' ×ˢ Icc (-M) M) := by
    have hc' := (continuousOn_deriv_c_comp hsol).mono (prod_mono_right (subset_univ (Icc (-M) M)))
    have hdxu := (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).mono
      (prod_mono_right (subset_univ (Icc (-M) M)))
    exact hc'.mul hdxu
  obtain ⟨B_c, hBc⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hdx_cont.norm).isBounded.subset_closedBall 0
  let K_c : ℝ := max B_c 0
  have hlip : ∀ s ∈ Icc 0 T', ∀ y₁ y₂ : ℝ, ‖c (u s y₁) - c (u s y₂)‖ ≤ K_c * ‖y₁ - y₂‖ := by
    refine spatial_lipschitz_of_deriv_bound hsol.contDiffAt_u hsol.contDiffAt_c fun s hs y ↦ ?_
    by_cases hy : y ∈ Icc (-M) M
    · have hmem := hBc (mem_image_of_mem (fun q : ℝ × ℝ ↦ ‖deriv c (u q.1 q.2) * dx u q.1 q.2‖)
        (⟨hs, hy⟩ : (s, y) ∈ Icc 0 T' ×ˢ Icc (-M) M))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    · have hgt : M < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      rw [dx_eq_zero_of_abs_gt hM hs hgt, mul_zero, abs_zero]
      exact le_max_right _ _
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [riemannR_zero_of_hasScaledInitData hinit x, abs_zero]
    have hC1_nn : 0 ≤ bootstrapC1 c₀ c₁ lam I_φ := (bootstrapC1_pos hc₀ hc₁ hI).le
    have hTb_nn : 0 ≤ T_b ^ (1 - lam) := Real.rpow_nonneg hTb.le _
    have hε_nn : 0 ≤ ε ^ lam := Real.rpow_nonneg hε.le _
    positivity
  obtain ⟨xPlus, xMinus, tPlus, tMinus,
    hxPlus, hxPlus_t, hxMinus, hxMinus_t, _, _,
    htPlus_sp, _, _, htPlus_fg, htPlus_gf,
    htMinus_sp, _, _, htMinus_fg, htMinus_gf⟩ :=
    exists_plusSpaceChar_and_minusSpaceChar (x := x) ht hsol.continuousOn_c_comp hlip
      (fun s hs y ↦ by linarith [(hc_bdd s hs y).1])
  have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub_t
  have hxPlus_mono : MonotoneOn xPlus (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hxPlus.continuousOn
      (fun s hs ↦ (hxPlus.hasDerivWithinAt s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by linarith [(hc_bdd s (hsub_t (interior_subset hs)) (xPlus s)).1])
  have hxMinus_anti : AntitoneOn xMinus (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hxMinus.continuousOn
      (fun s hs ↦ (hxMinus.hasDerivWithinAt s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by linarith [(hc_bdd s (hsub_t (interior_subset hs)) (xMinus s)).1])
  have hx_order :
      ∀ s ∈ Icc 0 t, xPlus 0 ≤ xPlus s ∧ xPlus s ≤ xMinus s ∧ xMinus s ≤ xMinus 0 := by
    intro s hs
    refine ⟨hxPlus_mono (left_mem_Icc.mpr ht.1) hs hs.1, ?_,
      hxMinus_anti (left_mem_Icc.mpr ht.1) hs hs.1⟩
    have h1 := hxPlus_mono hs (right_mem_Icc.mpr ht.1) hs.2
    have h2 := hxMinus_anti hs (right_mem_Icc.mpr ht.1) hs.2
    linarith
  have hR_nonpos : riemannR c u t x ≤ 0 := by
    have hres := riemannR_nonpos_along_minusChar hsol ht.1 hsub_t hlam0.le (by linarith) hxMinus
      (fun s hs ↦ by linarith [(hc_bdd s (hsub_t hs) (xMinus s)).1])
      (fun s hs ↦ by linarith [(hc_bdd s (hsub_t hs) (xMinus s)).2.2.1])
      (le_of_eq (riemannR_zero_of_hasScaledInitData hinit (xMinus 0)))
    rwa [hxMinus_t] at hres
  let w : ℝ → ℝ := fun s ↦ (c (u s (xMinus s))) ^ ((lam - 1) / 2) * riemannR c u s (xMinus s)
  let w' : ℝ → ℝ := fun s ↦
    deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 *
      (lam * (riemannR c u s (xMinus s)) ^ 2 - (2 - lam) * (riemannS c u s (xMinus s)) ^ 2)
  have hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s := fun s hs ↦
    hasDerivAt_weighted_riemannR_minusChar hsol (hsub_t (Ioo_subset_Icc_self hs))
      (hxMinus.hasDerivAt hs)
      (by linarith [(hc_bdd s (hsub_t (Ioo_subset_Icc_self hs)) (xMinus s)).1])
  have hw_cont : ContinuousOn w (Icc 0 t) := by
    have hcu := (hsol_t.continuousOn_c_comp).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hR := (continuousOn_riemannR_of_sol hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    exact (hcu.rpow_const fun s hs ↦ Or.inl (by
      dsimp only [Function.comp_apply, uncurry_apply_pair, id_eq]
      linarith [(hc_bdd s (hsub_t hs) (xMinus s)).1])).mul hR
  have hw'_cont : ContinuousOn w' (Icc 0 t) := by
    have hcu := (hsol_t.continuousOn_c_comp).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hc' := (continuousOn_deriv_c_comp hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hR := (continuousOn_riemannR_of_sol hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hS := (continuousOn_riemannS_of_sol hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
    exact ((hc'.mul (hcu.rpow_const fun s hs ↦ Or.inl (by
      dsimp only [Function.comp_apply, uncurry_apply_pair, id_eq]
      linarith [(hc_bdd s (hsub_t hs) (xMinus s)).1]))).div_const 4).mul
      ((continuousOn_const.mul (hR.pow 2)).sub (continuousOn_const.mul (hS.pow 2)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    hw_cont hw_deriv (hw'_cont.intervalIntegrable_of_Icc ht.1)
  have hw0 : w 0 = 0 := by
    change (c (u 0 (xMinus 0))) ^ ((lam - 1) / 2) * riemannR c u 0 (xMinus 0) = 0
    rw [riemannR_zero_of_hasScaledInitData hinit (xMinus 0), mul_zero]
  rw [hw0, sub_zero] at hftc
  let K_w : ℝ := 4 * (c₁ / c₀) * (2 * c₀) ^ ((lam - 1) / 2)
  have hw'_lower : ∀ s ∈ Icc 0 t, -K_w * (riemannS c u s (xMinus s)) ^ 2 ≤ w' s := by
    intro s hs
    have hcb := hc_bdd s (hsub_t hs) (xMinus s)
    have h1 : 0 ≤ deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannR c u s (xMinus s)) ^ 2) := by
      have : 0 ≤ deriv c (u s (xMinus s)) := by linarith [hcb.2.2.1]
      have : 0 ≤ (c (u s (xMinus s))) ^ ((lam - 3) / 2) :=
        Real.rpow_nonneg (by linarith [hcb.1]) _
      positivity
    have hpow_le : (c (u s (xMinus s))) ^ ((lam - 3) / 2) ≤ (c₀ / 2) ^ ((lam - 3) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hcb.1]) (by linarith)
    have hpow_eq : (c₀ / 2) ^ ((lam - 3) / 2) =
        2 * ((2 * c₀) ^ ((lam - 1) / 2) * (2 ^ (1 - lam) * c₀⁻¹)) := by
      have h2c0 : (2 * c₀) ^ ((lam - 1) / 2) = 2 ^ ((lam - 1) / 2) * c₀ ^ ((lam - 1) / 2) :=
        Real.mul_rpow (by norm_num) hc₀.le
      have hc02 : (c₀ / 2) ^ ((lam - 3) / 2) = c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2) := by
        rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
        congr 1
        rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hc0_eq : c₀ ^ ((lam - 3) / 2) = c₀ ^ ((lam - 1) / 2) * c₀⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc₀]; congr 1; ring
      have h2_eq : (2 : ℝ) ^ ((3 - lam) / 2) = 2 ^ ((lam - 1) / 2) * (2 ^ (1 - lam) * 2) := by
        rw [← Real.rpow_add_one (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [h2c0, hc02, hc0_eq, h2_eq]
      ring
    have h2pow_le : (2 : ℝ) ^ (1 - lam) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - lam) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hcoeff :
        deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 * (2 - lam) ≤
          K_w := by
      calc deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 * (2 - lam)
          = ((2 - lam) / 4) * deriv c (u s (xMinus s)) *
              (c (u s (xMinus s))) ^ ((lam - 3) / 2) := by ring
        _ ≤ (1 / 2) * (2 * c₁) * (c₀ / 2) ^ ((lam - 3) / 2) := by
            have hc'_nn : 0 ≤ deriv c (u s (xMinus s)) := by linarith [hcb.2.2.1]
            have hpow_nn : 0 ≤ (c (u s (xMinus s))) ^ ((lam - 3) / 2) :=
              Real.rpow_nonneg (by linarith [hcb.1]) _
            have h2lam4 : (2 - lam) / 4 ≤ 1 / 2 := by linarith
            gcongr
            exact hcb.2.2.2.1
        _ = c₁ * (2 * ((2 * c₀) ^ ((lam - 1) / 2) * (2 ^ (1 - lam) * c₀⁻¹))) := by
            rw [hpow_eq]; ring
        _ ≤ c₁ * (2 * ((2 * c₀) ^ ((lam - 1) / 2) * (2 * c₀⁻¹))) := by gcongr
        _ = K_w := by dsimp [K_w]; ring
    have hterm2_le := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (riemannS c u s (xMinus s)))
    have hw'_eq : w' s =
        deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 *
          (lam * (riemannR c u s (xMinus s)) ^ 2) -
        deriv c (u s (xMinus s)) * (c (u s (xMinus s))) ^ ((lam - 3) / 2) / 4 * (2 - lam) *
          (riemannS c u s (xMinus s)) ^ 2 := by
      dsimp [w']; ring
    linarith
  have hS2_cont : ContinuousOn (fun s ↦ (riemannS c u s (xMinus s)) ^ 2) (Icc 0 t) :=
    ((continuousOn_riemannS_of_sol hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).pow 2
  have hw_int : IntervalIntegrable (fun s ↦ -K_w * (riemannS c u s (xMinus s)) ^ 2) volume 0 t :=
    (hS2_cont.intervalIntegrable_of_Icc ht.1).const_mul (-K_w)
  have hwt_lower : -K_w * (∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2) ≤ w t := by
    calc -K_w * (∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2)
        = ∫ s in (0 : ℝ)..t, -K_w * (riemannS c u s (xMinus s)) ^ 2 :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in (0 : ℝ)..t, w' s :=
          intervalIntegral.integral_mono_on ht.1 hw_int
            (hw'_cont.intervalIntegrable_of_Icc ht.1) hw'_lower
      _ = w t := hftc
  have hwt_upper : w t ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannR c u t x := by
    have hct := hc_bdd t ht x
    have hpow_ge : (2 * c₀) ^ ((lam - 1) / 2) ≤ (c (u t x)) ^ ((lam - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hct.1]) hct.2.1 (by linarith)
    have hwt_eq : w t = (c (u t x)) ^ ((lam - 1) / 2) * riemannR c u t x := by
      change (c (u t (xMinus t))) ^ ((lam - 1) / 2) * riemannR c u t (xMinus t) = _
      rw [hxMinus_t]
    rw [hwt_eq]
    exact mul_le_mul_of_nonpos_right hpow_ge hR_nonpos
  have hR_ge_S2 :
      -4 * (c₁ / c₀) * (∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2) ≤
        riemannR c u t x := by
    have h1 : (2 * c₀) ^ ((lam - 1) / 2) *
          (-4 * (c₁ / c₀) * ∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2) ≤
        (2 * c₀) ^ ((lam - 1) / 2) * riemannR c u t x := by
      calc (2 * c₀) ^ ((lam - 1) / 2) *
            (-4 * (c₁ / c₀) * ∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2)
          = -K_w * ∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2 := by
            dsimp [K_w]; ring
        _ ≤ w t := hwt_lower
        _ ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannR c u t x := hwt_upper
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos (by positivity) _)
  -- Bound `∫_0^t S^2 ds` by `T_b^{1 - lam} (∫_0^t |S|^{2/lam} ds)^lam` via Hölder.
  have hS2_holder :
      (∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2) ≤
        T_b ^ (1 - lam) * (∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)) ^ lam := by
    have hq : 1 ≤ 1 / lam := by rw [one_le_div hlam0]; exact hlam1
    have hhol := intervalIntegral_abs_le_rpow ht.1 hq hS2_cont
    have habs_sq : (fun s ↦ |(riemannS c u s (xMinus s)) ^ 2|) =
        fun s ↦ (riemannS c u s (xMinus s)) ^ 2 := funext fun s ↦ abs_of_nonneg (sq_nonneg _)
    have habs_rpow : (fun s ↦ |(riemannS c u s (xMinus s)) ^ 2| ^ (1 / lam)) =
        fun s ↦ |riemannS c u s (xMinus s)| ^ (2 / lam) := by
      ext s
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rw [habs_sq, habs_rpow, sub_zero, one_div_one_div] at hhol
    have ht_pow : t ^ (1 - lam) ≤ T_b ^ (1 - lam) :=
      Real.rpow_le_rpow ht.1 (ht.2.trans hT'_le) (by linarith)
    have hS_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam) := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact hhol.trans (mul_le_mul_of_nonneg_right ht_pow (Real.rpow_nonneg hS_int_nonneg _))
  -- Change of variables along `xMinus` to bound `∫_0^t |S(s, xMinus s)|^{2/lam} ds`.
  have hcov_minus :
      (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) =
        ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)) := by
    have hxMinus_le : xMinus t ≤ xMinus 0 := (hx_order t (right_mem_Icc.mpr ht.1)).2.2
    have hmaps : MapsTo xMinus (Icc 0 t) (Icc (xMinus t) (xMinus 0)) :=
      fun s hs ↦ ⟨hxMinus_anti hs (right_mem_Icc.mpr ht.1) hs.2,
        hxMinus_anti (left_mem_Icc.mpr ht.1) hs hs.1⟩
    let f : ℝ → ℝ := fun y ↦ |riemannS c u (tMinus y) y| ^ (2 / lam)
    have hf_cont : ContinuousOn f (Icc (xMinus t) (xMinus 0)) := by
      rw [hxMinus_t]
      exact ((continuousOn_riemannS_of_sol hsol_t).comp
        (htMinus_sp.continuousOn.prodMk continuousOn_id)
        fun y hy ↦ ⟨(htMinus_fg y hy).1, mem_univ _⟩).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le
    let F : ℝ → ℝ := fun s ↦ ∫ y in (xMinus s)..(xMinus 0), f y
    have hF_deriv : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt F (|riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)))
          (Icc 0 t) s := by
      intro s hs
      have hG := intervalIntegral.hasDerivWithinAt_integral_lower_smul_of_continuousOn
        (F := fun y _ ↦ f y) (Ft := fun _ _ ↦ (0 : ℝ))
        (hf_cont.comp continuousOn_fst fun q hq ↦ hq.1) continuousOn_const
        (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
        (right_mem_Icc.mpr hxMinus_le) hs
        (eventually_nhdsWithin_of_forall fun r hr ↦ hmaps hr)
        (hxMinus.hasDerivWithinAt s hs)
      simpa only [F, f, htMinus_gf s hs, smul_eq_mul, neg_mul, neg_neg,
        mul_comm (c (u s (xMinus s))), intervalIntegral.integral_zero, add_zero] using hG
    have hG_int : IntervalIntegrable (fun s ↦
        |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s))) volume 0 t := by
      have h1 := ((continuousOn_riemannS_of_sol hsol_t).comp
        (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const (p := 2 / lam) fun _ _ ↦ Or.inr hp0.le
      have h2 := (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
      exact (h1.mul h2).intervalIntegrable_of_Icc ht.1
    have hftc_m := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hF_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hF_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      hG_int
    dsimp [F, f] at hftc_m
    rw [intervalIntegral.integral_same, sub_zero] at hftc_m
    exact hftc_m.symm
  have htri := htri_bound hε hε_tri ht hT'_le hsol ⟨M₀, hM₀pos, hM₀⟩ hinit hφ_diff hφ_int hI_le
    (fun s hs y ↦ ⟨(hc_bdd s hs y).1, (hc_bdd s hs y).2.1, (hc_bdd s hs y).2.2.2.2⟩) hR_rough
    hxPlus hxMinus (by rw [hxPlus_t, hxMinus_t]) hx_order
    (by rw [hxPlus_t]; exact htPlus_sp.continuousOn)
    (fun y hy ↦ (htPlus_fg y (by rwa [hxPlus_t] at hy)).1) htPlus_gf
    (by rw [hxMinus_t]; exact htMinus_sp.continuousOn)
    (fun y hy ↦ (htMinus_fg y (by rwa [hxMinus_t] at hy)).1) htMinus_gf
  have hplus_nonneg :
      0 ≤ ∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam) := by
    rw [intervalIntegral.integral_of_le (hx_order t (right_mem_Icc.mpr ht.1)).1]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hSp_cont : ContinuousOn (fun s ↦ |riemannS c u s (xMinus s)| ^ (2 / lam)) (Icc 0 t) :=
    ((continuousOn_riemannS_of_sol hsol_t).comp
      (continuousOn_id.prodMk hxMinus.continuousOn)
      fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hSp_c_cont : ContinuousOn (fun s ↦
      |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s))) (Icc 0 t) :=
    hSp_cont.mul ((hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
      fun r hr ↦ ⟨hr, mem_univ _⟩)
  have hSp_le :
      (∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)) ≤
        (2 / c₀) * ((2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε) := by
    have h1 :
        (c₀ / 2) * (∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)) ≤
          (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε := by
      calc (c₀ / 2) * (∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam))
          = ∫ s in (0 : ℝ)..t, (c₀ / 2) * |riemannS c u s (xMinus s)| ^ (2 / lam) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)) :=
            intervalIntegral.integral_mono_on ht.1
              ((hSp_cont.intervalIntegrable_of_Icc ht.1).const_mul (c₀ / 2))
              (hSp_c_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
                have hc_lo := (hc_bdd s (hsub_t hs) (xMinus s)).1
                nlinarith [Real.rpow_nonneg (abs_nonneg (riemannS c u s (xMinus s))) (2 / lam)]
        _ = ∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam) :=
            hcov_minus.symm
        _ ≤ (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε := by linarith
    calc ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)
        = (2 / c₀) * ((c₀ / 2) * ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)) := by
          field_simp [hc₀.ne']
      _ ≤ (2 / c₀) * ((2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hS_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam) := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmul_ε :
      (2 / c₀) * ((2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε) =
        ((2 / c₀) * (2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1)) * ε := by ring
  rw [abs_of_nonpos hR_nonpos]
  calc -riemannR c u t x
      ≤ 4 * (c₁ / c₀) * ∫ s in (0 : ℝ)..t, (riemannS c u s (xMinus s)) ^ 2 := by linarith
    _ ≤ 4 * (c₁ / c₀) * (T_b ^ (1 - lam) *
          (∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam)) ^ lam) :=
        mul_le_mul_of_nonneg_left hS2_holder (by positivity)
    _ ≤ 4 * (c₁ / c₀) * (T_b ^ (1 - lam) *
          ((2 / c₀) * ((2 ^ (4 / lam) * c₀ ^ (2 / lam) * I_φ + 1) * ε)) ^ lam) := by
        gcongr
    _ = bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by
        dsimp [bootstrapC1]
        rw [hmul_ε, Real.mul_rpow (by positivity) hε.le]
        ring

/-- Single-step closure of the bootstrap estimates (eqs. (3.1)–(3.2)): on any subinterval
`[0, T']` (`0 < T' ≤ T_b`) where the rough bounds `|u| ≤ 2(M_φ + C^*_1 T_b^{2-λ}) ε^λ` and
`|R| ≤ 2 C^*_1 T_b^{1-λ} ε^λ` hold, the tight bounds `|u| ≤ (M_φ + C^*_1 T_b^{2-λ}) ε^λ` and
`|R| ≤ C^*_1 T_b^{1-λ} ε^λ` hold for `0 < ε ≤ ε_step`. -/
lemma bootstrap_step_tight_of_rough {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b T' M_φ I_φ ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (_hT' : 0 < T') (hT'_le : T' ≤ T_b)
    (hI : 0 ≤ I_φ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ)
    (hc_bdd : ∀ s ∈ Icc 0 T', ∀ x : ℝ,
      (1 / 2) * c₀ ≤ c (u s x) ∧ c (u s x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u s x) ∧ deriv c (u s x) ≤ 2 * c₁ ∧
      |deriv c (u s x) / c (u s x)| ≤ 4 * c₁ / c₀)
    (hR_rough : ∀ s ∈ Icc 0 T', ∀ x : ℝ,
      |riemannR c u s x| ≤ 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam)
    (hε_tri : ε ≤ (exists_eps_charTriangle_lp_bound hlam0 hlam1 hc₀ hc₁ hTb hI).choose) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam ∧
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by
  have hR_tight := riemannR_tight_of_rough hlam0 hlam1 hc₀ hc₁ hTb hT'_le hI hε hsol hsupp
    hinit hφ_diff hφ_int hI_le hc_bdd hR_rough hε_tri
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
    hM₀ s hs x (by linarith)
  have hdx_cont : ContinuousOn (uncurry fun s y ↦ deriv c (u s y) * dx u s y)
      (Icc 0 T' ×ˢ Icc (-M) M) := by
    have hc' := (continuousOn_deriv_c_comp hsol).mono (prod_mono_right (subset_univ (Icc (-M) M)))
    have hdxu := (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).mono
      (prod_mono_right (subset_univ (Icc (-M) M)))
    exact hc'.mul hdxu
  obtain ⟨B_c, hBc⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hdx_cont.norm).isBounded.subset_closedBall 0
  let K_c : ℝ := max B_c 0
  have hlip : ∀ s ∈ Icc 0 T', ∀ y₁ y₂ : ℝ, ‖c (u s y₁) - c (u s y₂)‖ ≤ K_c * ‖y₁ - y₂‖ := by
    refine spatial_lipschitz_of_deriv_bound hsol.contDiffAt_u hsol.contDiffAt_c fun s hs y ↦ ?_
    by_cases hy : y ∈ Icc (-M) M
    · have hmem := hBc (mem_image_of_mem (fun q : ℝ × ℝ ↦ ‖deriv c (u q.1 q.2) * dx u q.1 q.2‖)
        (⟨hs, hy⟩ : (s, y) ∈ Icc 0 T' ×ˢ Icc (-M) M))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    · have hgt : M < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      rw [dx_eq_zero_of_abs_gt hM hs hgt, mul_zero, abs_zero]
      exact le_max_right _ _
  -- Now prove the tight `u`-bound (eq. (3.1)) along `+`-characteristics.
  refine fun t ht x ↦ ⟨?_, hR_tight t ht x⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [((hasScaledInitData_iff c φ ε u).mp hinit x).1, abs_mul, abs_of_pos hε]
    have hε_pow : ε ≤ ε ^ lam := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1 hlam1
    calc ε * |φ (x / ε)| ≤ ε ^ lam * M_φ :=
          mul_le_mul hε_pow (hφ_bound (x / ε)) (abs_nonneg _) (by positivity)
      _ ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam := by
          have : 0 ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam := by positivity
          linarith [show (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam =
            ε ^ lam * M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam by ring]
  have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub_t
  obtain ⟨xPlus, hxPlus, hxPlus_t⟩ := exists_isPlusChar_through (right_mem_Icc.mpr ht.1)
    hsol_t.continuousOn_c_comp (fun s hs ↦ hlip s (hsub_t hs)) x
  have hu_comp_cont : ContinuousOn (fun s ↦ u s (xPlus s)) (Icc 0 t) :=
    ((continuousOn_uncurry_of_contDiffAt hsol_t.contDiffAt_u).comp
      (continuousOn_id.prodMk hxPlus.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hu_comp_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ u r (xPlus r)) (riemannR c u s (xPlus s)) s := fun s hs ↦
    hasDerivAt_comp_plusChar ((hsol_t.contDiffAt_u s (Ioo_subset_Icc_self hs) (xPlus s)).of_le
      (by norm_num)) (hxPlus.hasDerivAt hs)
  have hR_comp_cont : ContinuousOn (fun s ↦ riemannR c u s (xPlus s)) (Icc 0 t) :=
    (continuousOn_riemannR_of_sol hsol_t).comp (continuousOn_id.prodMk hxPlus.continuousOn)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    hu_comp_cont hu_comp_deriv (hR_comp_cont.intervalIntegrable_of_Icc ht.1)
  rw [hxPlus_t] at hftc_u
  have hu0_bound : |u 0 (xPlus 0)| ≤ M_φ * ε ^ lam := by
    rw [((hasScaledInitData_iff c φ ε u).mp hinit (xPlus 0)).1, abs_mul, abs_of_pos hε]
    have hε_pow : ε ≤ ε ^ lam := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1 hlam1
    calc ε * |φ (xPlus 0 / ε)| ≤ ε ^ lam * M_φ :=
          mul_le_mul hε_pow (hφ_bound (xPlus 0 / ε)) (abs_nonneg _) (by positivity)
      _ = M_φ * ε ^ lam := by ring
  have hint_u_bound :
      |∫ s in (0 : ℝ)..t, riemannR c u s (xPlus s)| ≤
        bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam := by
    have hT_pow : T_b ^ (1 - lam) * T_b = T_b ^ (2 - lam) := by
      conv_rhs => rw [show 2 - lam = (1 - lam) + 1 by ring]
      rw [Real.rpow_add hTb, Real.rpow_one]
    calc |∫ s in (0 : ℝ)..t, riemannR c u s (xPlus s)|
        ≤ ∫ s in (0 : ℝ)..t, |riemannR c u s (xPlus s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam :=
          intervalIntegral.integral_mono_on ht.1 (hR_comp_cont.norm.intervalIntegrable_of_Icc ht.1)
            intervalIntegrable_const (fun s hs ↦ hR_tight s (hsub_t hs) (xPlus s))
      _ = (bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) * t := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ (bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) * T_b :=
          mul_le_mul_of_nonneg_left (ht.2.trans hT'_le) (by positivity)
      _ = bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam := by
          rw [← hT_pow]; ring
  have hu_decomp : u t x = u 0 (xPlus 0) + (u t x - u 0 (xPlus 0)) := by ring
  calc |u t x| = |u 0 (xPlus 0) + (u t x - u 0 (xPlus 0))| := by rw [← hu_decomp]
    _ ≤ |u 0 (xPlus 0)| + |u t x - u 0 (xPlus 0)| := abs_add_le _ _
    _ = |u 0 (xPlus 0)| + |∫ s in (0 : ℝ)..t, riemannR c u s (xPlus s)| := by rw [hftc_u]
    _ ≤ M_φ * ε ^ lam + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam :=
        add_le_add hu0_bound hint_u_bound
    _ = (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam := by ring

/-- **Main bootstrap theorem (Section 3.1, eqs. (3.1)–(3.2) and (3.5)–(3.7))**: there exists
`ε_boot > 0` (`ε_boot ≤ 1`), depending only on `(c, c₀, c₁, λ, T_b, M_φ, I_φ)`, such that for
every `0 < ε ≤ ε_boot`, every `T' ∈ (0, T_b]`, and every compactly supported classical solution `u`
on `[0, T']` with scaled initial data `(φ, ε)`, the uniform bounds (3.1)–(3.2), (3.5)–(3.6), and
(3.7) hold on `[0, T']`. -/
theorem bootstrap_bounds_on_Icc {c : ℝ → ℝ} {c₀ c₁ lam T_b M_φ I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hMφ : 0 ≤ M_φ) (hI : 0 ≤ I_φ) :
    ∃ ε_boot : ℝ, 0 < ε_boot ∧ ε_boot ≤ 1 ∧
      ∀ {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' ε : ℝ},
        0 < ε → ε ≤ ε_boot → 0 < T' → T' ≤ T_b →
        IsClassicalWaveSol c lam (Icc 0 T') u →
        (∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0) →
        HasScaledInitData c φ ε u →
        Differentiable ℝ φ →
        (∀ y : ℝ, |φ y| ≤ M_φ) →
        Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume →
        (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ →
        (∀ t ∈ Icc 0 T', ∀ x : ℝ,
          |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam ∧
          |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
          (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
          (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁ ∧
          |deriv c (u t x) / c (u t x)| ≤ 4 * c₁ / c₀) ∧
        (∀ t ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) t ≤ bootstrapC2 c₀ lam * I_φ * ε) := by
  let A_u : ℝ := 2 * (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam))
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  have hAu : 0 ≤ A_u := by dsimp [A_u]; positivity
  obtain ⟨ε₁, hε₁, hε₁1, hc_eps⟩ := exists_eps_waveSpeed_bounds hc hc0 hc'0 hc₀ hc₁ hlam0 hAu
  obtain ⟨ε₂, hε₂, _, hE_eps⟩ :=
    exists_eps_riemannLpEnergy_bootstrap hlam0 hlam1 hc₀ hc₁ hTb hI
  let ε₃ : ℝ := (exists_eps_charTriangle_lp_bound hlam0 hlam1 hc₀ hc₁ hTb hI).choose
  have hε₃ : 0 < ε₃ := (exists_eps_charTriangle_lp_bound hlam0 hlam1 hc₀ hc₁ hTb hI).choose_spec.1
  let ε_boot : ℝ := min ε₁ (min ε₂ ε₃)
  have hε_boot : 0 < ε_boot := lt_min hε₁ (lt_min hε₂ hε₃)
  refine ⟨ε_boot, hε_boot, (min_le_left _ _).trans hε₁1,
    fun {φ u T' ε} hε hε_le hT' hT'_le hsol hsupp hinit hφ_diff hφ_bound hφ_int hI_le ↦ ?_⟩
  have hε_le₁ : ε ≤ ε₁ := hε_le.trans (min_le_left _ _)
  have hε_le₂ : ε ≤ ε₂ := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le₃ : ε ≤ ε₃ := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := hε_le₁.trans hε₁1
  let B_u : ℝ := (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam
  let B_R : ℝ := bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam
  have hBu_pos : 0 < B_u := by
    have : 0 < bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) := by positivity
    dsimp [B_u]; positivity
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  let E : Set ℝ :=
    {τ ∈ Icc 0 T' | ∀ s ∈ Icc 0 τ, ∀ x : ℝ, |u s x| ≤ B_u ∧ |riemannR c u s x| ≤ B_R}
  have h0_mem : (0 : ℝ) ∈ E := by
    refine ⟨left_mem_Icc.mpr hT'.le, fun s hs x ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    refine ⟨?_, ?_⟩
    · rw [((hasScaledInitData_iff c φ ε u).mp hinit x).1, abs_mul, abs_of_pos hε]
      have hε_pow : ε ≤ ε ^ lam := by
        conv_lhs => rw [← Real.rpow_one ε]
        exact Real.rpow_le_rpow_of_exponent_ge hε hε1 hlam1
      calc ε * |φ (x / ε)| ≤ ε ^ lam * M_φ :=
            mul_le_mul hε_pow (hφ_bound _) (abs_nonneg _) (by positivity)
        _ ≤ B_u := by
            dsimp [B_u]
            have : 0 ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam := by positivity
            linarith [show (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam =
              ε ^ lam * M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam) * ε ^ lam by ring]
    · rw [riemannR_zero_of_hasScaledInitData hinit x, abs_zero]
      exact hBR_pos.le
  have hE_ne : E.Nonempty := ⟨0, h0_mem⟩
  have hE_bdd : BddAbove E := ⟨T', fun _ hτ ↦ hτ.1.2⟩
  let τ_star : ℝ := sSup E
  have hτ_mem_Icc : τ_star ∈ Icc 0 T' :=
    ⟨le_csSup hE_bdd h0_mem, csSup_le hE_ne fun _ hτ ↦ hτ.1.2⟩
  -- Show `τ_star ∈ E` using continuity of `u` and `riemannR c u`.
  have hτ_in_E : τ_star ∈ E := by
    refine ⟨hτ_mem_Icc, fun s hs x ↦ ?_⟩
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · obtain ⟨τ, hτE, hs_lt_τ⟩ := (lt_csSup_iff hE_bdd hE_ne).mp hslt
      exact hτE.2 s ⟨hs.1, hs_lt_τ.le⟩ x
    · by_cases hτ0 : τ_star = 0
      · rw [hτ0]; exact h0_mem.2 0 ⟨le_rfl, le_rfl⟩ x
      · have hτ_pos : 0 < τ_star := lt_of_le_of_ne hτ_mem_Icc.1 (Ne.symm hτ0)
        have hu_cont : ContinuousOn (fun r ↦ |u r x|) (Icc 0 τ_star) :=
          ((continuousOn_uncurry_of_contDiffAt hsol.contDiffAt_u).comp
            (s := Icc 0 τ_star) (t := Icc 0 T' ×ˢ univ)
            (continuousOn_id.prodMk (continuousOn_const (c := x)))
            fun r hr ↦ ⟨⟨hr.1, hr.2.trans hτ_mem_Icc.2⟩, mem_univ _⟩).norm
        have hR_cont : ContinuousOn (fun r ↦ |riemannR c u r x|) (Icc 0 τ_star) :=
          ((continuousOn_riemannR_of_sol hsol).comp
            (s := Icc 0 τ_star) (t := Icc 0 T' ×ˢ univ)
            (continuousOn_id.prodMk (continuousOn_const (c := x)))
            fun r hr ↦ ⟨⟨hr.1, hr.2.trans hτ_mem_Icc.2⟩, mem_univ _⟩).norm
        have hu_tend : Tendsto (fun r ↦ |u r x|) (𝓝[<] τ_star) (𝓝 |u τ_star x|) :=
          (hu_cont.continuousWithinAt ⟨hτ_pos.le, le_rfl⟩).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hτ_pos))
        have hR_tend : Tendsto (fun r ↦ |riemannR c u r x|) (𝓝[<] τ_star)
            (𝓝 |riemannR c u τ_star x|) :=
          (hR_cont.continuousWithinAt ⟨hτ_pos.le, le_rfl⟩).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hτ_pos))
        refine ⟨le_of_tendsto hu_tend ?_, le_of_tendsto hR_tend ?_⟩
        · filter_upwards [Ioo_mem_nhdsLT hτ_pos] with r hr
          obtain ⟨τ, hτE, hr_lt⟩ := (lt_csSup_iff hE_bdd hE_ne).mp hr.2
          exact (hτE.2 r ⟨hr.1.le, hr_lt.le⟩ x).1
        · filter_upwards [Ioo_mem_nhdsLT hτ_pos] with r hr
          obtain ⟨τ, hτE, hr_lt⟩ := (lt_csSup_iff hE_bdd hE_ne).mp hr.2
          exact (hτE.2 r ⟨hr.1.le, hr_lt.le⟩ x).2
  -- Prove `τ_star = T'` by contradiction via uniform continuity on `[0, T'] × [-M, M]`.
  have hτ_eq_T' : τ_star = T' := by
    by_contra hne
    have hτ_lt : τ_star < T' := lt_of_le_of_ne hτ_mem_Icc.2 hne
    obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
    let M : ℝ := M₀ + 1
    have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
      hM₀ s hs x (by linarith)
    let K_rect : Set (ℝ × ℝ) := Icc 0 T' ×ˢ Icc (-M) M
    have hK_comp : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
    have hu_ucont : UniformContinuousOn (uncurry u) K_rect :=
      hK_comp.uniformContinuousOn_of_continuous
        ((continuousOn_uncurry_of_contDiffAt hsol.contDiffAt_u).mono
          (prod_mono_right (subset_univ _)))
    have hR_ucont : UniformContinuousOn (uncurry (riemannR c u)) K_rect :=
      hK_comp.uniformContinuousOn_of_continuous
        ((continuousOn_riemannR_of_sol hsol).mono (prod_mono_right (subset_univ _)))
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hu_ucont B_u hBu_pos
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.uniformContinuousOn_iff.mp hR_ucont B_R hBR_pos
    let δ : ℝ := min ((T' - τ_star) / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let τ₁ : ℝ := τ_star + δ
    have hτ₁_gt : τ_star < τ₁ := by dsimp [τ₁]; linarith
    have hτ₁_le : τ₁ ≤ T' := by
      have : δ ≤ (T' - τ_star) / 2 := min_le_left _ _
      dsimp [τ₁]; linarith
    have hsub₁ : Icc 0 τ₁ ⊆ Icc 0 T' := Icc_subset_Icc_right hτ₁_le
    have hrough : ∀ s ∈ Icc 0 τ₁, ∀ x : ℝ, |u s x| ≤ 2 * B_u ∧ |riemannR c u s x| ≤ 2 * B_R := by
      intro s hs x
      by_cases hx : x ∈ Icc (-M) M
      · by_cases hs_le : s ≤ τ_star
        · have hst := hτ_in_E.2 s ⟨hs.1, hs_le⟩ x
          exact ⟨by linarith [hst.1], by linarith [hst.2]⟩
        · push Not at hs_le
          have hp_mem : (s, x) ∈ K_rect := ⟨hsub₁ hs, hx⟩
          have hq_mem : (τ_star, x) ∈ K_rect := ⟨hτ_mem_Icc, hx⟩
          have hdist : dist (s, x) (τ_star, x) < min δ₁ δ₂ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
              max_eq_left (abs_nonneg _), abs_of_pos (sub_pos.mpr hs_le)]
            have hd1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hd2 : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
            exact lt_min (by dsimp [τ₁] at hs; linarith [hs.2])
              (by dsimp [τ₁] at hs; linarith [hs.2])
          have hdu : |u s x - u τ_star x| < B_u := by
            simpa only [Real.dist_eq, uncurry] using
              hδ₁_spec (s, x) hp_mem (τ_star, x) hq_mem (hdist.trans_le (min_le_left _ _))
          have hdR : |riemannR c u s x - riemannR c u τ_star x| < B_R := by
            simpa only [Real.dist_eq, uncurry] using
              hδ₂_spec (s, x) hp_mem (τ_star, x) hq_mem (hdist.trans_le (min_le_right _ _))
          have hbase := hτ_in_E.2 τ_star (right_mem_Icc.mpr hτ_mem_Icc.1) x
          have htri_u : |u s x| ≤ |u τ_star x| + |u s x - u τ_star x| := by
            calc |u s x| = |u τ_star x + (u s x - u τ_star x)| := by ring_nf
              _ ≤ |u τ_star x| + |u s x - u τ_star x| := abs_add_le _ _
          have htri_R : |riemannR c u s x| ≤
              |riemannR c u τ_star x| + |riemannR c u s x - riemannR c u τ_star x| := by
            calc |riemannR c u s x|
                = |riemannR c u τ_star x + (riemannR c u s x - riemannR c u τ_star x)| := by
                  ring_nf
              _ ≤ |riemannR c u τ_star x| + |riemannR c u s x - riemannR c u τ_star x| :=
                  abs_add_le _ _
          exact ⟨by linarith [hbase.1], by linarith [hbase.2]⟩
      · have hgt : M < |x| := by
          by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
        obtain ⟨hR0, _⟩ := riemann_vanish_of_abs_ge hsol hM hT' (hsub₁ hs) hgt.le
        rw [hM s (hsub₁ hs) x hgt.le, hR0, abs_zero]
        exact ⟨by linarith, by linarith⟩
    have hτ₁_pos : 0 < τ₁ := by dsimp [τ₁]; linarith [hτ_mem_Icc.1]
    have htight₁ := bootstrap_step_tight_of_rough hlam0 hlam1 hc₀ hc₁ hTb hτ₁_pos
      (hτ₁_le.trans hT'_le) hI hε hε1 (hsol.mono hsub₁)
      ⟨M₀, hM₀pos, fun s hs x hx ↦ hM₀ s (hsub₁ hs) x hx⟩
      hinit hφ_diff hφ_bound hφ_int hI_le
      (fun s hs x ↦ hc_eps hε hε_le₁ (by
        calc |u s x| ≤ 2 * B_u := (hrough s hs x).1
          _ = A_u * ε ^ lam := by dsimp [A_u, B_u]; ring))
      (fun s hs x ↦ by
        calc |riemannR c u s x| ≤ 2 * B_R := (hrough s hs x).2
          _ = 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by dsimp [B_R]; ring)
      hε_le₃
    have hτ₁_in_E : τ₁ ∈ E := ⟨⟨hτ₁_pos.le, hτ₁_le⟩, htight₁⟩
    exact (le_csSup hE_bdd hτ₁_in_E).not_gt hτ₁_gt
  have hT'_in_E : T' ∈ E := hτ_eq_T' ▸ hτ_in_E
  have htight_T' : ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam ∧
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
      (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁ ∧
      |deriv c (u t x) / c (u t x)| ≤ 4 * c₁ / c₀ := by
    intro t ht x
    obtain ⟨hu_b, hR_b⟩ := hT'_in_E.2 t ht x
    have hu_rough : |u t x| ≤ A_u * ε ^ lam := by
      calc |u t x| ≤ B_u := hu_b
        _ ≤ 2 * B_u := by linarith
        _ = A_u * ε ^ lam := by dsimp [A_u, B_u]; ring
    exact ⟨hu_b, hR_b, hc_eps hε hε_le₁ hu_rough⟩
  refine ⟨htight_T', fun t ht ↦ hE_eps hε hε_le₂ ht hT'_le hsol hsupp hinit hφ_diff hφ_int hI_le
    (fun s hs x ↦ ⟨(htight_T' s hs x).2.2.1, (htight_T' s hs x).2.2.2.1,
      (htight_T' s hs x).2.2.2.2.2.2⟩)
    (fun s hs x ↦ by
      calc |riemannR c u s x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam :=
            (htight_T' s hs x).2.1
        _ ≤ 2 * bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by
            have : 0 ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam := by positivity
            linarith)⟩

end ContinuityBootstrap

end Papers.arxiv_2203_04807
