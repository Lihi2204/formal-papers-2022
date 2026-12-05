module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.Defs
public import Papers.arxiv_2203_10055.CentrifugalKernel
public import Papers.arxiv_2203_10055.CentrifugalFresnel
public import PaperLib.Analysis.CylinderFunction.HalfPlaneBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Centrifugal Schrödinger Green's Functions (Propositions 5.1 and 5.2)

This module formalizes Propositions 5.1 and 5.2 (Subsection 5.1, *Centrifugal potential*,
`main.tex:849-1029`) of Peter Schlosser, *Time evolution of superoscillations for the Schrödinger
equation in `ℝ \ {0}`*, `arXiv:2203.10055v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2203.10055».centrifugalOrder`: the order parameter `ν(λ) = (1 / 4 + λ)^{1 / 2}`.
* `Papers.«arxiv-2203.10055».centrifugalHankelGreen`: attractive (`λ < 0`) Hankel Green's
  function (`Eq_G_centrifugal_Hankel`).
* `Papers.«arxiv-2203.10055».centrifugalBesselGreen`: repulsive (`λ > 0`) Bessel Green's
  function (`Eq_G_centrifugal_Bessel`).
* `Papers.«arxiv-2203.10055».prop_centrifugal_hankel_easyGreensAssumptionsAt` and
  `Papers.«arxiv-2203.10055».prop_centrifugal_hankel_easyGreensAssumptions`: Proposition 5.1.
* `Papers.«arxiv-2203.10055».prop_centrifugal_bessel_greensAssumptions`: Proposition 5.2.

## Source correspondence

* `main.tex:857-933` (`prop_Example_centrifugal_Hankel`, `Eq_G_centrifugal_Hankel`) —
  `centrifugalHankelGreen`, `prop_centrifugal_hankel_easyGreensAssumptionsAt`,
  `prop_centrifugal_hankel_easyGreensAssumptions`.
* `main.tex:865-871`, `935-1028` (`prop_Example_centrifugal_Bessel`,
  `Eq_G_centrifugal_Bessel`) — `centrifugalBesselGreen`,
  `prop_centrifugal_bessel_greensAssumptions`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval

namespace Papers.arxiv_2203_10055

/-! ### Centrifugal order parameter `ν(λ)` and kernel definitions -/

/-- The centrifugal order parameter `ν(λ) = (1 / 4 + λ)^{1 / 2} : ℂ`. -/
def centrifugalOrder (lam : ℝ) : ℂ :=
  ((1 / 4 + lam : ℝ) : ℂ) ^ (1 / 2 : ℂ)

theorem centrifugalOrder_def (lam : ℝ) :
    centrifugalOrder lam = ((1 / 4 + lam : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by rfl

theorem centrifugalOrder_sq (lam : ℝ) :
    (centrifugalOrder lam) ^ 2 = ((1 / 4 + lam : ℝ) : ℂ) := by
  dsimp only [centrifugalOrder]
  set w : ℂ := ((1 / 4 + lam : ℝ) : ℂ)
  by_cases hw : w = 0
  · rw [hw, Complex.zero_cpow (by norm_num), zero_pow (by norm_num)]
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log w * (1 / 2 : ℂ)) = Complex.log w := by
      push_cast; ring
    rw [hmul, Complex.exp_log hw]

theorem centrifugalOrder_of_neg_quarter_le {lam : ℝ} (hlam : -(1 / 4 : ℝ) ≤ lam) :
    centrifugalOrder lam = (Real.sqrt (1 / 4 + lam) : ℂ) := by
  rw [centrifugalOrder_def, centrifugal_ofReal_cpow_half (by linarith)]

theorem centrifugalOrder_re_strip_of_neg {lam : ℝ} (hlam : lam < 0) :
    0 ≤ (centrifugalOrder lam).re ∧ (centrifugalOrder lam).re < 1 / 2 := by
  by_cases hq : -(1 / 4 : ℝ) ≤ lam
  · rw [centrifugalOrder_of_neg_quarter_le hq, Complex.ofReal_re]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · push Not at hq
    set r : ℝ := -(1 / 4 + lam)
    have hr : 0 < r := by dsimp [r]; linarith
    have hw : ((1 / 4 + lam : ℝ) : ℂ) = (-r : ℂ) := by
      dsimp [r]; push_cast; ring
    have hw_ne : (-r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
    have harg : ((-r : ℂ)).arg = Real.pi := by
      simpa using Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)
    have hlog : Complex.log (-r : ℂ) = (Real.log r : ℂ) + Real.pi * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, Real.norm_eq_abs, abs_of_pos hr]
      · simp [Complex.log_im, harg]
    have hval : centrifugalOrder lam = (Real.sqrt r : ℂ) * Complex.I := by
      rw [centrifugalOrder_def, hw, Complex.cpow_def_of_ne_zero hw_ne, hlog, add_mul,
        Complex.exp_add, show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr,
        show (Real.log r : ℂ) * (1 / 2 : ℂ) = ((Real.log r * (1 / 2) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_exp]
    rw [hval]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero]
    norm_num

theorem centrifugalOrder_gt_half_of_pos {lam : ℝ} (hlam : 0 < lam) :
    1 / 2 < (centrifugalOrder lam).re ∧ (centrifugalOrder lam).im = 0 := by
  rw [centrifugalOrder_of_neg_quarter_le (by linarith), Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Green's function of the attractive centrifugal potential `V(t, x) = λ / x^2` (`λ < 0`),
`G(t, x, y) = (Θ(x y) √(x y)) / (4 i^{ν + 1} t) exp(-(x^2 + y^2)/(4 i t)) H_ν^{(2)}(x y / (2 t))`
(`main.tex:858-861`, `Eq_G_centrifugal_Hankel`). -/
def centrifugalHankelGreen (lam : ℝ) (t x y : ℝ) : ℂ :=
  centrifugalCylGreen (4 * Complex.I ^ (centrifugalOrder lam + 1))
    (Complex.hankelH2 (centrifugalOrder lam)) t x y

theorem centrifugalHankelGreen_def (lam t x y : ℝ) :
    centrifugalHankelGreen lam t x y =
      centrifugalCylGreen (4 * Complex.I ^ (centrifugalOrder lam + 1))
        (Complex.hankelH2 (centrifugalOrder lam)) t x y := by rfl

/-- Green's function of the repulsive centrifugal potential `V(t, x) = λ / x^2` (`λ > 0`),
`G(t, x, y) = (Θ(x y) √(x y)) / (2 i^{ν + 1} t) exp(-(x^2 + y^2)/(4 i t)) J_ν(x y / (2 t))`
(`main.tex:866-869`, `Eq_G_centrifugal_Bessel`). -/
def centrifugalBesselGreen (lam : ℝ) (t x y : ℝ) : ℂ :=
  centrifugalCylGreen (2 * Complex.I ^ (centrifugalOrder lam + 1))
    (Complex.besselJ (centrifugalOrder lam)) t x y

theorem centrifugalBesselGreen_def (lam t x y : ℝ) :
    centrifugalBesselGreen lam t x y =
      centrifugalCylGreen (2 * Complex.I ^ (centrifugalOrder lam + 1))
        (Complex.besselJ (centrifugalOrder lam)) t x y := by rfl

/-! ### Common phase and exponential-modulus helpers -/

private lemma I_cpow_ne_zero (μ : ℂ) : Complex.I ^ μ ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
  exact Complex.exp_ne_zero _

private lemma norm_exp_I_mul_mul_exp_im (w : ℂ) :
    ‖Complex.exp (Complex.I * w)‖ * Real.exp w.im = 1 := by
  rw [Complex.norm_exp, show (Complex.I * w).re = -w.im by simp, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

private lemma arg_w_re_pos {t x : ℝ} {z : ℂ} (ht : 0 < t) (hxz : 0 < x * z.re) :
    0 < (((x : ℂ) * z) / (2 * (t : ℂ))).re := by
  rw [show ((x : ℂ) * z) / (2 * (t : ℂ)) = ((x / (2 * t) : ℝ) : ℂ) * z by
    push_cast; ring, Complex.re_ofReal_mul]
  nlinarith [div_pos hxz (mul_pos two_pos ht),
    show x / (2 * t) * z.re = (x * z.re) / (2 * t) by ring]

private lemma arg_w_im {t x : ℝ} {z : ℂ} :
    (((x : ℂ) * z) / (2 * (t : ℂ))).im = (x * z.im) / (2 * t) := by
  rw [show ((x : ℂ) * z) / (2 * (t : ℂ)) = ((x / (2 * t) : ℝ) : ℂ) * z by
    push_cast; ring, Complex.im_ofReal_mul]
  ring

private lemma inv_sqrt_I_mul_pi :
    ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ =
      (1 / ((Complex.I : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) := by
  rw [one_div, mul_comm Complex.I (Real.pi : ℂ)]
  rw [show ((Real.pi : ℂ) * Complex.I) ^ (2 : ℂ)⁻¹ =
      ((Real.pi : ℂ) * Complex.I) ^ (1 / 2 : ℂ) by norm_num]
  rw [centrifugal_ofReal_mul_cpow_half Real.pi_pos.le Complex.I, mul_comm]
  norm_num

private lemma exp_phase_mul_sqrt_I (ν : ℂ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * ν / 2 + Complex.I * (Real.pi : ℂ) / 4) =
      Complex.I ^ (ν + 1) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
  rw [eq_div_iff centrifugal_sqrt_I_ne_zero, centrifugal_sqrt_I_eq_exp,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, ← Complex.exp_add]
  congr 1; ring

/-! ### Proposition 5.1: Attractive centrifugal potential (`λ < 0`) -/

/-- **Proposition 5.1 (`prop_Example_centrifugal_Hankel`)**, parameter-explicit form: for `λ < 0`
and any `α ∈ (0, π / 2)` and `h > 0`, `centrifugalHankelGreen lam` satisfies the simplified
Green's function assumptions on `D_{α,h}` (`main.tex:857-933`) with `M = 1` and `N = 0`. -/
theorem prop_centrifugal_hankel_easyGreensAssumptionsAt {lam α h : ℝ} (hlam : lam < 0)
    (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hh : 0 < h) :
    SatisfiesEasyGreensAssumptionsAt α h ⊤ (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalHankelGreen lam) := by
  set ν : ℂ := centrifugalOrder lam
  set c : ℂ := 4 * Complex.I ^ (ν + 1)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (I_cpow_ne_zero (ν + 1))
  obtain ⟨hν0, hν1⟩ := centrifugalOrder_re_strip_of_neg hlam
  obtain ⟨C, hC0, hH_bd⟩ := Complex.exists_norm_hankelH2_le_of_re_pos hν0 hν1
  obtain ⟨D, hD0, hdH_bd⟩ := Complex.exists_norm_deriv_hankelH2_le_of_re_pos hν0 hν1
  have hcore : SatisfiesGreensCoreOn (extendedSector α h) ⊤
      (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalCylGreen c (Complex.hankelH2 ν))
      (centrifugalCylExt c (Complex.hankelH2 ν)) (fun t ↦ 1 / (4 * t)) := by
    refine centrifugal_satisfiesGreensCoreOn hc (centrifugalOrder_sq lam)
      (centrifugal_extendedSector_subset_re_ne_zero hα h)
      (Complex.analyticOnNhd_hankelH2 ν)
      (fun _ hw ↦ Complex.sq_mul_deriv_deriv_hankelH2_add ν hw)
      (Complex.tendsto_cpow_half_mul_hankelH2_nhdsWithin_zero_re_pos hν0 hν1)
      hC0 hD0 hD0 ?_ ?_
    · intro t ht x z _ hxz
      set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
      have hw_re : 0 < w.re := arg_w_re_pos ht hxz
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (Or.inl hw_re))
      have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hw_pos
      calc ‖w ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * w) * Complex.hankelH2 ν w‖
          = Real.sqrt ‖w‖ * ‖Complex.exp (Complex.I * w)‖ * ‖Complex.hankelH2 ν w‖ := by
            rw [norm_mul, norm_mul, centrifugal_norm_cpow_half]
        _ ≤ Real.sqrt ‖w‖ * ‖Complex.exp (Complex.I * w)‖ *
              (C / Real.sqrt ‖w‖ * Real.exp w.im) :=
            mul_le_mul_of_nonneg_left (hH_bd w hw_re) (by positivity)
        _ = C * (‖Complex.exp (Complex.I * w)‖ * Real.exp w.im) := by
            field_simp [hsqrt_pos.ne']
        _ = C := by rw [norm_exp_I_mul_mul_exp_im, mul_one]
    · intro t ht x z _ hxz
      set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
      have hw_re : 0 < w.re := arg_w_re_pos ht hxz
      calc ‖Complex.exp (Complex.I * w) * deriv (Complex.hankelH2 ν) w‖
          = ‖Complex.exp (Complex.I * w)‖ * ‖deriv (Complex.hankelH2 ν) w‖ := norm_mul _ _
        _ ≤ ‖Complex.exp (Complex.I * w)‖ *
              (D * (1 / Real.sqrt ‖w‖ + 1 / ‖w‖ ^ (3 / 2 : ℝ)) * Real.exp w.im) :=
            mul_le_mul_of_nonneg_left (hdH_bd w hw_re) (norm_nonneg _)
        _ = (‖Complex.exp (Complex.I * w)‖ * Real.exp w.im) *
              (D / Real.sqrt ‖w‖ + D / ‖w‖ ^ (3 / 2 : ℝ)) := by ring
        _ = D / Real.sqrt ‖w‖ + D / ‖w‖ ^ (3 / 2 : ℝ) := by
            rw [norm_exp_I_mul_mul_exp_im, one_mul]
  rw [satisfiesEasyGreensAssumptionsAt_def]
  refine ⟨hα, hh, centrifugalCylExt c (Complex.hankelH2 ν), fun t ↦ 1 / (4 * t), hcore,
    fun x hx ↦ ?_⟩
  obtain ⟨C₁, hC₁, hrem⟩ := Complex.exists_norm_hankelH2_sub_lead_le ν
  have hx2 : 0 < x ^ 2 := sq_pos_iff.mpr hx
  have hsqrt_xx : Real.sqrt (x * x) = |x| := Real.sqrt_mul_self_eq_abs x
  have hc_eq : (4 : ℂ) * Complex.I ^ (ν + 1) = c := rfl
  let lead : ℂ → ℂ := fun w ↦
    ((2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-Complex.I * (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))
  have hmaj : Tendsto (fun t : ℝ ↦
      (|x| / (2 * ‖Complex.I ^ (ν + 1)‖ * Real.sqrt t)) * C₁ *
        (x ^ 2 / (2 * t)) ^ (-(3 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hInu_norm : ‖Complex.I ^ (ν + 1)‖ ≠ 0 :=
      (norm_pos_iff.mpr (I_cpow_ne_zero (ν + 1))).ne'
    have hcoeff : ∀ t > (0 : ℝ),
        (|x| / (2 * ‖Complex.I ^ (ν + 1)‖ * Real.sqrt t)) * C₁ *
            (x ^ 2 / (2 * t)) ^ (-(3 / 2 : ℝ)) =
          (Real.sqrt 2 * C₁ / (‖Complex.I ^ (ν + 1)‖ * x ^ 2)) * t := by
      intro t ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hr : (x ^ 2 / (2 * t)) ^ (-(3 / 2 : ℝ)) =
          (2 * t) ^ (3 / 2 : ℝ) / (x ^ 2) ^ (3 / 2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
          inv_div]
      have hx_cube : (x ^ 2) ^ (3 / 2 : ℝ) = |x| ^ 3 := by
        rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x),
          ← Real.rpow_natCast |x| 3]
        norm_num
      have h2t_pow : (2 * t) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * (t * Real.sqrt t) := by
        rw [Real.mul_rpow (by norm_num) ht.le,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow,
          Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hr, hx_cube, h2t_pow, ← sq_abs x]
      field_simp [hInu_norm, hst.ne', (abs_pos.mpr hx).ne']
    have hlin : Tendsto (fun t : ℝ ↦
        (Real.sqrt 2 * C₁ / (‖Complex.I ^ (ν + 1)‖ * x ^ 2)) * t) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Continuous (fun t : ℝ ↦
          (Real.sqrt 2 * C₁ / (‖Complex.I ^ (ν + 1)‖ * x ^ 2)) * t) := by fun_prop
      simpa using h0.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    exact hlin.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hcoeff t ht).symm)
  have hdiff : Tendsto (fun t : ℝ ↦
      centrifugalHankelGreen lam t x x / (Real.sqrt (1 / (4 * t)) : ℂ) -
        ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ x ^ 2 / 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by positivity : (0 : ℝ) < x ^ 2 / 2))
    filter_upwards [self_mem_nhdsWithin, hev_t] with t (ht : 0 < t) htx
    set ax : ℝ := |x|
    set w : ℂ := ((x ^ 2 / (2 * t) : ℝ) : ℂ)
    have hw_re : 0 < w.re := by simp only [w, Complex.ofReal_re]; positivity
    have hw_norm : 1 ≤ ‖w‖ := by
      simp only [w, Complex.norm_of_nonneg (by positivity : 0 ≤ x ^ 2 / (2 * t))]
      exact (one_le_div (by positivity)).mpr (by linarith)
    have hrem_w := hrem w hw_re hw_norm
    rw [Complex.ofReal_im, Real.exp_zero, mul_one,
      show ‖w‖ = x ^ 2 / (2 * t) from
        Complex.norm_of_nonneg (by positivity : 0 ≤ x ^ 2 / (2 * t))] at hrem_w
    have hsqrt_pi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsqrt_t0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_t.ne'
    have hsqrt_a : Real.sqrt (1 / (4 * t)) = 1 / (2 * Real.sqrt t) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    have hexp_eq :
        Complex.exp (-(((x ^ 2 + x ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) =
          Complex.exp (Complex.I * w) := by
      congr 1
      dsimp only [w]
      push_cast
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht.ne']
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hlead_eq :
        (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
            Complex.exp (Complex.I * w) * lead w =
          ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := by
      have hroot_w : (2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ) =
          (2 * (Real.sqrt t : ℂ)) / ((Real.sqrt Real.pi : ℂ) * (ax : ℂ)) := by
        have hval : 2 / ((Real.pi : ℂ) * w) =
            ((4 * t / (Real.pi * x ^ 2) : ℝ) : ℂ) := by
          dsimp only [w]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
            Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr hx]
          ring
        rw [hval, centrifugal_ofReal_cpow_half (by positivity),
          Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq_eq_abs,
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
        push_cast; rfl
      have hexp_prod :
          Complex.exp (Complex.I * w) *
              Complex.exp (-Complex.I * (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) =
            Complex.I ^ (ν + 1) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
        rw [← Complex.exp_add, show Complex.I * w +
            (-Complex.I * (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) =
            Complex.I * (Real.pi : ℂ) * ν / 2 + Complex.I * (Real.pi : ℂ) / 4 by ring,
          exp_phase_mul_sqrt_I]
      have hxabs0 : (ax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
      have htsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
      dsimp only [lead]
      calc (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
              Complex.exp (Complex.I * w) *
              ((2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ) *
                Complex.exp (-Complex.I * (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)))
          = (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
              (2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ) *
              (Complex.exp (Complex.I * w) *
                Complex.exp (-Complex.I * (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))) := by
            ring
        _ = (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
              ((2 * (Real.sqrt t : ℂ)) / ((Real.sqrt Real.pi : ℂ) * (ax : ℂ))) *
              (Complex.I ^ (ν + 1) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)) := by
            rw [hroot_w, hexp_prod]
        _ = 1 / ((Complex.I : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
            rw [← htsq]
            field_simp [I_cpow_ne_zero (ν + 1), centrifugal_sqrt_I_ne_zero, hsqrt_t0, hxabs0,
              hsqrt_pi0]
        _ = ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := inv_sqrt_I_mul_pi.symm
    have hsplit :
        centrifugalHankelGreen lam t x x / (Real.sqrt (1 / (4 * t)) : ℂ) -
            ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ =
          (((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) *
            Complex.exp (Complex.I * w)) * (Complex.hankelH2 ν w - lead w) := by
      have htsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
      have hpref_eq :
          (((ax : ℂ) / (c * (t : ℂ))) / (Real.sqrt (1 / (4 * t)) : ℂ)) =
            ((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) := by
        rw [hsqrt_a]; push_cast
        dsimp only [c]; rw [← htsq]
        field_simp [I_cpow_ne_zero (ν + 1), hsqrt_t0]
        ring
      have hpref_eq2 :
          ((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) =
            (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) := by
        rw [← htsq]; field_simp [I_cpow_ne_zero (ν + 1), hsqrt_t0]
      have hxx_pos : 0 < x * x := by simpa [sq] using hx2
      have hxx_w : ((x * x / (2 * t) : ℝ) : ℂ) = w := by dsimp only [w]; rw [sq]
      rw [centrifugalHankelGreen_def, centrifugalCylGreen_def, hc_eq,
        heavisideStep_of_pos hxx_pos, one_mul, hsqrt_xx, hxx_w, hexp_eq]
      calc (((ax : ℂ) / (c * (t : ℂ))) * Complex.exp (Complex.I * w) * Complex.hankelH2 ν w) /
              (Real.sqrt (1 / (4 * t)) : ℂ) -
              ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹
          = (((ax : ℂ) / (c * (t : ℂ))) / (Real.sqrt (1 / (4 * t)) : ℂ)) *
              Complex.exp (Complex.I * w) * Complex.hankelH2 ν w -
              ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := by ring
        _ = ((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) *
              Complex.exp (Complex.I * w) * Complex.hankelH2 ν w -
              (((Real.sqrt t : ℂ) * (ax : ℂ)) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
                Complex.exp (Complex.I * w) * lead w := by
            rw [hpref_eq, hlead_eq]
        _ = (((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) *
              Complex.exp (Complex.I * w)) * (Complex.hankelH2 ν w - lead w) := by
            rw [← hpref_eq2]; ring
    have hnorm_pref :
        ‖(((ax : ℂ) / (2 * (Complex.I ^ (ν + 1) * (Real.sqrt t : ℂ)))) *
          Complex.exp (Complex.I * w))‖ =
          ax / (2 * ‖Complex.I ^ (ν + 1)‖ * Real.sqrt t) := by
      have hexp1 : ‖Complex.exp (Complex.I * w)‖ = 1 := by
        have hw_im : w.im = 0 := Complex.ofReal_im _
        rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, hw_im,
          zero_mul, one_mul, zero_sub, neg_zero, Real.exp_zero]
      rw [norm_mul, hexp1, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs,
        norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_t.le]
      dsimp only [ax]; ring
    have hpref_nonneg : 0 ≤ ax / (2 * ‖Complex.I ^ (ν + 1)‖ * Real.sqrt t) :=
      div_nonneg (abs_nonneg x)
        (mul_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) hsqrt_t.le)
    rw [hsplit, norm_mul, hnorm_pref, mul_assoc (ax / (2 * ‖Complex.I ^ (ν + 1)‖ * Real.sqrt t))]
    dsimp only [lead]
    exact mul_le_mul_of_nonneg_left hrem_w hpref_nonneg
  have hadd := hdiff.add
    (tendsto_const_nhds (x := ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹))
  rw [zero_add] at hadd
  exact hadd.congr fun t ↦ by ring

/-- **Proposition 5.1 (`prop_Example_centrifugal_Hankel`)**: for `λ < 0`,
`centrifugalHankelGreen lam` satisfies the simplified Green's function assumptions
(`main.tex:857-933`). -/
theorem prop_centrifugal_hankel_easyGreensAssumptions {lam : ℝ} (hlam : lam < 0) :
    SatisfiesEasyGreensAssumptions ⊤ (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalHankelGreen lam) := by
  rw [satisfiesEasyGreensAssumptions_def]
  exact ⟨Real.pi / 4, 1, prop_centrifugal_hankel_easyGreensAssumptionsAt hlam
    ⟨by positivity, by linarith [Real.pi_pos]⟩ zero_lt_one⟩

/-! ### Proposition 5.2: Repulsive centrifugal potential (`λ > 0`) -/

private lemma centrifugalBesselGreen_neg_neg (lam t x y : ℝ) :
    centrifugalBesselGreen lam t (-x) (-y) = centrifugalBesselGreen lam t x y := by
  simp only [centrifugalBesselGreen_def, centrifugalCylGreen_def, neg_mul_neg, neg_sq]

private lemma tendsto_centrifugalBesselGreen_integral_pos {lam x x₀ : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hxx₀ : x < x₀) {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (-x₀)..x₀, centrifugalBesselGreen lam t x y * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  set ν : ℂ := centrifugalOrder lam
  obtain ⟨hν_gt, hν_im⟩ := centrifugalOrder_gt_half_of_pos hlam
  obtain ⟨C, hC0, hrem⟩ := Complex.exists_norm_besselJ_sub_cos_le_rpow_five_fourths hν_gt
  have hInu0 : Complex.I ^ (ν + 1) ≠ 0 := I_cpow_ne_zero (ν + 1)
  have hx₀_pos : 0 < x₀ := hx.trans hxx₀
  have hsub_0x₀ : Icc 0 x₀ ⊆ Icc (-x₀) x₀ := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hφ_cont : ContinuousOn φ (Icc 0 x₀) := hφ.continuousOn.mono hsub_0x₀
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  set M : ℝ := max Mφ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let approx : ℝ → ℝ → ℂ := fun t y ↦
    ((1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))) *
      Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
      Complex.cos ((((x * y / (2 * t) : ℝ) : ℂ) -
        (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)))
  let err : ℝ → ℝ → ℂ := fun t y ↦
    (centrifugalBesselGreen lam t x y - approx t y) * φ y
  have herr_lim : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀, err t y) (𝓝[>] 0) (𝓝 0) := by
    let bound : ℝ → ℝ := fun t ↦
      4 * C * (2 * t) ^ (1 / 4 : ℝ) * M * x₀ ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ)
    have hbound_lim : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ (2 * t) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) 0 :=
          Real.continuousAt_rpow_const (0 : ℝ) (1 / 4) (Or.inr (by norm_num))
        have hlin : ContinuousAt (fun t : ℝ ↦ 2 * t) 0 := by fun_prop
        have hcomp : Tendsto (fun t : ℝ ↦ (2 * t) ^ (1 / 4 : ℝ)) (𝓝 0)
            (𝓝 ((2 * (0 : ℝ)) ^ (1 / 4 : ℝ))) :=
          ContinuousAt.comp (g := fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) (f := fun t : ℝ ↦ 2 * t)
            (by simpa using hc) hlin
        rw [mul_zero, Real.zero_rpow (by norm_num)] at hcomp
        exact hcomp.mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (fun t : ℝ ↦
          4 * C * (2 * t) ^ (1 / 4 : ℝ) * M * x₀ ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ))
          (𝓝[>] 0) (𝓝 (4 * C * 0 * M * x₀ ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ))) :=
        (((hpow.const_mul (4 * C)).mul_const M).mul_const (x₀ ^ (1 / 4 : ℝ))).div_const
          (x ^ (3 / 4 : ℝ))
      simpa [bound] using hmul
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpt : ∀ y ∈ Ioc (0 : ℝ) x₀,
        ‖err t y‖ ≤ C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ) * y ^ (-(3 / 4 : ℝ)) := by
      intro y hy
      have hy_pos : 0 < y := hy.1
      have hxy : 0 < x * y := mul_pos hx hy_pos
      set w : ℂ := ((x * y / (2 * t) : ℝ) : ℂ)
      have hw_re : 0 < w.re := by simp only [w, Complex.ofReal_re]; positivity
      have hw_norm : ‖w‖ = x * y / (2 * t) :=
        Complex.norm_of_nonneg (by positivity : 0 ≤ x * y / (2 * t))
      have hrem_w := hrem w hw_re
      rw [Complex.ofReal_im, abs_zero, Real.exp_zero, mul_one, hw_norm] at hrem_w
      have hlead_eq :
          ((2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ)) *
              Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4) =
            ((2 * (Real.sqrt t : ℂ)) / (Real.sqrt (Real.pi * x * y) : ℂ)) *
              Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4) := by
        have hval : 2 / ((Real.pi : ℂ) * w) =
            ((4 * t / (Real.pi * x * y) : ℝ) : ℂ) := by
          dsimp only [w]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
            Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr hx.ne',
            Complex.ofReal_ne_zero.mpr hy_pos.ne']
          ring
        rw [hval, centrifugal_ofReal_cpow_half (by positivity),
          Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
        push_cast; rfl
      have hdiff_eq :
          centrifugalBesselGreen lam t x y - approx t y =
            (((Real.sqrt (x * y) : ℝ) : ℂ) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
              Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
              (Complex.besselJ ν w -
                ((2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ)) *
                  Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) := by
        have hsqrt_t0 : (Real.sqrt t : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
        have htsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
        have h1 : Real.sqrt (Real.pi * x * y) = Real.sqrt Real.pi * Real.sqrt (x * y) := by
          rw [mul_assoc, Real.sqrt_mul Real.pi_pos.le]
        have h2 : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
          Real.sqrt_mul Real.pi_pos.le t
        rw [centrifugalBesselGreen_def, centrifugalCylGreen_def,
          heavisideStep_of_pos hxy, one_mul, hlead_eq]
        dsimp only [approx]
        have hlead_simp :
            ((Real.sqrt (x * y) : ℂ) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
                Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
                ((2 * (Real.sqrt t : ℂ) / (Real.sqrt (Real.pi * x * y) : ℂ)) *
                  Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) =
              1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ)) *
                Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
                Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4) := by
          have hsxy0 : (Real.sqrt (x * y) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hxy).ne'
          have hspi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
          rw [h1, h2, ← htsq]
          push_cast
          field_simp [hInu0, hsqrt_t0, hspi0, hsxy0]
        rw [mul_sub, hlead_simp]
      have hnorm_pref :
          ‖(((Real.sqrt (x * y) : ℝ) : ℂ) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
              Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))))‖ =
            Real.sqrt (x * y) / (2 * t) := by
        have hI_norm : ‖Complex.I ^ (ν + 1)‖ = 1 := by
          rw [Complex.norm_cpow_of_ne_zero Complex.I_ne_zero, Complex.norm_I,
            Real.one_rpow, Complex.arg_I,
            show (ν + 1).im = 0 by dsimp [ν]; simp [hν_im], mul_zero, Real.exp_zero, div_one]
        have hexp_norm :
            ‖Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))).re = 0 := by
            rw [show -(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))) =
                (((x ^ 2 + y ^ 2) / (4 * t) : ℝ) : ℂ) * Complex.I by
              push_cast
              field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht.ne']
              ring_nf
              simp only [Complex.I_sq]
              ring]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
              mul_zero, zero_mul, sub_zero]
          rw [hre, Real.exp_zero]
        rw [norm_mul, hexp_norm, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, norm_mul,
          Complex.norm_ofNat, hI_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hpow_alg :
          (Real.sqrt (x * y) / (2 * t)) * (C / (x * y / (2 * t)) ^ (5 / 4 : ℝ)) =
            C * (2 * t) ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ) * y ^ (-(3 / 4 : ℝ)) := by
        have hr1 : (x * y / (2 * t)) ^ (5 / 4 : ℝ) =
            x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) / (2 * t) ^ (5 / 4 : ℝ) := by
          rw [Real.div_rpow hxy.le (by positivity), Real.mul_rpow hx.le hy_pos.le]
        have hsxy : Real.sqrt (x * y) = x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow hx.le hy_pos.le]
        have hx_sub : x ^ (1 / 2 : ℝ) / x ^ (5 / 4 : ℝ) = (x ^ (3 / 4 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
            show (1 / 2 : ℝ) + -(5 / 4) = -(3 / 4) by norm_num, Real.rpow_neg hx.le]
        have hy_sub : y ^ (1 / 2 : ℝ) / y ^ (5 / 4 : ℝ) = y ^ (-(3 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hy_pos.le, ← Real.rpow_add hy_pos,
            show (1 / 2 : ℝ) + -(5 / 4) = -(3 / 4) by norm_num]
        have ht_sub : (2 * t) ^ (5 / 4 : ℝ) / (2 * t) = (2 * t) ^ (1 / 4 : ℝ) := by
          have h2t : 0 < 2 * t := by positivity
          rw [div_eq_iff h2t.ne']
          symm
          calc (2 * t) ^ (1 / 4 : ℝ) * (2 * t)
              = (2 * t) ^ (1 / 4 : ℝ) * (2 * t) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (2 * t) ^ (1 / 4 + 1 : ℝ) := (Real.rpow_add h2t _ _).symm
            _ = (2 * t) ^ (5 / 4 : ℝ) := by norm_num
        rw [hr1, hsxy]
        have hx34 : x ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have hx54 : x ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have hy54 : y ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
        have h2t54 : (2 * t) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hdiv_eq :
            (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) / (2 * t)) *
                (C / (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) / (2 * t) ^ (5 / 4 : ℝ))) =
              C * ((2 * t) ^ (5 / 4 : ℝ) / (2 * t)) * (x ^ (1 / 2 : ℝ) / x ^ (5 / 4 : ℝ)) *
                (y ^ (1 / 2 : ℝ) / y ^ (5 / 4 : ℝ)) := by
          field_simp [ht.ne', hx54, hy54, h2t54]
        rw [hdiv_eq, ht_sub, hx_sub, hy_sub]
        field_simp [hx34]
      have hφ_bd : ‖φ y‖ ≤ M := (hMφ y ⟨hy.1.le, hy.2⟩).trans (le_max_left Mφ 0)
      dsimp only [err]
      rw [norm_mul, hdiff_eq, norm_mul, hnorm_pref]
      calc (Real.sqrt (x * y) / (2 * t)) *
              ‖Complex.besselJ ν w -
                ((2 / ((Real.pi : ℂ) * w)) ^ (1 / 2 : ℂ)) *
                  Complex.cos (w - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)‖ * ‖φ y‖
          ≤ (Real.sqrt (x * y) / (2 * t)) * (C / (x * y / (2 * t)) ^ (5 / 4 : ℝ)) * M := by
            gcongr
        _ = C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ) * y ^ (-(3 / 4 : ℝ)) := by
            rw [hpow_alg]; ring
    have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(3 / 4 : ℝ))) volume 0 x₀ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_bd : IntervalIntegrable
        (fun y : ℝ ↦ C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ) * y ^ (-(3 / 4 : ℝ)))
        volume 0 x₀ :=
      hint_rpow.const_mul _
    calc ‖∫ y in (0 : ℝ)..x₀, err t y‖
        ≤ ∫ y in (0 : ℝ)..x₀,
            C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ) * y ^ (-(3 / 4 : ℝ)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx₀_pos.le ?_ hint_bd
          exact Eventually.of_forall hpt
      _ = (C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ)) *
            ∫ y in (0 : ℝ)..x₀, y ^ (-(3 / 4 : ℝ)) :=
          intervalIntegral.integral_const_mul _ _
      _ = (C * (2 * t) ^ (1 / 4 : ℝ) * M / x ^ (3 / 4 : ℝ)) *
            (4 * x₀ ^ (1 / 4 : ℝ)) := by
          rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
          have hz : (0 : ℝ) ^ (-(3 / 4 : ℝ) + 1) = 0 := by
            rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
            exact Real.zero_rpow (by norm_num)
          rw [hz, sub_zero, show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
          ring
      _ = bound t := by dsimp only [bound]; ring
  have hcos_lim : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀, approx t y * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
    simpa [approx] using centrifugal_tendsto_cos_approx_integral hx hxx₀ ν hφ
  have hG_int_on : ∀ t > (0 : ℝ),
      IntervalIntegrable (fun y ↦ centrifugalBesselGreen lam t x y * φ y) volume 0 x₀ := by
    intro t ht
    have hG_cont :
        ContinuousOn (fun y : ℝ ↦ centrifugalBesselGreen lam t x y * φ y) (Icc 0 x₀) := by
      intro y hy
      have hG_eq : EqOn (fun u ↦ centrifugalBesselGreen lam t x u)
          (fun u ↦ ((Real.sqrt x : ℂ) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
            (Real.sqrt u : ℂ) *
            Complex.exp (-(((x ^ 2 + u ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
            Complex.besselJ ν (((x * u / (2 * t) : ℝ) : ℂ))) (Ici 0) := by
        intro u hu
        rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
        · simp [centrifugalBesselGreen_def, centrifugalCylGreen_def]
        · have hxu : 0 < x * u := mul_pos hx hu_pos
          change centrifugalBesselGreen lam t x u = _
          rw [centrifugalBesselGreen_def, centrifugalCylGreen_def, heavisideStep_of_pos hxu,
            one_mul, Real.sqrt_mul hx.le]
          push_cast; ring
      have hc1 : ContinuousOn (fun u : ℝ ↦
          ((Real.sqrt x : ℂ) / (2 * Complex.I ^ (ν + 1) * (t : ℂ))) *
            (Real.sqrt u : ℂ) *
            Complex.exp (-(((x ^ 2 + u ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))))) (Ici 0) := by
        refine (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).mul
          (Complex.continuous_exp.comp ?_) |>.continuousOn
        fun_prop
      have hcJ : ContinuousOn (fun u : ℝ ↦ Complex.besselJ ν (((x * u / (2 * t) : ℝ) : ℂ)))
          (Ici 0) := by
        intro u hu
        rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
        · have hJ_lim : Tendsto (fun w : ℂ ↦ Complex.besselJ ν w)
              (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) :=
            Complex.tendsto_besselJ_nhdsWithin_zero_re_pos (by linarith)
          have hJ_zero : Complex.besselJ ν 0 = 0 := by
            rw [Complex.besselJ_zero]
            exact ite_eq_right_iff.mpr fun h ↦ by
              exfalso; have : (ν : ℂ).re = 0 := by rw [h]; rfl
              linarith
          have hmap : Tendsto (fun v : ℝ ↦ ((x * v / (2 * t) : ℝ) : ℂ)) (𝓝[>] 0)
              (𝓝[{w : ℂ | 0 < w.re}] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · simpa using ((by fun_prop : Continuous fun v : ℝ ↦
                ((x * v / (2 * t) : ℝ) : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
              simp only [Complex.ofReal_re]
              positivity
          have hlim_pos := hJ_lim.comp hmap
          have heq_Ioi : (𝓝[Ici (0 : ℝ)] 0 : Filter ℝ) =
              pure (0 : ℝ) ⊔ (𝓝[>] (0 : ℝ)) := by
            rw [← insert_Ioi, nhdsWithin_insert]
          rw [ContinuousWithinAt, heq_Ioi, tendsto_sup]
          have hzero_arg : ((x * (0 : ℝ) / (2 * t) : ℝ) : ℂ) = 0 := by simp
          rw [hzero_arg, hJ_zero]
          refine ⟨?_, hlim_pos⟩
          simpa [hzero_arg, hJ_zero] using (tendsto_pure_nhds (fun u : ℝ ↦
            Complex.besselJ ν (((x * u / (2 * t) : ℝ) : ℂ))) 0)
        · have hw : ((x * u / (2 * t) : ℝ) : ℂ) ∈ Complex.slitPlane :=
            Complex.ofReal_mem_slitPlane.mpr (by positivity)
          have hc_arg : ContinuousAt (fun v : ℝ ↦ ((x * v / (2 * t) : ℝ) : ℂ)) u := by fun_prop
          exact ((Complex.analyticOnNhd_besselJ ν _ hw).continuousAt.comp
            (f := fun v : ℝ ↦ ((x * v / (2 * t) : ℝ) : ℂ)) hc_arg).continuousWithinAt
      have hG_Ici : ContinuousOn (fun u ↦ centrifugalBesselGreen lam t x u) (Ici 0) :=
        (hc1.mul hcJ).congr fun u hu ↦ by
          dsimp only [Pi.mul_apply]
          exact hG_eq hu
      exact (hG_Ici.mono (fun u (hu : u ∈ Icc 0 x₀) ↦ hu.1) y hy).mul (hφ_cont y hy)
    exact hG_cont.intervalIntegrable_of_Icc hx₀_pos.le
  have h0_x₀ : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀, centrifugalBesselGreen lam t x y * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
    have hsum_lim := herr_lim.add hcos_lim
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint_G := hG_int_on t ht
    have hint_approx : IntervalIntegrable (fun y ↦ approx t y * φ y) volume 0 x₀ := by
      have hc : ContinuousOn (fun y ↦ approx t y * φ y) (Icc 0 x₀) := by
        refine ContinuousOn.mul ?_ hφ_cont
        dsimp only [approx]
        fun_prop
      exact hc.intervalIntegrable_of_Icc hx₀_pos.le
    have hadd := intervalIntegral.integral_add (hint_G.sub hint_approx) hint_approx
    have hcongr :
        (∫ y in (0 : ℝ)..x₀, (centrifugalBesselGreen lam t x y * φ y - approx t y * φ y)) =
          ∫ y in (0 : ℝ)..x₀, err t y :=
      intervalIntegral.integral_congr fun y _ ↦ by dsimp only [err]; ring
    rw [← hcongr, ← hadd]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  refine h0_x₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hzero : ∫ y in (-x₀)..(0 : ℝ), centrifugalBesselGreen lam t x y * φ y = 0 := by
    have hz := intervalIntegral.integral_congr (μ := volume) (a := -x₀) (b := 0)
      (f := fun y ↦ centrifugalBesselGreen lam t x y * φ y) (g := fun _ ↦ (0 : ℂ)) fun y hy ↦ ?_
    · rw [hz, intervalIntegral.integral_zero]
    · rw [uIcc_of_le (by linarith : -x₀ ≤ 0)] at hy
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le hy.2
      simp [centrifugalBesselGreen_def, centrifugalCylGreen_def, heavisideStep_of_nonpos hxy]
  have hint_0 : IntervalIntegrable (fun y ↦ centrifugalBesselGreen lam t x y * φ y)
      volume (-x₀) 0 := by
    refine (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume (-x₀) 0).congr
      ?_
    intro y hy
    rw [uIoc_of_le (by linarith : -x₀ ≤ 0)] at hy
    have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le hy.2
    simp [centrifugalBesselGreen_def, centrifugalCylGreen_def, heavisideStep_of_nonpos hxy]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0 (hG_int_on t ht), hzero, zero_add]

/-- **Proposition 5.2 (`prop_Example_centrifugal_Bessel`)**: for `λ > 0`,
`centrifugalBesselGreen lam` satisfies Assumption 3.1 (`SatisfiesGreensAssumptions`,
`main.tex:865-871`, `935-1028`) with `M = 1` and `N = 0`. -/
theorem prop_centrifugal_bessel_greensAssumptions {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesGreensAssumptions ⊤ (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalBesselGreen lam) := by
  set ν : ℂ := centrifugalOrder lam
  set c : ℂ := 2 * Complex.I ^ (ν + 1)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (I_cpow_ne_zero (ν + 1))
  obtain ⟨hν_gt, _⟩ := centrifugalOrder_gt_half_of_pos hlam
  obtain ⟨D, hD0, hJ_bd⟩ := Complex.exists_norm_besselJ_le_of_re_pos (by linarith : 1 / 2 ≤ ν.re)
  obtain ⟨E, hE0, hdJ_bd⟩ := Complex.exists_norm_deriv_besselJ_le_of_re_pos hν_gt
  have hα : Real.pi / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hJ_zero : Tendsto (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * Complex.besselJ ν w)
      (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) := by
    have hpow0 : Tendsto (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt : Tendsto (fun w : ℂ ↦ Real.sqrt ‖w‖) (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : ℂ)
        change Tendsto (fun w : ℂ ↦ Real.sqrt ‖w‖) (𝓝 (0 : ℂ)) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) at h0
        rw [norm_zero, Real.sqrt_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact hsqrt.congr fun w ↦ (centrifugal_norm_cpow_half w).symm
    have hJ0 : Tendsto (Complex.besselJ ν) (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) :=
      Complex.tendsto_besselJ_nhdsWithin_zero_re_pos (by linarith)
    simpa using hpow0.mul hJ0
  have hcore : SatisfiesGreensCoreOn (doubleSector (Real.pi / 4)) ⊤
      (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalCylGreen c (Complex.besselJ ν))
      (centrifugalCylExt c (Complex.besselJ ν)) (fun t ↦ 1 / (4 * t)) := by
    refine centrifugal_satisfiesGreensCoreOn hc (centrifugalOrder_sq lam)
      (centrifugal_doubleSector_subset_re_ne_zero hα)
      (Complex.analyticOnNhd_besselJ ν)
      (fun _ hw ↦ Complex.sq_mul_deriv_deriv_besselJ_add ν hw)
      hJ_zero hD0 hE0 hE0 ?_ ?_
    · intro t ht x z hz hxz
      set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
      have hw_re : 0 < w.re := arg_w_re_pos ht hxz
      have hw_im : 0 ≤ w.im := by
        rw [arg_w_im]
        exact div_nonneg (centrifugal_mul_im_nonneg_of_mem_doubleSector hα hz hxz) (by positivity)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (Or.inl hw_re))
      have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hw_pos
      calc ‖w ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * w) * Complex.besselJ ν w‖
          = Real.sqrt ‖w‖ * ‖Complex.exp (Complex.I * w)‖ * ‖Complex.besselJ ν w‖ := by
            rw [norm_mul, norm_mul, centrifugal_norm_cpow_half]
        _ ≤ Real.sqrt ‖w‖ * ‖Complex.exp (Complex.I * w)‖ *
              (D / Real.sqrt ‖w‖ * Real.exp |w.im|) :=
            mul_le_mul_of_nonneg_left (hJ_bd w hw_re) (by positivity)
        _ = D * (‖Complex.exp (Complex.I * w)‖ * Real.exp w.im) := by
            rw [abs_of_nonneg hw_im]; field_simp [hsqrt_pos.ne']
        _ = D := by rw [norm_exp_I_mul_mul_exp_im, mul_one]
    · intro t ht x z hz hxz
      set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
      have hw_re : 0 < w.re := arg_w_re_pos ht hxz
      have hw_im : 0 ≤ w.im := by
        rw [arg_w_im]
        exact div_nonneg (centrifugal_mul_im_nonneg_of_mem_doubleSector hα hz hxz) (by positivity)
      have hnonneg : 0 ≤ E / ‖w‖ ^ (3 / 2 : ℝ) := by positivity
      calc ‖Complex.exp (Complex.I * w) * deriv (Complex.besselJ ν) w‖
          = ‖Complex.exp (Complex.I * w)‖ * ‖deriv (Complex.besselJ ν) w‖ := norm_mul _ _
        _ ≤ ‖Complex.exp (Complex.I * w)‖ *
              (E / Real.sqrt ‖w‖ * Real.exp |w.im|) :=
            mul_le_mul_of_nonneg_left (hdJ_bd w hw_re) (norm_nonneg _)
        _ = (‖Complex.exp (Complex.I * w)‖ * Real.exp w.im) * (E / Real.sqrt ‖w‖) := by
            rw [abs_of_nonneg hw_im]; ring
        _ = E / Real.sqrt ‖w‖ := by rw [norm_exp_I_mul_mul_exp_im, one_mul]
        _ ≤ E / Real.sqrt ‖w‖ + E / ‖w‖ ^ (3 / 2 : ℝ) := le_add_of_nonneg_right hnonneg
  rw [satisfiesGreensAssumptions_def]
  refine ⟨Real.pi / 4, hα, centrifugalCylExt c (Complex.besselJ ν), fun t ↦ 1 / (4 * t),
    hcore, fun x hx ↦ ⟨|x| + 1, by linarith, fun φ hφ ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · set x₀ : ℝ := |x| + 1
    have hneg_x_pos : 0 < -x := neg_pos.mpr hx_neg
    have hneg_lt : -x < x₀ := by dsimp [x₀]; rw [abs_of_neg hx_neg]; linarith
    let ψ : ℝ → ℂ := fun u ↦ φ (-u)
    have hψ : ContDiffOn ℝ ⊤ ψ (Icc (-x₀) x₀) := by
      have hmap : MapsTo (fun u : ℝ ↦ -u) (Icc (-x₀) x₀) (Icc (-x₀) x₀) := fun u hu ↦
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact hφ.comp contDiff_neg.contDiffOn hmap
    have hlim := tendsto_centrifugalBesselGreen_integral_pos hlam hneg_x_pos hneg_lt hψ
    have hcongr : ∀ t : ℝ,
        (∫ u in (-x₀)..x₀, centrifugalBesselGreen lam t (-x) u * ψ u) =
          ∫ y in (-x₀)..x₀, centrifugalBesselGreen lam t x y * φ y := by
      intro t
      have h1 : (∫ u in (-x₀)..x₀, centrifugalBesselGreen lam t (-x) u * ψ u) =
          ∫ u in (-x₀)..x₀, centrifugalBesselGreen lam t x (-u) * φ (-u) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [ψ]
        rw [← centrifugalBesselGreen_neg_neg, neg_neg]
      rw [h1, intervalIntegral.integral_comp_neg (fun y ↦ centrifugalBesselGreen lam t x y * φ y)]
      simp
    simpa [ψ, hcongr] using hlim
  · have hpos_lt : x < |x| + 1 := by rw [abs_of_pos hx_pos]; linarith
    exact tendsto_centrifugalBesselGreen_integral_pos hlam hx_pos hpos_lt hφ

end Papers.arxiv_2203_10055
