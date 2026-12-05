module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09954.TrapezoidRule
public import Papers.arxiv_2210_09954.GaussLegendreRule
public import Papers.arxiv_2210_09954.EllipticConformal
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Subdivision and Conformal Maps for Periodic Nearly Singular Integrals

Formalization in Lean with standard Lean axioms of Section 3 (`\label{sec:periodic}`, Equations
(4)–(19)) and Section 5.1 (Equations (49)–(52)) of William Mitchell, Abbie Natkin, Paige
Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu, *Decomposition and conformal mapping
techniques for the quadrature of nearly singular integrals* (`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.periodicSubdivDelta`, `Papers.arxiv_2210_09954.periodicSubdivQuad`,
  `Papers.arxiv_2210_09954.equal_ellipse_of_periodicSubdivDelta`,
  `Papers.arxiv_2210_09954.abs_integral_sub_periodicSubdivQuad_le`: two-panel Gauss–Legendre
  subdivision at the equal-Bernstein-ellipse split $\delta(B)$.
* `Papers.arxiv_2210_09954.transformedPeriodicTrapezoid`,
  `Papers.arxiv_2210_09954.norm_integral_sub_transformedPeriodicTrapezoid_le`: periodic
  trapezoidal rule under a change of variables $x(t)$ on $[-\pi, \pi]$.
* `Papers.arxiv_2210_09954.jamParam`, `Papers.arxiv_2210_09954.jamMap`,
  `Papers.arxiv_2210_09954.jamMapDeriv`, `Papers.arxiv_2210_09954.jamRho`,
  `Papers.arxiv_2210_09954.jamMap_satisfies_bvp`,
  `Papers.arxiv_2210_09954.erratum1_jamDeriv_counterexample`: Tee–Trefethen Jacobi amplitude
  map, its BVP derivation, and a counterexample to the misprinted derivative formula in Eq. (11).
* `Papers.arxiv_2210_09954.bcmParam`, `Papers.arxiv_2210_09954.bcmMapComplex`,
  `Papers.arxiv_2210_09954.bcmMapDerivReal`, `Papers.arxiv_2210_09954.bcmLambdaMax`,
  `Papers.arxiv_2210_09954.bcmMapComplex_ne_singularity_of_mem_strip`: Berrut–Elefante boundary
  correspondence map and strip singularity avoidance.
* `Papers.arxiv_2210_09954.iterSinStep`, `Papers.arxiv_2210_09954.ismMap`,
  `Papers.arxiv_2210_09954.ismMapDeriv`, `Papers.arxiv_2210_09954.ismMapComplex`,
  `Papers.arxiv_2210_09954.ismHeuristicParam`,
  `Papers.arxiv_2210_09954.ismMapComplex_arcosh_inv_im`: iterated sine map and heuristic
  parameter $a = 1 + B/5 - B^{2/5}$.
* `Papers.arxiv_2210_09954.periodicBench1`–`periodicBench4`: periodic benchmark integrands.

## Source correspondence

`template.tex`:
* Section 3.1 (`\label{sec:psub}`, Eqs. (4)–(5), lines 133–156): `periodicSubdivDelta`,
  `periodicSubdivQuad`, `periodicSubdivDelta_cubic`, `equal_ellipse_of_periodicSubdivDelta`,
  `integral_neg_pi_pi_eq_subdiv`, `abs_integral_sub_periodicSubdivQuad_le`.
* Section 3.2 (`\label{sec:permaps}`, Eq. (6), lines 163–167): `transformedPeriodicTrapezoid`,
  `norm_integral_sub_transformedPeriodicTrapezoid_le`.
* Section 3.2.1 (Eqs. (7)–(12), lines 223–251): `jamParam`, `jamMap`, `jamMapDeriv`, `jamRho`,
  `jamMap_satisfies_bvp`, `jamMapDerivPaper`, `erratum1_jamDeriv_counterexample`.
* Section 3.2.2 (Eqs. (13)–(16), lines 252–261): `bcmParam`, `bcmMapComplex`, `bcmMapDerivReal`,
  `bcmLambdaMax`, `hasDerivAt_bcmMapComplex_ofReal`, `bcmMapComplex_ne_singularity_of_mem_strip`.
* Section 3.2.3 (Eqs. (17)–(19), lines 262–278): `iterSinStep`, `ismMap`, `ismMapDeriv`,
  `ismMapComplex`, `ismHeuristicParam`, `ismMapComplex_arcosh_inv_im`, `ismHeuristicParam_mem_Ioo`.
* Section 5.1 (Eqs. (49)–(52), lines 470–476): `periodicBench1`–`periodicBench4`,
  `cosh_eps_sub_cos_eq_zero_at_imag`, `cosh_one_add_cos_eq_zero_at_pi_imag`.

## Formalization Notes

* Erratum 1 (`template.tex`, Section 3.2.1, Eq. (11), line 244): Eq. (11) writes
  $x'(t) = \frac{2}{\pi} K(m)\,\mathrm{dn}(K(m)(t - 1), m)$ with $m = 4/(4 + p_y^2)$, omitting
  the $1/\pi$ scaling of $t$ and writing $t - 1$ instead of $(\pi + t)/\pi$; proved false at
  $B = p_y = 1$, $t = \pi$ in `erratum1_jamDeriv_counterexample`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2210_09954

/-! ### 1. Section 3.1: Periodic Subdivision -/

/-- Equal-ellipse subdivision point $\delta(B)$ splitting $[-\pi, \pi]$ into $[-\delta, \delta]$
and $[\delta, 2\pi - \delta]$ (Eq. (5)). -/
noncomputable def periodicSubdivDelta (B : ℝ) : ℝ :=
  (2 * B / Real.sqrt 3) *
    Real.sinh ((1 / 3 : ℝ) * Real.arsinh (3 * Real.pi * Real.sqrt 3 / (4 * B)))

theorem periodicSubdivDelta_def (B : ℝ) :
    periodicSubdivDelta B =
      (2 * B / Real.sqrt 3) *
        Real.sinh ((1 / 3 : ℝ) * Real.arsinh (3 * Real.pi * Real.sqrt 3 / (4 * B))) := by rfl

/-- Two-panel Gauss–Legendre subdivision quadrature on $[-\pi, \pi]$ at $\delta(B)$ (Eq. (4)). -/
noncomputable def periodicSubdivQuad (f : ℝ → ℝ) (B : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  let δ := periodicSubdivDelta B
  δ * gaussLegendreQuadReal (fun t ↦ f (δ * t)) n₁ +
    (Real.pi - δ) * gaussLegendreQuadReal (fun w ↦ f (Real.pi + (Real.pi - δ) * w)) n₂

theorem periodicSubdivQuad_def (f : ℝ → ℝ) (B : ℝ) (n₁ n₂ : ℕ) :
    periodicSubdivQuad f B n₁ n₂ =
      periodicSubdivDelta B * gaussLegendreQuadReal (fun t ↦ f (periodicSubdivDelta B * t)) n₁ +
        (Real.pi - periodicSubdivDelta B) *
          gaussLegendreQuadReal
            (fun w ↦ f (Real.pi + (Real.pi - periodicSubdivDelta B) * w)) n₂ := by
  rfl

@[simp, grind =]
theorem periodicSubdivQuad_zero (f : ℝ → ℝ) (B : ℝ) : periodicSubdivQuad f B 0 0 = 0 := by
  simp [periodicSubdivQuad_def]

/-- For $B > 0$, $\delta = \mathrm{periodicSubdivDelta}\,B$ solves
$2\delta^3 + 2B^2\delta - B^2\pi = 0$. -/
theorem periodicSubdivDelta_cubic {B : ℝ} (hB : 0 < B) :
    let δ := periodicSubdivDelta B
    2 * δ ^ 3 + 2 * B ^ 2 * δ - B ^ 2 * Real.pi = 0 := by
  dsimp only
  set δ := periodicSubdivDelta B
  set θ := (1 / 3 : ℝ) * Real.arsinh (3 * Real.pi * Real.sqrt 3 / (4 * B))
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsinh_eq : Real.sinh θ = Real.sqrt 3 * δ / (2 * B) := by
    have hdef : δ = (2 * B / Real.sqrt 3) * Real.sinh θ := rfl
    rw [hdef]; field_simp [hsqrt3, hB.ne']
  have hsinh3 : Real.sinh (3 * θ) = 3 * Real.pi * Real.sqrt 3 / (4 * B) := by
    rw [show 3 * θ = Real.arsinh (3 * Real.pi * Real.sqrt 3 / (4 * B)) by dsimp only [θ]; ring,
      Real.sinh_arsinh]
  rw [Real.sinh_three_mul, hsinh_eq] at hsinh3
  have hcleared :
      (4 * (Real.sqrt 3 * δ / (2 * B)) ^ 3 + 3 * (Real.sqrt 3 * δ / (2 * B))) * (4 * B ^ 3) =
      (3 * Real.pi * Real.sqrt 3 / (4 * B)) * (4 * B ^ 3) := by rw [hsinh3]
  have hlhs :
      (4 * (Real.sqrt 3 * δ / (2 * B)) ^ 3 + 3 * (Real.sqrt 3 * δ / (2 * B))) * (4 * B ^ 3) =
      Real.sqrt 3 * (6 * δ ^ 3 + 6 * B ^ 2 * δ) := by
    have hpow : (Real.sqrt 3 * δ / (2 * B)) ^ 3 =
        Real.sqrt 3 * Real.sqrt 3 ^ 2 * δ ^ 3 / (8 * B ^ 3) := by ring
    rw [hpow, hsqrt3_sq]; field_simp [hB.ne']; ring
  have hrhs :
      (3 * Real.pi * Real.sqrt 3 / (4 * B)) * (4 * B ^ 3) =
      Real.sqrt 3 * (3 * B ^ 2 * Real.pi) := by field_simp [hB.ne']
  rw [hlhs, hrhs] at hcleared
  linarith [mul_left_cancel₀ hsqrt3 hcleared]

/-- For $B > 0$, $\mathrm{periodicSubdivDelta}\,B > 0$. -/
theorem periodicSubdivDelta_pos {B : ℝ} (hB : 0 < B) : 0 < periodicSubdivDelta B := by
  rw [periodicSubdivDelta_def]
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
  have harg : 0 < 3 * Real.pi * Real.sqrt 3 / (4 * B) := by positivity
  exact mul_pos (div_pos (mul_pos two_pos hB) (Real.sqrt_pos.mpr (by norm_num)))
    (Real.sinh_pos_iff.mpr (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr harg)))

/-- For $B > 0$, $\mathrm{periodicSubdivDelta}\,B < \pi$. -/
theorem periodicSubdivDelta_lt_pi {B : ℝ} (hB : 0 < B) : periodicSubdivDelta B < Real.pi := by
  set δ := periodicSubdivDelta B
  have hcub := periodicSubdivDelta_cubic hB
  change 2 * δ ^ 3 + 2 * B ^ 2 * δ - B ^ 2 * Real.pi = 0 at hcub
  by_contra! hge
  have hδ3 : 0 < δ ^ 3 := pow_pos (Real.pi_pos.trans_le hge) 3
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  nlinarith [Real.pi_pos]

private lemma bernsteinParam_of_ellipse {m x y : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (hell : x ^ 2 / (1 + m ^ 2) + y ^ 2 / m ^ 2 = 1) :
    bernsteinParam ((x : ℂ) + (y : ℂ) * Complex.I) = m + Real.sqrt (m ^ 2 + 1) := by
  set a := Real.sqrt (1 + m ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  set u := m / a * x
  set v := a / m * y
  let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hw_sq : w ^ 2 = ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 - 1 := by
    have hre : u ^ 2 - v ^ 2 = x ^ 2 - y ^ 2 - 1 := by
      have hx2 : x ^ 2 = (1 + m ^ 2) * (1 - y ^ 2 / m ^ 2) := by
        have h1 : x ^ 2 / (1 + m ^ 2) = 1 - y ^ 2 / m ^ 2 := by linarith
        rw [← h1]; field_simp [(by positivity : 1 + m ^ 2 ≠ 0)]
      have hy2 : y ^ 2 = m ^ 2 * (1 - x ^ 2 / (1 + m ^ 2)) := by
        have h1 : y ^ 2 / m ^ 2 = 1 - x ^ 2 / (1 + m ^ 2) := by linarith
        rw [← h1]; field_simp [hm.ne']
      dsimp only [u, v]
      calc (m / a * x) ^ 2 - (a / m * y) ^ 2
          = m ^ 2 / a ^ 2 * x ^ 2 - a ^ 2 / m ^ 2 * y ^ 2 := by ring
        _ = m ^ 2 / (1 + m ^ 2) * x ^ 2 -
              (1 + m ^ 2) / m ^ 2 * (m ^ 2 * (1 - x ^ 2 / (1 + m ^ 2))) := by
            rw [ha_sq, hy2]
        _ = m ^ 2 / (1 + m ^ 2) * ((1 + m ^ 2) * (1 - y ^ 2 / m ^ 2)) -
              (1 + m ^ 2) / m ^ 2 * (m ^ 2 * (1 - x ^ 2 / (1 + m ^ 2))) := by
            rw [hx2]
        _ = x ^ 2 - y ^ 2 - 1 := by
            field_simp [hm.ne', (by positivity : 1 + m ^ 2 ≠ 0)]; ring
    have him : 2 * u * v = 2 * x * y := by dsimp only [u, v]; field_simp [ha_pos.ne', hm.ne']
    apply Complex.ext
    · simp only [w, sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.one_re]; linarith
    · simp only [w, sq, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
        Complex.one_im]; linarith
  have hnorm_add : ‖((x : ℂ) + (y : ℂ) * Complex.I) + w‖ = m + Real.sqrt (m ^ 2 + 1) := by
    have hsplit : ((x : ℂ) + (y : ℂ) * Complex.I) + w =
        ((x + u : ℝ) : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I := by dsimp only [w]; push_cast; ring
    have hsq : ‖((x + u : ℝ) : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (m + Real.sqrt (m ^ 2 + 1)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      have ha_comm : a = Real.sqrt (m ^ 2 + 1) := by dsimp only [a]; ring_nf
      rw [← ha_comm]
      have hx_term : (x + u) ^ 2 = (m + a) ^ 2 * (x ^ 2 / (1 + m ^ 2)) := by
        dsimp only [u]; rw [← ha_sq]; field_simp [ha_pos.ne']; ring
      have hy_term : (y + v) ^ 2 = (m + a) ^ 2 * (y ^ 2 / m ^ 2) := by
        dsimp only [v]; field_simp [hm.ne']
      rw [hx_term, hy_term, ← mul_add, hell, mul_one]
    have hnorm_sq : ‖((x : ℂ) + (y : ℂ) * Complex.I) + w‖ ^ 2 =
        (m + Real.sqrt (m ^ 2 + 1)) ^ 2 := by rw [hsplit, hsq]
    nlinarith [norm_nonneg (((x : ℂ) + (y : ℂ) * Complex.I) + w),
      show (0 : ℝ) < m + Real.sqrt (m ^ 2 + 1) by positivity]
  have hmul_one := mul_norm_add_sub_eq_one hw_sq
  have hgt_one : 1 < ‖((x : ℂ) + (y : ℂ) * Complex.I) + w‖ := by
    rw [hnorm_add]
    linarith [Real.one_le_sqrt.mpr (by linarith [sq_nonneg m] : 1 ≤ m ^ 2 + 1)]
  have hlt_one : ‖((x : ℂ) + (y : ℂ) * Complex.I) - w‖ < 1 := by
    nlinarith [norm_nonneg (((x : ℂ) + (y : ℂ) * Complex.I) - w)]
  rw [bernsteinParam_eq_of_sq_eq hw_sq, max_eq_left (hlt_one.trans hgt_one).le, hnorm_add]

/-- **Equal-Bernstein-ellipse property of $\delta(B)$**: for $B > 0$, $t^* = B i / \delta$ and
$w^* = (B i + \pi) / (\pi - \delta)$ lie on the same ellipse with foci $\pm 1$ and semiminor
axis $m = B / \delta$, with common parameter $\rho = (B + \sqrt{B^2 + \delta^2}) / \delta$. -/
theorem equal_ellipse_of_periodicSubdivDelta {B : ℝ} (hB : 0 < B) :
    let δ := periodicSubdivDelta B
    let m := B / δ
    (B / δ) ^ 2 / m ^ 2 = 1 ∧
      (Real.pi / (Real.pi - δ)) ^ 2 / (1 + m ^ 2) + (B / (Real.pi - δ)) ^ 2 / m ^ 2 = 1 ∧
      bernsteinParam ((B * Complex.I) / δ) = (B + Real.sqrt (B ^ 2 + δ ^ 2)) / δ ∧
      bernsteinParam ((B * Complex.I + Real.pi) / (Real.pi - δ)) =
        bernsteinParam ((B * Complex.I) / δ) := by
  dsimp only
  set δ := periodicSubdivDelta B
  set m := B / δ
  have hδ_pos : 0 < δ := periodicSubdivDelta_pos hB
  have hδ_lt : δ < Real.pi := periodicSubdivDelta_lt_pi hB
  have hsub_pos : 0 < Real.pi - δ := sub_pos.mpr hδ_lt
  have hm_pos : 0 < m := div_pos hB hδ_pos
  have hcub := periodicSubdivDelta_cubic hB
  dsimp only at hcub
  have hell₁ : (B / δ) ^ 2 / m ^ 2 = 1 := div_self (pow_ne_zero 2 hm_pos.ne')
  have hell₂ :
      (Real.pi / (Real.pi - δ)) ^ 2 / (1 + m ^ 2) + (B / (Real.pi - δ)) ^ 2 / m ^ 2 = 1 := by
    have h1m : 1 + m ^ 2 = (δ ^ 2 + B ^ 2) / δ ^ 2 := by
      dsimp only [m]; field_simp [hδ_pos.ne']
    rw [h1m]
    have halg :
        (Real.pi / (Real.pi - δ)) ^ 2 / ((δ ^ 2 + B ^ 2) / δ ^ 2) +
          (B / (Real.pi - δ)) ^ 2 / (B / δ) ^ 2 =
        (δ ^ 2 * (Real.pi ^ 2 + δ ^ 2 + B ^ 2)) / ((Real.pi - δ) ^ 2 * (δ ^ 2 + B ^ 2)) := by
      field_simp [hsub_pos.ne', hδ_pos.ne', hB.ne', (by positivity : δ ^ 2 + B ^ 2 ≠ 0)]; ring
    rw [halg, div_eq_one_iff_eq (by positivity)]
    nlinarith [Real.pi_pos]
  have hsqrt_eq : Real.sqrt (m ^ 2 + 1) = Real.sqrt (B ^ 2 + δ ^ 2) / δ := by
    have harg : m ^ 2 + 1 = (B ^ 2 + δ ^ 2) / δ ^ 2 := by
      dsimp only [m]; field_simp [hδ_pos.ne']
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hδ_pos.le]
  have hrho₁ : bernsteinParam ((B * Complex.I) / δ) = (B + Real.sqrt (B ^ 2 + δ ^ 2)) / δ := by
    have hrewrite : ((B : ℂ) * Complex.I) / (δ : ℂ) = ((m : ℝ) : ℂ) * Complex.I := by
      dsimp only [m]; push_cast; ring
    rw [hrewrite, bernsteinParam_mul_I hm_pos, hsqrt_eq]
    dsimp only [m]; ring
  have hrho₂ :
      bernsteinParam ((B * Complex.I + Real.pi) / (Real.pi - δ)) =
        bernsteinParam ((B * Complex.I) / δ) := by
    have hrewrite : ((B : ℂ) * Complex.I + (Real.pi : ℂ)) / ((Real.pi : ℂ) - (δ : ℂ)) =
        ((Real.pi / (Real.pi - δ) : ℝ) : ℂ) + ((B / (Real.pi - δ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrewrite, bernsteinParam_of_ellipse hm_pos (div_pos Real.pi_pos hsub_pos)
      (div_pos hB hsub_pos) hell₂, hrho₁, hsqrt_eq]
    dsimp only [m]; ring
  exact ⟨hell₁, hell₂, hrho₁, hrho₂⟩

/-- **Subdivision identity (Eq. (4))**: for a continuous $2\pi$-periodic function
$f : \mathbb{R} \to \mathbb{R}$ and $0 < \delta < \pi$,
$$\int_{-\pi}^\pi f(x)\,dx = \delta \int_{-1}^1 f(\delta t)\,dt +
  (\pi - \delta) \int_{-1}^1 f(\pi + (\pi - \delta)w)\,dw.$$ -/
theorem integral_neg_pi_pi_eq_subdiv {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ x : ℝ, f (x + 2 * Real.pi) = f x) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi) :
    (∫ x in (-Real.pi)..Real.pi, f x) =
      δ * (∫ t in (-1 : ℝ)..1, f (δ * t)) +
        (Real.pi - δ) * (∫ w in (-1 : ℝ)..1, f (Real.pi + (Real.pi - δ) * w)) := by
  have hint₁ :
      (∫ x in (-Real.pi)..Real.pi, f x) =
        (∫ x in (-Real.pi)..(-δ), f x) + (∫ x in (-δ)..δ, f x) +
          (∫ x in δ..Real.pi, f x) := by
    calc (∫ x in (-Real.pi)..Real.pi, f x)
        = (∫ x in (-Real.pi)..(-δ), f x) + (∫ x in (-δ)..Real.pi, f x) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable (-Real.pi) (-δ))
            (hf.intervalIntegrable (-δ) Real.pi)).symm
      _ = (∫ x in (-Real.pi)..(-δ), f x) +
            ((∫ x in (-δ)..δ, f x) + (∫ x in δ..Real.pi, f x)) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable (-δ) δ) (hf.intervalIntegrable δ Real.pi)]
      _ = (∫ x in (-Real.pi)..(-δ), f x) + (∫ x in (-δ)..δ, f x) +
            (∫ x in δ..Real.pi, f x) := by ring
  have hshift :
      (∫ x in (-Real.pi)..(-δ), f x) = ∫ y in Real.pi..(2 * Real.pi - δ), f y := by
    have hcomp := intervalIntegral.integral_comp_add_right f (2 * Real.pi)
      (a := -Real.pi) (b := -δ)
    simp_rw [hper] at hcomp
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -δ + 2 * Real.pi = 2 * Real.pi - δ by ring] at hcomp
    exact hcomp
  have hcomb :
      (∫ x in (-Real.pi)..(-δ), f x) + (∫ x in δ..Real.pi, f x) =
        ∫ x in δ..(2 * Real.pi - δ), f x := by
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hsub₁ : δ * (∫ t in (-1 : ℝ)..1, f (δ * t)) = ∫ x in (-δ)..δ, f x := by
    have hcomp := intervalIntegral.integral_comp_mul_left f hδ₀.ne' (a := (-1 : ℝ)) (b := 1)
    rw [smul_eq_mul, mul_neg_one, mul_one] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hδ₀.ne', one_mul]
  have hsub₂ :
      (Real.pi - δ) * (∫ w in (-1 : ℝ)..1, f (Real.pi + (Real.pi - δ) * w)) =
        ∫ x in δ..(2 * Real.pi - δ), f x := by
    have hsub_ne : Real.pi - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
    have h1 := intervalIntegral.integral_comp_mul_left (fun y ↦ f (Real.pi + y)) hsub_ne
      (a := (-1 : ℝ)) (b := 1)
    have h2 := intervalIntegral.integral_comp_add_left f Real.pi
      (a := (Real.pi - δ) * (-1)) (b := (Real.pi - δ) * 1)
    rw [smul_eq_mul, h2] at h1
    rw [show Real.pi + (Real.pi - δ) * (-1) = δ by ring,
      show Real.pi + (Real.pi - δ) * 1 = 2 * Real.pi - δ by ring] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
  rw [hint₁, add_right_comm, hcomb, add_comm, hsub₁, hsub₂]

private lemma continuous_re_of_subdiv {f : ℂ → ℂ} {δ ρ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi) (hρ : 1 < ρ)
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf₁ : DifferentiableOn ℂ (fun t : ℂ ↦ f ((δ : ℂ) * t)) (Complex.bernsteinEllipse ρ))
    (hf₂ : DifferentiableOn ℂ (fun w : ℂ ↦ f (Real.pi + ((Real.pi - δ : ℝ) : ℂ) * w))
      (Complex.bernsteinEllipse ρ)) :
    Continuous (fun x : ℝ ↦ (f x).re) := by
  have hc₁ : ContinuousOn (fun x : ℝ ↦ (f x).re) (Set.Icc (-δ) δ) := by
    have hcomp : ContinuousOn (fun x : ℝ ↦ (f ((δ : ℂ) * ((x / δ : ℝ) : ℂ))).re)
        (Set.Icc (-δ) δ) := by
      refine Complex.continuous_re.comp_continuousOn (hf₁.continuousOn.comp ?_ ?_)
      · fun_prop
      · intro x hx
        refine Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x / δ, ⟨?_, ?_⟩, rfl⟩
        · rw [le_div_iff₀ hδ₀]; linarith [hx.1]
        · rw [div_le_iff₀ hδ₀]; linarith [hx.2]
    refine hcomp.congr fun x _ ↦ ?_
    have harg : (δ : ℂ) * ((x / δ : ℝ) : ℂ) = (x : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hδ₀.ne']
    dsimp only; rw [harg]
  have hsub_pos : 0 < Real.pi - δ := sub_pos.mpr hδ₁
  have hc₂ : ContinuousOn (fun x : ℝ ↦ (f x).re) (Set.Icc δ (2 * Real.pi - δ)) := by
    have hcomp : ContinuousOn
        (fun x : ℝ ↦ (f (Real.pi + ((Real.pi - δ : ℝ) : ℂ) *
          (((x - Real.pi) / (Real.pi - δ) : ℝ) : ℂ))).re)
        (Set.Icc δ (2 * Real.pi - δ)) := by
      refine Complex.continuous_re.comp_continuousOn (hf₂.continuousOn.comp ?_ ?_)
      · fun_prop
      · intro x hx
        refine Complex.ofReal_Icc_subset_bernsteinEllipse hρ
          ⟨(x - Real.pi) / (Real.pi - δ), ⟨?_, ?_⟩, rfl⟩
        · rw [le_div_iff₀ hsub_pos]; linarith [hx.1]
        · rw [div_le_iff₀ hsub_pos]; linarith [hx.2]
    refine hcomp.congr fun x _ ↦ ?_
    have harg : (Real.pi : ℂ) + ((Real.pi - δ : ℝ) : ℂ) *
        (((x - Real.pi) / (Real.pi - δ) : ℝ) : ℂ) = (x : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hsub_pos.ne', ← Complex.ofReal_add]
      ring_nf
    dsimp only; rw [harg]
  have hc₀ : ContinuousOn (fun x : ℝ ↦ (f x).re) (Set.Icc (-Real.pi) (-δ)) := by
    have hcomp : ContinuousOn (fun x : ℝ ↦ (f ((x + 2 * Real.pi : ℝ) : ℂ)).re)
        (Set.Icc (-Real.pi) (-δ)) := by
      refine hc₂.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_
      exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    refine hcomp.congr fun x _ ↦ ?_
    dsimp only; push_cast; rw [hper]
  have hunion : ContinuousOn (fun x : ℝ ↦ (f x).re)
      ((Set.Icc (-Real.pi) (-δ) ∪ Set.Icc (-δ) δ) ∪ Set.Icc δ (2 * Real.pi - δ)) :=
    (hc₀.union_of_isClosed hc₁ isClosed_Icc isClosed_Icc).union_of_isClosed
      hc₂ (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hIoo : ContinuousOn (fun x : ℝ ↦ (f x).re) (Set.Ioo (-Real.pi) (2 * Real.pi - δ)) := by
    refine hunion.mono fun x hx ↦ ?_
    rcases le_or_gt x (-δ) with h1 | h1
    · exact Or.inl (Or.inl ⟨hx.1.le, h1⟩)
    · rcases le_or_gt x δ with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
      · exact Or.inr ⟨h2.le, hx.2.le⟩
  have hper_int : ∀ (y : ℝ) (k : ℤ), (f ((y + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)).re = (f y).re := by
    intro y k
    have hC : f ((y : ℂ) + (k : ℂ) * (2 * Real.pi)) = f y := by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [show (y : ℂ) + ((m : ℂ) + 1) * (2 * Real.pi) =
            ((y : ℂ) + (m : ℂ) * (2 * Real.pi)) + 2 * Real.pi by ring, hper, ih]
      | pred m ih =>
        push_cast at ih ⊢
        rw [← ih, ← hper ((y : ℂ) + (-(m : ℂ) - 1) * (2 * Real.pi))]
        congr 1; ring
    have hcast : ((y + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (y : ℂ) + (k : ℂ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hcast, hC]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  set k : ℤ := ⌊(x + (Real.pi + δ) / 2) / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) ≤ (x + (Real.pi + δ) / 2) / (2 * Real.pi) := Int.floor_le _
  have hk_lt : (x + (Real.pi + δ) / 2) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hshift_mem : x - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo (-Real.pi) (2 * Real.pi - δ) := by
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ x + (Real.pi + δ) / 2 := (le_div_iff₀ h2pi_pos).mp hk_le
    have h2 : x + (Real.pi + δ) / 2 < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi_pos).mp hk_lt
    exact ⟨by linarith, by linarith⟩
  have hcat := hIoo.continuousAt (isOpen_Ioo.mem_nhds hshift_mem)
  have hsub_cont : Continuous (fun y : ℝ ↦ y - (k : ℝ) * (2 * Real.pi)) :=
    continuous_id.sub continuous_const
  refine (hcat.comp (f := fun y : ℝ ↦ y - (k : ℝ) * (2 * Real.pi)) hsub_cont.continuousAt).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have := hper_int (y - (k : ℝ) * (2 * Real.pi)) k
  simpa [sub_add_cancel] using this.symm

/-- Combined geometric error bound for two-panel Gauss–Legendre periodic subdivision
`periodicSubdivQuad` from Theorem 2 (`norm_integral_sub_gaussLegendreQuad_le`). -/
theorem abs_integral_sub_periodicSubdivQuad_le {f : ℂ → ℂ} {B ρ M₁ M₂ : ℝ}
    (hB : 0 < B) (hρ : 1 < ρ) (hreal : ∀ x : ℝ, (f x).im = 0)
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf₁ : DifferentiableOn ℂ (fun t : ℂ ↦ f ((periodicSubdivDelta B : ℂ) * t))
      (Complex.bernsteinEllipse ρ))
    (hM₁ : ∀ t ∈ Complex.bernsteinEllipse ρ, ‖f ((periodicSubdivDelta B : ℂ) * t)‖ < M₁)
    (hf₂ : DifferentiableOn ℂ
      (fun w : ℂ ↦ f (Real.pi + ((Real.pi - periodicSubdivDelta B : ℝ) : ℂ) * w))
      (Complex.bernsteinEllipse ρ))
    (hM₂ : ∀ w ∈ Complex.bernsteinEllipse ρ,
      ‖f (Real.pi + ((Real.pi - periodicSubdivDelta B : ℝ) : ℂ) * w)‖ < M₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    |(∫ x in (-Real.pi)..Real.pi, (f x).re) -
        periodicSubdivQuad (fun x ↦ (f x).re) B n₁ n₂| ≤
      periodicSubdivDelta B * (gaussLegendreConst ρ * M₁ / ρ ^ (2 * n₁)) +
        (Real.pi - periodicSubdivDelta B) * (gaussLegendreConst ρ * M₂ / ρ ^ (2 * n₂)) := by
  set δ := periodicSubdivDelta B
  have hδ₀ : 0 < δ := periodicSubdivDelta_pos hB
  have hδ₁ : δ < Real.pi := periodicSubdivDelta_lt_pi hB
  have hcont_re := continuous_re_of_subdiv hδ₀ hδ₁ hρ hper hf₁ hf₂
  have hper_re : ∀ x : ℝ, (f ((x + 2 * Real.pi : ℝ) : ℂ)).re = (f x).re := fun x ↦ by
    push_cast; rw [hper]
  have hsubdiv := integral_neg_pi_pi_eq_subdiv hcont_re hper_re hδ₀ hδ₁
  have hb₁ : |(∫ t in (-1 : ℝ)..1, (f ((δ * t : ℝ) : ℂ)).re) -
      gaussLegendreQuadReal (fun t ↦ (f ((δ * t : ℝ) : ℂ)).re) n₁| ≤
      gaussLegendreConst ρ * M₁ / ρ ^ (2 * n₁) := by
    have hGL := norm_integral_sub_gaussLegendreQuad_le hρ hf₁ hM₁ hn₁
    have hintC : (∫ t in (-1 : ℝ)..1, f ((δ : ℂ) * (t : ℂ))) =
        ((∫ t in (-1 : ℝ)..1, (f ((δ * t : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      have hint_re : IntervalIntegrable (fun t : ℝ ↦ (f ((δ * t : ℝ) : ℂ)).re)
          MeasureTheory.volume (-1) 1 :=
        (hcont_re.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm hint_re
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact Complex.ext (by simp [← Complex.ofReal_mul])
        (by simp [← Complex.ofReal_mul, hreal (δ * t)])
    have hqC : gaussLegendreQuad (fun t : ℂ ↦ f ((δ : ℂ) * t)) n₁ =
        ((gaussLegendreQuadReal (fun t ↦ (f ((δ * t : ℝ) : ℂ)).re) n₁ : ℝ) : ℂ) := by
      rw [gaussLegendreQuad_def, gaussLegendreQuadReal_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]
      congr 1
      exact Complex.ext (by simp [← Complex.ofReal_mul])
        (by simp [← Complex.ofReal_mul, hreal (δ * gaussLegendreNode n₁ j)])
    rw [hintC, hqC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hGL
    exact hGL
  have hb₂ : |(∫ w in (-1 : ℝ)..1, (f ((Real.pi + (Real.pi - δ) * w : ℝ) : ℂ)).re) -
      gaussLegendreQuadReal (fun w ↦ (f ((Real.pi + (Real.pi - δ) * w : ℝ) : ℂ)).re) n₂| ≤
      gaussLegendreConst ρ * M₂ / ρ ^ (2 * n₂) := by
    have hGL := norm_integral_sub_gaussLegendreQuad_le hρ hf₂ hM₂ hn₂
    have hintC : (∫ w in (-1 : ℝ)..1, f ((Real.pi : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * (w : ℂ))) =
        ((∫ w in (-1 : ℝ)..1, (f ((Real.pi + (Real.pi - δ) * w : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      have hint_re : IntervalIntegrable
          (fun w : ℝ ↦ (f ((Real.pi + (Real.pi - δ) * w : ℝ) : ℂ)).re)
          MeasureTheory.volume (-1) 1 :=
        (hcont_re.comp (continuous_const.add
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm hint_re
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      exact Complex.ext (by simp [← Complex.ofReal_mul, -Complex.ofReal_sub, ← Complex.ofReal_add])
        (by simp [← Complex.ofReal_mul, -Complex.ofReal_sub, ← Complex.ofReal_add, hreal])
    have hqC : gaussLegendreQuad
        (fun w : ℂ ↦ f ((Real.pi : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * w)) n₂ =
        ((gaussLegendreQuadReal
          (fun w ↦ (f ((Real.pi + (Real.pi - δ) * w : ℝ) : ℂ)).re) n₂ : ℝ) : ℂ) := by
      rw [gaussLegendreQuad_def, gaussLegendreQuadReal_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]
      congr 1
      exact Complex.ext (by simp [← Complex.ofReal_mul, -Complex.ofReal_sub, ← Complex.ofReal_add])
        (by simp [← Complex.ofReal_mul, -Complex.ofReal_sub, ← Complex.ofReal_add, hreal])
    rw [hintC, hqC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hGL
    exact hGL
  rw [hsubdiv, periodicSubdivQuad_def]
  dsimp only [δ] at hb₁ hb₂ ⊢
  set d := periodicSubdivDelta B
  have hsplit_err :
      (d * (∫ t in (-1 : ℝ)..1, (f ((d * t : ℝ) : ℂ)).re) +
          (Real.pi - d) * (∫ w in (-1 : ℝ)..1, (f ((Real.pi + (Real.pi - d) * w : ℝ) : ℂ)).re)) -
        (d * gaussLegendreQuadReal (fun t ↦ (f ((d * t : ℝ) : ℂ)).re) n₁ +
          (Real.pi - d) *
            gaussLegendreQuadReal (fun w ↦ (f ((Real.pi + (Real.pi - d) * w : ℝ) : ℂ)).re) n₂) =
      d * ((∫ t in (-1 : ℝ)..1, (f ((d * t : ℝ) : ℂ)).re) -
          gaussLegendreQuadReal (fun t ↦ (f ((d * t : ℝ) : ℂ)).re) n₁) +
        (Real.pi - d) * ((∫ w in (-1 : ℝ)..1, (f ((Real.pi + (Real.pi - d) * w : ℝ) : ℂ)).re) -
          gaussLegendreQuadReal
            (fun w ↦ (f ((Real.pi + (Real.pi - d) * w : ℝ) : ℂ)).re) n₂) := by ring
  rw [hsplit_err]
  calc |d * _ + (Real.pi - d) * _|
      ≤ |d * _| + |(Real.pi - d) * _| := abs_add_le _ _
    _ = d * |_ - _| + (Real.pi - d) * |_ - _| := by
        rw [abs_mul, abs_mul, abs_of_pos hδ₀, abs_of_pos (sub_pos.mpr hδ₁)]
    _ ≤ d * (gaussLegendreConst ρ * M₁ / ρ ^ (2 * n₁)) +
          (Real.pi - d) * (gaussLegendreConst ρ * M₂ / ρ ^ (2 * n₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb₁ hδ₀.le)
          (mul_le_mul_of_nonneg_left hb₂ (sub_pos.mpr hδ₁).le)

/-! ### 2. Section 3.2: Conformal Maps for Periodic Problems -/

/-- The $n$-point periodic trapezoidal rule applied to $f(x(t)) x'(t)$ on $[-\pi, \pi]$
(Eq. (6)). -/
noncomputable def transformedPeriodicTrapezoid (f x x' : ℂ → ℂ) (n : ℕ) : ℂ :=
  periodicTrapezoidCentered (fun t ↦ f (x t) * x' t) n

theorem transformedPeriodicTrapezoid_def (f x x' : ℂ → ℂ) (n : ℕ) :
    transformedPeriodicTrapezoid f x x' n =
      periodicTrapezoidCentered (fun t ↦ f (x t) * x' t) n := by rfl

@[simp, grind =]
theorem transformedPeriodicTrapezoid_zero_right (f x x' : ℂ → ℂ) :
    transformedPeriodicTrapezoid f x x' 0 = 0 := by
  simp [transformedPeriodicTrapezoid_def]

/-- Change of variables $\int_{-\pi}^\pi f(u)\,du = \int_{-\pi}^\pi f(x(t)) x'(t)\,dt$ for a
real-preserving transformation $x$ mapping $[-\pi, \pi]$ onto $[-\pi, \pi]$. -/
theorem integral_neg_pi_pi_comp_deriv {f x x' : ℂ → ℂ} {U : Set ℂ}
    (hx_neg : x (-Real.pi) = -Real.pi) (hx_pos : x Real.pi = Real.pi)
    (hx_real : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (x t).im = 0)
    (hx'_real : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (x' t).im = 0)
    (hx_maps : Set.MapsTo (fun t : ℝ ↦ x t) (Set.Icc (-Real.pi) Real.pi) U)
    (hf_cont : ContinuousOn f U)
    (hx_deriv : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, HasDerivAt x (x' t) t)
    (hx'_cont : ContinuousOn (fun t : ℝ ↦ x' t) (Set.Icc (-Real.pi) Real.pi)) :
    (∫ u in (-Real.pi)..Real.pi, f u) = ∫ t in (-Real.pi)..Real.pi, f (x t) * x' t := by
  have huIcc : Set.uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi :=
    Set.uIcc_of_le (by linarith [Real.pi_pos])
  let xR : ℝ → ℝ := fun t ↦ (x t).re
  let xR' : ℝ → ℝ := fun t ↦ (x' t).re
  have hxR_eq : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (xR t : ℂ) = x t :=
    fun t ht ↦ Complex.ext rfl (hx_real t ht).symm
  have hxR'_eq : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (xR' t : ℂ) = x' t :=
    fun t ht ↦ Complex.ext rfl (hx'_real t ht).symm
  have hxR_deriv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt xR (xR' t) t := by
    intro t ht
    rw [huIcc] at ht
    have hcomp :
        HasDerivAt (fun y : ℝ ↦ Complex.reCLM (x (y : ℂ))) (Complex.reCLM (x' (t : ℂ))) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hx_deriv t ht).comp_ofReal)
    exact hcomp
  have hxR'_cont : ContinuousOn xR' (Set.uIcc (-Real.pi) Real.pi) := by
    rw [huIcc]; exact Complex.continuous_re.comp_continuousOn hx'_cont
  have hg_cont : ContinuousOn (fun u : ℝ ↦ f u) (xR '' Set.uIcc (-Real.pi) Real.pi) := by
    refine hf_cont.comp Complex.continuous_ofReal.continuousOn ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [huIcc] at ht
    rw [hxR_eq t ht]; exact hx_maps ht
  have hcov := intervalIntegral.integral_deriv_smul_comp' hxR_deriv hxR'_cont hg_cont
  rw [show xR (-Real.pi) = -Real.pi by simp [xR, hx_neg],
    show xR Real.pi = Real.pi by simp [xR, hx_pos]] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc] at ht
  simp only [Function.comp_apply, Complex.real_smul]
  rw [hxR_eq t ht, hxR'_eq t ht, mul_comm]

/-- **Geometric convergence of the transformed periodic trapezoidal rule** on
`openHorizontalStrip lam` ($\lambda > 0$). -/
theorem norm_integral_sub_transformedPeriodicTrapezoid_le {f x x' : ℂ → ℂ} {U : Set ℂ} {lam M : ℝ}
    (hlam : 0 < lam) (hx_neg : x (-Real.pi) = -Real.pi) (hx_pos : x Real.pi = Real.pi)
    (hx_real : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (x t).im = 0)
    (hx'_real : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (x' t).im = 0)
    (hx_maps : Set.MapsTo (fun t : ℝ ↦ x t) (Set.Icc (-Real.pi) Real.pi) U)
    (hf_cont : ContinuousOn f U)
    (hx_deriv : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, HasDerivAt x (x' t) t)
    (hx'_cont : ContinuousOn (fun t : ℝ ↦ x' t) (Set.Icc (-Real.pi) Real.pi))
    (hper : ∀ t : ℂ, f (x (t + 2 * Real.pi)) * x' (t + 2 * Real.pi) = f (x t) * x' t)
    (hhol : DifferentiableOn ℂ (fun t : ℂ ↦ f (x t) * x' t) (openHorizontalStrip lam))
    (hM : ∀ t ∈ openHorizontalStrip lam, ‖f (x t) * x' t‖ < M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ u in (-Real.pi)..Real.pi, f u) - transformedPeriodicTrapezoid f x x' n‖ ≤
      4 * Real.pi * M / (Real.exp (lam * n) - 1) := by
  rw [integral_neg_pi_pi_comp_deriv hx_neg hx_pos hx_real hx'_real hx_maps hf_cont hx_deriv
    hx'_cont, transformedPeriodicTrapezoid_def]
  exact norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le hlam hper hhol hM hn

/-! #### 2.1. Section 3.2.1: Jacobi Amplitude Map (JAM) -/

/-- Elliptic parameter $a_1 = 4 / (4 + B^2)$ for the Jacobi amplitude map (Eq. (9)). -/
noncomputable def jamParam (B : ℝ) : ℝ := 4 / (4 + B ^ 2)

theorem jamParam_def (B : ℝ) : jamParam B = 4 / (4 + B ^ 2) := by rfl

theorem jamParam_pos (B : ℝ) : 0 < jamParam B := by rw [jamParam_def]; positivity

theorem jamParam_lt_one {B : ℝ} (hB : B ≠ 0) : jamParam B < 1 := by
  rw [jamParam_def, div_lt_one (by positivity)]; nlinarith [sq_pos_of_ne_zero hB]

theorem one_sub_jamParam (B : ℝ) : 1 - jamParam B = B ^ 2 / (4 + B ^ 2) := by
  rw [jamParam_def]; field_simp [(by positivity : 4 + B ^ 2 ≠ 0)]; ring

/-- Jacobi amplitude map $x(t) = -\pi + 2\,\mathrm{am}\!\left(\frac{\pi + t}{\pi} K(m), m\right)$
with $m = 4 / (4 + B^2)$ (Eq. (9)). -/
noncomputable def jamMap (B t : ℝ) : ℝ :=
  -Real.pi + 2 * jacobiAmParam (jamParam B) ((Real.pi + t) / Real.pi * ellipticKParam (jamParam B))

theorem jamMap_def (B t : ℝ) :
    jamMap B t =
      -Real.pi +
        2 * jacobiAmParam (jamParam B) ((Real.pi + t) / Real.pi * ellipticKParam (jamParam B)) := by
  rfl

/-- Derivative $x'(t) = \frac{2}{\pi} K(m)\,\mathrm{dn}\!\left(\frac{\pi + t}{\pi} K(m), m\right)$
of `jamMap B`. -/
noncomputable def jamMapDeriv (B t : ℝ) : ℝ :=
  (2 / Real.pi) * ellipticKParam (jamParam B) *
    jacobiDnParam (jamParam B) ((Real.pi + t) / Real.pi * ellipticKParam (jamParam B))

theorem jamMapDeriv_def (B t : ℝ) :
    jamMapDeriv B t =
      (2 / Real.pi) * ellipticKParam (jamParam B) *
        jacobiDnParam (jamParam B) ((Real.pi + t) / Real.pi * ellipticKParam (jamParam B)) := by
  rfl

/-- Strip convergence rate $\lambda = \pi K(B^2 / (4 + B^2)) / K(4 / (4 + B^2))$ (Eq. (12)). -/
noncomputable def jamRho (B : ℝ) : ℝ :=
  Real.pi * ellipticKParam (B ^ 2 / (4 + B ^ 2)) / ellipticKParam (jamParam B)

theorem jamRho_def (B : ℝ) :
    jamRho B = Real.pi * ellipticKParam (B ^ 2 / (4 + B ^ 2)) / ellipticKParam (jamParam B) := by
  rfl

theorem jamRho_pos {B : ℝ} (hB : B ≠ 0) : 0 < jamRho B := by
  rw [jamRho_def]
  have hc₁ : B ^ 2 / (4 + B ^ 2) < 1 := by rw [← one_sub_jamParam]; linarith [jamParam_pos B]
  exact div_pos (mul_pos Real.pi_pos (ellipticKParam_pos hc₁))
    (ellipticKParam_pos (jamParam_lt_one hB))

@[simp]
theorem jamMap_neg_pi (B : ℝ) : jamMap B (-Real.pi) = -Real.pi := by simp [jamMap_def]

theorem jamMap_pi {B : ℝ} (hB : B ≠ 0) : jamMap B Real.pi = Real.pi := by
  rw [jamMap_def]
  have harg : (Real.pi + Real.pi) / Real.pi * ellipticKParam (jamParam B) =
      2 * ellipticKParam (jamParam B) := by field_simp [Real.pi_pos.ne']; ring
  rw [harg, jacobiAmParam_two_mul_ellipticKParam (jamParam_pos B).le (jamParam_lt_one hB)]
  ring

theorem jamMap_add_two_pi {B : ℝ} (hB : B ≠ 0) (t : ℝ) :
    jamMap B (t + 2 * Real.pi) = jamMap B t + 2 * Real.pi := by
  rw [jamMap_def, jamMap_def]
  have harg : (Real.pi + (t + 2 * Real.pi)) / Real.pi * ellipticKParam (jamParam B) =
      (Real.pi + t) / Real.pi * ellipticKParam (jamParam B) +
        2 * ellipticKParam (jamParam B) := by field_simp [Real.pi_pos.ne']; ring
  rw [harg, jacobiAmParam_add_two_mul_ellipticKParam (jamParam_pos B).le (jamParam_lt_one hB)]
  ring

theorem hasDerivAt_jamMap {B : ℝ} (hB : B ≠ 0) (t : ℝ) :
    HasDerivAt (jamMap B) (jamMapDeriv B t) t := by
  set K := ellipticKParam (jamParam B)
  let f₁ : ℝ → ℝ := fun s ↦ (Real.pi + s) / Real.pi * K
  let f₂ : ℝ → ℝ := fun u ↦ -Real.pi + 2 * jacobiAmParam (jamParam B) u
  have hf₁ : HasDerivAt f₁ (K / Real.pi) t := by
    have h1 := (((hasDerivAt_id t).const_add Real.pi).div_const Real.pi).mul_const K
    exact h1.congr_deriv (by ring)
  have hf₂ : HasDerivAt f₂ (2 * jacobiDnParam (jamParam B) (f₁ t)) (f₁ t) := by
    have ham := hasDerivAt_jacobiAmParam (jamParam_pos B).le (jamParam_lt_one hB) (f₁ t)
    simpa [f₂] using (ham.const_mul (2 : ℝ)).const_add (-Real.pi)
  have hfun : jamMap B = f₂ ∘ f₁ := funext (jamMap_def B)
  rw [hfun]
  refine (hf₂.comp t hf₁).congr_deriv ?_
  dsimp only [f₁, K]; rw [jamMapDeriv_def]; ring

/-- **BVP verification (Eq. (7))**: for $B \ne 0$, `jamMap B` solves
$x'(t) = k \sqrt{(1 - \cos x(t))^2 + \sin^2 x(t) + B^2}$ with
$k = 2 K(m) / (\pi \sqrt{4 + B^2})$. -/
theorem jamMap_satisfies_bvp {B : ℝ} (hB : B ≠ 0) (t : ℝ) :
    jamMapDeriv B t =
      (2 * ellipticKParam (jamParam B) / (Real.pi * Real.sqrt (4 + B ^ 2))) *
        Real.sqrt ((1 - Real.cos (jamMap B t)) ^ 2 + Real.sin (jamMap B t) ^ 2 + B ^ 2) := by
  set m := jamParam B
  set φ := jacobiAmParam m ((Real.pi + t) / Real.pi * ellipticKParam m)
  have hcos : Real.cos (jamMap B t) = 2 * Real.sin φ ^ 2 - 1 := by
    rw [jamMap_def, show -Real.pi + 2 * φ = 2 * φ - Real.pi by ring,
      Real.cos_sub_pi, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq φ]
  have hrad : (1 - Real.cos (jamMap B t)) ^ 2 + Real.sin (jamMap B t) ^ 2 + B ^ 2 =
      (4 + B ^ 2) * (1 - m * Real.sin φ ^ 2) := by
    have hpyth := Real.sin_sq_add_cos_sq (jamMap B t)
    have hm_mul : (4 + B ^ 2) * m = 4 := by
      dsimp only [m]; rw [jamParam_def]; field_simp [(by positivity : 4 + B ^ 2 ≠ 0)]
    calc (1 - Real.cos (jamMap B t)) ^ 2 + Real.sin (jamMap B t) ^ 2 + B ^ 2
        = 2 - 2 * Real.cos (jamMap B t) + B ^ 2 := by linarith
      _ = 4 + B ^ 2 - 4 * Real.sin φ ^ 2 := by rw [hcos]; ring
      _ = 4 + B ^ 2 - ((4 + B ^ 2) * m) * Real.sin φ ^ 2 := by rw [hm_mul]
      _ = (4 + B ^ 2) * (1 - m * Real.sin φ ^ 2) := by ring
  have h4B_pos : 0 < 4 + B ^ 2 := by positivity
  rw [hrad, Real.sqrt_mul h4B_pos.le, jamMapDeriv_def,
    jacobiDnParam_eq_sqrt_of_nonneg (jamParam_pos B).le]
  dsimp only [m, φ]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr h4B_pos).ne']

/-- Derivative formula printed in Eq. (11) (`template.tex`, line 244). -/
noncomputable def jamMapDerivPaper (py t : ℝ) : ℝ :=
  (2 / Real.pi) * ellipticKParam (4 / (4 + py ^ 2)) *
    jacobiDnParam (4 / (4 + py ^ 2)) (ellipticKParam (4 / (4 + py ^ 2)) * (t - 1))

theorem jamMapDerivPaper_def (py t : ℝ) :
    jamMapDerivPaper py t =
      (2 / Real.pi) * ellipticKParam (4 / (4 + py ^ 2)) *
        jacobiDnParam (4 / (4 + py ^ 2)) (ellipticKParam (4 / (4 + py ^ 2)) * (t - 1)) := by
  rfl

/-- **Erratum 1 counterexample (`template.tex`, Eq. (11), line 244)**: at $B = p_y = 1$ and
$t = \pi$, `jamMapDerivPaper 1 Real.pi ≠ jamMapDeriv 1 Real.pi`. -/
theorem erratum1_jamDeriv_counterexample :
    jamMapDerivPaper 1 Real.pi ≠ jamMapDeriv 1 Real.pi := by
  have hm0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hm1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hm_eq : jamParam 1 = 4 / 5 := by rw [jamParam_def]; norm_num
  set K := ellipticKParam (4 / 5)
  have hK_pos : 0 < K := ellipticKParam_pos hm1
  have hrhs : jamMapDeriv 1 Real.pi = (2 / Real.pi) * K := by
    rw [jamMapDeriv_def, hm_eq,
      show (Real.pi + Real.pi) / Real.pi * K = 0 + 2 * K by field_simp [Real.pi_pos.ne']; ring,
      jacobiDnParam_periodic hm0 hm1 0, jacobiDnParam_zero, mul_one]
  set u := K * (Real.pi - 1)
  have hu_gt : 2 * K < u := by have := Real.pi_gt_three; dsimp only [u]; nlinarith
  have hu_lt : u < 3 * K := by have := Real.pi_lt_four; dsimp only [u]; nlinarith
  have ham_gt : Real.pi < jacobiAmParam (4 / 5) u := by
    rw [← jacobiAmParam_two_mul_ellipticKParam hm0 hm1]
    exact strictMono_jacobiAmParam (4 / 5) hu_gt
  have ham_lt : jacobiAmParam (4 / 5) u < 3 * Real.pi / 2 := by
    have h3K : jacobiAmParam (4 / 5) (3 * K) = 3 * Real.pi / 2 := by
      rw [show 3 * K = K + 2 * K by ring, jacobiAmParam_add_two_mul_ellipticKParam hm0 hm1,
        jacobiAmParam_ellipticKParam hm0 hm1]; ring
    rw [← h3K]; exact strictMono_jacobiAmParam (4 / 5) hu_lt
  have hsin_neg : Real.sin (jacobiAmParam (4 / 5) u) < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ham_gt) (by linarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at hpos; linarith
  have hdn_lt_one : jacobiDnParam (4 / 5) u < 1 := by
    have hsq := jacobiDnParam_sq hm0 hm1.le u
    rw [jacobiSnParam_eq_sin_jacobiAmParam] at hsq
    have hsin_sq : 0 < Real.sin (jacobiAmParam (4 / 5) u) ^ 2 := sq_pos_of_neg hsin_neg
    nlinarith [jacobiDnParam_pos hm0 hm1 u]
  rw [jamMapDerivPaper_def, show (4 / (4 + (1 : ℝ) ^ 2) : ℝ) = 4 / 5 by norm_num, hrhs]
  have hpref_pos : 0 < (2 / Real.pi) * K := mul_pos (div_pos two_pos Real.pi_pos) hK_pos
  exact ne_of_lt (by nlinarith)

/-! #### 2.2. Section 3.2.2: Boundary Correspondence Map (BCM) -/

/-- Disk automorphism parameter $a = e^B - \sqrt{e^{2B} - 1}$ (Eq. (13)). -/
noncomputable def bcmParam (B : ℝ) : ℝ :=
  Real.exp B - Real.sqrt (-1 + Real.exp (2 * B))

theorem bcmParam_def (B : ℝ) :
    bcmParam B = Real.exp B - Real.sqrt (-1 + Real.exp (2 * B)) := by rfl

/-- Boundary correspondence map $x(t) = -i \log((e^{it} + a) / (1 + a e^{it}))$ (Eq. (14)). -/
noncomputable def bcmMapComplex (B : ℝ) (t : ℂ) : ℂ :=
  -Complex.I *
    Complex.log
      ((Complex.exp (Complex.I * t) + bcmParam B) /
        (1 + bcmParam B * Complex.exp (Complex.I * t)))

theorem bcmMapComplex_def (B : ℝ) (t : ℂ) :
    bcmMapComplex B t =
      -Complex.I *
        Complex.log
          ((Complex.exp (Complex.I * t) + bcmParam B) /
            (1 + bcmParam B * Complex.exp (Complex.I * t))) := by rfl

/-- Real derivative $x'(t) = (1 - a^2) / (a^2 + 2a\cos t + 1)$ for $t \in (-\pi, \pi)$
(Eq. (15)). -/
noncomputable def bcmMapDerivReal (B t : ℝ) : ℝ :=
  (1 - bcmParam B ^ 2) / (bcmParam B ^ 2 + 2 * bcmParam B * Real.cos t + 1)

theorem bcmMapDerivReal_def (B t : ℝ) :
    bcmMapDerivReal B t =
      (1 - bcmParam B ^ 2) / (bcmParam B ^ 2 + 2 * bcmParam B * Real.cos t + 1) := by rfl

/-- Maximal strip half-width $\lambda_{\max} = -\log a$ (Eq. (16)). -/
noncomputable def bcmLambdaMax (B : ℝ) : ℝ := -Real.log (bcmParam B)

theorem bcmLambdaMax_def (B : ℝ) : bcmLambdaMax B = -Real.log (bcmParam B) := by rfl

private lemma bcmParam_mul_conj {B : ℝ} (hB : 0 < B) :
    bcmParam B * (Real.exp B + Real.sqrt (-1 + Real.exp (2 * B))) = 1 := by
  have hexp2 : Real.exp (2 * B) = Real.exp B ^ 2 := by
    rw [show 2 * B = (2 : ℕ) * B by push_cast; ring, Real.exp_nat_mul]
  have h1lt : 1 < Real.exp (2 * B) := Real.one_lt_exp_iff.mpr (by linarith)
  rw [bcmParam_def]
  calc (Real.exp B - Real.sqrt (-1 + Real.exp (2 * B))) *
        (Real.exp B + Real.sqrt (-1 + Real.exp (2 * B)))
      = Real.exp B ^ 2 - Real.sqrt (-1 + Real.exp (2 * B)) ^ 2 := by ring
    _ = Real.exp (2 * B) - (-1 + Real.exp (2 * B)) := by rw [← hexp2, Real.sq_sqrt (by linarith)]
    _ = 1 := by ring

theorem bcmParam_pos {B : ℝ} (hB : 0 < B) : 0 < bcmParam B := by
  have hmul := bcmParam_mul_conj hB
  have hpos : 0 < Real.exp B + Real.sqrt (-1 + Real.exp (2 * B)) := by positivity
  nlinarith

theorem bcmParam_lt_one {B : ℝ} (hB : 0 < B) : bcmParam B < 1 := by
  have hmul := bcmParam_mul_conj hB
  have hexp1 : 1 < Real.exp B := Real.one_lt_exp_iff.mpr hB
  nlinarith [bcmParam_pos hB, Real.sqrt_nonneg (-1 + Real.exp (2 * B))]

theorem bcmLambdaMax_pos {B : ℝ} (hB : 0 < B) : 0 < bcmLambdaMax B := by
  rw [bcmLambdaMax_def, neg_pos]
  exact Real.log_neg (bcmParam_pos hB) (bcmParam_lt_one hB)

@[simp]
theorem bcmMapComplex_zero (B : ℝ) : bcmMapComplex B 0 = 0 := by
  have ha_nn : 0 ≤ bcmParam B := by
    rw [bcmParam_def]
    rcases le_or_gt B 0 with hB | hB
    · have hexp_le : Real.exp (2 * B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), sub_zero]
      exact (Real.exp_pos B).le
    · exact (bcmParam_pos hB).le
  have h1a_ne : (bcmParam B : ℂ) + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [bcmMapComplex_def, mul_zero, Complex.exp_zero, mul_one, add_comm (1 : ℂ) (bcmParam B : ℂ),
    div_self h1a_ne, Complex.log_one, mul_zero]

/-- For $B > 0$ and $t \in (-\pi, \pi)$, $\mathrm{bcmMapComplex}\,B$ has derivative
$\mathrm{bcmMapDerivReal}(B, t)$ at $t$ (Eq. (15)). -/
theorem hasDerivAt_bcmMapComplex_ofReal {B t : ℝ} (hB : 0 < B)
    (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (fun s : ℝ ↦ bcmMapComplex B s) (bcmMapDerivReal B t : ℂ) t := by
  set a := bcmParam B
  have ha₀ : 0 < a := bcmParam_pos hB
  have ha₁ : a < 1 := bcmParam_lt_one hB
  set z := Complex.exp (Complex.I * (t : ℂ))
  have hnorm_z : ‖z‖ = 1 := by dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hden_ne : (1 : ℂ) + (a : ℂ) * z ≠ 0 := by
    intro h
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀.le, hnorm_z, mul_one,
      norm_neg, norm_one] at hnorm
    linarith
  have hnum_ne : z + (a : ℂ) ≠ 0 := by
    intro h
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [hnorm_z, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hnorm
    linarith
  set w := (z + (a : ℂ)) / ((1 : ℂ) + (a : ℂ) * z)
  have hw_slit : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hsin : Real.sin t = 0
    · left
      have ht0 : t = 0 := by
        rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
        have hk0 : k = 0 := by
          rcases lt_trichotomy k 0 with hlt | rfl | hgt
          · have hk1 : k ≤ -1 := by omega
            have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
            nlinarith [Real.pi_pos, ht.1]
          · rfl
          · have hk1 : 1 ≤ k := by omega
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith [Real.pi_pos, ht.2]
        rw [hk0, Int.cast_zero, zero_mul] at hk; exact hk.symm
      have hw1 : w = 1 := by
        have hden0 : (1 : ℂ) + (a : ℂ) ≠ 0 := by
          simpa [z, ht0] using hden_ne
        dsimp only [w, z]
        rw [ht0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, div_self hden0]
      rw [hw1, Complex.one_re]; exact zero_lt_one
    · right
      have hconj : starRingEnd ℂ ((1 : ℂ) + (a : ℂ) * z) =
          (1 : ℂ) + (a : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) := by
        have hze : starRingEnd ℂ z = Complex.exp (-Complex.I * (t : ℂ)) := by
          dsimp only [z]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [map_add, map_one, map_mul, Complex.conj_ofReal, hze]
      have hprod_mul : z * Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
        dsimp only [z]; rw [← Complex.exp_add]; simp
      have him_num :
          ((z + (a : ℂ)) * starRingEnd ℂ ((1 : ℂ) + (a : ℂ) * z)).im =
            (1 - a ^ 2) * Real.sin t := by
        rw [hconj,
          show (z + (a : ℂ)) * ((1 : ℂ) + (a : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) =
            z + (a : ℂ) * (z * Complex.exp (-Complex.I * (t : ℂ))) + (a : ℂ) +
              ((a ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) by push_cast; ring,
          hprod_mul, mul_one]
        have hzim : z.im = Real.sin t := by
          dsimp only [z]; rw [mul_comm, Complex.exp_ofReal_mul_I_im]
        have hzeim : (Complex.exp (-Complex.I * (t : ℂ))).im = -Real.sin t := by
          rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hzim, hzeim]
        ring
      have hdiv_im : w.im =
          ((z + (a : ℂ)) * starRingEnd ℂ ((1 : ℂ) + (a : ℂ) * z)).im /
            Complex.normSq ((1 : ℂ) + (a : ℂ) * z) := by
        simp only [w, Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.mul_im]; ring
      rw [hdiv_im, him_num]
      exact div_ne_zero (mul_ne_zero (by nlinarith) hsin) (Complex.normSq_pos.mpr hden_ne).ne'
  have hz_deriv : HasDerivAt (fun s : ℂ ↦ Complex.exp (Complex.I * s))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) (t : ℂ) :=
    (Complex.hasDerivAt_exp _).comp (t : ℂ)
      (by simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I)
  have hmob_deriv : HasDerivAt (fun u : ℂ ↦ (u + (a : ℂ)) / ((1 : ℂ) + (a : ℂ) * u))
      ((1 * ((1 : ℂ) + (a : ℂ) * z) - (z + (a : ℂ)) * (a : ℂ)) /
        ((1 : ℂ) + (a : ℂ) * z) ^ 2) z :=
    ((hasDerivAt_id z).add_const _).div
      (by simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).const_add (1 : ℂ)) hden_ne
  have hlog_deriv : HasDerivAt (fun u : ℂ ↦ -Complex.I * Complex.log u) (-Complex.I * w⁻¹) w :=
    (Complex.hasDerivAt_log hw_slit).const_mul (-Complex.I)
  have hcomp := (hlog_deriv.comp (t : ℂ) (hmob_deriv.comp (t : ℂ) hz_deriv)).comp_ofReal
  have hfun : (fun s : ℝ ↦ bcmMapComplex B s) =
      fun y : ℝ ↦ ((fun u : ℂ ↦ -Complex.I * Complex.log u) ∘
        (fun u : ℂ ↦ (u + (a : ℂ)) / ((1 : ℂ) + (a : ℂ) * u)) ∘
        fun s : ℂ ↦ Complex.exp (Complex.I * s)) y := rfl
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hcos_eq : z ^ 2 + 1 = 2 * z * (Real.cos t : ℂ) := by
    have hzeq : z = Complex.exp ((t : ℂ) * Complex.I) := by
      dsimp only [z]; rw [mul_comm]
    rw [hzeq, Complex.ofReal_cos, Complex.cos]
    have hexp_mul :
        Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((t : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp ((t : ℂ) * Complex.I) ^ 2 + 1
        = Complex.exp ((t : ℂ) * Complex.I) ^ 2 +
            Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((t : ℂ) * Complex.I)) := by
          rw [hexp_mul]
      _ = 2 * Complex.exp ((t : ℂ) * Complex.I) *
            ((Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) / 2) := by
          rw [neg_mul]; ring
  have hdenR_ne : a ^ 2 + 2 * a * Real.cos t + 1 ≠ 0 := by
    have := Real.neg_one_le_cos t; nlinarith
  have hdenC_ne : ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (Real.cos t : ℂ) + 1) ≠ 0 := by
    exact_mod_cast hdenR_ne
  have hprod_den : (z + (a : ℂ)) * ((1 : ℂ) + (a : ℂ) * z) =
      z * ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (Real.cos t : ℂ) + 1) := by
    calc (z + (a : ℂ)) * ((1 : ℂ) + (a : ℂ) * z)
        = (a : ℂ) * (z ^ 2 + 1) + ((a : ℂ) ^ 2 + 1) * z := by ring
      _ = (a : ℂ) * (2 * z * (Real.cos t : ℂ)) + ((a : ℂ) ^ 2 + 1) * z := by rw [hcos_eq]
      _ = z * ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (Real.cos t : ℂ) + 1) := by ring
  dsimp only [w]
  rw [bcmMapDerivReal_def]
  have hrhs_cast :
      (((1 - bcmParam B ^ 2) / (bcmParam B ^ 2 + 2 * bcmParam B * Real.cos t + 1) : ℝ) : ℂ) =
      (1 - (a : ℂ) ^ 2) / ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (Real.cos t : ℂ) + 1) := by
    dsimp only [a]; push_cast; rfl
  rw [hrhs_cast]
  have hz_subst : Complex.exp (Complex.I * (t : ℂ)) = z := rfl
  rw [hz_subst, inv_div]
  have hcancel :
      -Complex.I * (((1 : ℂ) + (a : ℂ) * z) / (z + (a : ℂ))) *
        ((1 * ((1 : ℂ) + (a : ℂ) * z) - (z + (a : ℂ)) * (a : ℂ)) /
          ((1 : ℂ) + (a : ℂ) * z) ^ 2 * (z * Complex.I)) =
      ((1 - (a : ℂ) ^ 2) * z) / ((z + (a : ℂ)) * ((1 : ℂ) + (a : ℂ) * z)) := by
    field_simp [hden_ne, hnum_ne]
    rw [Complex.I_sq]; ring
  rw [hcancel, hprod_den, mul_comm ((1 - (a : ℂ) ^ 2)) z, mul_div_mul_left _ _ hz_ne]

/-- **Strip singularity avoidance of the boundary correspondence map**: for $B > 0$,
$t \in \mathrm{openHorizontalStrip}(\mathrm{bcmLambdaMax}\,B)$, and $k \in \mathbb{Z}$,
$\mathrm{bcmMapComplex}(B, t)$ never hits $2\pi k \pm B i$. -/
theorem bcmMapComplex_ne_singularity_of_mem_strip {B : ℝ} (hB : 0 < B) {t : ℂ}
    (ht : t ∈ openHorizontalStrip (bcmLambdaMax B)) (k : ℤ) :
    bcmMapComplex B t ≠ 2 * (k : ℂ) * Real.pi + (B : ℂ) * Complex.I ∧
      bcmMapComplex B t ≠ 2 * (k : ℂ) * Real.pi - (B : ℂ) * Complex.I := by
  set a := bcmParam B
  have ha₀ : 0 < a := bcmParam_pos hB
  have ha₁ : a < 1 := bcmParam_lt_one hB
  have hmul_conj := bcmParam_mul_conj hB
  rw [mem_openHorizontalStrip_iff, bcmLambdaMax_def, abs_lt] at ht
  set z := Complex.exp (Complex.I * t)
  have hz_norm : ‖z‖ = Real.exp (-t.im) := by
    dsimp only [z]; rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]; ring_nf
  have hz_lt : ‖z‖ < a⁻¹ := by
    rw [hz_norm, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) ha₀, ← Real.exp_log ha₀]
    exact Real.exp_lt_exp.mpr (by linarith [ht.1])
  have hz_gt : a < ‖z‖ := by
    rw [hz_norm, ← Real.exp_log ha₀]; exact Real.exp_lt_exp.mpr (by linarith [ht.2])
  have hden_ne : (1 : ℂ) + (a : ℂ) * z ≠ 0 := by
    intro h
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀.le, norm_neg, norm_one] at hnorm
    have ha_mul : a * ‖z‖ < a * a⁻¹ := mul_lt_mul_of_pos_left hz_lt ha₀
    rw [mul_inv_cancel₀ ha₀.ne'] at ha_mul
    linarith
  have hnum_ne : z + (a : ℂ) ≠ 0 := by
    intro h
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hnorm
    linarith
  set w := (z + (a : ℂ)) / ((1 : ℂ) + (a : ℂ) * z)
  have hexp_w : Complex.exp (Complex.I * bcmMapComplex B t) = w := by
    rw [bcmMapComplex_def,
      show Complex.I * (-Complex.I * Complex.log w) = Complex.log w by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring,
      Complex.exp_log (div_ne_zero hnum_ne hden_ne)]
  have h2a_expB : 2 * (a : ℂ) * (Real.exp B : ℂ) = (a : ℂ) ^ 2 + 1 := by
    have hreal : 2 * a * Real.exp B = a ^ 2 + 1 := by
      have ha_inv : a⁻¹ = Real.exp B + Real.sqrt (-1 + Real.exp (2 * B)) :=
        inv_eq_of_mul_eq_one_right hmul_conj
      have ha_sum : a + a⁻¹ = 2 * Real.exp B := by
        rw [ha_inv]
        dsimp only [a]
        rw [bcmParam_def]
        ring
      calc 2 * a * Real.exp B = a * (2 * Real.exp B) := by ring
        _ = a * (a + a⁻¹) := by rw [← ha_sum]
        _ = a ^ 2 + a * a⁻¹ := by ring
        _ = a ^ 2 + 1 := by rw [mul_inv_cancel₀ ha₀.ne']
    exact_mod_cast hreal
  have ha2_ne : (1 - (a : ℂ) ^ 2) ≠ 0 := by
    have : 1 - a ^ 2 ≠ 0 := by nlinarith
    exact_mod_cast this
  have havoid (s : ℝ) (hs_eq : s = -B ∨ s = B) :
      bcmMapComplex B t ≠ 2 * (k : ℂ) * Real.pi - (s : ℂ) * Complex.I := by
    intro hEq
    have harg : Complex.I * (2 * (k : ℂ) * Real.pi - (s : ℂ) * Complex.I) =
        (s : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc Complex.I * (2 * (k : ℂ) * Real.pi - (s : ℂ) * Complex.I)
          = -(s : ℂ) * (Complex.I * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
        _ = (s : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [Complex.I_mul_I]; ring
    have hw_eq : w = (Real.exp s : ℂ) := by
      rw [← hexp_w, hEq, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.ofReal_exp]
    have hcross : z + (a : ℂ) = (Real.exp s : ℂ) * ((1 : ℂ) + (a : ℂ) * z) :=
      (div_eq_iff hden_ne).mp hw_eq
    rcases hs_eq with rfl | rfl
    · rw [Real.exp_neg, Complex.ofReal_inv] at hcross
      have hexpC_ne : ((Real.exp B : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos B).ne'
      have hmulB : (Real.exp B : ℂ) * (z + (a : ℂ)) = (1 : ℂ) + (a : ℂ) * z := by
        have h1 := congrArg (fun u : ℂ ↦ (Real.exp B : ℂ) * u) hcross
        rwa [← mul_assoc (Real.exp B : ℂ), mul_inv_cancel₀ hexpC_ne, one_mul] at h1
      have hmul2a := congrArg (fun u : ℂ ↦ 2 * (a : ℂ) * u) hmulB
      rw [← mul_assoc (2 * (a : ℂ)), h2a_expB] at hmul2a
      have hfac : (1 - (a : ℂ) ^ 2) * (z - (a : ℂ)) = 0 := by
        calc (1 - (a : ℂ) ^ 2) * (z - (a : ℂ))
            = ((a : ℂ) ^ 2 + 1) * (z + (a : ℂ)) -
                2 * (a : ℂ) * ((1 : ℂ) + (a : ℂ) * z) := by ring
          _ = 0 := sub_eq_zero.mpr hmul2a
      have hza : z = (a : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha2_ne)
      have hznorm : ‖z‖ = a := by
        rw [hza, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      linarith
    · have hmul2a := congrArg (fun u : ℂ ↦ 2 * (a : ℂ) * u) hcross
      rw [← mul_assoc (2 * (a : ℂ)), h2a_expB] at hmul2a
      have hfac : (1 - (a : ℂ) ^ 2) * ((a : ℂ) * z - 1) = 0 := by
        calc (1 - (a : ℂ) ^ 2) * ((a : ℂ) * z - 1)
            = 2 * (a : ℂ) * (z + (a : ℂ)) -
                ((a : ℂ) ^ 2 + 1) * ((1 : ℂ) + (a : ℂ) * z) := by ring
          _ = 0 := sub_eq_zero.mpr hmul2a
      have haz : (a : ℂ) * z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha2_ne)
      have hznorm : a * ‖z‖ = 1 := by
        have h1 := congrArg norm haz
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀.le, norm_one] at h1
      have ha_mul : a * ‖z‖ < a * a⁻¹ := mul_lt_mul_of_pos_left hz_lt ha₀
      rw [mul_inv_cancel₀ ha₀.ne'] at ha_mul
      linarith
  refine ⟨?_, ?_⟩
  · simpa [sub_eq_add_neg] using havoid (-B) (Or.inl rfl)
  · exact havoid B (Or.inr rfl)

/-! #### 2.3. Section 3.2.3: Iterated Sine Map (ISM) -/

/-- Single sine-contraction step $\phi(t) = t - a \sin t$. -/
noncomputable def iterSinStep (a t : ℝ) : ℝ := t - a * Real.sin t

theorem iterSinStep_def (a t : ℝ) : iterSinStep a t = t - a * Real.sin t := by rfl

/-- Iterated sine map $x(t) = \phi(\phi(t)) = t - a\sin t - a\sin(t - a\sin t)$ (Eq. (17)). -/
noncomputable def ismMap (a t : ℝ) : ℝ := iterSinStep a (iterSinStep a t)

theorem ismMap_def (a t : ℝ) :
    ismMap a t = t - a * Real.sin t - a * Real.sin (t - a * Real.sin t) := by rfl

/-- Derivative $x'(t) = (1 - a\cos t)(1 - a\cos(t - a\sin t))$ (Eq. (18)). -/
noncomputable def ismMapDeriv (a t : ℝ) : ℝ :=
  (1 - a * Real.cos t) * (1 - a * Real.cos (t - a * Real.sin t))

theorem ismMapDeriv_def (a t : ℝ) :
    ismMapDeriv a t = (1 - a * Real.cos t) * (1 - a * Real.cos (t - a * Real.sin t)) := by rfl

/-- Complex extension $x(t) = t - a\sin t - a\sin(t - a\sin t)$ of the iterated sine map. -/
noncomputable def ismMapComplex (a : ℝ) (t : ℂ) : ℂ :=
  (t - a * Complex.sin t) - a * Complex.sin (t - a * Complex.sin t)

theorem ismMapComplex_def (a : ℝ) (t : ℂ) :
    ismMapComplex a t = (t - a * Complex.sin t) - a * Complex.sin (t - a * Complex.sin t) := by rfl

/-- Heuristic parameter $a = 1 + B/5 - B^{2/5}$ for the iterated sine map (Section 3.2.3). -/
noncomputable def ismHeuristicParam (B : ℝ) : ℝ := 1 + B / 5 - B ^ (2 / 5 : ℝ)

theorem ismHeuristicParam_def (B : ℝ) :
    ismHeuristicParam B = 1 + B / 5 - B ^ (2 / 5 : ℝ) := by rfl

@[simp]
theorem ismMap_neg_pi (a : ℝ) : ismMap a (-Real.pi) = -Real.pi := by simp [ismMap_def]

@[simp]
theorem ismMap_pi (a : ℝ) : ismMap a Real.pi = Real.pi := by simp [ismMap_def]

theorem strictMono_ismMap {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) : StrictMono (ismMap a) := by
  have hstep : StrictMono (iterSinStep a) := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    have hderiv : deriv (iterSinStep a) t = 1 - a * Real.cos t :=
      ((hasDerivAt_id t).sub ((Real.hasDerivAt_sin t).const_mul a)).deriv
    rw [hderiv]
    have := Real.cos_le_one t; nlinarith
  exact hstep.comp hstep

theorem hasDerivAt_ismMap (a t : ℝ) : HasDerivAt (ismMap a) (ismMapDeriv a t) t := by
  have hstep : ∀ s : ℝ, HasDerivAt (iterSinStep a) (1 - a * Real.cos s) s := fun s ↦
    (hasDerivAt_id s).sub ((Real.hasDerivAt_sin s).const_mul a)
  have hfun : ismMap a = iterSinStep a ∘ iterSinStep a := rfl
  rw [hfun]
  refine ((hstep (iterSinStep a t)).comp t (hstep t)).congr_deriv ?_
  rw [ismMapDeriv_def, iterSinStep_def]; ring

theorem ismMapComplex_pure_imag_im (a lam : ℝ) :
    (ismMapComplex a (Complex.I * lam)).im =
      (lam - a * Real.sinh lam) - a * Real.sinh (lam - a * Real.sinh lam) := by
  have hstep : Complex.I * (lam : ℂ) - (a : ℂ) * Complex.sin (Complex.I * (lam : ℂ)) =
      Complex.I * ((lam - a * Real.sinh lam : ℝ) : ℂ) := by
    rw [mul_comm Complex.I (lam : ℂ), Complex.sin_mul_I, ← Complex.ofReal_sinh]; push_cast; ring
  rw [ismMapComplex_def, hstep, mul_comm Complex.I, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero]
  ring

/-- **Critical imaginary-axis height (Eq. (19))**: for $0 < a < 1$,
$$\mathrm{Im}\,x(i\,\mathrm{arcosh}(a^{-1})) =
  -\sqrt{1 - a^2} + a\sinh\!\left(\sqrt{1 - a^2} - \mathrm{arcosh}(a^{-1})\right) +
  \mathrm{arcosh}(a^{-1}).$$ -/
theorem ismMapComplex_arcosh_inv_im {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    (ismMapComplex a (Complex.I * Real.arcosh a⁻¹)).im =
      -Real.sqrt (1 - a ^ 2) +
        a * Real.sinh (Real.sqrt (1 - a ^ 2) - Real.arcosh a⁻¹) + Real.arcosh a⁻¹ := by
  have hsinh : a * Real.sinh (Real.arcosh a⁻¹) = Real.sqrt (1 - a ^ 2) := by
    rw [Real.sinh_arcosh ((one_le_inv₀ ha₀).mpr ha₁.le),
      show (a⁻¹) ^ 2 - 1 = (1 - a ^ 2) / a ^ 2 by field_simp [ha₀.ne'],
      Real.sqrt_div (by nlinarith), Real.sqrt_sq ha₀.le]
    exact mul_div_cancel₀ _ ha₀.ne'
  rw [ismMapComplex_pure_imag_im, hsinh,
    show Real.arcosh a⁻¹ - Real.sqrt (1 - a ^ 2) =
      -(Real.sqrt (1 - a ^ 2) - Real.arcosh a⁻¹) by ring,
    Real.sinh_neg]
  ring

theorem ismHeuristicParam_mem_Ioo {B : ℝ} (hB₀ : 0 < B) (hB₁ : B ≤ 3 / 2) :
    0 < ismHeuristicParam B ∧ ismHeuristicParam B < 1 := by
  have hrpow_pow : (B ^ (2 / 5 : ℝ)) ^ 5 = B ^ 2 := by
    rw [← Real.rpow_mul_natCast hB₀.le]; norm_num
  have hrpow_pos : 0 < B ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hB₀ _
  refine ⟨?_, ?_⟩
  · rw [ismHeuristicParam_def, sub_pos]
    have hpow_lt : (B ^ (2 / 5 : ℝ)) ^ 5 < (1 + B / 5) ^ 5 := by
      rw [hrpow_pow]
      rcases le_or_gt B 1 with hB_le1 | hB_gt1
      · have h1 : B ^ 2 ≤ 1 := by nlinarith
        have h2 : (1 : ℝ) < (1 + B / 5) ^ 5 := one_lt_pow₀ (by linarith) (by norm_num)
        linarith
      · have h1 : B ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
        have h2 : (6 / 5 : ℝ) ^ 5 < (1 + B / 5) ^ 5 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        linarith [show ((3 / 2 : ℝ) ^ 2 : ℝ) < (6 / 5 : ℝ) ^ 5 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (by linarith) hpow_lt
  · rw [ismHeuristicParam_def]
    have hpow_lt : (B / 5) ^ 5 < (B ^ (2 / 5 : ℝ)) ^ 5 := by
      rw [hrpow_pow]
      have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB₀
      have hB3_lt : B ^ 3 < 3125 := by nlinarith
      have hdiv : B ^ 5 / 3125 < B ^ 2 := by rw [div_lt_iff₀ (by norm_num)]; nlinarith
      linarith [show (B / 5) ^ 5 = B ^ 5 / 3125 by ring]
    have hlt := lt_of_pow_lt_pow_left₀ 5 hrpow_pos.le hpow_lt
    linarith

/-! ### 3. Section 5.1: Periodic Benchmark Integrands -/

/-- Periodic benchmark $f_1(x; \varepsilon) = \log(\cosh\varepsilon - \cos x) +
(\cosh\varepsilon - \cos x)^{3/10}$ (Eq. (49)). -/
noncomputable def periodicBench1 (eps : ℝ) (z : ℂ) : ℂ :=
  Complex.log (Complex.cosh eps - Complex.cos z) +
    (Complex.cosh eps - Complex.cos z) ^ (3 / 10 : ℂ)

/-- Periodic benchmark $f_2(x; \varepsilon) = (\cosh\varepsilon - \cos x)^{-1/2}$ (Eq. (50)). -/
noncomputable def periodicBench2 (eps : ℝ) (z : ℂ) : ℂ :=
  1 / (Complex.cosh eps - Complex.cos z) ^ (1 / 2 : ℂ)

/-- Periodic benchmark $f_3(x; \varepsilon) = \cos^2(6x) / (\cosh\varepsilon - \cos x)^{1/2}$
(Eq. (51)). -/
noncomputable def periodicBench3 (eps : ℝ) (z : ℂ) : ℂ :=
  Complex.cos (6 * z) ^ 2 / (Complex.cosh eps - Complex.cos z) ^ (1 / 2 : ℂ)

/-- Periodic benchmark $f_4(x; \varepsilon) = (\cosh 1 + \cos x)^{1/2} /
(\cosh\varepsilon - \cos x)^{1/2}$ (Eq. (52)). -/
noncomputable def periodicBench4 (eps : ℝ) (z : ℂ) : ℂ :=
  (Complex.cosh 1 + Complex.cos z) ^ (1 / 2 : ℂ) /
    (Complex.cosh eps - Complex.cos z) ^ (1 / 2 : ℂ)

theorem periodicBench1_periodic (eps : ℝ) (z : ℂ) :
    periodicBench1 eps (z + 2 * Real.pi) = periodicBench1 eps z := by
  simp [periodicBench1, Complex.cos_add_two_pi]

theorem periodicBench2_periodic (eps : ℝ) (z : ℂ) :
    periodicBench2 eps (z + 2 * Real.pi) = periodicBench2 eps z := by
  simp [periodicBench2, Complex.cos_add_two_pi]

theorem periodicBench3_periodic (eps : ℝ) (z : ℂ) :
    periodicBench3 eps (z + 2 * Real.pi) = periodicBench3 eps z := by
  simp only [periodicBench3, Complex.cos_add_two_pi,
    show 6 * (z + 2 * (Real.pi : ℂ)) = (6 * z + 2 * Real.pi) + 2 * Real.pi + 2 * Real.pi +
      2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring]

theorem periodicBench4_periodic (eps : ℝ) (z : ℂ) :
    periodicBench4 eps (z + 2 * Real.pi) = periodicBench4 eps z := by
  simp [periodicBench4, Complex.cos_add_two_pi]

/-- Branch-point vanishing $\cosh\varepsilon - \cos(2\pi k \pm \varepsilon i) = 0$ (Section 5.1,
line 476). -/
theorem cosh_eps_sub_cos_eq_zero_at_imag (eps : ℝ) (k : ℤ) :
    Complex.cosh eps - Complex.cos (2 * (k : ℂ) * Real.pi + (eps : ℂ) * Complex.I) = 0 ∧
      Complex.cosh eps - Complex.cos (2 * (k : ℂ) * Real.pi - (eps : ℂ) * Complex.I) = 0 := by
  have hcos_plus :
      Complex.cos (2 * (k : ℂ) * Real.pi + (eps : ℂ) * Complex.I) = Complex.cosh eps := by
    rw [add_comm, show 2 * (k : ℂ) * Real.pi = (k : ℂ) * (2 * Real.pi) by ring,
      Complex.cos_add_int_mul_two_pi, Complex.cos_mul_I]
  have hcos_minus :
      Complex.cos (2 * (k : ℂ) * Real.pi - (eps : ℂ) * Complex.I) = Complex.cosh eps := by
    rw [sub_eq_add_neg, add_comm, show 2 * (k : ℂ) * Real.pi = (k : ℂ) * (2 * Real.pi) by ring,
      Complex.cos_add_int_mul_two_pi, Complex.cos_neg, Complex.cos_mul_I]
  exact ⟨sub_eq_zero.mpr hcos_plus.symm, sub_eq_zero.mpr hcos_minus.symm⟩

/-- Secondary branch-point vanishing $\cosh 1 + \cos(2\pi k + \pi \pm i) = 0$ for
`periodicBench4` (Section 5.1, line 476). -/
theorem cosh_one_add_cos_eq_zero_at_pi_imag (k : ℤ) :
    Complex.cosh 1 + Complex.cos (2 * (k : ℂ) * Real.pi + Real.pi + Complex.I) = 0 ∧
      Complex.cosh 1 + Complex.cos (2 * (k : ℂ) * Real.pi + Real.pi - Complex.I) = 0 := by
  have hplus : Complex.cos (2 * (k : ℂ) * Real.pi + Real.pi + Complex.I) = -Complex.cosh 1 := by
    rw [show 2 * (k : ℂ) * Real.pi + Real.pi + Complex.I =
        (Complex.I + Real.pi) + (k : ℂ) * (2 * Real.pi) by ring,
      Complex.cos_add_int_mul_two_pi, Complex.cos_add_pi,
      show Complex.I = (1 : ℂ) * Complex.I by ring, Complex.cos_mul_I]
  have hminus : Complex.cos (2 * (k : ℂ) * Real.pi + Real.pi - Complex.I) = -Complex.cosh 1 := by
    rw [show 2 * (k : ℂ) * Real.pi + Real.pi - Complex.I =
        (-Complex.I + Real.pi) + (k : ℂ) * (2 * Real.pi) by ring,
      Complex.cos_add_int_mul_two_pi, Complex.cos_add_pi, Complex.cos_neg,
      show Complex.I = (1 : ℂ) * Complex.I by ring, Complex.cos_mul_I]
  exact ⟨by rw [hplus]; ring, by rw [hminus]; ring⟩

end Papers.arxiv_2210_09954

end
