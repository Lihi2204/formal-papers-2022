module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00996.ConvolutionQuadrature

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lubich Operational Error Bound and Modified Convolution Quadrature

This module continues `Papers/arxiv_2203_00996/ConvolutionQuadrature.lean` and formalizes under
standard Lean axioms:

1. **Lubich second-order operational convergence (Section 2)**:
   `isBigO_cqContour_bdf2_sub_operationalConv` and
   `isBigO_cqContour_trapezoidal_sub_operationalConv`, proving
   $|K(\partial_t^{\Delta t}) g(t) - K(\partial_t) g(t)| = \mathcal{O}(\Delta t^2)$ as
   $\Delta t \to 0^+$ under half-plane holomorphy and $|K(z)| \le C_K |z|^\mu$.
2. **Finite propagation speed in the Laplace and Bromwich domains (Section 3)**:
   `norm_cexp_mul_oneSidedLaplace_le`, `norm_cexp_mul_oneSidedLaplace_le_of_poly_bound`,
   `bromwichHalfPlane_eq_zero_of_exp_mul_rpow_le`, and `operationalConv_eq_zero_of_exp_mul_rpow_le`.
3. **Modified convolution quadrature (Section 3)**:
   `modCQGenFun` ($e^{s^{\Delta t} t_m} K(s^{\Delta t}) =
   \zeta^m e^{t_m \delta(\zeta)/\Delta t} K(\delta(\zeta)/\Delta t)$),
   `modCQWeight` (including Cauchy circle integral and vanishing for $j < m$),
   `modCQDiscrete` (vanishing for $n < m$), the repaired contour-to-discrete identity
   `modCQContourRepaired_eq_modCQDiscrete`, and counterexamples showing the literal printed factor
   $e^{s^{\Delta t} t}$ in `modCQContourLiteral` disagrees with `modCQDiscrete`.

## Source correspondence

In `template.tex`:

- Section 2 (lines 180–203): `isBigO_cqContour_bdf2_sub_operationalConv`,
  `isBigO_cqContour_trapezoidal_sub_operationalConv`
- Section 3 (, , , lines 221–239):
  `norm_cexp_mul_oneSidedLaplace_le`, `norm_cexp_mul_oneSidedLaplace_le_of_poly_bound`,
  `bromwichHalfPlane_eq_zero_of_exp_mul_rpow_le`, `operationalConv_eq_zero_of_exp_mul_rpow_le`
- Section 3 (, , lines 240–258): `modCQGenFun`,
  `modCQGenFun_eq_tm`, `modCQWeight`, `modCQWeight_eq_zero_of_lt`, `modCQDiscrete`,
  `modCQDiscrete_eq_zero_of_lt`, `modCQContourRepaired`, `modCQContourRepaired_eq_modCQDiscrete`

## Formalization Notes

In Section 3 (`template.tex`, lines 241–246, `arXiv:2203.00996v1`),
the piecewise Bromwich contour definition of $K(\partial_t^{\Delta t}; t_m) g(t)$ prints the
second exponential factor as $e^{s^{\Delta t} t}$ rather than $e^{s^{\Delta t} t_m}$. With
$e^{s^{\Delta t} t_m}$ (`modCQContourRepaired`), evaluating at $t_n = n \Delta t$ matches the
discrete convolution `\eqref{eq:mod_cq}` (`modCQDiscrete`) with generating function
`\eqref{eq:mod_cq_weights}` (`modCQContourRepaired_eq_modCQDiscrete`). With the literal printed
factor $e^{s^{\Delta t} t}$ (`modCQContourLiteral`), equality fails on smooth causal data, as
witnessed in `modCQContourLiteral_ne_modCQDiscrete_const_one` and
`modCQContourLiteral_ne_modCQDiscrete_inv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_00996

open Complex Filter MeasureTheory Set Topology

/-! ### Lubich Second-Order Operational Quadrature Error Bound -/

private lemma nonneg_const_of_rpow_bound_aux {σ C ν : ℝ} (hσ : 0 < σ) {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ C * ‖s‖ ^ ν) : 0 ≤ C := by
  have h1 := hF (σ : ℂ) (by simp)
  have hnorm : (0 : ℝ) < ‖(σ : ℂ)‖ ^ ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
    exact Real.rpow_pos_of_pos hσ ν
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hnorm

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hnx : ‖-x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hx0]; linarith
  have hb := Real.norm_exp_sub_one_sub_id_le (x := -x) hnx
  rw [Real.norm_eq_abs, abs_le] at hb
  have hnx2 : ‖-x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, abs_neg, sq_abs]
  have hsub : Real.exp (-x) - (1 - x) ≤ x ^ 2 := by linarith [hb.2, hnx2]
  nlinarith

private lemma re_and_norm_cqDiscreteSymbol_bdf2 {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt)
    (hprod : σ * dt ≤ 1 / 4) {s : ℂ} (hs : s.re = σ) :
    σ / 2 ≤ (cqDiscreteSymbol bdf2Symbol dt s).re ∧
      1 + ‖cqDiscreteSymbol bdf2Symbol dt s‖ ≤ (dt ^ 2 + 8 / σ) / dt ^ 2 := by
  set ζ : ℂ := Complex.exp (-s * dt)
  have hζ_norm : ‖ζ‖ = Real.exp (-σ * dt) := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, hs]
  have hζ_lt1 : ‖ζ‖ ≤ 1 := by
    rw [hζ_norm, Real.exp_le_one_iff]; nlinarith
  have hexp2 : σ * dt ≤ 1 - Real.exp (-(2 * σ * dt)) := by
    have h := one_sub_exp_neg_ge_half (x := 2 * σ * dt) (by positivity) (by linarith)
    linarith
  have hre : σ / 2 ≤ (cqDiscreteSymbol bdf2Symbol dt s).re := by
    rw [cqDiscreteSymbol_def, Complex.div_ofReal_re, le_div_iff₀ hdt, re_bdf2Symbol_eq, hζ_norm,
      ← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (-σ * dt) = -(2 * σ * dt) := by push_cast; ring
    rw [h2]; nlinarith [sq_nonneg (1 - ζ.re)]
  have hnorm_bdf : ‖bdf2Symbol ζ‖ ≤ 4 := by
    have h1ζ : ‖1 - ζ‖ ≤ 2 := (norm_sub_le 1 ζ).trans (by simp only [norm_one]; linarith)
    rw [bdf2Symbol_def]
    calc ‖(1 - ζ) + (1 / 2 : ℂ) * (1 - ζ) ^ 2‖
        ≤ ‖1 - ζ‖ + ‖(1 / 2 : ℂ) * (1 - ζ) ^ 2‖ := norm_add_le _ _
      _ ≤ 2 + (1 / 2) * 2 ^ 2 := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow]
          nlinarith [norm_nonneg (1 - ζ)]
      _ = 4 := by norm_num
  refine ⟨hre, ?_⟩
  rw [cqDiscreteSymbol_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hdt.le]
  have h4 : 4 / dt ≤ (8 / σ) / dt ^ 2 := by
    rw [div_le_div_iff₀ hdt (sq_pos_of_pos hdt)]
    calc 4 * dt ^ 2 = 4 * (σ * dt) * (dt / σ) := by field_simp [hσ.ne']
      _ ≤ 1 * (dt / σ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (8 / σ) * dt := by field_simp [hσ.ne']; linarith
  have hdiv : ‖bdf2Symbol ζ‖ / dt ≤ 4 / dt := div_le_div_of_nonneg_right hnorm_bdf hdt.le
  rw [add_div, div_self (sq_pos_of_pos hdt).ne']
  linarith

private lemma re_and_norm_cqDiscreteSymbol_trapezoidal {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt)
    (hprod : σ * dt ≤ 1 / 4) {s : ℂ} (hs : s.re = σ) :
    σ / 2 ≤ (cqDiscreteSymbol trapezoidalSymbol dt s).re ∧
      1 + ‖cqDiscreteSymbol trapezoidalSymbol dt s‖ ≤ (dt ^ 2 + 8 / σ) / dt ^ 2 := by
  set ζ : ℂ := Complex.exp (-s * dt)
  have hζ_norm : ‖ζ‖ = Real.exp (-σ * dt) := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, hs]
  have hζ_le1 : ‖ζ‖ ≤ 1 := by rw [hζ_norm, Real.exp_le_one_iff]; nlinarith
  have h1p_le : ‖1 + ζ‖ ≤ 2 := (norm_add_le 1 ζ).trans (by simp only [norm_one]; linarith)
  have h1p_ge : (σ * dt) / 2 ≤ ‖1 + ζ‖ := by
    have hlow : (σ * dt) / 2 ≤ 1 - Real.exp (-(σ * dt)) :=
      one_sub_exp_neg_ge_half (by positivity) (by linarith)
    rw [show -(σ * dt) = -σ * dt by ring] at hlow
    have htri : ‖(1 : ℂ)‖ - ‖-ζ‖ ≤ ‖(1 : ℂ) - (-ζ)‖ := norm_sub_norm_le 1 (-ζ)
    rw [norm_one, norm_neg, hζ_norm, sub_neg_eq_add] at htri
    exact hlow.trans htri
  have h1p_pos : 0 < ‖1 + ζ‖ := lt_of_lt_of_le (by positivity) h1p_ge
  have hexp2 : σ * dt ≤ 1 - Real.exp (-(2 * σ * dt)) := by
    have h := one_sub_exp_neg_ge_half (x := 2 * σ * dt) (by positivity) (by nlinarith)
    linarith
  have hre : σ / 2 ≤ (cqDiscreteSymbol trapezoidalSymbol dt s).re := by
    rw [cqDiscreteSymbol_def, Complex.div_ofReal_re, le_div_iff₀ hdt, re_trapezoidalSymbol_eq,
      le_div_iff₀ (sq_pos_of_pos h1p_pos), hζ_norm, ← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (-σ * dt) = -(2 * σ * dt) := by push_cast; ring
    rw [h2]
    have hsq4 : ‖1 + ζ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + ζ)]
    calc (σ / 2 * dt) * ‖1 + ζ‖ ^ 2 ≤ (σ / 2 * dt) * 4 :=
          mul_le_mul_of_nonneg_left hsq4 (by positivity)
      _ = 2 * (σ * dt) := by ring
      _ ≤ 2 * (1 - Real.exp (-(2 * σ * dt))) := by linarith
  refine ⟨hre, ?_⟩
  rw [cqDiscreteSymbol_def, trapezoidalSymbol_def, norm_div, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hdt.le]
  have h1m : ‖1 - ζ‖ ≤ 2 := (norm_sub_le 1 ζ).trans (by simp only [norm_one]; linarith)
  have hq : 2 * ‖1 - ζ‖ / ‖1 + ζ‖ / dt ≤ (8 / σ) / dt ^ 2 := by
    calc 2 * ‖1 - ζ‖ / ‖1 + ζ‖ / dt ≤ 4 / ((σ * dt) / 2) / dt := by
          gcongr; linarith
      _ = (8 / σ) / dt ^ 2 := by field_simp [hσ.ne', hdt.ne']; ring
  rw [add_div, div_self (sq_pos_of_pos hdt).ne']
  linarith

private lemma cqContour_error_of_symbol_bounds {δ K : ℂ → ℂ} {σ CK μ : ℝ}
    (hσ : 0 < σ) (hK_diff : DifferentiableOn ℂ K {z : ℂ | 0 < z.re})
    (hK_b : ∀ z : ℂ, σ / 4 ≤ z.re → ‖K z‖ ≤ CK * ‖z‖ ^ μ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_taylor : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖δ (Complex.exp (-z)) - z‖ ≤ 2 * ‖z‖ ^ 3)
    (hδ_line : ∀ {dt : ℝ}, 0 < dt → σ * dt ≤ 1 / 4 → ∀ {s : ℂ}, s.re = σ →
      σ / 2 ≤ (cqDiscreteSymbol δ dt s).re ∧
        1 + ‖cqDiscreteSymbol δ dt s‖ ≤ (dt ^ 2 + 8 / σ) / dt ^ 2)
    {g : ℝ → ℂ}
    (hg : ContDiff ℝ (2 * ⌈max μ 0⌉₊ + 5) g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint : IntegrableOn (fun u : ℝ ↦
      Real.exp (-σ * u) * ‖iteratedDeriv (2 * ⌈max μ 0⌉₊ + 5) g u‖) (Ioi 0))
    (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dt : ℝ, 0 < dt → dt ≤ min 1 (1 / (4 * σ)) →
      ‖cqContour δ dt σ K (oneSidedLaplace g) t -
          operationalConv σ K (oneSidedLaplace g) t‖ ≤ C * dt ^ 2 := by
  let k : ℕ := ⌈max μ 0⌉₊
  let m : ℕ := 2 * k + 5
  have hCK0 : 0 ≤ CK := nonneg_const_of_rpow_bound_aux (by positivity : 0 < σ / 4) hK_b
  let CK1 : ℝ := max CK (CK * (σ / 4) ^ μ)
  have hCK1_nn : 0 ≤ CK1 := le_trans hCK0 (le_max_left _ _)
  have hK_poly : ∀ z : ℂ, σ / 4 ≤ z.re → ‖K z‖ ≤ CK1 * (1 + ‖z‖) ^ k := fun z hz ↦ by
    have hz_norm : σ / 4 ≤ ‖z‖ := hz.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
    rcases le_or_gt μ 0 with hμ | hμ
    · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr (max_le hμ le_rfl)
      rw [hk0, pow_zero, mul_one]
      exact (hK_b z hz).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm hμ) hCK0).trans (le_max_right _ _))
    · have hμk : μ ≤ (k : ℝ) := (le_max_left μ 0).trans (Nat.le_ceil _)
      have hrp : ‖z‖ ^ μ ≤ (1 + ‖z‖) ^ k := by
        calc ‖z‖ ^ μ ≤ (1 + ‖z‖) ^ μ := Real.rpow_le_rpow (norm_nonneg z) (by linarith) hμ.le
          _ ≤ (1 + ‖z‖) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) hμk
          _ = (1 + ‖z‖) ^ k := Real.rpow_natCast _ _
      exact (hK_b z hz).trans ((mul_le_mul_of_nonneg_left hrp hCK0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  let Cd : ℝ := (4 / σ) * CK1 * (1 + σ / 4) ^ k
  have hCd_nn : 0 ≤ Cd := by positivity
  have hderiv_K : ∀ w : ℂ, σ / 2 ≤ w.re → ‖deriv K w‖ ≤ Cd * (1 + ‖w‖) ^ k := fun w hw ↦ by
    have hr : 0 < σ / 4 := by positivity
    have hsub : Metric.closedBall w (σ / 4) ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
      have hd : |z.re - w.re| ≤ σ / 4 :=
        (Complex.abs_re_le_norm (z - w)).trans (by simpa [dist_eq_norm] using hz)
      have hz_ge : σ / 4 ≤ z.re := by linarith [(abs_le.mp hd).1]
      exact lt_of_lt_of_le hr hz_ge
    have hcauchy := (hK_diff.mono hsub).deriv_eq_smul_circleIntegral hr
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrep : deriv K w =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(w, σ / 4), (1 / (z - w) ^ 2) • K z := by
      rw [hcauchy, smul_eq_mul, inv_mul_cancel_left₀ h2pi]
    rw [hrep, norm_mul, norm_inv]
    have hpi_n : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
      simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hb_sph : ‖∮ z in C(w, σ / 4), (1 / (z - w) ^ 2) • K z‖ ≤
        2 * Real.pi * (σ / 4) * (((σ / 4) ^ 2)⁻¹ * (CK1 * ((1 + σ / 4) * (1 + ‖w‖)) ^ k)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz ↦ ?_
      have hzw : ‖z - w‖ = σ / 4 := by simpa [dist_eq_norm] using hz
      have hz_re : σ / 4 ≤ z.re := by
        have hd : |z.re - w.re| ≤ σ / 4 := (Complex.abs_re_le_norm (z - w)).trans hzw.le
        linarith [(abs_le.mp hd).1]
      have h1z : 1 + ‖z‖ ≤ (1 + σ / 4) * (1 + ‖w‖) := by
        have hzn : ‖z‖ ≤ ‖w‖ + σ / 4 := by
          simpa [add_sub_cancel] using (norm_add_le w (z - w)).trans_eq (by rw [hzw])
        nlinarith [norm_nonneg w]
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hzw, one_div]
      exact mul_le_mul_of_nonneg_left
        ((hK_poly z hz_re).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h1z k) hCK1_nn)) (by positivity)
    calc ‖(2 : ℂ) * Real.pi * Complex.I‖⁻¹ * ‖∮ z in C(w, σ / 4), (1 / (z - w) ^ 2) • K z‖
        ≤ (2 * Real.pi)⁻¹ *
            (2 * Real.pi * (σ / 4) * (((σ / 4) ^ 2)⁻¹ *
              (CK1 * ((1 + σ / 4) * (1 + ‖w‖)) ^ k))) := by
          rw [hpi_n]; exact mul_le_mul_of_nonneg_left hb_sph (by positivity)
      _ = Cd * (1 + ‖w‖) ^ k := by
          dsimp [Cd]; rw [mul_pow]; field_simp [Real.pi_ne_zero, hσ.ne']
  have h0 : ∀ j < m, iteratedDeriv j g 0 = 0 :=
    fun j hj ↦ iteratedDeriv_zero_of_causal hg hcausal hj.le
  have hint0 := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint).1
  let CG : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * ‖iteratedDeriv m g u‖
  have hCG_nn : 0 ≤ CG := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  let A : ℝ := 1 + σ⁻¹
  let B : ℝ := 1 + 8 / σ
  let Clow : ℝ := 2 * Cd * (2 * A) ^ k * CG * σ ^ (-(k : ℝ))
  let Chigh : ℝ := CK1 * (B ^ k * 2 ^ (2 * k + 2) * σ⁻¹ + A ^ k * 4 * σ ^ (-(k : ℝ) - 1)) * CG
  let Cpt : ℝ := Clow + Chigh
  let Ctot : ℝ := (2 * Real.pi)⁻¹ * Real.exp (σ * t) * Cpt * (Real.pi / σ)
  refine ⟨Ctot, by positivity, fun dt hdt hdt_le ↦ ?_⟩
  have hdt1 : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hprod : σ * dt ≤ 1 / 4 := by
    have h2 : dt ≤ 1 / (4 * σ) := hdt_le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left h2 hσ.le).trans_eq (by field_simp [hσ.ne'])
  have hpt : ∀ y : ℝ,
      ‖(K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          K ((σ : ℂ) + (y : ℂ) * Complex.I)) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Cpt * dt ^ 2) * ‖(σ : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2 := fun y ↦ by
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    set sdt : ℂ := cqDiscreteSymbol δ dt s
    have hs_re : s.re = σ := by simp [s]
    have hs_ge : σ ≤ ‖s‖ := hs_re ▸ (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
    have hs_pos : 0 < ‖s‖ := hσ.trans_le hs_ge
    have h1s : 1 + ‖s‖ ≤ A * ‖s‖ := by
      dsimp [A]; rw [add_mul, one_mul, inv_mul_eq_div]
      linarith [(one_le_div hσ).mpr hs_ge]
    obtain ⟨hsdt_re, hsdt_norm⟩ := hδ_line hdt hprod hs_re
    have hGs : ‖oneSidedLaplace g s‖ ≤ ‖s‖⁻¹ ^ m * CG :=
      norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint (by simp [s])
    rcases le_or_gt ‖s * (dt : ℂ)‖ (1 / 2) with hlow | hhigh
    · have hdiff_s : ‖sdt - s‖ ≤ 2 * ‖s‖ ^ 3 * dt ^ 2 := by
        have h := hδ_taylor (s * dt) hlow
        have heq : sdt - s = (δ (Complex.exp (-(s * dt))) - s * dt) / dt := by
          change cqDiscreteSymbol δ dt s - s = _
          rw [cqDiscreteSymbol_def, neg_mul]; field_simp [Complex.ofReal_ne_zero.mpr hdt.ne']
        rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hdt.le]
        calc ‖δ (Complex.exp (-(s * dt))) - s * dt‖ / dt
            ≤ (2 * ‖s * (dt : ℂ)‖ ^ 3) / dt := div_le_div_of_nonneg_right h hdt.le
          _ = 2 * ‖s‖ ^ 3 * dt ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdt.le, mul_pow]
              field_simp [hdt.ne']
      have hsdt_2s : ‖sdt‖ ≤ 2 * ‖s‖ := by
        have h1 : ‖s * (dt : ℂ)‖ = ‖s‖ * dt := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdt.le]
        have hlow' : ‖s‖ * dt ≤ 1 / 2 := h1 ▸ hlow
        have h2 : (‖s‖ * dt) ^ 2 ≤ 1 / 4 := by
          calc (‖s‖ * dt) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlow' 2
            _ = 1 / 4 := by norm_num
        have h3 : ‖sdt - s‖ ≤ ‖s‖ / 2 := by
          calc ‖sdt - s‖ ≤ 2 * ‖s‖ ^ 3 * dt ^ 2 := hdiff_s
            _ = 2 * ‖s‖ * (‖s‖ * dt) ^ 2 := by ring
            _ ≤ 2 * ‖s‖ * (1 / 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ‖s‖ / 2 := by ring
        calc ‖sdt‖ = ‖s + (sdt - s)‖ := by rw [add_sub_cancel]
          _ ≤ ‖s‖ + ‖sdt - s‖ := norm_add_le _ _
          _ ≤ 2 * ‖s‖ := by linarith
      let S : Set ℂ := Metric.closedBall (0 : ℂ) (2 * ‖s‖) ∩ {w : ℂ | σ / 2 ≤ w.re}
      have hconv : Convex ℝ S :=
        (convex_closedBall (0 : ℂ) (2 * ‖s‖)).inter (convex_halfSpace_re_ge (σ / 2))
      have hs_mem : s ∈ S :=
        ⟨by simp [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg s],
         by change σ / 2 ≤ s.re; rw [hs_re]; linarith⟩
      have hsdt_mem : sdt ∈ S :=
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hsdt_2s, hsdt_re⟩
      have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (s := S) (f := K)
        (fun w hw ↦ hK_diff.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (lt_of_lt_of_le (by positivity : (0 : ℝ) < σ / 2) hw.2)))
        (C := Cd * (2 * (1 + ‖s‖)) ^ k)
        (fun w hw ↦ ?_) hs_mem hsdt_mem
      · have hmv' : ‖K sdt - K s‖ ≤ Cd * (2 * (1 + ‖s‖)) ^ k * ‖sdt - s‖ := hmv
        have hK_sub : ‖K sdt - K s‖ ≤ 2 * Cd * (2 * A) ^ k * ‖s‖ ^ (k + 3) * dt ^ 2 := by
          calc ‖K sdt - K s‖ ≤ Cd * (2 * (1 + ‖s‖)) ^ k * ‖sdt - s‖ := hmv'
            _ ≤ Cd * (2 * (A * ‖s‖)) ^ k * (2 * ‖s‖ ^ 3 * dt ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by linarith) k) hCd_nn)
                  hdiff_s (norm_nonneg _) (by positivity)
            _ = 2 * Cd * (2 * A) ^ k * ‖s‖ ^ (k + 3) * dt ^ 2 := by
                simp only [mul_pow, pow_add]; ring
        have hpow_m : ‖s‖ ^ (k + 3) * ‖s‖⁻¹ ^ m ≤ σ ^ (-(k : ℝ)) * ‖s‖⁻¹ ^ 2 := by
          have hm_eq : m = (k + 3) + k + 2 := by dsimp [m]; omega
          have heq0 : ‖s‖ ^ (k + 3) * (‖s‖⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ k * ‖s‖⁻¹ ^ 2) =
              (‖s‖ * ‖s‖⁻¹) ^ (k + 3) * ‖s‖⁻¹ ^ k * ‖s‖⁻¹ ^ 2 := by rw [mul_pow]; ring
          have hpow_split : ‖s‖⁻¹ ^ m = ‖s‖⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ k * ‖s‖⁻¹ ^ 2 := by
            rw [hm_eq, pow_add, pow_add]
          rw [hpow_split, heq0, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul]
          have hinv_k : ‖s‖⁻¹ ^ k ≤ σ ^ (-(k : ℝ)) := by
            rw [Real.rpow_neg hσ.le, Real.rpow_natCast, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ hs_ge) k
          exact mul_le_mul_of_nonneg_right hinv_k (by positivity)
        rw [norm_mul]
        calc ‖K sdt - K s‖ * ‖oneSidedLaplace g s‖
            ≤ (2 * Cd * (2 * A) ^ k * ‖s‖ ^ (k + 3) * dt ^ 2) * (‖s‖⁻¹ ^ m * CG) :=
              mul_le_mul hK_sub hGs (norm_nonneg _) (by positivity)
          _ = 2 * Cd * (2 * A) ^ k * CG * dt ^ 2 * (‖s‖ ^ (k + 3) * ‖s‖⁻¹ ^ m) := by ring
          _ ≤ 2 * Cd * (2 * A) ^ k * CG * dt ^ 2 * (σ ^ (-(k : ℝ)) * ‖s‖⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hpow_m (by positivity)
          _ ≤ (Cpt * dt ^ 2) * ‖s‖⁻¹ ^ 2 := by
              have : 0 ≤ Chigh * dt ^ 2 * ‖s‖⁻¹ ^ 2 := by positivity
              dsimp [Cpt, Clow]; nlinarith
      · have hwn : ‖w‖ ≤ 2 * ‖s‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw.1
        have hwre : σ / 2 ≤ w.re := hw.2
        exact (hderiv_K w hwre).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hCd_nn)
    · have h2sdt : 1 ≤ 2 * ‖s‖ * dt := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdt.le] at hhigh; linarith
      have hsdt_B : 1 + ‖sdt‖ ≤ B / dt ^ 2 :=
        hsdt_norm.trans (div_le_div_of_nonneg_right
          (by dsimp [B]; nlinarith [hdt1, hdt]) (by positivity))
      have hKsdt : ‖K sdt‖ ≤ CK1 * B ^ k * 2 ^ (2 * k + 2) * dt ^ 2 * ‖s‖ ^ (2 * k + 2) := by
        have h1 : ‖K sdt‖ ≤ CK1 * (B / dt ^ 2) ^ k :=
          (hK_poly sdt (by linarith)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsdt_B k) hCK1_nn)
        have h2 : 1 ≤ (2 * ‖s‖ * dt) ^ (2 * k + 2) := one_le_pow₀ h2sdt
        calc ‖K sdt‖ ≤ ‖K sdt‖ * (2 * ‖s‖ * dt) ^ (2 * k + 2) :=
              le_mul_of_one_le_right (norm_nonneg _) h2
          _ ≤ (CK1 * (B / dt ^ 2) ^ k) * (2 * ‖s‖ * dt) ^ (2 * k + 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = CK1 * B ^ k * 2 ^ (2 * k + 2) * dt ^ 2 * ‖s‖ ^ (2 * k + 2) := by
              rw [div_pow, ← pow_mul, mul_pow, mul_pow, pow_add dt (2 * k) 2]
              field_simp [hdt.ne']
      have hKs : ‖K s‖ ≤ CK1 * A ^ k * 4 * dt ^ 2 * ‖s‖ ^ (k + 2) := by
        have h1 : ‖K s‖ ≤ CK1 * (A * ‖s‖) ^ k :=
          (hK_poly s (by rw [hs_re]; linarith)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1s k) hCK1_nn)
        have h2 : 1 ≤ (2 * ‖s‖ * dt) ^ 2 := one_le_pow₀ h2sdt
        calc ‖K s‖ ≤ ‖K s‖ * (2 * ‖s‖ * dt) ^ 2 := le_mul_of_one_le_right (norm_nonneg _) h2
          _ ≤ (CK1 * (A * ‖s‖) ^ k) * (2 * ‖s‖ * dt) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = CK1 * A ^ k * 4 * dt ^ 2 * ‖s‖ ^ (k + 2) := by
              rw [mul_pow, mul_pow]; ring
      have hp1 : ‖s‖ ^ (2 * k + 2) * ‖s‖⁻¹ ^ m ≤ σ⁻¹ * ‖s‖⁻¹ ^ 2 := by
        have hm_eq : m = (2 * k + 2) + 1 + 2 := rfl
        have hpow_split : ‖s‖⁻¹ ^ m = ‖s‖⁻¹ ^ (2 * k + 2) * ‖s‖⁻¹ ^ 1 * ‖s‖⁻¹ ^ 2 := by
          rw [hm_eq, pow_add, pow_add]
        have heq1 : ‖s‖ ^ (2 * k + 2) * (‖s‖⁻¹ ^ (2 * k + 2) * ‖s‖⁻¹ ^ 1 * ‖s‖⁻¹ ^ 2) =
            (‖s‖ * ‖s‖⁻¹) ^ (2 * k + 2) * ‖s‖⁻¹ * ‖s‖⁻¹ ^ 2 := by rw [mul_pow]; ring
        rw [hpow_split, heq1, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hs_ge) (by positivity)
      have hp2 : ‖s‖ ^ (k + 2) * ‖s‖⁻¹ ^ m ≤ σ ^ (-(k : ℝ) - 1) * ‖s‖⁻¹ ^ 2 := by
        have hm_eq : m = (k + 2) + (k + 1) + 2 := by dsimp [m]; omega
        have hpow_split : ‖s‖⁻¹ ^ m = ‖s‖⁻¹ ^ (k + 2) * ‖s‖⁻¹ ^ (k + 1) * ‖s‖⁻¹ ^ 2 := by
          rw [hm_eq, pow_add, pow_add]
        have heq2 : ‖s‖ ^ (k + 2) * (‖s‖⁻¹ ^ (k + 2) * ‖s‖⁻¹ ^ (k + 1) * ‖s‖⁻¹ ^ 2) =
            (‖s‖ * ‖s‖⁻¹) ^ (k + 2) * ‖s‖⁻¹ ^ (k + 1) * ‖s‖⁻¹ ^ 2 := by rw [mul_pow]; ring
        have hinv_k : ‖s‖⁻¹ ^ (k + 1) ≤ σ ^ (-(k : ℝ) - 1) := by
          rw [show -(k : ℝ) - 1 = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hσ.le, Real.rpow_natCast, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ hs_ge) (k + 1)
        rw [hpow_split, heq2, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right hinv_k (by positivity)
      rw [norm_mul]
      calc ‖K sdt - K s‖ * ‖oneSidedLaplace g s‖
          ≤ (‖K sdt‖ + ‖K s‖) * (‖s‖⁻¹ ^ m * CG) :=
            mul_le_mul (norm_sub_le _ _) hGs (norm_nonneg _) (by positivity)
        _ ≤ (CK1 * B ^ k * 2 ^ (2 * k + 2) * dt ^ 2 * ‖s‖ ^ (2 * k + 2) +
              CK1 * A ^ k * 4 * dt ^ 2 * ‖s‖ ^ (k + 2)) * (‖s‖⁻¹ ^ m * CG) :=
            mul_le_mul_of_nonneg_right (add_le_add hKsdt hKs) (by positivity)
        _ = CK1 * B ^ k * 2 ^ (2 * k + 2) * CG * dt ^ 2 * (‖s‖ ^ (2 * k + 2) * ‖s‖⁻¹ ^ m) +
              CK1 * A ^ k * 4 * CG * dt ^ 2 * (‖s‖ ^ (k + 2) * ‖s‖⁻¹ ^ m) := by ring
        _ ≤ CK1 * B ^ k * 2 ^ (2 * k + 2) * CG * dt ^ 2 * (σ⁻¹ * ‖s‖⁻¹ ^ 2) +
              CK1 * A ^ k * 4 * CG * dt ^ 2 * (σ ^ (-(k : ℝ) - 1) * ‖s‖⁻¹ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity))
              (mul_le_mul_of_nonneg_left hp2 (by positivity))
        _ = (Chigh * dt ^ 2) * ‖s‖⁻¹ ^ 2 := by dsimp [Chigh]; ring
        _ ≤ (Cpt * dt ^ 2) * ‖s‖⁻¹ ^ 2 := by
            have : 0 ≤ Clow * dt ^ 2 * ‖s‖⁻¹ ^ 2 := by positivity
            dsimp [Cpt]; nlinarith
  have hcont_G : Continuous (fun y : ℝ ↦ oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0).comp_continuous
      (by fun_prop) fun _ ↦ by simp
  have hcont_K_line : Continuous (fun y : ℝ ↦ K ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    hK_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hσ
  have hcont_K_disc : Continuous (fun y : ℝ ↦
      K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I))) := by
    have hexp_lt : ∀ y : ℝ, ‖Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * dt)‖ < 1 := fun y ↦ by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      simp [Real.exp_lt_one_iff, mul_pos hσ hdt]
    have hδ_line_cont : Continuous (fun y : ℝ ↦
        cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      have h1 : Continuous (fun y : ℝ ↦
          δ (Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * dt))) :=
        hδ_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
          simpa [Metric.mem_ball] using hexp_lt y
      exact h1.div_const _
    exact hK_diff.continuousOn.comp_continuous hδ_line_cont fun y ↦
      lt_of_lt_of_le (by positivity) (hδ_line hdt hprod (by simp)).1
  have heq_inv : (fun y : ℝ ↦ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2) =
      fun y : ℝ ↦ (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * y) ^ 2)⁻¹ := by
    ext y
    have h1 : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + y ^ 2 := by
      simpa [sq, Complex.normSq_apply] using
        (Complex.normSq_eq_norm_sq ((σ : ℂ) + (y : ℂ) * Complex.I)).symm
    rw [inv_pow, h1, show σ ^ 2 + y ^ 2 = σ ^ 2 * (1 + (σ⁻¹ * y) ^ 2) by field_simp [hσ.ne'],
      mul_inv]
  have hdom_inv : Integrable (fun y : ℝ ↦ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2) volume :=
    heq_inv ▸ (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul _
  have hint_disc : Complex.VerticalIntegrable
      (fun s : ℂ ↦ Complex.exp (s * t) *
        (K (cqDiscreteSymbol δ dt s) * oneSidedLaplace g s)) σ := by
    have hcont1 : Continuous (fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          (K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I))) :=
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).mul (hcont_K_disc.mul hcont_G)
    refine (hdom_inv.const_mul (Real.exp (σ * t) * CK1 *
        ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k * CG * σ⁻¹ ^ (m - 2))).mono'
      hcont1.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    set sdt : ℂ := cqDiscreteSymbol δ dt s
    have hs_re : s.re = σ := by simp [s]
    have hs_ge : σ ≤ ‖s‖ := hs_re ▸ (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
    obtain ⟨hsdt_re, hsdt_norm⟩ := hδ_line hdt hprod hs_re
    have hGs := norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint (s := s) hs_re.ge
    have hKsdt : ‖K sdt‖ ≤ CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k :=
      (hK_poly sdt (by linarith)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsdt_norm k) hCK1_nn)
    have hexp : ‖Complex.exp (s * t)‖ = Real.exp (σ * t) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [s]
    have hm2 : m = (m - 2) + 2 := by dsimp [m]; omega
    have hinv_le : ‖s‖⁻¹ ^ (m - 2) ≤ σ⁻¹ ^ (m - 2) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ hs_ge) (m - 2)
    have hp_eq : Real.exp (σ * t) * ((CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k) * (‖s‖⁻¹ ^ m * CG)) =
        (Real.exp (σ * t) * CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k * CG) *
          ‖s‖⁻¹ ^ (m - 2) * ‖s‖⁻¹ ^ 2 := by
      conv_lhs => rw [hm2, pow_add]
      ring
    rw [norm_mul, norm_mul, hexp]
    calc Real.exp (σ * t) * (‖K sdt‖ * ‖oneSidedLaplace g s‖)
        ≤ Real.exp (σ * t) *
            ((CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k) * (‖s‖⁻¹ ^ m * CG)) := by gcongr
      _ = (Real.exp (σ * t) * CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k * CG) *
            ‖s‖⁻¹ ^ (m - 2) * ‖s‖⁻¹ ^ 2 := hp_eq
      _ ≤ (Real.exp (σ * t) * CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k * CG) *
            σ⁻¹ ^ (m - 2) * ‖s‖⁻¹ ^ 2 := by gcongr
      _ = (Real.exp (σ * t) * CK1 * ((dt ^ 2 + 8 / σ) / dt ^ 2) ^ k * CG * σ⁻¹ ^ (m - 2)) *
            ‖s‖⁻¹ ^ 2 := by ring
  have hint_cont : Complex.VerticalIntegrable
      (fun s : ℂ ↦ Complex.exp (s * t) * (K s * oneSidedLaplace g s)) σ := by
    have hcont2 : Continuous (fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          (K ((σ : ℂ) + (y : ℂ) * Complex.I) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I))) :=
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).mul (hcont_K_line.mul hcont_G)
    refine (hdom_inv.const_mul (Real.exp (σ * t) * CK1 * A ^ k * CG * σ⁻¹ ^ (k + 3))).mono'
      hcont2.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_ge : σ ≤ ‖s‖ := hs_re ▸ (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
    have hs_pos : 0 < ‖s‖ := hσ.trans_le hs_ge
    have h1s : 1 + ‖s‖ ≤ A * ‖s‖ := by
      dsimp [A]; rw [add_mul, one_mul, inv_mul_eq_div]; linarith [(one_le_div hσ).mpr hs_ge]
    have hKs : ‖K s‖ ≤ CK1 * A ^ k * ‖s‖ ^ k :=
      (hK_poly s (by simp [s]; linarith)).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h1s k) hCK1_nn).trans_eq (by rw [mul_pow]; ring))
    have hGs := norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint (s := s) hs_re.ge
    have hexp : ‖Complex.exp (s * t)‖ = Real.exp (σ * t) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [s]
    have hm_eq : m = k + (k + 3) + 2 := by dsimp [m]; omega
    have hpow_m : ‖s‖ ^ k * ‖s‖⁻¹ ^ m ≤ σ⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ 2 := by
      rw [hm_eq, pow_add, pow_add]
      have heq3 : ‖s‖ ^ k * (‖s‖⁻¹ ^ k * ‖s‖⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ 2) =
          (‖s‖ * ‖s‖⁻¹) ^ k * ‖s‖⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ 2 := by rw [mul_pow]; ring
      rw [heq3, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ hs_ge) (k + 3)) (by positivity)
    rw [norm_mul, norm_mul, hexp]
    calc Real.exp (σ * t) * (‖K s‖ * ‖oneSidedLaplace g s‖)
        ≤ Real.exp (σ * t) * ((CK1 * A ^ k * ‖s‖ ^ k) * (‖s‖⁻¹ ^ m * CG)) := by gcongr
      _ = (Real.exp (σ * t) * CK1 * A ^ k * CG) * (‖s‖ ^ k * ‖s‖⁻¹ ^ m) := by ring
      _ ≤ (Real.exp (σ * t) * CK1 * A ^ k * CG) * (σ⁻¹ ^ (k + 3) * ‖s‖⁻¹ ^ 2) := by gcongr
      _ = (Real.exp (σ * t) * CK1 * A ^ k * CG * σ⁻¹ ^ (k + 3)) * ‖s‖⁻¹ ^ 2 := by ring
  rw [cqContour_def, operationalConv_def, bromwichHalfPlane_def, bromwichHalfPlane_def,
    ← verticalLineIntegral_sub hint_disc hint_cont, verticalLineIntegral_def, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hI_val : ∫ y : ℝ, ‖(σ : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2 = Real.pi / σ := by
    rw [heq_inv, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hσ)]
    field_simp [hσ.ne']
  have hint_le : ‖∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          (K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
          (K ((σ : ℂ) + (y : ℂ) * Complex.I) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      Real.exp (σ * t) * (Cpt * dt ^ 2) * (Real.pi / σ) := by
    calc _ ≤ ∫ y : ℝ, (Real.exp (σ * t) * (Cpt * dt ^ 2)) *
            ‖(σ : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ^ 2 := by
          refine norm_integral_le_of_norm_le (hdom_inv.const_mul _)
            (Eventually.of_forall fun y ↦ ?_)
          set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
          have hexp : ‖Complex.exp (s * t)‖ = Real.exp (σ * t) := by
            rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [s]
          rw [← mul_sub, ← sub_mul, norm_mul, hexp, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hpt y) (Real.exp_pos _).le
      _ = Real.exp (σ * t) * (Cpt * dt ^ 2) * (Real.pi / σ) := by
          rw [integral_const_mul, hI_val]
  rw [hpi]
  calc (2 * Real.pi)⁻¹ * ‖_‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (σ * t) * (Cpt * dt ^ 2) * (Real.pi / σ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Ctot * dt ^ 2 := by dsimp [Ctot]; ring

/-- **Lubich second-order operational convergence for BDF2**:
$|K(\partial_t^{\Delta t}) g(t) - K(\partial_t) g(t)| = \mathcal{O}(\Delta t^2)$ as
$\Delta t \to 0^+$. -/
theorem isBigO_cqContour_bdf2_sub_operationalConv {K : ℂ → ℂ} {σ CK μ : ℝ}
    (hσ : 0 < σ) (hK_diff : DifferentiableOn ℂ K {z : ℂ | 0 < z.re})
    (hK_b : ∀ z : ℂ, σ / 4 ≤ z.re → ‖K z‖ ≤ CK * ‖z‖ ^ μ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (2 * ⌈max μ 0⌉₊ + 5) g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint : IntegrableOn (fun u : ℝ ↦
      Real.exp (-σ * u) * ‖iteratedDeriv (2 * ⌈max μ 0⌉₊ + 5) g u‖) (Ioi 0))
    (t : ℝ) :
    (fun dt : ℝ ↦ cqContour bdf2Symbol dt σ K (oneSidedLaplace g) t -
        operationalConv σ K (oneSidedLaplace g) t) =O[𝓝[>] 0] (fun dt : ℝ ↦ dt ^ 2) := by
  obtain ⟨C, -, hC⟩ := cqContour_error_of_symbol_bounds hσ hK_diff hK_b
    differentiable_bdf2Symbol.differentiableOn
    (fun _ hz ↦ norm_bdf2Symbol_exp_neg_sub_le (hz.trans (by norm_num)))
    (fun hdt hprod _ hs ↦ re_and_norm_cqDiscreteSymbol_bdf2 hσ hdt hprod hs)
    hg hcausal hint t
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < 1 / (4 * σ)))]
    with dt ⟨hdt0, hdt1⟩
  rw [Real.norm_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt0 hdt1.le

/-- **Lubich second-order operational convergence for the trapezoidal rule**:
$|K(\partial_t^{\Delta t}) g(t) - K(\partial_t) g(t)| = \mathcal{O}(\Delta t^2)$ as
$\Delta t \to 0^+$. -/
theorem isBigO_cqContour_trapezoidal_sub_operationalConv {K : ℂ → ℂ} {σ CK μ : ℝ}
    (hσ : 0 < σ) (hK_diff : DifferentiableOn ℂ K {z : ℂ | 0 < z.re})
    (hK_b : ∀ z : ℂ, σ / 4 ≤ z.re → ‖K z‖ ≤ CK * ‖z‖ ^ μ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (2 * ⌈max μ 0⌉₊ + 5) g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint : IntegrableOn (fun u : ℝ ↦
      Real.exp (-σ * u) * ‖iteratedDeriv (2 * ⌈max μ 0⌉₊ + 5) g u‖) (Ioi 0))
    (t : ℝ) :
    (fun dt : ℝ ↦ cqContour trapezoidalSymbol dt σ K (oneSidedLaplace g) t -
        operationalConv σ K (oneSidedLaplace g) t) =O[𝓝[>] 0] (fun dt : ℝ ↦ dt ^ 2) := by
  obtain ⟨C, -, hC⟩ := cqContour_error_of_symbol_bounds hσ hK_diff hK_b
    differentiableOn_trapezoidalSymbol
    (fun _ hz ↦ norm_trapezoidalSymbol_exp_neg_sub_le hz)
    (fun hdt hprod _ hs ↦ re_and_norm_cqDiscreteSymbol_trapezoidal hσ hdt hprod hs)
    hg hcausal hint t
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < 1 / (4 * σ)))]
    with dt ⟨hdt0, hdt1⟩
  rw [Real.norm_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt0 hdt1.le

/-! ### Section 3: Finite Propagation Speed in the Laplace and Bromwich Domains -/

private lemma integrable_Ioi_cexp_shift_of_vanish {u : ℝ → ℂ} {r σ : ℝ} (hr : 0 ≤ r)
    (hu_meas : AEStronglyMeasurable (fun t : ℝ ↦ u (t + r)) (volume.restrict (Ioi 0)))
    (hvanish : ∀ t : ℝ, t < r → u t = 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖u (t + r)‖) (Ioi 0))
    {s : ℂ} (hs : σ ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u (t + r)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u t) (Ioi 0) := by
  have hf_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u (t + r)) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.mul hu_meas
  have hf_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u (t + r)) (Ioi 0) := by
    refine hint.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hexp_le : Real.exp (-s.re * t) ≤ Real.exp (-σ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht0.le)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
  have hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u t) (Ioi 0) := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - r) volume volume := by
      refine ⟨measurable_id.sub_const r, ?_⟩
      simpa only [sub_eq_add_neg] using map_add_right_eq_self volume (-r)
    have hind : Integrable
        ((Ioi (0 : ℝ)).indicator (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * u (τ + r))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hf_int
    have hcomp : Integrable (fun t : ℝ ↦ Complex.exp (-s * (r : ℂ)) *
        ((Ioi (0 : ℝ)).indicator (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * u (τ + r)) (t - r)))
        volume :=
      (hmp.integrable_comp_of_integrable hind).const_mul _
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr ?_
    have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ r := ae_iff.mpr (by simp)
    filter_upwards [hae_ne] with t (ht_ne : t ≠ r)
    by_cases ht_r : r < t
    · have htr0 : t - r ∈ Ioi (0 : ℝ) := sub_pos.mpr ht_r
      have ht0 : t ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hr ht_r
      rw [indicator_of_mem ht0, indicator_of_mem htr0, sub_add_cancel, ← mul_assoc,
        ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    · have htr_lt : t < r := lt_of_le_of_ne (not_lt.mp ht_r) ht_ne
      have htr0 : t - r ∉ Ioi (0 : ℝ) := by simpa [mem_Ioi, sub_pos] using ht_r
      rw [indicator_of_notMem htr0, mul_zero]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht0, hvanish t htr_lt, mul_zero]
      · rw [indicator_of_notMem ht0]
  exact ⟨hf_int, hg_int⟩

/-- **Finite propagation speed in the Laplace domain** (`\eqref{eq:fp_2freq}`): if $u$ vanishes on
$(-\infty, r)$ for $r \ge 0$, $t \mapsto u(t + r)$ is measurable on $(0, \infty)$, and
$t \mapsto e^{-\sigma t} u(t + r)$ is integrable on $(0, \infty)$, then for every $s \in \mathbb{C}$
with $\mathrm{Re}(s) \ge \sigma$,
$$\left|e^{s r} \mathscr{L}\{u\}(s)\right| \le \int_0^\infty e^{-\sigma t} |u(t + r)|\,dt.$$ -/
theorem norm_cexp_mul_oneSidedLaplace_le {u : ℝ → ℂ} {r σ : ℝ} (hr : 0 ≤ r)
    (hu_meas : AEStronglyMeasurable (fun t : ℝ ↦ u (t + r)) (volume.restrict (Ioi 0)))
    (hvanish : ∀ t : ℝ, t < r → u t = 0)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖u (t + r)‖) (Ioi 0))
    {s : ℂ} (hs : σ ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u t) (Ioi 0) ∧
      ‖Complex.exp (s * (r : ℂ)) * oneSidedLaplace u s‖ ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * ‖u (t + r)‖ := by
  have h1 := integrable_Ioi_cexp_shift_of_vanish hr hu_meas hvanish hint hs
  refine ⟨h1.2, ?_⟩
  have hshift_int : Complex.exp (s * (r : ℂ)) * oneSidedLaplace u s =
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * u (τ + r) := by
    rw [oneSidedLaplace_def, ← integral_const_mul]
    have hsplit : (∫ t in Ioi (0 : ℝ),
        Complex.exp (s * (r : ℂ)) * (Complex.exp (-s * (t : ℂ)) * u t)) =
        ∫ t in Ioi r, Complex.exp (s * (r : ℂ)) * (Complex.exp (-s * (t : ℂ)) * u t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ r := ae_iff.mpr (by simp)
      filter_upwards [hae_ne] with t (ht_ne : t ≠ r)
      by_cases htr : r < t
      · have ht0 : t ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hr htr
        rw [indicator_of_mem ht0, indicator_of_mem (htr : t ∈ Ioi r)]
      · have htr_lt : t < r := lt_of_le_of_ne (not_lt.mp htr) ht_ne
        have hnot_r : t ∉ Ioi r := htr
        rw [indicator_of_notMem hnot_r]
        by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem ht0, hvanish t htr_lt, mul_zero, mul_zero]
        · rw [indicator_of_notMem ht0]
    rw [hsplit]
    have hmp : MeasurePreserving (fun τ : ℝ ↦ τ + r) volume volume :=
      ⟨measurable_id.add_const r, map_add_right_eq_self volume r⟩
    have hind : (fun τ : ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * u (x + r)) τ) =
        fun τ : ℝ ↦ (Ioi r).indicator
          (fun t : ℝ ↦ Complex.exp (s * (r : ℂ)) * (Complex.exp (-s * (t : ℂ)) * u t))
          (τ + r) := by
      ext τ
      by_cases hτ : 0 < τ
      · have hτr : τ + r ∈ Ioi r := by simpa [mem_Ioi] using hτ
        rw [indicator_of_mem (hτ : τ ∈ Ioi (0 : ℝ)), indicator_of_mem hτr, ← mul_assoc,
          ← Complex.exp_add]
        congr 1; push_cast; ring_nf
      · have hτr : τ + r ∉ Ioi r := by simpa [mem_Ioi] using hτ
        rw [indicator_of_notMem (hτ : τ ∉ Ioi (0 : ℝ)), indicator_of_notMem hτr]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind]
    exact (hmp.integral_comp (MeasurableEquiv.addRight r).measurableEmbedding _).symm
  rw [hshift_int]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on h1.1.norm hint measurableSet_Ioi ?_)
  intro t ht
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht0.le)) (norm_nonneg _)

private lemma integrableOn_exp_neg_mul_pow_Ioi {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * t ^ N) (Ioi 0) := by
  have hg : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (((N + 1 : ℕ) : ℝ) - 1)) (Ioi (σ * 0)) := by
    rw [mul_zero]; exact Real.GammaIntegral_convergent (by positivity)
  have hsc : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(σ * t)) * (σ * t) ^ (((N + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (((N + 1 : ℕ) : ℝ) - 1)) 0 hσ).mpr hg
  refine IntegrableOn.congr_fun (Integrable.const_mul hsc (σ ^ N)⁻¹) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
    show -(σ * t) = -σ * t by ring]
  field_simp [hσ.ne']

/-- **Finite propagation speed in the Laplace domain for polynomially bounded locally integrable
functions** (`\eqref{eq:fp_2freq}`): if $u \in L^1_{\mathrm{loc}}(\mathbb{R})$ satisfies
$\|u(t)\| \le C (1 + t)^N$ for $t \ge r \ge 0$ and $u(t) = 0$ for $t < r$, then for every
$\sigma > 0$ and $\mathrm{Re}(s) \ge \sigma$,
$$\left|e^{s r} \mathscr{L}\{u\}(s)\right| \le \int_0^\infty e^{-\sigma t} |u(t + r)|\,dt.$$ -/
theorem norm_cexp_mul_oneSidedLaplace_le_of_poly_bound {u : ℝ → ℂ} {r C σ : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (hσ : 0 < σ)
    (hu_loc : LocallyIntegrable u volume) (hvanish : ∀ t : ℝ, t < r → u t = 0)
    (hpoly : ∀ t : ℝ, r ≤ t → ‖u t‖ ≤ C * (1 + t) ^ N) {s : ℂ} (hs : σ ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u t) (Ioi 0) ∧
      ‖Complex.exp (s * (r : ℂ)) * oneSidedLaplace u s‖ ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * ‖u (t + r)‖ := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ t + r) volume volume :=
    ⟨measurable_id.add_const r, map_add_right_eq_self volume r⟩
  have hu_meas : AEStronglyMeasurable (fun t : ℝ ↦ u (t + r)) (volume.restrict (Ioi 0)) :=
    (hu_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).mono_measure Measure.restrict_le_self
  have hC0 : 0 ≤ C := by
    have h0 := hpoly r le_rfl
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) (pow_pos (by linarith) N)
  have hint_shift : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖u (t + r)‖) (Ioi 0) := by
    have hdom_int : IntegrableOn (fun t : ℝ ↦
        (C * (1 + r + 1) ^ N) * (Real.exp (-σ * t) * (max t 1) ^ N)) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * t ^ N) (Ioi 0) :=
        integrableOn_exp_neg_mul_pow_Ioi hσ N
      have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Ioi 0) :=
        exp_neg_integrableOn_Ioi 0 hσ
      refine ((h1.add h2).const_mul (C * (1 + r + 1) ^ N)).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-σ * t) * (max t 1) ^ N).aestronglyMeasurable).const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := ht.le
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_or_gt t 1 with ht1 | ht1
        · rw [max_eq_right ht1, one_pow, mul_one]
          exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left ht1.le]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
    refine hdom_int.mono' ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-σ * t)).aestronglyMeasurable.mul hu_meas.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h1tr : 1 + (t + r) ≤ (1 + r + 1) * max t 1 := by
      rcases le_or_gt t 1 with ht1 | ht1
      · rw [max_eq_right ht1, mul_one]; linarith
      · rw [max_eq_left ht1.le]
        have : 1 + r ≤ (1 + r) * t := le_mul_of_one_le_right (by positivity) ht1.le
        linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-σ * t) * ‖u (t + r)‖
        ≤ Real.exp (-σ * t) * (C * (1 + (t + r)) ^ N) :=
          mul_le_mul_of_nonneg_left (hpoly (t + r) (by linarith)) (Real.exp_pos _).le
      _ ≤ Real.exp (-σ * t) * (C * ((1 + r + 1) * max t 1) ^ N) := by gcongr
      _ = C * (1 + r + 1) ^ N * (Real.exp (-σ * t) * (max t 1) ^ N) := by
          rw [mul_pow]; ring
  exact norm_cexp_mul_oneSidedLaplace_le hr hu_meas hvanish hint_shift hs

/-- **Finite propagation speed in the time domain** (`\eqref{eq:fp_2time}`): if $K$ is holomorphic
on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ and obeys $|K(s) e^{s r}| \le C |s|^\mu$ with
$\mu < -1$ ($r \in \mathbb{R}$), then for every $\sigma > 0$ and $t \le r$, the Bromwich integral
$\mathcal{B}_\sigma(K)(t)$ vanishes identically. -/
theorem bromwichHalfPlane_eq_zero_of_exp_mul_rpow_le {K : ℂ → ℂ} {r C μ σ : ℝ}
    (hμ : μ < -1) (hσ : 0 < σ)
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hK_bound : ∀ s : ℂ, 0 < s.re → ‖K s * Complex.exp (s * (r : ℂ))‖ ≤ C * ‖s‖ ^ μ)
    {t : ℝ} (ht : t ≤ r) :
    bromwichHalfPlane σ K t = 0 := by
  let F : ℂ → ℂ := fun s ↦ K s * Complex.exp (s * (r : ℂ))
  have hexp_diff : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (s * (r : ℂ))) := by fun_prop
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | σ < s.re} :=
    (hK_diff.mono fun _ hs ↦ lt_trans hσ hs).mul hexp_diff.differentiableOn
  have hF_cont : ContinuousOn F {s : ℂ | σ ≤ s.re} :=
    (hK_diff.continuousOn.mono fun _ hs ↦ lt_of_lt_of_le hσ hs).mul
      hexp_diff.continuous.continuousOn
  have hF_b : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ C * ‖s‖ ^ μ := fun s hs ↦
    hK_bound s (lt_of_lt_of_le hσ hs)
  have hz := (bromwichHalfPlane_props_of_rpow_decay hσ hμ hF_cont hF_diff hF_b).2.2
    (sub_nonpos.mpr ht)
  have hshift : bromwichHalfPlane σ F (t - r) = bromwichHalfPlane σ K t := by
    rw [bromwichHalfPlane_def, bromwichHalfPlane_def]
    refine verticalLineIntegral_congr fun y ↦ ?_
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    dsimp [F]
    calc Complex.exp (s * ((t - r : ℝ) : ℂ)) * (K s * Complex.exp (s * (r : ℂ)))
        = (Complex.exp (s * ((t - r : ℝ) : ℂ)) * Complex.exp (s * (r : ℂ))) * K s := by ring
      _ = Complex.exp (s * (t : ℂ)) * K s := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  exact hshift ▸ hz

/-- **Delayed causal vanishing of operational convolutions**: if $K$ is holomorphic on
$\{0 < \mathrm{Re}(s)\}$ and satisfies $|e^{s t_m} K(s)| \le C |s|^{\tilde{\mu}}$ on
$\{\mathrm{Re}(s) \ge \sigma\}$ ($t_m \in \mathbb{R}$, $\sigma > 0$), then for smooth causal $g$ of
order $m_g = \lceil \max(\tilde{\mu}, 0) \rceil_+ + 2$, $K(\partial_t) g(t) = 0$ for all
$t \le t_m$. -/
theorem operationalConv_eq_zero_of_exp_mul_rpow_le {K : ℂ → ℂ} {tm σ C μtilde : ℝ} (hσ : 0 < σ)
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hK_bound : ∀ s : ℂ, σ ≤ s.re → ‖Complex.exp (s * (tm : ℂ)) * K s‖ ≤ C * ‖s‖ ^ μtilde)
    {g : ℝ → ℂ} (hg : ContDiff ℝ (⌈max μtilde 0⌉₊ + 2) g)
    (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint : IntegrableOn (fun u : ℝ ↦
      Real.exp (-σ * u) * ‖iteratedDeriv (⌈max μtilde 0⌉₊ + 2) g u‖) (Ioi 0))
    {t : ℝ} (ht : t ≤ tm) :
    operationalConv σ K (oneSidedLaplace g) t = 0 := by
  let N : ℕ := ⌈max μtilde 0⌉₊ + 2
  have h0 : ∀ j < N, iteratedDeriv j g 0 = 0 :=
    fun j hj ↦ iteratedDeriv_zero_of_causal hg hcausal hj.le
  have hint0 := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint).1
  let CG : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * ‖iteratedDeriv N g u‖
  have hCG0 : 0 ≤ CG := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hC0 : 0 ≤ C := nonneg_const_of_rpow_bound_aux hσ hK_bound
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (tm : ℂ)) * K s * oneSidedLaplace g s
  have hexp_diff : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (s * (tm : ℂ))) := by fun_prop
  have hF_cont : ContinuousOn F {s : ℂ | σ ≤ s.re} :=
    (hexp_diff.continuous.continuousOn.mul
      (hK_diff.continuousOn.mono fun _ hs ↦ lt_of_lt_of_le hσ hs)).mul
      (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0)
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | σ < s.re} :=
    (hexp_diff.differentiableOn.mul (hK_diff.mono fun _ hs ↦ hσ.trans hs)).mul
      (differentiableOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0)
  have hF_b : ∀ s : ℂ, σ ≤ s.re → ‖F s‖ ≤ (C * CG * σ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ))) *
      ‖s‖ ^ (-2 : ℝ) := fun s hs ↦ by
    have hs_ge : σ ≤ ‖s‖ := hs.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
    have hs_pos : 0 < ‖s‖ := hσ.trans_le hs_ge
    have h1 := hK_bound s hs
    have h2 : ‖oneSidedLaplace g s‖ ≤ ‖s‖⁻¹ ^ N * CG :=
      norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint hs
    have hμ_le : μtilde - (⌈max μtilde 0⌉₊ : ℝ) ≤ 0 := by
      have : μtilde ≤ (⌈max μtilde 0⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      linarith
    have hpow_le : ‖s‖ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ)) ≤ σ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hσ hs_ge hμ_le
    have hpow_eq : ‖s‖ ^ μtilde * ‖s‖⁻¹ ^ N =
        ‖s‖ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ)) * ‖s‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast ‖s‖⁻¹, ← Real.rpow_neg_one, ← Real.rpow_mul hs_pos.le,
        ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
      congr 1; dsimp [N]; push_cast; ring
    rw [norm_mul]
    calc ‖Complex.exp (s * (tm : ℂ)) * K s‖ * ‖oneSidedLaplace g s‖
        ≤ (C * ‖s‖ ^ μtilde) * (‖s‖⁻¹ ^ N * CG) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (C * CG) * (‖s‖ ^ μtilde * ‖s‖⁻¹ ^ N) := by ring
      _ = (C * CG) * (‖s‖ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ)) * ‖s‖ ^ (-2 : ℝ)) := by rw [hpow_eq]
      _ ≤ (C * CG) * (σ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ)) * ‖s‖ ^ (-2 : ℝ)) := by gcongr
      _ = (C * CG * σ ^ (μtilde - (⌈max μtilde 0⌉₊ : ℝ))) * ‖s‖ ^ (-2 : ℝ) := by ring
  have hz := (bromwichHalfPlane_props_of_rpow_decay hσ (by norm_num : (-2 : ℝ) < -1)
    hF_cont hF_diff hF_b).2.2 (sub_nonpos.mpr ht)
  have hshift : bromwichHalfPlane σ F (t - tm) = operationalConv σ K (oneSidedLaplace g) t := by
    rw [operationalConv_def, bromwichHalfPlane_def, bromwichHalfPlane_def]
    refine verticalLineIntegral_congr fun y ↦ ?_
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    dsimp [F]
    calc Complex.exp (s * ((t - tm : ℝ) : ℂ)) *
            (Complex.exp (s * (tm : ℂ)) * K s * oneSidedLaplace g s)
        = (Complex.exp (s * ((t - tm : ℝ) : ℂ)) * Complex.exp (s * (tm : ℂ))) *
            (K s * oneSidedLaplace g s) := by ring
      _ = Complex.exp (s * (t : ℂ)) * (K s * oneSidedLaplace g s) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  exact hshift ▸ hz

/-! ### Modified Convolution Quadrature (Section 3) -/

/-- Modified CQ generating function (`\eqref{eq:mod_cq_weights}`):
$$\zeta^m e^{t_m \delta(\zeta) / \Delta t} K(\delta(\zeta) / \Delta t)
  = \zeta^m e^{m \delta(\zeta)} K(\delta(\zeta) / \Delta t).$$ -/
def modCQGenFun (δ K : ℂ → ℂ) (dt : ℝ) (m : ℕ) (ζ : ℂ) : ℂ :=
  ζ ^ m * Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)

/-- Definitional unfolding of `modCQGenFun`. -/
theorem modCQGenFun_def (δ K : ℂ → ℂ) (dt : ℝ) (m : ℕ) (ζ : ℂ) :
    modCQGenFun δ K dt m ζ = ζ ^ m * Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt) := rfl

/-- With $t_m = m \Delta t$ ($\Delta t \neq 0$), `modCQGenFun` equals
$\zeta^m e^{t_m \delta(\zeta) / \Delta t} K(\delta(\zeta) / \Delta t)$. -/
theorem modCQGenFun_eq_tm (δ K : ℂ → ℂ) {dt : ℝ} (hdt : dt ≠ 0) (m : ℕ) (ζ : ℂ) :
    modCQGenFun δ K dt m ζ =
      ζ ^ m * Complex.exp ((((m : ℝ) * dt : ℝ) : ℂ) * (δ ζ / dt)) * K (δ ζ / dt) := by
  rw [modCQGenFun_def]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hdt]

/-- Modified convolution quadrature weights $\omega_{j; m}$: the $j$-th Taylor coefficient of
`modCQGenFun δ K dt m` at $\zeta = 0$. -/
def modCQWeight (δ K : ℂ → ℂ) (dt : ℝ) (m j : ℕ) : ℂ :=
  iteratedDeriv j (modCQGenFun δ K dt m) 0 / j.factorial

/-- Definitional unfolding of `modCQWeight`. -/
theorem modCQWeight_def (δ K : ℂ → ℂ) (dt : ℝ) (m j : ℕ) :
    modCQWeight δ K dt m j = iteratedDeriv j (modCQGenFun δ K dt m) 0 / j.factorial := rfl

private lemma iteratedDeriv_pow_zero_of_lt {m k : ℕ} (hkm : k < m) :
    iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 = 0 := by
  induction k generalizing m with
  | zero => simp [Nat.ne_of_gt hkm]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun ζ : ℂ ↦ ζ ^ m) = fun x : ℂ ↦ (m : ℂ) * x ^ (m - 1) := by
      ext x; exact (hasDerivAt_pow m x).deriv
    rw [hd, iteratedDeriv_const_mul_field]
    rcases m with _ | m
    · simp at hkm
    · simp only [Nat.add_sub_cancel]
      rw [ih (Nat.lt_of_succ_lt_succ hkm), mul_zero]

/-- **Vanishing of initial modified CQ weights**: $\omega_{j; m} = 0$ for all $j < m$. -/
theorem modCQWeight_eq_zero_of_lt (δ K : ℂ → ℂ) (dt : ℝ) {m j : ℕ} (hjm : j < m)
    (hF : ContDiffAt ℂ j (fun ζ ↦ Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)) 0) :
    modCQWeight δ K dt m j = 0 := by
  rw [modCQWeight_def]
  have hfun : modCQGenFun δ K dt m =
      fun ζ : ℂ ↦ (ζ ^ m) * (Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)) := by
    ext ζ; simp [modCQGenFun_def, mul_assoc]
  rw [hfun, iteratedDeriv_fun_mul (differentiable_pow m).contDiff.contDiffAt hF]
  have hsum : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℂ) *
      iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 *
      iteratedDeriv (j - k) (fun ζ ↦ Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)) 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_pow_zero_of_lt (lt_of_le_of_lt hkj hjm), mul_zero, zero_mul]
  rw [hsum, zero_div]

/-- For $m > 0$, the zeroth modified CQ weight $\omega_{0; m}$ always vanishes. -/
theorem modCQWeight_zero (δ K : ℂ → ℂ) (dt : ℝ) {m : ℕ} (hm : 0 < m) :
    modCQWeight δ K dt m 0 = 0 := by
  simp [modCQWeight_def, modCQGenFun_def, zero_pow hm.ne']

/-- Holomorphy of `modCQGenFun δ K dt m` on the open unit disk when `δ` is A-stable on
`Metric.ball 0 1` and $\Delta t > 0$. -/
theorem differentiableOn_modCQGenFun {δ K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (m : ℕ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (modCQGenFun δ K dt m) (Metric.ball 0 1) := by
  refine ((differentiable_pow m).differentiableOn.mul
    ((hδ_diff.const_mul (m : ℂ)).cexp)).mul
      (differentiableOn_comp_cqSymbol hdt hδ_diff hδ_re hK)

/-- **Cauchy circle integral formula for `modCQWeight`**: for $0 < r < 1$,
$$\omega_{j; m} = \frac{1}{2\pi i} \oint_{|\zeta| = r}
  \frac{\zeta^m e^{m \delta(\zeta)} K(\delta(\zeta) / \Delta t)}{\zeta^{j + 1}}\,d\zeta.$$ -/
theorem modCQWeight_eq_circleIntegral {δ K : ℂ → ℂ} {dt r : ℝ} (hdt : 0 < dt) (m : ℕ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    modCQWeight δ K dt m j =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, r), modCQGenFun δ K dt m ζ / ζ ^ (j + 1) := by
  have hF := differentiableOn_modCQGenFun hdt m hδ_diff hδ_re hK
  have hcl := hF.mono (Metric.closedBall_subset_ball hr1)
  have hcauchy := hcl.circleIntegral_one_div_sub_center_pow_smul hr0 j
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hcongr : (∮ ζ in C(0, r), modCQGenFun δ K dt m ζ / ζ ^ (j + 1)) =
      ∮ ζ in C(0, r), 1 / ζ ^ (j + 1) * modCQGenFun δ K dt m ζ :=
    circleIntegral.integral_congr hr0.le fun _ _ ↦ by ring
  rw [modCQWeight_def, hcongr, hcauchy]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hpi, Nat.factorial_ne_zero j]

/-- **Generating power series expansion for `modCQWeight`** (`\eqref{eq:mod_cq_weights}`):
for every $\|\zeta\| < 1$,
$$\sum_{j = 0}^\infty \omega_{j; m}\,\zeta^j =
  \zeta^m e^{m \delta(\zeta)} K(\delta(\zeta) / \Delta t).$$ -/
theorem hasSum_modCQWeight {δ K : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (m : ℕ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re}) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun j : ℕ ↦ modCQWeight δ K dt m j * ζ ^ j) (modCQGenFun δ K dt m ζ) := by
  refine (Complex.hasSum_taylorSeries_on_ball
    (differentiableOn_modCQGenFun hdt m hδ_diff hδ_re hK)
    (by simpa [Metric.mem_ball] using hζ)).congr_fun fun j ↦ ?_
  simp only [modCQWeight_def, sub_zero, smul_eq_mul, div_eq_mul_inv]; ring

/-- Discrete modified convolution quadrature operator (`\eqref{eq:mod_cq}`):
$$K(\partial_t^{\Delta t}; t_m) g(t_n) = \sum_{j = 0}^n \omega_{n - j; m}\, g(t_j).$$ -/
def modCQDiscrete (δ K : ℂ → ℂ) (dt : ℝ) (m : ℕ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), modCQWeight δ K dt m (n - j) * g (j * dt)

/-- Definitional unfolding of `modCQDiscrete`. -/
theorem modCQDiscrete_def (δ K : ℂ → ℂ) (dt : ℝ) (m : ℕ) (g : ℝ → ℂ) (n : ℕ) :
    modCQDiscrete δ K dt m g n =
      ∑ j ∈ Finset.range (n + 1), modCQWeight δ K dt m (n - j) * g (j * dt) := rfl

/-- **Discrete causal vanishing**: for $n < m$, `modCQDiscrete` vanishes identically. -/
theorem modCQDiscrete_eq_zero_of_lt (δ K : ℂ → ℂ) (dt : ℝ) {m n : ℕ} (hnm : n < m)
    (hF : ContDiffAt ℂ n (fun ζ ↦ Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)) 0)
    (g : ℝ → ℂ) :
    modCQDiscrete δ K dt m g n = 0 := by
  rw [modCQDiscrete_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub_le : ((n - j : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast (Nat.sub_le n j)
  rw [modCQWeight_eq_zero_of_lt δ K dt (by omega) (hF.of_le hsub_le), zero_mul]

/-- **Repaired Bromwich contour representation of modified CQ** (Section 3, lines 241–246 of
`arXiv:2203.00996v1`): replacing the printed factor $e^{s^{\Delta t} t}$ with
$e^{s^{\Delta t} t_m}$,
$$K(\partial_t^{\Delta t}; t_m) g(t) =
  \begin{cases}
    \frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty}
      e^{s(t - t_m)} e^{s^{\Delta t} t_m} K(s^{\Delta t}) G(s)\,ds, & t > t_m, \\
    0, & t \le t_m.
  \end{cases}$$ -/
def modCQContourRepaired (δ : ℂ → ℂ) (dt σ : ℝ) (m : ℕ) (K G : ℂ → ℂ) (t : ℝ) : ℂ :=
  if (m : ℝ) * dt < t then
    verticalLineIntegral σ (fun s ↦
      Complex.exp (s * ((t - (m : ℝ) * dt : ℝ) : ℂ)) *
        (Complex.exp (cqDiscreteSymbol δ dt s * (((m : ℝ) * dt : ℝ) : ℂ)) *
          K (cqDiscreteSymbol δ dt s) * G s))
  else 0

/-- Definitional unfolding of `modCQContourRepaired`. -/
theorem modCQContourRepaired_def (δ : ℂ → ℂ) (dt σ : ℝ) (m : ℕ) (K G : ℂ → ℂ) (t : ℝ) :
    modCQContourRepaired δ dt σ m K G t =
      if (m : ℝ) * dt < t then
        verticalLineIntegral σ (fun s ↦
          Complex.exp (s * ((t - (m : ℝ) * dt : ℝ) : ℂ)) *
            (Complex.exp (cqDiscreteSymbol δ dt s * (((m : ℝ) * dt : ℝ) : ℂ)) *
              K (cqDiscreteSymbol δ dt s) * G s))
      else 0 := rfl

/-- **Repaired contour-to-discrete identity for modified CQ** (`\eqref{eq:mod_cq}`): for smooth
causal $g \in C^2(\mathbb{R})$ ($g(t) = 0$ for $t \le 0$), `modCQContourRepaired` at
$t_n = n \Delta t$ equals `modCQDiscrete` for every $n \in \mathbb{N}$. -/
theorem modCQContourRepaired_eq_modCQDiscrete {δ K : ℂ → ℂ} {dt σ : ℝ} {g : ℝ → ℂ}
    (hdt : 0 < dt) (hσ : 0 < σ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hK : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hg : ContDiff ℝ 2 g) (hcausal : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * ‖iteratedDeriv 2 g t‖) (Ioi 0))
    (m n : ℕ) :
    modCQContourRepaired δ dt σ m K (oneSidedLaplace g) (n * dt) =
      modCQDiscrete δ K dt m g n := by
  have hF_diff := differentiableOn_modCQGenFun hdt m hδ_diff hδ_re hK
  by_cases hmn : m < n
  · have hlt : (m : ℝ) * dt < (n : ℝ) * dt :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hmn) hdt
    rw [modCQContourRepaired_def]
    split_ifs
    let ρ : ℝ := Real.exp (-σ * dt)
    have hρ0 : 0 < ρ := Real.exp_pos _
    have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    let r : ℝ := (ρ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hρr : ρ < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    obtain ⟨ζm, -, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
      ⟨(r : ℂ), by simp [abs_of_pos hr0]⟩
      ((hF_diff.continuousOn.mono (Metric.sphere_subset_ball hr1)).norm)
    let M : ℝ := ‖modCQGenFun δ K dt m ζm‖
    have hω_bound : ∀ j : ℕ, ‖modCQWeight δ K dt m j‖ ≤ M / r ^ j := fun j ↦ by
      rw [modCQWeight_eq_circleIntegral hdt m hδ_diff hδ_re hK hr0 hr1 j, norm_mul, norm_inv]
      have hpi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
        simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hb : ‖∮ ζ in C(0, r), modCQGenFun δ K dt m ζ / ζ ^ (j + 1)‖ ≤
          2 * Real.pi * r * (M / r ^ (j + 1)) :=
        circleIntegral.norm_integral_le_of_norm_le_const hr0.le fun ζ hζ ↦ by
          rw [norm_div, norm_pow, show ‖ζ‖ = r by simpa using hζ]
          exact div_le_div_of_nonneg_right (hmax hζ) (by positivity)
      calc ‖(2 : ℂ) * Real.pi * Complex.I‖⁻¹ *
              ‖∮ ζ in C(0, r), modCQGenFun δ K dt m ζ / ζ ^ (j + 1)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ (j + 1))) := by
            rw [hpi]; exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M / r ^ j := by rw [pow_succ']; field_simp [Real.pi_ne_zero, hr0.ne']
    have h0 : ∀ j < 2, iteratedDeriv j g 0 = 0 :=
      fun j hj ↦ iteratedDeriv_zero_of_causal hg hcausal hj.le
    have hint0 := (integrableOn_and_oneSidedLaplace_eq_of_iteratedDeriv_zero hσ hg h0 hint2).1
    let C₂ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-σ * u) * ‖iteratedDeriv 2 g u‖
    have hG_vert_int :
        Integrable (fun y : ℝ ↦ ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖) volume := by
      have hcont_G :
          Continuous (fun y : ℝ ↦ oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
        (continuousOn_oneSidedLaplace hg.continuous.aestronglyMeasurable hint0).comp_continuous
          (by fun_prop) fun _ ↦ by simp
      refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (C₂ / σ ^ 2)).mono'
        hcont_G.norm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hsq : ‖s‖ ^ 2 = σ ^ 2 * (1 + (σ⁻¹ * y) ^ 2) := by
        have h1 : ‖s‖ ^ 2 = σ ^ 2 + y ^ 2 := by
          simpa [s, sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq s).symm
        rw [h1]; field_simp [hσ.ne']
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖oneSidedLaplace g s‖
          ≤ ‖s‖⁻¹ ^ 2 * C₂ :=
            norm_oneSidedLaplace_le_of_iteratedDeriv_zero hσ hg h0 hint2 (by simp [s])
        _ = (C₂ / σ ^ 2) * (1 + (σ⁻¹ * y) ^ 2)⁻¹ := by
            rw [inv_pow, ← div_eq_inv_mul, hsq]; field_simp [hσ.ne']
    let tn : ℝ := (n : ℝ) * dt
    let term : ℕ → ℂ → ℂ := fun j s ↦
      Complex.exp (s * (tn : ℂ)) *
        (modCQWeight δ K dt m j * Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) *
          oneSidedLaplace g s)
    have hterm_norm : ∀ (j : ℕ) (y : ℝ),
        ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (Real.exp (σ * tn) * M * (ρ / r) ^ j) *
            ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := fun j y ↦ by
      set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hexp1 : ‖Complex.exp (s * (tn : ℂ))‖ = Real.exp (σ * tn) := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [s]
      have hexp2 : ‖Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ))‖ = ρ ^ j := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
          show s.re = σ by simp [s],
          show -σ * ((j : ℝ) * dt) = (j : ℕ) * (-σ * dt) by ring, Real.exp_nat_mul]
      simp only [term, norm_mul, hexp1, hexp2]
      calc Real.exp (σ * tn) * (‖modCQWeight δ K dt m j‖ * ρ ^ j * ‖oneSidedLaplace g s‖)
          ≤ Real.exp (σ * tn) * ((M / r ^ j) * ρ ^ j * ‖oneSidedLaplace g s‖) := by
            gcongr; exact hω_bound j
        _ = (Real.exp (σ * tn) * M * (ρ / r) ^ j) * ‖oneSidedLaplace g s‖ := by
            rw [div_eq_mul_inv M (r ^ j), div_eq_mul_inv ρ r, mul_pow, inv_pow]; ring
    have hterm_int : ∀ j : ℕ, Complex.VerticalIntegrable (term j) σ := fun j ↦ by
      have hcont_G : Continuous fun y : ℝ ↦ oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I) :=
        (continuousOn_oneSidedLaplace (σ := σ) hg.continuous.aestronglyMeasurable
          hint0).comp_continuous (by fun_prop) fun _ ↦ by simp
      have hcont_t : Continuous (fun y : ℝ ↦ term j ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
        ((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (tn : ℂ)) *
            (modCQWeight δ K dt m j * Complex.exp
              (-((σ : ℂ) + (y : ℂ) * Complex.I) * (((j : ℝ) * dt : ℝ) : ℂ)))).mul
          hcont_G).congr (fun y ↦ by dsimp [term]; ring)
      exact (hG_vert_int.const_mul _).mono' hcont_t.aestronglyMeasurable
        (Eventually.of_forall (hterm_norm j))
    have hterm_sum : Summable (fun j : ℕ ↦ ∫ y : ℝ, ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖) := by
      let IG : ℝ := ∫ y : ℝ, ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hρr)).mul_left
          (Real.exp (σ * tn) * M * IG))
      calc ∫ y : ℝ, ‖term j ((σ : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ y : ℝ, (Real.exp (σ * tn) * M * (ρ / r) ^ j) *
              ‖oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
            integral_mono (hterm_int j).norm (hG_vert_int.const_mul _) (hterm_norm j)
        _ = (Real.exp (σ * tn) * M * IG) * (ρ / r) ^ j := by rw [integral_const_mul]; ring
    have hline_eq : ∀ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) *
            (((n : ℝ) * dt - (m : ℝ) * dt : ℝ) : ℂ)) *
          (Complex.exp (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I) *
              (((m : ℝ) * dt : ℝ) : ℂ)) *
            K (cqDiscreteSymbol δ dt ((σ : ℂ) + (y : ℂ) * Complex.I)) *
            oneSidedLaplace g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∑' j : ℕ, term j ((σ : ℂ) + (y : ℂ) * Complex.I) := fun y ↦ by
      set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      set ζ : ℂ := Complex.exp (-s * dt)
      have hζ : ‖ζ‖ < 1 := by simpa [ζ, s, Complex.norm_exp, Complex.re_mul_ofReal, ρ] using hρ1
      have hpow_ζ : ∀ j : ℕ, ζ ^ j = Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) := fun j ↦ by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hsum_F : HasSum (fun j ↦ term j s)
          (Complex.exp (s * (tn : ℂ)) * (modCQGenFun δ K dt m ζ * oneSidedLaplace g s)) :=
        (((hasSum_modCQWeight hdt m hδ_diff hδ_re hK hζ).mul_right
          (oneSidedLaplace g s)).mul_left (Complex.exp (s * (tn : ℂ)))).congr_fun
          fun j ↦ by dsimp [term]; rw [hpow_ζ j]
      rw [hsum_F.tsum_eq, modCQGenFun_def, cqDiscreteSymbol_def, hpow_ζ m,
        show (δ ζ / (dt : ℂ)) * (((m : ℝ) * dt : ℝ) : ℂ) = (m : ℂ) * δ ζ by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdt.ne']]
      have hexp_split : Complex.exp (s * (tn : ℂ)) * Complex.exp (-s * (((m : ℝ) * dt : ℝ) : ℂ)) =
          Complex.exp (s * (((n : ℝ) * dt - (m : ℝ) * dt : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [tn]; push_cast; ring
      calc Complex.exp (s * (((n : ℝ) * dt - (m : ℝ) * dt : ℝ) : ℂ)) *
            (Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt) * oneSidedLaplace g s)
          = (Complex.exp (s * (tn : ℂ)) * Complex.exp (-s * (((m : ℝ) * dt : ℝ) : ℂ))) *
              (Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt) * oneSidedLaplace g s) := by
            rw [hexp_split]
        _ = Complex.exp (s * (tn : ℂ)) *
              (Complex.exp (-s * (((m : ℝ) * dt : ℝ) : ℂ)) * Complex.exp ((m : ℂ) * δ ζ) *
                K (δ ζ / dt) * oneSidedLaplace g s) := by ring
    change verticalLineIntegral σ (fun s ↦
      Complex.exp (s * (((n : ℝ) * dt - (m : ℝ) * dt : ℝ) : ℂ)) *
        (Complex.exp (cqDiscreteSymbol δ dt s * (((m : ℝ) * dt : ℝ) : ℂ)) *
          K (cqDiscreteSymbol δ dt s) * oneSidedLaplace g s)) = _
    rw [verticalLineIntegral_congr (f := fun s ↦
      Complex.exp (s * (((n : ℝ) * dt - (m : ℝ) * dt : ℝ) : ℂ)) *
        (Complex.exp (cqDiscreteSymbol δ dt s * (((m : ℝ) * dt : ℝ) : ℂ)) *
          K (cqDiscreteSymbol δ dt s) * oneSidedLaplace g s))
      (g := fun s ↦ ∑' j : ℕ, term j s) hline_eq,
      verticalLineIntegral_tsum hterm_int hterm_sum]
    have heval_j : ∀ j : ℕ, verticalLineIntegral σ (term j) =
        modCQWeight δ K dt m j * g (((n : ℝ) - (j : ℝ)) * dt) := fun j ↦ by
      have hrew : term j = fun s : ℂ ↦ modCQWeight δ K dt m j *
          (Complex.exp (s * (tn : ℂ)) *
            (Complex.exp (-s * (((j : ℝ) * dt : ℝ) : ℂ)) * oneSidedLaplace g s)) := by
        ext s; dsimp [term]; ring
      rw [hrew, verticalLineIntegral_const_mul, ← bromwichHalfPlane_def,
        bromwichHalfPlane_cexp_neg_mul,
        bromwichHalfPlane_oneSidedLaplace_eq hσ hg hcausal hint2]
      dsimp [tn]; rw [sub_mul]
    simp_rw [heval_j]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j by omega]
      congr 2; rw [Nat.cast_sub hle, sub_sub_cancel]
    · intro j hj
      have hgt : n + 1 ≤ j := by simpa [Finset.mem_range] using hj
      have hle : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : n ≤ j)
      rw [hcausal _ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hdt.le), mul_zero]
  · have hle : n ≤ m := not_lt.mp hmn
    have hnot : ¬ ((m : ℝ) * dt < (n : ℝ) * dt) :=
      not_lt.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hdt.le)
    rw [modCQContourRepaired_def]
    split_ifs
    rw [modCQDiscrete_def]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · rw [Nat.cast_zero, zero_mul, hcausal 0 le_rfl, mul_zero]
    · have hF_analytic : AnalyticAt ℂ (fun ζ ↦ Complex.exp ((m : ℂ) * δ ζ) * K (δ ζ / dt)) 0 :=
        (((hδ_diff.const_mul (m : ℂ)).cexp).mul
          (differentiableOn_comp_cqSymbol hdt hδ_diff hδ_re hK)).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      rw [modCQWeight_eq_zero_of_lt δ K dt (by omega) hF_analytic.contDiffAt, zero_mul]

/-- **Literal printed Bromwich contour formula** from lines 241–246 of `arXiv:2203.00996v1` with
the factor $e^{s^{\Delta t} t}$ in place of $e^{s^{\Delta t} t_m}$. -/
def modCQContourLiteral (δ : ℂ → ℂ) (dt σ : ℝ) (m : ℕ) (K G : ℂ → ℂ) (t : ℝ) : ℂ :=
  if (m : ℝ) * dt < t then
    verticalLineIntegral σ (fun s ↦
      Complex.exp (s * ((t - (m : ℝ) * dt : ℝ) : ℂ)) *
        (Complex.exp (cqDiscreteSymbol δ dt s * (t : ℂ)) *
          K (cqDiscreteSymbol δ dt s) * G s))
  else 0

/-- Definitional unfolding of `modCQContourLiteral`. -/
theorem modCQContourLiteral_def (δ : ℂ → ℂ) (dt σ : ℝ) (m : ℕ) (K G : ℂ → ℂ) (t : ℝ) :
    modCQContourLiteral δ dt σ m K G t =
      if (m : ℝ) * dt < t then
        verticalLineIntegral σ (fun s ↦
          Complex.exp (s * ((t - (m : ℝ) * dt : ℝ) : ℂ)) *
            (Complex.exp (cqDiscreteSymbol δ dt s * (t : ℂ)) *
              K (cqDiscreteSymbol δ dt s) * G s))
      else 0 := rfl

private noncomputable def cubicCausalTest (t : ℝ) : ℂ :=
  if 0 < t then ((t ^ 3 : ℝ) : ℂ) else 0

private noncomputable def cubicCausalTestDeriv1 (t : ℝ) : ℂ :=
  if 0 < t then ((3 * t ^ 2 : ℝ) : ℂ) else 0

private noncomputable def cubicCausalTestDeriv2 (t : ℝ) : ℂ :=
  if 0 < t then ((6 * t : ℝ) : ℂ) else 0

private lemma hasDerivAt_cubicCausalTest (t : ℝ) :
    HasDerivAt cubicCausalTest (cubicCausalTestDeriv1 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [cubicCausalTestDeriv1, not_lt.mpr ht.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio ht] with x hx
    simp [cubicCausalTest, not_lt.mpr hx.le]
  · simp only [cubicCausalTestDeriv1, lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [cubicCausalTest, lt_irrefl, ↓reduceIte, sub_zero, zero_add]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun h : ℝ ↦ h ^ 2) (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_
    · by_cases hpos : 0 < h
      · simp only [hpos, ↓reduceIte, Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_inv, abs_of_pos hpos, abs_pow]
        exact (by field_simp [hpos.ne'] : h⁻¹ * h ^ 3 = h ^ 2).le
      · simp only [hpos, ↓reduceIte, smul_zero, norm_zero]; positivity
    · have htend : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0
      exact htend.mono_left nhdsWithin_le_nhds
  · simp only [cubicCausalTestDeriv1, ht, ↓reduceIte]
    refine (((hasDerivAt_pow 3 t).ofReal_comp).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht] with x hx
    have hx0 : 0 < x := hx
    simp [cubicCausalTest, hx0]

private lemma hasDerivAt_cubicCausalTestDeriv1 (t : ℝ) :
    HasDerivAt cubicCausalTestDeriv1 (cubicCausalTestDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [cubicCausalTestDeriv2, not_lt.mpr ht.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio ht] with x hx
    simp [cubicCausalTestDeriv1, not_lt.mpr hx.le]
  · simp only [cubicCausalTestDeriv2, lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [cubicCausalTestDeriv1, lt_irrefl, ↓reduceIte, sub_zero, zero_add]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun h : ℝ ↦ 3 * |h|) (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_
    · by_cases hpos : 0 < h
      · simp only [hpos, ↓reduceIte, Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_inv, abs_of_pos hpos, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact (by field_simp [hpos.ne'] : h⁻¹ * (3 * h ^ 2) = 3 * h).le
      · simp only [hpos, ↓reduceIte, smul_zero, norm_zero]; positivity
    · have htend : Tendsto (fun x : ℝ ↦ 3 * |x|) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun x : ℝ ↦ 3 * |x|).tendsto 0
      exact htend.mono_left nhdsWithin_le_nhds
  · simp only [cubicCausalTestDeriv2, ht, ↓reduceIte]
    refine ((((hasDerivAt_pow 2 t).const_mul 3).ofReal_comp).congr_deriv
      (by simp; ring)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht] with x hx
    have hx0 : 0 < x := hx
    simp [cubicCausalTestDeriv1, hx0]

private lemma contDiff_cubicCausalTest : ContDiff ℝ 2 cubicCausalTest := by
  have hcont2 : Continuous cubicCausalTestDeriv2 := by
    have heq : cubicCausalTestDeriv2 = fun t : ℝ ↦ ((6 * max t 0 : ℝ) : ℂ) := by
      ext t; by_cases ht : 0 < t
      · simp [cubicCausalTestDeriv2, ht, max_eq_left ht.le]
      · simp [cubicCausalTestDeriv2, ht, max_eq_right (not_lt.mp ht)]
    rw [heq]; fun_prop
  have hcd1 : ContDiff ℝ 1 cubicCausalTestDeriv1 :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_cubicCausalTestDeriv1 t).differentiableAt,
      hcont2.congr fun t ↦ (hasDerivAt_cubicCausalTestDeriv1 t).deriv.symm⟩
  have hd : deriv cubicCausalTest = cubicCausalTestDeriv1 :=
    funext fun t ↦ (hasDerivAt_cubicCausalTest t).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t ↦ (hasDerivAt_cubicCausalTest t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [hd]; exact hcd1

private lemma integrableOn_exp_neg_cubicCausalTest :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * ‖iteratedDeriv 2 cubicCausalTest t‖) (Ioi 0) := by
  have hderiv2 : ∀ t : ℝ, iteratedDeriv 2 cubicCausalTest t = cubicCausalTestDeriv2 t := fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      show deriv cubicCausalTest = cubicCausalTestDeriv1 from
        funext fun x ↦ (hasDerivAt_cubicCausalTest x).deriv]
    exact (hasDerivAt_cubicCausalTestDeriv1 t).deriv
  refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_pow_Ioi zero_lt_one 1).const_mul 6)
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [hderiv2 t]; simp only [cubicCausalTestDeriv2, ht0, ↓reduceIte, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 6 * t), pow_one]; ring

private lemma modCQWeight_one_eq {δ K : ℂ → ℂ} {dt : ℝ}
    (hF : DifferentiableAt ℂ (fun ζ ↦ Complex.exp ((1 : ℂ) * δ ζ) * K (δ ζ / dt)) 0) :
    modCQWeight δ K dt 1 1 = Complex.exp (δ 0) * K (δ 0 / dt) := by
  rw [modCQWeight_def, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
  let F : ℂ → ℂ := fun ζ ↦ Complex.exp ((1 : ℂ) * δ ζ) * K (δ ζ / dt)
  have hfun : modCQGenFun δ K dt 1 = id * F := by
    ext ζ; simp [modCQGenFun_def, F, mul_assoc]
  rw [hfun, ((hasDerivAt_id 0).mul hF.hasDerivAt).deriv]; simp

private lemma modCQDiscrete_two_one_eq {δ K : ℂ → ℂ}
    (hF : DifferentiableAt ℂ (fun ζ ↦ Complex.exp ((1 : ℂ) * δ ζ) * K (δ ζ / 1)) 0) :
    modCQDiscrete δ K 1 1 cubicCausalTest 2 = Complex.exp (δ 0) * K (δ 0) := by
  rw [modCQDiscrete_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hw0 : modCQWeight δ K 1 1 0 = 0 := modCQWeight_zero δ K 1 zero_lt_one
  have hw1 : modCQWeight δ K 1 1 1 = Complex.exp (δ 0) * K (δ 0) := by
    simpa using modCQWeight_one_eq hF
  have hg0 : cubicCausalTest (((0 : ℕ) : ℝ) * 1) = 0 := by simp [cubicCausalTest]
  have hg1 : cubicCausalTest (((1 : ℕ) : ℝ) * 1) = 1 := by simp [cubicCausalTest]
  rw [show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
    show (2 - 2 : ℕ) = 0 from rfl, hw0, hw1, hg0, hg1]; ring

private lemma modCQContourLiteral_ne_of_rescale {K K₂ : ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hK₂_diff : DifferentiableOn ℂ K₂ {s : ℂ | 0 < s.re})
    (hscale : ∀ y : ℝ, let s := (1 : ℂ) + (y : ℂ) * Complex.I
      Complex.exp (cqDiscreteSymbol bdf2Symbol 1 s * 2) * K (cqDiscreteSymbol bdf2Symbol 1 s) =
        Complex.exp (cqDiscreteSymbol (fun ζ ↦ 2 * bdf2Symbol ζ) 1 s * 1) *
          K₂ (cqDiscreteSymbol (fun ζ ↦ 2 * bdf2Symbol ζ) 1 s))
    (hF1 : DifferentiableAt ℂ (fun ζ ↦ Complex.exp ((1 : ℂ) * bdf2Symbol ζ) * K (bdf2Symbol ζ / 1))
      0)
    (hF2 : DifferentiableAt ℂ
      (fun ζ ↦ Complex.exp ((1 : ℂ) * (2 * bdf2Symbol ζ)) * K₂ (2 * bdf2Symbol ζ / 1)) 0)
    (hne : Complex.exp (2 * bdf2Symbol 0) * K₂ (2 * bdf2Symbol 0) ≠
      Complex.exp (bdf2Symbol 0) * K (bdf2Symbol 0)) :
    modCQContourRepaired bdf2Symbol 1 1 1 K (oneSidedLaplace cubicCausalTest) 2 =
      modCQDiscrete bdf2Symbol K 1 1 cubicCausalTest 2 ∧
      modCQContourLiteral bdf2Symbol 1 1 1 K (oneSidedLaplace cubicCausalTest) 2 ≠
        modCQDiscrete bdf2Symbol K 1 1 cubicCausalTest 2 := by
  have hcausal : ∀ t : ℝ, t ≤ 0 → cubicCausalTest t = 0 := fun t ht ↦ by
    simp [cubicCausalTest, not_lt.mpr ht]
  have hrep := modCQContourRepaired_eq_modCQDiscrete (δ := bdf2Symbol) (K := K)
    zero_lt_one zero_lt_one differentiable_bdf2Symbol.differentiableOn
    (fun _ ↦ re_bdf2Symbol_pos_of_norm_lt_one) hK_diff
    contDiff_cubicCausalTest hcausal integrableOn_exp_neg_cubicCausalTest 1 2
  rw [Nat.cast_two, mul_one] at hrep
  refine ⟨hrep, ?_⟩
  let δ₂ : ℂ → ℂ := fun ζ ↦ 2 * bdf2Symbol ζ
  have hlit_eq :
      modCQContourLiteral bdf2Symbol 1 1 1 K (oneSidedLaplace cubicCausalTest) 2 =
        modCQContourRepaired δ₂ 1 1 1 K₂ (oneSidedLaplace cubicCausalTest) 2 := by
    have h12 : (1 : ℕ) * (1 : ℝ) < 2 := by norm_num
    rw [modCQContourLiteral_def, modCQContourRepaired_def]
    split_ifs
    refine verticalLineIntegral_congr fun y ↦ ?_
    have hs := hscale y
    dsimp only at hs
    simp only [Nat.cast_one, Complex.ofReal_ofNat, Complex.ofReal_one, one_mul] at hs ⊢
    linear_combination oneSidedLaplace cubicCausalTest (1 + ↑y * Complex.I) *
      Complex.exp ((1 + ↑y * Complex.I) * ↑(2 - 1 : ℝ)) * hs
  have hlit_disc := modCQContourRepaired_eq_modCQDiscrete (δ := δ₂) (K := K₂)
    zero_lt_one zero_lt_one (differentiable_bdf2Symbol.const_mul 2).differentiableOn
    (fun ζ hζ ↦ by simpa [δ₂] using mul_pos two_pos (re_bdf2Symbol_pos_of_norm_lt_one hζ))
    hK₂_diff contDiff_cubicCausalTest hcausal integrableOn_exp_neg_cubicCausalTest 1 2
  rw [Nat.cast_two, mul_one] at hlit_disc
  rw [hlit_eq, hlit_disc, modCQDiscrete_two_one_eq hF1, modCQDiscrete_two_one_eq hF2]
  exact hne

/-- **Counterexample to the literal printed Bromwich factor $e^{s^{\Delta t} t}$** (constant kernel
$K \equiv 1$, BDF2 symbol, $\Delta t = 1$, $m = 1$, $t = t_2 = 2 > t_1 = 1$, and smooth causal
data $g(t) = t_+^3$): the repaired contour `modCQContourRepaired` matches `modCQDiscrete` with
value $e^{3/2}$, whereas the literal printed contour `modCQContourLiteral` evaluates to
$e^3 \ne e^{3/2}$. -/
theorem modCQContourLiteral_ne_modCQDiscrete_const_one :
    let g : ℝ → ℂ := fun t ↦ if 0 < t then ((t ^ 3 : ℝ) : ℂ) else 0
    modCQContourRepaired bdf2Symbol 1 1 1 (fun _ ↦ 1) (oneSidedLaplace g) 2 =
      modCQDiscrete bdf2Symbol (fun _ ↦ 1) 1 1 g 2 ∧
      modCQContourLiteral bdf2Symbol 1 1 1 (fun _ ↦ 1) (oneSidedLaplace g) 2 ≠
        modCQDiscrete bdf2Symbol (fun _ ↦ 1) 1 1 g 2 := by
  refine modCQContourLiteral_ne_of_rescale (K := fun _ ↦ 1) (K₂ := fun _ ↦ 1)
    (differentiable_const (1 : ℂ)).differentiableOn
    (differentiable_const (1 : ℂ)).differentiableOn
    (fun y ↦ by simp [cqDiscreteSymbol_def, mul_comm (2 : ℂ)])
    (((differentiable_bdf2Symbol 0).const_mul 1).cexp.mul (differentiableAt_const 1))
    ((((differentiable_bdf2Symbol 0).const_mul 2).const_mul 1).cexp.mul (differentiableAt_const 1))
    ?_
  simp only [bdf2Symbol_zero, mul_one]; intro h
  have hnorm := congrArg norm h
  rw [show (2 : ℂ) * (3 / 2 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    Complex.norm_exp_ofReal, Complex.norm_exp_ofReal] at hnorm
  exact (Real.exp_strictMono (by norm_num : (3 / 2 : ℝ) < 3)).ne' hnorm

/-- **Counterexample to the literal printed Bromwich factor $e^{s^{\Delta t} t}$** (decaying kernel
$K(s) = s^{-1}$, BDF2 symbol, $\Delta t = 1$, $m = 1$, $t = t_2 = 2 > t_1 = 1$, and smooth causal
data $g(t) = t_+^3$): the repaired contour `modCQContourRepaired` matches `modCQDiscrete` with
value $\frac{2}{3} e^{3/2}$, whereas the literal printed contour `modCQContourLiteral` evaluates to
$\frac{2}{3} e^3 \ne \frac{2}{3} e^{3/2}$. -/
theorem modCQContourLiteral_ne_modCQDiscrete_inv :
    let g : ℝ → ℂ := fun t ↦ if 0 < t then ((t ^ 3 : ℝ) : ℂ) else 0
    modCQContourRepaired bdf2Symbol 1 1 1 (fun s ↦ s⁻¹) (oneSidedLaplace g) 2 =
      modCQDiscrete bdf2Symbol (fun s ↦ s⁻¹) 1 1 g 2 ∧
      modCQContourLiteral bdf2Symbol 1 1 1 (fun s ↦ s⁻¹) (oneSidedLaplace g) 2 ≠
        modCQDiscrete bdf2Symbol (fun s ↦ s⁻¹) 1 1 g 2 := by
  let K : ℂ → ℂ := fun s ↦ s⁻¹
  have hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re} := fun s hs ↦
    (differentiableAt_inv (fun h0 ↦ by simp [h0] at hs)).differentiableWithinAt
  refine modCQContourLiteral_ne_of_rescale (K := K) (K₂ := fun s ↦ 2 * s⁻¹) hK_diff
    (hK_diff.const_mul 2) (fun y ↦ ?_)
    (((differentiable_bdf2Symbol 0).const_mul 1).cexp.mul
      (((differentiable_bdf2Symbol 0).div_const _).inv (by simp)))
    ((((differentiable_bdf2Symbol 0).const_mul 2).const_mul 1).cexp.mul
      (((((differentiable_bdf2Symbol 0).const_mul 2).div_const _).inv (by simp)).const_mul 2))
    ?_
  · simp only [cqDiscreteSymbol_def, Complex.ofReal_one, div_one, K, mul_one]
    rw [mul_comm (bdf2Symbol _) 2, mul_inv_rev, mul_comm _ (2 : ℂ)⁻¹, ← mul_assoc (2 : ℂ),
      mul_inv_cancel₀ two_ne_zero, one_mul]
  · simp only [K, bdf2Symbol_zero]
    rw [show (2 : ℂ) * (3 / 2) = 3 by norm_num, show (2 : ℂ) * 3⁻¹ = (3 / 2 : ℂ)⁻¹ by norm_num]
    intro h
    have h1 : Complex.exp 3 = Complex.exp (3 / 2) :=
      mul_right_cancel₀ (by norm_num : ((3 / 2 : ℂ)⁻¹) ≠ 0) h
    have hnorm := congrArg norm h1
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_exp_ofReal, Complex.norm_exp_ofReal] at hnorm
    exact (Real.exp_strictMono (by norm_num : (3 / 2 : ℝ) < 3)).ne' hnorm

end Papers.arxiv_2203_00996
