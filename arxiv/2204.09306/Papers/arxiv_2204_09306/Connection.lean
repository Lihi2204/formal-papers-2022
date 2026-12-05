module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complex Analyticity, Macdonald Connection, and Order Regularity

Analytic regularity in the order variable for `Complex.besselI`, `Complex.besselJ`, and the
complex Schläfli integral for `K_μ(x)` at fixed positive argument `x > 0`, analytic continuation of
Macdonald's connection formula to `ℂ`, identification of `besselKImagConn` with Schläfli's cosine
integral `Real.besselKImag`, and order continuity and differentiability of `L_{iν}(x)`,
`K_{iν}(x)`, `F_{iν}(x)`, and `G_{iν}(x)`.

## Main declarations

* `Papers.arxiv_2204_09306.differentiable_besselI_order`,
  `Papers.arxiv_2204_09306.analyticOnNhd_besselI_order`,
  `Papers.arxiv_2204_09306.differentiable_besselJ_order`,
  `Papers.arxiv_2204_09306.analyticOnNhd_besselJ_order`: entireness in the order `μ` of
  `Complex.besselI μ x` and `Complex.besselJ μ x` for `0 < x`.
* `Papers.arxiv_2204_09306.differentiable_besselK_cosh_integral`: holomorphy in `μ` of the
  complex Schläfli integral `∫ t in Ioi 0, exp (-x * cosh t) * cosh (μ * t)` for `0 < x`.
* `Papers.arxiv_2204_09306.two_mul_sin_pi_mul_besselK_complex`: analytic continuation of
  Macdonald's connection formula `2 * sin (π * μ) * K_μ(x) = π * (I_{-μ}(x) - I_μ(x))` to `μ : ℂ`.
* `Papers.arxiv_2204_09306.besselKImagConn_eq_besselKImag`: equality between the
  connection-formula definition `besselKImagConn ν x` and Schläfli's cosine integral
  `Real.besselKImag ν x` for `ν ≠ 0` and `0 < x`.
* `Papers.arxiv_2204_09306.continuous_besselFImag_order`,
  `Papers.arxiv_2204_09306.continuousOn_besselLImag_order`,
  `Papers.arxiv_2204_09306.continuousOn_besselKImagConn_order`,
  `Papers.arxiv_2204_09306.continuous_besselKImag_order`,
  `Papers.arxiv_2204_09306.continuousOn_besselGImag_order`,
  `Papers.arxiv_2204_09306.differentiableOn_besselLImag_order`,
  `Papers.arxiv_2204_09306.differentiableOn_besselKImagConn_order`,
  `Papers.arxiv_2204_09306.differentiable_besselKImag_order`,
  `Papers.arxiv_2204_09306.differentiable_besselFImag_order`,
  `Papers.arxiv_2204_09306.differentiableOn_besselGImag_order`: order continuity and
  differentiability for fixed `0 < x`.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 1: analyticity of the
    connection formula (`two_mul_sin_pi_mul_besselK_complex`), agreement of `besselKImagConn` with
    `Real.besselKImag` (`besselKImagConn_eq_besselKImag`), and order continuity and
    differentiability of `L_{iν}(x)`, `K_{iν}(x)`, `F_{iν}(x)`, and `G_{iν}(x)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Order entireness of `Complex.besselI` and `Complex.besselJ` -/

private lemma differentiable_besselSeries_order (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦
      ∑' j : ℕ, c j * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1))) := by
  have hx2_pos : 0 < x / 2 := half_pos hx
  have hx2_ne : ((x : ℂ) / 2) ≠ 0 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_ne_zero]
    exact hx2_pos.ne'
  let F : ℕ → ℂ → ℂ := fun j μ ↦
    c j * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) /
      ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1))
  have hF_eq (j : ℕ) :
      F j = fun μ ↦ (c j / (j.factorial : ℂ)) *
        (((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) * (Complex.Gamma ((j : ℂ) + μ + 1))⁻¹) := by
    ext μ
    dsimp only [F]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have hF_diff (j : ℕ) : Differentiable ℂ (F j) := by
    rw [hF_eq j]
    have hpow : Differentiable ℂ (fun μ : ℂ ↦ ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ)) :=
      ((differentiable_const (2 * (j : ℂ))).add differentiable_id).const_cpow (Or.inl hx2_ne)
    have hgam : Differentiable ℂ (fun μ : ℂ ↦ (Complex.Gamma ((j : ℂ) + μ + 1))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp
        (((differentiable_const (j : ℂ)).add differentiable_id).add_const 1)
    exact (hpow.mul hgam).const_mul (c j / (j.factorial : ℂ))
  intro μ₀
  set R : ℝ := ‖μ₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have hμ₀_mem : μ₀ ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  set N : ℕ := Nat.ceil R
  have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
  have hg_cont : Continuous (fun μ : ℂ ↦
      ((x : ℂ) / 2) ^ μ * (Complex.Gamma (μ + (N : ℂ) + 1))⁻¹) :=
    (differentiable_id.const_cpow (Or.inl hx2_ne)).continuous.mul
      (Complex.differentiable_one_div_Gamma.comp
        ((differentiable_id.add_const (N : ℂ)).add_const 1)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self hR_pos.le))
  have hfin : ∀ j : ℕ, ∃ M : ℝ, ∀ μ ∈ Metric.closedBall (0 : ℂ) R, ‖F j μ‖ ≤ M :=
    fun j ↦ (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (hF_diff j).continuous.continuousOn
  choose M hM using hfin
  let u : ℕ → ℝ := fun j ↦
    if j < N then M j else C * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ))
  have hu_sum : Summable u := by
    refine (_root_.summable_nat_add_iff N).mp ?_
    have hshift :
        (fun k : ℕ ↦ u (k + N)) =
          fun k : ℕ ↦ C * (((x / 2) ^ 2) ^ (k + N) / ((k + N).factorial : ℝ)) := by
      ext k
      have hk : ¬ (k + N < N) := by omega
      simp [u, hk]
    rw [hshift]
    exact (_root_.summable_nat_add_iff N).mpr
      ((Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left C)
  have hbound : ∀ (j : ℕ) (μ : ℂ), μ ∈ Metric.ball (0 : ℂ) R → ‖F j μ‖ ≤ u j := by
    intro j μ hμ
    have hμ_cb : μ ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hμ
    by_cases hj : j < N
    · simpa [u, hj] using hM j μ hμ_cb
    · have hNj : N ≤ j := Nat.le_of_not_lt hj
      set k : ℕ := j - N
      have hjk : j = N + k := (Nat.add_sub_cancel' hNj).symm
      have hμ_norm : ‖μ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hμ
      have hre_ge : -R ≤ μ.re := by
        have habs : |μ.re| ≤ R := (Complex.abs_re_le_norm μ).trans hμ_norm.le
        exact (abs_le.mp habs).1
      set s : ℂ := μ + (N : ℂ) + 1
      have hs_re : 1 ≤ s.re := by
        simp only [s, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith
      have hgam_le : ‖(Complex.Gamma (s + (k : ℂ)))⁻¹‖ ≤ ‖(Complex.Gamma s)⁻¹‖ := by
        refine (Complex.norm_inv_Gamma_add_natCast_le hs_re k).trans ?_
        have hkfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact div_le_self (norm_nonneg _) hkfac
      have hpow_eq : ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) =
          ((x : ℂ) / 2) ^ (2 * j) * ((x : ℂ) / 2) ^ μ := by
        have hexp : 2 * (j : ℂ) + μ = ((2 * j : ℕ) : ℂ) + μ := by push_cast; ring
        rw [hexp, Complex.cpow_add _ _ hx2_ne, Complex.cpow_natCast]
      have hpow_norm : ‖((x : ℂ) / 2) ^ (2 * j)‖ = ((x / 2) ^ 2) ^ j := by
        rw [norm_pow, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hx2_pos.le, pow_mul]
      have hs_eq : (j : ℂ) + μ + 1 = s + (k : ℂ) := by
        have hcast : (j : ℂ) = (N : ℂ) + (k : ℂ) := by exact_mod_cast hjk
        rw [hcast]
        dsimp only [s]
        ring
      have hsplit : F j μ =
          c j * (((x : ℂ) / 2) ^ (2 * j) / (j.factorial : ℂ)) *
            (((x : ℂ) / 2) ^ μ * (Complex.Gamma (s + (k : ℂ)))⁻¹) := by
        dsimp only [F]
        rw [hpow_eq, hs_eq, div_eq_mul_inv, mul_inv]
        ring
      have hprod_le :
          ‖((x : ℂ) / 2) ^ μ * (Complex.Gamma (s + (k : ℂ)))⁻¹‖ ≤ C := by
        rw [norm_mul]
        calc ‖((x : ℂ) / 2) ^ μ‖ * ‖(Complex.Gamma (s + (k : ℂ)))⁻¹‖
            ≤ ‖((x : ℂ) / 2) ^ μ‖ * ‖(Complex.Gamma s)⁻¹‖ :=
              mul_le_mul_of_nonneg_left hgam_le (norm_nonneg _)
          _ = ‖((x : ℂ) / 2) ^ μ * (Complex.Gamma (μ + (N : ℂ) + 1))⁻¹‖ := by rw [norm_mul]
          _ ≤ C := hC μ hμ_cb
      have hfac_norm : ‖((x : ℂ) / 2) ^ (2 * j) / (j.factorial : ℂ)‖ =
          ((x / 2) ^ 2) ^ j / (j.factorial : ℝ) := by
        rw [norm_div, hpow_norm, Complex.norm_natCast]
      rw [hsplit, norm_mul, norm_mul, hfac_norm]
      have hc_le : ‖c j‖ * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) ≤
          1 * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (hc j) (by positivity)
      rw [one_mul] at hc_le
      calc ‖c j‖ * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) *
            ‖((x : ℂ) / 2) ^ μ * (Complex.Gamma (s + (k : ℂ)))⁻¹‖
          ≤ (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) * C :=
            mul_le_mul hc_le hprod_le (norm_nonneg _) (by positivity)
        _ = u j := by simp [u, hj, mul_comm]
  have hdiffOn : DifferentiableOn ℂ (fun μ ↦ ∑' j : ℕ, F j μ) (Metric.ball (0 : ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun j ↦ (hF_diff j).differentiableOn) Metric.isOpen_ball hbound
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hμ₀_mem)

/-- For fixed `0 < x`, `μ ↦ Complex.besselI μ (x : ℂ)` is complex-differentiable on `ℂ`. -/
theorem differentiable_besselI_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦ Complex.besselI μ (x : ℂ)) := by
  have heq : (fun μ : ℂ ↦ Complex.besselI μ (x : ℂ)) = fun μ : ℂ ↦
      ∑' j : ℕ, (1 : ℂ) * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)) := by
    ext μ
    simpa [one_mul] using (Complex.hasSum_besselI μ (x : ℂ)).tsum_eq.symm
  rw [heq]
  exact differentiable_besselSeries_order (fun _ ↦ 1) (fun _ ↦ by simp) hx

/-- For fixed `0 < x`, `μ ↦ Complex.besselI μ (x : ℂ)` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_besselI_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun μ : ℂ ↦ Complex.besselI μ (x : ℂ)) univ :=
  (differentiable_besselI_order hx).differentiableOn.analyticOnNhd isOpen_univ

/-- For fixed `0 < x`, `μ ↦ Complex.besselJ μ (x : ℂ)` is complex-differentiable on `ℂ`. -/
theorem differentiable_besselJ_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦ Complex.besselJ μ (x : ℂ)) := by
  have heq : (fun μ : ℂ ↦ Complex.besselJ μ (x : ℂ)) = fun μ : ℂ ↦
      ∑' j : ℕ, (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)) := by
    ext μ
    exact (Complex.hasSum_besselJ μ (x : ℂ)).tsum_eq.symm
  rw [heq]
  exact differentiable_besselSeries_order (fun j ↦ (-1 : ℂ) ^ j)
    (fun j ↦ by rw [norm_pow, norm_neg, norm_one, one_pow]) hx

/-- For fixed `0 < x`, `μ ↦ Complex.besselJ μ (x : ℂ)` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_besselJ_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun μ : ℂ ↦ Complex.besselJ μ (x : ℂ)) univ :=
  (differentiable_besselJ_order hx).differentiableOn.analyticOnNhd isOpen_univ

/-! ### Complex Schläfli integral holomorphy and Macdonald connection formula -/

private lemma real_exp_le_two_mul_cosh (u : ℝ) : Real.exp u ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

private lemma norm_complex_cosh_le_exp_norm (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ := by
  have h1 : Real.exp z.re ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have h2 : Real.exp (-z.re) ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
  rw [Complex.cosh]
  calc ‖(Complex.exp z + Complex.exp (-z)) / 2‖
      = ‖Complex.exp z + Complex.exp (-z)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ = (Real.exp z.re + Real.exp (-z.re)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by linarith
    _ = Real.exp ‖z‖ := by ring

private lemma norm_complex_sinh_le_exp_norm (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp ‖z‖ := by
  have h1 : Real.exp z.re ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have h2 : Real.exp (-z.re) ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
  rw [Complex.sinh]
  calc ‖(Complex.exp z - Complex.exp (-z)) / 2‖
      = ‖Complex.exp z - Complex.exp (-z)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.re + Real.exp (-z.re)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by linarith
    _ = Real.exp ‖z‖ := by ring

private lemma norm_exp_neg_mul_cosh (x t : ℝ) :
    ‖Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ))‖ = Real.exp (-x * Real.cosh t) := by
  rw [show -(x : ℂ) * (Real.cosh t : ℂ) = ((-x * Real.cosh t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re]

/-- For fixed `0 < x`, the complex Schläfli cosine-hyperbolic integral
`μ ↦ ∫ t in Ioi 0, Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) * Complex.cosh (μ * (t : ℂ))`
is complex-differentiable on `ℂ`. -/
theorem differentiable_besselK_cosh_integral {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh (μ * (t : ℂ))) := by
  intro μ₀
  let F : ℂ → ℝ → ℂ := fun μ t ↦
    Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) * Complex.cosh (μ * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun μ t ↦
    Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) * ((t : ℂ) * Complex.sinh (μ * (t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦ 2 * (Real.exp (-x * Real.cosh t) * Real.cosh ((‖μ₀‖ + 2) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (‖μ₀‖ + 2) hx).const_mul 2
  have hF₀_int : IntegrableOn (F μ₀) (Ioi 0) := by
    refine ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ‖μ₀‖ hx).const_mul 2).mono'
      (by fun_prop : Continuous (F μ₀)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_exp_neg_mul_cosh]
    have hcosh_le : ‖Complex.cosh (μ₀ * (t : ℂ))‖ ≤ 2 * Real.cosh (‖μ₀‖ * t) := by
      have hnorm : ‖μ₀ * (t : ℂ)‖ = ‖μ₀‖ * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      calc ‖Complex.cosh (μ₀ * (t : ℂ))‖
          ≤ Real.exp ‖μ₀ * (t : ℂ)‖ := norm_complex_cosh_le_exp_norm _
        _ = Real.exp (‖μ₀‖ * t) := by rw [hnorm]
        _ ≤ 2 * Real.cosh (‖μ₀‖ * t) := real_exp_le_two_mul_cosh _
    calc Real.exp (-x * Real.cosh t) * ‖Complex.cosh (μ₀ * (t : ℂ))‖
        ≤ Real.exp (-x * Real.cosh t) * (2 * Real.cosh (‖μ₀‖ * t)) :=
          mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos _).le
      _ = 2 * (Real.exp (-x * Real.cosh t) * Real.cosh (‖μ₀‖ * t)) := by ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball μ₀ 1) (F := F) (F' := F')
    (bound := bound)
    (Metric.ball_mem_nhds μ₀ one_pos)
    (Eventually.of_forall fun μ ↦ (by fun_prop : Continuous (F μ)).aestronglyMeasurable)
    hF₀_int
    (by fun_prop : Continuous (F' μ₀)).aestronglyMeasurable
    ?_ hb_int ?_).2
  · exact hd.differentiableAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) μ hμ ↦ ?_
    have hμ_le : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
      have hdist : ‖μ - μ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
      calc ‖μ‖ = ‖(μ - μ₀) + μ₀‖ := by ring_nf
        _ ≤ ‖μ - μ₀‖ + ‖μ₀‖ := norm_add_le _ _
        _ ≤ ‖μ₀‖ + 1 := by linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_exp_neg_mul_cosh, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hsinh : ‖Complex.sinh (μ * (t : ℂ))‖ ≤ Real.exp ((‖μ₀‖ + 1) * t) := by
      have hnorm : ‖μ * (t : ℂ)‖ ≤ (‖μ₀‖ + 1) * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_right hμ_le ht.le
      exact (norm_complex_sinh_le_exp_norm _).trans (Real.exp_le_exp.mpr hnorm)
    have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hprod : t * ‖Complex.sinh (μ * (t : ℂ))‖ ≤ 2 * Real.cosh ((‖μ₀‖ + 2) * t) := by
      calc t * ‖Complex.sinh (μ * (t : ℂ))‖
          ≤ Real.exp t * Real.exp ((‖μ₀‖ + 1) * t) :=
            mul_le_mul ht_exp hsinh (norm_nonneg _) (Real.exp_pos t).le
        _ = Real.exp ((‖μ₀‖ + 2) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.cosh ((‖μ₀‖ + 2) * t) := real_exp_le_two_mul_cosh _
    calc Real.exp (-x * Real.cosh t) * (t * ‖Complex.sinh (μ * (t : ℂ))‖)
        ≤ Real.exp (-x * Real.cosh t) * (2 * Real.cosh ((‖μ₀‖ + 2) * t)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = 2 * (Real.exp (-x * Real.cosh t) * Real.cosh ((‖μ₀‖ + 2) * t)) := by ring
  · refine Eventually.of_forall fun t μ _ ↦ ?_
    dsimp only [F, F']
    have hlin : HasDerivAt (fun w : ℂ ↦ w * (t : ℂ)) (t : ℂ) μ := by
      simpa using (hasDerivAt_id' μ).mul_const (t : ℂ)
    have hc0 := (Complex.hasDerivAt_cosh (μ * (t : ℂ))).comp μ hlin
    exact (hc0.const_mul (Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)))).congr_deriv (by ring)

private lemma integral_besselK_cosh_ofReal (ν x : ℝ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((ν : ℂ) * (t : ℂ))) =
      (Real.besselK ν x : ℂ) := by
  have hcongr :
      (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((ν : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ) := by
    ext t
    rw [show -(x : ℂ) * (Real.cosh t : ℂ) = ((-x * Real.cosh t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (ν : ℂ) * (t : ℂ) = ((ν * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal, Real.besselK_def]

/-- **Complex Macdonald connection formula**: for `μ : ℂ` and `0 < x`,
`2 * sin (π * μ) * ∫ t in Ioi 0, exp (-x * cosh t) * cosh (μ * t) = π * (I_{-μ}(x) - I_μ(x))`. -/
theorem two_mul_sin_pi_mul_besselK_complex (μ : ℂ) {x : ℝ} (hx : 0 < x) :
    2 * Complex.sin ((Real.pi : ℂ) * μ) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
          Complex.cosh (μ * (t : ℂ))) =
      (Real.pi : ℂ) * (Complex.besselI (-μ) (x : ℂ) - Complex.besselI μ (x : ℂ)) := by
  let g : ℂ → ℂ := fun w ↦
    2 * Complex.sin ((Real.pi : ℂ) * w) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
          Complex.cosh (w * (t : ℂ))) -
      (Real.pi : ℂ) * (Complex.besselI (-w) (x : ℂ) - Complex.besselI w (x : ℂ))
  have hg_diff : Differentiable ℂ g := by
    have hsin : Differentiable ℂ (fun w : ℂ ↦ 2 * Complex.sin ((Real.pi : ℂ) * w)) :=
      (Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))).const_mul 2
    have hI_neg : Differentiable ℂ (fun w : ℂ ↦ Complex.besselI (-w) (x : ℂ)) :=
      (differentiable_besselI_order hx).comp differentiable_neg
    exact (hsin.mul (differentiable_besselK_cosh_integral hx)).sub
      ((hI_neg.sub (differentiable_besselI_order hx)).const_mul (Real.pi : ℂ))
  have hg_an : AnalyticOnNhd ℂ g univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hreal : ∀ ν : ℝ, g (ν : ℂ) = 0 := by
    intro ν
    dsimp only [g]
    rw [integral_besselK_cosh_ofReal ν x, ← Complex.ofReal_neg,
      ← Real.ofReal_besselI_of_pos ν hx, ← Real.ofReal_besselI_of_pos (-ν) hx,
      show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin]
    have hconn := congrArg ((↑) : ℝ → ℂ) (Real.two_mul_sin_pi_mul_besselK ν hx)
    push_cast at hconn ⊢
    exact sub_eq_zero.mpr hconn
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.mp hs
    have hr2_pos : 0 < r / 2 := half_pos hr
    refine ⟨((r / 2 : ℝ) : ℂ), hrs ⟨?_, ?_⟩, hreal (r / 2)⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr2_pos.le]
      linarith
    · simpa [Complex.ofReal_ne_zero] using hr2_pos.ne'
  have hzero := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ μ)
  exact sub_eq_zero.mp hzero

private lemma integral_besselK_cosh_I_mul (ν x : ℝ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((Complex.I * (ν : ℂ)) * (t : ℂ))) =
      (Real.besselKImag ν x : ℂ) := by
  have hcongr :
      (fun t : ℝ ↦ Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((Complex.I * (ν : ℂ)) * (t : ℂ))) =
      fun t : ℝ ↦ ((Real.exp (-x * Real.cosh t) * Real.cos (ν * t) : ℝ) : ℂ) := by
    ext t
    rw [show -(x : ℂ) * (Real.cosh t : ℂ) = ((-x * Real.cosh t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp,
      show (Complex.I * (ν : ℂ)) * (t : ℂ) = ((ν * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal, Real.besselKImag_def]

private lemma besselKImag_eq_re_cosh_integral (ν x : ℝ) :
    Real.besselKImag ν x =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((Complex.I * (ν : ℂ)) * (t : ℂ))).re := by
  rw [integral_besselK_cosh_I_mul, Complex.ofReal_re]

/-- For `ν ≠ 0` and `0 < x`, the connection-formula definition `besselKImagConn ν x` agrees with
Schläfli's cosine integral `Real.besselKImag ν x`. -/
theorem besselKImagConn_eq_besselKImag {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 < x) :
    besselKImagConn ν x = Real.besselKImag ν x := by
  have hconn := two_mul_sin_pi_mul_besselK_complex (Complex.I * (ν : ℂ)) hx
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (ν : ℂ))) =
      (Real.sinh (Real.pi * ν) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * (Complex.I * (ν : ℂ)) = ((Real.pi * ν : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh_ne : (Real.sinh (Real.pi * ν) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
  have hfac_ne : 2 * ((Real.sinh (Real.pi * ν) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hsinh_ne Complex.I_ne_zero)
  rw [hsin, integral_besselK_cosh_I_mul ν x] at hconn
  have hnum : Complex.besselI (-(Complex.I * (ν : ℂ))) (x : ℂ) -
      Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ) = -besselKImagConnNum (ν : ℂ) x := by
    rw [besselKImagConnNum_def]
    ring
  rw [hnum] at hconn
  have hleft := ofReal_besselKImagConn hν hx.le
  have hsinh_eq : Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)) = (Real.sinh (Real.pi * ν) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_sinh]
  have hmul : 2 * ((Real.sinh (Real.pi * ν) : ℂ) * Complex.I) * (besselKImagConn ν x : ℂ) =
      (Real.pi : ℂ) * -besselKImagConnNum (ν : ℂ) x := by
    rw [hleft, hsinh_eq]
    calc 2 * ((Real.sinh (Real.pi * ν) : ℂ) * Complex.I) *
          (((Real.pi : ℂ) * Complex.I / (2 * (Real.sinh (Real.pi * ν) : ℂ))) *
            besselKImagConnNum (ν : ℂ) x)
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * besselKImagConnNum (ν : ℂ) x := by
          field_simp [hsinh_ne]
      _ = (Real.pi : ℂ) * -besselKImagConnNum (ν : ℂ) x := by
          rw [Complex.I_mul_I]
          ring
  exact Complex.ofReal_injective (mul_left_cancel₀ hfac_ne (hmul.trans hconn.symm))

/-! ### Order continuity and differentiability of `L_{iν}`, `K_{iν}`, `F_{iν}`, and `G_{iν}` -/

private lemma differentiable_besselI_I_mul_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun ν : ℝ ↦ Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)) := by
  have hγ : Differentiable ℝ (fun ν : ℝ ↦ Complex.I * (ν : ℂ)) :=
    (Complex.ofRealCLM.differentiable).const_mul Complex.I
  exact ((differentiable_besselI_order hx).restrictScalars ℝ).comp hγ

private lemma differentiable_besselJ_I_mul_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun ν : ℝ ↦ Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)) := by
  have hγ : Differentiable ℝ (fun ν : ℝ ↦ Complex.I * (ν : ℂ)) :=
    (Complex.ofRealCLM.differentiable).const_mul Complex.I
  exact ((differentiable_besselJ_order hx).restrictScalars ℝ).comp hγ

private lemma differentiableOn_besselLImag_ne_zero {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselLImag ν x) {ν | ν ≠ 0} := by
  have heq : (fun ν : ℝ ↦ besselLImag ν x) = fun ν : ℝ ↦
      Real.pi / Real.sinh (Real.pi * ν) * (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re :=
    funext fun ν ↦ besselLImag_eq_re_div ν hx.le
  rw [heq]
  have hsinh : Differentiable ℝ (fun ν : ℝ ↦ Real.sinh (Real.pi * ν)) :=
    Real.differentiable_sinh.comp (differentiable_id.const_mul Real.pi)
  have hre : Differentiable ℝ (fun ν : ℝ ↦ (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re) :=
    Complex.reCLM.differentiable.comp (differentiable_besselI_I_mul_order hx)
  refine ((differentiable_const Real.pi).differentiableOn.div hsinh.differentiableOn
    fun ν hν ↦ ?_).mul hre.differentiableOn
  exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)

private lemma differentiableOn_besselKImagConn_ne_zero {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselKImagConn ν x) {ν | ν ≠ 0} := by
  have heq : (fun ν : ℝ ↦ besselKImagConn ν x) = fun ν : ℝ ↦
      -(Real.pi / Real.sinh (Real.pi * ν) *
        (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im) :=
    funext fun ν ↦ besselKImagConn_eq_neg_im_div ν hx.le
  rw [heq]
  have hsinh : Differentiable ℝ (fun ν : ℝ ↦ Real.sinh (Real.pi * ν)) :=
    Real.differentiable_sinh.comp (differentiable_id.const_mul Real.pi)
  have him : Differentiable ℝ (fun ν : ℝ ↦ (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im) :=
    Complex.imCLM.differentiable.comp (differentiable_besselI_I_mul_order hx)
  refine (((differentiable_const Real.pi).differentiableOn.div hsinh.differentiableOn
    fun ν hν ↦ ?_).mul him.differentiableOn).neg
  exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)

private lemma differentiableOn_besselGImag_ne_zero {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselGImag ν x) {ν | ν ≠ 0} := by
  have heq : (fun ν : ℝ ↦ besselGImag ν x) = fun ν : ℝ ↦
      (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im / Real.sinh (Real.pi * ν / 2) :=
    funext fun ν ↦ besselGImag_eq_im_div ν hx.le
  rw [heq]
  have him : Differentiable ℝ (fun ν : ℝ ↦ (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im) :=
    Complex.imCLM.differentiable.comp (differentiable_besselJ_I_mul_order hx)
  have hsinh : Differentiable ℝ (fun ν : ℝ ↦ Real.sinh (Real.pi * ν / 2)) :=
    Real.differentiable_sinh.comp ((differentiable_id.const_mul Real.pi).div_const 2)
  refine him.differentiableOn.div hsinh.differentiableOn fun ν hν ↦ ?_
  exact Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hν) two_ne_zero)

/-- For fixed `0 < x`, `ν ↦ besselFImag ν x` is differentiable on `ℝ`. -/
theorem differentiable_besselFImag_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun ν : ℝ ↦ besselFImag ν x) := by
  have heq : (fun ν : ℝ ↦ besselFImag ν x) = fun ν : ℝ ↦
      (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re / Real.cosh (Real.pi * ν / 2) :=
    funext fun ν ↦ besselFImag_eq_re_div ν hx.le
  rw [heq]
  have hre : Differentiable ℝ (fun ν : ℝ ↦ (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re) :=
    Complex.reCLM.differentiable.comp (differentiable_besselJ_I_mul_order hx)
  have hcosh : Differentiable ℝ (fun ν : ℝ ↦ Real.cosh (Real.pi * ν / 2)) :=
    Real.differentiable_cosh.comp ((differentiable_id.const_mul Real.pi).div_const 2)
  exact hre.div hcosh fun ν ↦ (Real.cosh_pos _).ne'

/-- For fixed `0 < x`, `ν ↦ besselFImag ν x` is continuous on `ℝ`. -/
theorem continuous_besselFImag_order {x : ℝ} (hx : 0 < x) :
    Continuous (fun ν : ℝ ↦ besselFImag ν x) :=
  (differentiable_besselFImag_order hx).continuous

/-- For fixed `0 < x`, `ν ↦ besselLImag ν x` is continuous on `{ν | ν ≠ 0}`. -/
theorem continuousOn_besselLImag_order {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun ν : ℝ ↦ besselLImag ν x) {ν | ν ≠ 0} :=
  (differentiableOn_besselLImag_ne_zero hx).continuousOn

/-- For fixed `0 < x`, `ν ↦ besselKImagConn ν x` is continuous on `{ν | ν ≠ 0}`. -/
theorem continuousOn_besselKImagConn_order {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun ν : ℝ ↦ besselKImagConn ν x) {ν | ν ≠ 0} :=
  (differentiableOn_besselKImagConn_ne_zero hx).continuousOn

/-- For fixed `0 < x`, `ν ↦ Real.besselKImag ν x` is differentiable on `ℝ`. -/
theorem differentiable_besselKImag_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun ν : ℝ ↦ Real.besselKImag ν x) := by
  have heq : (fun ν : ℝ ↦ Real.besselKImag ν x) = fun ν : ℝ ↦
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (Real.cosh t : ℂ)) *
        Complex.cosh ((Complex.I * (ν : ℂ)) * (t : ℂ))).re :=
    funext fun ν ↦ besselKImag_eq_re_cosh_integral ν x
  rw [heq]
  have hγ : Differentiable ℝ (fun ν : ℝ ↦ Complex.I * (ν : ℂ)) :=
    (Complex.ofRealCLM.differentiable).const_mul Complex.I
  exact Complex.reCLM.differentiable.comp
    (((differentiable_besselK_cosh_integral hx).restrictScalars ℝ).comp hγ)

/-- For fixed `0 < x`, `ν ↦ Real.besselKImag ν x` is continuous on `ℝ`. -/
theorem continuous_besselKImag_order {x : ℝ} (hx : 0 < x) :
    Continuous (fun ν : ℝ ↦ Real.besselKImag ν x) :=
  (differentiable_besselKImag_order hx).continuous

/-- For fixed `0 < x`, `ν ↦ besselGImag ν x` is continuous on `{ν | ν ≠ 0}`. -/
theorem continuousOn_besselGImag_order {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun ν : ℝ ↦ besselGImag ν x) {ν | ν ≠ 0} :=
  (differentiableOn_besselGImag_ne_zero hx).continuousOn

/-- For fixed `0 < x`, `ν ↦ besselLImag ν x` is differentiable on `Ioi 0`. -/
theorem differentiableOn_besselLImag_order {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselLImag ν x) (Ioi 0) :=
  (differentiableOn_besselLImag_ne_zero hx).mono fun _ hν ↦ ne_of_gt hν

/-- For fixed `0 < x`, `ν ↦ besselKImagConn ν x` is differentiable on `Ioi 0`. -/
theorem differentiableOn_besselKImagConn_order {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselKImagConn ν x) (Ioi 0) :=
  (differentiableOn_besselKImagConn_ne_zero hx).mono fun _ hν ↦ ne_of_gt hν

/-- For fixed `0 < x`, `ν ↦ besselGImag ν x` is differentiable on `Ioi 0`. -/
theorem differentiableOn_besselGImag_order {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun ν : ℝ ↦ besselGImag ν x) (Ioi 0) :=
  (differentiableOn_besselGImag_ne_zero hx).mono fun _ hν ↦ ne_of_gt hν

end Papers.arxiv_2204_09306

end
