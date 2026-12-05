module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2210_11869.OneStepDescent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Cubic Step-Size Reduction and One-Step Synthesis Convergence

Formalization of cubic step-size reduction, counterexamples to the printed step-size radical and
synthesis rate, repaired deterministic and stochastic $O(1 / T)$ convergence bounds, and a
non-degenerate anisotropic witness from Section 4 (`short_sections/synthesis.tex`) and Appendix B.7
(`short_sections/omitted_proofs.tex`) of Dmitry A. Pasechnyuk, Alexander Gasnikov, and Martin Takáč,
*"Effects of momentum scaling for SGD"* (`arXiv:2210.11869v1`).

## Main declarations

* `exists_x_bound_sqrt_six_counterexample`,
`cubic_reduction_factor_nonpos`,
  `cubic_reduction_factor_nonpos_of_eta_le`,
  `cubic_reduction_factor_nonpos_sqrt_six_of_le_ten`: counterexample to the
  $\sqrt{M'/6}$ radical in `\eqref{x_bound}` and valid cubic-reduction step-size bounds.
* `exists_conv_onestep_thm_counterexample`,
  `scaledSgdStep_le_of_exact_gradient_step`,
  `inf_precondDualNorm_gradient_sq_le_of_exact_gradient`,
  `inf_precondDualNorm_gradient_sq_le_div_card`,
  `inf_integral_precondDualNorm_gradient_sq_le_of_stochastic_step`,
  `exists_anisotropic_oneStepDescent_witness`: counterexample to Theorem
  `\ref{conv_onestep}`, repaired deterministic and stochastic $O(1 / T)$ convergence rates, and
  anisotropic `Fin 2` witness.

## Source correspondence

* `short_sections/synthesis.tex` (`\label{conv_onestep}`, lines 14–18) &
  `short_sections/omitted_proofs.tex` (`\label{x_bound}`, lines 133–162): cubic step-size
  reduction, counterexamples, repaired convergence bounds, and `Fin 2` benchmark witness.

## Formalization notes

Two statement discrepancies in `arXiv:2210.11869v1` are documented with verified counterexamples on
`ℝ` and `EuclideanSpace ℝ (Fin 2)` and repaired theorems (see `Papers/arxiv_2210_11869/README.md`):

1. **Radical in `\eqref{x_bound}`** (`short_sections/omitted_proofs.tex`, lines 141–146):
   for $A \|g_t\|_{P_t}^* > 10$, the upper bound $x \le 1 / (\Phi + \sqrt{M'/6 \cdot
  \|g_t\|_{P_t}^*})$
   fails to make $(1 + A \|g_t\|_{P_t}^*) x^2 + x - 1 \le 0$
  (`exists_x_bound_sqrt_six_counterexample`);
   replacing $\sqrt{M'/6}$ by $\sqrt{M'/3}$ restores validity (`cubic_reduction_factor_nonpos`).
2. **Step-size floor and residual variance in `\label{conv_onestep}`**
   (`short_sections/synthesis.tex`, lines 14–18): letting $\eta_t \to 0$ or allowing persistent
   stochastic gradient noise prevents convergence to zero
  (`exists_conv_onestep_thm_counterexample`);
   the $O(1 / T)$ bound holds under a positive step-size floor $\eta_t \ge \eta_{\min} > 0$ in the
   exact-gradient regime (`inf_precondDualNorm_gradient_sq_le_div_card`) and up to an explicit
   residual variance term in the stochastic regime
   (`inf_integral_precondDualNorm_gradient_sq_le_of_stochastic_step`).
-/

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

section CubicReductionAndSynthesis

private lemma two_mul_goldenRatio_sub_one : 2 * Real.goldenRatio - 1 = √(5 : ℝ) := by
  change 2 * ((1 + √(5 : ℝ)) / 2) - 1 = √(5 : ℝ); ring

private lemma goldenRatio_add_sq_sub (s : ℝ) :
    (Real.goldenRatio + s) ^ 2 - (Real.goldenRatio + s) = 1 + √(5 : ℝ) * s + s ^ 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h2 := two_mul_goldenRatio_sub_one
  calc (Real.goldenRatio + s) ^ 2 - (Real.goldenRatio + s)
      = (Real.goldenRatio ^ 2 - Real.goldenRatio) + (2 * Real.goldenRatio - 1) * s + s ^ 2 := by
        ring
    _ = 1 + √(5 : ℝ) * s + s ^ 2 := by rw [hsq, h2]; ring

/-- **Counterexample to the $\sqrt{M' / 6}$ step-size radical in `\eqref{x_bound}`**: for
`M' = 300 > 0`, `g = 1 > 0`, `σ = 0`, `β = 1 / 2`, and `χ = 0` (`A = (M' / 3) * √((1 - β * χ) /
(1 + σ)) = 100`), choosing `x = 1 / (Real.goldenRatio + √(M' / 6 * g))` gives `0 < x`, yet the
cubic-reduction quadratic factor `(1 + A * g) * x ^ 2 + x - 1` is strictly positive. -/
theorem exists_x_bound_sqrt_six_counterexample :
    ∃ M' g σ β χ : ℝ,
      let A := (M' / 3) * √((1 - β * χ) / (1 + σ))
      let x := 1 / (Real.goldenRatio + √(M' / 6 * g))
      0 < M' ∧ 0 < g ∧ 0 ≤ σ ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ χ ∧ χ < 1 ∧
      0 < x ∧ 0 < (1 + A * g) * x ^ 2 + x - 1 := by
  refine ⟨300, 1, 0, 1 / 2, 0, by norm_num, by norm_num, le_rfl,
    ⟨by norm_num, by norm_num⟩, le_rfl, zero_lt_one, ?_, ?_⟩
  · exact one_div_pos.mpr (add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _))
  · set D : ℝ := Real.goldenRatio + √(300 / 6 * (1 : ℝ))
    have hD_pos : 0 < D := add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _)
    have hA : ((300 : ℝ) / 3) * √((1 - (1 / 2 : ℝ) * 0) / (1 + 0)) * 1 = 100 := by norm_num
    rw [hA]
    have h50 : √(300 / 6 * (1 : ℝ)) = √(50 : ℝ) := by norm_num
    have hid := goldenRatio_add_sq_sub √(50 : ℝ); rw [← h50] at hid
    have hmul : √(5 : ℝ) * √(50 : ℝ) = √(250 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq50 : √(300 / 6 * (1 : ℝ)) ^ 2 = 50 := by rw [h50, Real.sq_sqrt (by norm_num)]
    have hD_eq : D ^ 2 - D = 51 + √(250 : ℝ) := by
      change (Real.goldenRatio + √(300 / 6 * (1 : ℝ))) ^ 2 -
        (Real.goldenRatio + √(300 / 6 * (1 : ℝ))) = 51 + √(250 : ℝ)
      rw [hid, h50, hmul, ← h50, hsq50]; ring
    have h250_lt : √(250 : ℝ) < 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hnum_pos : 0 < 101 + D - D ^ 2 := by linarith
    have hprod : D ^ 2 * ((1 + 100) * (1 / D) ^ 2 + 1 / D - 1) = 101 + D - D ^ 2 := by
      field_simp [hD_pos.ne']; ring
    nlinarith [sq_pos_of_pos hD_pos]

/-- **Repaired cubic-reduction inequality (`\eqref{x_bound}`)**: for `0 ≤ M'`, `0 ≤ g`, and real
parameters `σ, r`, setting `A := (M' / 3) * √((1 - r) / (1 + σ))`, every `x` satisfying
`0 ≤ x ≤ 1 / (Real.goldenRatio + √(A * g))` satisfies `(1 + A * g) * x ^ 2 + x - 1 ≤ 0`. -/
theorem cubic_reduction_factor_nonpos {M' g : ℝ} (σ r : ℝ) {x : ℝ}
    (hM' : 0 ≤ M') (hg : 0 ≤ g) (hx0 : 0 ≤ x)
    (hx_hi : x ≤ 1 / (Real.goldenRatio + √((M' / 3) * √((1 - r) / (1 + σ)) * g))) :
    let A := (M' / 3) * √((1 - r) / (1 + σ)); (1 + A * g) * x ^ 2 + x - 1 ≤ 0 := by
  dsimp only
  set A : ℝ := (M' / 3) * √((1 - r) / (1 + σ)); set u : ℝ := A * g
  set D : ℝ := Real.goldenRatio + √u
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hu_nonneg : 0 ≤ u := mul_nonneg hA_nonneg hg
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg u)
  have hx_sq : x ^ 2 ≤ (1 / D) ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
  have hq_mono : (1 + u) * x ^ 2 + x - 1 ≤ (1 + u) * (1 / D) ^ 2 + 1 / D - 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hx_sq (by linarith : 0 ≤ 1 + u)]
  have hD_id : D ^ 2 - D = 1 + √(5 : ℝ) * √u + u := by
    have hid := goldenRatio_add_sq_sub √u; rwa [Real.sq_sqrt hu_nonneg] at hid
  have hnum_nonpos : (1 + u) + D - D ^ 2 ≤ 0 := by
    linarith [mul_nonneg (Real.sqrt_nonneg (5 : ℝ)) (Real.sqrt_nonneg u)]
  have hprod : D ^ 2 * ((1 + u) * (1 / D) ^ 2 + 1 / D - 1) = (1 + u) + D - D ^ 2 := by
    field_simp [hD_pos.ne']
  have hq_D : (1 + u) * (1 / D) ^ 2 + 1 / D - 1 ≤ 0 := by nlinarith [sq_pos_of_pos hD_pos]
  exact hq_mono.trans hq_D

/-- **Step-size form of the repaired cubic-reduction bound**: for `0 ≤ M'`, `0 ≤ g`, `0 ≤ σ`, and
`0 ≤ r < 1`, if `0 ≤ η_t ≤ (1 - r) / ((1 + σ) * (Real.goldenRatio + √(M' / 3 * g)))`, then
`x := η_t * (1 + σ) / (1 - r)` satisfies `(1 + A * g) * x ^ 2 + x - 1 ≤ 0`. -/
theorem cubic_reduction_factor_nonpos_of_eta_le {M' g σ r η_t : ℝ}
    (hM' : 0 ≤ M') (hg : 0 ≤ g) (hσ : 0 ≤ σ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hη0 : 0 ≤ η_t)
    (hη_hi : η_t ≤ (1 - r) / ((1 + σ) * (Real.goldenRatio + √(M' / 3 * g)))) :
    let A := (M' / 3) * √((1 - r) / (1 + σ)); let x := η_t * (1 + σ) / (1 - r)
    (1 + A * g) * x ^ 2 + x - 1 ≤ 0 := by
  dsimp only
  set A : ℝ := (M' / 3) * √((1 - r) / (1 + σ)); set x : ℝ := η_t * (1 + σ) / (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1σ_pos : 0 < 1 + σ := by linarith
  have hrat_le : (1 - r) / (1 + σ) ≤ 1 := (div_le_one h1σ_pos).mpr (by linarith)
  have hsqrt_le : √((1 - r) / (1 + σ)) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrat_le
  have hAg_le : A * g ≤ M' / 3 * g := by
    dsimp only [A]
    have hA_le : M' / 3 * √((1 - r) / (1 + σ)) ≤ M' / 3 * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hg
  have hD1_pos : 0 < Real.goldenRatio + √(A * g) :=
    add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _)
  have hx_le_m3 : x ≤ 1 / (Real.goldenRatio + √(M' / 3 * g)) := by
    have hmul := mul_le_mul_of_nonneg_right hη_hi (div_nonneg h1σ_pos.le h1r_pos.le)
    have hrhs : ((1 - r) / ((1 + σ) * (Real.goldenRatio + √(M' / 3 * g)))) *
        ((1 + σ) / (1 - r)) = 1 / (Real.goldenRatio + √(M' / 3 * g)) := by
      field_simp [h1r_pos.ne', h1σ_pos.ne']
    have hlhs : η_t * ((1 + σ) / (1 - r)) = x := by dsimp only [x]; ring
    rwa [hlhs, hrhs] at hmul
  have hx_le_A : x ≤ 1 / (Real.goldenRatio + √(A * g)) :=
    hx_le_m3.trans (one_div_le_one_div_of_le hD1_pos
      (add_le_add_right (Real.sqrt_le_sqrt hAg_le) Real.goldenRatio))
  exact cubic_reduction_factor_nonpos σ r hM' hg
    (div_nonneg (mul_nonneg hη0 h1σ_pos.le) h1r_pos.le) hx_le_A

/-- **Small-regime validity of the $\sqrt{M' / 6}$ bound**: whenever `0 ≤ u ≤ 10` (`u = A * g`) and
`0 ≤ x ≤ 1 / (Real.goldenRatio + √(u / 2))`, `(1 + u) * x ^ 2 + x - 1 ≤ 0`. -/
theorem cubic_reduction_factor_nonpos_sqrt_six_of_le_ten {u x : ℝ}
    (hu0 : 0 ≤ u) (hu10 : u ≤ 10) (hx0 : 0 ≤ x)
    (hx_hi : x ≤ 1 / (Real.goldenRatio + √(u / 2))) : (1 + u) * x ^ 2 + x - 1 ≤ 0 := by
  set D : ℝ := Real.goldenRatio + √(u / 2)
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _)
  have hx_sq : x ^ 2 ≤ (1 / D) ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
  have hq_mono : (1 + u) * x ^ 2 + x - 1 ≤ (1 + u) * (1 / D) ^ 2 + 1 / D - 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hx_sq (by linarith : 0 ≤ 1 + u)]
  have hD_id : D ^ 2 - D = 1 + √(5 : ℝ) * √(u / 2) + u / 2 := by
    have hid := goldenRatio_add_sq_sub √(u / 2); rwa [Real.sq_sqrt (by linarith)] at hid
  have hu_half_le : u / 2 ≤ √(5 : ℝ) * √(u / 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    calc u / 2 = √((u / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(5 * (u / 2)) := Real.sqrt_le_sqrt (by nlinarith)
  have hprod : D ^ 2 * ((1 + u) * (1 / D) ^ 2 + 1 / D - 1) = (1 + u) + D - D ^ 2 := by
    field_simp [hD_pos.ne']
  have hq_D : (1 + u) * (1 / D) ^ 2 + 1 / D - 1 ≤ 0 := by nlinarith [sq_pos_of_pos hD_pos]
  exact hq_mono.trans hq_D

/-- **Counterexamples to the unguarded $O((f(x_0) - f(x_*)) / T)$ synthesis claim**: on
`EuclideanSpace ℝ (Fin 2)` with `f x = (1 / 2) * ‖x‖ ^ 2` (`x_* = 0`, `f x_* = 0`, `P_t = 1`,
`d_t = hessianDiag f (x t) = 1`, `σ = 0`, `M' = 0`, `β_t = 1 / 2`, `κ_t = 0`, `χ_t = 0`):
1. From `x₀ = EuclideanSpace.single 0 1` (`p = 0`, exact gradients), summable positive step sizes
   `η t = (1 / 4) * (1 / 2) ^ t` satisfy the printed upper bound at every step, yet
   `1 / 4 ≤ ‖gradient f (x t)‖ ^ 2` for all `t`, refuting `O((f(x_0) - f(x_*)) / T)`.
2. At `x₀ = 0 = x_*` (`f x₀ - f x_* = 0`), with `p = 1 / 2` and `η₀ = 1 / 2` satisfying the
   printed upper bound, there exists a finite probability space `(Ω, μ)` and an unbiased gradient
   estimator `g₀` equal to `gradient f x₀` with probability `1 - p` such that
   `0 < ∫ ω, precondDualNorm 1 (gradient f (scaledSgdStep x₀ η₀ 1 (g₀ ω))) ^ 2 ∂μ`. -/
theorem exists_conv_onestep_thm_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    ContDiff ℝ ⊤ f ∧ StrongConvexOn Set.univ 1 f ∧ IsLocalHessianCubicBounded f 0 ∧
    (∀ x, f 0 ≤ f x ∧ hessianMatrix f x = P ∧ hessianDiag f x = P) ∧
    momentumPrecondStep (1 / 2) P P = P ∧ precondKappa P P = 0 ∧ precondChi P P = 0 ∧
    (∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (η : ℕ → ℝ),
      (∀ t, 0 < η t ∧
        η t ≤ min
          ((1 - (1 / 2) * precondChi P P) /
            ((1 + 0) * (Real.goldenRatio + √(0 / 6 * precondDualNorm P (gradient f (x t))))))
          ((1 / (1 + precondKappa P P) + 1 / 2) / (1 - 0)) ∧
        x (t + 1) = scaledSgdStep (x t) (η t) P (gradient f (x t))) ∧
      ¬ ∃ C : ℝ, ∀ (T : ℕ) [NeZero T],
        Finset.univ.inf' Finset.univ_nonempty
          (fun t : Fin T ↦ precondDualNorm P (gradient f (x t)) ^ 2) ≤
            C * (f (x 0) - f 0) / (T : ℝ)) ∧
    (∃ (μ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ)
        (g₀ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (η₀ : ℝ),
      0 < η₀ ∧
      (∀ ω, η₀ ≤ min
        ((1 - (1 / 2) * precondChi P P) /
          ((1 + 0) * (Real.goldenRatio + √(0 / 6 * precondDualNorm P (g₀ ω)))))
        ((1 / (1 + precondKappa P P) + 1 / 2) / (1 - 1 / 2))) ∧
      ∫ ω, g₀ ω ∂μ = gradient f 0 ∧ μ.real {ω | g₀ ω = gradient f 0} = 1 - 1 / 2 ∧
      ∀ C : ℝ, C * (f 0 - f 0) / 1 <
        ∫ ω, precondDualNorm P (gradient f (scaledSgdStep 0 η₀ P (g₀ ω))) ^ 2 ∂μ) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hf_quad : f = fun x ↦
      (1 / 2) * precondQuad P x + ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ + 0 := by ext x; simp [f, P]
  have hcd : ContDiff ℝ ⊤ f :=
    contDiff_const.mul (contDiff_norm_sq (E := EuclideanSpace ℝ (Fin 2)) ℝ)
  have hfd1 : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ x) x := fun x ↦ by
    have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    convert hns.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = x := fun x ↦
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by rw [toDual_gradient, (hfd1 x).fderiv]; rfl)
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2), hessianMatrix f x = P := fun x ↦ by
    have hfderiv_eq : fderiv ℝ f = fun y ↦ (toDual ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      funext fun y ↦ (hfd1 y).fderiv
    have hfd2 : HasFDerivAt (fderiv ℝ f)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap x := by
      rw [hfderiv_eq]; exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap.hasFDerivAt
    ext i j; rw [hessianMatrix_apply, iteratedFDeriv_two_apply, hfd2.fderiv]
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = P i j
    fin_cases i <;> fin_cases j <;> simp [P, EuclideanSpace.inner_single_left]
  have hd_eq : ∀ x : EuclideanSpace ℝ (Fin 2), hessianDiag f x = P := fun x ↦ by
    rw [hessianDiag_def, hhess x]; ext i j; by_cases hij : i = j <;> simp [P, hij]
  have hmom : momentumPrecondStep (1 / 2) P P = P := by ext i j; simp [P]; ring
  have hdiagMax : diagMax P = 1 := by rw [diagMax_def]; simp [P]
  have hdiagMin : diagMin P = 1 := by rw [diagMin_def]; simp [P]
  have hkappa : precondKappa P P = 0 := by rw [precondKappa_def, hdiagMax, hdiagMin]; norm_num
  have hchi : precondChi P P = 0 := by rw [precondChi_def, hdiagMin, hdiagMax]; norm_num
  have hgold_inv : (1 / 2 : ℝ) < 1 / Real.goldenRatio := by
    rw [div_lt_div_iff₀ (by norm_num) Real.goldenRatio_pos]; linarith [Real.goldenRatio_lt_two]
  refine ⟨hcd, ?_, ?_, ?_, hmom, hkappa, hchi, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp only [f]; ring
    rw [hzero]; exact convexOn_const 0 convex_univ
  · change IsLocalHessianCubicBounded f 0
    rw [hf_quad]; exact isLocalHessianCubicBounded_quadratic Matrix.PosDef.one.posSemidef 0 0
  · exact fun x ↦ ⟨by simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; exact mul_nonneg (by norm_num) (sq_nonneg _), hhess x, hd_eq x⟩
  · let η : ℕ → ℝ := fun t ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t
    let c_seq : ℕ → ℝ := Nat.rec 1 fun t ct ↦ (1 - η t) * ct
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c_seq t • e₀
    have hc_ge : ∀ t : ℕ, (1 / 2 : ℝ) + (1 / 2) * (1 / 2 : ℝ) ^ t ≤ c_seq t := fun t ↦ by
      induction t with
      | zero => change (1 / 2 : ℝ) + (1 / 2) * 1 ≤ 1; norm_num
      | succ k ih =>
        change (1 / 2 : ℝ) + (1 / 2) * (1 / 2 : ℝ) ^ (k + 1) ≤ (1 - η k) * c_seq k
        have hr_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h1η_nonneg : 0 ≤ 1 - η k := by change 0 ≤ 1 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k; nlinarith
        have hmul := mul_le_mul_of_nonneg_left ih h1η_nonneg
        have hsq_le : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
        dsimp only [η] at hmul ⊢; rw [pow_succ]; nlinarith
    refine ⟨x, η, fun t ↦ ⟨by dsimp only [η]; positivity, ?_, ?_⟩, ?_⟩
    · rw [hchi, hkappa, le_min_iff]
      have hη_le : η t ≤ 1 / 2 := by
        have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        change (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 / 2; linarith
      refine ⟨hη_le.trans ?_, hη_le.trans (by norm_num)⟩
      simp only [mul_zero, sub_zero, add_zero, one_mul, zero_div, zero_mul, Real.sqrt_zero]
      exact hgold_inv.le
    · change c_seq (t + 1) • e₀ = scaledSgdStep (c_seq t • e₀) (η t) P (gradient f (c_seq t • e₀))
      rw [hgrad, scaledSgdStep_def]; simp only [P, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp]
      change ((1 - η t) * c_seq t) • e₀ = c_seq t • e₀ - η t • (c_seq t • e₀)
      rw [smul_smul, ← sub_smul, sub_mul, one_mul]
    · rintro ⟨C, hC⟩
      let T : ℕ := Nat.ceil (2 * max C 0) + 1; have hT_ne : NeZero T := ⟨Nat.succ_ne_zero _⟩
      have hbound := @hC T hT_ne
      have hinf_ge : (1 / 4 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun t : Fin T ↦ precondDualNorm P (gradient f (x t)) ^ 2) := by
        rw [Finset.le_inf'_iff]; intro t _; rw [precondDualNorm_one, hgrad]
        have he0 : ‖e₀‖ = 1 := by simp [e₀]
        have hct : (1 / 2 : ℝ) ≤ c_seq t := by
          have := hc_ge t; linarith [show (0 : ℝ) ≤ (1 / 2) * (1 / 2 : ℝ) ^ (t : ℕ) by positivity]
        rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]; nlinarith
      have hfx0 : f (x 0) - f 0 = 1 / 2 := by
        have hx0 : x 0 = e₀ := by simp [x, c_seq]
        rw [hx0]; simp [f, e₀]
      rw [hfx0] at hbound
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hT_gt : 2 * C < (T : ℝ) := by
        have hceil : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
        have hcast : (T : ℝ) = (Nat.ceil (2 * max C 0) : ℝ) + 1 := by push_cast [T]; ring
        linarith [le_max_left C 0]
      have hdiv_lt : C * (1 / 2) / (T : ℝ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hT_pos (by norm_num)]; linarith
      linarith
  · let μ : Measure (Fin 4) := ((4 : ENNReal)⁻¹) • Measure.count
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
    let g₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![0, 0, (2 : ℝ) • e₀, (-2 : ℝ) • e₀]
    refine ⟨μ, hprob, g₀, 1 / 2, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro ω; rw [hchi, hkappa, le_min_iff]; refine ⟨?_, by norm_num⟩
      simp only [mul_zero, sub_zero, add_zero, one_mul, zero_div, zero_mul, Real.sqrt_zero]
      exact hgold_inv.le
    · rw [hgrad 0, integral_smul_measure, integral_count, Fin.sum_univ_four]
      have hsum0 : g₀ 0 + g₀ 1 + g₀ 2 + g₀ 3 = 0 := by
        simp only [g₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (0 : EuclideanSpace ℝ (Fin 2)) + 0 + (2 : ℝ) • e₀ + (-2 : ℝ) • e₀ = 0
        rw [zero_add, zero_add, ← add_smul]; norm_num
      rw [hsum0, smul_zero]
    · have hset : {ω : Fin 4 | g₀ ω = gradient f 0} = ({0, 1} : Finset (Fin 4)) := by
        rw [hgrad 0]; ext ω; fin_cases ω
        · simp [g₀]
        · simp [g₀]
        · refine iff_of_false (fun h0 ↦ ?_) (by decide)
          have hv := congr_fun (congrArg WithLp.ofLp h0) 0; simp [g₀, e₀] at hv
        · refine iff_of_false (fun h0 ↦ ?_) (by decide)
          have hv := congr_fun (congrArg WithLp.ofLp h0) 0; simp [g₀, e₀] at hv
      rw [hset, Measure.real_def, smul_apply, Measure.count_apply_finset]
      have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      rw [hcard]; simp [ENNReal.toReal_mul]; norm_num
    · intro C
      rw [sub_self, mul_zero, zero_div, integral_smul_measure, integral_count, Fin.sum_univ_four]
      have htoReal : ((4 : ENNReal)⁻¹).toReal = 1 / 4 := by simp
      rw [smul_eq_mul, htoReal]; have he0 : ‖e₀‖ = 1 := by simp [e₀]
      have hv0 : precondDualNorm P (gradient f (scaledSgdStep 0 (1 / 2) P (g₀ 0))) ^ 2 = 0 := by
        simp [g₀, hgrad, scaledSgdStep_def, P]
      have hv1 : precondDualNorm P (gradient f (scaledSgdStep 0 (1 / 2) P (g₀ 1))) ^ 2 = 0 := by
        simp [g₀, hgrad, scaledSgdStep_def, P]
      have hv2 : precondDualNorm P (gradient f (scaledSgdStep 0 (1 / 2) P (g₀ 2))) ^ 2 = 1 := by
        rw [precondDualNorm_one, hgrad, scaledSgdStep_def]
        change ‖(0 : EuclideanSpace ℝ (Fin 2)) -
          (1 / 2 : ℝ) • WithLp.toLp 2 (P⁻¹ *ᵥ ((2 : ℝ) • e₀).ofLp)‖ ^ 2 = 1
        simp only [P, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, zero_sub, norm_neg,
          smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 * 2), he0]
        norm_num
      have hv3 : precondDualNorm P (gradient f (scaledSgdStep 0 (1 / 2) P (g₀ 3))) ^ 2 = 1 := by
        rw [precondDualNorm_one, hgrad, scaledSgdStep_def]
        change ‖(0 : EuclideanSpace ℝ (Fin 2)) -
          (1 / 2 : ℝ) • WithLp.toLp 2 (P⁻¹ *ᵥ ((-2 : ℝ) • e₀).ofLp)‖ ^ 2 = 1
        simp only [P, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, zero_sub, norm_neg,
          smul_smul, norm_smul, Real.norm_eq_abs, he0]; norm_num
      rw [hv0, hv1, hv2, hv3]; norm_num

section RepairedConvOnestep

/-- **Exact-gradient one-step decrease** derived directly from
`scaledSgdStep_le_descent_lemma` and
`cubic_reduction_factor_nonpos_of_eta_le`. -/
theorem scaledSgdStep_le_of_exact_gradient_step {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) (hσ : 0 ≤ σ) (hη0 : 0 ≤ η_t)
    {x_t : EuclideanSpace ℝ (Fin n)}
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag))
    (hη_hi :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      η_t ≤ (1 - β_t * χ_t) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 3 * precondDualNorm P_t (gradient f x_t))))) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t
    f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
      f x_t - (η_t / 2) * precondDualNorm P_t (gradient f x_t) ^ 2 := by
  dsimp only at hη_hi ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  let g_norm := precondDualNorm P_t (gradient f x_t)
  have hdesc := scaledSgdStep_le_descent_lemma hcd hcub hM' hp hd hβ0 hβ1
    zero_le_one le_rfl (by linarith : 0 ≤ 1 + σ) hη0 (gradient f x_t) hH_d
  dsimp only at hdesc
  have hzero : gradient f x_t - gradient f x_t = 0 := sub_self _
  rw [hzero, precondDualNorm_zero, zero_pow (by omega), mul_zero, add_zero] at hdesc
  have hchi_lt : χ_t < 1 := precondChi_lt_one
    (fun i ↦ by simpa [P_prev] using hp i) (fun i ↦ by simpa [d_t] using hd i)
  have hr0 : 0 ≤ β_t * χ_t := mul_nonneg hβ0 (precondChi_nonneg P_prev d_t)
  have hr1 : β_t * χ_t < 1 := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · simp
    · exact (mul_lt_mul_of_pos_left hchi_lt hβ_pos).trans_le (by linarith)
  have h1r_pos : 0 < 1 - β_t * χ_t := sub_pos.mpr hr1
  have h1σ_pos : 0 < 1 + σ := by linarith
  let c : ℝ := (1 + σ) / (1 - β_t * χ_t)
  have hc_pos : 0 < c := div_pos h1σ_pos h1r_pos
  have hsqrt_c_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
  have hsqrt_inv : √((1 - β_t * χ_t) / (1 + σ)) = 1 / √c := by
    rw [show (1 - β_t * χ_t) / (1 + σ) = 1 / c by
        dsimp only [c]; field_simp [h1r_pos.ne', h1σ_pos.ne'],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqrt_cub : √c ^ 3 = c ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hc_pos.le]
    norm_num
  have hc_sq : c ^ 2 = √c ^ 4 := by
    calc c ^ 2 = (√c ^ 2) ^ 2 := by rw [Real.sq_sqrt hc_pos.le]
      _ = √c ^ 4 := by ring
  let A : ℝ := (M' / 3) * √((1 - β_t * χ_t) / (1 + σ))
  let x : ℝ := η_t * (1 + σ) / (1 - β_t * χ_t)
  have hcub_rewrite : (η_t / 2) * (x ^ 2 + x - 1) * g_norm ^ 2 +
      (M' * η_t ^ 3 / 6) * c ^ (3 / 2 : ℝ) * g_norm ^ 3 =
      (η_t / 2) * ((1 + A * g_norm) * x ^ 2 + x - 1) * g_norm ^ 2 := by
    have hx_eq : x = η_t * c := by dsimp only [x, c]; ring
    have hA_eq : A = (M' / 3) * (1 / √c) := by dsimp only [A]; rw [hsqrt_inv]
    rw [hx_eq, hA_eq, ← hsqrt_cub]
    have hc2_div : (1 / √c) * c ^ 2 = √c ^ 3 := by
      rw [hc_sq]; field_simp [hsqrt_c_pos.ne']
    calc (η_t / 2) * ((η_t * c) ^ 2 + η_t * c - 1) * g_norm ^ 2 +
          (M' * η_t ^ 3 / 6) * √c ^ 3 * g_norm ^ 3
        = (η_t / 2) * ((η_t * c) ^ 2 + η_t * c - 1) * g_norm ^ 2 +
          (M' * η_t ^ 3 / 6) * ((1 / √c) * c ^ 2) * g_norm ^ 3 := by rw [hc2_div]
      _ = (η_t / 2) * ((1 + M' / 3 * (1 / √c) * g_norm) * (η_t * c) ^ 2 + η_t * c - 1) *
          g_norm ^ 2 := by ring
  have hred := cubic_reduction_factor_nonpos_of_eta_le hM'
    (precondDualNorm_nonneg P_t (gradient f x_t)) hσ hr0 hr1 hη0 hη_hi
  have hnonpos : (η_t / 2) * ((1 + A * g_norm) * x ^ 2 + x - 1) * g_norm ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hred)
      (sq_nonneg g_norm)
  change f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤ f x_t - (η_t / 2) * g_norm ^ 2
  have hdesc' : f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
      f x_t - (η_t / 2) * g_norm ^ 2 +
        ((η_t / 2) * (x ^ 2 + x - 1) * g_norm ^ 2 +
          (M' * η_t ^ 3 / 6) * c ^ (3 / 2 : ℝ) * g_norm ^ 3) := by
    dsimp only [x, c, g_norm]; linarith
  linarith [hcub_rewrite]

private lemma inf_le_div_sum_of_step_decrease {T : ℕ} [NeZero T]
    {V η G : ℕ → ℝ} {c V_low : ℝ} (hc : 0 < c) (hlow : V_low ≤ V T)
    (hη : ∀ t : Fin T, 0 < η t) (hstep : ∀ t : ℕ, t < T → V (t + 1) ≤ V t - c * η t * G t) :
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦ G t) ≤
      ((1 / c) * (V 0 - V_low)) / ∑ t : Fin T, η t := by
  have htel : ∀ k : ℕ, k ≤ T → c * (∑ t ∈ Finset.range k, η t * G t) ≤ V 0 - V k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ, mul_add]
      linarith [ih (Nat.le_of_succ_le hm), hstep m hm]
  have hsum_range : ∑ t : Fin T, η t * G t = ∑ t ∈ Finset.range T, η t * G t :=
    Fin.sum_univ_eq_sum_range (fun t ↦ η t * G t) T
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦ G t)
  have hm_sum : (∑ t : Fin T, η t) * m ≤ ∑ t : Fin T, η t * G t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (fun s : Fin T ↦ G s) (Finset.mem_univ t))
        (hη t).le
  have hsum_pos : 0 < ∑ t : Fin T, η t := Finset.sum_pos (fun t _ ↦ hη t) Finset.univ_nonempty
  rw [le_div_iff₀ hsum_pos, mul_comm m _]
  have h1 : c * ((∑ t : Fin T, η t) * m) ≤ V 0 - V_low := by
    calc c * ((∑ t : Fin T, η t) * m) ≤ c * (∑ t : Fin T, η t * G t) :=
          mul_le_mul_of_nonneg_left hm_sum hc.le
      _ ≤ V 0 - V T := by rw [hsum_range]; exact htel T le_rfl
      _ ≤ V 0 - V_low := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hc.le)
  rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at h2

/-- **Repaired exact-gradient synthesis theorem (`\label{conv_onestep}` deterministic rate)**:
under the hypotheses of the Descent Lemma at each step `t < T` (`T ≠ 0`) with exact gradients
`g_t = gradient f (x t)` and positive step sizes bounded above by the repaired golden-ratio step
threshold, if `∀ y, f x_star ≤ f y`, then
`min_{t < T} precondDualNorm (P t) (gradient f (x t)) ^ 2 ≤ 2 * (f (x 0) - f x_star) / ∑ t, η t`.
-/
theorem inf_precondDualNorm_gradient_sq_le_of_exact_gradient
    {n T : ℕ} [NeZero n] [NeZero T]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ y, f x_star ≤ f y) {p_prev d_diag : ℕ → Fin n → ℝ} {β η : ℕ → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hp : ∀ t < T, ∀ i, 0 < p_prev t i) (hd : ∀ t < T, ∀ i, 0 < d_diag t i)
    (hβ : ∀ t < T, 0 ≤ β t ∧ β t ≤ 1)
    (hH_d : ∀ t < T, LoewnerLE (hessianMatrix f (x t)) ((1 + σ) • Matrix.diagonal
      (d_diag t)))
    (hη_pos : ∀ t : Fin T, 0 < η t)
    (hη_hi : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      let P_t := momentumPrecondStep (β t) P_prev d_t
      η t ≤ (1 - β t * precondChi P_prev d_t) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 3 * precondDualNorm P_t (gradient f (x t))))))
    (hstep : ∀ t < T, x (t + 1) = scaledSgdStep (x t) (η t)
      (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)))
      (gradient f (x t))) :
    let P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
      momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)) ^ 2) ≤
        2 * (f (x 0) - f x_star) / ∑ t : Fin T, η t := by
  dsimp only
  let P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
  have htel := inf_le_div_sum_of_step_decrease
    (V := fun t ↦ f (x t)) (η := η) (G := fun t ↦ precondDualNorm (P t) (gradient f (x t)) ^ 2)
    (c := 1 / 2) (V_low := f x_star) (by norm_num) (hx_star (x T)) hη_pos fun t ht ↦ by
      rw [hstep t ht]
      have h1 := scaledSgdStep_le_of_exact_gradient_step hcd hcub hM' (hp t ht) (hd t ht)
        (hβ t ht).1 (hβ t ht).2 hσ (hη_pos ⟨t, ht⟩).le (hH_d t ht) (hη_hi t ht)
      dsimp only at h1; linarith
  simpa only [one_div_one_div] using htel

/-- **$O(1 / T)$ corollary under a uniform positive step-size floor `0 < η_min ≤ η t`**. -/
theorem inf_precondDualNorm_gradient_sq_le_div_card
    {n T : ℕ} [NeZero n] [NeZero T]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ y, f x_star ≤ f y) {p_prev d_diag : ℕ → Fin n → ℝ} {β η : ℕ → ℝ} {σ η_min : ℝ}
    (hσ : 0 ≤ σ) (hη_min_pos : 0 < η_min)
    (hp : ∀ t < T, ∀ i, 0 < p_prev t i) (hd : ∀ t < T, ∀ i, 0 < d_diag t i)
    (hβ : ∀ t < T, 0 ≤ β t ∧ β t ≤ 1)
    (hH_d : ∀ t < T, LoewnerLE (hessianMatrix f (x t)) ((1 + σ) • Matrix.diagonal
      (d_diag t)))
    (hη_lo : ∀ t : Fin T, η_min ≤ η t)
    (hη_hi : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      let P_t := momentumPrecondStep (β t) P_prev d_t
      η t ≤ (1 - β t * precondChi P_prev d_t) /
        ((1 + σ) * (Real.goldenRatio + √(M' / 3 * precondDualNorm P_t (gradient f (x t))))))
    (hstep : ∀ t < T, x (t + 1) = scaledSgdStep (x t) (η t)
      (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)))
      (gradient f (x t))) :
    let P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
      momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)) ^ 2) ≤
        (2 / η_min) * ((f (x 0) - f x_star) / (T : ℝ)) := by
  dsimp only
  have hbase := inf_precondDualNorm_gradient_sq_le_of_exact_gradient hcd hcub hM' hx_star hσ hp hd
    hβ hH_d (fun t ↦ hη_min_pos.trans_le (hη_lo t)) hη_hi hstep
  dsimp only at hbase
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hsum_ge : (T : ℝ) * η_min ≤ ∑ t : Fin T, η t := by
    calc (T : ℝ) * η_min = ∑ _ : Fin T, η_min := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ t : Fin T, η t := Finset.sum_le_sum fun t _ ↦ hη_lo t
  have hnum_nonneg : 0 ≤ 2 * (f (x 0) - f x_star) := by linarith [hx_star (x 0)]
  calc Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin T ↦ precondDualNorm
          (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)))
          (gradient f (x t)) ^ 2)
      ≤ 2 * (f (x 0) - f x_star) / ∑ t : Fin T, η t := hbase
    _ ≤ 2 * (f (x 0) - f x_star) / ((T : ℝ) * η_min) :=
        div_le_div_of_nonneg_left hnum_nonneg (mul_pos hT_pos hη_min_pos) hsum_ge
    _ = (2 / η_min) * ((f (x 0) - f x_star) / (T : ℝ)) := by
        field_simp [hT_pos.ne', hη_min_pos.ne']

/-- **Callback-free stochastic one-step synthesis theorem** (`short_sections/synthesis.tex`,
lines 14–18; `short_sections/omitted_proofs.tex`, lines 136–160): under
the Descent Lemma hypotheses and repaired golden-ratio step bound on `(Ω, μ)`, `min_{t < T} ∫ ω,
‖∇f(x_t(ω))‖_{P_t(ω)}^{*2} ∂μ ≤ (2 * (∫ ω, f(x_0(ω)) ∂μ - f(x_*)) + ∑ t, η_t * ∫ ω,
‖g_t(ω) - ∇f(x_t(ω))‖_{P_t(ω)}^{*2} ∂μ) / ∑ t, η_t`. -/
theorem inf_integral_precondDualNorm_gradient_sq_le_of_stochastic_step
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n T : ℕ} [NeZero n] [NeZero T] {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f)
    {M' σ : ℝ} (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M') (hσ : 0 ≤ σ)
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ y, f x_star ≤ f y) {p_prev d_diag : ℕ → Ω → Fin n → ℝ} {β η : ℕ → ℝ}
    (hp : ∀ t < T, ∀ ω i, 0 < p_prev t ω i) (hd : ∀ t < T, ∀ ω i, 0 < d_diag t ω i)
    (hβ : ∀ t < T, 0 ≤ β t ∧ β t ≤ 1) (hη_pos : ∀ t : Fin T, 0 < η t)
    (hH_d : ∀ t < T, ∀ ω,
      LoewnerLE (hessianMatrix f (x t ω)) ((1 + σ) • Matrix.diagonal (d_diag t ω)))
    (hη_hi : ∀ t < T, ∀ ω,
      let P_prev := Matrix.diagonal (p_prev t ω); let d_t := Matrix.diagonal (d_diag t ω)
      η t ≤ (1 - β t * precondChi P_prev d_t) / ((1 + σ) * (Real.goldenRatio +
        √(M' / 3 * precondDualNorm (momentumPrecondStep (β t) P_prev d_t) (g t ω)))))
    (hstep : ∀ t < T, ∀ ω, x (t + 1) ω = scaledSgdStep (x t ω) (η t)
      (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t ω)) (Matrix.diagonal (d_diag t ω)))
      (g t ω))
    (hint_f : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hint_grad : ∀ t < T, Integrable (fun ω ↦ precondDualNorm (momentumPrecondStep (β t)
      (Matrix.diagonal (p_prev t ω)) (Matrix.diagonal (d_diag t ω))) (gradient f (x t ω)) ^ 2) μ)
    (hint_var : ∀ t < T, Integrable (fun ω ↦ precondDualNorm (momentumPrecondStep (β t)
      (Matrix.diagonal (p_prev t ω)) (Matrix.diagonal (d_diag t ω)))
      (g t ω - gradient f (x t ω)) ^ 2) μ) :
    let P := fun t ω ↦
      momentumPrecondStep (β t) (Matrix.diagonal (p_prev t ω)) (Matrix.diagonal (d_diag t ω))
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ ∫ ω, precondDualNorm (P t ω) (gradient f (x t ω)) ^ 2 ∂μ) ≤ (2 *
        ((∫ ω, f (x 0 ω) ∂μ) - f x_star) + ∑ t : Fin T, η t * ∫ ω,
          precondDualNorm (P t ω) (g t ω - gradient f (x t ω)) ^ 2 ∂μ) / ∑ t : Fin T, η t := by
  dsimp only; let P := fun t ω ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t ω)) (Matrix.diagonal (d_diag t ω))
  let S : ℕ → ℝ := fun t ↦ ∫ ω, precondDualNorm (P t ω) (g t ω - gradient f (x t ω)) ^ 2 ∂μ
  have hFT : f x_star ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa [integral_const, probReal_univ] using
      integral_mono (integrable_const (f x_star)) (hint_f T le_rfl) fun ω ↦ hx_star (x T ω)
  have hpt : ∀ t < T, ∀ ω, f (x (t + 1) ω) ≤ (f (x t ω) -
      (η t / 2) * precondDualNorm (P t ω) (gradient f (x t ω)) ^ 2) +
      (η t / 2) * precondDualNorm (P t ω) (g t ω - gradient f (x t ω)) ^ 2 := fun t ht ω ↦ by
    have hη0 : 0 ≤ η t := (hη_pos ⟨t, ht⟩).le
    let P_prev := Matrix.diagonal (p_prev t ω); let d_t := Matrix.diagonal (d_diag t ω)
    let χ_t := precondChi P_prev d_t; let gn := precondDualNorm (P t ω) (g t ω)
    have hsh := scaledSgdStep_le_sharp_descent hcd hcub hM' (hp t ht ω) (hd t ht ω)
      (hβ t ht).1 (hβ t ht).2 (by linarith : 0 ≤ 1 + σ) hη0 (g t ω) (hH_d t ht ω)
    dsimp only at hsh; rw [hstep t ht ω]
    have hchi_lt : χ_t < 1 := precondChi_lt_one
      (fun i ↦ by simpa [P_prev] using hp t ht ω i) (fun i ↦ by simpa [d_t] using hd t ht ω i)
    have hr0 : 0 ≤ β t * χ_t := mul_nonneg (hβ t ht).1 (precondChi_nonneg P_prev d_t)
    have hr1 : β t * χ_t < 1 := by nlinarith [(hβ t ht).2, precondChi_nonneg P_prev d_t]
    let c : ℝ := (1 + σ) / (1 - β t * χ_t)
    have hc : 0 < c := div_pos (by linarith) (sub_pos.mpr hr1)
    have hc_cub : √((1 - β t * χ_t) / (1 + σ)) * c ^ 2 = c ^ (3 / 2 : ℝ) := by
      rw [show (1 - β t * χ_t) / (1 + σ) = c⁻¹ from (inv_div _ _).symm, Real.sqrt_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, ← Real.rpow_natCast c 2, ← Real.rpow_add hc]
      norm_num
    have hred := cubic_reduction_factor_nonpos_of_eta_le hM' (precondDualNorm_nonneg _ _) hσ hr0
      hr1 hη0 (hη_hi t ht ω)
    dsimp only at hred
    have hnp := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η t / 2) hred) (sq_nonneg gn)
    have hcx : η t * (1 + σ) / (1 - β t * χ_t) = η t * c := by dsimp only [c]; ring
    have hid : (η t / 2) * ((1 + (M' / 3) * √((1 - β t * χ_t) / (1 + σ)) * gn) *
        (η t * c) ^ 2 + η t * c - 1) * gn ^ 2 - ((η t / 2) * (η t * c - 1) * gn ^ 2 +
        (M' * η t ^ 3 / 6) * (√((1 - β t * χ_t) / (1 + σ)) * c ^ 2) * gn ^ 3) =
        (η t / 2) * (η t * c) ^ 2 * gn ^ 2 := by ring
    have hex : 0 ≤ (η t / 2) * (η t * (1 + σ) / (1 - β t * χ_t)) ^ 2 * gn ^ 2 := by positivity
    rw [hc_cub, ← hcx] at hid; dsimp only [P, P_prev, d_t, χ_t, c, gn] at hnp hid hex ⊢; linarith
  have htel := inf_le_div_sum_of_step_decrease
    (V := fun k ↦ (∫ ω, f (x k ω) ∂μ) - (1 / 2) * ∑ j ∈ Finset.range k, η j * S j) (η := η)
    (G := fun t ↦ ∫ ω, precondDualNorm (P t ω) (gradient f (x t ω)) ^ 2 ∂μ)
    (c := 1 / 2) (V_low := f x_star - (1 / 2) * ∑ t : Fin T, η t * S t) (by norm_num)
    (by linarith [Fin.sum_univ_eq_sum_range (fun j ↦ η j * S j) T]) hη_pos fun t ht ↦ by
      have hi1 : Integrable (fun ω ↦ f (x t ω) -
          (η t / 2) * precondDualNorm (P t ω) (gradient f (x t ω)) ^ 2) μ :=
        (hint_f t ht.le).sub ((hint_grad t ht).const_mul (η t / 2))
      have hm := integral_mono (hint_f (t + 1) ht)
        (hi1.add ((hint_var t ht).const_mul (η t / 2)) : Integrable (fun ω ↦ (_ - _) + _) μ)
        (hpt t ht)
      rw [integral_add hi1 ((hint_var t ht).const_mul (η t / 2)),
        integral_sub (hint_f t ht.le) ((hint_grad t ht).const_mul (η t / 2)),
        integral_const_mul, integral_const_mul] at hm
      rw [Finset.sum_range_succ]; dsimp only [S] at hm ⊢; linarith
  exact htel.trans_eq (by rw [Finset.sum_range_zero]; ring)
end RepairedConvOnestep

end CubicReductionAndSynthesis

/-! ### Non-Degenerate Anisotropic `Fin 2` Witness -/

section AnisotropicWitness

private noncomputable def euclidCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma euclidCoord_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    euclidCoord i x = x.ofLp i := by
  simp [euclidCoord, EuclideanSpace.inner_single_left]

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hc := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hc
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  have htrig : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by linarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma planar_quad_and_trig_derivs {φ₀ φ₀' φ₀'' : ℝ → ℝ} (c : ℝ)
    (hf_deriv1 : ∀ t, HasDerivAt φ₀ (φ₀' t) t) (hf_deriv2 : ∀ t, HasDerivAt φ₀' (φ₀'' t) t) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      φ₀ (euclidCoord (0 : Fin 2) y) + c * (euclidCoord (1 : Fin 2) y) ^ 2 +
        ((1 / 20 : ℝ) * euclidCoord (0 : Fin 2) y) * euclidCoord (1 : Fin 2) y
    ∀ y : EuclideanSpace ℝ (Fin 2), hessianMatrix f y = Matrix.of fun i j ↦
      if i = 0 then if j = 0 then φ₀'' (y.ofLp 0) else (1 / 20 : ℝ)
      else if j = 0 then (1 / 20 : ℝ) else 2 * c := by
  intro f y
  have hf1 : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt f
      ((φ₀' (euclidCoord (0 : Fin 2) z) + (1 / 20 : ℝ) * euclidCoord (1 : Fin 2) z) •
          euclidCoord (0 : Fin 2) +
        (2 * c * euclidCoord (1 : Fin 2) z + (1 / 20 : ℝ) * euclidCoord (0 : Fin 2) z) •
          euclidCoord (1 : Fin 2)) z := fun z ↦ by
    have ht₀ := (hf_deriv1 (euclidCoord (0 : Fin 2) z)).comp_hasFDerivAt z
      (euclidCoord (0 : Fin 2)).hasFDerivAt
    have ht₁ : HasFDerivAt (fun w ↦ c * (euclidCoord (1 : Fin 2) w) ^ 2)
        ((2 * c * euclidCoord (1 : Fin 2) z) • euclidCoord (1 : Fin 2)) z := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * euclidCoord (1 : Fin 2) z)
          (euclidCoord (1 : Fin 2) z) := hasDerivAt_pow 2 (euclidCoord (1 : Fin 2) z)
        |> fun h ↦ by simpa [Nat.cast_ofNat] using h
      have hcomp := (hsq.comp_hasFDerivAt z (euclidCoord (1 : Fin 2)).hasFDerivAt).const_mul c
      refine hcomp.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hbil := ((euclidCoord (0 : Fin 2)).hasFDerivAt.const_mul (1 / 20 : ℝ)).mul
      (euclidCoord (1 : Fin 2)).hasFDerivAt (x := z)
    refine ((ht₀.add ht₁).add hbil).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hf_eq : fderiv ℝ f = fun z ↦
      (φ₀' (euclidCoord (0 : Fin 2) z) + (1 / 20 : ℝ) * euclidCoord (1 : Fin 2) z) •
          euclidCoord (0 : Fin 2) +
        (2 * c * euclidCoord (1 : Fin 2) z + (1 / 20 : ℝ) * euclidCoord (0 : Fin 2) z) •
          euclidCoord (1 : Fin 2) := funext fun z ↦ (hf1 z).fderiv
  have hc₀ : HasFDerivAt
      (fun z ↦ φ₀' (euclidCoord (0 : Fin 2) z) + (1 / 20 : ℝ) * euclidCoord (1 : Fin 2) z)
      (φ₀'' (euclidCoord (0 : Fin 2) y) • euclidCoord (0 : Fin 2) +
        (1 / 20 : ℝ) • euclidCoord (1 : Fin 2)) y :=
    ((hf_deriv2 (euclidCoord (0 : Fin 2) y)).comp_hasFDerivAt y
      (euclidCoord (0 : Fin 2)).hasFDerivAt).add
      ((euclidCoord (1 : Fin 2)).hasFDerivAt.const_mul (1 / 20 : ℝ))
  have hc₁ : HasFDerivAt
      (fun z ↦ 2 * c * euclidCoord (1 : Fin 2) z + (1 / 20 : ℝ) * euclidCoord (0 : Fin 2) z)
      ((2 * c) • euclidCoord (1 : Fin 2) + (1 / 20 : ℝ) • euclidCoord (0 : Fin 2)) y :=
    ((euclidCoord (1 : Fin 2)).hasFDerivAt.const_mul (2 * c)).add
      ((euclidCoord (0 : Fin 2)).hasFDerivAt.const_mul (1 / 20 : ℝ))
  have hfd2 : HasFDerivAt (fderiv ℝ f)
      ((φ₀'' (euclidCoord (0 : Fin 2) y) • euclidCoord (0 : Fin 2) +
          (1 / 20 : ℝ) • euclidCoord (1 : Fin 2)).smulRight (euclidCoord (0 : Fin 2)) +
        ((2 * c) • euclidCoord (1 : Fin 2) + (1 / 20 : ℝ) •
          euclidCoord (0 : Fin 2)).smulRight (euclidCoord (1 : Fin 2))) y := by
    rw [hf_eq]
    exact (hc₀.smul_const (euclidCoord (0 : Fin 2))).add (hc₁.smul_const (euclidCoord (1 : Fin 2)))
  ext i j; rw [hessianMatrix_apply, iteratedFDeriv_two_apply, hfd2.fderiv, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [euclidCoord, EuclideanSpace.inner_single_left]

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the smooth
non-quadratic anisotropic objective $f(x) = \frac{3}{8} x_0^2 + \frac{1}{8} \cos(x_0) + x_1^2 +
\frac{1}{20} x_0 x_1$ has non-diagonal, non-constant, non-isotropic Hessian bounded below by
$\frac{1}{2} I$, satisfies `HasLipschitzIteratedDeriv f 2 (1 / 8)` and
`IsLocalHessianCubicBounded f M'` with `M' > 0`, and admits an explicit multi-step momentum-scaled
trajectory simultaneously instantiating `scaledSgdStep_le_descent_lemma` and
`inf_precondDualNorm_gradient_sq_le_of_exact_gradient`. -/
theorem exists_anisotropic_oneStepDescent_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M' : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (p_prev d_diag : ℕ → Fin 2 → ℝ) (β η : ℕ → ℝ),
      let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
        momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
      ContDiff ℝ ⊤ f ∧ 0 < M' ∧ HasLipschitzIteratedDeriv f 2 (1 / 8) ∧
      IsLocalHessianCubicBounded f M' ∧
      (∀ y, LoewnerLE ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hessianMatrix f y) ∧
        hessianMatrix f y ≠ hessianDiag f y ∧
        hessianDiag f y 0 0 ≠ hessianDiag f y 1 1 ∧ f 0 ≤ f y) ∧
      (∃ y z, hessianDiag f y ≠ hessianDiag f z) ∧ f 0 < f (x 0) ∧
      (∀ t < 3,
        let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
        let P_t := P t; let κ_t := precondKappa P_prev d_t; let χ_t := precondChi P_prev d_t
        0 < η t ∧ x (t + 1) = scaledSgdStep (x t) (η t) P_t (gradient f (x t)) ∧
        f (x (t + 1)) ≤ f (x t) - (η t / 2) * precondDualNorm P_t (gradient f (x t)) ^ 2 +
          (η t / 2) * ((η t * (1 + 1 / 10) / (1 - β t * χ_t)) ^ 2 +
            η t * (1 + 1 / 10) / (1 - β t * χ_t) - 1) *
            precondDualNorm P_t (gradient f (x t)) ^ 2 +
          (η t / 2) * (1 + (1 - β (t + 1)) * β t / (1 / κ_t + β t * β (t + 1))) *
            precondDualNorm P_t (gradient f (x t) - gradient f (x t)) ^ 2 +
          (M' * η t ^ 3 / 6) * ((1 + 1 / 10) / (1 - β t * χ_t)) ^ (3 / 2 : ℝ) *
            precondDualNorm P_t (gradient f (x t)) ^ 3) ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin 3 ↦ precondDualNorm (P t) (gradient f (x t)) ^ 2) ≤
          2 * (f (x 0) - f 0) / ∑ t : Fin 3, η t := by
  let φ₀ : ℝ → ℝ := fun t ↦ (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * Real.cos t
  let φ₀' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * t - (1 / 8 : ℝ) * Real.sin t
  let φ₀'' : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos t
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    φ₀ (euclidCoord (0 : Fin 2) y) + 1 * (euclidCoord (1 : Fin 2) y) ^ 2 +
      ((1 / 20 : ℝ) * euclidCoord (0 : Fin 2) y) * euclidCoord (1 : Fin 2) y
  have hcd_top : ContDiff ℝ ⊤ f :=
    ((((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul Real.contDiff_cos)).comp (euclidCoord (0 : Fin 2)).contDiff).add
      (contDiff_const.mul ((euclidCoord (1 : Fin 2)).contDiff.pow 2))).add
      ((contDiff_const.mul (euclidCoord (0 : Fin 2)).contDiff).mul
        (euclidCoord (1 : Fin 2)).contDiff)
  have hcd2 : ContDiff ℝ 2 f := hcd_top.of_le (by simp)
  have hdφ₀ : ∀ t, HasDerivAt φ₀ (φ₀' t) t := fun t ↦ by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      convert hid.mul hid using 1
      · ext u; simp [sq]
      · ring
    convert (hsq.const_mul (3 / 8 : ℝ)).add ((Real.hasDerivAt_cos t).const_mul (1 / 8 : ℝ)) using 1
    dsimp only [φ₀']; ring
  have hddφ₀ : ∀ t, HasDerivAt φ₀' (φ₀'' t) t := fun t ↦ by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun u : ℝ ↦ (3 / 4 : ℝ) * u) (3 / 4) t := by
      simpa only [mul_one] using hid.const_mul (3 / 4 : ℝ)
    exact h1.sub ((Real.hasDerivAt_sin t).const_mul (1 / 8 : ℝ))
  have hhess_f : ∀ y : EuclideanSpace ℝ (Fin 2), hessianMatrix f y = Matrix.of fun i j ↦
      if i = 0 then if j = 0 then φ₀'' (y.ofLp 0) else (1 / 20 : ℝ)
      else if j = 0 then (1 / 20 : ℝ) else 2 := fun y ↦ by
    simpa only [mul_one] using planar_quad_and_trig_derivs 1 hdφ₀ hddφ₀ y
  let q_diag : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y i ↦
    if i = 0 then φ₀'' (y.ofLp 0) else 2
  have hq_lo : ∀ y i, (5 / 8 : ℝ) ≤ q_diag y i := fun y i ↦ by
    fin_cases i
    · change (5 / 8 : ℝ) ≤ (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos (y.ofLp 0)
      linarith [Real.cos_le_one (y.ofLp 0)]
    · change (5 / 8 : ℝ) ≤ 2; norm_num
  have hq_0_hi : ∀ y, q_diag y 0 ≤ 7 / 8 := fun y ↦ by
    change (3 / 4 : ℝ) - (1 / 8 : ℝ) * Real.cos (y.ofLp 0) ≤ 7 / 8
    linarith [Real.neg_one_le_cos (y.ofLp 0)]
  have hq_pos : ∀ y i, 0 < q_diag y i := fun y i ↦
    (by norm_num : (0 : ℝ) < 5 / 8).trans_le (hq_lo y i)
  have hd_eq : ∀ y, hessianDiag f y = Matrix.diagonal (q_diag y) := fun y ↦ by
    rw [hessianDiag_def, hhess_f y]; ext i j; fin_cases i <;> fin_cases j <;> simp [q_diag]
  have hlo_half : ∀ y, LoewnerLE ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (hessianMatrix f y) := fun y ↦ by
    rw [loewnerLE_iff_dotProduct_mulVec_le (Matrix.isSymm_one.smul (1 / 2))
      (isSymm_hessianMatrix hcd2.contDiffAt)]
    intro v; rw [hhess_f y, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    have hq0 : (5 / 8 : ℝ) ≤ φ₀'' (y.ofLp 0) := hq_lo y 0
    nlinarith [sq_nonneg (5 * v 0 + 2 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hsigma : ∀ y, LoewnerLE (hessianMatrix f y)
      ((1 + 1 / 10 : ℝ) • Matrix.diagonal (q_diag y)) := fun y ↦ by
    rw [loewnerLE_iff_dotProduct_mulVec_le (isSymm_hessianMatrix hcd2.contDiffAt)
      ((Matrix.isSymm_diagonal (q_diag y)).smul (1 + 1 / 10)),
      ← Matrix.diagonal_smul, hhess_f y]
    intro v
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h10, q_diag]
    have hq0 : (5 / 8 : ℝ) ≤ φ₀'' (y.ofLp 0) := hq_lo y 0
    nlinarith [sq_nonneg (5 * v 0 - 4 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hlip2 : HasLipschitzIteratedDeriv f 2 (1 / 8) := by
    refine ⟨by norm_num, fun y z h hh ↦ ?_⟩
    rw [← precondQuad_hessianMatrix_eq_iteratedDirectionalDeriv,
      ← precondQuad_hessianMatrix_eq_iteratedDirectionalDeriv,
      precondQuad_def, precondQuad_def, hhess_f y, hhess_f z]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    have hdiff : (h.ofLp 0 * (φ₀'' (y.ofLp 0) * h.ofLp 0 + 1 / 20 * h.ofLp 1) +
          h.ofLp 1 * (1 / 20 * h.ofLp 0 + 2 * h.ofLp 1)) -
        (h.ofLp 0 * (φ₀'' (z.ofLp 0) * h.ofLp 0 + 1 / 20 * h.ofLp 1) +
          h.ofLp 1 * (1 / 20 * h.ofLp 0 + 2 * h.ofLp 1)) =
        (1 / 8 : ℝ) * (Real.cos (z.ofLp 0) - Real.cos (y.ofLp 0)) * h.ofLp 0 ^ 2 := by
      dsimp only [φ₀'']; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_of_nonneg (sq_nonneg (h.ofLp 0))]
    have hcos : |Real.cos (z.ofLp 0) - Real.cos (y.ofLp 0)| ≤ ‖y - z‖ := by
      rw [abs_sub_comm]
      exact (Real.abs_cos_sub_cos_le (y.ofLp 0) (z.ofLp 0)).trans (PiLp.norm_apply_le (y - z) 0)
    have hh0_sq : h.ofLp 0 ^ 2 ≤ 1 := by
      have hh_sq : ‖h‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg h]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hh_sq
      nlinarith [sq_nonneg (h.ofLp 1)]
    nlinarith [norm_nonneg (y - z), sq_nonneg (h.ofLp 0)]
  let M' : ℝ := (1 / 8 : ℝ) / (1 / 2 : ℝ) ^ (3 / 2 : ℝ)
  have hM'_pos : 0 < M' := div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hcub : IsLocalHessianCubicBounded f M' :=
    isLocalHessianCubicBounded_of_hasLipschitzIteratedDeriv hcd2 hlip2 (by norm_num) hlo_half
  have hf_min : ∀ y : EuclideanSpace ℝ (Fin 2), f 0 ≤ f y := fun y ↦ by
    simp only [f, φ₀, euclidCoord_apply, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero]
    have hcos := one_sub_cos_le_half_sq (y.ofLp 0)
    nlinarith [sq_nonneg (5 * y.ofLp 0 + 2 * y.ofLp 1), sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
  let β : ℕ → ℝ := fun _ ↦ 1 / 2
  let stepRec : ℕ → EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) :=
    Nat.rec (EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ 1) fun _ state ↦
      let xt := state.1; let pt := state.2; let dt := q_diag xt
      let Pt := momentumPrecondStep (1 / 2) (Matrix.diagonal pt) (Matrix.diagonal dt)
      let χt := precondChi (Matrix.diagonal pt) (Matrix.diagonal dt)
      let ηt := (1 / 2 : ℝ) * ((1 - (1 / 2) * χt) /
        ((1 + 1 / 10) * (Real.goldenRatio + √(M' / 3 * precondDualNorm Pt (gradient f xt)))))
      (scaledSgdStep xt ηt Pt (gradient f xt), fun i ↦ Pt i i)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (stepRec t).1
  let p_prev : ℕ → Fin 2 → ℝ := fun t ↦ (stepRec t).2
  let d_diag : ℕ → Fin 2 → ℝ := fun t ↦ q_diag (x t)
  let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
  let η : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) * ((1 - β t *
    precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))) /
      ((1 + 1 / 10) *
        (Real.goldenRatio + √(M' / 3 * precondDualNorm (P t) (gradient f (x t))))))
  have hp_pos : ∀ t : ℕ, ∀ i : Fin 2, 0 < p_prev t i := fun t ↦ by
    induction t with
    | zero => intro _; exact one_pos
    | succ k ih =>
      intro i; change 0 < (momentumPrecondStep (1 / 2)
        (Matrix.diagonal (p_prev k)) (Matrix.diagonal (q_diag (x k)))) i i
      rw [momentumPrecondStep_diagonal, Matrix.diagonal_apply_eq]
      have hk := ih i; have hqk := hq_pos (x k) i; linarith
  have hη_pos_all : ∀ t : ℕ, 0 < η t := fun t ↦ by
    have hchi_lt := precondChi_lt_one
      (Pprev := Matrix.diagonal (p_prev t)) (d := Matrix.diagonal (d_diag t))
      (fun i ↦ by simpa using hp_pos t i) (fun i ↦ by simpa [d_diag] using hq_pos (x t) i)
    have hnum : 0 < 1 - β t *
        precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)) := by
      have hchi_nonneg := precondChi_nonneg
        (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
      change 0 < 1 - (1 / 2 : ℝ) * _; linarith
    have hden : 0 < (1 + 1 / 10 : ℝ) *
        (Real.goldenRatio + √(M' / 3 * precondDualNorm (P t) (gradient f (x t)))) :=
      mul_pos (by norm_num) (add_pos_of_pos_of_nonneg Real.goldenRatio_pos (Real.sqrt_nonneg _))
    exact mul_pos (by norm_num) (div_pos hnum hden)
  have hη_hi_all : ∀ t : ℕ, η t ≤
      (1 - β t * precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))) /
        ((1 + 1 / 10) *
          (Real.goldenRatio + √(M' / 3 * precondDualNorm (P t) (gradient f (x t))))) :=
    fun t ↦ by have hpos := hη_pos_all t; dsimp only [η] at hpos ⊢; linarith
  refine ⟨f, M', x, p_prev, d_diag, β, η, hcd_top, hM'_pos, hlip2, hcub, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; refine ⟨hlo_half y, fun heq ↦ ?_, ?_, hf_min y⟩
    · have h01 := congr_fun (congr_fun heq 0) 1; rw [hhess_f y, hd_eq y] at h01; simp at h01
    · rw [hd_eq y, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      have h0 := hq_0_hi y; have h1 : q_diag y 1 = 2 := rfl; linarith
  · refine ⟨0, EuclideanSpace.single 0 Real.pi, fun heq ↦ ?_⟩
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [hd_eq 0, hd_eq (EuclideanSpace.single 0 Real.pi), Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq] at h00
    change φ₀'' 0 = φ₀'' ((EuclideanSpace.single (0 : Fin 2) Real.pi).ofLp 0) at h00
    simp [φ₀''] at h00; linarith
  · have hx0 : x 0 = EuclideanSpace.single 0 (1 : ℝ) := rfl; rw [hx0]
    simp only [f, φ₀, euclidCoord_apply, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero,
      EuclideanSpace.single, PiLp.ofLp_single]
    have hcos1 : (-1 : ℝ) ≤ Real.cos 1 := Real.neg_one_le_cos 1; simp; linarith
  · intro t _; refine ⟨hη_pos_all t, rfl, ?_⟩
    exact scaledSgdStep_le_descent_lemma hcd2 hcub hM'_pos.le (hp_pos t) (hq_pos (x t))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hη_pos_all t).le (gradient f (x t)) (hsigma (x t))
  · exact inf_precondDualNorm_gradient_sq_le_of_exact_gradient (T := 3) hcd2 hcub hM'_pos.le
      hf_min (by norm_num) (fun t _ ↦ hp_pos t) (fun t _ ↦ hq_pos (x t))
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun t _ ↦ hsigma (x t))
      (fun t ↦ hη_pos_all t) (fun t _ ↦ hη_hi_all t) (fun _ _ ↦ rfl)
end AnisotropicWitness

end Papers.arxiv_2210_11869
