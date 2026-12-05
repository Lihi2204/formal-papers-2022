module

/- Source paper attribution (adapted work):
Keith Ball, "The functional equation for ζ", arXiv:2201.05822v1 (2022-01-15),
https://arxiv.org/abs/2201.05822v1.
Original paper copyright © 2022 Keith Ball (retained by the author under the license).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2201_05822.BallIntegral

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2201_05822.Lemma

/-!
# Analytic Continuation of $(s - 1)\zeta(s)$ and Riemann's Functional Equation

Formalization of Keith Ball's main Theorem in *The functional equation for $\zeta$*
(`arXiv:2201.05822v1`, 2022-01-15; `main.tex`, lines 80–101):

1. **Entire continuation of $(s - 1)\zeta(s)$**: extending
   `ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re` from $\{\mathrm{Re}(s) > 1\}$ to
   $\mathbb{C} \setminus \{1\}$ yields `ballIntegral_eq_sub_one_mul_zeta`,
   `ballIntegral_one` ($I(1) = 1$), `ballIntegral_zero` ($I(0) = \tfrac{1}{2}$), and
   `exists_entire_continuation_sub_one_mul_zeta`.
2. **Imaginary-axis shift for $\mathrm{Re}(s) < 0$**: sending the vertical contour abscissa
   $a = \varepsilon \to 0^+$ via dominated convergence, combining upper and lower half-axes,
   rescaling $t = 2\pi y$, and applying Ball's Lemma at $1 - s$ yields
   `ballIntegral_eq_functional_rhs_of_re_lt_zero`.
3. **Functional equation on $\mathbb{C}$**: analytic continuation across
   $\mathbb{C} \setminus \mathbb{N}$ establishes `ballIntegral_eq_functional_rhs` and
   `riemannZeta_eq_functional`, while punctured-limit theorems
   `tendsto_functional_rhs_eq_riemannZeta` (for $s_0 \neq 1$) and
   `tendsto_sub_one_mul_functional_rhs` (for all $s_0 \in \mathbb{C}$, including the simple pole at
   $s_0 = 1$) formalize the removable-singularity conventions at $s_0 \in \mathbb{N}$, alongside
   concrete specializations at $s = -1$ and the trivial zeros $s = -2(n + 1)$.

## Main declarations

- `Papers.arxiv_2201_05822.ballIntegral_eq_sub_one_mul_zeta`
- `Papers.arxiv_2201_05822.ballIntegral_one`, `Papers.arxiv_2201_05822.ballIntegral_zero`
- `Papers.arxiv_2201_05822.exists_entire_continuation_sub_one_mul_zeta`
- `Papers.arxiv_2201_05822.ballIntegral_eq_functional_rhs_of_re_lt_zero`
- `Papers.arxiv_2201_05822.ballIntegral_eq_functional_rhs`
- `Papers.arxiv_2201_05822.riemannZeta_eq_functional`
- `Papers.arxiv_2201_05822.tendsto_functional_rhs_eq_riemannZeta`
- `Papers.arxiv_2201_05822.tendsto_sub_one_mul_functional_rhs`
- `Papers.arxiv_2201_05822.riemannZeta_neg_one_via_functional`,
  `Papers.arxiv_2201_05822.riemannZeta_neg_two_mul_nat_add_one_via_functional`

## Source correspondence

- Theorem (`main.tex`, lines 80–83) and proof (lines 85–100):
  `exists_entire_continuation_sub_one_mul_zeta`, `ballIntegral_eq_sub_one_mul_zeta`,
  `ballIntegral_eq_functional_rhs_of_re_lt_zero`, `ballIntegral_eq_functional_rhs`,
  `riemannZeta_eq_functional`, `tendsto_functional_rhs_eq_riemannZeta`,
  `tendsto_sub_one_mul_functional_rhs`.
-/

public section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace Papers.arxiv_2201_05822

/-! ### Analytic continuation of `(s - 1) * ζ(s)` via `ballIntegral` -/

section AnalyticContinuation

/-- On `ℂ \ {1}`, `ballIntegral s = (s - 1) * riemannZeta s`, extending the residue evaluation from
`{s | 1 < s.re}` by identity of analytic functions on `{1}ᶜ`. -/
theorem ballIntegral_eq_sub_one_mul_zeta {s : ℂ} (hs : s ≠ 1) :
    ballIntegral s = (s - 1) * riemannZeta s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (IsPathConnected.isConnected (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ) (1 : ℂ))).isPreconnected
  have hf_an : AnalyticOnNhd ℂ ballIntegral ({1}ᶜ : Set ℂ) :=
    analyticOnNhd_ballIntegral.mono (subset_univ _)
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w - 1) * riemannZeta w) ({1}ᶜ : Set ℂ) :=
    ((differentiableOn_id.sub_const 1).mul differentiableOn_riemannZeta).analyticOnNhd
      isOpen_compl_singleton
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hU_nhds : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : ballIntegral =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
    filter_upwards [hU_nhds] with w hw
    exact ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re hw
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hpc h2_mem hev hs

/-- At `s = 1`, `ballIntegral 1 = 1`, matching the simple-pole residue of `riemannZeta` at `1`. -/
theorem ballIntegral_one : ballIntegral 1 = 1 := by
  have hcont : Tendsto ballIntegral (𝓝[≠] 1) (𝓝 (ballIntegral 1)) :=
    differentiable_ballIntegral.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzeta : Tendsto ballIntegral (𝓝[≠] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    exact (ballIntegral_eq_sub_one_mul_zeta hs).symm
  exact tendsto_nhds_unique hcont hzeta

/-- At `s = 0`, `ballIntegral 0 = 1 / 2`. -/
theorem ballIntegral_zero : ballIntegral 0 = 1 / 2 := by
  rw [ballIntegral_eq_sub_one_mul_zeta zero_ne_one, riemannZeta_zero]
  ring

/-- **Analytic continuation part of Keith Ball's Theorem**: the function `s ↦ (s - 1) * ζ(s)` on
`(1, ∞)` extends to an entire complex-differentiable function `f : ℂ → ℂ` agreeing with
`(s - 1) * riemannZeta s` on `ℂ \ {1}` and taking the value `1` at `s = 1`. -/
theorem exists_entire_continuation_sub_one_mul_zeta :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℝ, 1 < s → f s = ((s : ℂ) - 1) * riemannZeta s) ∧
      (∀ s : ℂ, s ≠ 1 → f s = (s - 1) * riemannZeta s) ∧
      f 1 = 1 :=
  ⟨ballIntegral, differentiable_ballIntegral,
    fun s hs ↦ ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re (by simpa using hs),
    fun _ hs ↦ ballIntegral_eq_sub_one_mul_zeta hs, ballIntegral_one⟩

end AnalyticContinuation

/-! ### Shifting the contour onto the imaginary axis for `Re s < 0` -/

section ImaginaryAxisShift

private lemma integrable_one_add_abs_rpow_mul_exp_neg_abs_local (k : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ k * Real.exp (-c * |y|)) := by
  let f : ℝ → ℝ := fun y ↦ (1 + |y|) ^ k * Real.exp (-c * |y|)
  have hf_cont : Continuous f :=
    ((continuous_const.add continuous_abs).rpow_const
      fun y ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)).ne').mul
      ((continuous_const.mul continuous_abs).rexp)
  have hIoi : IntegrableOn f (Ioi 0) := by
    have h01 : IntegrableOn f (Ioc 0 1) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1inf : IntegrableOn f (Ioi 1) := by
      let m : ℝ := max 0 k
      have hm : 0 ≤ m := le_max_left 0 k
      have hgam : IntegrableOn (fun y : ℝ ↦ (2 : ℝ) ^ m * (y ^ m * Real.exp (-c * y ^ (1 : ℝ))))
          (Ioi 1) :=
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < m) zero_lt_one
          hc).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
      refine hgam.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
      have hpow1 : (1 + y) ^ k ≤ (1 + y) ^ m :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 k)
      have hpow2 : (1 + y) ^ m ≤ (2 * y) ^ m :=
        Real.rpow_le_rpow (by linarith) (by linarith) hm
      rw [Real.mul_rpow (by norm_num) hy0.le] at hpow2
      calc f y = (1 + y) ^ k * Real.exp (-c * y) := by simp [f, abs_of_pos hy0]
        _ ≤ (2 ^ m * y ^ m) * Real.exp (-c * y) := by gcongr; exact hpow1.trans hpow2
        _ = (2 : ℝ) ^ m * (y ^ m * Real.exp (-c * y ^ (1 : ℝ))) := by
            simp only [Real.rpow_one]; ring
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact h01.union h1inf
  have hIic : IntegrableOn f (Iic 0) := by
    have hm : MeasurableEmbedding (fun y : ℝ ↦ -y) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmap : IntegrableOn (fun y : ℝ ↦ f (-y)) (Ioi 0) := by
      refine hIoi.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simp [f]
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hmap
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
    simpa [Function.comp_def] using hmap
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrableOn_abs_rpow_Icc {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Icc (-1 : ℝ) 1) := by
  have hIoc : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioc 0 1) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp)
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [abs_of_pos hy.1]
  have hIco : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ico (-1 : ℝ) 0) := by
    have hm : MeasurableEmbedding (fun y : ℝ ↦ -y) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmap : IntegrableOn (fun y : ℝ ↦ |-y| ^ p) (Ico (-1 : ℝ) 0) := by
      have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioc 0 1 = Ico (-1 : ℝ) 0 := by
        ext y
        simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor <;> intro h <;> constructor <;> linarith
      rw [← hpre]
      change IntegrableOn ((fun y : ℝ ↦ |y| ^ p) ∘ (fun y : ℝ ↦ -y))
        ((fun y : ℝ ↦ -y) ⁻¹' Ioc 0 1) volume
      rw [← hm.integrableOn_map_iff, Measure.map_neg_eq_self (volume : Measure ℝ)]
      exact hIoc
    simpa only [abs_neg] using hmap
  have h0 : IntegrableOn (fun y : ℝ ↦ |y| ^ p) ({0} : Set ℝ) :=
    integrableOn_singleton (hx := by rw [measure_singleton]; exact ENNReal.zero_lt_top)
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ico (-1 : ℝ) 0 ∪ ({0} ∪ Ioc 0 1) := by
    intro y hy
    rcases lt_trichotomy y 0 with h | rfl | h
    · exact Or.inl ⟨hy.1, h⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨h, hy.2⟩)
  exact ((hIco.union (h0.union hIoc)).mono_set hsub)

private lemma normSq_sin_pi_mul_ge_four_normSq {ε y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    4 * (ε ^ 2 + y ^ 2) ≤ ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * I))‖ ^ 2 := by
  set z : ℂ := (ε : ℂ) + (y : ℂ) * I
  have hz_re : z.re = ε := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hpi_z : (Real.pi : ℂ) * z = ((Real.pi * ε : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
    push_cast [z]; ring
  have hnsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 =
      Real.sin (Real.pi * ε) ^ 2 + Real.sinh (Real.pi * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hpi_z, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, Complex.normSq_add_mul_I]
    linear_combination Real.sin (Real.pi * ε) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * y) +
      Real.sinh (Real.pi * y) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * ε)
  have hsin_eps : 2 * ε ≤ Real.sin (Real.pi * ε) := by
    have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * ε) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * ε) = 2 * ε := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hsin_sq : 4 * ε ^ 2 ≤ Real.sin (Real.pi * ε) ^ 2 := by
    calc 4 * ε ^ 2 = (2 * ε) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hsin_eps 2
  have hsinh_y : 2 * |y| ≤ |Real.sinh (Real.pi * y)| := by
    have h1 : Real.pi * |y| ≤ Real.sinh (Real.pi * |y|) :=
      Real.self_le_sinh_iff.mpr (by positivity)
    have h2 : Real.sinh (Real.pi * |y|) = |Real.sinh (Real.pi * y)| := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
    have h3 : 2 * |y| ≤ Real.pi * |y| := by nlinarith [Real.two_le_pi, abs_nonneg y]
    linarith [h1, h2, h3]
  have hsinh_sq : 4 * y ^ 2 ≤ Real.sinh (Real.pi * y) ^ 2 := by
    calc 4 * y ^ 2 = (2 * |y|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ |Real.sinh (Real.pi * y)| ^ 2 := pow_le_pow_left₀ (by positivity) hsinh_y 2
      _ = Real.sinh (Real.pi * y) ^ 2 := sq_abs _
  rw [hnsq]
  linarith

private lemma sinh_pi_mul_ge_exp_div_four_local {y : ℝ} (hy : 1 ≤ |y|) :
    Real.exp (Real.pi * |y|) / 4 ≤ |Real.sinh (Real.pi * y)| := by
  have hpi : 1 ≤ Real.pi * |y| := by nlinarith [Real.two_le_pi]
  have h2 : (2 : ℝ) ≤ Real.exp (2 * (Real.pi * |y|)) := by
    have := Real.add_one_le_exp (2 * (Real.pi * |y|))
    linarith
  have hexp_neg : Real.exp (-(Real.pi * |y|)) = (Real.exp (Real.pi * |y|))⁻¹ := Real.exp_neg _
  have hpos : 0 < Real.exp (Real.pi * |y|) := Real.exp_pos _
  have hsq : Real.exp (Real.pi * |y|) * Real.exp (Real.pi * |y|) =
      Real.exp (2 * (Real.pi * |y|)) := by rw [← Real.exp_add]; ring_nf
  rw [Real.abs_sinh, Real.sinh_eq,
    show |Real.pi * y| = Real.pi * |y| by rw [abs_mul, abs_of_pos Real.pi_pos], hexp_neg]
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have h1 :
      Real.exp (Real.pi * |y|) ≤ 2 * (Real.exp (Real.pi * |y|) - (Real.exp (Real.pi * |y|))⁻¹) := by
    nlinarith [mul_inv_cancel₀ hpos.ne', hsq]
  linarith

private lemma norm_cpow_le_of_re_nonneg_local {z : ℂ} (hz : 0 ≤ z.re) (w : ℂ) :
    ‖z ^ w‖ ≤ Real.exp (Real.pi / 2 * |w.im|) * ‖z‖ ^ w.re := by
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz
  have hexp_arg : -(z.arg * w.im) ≤ Real.pi / 2 * |w.im| := by
    calc -(z.arg * w.im) ≤ |z.arg * w.im| := neg_le_abs _
      _ = |z.arg| * |w.im| := abs_mul _ _
      _ ≤ Real.pi / 2 * |w.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
  have hle := Complex.norm_cpow_le z w
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm (‖z‖ ^ w.re)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg)
    (Real.rpow_nonneg (norm_nonneg _) _))

private lemma ballIntegral_eq_imag_axis_of_re_lt_zero {s : ℂ} (hs : s.re < 0) :
    ballIntegral s = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y : ℝ, Complex.I * ballIntegrand s ((y : ℂ) * Complex.I) := by
  let g : ℝ → ℝ → ℂ := fun ε y ↦ Complex.I * ballIntegrand s ((ε : ℂ) + (y : ℂ) * I)
  let p : ℝ := min 0 (-1 - s.re)
  let q : ℝ := max 0 (-1 - s.re)
  have hp_gt : -1 < p := lt_min (by norm_num) (by linarith)
  have hp_le : p ≤ 0 := min_le_left _ _
  have hp_le_exp : p ≤ -1 - s.re := min_le_right _ _
  have hq_ge : 0 ≤ q := le_max_left _ _
  have hexp_le_q : -1 - s.re ≤ q := le_max_right _ _
  let C₁ : ℝ := (Real.pi ^ 2 / 4) * Real.exp (Real.pi / 2 * |s.im|) * (2 : ℝ) ^ q
  let C₂ : ℝ := 16 * Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|)
  let B₁ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun y ↦ C₁ * |y| ^ p
  let B₂ : ℝ → ℝ := (Icc (-1 : ℝ) 1)ᶜ.indicator
    fun y ↦ C₂ * ((1 + |y|) ^ (1 - s.re) * Real.exp (-2 * Real.pi * |y|))
  let B : ℝ → ℝ := fun y ↦ B₁ y + B₂ y
  have hB₁_int : Integrable B₁ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((integrableOn_abs_rpow_Icc hp_gt).const_mul C₁)
  have hB₂_int : Integrable B₂ volume := by
    have hint : Integrable
        (fun y : ℝ ↦ C₂ * ((1 + |y|) ^ (1 - s.re) * Real.exp (-2 * Real.pi * |y|))) volume := by
      simpa only [neg_mul] using
        (integrable_one_add_abs_rpow_mul_exp_neg_abs_local (1 - s.re)
          (by positivity : 0 < 2 * Real.pi)).const_mul C₂
    exact hint.indicator measurableSet_Icc.compl
  have hB_int : Integrable B volume := hB₁_int.add hB₂_int
  have hε_int : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), Integrable (g ε) volume := fun ε hε ↦ by
    have hε_ne : ∀ n : ℤ, ε ≠ n := fun n hn ↦ by
      have i1 : (0 : ℤ) < n := by exact_mod_cast (hn ▸ hε.1)
      have i2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 from hn ▸ hε.2.trans (by norm_num))
      omega
    exact (integrable_ballIntegrand_vertical s hε.1 hε_ne).const_mul _
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g ε) volume := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (hε_int ε hε).aestronglyMeasurable
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y : ℝ, ‖g ε y‖ ≤ B y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hy_ne : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext; simp]
      exact measure_singleton 0
    filter_upwards [hy_ne] with y hy0
    set z : ℂ := (ε : ℂ) + (y : ℂ) * I
    have hz_re : z.re = ε := by simp [z]
    have hz_im : z.im = y := by simp [z]
    have hz_ne : z ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp [hz_re] at this
      linarith [hε.1]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hnorm_sq : ‖z‖ ^ 2 = ε ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im, sq, sq]
    have hnorm_lo_y : |y| ≤ ‖z‖ := by
      simpa [hz_im] using Complex.abs_im_le_norm z
    have hnorm_hi : ‖z‖ ≤ ε + |y| := by
      calc ‖z‖ ≤ ‖(ε : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = ε + |y| := by simp [abs_of_pos hε.1]
    have hcpow_norm : ‖z ^ (1 - s)‖ ≤ Real.exp (Real.pi / 2 * |s.im|) * ‖z‖ ^ (1 - s.re) := by
      have h1 := norm_cpow_le_of_re_nonneg_local (hz_re ▸ hε.1.le) (1 - s)
      simpa using h1
    have hg_norm :
        ‖g ε y‖ = Real.pi ^ 2 * ‖z ^ (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
      dsimp only [g]
      simp only [ballIntegrand_apply, norm_mul, Complex.norm_I, one_mul, norm_div, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, z]
    rw [hg_norm]
    by_cases hyIcc : y ∈ Icc (-1 : ℝ) 1
    · have hy_le1 : |y| ≤ 1 := abs_le.mpr hyIcc
      have hz_le2 : ‖z‖ ≤ 2 := by linarith [hε.2]
      have hsin_sq : 4 * ‖z‖ ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
        rw [hnorm_sq]
        exact normSq_sin_pi_mul_ge_four_normSq hε.1.le hε.2.le
      have hdiv_rpow : ‖z‖ ^ (1 - s.re) / (4 * ‖z‖ ^ 2) = ‖z‖ ^ (-1 - s.re) / 4 := by
        have hr : ‖z‖ ^ (1 - s.re) = ‖z‖ ^ (-1 - s.re) * ‖z‖ ^ (2 : ℝ) := by
          rw [← Real.rpow_add hnorm_pos, show (-1 - s.re) + 2 = 1 - s.re by ring]
        rw [Real.rpow_two] at hr
        rw [hr]
        field_simp [hnorm_pos.ne']
      have hz_rpow : ‖z‖ ^ (-1 - s.re) ≤ (2 : ℝ) ^ q * |y| ^ p := by
        rcases le_or_gt ‖z‖ 1 with hz1 | hz1
        · have h1 : ‖z‖ ^ (-1 - s.re) ≤ ‖z‖ ^ p :=
            Real.rpow_le_rpow_of_exponent_ge hnorm_pos hz1 hp_le_exp
          have h2 : ‖z‖ ^ p ≤ |y| ^ p :=
            Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy0) hnorm_lo_y hp_le
          have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ q := Real.one_le_rpow (by norm_num) hq_ge
          calc ‖z‖ ^ (-1 - s.re) ≤ |y| ^ p := h1.trans h2
            _ = 1 * |y| ^ p := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ q * |y| ^ p :=
                mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (abs_nonneg _) _)
        · have h1 : ‖z‖ ^ (-1 - s.re) ≤ ‖z‖ ^ q :=
            Real.rpow_le_rpow_of_exponent_le hz1.le hexp_le_q
          have h2 : ‖z‖ ^ q ≤ (2 : ℝ) ^ q :=
            Real.rpow_le_rpow hnorm_pos.le hz_le2 hq_ge
          have h3 : (1 : ℝ) ≤ |y| ^ p :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hy0) hy_le1 hp_le
          calc ‖z‖ ^ (-1 - s.re) ≤ (2 : ℝ) ^ q := h1.trans h2
            _ = (2 : ℝ) ^ q * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ q * |y| ^ p := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hbound1 : Real.pi ^ 2 * ‖z ^ (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤
          C₁ * |y| ^ p := by
        calc Real.pi ^ 2 * ‖z ^ (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2
            ≤ Real.pi ^ 2 * (Real.exp (Real.pi / 2 * |s.im|) * ‖z‖ ^ (1 - s.re)) /
                (4 * ‖z‖ ^ 2) := by
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hcpow_norm (sq_nonneg _))
                (by positivity) hsin_sq
          _ = Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) *
                (‖z‖ ^ (1 - s.re) / (4 * ‖z‖ ^ 2)) := by ring
          _ = (Real.pi ^ 2 / 4) * Real.exp (Real.pi / 2 * |s.im|) * ‖z‖ ^ (-1 - s.re) := by
              rw [hdiv_rpow]; ring
          _ ≤ (Real.pi ^ 2 / 4) * Real.exp (Real.pi / 2 * |s.im|) * ((2 : ℝ) ^ q * |y| ^ p) := by
              gcongr
          _ = C₁ * |y| ^ p := by dsimp only [C₁]; ring
      have hB_eq : B y = C₁ * |y| ^ p := by
        simp [B, B₁, B₂, hyIcc]
      exact hB_eq ▸ hbound1
    · have hy_gt1 : 1 < |y| := by
        by_contra hle
        push Not at hle
        exact hyIcc (abs_le.mp hle)
      have hs_ge : Real.exp (2 * Real.pi * |y|) / 16 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
        have h1 := sinh_pi_mul_ge_exp_div_four_local hy_gt1.le
        have h2 : Real.exp (Real.pi * |y|) ^ 2 / 16 ≤ Real.sinh (Real.pi * y) ^ 2 := by
          calc Real.exp (Real.pi * |y|) ^ 2 / 16
              = (Real.exp (Real.pi * |y|) / 4) ^ 2 := by ring
            _ ≤ |Real.sinh (Real.pi * y)| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = Real.sinh (Real.pi * y) ^ 2 := sq_abs _
        have hexp2 : Real.exp (Real.pi * |y|) ^ 2 = Real.exp (2 * Real.pi * |y|) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hnsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 =
            Real.sin (Real.pi * ε) ^ 2 + Real.sinh (Real.pi * y) ^ 2 := by
          have hpi_z : (Real.pi : ℂ) * z =
              ((Real.pi * ε : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
            push_cast [z]; ring
          rw [← Complex.normSq_eq_norm_sq, hpi_z, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos,
            ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, Complex.normSq_add_mul_I]
          linear_combination Real.sin (Real.pi * ε) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * y) +
            Real.sinh (Real.pi * y) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * ε)
        rw [hnsq, ← hexp2]
        linarith [sq_nonneg (Real.sin (Real.pi * ε))]
      have hz_rpow : ‖z‖ ^ (1 - s.re) ≤ (1 + |y|) ^ (1 - s.re) :=
        Real.rpow_le_rpow (norm_nonneg _) (hnorm_hi.trans (by linarith [hε.2])) (by linarith)
      have hbound2 : Real.pi ^ 2 * ‖z ^ (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤
          C₂ * ((1 + |y|) ^ (1 - s.re) * Real.exp (-2 * Real.pi * |y|)) := by
        calc Real.pi ^ 2 * ‖z ^ (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2
            ≤ Real.pi ^ 2 * (Real.exp (Real.pi / 2 * |s.im|) * (1 + |y|) ^ (1 - s.re)) /
                (Real.exp (2 * Real.pi * |y|) / 16) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left
                  (hcpow_norm.trans (mul_le_mul_of_nonneg_left hz_rpow (Real.exp_pos _).le))
                  (sq_nonneg _))
                (by positivity) hs_ge
          _ = C₂ * ((1 + |y|) ^ (1 - s.re) * Real.exp (-2 * Real.pi * |y|)) := by
              rw [show (-2 * Real.pi * |y| : ℝ) = -(2 * Real.pi * |y|) by ring, Real.exp_neg]
              dsimp only [C₂]; field_simp
      have hB_eq : B y = C₂ * ((1 + |y|) ^ (1 - s.re) * Real.exp (-2 * Real.pi * |y|)) := by
        simp [B, B₁, B₂, hyIcc]
      exact hB_eq ▸ hbound2
  have h_lim : ∀ᵐ y : ℝ, Tendsto (fun ε : ℝ ↦ g ε y) (𝓝[>] 0)
      (𝓝 (Complex.I * ballIntegrand s ((y : ℂ) * Complex.I))) := by
    have hy_ne : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext; simp]
      exact measure_singleton 0
    filter_upwards [hy_ne] with y hy0
    have hy_slit : (y : ℂ) * I ∈ slitPlane := Or.inr (by simpa using hy0)
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I)) ≠ 0 := by
      have hpiy : (Real.pi : ℂ) * ((y : ℂ) * I) = ((Real.pi * y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hpiy, Complex.sin_mul_I, ← ofReal_sinh]
      exact mul_ne_zero
        (ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy0)))
        Complex.I_ne_zero
    have hbase : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) + (y : ℂ) * I) 0 := by fun_prop
    have hpow : ContinuousAt (fun ε : ℝ ↦ ((ε : ℂ) + (y : ℂ) * I) ^ (1 - s)) 0 :=
      hbase.cpow continuousAt_const (by simpa using hy_slit)
    have hden : ContinuousAt
        (fun ε : ℝ ↦ Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * I)) ^ 2) 0 := by fun_prop
    have hcont : ContinuousAt (fun ε : ℝ ↦ g ε y) 0 := by
      have h0 : ContinuousAt
          (fun ε : ℝ ↦ Complex.I * ((Real.pi : ℂ) ^ 2 * ((ε : ℂ) + (y : ℂ) * I) ^ (1 - s) /
            Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * I)) ^ 2)) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul hpow).div hden
          (by simpa using pow_ne_zero 2 hsin_ne))
      simpa only [g, ballIntegrand_apply] using h0
    simpa only [g, ofReal_zero, zero_add] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, g ε y) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, Complex.I * ballIntegrand s ((y : ℂ) * Complex.I))) :=
    tendsto_integral_filter_of_dominated_convergence B hF_meas h_bound hB_int h_lim
  have hlim_ball : Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y : ℝ, g ε y)
      (𝓝[>] 0)
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ, Complex.I * ballIntegrand s ((y : ℂ) * Complex.I))) :=
    hlim_int.const_mul _
  have hconst_ball : Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y : ℝ, g ε y)
      (𝓝[>] 0) (𝓝 (ballIntegral s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    dsimp only [g]
    exact ballIntegral_eq_vertical_line hε.1 (hε.2.trans (by norm_num)) s
  exact tendsto_nhds_unique hconst_ball hlim_ball

private lemma ballIntegrand_imag_axis_integrable {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (1 - s) / (Real.sinh (Real.pi * y) : ℂ) ^ 2) (Ioi 0) := by
  have hlt : 1 < (1 - s).re := by simp; linarith
  have hint := integrableOn_cpow_div_sinh_half_sq hlt
  have hmap : IntegrableOn
      (fun y : ℝ ↦ ((2 * Real.pi * y : ℝ) : ℂ) ^ (1 - s) /
        Complex.sinh (((2 * Real.pi * y : ℝ) : ℂ) / 2) ^ 2)
      (Ioi 0) := by
    have hm := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2)
      (0 : ℝ) (by positivity : 0 < 2 * Real.pi)).mpr (by simpa [mul_zero] using hint)
    refine hm.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    push_cast
    rfl
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne_c : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ (1 - s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne_c)
  have hrescaled := hmap.const_mul (((2 * (Real.pi : ℂ)) ^ (1 - s))⁻¹)
  refine IntegrableOn.congr_fun hrescaled (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  have hcp : ((2 * Real.pi * y : ℝ) : ℂ) ^ (1 - s) =
      (2 * (Real.pi : ℂ)) ^ (1 - s) * (y : ℂ) ^ (1 - s) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg h2pi_pos.le hy.le]
    push_cast
    rfl
  have hsh : Complex.sinh (((2 * Real.pi * y : ℝ) : ℂ) / 2) = (Real.sinh (Real.pi * y) : ℂ) := by
    rw [show ((2 * Real.pi * y : ℝ) : ℂ) / 2 = ((Real.pi * y : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sinh]
  rw [hcp, hsh]
  field_simp [h2pi_ne]

private lemma cpow_ofReal_mul_I {y : ℝ} (hy : 0 < y) (r : ℂ) :
    ((y : ℂ) * Complex.I) ^ r =
      (y : ℂ) ^ r * Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * r) := by
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hyc Complex.I_ne_zero),
    cpow_def_of_ne_zero hyc, log_ofReal_mul hy Complex.I_ne_zero, Complex.log_I,
    ← Complex.ofReal_log hy.le, add_mul, exp_add]
  congr 2; ring

private lemma cpow_neg_ofReal_mul_I {y : ℝ} (hy : 0 < y) (r : ℂ) :
    (((-y : ℝ) : ℂ) * Complex.I) ^ r =
      (y : ℂ) ^ r * Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * r) := by
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hrew : ((-y : ℝ) : ℂ) * Complex.I = (y : ℂ) * (-Complex.I) := by push_cast; ring
  rw [hrew, cpow_def_of_ne_zero (mul_ne_zero hyc (neg_ne_zero.mpr Complex.I_ne_zero)),
    cpow_def_of_ne_zero hyc, log_ofReal_mul hy (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_neg_I, ← Complex.ofReal_log hy.le, add_mul, exp_add]
  congr 2; ring

/-- **Contour shift onto the imaginary axis for `Re s < 0`**:
`ballIntegral s = 2 * (2 * π) ^ (s - 1) * sin (π * s / 2) * (s - 1) * Γ(1 - s) * ζ(1 - s)`. -/
theorem ballIntegral_eq_functional_rhs_of_re_lt_zero {s : ℂ} (hs : s.re < 0) :
    ballIntegral s =
      2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        (s - 1) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
  rw [ballIntegral_eq_imag_axis_of_re_lt_zero hs]
  let F : ℝ → ℂ := fun y ↦ Complex.I * ballIntegrand s ((y : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (1 - s) / (Real.sinh (Real.pi * y) : ℂ) ^ 2
  have hG_int : IntegrableOn G (Ioi 0) := ballIntegrand_imag_axis_integrable hs
  let c₁ : ℂ := -Complex.I * (Real.pi : ℂ) ^ 2 *
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (1 - s))
  let c₂ : ℂ := -Complex.I * (Real.pi : ℂ) ^ 2 *
    Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * (1 - s))
  have hF_pos : EqOn F (fun y ↦ c₁ * G y) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [F, G, c₁]
    rw [ballIntegrand_apply, cpow_ofReal_mul_I hy (1 - s)]
    have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I)) ^ 2 =
        -(Real.sinh (Real.pi * y) : ℂ) ^ 2 := by
      rw [show (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_pow, Complex.I_sq]
      ring
    rw [hsin]
    ring
  have hF_neg : EqOn (fun y ↦ F (-y)) (fun y ↦ c₂ * G y) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [F, G, c₂]
    rw [ballIntegrand_apply, cpow_neg_ofReal_mul_I hy (1 - s)]
    have hsin : Complex.sin ((Real.pi : ℂ) * (((-y : ℝ) : ℂ) * Complex.I)) ^ 2 =
        -(Real.sinh (Real.pi * y) : ℂ) ^ 2 := by
      rw [show (Real.pi : ℂ) * (((-y : ℝ) : ℂ) * Complex.I) =
        -((Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [neg_mul, Complex.sin_neg, neg_sq, Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_pow,
        Complex.I_sq]
      ring
    rw [hsin]
    ring
  have hIoi_int : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun (hG_int.const_mul c₁) (fun y hy ↦ (hF_pos hy).symm) measurableSet_Ioi
  have hIic_int : IntegrableOn F (Iic 0) := by
    have hm : MeasurableEmbedding (fun y : ℝ ↦ -y) := (Homeomorph.neg ℝ).measurableEmbedding
    have hcomp : IntegrableOn (fun y : ℝ ↦ F (-y)) (Ioi 0) :=
      IntegrableOn.congr_fun (hG_int.const_mul c₂) (fun y hy ↦ (hF_neg hy).symm) measurableSet_Ioi
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hcomp
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
    simpa [Function.comp_def] using hcomp
  have hsplit : ∫ y : ℝ, F y = (∫ y in Iic 0, F y) + ∫ y in Ioi 0, F y := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIoi_int
  have hint_pos : ∫ y in Ioi 0, F y = c₁ * ∫ y in Ioi 0, G y := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF_pos, integral_const_mul]
  have hint_neg : ∫ y in Iic 0, F y = c₂ * ∫ y in Ioi 0, G y := by
    rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ)) F, neg_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hF_neg, integral_const_mul]
  have hsum_F : ∫ y : ℝ, F y = (c₂ + c₁) * ∫ y in Ioi 0, G y := by
    rw [hsplit, hint_neg, hint_pos, add_mul]
  have htrig : c₂ + c₁ =
      -2 * Complex.I * (Real.pi : ℂ) ^ 2 * Complex.sin ((Real.pi : ℂ) * s / 2) := by
    have hcos : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (1 - s)) +
        Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * (1 - s)) =
        2 * Complex.sin ((Real.pi : ℂ) * s / 2) := by
      have h1 := Complex.two_cos ((Real.pi : ℂ) / 2 * (1 - s))
      have h2 : (Real.pi : ℂ) / 2 * (1 - s) * Complex.I =
          Complex.I * ((Real.pi : ℂ) / 2) * (1 - s) := by ring
      have h3 : -((Real.pi : ℂ) / 2 * (1 - s)) * Complex.I =
          -Complex.I * ((Real.pi : ℂ) / 2) * (1 - s) := by ring
      have h4 : (Real.pi : ℂ) / 2 * (1 - s) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by
        ring
      rw [h2, h3, h4, Complex.cos_pi_div_two_sub] at h1
      exact h1.symm
    dsimp only [c₁, c₂]
    calc -Complex.I * (Real.pi : ℂ) ^ 2 *
          Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * (1 - s)) +
          -Complex.I * (Real.pi : ℂ) ^ 2 *
            Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (1 - s))
        = -Complex.I * (Real.pi : ℂ) ^ 2 *
            (Complex.exp (Complex.I * ((Real.pi : ℂ) / 2) * (1 - s)) +
              Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * (1 - s))) := by ring
      _ = -Complex.I * (Real.pi : ℂ) ^ 2 * (2 * Complex.sin ((Real.pi : ℂ) * s / 2)) := by
          rw [hcos]
      _ = -2 * Complex.I * (Real.pi : ℂ) ^ 2 * Complex.sin ((Real.pi : ℂ) * s / 2) := by ring
  have hG_gamma : ∫ y in Ioi 0, G y =
      (2 * (Real.pi : ℂ)) ^ (s - 2) * 4 * (1 - s) *
        Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
    have hlt : 1 < (1 - s).re := by simp; linarith
    have hlem := gamma_mul_zeta_eq_integral_of_one_lt_re hlt
    have hsinh_int : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2 =
        4 * (1 - s) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
      have hs1 : 1 - s ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [mul_assoc (4 * (1 - s)), hlem]
      field_simp [hs1]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hrescale : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2 =
        (2 * (Real.pi : ℂ)) ^ (2 - s) * ∫ y in Ioi 0, G y := by
      have hcomp := integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2) 0 h2pi_pos
      rw [mul_zero, Complex.real_smul, ofReal_inv] at hcomp
      have hcongr : (∫ y : ℝ in Ioi 0, ((2 * Real.pi * y : ℝ) : ℂ) ^ (1 - s) /
          Complex.sinh (((2 * Real.pi * y : ℝ) : ℂ) / 2) ^ 2) =
          (2 * (Real.pi : ℂ)) ^ (1 - s) * ∫ y in Ioi 0, G y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        have hcp : ((2 * Real.pi * y : ℝ) : ℂ) ^ (1 - s) =
            (2 * (Real.pi : ℂ)) ^ (1 - s) * (y : ℂ) ^ (1 - s) := by
          rw [ofReal_mul, mul_cpow_ofReal_nonneg h2pi_pos.le hy.le]
          push_cast
          rfl
        have hsh : Complex.sinh (((2 * Real.pi * y : ℝ) : ℂ) / 2) =
            (Real.sinh (Real.pi * y) : ℂ) := by
          rw [show ((2 * Real.pi * y : ℝ) : ℂ) / 2 = ((Real.pi * y : ℝ) : ℂ) by
            push_cast; ring, ← Complex.ofReal_sinh]
        dsimp only [G]
        rw [hcp, hsh]
        ring
      have hcomp' : (2 * (Real.pi : ℂ)) ^ (1 - s) * ∫ y in Ioi 0, G y =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2 := by
        rw [← hcongr, hcomp, ofReal_mul, ofReal_ofNat]
      have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hpow_add : (2 * (Real.pi : ℂ)) ^ (2 - s) =
          (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) ^ (1 - s) := by
        have h := Complex.cpow_add (1 : ℂ) (1 - s) h2pi_ne
        rw [Complex.cpow_one, show (1 : ℂ) + (1 - s) = 2 - s by ring] at h
        exact h
      rw [hpow_add, mul_assoc]
      calc ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2
          = (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (1 - s) / Complex.sinh ((t : ℂ) / 2) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
        _ = (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ)) ^ (1 - s) * ∫ y in Ioi 0, G y) := by
            rw [← hcomp']
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hcp_neg : ((2 * (Real.pi : ℂ)) ^ (2 - s))⁻¹ = (2 * (Real.pi : ℂ)) ^ (s - 2) := by
      rw [← Complex.cpow_neg, show -(2 - s) = s - 2 by ring]
    calc ∫ y in Ioi 0, G y
        = ((2 * (Real.pi : ℂ)) ^ (2 - s))⁻¹ *
            ((2 * (Real.pi : ℂ)) ^ (2 - s) * ∫ y in Ioi 0, G y) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne)),
            one_mul]
      _ = (2 * (Real.pi : ℂ)) ^ (s - 2) *
            (4 * (1 - s) * Complex.Gamma (1 - s) * riemannZeta (1 - s)) := by
          rw [hcp_neg, ← hrescale, hsinh_int]
      _ = (2 * (Real.pi : ℂ)) ^ (s - 2) * 4 * (1 - s) *
            Complex.Gamma (1 - s) * riemannZeta (1 - s) := by ring
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y : ℝ, F y = _
  rw [hsum_F, htrig, hG_gamma]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcp_add : (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) ^ (s - 2) =
      (2 * (Real.pi : ℂ)) ^ (s - 1) := by
    have h := Complex.cpow_add (1 : ℂ) (s - 2) h2pi_ne
    rw [Complex.cpow_one, show (1 : ℂ) + (s - 2) = s - 1 by ring] at h
    exact h.symm
  calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (-2 * Complex.I * (Real.pi : ℂ) ^ 2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
            ((2 * (Real.pi : ℂ)) ^ (s - 2) * 4 * (1 - s) *
              Complex.Gamma (1 - s) * riemannZeta (1 - s)))
      = (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) ^ (s - 2) * 2 *
          Complex.sin ((Real.pi : ℂ) * s / 2) * (s - 1) *
          Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
        field_simp [hpi_ne, Complex.I_ne_zero]
        ring
    _ = 2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          (s - 1) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
        rw [hcp_add]
        ring

end ImaginaryAxisShift

/-! ### Global functional equation and removable singularities -/

section FunctionalEquation

private lemma isOpen_compl_range_neg_natCast :
    IsOpen {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro w₀ hw₀
  let N : ℕ := Nat.ceil ‖w₀‖ + 2
  let S : Set ℂ := Set.image (fun m : ℕ ↦ -(m : ℂ)) (Finset.range N)
  have hS_fin : S.Finite := (Finset.finite_toSet _).image _
  have hw₀_nS : w₀ ∉ S := by
    rintro ⟨m, _, hm⟩
    exact hw₀ m hm.symm
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hS_fin.isClosed.isOpen_compl w₀ hw₀_nS
  refine ⟨min 1 r, lt_min zero_lt_one hr0, fun w hw m ↦ ?_⟩
  have hdist1 : dist w w₀ < 1 := (Metric.mem_ball.mp hw).trans_le (min_le_left _ _)
  have hdistr : dist w w₀ < r := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  by_cases hmN : m < N
  · intro hwm
    apply hr_sub (Metric.mem_ball.mpr hdistr)
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hmN), hwm.symm⟩
  · intro hwm
    have hm_ge : (N : ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_lt hmN
    have hnorm_w : ‖w‖ < ‖w₀‖ + 1 := by
      have h1 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_le_norm_add_norm_sub' w w₀
      rw [← dist_eq_norm] at h1
      linarith
    have hnorm_m : ‖w₀‖ + 2 ≤ ‖-(m : ℂ)‖ := by
      simp only [norm_neg, Complex.norm_natCast]
      have hceil : ‖w₀‖ ≤ Nat.ceil ‖w₀‖ := Nat.le_ceil _
      have hN : (N : ℝ) = (Nat.ceil ‖w₀‖ : ℝ) + 2 := by push_cast [N]; rfl
      linarith
    rw [hwm] at hnorm_w
    linarith

private lemma eventually_not_natCast_nhdsNE (s₀ : ℂ) :
    ∀ᶠ s : ℂ in 𝓝[≠] s₀, ∀ n : ℕ, s ≠ (n : ℂ) := by
  let N : ℕ := Nat.ceil ‖s₀‖ + 2
  let S : Set ℂ := Set.image (Nat.cast : ℕ → ℂ) (Finset.range N)
  have hS_fin : (S \ {s₀}).Finite := ((Finset.finite_toSet _).image _).subset sdiff_subset
  have hopen : IsOpen (Metric.ball s₀ 1 ∩ (S \ {s₀})ᶜ) :=
    Metric.isOpen_ball.inter hS_fin.isClosed.isOpen_compl
  have hs₀_mem : s₀ ∈ Metric.ball s₀ 1 ∩ (S \ {s₀})ᶜ :=
    ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ h.2 rfl⟩
  have hnhds : ({s₀}ᶜ : Set ℂ) ∩ (Metric.ball s₀ 1 ∩ (S \ {s₀})ᶜ) ∈ 𝓝[≠] s₀ :=
    inter_mem_nhdsWithin ({s₀}ᶜ : Set ℂ) (hopen.mem_nhds hs₀_mem)
  filter_upwards [hnhds] with s ⟨hs_ne, hs_ball, hs_diff⟩ n hsn
  by_cases hnN : n < N
  · have hnS : (n : ℂ) ∈ S := ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hnN), rfl⟩
    by_cases hns₀ : (n : ℂ) = s₀
    · exact hs_ne (hsn.trans hns₀)
    · exact hs_diff ⟨hsn ▸ hnS, hsn ▸ hns₀⟩
  · have hm_ge : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt hnN
    have hnorm_s : ‖s‖ < ‖s₀‖ + 1 := by
      have h1 : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_norm_add_norm_sub' s s₀
      have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs_ball
      linarith
    have hnorm_n : ‖s₀‖ + 2 ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_natCast]
      have hceil : ‖s₀‖ ≤ Nat.ceil ‖s₀‖ := Nat.le_ceil _
      have hN : (N : ℝ) = (Nat.ceil ‖s₀‖ : ℝ) + 2 := by push_cast [N]; rfl
      linarith
    rw [hsn] at hnorm_s
    linarith

/-- **Identity of `ballIntegral` and the functional-equation product on `ℂ \ ℕ`**:
for every `s : ℂ` with `∀ n : ℕ, s ≠ (n : ℂ)`,
`ballIntegral s = 2 * (2 * π) ^ (s - 1) * sin (π * s / 2) * (s - 1) * Γ(1 - s) * ζ(1 - s)`. -/
theorem ballIntegral_eq_functional_rhs {s : ℂ} (hs : ∀ n : ℕ, s ≠ (n : ℂ)) :
    ballIntegral s =
      2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        (s - 1) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
  let U : Set ℂ := (Set.range (Nat.cast : ℕ → ℂ))ᶜ
  have hpc : IsPreconnected U :=
    (IsPathConnected.isConnected
      ((Set.countable_range (Nat.cast : ℕ → ℂ)).isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ))).isPreconnected
  let rhs : ℂ → ℂ := fun w ↦
    2 * (2 * (Real.pi : ℂ)) ^ (w - 1) * Complex.sin ((Real.pi : ℂ) * w / 2) *
      (w - 1) * Complex.Gamma (1 - w) * riemannZeta (1 - w)
  have hf_an : AnalyticOnNhd ℂ ballIntegral U :=
    analyticOnNhd_ballIntegral.mono (subset_univ _)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hGamma_an : AnalyticOnNhd ℂ Complex.Gamma {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_compl_range_neg_natCast
    exact (Complex.differentiableAt_Gamma w hw).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ rhs U := by
    intro w hw
    have hw_ne : ∀ n : ℕ, w ≠ (n : ℂ) := fun n hn ↦ hw ⟨n, hn.symm⟩
    have h1w_ne_neg_nat : ∀ m : ℕ, 1 - w ≠ -(m : ℂ) := fun m hm ↦ by
      apply hw_ne (m + 1)
      push_cast
      linear_combination -hm
    have h1w_ne_one : 1 - w ≠ 1 := fun h ↦ by
      apply hw_ne 0
      push_cast
      linear_combination -h
    have ha_cpow : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (z - 1)) w :=
      ((differentiable_id.sub_const 1).const_cpow (Or.inl h2pi_ne)).analyticAt w
    have ha_sin : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z / 2)) w :=
      ((Complex.differentiable_sin.comp
        (((differentiable_const _).mul differentiable_id).div_const 2)).analyticAt w)
    have ha_sub : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) w := analyticAt_id.sub analyticAt_const
    have ha_gam : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) w :=
      (hGamma_an (1 - w) h1w_ne_neg_nat).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
    have ha_zeta : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 - z)) w :=
      (analyticOn_riemannZeta (1 - w) h1w_ne_one).comp_of_eq
        (analyticAt_const.sub analyticAt_id) rfl
    exact (((((analyticAt_const.mul ha_cpow).mul ha_sin).mul ha_sub).mul ha_gam).mul ha_zeta)
  have hm1_mem : (-1 : ℂ) ∈ U := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hneg_nhds : {w : ℂ | w.re < 0} ∈ 𝓝 (-1 : ℂ) :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  have hev : ballIntegral =ᶠ[𝓝 (-1 : ℂ)] rhs := by
    filter_upwards [hneg_nhds] with w hw
    exact ballIntegral_eq_functional_rhs_of_re_lt_zero hw
  have hs_mem : s ∈ U := by
    rintro ⟨n, hn⟩
    exact hs n hn.symm
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hpc hm1_mem hev hs_mem

/-- **Riemann's Functional Equation (Keith Ball's Theorem)**: for every `s : ℂ` not in `ℕ`,
`riemannZeta s = 2 * (2 * π) ^ (s - 1) * sin (π * s / 2) * Γ(1 - s) * ζ(1 - s)`. -/
theorem riemannZeta_eq_functional {s : ℂ} (hs : ∀ n : ℕ, s ≠ (n : ℂ)) :
    riemannZeta s =
      2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
  have hs1 : s ≠ 1 := by simpa using hs 1
  have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1 := ballIntegral_eq_sub_one_mul_zeta hs1
  have h2 := ballIntegral_eq_functional_rhs hs
  have hmul : (s - 1) * riemannZeta s =
      (s - 1) * (2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) * riemannZeta (1 - s)) := by
    rw [← h1, h2]
    ring
  exact mul_left_cancel₀ hs1_sub hmul

/-- **Removable singularities of the functional equation**: for every `s₀ ≠ 1` (including
nonnegative integers `s₀ ∈ ℕ \ {1}`), the punctured limit of the functional-equation right-hand
side along `𝓝[≠] s₀` equals `riemannZeta s₀`. -/
theorem tendsto_functional_rhs_eq_riemannZeta {s₀ : ℂ} (hs₀ : s₀ ≠ 1) :
    Tendsto (fun s : ℂ ↦
        2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) * riemannZeta (1 - s))
      (𝓝[≠] s₀) (𝓝 (riemannZeta s₀)) := by
  have hzeta : Tendsto riemannZeta (𝓝[≠] s₀) (𝓝 (riemannZeta s₀)) :=
    (differentiableAt_riemannZeta hs₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hzeta.congr' ?_
  filter_upwards [eventually_not_natCast_nhdsNE s₀] with s hs
  exact riemannZeta_eq_functional hs

/-- **Full-plane punctured limit (including the simple pole at `s₀ = 1`)**: for every `s₀ : ℂ`,
`(s - 1)` times the functional-equation right-hand side converges along `𝓝[≠] s₀` to
`ballIntegral s₀` (which equals `(s₀ - 1) * riemannZeta s₀` for `s₀ ≠ 1` and `1` at `s₀ = 1`). -/
theorem tendsto_sub_one_mul_functional_rhs (s₀ : ℂ) :
    Tendsto (fun s : ℂ ↦
        (s - 1) * (2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) * riemannZeta (1 - s)))
      (𝓝[≠] s₀) (𝓝 (ballIntegral s₀)) := by
  have hcont : Tendsto ballIntegral (𝓝[≠] s₀) (𝓝 (ballIntegral s₀)) :=
    differentiable_ballIntegral.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [eventually_not_natCast_nhdsNE s₀] with s hs
  rw [ballIntegral_eq_functional_rhs hs]
  ring

/-- Concrete evaluation at `s = -1`: `riemannZeta (-1) = -(2 * π ^ 2)⁻¹ * riemannZeta 2`. -/
theorem riemannZeta_neg_one_via_functional :
    riemannZeta (-1) = -(2 * (Real.pi : ℂ) ^ 2)⁻¹ * riemannZeta 2 := by
  have hs : ∀ n : ℕ, (-1 : ℂ) ≠ (n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := riemannZeta_eq_functional hs
  have hsin : Complex.sin ((Real.pi : ℂ) * (-1) / 2) = -1 := by
    rw [show (Real.pi : ℂ) * (-1) / 2 = -((Real.pi : ℂ) / 2) by ring, Complex.sin_neg,
      Complex.sin_pi_div_two]
  have hgam : Complex.Gamma (1 - (-1 : ℂ)) = 1 := by
    rw [show (1 - (-1 : ℂ)) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcp : (2 * (Real.pi : ℂ)) ^ ((-1 : ℂ) - 1) = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
    rw [show ((-1 : ℂ) - 1) = -(2 : ℕ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    ring
  rw [hsin, hgam, hcp, show (1 - (-1 : ℂ)) = 2 by norm_num] at hfe
  rw [hfe]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

/-- Trivial zeros of `riemannZeta` at negative even integers `-2 * (n + 1)` derived from
`riemannZeta_eq_functional`. -/
theorem riemannZeta_neg_two_mul_nat_add_one_via_functional (n : ℕ) :
    riemannZeta (-2 * ((n : ℂ) + 1)) = 0 := by
  have hs : ∀ m : ℕ, (-2 * ((n : ℂ) + 1)) ≠ (m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hfe := riemannZeta_eq_functional hs
  have hsin : Complex.sin ((Real.pi : ℂ) * (-2 * ((n : ℂ) + 1)) / 2) = 0 := by
    rw [show (Real.pi : ℂ) * (-2 * ((n : ℂ) + 1)) / 2 = -(((n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
      push_cast; ring, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  rw [hfe, hsin]
  simp

end FunctionalEquation

end Papers.arxiv_2201_05822
