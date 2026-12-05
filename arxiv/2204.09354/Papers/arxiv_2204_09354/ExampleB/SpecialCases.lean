module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.Concatenation
public import Papers.arxiv_2204_09354.ExampleB.Boundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Example B Special Cases, Source Discrepancy Witnesses, and Concatenation Bridge

Formalizes Sections 6.2.3–6.2.6 (`\ref{apc}`, Section 6.2.4, `\ref{tdg}`, `\ref{sheep}`,
`konkusarchiv.tex`, ll. 978–1031) and the explicit concatenation bridge to `concatResolvent`
(`\ref{aco}`, ll. 944–946) for Example B of Adam Bobrowski, *Concatenation of dishonest Feller
processes, exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`:

1. **Two elementary exits (`\ref{apc}`, `p = q = 1, c, d > 0`)**: `exaBEll_one_one`,
   `exaBEll_one_one_factored`.
2. **Elementary left exit and elastic right reflection (`p = 1, q = 0, c, d > 0`)**: repaired
   formulas `exaBEll_one_zero` and erratum counterexamples `exaBEll1_one_zero_erratum_ne`,
   `exaBEll2_one_zero_erratum_ne`.
3. **Degenerate one-exit case (`\ref{tdg}`, `p = q = d = 0, c > 0`)**: `exaBEll_tdg`,
   `tendsto_exaBEll1_tdg`.
4. **Non-unique excessive representation (`\ref{sheep}`, `p = q = 1, d = 0, c > 0`)**:
   `exaBEll_sheep`, repaired small-`λ` limit `tendsto_exaBEll1_sheep`, erratum counterexample
   `tendsto_exaBEll1_sheep_erratum_ne`, and affine excessive family `sheep_nonunique_excessive`.
5. **Concatenation bridge**: `exaBConcatResolvent_eq_concatResolvent`.

## Source correspondence

* Section 6.2.2 (ll. 944–946): `exaBConcatResolvent_eq_concatResolvent`.
* Section 6.2.3,  (ll. 978–981): `exaBEll_one_one`, `exaBEll_one_one_factored`.
* Section 6.2.4 (ll. 983–988): `exaBEll_one_zero`, `exaBEll1_one_zero_erratum_ne`,
  `exaBEll2_one_zero_erratum_ne`.
* Section 6.2.5,  (ll. 991–995): `exaBEll_tdg`, `tendsto_exaBEll1_tdg`.
* Section 6.2.6,  (ll. 1022–1031): `exaBEll_sheep`, `tendsto_exaBEll1_sheep`,
  `tendsto_exaBEll1_sheep_erratum_ne`, `sheep_nonunique_excessive`.

## Formalization Notes

* Section 6.2.4 (ll. 984, 986): for `p = 1, q = 0`, the displayed numerator of `ℓ_λ^1(x)` omits
  `d sinh(√(2λ)(r - x))` (`exaBEll1_one_zero_erratum_ne`), and `ℓ_λ^2(x)` omits the factor `d`
  (`exaBEll2_one_zero_erratum_ne`).
* Section 6.2.6 (, l. 1027): for `p = q = 1, d = 0, c > 0`, `lim_{λ → 0⁺} ℓ_λ^1(x)`
  equals `(r - x) / r` rather than `1` (`tendsto_exaBEll1_sheep`,
  `tendsto_exaBEll1_sheep_erratum_ne`).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 5. Special Cases and Concatenation Bridge -/

section SpecialCases

/-- Pure absorption on both endpoints (`p = q = 1`, `c, d > 0`): formulas for `ℓ_λ^1`, `ℓ_λ^2`,
`ϕ^1`, and `ϕ^2`. -/
theorem exaBEll_one_one {r : ℝ} (hr : 0 < r) {c d lam : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hlam : 0 < lam) (x : IntervalI r) :
    exaBEll1 r hr 1 c 1 d lam x =
        (Real.sinh (√(2 * lam) * (r - (x : ℝ))) / Real.sinh (√(2 * lam) * r)) *
          (c / (2 * lam + c)) ∧
      exaBEll2 r hr 1 c 1 d lam x =
        (Real.sinh (√(2 * lam) * (x : ℝ)) / Real.sinh (√(2 * lam) * r)) *
          (d / (2 * lam + d)) ∧
      exaBPhi1 r hr 1 c 1 d x = (r - (x : ℝ)) / r ∧
      exaBPhi2 r hr 1 c 1 d x = (x : ℝ) / r := by
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hsinh : Real.sinh (√(2 * lam) * r) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hs hr)).ne'
  have hdet : exaDet 1 c 1 d r lam =
      -2 * ((2 * lam + d) * (2 * lam + c)) * Real.sinh (√(2 * lam) * r) := by
    have h := half_exaDet_eq (p := 1) (c := c) (q := 1) (d := d) (r := r) hlam.le; linarith
  have hdet1 : exaDet1 1 d r lam (x : ℝ) =
      -2 * (2 * lam + d) * Real.sinh (√(2 * lam) * (r - (x : ℝ))) := by
    have h := half_exaDet1_eq 1 d r lam (x : ℝ); linarith
  have hdet2 : exaDet2 1 c lam (x : ℝ) =
      -2 * (2 * lam + c) * Real.sinh (√(2 * lam) * (x : ℝ)) := by
    have h := half_exaDet2_eq 1 c lam (x : ℝ); linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exaBEll1_apply, hdet, hdet1]; field_simp [hsinh]
  · rw [exaBEll2_apply, hdet, hdet2]; field_simp [hsinh]
  · rw [exaBPhi1_apply, exaBMassDenom_def]; field_simp [hc.ne', hd.ne', hr.ne']; ring
  · rw [exaBPhi2_apply, exaBMassDenom_def]; field_simp [hc.ne', hd.ne', hr.ne']; ring

/-- Factored interior forms for `p = q = 1`. -/
theorem exaBEll_one_one_factored {r : ℝ} (hr : 0 < r) {c d lam : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hlam : 0 < lam) (x : IntervalI r) :
    ((x : ℝ) < r → exaBEll1 r hr 1 c 1 d lam x =
      ((r - (x : ℝ)) / r) *
        ((r / (r - (x : ℝ))) *
          (Real.sinh (√(2 * lam) * (r - (x : ℝ))) / Real.sinh (√(2 * lam) * r))) *
        (c / (2 * lam + c))) ∧
    (0 < (x : ℝ) → exaBEll2 r hr 1 c 1 d lam x =
      ((x : ℝ) / r) *
        ((r / (x : ℝ)) *
          (Real.sinh (√(2 * lam) * (x : ℝ)) / Real.sinh (√(2 * lam) * r))) *
        (d / (2 * lam + d))) := by
  obtain ⟨h1, h2, -, -⟩ := exaBEll_one_one hr hc hd hlam x
  exact ⟨fun hxr ↦ by rw [h1]; field_simp [hr.ne', (sub_pos.mpr hxr).ne'],
    fun hx0 ↦ by rw [h2]; field_simp [hr.ne', hx0.ne']⟩

/-- Repaired formulas for elementary left exit and elastic right reflection
(`p = 1, q = 0, c, d > 0`). -/
theorem exaBEll_one_zero {r : ℝ} (hr : 0 < r) {c d lam : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hlam : 0 < lam) (x : IntervalI r) :
    let den := d * Real.sinh (√(2 * lam) * r) + √(2 * lam) * Real.cosh (√(2 * lam) * r)
    exaBEll1 r hr 1 c 0 d lam x =
        ((d * Real.sinh (√(2 * lam) * (r - (x : ℝ))) +
          √(2 * lam) * Real.cosh (√(2 * lam) * (r - (x : ℝ)))) / den) * (c / (2 * lam + c)) ∧
      exaBEll2 r hr 1 c 0 d lam x = (d * Real.sinh (√(2 * lam) * (x : ℝ))) / den ∧
      exaBPhi1 r hr 1 c 0 d x = (1 + d * (r - (x : ℝ))) / (1 + d * r) := by
  intro den
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < den := add_pos_of_nonneg_of_pos
    (mul_nonneg hd.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le)))
    (mul_pos hs (Real.cosh_pos _))
  have hdet : exaDet 1 c 0 d r lam = -2 * (2 * lam + c) * den := by
    have h := half_exaDet_eq (p := 1) (c := c) (q := 0) (d := d) (r := r) hlam.le
    dsimp [den]; linarith
  have hdet1 : exaDet1 0 d r lam (x : ℝ) = -2 * (d * Real.sinh (√(2 * lam) * (r - (x : ℝ))) +
      √(2 * lam) * Real.cosh (√(2 * lam) * (r - (x : ℝ)))) := by
    have h := half_exaDet1_eq 0 d r lam (x : ℝ); linarith
  have hdet2 : exaDet2 1 c lam (x : ℝ) = -2 * (2 * lam + c) * Real.sinh (√(2 * lam) * (x : ℝ)) := by
    have h := half_exaDet2_eq 1 c lam (x : ℝ); linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [exaBEll1_apply, hdet, hdet1]; field_simp [hden_pos.ne']
  · rw [exaBEll2_apply, hdet, hdet2]; field_simp [hden_pos.ne']
  · rw [exaBPhi1_apply, exaBMassDenom_def]; field_simp [hc.ne']; ring

/-- Erratum witness for the `p = 1, q = 0` displayed `ℓ^1` formula (omitted `d sinh` term). -/
theorem exaBEll1_one_zero_erratum_ne {r : ℝ} (hr : 0 < r) {c d lam : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hlam : 0 < lam) :
    let den := d * Real.sinh (√(2 * lam) * r) + √(2 * lam) * Real.cosh (√(2 * lam) * r)
    exaBEll1 r hr 1 c 0 d lam (intervalZero r hr) ≠
      (√(2 * lam) * Real.cosh (√(2 * lam) * r) / den) * (c / (2 * lam + c)) := by
  intro den heq
  obtain ⟨h1, -, -⟩ := exaBEll_one_zero hr hc hd hlam (intervalZero r hr)
  rw [h1] at heq
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < den := add_pos_of_nonneg_of_pos
    (mul_nonneg hd.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le)))
    (mul_pos hs (Real.cosh_pos _))
  have hsinh : 0 < d * Real.sinh (√(2 * lam) * r) :=
    mul_pos hd (Real.sinh_pos_iff.mpr (mul_pos hs hr))
  simp only [intervalZero_coe, sub_zero] at heq
  have hc1 := mul_right_cancel₀ (div_pos hc (by positivity : 0 < 2 * lam + c)).ne' heq
  have hc2 := div_eq_div_iff hden_pos.ne' hden_pos.ne' |>.mp hc1
  linarith [mul_pos hsinh hden_pos]

/-- Erratum witness for the `p = 1, q = 0` displayed `ℓ^2` formula (omitted `d` factor). -/
theorem exaBEll2_one_zero_erratum_ne {r : ℝ} (hr : 0 < r) {c d lam : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hd1 : d ≠ 1) (hlam : 0 < lam) :
    let den := d * Real.sinh (√(2 * lam) * r) + √(2 * lam) * Real.cosh (√(2 * lam) * r)
    exaBEll2 r hr 1 c 0 d lam (intervalRight r hr) ≠ Real.sinh (√(2 * lam) * r) / den := by
  intro den heq
  obtain ⟨-, h2, -⟩ := exaBEll_one_zero hr hc hd hlam (intervalRight r hr)
  rw [h2] at heq
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < den := add_pos_of_nonneg_of_pos
    (mul_nonneg hd.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le)))
    (mul_pos hs (Real.cosh_pos _))
  have hmul := (div_eq_div_iff hden_pos.ne' hden_pos.ne').mp heq
  simp only [intervalRight_coe] at hmul
  have hsinh : Real.sinh (√(2 * lam) * r) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hs hr)).ne'
  have hmul' : d * (Real.sinh (√(2 * lam) * r) * den) =
      1 * (Real.sinh (√(2 * lam) * r) * den) := by linarith
  exact hd1 (mul_right_cancel₀ (mul_ne_zero hsinh hden_pos.ne') hmul')

/-- Degenerate one-exit case: elastic at `0`, reflecting at `r` (`p = q = d = 0, c > 0`). -/
theorem exaBEll_tdg {r : ℝ} (hr : 0 < r) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : IntervalI r) :
    exaBEll2 r hr 0 c 0 0 lam = 0 ∧
      exaBEll1 r hr 0 c 0 0 lam x =
        (Real.cosh (√(2 * lam) * ((x : ℝ) - r)) / Real.cosh (√(2 * lam) * r)) *
          reflectedElasticKernel c r lam ∧
      exaBEll1 r hr 0 c 0 0 lam = lifetimeExitLaw (exaBResolvent r hr 0 c 0 0) lam ∧
      HasRegularFellerBoundary (exaBResolvent r hr 0 c 0 0) 1 := by
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < c * Real.cosh (√(2 * lam) * r) + √(2 * lam) * Real.sinh (√(2 * lam) * r) :=
    add_pos_of_pos_of_nonneg (mul_pos hc (Real.cosh_pos _))
      (mul_nonneg hs.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le)))
  have hdet : exaDet 0 c 0 0 r lam = -2 * √(2 * lam) *
      (c * Real.cosh (√(2 * lam) * r) + √(2 * lam) * Real.sinh (√(2 * lam) * r)) := by
    have h := half_exaDet_eq (p := 0) (c := c) (q := 0) (d := 0) (r := r) hlam.le
    have hsq : √(2 * lam) * √(2 * lam) = 2 * lam := Real.mul_self_sqrt (by positivity)
    linear_combination 2 * h + 2 * Real.sinh (√(2 * lam) * r) * hsq
  have hdet1 : exaDet1 0 0 r lam (x : ℝ) =
      -2 * √(2 * lam) * Real.cosh (√(2 * lam) * (r - (x : ℝ))) := by
    have h := half_exaDet1_eq 0 0 r lam (x : ℝ); linarith
  have h2 : exaBEll2 r hr 0 c 0 0 lam = 0 := by ext y; simp [exaBEll2_apply]
  refine ⟨h2, ?_, ?_, (hasRegularFellerBoundary_exaBResolvent_one_left hr
    (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) hc zero_lt_one).2⟩
  · rw [exaBEll1_apply, hdet, hdet1, reflectedElasticKernel_def,
      show √(2 * lam) * ((x : ℝ) - r) = -(√(2 * lam) * (r - (x : ℝ))) by ring, Real.cosh_neg]
    field_simp [hs.ne', (Real.cosh_pos _).ne', hden_pos.ne']
  · have hlife := lifetimeExitLaw_exaBResolvent hr (left_mem_Icc.mpr zero_le_one)
      (left_mem_Icc.mpr zero_le_one) hc.le le_rfl hlam
    rw [h2, add_zero] at hlife; exact hlife.symm

/-- Small-`λ` limit `ℓ_λ^1(x) → 1` in the `p = q = d = 0, c > 0` case. -/
theorem tendsto_exaBEll1_tdg {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) (x : IntervalI r) :
    Tendsto (fun lam : ℝ ↦ exaBEll1 r hr 0 c 0 0 lam x) (𝓝[>] 0) (𝓝 1) := by
  have hM : exaBMassDenom 0 c 0 0 r ≠ 0 := by rw [exaBMassDenom_def]; linarith
  have ht := (tendsto_exaBEll_nhdsGT_zero hr hM x).1
  rwa [show exaBPhi1 r hr 0 c 0 0 x = 1 from by
    rw [exaBPhi1_apply, exaBMassDenom_def]; field_simp [hc.ne']; ring] at ht

/-- Exceptional `p = q = 1, d = 0, c > 0` case: explicit formulas, true `(r - x)/r` limit,
erratum counterexample, affine kernel, and non-unique excessive representations. -/
theorem exaBEll_sheep {r : ℝ} (hr : 0 < r) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : IntervalI r) :
    exaBEll2 r hr 1 c 1 0 lam = 0 ∧
      exaBEll1 r hr 1 c 1 0 lam x =
        c * Real.sinh (√(2 * lam) * (r - (x : ℝ))) /
          ((2 * lam + c) * Real.sinh (√(2 * lam) * r)) ∧
      exaBEll1 r hr 1 c 1 0 lam = lifetimeExitLaw (exaBResolvent r hr 1 c 1 0) lam := by
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hsinh : Real.sinh (√(2 * lam) * r) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hs hr)).ne'
  have hdet : exaDet 1 c 1 0 r lam =
      -2 * ((2 * lam) * (2 * lam + c)) * Real.sinh (√(2 * lam) * r) := by
    have h := half_exaDet_eq (p := 1) (c := c) (q := 1) (d := 0) (r := r) hlam.le; linarith
  have hdet1 : exaDet1 1 0 r lam (x : ℝ) =
      -2 * (2 * lam) * Real.sinh (√(2 * lam) * (r - (x : ℝ))) := by
    have h := half_exaDet1_eq 1 0 r lam (x : ℝ); linarith
  have h2 : exaBEll2 r hr 1 c 1 0 lam = 0 := by ext y; simp [exaBEll2_apply]
  refine ⟨h2, ?_, ?_⟩
  · rw [exaBEll1_apply, hdet, hdet1]; field_simp [hsinh, hlam.ne']
  · have hlife := lifetimeExitLaw_exaBResolvent hr (right_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) hc.le le_rfl hlam
    rw [h2, add_zero] at hlife; exact hlife.symm

/-- True small-`λ` limit `ℓ_λ^1(x) → (r - x) / r` in the `p = q = 1, d = 0, c > 0` case. -/
theorem tendsto_exaBEll1_sheep {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) (x : IntervalI r) :
    Tendsto (fun lam : ℝ ↦ exaBEll1 r hr 1 c 1 0 lam x) (𝓝[>] 0) (𝓝 ((r - (x : ℝ)) / r)) := by
  have hs_lim : Tendsto (fun lam : ℝ ↦ √(2 * lam)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : Continuous (fun lam : ℝ ↦ √(2 * lam)) := by fun_prop
      have ht0 :=
        (hc0.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [mul_zero, Real.sqrt_zero] at ht0
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact Real.sqrt_pos.mpr (by positivity)
  have hratio : ∀ a : ℝ, Tendsto (fun u : ℝ ↦ Real.sinh (u * a) / u) (𝓝[>] 0) (𝓝 a) := fun a ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh (u * a)) a 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const a).sinh).congr_deriv (by simp)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun u (hu : 0 < u) ↦
        Set.mem_compl_singleton_iff.mpr hu.ne')
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [div_eq_inv_mul]
  have hsinh_lim : Tendsto (fun lam : ℝ ↦ Real.sinh (√(2 * lam) * (r - (x : ℝ))) /
      Real.sinh (√(2 * lam) * r)) (𝓝[>] 0) (𝓝 ((r - (x : ℝ)) / r)) := by
    have hdiv := ((hratio (r - (x : ℝ))).div (hratio r) hr.ne').comp hs_lim
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsr : Real.sinh (√(2 * lam) * r) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hr)).ne'
    simp only [Function.comp_def, Pi.div_apply]; field_simp [hs, hsr]
  have hfac : Tendsto (fun lam : ℝ ↦ c / (2 * lam + c)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun lam : ℝ ↦ c / (2 * lam + c)) 0 :=
      continuousAt_const.div (by fun_prop) (by linarith)
    simpa [hc.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hfac.mul hsinh_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hsr : Real.sinh (√(2 * lam) * r) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hr)).ne'
  rw [(exaBEll_sheep hr hc hlam x).2.1]; field_simp [hsr, (by positivity : 2 * lam + c ≠ 0)]

/-- Erratum witness for the `p = q = 1, d = 0, c > 0` limit claim: at `x = r`, `ℓ_λ^1(r) = 0`
for all `λ > 0`, so the limit is `0 ≠ 1`. -/
theorem tendsto_exaBEll1_sheep_erratum_ne {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    (∀ lam : ℝ, 0 < lam → exaBEll1 r hr 1 c 1 0 lam (intervalRight r hr) = 0) ∧
      ¬ Tendsto (fun lam : ℝ ↦ exaBEll1 r hr 1 c 1 0 lam (intervalRight r hr)) (𝓝[>] 0) (𝓝 1) := by
  have h0 : ∀ lam : ℝ, 0 < lam → exaBEll1 r hr 1 c 1 0 lam (intervalRight r hr) = 0 :=
    fun lam hlam ↦ by simp [(exaBEll_sheep hr hc hlam (intervalRight r hr)).2.1, intervalRight_coe]
  refine ⟨h0, fun ht ↦ ?_⟩
  have ht0 := tendsto_exaBEll1_sheep hr hc (intervalRight r hr)
  simp only [intervalRight_coe, sub_self, zero_div] at ht0
  exact zero_ne_one (tendsto_nhds_unique ht0 ht)

/-- Non-uniqueness of excessive representation in the `p = q = 1, d = 0, c > 0` case:
every `x ↦ α x` lies in `ker A`, and every `ϕ_α(x) = 1 - α x` (`0 ≤ α ≤ 1 / r`) is excessive
with `excessiveExitLaw R ϕ_α = ℓ^1`. -/
theorem sheep_nonunique_excessive {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    let lin : C(IntervalI r, ℝ) := ⟨fun x ↦ α * (x : ℝ), by fun_prop⟩
    let phiAlpha : C(IntervalI r, ℝ) := ⟨fun x ↦ 1 - α * (x : ℝ), by fun_prop⟩
    lin ∈ (exaBGenerator r hr 1 c 1 0).ker ∧
      (α ∈ Set.Icc 0 (1 / r) →
        IsExcessive (exaBResolvent r hr 1 c 1 0) phiAlpha ∧
        ∀ lam : ℝ, 0 < lam →
          excessiveExitLaw (exaBResolvent r hr 1 c 1 0) phiAlpha lam =
            exaBEll1 r hr 1 c 1 0 lam) ∧
      ∀ κ : ℕ, ¬ HasRegularFellerBoundary (exaBResolvent r hr 1 c 1 0) κ := by
  intro lin phiAlpha
  have hlin_build := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun x : ℝ ↦ α * x) (F' := fun _ ↦ α) (F'' := fun _ ↦ 0)
    (fun x ↦ ((hasDerivAt_id x).const_mul α).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x α) continuous_const
  dsimp only at hlin_build
  rw [show (⟨fun x : IntervalI r ↦ α * (x : ℝ), _⟩ : C(IntervalI r, ℝ)) = lin from
    ContinuousMap.ext fun _ ↦ rfl] at hlin_build
  have hlin_mem : lin ∈ (exaBGenerator r hr 1 c 1 0).domain := by
    refine ⟨hlin_build.1, ?_, ?_⟩
    · rw [exaBF1_def, hlin_build.2.2, hlin_build.2.1]; simp [lin, intervalZero_coe]
    · rw [exaBF2_def, hlin_build.2.2, hlin_build.2.1]; simp
  have hlin_ker : lin ∈ (exaBGenerator r hr 1 c 1 0).ker := LinearPMap.mem_ker_iff.mpr
    ⟨⟨lin, hlin_mem⟩, rfl, ContinuousMap.ext fun x ↦ by
      rw [exaBGenerator_apply_apply,
        show (⟨lin, hlin_mem⟩ : (exaBGenerator r hr 1 c 1 0).domain).1 = lin from rfl,
        hlin_build.2.2 x, mul_zero, ContinuousMap.zero_apply]⟩
  refine ⟨hlin_ker, fun hα ↦ ?_, fun κ ↦ not_hasRegularFellerBoundary_of_massDenom_zero hr
    (right_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hc.le le_rfl
    (by simp [exaBMassDenom_def]) κ⟩
  have hphi_0 : 0 ≤ phiAlpha := ContinuousMap.zero_le_iff.mpr fun x ↦ by
    change 0 ≤ 1 - α * (x : ℝ)
    have hmul : α * (x : ℝ) ≤ (1 / r) * r :=
      mul_le_mul hα.2 x.2.2 x.2.1 (div_nonneg zero_le_one hr.le)
    rw [one_div_mul_cancel hr.ne'] at hmul; linarith
  have hphi_1 : phiAlpha ≤ 1 := ContinuousMap.le_one_iff.mpr fun x ↦ by
    change 1 - α * (x : ℝ) ≤ 1; linarith [mul_nonneg hα.1 x.2.1]
  have hphi_exit : ∀ lam : ℝ, 0 < lam →
      excessiveExitLaw (exaBResolvent r hr 1 c 1 0) phiAlpha lam = exaBEll1 r hr 1 c 1 0 lam := by
    intro lam hlam
    have haff := exaBResolvent_affine_exit hr (right_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) hc.le le_rfl hlam 1 (-α)
    dsimp only at haff
    have hphi_eq : (⟨fun x : IntervalI r ↦ (1 : ℝ) + (-α) * (x : ℝ), by fun_prop⟩ :
        C(IntervalI r, ℝ)) = phiAlpha := by ext x; simp [phiAlpha, sub_eq_add_neg]
    have hb := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
      (F := fun x : ℝ ↦ 1 - α * x) (F' := fun _ ↦ -α) (F'' := fun _ ↦ 0)
      (fun x ↦ (((hasDerivAt_id x).const_mul α).const_sub 1).congr_deriv (by ring))
      (fun x ↦ hasDerivAt_const x (-α)) continuous_const
    dsimp only at hb
    rw [show (⟨fun x : IntervalI r ↦ (1 : ℝ) - α * (x : ℝ), _⟩ : C(IntervalI r, ℝ)) = phiAlpha from
      ContinuousMap.ext fun _ ↦ rfl] at hb
    have hF1 : exaBF1 r hr 1 c phiAlpha = c := by
      rw [exaBF1_def, hb.2.2, hb.2.1]; simp [phiAlpha, intervalZero_coe]
    have hF2 : exaBF2 r hr 1 0 phiAlpha = 0 := by
      rw [exaBF2_def, hb.2.2, hb.2.1]; simp
    rw [hphi_eq, hF1, hF2] at haff
    ext x; simp [haff, exaBEll1_apply]
  refine ⟨⟨hphi_0, hphi_1, fun lam hlam ↦ ?_⟩, hphi_exit⟩
  have hnn := (exaBEll_nonneg hr (right_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) hc.le le_rfl hlam).1
  rw [← hphi_exit lam hlam, excessiveExitLaw_def] at hnn
  exact sub_nonneg.mp hnn

/-- Two-component state-space family indexing `Fin 2` (`false`) and `IntervalI r` (`true`). -/
abbrev exaBPart (r : ℝ) : Bool → Type := Bool.rec (Fin 2) (IntervalI r)

instance (r : ℝ) : ∀ b : Bool, TopologicalSpace (exaBPart r b)
  | false => (inferInstance : TopologicalSpace (Fin 2))
  | true => (inferInstance : TopologicalSpace (IntervalI r))

instance (r : ℝ) : ∀ b : Bool, CompactSpace (exaBPart r b)
  | false => (inferInstance : CompactSpace (Fin 2))
  | true => (inferInstance : CompactSpace (IntervalI r))

instance (r : ℝ) : ∀ b : Bool, MeasurableSpace (exaBPart r b)
  | false => (inferInstance : MeasurableSpace (Fin 2))
  | true => (inferInstance : MeasurableSpace (IntervalI r))

instance (r : ℝ) : ∀ b : Bool, OpensMeasurableSpace (exaBPart r b)
  | false => (inferInstance : OpensMeasurableSpace (Fin 2))
  | true => (inferInstance : OpensMeasurableSpace (IntervalI r))

/-- Topological equivalence between `IntervalI r ⊕ Fin 2` and `Σ b : Bool, exaBPart r b`. -/
@[expose] def exaBSigmaEquiv (r : ℝ) : IntervalI r ⊕ Fin 2 ≃ₜ Σ b : Bool, exaBPart r b where
  toFun := Sum.elim (Sigma.mk (β := exaBPart r) true) (Sigma.mk (β := exaBPart r) false)
  invFun := fun ⟨b, z⟩ ↦ match b, z with | true, x => Sum.inl x | false, k => Sum.inr k
  left_inv := by rintro (x | k) <;> rfl
  right_inv := by rintro ⟨true | false, z⟩ <;> rfl
  continuous_toFun := Continuous.sumElim
    (continuous_sigmaMk (σ := exaBPart r)) (continuous_sigmaMk (σ := exaBPart r))
  continuous_invFun := continuous_sigma fun
    | true => continuous_inl
    | false => continuous_inr

/-- Pure holding resolvent `R_λ f = λ⁻¹ f` on the two-point trap space `Fin 2`. -/
@[expose] def fin2ZeroResolvent (lam : ℝ) : C(Fin 2, ℝ) →L[ℝ] C(Fin 2, ℝ) :=
  if 0 < lam then lam⁻¹ • ContinuousLinearMap.id ℝ C(Fin 2, ℝ) else 0

private lemma isFellerResolvent_fin2ZeroResolvent : IsFellerResolvent fin2ZeroResolvent := by
  refine ⟨fun lam hlam ↦ ?_, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, fun lam hlam ↦ ?_⟩
  · simp only [fin2ZeroResolvent, hlam, ↓reduceIte]
    intro f hf; rw [ContinuousMap.zero_le_iff]; intro k
    simpa using mul_nonneg (inv_nonneg.mpr hlam.le) (ContinuousMap.zero_le_iff.mp hf k)
  · simp only [fin2ZeroResolvent, hlam, hmu, ↓reduceIte]
    ext f k
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [hlam.ne', hmu.ne']
  · have hev : (fun lam : ℝ ↦ lam • fin2ZeroResolvent lam f) =ᶠ[atTop] fun _ ↦ f := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
      ext k
      simp only [ContinuousMap.smul_apply, smul_eq_mul, fin2ZeroResolvent, hlam, ↓reduceIte,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    exact tendsto_const_nhds.congr' hev.symm
  · rw [ContinuousMap.le_def]; intro k
    simp only [ContinuousMap.smul_apply, smul_eq_mul, fin2ZeroResolvent, hlam, ↓reduceIte,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousMap.one_apply, mul_one]
    rw [mul_inv_cancel₀ hlam.ne']

/-- Equivalence between `exaBConcatResolvent` on `IntervalI r ⊕ Fin 2` and
`concatResolvent` on `Σ b : Bool, exaBPart r b` when
`0 < c, 0 < d, 0 ≤ c' ≤ c, 0 ≤ d' ≤ d`. -/
theorem exaBConcatResolvent_eq_concatResolvent {r : ℝ} (hr : 0 < r) {p c c' q d d' : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc : 0 < c) (hc'0 : 0 ≤ c') (hc'c : c' ≤ c)
    (hd : 0 < d) (hd'0 : 0 ≤ d') (hd'd : d' ≤ d)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r ⊕ Fin 2, ℝ))
    (z : IntervalI r ⊕ Fin 2) :
    let κ : Bool → ℕ := Bool.rec 0 2
    let R : ∀ b, ℝ → C(exaBPart r b, ℝ) →L[ℝ] C(exaBPart r b, ℝ) :=
      Bool.rec (motive := fun b ↦ ℝ → C(exaBPart r b, ℝ) →L[ℝ] C(exaBPart r b, ℝ))
        fin2ZeroResolvent (exaBResolvent r hr p c q d)
    let ℓ : ∀ b, Fin (κ b) → ℝ → C(exaBPart r b, ℝ) :=
      Bool.rec (motive := fun b ↦ Fin (κ b) → ℝ → C(exaBPart r b, ℝ))
        (fun j ↦ Fin.elim0 j)
        (fun j ↦ if j = 0 then exaBEll1 r hr p c q d else exaBEll2 r hr p c q d)
    let μ : (Σ b, Fin (κ b)) → Measure (Σ b, exaBPart r b) := fun
      | ⟨true, ⟨0, _⟩⟩ => ((c' / c).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 0⟩
      | ⟨true, ⟨1, _⟩⟩ => ((d' / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 1⟩
      | ⟨false, j⟩ => Fin.elim0 j
    let instF : ∀ m, IsFiniteMeasure (μ m) := fun
      | ⟨true, ⟨0, _⟩⟩ => inferInstance
      | ⟨true, ⟨1, _⟩⟩ => inferInstance
      | ⟨false, j⟩ => Fin.elim0 j
    exaBConcatResolvent r hr p c c' q d d' lam g z =
      @concatResolvent Bool _ (exaBPart r) _ _ _ _ κ R ℓ μ instF lam
        (g.comp (exaBSigmaEquiv r).symm) (exaBSigmaEquiv r z) := by
  intro κ R ℓ μ instF
  have : OpensMeasurableSpace (Σ b, exaBPart r b) := opensMeasurableSpace_sigma (exaBPart r)
  have hR_all : ∀ b, IsFellerResolvent (R b) := by
    rintro (false | true)
    · exact isFellerResolvent_fin2ZeroResolvent
    · exact (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc.le hd.le).1
  have hμ_le : ∀ b, μ b Set.univ ≤ 1 := by
    rintro ⟨b, j⟩; cases b
    · exact Fin.elim0 j
    · fin_cases j
      · simpa [μ, smul_apply] using
          Real.toNNReal_le_one.mpr (div_le_one_of_le₀ hc'c hc.le)
      · simpa [μ, smul_apply] using
          Real.toNNReal_le_one.mpr (div_le_one_of_le₀ hd'd hd.le)
  have hℓ_nn : ∀ b j, 0 ≤ ℓ b j lam := fun b j ↦ by
    cases b
    · exact Fin.elim0 j
    · fin_cases j
      · exact (exaBEll_nonneg hr hp hq hc.le hd.le hlam).1
      · exact (exaBEll_nonneg hr hp hq hc.le hd.le hlam).2
  have hℓ_sum : ∀ b, ∑ j : Fin (κ b), ℓ b j lam = lifetimeExitLaw (R b) lam := by
    rintro (false | true)
    · ext k
      change (0 : C(Fin 2, ℝ)) k = lifetimeExitLaw fin2ZeroResolvent lam k
      rw [lifetimeExitLaw_def]
      simp [fin2ZeroResolvent, hlam, mul_inv_cancel₀ hlam.ne']
    · change ∑ j : Fin 2, ℓ true j lam = lifetimeExitLaw (exaBResolvent r hr p c q d) lam
      rw [Fin.sum_univ_two]
      exact (lifetimeExitLaw_exaBResolvent hr hp hq hc.le hd.le hlam).symm
  let f : C(Σ b, exaBPart r b, ℝ) := g.comp (exaBSigmaEquiv r).symm
  have hN0 : ∀ u : (Σ b, Fin (κ b)) → ℝ,
      @concatConsistencyOp Bool _ (exaBPart r) _ _ _ _ κ ℓ μ instF lam u = 0 := fun u ↦ by
    ext ⟨b, j⟩; cases b
    · exact Fin.elim0 j
    · rw [@concatConsistencyOp_apply Bool _ (exaBPart r) _ _ _ _ κ ℓ μ instF lam u ⟨true, j⟩,
        Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases i
      · exact Finset.sum_eq_zero fun m _ ↦ Fin.elim0 m
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        fin_cases j
        · change u ⟨true, m⟩ * ∫ p, sigmaExtend (exaBPart r) true (ℓ true m lam) p
              ∂(((c' / c).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 0⟩) = 0
          rw [integral_smul_nnreal_measure,
            integral_dirac' _ _ (Continuous.stronglyMeasurable (ContinuousMap.continuous _)),
            sigmaExtend_apply_ne (exaBPart r) _ (0 : Fin 2) Bool.false_ne_true,
            smul_zero, mul_zero]
        · change u ⟨true, m⟩ * ∫ p, sigmaExtend (exaBPart r) true (ℓ true m lam) p
              ∂(((d' / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 1⟩) = 0
          rw [integral_smul_nnreal_measure,
            integral_dirac' _ _ (Continuous.stronglyMeasurable (ContinuousMap.continuous _)),
            sigmaExtend_apply_ne (exaBPart r) _ (1 : Fin 2) Bool.false_ne_true,
            smul_zero, mul_zero]
  have hcoeff : @concatCoeff Bool _ (exaBPart r) _ _ _ _ κ R ℓ μ instF lam f =
      @concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f := by
    obtain ⟨u, ⟨hu_eq, hu_inv, _⟩, _⟩ := @existsUnique_concatConsistency Bool _ (exaBPart r)
      _ _ _ _ κ R ℓ μ instF hR_all hμ_le lam hlam hℓ_nn hℓ_sum
      (@concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f)
    rw [concatCoeff_def, ← hu_inv, hu_eq, hN0, add_zero]
  have hdu_true : ∀ x : IntervalI r,
      disjointUnionResolvent (S := exaBPart r) R lam f ⟨true, x⟩ =
        exaBResolvent r hr p c q d lam (exaBInlRestrict r g) x := fun x ↦ by
    rw [disjointUnionResolvent_apply_sigmaMk (S := exaBPart r) R lam f true x]
    congr 2
  have hdu_false : ∀ k : Fin 2,
      disjointUnionResolvent (S := exaBPart r) R lam f ⟨false, k⟩ = g (Sum.inr k) / lam :=
    fun k ↦ by
      rw [disjointUnionResolvent_apply_sigmaMk (S := exaBPart r) R lam f false k]
      change fin2ZeroResolvent lam (sigmaRestrict (exaBPart r) false f) k = _
      simp [fin2ZeroResolvent, hlam, div_eq_mul_inv, mul_comm, f, exaBSigmaEquiv]
  have hrhs0 : @concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f ⟨true, 0⟩ =
      (c' / c) * (g (Sum.inr 0) / lam) := by
    rw [@concatRHS_apply Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f ⟨true, 0⟩]
    change ∫ p, disjointUnionResolvent (S := exaBPart r) R lam f p
        ∂(((c' / c).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 0⟩) = _
    rw [integral_smul_nnreal_measure,
      integral_dirac' _ _ (Continuous.stronglyMeasurable (ContinuousMap.continuous _)),
      hdu_false 0, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg hc'0 hc.le)]
  have hrhs1 : @concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f ⟨true, 1⟩ =
      (d' / d) * (g (Sum.inr 1) / lam) := by
    rw [@concatRHS_apply Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f ⟨true, 1⟩]
    change ∫ p, disjointUnionResolvent (S := exaBPart r) R lam f p
        ∂(((d' / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, 1⟩) = _
    rw [integral_smul_nnreal_measure,
      integral_dirac' _ _ (Continuous.stronglyMeasurable (ContinuousMap.continuous _)),
      hdu_false 1, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg hd'0 hd.le)]
  rw [@concatResolvent_apply Bool _ (exaBPart r) _ _ _ _ κ R ℓ μ instF lam f, hcoeff]
  have hsum_eval : ∀ w : Σ b, exaBPart r b,
      (∑ m : Σ b, Fin (κ b),
        (@concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f m) •
          sigmaExtend (exaBPart r) m.1 (ℓ m.1 m.2 lam)) w =
      ((c' / c) * (g (Sum.inr 0) / lam)) *
          sigmaExtend (exaBPart r) true (exaBEll1 r hr p c q d lam) w +
        ((d' / d) * (g (Sum.inr 1) / lam)) *
          sigmaExtend (exaBPart r) true (exaBEll2 r hr p c q d lam) w := fun w ↦ by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sigma]
    have hfalse0 : (∑ j : Fin (κ false),
        @concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f ⟨false, j⟩ *
          sigmaExtend (exaBPart r) false (ℓ false j lam) w) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
    simp only [Fintype.sum_bool, hfalse0, add_zero]
    rw [Fin.sum_univ_two, hrhs0, hrhs1]; rfl
  rcases z with x | k
  · change exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inl x) =
      (disjointUnionResolvent (S := exaBPart r) R lam f +
        ∑ m : Σ b, Fin (κ b), (@concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f m) •
          sigmaExtend (exaBPart r) m.1 (ℓ m.1 m.2 lam)) ⟨true, x⟩
    rw [ContinuousMap.add_apply, hsum_eval ⟨true, x⟩, hdu_true x,
      exaBConcatResolvent_eq_ell r hr p hc.ne' c' q hd.ne' d' hlam g x,
      exaBConcatResolvent_of_pos r hr p c c' q d d' hlam, exaBConcatResolventOp_apply_inr,
      exaBConcatResolventOp_apply_inr,
      sigmaExtend_apply_same (exaBPart r) true (exaBEll1 r hr p c q d lam) x,
      sigmaExtend_apply_same (exaBPart r) true (exaBEll2 r hr p c q d lam) x]; ring
  · change exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inr k) =
      (disjointUnionResolvent (S := exaBPart r) R lam f +
        ∑ m : Σ b, Fin (κ b), (@concatRHS Bool _ (exaBPart r) _ _ _ _ κ R μ instF lam f m) •
          sigmaExtend (exaBPart r) m.1 (ℓ m.1 m.2 lam)) ⟨false, k⟩
    rw [ContinuousMap.add_apply, hsum_eval ⟨false, k⟩, hdu_false k,
      exaBConcatResolvent_of_pos r hr p c c' q d d' hlam, exaBConcatResolventOp_apply_inr,
      sigmaExtend_apply_ne (exaBPart r) (exaBEll1 r hr p c q d lam) k Bool.false_ne_true,
      sigmaExtend_apply_ne (exaBPart r) (exaBEll2 r hr p c q d lam) k Bool.false_ne_true,
      mul_zero, mul_zero, add_zero, add_zero]

end SpecialCases

end Papers.arxiv_2204_09354

end

