module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Andres Rivero, Pierluigi Vellucci, "A
   Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary",
   arXiv:2206.11158, https://arxiv.org/abs/2206.11158, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106890. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2206_11158.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Overlap Integrals, Model Case $0 < t \le 1$, and Quasiconvex Triangle Maximization

This module establishes the analytical lemmas underlying the maximization of step-function inner
products against rectangular waveform and wavelet dictionaries in $L^2(\mathbb{R})$, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11158.cellAtomIntegral`: overlap integral between the `j`-th unit cell and
  a dilated-translated rectangular time-frequency atom, together with exact closed-form
  exponential evaluations (`setIntegral_Icc_exp_zero`, `setIntegral_Icc_exp_ne_zero`,
  `norm_setIntegral_Icc_exp_le`, `cellAtomIntegral_zero_freq`, `norm_cellAtomIntegral_le`).
* `Papers.arxiv_2206_11158.modelCaseH`, `Papers.arxiv_2206_11158.lemma_model_case_le`,
  `Papers.arxiv_2206_11158.lemma_model_case`: two-cell auxiliary function and exact global
  maximization of `‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖` over `0 < t ≤ 1` and
  `(ξ, u) ∈ ℝ²`, attained at `(t, ξ, u) = (1, 0, n₀)`.
* `Papers.arxiv_2206_11158.quasiconvexOn_abs_affine_div_sqrt`,
  `Papers.arxiv_2206_11158.abs_affine_div_sqrt_le_max`: quasiconvexity of
  `t ↦ |A * t + B| / √t` on `(0, ∞)` and endpoint maximization on compact subintervals.
* `Papers.arxiv_2206_11158.psi`, `Papers.arxiv_2206_11158.psiTriangle`,
  `Papers.arxiv_2206_11158.psi_le_vertices_on_triangle`,
  `Papers.arxiv_2206_11158.lemma_psi_triangle_max`: multi-cell overlap functional `ψ_k(s, t)`
  and exact vertex maximization over the triangle `T_k`.
* `Papers.arxiv_2206_11158.norm_inner_zero_freq_eq_psi_of_one_le`,
  `Papers.arxiv_2206_11158.norm_inner_le_psi_of_one_le_of_const_sign`,
  `Papers.arxiv_2206_11158.psi_le_four_corners`: general `t ≥ 1` integer-grid decomposition and
  two-partial-cell corner reduction.

## Source correspondence

* Formalized version: `arXiv:2206.11158v2` (`0templateArxiv.tex`).
* Overlap integral expansion and trigonometric sinc reduction (lines 436–443, 667–685):
  `cellAtomIntegral`, `cellAtomIntegral_eq_setIntegral_Icc`, `setIntegral_Icc_exp_ne_zero`,
  `inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral`.
* Model case `0 < t ≤ 1` (Lemma 2.4, lines 390–500): `modelCaseH`, `modelCaseH_le_max`,
  `sSup_modelCaseH`, `exists_modelCaseH_eq_norm_inner`, `inner_waveformAtomLp_unit_at_int`,
  `lemma_model_case_le`, `lemma_model_case`.
* Quasiconvexity and maximization of `ψ_k` on `T_k` (Lemma 2.5, lines 506–550):
  `quasiconvexOn_abs_affine_div_sqrt`, `psi`, `psiTriangle`, `psi_le_max_endpoints_s`,
  `psi_le_vertices_on_triangle`, `lemma_psi_triangle_max`.
* Grid decomposition for `t ≥ 1` (lines 571–655): `norm_inner_zero_freq_eq_psi_of_one_le`,
  `norm_inner_le_psi_of_one_le_of_const_sign`, `psi_le_four_corners`.
-/

public section

namespace Papers.arxiv_2206_11158

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

/-! ### 1. Cell-Window Overlap Integral and Exact Exponential Integration -/

/-- Overlap integral between the `j`-th unit cell `[j - 1/2, j + 1/2]` and a rectangular
waveform window at scale `t`, frequency `ξ`, and center `u`. -/
noncomputable def cellAtomIntegral (j : ℤ) (t ξ u : ℝ) : ℂ :=
  ∫ x : ℝ, ((rect (x - (j : ℝ)) * rect ((x - u) / t) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))

theorem cellAtomIntegral_def (j : ℤ) (t ξ u : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x : ℝ, ((rect (x - (j : ℝ)) * rect ((x - u) / t) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rfl

/-- Pointwise definitional unfolding of `cellAtomIntegral`. -/
theorem cellAtomIntegral_apply (j : ℤ) (t ξ u : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x : ℝ, ((rect (x - (j : ℝ)) * rect ((x - u) / t) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rfl

/-- For `0 < t`, `cellAtomIntegral j t ξ u` reduces to the Bochner integral of
`exp(2π i ξ x)` over the intersection interval
`[max (j - 1/2) (u - t/2), min (j + 1/2) (u + t/2)]`. -/
theorem cellAtomIntegral_eq_setIntegral_Icc {j : ℤ} {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc (max ((j : ℝ) - 1 / 2) (u - t / 2)) (min ((j : ℝ) + 1 / 2) (u + t / 2)),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rw [cellAtomIntegral_def, ← integral_indicator measurableSet_Icc]
  congr 1
  ext x
  have hj := congr_fun (rect_sub_eq_indicator (j : ℝ)) x
  have hu := congr_fun (rect_sub_div_eq_indicator (u := u) ht) x
  have hinter : Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) ∩
      Set.Icc (u - t / 2) (u + t / 2) =
        Set.Icc (max ((j : ℝ) - 1 / 2) (u - t / 2)) (min ((j : ℝ) + 1 / 2) (u + t / 2)) :=
    Set.Icc_inter_Icc
  by_cases hx : x ∈ Set.Icc (max ((j : ℝ) - 1 / 2) (u - t / 2))
      (min ((j : ℝ) + 1 / 2) (u + t / 2))
  · have hxj : x ∈ Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) := (hinter ▸ hx).1
    have hxu : x ∈ Set.Icc (u - t / 2) (u + t / 2) := (hinter ▸ hx).2
    rw [hj, hu, Set.indicator_of_mem hx, Set.indicator_of_mem hxj, Set.indicator_of_mem hxu]
    simp
  · rw [Set.indicator_of_notMem hx]
    have hnot : ¬ (x ∈ Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) ∧
        x ∈ Set.Icc (u - t / 2) (u + t / 2)) := by
      intro hboth
      exact hx (hinter ▸ hboth)
    rcases not_and_or.mp hnot with hnj | hnu
    · rw [hj, Set.indicator_of_notMem hnj, zero_mul, Complex.ofReal_zero, zero_mul]
    · rw [hu, Set.indicator_of_notMem hnu, mul_zero, Complex.ofReal_zero, zero_mul]

/-- When the `j`-th cell and `[u - t/2, u + t/2]` have at most one point in common, the overlap
integral vanishes. -/
theorem cellAtomIntegral_eq_zero_of_disjoint {j : ℤ} {t : ℝ} (ht : 0 < t) (ξ u : ℝ)
    (hdisj : min ((j : ℝ) + 1 / 2) (u + t / 2) ≤ max ((j : ℝ) - 1 / 2) (u - t / 2)) :
    cellAtomIntegral j t ξ u = 0 := by
  rw [cellAtomIntegral_eq_setIntegral_Icc ht, integral_Icc_eq_integral_Ioc,
    Set.Ioc_eq_empty_of_le hdisj, setIntegral_empty]

/-- Exact integral of `exp(2π i · 0 · x)` over `[a, b]` for `a ≤ b`. -/
theorem setIntegral_Icc_exp_zero {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc a b, Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * (x : ℂ))) =
      ((b - a : ℝ) : ℂ) := by
  simp [Real.volume_real_Icc_of_le hab]

/-- Exact trigonometric evaluation of `∫_{a}^{b} exp(2π i ξ x) dx` for `a ≤ b` and `ξ ≠ 0`. -/
theorem setIntegral_Icc_exp_ne_zero {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0) :
    (∫ x in Set.Icc a b, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      Complex.exp (Real.pi * Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ)) *
        ((Real.sin (Real.pi * ξ * (b - a)) / (Real.pi * ξ) : ℝ) : ℂ) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξℂ : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hξℂ
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
    have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
        (Complex.exp (c * (x : ℂ)) * c / c) x := (h1.cexp).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  set α : ℝ := Real.pi * ξ * (a + b)
  set β : ℝ := Real.pi * ξ * (b - a)
  have hcb : c * (b : ℂ) = (α : ℂ) * Complex.I + (β : ℂ) * Complex.I := by
    simp only [c, α, β]; push_cast; ring
  have hca : c * (a : ℂ) = (α : ℂ) * Complex.I + (-(β : ℂ)) * Complex.I := by
    simp only [c, α, β]; push_cast; ring
  have hmid : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ) =
      (α : ℂ) * Complex.I := by
    simp only [α]; push_cast; ring
  have hdiff : Complex.exp ((β : ℂ) * Complex.I) - Complex.exp ((-(β : ℂ)) * Complex.I) =
      2 * Complex.I * (Real.sin β : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  rw [hcb, hca, hmid, ← sub_div, Complex.exp_add, Complex.exp_add, ← mul_sub, hdiff]
  simp only [c]
  push_cast
  field_simp

/-- Modulus bound `‖∫_{a}^{b} exp(2π i ξ x) dx‖ ≤ b - a` for `a ≤ b`. -/
theorem norm_setIntegral_Icc_exp_le {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    ‖∫ x in Set.Icc a b, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))‖ ≤ b - a := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [Complex.ofReal_zero]
    rw [setIntegral_Icc_exp_zero hab, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [setIntegral_Icc_exp_ne_zero hab hξ, norm_mul]
    have hexp : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ) =
        ((Real.pi * ξ * (a + b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div]
    have hne : |Real.pi * ξ| ≠ 0 :=
      abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hξ)
    have hpos : 0 < |Real.pi * ξ| := abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hξ)
    calc |Real.sin (Real.pi * ξ * (b - a))| / |Real.pi * ξ|
        ≤ |Real.pi * ξ * (b - a)| / |Real.pi * ξ| :=
          div_le_div_of_nonneg_right Real.abs_sin_le_abs hpos.le
      _ = |Real.pi * ξ| * |b - a| / |Real.pi * ξ| := by rw [abs_mul]
      _ = |b - a| := mul_div_cancel_left₀ _ hne
      _ = b - a := abs_of_nonneg (sub_nonneg.mpr hab)

/-- At zero frequency `ξ = 0`, `cellAtomIntegral j t 0 u` equals the overlap length of the `j`-th
unit cell with `[u - t/2, u + t/2]`. -/
theorem cellAtomIntegral_zero_freq {j : ℤ} {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cellAtomIntegral j t 0 u =
      ((max 0 (min ((j : ℝ) + 1 / 2) (u + t / 2) -
        max ((j : ℝ) - 1 / 2) (u - t / 2)) : ℝ) : ℂ) := by
  by_cases hLR : max ((j : ℝ) - 1 / 2) (u - t / 2) ≤ min ((j : ℝ) + 1 / 2) (u + t / 2)
  · rw [cellAtomIntegral_eq_setIntegral_Icc ht]
    simp only [Complex.ofReal_zero]
    rw [setIntegral_Icc_exp_zero hLR, max_eq_right (sub_nonneg.mpr hLR)]
  · push Not at hLR
    rw [cellAtomIntegral_eq_zero_of_disjoint ht 0 u hLR.le,
      max_eq_left (sub_nonpos.mpr hLR.le), Complex.ofReal_zero]

/-- For every frequency `ξ`, `‖cellAtomIntegral j t ξ u‖` is bounded by the interval overlap
length. -/
theorem norm_cellAtomIntegral_le {j : ℤ} {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ‖cellAtomIntegral j t ξ u‖ ≤
      max 0 (min ((j : ℝ) + 1 / 2) (u + t / 2) - max ((j : ℝ) - 1 / 2) (u - t / 2)) := by
  set L := max ((j : ℝ) - 1 / 2) (u - t / 2)
  set R := min ((j : ℝ) + 1 / 2) (u + t / 2)
  by_cases hLR : L ≤ R
  · rw [cellAtomIntegral_eq_setIntegral_Icc ht, max_eq_right (sub_nonneg.mpr hLR)]
    exact norm_setIntegral_Icc_exp_le hLR ξ
  · push Not at hLR
    rw [cellAtomIntegral_eq_zero_of_disjoint ht ξ u hLR.le, norm_zero,
      max_eq_left (sub_nonpos.mpr hLR.le)]

/-- Expansion of `⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ` over any integer interval
`Finset.Icc L R` enclosing `[1, N]`. -/
theorem inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral {N : ℕ} (a : Fin N → ℝ) {L R : ℤ}
    (hL : L ≤ 1) (hR : (N : ℤ) ≤ R) {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ =
      ((1 / Real.sqrt t : ℝ) : ℂ) * ∑ j ∈ Finset.Icc L R,
        (extCoeff a j : ℂ) * cellAtomIntegral j t ξ u := by
  rw [inner_stepFunLpℂ_waveformAtomLp_eq_sum_Icc a ht ξ u]
  simp_rw [← cellAtomIntegral_def]
  congr 1
  refine Finset.sum_subset (Finset.Icc_subset_Icc hL hR) fun j _ hjnot ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hjnot
  rcases hjnot with hjlt | hjgt
  · rw [extCoeff_of_lt_one a hjlt, Complex.ofReal_zero, zero_mul]
  · rw [extCoeff_of_gt a hjgt, Complex.ofReal_zero, zero_mul]

/-! ### 2. Model Case $0 < t \le 1$ -/

/-- Two-cell auxiliary modulus function `modelCaseH aL aR ξ s t` governing the overlap of a
rectangular waveform atom of scale `0 < t ≤ 1` with two adjacent unit cells. -/
noncomputable def modelCaseH (aL aR ξ s t : ℝ) : ℝ :=
  if ξ = 0 then |aL * s + aR * (t - s)| / Real.sqrt t
  else (1 / Real.sqrt t) *
    ‖((aL * (Real.sin (Real.pi * ξ * s) / (Real.pi * ξ)) : ℝ) : ℂ) +
      (aR : ℂ) * Complex.exp (Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) *
        ((Real.sin (Real.pi * ξ * (t - s)) / (Real.pi * ξ) : ℝ) : ℂ)‖

theorem modelCaseH_def (aL aR ξ s t : ℝ) :
    modelCaseH aL aR ξ s t =
      if ξ = 0 then |aL * s + aR * (t - s)| / Real.sqrt t
      else (1 / Real.sqrt t) *
        ‖((aL * (Real.sin (Real.pi * ξ * s) / (Real.pi * ξ)) : ℝ) : ℂ) +
          (aR : ℂ) * Complex.exp (Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) *
            ((Real.sin (Real.pi * ξ * (t - s)) / (Real.pi * ξ) : ℝ) : ℂ)‖ := by
  rfl

/-- Evaluation of `modelCaseH` at zero frequency `ξ = 0`. -/
@[simp, grind =]
theorem modelCaseH_zero_freq (aL aR s t : ℝ) :
    modelCaseH aL aR 0 s t = |aL * s + aR * (t - s)| / Real.sqrt t := by
  simp [modelCaseH]

/-- Evaluation of `modelCaseH` at nonzero frequency `ξ ≠ 0`. -/
theorem modelCaseH_ne_zero_freq (aL aR : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (s t : ℝ) :
    modelCaseH aL aR ξ s t =
      (1 / Real.sqrt t) *
        ‖((aL * (Real.sin (Real.pi * ξ * s) / (Real.pi * ξ)) : ℝ) : ℂ) +
          (aR : ℂ) * Complex.exp (Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) *
            ((Real.sin (Real.pi * ξ * (t - s)) / (Real.pi * ξ) : ℝ) : ℂ)‖ := by
  rw [modelCaseH, ite_eq_right_iff.mpr fun h ↦ absurd h hξ]

private theorem abs_sinc_le_of_nonneg {ξ y : ℝ} (hξ : ξ ≠ 0) (hy : 0 ≤ y) :
    |Real.sin (Real.pi * ξ * y) / (Real.pi * ξ)| ≤ y := by
  have hne : |Real.pi * ξ| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hξ)
  rw [abs_div]
  calc |Real.sin (Real.pi * ξ * y)| / |Real.pi * ξ|
      ≤ |Real.pi * ξ * y| / |Real.pi * ξ| :=
        div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
    _ = |Real.pi * ξ| * |y| / |Real.pi * ξ| := by rw [abs_mul]
    _ = |y| := mul_div_cancel_left₀ _ hne
    _ = y := abs_of_nonneg hy

/-- Sharp upper bound `modelCaseH aL aR ξ s t ≤ max |aR| |aL|` for `0 < t ≤ 1` and `0 ≤ s ≤ t`. -/
theorem modelCaseH_le_max {aL aR ξ s t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s)
    (hst : s ≤ t) : modelCaseH aL aR ξ s t ≤ max |aR| |aL| := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hlin_bound : (|aL| * s + |aR| * (t - s)) / Real.sqrt t ≤ max |aR| |aL| := by
    have hnum : |aL| * s + |aR| * (t - s) ≤ max |aR| |aL| * t := by
      have h1 : |aL| * s ≤ max |aR| |aL| * s :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hs0
      have h2 : |aR| * (t - s) ≤ max |aR| |aL| * (t - s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hts
      linarith
    have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hmax_nn : 0 ≤ max |aR| |aL| := le_trans (abs_nonneg aR) (le_max_left _ _)
    calc (|aL| * s + |aR| * (t - s)) / Real.sqrt t
        ≤ (max |aR| |aL| * t) / Real.sqrt t :=
          div_le_div_of_nonneg_right hnum hsqrt_pos.le
      _ = max |aR| |aL| * (t / Real.sqrt t) := mul_div_assoc _ _ _
      _ = max |aR| |aL| * Real.sqrt t := by rw [Real.div_sqrt]
      _ ≤ max |aR| |aL| * 1 := mul_le_mul_of_nonneg_left hsqrt_le hmax_nn
      _ = max |aR| |aL| := mul_one _
  by_cases hξ : ξ = 0
  · rw [hξ, modelCaseH_zero_freq]
    have htri : |aL * s + aR * (t - s)| ≤ |aL| * s + |aR| * (t - s) := by
      calc |aL * s + aR * (t - s)|
          ≤ |aL * s| + |aR * (t - s)| := abs_add_le _ _
        _ = |aL| * s + |aR| * (t - s) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hts]
    exact le_trans (div_le_div_of_nonneg_right htri hsqrt_pos.le) hlin_bound
  · rw [modelCaseH_ne_zero_freq aL aR hξ s t, one_div_mul_eq_div]
    refine le_trans (div_le_div_of_nonneg_right ?_ hsqrt_pos.le) hlin_bound
    have hexp : (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ) =
        ((Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sinc_le_of_nonneg hξ hs0) (abs_nonneg aL)
    · rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_sinc_le_of_nonneg hξ hts) (abs_nonneg aR)

/-- Evaluation of `modelCaseH` at `(ξ, s, t) = (0, 0, 1)`. -/
theorem modelCaseH_zero_zero_one (aL aR : ℝ) : modelCaseH aL aR 0 0 1 = |aR| := by
  simp

/-- Evaluation of `modelCaseH` at `(ξ, s, t) = (0, 1, 1)`. -/
theorem modelCaseH_zero_one_one (aL aR : ℝ) : modelCaseH aL aR 0 1 1 = |aL| := by
  simp

/-- Exact supremum of `modelCaseH aL aR ξ s t` over `0 < t ≤ 1`, `0 ≤ s ≤ t`, and `ξ ∈ ℝ`. -/
theorem sSup_modelCaseH (aL aR : ℝ) :
    sSup {v : ℝ | ∃ ξ s t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ t ∧ v = modelCaseH aL aR ξ s t} =
      max |aR| |aL| := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total |aR| |aL| with h | h
    · rw [max_eq_right h]
      exact ⟨0, 1, 1, one_pos, le_rfl, zero_le_one, le_rfl, (modelCaseH_zero_one_one aL aR).symm⟩
    · rw [max_eq_left h]
      exact ⟨0, 0, 1, one_pos, le_rfl, le_rfl, zero_le_one, (modelCaseH_zero_zero_one aL aR).symm⟩
  · rintro v ⟨ξ, s, t, ht0, ht1, hs0, hst, rfl⟩
    exact modelCaseH_le_max ht0 ht1 hs0 hst

/-- For any `0 < t ≤ 1` and `ξ u : ℝ`, the inner-product modulus
`‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖` equals `modelCaseH` for two consecutive extended
coefficients of `a`. -/
theorem exists_modelCaseH_eq_norm_inner {N : ℕ} (a : Fin N → ℝ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (ξ u : ℝ) :
    ∃ (n : ℤ) (s : ℝ), 0 ≤ s ∧ s ≤ t ∧
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ =
        modelCaseH (extCoeff a (n - 1)) (extCoeff a n) ξ s t := by
  set n : ℤ := ⌈u - t / 2 + 1 / 2⌉
  have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hleft_gt : (n : ℝ) - 3 / 2 < u - t / 2 := by linarith
  have hleft_le : u - t / 2 ≤ (n : ℝ) - 1 / 2 := by linarith
  have hright_le : u + t / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  let L_idx : ℤ := min 1 (n - 1)
  let R_idx : ℤ := max (N : ℤ) n
  have hsum : ⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ =
      ((1 / Real.sqrt t : ℝ) : ℂ) *
        ((extCoeff a (n - 1) : ℂ) * cellAtomIntegral (n - 1) t ξ u +
          (extCoeff a n : ℂ) * cellAtomIntegral n t ξ u) := by
    rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral a (L := L_idx) (R := R_idx)
      (min_le_left _ _) (le_max_left _ _) ht0 ξ u]
    congr 1
    have hsub : ({n - 1, n} : Finset ℤ) ⊆ Finset.Icc L_idx R_idx := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc, L_idx, R_idx] at hj ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
    · intro j _ hjnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      have hdisj : min ((j : ℝ) + 1 / 2) (u + t / 2) ≤ max ((j : ℝ) - 1 / 2) (u - t / 2) := by
        rcases lt_or_gt_of_ne hjnot.1 with hlt | hgt
        · have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
            have : j ≤ n - 2 := by omega
            exact_mod_cast this
          exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
        · have hjge : (n : ℝ) + 1 ≤ (j : ℝ) := by
            have : n + 1 ≤ j := by omega
            exact_mod_cast this
          exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
      rw [cellAtomIntegral_eq_zero_of_disjoint ht0 ξ u hdisj, mul_zero]
  have hsqrt_nn : 0 ≤ 1 / Real.sqrt t := by positivity
  by_cases hcross : (n : ℝ) - 1 / 2 ≤ u + t / 2
  · set s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    have hs0 : 0 ≤ s := by simp only [s]; linarith
    have hst : s ≤ t := by simp only [s]; linarith
    refine ⟨n, s, hs0, hst, ?_⟩
    have hL1 : max (((n - 1 : ℤ) : ℝ) - 1 / 2) (u - t / 2) = u - t / 2 := by
      push_cast; exact max_eq_right (by linarith)
    have hR1 : min (((n - 1 : ℤ) : ℝ) + 1 / 2) (u + t / 2) = (n : ℝ) - 1 / 2 := by
      have hcast1 : (((n - 1 : ℤ) : ℝ) + 1 / 2) = (n : ℝ) - 1 / 2 := by push_cast; ring
      rw [hcast1]; exact min_eq_left hcross
    have hL2 : max ((n : ℝ) - 1 / 2) (u - t / 2) = (n : ℝ) - 1 / 2 := max_eq_left hleft_le
    have hR2 : min ((n : ℝ) + 1 / 2) (u + t / 2) = u + t / 2 := min_eq_right hright_le
    by_cases hξ : ξ = 0
    · subst hξ
      rw [hsum, modelCaseH_zero_freq, cellAtomIntegral_zero_freq ht0,
        cellAtomIntegral_zero_freq ht0, hL1, hR1, hL2, hR2]
      have hd1 : max 0 ((n : ℝ) - 1 / 2 - (u - t / 2)) = s := max_eq_right hs0
      have hd2 : max 0 (u + t / 2 - ((n : ℝ) - 1 / 2)) = t - s := by
        have hts_eq : u + t / 2 - ((n : ℝ) - 1 / 2) = t - s := by simp only [s]; ring
        rw [hts_eq, max_eq_right (sub_nonneg.mpr hst)]
      rw [hd1, hd2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
      have hcast : ((extCoeff a (n - 1) : ℂ) * (s : ℂ) +
          (extCoeff a n : ℂ) * ((t - s : ℝ) : ℂ)) =
            ((extCoeff a (n - 1) * s + extCoeff a n * (t - s) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
    · rw [hsum, modelCaseH_ne_zero_freq _ _ hξ, cellAtomIntegral_eq_setIntegral_Icc ht0,
        cellAtomIntegral_eq_setIntegral_Icc ht0, hL1, hR1, hL2, hR2,
        setIntegral_Icc_exp_ne_zero hleft_le hξ, setIntegral_Icc_exp_ne_zero hcross hξ,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
      congr 1
      have hd1 : (n : ℝ) - 1 / 2 - (u - t / 2) = s := rfl
      have hd2 : u + t / 2 - ((n : ℝ) - 1 / 2) = t - s := by simp only [s]; ring
      have hp1 : u - t / 2 + ((n : ℝ) - 1 / 2) = 2 * (n : ℝ) - 1 - s := by simp only [s]; ring
      have hp2 : (n : ℝ) - 1 / 2 + (u + t / 2) = (2 * (n : ℝ) - 1 - s) + t := by
        simp only [s]; ring
      rw [hd1, hd2, hp1, hp2]
      set φ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) *
        ((2 * (n : ℝ) - 1 - s : ℝ) : ℂ))
      have hφ_norm : ‖φ‖ = 1 := by
        have hexp : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) *
            ((2 * (n : ℝ) - 1 - s : ℝ) : ℂ) =
              ((Real.pi * ξ * (2 * (n : ℝ) - 1 - s) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [φ, hexp, Complex.norm_exp_ofReal_mul_I]
      have hexp_split : Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) *
          (((2 * (n : ℝ) - 1 - s) + t : ℝ) : ℂ)) =
            φ * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
        simp only [φ, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      have hfactor : (extCoeff a (n - 1) : ℂ) *
            (φ * ((Real.sin (Real.pi * ξ * s) / (Real.pi * ξ) : ℝ) : ℂ)) +
          (extCoeff a n : ℂ) *
            (φ * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) *
              ((Real.sin (Real.pi * ξ * (t - s)) / (Real.pi * ξ) : ℝ) : ℂ)) =
          φ * (((extCoeff a (n - 1) * (Real.sin (Real.pi * ξ * s) / (Real.pi * ξ)) : ℝ) : ℂ) +
            (extCoeff a n : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) *
              ((Real.sin (Real.pi * ξ * (t - s)) / (Real.pi * ξ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hfactor, norm_mul, hφ_norm, one_mul]
  · push Not at hcross
    refine ⟨n - 1, 0, le_rfl, ht0.le, ?_⟩
    have hn_zero : cellAtomIntegral n t ξ u = 0 :=
      cellAtomIntegral_eq_zero_of_disjoint ht0 ξ u
        (le_trans (min_le_right _ _) (le_trans hcross.le (le_max_left _ _)))
    have hL1 : max (((n - 1 : ℤ) : ℝ) - 1 / 2) (u - t / 2) = u - t / 2 := by
      push_cast; exact max_eq_right (by linarith)
    have hR1 : min (((n - 1 : ℤ) : ℝ) + 1 / 2) (u + t / 2) = u + t / 2 := by
      push_cast; exact min_eq_right (by linarith)
    have hut : u - t / 2 ≤ u + t / 2 := by linarith
    have hdiff_t : u + t / 2 - (u - t / 2) = t := by ring
    rw [hsum, hn_zero, mul_zero, add_zero]
    by_cases hξ : ξ = 0
    · subst hξ
      rw [modelCaseH_zero_freq, cellAtomIntegral_zero_freq ht0, hL1, hR1, hdiff_t,
        max_eq_right ht0.le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hsqrt_nn, abs_of_nonneg ht0.le, mul_zero, zero_add, sub_zero, abs_mul,
        abs_of_nonneg ht0.le, one_div_mul_eq_div]
    · rw [modelCaseH_ne_zero_freq _ _ hξ, cellAtomIntegral_eq_setIntegral_Icc ht0, hL1, hR1,
        setIntegral_Icc_exp_ne_zero hut hξ, hdiff_t, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
      congr 1
      simp only [mul_zero, Real.sin_zero, zero_div, Complex.ofReal_zero, zero_add, sub_zero]
      have hexp1 : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((u - t / 2 + (u + t / 2) : ℝ) : ℂ) =
          ((Real.pi * ξ * (2 * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hexp2 : (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ) =
          ((Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp1, hexp2, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]

/-- Inner product of `stepFunLpℂ a` with the unit-scale unmodulated rectangular atom centered at
an integer `m` recovers `extCoeff a m`. -/
theorem inner_waveformAtomLp_unit_at_int {N : ℕ} (a : Fin N → ℝ) (m : ℤ) :
    ⟪stepFunLpℂ a, waveformAtomLp 1 one_pos 0 (m : ℝ)⟫_ℂ = (extCoeff a m : ℂ) := by
  let L_idx : ℤ := min 1 m
  let R_idx : ℤ := max (N : ℤ) m
  rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral a (L := L_idx) (R := R_idx)
    (min_le_left _ _) (le_max_left _ _) one_pos 0 (m : ℝ)]
  have hm_mem : m ∈ Finset.Icc L_idx R_idx := by
    simp only [Finset.mem_Icc, L_idx, R_idx]; omega
  rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hm_mem)]
  · rw [Finset.sum_singleton, cellAtomIntegral_zero_freq one_pos (m : ℝ)]
    simp only [Real.sqrt_one, div_one, Complex.ofReal_one, one_mul, max_self, min_self]
    norm_num
  · intro j _ hjne
    rw [Finset.mem_singleton] at hjne
    have hdisj : min ((j : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) ≤
        max ((j : ℝ) - 1 / 2) ((m : ℝ) - 1 / 2) := by
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have hjle : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
      · have hmle : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
    rw [cellAtomIntegral_eq_zero_of_disjoint one_pos 0 (m : ℝ) hdisj, mul_zero]

/-- Modulus of `⟪stepFunLpℂ a, waveformAtomLp 1 one_pos 0 (m : ℝ)⟫_ℂ` equals `|extCoeff a m|`. -/
@[simp, grind =]
theorem norm_inner_waveformAtomLp_unit_at_int {N : ℕ} (a : Fin N → ℝ) (m : ℤ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp 1 one_pos 0 (m : ℝ)⟫_ℂ‖ = |extCoeff a m| := by
  rw [inner_waveformAtomLp_unit_at_int, Complex.norm_real, Real.norm_eq_abs]

private theorem abs_extCoeff_le_of_forall_Icc {N : ℕ} (a : Fin N → ℝ) {n₀ : ℤ}
    (hn₀ : ∀ j ∈ Finset.Icc (0 : ℤ) N, |extCoeff a j| ≤ |extCoeff a n₀|) (j : ℤ) :
    |extCoeff a j| ≤ |extCoeff a n₀| := by
  by_cases hj1 : j < 1
  · rw [extCoeff_of_lt_one a hj1, abs_zero]
    exact abs_nonneg _
  · by_cases hjN : (N : ℤ) < j
    · rw [extCoeff_of_gt a hjN, abs_zero]
      exact abs_nonneg _
    · exact hn₀ j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Upper bound for the model case `0 < t ≤ 1`: if `|extCoeff a n₀|` dominates `|extCoeff a j|`
over `0 ≤ j ≤ N`, then `‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ |extCoeff a n₀|`. -/
theorem lemma_model_case_le {N : ℕ} (a : Fin N → ℝ) {n₀ : ℤ}
    (hn₀ : ∀ j ∈ Finset.Icc (0 : ℤ) N, |extCoeff a j| ≤ |extCoeff a n₀|) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ |extCoeff a n₀| := by
  obtain ⟨n, s, hs0, hst, heq⟩ := exists_modelCaseH_eq_norm_inner a ht0 ht1 ξ u
  rw [heq]
  exact le_trans (modelCaseH_le_max ht0 ht1 hs0 hst)
    (max_le (abs_extCoeff_le_of_forall_Icc a hn₀ n)
      (abs_extCoeff_le_of_forall_Icc a hn₀ (n - 1)))

/-- Model-case maximization over `0 < t ≤ 1` and `(ξ, u) ∈ ℝ²`: the global maximum of
`‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖` for `0 < t ≤ 1` equals `|extCoeff a n₀|` and is
attained at `(t, ξ, u) = (1, 0, n₀)`. -/
theorem lemma_model_case {N : ℕ} (a : Fin N → ℝ) {n₀ : ℤ}
    (hn₀_max : |extCoeff a n₀| =
      (Finset.Icc (0 : ℤ) N).sup' (by simp) (fun j ↦ |extCoeff a j|)) :
    (∀ (t : ℝ) (ht0 : 0 < t), t ≤ 1 → ∀ ξ u : ℝ,
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ |extCoeff a n₀|) ∧
    ‖⟪stepFunLpℂ a, waveformAtomLp 1 one_pos 0 (n₀ : ℝ)⟫_ℂ‖ = |extCoeff a n₀| ∧
    sSup {v : ℝ | ∃ (t : ℝ) (ht0 : 0 < t) (_ : t ≤ 1) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖} = |extCoeff a n₀| := by
  have hdom : ∀ j ∈ Finset.Icc (0 : ℤ) N, |extCoeff a j| ≤ |extCoeff a n₀| := by
    intro j hj
    rw [hn₀_max]
    exact Finset.le_sup' (fun k ↦ |extCoeff a k|) hj
  have hbound : ∀ (t : ℝ) (ht0 : 0 < t), t ≤ 1 → ∀ ξ u : ℝ,
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ |extCoeff a n₀| :=
    fun t ht0 ht1 ξ u ↦ lemma_model_case_le a hdom ht0 ht1 ξ u
  have hatt := norm_inner_waveformAtomLp_unit_at_int a n₀
  refine ⟨hbound, hatt, IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · exact ⟨1, one_pos, le_rfl, 0, (n₀ : ℝ), hatt.symm⟩
  · rintro v ⟨t, ht0, ht1, ξ, u, rfl⟩
    exact hbound t ht0 ht1 ξ u

/-! ### 3. Quasiconvexity and Maximization of $\psi_k$ on $T_k$ -/

/-- For any real constants `A` and `B`, the function `t ↦ |A * t + B| / √t` is quasiconvex on
`(0, ∞)`. -/
theorem quasiconvexOn_abs_affine_div_sqrt (A B : ℝ) :
    QuasiconvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ |A * t + B| / Real.sqrt t) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  set z := a * x + b * y
  have hz : 0 < z := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp only [z, hb1, zero_mul, one_mul, zero_add]
      exact hy
    · have hby : 0 ≤ b * y := mul_nonneg hb hy.le
      linarith [mul_pos ha_pos hx]
  have hsqrt_conc := Real.strictConcaveOn_sqrt.concaveOn.2 hx.le hy.le ha hb hab
  simp only [smul_eq_mul] at hsqrt_conc
  set M := max (|A * x + B| / Real.sqrt x) (|A * y + B| / Real.sqrt y)
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hxM : |A * x + B| ≤ M * Real.sqrt x :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp (le_max_left _ _)
  have hyM : |A * y + B| ≤ M * Real.sqrt y :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hy)).mp (le_max_right _ _)
  have haff : A * z + B = a * (A * x + B) + b * (A * y + B) := by
    have hB : B = (a + b) * B := by rw [hab, one_mul]
    calc A * (a * x + b * y) + B
        = A * (a * x + b * y) + (a + b) * B := by rw [← hB]
      _ = a * (A * x + B) + b * (A * y + B) := by ring
  have hnum : |A * z + B| ≤ M * Real.sqrt z := by
    calc |A * z + B|
        = |a * (A * x + B) + b * (A * y + B)| := by rw [haff]
      _ ≤ |a * (A * x + B)| + |b * (A * y + B)| := abs_add_le _ _
      _ = a * |A * x + B| + b * |A * y + B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (M * Real.sqrt x) + b * (M * Real.sqrt y) :=
        add_le_add (mul_le_mul_of_nonneg_left hxM ha) (mul_le_mul_of_nonneg_left hyM hb)
      _ = M * (a * Real.sqrt x + b * Real.sqrt y) := by ring
      _ ≤ M * Real.sqrt z := mul_le_mul_of_nonneg_left hsqrt_conc hM_nn
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hz)).mpr hnum

/-- Endpoint bound for `t ↦ |A * t + B| / √t` on `[t₀, t₁] ⊆ (0, ∞)`. -/
theorem abs_affine_div_sqrt_le_max {A B t₀ t₁ t : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁)
    (ht : t ∈ Set.Icc t₀ t₁) :
    |A * t + B| / Real.sqrt t ≤
      max (|A * t₀ + B| / Real.sqrt t₀) (|A * t₁ + B| / Real.sqrt t₁) := by
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · have hteq : t = t₀ := le_antisymm ht.2 ht.1
    subst hteq
    exact le_max_left _ _
  · set a := (t₁ - t) / (t₁ - t₀)
    set b := (t - t₀) / (t₁ - t₀)
    have hd : 0 < t₁ - t₀ := sub_pos.mpr hlt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) hd.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hcomb : a • t₀ + b • t₁ = t := by
      simp only [a, b, smul_eq_mul]; field_simp; ring
    have hqc := (quasiconvexOn_iff_le_max.mp (quasiconvexOn_abs_affine_div_sqrt A B)).2
      ht₀ (ht₀.trans hlt) ha hb hab
    rwa [hcomb] at hqc

/-- Monotonicity bound `|A * t| / √t ≤ |A * t₁| / √t₁` on `0 ≤ t ≤ t₁` (including `t = 0`). -/
theorem abs_mul_div_sqrt_le_of_le {A t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) :
    |A * t| / Real.sqrt t ≤ |A * t₁| / Real.sqrt t₁ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [mul_zero, abs_zero, zero_div]
    positivity
  · have ht₁_pos : 0 < t₁ := ht_pos.trans_le ht1
    rw [abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos ht₁_pos, mul_div_assoc, mul_div_assoc,
      Real.div_sqrt, Real.div_sqrt]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht1) (abs_nonneg A)

/-- Multi-cell overlap functional `ψ_k(s, t)` for integer cell index `n` and interior cell count
`k`. -/
noncomputable def psi {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) (s t : ℝ) : ℝ :=
  (1 / Real.sqrt t) *
    |extCoeff a (n - 1) * s + (∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j) +
      extCoeff a (n + (k : ℤ)) * (t - s - (k : ℝ))|

theorem psi_def {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) (s t : ℝ) :
    psi a n k s t =
      (1 / Real.sqrt t) *
        |extCoeff a (n - 1) * s + (∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j) +
          extCoeff a (n + (k : ℤ)) * (t - s - (k : ℝ))| := by
  rfl

/-- Triangular domain `T_k = {(s, t) ∈ ℝ² : 0 ≤ s ≤ t - k ∧ t ≤ k + 1}`. -/
def psiTriangle (k : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 - (k : ℝ) ∧ p.2 ≤ (k : ℝ) + 1}

theorem psiTriangle_def (k : ℕ) :
    psiTriangle k = {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 - (k : ℝ) ∧ p.2 ≤ (k : ℝ) + 1} := by
  rfl

/-- Membership characterization for `psiTriangle k`. -/
@[simp, grind =]
theorem mem_psiTriangle_iff {k : ℕ} {p : ℝ × ℝ} :
    p ∈ psiTriangle k ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 - (k : ℝ) ∧ p.2 ≤ (k : ℝ) + 1 := by
  rfl

/-- Vertex `(0, k)` belongs to `psiTriangle k`. -/
theorem zero_natCast_mem_psiTriangle (k : ℕ) : ((0 : ℝ), (k : ℝ)) ∈ psiTriangle k := by
  simp [psiTriangle_def]

/-- Vertex `(0, k + 1)` belongs to `psiTriangle k`. -/
theorem zero_succ_mem_psiTriangle (k : ℕ) : ((0 : ℝ), (k : ℝ) + 1) ∈ psiTriangle k := by
  simp [psiTriangle_def]

/-- Vertex `(1, k + 1)` belongs to `psiTriangle k`. -/
theorem one_succ_mem_psiTriangle (k : ℕ) : ((1 : ℝ), (k : ℝ) + 1) ∈ psiTriangle k := by
  simp [psiTriangle_def]

/-- Explicit value of `psi` at vertex `(0, k + 1)`. -/
theorem psi_vertex_zero_succ {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) :
    psi a n k 0 ((k : ℝ) + 1) =
      |∑ j ∈ Finset.Icc n (n + (k : ℤ)), extCoeff a j| / Real.sqrt ((k : ℝ) + 1) := by
  have hset : Finset.Icc n (n + (k : ℤ)) =
      insert (n + (k : ℤ)) (Finset.Ico n (n + (k : ℤ))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [psi_def, hset, Finset.sum_insert (by simp), one_div_mul_eq_div]
  congr 2
  ring

/-- Explicit value of `psi` at vertex `(0, k)`. -/
theorem psi_vertex_zero_natCast {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) :
    psi a n k 0 (k : ℝ) =
      |∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j| / Real.sqrt (k : ℝ) := by
  rw [psi_def, one_div_mul_eq_div]
  congr 2
  ring

/-- Explicit value of `psi` at vertex `(1, k + 1)`. -/
theorem psi_vertex_one_succ {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) :
    psi a n k 1 ((k : ℝ) + 1) =
      |∑ j ∈ Finset.Icc (n - 1) (n + (k : ℤ) - 1), extCoeff a j| /
        Real.sqrt ((k : ℝ) + 1) := by
  have hset : Finset.Icc (n - 1) (n + (k : ℤ) - 1) =
      insert (n - 1) (Finset.Ico n (n + (k : ℤ))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [psi_def, hset, Finset.sum_insert (by simp), one_div_mul_eq_div]
  congr 2
  ring

/-- Convexity bound in `s`: for fixed `t` and `0 ≤ s ≤ t - k`, `psi a n k s t` is maximized at
`s = 0` or `s = t - k`. -/
theorem psi_le_max_endpoints_s {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t - (k : ℝ)) :
    psi a n k s t ≤ max (psi a n k 0 t) (psi a n k (t - (k : ℝ)) t) := by
  set d := t - (k : ℝ)
  have hd0 : 0 ≤ d := hs0.trans hst
  rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
  · have hs_zero : s = 0 := le_antisymm (hst.trans hd_zero.symm.le) hs0
    subst hs_zero
    exact le_max_left _ _
  · set B := ∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j
    set g0 := extCoeff a (n - 1) * 0 + B + extCoeff a (n + (k : ℤ)) * d
    set gd := extCoeff a (n - 1) * d + B + extCoeff a (n + (k : ℤ)) * 0
    set lam := s / d
    have hlam0 : 0 ≤ lam := div_nonneg hs0 hd_pos.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hd_pos).mpr hst)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hcomb : extCoeff a (n - 1) * s + B + extCoeff a (n + (k : ℤ)) * (t - s - (k : ℝ)) =
        (1 - lam) * g0 + lam * gd := by
      have htsk : t - s - (k : ℝ) = d - s := by simp only [d]; ring
      rw [htsk]
      simp only [lam, g0, gd]
      field_simp [hd_ne]
      ring
    have habs : |extCoeff a (n - 1) * s + B + extCoeff a (n + (k : ℤ)) * (t - s - (k : ℝ))| ≤
        max |g0| |gd| := by
      calc |extCoeff a (n - 1) * s + B + extCoeff a (n + (k : ℤ)) * (t - s - (k : ℝ))|
          = |(1 - lam) * g0 + lam * gd| := by rw [hcomb]
        _ ≤ |(1 - lam) * g0| + |lam * gd| := abs_add_le _ _
        _ = (1 - lam) * |g0| + lam * |gd| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hlam1, abs_of_nonneg hlam0]
        _ ≤ (1 - lam) * max |g0| |gd| + lam * max |g0| |gd| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0)
        _ = max |g0| |gd| := by ring
    have hc : 0 ≤ 1 / Real.sqrt t := by positivity
    rw [psi_def, psi_def, psi_def]
    have hd_sub : t - d - (k : ℝ) = 0 := by simp [d]
    have h0_sub : t - 0 - (k : ℝ) = d := by simp [d]
    rw [h0_sub, hd_sub, ← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left habs hc

/-- On `psiTriangle k`, `psi a n k` is bounded above by the maximum over the three vertices
`(0, k)`, `(0, k + 1)`, and `(1, k + 1)`. -/
theorem psi_le_vertices_on_triangle {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ psiTriangle k) :
    psi a n k p.1 p.2 ≤
      max (psi a n k 0 (k : ℝ))
        (max (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1))) := by
  rcases p with ⟨s, t⟩
  rw [mem_psiTriangle_iff] at hp
  rcases hp with ⟨hs0, hst, ht1⟩
  have hkt : (k : ℝ) ≤ t := by linarith
  refine le_trans (psi_le_max_endpoints_s a n k hs0 hst) (max_le ?_ ?_)
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add] at hkt ht1 ⊢
      have h0 : psi a n 0 0 t ≤ psi a n 0 0 1 := by
        have hp (τ : ℝ) : psi a n 0 0 τ = |extCoeff a n * τ| / Real.sqrt τ := by
          rw [psi_def, one_div_mul_eq_div]; congr 2; simp
        rw [hp t, hp 1]
        exact abs_mul_div_sqrt_le_of_le hkt ht1
      exact le_trans h0 (le_trans (le_max_left _ _) (le_max_right _ _))
    | succ k' =>
      have hk_pos : 0 < ((k' + 1 : ℕ) : ℝ) := by positivity
      set B := ∑ j ∈ Finset.Ico n (n + ((k' + 1 : ℕ) : ℤ)), extCoeff a j
      set c := extCoeff a (n + ((k' + 1 : ℕ) : ℤ))
      have hform (τ : ℝ) : psi a n (k' + 1) 0 τ =
          |c * τ + (B - c * ((k' + 1 : ℕ) : ℝ))| / Real.sqrt τ := by
        rw [psi_def, one_div_mul_eq_div]; congr 2; ring
      rw [hform t, hform ((k' + 1 : ℕ) : ℝ), hform (((k' + 1 : ℕ) : ℝ) + 1)]
      have hle := abs_affine_div_sqrt_le_max (A := c)
        (B := B - c * ((k' + 1 : ℕ) : ℝ)) hk_pos (by linarith) ⟨hkt, ht1⟩
      exact le_trans hle (max_le (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _)))
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, zero_add] at hkt ht1 ⊢
      have h1 : psi a n 0 t t ≤ psi a n 0 1 1 := by
        have hp (τ : ℝ) : psi a n 0 τ τ = |extCoeff a (n - 1) * τ| / Real.sqrt τ := by
          rw [psi_def, one_div_mul_eq_div]; congr 2; simp
        rw [hp t, hp 1]
        exact abs_mul_div_sqrt_le_of_le hkt ht1
      exact le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))
    | succ k' =>
      have hk_pos : 0 < ((k' + 1 : ℕ) : ℝ) := by positivity
      set B := ∑ j ∈ Finset.Ico n (n + ((k' + 1 : ℕ) : ℤ)), extCoeff a j
      set c := extCoeff a (n - 1)
      have hform (τ : ℝ) : psi a n (k' + 1) (τ - ((k' + 1 : ℕ) : ℝ)) τ =
          |c * τ + (B - c * ((k' + 1 : ℕ) : ℝ))| / Real.sqrt τ := by
        rw [psi_def, one_div_mul_eq_div]; congr 2; ring
      have hform0 : psi a n (k' + 1) 0 ((k' + 1 : ℕ) : ℝ) =
          |c * ((k' + 1 : ℕ) : ℝ) + (B - c * ((k' + 1 : ℕ) : ℝ))| /
            Real.sqrt ((k' + 1 : ℕ) : ℝ) := by
        rw [psi_def, one_div_mul_eq_div]; congr 2; simp only [B, c]; ring
      have hform1 : psi a n (k' + 1) 1 (((k' + 1 : ℕ) : ℝ) + 1) =
          |c * (((k' + 1 : ℕ) : ℝ) + 1) + (B - c * ((k' + 1 : ℕ) : ℝ))| /
            Real.sqrt (((k' + 1 : ℕ) : ℝ) + 1) := by
        rw [psi_def, one_div_mul_eq_div]; congr 2; simp only [B, c]; ring
      rw [hform t, hform0, hform1]
      have hle := abs_affine_div_sqrt_le_max (A := c)
        (B := B - c * ((k' + 1 : ℕ) : ℝ)) hk_pos (by linarith) ⟨hkt, ht1⟩
      exact le_trans hle (max_le (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Exact vertex maximization of `psi a n k` over `psiTriangle k`. -/
theorem lemma_psi_triangle_max {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) :
    sSup ((fun p : ℝ × ℝ ↦ psi a n k p.1 p.2) '' psiTriangle k) =
      max (psi a n k 0 (k : ℝ))
        (max (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1))) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total (psi a n k 0 (k : ℝ))
        (max (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1))) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1)) with h2 | h2
      · rw [max_eq_right h2]
        exact ⟨(1, (k : ℝ) + 1), one_succ_mem_psiTriangle k, rfl⟩
      · rw [max_eq_left h2]
        exact ⟨(0, (k : ℝ) + 1), zero_succ_mem_psiTriangle k, rfl⟩
    · rw [max_eq_left h1]
      exact ⟨(0, (k : ℝ)), zero_natCast_mem_psiTriangle k, rfl⟩
  · rintro v ⟨p, hp, rfl⟩
    exact psi_le_vertices_on_triangle a n k hp

/-- Existence of a maximizer (`IsMaxOn`) of `psi a n k` among the three vertices of
`psiTriangle k`. -/
theorem exists_vertex_isMaxOn_psiTriangle {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (k : ℕ) :
    ∃ p ∈ ({((0 : ℝ), (k : ℝ)), ((0 : ℝ), (k : ℝ) + 1),
        ((1 : ℝ), (k : ℝ) + 1)} : Set (ℝ × ℝ)),
      IsMaxOn (fun q : ℝ × ℝ ↦ psi a n k q.1 q.2) (psiTriangle k) p := by
  rcases le_total (psi a n k 0 (k : ℝ))
      (max (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1))) with h1 | h1
  · rcases le_total (psi a n k 0 ((k : ℝ) + 1)) (psi a n k 1 ((k : ℝ) + 1)) with h2 | h2
    · refine ⟨(1, (k : ℝ) + 1), by simp, fun q hq ↦ ?_⟩
      change psi a n k q.1 q.2 ≤ psi a n k 1 ((k : ℝ) + 1)
      have h := psi_le_vertices_on_triangle a n k hq
      rwa [max_eq_right h1, max_eq_right h2] at h
    · refine ⟨(0, (k : ℝ) + 1), by simp, fun q hq ↦ ?_⟩
      change psi a n k q.1 q.2 ≤ psi a n k 0 ((k : ℝ) + 1)
      have h := psi_le_vertices_on_triangle a n k hq
      rwa [max_eq_right h1, max_eq_left h2] at h
  · refine ⟨(0, (k : ℝ)), by simp, fun q hq ↦ ?_⟩
    change psi a n k q.1 q.2 ≤ psi a n k 0 (k : ℝ)
    have h := psi_le_vertices_on_triangle a n k hq
    rwa [max_eq_left h1] at h

/-! ### 4. General $t \ge 1$ Grid Decomposition and Two-Partial-Cell Corner Bound -/

private theorem inner_eq_grid_decomp_of_one_le {N : ℕ} (a : Fin N → ℝ) {t : ℝ} (ht1 : 1 ≤ t)
    (ξ u : ℝ) :
    let n : ℤ := ⌈u - t / 2 + 1 / 2⌉
    let s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    let m : ℕ := ⌊t - s⌋₊
    ⟪stepFunLpℂ a, waveformAtomLp t (zero_lt_one.trans_le ht1) ξ u⟫_ℂ =
      ((1 / Real.sqrt t : ℝ) : ℂ) *
        ((extCoeff a (n - 1) : ℂ) * cellAtomIntegral (n - 1) t ξ u +
          (∑ j ∈ Finset.Ico n (n + (m : ℤ)), (extCoeff a j : ℂ) * cellAtomIntegral j t ξ u) +
          (extCoeff a (n + (m : ℤ)) : ℂ) * cellAtomIntegral (n + (m : ℤ)) t ξ u) := by
  intro n s m
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hs_lt : s < 1 := by simp only [s]; linarith
  have hts_nn : 0 ≤ t - s := by linarith
  have hm_lt : t - s < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - s)
  have hu_right_lt : u + t / 2 < (n : ℝ) + (m : ℝ) + 1 / 2 := by
    have : u - t / 2 = (n : ℝ) - 1 / 2 - s := by simp only [s]; ring
    linarith
  have hu_left_gt : (n : ℝ) - 3 / 2 < u - t / 2 := by linarith
  let L_idx : ℤ := min 1 (n - 1)
  let R_idx : ℤ := max (N : ℤ) (n + (m : ℤ))
  rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral a (L := L_idx) (R := R_idx)
    (min_le_left _ _) (le_max_left _ _) ht0 ξ u]
  congr 1
  have hsub : Finset.Icc (n - 1) (n + (m : ℤ)) ⊆ Finset.Icc L_idx R_idx :=
    Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  rw [← Finset.sum_subset hsub]
  · have hsplit : Finset.Icc (n - 1) (n + (m : ℤ)) =
        insert (n - 1) (insert (n + (m : ℤ)) (Finset.Ico n (n + (m : ℤ)))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  · intro j _ hjnot
    simp only [Finset.mem_Icc, not_and_or, not_le] at hjnot
    have hdisj : min ((j : ℝ) + 1 / 2) (u + t / 2) ≤ max ((j : ℝ) - 1 / 2) (u - t / 2) := by
      rcases hjnot with hjlt | hjgt
      · have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
          have : j ≤ n - 2 := by omega
          exact_mod_cast this
        exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
      · have hjge : (n : ℝ) + (m : ℝ) + 1 ≤ (j : ℝ) := by
          have : n + (m : ℤ) + 1 ≤ j := by omega
          exact_mod_cast this
        exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
    rw [cellAtomIntegral_eq_zero_of_disjoint ht0 ξ u hdisj, mul_zero]

/-- For `t ≥ 1` and `u ∈ ℝ`, at zero frequency `ξ = 0`, the wavelet inner-product modulus
`‖⟪stepFunLpℂ a, waveformAtomLp t ht0 0 u⟫_ℂ‖` equals `psi a n m s t` for the canonical grid
parameters `n = ⌈u - t/2 + 1/2⌉`, `s = (n - 1/2) - (u - t/2)`, `m = ⌊t - s⌋₊`. -/
theorem norm_inner_zero_freq_eq_psi_of_one_le {N : ℕ} (a : Fin N → ℝ) {t : ℝ} (ht1 : 1 ≤ t)
    (u : ℝ) :
    let n : ℤ := ⌈u - t / 2 + 1 / 2⌉
    let s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    let m : ℕ := ⌊t - s⌋₊
    ‖⟪stepFunLpℂ a, waveformAtomLp t (zero_lt_one.trans_le ht1) 0 u⟫_ℂ‖ = psi a n m s t := by
  intro n s m
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  have hs_lt : s < 1 := by simp only [s]; linarith
  have hts_nn : 0 ≤ t - s := by linarith
  have hm_le : (m : ℝ) ≤ t - s := Nat.floor_le hts_nn
  have hm_lt : t - s < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - s)
  have hu_left : u - t / 2 = (n : ℝ) - 1 / 2 - s := by simp only [s]; ring
  have hu_right : u + t / 2 = (n : ℝ) - 1 / 2 + (t - s) := by simp only [s]; ring
  have hcell_left : cellAtomIntegral (n - 1) t 0 u = (s : ℂ) := by
    rw [cellAtomIntegral_zero_freq ht0, hu_left, hu_right]
    have hL : max (((n - 1 : ℤ) : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) = (n : ℝ) - 1 / 2 - s := by
      push_cast; exact max_eq_right (by linarith)
    have hR : min (((n - 1 : ℤ) : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) = (n : ℝ) - 1 / 2 := by
      have hcast1 : (((n - 1 : ℤ) : ℝ) + 1 / 2) = (n : ℝ) - 1 / 2 := by push_cast; ring
      rw [hcast1]; exact min_eq_left (by linarith)
    rw [hL, hR]
    have hd : (n : ℝ) - 1 / 2 - ((n : ℝ) - 1 / 2 - s) = s := by ring
    rw [hd, max_eq_right hs0]
  have hcell_mid : ∀ j ∈ Finset.Ico n (n + (m : ℤ)), cellAtomIntegral j t 0 u = 1 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hjn : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hjm : (j : ℝ) + 1 ≤ (n : ℝ) + (m : ℝ) := by
      have : j + 1 ≤ n + (m : ℤ) := by omega
      exact_mod_cast this
    rw [cellAtomIntegral_zero_freq ht0, hu_left, hu_right]
    have hL : max ((j : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) = (j : ℝ) - 1 / 2 :=
      max_eq_left (by linarith)
    have hR : min ((j : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) = (j : ℝ) + 1 / 2 :=
      min_eq_left (by linarith)
    rw [hL, hR]
    norm_num
  have hcell_right : cellAtomIntegral (n + (m : ℤ)) t 0 u = ((t - s - (m : ℝ) : ℝ) : ℂ) := by
    rw [cellAtomIntegral_zero_freq ht0, hu_left, hu_right]
    have hL : max (((n + (m : ℤ) : ℤ) : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) =
        (n : ℝ) + (m : ℝ) - 1 / 2 := by
      push_cast; exact max_eq_left (by linarith)
    have hR : min (((n + (m : ℤ) : ℤ) : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) =
        (n : ℝ) - 1 / 2 + (t - s) := by
      push_cast; exact min_eq_right (by linarith)
    rw [hL, hR]
    have hd : (n : ℝ) - 1 / 2 + (t - s) - ((n : ℝ) + (m : ℝ) - 1 / 2) = t - s - (m : ℝ) := by
      ring
    rw [hd, max_eq_right (sub_nonneg.mpr hm_le)]
  rw [inner_eq_grid_decomp_of_one_le a ht1 0 u]
  rw [hcell_left, hcell_right, Finset.sum_congr rfl fun j hj ↦ by rw [hcell_mid j hj, mul_one]]
  have hcast : (extCoeff a (n - 1) : ℂ) * (s : ℂ) +
      (∑ j ∈ Finset.Ico n (n + (m : ℤ)), (extCoeff a j : ℂ)) +
      (extCoeff a (n + (m : ℤ)) : ℂ) * ((t - s - (m : ℝ) : ℝ) : ℂ) =
        ((extCoeff a (n - 1) * s + (∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j) +
          extCoeff a (n + (m : ℤ)) * (t - s - (m : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t), psi_def]

/-- For `t ≥ 1`, any `ξ u : ℝ`, and any constant-sign sequence `a` (`(∀ i, 0 ≤ a i)` or
`(∀ i, a i ≤ 0)`), `‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ psi a n m s t`. -/
theorem norm_inner_le_psi_of_one_le_of_const_sign {N : ℕ} {a : Fin N → ℝ}
    (hsign : (∀ i : Fin N, 0 ≤ a i) ∨ (∀ i : Fin N, a i ≤ 0)) {t : ℝ} (ht1 : 1 ≤ t)
    (ξ u : ℝ) :
    let n : ℤ := ⌈u - t / 2 + 1 / 2⌉
    let s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    let m : ℕ := ⌊t - s⌋₊
    ‖⟪stepFunLpℂ a, waveformAtomLp t (zero_lt_one.trans_le ht1) ξ u⟫_ℂ‖ ≤ psi a n m s t := by
  intro n s m
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  have hs_lt : s < 1 := by simp only [s]; linarith
  have hts_nn : 0 ≤ t - s := by linarith
  have hm_le : (m : ℝ) ≤ t - s := Nat.floor_le hts_nn
  have hm_lt : t - s < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - s)
  have hr0 : 0 ≤ t - s - (m : ℝ) := sub_nonneg.mpr hm_le
  have hu_left : u - t / 2 = (n : ℝ) - 1 / 2 - s := by simp only [s]; ring
  have hu_right : u + t / 2 = (n : ℝ) - 1 / 2 + (t - s) := by simp only [s]; ring
  have hb_left : ‖cellAtomIntegral (n - 1) t ξ u‖ ≤ s := by
    refine le_trans (norm_cellAtomIntegral_le ht0 ξ u) ?_
    rw [hu_left, hu_right]
    have hL : max (((n - 1 : ℤ) : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) = (n : ℝ) - 1 / 2 - s := by
      push_cast; exact max_eq_right (by linarith)
    have hR : min (((n - 1 : ℤ) : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) = (n : ℝ) - 1 / 2 := by
      have hcast1 : (((n - 1 : ℤ) : ℝ) + 1 / 2) = (n : ℝ) - 1 / 2 := by push_cast; ring
      rw [hcast1]; exact min_eq_left (by linarith)
    rw [hL, hR]
    have hd : (n : ℝ) - 1 / 2 - ((n : ℝ) - 1 / 2 - s) = s := by ring
    rw [hd, max_eq_right hs0]
  have hb_mid : ∀ j ∈ Finset.Ico n (n + (m : ℤ)), ‖cellAtomIntegral j t ξ u‖ ≤ 1 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hjn : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hjm : (j : ℝ) + 1 ≤ (n : ℝ) + (m : ℝ) := by
      have : j + 1 ≤ n + (m : ℤ) := by omega
      exact_mod_cast this
    refine le_trans (norm_cellAtomIntegral_le ht0 ξ u) ?_
    rw [hu_left, hu_right]
    have hL : max ((j : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) = (j : ℝ) - 1 / 2 :=
      max_eq_left (by linarith)
    have hR : min ((j : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) = (j : ℝ) + 1 / 2 :=
      min_eq_left (by linarith)
    rw [hL, hR]
    norm_num
  have hb_right : ‖cellAtomIntegral (n + (m : ℤ)) t ξ u‖ ≤ t - s - (m : ℝ) := by
    refine le_trans (norm_cellAtomIntegral_le ht0 ξ u) ?_
    rw [hu_left, hu_right]
    have hL : max (((n + (m : ℤ) : ℤ) : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - s) =
        (n : ℝ) + (m : ℝ) - 1 / 2 := by
      push_cast; exact max_eq_left (by linarith)
    have hR : min (((n + (m : ℤ) : ℤ) : ℝ) + 1 / 2) ((n : ℝ) - 1 / 2 + (t - s)) =
        (n : ℝ) - 1 / 2 + (t - s) := by
      push_cast; exact min_eq_right (by linarith)
    rw [hL, hR]
    have hd : (n : ℝ) - 1 / 2 + (t - s) - ((n : ℝ) + (m : ℝ) - 1 / 2) = t - s - (m : ℝ) := by
      ring
    rw [hd, max_eq_right hr0]
  rw [inner_eq_grid_decomp_of_one_le a ht1 ξ u]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t), psi_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri : ‖(extCoeff a (n - 1) : ℂ) * cellAtomIntegral (n - 1) t ξ u +
        (∑ j ∈ Finset.Ico n (n + (m : ℤ)), (extCoeff a j : ℂ) * cellAtomIntegral j t ξ u) +
        (extCoeff a (n + (m : ℤ)) : ℂ) * cellAtomIntegral (n + (m : ℤ)) t ξ u‖ ≤
      |extCoeff a (n - 1)| * s +
        (∑ j ∈ Finset.Ico n (n + (m : ℤ)), |extCoeff a j|) +
        |extCoeff a (n + (m : ℤ))| * (t - s - (m : ℝ)) := by
    refine le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hb_left (abs_nonneg _)
    · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb_mid j hj) (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hb_right (abs_nonneg _)
  refine le_trans htri ?_
  rcases hsign with hnn | hnp
  · have hext_nn (j : ℤ) : 0 ≤ extCoeff a j := by
      rw [congr_fun (extCoeff_def a) j]
      split_ifs with h
      · exact hnn _
      · exact le_rfl
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j :=
      Finset.sum_nonneg fun j _ ↦ hext_nn j
    have hall_nn : 0 ≤ extCoeff a (n - 1) * s +
        (∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j) +
        extCoeff a (n + (m : ℤ)) * (t - s - (m : ℝ)) :=
      add_nonneg (add_nonneg (mul_nonneg (hext_nn _) hs0) hsum_nn) (mul_nonneg (hext_nn _) hr0)
    rw [abs_of_nonneg (hext_nn _), abs_of_nonneg (hext_nn _), abs_of_nonneg hall_nn,
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hext_nn j)]
  · have hext_np (j : ℤ) : extCoeff a j ≤ 0 := by
      rw [congr_fun (extCoeff_def a) j]
      split_ifs with h
      · exact hnp _
      · exact le_rfl
    have hsum_np : ∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hext_np j
    have hall_np : extCoeff a (n - 1) * s +
        (∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j) +
        extCoeff a (n + (m : ℤ)) * (t - s - (m : ℝ)) ≤ 0 :=
      add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hext_np _) hs0) hsum_np)
        (mul_nonpos_of_nonpos_of_nonneg (hext_np _) hr0)
    rw [abs_of_nonpos (hext_np _), abs_of_nonpos (hext_np _), abs_of_nonpos hall_np,
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonpos (hext_np j), Finset.sum_neg_distrib]
    linarith

/-- Two-partial-cell corner bound: for `0 ≤ s ≤ 1`, `0 ≤ r ≤ 1`, and `0 < m + s + r`,
`psi a n m s (m + s + r)` is bounded by its values at the four integer-scale corners. -/
theorem psi_le_four_corners {N : ℕ} (a : Fin N → ℝ) (n : ℤ) (m : ℕ) {s r : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < (m : ℝ) + s + r) :
    psi a n m s ((m : ℝ) + s + r) ≤
      max (max (psi a n m 0 (m : ℝ)) (psi a n m 0 ((m : ℝ) + 1)))
        (max (psi a n m 1 ((m : ℝ) + 1)) (psi a n (m + 1) 1 ((m : ℝ) + 2))) := by
  set B := ∑ j ∈ Finset.Ico n (n + (m : ℤ)), extCoeff a j
  set aL := extCoeff a (n - 1)
  set aR := extCoeff a (n + (m : ℤ))
  have hpsi_sr (s' r' : ℝ) : psi a n m s' ((m : ℝ) + s' + r') =
      |aL * s' + B + aR * r'| / Real.sqrt ((m : ℝ) + s' + r') := by
    rw [psi_def, one_div_mul_eq_div]; congr 2; ring
  have hs_step : psi a n m s ((m : ℝ) + s + r) ≤
      max (psi a n m 0 ((m : ℝ) + 0 + r)) (psi a n m 1 ((m : ℝ) + 1 + r)) := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmr_nn : 0 ≤ (m : ℝ) + r := add_nonneg hm_nn hr0
    rcases eq_or_lt_of_le hmr_nn with hmr_zero | hmr_pos
    · have hm0 : m = 0 := by
        have : (m : ℝ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm this hm_nn
      have hr_zero : r = 0 := by linarith
      subst hm0 hr_zero
      simp only [Nat.cast_zero, zero_add, add_zero] at ht ⊢
      have hs_pos : 0 < s := ht
      have h1 : psi a n 0 s s ≤ psi a n 0 1 1 := by
        have hp (τ : ℝ) : psi a n 0 τ τ = |aL * τ| / Real.sqrt τ := by
          rw [psi_def, one_div_mul_eq_div]; congr 2; simp [aL]
        rw [hp s, hp 1]
        exact abs_mul_div_sqrt_le_of_le hs_pos.le hs1
      exact le_trans h1 (le_max_right _ _)
    · have hform (σ : ℝ) : psi a n m σ ((m : ℝ) + σ + r) =
          |aL * ((m : ℝ) + r + σ) + (B + aR * r - aL * ((m : ℝ) + r))| /
            Real.sqrt ((m : ℝ) + r + σ) := by
        rw [hpsi_sr]; congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hform s, hform 0, hform 1]
      have hle := abs_affine_div_sqrt_le_max (A := aL) (B := B + aR * r - aL * ((m : ℝ) + r))
        (t₀ := (m : ℝ) + r + 0) (t₁ := (m : ℝ) + r + 1) (t := (m : ℝ) + r + s)
        (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      exact hle
  have hr0_step : psi a n m 0 ((m : ℝ) + 0 + r) ≤
      max (psi a n m 0 (m : ℝ)) (psi a n m 0 ((m : ℝ) + 1)) := by
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      have h1 : psi a n 0 0 r ≤ psi a n 0 0 1 := by
        have hp (τ : ℝ) : psi a n 0 0 τ = |extCoeff a n * τ| / Real.sqrt τ := by
          rw [psi_def, one_div_mul_eq_div]; congr 2; simp
        rw [hp r, hp 1]
        exact abs_mul_div_sqrt_le_of_le hr0 hr1
      exact le_trans h1 (le_max_right _ _)
    | succ m' =>
      have hm_pos : 0 < ((m' + 1 : ℕ) : ℝ) := by positivity
      have hform (ρ : ℝ) : psi a n (m' + 1) 0 (((m' + 1 : ℕ) : ℝ) + 0 + ρ) =
          |aR * (((m' + 1 : ℕ) : ℝ) + ρ) + (B - aR * ((m' + 1 : ℕ) : ℝ))| /
            Real.sqrt (((m' + 1 : ℕ) : ℝ) + ρ) := by
        rw [hpsi_sr]; congr 1
        · congr 1; simp only [B, aR]; ring
        · congr 1; ring
      have hform0 : psi a n (m' + 1) 0 ((m' + 1 : ℕ) : ℝ) =
          |aR * (((m' + 1 : ℕ) : ℝ) + 0) + (B - aR * ((m' + 1 : ℕ) : ℝ))| /
            Real.sqrt (((m' + 1 : ℕ) : ℝ) + 0) := by
        rw [psi_def, one_div_mul_eq_div]
        congr 1
        · congr 1; simp only [B, aR]; ring
        · congr 1; ring
      have hform1 : psi a n (m' + 1) 0 (((m' + 1 : ℕ) : ℝ) + 1) =
          |aR * (((m' + 1 : ℕ) : ℝ) + 1) + (B - aR * ((m' + 1 : ℕ) : ℝ))| /
            Real.sqrt (((m' + 1 : ℕ) : ℝ) + 1) := by
        rw [psi_def, one_div_mul_eq_div]; congr 2; simp only [B, aR]; ring
      rw [hform r, hform0, hform1]
      exact abs_affine_div_sqrt_le_max (A := aR) (B := B - aR * ((m' + 1 : ℕ) : ℝ))
        (by linarith) (by linarith) ⟨by linarith, by linarith⟩
  have hr1_step : psi a n m 1 ((m : ℝ) + 1 + r) ≤
      max (psi a n m 1 ((m : ℝ) + 1)) (psi a n (m + 1) 1 ((m : ℝ) + 2)) := by
    have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
    have hform (ρ : ℝ) : psi a n m 1 ((m : ℝ) + 1 + ρ) =
        |aR * ((m : ℝ) + 1 + ρ) + (aL + B - aR * ((m : ℝ) + 1))| /
          Real.sqrt ((m : ℝ) + 1 + ρ) := by
      rw [hpsi_sr]; congr 1; congr 1; ring
    have hcorner : psi a n m 1 ((m : ℝ) + 1 + 1) = psi a n (m + 1) 1 ((m : ℝ) + 2) := by
      have hset : Finset.Ico n (n + ((m + 1 : ℕ) : ℤ)) =
          insert (n + (m : ℤ)) (Finset.Ico n (n + (m : ℤ))) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [psi_def, psi_def, hset, Finset.sum_insert (by simp)]
      push_cast
      congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    have hle := abs_affine_div_sqrt_le_max (A := aR) (B := aL + B - aR * ((m : ℝ) + 1))
      (t₀ := (m : ℝ) + 1 + 0) (t₁ := (m : ℝ) + 1 + 1) (t := (m : ℝ) + 1 + r)
      (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    rw [← hform r, ← hform 0, ← hform 1, add_zero, hcorner] at hle
    exact hle
  exact le_trans hs_step (max_le (le_trans hr0_step (le_max_left _ _))
    (le_trans hr1_step (le_max_right _ _)))

end Papers.arxiv_2206_11158
