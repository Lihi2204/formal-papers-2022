module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.SeminormBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cauchy Principal Value Integrals and Regularity Bounds

Formalizes Section 3 of M. N. Demchenko, *Asymptotic properties of solutions
to a certain ultrahyperbolic equation* (`arXiv:2210.17413`), establishing quantitative bounds,
existence, convergence rates, and Fubini interchange for Cauchy principal value integrals.

## Main declarations

- `pvSlice_eq_sub_zero`, `norm_pvSlice_le`: local cancellation and derivative estimate.
- `tendsto_pvTruncated`, `norm_pvTruncated_sub_pvIntegral_le`: existence and convergence rate of
  $\mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{x_n} F(x)\,dx$.
- `norm_pvTruncated_le`, `norm_pvIntegral_le`: uniform $O(|F|_{1, d'+3})$ bound.
- `pvIntegral_eq_integral_pvIntegral1D`: Fubini interchange.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`):
  - `\label{e'e}`: `pvSlice_eq_sub_zero`, `norm_pvSlice_le`
  - `\label{vpint-converge}`: `tendsto_pvTruncated`, `norm_pvTruncated_sub_pvIntegral_le`
  - `\label{F11}`: `norm_pvTruncated_le`, `norm_pvIntegral_le`
  - `\label{vp-foubini}`: `pvIntegral_eq_integral_pvIntegral1D`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace SchwartzMap

section CauchyPrincipalValue

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

/-- Every Schwartz function on `ℝ` is Lebesgue integrable. -/
lemma schwartz_integrable_real (F : 𝓢(ℝ, ℂ)) : Integrable F volume := by
  refine ((integrable_one_add_norm_rpow_neg ℝ).mul_const (schwartzFunctional 0 2 F)).mono'
    F.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h2 : ((Module.finrank ℝ ℝ + 1 : ℕ) : ℝ) = (2 : ℝ) := by simp
  rw [h2, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
    Real.rpow_two]
  simpa [sq] using norm_apply_le_schwartzFunctional F 0 2 x

/-- Every Schwartz function on `E' × ℝ` is Lebesgue integrable. -/
lemma schwartz_integrable_prod (F : 𝓢(E' × ℝ, ℂ)) : Integrable F volume := by
  set p := Module.finrank ℝ E' + 1
  have hint_x' : Integrable (fun x' : E' ↦ (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
    integrable_one_add_norm_rpow_neg E'
  have hint_y : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
    simpa using integrable_one_add_norm_rpow_neg ℝ
  have hprod_int : Integrable (fun q : E' × ℝ ↦
      (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) volume :=
    hint_x'.mul_prod hint_y
  refine (hprod_int.mul_const (schwartzFunctional 0 (p + 2) F)).mono'
    F.continuous.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hsf := schwartzFunctional_nonneg 0 (p + 2) F
  have hF : ‖F q‖ ≤ (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) * schwartzFunctional 0 (p + 2) F := by
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact norm_apply_le_schwartzFunctional F 0 (p + 2) q
  have hprod : (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ) ≤
      (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by
    have h1q : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
    have h2q : 1 + ‖q.2‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_right _ _
    calc (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ)
        ≤ (1 + ‖q‖) ^ (p : ℝ) * (1 + ‖q‖) ^ (2 : ℝ) := by gcongr
      _ = (1 + ‖q‖) ^ ((p : ℝ) + (2 : ℝ)) := (Real.rpow_add (by positivity) _ _).symm
      _ = (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by congr 1; push_cast; ring
  have hinv_rpow : (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) ≤
      (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    exact hprod
  calc ‖F q‖ ≤ (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) * schwartzFunctional 0 (p + 2) F := hF
    _ ≤ ((1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) *
          schwartzFunctional 0 (p + 2) F := by gcongr

private lemma integrableOn_inv_snd_mul_schwartz (F : 𝓢(E' × ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F q) {q : E' × ℝ | ε < |q.2|} volume := by
  have hm : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
  refine (schwartz_integrable_prod F).integrableOn.bdd_mul (c := ε⁻¹) ?_ ?_
  · exact (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hm] with q hq
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hε hq.le

/-- Symmetric 1D slice integral
$\int_{\varepsilon' < |y| < \varepsilon} \frac{1}{y} F(x', y)\,dy$. -/
noncomputable def pvSlice (F : E' × ℝ → ℂ) (x' : E') (ε' ε : ℝ) : ℂ :=
  ∫ y in {y : ℝ | ε' < |y| ∧ |y| < ε}, ((y : ℂ))⁻¹ * F (x', y)

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Odd-symmetry cancellation of $F(x', 0)/y$ on $\{\varepsilon' < |y| < \varepsilon\}$. -/
lemma pvSlice_eq_sub_zero (F : 𝓢(E' × ℝ, ℂ)) (x' : E') {ε' ε : ℝ} (hε' : 0 < ε') (hε : ε' ≤ ε) :
    pvSlice F x' ε' ε =
      ∫ y in {y : ℝ | ε' < |y| ∧ |y| < ε}, ((y : ℂ))⁻¹ * (F (x', y) - F (x', 0)) := by
  have hsplit : {y : ℝ | ε' < |y| ∧ |y| < ε} = Ioo (-ε) (-ε') ∪ Ioo ε' ε := by
    ext y; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 y with hy | hy
      · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [abs_of_neg hy] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hdisj : Disjoint (Ioo (-ε) (-ε')) (Ioo ε' ε) := by
    rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1]
  have hint_pos : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0)) (Ioo ε' ε) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0)) (Icc ε' ε) := by
      intro y hy
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
      exact (Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul continuousWithinAt_const
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_neg : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0)) (Ioo (-ε) (-ε')) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0)) (Icc (-ε) (-ε')) := by
      intro y hy
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.2])
      exact (Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul continuousWithinAt_const
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hodd : ∫ y in {y : ℝ | ε' < |y| ∧ |y| < ε}, ((y : ℂ))⁻¹ * F (x', 0) = 0 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hint_neg hint_pos]
    have hneg_eq : ∫ y in Ioo (-ε) (-ε'), ((y : ℂ))⁻¹ * F (x', 0) =
        -(∫ y in Ioo ε' ε, ((y : ℂ))⁻¹ * F (x', 0)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le hε]
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0)) (a := ε') (b := ε)
      simp only [Complex.ofReal_neg, inv_neg, neg_mul, intervalIntegral.integral_neg] at hcomp
      exact hcomp.symm
    rw [hneg_eq, neg_add_cancel]
  have hint_all : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', 0))
      {y : ℝ | ε' < |y| ∧ |y| < ε} volume := by
    rw [hsplit]; exact hint_neg.union hint_pos
  have hint_F : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', y))
      {y : ℝ | ε' < |y| ∧ |y| < ε} volume := by
    rw [hsplit]
    have hslice_cont : Continuous (fun y : ℝ ↦ F (x', y)) :=
      F.continuous.comp (continuous_const.prodMk continuous_id)
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', y)) (Icc (-ε) (-ε')) := by
        intro y hy
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.2])
        exact (Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul
          hslice_cont.continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · have hcont : ContinuousOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', y)) (Icc ε' ε) := by
        intro y hy
        have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
        exact (Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul
          hslice_cont.continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [pvSlice, ← sub_zero (∫ y in _, _), ← hodd, ← integral_sub hint_F hint_all]
  congr 1 with y
  ring

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Estimate: $|\int_{\varepsilon' < |y| < \varepsilon} \frac{1}{y} F(x', y)\,dy|
\le 2(\varepsilon - \varepsilon') (1 + \|x'\|)^{-(d' + 1)} |F|_{1, d' + 1}$. -/
theorem norm_pvSlice_le (F : 𝓢(E' × ℝ, ℂ)) (x' : E') {ε' ε : ℝ} (hε' : 0 < ε') (hε : ε' ≤ ε) :
    ‖pvSlice F x' ε' ε‖ ≤
      2 * (ε - ε') * (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ)) *
        schwartzFunctional 1 (Module.finrank ℝ E' + 1) F := by
  set p := Module.finrank ℝ E' + 1
  set M := (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F
  have hM_nonneg : 0 ≤ M := by
    have := schwartzFunctional_nonneg 1 p F
    positivity
  have hderiv_bound : ∀ y : ℝ, ‖fderiv ℝ (fun z : ℝ ↦ F (x', z)) y‖ ≤ M := by
    intro y
    have hcomp : fderiv ℝ (fun z : ℝ ↦ F (x', z)) y =
        (fderiv ℝ F (x', y)).comp (ContinuousLinearMap.inr ℝ E' ℝ) := by
      have hf := (F.differentiableAt (x := (x', y))).hasFDerivAt.comp y
        (hasFDerivAt_const x' y |>.prodMk (hasFDerivAt_id y))
      exact hf.fderiv
    rw [hcomp]
    have hnr : ‖(ContinuousLinearMap.inr ℝ E' ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun z ↦ by simp [Prod.norm_def]
    have hp_nonpos : -(p : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    calc ‖(fderiv ℝ F (x', y)).comp (ContinuousLinearMap.inr ℝ E' ℝ)‖
        ≤ ‖fderiv ℝ F (x', y)‖ * ‖(ContinuousLinearMap.inr ℝ E' ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ F (x', y)‖ * 1 := by gcongr
      _ = ‖fderiv ℝ F (x', y)‖ := mul_one _
      _ ≤ (1 + ‖(x', y)‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
          rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
            Real.rpow_natCast]
          exact norm_fderiv_le_schwartzFunctional F le_rfl p (x', y)
      _ ≤ (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
          have hsf := schwartzFunctional_nonneg 1 p F
          have hrp : (1 + ‖(x', y)‖) ^ (-(p : ℝ)) ≤ (1 + ‖x'‖) ^ (-(p : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact le_max_left _ _)
              hp_nonpos
          gcongr
  have hlip : LipschitzWith ⟨M, hM_nonneg⟩ (fun z : ℝ ↦ F (x', z)) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (F.differentiable.comp
      (differentiable_const x' |>.prodMk differentiable_id)) z) hderiv_bound
  rw [pvSlice_eq_sub_zero F x' hε' hε]
  set S := {y : ℝ | ε' < |y| ∧ |y| < ε}
  have hS_eq : S = Ioo (-ε) (-ε') ∪ Ioo ε' ε := by
    ext y; simp only [S, mem_ofPred_eq, mem_union, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 y with hy | hy
      · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [abs_of_neg hy] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]; exact measurableSet_Ioo.union measurableSet_Ioo
  have hvol : volume.real S ≤ 2 * (ε - ε') := by
    have hdiff_nn : 0 ≤ ε - ε' := sub_nonneg.mpr hε
    have h1 : volume.real (Ioo (-ε) (-ε')) = ε - ε' := by
      simp [Real.volume_real_Ioo, show -ε' - -ε = ε - ε' by ring, max_eq_left hdiff_nn]
    have h2 : volume.real (Ioo ε' ε) = ε - ε' := by
      simp [Real.volume_real_Ioo, max_eq_left hdiff_nn]
    have hu := measureReal_union_le (μ := volume) (Ioo (-ε) (-ε')) (Ioo ε' ε)
    rw [hS_eq]
    linarith
  have hslice_cont : Continuous (fun y : ℝ ↦ F (x', y)) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  calc ‖∫ y in S, ((y : ℂ))⁻¹ * (F (x', y) - F (x', 0))‖
      ≤ ∫ y in S, ‖((y : ℂ))⁻¹ * (F (x', y) - F (x', 0))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in S, M := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := ?_)) hS_meas fun y hy ↦ ?_
        · rw [hS_eq]
          refine IntegrableOn.union ?_ ?_
          · have hcont : ContinuousOn (fun y : ℝ ↦ ‖((y : ℂ))⁻¹ * (F (x', y) - F (x', 0))‖)
                (Icc (-ε) (-ε')) := by
              intro y hy
              have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.2])
              exact ((Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul
                (hslice_cont.sub continuous_const).continuousWithinAt).norm
            exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          · have hcont : ContinuousOn (fun y : ℝ ↦ ‖((y : ℂ))⁻¹ * (F (x', y) - F (x', 0))‖)
                (Icc ε' ε) := by
              intro y hy
              have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
              exact ((Complex.continuous_ofReal.continuousWithinAt.inv₀ hy0).mul
                (hslice_cont.sub continuous_const).continuousWithinAt).norm
            exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        · rw [hS_eq]
          exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
            ⟨measure_Ioo_lt_top, measure_Ioo_lt_top⟩)).ne
        · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hy0 : 0 < |y| := lt_trans hε' hy.1
          rw [inv_mul_le_iff₀ hy0, mul_comm]
          have hdist := hlip.dist_le_mul y 0
          rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.norm_eq_abs] at hdist
          exact hdist
    _ = volume.real S * M := by rw [setIntegral_const]; simp [smul_eq_mul]
    _ ≤ 2 * (ε - ε') * M := by gcongr
    _ = 2 * (ε - ε') * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
        simp only [M]; ring

/-- Difference bound `‖pvTruncated F ε₁ - pvTruncated F ε₂‖ ≤ C * (ε₂ - ε₁) * |F|_{1, d'+1}`
for `0 < ε₁ ≤ ε₂`. -/
theorem norm_pvTruncated_sub_le (F : 𝓢(E' × ℝ, ℂ)) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    ‖pvTruncated F ε₁ - pvTruncated F ε₂‖ ≤
      2 * (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) *
        (ε₂ - ε₁) * schwartzFunctional 1 (Module.finrank ℝ E' + 1) F := by
  set p := Module.finrank ℝ E' + 1
  have hint_x' : Integrable (fun x' : E' ↦ (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
    integrable_one_add_norm_rpow_neg E'
  have hset_diff : {q : E' × ℝ | ε₁ < |q.2|} \ {q : E' × ℝ | ε₂ < |q.2|} =
      {q : E' × ℝ | ε₁ < |q.2| ∧ |q.2| ≤ ε₂} := by
    ext q
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  have hsub_meas : MeasurableSet {q : E' × ℝ | ε₂ < |q.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
  have hbig_meas : MeasurableSet {q : E' × ℝ | ε₁ < |q.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
  have hint_big : IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F q)
      {q : E' × ℝ | ε₁ < |q.2|} volume :=
    integrableOn_inv_snd_mul_schwartz F hε₁
  have hint_strip : IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F q)
      {q : E' × ℝ | ε₁ < |q.2| ∧ |q.2| ≤ ε₂} volume :=
    hint_big.mono_set (fun q hq ↦ hq.1)
  have hdiff : pvTruncated F ε₁ - pvTruncated F ε₂ = ∫ x' : E', pvSlice F x' ε₁ ε₂ := by
    rw [pvTruncated_def, pvTruncated_def, ← setIntegral_sdiff hsub_meas hint_big
      (fun q hq ↦ hle.trans_lt hq), hset_diff]
    have hstrip_ind : ∫ q in {q : E' × ℝ | ε₁ < |q.2| ∧ |q.2| ≤ ε₂}, ((q.2 : ℂ))⁻¹ * F q =
        ∫ x' : E', ∫ y in {y : ℝ | ε₁ < |y| ∧ |y| ≤ ε₂}, ((y : ℂ))⁻¹ * F (x', y) := by
      have hm : MeasurableSet {q : E' × ℝ | ε₁ < |q.2| ∧ |q.2| ≤ ε₂} := by
        rw [← hset_diff]; exact hbig_meas.diff hsub_meas
      have hm_slice : MeasurableSet {y : ℝ | ε₁ < |y| ∧ |y| ≤ ε₂} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isClosed_le continuous_abs continuous_const).measurableSet
      rw [← integral_indicator hm, Measure.volume_eq_prod,
        integral_prod _ (hint_strip.integrable_indicator hm)]
      congr 1 with x'
      symm
      rw [← integral_indicator hm_slice]
      congr 1 with y
    rw [hstrip_ind]
    congr 1 with x'
    refine setIntegral_congr_set ?_
    have hsymm : {y : ℝ | ε₁ < |y| ∧ |y| ≤ ε₂} \ {y : ℝ | ε₁ < |y| ∧ |y| < ε₂} ⊆
        {-ε₂, ε₂} := by
      intro y hy
      simp only [Set.mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hy ⊢
      have heq2 : |y| = ε₂ := le_antisymm hy.1.2 (le_of_not_gt fun hlt ↦ hy.2 ⟨hy.1.1, hlt⟩)
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩
      · right; linarith
      · left; linarith
    rw [ae_eq_set]
    refine ⟨measure_mono_null hsymm ((Set.toFinite _).measure_zero _),
      measure_mono_null (fun y hy ↦ False.elim (hy.2 ⟨hy.1.1, hy.1.2.le⟩)) measure_empty⟩
  rw [hdiff]
  calc ‖∫ x' : E', pvSlice F x' ε₁ ε₂‖
      ≤ ∫ x' : E', ‖pvSlice F x' ε₁ ε₂‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x' : E', 2 * (ε₂ - ε₁) * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((hint_x'.const_mul (2 * (ε₂ - ε₁))).mul_const _)
          (ae_of_all _ fun x' ↦ norm_pvSlice_le F x' hε₁ hle)
    _ = 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (ε₂ - ε₁) * schwartzFunctional 1 p F := by
        simp_rw [mul_assoc, integral_const_mul, ← mul_assoc, integral_mul_const]
        ring

/-- Convergence rate and existence of the Cauchy principal value
$\mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{x_n} F(x)\,dx$
for $F \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$. -/
theorem tendsto_pvTruncated (F : 𝓢(E' × ℝ, ℂ)) :
    Tendsto (pvTruncated F) (𝓝[>] (0 : ℝ)) (𝓝 (pvIntegral F)) := by
  set p := Module.finrank ℝ E' + 1
  set I₀ := ∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))
  have hcauchy : Cauchy (Filter.map (pvTruncated F) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun δ hδ ↦ ?_⟩
    set K := 2 * I₀ * schwartzFunctional 1 p F + 1
    have hK : 0 < K := by
      have : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
      have := schwartzFunctional_nonneg 1 p F
      positivity
    have hrad : (0 : ℝ) < δ / (2 * K) := by positivity
    have hmem : Ioo (0 : ℝ) (δ / (2 * K)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hrad
    refine ⟨pvTruncated F '' Ioo (0 : ℝ) (δ / (2 * K)), Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨ε₁, hε₁, rfl⟩ _ ⟨ε₂, hε₂, rfl⟩
    wlog hle : ε₁ ≤ ε₂ generalizing ε₁ ε₂
    · rw [dist_comm]; exact this ε₂ hε₂ ε₁ hε₁ (le_of_not_ge hle)
    rw [dist_eq_norm]
    calc ‖pvTruncated F ε₁ - pvTruncated F ε₂‖
        ≤ 2 * I₀ * (ε₂ - ε₁) * schwartzFunctional 1 p F :=
          norm_pvTruncated_sub_le F hε₁.1 hle
      _ ≤ (ε₂ - ε₁) * K := by
          have : 0 ≤ ε₂ - ε₁ := sub_nonneg.mpr hle
          have : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
          have := schwartzFunctional_nonneg 1 p F
          dsimp only [K]
          nlinarith
      _ < δ := by
          have : ε₂ - ε₁ < δ / (2 * K) := by linarith [hε₁.1, hε₂.2]
          calc (ε₂ - ε₁) * K < (δ / (2 * K)) * K := by gcongr
            _ = δ / 2 := by field_simp [hK.ne']
            _ < δ := by linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  change Tendsto (pvTruncated F) (𝓝[>] (0 : ℝ)) (𝓝 L) at hL
  have hlim : pvIntegral F = L := hL.limUnder_eq
  rwa [hlim]

/-- Convergence rate:
`‖pvTruncated F ε - pvIntegral F‖ ≤ C_n * ε * |F|_{1, d'+1}` for `0 < ε`. -/
theorem norm_pvTruncated_sub_pvIntegral_le (F : 𝓢(E' × ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ‖pvTruncated F ε - pvIntegral F‖ ≤
      2 * (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) *
        ε * schwartzFunctional 1 (Module.finrank ℝ E' + 1) F := by
  set p := Module.finrank ℝ E' + 1
  set C := 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * schwartzFunctional 1 p F
  have htend : Tendsto (fun ε' : ℝ ↦ ‖pvTruncated F ε - pvTruncated F ε'‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖pvTruncated F ε - pvIntegral F‖) :=
    (tendsto_const_nhds.sub (tendsto_pvTruncated F)).norm
  have hev : ∀ᶠ ε' : ℝ in 𝓝[>] (0 : ℝ), ‖pvTruncated F ε - pvTruncated F ε'‖ ≤ C * ε := by
    filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε'
    rw [norm_sub_rev]
    calc ‖pvTruncated F ε' - pvTruncated F ε‖
        ≤ 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (ε - ε') * schwartzFunctional 1 p F :=
          norm_pvTruncated_sub_le F hε'.1 hε'.2.le
      _ = C * (ε - ε') := by dsimp only [C]; ring
      _ ≤ C * ε := by
          have : 0 ≤ C := by
            have : 0 ≤ ∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ)) := integral_nonneg fun _ ↦ by positivity
            have := schwartzFunctional_nonneg 1 p F
            positivity
          gcongr; linarith [hε'.1]
  have hlim_le : ‖pvTruncated F ε - pvIntegral F‖ ≤ C * ε :=
    le_of_tendsto htend hev
  calc ‖pvTruncated F ε - pvIntegral F‖ ≤ C * ε := hlim_le
    _ = 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * ε * schwartzFunctional 1 p F := by
        dsimp only [C]; ring

/-- Uniform bound: `‖pvTruncated F ε‖ ≤ C_n * |F|_{1, d'+3}` for `0 < ε ≤ 1`. -/
theorem norm_pvTruncated_le (F : 𝓢(E' × ℝ, ℂ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ‖pvTruncated F ε‖ ≤
      (2 * (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) +
        (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) *
          (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) *
        schwartzFunctional 1 (Module.finrank ℝ E' + 3) F := by
  set p := Module.finrank ℝ E' + 1
  have hint_x' : Integrable (fun x' : E' ↦ (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
    integrable_one_add_norm_rpow_neg E'
  have hint_y : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
    simpa using integrable_one_add_norm_rpow_neg ℝ
  have h1 : ‖pvTruncated F 1‖ ≤
      ((∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) *
        schwartzFunctional 1 (p + 2) F := by
    rw [pvTruncated_def]
    have hmeas : MeasurableSet {q : E' × ℝ | (1 : ℝ) < |q.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
    have hprod_int : Integrable (fun q : E' × ℝ ↦
        (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) volume :=
      hint_x'.mul_prod hint_y
    have hsf := schwartzFunctional_nonneg 1 (p + 2) F
    calc ‖∫ q in {q : E' × ℝ | (1 : ℝ) < |q.2|}, ((q.2 : ℂ))⁻¹ * F q‖
        ≤ ∫ q in {q : E' × ℝ | (1 : ℝ) < |q.2|}, ‖((q.2 : ℂ))⁻¹ * F q‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in {q : E' × ℝ | (1 : ℝ) < |q.2|},
            ((1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) *
              schwartzFunctional 1 (p + 2) F := by
          refine setIntegral_mono_on (integrableOn_inv_snd_mul_schwartz F zero_lt_one).norm
            (hprod_int.mul_const _).integrableOn hmeas fun q hq ↦ ?_
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hinv : |q.2|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
          have hF : ‖F q‖ ≤ (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) *
              schwartzFunctional 1 (p + 2) F := by
            rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
              Real.rpow_natCast]
            exact norm_apply_le_schwartzFunctional F 1 (p + 2) q
          have hprod : (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ) ≤
              (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by
            have h1q : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
            have h2q : 1 + ‖q.2‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_right _ _
            calc (1 + ‖q.1‖) ^ (p : ℝ) * (1 + ‖q.2‖) ^ (2 : ℝ)
                ≤ (1 + ‖q‖) ^ (p : ℝ) * (1 + ‖q‖) ^ (2 : ℝ) := by gcongr
              _ = (1 + ‖q‖) ^ ((p : ℝ) + (2 : ℝ)) := (Real.rpow_add (by positivity) _ _).symm
              _ = (1 + ‖q‖) ^ ((p + 2 : ℕ) : ℝ) := by congr 1; push_cast; ring
          have hinv_rpow : (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) ≤
              (1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
              Real.rpow_neg (by positivity), ← mul_inv,
              inv_le_inv₀ (by positivity) (by positivity)]
            exact hprod
          calc |q.2|⁻¹ * ‖F q‖ ≤ 1 * ‖F q‖ := by gcongr
            _ = ‖F q‖ := one_mul _
            _ ≤ (1 + ‖q‖) ^ (-((p + 2 : ℕ) : ℝ)) * schwartzFunctional 1 (p + 2) F := hF
            _ ≤ ((1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) *
                  schwartzFunctional 1 (p + 2) F := by gcongr
      _ ≤ ∫ q : E' × ℝ,
            ((1 + ‖q.1‖) ^ (-(p : ℝ)) * (1 + ‖q.2‖) ^ (-2 : ℝ)) *
              schwartzFunctional 1 (p + 2) F :=
          setIntegral_le_integral (hprod_int.mul_const _) (ae_of_all _ fun _ ↦ by positivity)
      _ = ((∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) *
            schwartzFunctional 1 (p + 2) F := by
          rw [Measure.volume_eq_prod, integral_mul_const]
          congr 1
          exact integral_prod_mul (fun x' : E' ↦ (1 + ‖x'‖) ^ (-(p : ℝ)))
            (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ))
  have hle_sf : schwartzFunctional 1 p F ≤ schwartzFunctional 1 (p + 2) F := by
    refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
    have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hp : p ≤ p + 2 := by omega
    calc (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j.1 F x‖
        ≤ (1 + ‖x‖) ^ (p + 2) * ‖iteratedFDeriv ℝ j.1 F x‖ := by gcongr
      _ ≤ schwartzFunctional 1 (p + 2) F :=
          norm_iteratedFDeriv_le_schwartzFunctional F (Nat.le_of_lt_succ j.2) _ x
  have hsub : ‖pvTruncated F ε - pvTruncated F 1‖ ≤
      2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * schwartzFunctional 1 (p + 2) F := by
    have hI0 : 0 ≤ ∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ)) := integral_nonneg fun _ ↦ by positivity
    have hsf0 : 0 ≤ schwartzFunctional 1 p F := schwartzFunctional_nonneg 1 p F
    calc ‖pvTruncated F ε - pvTruncated F 1‖
        ≤ 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (1 - ε) * schwartzFunctional 1 p F :=
          norm_pvTruncated_sub_le F hε0 hε1
      _ ≤ 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * 1 * schwartzFunctional 1 (p + 2) F := by
          gcongr
          linarith
      _ = 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * schwartzFunctional 1 (p + 2) F := by ring
  calc ‖pvTruncated F ε‖
      = ‖(pvTruncated F ε - pvTruncated F 1) + pvTruncated F 1‖ := by ring_nf
    _ ≤ ‖pvTruncated F ε - pvTruncated F 1‖ + ‖pvTruncated F 1‖ := norm_add_le _ _
    _ ≤ (2 * (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) +
          (∫ x' : E', (1 + ‖x'‖) ^ (-(p : ℝ))) * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) *
          schwartzFunctional 1 (p + 2) F := by linarith

/-- Uniform bound for the principal value limit:
`‖pvIntegral F‖ ≤ C_n * |F|_{1, d'+3}`. -/
theorem norm_pvIntegral_le (F : 𝓢(E' × ℝ, ℂ)) :
    ‖pvIntegral F‖ ≤
      (2 * (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) +
        (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) *
          (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) *
        schwartzFunctional 1 (Module.finrank ℝ E' + 3) F := by
  refine le_of_tendsto (tendsto_pvTruncated F).norm ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact norm_pvTruncated_le F hε.1 hε.2.le

/-- Slice of a Schwartz function on `E' × ℝ` at fixed `x' : E'` is a 1D Schwartz function. -/
noncomputable def schwartzSlice (F : 𝓢(E' × ℝ, ℂ)) (x' : E') : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (g := fun y : ℝ ↦ (x', y))
    (by
      have heq : (fun y : ℝ ↦ (x', y)) =
          fun y : ℝ ↦ ContinuousLinearMap.inr ℝ E' ℝ y + (x', 0) := by
        ext y <;> simp
      rw [heq]
      exact (ContinuousLinearMap.inr ℝ E' ℝ).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const (x', 0)))
    (AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ by
      simp [Prod.dist_eq])
    F

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
@[simp]
lemma schwartzSlice_apply (F : 𝓢(E' × ℝ, ℂ)) (x' : E') (y : ℝ) :
    schwartzSlice F x' y = F (x', y) := by
  simp [schwartzSlice, SchwartzMap.compCLMOfAntilipschitz_apply]

/-- Convergence of the 1D truncated singular integral for any 1D Schwartz function. -/
theorem tendsto_pvTruncated1D (F : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z)
      (𝓝[>] (0 : ℝ)) (𝓝 (pvIntegral1D F)) := by
  have hcauchy : Cauchy (Filter.map
      (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun δ hδ ↦ ?_⟩
    set K := 2 * schwartzFunctional 1 1 F + 1
    have hK : 0 < K := by
      have := schwartzFunctional_nonneg 1 1 F
      positivity
    have hrad : (0 : ℝ) < δ / (2 * K) := by positivity
    have hmem : Ioo (0 : ℝ) (δ / (2 * K)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hrad
    refine ⟨(fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z) ''
        Ioo (0 : ℝ) (δ / (2 * K)), Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨ε₁, hε₁, rfl⟩ _ ⟨ε₂, hε₂, rfl⟩
    wlog hle : ε₁ ≤ ε₂ generalizing ε₁ ε₂
    · rw [dist_comm]; exact this ε₂ hε₂ ε₁ hε₁ (le_of_not_ge hle)
    rw [dist_eq_norm]
    let e0 : (EuclideanSpace ℝ (Fin 0) × ℝ) ≃L[ℝ] ℝ :=
      { toFun := fun q ↦ q.2
        invFun := fun y ↦ (0, y)
        left_inv := fun q ↦ by
          ext : 1
          · ext i; exact Fin.elim0 i
          · rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_snd
        continuous_invFun := continuous_const.prodMk continuous_id }
    let F₂ : 𝓢(EuclideanSpace ℝ (Fin 0) × ℝ, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e0 F
    have hsf_le : schwartzFunctional 1 1 F₂ ≤ schwartzFunctional 1 1 F := by
      refine ciSup_le fun j ↦ ciSup_le fun q ↦ ?_
      have hq_norm : ‖q‖ = |q.2| := by
        have hq1 : q.1 = 0 := by ext i; exact Fin.elim0 i
        rw [Prod.norm_def, hq1, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
      have hderiv : ‖iteratedFDeriv ℝ j.1 (F₂ : EuclideanSpace ℝ (Fin 0) × ℝ → ℂ) q‖ ≤
          ‖iteratedFDeriv ℝ j.1 F q.2‖ := by
        have hcomp : (F₂ : EuclideanSpace ℝ (Fin 0) × ℝ → ℂ) = F ∘ e0.toContinuousLinearMap := rfl
        rw [hcomp, e0.toContinuousLinearMap.iteratedFDeriv_comp_right
          (F.smooth (j.1 : ℕ∞)) _ (by simp)]
        have he0_op : ‖e0.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
            simp [e0, Prod.norm_def]
        have hprod : ∏ _ : Fin j.1, ‖e0.toContinuousLinearMap‖ ≤ 1 := by
          simpa using pow_le_one₀ (norm_nonneg _) he0_op (n := j.1)
        calc ‖(iteratedFDeriv ℝ j.1 F (e0.toContinuousLinearMap q)).compContinuousLinearMap
              fun _ ↦ e0.toContinuousLinearMap‖
            ≤ ‖iteratedFDeriv ℝ j.1 F (e0.toContinuousLinearMap q)‖ *
                ∏ _ : Fin j.1, ‖e0.toContinuousLinearMap‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ = ‖iteratedFDeriv ℝ j.1 F q.2‖ * ∏ _ : Fin j.1, ‖e0.toContinuousLinearMap‖ := rfl
          _ ≤ ‖iteratedFDeriv ℝ j.1 F q.2‖ * 1 := by gcongr
          _ = ‖iteratedFDeriv ℝ j.1 F q.2‖ := mul_one _
      calc (1 + ‖q‖) ^ 1 * ‖iteratedFDeriv ℝ j.1 F₂ q‖
          ≤ (1 + |q.2|) ^ 1 * ‖iteratedFDeriv ℝ j.1 F q.2‖ := by rw [hq_norm]; gcongr
        _ ≤ schwartzFunctional 1 1 F :=
          norm_iteratedFDeriv_le_schwartzFunctional F (Nat.le_of_lt_succ j.2) 1 q.2
    have hslice1D : ‖∫ y in {y : ℝ | ε₁ < |y| ∧ |y| < ε₂}, ((y : ℂ))⁻¹ * F y‖ ≤
        2 * (ε₂ - ε₁) * schwartzFunctional 1 1 F := by
      have h := norm_pvSlice_le F₂ 0 hε₁.1 hle
      have heq_l : pvSlice F₂ 0 ε₁ ε₂ =
          ∫ y in {y : ℝ | ε₁ < |y| ∧ |y| < ε₂}, ((y : ℂ))⁻¹ * F y := by
        simp [pvSlice, F₂, e0]
      rw [heq_l] at h
      calc ‖∫ y in {y : ℝ | ε₁ < |y| ∧ |y| < ε₂}, ((y : ℂ))⁻¹ * F y‖
          ≤ 2 * (ε₂ - ε₁) * (1 + ‖(0 : EuclideanSpace ℝ (Fin 0))‖) ^
              (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 : ℕ) : ℝ)) *
              schwartzFunctional 1 (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1) F₂ := h
        _ = 2 * (ε₂ - ε₁) * schwartzFunctional 1 1 F₂ := by simp
        _ ≤ 2 * (ε₂ - ε₁) * schwartzFunctional 1 1 F := by
              have : 0 ≤ ε₂ - ε₁ := sub_nonneg.mpr hle
              gcongr
    have hset_diff : {z : ℝ | ε₁ < |z|} \ {z : ℝ | ε₂ < |z|} =
        {z : ℝ | ε₁ < |z| ∧ |z| ≤ ε₂} := by
      ext z
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
    have hm1 : MeasurableSet {z : ℝ | ε₁ < |z|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hm2 : MeasurableSet {z : ℝ | ε₂ < |z|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hint1 : IntegrableOn (fun z : ℝ ↦ ((z : ℂ))⁻¹ * F z) {z : ℝ | ε₁ < |z|} volume := by
      refine (schwartz_integrable_real F).integrableOn.bdd_mul (c := ε₁⁻¹) ?_ ?_
      · exact Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm1] with z hz
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ hε₁.1 hz.le
    rw [← setIntegral_sdiff hm2 hint1 (fun z hz ↦ hle.trans_lt hz), hset_diff]
    have hcongr : ∫ z in {z : ℝ | ε₁ < |z| ∧ |z| ≤ ε₂}, ((z : ℂ))⁻¹ * F z =
        ∫ z in {z : ℝ | ε₁ < |z| ∧ |z| < ε₂}, ((z : ℂ))⁻¹ * F z := by
      refine setIntegral_congr_set ?_
      have hsymm : {z : ℝ | ε₁ < |z| ∧ |z| ≤ ε₂} \ {z : ℝ | ε₁ < |z| ∧ |z| < ε₂} ⊆
          {-ε₂, ε₂} := by
        intro z hz
        simp only [Set.mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hz ⊢
        have heq2 : |z| = ε₂ := le_antisymm hz.1.2 (le_of_not_gt fun hlt ↦ hz.2 ⟨hz.1.1, hlt⟩)
        rcases abs_cases z with ⟨_, _⟩ | ⟨_, _⟩
        · right; linarith
        · left; linarith
      rw [ae_eq_set]
      refine ⟨measure_mono_null hsymm ((Set.toFinite _).measure_zero _),
        measure_mono_null (fun z hz ↦ False.elim (hz.2 ⟨hz.1.1, hz.1.2.le⟩)) measure_empty⟩
    rw [hcongr]
    calc ‖∫ z in {z : ℝ | ε₁ < |z| ∧ |z| < ε₂}, ((z : ℂ))⁻¹ * F z‖
        ≤ 2 * (ε₂ - ε₁) * schwartzFunctional 1 1 F := hslice1D
      _ ≤ (ε₂ - ε₁) * K := by
          have : 0 ≤ ε₂ - ε₁ := sub_nonneg.mpr hle
          have := schwartzFunctional_nonneg 1 1 F
          dsimp only [K]
          nlinarith
      _ < δ := by
          have : ε₂ - ε₁ < δ / (2 * K) := by linarith [hε₁.1, hε₂.2]
          calc (ε₂ - ε₁) * K < (δ / (2 * K)) * K := by gcongr
            _ = δ / 2 := by field_simp [hK.ne']
            _ < δ := by linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  change Tendsto (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * F z)
    (𝓝[>] (0 : ℝ)) (𝓝 L) at hL
  have hlim : pvIntegral1D F = L := hL.limUnder_eq
  rwa [hlim]

/-- Fubini interchange:
$\mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{y} F(x', y)\,dx'\,dy =
\int_{E'} \mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{y} F(x', y)\,dy\,dx'$. -/
theorem pvIntegral_eq_integral_pvIntegral1D (F : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral F = ∫ x' : E', pvIntegral1D (fun y : ℝ ↦ F (x', y)) := by
  set p := Module.finrank ℝ E' + 1
  have hint_x' : Integrable (fun x' : E' ↦ (1 + ‖x'‖) ^ (-(p : ℝ))) volume :=
    integrable_one_add_norm_rpow_neg E'
  have hlim_slice : ∀ x' : E',
      Tendsto (fun ε : ℝ ↦ ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F (x', y))
        (𝓝[>] (0 : ℝ)) (𝓝 (pvIntegral1D (fun y : ℝ ↦ F (x', y)))) :=
    fun x' ↦ tendsto_pvTruncated1D (schwartzSlice F x')
  set K := (2 * schwartzFunctional 1 p F +
    (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * schwartzFunctional 1 (p + 2) F)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x' : E',
      ‖∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F (x', y)‖ ≤
        K * (1 + ‖x'‖) ^ (-(p : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε x'
    have hsplit : {y : ℝ | ε < |y|} =
        {y : ℝ | ε < |y| ∧ |y| < 1} ∪ {y : ℝ | 1 ≤ |y|} := by
      ext y; simp only [mem_ofPred_eq, mem_union]; constructor
      · intro hy; by_cases h1 : |y| < 1 <;> [exact Or.inl ⟨hy, h1⟩; exact Or.inr (not_lt.mp h1)]
      · rintro (⟨hy, _⟩ | h1) <;> [exact hy; exact hε.2.trans_le h1]
    have hdisj : Disjoint {y : ℝ | ε < |y| ∧ |y| < 1} {y : ℝ | 1 ≤ |y|} := by
      rw [Set.disjoint_left]; intro y hy1 hy2
      simp only [mem_ofPred_eq] at hy1 hy2
      linarith [hy1.2, hy2]
    have hm1 : MeasurableSet {y : ℝ | ε < |y| ∧ |y| < 1} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    have hm2 : MeasurableSet {y : ℝ | (1 : ℝ) ≤ |y|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hint1 : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', y))
        {y : ℝ | ε < |y| ∧ |y| < 1} volume := by
      refine (schwartz_integrable_real (schwartzSlice F x')).integrableOn.bdd_mul (c := ε⁻¹) ?_ ?_
      · exact Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm1] with y hy
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ hε.1 hy.1.le
    have hint2 : IntegrableOn (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F (x', y))
        {y : ℝ | (1 : ℝ) ≤ |y|} volume := by
      refine (schwartz_integrable_real (schwartzSlice F x')).integrableOn.bdd_mul (c := 1) ?_ ?_
      · exact Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm2] with y hy
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_le_one_of_one_le₀ hy
    rw [hsplit, setIntegral_union hdisj hm2 hint1 hint2]
    have hb1 : ‖∫ y in {y : ℝ | ε < |y| ∧ |y| < 1}, ((y : ℂ))⁻¹ * F (x', y)‖ ≤
        2 * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
      calc ‖pvSlice F x' ε 1‖
          ≤ 2 * (1 - ε) * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F :=
            norm_pvSlice_le F x' hε.1 hε.2.le
        _ ≤ 2 * 1 * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by
            have := schwartzFunctional_nonneg 1 p F
            gcongr; linarith [hε.1]
        _ = 2 * (1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 p F := by ring
    have hb2 : ‖∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, ((y : ℂ))⁻¹ * F (x', y)‖ ≤
        (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * (1 + ‖x'‖) ^ (-(p : ℝ)) *
          schwartzFunctional 1 (p + 2) F := by
      have hint_r : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
        simpa using integrable_one_add_norm_rpow_neg ℝ
      have hsf := schwartzFunctional_nonneg 1 (p + 2) F
      calc ‖∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, ((y : ℂ))⁻¹ * F (x', y)‖
          ≤ ∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, ‖((y : ℂ))⁻¹ * F (x', y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, (1 + ‖y‖) ^ (-2 : ℝ) *
              ((1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 (p + 2) F) := by
            refine setIntegral_mono_on hint2.norm (hint_r.mul_const _).integrableOn hm2
              fun y hy ↦ ?_
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
            have hinv : |y|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
            have hF : ‖F (x', y)‖ ≤ (1 + ‖(x', y)‖) ^ (-((p + 2 : ℕ) : ℝ)) *
                schwartzFunctional 1 (p + 2) F := by
              rw [Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
                Real.rpow_natCast]
              exact norm_apply_le_schwartzFunctional F 1 (p + 2) (x', y)
            have hprod : (1 + ‖y‖) ^ (2 : ℝ) * (1 + ‖x'‖) ^ (p : ℝ) ≤
                (1 + ‖(x', y)‖) ^ ((p + 2 : ℕ) : ℝ) := by
              have h1 : 1 + ‖y‖ ≤ 1 + ‖(x', y)‖ := by gcongr; exact le_max_right _ _
              have h2 : 1 + ‖x'‖ ≤ 1 + ‖(x', y)‖ := by gcongr; exact le_max_left _ _
              calc (1 + ‖y‖) ^ (2 : ℝ) * (1 + ‖x'‖) ^ (p : ℝ)
                  ≤ (1 + ‖(x', y)‖) ^ (2 : ℝ) * (1 + ‖(x', y)‖) ^ (p : ℝ) := by gcongr
                _ = (1 + ‖(x', y)‖) ^ ((2 : ℝ) + (p : ℝ)) :=
                    (Real.rpow_add (by positivity) _ _).symm
                _ = (1 + ‖(x', y)‖) ^ ((p + 2 : ℕ) : ℝ) := by
                    congr 1; push_cast; ring
            have hinv_rpow : (1 + ‖(x', y)‖) ^ (-((p + 2 : ℕ) : ℝ)) ≤
                (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖x'‖) ^ (-(p : ℝ)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                Real.rpow_neg (by positivity), ← mul_inv,
                inv_le_inv₀ (by positivity) (by positivity)]
              exact hprod
            calc |y|⁻¹ * ‖F (x', y)‖ ≤ 1 * ‖F (x', y)‖ := by gcongr
              _ = ‖F (x', y)‖ := one_mul _
              _ ≤ (1 + ‖(x', y)‖) ^ (-((p + 2 : ℕ) : ℝ)) * schwartzFunctional 1 (p + 2) F := hF
              _ ≤ ((1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖x'‖) ^ (-(p : ℝ))) *
                    schwartzFunctional 1 (p + 2) F := by gcongr
              _ = (1 + ‖y‖) ^ (-2 : ℝ) *
                    ((1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 (p + 2) F) := by ring
        _ ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) *
              ((1 + ‖x'‖) ^ (-(p : ℝ)) * schwartzFunctional 1 (p + 2) F) :=
            setIntegral_le_integral (hint_r.mul_const _) (ae_of_all _ fun _ ↦ by positivity)
        _ = (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * (1 + ‖x'‖) ^ (-(p : ℝ)) *
              schwartzFunctional 1 (p + 2) F := by rw [integral_mul_const]; ring
    calc ‖(∫ y in {y : ℝ | ε < |y| ∧ |y| < 1}, ((y : ℂ))⁻¹ * F (x', y)) +
          ∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, ((y : ℂ))⁻¹ * F (x', y)‖
        ≤ ‖∫ y in {y : ℝ | ε < |y| ∧ |y| < 1}, ((y : ℂ))⁻¹ * F (x', y)‖ +
          ‖∫ y in {y : ℝ | (1 : ℝ) ≤ |y|}, ((y : ℂ))⁻¹ * F (x', y)‖ := norm_add_le _ _
      _ ≤ K * (1 + ‖x'‖) ^ (-(p : ℝ)) := by
          dsimp only [K]
          linarith [hb1, hb2]
  have hfub : ∀ ε : ℝ, 0 < ε →
      pvTruncated F ε = ∫ x' : E', ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F (x', y) := by
    intro ε hε
    rw [pvTruncated_def]
    have hmeas : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
    rw [← integral_indicator hmeas, Measure.volume_eq_prod,
      integral_prod _ ((integrableOn_inv_snd_mul_schwartz F hε).integrable_indicator hmeas)]
    congr 1 with x'
    rw [← integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
    congr 1 with y
  have hmeas_eps : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun x' : E' ↦ ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F (x', y)) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmeas : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
    have hint : Integrable (fun q : E' × ℝ ↦
        ({q : E' × ℝ | ε < |q.2|}.indicator (fun r : E' × ℝ ↦ ((r.2 : ℂ))⁻¹ * F r)) q) volume :=
      (integrableOn_inv_snd_mul_schwartz F hε).integrable_indicator hmeas
    rw [Measure.volume_eq_prod] at hint
    refine hint.integral_prod_left.aestronglyMeasurable.congr (ae_of_all _ fun x' ↦ ?_)
    dsimp only
    rw [← integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
    congr 1 with y
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (F := fun (ε : ℝ) (x' : E') ↦ ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F (x', y))
    (fun x' : E' ↦ K * (1 + ‖x'‖) ^ (-(p : ℝ)))
    hmeas_eps (hbound.mono fun _ h ↦ ae_of_all _ h) (hint_x'.const_mul K)
    (ae_of_all _ hlim_slice)
  have hdom' : Tendsto (pvTruncated F) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x' : E', pvIntegral1D (fun y : ℝ ↦ F (x', y)))) := by
    refine hdom.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hfub ε hε).symm
  exact tendsto_nhds_unique (tendsto_pvTruncated F) hdom'

end CauchyPrincipalValue

end Papers.arxiv_2210_17413
