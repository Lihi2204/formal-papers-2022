module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.FourierStieltjes
public import Papers.arxiv_2204_13667.ZolotarevKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Order.Monotone

/-!
# Khinchine's Functional, Negative-Variation Bounds, and Infinitely Divisible Approximations

Khinchine's logarithmic averaging functional $\chi_\delta(f)$, its representation against
Khinchine's averaged sinc kernel for quasi-infinitely divisible characteristic functions,
uniform total-variation boundedness under bounded negative spectral variation, nonvanishing of
infinitely divisible characteristic functions, and compound-Poisson monotone spectral
approximations of infinitely divisible distribution functions.

## Main declarations

* `Papers.arxiv_2204_13667.khinchineFunctional`,
  `Papers.arxiv_2204_13667.khinchineFunctional_charFunCdf_nonneg`,
  `Papers.arxiv_2204_13667.tendsto_khinchineFunctional_of_tendstoUniformlyOn`,
  `Papers.arxiv_2204_13667.khinchineFunctional_charFunCdf_eq_stieltjesIntegral`.
* `Papers.arxiv_2204_13667.isBoundedUnder_totalVariationReal_of_neg_bdd_of_limAtTop_bdd`,
  `Papers.arxiv_2204_13667.isBoundedUnder_totalVariationReal_of_weaklyConvergesBV_of_neg_bdd`,
  `Papers.arxiv_2204_13667.limsup_totalVariationReal_le_of_tendsto_limAtTop_of_neg_bdd`.
* `Papers.arxiv_2204_13667.IsInfinitelyDivisibleCdf.charFunCdf_ne_zero`,
  `Papers.arxiv_2204_13667.exists_monotone_qid_approx_of_isInfinitelyDivisibleCdf`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 1 (`main.tex` lines 114–118):
  `IsInfinitelyDivisibleCdf.charFunCdf_ne_zero`,
  `exists_monotone_qid_approx_of_isInfinitelyDivisibleCdf`.
* `arXiv:2204.13667v1`, Section 3 (`main.tex` lines 383–386):
  `isBoundedUnder_totalVariationReal_of_neg_bdd_of_limAtTop_bdd`.
* `arXiv:2204.13667v1`, Section 4 (`\label{conc_chiffn}`, `main.tex` lines 780–839):
  `khinchineFunctional`, `khinchineFunctional_charFunCdf_nonneg`,
  `tendsto_khinchineFunctional_of_tendstoUniformlyOn`,
  `khinchineFunctional_charFunCdf_eq_stieltjesIntegral`,
  `isBoundedUnder_totalVariationReal_of_weaklyConvergesBV_of_neg_bdd`,
  `limsup_totalVariationReal_le_of_tendsto_limAtTop_of_neg_bdd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Khinchine's logarithmic averaging functional -/

/-- Khinchine's logarithmic averaging functional
`-(1 / δ) * ∫ s in (0 : ℝ)..δ, Real.log ‖f s‖` on `[0, δ]`. -/
noncomputable def khinchineFunctional (δ : ℝ) (f : ℝ → ℂ) : ℝ :=
  -(1 / δ) * ∫ s in (0 : ℝ)..δ, Real.log ‖f s‖

/-- Explicit formula for `khinchineFunctional`. -/
theorem khinchineFunctional_def (δ : ℝ) (f : ℝ → ℂ) :
    khinchineFunctional δ f = -(1 / δ) * ∫ s in (0 : ℝ)..δ, Real.log ‖f s‖ := (rfl)

/-- Nonnegativity of `khinchineFunctional δ (charFunCdf F)` when `0 < δ`, `F` is a cumulative
distribution function, and `charFunCdf F` is nonvanishing on `[0, δ]`. -/
theorem khinchineFunctional_charFunCdf_nonneg {δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} (hF : IsCdf F)
    (hne : ∀ s ∈ Set.Icc (0 : ℝ) δ, charFunCdf F s ≠ 0) :
    0 ≤ khinchineFunctional δ (charFunCdf F) := by
  rw [khinchineFunctional_def, neg_mul, neg_nonneg]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [intervalIntegral.integral_of_le hδ.le]
  refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
  have hs_pos : 0 < ‖charFunCdf F s‖ := norm_pos_iff.mpr (hne s (Set.Ioc_subset_Icc_self hs))
  exact Real.log_nonpos hs_pos.le (norm_charFunCdf_le_one hF s)

/-- Uniform convergence on `[0, δ]` (`0 < δ`) of continuous functions `f_seq n` to a continuous
nonvanishing limit `f` implies convergence of `khinchineFunctional δ (f_seq n)` to
`khinchineFunctional δ f`. -/
theorem tendsto_khinchineFunctional_of_tendstoUniformlyOn {δ : ℝ} (hδ : 0 < δ)
    {f_seq : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (hf_seq_cont : ∀ n, Continuous (f_seq n))
    (hf_cont : Continuous f) (hf_ne : ∀ s ∈ Set.Icc (0 : ℝ) δ, f s ≠ 0)
    (hunif : TendstoUniformlyOn f_seq f Filter.atTop (Set.Icc (0 : ℝ) δ)) :
    Filter.Tendsto (fun n ↦ khinchineFunctional δ (f_seq n)) Filter.atTop
      (nhds (khinchineFunctional δ f)) := by
  have hK_ne : (Set.Icc (0 : ℝ) δ).Nonempty := ⟨0, left_mem_Icc.mpr hδ.le⟩
  obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hK_ne
    (continuous_norm.comp hf_cont).continuousOn
  obtain ⟨s₁, -, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne
    (continuous_norm.comp hf_cont).continuousOn
  set m : ℝ := ‖f s₀‖; have hm_pos : 0 < m := norm_pos_iff.mpr (hf_ne s₀ hs₀)
  set M : ℝ := ‖f s₁‖ + m
  have hL_ucont : UniformContinuousOn Real.log (Set.Icc (m / 2) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous <| Real.continuousOn_log.mono fun _ hx ↦
      ne_of_gt ((half_pos hm_pos).trans_le hx.1)
  have hg_int : IntervalIntegrable (fun s ↦ Real.log ‖f s‖) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ.le]
    exact (continuous_norm.comp hf_cont).continuousOn.log fun s hs ↦
      norm_ne_zero_iff.mpr (hf_ne s hs)
  suffices hint : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..δ, Real.log ‖f_seq n s‖) atTop
      (nhds (∫ s in (0 : ℝ)..δ, Real.log ‖f s‖)) by
    simpa only [khinchineFunctional_def] using hint.const_mul (-(1 / δ))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.uniformContinuousOn_iff.mp hL_ucont (ε / (2 * δ)) (div_pos hε (by positivity))
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (min (m / 2) ρ) (lt_min (half_pos hm_pos) hρ_pos)] with n hn
  have hfn_mem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) δ) :
      ‖f_seq n s‖ ∈ Set.Icc (m / 2) M ∧ ‖f s‖ ∈ Set.Icc (m / 2) M ∧
        dist ‖f_seq n s‖ ‖f s‖ < ρ := by
    have hd : ‖f_seq n s - f s‖ < min (m / 2) ρ := by
      simpa [dist_eq_norm, norm_sub_rev] using hn s hs
    have hd_m := hd.trans_le (min_le_left _ _); have hd_ρ := hd.trans_le (min_le_right _ _)
    have hlow_f : m ≤ ‖f s‖ := hs₀_min hs; have hhigh_f : ‖f s‖ ≤ ‖f s₁‖ := hs₁_max hs
    have habs : |‖f_seq n s‖ - ‖f s‖| ≤ ‖f_seq n s - f s‖ := abs_norm_sub_norm_le _ _
    exact ⟨⟨by linarith [(abs_le.mp habs).1], by dsimp [M]; linarith [(abs_le.mp habs).2]⟩,
      ⟨by linarith, by dsimp [M]; linarith⟩, (Real.dist_eq _ _).trans_lt (habs.trans_lt hd_ρ)⟩
  have hgn_int : IntervalIntegrable (fun s ↦ Real.log ‖f_seq n s‖) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ.le]
    exact (continuous_norm.comp (hf_seq_cont n)).continuousOn.log fun s hs ↦
      ne_of_gt ((half_pos hm_pos).trans_le (hfn_mem s hs).1.1)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hgn_int hg_int]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖Real.log ‖f_seq n s‖ - Real.log ‖f s‖‖ ≤ ε / (2 * δ) := fun s hs ↦ by
    obtain ⟨hm₁, hm₂, hdρ⟩ :=
      hfn_mem s (Set.Ioc_subset_Icc_self ((Set.uIoc_of_le hδ.le) ▸ hs))
    rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hρ ‖f_seq n s‖ hm₁ ‖f s‖ hm₂ hdρ).le
  calc
    ‖∫ s in (0 : ℝ)..δ, (Real.log ‖f_seq n s‖ - Real.log ‖f s‖)‖
      ≤ (ε / (2 * δ)) * |δ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by rw [sub_zero, abs_of_pos hδ]; field_simp
    _ < ε := half_lt_self hε

/-- Sinc-kernel Lebesgue–Stieltjes representation of `khinchineFunctional δ (charFunCdf F)` for
a distribution function `F` with quasi-infinitely divisible spectral pair `(γ, G)`. -/
theorem khinchineFunctional_charFunCdf_eq_stieltjesIntegral {τ δ : ℝ} {F : ℝ → ℝ} {γ : ℝ}
    {G : ℝ → ℝ} (h : HasQIDSpectralPair τ F γ G) (hδ : 0 < δ) :
    khinchineFunctional δ (charFunCdf F) = stieltjesIntegralReal G (khinchineSincKernel δ) := by
  have hlog (s : ℝ) : Real.log ‖charFunCdf F s‖ =
      -stieltjesIntegralReal G (cosineLevyKernel s) := by
    rw [h.charFunCdf_eq s, Complex.norm_exp, Real.log_exp, re_zolotarevExponent h.pos_tau]
  rw [khinchineFunctional_def, show (fun s : ℝ ↦ Real.log ‖charFunCdf F s‖) =
      fun s ↦ -stieltjesIntegralReal G (cosineLevyKernel s) from funext hlog,
    intervalIntegral.integral_neg, neg_mul_neg, one_div,
    intervalIntegral.integral_of_le hδ.le]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) δ)
  let Φ : ℝ → ℝ → ℂ := fun s x ↦ (cosineLevyKernel s x : ℂ)
  have hprod_int (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (Function.uncurry Φ) (ν.prod μ) := by
    have hcont : Continuous (Function.uncurry Φ) :=
      Complex.continuous_ofReal.comp continuous_cosineLevyKernel_uncurry
    have hs_int : Integrable (fun s : ℝ ↦ s ^ 2 / 2 + 2) ν :=
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 / 2 + 2).integrableOn_Ioc
    refine (hs_int.mul_prod (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨s, x⟩ ↦ ?_)
    simp only [Function.uncurry, Φ, Complex.norm_real, Real.norm_of_nonneg
      (cosineLevyKernel_nonneg s x), mul_one]
    exact cosineLevyKernel_le s x
  have hswap := integral_stieltjesIntegral_swap ν G (hprod_int _) (hprod_int _)
  have hlhs : ∫ s, stieltjesIntegral G (fun x ↦ Φ s x) ∂ν =
      ((∫ s in Set.Ioc (0 : ℝ) δ, stieltjesIntegralReal G (cosineLevyKernel s) : ℝ) : ℂ) := by
    simp only [Φ, stieltjesIntegral_ofReal, ν]
    exact integral_complex_ofReal
  have hrhs : stieltjesIntegral G (fun x ↦ ∫ s, Φ s x ∂ν) =
      ((δ * stieltjesIntegralReal G (khinchineSincKernel δ) : ℝ) : ℂ) := by
    have hinner (x : ℝ) : ∫ s, Φ s x ∂ν = ((δ * khinchineSincKernel δ x : ℝ) : ℂ) := by
      dsimp only [Φ, ν]
      rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le hδ.le]
      exact congr_arg Complex.ofReal ((inv_mul_eq_iff_eq_mul₀ hδ.ne').mp
        (intervalIntegral_cosineLevyKernel_eq_khinchineSincKernel hδ x))
    simp_rw [hinner]
    rw [stieltjesIntegral_ofReal, stieltjesIntegralReal_const_mul]
  have hreal : ∫ s in Set.Ioc (0 : ℝ) δ, stieltjesIntegralReal G (cosineLevyKernel s) =
      δ * stieltjesIntegralReal G (khinchineSincKernel δ) :=
    Complex.ofReal_inj.mp (hlhs ▸ hrhs ▸ hswap)
  rw [hreal, inv_mul_cancel_left₀ hδ.ne']

/-! ### Total-variation boundedness under bounded negative spectral variation -/

/-- Boundedness of `limAtTop (G_neg n)` and `limAtTop (G_seq n)` along monotone decompositions in
$\mathbf{V}$ implies uniform boundedness of `totalVariationReal (G_seq n)`. -/
theorem isBoundedUnder_totalVariationReal_of_neg_bdd_of_limAtTop_bdd
    {G_seq G_pos G_neg : ℕ → ℝ → ℝ}
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hbdd_top : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_seq n))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) := by
  obtain ⟨M_neg, hM_neg⟩ := hbdd_neg; obtain ⟨M_top, hM_top⟩ := hbdd_top
  refine ⟨M_top + 2 * M_neg, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_map.mp hM_neg, Filter.eventually_map.mp hM_top] with n hn ht
  linarith [(hdecomp n).totalVariationReal_le]

private lemma stieltjesIntegralReal_monotone_bounds {H k : ℝ → ℝ} {a b : ℝ}
    (hH : IsRightContBVZeroAtBot H) (hmono : Monotone H) (hk_cont : Continuous k)
    (hk_bounds : ∀ x, a ≤ k x ∧ k x ≤ b) :
    a * limAtTop H ≤ stieltjesIntegralReal H k ∧ stieltjesIntegralReal H k ≤ b * limAtTop H := by
  let μ : Measure ℝ := (hH.toStieltjesFunction hmono).measure
  have hk_int : Integrable k μ := Integrable.of_bound hk_cont.aestronglyMeasurable (max |a| |b|)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hk_bounds x).1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [(hk_bounds x).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hone : ∫ _, (1 : ℝ) ∂μ = limAtTop H := by
    rw [← stieltjesIntegralReal_eq_integral_of_monotone hH hmono, stieltjesIntegralReal_one hH]
  rw [stieltjesIntegralReal_eq_integral_of_monotone hH hmono]
  refine ⟨?_, ?_⟩
  · rw [← hone, ← integral_const_mul]
    exact integral_mono (integrable_const _) hk_int fun x ↦ by simpa using (hk_bounds x).1
  · rw [← hone, ← integral_const_mul]
    exact integral_mono hk_int (integrable_const _) fun x ↦ by simpa using (hk_bounds x).2

/-- Weak convergence `F_seq → F` of quasi-infinitely divisible distribution functions with bounded
negative spectral limits `limAtTop (G_neg n)` implies uniform boundedness of
`totalVariationReal (G_seq n)`. -/
theorem isBoundedUnder_totalVariationReal_of_weaklyConvergesBV_of_neg_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq G_pos G_neg : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) := by
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_charFunCdf F).continuousAt (1 / 2) (by norm_num)
  set δ : ℝ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀_pos
  have hne_Icc : ∀ s ∈ Set.Icc (0 : ℝ) δ, charFunCdf F s ≠ 0 := fun s hs h0 ↦ by
    have hd : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt (half_lt_self hδ₀_pos)
    have hlt := hball hd; rw [h0, charFunCdf_zero hF, dist_zero_left, norm_one] at hlt; linarith
  have hunif := (tendstoUniformlyOn_charFunCdf_Icc (fun n ↦ (hQID n).isCdf) hF hw δ).mono
    (Set.Icc_subset_Icc (by linarith : -δ ≤ 0) le_rfl)
  have hchi_lim := tendsto_khinchineFunctional_of_tendstoUniformlyOn hδ
    (fun n ↦ continuous_charFunCdf (F_seq n)) (continuous_charFunCdf F) hne_Icc hunif
  obtain ⟨c, C, hc_pos, hcC, hbounds⟩ := exists_pos_bounds_khinchineSincKernel hδ
  have hk_bdd : Bornology.IsBounded (Set.range (khinchineSincKernel δ)) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨C, fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Metric.mem_closedBall, dist_zero_right,
        Real.norm_of_nonneg (hc_pos.le.trans (hbounds x).1)]; exact (hbounds x).2⟩
  obtain ⟨M_chi, hM_chi⟩ := hchi_lim.isBoundedUnder_le
  obtain ⟨M_neg, hM_neg⟩ := hbdd_neg
  set M₀ : ℝ := max M_neg 0
  refine ⟨(max M_chi 0 + C * M₀) / c + M₀, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_map.mp hM_chi, Filter.eventually_map.mp hM_neg]
    with n hn_chi hn_neg
  have hchi_eq : khinchineFunctional δ (charFunCdf (F_seq n)) =
      stieltjesIntegralReal (G_pos n) (khinchineSincKernel δ) -
        stieltjesIntegralReal (G_neg n) (khinchineSincKernel δ) := by
    rw [khinchineFunctional_charFunCdf_eq_stieltjesIntegral (hQID n) hδ,
      show G_seq n = G_pos n - G_neg n from funext (hdecomp n).eq_sub]
    exact stieltjesIntegralReal_sub_left (hdecomp n).bv_pos (hdecomp n).bv_neg
      (integrable_signedStieltjesMeasure_of_continuous_bounded _
        (continuous_khinchineSincKernel hδ) hk_bdd)
      (integrable_signedStieltjesMeasure_of_continuous_bounded _
        (continuous_khinchineSincKernel hδ) hk_bdd)
  have hpos_ge := (stieltjesIntegralReal_monotone_bounds (hdecomp n).bv_pos
    (hdecomp n).monotone_pos (continuous_khinchineSincKernel hδ) hbounds).1
  have hneg_le := (stieltjesIntegralReal_monotone_bounds (hdecomp n).bv_neg
    (hdecomp n).monotone_neg (continuous_khinchineSincKernel hδ) hbounds).2
  have hn_M₀ : limAtTop (G_neg n) ≤ M₀ := hn_neg.trans (le_max_left _ _)
  have hpos_lim : limAtTop (G_pos n) ≤ (max M_chi 0 + C * M₀) / c := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    linarith [mul_le_mul_of_nonneg_left hn_M₀ (hc_pos.le.trans hcC),
      hn_chi.trans (le_max_left M_chi 0)]
  have htv_le : totalVariationReal (G_seq n) ≤ limAtTop (G_pos n) + limAtTop (G_neg n) := by
    have hsub := show G_seq n = G_pos n - G_neg n from funext (hdecomp n).eq_sub
    have hle := hsub ▸ totalVariationReal_sub_le (hdecomp n).bv_pos.1 (hdecomp n).bv_neg.1
    rwa [totalVariationReal_eq_limAtTop_of_monotone (hdecomp n).bv_pos (hdecomp n).monotone_pos,
      totalVariationReal_eq_limAtTop_of_monotone (hdecomp n).bv_neg (hdecomp n).monotone_neg]
      at hle
  linarith

/-- Sharp upper bound `limsup totalVariationReal (G_seq n) ≤ limAtTop G + 2 * M` from convergence
`limAtTop (G_seq n) → limAtTop G` and `limsup limAtTop (G_neg n) ≤ M`. -/
theorem limsup_totalVariationReal_le_of_tendsto_limAtTop_of_neg_bdd
    {G_seq G_pos G_neg : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {M : ℝ}
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hM : Filter.limsup (fun n ↦ limAtTop (G_neg n)) Filter.atTop ≤ M)
    (hlim : Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) :
    Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop ≤ limAtTop G + 2 * M := by
  have hGn (n : ℕ) : IsRightContBVZeroAtBot (G_seq n) :=
    funext (hdecomp n).eq_sub ▸ (hdecomp n).bv_pos.sub (hdecomp n).bv_neg
  have h0 : Tendsto (fun n ↦ fourierStieltjes (G_seq n) 0) atTop (nhds (limAtTop G : ℂ)) := by
    simpa only [Function.comp_def, fun n ↦ (fourierStieltjes_zero (hGn n)).symm] using
      (Complex.continuous_ofReal.tendsto (limAtTop G)).comp hlim
  obtain ⟨_, B, _, hB_eq, hB_le⟩ := proposition_fourierStieltjes_zero hdecomp hbdd_neg hM h0
  exact hB_eq ▸ hB_le

/-! ### Nonvanishing of ID characteristic functions and monotone spectral approximation -/

private lemma one_sub_re_charFun_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : ℝ) :
    1 - (MeasureTheory.charFun ρ s).re = ∫ x, (1 - Real.cos (s * x)) ∂ρ := by
  have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp (↑s * ↑x * Complex.I)) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun x ↦ by
        simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (s * x)).le)
  have hre : (MeasureTheory.charFun ρ s).re = ∫ x, Real.cos (s * x) ∂ρ := by
    rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re hexp_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.re_eq_complex_re, Complex.exp_re]; simp
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (s * x)) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [hre, integral_sub (integrable_const (1 : ℝ)) hcos_int, integral_const]; simp

private lemma one_sub_norm_sq_charFun_two_mul_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s : ℝ) :
    1 - ‖MeasureTheory.charFun ν (2 * s)‖ ^ 2 ≤ 4 * (1 - ‖MeasureTheory.charFun ν s‖ ^ 2) := by
  let ν_neg : Measure ℝ := ν.map (fun x : ℝ ↦ (-1 : ℝ) * x)
  have : IsProbabilityMeasure ν_neg :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ρ : Measure ℝ := ν ∗ ν_neg
  have hre_sym (u : ℝ) : (MeasureTheory.charFun ρ u).re = ‖MeasureTheory.charFun ν u‖ ^ 2 := by
    rw [MeasureTheory.charFun_conv, MeasureTheory.charFun_map_mul, neg_one_mul,
      MeasureTheory.charFun_neg, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre_sym (2 * s), ← hre_sym s, one_sub_re_charFun_eq, one_sub_re_charFun_eq,
    ← integral_const_mul]
  have hint1 : Integrable (fun x : ℝ ↦ 1 - Real.cos (2 * s * x)) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one (2 * s * x)])]
        linarith [Real.neg_one_le_cos (2 * s * x)])
  have hint2 : Integrable (fun x : ℝ ↦ 4 * (1 - Real.cos (s * x))) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 8
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one (s * x)])]
        linarith [Real.neg_one_le_cos (s * x)])
  exact integral_mono hint1 hint2 fun x ↦ by
    rw [show 2 * s * x = 2 * (s * x) by ring, Real.cos_two_mul]
    nlinarith [sq_nonneg (1 - Real.cos (s * x))]

/-- The characteristic function of every infinitely divisible cumulative distribution function is
everywhere nonvanishing on `ℝ`. -/
theorem IsInfinitelyDivisibleCdf.charFunCdf_ne_zero {F : ℝ → ℝ} (hid : IsInfinitelyDivisibleCdf F)
    (t : ℝ) : charFunCdf F t ≠ 0 := by
  rcases (isInfinitelyDivisibleCdf_def F).mp hid with ⟨hF, hdiv⟩
  intro ht0
  have habs0 : charFunCdf F |t| = 0 := by
    rcases le_or_gt 0 t with ht | ht
    · rwa [abs_of_nonneg ht]
    · rw [abs_of_neg ht, charFunCdf_eq_charFun hF, MeasureTheory.charFun_neg,
        ← charFunCdf_eq_charFun hF, ht0, map_zero]
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ charFunCdf F s = 0}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_eq (continuous_charFunCdf F) continuous_const)
  have hS_ne : S.Nonempty := ⟨|t|, abs_nonneg t, habs0⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦
    one_ne_zero (by have hc0 := ht₀_mem.2; rwa [← h0, charFunCdf_zero hF] at hc0)
  set s : ℝ := t₀ / 2
  have hs_not_mem : s ∉ S := fun hs ↦ not_le_of_gt (half_lt_self ht₀_pos) (csInf_le hS_bdd hs)
  have hs_ne : charFunCdf F s ≠ 0 := fun hs0 ↦ hs_not_mem ⟨by positivity, hs0⟩
  set a : ℝ := ‖charFunCdf F s‖ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have hineq (n : ℕ) : (1 : ℝ) ≤ 4 * (1 - a ^ ((n + 1 : ℕ)⁻¹ : ℝ)) := by
    obtain ⟨F_n, hF_n, hpow_n⟩ := hdiv (n + 1) (Nat.le_add_left 1 n)
    have hstep := one_sub_norm_sq_charFun_two_mul_le (cdfProbabilityMeasure hF_n : Measure ℝ) s
    simp only [← charFunCdf_eq_charFun hF_n] at hstep
    have hpow_norm (u : ℝ) : (‖charFunCdf F_n u‖ ^ 2) ^ (n + 1) = ‖charFunCdf F u‖ ^ 2 := by
      rw [← hpow_n, charFunCdf_convPowCdf hF_n (n + 1) u, norm_pow, pow_right_comm]
    have h2s : ‖charFunCdf F_n (2 * s)‖ ^ 2 = 0 := eq_zero_of_pow_eq_zero <| by
      rw [hpow_norm (2 * s), show 2 * s = t₀ by dsimp [s]; ring, ht₀_mem.2, norm_zero,
        zero_pow two_ne_zero]
    have hs_eq : ‖charFunCdf F_n s‖ ^ 2 = a ^ ((n + 1 : ℕ)⁻¹ : ℝ) := by
      rw [show a = (‖charFunCdf F_n s‖ ^ 2) ^ (n + 1) from (hpow_norm s).symm]
      exact (Real.pow_rpow_inv_natCast (sq_nonneg _) (Nat.succ_ne_zero n)).symm
    rwa [h2s, sub_zero, hs_eq] at hstep
  have hlim_a : Tendsto (fun n : ℕ ↦ a ^ ((n + 1 : ℕ)⁻¹ : ℝ)) atTop (nhds 1) := by
    have heq : (fun n : ℕ ↦ a ^ ((n + 1 : ℕ)⁻¹ : ℝ)) =
        fun n : ℕ ↦ Real.exp (Real.log a * (1 / ((n : ℝ) + 1))) := funext fun n ↦ by
      rw [Real.rpow_def_of_pos ha_pos, Nat.cast_add, Nat.cast_one, one_div]
    rw [heq, ← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp (by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log a))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 4 * (1 - a ^ ((n + 1 : ℕ)⁻¹ : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_a).const_mul 4
  linarith [ge_of_tendsto' hlim_rhs hineq]

private lemma bv_and_stieltjesIntegral_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsRightContBVZeroAtBot (fun x ↦ μ.real (Set.Iic x)) ∧
      Monotone (fun x ↦ μ.real (Set.Iic x)) ∧
      ∀ φ : ℝ → ℂ, stieltjesIntegral (fun x ↦ μ.real (Set.Iic x)) φ = ∫ x, φ x ∂μ := by
  have hmono : Monotone (fun x ↦ μ.real (Set.Iic x)) :=
    fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top μ _)
  have hbv : IsRightContBVZeroAtBot (fun x ↦ μ.real (Set.Iic x)) := by
    by_cases hμ : μ Set.univ = 0
    · exact (funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ] :
        (fun x ↦ μ.real (Set.Iic x)) = 0) ▸ .zero
    · let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
      have : IsProbabilityMeasure ρ :=
        ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
      have hne : (μ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
      have heq : (fun x ↦ μ.real (Set.Iic x)) = fun x ↦ μ.real Set.univ * cdf ρ x :=
        funext fun x ↦ by
          simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← mul_assoc, mul_inv_cancel₀ hne]
      exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real Set.univ)
  let S := hbv.toStieltjesFunction hmono
  have htend : Tendsto S atBot (nhds 0) := by
    rw [IsRightContBVZeroAtBot.coe_toStieltjesFunction]; exact hbv.tendsto_atBot
  have hmeas_eq : S.measure = μ := Measure.ext_of_Iic _ _ fun x ↦ by
    rw [S.measure_Iic htend x, IsRightContBVZeroAtBot.coe_toStieltjesFunction, sub_zero,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ⟨hbv, hmono, fun φ ↦ by
    rw [stieltjesIntegral_eq_integral_of_monotone hbv hmono, hmeas_eq]⟩

private lemma tendsto_mul_cexp_div_sub_one (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (Complex.exp (z / ((n + 1 : ℕ) : ℂ)) - 1))
      atTop (nhds z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  have hmaj : Tendsto (fun n : ℕ ↦ ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖z‖ ^ 2)
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) hmaj
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnorm_le : ‖z / ((n + 1 : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, div_le_one hn_pos]
    exact hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  have hexp_bd := Complex.norm_exp_sub_one_sub_id_le hnorm_le
  have hrew : ((n + 1 : ℕ) : ℂ) * (Complex.exp (z / ((n + 1 : ℕ) : ℂ)) - 1) - z =
      ((n + 1 : ℕ) : ℂ) * (Complex.exp (z / ((n + 1 : ℕ) : ℂ)) - 1 - z / ((n + 1 : ℕ) : ℂ)) := by
    field_simp [hnc_ne]
  rw [Real.norm_of_nonneg (norm_nonneg _), hrew, norm_mul, Complex.norm_natCast]
  calc
    ((n + 1 : ℕ) : ℝ) * ‖Complex.exp (z / ((n + 1 : ℕ) : ℂ)) - 1 - z / ((n + 1 : ℕ) : ℂ)‖
      ≤ ((n + 1 : ℕ) : ℝ) * ‖z / ((n + 1 : ℕ) : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1)) := by
        rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']

/-- Every infinitely divisible distribution function `F` is the weak limit of a sequence of
infinitely divisible distribution functions `P_seq n` admitting monotone spectral functions
`G_seq n` in `IsRightContBVZeroAtBot` at centering scale `τ > 0`. -/
theorem exists_monotone_qid_approx_of_isInfinitelyDivisibleCdf {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hid : IsInfinitelyDivisibleCdf F) :
    ∃ (P_seq : ℕ → ℝ → ℝ) (γ_seq : ℕ → ℝ) (G_seq : ℕ → ℝ → ℝ),
      (∀ n, Monotone (G_seq n)) ∧ (∀ n, HasQIDSpectralPair τ (P_seq n) (γ_seq n) (G_seq n)) ∧
      WeaklyConvergesBV P_seq F := by
  have hF : IsCdf F := ((isInfinitelyDivisibleCdf_def F).mp hid).1
  have hf_ne : ∀ t, charFunCdf F t ≠ 0 := hid.charFunCdf_ne_zero
  let Ψ : ℝ → ℂ := distinguishedLog (charFunCdf F)
  have hΨ_exp : ∀ t, Complex.exp (Ψ t) = charFunCdf F t :=
    exp_distinguishedLog (continuous_charFunCdf F) hf_ne (charFunCdf_zero hF)
  choose F_root hF_root hpow_root using fun n : ℕ ↦
    ((isInfinitelyDivisibleCdf_def F).mp hid).2 (n + 1) (Nat.le_add_left 1 n)
  have hroot_cf (n : ℕ) (t : ℝ) :
      charFunCdf (F_root n) t = Complex.exp (Ψ t / ((n + 1 : ℕ) : ℂ)) := by
    have hFn_ne (s : ℝ) : charFunCdf (F_root n) s ≠ 0 := fun hs0 ↦ hf_ne s <| by
      rw [← hpow_root n, charFunCdf_convPowCdf (hF_root n), hs0, zero_pow (Nat.succ_ne_zero n)]
    let Φ_n : ℝ → ℂ := distinguishedLog (charFunCdf (F_root n))
    have hΦ_cont := continuous_distinguishedLog (continuous_charFunCdf (F_root n)) hFn_ne
      (charFunCdf_zero (hF_root n))
    have hΦ_zero : Φ_n 0 = 0 := distinguishedLog_zero (continuous_charFunCdf (F_root n)) hFn_ne
      (charFunCdf_zero (hF_root n))
    have hΦ_exp : ∀ s, Complex.exp (Φ_n s) = charFunCdf (F_root n) s :=
      exp_distinguishedLog (continuous_charFunCdf (F_root n)) hFn_ne
        (charFunCdf_zero (hF_root n))
    have hmul_eq : (fun s ↦ ((n + 1 : ℕ) : ℂ) * Φ_n s) = Ψ :=
      eq_distinguishedLog_of_continuous_of_exp_eq (continuous_const.mul hΦ_cont)
        (by simp [hΦ_zero]) fun s ↦ by
          rw [Complex.exp_nat_mul, hΦ_exp s, ← charFunCdf_convPowCdf (hF_root n), hpow_root n]
    have hΦ_div : Φ_n t = Ψ t / ((n + 1 : ℕ) : ℂ) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).mpr
        (by simpa [mul_comm] using congr_fun hmul_eq t)
    rw [← hΦ_exp t, hΦ_div]
  let ν (n : ℕ) : Measure ℝ := (cdfProbabilityMeasure (hF_root n) : Measure ℝ)
  let w (n : ℕ) (x : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) * (x ^ 2 / (1 + x ^ 2))
  let μ (n : ℕ) : Measure ℝ := (ν n).withDensity (fun x ↦ ENNReal.ofReal (w n x))
  have hμ_fin (n : ℕ) : IsFiniteMeasure (μ n) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (q := ((n + 1 : ℕ) : ℝ))
      (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))))
      |>.trans_lt ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let G_seq (n : ℕ) (x : ℝ) : ℝ := (μ n).real (Set.Iic x)
  let γ_seq (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ) / τ) * ∫ x, Real.sin (τ * x) ∂(ν n)
  have hG_props (n : ℕ) := @bv_and_stieltjesIntegral_measureReal_Iic (μ n) (hμ_fin n)
  have hexp_seq (n : ℕ) (t : ℝ) : zolotarevExponent τ (γ_seq n) (G_seq n) t =
      ((n + 1 : ℕ) : ℂ) * (charFunCdf (F_root n) t - 1) := by
    let := hμ_fin n; have hw_nn (x : ℝ) : 0 ≤ w n x := by dsimp [w]; positivity
    have hst : stieltjesIntegral (G_seq n) (zolotarevKernel t τ) =
        ∫ x, ((n + 1 : ℕ) : ℂ) * (Complex.exp (↑t * ↑x * Complex.I) - 1 -
          ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) ∂(ν n) := by
      rw [(hG_props n).2.2 (zolotarevKernel t τ),
        integral_withDensity_eq_integral_toReal_smul (by dsimp [w]; fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; funext x; rw [ENNReal.toReal_ofReal (hw_nn x), Complex.real_smul]
      by_cases hx : x = 0
      · subst hx; simp [w]
      · rw [zolotarevKernel_of_ne_zero hx]; dsimp [w]
        have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        have h1x2 : (1 + (x : ℂ) ^ 2) ≠ 0 := by
          exact_mod_cast (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
        push_cast; field_simp [hxc, h1x2]
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) (ν n) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun x ↦ by
          simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le)
    have hint_sin : Integrable (fun x : ℝ ↦ Real.sin (τ * x)) (ν n) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have hint_sub : Integrable (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I) - 1) (ν n) :=
      hint_exp.sub (integrable_const 1)
    have hint_term3 : Integrable (fun x : ℝ ↦
        ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) (ν n) :=
      (Integrable.ofReal hint_sin).const_mul (((t / τ : ℝ) : ℂ) * Complex.I)
    rw [zolotarevExponent_def, hst, integral_const_mul, integral_sub hint_sub hint_term3,
      integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
      Complex.real_smul, Complex.ofReal_one, one_mul,
      show (fun x : ℝ ↦ ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) =
        fun x ↦ (((t / τ : ℝ) : ℂ) * Complex.I) * (Real.sin (τ * x) : ℂ) from
        funext fun _ ↦ by ring,
      integral_const_mul, integral_complex_ofReal, ← charFun_apply_real,
      ← charFunCdf_eq_charFun (hF_root n)]
    dsimp [γ_seq]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    push_cast; field_simp [hτc]; ring
  choose P_seq _ hQID_seq using fun n : ℕ ↦
    exists_isInfinitelyDivisibleCdf_of_monotone_spectral hτ (γ_seq n) (hG_props n).1
      (hG_props n).2.1
  refine ⟨P_seq, γ_seq, G_seq, fun n ↦ (hG_props n).2.1, hQID_seq, ?_⟩
  rw [weaklyConvergesBV_iff_tendsto_probabilityMeasure (fun n ↦ (hQID_seq n).isCdf) hF]
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp only [← charFunCdf_eq_charFun (hQID_seq _).isCdf, ← charFunCdf_eq_charFun hF]
  have hp_cf (n : ℕ) : charFunCdf (P_seq n) t =
      Complex.exp (((n + 1 : ℕ) : ℂ) * (Complex.exp (Ψ t / ((n + 1 : ℕ) : ℂ)) - 1)) := by
    rw [(hQID_seq n).charFunCdf_eq t, hexp_seq n t, hroot_cf n t]
  simp_rw [hp_cf, ← hΨ_exp t]
  exact (Complex.continuous_exp.tendsto (Ψ t)).comp (tendsto_mul_cexp_div_sub_one (Ψ t))

end Papers.arxiv_2204_13667
