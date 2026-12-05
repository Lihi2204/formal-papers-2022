module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, Carlo Cattani,
   "Linear canonical wavelet transform and the associated uncertainty principles",
   arXiv:2202.12244 (v1), https://arxiv.org/abs/2202.12244. Original paper copyright (c) 2022
   Bivek Gupta, Amit K. Verma, Carlo Cattani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2202_12244.Defs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Linear Canonical Wavelet Transform: Basic Properties and Plancherel Theory

Fundamental LCT-domain formula, time-LCT frequency localization and constant-`Q` analysis,
algebraic and dilation/translation symmetries, `L²(ℝ⁺ × ℝ)` inner product relation, and
Plancherel theorem for the 1D linear canonical wavelet transform (LCWT) of Gupta, Verma, and
Cattani (`arXiv:2202.12244v1`).

## Main declarations

* `lcwtLctRhs`, `lct1DLIE_lcwtAtom`, `lcwt_eq_lct_integral`, `memLp_and_lct1DLIE_lcwt_slice`:
  LCT of the chirped daughter wavelet and of the translation slice `(W^M_ψ f)(a, ·)`.
* `signalCenter`, `signalRadius`, `lctDilatedWindow`, `lcwtQFactor`, `lcwtWindowArea`,
  `signalCenter_lcwtAtom`, `signalRadius_lcwtAtom`, `lcwtQFactor_const`, `lcwtWindowArea_const`:
  time-LCT frequency centers, radii, constant `Q`-factor, and window area.
* `lcwt_linear_combination_right`, `lcwt_linear_combination_left`, `dilatedSL2Matrix`,
  `lcwt_dilate_right`, `lcwt_translate_right`: linearity, conjugate-linearity, scaling covariance,
  and chirped translation covariance.
* `memLp_lcwt`, `lcwtLp`, `lcwtCLM`, `inner_lcwtLp_pair`, `inner_lcwtLp_self`, `norm_lcwtLp`,
  `norm_lcwtLp_eq_norm_of_waveletConst_eq`: `L²(ℝ⁺ × ℝ)` inner product relation and Plancherel
  theorem (Theorem 3.2).

## Source correspondence

Corresponds to `3rdWorkBivek.tex` (`arXiv:2202.12244v1`):
* `\label{P3LCTDW}`, `\label{P3WTLCD}`, `\label{P3LCTWT}`: `lct1DLIE_lcwtAtom`,
  `lcwt_eq_lct_integral`, `memLp_and_lct1DLIE_lcwt_slice`.
* Time-LCT frequency analysis and resolution: `signalCenter_lcwtAtom`, `signalRadius_lcwtAtom`,
  `lcwtQFactor_const`, `lcwtWindowArea_const`.
* Algebraic, dilation, and translation identities (Theorem 3.1):
  `lcwt_linear_combination_right`, `lcwt_linear_combination_left`, `lcwt_dilate_right`,
  `lcwt_translate_right`.
* `\label{P3theo2.2}`, `\label{P3IPR}`, `\label{P3IPRWT}`, `\label{P3PlancherelWT}`:
  `inner_lcwtLp_pair`, `inner_lcwtLp_self`, `norm_lcwtLp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2202_12244

open Filter Matrix MeasureTheory SchwartzMap Set
open scoped ComplexConjugate ENNReal InnerProductSpace MatrixGroups NNReal Real Topology

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Private `L²` and `L¹` helpers -/

private lemma integral_mul_star_eq_inner_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ∫ x : α, (f : α → ℂ) x * star ((g : α → ℂ) x) ∂μ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma integrable_norm_sq_lp_aux (f : L2R) :
    Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) volume := by
  have h : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ * ‖(f : ℝ → ℂ) x‖) volume :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp f).norm
  simpa only [sq] using h

private lemma norm_exp_neg_ofReal_mul_I (x : ℝ) :
    ‖Complex.exp (-(((x : ℝ) : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

private lemma coeFn_scaleLIE_aux {b : ℝ} (hb : b ≠ 0) (g : L2R) :
    (scaleLIE b hb g : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (ξ / b) := by
  rw [scaleLIE_eq_dilateLinearIsometryEquiv]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv b⁻¹ (inv_ne_zero hb) g] with ξ hξ
  rw [hξ]; simp only [Module.finrank_self, Nat.cast_one, abs_inv, Complex.real_smul, smul_eq_mul]
  rw [show (1 : ℝ) / 2 = (1 / 2 : ℝ) by norm_num, Real.inv_rpow (abs_nonneg b),
    ← Real.rpow_neg (abs_nonneg b), mul_comm b⁻¹ ξ, ← div_eq_mul_inv]

private lemma sl2_inv_entries (M : SL(2, ℝ)) :
    (M⁻¹ : SL(2, ℝ)) 0 0 = M 1 1 ∧ (M⁻¹ : SL(2, ℝ)) 0 1 = -M 0 1 ∧
      (M⁻¹ : SL(2, ℝ)) 1 1 = M 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

private lemma continuous_lpTranslate_left (b : ℝ) : Continuous (lpTranslate b) := by
  refine Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ ?_⟩
  rw [dist_eq_norm] at hg' ⊢
  have hsub : lpTranslate b g' - lpTranslate b g = lpTranslate b (g' - g) := by
    apply Lp.ext
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_sub (lpTranslate b g') (lpTranslate b g),
      coeFn_lpTranslate b g', coeFn_lpTranslate b g, coeFn_lpTranslate b (g' - g),
      hqmp.ae_eq_comp (Lp.coeFn_sub g' g)] with t h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h5
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply]
  rwa [hsub, norm_lpTranslate]

private lemma coeFn_angularFourierLIE_lpTranslate (b : ℝ) (h : L2R) :
    (angularFourierLIE (lpTranslate b h) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) *
        (angularFourierLIE h : ℝ → ℂ) ξ := by
  have hsch : ∀ φ : 𝓢(ℝ, ℂ),
      (angularFourierLIE (lpTranslate b (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) *
          (angularFourierLIE (φ.toLp 2 volume) : ℝ → ℂ) ξ := by
    intro φ
    let fb : ℝ → ℂ := fun x : ℝ ↦ φ (x - b)
    have hfb_int : Integrable fb volume := φ.integrable.comp_sub_right b
    have hfb_mem : MemLp fb 2 volume :=
      (φ.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume b)
    have htr_eq : lpTranslate b (φ.toLp 2 volume) = hfb_mem.toLp fb := by
      apply Lp.ext
      filter_upwards [coeFn_lpTranslate b (φ.toLp 2 volume),
        (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume),
        hfb_mem.coeFn_toLp] with t h1 h2 h3
      dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3]
    rw [htr_eq, angularFourierLIE_eq_bochnerPlancherelEquiv]
    have hphi_lp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := rfl
    filter_upwards [hfb_int.coeFn_bochnerPlancherelEquiv_toLp hfb_mem,
      φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)] with ξ hξ1 hξ2
    rw [hphi_lp, hξ1, hξ2, bochnerFourier_apply, bochnerFourier_apply, Module.finrank_self,
      Nat.cast_one]
    have hint : ∫ x : ℝ, Complex.exp (-((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • fb x =
        Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) *
          ∫ y : ℝ, Complex.exp (-((⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y := by
      dsimp only [fb]
      rw [← integral_add_right_eq_self (μ := volume)
        (fun x : ℝ ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ (x - b)) b,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [add_sub_cancel_right, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hexp : Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((ξ * (y + b) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (-φ y) * hexp
    rw [Complex.real_smul, Complex.real_smul, hint]; ring
  let modMul : L2R → L2R := fun g ↦
    ((Lp.memLp g).mono (by fun_prop)
      (.of_forall fun _ ↦ by rw [norm_mul, norm_exp_neg_ofReal_mul_I, one_mul])).toLp
      (fun ξ : ℝ ↦ Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) * (g : ℝ → ℂ) ξ)
  have hmod_coe : ∀ g : L2R, (modMul g : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Complex.exp (-(((b * ξ : ℝ) : ℂ) * Complex.I)) * (g : ℝ → ℂ) ξ :=
    fun g ↦ MemLp.coeFn_toLp _
  have hmod_cont : Continuous modMul := by
    refine Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ ?_⟩
    rw [dist_eq_norm] at hg' ⊢
    have hdiff : modMul g' - modMul g = modMul (g' - g) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (modMul g') (modMul g), hmod_coe g', hmod_coe g,
        hmod_coe (g' - g), Lp.coeFn_sub g' g] with ξ h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, mul_sub]
    have heLp : eLpNorm (modMul (g' - g)) 2 volume = eLpNorm (g' - g) 2 volume := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hmod_coe (g' - g)] with ξ hξ
      rw [hξ, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]
    rw [hdiff, Lp.norm_def, heLp, ← Lp.norm_def]; exact hg'
  have heq : angularFourierLIE (lpTranslate b h) = modMul (angularFourierLIE h) := by
    have hcont1 : Continuous (fun g : L2R ↦ angularFourierLIE (lpTranslate b g)) :=
      angularFourierLIE.continuous.comp (continuous_lpTranslate_left b)
    have hcont2 : Continuous (fun g : L2R ↦ modMul (angularFourierLIE g)) :=
      hmod_cont.comp angularFourierLIE.continuous
    refine congr_fun ((SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer
      hcont1 hcont2 (funext fun φ ↦ ?_)) h
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    apply Lp.ext
    filter_upwards [hsch φ, hmod_coe (angularFourierLIE (φ.toLp 2 volume))] with ξ h1 h2
    rw [h1, h2]
  rw [heq]; exact hmod_coe (angularFourierLIE h)

private lemma coeFn_angularFourierLIE_lpUnitaryDilate {a : ℝ} (ha : 0 < a) (h : L2R) :
    (angularFourierLIE (lpUnitaryDilate a ha h) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((Real.sqrt a : ℝ) : ℂ)⁻¹ * (angularFourierLIE h : ℝ → ℂ) (ξ / a) := by
  have hrel :
      angularFourierLIE (lpUnitaryDilate a ha h) = scaleLIE a ha.ne' (angularFourierLIE h) := by
    have hcont1 : Continuous (fun g : L2R ↦ angularFourierLIE (lpUnitaryDilate a ha g)) := by
      rw [show (fun g : L2R ↦ angularFourierLIE (lpUnitaryDilate a ha g)) =
        fun g : L2R ↦ angularFourierLIE (scaleLIE a⁻¹ (inv_ne_zero ha.ne') g) from
        funext fun g ↦ by rw [lpUnitaryDilate_def]]
      exact angularFourierLIE.continuous.comp (scaleLIE a⁻¹ (inv_ne_zero ha.ne')).continuous
    have hcont2 : Continuous (fun g : L2R ↦ scaleLIE a ha.ne' (angularFourierLIE g)) :=
      (scaleLIE a ha.ne').continuous.comp angularFourierLIE.continuous
    refine congr_fun ((SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer
      hcont1 hcont2 (funext fun φ ↦ ?_)) h
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    rw [lpUnitaryDilate_def, scaleLIE_toLp, angularFourierLIE_toLp, angularFourierLIE_toLp,
      scaleLIE_toLp]
    congr 1; ext ξ
    rw [scaleCLE_apply, angularFourierCLE_apply, angularFourierCLE_apply, Module.finrank_self,
      pow_one, abs_of_pos ha, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
    have hconv : (fun x : ℝ ↦ scaleCLE a⁻¹ (inv_ne_zero ha.ne') φ x *
          Complex.exp (-(((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) =
        fun x : ℝ ↦ ((Real.sqrt a : ℝ) : ℂ) *
          (φ (a * x) * Complex.exp (-(((⟪a * x, ξ / a⟫_ℝ : ℝ) : ℂ) * Complex.I))) := by
      funext x
      rw [scaleCLE_apply, abs_inv, abs_of_pos ha, Real.inv_rpow ha.le (-(1 / 2 : ℝ)),
        Real.rpow_neg ha.le, inv_inv, ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm x a]
      simp only [RCLike.inner_apply, conj_trivial]
      have harg : (ξ / a) * (a * x) = ξ * x := by field_simp [ha.ne']
      rw [harg]; ring
    rw [hconv, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦
        φ u * Complex.exp (-(((⟪u, ξ / a⟫_ℝ : ℝ) : ℂ) * Complex.I))) a]
    rw [abs_inv, abs_of_pos ha, Complex.real_smul, Complex.ofReal_inv]
    have hsqrt : ((Real.sqrt a : ℝ) : ℂ) * ((a : ℝ) : ℂ)⁻¹ = ((Real.sqrt a : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
      congr 1; field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']
      rw [Real.sq_sqrt ha.le]
    linear_combination
      (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, φ u * Complex.exp (-(((⟪u, ξ / a⟫_ℝ : ℝ) : ℂ) * Complex.I))) * hsqrt
  rw [hrel]
  filter_upwards [coeFn_scaleLIE_aux ha.ne' (angularFourierLIE h)] with ξ hξ
  rw [hξ, abs_of_pos ha, Real.rpow_neg ha.le, Real.sqrt_eq_rpow, Complex.ofReal_inv]

/-! ### LCT of chirped daughter wavelets and of LCWT slices -/

/-- LCT-domain formula for the chirped daughter wavelet `ψ^M_{a,b}` when `M 0 1 ≠ 0` and `0 < a`. -/
theorem lct1DLIE_lcwtAtom {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (lct1DLIE M (lcwtAtom M ψ a b) : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
      ((Real.sqrt a : ℂ) * lctNormConst (M 0 1))⁻¹ *
        Complex.exp (-(((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
        lctKernel1D M b ξ * (lct1DLIE M ψ : ℝ → ℂ) (ξ / a) := by
  set r : ℝ := M 0 0 / M 0 1
  set B : ℝ := M 0 1
  let g : L2R := chirpMulLIE r ψ
  let c₀ : ℂ := Complex.exp (((r * b ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
  have hcomp_atom : chirpMulLIE r (lcwtAtom M ψ a b) =
      c₀ • lpTranslate b (lpUnitaryDilate a ha g) := by
    rw [lcwtAtom_eq_chirpMulLIE M ψ ha b, map_smul, ← chirpMulLIE_symm,
      LinearIsometryEquiv.apply_symm_apply]
  have h1 := lct1DLIE_eq_comp_of_ne_zero hB (lcwtAtom M ψ a b)
  have h2 := lct1DLIE_eq_comp_of_ne_zero hB ψ
  have hqmp_B : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ / B) volume volume := by
    rw [show (fun ξ : ℝ ↦ ξ / B) = fun ξ : ℝ ↦ B⁻¹ • ξ from
      funext fun ξ ↦ by rw [div_eq_mul_inv, smul_eq_mul, mul_comm]]
    exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hB)
  have hqmp_a : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ / a) volume volume := by
    rw [show (fun ξ : ℝ ↦ ξ / a) = fun ξ : ℝ ↦ a⁻¹ • ξ from
      funext fun ξ ↦ by rw [div_eq_mul_inv, smul_eq_mul, mul_comm]]
    exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha.ne')
  have hfour : (angularFourierLIE (chirpMulLIE r (lcwtAtom M ψ a b)) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ c₀ * Complex.exp (-(((b * u : ℝ) : ℂ) * Complex.I)) *
        ((Real.sqrt a : ℝ) : ℂ)⁻¹ * (angularFourierLIE g : ℝ → ℂ) (u / a) := by
    rw [hcomp_atom, map_smul]
    filter_upwards [Lp.coeFn_smul c₀ (angularFourierLIE (lpTranslate b (lpUnitaryDilate a ha g))),
      coeFn_angularFourierLIE_lpTranslate b (lpUnitaryDilate a ha g),
      coeFn_angularFourierLIE_lpUnitaryDilate ha g] with u hu1 hu2 hu3
    rw [hu1, Pi.smul_apply, smul_eq_mul, hu2, hu3]; ring
  have hscale_atom : (scaleLIE B hB (angularFourierLIE (chirpMulLIE r (lcwtAtom M ψ a b))) :
      ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (c₀ * Complex.exp (-(((b * (ξ / B) : ℝ) : ℂ) * Complex.I)) *
          ((Real.sqrt a : ℝ) : ℂ)⁻¹ * (angularFourierLIE g : ℝ → ℂ) ((ξ / B) / a)) := by
    filter_upwards [coeFn_scaleLIE_aux hB
      (angularFourierLIE (chirpMulLIE r (lcwtAtom M ψ a b))),
      hqmp_B.ae_eq_comp hfour] with ξ hξ1 hξ2
    dsimp only [Function.comp_apply] at hξ2; rw [hξ1, hξ2]
  have hlhs : (lct1DLIE M (lcwtAtom M ψ a b) : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
      lctPhaseFactor B * Complex.exp (((M 1 1 / B * ξ ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (c₀ * Complex.exp (-(((b * (ξ / B) : ℝ) : ℂ) * Complex.I)) *
          ((Real.sqrt a : ℝ) : ℂ)⁻¹ * (angularFourierLIE g : ℝ → ℂ) ((ξ / B) / a)) := by
    rw [h1]
    filter_upwards [Lp.coeFn_smul (lctPhaseFactor B)
      (chirpMulLIE (M 1 1 / B)
        (scaleLIE B hB (angularFourierLIE (chirpMulLIE r (lcwtAtom M ψ a b))))),
      coeFn_chirpMulLIE (M 1 1 / B)
        (scaleLIE B hB (angularFourierLIE (chirpMulLIE r (lcwtAtom M ψ a b)))),
      hscale_atom] with ξ hξ1 hξ2 hξ3
    rw [hξ1, Pi.smul_apply, smul_eq_mul, hξ2, hξ3]; ring
  have hrhs_psi : (fun ξ : ℝ ↦ (lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) =ᵐ[volume] fun ξ : ℝ ↦
      lctPhaseFactor B * Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B) := by
    have hpsi_ae : (lct1DLIE M ψ : ℝ → ℂ) =ᵐ[volume] fun u : ℝ ↦
        lctPhaseFactor B * Complex.exp (((M 1 1 / B * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (angularFourierLIE g : ℝ → ℂ) (u / B) := by
      rw [h2]
      filter_upwards [Lp.coeFn_smul (lctPhaseFactor B)
        (chirpMulLIE (M 1 1 / B) (scaleLIE B hB (angularFourierLIE g))),
        coeFn_chirpMulLIE (M 1 1 / B) (scaleLIE B hB (angularFourierLIE g)),
        coeFn_scaleLIE_aux hB (angularFourierLIE g)] with u hu1 hu2 hu3
      rw [hu1, Pi.smul_apply, smul_eq_mul, hu2, hu3]; ring
    filter_upwards [hqmp_a.ae_eq_comp hpsi_ae] with ξ hξ; exact hξ
  filter_upwards [hlhs, hrhs_psi] with ξ hL hR
  rw [hL, hR, lctKernel1D_apply, show (ξ / B) / a = (ξ / a) / B by ring]
  have hnorm_cancel : (lctNormConst B)⁻¹ * lctNormConst B = 1 :=
    inv_mul_cancel₀ (by
      intro h0
      have := norm_lctNormConst hB
      rw [h0, norm_zero] at this
      exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') this.symm)
  have hexp :
      Complex.exp (((M 1 1 / B * ξ ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * c₀ *
        Complex.exp (-(((b * (ξ / B) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [c₀, r]
    repeat rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hcombine :
      ((Real.sqrt a : ℂ) * lctNormConst B)⁻¹ *
        Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
        (lctNormConst B * Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
        (lctPhaseFactor B *
          Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B)) =
      ((Real.sqrt a : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
          (Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
        (lctPhaseFactor B * ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B)) := by
    rw [_root_.mul_inv_rev]
    calc
      (lctNormConst B)⁻¹ * ((Real.sqrt a : ℂ))⁻¹ *
          Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
          (lctNormConst B * Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
          (lctPhaseFactor B *
            Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B))
        = ((lctNormConst B)⁻¹ * lctNormConst B) *
            (((Real.sqrt a : ℝ) : ℂ)⁻¹ *
              (Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
                (Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
              (lctPhaseFactor B * ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B))) := by ring
      _ = _ := by rw [hnorm_cancel, one_mul]
  change _ = ((Real.sqrt a : ℂ) * lctNormConst B)⁻¹ *
    Complex.exp (-(((M 1 1 / (2 * B) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) *
    (lctNormConst B * Complex.exp (((M 0 0 * b ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((ξ * b / B : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((M 1 1 * ξ ^ 2 / (2 * B) : ℝ) : ℂ) * Complex.I)) *
    (lctPhaseFactor B *
      Complex.exp (((M 1 1 / B * (ξ / a) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      ((|B| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (angularFourierLIE g : ℝ → ℂ) ((ξ / a) / B))
  rw [hcombine, ← hexp]; ring

/-- Inverse-LCT integral representation of `(W^M_ψ f)(a, b)` for `M 0 1 ≠ 0` and `0 < a`. -/
theorem lcwt_eq_lct_integral {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (ψ f : L2R) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    lcwt M ψ f a b = ((Real.sqrt a : ℂ) * lctNormConst (-M 0 1))⁻¹ *
      ∫ ξ : ℝ, Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
        (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) *
        lctKernel1D M⁻¹ ξ b := by
  rw [lcwt_def, ← inner_lct1DLIE M, ← integral_mul_star_eq_inner_aux, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [lct1DLIE_lcwtAtom hB ψ ha b] with ξ hξ
  rw [hξ]
  have hBneg : (-M 0 1) ≠ 0 := neg_ne_zero.mpr hB
  have hnc1 : lctNormConst (M 0 1) ≠ 0 := by
    intro h0; have := norm_lctNormConst hB; rw [h0, norm_zero] at this
    exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') this.symm
  have hnc2 : lctNormConst (-M 0 1) ≠ 0 := by
    intro h0; have := norm_lctNormConst hBneg; rw [h0, norm_zero] at this
    exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') this.symm
  obtain ⟨hM00, hM01, hM11⟩ := sl2_inv_entries M
  have hker : star ((lctNormConst (M 0 1))⁻¹ * lctKernel1D M b ξ) =
      (lctNormConst (-M 0 1))⁻¹ * lctKernel1D M⁻¹ ξ b := by
    rw [lctKernel1D_apply, lctKernel1D_apply, hM00, hM01, hM11]
    have hcancel1 : (lctNormConst (M 0 1))⁻¹ * lctNormConst (M 0 1) = 1 := inv_mul_cancel₀ hnc1
    have hcancel2 : (lctNormConst (-M 0 1))⁻¹ * lctNormConst (-M 0 1) = 1 := inv_mul_cancel₀ hnc2
    calc
      star ((lctNormConst (M 0 1))⁻¹ * (lctNormConst (M 0 1) *
          Complex.exp (((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((ξ * b / M 0 1 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((M 1 1 * ξ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)))
        = star (((lctNormConst (M 0 1))⁻¹ * lctNormConst (M 0 1)) *
            (Complex.exp (((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((ξ * b / M 0 1 : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((M 1 1 * ξ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))) := by
          congr 1; ring
      _ = Complex.exp (-(((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((ξ * b / M 0 1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((M 1 1 * ξ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
          rw [hcancel1, one_mul]
          simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
            Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      _ = ((lctNormConst (-M 0 1))⁻¹ * lctNormConst (-M 0 1)) *
            (Complex.exp (((M 1 1 * ξ ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((b * ξ / -M 0 1 : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((M 0 0 * b ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I)) := by
          rw [hcancel2, one_mul]
          repeat rw [← Complex.exp_add]
          congr 1; push_cast; ring
      _ = (lctNormConst (-M 0 1))⁻¹ * (lctNormConst (-M 0 1) *
            Complex.exp (((M 1 1 * ξ ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((b * ξ / -M 0 1 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((M 0 0 * b ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I)) := by ring
  have hexp_star :
      star (Complex.exp (-(((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) := by
    simp [← Complex.exp_conj, map_ofNat]
  simp only [star_mul', star_inv₀, hexp_star]
  have hker' : (star (lctNormConst (M 0 1)))⁻¹ * star (lctKernel1D M b ξ) =
      (lctNormConst (-M 0 1))⁻¹ * lctKernel1D M⁻¹ ξ b := by
    simpa only [star_mul', star_inv₀] using hker
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
  calc
    (lct1DLIE M f : ℝ → ℂ) ξ *
        (((star (lctNormConst (M 0 1)))⁻¹ * (star ((Real.sqrt a : ℝ) : ℂ))⁻¹) *
          Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
          star (lctKernel1D M b ξ) * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)))
      = ((Real.sqrt a : ℝ) : ℂ)⁻¹ *
          (((star (lctNormConst (M 0 1)))⁻¹ * star (lctKernel1D M b ξ)) *
            Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
            (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a))) := by
        rw [Complex.star_def, Complex.conj_ofReal]; ring
    _ = (lctNormConst (-M 0 1))⁻¹ * ((Real.sqrt a : ℂ))⁻¹ *
          (Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
            (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) *
            lctKernel1D M⁻¹ ξ b) := by
        rw [hker']; ring

/-- LCT-domain expression
`((√a * lctNormConst (-B))⁻¹) * exp(i D/(2B) (ξ/a)²) (L^M f)(ξ) conj((L^M ψ)(ξ/a))`
for the fixed-scale LCWT slice `b ↦ (W^M_ψ f)(a, b)`. -/
def lcwtLctRhs (M : SL(2, ℝ)) (ψ f : L2R) (a ξ : ℝ) : ℂ :=
  ((Real.sqrt a : ℂ) * lctNormConst (-M 0 1))⁻¹ *
    Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
    (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a))

theorem lcwtLctRhs_def (M : SL(2, ℝ)) (ψ f : L2R) (a ξ : ℝ) :
    lcwtLctRhs M ψ f a ξ = ((Real.sqrt a : ℂ) * lctNormConst (-M 0 1))⁻¹ *
      Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
      (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) := by rfl

private lemma star_lctKernel1D_eq_inv {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (b ξ : ℝ) :
    star (lctKernel1D M b ξ) = lctKernel1D M⁻¹ ξ b := by
  have hBneg : (-M 0 1) ≠ 0 := neg_ne_zero.mpr hB
  obtain ⟨hM00, hM01, hM11⟩ := sl2_inv_entries M
  have hnc : star (lctNormConst (M 0 1)) = lctNormConst (-M 0 1) := by
    rw [lctNormConst_eq hB, lctNormConst_eq hBneg, abs_neg, lctPhaseFactor_neg hB]
    have hconj_pf : star (lctPhaseFactor (M 0 1)) = (lctPhaseFactor (M 0 1))⁻¹ := by
      have h1 : star (lctPhaseFactor (M 0 1)) * lctPhaseFactor (M 0 1) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_lctPhaseFactor hB, one_pow, Complex.ofReal_one]
      exact mul_right_cancel₀ (lctPhaseFactor_ne_zero hB) (h1.trans (inv_mul_cancel₀
        (lctPhaseFactor_ne_zero hB)).symm)
    simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, hconj_pf]
  rw [lctKernel1D_apply, lctKernel1D_apply, hM00, hM01, hM11]
  simp only [star_mul', hnc, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  calc
    lctNormConst (-M 0 1) *
        Complex.exp (-(((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((ξ * b / M 0 1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((M 1 1 * ξ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))
      = lctNormConst (-M 0 1) *
          (Complex.exp (-(((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((ξ * b / M 0 1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((M 1 1 * ξ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))) := by ring
    _ = lctNormConst (-M 0 1) *
          (Complex.exp (((M 1 1 * ξ ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((b * ξ / -M 0 1 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((M 0 0 * b ^ 2 / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I)) := by
        congr 1; repeat rw [← Complex.exp_add]
        congr 1; push_cast; ring
    _ = _ := by ring_nf

/-- When `lcwtLctRhs M ψ f a` lies in `L²(ℝ)`, the translation slice `b ↦ (W^M_ψ f)(a, b)` belongs
to `L²(ℝ)` and its LCT equals `lcwtLctRhs M ψ f a` almost everywhere. -/
theorem memLp_and_lct1DLIE_lcwt_slice {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (ψ f : L2R)
    {a : ℝ} (ha : 0 < a) (hG : MemLp (lcwtLctRhs M ψ f a) 2 volume) :
    ∃ F_a : L2R, (F_a : ℝ → ℂ) =ᵐ[volume] (fun b : ℝ ↦ lcwt M ψ f a b) ∧
      (lct1DLIE M F_a : ℝ → ℂ) =ᵐ[volume] lcwtLctRhs M ψ f a := by
  let G_Lp : L2R := hG.toLp (lcwtLctRhs M ψ f a)
  let F_a : L2R := lct1DLIE M⁻¹ G_Lp
  refine ⟨F_a, ?_, ?_⟩
  · have hG_int : Integrable (lcwtLctRhs M ψ f a) volume := by
      have hf2 : MemLp (fun ξ : ℝ ↦ (lct1DLIE M f : ℝ → ℂ) ξ) 2 volume := Lp.memLp _
      have hpsi2 : MemLp (fun ξ : ℝ ↦ star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a))) 2 volume := by
        have hs := (Lp.memLp (scaleLIE a ha.ne' (lct1DLIE M ψ))).ae_eq
          (coeFn_scaleLIE_aux ha.ne' (lct1DLIE M ψ))
        have hc_ne : ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne') _).ne'
        have hmul_c : MemLp (fun ξ : ℝ ↦ (lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) 2 volume := by
          have := hs.const_smul (((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)⁻¹)
          refine this.ae_eq (.of_forall fun ξ ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        exact hmul_c.star
      have hprod := hf2.integrable_mul hpsi2
      refine Integrable.mono' (hprod.norm.const_mul
        ‖((Real.sqrt a : ℂ) * lctNormConst (-M 0 1))⁻¹‖) hG.aestronglyMeasurable
        (.of_forall fun ξ ↦ ?_)
      rw [lcwtLctRhs_def, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Pi.mul_apply, norm_mul]
      ring_nf; exact le_rfl
    have hsch_inner : ∀ φ : 𝓢(ℝ, ℂ),
        ∫ b : ℝ, φ b * star ((F_a : ℝ → ℂ) b) = ∫ b : ℝ, φ b * star (lcwt M ψ f a b) := by
      intro φ
      have h1 : ∫ b : ℝ, φ b * star ((F_a : ℝ → ℂ) b) = ⟪F_a, φ.toLp 2 volume⟫_ℂ := by
        rw [← integral_mul_star_eq_inner_aux]
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume] with b hb; rw [hb]
      have h2 : ⟪F_a, φ.toLp 2 volume⟫_ℂ = ⟪G_Lp, lct1DLIE M (φ.toLp 2 volume)⟫_ℂ := by
        dsimp only [F_a]; rw [← inner_lct1DLIE M, lct1DLIE_apply_inv_of_ne_zero hB]
      have h3 : ⟪G_Lp, lct1DLIE M (φ.toLp 2 volume)⟫_ℂ =
          ∫ ξ : ℝ, (lct1DSchwartz M φ ξ) * star (lcwtLctRhs M ψ f a ξ) := by
        rw [lct1DLIE_toLp, ← integral_mul_star_eq_inner_aux]
        refine integral_congr_ae ?_
        filter_upwards [(lct1DSchwartz M φ).coeFn_toLp 2 volume, hG.coeFn_toLp] with ξ hξ1 hξ2
        rw [hξ1, hξ2]
      have hint_prod : Integrable
          (fun p : ℝ × ℝ ↦ (φ p.2 * lctKernel1D M p.2 p.1) * star (lcwtLctRhs M ψ f a p.1))
          (volume.prod volume) := by
        have hphi_int : Integrable (fun b : ℝ ↦ φ b) volume := φ.integrable
        have hprod2 := hG_int.norm.mul_prod hphi_int.norm
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × ℝ ↦ (φ p.2 * lctKernel1D M p.2 p.1) * star (lcwtLctRhs M ψ f a p.1))
            (volume.prod volume) := by
          have hc1 : Continuous (fun p : ℝ × ℝ ↦ φ p.2 * lctKernel1D M p.2 p.1) := by
            refine (φ.continuous.comp continuous_snd).mul ?_
            simp_rw [lctKernel1D_apply]; fun_prop
          exact hc1.aestronglyMeasurable.mul
            (continuous_star.comp_aestronglyMeasurable
              (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst))
        refine Integrable.mono' (hprod2.const_mul (Real.sqrt (2 * π * |M 0 1|))⁻¹) hmeas
          (.of_forall fun p ↦ ?_)
        rw [norm_mul, norm_mul, lctKernel1D_apply, norm_mul, norm_mul, norm_mul,
          norm_lctNormConst hB, Complex.norm_exp_ofReal_mul_I, norm_exp_neg_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, mul_one, norm_star]
        exact le_of_eq (by ring)
      rw [h1, h2, h3]
      simp_rw [lct1DSchwartz_apply_of_ne_zero hB φ, ← integral_mul_const]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      dsimp only
      rw [lcwt_eq_lct_integral hB ψ f ha b, star_mul', star_inv₀, Complex.star_def, map_mul,
        Complex.conj_ofReal, (integral_conj (μ := volume)).symm, ← integral_const_mul,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [lcwtLctRhs_def]
      simp only [map_mul, ← Complex.star_def]
      rw [← star_lctKernel1D_eq_inv hB b ξ, star_star, star_inv₀, star_mul', Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def, star_star]
      ring
    let χ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one
    have hcont_slice : Continuous (fun b : ℝ ↦ lcwt M ψ f a b) :=
      (continuousOn_lcwt M ψ f).comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨ha, trivial⟩)
    have hH1_mem : MemLp (fun b : ℝ ↦ (F_a : ℝ → ℂ) b * star (χ b)) 2 volume :=
      (Lp.memLp F_a).mono (by fun_prop) (.of_forall fun b ↦ by
        rw [norm_mul, norm_star, SchwartzMap.gaussian_apply, neg_one_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hH2_mem : MemLp (fun b : ℝ ↦ lcwt M ψ f a b * star (χ b)) 2 volume :=
      ((χ.memLp 2 volume).star.const_smul (‖ψ‖ * ‖f‖)).mono (hcont_slice.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable χ.continuous.aestronglyMeasurable))
        (.of_forall fun b ↦ by
          rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (norm_lcwt_le M ψ f ha b) (norm_nonneg _))
    have hL2_eq : hH1_mem.toLp _ = hH2_mem.toLp _ := by
      refine ext_inner_left ℂ fun g ↦ ?_
      have hsch_eq : ∀ φ : 𝓢(ℝ, ℂ),
          ⟪φ.toLp 2 volume, hH1_mem.toLp _⟫_ℂ = ⟪φ.toLp 2 volume, hH2_mem.toLp _⟫_ℂ := by
        intro φ
        let φχ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (χ : ℝ → ℂ) φ
        rw [← integral_mul_star_eq_inner_aux, ← integral_mul_star_eq_inner_aux]
        have hl : ∫ b : ℝ, (hH1_mem.toLp _ : ℝ → ℂ) b * star ((φ.toLp 2 volume : ℝ → ℂ) b) =
            star (∫ b : ℝ, φχ b * star ((F_a : ℝ → ℂ) b)) := by
          conv_rhs => rw [Complex.star_def]
          rw [← integral_conj]
          refine integral_congr_ae ?_
          filter_upwards [hH1_mem.coeFn_toLp, φ.coeFn_toLp 2 volume] with b hb1 hb2
          rw [hb1, hb2]; dsimp only [φχ]
          rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, ← Complex.star_def]
          simp only [star_mul', star_star, smul_eq_mul]
          ring
        have hr : ∫ b : ℝ, (hH2_mem.toLp _ : ℝ → ℂ) b * star ((φ.toLp 2 volume : ℝ → ℂ) b) =
            star (∫ b : ℝ, φχ b * star (lcwt M ψ f a b)) := by
          conv_rhs => rw [Complex.star_def]
          rw [← integral_conj]
          refine integral_congr_ae ?_
          filter_upwards [hH2_mem.coeFn_toLp, φ.coeFn_toLp 2 volume] with b hb1 hb2
          rw [hb1, hb2]; dsimp only [φχ]
          rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, ← Complex.star_def]
          simp only [star_mul', star_star, smul_eq_mul]
          ring
        rw [hl, hr, hsch_inner φχ]
      have hcont1 : Continuous (fun u : L2R ↦ ⟪u, hH1_mem.toLp _⟫_ℂ) :=
        (continuous_id.inner continuous_const)
      have hcont2 : Continuous (fun u : L2R ↦ ⟪u, hH2_mem.toLp _⟫_ℂ) :=
        (continuous_id.inner continuous_const)
      exact congr_fun ((SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer
        hcont1 hcont2 (funext fun φ ↦ by
          simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]; exact hsch_eq φ)) g
    have hae_mul : (fun b : ℝ ↦ (F_a : ℝ → ℂ) b * star (χ b)) =ᵐ[volume]
        (fun b : ℝ ↦ lcwt M ψ f a b * star (χ b)) := by
      filter_upwards [hH1_mem.coeFn_toLp, hH2_mem.coeFn_toLp,
        Lp.ext_iff.mp hL2_eq] with b hb1 hb2 hb3
      rw [← hb1, ← hb2, hb3]
    filter_upwards [hae_mul] with b hb
    have hχ_ne : star (χ b) ≠ 0 := by
      rw [star_ne_zero, SchwartzMap.gaussian_apply]; exact Complex.exp_ne_zero _
    exact mul_right_cancel₀ hχ_ne hb
  · dsimp only [F_a]; rw [lct1DLIE_apply_inv_of_ne_zero hB]; exact hG.coeFn_toLp

/-! ### Time-LCT frequency localization and constant-`Q` resolution -/

/-- Energy center `E_g = ‖g‖⁻² ∫ t ‖g(t)‖² dt` of `g ∈ L²(ℝ)`. -/
def signalCenter (g : L2R) : ℝ :=
  (‖g‖ ^ 2)⁻¹ * ∫ t : ℝ, t * ‖(g : ℝ → ℂ) t‖ ^ 2

theorem signalCenter_def (g : L2R) :
    signalCenter g = (‖g‖ ^ 2)⁻¹ * ∫ t : ℝ, t * ‖(g : ℝ → ℂ) t‖ ^ 2 := by rfl

/-- Energy radius `Δ_g = ‖g‖⁻¹ (∫ (t - E_g)² ‖g(t)‖² dt)^{1/2}` of `g ∈ L²(ℝ)`. -/
def signalRadius (g : L2R) : ℝ :=
  ‖g‖⁻¹ * (∫ t : ℝ, (t - signalCenter g) ^ 2 * ‖(g : ℝ → ℂ) t‖ ^ 2) ^ (1 / 2 : ℝ)

theorem signalRadius_def (g : L2R) :
    signalRadius g =
      ‖g‖⁻¹ * (∫ t : ℝ, (t - signalCenter g) ^ 2 * ‖(g : ℝ → ℂ) t‖ ^ 2) ^ (1 / 2 : ℝ) := by rfl

/-- LCT-domain dilated window `ξ ↦ (L^M ψ)(ξ / a)` as an element of `L²(ℝ)` for `0 < a`. -/
def lctDilatedWindow (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) : L2R :=
  ((Real.sqrt a : ℝ) : ℂ) • scaleLIE a ha.ne' (lct1DLIE M ψ)

theorem coeFn_lctDilatedWindow (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) :
    (lctDilatedWindow M ψ ha : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (lct1DLIE M ψ : ℝ → ℂ) (ξ / a) := by
  rw [lctDilatedWindow]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt a : ℝ) : ℂ) (scaleLIE a ha.ne' (lct1DLIE M ψ)),
    coeFn_scaleLIE_aux ha.ne' (lct1DLIE M ψ)] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, abs_of_pos ha, Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', Complex.ofReal_one, one_mul]

/-- Quality factor `Q = Δ_{L^M ψ} / E_{L^M ψ}` of the LCT-domain window. -/
def lcwtQFactor (M : SL(2, ℝ)) (ψ : L2R) : ℝ :=
  signalRadius (lct1DLIE M ψ) / signalCenter (lct1DLIE M ψ)

/-- Joint time-LCT-frequency window area `(2 a Δ_{L^M ψ}) * (2 Δ_ψ / a)`. -/
def lcwtWindowArea (M : SL(2, ℝ)) (ψ : L2R) (a : ℝ) : ℝ :=
  (2 * (signalRadius (lct1DLIE M ψ) * a)) * (2 * (signalRadius ψ / a))

/-- Energy center of the chirped daughter wavelet `ψ^M_{a,b}`: `E[ψ^M_{a,b}] = (1 / a) E_ψ + b`
for nonzero `ψ`. -/
theorem signalCenter_lcwtAtom (M : SL(2, ℝ)) {ψ : L2R} (hψ : ψ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hint : Integrable (fun t : ℝ ↦ t * ‖(ψ : ℝ → ℂ) t‖ ^ 2) volume) :
    signalCenter (lcwtAtom M ψ a b) = (1 / a) * signalCenter ψ + b := by
  have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [signalCenter_def, signalCenter_def, norm_lcwtAtom M ψ ha b]
  have hae : (fun t : ℝ ↦ t * ‖(lcwtAtom M ψ a b : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ a * (t * ‖(ψ : ℝ → ℂ) (a * (t - b))‖ ^ 2) := by
    filter_upwards [coeFn_lcwtAtom M ψ ha b] with t ht
    rw [ht, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha.le]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    ← integral_add_right_eq_self (μ := volume)
      (fun t : ℝ ↦ t * ‖(ψ : ℝ → ℂ) (a * (t - b))‖ ^ 2) b]
  simp only [add_sub_cancel_right]
  have hsplit : (fun y : ℝ ↦ (y + b) * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2) =
      fun y : ℝ ↦ y * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2 + b * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2 :=
    funext fun y ↦ add_mul y b _
  have hint1 : Integrable (fun y : ℝ ↦ y * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2) volume := by
    have hcomp := (hint.comp_mul_left' ha.ne').const_mul a⁻¹
    refine hcomp.congr (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hint2 : Integrable (fun y : ℝ ↦ b * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2) volume :=
    ((integrable_norm_sq_lp_aux ψ).comp_mul_left' ha.ne').const_mul b
  have hnorm_sq : ∫ u : ℝ, ‖(ψ : ℝ → ℂ) u‖ ^ 2 = ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have h1 : ∫ u : ℝ, ((‖(ψ : ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u : ℝ, (ψ : ℝ → ℂ) u * star ((ψ : ℝ → ℂ) u) := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, integral_mul_star_eq_inner_aux ψ ψ, inner_self_eq_norm_sq_to_K]
    simp
  rw [hsplit, integral_add hint1 hint2, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖(ψ : ℝ → ℂ) u‖ ^ 2) a,
    abs_inv, abs_of_pos ha, smul_eq_mul, hnorm_sq]
  have hsub1 : ∫ y : ℝ, y * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2 =
      a⁻¹ * ∫ y : ℝ, (a * y) * ‖(ψ : ℝ → ℂ) (a * y)‖ ^ 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; field_simp [ha.ne']
  rw [hsub1, Measure.integral_comp_mul_left (fun u : ℝ ↦ u * ‖(ψ : ℝ → ℂ) u‖ ^ 2) a,
    abs_inv, abs_of_pos ha, smul_eq_mul]
  have hnorm_ne : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  field_simp [ha.ne', hnorm_ne]

/-- Energy radius of the chirped daughter wavelet `ψ^M_{a,b}`: `Δ[ψ^M_{a,b}] = (1 / a) Δ_ψ`
for nonzero `ψ`. -/
theorem signalRadius_lcwtAtom (M : SL(2, ℝ)) {ψ : L2R} (hψ : ψ ≠ 0) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hint1 : Integrable (fun t : ℝ ↦ t * ‖(ψ : ℝ → ℂ) t‖ ^ 2) volume) :
    signalRadius (lcwtAtom M ψ a b) = (1 / a) * signalRadius ψ := by
  rw [signalRadius_def, signalRadius_def, norm_lcwtAtom M ψ ha b,
    signalCenter_lcwtAtom M hψ ha b hint1]
  have hae : (fun t : ℝ ↦ (t - ((1 / a) * signalCenter ψ + b)) ^ 2 *
      ‖(lcwtAtom M ψ a b : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ a⁻¹ * ((a * (t - b) - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) (a * (t - b))‖ ^ 2) := by
    filter_upwards [coeFn_lcwtAtom M ψ ha b] with t ht
    rw [ht, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha.le]
    have hlin : t - ((1 / a) * signalCenter ψ + b) = a⁻¹ * (a * (t - b) - signalCenter ψ) := by
      field_simp [ha.ne']; ring
    rw [hlin]; field_simp [ha.ne']
  rw [integral_congr_ae hae, integral_const_mul,
    ← integral_add_right_eq_self (μ := volume)
      (fun t : ℝ ↦ (a * (t - b) - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) (a * (t - b))‖ ^ 2) b]
  simp only [add_sub_cancel_right]
  rw [Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (u - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ^ 2) a, abs_inv, abs_of_pos ha,
    smul_eq_mul]
  have hint_nonneg : 0 ≤ ∫ u : ℝ, (u - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← mul_assoc, Real.mul_rpow (by positivity) hint_nonneg,
    Real.mul_rpow (inv_nonneg.mpr ha.le) (inv_nonneg.mpr ha.le),
    Real.inv_rpow ha.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  have ha_sqrt : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = 1 / a := by
    rw [← mul_inv, Real.mul_self_sqrt ha.le, one_div]
  calc
    ‖ψ‖⁻¹ * ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ *
        (∫ u : ℝ, (u - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ^ 2) ^ (1 / 2 : ℝ))
      = ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) *
          (‖ψ‖⁻¹ * (∫ u : ℝ, (u - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        ring
    _ = (1 / a) *
          (‖ψ‖⁻¹ * (∫ u : ℝ, (u - signalCenter ψ) ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [ha_sqrt]

/-- Energy center of `(L^M ψ)(ξ / a)`: `E[(L^M ψ)(· / a)] = a * E_{L^M ψ}`. -/
theorem signalCenter_lctDilatedWindow (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) :
    signalCenter (lctDilatedWindow M ψ ha) = a * signalCenter (lct1DLIE M ψ) := by
  have hnorm : ‖lctDilatedWindow M ψ ha‖ = Real.sqrt a * ‖lct1DLIE M ψ‖ := by
    rw [lctDilatedWindow, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg a), LinearIsometryEquiv.norm_map]
  rw [signalCenter_def, signalCenter_def, hnorm]
  have hae : (fun ξ : ℝ ↦ ξ * ‖(lctDilatedWindow M ψ ha : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ a * ((ξ * a⁻¹) * ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ * a⁻¹)‖ ^ 2) := by
    filter_upwards [coeFn_lctDilatedWindow M ψ ha] with ξ hξ
    rw [hξ, div_eq_mul_inv]; field_simp [ha.ne']
  rw [integral_congr_ae hae, integral_const_mul]
  have hcomp : ∫ ξ : ℝ, (ξ * a⁻¹) * ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ * a⁻¹)‖ ^ 2 =
      a * ∫ u : ℝ, u * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2 := by
    have h1 := Measure.integral_comp_mul_right
      (fun u : ℝ ↦ u * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) a⁻¹
    simpa [abs_inv, abs_of_pos ha, smul_eq_mul] using h1
  rw [hcomp, mul_pow, Real.sq_sqrt ha.le, _root_.mul_inv_rev]
  calc
    ((‖lct1DLIE M ψ‖ ^ 2)⁻¹ * a⁻¹) * (a * (a * ∫ u : ℝ, u * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2))
      = (a⁻¹ * a) * (a * ((‖lct1DLIE M ψ‖ ^ 2)⁻¹ *
          ∫ u : ℝ, u * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2)) := by ring
    _ = a * ((‖lct1DLIE M ψ‖ ^ 2)⁻¹ * ∫ u : ℝ, u * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) := by
        rw [inv_mul_cancel₀ ha.ne', one_mul]

/-- Energy radius of `(L^M ψ)(ξ / a)`: `Δ[(L^M ψ)(· / a)] = a * Δ_{L^M ψ}`. -/
theorem signalRadius_lctDilatedWindow (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) :
    signalRadius (lctDilatedWindow M ψ ha) = a * signalRadius (lct1DLIE M ψ) := by
  have hnorm : ‖lctDilatedWindow M ψ ha‖ = Real.sqrt a * ‖lct1DLIE M ψ‖ := by
    rw [lctDilatedWindow, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg a), LinearIsometryEquiv.norm_map]
  rw [signalRadius_def, signalRadius_def, hnorm, signalCenter_lctDilatedWindow M ψ ha]
  have hae : (fun ξ : ℝ ↦ (ξ - a * signalCenter (lct1DLIE M ψ)) ^ 2 *
      ‖(lctDilatedWindow M ψ ha : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ a ^ 2 *
        ((ξ * a⁻¹ - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ * a⁻¹)‖ ^ 2) := by
    filter_upwards [coeFn_lctDilatedWindow M ψ ha] with ξ hξ
    rw [hξ, div_eq_mul_inv]; field_simp [ha.ne']
  rw [integral_congr_ae hae, integral_const_mul]
  have hcomp : ∫ ξ : ℝ, (ξ * a⁻¹ - signalCenter (lct1DLIE M ψ)) ^ 2 *
      ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ * a⁻¹)‖ ^ 2 =
      a * ∫ u : ℝ, (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2 := by
    have h1 := Measure.integral_comp_mul_right
      (fun u : ℝ ↦ (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) a⁻¹
    simpa [abs_inv, abs_of_pos ha, smul_eq_mul] using h1
  rw [hcomp]
  have hint_nonneg :
      0 ≤ ∫ u : ℝ, (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha_pow : (a ^ 2 * a : ℝ) ^ (1 / 2 : ℝ) = a * Real.sqrt a := by
    rw [Real.mul_rpow (sq_nonneg a) ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha.le]
  rw [← mul_assoc, Real.mul_rpow (by positivity) hint_nonneg, ha_pow, _root_.mul_inv_rev]
  calc
    (‖lct1DLIE M ψ‖⁻¹ * (Real.sqrt a)⁻¹) * (a * Real.sqrt a *
        (∫ u : ℝ, (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) ^
          (1 / 2 : ℝ))
      = ((Real.sqrt a)⁻¹ * Real.sqrt a) * (a * (‖lct1DLIE M ψ‖⁻¹ *
          (∫ u : ℝ, (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) ^
            (1 / 2 : ℝ))) := by ring
    _ = a * (‖lct1DLIE M ψ‖⁻¹ *
          (∫ u : ℝ, (u - signalCenter (lct1DLIE M ψ)) ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) u‖ ^ 2) ^
            (1 / 2 : ℝ)) := by
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

/-- Constant-`Q` property: `Δ[(L^M ψ)(· / a)] / E[(L^M ψ)(· / a)] = Q` is independent of `a > 0`. -/
theorem lcwtQFactor_const (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) :
    signalRadius (lctDilatedWindow M ψ ha) / signalCenter (lctDilatedWindow M ψ ha) =
      lcwtQFactor M ψ := by
  rw [signalRadius_lctDilatedWindow M ψ ha, signalCenter_lctDilatedWindow M ψ ha,
    mul_div_mul_left _ _ ha.ne', lcwtQFactor]

/-- Constant time-LCT-frequency window area `4 Δ_ψ Δ_{L^M ψ}` independent of `(a, b)`. -/
theorem lcwtWindowArea_const (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : a ≠ 0) :
    lcwtWindowArea M ψ a = 4 * signalRadius ψ * signalRadius (lct1DLIE M ψ) := by
  rw [lcwtWindowArea]; field_simp [ha]; ring

/-! ### Algebraic, dilation, and translation symmetries (Theorem 3.1) -/

/-- Linearity of `lcwt M ψ` on complex linear combinations `α • g + β • h`. -/
theorem lcwt_linear_combination_right (M : SL(2, ℝ)) (ψ g h : L2R) (α β : ℂ) (a b : ℝ) :
    lcwt M ψ (α • g + β • h) a b = α * lcwt M ψ g a b + β * lcwt M ψ h a b := by
  rw [lcwt_add_right, lcwt_smul_right, lcwt_smul_right]

/-- Conjugate-linearity of `lcwt M · g` on complex linear combinations `α • ψ + β • φ`. -/
theorem lcwt_linear_combination_left (M : SL(2, ℝ)) (ψ φ g : L2R) (α β : ℂ) (a b : ℝ) :
    lcwt M (α • ψ + β • φ) g a b = star α * lcwt M ψ g a b + star β * lcwt M φ g a b := by
  rw [lcwt_add_left, lcwt_smul_left, lcwt_smul_left]

/-- Scaled symplectic matrix `M̃ = [[A, λ² B], [C / λ², D]] ∈ SL(2, ℝ)` for `λ ≠ 0`. -/
def dilatedSL2Matrix (M : SL(2, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![M 0 0, lam ^ 2 * M 0 1], ![M 1 0 / lam ^ 2, M 1 1]], by
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.2
      rwa [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    calc M 0 0 * M 1 1 - lam ^ 2 * M 0 1 * (M 1 0 / lam ^ 2)
        = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by field_simp [hlam2]
      _ = 1 := hdet⟩

@[simp] theorem dilatedSL2Matrix_zero_zero (M : SL(2, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    (dilatedSL2Matrix M hlam : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = M 0 0 := by
  dsimp [dilatedSL2Matrix]
@[simp] theorem dilatedSL2Matrix_zero_one (M : SL(2, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    (dilatedSL2Matrix M hlam : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = lam ^ 2 * M 0 1 := by
  dsimp [dilatedSL2Matrix]
@[simp] theorem dilatedSL2Matrix_one_zero (M : SL(2, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    (dilatedSL2Matrix M hlam : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = M 1 0 / lam ^ 2 := by
  dsimp [dilatedSL2Matrix]
@[simp] theorem dilatedSL2Matrix_one_one (M : SL(2, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    (dilatedSL2Matrix M hlam : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = M 1 1 := by
  dsimp [dilatedSL2Matrix]

/-- Dilation covariance (Theorem 3.1(3) corrected for the inner chirp scale factor):
`(W^M_ψ δ_λ g)(a, b) = (W^{M̃}_{ψ̃} g)(a / λ, b * λ)` for `λ > 0`, where
`M̃ = diag(1, λ⁻¹) M diag(1, λ)` and `ψ̃(u) = exp(-i A (1 - λ²) u² / (2 λ² B)) ψ(u)`
(reduces to `ψ̃ = ψ` when `A = 0` or `λ = 1`; see `README.md#formalization-notes`). -/
theorem lcwt_dilate_right (M : SL(2, ℝ)) (ψ g : L2R) {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    lcwt M ψ (lpUnitaryDilate lam hlam g) a b =
      lcwt (dilatedSL2Matrix M hlam.ne')
        (chirpMulLIE (-(M 0 0 * (1 - lam ^ 2) / (lam ^ 2 * M 0 1))) ψ) g (a / lam) (b * lam) := by
  set c_chirp : ℝ := -(M 0 0 * (1 - lam ^ 2) / (lam ^ 2 * M 0 1))
  by_cases ha : 0 < a
  · have hal : 0 < a / lam := div_pos ha hlam
    have hsub : ∫ y : ℝ, (g : ℝ → ℂ) y * star (Complex.exp
          (-(((dilatedSL2Matrix M hlam.ne' 0 0 / (2 * dilatedSL2Matrix M hlam.ne' 0 1) *
            ((y ^ 2 - (b * lam) ^ 2) - (a / lam * (y - b * lam)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
          (Real.sqrt (a / lam) : ℂ) * (chirpMulLIE c_chirp ψ : ℝ → ℂ) (a / lam * (y - b * lam))) =
        lam • ∫ t : ℝ, (g : ℝ → ℂ) (lam * t) * star (Complex.exp
          (-(((dilatedSL2Matrix M hlam.ne' 0 0 / (2 * dilatedSL2Matrix M hlam.ne' 0 1) *
            (((lam * t) ^ 2 - (b * lam) ^ 2) - (a / lam * (lam * t - b * lam)) ^ 2) : ℝ) : ℂ) *
            Complex.I)) *
          (Real.sqrt (a / lam) : ℂ) *
          (chirpMulLIE c_chirp ψ : ℝ → ℂ) (a / lam * (lam * t - b * lam))) := by
      have h0 := Measure.integral_comp_mul_left (fun y : ℝ ↦ (g : ℝ → ℂ) y * star (Complex.exp
        (-(((dilatedSL2Matrix M hlam.ne' 0 0 / (2 * dilatedSL2Matrix M hlam.ne' 0 1) *
          ((y ^ 2 - (b * lam) ^ 2) - (a / lam * (y - b * lam)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
        (Real.sqrt (a / lam) : ℂ) *
        (chirpMulLIE c_chirp ψ : ℝ → ℂ) (a / lam * (y - b * lam)))) lam
      rw [abs_inv, abs_of_pos hlam] at h0
      rw [h0, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    rw [lcwt_eq_integral M ψ (lpUnitaryDilate lam hlam g) ha b,
      lcwt_eq_integral (dilatedSL2Matrix M hlam.ne') (chirpMulLIE c_chirp ψ) g hal (b * lam),
      hsub, Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hqmp_arg : QuasiMeasurePreserving (fun t : ℝ ↦ a * t - a * b) volume volume :=
      (measurePreserving_sub_right volume (a * b)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume ha.ne')
    filter_upwards [coeFn_lpUnitaryDilate hlam g,
      hqmp_arg.ae_eq_comp (coeFn_chirpMulLIE c_chirp ψ)] with t ht1 ht2
    dsimp only [Function.comp_apply] at ht2
    have harg_eq : a / lam * (lam * t - b * lam) = a * t - a * b := by
      field_simp [hlam.ne']
    have harg_eq' : a * (t - b) = a * t - a * b := by ring
    rw [ht1, harg_eq, harg_eq', ht2, dilatedSL2Matrix_zero_zero, dilatedSL2Matrix_zero_one]
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    have hexp_eq :
        Complex.exp (((M 0 0 / (2 * (lam ^ 2 * M 0 1)) *
          (((lam * t) ^ 2 - (b * lam) ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((c_chirp * (a * t - a * b) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((M 0 0 / (2 * M 0 1) *
          ((t ^ 2 - b ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      have hreal : M 0 0 / (2 * (lam ^ 2 * M 0 1)) *
          (((lam * t) ^ 2 - (b * lam) ^ 2) - (a * t - a * b) ^ 2) +
          -(c_chirp * (a * t - a * b) ^ 2 / 2) =
          M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * t - a * b) ^ 2) := by
        dsimp only [c_chirp]
        by_cases hB : M 0 1 = 0 <;> [simp [hB]; (field_simp [hB, hlam.ne']; ring)]
      rw [← neg_mul, ← Complex.ofReal_neg, ← add_mul, ← Complex.ofReal_add, hreal]
    have hsqrt_eq : (lam : ℂ) * ((Real.sqrt (a / lam) : ℝ) : ℂ) =
        ((Real.sqrt lam : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_div ha.le]
      congr 1
      field_simp [(Real.sqrt_pos.mpr hlam).ne']
      exact (Real.sq_sqrt hlam.le).symm
    calc
      ((Real.sqrt lam : ℝ) : ℂ) * (g : ℝ → ℂ) (lam * t) *
        (Complex.exp (((M 0 0 / (2 * M 0 1) *
          ((t ^ 2 - b ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt a : ℝ) : ℂ) * (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * t - a * b)))
        = (((Real.sqrt lam : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ)) * (g : ℝ → ℂ) (lam * t) *
            Complex.exp (((M 0 0 / (2 * M 0 1) *
              ((t ^ 2 - b ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * t - a * b)) := by ring
      _ = ((lam : ℂ) * ((Real.sqrt (a / lam) : ℝ) : ℂ)) * (g : ℝ → ℂ) (lam * t) *
            (Complex.exp (((M 0 0 / (2 * (lam ^ 2 * M 0 1)) *
              (((lam * t) ^ 2 - (b * lam) ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((c_chirp * (a * t - a * b) ^ 2 / 2 : ℝ) : ℂ) * Complex.I))) *
            (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * t - a * b)) := by rw [hsqrt_eq, hexp_eq]
      _ = (lam : ℂ) * ((g : ℝ → ℂ) (lam * t) *
            (Complex.exp (((M 0 0 / (2 * (lam ^ 2 * M 0 1)) *
              (((lam * t) ^ 2 - (b * lam) ^ 2) - (a * t - a * b) ^ 2) : ℝ) : ℂ) * Complex.I) *
            ((Real.sqrt (a / lam) : ℝ) : ℂ) *
            (Complex.exp (-(((c_chirp * (a * t - a * b) ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * t - a * b))))) := by ring
  · have hna : ¬ 0 < a / lam := fun h ↦ ha ((div_pos_iff_of_pos_right hlam).mp h)
    simp [lcwtAtom_def, ha, hna]

/-- Translation covariance
`(W^M_ψ τ_y g)(a, b) = exp(i (A / B) y (y - b)) (W^M_ψ (exp(i (A / B) y ·) g))(a, b - y)`. -/
theorem lcwt_translate_right (M : SL(2, ℝ)) (ψ g : L2R) (y a b : ℝ) :
    lcwt M ψ (lpTranslate y g) a b =
      Complex.exp (((M 0 0 / M 0 1 * y * (y - b) : ℝ) : ℂ) * Complex.I) *
        lcwt M ψ (lpLinearModulate (M 0 0 / M 0 1 * y) g) a (b - y) := by
  by_cases ha : 0 < a
  · rw [lcwt_eq_integral M ψ (lpTranslate y g) ha b,
      lcwt_eq_integral M ψ (lpLinearModulate (M 0 0 / M 0 1 * y) g) ha (b - y),
      ← integral_const_mul,
      ← integral_add_right_eq_self (μ := volume)
        (fun t : ℝ ↦ (lpTranslate y g : ℝ → ℂ) t * star (Complex.exp
          (-(((M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
          (Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b)))) y]
    refine integral_congr_ae ?_
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ u + y) volume volume :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp (coeFn_lpTranslate y g),
      coeFn_lpLinearModulate (M 0 0 / M 0 1 * y) g] with u hu1 hu2
    dsimp only [Function.comp_apply] at hu1 ⊢
    rw [add_sub_cancel_right] at hu1
    rw [hu1, hu2, show u + y - b = u - (b - y) by ring]
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    have hexp :
        Complex.exp (((M 0 0 / (2 * M 0 1) *
          (((u + y) ^ 2 - b ^ 2) - (a * (u - (b - y))) ^ 2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((M 0 0 / M 0 1 * y * (y - b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((M 0 0 / M 0 1 * y * u : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((M 0 0 / (2 * M 0 1) *
            ((u ^ 2 - (b - y) ^ 2) - (a * (u - (b - y))) ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hreal : M 0 0 / (2 * M 0 1) *
          (((u + y) ^ 2 - b ^ 2) - (a * (u - (b - y))) ^ 2) =
          M 0 0 / M 0 1 * y * (y - b) + M 0 0 / M 0 1 * y * u +
            M 0 0 / (2 * M 0 1) * ((u ^ 2 - (b - y) ^ 2) - (a * (u - (b - y))) ^ 2) := by
        by_cases hB : M 0 1 = 0 <;> [simp [hB]; (field_simp [hB]; ring)]
      rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, hreal]
    linear_combination
      ((g : ℝ → ℂ) u * (Real.sqrt a : ℂ) * (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * (u - (b - y))))) *
        hexp
  · simp [lcwtAtom_def, ha]

/-! ### `L²(ℝ⁺ × ℝ)` inner product relation and Plancherel theorem (Theorem 3.2) -/

section Plancherel

open MeasureTheory

private lemma quasiMeasurePreserving_snd_div_fst :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 / p.1) lcwtMeasure volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.2 / p.1) := by fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [lcwtMeasure_def, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have h0 : ∀ a ∈ Set.Ioi (0 : ℝ),
      volume (Prod.mk a ⁻¹' ((fun p : ℝ × ℝ ↦ p.2 / p.1) ⁻¹' s)) = 0 := by
    intro a ha
    have hsmul :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (mem_Ioi.mp ha).ne')).2
        (s := s) hvol
    rw [Measure.map_apply (by fun_prop) hs] at hsmul
    convert hsmul using 2
    ext y; simp [div_eq_inv_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]

private lemma integral_lcwtLctRhs_pair {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ φ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (hφ : IsAdmissibleLCWavelet M φ)
    (hpair : IsAdmissibleLCWaveletPair M ψ φ) (f g : L2R) :
    ∫ a in Set.Ioi (0 : ℝ), ∫ ξ : ℝ, lcwtLctRhs M φ g a ξ * star (lcwtLctRhs M ψ f a ξ) =
      ((2 * π * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ) * ⟪f, g⟫_ℂ := by
  have hBneg : (-M 0 1) ≠ 0 := neg_ne_zero.mpr hB
  have hnc_sq : (lctNormConst (-M 0 1))⁻¹ * star (lctNormConst (-M 0 1))⁻¹ =
      ((2 * π * |M 0 1| : ℝ) : ℂ) := by
    have h1 : lctNormConst (-M 0 1) * star (lctNormConst (-M 0 1)) =
        (((2 * π * |M 0 1| : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_lctNormConst hBneg,
        abs_neg, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]
    have h2 : (lctNormConst (-M 0 1))⁻¹ * star (lctNormConst (-M 0 1))⁻¹ =
        (lctNormConst (-M 0 1) * star (lctNormConst (-M 0 1)))⁻¹ := by
      rw [star_inv₀, ← mul_inv]
    rw [h2, h1, Complex.ofReal_inv, inv_inv]
  have hrow : ∀ a : ℝ, 0 < a →
      ∫ ξ : ℝ, lcwtLctRhs M φ g a ξ * star (lcwtLctRhs M ψ f a ξ) =
        ((2 * π * |M 0 1| : ℝ) : ℂ) *
          ∫ ξ : ℝ, (star ((lct1DLIE M f : ℝ → ℂ) ξ) * (lct1DLIE M g : ℝ → ℂ) ξ) *
            lcwtAdmissibilityIntegrand M φ ψ ξ a := by
    intro a ha
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [lcwtLctRhs_def, lcwtLctRhs_def, lcwtAdmissibilityIntegrand_apply]
    have hexp_cancel :
        Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have ha_cancel : ((Real.sqrt a : ℝ) : ℂ)⁻¹ * ((Real.sqrt a : ℝ) : ℂ)⁻¹ = (a : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
    have hprod : (((Real.sqrt a : ℝ) : ℂ) * lctNormConst (-M 0 1))⁻¹ *
          Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
          (lct1DLIE M g : ℝ → ℂ) ξ * star ((lct1DLIE M φ : ℝ → ℂ) (ξ / a)) *
          star ((((Real.sqrt a : ℝ) : ℂ) * lctNormConst (-M 0 1))⁻¹ *
            Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
            (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a))) =
        ((lctNormConst (-M 0 1))⁻¹ * star (lctNormConst (-M 0 1))⁻¹) *
          (((Real.sqrt a : ℝ) : ℂ)⁻¹ * ((Real.sqrt a : ℝ) : ℂ)⁻¹) *
          (Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I))) *
          ((star ((lct1DLIE M f : ℝ → ℂ) ξ) * (lct1DLIE M g : ℝ → ℂ) ξ) *
            (star ((lct1DLIE M φ : ℝ → ℂ) (ξ / a)) * (lct1DLIE M ψ : ℝ → ℂ) (ξ / a))) := by
      simp only [star_mul', star_inv₀, mul_inv, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, starRingEnd_self_apply]
      ring
    rw [hprod, hnc_sq, ha_cancel, hexp_cancel, mul_one, div_eq_mul_inv]
    ring
  have hqmp_div : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 / p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) volume := by
    have h := quasiMeasurePreserving_snd_div_fst
    rwa [lcwtMeasure_def] at h
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ (star ((lct1DLIE M f : ℝ → ℂ) p.2) * (lct1DLIE M g : ℝ → ℂ) p.2) *
        lcwtAdmissibilityIntegrand M φ ψ p.2 p.1) lcwtMeasure := by
    have hbound : ∀ p : ℝ × ℝ, 0 < p.1 →
        ‖(star ((lct1DLIE M f : ℝ → ℂ) p.2) * (lct1DLIE M g : ℝ → ℂ) p.2) *
          lcwtAdmissibilityIntegrand M φ ψ p.2 p.1‖ ≤
        (1 / 2 : ℝ) * (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ ^ 2 *
          (‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1) +
          ‖(lct1DLIE M g : ℝ → ℂ) p.2‖ ^ 2 *
            (‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)) := by
      intro p hp
      rw [norm_mul, norm_mul, norm_star, lcwtAdmissibilityIntegrand_apply, norm_div, norm_mul,
        norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      have hsq : 0 ≤ (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖ -
          ‖(lct1DLIE M g : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖) ^ 2 := sq_nonneg _
      have hdiv : ‖(lct1DLIE M f : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M g : ℝ → ℂ) p.2‖ *
          (‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖ * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ / p.1) =
          (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖) *
            (‖(lct1DLIE M g : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖) / p.1 := by ring
      rw [hdiv]
      have hnum : (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖) *
          (‖(lct1DLIE M g : ℝ → ℂ) p.2‖ * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖) ≤
          (1 / 2 : ℝ) * (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ ^ 2 *
            ‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 +
            ‖(lct1DLIE M g : ℝ → ℂ) p.2‖ ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2) := by
        nlinarith
      calc
        _ ≤ ((1 / 2 : ℝ) * (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ ^ 2 *
              ‖(lct1DLIE M φ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 +
              ‖(lct1DLIE M g : ℝ → ℂ) p.2‖ ^ 2 * ‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2)) /
            p.1 := div_le_div_of_nonneg_right hnum hp.le
        _ = _ := by ring
    have hasm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (star ((lct1DLIE M f : ℝ → ℂ) p.2) * (lct1DLIE M g : ℝ → ℂ) p.2) *
          lcwtAdmissibilityIntegrand M φ ψ p.2 p.1) lcwtMeasure := by
      have hf2 := ((Lp.aestronglyMeasurable (lct1DLIE M f)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd
          (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))).star
      have hg2 := (Lp.aestronglyMeasurable (lct1DLIE M g)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))
      have hφ2 := ((Lp.aestronglyMeasurable (lct1DLIE M φ)).comp_quasiMeasurePreserving
        hqmp_div).star
      have hψ2 := (Lp.aestronglyMeasurable (lct1DLIE M ψ)).comp_quasiMeasurePreserving
        hqmp_div
      rw [lcwtMeasure_def]
      simp_rw [lcwtAdmissibilityIntegrand_apply]
      exact (hf2.mul hg2).mul (((hφ2.mul hψ2).aemeasurable.div
        (Complex.continuous_ofReal.measurable.comp
          measurable_fst).aemeasurable).aestronglyMeasurable)
    have hint_self : ∀ (w u : L2R), IsAdmissibleLCWavelet M w →
        Integrable (fun p : ℝ × ℝ ↦ ‖(lct1DLIE M u : ℝ → ℂ) p.2‖ ^ 2 *
          (‖(lct1DLIE M w : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)) lcwtMeasure := by
      intro w u hw
      have hmeas_u : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ‖(lct1DLIE M u : ℝ → ℂ) p.2‖ ^ 2 *
            (‖(lct1DLIE M w : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)) lcwtMeasure := by
        rw [lcwtMeasure_def]
        exact (((Lp.aestronglyMeasurable (lct1DLIE M u)).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd
            (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))).norm.pow 2).mul
          (((((Lp.aestronglyMeasurable (lct1DLIE M w)).comp_quasiMeasurePreserving
            hqmp_div).norm.pow 2).aemeasurable.div
            measurable_fst.aemeasurable).aestronglyMeasurable)
      rw [Integrable, and_iff_right hmeas_u, hasFiniteIntegral_def]
      have hswap : ∫⁻ p : ℝ × ℝ, ‖‖(lct1DLIE M u : ℝ → ℂ) p.2‖ ^ 2 *
            (‖(lct1DLIE M w : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)‖ₑ ∂lcwtMeasure =
          ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(lct1DLIE M u : ℝ → ℂ) ξ‖ ^ 2) *
            ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖(lct1DLIE M w : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) := by
        have hmeas_prod : AEMeasurable
            (fun p : ℝ × ℝ ↦ ‖‖(lct1DLIE M u : ℝ → ℂ) p.2‖ ^ 2 *
              (‖(lct1DLIE M w : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)‖ₑ)
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
          rw [← lcwtMeasure_def]; exact hmeas_u.eNorm
        rw [lcwtMeasure_def, lintegral_prod_symm _ hmeas_prod]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
        have ha0 : 0 ≤ a := (mem_Ioi.mp ha).le
        rw [Real.eNorm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) ha0)),
          ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hswap]
      have hae_ξ : (fun ξ : ℝ ↦ ENNReal.ofReal (‖(lct1DLIE M u : ℝ → ℂ) ξ‖ ^ 2) *
            ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖(lct1DLIE M w : ℝ → ℂ) (ξ / a)‖ ^ 2 / a)) =ᵐ[
            volume]
          fun ξ : ℝ ↦ ENNReal.ofReal (lcwtWaveletConst M w * ‖(lct1DLIE M u : ℝ → ℂ) ξ‖ ^ 2) := by
        have hne0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with ξ hξ0
        have hpos_ae : ∀ᵐ a : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
            0 ≤ ‖(lct1DLIE M w : ℝ → ℂ) (ξ / a)‖ ^ 2 / a := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
          exact div_nonneg (sq_nonneg _) (mem_Ioi.mp ha).le
        rw [← ofReal_integral_eq_lintegral_ofReal (hw.integrableOn_of_ne_zero hξ0) hpos_ae,
          hw.integral_eq_of_ne_zero hξ0, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rw [lintegral_congr_ae hae_ξ]
      have hint_u : Integrable (fun ξ : ℝ ↦ lcwtWaveletConst M w * ‖(lct1DLIE M u : ℝ → ℂ) ξ‖ ^ 2)
          volume := (integrable_norm_sq_lp_aux (lct1DLIE M u)).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (.of_forall fun _ ↦ mul_nonneg (lcwtWaveletConst_nonneg M w) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂lcwtMeasure, 0 < p.1 := by
      rw [lcwtMeasure_eq_restrict_volume]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod .univ)] with p hp
      exact hp.1
    refine ((hint_self φ f hφ).add (hint_self ψ g hψ)).const_mul (1 / 2 : ℝ) |>.mono' hasm ?_
    filter_upwards [hae_pos] with p hp
    exact hbound p hp
  have hcongr_a :
      ∫ a in Set.Ioi (0 : ℝ), ∫ ξ : ℝ, lcwtLctRhs M φ g a ξ * star (lcwtLctRhs M ψ f a ξ) =
      ∫ a in Set.Ioi (0 : ℝ), ((2 * π * |M 0 1| : ℝ) : ℂ) *
        ∫ ξ : ℝ, (star ((lct1DLIE M f : ℝ → ℂ) ξ) * (lct1DLIE M g : ℝ → ℂ) ξ) *
          lcwtAdmissibilityIntegrand M φ ψ ξ a :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ hrow a (mem_Ioi.mp ha)
  rw [hcongr_a, integral_const_mul, mul_assoc ((2 * π * |M 0 1| : ℝ) : ℂ)]
  congr 1
  have hprod_int' : Integrable
      (fun p : ℝ × ℝ ↦ (star ((lct1DLIE M f : ℝ → ℂ) p.2) * (lct1DLIE M g : ℝ → ℂ) p.2) *
        lcwtAdmissibilityIntegrand M φ ψ p.2 p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    rwa [← lcwtMeasure_def]
  rw [← integral_lcwtMeasure hprod_int, lcwtMeasure_def,
    integral_prod_symm
      (fun p : ℝ × ℝ ↦ (star ((lct1DLIE M f : ℝ → ℂ) p.2) * (lct1DLIE M g : ℝ → ℂ) p.2) *
        lcwtAdmissibilityIntegrand M φ ψ p.2 p.1) hprod_int']
  have hinner_ξ : (fun ξ : ℝ ↦ ∫ a in Set.Ioi (0 : ℝ),
        (star ((lct1DLIE M f : ℝ → ℂ) ξ) * (lct1DLIE M g : ℝ → ℂ) ξ) *
          lcwtAdmissibilityIntegrand M φ ψ ξ a) =ᵐ[volume]
      fun ξ : ℝ ↦ star (lcwtAdmissibilityConst M ψ φ) *
        (star ((lct1DLIE M f : ℝ → ℂ) ξ) * (lct1DLIE M g : ℝ → ℂ) ξ) := by
    have hne0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with ξ hξ0
    rw [integral_const_mul, hpair.symm.integral_eq_of_ne_zero hξ0, lcwtAdmissibilityConst_swap,
      mul_comm]
  rw [integral_congr_ae hinner_ξ, integral_const_mul, ← inner_lct1DLIE M f g, L2.inner_def]
  congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma lintegral_enorm_sq_lcwtLctRhs_lt_top {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ, ‖lcwtLctRhs M ψ f a ξ‖ₑ ^ 2 < ⊤ := by
  have hBneg : (-M 0 1) ≠ 0 := neg_ne_zero.mpr hB
  have hnc_norm : ‖(lctNormConst (-M 0 1))⁻¹‖ ^ 2 = 2 * π * |M 0 1| := by
    rw [norm_inv, norm_lctNormConst hBneg, abs_neg, inv_inv, Real.sq_sqrt (by positivity)]
  have hqmp_div : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 / p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) volume := by
    have h := quasiMeasurePreserving_snd_div_fst; rwa [lcwtMeasure_def] at h
  let R : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (2 * π * |M 0 1|) *
    (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ₑ ^ 2 *
      (‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ₑ ^ 2 / ENNReal.ofReal p.1))
  have hR_meas : AEMeasurable R ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hf2 := (Lp.aestronglyMeasurable (lct1DLIE M f)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))
    have hψ2 := (Lp.aestronglyMeasurable (lct1DLIE M ψ)).comp_quasiMeasurePreserving hqmp_div
    exact ((hf2.eNorm.pow_const 2).mul ((hψ2.eNorm.pow_const 2).div
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable)).const_mul _
  have hG_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ‖lcwtLctRhs M ψ f p.1 p.2‖ₑ ^ 2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hf2 := (Lp.aestronglyMeasurable (lct1DLIE M f)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))
    have hψ2 := (Lp.aestronglyMeasurable (lct1DLIE M ψ)).comp_quasiMeasurePreserving hqmp_div
    have hc : Measurable (fun p : ℝ × ℝ ↦ ((Real.sqrt p.1 : ℂ) * lctNormConst (-M 0 1))⁻¹ *
        Complex.exp (((M 1 1 / (2 * M 0 1) * (p.2 / p.1) ^ 2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact ((hc.aestronglyMeasurable.mul hf2).mul hψ2.star).eNorm.pow_const 2
  have hae_eq : (fun p : ℝ × ℝ ↦ ‖lcwtLctRhs M ψ f p.1 p.2‖ₑ ^ 2) =ᵐ[
      (volume.restrict (Set.Ioi (0 : ℝ))).prod volume] R := by
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod .univ)] with p hp
    have hnorm : ‖lcwtLctRhs M ψ f p.1 p.2‖ ^ 2 = (2 * π * |M 0 1|) *
        (‖(lct1DLIE M f : ℝ → ℂ) p.2‖ ^ 2 *
          (‖(lct1DLIE M ψ : ℝ → ℂ) (p.2 / p.1)‖ ^ 2 / p.1)) := by
      rw [lcwtLctRhs_def, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_star, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg p.1), mul_inv]
      simp only [mul_pow, inv_pow, Real.sq_sqrt hp.1.le]
      rw [← inv_pow, ← norm_inv, hnc_norm]; ring
    dsimp only [R]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_div_of_pos hp.1, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [← lintegral_prod _ hG_meas, lintegral_congr_ae hae_eq, lintegral_prod_symm R hR_meas]
  have hmul_out : ∫⁻ ξ : ℝ, ∫⁻ a in Set.Ioi (0 : ℝ), R (a, ξ) =
      ENNReal.ofReal (2 * π * |M 0 1|) * ∫⁻ ξ : ℝ, ∫⁻ a in Set.Ioi (0 : ℝ),
        ‖(lct1DLIE M f : ℝ → ℂ) ξ‖ₑ ^ 2 *
          (‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ₑ ^ 2 / ENNReal.ofReal a) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hmul_out]
  have hae_ξ : (fun ξ : ℝ ↦ ∫⁻ a in Set.Ioi (0 : ℝ),
        ‖(lct1DLIE M f : ℝ → ℂ) ξ‖ₑ ^ 2 *
          (‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ₑ ^ 2 / ENNReal.ofReal a)) =ᵐ[volume]
      fun ξ : ℝ ↦ ENNReal.ofReal (lcwtWaveletConst M ψ * ‖(lct1DLIE M f : ℝ → ℂ) ξ‖ ^ 2) := by
    have hne0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with ξ hξ0
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    have hpos_ae : ∀ᵐ a : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        0 ≤ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact div_nonneg (sq_nonneg _) (mem_Ioi.mp ha).le
    have hcongr_a : ∫⁻ a in Set.Ioi (0 : ℝ),
          ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ₑ ^ 2 / ENNReal.ofReal a =
        ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (mem_Ioi.mp ha), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    rw [hcongr_a, ← ofReal_integral_eq_lintegral_ofReal (hψ.integrableOn_of_ne_zero hξ0) hpos_ae,
      hψ.integral_eq_of_ne_zero hξ0, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [lintegral_congr_ae hae_ξ]
  have hint_f : Integrable (fun ξ : ℝ ↦ lcwtWaveletConst M ψ * ‖(lct1DLIE M f : ℝ → ℂ) ξ‖ ^ 2)
      volume := (integrable_norm_sq_lp_aux (lct1DLIE M f)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f
    (.of_forall fun _ ↦ mul_nonneg (lcwtWaveletConst_nonneg M ψ) (sq_nonneg _))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma ae_memLp_lcwtLctRhs {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    ∀ᵐ a : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), MemLp (lcwtLctRhs M ψ f a) 2 volume := by
  have hG_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ‖lcwtLctRhs M ψ f p.1 p.2‖ₑ ^ 2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hqmp_div : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 / p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) volume := by
      have h := quasiMeasurePreserving_snd_div_fst; rwa [lcwtMeasure_def] at h
    have hf2 := (Lp.aestronglyMeasurable (lct1DLIE M f)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume))
    have hψ2 := (Lp.aestronglyMeasurable (lct1DLIE M ψ)).comp_quasiMeasurePreserving hqmp_div
    have hc : Measurable (fun p : ℝ × ℝ ↦ ((Real.sqrt p.1 : ℂ) * lctNormConst (-M 0 1))⁻¹ *
        Complex.exp (((M 1 1 / (2 * M 0 1) * (p.2 / p.1) ^ 2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact ((hc.aestronglyMeasurable.mul hf2).mul hψ2.star).eNorm.pow_const 2
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_lt_top' hG_meas.lintegral_prod_right'
      (lintegral_enorm_sq_lcwtLctRhs_lt_top hB hψ f).ne] with a ha hfin
  have ha_pos : 0 < a := mem_Ioi.mp ha
  have hG_asm : AEStronglyMeasurable (lcwtLctRhs M ψ f a) volume := by
    have hc : Continuous (fun ξ : ℝ ↦ ((Real.sqrt a : ℂ) * lctNormConst (-M 0 1))⁻¹ *
        Complex.exp (((M 1 1 / (2 * M 0 1) * (ξ / a) ^ 2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have hψa : AEStronglyMeasurable (fun ξ : ℝ ↦ (lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) volume := by
      have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ a⁻¹ * ξ) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha_pos.ne')
      exact ((Lp.aestronglyMeasurable (lct1DLIE M ψ)).comp_quasiMeasurePreserving hqmp).congr
        (.of_forall fun ξ ↦ by simp [div_eq_inv_mul])
    exact (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (lct1DLIE M f))).mul hψa.star
  unfold MemLp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG_asm]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Square-integrability of `(a, b) ↦ (W^M_ψ f)(a, b)` on `ℝ⁺ × ℝ` for an admissible wavelet `ψ`. -/
theorem memLp_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R} (hψ : IsAdmissibleLCWavelet M ψ)
    (f : L2R) : MemLp (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) 2 lcwtMeasure := by
  have ha_slice : ∀ᵐ a : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∫⁻ b : ℝ, ‖lcwt M ψ f a b‖ₑ ^ 2 = ∫⁻ ξ : ℝ, ‖lcwtLctRhs M ψ f a ξ‖ₑ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_memLp_lcwtLctRhs hB hψ f] with a ha hmem_G
    obtain ⟨F_a, hF1, hF2⟩ := memLp_and_lct1DLIE_lcwt_slice hB ψ f (mem_Ioi.mp ha) hmem_G
    have heLp : eLpNorm (lct1DLIE M F_a : ℝ → ℂ) 2 volume = eLpNorm (F_a : ℝ → ℂ) 2 volume := by
      have hn : ‖lct1DLIE M F_a‖ = ‖F_a‖ := norm_lct1DLIE M F_a
      rw [Lp.norm_def, Lp.norm_def] at hn
      exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
    have hnorm_eq : ∫⁻ b : ℝ, ‖(F_a : ℝ → ℂ) b‖ₑ ^ 2 =
        ∫⁻ ξ : ℝ, ‖(lct1DLIE M F_a : ℝ → ℂ) ξ‖ₑ ^ 2 := by
      have hiso := heLp.symm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable F_a),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable (lct1DLIE M F_a))] at hiso
      simp only [ENNReal.toReal_ofNat, one_div] at hiso
      have hsq2 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) hiso
      simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hsq2
    calc
      ∫⁻ b : ℝ, ‖lcwt M ψ f a b‖ₑ ^ 2 = ∫⁻ b : ℝ, ‖(F_a : ℝ → ℂ) b‖ₑ ^ 2 :=
        lintegral_congr_ae (hF1.mono fun _ hb ↦ by dsimp only; rw [hb])
      _ = ∫⁻ ξ : ℝ, ‖(lct1DLIE M F_a : ℝ → ℂ) ξ‖ₑ ^ 2 := hnorm_eq
      _ = ∫⁻ ξ : ℝ, ‖lcwtLctRhs M ψ f a ξ‖ₑ ^ 2 :=
        lintegral_congr_ae (hF2.mono fun _ hξ ↦ by dsimp only; rw [hξ])
  unfold MemLp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    (aestronglyMeasurable_lcwt M ψ f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have henorm_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ‖lcwt M ψ f p.1 p.2‖ₑ ^ (2 : ℝ))
      lcwtMeasure := (aestronglyMeasurable_lcwt M ψ f).eNorm.pow_const _
  rw [lintegral_lcwtMeasure henorm_meas]
  simp only [ENNReal.rpow_two]
  rw [lintegral_congr_ae ha_slice]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lintegral_enorm_sq_lcwtLctRhs_lt_top hB hψ f).ne

/-- The LCWT `W^M_ψ f` as an element of `L²(ℝ⁺ × ℝ, dadb)`. -/
def lcwtLp (M : SL(2, ℝ)) (ψ f : L2R) : Lp ℂ 2 lcwtMeasure := by
  classical
  exact if h : MemLp (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) 2 lcwtMeasure then h.toLp _ else 0

theorem coeFn_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R} (hψ : IsAdmissibleLCWavelet M ψ)
    (f : L2R) : (lcwtLp M ψ f : ℝ × ℝ → ℂ) =ᵐ[lcwtMeasure] fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2 := by
  classical
  have hm := memLp_lcwt hB hψ f
  have hdef : lcwtLp M ψ f = hm.toLp _ := by unfold lcwtLp; exact dite_eq_left hm
  rw [hdef]; exact MemLp.coeFn_toLp hm

/-- Inner product relation (Theorem 3.2):
`⟪lcwtLp M ψ f, lcwtLp M φ g⟫_ℂ = 2π |B| conj(C_{ψ, φ, M}) ⟪f, g⟫_ℂ`. -/
theorem inner_lcwtLp_pair {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ φ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (hφ : IsAdmissibleLCWavelet M φ)
    (hpair : IsAdmissibleLCWaveletPair M ψ φ) (f g : L2R) :
    ⟪lcwtLp M ψ f, lcwtLp M φ g⟫_ℂ =
      ((2 * π * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ) * ⟪f, g⟫_ℂ := by
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ lcwt M φ g p.1 p.2 * star (lcwt M ψ f p.1 p.2)) lcwtMeasure := by
    have h0 := (Lp.memLp (lcwtLp M φ g)).integrable_mul (Lp.memLp (lcwtLp M ψ f)).star
    refine h0.congr ?_
    filter_upwards [coeFn_lcwtLp hB hφ g, coeFn_lcwtLp hB hψ f] with p hp1 hp2
    rw [Pi.mul_apply, Pi.star_apply, hp1, hp2]
  rw [L2.inner_def]
  have hinner_eq : ∫ p : ℝ × ℝ, inner ℂ ((lcwtLp M ψ f : ℝ × ℝ → ℂ) p)
        ((lcwtLp M φ g : ℝ × ℝ → ℂ) p) ∂lcwtMeasure =
      ∫ p : ℝ × ℝ, lcwt M φ g p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lcwtLp hB hψ f, coeFn_lcwtLp hB hφ g] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, Complex.star_def]
  rw [hinner_eq, integral_lcwtMeasure hprod_int]
  have ha_slice : (fun a : ℝ ↦ ∫ b : ℝ, lcwt M φ g a b * star (lcwt M ψ f a b)) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
      fun a : ℝ ↦ ∫ ξ : ℝ, lcwtLctRhs M φ g a ξ * star (lcwtLctRhs M ψ f a ξ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_memLp_lcwtLctRhs hB hψ f, ae_memLp_lcwtLctRhs hB hφ g] with a ha hGf hGg
    have ha_pos : 0 < a := mem_Ioi.mp ha
    obtain ⟨F_a, hF1, hF2⟩ := memLp_and_lct1DLIE_lcwt_slice hB ψ f ha_pos hGf
    obtain ⟨G_a, hG1, hG2⟩ := memLp_and_lct1DLIE_lcwt_slice hB φ g ha_pos hGg
    calc
      ∫ b : ℝ, lcwt M φ g a b * star (lcwt M ψ f a b)
        = ∫ b : ℝ, (G_a : ℝ → ℂ) b * star ((F_a : ℝ → ℂ) b) := by
            refine integral_congr_ae ?_
            filter_upwards [hG1, hF1] with b hb1 hb2; rw [hb1, hb2]
      _ = ⟪F_a, G_a⟫_ℂ := integral_mul_star_eq_inner_aux G_a F_a
      _ = ⟪lct1DLIE M F_a, lct1DLIE M G_a⟫_ℂ := (inner_lct1DLIE M F_a G_a).symm
      _ = ∫ ξ : ℝ, (lct1DLIE M G_a : ℝ → ℂ) ξ * star ((lct1DLIE M F_a : ℝ → ℂ) ξ) :=
            (integral_mul_star_eq_inner_aux _ _).symm
      _ = ∫ ξ : ℝ, lcwtLctRhs M φ g a ξ * star (lcwtLctRhs M ψ f a ξ) := by
            refine integral_congr_ae ?_
            filter_upwards [hG2, hF2] with ξ hξ1 hξ2; rw [hξ1, hξ2]
  rw [integral_congr_ae ha_slice, integral_lcwtLctRhs_pair hB hψ hφ hpair f g]

/-- Self-wavelet inner product relation (Remark 3.1):
`⟪lcwtLp M ψ f, lcwtLp M ψ g⟫_ℂ = 2π |B| C_{ψ, M} ⟪f, g⟫_ℂ`. -/
theorem inner_lcwtLp_self {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f g : L2R) :
    ⟪lcwtLp M ψ f, lcwtLp M ψ g⟫_ℂ =
      ((2 * π * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  rw [inner_lcwtLp_pair hB hψ hψ (isAdmissibleLCWavelet_iff_pair_self.mp hψ) f g,
    lcwtAdmissibilityConst_self, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.ofReal_mul]

/-- Plancherel identity for the LCWT (Remark 3.2):
`‖lcwtLp M ψ f‖ = √(2π |B| C_{ψ, M}) * ‖f‖`. -/
theorem norm_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    ‖lcwtLp M ψ f‖ = Real.sqrt (2 * π * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ := by
  have hsq : ‖lcwtLp M ψ f‖ ^ 2 = (2 * π * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h1 := inner_lcwtLp_self hB hψ f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow] using h1
  have hc_nonneg : 0 ≤ 2 * π * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  have hsq' : ‖lcwtLp M ψ f‖ ^ 2 =
      (Real.sqrt (2 * π * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_nonneg, hsq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'

/-- Isometry corollary (Remark 3.2): when `C_{ψ, M} = (2π |B|)⁻¹`, `‖lcwtLp M ψ f‖ = ‖f‖`. -/
theorem norm_lcwtLp_eq_norm_of_waveletConst_eq {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (hC : lcwtWaveletConst M ψ = (2 * π * |M 0 1|)⁻¹)
    (f : L2R) : ‖lcwtLp M ψ f‖ = ‖f‖ := by
  rw [norm_lcwtLp hB hψ f, hC, mul_inv_cancel₀ (by positivity), Real.sqrt_one, one_mul]

/-- Continuous linear operator `W^M_ψ : L²(ℝ) →L[ℂ] L²(ℝ⁺ × ℝ, dadb)` (Remark 3.2). -/
def lcwtCLM (M : SL(2, ℝ)) (ψ : L2R) : L2R →L[ℂ] Lp ℂ 2 lcwtMeasure := by
  classical
  exact if h : M 0 1 ≠ 0 ∧ IsAdmissibleLCWavelet M ψ then
    LinearMap.mkContinuous
      { toFun := lcwtLp M ψ
        map_add' := fun f g ↦ by
          apply Lp.ext
          filter_upwards [coeFn_lcwtLp h.1 h.2 (f + g),
            Lp.coeFn_add (lcwtLp M ψ f) (lcwtLp M ψ g),
            coeFn_lcwtLp h.1 h.2 f, coeFn_lcwtLp h.1 h.2 g] with p h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, lcwt_add_right]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [coeFn_lcwtLp h.1 h.2 (c • f),
            Lp.coeFn_smul c (lcwtLp M ψ f), coeFn_lcwtLp h.1 h.2 f] with p h1 h2 h3
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
          rw [h1, h2, h3, lcwt_smul_right] }
      (Real.sqrt (2 * π * |M 0 1| * lcwtWaveletConst M ψ))
      (fun f ↦ le_of_eq (norm_lcwtLp h.1 h.2 f))
  else 0

theorem lcwtCLM_apply {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    lcwtCLM M ψ f = lcwtLp M ψ f := by
  classical
  dsimp only [lcwtCLM]
  split_ifs with h
  · rfl
  · exact absurd ⟨hB, hψ⟩ h

end Plancherel
end Papers.arxiv_2202_12244
end
