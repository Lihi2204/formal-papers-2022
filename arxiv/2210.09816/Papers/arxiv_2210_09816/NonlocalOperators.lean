module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_09816.HeatBesselKernel
public import Papers.arxiv_2210_09816.SubordinatorKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.Inversion

/-!
# Non-Local Operators: Phillips' Operator and Generalized Weyl Derivatives

Formalization of the non-local operators associated with the Gamma subordinator and Variance Gamma
process in Fausto Colantoni, *Variance Gamma (non-local) equations* (`arXiv:2210.09816v1`,
Section 2 lines 144–155 and Section 3.1 lines 187–251, 288–306):

1. **Phillips' subordinated Laplacian $-\Phi(-\Delta)$ (`\label{Phillips}`,
   `\label{charPhillips}`)**: defines `phillipsGammaOp`, proves quantitative small-time heat
   semigroup regularity bounds, continuity, $L^1(\mathbb{R})$ integrability, and the Fourier
   multiplier theorem
   $\mathcal{F}_+[-\Phi(-\Delta) u](\xi) = -a \ln(1 + \xi^2 / b) \mathcal{F}_+[u](\xi)$.
2. **Generalized Weyl derivatives $\mathcal{D}_{a,b}^+$ and $\mathcal{D}_{a,b}^-$
   (`\label{D+}`, `\label{D-}`, Remark 3.1 `\label{expint}`, `\label{charD+}`, `\label{charD-}`)**:
   defines `generalizedWeylDerivPos` and `generalizedWeylDerivNeg`, establishes the
   exponential-integral kernel representation $\overline{\Pi}_{a,b}(r) = a E_1(b r)$, proves
   Toaldo's derivative representations via change of variables and dominated differentiation under
   the integral sign, and computes their Fourier symbols $a \log(1 \mp i \xi / b)$.
3. **Pointwise operator equivalence (Corollary 3.1)**: proves that for $a, b > 0$ and $C^1$
   integrable functions $u$ with bounded $u$ and $u'$ and $u' \in L^1(\mathbb{R})$,
   $$-\Phi(-\Delta) u(x) = -\left(\mathcal{D}_{a,\sqrt{b}}^+ u(x) +
     \mathcal{D}_{a,\sqrt{b}}^- u(x)\right)$$
   for every $x \in \mathbb{R}$ via Fourier uniqueness.

## Main declarations

* `phillipsGammaOp`, `phillipsGammaOp_const`, `abs_heatSemigroupPDE_sub_le_of_deriv`,
  `integrableOn_phillipsGammaOp_integrand`, `continuous_phillipsGammaOp`,
  `integrable_phillipsGammaOp`, `angularFourierPos_phillipsGammaOp`.
* `generalizedWeylDerivPos`, `generalizedWeylDerivNeg`,
  `levyMeasureTail_gammaRateLevyMeasure_eq_integral_exp_div`,
  `generalizedWeylDerivPos_eq_integral_Ioi`, `generalizedWeylDerivNeg_eq_neg_integral_Ioi`,
  `continuous_generalizedWeylDerivPos`, `continuous_generalizedWeylDerivNeg`,
  `integrable_generalizedWeylDerivPos`, `integrable_generalizedWeylDerivNeg`,
  `angularFourierPos_generalizedWeylDerivPos`, `angularFourierPos_generalizedWeylDerivNeg`.
* `phillipsGammaOp_eq_neg_add_generalizedWeylDeriv`,
  `phillipsGammaOp_eq_neg_add_generalizedWeylDeriv_of_contDiff`.

## Source correspondence

* `main.tex` (`arXiv:2210.09816v1`):
  - Section 2, lines 144–155 (`\label{Phillips}`, `\label{charPhillips}`): `phillipsGammaOp`,
    `phillipsGammaOp_const`, `angularFourierPos_phillipsGammaOp`.
  - Section 3.1, lines 187–251 (`\label{D+}`, `\label{D-}`, Remark 3.1 `\label{expint}`,
    Toaldo's representations, `\label{charD+}`, `\label{charD-}`): `generalizedWeylDerivPos`,
    `generalizedWeylDerivNeg`, `levyMeasureTail_gammaRateLevyMeasure_eq_integral_exp_div`,
    `generalizedWeylDerivPos_eq_integral_Ioi`, `generalizedWeylDerivNeg_eq_neg_integral_Ioi`,
    `angularFourierPos_generalizedWeylDerivPos`, `angularFourierPos_generalizedWeylDerivNeg`.
  - Section 3.1, lines 288–306 (Corollary 3.1): `phillipsGammaOp_eq_neg_add_generalizedWeylDeriv`,
    `phillipsGammaOp_eq_neg_add_generalizedWeylDeriv_of_contDiff`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Phillips' Operator $-\Phi(-\Delta)$ -/

section PhillipsOperator

/-- Phillips' subordinated Laplacian $-\Phi(-\Delta)$ associated with the rate-$b$ Gamma
subordinator of shape rate $a$:
$$-\Phi(-\Delta) u(x) = a \int_0^\infty (G_y u(x) - u(x)) \frac{e^{-b y}}{y}\,dy.$$ -/
noncomputable def phillipsGammaOp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * ∫ y in Ioi (0 : ℝ), (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)

/-- Unfolds `phillipsGammaOp` to its Bochner integral over `(0, ∞)`. -/
theorem phillipsGammaOp_def (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    phillipsGammaOp a b u x =
      a * ∫ y in Ioi (0 : ℝ), (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y) :=
  rfl

@[simp, grind =]
theorem phillipsGammaOp_apply (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    phillipsGammaOp a b u x =
      a * ∫ y in Ioi (0 : ℝ), (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y) :=
  rfl

/-- Constant functions lie in the kernel of `phillipsGammaOp a b`. -/
theorem phillipsGammaOp_const (a b c x : ℝ) : phillipsGammaOp a b (fun _ ↦ c) x = 0 := by
  simp [phillipsGammaOp_apply]

private lemma first_symm_diff_le_of_deriv_le {u : ℝ → ℝ} {M₁ : ℝ}
    (hu1 : Differentiable ℝ u) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    |u (x + z) + u (x - z) - 2 * u x| ≤ 2 * M₁ * z := by
  have hlip : ∀ a b : ℝ, |u a - u b| ≤ M₁ * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := deriv u) (C := M₁)
      (fun w _ ↦ (hu1 w).hasDerivAt.hasDerivWithinAt)
      (fun w _ ↦ by simpa [Real.norm_eq_abs] using hM₁ w)
      convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have h1 : |u (x + z) - u x| ≤ M₁ * z := by
    simpa [add_sub_cancel_left, abs_of_nonneg hz] using hlip (x + z) x
  have h2 : |u (x - z) - u x| ≤ M₁ * z := by
    simpa [sub_sub_cancel_left, abs_neg, abs_of_nonneg hz] using hlip (x - z) x
  have hsplit : u (x + z) + u (x - z) - 2 * u x = (u (x + z) - u x) + (u (x - z) - u x) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integral_heatKernelPDE_Ioi {y : ℝ} (hy : 0 < y) :
    ∫ z in Ioi (0 : ℝ), heatKernelPDE y z = 1 / 2 := by
  have hint := integrable_heatKernelPDE hy
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2
  have huniv : (∫ z : ℝ, heatKernelPDE y z) =
      (∫ z in Iic (0 : ℝ), heatKernelPDE y z) + ∫ z in Ioi (0 : ℝ), heatKernelPDE y z := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hIic : (∫ z in Iic (0 : ℝ), heatKernelPDE y z) = ∫ z in Ioi (0 : ℝ), heatKernelPDE y z := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_sub_left_eq_self ((Iic (0 : ℝ)).indicator (heatKernelPDE y)) volume 0,
      ← integral_indicator measurableSet_Ici]
    congr 1; ext z
    by_cases hz : 0 ≤ z
    · have hmem : 0 - z ∈ Iic (0 : ℝ) := by simp [hz]
      rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr hz), zero_sub,
        heatKernelPDE_neg_right]
    · have hmem : 0 - z ∉ Iic (0 : ℝ) := by simp [not_le.mp hz]
      rw [indicator_of_notMem hmem, indicator_of_notMem (mt mem_Ici.mp hz)]
  rw [integral_heatKernelPDE hy, hIic] at huniv
  linarith

private lemma integrableOn_mul_heatKernelPDE_and_le {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : ℝ ↦ z * heatKernelPDE y z) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z * heatKernelPDE y z ≤ Real.sqrt (y / Real.pi) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun w : ℝ ↦ -2 * y * heatKernelPDE y w) (z * heatKernelPDE y z) z := by
    intro z
    have hk : HasDerivAt (heatKernelPDE y) (-(z / (2 * y)) * heatKernelPDE y z) z := by
      have heq : heatKernelPDE y = fun w : ℝ ↦
          Real.exp (-w ^ 2 / (4 * y)) / Real.sqrt (4 * Real.pi * y) :=
        funext (heatKernelPDE_of_pos hy)
      rw [heq]
      have h1 : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (4 * y)) (-(2 * z) / (4 * y)) z := by
        refine (((hasDerivAt_pow 2 z).neg).div_const (4 * y)).congr_deriv ?_; ring
      refine (h1.exp.div_const (Real.sqrt (4 * Real.pi * y))).congr_deriv ?_
      field_simp [hy.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * y)).ne']; ring
    refine (hk.const_mul (-2 * y)).congr_deriv ?_
    field_simp [hy.ne']
  have hval : 2 * y * heatKernelPDE y 0 = Real.sqrt (y / Real.pi) := by
    rw [heatKernelPDE_of_pos hy]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    have h4 : 0 < 4 * Real.pi * y := by positivity
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h4.le, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne', hy.ne']
    norm_num
  have hcont : Continuous (fun z : ℝ ↦ z * heatKernelPDE y z) :=
    continuous_id.mul (contDiff_heatKernelPDE y).continuous
  have hIoc_le : ∀ n : ℕ,
      ∫ z in Ioc (0 : ℝ) (n + 1 : ℝ), z * heatKernelPDE y z ≤ Real.sqrt (y / Real.pi) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (n + 1 : ℝ))
      (fun z _ ↦ hderiv z) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hn] at hftc
    have hhk := heatKernelPDE_nonneg y (n + 1 : ℝ)
    nlinarith [hftc, hval, mul_nonneg hy.le hhk]
  let f : ℝ → ℝ := fun z ↦ z * heatKernelPDE y z
  have hf_nn : ∀ z : ℝ, 0 < z → 0 ≤ f z := fun z hz ↦
    mul_nonneg hz.le (heatKernelPDE_nonneg y z)
  let g_seq : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioc (0 : ℝ) (n + 1 : ℝ)).indicator fun z ↦ ENNReal.ofReal (f z)
  have hsup : (⨆ n : ℕ, g_seq n) =
      (Ioi (0 : ℝ)).indicator fun z ↦ ENNReal.ofReal (f z) := by
    ext z
    rw [iSup_apply]
    by_cases hz : 0 < z
    · obtain ⟨n, hn⟩ := exists_nat_gt z
      have hz_mem : z ∈ Ioc (0 : ℝ) (n + 1 : ℝ) := ⟨hz, by linarith⟩
      rw [indicator_of_mem (mem_Ioi.mpr hz)]
      refine le_antisymm (iSup_le fun m ↦ indicator_le_self _ _ _) ?_
      exact le_iSup_of_le n (by simp [g_seq, hz_mem])
    · rw [indicator_of_notMem (mt mem_Ioi.mp hz)]
      simp [g_seq, show ∀ n : ℕ, z ∉ Ioc (0 : ℝ) (n + 1 : ℝ) from fun n h ↦ hz h.1]
  have hlint_le :
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (f z) ≤ ENNReal.ofReal (Real.sqrt (y / Real.pi)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup (f := g_seq)
        (fun n ↦ (ENNReal.measurable_ofReal.comp
          (measurable_id.mul (measurable_heatKernelPDE y))).indicator measurableSet_Ioc)
        (fun m n hmn z ↦ indicator_le_indicator_of_subset
          (Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
          (fun _ ↦ bot_le) z)]
    refine iSup_le fun n ↦ ?_
    dsimp only [g_seq]
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz; exact hf_nn z hz.1)]
    exact ENNReal.ofReal_le_ofReal (hIoc_le n)
  have hint : IntegrableOn f (Ioi 0) := by
    refine ⟨(measurable_id.mul (measurable_heatKernelPDE y)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ z in Ioi (0 : ℝ), ‖f z‖ₑ = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (f z) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ Real.eNorm_eq_ofReal (hf_nn z hz)
    rw [hcongr]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz; exact hf_nn z hz)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hlint_le

/-- Quantitative small-time heat-semigroup increment estimate: for `0 < y` and differentiable `u`
with `|u| ≤ M₀` and `|u'| ≤ M₁`,
`|heatSemigroupPDE y u x - u x| ≤ 2 * M₁ * Real.sqrt (y / Real.pi)`. -/
theorem abs_heatSemigroupPDE_sub_le_of_deriv {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu1 : Differentiable ℝ u) (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    |heatSemigroupPDE y u x - u x| ≤ 2 * M₁ * Real.sqrt (y / Real.pi) := by
  have hint_conv : Integrable (fun w : ℝ ↦ heatKernelPDE y (x - w) * u w) volume := by
    refine (((integrable_heatKernelPDE hy).comp_sub_left x).const_mul M₀).mono'
      (((measurable_heatKernelPDE y).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hu1.continuous.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y (x - w))]
    exact (mul_le_mul_of_nonneg_left (hM₀ w) (heatKernelPDE_nonneg y (x - w))).trans_eq
      (mul_comm _ _)
  have hrep := heatSemigroupPDE_eq_integral_Ioi hy hint_conv
  have hux : u x = ∫ z in Ioi (0 : ℝ), (2 * u x) * heatKernelPDE y z := by
    rw [integral_const_mul, integral_heatKernelPDE_Ioi hy]; ring
  have hint1 : IntegrableOn (fun z : ℝ ↦ (u (x + z) + u (x - z)) * heatKernelPDE y z) (Ioi 0) := by
    refine ((integrable_heatKernelPDE hy).integrableOn.const_mul (2 * M₀)).mono'
      (((hu1.continuous.comp (continuous_const.add continuous_id)).add
        (hu1.continuous.comp (continuous_const.sub continuous_id))).mul
        (contDiff_heatKernelPDE y).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y z)]
    have hsum : |u (x + z) + u (x - z)| ≤ 2 * M₀ :=
      (abs_add_le _ _).trans (by linarith [hM₀ (x + z), hM₀ (x - z)])
    exact mul_le_mul_of_nonneg_right hsum (heatKernelPDE_nonneg y z)
  have hint2 : IntegrableOn (fun z : ℝ ↦ (2 * u x) * heatKernelPDE y z) (Ioi 0) :=
    (integrable_heatKernelPDE hy).integrableOn.const_mul (2 * u x)
  rw [hrep, hux, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  obtain ⟨hmul_int, hmul_le⟩ := integrableOn_mul_heatKernelPDE_and_le hy
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  calc ‖∫ z in Ioi (0 : ℝ), ((u (x + z) + u (x - z)) * heatKernelPDE y z -
          (2 * u x) * heatKernelPDE y z)‖
      ≤ ∫ z in Ioi (0 : ℝ), (2 * M₁) * (z * heatKernelPDE y z) := by
        refine norm_integral_le_of_norm_le (hmul_int.const_mul (2 * M₁)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y z)]
        have hstep := first_symm_diff_le_of_deriv_le hu1 hM₁ x hz.le
        calc |u (x + z) + u (x - z) - 2 * u x| * heatKernelPDE y z
            ≤ (2 * M₁ * z) * heatKernelPDE y z :=
              mul_le_mul_of_nonneg_right hstep (heatKernelPDE_nonneg y z)
          _ = (2 * M₁) * (z * heatKernelPDE y z) := by ring
    _ = (2 * M₁) * ∫ z in Ioi (0 : ℝ), z * heatKernelPDE y z := integral_const_mul _ _
    _ ≤ (2 * M₁) * Real.sqrt (y / Real.pi) := mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = 2 * M₁ * Real.sqrt (y / Real.pi) := by ring

private lemma integrableOn_sqrt_div_pi_mul_exp_div {b : ℝ} (hb : 0 < b) :
    IntegrableOn
      (fun y : ℝ ↦ Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y)) (Ioi 0) := by
  have hint : IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
        (Real.Gamma ((1 / 2 : ℝ) * 1) / b ^ ((1 / 2 : ℝ) * 1)) *
        (Real.exp (-0 * x) * gammaSubordinatorDensity (1 / 2) b 1 x)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_gammaSubordinatorDensity
      (a := (1 / 2 : ℝ)) (b := b) (t := 1) (lam := 0) (by positivity) hb one_pos le_rfl).const_mul _
  refine hint.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [gammaSubordinatorDensity_of_pos (by positivity) hb one_pos hy]
  have hb_pos : 0 < b ^ ((1 / 2 : ℝ) * 1) := Real.rpow_pos_of_pos hb _
  have hG_pos : 0 < Real.Gamma ((1 / 2 : ℝ) * 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : y ^ ((1 / 2 : ℝ) * 1 - 1) = (Real.sqrt y)⁻¹ := by
    rw [show (1 / 2 : ℝ) * 1 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hpow, Real.sqrt_div hy.le]
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hb_pos.ne', hG_pos.ne', hy.ne', hsy, hspi]
  nlinarith [hsq]

/-- Continuity of `x ↦ heatSemigroupPDE y u x` for `0 < y` and bounded continuous `u`. -/
theorem continuous_heatSemigroupPDE {u : ℝ → ℝ} {M₀ : ℝ}
    (hu : Continuous u) (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) {y : ℝ} (hy : 0 < y) :
    Continuous (heatSemigroupPDE y u) := by
  have heq : heatSemigroupPDE y u = fun x : ℝ ↦ ∫ z : ℝ, heatKernelPDE y z * u (x - z) :=
    funext (heatSemigroupPDE_eq_integral_sub hy u)
  rw [heq]
  refine continuous_of_dominated (bound := fun z : ℝ ↦ M₀ * heatKernelPDE y z)
    (fun x ↦ ((measurable_heatKernelPDE y).aestronglyMeasurable).mul
      (hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun z ↦ ?_)
    ((integrable_heatKernelPDE hy).const_mul M₀)
    (ae_of_all _ fun z ↦ continuous_const.mul (hu.comp (continuous_id.sub continuous_const)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y z)]
  nlinarith [hM₀ (x - z), heatKernelPDE_nonneg y z]

/-- Integrability on `(0, ∞)` of the Phillips integrand
`y ↦ (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)` for `0 < b` and differentiable `u`
with bounded `u` and `u'`. -/
theorem integrableOn_phillipsGammaOp_integrand {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu1 : Differentiable ℝ u) (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (x : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦ (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)) (Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ heatSemigroupPDE y u x) := by
    have heq : (fun y : ℝ ↦ heatSemigroupPDE y u x) = fun y : ℝ ↦
        if 0 < y then ∫ w : ℝ, heatKernelPDE y (x - w) * u w else u x := rfl
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ heatKernelPDE p.1 (x - p.2) * u p.2) :=
      (measurable_uncurry_heatKernelPDE.comp
        (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
        (hu1.continuous.measurable.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' hprod_meas.stronglyMeasurable).measurable
  refine ((integrableOn_sqrt_div_pi_mul_exp_div hb).const_mul (2 * M₁)).mono'
    ((hmeas.sub measurable_const).mul
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div
        measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hy.le)]
  have hstep := abs_heatSemigroupPDE_sub_le_of_deriv hu1 hM₀ hM₁ hy x
  calc |heatSemigroupPDE y u x - u x| * (Real.exp (-b * y) / y)
      ≤ (2 * M₁ * Real.sqrt (y / Real.pi)) * (Real.exp (-b * y) / y) :=
        mul_le_mul_of_nonneg_right hstep (div_nonneg (Real.exp_nonneg _) hy.le)
    _ = (2 * M₁) * (Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y)) := by ring

/-- Continuity of `phillipsGammaOp a b u` on `ℝ` for `0 < b` and differentiable `u` with bounded
`u` and `u'`. -/
theorem continuous_phillipsGammaOp (a : ℝ) {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu1 : Differentiable ℝ u) (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) :
    Continuous (phillipsGammaOp a b u) := by
  have heq : phillipsGammaOp a b u = fun x : ℝ ↦
      a * ∫ y in Ioi (0 : ℝ), (heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y) := rfl
  rw [heq]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun y : ℝ ↦ (2 * M₁) * (Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y)))
    (fun x ↦ (integrableOn_phillipsGammaOp_integrand hb hu1 hM₀ hM₁ x).aestronglyMeasurable)
    (fun x ↦ ?_)
    ((integrableOn_sqrt_div_pi_mul_exp_div hb).const_mul (2 * M₁))
    (?_))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hy.le)]
    calc |heatSemigroupPDE y u x - u x| * (Real.exp (-b * y) / y)
        ≤ (2 * M₁ * Real.sqrt (y / Real.pi)) * (Real.exp (-b * y) / y) :=
          mul_le_mul_of_nonneg_right (abs_heatSemigroupPDE_sub_le_of_deriv hu1 hM₀ hM₁ hy x)
            (div_nonneg (Real.exp_nonneg _) hy.le)
      _ = (2 * M₁) * (Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact ((continuous_heatSemigroupPDE hu1.continuous hM₀ hy).sub hu1.continuous).mul_const _

private lemma lintegral_abs_first_symm_diff_le {u : ℝ → ℝ}
    (hu1 : Differentiable ℝ u) (hu1_cont : Continuous (deriv u))
    (hu1_int : Integrable (deriv u) volume) {z : ℝ} (hz : 0 < z) :
    ∫⁻ x : ℝ, ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x| ≤
      ENNReal.ofReal (2 * z * ∫ w : ℝ, |deriv u w|) := by
  have hftc : ∀ x : ℝ, u (x + z) + u (x - z) - 2 * u x =
      ∫ t in (0 : ℝ)..z, (deriv u (x + t) - deriv u (x - t)) := by
    intro x
    have h1 : ∫ t in (0 : ℝ)..z, deriv u (x + t) = u (x + z) - u x := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) z, HasDerivAt (fun r : ℝ ↦ u (x + r)) (deriv u (x + t)) t := by
        intro t _
        have hcomp : HasDerivAt (fun r : ℝ ↦ u (x + r)) (deriv u (x + t) * 1) t :=
          (hu1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
        exact hcomp.congr_deriv (mul_one _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hu1_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
      simp only [add_zero]
    have h2 : ∫ t in (0 : ℝ)..z, deriv u (x - t) = u x - u (x - z) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) z,
          HasDerivAt (fun r : ℝ ↦ -u (x - r)) (deriv u (x - t)) t := by
        intro t _
        have hlin : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        have hcomp : HasDerivAt (fun r : ℝ ↦ -u (x - r)) (-(deriv u (x - t) * (-1))) t :=
          ((hu1 (x - t)).hasDerivAt.comp t hlin).neg
        exact hcomp.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hu1_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
      simp only [sub_zero]
      ring
    rw [intervalIntegral.integral_sub
      (f := fun t ↦ deriv u (x + t)) (g := fun t ↦ deriv u (x - t))
      ((hu1_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hu1_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _), h1, h2]
    ring
  have hpt : ∀ x : ℝ, |u (x + z) + u (x - z) - 2 * u x| ≤
      ∫ t in Ioc (0 : ℝ) z, (|deriv u (x + t)| + |deriv u (x - t)|) := by
    intro x
    rw [hftc x, intervalIntegral.integral_of_le hz.le, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((hu1_cont.comp (continuous_const.add continuous_id)).abs.add
        (hu1_cont.comp (continuous_const.sub continuous_id)).abs).integrableOn_Ioc)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_sub _ _
  have h1 : ∀ x : ℝ,
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) z, (|deriv u (x + t)| + |deriv u (x - t)|)) =
        ∫⁻ t in Ioc (0 : ℝ) z,
          (ENNReal.ofReal |deriv u (x + t)| + ENNReal.ofReal |deriv u (x - t)|) := by
    intro x
    have hint_x : IntegrableOn (fun t : ℝ ↦ |deriv u (x + t)| + |deriv u (x - t)|) (Ioc 0 z) :=
      ((hu1_cont.comp (continuous_const.add continuous_id)).abs.add
        (hu1_cont.comp (continuous_const.sub continuous_id)).abs).integrableOn_Ioc
    rw [ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
  let g : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal |deriv u (x + t)| + ENNReal.ofReal |deriv u (x - t)|
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) z)
  have hmeas_inner : Measurable (uncurry g) :=
    (ENNReal.measurable_ofReal.comp
      (hu1_cont.comp (continuous_fst.add continuous_snd)).abs.measurable).add
      (ENNReal.measurable_ofReal.comp
        (hu1_cont.comp (continuous_fst.sub continuous_snd)).abs.measurable)
  have hswap : (∫⁻ x : ℝ, ∫⁻ t : ℝ, g x t ∂ν) = ∫⁻ t : ℝ, (∫⁻ x : ℝ, g x t) ∂ν :=
    lintegral_lintegral_swap (μ := volume) (ν := ν) hmeas_inner.aemeasurable
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
  simp_rw [h1]
  change (∫⁻ x : ℝ, ∫⁻ t : ℝ, g x t ∂ν) ≤ _
  rw [hswap]
  have hshift : ∀ t : ℝ,
      (∫⁻ x : ℝ, g x t) = ENNReal.ofReal (2 * ∫ w : ℝ, |deriv u w|) := fun t ↦ by
    dsimp only [g]
    have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal |deriv u (x + t)|) :=
      ENNReal.measurable_ofReal.comp
        (hu1_cont.comp (continuous_id.add continuous_const)).abs.measurable
    rw [lintegral_add_left hm1,
      lintegral_add_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |deriv u w|) t,
      lintegral_sub_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |deriv u w|) t,
      ← ofReal_integral_eq_lintegral_ofReal hu1_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun _ ↦ abs_nonneg _), ← two_mul]
  simp_rw [hshift]
  dsimp only [ν]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (integral_nonneg fun _ ↦ abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_refl _)

private lemma integrable_phillipsGammaOp_prod {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ} {M₀ : ℝ}
    (hu1 : Differentiable ℝ u) (hu1_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hu1_int : Integrable (deriv u) volume) :
    Integrable
      (fun p : ℝ × ℝ ↦ (heatSemigroupPDE p.2 u p.1 - u p.1) * (Real.exp (-b * p.2) / p.2))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ heatSemigroupPDE p.2 u p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ heatSemigroupPDE p.2 u p.1) = fun p : ℝ × ℝ ↦
        if 0 < p.2 then ∫ w : ℝ, heatKernelPDE p.2 (p.1 - w) * u w else u p.1 := rfl
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_
      (hu1.continuous.measurable.comp measurable_fst)
    have hprod_meas : Measurable
        (fun q : (ℝ × ℝ) × ℝ ↦ heatKernelPDE q.1.2 (q.1.1 - q.2) * u q.2) :=
      (measurable_uncurry_heatKernelPDE.comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
        (hu1.continuous.measurable.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' hprod_meas.stronglyMeasurable).measurable
  have hmeas : Measurable
      (fun p : ℝ × ℝ ↦ (heatSemigroupPDE p.2 u p.1 - u p.1) * (Real.exp (-b * p.2) / p.2)) :=
    (hmeas_g.sub (hu1.continuous.measurable.comp measurable_fst)).mul
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div
        measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  have hy_bound : ∀ y : ℝ, 0 < y →
      (∫⁻ x : ℝ, ‖(heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)‖ₑ) ≤
        ENNReal.ofReal ((2 * ∫ w : ℝ, |deriv u w|) *
          (Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y))) := by
    intro y hy
    have hnorm : ∀ x : ℝ, ‖(heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y)‖ₑ =
        ENNReal.ofReal (Real.exp (-b * y) / y) * ENNReal.ofReal |heatSemigroupPDE y u x - u x| := by
      intro x
      rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg _), abs_mul,
        abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hy.le), mul_comm,
        ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hy.le)]
    have hmeas_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal |heatSemigroupPDE y u x - u x|) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_heatSemigroupPDE hu1.continuous hM₀ hy).sub hu1.continuous).abs.measurable)
    simp_rw [hnorm]
    rw [lintegral_const_mul _ hmeas_x]
    have hpt_x : ∀ x : ℝ, ENNReal.ofReal |heatSemigroupPDE y u x - u x| ≤
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (heatKernelPDE y z) *
          ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x| := by
      intro x
      have hint_conv : Integrable (fun w : ℝ ↦ heatKernelPDE y (x - w) * u w) volume := by
        refine (((integrable_heatKernelPDE hy).comp_sub_left x).const_mul M₀).mono'
          (((measurable_heatKernelPDE y).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hu1.continuous.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y (x - w))]
        exact (mul_le_mul_of_nonneg_left (hM₀ w) (heatKernelPDE_nonneg y (x - w))).trans_eq
          (mul_comm _ _)
      have hrep := heatSemigroupPDE_eq_integral_Ioi hy hint_conv
      have hux : u x = ∫ z in Ioi (0 : ℝ), (2 * u x) * heatKernelPDE y z := by
        rw [integral_const_mul, integral_heatKernelPDE_Ioi hy]; ring
      have hint1 : IntegrableOn (fun z : ℝ ↦ (u (x + z) + u (x - z)) * heatKernelPDE y z) (Ioi 0) :=
        ((integrable_heatKernelPDE hy).integrableOn.const_mul (2 * M₀)).mono'
          (((hu1.continuous.comp (continuous_const.add continuous_id)).add
            (hu1.continuous.comp (continuous_const.sub continuous_id))).mul
            (contDiff_heatKernelPDE y).continuous).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y z)]
            exact mul_le_mul_of_nonneg_right
              ((abs_add_le _ _).trans (by linarith [hM₀ (x + z), hM₀ (x - z)]))
              (heatKernelPDE_nonneg y z))
      have hint2 : IntegrableOn (fun z : ℝ ↦ (2 * u x) * heatKernelPDE y z) (Ioi 0) :=
        (integrable_heatKernelPDE hy).integrableOn.const_mul (2 * u x)
      have hsub_eq : heatSemigroupPDE y u x - u x =
          ∫ z in Ioi (0 : ℝ),
            ((u (x + z) + u (x - z)) * heatKernelPDE y z - (2 * u x) * heatKernelPDE y z) := by
        rw [hrep]; nth_rw 1 [hux]; exact (integral_sub hint1 hint2).symm
      rw [hsub_eq]
      have hdom_z : IntegrableOn
          (fun z : ℝ ↦ heatKernelPDE y z * |u (x + z) + u (x - z) - 2 * u x|) (Ioi 0) := by
        refine ((integrable_heatKernelPDE hy).integrableOn.const_mul (4 * M₀)).mono'
          ((contDiff_heatKernelPDE y).continuous.mul
            (((hu1.continuous.comp (continuous_const.add continuous_id)).add
              (hu1.continuous.comp (continuous_const.sub continuous_id))).sub
              continuous_const).abs).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg y z), abs_abs]
        have h4 : |u (x + z) + u (x - z) - 2 * u x| ≤ 4 * M₀ := by
          have := hM₀ (x + z); have := hM₀ (x - z); have := hM₀ x
          have htri : |u (x + z) + u (x - z) - 2 * u x| ≤
              |u (x + z)| + |u (x - z)| + 2 * |u x| := by
            calc |u (x + z) + u (x - z) - 2 * u x|
                ≤ |u (x + z) + u (x - z)| + |2 * u x| := abs_sub _ _
              _ ≤ |u (x + z)| + |u (x - z)| + 2 * |u x| := by
                  rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
                  linarith [abs_add_le (u (x + z)) (u (x - z))]
          linarith
        nlinarith [heatKernelPDE_nonneg y z]
      have hle_int : |∫ z in Ioi (0 : ℝ), ((u (x + z) + u (x - z)) * heatKernelPDE y z -
            (2 * u x) * heatKernelPDE y z)| ≤
          ∫ z in Ioi (0 : ℝ), heatKernelPDE y z * |u (x + z) + u (x - z) - 2 * u x| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hdom_z (ae_of_all _ fun z ↦ ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (heatKernelPDE_nonneg y z), mul_comm]
      refine (ENNReal.ofReal_le_ofReal hle_int).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hdom_z
        (ae_of_all _ fun z ↦ mul_nonneg (heatKernelPDE_nonneg y z) (abs_nonneg _))]
      exact (setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦
        ENNReal.ofReal_mul (heatKernelPDE_nonneg y z)).le
    let g_xz : ℝ → ℝ → ℝ≥0∞ := fun z x ↦
      ENNReal.ofReal (heatKernelPDE y z) *
        ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x|
    have hmeas_xz : Measurable (uncurry g_xz) :=
      (ENNReal.measurable_ofReal.comp ((measurable_heatKernelPDE y).comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp
          (((hu1.continuous.comp (continuous_snd.add continuous_fst)).add
            (hu1.continuous.comp (continuous_snd.sub continuous_fst))).sub
            (continuous_const.mul (hu1.continuous.comp continuous_snd))).abs.measurable)
    have hswap_xz : (∫⁻ x : ℝ, ∫⁻ z : ℝ, g_xz z x ∂μ) =
        ∫⁻ z : ℝ, (∫⁻ x : ℝ, g_xz z x) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume) hmeas_xz.aemeasurable).symm
    have hinner_le : (∫⁻ x : ℝ, ENNReal.ofReal |heatSemigroupPDE y u x - u x|) ≤
        ENNReal.ofReal (Real.sqrt (y / Real.pi) * (2 * ∫ w : ℝ, |deriv u w|)) := by
      refine (lintegral_mono hpt_x).trans ?_
      dsimp only [μ] at hswap_xz
      rw [hswap_xz]
      have hcongr_z : ∫⁻ z in Ioi (0 : ℝ),
            ∫⁻ x : ℝ, ENNReal.ofReal (heatKernelPDE y z) *
              ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x| ≤
          ∫⁻ z in Ioi (0 : ℝ),
            ENNReal.ofReal ((2 * ∫ w : ℝ, |deriv u w|) * (z * heatKernelPDE y z)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z (hz : 0 < z) ↦ ?_)
        have hmeas_u : Measurable
            (fun x : ℝ ↦ ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x|) :=
          ENNReal.measurable_ofReal.comp
            (((hu1.continuous.comp (continuous_id.add continuous_const)).add
              (hu1.continuous.comp (continuous_id.sub continuous_const))).sub
              (continuous_const.mul hu1.continuous)).abs.measurable
        rw [lintegral_const_mul _ hmeas_u]
        calc ENNReal.ofReal (heatKernelPDE y z) *
              ∫⁻ x : ℝ, ENNReal.ofReal |u (x + z) + u (x - z) - 2 * u x|
            ≤ ENNReal.ofReal (heatKernelPDE y z) *
                ENNReal.ofReal (2 * z * ∫ w : ℝ, |deriv u w|) :=
              mul_le_mul_of_nonneg_left
                (lintegral_abs_first_symm_diff_le hu1 hu1_cont hu1_int hz) bot_le
          _ = ENNReal.ofReal
                ((2 * ∫ w : ℝ, |deriv u w|) * (z * heatKernelPDE y z)) := by
              rw [← ENNReal.ofReal_mul (heatKernelPDE_nonneg y z)]
              congr 1; ring
      obtain ⟨hmul_int, hmul_le⟩ := integrableOn_mul_heatKernelPDE_and_le hy
      refine hcongr_z.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hmul_int.const_mul _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
          exact mul_nonneg (by positivity) (mul_nonneg hz.le (heatKernelPDE_nonneg y z))),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 * ∫ w : ℝ, |deriv u w|) * ∫ z in Ioi (0 : ℝ), z * heatKernelPDE y z
          ≤ (2 * ∫ w : ℝ, |deriv u w|) * Real.sqrt (y / Real.pi) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
        _ = Real.sqrt (y / Real.pi) * (2 * ∫ w : ℝ, |deriv u w|) := mul_comm _ _
    calc ENNReal.ofReal (Real.exp (-b * y) / y) *
          ∫⁻ x : ℝ, ENNReal.ofReal |heatSemigroupPDE y u x - u x|
        ≤ ENNReal.ofReal (Real.exp (-b * y) / y) *
            ENNReal.ofReal (Real.sqrt (y / Real.pi) * (2 * ∫ w : ℝ, |deriv u w|)) :=
          mul_le_mul_of_nonneg_left hinner_le bot_le
      _ = ENNReal.ofReal ((2 * ∫ w : ℝ, |deriv u w|) *
            (Real.sqrt (y / Real.pi) * (Real.exp (-b * y) / y))) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hy.le)]
          congr 1; ring
  have hdom_y := (integrableOn_sqrt_div_pi_mul_exp_div hb).const_mul (2 * ∫ w : ℝ, |deriv u w|)
  refine (lintegral_mono_ae ?_).trans_lt hdom_y.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  exact (hy_bound y hy).trans_eq (Real.eNorm_eq_ofReal
    (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.exp_nonneg _) hy.le)))).symm

/-- Lebesgue integrability of `phillipsGammaOp a b u` on `ℝ` for `0 < b` and `C¹` function `u`
with continuous integrable `u'` and bounded `u`. -/
theorem integrable_phillipsGammaOp (a : ℝ) {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ} {M₀ : ℝ}
    (hu1 : Differentiable ℝ u) (hu1_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hu1_int : Integrable (deriv u) volume) :
    Integrable (phillipsGammaOp a b u) volume := by
  have hprod := (integrable_phillipsGammaOp_prod hb hu1 hu1_cont hM₀ hu1_int)
    |>.integral_prod_left.const_mul a
  exact hprod.congr (Eventually.of_forall fun x ↦ (phillipsGammaOp_apply a b u x).symm)

private lemma integrable_cexp_mul_ofReal_prod {g : ℝ × ℝ → ℝ} {μ : Measure ℝ}
    (hg : Integrable g (volume.prod μ)) (ξ : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)) * (g p : ℂ))
      (volume.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)) * (g p : ℂ))
      (volume.prod μ) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  refine hg.norm.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((ξ * p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, one_mul, Complex.norm_real]

/-- **Fourier multiplier theorem for Phillips' operator** (`\label{charPhillips}`): for `0 < a`,
`0 < b`, and `C¹` function `u` with continuous integrable `u'` and bounded integrable `u`,
$$\mathcal{F}_+[-\Phi(-\Delta) u](\xi) = -a \ln\left(1 + \frac{\xi^2}{b}\right)
  \mathcal{F}_+[u](\xi).$$ -/
theorem angularFourierPos_phillipsGammaOp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ → ℝ} {M₀ : ℝ}
    (hu1 : Differentiable ℝ u) (hu1_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀)
    (hu_int : Integrable u volume) (hu1_int : Integrable (deriv u) volume) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (phillipsGammaOp a b u x : ℂ)) ξ =
      (-gammaLaplaceSymbol a b (ξ ^ 2) : ℂ) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun x y ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
      (((heatSemigroupPDE y u x - u x) * (Real.exp (-b * y) / y) : ℝ) : ℂ)
  have hprod := integrable_phillipsGammaOp_prod hb hu1 hu1_cont hM₀ hu1_int
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ) :=
    integrable_cexp_mul_ofReal_prod hprod ξ
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (phillipsGammaOp a b u x : ℂ)) =
      (a : ℂ) * ∫ x : ℝ, ∫ y : ℝ, F x y ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [phillipsGammaOp_apply, Complex.ofReal_mul, mul_left_comm, ← integral_complex_ofReal,
      ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ y : ℝ, (∫ x : ℝ, F x y) ∂μ) =
      (∫ y : ℝ,
        (((Complex.exp (-(y : ℂ) * (ξ : ℂ) ^ 2) - 1) *
          ((Real.exp (-b * y) / y : ℝ) : ℂ))) ∂μ) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
    rw [mul_comm _ (MeasureTheory.angularFourierPos _ ξ),
      ← integral_const_mul (MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ)]
    dsimp only [μ]
    refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioi (a := (0 : ℝ))) fun y (hy : 0 < y) ↦ ?_
    have hsplit : (fun x : ℝ ↦ F x y) = fun x : ℝ ↦
        ((Real.exp (-b * y) / y : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (heatSemigroupPDE y u x : ℂ) -
            Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (u x : ℂ)) := by
      ext x; dsimp only [F]; push_cast; ring
    have hint_g : Integrable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (heatSemigroupPDE y u x : ℂ))
        volume := by
      refine (integrable_heatSemigroupPDE hy hu_int).norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (integrable_heatSemigroupPDE hy hu_int).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, one_mul, Complex.norm_real]
    have hint_u : Integrable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (u x : ℂ)) volume := by
      refine hu_int.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hu_int.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, one_mul, Complex.norm_real]
    rw [hsplit, integral_const_mul, integral_sub hint_g hint_u,
      ← MeasureTheory.angularFourierPos_def, ← MeasureTheory.angularFourierPos_def,
      angularFourierPos_heatSemigroupPDE hy hu_int ξ]
    ring
  rw [hrhs]
  have hreal_int : (∫ y in Ioi (0 : ℝ),
        (Complex.exp (-(y : ℂ) * (ξ : ℂ) ^ 2) - 1) * ((Real.exp (-b * y) / y : ℝ) : ℂ)) =
      ((-∫ y in Ioi (0 : ℝ),
        (1 - Real.exp (-(ξ ^ 2) * y)) * (Real.exp (-b * y) / y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_neg]
    refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioi (a := (0 : ℝ))) fun y _ ↦ ?_
    push_cast
    ring
  rw [hreal_int, ← mul_assoc, ← Complex.ofReal_mul, mul_neg,
    ← gammaLaplaceSymbol_eq_integral_Ioi ha hb (sq_nonneg ξ), Complex.ofReal_neg]

end PhillipsOperator

/-! ### 2. Generalized Weyl Derivatives $\mathcal{D}_{a,b}^+$ and $\mathcal{D}_{a,b}^-$ -/

section GeneralizedWeylDerivatives

/-- Positive generalized Weyl derivative associated with the rate-$b$ Gamma subordinator of shape
rate $a$ (`\label{D+}`):
$$\mathcal{D}_{a,b}^+ u(x) = \frac{\partial}{\partial x}
  \int_{-\infty}^x u(s) \overline{\Pi}_{a,b}(x - s)\,ds.$$ -/
noncomputable def generalizedWeylDerivPos (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun z : ℝ ↦
    ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)) x

theorem generalizedWeylDerivPos_def (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    generalizedWeylDerivPos a b u x =
      deriv (fun z : ℝ ↦
        ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)) x :=
  rfl

@[simp, grind =]
theorem generalizedWeylDerivPos_apply (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    generalizedWeylDerivPos a b u x =
      deriv (fun z : ℝ ↦
        ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)) x :=
  rfl

/-- Negative generalized Weyl derivative associated with the rate-$b$ Gamma subordinator of shape
rate $a$ (`\label{D-}`):
$$\mathcal{D}_{a,b}^- u(x) = -\frac{\partial}{\partial x}
  \int_x^\infty u(s) \overline{\Pi}_{a,b}(s - x)\,ds.$$ -/
noncomputable def generalizedWeylDerivNeg (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun z : ℝ ↦
    ∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)) x

theorem generalizedWeylDerivNeg_def (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    generalizedWeylDerivNeg a b u x =
      -deriv (fun z : ℝ ↦
        ∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)) x :=
  rfl

@[simp, grind =]
theorem generalizedWeylDerivNeg_apply (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    generalizedWeylDerivNeg a b u x =
      -deriv (fun z : ℝ ↦
        ∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)) x :=
  rfl

/-- Explicit exponential-integral representation of the Gamma Lévy tail kernel (Remark 3.1,
`\label{expint}`): for `0 < a`, `0 < b`, and `0 < r`,
$\overline{\Pi}_{a,b}(r) = a E_1(b r) = a \int_{b r}^\infty e^{-z} z^{-1}\,dz$. -/
theorem levyMeasureTail_gammaRateLevyMeasure_eq_integral_exp_div {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    levyMeasureTail (gammaRateLevyMeasure a b) r = a * ∫ z in Ioi (b * r), Real.exp (-z) / z := by
  rw [levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 ha hb hr, Real.expIntegralE1_apply]

/-- Change of variables $s \mapsto z - s$ on $(-\infty, z]$ for the positive generalized Weyl
tail convolution. -/
theorem integral_Iic_mul_levyMeasureTail_eq_Ioi (a b : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    (∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)) =
      ∫ t in Ioi (0 : ℝ), u (z - t) * levyMeasureTail (gammaRateLevyMeasure a b) t := by
  let f : ℝ → ℝ := fun s ↦ u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)
  rw [← integral_indicator measurableSet_Iic,
    ← integral_sub_left_eq_self ((Iic z).indicator f) volume z,
    setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  congr 1; ext t
  by_cases ht : 0 ≤ t
  · have hmem : z - t ∈ Iic z := sub_le_self z ht
    simp [f, ht, hmem]
  · have hmem : z - t ∉ Iic z := by simp [ht]
    simp [ht, hmem]

/-- Change of variables $s \mapsto z + s$ on $(z, \infty)$ for the negative generalized Weyl
tail convolution. -/
theorem integral_Ioi_mul_levyMeasureTail_eq_Ioi (a b : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    (∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)) =
      ∫ t in Ioi (0 : ℝ), u (z + t) * levyMeasureTail (gammaRateLevyMeasure a b) t := by
  let f : ℝ → ℝ := fun s ↦ u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (μ := volume) ((Ioi z).indicator f) z,
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : 0 < t
  · have hmem : z + t ∈ Ioi z := lt_add_of_pos_right z ht
    simp [f, ht, hmem]
  · have hmem : z + t ∉ Ioi z := by simp [ht]
    simp [ht, hmem]

/-- Differentiability under the integral sign of the positive generalized Weyl tail convolution
$z \mapsto \int_{-\infty}^z u(s) \overline{\Pi}_{a,b}(z - s)\,ds$. -/
theorem hasDerivAt_integral_Iic_mul_levyMeasureTail {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u)
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s))
      (∫ s in Ioi (0 : ℝ), deriv u (x - s) * levyMeasureTail (gammaRateLevyMeasure a b) s) x := by
  have heq : (fun z : ℝ ↦ ∫ s in Iic z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (z - s)) =
      fun z : ℝ ↦ ∫ s in Ioi (0 : ℝ), u (z - s) * levyMeasureTail (gammaRateLevyMeasure a b) s :=
    funext (integral_Iic_mul_levyMeasureTail_eq_Ioi a b u)
  rw [heq]
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  have htail_int : IntegrableOn tail (Ioi 0) :=
    integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z s ↦ u (z - s) * tail s)
    (F' := fun z s ↦ deriv u (z - s) * tail s)
    (bound := fun s ↦ M₁ * tail s)
    univ_mem
    (Eventually.of_forall fun z ↦
      (((hu.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        (measurable_levyMeasureTail _)).aestronglyMeasurable))
    ((htail_int.const_mul M₀).mono'
      (((hu.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        (measurable_levyMeasureTail _)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
        exact mul_le_mul_of_nonneg_right (hM₀ (x - s)) (levyMeasureTail_nonneg _ s)))
    (((measurable_deriv u).comp (measurable_const.sub measurable_id)).mul
      (measurable_levyMeasureTail _)).aestronglyMeasurable
    (Eventually.of_forall fun s z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
      exact mul_le_mul_of_nonneg_right (hM₁ (z - s)) (levyMeasureTail_nonneg _ s))
    (htail_int.const_mul M₁)
    (Eventually.of_forall fun s z _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ w - s) 1 z := by
        simpa using (hasDerivAt_id z).sub_const s
      simpa using ((hu (z - s)).hasDerivAt.comp z hlin).mul_const (tail s))
  exact hd.2

/-- **Toaldo's derivative form for $\mathcal{D}_{a,b}^+$** (Section 3.1, line 236):
$$\mathcal{D}_{a,b}^+ u(x) = \int_0^\infty u'(x - s) \overline{\Pi}_{a,b}(s)\,ds.$$ -/
theorem generalizedWeylDerivPos_eq_integral_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u)
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) (x : ℝ) :
    generalizedWeylDerivPos a b u x =
      ∫ s in Ioi (0 : ℝ), deriv u (x - s) * levyMeasureTail (gammaRateLevyMeasure a b) s :=
  (hasDerivAt_integral_Iic_mul_levyMeasureTail ha hb hu hM₀ hM₁ x).deriv

/-- Differentiability under the integral sign of the negative generalized Weyl tail convolution
$z \mapsto \int_z^\infty u(s) \overline{\Pi}_{a,b}(s - z)\,ds$. -/
theorem hasDerivAt_integral_Ioi_mul_levyMeasureTail {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u)
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z))
      (∫ s in Ioi (0 : ℝ), deriv u (x + s) * levyMeasureTail (gammaRateLevyMeasure a b) s) x := by
  have heq : (fun z : ℝ ↦ ∫ s in Ioi z, u s * levyMeasureTail (gammaRateLevyMeasure a b) (s - z)) =
      fun z : ℝ ↦ ∫ s in Ioi (0 : ℝ), u (z + s) * levyMeasureTail (gammaRateLevyMeasure a b) s :=
    funext (integral_Ioi_mul_levyMeasureTail_eq_Ioi a b u)
  rw [heq]
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  have htail_int : IntegrableOn tail (Ioi 0) :=
    integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z s ↦ u (z + s) * tail s)
    (F' := fun z s ↦ deriv u (z + s) * tail s)
    (bound := fun s ↦ M₁ * tail s)
    univ_mem
    (Eventually.of_forall fun z ↦
      (((hu.continuous.comp (continuous_const.add continuous_id)).measurable.mul
        (measurable_levyMeasureTail _)).aestronglyMeasurable))
    ((htail_int.const_mul M₀).mono'
      (((hu.continuous.comp (continuous_const.add continuous_id)).measurable.mul
        (measurable_levyMeasureTail _)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
        exact mul_le_mul_of_nonneg_right (hM₀ (x + s)) (levyMeasureTail_nonneg _ s)))
    (((measurable_deriv u).comp (measurable_const.add measurable_id)).mul
      (measurable_levyMeasureTail _)).aestronglyMeasurable
    (Eventually.of_forall fun s z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
      exact mul_le_mul_of_nonneg_right (hM₁ (z + s)) (levyMeasureTail_nonneg _ s))
    (htail_int.const_mul M₁)
    (Eventually.of_forall fun s z _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ w + s) 1 z := by
        simpa using (hasDerivAt_id z).add_const s
      simpa using ((hu (z + s)).hasDerivAt.comp z hlin).mul_const (tail s))
  exact hd.2

/-- **Toaldo's derivative form for $\mathcal{D}_{a,b}^-$** (Section 3.1, line 237):
$$\mathcal{D}_{a,b}^- u(x) = -\int_0^\infty u'(x + s) \overline{\Pi}_{a,b}(s)\,ds.$$ -/
theorem generalizedWeylDerivNeg_eq_neg_integral_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u)
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) (x : ℝ) :
    generalizedWeylDerivNeg a b u x =
      -∫ s in Ioi (0 : ℝ), deriv u (x + s) * levyMeasureTail (gammaRateLevyMeasure a b) s := by
  rw [generalizedWeylDerivNeg_apply,
    (hasDerivAt_integral_Ioi_mul_levyMeasureTail ha hb hu hM₀ hM₁ x).deriv]

/-- Continuity of `generalizedWeylDerivPos a b u` for `0 < a`, `0 < b`, and `C¹` function `u`
with bounded `u` and `deriv u`. -/
theorem continuous_generalizedWeylDerivPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) :
    Continuous (generalizedWeylDerivPos a b u) := by
  have heq : generalizedWeylDerivPos a b u = fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ), deriv u (x - s) * levyMeasureTail (gammaRateLevyMeasure a b) s :=
    funext (generalizedWeylDerivPos_eq_integral_Ioi ha hb hu hM₀ hM₁)
  rw [heq]
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  refine continuous_of_dominated (bound := fun s : ℝ ↦ M₁ * tail s)
    (fun x ↦ (((hu'_cont.comp (continuous_const.sub continuous_id)).measurable.mul
      (measurable_levyMeasureTail _)).aestronglyMeasurable))
    (fun x ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
      exact mul_le_mul_of_nonneg_right (hM₁ (x - s)) (levyMeasureTail_nonneg _ s))
    ((integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).const_mul M₁)
    (ae_of_all _ fun s ↦ (hu'_cont.comp (continuous_id.sub continuous_const)).mul_const _)

/-- Continuity of `generalizedWeylDerivNeg a b u` for `0 < a`, `0 < b`, and `C¹` function `u`
with bounded `u` and `deriv u`. -/
theorem continuous_generalizedWeylDerivNeg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁) :
    Continuous (generalizedWeylDerivNeg a b u) := by
  have heq : generalizedWeylDerivNeg a b u = fun x : ℝ ↦
      -∫ s in Ioi (0 : ℝ), deriv u (x + s) * levyMeasureTail (gammaRateLevyMeasure a b) s :=
    funext (generalizedWeylDerivNeg_eq_neg_integral_Ioi ha hb hu hM₀ hM₁)
  rw [heq]
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  refine (continuous_of_dominated
    (F := fun x s : ℝ ↦ deriv u (x + s) * tail s)
    (bound := fun s : ℝ ↦ M₁ * tail s)
    (fun x ↦ (((hu'_cont.comp (continuous_const.add continuous_id)).measurable.mul
      (measurable_levyMeasureTail _)).aestronglyMeasurable))
    (fun x ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levyMeasureTail_nonneg _ s)]
      exact mul_le_mul_of_nonneg_right (hM₁ (x + s)) (levyMeasureTail_nonneg _ s))
    ((integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).const_mul M₁)
    (ae_of_all _ fun s ↦ (hu'_cont.comp (continuous_id.add continuous_const)).mul_const _)).neg

private lemma integrable_deriv_sub_mul_levyMeasureTail_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} (hu'_cont : Continuous (deriv u)) (hu'_int : Integrable (deriv u) volume) :
    Integrable
      (fun p : ℝ × ℝ ↦ deriv u (p.1 - p.2) * levyMeasureTail (gammaRateLevyMeasure a b) p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ deriv u (p.1 - p.2) * tail p.2) :=
    (hu'_cont.comp (continuous_fst.sub continuous_snd)).measurable.mul
      ((measurable_levyMeasureTail _).comp measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  have hinner : ∀ s : ℝ,
      (∫⁻ x : ℝ, ‖deriv u (x - s) * tail s‖ₑ) =
        ENNReal.ofReal ((∫ w : ℝ, |deriv u w|) * tail s) := by
    intro s
    have hnorm : ∀ x : ℝ, ‖deriv u (x - s) * tail s‖ₑ =
        ENNReal.ofReal (tail s) * ENNReal.ofReal |deriv u (x - s)| := fun x ↦ by
      rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg _), abs_mul,
        abs_of_nonneg (levyMeasureTail_nonneg _ s), mul_comm,
        ENNReal.ofReal_mul (levyMeasureTail_nonneg _ s)]
    have hmeas_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal |deriv u (x - s)|) :=
      ENNReal.measurable_ofReal.comp
        (hu'_cont.comp (continuous_id.sub continuous_const)).abs.measurable
    simp_rw [hnorm]
    rw [lintegral_const_mul _ hmeas_x,
      lintegral_sub_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |deriv u w|) s,
      ← ofReal_integral_eq_lintegral_ofReal hu'_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (levyMeasureTail_nonneg _ s), mul_comm]
  have hdom_s := (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).const_mul
    (∫ w : ℝ, |deriv u w|)
  have hcongr : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ, ‖deriv u (x - s) * tail s‖ₑ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((∫ w : ℝ, |deriv u w|) * tail s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hinner s
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdom_s
    (ae_of_all _ fun s ↦ mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (levyMeasureTail_nonneg _ s))]
  exact ENNReal.ofReal_lt_top

private lemma integrable_deriv_add_mul_levyMeasureTail_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} (hu'_cont : Continuous (deriv u)) (hu'_int : Integrable (deriv u) volume) :
    Integrable
      (fun p : ℝ × ℝ ↦ deriv u (p.1 + p.2) * levyMeasureTail (gammaRateLevyMeasure a b) p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ deriv u (p.1 + p.2) * tail p.2) :=
    (hu'_cont.comp (continuous_fst.add continuous_snd)).measurable.mul
      ((measurable_levyMeasureTail _).comp measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  have hinner : ∀ s : ℝ,
      (∫⁻ x : ℝ, ‖deriv u (x + s) * tail s‖ₑ) =
        ENNReal.ofReal ((∫ w : ℝ, |deriv u w|) * tail s) := by
    intro s
    have hnorm : ∀ x : ℝ, ‖deriv u (x + s) * tail s‖ₑ =
        ENNReal.ofReal (tail s) * ENNReal.ofReal |deriv u (x + s)| := fun x ↦ by
      rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg _), abs_mul,
        abs_of_nonneg (levyMeasureTail_nonneg _ s), mul_comm,
        ENNReal.ofReal_mul (levyMeasureTail_nonneg _ s)]
    have hmeas_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal |deriv u (x + s)|) :=
      ENNReal.measurable_ofReal.comp
        (hu'_cont.comp (continuous_id.add continuous_const)).abs.measurable
    simp_rw [hnorm]
    rw [lintegral_const_mul _ hmeas_x,
      lintegral_add_right_eq_self (fun w : ℝ ↦ ENNReal.ofReal |deriv u w|) s,
      ← ofReal_integral_eq_lintegral_ofReal hu'_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (levyMeasureTail_nonneg _ s), mul_comm]
  have hdom_s := (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).const_mul
    (∫ w : ℝ, |deriv u w|)
  have hcongr : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ, ‖deriv u (x + s) * tail s‖ₑ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((∫ w : ℝ, |deriv u w|) * tail s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hinner s
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdom_s
    (ae_of_all _ fun s ↦ mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (levyMeasureTail_nonneg _ s))]
  exact ENNReal.ofReal_lt_top

/-- Lebesgue integrability of `generalizedWeylDerivPos a b u` on `ℝ` for `0 < a`, `0 < b`, and
`C¹` function `u` with bounded `u` and `deriv u` and `deriv u ∈ L¹(ℝ)`. -/
theorem integrable_generalizedWeylDerivPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu'_int : Integrable (deriv u) volume) :
    Integrable (generalizedWeylDerivPos a b u) volume := by
  have hprod := (integrable_deriv_sub_mul_levyMeasureTail_prod ha hb hu'_cont hu'_int)
    |>.integral_prod_left
  exact hprod.congr (Eventually.of_forall fun x ↦
    (generalizedWeylDerivPos_eq_integral_Ioi ha hb hu hM₀ hM₁ x).symm)

/-- Lebesgue integrability of `generalizedWeylDerivNeg a b u` on `ℝ` for `0 < a`, `0 < b`, and
`C¹` function `u` with bounded `u` and `deriv u` and `deriv u ∈ L¹(ℝ)`. -/
theorem integrable_generalizedWeylDerivNeg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu'_int : Integrable (deriv u) volume) :
    Integrable (generalizedWeylDerivNeg a b u) volume := by
  have hprod := (integrable_deriv_add_mul_levyMeasureTail_prod ha hb hu'_cont hu'_int)
    |>.integral_prod_left.neg
  exact hprod.congr (Eventually.of_forall fun x ↦
    (generalizedWeylDerivNeg_eq_neg_integral_Ioi ha hb hu hM₀ hM₁ x).symm)

private lemma angularFourierPos_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu_int : Integrable u volume) (hu'_int : Integrable (deriv u) volume) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ ((deriv u) x : ℂ)) ξ =
      (-Complex.I * ξ) * MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
  let uC : ℝ → ℂ := fun x ↦ (u x : ℂ)
  have huC_diff : Differentiable ℝ uC := Complex.ofRealCLM.differentiable.comp hu
  have hderiv_eq : deriv uC = fun x : ℝ ↦ ((deriv u) x : ℂ) := funext fun x ↦
    ((hu x).hasDerivAt.ofReal_comp).deriv
  have huC_int : Integrable uC volume := Complex.ofRealCLM.integrable_comp hu_int
  have huC'_int : Integrable (deriv uC) volume := by
    rw [hderiv_eq]; exact Complex.ofRealCLM.integrable_comp hu'_int
  rw [← hderiv_eq, MeasureTheory.angularFourierPos_eq_fourier,
    MeasureTheory.angularFourierPos_eq_fourier, Real.fourier_deriv huC_int huC_diff huC'_int]
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  push_cast
  field_simp [hpi]

/-- **Fourier multiplier theorem for $\mathcal{D}_{a,b}^+$** (`\label{charD+}`): for `0 < a`,
`0 < b`, and `C¹` function `u` with bounded `u`, `deriv u` and `u, deriv u ∈ L¹(ℝ)`,
$$\mathcal{F}_+[\mathcal{D}_{a,b}^+ u](\xi) = a \log\left(1 - \frac{i \xi}{b}\right)
  \mathcal{F}_+[u](\xi).$$ -/
theorem angularFourierPos_generalizedWeylDerivPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu_int : Integrable u volume) (hu'_int : Integrable (deriv u) volume) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (generalizedWeylDerivPos a b u x : ℂ)) ξ =
      (a : ℂ) * Complex.log (1 - Complex.I * ξ / b) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  let F : ℝ → ℝ → ℂ := fun x s ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (((deriv u) (x - s) * tail s : ℝ) : ℂ)
  have hprod := integrable_deriv_sub_mul_levyMeasureTail_prod ha hb hu'_cont hu'_int
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ) :=
    integrable_cexp_mul_ofReal_prod hprod ξ
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (generalizedWeylDerivPos a b u x : ℂ)) =
      ∫ x : ℝ, ∫ s : ℝ, F x s ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [generalizedWeylDerivPos_eq_integral_Ioi ha hb hu hM₀ hM₁ x,
      ← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ y : ℝ, (∫ x : ℝ, F x y) ∂μ) =
      (∫ s : ℝ, Complex.exp (Complex.I * ξ * s) * (tail s : ℂ) ∂μ) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ ((deriv u) x : ℂ)) ξ := by
    rw [mul_comm _ (MeasureTheory.angularFourierPos _ ξ),
      ← integral_const_mul (MeasureTheory.angularFourierPos (fun x : ℝ ↦ ((deriv u) x : ℂ)) ξ)]
    dsimp only [μ]
    refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioi (a := (0 : ℝ))) fun s (_ : 0 < s) ↦ ?_
    have hsplit : (fun x : ℝ ↦ F x s) = fun x : ℝ ↦
        (Complex.exp (Complex.I * ξ * s) * (tail s : ℂ)) *
          (Complex.exp (Complex.I * (ξ : ℂ) * ((x - s : ℝ) : ℂ)) * ((deriv u) (x - s) : ℂ)) := by
      ext x; dsimp only [F]
      have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * ξ * s) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((x - s : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.ofReal_mul]; ring
    have hshift : (∫ x : ℝ,
          Complex.exp (Complex.I * (ξ : ℂ) * ((x - s : ℝ) : ℂ)) * ((deriv u) (x - s) : ℂ)) =
        ∫ y : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * ((deriv u) y : ℂ) :=
      integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * ((deriv u) y : ℂ)) s
    rw [hsplit, integral_const_mul, hshift, ← MeasureTheory.angularFourierPos_def, mul_comm]
  rw [hrhs, angularFourierPos_deriv hu hu_int hu'_int ξ]
  calc (∫ s in Ioi (0 : ℝ), Complex.exp (Complex.I * ξ * s) * (tail s : ℂ)) *
          ((-Complex.I * ξ) * MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ)
      = ((-Complex.I * ξ) * ∫ s in Ioi (0 : ℝ),
            Complex.exp (Complex.I * ξ * s) * (tail s : ℂ)) *
          MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by ring
    _ = (a : ℂ) * Complex.log (1 - Complex.I * ξ / b) *
          MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
        rw [neg_I_mul_integral_cexp_mul_levyMeasureTail_gammaRateLevyMeasure ha hb ξ]

/-- **Fourier multiplier theorem for $\mathcal{D}_{a,b}^-$** (`\label{charD-}`): for `0 < a`,
`0 < b`, and `C¹` function `u` with bounded `u`, `deriv u` and `u, deriv u ∈ L¹(ℝ)`,
$$\mathcal{F}_+[\mathcal{D}_{a,b}^- u](\xi) = a \log\left(1 + \frac{i \xi}{b}\right)
  \mathcal{F}_+[u](\xi).$$ -/
theorem angularFourierPos_generalizedWeylDerivNeg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ} (hu : Differentiable ℝ u) (hu'_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu_int : Integrable u volume) (hu'_int : Integrable (deriv u) volume) (ξ : ℝ) :
    MeasureTheory.angularFourierPos (fun x : ℝ ↦ (generalizedWeylDerivNeg a b u x : ℂ)) ξ =
      (a : ℂ) * Complex.log (1 + Complex.I * ξ / b) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let tail := levyMeasureTail (gammaRateLevyMeasure a b)
  let F : ℝ → ℝ → ℂ := fun x s ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (((deriv u) (x + s) * tail s : ℝ) : ℂ)
  have hprod := integrable_deriv_add_mul_levyMeasureTail_prod ha hb hu'_cont hu'_int
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ) :=
    integrable_cexp_mul_ofReal_prod hprod ξ
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (generalizedWeylDerivNeg a b u x : ℂ)) =
      -(∫ x : ℝ, ∫ s : ℝ, F x s ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [generalizedWeylDerivNeg_eq_neg_integral_Ioi ha hb hu hM₀ hM₁ x,
      Complex.ofReal_neg, mul_neg, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ y : ℝ, (∫ x : ℝ, F x y) ∂μ) =
      (∫ s : ℝ, Complex.exp (-Complex.I * ξ * s) * (tail s : ℂ) ∂μ) *
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ ((deriv u) x : ℂ)) ξ := by
    rw [mul_comm _ (MeasureTheory.angularFourierPos _ ξ),
      ← integral_const_mul (MeasureTheory.angularFourierPos (fun x : ℝ ↦ ((deriv u) x : ℂ)) ξ)]
    dsimp only [μ]
    refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioi (a := (0 : ℝ))) fun s (_ : 0 < s) ↦ ?_
    have hsplit : (fun x : ℝ ↦ F x s) = fun x : ℝ ↦
        (Complex.exp (-Complex.I * ξ * s) * (tail s : ℂ)) *
          (Complex.exp (Complex.I * (ξ : ℂ) * ((x + s : ℝ) : ℂ)) * ((deriv u) (x + s) : ℂ)) := by
      ext x; dsimp only [F]
      have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
          Complex.exp (-Complex.I * ξ * s) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((x + s : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.ofReal_mul]; ring
    have hshift : (∫ x : ℝ,
          Complex.exp (Complex.I * (ξ : ℂ) * ((x + s : ℝ) : ℂ)) * ((deriv u) (x + s) : ℂ)) =
        ∫ y : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * ((deriv u) y : ℂ) :=
      integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * ((deriv u) y : ℂ)) s
    rw [hsplit, integral_const_mul, hshift, ← MeasureTheory.angularFourierPos_def, mul_comm]
  rw [hrhs, angularFourierPos_deriv hu hu_int hu'_int ξ]
  calc -((∫ s in Ioi (0 : ℝ), Complex.exp (-Complex.I * ξ * s) * (tail s : ℂ)) *
          ((-Complex.I * ξ) * MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ))
      = ((Complex.I * ξ) * ∫ s in Ioi (0 : ℝ),
            Complex.exp (-Complex.I * ξ * s) * (tail s : ℂ)) *
          MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by ring
    _ = (a : ℂ) * Complex.log (1 + Complex.I * ξ / b) *
          MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ := by
        rw [I_mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure ha hb ξ]

end GeneralizedWeylDerivatives

/-! ### 3. Operator Equivalence between $-\Phi(-\Delta)$ and $-(\mathcal{D}_{a,\sqrt{b}}^+ +
  \mathcal{D}_{a,\sqrt{b}}^-)$ -/

section OperatorEquivalence

/-- **Operator equivalence (Corollary 3.1, lines 288–306)**: for `0 < a`, `0 < b`, and `C¹`
function `u` with bounded `u` and `deriv u` and `u, deriv u ∈ L¹(ℝ)`, Phillips' operator
$-\Phi(-\Delta) u$ coincides pointwise with
$-\left(\mathcal{D}_{a,\sqrt{b}}^+ u + \mathcal{D}_{a,\sqrt{b}}^- u\right)$:
$$\mathrm{phillipsGammaOp}\; a\; b\; u\; x =
  -\left(\mathrm{generalizedWeylDerivPos}\; a\; \sqrt{b}\; u\; x +
    \mathrm{generalizedWeylDerivNeg}\; a\; \sqrt{b}\; u\; x\right).$$ -/
theorem phillipsGammaOp_eq_neg_add_generalizedWeylDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu1 : Differentiable ℝ u) (hu1_cont : Continuous (deriv u))
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu_int : Integrable u volume) (hu1_int : Integrable (deriv u) volume) (x : ℝ) :
    phillipsGammaOp a b u x =
      -(generalizedWeylDerivPos a (Real.sqrt b) u x +
        generalizedWeylDerivNeg a (Real.sqrt b) u x) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let f₁ : ℝ → ℂ := fun z : ℝ ↦ (phillipsGammaOp a b u z : ℂ)
  let f₂ : ℝ → ℂ := fun z : ℝ ↦ (generalizedWeylDerivPos a (Real.sqrt b) u z : ℂ)
  let f₃ : ℝ → ℂ := fun z : ℝ ↦ (generalizedWeylDerivNeg a (Real.sqrt b) u z : ℂ)
  let d : ℝ → ℂ := fun z : ℝ ↦ f₁ z + f₂ z + f₃ z
  have hd_cont : Continuous d :=
    ((Complex.continuous_ofReal.comp (continuous_phillipsGammaOp a hb hu1 hM₀ hM₁)).add
      (Complex.continuous_ofReal.comp
        (continuous_generalizedWeylDerivPos ha hsb hu1 hu1_cont hM₀ hM₁))).add
      (Complex.continuous_ofReal.comp
        (continuous_generalizedWeylDerivNeg ha hsb hu1 hu1_cont hM₀ hM₁))
  have hf₁_int : Integrable f₁ volume :=
    Complex.ofRealCLM.integrable_comp
      (integrable_phillipsGammaOp a hb hu1 hu1_cont hM₀ hu1_int)
  have hf₂_int : Integrable f₂ volume :=
    Complex.ofRealCLM.integrable_comp
      (integrable_generalizedWeylDerivPos ha hsb hu1 hu1_cont hM₀ hM₁ hu1_int)
  have hf₃_int : Integrable f₃ volume :=
    Complex.ofRealCLM.integrable_comp
      (integrable_generalizedWeylDerivNeg ha hsb hu1 hu1_cont hM₀ hM₁ hu1_int)
  have hd_int : Integrable d volume := (hf₁_int.add hf₂_int).add hf₃_int
  have hfourier_d : 𝓕 d = 0 := by
    ext η
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    let ξ : ℝ := -(2 * Real.pi * η)
    have hη : -ξ / (2 * Real.pi) = η := by dsimp [ξ]; field_simp [hpi]
    have hang_add : MeasureTheory.angularFourierPos d ξ =
        MeasureTheory.angularFourierPos f₁ ξ + MeasureTheory.angularFourierPos f₂ ξ +
          MeasureTheory.angularFourierPos f₃ ξ := by
      have hint_mul : ∀ {g : ℝ → ℂ}, Integrable g volume →
          Integrable (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * g z) volume := by
        intro g hg
        refine hg.norm.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))‖ = 1 := by
          rw [show Complex.I * (ξ : ℂ) * (z : ℂ) = ((ξ * z : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, one_mul]
      have hint12 : Integrable
          (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * f₁ z +
            Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * f₂ z) volume :=
        (hint_mul hf₁_int).add (hint_mul hf₂_int)
      simp only [MeasureTheory.angularFourierPos_def, d, mul_add]
      rw [integral_add hint12 (hint_mul hf₃_int),
        integral_add (hint_mul hf₁_int) (hint_mul hf₂_int)]
    have hang_zero : MeasureTheory.angularFourierPos d ξ = 0 := by
      rw [hang_add]
      dsimp only [f₁, f₂, f₃]
      rw [angularFourierPos_phillipsGammaOp ha hb hu1 hu1_cont hM₀ hu_int hu1_int ξ,
        angularFourierPos_generalizedWeylDerivPos
          ha hsb hu1 hu1_cont hM₀ hM₁ hu_int hu1_int ξ,
        angularFourierPos_generalizedWeylDerivNeg
          ha hsb hu1 hu1_cont hM₀ hM₁ hu_int hu1_int ξ,
        gammaLaplaceSymbol_apply, Complex.ofReal_neg, Complex.ofReal_mul, ← add_mul, ← add_mul]
      have hlog := clog_one_sub_div_sqrt_add_clog_one_add_div_sqrt hb ξ
      simp only [ξ, Complex.ofReal_neg, mul_neg] at hlog ⊢
      linear_combination
        (a : ℂ) * MeasureTheory.angularFourierPos (fun x : ℝ ↦ (u x : ℂ)) ξ * hlog
    rw [← hη, ← MeasureTheory.angularFourierPos_eq_fourier, hang_zero, Pi.zero_apply]
  have hd_zero : d x = 0 := congrFun (hd_cont.eq_zero_of_fourier_eq_zero hd_int hfourier_d) x
  have hcast : ((phillipsGammaOp a b u x +
      generalizedWeylDerivPos a (Real.sqrt b) u x +
      generalizedWeylDerivNeg a (Real.sqrt b) u x : ℝ) : ℂ) = 0 := by
    simpa [d, f₁, f₂, f₃] using hd_zero
  have hreal : phillipsGammaOp a b u x +
      generalizedWeylDerivPos a (Real.sqrt b) u x +
      generalizedWeylDerivNeg a (Real.sqrt b) u x = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  linarith

/-- **Operator equivalence (Corollary 3.1, lines 288–306) for $C^1$ functions**: for `0 < a`,
`0 < b`, and `u : ℝ → ℝ` satisfying `ContDiff ℝ 1 u` with bounded `u`, `deriv u` and
`u, deriv u ∈ L¹(ℝ)`,
$$\mathrm{phillipsGammaOp}\; a\; b\; u\; x =
  -\left(\mathrm{generalizedWeylDerivPos}\; a\; \sqrt{b}\; u\; x +
    \mathrm{generalizedWeylDerivNeg}\; a\; \sqrt{b}\; u\; x\right).$$ -/
theorem phillipsGammaOp_eq_neg_add_generalizedWeylDeriv_of_contDiff {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hu_c1 : ContDiff ℝ 1 u)
    (hM₀ : ∀ w : ℝ, |u w| ≤ M₀) (hM₁ : ∀ w : ℝ, |deriv u w| ≤ M₁)
    (hu_int : Integrable u volume) (hu1_int : Integrable (deriv u) volume) (x : ℝ) :
    phillipsGammaOp a b u x =
      -(generalizedWeylDerivPos a (Real.sqrt b) u x +
        generalizedWeylDerivNeg a (Real.sqrt b) u x) := by
  have hu1 : Differentiable ℝ u := hu_c1.differentiable (by decide)
  have hu1_cont : Continuous (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hu_c1).2.2.continuous
  exact phillipsGammaOp_eq_neg_add_generalizedWeylDeriv ha hb hu1 hu1_cont
    hM₀ hM₁ hu_int hu1_int x

end OperatorEquivalence

end Papers.arxiv_2210_09816
